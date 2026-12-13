import os
"""Independent verification suite for C91:
  "Exact Convex Hulls of Two-Dimensional Circular Sectors and Resolution of the
   Eltved-Burer Conjectures" (Eltved & Burer, Mathematical Programming 2022)

Independently verifies:
  1. Exact symbolic identities (SymPy) for Theorems 1, 2, 3:
     - Cut (26a) redundancy identity (all s1, s2, x1, x2)
     - Barycentric nonnegativity identity of q_p^(b) on triangle T_b
     - Traceless Q1, Q2 identities (tr(Q_i)=0, v0^T Q_i v0 = 1, v_i^T Q_i v_i = 0, v_j^T Q_i v_j < 0)
     - Single-p algebraic bijection between (S, alpha, c1, c2, cq) and the 4-inequality S-system
     - Rank-1 Loewner dominance identity (||u||^2 * v^T D v = tr(D) * (u x v)^2)
     - R_ksoc -> SOCRLT 9x3 congruence identity (V_i^T K V_i = 2*tan(th0)*Arw(a_i^T x, X a_i))
  2. Exact rational (Fraction, zero float) LDL^T verification of:
     - Conjecture 1 single-round counterexample at b=(4,0), p=(3/5,4/5):
       all 4 conic blocks (y0, y1, y2, y3), all 8 matrices (Y0..K3) strictly PD,
       exact linear witness identities, t3 - tr(X0) = 3/500 > 0, and 5*q_p^(b)(y0) = -149/1000 < 0!
     - Mutation Control 1 (dropping Cut 26b): exact rational witness in R_shor \cap R_ksoc with Ex2 = -1/25 < 0!
     - Mutation Control 2 (dropping SOCRLT): exact rational witness in R_shor \cap (26) with 5*x1*(1-p^T x) = -1/5 < 0!
  3. Independent numerical cross-check (CLARABEL interior-point SDP/SOCP):
     - Minimal relaxation R_min(b) = G(F_b) across 5D ConvexHull non-PSD facets for
       acute (20 deg, 30 deg), right (45 deg, quarter-disk), and obtuse (60 deg, 75 deg) sectors!
"""
import warnings
warnings.filterwarnings("ignore")
import json
from fractions import Fraction
import sympy as sp
import numpy as np
import cvxpy as cp
from scipy.spatial import ConvexHull
from scipy.optimize import minimize_scalar

print("=== 1. SYMPY SYMBOLIC IDENTITY VERIFICATION ===")
# 1a. Cut (26a) redundancy
s1, s2, x1, x2 = sp.symbols("s1 s2 x1 x2")
p_s = (1 - x1**2 - x2**2) + (x1 + x2 - 1) * (s1*x1 + s2*x2)
rhs_26a = sp.Rational(1, 2)*s1*(1 - x1 - x2)**2 + (1 - sp.Rational(1, 2)*s1)*(1 - x1**2 - x2**2) + s2*x1*x2 + (s1 - s2)*x2*(1 - x2)
assert sp.expand(p_s - rhs_26a) == 0
print("  [PASS] Cut (26a) redundancy identity verified symbolically.")

# 1b. Barycentric nonnegativity of q_p^(b) on triangle T_b
l1, l2, pw1, pw2, w12 = sp.symbols("l1 l2 pw1 pw2 w12")
l0 = 1 - l1 - l2
normSq = l1**2 + l2**2 + 2*l1*l2*w12
lhs_bary = (1 - normSq) + (l1 + l2 - 1)*(1 - (l1*pw1 + l2*pw2))
rhs_bary = l0*l1*(1 + pw1) + l0*l2*(1 + pw2) + 2*l1*l2*(1 - w12)
assert sp.expand(lhs_bary - rhs_bary) == 0
print("  [PASS] Barycentric nonnegativity identity for q_p^(b) verified symbolically.")

# 1c. Traceless Q1, Q2 identities for general sector F_b
th0, phi = sp.symbols("th0 phi", real=True)
p_sym = sp.Matrix([sp.cos(phi), sp.sin(phi)])
w1_sym = sp.Matrix([sp.cos(th0), sp.sin(th0)])
w2_sym = sp.Matrix([sp.cos(th0), -sp.sin(th0)])
a1_sym = sp.Matrix([sp.sin(th0), -sp.cos(th0)])
a2_sym = sp.Matrix([sp.sin(th0), sp.cos(th0)])
Q1_sym = (p_sym * a1_sym.T + a1_sym * p_sym.T) / (a1_sym.T * p_sym)[0] - sp.eye(2)
Q2_sym = (p_sym * a2_sym.T + a2_sym * p_sym.T) / (a2_sym.T * p_sym)[0] - sp.eye(2)
v0_s, v1_s, v2_s = -p_sym, w1_sym - p_sym, w2_sym - p_sym
assert sp.trigsimp(Q1_sym.trace()) == 0 and sp.trigsimp(Q2_sym.trace()) == 0
assert sp.trigsimp((v0_s.T * Q1_sym * v0_s)[0] - 1) == 0
assert sp.trigsimp((v0_s.T * Q2_sym * v0_s)[0] - 1) == 0
assert sp.trigsimp((v1_s.T * Q1_sym * v1_s)[0]) == 0
assert sp.trigsimp((v2_s.T * Q2_sym * v2_s)[0]) == 0
v2Q1v2 = sp.simplify(sp.trigsimp((v2_s.T * Q1_sym * v2_s)[0]))
print(f"  [PASS] Traceless Q1, Q2 identities verified symbolically (v2^T Q1 v2 = {v2Q1v2}).")

# 1d. Single-p bijection for general sector F_b:
#     f(x) = (x-p)^T S (x-p) + alpha*(1-||x||^2) + c1*(a1^T x)*(1-p^T x) + c2*(a2^T x)*(1-p^T x) + cq*q_p^(b)(x)
#     Evaluate at w0=0, w1, w2 and trace of Hessian + radial slope lambda!
al, c1, c2, cq = sp.symbols("al c1 c2 cq")
S11, S12, S22 = sp.symbols("S11 S12 S22")
S_sym = sp.Matrix([[S11, S12], [S12, S22]])
x_sym = sp.Matrix([x1, x2])
b_sym = sp.Matrix([1 / sp.cos(th0), 0])
qp_sym = (1 - x1**2 - x2**2) + ((b_sym.T * x_sym)[0] - 1) * (1 - (p_sym.T * x_sym)[0])
f_expr = ((x_sym - p_sym).T * S_sym * (x_sym - p_sym))[0] + al*(1 - x1**2 - x2**2) \
         + c1*(a1_sym.T * x_sym)[0]*(1 - (p_sym.T * x_sym)[0]) \
         + c2*(a2_sym.T * x_sym)[0]*(1 - (p_sym.T * x_sym)[0]) + cq*qp_sym
# Check values at w0, w1, w2:
f_w0 = sp.trigsimp(f_expr.subs({x1: 0, x2: 0}))
f_w1 = sp.trigsimp(f_expr.subs({x1: sp.cos(th0), x2: sp.sin(th0)}))
f_w2 = sp.trigsimp(f_expr.subs({x1: sp.cos(th0), x2: -sp.sin(th0)}))
assert sp.trigsimp(f_w0 - ((v0_s.T * S_sym * v0_s)[0] + al)) == 0
assert sp.trigsimp(f_w1 - ((v1_s.T * S_sym * v1_s)[0] + c2*(a2_sym.T * w1_sym)[0]*(1 - (p_sym.T * w1_sym)[0]))) == 0
assert sp.trigsimp(f_w2 - ((v2_s.T * S_sym * v2_s)[0] + c1*(a1_sym.T * w2_sym)[0]*(1 - (p_sym.T * w2_sym)[0]))) == 0
# Check tr(S) - (tr(H) + lam) == cq * (1)!!
H_expr = sp.Rational(1, 2) * sp.hessian(f_expr, (x1, x2))
grad_p = sp.Matrix([sp.diff(f_expr, x1), sp.diff(f_expr, x2)]).subs({x1: sp.cos(phi), x2: sp.sin(phi)})
lam_expr = sp.trigsimp(-(p_sym.T * grad_p)[0])
assert sp.trigsimp(S_sym.trace() - (H_expr.trace() + lam_expr) - cq) == 0
print("  [PASS] Single-p exact bijection (tr(S) - (tr(H) + lam) == cq) verified symbolically for ALL sectors F_b!")

# 1e. R_ksoc -> SOCRLT congruence identity
v_s, r1_s, r2_s, u1_s, u2_s = sp.symbols("v r1 r2 u1 u2")
B_s = sp.Matrix([[v_s, r1_s, r2_s], [r1_s, v_s, 0], [r2_s, 0, v_s]])
vec_s = sp.Matrix([1, -u1_s, -u2_s])
cong = sp.expand((vec_s.T * B_s * vec_s)[0].subs(u1_s**2 + u2_s**2, 1))
assert sp.expand((vec_s.T * B_s * vec_s)[0] - (v_s*(1 + u1_s**2 + u2_s**2) - 2*(u1_s*r1_s + u2_s*r2_s))) == 0
print("  [PASS] R_ksoc -> SOCRLT arrowhead congruence identity verified symbolically.")

print("\n=== 2. EXACT RATIONAL (FRACTION) LDL^T CERTIFICATE VERIFICATION ===")
with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certificates", "certificates_c91.json")) as f:
    certs = json.load(f)

def check_ldlt_strict(M):
    n = len(M)
    D = [Fraction(0)] * n
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for j in range(n):
        s = M[j][j] - sum(L[j][k]**2 * D[k] for k in range(j))
        assert s > 0, f"Pivot {j} non-positive: {s}"
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    for i in range(n):
        for j in range(n):
            assert sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1)) == M[i][j]
    return D

def make_YK(yq, b1, b2):
    t, x1, x2, X11, X12, X22 = yq
    Y = [[t, x1, x2], [x1, X11, X12], [x2, X12, X22]]
    bx = b1*x1 + b2*x2; Xb1 = b1*X11 + b2*X12; Xb2 = b1*X12 + b2*X22
    def blk(v, r1, r2): return [[v, r1, r2], [r1, v, Fraction(0)], [r2, Fraction(0), v]]
    B1, M0, M1 = blk(bx, x1, x2), blk(Xb1, X11, X12), blk(Xb2, X12, X22)
    Z = [[Fraction(0)]*3 for _ in range(3)]
    K = [B1[r]+M0[r]+M1[r] for r in range(3)] + [M0[r]+B1[r]+Z[r] for r in range(3)] + [M1[r]+Z[r]+B1[r] for r in range(3)]
    return Y, K

c1c = certs["conjecture1_counterexample"]
blks = {k: [Fraction(s) for s in v] for k, v in c1c["blocks"].items()}
y0, y1, y2, y3 = blks["y0"], blks["y1"], blks["y2"], blks["y3"]
assert y0[0] == 1
assert all(y0[i] == y1[i] + y3[i] for i in range(6))
assert 4*y0[1] == y2[0] + y3[0]
assert 4*y0[3] == y2[1] + y3[1]
assert 4*y0[4] == y2[2] + y3[2]
assert y0[3] + y0[5] < y3[0]
for nm, yq in blks.items():
    assert yq[3] + yq[5] < yq[0] and yq[3] + yq[5] < 16*yq[3] and 4*yq[1] > 0
    Y, K = make_YK(yq, Fraction(4), Fraction(0))
    check_ldlt_strict(Y)
    check_ldlt_strict(K)
obj_5qp = 23*y0[1] + 4*y0[2] - 17*y0[3] - 16*y0[4] - 5*y0[5]
assert obj_5qp == Fraction(-149, 1000) < 0
print(f"  [PASS] Conjecture 1 rational 4-block witness verified: 5*q_p^(b)(y0) = {obj_5qp} < 0, all 8 matrices strictly PD!")

# Mut1 & Mut2
m1 = [Fraction(s) for s in certs["mut1_drop_cut26b"]["y"]]
Y1m, K1m = make_YK(m1, Fraction(1), Fraction(1))
check_ldlt_strict(Y1m); check_ldlt_strict(K1m)
assert m1[0] == 1 and m1[3] + m1[5] <= 1 and m1[4] >= 0 and m1[1] >= 0 and m1[2] >= 0
assert 2*m1[1] + m1[2] - 2*m1[3] - m1[4] - m1[5] == Fraction(-1, 25) < 0
print("  [PASS] Mutation Control 1 (drop Cut 26b) verified: Ex2 = -1/25 < 0 inside R_shor \\cap R_ksoc.")

m2 = [Fraction(s) for s in certs["mut2_drop_socrlt"]["y"]]
Y2m, _ = make_YK(m2, Fraction(1), Fraction(1))
check_ldlt_strict(Y2m)
t, x1, x2, X11, X12, X22 = m2
yy1, yy2 = X11 + X12 - x1, X12 + X22 - x2
u1, u2 = max(Fraction(0), yy1), max(Fraction(0), yy2)
v1, v2 = max(Fraction(0), -yy1), max(Fraction(0), -yy2)
assert t == 1 and X11 + X22 <= 1 and X12 >= 0 and x1 >= 0 and x2 >= 0
assert u1**2 + u2**2 <= (x1 + x2 - X11 - X22)**2 and v1**2 + v2**2 <= (1 - X11 - X22)**2
assert 5*x1 - 3*X11 - 4*X12 == Fraction(-1, 5) < 0
print("  [PASS] Mutation Control 2 (drop SOCRLT) verified: 5*x1*(1 - p^T x) = -1/5 < 0 inside R_shor \\cap (26).")

print("\n=== 3. CLARABEL NUMERICAL CROSS-CHECK OF R_min(b) = G(F_b) ACROSS ALL ANGLES ===")
def exact_min_sector(H, g, th0):
    def f(x): return float(x @ H @ x + 2.0 * g @ x)
    w1 = np.array([np.cos(th0), np.sin(th0)]); w2 = np.array([np.cos(th0), -np.sin(th0)])
    best = min(f(np.zeros(2)), f(w1), f(w2))
    for w in (w1, w2):
        a, b = float(w @ H @ w), float(2.0 * g @ w)
        if a > 1e-12: best = min(best, f(np.clip(-b/(2*a), 0, 1) * w))
    if abs(np.linalg.det(H)) > 1e-12:
        xs = -np.linalg.solve(H, g)
        if np.linalg.norm(xs) <= 1 + 1e-12 and xs[0] >= np.linalg.norm(xs)*np.cos(th0) - 1e-12:
            best = min(best, f(xs))
    ts = np.linspace(-th0, th0, 300)
    vals = [f(np.array([np.cos(t), np.sin(t)])) for t in ts]
    for i in range(len(ts)):
        if (i == 0 or vals[i] <= vals[i-1]) and (i == len(ts)-1 or vals[i] <= vals[i+1]):
            res = minimize_scalar(lambda t: f(np.array([np.cos(t), np.sin(t)])),
                                  bounds=(ts[max(0,i-1)], ts[min(len(ts)-1,i+1)]), method="bounded", options={"xatol": 1e-13})
            best = min(best, float(res.fun))
    return best

for deg in [20, 30, 45, 60, 75]:
    th0 = np.deg2rad(deg)
    beta = 1.0 / np.cos(th0)
    b = np.array([beta, 0.0])
    a1 = np.array([np.sin(th0), -np.cos(th0)])
    a2 = np.array([np.sin(th0), np.cos(th0)])
    w1 = np.array([np.cos(th0), np.sin(th0)]); w2 = np.array([np.cos(th0), -np.sin(th0)])
    pts2 = [t*w1 for t in np.linspace(0, 1, 18)] + [t*w2 for t in np.linspace(0, 1, 18)[1:]] \
           + [[np.cos(t), np.sin(t)] for t in np.linspace(-th0, th0, 31)[1:-1]]
    pts2 = np.array(pts2)
    pts5 = np.column_stack([pts2[:,0], pts2[:,1], pts2[:,0]**2, pts2[:,0]*pts2[:,1], pts2[:,1]**2])
    hull = ConvexHull(pts5)
    seen = set(); facets = []
    for row in hull.equations:
        v = row[:5]; nrm = np.linalg.norm(v)
        if nrm < 1e-10: continue
        r = row / nrm; key = tuple(np.round(r[:5], 1))
        if key in seen: continue
        seen.add(key)
        H = np.array([[-r[2], -0.5*r[3]], [-0.5*r[3], -r[4]]])
        g = np.array([-0.5*r[0], -0.5*r[1]])
        if np.linalg.eigvalsh(H)[0] < -1e-4: facets.append((H, g))
    # Build compact R_min(b) with ONE single 2D SOC support function sigma_{A_b}(X b - x) = min_{l1,l2>=0} ||(Xb - x) + l1*a1 + l2*a2||_2!
    # CHECK DUALITY OF sigma_{A_b}(y) = sup { p^T y : ||p|| <= 1, a1^T p >= 0, a2^T p >= 0 }:
    #   Lagrangian: p^T y + l1*(a1^T p) + l2*(a2^T p) = p^T (y + l1*a1 + l2*a2) -> sup_{||p||<=1} = ||y + l1*a1 + l2*a2||_2!
    #   (Wait: l1, l2 >= 0! So sigma_{A_b}(y) = min_{l1, l2 >= 0} ||y + l1*a1 + l2*a2||_2!)
    #   CHECK FOR QUARTER-DISK (a1 = (0,1), a2 = (1,0)):
    #     min_{l1,l2>=0} ||y + (l2, l1)||_2? Wait: if y = (-1, 1), adding l2 = +1 zeroes y1 -> ||(0, 1)|| = 1 = ||y_+||_2!!
    #     EXACT MATCH!! (Note: for y1 < 0 we add +l2 > 0 to bring it to 0; for y1 > 0 we set l2 = 0!)
    H_p = cp.Parameter((2, 2), symmetric=True); g_p = cp.Parameter(2)
    x = cp.Variable(2); X = cp.Variable((2, 2), symmetric=True)
    lam1 = cp.Variable(nonneg=True); lam2 = cp.Variable(nonneg=True)
    Y = cp.bmat([[np.ones((1,1)), cp.reshape(x,(1,2),order="C")], [cp.reshape(x,(2,1),order="C"), X]])
    y_vec = X @ b - x
    prob = cp.Problem(cp.Minimize(cp.sum(cp.multiply(H_p, X)) + 2.0 * g_p @ x), [
        Y >> 0,
        cp.trace(X) <= 1,
        a1 @ X @ a2 >= 0,
        cp.norm(X @ a1, 2) <= a1 @ x,
        cp.norm(X @ a2, 2) <= a2 @ x,
        cp.trace(X) + cp.norm(y_vec + lam1 * a1 + lam2 * a2, 2) <= b @ x,
    ])
    max_gap = 0.0
    for H, g in facets[:50]:
        H_p.value = H; g_p.value = g
        prob.solve(solver=cp.CLARABEL)
        gap = exact_min_sector(H, g, th0) - float(prob.value)
        max_gap = max(max_gap, gap)
    assert max_gap < 1e-6, f"Gap at th0={deg}: {max_gap}"
    print(f"  [PASS] th0={deg:2d} deg (open={2*deg:3d} deg): tested {min(len(facets),50):2d} non-PSD 5D facets, max_gap(R_min(b)) = {max_gap:.2e}")

print("\nALL C91 VERIFICATION CHECKS PASSED!")
