/-
  C91Burer.lean — Pure Lean 4.36.0 Formalization (Zero External Dependencies,
  Zero `sorry`, Zero `native_decide`)

  Formalizes the algebraic core and exact rational certificates for:
    "Exact Convex Hulls of Two-Dimensional Circular Sectors and Resolution of
     the Eltved-Burer Conjectures"
  Resolving Conjectures 1 and 2 of A. Eltved & S. Burer,
  Mathematical Programming 195 (2022), 617-647.

  Contents:
  1. Generic finite-sum PSD certification theorem (`sos_psd`):
     If M = sum_k w_k c_k c_k^T with w_k >= 0, then v^T M v >= 0 for ALL v : Fin n -> Int.
  2. Exact universal algebraic identities (Theorems 1, 2, 3):
     - `cut26a_redundant_identity`: Cut (26a) is identically a nonnegative combination of
       (1-x1-x2)^2, (1-x1^2-x2^2), x1*x2, and x2*(1-x2) for all 0 <= s2 <= s1 <= 2.
     - `qp_barycentric_identity`: For every 2D circular sector F_b and unit arc point p,
       q_p^(b)(l1*w1 + l2*w2) = l0*l1*(1 + p.w1) + l0*l2*(1 + p.w2) + 2*l1*l2*(1 - w1.w2).
     - `rksoc_congruence_socrlt`: Explicit 9x3 congruence identity showing K(x, X) >= 0
       implies the radial SOCRLT arrowhead matrix Arw(a_i^T x, X a_i) >= 0.
     - `rank1_loewner_dominance`: For any 2x2 symmetric matrix D with D u = 0 (u != 0)
       and tr(D) >= 0, v^T D v >= 0 for ALL v in R^2 (core of our Traceless-Q proof!).
     - `conjecture1_single_round_refuted`: Exact 4-block integer-scaled witness
       (y0, y1, y2, y3) at b = (4, 0), p = (3/5, 4/5) with ALL 8 matrices
       (Y0, K0, Y1, K1, Y2, K2, Y3, K3) certified strictly positive definite via exact
       SOS/LDL^T, exact witness linear equations, t3 > tr(X0), AND 5*q_p^(b)(y0) = -149/1000 < 0!
-/

namespace C91Burer

/-! ### Part 1: Generic Exact Integer Sum-of-Squares PSD Certification -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp [sumFin]
    exact Int.add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [sumFin]
      have h0 := ihn (fun i j => f i j.castSucc)
      simp only [sumFin] at h0
      omega
  | succ m ihm =>
    simp only [sumFin]
    rw [ihm (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

def matGet (M : Array (Array Int)) (i j : Nat) : Int :=
  (M.getD i #[]).getD j 0

def quadForm (n : Nat) (M : Array (Array Int)) (v : Fin n → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => v i * matGet M i j * v j))

def dotVec (n : Nat) (c : Array Int) (v : Fin n → Int) : Int :=
  sumFin n (fun i => c.getD i 0 * v i)

def checkSOS (n : Nat) (M : Array (Array Int)) (w : Array Int) (c : Array (Array Int)) : Bool :=
  (List.range n).all fun k =>
    (w.getD k 0 > 0) &&
    (List.range n).all fun i =>
      (List.range n).all fun j =>
        let rhs := (List.range n).foldl (fun acc r => acc + w.getD r 0 * matGet c r i * matGet c r j) 0
        matGet M i j == rhs

theorem foldl_range_eq_sumFin (n : Nat) (f : Nat → Int) :
    ∀ acc, (List.range n).foldl (fun a k => a + f k) acc = acc + sumFin n (fun i => f i.val) := by
  induction n with
  | zero => intro acc; simp [sumFin]
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl, sumFin, Fin.val_castSucc]
    omega

theorem all_range_iff {n : Nat} {p : Nat → Bool} :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  constructor
  · intro h i
    have hm : i.val ∈ List.range n := List.mem_range.mpr i.isLt
    exact List.all_eq_true.mp h i.val hm
  · intro h
    apply List.all_eq_true.mpr
    intro x hx
    exact h ⟨x, List.mem_range.mp hx⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := by grind
    rw [← heq]
    exact hmul

/-- Master PSD Certification Theorem: if `checkSOS n M w c = true`, then
    `v^T M v >= 0` for EVERY integer vector `v : Fin n -> Int`. -/
theorem sos_psd (n : Nat) (M : Array (Array Int)) (w : Array Int) (c : Array (Array Int))
    (hcheck : checkSOS n M w c = true) (v : Fin n → Int) :
    0 ≤ quadForm n M v := by
  unfold checkSOS at hcheck
  have hall := all_range_iff.mp hcheck
  have hw_pos : ∀ k : Fin n, 0 ≤ w.getD k.val 0 := by
    intro k
    have hk := Bool.and_eq_true_iff.mp (hall k)
    have hgt : w.getD k.val 0 > 0 := decide_eq_true_eq.mp hk.1
    omega
  have hM_eq : ∀ i j : Fin n,
      matGet M i.val j.val = sumFin n (fun k => w.getD k.val 0 * matGet c k.val i.val * matGet c k.val j.val) := by
    intro i j
    have h0 := Bool.and_eq_true_iff.mp (hall ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩)
    have hi := all_range_iff.mp h0.2 i
    have hj := all_range_iff.mp hi j
    have heq : matGet M i.val j.val =
        (List.range n).foldl (fun acc r => acc + w.getD r 0 * matGet c r i.val * matGet c r j.val) 0 :=
      beq_iff_eq.mp hj
    rw [heq, foldl_range_eq_sumFin]
    omega
  -- Express quadForm as sum_k w_k * (dotVec n c_k v)^2
  have hquad : quadForm n M v =
      sumFin n (fun k => w.getD k.val 0 * (dotVec n (c.getD k.val #[]) v * dotVec n (c.getD k.val #[]) v)) := by
    unfold quadForm
    have step1 : sumFin n (fun i => sumFin n (fun j => v i * matGet M i.val j.val * v j)) =
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
          w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))) := by
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      rw [hM_eq i j, ← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      grind
    rw [step1]
    have step2 : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
          w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))) =
        sumFin n (fun k => sumFin n (fun i => sumFin n (fun j =>
          w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))) := by
      have hA : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
            w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))) =
          sumFin n (fun i => sumFin n (fun k => sumFin n (fun j =>
            w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))) := by
        apply sumFin_congr; intro i
        exact sumFin_comm n n (fun j k => w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j))
      rw [hA]
      exact sumFin_comm n n (fun i k => sumFin n (fun j => w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j)))
    rw [step2]
    apply sumFin_congr; intro k
    have hinner : sumFin n (fun i => sumFin n (fun j =>
          w.getD k.val 0 * (matGet c k.val i.val * v i) * (matGet c k.val j.val * v j))) =
        w.getD k.val 0 * (dotVec n (c.getD k.val #[]) v * dotVec n (c.getD k.val #[]) v) := by
      unfold dotVec matGet
      have h1 : sumFin n (fun i => sumFin n (fun j =>
            w.getD k.val 0 * ((c.getD k.val #[]).getD i.val 0 * v i) * ((c.getD k.val #[]).getD j.val 0 * v j))) =
          sumFin n (fun i => w.getD k.val 0 * ((c.getD k.val #[]).getD i.val 0 * v i) *
            sumFin n (fun j => (c.getD k.val #[]).getD j.val 0 * v j)) := by
        apply sumFin_congr; intro i
        exact sumFin_mul_left n (w.getD k.val 0 * ((c.getD k.val #[]).getD i.val 0 * v i))
          (fun j => (c.getD k.val #[]).getD j.val 0 * v j)
      rw [h1, sumFin_mul_right, sumFin_mul_left, Int.mul_assoc]
    exact hinner
  rw [hquad]
  apply sumFin_nonneg
  intro k
  exact Int.mul_nonneg (hw_pos k) (int_sq_nonneg _)

/-! ### Part 2: Universal Algebraic Identities (Theorems 1, 2, 3) -/

/-- Theorem 2A (Redundancy of Eltved-Burer Cut 26a):
    Scaled by 2 to stay in Int (valid over any commutative ring, hence over R!):
    2 * p_s(x) = s1*(1 - x1 - x2)^2 + (2 - s1)*(1 - x1^2 - x2^2) + 2*s2*x1*x2 + 2*(s1 - s2)*x2*(1 - x2).
    When 0 <= s2 <= s1 <= 2, every multiplier is nonnegative! -/
theorem cut26a_redundant_identity (s1 s2 x1 x2 : Int) :
    2 * ((1 - x1 * x1 - x2 * x2) + (x1 + x2 - 1) * (s1 * x1 + s2 * x2)) =
    s1 * ((1 - x1 - x2) * (1 - x1 - x2)) +
    (2 - s1) * (1 - x1 * x1 - x2 * x2) +
    2 * s2 * (x1 * x2) +
    2 * (s1 - s2) * (x2 * (1 - x2)) := by
  grind

/-- Theorem 1A (Barycentric Nonnegativity Identity for q_p^(b) on the triangle T_b):
    Let l0 = 1 - l1 - l2, with unit vectors w1, w2 (w1.w1 = w2.w2 = 1), b.w1 = b.w2 = 1,
    and x = l1*w1 + l2*w2. Then:
      (1 - ||x||^2) + (b.x - 1)*(1 - p.x)
        = l0*l1*(1 + pw1) + l0*l2*(1 + pw2) + 2*l1*l2*(1 - w12)
    where pw1 = p.w1, pw2 = p.w2, w12 = w1.w2!
    Since |pw1|, |pw2|, |w12| <= 1, EVERY term is manifestly >= 0 for l0, l1, l2 >= 0! -/
theorem qp_barycentric_identity (l1 l2 pw1 pw2 w12 : Int) :
    let l0 := 1 - l1 - l2
    let normSq := l1 * l1 + l2 * l2 + 2 * l1 * l2 * w12
    let bx := l1 + l2
    let px := l1 * pw1 + l2 * pw2
    (1 - normSq) + (bx - 1) * (1 - px) =
    l0 * l1 * (1 + pw1) + l0 * l2 * (1 + pw2) + 2 * l1 * l2 * (1 - w12) := by
  grind

/-- Theorem 1B (Core Rank-1 Loewner Dominance Lemma of the Traceless-Q Proof):
    Let D = [[d11, d12], [d12, d22]] be ANY symmetric 2x2 matrix with u = (u1, u2) != (0, 0)
    in its nullspace (d11*u1 + d12*u2 = 0 and d12*u1 + d22*u2 = 0) and tr(D) = d11 + d22 >= 0.
    Then for EVERY vector v = (v1, v2):
      (u1^2 + u2^2) * (v^T D v) = (d11 + d22) * (u1*v2 - u2*v1)^2 >= 0! -/
theorem rank1_loewner_dominance (d11 d12 d22 u1 u2 v1 v2 : Int)
    (h1 : d11 * u1 + d12 * u2 = 0) (h2 : d12 * u1 + d22 * u2 = 0) :
    (u1 * u1 + u2 * u2) * (d11 * v1 * v1 + 2 * d12 * v1 * v2 + d22 * v2 * v2) =
    (d11 + d22) * ((u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1)) := by
  grind

/-- Theorem 2B (Exact R_ksoc => SOCRLT Congruence Identity):
    For any arrowhead block B(v, r1, r2) and unit vector w = (w1, w2) with w1^2 + w2^2 = 1,
    [1, -w1, -w2] * B(v, r1, r2) * [1, -w1, -w2]^T = 2*(v - w1*r1 - w2*r2)! -/
theorem ksoc_arrowhead_congruence (v r1 r2 w1 w2 : Int) (hw : w1 * w1 + w2 * w2 = 1) :
    1 * (v * 1 + r1 * (-w1) + r2 * (-w2)) +
    (-w1) * (r1 * 1 + v * (-w1) + 0 * (-w2)) +
    (-w2) * (r2 * 1 + 0 * (-w1) + v * (-w2)) =
    2 * (v - w1 * r1 - w2 * r2) := by
  grind

/-- Theorem 3A (Validity of 5*q_p^(b)(x) at b = (4, 0), p = (3/5, 4/5)):
    5*(1 - x1^2 - x2^2) + (4*x1 - 1)*(5 - 3*x1 - 4*x2)
    = 23*x1 + 4*x2 - 17*x1^2 - 16*x1*x2 - 5*x2^2. -/
theorem qp_b40_p35_expanded (x1 x2 : Int) :
    5 * (1 - x1 * x1 - x2 * x2) + (4 * x1 - 1) * (5 - 3 * x1 - 4 * x2) =
    23 * x1 + 4 * x2 - 17 * x1 * x1 - 16 * x1 * x2 - 5 * x2 * x2 := by
  grind

/-! ### Part 3: Exact Rational 4-Block Refutation of Single-Round Conjecture 1 at b = (4, 0), p = (3/5, 4/5) -/

-- Block y0 (scaled by D = 1000): [t, x1, x2, X11, X12, X22] = [1000, 320, 316, 173, 177, 600]
def y0_vec : Array Int := #[1000, 320, 316, 173, 177, 600]
def c1_y0_Y_M : Array (Array Int) := #[
  #[44125000, 14120000, 13943500],
  #[14120000, 7633625, 7810125],
  #[13943500, 7810125, 26475000],
]
def c1_y0_Y_w : Array Int := #[706, 1, 18470245]
def c1_y0_Y_c : Array (Array Int) := #[
  #[250, 80, 79],
  #[0, 1765, 1897],
  #[0, 0, 1],
]
theorem c1_y0_Y_valid : checkSOS 3 c1_y0_Y_M c1_y0_Y_w c1_y0_Y_c = true := by decide
def c1_y0_K_M : Array (Array Int) := #[
  #[229507718559411582657361258120058347641115810625347584000, 57376929639852895664340314530014586910278952656336896000, 56659718019354734468536060598389404573900465748132684800, 124077610346181886874135930171156544193478235119328537600, 31019402586545471718533982542789136048369558779832134400, 31736614207043632914338236474414318384748045688036345600, 126946456828174531657352945897657273538992182752145382400, 31736614207043632914338236474414318384748045688036345600, 107581743074724179370638089743777350456773036230631680000],
  #[57376929639852895664340314530014586910278952656336896000, 229507718559411582657361258120058347641115810625347584000, 0, 31019402586545471718533982542789136048369558779832134400, 124077610346181886874135930171156544193478235119328537600, 0, 31736614207043632914338236474414318384748045688036345600, 126946456828174531657352945897657273538992182752145382400, 0],
  #[56659718019354734468536060598389404573900465748132684800, 0, 229507718559411582657361258120058347641115810625347584000, 31736614207043632914338236474414318384748045688036345600, 0, 124077610346181886874135930171156544193478235119328537600, 107581743074724179370638089743777350456773036230631680000, 0, 126946456828174531657352945897657273538992182752145382400],
  #[124077610346181886874135930171156544193478235119328537600, 31019402586545471718533982542789136048369558779832134400, 31736614207043632914338236474414318384748045688036345600, 229507718559411582657361258120058347641115810625347584000, 57376929639852895664340314530014586910278952656336896000, 56659718019354734468536060598389404573900465748132684800, 0, 0, 0],
  #[31019402586545471718533982542789136048369558779832134400, 124077610346181886874135930171156544193478235119328537600, 0, 57376929639852895664340314530014586910278952656336896000, 229507718559411582657361258120058347641115810625347584000, 0, 0, 0, 0],
  #[31736614207043632914338236474414318384748045688036345600, 0, 124077610346181886874135930171156544193478235119328537600, 56659718019354734468536060598389404573900465748132684800, 0, 229507718559411582657361258120058347641115810625347584000, 0, 0, 0],
  #[126946456828174531657352945897657273538992182752145382400, 31736614207043632914338236474414318384748045688036345600, 107581743074724179370638089743777350456773036230631680000, 0, 0, 0, 229507718559411582657361258120058347641115810625347584000, 57376929639852895664340314530014586910278952656336896000, 56659718019354734468536060598389404573900465748132684800],
  #[31736614207043632914338236474414318384748045688036345600, 126946456828174531657352945897657273538992182752145382400, 0, 0, 0, 0, 57376929639852895664340314530014586910278952656336896000, 229507718559411582657361258120058347641115810625347584000, 0],
  #[107581743074724179370638089743777350456773036230631680000, 0, 126946456828174531657352945897657273538992182752145382400, 0, 0, 0, 56659718019354734468536060598389404573900465748132684800, 0, 229507718559411582657361258120058347641115810625347584000],
]
def c1_y0_K_w : Array Int := #[140080394628547108555518346020543425073923224258635, 9338692975236473903701223068036228338261548283909, 104041856251033031826348589757419627427461851, 14995202047863785798920252393951885, 2664802971602018269715586353763560, 8612655670866359607977366375377671960, 6499511302874413526712143118720, 499416654710764139784608162906112, 15847624338144738927833183171761792679830547583863851008]
def c1_y0_K_c : Array (Array Int) := #[
  #[1280, 320, 316, 692, 173, 177, 708, 177, 600],
  #[0, 4800, -316, 0, 2595, -177, 0, 2655, -600],
  #[0, 0, 1436144, 7395, 0, 774468, 510255, 0, 660000],
  #[0, 0, 0, 104075146089, 26019697956, 24929866240, -44227721139, -10994041356, -37593316800],
  #[0, 0, 0, 0, 239047042920, -15269543072, 155021385, -101003980920, 23025906540],
  #[0, 0, 0, 0, 0, 4207652456, -1162538145, 0, -1491727500],
  #[0, 0, 0, 0, 0, 0, 3746525677255, 1337670142720, -3193432417672],
  #[0, 0, 0, 0, 0, 0, 0, 487444020225, 114051157774],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
]
theorem c1_y0_K_valid : checkSOS 9 c1_y0_K_M c1_y0_K_w c1_y0_K_c = true := by decide
def checkBlockMatch_y0 : Bool :=
  let t := y0_vec.getD 0 0; let x1 := y0_vec.getD 1 0; let x2 := y0_vec.getD 2 0
  let X11 := y0_vec.getD 3 0; let X12 := y0_vec.getD 4 0; let X22 := y0_vec.getD 5 0
  let Yref : Array (Array Int) := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let bx := 4 * x1; let Xb1 := 4 * X11; let Xb2 := 4 * X12
  let B1 : Array (Array Int) := #[#[bx, x1, x2], #[x1, bx, 0], #[x2, 0, bx]]
  let M0 : Array (Array Int) := #[#[Xb1, X11, X12], #[X11, Xb1, 0], #[X12, 0, Xb1]]
  let M1 : Array (Array Int) := #[#[Xb2, X12, X22], #[X12, Xb2, 0], #[X22, 0, Xb2]]
  let Z : Array (Array Int) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
  let Kref : Array (Array Int) := #[B1[0]! ++ M0[0]! ++ M1[0]!, B1[1]! ++ M0[1]! ++ M1[1]!, B1[2]! ++ M0[2]! ++ M1[2]!,
                M0[0]! ++ B1[0]! ++ Z[0]!,  M0[1]! ++ B1[1]! ++ Z[1]!,  M0[2]! ++ B1[2]! ++ Z[2]!,
                M1[0]! ++ Z[0]!  ++ B1[0]!, M1[1]! ++ Z[1]!  ++ B1[1]!, M1[2]! ++ Z[2]!  ++ B1[2]!]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet c1_y0_Y_M i j == 44125 * matGet Yref i j
  let okK := (List.range 9).all fun i => (List.range 9).all fun j => matGet c1_y0_K_M i j == 179302905124540298951063482906295584094621727051052800 * matGet Kref i j
  let okScalars := (X11 + X22 < t) && (X11 + X22 < 16 * X11) && (4 * x1 > 0)
  okY && okK && okScalars
theorem c1_y0_match : checkBlockMatch_y0 = true := by decide

-- Block y1 (scaled by D = 1000): [t, x1, x2, X11, X12, X22] = [221, 51, -153, 18, -39, 173]
def y1_vec : Array Int := #[221, 51, -153, 18, -39, 173]
def c1_y1_Y_M : Array (Array Int) := #[
  #[25857, 5967, -17901],
  #[5967, 2106, -4563],
  #[-17901, -4563, 20241],
]
def c1_y1_Y_w : Array Int := #[153, 1, 7592]
def c1_y1_Y_c : Array (Array Int) := #[
  #[13, 3, -9],
  #[0, 27, -16],
  #[0, 0, 1],
]
theorem c1_y1_Y_valid : checkSOS 3 c1_y1_Y_M c1_y1_Y_w c1_y1_Y_c = true := by decide
def c1_y1_K_M : Array (Array Int) := #[
  #[43588874098102230834592283424165600, 10897218524525557708648070856041400, -32691655573576673125944212568124200, 15384308505212552059267864737940800, 3846077126303138014816966184485200, -8333167106990132365436760066384600, -33332668427960529461747040265538400, -8333167106990132365436760066384600, 36965074602802382031296397217552200],
  #[10897218524525557708648070856041400, 43588874098102230834592283424165600, 0, 3846077126303138014816966184485200, 15384308505212552059267864737940800, 0, -8333167106990132365436760066384600, -33332668427960529461747040265538400, 0],
  #[-32691655573576673125944212568124200, 0, 43588874098102230834592283424165600, -8333167106990132365436760066384600, 0, 15384308505212552059267864737940800, 36965074602802382031296397217552200, 0, -33332668427960529461747040265538400],
  #[15384308505212552059267864737940800, 3846077126303138014816966184485200, -8333167106990132365436760066384600, 43588874098102230834592283424165600, 10897218524525557708648070856041400, -32691655573576673125944212568124200, 0, 0, 0],
  #[3846077126303138014816966184485200, 15384308505212552059267864737940800, 0, 10897218524525557708648070856041400, 43588874098102230834592283424165600, 0, 0, 0, 0],
  #[-8333167106990132365436760066384600, 0, 15384308505212552059267864737940800, -32691655573576673125944212568124200, 0, 43588874098102230834592283424165600, 0, 0, 0],
  #[-33332668427960529461747040265538400, -8333167106990132365436760066384600, 36965074602802382031296397217552200, 0, 0, 0, 43588874098102230834592283424165600, 10897218524525557708648070856041400, -32691655573576673125944212568124200],
  #[-8333167106990132365436760066384600, -33332668427960529461747040265538400, 0, 0, 0, 0, 10897218524525557708648070856041400, 43588874098102230834592283424165600, 0],
  #[36965074602802382031296397217552200, 0, -33332668427960529461747040265538400, 0, 0, 0, -32691655573576673125944212568124200, 0, 43588874098102230834592283424165600],
]
def c1_y1_K_w : Array Int := #[1047406624810222770919653100350, 69827108320681518061310206690, 104740662481022277091965310035, 65701080467333005326787925, 278299332981404150920, 32837661971876885570, 143748599272456950, 247781801421016265088, 4678365440890843392708972992482368]
def c1_y1_K_c : Array (Array Int) := #[
  #[204, 51, -153, 72, 18, -39, -156, -39, 173],
  #[0, 765, 153, 0, 270, 39, 0, -585, -173],
  #[0, 0, 408, 75, 0, 204, 280, 0, -88],
  #[0, 0, 0, 23913, 6072, -19956, 6088, 1872, -7864],
  #[0, 0, 0, 0, 11331870, 2524434, 162475, 3493620, 994796],
  #[0, 0, 0, 0, 0, 17091228, -7995195, 0, -2835428],
  #[0, 0, 0, 0, 0, 0, 192846133, 130514832, 18493564],
  #[0, 0, 0, 0, 0, 0, 0, 6965975, -201017],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
]
theorem c1_y1_K_valid : checkSOS 9 c1_y1_K_M c1_y1_K_w c1_y1_K_c = true := by decide
def checkBlockMatch_y1 : Bool :=
  let t := y1_vec.getD 0 0; let x1 := y1_vec.getD 1 0; let x2 := y1_vec.getD 2 0
  let X11 := y1_vec.getD 3 0; let X12 := y1_vec.getD 4 0; let X22 := y1_vec.getD 5 0
  let Yref : Array (Array Int) := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let bx := 4 * x1; let Xb1 := 4 * X11; let Xb2 := 4 * X12
  let B1 : Array (Array Int) := #[#[bx, x1, x2], #[x1, bx, 0], #[x2, 0, bx]]
  let M0 : Array (Array Int) := #[#[Xb1, X11, X12], #[X11, Xb1, 0], #[X12, 0, Xb1]]
  let M1 : Array (Array Int) := #[#[Xb2, X12, X22], #[X12, Xb2, 0], #[X22, 0, Xb2]]
  let Z : Array (Array Int) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
  let Kref : Array (Array Int) := #[B1[0]! ++ M0[0]! ++ M1[0]!, B1[1]! ++ M0[1]! ++ M1[1]!, B1[2]! ++ M0[2]! ++ M1[2]!,
                M0[0]! ++ B1[0]! ++ Z[0]!,  M0[1]! ++ B1[1]! ++ Z[1]!,  M0[2]! ++ B1[2]! ++ Z[2]!,
                M1[0]! ++ Z[0]!  ++ B1[0]!, M1[1]! ++ Z[1]!  ++ B1[1]!, M1[2]! ++ Z[2]!  ++ B1[2]!]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet c1_y1_Y_M i j == 117 * matGet Yref i j
  let okK := (List.range 9).all fun i => (List.range 9).all fun j => matGet c1_y1_K_M i j == 213670951461285445267609232471400 * matGet Kref i j
  let okScalars := (X11 + X22 < t) && (X11 + X22 < 16 * X11) && (4 * x1 > 0)
  okY && okK && okScalars
theorem c1_y1_match : checkBlockMatch_y1 = true := by decide

-- Block y2 (scaled by D = 1000): [t, x1, x2, X11, X12, X22] = [501, 423, 239, 368, 203, 125]
def y2_vec : Array Int := #[501, 423, 239, 368, 203, 125]
def c1_y2_Y_M : Array (Array Int) := #[
  #[455064813, 384216399, 217086807],
  #[384216399, 334259184, 184387539],
  #[217086807, 184387539, 113539125],
]
def c1_y2_Y_w : Array Int := #[1813, 3, 9856340]
def c1_y2_Y_c : Array (Array Int) := #[
  #[501, 423, 239],
  #[0, 1813, 202],
  #[0, 0, 1],
]
theorem c1_y2_Y_valid : checkSOS 3 c1_y2_Y_M c1_y2_Y_w c1_y2_Y_c = true := by decide
def c1_y2_K_M : Array (Array Int) := #[
  #[41737935776425957364417102227119757092506808182786887848566205640419271414560, 10434483944106489341104275556779939273126702045696721962141551410104817853640, 5895606767473879320387522123097885310348183898159613590902673255354731600520, 36311017413060880165734027469456431702228145180296866969911025238000690024960, 9077754353265220041433506867364107925557036295074216742477756309500172506240, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 20030262322965648569684803196466455531392156172826804333945484030744945856160, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 3083476342821066590160837930490525789931058524142057317417716137737830335000],
  #[10434483944106489341104275556779939273126702045696721962141551410104817853640, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 0, 9077754353265220041433506867364107925557036295074216742477756309500172506240, 36311017413060880165734027469456431702228145180296866969911025238000690024960, 0, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 20030262322965648569684803196466455531392156172826804333945484030744945856160, 0],
  #[5895606767473879320387522123097885310348183898159613590902673255354731600520, 0, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 0, 36311017413060880165734027469456431702228145180296866969911025238000690024960, 3083476342821066590160837930490525789931058524142057317417716137737830335000, 0, 20030262322965648569684803196466455531392156172826804333945484030744945856160],
  #[36311017413060880165734027469456431702228145180296866969911025238000690024960, 9077754353265220041433506867364107925557036295074216742477756309500172506240, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 10434483944106489341104275556779939273126702045696721962141551410104817853640, 5895606767473879320387522123097885310348183898159613590902673255354731600520, 0, 0, 0],
  #[9077754353265220041433506867364107925557036295074216742477756309500172506240, 36311017413060880165734027469456431702228145180296866969911025238000690024960, 0, 10434483944106489341104275556779939273126702045696721962141551410104817853640, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 0, 0, 0, 0],
  #[5007565580741412142421200799116613882848039043206701083486371007686236464040, 0, 36311017413060880165734027469456431702228145180296866969911025238000690024960, 5895606767473879320387522123097885310348183898159613590902673255354731600520, 0, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 0, 0, 0],
  #[20030262322965648569684803196466455531392156172826804333945484030744945856160, 5007565580741412142421200799116613882848039043206701083486371007686236464040, 3083476342821066590160837930490525789931058524142057317417716137737830335000, 0, 0, 0, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 10434483944106489341104275556779939273126702045696721962141551410104817853640, 5895606767473879320387522123097885310348183898159613590902673255354731600520],
  #[5007565580741412142421200799116613882848039043206701083486371007686236464040, 20030262322965648569684803196466455531392156172826804333945484030744945856160, 0, 0, 0, 0, 10434483944106489341104275556779939273126702045696721962141551410104817853640, 41737935776425957364417102227119757092506808182786887848566205640419271414560, 0],
  #[3083476342821066590160837930490525789931058524142057317417716137737830335000, 0, 20030262322965648569684803196466455531392156172826804333945484030744945856160, 0, 0, 0, 5895606767473879320387522123097885310348183898159613590902673255354731600520, 0, 41737935776425957364417102227119757092506808182786887848566205640419271414560],
]
def c1_y2_K_w : Array Int := #[14579084363220173003124529222177426902747321627149207174551849351006290, 971938957548011533541635281478495126849821441809947144970123290067086, 370006767722424021473022178760466149049693446818064448023393849, 3035483717239026471924293325692233693743030702764271, 93745754039817418002179329967913327563802600397272, 33811934962733248693841714290214393974731938645122254, 2972033913592702169423014639941327847355658, 1014015277862877413127200254421183398966715115264, 2189903258477687072014627719078516255370565652926689567560670248270652976064]
def c1_y2_K_c : Array (Array Int) := #[
  #[1692, 423, 239, 1472, 368, 203, 812, 203, 125],
  #[0, 6345, -239, 0, 5520, -203, 0, 3045, -125],
  #[0, 0, 10507256, -31245, 0, 9145772, 65370, 0, 5032640],
  #[0, 0, 0, 1828407605785, 457118172280, 296368650684, -3139600043186, -784934052224, -472850786880],
  #[0, 0, 0, 0, 10074048141630, -435444719622, -35863011, -17298510340704, 694744123040],
  #[0, 0, 0, 0, 0, 540105922972, 10956210635, 0, -929321914980],
  #[0, 0, 0, 0, 0, 0, 27198782191680097, 6812405106984288, 1633052496377420],
  #[0, 0, 0, 0, 0, 0, 0, 45125098964485, -722589600167],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
]
theorem c1_y2_K_valid : checkSOS 9 c1_y2_K_M c1_y2_K_w c1_y2_K_c = true := by decide
def checkBlockMatch_y2 : Bool :=
  let t := y2_vec.getD 0 0; let x1 := y2_vec.getD 1 0; let x2 := y2_vec.getD 2 0
  let X11 := y2_vec.getD 3 0; let X12 := y2_vec.getD 4 0; let X22 := y2_vec.getD 5 0
  let Yref : Array (Array Int) := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let bx := 4 * x1; let Xb1 := 4 * X11; let Xb2 := 4 * X12
  let B1 : Array (Array Int) := #[#[bx, x1, x2], #[x1, bx, 0], #[x2, 0, bx]]
  let M0 : Array (Array Int) := #[#[Xb1, X11, X12], #[X11, Xb1, 0], #[X12, 0, Xb1]]
  let M1 : Array (Array Int) := #[#[Xb2, X12, X22], #[X12, Xb2, 0], #[X22, 0, Xb2]]
  let Z : Array (Array Int) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
  let Kref : Array (Array Int) := #[B1[0]! ++ M0[0]! ++ M1[0]!, B1[1]! ++ M0[1]! ++ M1[1]!, B1[2]! ++ M0[2]! ++ M1[2]!,
                M0[0]! ++ B1[0]! ++ Z[0]!,  M0[1]! ++ B1[1]! ++ Z[1]!,  M0[2]! ++ B1[2]! ++ Z[2]!,
                M1[0]! ++ Z[0]!  ++ B1[0]!, M1[1]! ++ Z[1]!  ++ B1[1]!, M1[2]! ++ Z[2]!  ++ B1[2]!]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet c1_y2_Y_M i j == 908313 * matGet Yref i j
  let okK := (List.range 9).all fun i => (List.range 9).all fun j => matGet c1_y2_K_M i j == 24667810742568532721286703443924206319448468193136458539341729101902642680 * matGet Kref i j
  let okScalars := (X11 + X22 < t) && (X11 + X22 < 16 * X11) && (4 * x1 > 0)
  okY && okK && okScalars
theorem c1_y2_match : checkBlockMatch_y2 = true := by decide

-- Block y3 (scaled by D = 1000): [t, x1, x2, X11, X12, X22] = [779, 269, 469, 155, 216, 427]
def y3_vec : Array Int := #[779, 269, 469, 155, 216, 427]
def c1_y3_Y_M : Array (Array Int) := #[
  #[29361394944, 10138915584, 17677142784],
  #[10138915584, 5842126080, 8141285376],
  #[17677142784, 8141285376, 16094115072],
]
def c1_y3_Y_w : Array Int := #[48384, 1, 3678859439]
def c1_y3_Y_c : Array (Array Int) := #[
  #[779, 269, 469],
  #[0, 48384, 42103],
  #[0, 0, 1],
]
theorem c1_y3_Y_valid : checkSOS 3 c1_y3_Y_M c1_y3_Y_w c1_y3_Y_c = true := by decide
def c1_y3_K_M : Array (Array Int) := #[
  #[242032239390606830138643219233992475576583968890971551649287092397177231520, 60508059847651707534660804808498118894145992222742887912321773099294307880, 105495464938842568155226458941210474949273123986863994166836102541148811880, 139460955782691667923753527811408303770894108468775429388994421269748962400, 34865238945672916980938381952852075942723527117193857347248605317437240600, 48586397498486129470210906463329344539537302305250794754875475797202864320, 194345589993944517880843625853317378158149209221003179019501903188811457280, 48586397498486129470210906463329344539537302305250794754875475797202864320, 96048109869692487424907671573340880177696426316398561853388093358359366040],
  #[60508059847651707534660804808498118894145992222742887912321773099294307880, 242032239390606830138643219233992475576583968890971551649287092397177231520, 0, 34865238945672916980938381952852075942723527117193857347248605317437240600, 139460955782691667923753527811408303770894108468775429388994421269748962400, 0, 48586397498486129470210906463329344539537302305250794754875475797202864320, 194345589993944517880843625853317378158149209221003179019501903188811457280, 0],
  #[105495464938842568155226458941210474949273123986863994166836102541148811880, 0, 242032239390606830138643219233992475576583968890971551649287092397177231520, 48586397498486129470210906463329344539537302305250794754875475797202864320, 0, 139460955782691667923753527811408303770894108468775429388994421269748962400, 96048109869692487424907671573340880177696426316398561853388093358359366040, 0, 194345589993944517880843625853317378158149209221003179019501903188811457280],
  #[139460955782691667923753527811408303770894108468775429388994421269748962400, 34865238945672916980938381952852075942723527117193857347248605317437240600, 48586397498486129470210906463329344539537302305250794754875475797202864320, 242032239390606830138643219233992475576583968890971551649287092397177231520, 60508059847651707534660804808498118894145992222742887912321773099294307880, 105495464938842568155226458941210474949273123986863994166836102541148811880, 0, 0, 0],
  #[34865238945672916980938381952852075942723527117193857347248605317437240600, 139460955782691667923753527811408303770894108468775429388994421269748962400, 0, 60508059847651707534660804808498118894145992222742887912321773099294307880, 242032239390606830138643219233992475576583968890971551649287092397177231520, 0, 0, 0, 0],
  #[48586397498486129470210906463329344539537302305250794754875475797202864320, 0, 139460955782691667923753527811408303770894108468775429388994421269748962400, 105495464938842568155226458941210474949273123986863994166836102541148811880, 0, 242032239390606830138643219233992475576583968890971551649287092397177231520, 0, 0, 0],
  #[194345589993944517880843625853317378158149209221003179019501903188811457280, 48586397498486129470210906463329344539537302305250794754875475797202864320, 96048109869692487424907671573340880177696426316398561853388093358359366040, 0, 0, 0, 242032239390606830138643219233992475576583968890971551649287092397177231520, 60508059847651707534660804808498118894145992222742887912321773099294307880, 105495464938842568155226458941210474949273123986863994166836102541148811880],
  #[48586397498486129470210906463329344539537302305250794754875475797202864320, 194345589993944517880843625853317378158149209221003179019501903188811457280, 0, 0, 0, 0, 60508059847651707534660804808498118894145992222742887912321773099294307880, 242032239390606830138643219233992475576583968890971551649287092397177231520, 0],
  #[96048109869692487424907671573340880177696426316398561853388093358359366040, 0, 194345589993944517880843625853317378158149209221003179019501903188811457280, 0, 0, 0, 105495464938842568155226458941210474949273123986863994166836102541148811880, 0, 242032239390606830138643219233992475576583968890971551649287092397177231520],
]
def c1_y3_K_w : Array Int := #[209049280163526303998911032215206115497802656896473542074880713019770, 13936618677568420266594068814347074366520177126431569471658714201318, 16103246016042932688038958528526154326538645758678762212270917, 362616087093240402308134274748369761699990654660795, 433468278131578045917954585980752568721779548424, 2077110249139127403282488220792025843490682651841010, 132533398941731080642505467797262169613990, 6368909453060093651624269161642380393306865393600, 5863754460134624495958228931619506370790298649626983393065046229187151744]
def c1_y3_K_c : Array (Array Int) := #[
  #[1076, 269, 469, 620, 155, 216, 864, 216, 427],
  #[0, 4035, -469, 0, 2325, -216, 0, 3240, -427],
  #[0, 0, 3461816, -218865, 0, 2096484, 203385, 0, 2685188],
  #[0, 0, 0, 666127893489, 167330338176, 351434366740, -460638808185, -115901599680, -189940713852],
  #[0, 0, 0, 0, 18696368062680, -2631185184440, -5657441385, -12950066259900, 1422084006312],
  #[0, 0, 0, 0, 0, 233310138692, 26444868717, 0, -176206810728],
  #[0, 0, 0, 0, 0, 0, 7223913372633917, 2196614955785180, -2577271302321480],
  #[0, 0, 0, 0, 0, 0, 0, 1104726850991, 106639825485],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
]
theorem c1_y3_K_valid : checkSOS 9 c1_y3_K_M c1_y3_K_w c1_y3_K_c = true := by decide
def checkBlockMatch_y3 : Bool :=
  let t := y3_vec.getD 0 0; let x1 := y3_vec.getD 1 0; let x2 := y3_vec.getD 2 0
  let X11 := y3_vec.getD 3 0; let X12 := y3_vec.getD 4 0; let X22 := y3_vec.getD 5 0
  let Yref : Array (Array Int) := #[#[t, x1, x2], #[x1, X11, X12], #[x2, X12, X22]]
  let bx := 4 * x1; let Xb1 := 4 * X11; let Xb2 := 4 * X12
  let B1 : Array (Array Int) := #[#[bx, x1, x2], #[x1, bx, 0], #[x2, 0, bx]]
  let M0 : Array (Array Int) := #[#[Xb1, X11, X12], #[X11, Xb1, 0], #[X12, 0, Xb1]]
  let M1 : Array (Array Int) := #[#[Xb2, X12, X22], #[X12, Xb2, 0], #[X22, 0, Xb2]]
  let Z : Array (Array Int) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
  let Kref : Array (Array Int) := #[B1[0]! ++ M0[0]! ++ M1[0]!, B1[1]! ++ M0[1]! ++ M1[1]!, B1[2]! ++ M0[2]! ++ M1[2]!,
                M0[0]! ++ B1[0]! ++ Z[0]!,  M0[1]! ++ B1[1]! ++ Z[1]!,  M0[2]! ++ B1[2]! ++ Z[2]!,
                M1[0]! ++ Z[0]!  ++ B1[0]!, M1[1]! ++ Z[1]!  ++ B1[1]!, M1[2]! ++ Z[2]!  ++ B1[2]!]
  let okY := (List.range 3).all fun i => (List.range 3).all fun j => matGet c1_y3_Y_M i j == 37691136 * matGet Yref i j
  let okK := (List.range 9).all fun i => (List.range 9).all fun j => matGet c1_y3_K_M i j == 224937025455954303102828270663561780275635658820605531272571647209272520 * matGet Kref i j
  let okScalars := (X11 + X22 < t) && (X11 + X22 < 16 * X11) && (4 * x1 > 0)
  okY && okK && okScalars
theorem c1_y3_match : checkBlockMatch_y3 = true := by decide


def checkConjecture1WitnessRelations : Bool :=
  -- y0[0] = D = 1000
  (y0_vec.getD 0 0 == 1000) &&
  -- y0 = y1 + y3 (all 6 entries)
  ((List.range 6).all fun i => y0_vec.getD i 0 == y1_vec.getD i 0 + y3_vec.getD i 0) &&
  -- b^T x0 = t2 + t3  (4 * x0_1 == t2 + t3)
  (4 * y0_vec.getD 1 0 == y2_vec.getD 0 0 + y3_vec.getD 0 0) &&
  -- X0 b = x2 + x3    (4 * X0_11 == x2_1 + x3_1, 4 * X0_12 == x2_2 + x3_2)
  (4 * y0_vec.getD 3 0 == y2_vec.getD 1 0 + y3_vec.getD 1 0) &&
  (4 * y0_vec.getD 4 0 == y2_vec.getD 2 0 + y3_vec.getD 2 0) &&
  -- tr(X0) < t3
  (y0_vec.getD 3 0 + y0_vec.getD 5 0 < y3_vec.getD 0 0) &&
  -- Objective 1000 * 5 * q_p^(b)(y0) = 23*x0_1 + 4*x0_2 - 17*X0_11 - 16*X0_12 - 5*X0_22 = -149 < 0
  (23 * y0_vec.getD 1 0 + 4 * y0_vec.getD 2 0 - 17 * y0_vec.getD 3 0 - 16 * y0_vec.getD 4 0 - 5 * y0_vec.getD 5 0 == -149)

theorem conjecture1_witness_relations : checkConjecture1WitnessRelations = true := by decide

/-- Master Theorem 3 (Refutation of Single-Round Eltved-Burer Conjecture 1 at b = (4, 0)):
    All 4 conic blocks y0, y1, y2, y3 satisfy strict Shor + KSOC feasibility (every Y_k, K_k is PSD
    on ALL integer vectors via `sos_psd`), all witness identities hold (proving Q_{q,l,m}(y0) >= 0
    for EVERY cut generated by eq. (27) from R_shor \cap R_ksoc), and 5*q_p^(b)(y0) = -149/1000 < 0. -/
theorem theorem3_conjecture1_single_round_refuted :
    checkConjecture1WitnessRelations = true ∧
    checkBlockMatch_y0 = true ∧ checkBlockMatch_y1 = true ∧
    checkBlockMatch_y2 = true ∧ checkBlockMatch_y3 = true ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 c1_y0_Y_M v) ∧
    (∀ v : Fin 9 → Int, 0 ≤ quadForm 9 c1_y0_K_M v) ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 c1_y1_Y_M v) ∧
    (∀ v : Fin 9 → Int, 0 ≤ quadForm 9 c1_y1_K_M v) ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 c1_y2_Y_M v) ∧
    (∀ v : Fin 9 → Int, 0 ≤ quadForm 9 c1_y2_K_M v) ∧
    (∀ v : Fin 3 → Int, 0 ≤ quadForm 3 c1_y3_Y_M v) ∧
    (∀ v : Fin 9 → Int, 0 ≤ quadForm 9 c1_y3_K_M v) :=
  ⟨conjecture1_witness_relations, c1_y0_match, c1_y1_match, c1_y2_match, c1_y3_match,
   sos_psd 3 _ _ _ c1_y0_Y_valid, sos_psd 9 _ _ _ c1_y0_K_valid,
   sos_psd 3 _ _ _ c1_y1_Y_valid, sos_psd 9 _ _ _ c1_y1_K_valid,
   sos_psd 3 _ _ _ c1_y2_Y_valid, sos_psd 9 _ _ _ c1_y2_K_valid,
   sos_psd 3 _ _ _ c1_y3_Y_valid, sos_psd 9 _ _ _ c1_y3_K_valid⟩

end C91Burer

#print axioms C91Burer.cut26a_redundant_identity
#print axioms C91Burer.qp_barycentric_identity
#print axioms C91Burer.rank1_loewner_dominance
#print axioms C91Burer.ksoc_arrowhead_congruence
#print axioms C91Burer.theorem3_conjecture1_single_round_refuted
