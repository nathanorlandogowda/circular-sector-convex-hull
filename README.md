# Exact Convex Hulls of Two-Dimensional Circular Sectors and Resolution of the Eltved–Burer Conjectures

**Author:** Nathan Orlando Gowda (Universitas Padjadjaran, `nathan25002@mail.unpad.ac.id`, ORCID `0009-0008-6953-8905`)

Accompanying manuscript, pure Lean 4 formalization, and exact rational certificates for:

> **N. O. Gowda**, *Exact Convex Hulls of Two-Dimensional Circular Sectors and Resolution of the Eltved–Burer Conjectures* (2026).

## Main Results

Resolves both open conjectures of A. Eltved and S. Burer (*Mathematical Programming* **195**, 617–647, 2022; `doi:10.1007/s10107-021-01737-9`) for $F_b = \{x \in \mathbb{R}^2 : \|x\| \le 1,\; \|x\| \le b^T x\}$ ($\|b\| > 1$):

1. **Theorem 1 (Exact Compact Convex Hull for Every 2D Circular Sector):** For *every* $b \in \mathbb{R}^2$ with $\|b\| > 1$ (acute, right, or obtuse), $G(F_b) = R_{\min}(b)$ via a compact, cutting-plane-free relaxation needing only the $3\times 3$ Shor PSD constraint, $\mathrm{tr}(X) \le 1$, $a_1^T X a_2 \ge 0$, two 2D radial SOCRLT constraints $\|Xa_i\|_2 \le a_i^T x$, and one 2D support-function SOC cut $\mathrm{tr}(X) + \sigma_{A_b}(Xb - x) \le b^T x$. Proved completely by hand via a Single-$p$ bijection and a Traceless-$Q_1, Q_2$ rank-one Loewner dominance argument.
2. **Theorem 2 (Proof and Strengthening of Conjecture 2):** Specializing to the quarter-disk ($b = e$) proves Eltved–Burer Conjecture 2 (`R_shor ∩ R_ksoc ∩ (26) = G`) and strictly strengthens it: both the $9\times 9$ Kronecker matrix `R_ksoc` (beyond the two 2D SOCRLT cuts) and the first slab cut `(26a)` are redundant, while the two SOCRLT constraints and cut `(26b)` are strictly indispensable.
3. **Theorem 3 (Sharp Phase Transition for Conjecture 1 at $\|b\| = \sqrt{2}$):**
   - For all acute and right sectors ($\|b\| \ge \sqrt{2}$, opening angle $\le 90^\circ$): single-round `R_shor ∩ R_ksoc ∩ R_cuts^(1) = G(F_b)` holds (even using linear slab cuts alone).
   - For obtuse sectors ($1 < \|b\| < \sqrt{2}$, opening angle $> 90^\circ$): single-round `R_cuts^(1)` strictly fails to capture $G(F_b)$, certified by an exact rational 4-block witness at $b = (4, 0)$, $p = (3/5, 4/5)$ with $q_p^{(b)}(y_0) = -149/5000 < 0$.

## Repository Contents

- `paper/gowda_circular_sector_convex_hull.pdf` — Compiled manuscript (and `paper/paper.tex`).
- `lean/C91Burer.lean` — Pure Lean 4.36.0 formalization (zero external dependencies, zero `sorry`, zero `native_decide`) of the core algebraic identities (`cut26a_redundant_identity`, `qp_barycentric_identity`, `rank1_loewner_dominance`, `ksoc_arrowhead_congruence`) and the exact 8-matrix SOS/$LDL^T$ proof of `theorem3_conjecture1_single_round_refuted`.
- `lean/C91Mut.lean` — Pure Lean 4.36.0 indispensability controls (`mut1_drop_cut26b`, `mut2_drop_socrlt`).
- `code/verify_c91.py` — Independent SymPy, exact `Fraction` $LDL^T$, and CLARABEL cross-verification script.
- `certificates/certificates_c91.json` — Exact rational witnesses for Theorem 3 and both mutation controls.
- `SHA256SUMS.txt` — Cryptographic checksums of all release artifacts.

## Reproducing All Checks

```bash
python code/verify_c91.py
lean -o lean/C91Burer.olean lean/C91Burer.lean
LEAN_PATH=lean lean lean/C91Mut.lean
```
