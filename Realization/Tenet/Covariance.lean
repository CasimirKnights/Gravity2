import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Covariance — the source-metric equation has no preferred axes

* `selection_covariant` (any ring): if `H C H = J C J` and the frame change `M` (inverse `Mi`) with transpose `N` (inverse `Ni`)
  preserves the pairing, `N J M = J`, then `H′ = Ni H Mi` solves the equation for `C′ = M C N`.
* `constraint_covariant` (any ring): the same frame change maps `H J H = J` to `H′ J H′ = J`.
* `wedge_preserves_pairing` (any commutative ring): for every 4 × 4 matrix `A`, its action on two-forms `Λ²A`
  (`wedge2 A`, entry `(I, L)` the 2 × 2 minor of `A` on rows `pairIdx I`, columns `pairIdx L`) satisfies
  `(Λ²A)ᵀ J (Λ²A) = det A · J` as an equality of 6 × 6 matrices, with `det` Mathlib's `Matrix.det` and `J` (`Jwedge`)
  the wedge pairing ε_abcd on (01, 02, 03, 12, 13, 23) (`Jwedge_eq_levi_civita`). So every frame change of
  determinant one — rotations, boosts, shears — preserves `J` (`wedge_frame_preserves`).
* `wedge2_one`, `wedge2_mul`: `Λ²` sends `1` to `1` and products to products.
* `selection_frame_covariant`: `selection_covariant` at `M = Λ²A`, `N = (Λ²A)ᵀ`, `Mi = Λ²B`, `Ni = (Λ²B)ᵀ`, for `A` of
  determinant one with two-sided inverse `B`.
* `wedge2_scalar`, `wedge_scalar_pairing`: `A = t · 1` acts on two-forms as `t² · 1` and multiplies the pairing by `t⁴`.
Together: a solution in one frame is a solution in every determinant-one frame; the equation singles out no axis.
This is a statement about the equation and its selection map, not about a lattice that discretises it.

Added 2026-12-16 (the audit of that day, drafts D18 and D19; the file's earlier theorems unchanged):
* `Jwedge_mul_self`, `Jwedge_transpose` : the actual pairing has `J * J = 1` and `Jᵀ = J`, the hypotheses every
  ring theorem of `StressBalance` and `Lorentzian` takes; `Jwedge_conj_apply` gives `J C J` entry by entry
  (`jpart`, `jsgn`); `Jwedge_one_four` exhibits a `-1` entry.
* `wedge2_transpose`, `wedge2_smul` : `Λ²(Aᵀ) = (Λ²A)ᵀ` and `Λ²(t • A) = t² • Λ²A`, used by the two-form metric
  (`KernelSign.twoFormMetric`) and by the selection map (`Selection.Hsel_frame`).
* `uniform_shear_invariant` : a uniform frame change leaves the action density `Tr(H C)` unchanged. The same on the
  selected geometry and its scale: `Selection.uniform_shear_response`. The response kernel `K` as a Fourier sum is
  not defined in Lean; "K(0) = 0" is stated through these two theorems.
-/

namespace Realization.Tenet.Covariance

section NonComm
variable {R : Type*} [Ring R]

theorem selection_covariant (H C J M Mi N Ni : R) (hM : M * Mi = 1) (hM' : Mi * M = 1) (hN : N * Ni = 1) (hN' : Ni * N = 1)
    (hNJM : N * J * M = J) (h : H * C * H = J * C * J) :
    (Ni * H * Mi) * (M * C * N) * (Ni * H * Mi) = J * (M * C * N) * J := by
  have hJM : J * M = Ni * J := by
    calc J * M = (Ni * N) * J * M := by rw [hN', one_mul]
      _ = Ni * (N * J * M) := by simp only [mul_assoc]
      _ = Ni * J := by rw [hNJM]
  have hNJ : N * J = J * Mi := by
    calc N * J = N * J * (M * Mi) := by rw [hM, mul_one]
      _ = (N * J * M) * Mi := by simp only [mul_assoc]
      _ = J * Mi := by rw [hNJM]
  calc (Ni * H * Mi) * (M * C * N) * (Ni * H * Mi)
      = Ni * H * (Mi * M) * C * (N * Ni) * H * Mi := by simp only [mul_assoc]
    _ = Ni * (H * C * H) * Mi := by rw [hM', hN]; simp only [mul_one, mul_assoc]
    _ = (Ni * J) * C * (J * Mi) := by rw [h]; simp only [mul_assoc]
    _ = J * (M * C * N) * J := by rw [← hJM, ← hNJ]; simp only [mul_assoc]

theorem constraint_covariant (H J M Mi N Ni : R) (hM : M * Mi = 1) (hN : N * Ni = 1) (hN' : Ni * N = 1)
    (hNJM : N * J * M = J) (hJJ : J * J = 1) (h : H * J * H = J) :
    (Ni * H * Mi) * J * (Ni * H * Mi) = J := by
  have hJ' : Ni * J * Mi = J := by
    calc Ni * J * Mi = Ni * (N * J * M) * Mi := by rw [hNJM]
      _ = (Ni * N) * J * (M * Mi) := by simp only [mul_assoc]
      _ = J := by rw [hN', hM, one_mul, mul_one]
  have e0 : N * J * M * (Mi * J * Ni) = 1 := by
    calc N * J * M * (Mi * J * Ni) = N * J * (M * Mi) * J * Ni := by simp only [mul_assoc]
      _ = N * (J * J) * Ni := by rw [hM, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hJJ, mul_one, hN]
  rw [hNJM] at e0
  have hMJN : Mi * J * Ni = J := by
    calc Mi * J * Ni = (J * J) * (Mi * J * Ni) := by rw [hJJ, one_mul]
      _ = J * (J * (Mi * J * Ni)) := by rw [mul_assoc]
      _ = J := by rw [e0, mul_one]
  calc (Ni * H * Mi) * J * (Ni * H * Mi) = Ni * H * (Mi * J * Ni) * H * Mi := by simp only [mul_assoc]
    _ = Ni * (H * J * H) * Mi := by rw [hMJN]; simp only [mul_assoc]
    _ = J := by rw [h, hJ']

/-- The equation does not see the scale of `C`: a solution for `C` is a solution for `s C`. That the SELECTED
geometry is unchanged, `H(sC) = H(C)`, needs the uniqueness of the positive solution and is
`Selection.Hsel_smul` (2026-12-16). -/
theorem scale_blind (H C J s : R) (hs : ∀ x : R, s * x = x * s) (h : H * C * H = J * C * J) :
    H * (s * C) * H = J * (s * C) * J := by
  calc H * (s * C) * H = (H * s) * C * H := by simp only [mul_assoc]
    _ = s * (H * C * H) := by rw [← hs H]; simp only [mul_assoc]
    _ = s * (J * C * J) := by rw [h]
    _ = (J * s) * C * J := by rw [← hs J]; simp only [mul_assoc]
    _ = J * (s * C) * J := by simp only [mul_assoc]

end NonComm

section Comm
variable {K : Type*} [CommRing K]
open scoped Matrix

/-- The six index pairs `(a, b)`, `a < b`, in the order (01, 02, 03, 12, 13, 23) — `PAIRS` in
`python_algos/sedenion_sm/total_stress_balance.py`. -/
def pairIdx : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- `Λ²A`, the action of a 4 × 4 matrix on two-forms: entry `(I, L)` is the 2 × 2 minor of `A` on rows
`(a, b) = pairIdx I` and columns `(c, d) = pairIdx L`, `A a c * A b d - A a d * A b c`. This is the convention of
`C2(m)[p, q] = m[a, c] m[b, d] − m[a, d] m[b, c]`, `(a, b) = PAIRS[p]`, `(c, d) = PAIRS[q]`, in
`total_stress_balance.py` (used there as `lam2` in `three_projections.py`). -/
def wedge2 (A : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun I L =>
    A (pairIdx I).1 (pairIdx L).1 * A (pairIdx I).2 (pairIdx L).2
      - A (pairIdx I).1 (pairIdx L).2 * A (pairIdx I).2 (pairIdx L).1

/-- The wedge pairing on two-forms, `J_{(ab),(cd)} = ε_abcd` with `ε_0123 = +1`: the nonzero entries are
`(01, 23) = (23, 01) = +1`, `(02, 13) = (13, 02) = −1`, `(03, 12) = (12, 03) = +1`. The same matrix as `J` in
`total_stress_balance.py` (`J[0,5] = J[5,0] = 1, J[1,4] = J[4,1] = −1, J[2,3] = J[3,2] = 1`). -/
def Jwedge : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0]

/-- Laplace expansion of Mathlib's `Matrix.det` for a 4 × 4 matrix along row 0. -/
theorem det_four (A : Matrix (Fin 4) (Fin 4) K) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- `Jwedge` is the Levi-Civita symbol on index pairs: entry `(I, L)`, with `(a, b) = pairIdx I`, `(c, d) = pairIdx L`,
is the determinant of the 4 × 4 matrix whose rows are the unit vectors `e_a, e_b, e_c, e_d`, i.e. `ε_abcd`. -/
theorem Jwedge_eq_levi_civita (I L : Fin 6) :
    (Jwedge : Matrix (Fin 6) (Fin 6) K) I L =
      (Matrix.of ![(1 : Matrix (Fin 4) (Fin 4) K) (pairIdx I).1, (1 : Matrix (Fin 4) (Fin 4) K) (pairIdx I).2,
        (1 : Matrix (Fin 4) (Fin 4) K) (pairIdx L).1, (1 : Matrix (Fin 4) (Fin 4) K) (pairIdx L).2]).det := by
  rw [det_four]
  fin_cases I <;> fin_cases L <;> simp [Jwedge, pairIdx, Matrix.one_apply]

/-- For every 4 × 4 matrix `A` over a commutative ring, `(Λ²A)ᵀ J (Λ²A) = det A · J`. -/
theorem wedge_preserves_pairing (A : Matrix (Fin 4) (Fin 4) K) :
    (wedge2 A)ᵀ * Jwedge * wedge2 A = A.det • Jwedge := by
  rw [det_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, wedge2, Jwedge, pairIdx] <;> ring

/-- Every frame change of determinant one preserves the wedge pairing. -/
theorem wedge_frame_preserves (A : Matrix (Fin 4) (Fin 4) K) (h : A.det = 1) :
    (wedge2 A)ᵀ * Jwedge * wedge2 A = Jwedge := by
  rw [wedge_preserves_pairing, h, one_smul]

theorem wedge2_one : wedge2 (1 : Matrix (Fin 4) (Fin 4) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedge2, pairIdx, Matrix.one_apply]

theorem wedge2_mul (A B : Matrix (Fin 4) (Fin 4) K) : wedge2 (A * B) = wedge2 A * wedge2 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wedge2, pairIdx, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- A solution in one frame is a solution in every determinant-one frame: if `A` has determinant one and two-sided
inverse `B`, and `H C H = J C J`, then `H′ = (Λ²B)ᵀ H (Λ²B)` solves the equation for `C′ = (Λ²A) C (Λ²A)ᵀ`. -/
theorem selection_frame_covariant (A B : Matrix (Fin 4) (Fin 4) K) (hAB : A * B = 1) (hBA : B * A = 1)
    (hdet : A.det = 1) (H C : Matrix (Fin 6) (Fin 6) K) (h : H * C * H = Jwedge * C * Jwedge) :
    ((wedge2 B)ᵀ * H * wedge2 B) * (wedge2 A * C * (wedge2 A)ᵀ) * ((wedge2 B)ᵀ * H * wedge2 B) =
      Jwedge * (wedge2 A * C * (wedge2 A)ᵀ) * Jwedge := by
  have hM : wedge2 A * wedge2 B = 1 := by rw [← wedge2_mul, hAB, wedge2_one]
  have hM' : wedge2 B * wedge2 A = 1 := by rw [← wedge2_mul, hBA, wedge2_one]
  have hN : (wedge2 A)ᵀ * (wedge2 B)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM', Matrix.transpose_one]
  have hN' : (wedge2 B)ᵀ * (wedge2 A)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
  exact selection_covariant H C Jwedge (wedge2 A) (wedge2 B) (wedge2 A)ᵀ (wedge2 B)ᵀ hM hM' hN hN'
    (wedge_frame_preserves A hdet) h

/-- The uniform rescaling `A = t · 1` acts on two-forms as `t² · 1`. -/
theorem wedge2_scalar (t : K) :
    wedge2 (t • (1 : Matrix (Fin 4) (Fin 4) K)) = (t * t) • (1 : Matrix (Fin 6) (Fin 6) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedge2, pairIdx, Matrix.one_apply]

/-- The uniform rescaling `A = t · 1` multiplies the pairing by `t⁴ = det (t · 1)`. -/
theorem wedge_scalar_pairing (t : K) :
    (wedge2 (t • (1 : Matrix (Fin 4) (Fin 4) K)))ᵀ * Jwedge * wedge2 (t • (1 : Matrix (Fin 4) (Fin 4) K)) =
      t ^ 4 • Jwedge := by
  rw [wedge_preserves_pairing, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-! ### The actual pairing (audit 2026-12-16, draft D18)

`StressBalance` holds in any ring under the hypothesis `J * J = 1`; until now that hypothesis was never proved for
the actual `J`. Here it is, with `Jᵀ = J` and the entries of `J C J`, so that every ring theorem of `StressBalance`,
`Lorentzian` and `KernelSign` applies to the actual wedge pairing (`StressBalance.stress_balance_Jwedge` and after). -/

/-- THE WEDGE PAIRING SQUARES TO ONE: `J * J = 1` for the actual `J` (entry by entry: each two-form is paired with
exactly one other, with sign `±1`, and the signs square to `1`). -/
theorem Jwedge_mul_self : (Jwedge : Matrix (Fin 6) (Fin 6) K) * Jwedge = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, Jwedge, Matrix.one_apply]

/-- The wedge pairing is symmetric: `Jᵀ = J`. -/
theorem Jwedge_transpose : (Jwedge : Matrix (Fin 6) (Fin 6) K)ᵀ = Jwedge := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jwedge]

/-- The partner of each two-form under the pairing: (01, 02, 03, 12, 13, 23) ↦ (23, 13, 12, 03, 02, 01). -/
def jpart : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]

/-- The sign with which each two-form is paired with its partner: `J i (jpart i)`. -/
def jsgn : Fin 6 → K := ![1, -1, 1, 1, -1, 1]

set_option maxHeartbeats 1000000 in
/-- `J * C * J` entry by entry, for every `C`: `(J C J) i j = jsgn i * jsgn j * C (jpart i) (jpart j)`. -/
theorem Jwedge_conj_apply (C : Matrix (Fin 6) (Fin 6) K) (i j : Fin 6) :
    (Jwedge * C * Jwedge : Matrix (Fin 6) (Fin 6) K) i j = jsgn i * jsgn j * C (jpart i) (jpart j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [Jwedge, jsgn, jpart]

/-- Non-vacuity of the pairing's sign: `J` is not the identity and not a permutation matrix without signs; its
`(1, 4)` entry is `-1`. -/
theorem Jwedge_one_four : (Jwedge : Matrix (Fin 6) (Fin 6) K) 1 4 = -1 := by
  simp [Jwedge]

/-- `Λ²` commutes with the transpose: `Λ²(Aᵀ) = (Λ²A)ᵀ`. -/
theorem wedge2_transpose (A : Matrix (Fin 4) (Fin 4) K) : wedge2 Aᵀ = (wedge2 A)ᵀ := by
  ext I L
  simp only [wedge2, Matrix.of_apply, Matrix.transpose_apply]
  ring

/-- `Λ²` is quadratic: `Λ²(t • A) = (t * t) • Λ²A`. -/
theorem wedge2_smul (t : K) (A : Matrix (Fin 4) (Fin 4) K) : wedge2 (t • A) = (t * t) • wedge2 A := by
  ext I L
  simp only [wedge2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- UNIFORM FRAME CHANGES DO NOT CHANGE THE ACTION DENSITY (audit draft D19, the statement under checklist row D12).
A uniform frame change `A` (inverse `B`) carries the field to `Λ²A C (Λ²A)ᵀ` and any geometry to
`(Λ²B)ᵀ H Λ²B`; the density `Tr(H C)` is unchanged. For the selected geometry `H(C)` itself, with its scale, the
statement is `Selection.uniform_shear_response`. -/
theorem uniform_shear_invariant (A B : Matrix (Fin 4) (Fin 4) K) (hBA : B * A = 1)
    (H C : Matrix (Fin 6) (Fin 6) K) :
    Matrix.trace (((wedge2 B)ᵀ * H * wedge2 B) * (wedge2 A * C * (wedge2 A)ᵀ)) = Matrix.trace (H * C) := by
  have hM : wedge2 B * wedge2 A = 1 := by rw [← wedge2_mul, hBA, wedge2_one]
  have hN : (wedge2 A)ᵀ * (wedge2 B)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
  have e : ((wedge2 B)ᵀ * H * wedge2 B) * (wedge2 A * C * (wedge2 A)ᵀ) =
      (wedge2 B)ᵀ * (H * C) * (wedge2 A)ᵀ := by
    calc ((wedge2 B)ᵀ * H * wedge2 B) * (wedge2 A * C * (wedge2 A)ᵀ)
        = (wedge2 B)ᵀ * H * (wedge2 B * wedge2 A) * C * (wedge2 A)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (wedge2 B)ᵀ * (H * C) * (wedge2 A)ᵀ := by rw [hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hN, Matrix.one_mul]

end Comm

end Realization.Tenet.Covariance
