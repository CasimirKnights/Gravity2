import Mathlib.Analysis.Matrix.Order
import Realization.Tenet.Covariance
import Realization.Tenet.StressBalance
import Realization.Tenet.StressSpace
import Realization.Tenet.Scale
import Realization.Tenet.KernelSign

/-!
# Selection — the record's equation as a map: `H(C)` defined, with existence, positivity, uniqueness and the constraint

Written 2026-12-16 (the audit of that day, finding 2 and drafts D1, D2, D16, D19). Until now no `H(C)` existed in
Lean: no square root, no absolute value, no existence, positivity or uniqueness of the positive solution, so every
statement about `H(C)` or `s(C)` as a function of `C` rested on a uniqueness that was not proved.

THE DEFINITION. For a real 6 × 6 matrix `C`,

  `Hsel C = C^(−½) · |C^(½) J C^(½)| · C^(−½)`,

with `C^(½) = CFC.sqrt C` (Mathlib's continuous functional calculus on matrices, `Mathlib.Analysis.Matrix.Order`),
`|X| = CFC.abs X = (Xᴴ X)^(½)`, `C^(−½)` the matrix inverse of `C^(½)`, and `J` the actual wedge pairing
`Covariance.Jwedge`. This is `H(C)` of the record, `Hstar` in `python_algos/sedenion_sm/shape_and_scale.py`
(the two agree to 1.9e−14 on 200 random positive `C`, log target T180).

THE THEOREMS, for every positive definite `C`:
* `Hsel_posDef` : `H(C)` is positive definite.
* `Hsel_solves` : `H(C) C H(C) = J C J` — the nine equations.
* `Hsel_unique` : every positive definite `H` with `H C H = J C J` is `H(C)`; `selection_exists_unique`.
* `selection_constraint`, `Hsel_constraint` : every positive solution keeps the pairing, `H J H = J`: the constraint
  FOLLOWS from the nine (the mirror `J H⁻¹ J` of a positive solution is again one, so equals it).
* `Hsel_cross_block` : `(1 + J H(C)) C (1 − H(C) J) = 0` — the cross block vanishes in the selected geometry; with
  `StressSpace.equation_is_stress_in_frame` it is the vanishing of the trace-free stress measured in that geometry's
  frame (`selected_stress_vanishes`, `equation_is_stress_in_metric`).
* `Hsel_smul` : `H(sC) = H(C)` for every `s > 0` (scale blindness of the SELECTED geometry; audit P5).
* `vacuum_selects_flat`, `vacuum_scalar` : a `C` commuting with `J`, in particular `c • 1` for any `c > 0`, selects
  `H = 1` (audit P9, O4).
* `Hsel_frame` : for every invertible frame change `A` (inverse `B`), `H(Λ²A C (Λ²A)ᵀ) = |det A| • (Λ²B)ᵀ H(C) Λ²B`;
  `Hsel_frame_det_one` the determinant-one case (audit P4, O3: the selection map itself is covariant).
* `sScale` (`s(C) = Tr(H(C) C)/6`), `sScale_pos`, `sScale_smul` (degree one), `sScale_frame` (weight `|det A|`),
  `sScale_vacuum` (`s(c·1) = c`) (audit P7, P8, K18).
* `uniform_shear_response` : a uniform frame change of determinant one moves `H(C)` only by transport and leaves
  `s(C)` unchanged (audit K15, draft D19).
* `selected_iff` : the image of the selection map is exactly the positive definite `H` with `H J H = J`; and
  `Hsel_inv_of_constraint` : such an `H` is selected by `C = H⁻¹`. `twoFormMetric_posDef`, `Hsel_twoFormMetric`:
  the two-form metric of every Euclidean four-metric is positive and is selected by its inverse.
* Non-vacuity, in exact numbers: `Hsel_radiation` (`C = diag(1, 1, 1, 4, 4, 4)` selects
  `H = diag(2, 2, 2, ½, ½, ½)`, not flat: `Hrad_ne_one`; the flat geometry does not solve it: `flat_not_selected_rad`;
  `sScale_radiation`: `s = 2`).

The generic algebra the proofs use is stated first, in any ring (`solves_of_root`, `eq_of_root`, `root_sq`,
`mirror_solves`, `constraint_of_mirror`, `frame_solves`).
-/

noncomputable section

namespace Realization.Tenet.Selection

open scoped Matrix MatrixOrder
open Realization.Tenet.Covariance

/-! ### The algebra, in any ring -/

section Algebra

variable {A : Type*} [Ring A]

/-- If `R * R = C` (two-sided inverse `Ri`) and `S * S = R (J C J) R`, then `Ri S Ri` solves `H C H = J C J`. -/
theorem solves_of_root (C J R Ri S : A) (hRR : R * R = C) (hiR : Ri * R = 1) (hRi : R * Ri = 1)
    (hSS : S * S = R * (J * C * J) * R) : (Ri * S * Ri) * C * (Ri * S * Ri) = J * C * J := by
  calc (Ri * S * Ri) * C * (Ri * S * Ri) = (Ri * S * Ri) * (R * R) * (Ri * S * Ri) := by rw [hRR]
    _ = Ri * S * (Ri * R) * (R * Ri) * S * Ri := by simp only [mul_assoc]
    _ = Ri * (S * S) * Ri := by rw [hiR, hRi]; simp only [mul_one, mul_assoc]
    _ = (Ri * R) * (J * C * J) * (R * Ri) := by rw [hSS]; simp only [mul_assoc]
    _ = J * C * J := by rw [hiR, hRi, one_mul, mul_one]

/-- If `R H R = S` and `R` has two-sided inverse `Ri`, then `H = Ri S Ri`. -/
theorem eq_of_root (H R Ri S : A) (hiR : Ri * R = 1) (hRi : R * Ri = 1) (hG : R * H * R = S) :
    H = Ri * S * Ri := by
  calc H = (Ri * R) * H * (R * Ri) := by rw [hiR, hRi, one_mul, mul_one]
    _ = Ri * (R * H * R) * Ri := by simp only [mul_assoc]
    _ = Ri * S * Ri := by rw [hG]

/-- If `R * R = C` and `H C H = J C J`, then `(R H R)² = R (J C J) R`. -/
theorem root_sq (H C J R : A) (hRR : R * R = C) (h : H * C * H = J * C * J) :
    (R * H * R) * (R * H * R) = R * (J * C * J) * R := by
  calc (R * H * R) * (R * H * R) = R * H * (R * R) * H * R := by simp only [mul_assoc]
    _ = R * (H * C * H) * R := by rw [hRR]; simp only [mul_assoc]
    _ = R * (J * C * J) * R := by rw [h]

/-- THE MIRROR. If `H` (two-sided inverse `Hi`) solves `H C H = J C J`, so does `J Hi J`. -/
theorem mirror_solves (H Hi C J : A) (hHi : H * Hi = 1) (hiH : Hi * H = 1) (h : H * C * H = J * C * J) :
    (J * Hi * J) * C * (J * Hi * J) = J * C * J := by
  have hC : Hi * (J * C * J) * Hi = C := by
    calc Hi * (J * C * J) * Hi = Hi * (H * C * H) * Hi := by rw [h]
      _ = (Hi * H) * C * (H * Hi) := by simp only [mul_assoc]
      _ = C := by rw [hiH, hHi, one_mul, mul_one]
  calc (J * Hi * J) * C * (J * Hi * J) = J * (Hi * (J * C * J) * Hi) * J := by simp only [mul_assoc]
    _ = J * C * J := by rw [hC]

/-- If the mirror equals the solution, `J Hi J = H`, and `J * J = 1`, then `H J H = J`. -/
theorem constraint_of_mirror (H Hi J : A) (hJ : J * J = 1) (hiH : Hi * H = 1) (hm : J * Hi * J = H) :
    H * J * H = J := by
  calc H * J * H = (J * Hi * J) * J * H := by rw [hm]
    _ = J * Hi * (J * J) * H := by simp only [mul_assoc]
    _ = J * (Hi * H) := by rw [hJ]; simp only [mul_one, mul_assoc]
    _ = J := by rw [hiH, mul_one]

end Algebra

/-! ### Real matrices -/

/-- The actual pairing is a unit (it is its own inverse). -/
theorem isUnit_Jwedge : IsUnit (Jwedge : Matrix (Fin 6) (Fin 6) ℝ) :=
  ⟨⟨Jwedge, Jwedge, Jwedge_mul_self, Jwedge_mul_self⟩, rfl⟩

theorem star_Jwedge : star (Jwedge : Matrix (Fin 6) (Fin 6) ℝ) = Jwedge := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Jwedge_transpose]

theorem transpose_of_posDef {n : Type*} {M : Matrix n n ℝ} (h : M.PosDef) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h.isHermitian.eq

theorem star_of_posDef {n : Type*} {M : Matrix n n ℝ} (h : M.PosDef) : star M = M := by
  rw [Matrix.star_eq_conjTranspose]
  exact h.isHermitian.eq

/-- Congruence by a unit keeps positivity: `Uᵀ X U` is positive definite if `X` is. -/
theorem posDef_conj {U X : Matrix (Fin 6) (Fin 6) ℝ} (hU : IsUnit U) (hX : X.PosDef) : (Uᵀ * X * U).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := X) hU).mpr hX
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

variable {C : Matrix (Fin 6) (Fin 6) ℝ}

/-- The square root of a positive definite `C`: positive definite, squares to `C`, invertible. -/
theorem sqrt_facts (hC : C.PosDef) :
    (CFC.sqrt C).PosDef ∧ CFC.sqrt C * CFC.sqrt C = C ∧
      (CFC.sqrt C)⁻¹ * CFC.sqrt C = 1 ∧ CFC.sqrt C * (CFC.sqrt C)⁻¹ = 1 := by
  have hpd : (CFC.sqrt C).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.sqrt C (Matrix.isStrictlyPositive_iff_posDef.mpr hC))
  have hdet : IsUnit (CFC.sqrt C).det := (Matrix.isUnit_iff_isUnit_det (A := CFC.sqrt C)).mp hpd.isUnit
  exact ⟨hpd, CFC.sqrt_mul_sqrt_self C (Matrix.nonneg_iff_posSemidef.mpr hC.posSemidef),
    Matrix.nonsing_inv_mul (A := CFC.sqrt C) hdet, Matrix.mul_nonsing_inv (A := CFC.sqrt C) hdet⟩

/-- `|C^(½) J C^(½)|² = C^(½) (J C J) C^(½)`. -/
theorem abs_sq_eq (hC : C.PosDef) :
    CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C) * CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C) =
      CFC.sqrt C * (Jwedge * C * Jwedge) * CFC.sqrt C := by
  obtain ⟨hpd, hRR, -, -⟩ := sqrt_facts hC
  rw [CFC.abs_mul_abs, star_mul, star_mul, star_of_posDef hpd, star_Jwedge]
  calc CFC.sqrt C * (Jwedge * CFC.sqrt C) * (CFC.sqrt C * Jwedge * CFC.sqrt C)
      = CFC.sqrt C * Jwedge * (CFC.sqrt C * CFC.sqrt C) * Jwedge * CFC.sqrt C := by simp only [mul_assoc]
    _ = CFC.sqrt C * (Jwedge * C * Jwedge) * CFC.sqrt C := by rw [hRR]; simp only [mul_assoc]

/-- `|C^(½) J C^(½)|` is positive definite. -/
theorem abs_posDef (hC : C.PosDef) : (CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C)).PosDef := by
  obtain ⟨hpd, -, -, -⟩ := sqrt_facts hC
  have hS0 : (CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  have hSSu : IsUnit (CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C) *
      CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C)) := by
    rw [abs_sq_eq hC]
    exact (hpd.isUnit.mul ((isUnit_Jwedge.mul hC.isUnit).mul isUnit_Jwedge)).mul hpd.isUnit
  have hSu : IsUnit (CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C)) := by
    have h := (Matrix.isUnit_iff_isUnit_det (A := _)).mp hSSu
    rw [Matrix.det_mul] at h
    exact (Matrix.isUnit_iff_isUnit_det (A := _)).mpr (isUnit_of_mul_isUnit_left h)
  exact (Matrix.PosSemidef.posDef_iff_isUnit hS0).mpr hSu

/-- THE RECORD'S EQUATION AS A MAP: `H(C) = C^(−½) |C^(½) J C^(½)| C^(−½)`. -/
def Hsel (C : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (CFC.sqrt C)⁻¹ * CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C) * (CFC.sqrt C)⁻¹

/-- `H(C)` SOLVES THE NINE EQUATIONS: `H(C) C H(C) = J C J` for every positive definite `C`. -/
theorem Hsel_solves (hC : C.PosDef) : Hsel C * C * Hsel C = Jwedge * C * Jwedge := by
  obtain ⟨-, hRR, hiR, hRi⟩ := sqrt_facts hC
  unfold Hsel
  exact solves_of_root C Jwedge (CFC.sqrt C) (CFC.sqrt C)⁻¹ _ hRR hiR hRi (abs_sq_eq hC)

/-- `H(C)` IS POSITIVE DEFINITE for every positive definite `C`. -/
theorem Hsel_posDef (hC : C.PosDef) : (Hsel C).PosDef := by
  obtain ⟨hpd, -, -, -⟩ := sqrt_facts hC
  have hRiu : IsUnit (CFC.sqrt C)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hpd.isUnit
  have hRit : ((CFC.sqrt C)⁻¹)ᵀ = (CFC.sqrt C)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_of_posDef hpd]
  have h := posDef_conj hRiu (abs_posDef hC)
  rw [hRit] at h
  unfold Hsel
  exact h

/-- UNIQUENESS: every positive definite solution of `H C H = J C J` is `H(C)`. (`C^(½) H C^(½)` is a positive
square root of `C^(½) (J C J) C^(½)`, and positive square roots are unique.) -/
theorem Hsel_unique (hC : C.PosDef) (H : Matrix (Fin 6) (Fin 6) ℝ) (hH : H.PosDef)
    (h : H * C * H = Jwedge * C * Jwedge) : H = Hsel C := by
  obtain ⟨hpd, hRR, hiR, hRi⟩ := sqrt_facts hC
  have hG : (CFC.sqrt C * H * CFC.sqrt C).PosDef := by
    have h1 := posDef_conj hpd.isUnit hH
    rwa [transpose_of_posDef hpd] at h1
  have hG0 : 0 ≤ CFC.sqrt C * H * CFC.sqrt C := Matrix.nonneg_iff_posSemidef.mpr hG.posSemidef
  have hGG := root_sq H C Jwedge (CFC.sqrt C) hRR h
  have hS : CFC.sqrt C * H * CFC.sqrt C = CFC.abs (CFC.sqrt C * Jwedge * CFC.sqrt C) :=
    (CFC.mul_self_eq_mul_self_iff _ _ hG0 (CFC.abs_nonneg _)).mp (hGG.trans (abs_sq_eq hC).symm)
  unfold Hsel
  exact eq_of_root H (CFC.sqrt C) (CFC.sqrt C)⁻¹ _ hiR hRi hS

/-- EXISTENCE AND UNIQUENESS OF THE POSITIVE SOLUTION (audit draft D1). -/
theorem selection_exists_unique (hC : C.PosDef) :
    ∃! H : Matrix (Fin 6) (Fin 6) ℝ, H.PosDef ∧ H * C * H = Jwedge * C * Jwedge :=
  ⟨Hsel C, ⟨Hsel_posDef hC, Hsel_solves hC⟩, fun H hH => Hsel_unique hC H hH.1 hH.2⟩

/-- THE CONSTRAINT FOLLOWS FROM THE NINE: every positive definite solution of `H C H = J C J` keeps the wedge
pairing, `H J H = J`. -/
theorem selection_constraint (hC : C.PosDef) (H : Matrix (Fin 6) (Fin 6) ℝ) (hH : H.PosDef)
    (h : H * C * H = Jwedge * C * Jwedge) : H * Jwedge * H = Jwedge := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv (A := H) hdet
  have hiH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul (A := H) hdet
  have hmpd : (Jwedge * H⁻¹ * Jwedge).PosDef := by
    have h1 := posDef_conj isUnit_Jwedge hH.inv
    rwa [Jwedge_transpose] at h1
  have hm : Jwedge * H⁻¹ * Jwedge = H :=
    (Hsel_unique hC _ hmpd (mirror_solves H H⁻¹ C Jwedge hHi hiH h)).trans (Hsel_unique hC H hH h).symm
  exact constraint_of_mirror H H⁻¹ Jwedge Jwedge_mul_self hiH hm

/-- `H(C)` keeps the wedge pairing: `H(C) J H(C) = J`. -/
theorem Hsel_constraint (hC : C.PosDef) : Hsel C * Jwedge * Hsel C = Jwedge :=
  selection_constraint hC _ (Hsel_posDef hC) (Hsel_solves hC)

/-- THE CROSS BLOCK VANISHES IN THE SELECTED GEOMETRY: `(1 + J H(C)) C (1 − H(C) J) = 0`. -/
theorem Hsel_cross_block (hC : C.PosDef) : (1 + Jwedge * Hsel C) * C * (1 - Hsel C * Jwedge) = 0 :=
  StressBalance.stress_balance_Jwedge (Hsel C) C (Hsel_constraint hC) (Hsel_solves hC)

/-- SCALE BLINDNESS OF THE SELECTED GEOMETRY: `H(s C) = H(C)` for every `s > 0`. -/
theorem Hsel_smul (hC : C.PosDef) (s : ℝ) (hs : 0 < s) : Hsel (s • C) = Hsel C := by
  have h : Hsel C * (s • C) * Hsel C = Jwedge * (s • C) * Jwedge := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Hsel_solves hC]
  exact (Hsel_unique (hC.smul hs) (Hsel C) (Hsel_posDef hC) h).symm

/-- A FIELD THAT COMMUTES WITH THE PAIRING SELECTS FLAT SPACE: if `J C = C J` then `H(C) = 1`. -/
theorem vacuum_selects_flat (hC : C.PosDef) (hJC : Jwedge * C = C * Jwedge) : Hsel C = 1 :=
  (Hsel_unique hC 1 Matrix.PosDef.one (StressBalance.vacuum_flat Jwedge C Jwedge_mul_self hJC).2).symm

/-- THE UNIFORM VACUUM OF ANY STRENGTH SELECTS FLAT SPACE: `H(c • 1) = 1` for every `c > 0`. -/
theorem vacuum_scalar (c : ℝ) (hc : 0 < c) : Hsel (c • (1 : Matrix (Fin 6) (Fin 6) ℝ)) = 1 := by
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℝ).PosDef := Matrix.PosDef.one
  exact vacuum_selects_flat (h1.smul hc)
    (by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])

/-- A POSITIVE `H` THAT KEEPS THE PAIRING IS SELECTED BY ITS INVERSE: if `H` is positive definite and `H J H = J`,
then `H(H⁻¹) = H` (the record's check "correlations H⁻¹ select H"). -/
theorem Hsel_inv_of_constraint (H : Matrix (Fin 6) (Fin 6) ℝ) (hH : H.PosDef) (hc : H * Jwedge * H = Jwedge) :
    Hsel H⁻¹ = H := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det (A := H)).mp hH.isUnit
  have hinv : H⁻¹ = Jwedge * H * Jwedge := by
    apply Matrix.inv_eq_right_inv
    calc H * (Jwedge * H * Jwedge) = (H * Jwedge * H) * Jwedge := by simp only [mul_assoc]
      _ = 1 := by rw [hc, Jwedge_mul_self]
  have hsol : H * H⁻¹ * H = Jwedge * H⁻¹ * Jwedge := by
    rw [Matrix.mul_nonsing_inv (A := H) hdet, one_mul, hinv]
    calc H = (Jwedge * Jwedge) * H * (Jwedge * Jwedge) := by rw [Jwedge_mul_self, one_mul, mul_one]
      _ = Jwedge * (Jwedge * H * Jwedge) * Jwedge := by simp only [mul_assoc]
  exact (Hsel_unique hH.inv H hH hsol).symm

/-- THE IMAGE OF THE SELECTION MAP: `H` is selected by some positive `C` exactly when `H` is positive definite and
keeps the pairing. -/
theorem selected_iff (H : Matrix (Fin 6) (Fin 6) ℝ) :
    (∃ C : Matrix (Fin 6) (Fin 6) ℝ, C.PosDef ∧ Hsel C = H) ↔ H.PosDef ∧ H * Jwedge * H = Jwedge := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨Hsel_posDef hC, Hsel_constraint hC⟩
  · rintro ⟨hH, hc⟩
    exact ⟨H⁻¹, hH.inv, Hsel_inv_of_constraint H hH hc⟩

/-! ### Frames -/

/-- The algebra of a general frame change: if `N J M = d • J` (`M`, `N` invertible), then `|d| • (Ni H Mi)` solves
the equation for `M C N` whenever `H` solves it for `C`. -/
theorem frame_solves (H C M Mi N Ni : Matrix (Fin 6) (Fin 6) ℝ) (d : ℝ)
    (hMiM : Mi * M = 1) (hMMi : M * Mi = 1) (hNNi : N * Ni = 1) (hNiN : Ni * N = 1)
    (hNJM : N * Jwedge * M = d • Jwedge) (h : H * C * H = Jwedge * C * Jwedge) :
    (|d| • (Ni * H * Mi)) * (M * C * N) * (|d| • (Ni * H * Mi)) = Jwedge * (M * C * N) * Jwedge := by
  have hJM : Jwedge * M = d • (Ni * Jwedge) := by
    calc Jwedge * M = (Ni * N) * Jwedge * M := by rw [hNiN, Matrix.one_mul]
      _ = Ni * (N * Jwedge * M) := by simp only [Matrix.mul_assoc]
      _ = Ni * (d • Jwedge) := by rw [hNJM]
      _ = d • (Ni * Jwedge) := by rw [Matrix.mul_smul]
  have hNJ : N * Jwedge = d • (Jwedge * Mi) := by
    calc N * Jwedge = N * Jwedge * (M * Mi) := by rw [hMMi, Matrix.mul_one]
      _ = (N * Jwedge * M) * Mi := by simp only [Matrix.mul_assoc]
      _ = (d • Jwedge) * Mi := by rw [hNJM]
      _ = d • (Jwedge * Mi) := by rw [Matrix.smul_mul]
  have core : (Ni * H * Mi) * (M * C * N) * (Ni * H * Mi) = Ni * (Jwedge * C * Jwedge) * Mi := by
    calc (Ni * H * Mi) * (M * C * N) * (Ni * H * Mi) = Ni * H * (Mi * M) * C * (N * Ni) * H * Mi := by
          simp only [Matrix.mul_assoc]
      _ = Ni * (H * C * H) * Mi := by rw [hMiM, hNNi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Ni * (Jwedge * C * Jwedge) * Mi := by rw [h]
  have rhs : Jwedge * (M * C * N) * Jwedge = (d * d) • (Ni * (Jwedge * C * Jwedge) * Mi) := by
    calc Jwedge * (M * C * N) * Jwedge = (Jwedge * M) * C * (N * Jwedge) := by simp only [Matrix.mul_assoc]
      _ = (d • (Ni * Jwedge)) * C * (d • (Jwedge * Mi)) := by rw [hJM, hNJ]
      _ = (d * d) • (Ni * (Jwedge * C * Jwedge) * Mi) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  calc (|d| • (Ni * H * Mi)) * (M * C * N) * (|d| • (Ni * H * Mi))
      = (|d| * |d|) • ((Ni * H * Mi) * (M * C * N) * (Ni * H * Mi)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (d * d) • (Ni * (Jwedge * C * Jwedge) * Mi) := by rw [core, abs_mul_abs_self]
    _ = Jwedge * (M * C * N) * Jwedge := rhs.symm

/-- THE SELECTION MAP IS COVARIANT UNDER EVERY FRAME CHANGE: for every invertible `A` (inverse `B`),
`H(Λ²A C (Λ²A)ᵀ) = |det A| • (Λ²B)ᵀ H(C) Λ²B`. -/
theorem Hsel_frame (A B : Matrix (Fin 4) (Fin 4) ℝ) (hAB : A * B = 1) (hBA : B * A = 1) (hC : C.PosDef) :
    Hsel (wedge2 A * C * (wedge2 A)ᵀ) = |A.det| • ((wedge2 B)ᵀ * Hsel C * wedge2 B) := by
  have hM : wedge2 A * wedge2 B = 1 := by rw [← wedge2_mul, hAB, wedge2_one]
  have hM' : wedge2 B * wedge2 A = 1 := by rw [← wedge2_mul, hBA, wedge2_one]
  have hN : (wedge2 A)ᵀ * (wedge2 B)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM', Matrix.transpose_one]
  have hN' : (wedge2 B)ᵀ * (wedge2 A)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
  have hd : A.det ≠ 0 := by
    have h := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hUA : IsUnit (wedge2 A)ᵀ := ⟨⟨(wedge2 A)ᵀ, (wedge2 B)ᵀ, hN, hN'⟩, rfl⟩
  have hUB : IsUnit (wedge2 B) := ⟨⟨wedge2 B, wedge2 A, hM', hM⟩, rfl⟩
  have hC' : (wedge2 A * C * (wedge2 A)ᵀ).PosDef := by
    have h := posDef_conj hUA hC
    rwa [Matrix.transpose_transpose] at h
  have hH' : (|A.det| • ((wedge2 B)ᵀ * Hsel C * wedge2 B)).PosDef :=
    (posDef_conj hUB (Hsel_posDef hC)).smul (abs_pos.mpr hd)
  have hsol := frame_solves (Hsel C) C (wedge2 A) (wedge2 B) (wedge2 A)ᵀ (wedge2 B)ᵀ A.det hM' hM hN hN'
    (wedge_preserves_pairing A) (Hsel_solves hC)
  exact (Hsel_unique hC' _ hH' hsol).symm

/-- The determinant-one case: `H(Λ²A C (Λ²A)ᵀ) = (Λ²B)ᵀ H(C) Λ²B`. -/
theorem Hsel_frame_det_one (A B : Matrix (Fin 4) (Fin 4) ℝ) (hAB : A * B = 1) (hBA : B * A = 1)
    (hdet : A.det = 1) (hC : C.PosDef) :
    Hsel (wedge2 A * C * (wedge2 A)ᵀ) = (wedge2 B)ᵀ * Hsel C * wedge2 B := by
  rw [Hsel_frame A B hAB hBA hC, hdet, abs_one, one_smul]

/-! ### The scale `s(C)` -/

/-- THE SCALE READ FROM THE FIELD: `s(C) = Tr(H(C) C)/6`. -/
def sScale (C : Matrix (Fin 6) (Fin 6) ℝ) : ℝ := Matrix.trace (Hsel C * C) / 6

/-- `s(C) > 0` for every positive definite `C` (it is a sixth of the trace of `C^(½) H(C) C^(½)`). -/
theorem sScale_pos (hC : C.PosDef) : 0 < sScale C := by
  obtain ⟨hpd, hRR, -, -⟩ := sqrt_facts hC
  have hG : (CFC.sqrt C * Hsel C * CFC.sqrt C).PosDef := by
    have h := posDef_conj hpd.isUnit (Hsel_posDef hC)
    rwa [transpose_of_posDef hpd] at h
  have htr : Matrix.trace (Hsel C * C) = Matrix.trace (CFC.sqrt C * Hsel C * CFC.sqrt C) :=
    calc Matrix.trace (Hsel C * C) = Matrix.trace (Hsel C * (CFC.sqrt C * CFC.sqrt C)) := by rw [hRR]
      _ = Matrix.trace ((Hsel C * CFC.sqrt C) * CFC.sqrt C) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (CFC.sqrt C * (Hsel C * CFC.sqrt C)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (CFC.sqrt C * Hsel C * CFC.sqrt C) := by rw [Matrix.mul_assoc]
  unfold sScale
  rw [htr]
  exact div_pos hG.trace_pos (by norm_num)

/-- `s` HAS DEGREE ONE: `s(t C) = t s(C)` for `t > 0`. -/
theorem sScale_smul (hC : C.PosDef) (t : ℝ) (ht : 0 < t) : sScale (t • C) = t * sScale C := by
  unfold sScale
  rw [Hsel_smul hC t ht, Scale.trace_degree_one, mul_div_assoc]

/-- `s` UNDER A FRAME CHANGE: `s(Λ²A C (Λ²A)ᵀ) = |det A| s(C)`; unchanged for `|det A| = 1`. -/
theorem sScale_frame (A B : Matrix (Fin 4) (Fin 4) ℝ) (hAB : A * B = 1) (hBA : B * A = 1) (hC : C.PosDef) :
    sScale (wedge2 A * C * (wedge2 A)ᵀ) = |A.det| * sScale C := by
  have hM' : wedge2 B * wedge2 A = 1 := by rw [← wedge2_mul, hBA, wedge2_one]
  have hN : (wedge2 A)ᵀ * (wedge2 B)ᵀ = 1 := by rw [← Matrix.transpose_mul, hM', Matrix.transpose_one]
  unfold sScale
  rw [Hsel_frame A B hAB hBA hC, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Scale.trace_frame_invariant (Hsel C) C (wedge2 A) (wedge2 B) (wedge2 A)ᵀ (wedge2 B)ᵀ hM' hN, mul_div_assoc]

/-- THE UNIFORM VACUUM'S SCALE IS ITS STRENGTH: `s(c • 1) = c`. -/
theorem sScale_vacuum (c : ℝ) (hc : 0 < c) : sScale (c • (1 : Matrix (Fin 6) (Fin 6) ℝ)) = c := by
  unfold sScale
  rw [vacuum_scalar c hc, Scale.vacuum_strength]
  ring

/-- K(0) = 0 ON THE ACTUAL OBJECTS (audit draft D19): a uniform frame change of determinant one (a uniform shear,
rotation or boost of the cell) moves the selected geometry only by transport, and the scale does not respond. -/
theorem uniform_shear_response (A B : Matrix (Fin 4) (Fin 4) ℝ) (hAB : A * B = 1) (hBA : B * A = 1)
    (hdet : A.det = 1) (hC : C.PosDef) :
    Hsel (wedge2 A * C * (wedge2 A)ᵀ) = (wedge2 B)ᵀ * Hsel C * wedge2 B ∧
      sScale (wedge2 A * C * (wedge2 A)ᵀ) - sScale C = 0 := by
  refine ⟨Hsel_frame_det_one A B hAB hBA hdet hC, ?_⟩
  rw [sScale_frame A B hAB hBA hC, hdet, abs_one, one_mul, sub_self]

/-! ### The two-form metric and the stress in the selected geometry -/

/-- The two-form metric of a Euclidean four-metric is positive definite. -/
theorem twoFormMetric_posDef (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.PosDef) :
    (KernelSign.twoFormMetric g).PosDef := by
  have hgi := hg.inv
  have hB : (CFC.sqrt g⁻¹).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.sqrt g⁻¹ (Matrix.isStrictlyPositive_iff_posDef.mpr hgi))
  have hBB : CFC.sqrt g⁻¹ * CFC.sqrt g⁻¹ = g⁻¹ :=
    CFC.sqrt_mul_sqrt_self g⁻¹ (Matrix.nonneg_iff_posSemidef.mpr hgi.posSemidef)
  have hBt : (CFC.sqrt g⁻¹)ᵀ = CFC.sqrt g⁻¹ := transpose_of_posDef hB
  have hBdet : IsUnit (CFC.sqrt g⁻¹).det := (Matrix.isUnit_iff_isUnit_det (A := CFC.sqrt g⁻¹)).mp hB.isUnit
  have hU : IsUnit (wedge2 (CFC.sqrt g⁻¹)) := ⟨⟨wedge2 (CFC.sqrt g⁻¹), wedge2 (CFC.sqrt g⁻¹)⁻¹,
      by rw [← wedge2_mul, Matrix.mul_nonsing_inv (A := CFC.sqrt g⁻¹) hBdet, wedge2_one],
      by rw [← wedge2_mul, Matrix.nonsing_inv_mul (A := CFC.sqrt g⁻¹) hBdet, wedge2_one]⟩, rfl⟩
  have hW : wedge2 g⁻¹ = (wedge2 (CFC.sqrt g⁻¹))ᵀ * 1 * wedge2 (CFC.sqrt g⁻¹) := by
    rw [Matrix.mul_one, ← wedge2_transpose, hBt, ← wedge2_mul, hBB]
  have hdet : 0 < Real.sqrt g.det := Real.sqrt_pos.mpr hg.det_pos
  unfold KernelSign.twoFormMetric
  rw [hW]
  exact (posDef_conj hU Matrix.PosDef.one).smul hdet

/-- EVERY EUCLIDEAN FOUR-METRIC'S TWO-FORM METRIC IS SELECTED, by the field whose correlations are its inverse:
`H(H(g)⁻¹) = H(g)`. -/
theorem Hsel_twoFormMetric (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.PosDef) :
    Hsel (KernelSign.twoFormMetric g)⁻¹ = KernelSign.twoFormMetric g :=
  Hsel_inv_of_constraint _ (twoFormMetric_posDef g hg)
    (KernelSign.twoFormMetric_constraint g (transpose_of_posDef hg) hg.det_pos)

/-- THE RECORD'S EQUATION IN THE GEOMETRY OF A METRIC IS THE VANISHING OF THE TRACE-FREE STRESS IN THAT METRIC'S
FRAME: for a frame `E` of determinant one (inverse `F`) and the metric `F Fᵀ`, for every symmetric `C`,
`H(F Fᵀ) C H(F Fᵀ) = J C J ↔ T(Λ²E C (Λ²E)ᵀ) = 0`, with `H` the two-form metric. -/
theorem equation_is_stress_in_metric (E F : Matrix (Fin 4) (Fin 4) ℝ) (hEF : E * F = 1) (hFE : F * E = 1)
    (hdet : E.det = 1) (C : Matrix (Fin 6) (Fin 6) ℝ) (hC : Cᵀ = C) :
    KernelSign.twoFormMetric (F * Fᵀ) * C * KernelSign.twoFormMetric (F * Fᵀ) = Jwedge * C * Jwedge ↔
      StressSpace.stressOf (wedge2 E * C * (wedge2 E)ᵀ) = 0 := by
  rw [KernelSign.twoFormMetric_frame E F hEF hFE hdet]
  exact StressSpace.equation_is_stress_in_frame E F hEF hFE hdet C hC

/-- THE SELECTED GEOMETRY BALANCES THE FIELD'S STRESS: if the geometry `H(C)` selected by a positive `C` has an
orthonormal frame `E` of determinant one (`H(C) = (Λ²E)ᵀ Λ²E`), then the trace-free stress of `C` measured in that
frame vanishes. -/
theorem selected_stress_vanishes (hC : C.PosDef) (E F : Matrix (Fin 4) (Fin 4) ℝ) (hEF : E * F = 1)
    (hFE : F * E = 1) (hdet : E.det = 1) (hframe : Hsel C = (wedge2 E)ᵀ * wedge2 E) :
    StressSpace.stressOf (wedge2 E * C * (wedge2 E)ᵀ) = 0 :=
  (StressSpace.equation_is_stress_in_frame E F hEF hFE hdet C (transpose_of_posDef hC)).mp
    (by rw [← hframe]; exact Hsel_solves hC)

/-! ### Non-vacuity, in exact numbers -/

/-- A radiation-like field on a vacuum (`shape_and_scale.py` part 5 with `c − P = 1`, `c + P = 4`): J-odd. -/
def Crad : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, 4, 4, 4]

/-- The geometry it selects: the Doppler factors `2` and `½`. -/
def Hrad : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![2, 2, 2, 1 / 2, 1 / 2, 1 / 2]

theorem Crad_posDef : Matrix.PosDef Crad := by
  unfold Crad
  exact Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num)

theorem Hrad_posDef : Matrix.PosDef Hrad := by
  unfold Hrad
  exact Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num)

set_option maxHeartbeats 1000000 in
theorem Hrad_solves : Hrad * Crad * Hrad = Jwedge * Crad * Jwedge := by
  ext i j
  rw [Jwedge_conj_apply]
  simp only [Hrad, Crad, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [jsgn, jpart] <;> norm_num

/-- `C = diag(1, 1, 1, 4, 4, 4)` SELECTS `H = diag(2, 2, 2, ½, ½, ½)` (by uniqueness). -/
theorem Hsel_radiation : Hsel Crad = Hrad :=
  (Hsel_unique Crad_posDef Hrad Hrad_posDef Hrad_solves).symm

/-- The selected geometry is not flat. -/
theorem Hrad_ne_one : Hrad ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [Hrad, Matrix.diagonal_apply] at h00

/-- A false variant, shown false: the flat geometry does not solve the equation for this field. -/
theorem flat_not_selected_rad : ¬ ((1 : Matrix (Fin 6) (Fin 6) ℝ) * Crad * 1 = Jwedge * Crad * Jwedge) := by
  intro h
  rw [Matrix.one_mul, Matrix.mul_one] at h
  have h00 := congrFun (congrFun h 0) 0
  rw [Jwedge_conj_apply] at h00
  simp [Crad, jsgn, jpart, Matrix.diagonal_apply] at h00

/-- Its scale: `s = 2 = √(c² − P²)` with `c = 5/2`, `P = 3/2`. -/
theorem sScale_radiation : sScale Crad = 2 := by
  rw [sScale, Hsel_radiation]
  simp [Hrad, Crad, Matrix.trace, Fin.sum_univ_six, Matrix.diagonal_mul_diagonal] <;> norm_num

end Realization.Tenet.Selection

end
