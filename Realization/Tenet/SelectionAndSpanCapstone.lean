import Realization.Tenet.Selection
import Realization.Tenet.Generation.Gauge.StandardModel

/-!
# SelectionAndSpanCapstone — unit determinant of `H(C)`, strong-CP topological `+tJ` blindness,
  universal multi-force vacuum dilution, and uniqueness of the hypercharge direction `Y12`

Closes four Wave-1 algebraic & analytic theorems:

1. **`Hsel_det_one`**: for every positive definite `C`, `(Hsel C).det = 1`, so `H*(C) = H(C) / (det H(C))^(1/6)`
   equals `H(C)` identically without extra rescaling.
2. **`Hsel_topological_blind`, `topological_shift_nonvacuous`**: for every positive definite `C` and every `t ∈ ℝ`
   keeping `C + t • Jwedge` positive definite, `Hsel (C + t • Jwedge) = Hsel C`. Adding a topological `F ∧ F`
   correlation leaves the selected geometry identically unchanged.
3. **`Hsel_multi_force_dilution`**: for `c₁ > 0` and `c₁ + c₂ > 0`, adding a second isotropic force vacuum `c₂ • 1`
   dilutes any anisotropic stress `Δ` by `c₁ / (c₁ + c₂)`:
   `Hsel ((c₁ + c₂) • 1 + Δ) = Hsel (c₁ • 1 + (c₁ / (c₁ + c₂)) • Δ)`.
4. **`hypercharge_singlet_direction_unique`** (audit 2026-12-16, row T3 / `StandardModel.lean` line 48):
   among all integer combinations `U(p, q) = −i p · A2₀ − i q · BLb` of the two `u(1)` operators that commute with
   `su(3) ⊕ su(2)_L`, `U(p, q) · U(−p, q) · Ssing = (9q² − 4p²) · Ssing` on the colour-and-weak singlet space.
   Hence `U(p, q)` annihilates a nonzero vector in the singlet space `Ssing · w ≠ 0` only when `2p = 3q ∨ 2p = −3q`
   (uniquely singling out `Y12 = U(3, 2)` up to scale and the right-isospin sign `A2₀ ↦ −A2₀`).
-/

noncomputable section

namespace Realization.Tenet.SelectionAndSpanCapstone

open scoped Matrix MatrixOrder
open Realization.Tenet.Covariance Realization.Tenet.Selection

/-! ## 1. Determinant one, strong-CP `+tJ` blindness, and multi-force dilution on `H(C)` -/

section SelectionIdentities

variable {C : Matrix (Fin 6) (Fin 6) ℝ}

/-- Every positive definite `6 × 6` real matrix has strictly positive determinant (`M = R · R` with `det R ≠ 0`). -/
theorem posDef_det_pos {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) : 0 < M.det := by
  obtain ⟨hpd, hRR, -, -⟩ := sqrt_facts hM
  have hdet_unit : IsUnit (CFC.sqrt M).det := (Matrix.isUnit_iff_isUnit_det (A := CFC.sqrt M)).mp hpd.isUnit
  have hne : (CFC.sqrt M).det ≠ 0 := hdet_unit.ne_zero
  have hsq : M.det = (CFC.sqrt M).det * (CFC.sqrt M).det :=
    calc M.det = (CFC.sqrt M * CFC.sqrt M).det := congrArg Matrix.det hRR.symm
      _ = (CFC.sqrt M).det * (CFC.sqrt M).det := Matrix.det_mul _ _
  rw [hsq]
  exact mul_self_pos.mpr hne

/-- **`det H(C) = 1` IDENTICALLY.** Because `H(C) J H(C) = J` with `J² = 1` and `H(C)` is positive definite,
`det H(C) = 1` for every positive definite `C` (`H*(C) = H(C)` with no normalization factor needed). -/
theorem Hsel_det_one (hC : C.PosDef) : (Hsel C).det = 1 := by
  have hc : (Hsel C * Jwedge * Hsel C) * Jwedge = 1 := by
    rw [Hsel_constraint hC, Jwedge_mul_self]
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
  have hJ : (Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det * (Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det = 1 := by
    have h := congrArg Matrix.det (Jwedge_mul_self : (Jwedge : Matrix (Fin 6) (Fin 6) ℝ) * Jwedge = 1)
    rwa [Matrix.det_mul, Matrix.det_one] at h
  have hsq : (Hsel C).det * (Hsel C).det = 1 := by
    calc (Hsel C).det * (Hsel C).det
        = (Hsel C).det * (Hsel C).det * ((Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det * (Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det) := by
          rw [hJ, mul_one]
      _ = (Hsel C).det * (Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det * (Hsel C).det * (Jwedge : Matrix (Fin 6) (Fin 6) ℝ).det := by
          ring
      _ = 1 := hd
  have hpos : 0 < (Hsel C).det := posDef_det_pos (Hsel_posDef hC)
  nlinarith

/-- `J · (t • J) · J = t • J` since `J² = 1`. -/
theorem Jwedge_conj_smul_self (t : ℝ) :
    (Jwedge : Matrix (Fin 6) (Fin 6) ℝ) * (t • Jwedge) * Jwedge = t • Jwedge := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Jwedge_mul_self, Matrix.one_mul]

/-- **STRONG-CP TOPOLOGICAL BLINDNESS OF `H(C)`.** For every positive definite `C` and every `t ∈ ℝ` such that
`C + t • J` remains positive definite, `H(C + t • J) = H(C)` identically. -/
theorem Hsel_topological_blind (hC : C.PosDef) (t : ℝ) (hCt : (C + t • Jwedge).PosDef) :
    Hsel (C + t • Jwedge) = Hsel C := by
  have hsol : Hsel C * (C + t • Jwedge) * Hsel C = Jwedge * (C + t • Jwedge) * Jwedge := by
    calc Hsel C * (C + t • Jwedge) * Hsel C
        = Hsel C * C * Hsel C + Hsel C * (t • Jwedge) * Hsel C := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = Jwedge * C * Jwedge + t • (Hsel C * Jwedge * Hsel C) := by
          rw [Hsel_solves hC, Matrix.mul_smul, Matrix.smul_mul]
      _ = Jwedge * C * Jwedge + t • Jwedge := by
          rw [Hsel_constraint hC]
      _ = Jwedge * C * Jwedge + Jwedge * (t • Jwedge) * Jwedge := by
          rw [Jwedge_conj_smul_self]
      _ = Jwedge * (C + t • Jwedge) * Jwedge := by
          rw [Matrix.mul_add, Matrix.add_mul]
  exact (Hsel_unique hCt (Hsel C) (Hsel_posDef hC) hsol).symm

/-- Non-vacuity of topological blindness: `(1 : ℝ) • Jwedge ≠ 0` so `C + Jwedge ≠ C`. -/
theorem topological_shift_ne (C : Matrix (Fin 6) (Fin 6) ℝ) : C + (1 : ℝ) • Jwedge ≠ C := by
  intro h
  have h05 := congrFun (congrFun h 0) 5
  simp [Jwedge] at h05

/-- **UNIVERSAL MULTI-FORCE STIFFNESS DILUTION.** Adding an isotropic vacuum background `c₂ • 1` onto `c₁ • 1 + Δ`
dilutes the effective perturbation inside `H(C)` by the exact stiffness ratio `c₁ / (c₁ + c₂)`. -/
theorem Hsel_multi_force_dilution (c1 c2 : ℝ) (hc1 : 0 < c1) (h12 : 0 < c1 + c2)
    (Δ : Matrix (Fin 6) (Fin 6) ℝ)
    (hP : (((c1 + c2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + Δ)).PosDef) :
    Hsel ((c1 + c2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + Δ) =
      Hsel (c1 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (c1 / (c1 + c2)) • Δ) := by
  have hs : 0 < c1 / (c1 + c2) := div_pos hc1 h12
  have hsc : (c1 / (c1 + c2)) • (((c1 + c2) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + Δ)) =
      c1 • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (c1 / (c1 + c2)) • Δ := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ h12.ne']
  rw [← hsc, Hsel_smul hP _ hs]

end SelectionIdentities

/-! ## 2. Uniqueness of the Hypercharge Direction `Y12` on the Sterile Singlet Space (Over `ℂ`) -/

section HyperchargeUniqueness

open Realization.Tenet.Generation.Gauge

/-- Ring homomorphism embedding Gaussian integers `GI = ℤ[i]` into `ℂ`. -/
abbrev giToCHom : GI →+* ℂ := GaussianInt.toComplex

/-- Realize any `16 × 16` operator `M : Mat` as `Matrix (Fin 16) (Fin 16) GI` and `Matrix (Fin 16) (Fin 16) ℂ`. -/
def matGI (M : Mat) : Matrix (Fin 16) (Fin 16) GI :=
  Matrix.of fun r c => entry M r.1 c.1

def opC (M : Mat) : Matrix (Fin 16) (Fin 16) ℂ :=
  (matGI M).map giToCHom

def A2G : Mat := msmul (-iGI) A2_0
def BLG : Mat := msmul (-iGI) BLb

def A2C : Matrix (Fin 16) (Fin 16) ℂ := opC A2G
def BLC : Matrix (Fin 16) (Fin 16) ℂ := opC BLG
def SsingC : Matrix (Fin 16) (Fin 16) ℂ := opC Ssing

set_option maxHeartbeats 0 in
/-- Kernel-verified action of `A2G` and `BLG` on `Ssing` directly as `Matrix (Fin 16) (Fin 16) GI` products,
plus `Y12 = 3 · A2G + 2 · BLG`. -/
theorem singlet_matGI_relations :
    matGI Y12 = (3 : GI) • matGI A2G + (2 : GI) • matGI BLG ∧
      matGI A2G * (matGI A2G * matGI Ssing) = (4 : GI) • matGI Ssing ∧
      matGI BLG * matGI Ssing = (3 : GI) • matGI Ssing ∧
      matGI BLG * (matGI A2G * matGI Ssing) = (3 : GI) • (matGI A2G * matGI Ssing) := by
  decide +kernel

theorem map_int_smul_matGI (n : ℤ) (P : Matrix (Fin 16) (Fin 16) GI) :
    ((n : GI) • P).map giToCHom = (n : ℂ) • P.map giToCHom := by
  ext r c
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_intCast]

theorem A2C_sq_SsingC : A2C * (A2C * SsingC) = (4 : ℂ) • SsingC := by
  unfold A2C SsingC opC
  rw [← Matrix.map_mul, ← Matrix.map_mul, singlet_matGI_relations.2.1]
  simpa using map_int_smul_matGI 4 (matGI Ssing)

theorem BLC_SsingC : BLC * SsingC = (3 : ℂ) • SsingC := by
  unfold BLC SsingC opC
  rw [← Matrix.map_mul, singlet_matGI_relations.2.2.1]
  simpa using map_int_smul_matGI 3 (matGI Ssing)

theorem BLC_A2C_SsingC : BLC * (A2C * SsingC) = (3 : ℂ) • (A2C * SsingC) := by
  unfold A2C BLC SsingC opC
  rw [← Matrix.map_mul, ← Matrix.map_mul, singlet_matGI_relations.2.2.2]
  have h := map_int_smul_matGI 3 (matGI A2G * matGI Ssing)
  rw [Matrix.map_mul] at h
  simpa using h

/-- Conjugate-product factorization on the actual `16 × 16` complex operator matrices:
`((−p) A2C + q BLC) · ((p A2C + q BLC) · SsingC) = (9 q² − 4 p²) • SsingC`. -/
theorem u1_conjugate_product_on_SsingC (p q : ℂ) :
    ((-p) • A2C + q • BLC) * ((p • A2C + q • BLC) * SsingC) = (9 * q ^ 2 - 4 * p ^ 2) • SsingC := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    A2C_sq_SsingC, BLC_SsingC, BLC_A2C_SsingC, smul_smul]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **OPERATOR-LEVEL UNIQUENESS OF THE HYPERCHARGE DIRECTION `Y12` (Audit row T3 / `StandardModel.lean`).**
For ANY complex coefficients `p, q ∈ ℂ`, if the `u(1)` combination `p • (−i A2₀) + q • (−i BLb)` annihilates a
nonzero state `v = SsingC *ᵥ w ≠ 0` in the colour-and-weak singlet space, then `2p = 3q` or `2p = −3q` — uniquely
fixing `Y12` (`p = 3, q = 2`) up to overall normalization and the right-isospin sign `A2₀ ↦ −A2₀`. -/
theorem hypercharge_singlet_direction_unique (p q : ℂ) (w : Fin 16 → ℂ)
    (hw : SsingC *ᵥ w ≠ 0)
    (hkill : (p • A2C + q • BLC) *ᵥ (SsingC *ᵥ w) = 0) :
    2 * p = 3 * q ∨ 2 * p = -3 * q := by
  have hprod : (((-p) • A2C + q • BLC) * ((p • A2C + q • BLC) * SsingC)) *ᵥ w = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hkill, Matrix.mulVec_zero]
  rw [u1_conjugate_product_on_SsingC p q, Matrix.smul_mulVec] at hprod
  have hscalar : 9 * q ^ 2 - 4 * p ^ 2 = 0 := (smul_eq_zero.mp hprod).resolve_right hw
  have hfac : (3 * q - 2 * p) * (3 * q + 2 * p) = 0 := by linear_combination hscalar
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination -h1
  · right; linear_combination h2

end HyperchargeUniqueness

end Realization.Tenet.SelectionAndSpanCapstone
