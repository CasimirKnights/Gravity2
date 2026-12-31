import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Realization.Tenet.Covariance

/-!
# KernelSign — the cell's kernel is the iteration whose fixed points are the Hodge stars; the action is blind to scale

The kernel identity's polynomial is `r(X) = (3X − X³)/2` (`cell_kernel.py`; the author's `serum_lean/kernel_identity`). Written
without division, `2·r(X) = X + X + X − X·X·X`. In any ring:

* `kernel_fixed` : if `X * X = 1` then `2·r(X) = 2·X` — the square roots of one are fixed. With `X = J * H` this is the Euclidean
  Hodge star (`StressBalance.star_involution`).
* `kernel_fixed_real_time` : if `Y * Y = -1` then `Y + Y + Y + Y * Y * Y = Y + Y` — the same statement turned a quarter, for the
  real-time star (`Lorentzian.star_complex`).
* `kernel_error_squares` : `4 − (2·r(X))² = (1 − X²)²·(4 − X²)` — one step squares the distance from `X² = 1`. So iterating the kernel
  on `C * J` (suitably scaled) converges to its sign, which is the star: the `|·|` of `H(C) = C^(−½)|C^(½) J C^(½)|C^(−½)`.
* `twoform_entry_scale_blind` (commutative ring) : every entry of the two-form metric `√g·(g⁻¹ ∧ g⁻¹)` is unchanged by `g → ω·g`
  (`√g → ω²·√g`, `g⁻¹ → τ·g⁻¹`, `ω·τ = 1`). The law's action is built from that metric alone, so it contains no scale: a uniform
  vacuum term cannot enter through it (`lorentzian_form.py` part 1, `shape_and_scale.py` part 1).

Added the same night by the later reply in the same conversation (an earlier attempt at that reply wrote the four theorems above;
this file was overwritten by mistake and restored from the transcript; those four are unchanged):

* `kernel_polynomial` (commutative ring) : `2 (32u³ − 24u² + 1) = 3X − X³` at `X = 1 − 4u`.
* `kernel_step_to_sign` : if `X` commutes with `S` and `S * S = 1`, then `(3X − X³) − 2S = −(X − S)² (X + 2S)`: one step of the
  kernel squares the distance to that particular square root of one.

Added 2026-12-16 (the audit of that day, row P6, draft D3): the two-form metric as an object.
* `twoFormMetric g = √(det g) • Λ²(g⁻¹)` for a real 4 × 4 matrix `g`.
* `twoFormMetric_conformal` : `H(ω • g) = H(g)` for every invertible `g` and `ω ≠ 0` (the statement `twoform_entry_scale_blind`
  was cited for; that theorem stays as the scalar identity it is).
* `twoFormMetric_constraint` : `H(g) J H(g) = J` for symmetric `g` with `det g > 0`.
* `twoFormMetric_one`, `twoForm_needs_sqrt_det` (without `√det` the conformal invariance fails at `g = 1`, `ω = 2`),
  `twoFormMetric_frame` (for `det E = 1` with inverse `F`, `H(F Fᵀ) = (Λ²E)ᵀ Λ²E`).
Positivity and selection (`H(H(g)⁻¹) = H(g)`) need the matrix square root and are in `Selection.lean`.
The kernel's iteration converging to the sign is not proved (checklist, "Not gating, owed"); the theorems above are
one-step identities.
-/

namespace Realization.Tenet.KernelSign

variable {R : Type*} [Ring R] (X Y : R)

theorem kernel_fixed (h : X * X = 1) : X + X + X - X * X * X = X + X := by
  calc X + X + X - X * X * X = X + X + X - (X * X) * X := by noncomm_ring
    _ = X + X + X - 1 * X := by rw [h]
    _ = X + X := by noncomm_ring

theorem kernel_fixed_real_time (h : Y * Y = -1) : Y + Y + Y + Y * Y * Y = Y + Y := by
  calc Y + Y + Y + Y * Y * Y = Y + Y + Y + (Y * Y) * Y := by noncomm_ring
    _ = Y + Y + Y + (-1) * Y := by rw [h]
    _ = Y + Y := by noncomm_ring

theorem kernel_error_squares :
    (1 + 1 + 1 + 1) - (X + X + X - X * X * X) * (X + X + X - X * X * X)
      = (1 - X * X) * (1 - X * X) * ((1 + 1 + 1 + 1) - X * X) := by
  noncomm_ring

theorem twoform_entry_scale_blind {K : Type*} [CommRing K] (s ω τ m1 m2 m3 m4 : K) (h : ω * τ = 1) :
    (ω * ω * s) * ((τ * m1) * (τ * m2) - (τ * m3) * (τ * m4)) = s * (m1 * m2 - m3 * m4) := by
  calc (ω * ω * s) * ((τ * m1) * (τ * m2) - (τ * m3) * (τ * m4))
      = (ω * τ) * (ω * τ) * (s * (m1 * m2 - m3 * m4)) := by ring
    _ = s * (m1 * m2 - m3 * m4) := by rw [h]; ring

theorem kernel_polynomial {K : Type*} [CommRing K] (u : K) :
    2 * (32 * u ^ 3 - 24 * u ^ 2 + 1) = 3 * (1 - 4 * u) - (1 - 4 * u) ^ 3 := by
  ring

theorem kernel_step_to_sign (S : R) (hXS : X * S = S * X) (hS : S * S = 1) :
    (X + X + X - X * X * X) - (S + S) = -((X - S) * (X - S) * (X + S + S)) := by
  have h1 : (X - S) * (X - S) = X * X - (X * S + X * S) + 1 := by
    calc (X - S) * (X - S) = X * X - X * S - S * X + S * S := by noncomm_ring
      _ = X * X - X * S - X * S + 1 := by rw [hS, ← hXS]
      _ = X * X - (X * S + X * S) + 1 := by noncomm_ring
  have e1 : X * S * X = X * X * S := by rw [mul_assoc, ← hXS, ← mul_assoc]
  have e2 : X * S * S = X := by rw [mul_assoc, hS, mul_one]
  symm
  calc -((X - S) * (X - S) * (X + S + S)) = -((X * X - (X * S + X * S) + 1) * (X + S + S)) := by rw [h1]
    _ = -(X * X * X + X * X * S + X * X * S - (X * S * X + X * S * X) - (X * S * S + X * S * S)
          - (X * S * S + X * S * S) + (X + S + S)) := by noncomm_ring
    _ = -(X * X * X + X * X * S + X * X * S - (X * X * S + X * X * S) - (X + X) - (X + X) + (X + S + S)) := by
          rw [e1, e2]
    _ = (X + X + X - X * X * X) - (S + S) := by noncomm_ring

/-! ### The two-form metric itself (2026-12-16; the audit of that day, row P6, draft D3)

`twoform_entry_scale_blind` above is a scalar identity in seven free symbols; that its symbols are `√g` and entries of
`g⁻¹` was said only in words. Here the two-form metric is DEFINED from a 4 × 4 matrix `g`, with Mathlib's
determinant, inverse and real square root and `Covariance.wedge2`, and the two claims are proved about it. -/

section TwoForm

open Realization.Tenet.Covariance
open scoped Matrix

/-- THE TWO-FORM METRIC of a four-metric `g`: `H(g) = √(det g) · Λ²(g⁻¹)` (`twoform_metric` in
`python_algos/sedenion_sm/shape_and_scale.py`). -/
noncomputable def twoFormMetric (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Real.sqrt g.det • wedge2 g⁻¹

/-- THE TWO-FORM METRIC SEES ONLY THE CONFORMAL CLASS: for every invertible `g` and every `ω ≠ 0`,
`H(ω • g) = H(g)` (`√det` gains `ω²`, `Λ²(g⁻¹)` loses it). -/
theorem twoFormMetric_conformal (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : IsUnit g.det) (ω : ℝ) (hω : ω ≠ 0) :
    twoFormMetric (ω • g) = twoFormMetric g := by
  have hinv : (ω • g)⁻¹ = ω⁻¹ • g⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul (A := g) hg, inv_mul_cancel₀ hω,
      one_smul]
  have hdet : (ω • g).det = ω ^ 4 * g.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsq : Real.sqrt (ω ^ 4 * g.det) = ω ^ 2 * Real.sqrt g.det := by
    rw [Real.sqrt_mul (by positivity) g.det, show ω ^ 4 = (ω ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  unfold twoFormMetric
  rw [hinv, hdet, hsq, wedge2_smul, smul_smul]
  congr 1
  rw [show ω ^ 2 * Real.sqrt g.det * (ω⁻¹ * ω⁻¹) = Real.sqrt g.det * (ω * ω⁻¹) * (ω * ω⁻¹) by ring,
    mul_inv_cancel₀ hω, mul_one, mul_one]

/-- THE TWO-FORM METRIC KEEPS THE WEDGE PAIRING: for every symmetric `g` with `det g > 0`, `H J H = J`. -/
theorem twoFormMetric_constraint (g : Matrix (Fin 4) (Fin 4) ℝ) (hsym : gᵀ = g) (hpos : 0 < g.det) :
    twoFormMetric g * Jwedge * twoFormMetric g = Jwedge := by
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hWt : (wedge2 g⁻¹)ᵀ = wedge2 g⁻¹ := by
    rw [← wedge2_transpose, Matrix.transpose_nonsing_inv, hsym]
  have hdet : g⁻¹.det * g.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul (A := g) hgu, Matrix.det_one]
  have hpair : wedge2 g⁻¹ * Jwedge * wedge2 g⁻¹ = g⁻¹.det • Jwedge := by
    have h := wedge_preserves_pairing g⁻¹
    rwa [hWt] at h
  unfold twoFormMetric
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hpair, smul_smul, smul_smul,
    Real.mul_self_sqrt hpos.le, mul_comm g.det, hdet, one_smul]

/-- The flat metric has the flat two-form metric. -/
theorem twoFormMetric_one : twoFormMetric 1 = 1 := by
  unfold twoFormMetric
  rw [Matrix.det_one, Real.sqrt_one, one_smul, inv_one, wedge2_one]

/-- A FALSE VARIANT, shown false (non-vacuity of `twoFormMetric_conformal`): without the factor `√(det g)` the
induced metric `Λ²(g⁻¹)` is NOT conformally invariant: at `g = 1`, `ω = 2` it changes by `1/4`. -/
theorem twoForm_needs_sqrt_det :
    wedge2 ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ ≠ wedge2 (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ := by
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hinv, inv_one, wedge2_smul, wedge2_one]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [Matrix.smul_apply, Matrix.one_apply] at h00

/-- THE GEOMETRY OF A DETERMINANT-ONE FRAME. If `E` has determinant one and inverse `F`, the two-form metric of the
metric `F Fᵀ` (for which `E` is an orthonormal coframe) is `(Λ²E)ᵀ Λ²E` (`StressSpace.equation_is_stress_in_frame`
uses this geometry). -/
theorem twoFormMetric_frame (E F : Matrix (Fin 4) (Fin 4) ℝ) (hEF : E * F = 1) (hFE : F * E = 1)
    (hdet : E.det = 1) : twoFormMetric (F * Fᵀ) = (wedge2 E)ᵀ * wedge2 E := by
  have hdetF : F.det = 1 := by
    have h := congrArg Matrix.det hEF
    rwa [Matrix.det_mul, Matrix.det_one, hdet, one_mul] at h
  have hdetg : (F * Fᵀ).det = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, hdetF, one_mul]
  have hinv : (F * Fᵀ)⁻¹ = Eᵀ * E := by
    apply Matrix.inv_eq_left_inv
    calc Eᵀ * E * (F * Fᵀ) = Eᵀ * (E * F) * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = (F * E)ᵀ := by rw [hEF, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hFE, Matrix.transpose_one]
  unfold twoFormMetric
  rw [hdetg, Real.sqrt_one, one_smul, hinv, wedge2_mul, wedge2_transpose]

end TwoForm

end Realization.Tenet.KernelSign
