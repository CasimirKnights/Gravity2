import Realization.Tenet.TotalUnificationCapstone
import Mathlib.Analysis.Matrix.PosDef

/-!
Independent checks for Gravity 2, sections 7, 7A, 9 and 10A.
The original project supplies the matrix selector, populations' constants, exterior
power, compactness polynomial and transverse potential. The interpolating family,
regular metric example and branch hypotheses are specified here. There is no
assumption that the interpolation solves a field equation.
-/

noncomputable section
namespace Gravity2Audit

open scoped Matrix MatrixOrder
open Realization.Tenet.Covariance Realization.Tenet.Selection
open Realization.Tenet.RecursiveBusPacking Realization.Tenet.TotalUnificationCapstone
open Realization.Tenet.StasisHorizonAndCavity

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev M6 := Matrix (Fin 6) (Fin 6) ℝ

/-- D69–74 and the two population shifts in the settling calculation. -/
def filled (u : ℝ) : M6 :=
  Ccell (cStasis - u * rhoStasisReturn / 12) (pStasis + u * rhoStasisReturn / 4)

theorem filled_continuous : Continuous filled := by
  unfold filled Ccell Csqueeze
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem filled_endpoints :
    filled 0 = Ccell cStasis pStasis ∧
    filled 1 = (1 / 3 : ℝ) • (1 : M6) ∧
    pStasis + rhoStasisReturn / 4 = 0 ∧
    Hsel (filled 1) = 1 ∧ (filled 1).det = 1 / 729 := by
  have hc : cStasis - rhoStasisReturn / 12 = 1 / 3 := by
    unfold cStasis rhoStasisReturn
    ring
  have hp : pStasis + rhoStasisReturn / 4 = 0 := by
    unfold pStasis rhoStasisReturn
    ring
  have he : filled 1 = (1 / 3 : ℝ) • (1 : M6) := by
    unfold filled
    rw [one_mul, hc, hp]
    unfold Ccell Csqueeze
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  refine ⟨by simp [filled], he, hp, ?_, ?_⟩
  · rw [he, vacuum_scalar _ (by norm_num)]
  · rw [he, Matrix.det_smul, Matrix.det_one]
    norm_num

private theorem interpolate_pos {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 < (1 - u) * a + u * (1 / 3) := by
  rcases hv.eq_or_lt with h | h
  · rw [h]
    norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
      (mul_nonneg hu (by norm_num))

theorem filled_nonsingular {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    (filled u).PosDef ∧ 0 < (filled u).det := by
  obtain ⟨_, hplus, hminus, _, _⟩ := stasis_return_restores_flat
  suffices h : (filled u).PosDef from ⟨h, h.det_pos⟩
  apply Ccell_posDef
  · convert interpolate_pos hminus hu hv using 1
    unfold cStasis pStasis rhoStasisReturn
    ring
  · convert interpolate_pos hplus hu hv using 1
    unfold cStasis pStasis rhoStasisReturn
    ring

/-- In particular imposing the polynomial shell closure places no obstacle
to cancelling the pressure with a full rank interior matrix. -/
theorem wall_and_interior :
    horizonOverWall 1 = 1 ∧ pStasis + rhoStasisReturn / 4 = 0 ∧
    Hsel (filled 1) = 1 ∧ 0 < (filled 1).det :=
  ⟨(israel_horizon_on_wall_iff 1).mpr rfl, filled_endpoints.2.2.1,
    filled_endpoints.2.2.2.1, (filled_nonsingular (u := 1) (by norm_num) le_rfl).2⟩

/-! The regular (v,r) block, two unit angular forms and unit scale. -/
def g (f : ℝ) : M4 := !![-f, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def gi (f : ℝ) : M4 := !![0, 1, 0, 0; 1, f, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem regular_metric (f : ℝ) :
    gi f * g f = 1 ∧ (gi f) 1 1 = f ∧ (g f).det = -1 ∧ (gi f).det = -1 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, g, gi]
  · simp [det_four, g]
  · simp [det_four, gi]

def H (f : ℝ) := wedge2 (gi f)
def C (f : ℝ) := wedge2 (g f)

private theorem signed_pairing (A : M4) (hs : Aᵀ = A) (hd : A.det = -1) :
    wedge2 A * Jwedge * wedge2 A = -Jwedge := by
  have hp := wedge_preserves_pairing A
  rwa [← wedge2_transpose, hs, hd, neg_one_smul] at hp

theorem signed_family (f : ℝ) :
    H f * C f = 1 ∧ H f * Jwedge * H f = -Jwedge ∧
    H f * C f * H f = -(Jwedge * C f * Jwedge) ∧ (C f).det ≠ 0 := by
  obtain ⟨hinv, _, hd, hdi⟩ := regular_metric f
  have hm : H f * C f = 1 := by
    rw [H, C, ← wedge2_mul, hinv, wedge2_one]
  have hp : C f * Jwedge * C f = -Jwedge := by
    apply signed_pairing _ _ hd
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hm, ?_, ?_, ?_⟩
  · apply signed_pairing _ _ hdi
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have ha := congrArg (fun B : M6 => H f * B) hp
    simp only [← mul_assoc, hm, one_mul, mul_neg] at ha
    rw [hm, one_mul, ha, neg_mul, mul_assoc, Jwedge_mul_self, mul_one, neg_neg]
  · have hdet := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact right_ne_zero_of_mul_eq_one hdet

theorem null_normal_full_rank :
    (gi 0) 1 1 = 0 ∧ H 0 * C 0 = 1 ∧ H 0 * Jwedge * H 0 = -Jwedge ∧
    H 0 * C 0 * H 0 = -(Jwedge * C 0 * Jwedge) ∧ (C 0).det ≠ 0 :=
  ⟨(regular_metric 0).2.1, signed_family 0⟩

/-- Squaring the ordinary, outward-facing junction loses precisely the sign of 1−x. -/
theorem ordinary_iff (x : ℝ) :
    1 - Real.sqrt (1 - horizonOverWall x) = x ↔ x ≤ 1 := by
  rw [one_sub_horizonOverWall, Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    linarith [abs_nonneg (1 - x)]
  · intro h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Conditional on the surface equilibrium equation and p ≤ σ. -/
theorem stress_bound {y σ p : ℝ} (hy : 0 < y) (hs : 0 < σ)
    (he : (1 - y) * σ = 4 * y * p) (hd : p ≤ σ) :
    1 / 5 ≤ y ∧ horizonOverWall (1 - y) ≤ 24 / 25 := by
  have hb : 1 / 5 ≤ y := by
    apply le_of_mul_le_mul_right _ hs
    linarith [mul_le_mul_of_nonneg_left hd hy.le]
  refine ⟨hb, ?_⟩
  unfold horizonOverWall
  nlinarith [sq_nonneg (y - 1/5)]

/-- Conditional on the second variation in section 9A. The bound is rational
and conservative, so no root finder or floating point ordering is needed. -/
theorem causal_bound {y b : ℝ} (hy : 0 < y) (hb : b ≤ 1)
    (hmin : 0 < (1 + 3*y) * (b - (1-y)*(1+2*y+3*y^2)/(4*y^2*(1+3*y)))) :
    horizonOverWall (1 - y) < 843742 / 1000000 := by
  have h1 : 0 < 1 + 3*y := by linarith
  have h2 : 0 < 4*y^2*(1+3*y) := by positivity
  have h3 := sub_pos.mp (pos_of_mul_pos_right hmin h1.le)
  have hc : 0 < 15*y^3 + 3*y^2 - y - 1 := by
    linarith [(div_lt_iff₀ h2).mp (lt_of_lt_of_le h3 hb)]
  by_contra! h
  unfold horizonOverWall at h
  have hu : y^2 ≤ 156258 / 1000000 := by linarith
  have hl : 395295 / 1000000 < y := by
    linarith only [hu, hc, mul_le_mul_of_nonneg_left hu hy.le]
  linarith only [hl, hu, sq_nonneg (y - 395295 / 1000000)]

/-- Near-wall scaling from the numerical convention, choosing the distance
coordinate t so η_rad = 1/t. It has the same reciprocal product for all t>0. -/
theorem reciprocal_product (l R t : ℝ) (ht : 0 < t) :
    Real.sqrt 2 * t * (1/t) = Real.sqrt 2 ∧
    plebanskiTransverseBarrier l R (Real.sqrt 2 * t) (1/t) =
      (l * (l + 1) / R^2) * Real.sqrt 2 * t^2 := by
  constructor
  · field_simp
  · unfold plebanskiTransverseBarrier
    rw [one_div, div_inv_eq_mul]
    ring

theorem ratio_limit (l R : ℝ) :
    Filter.Tendsto (fun t : ℝ => plebanskiTransverseBarrier l R (Real.sqrt 2 * t) (1/t))
      (nhds 0) (nhds 0) := by
  simp only [plebanskiTransverseBarrier, one_div, div_inv_eq_mul]
  have h : Continuous (fun t : ℝ => l * (l + 1) / R^2 * (Real.sqrt 2 * t * t)) := by
    fun_prop
  simpa using h.tendsto 0

#print axioms filled_continuous
#print axioms filled_endpoints
#print axioms filled_nonsingular
#print axioms wall_and_interior
#print axioms regular_metric
#print axioms signed_family
#print axioms null_normal_full_rank
#print axioms ordinary_iff
#print axioms stress_bound
#print axioms causal_bound
#print axioms reciprocal_product
#print axioms ratio_limit

end Gravity2Audit
