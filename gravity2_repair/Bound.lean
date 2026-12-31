import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Constraints in proper distance, signs, and inequalities used in the
odd-sector comparison. The spectral and analytic hypotheses are explicit. -/
noncomputable section
namespace GravityTwo.Bound

theorem curved_constraint (r u c v w K rho m' : ℝ)
    (hr : 0 < r) (hk : 0 < K)
    (dm : m' = 4 * Real.pi * r^2 * rho)
    (dv : K*(1 - u^2 - 2*r*u*c + v^2 + 2*r*v*w) = 2*m') :
    2*(1-u^2)/r^2-4*u*c/r + ((w+2*v/r)^2 - (w^2+2*(v/r)^2)) =
       16*Real.pi*rho/K := by
  field_simp
  rw [dm] at dv
  nlinarith [dv]

theorem curved_momentum (r u v w : ℝ) (hr : 0 < r) :
    -2*u*((r*w-v)/r^2)+2*u*(w-v/r)/r = 0 := by
  field_simp
  ring

theorem cap_curvature (r u c k : ℝ) (hr : 0 < r)
    (hu : u^2 = 1 - k*r^2) (hc : u*c = -k*r) :
    2*(1-u^2)/r^2 - 4*(u*c)/r = 6*k := by
  rw [hu,hc]
  field_simp
  ring

theorem trapped (r u v M K : ℝ) (hr : 0 < r) (hu : 0 < u) (hv : 0 ≤ v)
    (hk : 0 < K) (eq : K*r*(1-u^2+v^2) = 2*M) :
    (2*(u-v)/r < 0 ↔ K*r < 2*M) ∧
    (2*(u-v)/r = 0 ↔ K*r = 2*M) ∧
    -2*(u+v)/r < 0 ∧ 0 < 2*(u+v)/r := by
  have h : 0 < K*r := mul_pos hk hr
  have h₀ : 2*(u-v)/r < 0 ↔ 0 < v-u := by
    rw [div_lt_iff₀ hr]
    constructor <;> intro q <;> linarith
  have h₁ : 2*(u-v)/r = 0 ↔ v=u := by
    rw [div_eq_zero_iff]
    constructor
    · rintro (h|h) <;> linarith
    · rintro rfl
      left
      ring
  refine ⟨h₀.trans ?_,h₁.trans ?_,div_neg_of_neg_of_pos (by linarith) hr,
           div_pos (by linarith) hr⟩
  · rw [← eq,← mul_lt_mul_iff_right₀ h]
    have hh : 0 < v+u := by linarith
    rw [← mul_lt_mul_iff_left₀ hh]
    constructor <;> intro q <;> nlinarith
  · rw [← eq]
    constructor
    · rintro rfl
      ring
    · intro q
      have hh : (1:ℝ) = 1-u^2+v^2 :=
        mul_left_cancel₀ h.ne' (by simpa only [mul_one] using q)
      nlinarith

theorem cosine_exchange (a b : ℝ) :
    (1-Real.cos (a+b) + (1-Real.cos (a-b)))/2 =
    (1-Real.cos a)+(1-Real.cos b)-(1-Real.cos a)*(1-Real.cos b) := by
  rw [Real.cos_add,Real.cos_sub]
  ring

theorem potential_floor (lambda A B z : ℝ)
    (hl : 0 ≤ lambda) (ha : A ≤ 2) (hb : 0 ≤ B) (h : 2*B ≤ z) :
    -lambda*z ≤ -lambda*A*B := by
  have q : A*B ≤ z := by nlinarith [mul_le_mul_of_nonneg_right ha hb]
  nlinarith [mul_le_mul_of_nonneg_left q hl]

theorem stiffness_floor (lambda u : ℝ) (hl : 0 ≤ lambda) (hu : u ≤ 2) :
    1-2*lambda ≤ 1-lambda*u := by nlinarith

theorem nonvanishing (pvac n g : ℝ) (hg : 0 ≤ g) (hs : g ≤ 1/5)
    (hn : n ≤ 48*g^2*(673/1400)) (hp : 1-pvac ≤ n) :
    77/1000 < pvac := by
  nlinarith [mul_nonneg hg (sub_nonneg.mpr hs)]

theorem pair_cost (single joined extra : ℝ) (h : 1/50 < joined-single)
    (hx : 0 ≤ extra) : single + 1/50 < joined + extra := by linarith

#print axioms curved_constraint
#print axioms curved_momentum
#print axioms cap_curvature
#print axioms trapped
#print axioms cosine_exchange
#print axioms potential_floor
#print axioms stiffness_floor
#print axioms nonvanishing
#print axioms pair_cost
end GravityTwo.Bound
