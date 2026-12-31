import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inverse dust construction. Only the algebra of the comparison is
formalized here. The ODE, differentiation, averaging and continuity arguments
are in COLLAPSE.md. -/
noncomputable section
namespace GravityTwo.Collapse

theorem escape_slope (e2 : ℝ) (h : 9/25 < e2) (h1 : e2 < 1) :
    0 < (1-e2)/(3*e2) ∧ (1-e2)/(3*e2) < 16/27 := by
  have hp : 0 < 3*e2 := by linarith
  constructor
  · exact div_pos (by linarith) hp
  · apply (div_lt_iff₀ hp).2
    linarith

theorem bootstrap (z h a b : ℝ)
    (hz : 0 < z) (hz' : z < 16/27) (hh : 0 ≤ h) (hh' : h ≤ 1/20)
    (ha : 0 ≤ a) (ha' : a ≤ 7/10) (hb : 0 ≤ b) (hb' : b ≤ 7/10) :
    0 < z * (1-h-(1+h/2)*a+(h/2)*b) ∧
    z * (1-h-(1+h/2)*a+(h/2)*b) < 7/10 := by
  have lo : 0 < 1-h-(1+h/2)*a+(h/2)*b := by
    nlinarith [mul_nonneg hh hb, mul_le_mul hh' ha' ha (by norm_num : (0:ℝ) ≤ 1/20)]
  have hi : 1-h-(1+h/2)*a+(h/2)*b ≤ 1 := by
    nlinarith [mul_nonneg hh ha, mul_le_mul_of_nonneg_left hb' hh]
  exact ⟨mul_pos hz lo, by nlinarith [mul_le_mul_of_nonneg_left hi hz.le]⟩

theorem shell_order (g X d : ℝ) (hg : 0 < g) (hx : 1 ≤ X) (hd : 0 < d)
    (hd1 : d ≤ 1) : 0 < X*g + d*(1-g) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hd1 hx)) hg.le]

theorem no_negative_minimum (R m dm K Y Ydd : ℝ)
    (hR : 0 < R) (hK : 0 < K) (hm : 0 < m) (hdm : 0 < dm)
    (hY : Y ≤ 0) (hdd : 0 ≤ Ydd)
    (field : K*R^3*Ydd = 2*m*Y - dm*R) : False := by
  have h1 : 0 ≤ K*R^3*Ydd := by positivity
  have h2 : m*Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hY
  nlinarith [mul_pos hdm hR]

theorem normal_sign (v e s : ℝ) (hv : 0 ≤ v) (he : 0 < e)
    (h : v^2 - e^2 = s-1) : (e < v ↔ 1 < s) := by
  constructor
  · intro h1
    nlinarith [mul_pos (sub_pos.mpr h1) (add_pos_of_nonneg_of_pos hv he)]
  · intro h1
    by_contra! h2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hv he.le)]

theorem comoving_conservation (rho m' r y : ℝ) (hr : 0 < r) (hy : 0 < y)
    (h : m' = 4*Real.pi*r^2*y*rho) :
    rho = m' / (4*Real.pi*r^2*y) := by
  rw [h]
  have hp := Real.pi_pos
  field_simp

end GravityTwo.Collapse
#print axioms GravityTwo.Collapse.escape_slope
#print axioms GravityTwo.Collapse.bootstrap
#print axioms GravityTwo.Collapse.shell_order
#print axioms GravityTwo.Collapse.no_negative_minimum
#print axioms GravityTwo.Collapse.normal_sign
#print axioms GravityTwo.Collapse.comoving_conservation
