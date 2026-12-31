import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Algebra for the static fluid and stability comparison.
The ODE existence argument, geometric rigidity theorem, interval propagation
and radial variational formula are separate inputs in EQUILIBRIUM.md. -/
namespace GravityTwo.Equilibrium

theorem conformal_scalar (R lap grad k rho S : ℝ)
    (ham : R = 4*k*rho) (lapse : lap = k*(rho+S)) :
    R-4*(lap-grad)-2*grad = 2*grad-4*k*S := by
  rw [ham,lapse]
  ring

theorem rigidity (grad k S : ℝ) (hg : 0 ≤ grad) (hk : 0 < k) (hs : S ≤ 0)
    (flat : 2*grad-4*k*S = 0) : grad = 0 ∧ S = 0 := by
  have hn := mul_nonpos_of_nonneg_of_nonpos hk.le hs
  have e : k*S = 0 := by linarith
  exact ⟨by linarith, (mul_eq_zero.mp e).resolve_left hk.ne'⟩

theorem fluid (s b p rho : ℝ) (he : rho=s+b) (hp : p=s/3-b)
    (hb : 0 < b) (hp' : 0 ≤ p) :
    rho=3*p+4*b ∧ 3*(rho+p)=4*s ∧ p<rho := by
  constructor
  · linarith
  constructor <;> linarith

theorem enthalpy_bounds (p d : ℝ) (hp : 0 ≤ p) (hd : 1/3 + p ≤ d)
    (hc : d ≤ 1/3 + 13/50) :
    -(1:ℝ)/3 ≤ 1+2*p-2*d ∧ 1+2*p-2*d ≤ 1/3 := by
  constructor <;> linarith

theorem lower_volume (r k M V pi : ℝ) (hk : 0 < k)
    (hm : 0 < M) (hp : 0 < pi) (exterior : 2*M < k*r)
    (volume : 4*pi*r^3 ≤ 3*V) : 4*pi*(2*M/k)^3 < 3*V := by
  have h : 2*M/k < r := (div_lt_iff₀ hk).2 (by linarith)
  have h' : (2*M/k)^3 < r^3 := pow_lt_pow_left₀ h (by positivity) (by decide)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h' (by positivity)) volume

theorem positive_radial_spectrum (G Q W Z lam : ℝ)
    (hz : 0 < Z) (hw : 0 < W)
    (kin : (28518893/1587000)*Z ≤ G)
    (pot : Q ≤ (271183/15625)*Z)
    (weight : W ≤ (143/12)*Z)
    (mode : lam*W = G-Q) :
    1/20 < lam := by
  apply lt_of_mul_lt_mul_right _ hw.le
  linarith only [hz,kin,pot,weight,mode]

theorem pressure_separation (m E h d y : ℝ) (hd : 0 < d)
    (he : 0 < E) (scale : m*d = h*y)
    (low : (5001/5000)*E*d < h*y)
    (high : h*y < (2001/2000)*E*d) :
    1/5000 < m/E-1 ∧ m/E-1 < 1/2000 := by
  have a := lt_of_mul_lt_mul_right (show (5001/5000)*E*d < m*d by linarith) hd.le
  have b := lt_of_mul_lt_mul_right (show m*d < (2001/2000)*E*d by linarith) hd.le
  constructor
  · have : 5001/5000 < m/E := (lt_div_iff₀ he).2 a
    linarith
  · have : m/E < 2001/2000 := (div_lt_iff₀ he).2 b
    linarith

#print axioms conformal_scalar
#print axioms rigidity
#print axioms fluid
#print axioms enthalpy_bounds
#print axioms lower_volume
#print axioms positive_radial_spectrum
#print axioms pressure_separation
end GravityTwo.Equilibrium
