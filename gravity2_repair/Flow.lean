import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Spherical constraints and null expansions in proper radial distance.
The differentiated mass and velocity identities are supplied explicitly. -/
noncomputable section
namespace GravityTwo.Flow

theorem hamiltonian (r v w K rho m' : ℝ)
    (hr : 0 < r) (hk : 0 < K)
    (dm : m' = 4 * Real.pi * r^2 * rho)
    (dv : K*(v^2 + 2*r*v*w) = 2*m') :
    (w+2*v/r)^2 - (w^2+2*(v/r)^2) = 16*Real.pi*rho/K := by
  field_simp
  rw [dm] at dv
  nlinarith [dv]

theorem momentum (r v w : ℝ) (hr : 0 < r) :
    -2*((r*w-v)/r^2)+2*(w-v/r)/r = 0 := by
  field_simp
  ring

def out (r v : ℝ) : ℝ := 2*(1-v)/r
def inward (r v : ℝ) : ℝ := -2*(1+v)/r

theorem sign_pair (r v m K : ℝ) (hr : 0 < r) (hk : 0 < K)
    (hv : 0 ≤ v) (con : K*r*v^2 = 2*m) :
    (out r v < 0 ↔ K*r < 2*m) ∧
    (out r v = 0 ↔ K*r = 2*m) ∧
    inward r v < 0 ∧ 0 < out r (-v) := by
  have hkr : 0 < K*r := mul_pos hk hr
  have h₁ : out r v < 0 ↔ 1 < v := by
    unfold out
    rw [div_lt_iff₀ hr]
    constructor <;> intro h <;> linarith
  have h₂ : out r v = 0 ↔ v = 1 := by
    unfold out
    rw [div_eq_zero_iff]
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      left
      linarith
  refine ⟨h₁.trans ?_, h₂.trans ?_, ?_, ?_⟩
  · rw [← con, ← mul_lt_mul_iff_right₀ hkr]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · rw [← con]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      have e : 1 = v^2 := mul_left_cancel₀ hkr.ne' (by simpa using h : (K*r)*1 = (K*r)*v^2)
      nlinarith
  · exact div_neg_of_neg_of_pos (by linarith) hr
  · exact div_pos (by linarith) hr

theorem future_causal (v radial angularSq : ℝ)
    (hn : 0 ≤ angularSq) (hc : (radial + v)^2 + angularSq ≤ 1) :
    radial ≤ 1 - v := by
  nlinarith [sq_nonneg (radial+v-1)]

theorem no_outward (v radial angularSq : ℝ) (hv : 1 ≤ v)
    (hn : 0 ≤ angularSq) (hc : (radial + v)^2 + angularSq ≤ 1) :
    radial ≤ 0 := by
  linarith [future_causal v radial angularSq hn hc]

theorem slicing (v t f : ℝ) (hf : f = 1-v^2) (h : 0 < f)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1 - t^2*v^2)/f ≥ 1 := by
  apply (le_div_iff₀ h).mpr
  nlinarith [mul_nonneg (show 0 ≤ 1-t^2 by nlinarith) (sq_nonneg v)]

theorem optical_rank (v : ℝ) :
    (v^2-1)*1-v*v = -1 ∧ (v=1 → v^2-1=0) := by
  constructor
  · ring
  · rintro rfl
    norm_num

#print axioms hamiltonian
#print axioms momentum
#print axioms sign_pair
#print axioms future_causal
#print axioms no_outward
#print axioms slicing
#print axioms optical_rank
end GravityTwo.Flow
