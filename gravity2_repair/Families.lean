import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine a density ceiling and a heat-trace lower bound. Analytic hypotheses
are isolated at the input. No assumption about n=2^k-1 is used. -/
namespace GravityTwo.Families

theorem compactness (K r M p : ℝ) (hk : 0 < K) (hr : 0 < r) (hm : 0 < M)
    (hu : M ≤ 2) (hp : 0 < p) (density : 3*M ≤ 2*p*r^3) (trap : K*r ≤ 2*M) :
    3*K^3 ≤ 64*p := by
  have h1 : (K*r)^3 ≤ (2*M)^3 := pow_le_pow_left₀ (by positivity) trap 3
  rw [mul_pow,mul_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left density (show 0 ≤ K^3 by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*p by positivity)
  have h4 : M^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ hm.le hu 2
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 16*p*M by positivity)
  apply le_of_mul_le_mul_right _ hm
  linarith only [h2,h3,h5]

theorem trace_lower (p z w : ℝ) (hp : 0 < p) (hz : 0 ≤ z) (hm : z ≤ 4)
    (heat : 4*p ≤ 3*(8+z)*w) : p ≤ 9*w := by
  have hw : 0 < w := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz h]
  nlinarith [mul_le_mul_of_nonneg_right hm hw.le]

theorem count_ceiling (K p N w : ℝ) (hk : 0 < K) (hp : 3 < p)
    (h : K = w*N) (h1 : p ≤ 9*w) (h2 : 3*K^3 ≤ 64*p) :
    0 < N ∧ N < 12 := by
  have hw : 0 < w := by linarith
  constructor
  · by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.le hn]
  · by_contra! hn
    have h3 : 4*p ≤ 3*K := by nlinarith [mul_le_mul_of_nonneg_left hn hw.le]
    have h4 := pow_le_pow_left₀ (show 0 ≤ 4*p by linarith) h3 3
    have h5 : 9 < p^2 := by nlinarith
    have h6 := mul_lt_mul_of_pos_right h5 (show 0 < p by linarith)
    linarith only [h2,h4,h6]

theorem only_three (n : ℕ) (N corr : ℝ) (hn : 0 < N ∧ N < 12)
    (count : N = 16*(n:ℝ) - 48 + corr)
    (lo : -4 ≤ corr) (hi : n ≤ 2 → corr ≤ 16) : n = 3 := by
  by_cases h : n ≤ 2
  · have h' : (n:ℝ) ≤ 2 := by exact_mod_cast h
    linarith [hi h,hn.1]
  · by_contra ne
    have h4 : 4 ≤ n := by omega
    have h4' : 4 ≤ (n:ℝ) := by exact_mod_cast h4
    linarith [hn.2]

theorem survives_count (N corr : ℝ) (h : N = 16*(3:ℝ)-48+corr)
    (hc : 0 < corr ∧ corr < 12) : 0 < N ∧ N < 12 := by
  constructor <;> linarith [hc.1,hc.2]
end GravityTwo.Families
#print axioms GravityTwo.Families.compactness
#print axioms GravityTwo.Families.trace_lower
#print axioms GravityTwo.Families.count_ceiling
#print axioms GravityTwo.Families.only_three
#print axioms GravityTwo.Families.survives_count
