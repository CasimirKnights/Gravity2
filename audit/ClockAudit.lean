import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Independent check of the **constant-input** scalar recurrence of YM209.
Use x = N², a = λ/2 and s = exp(2r). The spectral reduction and the comparison
with the full projected operator are in THRESHOLD.md and clock.py respectively.
This file starts from the reduced recurrence. Its proof uses finite differences
and compactness, without differentiating the fixed point equation.
-/

noncomputable section
namespace Gravity2Audit.Clock
open Filter Function Set Topology

def d (s a x : ℝ) : ℝ := a*x + s*Real.sqrt (a*x*(a*x + 2))

/-- Electric moment multiplied by 6/N. Includes the difference of the two
spatially uniform modes, even after removing the common zero mode. -/
def e (s x : ℝ) : ℝ :=
  1 + 6*(1/(d s 2 x + 2)) + 4*(1/(d s 3 x + 2))

/-- Magnetic moment multiplied by 6/N. The two multiplicity factors are
3·4/4 = 2·6/4 = 3. -/
def b (s x : ℝ) : ℝ :=
  3*(1/d s 2 x + 1/(d s 2 x + 2) + 1/d s 3 x + 1/(d s 3 x + 2))

def step (s x : ℝ) := e s x / b s x

variable {s a x y : ℝ}

private theorem d_pos (hs : 0 < s) (ha : 0 < a) (hx : 0 < x) :
    0 < d s a x := by
  unfold d
  positivity

private theorem moments (hs : 0 < s) (hx : 0 < x) :
    1 < e s x ∧ 0 < b s x := by
  have h2 := d_pos hs (by norm_num : (0:ℝ) < 2) hx
  have h3 := d_pos hs (by norm_num : (0:ℝ) < 3) hx
  unfold e b
  constructor
  · have h := add_pos (by positivity : 0 < 6*(1/(d s 2 x + 2)))
                      (by positivity : 0 < 4*(1/(d s 3 x + 2)))
    linarith
  · positivity

theorem step_pos (hs : 0 < s) (hx : 0 < x) : 0 < step s x :=
  div_pos (lt_trans zero_lt_one (moments hs hx).1) (moments hs hx).2

theorem step_continuous (hs : 0 < s) (hx : 0 < x) : ContinuousAt (step s) x := by
  have h2 := d_pos hs (by norm_num : (0:ℝ) < 2) hx
  have h3 := d_pos hs (by norm_num : (0:ℝ) < 3) hx
  have hd (r : ℝ) : Continuous (d s r) := by unfold d; fun_prop
  apply ContinuousAt.div _ _ (moments hs hx).2.ne'
  · unfold e
    fun_prop (disch := positivity)
  · unfold b
    fun_prop (disch := positivity)

private theorem strict_mul {u v z w : ℝ} (h : u < v) (k : z < w)
    (hu : 0 < u) (hz : 0 < z) : u*z < v*w :=
  (mul_lt_mul_of_pos_right h hz).trans (mul_lt_mul_of_pos_left k (hu.trans h))

/-- d increases, but d/x decreases. -/
private theorem d_comparison (hs : 0 < s) (ha : 0 < a) (hx : 0 < x) (h : x < y) :
    d s a x < d s a y ∧ x*d s a y < y*d s a x := by
  have hy : 0 < y := hx.trans h
  let p (r : ℝ) := a*r*(a*r + 2)
  have hp : p x < p y :=
    strict_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
  have hpx : 0 < p x := by unfold p; positivity
  have hpy := hpx.trans hp
  have hm := Real.sqrt_lt_sqrt hpx.le hp
  have hm' : x * Real.sqrt (p y) < y * Real.sqrt (p x) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hpy.le, Real.sq_sqrt hpx.le]
    unfold p
    linarith only [show 0 < a*x*y*(y-x) by have := sub_pos.mpr h; positivity]
  change a*x + s*Real.sqrt (p x) < a*y + s*Real.sqrt (p y) ∧
         x*(a*y + s*Real.sqrt (p y)) < y*(a*x + s*Real.sqrt (p x))
  constructor
  · exact add_lt_add (mul_lt_mul_of_pos_left h ha) (mul_lt_mul_of_pos_left hm hs)
  · linarith only [mul_lt_mul_of_pos_left hm' hs]

private theorem reciprocals (hs : 0 < s) (ha : 0 < a) (hx : 0 < x) (h : x < y)
    {c : ℝ} (hc : 0 ≤ c) :
    1/(d s a y + c) < 1/(d s a x + c) ∧ x*(1/(d s a x + c)) < y*(1/(d s a y + c)) := by
  obtain ⟨hu,hv⟩ := d_comparison hs ha hx h
  have h1 := add_pos_of_pos_of_nonneg (d_pos hs ha hx) hc
  have h2 := add_pos_of_pos_of_nonneg (d_pos hs ha (hx.trans h)) hc
  refine ⟨one_div_lt_one_div_of_lt h1 (by linarith), ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ h1 h2]
  linarith only [hv, mul_le_mul_of_nonneg_right h.le hc]

/-- The update strictly reduces multiplicative distance. -/
theorem comparison (hs : 0 < s) (hx : 0 < x) (h : x < y) :
    x*step s x < y*step s y ∧ x*step s y < y*step s x := by
  have h2 {c : ℝ} (hc : 0 ≤ c) := reciprocals hs (by norm_num : (0:ℝ) < 2) hx h hc
  have h3 {c : ℝ} (hc : 0 ≤ c) := reciprocals hs (by norm_num : (0:ℝ) < 3) hx h hc
  have k2 := h2 (by norm_num : (0:ℝ) ≤ 0)
  have k3 := h3 (by norm_num : (0:ℝ) ≤ 0)
  simp only [add_zero] at k2 k3
  obtain ⟨a2,b2⟩ := h2 (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨a3,b3⟩ := h3 (by norm_num : (0:ℝ) ≤ 2)
  have he : e s y < e s x := by unfold e; linarith only [a2,a3]
  have hb : b s y < b s x := by unfold b; linarith only [a2,a3,k2.1,k3.1]
  have he' : x*e s x < y*e s y := by unfold e; linarith only [h,b2,b3]
  have hb' : x*b s x < y*b s y := by unfold b; linarith only [b2,b3,k2.2,k3.2]
  obtain ⟨hex,hbx⟩ := moments hs hx
  obtain ⟨hey,hby⟩ := moments hs (hx.trans h)
  have hy := hx.trans h
  have heyp : 0 < e s y := by linarith
  have hexp : 0 < e s x := by linarith
  unfold step
  simp only [← mul_div_assoc, div_lt_div_iff₀ hbx hby, div_lt_div_iff₀ hby hbx]
  constructor
  · exact strict_mul he' hb (by positivity) (by positivity)
  · linarith only [strict_mul he hb' heyp (by positivity)]

/-- Strict increase at or above 4, with a second application giving a
lower bracket for a positive root when s is small. -/
private theorem grows (hs : 0 < s) (hx : 0 < x)
    (h2 : 10*x < d s 2 x) (h3 : 15*x < d s 3 x) : x < step s x := by
  have hu (r k : ℝ) (hk : 0 < k) (hr : k*x < r) :
      x*(1/r) < 1/k ∧ x*(1/(r+2)) < 1/k := by
    have hp : 0 < r := (mul_pos hk hx).trans hr
    constructor <;> rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hk] <;> linarith
  obtain ⟨u,v⟩ := hu _ _ (by norm_num) h2
  obtain ⟨w,z⟩ := hu _ _ (by norm_num) h3
  obtain ⟨he,hb⟩ := moments hs hx
  apply (lt_div_iff₀ hb).mpr
  apply lt_trans _ he
  unfold b
  linarith only [u,v,w,z]

theorem supercritical (hs : 4 ≤ s) (hx : 0 < x) : x < step s x := by
  have h (r : ℝ) (hr : 0 < r) : 5*(r*x) < d s r x := by
    have hq := mul_pos hr hx
    have hg : r*x < Real.sqrt (r*x*(r*x+2)) := by
      apply Real.lt_sqrt_of_sq_lt
      linarith only [hq]
    have ha := mul_le_mul_of_nonneg_right hs (hq.trans hg).le
    unfold d
    linarith
  apply grows (by linarith) hx
  · linarith only [h 2 (by norm_num)]
  · linarith only [h 3 (by norm_num)]

private theorem lower_bracket (hs : 0 < s) : s^2/64 < step s (s^2/64) := by
  let u := s^2/64
  have hu : 0 < u := by unfold u; positivity
  have h (r : ℝ) (hr : 2 ≤ r) : 16*u < d s r u := by
    have hr' : 0 < r := by linarith
    have hl : 2*u ≤ r*u := mul_le_mul_of_nonneg_right hr hu.le
    have hg : s/4 < Real.sqrt (r*u*(r*u+2)) := by
      apply Real.lt_sqrt_of_sq_lt
      have hi : (s/4)^2 = 4*u := by unfold u; ring
      linarith only [hi, hl, sq_pos_of_pos (mul_pos hr' hu)]
    have hi : s*(s/4) = 16*u := by unfold u; ring
    unfold d
    linarith only [hi, mul_lt_mul_of_pos_left hg hs, mul_pos hr' hu]
  apply grows hs hu
  · linarith only [hu,h 2 le_rfl]
  · linarith only [hu,h 3 (by norm_num)]

private theorem upper_bracket (hs : 0 < s) (hs' : s < 4) :
    step s ((s+7)/(4-s)) < (s+7)/(4-s) := by
  let u := (s+7)/(4-s)
  have hpos := sub_pos.mpr hs'
  have hu : 0 < u := by unfold u; positivity
  let R := (1+s)*u + (s+2)
  have hR : R = 5*(u-1) := by
    have he : u*(4-s) = s+7 := div_mul_cancel₀ _ hpos.ne'
    unfold R
    linarith
  have h (r : ℝ) (hr : 1 ≤ r) :
      1/r < R*(1/(d s r u+2)) ∧ 1/(d s r u+2) < 1/d s r u := by
    have hr' : 0 < r := by linarith
    have hp := d_pos hs hr' hu
    have hg : Real.sqrt (r*u*(r*u+2)) < r*u+1 := by
      apply Real.sqrt_lt' (by positivity) |>.mpr
      linarith
    refine ⟨?_,one_div_lt_one_div_of_lt hp (by linarith)⟩
    rw [← mul_div_assoc, div_lt_div_iff₀ hr' (by positivity)]
    unfold R d
    linarith only [mul_lt_mul_of_pos_left hg hs, mul_le_mul_of_nonneg_right hr
       (show 0 ≤ s+2 by positivity)]
  obtain ⟨a2,z2⟩ := h 2 (by norm_num)
  obtain ⟨a3,z3⟩ := h 3 (by norm_num)
  have hRpos : 0 < R := by unfold R; positivity
  have hl : 5 < R*b s u := by
    unfold b
    linarith only [a2,a3,mul_lt_mul_of_pos_left z2 hRpos,mul_lt_mul_of_pos_left z3 hRpos]
  have hfree : e s u < 1 + b s u := by
    unfold e b
    have hp := d_pos hs (by norm_num : (0:ℝ) < 3) hu
    linarith only [z2,z3,show 0 < 1/(d s 3 u + 2) by positivity]
  rw [hR] at hl
  apply (div_lt_iff₀ (moments hs hu).2).mpr
  linarith only [hl,hfree]

theorem fixed_point (hs : 0 < s) (hs' : s < 4) :
    ∃ p : ℝ, 0 < p ∧ step s p = p := by
  have h1 : 0 < s^2/64 := by positivity
  have h2 : s^2/64 ≤ (s+7)/(4-s) := by
    apply le_trans (b := 1)
    · nlinarith [mul_pos (sub_pos.mpr hs') (show 0 < 4+s by positivity)]
    · rw [le_div_iff₀ (sub_pos.mpr hs')]
      linarith
  have hc : ContinuousOn (step s) (Icc (s^2/64) ((s+7)/(4-s))) :=
    fun _ ht => (step_continuous hs (h1.trans_le ht.1)).continuousWithinAt
  obtain ⟨p,hp,hf⟩ := exists_mem_Icc_isFixedPt hc h2 (lower_bracket hs).le
    (upper_bracket hs hs').le
  exact ⟨p,h1.trans_le hp.1,hf⟩

private theorem pos_iterates (hs : 0 < s) (hx : 0 < x) (n : ℕ) : 0 < (step s)^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact step_pos hs ih

theorem diverges (hs : 4 ≤ s) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (step s)^[n] x) atTop atTop := by
  have hs0 : 0 < s := by linarith
  have hm : Monotone (fun n : ℕ => (step s)^[n] x) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [iterate_succ_apply']
    exact (supercritical hs (pos_iterates hs0 hx n)).le
  apply tendsto_atTop_atTop_of_monotone' hm
  intro hb
  have ht := tendsto_atTop_ciSup hm hb
  have hp : 0 < ⨆ n : ℕ, (step s)^[n] x :=
    (pos_iterates hs0 hx 0).trans_le (le_ciSup hb 0)
  have hg := isFixedPt_of_tendsto_iterate ht (step_continuous hs0 hp)
  exact (supercritical hs hp).ne hg.symm

def logStep (s t : ℝ) : ℝ := Real.log (step s (Real.exp t))

private theorem log_continuous (hs : 0 < s) : Continuous (logStep s) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have h := Real.exp_pos u
  exact ((step_continuous hs h).comp (x := u) Real.continuous_exp.continuousAt).log
    (step_pos hs h).ne'

private theorem shrinks_lt (hs : 0 < s) (h : x < y) :
    dist (logStep s x) (logStep s y) < dist x y := by
  obtain ⟨hu,hv⟩ := comparison hs (Real.exp_pos x) (Real.exp_lt_exp.mpr h)
  have px := Real.exp_pos x
  have py := Real.exp_pos y
  have kx := step_pos hs px
  have ky := step_pos hs py
  have hu' := Real.log_lt_log (mul_pos px kx) hu
  have hv' := Real.log_lt_log (mul_pos px ky) hv
  rw [Real.log_mul px.ne' kx.ne', Real.log_mul py.ne' ky.ne',
    Real.log_exp, Real.log_exp] at hu'
  rw [Real.log_mul px.ne' ky.ne', Real.log_mul py.ne' kx.ne',
    Real.log_exp, Real.log_exp] at hv'
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr h)]
  unfold logStep
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem shrinks (hs : 0 < s) (h : x ≠ y) :
    dist (logStep s x) (logStep s y) < dist x y := by
  rcases lt_or_gt_of_ne h with k|k
  · exact shrinks_lt hs k
  · rw [dist_comm x y,dist_comm (logStep s x)]
    exact shrinks_lt hs k

/-- On the line, strict decrease of all nonzero distances to the fixed point
forces convergence. No uniform contraction on the whole line is assumed. -/
private theorem toward {G : ℝ → ℝ} {p : ℝ} (hg : Continuous G)
    (hp : G p = p) (hl : ∀ z, z ≠ p → dist (G z) p < dist z p) (t : ℝ) :
    Tendsto (fun n : ℕ => G^[n] t) atTop (𝓝 p) := by
  let u (n : ℕ) := G^[n] t
  let w (n : ℕ) := dist (u n) p
  have su (n : ℕ) : u (n+1) = G (u n) := iterate_succ_apply' G n t
  have hm : Antitone w := by
    apply antitone_nat_of_succ_le
    intro n
    unfold w
    rw [su]
    by_cases h : u n = p
    · rw [h,hp]
    · exact (hl (u n) h).le
  have hb : BddBelow (range w) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact dist_nonneg
  have hw := tendsto_atTop_ciInf hm hb
  have ball : ∀ n, u n ∈ Metric.closedBall p (w 0) :=
    fun n => Metric.mem_closedBall.mpr (hm (Nat.zero_le n))
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall p (w 0)).tendsto_subseq ball
  have h1 : dist v p = ⨅ n, w n :=
    tendsto_nhds_unique (hv.dist (tendsto_const_nhds (x := p))) (hw.comp hφ.tendsto_atTop)
  have h2 : dist (G v) p = ⨅ n, w n := by
    have hh := ((hg.tendsto v).comp hv).dist (tendsto_const_nhds (x := p))
    have hh' : Tendsto (fun n => w (φ n + 1)) atTop (𝓝 (⨅ n, w n)) :=
      (hw.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop
    simp only [w,su] at hh'
    exact tendsto_nhds_unique hh hh'
  have he : v = p := by
    by_contra h
    exact (hl v h).ne (h2.trans h1.symm)
  rw [he,dist_self] at h1
  rw [← h1] at hw
  exact tendsto_iff_dist_tendsto_zero.mpr hw

theorem converges {p : ℝ} (hs : 0 < s) (hp : 0 < p) (hf : step s p = p) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (step s)^[n] x) atTop (𝓝 p) := by
  have hq : logStep s (Real.log p) = Real.log p := by
    rw [logStep, Real.exp_log hp, hf]
  have hl : ∀ z, z ≠ Real.log p →
      dist (logStep s z) (Real.log p) < dist z (Real.log p) := by
    intro z hz
    have h := shrinks hs hz
    rwa [hq] at h
  have hv := toward (log_continuous hs) hq hl (Real.log x)
  have he (n : ℕ) : Real.exp ((logStep s)^[n] (Real.log x)) = (step s)^[n] x := by
    induction n with
    | zero => exact Real.exp_log hx
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', logStep, ih,
        Real.exp_log (step_pos hs (pos_iterates hs hx n))]
  simpa only [he, Real.exp_log hp] using hv.rexp

theorem subcritical (hs : 0 < s) (hs' : s < 4) :
    ∃! p : ℝ, 0 < p ∧ step s p = p ∧
      ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => (step s)^[n] x) atTop (𝓝 p) := by
  obtain ⟨p,hp,hf⟩ := fixed_point hs hs'
  refine ⟨p,⟨hp,hf,fun _ hx => converges hs hp hf hx⟩,?_⟩
  intro z hz
  exact tendsto_nhds_unique (hz.2.2 p hp) (converges hs hp hf hp)

theorem finite_iff (hs : 0 < s) :
    (∃ p : ℝ, 0 < p ∧ step s p = p) ↔ s < 4 := by
  constructor
  · rintro ⟨p,hp,hf⟩
    by_contra! h
    exact (supercritical h hp).ne hf.symm
  · exact fixed_point hs

/-- The clock N. The squared coordinate used above is x = N². -/
def clock (s N : ℝ) : ℝ := Real.sqrt (step s (N^2))

private theorem clock_iterates {N : ℝ} (hs : 0 < s) (hn : 0 < N) (n : ℕ) :
    (clock s)^[n] N = Real.sqrt ((step s)^[n] (N^2)) := by
  induction n with
  | zero => exact (Real.sqrt_sq hn.le).symm
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, clock,
          Real.sq_sqrt (pos_iterates hs (sq_pos_of_pos hn) n).le]

theorem clock_below (hs : 0 < s) (hs' : s < 4) :
    ∃! p : ℝ, 0 < p ∧ clock s p = p ∧
      ∀ N : ℝ, 0 < N → Tendsto (fun n : ℕ => (clock s)^[n] N) atTop (𝓝 p) := by
  obtain ⟨x,hx,hf⟩ := fixed_point hs hs'
  have hp := Real.sqrt_pos.mpr hx
  have he : clock s (Real.sqrt x) = Real.sqrt x := by
    rw [clock,Real.sq_sqrt hx.le,hf]
  have ht (N : ℝ) (hn : 0 < N) :
      Tendsto (fun n : ℕ => (clock s)^[n] N) atTop (𝓝 (Real.sqrt x)) := by
    simp only [clock_iterates hs hn]
    exact (converges hs hx hf (sq_pos_of_pos hn)).sqrt
  refine ⟨Real.sqrt x,⟨hp,he,ht⟩,?_⟩
  intro p h
  exact tendsto_nhds_unique (h.2.2 p h.1) (ht p h.1)

theorem clock_above (hs : 4 ≤ s) {N : ℝ} (hn : 0 < N) :
    Tendsto (fun n : ℕ => (clock s)^[n] N) atTop atTop := by
  have hs0 : 0 < s := by linarith
  simp only [clock_iterates hs0 hn]
  exact Real.tendsto_sqrt_atTop.comp (diverges hs (sq_pos_of_pos hn))

/-- The determinant under the diagonal interpretation of the reduced moments. -/
def diagonalDet (s x : ℝ) := (e s x * (x*b s x) / 36)^3

theorem det_pos (hs : 0 < s) (hx : 0 < x) : 0 < diagonalDet s x := by
  obtain ⟨he,hb⟩ := moments hs hx
  have he0 : 0 < e s x := by linarith
  unfold diagonalDet
  positivity

private theorem term_limit (hs : 0 < s) (ha : 0 < a) (c : ℝ) :
    Tendsto (fun x : ℝ => x*(1/(d s a x + c))) atTop (𝓝 (1/(a*(1+s)))) := by
  let f (u : ℝ) := 1/(a + s * Real.sqrt (a*(a+2*u)) + c*u)
  have h0 : a + s * Real.sqrt (a*(a+2*0)) + c*0 = a*(1+s) := by
    rw [mul_zero,add_zero,← sq, Real.sqrt_sq ha.le]
    ring
  have hc : ContinuousAt f 0 := by
    have hn := h0.symm ▸ (show a*(1+s) ≠ 0 by positivity)
    unfold f
    fun_prop (disch := exact hn)
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hf : f 0 = 1/(a*(1+s)) := by unfold f; rw [h0]
  rw [hf] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hroot : x * Real.sqrt (a*(a+2*x⁻¹)) = Real.sqrt (a*x*(a*x+2)) := by
    rw [← Real.sqrt_sq hx.le, ← Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    congr 1
    field_simp
  have hd : d s a x + c = x*(a + s*Real.sqrt (a*(a+2*x⁻¹)) + c*x⁻¹) := by
    unfold d
    rw [← hroot]
    field_simp
  change f x⁻¹ = _
  unfold f
  rw [hd,one_div,one_div,mul_inv_rev]
  calc
    _ = _ := by rw [mul_comm x, mul_assoc, inv_mul_cancel₀ hx.ne',mul_one]

private theorem small_term (hs : 0 < s) (ha : 0 < a) :
    Tendsto (fun x : ℝ => 1/(d s a x + 2)) atTop (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (term_limit hs ha 2)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [hx.ne']

theorem det_limit (hs : 0 < s) :
    Tendsto (diagonalDet s) atTop (𝓝 ((5/(36*(1+s)))^3)) := by
  have k2 := (show (0:ℝ) < 2 by norm_num)
  have k3 := (show (0:ℝ) < 3 by norm_num)
  have he : Tendsto (e s) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((small_term hs k2).const_mul 6)).add ((small_term hs k3).const_mul 4)
    simpa only [mul_zero,add_zero] using ht
  have hb : Tendsto (fun x : ℝ => x*b s x) atTop (𝓝 (5/(1+s))) := by
    have ht := ((((term_limit hs k2 0).add (term_limit hs k2 2)).add
      (term_limit hs k3 0)).add (term_limit hs k3 2)).const_mul 3
    simp only [add_zero] at ht
    have hl : 3 * (1/(2*(1+s)) + 1/(2*(1+s)) + 1/(3*(1+s)) + 1/(3*(1+s))) =
        5/(1+s) := by field_simp; norm_num
    rw [hl] at ht
    apply ht.congr
    intro x
    unfold b
    ring
  have hv := ((he.mul hb).div_const 36).pow 3
  rw [one_mul, div_div, mul_comm (1+s) 36] at hv
  exact hv

theorem along_orbit (hs : 4 ≤ s) (hx : 0 < x) :
    Tendsto (fun n : ℕ => diagonalDet s ((step s)^[n] x)) atTop
      (𝓝 ((5/(36*(1+s)))^3)) :=
  (det_limit (by linarith)).comp (diverges hs hx)

/-- Any two positive fixed points agree, without a stability premise. -/
theorem fixed_unique (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hf : step s x = x) (hg : step s y = y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have hi := (comparison hs hx h).2
    rw [hf,hg,mul_comm] at hi
    exact (lt_irrefl _ hi).elim
  · exact h
  · have hi := (comparison hs hy h).2
    rw [hf,hg,mul_comm] at hi
    exact (lt_irrefl _ hi).elim

/-- A uniform lower bound showing that a positive fixed point escapes to
infinity as s increases to four. The appendix gives the sharper asymptotic. -/
theorem escape_bound (hs : 0 < s) (hx : 0 < x) (hf : step s x = x) :
    3 < (4-s)*(x+1) := by
  have low (r : ℝ) (hr : 0 < r) :
      ((1+s)*x)*(1/d s r x) < 1/r ∧ ((1+s)*x)*(1/(d s r x + 2)) < 1/r := by
    have hq := mul_pos hr hx
    have hg : r*x < Real.sqrt (r*x*(r*x+2)) := by
      apply Real.lt_sqrt_of_sq_lt
      linarith only [hq]
    have hl : ((1+s)*x)*r < d s r x := by
      unfold d
      linarith only [mul_lt_mul_of_pos_left hg hs]
    have hu := d_pos hs hr hx
    constructor <;> rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hr] <;> linarith only [hl]
  obtain ⟨a2,m2⟩ := low 2 (by norm_num)
  obtain ⟨a3,m3⟩ := low 3 (by norm_num)
  have hb : (1+s)*x*b s x < 5 := by
    unfold b
    linarith only [a2,m2,a3,m3]
  have he := (div_eq_iff (moments hs hx).2.ne').mp hf
  have ht : (1+s)*e s x < 5 := by rw [he,← mul_assoc]; exact hb
  have hp := d_pos hs (by norm_num : (0:ℝ) < 2) hx
  have hq := d_pos hs (by norm_num : (0:ℝ) < 3) hx
  have hu : d s 2 x + 2 < 2*(1+s)*(x+1) := by
    have h : Real.sqrt (2*x*(2*x+2)) < 2*x+1 := by
      apply (Real.sqrt_lt' (by positivity)).mpr
      linarith
    unfold d
    linarith only [hs,mul_lt_mul_of_pos_left h hs]
  have hi : 3 < ((1+s)*(x+1)) * (e s x - 1) := by
    have h0 : 3 < ((1+s)*(x+1)) * (6*(1/(d s 2 x + 2))) := by
      rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ (by positivity)]
      linarith only [hu]
    unfold e
    linarith only [h0,show 0 < ((1+s)*(x+1)) * (4*(1/(d s 3 x + 2))) by positivity]
  linarith only [hi,mul_lt_mul_of_pos_right ht (show 0 < x+1 by positivity)]

#print axioms along_orbit
#print axioms fixed_unique
#print axioms escape_bound

#print axioms clock_below
#print axioms clock_above
#print axioms det_pos
#print axioms det_limit

#print axioms step_pos
#print axioms step_continuous
#print axioms comparison
#print axioms supercritical
#print axioms fixed_point
#print axioms diverges
#print axioms shrinks
#print axioms converges
#print axioms subcritical
#print axioms finite_iff

end Gravity2Audit.Clock
