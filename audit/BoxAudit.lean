import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A check on the number 0.01468 in M235. For the positive transfer traces at
one fixed coupling, improve the spectral cost of doubling and apply it four
times using the side-exchange inequalities of YM206. The input integral and
the existence of such a transfer representation are separate hypotheses.
-/

noncomputable section
namespace Gravity2Audit.Box
open Filter Real Topology

variable {ι : Type*}

private theorem add_weight {u v w c : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h : v ≤ u^2) (h' : 2*(v^2-w) ≤ (u^2-v)^2) :
    v + c^2 ≤ (u+c)^2 ∧
    2*((v+c^2)^2-(w+c^4)) ≤ ((u+c)^2-(v+c^2))^2 := by
  constructor
  · nlinarith
  · linarith only [h', mul_nonneg (mul_nonneg hc (add_nonneg hu hc)) (sub_nonneg.mpr h)]

private theorem finite_square {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset ι) :
    (∑ i ∈ s, (p i)^2) ≤ (∑ i ∈ s, p i)^2 ∧
    2*((∑ i ∈ s, (p i)^2)^2 - ∑ i ∈ s, (p i)^4) ≤
      ((∑ i ∈ s, p i)^2 - ∑ i ∈ s, (p i)^2)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_comm (p i), add_comm (p i ^ 2), add_comm (p i ^ 4)]
    exact add_weight (hp i) (Finset.sum_nonneg fun i _ => hp i) ih.1 ih.2

/-- The trace bound also holds for infinitely many modes with finite sums. -/
theorem trace_square {p : ι → ℝ} {u v w : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hu : HasSum p u) (hv : HasSum (fun i => (p i)^2) v)
    (hw : HasSum (fun i => (p i)^4) w) :
    v ≤ u^2 ∧ 2*(v^2-w) ≤ (u^2-v)^2 := by
  have hu' : Tendsto (fun s : Finset ι => ∑ i ∈ s, p i) atTop (𝓝 u) := hu
  have hv' : Tendsto (fun s : Finset ι => ∑ i ∈ s, (p i)^2) atTop (𝓝 v) := hv
  have hw' : Tendsto (fun s : Finset ι => ∑ i ∈ s, (p i)^4) atTop (𝓝 w) := hw
  constructor
  · exact le_of_tendsto_of_tendsto' hv' (hu'.pow 2) fun s => (finite_square hp s).1
  · exact le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul ((hv'.pow 2).sub hw')) (((hu'.pow 2).sub hv').pow 2)
      fun s => (finite_square hp s).2

/-- p lists the transfer eigenvalues raised to the starting side length.
The two log-costs are computed from the same trace. -/
def Pair (a b : ℝ) : Prop :=
  ∃ (p : ℕ → ℝ) (u v w : ℝ), (∀ i, 0 ≤ p i) ∧
    HasSum p u ∧ HasSum (fun i => (p i)^2) v ∧ HasSum (fun i => (p i)^4) w ∧
    0 < v ∧ 0 < w ∧ exp a * v = u^2 ∧ exp b * w = v^2

/-- Equivalent to exp(-b) ≥ 1 - (exp(a)-1)²/2. -/
theorem trace_step {a b : ℝ} (h : Pair a b) :
    0 ≤ exp a - 1 ∧ exp b * (2 - (exp a - 1)^2) ≤ 2 := by
  obtain ⟨p,u,v,w,hp,hu,hv,hw,pv,pw,ha,hb⟩ := h
  obtain ⟨hv',hw'⟩ := trace_square hp hu hv hw
  constructor
  · apply nonneg_of_mul_nonneg_left _ pv
    linarith
  · apply le_of_mul_le_mul_right _ pw
    calc
      exp b * (2 - (exp a - 1)^2) * w =
          2 * (exp b * w) - (exp b * w) * (exp a - 1)^2 := by ring
      _ = 2*v^2 - (exp a * v - v)^2 := by rw [hb]; ring
      _ ≤ 2*w := by rw [ha]; linarith only [hw']

/-- Bound the exponential once, before performing rational interval operations. -/
theorem initial_bound {x : ℝ} (h : x ≤ 0.01468) :
    exp x - 1 ≤ 0.014796 := by
  have h₁ := Real.exp_bound_div_one_sub_of_interval
    (x := 0.01468/16) (by norm_num) (by norm_num)
  have h₂ := pow_le_pow_left₀ (exp_pos _).le h₁ 16
  have h₃ : exp (0.01468:ℝ) ≤ (1 / (1 - 0.01468 / 16)) ^ 16 := by
    convert h₂ using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have h₄ : (1 / (1 - 0.01468 / 16) : ℝ) ^ 16 ≤ 1.014796 := by norm_num
  linarith only [exp_le_exp.mpr h, h₃, h₄]


private theorem spectral {a b t A B : ℝ} (p : Pair a b)
    (ht' : t ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : exp a - 1 ≤ t * A) (small : A^2 < 2) (num : A^2 ≤ B * (2-A^2)) :
    exp b - 1 ≤ t^2 * B := by
  obtain ⟨l,h⟩ := trace_step p
  have u := pow_le_pow_left₀ l ha 2
  rw [mul_pow] at u
  have v := pow_le_pow_left₀ l (ha.trans (mul_le_of_le_one_left hA ht')) 2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (v.trans_lt small))
  calc
    (exp b - 1) * (2-(exp a - 1)^2) ≤ (exp a - 1)^2 := by linarith only [h]
    _ ≤ t^2 * A^2 := u
    _ ≤ t^2 * (B*(2-A^2)) := mul_le_mul_of_nonneg_left num (sq_nonneg t)
    _ = t^2 * B * (2-A^2) := by ring
    _ ≤ t^2 * B * (2-(exp a - 1)^2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left v 2) (by positivity)

private theorem combine {a b t A B C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : exp a - 1 ≤ t * A)
    (hb : exp b - 1 ≤ t * B) (num : (1+A)^2*(1+B) - 1 ≤ C) :
    exp (2*a+b) - 1 ≤ t*C := by
  rw [Real.exp_add, two_mul, Real.exp_add, ← sq]
  calc
    exp a ^ 2 * exp b - 1 ≤ (1+t*A)^2*(1+t*B) - 1 :=
      sub_le_sub_right (mul_le_mul
        (pow_le_pow_left₀ (exp_pos _).le (by linarith only [ha]) 2)
        (by linarith only [hb]) (exp_pos _).le (sq_nonneg _)) _
    _ ≤ t*((1+A)^2*(1+B) - 1) := by
      have h : 0 ≤ t*(1-t)*(A^2 + 2*A*B + (1+t)*A^2*B) :=
        mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (by positivity)
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left num ht

private theorem exchange {a b c t A B C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : exp a - 1 ≤ t * A)
    (hb : exp b - 1 ≤ t^2 * B) (hc : c ≤ 2*a+b) (num : (1+A)^2*(1+B) - 1 ≤ C) :
    exp c - 1 ≤ t*C :=
  (sub_le_sub_right (exp_le_exp.mpr hc) _).trans <|
    combine ht ht' hA hB ha
      (hb.trans (mul_le_mul_of_nonneg_right (by nlinarith only [ht, ht']) hB)) num

/-- At the four stages, a is the cost for doubling the shorter side, b the
cost for doubling the same side again. x and y are the old and new box costs.
The two inequalities are the nonnegative-cost consequences of the partition
function identities, with the same coupling and the same set of axes. -/
def Step (x y : ℝ) : Prop :=
  ∃ (a b : ℕ → ℝ), (∀ j < 4, Pair (a j) (b j)) ∧ a 0 ≤ x ∧
    (∀ j < 3, a (j+1) ≤ 2*a j + b j) ∧
    y = 8*b 0 + 4*b 1 + 2*b 2 + b 3

/-- An exact rational certificate for the printed value 0.01468. -/
theorem box_step {x y : ℝ} (h : Step x y) (hx : 0 ≤ x) (cap : x ≤ 0.01468) :
    exp y - 1 ≤ ((exp x - 1) / 0.014796)^2 * 0.014790644 := by
  obtain ⟨a,b,p,h₀,ex,rfl⟩ := h
  let t := (exp x - 1) / 0.014796
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)) (by norm_num)
  have ht' : t ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 0.014796)).mpr (initial_bound cap)
  have ht₂ : 0 ≤ t^2 := sq_nonneg _
  have ht₂' : t^2 ≤ 1 := by nlinarith only [ht, ht']
  have a₀ : exp (a 0) - 1 ≤ t * 0.014796 := by
    unfold t
    rw [div_mul_cancel₀ _ (by norm_num : (0.014796:ℝ) ≠ 0)]
    exact sub_le_sub_right (exp_le_exp.mpr h₀) _
  have b₀ : exp (b 0) - 1 ≤ t^2 * 0.000109473 :=
    spectral (p 0 (by decide)) ht' (by norm_num) (by norm_num) a₀ (by norm_num) (by norm_num)
  have a₁ : exp (a 1) - 1 ≤ t * 0.029923659 :=
    exchange ht ht' (by norm_num) (by norm_num) a₀ b₀ (ex 0 (by decide)) (by norm_num)
  have b₁ : exp (b 1) - 1 ≤ t^2 * 0.000447914 :=
    spectral (p 1 (by decide)) ht' (by norm_num) (by norm_num) a₁ (by norm_num) (by norm_num)
  have a₂ : exp (a 2) - 1 ≤ t * 0.061217865 :=
    exchange ht ht' (by norm_num) (by norm_num) a₁ b₁ (ex 1 (by decide)) (by norm_num)
  have b₂ : exp (b 2) - 1 ≤ t^2 * 0.001877332 :=
    spectral (p 2 (by decide)) ht' (by norm_num) (by norm_num) a₂ (by norm_num) (by norm_num)
  have a₃ : exp (a 3) - 1 ≤ t * 0.128297578 :=
    exchange ht ht' (by norm_num) (by norm_num) a₂ b₂ (ex 2 (by decide)) (by norm_num)
  have b₃ : exp (b 3) - 1 ≤ t^2 * 0.008298432 :=
    spectral (p 3 (by decide)) ht' (by norm_num) (by norm_num) a₃ (by norm_num) (by norm_num)
  have d₁ : exp (2*b 0+b 1) - 1 ≤ t^2 * 0.000666971 :=
    combine ht₂ ht₂' (by norm_num) (by norm_num) b₀ b₁ (by norm_num)
  have d₂ : exp (2*(2*b 0+b 1)+b 2) - 1 ≤ t^2 * 0.003214224 :=
    combine ht₂ ht₂' (by norm_num) (by norm_num) d₁ b₂ (by norm_num)
  rw [show 8*b 0 + 4*b 1 + 2*b 2 + b 3 = 2*(2*(2*b 0+b 1)+b 2)+b 3 by ring]
  exact combine ht₂ ht₂' (by norm_num) (by norm_num) d₂ b₃ (by norm_num)

/-- Strict improvement, including the rounded upper endpoint. -/
theorem contraction {x y : ℝ} (h : Step x y) (hx : 0 < x) (cap : x ≤ 0.01468) :
    y < x := by
  have e : 0 < exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hp : (0:ℝ) < 0.014796 := by norm_num
  let t := (exp x - 1) / 0.014796
  have h₀ : 0 < t := div_pos e hp
  have h₁ : t ≤ 1 := (div_le_one hp).mpr (initial_bound cap)
  have h₂ : t^2 ≤ t := by nlinarith only [h₀,h₁]
  apply Real.exp_lt_exp.mp
  apply (sub_lt_sub_iff_right (1:ℝ)).mp
  calc
    exp y - 1 ≤ t^2 * 0.014790644 := box_step h hx.le cap
    _ ≤ t * 0.014790644 := mul_le_mul_of_nonneg_right h₂ (by norm_num)
    _ < t * 0.014796 := mul_lt_mul_of_pos_left (by norm_num) h₀
    _ = exp x - 1 := div_mul_cancel₀ _ hp.ne'

#print axioms trace_square
#print axioms trace_step
#print axioms initial_bound
#print axioms box_step
#print axioms contraction

end Gravity2Audit.Box
