import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Realization.Tenet.FieldCount

/-!
# ConformalScalar — the Higgs's curvature coupling is fixed by the law's blindness to scale

(2026-12-17; log target T182, line 29727.) The selection law sees a geometry only up to scale (`Selection.Hsel_smul`,
`KernelSign.twoFormMetric_conformal`). A scalar field with the wave operator `□ − ξR` sees it only up to scale exactly
when `ξ = 1/6` (`blind_iff`), here for the geometries `Ω²δ` on four-space, with honest partial derivatives.

INPUTS, named: the scalar curvature of `Ω²δ` in four dimensions is taken by its formula `−6 Ω⁻³ □Ω` (`curv`; checked
against the Christoffel symbols in `xi_network_routes.py`, and on curved metrics that are not of this form in
`xi_network_audit.py`); a real scalar's one-loop entry is `1 − 6ξ` (exact spectra on the four-sphere, the same module).

THE COUNT (`countXi`): `16n + 4h(1 − 6ξ) − 48` for `n` generations and `h` doublets. It does not depend on the number
of doublets exactly when `ξ = 1/6` (`count_blind_to_doublets_iff`), and there one and two generations repel and three
sit at zero (`count_at_sixth`); what decides the sign at three is the two-loop part, which is not in Lean.
-/

namespace Realization.Tenet.ConformalScalar

open Function

/-! ## Partial derivatives on four-space -/

/-- the restriction of `f` to the line through `x` in direction `μ`. -/
def line (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ → ℝ := fun s => f (update x μ s)

/-- the partial derivative of `f` in direction `μ`. -/
noncomputable def pd (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := deriv (line f x μ) (x μ)

/-- the flat wave operator (Euclidean): the sum of the second partial derivatives. -/
noncomputable def box (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ μ, pd μ (pd μ f) x

theorem line_self (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : line f x μ (x μ) = f x := by
  unfold line
  rw [update_eq_self]

/-- along the line, the partial derivative is the derivative of the restriction. -/
theorem line_pd (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : line (pd μ f) x μ = deriv (line f x μ) := by
  funext s
  have h : line f (update x μ s) μ = line f x μ := by
    funext t
    unfold line
    rw [update_idem]
  show deriv (line f (update x μ s) μ) (update x μ s μ) = deriv (line f x μ) s
  rw [h, update_self]

theorem pd_pd (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    pd μ (pd μ f) x = deriv (deriv (line f x μ)) (x μ) := by
  show deriv (line (pd μ f) x μ) (x μ) = _
  rw [line_pd]

theorem contDiff_line {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) (μ : Fin 4) :
    ContDiff ℝ 2 (line f x μ) :=
  hf.comp (contDiff_update 2 x μ)

/-! ## One direction at a time -/

/-- along a line, `(a² (c/a)′)′ = a c″ − c a″`: the two first-derivative terms cancel. -/
theorem line_identity {a c : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c) (h0 : ∀ s, a s ≠ 0) (s : ℝ) :
    deriv (fun t => a t ^ 2 * deriv (fun v => c v / a v) t) s = a s * deriv (deriv c) s - c s * deriv (deriv a) s := by
  have da : ∀ t, HasDerivAt a (deriv a t) t := fun t => (ha.differentiable (by norm_num) t).hasDerivAt
  have dc : ∀ t, HasDerivAt c (deriv c t) t := fun t => (hc.differentiable (by norm_num) t).hasDerivAt
  have dda : HasDerivAt (deriv a) (deriv (deriv a) s) s := (ha.differentiable_deriv_two s).hasDerivAt
  have ddc : HasDerivAt (deriv c) (deriv (deriv c) s) s := (hc.differentiable_deriv_two s).hasDerivAt
  have e : (fun t => a t ^ 2 * deriv (fun v => c v / a v) t) = fun t => deriv c t * a t - c t * deriv a t := by
    funext t
    have hq : HasDerivAt (fun v => c v / a v) ((deriv c t * a t - c t * deriv a t) / a t ^ 2) t :=
      (dc t).fun_div (da t) (h0 t)
    rw [hq.deriv]
    have := h0 t
    field_simp
  have hd : HasDerivAt (fun t => deriv c t * a t - c t * deriv a t)
      ((deriv (deriv c) s * a s + deriv c s * deriv a s) - (deriv c s * deriv a s + c s * deriv (deriv a) s)) s :=
    (ddc.fun_mul (da s)).fun_sub ((dc s).fun_mul dda)
  rw [e, hd.deriv]
  ring

/-! ## The scalar's wave operator in the geometry `Ω²δ` -/

/-- the scalar curvature of `Ω²δ` in four dimensions, by its formula. -/
noncomputable def curv (Ω : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := -6 * box Ω x / Ω x ^ 3

/-- the wave operator `□_g − ξR` of the geometry `g = Ω²δ`: `√g = Ω⁴`, `g^{μν} = Ω⁻²δ`. -/
noncomputable def waveOp (ξ : ℝ) (Ω φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (∑ μ, pd μ (fun y => Ω y ^ 2 * pd μ φ y) x) / Ω x ^ 4 - ξ * curv Ω x * φ x

/-- WHAT THE SCALE FACTOR LEAVES: for the field `φ = χ/Ω`,
`Ω³ (□_g − ξR) φ = □χ − (1 − 6ξ) χ □Ω/Ω`. -/
theorem waveOp_rescaled (ξ : ℝ) {Ω χ : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (hχ : ContDiff ℝ 2 χ)
    (h0 : ∀ y, 0 < Ω y) (x : Fin 4 → ℝ) :
    Ω x ^ 3 * waveOp ξ Ω (fun y => χ y / Ω y) x = box χ x - (1 - 6 * ξ) * χ x * box Ω x / Ω x := by
  have hx : Ω x ≠ 0 := (h0 x).ne'
  have step : ∀ μ, pd μ (fun y => Ω y ^ 2 * pd μ (fun z => χ z / Ω z) y) x =
      Ω x * pd μ (pd μ χ) x - χ x * pd μ (pd μ Ω) x := by
    intro μ
    have e : line (fun y => Ω y ^ 2 * pd μ (fun z => χ z / Ω z) y) x μ =
        fun t => line Ω x μ t ^ 2 * deriv (fun v => line χ x μ v / line Ω x μ v) t := by
      funext t
      have h := congrFun (line_pd (fun z => χ z / Ω z) x μ) t
      show Ω (update x μ t) ^ 2 * pd μ (fun z => χ z / Ω z) (update x μ t) = _
      have h' : pd μ (fun z => χ z / Ω z) (update x μ t) = deriv (fun v => line χ x μ v / line Ω x μ v) t := h
      rw [h']
      rfl
    have k := line_identity (contDiff_line hΩ x μ) (contDiff_line hχ x μ) (fun t => (h0 (update x μ t)).ne') (x μ)
    rw [pd_pd, pd_pd, show pd μ (fun y => Ω y ^ 2 * pd μ (fun z => χ z / Ω z) y) x =
      deriv (line (fun y => Ω y ^ 2 * pd μ (fun z => χ z / Ω z) y) x μ) (x μ) from rfl, e, k, line_self, line_self]
  have total : (∑ μ, pd μ (fun y => Ω y ^ 2 * pd μ (fun z => χ z / Ω z) y) x) = Ω x * box χ x - χ x * box Ω x := by
    unfold box
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun μ _ => step μ)
  unfold waveOp curv
  rw [total]
  field_simp
  ring

/-! ## A geometry with `□Ω ≠ 0`, so that the statement is not empty -/

/-- the scale factor `1 + x₀²`. -/
def bowl : (Fin 4 → ℝ) → ℝ := fun x => 1 + x 0 ^ 2

theorem bowl_pos (x : Fin 4 → ℝ) : 0 < bowl x := by
  unfold bowl
  positivity

theorem bowl_contDiff : ContDiff ℝ 2 bowl := by
  unfold bowl
  fun_prop

theorem bowl_box : box bowl 0 = 2 := by
  have along : line bowl 0 0 = fun s => 1 + s ^ 2 := by
    funext s
    simp [line, bowl]
  have across : ∀ μ : Fin 4, μ ≠ 0 → line bowl 0 μ = fun _ => 1 := by
    intro μ hμ
    funext s
    simp [line, bowl, update_of_ne (Ne.symm hμ)]
  have d1 : deriv (fun s : ℝ => 1 + s ^ 2) = fun s => 2 * s := by
    funext s
    have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).fun_pow 2).const_add 1
    exact h.deriv
  have d2 : deriv (fun s : ℝ => 2 * s) 0 = 2 := by
    have h : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact h.deriv
  have zero : ∀ μ : Fin 4, μ ≠ 0 → pd μ (pd μ bowl) 0 = 0 := by
    intro μ hμ
    rw [pd_pd, across μ hμ]
    simp
  unfold box
  rw [Fin.sum_univ_four, zero 1 (by decide), zero 2 (by decide), zero 3 (by decide), pd_pd, along, d1]
  simpa using d2

/-! ## The coupling is forced -/

/-- BLINDNESS TO SCALE FORCES `ξ = 1/6`: the scalar's wave equation in the geometry `Ω²δ`, written for `χ = Ωφ`, is the
flat wave equation for every scale factor `Ω` and every field if and only if `ξ = 1/6`. -/
theorem blind_iff (ξ : ℝ) :
    (∀ Ω χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 Ω → ContDiff ℝ 2 χ → (∀ y, 0 < Ω y) → ∀ x,
      Ω x ^ 3 * waveOp ξ Ω (fun y => χ y / Ω y) x = box χ x) ↔ ξ = 1 / 6 := by
  constructor
  · intro h
    have k := h bowl (fun _ => 1) bowl_contDiff contDiff_const bowl_pos 0
    rw [waveOp_rescaled ξ bowl_contDiff contDiff_const bowl_pos 0, bowl_box] at k
    have b0 : bowl 0 = 1 := by simp [bowl]
    rw [b0] at k
    linarith
  · rintro rfl Ω χ hΩ hχ h0 x
    rw [waveOp_rescaled _ hΩ hχ h0 x]
    ring

/-- the minimally coupled scalar (`ξ = 0`) is not blind to scale. -/
theorem minimal_sees_scale :
    ¬ ∀ Ω χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 Ω → ContDiff ℝ 2 χ → (∀ y, 0 < Ω y) → ∀ x,
      Ω x ^ 3 * waveOp 0 Ω (fun y => χ y / Ω y) x = box χ x := by
  rw [blind_iff]
  norm_num

/-! ## The count of fields with the coupling left free -/

/-- `n` generations of sixteen Weyl fermions, `h` Higgs doublets of curvature coupling `ξ`, twelve gauge bosons; the
entries are `FieldCount.OneLoop`'s named inputs, the scalar's times `1 − 6ξ`. -/
def countXi (w : FieldCount.OneLoop) (n h : ℕ) (ξ : ℚ) : ℚ :=
  16 * n * w.wF + 4 * h * (1 - 6 * ξ) * w.wS + 12 * w.wV

theorem countXi_eq (w : FieldCount.OneLoop) (n h : ℕ) (ξ : ℚ) :
    countXi w n h ξ = 16 * n + 4 * h * (1 - 6 * ξ) - 48 := by
  unfold countXi
  rw [w.hF, w.hS, w.hV]
  push_cast
  ring

/-- the count does not depend on how many doublets there are if and only if `ξ = 1/6`. -/
theorem count_blind_to_doublets_iff (w : FieldCount.OneLoop) (n : ℕ) (ξ : ℚ) :
    (∀ h h' : ℕ, countXi w n h ξ = countXi w n h' ξ) ↔ ξ = 1 / 6 := by
  constructor
  · intro k
    have e := k 1 0
    rw [countXi_eq, countXi_eq] at e
    push_cast at e
    linarith
  · rintro rfl h h'
    rw [countXi_eq, countXi_eq]
    ring

/-- AT `ξ = 1/6`, FOR EVERY NUMBER OF DOUBLETS: the one-loop count is negative exactly for at most two generations and
zero exactly at three. -/
theorem count_at_sixth (w : FieldCount.OneLoop) (n h : ℕ) :
    (countXi w n h (1 / 6) < 0 ↔ n ≤ 2) ∧ (countXi w n h (1 / 6) = 0 ↔ n = 3) := by
  have e : countXi w n h (1 / 6) = 16 * (n : ℚ) - 48 := by
    rw [countXi_eq]
    ring
  rw [e]
  constructor
  · constructor
    · intro k
      have : (n : ℚ) < 3 := by linarith
      have : n < 3 := by exact_mod_cast this
      omega
    · intro k
      have : (n : ℚ) ≤ 2 := by exact_mod_cast k
      linarith
  · constructor
    · intro k
      have : (n : ℚ) = 3 := by linarith
      exact_mod_cast this
    · rintro rfl
      norm_num

/-- with eight minimally coupled doublets the count no longer excludes two generations: `+16` at two, `0` at one. -/
theorem eight_minimal_doublets (w : FieldCount.OneLoop) : countXi w 2 8 0 = 16 ∧ countXi w 1 8 0 = 0 := by
  constructor <;> rw [countXi_eq] <;> norm_num

/-- with eight doublets, one generation is excluded at one loop exactly for `ξ > 0`, two exactly for `ξ > 1/12`. -/
theorem eight_doublets_thresholds (w : FieldCount.OneLoop) (ξ : ℚ) :
    (countXi w 1 8 ξ < 0 ↔ 0 < ξ) ∧ (countXi w 2 8 ξ < 0 ↔ 1 / 12 < ξ) := by
  rw [countXi_eq, countXi_eq]
  push_cast
  constructor <;> constructor <;> intro k <;> linarith

end Realization.Tenet.ConformalScalar
