import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Realization.Tenet.Covariance

/-!
# StressBalance — the source-metric equation is the vanishing of the self-dual / anti-self-dual cross block

In any ring: let `J * J = 1`, `H * J * H = J` and `H * C * H = J * C * J`. Then

  `(1 + J * H) * C * (1 - H * J) = 0`.

With `J` the wedge pairing on two-forms, `H` the two-form metric and `C` the field's moment matrix, `J * H` is the Hodge star of
the selected geometry, `(1 ± J * H) / 2` are its self-dual and anti-self-dual projectors, `1 - H * J` is the transpose of
`1 - J * H` (both `H` and `J` symmetric), and the conclusion says the two halves of the field are uncorrelated: the expected
trace-free stress vanishes (`source_metric_is_stress_balance.py`; statement A.2). No positivity, symmetry or dimension is used.

* `star_involution` : `(J * H) * (J * H) = 1`.
* `H_inverse` : `H * (J * H * J) = 1` and `(J * H * J) * H = 1`.
* `JHC_eq_CHJ` : `J * H * C = C * H * J`.
* `stress_balance` : the cross block vanishes.
* `stress_balance_converse` : conversely (2 not a zero divisor), if the cross block and its mirror vanish then `H * C * H = J * C * J`.
* `vacuum_flat`, `field_equation_first_order`, `constraint_first_order`, `doppler_form` : the law about the uniform vacuum.
* `field_equation_about_even` : first order about any even part `E`, `E * h + h * E = -(p + p)`.
* `field_equation_second_order`, `constraint_second_order` : `H = 1 - o + (o * o + o * e + e * o) / 2` through second order.
* `doppler_solution`, `doppler_constraint` : for a scalar even part, a square root of `(E - p) / (E + p)` solves the equation exactly.

Added 2026-12-16 (the audit of that day, draft D18), at the actual pairing `Covariance.Jwedge`, whose `J * J = 1` is now
proved (`Covariance.Jwedge_mul_self`):
* `stress_balance_Jwedge`, `star_involution_Jwedge`, `JHC_eq_CHJ_Jwedge` : the ring theorems above at the actual `J`.
* `stress_balance_projectors` : `P₊ C P₋ᵀ = 0` with `P± = ½(1 ± J H)` and the transpose taken literally (`H` symmetric).
* `stress_balance_Jwedge_iff` : for symmetric `H` keeping the pairing and symmetric `C`, the nine equations hold exactly
  when the one cross block vanishes.
The selected geometry `H(C)` itself is defined in `Selection.lean`; its cross block is `Selection.Hsel_cross_block`.
-/

namespace Realization.Tenet.StressBalance

variable {R : Type*} [Ring R] (H J C : R)

theorem star_involution (hH : H * J * H = J) (hJ : J * J = 1) : (J * H) * (J * H) = 1 := by
  calc (J * H) * (J * H) = J * (H * J * H) := by noncomm_ring
    _ = J * J := by rw [hH]
    _ = 1 := hJ

theorem H_inverse (hH : H * J * H = J) (hJ : J * J = 1) : H * (J * H * J) = 1 ∧ (J * H * J) * H = 1 := by
  constructor
  · calc H * (J * H * J) = (H * J * H) * J := by noncomm_ring
      _ = J * J := by rw [hH]
      _ = 1 := hJ
  · calc (J * H * J) * H = J * (H * J * H) := by noncomm_ring
      _ = J * J := by rw [hH]
      _ = 1 := hJ

theorem JHC_eq_CHJ (hH : H * J * H = J) (hJ : J * J = 1) (hC : H * C * H = J * C * J) : J * H * C = C * H * J := by
  have hinv := (H_inverse H J hH hJ).1
  calc J * H * C = J * H * C * 1 := by noncomm_ring
    _ = J * H * C * (H * (J * H * J)) := by rw [hinv]
    _ = J * (H * C * H) * (J * H * J) := by noncomm_ring
    _ = J * (J * C * J) * (J * H * J) := by rw [hC]
    _ = (J * J) * C * (J * J) * H * J := by noncomm_ring
    _ = C * H * J := by rw [hJ]; noncomm_ring

theorem stress_balance (hH : H * J * H = J) (hJ : J * J = 1) (hC : H * C * H = J * C * J) :
    (1 + J * H) * C * (1 - H * J) = 0 := by
  have h1 := JHC_eq_CHJ H J C hH hJ hC
  have h2 : J * H * C * H * J = C := by
    calc J * H * C * H * J = J * (H * C * H) * J := by noncomm_ring
      _ = J * (J * C * J) * J := by rw [hC]
      _ = (J * J) * C * (J * J) := by noncomm_ring
      _ = C := by rw [hJ]; noncomm_ring
  calc (1 + J * H) * C * (1 - H * J) = C - C * H * J + J * H * C - J * H * C * H * J := by noncomm_ring
    _ = C - C * H * J + C * H * J - C := by rw [h2, h1]
    _ = 0 := by noncomm_ring

/-- Converse, in a ring where `2` is not a zero divisor: the cross block and its mirror vanishing give the source-metric equation. -/
theorem stress_balance_converse (hJ : J * J = 1) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (h₁ : (1 + J * H) * C * (1 - H * J) = 0) (h₂ : (1 - J * H) * C * (1 + H * J) = 0) : H * C * H = J * C * J := by
  have hsum : (1 + J * H) * C * (1 - H * J) + (1 - J * H) * C * (1 + H * J) = 2 * (C - J * H * C * H * J) := by noncomm_ring
  rw [h₁, h₂, zero_add] at hsum
  have hX : J * H * C * H * J = C := (sub_eq_zero.mp (two _ hsum.symm)).symm
  calc H * C * H = (J * J) * (H * C * H) * (J * J) := by rw [hJ]; noncomm_ring
    _ = J * (J * H * C * H * J) * J := by noncomm_ring
    _ = J * C * J := by rw [hX]

/-- THE VACUUM IS FLAT, WHATEVER ITS ENERGY. If the field's moment matrix `C` commutes with the pairing `J`
(in particular `C = c • 1` for any strength `c`), then the flat geometry `H = 1` satisfies the source-metric
equation and its constraint: `1 * J * 1 = J` and `1 * C * 1 = J * C * J`. No size of `C` enters. -/
theorem vacuum_flat (hJ : J * J = 1) (hC : J * C = C * J) :
    (1 : R) * J * 1 = J ∧ (1 : R) * C * 1 = J * C * J := by
  refine ⟨by noncomm_ring, ?_⟩
  calc (1 : R) * C * 1 = C * (J * J) := by rw [hJ]; noncomm_ring
    _ = (C * J) * J := by noncomm_ring
    _ = (J * C) * J := by rw [hC]
    _ = J * C * J := by noncomm_ring

/-- THE FIELD EQUATION ABOUT THE FLAT VACUUM. Vacuum of strength `c` (a scalar: it commutes with everything), a departure `δ`
of the field's moments from it, and a departure `h` of the geometry from flat with `c * h + c * h = J * δ * J - δ`
(twice the vacuum strength times `h` is the `J`-odd part of `δ`). Then the source-metric equation `H * C * H = J * C * J`
at `H = 1 + h`, `C = c + δ` holds up to terms of second order, exactly: the remainder is
`h * δ + δ * h + c * h * h + h * δ * h`. -/
theorem field_equation_first_order (c h δ : R) (hJ : J * J = 1) (hc : ∀ x : R, c * x = x * c)
    (hh : c * h + c * h = J * δ * J - δ) :
    (1 + h) * (c + δ) * (1 + h) - J * (c + δ) * J = h * δ + δ * h + c * h * h + h * δ * h := by
  have hcJ : J * c = c * J := (hc J).symm
  have hch : h * c = c * h := (hc h).symm
  have e1 : J * (c + δ) * J = c + J * δ * J := by
    calc J * (c + δ) * J = (J * c) * J + J * δ * J := by noncomm_ring
      _ = (c * J) * J + J * δ * J := by rw [hcJ]
      _ = c * (J * J) + J * δ * J := by noncomm_ring
      _ = c + J * δ * J := by rw [hJ, mul_one]
  have e2 : (1 + h) * (c + δ) * (1 + h) = c + δ + (c * h + c * h) + (h * δ + δ * h + c * h * h + h * δ * h) := by
    calc (1 + h) * (c + δ) * (1 + h) = c + δ + (h * c) + c * h + h * δ + δ * h + (h * c) * h + h * δ * h := by noncomm_ring
      _ = c + δ + (c * h) + c * h + h * δ + δ * h + (c * h) * h + h * δ * h := by rw [hch]
      _ = c + δ + (c * h + c * h) + (h * δ + δ * h + c * h * h + h * δ * h) := by noncomm_ring
  rw [e1, e2, hh]; noncomm_ring

/-- The same `h` keeps the constraint `H * J * H = J` to first order: the vacuum strength times `h J + J h`, doubled, is zero. -/
theorem constraint_first_order (c h δ : R) (hJ : J * J = 1) (hc : ∀ x : R, c * x = x * c)
    (hh : c * h + c * h = J * δ * J - δ) : (c * h + c * h) * J + J * (c * h + c * h) = 0 := by
  calc (c * h + c * h) * J + J * (c * h + c * h) = (J * δ * J - δ) * J + J * (J * δ * J - δ) := by rw [hh]
    _ = J * δ * (J * J) - δ * J + (J * J) * δ * J - J * δ := by noncomm_ring
    _ = J * δ * 1 - δ * J + 1 * δ * J - J * δ := by rw [hJ]
    _ = 0 := by noncomm_ring

/-- THE DOPPLER FORM. Split the field's moments by the pairing: `E` commutes with `J`, `p` anticommutes with `J`.
Then `J * (E + p) * J = E - p`, so the source-metric equation `H * C * H = J * C * J` for `C = E + p` reads
`H * (E + p) * H = E - p`: the geometry carries `E + p` to `E - p`. For commuting quantities that is
`H = ((E - p) / (E + p))^(1/2)`, the relativistic Doppler factor of the velocity `p / E`. -/
theorem doppler_form (E p : R) (hJ : J * J = 1) (hE : J * E = E * J) (hp : J * p = -(p * J)) :
    J * (E + p) * J = E - p := by
  calc J * (E + p) * J = (J * E) * J + (J * p) * J := by noncomm_ring
    _ = (E * J) * J + (-(p * J)) * J := by rw [hE, hp]
    _ = E * (J * J) - p * (J * J) := by noncomm_ring
    _ = E - p := by rw [hJ, mul_one, mul_one]

/-- THE SECOND-ORDER LAW. Write the field's moments as (vacuum strength) × `(1 + e + o)`, `e` the part commuting with the pairing
and `o` the part anticommuting with it, so that the mirrored moments are `1 + e - o` (`doppler_form`). With `k` half of
`o * o + o * e + e * o`, the geometry `H = 1 - o + k` satisfies the source-metric equation up to the explicit remainder on the
right, every term of which is of third order or higher. The two second-order terms: `o * o / 2`, the first-order bending
squared and halved, and `(o * e + e * o) / 2`, the even part of the disturbance adding to the local vacuum strength.
No hypothesis on `J` is needed for this identity. -/
theorem field_equation_second_order (e o k : R) (hk : k + k = o * o + o * e + e * o) :
    (1 - o + k) * (1 + e + o) * (1 - o + k) - (1 + e - o)
      = o * (e + o) * o + k * (e + o) + (e + o) * k - o * k - k * o - k * (e + o) * o - o * (e + o) * k + k * k
        + k * (e + o) * k := by
  have key : (1 - o + k) * (1 + e + o) * (1 - o + k) - (1 + e - o)
      = ((k + k) - (o * o + o * e + e * o))
        + (o * (e + o) * o + k * (e + o) + (e + o) * k - o * k - k * o - k * (e + o) * o - o * (e + o) * k + k * k
          + k * (e + o) * k) := by noncomm_ring
  rw [key, hk, sub_self, zero_add]

/-- The same `H = 1 - o + k` keeps the constraint `H * J * H = J` through second order: the defect, doubled, is the
third- and fourth-order remainder on the right. -/
theorem constraint_second_order (e o k : R) (hJe : J * e = e * J) (hJo : J * o = -(o * J))
    (hk : k + k = o * o + o * e + e * o) :
    ((1 - o + k) * J * (1 - o + k) - J) + ((1 - o + k) * J * (1 - o + k) - J)
      = (k * J * k - o * J * k - k * J * o) + (k * J * k - o * J * k - k * J * o) := by
  have h2 : -(o * J) - J * o = 0 := by rw [hJo]; noncomm_ring
  have h3 : o * J * o = -(o * o * J) := by
    calc o * J * o = o * (J * o) := by noncomm_ring
      _ = o * (-(o * J)) := by rw [hJo]
      _ = -(o * o * J) := by noncomm_ring
  have h4 : (k + k) * J + J * (k + k) = o * o * J + o * o * J := by
    rw [hk]
    calc (o * o + o * e + e * o) * J + J * (o * o + o * e + e * o)
        = o * o * J + o * e * J + e * o * J + (J * o) * o + (J * o) * e + (J * e) * o := by noncomm_ring
      _ = o * o * J + o * e * J + e * o * J + (-(o * J)) * o + (-(o * J)) * e + (e * J) * o := by rw [hJo, hJe]
      _ = o * o * J + o * e * J + e * o * J - o * (J * o) - o * (J * e) + e * (J * o) := by noncomm_ring
      _ = o * o * J + o * e * J + e * o * J - o * (-(o * J)) - o * (e * J) + e * (-(o * J)) := by rw [hJo, hJe]
      _ = o * o * J + o * o * J := by noncomm_ring
  calc ((1 - o + k) * J * (1 - o + k) - J) + ((1 - o + k) * J * (1 - o + k) - J)
      = ((-(o * J) - J * o) + (-(o * J) - J * o)) + ((k + k) * J + J * (k + k)) + (o * J * o + o * J * o)
        + ((k * J * k - o * J * k - k * J * o) + (k * J * k - o * J * k - k * J * o)) := by noncomm_ring
    _ = ((0 : R) + 0) + (o * o * J + o * o * J) + (-(o * o * J) + -(o * o * J))
        + ((k * J * k - o * J * k - k * J * o) + (k * J * k - o * J * k - k * J * o)) := by rw [h2, h4, h3]
    _ = (k * J * k - o * J * k - k * J * o) + (k * J * k - o * J * k - k * J * o) := by noncomm_ring

/-- THE FIRST-ORDER LAW ABOUT THE FIELD'S OWN EVEN PART. No scalar vacuum is assumed: `E` is any even part, `p` the odd part,
and `h` solves `E * h + h * E = -(p + p)`. Then `H = 1 + h` satisfies the source-metric equation `H (E + p) H = E - p` up to the
second-order remainder on the right. On an interacting field `E` is not a multiple of `1` and the coupling is the inverse of
`E` as an operator (measured on the SU(3) law: this form is within 3 %, the scalar form 33 %). -/
theorem field_equation_about_even (E p h : R) (hh : E * h + h * E = -(p + p)) :
    (1 + h) * (E + p) * (1 + h) - (E - p) = h * p + p * h + h * E * h + h * p * h := by
  have key : (1 + h) * (E + p) * (1 + h) - (E - p)
      = ((E * h + h * E) + (p + p)) + (h * p + p * h + h * E * h + h * p * h) := by noncomm_ring
  rw [key, hh, neg_add_cancel, zero_add]

/-- THE EXACT DOPPLER SOLUTION. When the even part `E` is central (a scalar strength) and `H` commutes with the odd part `p`
(as any function of `p` does), `H * H * (E + p) = E - p` is the whole source-metric equation: `H` is a square root of
`(E - p) / (E + p)`, the Doppler factor of the velocity `p / E`. -/
theorem doppler_solution (E p : R) (hE : ∀ x : R, E * x = x * E) (hHp : H * p = p * H)
    (hsq : H * H * (E + p) = E - p) : H * (E + p) * H = E - p := by
  calc H * (E + p) * H = H * (E * H) + H * (p * H) := by noncomm_ring
    _ = H * (H * E) + H * (H * p) := by rw [hE H, ← hHp]
    _ = H * H * (E + p) := by noncomm_ring
    _ = E - p := hsq

/-- The constraint for that solution: the pairing sends `p` to `-p`, hence a function `H` of `p` to its inverse `H'`
(`J * H = H' * J`); then `H * J * H = J`. -/
theorem doppler_constraint (H' : R) (hinv : H * H' = 1) (hmir : J * H = H' * J) : H * J * H = J := by
  calc H * J * H = H * (J * H) := by noncomm_ring
    _ = H * (H' * J) := by rw [hmir]
    _ = (H * H') * J := by noncomm_ring
    _ = J := by rw [hinv, one_mul]

/-! ### At the actual pairing (2026-12-16; the audit of that day, draft D18)

The theorems above hold in any ring under the hypothesis `J * J = 1`. Here they are applied to the actual wedge
pairing `Covariance.Jwedge` on 6 × 6 matrices, whose `J * J = 1` and `Jᵀ = J` are now proved
(`Covariance.Jwedge_mul_self`, `Covariance.Jwedge_transpose`). With `H` symmetric the right factor `1 - H * J` is the
transpose of `1 - J * H`, so the cross block is `4 P₊ C P₋ᵀ` with `P± = ½(1 ± J H)` (`stress_balance_projectors`),
and for symmetric `H` and `C` the vanishing of that one block is equivalent to the nine equations
(`stress_balance_Jwedge_iff`). That this block is the field's trace-free stress is `StressSpace.cross_block_is_stress`
(flat) and `StressSpace.equation_is_stress_in_frame` (any geometry with a determinant-one frame). -/

section Actual

open Realization.Tenet.Covariance
open scoped Matrix

/-- THE CROSS BLOCK VANISHES AT THE ACTUAL PAIRING: for 6 × 6 matrices over any commutative ring, if `H` keeps the
wedge pairing (`H J H = J`) and solves `H C H = J C J`, then `(1 + J H) C (1 - H J) = 0`. -/
theorem stress_balance_Jwedge {K : Type*} [CommRing K] (H C : Matrix (Fin 6) (Fin 6) K)
    (hH : H * Jwedge * H = Jwedge) (hC : H * C * H = Jwedge * C * Jwedge) :
    (1 + Jwedge * H) * C * (1 - H * Jwedge) = 0 :=
  stress_balance H Jwedge C hH Jwedge_mul_self hC

/-- The Hodge star `⋆ = J H` of any geometry keeping the actual pairing is an involution. -/
theorem star_involution_Jwedge {K : Type*} [CommRing K] (H : Matrix (Fin 6) (Fin 6) K)
    (hH : H * Jwedge * H = Jwedge) : (Jwedge * H) * (Jwedge * H) = 1 :=
  star_involution H Jwedge hH Jwedge_mul_self

/-- The nine equations at the actual pairing are the one statement `J H C = C H J`. -/
theorem JHC_eq_CHJ_Jwedge {K : Type*} [CommRing K] (H C : Matrix (Fin 6) (Fin 6) K)
    (hH : H * Jwedge * H = Jwedge) (hC : H * C * H = Jwedge * C * Jwedge) :
    Jwedge * H * C = C * H * Jwedge :=
  JHC_eq_CHJ H Jwedge C hH Jwedge_mul_self hC

/-- THE PROJECTOR FORM (audit draft D18): for symmetric `H` keeping the pairing and solving the equation,
`P₊ C P₋ᵀ = 0` with `P± = ½(1 ± J H)`, the transpose taken literally. -/
theorem stress_balance_projectors {K : Type*} [Field K] (H C : Matrix (Fin 6) (Fin 6) K) (hHt : Hᵀ = H)
    (hH : H * Jwedge * H = Jwedge) (hC : H * C * H = Jwedge * C * Jwedge) :
    ((1 / 2 : K) • (1 + Jwedge * H)) * C * ((1 / 2 : K) • (1 - Jwedge * H))ᵀ = 0 := by
  have h := stress_balance_Jwedge H C hH hC
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hHt,
    Jwedge_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h, smul_zero]

/-- THE NINE EQUATIONS ARE THE VANISHING OF ONE CROSS BLOCK, both ways, at the actual pairing: for symmetric `H`
keeping the pairing and symmetric `C`, over a field of characteristic zero,
`H C H = J C J ↔ (1 + J H) C (1 - H J) = 0`. (The mirror block needed by `stress_balance_converse` is the
transpose of this one.) -/
theorem stress_balance_Jwedge_iff {K : Type*} [Field K] [CharZero K] (H C : Matrix (Fin 6) (Fin 6) K)
    (hHt : Hᵀ = H) (hCt : Cᵀ = C) (hH : H * Jwedge * H = Jwedge) :
    H * C * H = Jwedge * C * Jwedge ↔ (1 + Jwedge * H) * C * (1 - H * Jwedge) = 0 := by
  refine ⟨stress_balance_Jwedge H C hH, fun h₁ => ?_⟩
  have h₂ : (1 - Jwedge * H) * C * (1 + H * Jwedge) = 0 := by
    have h := congrArg Matrix.transpose h₁
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub, hHt, hCt, Jwedge_transpose,
      Matrix.mul_assoc] using h
  have two : ∀ x : Matrix (Fin 6) (Fin 6) K, 2 * x = 0 → x = 0 := by
    intro x hx
    ext i j
    have h := congrFun (congrFun hx i) j
    rw [two_mul, Matrix.add_apply, Matrix.zero_apply] at h
    have h2 : (2 : K) * x i j = 0 := by rw [two_mul]; exact h
    rw [Matrix.zero_apply]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact stress_balance_converse H Jwedge C Jwedge_mul_self two h₁ h₂

end Actual

end Realization.Tenet.StressBalance

