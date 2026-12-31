import Realization.Tenet.Generation.Hypercharge

/-!
# Generation / Forces — `forces_orthogonal` and `electric_charge_is_diagonal`

Transcription of `seed_forge/towerlib/matter/forces.py`.  Strong (color) and weak (isospin) are
perpendicular IN the table: XOR by a pure color unit preserves every weak charge and XOR by a pure
weak unit preserves every color charge — `[strong, weak] = 0`, the direct-product gauge group.
Hypercharge and electric charge are the DIAGONALS: `Q_em = T₃ + Y`.
-/

namespace Realization.Tenet.Generation

open Finset Box Fermion
open scoped symmDiff

/-- `COLOR_UNIT` = index 1 = {c0, c1}, a pure color even unit. -/
def colorUnit : Fin 16 := 1
/-- `WEAK_UNIT` = index 12 = {w0, w1}, a pure weak even unit. -/
def weakUnit : Fin 16 := 12

theorem boxes_colorUnit : boxes colorUnit = {c0, c1} := by decide
theorem boxes_weakUnit : boxes weakUnit = {w0, w1} := by decide

/-- `color_preserves_weak`: the strong force (color XOR) leaves every weak charge fixed. -/
theorem color_preserves_weak (i : Fin 16) : weakCount (xorIdx i colorUnit) = weakCount i := by
  revert i; decide

/-- `weak_preserves_color`: the weak force (weak XOR) leaves every color charge fixed. -/
theorem weak_preserves_color (i : Fin 16) : colorCount (xorIdx i weakUnit) = colorCount i := by
  revert i; decide

/-- `forces_orthogonal`: `[strong, weak] = 0` — the forces are perpendicular axes. -/
theorem forces_orthogonal :
    (∀ i, weakCount (xorIdx i colorUnit) = weakCount i) ∧
      (∀ i, colorCount (xorIdx i weakUnit) = colorCount i) :=
  ⟨color_preserves_weak, weak_preserves_color⟩

-- the general form: ANY unit whose boxes are all color preserves weak charge, and vice versa
-- (all 256 pairs; the two named units are instances).
theorem color_unit_preserves_weak (i u : Fin 16) (hu : boxes u ⊆ colorSet) :
    weakCount (xorIdx i u) = weakCount i := by
  revert i u; decide

theorem weak_unit_preserves_color (i u : Fin 16) (hu : boxes u ⊆ weakSet) :
    colorCount (xorIdx i u) = colorCount i := by
  revert i u; decide

-- the two force axes commute on the lattice (XOR is abelian): the direct product.
theorem strong_weak_commute (i : Fin 16) :
    xorIdx (xorIdx i colorUnit) weakUnit = xorIdx (xorIdx i weakUnit) colorUnit := by
  revert i; decide

/-- `_T3` of forces.py, scaled by 2, BY SPECIES: `+1` on every state of a doublet species (Q, L), 0 on the singlets.
It is the isospin of the UPPER member only: the three `d_L` and `e_L` are lower members, with `2T₃ = −1`. The isospin
of each state is `T3box2` (below). -/
def T3twice : Fermion → ℤ
  | Q => 1
  | L => 1
  | _ => 0

def T3 (f : Fermion) : ℚ := (T3twice f : ℚ) / 2

/-- `electric_charge(i)` of forces.py: `T₃ + Y` with the species' UPPER-member `T₃` (`T3twice`) on every state. It is
the electric charge of the up quarks and the neutrino; on the three `d_L` it gives ⅔ (their charge is −⅓) and on
`e_L` it gives 0 (its charge is −1); its sixteen values sum to 4 (`upper_member_sum`). The charge of each state is
`chargeOf` (below). -/
def electricCharge (i : Fin 16) : ℚ := T3 (fermion i) + Y i

/-- `electric_charge_is_diagonal`: `Q_em` is the diagonal of the two orthogonal axes, written out
on the box counts: `Q = T₃ − ⅓·#color + ½·#weak`. -/
theorem electric_charge_is_diagonal (i : Fin 16) :
    electricCharge i =
      T3 (fermion i) + (-(1 / 3 : ℚ) * (colorCount i : ℚ) + (1 / 2 : ℚ) * (weakCount i : ℚ)) := by
  rw [electricCharge, Y_eq]

/-- Six times the electric charge, on ℤ: `6·Q = 3·(2T₃) + 6Y`. -/
def Q6 (i : Fin 16) : ℤ := 3 * T3twice (fermion i) + Y6 i

theorem electricCharge_eq_Q6 (i : Fin 16) : electricCharge i = (Q6 i : ℚ) / 6 := by
  simp only [electricCharge, T3, Y, Q6]; push_cast; ring

/-- The upper-member charges, ×6, by species: ν_R 0, u^c −4 (−⅔), e^c 6 (1), d^c 2 (⅓), Q 4 (⅔ — the up quark, upper
member), L 0 (the neutrino, upper member). For the lower members (`d_L` −2, `e_L` −6) see `knownQ6member`. -/
def knownQ6 : Fermion → ℤ
  | nuR => 0
  | uC => -4
  | eC => 6
  | dC => 2
  | Q => 4
  | L => 0

/-- `electricCharge` (the upper-member reading) equals the upper-member table `knownQ6` on all sixteen states. Both
sides give every state of a doublet its upper member's charge, so this is NOT the electric charge of each state (audit
2026-12-16, row K2); that statement is `electric_charge_by_state`. -/
theorem electric_charge_from_boxes (i : Fin 16) : electricCharge i = (knownQ6 (fermion i) : ℚ) / 6 := by
  have h : ∀ i : Fin 16, Q6 i = knownQ6 (fermion i) := by decide
  rw [electricCharge_eq_Q6, h]

-- charge quantization: every electric charge is a multiple of ⅓ (the color box carries ⅓).
theorem electric_charge_quantized (i : Fin 16) : ∃ k : ℤ, electricCharge i = (k : ℚ) / 3 := by
  have h : ∀ i : Fin 16, 2 ∣ Q6 i := by decide
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, by rw [electricCharge_eq_Q6, hk]; push_cast; ring⟩

/-! ## The electric charge of each state (audit 2026-12-16, draft D10; row K2)

Each state's own weak isospin is read from its boxes: `2T₃ = #w0 − #w1` (+1 on the states holding `w0`, −1 on those
holding `w1`, 0 on the singlets, which hold both or neither). `Q = T₃ + Y` then gives every one of the sixteen states its
charge: `u_L` ⅔ and `d_L` −⅓ in the same doublet, `ν_L` 0 and `e_L` −1. The sixteen charges sum to 0 and their table is
the one the product-built `Q12` has (`Gauge.charges_box_eq_operator`, `Electroweak.lean`). Which weak box is the upper
member is a convention (the operators' `T₃` has the same multiset either way). -/

/-- twice the weak isospin of the state `i`, read from its own boxes: `#w0 − #w1`. -/
def T3box2 (i : Fin 16) : ℤ := ((boxes i ∩ {w0}).card : ℤ) - ((boxes i ∩ {w1}).card : ℤ)

/-- six times the electric charge of the state `i`: `6Q = 3·(2T₃) + 6Y`. -/
def Q6box (i : Fin 16) : ℤ := 3 * T3box2 i + Y6 i

/-- the electric charge of the state `i`. -/
def chargeOf (i : Fin 16) : ℚ := (Q6box i : ℚ) / 6

/-- the textbook charges of one generation, ×6, by species AND doublet member (`t = 2T₃`): `u_L` 4, `d_L` −2,
`ν_L` 0, `e_L` −6; the singlets as in `knownQ6`. -/
def knownQ6member (f : Fermion) (t : ℤ) : ℤ :=
  match f with
  | Q => if t = 1 then 4 else -2
  | L => if t = 1 then 0 else -6
  | g => knownQ6 g

/-- **The electric charge of every state.** With each state's own isospin, `Q = T₃ + Y` gives each of the sixteen
states the textbook charge of its species and doublet member. -/
theorem electric_charge_by_state (i : Fin 16) :
    chargeOf i = (knownQ6member (fermion i) (T3box2 i) : ℚ) / 6 := by
  have h : ∀ i : Fin 16, Q6box i = knownQ6member (fermion i) (T3box2 i) := by decide
  unfold chargeOf
  rw [h]

/-- the doublets are split by isospin: on every doublet state `2T₃ = ±1`, on every singlet 0. -/
theorem T3box2_on_doublets (i : Fin 16) :
    (weakCount i = 1 → (T3box2 i = 1 ∨ T3box2 i = -1)) ∧ (weakCount i ≠ 1 → T3box2 i = 0) := by
  revert i; decide

theorem Q6box_sum : ∑ i : Fin 16, Q6box i = 0 := by decide

/-- the sixteen electric charges sum to zero. -/
theorem charge_sum_zero : ∑ i : Fin 16, chargeOf i = 0 := by
  simp only [chargeOf, ← Finset.sum_div, ← Int.cast_sum, Q6box_sum, Int.cast_zero, zero_div]

/-- the table of charges (×6): one state at −1 and one at +1, three each at −⅔, −⅓, ⅓, ⅔, two neutral. -/
theorem Q6box_table :
    (univ.filter fun i => Q6box i = -6).card = 1 ∧ (univ.filter fun i => Q6box i = -4).card = 3 ∧
      (univ.filter fun i => Q6box i = -2).card = 3 ∧ (univ.filter fun i => Q6box i = 0).card = 2 ∧
      (univ.filter fun i => Q6box i = 2).card = 3 ∧ (univ.filter fun i => Q6box i = 4).card = 3 ∧
      (univ.filter fun i => Q6box i = 6).card = 1 := by
  decide

/-- non-vacuity: the upper-member charges of `electricCharge` sum to 4 (×6: 24), not 0, and differ from the charges
of `chargeOf` on exactly the four lower doublet members (the three `d_L` and `e_L`, the states holding `w1`). -/
theorem upper_member_sum : ∑ i : Fin 16, Q6 i = 24 := by decide

theorem upper_member_differs : (univ.filter fun i => Q6 i ≠ Q6box i) = univ.filter fun i => T3box2 i = -1 := by
  decide

theorem upper_member_differs_card : (univ.filter fun i => Q6 i ≠ Q6box i).card = 4 := by decide

end Realization.Tenet.Generation
