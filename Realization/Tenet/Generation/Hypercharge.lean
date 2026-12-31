import Realization.Tenet.Generation.Spinor

/-!
# Generation / Hypercharge — `hypercharge_from_boxes` and `generation_anomaly_free`

Box occupation → hypercharge  Y = −⅓·(#color) + ½·(#weak), the SO(10)/SU(5) generator read off
the box count.  It reproduces every fermion of one generation exactly (16/16, zero fit), with the
right multiplicities, and the two gauge anomalies vanish: Σ Y = 0, Σ Y³ = 0.

Integer spine: `Y6 = 6·Y = −2·#color + 3·#weak` is decided over ℤ; the ℚ statements are corollaries.

THE ANOMALY LADDER (LADDER.md §15): the octonion rung — 3 color + 1 weak box, the 8 even subsets
of four boxes — is ANOMALOUS (Σ Y = −2, Σ Y³ = −1).  The sedenion is the first rung where both
anomalies cancel: anomaly-freedom forces 𝕊.
-/

namespace Realization.Tenet.Generation

open Finset Box
open scoped symmDiff

/-- Six times the hypercharge, on ℤ: `6·Y = −2·#color + 3·#weak`. -/
def Y6 (i : Fin 16) : ℤ := -2 * (colorCount i : ℤ) + 3 * (weakCount i : ℤ)

/-- Hypercharge `Y = −⅓·(#color) + ½·(#weak)`. -/
def Y (i : Fin 16) : ℚ := (Y6 i : ℚ) / 6

theorem Y_eq (i : Fin 16) :
    Y i = -(1 / 3 : ℚ) * (colorCount i : ℚ) + (1 / 2 : ℚ) * (weakCount i : ℚ) := by
  simp only [Y, Y6]; push_cast; ring

/-- The six fermion species of one generation (ν_R, u^c, e^c, d^c, Q, L). -/
inductive Fermion
  | nuR | uC | eC | dC | Q | L
  deriving DecidableEq, Fintype, Repr

open Fermion

/-- `_NAME` of generation.py: (#color, #weak) ↦ species. -/
def fermionOf : ℕ → ℕ → Option Fermion
  | 0, 0 => some nuR
  | 2, 0 => some uC
  | 0, 2 => some eC
  | 2, 2 => some dC
  | 1, 1 => some Q
  | 3, 1 => some L
  | _, _ => none

-- every index is a fermion: the (#color, #weak) pairs that occur are exactly the six named ones.
theorem fermionOf_isSome (i : Fin 16) : (fermionOf (colorCount i) (weakCount i)).isSome := by
  revert i; decide

/-- `fermion(i)`: the species at sedenion index `i`. -/
def fermion (i : Fin 16) : Fermion := (fermionOf (colorCount i) (weakCount i)).get (fermionOf_isSome i)

/-- `_KNOWN_Y` of generation.py, scaled by 6: the textbook SU(5)/SO(10) hypercharges. -/
def knownY6 : Fermion → ℤ
  | nuR => 0
  | uC => -4   -- −2/3
  | eC => 6    --  1
  | dC => 2    --  1/3
  | Q => 1     --  1/6
  | L => -3    -- −1/2

def knownY (f : Fermion) : ℚ := (knownY6 f : ℚ) / 6

/-- `hypercharge_from_boxes`: the box-count functional `Y = −⅓·#colour + ½·#weak` equals the textbook table `knownY` on
every one of the 16 box states. The box map, the coefficients, the species labels and the table are typed; `eps` does
not occur (audit 2026-12-16, row P17). The hypercharges read from the product-built operator `Y12` are
`Gauge.Y_spectrum` and `Gauge.Y_multiplicities`; that this box table is `Y12`'s spectrum value by value is
`Gauge.hypercharges_box_eq_operator`, and the joint statement with colour and isospin, with the box reading's
state-by-state disagreement, is `Gauge.eig_species_counts`, `Gauge.box_colour_vs_casimir` (`Gauge/Masses.lean`). -/
theorem hypercharge_from_boxes (i : Fin 16) : Y i = knownY (fermion i) := by
  have h : ∀ i : Fin 16, Y6 i = knownY6 (fermion i) := by decide
  simp only [Y, knownY, h]

-- the generation, species by species (the multiplicities of generation.py).
theorem mult_nuR : (univ.filter (fun i => fermion i = nuR)).card = 1 := by decide
theorem mult_uC : (univ.filter (fun i => fermion i = uC)).card = 3 := by decide
theorem mult_eC : (univ.filter (fun i => fermion i = eC)).card = 1 := by decide
theorem mult_dC : (univ.filter (fun i => fermion i = dC)).card = 3 := by decide
theorem mult_Q : (univ.filter (fun i => fermion i = Q)).card = 6 := by decide
theorem mult_L : (univ.filter (fun i => fermion i = L)).card = 2 := by decide

-- ν_R is the identity element of the lattice (index 0, the empty box).
theorem fermion_zero : fermion 0 = nuR := by decide

-- THE ANOMALIES, on the integer spine.
theorem sum_Y6 : ∑ i : Fin 16, Y6 i = 0 := by decide
theorem sum_Y6_cube : ∑ i : Fin 16, Y6 i ^ 3 = 0 := by decide

/-- `generation_anomaly_free`: Σ Y = 0 and Σ Y³ = 0 for the box functional over the sixteen even subsets of five boxes
(any bijection of the indices onto them gives the same sums; row P18). The same two traces for the product-built
operator are `Gauge.Y_anomaly_free` (`tr Y12 = tr Y12³ = 0`). -/
theorem generation_anomaly_free :
    (∑ i : Fin 16, Y i = 0) ∧ (∑ i : Fin 16, Y i ^ 3 = 0) := by
  constructor
  · simp only [Y, ← Finset.sum_div, ← Int.cast_sum, sum_Y6, Int.cast_zero, zero_div]
  · simp only [Y, div_pow, ← Finset.sum_div, ← Int.cast_pow, ← Int.cast_sum, sum_Y6_cube,
      Int.cast_zero, zero_div]

/-! ## The anomaly ladder — the octonion rung is anomalous -/

/-- The octonion rung: 3 color + 1 weak box, indices on 3 bits, basis the three even 2-sets
through `c0` (the `exp_octonion_check` reading). -/
def boxesO (i : Fin 8) : Finset Box :=
  (if i.val.testBit 0 then basis 0 else ∅) ∆ (if i.val.testBit 1 then basis 1 else ∅)
    ∆ (if i.val.testBit 2 then basis 2 else ∅)

def Y6O (i : Fin 8) : ℤ := -2 * ((boxesO i ∩ colorSet).card : ℤ) + 3 * ((boxesO i ∩ weakSet).card : ℤ)
def YO (i : Fin 8) : ℚ := (Y6O i : ℚ) / 6

theorem sum_Y6O : ∑ i : Fin 8, Y6O i = -12 := by decide
theorem sum_Y6O_cube : ∑ i : Fin 8, Y6O i ^ 3 = -216 := by decide

/-- `octonion_anomalous`: at the octonion rung Σ Y = −2 and Σ Y³ = −1.  Both anomalies are
non-zero one rung below 𝕊 — the first anomaly-free rung is the sedenion. -/
theorem octonion_anomalous :
    (∑ i : Fin 8, YO i = -2) ∧ (∑ i : Fin 8, YO i ^ 3 = -1) := by
  constructor
  · simp only [YO, ← Finset.sum_div, ← Int.cast_sum, sum_Y6O]; norm_num
  · simp only [YO, div_pow, ← Finset.sum_div, ← Int.cast_pow, ← Int.cast_sum, sum_Y6O_cube]
    norm_num

end Realization.Tenet.Generation
