import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# FieldCount — the sign of the induced Einstein coefficient is a count of fields

One-loop heat-kernel entries (executed by both programs, 14 November 2026): a Weyl fermion `+1`, a minimally coupled real
scalar `+1`, a gauge boson with its two ghosts `-4`. With `n` generations of sixteen Weyl components, four real Higgs
components and twelve gauge bosons the count is `16 n + 4 - 48`.

* `count_values` : `-28, -12, 4, 20` for one to four generations.
* `count_pos_iff` : the count is positive exactly when `3 ≤ n`.
* `three_generations_cancel` : at `n = 3` the Weyl and vector entries cancel, `16 * 3 = 4 * 12`, and the count is the scalar entry.
* `count_with_coupling` : with a scalar curvature coupling whose entry is `s` in place of `4` (`s = 4 (1 - 6 ξ)`), the count at
  three generations is `s`.
* `margin` : with corrections `f`, `v` to the 48 Weyl and 48 vector units and scalar entry `s`, the count is
  `s + 48 * (f - v)`: the part common to fermions and vectors cancels.
-/

namespace Realization.Tenet.FieldCount

/-- Weyl components per generation, real Higgs components, gauge bosons, and the vector entry's weight, as typed
numerals (audit 2026-12-16, rows P26, P27, K1: the 16, 4 and 12 here are not read from any Lean object). The same count
with the numbers read from the generation, the Higgs directions and the gauge generators is
`Gauge.count_pos_iff_obj` and `Gauge.cancel_obj` (`Generation/Gauge/Yukawa.lean`), on `countW` below. -/
def count (n : ℤ) : ℤ := 16 * n + 4 - 4 * 12

theorem count_values : count 1 = -28 ∧ count 2 = -12 ∧ count 3 = 4 ∧ count 4 = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [count]

theorem count_pos_iff (n : ℤ) : 0 < count n ↔ 3 ≤ n := by
  unfold count; constructor <;> intro h <;> omega

theorem three_generations_cancel : (16 : ℤ) * 3 = 4 * 12 ∧ count 3 = 4 := by
  constructor <;> norm_num [count]

/-- The count at three generations with scalar entry `s` in place of `4`. -/
theorem count_with_coupling (s : ℤ) : 16 * 3 + s - 4 * 12 = s := by ring

/-- Corrections `f`, `v` (per unit, over a common denominator) to the 48 Weyl and 48 vector units, scalar entry `s`. -/
theorem margin (s f v : ℚ) : 48 * (1 + f) + s - 48 * (1 + v) = s + 48 * (f - v) := by ring

/-- With scalar entry `4 * (1 + d)`, the count is positive exactly when `v - f < (1 + d) / 12`. -/
theorem positive_iff (f v d : ℚ) : 0 < 48 * (1 + f) + 4 * (1 + d) - 48 * (1 + v) ↔ v - f < (1 + d) / 12 := by
  constructor <;> intro h <;> linarith

/-! ## The count with the field numbers as arguments (audit 2026-12-16, draft D9)

The one-loop entries stay what they are, inputs computed outside Lean, and are named as such in `OneLoop`. The numbers of
fields are arguments of `countW`; `Generation/Gauge/Yukawa.lean` supplies them from the Lean objects (`nWeylObj` from
the even box subsets, `nHiggsObj` from the colour-singlet directions of the Yukawa 10, `nGaugeObj` from the twelve
generators, independent by their Gram matrix) and proves the threshold and the cancellation there. -/

/-- the one-loop heat-kernel entries, kept as NAMED INPUTS (computed by both programs on 14 November 2026, not derived
in Lean): a Weyl fermion `wF = +1`, a minimally coupled real scalar `wS = +1`, a gauge boson with its two ghosts
`wV = −4`. -/
structure OneLoop where
  wF : ℤ
  wS : ℤ
  wV : ℤ
  hF : wF = 1
  hS : wS = 1
  hV : wV = -4

/-- the count of `n` generations of `nWeyl` Weyl fermions, `nHiggs` real scalars and `nGauge` gauge bosons, each
weighted by its one-loop entry. -/
def countW (w : OneLoop) (nWeyl nHiggs nGauge : ℕ) (n : ℤ) : ℤ :=
  (nWeyl : ℤ) * n * w.wF + (nHiggs : ℤ) * w.wS + (nGauge : ℤ) * w.wV

/-- with the entries' values, `countW = nWeyl·n + nHiggs − 4·nGauge`. -/
theorem countW_eq (w : OneLoop) (nWeyl nHiggs nGauge : ℕ) (n : ℤ) :
    countW w nWeyl nHiggs nGauge n = (nWeyl : ℤ) * n + (nHiggs : ℤ) - 4 * (nGauge : ℤ) := by
  unfold countW
  rw [w.hF, w.hS, w.hV]
  ring

/-- the typed `count` is `countW` at the numbers 16, 4, 12. -/
theorem count_eq_countW (w : OneLoop) (n : ℤ) : count n = countW w 16 4 12 n := by
  rw [countW_eq]
  unfold count
  push_cast <;> ring

/-- non-vacuity of the entries' role: with a vector entry of −2 instead of −4 the threshold would move (the count at
`n = 2` would be positive), so the threshold on `countW` depends on the input `wV = −4`. -/
theorem vector_entry_matters : (16 : ℤ) * 2 + 4 + 12 * (-2) > 0 ∧ (16 : ℤ) * 2 + 4 + 12 * (-4) < 0 := by
  norm_num

end Realization.Tenet.FieldCount
