import Realization.Tenet.Generation.Gauge.StandardModel

/-!
# Gauge / Unification — the coupling relations the embedding fixes

With all generators normalized on the same 16 (`T12 = 12·T₃ᴸ`, `Y12 = 12·Y`, `Q12 = 12·Q`,
`T8 = 12·T₃ᶜ` a colour Cartan element):
* `tr T₃ᴸ² : tr Y² : tr Q² = 288 : 480 : 768`, `tr T₃ᴸ Y = 0`, so
  `sin²θ_W = tr T₃² / tr Q² = 3/8` (`weinberg_angle`) and `tr Y² / tr T₃² = 5/3`
  (`hypercharge_normalization`): the unification values, exact, with no running.
* `tr T₃ᶜ² = tr T₃ᴸ²` (`colour_weak_equal_index`): the 16 has equal Dynkin index under `su(3)`
  and `su(2)`, so `g₃ = g₂` at unification.
These are theorems of the representation; the running down to low energy is quantum field
theory and is not claimed here.
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

/-- `12·T₃ᴸ`. -/
def T12 : Mat := msmul (3 * iGI) (A1 0)
/-- `12·T₃ᶜ`: a colour Cartan element (`i·X₀` has spectrum `{0 ×8, ±2 ×4}`). -/
def T8 : Mat := msmul (3 * iGI) (X 0)

set_option maxHeartbeats 0 in
theorem unification_traces :
    mtrace (mmul T12 T12) = 288 ∧ mtrace (mmul Y12 Y12) = 480 ∧ mtrace (mmul Q12 Q12) = 768 ∧
      mtrace (mmul T12 Y12) = 0 ∧ mtrace (mmul T8 T8) = 288 := by decide +kernel

/-- `sin²θ_W = 3/8`: `3·tr Q² = 8·tr T₃²`. -/
theorem weinberg_angle : 3 * mtrace (mmul Q12 Q12) = 8 * mtrace (mmul T12 T12) := by
  rw [unification_traces.1, unification_traces.2.2.1]; rfl

/-- `tr Y² / tr T₃² = 5/3`: `3·tr Y² = 5·tr T₃²`. -/
theorem hypercharge_normalization : 3 * mtrace (mmul Y12 Y12) = 5 * mtrace (mmul T12 T12) := by
  rw [unification_traces.1, unification_traces.2.1]; rfl

/-- equal Dynkin index of the 16 under colour and weak isospin: `g₃ = g₂` at unification. -/
theorem colour_weak_equal_index : mtrace (mmul T8 T8) = mtrace (mmul T12 T12) := by
  rw [unification_traces.1, unification_traces.2.2.2.2]

set_option maxHeartbeats 0 in
theorem T8_spectrum :
    prodShifts T8 [0, 6, -6] = mzero ∧ mtrace (prodShifts T8 [6, -6]) = 8 * (-36) ∧
      mtrace (prodShifts T8 [0, -6]) = 4 * 72 ∧ mtrace (prodShifts T8 [0, 6]) = 4 * 72 := by
  decide +kernel

end Realization.Tenet.Generation.Gauge
