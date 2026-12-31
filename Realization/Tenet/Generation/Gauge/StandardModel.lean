import Realization.Tenet.Generation.Gauge.Gluons
import Realization.Tenet.Generation.Gauge.Electroweak

/-!
# Gauge / StandardModel — `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` on ℂ ⊗ 𝕊, and the one-generation table

* the gluons commute with the weak `su(2)_L` and with `Y` (`su3_commutes_su2L`, `su3_commutes_Y`);
  together with `su3_closes`, `su2L_relations`, `su2L_commutes_Y` these are the complete structure
  relations of the 12 generators (linear independence: the Python rank computation).
* the colour Casimir commutes with `Y` and `su(2)_L`, and the colour TRIPLETS sit exactly at
  `Y ∈ {−⅔, ⅙, ⅓}` (u^c, Q, d^c), the colour SINGLETS exactly at `Y ∈ {0, −½, 1}` (ν_R, L, e^c)
  (`triplets_at`).  With `Y_multiplicities` and `doublets_at` this is the Standard-Model table:
  `Q = (3,2,⅙)`, `u^c = (3̄,1,−⅔)`, `d^c = (3̄,1,⅓)`, `L = (1,2,−½)`, `e^c = (1,1,1)`, `ν_R = (1,1,0)`.
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem su3_commutes_su2L :
    ((List.range 8).all fun k => (List.range 3).all fun b =>
      decide (mcomm (X k) (A1 b) = mzero)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem su3_commutes_Y : ((List.range 8).all fun k => decide (mcomm (X k) Y12 = mzero)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cas_commutes :
    mcomm Cas Y12 = mzero ∧ ((List.range 3).all fun b => decide (mcomm Cas (A1 b) = mzero)) = true := by
  decide +kernel

-- colour triplets exactly at `Y ∈ {−⅔, ⅙, ⅓}`; colour singlets exactly at `Y ∈ {0, −½, 1}`.
set_option maxHeartbeats 0 in
theorem triplets_at :
    mmul Cas (prodShifts Y12 [-8, 2, 4]) = mzero ∧
      mmul (shift Cas 64) (prodShifts Y12 [0, -6, 12]) = mzero := by decide +kernel

/-! ## Where the hypercharge direction comes from (audit 2026-12-16, draft D13, in part; row T3)

`Y12 = −3i·A2₀ − 2i·BLb` is a combination of two operators built from the product, `A2₀ = L₇L₈ − iΓ` (the Cartan of the
right-handed `su(2)`) and `BLb = −L₁L₆ + L₂L₅ + L₃L₄` (the `e₇` complex structure on the colour six-space, `B − L`).
What is proved here:
* `u1_pair_commutes`: both commute with all eleven generators of `su(3) ⊕ su(2)_L` and with each other.
* `singlet_u1_values`: on the colour-and-weak singlets (two states; `Ssing = (Cas − 64)(CL − 12)` is 768 times their
  projector) `BLb = 3i` and `A2₀² = −4`, so `A2₀ = ±2i` there.
* `Y12_sterile_kernel`: `Y12` kills a nonzero vector of that space (the sterile state ν_R).
The step these support, by hand and NOT in Lean: on the singlets `p·A2₀ + q·BLb` has the eigenvalues `±2ip + 3iq`, so
it kills a gauge singlet exactly when `3q = ±2p`; `Y12` (`p = −3i`, `q = −2i`) is that line with the sign `+`, the
other sign being the exchange `A2₀ ↦ −A2₀`. So the hypercharge direction is fixed, up to scale and that exchange, by
the requirement that a state neutral under the whole gauge algebra exists. The uniqueness statement over all `(p, q)`
and the leptoquark `su(5)` of the audit's draft are not written. -/

set_option maxHeartbeats 0 in
/-- the two `u(1)` operators `A2₀` and `BLb` commute with every gluon, with every weak generator, and with each other. -/
theorem u1_pair_commutes :
    ((List.range 8).all fun k => decide (mcomm (X k) A2_0 = mzero ∧ mcomm (X k) BLb = mzero)) = true ∧
      ((List.range 3).all fun b => decide (mcomm (A1 b) A2_0 = mzero ∧ mcomm (A1 b) BLb = mzero)) = true ∧
      mcomm A2_0 BLb = mzero := by
  decide +kernel

/-- 768 times the projector onto the colour-and-weak singlets: `Cas = 0` and `CL = 0`. -/
def Ssing : Mat := mmul (shift Cas 64) (shift CL 12)

set_option maxHeartbeats 0 in
/-- the singlet space is two-dimensional (`tr Ssing = 768·2`), and on it `BLb = 3i` and `A2₀² = −4`. -/
theorem singlet_u1_values :
    mtrace Ssing = 768 * 2 ∧ mmul BLb Ssing = msmul ⟨0, 3⟩ Ssing ∧
      mmul (mmul A2_0 A2_0) Ssing = msmul (-4) Ssing := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- `Y12` kills a nonzero vector of the singlet space: `Ssing (Y12 − 12)` is not zero and `Y12` annihilates it. -/
theorem Y12_sterile_kernel :
    mmul Y12 (mmul Ssing (shift Y12 12)) = mzero ∧ mmul Ssing (shift Y12 12) ≠ mzero := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- non-vacuity: neither `u(1)` alone kills a singlet: `BLb` and `A2₀` are invertible on the singlet space
(`BLb² = −9`, `A2₀² = −4` there), so the kernel of `Y12` there needs the combination. -/
theorem u1_alone_no_kernel :
    mmul (mmul BLb BLb) Ssing = msmul (-9) Ssing ∧ Ssing ≠ mzero := by
  decide +kernel

end Realization.Tenet.Generation.Gauge
