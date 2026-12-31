import Realization.Tenet.Generation.Gauge.Base

/-!
# Gauge / Electroweak — `su(2)_L`, hypercharge, electric charge, all from `L_7, L_8, Γ` and the
`e_7` complex structure

Over ℤ[i] (everything scaled to integers):
* `A1 = 4·J_L`: `A1₀ = L_7L_8 + iΓ`, `A1₁ = iL_7Γ − L_8`, `A1₂ = L_7 + iL_8Γ` — an `su(2)`
  (`su2L_relations`), the left-handed one: its Casimir `CL = −ΣA1²` has spectrum `{0 ×8, 12 ×8}`
  (`cl_spectrum`), eight doublet states.
* `A2₀ = L_7L_8 − iΓ` is the Cartan of the commuting right-handed `su(2)`.
* `BLb = −L_1L_6 + L_2L_5 + L_3L_4` is the `e_7` complex structure on the colour 6-space;
  `(B−L) = −i·BLb/3`.
* `Y12 = 12·Y = −3i·A2₀ − 2i·BLb`, i.e. `Y = −T₃ᴿ + (B−L)/2`.  `Y12` has spectrum
  `{0, −8 ×3, 2 ×6, −6 ×2, 12, 4 ×3}` = `12·{0, −⅔, ⅙, −½, 1, ⅓}` with the generation's
  multiplicities (`Y_spectrum`, `Y_multiplicities`), and `tr Y = tr Y³ = 0` (`Y_anomaly_free`).
* `Q12 = Y12 + 3i·A1₀ = 12·(T₃ᴸ + Y)`: spectrum `12·{−1, −⅔ ×3, −⅓ ×3, 0 ×2, ⅓ ×3, ⅔ ×3, 1}`
  (`Q_spectrum`, `Q_multiplicities`).
* the doublets sit exactly at `Y ∈ {⅙, −½}` (`doublets_at`).
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

def A1 : ℕ → Mat
  | 0 => madd (biv 7 8) (msmul iGI Gam)
  | 1 => madd (msmul iGI (mmul (Lmat 7) Gam)) (msmul (-1) (Lmat 8))
  | _ => madd (Lmat 7) (msmul iGI (mmul (Lmat 8) Gam))

def A2_0 : Mat := madd (biv 7 8) (msmul (-iGI) Gam)
def BLb : Mat := madd (madd (msmul (-1) (biv 1 6)) (biv 2 5)) (biv 3 4)
/-- `12·Y`. -/
def Y12 : Mat := madd (msmul (-3 * iGI) A2_0) (msmul (-2 * iGI) BLb)
/-- `12·Q = 12·(T₃ᴸ + Y)`. -/
def Q12 : Mat := madd Y12 (msmul (3 * iGI) (A1 0))
/-- `16·C₂(su(2)_L) = −(A1₀² + A1₁² + A1₂²)`. -/
def CL : Mat := msmul (-1) (madd (madd (mmul (A1 0) (A1 0)) (mmul (A1 1) (A1 1))) (mmul (A1 2) (A1 2)))

def shift (M : Mat) (v : ℤ) : Mat := msub M (msmul (v : GI) mI)
def prodShifts (M : Mat) (vs : List ℤ) : Mat := vs.foldl (fun acc v => mmul acc (shift M v)) mI

set_option maxHeartbeats 0 in
theorem su2L_relations :
    mcomm (A1 0) (A1 1) = msmul 4 (A1 2) ∧ mcomm (A1 1) (A1 2) = msmul 4 (A1 0) ∧
      mcomm (A1 2) (A1 0) = msmul 4 (A1 1) := by decide +kernel

set_option maxHeartbeats 0 in
theorem su2L_commutes_Y : ((List.range 3).all fun b => decide (mcomm (A1 b) Y12 = mzero)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem Y_anomaly_free : mtrace Y12 = 0 ∧ mtrace (mmul Y12 (mmul Y12 Y12)) = 0 := by decide +kernel

-- `∏ (Y12 − 12y) = 0` over the six hypercharges of a generation.
set_option maxHeartbeats 0 in
theorem Y_spectrum : prodShifts Y12 [0, -8, 2, -6, 12, 4] = mzero := by decide +kernel

-- the multiplicities, by projector traces: `tr ∏_{u≠v}(Y12 − u) = m_v · ∏_{u≠v}(v − u)`.
set_option maxHeartbeats 0 in
theorem Y_multiplicities :
    mtrace (prodShifts Y12 [-8, 2, -6, 12, 4]) = 1 * (-4608) ∧     -- Y = 0    : ν_R
    mtrace (prodShifts Y12 [0, 2, -6, 12, 4]) = 3 * (-38400) ∧     -- Y = −⅔   : u^c ×3
    mtrace (prodShifts Y12 [0, -8, -6, 12, 4]) = 6 * 3200 ∧        -- Y = ⅙    : Q ×6
    mtrace (prodShifts Y12 [0, -8, 2, 12, 4]) = 2 * 17280 ∧        -- Y = −½   : L ×2
    mtrace (prodShifts Y12 [0, -8, 2, -6, 4]) = 1 * 345600 ∧       -- Y = 1    : e^c
    mtrace (prodShifts Y12 [0, -8, 2, -6, 12]) = 3 * (-7680) := by -- Y = ⅓    : d^c ×3
  decide +kernel

set_option maxHeartbeats 0 in
theorem Q_spectrum : prodShifts Q12 [-12, -8, -4, 0, 4, 8, 12] = mzero := by decide +kernel

set_option maxHeartbeats 0 in
theorem Q_multiplicities :
    mtrace (prodShifts Q12 [-8, -4, 0, 4, 8, 12]) = 1 * 2949120 ∧      -- Q = −1  : e
    mtrace (prodShifts Q12 [-12, -4, 0, 4, 8, 12]) = 3 * (-491520) ∧   -- Q = −⅔  : u^c
    mtrace (prodShifts Q12 [-12, -8, 0, 4, 8, 12]) = 3 * 196608 ∧      -- Q = −⅓  : d
    mtrace (prodShifts Q12 [-12, -8, -4, 4, 8, 12]) = 2 * (-147456) ∧  -- Q = 0   : ν, ν_R
    mtrace (prodShifts Q12 [-12, -8, -4, 0, 8, 12]) = 3 * 196608 ∧     -- Q = ⅓   : d^c
    mtrace (prodShifts Q12 [-12, -8, -4, 0, 4, 12]) = 3 * (-491520) ∧  -- Q = ⅔   : u
    mtrace (prodShifts Q12 [-12, -8, -4, 0, 4, 8]) = 1 * 2949120 := by -- Q = 1   : e^c
  decide +kernel

/-! ### the box tables against the product's spectra (audit 2026-12-16, drafts D5 and D10; rows P17, K2)

The box reading (`Hypercharge.Y6`, `Forces.Q6box`) and the product-built operators agree as MULTISETS: for every value,
the number of box states carrying it equals the multiplicity the operator has there, read off its projector trace
`tr ∏_{u ≠ v}(M − u) = m_v · ∏_{u ≠ v}(v − u)`. They do not agree state by state: `Y12` and `Q12` have zero diagonal
in the basis `e_i` (`Masses.basis_not_eigen`), so no `e_i` carries a definite hypercharge or charge; the joint
eigenbasis of the operators and its comparison with the box labels are in `Masses.lean`. -/

/-- the hypercharges of a generation, ×12. -/
def hyperValues : List ℤ := [0, -8, 2, -6, 12, 4]
/-- the electric charges of a generation, ×12. -/
def chargeValues : List ℤ := [-12, -8, -4, 0, 4, 8, 12]

set_option maxHeartbeats 0 in
/-- the hypercharge table of the box reading is the spectrum of the product-built `Y12`: for each hypercharge `v`
(×12), the number of box states with `2·Y6 = v` is the multiplicity of `v` in `Y12`, read off its projector trace. -/
theorem hypercharges_box_eq_operator :
    (hyperValues.all fun v =>
      decide (mtrace (prodShifts Y12 (hyperValues.filter (· ≠ v))) =
        (((Finset.univ.filter fun i : Fin 16 => 2 * Y6 i = v).card : ℤ) : GI) *
          ((((hyperValues.filter (· ≠ v)).map (v - ·)).prod : ℤ) : GI))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the charge table of the box reading, each state with its own `T₃` (`Forces.Q6box`), is the spectrum of the
product-built `Q12 = 12(T₃ᴸ + Y)`: for each charge `v` (×12), the number of box states with `2·Q6box = v` is the
multiplicity of `v` in `Q12`. The upper-member table `Forces.Q6` fails this (`upper_member_fails_operator`). -/
theorem charges_box_eq_operator :
    (chargeValues.all fun v =>
      decide (mtrace (prodShifts Q12 (chargeValues.filter (· ≠ v))) =
        (((Finset.univ.filter fun i : Fin 16 => 2 * Q6box i = v).card : ℤ) : GI) *
          ((((chargeValues.filter (· ≠ v)).map (v - ·)).prod : ℤ) : GI))) = true := by
  decide +kernel

/-- non-vacuity: the multiplicity test is not automatic — the upper-member charges `Forces.Q6` (every doublet state
given its upper member's charge) put 6 states at `12Q = 8` (⅔), where `Q12` has 3. -/
theorem upper_member_fails_operator :
    (Finset.univ.filter fun i : Fin 16 => 2 * Q6 i = 8).card = 6 ∧
      (Finset.univ.filter fun i : Fin 16 => 2 * Q6box i = 8).card = 3 := by
  decide

set_option maxHeartbeats 0 in
theorem cl_spectrum : mmul CL (shift CL 12) = mzero ∧ mtrace CL = 96 := by decide +kernel

-- doublets exactly at `Y ∈ {⅙, −½}`; singlets exactly at `Y ∈ {0, −⅔, 1, ⅓}`.
set_option maxHeartbeats 0 in
theorem doublets_at :
    mmul CL (prodShifts Y12 [2, -6]) = mzero ∧
      mmul (shift CL 12) (prodShifts Y12 [0, -8, 12, 4]) = mzero := by decide +kernel

end Realization.Tenet.Generation.Gauge
