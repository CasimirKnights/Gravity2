import Realization.Tenet.Generation.Gauge.Yukawa
import Realization.Tenet.Generation.Gauge.Unification

/-!
# Gauge / Masses — the mass relations the Yukawa forces: `y_d = y_e`, `y_u = y_ν`

Species projectors are Lagrange polynomials in the commuting `Cas`, `T12`, `Y12` (integer-scaled:
`P̃_s = λ_s · P_s`).  For the neutral Higgs components `B_d = C(L_7 + iL_8)` and `B_u = C(L_7 − iL_8)`
the squared coupling between species `a, b` is `tr(P_aᵀ B P_b B†)`, and
* `B_d` couples only `(e_L, e^c)` and `(d_L, d^c)`, with `tr = 4` and `12 = 3·4` (three colours),
* `B_u` couples only `(ν_L, ν_R)` and `(u_L, u^c)`, with `4` and `12`.
So at the unification point `y_d = y_e` (`m_b = m_τ`) and `y_u = y_ν` (`m_t = m_ν^Dirac`) — the
so(10) relations — and nothing else couples (`charge_conservation`).  The absolute values need the
vacuum expectation value and the running, which are not in the algebra and are not claimed.
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

def PC (c : ℤ) : Mat := if c = 0 then shift Cas 64 else Cas
def PT (t : ℤ) : Mat := prodShifts T12 (([0, 6, -6] : List ℤ).filter (· ≠ t))
def PY (y : ℤ) : Mat := prodShifts Y12 (([0, -8, 2, -6, 12, 4] : List ℤ).filter (· ≠ y))
/-- the integer-scaled species projector `P̃ = PC · PT · PY`. -/
def Pt (c t y : ℤ) : Mat := mmul (mmul (PC c) (PT t)) (PY y)

def P_eL : Mat := Pt 0 (-6) (-6)
def P_ec : Mat := Pt 0 0 12
def P_dL : Mat := Pt 64 (-6) 2
def P_dc : Mat := Pt 64 0 4
def P_nuL : Mat := Pt 0 6 (-6)
def P_nuR : Mat := Pt 0 0 0
def P_uL : Mat := Pt 64 6 2
def P_uc : Mat := Pt 64 0 (-8)

-- the scaling factors `λ_s = ∏(eigenvalue differences)`; `tr P̃_s = λ_s · dim`.
set_option maxHeartbeats 0 in
theorem projector_dims :
    mtrace P_eL = -79626240 * 1 ∧ mtrace P_ec = 796262400 * 1 ∧
      mtrace P_dL = 14745600 * 3 ∧ mtrace P_dc = 17694720 * 3 ∧
        mtrace P_nuL = -79626240 * 1 ∧ mtrace P_nuR = -10616832 * 1 ∧
          mtrace P_uL = 14745600 * 3 ∧ mtrace P_uc = 88473600 * 3 := by decide +kernel

def conjGI (z : GI) : GI := ⟨z.re, -z.im⟩
def mdag (A : Mat) : Mat := transpose (A.map fun row => row.map conjGI)
/-- the neutral Higgs components. -/
def Bd : Mat := mmul Cmat (madd (Lmat 7) (msmul iGI (Lmat 8)))
def Bu : Mat := mmul Cmat (madd (Lmat 7) (msmul (-iGI) (Lmat 8)))
/-- `tr(P̃_aᵀ B P̃_b B†)` = `λ_a λ_b · |y_ab|²`. -/
def coup (Pa Pb Bh : Mat) : GI := mtrace (mmul (mmul (mmul (transpose Pa) Bh) Pb) (mdag Bh))

set_option maxHeartbeats 0 in
theorem yukawa_down :
    coup P_eL P_ec Bd = -253613523861504000 ∧ coup P_dL P_dc Bd = 3131031158784000 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem yukawa_up :
    coup P_nuL P_nuR Bu = 3381513651486720 ∧ coup P_uL P_uc Bu = 15655155793920000 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem charge_conservation :
    coup P_nuL P_nuR Bd = 0 ∧ coup P_uL P_uc Bd = 0 ∧ coup P_eL P_nuR Bd = 0 ∧ coup P_uL P_dc Bd = 0 ∧
      coup P_eL P_ec Bu = 0 ∧ coup P_dL P_dc Bu = 0 ∧ coup P_nuL P_ec Bu = 0 ∧ coup P_dL P_uc Bu = 0 := by
  decide +kernel

/-- A closed identity between integer numerals (the values of `yukawa_down` and `projector_dims` typed in): no
coupling, projector or Higgs matrix occurs in it, and it would hold whatever the matrices were (audit 2026-12-16, row
P24). The relation `y_d = y_e` stated on `coup` itself, with the normalization `P̃ P̃ = λ P̃` proved, is
`yukawa_down_normalized`. -/
theorem mass_relation_down :
    (3131031158784000 : ℤ) * ((-79626240) * 796262400) = 3 * (-253613523861504000) * (14745600 * 17694720) := by
  norm_num

/-- A closed identity between integer numerals, as `mass_relation_down` (row P25). The relation `y_u = y_ν` on `coup`
is `yukawa_up_normalized`. -/
theorem mass_relation_up :
    (15655155793920000 : ℤ) * ((-79626240) * (-10616832)) = 3 * 3381513651486720 * (14745600 * 88473600) := by
  norm_num

/-! ## The normalization and the mass relations on the couplings (audit 2026-12-16, draft D8; rows P22–P25)

`lamOf c t y` is the product of eigenvalue differences that scales `Pt c t y`, computed from the three spectra
(`Cas ∈ {0, 64}` by `cas_spectrum`, `T12 ∈ {0, ±6}`, `Y12 ∈ {0, −8, 2, −6, 12, 4}` by `Y_spectrum`), not typed. The
species projectors satisfy `P̃ P̃ = λ P̃`, so `P = P̃ / λ` is idempotent, its rank is `tr P̃ / λ`, and the squared
coupling per state of the species pair `(a, b)` is `coup(a, b) / (λ_a λ_b · rank_a)`. -/

/-- the scale of the species projector `Pt c t y`: `(∓64) · ∏_{u ≠ t}(t − u) · ∏_{u ≠ y}(y − u)`. -/
def lamOf (c t y : ℤ) : ℤ :=
  (if c = 0 then -64 else 64) * ((([0, 6, -6] : List ℤ).filter (· ≠ t)).map (t - ·)).prod *
    ((([0, -8, 2, -6, 12, 4] : List ℤ).filter (· ≠ y)).map (y - ·)).prod

/-- the scales of the eight species are the numbers `projector_dims` divides by. -/
theorem lamOf_values :
    lamOf 0 (-6) (-6) = -79626240 ∧ lamOf 0 0 12 = 796262400 ∧ lamOf 64 (-6) 2 = 14745600 ∧
      lamOf 64 0 4 = 17694720 ∧ lamOf 0 6 (-6) = -79626240 ∧ lamOf 0 0 0 = -10616832 ∧
      lamOf 64 6 2 = 14745600 ∧ lamOf 64 0 (-8) = 88473600 := by
  decide

set_option maxHeartbeats 0 in
/-- the four lepton projectors are scaled idempotents, `P̃ P̃ = λ P̃` with `λ = lamOf` of their eigenvalues. -/
theorem species_idempotent_leptons :
    mmul P_eL P_eL = msmul ((lamOf 0 (-6) (-6) : ℤ) : GI) P_eL ∧
      mmul P_ec P_ec = msmul ((lamOf 0 0 12 : ℤ) : GI) P_ec ∧
      mmul P_nuL P_nuL = msmul ((lamOf 0 6 (-6) : ℤ) : GI) P_nuL ∧
      mmul P_nuR P_nuR = msmul ((lamOf 0 0 0 : ℤ) : GI) P_nuR := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the four quark projectors are scaled idempotents, `P̃ P̃ = λ P̃` with `λ = lamOf` of their eigenvalues. -/
theorem species_idempotent_quarks :
    mmul P_dL P_dL = msmul ((lamOf 64 (-6) 2 : ℤ) : GI) P_dL ∧
      mmul P_dc P_dc = msmul ((lamOf 64 0 4 : ℤ) : GI) P_dc ∧
      mmul P_uL P_uL = msmul ((lamOf 64 6 2 : ℤ) : GI) P_uL ∧
      mmul P_uc P_uc = msmul ((lamOf 64 0 (-8) : ℤ) : GI) P_uc := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the eight species resolve the identity: `Σ_s (L / λ_s) P̃_s = L · 1` with `L = 796262400`, so the eight joint
eigenspaces of `(Cas, T12, Y12)` fill ℂ ⊗ 𝕊 (their ranks 1, 1, 3, 3, 1, 1, 3, 3 are `projector_dims`). -/
theorem species_complete :
    madd (madd (madd (msmul (-10) P_eL) P_ec) (madd (msmul 54 P_dL) (msmul 45 P_dc)))
        (madd (madd (msmul (-10) P_nuL) (msmul (-75) P_nuR)) (madd (msmul 54 P_uL) (msmul 9 P_uc))) =
      msmul 796262400 mI := by
  decide +kernel

/-- **`y_d = y_e` on the couplings themselves.** The squared coupling per state, `coup(a, b) / (λ_a λ_b · rank_a)`
with `rank_a = tr P̃_a / λ_a`, is the same for (d_L, d^c) and (e_L, e^c) under the neutral Higgs `B_d`; cross-multiplied:
`coup(d_L, d^c) · λ_(e^c) · tr P̃_(e_L) = coup(e_L, e^c) · λ_(d^c) · tr P̃_(d_L)`. The lepton coupling is not zero, so this
is not `0 = 0`. -/
theorem yukawa_down_normalized :
    coup P_dL P_dc Bd * (((lamOf 0 0 12 : ℤ) : GI) * mtrace P_eL) =
        coup P_eL P_ec Bd * (((lamOf 64 0 4 : ℤ) : GI) * mtrace P_dL) ∧
      coup P_eL P_ec Bd ≠ 0 := by
  rw [yukawa_down.1, yukawa_down.2, projector_dims.1, projector_dims.2.2.1]
  decide +kernel

/-- **`y_u = y_ν` on the couplings themselves**, as `yukawa_down_normalized` for (u_L, u^c) and (ν_L, ν_R) under
`B_u`: `coup(u_L, u^c) · λ_(ν_R) · tr P̃_(ν_L) = coup(ν_L, ν_R) · λ_(u^c) · tr P̃_(u_L)`, the neutrino coupling not zero. -/
theorem yukawa_up_normalized :
    coup P_uL P_uc Bu * (((lamOf 0 0 0 : ℤ) : GI) * mtrace P_nuL) =
        coup P_nuL P_nuR Bu * (((lamOf 64 0 (-8) : ℤ) : GI) * mtrace P_uL) ∧
      coup P_nuL P_nuR Bu ≠ 0 := by
  rw [yukawa_up.1, yukawa_up.2, projector_dims.2.2.2.2.1, projector_dims.2.2.2.2.2.2.1]
  decide +kernel

/-- non-vacuity: under the other Higgs component the same cross-multiplied relation would read `0 = 0`, because `B_u`
does not couple the down sector (`charge_conservation`); the `≠ 0` conjuncts above are what rule that reading out. -/
theorem down_sector_dark_under_Bu : coup P_dL P_dc Bu = 0 ∧ coup P_eL P_ec Bu = 0 :=
  ⟨charge_conservation.2.2.2.2.2.1, charge_conservation.2.2.2.2.1⟩

/-! ## One generation read from the operators, and the box reading against them (audit 2026-12-16, draft D5; rows
P17, P18, T6, T13)

* `Cas_diagonal`: the colour Casimir is diagonal on the basis `e_i`: 0 on `e₀, e₇, e₈, e₁₅`, 64 on the other twelve.
* `basis_not_eigen`: `T12` and `Y12` have zero diagonal and kill no `e_i`, so no `e_i` is an eigenvector of either: no
  basis unit carries a definite `T₃` or `Y` (each operator sends `e_i` into the span of `e_(i⊕7), e_(i⊕8), e_(i⊕15)`).
* `eigData`, `eig_joint`, `eig_orthogonal`: sixteen vectors with entries in `{0, ±1, ±i}`, each on one coset
  `{m, m⊕7, m⊕8, m⊕15}`, are joint eigenvectors of `(Cas, T12, Y12)` and pairwise orthogonal (`V V† = 4·1`): a basis of
  ℂ ⊗ 𝕊 on which the product-built operators read one generation.
* `eig_species_counts`: their eigenvalue triples are the box reading's triples with the same multiplicity, species by
  species: the box table and the operators AGREE AS MULTISETS.
* `box_colour_vs_casimir`, `box_projection_vanishes`: they DISAGREE STATE BY STATE. On the colour class the box reading
  calls `e₈` and `e₁₅` triplets and `e₁₁`, `e₁₂` singlets, the Casimir the reverse; for exactly those four states the
  component of `e_i` in the eigenspace its box label names is zero. -/

/-- the colour Casimir's value on `e_r`: 0 on the subgroup `{0, 7, 8, 15}`, 64 elsewhere. -/
def casDiag (r : ℕ) : ℤ := if r = 0 ∨ r = 7 ∨ r = 8 ∨ r = 15 then 0 else 64

set_option maxHeartbeats 0 in
/-- the colour Casimir is the diagonal matrix `casDiag`: every `e_i` has a definite colour class. -/
theorem Cas_diagonal :
    Cas = (List.range 16).map fun r => (List.range 16).map fun c => if r = c then ((casDiag r : ℤ) : GI) else 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- `T12` and `Y12` have zero diagonal and send no `e_i` to zero, so no `e_i` is an eigenvector of `T12` or of `Y12`. -/
theorem basis_not_eigen :
    ((List.range 16).all fun r => decide (entry T12 r r = 0 ∧ entry Y12 r r = 0)) = true ∧
      ((List.range 16).all fun r =>
        decide (mcol T12 r ≠ List.replicate 16 0 ∧ mcol Y12 r ≠ List.replicate 16 0)) = true := by
  decide +kernel

/-- the joint eigenbasis: `(m, [c₀, c₇, c₈, c₁₅], Cas, T12, Y12)` stands for the vector
`c₀ e_m + c₇ e_(m⊕7) + c₈ e_(m⊕8) + c₁₅ e_(m⊕15)` and its three eigenvalues (transcribed by
`python_algos/sedenion_sm/audit_algebra_repairs_mirror.py`, T179, from gcd-reduced columns of the species projectors). -/
def eigData : List (ℕ × List GI × ℤ × ℤ × ℤ) :=
  [(0, [⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩], 0, -6, -6),
   (0, [⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 0, 0, 12),
   (1, [⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩], 64, -6, 2),
   (2, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 64, -6, 2),
   (3, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 64, -6, 2),
   (1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], 64, 0, 4),
   (2, [⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩], 64, 0, 4),
   (3, [⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩], 64, 0, 4),
   (0, [⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩], 0, 6, -6),
   (0, [⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 0, 0, 0),
   (1, [⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩], 64, 6, 2),
   (2, [⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], 64, 6, 2),
   (3, [⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], 64, 6, 2),
   (1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 64, 0, -8),
   (2, [⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩], 64, 0, -8),
   (3, [⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩], 64, 0, -8)]

/-- the vector `c₀ e_m + c₁ e_(m⊕7) + c₂ e_(m⊕8) + c₃ e_(m⊕15)`. -/
def eigVec (m : ℕ) (c : List GI) : List GI :=
  (List.range 16).map fun r =>
    if r = m then c.getD 0 0 else if r = m ^^^ 7 then c.getD 1 0 else if r = m ^^^ 8 then c.getD 2 0
    else if r = m ^^^ 15 then c.getD 3 0 else 0

/-- matrix times vector. -/
def mvec (A : Mat) (v : List GI) : List GI := A.map fun row => dot row v

/-- the sixteen eigenvectors as the rows of a matrix. -/
def eigMat : Mat := eigData.map fun t => eigVec t.1 t.2.1

set_option maxHeartbeats 0 in
/-- each of the sixteen vectors is a joint eigenvector of the colour Casimir, `T12 = 12 T₃ᴸ` and `Y12 = 12 Y` with the
three eigenvalues listed beside it. -/
theorem eig_joint :
    (eigData.all fun t =>
      decide (mvec Cas (eigVec t.1 t.2.1) = (eigVec t.1 t.2.1).map (((t.2.2.1 : ℤ) : GI) * ·) ∧
        mvec T12 (eigVec t.1 t.2.1) = (eigVec t.1 t.2.1).map (((t.2.2.2.1 : ℤ) : GI) * ·) ∧
        mvec Y12 (eigVec t.1 t.2.1) = (eigVec t.1 t.2.1).map (((t.2.2.2.2 : ℤ) : GI) * ·))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the sixteen eigenvectors are pairwise orthogonal, each of squared length 4: `V V† = 4·1`, so they are a basis. -/
theorem eig_orthogonal : mmul eigMat (mdag eigMat) = msmul 4 mI := by
  decide +kernel

/-- the box reading's quantum numbers of the state `i`, in the operators' units: (64 on a colour triplet, else 0;
`T12 = 6·2T₃` with each state's own `T₃`; `Y12 = 2·Y6`). -/
def boxTriple (i : Fin 16) : ℤ × ℤ × ℤ :=
  (if colorCount i = 1 ∨ colorCount i = 2 then 64 else 0, 6 * T3box2 i, 2 * Y6 i)

/-- the eight species of a generation as eigenvalue triples (Cas, T12, Y12): e_L, e^c, d_L, d^c, ν_L, ν_R, u_L, u^c. -/
def speciesTriples : List (ℤ × ℤ × ℤ) :=
  [(0, -6, -6), (0, 0, 12), (64, -6, 2), (64, 0, 4), (0, 6, -6), (0, 0, 0), (64, 6, 2), (64, 0, -8)]

/-- **One generation, from the operators, matching the box table as a multiset.** For each of the eight species, the
number of joint eigenvectors with its eigenvalues equals the number of box states with its quantum numbers; every
eigenvector and every box state is one of the eight; there are sixteen of each. -/
theorem eig_species_counts :
    (speciesTriples.all fun s =>
        (eigData.filter fun t => decide ((t.2.2.1, t.2.2.2.1, t.2.2.2.2) = s)).length ==
          (Finset.univ.filter fun i : Fin 16 => boxTriple i = s).card) = true ∧
      eigData.length = 16 ∧
      (eigData.all fun t => decide ((t.2.2.1, t.2.2.2.1, t.2.2.2.2) ∈ speciesTriples)) = true ∧
      (∀ i : Fin 16, boxTriple i ∈ speciesTriples) := by
  decide +kernel

/-- **The box reading and the Casimir disagree state by state.** The box reading's colour class differs from the
Casimir's value on `e_i` for exactly `i ∈ {8, 11, 12, 15}`. -/
theorem box_colour_vs_casimir :
    (Finset.univ.filter fun i : Fin 16 => (boxTriple i).1 ≠ casDiag i.val) = {8, 11, 12, 15} := by
  decide +kernel

/-- the species projector the box reading names for the state `i`. -/
def boxProj (i : Fin 16) : Mat := Pt (boxTriple i).1 (boxTriple i).2.1 (boxTriple i).2.2

set_option maxHeartbeats 0 in
/-- the component of `e_i` in the joint eigenspace its box label names is zero for exactly `i ∈ {8, 11, 12, 15}`; for
the other twelve states it is a nonzero joint eigenvector with the box's quantum numbers. -/
theorem box_projection_vanishes :
    ((List.finRange 16).all fun i =>
      decide ((mcol (boxProj i) i.val = List.replicate 16 0) ↔ i.val ∈ [8, 11, 12, 15])) = true := by
  decide +kernel

end Realization.Tenet.Generation.Gauge
