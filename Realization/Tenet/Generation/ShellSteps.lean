/-!
# Generation / ShellSteps — the generation steps from the cell's areas and the doubling

Core only: no imports; `Nat` and `decide`.

THE CONSTRUCTION (the record's `hn23`, read and run in `~/Desktop/sedi`, log 19644–19689):
* the cell's three spheres pass through a face centre, a vertex and the doubled cell's face centre of the cube:
  radii `½, √3/2, 1` (proved below from the cube's points; four times the squared radii are `1, 3, 4`);
* the SHARE between consecutive spheres `a < b` is the fraction of the outer sphere's area between them:
  `(r_b² − r_a²)/r_out²` = `½, ¼`;
* the SLICE: the part of sphere `t` inside the slab `|z| ≤ r_core`. By Archimedes' zone theorem (the area of a sphere
  between two parallel planes is `2π·r` times their distance) it is `4π·r_t·r_core`, so its ratio to the outer
  sphere's slice is `r_t/r_out` (`½, √3/2, 1`), the `4π·r_core` cancelling;
* the STEP between generations on spheres `a < b`: `16ⁿ · (slice ratio of sphere t) / (share of a, b)`, with `16` the
  cell's hold on the clock per doubling (the record's G17.4) and `n` the number of doublings.
  Down quarks and leptons: one doubling, `t = b` (the next sphere): steps `16√3`, `64`.
  Up quarks: two doublings, `t` = the core: steps `256`, `512`.
* THE SPECIES ASSIGNMENT (one doubling and the next sphere for d, e; two doublings and the core for u) is `hn23`'s rule
  "B·S ≠ 0 for d, e; = 0 for u". The record's T102 (log 19389) found that zero on the up channel to be charge
  conservation, the species sign giving the up channel `+1`; what else fixes the up quarks' two doublings is the one
  point the record holds open on this construction.
* the quark–lepton split of each down-type step is the tower's two channels (the record's F14, `1/3` and `3` with
  `b = τ`): down `2·Λ₃₂, Λ₂₁/3`, lepton `(2/3)·Λ₃₂, 3·Λ₂₁`.

Irrational steps are handled through their squares: every statement is about natural numbers, every division exact.
Measured beside (not proved here): `√((m_b/m_s)(m_τ/m_μ)) = 29.256`, `√((m_s/m_d)(m_μ/m_e)) = 64.764`; `t/c ≈ 271`,
`c/u ≈ 504`; `b/s ≈ 53.4`, `s/d ≈ 19.9`; `τ/μ ≈ 17.0`, `μ/e ≈ 207`.
-/

namespace Realization.Tenet.Generation.ShellSteps

/-! ## The cell's three spheres, from the cube -/

/-- squared length of an integer vector -/
def sq3 (x y z : Nat) : Nat := x * x + y * y + z * z

/-- four times the squared radius of sphere `t` (`t = 0, 1, 2`): through the face centre `(1,0,0)`, the vertex
`(1,1,1)` and the doubled cell's face centre `(2,0,0)`, in units of the cell's half-side. -/
def R2 : Nat → Nat
  | 0 => sq3 1 0 0
  | 1 => sq3 1 1 1
  | _ => sq3 2 0 0

/-- the outer sphere's `4r²` -/
def R2out : Nat := R2 2

/-- the spheres have `4r² = 1, 3, 4`: radii `½, √3/2, 1`, areas `1 : 3 : 4`. -/
theorem spheres_from_cube : R2 0 = 1 ∧ R2 1 = 3 ∧ R2 2 = 4 ∧ R2out = 4 := by decide

/-! ## Shares and slices -/

/-- the share between spheres `a < b`, as a fraction `num/den` of the outer sphere's area: `(R2 b − R2 a)/R2out`. -/
def shareNum (a b : Nat) : Nat := R2 b - R2 a

/-- the slice ratio of sphere `t` squared, `(r_t/r_out)² = R2 t/R2out` (Archimedes' zone `4π·r·r_core`, its
`4π·r_core` cancelling). -/
def sliceSqNum (t : Nat) : Nat := R2 t

/-- the shares are `½` and `¼`: `2/4` and `1/4`. -/
theorem shares : shareNum 0 1 * 2 = R2out ∧ shareNum 1 2 * 4 = R2out := by decide

/-- the slice ratios squared are `¼, ¾, 1`. -/
theorem slices : sliceSqNum 0 * 4 = R2out ∧ sliceSqNum 1 * 4 = 3 * R2out ∧ sliceSqNum 2 = R2out := by decide

/-! ## The step: `16ⁿ · slice / share`, squared -/

/-- the squared step between spheres `a < b` with `n` doublings and the slice of sphere `t`:
`(16ⁿ · (r_t/r_out) / ((r_b² − r_a²)/r_out²))² = 256ⁿ · (R2 t/R2out) · (R2out/(R2 b − R2 a))²`. -/
def stepSq (n t a b : Nat) : Nat :=
  256 ^ n * sliceSqNum t * R2out / ((shareNum a b) * (shareNum a b))

/-- down quarks and leptons, one doubling, the next sphere: `Λ₃₂² = 768 = (16√3)²`, `Λ₂₁² = 4096 = 64²`; the
divisions exact. -/
theorem down_lepton_steps :
    stepSq 1 1 0 1 = 768 ∧ stepSq 1 2 1 2 = 4096 ∧
    256 * sliceSqNum 1 * R2out = 768 * (shareNum 0 1 * shareNum 0 1) ∧
    256 * sliceSqNum 2 * R2out = 4096 * (shareNum 1 2 * shareNum 1 2) := by decide

/-- up quarks, two doublings, the core's slice: `256² = 65536` and `512² = 262144`; the divisions exact. -/
theorem up_steps :
    stepSq 2 0 0 1 = 256 * 256 ∧ stepSq 2 0 1 2 = 512 * 512 ∧
    256 ^ 2 * sliceSqNum 0 * R2out = (256 * 256) * (shareNum 0 1 * shareNum 0 1) ∧
    256 ^ 2 * sliceSqNum 0 * R2out = (512 * 512) * (shareNum 1 2 * shareNum 1 2) := by decide

/-- the doubling is what separates the species: with one doubling and the core's slice the up steps would be
`(16, 32)²`, with two doublings and the next sphere the down-type ones `(256√3, 1024)²` — not the steps above. -/
theorem doubling_separates :
    stepSq 1 0 0 1 = 256 ∧ stepSq 1 0 1 2 = 1024 ∧ stepSq 2 1 0 1 = 196608 ∧ stepSq 2 2 1 2 = 1048576 := by decide

/-! ## The generations' labels, from their indices -/

/-- the rung a block of the 256 is born on: one more than the position of the highest bit of `64g`. -/
def birthRung (g : Nat) : Nat := if 64 * g < 128 then 7 else 8

/-- the doubling units a block holds: the bits of `g`, that is of `ℓ₇ = e₆₄` and `ℓ₈ = e₁₂₈` in `64g`. -/
def units (g : Nat) : Nat := g % 2 + g / 2 % 2

/-- `B₁` is born on rung 7 holding one unit, `B₂` on rung 8 holding one, `B₃` on rung 8 holding two. -/
theorem labels :
    (birthRung 1, units 1) = (7, 1) ∧ (birthRung 2, units 2) = (8, 1) ∧ (birthRung 3, units 3) = (8, 2) := by
  decide

/-- ordered by rung, then units: `B₁ < B₂ < B₃`; on the spheres from the core outward (`hn72`'s placement). -/
def labelLt (g h : Nat) : Bool :=
  birthRung g < birthRung h || (birthRung g == birthRung h && units g < units h)

theorem labels_ordered : labelLt 1 2 = true ∧ labelLt 2 3 = true ∧ labelLt 1 3 = true ∧
    labelLt 2 1 = false ∧ labelLt 3 2 = false := by decide

/-! ## The quark–lepton split -/

/-- the split by the tower's two channels: down `(2·Λ₃₂)² = 4·Λ₃₂² = 3072` (55.43) and `Λ₂₁/3 = 64/3` (21.33);
lepton `((2/3)·Λ₃₂)² = 3072/9` (18.48) and `3·Λ₂₁ = 192`; here `Λ₂₁ = 64`, its square `Λ₂₁²` above. -/
theorem split_steps : 4 * stepSq 1 1 0 1 = 3072 ∧ 64 * 64 = stepSq 1 2 1 2 ∧ 3 * 64 = 192 := by decide

end Realization.Tenet.Generation.ShellSteps
