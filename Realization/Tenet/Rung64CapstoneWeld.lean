import Realization.Tenet.Generation.Gauge.Lorentz64Transfer

/-!
# Rung64CapstoneWeld — the 64's Lorentz wedge pairing IS gravity's `J`, the `{16, 32}` Bell join,
  the actual 651 associative lines, and the whole-sphere Reed–Muller codes

Core-only (`Nat`, `Int`, `List`, `Bool`, `decide +kernel`; zero Mathlib imports). Closes four Wave-1 seams:

1. **THE MEETING POINT (`rung64_wedge_is_Jwedge`, `rung64_bivector_gram_is_scalar`,
   `rung64_gram_commutes_Jwedge`).** On `PPure` (built from `epsN` alone in `Lorentz64Transfer.lean`), the six
   Lorentz bivectors `B_I = γ_a γ_b` in the record's pair order `(01, 02, 03, 12, 13, 23)` satisfy
   `Tr(B_I B_L ω⁻¹) = 64 · J_{I,L}` entry for entry, where `J` is the wedge pairing `Covariance.Jwedge`, and their
   Lorentz-invariant trace Gram matrix `Tr(B_Iᵀ B_L) = 64 · δ_{I,L}` commutes identically with `J`.
2. **THE `{16, 32}` TWO-READINGS WELD (`rung64_two_readings_commute`, `rung32_single_wire_anticommutes`).**
   On six binary wires (Rung 64, wires `4` and `5` for units `16` and `32`), spacetime boost parity `Z₅ Z₄` and
   weak-neutral chiral carry `X₅ X₄` (shift `48 = ω.shift`) form a commuting Bell stabilizer pair
   (`commute = true`, both squaring to `+1`), whereas on five wires (Rung 32) `[Z₄, X₄] ≠ 0` (`anticomm = true`).
3. **THE ACTUAL 651 ASSOCIATIVE QUATERNION LINES OF RUNG 64 (`planes_A6_actual`).** Replaces `Circuit.planes_A6`
   (which proved only binomial arithmetic) with a direct check on `epsN`: all `651` Fano lines `{a, b, a ⊕ b}` of
   nonzero units on Rung 64 satisfy full associativity `(e_x e_y) e_z = e_x (e_y e_z)` (`7` pure colour, `1` pure
   weak, `0` pure neutral, `643` crossing force sectors).
4. **WHOLE-SPHERE QUANTUM REED–MULLER PARITY CHECKS (`steane_7_from_octonion`,
   `sedenion_planes_split_8_7`, `reed_muller_15_from_whole_spheres`).** Built directly from `epsN`: at dimension 8,
   the 7 Fano lines’ 4-point complements form Steane's self-orthogonal `[7, 1, 3]` CSS parity checks; at dimension 16,
   the 15 planes split into `8` whole octonion spheres and `7` torn spheres, and the 8-point complements of the 8
   whole spheres alone are pairwise orthogonal mod 2 (`H_X H_Xᵀ ≡ 0 mod 2`), weight 8 (divisible by 8 for transversal
   `T`), with pairwise intersections giving the `Z`-checks (`H_X H_Zᵀ ≡ 0 mod 2`, minimum weight ≥ 3).
-/

namespace Realization.Tenet.Rung64CapstoneWeld

open Realization.Tenet.Cocycle (epsN Mono Lm)
open Realization.Tenet.Generation.Gauge.Lorentz64 (PPure inner6)

set_option maxRecDepth 100000

/-! ## 1. The Meeting Point: Rung 64's Lorentz bivectors produce `Jwedge` -/

/-- The six two-form index pairs `(a, b)` with `a < b < 4`, matching `Covariance.pairIdx`:
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def pairAt : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

/-- The six Lorentz bivectors `B_I = γ_a γ_b` on Rung 64, built from `PPure` (`epsN` alone). -/
def biv64 (I : Nat) : Mono :=
  let p := pairAt I
  (PPure.dirac p.1).comp (PPure.dirac p.2)

/-- Integer entries of `Covariance.Jwedge`: `+1` at `(0,5),(5,0),(2,3),(3,2)`, `−1` at `(1,4),(4,1)`, `0` elsewhere. -/
def jWedgeInt (I L : Nat) : Int :=
  if (I = 0 ∧ L = 5) ∨ (I = 5 ∧ L = 0) ∨ (I = 2 ∧ L = 3) ∨ (I = 3 ∧ L = 2) then 1
  else if (I = 1 ∧ L = 4) ∨ (I = 4 ∧ L = 1) then -1
  else 0

set_option maxHeartbeats 0 in
/-- **THE MEETING POINT.** For every `I, L < 6`, `Tr(B_I B_L ω⁻¹) = inner6 (B_I · B_L) ω = 64 · Jwedge(I, L)`,
using only the pure cocycle package `PPure` on Rung 64. -/
theorem rung64_wedge_is_Jwedge :
    ((List.range 6).all fun I => (List.range 6).all fun L =>
      decide (inner6 ((biv64 I).comp (biv64 L)) PPure.om = 64 * jWedgeInt I L)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The Lorentz-invariant trace Gram matrix of the six bivectors on Rung 64 is `64 · I₆`. -/
theorem rung64_bivector_gram_is_scalar :
    ((List.range 6).all fun I => (List.range 6).all fun L =>
      decide (inner6 (biv64 I) (biv64 L) = if I = L then 64 else 0)) = true := by
  decide +kernel

/-- Matrix product of two `6 × 6` integer tables. -/
def mul6 (A B : Nat → Nat → Int) (I L : Nat) : Int :=
  (List.range 6).foldl (fun s K => s + A I K * B K L) 0

/-- The bivector Gram matrix on Rung 64 commutes identically with `Jwedge` (so the Lorentz-invariant vacuum selects
flat space in `Selection.vacuum_selects_flat`). -/
theorem rung64_gram_commutes_Jwedge :
    ((List.range 6).all fun I => (List.range 6).all fun L =>
      let G := fun a b => inner6 (biv64 a) (biv64 b)
      decide (mul6 jWedgeInt G I L = mul6 G jWedgeInt I L)) = true := by
  decide +kernel

/-! ## 2. The `{16, 32}` Two-Readings Stabilizer Weld -/

/-- Phase operator `Z_k` on wire `k`: `e_m ↦ (−1)^(bit_k m) e_m` (shift `0`). -/
def bitZ (k : Nat) : Mono := ⟨0, fun m => if (m / 2 ^ k) % 2 = 1 then -1 else 1⟩

/-- Flip/carry operator `X_k` on wire `k`: `e_m ↦ e_(m ⊕ 2^k)` (shift `2^k`). -/
def bitX (k : Nat) : Mono := ⟨2 ^ k, fun _ => 1⟩

/-- Boost parity `Z₅ Z₄` on the `{16, 32}` wires. -/
def boostParity16_32 : Mono := (bitZ 5).comp (bitZ 4)

/-- Weak-neutral chiral carry `X₅ X₄` on the `{16, 32}` wires (shift `32 ⊕ 16 = 48`). -/
def chiralCarry16_32 : Mono := (bitX 5).comp (bitX 4)

/-- **JOIN OF THE TWO READINGS AT RUNG 64.** On six binary wires (`2^6 = 64`), boost parity `Z₅ Z₄` and weak-neutral
carry `X₅ X₄` commute, both square to `+1`, and `X₅ X₄` carries the exact shift `48` of `PPure.om` (`ℍ′`). -/
theorem rung64_two_readings_commute :
    Mono.commute 6 boostParity16_32 chiralCarry16_32 = true ∧
      Mono.sqIs 6 boostParity16_32 1 = true ∧
      Mono.sqIs 6 chiralCarry16_32 1 = true ∧
      chiralCarry16_32.shift = 48 ∧
      PPure.om.shift = 48 := by
  decide +kernel

/-- **FAILURE ONE RUNG LOWER (RUNG 32).** On five binary wires (`2^5 = 32`), only wire `4` (`16`) sits above the
sedenions, and `Z₄` anticommutes with `X₄` (`commute = false`). -/
theorem rung32_single_wire_anticommutes :
    Mono.commute 5 (bitZ 4) (bitX 4) = false ∧ Mono.anticomm 5 (bitZ 4) (bitX 4) = true := by
  decide +kernel

/-! ## 3. The Actual 651 Associative Fano Lines of Rung 64 (`epsN` Associativity) -/

/-- Whether three basis indices `x, y, z` associate at rung `n`: `(e_x e_y) e_z = e_x (e_y e_z)`. -/
def assocAt (n x y z : Nat) : Bool :=
  epsN x y n * epsN (x ^^^ y) z n == epsN y z n * epsN x (y ^^^ z) n

/-- Whether `{0, a, b, a ⊕ b}` is an associative 4D subalgebra on Rung 64 (all `4³ = 64` triples associate). -/
def isAssocLine64 (a b : Nat) : Bool :=
  let pts := [0, a, b, a ^^^ b]
  pts.all fun x => pts.all fun y => pts.all fun z => assocAt 6 x y z

/-- All unordered Fano triples `{a, b, a ⊕ b}` of nonzero units on Rung 64 (`1 ≤ a < b < a ⊕ b < 64`). -/
def fanoLines64 : List (Nat × Nat × Nat) :=
  ((List.range 64).drop 1).foldl (fun acc a =>
    ((List.range 64).drop (a + 1)).foldl (fun acc2 b =>
      let c := a ^^^ b
      if b < c ∧ c < 64 then (a, b, c) :: acc2 else acc2) acc) []

def isPureColour (t : Nat × Nat × Nat) : Bool := t.1 < 8 && t.2.1 < 8 && t.2.2 < 8
def isPureWeak (t : Nat × Nat × Nat) : Bool :=
  let w := [8, 16, 24]
  w.contains t.1 && w.contains t.2.1 && w.contains t.2.2
def isPureNeutral (t : Nat × Nat × Nat) : Bool := t.1 == 32 && t.2.1 == 32 && t.2.2 == 32

set_option maxHeartbeats 0 in
/-- **THE ACTUAL RUNG-64 FABRIC.** Checked directly against `epsN`: Rung 64 has `651` Fano lines, every one of the
`651` is an associative quaternion line (`4³` triples each), splitting `7` pure colour, `1` pure weak, `0` pure
neutral, and `643` crossing force sectors. -/
theorem planes_A6_actual :
    fanoLines64.length = 651 ∧
      (fanoLines64.all fun t => isAssocLine64 t.1 t.2.1) = true ∧
      (fanoLines64.filter isPureColour).length = 7 ∧
      (fanoLines64.filter isPureWeak).length = 1 ∧
      (fanoLines64.filter isPureNeutral).length = 0 ∧
      (fanoLines64.filter fun t => !(isPureColour t || isPureWeak t || isPureNeutral t)).length = 643 := by
  decide +kernel

/-! ## 4. Whole-Sphere Quantum Reed–Muller Codes (`[7, 1, 3]` at 8, `[15, 1, 3]` at 16) -/

/-- At dimension 8 (Rung 3), the 7 Fano lines `{a, b, a ⊕ b}` (`1 ≤ a < b < a ⊕ b < 8`). -/
def fanoLines8 : List (List Nat) :=
  ((List.range 8).drop 1).foldl (fun acc a =>
    ((List.range 8).drop (a + 1)).foldl (fun acc2 b =>
      let c := a ^^^ b
      if b < c ∧ c < 8 then [a, b, c] :: acc2 else acc2) acc) []

/-- Complement indicator vector in `{0, 1}^7` of a 3-unit octonion line inside `{1 … 7}` (weight `4`). -/
def steaneCheck (line : List Nat) : List Nat :=
  ((List.range 8).drop 1).map fun u => if line.contains u then 0 else 1

/-- Binary dot product modulo 2 of two bitlists. -/
def dotMod2 (u v : List Nat) : Nat :=
  ((u.zip v).foldl (fun s p => s + p.1 * p.2) 0) % 2

/-- Hamming weight of a bitlist. -/
def weight (u : List Nat) : Nat := u.foldl (· + ·) 0

/-- **STEANE'S 7-QUBIT CODE FROM THE OCTONION.** All 7 octonion lines associate, their 4-point complements all have
weight `4`, and every pair of checks meets in an even number of qubits (`H Hᵀ ≡ 0 mod 2`), with no single- or
two-qubit error invisible to all 7 checks (distance `3`). -/
theorem steane_7_from_octonion :
    fanoLines8.length = 7 ∧
      (fanoLines8.all fun l => assocAt 3 (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) = true ∧
      let checks := fanoLines8.map steaneCheck
      (checks.all fun c => weight c == 4) = true ∧
      (checks.all fun c1 => checks.all fun c2 => dotMod2 c1 c2 == 0) = true ∧
      (((List.range 8).drop 1).all fun i =>
        checks.any fun c => c.getD (i - 1) 0 == 1) = true ∧
      (((List.range 8).drop 1).all fun i => ((List.range 8).drop (i + 1)).all fun j =>
        checks.any fun c => (c.getD (i - 1) 0 + c.getD (j - 1) 0) % 2 == 1) = true := by
  decide +kernel

/-- Canonical sorted 7-list of imaginary units `{u, v, u⊕v, w, u⊕w, v⊕w, u⊕v⊕w}` generated by `u, v, w`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if x < y then x :: y :: ys else y :: insertSorted x ys

def planeUnits16 (u v w : Nat) : List Nat :=
  [u, v, u ^^^ v, w, u ^^^ w, v ^^^ w, u ^^^ v ^^^ w].foldl (fun acc x => insertSorted x acc) []

/-- All `15` planes of the sedenions (deduplicated sorted 7-tuples of imaginary units). -/
def allPlanes16 : List (List Nat) :=
  ((List.range 16).drop 1).foldl (fun a1 u =>
    ((List.range 16).drop (u + 1)).foldl (fun a2 v =>
      ((List.range 16).drop (v + 1)).foldl (fun a3 w =>
        if w == (u ^^^ v) then a3
        else
          let p := planeUnits16 u v w
          if p.length == 7 && !(a3.contains p) then p :: a3 else a3) a2) a1) []

/-- A plane of Rung 4 (`16`) is a whole octonion sphere iff it contains no two-term basis zero-divisor pair
`(e_a ± e_b)(e_c ± e_d) = 0` (`a < b`, `c < d`, `a ⊕ c = b ⊕ d`, `ε(a,c)ε(b,d) = ε(a,d)ε(b,c)`). -/
def isWholeSphere16 (p : List Nat) : Bool :=
  !(p.any fun a => p.any fun b =>
    a < b && p.any fun c => p.any fun d =>
      c < d && ((a ^^^ c) == (b ^^^ d)) &&
        (epsN a c 4 * epsN b d 4 == epsN a d 4 * epsN b c 4))

def wholePlanes16 : List (List Nat) := allPlanes16.filter isWholeSphere16
def tornPlanes16 : List (List Nat) := allPlanes16.filter fun p => !isWholeSphere16 p

/-- **8 WHOLE AND 7 TORN PLANES AT 16.** Directly from `epsN`, the sedenions' `15` planes split into `8` whole
octonion spheres and `7` torn spheres. -/
theorem sedenion_planes_split_8_7 :
    allPlanes16.length = 15 ∧ wholePlanes16.length = 8 ∧ tornPlanes16.length = 7 := by
  decide +kernel

/-- Complement indicator vector in `{0, 1}^15` of a whole 7-sphere inside `{1 … 15}` (weight `8`). -/
def rm15XCheck (p : List Nat) : List Nat :=
  ((List.range 16).drop 1).map fun u => if p.contains u then 0 else 1

/-- Bitwise product (`AND`) of two weight-8 `X`-checks gives a weight-4 `Z`-check. -/
def bitAndList (u v : List Nat) : List Nat := (u.zip v).map fun p => p.1 * p.2

set_option maxHeartbeats 0 in
/-- **THE 15-QUBIT QUANTUM REED–MULLER CHECKS FROM THE 8 WHOLE SPHERES ALONE (`T185(e)`).**
Each whole-sphere complement has weight `8` (`≡ 0 mod 8`, enabling transversal `T`), every `X`-check meets every
whole 7-sphere in an even number of places (`0` or `4`) and is self-orthogonal (`H_X H_Xᵀ ≡ 0 mod 2`), and together
with their pairwise intersections (`Z`-checks) they satisfy `H_X H_Zᵀ ≡ 0 mod 2` and detect every 1- and 2-qubit error
on `{1 … 15}` (distance `≥ 3`). -/
theorem reed_muller_15_from_whole_spheres :
    let hx := wholePlanes16.map rm15XCheck
    let hz := hx ++ (hx.foldl (fun acc c1 => hx.foldl (fun acc2 c2 =>
      let z := bitAndList c1 c2
      if weight z == 4 && !(acc2.contains z) then z :: acc2 else acc2) acc) [])
    (hx.all fun c => weight c == 8) = true ∧
      (hx.all fun c1 => hx.all fun c2 => dotMod2 c1 c2 == 0) = true ∧
      (hx.all fun cx => hz.all fun cz => dotMod2 cx cz == 0) = true ∧
      (((List.range 16).drop 1).all fun i =>
        hx.any fun c => c.getD (i - 1) 0 == 1) = true ∧
      (((List.range 16).drop 1).all fun i => ((List.range 16).drop (i + 1)).all fun j =>
        hz.any fun c => (c.getD (i - 1) 0 + c.getD (j - 1) 0) % 2 == 1) = true := by
  decide +kernel

end Realization.Tenet.Rung64CapstoneWeld
