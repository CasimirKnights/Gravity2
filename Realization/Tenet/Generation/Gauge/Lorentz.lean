import Realization.Tenet.Cocycle

/-!
# Gauge / Lorentz — the Lorentz algebra as a configuration of the XOR tables

Every left multiplication by a basis unit is a MONOMIAL operator `e_m ↦ ε(a,m) e_{a⊕m}`: an XOR
shift with a cocycle sign.  Products of monomials are monomials, so Clifford relations, squares,
commutation and quaternion relations among them are identities of sign functions on the index
set, decided here without any matrix arithmetic.

* dim 16 (𝕊): the colour Clifford algebra `Cl(6) = ⟨L_1..L_6⟩` has, inside `Cl(8)`, the commutant
  `⟨Γ₆L_7, Γ₆L_8, L_7L_8⟩` (`Γ₆ = L_1⋯L_6`, which COMMUTES with `L_7, L_8`: six anticommutations).
  `Γ₆L_7` and `Γ₆L_8` square to +1 and anticommute, `L_7L_8` squares to −1: the SPLIT quaternions
  `Cl(2,0) ≅ M₂(ℝ)`, commuting with all of `L_1..L_6` (`H6_split`, `H6_commutes_colour`).
  Complexified, `M₂(ℝ)⊗ℂ = M₂(ℂ) ⊃ sl(2,ℂ) = so(1,3)`: Lorentz on a Weyl index with the 8-dim colour
  Clifford module as internal space — `16 = 2 ⊗ 8`, half a generation (Furey's ℂ⊗ℍ⊗𝕆 inside 𝕊).
* dim 64 (𝔸₆): `L_1..L_8, L_16, L_32` are ten anticommuting square-roots of −1 (`clifford10`:
  `Cl(0,10)`), `Γ = L_1⋯L_8` squares to 1 and COMMUTES with `L_16, L_32` (eight anticommutations),
  and `ℍ₆₄ = ⟨ΓL_16, ΓL_32, L_16L_32⟩` is a quaternion algebra commuting with the entire internal
  `Cl(8)` (`H64_quaternion`, `H64_commutes_Cl8`).  Its imaginary units are the Lorentz ROTATIONS
  `T_i` on a Weyl index with the full 16-dim generation as internal space: `64 = 2 ⊗ 16 ⊗ ℂ`.
  The boosts `K_i = J·T_i` and the complex structure `J` (= the chirality `γ⁰γ¹γ²γ³`) come from the
  complementary quaternion `ℍ'` in the 16-dim commutant `M₄(ℝ) = ℍ₆₄ ⊗ ℍ'`; `ℍ'` is NOT monomial
  (each unit mixes the other three sedenion blocks with equal weight) — that part is the Python
  computation (`exp_lorentz_64.py`): `so(1,3) ⊕ so(10)` commute on ℝ⁶⁴, `ω² = −1`, spin ½ on all
  64, and the commutant of `(so(1,3), ω)` is `M₁₆(ℂ)`: one generation of Weyl fermions.
-/

namespace Realization.Tenet.Generation.Gauge

open Realization.Tenet.Cocycle (Mono Lm)

set_option maxRecDepth 100000

/-! ## dim 16: the Lorentz quaternion of the colour Clifford algebra -/

def G6 : Mono := (Lm 4 1).comp ((Lm 4 2).comp ((Lm 4 3).comp ((Lm 4 4).comp ((Lm 4 5).comp (Lm 4 6)))))
def H6 : Nat → Mono
  | 0 => G6.comp (Lm 4 7)
  | 1 => G6.comp (Lm 4 8)
  | _ => (Lm 4 7).comp (Lm 4 8)

theorem H6_split :
    (Mono.sqIs 4 (H6 0) 1 && Mono.sqIs 4 (H6 1) 1 && Mono.sqIs 4 (H6 2) (-1)) = true ∧
      ((List.range 3).all fun i => (List.range 3).all fun j => i == j || Mono.anticomm 4 (H6 i) (H6 j)) = true ∧
        (Mono.eq 4 ((H6 0).comp (H6 1)) (H6 2) || Mono.eq 4 ((H6 0).comp (H6 1)) (Mono.neg (H6 2))) = true := by
  decide

theorem H6_commutes_colour :
    ((List.range 3).all fun i => (List.range 6).all fun a => Mono.commute 4 (H6 i) (Lm 4 (a + 1))) = true := by
  decide

/-! ### the whole commutant of the colour Clifford algebra at 16 (audit 2026-12-16, draft D14; row T4)

`H6_split` and `H6_commutes_colour` show that `1, H6 0, H6 1, H6 2` commute with `L₁ … L₆`. That they are ALL of it
needs three more facts, proved here: of the 256 products `L_S = ∏_{a ∈ S} L_a` (`S ⊆ {1 … 8}`), exactly these four
commute with `L₁ … L₆` (`H6_commutant_0` to `_3`, `H6_commutant_is_H6`); every product commutes or anticommutes with
every `L_a` (`monomials_commute_or_anticommute_0` to `_3`), so conjugation by `L_a` sends each `L_S` to `±L_S`; and in
each of the 16 shift classes the 16 products are pairwise orthogonal (`monomials_orthogonal_0` to `_3`; products of
different shifts have disjoint supports), so the 256 are linearly independent and span the 256-dimensional `End(𝕊)`.
The conclusion, by linear algebra NOT stated as a theorem: `Σ c_S L_S` commutes with `L₁ … L₆` exactly when `c_S = 0`
for every `L_S` that anticommutes with one of them, so the commutant of the colour Clifford algebra in `End(𝕊)` is
`span{1, H6 0, H6 1, H6 2}`, the split quaternions. -/

/-- the product `L_S = ∏_{a ∈ S} L_a` in increasing order of `a`, with `a ∈ S` iff bit `a − 1` of `S` is set. -/
def monoOf (n S : Nat) : Mono :=
  (List.range 8).foldl (fun acc k => if S.testBit k then acc.comp (Lm n (k + 1)) else acc) Mono.one

/-- the `S ∈ [64k, 64k + 64)` whose product commutes with each of `L₁ … L₆`. -/
def commutingIn (k : Nat) : List Nat :=
  ((List.range 64).map (· + 64 * k)).filter fun S =>
    (List.range 6).all fun a => Mono.commute 4 (monoOf 4 S) (Lm 4 (a + 1))

set_option maxHeartbeats 0 in
/-- among `S < 64` only the identity (`S = 0`) commutes with `L₁ … L₆`. -/
theorem H6_commutant_0 : commutingIn 0 = [0] := by decide +kernel

set_option maxHeartbeats 0 in
/-- among `64 ≤ S < 128` only `S = 127`, the product `L₁ ⋯ L₇`. -/
theorem H6_commutant_1 : commutingIn 1 = [127] := by decide +kernel

set_option maxHeartbeats 0 in
/-- among `128 ≤ S < 192` only `S = 191`, the product `L₁ ⋯ L₆ L₈`. -/
theorem H6_commutant_2 : commutingIn 2 = [191] := by decide +kernel

set_option maxHeartbeats 0 in
/-- among `192 ≤ S < 256` only `S = 192`, the product `L₇ L₈`. -/
theorem H6_commutant_3 : commutingIn 3 = [192] := by decide +kernel

/-- the three non-trivial commuting products are `H6 0`, `H6 1`, `H6 2`. -/
theorem H6_commutant_is_H6 :
    (Mono.eq 4 (monoOf 4 127) (H6 0) && Mono.eq 4 (monoOf 4 191) (H6 1) &&
      Mono.eq 4 (monoOf 4 192) (H6 2)) = true := by
  decide

/-- non-vacuity: `Γ₆ = L₁ ⋯ L₆` itself is not in the commutant — it anticommutes with `L₁`. -/
theorem G6_anticommutes : Mono.anticomm 4 G6 (Lm 4 1) = true := by decide

/-- every product with `S ∈ [64k, 64k + 64)` commutes or anticommutes with each of `L₁ … L₈`. -/
def signedCommIn (k : Nat) : Bool :=
  ((List.range 64).map (· + 64 * k)).all fun S => (List.range 8).all fun a =>
    Mono.commute 4 (monoOf 4 S) (Lm 4 (a + 1)) || Mono.anticomm 4 (monoOf 4 S) (Lm 4 (a + 1))

set_option maxHeartbeats 0 in
/-- the products `S < 64` each commute or anticommute with every `L_a`. -/
theorem monomials_commute_or_anticommute_0 : signedCommIn 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- the products `64 ≤ S < 128` each commute or anticommute with every `L_a`. -/
theorem monomials_commute_or_anticommute_1 : signedCommIn 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- the products `128 ≤ S < 192` each commute or anticommute with every `L_a`. -/
theorem monomials_commute_or_anticommute_2 : signedCommIn 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- the products `192 ≤ S < 256` each commute or anticommute with every `L_a`. -/
theorem monomials_commute_or_anticommute_3 : signedCommIn 3 = true := by decide +kernel

/-- the products whose shift is `s`. -/
def withShift (s : Nat) : List Nat := (List.range 256).filter fun S => (monoOf 4 S).shift == s

/-- the sign inner product of two products on 𝕊, `Σ_m σ_S(m) σ_T(m)`. -/
def signDot (S T : Nat) : Int :=
  ((List.range 16).map fun m => (monoOf 4 S).sign m * (monoOf 4 T).sign m).foldl (· + ·) 0

/-- in each shift class `s ∈ [4k, 4k + 4)` there are 16 products, pairwise orthogonal. -/
def orthoIn (k : Nat) : Bool :=
  ((List.range 4).map (· + 4 * k)).all fun s =>
    (withShift s).length == 16 &&
      (withShift s).all fun S => (withShift s).all fun T => S == T || signDot S T == 0

set_option maxHeartbeats 0 in
/-- shift classes 0 … 3: 16 products each, pairwise orthogonal. -/
theorem monomials_orthogonal_0 : orthoIn 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- shift classes 4 … 7: 16 products each, pairwise orthogonal. -/
theorem monomials_orthogonal_1 : orthoIn 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- shift classes 8 … 11: 16 products each, pairwise orthogonal. -/
theorem monomials_orthogonal_2 : orthoIn 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- shift classes 12 … 15: 16 products each, pairwise orthogonal. -/
theorem monomials_orthogonal_3 : orthoIn 3 = true := by decide +kernel

/-! ## dim 64: Cl(0,10) and the Lorentz quaternion of the full internal Cl(8) -/

def ten : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 16, 32]

-- `L_1..L_8, L_16, L_32` on 𝔸₆ anticommute and square to −1.
set_option maxHeartbeats 0 in
theorem clifford10 :
    (ten.all fun a => ten.all fun b =>
      if a = b then Mono.sqIs 6 (Lm 6 a) (-1) else Mono.anticomm 6 (Lm 6 a) (Lm 6 b)) = true := by
  decide +kernel

def Gam64 : Mono :=
  (Lm 6 1).comp ((Lm 6 2).comp ((Lm 6 3).comp ((Lm 6 4).comp
    ((Lm 6 5).comp ((Lm 6 6).comp ((Lm 6 7).comp (Lm 6 8)))))))

set_option maxHeartbeats 0 in
theorem Gam64_sq : Mono.sqIs 6 Gam64 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem Gam64_anticomm_Cl8 : ((List.range 8).all fun a => Mono.anticomm 6 Gam64 (Lm 6 (a + 1))) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Gam64_commutes_doublings : (Mono.commute 6 Gam64 (Lm 6 16) && Mono.commute 6 Gam64 (Lm 6 32)) = true := by
  decide +kernel

def H64 : Nat → Mono
  | 0 => Gam64.comp (Lm 6 16)
  | 1 => Gam64.comp (Lm 6 32)
  | _ => (Lm 6 16).comp (Lm 6 32)

-- `ℍ₆₄`: three anticommuting square-roots of −1 with `T₀T₁ = ±T₂` — the Lorentz rotations.
set_option maxHeartbeats 0 in
theorem H64_quaternion :
    ((List.range 3).all fun i => Mono.sqIs 6 (H64 i) (-1)) = true ∧
      ((List.range 3).all fun i => (List.range 3).all fun j => i == j || Mono.anticomm 6 (H64 i) (H64 j)) = true ∧
        (Mono.eq 6 ((H64 0).comp (H64 1)) (H64 2) || Mono.eq 6 ((H64 0).comp (H64 1)) (Mono.neg (H64 2))) = true := by
  decide +kernel

-- `ℍ₆₄` commutes with the whole internal `Cl(8)`: spacetime rotations commute with every gauge
-- generator built from `L_1..L_8`.
set_option maxHeartbeats 0 in
theorem H64_commutes_Cl8 :
    ((List.range 3).all fun i => (List.range 8).all fun a => Mono.commute 6 (H64 i) (Lm 6 (a + 1))) = true := by
  decide +kernel

-- the su(2) of rotations: `[T_i, T_j] = 2 T_i T_j = ±2 T_k` (from anticommutation), so the three
-- imaginary quaternion units are the spin generators; spin ½ on every state is the Python check.
set_option maxHeartbeats 0 in
theorem rotations_su2 :
    (Mono.eq 6 ((H64 1).comp (H64 2)) (H64 0) || Mono.eq 6 ((H64 1).comp (H64 2)) (Mono.neg (H64 0))) = true ∧
      (Mono.eq 6 ((H64 2).comp (H64 0)) (H64 1) || Mono.eq 6 ((H64 2).comp (H64 0)) (Mono.neg (H64 1))) = true := by
  decide +kernel

end Realization.Tenet.Generation.Gauge
