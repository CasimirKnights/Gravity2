import Realization.Tenet.Generation.Gauge.Lorentz64Boosts

/-!
# Generation / GenerationsAt256 — three generations on the 256, each carrying the 64's so(1,3) ⊕ so(10)

ℝ²⁵⁶ = B₀ ⊕ B₁ ⊕ B₂ ⊕ B₃, `B_g` the indices `64g … 64g + 63`. For `a < 64` the product `e_a · e_(64g+m)` stays in
block `g` at `64g + (a ⊕ m)` (`restricted_index`), so each block carries its OWN restricted multiplications
`M⁽ᵍ⁾_a e_m = ε(a, 64g + m, 8) e_(a⊕m)` (`Mb g a`, on the block's local index `m`). B₀ is the 64 itself
(`block0_is_64`); on B₁ and B₂ the restricted products are the 64's RIGHT multiplications and on B₃ minus them
(all 64 directions: `GenerationsAt256Right.lean`).

Each generation block builds the whole package of `Gauge/Lorentz64Boosts.lean` from its own products (`Pb g`):
its ten Clifford generators, its Γ, its ℍ′ (the cocycle transport `HpB` with the block's own signs), its Dirac
product ω, its boosts and its so(10). The maps `Φ_g : B₀ → B_g` are the algebra's own:
* `Φ₁ = V⁽¹⁾ ∘ L_(e₆₄)|B₀` and `Φ₂ = V⁽²⁾ ∘ L_(e₁₂₈)|B₀`: left multiplication by the generation unit `e_(64g)`,
  then the volume element `M₁⋯M₈M₁₆M₃₂` of the block's own Cl(0,10);
* `Φ₃ = R_(e₁₉₂)|B₀`: right multiplication by `e₁₉₂` (on B₀ this is the Cayley–Dickson conjugation).
Each is a signed permutation with an inverse (`Phi_invertible`), and `Φ_g X⁽⁰⁾ = X⁽ᵍ⁾ Φ_g` for every generator `X`:
the ten, Γ, ω, the six of so(1,3), the 45 of so(10) (`intertwine_*`). So `X⁽ᵍ⁾ = Φ_g X⁽⁰⁾ Φ_g⁻¹`: every generation
block carries exactly the 64's spin × one generation, with its own ω. The ℍ′ units go to MINUS the block's own
(`intertwine_hprime`): the blocks' transported units have the opposite orientation (`J₁J₂ = +J₃` there, `−J₃` on
the 64), and ω, the Dirac product, goes to the block's own ω.

NOT RESTATED HERE (the T178 module's exact union-find computation): the intertwiner space between any two blocks has
real dimension 2 (B₀ included), so the family commutant on B₁ ⊕ B₂ ⊕ B₃ is gl(3,ℂ) (18) and on all four gl(4,ℂ).

LINK 6 (`block_of_product`, `coupling_needs_block`): the block of a product index is the XOR of the blocks, so a
Higgs component `e_h` couples generation `g′` to generation `g` only if `h / 64 = g ⊕ g′`.
-/

namespace Realization.Tenet.Generation.Generations256

open Realization.Tenet.Cocycle (epsN Mono Lm)
open Realization.Tenet.Generation.Gauge (ten)
open Realization.Tenet.Generation.Gauge.Lorentz64 (tab sc minv Pack P0 Lten Gam J1 J2 J3 omega64)

set_option maxRecDepth 100000

/-! ## Link 6: which block of the Higgs carries which entry of the mass matrix -/

/-- THE BLOCK OF A PRODUCT INDEX is the XOR of the blocks: `(h ⊕ n) / 64 = (h / 64) ⊕ (n / 64)` for all `h, n`
(since `e_h e_n = ±e_(h⊕n)`, the product of a state in block `h / 64` with one in block `n / 64` lies in block
`(h / 64) ⊕ (n / 64)`). -/
theorem block_of_product (h n : Nat) : (h ^^^ n) / 64 = (h / 64) ^^^ (n / 64) := by
  rw [show (64 : Nat) = 2 ^ 6 by decide]
  exact Nat.xor_div_two_pow

/-- THE MASS-MATRIX SELECTION RULE. If the Higgs direction `e_h` sends a state `64g′ + m′` of generation block `g′`
to the state `64g + m` of block `g` (`e_h e_(64g′+m′) = ±e_(h ⊕ (64g′+m′))`), then `h / 64 = g ⊕ g′`. So the entry
`(g, g′)` of the mass matrix is carried only by the Higgs components in block `g ⊕ g′`: the diagonal by the 64
itself (block 0), the entry (1,2) by block 3, (1,3) by block 2, (2,3) by block 1. -/
theorem coupling_needs_block (h g g' m m' : Nat) (hm : m < 64) (hm' : m' < 64)
    (hit : h ^^^ (64 * g' + m') = 64 * g + m) : h / 64 = g ^^^ g' := by
  have h1 : (64 * g + m) / 64 = g := by
    rw [Nat.mul_add_div (m := 64) (by decide) g m, Nat.div_eq_of_lt hm, Nat.add_zero]
  have h2 : (64 * g' + m') / 64 = g' := by
    rw [Nat.mul_add_div (m := 64) (by decide) g' m', Nat.div_eq_of_lt hm', Nat.add_zero]
  have h3 := block_of_product h (64 * g' + m')
  rw [hit, h1, h2] at h3
  rw [h3, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

-- the restricted products stay in their block (16,384 + 256 index identities).
set_option maxHeartbeats 0 in
/-- RESTRICTION IS LEGITIMATE: for `g < 4` and `a, m < 64`, `a ⊕ (64g + m) = 64g + (a ⊕ m)` — multiplying a state
of block `g` by `e_a`, `a < 64`, stays in block `g` at local index `a ⊕ m`; and `64g ⊕ m = 64g + m = m ⊕ 64g` —
multiplying by the generation unit `e_(64g)` sends local index `m` of B₀ to local index `m` of `B_g`. -/
theorem restricted_index :
    ((List.range 4).all fun g => (List.range 64).all fun a => (List.range 64).all fun m =>
      a ^^^ (64 * g + m) == 64 * g + (a ^^^ m)) = true ∧
      ((List.range 4).all fun g => (List.range 64).all fun m =>
        (64 * g) ^^^ m == 64 * g + m && m ^^^ (64 * g) == 64 * g + m) = true := by
  decide +kernel

/-! ## Each block's own products, and its own ℍ′ -/

/-- block `g`'s own restricted product: `e_a · e_(64g+m) = ε(a, 64g+m, 8) · e_(64g + (a ⊕ m))` for `a, m < 64`, on
the block's local index `m`. -/
def Mb (g a : Nat) : Mono := ⟨a, fun m => epsN a (64 * g + m) 8⟩

/-- `hsigB g s`: the cocycle transport `hsig` of `Gauge/Lorentz64Boosts.lean` with block `g`'s own products in
place of the 64's: the sign of the shift-`s` monomial that commutes with block `g`'s `M_1, M_2, M_4, …, M_32`. -/
def hsigB (g s : Nat) : Nat → Nat → Int
  | 0, _ => 1
  | k + 1, m =>
    if m < 2 ^ k then hsigB g s k m
    else hsigB g s k (m - 2 ^ k) * epsN (2 ^ k) (64 * g + ((m - 2 ^ k) ^^^ s)) 8 *
      epsN (2 ^ k) (64 * g + (m - 2 ^ k)) 8

/-- block `g`'s cocycle-transported monomial of shift `s`. -/
def HpB (g s : Nat) : Mono := ⟨s, hsigB g s 6⟩

/-- left multiplication by the generation unit `e_(64g)` on B₀: `e_m ↦ ε(64g, m, 8) e_(64g + m)`, from local index
`m` of B₀ to local index `m` of `B_g` (shift 0; `restricted_index`). -/
def Lr (g : Nat) : Mono := ⟨0, fun m => epsN (64 * g) m 8⟩

/-- right multiplication by `e_(64g)` on B₀: `e_m ↦ ε(m, 64g, 8) e_(m + 64g)`, local index `m` to local index `m`. -/
def Rr (g : Nat) : Mono := ⟨0, fun m => epsN m (64 * g) 8⟩

/-! ## The stored block objects (data emitted by the T178 module) -/

/-- sign masks of the restricted products of blocks 1 and 2 (the two coincide), for `a ∈ ten`. -/
def maskM12 : Nat → Nat
  | 1 => 7608434000728254870
  | 2 => 14068186145234338620
  | 3 => 11914935430398977370
  | 4 => 1148681856222171120
  | 5 => 6172933524171347370
  | 6 => 11053635144464832870
  | 7 => 3732582714024604620
  | 8 => 18374687574905061120
  | 16 => 281474976645120
  | 32 => 18446744069414584320
  | _ => 0

/-- sign masks of block 3's restricted products, for `a ∈ ten`. -/
def maskM3 : Nat → Nat
  | 1 => 10838310072981296745
  | 2 => 4378557928475212995
  | 3 => 6531808643310574245
  | 4 => 17298062217487380495
  | 5 => 12273810549538204245
  | 6 => 7393108929244718745
  | 7 => 14714161359684946995
  | 8 => 72056498804490495
  | 16 => 18446462598732906495
  | 32 => 4294967295
  | _ => 0

/-- the stored restricted products of block `g` (`g = 1, 2, 3`) for `a ∈ ten` (`Mt_is_Mb`). -/
def Mt (g a : Nat) : Mono := tab a (if g = 3 then maskM3 a else maskM12 a)

/-- the stored chirality of a generation block, `M₁⋯M₈` (the same table on B₁, B₂, B₃; `GamB_is_G8`): on every
generation block `Γ e_m = −e_(m ⊕ 8)`. -/
def GamB : Mono := tab 8 18446744073709551615
/-- the stored ℍ′ unit of shift 24 of a generation block (the same on B₁, B₂, B₃; `JB_is_HpB`). -/
def J1B : Mono := tab 24 18446462603027742720
/-- the stored ℍ′ unit of shift 40 of a generation block (`JB_is_HpB`). -/
def J2B : Mono := tab 40 281474976645120
/-- the stored ℍ′ unit of shift 48 of a generation block (`JB_is_HpB`). -/
def J3B : Mono := tab 48 18446744069414584320
/-- the stored ω of a generation block, the Dirac product of its own package (`omegaB_is_dirac`); it equals `J3B`. -/
def omegaB : Mono := tab 48 18446744069414584320

/-- GENERATION BLOCK `g`'s OWN PACKAGE: its ten, its Γ, its ℍ′ units and its ω. -/
def Pb (g : Nat) : Pack := { M := Mt g, G := GamB, j1 := J1B, j2 := J2B, j3 := J3B, om := omegaB }

/-- the stored maps `Φ_g : B₀ → B_g` in local indices: `Φ₁ = Φ₂` (shift 56), `Φ₃` (shift 0, the conjugation
`e₀ ↦ e₀`, `e_m ↦ −e_m`); `Phi_from_algebra` decides them equal to the algebra's maps. -/
def Phi (g : Nat) : Mono := if g = 3 then tab 0 18446744073709551614 else tab 56 281470681808894

/-! ## The stored block objects are the blocks' own -/

-- B₀ is the 64 itself.
set_option maxHeartbeats 0 in
/-- B₀ IS THE 64: block 0's restricted products `ε(a, m, 8)` are the 64's stored left multiplications, for the ten
Clifford directions. -/
theorem block0_is_64 : (ten.all fun a => Mono.eq 6 (Mb 0 a) (Lten a)) = true := by
  decide +kernel

-- the block tables against the rung-8 cocycle.
set_option maxHeartbeats 0 in
/-- the stored ten of each generation block ARE that block's own restricted products `ε(a, 64g + m, 8)`, entry by
entry (`g = 1, 2, 3`). -/
theorem Mt_is_Mb :
    ((List.range 3).all fun i => ten.all fun a => Mono.eq 6 (Mt (i + 1) a) (Mb (i + 1) a)) = true := by
  decide +kernel

-- Γ of each block.
set_option maxHeartbeats 0 in
/-- the stored `GamB` IS each generation block's own `M₁M₂⋯M₈`. -/
theorem GamB_is_G8 : ((List.range 3).all fun i => Mono.eq 6 GamB (Pb (i + 1)).G8) = true := by
  decide +kernel

-- ℍ′ of each block against the block's own cocycle transport.
set_option maxHeartbeats 0 in
/-- the stored `J1B, J2B, J3B` ARE each generation block's own cocycle-transported monomials of shifts 24, 40, 48. -/
theorem JB_is_HpB :
    ((List.range 3).all fun i =>
      Mono.eq 6 J1B (HpB (i + 1) 24) && Mono.eq 6 J2B (HpB (i + 1) 40) && Mono.eq 6 J3B (HpB (i + 1) 48)) = true := by
  decide +kernel

-- ω of each block against its own Dirac product.
set_option maxHeartbeats 0 in
/-- the stored `omegaB` IS each generation block's own Dirac product `J1B (T₁J2B)(T₂J2B)(T₃J2B)`. -/
theorem omegaB_is_dirac : ((List.range 3).all fun i => Mono.eq 6 omegaB (Pb (i + 1)).diracProd) = true := by
  decide +kernel

-- the maps Φ are the algebra's own.
set_option maxHeartbeats 0 in
/-- THE INTERTWINERS ARE THE ALGEBRA'S OWN MAPS: `Φ₁ = V⁽¹⁾ ∘ L_(e₆₄)|B₀`, `Φ₂ = V⁽²⁾ ∘ L_(e₁₂₈)|B₀` (left
multiplication by the generation unit, then the block's own Cl(0,10) volume element), `Φ₃ = R_(e₁₉₂)|B₀` (right
multiplication by `e₁₉₂`), entry by entry. -/
theorem Phi_from_algebra :
    Mono.eq 6 (Phi 1) ((Pb 1).V.comp (Lr 1)) = true ∧ Mono.eq 6 (Phi 2) ((Pb 2).V.comp (Lr 2)) = true ∧
      Mono.eq 6 (Phi 3) (Rr 3) = true := by
  decide +kernel

/-! ## Each block's own ℍ′ and ω -/

-- the block's units commute with the block's ten.
set_option maxHeartbeats 0 in
/-- on each generation block, `J1B, J2B, J3B` and `omegaB` commute with all ten of the block's OWN Clifford
generators: they lie in the block's own ℍ′ (120 commutations). -/
theorem block_hprime :
    ((List.range 3).all fun i => ten.all fun a =>
      Mono.commute 6 J1B (Mt (i + 1) a) && Mono.commute 6 J2B (Mt (i + 1) a) &&
        Mono.commute 6 J3B (Mt (i + 1) a) && Mono.commute 6 omegaB (Mt (i + 1) a)) = true := by
  decide +kernel

-- the block's ℍ′ is a quaternion algebra with the opposite orientation, and ω is a complex structure.
set_option maxHeartbeats 0 in
/-- the blocks' ℍ′: `J_kB² = −1`, pairwise anticommuting, `J1B J2B = +J3B` (the 64 has `−J₃`: opposite orientation
of the transported units); `omegaB² = −1` and `omegaB = J3B`. -/
theorem block_quaternion :
    (Mono.sqIs 6 J1B (-1) && Mono.sqIs 6 J2B (-1) && Mono.sqIs 6 J3B (-1) && Mono.anticomm 6 J1B J2B &&
        Mono.anticomm 6 J1B J3B && Mono.anticomm 6 J2B J3B && Mono.eq 6 (J1B.comp J2B) J3B &&
        Mono.sqIs 6 omegaB (-1) && Mono.eq 6 omegaB J3B) = true := by
  decide +kernel

/-! ## The intertwiners -/

/-- `Φ_g ∘ X⁽⁰⁾ = X⁽ᵍ⁾ ∘ Φ_g`, as matrices. -/
def intertw (g : Nat) (X0 Xg : Mono) : Bool := Mono.eq 6 ((Phi g).comp X0) (Xg.comp (Phi g))

-- Φ is invertible.
set_option maxHeartbeats 0 in
/-- each `Φ_g` is invertible: `Φ_g⁻¹ Φ_g = 1 = Φ_g Φ_g⁻¹` (`minv`, the transpose). Hence every intertwining below
reads `X⁽ᵍ⁾ = Φ_g X⁽⁰⁾ Φ_g⁻¹`. -/
theorem Phi_invertible :
    ((List.range 3).all fun i =>
      Mono.eq 6 ((minv (Phi (i + 1))).comp (Phi (i + 1))) Mono.one &&
        Mono.eq 6 ((Phi (i + 1)).comp (minv (Phi (i + 1)))) Mono.one) = true := by
  decide +kernel

-- the ten Clifford generators.
set_option maxHeartbeats 0 in
/-- `Φ_g L_a = M⁽ᵍ⁾_a Φ_g` for the ten Clifford directions and `g = 1, 2, 3`: each generation block's own Cl(0,10)
is the 64's, carried by `Φ_g`. -/
theorem intertwine_clifford10 :
    ((List.range 3).all fun i => ten.all fun a => intertw (i + 1) (Lten a) (Mt (i + 1) a)) = true := by
  decide +kernel

-- Γ and ω.
set_option maxHeartbeats 0 in
/-- `Φ_g Γ = Γ⁽ᵍ⁾ Φ_g` and `Φ_g ω = ω⁽ᵍ⁾ Φ_g`: the chirality and the complex structure go to each block's own. -/
theorem intertwine_gam_omega :
    ((List.range 3).all fun i => intertw (i + 1) Gam GamB && intertw (i + 1) omega64 omegaB) = true := by
  decide +kernel

-- the six Lorentz generators.
set_option maxHeartbeats 0 in
/-- `Φ_g X⁽⁰⁾ = X⁽ᵍ⁾ Φ_g` for the six so(1,3) generators `T₁, T₂, T₃, K₁, K₂, K₃`, `g = 1, 2, 3`: the same rotations
and boosts on every generation block. -/
theorem intertwine_so13 :
    ((List.range 3).all fun i => (List.range 6).all fun k =>
      intertw (i + 1) (P0.so13 k) ((Pb (i + 1)).so13 k)) = true := by
  decide +kernel

-- the 45 so(10) generators.
set_option maxHeartbeats 0 in
/-- `Φ_g X⁽⁰⁾ = X⁽ᵍ⁾ Φ_g` for the 45 so(10) generators, `g = 1, 2, 3`: the same internal symmetry on every
generation block (135 intertwinings). -/
theorem intertwine_so10 :
    ((List.range 3).all fun i => (List.range 45).all fun k =>
      intertw (i + 1) (P0.so10 k) ((Pb (i + 1)).so10 k)) = true := by
  decide +kernel

-- the ℍ′ units go to minus the block's own.
set_option maxHeartbeats 0 in
/-- `Φ_g J_k = −J_kB Φ_g` (`k = 1, 2, 3`, `g = 1, 2, 3`): the transported units of the 64 and of the blocks differ
in orientation, while ω (`intertwine_gam_omega`) goes to the block's own ω. -/
theorem intertwine_hprime :
    ((List.range 3).all fun i => (List.range 3).all fun k =>
      Mono.eq 6 ((Phi (i + 1)).comp (P0.j k)) (sc (-1) (((Pb (i + 1)).j k).comp (Phi (i + 1))))) = true := by
  decide +kernel

-- non-vacuity on the blocks.
set_option maxHeartbeats 0 in
/-- NON-VACUITY: block 3's products differ from blocks 1 and 2's (`M⁽³⁾_1 ≠ M⁽¹⁾_1`); `Φ₁` is not diagonal (shift
56) and `Φ₁ ≠ Φ₃`; on block 1 two so(10) generators do not commute and two boosts do not. -/
theorem nonvacuous_blocks :
    Mono.eq 6 (Mt 3 1) (Mt 1 1) = false ∧ (Phi 1).shift = 56 ∧ Mono.eq 6 (Phi 1) (Phi 3) = false ∧
      Mono.commute 6 ((Pb 1).so10 0) ((Pb 1).so10 1) = false ∧
      Mono.commute 6 ((Pb 1).K 0) ((Pb 1).K 1) = false := by
  decide +kernel

end Realization.Tenet.Generation.Generations256
