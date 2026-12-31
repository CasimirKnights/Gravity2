import Realization.Tenet.Generation.Gauge.Lorentz

/-!
# Gauge / Lorentz64Boosts — the boosts, the complex structure ω and so(10) on the 64, all signed permutations

`Gauge/Lorentz.lean` put the spacetime ROTATIONS on the 64 (`H64`: `T₁ = ΓL₁₆`, `T₂ = ΓL₃₂`, `T₃ = L₁₆L₃₂`). This
file adds the rest of spin × one generation, every statement decided in the kernel (T178,
`python_algos/sedenion_sm/exact_spin_and_generations.py`, which also emitted the data below).

* `ℍ′`, the commutant of the ten Clifford generators `L₁ … L₈, L₁₆, L₃₂` (Cl(0,10)) in End(ℝ⁶⁴), is spanned by 1 and
  three SIGNED PERMUTATIONS `J₁, J₂, J₃`, of XOR shifts 24, 40, 48 (exact dimension 4: the module's union-find
  solution of the commutation equations). Each `J_k` is read off the cocycle alone by `hsig`: a monomial of shift
  `s` that commutes with `L₁, L₂, L₄, …, L₃₂` has its signs forced from `e₀` along the bits of the index
  (`J_is_Hp`); that the result commutes with all TEN, not only the six bit generators, is
  `hprime_commutes_clifford10`. (The 2026-10-30 prose called ℍ′ "not monomial": it read a mixed basis.)
* the Dirac set `{J₁, T₁J₂, T₂J₂, T₃J₂}` has signature (−,+,+,+); its product is `ω = −J₃`, `ω² = −1`, `ω ∈ ℍ′`.
* boosts `K_i = ωT_i`, `K_i² = +1`; `K_iK_j = −T_iT_j`, so `[K_i,K_j] = −[T_i,T_j]`; `T_iK_j = ω T_iT_j` and
  `K_jT_i = ω T_jT_i`, so `[T_i,K_j] = ω[T_i,T_j]`: so(1,3), with its closure table `so13_closes`.
* so(10) = `{L_aL_b, L_aγ₉, L_a, γ₉}`, `γ₉ = ωΓ`: 45 generators, pairwise orthogonal of norm 64 (`so10_gram`,
  hence linearly independent); closure in `Lorentz64So10Closure{A,B,C}.lean`.
* every so(1,3) generator commutes with every so(10) generator (`so13_commutes_so10`); ω commutes with all of them.

REPRESENTATION. A `Mono` is the signed permutation `e_m ↦ sign m · e_(m ⊕ shift)`; `Mono.eq 6` compares shift and
all 64 signs, so it IS equality of 64 × 64 integer matrices, and `comp` is the matrix product. A commutator of two
signed permutations is `0` when they commute and `2AB` when they anticommute, so "commute" / "anticommute and
`AB = ±C`" statements are the Lie brackets with integer structure constants in `{0, ±2}`.
STORAGE. The ten `L_a`, `Γ`, `J_k` and `ω` are stored as 64-bit sign masks (`tab`), so the kernel does not
recompute eight-fold cocycle products in every check; each stored object is decided equal, entry by entry, to its
construction from `epsN` (`Lten_is_Lm`, `Gam_is_Gam64`, `T_is_H64`, `J_is_Hp`, `omega_is_dirac`). Everything else
is built from these by `comp`. `Lorentz64Transfer.lean` carries the headline statements to the objects built from
`epsN` alone.
-/

namespace Realization.Tenet.Generation.Gauge.Lorentz64

open Realization.Tenet.Cocycle (epsN Mono Lm)

set_option maxRecDepth 100000

/-! ## Signed permutations stored as sign masks -/

/-- the signed permutation `e_m ↦ ±e_(m ⊕ s)` of the 64 whose sign is −1 exactly where bit `m` of `mask` is set. -/
def tab (s mask : Nat) : Mono := ⟨s, fun m => if mask / 2 ^ m % 2 = 1 then -1 else 1⟩

/-- `c · A` for a sign `c`. -/
def sc (c : Int) (A : Mono) : Mono := ⟨A.shift, fun m => c * A.sign m⟩

/-- the inverse (the transpose) of a signed permutation: `e_k ↦ σ(k ⊕ s) e_(k ⊕ s)`. -/
def minv (A : Mono) : Mono := ⟨A.shift, fun m => A.sign (A.shift ^^^ m)⟩

/-- the trace form `tr(AᵀB) = Σ_m A[m⊕s, m]·B[m⊕s, m]` of two signed permutations of the 64 (0 unless the shifts
agree). -/
def inner6 (A B : Mono) : Int :=
  if A.shift = B.shift then ((List.range 64).map fun m => A.sign m * B.sign m).foldl (· + ·) 0 else 0

/-! ## ℍ′ read off the cocycle -/

/-- `hsig s k m`: the sign at `e_m` (`m < 2^k`) of the monomial `e_m ↦ σ(m) e_(m ⊕ s)` that commutes with
`L_1, L_2, L_4, …, L_(2^(k−1))` and has `σ(0) = 1`. Commuting with `L_h` reads
`σ(m′ ⊕ h) = σ(m′) · ε(h, m′ ⊕ s) · ε(h, m′)`; peeling the highest bit `h` of `m` carries the sign from `e_0`.
Nothing but the cocycle enters. -/
def hsig (s : Nat) : Nat → Nat → Int
  | 0, _ => 1
  | k + 1, m =>
    if m < 2 ^ k then hsig s k m
    else hsig s k (m - 2 ^ k) * epsN (2 ^ k) ((m - 2 ^ k) ^^^ s) 6 * epsN (2 ^ k) (m - 2 ^ k) 6

/-- the cocycle-transported monomial of shift `s` on the 64. -/
def Hp (s : Nat) : Mono := ⟨s, hsig s 6⟩

/-! ## The stored objects (data emitted by the T178 module) -/

/-- sign masks of the ten left multiplications `L_a`, `a ∈ {1, …, 8, 16, 32}`. -/
def maskL : Nat → Nat
  | 1 => 10838310072981296746
  | 2 => 4378557928475212998
  | 3 => 6531808643310574252
  | 4 => 17298062217487380510
  | 5 => 12273810549538204276
  | 6 => 7393108929244718808
  | 7 => 14714161359684947122
  | 8 => 72056498804490750
  | 16 => 18446462598732972030
  | 32 => 8589934590
  | _ => 0

/-- the stored left multiplication by `e_a` (meaningful for `a ∈ ten`; `Lten_is_Lm`). -/
def Lten (a : Nat) : Mono := tab a (maskL a)
/-- the stored chirality `Γ = L₁L₂⋯L₈` (shift 8; `Gam_is_Gam64`). -/
def Gam : Mono := tab 8 18446744073709551358
/-- the stored ℍ′ unit of shift 24 (`J_is_Hp`). -/
def J1 : Mono := tab 24 281470698586110
/-- the stored ℍ′ unit of shift 40 (`J_is_Hp`). -/
def J2 : Mono := tab 40 18446463698244534270
/-- the stored ℍ′ unit of shift 48 (`J_is_Hp`). -/
def J3 : Mono := tab 48 281479271677950
/-- the stored complex structure `ω` (shift 48; `omega_is_dirac`, `omega64_eq_neg_J3`). -/
def omega64 : Mono := tab 48 18446462594437873665

/-! ## One package: everything one 64 builds from its ten generators, its Γ, its ℍ′ and its ω -/

/-- the data from which a 64 builds spin × one generation: its ten Clifford generators `M a` (`a ∈ ten`), its
chirality `G = M₁⋯M₈`, the units `j1, j2, j3` of its ℍ′, and its complex structure `om`. -/
structure Pack where
  M : Nat → Mono
  G : Mono
  j1 : Mono
  j2 : Mono
  j3 : Mono
  om : Mono

/-- the 28 pairs `a < b` of `1 … 8`, in the order of the so(10) list. -/
def so10pair : List (Nat × Nat) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
   (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7),
   (6, 8), (7, 8)]

namespace Pack

/-- the ℍ′ units by index: `j 0 = j1`, `j 1 = j2`, `j 2 = j3`. -/
def j (P : Pack) : Nat → Mono
  | 0 => P.j1
  | 1 => P.j2
  | _ => P.j3

/-- the rotations `T₁ = G M₁₆`, `T₂ = G M₃₂`, `T₃ = M₁₆ M₃₂` (indices 0, 1, 2). -/
def T (P : Pack) : Nat → Mono
  | 0 => P.G.comp (P.M 16)
  | 1 => P.G.comp (P.M 32)
  | _ => (P.M 16).comp (P.M 32)

/-- the boosts `K_i = ω T_i`. -/
def K (P : Pack) (i : Nat) : Mono := P.om.comp (P.T i)

/-- `γ₉ = ωΓ`, the ninth Clifford direction of so(10). -/
def gam9 (P : Pack) : Mono := P.om.comp P.G

/-- the Dirac set `{j1, T₁ j2, T₂ j2, T₃ j2}` (indices 0 … 3). -/
def dirac (P : Pack) : Nat → Mono
  | 0 => P.j1
  | 1 => (P.T 0).comp P.j2
  | 2 => (P.T 1).comp P.j2
  | _ => (P.T 2).comp P.j2

/-- the product of the Dirac set, `γ⁰γ¹γ²γ³`. -/
def diracProd (P : Pack) : Mono := (P.dirac 0).comp ((P.dirac 1).comp ((P.dirac 2).comp (P.dirac 3)))

/-- the volume element `M₁M₂⋯M₈M₁₆M₃₂` of the ten. -/
def V (P : Pack) : Mono :=
  (P.M 1).comp ((P.M 2).comp ((P.M 3).comp ((P.M 4).comp ((P.M 5).comp ((P.M 6).comp ((P.M 7).comp
    ((P.M 8).comp ((P.M 16).comp (P.M 32)))))))))

/-- the product `M₁M₂⋯M₈`. -/
def G8 (P : Pack) : Mono :=
  (P.M 1).comp ((P.M 2).comp ((P.M 3).comp ((P.M 4).comp ((P.M 5).comp ((P.M 6).comp ((P.M 7).comp
    (P.M 8)))))))

/-- the 45 generators of so(10): `M_aM_b` (`k < 28`, pairs from `so10pair`), `M_aγ₉` (`28 ≤ k < 36`, `a = k − 27`),
`M_a` (`36 ≤ k < 44`, `a = k − 35`), `γ₉` (`k = 44`). -/
def so10 (P : Pack) (k : Nat) : Mono :=
  if k < 28 then (P.M (so10pair.getD k (0, 0)).1).comp (P.M (so10pair.getD k (0, 0)).2)
  else if k < 36 then (P.M (k - 27)).comp P.gam9
  else if k < 44 then P.M (k - 35)
  else P.gam9

/-- the six generators of so(1,3): `T₁, T₂, T₃, K₁, K₂, K₃` (indices 0 … 5). -/
def so13 (P : Pack) (k : Nat) : Mono := if k < 3 then P.T k else P.K (k - 3)

end Pack

/-- THE 64's PACKAGE: the stored ten, Γ, `J₁, J₂, J₃` and ω. -/
def P0 : Pack := { M := Lten, G := Gam, j1 := J1, j2 := J2, j3 := J3, om := omega64 }

/-- entry `(i, j)` of a code table. -/
def codeAt (tbl : List (List Int)) (i j : Nat) : Int := (tbl.getD i []).getD j 0

/-- the closure certificate for one ordered pair: code `0` — the generators commute (bracket 0); code `±(k+1)` —
they anticommute and `X_i X_j = ±X_k` (bracket `±2 X_k`). -/
def closes (gen : Nat → Mono) (c : Int) (i j : Nat) : Bool :=
  if c = 0 then Mono.commute 6 (gen i) (gen j)
  else Mono.anticomm 6 (gen i) (gen j) &&
    Mono.eq 6 ((gen i).comp (gen j)) (sc (if c > 0 then 1 else -1) (gen (c.natAbs - 1)))

/-- the so(1,3) closure table (rows and columns `T₁ T₂ T₃ K₁ K₂ K₃`), emitted by the T178 module. -/
def so13Code : List (List Int) :=
  [[0, 3, -2, 0, 6, -5],
   [-3, 0, 1, -6, 0, 4],
   [2, -1, 0, 5, -4, 0],
   [0, 6, -5, 0, -3, 2],
   [-6, 0, 4, 3, 0, -1],
   [5, -4, 0, -2, 1, 0]]

-- 2,025 signed entries to elaborate: the default heartbeat count is not enough
set_option maxHeartbeats 0 in
/-- the so(10) closure table (rows and columns the 45 generators of `Pack.so10`), emitted by the T178 module:
`0` — commute; `±(k+1)` — anticommute with `X_i X_j = ±X_k`. -/
def so10Code : List (List Int) :=
  [[0, 8, 9, 10, 11, 12, 13, -2, -3, -4, -5, -6, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, -29, 0, 0, 0, 0, 0, 0, 38, -37, 0, 0, 0, 0, 0, 0, 0],
   [-8, 0, 14, 15, 16, 17, 18, 1, 0, 0, 0, 0, 0, -3, -4, -5, -6, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, -29, 0, 0, 0, 0, 0, 39, 0, -37, 0, 0, 0, 0, 0, 0],
   [-9, -14, 0, 19, 20, 21, 22, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, -4, -5, -6, -7, 0, 0, 0, 0, 0, 0, 32, 0, 0, -29, 0, 0, 0, 0, 40, 0, 0, -37, 0, 0, 0, 0, 0],
   [-10, -15, -19, 0, 23, 24, 25, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, -5, -6, -7, 0, 0, 0, 33, 0, 0, 0, -29, 0, 0, 0, 41, 0, 0, 0, -37, 0, 0, 0, 0],
   [-11, -16, -20, -23, 0, 26, 27, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, -6, -7, 0, 34, 0, 0, 0, 0, -29, 0, 0, 42, 0, 0, 0, 0, -37, 0, 0, 0],
   [-12, -17, -21, -24, -26, 0, 28, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, -7, 35, 0, 0, 0, 0, 0, -29, 0, 43, 0, 0, 0, 0, 0, -37, 0, 0],
   [-13, -18, -22, -25, -27, -28, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 5, 6, 36, 0, 0, 0, 0, 0, 0, -29, 44, 0, 0, 0, 0, 0, 0, -37, 0],
   [2, -1, 0, 0, 0, 0, 0, 0, 14, 15, 16, 17, 18, -9, -10, -11, -12, -13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, -30, 0, 0, 0, 0, 0, 0, 39, -38, 0, 0, 0, 0, 0, 0],
   [3, 0, -1, 0, 0, 0, 0, -14, 0, 19, 20, 21, 22, 8, 0, 0, 0, 0, -10, -11, -12, -13, 0, 0, 0, 0, 0, 0, 0, 32, 0, -30, 0, 0, 0, 0, 0, 40, 0, -38, 0, 0, 0, 0, 0],
   [4, 0, 0, -1, 0, 0, 0, -15, -19, 0, 23, 24, 25, 0, 8, 0, 0, 0, 9, 0, 0, 0, -11, -12, -13, 0, 0, 0, 0, 33, 0, 0, -30, 0, 0, 0, 0, 41, 0, 0, -38, 0, 0, 0, 0],
   [5, 0, 0, 0, -1, 0, 0, -16, -20, -23, 0, 26, 27, 0, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 0, -12, -13, 0, 0, 34, 0, 0, 0, -30, 0, 0, 0, 42, 0, 0, 0, -38, 0, 0, 0],
   [6, 0, 0, 0, 0, -1, 0, -17, -21, -24, -26, 0, 28, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 11, 0, -13, 0, 35, 0, 0, 0, 0, -30, 0, 0, 43, 0, 0, 0, 0, -38, 0, 0],
   [7, 0, 0, 0, 0, 0, -1, -18, -22, -25, -27, -28, 0, 0, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 11, 12, 0, 36, 0, 0, 0, 0, 0, -30, 0, 44, 0, 0, 0, 0, 0, -38, 0],
   [0, 3, -2, 0, 0, 0, 0, 9, -8, 0, 0, 0, 0, 0, 19, 20, 21, 22, -15, -16, -17, -18, 0, 0, 0, 0, 0, 0, 0, 0, 32, -31, 0, 0, 0, 0, 0, 0, 40, -39, 0, 0, 0, 0, 0],
   [0, 4, 0, -2, 0, 0, 0, 10, 0, -8, 0, 0, 0, -19, 0, 23, 24, 25, 14, 0, 0, 0, -16, -17, -18, 0, 0, 0, 0, 0, 33, 0, -31, 0, 0, 0, 0, 0, 41, 0, -39, 0, 0, 0, 0],
   [0, 5, 0, 0, -2, 0, 0, 11, 0, 0, -8, 0, 0, -20, -23, 0, 26, 27, 0, 14, 0, 0, 15, 0, 0, -17, -18, 0, 0, 0, 34, 0, 0, -31, 0, 0, 0, 0, 42, 0, 0, -39, 0, 0, 0],
   [0, 6, 0, 0, 0, -2, 0, 12, 0, 0, 0, -8, 0, -21, -24, -26, 0, 28, 0, 0, 14, 0, 0, 15, 0, 16, 0, -18, 0, 0, 35, 0, 0, 0, -31, 0, 0, 0, 43, 0, 0, 0, -39, 0, 0],
   [0, 7, 0, 0, 0, 0, -2, 13, 0, 0, 0, 0, -8, -22, -25, -27, -28, 0, 0, 0, 0, 14, 0, 0, 15, 0, 16, 17, 0, 0, 36, 0, 0, 0, 0, -31, 0, 0, 44, 0, 0, 0, 0, -39, 0],
   [0, 0, 4, -3, 0, 0, 0, 0, 10, -9, 0, 0, 0, 15, -14, 0, 0, 0, 0, 23, 24, 25, -20, -21, -22, 0, 0, 0, 0, 0, 0, 33, -32, 0, 0, 0, 0, 0, 0, 41, -40, 0, 0, 0, 0],
   [0, 0, 5, 0, -3, 0, 0, 0, 11, 0, -9, 0, 0, 16, 0, -14, 0, 0, -23, 0, 26, 27, 19, 0, 0, -21, -22, 0, 0, 0, 0, 34, 0, -32, 0, 0, 0, 0, 0, 42, 0, -40, 0, 0, 0],
   [0, 0, 6, 0, 0, -3, 0, 0, 12, 0, 0, -9, 0, 17, 0, 0, -14, 0, -24, -26, 0, 28, 0, 19, 0, 20, 0, -22, 0, 0, 0, 35, 0, 0, -32, 0, 0, 0, 0, 43, 0, 0, -40, 0, 0],
   [0, 0, 7, 0, 0, 0, -3, 0, 13, 0, 0, 0, -9, 18, 0, 0, 0, -14, -25, -27, -28, 0, 0, 0, 19, 0, 20, 21, 0, 0, 0, 36, 0, 0, 0, -32, 0, 0, 0, 44, 0, 0, 0, -40, 0],
   [0, 0, 0, 5, -4, 0, 0, 0, 0, 11, -10, 0, 0, 0, 16, -15, 0, 0, 20, -19, 0, 0, 0, 26, 27, -24, -25, 0, 0, 0, 0, 0, 34, -33, 0, 0, 0, 0, 0, 0, 42, -41, 0, 0, 0],
   [0, 0, 0, 6, 0, -4, 0, 0, 0, 12, 0, -10, 0, 0, 17, 0, -15, 0, 21, 0, -19, 0, -26, 0, 28, 23, 0, -25, 0, 0, 0, 0, 35, 0, -33, 0, 0, 0, 0, 0, 43, 0, -41, 0, 0],
   [0, 0, 0, 7, 0, 0, -4, 0, 0, 13, 0, 0, -10, 0, 18, 0, 0, -15, 22, 0, 0, -19, -27, -28, 0, 0, 23, 24, 0, 0, 0, 0, 36, 0, 0, -33, 0, 0, 0, 0, 44, 0, 0, -41, 0],
   [0, 0, 0, 0, 6, -5, 0, 0, 0, 0, 12, -11, 0, 0, 0, 17, -16, 0, 0, 21, -20, 0, 24, -23, 0, 0, 28, -27, 0, 0, 0, 0, 0, 35, -34, 0, 0, 0, 0, 0, 0, 43, -42, 0, 0],
   [0, 0, 0, 0, 7, 0, -5, 0, 0, 0, 13, 0, -11, 0, 0, 18, 0, -16, 0, 22, 0, -20, 25, 0, -23, -28, 0, 26, 0, 0, 0, 0, 0, 36, 0, -34, 0, 0, 0, 0, 0, 44, 0, -42, 0],
   [0, 0, 0, 0, 0, 7, -6, 0, 0, 0, 0, 13, -12, 0, 0, 0, 18, -17, 0, 0, 22, -21, 0, 25, -24, 27, -26, 0, 0, 0, 0, 0, 0, 0, 36, -35, 0, 0, 0, 0, 0, 0, 44, -43, 0],
   [-30, -31, -32, -33, -34, -35, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 45, 0, 0, 0, 0, 0, 0, 0, -37],
   [29, 0, 0, 0, 0, 0, 0, -31, -32, -33, -34, -35, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 8, 9, 10, 11, 12, 13, 0, 45, 0, 0, 0, 0, 0, 0, -38],
   [0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, -32, -33, -34, -35, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -8, 0, 14, 15, 16, 17, 18, 0, 0, 45, 0, 0, 0, 0, 0, -39],
   [0, 0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 31, 0, 0, 0, 0, -33, -34, -35, -36, 0, 0, 0, 0, 0, 0, -3, -9, -14, 0, 19, 20, 21, 22, 0, 0, 0, 45, 0, 0, 0, 0, -40],
   [0, 0, 0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 31, 0, 0, 0, 32, 0, 0, 0, -34, -35, -36, 0, 0, 0, -4, -10, -15, -19, 0, 23, 24, 25, 0, 0, 0, 0, 45, 0, 0, 0, -41],
   [0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 31, 0, 0, 0, 32, 0, 0, 33, 0, 0, -35, -36, 0, -5, -11, -16, -20, -23, 0, 26, 27, 0, 0, 0, 0, 0, 45, 0, 0, -42],
   [0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 31, 0, 0, 0, 32, 0, 0, 33, 0, 34, 0, -36, -6, -12, -17, -21, -24, -26, 0, 28, 0, 0, 0, 0, 0, 0, 45, 0, -43],
   [0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 31, 0, 0, 0, 32, 0, 0, 33, 0, 34, 35, -7, -13, -18, -22, -25, -27, -28, 0, 0, 0, 0, 0, 0, 0, 0, 45, -44],
   [-38, -39, -40, -41, -42, -43, -44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -45, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 29],
   [37, 0, 0, 0, 0, 0, 0, -39, -40, -41, -42, -43, -44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -45, 0, 0, 0, 0, 0, 0, -1, 0, 8, 9, 10, 11, 12, 13, 30],
   [0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, -40, -41, -42, -43, -44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -45, 0, 0, 0, 0, 0, -2, -8, 0, 14, 15, 16, 17, 18, 31],
   [0, 0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 39, 0, 0, 0, 0, -41, -42, -43, -44, 0, 0, 0, 0, 0, 0, 0, 0, 0, -45, 0, 0, 0, 0, -3, -9, -14, 0, 19, 20, 21, 22, 32],
   [0, 0, 0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 0, -42, -43, -44, 0, 0, 0, 0, 0, 0, 0, -45, 0, 0, 0, -4, -10, -15, -19, 0, 23, 24, 25, 33],
   [0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 41, 0, 0, -43, -44, 0, 0, 0, 0, 0, 0, -45, 0, 0, -5, -11, -16, -20, -23, 0, 26, 27, 34],
   [0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 41, 0, 42, 0, -44, 0, 0, 0, 0, 0, 0, -45, 0, -6, -12, -17, -21, -24, -26, 0, 28, 35],
   [0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 39, 0, 0, 0, 40, 0, 0, 41, 0, 42, 43, 0, 0, 0, 0, 0, 0, 0, -45, -7, -13, -18, -22, -25, -27, -28, 0, 36],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 38, 39, 40, 41, 42, 43, 44, -29, -30, -31, -32, -33, -34, -35, -36, 0]]

/-! ## The stored objects are the algebra's own -/

-- bridge: the ten stored tables against the cocycle.
set_option maxHeartbeats 0 in
/-- the stored `L_a` ARE the left multiplications `e_m ↦ ε(a, m) e_(a⊕m)` of the 64, entry by entry, for the ten
Clifford directions `a ∈ {1, …, 8, 16, 32}`. -/
theorem Lten_is_Lm : (ten.all fun a => Mono.eq 6 (Lten a) (Lm 6 a)) = true := by
  decide +kernel

-- bridge: Γ against the eight-fold product of `Gauge/Lorentz.lean`.
set_option maxHeartbeats 0 in
/-- the stored Γ IS `L₁L₂⋯L₈` (`Gam64` of `Gauge/Lorentz.lean`, built from `Lm` alone), entry by entry. -/
theorem Gam_is_Gam64 : Mono.eq 6 Gam Gam64 = true := by
  decide +kernel

-- bridge: the rotations against `H64`.
set_option maxHeartbeats 0 in
/-- the package's rotations `T₁, T₂, T₃` ARE `H64 0, H64 1, H64 2` of `Gauge/Lorentz.lean`, entry by entry. -/
theorem T_is_H64 : ((List.range 3).all fun i => Mono.eq 6 (P0.T i) (H64 i)) = true := by
  decide +kernel

-- bridge: the ℍ′ units against the cocycle transport.
set_option maxHeartbeats 0 in
/-- the stored `J₁, J₂, J₃` ARE the cocycle-transported monomials `Hp 24`, `Hp 40`, `Hp 48`, entry by entry. -/
theorem J_is_Hp : (Mono.eq 6 J1 (Hp 24) && Mono.eq 6 J2 (Hp 40) && Mono.eq 6 J3 (Hp 48)) = true := by
  decide +kernel

-- bridge: ω against the Dirac product.
set_option maxHeartbeats 0 in
/-- the stored ω IS the product `J₁ (T₁J₂)(T₂J₂)(T₃J₂)` of the Dirac set, entry by entry. -/
theorem omega_is_dirac : Mono.eq 6 omega64 P0.diracProd = true := by
  decide +kernel

-- ω against J₃.
set_option maxHeartbeats 0 in
/-- `ω = −J₃`: the spacetime volume element is (minus) the third ℍ′ unit. -/
theorem omega64_eq_neg_J3 : Mono.eq 6 omega64 (sc (-1) J3) = true := by
  decide +kernel

/-! ## ℍ′ -/

-- the three units commute with all ten generators.
set_option maxHeartbeats 0 in
/-- `J₁, J₂, J₃` commute with every one of the ten Clifford generators `L₁ … L₈, L₁₆, L₃₂`: they lie in ℍ′, the
commutant of Cl(0,10) on the 64 (30 commutations, each an identity of 64 × 64 signed permutations). -/
theorem hprime_commutes_clifford10 :
    ((List.range 3).all fun k => ten.all fun a => Mono.commute 6 (P0.j k) (Lten a)) = true := by
  decide +kernel

-- the quaternion relations of ℍ′.
set_option maxHeartbeats 0 in
/-- ℍ′ is a quaternion algebra: `J_k² = −1`, the three anticommute pairwise, and `J₁J₂ = −J₃`. -/
theorem hprime_quaternion :
    ((List.range 3).all fun k => Mono.sqIs 6 (P0.j k) (-1)) = true ∧
      ((List.range 3).all fun k => (List.range 3).all fun l =>
        k == l || Mono.anticomm 6 (P0.j k) (P0.j l)) = true ∧
      Mono.eq 6 (J1.comp J2) (sc (-1) J3) = true := by
  decide +kernel

-- ℍ′ commutes with the rotations.
set_option maxHeartbeats 0 in
/-- each ℍ′ unit commutes with each rotation `T_i` (the rotations lie in Cl(0,10)). -/
theorem hprime_commutes_rotations :
    ((List.range 3).all fun k => (List.range 3).all fun i => Mono.commute 6 (P0.j k) (P0.T i)) = true := by
  decide +kernel

/-! ## The Dirac set and ω -/

-- signature and anticommutation of the Dirac set.
set_option maxHeartbeats 0 in
/-- the Dirac set `{J₁, T₁J₂, T₂J₂, T₃J₂}`: squares `−1, +1, +1, +1` (signature (−,+,+,+): one time, three space
directions), pairwise anticommuting — a Cl(3,1) inside End(ℝ⁶⁴). -/
theorem dirac_signature :
    (Mono.sqIs 6 (P0.dirac 0) (-1) && Mono.sqIs 6 (P0.dirac 1) 1 && Mono.sqIs 6 (P0.dirac 2) 1 &&
        Mono.sqIs 6 (P0.dirac 3) 1) = true ∧
      ((List.range 4).all fun k => (List.range 4).all fun l =>
        k == l || Mono.anticomm 6 (P0.dirac k) (P0.dirac l)) = true := by
  decide +kernel

-- ω squares to −1 and lies in ℍ′.
set_option maxHeartbeats 0 in
/-- `ω² = −1`, and ω commutes with all ten Clifford generators: ω is a complex structure in ℍ′. -/
theorem omega_sq_and_in_hprime :
    Mono.sqIs 6 omega64 (-1) = true ∧ (ten.all fun a => Mono.commute 6 omega64 (Lten a)) = true := by
  decide +kernel

/-! ## so(1,3) -/

-- squares of rotations and boosts.
set_option maxHeartbeats 0 in
/-- `T_i² = −1` (rotations: compact) and `K_i² = +1` (boosts: `exp(θK) = cosh θ + K sinh θ`, non-compact). -/
theorem rotations_and_boosts_sq :
    ((List.range 3).all fun i => Mono.sqIs 6 (P0.T i) (-1) && Mono.sqIs 6 (P0.K i) 1) = true := by
  decide +kernel

-- the boost–boost relation.
set_option maxHeartbeats 0 in
/-- `K_iK_j = −T_iT_j` for all `i, j`; hence `[K_i, K_j] = −[T_i, T_j]`: two boosts close on a rotation with the
Lorentzian sign. -/
theorem boost_boost :
    ((List.range 3).all fun i => (List.range 3).all fun j =>
      Mono.eq 6 ((P0.K i).comp (P0.K j)) (sc (-1) ((P0.T i).comp (P0.T j)))) = true := by
  decide +kernel

-- the rotation–boost relation.
set_option maxHeartbeats 0 in
/-- `T_iK_j = ω T_iT_j` and `K_jT_i = ω T_jT_i` for all `i, j`; hence `[T_i, K_j] = ω[T_i, T_j]`: the boosts turn
under rotations as the rotations do (a vector). -/
theorem rot_boost :
    ((List.range 3).all fun i => (List.range 3).all fun j =>
      Mono.eq 6 ((P0.T i).comp (P0.K j)) (omega64.comp ((P0.T i).comp (P0.T j))) &&
        Mono.eq 6 ((P0.K j).comp (P0.T i)) (omega64.comp ((P0.T j).comp (P0.T i)))) = true := by
  decide +kernel

-- so(1,3) closes.
set_option maxHeartbeats 0 in
/-- so(1,3) closes: for every ordered pair of `T₁, T₂, T₃, K₁, K₂, K₃`, either they commute, or they anticommute
and their product is ± one of the six (bracket `±2 X_k`), as `so13Code` lists. -/
theorem so13_closes :
    ((List.range 6).all fun i => (List.range 6).all fun j => closes P0.so13 (codeAt so13Code i j) i j) = true := by
  decide +kernel

/-! ## so(10), and the two algebras commuting -/

-- the so(10) generators are orthogonal.
set_option maxHeartbeats 0 in
/-- the Gram matrix of the 45 so(10) generators under the trace form `tr(AᵀB)` is `64·I`: they are pairwise
orthogonal and nonzero, hence linearly independent — a 45-dimensional span. -/
theorem so10_gram :
    ((List.range 45).all fun i => (List.range 45).all fun k =>
      inner6 (P0.so10 i) (P0.so10 k) == (if i = k then 64 else 0)) = true := by
  decide +kernel

-- ω commutes with both algebras.
set_option maxHeartbeats 0 in
/-- ω commutes with all six so(1,3) generators and all 45 so(10) generators. -/
theorem omega_commutes_so13_so10 :
    ((List.range 6).all fun i => Mono.commute 6 omega64 (P0.so13 i)) = true ∧
      ((List.range 45).all fun k => Mono.commute 6 omega64 (P0.so10 k)) = true := by
  decide +kernel

-- the heart of link 3: spacetime and internal symmetry commute (270 pairs).
set_option maxHeartbeats 0 in
/-- EVERY so(1,3) generator commutes with EVERY so(10) generator on the 64 (6 × 45 = 270 commutations of 64 × 64
signed permutations): spin × one generation, `so(1,3) ⊕ so(10)` acting on ℝ⁶⁴. -/
theorem so13_commutes_so10 :
    ((List.range 6).all fun i => (List.range 45).all fun k =>
      Mono.commute 6 (P0.so13 i) (P0.so10 k)) = true := by
  decide +kernel

-- non-vacuity: the algebras are not abelian, ℍ′ is not commutative, ω is not ±1.
set_option maxHeartbeats 0 in
/-- NON-VACUITY: two so(10) generators (`L₁L₂`, `L₁L₃`) do NOT commute; two boosts do not; a rotation and a boost
do not; `J₁, J₂` do not; ω has shift 48, so it is not ±1. A zero or scalar matrix would fail each of these. -/
theorem nonvacuous :
    Mono.commute 6 (P0.so10 0) (P0.so10 1) = false ∧ Mono.commute 6 (P0.K 0) (P0.K 1) = false ∧
      Mono.commute 6 (P0.T 0) (P0.K 1) = false ∧ Mono.commute 6 J1 J2 = false ∧ omega64.shift = 48 := by
  decide +kernel

end Realization.Tenet.Generation.Gauge.Lorentz64
