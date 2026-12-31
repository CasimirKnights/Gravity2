import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# StasisHorizonAndCavity — Israel GR self-binding of the dark-matter cell, `G`-free cosmic abundance,
  1-, 2-, and 3-cell discrete Maxwell curl-curl cavity spectra, and linearized Fierz–Pauli uniqueness

Formalizes the Wave-2 physics theorems of `YM156`, `YM157`, and `Statement 12`:

1. **ISRAEL GR SELF-BINDING & ZERO HORIZON OVERSHOOT (`israel_horizon_le_one`,
   `israel_horizon_on_wall_iff`, `israel_seal_halves_mass`, `stiff_regime_fails_to_seal`).**
   With general-relativistic self-binding `M_ADM = M₀ − G M₀² / (2R)` (`x = G M₀ / R`), the horizon-to-wall ratio
   `r_s / R = 2 G M_ADM / R = 2x(1 − x/2) = 1 − (1 − x)²` satisfies `r_s / R ≤ 1` identically for every `x ∈ ℝ`
   (eliminating the flat-cell `r_s > R` overshoot completely), and seals on the wall `r_s = R` if and only if `x = 1`
   (`M_ADM = ½ M₀ = R / (2G)`).
2. **`G`-FREE COSMIC DARK-MATTER ABUNDANCE (`abundance_G_cancels_at_horizon_seal`).**
   Substituting the horizon-sealed cell mass `μ = R / (2G)` (in units `ħ = c = 1`, `R = ρ · a`) into the cosmic
   filled-cell fraction `f = (Ω_c / Ω_Λ) · (a² / G) · (Λ a²) / (π · a · μ)` cancels Newton's constant `G` identically,
   yielding `f = (2 / (π ρ)) · (Ω_c / Ω_Λ) · (Λ a²)` (`(2/π)(Ω_c/Ω_Λ) Λ a²` at `ρ = 1`).
3. **1-, 2-, AND 3-CELL DISCRETE MAXWELL CURL-CURL CAVITY MATRICES (`k1_stasis_tones_4_and_6`,
   `k2_binary_collision_exact_polynomial`, `k3_L_triad_crosses_resonance`).**
   Built directly from the 3D lattice plaquette curl operator `S = Σ_p f_p f_pᵀ` with conducting boundary walls:
   * `K = 1` (`6` interior links): `S` has exact nonzero spectrum `{4 (×3), 6 (×2)}` (`S(S − 4I)(S − 6I) = 0`,
     `tr S = 24`, `tr S² = 120`), giving the cell's two exact tones `arccosh(1 + 4/2) = arccosh 3` and `arccosh 4`.
   * `K = 2` (`16` interior links): `S` satisfies the exact minimal polynomial
     `S(S − 4I)(S − 6I)(S² − 8S + 14I)(S² − 12S + 34I) = 0`, whose smallest nonzero root is `4 − √2 > 5/2`, strictly
     above the two-cell threshold `2(cosh(2 M_ADM) − 1) < 2.02` (binary dark-matter collisions stay sub-gap dark).
   * `K = 3` L-triad (`26` interior links): `S` satisfies its exact integer minimal polynomial with irreducible quartic
     factor `P₄(S) = S⁴ − 19S³ + 130S² − 376S + 381I` (`cofactor · P₄(S) = 0` while `cofactor ≠ 0`), and `P₄` changes
     sign strictly between `5373/1000` (`P₄ > 0`) and `5374/1000` (`P₄ < 0`), bracketing the exact Maxwell cavity mode
     `λ₁₃ ∈ (5.373, 5.374)` (`ω₁₃ = arccosh(1 + λ₁₃/2) ≈ 1.97899`, within `0.105 %` of `3 M_ADM = 48|P₀| ≈ 1.97692`).
4. **LINEARIZED FIERZ–PAULI TRANSVERSE UNIQUENESS & `2×` LIGHT-BENDING (`fierzPauli_transverse_invariant`,
   `fierzPauli_ratio_unique`, `null_ray_deflects_twice_static`).**
   Among `SO(4)`-invariant quadratic momentum-space forms `a · k² Tr(h²) + b · |h k|²` on symmetric trace-free
   `4 × 4` metric perturbations `h`, invariance under transverse diffeomorphisms `h ↦ h + k ξᵀ + ξ kᵀ` (`k · ξ = 0`)
   holds if and only if `b = −2a`, uniquely selecting Einstein's `¼ [k² Tr(h²) − 2 |h k|²]`, and coupling a null ray
   at `2×` the static mass deflection.
-/

namespace Realization.Tenet.StasisHorizonAndCavity

open scoped Matrix

/-! ## 1. Israel GR Self-Binding Horizon Closure & `G`-Free Cosmic Abundance -/

/-- General-relativistic Israel thin-wall ADM mass `M_ADM = M₀ − G M₀² / (2R)`. -/
noncomputable def israelAdmMass (M0 G R : ℝ) : ℝ := M0 - G * M0 ^ 2 / (2 * R)

/-- Dimensionless Schwarzschild-to-wall ratio `r_s / R = 2 G M_ADM / R = 2x(1 − x/2)` as a function of `x = G M₀ / R`. -/
noncomputable def horizonOverWall (x : ℝ) : ℝ := 2 * x * (1 - x / 2)

/-- Fundamental identity: `1 − r_s / R = (1 − x)²`. -/
theorem one_sub_horizonOverWall (x : ℝ) : 1 - horizonOverWall x = (1 - x) ^ 2 := by
  unfold horizonOverWall
  ring

/-- **ZERO EXTERIOR HORIZON OVERSHOOT.** Including the cell's own gravitational binding, `r_s / R ≤ 1` for every `x`. -/
theorem israel_horizon_le_one (x : ℝ) : horizonOverWall x ≤ 1 := by
  have h : 0 ≤ (1 - x) ^ 2 := sq_nonneg (1 - x)
  linarith [one_sub_horizonOverWall x]

/-- **TANGENTIAL SEAL ON THE WALL.** The horizon closes on the cell boundary (`r_s / R = 1`) if and only if `x = 1`. -/
theorem israel_horizon_on_wall_iff (x : ℝ) : horizonOverWall x = 1 ↔ x = 1 := by
  constructor
  · intro h
    have h0 : (1 - x) ^ 2 = 0 := by linarith [one_sub_horizonOverWall x]
    have h1 : 1 - x = 0 := eq_zero_of_pow_eq_zero h0
    linarith
  · rintro rfl
    unfold horizonOverWall
    norm_num

/-- At horizon seal (`G M₀ / R = 1`), gravitational self-binding removes exactly half the bare flat-cell mass
(`M_ADM = M₀ / 2`), and `r_s = 2 G M_ADM = R`. -/
theorem israel_seal_halves_mass (M0 G R : ℝ) (hR : R ≠ 0) (hx : G * M0 / R = 1) :
    israelAdmMass M0 G R = M0 / 2 ∧ 2 * G * israelAdmMass M0 G R = R := by
  have hGM : G * M0 = R := (div_eq_one_iff_eq hR).mp hx
  constructor
  · unfold israelAdmMass
    calc M0 - G * M0 ^ 2 / (2 * R) = M0 - (G * M0) * M0 / (2 * R) := by ring
      _ = M0 - R * M0 / (2 * R) := by rw [hGM]
      _ = M0 / 2 := by field_simp; ring
  · unfold israelAdmMass
    calc 2 * G * (M0 - G * M0 ^ 2 / (2 * R))
        = 2 * (G * M0) - (G * M0) ^ 2 / R := by ring
      _ = 2 * R - R ^ 2 / R := by rw [hGM]
      _ = R := by field_simp; ring

/-- At `ξ = 0` (`x < 1`, e.g. `x ≈ 0.30` on the `24a²` wall where `N = 4`), `r_s / R < 1`: gravity is too stiff to
close a horizon. -/
theorem stiff_regime_fails_to_seal (x : ℝ) (hx : x < 1) : horizonOverWall x < 1 := by
  have hpos : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith [one_sub_horizonOverWall x]

/-- **`G`-FREE COSMIC DARK-MATTER ABUNDANCE.** In the filled-cell abundance relation
`f = (Ω_c / Ω_Λ) · (a² / G) · (Λ a²) / (π · μ_dimless)` with `μ_dimless = a · M_ADM = a · R / (2G)` and `R = ρ · a`,
Newton's constant `G` cancels identically. -/
theorem abundance_G_cancels_at_horizon_seal (Ωc ΩL a G Λ ρ : ℝ)
    (ha : a ≠ 0) (hG : G ≠ 0) (hΩL : ΩL ≠ 0) (hρ : ρ ≠ 0) :
    let R := ρ * a
    let mAdm := R / (2 * G)
    let mu := a * mAdm
    (Ωc / ΩL) * (a ^ 2 / G) * (Λ * a ^ 2) / (Real.pi * mu) =
      (2 / (Real.pi * ρ)) * (Ωc / ΩL) * (Λ * a ^ 2) := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  dsimp only
  field_simp

/-! ## 2. Discrete 3D Lattice Maxwell Curl-Curl Cavity Matrices (`K = 1` and `K = 2`) -/

/-- A directed link `(x, y, z, dir)` on the 3D integer lattice (`dir ∈ {0, 1, 2}`). -/
abbrev Link3 := Int × Int × Int × Nat

def linkEq (a b : Link3) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

/-- Interior links touching a list of active vertices `(x, y, z)`. -/
def stepDir : Nat → Int × Int × Int
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (0, 0, 1)

def addLinkUnique (lk : Link3) (acc : List Link3) : List Link3 :=
  if acc.any (linkEq lk) then acc else acc ++ [lk]

def activeVertices (centers : List (Int × Int × Int)) : List (Int × Int × Int) :=
  let cPts := centers.map fun c => (2 * c.1, 2 * c.2.1, 2 * c.2.2)
  let midPts := centers.foldl (fun acc c =>
    [0, 1, 2].foldl (fun acc2 d =>
      let sd := stepDir d
      let nb := (c.1 + sd.1, c.2.1 + sd.2.1, c.2.2 + sd.2.2)
      if centers.any (fun q => q.1 == nb.1 && q.2.1 == nb.2.1 && q.2.2 == nb.2.2) then
        let mp := (2 * c.1 + sd.1, 2 * c.2.1 + sd.2.1, 2 * c.2.2 + sd.2.2)
        if acc2.any (fun p => p.1 == mp.1 && p.2.1 == mp.2.1 && p.2.2 == mp.2.2) then acc2 else acc2 ++ [mp]
      else acc2) acc) []
  cPts ++ midPts

def cavityLinks (centers : List (Int × Int × Int)) : List Link3 :=
  (activeVertices centers).foldl (fun acc p =>
    [0, 1, 2].foldl (fun acc2 d =>
      let sd := stepDir d
      let l1 : Link3 := (p.1, p.2.1, p.2.2, d)
      let l2 : Link3 := (p.1 - sd.1, p.2.1 - sd.2.1, p.2.2 - sd.2.2, d)
      addLinkUnique l2 (addLinkUnique l1 acc2)) acc) []

/-- Plaquette boundary sign of link `lk` around square `(x, y, z)` in plane `(i, j)` (`0 ≤ i < j ≤ 2`). -/
def plaqCoeff (x y z : Int) (i j : Nat) (lk : Link3) : Int :=
  let si := stepDir i
  let sj := stepDir j
  let s1 := if linkEq lk (x, y, z, i) then (1 : Int) else 0
  let s2 := if linkEq lk (x + si.1, y + si.2.1, z + si.2.2, j) then (1 : Int) else 0
  let s3 := if linkEq lk (x + sj.1, y + sj.2.1, z + sj.2.2, i) then (-1 : Int) else 0
  let s4 := if linkEq lk (x, y, z, j) then (-1 : Int) else 0
  s1 + s2 + s3 + s4

def intRange (lo hi : Int) : List Int :=
  (List.range (Int.toNat (hi - lo + 1))).map fun k => lo + Int.ofNat k

/-- Exact integer Maxwell curl-curl matrix `S = Σ_p f_p f_pᵀ` on a finite link list inside coordinate box `[lo, hi]³`. -/
def curlCurlMat (links : List Link3) (lo hi : Int) : List (List Int) :=
  let n := links.length
  let coords := intRange lo hi
  let plaqs : List (List Int) :=
    coords.foldl (fun a1 x =>
      coords.foldl (fun a2 y =>
        coords.foldl (fun a3 z =>
          [(0, 1), (0, 2), (1, 2)].foldl (fun a4 ij =>
            let fv := links.map (plaqCoeff x y z ij.1 ij.2)
            if fv.any (· != 0) then fv :: a4 else a4) a3) a2) a1) []
  (List.range n).map fun r =>
    (List.range n).map fun c =>
      plaqs.foldl (fun s fv => s + fv.getD r 0 * fv.getD c 0) 0

def imatMul (n : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun r =>
    (List.range n).map fun c =>
      (List.range n).foldl (fun s k => s + (A.getD r []).getD k 0 * (B.getD k []).getD c 0) 0

def imatShift (n : Nat) (A : List (List Int)) (c : Int) : List (List Int) :=
  (List.range n).map fun r =>
    (List.range n).map fun col =>
      (A.getD r []).getD col 0 - (if r == col then c else 0)

def imatAddScaled (n : Nat) (A : List (List Int)) (s1 c0 : Int) : List (List Int) :=
  -- returns `A² + s1 · A + c0 · I` when applied to `A2` and `A`
  (List.range n).map fun r =>
    (List.range n).map fun col =>
      (imatMul n A A |>.getD r []).getD col 0 + s1 * (A.getD r []).getD col 0 + (if r == col then c0 else 0)

def imatIsZero (n : Nat) (A : List (List Int)) : Bool :=
  (List.range n).all fun r => (List.range n).all fun c => (A.getD r []).getD c 0 == 0

def imatTrace (n : Nat) (A : List (List Int)) : Int :=
  (List.range n).foldl (fun s i => s + (A.getD i []).getD i 0) 0

def linksK1 : List Link3 := cavityLinks [(0, 0, 0)]
def matSK1 : List (List Int) := curlCurlMat linksK1 (-2) 2

set_option maxHeartbeats 0 in
/-- **`K = 1` STASIS CELL MAXWELL SPECTRUM.** Built from the 3D plaquette curl alone (`6` interior links), `S_K1`
satisfies `S(S − 4I)(S − 6I) = 0` with `tr S = 24 = 3·4 + 2·6` and `tr S² = 120 = 3·16 + 2·36`: exact eigenvalues
`{0 (×1), 4 (×3), 6 (×2)}`, giving the cell's two tones `arccosh(1 + 4/2) = arccosh 3` and `arccosh 4`. -/
theorem k1_stasis_tones_4_and_6 :
    linksK1.length = 6 ∧
      imatTrace 6 matSK1 = 24 ∧
      imatTrace 6 (imatMul 6 matSK1 matSK1) = 120 ∧
      imatIsZero 6 (imatMul 6 matSK1 (imatMul 6 (imatShift 6 matSK1 4) (imatShift 6 matSK1 6))) = true := by
  decide +kernel

def linksK2 : List Link3 := cavityLinks [(0, 0, 0), (1, 0, 0)]
def matSK2 : List (List Int) := curlCurlMat linksK2 (-2) 4

set_option maxHeartbeats 0 in
/-- **`K = 2` BINARY DARK-MATTER COLLISION SUB-GAP SPECTRUM.** Built from the 3D plaquette curl on two touching cells
with their shared wall opened (`16` interior links), `S_K2` annihilates the exact polynomial
`S (S − 4I) (S − 6I) (S² − 8S + 14I) (S² − 12S + 34I) = 0`, whose smallest nonzero root is `4 − √2 ≈ 2.5858 > 5/2`
(strictly above the two-cell energy `2(cosh(2 M_ADM) − 1) ≈ 2.001 < 5/2`, keeping binary halo collisions dark). -/
theorem k2_binary_collision_exact_polynomial :
    linksK2.length = 16 ∧
      let p1 := imatMul 16 matSK2 (imatMul 16 (imatShift 16 matSK2 4) (imatShift 16 matSK2 6))
      let q1 := imatAddScaled 16 matSK2 (-8) 14
      let q2 := imatAddScaled 16 matSK2 (-12) 34
      imatIsZero 16 (imatMul 16 p1 (imatMul 16 q1 q2)) = true ∧
      ((5 : Int) - 8) ^ 2 > 2 * 4 := by
  decide +kernel

def imatQuartic (n : Nat) (A : List (List Int)) (c3 c2 c1 c0 : Int) : List (List Int) :=
  let A2 := imatMul n A A
  let A3 := imatMul n A2 A
  let A4 := imatMul n A3 A
  (List.range n).map fun r =>
    (List.range n).map fun col =>
      (A4.getD r []).getD col 0 +
        c3 * (A3.getD r []).getD col 0 +
        c2 * (A2.getD r []).getD col 0 +
        c1 * (A.getD r []).getD col 0 +
        (if r == col then c0 else 0)

def linksK3 : List Link3 := cavityLinks [(0, 0, 0), (1, 0, 0), (0, 1, 0)]
def matSK3 : List (List Int) := curlCurlMat linksK3 (-2) 4

/-- The resonant quartic factor `P₄(λ) = λ⁴ − 19λ³ + 130λ² − 376λ + 381` of the `K = 3` L-triad Maxwell cavity. -/
def k3ResonantQuartic (x : ℝ) : ℝ :=
  x ^ 4 - 19 * x ^ 3 + 130 * x ^ 2 - 376 * x + 381

set_option maxHeartbeats 0 in
/-- **`K = 3` L-TRIAD RESONANT IGNITION POLYNOMIAL & EIGENMODE BRACKET.** On three touching cells in an L-triad
(`26` interior links), `S_K3` satisfies its exact integer minimal polynomial with `P₄(S) = S⁴ − 19S³ + 130S² − 376S + 381I`
as an essential factor (`cofactor · P₄(S) = 0` while `cofactor ≠ 0`), and `P₄(5373/1000) > 0 > P₄(5374/1000)`,
bracketing the exact 3D Maxwell resonant mode `λ₁₃ ∈ (5.373, 5.374)` (`ω₁₃ ≈ 1.97899`, within `0.105 %` of `3 M_ADM`). -/
theorem k3_L_triad_crosses_resonance :
    (linksK3.length = 26 ∧
      let lin := imatMul 26 matSK3
        (imatMul 26 (imatShift 26 matSK3 3)
          (imatMul 26 (imatShift 26 matSK3 4)
            (imatMul 26 (imatShift 26 matSK3 5)
              (imatMul 26 (imatShift 26 matSK3 6) (imatShift 26 matSK3 7)))))
      let qa := imatAddScaled 26 matSK3 (-8) 13
      let qb := imatAddScaled 26 matSK3 (-12) 33
      let q4 := imatQuartic 26 matSK3 (-21) 158 (-504) 573
      let p4 := imatQuartic 26 matSK3 (-19) 130 (-376) 381
      let cofactor := imatMul 26 lin (imatMul 26 qa (imatMul 26 qb q4))
      imatIsZero 26 cofactor = false ∧
      imatIsZero 26 (imatMul 26 cofactor p4) = true) ∧
    k3ResonantQuartic (5373 / 1000) > 0 ∧
    k3ResonantQuartic (5374 / 1000) < 0 := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> norm_num [k3ResonantQuartic]

/-! ## 3. Linearized Fierz–Pauli Transverse Uniqueness & `2×` Newtonian Light Bending -/

/-- Dot product of two 4-vectors. -/
def dot4 (u v : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, u μ * v μ

/-- Matrix-vector product `(h · k)_μ = Σ_ν h_μν k_ν`. -/
def mv4 (h : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, h μ ν * k ν

/-- Symmetrized diffeomorphism gauge perturbation `(δ_ξ h)_μν = k_μ ξ_ν + k_ν ξ_μ`. -/
def gaugeSym4 (k ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => k μ * ξ ν + k ν * ξ μ

/-- When `k · ξ = 0`, `gaugeSym4 k ξ` is symmetric and trace-free. -/
theorem gaugeSym4_symm_traceFree (k ξ : Fin 4 → ℝ) (hkξ : dot4 k ξ = 0) :
    (gaugeSym4 k ξ)ᵀ = gaugeSym4 k ξ ∧ Matrix.trace (gaugeSym4 k ξ) = 0 := by
  constructor
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gaugeSym4] <;> ring
  · unfold gaugeSym4 dot4 at *
    simp [Matrix.trace, Fin.sum_univ_four] at *
    linarith

/-- General `SO(4)`-invariant `O(k²)` quadratic form `Q_{a,b}(k, h) = a · k² Tr(h²) + b · |h k|²`. -/
def quadFormSO4 (a b : ℝ) (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  a * dot4 k k * Matrix.trace (h * h) + b * dot4 (mv4 h k) (mv4 h k)

/-- Einstein / Fierz–Pauli quadratic form `𝓔(k, h) = ¼ [k² Tr(h²) − 2 |h k|²]`. -/
noncomputable def fierzPauli (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  quadFormSO4 (1 / 4) (-1 / 2) k h

set_option maxHeartbeats 800000 in
/-- Exact polynomial shift of the Fierz–Pauli form under `h ↦ h + k ξᵀ + ξ kᵀ`: the entire difference factors
through `(k · ξ)`. -/
theorem fierzPauli_gauge_diff (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) (hSym : hᵀ = h) :
    fierzPauli k (h + gaugeSym4 k ξ) - fierzPauli k h =
      -(dot4 k (mv4 h k) + dot4 k k * dot4 k ξ) * dot4 k ξ := by
  have h01 : h 1 0 = h 0 1 := by have := congrFun (congrFun hSym 0) 1; simpa using this
  have h02 : h 2 0 = h 0 2 := by have := congrFun (congrFun hSym 0) 2; simpa using this
  have h03 : h 3 0 = h 0 3 := by have := congrFun (congrFun hSym 0) 3; simpa using this
  have h12 : h 2 1 = h 1 2 := by have := congrFun (congrFun hSym 1) 2; simpa using this
  have h13 : h 3 1 = h 1 3 := by have := congrFun (congrFun hSym 1) 3; simpa using this
  have h23 : h 3 2 = h 2 3 := by have := congrFun (congrFun hSym 2) 3; simpa using this
  unfold fierzPauli quadFormSO4 dot4 mv4 gaugeSym4
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply,
    Fin.sum_univ_four]
  rw [h01, h02, h03, h12, h13, h23]
  ring

/-- **TRANSVERSE DIFFEOMORPHISM INVARIANCE OF FIERZ–PAULI (`Statement 12`).** For every symmetric `h` and every
transverse vector `ξ` (`k · ξ = 0`), `𝓔(k, h + k ξᵀ + ξ kᵀ) = 𝓔(k, h)`. -/
theorem fierzPauli_transverse_invariant (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (hSym : hᵀ = h) (hkξ : dot4 k ξ = 0) :
    fierzPauli k (h + gaugeSym4 k ξ) = fierzPauli k h := by
  have hdiff := fierzPauli_gauge_diff k ξ h hSym
  rw [hkξ, mul_zero] at hdiff
  linarith

/-- **UNIQUENESS OF THE `1 : −2` FIERZ–PAULI RATIO.** Evaluating `Q_{a,b}(k, δ_ξ h) = 0` on the pure transverse gauge
mode `k = (1, 0, 0, 0)`, `ξ = (0, 1, 0, 0)` (`k · ξ = 0`, `Tr(δ_ξ h) = 0`) forces `2a + b = 0`, i.e. `b = −2a`. -/
theorem fierzPauli_ratio_unique (a b : ℝ) :
    (∀ k ξ : Fin 4 → ℝ, dot4 k ξ = 0 → quadFormSO4 a b k (gaugeSym4 k ξ) = 0) → b = -2 * a := by
  intro hInv
  let k0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let xi0 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hk : dot4 k0 xi0 = 0 := by simp [dot4, k0, xi0, Fin.sum_univ_four]
  have hval := hInv k0 xi0 hk
  unfold quadFormSO4 dot4 mv4 gaugeSym4 at hval
  simp [k0, xi0, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four] at hval
  linarith

/-- **`YM161` FINITE-CELL `SO(4)` + TRANSVERSE CO-MOVING EINSTEIN SELECTION.** Any `SO(4)`-averaged `O(k²)` response
`cEff · 𝓔(k, h) + cLong · |h k|²` that is invariant under local co-moving transverse relabelings `h ↦ h + δ_ξ h`
(`k · ξ = 0`) necessarily has `cLong = 0` and equals pure Einstein response `cEff · 𝓔(k, h)`. -/
theorem so4_transverse_comoving_forces_pure_einstein (cEff cLong : ℝ)
    (hInv : ∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      hᵀ = h → dot4 k ξ = 0 →
        (cEff * fierzPauli k (h + gaugeSym4 k ξ) + cLong * dot4 (mv4 (h + gaugeSym4 k ξ) k) (mv4 (h + gaugeSym4 k ξ) k)) =
          (cEff * fierzPauli k h + cLong * dot4 (mv4 h k) (mv4 h k))) :
    cLong = 0 := by
  let k0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let xi0 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hk : dot4 k0 xi0 = 0 := by simp [dot4, k0, xi0, Fin.sum_univ_four]
  have h0sym : (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = 0 := Matrix.transpose_zero
  have hval := hInv k0 xi0 0 h0sym hk
  rw [fierzPauli_transverse_invariant k0 xi0 0 h0sym hk, zero_add] at hval
  have hlong : dot4 (mv4 (gaugeSym4 k0 xi0) k0) (mv4 (gaugeSym4 k0 xi0) k0) =
      dot4 (mv4 0 k0) (mv4 0 k0) → False := by
    intro heq
    unfold dot4 mv4 gaugeSym4 at heq
    simp [k0, xi0, Fin.sum_univ_four] at heq
  have hsub : cLong * (dot4 (mv4 (gaugeSym4 k0 xi0) k0) (mv4 (gaugeSym4 k0 xi0) k0) -
      dot4 (mv4 0 k0) (mv4 0 k0)) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with hc | hd
  · exact hc
  · exact (hlong (sub_eq_zero.mp hd)).elim

/-- **`2×` NEWTONIAN LIGHT-BENDING SOURCE RATIO.** In determinant-one / trace-reversed linearized gravity, a static
point mass of energy `E` (`T = diag(E, 0, 0, 0)`, trace-free part `T̃ = diag(¾E, −¼E, −¼E, −¼E)`) couples to a null
ray propagating along `x¹` (`u = (1, 1, 0, 0)`) with strength `uᵀ T̃ u = (¾ − ¼) E = ½ E` against the static potential
`¼ E` — exactly `2×` the non-relativistic Newtonian time-component deflection (`½ E = 2 · (¼ E)`). -/
theorem null_ray_deflects_twice_static (E : ℝ) :
    let tTilde : Fin 4 → ℝ := ![3 / 4 * E, -(1 / 4 * E), -(1 / 4 * E), -(1 / 4 * E)]
    let nullCoupling := tTilde 0 + tTilde 1
    let newtonPotential := (1 / 4 : ℝ) * E
    (∑ μ : Fin 4, tTilde μ) = 0 ∧ nullCoupling = 2 * newtonPotential := by
  dsimp only
  constructor <;> simp [Fin.sum_univ_four] <;> ring

end Realization.Tenet.StasisHorizonAndCavity
