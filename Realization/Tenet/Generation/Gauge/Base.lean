import Realization.Tenet.Generation.Readings

/-!
# Gauge / Base — the sedenion left-multiplications as a Clifford algebra on ℂ ⊗ 𝕊

`Lmat a` is left multiplication by `e_a` on 𝕊, read off the cocycle: column `m` carries `ε(a,m)`
at row `a ⊕ m`.  The eight `L_1 … L_8` anticommute and square to −1 (`clifford`): they generate
`Cl(8) ≅ M₁₆(ℝ)` on 𝕊, and over ℤ[i] (Gaussian integers, exact) everything below is a finite matrix
computation decided in the kernel.  `Gam = L_1 ⋯ L_8` is the chirality: `Gam² = 1`, anticommuting
with every `L_a`.
Matrices are lists of lists over `GaussianInt` so the kernel shares intermediate products.
-/

namespace Realization.Tenet.Generation.Gauge

open Realization.Tenet.ZeroDivisorCount (eps)

set_option maxRecDepth 100000

abbrev GI := GaussianInt
abbrev Mat := List (List GI)

def iGI : GI := ⟨0, 1⟩

def transpose (B : Mat) : Mat := (List.range 16).map fun j => B.map fun row => row.getD j 0
def dot (r c : List GI) : GI := (List.zipWith (· * ·) r c).sum
def mmulT (A Bt : Mat) : Mat := A.map fun row => Bt.map fun col => dot row col
def mmul (A B : Mat) : Mat := mmulT A (transpose B)
def madd (A B : Mat) : Mat := List.zipWith (List.zipWith (· + ·)) A B
def msmul (c : GI) (A : Mat) : Mat := A.map fun row => row.map fun x => c * x
def msub (A B : Mat) : Mat := madd A (msmul (-1) B)
def mcomm (A B : Mat) : Mat := msub (mmul A B) (mmul B A)
def mI : Mat := (List.range 16).map fun i => (List.range 16).map fun j => if i = j then 1 else 0
def mzero : Mat := List.replicate 16 (List.replicate 16 0)
def mtrace (A : Mat) : GI := ((List.range 16).map fun i => (A.getD i []).getD i 0).sum
def mcol (A : Mat) (j : ℕ) : List GI := A.map fun row => row.getD j 0
def entry (A : Mat) (r c : ℕ) : GI := (A.getD r []).getD c 0

/-- left multiplication by `e_a` on 𝕊: `e_a e_m = ε(a,m) e_{a⊕m}`. -/
def Lmat (a : ℕ) : Mat :=
  (List.range 16).map fun r => (List.range 16).map fun m =>
    if r = a ^^^ m then ((eps a m 4 : ℤ) : GI) else 0

-- `L_1 … L_8` anticommute and square to −1: `Cl(8)` on 𝕊 (unordered pairs a ≤ b).
set_option maxHeartbeats 0 in
theorem clifford :
    ((List.range 8).all fun a => (List.range 8).all fun b => a > b ||
      decide (madd (mmul (Lmat (a + 1)) (Lmat (b + 1))) (mmul (Lmat (b + 1)) (Lmat (a + 1)))
        = if a = b then msmul (-2) mI else mzero)) = true := by decide +kernel

/-- the chirality `Γ = L_1 L_2 ⋯ L_8`. -/
def Gam : Mat :=
  mmul (Lmat 1) (mmul (Lmat 2) (mmul (Lmat 3) (mmul (Lmat 4)
    (mmul (Lmat 5) (mmul (Lmat 6) (mmul (Lmat 7) (Lmat 8)))))))

set_option maxHeartbeats 0 in
theorem Gam_sq : mmul Gam Gam = mI := by decide +kernel

set_option maxHeartbeats 0 in
theorem Gam_anticomm :
    ((List.range 8).all fun a =>
      decide (madd (mmul Gam (Lmat (a + 1))) (mmul (Lmat (a + 1)) Gam) = mzero)) = true := by
  decide +kernel

/-- a bivector `L_a L_b`. -/
def biv (a b : ℕ) : Mat := mmul (Lmat a) (Lmat b)

end Realization.Tenet.Generation.Gauge
