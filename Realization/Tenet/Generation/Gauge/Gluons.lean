import Realization.Tenet.Generation.Gauge.Base

/-!
# Gauge / Gluons — `su(3)_c` = the derivations of 𝕊 that fix `e_7`

Eight integer bivector combinations `X_0 … X_7` (inside `span{L_a L_b : a < b ≤ 7} = spin(7)`):
* each is a DERIVATION of the sedenion algebra, `X(e_i e_j) = X(e_i) e_j + e_i X(e_j)`
  (`gluons_are_derivations`, all 256 pairs, in matrix form `X L_i = L_{X e_i} + L_i X`),
* each kills `1 = e_0` and `e_7` (`gluons_fix_e0_e7`),
* they close with integer structure constants (`su3_closes`); they are linearly independent (their trace Gram matrix
  is invertible, `gluon_gram_invertible`) and contain a Chevalley–Serre system of `sl(3, ℂ)` (`gluons_sl3_cartan`,
  `gluons_sl3_serre`); that they span every derivation fixing `e₇` is not stated in Lean,
* their Casimir `Cas = Σ K_ab X_a X_b` (`K = 144·κ⁻¹`, integer) has spectrum `{0 ×4, 64 ×12}`:
  four colour singlets, twelve colour-triplet states (`cas_spectrum`).
These are the gluons: the sedenion's own symmetries, not an external choice.
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

def X : ℕ → Mat
  | 0 => madd (biv 1 6) (biv 2 5)
  | 1 => madd (msmul (-1) (biv 1 5)) (biv 2 6)
  | 2 => madd (biv 1 6) (biv 3 4)
  | 3 => madd (biv 2 4) (biv 3 5)
  | 4 => madd (msmul (-1) (biv 1 4)) (biv 3 6)
  | 5 => madd (msmul (-1) (biv 2 3)) (biv 4 5)
  | 6 => madd (biv 1 3) (biv 4 6)
  | _ => madd (biv 1 2) (biv 5 6)

/-- `L_{D e_i} = Σ_r D[r,i] L_r`: left multiplication by the image of `e_i`. -/
def Limage (D : Mat) (i : ℕ) : Mat :=
  (List.range 16).foldl (fun acc r => madd acc (msmul (entry D r i) (Lmat r))) mzero

/-- the derivation law in matrix form, for all `i`: `D L_i = L_{D e_i} + L_i D`. -/
def isDerivation (D : Mat) : Bool :=
  (List.range 16).all fun i => decide (mmul D (Lmat i) = madd (Limage D i) (mmul (Lmat i) D))

set_option maxHeartbeats 0 in
theorem gluons_are_derivations : ((List.range 8).all fun k => isDerivation (X k)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gluons_fix_e0_e7 :
    ((List.range 8).all fun k =>
      decide (mcol (X k) 0 = List.replicate 16 0 ∧ mcol (X k) 7 = List.replicate 16 0)) = true := by
  decide +kernel

/-- the structure constants `[X_a, X_b] = Σ_c f_abc X_c`, `a < b` (28 rows). -/
def fconst : List (ℕ × ℕ × List ℤ) :=
  [(0,1,[0,0,0,0,0,0,0,4]), (0,2,[0,0,0,0,0,0,0,0]), (0,3,[0,0,0,0,0,-2,0,0]), (0,4,[0,0,0,0,0,0,2,0]),
   (0,5,[0,0,0,2,0,0,0,0]), (0,6,[0,0,0,0,-2,0,0,0]), (0,7,[0,-4,0,0,0,0,0,0]), (1,2,[0,0,0,0,0,0,0,-2]),
   (1,3,[0,0,0,0,0,0,-2,0]), (1,4,[0,0,0,0,0,-2,0,0]), (1,5,[0,0,0,0,2,0,0,0]), (1,6,[0,0,0,2,0,0,0,0]),
   (1,7,[4,0,0,0,0,0,0,0]), (2,3,[0,0,0,0,0,2,0,0]), (2,4,[0,0,0,0,0,0,4,0]), (2,5,[0,0,0,-2,0,0,0,0]),
   (2,6,[0,0,0,0,-4,0,0,0]), (2,7,[0,-2,0,0,0,0,0,0]), (3,4,[0,0,0,0,0,0,0,2]), (3,5,[-4,0,4,0,0,0,0,0]),
   (3,6,[0,-2,0,0,0,0,0,0]), (3,7,[0,0,0,0,-2,0,0,0]), (4,5,[0,-2,0,0,0,0,0,0]), (4,6,[0,0,4,0,0,0,0,0]),
   (4,7,[0,0,0,2,0,0,0,0]), (5,6,[0,0,0,0,0,0,0,2]), (5,7,[0,0,0,0,0,0,-2,0]), (6,7,[0,0,0,0,0,2,0,0])]

def lincomb (c : List ℤ) : Mat :=
  (List.range 8).foldl (fun acc k => madd acc (msmul ((c.getD k 0 : ℤ) : GI) (X k))) mzero

set_option maxHeartbeats 0 in
theorem su3_closes :
    (fconst.all fun t => decide (mcomm (X t.1) (X t.2.1) = lincomb t.2.2)) = true := by decide +kernel

/-- the quadratic Casimir with `K = 144·κ⁻¹` (κ the Killing form of the `X` basis). -/
def Cas : Mat :=
  madd (madd (madd (madd (msmul (-4) (mmul (X 0) (X 0))) (msmul (-3) (mmul (X 1) (X 1))))
    (madd (msmul (-4) (mmul (X 2) (X 2))) (msmul (-3) (mmul (X 3) (X 3)))))
    (madd (madd (msmul (-3) (mmul (X 4) (X 4))) (msmul (-3) (mmul (X 5) (X 5))))
      (madd (msmul (-3) (mmul (X 6) (X 6))) (msmul (-3) (mmul (X 7) (X 7))))))
    (msmul 2 (madd (mmul (X 0) (X 2)) (mmul (X 2) (X 0))))

set_option maxHeartbeats 0 in
theorem cas_central : ((List.range 8).all fun k => decide (mcomm Cas (X k) = mzero)) = true := by
  decide +kernel

-- `Cas (Cas − 64) = 0` and `tr Cas = 768 = 12·64`: four singlets, twelve triplet states.
set_option maxHeartbeats 0 in
theorem cas_spectrum : mmul Cas (msub Cas (msmul 64 mI)) = mzero ∧ mtrace Cas = 768 := by
  decide +kernel

/-! ## Independence and the identification as `su(3)` (audit 2026-12-16, draft D6; rows P19, T1)

* `gluon_gram`, `gluon_gram_invertible`: the trace form `tr(X_a X_b)` on the eight gluons is the matrix `gluonGram`
  (−32 on the diagonal, −16 for the pair (X₀, X₂)), and `gluonGram · gluonGramInv = 96·1`. So the eight are linearly
  independent over ℂ: `Σ c_a X_a = 0` would give `Σ_a c_a tr(X_a X_b) = 0` for every `b`, hence `c = 0` (this last step
  is linear algebra, not stated as a theorem). `gluonGramInv` is the coefficient matrix `K` of `Cas`.
* `gluons_sl3_cartan`, `gluons_sl3_serre`: with `E₁ = X₁ + iX₇`, `F₁ = X₁ − iX₇`, `E₂ = X₃ + iX₅`, `F₂ = X₃ − iX₅`,
  `H_i = [E_i, F_i]`, the Chevalley–Serre relations of `sl(3, ℂ)` hold with Cartan matrix `−16·(2, −1; −1, 2)`; after
  rescaling `h_i = −H_i/16`, `f_i = −F_i/16` they are the standard ones. By Serre's theorem (not in Lean) the complex span
  of the gluons, eight-dimensional by the Gram matrix, is `sl(3, ℂ)`; the trace form is negative definite on the real
  span (the diagonal −32 and the block (−32, −16; −16, −32) of determinant 768), so the real span is the compact form
  `su(3)`.
* Not stated: that every derivation of 𝕊 fixing `e₇` is a combination of the `X_a` (the span over all derivations). -/

/-- the gluons' trace Gram matrix: `tr(X_a X_b) = −32` for `a = b`, `−16` for `{a, b} = {0, 2}`, 0 otherwise. -/
def gluonGram (a b : ℕ) : ℤ :=
  if a = b then -32 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then -16 else 0

/-- 96 times the inverse of `gluonGram`: −4 at (0, 0) and (2, 2), −3 on the rest of the diagonal, 2 at (0, 2) and (2, 0)
— the coefficients `K` of `Cas`. -/
def gluonGramInv (a b : ℕ) : ℤ :=
  if a = b then (if a = 0 ∨ a = 2 then -4 else -3) else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2 else 0

set_option maxHeartbeats 0 in
/-- the trace form on the eight gluons, entry by entry: `tr(X_a X_b) = gluonGram a b`. -/
theorem gluon_gram :
    ((List.range 8).all fun a => (List.range 8).all fun b =>
      decide (mtrace (mmul (X a) (X b)) = ((gluonGram a b : ℤ) : GI))) = true := by
  decide +kernel

/-- the gluons' Gram matrix is invertible: `gluonGram · gluonGramInv = 96 · 1`. -/
theorem gluon_gram_invertible :
    ((List.range 8).all fun a => (List.range 8).all fun c =>
      ((List.range 8).map fun b => gluonGram a b * gluonGramInv b c).sum == if a = c then 96 else 0) = true := by
  decide

/-- the Chevalley generators of `sl(3, ℂ)` in the complex span of the gluons. -/
def chevE1 : Mat := madd (X 1) (msmul iGI (X 7))
def chevF1 : Mat := madd (X 1) (msmul (-iGI) (X 7))
def chevE2 : Mat := madd (X 3) (msmul iGI (X 5))
def chevF2 : Mat := madd (X 3) (msmul (-iGI) (X 5))
def chevH1 : Mat := mcomm chevE1 chevF1
def chevH2 : Mat := mcomm chevE2 chevF2

set_option maxHeartbeats 0 in
/-- the Cartan relations: `[H₁, H₂] = 0`, `[H_i, E_j] = −16 A_ij E_j`, `[H_i, F_j] = 16 A_ij F_j` with the Cartan matrix
`A = (2, −1; −1, 2)` of `sl(3)`, and `[E₁, F₂] = [E₂, F₁] = 0`. -/
theorem gluons_sl3_cartan :
    mcomm chevH1 chevH2 = mzero ∧
      mcomm chevH1 chevE1 = msmul (-32) chevE1 ∧ mcomm chevH1 chevE2 = msmul 16 chevE2 ∧
      mcomm chevH2 chevE1 = msmul 16 chevE1 ∧ mcomm chevH2 chevE2 = msmul (-32) chevE2 ∧
      mcomm chevH1 chevF1 = msmul 32 chevF1 ∧ mcomm chevH1 chevF2 = msmul (-16) chevF2 ∧
      mcomm chevH2 chevF1 = msmul (-16) chevF1 ∧ mcomm chevH2 chevF2 = msmul 32 chevF2 ∧
      mcomm chevE1 chevF2 = mzero ∧ mcomm chevE2 chevF1 = mzero := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the Serre relations `ad(E_i)² E_j = 0`, `ad(F_i)² F_j = 0` (`i ≠ j`), with `[E₁, E₂] ≠ 0` and `H₁ ≠ 0`, so that the
relations are not satisfied by zero. -/
theorem gluons_sl3_serre :
    mcomm chevE1 (mcomm chevE1 chevE2) = mzero ∧ mcomm chevE2 (mcomm chevE2 chevE1) = mzero ∧
      mcomm chevF1 (mcomm chevF1 chevF2) = mzero ∧ mcomm chevF2 (mcomm chevF2 chevF1) = mzero ∧
      mcomm chevE1 chevE2 ≠ mzero ∧ chevH1 ≠ mzero := by
  decide +kernel

end Realization.Tenet.Generation.Gauge
