import Realization.Tenet.Generation.Gauge.StandardModel
import Realization.Tenet.FieldCount

/-!
# Gauge / Yukawa — the Higgs 10 and the unique Yukawa bilinear `16 ⊗ 16 → 10`

The Higgs lives in the vector 10 of so(10), spanned by the ten Clifford directions
`γ_1..γ_8 = L_1..L_8, γ_9 = iΓ, γ_10 = 1`.  Under the Standard-Model algebra (Python, exact):
`10 = (3,1,−⅓) ⊕ (3̄,1,⅓) ⊕ (1,2,½) ⊕ (1,2,−½)`, with the two Higgs DOUBLETS exactly in the weak
quaternion directions `{L_7, L_8, iΓ, 1}` and the two NEUTRAL components in `{L_7, L_8}`:
`H_d = γ_7 + iγ_8` (T₃ = ½, Y = −½), `H_u = γ_7 − iγ_8` (T₃ = −½, Y = ½).

The Yukawa coupling is the so(10)-equivariant symmetric bilinear `b_a(ψ,χ) = ψᵀ C γ_a χ`
(unique up to scale; the nullspace computation is Python).  Here, exactly: `C` is a signed
permutation (`e_m ↦ ±e_{m⊕8}`), every `B_a = C γ_a` is symmetric (`yukawa_symmetric`), and the
ten `B_a` transform as the vector under all twelve Standard-Model generators
(`yukawa_equivariant`: `Mᵀ B_a + B_a M = Σ_b ρ_M[a][b] B_b`, with the vector matrices `ρ_M`).
-/

namespace Realization.Tenet.Generation.Gauge

set_option maxRecDepth 100000

/-- the charge-conjugation-type matrix: `C e_m = ±e_{m⊕8}`, sign −1 on `m ∈ {0, 8}`. -/
def Cmat : Mat :=
  (List.range 16).map fun r => (List.range 16).map fun c =>
    if c = r ^^^ 8 then (if r = 0 ∨ r = 8 then -1 else 1) else 0

/-- the ten Clifford directions of the 10. -/
def gam10 (a : ℕ) : Mat := if a < 8 then Lmat (a + 1) else if a = 8 then msmul iGI Gam else mI

/-- `B_a = C γ_a`: the ten components of the Yukawa bilinear. -/
def B (a : ℕ) : Mat := mmul Cmat (gam10 a)

set_option maxHeartbeats 0 in
theorem yukawa_symmetric : ((List.range 10).all fun a => decide (transpose (B a) = B a)) = true := by
  decide +kernel

/-- the twelve Standard-Model generators. -/
def SMgen (g : ℕ) : Mat := if g < 8 then X g else if g < 11 then A1 (g - 8) else Y12

/-- the vector (10×10) matrices of the twelve generators, as sparse `(row, col, re, im)` lists. -/
def rhoList : ℕ → List (ℕ × ℕ × ℤ × ℤ)
  | 0 => [(0,5,-2,0),(1,4,-2,0),(4,1,2,0),(5,0,2,0)]
  | 1 => [(0,4,2,0),(1,5,-2,0),(4,0,-2,0),(5,1,2,0)]
  | 2 => [(0,5,-2,0),(2,3,-2,0),(3,2,2,0),(5,0,2,0)]
  | 3 => [(1,3,-2,0),(2,4,-2,0),(3,1,2,0),(4,2,2,0)]
  | 4 => [(0,3,2,0),(2,5,-2,0),(3,0,-2,0),(5,2,2,0)]
  | 5 => [(1,2,2,0),(2,1,-2,0),(3,4,-2,0),(4,3,2,0)]
  | 6 => [(0,2,-2,0),(2,0,2,0),(3,5,-2,0),(5,3,2,0)]
  | 7 => [(0,1,-2,0),(1,0,2,0),(4,5,-2,0),(5,4,2,0)]
  | 8 => [(6,7,-2,0),(7,6,2,0),(8,9,-2,0),(9,8,2,0)]
  | 9 => [(6,8,-2,0),(7,9,2,0),(8,6,2,0),(9,7,-2,0)]
  | 10 => [(6,9,-2,0),(7,8,-2,0),(8,7,2,0),(9,6,2,0)]
  | _ => [(0,5,0,-4),(1,4,0,4),(2,3,0,4),(3,2,0,-4),(4,1,0,-4),(5,0,0,4),(6,7,0,6),(7,6,0,-6),(8,9,0,-6),(9,8,0,6)]

def rho (g a b : ℕ) : GI :=
  ((rhoList g).filter fun t => t.1 = a ∧ t.2.1 = b).foldl (fun acc t => acc + ⟨t.2.2.1, t.2.2.2⟩) 0

def rhoAction (g a : ℕ) : Mat :=
  (List.range 10).foldl (fun acc b => madd acc (msmul (rho g a b) (B b))) mzero

-- `Mᵀ B_a + B_a M = Σ_b ρ_M[a][b] B_b` for all twelve generators and all ten components.
set_option maxHeartbeats 0 in
theorem yukawa_equivariant :
    ((List.range 12).all fun g => (List.range 10).all fun a =>
      decide (madd (mmul (transpose (SMgen g)) (B a)) (mmul (B a) (SMgen g)) = rhoAction g a)) = true := by
  decide +kernel

/-! ## The field count read from the objects (audit 2026-12-16, draft D9; rows P26, P27, K1)

* 16 Weyl fermions per generation: `nWeylObj = evenSubsets.card` (the even box subsets, `Spinor.card_evenSubsets`); the
  product-built operators act on `ℂ ⊗ 𝕊` of the same dimension, with a joint eigenbasis of one generation
  (`Masses.eig_species_counts`).
* 12 gauge bosons: `nGaugeObj` is the number of the generators `SMgen 0 … SMgen 11`; their trace Gram matrix is
  `smGramEntry` (`sm_gram_rows_*`) and is invertible (`sm_gram_invertible`), so they are linearly independent; their
  span is closed under the bracket (`su3_closes`, `su2L_relations`, `su3_commutes_su2L`, `su3_commutes_Y`,
  `su2L_commutes_Y`), so the gauge algebra they generate has dimension exactly 12.
* 4 real Higgs components: `nHiggsObj` is the number of directions of the Yukawa 10 on which all eight gluons act as
  zero (`higgsDirs = [6, 7, 8, 9]`); on them `Y12` acts with eigenvalues ±6, `Y = ±½` (`higgs_hypercharge`).
* the one-loop entries `+1, +1, −4` stay inputs, the fields of `FieldCount.OneLoop`.
The threshold `n ≥ 3` and the cancellation `16·3 = 4·12` are then proved on these numbers (`count_pos_iff_obj`,
`cancel_obj`). The step from the count to the sign of Newton's constant is not in Lean. -/

/-- the trace Gram matrix of the twelve generators: the gluon block `gluonGram`, −32 on each weak generator, 480 on the
hypercharge, 0 between different factors. -/
def smGramEntry (a b : ℕ) : ℤ :=
  if a < 8 ∧ b < 8 then gluonGram a b else if a = b then (if a = 11 then 480 else -32) else 0

set_option maxHeartbeats 0 in
/-- the trace form `tr(SMgen a · SMgen b)` for the generators `a = 0 … 5`, entry by entry. -/
theorem sm_gram_rows_0_5 :
    ((List.range 6).all fun a => (List.range 12).all fun b =>
      decide (mtrace (mmul (SMgen a) (SMgen b)) = ((smGramEntry a b : ℤ) : GI))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- the trace form `tr(SMgen a · SMgen b)` for the generators `a = 6 … 11`, entry by entry. -/
theorem sm_gram_rows_6_11 :
    ((List.range 6).all fun a => (List.range 12).all fun b =>
      decide (mtrace (mmul (SMgen (a + 6)) (SMgen b)) = ((smGramEntry (a + 6) b : ℤ) : GI))) = true := by
  decide +kernel

/-- 480 times the inverse of `smGramEntry`. -/
def smGramInv (a b : ℕ) : ℤ :=
  if a < 8 ∧ b < 8 then 5 * gluonGramInv a b else if a = b then (if a = 11 then 1 else -15) else 0

/-- the twelve generators' Gram matrix is invertible: `smGramEntry · smGramInv = 480 · 1`. -/
theorem sm_gram_invertible :
    ((List.range 12).all fun a => (List.range 12).all fun c =>
      ((List.range 12).map fun b => smGramEntry a b * smGramInv b c).sum == if a = c then 480 else 0) = true := by
  decide

/-- the twelve generators of `su(3) ⊕ su(2)_L ⊕ u(1)_Y`. -/
def smGens : List Mat := (List.range 12).map SMgen

/-- the number of gauge bosons: the generators of `SMgen`, independent by `sm_gram_invertible`. -/
def nGaugeObj : ℕ := smGens.length

/-- the number of Weyl fermions per generation: the even subsets of the five boxes. -/
def nWeylObj : ℕ := evenSubsets.card

/-- the directions of the Yukawa 10 on which every gluon acts as zero, `X_gᵀ B_a + B_a X_g = 0` for `g = 0 … 7`. -/
def higgsDirs : List ℕ :=
  (List.range 10).filter fun a =>
    (List.range 8).all fun g => decide (madd (mmul (transpose (X g)) (B a)) (mmul (B a) (X g)) = mzero)

/-- the number of real Higgs components: the colour-singlet directions of the 10. -/
def nHiggsObj : ℕ := higgsDirs.length

set_option maxHeartbeats 0 in
/-- the colour-singlet directions of the 10 are exactly the indices 6, 7, 8, 9 of `gam10`: `L₇`, `L₈`, `iΓ` and `1`
(the weak quaternion directions); the other six carry colour. -/
theorem higgsDirs_eq : higgsDirs = [6, 7, 8, 9] := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- on the four colour-singlet directions the hypercharge acts as `±6i` swaps within (6, 7) and (8, 9), eigenvalues
`12Y = ±6`: the Higgs components carry `Y = ±½`. -/
theorem higgs_hypercharge :
    madd (mmul (transpose Y12) (B 6)) (mmul (B 6) Y12) = msmul ⟨0, 6⟩ (B 7) ∧
      madd (mmul (transpose Y12) (B 7)) (mmul (B 7) Y12) = msmul ⟨0, -6⟩ (B 6) ∧
      madd (mmul (transpose Y12) (B 8)) (mmul (B 8) Y12) = msmul ⟨0, -6⟩ (B 9) ∧
      madd (mmul (transpose Y12) (B 9)) (mmul (B 9) Y12) = msmul ⟨0, 6⟩ (B 8) := by
  decide +kernel

theorem nWeylObj_eq : nWeylObj = 16 := card_evenSubsets

theorem nGaugeObj_eq : nGaugeObj = 12 := by simp [nGaugeObj, smGens]

theorem nHiggsObj_eq : nHiggsObj = 4 := by simp [nHiggsObj, higgsDirs_eq]

/-- **The sign of the count, on the objects.** With the field numbers read from the generation, the gauge generators and
the Higgs directions, and the one-loop entries as named inputs, the count is positive exactly from three
generations on. -/
theorem count_pos_iff_obj (w : FieldCount.OneLoop) (n : ℤ) :
    0 < FieldCount.countW w nWeylObj nHiggsObj nGaugeObj n ↔ 3 ≤ n := by
  rw [FieldCount.countW_eq, nWeylObj_eq, nHiggsObj_eq, nGaugeObj_eq]
  push_cast
  omega

/-- **The cancellation at three generations, on the objects.** `3·nWeylObj·wF + nGaugeObj·wV = 0`, and the count at
`n = 3` is the Higgs entry alone. -/
theorem cancel_obj (w : FieldCount.OneLoop) :
    (nWeylObj : ℤ) * 3 * w.wF + (nGaugeObj : ℤ) * w.wV = 0 ∧
      FieldCount.countW w nWeylObj nHiggsObj nGaugeObj 3 = (nHiggsObj : ℤ) * w.wS := by
  refine ⟨?_, ?_⟩
  · rw [w.hF, w.hV, nWeylObj_eq, nGaugeObj_eq]
    norm_num
  · rw [FieldCount.countW_eq, w.hS, nWeylObj_eq, nHiggsObj_eq, nGaugeObj_eq]
    norm_num

/-- non-vacuity: at two generations the count on the objects is −12, negative. -/
theorem count_obj_two (w : FieldCount.OneLoop) : FieldCount.countW w nWeylObj nHiggsObj nGaugeObj 2 = -12 := by
  rw [FieldCount.countW_eq, nWeylObj_eq, nHiggsObj_eq, nGaugeObj_eq]
  norm_num

end Realization.Tenet.Generation.Gauge
