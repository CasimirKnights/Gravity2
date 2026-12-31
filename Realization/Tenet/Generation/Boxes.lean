import Realization.Tenet.ZeroDivisorCount

/-!
# Generation / Boxes — the sedenion index lattice as box occupation

Transcription of `seed_forge/towerlib/matter/generation.py` (SuperChemistryToLeanSoon.md §2).

The 16 sedenion indices (4 bits, the ℤ/2⁴ of the Cayley–Dickson XOR cocycle in
`ZeroDivisorCount.eps`) are read as the EVEN subsets of five boxes — three color, two weak —
via the basis of four even 2-sets through `c0`.  Everything downstream (fusion = XOR,
hypercharge, anomaly cancellation, the SO(10) 16-spinor iso) is a finite computation on this
map, closed by `decide`: no `sorry`, no `native_decide`, Lean's three standard axioms only.
-/

namespace Realization.Tenet.Generation

open Finset
open scoped symmDiff

/-- The five boxes: three color (`c0 c1 c2`), two weak (`w0 w1`). -/
inductive Box
  | c0 | c1 | c2 | w0 | w1
  deriving DecidableEq, Fintype, Repr

open Box

/-- `COLOR` of generation.py. -/
def colorSet : Finset Box := {c0, c1, c2}
/-- `WEAK` of generation.py. -/
def weakSet : Finset Box := {w0, w1}

/-- `_BASIS` of generation.py: a ℤ/2⁴ basis of the even subsets, each an even 2-set through `c0`. -/
def basis : Fin 4 → Finset Box
  | 0 => {c0, c1}
  | 1 => {c0, c2}
  | 2 => {c0, w0}
  | 3 => {c0, w1}

/-- `boxes(i)`: the sedenion index `i` (4 bits) → its even box-subset, the symmetric difference
of the basis sets on the set bits. -/
def boxes (i : Fin 16) : Finset Box :=
  (if i.val.testBit 0 then basis 0 else ∅) ∆ (if i.val.testBit 1 then basis 1 else ∅)
    ∆ (if i.val.testBit 2 then basis 2 else ∅) ∆ (if i.val.testBit 3 then basis 3 else ∅)

/-- `color_count(i)` = |boxes(i) ∩ COLOR|. -/
def colorCount (i : Fin 16) : ℕ := (boxes i ∩ colorSet).card
/-- `weak_count(i)` = |boxes(i) ∩ WEAK|. -/
def weakCount (i : Fin 16) : ℕ := (boxes i ∩ weakSet).card

/-- The Cayley–Dickson index product on 4 bits: `e_i · e_j = ε(i,j) · e_{i ⊕ j}` — this is the
`i ⊕ j`, the same `^^^` that `ZeroDivisorCount.zdCount` classes by. -/
def xorIdx (i j : Fin 16) : Fin 16 := ⟨(i.val ^^^ j.val) % 16, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem xorIdx_val (i j : Fin 16) : (xorIdx i j).val = (i.val ^^^ j.val) % 16 := rfl

-- the empty box = index 0 = ν_R: the identity element of the lattice, which the tower cannot drop.
theorem boxes_zero : boxes 0 = ∅ := by decide

-- every index lands on an EVEN subset (the ∧^even grading).
theorem boxes_even (i : Fin 16) : Even (boxes i).card := by revert i; decide

-- the color / weak reading is a partition of the boxes.
theorem colorSet_union_weakSet : colorSet ∪ weakSet = univ := by decide
theorem colorSet_disjoint_weakSet : Disjoint colorSet weakSet := by decide
theorem count_split (i : Fin 16) : colorCount i + weakCount i = (boxes i).card := by
  revert i; decide

end Realization.Tenet.Generation
