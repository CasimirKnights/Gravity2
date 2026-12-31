import Realization.Tenet.Generation.Boxes

/-!
# Generation / Spinor — `sedenion_is_generation` and `fusion_is_xor`

The load-bearing iso of SuperChemistryToLeanSoon.md §2: the 16 sedenion indices ARE the
even subsets of {3 color, 2 weak} boxes = ∧^even(ℂ³_color ⊕ ℂ²_weak) = the SO(10) 16-spinor
= one Standard-Model generation (16 Weyl fermions incl. ν_R).  The index XOR — the Cayley–Dickson
product's index law, whose sign is the cocycle `ZeroDivisorCount.eps` — is the symmetric
difference of box sets: fermion fusion.
-/

namespace Realization.Tenet.Generation

open Finset Box
open scoped symmDiff
open Realization.Tenet.ZeroDivisorCount (eps)

/-- The even subsets of the five boxes: the ∧^even grading of the 5-box exterior algebra. -/
def evenSubsets : Finset (Finset Box) := univ.filter (fun s => Even s.card)

theorem card_evenSubsets : evenSubsets.card = 16 := by decide

/-- `fusion_is_xor`: XOR of indices = symmetric difference of box sets (charges add mod 2).
All 256 pairs. -/
theorem fusion_is_xor (i j : Fin 16) : boxes (xorIdx i j) = boxes i ∆ boxes j := by
  revert i j; decide

theorem boxes_injective : Function.Injective boxes := by decide

theorem boxes_image : univ.image boxes = evenSubsets := by decide

theorem boxes_mem_even (i : Fin 16) : boxes i ∈ evenSubsets := by
  rw [← boxes_image]; exact mem_image_of_mem _ (mem_univ i)

/-- the 16 sedenion indices ≅ the even box-subsets, as types. Any two 16-element types are equivalent, and with
`sedenionIsGeneration_xor` it is an isomorphism of index groups that never reads the product's signs (audit 2026-12-16,
row T13). That the product-built operators on ℂ ⊗ 𝕊 carry one generation is `Gauge.eig_joint`,
`Gauge.eig_orthogonal` and `Gauge.eig_species_counts` (`Gauge/Masses.lean`); that the box labels and those operators
agree as multisets but not state by state is `Gauge.box_colour_vs_casimir` and `Gauge.box_projection_vanishes`. -/
noncomputable def sedenionIsGeneration : Fin 16 ≃ {s : Finset Box // Even s.card} :=
  Equiv.ofBijective (fun i => ⟨boxes i, boxes_even i⟩) <| by
    refine ⟨fun a b h => boxes_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩
    have : s ∈ evenSubsets := by simpa [evenSubsets] using hs
    rw [← boxes_image, mem_image] at this
    obtain ⟨i, -, rfl⟩ := this
    exact ⟨i, rfl⟩

theorem sedenion_is_generation : Nonempty (Fin 16 ≃ {s : Finset Box // Even s.card}) :=
  ⟨sedenionIsGeneration⟩

/-- Under the iso, the Cayley–Dickson index product is the symmetric difference — the lattice
structure transports. -/
theorem sedenionIsGeneration_xor (i j : Fin 16) :
    (sedenionIsGeneration (xorIdx i j)).val =
      (sedenionIsGeneration i).val ∆ (sedenionIsGeneration j).val :=
  fusion_is_xor i j

-- THE LINK TO THE COCYCLE (ZeroDivisorCount.eps at n = 4, the sedenion rung):
-- the product `e_i e_j = ε(i,j) e_{i⊕j}` carries a SIGN that is always ±1 (never a zero divisor
-- at the level of basis units) ...
theorem eps_sign (i j : Fin 16) : eps i.val j.val 4 = 1 ∨ eps i.val j.val 4 = -1 := by
  revert i j; decide

-- ... and distinct imaginary units anticommute: the exchange sign of two different fermions is −1.
theorem eps_exchange (i j : Fin 16) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    eps i.val j.val 4 * eps j.val i.val 4 = -1 := by
  revert i j; decide

end Realization.Tenet.Generation
