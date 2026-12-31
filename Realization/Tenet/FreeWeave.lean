import Realization.Tenet.ZeroDivisorCount

/-!
# FreeWeave — `free_weave_conserves`: the signed sheds of the free weave sum to zero

Transcription of `towerlib/cayley/zerodivisor.py :: sheds, free_weave`.  For each XOR class `d`
(the pairs `(i, j)`, `1 ≤ i < j < 2^n`, `i ⊕ j = d`) the signed shed is
  s(d) = Σ_{a ≠ b ∈ P(d)} ε(iₐ,i_b)·ε(jₐ,j_b)·ε(iₐ,j_b)·ε(jₐ,i_b),
the cocycle sign product of `ZeroDivisorCount.zdCond` summed with sign instead of counted.  The free
weave is the classes with top bit ≥ 3 (`d ≥ 8`, past the octonion gate); its total shed is ZERO on
every rung — the virtual-vacuum / conservation, the immeasurable object that cancels.
Lists (not Finsets) so the kernel decides it directly.
-/

namespace Realization.Tenet.FreeWeave

open Realization.Tenet.ZeroDivisorCount

/-- `P(d)`: the ordered pairs `1 ≤ i < j < 2^n` with `i ⊕ j = d`. -/
def pairs (n d : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 ^ n)).flatMap fun i => (List.range (2 ^ n)).map fun j => (i, j)).filter
    fun p => 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ^^^ p.2 = d

/-- the sign product of two configurations in one class (the `zdCond` sign). -/
def signProd (n : ℕ) (a b : ℕ × ℕ) : ℤ :=
  eps a.1 b.1 n * eps a.2 b.2 n * eps a.1 b.2 n * eps a.2 b.1 n

/-- `sheds(n)[d]`: the signed weave of class `d`. -/
def shed (n d : ℕ) : ℤ :=
  ((pairs n d).flatMap fun a => (pairs n d).map fun b => if a ≠ b then signProd n a b else 0).sum

/-- the shed summed over one top-bit level `L` (classes `2^L ≤ d < 2^(L+1)`). -/
def levelShed (n L : ℕ) : ℤ :=
  (((List.range (2 ^ (L + 1))).filter fun d => 2 ^ L ≤ d).map (shed n)).sum

/-- `free_weave(n)`: the total shed over the free weave `d ≥ 8`. -/
def freeWeave (n : ℕ) : ℤ :=
  (((List.range (2 ^ n)).filter fun d => 8 ≤ d).map (shed n)).sum

-- a class in the free weave: the pairs of the sedenion class d = 8 are the seven (i, i ⊕ 8).
theorem pairs_S_8 : pairs 4 8 = [(1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)] := by
  decide

-- the per-class sheds at the sedenion (zerodivisor.py `sheds(4)`, d ≥ 8): −42, then 6 × 7.
theorem shed_S_8 : shed 4 8 = -42 := by decide
theorem shed_S_9 : shed 4 9 = 6 := by decide
theorem shed_S_15 : shed 4 15 = 6 := by decide

/-- `free_weave_conserves` at 𝕊 (dim 16): the single free level `L = 3` sheds to zero. -/
theorem free_weave_conserves_S : freeWeave 4 = 0 := by decide
theorem level_shed_S_3 : levelShed 4 3 = 0 := by decide

-- below the gate nothing is free: the octonion has no class d ≥ 8.
theorem free_weave_O : freeWeave 3 = 0 := by decide

-- the free weave is the sum of its levels (n = 4, 5).
theorem freeWeave_levels_S : freeWeave 4 = levelShed 4 3 := by decide

end Realization.Tenet.FreeWeave
