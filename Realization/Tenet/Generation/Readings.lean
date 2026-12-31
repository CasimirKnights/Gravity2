import Realization.Tenet.Generation.Forces
import Realization.Tenet.FreeWeave

/-!
# Generation / Readings — the three generation readings of the sedenion lattice, and what the
algebra says about them

Fix the color plane `C = {0,1,2,3}` and the weak plane `V = {0,4,8,12}`.  A generation reading is
the choice of which nonzero element of `V` is the pure-weak unit `{w0,w1}` (the `e^c` direction);
the other two are the doublet directions.  There are exactly three: `p = 4, 8, 12`.  Each is an
exact anomaly-free generation (transported from the `p = 12` reading of `Hypercharge.lean` by a
linear involution of the lattice fixing `C` pointwise); they pairwise differ on 8 of the 16 states
and agree on `ν_R, u^c`.

The sedenion cocycle DISTINGUISHES the three.  Two cocycle invariants, decided here:
* `octCount i` = the number of the 15 planes through `e_i` whose alternativity obstruction
  (`crossTerm`) vanishes: `4` for `i ∈ {1..7}`, `7` for `i = 8`, `3` for `i ∈ {9..15}`.
* `zdTouch i` = the number of zero-divisor configurations touching `e_i`: `0` for `i = 8`,
  `48` otherwise.
The obstruction is carried by every cocycle automorphism (`crossTerm_aut`), so no automorphism of
the cocycle moves one reading onto another.  And no rung of the tower has 48 elements
(`no_rung_is_48`).
-/

namespace Realization.Tenet.Generation

open Finset Box Fermion
open scoped symmDiff
open Realization.Tenet.ZeroDivisorCount (eps)
open Realization.Tenet.FreeWeave (pairs signProd)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## the three readings -/

/-- the pure-weak unit of a reading. -/
inductive WeakUnit
  | w4 | w8 | w12
  deriving DecidableEq, Fintype, Repr

open WeakUnit

def WeakUnit.idx : WeakUnit → Fin 16
  | w4 => 4
  | w8 => 8
  | w12 => 12

/-- the lattice involution carrying the `p = 12` reading to the `p = w` reading: swaps `12 ↔ w`,
fixes the color plane pointwise, ℤ/2-linear. -/
def tau : WeakUnit → Fin 16 → Fin 16
  | w4, i => if i.val.testBit 2 then ⟨(i.val ^^^ 8) % 16, Nat.mod_lt _ (by norm_num)⟩ else i
  | w8, i => if i.val.testBit 3 then ⟨(i.val ^^^ 4) % 16, Nat.mod_lt _ (by norm_num)⟩ else i
  | w12, i => i

theorem tau_tau (w : WeakUnit) (i : Fin 16) : tau w (tau w i) = i := by revert w i; decide
theorem tau_involutive (w : WeakUnit) : Function.Involutive (tau w) := tau_tau w
theorem tau_xor (w : WeakUnit) (i j : Fin 16) : tau w (xorIdx i j) = xorIdx (tau w i) (tau w j) := by
  revert w i j; decide
theorem tau_color (w : WeakUnit) (i : Fin 16) (h : i.val < 4) : tau w i = i := by
  revert w i; decide
theorem tau_twelve (w : WeakUnit) : tau w 12 = w.idx := by revert w; decide

/-- the boxes of the `w` reading. -/
def readingBoxes (w : WeakUnit) (i : Fin 16) : Finset Box := boxes (tau w i)
def Y6r (w : WeakUnit) (i : Fin 16) : ℤ := Y6 (tau w i)
def Yr (w : WeakUnit) (i : Fin 16) : ℚ := Y (tau w i)
def fermionr (w : WeakUnit) (i : Fin 16) : Fermion := fermion (tau w i)

theorem Yr_eq (w : WeakUnit) (i : Fin 16) : Yr w i = (Y6r w i : ℚ) / 6 := rfl

-- the twelfth reading is the generation of `Hypercharge.lean`.
theorem reading_twelve (i : Fin 16) : Yr w12 i = Y i := rfl

/-- each reading is a lattice (fusion = XOR) ... -/
theorem reading_fusion_is_xor (w : WeakUnit) (i j : Fin 16) :
    readingBoxes w (xorIdx i j) = readingBoxes w i ∆ readingBoxes w j := by
  unfold readingBoxes; rw [tau_xor, fusion_is_xor]

/-- ... with the exact hypercharge table ... -/
theorem reading_hypercharge (w : WeakUnit) (i : Fin 16) : Yr w i = knownY (fermionr w i) :=
  hypercharge_from_boxes _

theorem reading_sum_Y6 (w : WeakUnit) : ∑ i : Fin 16, Y6r w i = 0 := by revert w; decide
theorem reading_sum_Y6_cube (w : WeakUnit) : ∑ i : Fin 16, Y6r w i ^ 3 = 0 := by revert w; decide

/-- ... and anomaly-free. -/
theorem reading_anomaly_free (w : WeakUnit) :
    (∑ i : Fin 16, Yr w i = 0) ∧ (∑ i : Fin 16, Yr w i ^ 3 = 0) := by
  constructor
  · simp only [Yr_eq, ← Finset.sum_div, ← Int.cast_sum, reading_sum_Y6, Int.cast_zero, zero_div]
  · simp only [Yr_eq, div_pow, ← Finset.sum_div, ← Int.cast_pow, ← Int.cast_sum,
      reading_sum_Y6_cube, Int.cast_zero, zero_div]

-- the species multiplicities are those of the generation, in every reading.
theorem reading_mult_Q (w : WeakUnit) : (univ.filter fun i => fermionr w i = Q).card = 6 := by
  revert w; decide
theorem reading_mult_L (w : WeakUnit) : (univ.filter fun i => fermionr w i = L).card = 2 := by
  revert w; decide

-- `e^c` sits at the pure-weak unit of its reading; `ν_R` at 0 in all three.
theorem eC_at_weak_unit (w : WeakUnit) : fermionr w w.idx = eC := by revert w; decide
theorem nuR_at_zero (w : WeakUnit) : fermionr w 0 = nuR := by revert w; decide

/-- the three readings agree on the color plane (`ν_R` and the three `u^c`) ... -/
theorem readings_agree_on_color (w : WeakUnit) (i : Fin 16) (h : i.val < 4) : Y6r w i = Y6 i := by
  unfold Y6r; rw [tau_color w i h]

/-- ... and pairwise differ on exactly 8 of the 16 states: three distinct generations on one lattice. -/
theorem readings_differ :
    (univ.filter fun i => Y6r w4 i ≠ Y6r w12 i).card = 8 ∧
      (univ.filter fun i => Y6r w8 i ≠ Y6r w12 i).card = 8 ∧
        (univ.filter fun i => Y6r w4 i ≠ Y6r w8 i).card = 8 := by decide

theorem readings_distinct : Yr w4 ≠ Yr w12 ∧ Yr w8 ≠ Yr w12 ∧ Yr w4 ≠ Yr w8 := by
  have key : ∀ w w' : WeakUnit, ∀ i : Fin 16, Y6r w i ≠ Y6r w' i → Yr w ≠ Yr w' := by
    intro w w' i hne h
    apply hne
    have := congrFun h i
    simp only [Yr_eq] at this
    exact_mod_cast (div_left_inj' (by norm_num : (6 : ℚ) ≠ 0)).mp this
  exact ⟨key _ _ 4 (by decide), key _ _ 8 (by decide), key _ _ 4 (by decide)⟩

/-! ## the invariants that tell the three apart -/

def colorPlane : Finset (Fin 16) := {0, 1, 2, 3}
def weakPlane : Finset (Fin 16) := {0, 4, 8, 12}
def octonionHalf : Finset (Fin 16) := univ.filter fun i => i.val < 8
/-- the plane through the color line and `p`. -/
def planeThrough (p : Fin 16) : Finset (Fin 16) := colorPlane ∪ colorPlane.image fun c => xorIdx c p

theorem weakPlane_meets_octonionHalf : weakPlane ∩ octonionHalf = {0, 4} := by decide
theorem planeThrough_4 : planeThrough 4 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
theorem planeThrough_8 : planeThrough 8 = {0, 1, 2, 3, 8, 9, 10, 11} := by decide
theorem planeThrough_12 : planeThrough 12 = {0, 1, 2, 3, 12, 13, 14, 15} := by decide

/-- the cocycle cross term of `x = e_i + e_j` on `y = e_k`:
`ε(j,k)ε(i,j⊕k) + ε(i,k)ε(j,i⊕k)` — the coefficient of `e_{i⊕j⊕k}` in `x(xy) − (xx)y`.  Its vanishing
on all nonzero `i ≠ j` of a subalgebra is the alternativity of that subalgebra (checked against the
real multiplication table in the engine; here it is the cocycle statement). -/
def crossTerm (i j k : Fin 16) : ℤ :=
  eps j.val k.val 4 * eps i.val (xorIdx j k).val 4 + eps i.val k.val 4 * eps j.val (xorIdx i k).val 4

/-- the alternativity obstruction of a set of units. -/
def altFail (W : Finset (Fin 16)) : ℕ :=
  ((W ×ˢ W ×ˢ W).filter fun t =>
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 ≠ t.2.1 ∧ crossTerm t.1 t.2.1 t.2.2 ≠ 0).card

-- the two planes through the color line and an octonion-half / doubling unit are alternative;
-- the plane through the color line and `e_12 = e_4·ℓ` is NOT.
theorem altFail_plane_4 : altFail (planeThrough 4) = 0 := by decide
theorem altFail_plane_8 : altFail (planeThrough 8) = 0 := by decide
theorem altFail_plane_12 : altFail (planeThrough 12) = 96 := by decide

/-- the 15 three-dim subspaces (planes of PG(3,2)) of the sedenion index lattice. -/
def planes : List (Finset (Fin 16)) :=
  [{0, 1, 2, 3, 4, 5, 6, 7},
   {0, 1, 2, 3, 8, 9, 10, 11},
   {0, 1, 2, 3, 12, 13, 14, 15},
   {0, 1, 4, 5, 8, 9, 12, 13},
   {0, 1, 4, 5, 10, 11, 14, 15},
   {0, 1, 6, 7, 8, 9, 14, 15},
   {0, 1, 6, 7, 10, 11, 12, 13},
   {0, 2, 4, 6, 8, 10, 12, 14},
   {0, 2, 4, 6, 9, 11, 13, 15},
   {0, 2, 5, 7, 8, 10, 13, 15},
   {0, 2, 5, 7, 9, 11, 12, 14},
   {0, 3, 4, 7, 8, 11, 12, 15},
   {0, 3, 4, 7, 9, 10, 13, 14},
   {0, 3, 5, 6, 8, 11, 13, 14},
   {0, 3, 5, 6, 9, 10, 12, 15}]

/-- the 8 planes whose cocycle alternativity obstruction vanishes: the octonion subalgebras. -/
def octPlanes : List (Finset (Fin 16)) :=
  [{0, 1, 2, 3, 4, 5, 6, 7},
   {0, 1, 2, 3, 8, 9, 10, 11},
   {0, 1, 4, 5, 8, 9, 12, 13},
   {0, 1, 6, 7, 8, 9, 14, 15},
   {0, 2, 4, 6, 8, 10, 12, 14},
   {0, 2, 5, 7, 8, 10, 13, 15},
   {0, 3, 4, 7, 8, 11, 12, 15},
   {0, 3, 5, 6, 8, 11, 13, 14}]

theorem planes_length : planes.length = 15 := by decide
theorem octPlanes_length : octPlanes.length = 8 := by decide

/-- the span of three units. -/
def span3 (a b c : Fin 16) : Finset (Fin 16) :=
  {0, a, b, c, xorIdx a b, xorIdx a c, xorIdx b c, xorIdx a (xorIdx b c)}

-- every plane is XOR-closed with 8 elements (one kernel Bool computation; the ∀-form follows) ...
set_option maxHeartbeats 0 in
theorem planes_closed_bool :
    (planes.all fun W => decide (W.card = 8 ∧ (W ×ˢ W).image (fun p => xorIdx p.1 p.2) ⊆ W)) = true := by
  decide +kernel

theorem planes_closed (W : Finset (Fin 16)) (hW : W ∈ planes) :
    W.card = 8 ∧ ∀ i ∈ W, ∀ j ∈ W, xorIdx i j ∈ W := by
  have := planes_closed_bool
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨hc, hs⟩ := this W hW
  exact ⟨hc, fun i hi j hj => hs (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)⟩
-- ... and every independent triple spans one of them: the list is complete (one kernel Bool
-- computation over the 4096 triples; the ∀-form follows).
set_option maxHeartbeats 0 in
theorem planes_complete_bool :
    ((List.finRange 16).all fun a => (List.finRange 16).all fun b => (List.finRange 16).all fun c =>
      decide ((span3 a b c).card = 8 → span3 a b c ∈ planes)) = true := by decide +kernel

theorem planes_complete (a b c : Fin 16) (h : (span3 a b c).card = 8) : span3 a b c ∈ planes := by
  have := planes_complete_bool
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at this
  exact this a b c h

-- the octonion subalgebras ARE the planes with vanishing obstruction.
set_option maxHeartbeats 0 in
theorem octPlanes_eq : planes.filter (fun W => altFail W = 0) = octPlanes := by decide +kernel

/-- `octCount i`: the number of octonion subalgebras containing `e_i`. -/
def octCount (i : Fin 16) : ℕ := (octPlanes.filter fun W => i ∈ W).length

/-- the first invariant: `4` on the octonion half, `7` on the doubling unit `e_8 = ℓ`, `3` on the rest. -/
theorem octCount_table (i : Fin 16) (hi : i ≠ 0) :
    octCount i = if i = 8 then 7 else if i.val < 8 then 4 else 3 := by
  revert i; decide

/-- `zdTouch i`: zero-divisor configurations (ordered pairs of distinct same-class pairs with
cocycle sign `+1`, as `ZeroDivisorCount.zdCount` counts them) that involve `e_i`. -/
def zdTouch (i : Fin 16) : ℕ :=
  ((List.range 16).map fun d =>
    ((pairs 4 d).flatMap fun A => (pairs 4 d).map fun B =>
      if A ≠ B ∧ signProd 4 A B = 1 ∧
          (i.val = A.1 ∨ i.val = A.2 ∨ i.val = B.1 ∨ i.val = B.2) then 1 else 0).sum).sum

-- the second invariant: the doubling unit is the unique zero-divisor-free direction.
set_option maxHeartbeats 0 in
theorem zdTouch_table (i : Fin 16) (hi : i ≠ 0) : zdTouch i = if i = 8 then 0 else 48 := by
  revert i; decide +kernel

theorem zdTouch_eq_zero_iff (i : Fin 16) (hi : i ≠ 0) : zdTouch i = 0 ↔ i = 8 := by
  rw [zdTouch_table i hi]; split_ifs with h <;> simp [h]

/-- the three weak units carry three different invariant values: the readings are algebraically
inequivalent. -/
theorem weak_units_inequivalent :
    octCount 4 ≠ octCount 8 ∧ octCount 8 ≠ octCount 12 ∧ octCount 4 ≠ octCount 12 := by
  decide

/-! ## the obstruction is carried by every cocycle automorphism -/

/-- a signed-permutation automorphism of the sedenion cocycle: a ℤ/2-linear index map `π` and signs
`s` with `e_{π i} e_{π j} = ε(i,j)/(s_i s_j)·s_{i⊕j} e_{π(i⊕j)}`, i.e. `ε(πi,πj) s_i s_j = ε(i,j) s_{i⊕j}`. -/
structure IsCocycleAut (π : Fin 16 → Fin 16) (s : Fin 16 → ℤ) : Prop where
  linear : ∀ i j, π (xorIdx i j) = xorIdx (π i) (π j)
  cocycle : ∀ i j, eps (π i).val (π j).val 4 * s i * s j = eps i.val j.val 4 * s (xorIdx i j)
  unit : ∀ i, s i * s i = 1

theorem xorIdx_left_comm (i j k : Fin 16) : xorIdx i (xorIdx j k) = xorIdx j (xorIdx i k) := by
  revert i j k; decide

/-- the algebraic core: the cross term transports with a unit factor. -/
theorem crossTerm_transport {a b c d A B C D si sj sk sjk sik sijk : ℤ}
    (h1 : a * sj * sk = A * sjk) (h2 : b * si * sjk = B * sijk)
    (h3 : c * si * sk = C * sik) (h4 : d * sj * sik = D * sijk) :
    (a * b + c * d) * (si * sj * sk) = (A * B + C * D) * sijk := by
  linear_combination (b * si) * h1 + A * h2 + (d * sj) * h3 + C * h4

theorem crossTerm_aut {π : Fin 16 → Fin 16} {s : Fin 16 → ℤ} (h : IsCocycleAut π s) (i j k : Fin 16) :
    crossTerm (π i) (π j) (π k) * (s i * s j * s k) = crossTerm i j k * s (xorIdx i (xorIdx j k)) := by
  unfold crossTerm
  have h1 := h.cocycle j k
  have h2 := h.cocycle i (xorIdx j k)
  have h3 := h.cocycle i k
  have h4 := h.cocycle j (xorIdx i k)
  rw [h.linear] at h2 h4
  rw [xorIdx_left_comm j i k] at h4
  exact crossTerm_transport h1 h2 h3 h4

/-- hence a cocycle automorphism preserves the vanishing of the obstruction, triple by triple. -/
theorem crossTerm_aut_zero_iff {π : Fin 16 → Fin 16} {s : Fin 16 → ℤ} (h : IsCocycleAut π s)
    (i j k : Fin 16) : crossTerm (π i) (π j) (π k) = 0 ↔ crossTerm i j k = 0 := by
  have hs : ∀ m, s m ≠ 0 := fun m hm => by have := h.unit m; rw [hm] at this; simp at this
  have key := crossTerm_aut h i j k
  constructor
  · intro h0
    rw [h0, zero_mul] at key
    exact (mul_eq_zero.mp key.symm).resolve_right (hs _)
  · intro h0
    rw [h0, zero_mul] at key
    exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero (mul_ne_zero (hs _) (hs _)) (hs _))

/-! ## no rung is three generations -/

/-- `2^n ≠ 48`: three generations (48 states) are never a rung of the Cayley–Dickson tower. -/
theorem no_rung_is_48 (n : ℕ) : 2 ^ n ≠ 48 := by
  intro h
  have h3 : 3 ∣ 2 ^ n := h ▸ ⟨16, by norm_num⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

end Realization.Tenet.Generation
