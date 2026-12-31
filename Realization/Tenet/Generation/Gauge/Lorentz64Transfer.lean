import Realization.Tenet.Generation.Gauge.Lorentz64Boosts

/-!
# Gauge / Lorentz64Transfer — the headline statements for the objects built from `epsN` alone

`Lorentz64Boosts.lean` decides its relations on the package `P0`, whose ten `L_a`, Γ, `J_k` and ω are stored sign
masks, each decided equal entry by entry to its construction. Here the step from "equal entry by entry" to "the
same relations" is PROVED, not left to the reader:

* `eq_spec` / `eq_of_spec`: `Mono.eq n A B = true` iff the shifts agree and the signs agree below `2^n` — it is
  equality of `2^n × 2^n` matrices;
* `comp_congr`: entrywise-equal factors give entrywise-equal products (for a right factor whose shift is below
  `2^n`, so that `shift ⊕ m` stays in range); `commute_congr`, `sqIs_congr` follow.

`PPure` is the package built from `epsN` ALONE: `M = Lm 6` (the cocycle's left multiplications), `G = Gam64`
(`L₁⋯L₈`), `j_k = Hp s` (the cocycle transport), and its ω the product of its own Dirac set. Its 6 + 45 generators
are decided equal to `P0`'s (`so13_pure`, `so10_pure`, `omega_pure`), and the congruence lemmas carry
`so13_commutes_so10`, `omega_sq_and_in_hprime` and `omega_commutes_so13_so10` over:
`pure_so13_commutes_so10`, `pure_omega_sq`, `pure_omega_commutes`.
-/

namespace Realization.Tenet.Generation.Gauge.Lorentz64

open Realization.Tenet.Cocycle (epsN Mono Lm)

set_option maxRecDepth 100000

/-! ## `Mono.eq n` is matrix equality, and it respects products -/

/-- `Mono.eq n A B = true` gives: equal shifts, and equal signs at every index below `2^n`. -/
theorem eq_spec {n : Nat} {A B : Mono} (h : Mono.eq n A B = true) :
    A.shift = B.shift ∧ ∀ m, m < 2 ^ n → A.sign m = B.sign m := by
  have h' : (A.shift == B.shift && (List.range (2 ^ n)).all fun m => A.sign m == B.sign m) = true := h
  rw [Bool.and_eq_true_iff] at h'
  exact ⟨beq_iff_eq.mp h'.1, fun m hm => beq_iff_eq.mp (List.all_eq_true.mp h'.2 m (List.mem_range.mpr hm))⟩

/-- equal shifts and equal signs below `2^n` give `Mono.eq n A B = true`. -/
theorem eq_of_spec {n : Nat} {A B : Mono} (hs : A.shift = B.shift)
    (h : ∀ m, m < 2 ^ n → A.sign m = B.sign m) : Mono.eq n A B = true := by
  show (A.shift == B.shift && (List.range (2 ^ n)).all fun m => A.sign m == B.sign m) = true
  rw [Bool.and_eq_true_iff]
  exact ⟨beq_iff_eq.mpr hs, List.all_eq_true.mpr fun m hm => beq_iff_eq.mpr (h m (List.mem_range.mp hm))⟩

/-- `Mono.eq n` is symmetric. -/
theorem eq_symm {n : Nat} {A B : Mono} (h : Mono.eq n A B = true) : Mono.eq n B A = true :=
  eq_of_spec (eq_spec h).1.symm fun m hm => ((eq_spec h).2 m hm).symm

/-- `Mono.eq n` is transitive. -/
theorem eq_trans {n : Nat} {A B C : Mono} (h1 : Mono.eq n A B = true) (h2 : Mono.eq n B C = true) :
    Mono.eq n A C = true :=
  eq_of_spec ((eq_spec h1).1.trans (eq_spec h2).1) fun m hm => ((eq_spec h1).2 m hm).trans ((eq_spec h2).2 m hm)

/-- entrywise-equal factors give entrywise-equal products, when the right factor's shift is below `2^n`. -/
theorem comp_congr {n : Nat} {A A' B B' : Mono} (hA : Mono.eq n A A' = true) (hB : Mono.eq n B B' = true)
    (hs : B.shift < 2 ^ n) : Mono.eq n (A.comp B) (A'.comp B') = true := by
  have hA' := eq_spec hA
  have hB' := eq_spec hB
  apply eq_of_spec
  · show A.shift ^^^ B.shift = A'.shift ^^^ B'.shift
    rw [hA'.1, hB'.1]
  · intro m hm
    show B.sign m * A.sign (B.shift ^^^ m) = B'.sign m * A'.sign (B'.shift ^^^ m)
    rw [hB'.2 m hm, ← hB'.1, hA'.2 _ (Nat.xor_lt_two_pow hs hm)]

/-- commutation passes to entrywise-equal operators. -/
theorem commute_congr {n : Nat} {A A' B B' : Mono} (hA : Mono.eq n A A' = true) (hB : Mono.eq n B B' = true)
    (hAs : A.shift < 2 ^ n) (hBs : B.shift < 2 ^ n) (h : Mono.commute n A' B' = true) :
    Mono.commute n A B = true := by
  have h' : Mono.eq n (A'.comp B') (B'.comp A') = true := h
  show Mono.eq n (A.comp B) (B.comp A) = true
  exact eq_trans (comp_congr hA hB hBs) (eq_trans h' (eq_symm (comp_congr hB hA hAs)))

/-- a square passes to entrywise-equal operators. -/
theorem sqIs_congr {n : Nat} {A A' : Mono} {s : Int} (hA : Mono.eq n A A' = true) (hAs : A.shift < 2 ^ n)
    (h : Mono.sqIs n A' s = true) : Mono.sqIs n A s = true := by
  have h' : Mono.eq n (A'.comp A') ⟨0, fun _ => s⟩ = true := h
  show Mono.eq n (A.comp A) ⟨0, fun _ => s⟩ = true
  exact eq_trans (comp_congr hA hA hAs) h'

/-! ## The package from `epsN` alone -/

/-- the cocycle's own data: `Lm 6`, `Gam64 = L₁⋯L₈`, the transported units `Hp 24, Hp 40, Hp 48` (ω not yet set). -/
def PPre : Pack := { M := Lm 6, G := Gam64, j1 := Hp 24, j2 := Hp 40, j3 := Hp 48, om := Mono.one }

/-- THE PURE PACKAGE: `PPre` with ω the product of its own Dirac set. -/
def PPure : Pack := { PPre with om := PPre.diracProd }

-- the pure generators against the stored ones (each evaluated once, entry by entry).
set_option maxHeartbeats 0 in
/-- the six so(1,3) generators built from `epsN` alone equal `P0`'s, entry by entry. -/
theorem so13_pure : ((List.range 6).all fun i => Mono.eq 6 (PPure.so13 i) (P0.so13 i)) = true := by
  decide +kernel

-- the 45 so(10) generators, pure against stored.
set_option maxHeartbeats 0 in
/-- the 45 so(10) generators built from `epsN` alone equal `P0`'s, entry by entry. -/
theorem so10_pure : ((List.range 45).all fun k => Mono.eq 6 (PPure.so10 k) (P0.so10 k)) = true := by
  decide +kernel

-- ω, pure against stored.
set_option maxHeartbeats 0 in
/-- the pure ω (the Dirac product of the pure package) equals the stored ω, entry by entry. -/
theorem omega_pure : Mono.eq 6 PPure.om omega64 = true := by
  decide +kernel

-- every pure generator's shift is below 64.
set_option maxHeartbeats 0 in
/-- every pure generator (and the pure ω) moves indices within the 64: its XOR shift is below `2^6`. -/
theorem pure_shifts :
    ((List.range 6).all fun i => decide ((PPure.so13 i).shift < 2 ^ 6)) = true ∧
      ((List.range 45).all fun k => decide ((PPure.so10 k).shift < 2 ^ 6)) = true ∧
      decide (PPure.om.shift < 2 ^ 6) = true := by
  decide +kernel

/-! ## The headline statements, for the pure package -/

/-- SPIN × ONE GENERATION FROM THE COCYCLE ALONE: for every so(1,3) generator `i < 6` and every so(10) generator
`k < 45` of the package built from `epsN` alone, the two commute. -/
theorem pure_so13_commutes_so10 (i k : Nat) (hi : i < 6) (hk : k < 45) :
    Mono.commute 6 (PPure.so13 i) (PPure.so10 k) = true := by
  have hi' := List.mem_range.mpr hi
  have hk' := List.mem_range.mpr hk
  have e1 : Mono.eq 6 (PPure.so13 i) (P0.so13 i) = true := List.all_eq_true.mp so13_pure i hi'
  have e2 : Mono.eq 6 (PPure.so10 k) (P0.so10 k) = true := List.all_eq_true.mp so10_pure k hk'
  have s1 : (PPure.so13 i).shift < 2 ^ 6 := of_decide_eq_true (List.all_eq_true.mp pure_shifts.1 i hi')
  have s2 : (PPure.so10 k).shift < 2 ^ 6 := of_decide_eq_true (List.all_eq_true.mp pure_shifts.2.1 k hk')
  have row : ((List.range 45).all fun k => Mono.commute 6 (P0.so13 i) (P0.so10 k)) = true :=
    List.all_eq_true.mp so13_commutes_so10 i hi'
  have hc : Mono.commute 6 (P0.so13 i) (P0.so10 k) = true := List.all_eq_true.mp row k hk'
  exact commute_congr e1 e2 s1 s2 hc

/-- the pure ω squares to −1. -/
theorem pure_omega_sq : Mono.sqIs 6 PPure.om (-1) = true :=
  sqIs_congr omega_pure (of_decide_eq_true pure_shifts.2.2) omega_sq_and_in_hprime.1

/-- the pure ω commutes with every pure so(10) generator. -/
theorem pure_omega_commutes (k : Nat) (hk : k < 45) : Mono.commute 6 PPure.om (PPure.so10 k) = true := by
  have hk' := List.mem_range.mpr hk
  have e2 : Mono.eq 6 (PPure.so10 k) (P0.so10 k) = true := List.all_eq_true.mp so10_pure k hk'
  have s2 : (PPure.so10 k).shift < 2 ^ 6 := of_decide_eq_true (List.all_eq_true.mp pure_shifts.2.1 k hk')
  have hc : Mono.commute 6 omega64 (P0.so10 k) = true := List.all_eq_true.mp omega_commutes_so13_so10.2 k hk'
  exact commute_congr omega_pure e2 (of_decide_eq_true pure_shifts.2.2) s2 hc

end Realization.Tenet.Generation.Gauge.Lorentz64
