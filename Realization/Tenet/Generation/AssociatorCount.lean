import Realization.Tenet.Cocycle

/-!
# Generation / AssociatorCount — the associator law of the Cayley–Dickson tower, on every rung

`e_i · e_j = ε(i, j) · e_(i ⊕ j)` on rung `n` (dimension `2^n`), `ε = epsN` (`Cocycle.lean`, no imports).  The same
function is `ZeroDivisorCount.eps` (`CocycleBridge.epsN_eq_eps`), proved there to be the sign of the genuine
Cayley–Dickson product (`ZeroDivisorCount.E_mul`); that file is not imported here (it imports all of Mathlib).

`NA n x` counts the ordered pairs `(a, b)` of imaginary units of `𝔸_n` that fail to associate with `e_x`:
`(e_a e_b) e_x ≠ e_a (e_b e_x)`.  THE LAW (`associator_law`): for every `n ≥ 2` and every imaginary `x < 2^n` other
than the doubling unit `2^(n−1)`, `NA n x = 2^(2n−1) − 8`; for the doubling unit (`associator_unit`),
`NA n 2^(n−1) = (2^(n−1) − 1)(2^(n+1) − 8)`.  The requested forms from the sedenion on are
`associator_law_from_rung4` and `associator_unit_from_rung4`.

THE PROOF, mine (no induction on the count is needed):
* the row `a = 0` and the column `b = 0` never fail (`NA_term`), so `NA` counts the whole square below `2^n`;
* on rung `n+1` (`h = 2^n`) the square splits into four quadrants `a = p + αh`, `b = q + βh` (`full_split`);
  the cocycle's four quadrant rules (`lo_lo`, `lo_hi`, `hi_lo`, `hi_hi`) and the XOR of the top bit (`xor_*`)
  turn each quadrant's condition into a rung-`n` sign condition;
* the four quadrants of ONE `(p, q)` are taken together (`V4`): for `x = r` or `x = h + r` with `1 ≤ r < h` they
  fail `2` times, except `0` times when both `p` and `q` lie in `{0, r}` (`V_lo`, `V_top`); for `x = h` they fail
  `4` times when `p`, `q` are distinct imaginary units and `0` times otherwise (`V_unit`).  The identities used:
  `ε(i,0) = ε(0,i) = 1`, `ε(i,i) = −1`, `ε(i,j) = −ε(j,i)`, `ε(i,j) = ±1`, and left and right alternativity on the
  basis, `ε(d,k)ε(d,k⊕d) = −1 = ε(k,d)ε(k⊕d,d)` (`eps_left_alt`, `eps_right_alt`), each proved here for all `n`;
* the closed forms then come from counting the points of `{0, r}` (`csum_two`, `double_count`, `unit_count`).

Python first (the record's rule): `python_algos/sedenion_sm/associator_law_lemmas.py` (T177), every reduced form,
identity, pairing value and count checked on the cocycle and against the genuine product.  Core-only: no Mathlib.
-/

namespace Realization.Tenet.Generation.AssociatorCount

open Realization.Tenet.Cocycle (epsN)

/-! ## 1. Finite sums -/

/-- `csum k f = f 0 + f 1 + ⋯ + f (k − 1)`: the finite sum every count here is made of. -/
def csum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => csum k f + f k

/-- the empty sum is `0`. -/
theorem csum_zero (f : Nat → Nat) : csum 0 f = 0 := rfl

/-- one more term: the sum below `k + 1` is the sum below `k` plus `f k`. -/
theorem csum_succ (k : Nat) (f : Nat → Nat) : csum (k + 1) f = csum k f + f k := rfl

/-- a sum below `k` depends only on the values below `k`. -/
theorem csum_congr : ∀ (k : Nat) (f g : Nat → Nat), (∀ i, i < k → f i = g i) → csum k f = csum k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    rw [csum_succ, csum_succ, csum_congr k f g (fun i hi => h i (by omega)), h k (by omega)]

/-- the sum of a sum of two functions is the sum of the two sums. -/
theorem csum_add_fn (k : Nat) (f g : Nat → Nat) :
    csum k (fun i => f i + g i) = csum k f + csum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [csum_succ, ih]
    omega

/-- the sum of four functions, grouped as `(A + B) + (C + D)`, is the same grouping of the four sums. -/
theorem csum_add4 (k : Nat) (A B C D : Nat → Nat) :
    csum k (fun i => A i + B i + (C i + D i)) = csum k A + csum k B + (csum k C + csum k D) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [csum_succ, ih]
    omega

/-- the sum of a constant `c` over `k` places is `k · c`. -/
theorem csum_const (k c : Nat) : csum k (fun _ => c) = k * c := by
  induction k with
  | zero => rw [csum_zero, Nat.zero_mul]
  | succ k ih => simp only [csum_succ, ih, Nat.add_mul, Nat.one_mul]

/-- a sum below `m + k` is the sum below `m` plus the sum of the shifted function below `k`. -/
theorem csum_split (m : Nat) (f : Nat → Nat) :
    ∀ k, csum (m + k) f = csum m f + csum k (fun i => f (m + i))
  | 0 => by simp only [Nat.add_zero, csum_zero]
  | k + 1 => by
    rw [← Nat.add_assoc]
    simp only [csum_succ]
    rw [csum_split m f k]
    omega

/-- changing one value: if `c < k` and `f` agrees with `g` except at `c`, where it is `A`, then
`Σ f + g c = Σ g + A`. -/
theorem csum_point (c A : Nat) (g : Nat → Nat) :
    ∀ k, c < k → csum k (fun q => if q = c then A else g q) + g c = csum k g + A
  | 0, h => absurd h (by omega)
  | k + 1, hc => by
    simp only [csum_succ]
    by_cases hkc : k = c
    · rw [if_pos hkc]
      have hcon : csum k (fun q => if q = c then A else g q) = csum k g :=
        csum_congr k (fun q => if q = c then A else g q) g
          (fun i _ => if_neg (show ¬ (i = c) by omega))
      rw [hcon, hkc]
      omega
    · rw [if_neg hkc]
      have e := csum_point c A g k (by omega)
      omega

/-- THE TWO-POINT COUNT: for `0 < r < k`, a function that is `A₀` at `0`, `A_r` at `r` and `B` elsewhere sums
to `k·B + A₀ + A_r − 2B` (stated without subtraction). -/
theorem csum_two (k r A0 Ar B : Nat) (hr0 : 0 < r) (hrk : r < k) :
    csum k (fun q => if q = 0 then A0 else if q = r then Ar else B) + B + B = k * B + A0 + Ar := by
  have h1 : csum k (fun q => if q = 0 then A0 else if q = r then Ar else B) + (if 0 = r then Ar else B)
      = csum k (fun q => if q = r then Ar else B) + A0 :=
    csum_point 0 A0 (fun q => if q = r then Ar else B) k (by omega)
  have h2 : csum k (fun q => if q = r then Ar else B) + B = csum k (fun _ => B) + Ar :=
    csum_point r Ar (fun _ => B) k hrk
  have h3 : csum k (fun _ => B) = k * B := csum_const k B
  have h4 : (if 0 = r then Ar else B) = B := if_neg (show ¬ (0 = r) by omega)
  omega

/-- the square sum below `h + h` in each coordinate is the sum over the four quadrants, taken together at each
`(p, q)` below `h`: `G p q + G p (h + q) + (G (h + p) q + G (h + p) (h + q))`. -/
theorem csum_square_split (h : Nat) (G : Nat → Nat → Nat) :
    csum (h + h) (fun a => csum (h + h) (fun b => G a b)) =
      csum h (fun p => csum h (fun q => G p q + G p (h + q) + (G (h + p) q + G (h + p) (h + q)))) := by
  have step1 : csum (h + h) (fun a => csum (h + h) (fun b => G a b)) =
      csum (h + h) (fun a => csum h (fun q => G a q) + csum h (fun q => G a (h + q))) := by
    apply csum_congr
    intro a _
    exact csum_split h (fun b => G a b) h
  have step2 : csum (h + h) (fun a => csum h (fun q => G a q) + csum h (fun q => G a (h + q))) =
      csum h (fun a => csum h (fun q => G a q) + csum h (fun q => G a (h + q))) +
        csum h (fun p => csum h (fun q => G (h + p) q) + csum h (fun q => G (h + p) (h + q))) :=
    csum_split h _ h
  have step3 : csum h (fun a => csum h (fun q => G a q) + csum h (fun q => G a (h + q))) +
        csum h (fun p => csum h (fun q => G (h + p) q) + csum h (fun q => G (h + p) (h + q))) =
      csum h (fun p => csum h (fun q => G p q) + csum h (fun q => G p (h + q)) +
        (csum h (fun q => G (h + p) q) + csum h (fun q => G (h + p) (h + q)))) :=
    (csum_add_fn h _ _).symm
  have step4 : csum h (fun p => csum h (fun q => G p q) + csum h (fun q => G p (h + q)) +
        (csum h (fun q => G (h + p) q) + csum h (fun q => G (h + p) (h + q)))) =
      csum h (fun p => csum h (fun q => G p q + G p (h + q) + (G (h + p) q + G (h + p) (h + q)))) := by
    apply csum_congr
    intro p _
    exact (csum_add4 h _ _ _ _).symm
  exact step1.trans (step2.trans (step3.trans step4))

/-- `(h − 1)·K + K = h·K` for `h ≥ 1`. -/
theorem sub_one_mul_add (h K : Nat) (hh : 1 ≤ h) : (h - 1) * K + K = h * K := by
  have e : h = (h - 1) + 1 := by omega
  calc (h - 1) * K + K = ((h - 1) + 1) * K := by rw [Nat.add_mul, Nat.one_mul]
    _ = h * K := by rw [← e]

/-! ## 2. Bits of the doubling -/

/-- `2^(n+1) = 2^n + 2^n`: one doubling. -/
theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by omega

/-- an index `2^n + p` with `p < 2^n` has top bit `1`. -/
theorem div_hi (n p : Nat) (hp : p < 2 ^ n) : (2 ^ n + p) / 2 ^ n = 1 := by
  have e1 := Nat.add_div_left p (Nat.two_pow_pos n)
  have e2 := Nat.div_eq_of_lt hp
  omega

/-- an index `2^n + p` with `p < 2^n` has low part `p`. -/
theorem mod_hi (n p : Nat) (hp : p < 2 ^ n) : (2 ^ n + p) % 2 ^ n = p := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hp]

/-- every index below `2^(n+1)` is low (`< 2^n`) or `2^n + p` with `p < 2^n`. -/
theorem split_idx (n i : Nat) (hi : i < 2 ^ (n + 1)) : i < 2 ^ n ∨ ∃ p, p < 2 ^ n ∧ i = 2 ^ n + p := by
  by_cases h : i < 2 ^ n
  · exact Or.inl h
  · exact Or.inr ⟨i - 2 ^ n, by omega, by omega⟩

/-- XOR of a high index with a low one: `(2^n + p) ⊕ q = 2^n + (p ⊕ q)`. -/
theorem xor_hi_lo (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) : (2 ^ n + p) ^^^ q = 2 ^ n + (p ^^^ q) := by
  have hd : ((2 ^ n + p) ^^^ q) / 2 ^ n = 1 := by
    rw [Nat.xor_div_two_pow, div_hi n p hp, Nat.div_eq_of_lt hq, Nat.xor_zero]
  have hm : ((2 ^ n + p) ^^^ q) % 2 ^ n = p ^^^ q := by
    rw [Nat.xor_mod_two_pow, mod_hi n p hp, Nat.mod_eq_of_lt hq]
  have e := Nat.div_add_mod ((2 ^ n + p) ^^^ q) (2 ^ n)
  rw [hd, hm, Nat.mul_one] at e
  exact e.symm

/-- XOR of a low index with a high one: `p ⊕ (2^n + q) = 2^n + (p ⊕ q)`. -/
theorem xor_lo_hi (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) : p ^^^ (2 ^ n + q) = 2 ^ n + (p ^^^ q) := by
  rw [Nat.xor_comm p (2 ^ n + q), xor_hi_lo n q p hq hp, Nat.xor_comm q p]

/-- XOR of two high indices: the top bits cancel, `(2^n + p) ⊕ (2^n + q) = p ⊕ q`. -/
theorem xor_hi_hi (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) : (2 ^ n + p) ^^^ (2 ^ n + q) = p ^^^ q := by
  have hd : ((2 ^ n + p) ^^^ (2 ^ n + q)) / 2 ^ n = 0 := by
    rw [Nat.xor_div_two_pow, div_hi n p hp, div_hi n q hq, Nat.xor_self]
  have hm : ((2 ^ n + p) ^^^ (2 ^ n + q)) % 2 ^ n = p ^^^ q := by
    rw [Nat.xor_mod_two_pow, mod_hi n p hp, mod_hi n q hq]
  have e := Nat.div_add_mod ((2 ^ n + p) ^^^ (2 ^ n + q)) (2 ^ n)
  rw [hd, hm, Nat.mul_zero, Nat.zero_add] at e
  exact e.symm

/-- distinct indices have a nonzero XOR: `a ≠ b → a ⊕ b ≠ 0`. -/
theorem xor_ne_zero {a b : Nat} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro hx
  apply h
  calc a = a ^^^ 0 := (Nat.xor_zero a).symm
    _ = a ^^^ (b ^^^ b) := by rw [Nat.xor_self]
    _ = (a ^^^ b) ^^^ b := (Nat.xor_assoc a b b).symm
    _ = 0 ^^^ b := by rw [hx]
    _ = b := Nat.zero_xor b

/-- `k ⊕ d = d` only for `k = 0`. -/
theorem xor_ne_right {k d : Nat} (h : k ≠ 0) : k ^^^ d ≠ d := by
  intro hx
  apply h
  calc k = k ^^^ 0 := (Nat.xor_zero k).symm
    _ = k ^^^ (d ^^^ d) := by rw [Nat.xor_self]
    _ = (k ^^^ d) ^^^ d := (Nat.xor_assoc k d d).symm
    _ = d ^^^ d := by rw [hx]
    _ = 0 := Nat.xor_self d

/-! ## 3. The cocycle on one doubling -/

/-- the sign the doubling attaches to a high left factor: `σ(q) = 1` if `q = 0`, else `−1`. -/
def sg (q : Nat) : Int := if q = 0 then 1 else -1

/-- the sign the doubling attaches to two high factors: `1` if `q ≠ 0`, `−1` if `q = 0` (it is `−σ(q)`). -/
def sgh (q : Nat) : Int := if q = 0 then -1 else 1

/-- `σ(0) = 1`. -/
theorem sg_zero : sg 0 = 1 := by unfold sg; exact if_pos rfl

/-- `σ(q) = −1` for `q ≠ 0`. -/
theorem sg_ne {q : Nat} (h : q ≠ 0) : sg q = -1 := by unfold sg; exact if_neg h

/-- `−σ(0) = −1`. -/
theorem sgh_zero : sgh 0 = -1 := by unfold sgh; exact if_pos rfl

/-- `−σ(q) = 1` for `q ≠ 0`. -/
theorem sgh_ne {q : Nat} (h : q ≠ 0) : sgh q = 1 := by unfold sgh; exact if_neg h

/-- the two doubling signs are opposite: either `σ = 1, −σ = −1` or `σ = −1, −σ = 1`. -/
theorem sg_sgh (q : Nat) : (sg q = 1 ∧ sgh q = -1) ∨ (sg q = -1 ∧ sgh q = 1) := by
  by_cases h : q = 0
  · rw [h]; exact Or.inl ⟨sg_zero, sgh_zero⟩
  · exact Or.inr ⟨sg_ne h, sgh_ne h⟩

/-- `σ(q)` is a sign. -/
theorem sg_pm (q : Nat) : sg q = 1 ∨ sg q = -1 := by
  rcases sg_sgh q with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- `−σ(q)` is a sign. -/
theorem sgh_pm (q : Nat) : sgh q = 1 ∨ sgh q = -1 := by
  rcases sg_sgh q with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- the second doubling sign is minus the first. -/
theorem sgh_eq_neg (q : Nat) : sgh q = -sg q := by
  rcases sg_sgh q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- the doubling recursion of the cocycle, written out on rung `n + 1`. -/
theorem epsN_succ (i j n : Nat) : epsN i j (n + 1) =
    (if i / 2 ^ n = 0 ∧ j / 2 ^ n = 0 then epsN (i % 2 ^ n) (j % 2 ^ n) n
    else if i / 2 ^ n = 0 ∧ j / 2 ^ n = 1 then epsN (j % 2 ^ n) (i % 2 ^ n) n
    else if i / 2 ^ n = 1 ∧ j / 2 ^ n = 0 then
      epsN (i % 2 ^ n) (j % 2 ^ n) n * (if j % 2 ^ n = 0 then 1 else -1)
    else epsN (j % 2 ^ n) (i % 2 ^ n) n * (if j % 2 ^ n = 0 then -1 else 1)) := by
  first
    | rfl
    | simp only [epsN]

/-- QUADRANT (low, low): two units of `𝔸_n` multiply in `𝔸_(n+1)` as in `𝔸_n`. -/
theorem lo_lo (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) : epsN p q (n + 1) = epsN p q n := by
  rw [epsN_succ, if_pos (And.intro (Nat.div_eq_of_lt hp) (Nat.div_eq_of_lt hq))]
  simp only [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

/-- QUADRANT (low, high): `e_p · e_(2^n+q)` carries the sign `ε(q, p)` of rung `n`. -/
theorem lo_hi (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) : epsN p (2 ^ n + q) (n + 1) = epsN q p n := by
  have h1 : p / 2 ^ n = 0 := Nat.div_eq_of_lt hp
  have h2 : (2 ^ n + q) / 2 ^ n = 1 := div_hi n q hq
  have c1 : ¬ (p / 2 ^ n = 0 ∧ (2 ^ n + q) / 2 ^ n = 0) :=
    fun h => absurd (h2.symm.trans h.2) (by decide)
  rw [epsN_succ, if_neg c1, if_pos (And.intro h1 h2)]
  simp only [mod_hi n q hq, Nat.mod_eq_of_lt hp]

/-- QUADRANT (high, low): `e_(2^n+p) · e_q` carries `ε(p, q) · σ(q)`. -/
theorem hi_lo (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    epsN (2 ^ n + p) q (n + 1) = epsN p q n * sg q := by
  have h1 : (2 ^ n + p) / 2 ^ n = 1 := div_hi n p hp
  have h2 : q / 2 ^ n = 0 := Nat.div_eq_of_lt hq
  have c1 : ¬ ((2 ^ n + p) / 2 ^ n = 0 ∧ q / 2 ^ n = 0) :=
    fun h => absurd (h1.symm.trans h.1) (by decide)
  have c2 : ¬ ((2 ^ n + p) / 2 ^ n = 0 ∧ q / 2 ^ n = 1) :=
    fun h => absurd (h1.symm.trans h.1) (by decide)
  rw [epsN_succ, if_neg c1, if_neg c2, if_pos (And.intro h1 h2)]
  simp only [mod_hi n p hp, Nat.mod_eq_of_lt hq, sg]

/-- QUADRANT (high, high): `e_(2^n+p) · e_(2^n+q)` carries `ε(q, p) · (−σ(q))`. -/
theorem hi_hi (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    epsN (2 ^ n + p) (2 ^ n + q) (n + 1) = epsN q p n * sgh q := by
  have h1 : (2 ^ n + p) / 2 ^ n = 1 := div_hi n p hp
  have h2 : (2 ^ n + q) / 2 ^ n = 1 := div_hi n q hq
  have c1 : ¬ ((2 ^ n + p) / 2 ^ n = 0 ∧ (2 ^ n + q) / 2 ^ n = 0) :=
    fun h => absurd (h1.symm.trans h.1) (by decide)
  have c2 : ¬ ((2 ^ n + p) / 2 ^ n = 0 ∧ (2 ^ n + q) / 2 ^ n = 1) :=
    fun h => absurd (h1.symm.trans h.1) (by decide)
  have c3 : ¬ ((2 ^ n + p) / 2 ^ n = 1 ∧ (2 ^ n + q) / 2 ^ n = 0) :=
    fun h => absurd (h2.symm.trans h.2) (by decide)
  rw [epsN_succ, if_neg c1, if_neg c2, if_neg c3]
  simp only [mod_hi n p hp, mod_hi n q hq, sgh]

/-! ## 4. The sign identities of the basis, on every rung -/

/-- the unit on the right: `e_i e_0 = e_i`, `ε(i, 0) = 1`. -/
theorem eps_zero_right : ∀ (n i : Nat), i < 2 ^ n → epsN i 0 n = 1
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    rcases split_idx n i hi with h | ⟨p, hp, rfl⟩
    · rw [lo_lo n i 0 h (Nat.two_pow_pos n)]
      exact eps_zero_right n i h
    · rw [hi_lo n p 0 hp (Nat.two_pow_pos n), eps_zero_right n p hp, sg_zero, Int.mul_one]

/-- the unit on the left: `e_0 e_j = e_j`, `ε(0, j) = 1`. -/
theorem eps_zero_left : ∀ (n j : Nat), j < 2 ^ n → epsN 0 j n = 1
  | 0, _, _ => rfl
  | n + 1, j, hj => by
    rcases split_idx n j hj with h | ⟨q, hq, rfl⟩
    · rw [lo_lo n 0 j (Nat.two_pow_pos n) h]
      exact eps_zero_left n j h
    · rw [lo_hi n 0 q (Nat.two_pow_pos n) hq]
      exact eps_zero_right n q hq

/-- every product of two units is a unit with sign `±1`. -/
theorem eps_pm : ∀ (n i j : Nat), i < 2 ^ n → j < 2 ^ n → epsN i j n = 1 ∨ epsN i j n = -1
  | 0, _, _, _, _ => Or.inl rfl
  | n + 1, i, j, hi, hj => by
    rcases split_idx n i hi with hi' | ⟨p, hp, rfl⟩ <;> rcases split_idx n j hj with hj' | ⟨q, hq, rfl⟩
    · rw [lo_lo n i j hi' hj']
      exact eps_pm n i j hi' hj'
    · rw [lo_hi n i q hi' hq]
      exact eps_pm n q i hq hi'
    · rw [hi_lo n p j hp hj']
      rcases eps_pm n p j hp hj' with h | h <;> rcases sg_pm j with s | s <;> rw [h, s] <;> decide
    · rw [hi_hi n p q hp hq]
      rcases eps_pm n q p hq hp with h | h <;> rcases sgh_pm q with s | s <;> rw [h, s] <;> decide

/-- every imaginary unit squares to `−1`: `ε(i, i) = −1` for `i ≥ 1`. -/
theorem eps_self : ∀ (n i : Nat), 0 < i → i < 2 ^ n → epsN i i n = -1
  | 0, _, h0, hi => absurd hi (by omega)
  | n + 1, i, h0, hi => by
    rcases split_idx n i hi with h | ⟨p, hp, rfl⟩
    · rw [lo_lo n i i h h]
      exact eps_self n i h0 h
    · rw [hi_hi n p p hp hp]
      by_cases hp0 : p = 0
      · rw [hp0, eps_zero_right n 0 (Nat.two_pow_pos n), sgh_zero, Int.one_mul]
      · rw [eps_self n p (Nat.pos_of_ne_zero hp0) hp, sgh_ne hp0, Int.mul_one]

/-- distinct imaginary units anticommute: `ε(i, j) = −ε(j, i)`. -/
theorem eps_anticomm : ∀ (n i j : Nat), 0 < i → 0 < j → i ≠ j → i < 2 ^ n → j < 2 ^ n →
    epsN i j n = -epsN j i n
  | 0, _, _, hi0, _, _, hi, _ => absurd hi (by omega)
  | n + 1, i, j, hi0, hj0, hij, hi, hj => by
    rcases split_idx n i hi with hi' | ⟨p, hp, rfl⟩ <;> rcases split_idx n j hj with hj' | ⟨q, hq, rfl⟩
    · rw [lo_lo n i j hi' hj', lo_lo n j i hj' hi']
      exact eps_anticomm n i j hi0 hj0 hij hi' hj'
    · rw [lo_hi n i q hi' hq, hi_lo n q i hq hi', sg_ne (show i ≠ 0 by omega), Int.mul_neg, Int.mul_one,
        Int.neg_neg]
    · rw [hi_lo n p j hp hj', lo_hi n j p hj' hp, sg_ne (show j ≠ 0 by omega), Int.mul_neg, Int.mul_one]
    · have hpq : p ≠ q := fun h => hij (by rw [h])
      rw [hi_hi n p q hp hq, hi_hi n q p hq hp]
      by_cases hp0 : p = 0
      · have hq0 : q ≠ 0 := by omega
        rw [hp0, eps_zero_right n q hq, eps_zero_left n q hq, sgh_ne hq0, sgh_zero] <;> decide
      · by_cases hq0 : q = 0
        · rw [hq0, eps_zero_left n p hp, eps_zero_right n p hp, sgh_ne hp0, sgh_zero] <;> decide
        · rw [sgh_ne hq0, sgh_ne hp0, Int.mul_one, Int.mul_one]
          exact eps_anticomm n q p (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero hp0) (Ne.symm hpq) hq hp

/-- two signs whose product is `−1` are opposite. -/
theorem neg_of_mul (X Y : Int) (hX : X = 1 ∨ X = -1) (hY : Y = 1 ∨ Y = -1) (h : X * Y = -1) : Y = -X := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    first
      | rfl
      | decide
      | exact absurd h (by decide)

/-- right alternativity on rung `n` follows from left alternativity on rung `n`:
`ε(k, d) ε(k ⊕ d, d) = −1`, i.e. `(e_k e_d) e_d = e_k (e_d e_d) = −e_k`, for every imaginary `d`. -/
theorem right_of_left (n : Nat)
    (hLA : ∀ D k : Nat, 0 < D → D < 2 ^ n → k < 2 ^ n → epsN D k n * epsN D (k ^^^ D) n = -1)
    (D k : Nat) (hD0 : 0 < D) (hD : D < 2 ^ n) (hk : k < 2 ^ n) : epsN k D n * epsN (k ^^^ D) D n = -1 := by
  by_cases hk0 : k = 0
  · rw [hk0, Nat.zero_xor, eps_zero_left n D hD, eps_self n D hD0 hD] <;> decide
  · by_cases hkD : k = D
    · rw [hkD, Nat.xor_self, eps_self n D hD0 hD, eps_zero_left n D hD] <;> decide
    · have hx0 : k ^^^ D ≠ 0 := xor_ne_zero hkD
      have hxD : k ^^^ D ≠ D := xor_ne_right hk0
      rw [eps_anticomm n k D (Nat.pos_of_ne_zero hk0) hD0 hkD hk hD,
        eps_anticomm n (k ^^^ D) D (Nat.pos_of_ne_zero hx0) hD0 hxD (Nat.xor_lt_two_pow hk hD) hD,
        Int.neg_mul_neg]
      exact hLA D k hD0 hD hk

/-- LEFT ALTERNATIVITY ON THE BASIS, every rung: `ε(d, k) ε(d, k ⊕ d) = −1`, i.e. `e_d (e_d e_k) = (e_d e_d) e_k
= −e_k`, for every imaginary `d` and every `k`. -/
theorem eps_left_alt : ∀ (n D k : Nat), 0 < D → D < 2 ^ n → k < 2 ^ n → epsN D k n * epsN D (k ^^^ D) n = -1
  | 0, _, _, _, hD, _ => absurd hD (by omega)
  | n + 1, D, k, hD0, hD, hk => by
    have IH := eps_left_alt n
    rcases split_idx n D hD with hD' | ⟨Dl, hDl, rfl⟩ <;> rcases split_idx n k hk with hk' | ⟨kl, hkl, rfl⟩
    · -- D low, k low
      rw [lo_lo n D k hD' hk', lo_lo n D (k ^^^ D) hD' (Nat.xor_lt_two_pow hk' hD')]
      exact IH D k hD0 hD' hk'
    · -- D low, k high: right alternativity on rung n
      rw [xor_hi_lo n kl D hkl hD', lo_hi n D kl hD' hkl, lo_hi n D (kl ^^^ D) hD' (Nat.xor_lt_two_pow hkl hD')]
      exact right_of_left n IH D kl hD0 hD' hkl
    · -- D high, k low
      rw [xor_lo_hi n k Dl hk' hDl, hi_lo n Dl k hDl hk', hi_hi n Dl (k ^^^ Dl) hDl (Nat.xor_lt_two_pow hk' hDl)]
      by_cases hDl0 : Dl = 0
      · rw [hDl0, Nat.xor_zero, eps_zero_left n k hk', eps_zero_right n k hk']
        rcases sg_sgh k with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rw [s1, s2] <;> decide
      · have hDlp : 0 < Dl := Nat.pos_of_ne_zero hDl0
        by_cases hk0 : k = 0
        · rw [hk0, Nat.zero_xor, eps_zero_right n Dl hDl, eps_self n Dl hDlp hDl, sg_zero, sgh_ne hDl0] <;>
            decide
        · by_cases hkD : k = Dl
          · rw [hkD, Nat.xor_self, eps_self n Dl hDlp hDl, eps_zero_left n Dl hDl, sg_ne hDl0, sgh_zero] <;>
              decide
          · have hx0 : k ^^^ Dl ≠ 0 := xor_ne_zero hkD
            have hxD : k ^^^ Dl ≠ Dl := xor_ne_right hk0
            have hxl : k ^^^ Dl < 2 ^ n := Nat.xor_lt_two_pow hk' hDl
            have hrel := neg_of_mul _ _ (eps_pm n Dl k hDl hk') (eps_pm n Dl (k ^^^ Dl) hDl hxl)
              (IH Dl k hDlp hDl hk')
            rw [sg_ne hk0, sgh_ne hx0, eps_anticomm n (k ^^^ Dl) Dl (Nat.pos_of_ne_zero hx0) hDlp hxD hxl hDl,
              hrel]
            rcases eps_pm n Dl k hDl hk' with h | h <;> rw [h] <;> decide
    · -- D high, k high
      rw [xor_hi_hi n kl Dl hkl hDl, hi_hi n Dl kl hDl hkl, hi_lo n Dl (kl ^^^ Dl) hDl (Nat.xor_lt_two_pow hkl hDl)]
      by_cases hDl0 : Dl = 0
      · rw [hDl0, Nat.xor_zero, eps_zero_right n kl hkl, eps_zero_left n kl hkl]
        rcases sg_sgh kl with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rw [s1, s2] <;> decide
      · have hDlp : 0 < Dl := Nat.pos_of_ne_zero hDl0
        by_cases hkl0 : kl = 0
        · rw [hkl0, Nat.zero_xor, eps_zero_left n Dl hDl, eps_self n Dl hDlp hDl, sgh_zero, sg_ne hDl0] <;>
            decide
        · by_cases hklD : kl = Dl
          · rw [hklD, Nat.xor_self, eps_self n Dl hDlp hDl, eps_zero_right n Dl hDl, sgh_ne hDl0, sg_zero] <;>
              decide
          · have hx0 : kl ^^^ Dl ≠ 0 := xor_ne_zero hklD
            have hxl : kl ^^^ Dl < 2 ^ n := Nat.xor_lt_two_pow hkl hDl
            have hrel := neg_of_mul _ _ (eps_pm n Dl kl hDl hkl) (eps_pm n Dl (kl ^^^ Dl) hDl hxl)
              (IH Dl kl hDlp hDl hkl)
            rw [sgh_ne hkl0, sg_ne hx0, eps_anticomm n kl Dl (Nat.pos_of_ne_zero hkl0) hDlp hklD hkl hDl, hrel]
            rcases eps_pm n Dl kl hDl hkl with h | h <;> rw [h] <;> decide

/-- RIGHT ALTERNATIVITY ON THE BASIS, every rung: `ε(k, d) ε(k ⊕ d, d) = −1`, i.e. `(e_k e_d) e_d = −e_k`. -/
theorem eps_right_alt (n D k : Nat) (hD0 : 0 < D) (hD : D < 2 ^ n) (hk : k < 2 ^ n) :
    epsN k D n * epsN (k ^^^ D) D n = -1 :=
  right_of_left n (eps_left_alt n) D k hD0 hD hk

/-- right alternativity as a rewrite: `ε(p ⊕ r, r) = −ε(p, r)` for imaginary `r`. -/
theorem ra_flip (n p r : Nat) (hp : p < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r ≠ 0) :
    epsN (p ^^^ r) r n = -epsN p r n :=
  neg_of_mul _ _ (eps_pm n p r hp hr) (eps_pm n (p ^^^ r) r (Nat.xor_lt_two_pow hp hr) hr)
    (eps_right_alt n r p (Nat.pos_of_ne_zero hr0) hr hp)

/-- left alternativity as a rewrite: `ε(r, p ⊕ r) = −ε(r, p)` for imaginary `r`. -/
theorem la_flip (n p r : Nat) (hp : p < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r ≠ 0) :
    epsN r (p ^^^ r) n = -epsN r p n :=
  neg_of_mul _ _ (eps_pm n r p hr hp) (eps_pm n r (p ^^^ r) hr (Nat.xor_lt_two_pow hp hr))
    (eps_left_alt n r p (Nat.pos_of_ne_zero hr0) hr hp)

/-! ## 5. The count -/

/-- `NA n x`: the number of ordered pairs `(a, b)` of imaginary units of `𝔸_n` (`1 ≤ a, b < 2^n`) that fail to
associate with `e_x`, `(e_a e_b) e_x ≠ e_a (e_b e_x)`.  Both sides are `± e_(a⊕b⊕x)`: the left carries
`ε(a,b) ε(a⊕b,x)`, the right `ε(b,x) ε(a,b⊕x)`, and the pair fails when the two signs differ. -/
def NA (n x : Nat) : Nat :=
  csum (2 ^ n) fun a => csum (2 ^ n) fun b =>
    if 1 ≤ a ∧ 1 ≤ b ∧ epsN a b n * epsN (a ^^^ b) x n ≠ epsN b x n * epsN a (b ^^^ x) n then 1 else 0

/-- the failure indicator of one pair `(a, b)` against `e_x` on rung `m`, with no restriction on `a, b`. -/
def fails (m x a b : Nat) : Nat :=
  if epsN a b m * epsN (a ^^^ b) x m = epsN b x m * epsN a (b ^^^ x) m then 0 else 1

/-- the failures over the whole square below `2^m`, the row `a = 0` and the column `b = 0` included. -/
def Ffull (m x : Nat) : Nat := csum (2 ^ m) (fun a => csum (2 ^ m) (fun b => fails m x a b))

/-- the four quadrants of rung `n + 1` at one `(p, q)` below `2^n`: the failures of `(p, q)`, `(p, 2^n + q)`,
`(2^n + p, q)` and `(2^n + p, 2^n + q)` against `e_x`. -/
def V4 (n x p q : Nat) : Nat :=
  fails (n + 1) x p q + fails (n + 1) x p (2 ^ n + q) +
    (fails (n + 1) x (2 ^ n + p) q + fails (n + 1) x (2 ^ n + p) (2 ^ n + q))

/-- the unit `e_0` is never part of a failing pair: a pair with `a = 0` or `b = 0` associates with every `e_x`,
so counting over imaginary `a, b` or over all `a, b` gives the same number. -/
theorem NA_term (m x a b : Nat) (hx : x < 2 ^ m) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (if 1 ≤ a ∧ 1 ≤ b ∧ epsN a b m * epsN (a ^^^ b) x m ≠ epsN b x m * epsN a (b ^^^ x) m then 1 else 0)
      = fails m x a b := by
  unfold fails
  have hL0 : a = 0 → epsN a b m * epsN (a ^^^ b) x m = epsN b x m * epsN a (b ^^^ x) m := by
    intro h0
    subst h0
    rw [Nat.zero_xor, eps_zero_left m b hb, eps_zero_left m (b ^^^ x) (Nat.xor_lt_two_pow hb hx), Int.one_mul,
      Int.mul_one]
  have hR0 : b = 0 → epsN a b m * epsN (a ^^^ b) x m = epsN b x m * epsN a (b ^^^ x) m := by
    intro h0
    subst h0
    rw [Nat.xor_zero, Nat.zero_xor, eps_zero_right m a ha, eps_zero_left m x hx]
  by_cases hE : epsN a b m * epsN (a ^^^ b) x m = epsN b x m * epsN a (b ^^^ x) m
  · have hn : ¬ (1 ≤ a ∧ 1 ≤ b ∧ epsN a b m * epsN (a ^^^ b) x m ≠ epsN b x m * epsN a (b ^^^ x) m) :=
      fun h => h.2.2 hE
    rw [if_pos hE, if_neg hn]
  · have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exact absurd (hL0 h0) hE
      · exact h0
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact absurd (hR0 h0) hE
      · exact h0
    have hp : 1 ≤ a ∧ 1 ≤ b ∧ epsN a b m * epsN (a ^^^ b) x m ≠ epsN b x m * epsN a (b ^^^ x) m :=
      ⟨ha1, hb1, hE⟩
    rw [if_neg hE, if_pos hp]

/-- `NA` equals the count over the whole square. -/
theorem NA_eq_full (m x : Nat) (hx : x < 2 ^ m) : NA m x = Ffull m x := by
  unfold NA Ffull
  apply csum_congr
  intro a ha
  apply csum_congr
  intro b hb
  exact NA_term m x a b hx ha hb

/-- the square of rung `n + 1` is the sum, over `(p, q)` below `2^n`, of its four quadrants at `(p, q)`. -/
theorem full_split (n x : Nat) : Ffull (n + 1) x = csum (2 ^ n) (fun p => csum (2 ^ n) (fun q => V4 n x p q)) := by
  unfold Ffull
  rw [two_pow_succ n]
  exact csum_square_split (2 ^ n) (fails (n + 1) x)

/-! ## 6. The pairing of the four quadrants -/

/-- the pairing value off the special points: `0` when `p ∈ {0, r}`, else `2`. -/
def wp (r p : Nat) : Nat := if p = 0 then 0 else if p = r then 0 else 2

/-- the pairing value for `x = r` or `x = 2^n + r`: `wp r p` when `q ∈ {0, r}`, else `2`. -/
def wq (r p q : Nat) : Nat := if q = 0 then wp r p else if q = r then wp r p else 2

/-- the pairing value for the doubling unit `x = 2^n`: `4` when `p`, `q` are distinct imaginary units, else `0`. -/
def wu (p q : Nat) : Nat := if p = 0 then 0 else if q = 0 then 0 else if q = p then 0 else 4

/-- `wp r 0 = 0`. -/
theorem wp_zero (r : Nat) : wp r 0 = 0 := by unfold wp; rw [if_pos rfl]

/-- `wp r r = 0` for `r ≠ 0`. -/
theorem wp_self (r : Nat) (hr0 : r ≠ 0) : wp r r = 0 := by unfold wp; rw [if_neg hr0, if_pos rfl]

/-- `wp r p = 2` for `p ∉ {0, r}`. -/
theorem wp_gen (r p : Nat) (hp0 : p ≠ 0) (hpr : p ≠ r) : wp r p = 2 := by
  unfold wp; rw [if_neg hp0, if_neg hpr]

/-- `wq r p 0 = wp r p`. -/
theorem wq_zero (r p : Nat) : wq r p 0 = wp r p := by unfold wq; rw [if_pos rfl]

/-- `wq r p r = wp r p` for `r ≠ 0`. -/
theorem wq_self (r p : Nat) (hr0 : r ≠ 0) : wq r p r = wp r p := by unfold wq; rw [if_neg hr0, if_pos rfl]

/-- `wq r p q = 2` for `q ∉ {0, r}`. -/
theorem wq_gen (r p q : Nat) (hq0 : q ≠ 0) (hqr : q ≠ r) : wq r p q = 2 := by
  unfold wq; rw [if_neg hq0, if_neg hqr]

/-- `wu 0 q = 0`. -/
theorem wu_p0 (q : Nat) : wu 0 q = 0 := by unfold wu; rw [if_pos rfl]

/-- `wu p 0 = 0`. -/
theorem wu_q0 (p : Nat) : wu p 0 = 0 := by
  unfold wu
  by_cases h : p = 0
  · rw [if_pos h]
  · rw [if_neg h, if_pos rfl]

/-- `wu p p = 0`. -/
theorem wu_diag (p : Nat) : wu p p = 0 := by
  unfold wu
  by_cases h : p = 0
  · rw [if_pos h]
  · rw [if_neg h, if_neg h, if_pos rfl]

/-- `wu p q = 4` for distinct imaginary `p`, `q`. -/
theorem wu_gen (p q : Nat) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqp : q ≠ p) : wu p q = 4 := by
  unfold wu; rw [if_neg hp0, if_neg hq0, if_neg hqp]

/-- for imaginary `p`, `wu p q` is the two-point pattern in `q` with points `0` and `p`. -/
theorem wu_of_ne (p q : Nat) (hp0 : p ≠ 0) : wu p q = if q = 0 then 0 else if q = p then 0 else 4 := by
  unfold wu; rw [if_neg hp0]

/-- `e_p` and `e_r` (`r` imaginary) commute exactly when `p ∈ {0, r}`; twice the non-commuting indicator is
`wp r p`. -/
theorem flip_count (n p r : Nat) (hp : p < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r ≠ 0) :
    2 * (if epsN p r n = epsN r p n then 0 else 1) = wp r p := by
  by_cases hp0 : p = 0
  · rw [hp0, eps_zero_left n r hr, eps_zero_right n r hr, wp_zero] <;> decide
  · by_cases hpr : p = r
    · rw [hpr, if_pos rfl, wp_self r hr0] <;> decide
    · rw [eps_anticomm n r p (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero hp0) (Ne.symm hpr) hr hp,
        wp_gen r p hp0 hpr]
      rcases eps_pm n p r hp hr with h | h <;> rw [h] <;> decide

/-- `e_p` and `e_q` commute exactly when `p = 0`, `q = 0` or `p = q`; four times the non-commuting indicator is
`wu p q`. -/
theorem unit_flip (n p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    4 * (if epsN p q n = epsN q p n then 0 else 1) = wu p q := by
  by_cases hp0 : p = 0
  · rw [hp0, wu_p0 q, eps_zero_left n q hq, eps_zero_right n q hq] <;> decide
  · by_cases hq0 : q = 0
    · rw [hq0, wu_q0 p, eps_zero_right n p hp, eps_zero_left n p hp] <;> decide
    · by_cases hqp : q = p
      · rw [hqp, wu_diag p, if_pos rfl] <;> decide
      · rw [wu_gen p q hp0 hq0 hqp,
          eps_anticomm n q p (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero hp0) hqp hq hp]
        rcases eps_pm n p q hp hq with h | h <;> rw [h] <;> decide

/-- PAIRING, `x = r` below the doubling (`1 ≤ r < 2^n`), `q ∉ {0, r}`: the four quadrants of `(p, q)` fail
exactly twice, whatever the signs of rung `n` are. -/
theorem V_lo_gen (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hq0 : q ≠ 0) (hqr : q ≠ r) : V4 n r p q = 2 := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  have hqr0 : q ^^^ r ≠ 0 := xor_ne_zero hqr
  unfold V4 fails
  rw [xor_lo_hi n p q hp hq, xor_hi_lo n q r hq hr, xor_hi_lo n p q hp hq, xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_lo n (p ^^^ q) r hpq hr, lo_lo n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_lo n (p ^^^ q) r hpq hr, hi_lo n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl]
  simp only [sg_ne hq0, sg_ne hr0, sg_ne hqr0, sgh_ne hq0, sgh_ne hqr0]
  rcases eps_pm n p q hp hq with h1 | h1 <;>
    rcases eps_pm n (p ^^^ q) r hpq hr with h2 | h2 <;>
    rcases eps_pm n q r hq hr with h3 | h3 <;>
    rcases eps_pm n p (q ^^^ r) hp hqrl with h4 | h4 <;>
    rcases eps_pm n q p hq hp with h5 | h5 <;>
    rcases eps_pm n (q ^^^ r) p hqrl hp with h6 | h6 <;>
    simp only [h1, h2, h3, h4, h5, h6] <;> decide

/-- PAIRING, `x = r` below the doubling, `q = 0`: the four quadrants fail twice when `e_p`, `e_r` do not commute,
else never. -/
theorem V_lo_q0 (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hq0 : q = 0) : V4 n r p q = 2 * (if epsN p r n = epsN r p n then 0 else 1) := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  unfold V4 fails
  rw [xor_lo_hi n p q hp hq, xor_hi_lo n q r hq hr, xor_hi_lo n p q hp hq, xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_lo n (p ^^^ q) r hpq hr, lo_lo n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_lo n (p ^^^ q) r hpq hr, hi_lo n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl]
  rw [hq0]
  simp only [Nat.xor_zero, Nat.zero_xor, eps_zero_right n p hp, eps_zero_left n r hr, eps_zero_left n p hp,
    sg_zero, sgh_zero, sg_ne hr0, sgh_ne hr0]
  rcases eps_pm n p r hp hr with h1 | h1 <;> rcases eps_pm n r p hr hp with h2 | h2 <;>
    simp only [h1, h2] <;> decide

/-- PAIRING, `x = r` below the doubling, `q = r`: the four quadrants fail twice when `e_p`, `e_r` do not commute,
else never (right alternativity `(e_p e_r) e_r = −e_p` does the work). -/
theorem V_lo_qr (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hqr : q = r) : V4 n r p q = 2 * (if epsN p r n = epsN r p n then 0 else 1) := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  unfold V4 fails
  rw [xor_lo_hi n p q hp hq, xor_hi_lo n q r hq hr, xor_hi_lo n p q hp hq, xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_lo n (p ^^^ q) r hpq hr, lo_lo n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_lo n (p ^^^ q) r hpq hr, hi_lo n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl]
  rw [hqr]
  simp only [Nat.xor_self, eps_zero_right n p hp, eps_zero_left n p hp, eps_self n r (Nat.pos_of_ne_zero hr0) hr,
    sg_zero, sgh_zero, sg_ne hr0, sgh_ne hr0, ra_flip n p r hp hr hr0]
  rcases eps_pm n p r hp hr with h1 | h1 <;> rcases eps_pm n r p hr hp with h2 | h2 <;>
    simp only [h1, h2] <;> decide

/-- PAIRING, `x = r` below the doubling (`1 ≤ r < 2^n`): the four quadrants of `(p, q)` fail `wq r p q` times —
`0` when `p` and `q` both lie in `{0, r}`, else `2`. -/
theorem V_lo (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r ≠ 0) :
    V4 n r p q = wq r p q := by
  by_cases hq0 : q = 0
  · rw [V_lo_q0 n p q r hp hq hr hr0 hq0, hq0, wq_zero]
    exact flip_count n p r hp hr hr0
  · by_cases hqr : q = r
    · rw [V_lo_qr n p q r hp hq hr hr0 hqr, hqr, wq_self r p hr0]
      exact flip_count n p r hp hr hr0
    · rw [wq_gen r p q hq0 hqr]
      exact V_lo_gen n p q r hp hq hr hr0 hq0 hqr

/-- PAIRING, `x = 2^n + r` above the doubling (`1 ≤ r < 2^n`), `q ∉ {0, r}`: the four quadrants fail exactly
twice, whatever the signs of rung `n` are. -/
theorem V_top_gen (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hq0 : q ≠ 0) (hqr : q ≠ r) : V4 n (2 ^ n + r) p q = 2 := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  have hqr0 : q ^^^ r ≠ 0 := xor_ne_zero hqr
  unfold V4 fails
  rw [xor_lo_hi n q r hq hr, xor_lo_hi n p q hp hq, xor_hi_hi n q r hq hr, xor_hi_lo n p q hp hq,
    xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_hi n (p ^^^ q) r hpq hr, lo_hi n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_hi n (p ^^^ q) r hpq hr, hi_hi n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl]
  simp only [sg_ne hq0, sgh_ne hr0, sgh_ne hqr0, sgh_ne hq0, sg_ne hqr0]
  rcases eps_pm n p q hp hq with h1 | h1 <;>
    rcases eps_pm n r (p ^^^ q) hr hpq with h2 | h2 <;>
    rcases eps_pm n r q hr hq with h3 | h3 <;>
    rcases eps_pm n (q ^^^ r) p hqrl hp with h4 | h4 <;>
    rcases eps_pm n q p hq hp with h5 | h5 <;>
    rcases eps_pm n p (q ^^^ r) hp hqrl with h6 | h6 <;>
    simp only [h1, h2, h3, h4, h5, h6] <;> decide

/-- PAIRING, `x = 2^n + r` above the doubling, `q = 0`: twice the non-commuting indicator of `e_p`, `e_r`. -/
theorem V_top_q0 (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hq0 : q = 0) : V4 n (2 ^ n + r) p q = 2 * (if epsN p r n = epsN r p n then 0 else 1) := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  unfold V4 fails
  rw [xor_lo_hi n q r hq hr, xor_lo_hi n p q hp hq, xor_hi_hi n q r hq hr, xor_hi_lo n p q hp hq,
    xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_hi n (p ^^^ q) r hpq hr, lo_hi n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_hi n (p ^^^ q) r hpq hr, hi_hi n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl]
  rw [hq0]
  simp only [Nat.xor_zero, Nat.zero_xor, eps_zero_right n p hp, eps_zero_right n r hr, eps_zero_left n p hp,
    sg_zero, sgh_zero, sg_ne hr0, sgh_ne hr0]
  rcases eps_pm n p r hp hr with h1 | h1 <;> rcases eps_pm n r p hr hp with h2 | h2 <;>
    simp only [h1, h2] <;> decide

/-- PAIRING, `x = 2^n + r` above the doubling, `q = r`: twice the non-commuting indicator of `e_p`, `e_r` (left
alternativity `e_r (e_r e_p) = −e_p` does the work). -/
theorem V_top_qr (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n)
    (hr0 : r ≠ 0) (hqr : q = r) : V4 n (2 ^ n + r) p q = 2 * (if epsN p r n = epsN r p n then 0 else 1) := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  unfold V4 fails
  rw [xor_lo_hi n q r hq hr, xor_lo_hi n p q hp hq, xor_hi_hi n q r hq hr, xor_hi_lo n p q hp hq,
    xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_hi n (p ^^^ q) r hpq hr, lo_hi n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_hi n (p ^^^ q) r hpq hr, hi_hi n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl]
  rw [hqr]
  simp only [Nat.xor_self, eps_zero_right n p hp, eps_zero_left n p hp, eps_self n r (Nat.pos_of_ne_zero hr0) hr,
    sg_zero, sgh_zero, sg_ne hr0, sgh_ne hr0, la_flip n p r hp hr hr0]
  rcases eps_pm n p r hp hr with h1 | h1 <;> rcases eps_pm n r p hr hp with h2 | h2 <;>
    simp only [h1, h2] <;> decide

/-- PAIRING, `x = 2^n + r` above the doubling (`1 ≤ r < 2^n`): the four quadrants of `(p, q)` fail `wq r p q`
times — `0` when `p` and `q` both lie in `{0, r}`, else `2`. -/
theorem V_top (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r ≠ 0) :
    V4 n (2 ^ n + r) p q = wq r p q := by
  by_cases hq0 : q = 0
  · rw [V_top_q0 n p q r hp hq hr hr0 hq0, hq0, wq_zero]
    exact flip_count n p r hp hr hr0
  · by_cases hqr : q = r
    · rw [V_top_qr n p q r hp hq hr hr0 hqr, hqr, wq_self r p hr0]
      exact flip_count n p r hp hr hr0
    · rw [wq_gen r p q hq0 hqr]
      exact V_top_gen n p q r hp hq hr hr0 hq0 hqr

/-- PAIRING, the doubling unit `x = 2^n` (written `2^n + r` with `r = 0`): the four quadrants of `(p, q)` fail
`4` times when `p`, `q` are distinct imaginary units and never otherwise. -/
theorem V_unit (n p q r : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hr : r < 2 ^ n) (hr0 : r = 0) :
    V4 n (2 ^ n + r) p q = wu p q := by
  have hpq : p ^^^ q < 2 ^ n := Nat.xor_lt_two_pow hp hq
  have hqrl : q ^^^ r < 2 ^ n := Nat.xor_lt_two_pow hq hr
  unfold V4 fails
  rw [xor_lo_hi n q r hq hr, xor_lo_hi n p q hp hq, xor_hi_hi n q r hq hr, xor_hi_lo n p q hp hq,
    xor_hi_hi n p q hp hq]
  rw [lo_lo n p q hp hq, lo_hi n (p ^^^ q) r hpq hr, lo_hi n q r hq hr, lo_hi n p (q ^^^ r) hp hqrl,
    lo_hi n p q hp hq, hi_hi n (p ^^^ q) r hpq hr, hi_hi n q r hq hr, lo_lo n p (q ^^^ r) hp hqrl,
    hi_lo n p q hp hq, hi_hi n p (q ^^^ r) hp hqrl, hi_hi n p q hp hq, hi_lo n p (q ^^^ r) hp hqrl]
  rw [hr0]
  simp only [Nat.xor_zero, eps_zero_left n (p ^^^ q) hpq, eps_zero_left n q hq, sgh_zero, sgh_eq_neg q]
  rw [← unit_flip n p q hp hq]
  rcases eps_pm n p q hp hq with h1 | h1 <;> rcases eps_pm n q p hq hp with h2 | h2 <;>
    rcases sg_pm q with h3 | h3 <;> simp only [h1, h2, h3] <;> decide

/-! ## 7. Counting the pairing -/

/-- THE COUNT for `x = r` and `x = 2^n + r`: summing `wq r p q` over the square below `h` (`0 < r < h`) gives
`2h² − 8`. -/
theorem double_count (h r : Nat) (hr0 : 0 < r) (hrh : r < h) :
    csum h (fun p => csum h (fun q => wq r p q)) = 2 * (h * h) - 8 := by
  have inner : ∀ p, p < h →
      csum h (fun q => wq r p q) = (if p = 0 then 2 * h - 4 else if p = r then 2 * h - 4 else 2 * h) := by
    intro p _
    have e : csum h (fun q => wq r p q) + 2 + 2 = h * 2 + wp r p + wp r p :=
      csum_two h r (wp r p) (wp r p) 2 hr0 hrh
    by_cases hp0 : p = 0
    · rw [if_pos hp0]
      have hw : wp r p = 0 := by rw [hp0]; exact wp_zero r
      rw [hw] at e
      omega
    · by_cases hpr : p = r
      · rw [if_neg hp0, if_pos hpr]
        have hw : wp r p = 0 := by rw [hpr]; exact wp_self r (by omega)
        rw [hw] at e
        omega
      · rw [if_neg hp0, if_neg hpr]
        rw [wp_gen r p hp0 hpr] at e
        omega
  rw [csum_congr h (fun p => csum h (fun q => wq r p q))
    (fun p => if p = 0 then 2 * h - 4 else if p = r then 2 * h - 4 else 2 * h) inner]
  have e2 : csum h (fun p => if p = 0 then 2 * h - 4 else if p = r then 2 * h - 4 else 2 * h) + 2 * h + 2 * h
      = h * (2 * h) + (2 * h - 4) + (2 * h - 4) :=
    csum_two h r (2 * h - 4) (2 * h - 4) (2 * h) hr0 hrh
  rw [Nat.mul_left_comm h 2 h] at e2
  omega

/-- THE COUNT for the doubling unit: summing `wu p q` over the square below `h` (`h ≥ 2`) gives
`(h − 1)(4h − 8)`. -/
theorem unit_count (h : Nat) (hh : 2 ≤ h) :
    csum h (fun p => csum h (fun q => wu p q)) = (h - 1) * (4 * h - 8) := by
  have inner : ∀ p, p < h → csum h (fun q => wu p q) = (if p = 0 then 0 else 4 * h - 8) := by
    intro p hp
    by_cases hp0 : p = 0
    · rw [if_pos hp0]
      have hc : csum h (fun q => wu p q) = csum h (fun _ => 0) :=
        csum_congr h (fun q => wu p q) (fun _ => 0) (fun q _ => by rw [hp0]; exact wu_p0 q)
      rw [hc, csum_const, Nat.mul_zero]
    · rw [if_neg hp0]
      have hc : csum h (fun q => wu p q) = csum h (fun q => if q = 0 then 0 else if q = p then 0 else 4) :=
        csum_congr h (fun q => wu p q) (fun q => if q = 0 then 0 else if q = p then 0 else 4)
          (fun q _ => wu_of_ne p q hp0)
      have e : csum h (fun q => if q = 0 then 0 else if q = p then 0 else 4) + 4 + 4 = h * 4 + 0 + 0 :=
        csum_two h p 0 0 4 (by omega) hp
      rw [hc]
      omega
  rw [csum_congr h (fun p => csum h (fun q => wu p q)) (fun p => if p = 0 then 0 else 4 * h - 8) inner]
  have e : csum h (fun p => if p = 0 then 0 else 4 * h - 8) + (4 * h - 8) = csum h (fun _ => 4 * h - 8) + 0 :=
    csum_point 0 0 (fun _ => 4 * h - 8) h (by omega)
  rw [csum_const] at e
  have e3 := sub_one_mul_add h (4 * h - 8) (by omega)
  omega

/-! ## 8. The law -/

/-- BELOW THE DOUBLING: on rung `n + 1`, every imaginary `x < 2^n` fails to associate with exactly
`2·(2^n)² − 8` pairs of imaginary units. -/
theorem NA_low (n r : Nat) (hr0 : 0 < r) (hr : r < 2 ^ n) : NA (n + 1) r = 2 * (2 ^ n * 2 ^ n) - 8 := by
  rw [NA_eq_full (n + 1) r (by omega), full_split n r]
  have hV : csum (2 ^ n) (fun p => csum (2 ^ n) (fun q => V4 n r p q)) =
      csum (2 ^ n) (fun p => csum (2 ^ n) (fun q => wq r p q)) := by
    apply csum_congr
    intro p hp
    apply csum_congr
    intro q hq
    exact V_lo n p q r hp hq hr (by omega)
  rw [hV]
  exact double_count (2 ^ n) r hr0 hr

/-- ABOVE THE DOUBLING: on rung `n + 1`, every `x = 2^n + r` with `1 ≤ r < 2^n` fails to associate with exactly
`2·(2^n)² − 8` pairs of imaginary units. -/
theorem NA_top (n r : Nat) (hr0 : 0 < r) (hr : r < 2 ^ n) : NA (n + 1) (2 ^ n + r) = 2 * (2 ^ n * 2 ^ n) - 8 := by
  rw [NA_eq_full (n + 1) (2 ^ n + r) (by omega), full_split n (2 ^ n + r)]
  have hV : csum (2 ^ n) (fun p => csum (2 ^ n) (fun q => V4 n (2 ^ n + r) p q)) =
      csum (2 ^ n) (fun p => csum (2 ^ n) (fun q => wq r p q)) := by
    apply csum_congr
    intro p hp
    apply csum_congr
    intro q hq
    exact V_top n p q r hp hq hr (by omega)
  rw [hV]
  exact double_count (2 ^ n) r hr0 hr

/-- THE DOUBLING UNIT: on rung `m + 1` (`m ≥ 1`) the new unit `e_(2^m)` fails to associate with exactly
`(2^m − 1)(4·2^m − 8)` pairs — four for every ordered pair of distinct imaginary units of `𝔸_m`. -/
theorem NA_unit (m : Nat) (hm : 1 ≤ m) : NA (m + 1) (2 ^ m) = (2 ^ m - 1) * (4 * 2 ^ m - 8) := by
  have hpos := Nat.two_pow_pos m
  have e0 : NA (m + 1) (2 ^ m) = NA (m + 1) (2 ^ m + 0) :=
    congrArg (NA (m + 1)) (Nat.add_zero (2 ^ m)).symm
  rw [e0, NA_eq_full (m + 1) (2 ^ m + 0) (by omega), full_split m (2 ^ m + 0)]
  have hV : csum (2 ^ m) (fun p => csum (2 ^ m) (fun q => V4 m (2 ^ m + 0) p q)) =
      csum (2 ^ m) (fun p => csum (2 ^ m) (fun q => wu p q)) := by
    apply csum_congr
    intro p hp
    apply csum_congr
    intro q hq
    exact V_unit m p q 0 hp hq hpos rfl
  rw [hV]
  have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  exact unit_count (2 ^ m) (by omega)

/-- THE ASSOCIATOR LAW: on every rung `n ≥ 2` of the Cayley–Dickson tower, every imaginary unit `e_x`
(`0 < x < 2^n`) other than the rung's doubling unit `e_(2^(n−1))` fails to associate,
`(e_a e_b) e_x ≠ e_a (e_b e_x)`, with exactly `2^(2n−1) − 8` ordered pairs of imaginary units `(e_a, e_b)`. -/
theorem associator_law (n x : Nat) (hn : 2 ≤ n) (hx0 : 0 < x) (hxn : x < 2 ^ n) (hxu : x ≠ 2 ^ (n - 1)) :
    NA n x = 2 ^ (2 * n - 1) - 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hxu
  rw [show 2 * (m + 1) - 1 = m + m + 1 by omega, Nat.pow_add_one, Nat.pow_add, Nat.mul_comm (2 ^ m * 2 ^ m) 2]
  by_cases hlo : x < 2 ^ m
  · exact NA_low m x hx0 hlo
  · obtain ⟨r, rfl⟩ : ∃ r, x = 2 ^ m + r := ⟨x - 2 ^ m, by omega⟩
    exact NA_top m r (by omega) (by omega)

/-- THE DOUBLING UNIT'S LAW: on every rung `n ≥ 2` the doubling unit `e_(2^(n−1))` fails to associate with
exactly `(2^(n−1) − 1)(2^(n+1) − 8)` ordered pairs of imaginary units. -/
theorem associator_unit (n : Nat) (hn : 2 ≤ n) :
    NA n (2 ^ (n - 1)) = (2 ^ (n - 1) - 1) * (2 ^ (n + 1) - 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, NA_unit m (by omega), show 2 ^ (m + 1 + 1) = 4 * 2 ^ m by omega]

/-- THE ASSOCIATOR LAW FROM THE SEDENION ON (the form asked for): for every `n ≥ 4` and every `x` with
`0 < x < 2^n`, `x ≠ 2^(n−1)`, `NA n x = 2^(2n−1) − 8`. -/
theorem associator_law_from_rung4 (n x : Nat) (hn : 4 ≤ n) (hx0 : 0 < x) (hxn : x < 2 ^ n)
    (hxu : x ≠ 2 ^ (n - 1)) : NA n x = 2 ^ (2 * n - 1) - 8 :=
  associator_law n x (by omega) hx0 hxn hxu

/-- THE DOUBLING UNIT FROM THE SEDENION ON: for every `n ≥ 4`, `NA n 2^(n−1) = (2^(n−1) − 1)(2^(n+1) − 8)`. -/
theorem associator_unit_from_rung4 (n : Nat) (hn : 4 ≤ n) :
    NA n (2 ^ (n - 1)) = (2 ^ (n - 1) - 1) * (2 ^ (n + 1) - 8) :=
  associator_unit n (by omega)

/-- T176's STEP, now a consequence: for `n ≥ 2` and every imaginary `x < 2^n` other than `2^(n−1)`, one more
doubling adds exactly `3·2^(2n−1)` failing pairs. -/
theorem associator_step (n x : Nat) (hn : 2 ≤ n) (hx0 : 0 < x) (hxn : x < 2 ^ n) (hxu : x ≠ 2 ^ (n - 1)) :
    NA (n + 1) x = NA n x + 3 * 2 ^ (2 * n - 1) := by
  have hup : x < 2 ^ (n + 1) := by omega
  have hne : x ≠ 2 ^ (n + 1 - 1) := by rw [Nat.add_sub_cancel]; omega
  rw [associator_law (n + 1) x (by omega) hx0 hup hne, associator_law n x hn hx0 hxn hxu]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e4 : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2 * (m + 1 + 1) - 1 = 2 * m + 1 + 1 + 1 by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  omega

/-! ## 9. The three generation blocks of the 256 -/

/-- FROM RUNG 9 ON, the three generation blocks of the 256 (`x` from 64 to 255) are one number: every state of
them fails to associate with exactly `2^(2n−1) − 8` pairs on every rung `n ≥ 9`. -/
theorem generation_blocks_from_rung9 (n x : Nat) (hn : 9 ≤ n) (h64 : 64 ≤ x) (h256 : x < 256) :
    NA n x = 2 ^ (2 * n - 1) - 8 := by
  have e9 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have e8 : 2 ^ 8 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact associator_law n x (by omega) (by omega) (by omega) (by omega)

/-- the block totals from rung 9 on: each generation block `g = 1, 2, 3` (`x = 64g … 64g + 63`) totals
`64·(2^(2n−1) − 8)`. -/
theorem generation_block_sums_from_rung9 (n g : Nat) (hn : 9 ≤ n) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) :
    csum 64 (fun i => NA n (64 * g + i)) = 64 * (2 ^ (2 * n - 1) - 8) := by
  rw [csum_congr 64 (fun i => NA n (64 * g + i)) (fun _ => 2 ^ (2 * n - 1) - 8)
    (fun i hi => generation_blocks_from_rung9 n (64 * g + i) hn (by omega) (by omega))]
  exact csum_const 64 _

/-- RUNG 8, OFF THE UNIT: every state of the three generation blocks other than `x = 128` fails to associate with
exactly `2^15 − 8 = 32760` pairs of `𝔸₈`. -/
theorem rung8_off_unit (x : Nat) (h64 : 64 ≤ x) (h256 : x < 256) (hx : x ≠ 128) : NA 8 x = 32760 := by
  have h := associator_law 8 x (by decide) (by omega) (by omega) (by omega)
  omega

/-- RUNG 8, THE UNIT: `e₁₂₈`, the doubling unit of `𝔸₈`, fails to associate with `127·504 = 64008` pairs. -/
theorem rung8_unit : NA 8 128 = 64008 := by
  have h := associator_unit 8 (by decide)
  have e : (2 : Nat) ^ (8 - 1) = 128 := by decide
  rw [e] at h
  omega

/-- AT RUNG 8 THE BLOCK `[128, 192)` HOLDS THE UNIT: `128 = 2^(8−1)` lies in block `g = 2`, and its count `64008`
is not the block's common `32760`; it is the only such state of the three blocks (`rung8_off_unit`). -/
theorem rung8_block2_holds_unit :
    128 = 2 ^ (8 - 1) ∧ 128 / 64 = 2 ∧ NA 8 128 = 64008 ∧ NA 8 128 ≠ 2 ^ (2 * 8 - 1) - 8 := by
  refine ⟨by decide, by decide, rung8_unit, ?_⟩
  rw [rung8_unit]
  decide

/-- RUNG 8, BLOCK g = 1 (`x = 64 … 127`) totals `64·32760`. -/
theorem rung8_block1_sum : csum 64 (fun i => NA 8 (64 + i)) = 64 * 32760 := by
  rw [csum_congr 64 (fun i => NA 8 (64 + i)) (fun _ => 32760)
    (fun i hi => rung8_off_unit (64 + i) (by omega) (by omega) (by omega))]
  exact csum_const 64 32760

/-- RUNG 8, BLOCK g = 3 (`x = 192 … 255`) totals `64·32760`. -/
theorem rung8_block3_sum : csum 64 (fun i => NA 8 (192 + i)) = 64 * 32760 := by
  rw [csum_congr 64 (fun i => NA 8 (192 + i)) (fun _ => 32760)
    (fun i hi => rung8_off_unit (192 + i) (by omega) (by omega) (by omega))]
  exact csum_const 64 32760

/-- RUNG 8, BLOCK g = 2 (`x = 128 … 191`) totals `63·32760 + 64008 = 2127888`: the unit `e₁₂₈` sets it apart. -/
theorem rung8_block2_sum : csum 64 (fun i => NA 8 (128 + i)) = 63 * 32760 + 64008 := by
  have hpt : ∀ i, i < 64 → NA 8 (128 + i) = (if i = 0 then 64008 else 32760) := by
    intro i hi
    by_cases h0 : i = 0
    · rw [if_pos h0, h0]
      exact rung8_unit
    · rw [if_neg h0]
      exact rung8_off_unit (128 + i) (by omega) (by omega) (by omega)
  rw [csum_congr 64 (fun i => NA 8 (128 + i)) (fun i => if i = 0 then 64008 else 32760) hpt]
  have e : csum 64 (fun i => if i = 0 then 64008 else 32760) + 32760 = csum 64 (fun _ => 32760) + 64008 :=
    csum_point 0 64008 (fun _ => 32760) 64 (by decide)
  rw [csum_const] at e
  have e2 : 64 * 32760 + 64008 = 63 * 32760 + 64008 + 32760 := by omega
  exact Nat.add_right_cancel (e.trans e2)

/-! ## 10. Kernel-checked values (non-vacuity) -/

/-- the failing pairs themselves, as a list, for a cross-check of `NA` against a direct enumeration. -/
def failingPairs (n x : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ n)).flatMap fun a => (List.range (2 ^ n)).filterMap fun b =>
    if 1 ≤ a ∧ 1 ≤ b ∧ epsN a b n * epsN (a ^^^ b) x n ≠ epsN b x n * epsN a (b ^^^ x) n then some (a, b)
    else none

-- small kernel checks: the count on the sedenion and on 𝔸₅, against the closed forms
set_option maxHeartbeats 0 in
/-- the sedenion: `e₃` fails with `120 = 2⁷ − 8` pairs, the doubling unit `e₈` with `168 = 7·24`, and the list of
failing pairs for `e₃` has the same length as the count. -/
theorem NA_sedenion_values :
    NA 4 3 = 120 ∧ NA 4 8 = 168 ∧ (failingPairs 4 3).length = 120 := by
  decide +kernel

-- small kernel check on 𝔸₅
set_option maxHeartbeats 0 in
/-- `𝔸₅`: the doubling unit `e₁₆` fails with `840 = 15·56` pairs; `e₅` with `504 = 2⁹ − 8`. -/
theorem NA_rung5_values : NA 5 16 = 840 ∧ NA 5 5 = 504 := by
  decide +kernel

-- small kernel checks on the octonions and the sedenion, every state
set_option maxHeartbeats 0 in
/-- the octonions: every imaginary unit fails with `24` pairs (the doubling unit `e₄` included, `3·8 = 24`), the
unit `e₀` with none; the sedenion: `120` for every imaginary unit except the doubling unit `e₈` (`168`). -/
theorem NA_rungs_3_4_all :
    (List.range 8).map (NA 3) = [0, 24, 24, 24, 24, 24, 24, 24] ∧
    (List.range 16).map (NA 4) = [0, 120, 120, 120, 120, 120, 120, 120, 168, 120, 120, 120, 120, 120, 120, 120] := by
  decide +kernel

-- small kernel check of the four-quadrant pairing on the sedenion
set_option maxHeartbeats 0 in
/-- the pairing, read on the sedenion (`n = 3`, `h = 8`): for `x = 5`, `(p, q) = (2, 3)` fails twice and
`(0, 5)` never, `(2, 5)` twice; for the unit `x = 8`, `(2, 3)` fails four times and `(3, 3)` never. -/
theorem V4_sedenion_values :
    V4 3 5 2 3 = 2 ∧ V4 3 5 0 5 = 0 ∧ V4 3 5 2 5 = 2 ∧ V4 3 8 2 3 = 4 ∧ V4 3 8 3 3 = 0 := by
  decide +kernel

end Realization.Tenet.Generation.AssociatorCount
