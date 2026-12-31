import Mathlib

namespace Realization.Tenet.ZeroDivisorCount

-- THE CAYLEY–DICKSON SIGN COCYCLE (octonion_infinite_telescope.py / cayley §G):
--   e_i · e_j = ε(i,j) · e_{i⊕j},   index = XOR, sign = ε, derived from the doubling recursion.
def eps : ℕ → ℕ → ℕ → ℤ
  | _, _, 0 => 1
  | i, j, (n + 1) =>
    let h := 2 ^ n
    if i / h = 0 ∧ j / h = 0 then eps (i % h) (j % h) n
    else if i / h = 0 ∧ j / h = 1 then eps (j % h) (i % h) n
    else if i / h = 1 ∧ j / h = 0 then eps (i % h) (j % h) n * (if j % h = 0 then 1 else -1)
    else eps (j % h) (i % h) n * (if j % h = 0 then -1 else 1)

-- the zero-divisor sign condition (cayley §G):  (e_i±e_j)(e_k±e_l) = 0  in the same XOR class
--   ⟺  ε(i,k)·ε(j,l)·ε(i,l)·ε(j,k) = +1  (the four cross-terms cancel in pairs).
def zdCond (i j k l n : ℕ) : Prop := eps i k n * eps j l n * eps i l n * eps j k n = 1

-- THE EXACT ZERO-DIVISOR COUNT at dim 2^n  (cayley §G _zd_cocycle): ordered (i,j),(k,l) in one XOR
--   class, distinct, with the sign product +1.
def zdCount (n : ℕ) : ℕ :=
  (((Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ
    (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1)).filter
    (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)
              ∧ p.1 ^^^ p.2.1 = p.2.2.1 ^^^ p.2.2.2
              ∧ eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = 1)).card

-- THE FORMULA (cayley §G):  ZD(dim 2^n) = (2^n − 8)(2^(n−1) − 1)(2^(n−2) − 1).
def zdFormula (n : ℕ) : ℤ := (2 ^ n - 8) * (2 ^ (n - 1) - 1) * (2 ^ (n - 2) - 1)

-- ── engine sanity: the cocycle reproduces the octonion sign rule e_i² = −e_0 (ε(i,i) = −1, i ≥ 1). ──
example : eps 1 1 3 = -1 := by decide
example : eps 2 2 3 = -1 := by decide
example : eps 1 2 3 = 1 ∧ eps 2 1 3 = -1 := by decide   -- e₁e₂ = e₃, e₂e₁ = −e₃ (anticommute)

-- ── base of the count: ℂ, ℍ, 𝕆 are division algebras — zero count — matching the formula. ──
theorem zdFormula_C : zdFormula 1 = 0 := by decide
theorem zdFormula_H : zdFormula 2 = 0 := by decide
theorem zdFormula_O : zdFormula 3 = 0 := by decide
theorem zdFormula_S : zdFormula 4 = 168 := by decide

-- ════════════ GEAR 1 — foundational cocycle properties (induction on depth) ════════════
-- the identity unit e₀ acts trivially: ε(i,0) = ε(0,j) = 1  (for indices within dim 2^n).
theorem eps_zero_right : ∀ (n i : ℕ), i < 2 ^ n → eps i 0 n = 1
  | 0, _, _ => rfl
  | (n + 1), i, hi => by
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hmod : i % 2 ^ n < 2 ^ n := Nat.mod_lt i hpos
    have ih : eps (i % 2 ^ n) 0 n = 1 := eps_zero_right n (i % 2 ^ n) hmod
    have hi2 : i < 2 ^ n * 2 := by rw [pow_succ] at hi; exact hi
    have hdiv : i / 2 ^ n < 2 := Nat.div_lt_of_lt_mul hi2
    obtain ⟨d, hd⟩ : ∃ d, i / 2 ^ n = d := ⟨_, rfl⟩
    rw [hd] at hdiv
    have hd2 : d = 0 ∨ d = 1 := by omega
    simp only [eps, Nat.zero_div, Nat.zero_mod, hd]
    rcases hd2 with rfl | rfl <;> simp [ih]

theorem eps_zero_left : ∀ (n j : ℕ), j < 2 ^ n → eps 0 j n = 1
  | 0, _, _ => rfl
  | (n + 1), j, hj => by
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hmod : j % 2 ^ n < 2 ^ n := Nat.mod_lt j hpos
    have ihL : eps 0 (j % 2 ^ n) n = 1 := eps_zero_left n (j % 2 ^ n) hmod
    have ihR : eps (j % 2 ^ n) 0 n = 1 := eps_zero_right n (j % 2 ^ n) hmod
    have hj2 : j < 2 ^ n * 2 := by rw [pow_succ] at hj; exact hj
    have hdiv : j / 2 ^ n < 2 := Nat.div_lt_of_lt_mul hj2
    obtain ⟨d, hd⟩ : ∃ d, j / 2 ^ n = d := ⟨_, rfl⟩
    rw [hd] at hdiv
    have hd2 : d = 0 ∨ d = 1 := by omega
    simp only [eps, Nat.zero_div, Nat.zero_mod, hd]
    rcases hd2 with rfl | rfl <;> simp [ihL, ihR]

-- GEAR 2 — the diagonal: e_i² = −e₀, i.e. ε(i,i) = −1 for every imaginary unit i ≥ 1.
theorem eps_self : ∀ (n i : ℕ), 0 < i → i < 2 ^ n → eps i i n = -1
  | 0, i, hpos, hi => by exfalso; simp only [pow_zero] at hi; omega
  | (n + 1), i, hpos, hi => by
    have hp2 : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hi2 : i < 2 ^ n * 2 := by rw [pow_succ] at hi; exact hi
    have hdiv : i / 2 ^ n < 2 := Nat.div_lt_of_lt_mul hi2
    have hmod : i % 2 ^ n < 2 ^ n := Nat.mod_lt i hp2
    obtain ⟨d, hd⟩ : ∃ d, i / 2 ^ n = d := ⟨_, rfl⟩
    rw [hd] at hdiv
    have hd2 : d = 0 ∨ d = 1 := by omega
    rcases hd2 with hd2 | hd2
    · -- d = 0 ⟹ i < 2^n: lies in the low half, recurse
      have hlt : i < 2 ^ n := by
        by_contra hc; push_neg at hc
        have h1 : 1 ≤ i / 2 ^ n := (Nat.one_le_div_iff hp2).mpr hc
        rw [hd] at h1; omega
      have hii : i % 2 ^ n = i := Nat.mod_eq_of_lt hlt
      simp only [eps, hd, hd2, hii]
      exact eps_self n i hpos hlt
    · -- d = 1 ⟹ i = 2^n + l, l = i % 2^n
      obtain ⟨l, hl⟩ : ∃ l, i % 2 ^ n = l := ⟨_, rfl⟩
      have hln : l < 2 ^ n := by rw [← hl]; exact hmod
      simp only [eps, hd, hd2, hl]
      rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · subst hl0; simp [eps_zero_right n 0 hp2]
      · have hl0 : l ≠ 0 := by omega
        rw [eps_self n l hlpos hln]; simp [hl0]

-- GEAR 3 — anticommutativity off the diagonal: e_i e_j = − e_j e_i, i.e. ε(i,j) = −ε(j,i) for i ≠ j.
theorem eps_anticomm : ∀ (n i j : ℕ), 0 < i → 0 < j → i ≠ j → i < 2 ^ n → j < 2 ^ n →
    eps i j n = - eps j i n
  | 0, i, _, hi0, _, _, hi, _ => by exfalso; simp only [pow_zero] at hi; omega
  | (n + 1), i, j, hi0, hj0, hij, hi, hj => by
    have hp2 : 0 < 2 ^ n := pow_pos (by norm_num) n
    obtain ⟨a, ha⟩ : ∃ a, i / 2 ^ n = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, j / 2 ^ n = b := ⟨_, rfl⟩
    obtain ⟨il, hil⟩ : ∃ il, i % 2 ^ n = il := ⟨_, rfl⟩
    obtain ⟨jl, hjl⟩ : ∃ jl, j % 2 ^ n = jl := ⟨_, rfl⟩
    have hidm : 2 ^ n * a + il = i := by rw [← ha, ← hil]; exact Nat.div_add_mod i (2 ^ n)
    have hjdm : 2 ^ n * b + jl = j := by rw [← hb, ← hjl]; exact Nat.div_add_mod j (2 ^ n)
    have hilb : il < 2 ^ n := by rw [← hil]; exact Nat.mod_lt i hp2
    have hjlb : jl < 2 ^ n := by rw [← hjl]; exact Nat.mod_lt j hp2
    have hia : a < 2 := by rw [← ha]; exact Nat.div_lt_of_lt_mul (by rw [pow_succ] at hi; exact hi)
    have hjb : b < 2 := by rw [← hb]; exact Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj; exact hj)
    have ha2 : a = 0 ∨ a = 1 := by omega
    have hb2 : b = 0 ∨ b = 1 := by omega
    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
    · -- (a,b) = (0,0): both in low half, recurse
      have hilp : 0 < il := by omega
      have hjlp : 0 < jl := by omega
      have hne : il ≠ jl := by omega
      simp [eps, ha, hb, hil, hjl, eps_anticomm n il jl hilp hjlp hne hilb hjlb]
    · -- (a,b) = (0,1)
      have hil0 : il ≠ 0 := by omega
      simp [eps, ha, hb, hil, hjl, hil0]
    · -- (a,b) = (1,0)
      have hjl0 : jl ≠ 0 := by omega
      simp [eps, ha, hb, hil, hjl, hjl0]
    · -- (a,b) = (1,1): both in high half
      have hne : il ≠ jl := by omega
      rcases Nat.eq_zero_or_pos il with hilz | hilp
      · subst hilz
        have hjlz : jl ≠ 0 := by omega
        simp [eps, ha, hb, hil, hjl, eps_zero_right n jl hjlb, eps_zero_left n jl hjlb, hjlz]
      · rcases Nat.eq_zero_or_pos jl with hjlz | hjlp
        · subst hjlz
          have hilz : il ≠ 0 := by omega
          simp [eps, ha, hb, hil, hjl, eps_zero_right n il hilb, eps_zero_left n il hilb, hilz]
        · have hilz : il ≠ 0 := by omega
          have hjlz : jl ≠ 0 := by omega
          simp [eps, ha, hb, hil, hjl, hilz, hjlz,
            eps_anticomm n jl il hjlp hilp (by omega) hjlb hilb]

-- GEAR 4a — the cocycle is ±1-valued: every sign is +1 or −1 (no zero divisor from a vanishing ε).
theorem eps_pm : ∀ (n i j : ℕ), eps i j n = 1 ∨ eps i j n = -1
  | 0, _, _ => Or.inl rfl
  | (n + 1), i, j => by
    rcases eps_pm n (i % 2 ^ n) (j % 2 ^ n) with ha | ha <;>
      rcases eps_pm n (j % 2 ^ n) (i % 2 ^ n) with hb | hb <;>
        simp only [eps, ha, hb] <;> split_ifs <;> simp

-- GEAR 4b — THE GATE, BASE CASE (the Fano/octonion block is anisotropic): for every XOR-difference
-- d ∈ {1,…,7}, the zero-divisor sign-product is forced to −1 across the entire dim-8 block — so 𝕆 has
-- NO zero divisors.  This is the 𝔽₂ projective-geometry fact (ℙ²(𝔽₂) = the Fano plane), machine-decided.
theorem gate_base : ∀ (i k d : Fin 8), 0 < d.val →
    eps i.val k.val 3 * eps (i.val ^^^ d.val) (k.val ^^^ d.val) 3
      * eps i.val (k.val ^^^ d.val) 3 * eps (i.val ^^^ d.val) k.val 3 = -1 := by
  decide

-- the smaller division blocks ℂ (n=1) and ℍ (n=2): same anisotropy, decided.
theorem gate_base1 : ∀ (i k d : Fin 2), 0 < d.val →
    eps i.val k.val 1 * eps (i.val ^^^ d.val) (k.val ^^^ d.val) 1
      * eps i.val (k.val ^^^ d.val) 1 * eps (i.val ^^^ d.val) k.val 1 = -1 := by
  decide

theorem gate_base2 : ∀ (i k d : Fin 4), 0 < d.val →
    eps i.val k.val 2 * eps (i.val ^^^ d.val) (k.val ^^^ d.val) 2
      * eps i.val (k.val ^^^ d.val) 2 * eps (i.val ^^^ d.val) k.val 2 = -1 := by
  decide

-- the bit facts the lift needs: for d < 2^n, ⊕d preserves the high part and XORs into the low part.
theorem xor_mod_two_pow (n i d : ℕ) (hd : d < 2 ^ n) :
    (i ^^^ d) % 2 ^ n = (i % 2 ^ n) ^^^ d := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  rcases lt_or_ge b n with hb | hb
  · simp [hb]
  · have hd0 : d.testBit b = false :=
      Nat.testBit_eq_false_of_lt (hd.trans_le (Nat.pow_le_pow_right (by norm_num) hb))
    simp [Nat.not_lt.mpr hb, hd0]

theorem xor_div_two_pow (n i d : ℕ) (hd : d < 2 ^ n) :
    (i ^^^ d) / 2 ^ n = i / 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]
  have hd0 : d.testBit (b + n) = false :=
    Nat.testBit_eq_false_of_lt (hd.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [hd0]

-- GEAR 4c — THE GATE, lifted to all depths: XOR-difference d < 8 ⟹ the sign-product is forced to −1,
-- ∀n.  Base = the Fano/octonion block; step = ⊕d preserves the top bit, the four ε's reduce through the
-- same quadrant, the per-quadrant signs appear twice each and square to 1 → ride down to the base.
theorem gate : ∀ (n d i k : ℕ), 0 < d → d < 8 → d < 2 ^ n → i < 2 ^ n → k < 2 ^ n →
    eps i k n * eps (i ^^^ d) (k ^^^ d) n * eps i (k ^^^ d) n * eps (i ^^^ d) k n = -1 := by
  intro n
  induction n with
  | zero => intro d i k hd0 _ hdlt _ _; simp only [pow_zero] at hdlt; omega
  | succ n IH =>
    intro d i k hd0 hd8 hdlt hi hk
    by_cases hn3 : 3 ≤ n
    · -- STEP
      have hp2 : 0 < 2 ^ n := pow_pos (by norm_num) n
      have hd2n : d < 2 ^ n := by
        have h8 : (8 : ℕ) ≤ 2 ^ n := by
          calc (8 : ℕ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3
        omega
      have hil : i % 2 ^ n < 2 ^ n := Nat.mod_lt i hp2
      have hkl : k % 2 ^ n < 2 ^ n := Nat.mod_lt k hp2
      have IH' := IH d (i % 2 ^ n) (k % 2 ^ n) hd0 hd8 hd2n hil hkl
      have IH'' := IH d (k % 2 ^ n) (i % 2 ^ n) hd0 hd8 hd2n hkl hil
      have hdi : (i ^^^ d) / 2 ^ n = i / 2 ^ n := xor_div_two_pow n i d hd2n
      have hdk : (k ^^^ d) / 2 ^ n = k / 2 ^ n := xor_div_two_pow n k d hd2n
      have hmi : (i ^^^ d) % 2 ^ n = (i % 2 ^ n) ^^^ d := xor_mod_two_pow n i d hd2n
      have hmk : (k ^^^ d) % 2 ^ n = (k % 2 ^ n) ^^^ d := xor_mod_two_pow n k d hd2n
      obtain ⟨a, ha⟩ : ∃ a, i / 2 ^ n = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, k / 2 ^ n = b := ⟨_, rfl⟩
      have ha2 : a = 0 ∨ a = 1 := by
        have h := Nat.div_lt_of_lt_mul (show i < 2 ^ n * 2 by rw [pow_succ] at hi; exact hi)
        rw [ha] at h; omega
      have hb2 : b = 0 ∨ b = 1 := by
        have h := Nat.div_lt_of_lt_mul (show k < 2 ^ n * 2 by rw [pow_succ] at hk; exact hk)
        rw [hb] at h; omega
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
        simp only [eps, ha, hb, hdi, hdk, hmi, hmk] <;> split_ifs <;>
          first
            | linear_combination IH'
            | linear_combination IH''
    · -- BASE: n + 1 ≤ 3
      interval_cases n
      · exact gate_base1 ⟨i, hi⟩ ⟨k, hk⟩ ⟨d, hdlt⟩ hd0
      · exact gate_base2 ⟨i, hi⟩ ⟨k, hk⟩ ⟨d, hdlt⟩ hd0
      · exact gate_base ⟨i, hi⟩ ⟨k, hk⟩ ⟨d, hdlt⟩ hd0

-- GEAR 6b-i — the gate product is SYMMETRIC under (i,k) ↦ (k,i) when the four indices i, i⊕d, k, k⊕d are
-- pairwise distinct and positive: anticommutativity flips all four ε's, and (−1)^4 = 1.  This is WHY zero
-- divisors come in ordered mirror pairs (P,Q),(Q,P) — the structural engine of the ℓ-extension count.
theorem gate_symm (n i k d : ℕ)
    (hi : 0 < i) (hk : 0 < k) (hid : 0 < i ^^^ d) (hkd : 0 < k ^^^ d)
    (hib : i < 2 ^ n) (hkb : k < 2 ^ n) (hidb : i ^^^ d < 2 ^ n) (hkdb : k ^^^ d < 2 ^ n)
    (h1 : i ≠ k) (h2 : i ≠ k ^^^ d) (h3 : i ^^^ d ≠ k) (h4 : i ^^^ d ≠ k ^^^ d) :
    eps i k n * eps (i ^^^ d) (k ^^^ d) n * eps i (k ^^^ d) n * eps (i ^^^ d) k n
    = eps k i n * eps (k ^^^ d) (i ^^^ d) n * eps k (i ^^^ d) n * eps (k ^^^ d) i n := by
  rw [eps_anticomm n i k hi hk h1 hib hkb,
      eps_anticomm n (i ^^^ d) (k ^^^ d) hid hkd h4 hidb hkdb,
      eps_anticomm n i (k ^^^ d) hi hkd h2 hib hkdb,
      eps_anticomm n (i ^^^ d) k hid hk h3 hidb hkb]
  ring

-- GEAR 6b-ii — THE LIFT SIGN REDUCTION (the engine of the 4× quadrupling): for d < 2^n the gate product
-- at depth n+1 EQUALS the gate product on the low bits at depth n.  ⊕d preserves the top bit; the four
-- ε's reduce through the (a,b) top-bit quadrant; the (1,0) quadrant's four sign factors square to 1,
-- and the swap quadrants (0,1),(1,1) close by gate_symm.  ⟹ a config and its 4 ℓ-lifts share a sign.
theorem gate_reduce (n d i k : ℕ) (hd2n : d < 2 ^ n)
    (hi : i < 2 ^ (n + 1)) (hk : k < 2 ^ (n + 1))
    (hipos : 0 < i % 2 ^ n) (hkpos : 0 < k % 2 ^ n)
    (hidpos : 0 < (i % 2 ^ n) ^^^ d) (hkdpos : 0 < (k % 2 ^ n) ^^^ d)
    (hik : i % 2 ^ n ≠ k % 2 ^ n) (hikd : i % 2 ^ n ≠ (k % 2 ^ n) ^^^ d)
    (hidk : (i % 2 ^ n) ^^^ d ≠ k % 2 ^ n) (hidkd : (i % 2 ^ n) ^^^ d ≠ (k % 2 ^ n) ^^^ d) :
    eps i k (n + 1) * eps (i ^^^ d) (k ^^^ d) (n + 1)
      * eps i (k ^^^ d) (n + 1) * eps (i ^^^ d) k (n + 1)
    = eps (i % 2 ^ n) (k % 2 ^ n) n * eps ((i % 2 ^ n) ^^^ d) ((k % 2 ^ n) ^^^ d) n
      * eps (i % 2 ^ n) ((k % 2 ^ n) ^^^ d) n * eps ((i % 2 ^ n) ^^^ d) (k % 2 ^ n) n := by
  have hp2 : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hib : i % 2 ^ n < 2 ^ n := Nat.mod_lt i hp2
  have hkb : k % 2 ^ n < 2 ^ n := Nat.mod_lt k hp2
  have hidb : (i % 2 ^ n) ^^^ d < 2 ^ n := Nat.xor_lt_two_pow hib hd2n
  have hkdb : (k % 2 ^ n) ^^^ d < 2 ^ n := Nat.xor_lt_two_pow hkb hd2n
  have gs := gate_symm n (i % 2 ^ n) (k % 2 ^ n) d hipos hkpos hidpos hkdpos
              hib hkb hidb hkdb hik hikd hidk hidkd
  have hk0 : k % 2 ^ n ≠ 0 := by omega
  have hkd0 : (k % 2 ^ n) ^^^ d ≠ 0 := by omega
  have hdi : (i ^^^ d) / 2 ^ n = i / 2 ^ n := xor_div_two_pow n i d hd2n
  have hdk : (k ^^^ d) / 2 ^ n = k / 2 ^ n := xor_div_two_pow n k d hd2n
  have hmi : (i ^^^ d) % 2 ^ n = (i % 2 ^ n) ^^^ d := xor_mod_two_pow n i d hd2n
  have hmk : (k ^^^ d) % 2 ^ n = (k % 2 ^ n) ^^^ d := xor_mod_two_pow n k d hd2n
  obtain ⟨a, ha⟩ : ∃ a, i / 2 ^ n = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, k / 2 ^ n = b := ⟨_, rfl⟩
  have ha2 : a = 0 ∨ a = 1 := by
    have h := Nat.div_lt_of_lt_mul (show i < 2 ^ n * 2 by rw [pow_succ] at hi; exact hi)
    rw [ha] at h; omega
  have hb2 : b = 0 ∨ b = 1 := by
    have h := Nat.div_lt_of_lt_mul (show k < 2 ^ n * 2 by rw [pow_succ] at hk; exact hk)
    rw [hb] at h; omega
  rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
    simp only [eps, ha, hb, hdi, hdk, hmi, hmk, hk0, hkd0,
               and_self, and_true, true_and, and_false, false_and,
               one_ne_zero, zero_ne_one, ite_true, ite_false] <;>
      (try ring) <;> linear_combination (-1 : ℤ) * gs

-- helper: for x < 2^n, adding the top bit 2^n is bit-disjoint, so it equals XOR-ing it in.
theorem add_two_pow_xor (n x : ℕ) (hx : x < 2 ^ n) : x + 2 ^ n = x ^^^ 2 ^ n := by
  rw [Nat.add_comm]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy p n with hlt | rfl | hgt
  · rw [Nat.testBit_two_pow_add_gt hlt]
    have : ¬ (n = p) := by omega
    simp [this]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hx]; simp
  · have h1 : 2 ^ n + x < 2 ^ p := by
      have h2 : (2:ℕ) ^ (n + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (2:ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
    have hx2 : x < 2 ^ p := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt hx2]
    have : ¬ (n = p) := by omega
    simp [this]

-- the lift (adding top bit a·2^n) commutes with ⊕d when d < 2^n:  (i + a·2^n) ⊕ d = (i ⊕ d) + a·2^n.
theorem lift_index_xor (n a i d : ℕ) (ha : a < 2) (hi : i < 2 ^ n) (hd : d < 2 ^ n) :
    (i + a * 2 ^ n) ^^^ d = (i ^^^ d) + a * 2 ^ n := by
  interval_cases a
  · simp
  · simp only [one_mul]
    rw [add_two_pow_xor n i hi, Nat.xor_assoc, Nat.xor_comm (2 ^ n) d, ← Nat.xor_assoc,
        ← add_two_pow_xor n (i ^^^ d) (Nat.xor_lt_two_pow hi hd)]

-- GEAR 6b-iii — THE ℓ-EXTENSION PRESERVES ZERO DIVISORS: lifting a depth-n config by the two shared
-- top bits (a,b) yields a depth-(n+1) config with the SAME sign +1.  Combines lift_index_xor (J=I⊕d,
-- L=K⊕d) with gate_reduce (sign collapses to the low bits).  This is the 4× of the count recurrence.
theorem lift_sign (n a b i j k l : ℕ) (ha : a < 2) (hb : b < 2)
    (hi : 0 < i) (hk : 0 < k) (hjpos : 0 < j) (hlpos : 0 < l)
    (hil : i < 2 ^ n) (hjl : j < 2 ^ n) (hkl : k < 2 ^ n) (hll : l < 2 ^ n)
    (hik : i ≠ k) (hil2 : i ≠ l) (hjk : j ≠ k) (hjl2 : j ≠ l)
    (hxor : i ^^^ j = k ^^^ l)
    (hsign : eps i k n * eps j l n * eps i l n * eps j k n = 1) :
    eps (i + a * 2 ^ n) (k + b * 2 ^ n) (n + 1) * eps (j + a * 2 ^ n) (l + b * 2 ^ n) (n + 1)
      * eps (i + a * 2 ^ n) (l + b * 2 ^ n) (n + 1) * eps (j + a * 2 ^ n) (k + b * 2 ^ n) (n + 1) = 1 := by
  have hd : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hil hjl
  have hjd : i ^^^ (i ^^^ j) = j := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hld : k ^^^ (i ^^^ j) = l := by rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hImod : (i + a * 2 ^ n) % 2 ^ n = i := by
    rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hil
  have hKmod : (k + b * 2 ^ n) % 2 ^ n = k := by
    rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hkl
  have ham : a * 2 ^ n ≤ 2 ^ n := by
    have h1 : a ≤ 1 := by omega
    calc a * 2 ^ n ≤ 1 * 2 ^ n := by gcongr
      _ = 2 ^ n := one_mul _
  have hbm : b * 2 ^ n ≤ 2 ^ n := by
    have h1 : b ≤ 1 := by omega
    calc b * 2 ^ n ≤ 1 * 2 ^ n := by gcongr
      _ = 2 ^ n := one_mul _
  have hI : i + a * 2 ^ n < 2 ^ (n + 1) := by
    calc i + a * 2 ^ n < 2 ^ n + 2 ^ n := add_lt_add_of_lt_of_le hil ham
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hK : k + b * 2 ^ n < 2 ^ (n + 1) := by
    calc k + b * 2 ^ n < 2 ^ n + 2 ^ n := add_lt_add_of_lt_of_le hkl hbm
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hJ : (i + a * 2 ^ n) ^^^ (i ^^^ j) = j + a * 2 ^ n := by
    rw [lift_index_xor n a i (i ^^^ j) ha hil hd, hjd]
  have hL : (k + b * 2 ^ n) ^^^ (i ^^^ j) = l + b * 2 ^ n := by
    rw [lift_index_xor n b k (i ^^^ j) hb hkl hd, hld]
  rw [← hJ, ← hL,
      gate_reduce n (i ^^^ j) (i + a * 2 ^ n) (k + b * 2 ^ n) hd hI hK
        (by rw [hImod]; exact hi)
        (by rw [hKmod]; exact hk)
        (by rw [hImod, hjd]; exact hjpos)
        (by rw [hKmod, hld]; exact hlpos)
        (by rw [hImod, hKmod]; exact hik)
        (by rw [hImod, hKmod, hld]; exact hil2)
        (by rw [hImod, hKmod, hjd]; exact hjk)
        (by rw [hImod, hKmod, hjd, hld]; exact hjl2),
      hImod, hKmod, hjd, hld]
  exact hsign

-- the lift preserves the XOR-difference: both pair-elements get the same top bit, which cancels.
theorem lift_xor_cancel (n a i j : ℕ) (ha : a < 2) (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (i + a * 2 ^ n) ^^^ (j + a * 2 ^ n) = i ^^^ j := by
  interval_cases a
  · simp
  · simp only [one_mul]
    rw [add_two_pow_xor n i hi, add_two_pow_xor n j hj]
    rw [Nat.xor_assoc, ← Nat.xor_assoc (2 ^ n), Nat.xor_comm (2 ^ n) j,
        Nat.xor_assoc j, Nat.xor_self, Nat.xor_zero]

-- clean membership for the config set zdCount counts (unpacks the nested product/filter once).
theorem mem_cfg (n i j k l : ℕ) :
    (i, j, k, l) ∈ (((Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ
      (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1)).filter
      (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)
                ∧ p.1 ^^^ p.2.1 = p.2.2.1 ^^^ p.2.2.2
                ∧ eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = 1))
    ↔ (1 ≤ i ∧ i < 2 ^ n ∧ 1 ≤ j ∧ j < 2 ^ n ∧ 1 ≤ k ∧ k < 2 ^ n ∧ 1 ≤ l ∧ l < 2 ^ n ∧
        i < j ∧ k < l ∧ (i, j) ≠ (k, l) ∧ i ^^^ j = k ^^^ l ∧
        eps i k n * eps j l n * eps i l n * eps j k n = 1) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ge_iff_le]
  tauto

-- GEAR 6b-iv — THE LIFT SENDS A CONFIG TO A CONFIG (membership half of the Case A bijection):
-- the (a,b)-lift of a depth-n zero-divisor config is a depth-(n+1) zero-divisor config.
theorem lift_mem (n a b i j k l : ℕ) (ha : a < 2) (hb : b < 2)
    (hi : 1 ≤ i) (hil : i < 2 ^ n) (hj : 1 ≤ j) (hjl : j < 2 ^ n)
    (hk : 1 ≤ k) (hkl : k < 2 ^ n) (hl : 1 ≤ l) (hll : l < 2 ^ n)
    (hij : i < j) (hkl2 : k < l) (hne : (i, j) ≠ (k, l)) (hxor : i ^^^ j = k ^^^ l)
    (hsign : eps i k n * eps j l n * eps i l n * eps j k n = 1) :
    1 ≤ i + a * 2 ^ n ∧ i + a * 2 ^ n < 2 ^ (n + 1) ∧ 1 ≤ j + a * 2 ^ n ∧ j + a * 2 ^ n < 2 ^ (n + 1) ∧
      1 ≤ k + b * 2 ^ n ∧ k + b * 2 ^ n < 2 ^ (n + 1) ∧ 1 ≤ l + b * 2 ^ n ∧ l + b * 2 ^ n < 2 ^ (n + 1) ∧
      i + a * 2 ^ n < j + a * 2 ^ n ∧ k + b * 2 ^ n < l + b * 2 ^ n ∧
      (i + a * 2 ^ n, j + a * 2 ^ n) ≠ (k + b * 2 ^ n, l + b * 2 ^ n) ∧
      (i + a * 2 ^ n) ^^^ (j + a * 2 ^ n) = (k + b * 2 ^ n) ^^^ (l + b * 2 ^ n) ∧
      eps (i + a * 2 ^ n) (k + b * 2 ^ n) (n + 1) * eps (j + a * 2 ^ n) (l + b * 2 ^ n) (n + 1)
        * eps (i + a * 2 ^ n) (l + b * 2 ^ n) (n + 1) * eps (j + a * 2 ^ n) (k + b * 2 ^ n) (n + 1) = 1 := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  have ham : a * 2 ^ n ≤ 2 ^ n := by
    have h1 : a ≤ 1 := by omega
    calc a * 2 ^ n ≤ 1 * 2 ^ n := by gcongr
      _ = 2 ^ n := one_mul _
  have hbm : b * 2 ^ n ≤ 2 ^ n := by
    have h1 : b ≤ 1 := by omega
    calc b * 2 ^ n ≤ 1 * 2 ^ n := by gcongr
      _ = 2 ^ n := one_mul _
  have hps : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hxc : ∀ x y z : ℕ, x ^^^ y = x ^^^ z → y = z := fun x y z h => by
    have h2 := congrArg (x ^^^ ·) h
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h2
  have hyc : ∀ x y z : ℕ, x ^^^ z = y ^^^ z → x = y := fun x y z h => by
    rw [Nat.xor_comm x z, Nat.xor_comm y z] at h; exact hxc z x y h
  have hik : i ≠ k := by
    intro h; subst h; exact hne (Prod.ext rfl (hxc i j l hxor))
  have hjl2' : j ≠ l := by
    intro h; subst h; exact hne (Prod.ext (hyc i k j hxor) rfl)
  have hil2 : i ≠ l := by
    intro h; subst h
    have hjk : j = k := hxc i j k (by rw [Nat.xor_comm k i] at hxor; exact hxor)
    omega
  have hjk2 : j ≠ k := by
    intro h; subst h
    have hil3 : i = l := hyc i l j (by rw [Nat.xor_comm j l] at hxor; exact hxor)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro heq
    rw [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hai : (i + a * 2 ^ n) % 2 ^ n = i := by rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hil
    have hbk : (k + b * 2 ^ n) % 2 ^ n = k := by rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hkl
    have hik' : i = k := by rw [← hai, ← hbk, h1]
    subst hik'
    have hab : a = b := Nat.eq_of_mul_eq_mul_right hp (by omega)
    subst hab
    have hjl' : j = l := by omega
    exact hne (by rw [hjl'])
  · rw [lift_xor_cancel n a i j ha hil hjl, lift_xor_cancel n b k l hb hkl hll]; exact hxor
  · exact lift_sign n a b i j k l ha hb (by omega) (by omega) (by omega) (by omega)
      hil hjl hkl hll hik hil2 hjk2 hjl2' hxor hsign

-- GEAR 6b-v — CASE A LOWER BOUND: the lift config(n) × {0,1}² ↪ config(n+1) is injective, so
-- 4·zdCount(n) ≤ zdCount(n+1) — the structural 4× of the inverse-Bessel recurrence, in the kernel.
theorem four_mul_zdCount_le (n : ℕ) : 4 * zdCount n ≤ zdCount (n + 1) := by
  classical
  unfold zdCount
  rw [show (4 : ℕ) = (Finset.univ : Finset (Fin 2 × Fin 2)).card from by simp,
      mul_comm, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p => (p.1.1 + p.2.1.val * 2 ^ n, p.1.2.1 + p.2.1.val * 2 ^ n,
               p.1.2.2.1 + p.2.2.val * 2 ^ n, p.1.2.2.2 + p.2.2.val * 2 ^ n)) ?_ ?_
  · rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hmem
    have hmem2 : (i, j, k, l) ∈ _ := (Finset.mem_product.mp hmem).1
    rw [mem_cfg] at hmem2
    obtain ⟨hi, hil, hj, hjl, hk, hkl, hl, hll, hij, hkl2, hne, hxor, hsign⟩ := hmem2
    show (i + a.val * 2 ^ n, j + a.val * 2 ^ n, k + b.val * 2 ^ n, l + b.val * 2 ^ n) ∈ _
    rw [Finset.mem_coe, mem_cfg]
    exact lift_mem n a.val b.val i j k l a.isLt b.isLt hi hil hj hjl hk hkl hl hll
      hij hkl2 hne hxor hsign
  · rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hx ⟨⟨i', j', k', l'⟩, ⟨a', b'⟩⟩ hy heq
    have hx2 : (i, j, k, l) ∈ _ := (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
    have hy2 : (i', j', k', l') ∈ _ := (Finset.mem_product.mp (Finset.mem_coe.mp hy)).1
    rw [mem_cfg] at hx2 hy2
    obtain ⟨_, hil, _, hjl, _, hkl, _, hll, _⟩ := hx2
    obtain ⟨_, hil', _, hjl', _, hkl', _, hll', _⟩ := hy2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3, e4⟩ := heq
    have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
    have hii : i = i' := by
      have m1 : (i + a.val * 2 ^ n) % 2 ^ n = i := by
        rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hil
      have m2 : (i' + a'.val * 2 ^ n) % 2 ^ n = i' := by
        rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hil'
      rw [← m1, ← m2, e1]
    have haa : a.val = a'.val := by
      have : a.val * 2 ^ n = a'.val * 2 ^ n := by omega
      exact Nat.eq_of_mul_eq_mul_right hp this
    have hjj : j = j' := by rw [haa] at e2; omega
    have hkk : k = k' := by
      have m1 : (k + b.val * 2 ^ n) % 2 ^ n = k := by
        rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hkl
      have m2 : (k' + b'.val * 2 ^ n) % 2 ^ n = k' := by
        rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hkl'
      rw [← m1, ← m2, e3]
    have hbb : b.val = b'.val := by
      have : b.val * 2 ^ n = b'.val * 2 ^ n := by omega
      exact Nat.eq_of_mul_eq_mul_right hp this
    have hll2 : l = l' := by rw [hbb] at e4; omega
    subst hii hjj hkk hll2
    have ea : a = a' := Fin.ext haa
    have eb : b = b' := Fin.ext hbb
    subst ea eb
    rfl

-- the low/high cocycle branch: a low index p and a high index q+2^n cross via the (0,1) rule.
theorem eps_lo_hi (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    eps p (q + 2 ^ n) (n + 1) = eps q p n := by
  have h1 : p / 2 ^ n = 0 := Nat.div_eq_of_lt hp
  have h2 : (q + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right q (pow_pos (by norm_num) n), Nat.div_eq_of_lt hq]
  have h3 : p % 2 ^ n = p := Nat.mod_eq_of_lt hp
  have h4 : (q + 2 ^ n) % 2 ^ n = q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  simp [eps, h1, h2, h3, h4]

-- the other three top-bit branches of the cocycle (completing the quadrant toolkit with eps_lo_hi):
theorem eps_lo_lo (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    eps p q (n + 1) = eps p q n := by
  have h1 : p / 2 ^ n = 0 := Nat.div_eq_of_lt hp
  have h2 : q / 2 ^ n = 0 := Nat.div_eq_of_lt hq
  have h3 : p % 2 ^ n = p := Nat.mod_eq_of_lt hp
  have h4 : q % 2 ^ n = q := Nat.mod_eq_of_lt hq
  simp [eps, h1, h2, h3, h4]

theorem eps_hi_lo (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    eps (p + 2 ^ n) q (n + 1) = eps p q n * (if q = 0 then 1 else -1) := by
  have h1 : (p + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right p (pow_pos (by norm_num) n), Nat.div_eq_of_lt hp]
  have h2 : q / 2 ^ n = 0 := Nat.div_eq_of_lt hq
  have h3 : (p + 2 ^ n) % 2 ^ n = p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have h4 : q % 2 ^ n = q := Nat.mod_eq_of_lt hq
  simp [eps, h1, h2, h3, h4]

theorem eps_hi_hi (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
    eps (p + 2 ^ n) (q + 2 ^ n) (n + 1) = eps q p n * (if q = 0 then -1 else 1) := by
  have h1 : (p + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right p (pow_pos (by norm_num) n), Nat.div_eq_of_lt hp]
  have h2 : (q + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right q (pow_pos (by norm_num) n), Nat.div_eq_of_lt hq]
  have h3 : (p + 2 ^ n) % 2 ^ n = p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have h4 : (q + 2 ^ n) % 2 ^ n = q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  simp [eps, h1, h2, h3, h4]

-- XOR-difference decompositions across the top bit (built from lift_index_xor / lift_xor_cancel):
theorem xor_hi_lo_eq (n kl D : ℕ) (hkl : kl < 2 ^ n) (hD : D < 2 ^ n) :
    (kl + 2 ^ n) ^^^ D = (kl ^^^ D) + 2 ^ n := by
  simpa using lift_index_xor n 1 kl D (by norm_num) hkl hD

theorem xor_lo_hi_eq (n k Dl : ℕ) (hk : k < 2 ^ n) (hDl : Dl < 2 ^ n) :
    k ^^^ (Dl + 2 ^ n) = (k ^^^ Dl) + 2 ^ n := by
  rw [Nat.xor_comm, xor_hi_lo_eq n Dl k hDl hk, Nat.xor_comm Dl k]

theorem xor_hi_hi_eq (n kl Dl : ℕ) (hkl : kl < 2 ^ n) (hDl : Dl < 2 ^ n) :
    (kl + 2 ^ n) ^^^ (Dl + 2 ^ n) = kl ^^^ Dl := by
  simpa using lift_xor_cancel n 1 kl Dl (by norm_num) hkl hDl

-- GEAR 6b-vi — THE DIAGONAL EXCLUSION: a config whose two pairs are the SAME low pattern in opposite
-- halves, (x, y, x+2^n, y+2^n) with x ≠ y, has sign −1 — never +1.  These would break surjectivity of
-- the lift (their low tuple (x,y,x,y) is not a config); the cocycle forbids them.
theorem diagonal_sign (n x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hxn : x < 2 ^ n) (hyn : y < 2 ^ n) (hxy : x ≠ y) :
    eps x (x + 2 ^ n) (n + 1) * eps y (y + 2 ^ n) (n + 1)
      * eps x (y + 2 ^ n) (n + 1) * eps y (x + 2 ^ n) (n + 1) = -1 := by
  rw [eps_lo_hi n x x hxn hxn, eps_lo_hi n y y hyn hyn, eps_lo_hi n x y hxn hyn,
      eps_lo_hi n y x hyn hxn, eps_self n x hx hxn, eps_self n y hy hyn,
      eps_anticomm n y x hy hx (Ne.symm hxy) hyn hxn]
  rcases eps_pm n x y with h | h <;> rw [h] <;> ring

-- GEAR 6b-vii — BASIS LEFT-ALTERNATIVITY:  e_D(e_D e_k) = (e_D e_D) e_k,  i.e. ε(D,k)·ε(D,k⊕D) = −1
-- for every D ≥ 1, at EVERY depth (past the octonion — sedenion non-alternativity lives on mixed
-- elements, not the repeated-basis triple).  This is the boundary exclusion: an index = 2^n forces −1.
theorem eps_left_alt : ∀ (n D k : ℕ), 0 < D → D < 2 ^ n → k < 2 ^ n →
    eps D k n * eps D (k ^^^ D) n = -1 := by
  intro n
  induction n with
  | zero => intro D k hD hDn _; simp only [pow_zero] at hDn; omega
  | succ n IH =>
    intro D k hD _ _
    have hxc : ∀ x y z : ℕ, x ^^^ z = y ^^^ z → x = y := fun x y z h => by
      have h2 := congrArg (· ^^^ z) h
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
    by_cases hD2 : D < 2 ^ n
    · by_cases hk2 : k < 2 ^ n
      · -- both low
        rw [eps_lo_lo n D k hD2 hk2, eps_lo_lo n D (k ^^^ D) hD2 (Nat.xor_lt_two_pow hk2 hD2)]
        exact IH D k hD hD2 hk2
      · -- D low, k high
        push_neg at hk2
        obtain ⟨kl, hkl, rfl⟩ : ∃ kl, kl < 2 ^ n ∧ k = kl + 2 ^ n := ⟨k - 2 ^ n, by omega, by omega⟩
        rw [xor_hi_lo_eq n kl D hkl hD2, eps_lo_hi n D kl hD2 hkl,
            eps_lo_hi n D (kl ^^^ D) hD2 (Nat.xor_lt_two_pow hkl hD2)]
        rcases Nat.eq_zero_or_pos kl with hkl0 | hklp
        · subst hkl0; rw [Nat.zero_xor, eps_zero_left n D hD2, eps_self n D hD hD2]; ring
        · by_cases hklD : kl = D
          · subst hklD; rw [Nat.xor_self, eps_self n kl hklp hkl, eps_zero_left n kl hkl]; ring
          · have hp1 : 0 < kl ^^^ D := Nat.pos_of_ne_zero (fun h => hklD (Nat.xor_eq_zero_iff.mp h))
            have hp2 : kl ^^^ D ≠ D := fun h => by
              have : kl = 0 := hxc kl 0 D (by rwa [Nat.zero_xor]); omega
            rw [eps_anticomm n kl D hklp hD hklD hkl hD2,
                eps_anticomm n (kl ^^^ D) D hp1 hD hp2 (Nat.xor_lt_two_pow hkl hD2) hD2, neg_mul_neg]
            exact IH D kl hD hD2 hkl
    · -- D high
      push_neg at hD2
      obtain ⟨Dl, hDl, rfl⟩ : ∃ Dl, Dl < 2 ^ n ∧ D = Dl + 2 ^ n := ⟨D - 2 ^ n, by omega, by omega⟩
      by_cases hk2 : k < 2 ^ n
      · -- D high, k low
        rw [xor_lo_hi_eq n k Dl hk2 hDl, eps_hi_lo n Dl k hDl hk2,
            eps_hi_hi n Dl (k ^^^ Dl) hDl (Nat.xor_lt_two_pow hk2 hDl)]
        rcases Nat.eq_zero_or_pos Dl with hDl0 | hDlp
        · subst hDl0
          rw [Nat.xor_zero, eps_zero_left n k hk2, eps_zero_right n k hk2]
          by_cases hk0 : k = 0 <;> simp [hk0]
        · rcases Nat.eq_zero_or_pos k with hk0 | hkp
          · subst hk0
            rw [Nat.zero_xor, eps_zero_right n Dl hDl, eps_self n Dl hDlp hDl]
            simp [hDlp.ne']
          · by_cases hkDl : k = Dl
            · subst hkDl
              rw [Nat.xor_self, eps_self n k hkp hk2, eps_zero_left n k hk2]
              simp [hkp.ne']
            · have hp1 : 0 < k ^^^ Dl := Nat.pos_of_ne_zero (fun h => hkDl (Nat.xor_eq_zero_iff.mp h))
              have hp2 : k ^^^ Dl ≠ Dl := fun h => by
                have : k = 0 := hxc k 0 Dl (by rwa [Nat.zero_xor]); omega
              rw [if_neg hkp.ne', if_neg hp1.ne',
                  eps_anticomm n (k ^^^ Dl) Dl hp1 hDlp hp2 (Nat.xor_lt_two_pow hk2 hDl) hDl]
              linear_combination IH Dl k hDlp hDl hk2
      · -- both high
        push_neg at hk2
        obtain ⟨kl, hkl, rfl⟩ : ∃ kl, kl < 2 ^ n ∧ k = kl + 2 ^ n := ⟨k - 2 ^ n, by omega, by omega⟩
        rw [xor_hi_hi_eq n kl Dl hkl hDl, eps_hi_hi n Dl kl hDl hkl,
            eps_hi_lo n Dl (kl ^^^ Dl) hDl (Nat.xor_lt_two_pow hkl hDl)]
        rcases Nat.eq_zero_or_pos Dl with hDl0 | hDlp
        · subst hDl0
          rw [Nat.xor_zero, eps_zero_left n kl hkl, eps_zero_right n kl hkl]
          by_cases hkl0 : kl = 0 <;> simp [hkl0]
        · rcases Nat.eq_zero_or_pos kl with hkl0 | hklp
          · subst hkl0
            rw [Nat.zero_xor, eps_zero_left n Dl hDl, eps_self n Dl hDlp hDl]
            simp [hDlp.ne']
          · by_cases hklDl : kl = Dl
            · subst hklDl
              rw [Nat.xor_self, eps_self n kl hklp hkl, eps_zero_right n kl hkl]
              simp [hklp.ne']
            · have hp1 : 0 < kl ^^^ Dl := Nat.pos_of_ne_zero (fun h => hklDl (Nat.xor_eq_zero_iff.mp h))
              rw [if_neg hklp.ne', if_neg hp1.ne',
                  eps_anticomm n kl Dl hklp hDlp hklDl hkl hDl]
              linear_combination IH Dl kl hDlp hDl hkl

-- the pure top unit e_{2^n} against any low index ≥1 gives −1 (eps_hi_lo with p=0, eps 0 _ = 1).
theorem eps_two_pow_lo (n k : ℕ) (hk : 0 < k) (hkn : k < 2 ^ n) : eps (2 ^ n) k (n + 1) = -1 := by
  rw [show (2 : ℕ) ^ n = 0 + 2 ^ n from (Nat.zero_add _).symm,
      eps_hi_lo n 0 k (pow_pos (by norm_num) n) hkn, eps_zero_left n k hkn]
  simp [hk.ne']

-- GEAR 6b-viii — BOUNDARY EXCLUSION (low pair): a config with i = 2^n (low bits 0) and its second pair
-- in the low half has sign −1 — it reduces through four eps_hi_lo branches onto eps_left_alt.
theorem boundary_sign_lo (n D k : ℕ) (hD : 0 < D) (hDn : D < 2 ^ n)
    (hk : 0 < k) (hkn : k < 2 ^ n) (hkD : k ≠ D) :
    eps (2 ^ n) k (n + 1) * eps (D + 2 ^ n) (k ^^^ D) (n + 1)
      * eps (2 ^ n) (k ^^^ D) (n + 1) * eps (D + 2 ^ n) k (n + 1) = -1 := by
  have hkDlt : k ^^^ D < 2 ^ n := Nat.xor_lt_two_pow hkn hDn
  have hkDpos : 0 < k ^^^ D := Nat.pos_of_ne_zero (fun h => hkD (Nat.xor_eq_zero_iff.mp h))
  rw [eps_two_pow_lo n k hk hkn, eps_hi_lo n D (k ^^^ D) hDn hkDlt,
      eps_two_pow_lo n (k ^^^ D) hkDpos hkDlt, eps_hi_lo n D k hDn hkn,
      if_neg hkDpos.ne', if_neg hk.ne']
  linear_combination eps_left_alt n D k hD hDn hkn

-- the pure top unit e_{2^n} against a high index q+2^n (q≥1) gives +1 (eps_hi_hi, p=0, eps _ 0 = 1).
theorem eps_two_pow_hi (n q : ℕ) (hq : 0 < q) (hqn : q < 2 ^ n) :
    eps (2 ^ n) (q + 2 ^ n) (n + 1) = 1 := by
  nth_rewrite 1 [show (2 : ℕ) ^ n = 0 + 2 ^ n from (Nat.zero_add _).symm]
  rw [eps_hi_hi n 0 q (pow_pos (by norm_num) n) hqn, eps_zero_right n q hqn]
  simp [hq.ne']

-- GEAR 6b-ix — BOUNDARY EXCLUSION (high pair): config with i = 2^n and its second pair in the high
-- half also has sign −1 — reduces through eps_hi_hi + anticommutativity onto eps_left_alt.
theorem boundary_sign_hi (n D kl : ℕ) (hD : 0 < D) (hDn : D < 2 ^ n)
    (hkl : 0 < kl) (hkln : kl < 2 ^ n) (hklD : kl ≠ D) :
    eps (2 ^ n) (kl + 2 ^ n) (n + 1) * eps (D + 2 ^ n) ((kl ^^^ D) + 2 ^ n) (n + 1)
      * eps (2 ^ n) ((kl ^^^ D) + 2 ^ n) (n + 1) * eps (D + 2 ^ n) (kl + 2 ^ n) (n + 1) = -1 := by
  have hkDlt : kl ^^^ D < 2 ^ n := Nat.xor_lt_two_pow hkln hDn
  have hkDpos : 0 < kl ^^^ D := Nat.pos_of_ne_zero (fun h => hklD (Nat.xor_eq_zero_iff.mp h))
  have hkDD : kl ^^^ D ≠ D := fun h => by
    have hxc : ∀ x y z : ℕ, x ^^^ z = y ^^^ z → x = y := fun x y z hh => by
      have h2 := congrArg (· ^^^ z) hh
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
    have : kl = 0 := hxc kl 0 D (by rwa [Nat.zero_xor]); omega
  rw [eps_two_pow_hi n kl hkl hkln, eps_hi_hi n D (kl ^^^ D) hDn hkDlt,
      eps_two_pow_hi n (kl ^^^ D) hkDpos hkDlt, eps_hi_hi n D kl hDn hkln,
      if_neg hkDpos.ne', if_neg hkl.ne',
      eps_anticomm n (kl ^^^ D) D hkDpos hD hkDD hkDlt hDn,
      eps_anticomm n kl D hkl hD hklD hkln hDn]
  linear_combination eps_left_alt n D kl hD hDn hkln

-- GEAR 6b-x — NO BOUNDARY (i): a Case A config (sign +1, XOR-diff < 2^n) cannot have i = 2^n.  If it
-- did, the config matches the boundary form and boundary_sign_lo/hi force sign −1 ≠ +1.
theorem caseA_i_ne_two_pow (n i j k l : ℕ)
    (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hklt : k < 2 ^ (n + 1)) (hik : i ≠ k) (hil : i ≠ l)
    (hxor : i ^^^ j = k ^^^ l) (hd : i ^^^ j < 2 ^ n) (hij : i < j)
    (hsign : eps i k (n + 1) * eps j l (n + 1) * eps i l (n + 1) * eps j k (n + 1) = 1) :
    i ≠ 2 ^ n := by
  intro hi2
  subst hi2
  set d := (2 : ℕ) ^ n ^^^ j with hd_def
  have hdpos : 0 < d := by
    rw [hd_def]; apply Nat.pos_of_ne_zero; intro h
    have : (2 : ℕ) ^ n = j := Nat.xor_eq_zero_iff.mp h
    omega
  have hjeq : d + 2 ^ n = j := by
    rw [add_two_pow_xor n d hd, hd_def, Nat.xor_comm (2 ^ n) j, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]
  have hleq : k ^^^ d = l := by
    rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hkd : k ≠ d := fun h => by rw [h, Nat.xor_self] at hleq; omega
  rw [← hjeq, ← hleq] at hsign
  by_cases hk2 : k < 2 ^ n
  · rw [boundary_sign_lo n d k hdpos hd hk1 hk2 hkd] at hsign; norm_num at hsign
  · push_neg at hk2
    obtain ⟨kl, hkln, rfl⟩ : ∃ kl, kl < 2 ^ n ∧ k = kl + 2 ^ n := ⟨k - 2 ^ n, by omega, by omega⟩
    have hkl1 : 0 < kl := by
      rcases Nat.eq_zero_or_pos kl with h0 | hp
      · exfalso; rw [h0, Nat.zero_add] at hik; exact hik rfl
      · exact hp
    have hkld : kl ≠ d := by
      intro h; apply hil
      rw [← hleq, h, xor_hi_lo_eq n d d hd hd]; simp
    rw [xor_hi_lo_eq n kl d hkln hd,
        boundary_sign_hi n d kl hdpos hd hkl1 hkln hkld] at hsign
    norm_num at hsign

-- the config sign is symmetric under swapping the two pairs (i,j) ↔ (k,l): four anticommutations.
theorem sign_swap (m i j k l : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hin : i < 2 ^ m) (hjn : j < 2 ^ m) (hkn : k < 2 ^ m) (hln : l < 2 ^ m)
    (hik : i ≠ k) (hjl : j ≠ l) (hil : i ≠ l) (hjk : j ≠ k) :
    eps i k m * eps j l m * eps i l m * eps j k m
      = eps k i m * eps l j m * eps k j m * eps l i m := by
  rw [eps_anticomm m k i hk hi (Ne.symm hik) hkn hin,
      eps_anticomm m l j hl hj (Ne.symm hjl) hln hjn,
      eps_anticomm m k j hk hj (Ne.symm hjk) hkn hjn,
      eps_anticomm m l i hl hi (Ne.symm hil) hln hin]
  ring

-- GEAR 6b-xi — NO BOUNDARY (k): symmetric to caseA_i, via the pair-swap symmetry applied to (k,l,i,j).
theorem caseA_k_ne_two_pow (n i j k l : ℕ)
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hin : i < 2 ^ (n + 1)) (hjn : j < 2 ^ (n + 1)) (hkn : k < 2 ^ (n + 1)) (hln : l < 2 ^ (n + 1))
    (hik : i ≠ k) (hjl : j ≠ l) (hil : i ≠ l) (hjk : j ≠ k)
    (hxor : i ^^^ j = k ^^^ l) (hd2 : k ^^^ l < 2 ^ n) (hkl : k < l)
    (hsign : eps i k (n + 1) * eps j l (n + 1) * eps i l (n + 1) * eps j k (n + 1) = 1) :
    k ≠ 2 ^ n := by
  have hswap : eps k i (n + 1) * eps l j (n + 1) * eps k j (n + 1) * eps l i (n + 1) = 1 :=
    (sign_swap (n + 1) i j k l (by omega) (by omega) (by omega) (by omega)
      hin hjn hkn hln hik hjl hil hjk).symm.trans hsign
  exact caseA_i_ne_two_pow n k l i j hi1 hj1 hin (Ne.symm hik) (Ne.symm hjk) hxor.symm hd2 hkl hswap

-- the genuinely-diagonal case (pair1 low, pair2 high): i%2^n = k%2^n forces config = (i,j,i+2^n,j+2^n),
-- whose sign is −1 by diagonal_sign — contradicting +1.
theorem diag_low_high (n i j k l : ℕ)
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hi2 : i < 2 ^ n) (hk2 : 2 ^ n ≤ k) (hkn : k < 2 ^ (n + 1))
    (hij : i < j) (hxor : i ^^^ j = k ^^^ l) (hd : i ^^^ j < 2 ^ n) (hik2 : i % 2 ^ n = k % 2 ^ n)
    (hsign : eps i k (n + 1) * eps j l (n + 1) * eps i l (n + 1) * eps j k (n + 1) = 1) : False := by
  have hjd : i ^^^ (i ^^^ j) = j := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hjlt : j < 2 ^ n := by have := Nat.xor_lt_two_pow hi2 hd; rwa [hjd] at this
  have hldef : k ^^^ (i ^^^ j) = l := by rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [Nat.mod_eq_of_lt hi2, Nat.mod_eq_sub_mod hk2, Nat.mod_eq_of_lt (by omega)] at hik2
  have hk_eq : k = i + 2 ^ n := by omega
  have hl_eq : l = j + 2 ^ n := by rw [← hldef, hk_eq, xor_hi_lo_eq n i (i ^^^ j) hi2 hd, hjd]
  rw [hk_eq, hl_eq, diagonal_sign n i j hi1 hj1 hi2 hjlt (by omega)] at hsign
  norm_num at hsign

-- GEAR 6b-xii — NO DIAGONAL: a Case A config (sign +1) cannot have its two pairs share a low pattern.
theorem caseA_no_diag (n i j k l : ℕ)
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hin : i < 2 ^ (n + 1)) (hjn : j < 2 ^ (n + 1)) (hkn : k < 2 ^ (n + 1)) (hln : l < 2 ^ (n + 1))
    (hik : i ≠ k) (hjl : j ≠ l) (hil : i ≠ l) (hjk : j ≠ k)
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l))
    (hxor : i ^^^ j = k ^^^ l) (hd : i ^^^ j < 2 ^ n)
    (hsign : eps i k (n + 1) * eps j l (n + 1) * eps i l (n + 1) * eps j k (n + 1) = 1) :
    (i % 2 ^ n, j % 2 ^ n) ≠ (k % 2 ^ n, l % 2 ^ n) := by
  have hd2 : k ^^^ l < 2 ^ n := hxor ▸ hd
  intro hdiag
  rw [Prod.mk.injEq] at hdiag
  obtain ⟨hik2, hjl2⟩ := hdiag
  by_cases hi2 : i < 2 ^ n
  · by_cases hk2 : k < 2 ^ n
    · have hjd : i ^^^ (i ^^^ j) = j := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hjlt : j < 2 ^ n := by have := Nat.xor_lt_two_pow hi2 hd; rwa [hjd] at this
      have hllt : l < 2 ^ n := by
        have := Nat.xor_lt_two_pow hk2 hd2
        rwa [show k ^^^ (k ^^^ l) = l from by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]] at this
      rw [Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hk2] at hik2
      rw [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hllt] at hjl2
      exact hne (by rw [Prod.mk.injEq]; exact ⟨hik2, hjl2⟩)
    · exact diag_low_high n i j k l hi1 hj1 hi2 (by omega) hkn hij hxor hd hik2 hsign
  · push_neg at hi2
    by_cases hk2 : k < 2 ^ n
    · have hswap : eps k i (n + 1) * eps l j (n + 1) * eps k j (n + 1) * eps l i (n + 1) = 1 :=
        (sign_swap (n + 1) i j k l (by omega) (by omega) (by omega) (by omega)
          hin hjn hkn hln hik hjl hil hjk).symm.trans hsign
      exact diag_low_high n k l i j hk1 hl1 hk2 (by omega) hin hkl hxor.symm hd2 hik2.symm hswap
    · push_neg at hk2
      have hjge : 2 ^ n ≤ j := by omega
      have hlge : 2 ^ n ≤ l := by omega
      rw [Nat.mod_eq_sub_mod hi2, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hk2, Nat.mod_eq_of_lt (by omega)] at hik2
      rw [Nat.mod_eq_sub_mod hjge, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hlge, Nat.mod_eq_of_lt (by omega)] at hjl2
      exact hne (by rw [Prod.mk.injEq]; omega)

-- the four indices of a config are pairwise distinct (used by every Case A exclusion).
theorem config_distinct (i j k l : ℕ) (hij : i < j) (hkl : k < l)
    (hne : (i, j) ≠ (k, l)) (hxor : i ^^^ j = k ^^^ l) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  have hxc : ∀ x y z : ℕ, x ^^^ z = y ^^^ z → x = y := fun x y z h => by
    have h2 := congrArg (· ^^^ z) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
  have hxcl : ∀ x y z : ℕ, x ^^^ y = x ^^^ z → y = z := fun x y z h => by
    have h2 := congrArg (x ^^^ ·) h
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact hne (Prod.ext rfl (hxcl i j l hxor))
  · intro h; subst h
    have hjk : j = k := hxcl i j k (by rw [Nat.xor_comm k i] at hxor; exact hxor)
    omega
  · intro h; subst h
    have hil : i = l := hxc i l j (by rw [Nat.xor_comm j l] at hxor; exact hxor)
    omega
  · intro h; subst h; exact hne (Prod.ext (hxc i k j hxor) rfl)

-- low-bit helpers for the surjectivity (Case A → cfg(n)) keystone.
theorem xor_mod (n x y : ℕ) : (x % 2 ^ n) ^^^ (y % 2 ^ n) = (x ^^^ y) % 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hb : b < n <;> simp [hb]

theorem low_pos (n x : ℕ) (hx1 : 1 ≤ x) (hxn : x < 2 ^ (n + 1)) (hne : x ≠ 2 ^ n) :
    1 ≤ x % 2 ^ n := by
  rcases lt_or_ge x (2 ^ n) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem pair_larger_ne (n a b : ℕ) (hab : a < b) (hd : a ^^^ b < 2 ^ n) (hbn : b < 2 ^ (n + 1)) :
    b ≠ 2 ^ n := by
  intro h; subst h
  have : a + 2 ^ n = a ^^^ 2 ^ n := add_two_pow_xor n a hab
  omega

theorem pair_low_lt (n a b : ℕ) (hab : a < b) (hd : a ^^^ b < 2 ^ n) (hbn : b < 2 ^ (n + 1)) :
    a % 2 ^ n < b % 2 ^ n := by
  rcases lt_or_ge a (2 ^ n) with h | h
  · have hb : b < 2 ^ n := by
      have h2 := Nat.xor_lt_two_pow h hd
      rwa [show a ^^^ (a ^^^ b) = b from by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]] at h2
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hb]; exact hab
  · have hb : 2 ^ n ≤ b := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hb,
        Nat.mod_eq_of_lt (by omega)]
    omega

-- GEAR 6b-xiii — SURJECTIVITY KEYSTONE: a Case A config's low tuple is a config(n).  Assembles every
-- exclusion (no-boundary i,k via caseA_i/k_ne; no-diagonal via caseA_no_diag) + gate_reduce (the sign).
theorem caseA_low_mem (n i j k l : ℕ)
    (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hin : i < 2 ^ (n + 1)) (hjn : j < 2 ^ (n + 1)) (hkn : k < 2 ^ (n + 1)) (hln : l < 2 ^ (n + 1))
    (hij : i < j) (hkl : k < l) (hne : (i, j) ≠ (k, l)) (hxor : i ^^^ j = k ^^^ l) (hd : i ^^^ j < 2 ^ n)
    (hsign : eps i k (n + 1) * eps j l (n + 1) * eps i l (n + 1) * eps j k (n + 1) = 1) :
    1 ≤ i % 2 ^ n ∧ i % 2 ^ n < 2 ^ n ∧ 1 ≤ j % 2 ^ n ∧ j % 2 ^ n < 2 ^ n ∧
      1 ≤ k % 2 ^ n ∧ k % 2 ^ n < 2 ^ n ∧ 1 ≤ l % 2 ^ n ∧ l % 2 ^ n < 2 ^ n ∧
      i % 2 ^ n < j % 2 ^ n ∧ k % 2 ^ n < l % 2 ^ n ∧
      (i % 2 ^ n, j % 2 ^ n) ≠ (k % 2 ^ n, l % 2 ^ n) ∧
      (i % 2 ^ n) ^^^ (j % 2 ^ n) = (k % 2 ^ n) ^^^ (l % 2 ^ n) ∧
      eps (i % 2 ^ n) (k % 2 ^ n) n * eps (j % 2 ^ n) (l % 2 ^ n) n
        * eps (i % 2 ^ n) (l % 2 ^ n) n * eps (j % 2 ^ n) (k % 2 ^ n) n = 1 := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  obtain ⟨hik, hil, hjk, hjl⟩ := config_distinct i j k l hij hkl hne hxor
  have hd2 : k ^^^ l < 2 ^ n := hxor ▸ hd
  have hi_ne : i ≠ 2 ^ n := caseA_i_ne_two_pow n i j k l hk1 hl1 hkn hik hil hxor hd hij hsign
  have hk_ne : k ≠ 2 ^ n :=
    caseA_k_ne_two_pow n i j k l hi1 hj1 hk1 hl1 hin hjn hkn hln hik hjl hil hjk hxor hd2 hkl hsign
  have hj_ne : j ≠ 2 ^ n := pair_larger_ne n i j hij hd hjn
  have hl_ne : l ≠ 2 ^ n := pair_larger_ne n k l hkl hd2 hln
  have hipos := low_pos n i hi1 hin hi_ne
  have hjpos := low_pos n j hj1 hjn hj_ne
  have hkpos := low_pos n k hk1 hkn hk_ne
  have hlpos := low_pos n l hl1 hln hl_ne
  have hij_low := pair_low_lt n i j hij hd hjn
  have hkl_low := pair_low_lt n k l hkl hd2 hln
  have hxor_low : (i % 2 ^ n) ^^^ (j % 2 ^ n) = (k % 2 ^ n) ^^^ (l % 2 ^ n) := by
    rw [xor_mod, xor_mod, hxor]
  have hdiag := caseA_no_diag n i j k l hi1 hj1 hk1 hl1 hin hjn hkn hln hik hjl hil hjk hij hkl hne hxor hd hsign
  obtain ⟨hik_low, hil_low, hjk_low, hjl_low⟩ :=
    config_distinct (i % 2 ^ n) (j % 2 ^ n) (k % 2 ^ n) (l % 2 ^ n) hij_low hkl_low hdiag hxor_low
  have hjeq : i ^^^ (i ^^^ j) = j := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hleq : k ^^^ (i ^^^ j) = l := by rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hidj : (i % 2 ^ n) ^^^ (i ^^^ j) = j % 2 ^ n := by
    rw [← xor_mod_two_pow n i (i ^^^ j) hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hkdl : (k % 2 ^ n) ^^^ (i ^^^ j) = l % 2 ^ n := by
    rw [← xor_mod_two_pow n k (i ^^^ j) hd, hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hsign_low : eps (i % 2 ^ n) (k % 2 ^ n) n * eps (j % 2 ^ n) (l % 2 ^ n) n
      * eps (i % 2 ^ n) (l % 2 ^ n) n * eps (j % 2 ^ n) (k % 2 ^ n) n = 1 := by
    have hgr := gate_reduce n (i ^^^ j) i k hd hin hkn (by omega) (by omega)
      (by rw [hidj]; omega) (by rw [hkdl]; omega) hik_low (by rw [hkdl]; exact hil_low)
      (by rw [hidj]; exact hjk_low) (by rw [hidj, hkdl]; exact hjl_low)
    rw [hjeq, hleq, hidj, hkdl, hsign] at hgr
    exact hgr.symm
  exact ⟨hipos, Nat.mod_lt i hp, hjpos, Nat.mod_lt j hp, hkpos, Nat.mod_lt k hp,
    hlpos, Nat.mod_lt l hp, hij_low, hkl_low, hdiag, hxor_low, hsign_low⟩

-- named handle for the config set zdCount counts, and the bridge zdCount n = (cfgSet n).card.
def cfgSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ
    (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1)).filter
    (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)
              ∧ p.1 ^^^ p.2.1 = p.2.2.1 ^^^ p.2.2.2
              ∧ eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = 1)

theorem zdCount_eq (n : ℕ) : zdCount n = (cfgSet n).card := rfl

theorem mem_cfgSet (n i j k l : ℕ) :
    (i, j, k, l) ∈ cfgSet n
    ↔ (1 ≤ i ∧ i < 2 ^ n ∧ 1 ≤ j ∧ j < 2 ^ n ∧ 1 ≤ k ∧ k < 2 ^ n ∧ 1 ≤ l ∧ l < 2 ^ n ∧
        i < j ∧ k < l ∧ (i, j) ≠ (k, l) ∧ i ^^^ j = k ^^^ l ∧
        eps i k n * eps j l n * eps i l n * eps j k n = 1) := mem_cfg n i j k l

-- a pair with XOR-difference < 2^n shares its top bit: a/2^n = b/2^n (used to reconstruct both
-- elements of a pair from a single corner in the bijection).
theorem same_top (n a b : ℕ) (hd : a ^^^ b < 2 ^ n) (han : a < 2 ^ (n + 1)) (hbn : b < 2 ^ (n + 1)) :
    a / 2 ^ n = b / 2 ^ n := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  rcases lt_or_ge a (2 ^ n) with h | h
  · have hb : b < 2 ^ n := by
      have h2 := Nat.xor_lt_two_pow h hd
      rwa [show a ^^^ (a ^^^ b) = b from by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]] at h2
    rw [Nat.div_eq_of_lt h, Nat.div_eq_of_lt hb]
  · have hb : 2 ^ n ≤ b := by
      by_contra hbc; push_neg at hbc
      have h2 := Nat.xor_lt_two_pow hd hbc
      rw [show (a ^^^ b) ^^^ b = a from by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]] at h2
      omega
    have ha1 : a / 2 ^ n = 1 := by
      have h1 := (Nat.one_le_div_iff hp).mpr h
      have h2 := Nat.div_lt_of_lt_mul (show a < 2 ^ n * 2 by rw [pow_succ] at han; exact han)
      omega
    have hb1 : b / 2 ^ n = 1 := by
      have h1 := (Nat.one_le_div_iff hp).mpr hb
      have h2 := Nat.div_lt_of_lt_mul (show b < 2 ^ n * 2 by rw [pow_succ] at hbn; exact hbn)
      omega
    rw [ha1, hb1]

-- the clamped corner equals the top-bit division (for indices below 2^(n+1)).
theorem corner_val (n x : ℕ) (hx : x < 2 ^ (n + 1)) :
    (if x < 2 ^ n then (0 : Fin 2) else 1).val = x / 2 ^ n := by
  by_cases h : x < 2 ^ n
  · simp [h, Nat.div_eq_of_lt h]
  · push_neg at h
    have h1 := (Nat.one_le_div_iff (pow_pos (by norm_num) n)).mpr h
    have h2 := Nat.div_lt_of_lt_mul (show x < 2 ^ n * 2 by rw [pow_succ] at hx; exact hx)
    rw [if_neg (Nat.not_lt.mpr h)]
    show (1 : Fin 2).val = x / 2 ^ n
    omega

-- GEAR 6b-xiv — CASE A EQUALITY: |Case A| = 4·zdCount(n).  The lift config(n)×{0,1}² ≃ Case A is a
-- bijection: forward = lift, backward = low-tuple + corners (lands via caseA_low_mem), round-trips by
-- div-mod (same_top reconstructs both pair-elements from one corner; corner_val matches corner↔div).
theorem caseA_card (n : ℕ) :
    ((cfgSet (n + 1)).filter (fun p => p.1 ^^^ p.2.1 < 2 ^ n)).card = 4 * zdCount n := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  rw [zdCount_eq, show (4 : ℕ) = (Finset.univ : Finset (Fin 2 × Fin 2)).card from by simp,
      mul_comm, ← Finset.card_product]
  symm
  refine Finset.card_nbij'
    (fun p => (p.1.1 + p.2.1.val * 2 ^ n, p.1.2.1 + p.2.1.val * 2 ^ n,
               p.1.2.2.1 + p.2.2.val * 2 ^ n, p.1.2.2.2 + p.2.2.val * 2 ^ n))
    (fun q => ((q.1 % 2 ^ n, q.2.1 % 2 ^ n, q.2.2.1 % 2 ^ n, q.2.2.2 % 2 ^ n),
               (if q.1 < 2 ^ n then (0 : Fin 2) else 1, if q.2.2.1 < 2 ^ n then (0 : Fin 2) else 1)))
    ?_ ?_ ?_ ?_
  · -- forward maps into Case A
    rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hp'
    obtain ⟨hcfg, -⟩ := Finset.mem_product.mp hp'
    rw [mem_cfgSet] at hcfg
    obtain ⟨hi1, hil, hj1, hjl, hk1, hkl, hl1, hll, hij, hkl2, hne, hxor, hsign⟩ := hcfg
    show (i + a.val * 2 ^ n, j + a.val * 2 ^ n, k + b.val * 2 ^ n, l + b.val * 2 ^ n)
        ∈ (cfgSet (n + 1)).filter _
    rw [Finset.mem_filter, mem_cfgSet]
    refine ⟨lift_mem n a.val b.val i j k l a.isLt b.isLt hi1 hil hj1 hjl hk1 hkl hl1 hll
      hij hkl2 hne hxor hsign, ?_⟩
    show (i + a.val * 2 ^ n) ^^^ (j + a.val * 2 ^ n) < 2 ^ n
    rw [lift_xor_cancel n a.val i j a.isLt hil hjl]
    exact Nat.xor_lt_two_pow hil hjl
  · -- backward maps into cfg(n) × corners
    rintro ⟨i, j, k, l⟩ hq
    rw [Finset.mem_coe, Finset.mem_filter, mem_cfgSet] at hq
    obtain ⟨⟨hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hkl, hne, hxor, hsign⟩, hpred⟩ := hq
    show ((i % 2 ^ n, j % 2 ^ n, k % 2 ^ n, l % 2 ^ n),
          (if i < 2 ^ n then (0 : Fin 2) else 1, if k < 2 ^ n then (0 : Fin 2) else 1))
        ∈ cfgSet n ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_cfgSet]
    exact caseA_low_mem n i j k l hi1 hj1 hk1 hl1 hin hjn hkn hln hij hkl hne hxor hpred hsign
  · -- left inverse: backward (forward p) = p
    rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hp'
    obtain ⟨hcfg, -⟩ := Finset.mem_product.mp hp'
    rw [mem_cfgSet] at hcfg
    obtain ⟨hi1, hil, hj1, hjl, hk1, hkl, hl1, hll, -⟩ := hcfg
    have hib : i + a.val * 2 ^ n < 2 ^ (n + 1) := by
      have : a.val ≤ 1 := by omega
      rw [pow_succ]; nlinarith [hil, this, hp]
    have hkb : k + b.val * 2 ^ n < 2 ^ (n + 1) := by
      have : b.val ≤ 1 := by omega
      rw [pow_succ]; nlinarith [hkl, this, hp]
    have hmod : ∀ x (c : Fin 2), x < 2 ^ n → (x + c.val * 2 ^ n) % 2 ^ n = x :=
      fun x c hx => by rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hx
    have hca : (if i + a.val * 2 ^ n < 2 ^ n then (0 : Fin 2) else 1) = a := by
      apply Fin.ext
      rw [corner_val n (i + a.val * 2 ^ n) hib,
          Nat.add_mul_div_right i a.val hp, Nat.div_eq_of_lt hil, Nat.zero_add]
    have hcb : (if k + b.val * 2 ^ n < 2 ^ n then (0 : Fin 2) else 1) = b := by
      apply Fin.ext
      rw [corner_val n (k + b.val * 2 ^ n) hkb,
          Nat.add_mul_div_right k b.val hp, Nat.div_eq_of_lt hkl, Nat.zero_add]
    show (((i + a.val * 2 ^ n) % 2 ^ n, (j + a.val * 2 ^ n) % 2 ^ n,
           (k + b.val * 2 ^ n) % 2 ^ n, (l + b.val * 2 ^ n) % 2 ^ n),
          (if i + a.val * 2 ^ n < 2 ^ n then (0 : Fin 2) else 1,
           if k + b.val * 2 ^ n < 2 ^ n then (0 : Fin 2) else 1)) = ((i, j, k, l), (a, b))
    rw [hmod i a hil, hmod j a hjl, hmod k b hkl, hmod l b hll, hca, hcb]
  · -- right inverse: forward (backward q) = q
    rintro ⟨i, j, k, l⟩ hq
    rw [Finset.mem_coe, Finset.mem_filter, mem_cfgSet] at hq
    obtain ⟨⟨hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hkl, hne, hxor, hsign⟩, hpred⟩ := hq
    have hd2 : k ^^^ l < 2 ^ n := hxor ▸ hpred
    have htij : i / 2 ^ n = j / 2 ^ n := same_top n i j hpred hin hjn
    have htkl : k / 2 ^ n = l / 2 ^ n := same_top n k l hd2 hkn hln
    show (i % 2 ^ n + (if i < 2 ^ n then (0 : Fin 2) else 1).val * 2 ^ n,
          j % 2 ^ n + (if i < 2 ^ n then (0 : Fin 2) else 1).val * 2 ^ n,
          k % 2 ^ n + (if k < 2 ^ n then (0 : Fin 2) else 1).val * 2 ^ n,
          l % 2 ^ n + (if k < 2 ^ n then (0 : Fin 2) else 1).val * 2 ^ n) = (i, j, k, l)
    rw [corner_val n i hin, corner_val n k hkn]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm]; exact Nat.mod_add_div i (2 ^ n)
    · rw [htij, mul_comm]; exact Nat.mod_add_div j (2 ^ n)
    · rw [mul_comm]; exact Nat.mod_add_div k (2 ^ n)
    · rw [htkl, mul_comm]; exact Nat.mod_add_div l (2 ^ n)

-- GEAR 6b-xv — THE COUNT RECURRENCE (Case A side): zdCount(n+1) = 4·zdCount(n) + |Case B|, where
-- Case B = the configs whose XOR-difference has its top bit set (d ≥ 2^n).  Partition + caseA_card.
theorem zdCount_succ (n : ℕ) :
    zdCount (n + 1) = 4 * zdCount n
      + ((cfgSet (n + 1)).filter (fun p => ¬ p.1 ^^^ p.2.1 < 2 ^ n)).card := by
  rw [zdCount_eq (n + 1),
      ← Finset.filter_card_add_filter_neg_card_eq_card (s := cfgSet (n + 1))
        (p := fun p => p.1 ^^^ p.2.1 < 2 ^ n), caseA_card]

-- GEAR 5a — THE DIVISION BLOCKS HAVE ZERO COUNT: for ℝ,ℂ,ℍ,𝕆 (n ≤ 3) every XOR-difference is < 8,
-- so the gate forces the zero-divisor sign-product to −1 ≠ 1 — the count's filter is empty.  zdCount = 0.
theorem zdCount_division (n : ℕ) (hn : n ≤ 3) : zdCount n = 0 := by
  unfold zdCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j, k, l⟩ hmem ⟨hlt_ij, _hlt_kl, _hneq, hxor, hsign⟩
  dsimp only at hlt_ij hxor hsign
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
  obtain ⟨⟨hi, _⟩, ⟨hjlt, _⟩, ⟨hk, _⟩, ⟨_hllt, _⟩⟩ := hmem
  have hine : i ≠ j := by omega
  have hd0 : 0 < i ^^^ j := Nat.pos_of_ne_zero (fun h => hine (Nat.xor_eq_zero.mp h))
  have hdlt : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hjlt
  have hd8 : i ^^^ j < 8 := by
    have h8 : (2 : ℕ) ^ n ≤ 8 := by
      calc (2 : ℕ) ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
        _ = 8 := by norm_num
    omega
  have hjd : j = i ^^^ (i ^^^ j) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hld : l = k ^^^ (i ^^^ j) := by
    rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hg := gate n (i ^^^ j) i k hd0 hd8 hdlt hi hk
  rw [hjd, hld] at hsign
  rw [hsign] at hg
  norm_num at hg

-- the count MATCHES the formula on the division rungs (the first proven cells of the main theorem).
theorem zdCount_eq_formula_division (n : ℕ) (hn : n ≤ 3) : (zdCount n : ℤ) = zdFormula n := by
  rw [zdCount_division n hn, Nat.cast_zero]
  interval_cases n <;> decide

-- GEAR 6a — THE LAW SATISFIES THE INVERSE-BESSEL UP-RECURRENCE (the sympy half, now exact in Lean):
--   zdFormula(n+1) = 4·zdFormula(n) + NEW(n+1),  NEW(n+1) = 8·(2^(n-2)−1)(2^(n-1)−1)(2^(n-1)+3).
-- the 4× is the ℓ-extension (doubling); the increment is the inverse of Miller's downward Bessel recursion.
theorem zdFormula_rec (n : ℕ) (hn : 2 ≤ n) :
    zdFormula (n + 1)
      = 4 * zdFormula n + 8 * (2 ^ (n - 2) - 1) * (2 ^ (n - 1) - 1) * (2 ^ (n - 1) + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  have h3 : m + 2 + 1 - 1 = m + 2 := by omega
  have h4 : m + 2 + 1 - 2 = m + 1 := by omega
  simp only [zdFormula, h1, h2, h3, h4]
  ring

-- ════════════════════════════════════════════════════════════════════════════════════════════════
-- GEAR 6b-xvi — CASE B IS THE ANTI-LIFT, and the count is SIGN-FREE.
-- Where Case A lifts the +1 configs ×4, Case B lifts the −1 ("anti") configs ×4.  Together cfg ⊔ antiCfg
-- = allCfg (every config sign is ±1), so zdCount(n+1) = 4·|cfg(n)| + 4·|antiCfg(n)| = 4·|allCfg(n)|, and
-- |allCfg(n)| is a sign-free count.  The 4·zdCount(n) cancels — the final theorem needs no induction.
-- ════════════════════════════════════════════════════════════════════════════════════════════════

-- the SIGN-FREE config set (ordered distinct equal-XOR pairs-of-pairs) and the −1 ("anti") configs.
def allCfgSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ
    (Finset.range (2 ^ n)).filter (· ≥ 1) ×ˢ (Finset.range (2 ^ n)).filter (· ≥ 1)).filter
    (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ (p.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)
              ∧ p.1 ^^^ p.2.1 = p.2.2.1 ^^^ p.2.2.2)

theorem mem_allCfgSet (n i j k l : ℕ) :
    (i, j, k, l) ∈ allCfgSet n
    ↔ (1 ≤ i ∧ i < 2 ^ n ∧ 1 ≤ j ∧ j < 2 ^ n ∧ 1 ≤ k ∧ k < 2 ^ n ∧ 1 ≤ l ∧ l < 2 ^ n ∧
        i < j ∧ k < l ∧ (i, j) ≠ (k, l) ∧ i ^^^ j = k ^^^ l) := by
  simp only [allCfgSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, ge_iff_le]
  tauto

def antiCfgSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (allCfgSet n).filter
    (fun p => eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = -1)

theorem mem_antiCfgSet (n i j k l : ℕ) :
    (i, j, k, l) ∈ antiCfgSet n
    ↔ (1 ≤ i ∧ i < 2 ^ n ∧ 1 ≤ j ∧ j < 2 ^ n ∧ 1 ≤ k ∧ k < 2 ^ n ∧ 1 ≤ l ∧ l < 2 ^ n ∧
        i < j ∧ k < l ∧ (i, j) ≠ (k, l) ∧ i ^^^ j = k ^^^ l ∧
        eps i k n * eps j l n * eps i l n * eps j k n = -1) := by
  simp only [antiCfgSet, Finset.mem_filter, mem_allCfgSet]
  tauto

-- the config sign-product is ±1 (it is a product of four ε's, each ±1 by eps_pm).
theorem sign_pm (n i j k l : ℕ) :
    eps i k n * eps j l n * eps i l n * eps j k n = 1 ∨
    eps i k n * eps j l n * eps i l n * eps j k n = -1 := by
  rcases eps_pm n i k with h1 | h1 <;> rcases eps_pm n j l with h2 | h2 <;>
    rcases eps_pm n i l with h3 | h3 <;> rcases eps_pm n j k with h4 | h4 <;>
    simp [h1, h2, h3, h4]

theorem cfgSet_eq_filter (n : ℕ) :
    cfgSet n = (allCfgSet n).filter
      (fun p => eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = 1) := by
  ext ⟨i, j, k, l⟩
  simp only [Finset.mem_filter, mem_cfgSet, mem_allCfgSet]
  tauto

-- SIGN PARTITION: the +1 and −1 configs together are ALL configs.
theorem sign_partition (n : ℕ) :
    (cfgSet n).card + (antiCfgSet n).card = (allCfgSet n).card := by
  rw [cfgSet_eq_filter, antiCfgSet]
  have hcong : (allCfgSet n).filter
      (fun p => eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = -1)
    = (allCfgSet n).filter
      (fun p => ¬ eps p.1 p.2.2.1 n * eps p.2.1 p.2.2.2 n * eps p.1 p.2.2.2 n * eps p.2.1 p.2.2.1 n = 1) := by
    apply Finset.filter_congr
    rintro ⟨i, j, k, l⟩ _
    rcases sign_pm n i j k l with h | h <;> simp [h]
  rw [hcong]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

-- the involution i ↦ i⊕d (d≠0) splits [0,2^n) into {i<i⊕d} and {i⊕d<i}, equinumerous, so exactly
-- HALF satisfy i < i⊕d.  (The combinatorial keystone for the sign-free count: #pairs with XOR d.)
theorem lower_half_double (n d : ℕ) (hd0 : 0 < d) (hdn : d < 2 ^ n) :
    2 * ((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).card = 2 ^ n := by
  have hne : ∀ i : ℕ, ¬ i ^^^ d = i := by
    intro i h; apply hd0.ne'
    calc d = i ^^^ (i ^^^ d) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      _ = i ^^^ i := by rw [h]
      _ = 0 := Nat.xor_self i
  have hcover := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.range (2 ^ n))
    (p := fun i => i < i ^^^ d)
  rw [Finset.card_range] at hcover
  have hBA : ((Finset.range (2 ^ n)).filter (fun i => ¬ i < i ^^^ d)).card
      = ((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).card := by
    apply Finset.card_nbij' (fun i => i ^^^ d) (fun i => i ^^^ d)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      obtain ⟨hir, hnlt⟩ := hi
      refine ⟨Nat.xor_lt_two_pow hir hdn, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have := hne i; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      obtain ⟨hir, hlt⟩ := hi
      refine ⟨Nat.xor_lt_two_pow hir hdn, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have := hne i; omega
    · intro i _; simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro i _; simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  omega

-- the LOW REPRESENTATIVES of pairs with XOR-difference d: the smaller element i (i < i⊕d), i ≥ 1.
-- There are exactly N_d = 2^(n-1) − 1 of them (= the number of valid pairs with difference d).
def lowReps (n d : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d ∧ 1 ≤ i)

theorem lowReps_card (n d : ℕ) (hd0 : 0 < d) (hdn : d < 2 ^ n) :
    (lowReps n d).card = 2 ^ (n - 1) - 1 := by
  have hdbl := lower_half_double n d hd0 hdn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [pow_zero] at hdn; omega
    · exact h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega]
    rw [pow_succ]; ring
  have hhalf : ((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).card = 2 ^ (n - 1) := by omega
  -- split the lower-half set by 1 ≤ i; the only excluded element is 0 (0 < 0⊕d = d).
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)) (p := fun i => 1 ≤ i)
  have hzero : (((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).filter
      (fun i => ¬ 1 ≤ i)).card = 1 := by
    rw [show (((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).filter (fun i => ¬ 1 ≤ i))
          = {0} from ?_]
    · simp
    · ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, not_le, Nat.lt_one_iff]
      constructor
      · rintro ⟨⟨_, _⟩, hx0⟩; omega
      · rintro rfl
        refine ⟨⟨pow_pos (by norm_num) n, ?_⟩, rfl⟩
        rw [Nat.zero_xor]; exact hd0
  have hlow : lowReps n d = ((Finset.range (2 ^ n)).filter (fun i => i < i ^^^ d)).filter
      (fun i => 1 ≤ i) := by
    rw [lowReps, Finset.filter_filter]
  rw [hlow]; omega

-- each difference-fiber of allCfgSet is the OFF-DIAGONAL of its low-reps: (i,j,k,l) ↦ (i,k),
-- so its card is N_d·(N_d − 1).  (The sign-free per-difference count.)
theorem fiber_card (n d : ℕ) (hd0 : 0 < d) (hdn : d < 2 ^ n) :
    ((allCfgSet n).filter (fun p => p.1 ^^^ p.2.1 = d)).card
      = (lowReps n d).card * (lowReps n d).card - (lowReps n d).card := by
  rw [← Finset.offDiag_card]
  apply Finset.card_nbij' (fun p => (p.1, p.2.2.1))
    (fun q => (q.1, q.1 ^^^ d, q.2, q.2 ^^^ d))
  · rintro ⟨i, j, k, l⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_allCfgSet] at hp
    obtain ⟨⟨hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hkl, hne, hxor⟩, hfd⟩ := hp
    have hjd : i ^^^ d = j := by rw [← hfd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hld : k ^^^ d = l := by
      have hdkl : d = k ^^^ l := by rw [← hfd, hxor]
      rw [hdkl, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hik : i ≠ k := fun h => hne (by rw [Prod.mk.injEq]; refine ⟨h, ?_⟩; rw [← hjd, ← hld, h])
    simp only [Finset.mem_coe, Finset.mem_offDiag, lowReps, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hin, by rw [hjd]; exact hij, hi1⟩, ⟨hkn, by rw [hld]; exact hkl, hk1⟩, hik⟩
  · rintro ⟨x, y⟩ hq
    simp only [Finset.mem_coe, Finset.mem_offDiag, lowReps, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨⟨hxn, hxlt, hx1⟩, ⟨hyn, hylt, hy1⟩, hxy⟩ := hq
    have hxd : x ^^^ d < 2 ^ n := Nat.xor_lt_two_pow hxn hdn
    have hyd : y ^^^ d < 2 ^ n := Nat.xor_lt_two_pow hyn hdn
    simp only [Finset.mem_coe, Finset.mem_filter, mem_allCfgSet]
    refine ⟨⟨hx1, hxn, by omega, hxd, hy1, hyn, by omega, hyd, hxlt, hylt, ?_, ?_⟩, ?_⟩
    · intro h; rw [Prod.mk.injEq] at h; exact hxy h.1
    · rw [show x ^^^ (x ^^^ d) = d from by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor],
          show y ^^^ (y ^^^ d) = d from by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]]
    · show x ^^^ (x ^^^ d) = d
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rintro ⟨i, j, k, l⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_allCfgSet] at hp
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hxor⟩, hfd⟩ := hp
    have hjd : i ^^^ d = j := by rw [← hfd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hld : k ^^^ d = l := by
      have hdkl : d = k ^^^ l := by rw [← hfd, hxor]
      rw [hdkl, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    show (i, i ^^^ d, k, k ^^^ d) = (i, j, k, l)
    rw [hjd, hld]
  · rintro ⟨x, y⟩ _; rfl

-- THE SIGN-FREE COUNT: |allCfg(n)| = Σ_d N_d(N_d−1) = (2^n−1)·N(N−1),  N = 2^(n-1)−1, fibered over d.
theorem allCfg_card (n : ℕ) :
    (allCfgSet n).card
      = (2 ^ n - 1) * ((2 ^ (n - 1) - 1) * (2 ^ (n - 1) - 1) - (2 ^ (n - 1) - 1)) := by
  have hp2 : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n
  have hmem : ∀ p ∈ allCfgSet n,
      (fun p : ℕ × ℕ × ℕ × ℕ => p.1 ^^^ p.2.1) p ∈ (Finset.range (2 ^ n)).filter (fun d => 1 ≤ d) := by
    rintro ⟨i, j, k, l⟩ hp
    rw [mem_allCfgSet] at hp
    obtain ⟨_, hin, _, hjn, _, _, _, _, hij, _, _, _⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.xor_lt_two_pow hin hjn, ?_⟩
    exact Nat.one_le_iff_ne_zero.mpr (fun h => (by omega : i ≠ j) (Nat.xor_eq_zero.mp h))
  have ht : ((Finset.range (2 ^ n)).filter (fun d => 1 ≤ d)).card = 2 ^ n - 1 := by
    have hc := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.range (2 ^ n)) (p := fun d => 1 ≤ d)
    rw [Finset.card_range] at hc
    have hz : ((Finset.range (2 ^ n)).filter (fun d => ¬ 1 ≤ d)).card = 1 := by
      rw [show ((Finset.range (2 ^ n)).filter (fun d => ¬ 1 ≤ d)) = {0} from ?_]
      · simp
      · ext d
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, not_le]
        omega
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  have hfib : ∀ d ∈ (Finset.range (2 ^ n)).filter (fun d => 1 ≤ d),
      ((allCfgSet n).filter (fun p => p.1 ^^^ p.2.1 = d)).card
        = (2 ^ (n - 1) - 1) * (2 ^ (n - 1) - 1) - (2 ^ (n - 1) - 1) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    rw [fiber_card n d hd.2 hd.1, lowReps_card n d hd.2 hd.1]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, ht, smul_eq_mul]

-- GEAR 6b-xvii — THE ANTI-LIFT SIGN: a STRADDLING config (a1, b1+2^n, a2, b2+2^n) has sign-product
-- = − (the low-tuple sign).  So an antiCfg (low sign −1) lifts to a Case B zero divisor (sign +1).
-- Quadrant reduction (lo_lo, hi_hi, lo_hi, hi_lo with a2,b2 ≥ 1) then two anticommutations.
theorem caseB_sign (n a1 b1 a2 b2 : ℕ)
    (ha1 : a1 < 2 ^ n) (hb1 : b1 < 2 ^ n) (ha2 : a2 < 2 ^ n) (hb2 : b2 < 2 ^ n)
    (ha1p : 0 < a1) (hb1p : 0 < b1) (ha2p : 0 < a2) (hb2p : 0 < b2)
    (ha1b2 : a1 ≠ b2) (hb1b2 : b1 ≠ b2) :
    eps a1 a2 (n + 1) * eps (b1 + 2 ^ n) (b2 + 2 ^ n) (n + 1) * eps a1 (b2 + 2 ^ n) (n + 1)
      * eps (b1 + 2 ^ n) a2 (n + 1)
      = - (eps a1 a2 n * eps b1 b2 n * eps a1 b2 n * eps b1 a2 n) := by
  rw [eps_lo_lo n a1 a2 ha1 ha2, eps_hi_hi n b1 b2 hb1 hb2, eps_lo_hi n a1 b2 ha1 hb2,
      eps_hi_lo n b1 a2 hb1 ha2, if_neg hb2p.ne', if_neg ha2p.ne',
      eps_anticomm n b2 b1 hb2p hb1p (Ne.symm hb1b2) hb2 hb1,
      eps_anticomm n b2 a1 hb2p ha1p (Ne.symm ha1b2) hb2 ha1]
  ring

-- the unit e_k (k low ≥0) against the pure top unit e_{2^n} on the RIGHT: eps k (2^n) = 1.
theorem eps_lo_two_pow (n k : ℕ) (hkn : k < 2 ^ n) : eps k (2 ^ n) (n + 1) = 1 := by
  rw [show (2 : ℕ) ^ n = 0 + 2 ^ n from (Nat.zero_add _).symm,
      eps_lo_hi n k 0 hkn (pow_pos (by norm_num) n), eps_zero_left n k hkn]

-- a high index q+2^n against the pure top unit e_{2^n} on the RIGHT: eps (q+2^n) (2^n) = −1.
theorem eps_hi_two_pow (n q : ℕ) (hqn : q < 2 ^ n) : eps (q + 2 ^ n) (2 ^ n) (n + 1) = -1 := by
  nth_rewrite 2 [show (2 : ℕ) ^ n = 0 + 2 ^ n from (Nat.zero_add _).symm]
  rw [eps_hi_hi n q 0 hqn (pow_pos (by norm_num) n), eps_zero_left n q hqn]
  norm_num

-- EXCLUSION (pure pair1): a1 = b1 ⟹ difference is the pure power 2^n ⟹ sign −1.
theorem straddle_pure1 (n a c d : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n)
    (hc0 : 0 < c) (hd0 : 0 < d) :
    eps a c (n + 1) * eps (a + 2 ^ n) (d + 2 ^ n) (n + 1) * eps a (d + 2 ^ n) (n + 1)
      * eps (a + 2 ^ n) c (n + 1) = -1 := by
  rw [eps_lo_lo n a c ha hc, eps_hi_hi n a d ha hd, eps_lo_hi n a d ha hd, eps_hi_lo n a c ha hc,
      if_neg hd0.ne', if_neg hc0.ne']
  rcases eps_pm n a c with h1 | h1 <;> rcases eps_pm n d a with h2 | h2 <;> rw [h1, h2] <;> norm_num

-- EXCLUSION (pure pair2): a2 = b2 ⟹ sign −1.
theorem straddle_pure2 (n a c d : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n)
    (ha0 : 0 < a) (hc0 : 0 < c) (hd0 : 0 < d) (hac : a ≠ c) (hcd : c ≠ d) :
    eps a c (n + 1) * eps (d + 2 ^ n) (c + 2 ^ n) (n + 1) * eps a (c + 2 ^ n) (n + 1)
      * eps (d + 2 ^ n) c (n + 1) = -1 := by
  rw [eps_lo_lo n a c ha hc, eps_hi_hi n d c hd hc, eps_lo_hi n a c ha hc, eps_hi_lo n d c hd hc,
      if_neg hc0.ne', if_neg hc0.ne', eps_anticomm n c a hc0 ha0 (Ne.symm hac) hc ha,
      eps_anticomm n d c hd0 hc0 (Ne.symm hcd) hd hc]
  rcases eps_pm n a c with h1 | h1 <;> rcases eps_pm n c d with h2 | h2 <;> rw [h1, h2] <;> norm_num

-- EXCLUSION (diagonal): a1 = b2 (forces b1 = a2) ⟹ the two low-pairs coincide ⟹ sign −1.
theorem straddle_diag (n a c : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) (ha0 : 0 < a) (hc0 : 0 < c) :
    eps a c (n + 1) * eps (c + 2 ^ n) (a + 2 ^ n) (n + 1) * eps a (a + 2 ^ n) (n + 1)
      * eps (c + 2 ^ n) c (n + 1) = -1 := by
  rw [eps_lo_lo n a c ha hc, eps_hi_hi n c a hc ha, eps_lo_hi n a a ha ha, eps_hi_lo n c c hc hc,
      eps_self n a ha0 ha, eps_self n c hc0 hc, if_neg ha0.ne', if_neg hc0.ne']
  rcases eps_pm n a c with h | h <;> rw [h] <;> norm_num

-- EXCLUSION (boundary pair1): b1 = 0 (J = 2^n) ⟹ sign −1 (via basis left-alternativity).
theorem straddle_bdry1 (n a c d : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n)
    (ha0 : 0 < a) (hc0 : 0 < c) (hd0 : 0 < d) (hac : a ≠ c) (hdac : d = a ^^^ c) :
    eps a c (n + 1) * eps (2 ^ n) (d + 2 ^ n) (n + 1) * eps a (d + 2 ^ n) (n + 1)
      * eps (2 ^ n) c (n + 1) = -1 := by
  have hapos : 0 < a ^^^ c := Nat.pos_of_ne_zero (fun h => hac (Nat.xor_eq_zero.mp h))
  have halt : a ^^^ c < 2 ^ n := Nat.xor_lt_two_pow ha hc
  have hane : a ^^^ c ≠ a := by
    intro h
    have hc00 : c = 0 := by
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using congrArg (a ^^^ ·) h
    omega
  rw [eps_lo_lo n a c ha hc, eps_two_pow_hi n d hd0 hd, eps_lo_hi n a d ha hd,
      eps_two_pow_lo n c hc0 hc, hdac,
      eps_anticomm n (a ^^^ c) a hapos ha0 hane halt ha]
  have hla := eps_left_alt n a c ha0 ha hc
  rw [Nat.xor_comm c a] at hla
  linear_combination hla

-- EXCLUSION (boundary pair2): b2 = 0 (L = 2^n) ⟹ sign −1.
theorem straddle_bdry2 (n a c d : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) (hd : d < 2 ^ n)
    (ha0 : 0 < a) (hc0 : 0 < c) (hac : a ≠ c) (hdac : d = a ^^^ c) :
    eps a c (n + 1) * eps (d + 2 ^ n) (2 ^ n) (n + 1) * eps a (2 ^ n) (n + 1)
      * eps (d + 2 ^ n) c (n + 1) = -1 := by
  have hapos : 0 < a ^^^ c := Nat.pos_of_ne_zero (fun h => hac (Nat.xor_eq_zero.mp h))
  have halt : a ^^^ c < 2 ^ n := Nat.xor_lt_two_pow ha hc
  have hcne : a ^^^ c ≠ c := by
    intro h
    have ha00 : a = 0 := by
      have h2 := congrArg (c ^^^ ·) h
      rw [Nat.xor_comm a c] at h2
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h2
    omega
  rw [eps_lo_lo n a c ha hc, eps_hi_two_pow n d hd, eps_lo_two_pow n a ha, eps_hi_lo n d c hd hc,
      if_neg hc0.ne', hdac, eps_anticomm n a c ha0 hc0 hac ha hc,
      eps_anticomm n (a ^^^ c) c hapos hc0 hcne halt hc]
  have hla := eps_left_alt n c a hc0 hc ha
  linear_combination hla

-- GEAR 6b-xix — CASE B SURJECTIVITY KEYSTONE: a Case B config's low-tuple is a genuine antiCfg.
-- Assembles all five exclusions (pure1/pure2/boundary1/boundary2/diagonal force sign −1) + caseB_sign.
theorem caseB_low_mem (n I J K L : ℕ)
    (hI1 : 1 ≤ I) (hIn : I < 2 ^ (n + 1)) (hJ1 : 1 ≤ J) (hJn : J < 2 ^ (n + 1))
    (hK1 : 1 ≤ K) (hKn : K < 2 ^ (n + 1)) (hL1 : 1 ≤ L) (hLn : L < 2 ^ (n + 1))
    (hIJ : I < J) (hKL : K < L) (hne : (I, J) ≠ (K, L)) (hxor : I ^^^ J = K ^^^ L)
    (hsign : eps I K (n + 1) * eps J L (n + 1) * eps I L (n + 1) * eps J K (n + 1) = 1)
    (hpred : ¬ I ^^^ J < 2 ^ n) :
    (min I (J - 2 ^ n), max I (J - 2 ^ n), min K (L - 2 ^ n), max K (L - 2 ^ n)) ∈ antiCfgSet n := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hps : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hIlt : I < 2 ^ n := by
    by_contra h; push_neg at h
    obtain ⟨a, ha, rfl⟩ : ∃ a, a < 2 ^ n ∧ I = a + 2 ^ n := ⟨I - 2 ^ n, by omega, by omega⟩
    rcases lt_or_ge J (2 ^ n) with hJlt | hJge
    · omega
    · obtain ⟨b, hb, rfl⟩ : ∃ b, b < 2 ^ n ∧ J = b + 2 ^ n := ⟨J - 2 ^ n, by omega, by omega⟩
      rw [xor_hi_hi_eq n a b ha hb] at hpred
      exact hpred (Nat.xor_lt_two_pow ha hb)
  have hJge : 2 ^ n ≤ J := by
    by_contra h; push_neg at h; exact hpred (Nat.xor_lt_two_pow hIlt h)
  have hpred' : ¬ K ^^^ L < 2 ^ n := hxor ▸ hpred
  have hKlt : K < 2 ^ n := by
    by_contra h; push_neg at h
    obtain ⟨a, ha, rfl⟩ : ∃ a, a < 2 ^ n ∧ K = a + 2 ^ n := ⟨K - 2 ^ n, by omega, by omega⟩
    rcases lt_or_ge L (2 ^ n) with hLlt | hLge
    · omega
    · obtain ⟨b, hb, rfl⟩ : ∃ b, b < 2 ^ n ∧ L = b + 2 ^ n := ⟨L - 2 ^ n, by omega, by omega⟩
      rw [xor_hi_hi_eq n a b ha hb] at hpred'
      exact hpred' (Nat.xor_lt_two_pow ha hb)
  have hLge : 2 ^ n ≤ L := by
    by_contra h; push_neg at h; exact hpred' (Nat.xor_lt_two_pow hKlt h)
  obtain ⟨m1, hm1n, rfl⟩ : ∃ m1, m1 < 2 ^ n ∧ J = m1 + 2 ^ n := ⟨J - 2 ^ n, by omega, by omega⟩
  obtain ⟨m2, hm2n, rfl⟩ : ∃ m2, m2 < 2 ^ n ∧ L = m2 + 2 ^ n := ⟨L - 2 ^ n, by omega, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hxlow : I ^^^ m1 = K ^^^ m2 := by
    have h := hxor
    rw [xor_lo_hi_eq n I m1 hIlt hm1n, xor_lo_hi_eq n K m2 hKlt hm2n] at h
    omega
  obtain ⟨hIK, -, -, hm1m2'⟩ := config_distinct I (m1 + 2 ^ n) K (m2 + 2 ^ n) hIJ hKL hne hxor
  have hm1m2 : m1 ≠ m2 := fun h => hm1m2' (by rw [h])
  -- sign in reps form (J = m1+2^n, L = m2+2^n)
  -- EXCLUSION m2 > 0 (boundary pair2)
  have hm2pos : 0 < m2 := by
    rcases Nat.eq_zero_or_pos m2 with h0 | hpos
    · exfalso
      have hm1eq : m1 = I ^^^ K := by
        have h := hxlow; rw [h0, Nat.xor_zero] at h
        have h2 : I ^^^ (I ^^^ m1) = I ^^^ K := by rw [h]
        rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
      rw [h0, Nat.zero_add, straddle_bdry2 n I K m1 hIlt hKlt hm1n hI1 hK1 hIK hm1eq] at hsign
      norm_num at hsign
    · exact hpos
  -- EXCLUSION m1 > 0 (boundary pair1)
  have hm1pos : 0 < m1 := by
    rcases Nat.eq_zero_or_pos m1 with h0 | hpos
    · exfalso
      have hm2eq : m2 = I ^^^ K := by
        have h := hxlow; rw [h0, Nat.xor_zero] at h
        have h2 : K ^^^ (K ^^^ m2) = K ^^^ I := by rw [← h]
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
        rw [h2, Nat.xor_comm]
      rw [h0, Nat.zero_add, straddle_bdry1 n I K m2 hIlt hKlt hm2n hI1 hK1 hm2pos hIK hm2eq] at hsign
      norm_num at hsign
    · exact hpos
  -- EXCLUSION I ≠ m1 (pure pair1)
  have hIm1 : I ≠ m1 := by
    intro h
    rw [← h, straddle_pure1 n I K m2 hIlt hKlt hm2n hK1 hm2pos] at hsign
    norm_num at hsign
  -- EXCLUSION K ≠ m2 (pure pair2)
  have hKm2 : K ≠ m2 := by
    intro h
    have hKm1 : K ≠ m1 := by rw [h]; exact (Ne.symm hm1m2)
    rw [← h, straddle_pure2 n I K m1 hIlt hKlt hm1n hI1 hK1 hm1pos hIK hKm1] at hsign
    norm_num at hsign
  -- EXCLUSION I ≠ m2 (diagonal); also gives m1 ≠ K
  have hIm2 : I ≠ m2 := by
    intro h
    have hm1K : m1 = K := by
      have hh := hxlow; rw [← h] at hh
      have h2 : I ^^^ (I ^^^ m1) = I ^^^ (K ^^^ I) := by rw [hh]
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
      rw [h2, Nat.xor_comm K I, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [← h, hm1K, straddle_diag n I K hIlt hKlt hI1 hK1] at hsign
    norm_num at hsign
  have hm1K : m1 ≠ K := by
    intro h; apply hIm2
    have hh := hxlow; rw [h] at hh
    have h2 : K ^^^ (I ^^^ K) = K ^^^ (K ^^^ m2) := by rw [hh]
    rw [Nat.xor_comm I K, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
    exact h2
  have hsignA : eps I K n * eps m1 m2 n * eps I m2 n * eps m1 K n = -1 := by
    have := caseB_sign n I m1 K m2 hIlt hm1n hKlt hm2n hI1 hm1pos hK1 hm2pos hIm2 hm1m2
    rw [this] at hsign; linarith
  rw [mem_antiCfgSet]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro heq; rw [Prod.mk.injEq] at heq; omega
  · rcases le_total I m1 with h1 | h1 <;> rcases le_total K m2 with h2 | h2
    · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]; exact hxlow
    · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2, Nat.xor_comm m2 K]
      exact hxlow
    · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2, Nat.xor_comm m1 I]
      exact hxlow
    · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2, Nat.xor_comm m1 I,
          Nat.xor_comm m2 K]; exact hxlow
  · rcases le_total I m1 with h1 | h1 <;> rcases le_total K m2 with h2 | h2
    · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]; linear_combination hsignA
    · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2]; linear_combination hsignA
    · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2]; linear_combination hsignA
    · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2]; linear_combination hsignA

-- GEAR 6b-xx — CASE B = THE ANTI-LIFT:  |Case B(n+1)| = 4·|antiCfg(n)|.  antiCfg(n) × {0,1}² ≃ Case B,
-- each bit picking which element of an antiCfg pair becomes the LOW element of the straddling pair.
theorem caseB_card (n : ℕ) :
    ((cfgSet (n + 1)).filter (fun p => ¬ p.1 ^^^ p.2.1 < 2 ^ n)).card = 4 * (antiCfgSet n).card := by
  have hp : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hps : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  rw [show (4 : ℕ) = (Finset.univ : Finset (Fin 2 × Fin 2)).card from by simp,
      mul_comm, ← Finset.card_product]
  symm
  refine Finset.card_nbij'
    (fun p => (if p.2.1 = 0 then p.1.1 else p.1.2.1, (if p.2.1 = 0 then p.1.2.1 else p.1.1) + 2 ^ n,
               if p.2.2 = 0 then p.1.2.2.1 else p.1.2.2.2,
               (if p.2.2 = 0 then p.1.2.2.2 else p.1.2.2.1) + 2 ^ n))
    (fun q => ((min q.1 (q.2.1 - 2 ^ n), max q.1 (q.2.1 - 2 ^ n),
                min q.2.2.1 (q.2.2.2 - 2 ^ n), max q.2.2.1 (q.2.2.2 - 2 ^ n)),
               (if q.1 < q.2.1 - 2 ^ n then (0 : Fin 2) else 1,
                if q.2.2.1 < q.2.2.2 - 2 ^ n then (0 : Fin 2) else 1)))
    ?_ ?_ ?_ ?_
  · -- forward maps into Case B
    rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hp'
    obtain ⟨hcfg, -⟩ := Finset.mem_product.mp hp'
    rw [mem_antiCfgSet] at hcfg
    obtain ⟨hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hkl, hne, hxor, hsign⟩ := hcfg
    obtain ⟨hik, hil, hjk, hjl⟩ := config_distinct i j k l hij hkl hne hxor
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_coe,
        Finset.mem_filter, mem_cfgSet]
    · refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, fun h => hik (by rw [Prod.mk.injEq] at h; exact h.1),
        ?_, ?_⟩, ?_⟩
      · rw [xor_lo_hi_eq n i j hin hjn, xor_lo_hi_eq n k l hkn hln, hxor]
      · rw [caseB_sign n i j k l hin hjn hkn hln hi1 hj1 hk1 hl1 hil hjl, hsign]; norm_num
      · rw [xor_lo_hi_eq n i j hin hjn]; omega
    · refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, fun h => hil (by rw [Prod.mk.injEq] at h; exact h.1),
        ?_, ?_⟩, ?_⟩
      · rw [xor_lo_hi_eq n i j hin hjn, xor_lo_hi_eq n l k hln hkn, Nat.xor_comm l k, hxor]
      · rw [caseB_sign n i j l k hin hjn hln hkn hi1 hj1 hl1 hk1 hik hjk,
          show eps i l n * eps j k n * eps i k n * eps j l n = -1 from by rw [← hsign]; ring]
        norm_num
      · rw [xor_lo_hi_eq n i j hin hjn]; omega
    · refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, fun h => hjk (by rw [Prod.mk.injEq] at h; exact h.1),
        ?_, ?_⟩, ?_⟩
      · rw [xor_lo_hi_eq n j i hjn hin, xor_lo_hi_eq n k l hkn hln, Nat.xor_comm j i, hxor]
      · rw [caseB_sign n j i k l hjn hin hkn hln hj1 hi1 hk1 hl1 hjl hil,
          show eps j k n * eps i l n * eps j l n * eps i k n = -1 from by rw [← hsign]; ring]
        norm_num
      · rw [xor_lo_hi_eq n j i hjn hin]; omega
    · refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, fun h => hjl (by rw [Prod.mk.injEq] at h; exact h.1),
        ?_, ?_⟩, ?_⟩
      · rw [xor_lo_hi_eq n j i hjn hin, xor_lo_hi_eq n l k hln hkn, Nat.xor_comm j i,
          Nat.xor_comm l k, hxor]
      · rw [caseB_sign n j i l k hjn hin hln hkn hj1 hi1 hl1 hk1 hjk hik,
          show eps j l n * eps i k n * eps j k n * eps i l n = -1 from by rw [← hsign]; ring]
        norm_num
      · rw [xor_lo_hi_eq n j i hjn hin]; omega
  · -- backward maps into antiCfg × univ
    rintro ⟨I, J, K, L⟩ hq
    rw [Finset.mem_coe, Finset.mem_filter, mem_cfgSet] at hq
    obtain ⟨⟨hI1, hIn, hJ1, hJn, hK1, hKn, hL1, hLn, hIJ, hKL, hne, hxor, hsign⟩, hpred⟩ := hq
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨caseB_low_mem n I J K L hI1 hIn hJ1 hJn hK1 hKn hL1 hLn hIJ hKL hne hxor hsign hpred,
      Finset.mem_univ _⟩
  · -- left inverse
    rintro ⟨⟨i, j, k, l⟩, ⟨a, b⟩⟩ hp'
    obtain ⟨hcfg, -⟩ := Finset.mem_product.mp hp'
    rw [mem_antiCfgSet] at hcfg
    obtain ⟨hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hkl, -⟩ := hcfg
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, Nat.add_sub_cancel,
        Prod.mk.injEq]
    · exact ⟨⟨min_eq_left hij.le, max_eq_right hij.le, min_eq_left hkl.le, max_eq_right hkl.le⟩,
        if_pos hij, if_pos hkl⟩
    · exact ⟨⟨min_eq_left hij.le, max_eq_right hij.le, min_eq_right hkl.le, max_eq_left hkl.le⟩,
        if_pos hij, if_neg (Nat.not_lt.mpr hkl.le)⟩
    · exact ⟨⟨min_eq_right hij.le, max_eq_left hij.le, min_eq_left hkl.le, max_eq_right hkl.le⟩,
        if_neg (Nat.not_lt.mpr hij.le), if_pos hkl⟩
    · exact ⟨⟨min_eq_right hij.le, max_eq_left hij.le, min_eq_right hkl.le, max_eq_left hkl.le⟩,
        if_neg (Nat.not_lt.mpr hij.le), if_neg (Nat.not_lt.mpr hkl.le)⟩
  · -- right inverse
    rintro ⟨I, J, K, L⟩ hq
    rw [Finset.mem_coe, Finset.mem_filter, mem_cfgSet] at hq
    obtain ⟨⟨hI1, hIn, hJ1, hJn, hK1, hKn, hL1, hLn, hIJ, hKL, hne, hxor, hsign⟩, hpred⟩ := hq
    have hIlt : I < 2 ^ n := by
      by_contra h; push_neg at h
      obtain ⟨x, hx, rfl⟩ : ∃ x, x < 2 ^ n ∧ I = x + 2 ^ n := ⟨I - 2 ^ n, by omega, by omega⟩
      rcases lt_or_ge J (2 ^ n) with hh | hh
      · omega
      · obtain ⟨y, hy, rfl⟩ : ∃ y, y < 2 ^ n ∧ J = y + 2 ^ n := ⟨J - 2 ^ n, by omega, by omega⟩
        rw [xor_hi_hi_eq n x y hx hy] at hpred; exact hpred (Nat.xor_lt_two_pow hx hy)
    have hJge : 2 ^ n ≤ J := by
      by_contra h; push_neg at h; exact hpred (Nat.xor_lt_two_pow hIlt h)
    have hpred' : ¬ K ^^^ L < 2 ^ n := hxor ▸ hpred
    have hKlt : K < 2 ^ n := by
      by_contra h; push_neg at h
      obtain ⟨x, hx, rfl⟩ : ∃ x, x < 2 ^ n ∧ K = x + 2 ^ n := ⟨K - 2 ^ n, by omega, by omega⟩
      rcases lt_or_ge L (2 ^ n) with hh | hh
      · omega
      · obtain ⟨y, hy, rfl⟩ : ∃ y, y < 2 ^ n ∧ L = y + 2 ^ n := ⟨L - 2 ^ n, by omega, by omega⟩
        rw [xor_hi_hi_eq n x y hx hy] at hpred'; exact hpred' (Nat.xor_lt_two_pow hx hy)
    have hLge : 2 ^ n ≤ L := by
      by_contra h; push_neg at h; exact hpred' (Nat.xor_lt_two_pow hKlt h)
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

-- GEAR 6b-xxi — THE RECURRENCE COLLAPSES:  zdCount(n+1) = 4·|allCfg(n)|.  Case A (4·cfg) + Case B
-- (4·antiCfg) and cfg ⊔ antiCfg = allCfg; the 4·zdCount(n) terms cancel — NO induction.
theorem zdCount_succ_allCfg (n : ℕ) : zdCount (n + 1) = 4 * (allCfgSet n).card := by
  rw [zdCount_succ, caseB_card, zdCount_eq n]
  have := sign_partition n
  omega

-- THE MAIN THEOREM:  zdCount n = zdFormula n  for all n.  (n ≤ 3 by the gate; n ≥ 4 by the anti-lift.)
theorem zdCount_eq_formula (n : ℕ) : (zdCount n : ℤ) = zdFormula n := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · exact zdCount_eq_formula_division n (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm3 : 3 ≤ m := by omega
    have hM : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    have hN : (2 : ℕ) ≤ 2 ^ (m - 1) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAA : (2 ^ (m - 1) - 1) ≤ (2 ^ (m - 1) - 1) * (2 ^ (m - 1) - 1) := by nlinarith [hN]
    have e1 : m + 1 - 1 = m := by omega
    have e2 : m + 1 - 2 = m - 1 := by omega
    rw [show (zdCount (m + 1) : ℤ) = 4 * ((allCfgSet m).card : ℤ) from by
          rw [zdCount_succ_allCfg m]; push_cast; ring,
        allCfg_card m, zdFormula, e1, e2]
    push_cast [Nat.cast_sub hM, Nat.cast_sub hAA,
      Nat.cast_sub (show (1 : ℕ) ≤ 2 ^ (m - 1) from by omega)]
    have pm : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 from by omega]
      rw [pow_succ]; ring
    have pm1 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [pm1, pm]; ring

-- ════════════════════════════════════════════════════════════════════════════════════════════════
-- THE GENUINE 2^n-DIM ℤ-ALGEBRA — closing the model gap.  Free module Fin(2^n)→ℤ with the ε-twisted
-- convolution product;  basis product  e_i · e_j = ε(i,j)·e_{i⊕j}  (the Cayley–Dickson cocycle).
-- We prove zdCond ⟺ a GENUINE zero divisor (∃ signs, (e_i±e_j)(e_k±e_l) = 0), so zdCount counts the
-- ACTUAL zero divisors of this algebra — `eps`/`zdCond` are no longer definitions taken on faith.
-- ════════════════════════════════════════════════════════════════════════════════════════════════

def fxor (n : ℕ) (i j : Fin (2 ^ n)) : Fin (2 ^ n) := ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow i.2 j.2⟩

def E (n : ℕ) (i : Fin (2 ^ n)) : Fin (2 ^ n) → ℤ := fun m => if m = i then 1 else 0

def cmul (n : ℕ) (a b : Fin (2 ^ n) → ℤ) : Fin (2 ^ n) → ℤ :=
  fun m => ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
    if fxor n i j = m then eps i.1 j.1 n * a i * b j else 0

theorem cmul_add_left (n : ℕ) (a a' b : Fin (2 ^ n) → ℤ) :
    cmul n (a + a') b = cmul n a b + cmul n a' b := by
  funext m
  simp only [cmul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : fxor n i j = m <;> simp only [h, if_true, if_false] <;> ring

theorem cmul_add_right (n : ℕ) (a b b' : Fin (2 ^ n) → ℤ) :
    cmul n a (b + b') = cmul n a b + cmul n a b' := by
  funext m
  simp only [cmul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : fxor n i j = m <;> simp only [h, if_true, if_false] <;> ring

theorem cmul_smul_left (n : ℕ) (s : ℤ) (a b : Fin (2 ^ n) → ℤ) :
    cmul n (s • a) b = s • cmul n a b := by
  funext m
  simp only [cmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : fxor n i j = m <;> simp only [h, if_true, if_false] <;> ring

theorem cmul_smul_right (n : ℕ) (s : ℤ) (a b : Fin (2 ^ n) → ℤ) :
    cmul n a (s • b) = s • cmul n a b := by
  funext m
  simp only [cmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : fxor n i j = m <;> simp only [h, if_true, if_false] <;> ring

-- THE BASIS PRODUCT: e_i · e_j = ε(i,j) · e_{i⊕j}.
theorem E_mul (n : ℕ) (i j : Fin (2 ^ n)) :
    cmul n (E n i) (E n j) = eps i.1 j.1 n • E n (fxor n i j) := by
  funext m
  simp only [cmul, E, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun p _ hp => Finset.sum_eq_zero fun q _ => by simp [hp])
        (fun hi => absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun q _ hq => by simp [hq]) (fun hj => absurd (Finset.mem_univ j) hj)]
  by_cases h : fxor n i j = m
  · subst h; simp
  · have hm : ¬ m = fxor n i j := fun hh => h hh.symm
    simp [h, hm]

-- xor swap: from i⊕j = k⊕l we get i⊕k = j⊕l and i⊕l = j⊕k (the cross-pairings).
theorem xor_cross (a b c d : ℕ) (h : a ^^^ b = c ^^^ d) : a ^^^ c = b ^^^ d := by
  have e : (a ^^^ b) ^^^ (b ^^^ c) = (c ^^^ d) ^^^ (b ^^^ c) := by rw [h]
  simpa [Nat.xor_comm, Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_self] using e

-- THE PRODUCT OF TWO PURE PAIRS:  (e_i + s·e_j)(e_k + t·e_l) lands in two XOR classes m1=i⊕k, m2=i⊕l.
theorem pair_mul (n : ℕ) (i j k l : Fin (2 ^ n)) (s t : ℤ)
    (hxor : i.1 ^^^ j.1 = k.1 ^^^ l.1) :
    cmul n (E n i + s • E n j) (E n k + t • E n l)
      = (eps i.1 k.1 n + s * t * eps j.1 l.1 n) • E n (fxor n i k)
        + (t * eps i.1 l.1 n + s * eps j.1 k.1 n) • E n (fxor n i l) := by
  have h1 : fxor n j l = fxor n i k := Fin.ext (by
    show j.1 ^^^ l.1 = i.1 ^^^ k.1
    have := xor_cross i.1 j.1 k.1 l.1 hxor; omega)
  have h2 : fxor n j k = fxor n i l := Fin.ext (by
    show j.1 ^^^ k.1 = i.1 ^^^ l.1
    have := xor_cross i.1 j.1 l.1 k.1 (by rw [hxor, Nat.xor_comm]); omega)
  rw [cmul_add_left, cmul_add_right, cmul_add_right, cmul_smul_right, cmul_smul_left,
      cmul_smul_left, cmul_smul_right, E_mul, E_mul, E_mul, E_mul, h1, h2]
  funext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- the product is zero iff BOTH XOR-class coefficients vanish (E m1, E m2 independent, m1 ≠ m2).
theorem pair_mul_eq_zero_iff (n : ℕ) (i j k l : Fin (2 ^ n)) (s t : ℤ)
    (hxor : i.1 ^^^ j.1 = k.1 ^^^ l.1) (hkl : k ≠ l) :
    cmul n (E n i + s • E n j) (E n k + t • E n l) = 0 ↔
      eps i.1 k.1 n + s * t * eps j.1 l.1 n = 0 ∧ t * eps i.1 l.1 n + s * eps j.1 k.1 n = 0 := by
  rw [pair_mul n i j k l s t hxor]
  have hm : fxor n i k ≠ fxor n i l := by
    intro he
    apply hkl; apply Fin.ext
    have hik : i.1 ^^^ k.1 = i.1 ^^^ l.1 := congrArg Fin.val he
    have := congrArg (i.1 ^^^ ·) hik
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
  constructor
  · intro h
    have hk1 := congrFun h (fxor n i k)
    have hk2 := congrFun h (fxor n i l)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E, Pi.zero_apply] at hk1 hk2
    rw [if_true, if_neg hm, mul_one, mul_zero, add_zero] at hk1
    rw [if_neg (Ne.symm hm), if_true, mul_zero, mul_one, zero_add] at hk2
    exact ⟨hk1, hk2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

-- THE BRIDGE:  zdCond ⟺ a GENUINE zero divisor of the algebra (∃ signs, (e_i±e_j)(e_k±e_l) = 0).
-- This closes the model gap: `zdCond` is exactly zero-divisor-hood, not a definition taken on faith.
theorem zdCond_iff_zeroDivisor (n : ℕ) (i j k l : Fin (2 ^ n))
    (hxor : i.1 ^^^ j.1 = k.1 ^^^ l.1) (hkl : k ≠ l) :
    zdCond i.1 j.1 k.1 l.1 n ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        cmul n (E n i + s • E n j) (E n k + t • E n l) = 0 := by
  have hconv : ∀ s t : ℤ, cmul n (E n i + s • E n j) (E n k + t • E n l) = 0 ↔
      (eps i.1 k.1 n + s * t * eps j.1 l.1 n = 0 ∧ t * eps i.1 l.1 n + s * eps j.1 k.1 n = 0) :=
    fun s t => pair_mul_eq_zero_iff n i j k l s t hxor hkl
  simp only [hconv, zdCond]
  constructor
  · intro hzd
    refine ⟨1, -(eps j.1 k.1 n * eps i.1 l.1 n), Or.inl rfl,
      (by rcases eps_pm n j.1 k.1 with h | h <;> rcases eps_pm n i.1 l.1 with h' | h' <;>
        simp [h, h']), ?_, ?_⟩
    · rcases eps_pm n i.1 k.1 with a | a <;> rcases eps_pm n j.1 l.1 with b | b <;>
        rcases eps_pm n i.1 l.1 with c | c <;> rcases eps_pm n j.1 k.1 with d | d <;>
        simp only [a, b, c, d] at hzd ⊢ <;> omega
    · rcases eps_pm n i.1 l.1 with c | c <;> rw [c] <;> ring
  · rintro ⟨s, t, hs, ht, h1, h2⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      rcases eps_pm n i.1 k.1 with a | a <;> rcases eps_pm n j.1 l.1 with b | b <;>
      rcases eps_pm n i.1 l.1 with c | c <;> rcases eps_pm n j.1 k.1 with d | d <;>
      simp only [a, b, c, d] at h1 h2 ⊢ <;> omega

-- CAPSTONE: a tuple is COUNTED by zdCount  ⟺  it is a GENUINE zero divisor of the algebra.
-- Hence zdCount n (= |cfgSet n|) is the actual zero-divisor count, and zdCount_eq_formula gives it
-- exactly.  The model gap is closed: nothing is asserted by definition that isn't proven.
theorem zdCount_counts_zeroDivisors (n : ℕ) (i j k l : Fin (2 ^ n)) :
    (i.1, j.1, k.1, l.1) ∈ cfgSet n ↔
      (1 ≤ i.1 ∧ 1 ≤ j.1 ∧ 1 ≤ k.1 ∧ 1 ≤ l.1 ∧ i.1 < j.1 ∧ k.1 < l.1 ∧
        (i.1, j.1) ≠ (k.1, l.1) ∧ i.1 ^^^ j.1 = k.1 ^^^ l.1) ∧
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        cmul n (E n i + s • E n j) (E n k + t • E n l) = 0 := by
  rw [mem_cfgSet]
  constructor
  · rintro ⟨hi1, _, hj1, _, hk1, _, hl1, _, hij, hkl, hne, hxor, hzd⟩
    have hkne : k ≠ l := fun h => absurd hkl (by rw [h]; exact lt_irrefl _)
    exact ⟨⟨hi1, hj1, hk1, hl1, hij, hkl, hne, hxor⟩,
      (zdCond_iff_zeroDivisor n i j k l hxor hkne).mp hzd⟩
  · rintro ⟨⟨hi1, hj1, hk1, hl1, hij, hkl, hne, hxor⟩, hgen⟩
    have hkne : k ≠ l := fun h => absurd hkl (by rw [h]; exact lt_irrefl _)
    exact ⟨hi1, i.2, hj1, j.2, hk1, k.2, hl1, l.2, hij, hkl, hne, hxor,
      (zdCond_iff_zeroDivisor n i j k l hxor hkne).mpr hgen⟩

end Realization.Tenet.ZeroDivisorCount

#print axioms Realization.Tenet.ZeroDivisorCount.zdCount_eq_formula
#print axioms Realization.Tenet.ZeroDivisorCount.zdCond_iff_zeroDivisor
#print axioms Realization.Tenet.ZeroDivisorCount.zdCount_counts_zeroDivisors
#print axioms Realization.Tenet.ZeroDivisorCount.caseB_card
#print axioms Realization.Tenet.ZeroDivisorCount.gate
#print axioms Realization.Tenet.ZeroDivisorCount.zdCount_eq_formula_division

#print axioms Realization.Tenet.ZeroDivisorCount.zdFormula_O
#print axioms Realization.Tenet.ZeroDivisorCount.zdFormula_S
