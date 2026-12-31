import Realization.Tenet.Sedenion
import Realization.Tenet.Cocycle

namespace Realization.Tenet.Tower

open Realization.Tenet.Octonion Realization.Tenet.Sedenion

-- 𝕆 zero-laws (components are quaternions, a ring — closes via the ring simp set).
theorem oct_zmul (a : Oct) : (0 : Oct) * a = 0 := by apply Oct.ext <;> simp
theorem oct_mzero (a : Oct) : a * (0 : Oct) = 0 := by apply Oct.ext <;> simp
theorem oct_azero (a : Oct) : a + 0 = a := by apply Oct.ext <;> simp
theorem oct_nzero : (-(0 : Oct)) = 0 := by apply Oct.ext <;> simp
theorem oct_szero : star (0 : Oct) = 0 := by apply Oct.ext <;> simp
theorem oct_subzero (a : Oct) : a - 0 = a := by apply Oct.ext <;> simp

-- 𝕊 zero-laws (components are octonions — close via the 𝕆 lemmas above).
theorem sed_zmul (a : Sed) : (0 : Sed) * a = 0 := by
  apply Sed.ext <;> simp [oct_zmul, oct_mzero, oct_subzero, oct_azero]
theorem sed_mzero (a : Sed) : a * (0 : Sed) = 0 := by
  apply Sed.ext <;> simp [oct_zmul, oct_mzero, oct_szero, oct_subzero, oct_azero]
theorem sed_azero (a : Sed) : a + 0 = a := by apply Sed.ext <;> simp [oct_azero]
theorem sed_nzero : (-(0 : Sed)) = 0 := by apply Sed.ext <;> simp [oct_nzero]
theorem sed_szero : star (0 : Sed) = 0 := by apply Sed.ext <;> simp [oct_szero, oct_nzero]

-- minimal *-structure for Cayley–Dickson doubling: ops + the five zero-laws the doubling uses.
class CDBase (A : Type*) where
  mul : A → A → A
  add : A → A → A
  neg : A → A
  z : A
  st : A → A
  zmul : ∀ a, mul z a = z
  mzero : ∀ a, mul a z = z
  azero : ∀ a, add a z = a
  nzero : neg z = z
  szero : st z = z

def HasZD (A : Type*) [c : CDBase A] : Prop := ∃ a b : A, a ≠ c.z ∧ b ≠ c.z ∧ c.mul a b = c.z

@[ext] structure Dbl (A : Type*) where
  fst : A
  snd : A

variable {A : Type*}

def dmul [c : CDBase A] (x y : Dbl A) : Dbl A :=
  ⟨c.add (c.mul x.fst y.fst) (c.neg (c.mul (c.st y.snd) x.snd)),
   c.add (c.mul y.snd x.fst) (c.mul x.snd (c.st y.fst))⟩
def dadd [c : CDBase A] (x y : Dbl A) : Dbl A := ⟨c.add x.fst y.fst, c.add x.snd y.snd⟩
def dneg [c : CDBase A] (x : Dbl A) : Dbl A := ⟨c.neg x.fst, c.neg x.snd⟩
def dz [c : CDBase A] : Dbl A := ⟨c.z, c.z⟩
def dst [c : CDBase A] (x : Dbl A) : Dbl A := ⟨c.st x.fst, c.neg x.snd⟩

instance dblCDBase [c : CDBase A] : CDBase (Dbl A) where
  mul := dmul
  add := dadd
  neg := dneg
  z := dz
  st := dst
  zmul a := by apply Dbl.ext <;> simp only [dmul, dz, c.zmul, c.mzero, c.azero, c.nzero, c.szero]
  mzero a := by apply Dbl.ext <;> simp only [dmul, dz, c.zmul, c.mzero, c.azero, c.nzero, c.szero]
  azero a := by apply Dbl.ext <;> simp only [dadd, dz, c.azero]
  nzero := by apply Dbl.ext <;> simp only [dneg, dz, c.nzero]
  szero := by apply Dbl.ext <;> simp only [dst, dz, c.szero, c.nzero]

-- THE INFINITE STEP: doubling preserves having-a-zero-divisor, at every level, for any base.
theorem propagate [c : CDBase A] (h : HasZD A) : HasZD (Dbl A) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨⟨a, c.z⟩, ⟨b, c.z⟩, ?_, ?_, ?_⟩
  · intro he; exact ha (congrArg Dbl.fst he)
  · intro he; exact hb (congrArg Dbl.fst he)
  · show dmul ⟨a, c.z⟩ ⟨b, c.z⟩ = dz
    apply Dbl.ext <;>
      simp only [dmul, dz, c.zmul, c.mzero, c.azero, c.nzero, c.szero, hab]

-- the Cayley–Dickson tower rooted at the sedenion:  CD n  =  the (4+n)-th level.
def CD : ℕ → Type
  | 0 => Sed
  | n + 1 => Dbl (CD n)

noncomputable instance instSedCDBase : CDBase Sed where
  mul := (· * ·)
  add := (· + ·)
  neg := (- ·)
  z := 0
  st := star
  zmul := sed_zmul
  mzero := sed_mzero
  azero := sed_azero
  nzero := sed_nzero
  szero := sed_szero

noncomputable instance cdCDBase : (n : ℕ) → CDBase (CD n)
  | 0 => instSedCDBase
  | n + 1 => @dblCDBase (CD n) (cdCDBase n)

-- ∀ T : the T-th rung above the sedenion has a zero divisor. Division ends at 𝕆; annihilation is forever.
theorem cd_hasZD : ∀ n : ℕ, @HasZD (CD n) (cdCDBase n)
  | 0 => Sed.sedenion_not_division
  | n + 1 => @propagate (CD n) (cdCDBase n) (cd_hasZD n)

/-! ## The doubling over ℤ multiplies its basis by the cocycle (audit 2026-12-16, draft D17; rows U5, L1)

`dmul` is the Cayley–Dickson doubling `(a, b)(c, d) = (ac + −(d̄b), da + bc̄)`, the formula of the products of `Oct`
and `Sed` (`Doubling.octToDbl_mul`, `Doubling.sedToDbl_mul`). Started from ℤ with the identity conjugation and applied
`n` times, it gives `CDZ n`, the Cayley–Dickson algebra of dimension `2 ^ n` with integer coordinates (rung 3: the
octonions, rung 4: the sedenions). Its basis unit `e_i` (`unitZ n i`) lies in the first half of the pair when the top
bit of `i` is 0 and in the second half otherwise.

`unitZ_mul` proves, for every rung `n` and all `i, j < 2 ^ n`, that the doubling multiplies `e_i e_j = epsN i j n ·
e_(i ⊕ j)`: the import-free cocycle `Cocycle.epsN` (equal to `ZeroDivisorCount.eps` by `rfl`,
`CocycleBridge.epsN_eq_eps`) is the multiplication table of the doubling. The proof is an induction on the rung from
`dmul` alone; before it, `eps` was tied to a product only through `ZeroDivisorCount.cmul`, which is built from `eps`.
-/

open Realization.Tenet.Cocycle (epsN)

/-- ℤ with the identity conjugation: the base of the integral Cayley–Dickson tower. -/
def intCDBase : CDBase ℤ where
  mul := fun a b => a * b
  add := fun a b => a + b
  neg := fun a => -a
  z := 0
  st := fun a => a
  zmul a := Int.zero_mul a
  mzero a := Int.mul_zero a
  azero a := Int.add_zero a
  nzero := Int.neg_zero
  szero := rfl

/-- the integral Cayley–Dickson algebra of dimension `2 ^ n`: ℤ doubled `n` times by `Dbl`. -/
def CDZ : ℕ → Type
  | 0 => ℤ
  | n + 1 => Dbl (CDZ n)

/-- the operations of rung `n`; at rung `n + 1` they are the doubling `dblCDBase` of those of rung `n`. -/
def cdzBase : (n : ℕ) → CDBase (CDZ n)
  | 0 => intCDBase
  | n + 1 => @dblCDBase (CDZ n) (cdzBase n)

/-- multiplication by an integer, coordinate by coordinate. -/
def smulZ : (n : ℕ) → ℤ → CDZ n → CDZ n
  | 0, s, x => Int.mul s x
  | n + 1, s, x => Dbl.mk (smulZ n s (Dbl.fst (A := CDZ n) x)) (smulZ n s (Dbl.snd (A := CDZ n) x))

/-- the basis unit `e_i` of rung `n`; at rung `n + 1` the bit `i / 2 ^ n` chooses the half of the pair. -/
def unitZ : (n : ℕ) → ℕ → CDZ n
  | 0, i => (if i = 0 then 1 else 0 : ℤ)
  | n + 1, i => if i / 2 ^ n = 0 then Dbl.mk (unitZ n (i % 2 ^ n)) (cdzBase n).z
      else Dbl.mk (cdzBase n).z (unitZ n (i % 2 ^ n))

/-- the `i`-th coordinate of an element of rung `n`. -/
def coordZ : (n : ℕ) → CDZ n → ℕ → ℤ
  | 0, x, i => if i = 0 then x else 0
  | n + 1, x, i => if i / 2 ^ n = 0 then coordZ n (Dbl.fst (A := CDZ n) x) (i % 2 ^ n)
      else coordZ n (Dbl.snd (A := CDZ n) x) (i % 2 ^ n)

/-! ### the doubling's operations, read component by component (each by unfolding `dblCDBase`) -/

theorem cdz_mul_mk (n : ℕ) (a b c d : CDZ n) :
    (cdzBase (n + 1)).mul (Dbl.mk a b) (Dbl.mk c d) =
      Dbl.mk ((cdzBase n).add ((cdzBase n).mul a c) ((cdzBase n).neg ((cdzBase n).mul ((cdzBase n).st d) b)))
        ((cdzBase n).add ((cdzBase n).mul d a) ((cdzBase n).mul b ((cdzBase n).st c))) := rfl

theorem cdz_st_mk (n : ℕ) (a b : CDZ n) :
    (cdzBase (n + 1)).st (Dbl.mk a b) = Dbl.mk ((cdzBase n).st a) ((cdzBase n).neg b) := rfl

theorem cdz_smul_mk (n : ℕ) (s : ℤ) (a b : CDZ n) :
    smulZ (n + 1) s (Dbl.mk a b) = Dbl.mk (smulZ n s a) (smulZ n s b) := rfl

theorem cdz_mul_fst (n : ℕ) (x y : CDZ (n + 1)) :
    Dbl.fst (A := CDZ n) ((cdzBase (n + 1)).mul x y) =
      (cdzBase n).add ((cdzBase n).mul (Dbl.fst (A := CDZ n) x) (Dbl.fst (A := CDZ n) y))
        ((cdzBase n).neg ((cdzBase n).mul ((cdzBase n).st (Dbl.snd (A := CDZ n) y)) (Dbl.snd (A := CDZ n) x))) :=
  rfl

theorem cdz_mul_snd (n : ℕ) (x y : CDZ (n + 1)) :
    Dbl.snd (A := CDZ n) ((cdzBase (n + 1)).mul x y) =
      (cdzBase n).add ((cdzBase n).mul (Dbl.snd (A := CDZ n) y) (Dbl.fst (A := CDZ n) x))
        ((cdzBase n).mul (Dbl.snd (A := CDZ n) x) ((cdzBase n).st (Dbl.fst (A := CDZ n) y))) := rfl

theorem cdz_smul_fst (n : ℕ) (s : ℤ) (x : CDZ (n + 1)) :
    Dbl.fst (A := CDZ n) (smulZ (n + 1) s x) = smulZ n s (Dbl.fst (A := CDZ n) x) := rfl

theorem cdz_smul_snd (n : ℕ) (s : ℤ) (x : CDZ (n + 1)) :
    Dbl.snd (A := CDZ n) (smulZ (n + 1) s x) = smulZ n s (Dbl.snd (A := CDZ n) x) := rfl

/-! ### the module laws of the integer scaling, by induction on the rung -/

/-- `0 + x = x` (the doubling base records only `x + 0 = x`). -/
theorem cdz_zadd : ∀ (n : ℕ) (x : CDZ n), (cdzBase n).add (cdzBase n).z x = x
  | 0, x => Int.zero_add x
  | n + 1, x => by
    apply Dbl.ext
    · exact cdz_zadd n (Dbl.fst (A := CDZ n) x)
    · exact cdz_zadd n (Dbl.snd (A := CDZ n) x)

theorem cdz_smul_z : ∀ (n : ℕ) (s : ℤ), smulZ n s (cdzBase n).z = (cdzBase n).z
  | 0, s => Int.mul_zero s
  | n + 1, s => by
    apply Dbl.ext
    · exact cdz_smul_z n s
    · exact cdz_smul_z n s

theorem cdz_smul_smul : ∀ (n : ℕ) (s t : ℤ) (x : CDZ n), smulZ n s (smulZ n t x) = smulZ n (s * t) x
  | 0, s, t, x => (Int.mul_assoc s t x).symm
  | n + 1, s, t, x => by
    apply Dbl.ext
    · exact cdz_smul_smul n s t (Dbl.fst (A := CDZ n) x)
    · exact cdz_smul_smul n s t (Dbl.snd (A := CDZ n) x)

theorem cdz_neg_eq_smul : ∀ (n : ℕ) (x : CDZ n), (cdzBase n).neg x = smulZ n (-1) x
  | 0, x => (Int.neg_one_mul x).symm
  | n + 1, x => by
    apply Dbl.ext
    · exact cdz_neg_eq_smul n (Dbl.fst (A := CDZ n) x)
    · exact cdz_neg_eq_smul n (Dbl.snd (A := CDZ n) x)

theorem cdz_neg_smul : ∀ (n : ℕ) (s : ℤ) (x : CDZ n),
    (cdzBase n).neg (smulZ n s x) = smulZ n s ((cdzBase n).neg x)
  | 0, s, x => (Int.mul_neg s x).symm
  | n + 1, s, x => by
    apply Dbl.ext
    · exact cdz_neg_smul n s (Dbl.fst (A := CDZ n) x)
    · exact cdz_neg_smul n s (Dbl.snd (A := CDZ n) x)

theorem cdz_add_smul : ∀ (n : ℕ) (s : ℤ) (x y : CDZ n),
    (cdzBase n).add (smulZ n s x) (smulZ n s y) = smulZ n s ((cdzBase n).add x y)
  | 0, s, x, y => (Int.mul_add s x y).symm
  | n + 1, s, x, y => by
    apply Dbl.ext
    · exact cdz_add_smul n s (Dbl.fst (A := CDZ n) x) (Dbl.fst (A := CDZ n) y)
    · exact cdz_add_smul n s (Dbl.snd (A := CDZ n) x) (Dbl.snd (A := CDZ n) y)

theorem cdz_st_smul : ∀ (n : ℕ) (s : ℤ) (x : CDZ n),
    (cdzBase n).st (smulZ n s x) = smulZ n s ((cdzBase n).st x)
  | 0, _, _ => rfl
  | n + 1, s, x => by
    apply Dbl.ext
    · exact cdz_st_smul n s (Dbl.fst (A := CDZ n) x)
    · exact cdz_neg_smul n s (Dbl.snd (A := CDZ n) x)

/-- the product is ℤ-bilinear in each factor: `x (s y) = s (x y)` and `(s x) y = s (x y)`. -/
theorem cdz_mul_smul : ∀ n : ℕ,
    (∀ (s : ℤ) (x y : CDZ n), (cdzBase n).mul x (smulZ n s y) = smulZ n s ((cdzBase n).mul x y)) ∧
      (∀ (s : ℤ) (x y : CDZ n), (cdzBase n).mul (smulZ n s x) y = smulZ n s ((cdzBase n).mul x y))
  | 0 => ⟨fun s x y => Int.mul_left_comm x s y, fun s x y => Int.mul_assoc s x y⟩
  | n + 1 => by
    obtain ⟨hr, hl⟩ := cdz_mul_smul n
    refine ⟨fun s x y => ?_, fun s x y => ?_⟩
    · apply Dbl.ext
      · simp only [cdz_mul_fst, cdz_smul_fst, cdz_smul_snd]
        rw [hr, cdz_st_smul, hl, cdz_neg_smul, cdz_add_smul]
      · simp only [cdz_mul_snd, cdz_smul_fst, cdz_smul_snd]
        rw [hl, cdz_st_smul, hr, cdz_add_smul]
    · apply Dbl.ext
      · simp only [cdz_mul_fst, cdz_smul_fst, cdz_smul_snd]
        rw [hl, hr, cdz_neg_smul, cdz_add_smul]
      · simp only [cdz_mul_snd, cdz_smul_fst, cdz_smul_snd]
        rw [hr, hl, cdz_add_smul]

/-! ### the halves of the pair, and the four products of halves -/

theorem cdz_div_cases (n i : ℕ) (hi : i < 2 ^ (n + 1)) : i / 2 ^ n = 0 ∨ i / 2 ^ n = 1 := by
  have h2 : i / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hi)
  generalize i / 2 ^ n = q at h2 ⊢
  omega

theorem cdz_mod_of_div_zero (n i : ℕ) (h : i / 2 ^ n = 0) : i % 2 ^ n = i := by
  have := Nat.div_add_mod i (2 ^ n)
  rw [h, Nat.mul_zero, Nat.zero_add] at this
  exact this

theorem cdz_unit_lo (n i : ℕ) (h : i / 2 ^ n = 0) :
    unitZ (n + 1) i = Dbl.mk (unitZ n (i % 2 ^ n)) (cdzBase n).z := by
  show (if i / 2 ^ n = 0 then Dbl.mk (unitZ n (i % 2 ^ n)) (cdzBase n).z
    else Dbl.mk (cdzBase n).z (unitZ n (i % 2 ^ n))) = _
  rw [if_pos h]

theorem cdz_unit_hi (n i : ℕ) (h : i / 2 ^ n = 1) :
    unitZ (n + 1) i = Dbl.mk (cdzBase n).z (unitZ n (i % 2 ^ n)) := by
  show (if i / 2 ^ n = 0 then Dbl.mk (unitZ n (i % 2 ^ n)) (cdzBase n).z
    else Dbl.mk (cdzBase n).z (unitZ n (i % 2 ^ n))) = _
  rw [if_neg (show ¬(i / 2 ^ n = 0) by rw [h]; decide)]

/-- the conjugate of a basis unit: `ē₀ = e₀`, `ē_i = −e_i` for `i ≠ 0`. -/
theorem cdz_st_unit : ∀ (n i : ℕ), i < 2 ^ n →
    (cdzBase n).st (unitZ n i) = smulZ n (if i = 0 then 1 else -1) (unitZ n i)
  | 0, i, hi => by
    have h0 : i = 0 := by rw [Nat.pow_zero] at hi; omega
    subst h0
    rfl
  | n + 1, i, hi => by
    have ha : i % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    rcases cdz_div_cases n i hi with h | h
    · rw [cdz_unit_lo n i h, cdz_st_mk, (cdzBase n).nzero, cdz_smul_mk, cdz_smul_z,
        cdz_st_unit n (i % 2 ^ n) ha, cdz_mod_of_div_zero n i h]
    · have hi0 : i ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_div] at h
        exact absurd h (by decide)
      rw [cdz_unit_hi n i h, cdz_st_mk, (cdzBase n).szero, cdz_smul_mk, cdz_smul_z, cdz_neg_eq_smul,
        if_neg hi0]

theorem cdz_mul_lo_lo (n : ℕ) (a b : CDZ n) :
    (cdzBase (n + 1)).mul (Dbl.mk a (cdzBase n).z) (Dbl.mk b (cdzBase n).z) =
      Dbl.mk ((cdzBase n).mul a b) (cdzBase n).z := by
  rw [cdz_mul_mk]
  simp only [(cdzBase n).szero, (cdzBase n).zmul, (cdzBase n).mzero, (cdzBase n).nzero, (cdzBase n).azero,
    cdz_zadd n]

theorem cdz_mul_lo_hi (n : ℕ) (a b : CDZ n) :
    (cdzBase (n + 1)).mul (Dbl.mk a (cdzBase n).z) (Dbl.mk (cdzBase n).z b) =
      Dbl.mk (cdzBase n).z ((cdzBase n).mul b a) := by
  rw [cdz_mul_mk]
  simp only [(cdzBase n).szero, (cdzBase n).zmul, (cdzBase n).mzero, (cdzBase n).nzero, (cdzBase n).azero,
    cdz_zadd n]

theorem cdz_mul_hi_lo (n : ℕ) (a b : CDZ n) :
    (cdzBase (n + 1)).mul (Dbl.mk (cdzBase n).z a) (Dbl.mk b (cdzBase n).z) =
      Dbl.mk (cdzBase n).z ((cdzBase n).mul a ((cdzBase n).st b)) := by
  rw [cdz_mul_mk]
  simp only [(cdzBase n).szero, (cdzBase n).zmul, (cdzBase n).mzero, (cdzBase n).nzero, (cdzBase n).azero,
    cdz_zadd n]

theorem cdz_mul_hi_hi (n : ℕ) (a b : CDZ n) :
    (cdzBase (n + 1)).mul (Dbl.mk (cdzBase n).z a) (Dbl.mk (cdzBase n).z b) =
      Dbl.mk ((cdzBase n).neg ((cdzBase n).mul ((cdzBase n).st b) a)) (cdzBase n).z := by
  rw [cdz_mul_mk]
  simp only [(cdzBase n).szero, (cdzBase n).zmul, (cdzBase n).mzero, (cdzBase n).nzero, (cdzBase n).azero,
    cdz_zadd n]

/-! ### the four branches of the cocycle -/

theorem cdz_epsN_succ (n i j : ℕ) : epsN i j (n + 1) =
    if i / 2 ^ n = 0 ∧ j / 2 ^ n = 0 then epsN (i % 2 ^ n) (j % 2 ^ n) n
    else if i / 2 ^ n = 0 ∧ j / 2 ^ n = 1 then epsN (j % 2 ^ n) (i % 2 ^ n) n
    else if i / 2 ^ n = 1 ∧ j / 2 ^ n = 0 then
      epsN (i % 2 ^ n) (j % 2 ^ n) n * (if j % 2 ^ n = 0 then 1 else -1)
    else epsN (j % 2 ^ n) (i % 2 ^ n) n * (if j % 2 ^ n = 0 then -1 else 1) := rfl

theorem cdz_epsN_lo_lo (n i j : ℕ) (hi : i / 2 ^ n = 0) (hj : j / 2 ^ n = 0) :
    epsN i j (n + 1) = epsN (i % 2 ^ n) (j % 2 ^ n) n := by
  rw [cdz_epsN_succ, if_pos (And.intro hi hj)]

theorem cdz_epsN_lo_hi (n i j : ℕ) (hi : i / 2 ^ n = 0) (hj : j / 2 ^ n = 1) :
    epsN i j (n + 1) = epsN (j % 2 ^ n) (i % 2 ^ n) n := by
  rw [cdz_epsN_succ, if_neg (show ¬(i / 2 ^ n = 0 ∧ j / 2 ^ n = 0) by rw [hi, hj]; decide),
    if_pos (And.intro hi hj)]

theorem cdz_epsN_hi_lo (n i j : ℕ) (hi : i / 2 ^ n = 1) (hj : j / 2 ^ n = 0) :
    epsN i j (n + 1) = epsN (i % 2 ^ n) (j % 2 ^ n) n * (if j % 2 ^ n = 0 then 1 else -1) := by
  rw [cdz_epsN_succ, if_neg (show ¬(i / 2 ^ n = 0 ∧ j / 2 ^ n = 0) by rw [hi, hj]; decide),
    if_neg (show ¬(i / 2 ^ n = 0 ∧ j / 2 ^ n = 1) by rw [hi, hj]; decide), if_pos (And.intro hi hj)]

theorem cdz_epsN_hi_hi (n i j : ℕ) (hi : i / 2 ^ n = 1) (hj : j / 2 ^ n = 1) :
    epsN i j (n + 1) = epsN (j % 2 ^ n) (i % 2 ^ n) n * (if j % 2 ^ n = 0 then -1 else 1) := by
  rw [cdz_epsN_succ, if_neg (show ¬(i / 2 ^ n = 0 ∧ j / 2 ^ n = 0) by rw [hi, hj]; decide),
    if_neg (show ¬(i / 2 ^ n = 0 ∧ j / 2 ^ n = 1) by rw [hi, hj]; decide),
    if_neg (show ¬(i / 2 ^ n = 1 ∧ j / 2 ^ n = 0) by rw [hi, hj]; decide)]

theorem cdz_sign_flip (b : Prop) [Decidable b] (e : ℤ) :
    -1 * ((if b then 1 else -1) * e) = e * (if b then -1 else 1) := by
  by_cases h : b <;> simp [h] <;> ring

/-- **The doubling's multiplication table is the cocycle.** For every rung `n` and all `i, j < 2 ^ n`, the basis units
of the doubling `CDZ n` (ℤ doubled `n` times by `dmul`) multiply as `e_i e_j = epsN i j n · e_(i ⊕ j)`. -/
theorem unitZ_mul : ∀ (n i j : ℕ), i < 2 ^ n → j < 2 ^ n →
    (cdzBase n).mul (unitZ n i) (unitZ n j) = smulZ n (epsN i j n) (unitZ n (i ^^^ j))
  | 0, i, j, hi, hj => by
    have hi0 : i = 0 := by rw [Nat.pow_zero] at hi; omega
    have hj0 : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst hi0
    subst hj0
    rfl
  | n + 1, i, j, hi, hj => by
    have hp : 0 < 2 ^ n := Nat.two_pow_pos n
    have ha : i % 2 ^ n < 2 ^ n := Nat.mod_lt _ hp
    have hb : j % 2 ^ n < 2 ^ n := Nat.mod_lt _ hp
    have hxd : (i ^^^ j) / 2 ^ n = i / 2 ^ n ^^^ j / 2 ^ n := Nat.xor_div_two_pow
    have hxm : (i ^^^ j) % 2 ^ n = i % 2 ^ n ^^^ j % 2 ^ n := Nat.xor_mod_two_pow
    have IH := unitZ_mul n (i % 2 ^ n) (j % 2 ^ n) ha hb
    have IH' := unitZ_mul n (j % 2 ^ n) (i % 2 ^ n) hb ha
    obtain ⟨hr, hl⟩ := cdz_mul_smul n
    rcases cdz_div_cases n i hi with hi' | hi' <;> rcases cdz_div_cases n j hj with hj' | hj'
    · -- e_i and e_j in the first half: (a, 0)(b, 0) = (ab, 0)
      have hx : (i ^^^ j) / 2 ^ n = 0 := by simp only [hxd, hi', hj', Nat.zero_xor]
      rw [cdz_unit_lo n i hi', cdz_unit_lo n j hj', cdz_unit_lo n (i ^^^ j) hx, cdz_mul_lo_lo, IH,
        cdz_smul_mk, cdz_smul_z, cdz_epsN_lo_lo n i j hi' hj', hxm]
    · -- e_i in the first half, e_j in the second: (a, 0)(0, b) = (0, ba)
      have hx : (i ^^^ j) / 2 ^ n = 1 := by simp only [hxd, hi', hj', Nat.zero_xor]
      rw [cdz_unit_lo n i hi', cdz_unit_hi n j hj', cdz_unit_hi n (i ^^^ j) hx, cdz_mul_lo_hi, IH',
        cdz_smul_mk, cdz_smul_z, cdz_epsN_lo_hi n i j hi' hj', hxm, Nat.xor_comm (j % 2 ^ n) (i % 2 ^ n)]
    · -- e_i in the second half, e_j in the first: (0, a)(b, 0) = (0, a b̄)
      have hx : (i ^^^ j) / 2 ^ n = 1 := by simp only [hxd, hi', hj', Nat.xor_zero]
      rw [cdz_unit_hi n i hi', cdz_unit_lo n j hj', cdz_unit_hi n (i ^^^ j) hx, cdz_mul_hi_lo,
        cdz_st_unit n (j % 2 ^ n) hb, hr, IH, cdz_smul_smul, cdz_smul_mk, cdz_smul_z,
        cdz_epsN_hi_lo n i j hi' hj', hxm,
        Int.mul_comm (if j % 2 ^ n = 0 then (1 : ℤ) else -1) (epsN (i % 2 ^ n) (j % 2 ^ n) n)]
    · -- both in the second half: (0, a)(0, b) = (−b̄ a, 0)
      have hx : (i ^^^ j) / 2 ^ n = 0 := by simp only [hxd, hi', hj', Nat.xor_self]
      rw [cdz_unit_hi n i hi', cdz_unit_hi n j hj', cdz_unit_lo n (i ^^^ j) hx, cdz_mul_hi_hi,
        cdz_st_unit n (j % 2 ^ n) hb, hl, IH', cdz_smul_smul, cdz_neg_eq_smul, cdz_smul_smul, cdz_smul_mk,
        cdz_smul_z, cdz_epsN_hi_hi n i j hi' hj', hxm, Nat.xor_comm (j % 2 ^ n) (i % 2 ^ n),
        cdz_sign_flip (j % 2 ^ n = 0) (epsN (j % 2 ^ n) (i % 2 ^ n) n)]

/-- the sedenion rung of `unitZ_mul`: all 256 products of basis units of ℤ doubled four times are the cocycle's. -/
theorem sedenion_units_mul (i j : ℕ) (hi : i < 16) (hj : j < 16) :
    (cdzBase 4).mul (unitZ 4 i) (unitZ 4 j) = smulZ 4 (epsN i j 4) (unitZ 4 (i ^^^ j)) :=
  unitZ_mul 4 i j hi hj

/-- non-vacuity, computed from `dmul` alone (no `epsN` enters): at the octonion rung `e₁e₂ = +e₃` and `e₂e₁ = −e₃`;
in the sedenions `e₅e₅ = −1` and `e₉e₆ = +e₁₅`. Each sign is forced: the same statement with the other sign in any
slot is false. -/
theorem unitZ_mul_values :
    coordZ 3 ((cdzBase 3).mul (unitZ 3 1) (unitZ 3 2)) 3 = 1 ∧
      coordZ 3 ((cdzBase 3).mul (unitZ 3 2) (unitZ 3 1)) 3 = -1 ∧
      coordZ 4 ((cdzBase 4).mul (unitZ 4 5) (unitZ 4 5)) 0 = -1 ∧
      coordZ 4 ((cdzBase 4).mul (unitZ 4 9) (unitZ 4 6)) 15 = 1 := by
  decide +kernel

end Realization.Tenet.Tower

#print axioms Realization.Tenet.Tower.propagate
#print axioms Realization.Tenet.Tower.cd_hasZD
#print axioms Realization.Tenet.Tower.unitZ_mul
