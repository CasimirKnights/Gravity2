import Realization.Tenet.OctonionMachineLaw

/-!
# SphereTear — the doubled sphere tears by the associator, and the tear is the octonion machine's break

(2026-12-17; log target T185, lines 29839 and 29868.)  Three steps, each on every rung.

1. THE SPHERE LAW (`sphere_law`).  For the doubling `(a,b)(c,d) = (ac − d̄b, da + bc̄)` over any rung `S` (a bilinear
   product with a conjugation and an inner product), the amount by which the product fails to keep length is the sum of
   the same amounts one rung down and of `2⟨d, (bc̄)ā − b(c̄ā)⟩`.  So where the rung below keeps length, the doubled rung
   keeps it if and only if the rung below is associative (`closes_iff_associative`); the octonions do
   (`octonion_sphere_closes`) and the sedenions miss by exactly the octonions' associator (`sedenion_tear`).
2. THE TEAR IS THE BREAK (`torn_len`).  On the units the same algebra has the machine's sign table (`unit_mul`), and
   `(e_w + e_v)(e_u + s·e_(w⊕v⊕u))` misses by exactly `−2s·O(w,v,u)`, `O` the machine's break.  Its other faces:
   `torn_iff_zero_divisor`, `torn_iff_associates`, `torn_iff_commutes`, `torn_iff_closed_above`.
3. ONE SPHERE CLOSES (`one_sphere_closes`).  Of the eight lifts of a plane to the next rung exactly one keeps the length
   of every product of its real elements, and the functional that lifts it is the plane's own break; every other lift
   contains two elements, neither zero, whose product is zero (`other_lifts_divide_zero`).

That the double of a composition algebra is one exactly when the algebra is associative is classical; what is joined here
is the size of the failure, its equality with the break, and the count of one in eight on every rung.
-/

namespace Realization.Tenet.SphereTear

open Realization.Tenet.ZeroDivisorCount Realization.Tenet.OctonionMachineLaw

/-! ## Rungs: a product, a conjugation, an inner product -/

/-- what a rung is, for the sphere law: a bilinear product, a conjugation that turns products round, and a
non-degenerate symmetric inner product for which right multiplication by `y` has the adjoint right multiplication by
`ȳ`. -/
structure Rung (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] where
  mul : A →ₗ[R] A →ₗ[R] A
  st : A →ₗ[R] A
  ip : A →ₗ[R] A →ₗ[R] R
  st_st : ∀ x, st (st x) = x
  st_mul : ∀ x y, st (mul x y) = mul (st y) (st x)
  ip_comm : ∀ x y, ip x y = ip y x
  ip_st : ∀ x y, ip (st x) (st y) = ip x y
  adj : ∀ x y z, ip (mul x y) z = ip x (mul z (st y))
  nondeg : ∀ y, (∀ d, ip d y = 0) → y = 0

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

namespace Rung

/-- left multiplication by `x` has the adjoint left multiplication by `x̄`. -/
theorem adj_left (S : Rung R A) (x y z : A) : S.ip (S.mul x y) z = S.ip y (S.mul (S.st x) z) := by
  rw [← S.ip_st, S.st_mul, S.adj, ← S.ip_st y, S.st_mul, S.st_st]

/-- the squared length. -/
def len (S : Rung R A) (x : A) : R := S.ip x x

/-- THE TEAR of a product: the amount by which `|qx|²` differs from `|q|²|x|²`. -/
def tear (S : Rung R A) (q x : A) : R := S.len (S.mul q x) - S.len q * S.len x

/-- the associator. -/
def assoc (S : Rung R A) (x y z : A) : A := S.mul (S.mul x y) z - S.mul x (S.mul y z)

theorem len_st (S : Rung R A) (x : A) : S.len (S.st x) = S.len x := S.ip_st x x

/-- THE DOUBLING: `(a,b)(c,d) = (ac − d̄b, da + bc̄)`, `conj (a,b) = (ā, −b)`. -/
def double (S : Rung R A) : Rung R (A × A) where
  mul := LinearMap.mk₂ R
    (fun p q => (S.mul p.1 q.1 - S.mul (S.st q.2) p.2, S.mul q.2 p.1 + S.mul p.2 (S.st q.1)))
    (by intro p p' q; refine Prod.ext ?_ ?_ <;> simp <;> abel)
    (by intro r p q; refine Prod.ext ?_ ?_ <;> simp [smul_sub])
    (by intro p q q'; refine Prod.ext ?_ ?_ <;> simp <;> abel)
    (by intro r p q; refine Prod.ext ?_ ?_ <;> simp [smul_sub])
  st :=
    { toFun := fun p => (S.st p.1, -p.2)
      map_add' := by intro p q; refine Prod.ext ?_ ?_ <;> simp <;> abel
      map_smul' := by intro r p; refine Prod.ext ?_ ?_ <;> simp }
  ip := LinearMap.mk₂ R (fun p q => S.ip p.1 q.1 + S.ip p.2 q.2)
    (by intro p p' q; simp; ring)
    (by intro r p q; simp; ring)
    (by intro p q q'; simp; ring)
    (by intro r p q; simp; ring)
  st_st := by intro p; refine Prod.ext ?_ ?_ <;> simp [S.st_st]
  st_mul := by
    intro p q
    refine Prod.ext ?_ ?_
    · simp [S.st_mul, S.st_st]
    · simp [S.st_st] <;> abel
  ip_comm := by intro p q; simp [S.ip_comm p.1 q.1, S.ip_comm p.2 q.2]
  ip_st := by intro p q; simp [S.ip_st]
  adj := by
    intro p q z
    have h1 := S.adj p.1 q.1 z.1
    have h2 : S.ip (S.mul (S.st q.2) p.2) z.1 = S.ip p.2 (S.mul q.2 z.1) := by rw [S.adj_left, S.st_st]
    have h3 : S.ip (S.mul q.2 p.1) z.2 = S.ip p.1 (S.mul (S.st q.2) z.2) := S.adj_left _ _ _
    have h4 : S.ip (S.mul p.2 (S.st q.1)) z.2 = S.ip p.2 (S.mul z.2 q.1) := by rw [S.adj, S.st_st]
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, map_neg, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.neg_apply, S.st_st, h1, h2, h3, h4]
    ring
  nondeg := by
    intro y h
    refine Prod.ext (S.nondeg _ fun d => ?_) (S.nondeg _ fun d => ?_)
    · simpa using h (d, 0)
    · simpa using h (0, d)

theorem double_mul (S : Rung R A) (a b c d : A) :
    S.double.mul (a, b) (c, d) = (S.mul a c - S.mul (S.st d) b, S.mul d a + S.mul b (S.st c)) := rfl

theorem double_st (S : Rung R A) (a b : A) : S.double.st (a, b) = (S.st a, -b) := rfl

theorem double_ip (S : Rung R A) (a b c d : A) : S.double.ip (a, b) (c, d) = S.ip a c + S.ip b d := rfl

theorem double_len (S : Rung R A) (a b : A) : S.double.len (a, b) = S.len a + S.len b := rfl

/-- THE SPHERE LAW: the doubled rung misses by what the rung below misses, four times over, and by its associator. -/
theorem sphere_law (S : Rung R A) (a b c d : A) :
    S.double.tear (a, b) (c, d) =
      S.tear a c + S.tear (S.st d) b + S.tear d a + S.tear b (S.st c) + 2 * S.ip d (S.assoc b (S.st c) (S.st a)) := by
  have k1 : S.ip (S.mul d a) (S.mul b (S.st c)) = S.ip d (S.mul (S.mul b (S.st c)) (S.st a)) := S.adj _ _ _
  have k2 : S.ip (S.mul a c) (S.mul (S.st d) b) = S.ip d (S.mul b (S.mul (S.st c) (S.st a))) := by
    rw [S.ip_comm, S.adj, ← S.ip_st, S.st_st, S.st_mul, S.st_st, S.st_mul]
  have l1 : S.len (S.mul a c - S.mul (S.st d) b) =
      S.len (S.mul a c) + S.len (S.mul (S.st d) b) - 2 * S.ip (S.mul a c) (S.mul (S.st d) b) := by
    simp only [len, map_sub, LinearMap.sub_apply]
    rw [S.ip_comm (S.mul (S.st d) b) (S.mul a c)]
    ring
  have l2 : S.len (S.mul d a + S.mul b (S.st c)) =
      S.len (S.mul d a) + S.len (S.mul b (S.st c)) + 2 * S.ip (S.mul d a) (S.mul b (S.st c)) := by
    simp only [len, map_add, LinearMap.add_apply]
    rw [S.ip_comm (S.mul b (S.st c)) (S.mul d a)]
    ring
  unfold tear assoc
  rw [double_mul, double_len, double_len, double_len, l1, l2, k1, k2, S.len_st, S.len_st, map_sub]
  ring

/-- WHERE THE SPHERE BELOW CLOSES, THE DOUBLED SPHERE CLOSES IF AND ONLY IF THE ALGEBRA BELOW IS ASSOCIATIVE. -/
theorem closes_iff_associative (S : Rung R A) (two : ∀ r : R, 2 * r = 0 → r = 0) (h : ∀ q x, S.tear q x = 0) :
    (∀ q x, S.double.tear q x = 0) ↔ ∀ x y z, S.assoc x y z = 0 := by
  constructor
  · intro k x y z
    refine S.nondeg _ fun d => two _ ?_
    have e := k (S.st z, x) (S.st y, d)
    rw [S.sphere_law, h, h, h, h, S.st_st, S.st_st] at e
    simpa using e
  · rintro k ⟨a, b⟩ ⟨c, d⟩
    rw [S.sphere_law, h, h, h, h, k]
    simp

/-- the double of a commutative associative rung is associative. -/
theorem double_assoc (S : Rung R A) (comm : ∀ x y, S.mul x y = S.mul y x)
    (as : ∀ x y z, S.mul (S.mul x y) z = S.mul x (S.mul y z)) : ∀ p q r, S.double.assoc p q r = 0 := by
  have lc : ∀ x y z, S.mul x (S.mul y z) = S.mul y (S.mul x z) := by
    intro x y z
    rw [← as, comm x y, as]
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
  unfold assoc
  rw [double_mul, double_mul, double_mul, double_mul]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, S.st_mul, S.st_st, as, comm, lc] <;> abel

end Rung

/-! ## The tower, from a ring, by doubling alone -/

/-- the carrier of rung `n`: pairs of pairs of … of elements of `R`. -/
def Alg (R : Type) : ℕ → Type
  | 0 => R
  | n + 1 => Alg R n × Alg R n

instance algGroup (R : Type) [CommRing R] : ∀ n, AddCommGroup (Alg R n)
  | 0 => inferInstanceAs (AddCommGroup R)
  | n + 1 => @Prod.instAddCommGroup _ _ (algGroup R n) (algGroup R n)

instance algModule (R : Type) [CommRing R] : ∀ n, Module R (Alg R n)
  | 0 => inferInstanceAs (Module R R)
  | n + 1 => @Prod.instModule R _ _ _ _ _ (algModule R n) (algModule R n)

/-- rung 0: the ring itself. -/
def base (R : Type) [CommRing R] : Rung R R where
  mul := LinearMap.mul R R
  st := LinearMap.id
  ip := LinearMap.mul R R
  st_st _ := rfl
  st_mul x y := mul_comm x y
  ip_comm x y := mul_comm x y
  ip_st _ _ := rfl
  adj x y z := by show x * y * z = x * (z * y); ring
  nondeg y h := by simpa using h 1

/-- the tower. -/
def tower (R : Type) [CommRing R] : ∀ n, Rung R (Alg R n)
  | 0 => base R
  | n + 1 => (tower R n).double

theorem tower_succ (R : Type) [CommRing R] (n : ℕ) : tower R (n + 1) = (tower R n).double := rfl

/-- the sphere law on the tower, every rung, every element. -/
theorem tower_sphere_law (R : Type) [CommRing R] (n : ℕ) (a b c d : Alg R n) :
    (tower R (n + 1)).tear (a, b) (c, d) =
      (tower R n).tear a c + (tower R n).tear ((tower R n).st d) b + (tower R n).tear d a +
        (tower R n).tear b ((tower R n).st c) +
        2 * (tower R n).ip d ((tower R n).assoc b ((tower R n).st c) ((tower R n).st a)) :=
  (tower R n).sphere_law a b c d

theorem two_cancel : ∀ r : ℝ, 2 * r = 0 → r = 0 := fun r h => by linarith

theorem real_closes : ∀ q x : Alg ℝ 0, (tower ℝ 0).tear q x = 0 := by
  have h : ∀ q x : ℝ, (q * x) * (q * x) - (q * q) * (x * x) = 0 := by intro q x; ring
  exact fun q x => h q x

theorem comm_0 : ∀ x y : Alg ℝ 0, (tower ℝ 0).mul x y = (tower ℝ 0).mul y x := by
  have h : ∀ x y : ℝ, x * y = y * x := mul_comm
  exact fun x y => h x y

theorem mul_assoc_0 : ∀ x y z : Alg ℝ 0,
    (tower ℝ 0).mul ((tower ℝ 0).mul x y) z = (tower ℝ 0).mul x ((tower ℝ 0).mul y z) := by
  have h : ∀ x y z : ℝ, x * y * z = x * (y * z) := mul_assoc
  exact fun x y z => h x y z

theorem assoc_0 : ∀ x y z : Alg ℝ 0, (tower ℝ 0).assoc x y z = 0 := fun x y z => sub_eq_zero.mpr (mul_assoc_0 x y z)

theorem assoc_1 : ∀ x y z : Alg ℝ 1, (tower ℝ 1).assoc x y z = 0 := (tower ℝ 0).double_assoc comm_0 mul_assoc_0

theorem comm_1 : ∀ x y : Alg ℝ 1, (tower ℝ 1).mul x y = (tower ℝ 1).mul y x := by
  have h1 : ∀ a b c d : ℝ, a * c - d * b = c * a - b * d := by intro a b c d; ring
  have h2 : ∀ a b c d : ℝ, d * a + b * c = b * c + d * a := by intro a b c d; ring
  rintro ⟨a, b⟩ ⟨c, d⟩
  exact Prod.ext (h1 a b c d) (h2 a b c d)

theorem assoc_2 : ∀ x y z : Alg ℝ 2, (tower ℝ 2).assoc x y z = 0 :=
  (tower ℝ 1).double_assoc comm_1 fun x y z => sub_eq_zero.mp (assoc_1 x y z)

theorem complex_sphere_closes : ∀ q x : Alg ℝ 1, (tower ℝ 1).tear q x = 0 :=
  ((tower ℝ 0).closes_iff_associative two_cancel real_closes).mpr assoc_0

theorem quaternion_sphere_closes : ∀ q x : Alg ℝ 2, (tower ℝ 2).tear q x = 0 :=
  ((tower ℝ 1).closes_iff_associative two_cancel complex_sphere_closes).mpr assoc_1

/-- the seven-sphere closes. -/
theorem octonion_sphere_closes : ∀ q x : Alg ℝ 3, (tower ℝ 3).tear q x = 0 :=
  ((tower ℝ 2).closes_iff_associative two_cancel quaternion_sphere_closes).mpr assoc_2

/-- THE SEDENIONS' SPHERE TEARS BY EXACTLY THE OCTONIONS' ASSOCIATOR. -/
theorem sedenion_tear (a b c d : Alg ℝ 3) :
    (tower ℝ 4).tear (a, b) (c, d) =
      2 * (tower ℝ 3).ip d ((tower ℝ 3).assoc b ((tower ℝ 3).st c) ((tower ℝ 3).st a)) := by
  rw [tower_sphere_law, octonion_sphere_closes, octonion_sphere_closes, octonion_sphere_closes, octonion_sphere_closes]
  simp

/-! ## The units, and the machine's sign table -/

/-- the element of rung `n+1` with halves `a` and `b`. -/
def pr {n : ℕ} (a b : Alg R n) : Alg R (n + 1) := (a, b)

theorem pr_mul {n : ℕ} (a b c d : Alg R n) :
    (tower R (n + 1)).mul (pr a b) (pr c d) =
      pr ((tower R n).mul a c - (tower R n).mul ((tower R n).st d) b)
        ((tower R n).mul d a + (tower R n).mul b ((tower R n).st c)) := rfl

theorem pr_st {n : ℕ} (a b : Alg R n) : (tower R (n + 1)).st (pr a b) = pr ((tower R n).st a) (-b) := rfl

theorem pr_ip {n : ℕ} (a b c d : Alg R n) :
    (tower R (n + 1)).ip (pr a b) (pr c d) = (tower R n).ip a c + (tower R n).ip b d := rfl

theorem pr_smul {n : ℕ} (r : R) (a b : Alg R n) : r • pr a b = pr (r • a) (r • b) := rfl

/-- the unit `e_i` of rung `n`. -/
def unit (R : Type) [CommRing R] : ∀ n, ℕ → Alg R n
  | 0, _ => (1 : R)
  | n + 1, i => if i < 2 ^ n then pr (unit R n i) 0 else pr 0 (unit R n (i - 2 ^ n))

theorem unit_lo (n i : ℕ) (hi : i < 2 ^ n) : unit R (n + 1) i = pr (unit R n i) 0 := if_pos hi

theorem unit_hi (n i : ℕ) : unit R (n + 1) (i + 2 ^ n) = pr 0 (unit R n i) := by
  have h : ¬ i + 2 ^ n < 2 ^ n := by omega
  have e : unit R (n + 1) (i + 2 ^ n) = pr 0 (unit R n (i + 2 ^ n - 2 ^ n)) := if_neg h
  rw [e, Nat.add_sub_cancel]

/-- an index of rung `n+1` is an index of rung `n`, with or without the new bit. -/
theorem lo_or_hi (n i : ℕ) (hi : i < 2 ^ (n + 1)) : i < 2 ^ n ∨ ∃ j, j < 2 ^ n ∧ i = j + 2 ^ n := by
  rcases Nat.lt_or_ge i (2 ^ n) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨i - 2 ^ n, by rw [Nat.pow_succ] at hi; omega, by omega⟩

theorem one_smul_zero (x : Alg R 0) : (tower R 0).st x = (1 : R) • x := (one_smul R x).symm

theorem st_unit : ∀ (n i : ℕ), i < 2 ^ n →
    (tower R n).st (unit R n i) = (if i = 0 then (1 : R) else -1) • unit R n i
  | 0, i, hi => by
    have : i = 0 := by simpa using hi
    rw [if_pos this]
    exact one_smul_zero _
  | n + 1, i, hi => by
    rcases lo_or_hi n i hi with h | ⟨j, hj, rfl⟩
    · rw [unit_lo n i h, pr_st, st_unit n i h, pr_smul, neg_zero, smul_zero]
    · have h0 : ¬ j + 2 ^ n = 0 := by have := two_pow_pos' n; omega
      rw [unit_hi n j, pr_st, if_neg h0, pr_smul, map_zero, smul_zero, neg_one_smul]

/-- THE SAME ALGEBRA: the units of the tower multiply by the machine's sign table, on every rung. -/
theorem unit_mul : ∀ (n i j : ℕ), i < 2 ^ n → j < 2 ^ n →
    (tower R n).mul (unit R n i) (unit R n j) = ((eps i j n : ℤ) : R) • unit R n (i ^^^ j)
  | 0, i, j, _, _ => by
    have h : (1 : R) * 1 = ((1 : ℤ) : R) * 1 := by simp
    exact h
  | n + 1, i, j, hi, hj => by
    rcases lo_or_hi n i hi with h | ⟨i, h, rfl⟩ <;> rcases lo_or_hi n j hj with k | ⟨j, k, rfl⟩
    · rw [unit_lo n i h, unit_lo n j k, unit_lo n _ (xor_lt h k), pr_mul, unit_mul n i j h k, eps_lo_lo n i j h k,
        pr_smul]
      simp
    · rw [xor_lo_hi_eq n i j h k, unit_lo n i h, unit_hi n j, unit_hi n (i ^^^ j), pr_mul, unit_mul n j i k h,
        eps_lo_hi n i j h k, Nat.xor_comm j i, pr_smul]
      simp
    · rw [xor_hi_lo_eq n i j h k, unit_hi n i, unit_lo n j k, unit_hi n (i ^^^ j), pr_mul, st_unit n j k,
        eps_hi_lo n i j h k, map_smul, unit_mul n i j h k, pr_smul]
      split_ifs <;> simp
    · rw [xor_hi_hi_eq n i j h k, unit_hi n i, unit_hi n j, unit_lo n _ (xor_lt h k), pr_mul, st_unit n j k,
        eps_hi_hi n i j h k, map_smul, LinearMap.smul_apply, unit_mul n j i k h, Nat.xor_comm j i, pr_smul]
      split_ifs <;> simp

/-- the units are orthonormal. -/
theorem ip_unit : ∀ (n i j : ℕ), i < 2 ^ n → j < 2 ^ n →
    (tower R n).ip (unit R n i) (unit R n j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by
    have : i = j := by simp at hi hj; omega
    rw [if_pos this]
    have h : (1 : R) * 1 = 1 := one_mul 1
    exact h
  | n + 1, i, j, hi, hj => by
    have hp := two_pow_pos' n
    rcases lo_or_hi n i hi with h | ⟨i, h, rfl⟩ <;> rcases lo_or_hi n j hj with k | ⟨j, k, rfl⟩
    · rw [unit_lo n i h, unit_lo n j k, pr_ip, ip_unit n i j h k]
      simp
    · have ne : ¬ i = j + 2 ^ n := by omega
      rw [unit_lo n i h, unit_hi n j, pr_ip, if_neg ne]
      simp
    · have ne : ¬ i + 2 ^ n = j := by omega
      rw [unit_hi n i, unit_lo n j k, pr_ip, if_neg ne]
      simp
    · rw [unit_hi n i, unit_hi n j, pr_ip, ip_unit n i j h k]
      simp

/-! ## The tear is the break -/

/-- the two-term product, gathered: `(e_w + e_v)(e_u + s·e_t)` with `t = w⊕v⊕u` has one part along `e_(w⊕u)` and one
along `e_(v⊕u)`. -/
theorem pair_product (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v)
    (s : R) :
    (tower R n).mul (unit R n w + unit R n v) (unit R n u + s • unit R n (w ^^^ v ^^^ u)) =
      (((eps w u n : ℤ) : R) - s * ((eps v (w ^^^ u) n : ℤ) : R)) • unit R n (w ^^^ u) +
        (((eps v u n : ℤ) : R) - s * ((eps w (v ^^^ u) n : ℤ) : R)) • unit R n (v ^^^ u) := by
  have hwu := xor_lt hw hu
  have hvu := xor_lt hv hu
  have ht := xor_lt (xor_lt hw hv) hu
  have t1 : (w ^^^ u) ^^^ v = w ^^^ v ^^^ u := by rw [Nat.xor_assoc, Nat.xor_comm u v, ← Nat.xor_assoc]
  have t2 : (v ^^^ u) ^^^ w = w ^^^ v ^^^ u := by rw [Nat.xor_comm, ← Nat.xor_assoc]
  have e1 : eps v (w ^^^ v ^^^ u) n = -eps v (w ^^^ u) n := by
    have a := eps_left_alt n v (w ^^^ u) hv0 hv hwu
    rw [t1] at a
    rcases eps_pm n v (w ^^^ u) with p | p <;> rw [p] at a ⊢ <;> linarith
  have e2 : eps w (w ^^^ v ^^^ u) n = -eps w (v ^^^ u) n := by
    have a := eps_left_alt n w (v ^^^ u) hw0 hw hvu
    rw [t2] at a
    rcases eps_pm n w (v ^^^ u) with p | p <;> rw [p] at a ⊢ <;> linarith
  have x1 : v ^^^ (w ^^^ v ^^^ u) = w ^^^ u := by
    rw [← t1, Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have x2 : w ^^^ (w ^^^ v ^^^ u) = v ^^^ u := by
    rw [← t2, Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  simp only [map_add, LinearMap.add_apply, map_smul]
  rw [unit_mul n w u hw hu, unit_mul n w _ hw ht, unit_mul n v u hv hu, unit_mul n v _ hv ht, e1, e2, x1, x2]
  push_cast
  module

/-- the squared length of `x·e_i + y·e_j`. -/
theorem len_two (n i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : i ≠ j) (x y : R) :
    (tower R n).len (x • unit R n i + y • unit R n j) = x * x + y * y := by
  unfold Rung.len
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ip_unit n i i hi hi, ip_unit n j j hj hj,
    ip_unit n i j hi hj, ip_unit n j i hj hi, if_neg hij, if_neg (Ne.symm hij), if_true, smul_eq_mul]
  ring

/-- THE TEAR IS THE BREAK: `(e_w + e_v)(e_u + s·e_(w⊕v⊕u))`, `s = ±1`, misses its length by exactly `−2s·O(w,v,u)`. -/
theorem torn_len (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v)
    (hwv : w ≠ v) (s : R) (hs : s * s = 1) :
    (tower R n).tear (unit R n w + unit R n v) (unit R n u + s • unit R n (w ^^^ v ^^^ u)) =
      -2 * s * ((O n w v u : ℤ) : R) := by
  have ne1 : w ^^^ u ≠ v ^^^ u := fun e => hwv (by
    have e' := congrArg (· ^^^ u) e
    simpa [Nat.xor_assoc] using e')
  have ne2 : u ≠ w ^^^ v ^^^ u := by
    intro e
    have k : w ^^^ v = 0 := by
      have e' := congrArg (· ^^^ u) e
      simpa [Nat.xor_assoc] using e'.symm
    exact hwv (Nat.xor_eq_zero_iff.mp k)
  have sq : ∀ i j, ((eps i j n : ℤ) : R) * ((eps i j n : ℤ) : R) = 1 := by
    intro i j
    rcases eps_pm n i j with p | p <;> rw [p] <;> simp
  have l1 : (tower R n).len (unit R n w + unit R n v) = 2 := by
    have := len_two (R := R) n w v hw hv hwv 1 1
    simp only [one_smul] at this
    rw [this]; ring
  have l2 : (tower R n).len (unit R n u + s • unit R n (w ^^^ v ^^^ u)) = 2 := by
    have := len_two (R := R) n u _ hu (xor_lt (xor_lt hw hv) hu) ne2 1 s
    simp only [one_smul] at this
    rw [this, hs]; ring
  unfold Rung.tear
  rw [pair_product n w v u hw hv hu hw0 hv0 s, len_two n _ _ (xor_lt hw hu) (xor_lt hv hu) ne1, l1, l2]
  unfold O
  push_cast
  linear_combination (sq w u) + (sq v u) + (s * s) * (sq v (w ^^^ u)) + (s * s) * (sq w (v ^^^ u)) + 2 * hs

/-- four signs: two products do not cancel exactly when they agree. -/
theorem four_signs {a b c d : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) : a * b + c * d ≠ 0 ↔ a * b = c * d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    decide

theorem O_ne_zero_iff (n w v u : ℕ) :
    O n w v u ≠ 0 ↔ eps v u n * eps w (v ^^^ u) n = eps w u n * eps v (w ^^^ u) n :=
  four_signs (eps_pm n v u) (eps_pm n w (v ^^^ u)) (eps_pm n w u) (eps_pm n v (w ^^^ u))

/-- on independent units the break takes only the values −2, 0, 2. -/
theorem O_values (n w v u : ℕ) : O n w v u = 0 ∨ O n w v u = 2 ∨ O n w v u = -2 := by
  unfold O
  rcases eps_pm n v u with a | a <;> rcases eps_pm n w (v ^^^ u) with b | b <;>
    rcases eps_pm n w u with c | c <;> rcases eps_pm n v (w ^^^ u) with d | d <;> rw [a, b, c, d] <;> norm_num

/-- FACE: torn exactly where `e_w + e_v` divides zero. -/
theorem torn_iff_zero_divisor (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) (hw0 : 0 < w)
    (hv0 : 0 < v) (hwv : w ≠ v) :
    O n w v u ≠ 0 ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (tower ℝ n).mul (unit ℝ n w + unit ℝ n v) (unit ℝ n u + s • unit ℝ n (w ^^^ v ^^^ u)) = 0 := by
  constructor
  · intro h
    have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → (O n w v u : ℝ) = 2 * s →
        (tower ℝ n).mul (unit ℝ n w + unit ℝ n v) (unit ℝ n u + s • unit ℝ n (w ^^^ v ^^^ u)) = 0 := by
      intro s hs hO
      have q : ((eps v u n : ℤ) : ℝ) * ((eps w (v ^^^ u) n : ℤ) : ℝ) +
          ((eps w u n : ℤ) : ℝ) * ((eps v (w ^^^ u) n : ℤ) : ℝ) = 2 * s := by
        rw [← hO]; unfold O; push_cast; ring
      rw [pair_product n w v u hw hv hu hw0 hv0 s]
      rcases eps_pm n v u with a | a <;> rcases eps_pm n w (v ^^^ u) with b | b <;>
        rcases eps_pm n w u with c | c <;> rcases eps_pm n v (w ^^^ u) with d | d <;>
        rw [a, b, c, d] at q ⊢ <;> rcases hs with rfl | rfl <;>
        first
          | (exfalso; norm_num at q; done)
          | (norm_num; done)
    rcases O_values n w v u with k | k | k
    · exact absurd k h
    · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by rw [k]; norm_num)⟩
    · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by rw [k]; norm_num)⟩
  · rintro ⟨s, hs, hz⟩ h
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have t := torn_len (R := ℝ) n w v u hw hv hu hw0 hv0 hwv s hs2
    have l1 : (tower ℝ n).len (unit ℝ n w + unit ℝ n v) = 2 := by
      have := len_two (R := ℝ) n w v hw hv hwv 1 1
      simp only [one_smul] at this
      rw [this]; ring
    have ne2 : u ≠ w ^^^ v ^^^ u := by
      intro e
      have k : w ^^^ v = 0 := by
        have e' := congrArg (· ^^^ u) e
        simpa [Nat.xor_assoc] using e'.symm
      exact hwv (Nat.xor_eq_zero_iff.mp k)
    have l2 : (tower ℝ n).len (unit ℝ n u + s • unit ℝ n (w ^^^ v ^^^ u)) = 2 := by
      have := len_two (R := ℝ) n u _ hu (xor_lt (xor_lt hw hv) hu) ne2 1 s
      simp only [one_smul] at this
      rw [this, hs2]; ring
    unfold Rung.tear at t
    rw [hz, l1, l2, h] at t
    simp [Rung.len] at t

/-- two multiples of one unit agree only when their coefficients do. -/
theorem smul_unit_inj (n k : ℕ) (hk : k < 2 ^ n) (x y : ℤ)
    (h : ((x : ℤ) : ℝ) • unit ℝ n k = ((y : ℤ) : ℝ) • unit ℝ n k) : x = y := by
  have e := congrArg ((tower ℝ n).ip (unit ℝ n k)) h
  rw [map_smul, map_smul, ip_unit n k k hk hk] at e
  simpa using e

/-- FACE: torn exactly where the units `e_v, e_u, e_w` associate (three independent octonion units never do). -/
theorem torn_iff_associates (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) (hw0 : 0 < w)
    (hu0 : 0 < u) (hwu : w ≠ u) (hvu : v ≠ u) (hind : w ≠ v ^^^ u) :
    O n w v u ≠ 0 ↔ (tower ℝ n).assoc (unit ℝ n v) (unit ℝ n u) (unit ℝ n w) = 0 := by
  have hvu' := xor_lt hv hu
  have huw' := xor_lt hu hw
  have a1 : eps (v ^^^ u) w n = -eps w (v ^^^ u) n :=
    eps_anticomm n _ _ (xor_ne_zero_of_ne hvu) hw0 (Ne.symm hind) hvu' hw
  have a2 : eps u w n = -eps w u n := eps_anticomm n _ _ hu0 hw0 (Ne.symm hwu) hu hw
  have x1 : v ^^^ (u ^^^ w) = (v ^^^ u) ^^^ w := (Nat.xor_assoc v u w).symm
  have e : (tower ℝ n).assoc (unit ℝ n v) (unit ℝ n u) (unit ℝ n w) =
      ((-(eps v u n * eps w (v ^^^ u) n) : ℤ) : ℝ) • unit ℝ n ((v ^^^ u) ^^^ w) -
        ((-(eps w u n * eps v (w ^^^ u) n) : ℤ) : ℝ) • unit ℝ n ((v ^^^ u) ^^^ w) := by
    unfold Rung.assoc
    rw [unit_mul n v u hv hu, map_smul, LinearMap.smul_apply, unit_mul n _ w hvu' hw, unit_mul n u w hu hw, map_smul,
      unit_mul n v _ hv huw', a1, a2, x1, Nat.xor_comm u w, smul_smul, smul_smul]
    push_cast
    ring_nf
  rw [e, sub_eq_zero, O_ne_zero_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    exact neg_injective (smul_unit_inj n _ (xor_lt hvu' hw) _ _ h)

/-- FACE: torn exactly where multiplying by `e_w` and by `e_v` commute on `e_u`. -/
theorem torn_iff_commutes (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) :
    O n w v u ≠ 0 ↔ (tower ℝ n).mul (unit ℝ n w) ((tower ℝ n).mul (unit ℝ n v) (unit ℝ n u)) =
      (tower ℝ n).mul (unit ℝ n v) ((tower ℝ n).mul (unit ℝ n w) (unit ℝ n u)) := by
  have x1 : v ^^^ (w ^^^ u) = w ^^^ (v ^^^ u) := by rw [← Nat.xor_assoc, Nat.xor_comm v w, Nat.xor_assoc]
  have l : (tower ℝ n).mul (unit ℝ n w) ((tower ℝ n).mul (unit ℝ n v) (unit ℝ n u)) =
      ((eps v u n * eps w (v ^^^ u) n : ℤ) : ℝ) • unit ℝ n (w ^^^ (v ^^^ u)) := by
    rw [unit_mul n v u hv hu, map_smul, unit_mul n w _ hw (xor_lt hv hu), smul_smul]
    push_cast
    rfl
  have r : (tower ℝ n).mul (unit ℝ n v) ((tower ℝ n).mul (unit ℝ n w) (unit ℝ n u)) =
      ((eps w u n * eps v (w ^^^ u) n : ℤ) : ℝ) • unit ℝ n (w ^^^ (v ^^^ u)) := by
    rw [unit_mul n w u hw hu, map_smul, unit_mul n v _ hv (xor_lt hw hu), smul_smul, x1]
    push_cast
    rfl
  rw [l, r, O_ne_zero_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    exact smul_unit_inj n _ (xor_lt hw (xor_lt hv hu)) _ _ h

/-- FACE: torn exactly where, with the new unit added to `v` alone, the next rung is closed. -/
theorem torn_iff_closed_above (n w v u : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n) (hw0 : 0 < w)
    (hv0 : 0 < v) (hu0 : 0 < u) (hwv : w ≠ v) (hwu : w ≠ u) (hvu : v ≠ u) (hind : u ≠ w ^^^ v) :
    O n w v u ≠ 0 ↔ O (n + 1) w (v + 2 ^ n) u = 0 := by
  have l := law1 n w v u 0 1 0 hw hv hu hw0 hv0 hu0 hwv hwu hvu hind (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at l
  have z : ¬ ((0 : ℕ) = 1) := by norm_num
  constructor
  · intro h
    by_contra k
    exact z ((l.mp k).mp h)
  · intro h k
    exact absurd h (l.mpr ⟨fun a => absurd k a, fun a => absurd a z⟩)

/-! ## One sphere in eight closes -/

/-- the real element `Σ y_i e_(P_i)` of the plane `⟨a,b,c⟩`, `P_i` its eight points. -/
noncomputable def el (n a b c : ℕ) (y : Fin 8 → ℝ) : Alg ℝ n := ∑ i : Fin 8, y i • unit ℝ n (pt a b c i.1)

/-- the plane's sphere closes: every product of its real elements keeps its length. -/
def KeepsLength (n a b c : ℕ) : Prop := ∀ q x : Fin 8 → ℝ, (tower ℝ n).tear (el n a b c q) (el n a b c x) = 0

theorem xor_val (i j : Fin 8) : (i ^^^ j).1 = i.1 ^^^ j.1 := by revert i j; decide

theorem x8_cancel : ∀ i k : Fin 8, i ^^^ (i ^^^ k) = k := by decide

theorem x8_swap : ∀ i j k : Fin 8, i ^^^ (i ^^^ j ^^^ k) = j ^^^ k ∧ j ^^^ (i ^^^ j ^^^ k) = i ^^^ k := by decide

theorem x8_invol : ∀ i j k : Fin 8, i ^^^ j ^^^ (i ^^^ j ^^^ k) = k := by decide

theorem pt_xor8 (a b c : ℕ) (i j : Fin 8) : pt a b c (i ^^^ j).1 = pt a b c i.1 ^^^ pt a b c j.1 := by
  rw [xor_val, pt_xor a b c i.1 j.1 i.2 j.2]

/-- the length of an element of the plane. -/
theorem el_len {n a b c : ℕ} (h : Indep n a b c) (y : Fin 8 → ℝ) : (tower ℝ n).len (el n a b c y) = ∑ i, y i * y i := by
  have term : ∀ i j : Fin 8, (tower ℝ n).ip (y i • unit ℝ n (pt a b c i.1)) (y j • unit ℝ n (pt a b c j.1)) =
      if i = j then y i * y j else 0 := by
    intro i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [ip_unit n _ _ (pt_lt h i.1 i.2) (pt_lt h j.1 j.2)]
    by_cases e : i = j
    · subst e; simp
    · have ne : ¬ pt a b c i.1 = pt a b c j.1 := fun k => e (Fin.ext (pt_inj h i.1 j.1 i.2 j.2 k))
      rw [if_neg ne, if_neg e]; simp
  unfold Rung.len el
  simp only [map_sum, LinearMap.sum_apply, term]
  simp

/-- the product of two elements of the plane, gathered by the eight points. -/
theorem el_mul {n a b c : ℕ} (h : Indep n a b c) (q x : Fin 8 → ℝ) :
    (tower ℝ n).mul (el n a b c q) (el n a b c x) =
      el n a b c (fun k => ∑ i, q i * x (i ^^^ k) * ((eps (pt a b c i.1) (pt a b c (i ^^^ k).1) n : ℤ) : ℝ)) := by
  have e : ∀ i j : Fin 8, (tower ℝ n).mul (q i • unit ℝ n (pt a b c i.1)) (x j • unit ℝ n (pt a b c j.1)) =
      (q i * x j * ((eps (pt a b c i.1) (pt a b c j.1) n : ℤ) : ℝ)) • unit ℝ n (pt a b c (i ^^^ j).1) := by
    intro i j
    simp only [map_smul, LinearMap.smul_apply]
    rw [unit_mul n _ _ (pt_lt h i.1 i.2) (pt_lt h j.1 j.2), smul_smul, smul_smul, pt_xor8]
    congr 1
    ring
  have gather : (tower ℝ n).mul (el n a b c q) (el n a b c x) =
      ∑ i : Fin 8, ∑ j : Fin 8, (tower ℝ n).mul (q i • unit ℝ n (pt a b c i.1)) (x j • unit ℝ n (pt a b c j.1)) := by
    unfold el
    simp only [map_sum, LinearMap.sum_apply]
    first
      | rfl
      | exact Finset.sum_comm
  rw [gather]
  unfold el
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k i : Fin 8 =>
    (q i * x (i ^^^ k) * ((eps (pt a b c i.1) (pt a b c (i ^^^ k).1) n : ℤ) : ℝ)) • unit ℝ n (pt a b c k.1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  let σ : Equiv.Perm (Fin 8) := Function.Involutive.toPerm (fun k => i ^^^ k) (x8_cancel i)
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  show (tower ℝ n).mul (q i • unit ℝ n (pt a b c i.1)) (x (i ^^^ k) • unit ℝ n (pt a b c (i ^^^ k).1)) = _
  rw [e, x8_cancel]

/-- eight squares: a sign table whose crossed products cancel keeps length. -/
theorem eight_squares (S : Fin 8 → Fin 8 → ℝ) (one : ∀ i j, S i j * S i j = 1)
    (K : ∀ i j k, i ≠ j → S i (i ^^^ k) * S j (j ^^^ k) + S i (j ^^^ k) * S j (i ^^^ k) = 0) (q x : Fin 8 → ℝ) :
    ∑ k, (∑ i, q i * x (i ^^^ k) * S i (i ^^^ k)) * (∑ i, q i * x (i ^^^ k) * S i (i ^^^ k)) =
      (∑ i, q i * q i) * ∑ i, x i * x i := by
  conv_lhs => simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · let σ : Equiv.Perm (Fin 8) := Function.Involutive.toPerm (fun k => i ^^^ k) (x8_cancel i)
    rw [Finset.mul_sum, ← Equiv.sum_comp σ (fun k => q i * q i * (x k * x k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = q i * q i * (x (i ^^^ k) * x (i ^^^ k))
    linear_combination (q i * q i * x (i ^^^ k) * x (i ^^^ k)) * one i (i ^^^ k)
  · intro j _ hj
    let σ : Equiv.Perm (Fin 8) := Function.Involutive.toPerm (fun k => i ^^^ j ^^^ k) (x8_invol i j)
    have flip : ∑ k, q i * x (i ^^^ k) * S i (i ^^^ k) * (q j * x (j ^^^ k) * S j (j ^^^ k)) =
        -∑ k, q i * x (i ^^^ k) * S i (i ^^^ k) * (q j * x (j ^^^ k) * S j (j ^^^ k)) := by
      conv_lhs => rw [← Equiv.sum_comp σ]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      show q i * x (i ^^^ (i ^^^ j ^^^ k)) * S i (i ^^^ (i ^^^ j ^^^ k)) *
        (q j * x (j ^^^ (i ^^^ j ^^^ k)) * S j (j ^^^ (i ^^^ j ^^^ k))) = _
      rw [(x8_swap i j k).1, (x8_swap i j k).2]
      linear_combination (q i * q j * x (i ^^^ k) * x (j ^^^ k)) * K i j k (Ne.symm hj)
    linarith
  · intro k
    exact absurd (Finset.mem_univ i) k

/-- no break anywhere on the plane, dependent triples included. -/
theorem no_break {n a b c : ℕ} (h : Indep n a b c)
    (ho : ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su → O n (pt a b c sw) (pt a b c sv) (pt a b c su) = 0)
    (i j u : Fin 8) (hi : i.1 ≠ 0) (hj : j.1 ≠ 0) (hij : i ≠ j) :
    O n (pt a b c i.1) (pt a b c j.1) (pt a b c u.1) = 0 := by
  have hwl := pt_lt h i.1 i.2
  have hvl := pt_lt h j.1 j.2
  have hw0 := Nat.pos_of_ne_zero (pt_ne_zero h i.1 i.2 (Nat.pos_of_ne_zero hi))
  have hv0 := Nat.pos_of_ne_zero (pt_ne_zero h j.1 j.2 (Nat.pos_of_ne_zero hj))
  have hne : pt a b c i.1 ≠ pt a b c j.1 := fun e => hij (Fin.ext (pt_inj h i.1 j.1 i.2 j.2 e))
  by_cases c0 : u.1 = 0
  · rw [c0]; exact O_dep_zero n _ _ hwl hvl hw0 hv0 hne
  by_cases c1 : u.1 = i.1
  · rw [c1]; exact O_dep_w n _ _ hwl hvl hw0 hv0 hne
  by_cases c2 : u.1 = j.1
  · rw [c2]; exact O_dep_v n _ _ hwl hvl hw0 hv0 hne
  by_cases c3 : u.1 = i.1 ^^^ j.1
  · rw [c3, pt_xor a b c i.1 j.1 i.2 j.2]; exact O_dep_wv n _ _ hwl hvl hw0 hv0 hne
  exact ho i.1 i.2 j.1 j.2 u.1 u.2
    ⟨Nat.pos_of_ne_zero hi, Nat.pos_of_ne_zero hj, Nat.pos_of_ne_zero c0, fun e => hij (Fin.ext e), c1, c2, c3⟩

/-- where nothing breaks the crossed products cancel. -/
theorem crossed {n a b c : ℕ} (h : Indep n a b c)
    (ho : ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su → O n (pt a b c sw) (pt a b c sv) (pt a b c su) = 0)
    (i j k : Fin 8) (hij : i ≠ j) :
    eps (pt a b c i.1) (pt a b c (i ^^^ k).1) n * eps (pt a b c j.1) (pt a b c (j ^^^ k).1) n +
      eps (pt a b c i.1) (pt a b c (j ^^^ k).1) n * eps (pt a b c j.1) (pt a b c (i ^^^ k).1) n = 0 := by
  have lt : ∀ m : Fin 8, pt a b c m.1 < 2 ^ n := fun m => pt_lt h m.1 m.2
  have pos : ∀ m : Fin 8, m.1 ≠ 0 → 0 < pt a b c m.1 := fun m hm =>
    Nat.pos_of_ne_zero (pt_ne_zero h m.1 m.2 (Nat.pos_of_ne_zero hm))
  have alt : ∀ m r : Fin 8, m.1 ≠ 0 →
      eps (pt a b c m.1) (pt a b c r.1) n * eps (pt a b c m.1) (pt a b c (r ^^^ m).1) n = -1 := by
    intro m r hm
    rw [pt_xor8]
    exact eps_left_alt n _ _ (pos m hm) (lt m) (lt r)
  have zero : ∀ m r : Fin 8, m.1 = 0 → eps (pt a b c m.1) (pt a b c r.1) n = 1 := by
    intro m r hm
    rw [hm]
    exact eps_zero_left n _ (lt r)
  have c1 : ∀ i j k : Fin 8, (i ^^^ k) ^^^ j = i ^^^ j ^^^ k ∧ (j ^^^ k) ^^^ i = i ^^^ j ^^^ k ∧
      (j.1 = 0 → j ^^^ k = k) ∧ k ^^^ i = i ^^^ k := by decide
  by_cases hi : i.1 = 0
  · have hj : j.1 ≠ 0 := fun e => hij (Fin.ext (hi.trans e.symm))
    have q := alt j k hj
    rw [zero i _ hi, zero i _ hi, (c1 j i k).2.2.1 hi, one_mul, one_mul]
    rw [(c1 j i k).2.2.2] at q
    rcases eps_pm n (pt a b c j.1) (pt a b c k.1) with p | p <;> rw [p] at q ⊢ <;> linarith
  by_cases hj : j.1 = 0
  · have q := alt i k hi
    rw [zero j _ hj, zero j _ hj, (c1 i j k).2.2.1 hj, mul_one, mul_one]
    rw [(c1 i j k).2.2.2] at q
    rcases eps_pm n (pt a b c i.1) (pt a b c k.1) with p | p <;> rw [p] at q ⊢ <;> linarith
  have z := no_break h ho i j (i ^^^ j ^^^ k) hi hj hij
  have y1 := alt j (i ^^^ k) hj
  have y2 := alt i (j ^^^ k) hi
  rw [(c1 i j k).1] at y1
  rw [(c1 i j k).2.1] at y2
  unfold O at z
  rw [← pt_xor8, ← pt_xor8, (x8_swap i j k).1, (x8_swap i j k).2] at z
  rcases eps_pm n (pt a b c i.1) (pt a b c (i ^^^ k).1) with p1 | p1 <;>
    rcases eps_pm n (pt a b c j.1) (pt a b c (j ^^^ k).1) with p2 | p2 <;>
    rcases eps_pm n (pt a b c i.1) (pt a b c (j ^^^ k).1) with p3 | p3 <;>
    rcases eps_pm n (pt a b c j.1) (pt a b c (i ^^^ k).1) with p4 | p4 <;>
    rw [p1, p2] at z <;> rw [p4] at y1 <;> rw [p3] at y2 <;> rw [p1, p2, p3, p4] <;> linarith

/-- A PLANE'S SPHERE CLOSES EXACTLY WHEN THE MACHINE FINDS NO BREAK ON IT. -/
theorem keeps_length_iff {n a b c : ℕ} (h : Indep n a b c) :
    KeepsLength n a b c ↔
      ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su → O n (pt a b c sw) (pt a b c sv) (pt a b c su) = 0 := by
  constructor
  · intro k sw hsw sv hsv su hsu hg
    obtain ⟨gw, gv, gu, gwv, -, -, -⟩ := hg
    have single : ∀ i j : Fin 8, el n a b c (Pi.single i 1 + Pi.single j 1) =
        unit ℝ n (pt a b c i.1) + unit ℝ n (pt a b c j.1) := by
      intro i j
      unfold el
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hx : sw ^^^ sv ^^^ su < 8 := Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) hsw hsv) hsu
    have t := k (Pi.single ⟨sw, hsw⟩ 1 + Pi.single ⟨sv, hsv⟩ 1) (Pi.single ⟨su, hsu⟩ 1 + Pi.single ⟨_, hx⟩ 1)
    rw [single, single] at t
    have hne : pt a b c sw ≠ pt a b c sv := fun e => gwv (pt_inj h sw sv hsw hsv e)
    have r := torn_len (R := ℝ) n (pt a b c sw) (pt a b c sv) (pt a b c su) (pt_lt h sw hsw) (pt_lt h sv hsv)
      (pt_lt h su hsu) (Nat.pos_of_ne_zero (pt_ne_zero h sw hsw gw)) (Nat.pos_of_ne_zero (pt_ne_zero h sv hsv gv)) hne 1
      (by norm_num)
    rw [one_smul, ← pt_xor a b c sw sv hsw hsv, ← pt_xor a b c _ su (Nat.xor_lt_two_pow (n := 3) hsw hsv) hsu] at r
    rw [r] at t
    have : ((O n (pt a b c sw) (pt a b c sv) (pt a b c su) : ℤ) : ℝ) = 0 := by linarith
    exact_mod_cast this
  · intro ho q x
    unfold Rung.tear
    rw [el_mul h, el_len h, el_len h, el_len h]
    rw [eight_squares (fun i j => ((eps (pt a b c i.1) (pt a b c j.1) n : ℤ) : ℝ))]
    · ring
    · intro i j
      rcases eps_pm n (pt a b c i.1) (pt a b c j.1) with p | p <;> simp only [p] <;> norm_num
    · intro i j k hij
      exact_mod_cast crossed h ho i j k hij

/-- a lift of three independent units is three independent units. -/
theorem lift_indep {n a b c : ℕ} (h : Indep n a b c) (f1 f2 f3 : ℕ) (h1 : f1 < 2) (h2 : f2 < 2) (h3 : f3 < 2) :
    Indep (n + 1) (a + f1 * 2 ^ n) (b + f2 * 2 ^ n) (c + f3 * 2 ^ n) := by
  obtain ⟨ha, hb, hc, a0, b0, c0, hab, hac, hbc, hcab⟩ := h
  have hx := xor_lt ha hb
  have e := lift_xor n a b f1 f2 ha hb h1 h2
  have hs : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have hf : f1 ^^^ f2 < 2 := by interval_cases f1 <;> interval_cases f2 <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · interval_cases f1 <;> omega
  · interval_cases f2 <;> omega
  · interval_cases f3 <;> omega
  · omega
  · omega
  · omega
  · interval_cases f1 <;> interval_cases f2 <;> omega
  · interval_cases f1 <;> interval_cases f3 <;> omega
  · interval_cases f2 <;> interval_cases f3 <;> omega
  · rw [e]
    generalize f1 ^^^ f2 = r at hf
    generalize a ^^^ b = y at hx hcab
    interval_cases r <;> interval_cases f3 <;> omega

/-- the lift of the plane `⟨a,b,c⟩` by the functional `g`, as a sphere one rung up. -/
def LiftCloses (n a b c g : ℕ) : Prop :=
  KeepsLength (n + 1) (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n)

/-- ONE SPHERE IN EIGHT CLOSES, ON EVERY RUNG, AND THE REPAIR IS THE TEAR: of the eight lifts of a plane exactly one keeps
the length of every product of its real elements, and the functional that lifts it is the plane's own break. -/
theorem one_sphere_closes (n a b c : ℕ) (h : Indep n a b c) :
    ∃ f < 8, (∀ g < 8, LiftCloses n a b c g ↔ g = f) ∧
      (∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su →
        ((O n (pt a b c sw) (pt a b c sv) (pt a b c su) ≠ 0) ↔ par (sw &&& f) ≠ par (sv &&& f))) := by
  obtain ⟨f, hf, hm, hL⟩ := machine_all n a b c h
  refine ⟨f, hf, fun g hg => ?_, hL⟩
  have hi := lift_indep h (g % 2) (g / 2 % 2) (g / 4 % 2) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num))
  exact (keeps_length_iff hi).trans (hm g hg)

/-- every lift that does not close holds two elements, neither of them zero, whose product is zero. -/
theorem other_lifts_divide_zero (n a b c g : ℕ) (h : Indep n a b c) (hn : ¬ LiftCloses n a b c g) :
    ∃ p q : Alg ℝ (n + 1), p ≠ 0 ∧ q ≠ 0 ∧ (tower ℝ (n + 1)).mul p q = 0 := by
  have hi := lift_indep h (g % 2) (g / 2 % 2) (g / 4 % 2) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num))
  unfold LiftCloses at hn
  rw [keeps_length_iff hi] at hn
  push_neg at hn
  obtain ⟨sw, hsw, sv, hsv, su, hsu, ⟨gw, gv, gu, gwv, -, -, -⟩, hO⟩ := hn
  generalize a + g % 2 * 2 ^ n = a' at hi hO
  generalize b + g / 2 % 2 * 2 ^ n = b' at hi hO
  generalize c + g / 4 % 2 * 2 ^ n = c' at hi hO
  have hwl := pt_lt hi sw hsw
  have hvl := pt_lt hi sv hsv
  have hul := pt_lt hi su hsu
  have hne : pt a' b' c' sw ≠ pt a' b' c' sv := fun e => gwv (pt_inj hi sw sv hsw hsv e)
  obtain ⟨s, hs, hz⟩ := (torn_iff_zero_divisor (n + 1) _ _ _ hwl hvl hul
    (Nat.pos_of_ne_zero (pt_ne_zero hi sw hsw gw)) (Nat.pos_of_ne_zero (pt_ne_zero hi sv hsv gv)) hne).mp hO
  have ne2 : pt a' b' c' su ≠ pt a' b' c' sw ^^^ pt a' b' c' sv ^^^ pt a' b' c' su := by
    intro e
    have k : pt a' b' c' sw ^^^ pt a' b' c' sv = 0 := by
      have e' := congrArg (· ^^^ pt a' b' c' su) e
      simpa [Nat.xor_assoc] using e'.symm
    exact hne (Nat.xor_eq_zero_iff.mp k)
  refine ⟨_, _, ?_, ?_, hz⟩
  · intro e
    have l := len_two (R := ℝ) (n + 1) _ _ hwl hvl hne 1 1
    simp only [one_smul] at l
    rw [e] at l
    norm_num [Rung.len] at l
  · intro e
    have l := len_two (R := ℝ) (n + 1) _ _ hul (xor_lt (xor_lt hwl hvl) hul) ne2 1 s
    simp only [one_smul] at l
    rw [e] at l
    rcases hs with rfl | rfl <;> norm_num [Rung.len] at l

/-! ## Not empty: the first tear, and a plane on every rung from the octonions up -/

/-- the first tear: in the sedenions `(e₁ + e₁₀)(e₄ ± e₁₅) = 0` for one of the two signs. -/
theorem first_tear : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (tower ℝ 4).mul (unit ℝ 4 1 + unit ℝ 4 10) (unit ℝ 4 4 + s • unit ℝ 4 15) = 0 :=
  (torn_iff_zero_divisor 4 1 10 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mp (by decide)

/-- so the fifteen-sphere does not close. -/
theorem sedenion_sphere_tears : ¬ ∀ q x : Alg ℝ 4, (tower ℝ 4).tear q x = 0 := by
  intro h
  have t := torn_len (R := ℝ) 4 1 10 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1 (by norm_num)
  rw [h] at t
  have o : O 4 1 10 4 ≠ 0 := by decide
  have z : ((O 4 1 10 4 : ℤ) : ℝ) = 0 := by linarith
  exact o (by exact_mod_cast z)

/-- the units `e₁, e₂, e₄` are independent on every rung from the octonions up, so step 3 always has a plane to lift. -/
theorem planes_exist (n : ℕ) (hn : 3 ≤ n) : Indep n 1 2 4 := by
  have h : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  refine ⟨by omega, by omega, by omega, ?_⟩
  decide

end Realization.Tenet.SphereTear
