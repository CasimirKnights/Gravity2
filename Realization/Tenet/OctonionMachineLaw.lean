import Realization.Tenet.ZeroDivisorCount

/-!
# OctonionMachineLaw — the twist law behind the octonion machine, for every rung

`O n w v u` is the alternativity obstruction of the triple (w,v,u) at rung n; a 3-plane is an octonion plane iff `O` vanishes
on all its triples.  Lifting a plane of rung n to rung n+1 by a functional φ (adding ℓ = 2ⁿ to the points with φ = 1) acts on the
break indicator `O ≠ 0` of a generic (independent) triple by adding φ(w) + φ(v):

  `law1 : O (n+1) (w + fw·2ⁿ) (v + fv·2ⁿ) (u + fu·2ⁿ) ≠ 0 ↔ (O n w v u ≠ 0 ↔ fw = fv)`

and dependent triples are never broken (`O_dep_*`).  Checkpoint 2: `eps_line_table` (the cocycle on a line is
determined by ε(p,q)) and `doubled_line_octonion` (the line doubled by ℓ is an octonion plane), every rung.
Checkpoint 3: `law2_all` — on every 3-plane ⟨a,b,c⟩ of every rung the break of a generic triple is a linear functional of
w ⊕ v (induction: a 3-plane of rung n+1 is a lift of a lower 3-plane, Law 1 + IH, or contains ℓ and is a doubled line) —
and `machine_all`: exactly one functional lifts the plane to an octonion plane, the break functional.  Numerics: `python_algos/sedenion_sm/octonion_machine_laws.py`.
-/

namespace Realization.Tenet.OctonionMachineLaw

open Realization.Tenet.ZeroDivisorCount

/-- the alternativity obstruction of (w,v,u) at rung n. -/
def O (n w v u : ℕ) : ℤ := eps v u n * eps w (v ^^^ u) n + eps w u n * eps v (w ^^^ u) n

/-- the lift sign of a pair of bits: +1 iff both are 0. -/
def s (fx fy : ℕ) : ℤ := if fx = 0 ∧ fy = 0 then 1 else -1

theorem two_pow_pos' (n : ℕ) : 0 < 2 ^ n := pow_pos (by norm_num) n

/-- τ: the cocycle of a lifted pair, for distinct nonzero lower parts. -/
theorem eps_lift (n x y fx fy : ℕ) (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x ≠ y)
    (hfx : fx < 2) (hfy : fy < 2) :
    eps (x + fx * 2 ^ n) (y + fy * 2 ^ n) (n + 1) = eps x y n * s fx fy := by
  have hanti := eps_anticomm n y x hy0 hx0 (Ne.symm hxy) hy hx
  interval_cases fx <;> interval_cases fy
  · simp only [zero_mul, add_zero, s]; rw [eps_lo_lo n x y hx hy]; simp
  · simp only [zero_mul, add_zero, one_mul, s]; rw [eps_lo_hi n x y hx hy, hanti]; simp
  · simp only [zero_mul, add_zero, one_mul, s]; rw [eps_hi_lo n x y hx hy]; simp [hy0.ne']
  · simp only [one_mul, s]; rw [eps_hi_hi n x y hx hy, hanti]; simp [hy0.ne']

/-- XOR of lifted indices: lower parts XOR, bits XOR. -/
theorem lift_xor (n x y fx fy : ℕ) (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hfx : fx < 2) (hfy : fy < 2) :
    (x + fx * 2 ^ n) ^^^ (y + fy * 2 ^ n) = (x ^^^ y) + (fx ^^^ fy) * 2 ^ n := by
  interval_cases fx <;> interval_cases fy
  · simp
  · simpa using xor_lo_hi_eq n x y hx hy
  · simpa using xor_hi_lo_eq n x y hx hy
  · simpa using xor_hi_hi_eq n x y hx hy

theorem xor_ne_zero_of_ne {a b : ℕ} (h : a ≠ b) : 0 < a ^^^ b :=
  Nat.pos_of_ne_zero (fun h0 => h (Nat.xor_eq_zero_iff.mp h0))

theorem xor_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ^^^ b < 2 ^ n := Nat.xor_lt_two_pow ha hb

/-- LAW 1 (twist): for a generic triple, the lifted break indicator is the old one plus φ(w) + φ(v). -/
theorem law1 (n w v u fw fv fu : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hu : u < 2 ^ n)
    (hw0 : 0 < w) (hv0 : 0 < v) (hu0 : 0 < u) (hwv : w ≠ v) (hwu : w ≠ u) (hvu : v ≠ u) (hind : u ≠ w ^^^ v)
    (hfw : fw < 2) (hfv : fv < 2) (hfu : fu < 2) :
    (O (n + 1) (w + fw * 2 ^ n) (v + fv * 2 ^ n) (u + fu * 2 ^ n) ≠ 0) ↔ ((O n w v u ≠ 0) ↔ fw = fv) := by
  have hvu0 : 0 < v ^^^ u := xor_ne_zero_of_ne hvu
  have hwu0 : 0 < w ^^^ u := xor_ne_zero_of_ne hwu
  have hvun : v ^^^ u < 2 ^ n := xor_lt hv hu
  have hwun : w ^^^ u < 2 ^ n := xor_lt hw hu
  have hw_vu : w ≠ v ^^^ u := by
    intro h; apply hind
    rw [h, Nat.xor_comm v u, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hv_wu : v ≠ w ^^^ u := by
    intro h; apply hind
    rw [h, Nat.xor_comm w u, ← Nat.xor_assoc, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  unfold O
  rw [lift_xor n v u fv fu hv hu hfv hfu, lift_xor n w u fw fu hw hu hfw hfu]
  rw [eps_lift n v u fv fu hv hu hv0 hu0 hvu hfv hfu,
      eps_lift n w (v ^^^ u) fw (fv ^^^ fu) hw hvun hw0 hvu0 hw_vu hfw (by interval_cases fv <;> interval_cases fu <;> decide),
      eps_lift n w u fw fu hw hu hw0 hu0 hwu hfw hfu,
      eps_lift n v (w ^^^ u) fv (fw ^^^ fu) hv hwun hv0 hwu0 hv_wu hfv (by interval_cases fw <;> interval_cases fu <;> decide)]
  rcases eps_pm n v u with h1 | h1 <;> rcases eps_pm n w (v ^^^ u) with h2 | h2 <;>
  rcases eps_pm n w u with h3 | h3 <;> rcases eps_pm n v (w ^^^ u) with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> interval_cases fw <;> interval_cases fv <;> interval_cases fu <;> decide

/-! dependent triples are never broken, at every rung. -/

theorem O_dep_zero (n w v : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v) (hwv : w ≠ v) :
    O n w v 0 = 0 := by
  unfold O
  rw [Nat.xor_zero, Nat.xor_zero, eps_zero_right n v hv, eps_zero_right n w hw, eps_anticomm n w v hw0 hv0 hwv hw hv]
  ring

theorem O_dep_w (n w v : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v) (hwv : w ≠ v) :
    O n w v w = 0 := by
  unfold O
  rw [Nat.xor_self, eps_zero_right n v hv, eps_self n w hw0 hw]
  have h := eps_left_alt n w v hw0 hw hv          -- eps w v * eps w (v ^^^ w) = -1
  have ha := eps_anticomm n v w hv0 hw0 (Ne.symm hwv) hv hw   -- eps v w = - eps w v
  rw [ha]; linear_combination -h

theorem O_dep_v (n w v : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v) (hwv : w ≠ v) :
    O n w v v = 0 := by
  unfold O
  rw [Nat.xor_self, eps_zero_right n w hw, eps_self n v hv0 hv]
  have h := eps_left_alt n v w hv0 hv hw          -- eps v w * eps v (w ^^^ v) = -1
  have ha := eps_anticomm n v w hv0 hw0 (Ne.symm hwv) hv hw
  rw [ha] at h; linear_combination -h

theorem O_dep_wv (n w v : ℕ) (hw : w < 2 ^ n) (hv : v < 2 ^ n) (hw0 : 0 < w) (hv0 : 0 < v) (hwv : w ≠ v) :
    O n w v (w ^^^ v) = 0 := by
  unfold O
  have e1 : v ^^^ (w ^^^ v) = w := by rw [Nat.xor_comm w v, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have e2 : w ^^^ (w ^^^ v) = v := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [e1, e2, eps_self n w hw0 hw, eps_self n v hv0 hv]
  have h1 := eps_left_alt n w v hw0 hw hv          -- eps w v * eps w (v ^^^ w) = -1
  have h2 := eps_left_alt n v w hv0 hv hw          -- eps v w * eps v (w ^^^ v) = -1
  have ha := eps_anticomm n v w hv0 hw0 (Ne.symm hwv) hv hw
  rw [Nat.xor_comm v w] at h1
  rcases eps_pm n w v with hp | hp <;> rw [hp] at h1 ha <;> rw [ha] at h2 <;> linarith

/-! ## checkpoint 2 — the cocycle on a line {0,p,q,p⊕q} is determined by E = eps p q, and the doubled line is octonionic -/

theorem eps_line_table (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p ≠ q) :
    eps q p n = - eps p q n ∧ eps p (p ^^^ q) n = - eps p q n ∧ eps (p ^^^ q) p n = eps p q n ∧
    eps q (p ^^^ q) n = eps p q n ∧ eps (p ^^^ q) q n = - eps p q n ∧ eps (p ^^^ q) (p ^^^ q) n = -1 := by
  have hpq0 : 0 < p ^^^ q := xor_ne_zero_of_ne hpq
  have hpqn : p ^^^ q < 2 ^ n := xor_lt hp hq
  have hne1 : p ≠ p ^^^ q := by
    intro h; have h2 : p ^^^ p = p ^^^ (p ^^^ q) := congrArg (p ^^^ ·) h
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2; exact hq0.ne' h2.symm
  have hne2 : q ≠ p ^^^ q := by
    intro h; have h2 : q ^^^ q = q ^^^ (p ^^^ q) := congrArg (q ^^^ ·) h
    rw [Nat.xor_self, Nat.xor_comm p q, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2; exact hp0.ne' h2.symm
  have a1 := eps_anticomm n p q hp0 hq0 hpq hp hq
  have l1 := eps_left_alt n p q hp0 hp hq                      -- eps p q * eps p (q ^^^ p) = -1
  have l2 := eps_left_alt n q p hq0 hq hp                      -- eps q p * eps q (p ^^^ q) = -1
  rw [Nat.xor_comm q p] at l1
  have a2 := eps_anticomm n p (p ^^^ q) hp0 hpq0 hne1 hp hpqn
  have a3 := eps_anticomm n q (p ^^^ q) hq0 hpq0 hne2 hq hpqn
  have sq := eps_self n (p ^^^ q) hpq0 hpqn
  have a1' : eps q p n = - eps p q n := by linarith
  rw [a1'] at l2
  rcases eps_pm n p q with hE | hE <;> rw [hE] at a1' l1 l2 ⊢ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, sq⟩



/-! normalised forms of the XOR and cocycle facts involving the doubling unit 2ⁿ itself. -/
theorem pow_xor_lo (n y : ℕ) (hy : y < 2 ^ n) : 2 ^ n ^^^ y = y + 2 ^ n := by
  have := xor_hi_lo_eq n 0 y (two_pow_pos' n) hy; simpa using this
theorem lo_xor_pow (n y : ℕ) (hy : y < 2 ^ n) : y ^^^ 2 ^ n = y + 2 ^ n := by rw [Nat.xor_comm]; exact pow_xor_lo n y hy
theorem pow_xor_hi (n y : ℕ) (hy : y < 2 ^ n) : 2 ^ n ^^^ (y + 2 ^ n) = y := by
  have := xor_hi_hi_eq n 0 y (two_pow_pos' n) hy; simpa using this
theorem hi_xor_pow (n y : ℕ) (hy : y < 2 ^ n) : (y + 2 ^ n) ^^^ 2 ^ n = y := by rw [Nat.xor_comm]; exact pow_xor_hi n y hy
theorem eps_lo_pow (n k : ℕ) (hk : k < 2 ^ n) : eps k (2 ^ n) (n + 1) = 1 := by
  have := eps_lo_hi n k 0 hk (two_pow_pos' n); rw [Nat.zero_add] at this; rw [this]; exact eps_zero_left n k hk
theorem eps_pow_pow (n : ℕ) : eps (2 ^ n) (2 ^ n) (n + 1) = -1 := by
  have := eps_hi_hi n 0 0 (two_pow_pos' n) (two_pow_pos' n)
  simp only [Nat.zero_add, if_true] at this; rw [this, eps_zero_left n 0 (two_pow_pos' n)]; norm_num
theorem eps_hi_pow (n k : ℕ) (hk : k < 2 ^ n) : eps (k + 2 ^ n) (2 ^ n) (n + 1) = -1 := by
  have := eps_hi_hi n k 0 hk (two_pow_pos' n)
  simp only [Nat.zero_add, if_true] at this; rw [this, eps_zero_left n k hk]; norm_num
theorem xor_p_pq (p q : ℕ) : p ^^^ (p ^^^ q) = q := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem xor_q_pq (p q : ℕ) : q ^^^ (p ^^^ q) = p := by rw [Nat.xor_comm p q, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem xor_pq_p (p q : ℕ) : (p ^^^ q) ^^^ p = q := by rw [Nat.xor_comm, xor_p_pq]
theorem xor_pq_q (p q : ℕ) : (p ^^^ q) ^^^ q = p := by rw [Nat.xor_comm, xor_q_pq]

-- the doubled line {x₀ + f·2ⁿ : x₀ ∈ {0,p,q,p⊕q}} is an octonion plane: O vanishes on every triple with w ≠ v nonzero.
set_option maxHeartbeats 0 in
theorem doubled_line_octonion (n p q : ℕ) (hp : p < 2 ^ n) (hq : q < 2 ^ n) (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p ≠ q)
    (w₀ v₀ u₀ fw fv fu : ℕ)
    (hw₀ : w₀ = 0 ∨ w₀ = p ∨ w₀ = q ∨ w₀ = p ^^^ q) (hv₀ : v₀ = 0 ∨ v₀ = p ∨ v₀ = q ∨ v₀ = p ^^^ q)
    (hu₀ : u₀ = 0 ∨ u₀ = p ∨ u₀ = q ∨ u₀ = p ^^^ q) (hfw : fw < 2) (hfv : fv < 2) (hfu : fu < 2)
    (hw0 : 0 < w₀ + fw * 2 ^ n) (hv0 : 0 < v₀ + fv * 2 ^ n) (hwv : w₀ + fw * 2 ^ n ≠ v₀ + fv * 2 ^ n) :
    O (n + 1) (w₀ + fw * 2 ^ n) (v₀ + fv * 2 ^ n) (u₀ + fu * 2 ^ n) = 0 := by
  have hpq0 : 0 < p ^^^ q := xor_ne_zero_of_ne hpq
  have hpqn : p ^^^ q < 2 ^ n := xor_lt hp hq
  have hpow := two_pow_pos' n
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := eps_line_table n p q hp hq hp0 hq0 hpq
  have sp := eps_self n p hp0 hp
  have sq := eps_self n q hq0 hq
  have z0 : eps 0 0 n = 1 := eps_zero_left n 0 hpow
  have zp := eps_zero_left n p hp
  have zq := eps_zero_left n q hq
  have zpq := eps_zero_left n (p ^^^ q) hpqn
  have zp' := eps_zero_right n p hp
  have zq' := eps_zero_right n q hq
  have zpq' := eps_zero_right n (p ^^^ q) hpqn
  have hp0' : p ≠ 0 := hp0.ne'
  have hq0' : q ≠ 0 := hq0.ne'
  have hpq0' : p ^^^ q ≠ 0 := hpq0.ne'
  have hqp : q ≠ p := Ne.symm hpq
  have hne1 : p ≠ p ^^^ q := by
    intro h; have h2 : p ^^^ p = p ^^^ (p ^^^ q) := congrArg (p ^^^ ·) h
    rw [Nat.xor_self, xor_p_pq] at h2; exact hq0' h2.symm
  have hne2 : q ≠ p ^^^ q := by
    intro h; have h2 : q ^^^ q = q ^^^ (p ^^^ q) := congrArg (q ^^^ ·) h
    rw [Nat.xor_self, xor_q_pq] at h2; exact hp0' h2.symm
  have hne1' := Ne.symm hne1
  have hne2' := Ne.symm hne2
  have hsucc : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have hle : 2 ^ n ≤ 2 ^ (n + 1) := by rw [hsucc]; exact Nat.le_add_right _ _
  have hℓ : 2 ^ n < 2 ^ (n + 1) := by rw [hsucc]; exact lt_add_of_pos_right _ hpow
  have hpℓ : p + 2 ^ n < 2 ^ (n + 1) := by rw [hsucc]; omega
  have hqℓ : q + 2 ^ n < 2 ^ (n + 1) := by rw [hsucc]; omega
  have hpqℓ : (p ^^^ q) + 2 ^ n < 2 ^ (n + 1) := by rw [hsucc]; omega
  have hqpℓ : (q ^^^ p) + 2 ^ n < 2 ^ (n + 1) := by rw [Nat.xor_comm q p]; exact hpqℓ
  have hp1 : p < 2 ^ (n + 1) := lt_of_lt_of_le hp hle
  have hq1 : q < 2 ^ (n + 1) := lt_of_lt_of_le hq hle
  have hpq1 : p ^^^ q < 2 ^ (n + 1) := lt_of_lt_of_le hpqn hle
  have hqp1 : q ^^^ p < 2 ^ (n + 1) := by rw [Nat.xor_comm]; exact hpq1
  have hqpn : q ^^^ p < 2 ^ n := by rw [Nat.xor_comm]; exact hpqn
  have h01 : 0 < 2 ^ (n + 1) := lt_of_lt_of_le hpow hle
  have hcomm : q ^^^ p = p ^^^ q := Nat.xor_comm q p
  have zl : eps (2 ^ n) 0 (n + 1) = 1 := eps_zero_right (n + 1) _ hℓ
  have zl' : eps 0 (2 ^ n) (n + 1) = 1 := eps_zero_left (n + 1) _ hℓ
  rcases eps_pm n p q with hE | hE <;> simp only [hE] at t1 t2 t3 t4 t5 <;>
  rcases hw₀ with rfl | rfl | rfl | rfl <;> rcases hv₀ with rfl | rfl | rfl | rfl <;>
  rcases hu₀ with rfl | rfl | rfl | rfl <;>
  interval_cases fw <;> interval_cases fv <;> interval_cases fu <;>
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] at hw0 hv0 hwv ⊢ <;>
  (try (exfalso; simp at hw0 hv0 hwv; done)) <;>
  simp (disch := first | assumption | omega | (rw [Nat.xor_comm]; assumption)) only [O, Nat.zero_add, Nat.add_zero, hcomm, xor_hi_lo_eq, xor_lo_hi_eq, xor_hi_hi_eq, pow_xor_lo, lo_xor_pow,
    pow_xor_hi, hi_xor_pow, Nat.xor_self, Nat.xor_zero, Nat.zero_xor, xor_p_pq, xor_q_pq, xor_pq_p, xor_pq_q,
    eps_lo_lo, eps_lo_hi, eps_hi_lo, eps_hi_hi, eps_two_pow_lo, eps_two_pow_hi, eps_lo_pow, eps_pow_pow, eps_hi_pow,
    t1, t2, t3, t4, t5, t6, sp, sq, z0, zp, zq, zpq, zp', zq', zpq', zl, zl', eps_zero_left, eps_zero_right,
    hE, hp0', hq0', hpq0', if_false, if_true,
    ite_true, ite_false] <;>
  norm_num


/-! ## checkpoint 3 — Law 2 and the machine for every rung -/

/-- the point of the plane ⟨a,b,c⟩ with coefficient mask s < 8 (bit0 ↦ a, bit1 ↦ b, bit2 ↦ c). -/
def pt (a b c : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => a | 2 => b | 3 => a ^^^ b | 4 => c | 5 => a ^^^ c | 6 => b ^^^ c | 7 => a ^^^ b ^^^ c | _ => 0

/-- parity of the set bits of a mask below 8. -/
def par : ℕ → Bool
  | 0 => false | 1 => true | 2 => true | 3 => false | 4 => true | 5 => false | 6 => false | 7 => true | _ => false

/-- independence of a basis triple (all 7 nontrivial 𝔽₂-relations excluded). -/
def Indep (n a b c : ℕ) : Prop :=
  a < 2 ^ n ∧ b < 2 ^ n ∧ c < 2 ^ n ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ a ^^^ b

/-- a generic coefficient triple (masks below 8): nonzero, w ≠ v, u ∉ {w, v, w⊕v}. -/
def Generic (sw sv su : ℕ) : Prop :=
  0 < sw ∧ 0 < sv ∧ 0 < su ∧ sw ≠ sv ∧ su ≠ sw ∧ su ≠ sv ∧ su ≠ sw ^^^ sv

instance (sw sv su : ℕ) : Decidable (Generic sw sv su) := by unfold Generic; infer_instance

/-- LAW 2 at rung n for the plane ⟨a,b,c⟩: the break of every generic triple is a linear functional f of w ⊕ v. -/
def Law2 (n a b c : ℕ) : Prop :=
  ∃ f < 8, ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su →
    ((O n (pt a b c sw) (pt a b c sv) (pt a b c su) ≠ 0) ↔ par (sw &&& f) ≠ par (sv &&& f))

/-- the independence relations without the bounds (decidable). -/
def Indep' (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ a ^^^ b

instance (a b c : ℕ) : Decidable (Indep' a b c) := by unfold Indep'; infer_instance

theorem indep_iff {n a b c : ℕ} : Indep n a b c ↔ (a < 2 ^ n ∧ b < 2 ^ n ∧ c < 2 ^ n) ∧ Indep' a b c := by
  unfold Indep Indep'; tauto

theorem pt_xor (a b c s t : ℕ) (hs : s < 8) (ht : t < 8) : pt a b c (s ^^^ t) = pt a b c s ^^^ pt a b c t := by
  interval_cases s <;> interval_cases t <;> simp only [pt, Nat.reduceXor] <;>
    (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.zero_testBit] <;>
     cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl)

theorem pt_lt_of {n a b c : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n) (s : ℕ) (hs : s < 8) :
    pt a b c s < 2 ^ n := by
  have h0 := two_pow_pos' n
  interval_cases s <;> simp only [pt] <;>
    first | exact h0 | assumption | exact xor_lt ha hb | exact xor_lt ha hc | exact xor_lt hb hc | exact xor_lt (xor_lt ha hb) hc

theorem pt_lt {n a b c : ℕ} (h : Indep n a b c) (s : ℕ) (hs : s < 8) : pt a b c s < 2 ^ n :=
  pt_lt_of h.1 h.2.1 h.2.2.1 s hs

theorem par_and_xor (s f g : ℕ) (hs : s < 8) (hf : f < 8) (hg : g < 8) :
    par (s &&& (f ^^^ g)) = (par (s &&& f) != par (s &&& g)) := by
  interval_cases s <;> interval_cases f <;> interval_cases g <;> decide

theorem par_and_zero (s : ℕ) (hs : s < 8) : par (s &&& 0) = false := by interval_cases s <;> decide

/-- the lifted basis: `pt` of (a₀+fa·2ⁿ, …) is `pt` of the lower parts plus the parity of the selected bits times 2ⁿ. -/
theorem pt_lift (n a₀ b₀ c₀ fa fb fc s : ℕ) (ha : a₀ < 2 ^ n) (hb : b₀ < 2 ^ n) (hc : c₀ < 2 ^ n)
    (hfa : fa < 2) (hfb : fb < 2) (hfc : fc < 2) (hs : s < 8) :
    pt (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) s
      = pt a₀ b₀ c₀ s + (if par (s &&& (fa + 2 * fb + 4 * fc)) then 1 else 0) * 2 ^ n := by
  have hab := xor_lt ha hb
  have hac := xor_lt ha hc
  have hbc := xor_lt hb hc
  have habc := xor_lt hab hc
  interval_cases s <;> interval_cases fa <;> interval_cases fb <;> interval_cases fc <;>
    simp (disch := assumption) [pt, par, xor_hi_lo_eq, xor_lo_hi_eq, xor_hi_hi_eq]

/-- a nonzero mask never maps to 0 on an independent basis. -/
theorem pt_ne_zero {n a b c : ℕ} (h : Indep n a b c) (m : ℕ) (hm : m < 8) (hm0 : 0 < m) : pt a b c m ≠ 0 := by
  obtain ⟨-, -, -, ha, hb, hc, hab, hac, hbc, hcab⟩ := h
  interval_cases m <;> simp only [pt]
  · exact ha.ne'
  · exact hb.ne'
  · intro h; exact hab (Nat.xor_eq_zero_iff.mp h)
  · exact hc.ne'
  · intro h; exact hac (Nat.xor_eq_zero_iff.mp h)
  · intro h; exact hbc (Nat.xor_eq_zero_iff.mp h)
  · intro h; exact hcab (Nat.xor_eq_zero_iff.mp h).symm

theorem pt_inj {n a b c : ℕ} (h : Indep n a b c) (s t : ℕ) (hs : s < 8) (ht : t < 8) (he : pt a b c s = pt a b c t) :
    s = t := by
  have hx : pt a b c (s ^^^ t) = 0 := by rw [pt_xor a b c s t hs ht, he, Nat.xor_self]
  have hlt : s ^^^ t < 8 := Nat.xor_lt_two_pow (n := 3) hs ht
  by_contra hne
  exact pt_ne_zero h (s ^^^ t) hlt (xor_ne_zero_of_ne hne) hx

theorem bit_lt (b : Bool) : (if b then 1 else 0) < 2 := by cases b <;> decide

/-- the lower independent case: Law 1 + the induction hypothesis. -/
theorem law2_lift (n a₀ b₀ c₀ fa fb fc : ℕ) (hfa : fa < 2) (hfb : fb < 2) (hfc : fc < 2)
    (hlo : Indep n a₀ b₀ c₀) (ih : Law2 n a₀ b₀ c₀) :
    Law2 (n + 1) (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) := by
  obtain ⟨f₀, hf₀, hL⟩ := ih
  have ha := hlo.1
  have hb := hlo.2.1
  have hc := hlo.2.2.1
  set F := fa + 2 * fb + 4 * fc with hF
  have hF8 : F < 8 := by omega
  refine ⟨f₀ ^^^ F, Nat.xor_lt_two_pow (n := 3) hf₀ hF8, ?_⟩
  intro sw hsw sv hsv su hsu hg
  obtain ⟨hw0, hv0, hu0, hwv, huw, huv, hind⟩ := hg
  rw [pt_lift n a₀ b₀ c₀ fa fb fc sw ha hb hc hfa hfb hfc hsw,
      pt_lift n a₀ b₀ c₀ fa fb fc sv ha hb hc hfa hfb hfc hsv,
      pt_lift n a₀ b₀ c₀ fa fb fc su ha hb hc hfa hfb hfc hsu]
  have hpw := pt_lt hlo sw hsw
  have hpv := pt_lt hlo sv hsv
  have hpu := pt_lt hlo su hsu
  have nw := Nat.pos_of_ne_zero (pt_ne_zero hlo sw hsw hw0)
  have nv := Nat.pos_of_ne_zero (pt_ne_zero hlo sv hsv hv0)
  have nu := Nat.pos_of_ne_zero (pt_ne_zero hlo su hsu hu0)
  have dwv : pt a₀ b₀ c₀ sw ≠ pt a₀ b₀ c₀ sv := fun e => hwv (pt_inj hlo sw sv hsw hsv e)
  have dwu : pt a₀ b₀ c₀ sw ≠ pt a₀ b₀ c₀ su := fun e => huw (pt_inj hlo sw su hsw hsu e).symm
  have dvu : pt a₀ b₀ c₀ sv ≠ pt a₀ b₀ c₀ su := fun e => huv (pt_inj hlo sv su hsv hsu e).symm
  have dind : pt a₀ b₀ c₀ su ≠ pt a₀ b₀ c₀ sw ^^^ pt a₀ b₀ c₀ sv := by
    intro e; apply hind
    rw [← pt_xor a₀ b₀ c₀ sw sv hsw hsv] at e
    exact pt_inj hlo su (sw ^^^ sv) hsu (Nat.xor_lt_two_pow (n := 3) hsw hsv) e
  rw [law1 n _ _ _ _ _ _ hpw hpv hpu nw nv nu dwv dwu dvu dind (bit_lt _) (bit_lt _) (bit_lt _)]
  rw [hL sw hsw sv hsv su hsu ⟨hw0, hv0, hu0, hwv, huw, huv, hind⟩]
  rw [par_and_xor sw f₀ F hsw hf₀ hF8, par_and_xor sv f₀ F hsv hf₀ hF8]
  cases par (sw &&& f₀) <;> cases par (sv &&& f₀) <;> cases par (sw &&& F) <;> cases par (sv &&& F) <;> simp

/-- for each nonzero mask m, two masks completing it to a basis of 𝔽₂³. -/
def compl : ℕ → ℕ × ℕ
  | 1 => (2, 4) | 2 => (1, 4) | 3 => (1, 4) | 4 => (1, 2) | 5 => (1, 2) | 6 => (1, 2) | 7 => (1, 2) | _ => (1, 2)

theorem compl_spec (m : ℕ) (hm : m < 8) (hm0 : 0 < m) :
    (compl m).1 < 8 ∧ (compl m).2 < 8 ∧ 0 < (compl m).1 ∧ 0 < (compl m).2 ∧ (compl m).1 ≠ m ∧ (compl m).2 ≠ m ∧
    (compl m).1 ≠ (compl m).2 ∧ (compl m).1 ^^^ (compl m).2 ≠ m ∧
    ∀ s < 8, s = 0 ∨ s = m ∨ s = (compl m).1 ∨ s = (compl m).2 ∨ s = m ^^^ (compl m).1 ∨ s = m ^^^ (compl m).2 ∨
      s = (compl m).1 ^^^ (compl m).2 ∨ s = m ^^^ (compl m).1 ^^^ (compl m).2 := by
  interval_cases m <;> decide

/-- the lower dependent case: the plane contains ℓ and is a doubled line, hence octonionic (f = 0). -/
theorem law2_doubled (n a₀ b₀ c₀ fa fb fc : ℕ) (hfa : fa < 2) (hfb : fb < 2) (hfc : fc < 2)
    (ha : a₀ < 2 ^ n) (hb : b₀ < 2 ^ n) (hc : c₀ < 2 ^ n)
    (hup : Indep (n + 1) (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n))
    (hlo : ¬ Indep' a₀ b₀ c₀) :
    Law2 (n + 1) (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) := by
  set F := fa + 2 * fb + 4 * fc with hF
  have hF8 : F < 8 := by omega
  have PL : ∀ s, s < 8 → pt (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) s
      = pt a₀ b₀ c₀ s + (if par (s &&& F) then 1 else 0) * 2 ^ n :=
    fun s hs => pt_lift n a₀ b₀ c₀ fa fb fc s ha hb hc hfa hfb hfc hs
  -- a kernel mask m: nonzero, pt₀ m = 0
  have hker : ∃ m, m < 8 ∧ 0 < m ∧ pt a₀ b₀ c₀ m = 0 := by
    unfold Indep' at hlo
    by_contra hno
    push_neg at hno
    apply hlo
    refine ⟨Nat.pos_of_ne_zero (hno 1 (by decide) (by decide)), Nat.pos_of_ne_zero (hno 2 (by decide) (by decide)),
      Nat.pos_of_ne_zero (hno 4 (by decide) (by decide)), ?_, ?_, ?_, ?_⟩
    · exact fun e => hno 3 (by decide) (by decide) (by simp [pt, e])
    · exact fun e => hno 5 (by decide) (by decide) (by simp [pt, e])
    · exact fun e => hno 6 (by decide) (by decide) (by simp [pt, e])
    · exact fun e => hno 7 (by decide) (by decide) (by simp [pt, e])
  obtain ⟨m, hm8, hm0, hmz⟩ := hker
  obtain ⟨h1, h2, h10, h20, h1m, h2m, h12, h12m, hall⟩ := compl_spec m hm8 hm0
  set t1 := (compl m).1
  set t2 := (compl m).2
  set p := pt a₀ b₀ c₀ t1 with hpdef
  set q := pt a₀ b₀ c₀ t2 with hqdef
  have hpn : p < 2 ^ n := pt_lt_of ha hb hc t1 h1
  have hqn : q < 2 ^ n := pt_lt_of ha hb hc t2 h2
  -- a mask whose lower point vanishes is the kernel mask m (upper injectivity)
  have kerm : ∀ s, s < 8 → 0 < s → pt a₀ b₀ c₀ s = 0 → s = m := by
    intro s hs hs0 hz
    have e1 := PL s hs; have e2 := PL m hm8
    rw [hz, Nat.zero_add] at e1; rw [hmz, Nat.zero_add] at e2
    have ns := pt_ne_zero hup s hs hs0
    have nm := pt_ne_zero hup m hm8 hm0
    rw [e1] at ns; rw [e2] at nm
    have bs : (if par (s &&& F) then 1 else 0) = 1 := by
      by_contra hb'; have : (if par (s &&& F) then 1 else 0) = 0 := by cases par (s &&& F) <;> simp_all
      rw [this, Nat.zero_mul] at ns; exact ns rfl
    have bm : (if par (m &&& F) then 1 else 0) = 1 := by
      by_contra hb'; have : (if par (m &&& F) then 1 else 0) = 0 := by cases par (m &&& F) <;> simp_all
      rw [this, Nat.zero_mul] at nm; exact nm rfl
    apply pt_inj hup s m hs hm8
    rw [e1, e2, bs, bm]
  have hp0 : 0 < p := by
    apply Nat.pos_of_ne_zero; intro hz; exact h1m (kerm t1 h1 h10 hz)
  have hq0 : 0 < q := by
    apply Nat.pos_of_ne_zero; intro hz; exact h2m (kerm t2 h2 h20 hz)
  have hpq : p ≠ q := by
    intro e
    have hz : pt a₀ b₀ c₀ (t1 ^^^ t2) = 0 := by rw [pt_xor a₀ b₀ c₀ t1 t2 h1 h2, ← hpdef, ← hqdef, e, Nat.xor_self]
    exact h12m (kerm (t1 ^^^ t2) (Nat.xor_lt_two_pow (n := 3) h1 h2) (xor_ne_zero_of_ne h12) hz)
  -- every lower point lies on the line {0, p, q, p ⊕ q}
  have online : ∀ s, s < 8 → pt a₀ b₀ c₀ s = 0 ∨ pt a₀ b₀ c₀ s = p ∨ pt a₀ b₀ c₀ s = q ∨ pt a₀ b₀ c₀ s = p ^^^ q := by
    intro s hs
    rcases hall s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · left; exact hmz
    · right; left; rfl
    · right; right; left; rfl
    · right; left; rw [pt_xor _ _ _ m t1 hm8 h1, hmz, Nat.zero_xor]
    · right; right; left; rw [pt_xor _ _ _ m t2 hm8 h2, hmz, Nat.zero_xor]
    · right; right; right; rw [pt_xor _ _ _ t1 t2 h1 h2]
    · right; right; right
      rw [pt_xor _ _ _ (m ^^^ t1) t2 (Nat.xor_lt_two_pow (n := 3) hm8 h1) h2, pt_xor _ _ _ m t1 hm8 h1, hmz, Nat.zero_xor]
  refine ⟨0, by decide, ?_⟩
  intro sw hsw sv hsv su hsu hg
  obtain ⟨hw0, hv0, hu0, hwv, -, -, -⟩ := hg
  rw [par_and_zero sw hsw, par_and_zero sv hsv]
  simp only [ne_eq, not_true_eq_false, iff_false, not_not]
  rw [PL sw hsw, PL sv hsv, PL su hsu]
  have nw := Nat.pos_of_ne_zero (pt_ne_zero hup sw hsw hw0)
  have nv := Nat.pos_of_ne_zero (pt_ne_zero hup sv hsv hv0)
  have dwv : pt (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) sw ≠
      pt (a₀ + fa * 2 ^ n) (b₀ + fb * 2 ^ n) (c₀ + fc * 2 ^ n) sv := fun e => hwv (pt_inj hup sw sv hsw hsv e)
  rw [PL sw hsw] at nw dwv; rw [PL sv hsv] at nv dwv
  exact doubled_line_octonion n p q hpn hqn hp0 hq0 hpq _ _ _ _ _ _ (online sw hsw) (online sv hsv) (online su hsu)
    (bit_lt _) (bit_lt _) (bit_lt _) nw nv dwv

/-- Bool checker for Law 2 (bounded search over f and the masks), and the bridge to the Prop. -/
def law2Bool (n a b c : ℕ) : Bool :=
  (List.range 8).any fun f => (List.range 8).all fun sw => (List.range 8).all fun sv => (List.range 8).all fun su =>
    !(decide (Generic sw sv su)) ||
      (decide (O n (pt a b c sw) (pt a b c sv) (pt a b c su) ≠ 0) == decide (par (sw &&& f) ≠ par (sv &&& f)))

theorem law2_of_bool {n a b c : ℕ} (h : law2Bool n a b c = true) : Law2 n a b c := by
  unfold law2Bool at h
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true] at h
  obtain ⟨f, hf, H⟩ := h
  refine ⟨f, hf, ?_⟩
  intro sw hsw sv hsv su hsu hg
  have := H sw hsw sv hsv su hsu
  simp only [hg, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact decide_eq_decide.mp this

/-- Bool checker for the base rungs: every independent triple below 2ⁿ passes. -/
def baseBool (n : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun a => (List.range (2 ^ n)).all fun b => (List.range (2 ^ n)).all fun c =>
    !(decide (Indep' a b c)) || law2Bool n a b c

theorem base_of_bool {n : ℕ} (h : baseBool n = true) (a b c : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hi : Indep' a b c) : Law2 n a b c := by
  unfold baseBool at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h a ha b hb c hc
  simp only [hi, decide_true, Bool.not_true, Bool.false_or] at this
  exact law2_of_bool this

set_option maxHeartbeats 0 in
theorem baseBool_0 : baseBool 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem baseBool_1 : baseBool 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem baseBool_2 : baseBool 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem baseBool_3 : baseBool 3 = true := by decide +kernel

theorem law2_base : ∀ n, n ≤ 3 → ∀ a < 2 ^ n, ∀ b < 2 ^ n, ∀ c < 2 ^ n, Indep' a b c → Law2 n a b c := by
  intro n hn a ha b hb c hc hi
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · exact base_of_bool baseBool_0 a b c ha hb hc hi
  · exact base_of_bool baseBool_1 a b c ha hb hc hi
  · exact base_of_bool baseBool_2 a b c ha hb hc hi
  · exact base_of_bool baseBool_3 a b c ha hb hc hi

/-- LAW 2 FOR EVERY RUNG: on every 3-plane of every rung, the break of a generic triple is a linear functional of w ⊕ v. -/
theorem law2_all : ∀ n a b c, Indep n a b c → Law2 n a b c := by
  intro n
  induction n with
  | zero => intro a b c h; obtain ⟨⟨ha, hb, hc⟩, h'⟩ := indep_iff.mp h; exact law2_base 0 (by decide) a ha b hb c hc h'
  | succ n ih =>
    intro a b c h
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain ⟨⟨ha, hb, hc⟩, h'⟩ := indep_iff.mp h; exact law2_base (n + 1) (by omega) a ha b hb c hc h'
    obtain ⟨⟨ha, hb, hc⟩, h'⟩ := indep_iff.mp h
    have hpos := two_pow_pos' n
    have hsucc : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    -- decompose into lower parts and bits
    have da : a = a % 2 ^ n + a / 2 ^ n * 2 ^ n := by rw [Nat.mul_comm]; exact (Nat.mod_add_div a (2 ^ n)).symm
    have db : b = b % 2 ^ n + b / 2 ^ n * 2 ^ n := by rw [Nat.mul_comm]; exact (Nat.mod_add_div b (2 ^ n)).symm
    have dc : c = c % 2 ^ n + c / 2 ^ n * 2 ^ n := by rw [Nat.mul_comm]; exact (Nat.mod_add_div c (2 ^ n)).symm
    have fa2 : a / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; rw [hsucc] at ha; omega
    have fb2 : b / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; rw [hsucc] at hb; omega
    have fc2 : c / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; rw [hsucc] at hc; omega
    have la : a % 2 ^ n < 2 ^ n := Nat.mod_lt a hpos
    have lb : b % 2 ^ n < 2 ^ n := Nat.mod_lt b hpos
    have lc : c % 2 ^ n < 2 ^ n := Nat.mod_lt c hpos
    rw [da, db, dc] at h ⊢
    by_cases hlo : Indep' (a % 2 ^ n) (b % 2 ^ n) (c % 2 ^ n)
    · have hI : Indep n (a % 2 ^ n) (b % 2 ^ n) (c % 2 ^ n) := indep_iff.mpr ⟨⟨la, lb, lc⟩, hlo⟩
      exact law2_lift n _ _ _ _ _ _ fa2 fb2 fc2 hI (ih _ _ _ hI)
    · exact law2_doubled n _ _ _ _ _ _ fa2 fb2 fc2 la lb lc h hlo

/-! ## the machine, for every rung -/

/-- the lift of ⟨a,b,c⟩ by the functional g (mask < 8) is an octonion plane: O vanishes on all its generic triples. -/
def LiftOct (n a b c g : ℕ) : Prop :=
  ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su →
    O (n + 1) (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) sw)
              (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) sv)
              (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) su) = 0

/-- a generic triple separating the functional h ≠ 0. -/
def wit : ℕ → ℕ × ℕ × ℕ
  | 1 => (1, 2, 4) | 2 => (2, 1, 4) | 3 => (1, 3, 4) | 4 => (4, 1, 2) | 5 => (1, 5, 2) | 6 => (2, 6, 1) | 7 => (1, 3, 4)
  | _ => (1, 2, 4)

theorem wit_spec (h : ℕ) (hh : h < 8) (h0 : 0 < h) :
    (wit h).1 < 8 ∧ (wit h).2.1 < 8 ∧ (wit h).2.2 < 8 ∧ Generic (wit h).1 (wit h).2.1 (wit h).2.2 ∧
    par ((wit h).1 &&& h) ≠ par ((wit h).2.1 &&& h) := by
  interval_cases h <;> decide

theorem bits_recompose (g : ℕ) (hg : g < 8) : g % 2 + 2 * (g / 2 % 2) + 4 * (g / 4 % 2) = g := by omega

/-- THE OCTONION MACHINE, EVERY RUNG: for every 3-plane ⟨a,b,c⟩ of rung n there is exactly one functional f < 8 whose
lift to rung n+1 is an octonion plane, namely the break functional of Law 2 (f = 0 iff the plane is itself octonion). -/
theorem machine_all (n a b c : ℕ) (h : Indep n a b c) :
    ∃ f < 8, (∀ g < 8, LiftOct n a b c g ↔ g = f) ∧
      (∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su →
        ((O n (pt a b c sw) (pt a b c sv) (pt a b c su) ≠ 0) ↔ par (sw &&& f) ≠ par (sv &&& f))) := by
  obtain ⟨f, hf, hL⟩ := law2_all n a b c h
  refine ⟨f, hf, ?_, hL⟩
  intro g hg
  have ha := h.1
  have hb := h.2.1
  have hc := h.2.2.1
  have g2 : g % 2 < 2 := Nat.mod_lt _ (by decide)
  have g2' : g / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have g4 : g / 4 % 2 < 2 := Nat.mod_lt _ (by decide)
  -- the break of a lifted generic triple, by Law 1 + Law 2 + parity additivity: par (sw &&& (f ^^^ g)) ≠ par (sv &&& (f ^^^ g))
  have key : ∀ sw < 8, ∀ sv < 8, ∀ su < 8, Generic sw sv su →
      ((O (n + 1) (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) sw)
                  (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) sv)
                  (pt (a + g % 2 * 2 ^ n) (b + g / 2 % 2 * 2 ^ n) (c + g / 4 % 2 * 2 ^ n) su) ≠ 0)
        ↔ par (sw &&& (f ^^^ g)) ≠ par (sv &&& (f ^^^ g))) := by
    intro sw hsw sv hsv su hsu hgen
    obtain ⟨hw0, hv0, hu0, hwv, huw, huv, hind⟩ := hgen
    rw [pt_lift n a b c _ _ _ sw ha hb hc g2 g2' g4 hsw, pt_lift n a b c _ _ _ sv ha hb hc g2 g2' g4 hsv,
        pt_lift n a b c _ _ _ su ha hb hc g2 g2' g4 hsu, bits_recompose g hg]
    have hpw := pt_lt h sw hsw
    have hpv := pt_lt h sv hsv
    have hpu := pt_lt h su hsu
    have nw := Nat.pos_of_ne_zero (pt_ne_zero h sw hsw hw0)
    have nv := Nat.pos_of_ne_zero (pt_ne_zero h sv hsv hv0)
    have nu := Nat.pos_of_ne_zero (pt_ne_zero h su hsu hu0)
    have dwv : pt a b c sw ≠ pt a b c sv := fun e => hwv (pt_inj h sw sv hsw hsv e)
    have dwu : pt a b c sw ≠ pt a b c su := fun e => huw (pt_inj h sw su hsw hsu e).symm
    have dvu : pt a b c sv ≠ pt a b c su := fun e => huv (pt_inj h sv su hsv hsu e).symm
    have dind : pt a b c su ≠ pt a b c sw ^^^ pt a b c sv := by
      intro e; apply hind
      rw [← pt_xor a b c sw sv hsw hsv] at e
      exact pt_inj h su (sw ^^^ sv) hsu (Nat.xor_lt_two_pow (n := 3) hsw hsv) e
    rw [law1 n _ _ _ _ _ _ hpw hpv hpu nw nv nu dwv dwu dvu dind (bit_lt _) (bit_lt _) (bit_lt _)]
    rw [hL sw hsw sv hsv su hsu ⟨hw0, hv0, hu0, hwv, huw, huv, hind⟩]
    rw [par_and_xor sw f g hsw hf hg, par_and_xor sv f g hsv hf hg]
    cases par (sw &&& f) <;> cases par (sv &&& f) <;> cases par (sw &&& g) <;> cases par (sv &&& g) <;> simp
  constructor
  · intro hoct
    by_contra hne
    have hh0 : 0 < f ^^^ g := xor_ne_zero_of_ne (Ne.symm hne)
    have hh8 : f ^^^ g < 8 := Nat.xor_lt_two_pow (n := 3) hf hg
    obtain ⟨w1, w2, w3, wg, wp⟩ := wit_spec (f ^^^ g) hh8 hh0
    have := hoct _ w1 _ w2 _ w3 wg
    exact ((key _ w1 _ w2 _ w3 wg).mpr wp) this
  · rintro rfl
    intro sw hsw sv hsv su hsu hgen
    by_contra hne
    have := (key sw hsw sv hsv su hsu hgen).mp hne
    rw [Nat.xor_self] at this
    exact this (by rw [par_and_zero sw hsw, par_and_zero sv hsv])


end Realization.Tenet.OctonionMachineLaw
