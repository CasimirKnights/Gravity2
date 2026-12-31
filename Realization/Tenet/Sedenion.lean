import Realization.Tenet.Octonion

namespace Realization.Tenet.Sedenion

open Realization.Tenet.Octonion

-- 𝕊 = Cayley–Dickson double of 𝕆: a pair of octonions.
@[ext] structure Sed where
  a : Oct
  b : Oct

namespace Sed

instance : Zero Sed := ⟨⟨0, 0⟩⟩
noncomputable instance : Mul Sed :=
  ⟨fun x y => ⟨x.a * y.a - star y.b * x.b, y.b * x.a + x.b * star y.a⟩⟩

@[simp] theorem mul_a (x y : Sed) : (x * y).a = x.a * y.a - star y.b * x.b := rfl
@[simp] theorem mul_b (x y : Sed) : (x * y).b = y.b * x.a + x.b * star y.a := rfl
@[simp] theorem zero_a : (0 : Sed).a = 0 := rfl
@[simp] theorem zero_b : (0 : Sed).b = 0 := rfl

noncomputable instance : Add Sed := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
noncomputable instance : Neg Sed := ⟨fun x => ⟨-x.a, -x.b⟩⟩
noncomputable instance : Star Sed := ⟨fun x => ⟨star x.a, -x.b⟩⟩
@[simp] theorem add_a (x y : Sed) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Sed) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Sed) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Sed) : (-x).b = -x.b := rfl
@[simp] theorem star_a' (x : Sed) : (star x).a = star x.a := rfl
@[simp] theorem star_b' (x : Sed) : (star x).b = -x.b := rfl

noncomputable def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
noncomputable def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
noncomputable def qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩

-- the convention-matched zero-divisor pair:  (e₁+e₁₀)(e₄−e₁₅) = 0  in dim 16.
noncomputable def u : Sed := ⟨⟨qi, 0⟩, ⟨qj, 0⟩⟩
noncomputable def v : Sed := ⟨⟨0, 1⟩, ⟨0, -qk⟩⟩

theorem sed_has_zero_divisor : u * v = 0 := by
  simp only [u, v, qi, qj, qk]
  ext <;>
    simp only [Sed.mul_a, Sed.mul_b, Sed.zero_a, Sed.zero_b,
      Oct.mul_a, Oct.mul_b, Oct.add_a, Oct.add_b, Oct.sub_a, Oct.sub_b,
      Oct.neg_a, Oct.neg_b, Oct.star_a, Oct.star_b, Oct.mk_a, Oct.mk_b,
      Oct.zero_a, Oct.zero_b,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    ring

theorem u_ne_zero : u ≠ 0 := by
  intro h
  have key : (1 : ℝ) = 0 := congrArg (fun s : Sed => s.a.a.imI) h
  norm_num at key

theorem v_ne_zero : v ≠ 0 := by
  intro h
  have hc := congrArg (fun s : Sed => s.a.b) h
  simp only [v, Sed.zero_a, Oct.zero_b, Oct.mk_b] at hc
  exact one_ne_zero hc

-- 𝕊 (the rung a 3-point set addresses — a k-point set, not a throne; corrected 2026-12-02) is NOT a division algebra: nonzero x, y with x*y = 0.
theorem sedenion_not_division : ∃ x y : Sed, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨u, v, u_ne_zero, v_ne_zero, sed_has_zero_divisor⟩

end Sed
end Realization.Tenet.Sedenion

#print axioms Realization.Tenet.Sedenion.Sed.sedenion_not_division
