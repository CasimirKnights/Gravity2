import Realization.Tenet.Composition

namespace Realization.Tenet.Octonion

-- 𝕆 = Cayley–Dickson double of ℍ: a pair of quaternions.
@[ext] structure Oct where
  a : Quaternion ℝ
  b : Quaternion ℝ

namespace Oct

instance : Zero Oct := ⟨⟨0, 0⟩⟩
noncomputable instance : Mul Oct :=
  ⟨fun x y => ⟨x.a * y.a - star y.b * x.b, y.b * x.a + x.b * star y.a⟩⟩

@[simp] theorem zero_a : (0 : Oct).a = 0 := rfl
@[simp] theorem zero_b : (0 : Oct).b = 0 := rfl
@[simp] theorem mul_a (x y : Oct) : (x * y).a = x.a * y.a - star y.b * x.b := rfl
@[simp] theorem mul_b (x y : Oct) : (x * y).b = y.b * x.a + x.b * star y.a := rfl

-- additive structure + conjugation, needed to Cayley–Dickson-double 𝕆 into the sedenion 𝕊.
noncomputable instance : Add Oct := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
noncomputable instance : Neg Oct := ⟨fun x => ⟨-x.a, -x.b⟩⟩
noncomputable instance : Sub Oct := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
noncomputable instance : Star Oct := ⟨fun x => ⟨star x.a, -x.b⟩⟩
@[simp] theorem add_a (x y : Oct) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Oct) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Oct) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Oct) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Oct) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Oct) : (x - y).b = x.b - y.b := rfl
@[simp] theorem star_a (x : Oct) : (star x).a = star x.a := rfl
@[simp] theorem star_b (x : Oct) : (star x).b = -x.b := rfl
@[simp] theorem mk_a (p q : Quaternion ℝ) : (Oct.mk p q).a = p := rfl
@[simp] theorem mk_b (p q : Quaternion ℝ) : (Oct.mk p q).b = q := rfl

-- the Cayley–Dickson norm: sum of the two quaternion norms.
noncomputable def N (x : Oct) : ℝ := Quaternion.normSq x.a + Quaternion.normSq x.b

theorem N_zero : N (0 : Oct) = 0 := by simp [N]

-- anisotropy: free, from positive-definiteness of the quaternion norm over ℝ.
theorem N_eq_zero {x : Oct} (h : N x = 0) : x = 0 := by
  obtain ⟨xa, xb⟩ := x
  have h' : Quaternion.normSq xa + Quaternion.normSq xb = 0 := h
  have hna : (0:ℝ) ≤ Quaternion.normSq xa := Quaternion.normSq_nonneg
  have hnb : (0:ℝ) ≤ Quaternion.normSq xb := Quaternion.normSq_nonneg
  have a0 : Quaternion.normSq xa = 0 := le_antisymm (by linarith) hna
  have b0 : Quaternion.normSq xb = 0 := le_antisymm (by linarith) hnb
  have hxa : xa = 0 := Quaternion.normSq_eq_zero.mp a0
  have hxb : xb = 0 := Quaternion.normSq_eq_zero.mp b0
  subst hxa; subst hxb; rfl

-- Hurwitz composition law for 𝕆 = CD-double of ℍ (Degen's eight-square identity), by components.
theorem normMul (x y : Oct) : N (x * y) = N x * N y := by
  simp only [N, mul_a, mul_b, Quaternion.normSq_def,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

-- the engine fires: non-annihilable GIVEN the composition (Hurwitz) law.
theorem nonannihilable_of_normMul
    (hmul : ∀ x y : Oct, N (x * y) = N x * N y)
    {x y : Oct} (hxy : x * y = 0) : x = 0 ∨ y = 0 :=
  Realization.Tenet.Composition.noZeroDivisors_of_anisotropic_mulNorm N
    N_zero (fun _ ha => N_eq_zero ha) hmul hxy

-- 𝕆 (k=2, the twin rung) is non-annihilable — the last division algebra, unconditional.
theorem octonion_nonannihilable {x y : Oct} (hxy : x * y = 0) : x = 0 ∨ y = 0 :=
  nonannihilable_of_normMul normMul hxy

end Oct
end Realization.Tenet.Octonion

#print axioms Realization.Tenet.Octonion.Oct.normMul
#print axioms Realization.Tenet.Octonion.Oct.octonion_nonannihilable
