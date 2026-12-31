import Mathlib

namespace Realization.Tenet.Composition

-- The no-zero-divisor engine: an anisotropic, multiplicative ℝ-norm forbids annihilation.
theorem noZeroDivisors_of_anisotropic_mulNorm
    {A : Type*} [Mul A] [Zero A] (N : A → ℝ)
    (hzero : N 0 = 0)
    (haniso : ∀ a : A, N a = 0 → a = 0)
    (hmul : ∀ a b : A, N (a * b) = N a * N b)
    {a b : A} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  have h : N a * N b = 0 := by rw [← hmul, hab, hzero]
  rcases mul_eq_zero.mp h with ha | hb
  · exact Or.inl (haniso a ha)
  · exact Or.inr (haniso b hb)

-- k=1 throne: ℍ (dim 4) is non-annihilable, via Mathlib's multiplicative anisotropic normSq.
theorem quaternion_nonannihilable {a b : Quaternion ℝ} (hab : a * b = 0) : a = 0 ∨ b = 0 :=
  noZeroDivisors_of_anisotropic_mulNorm (fun x => Quaternion.normSq x)
    (map_zero Quaternion.normSq)
    (fun _x hx => Quaternion.normSq_eq_zero.mp hx)
    (fun x y => map_mul Quaternion.normSq x y) hab

end Realization.Tenet.Composition

#print axioms Realization.Tenet.Composition.noZeroDivisors_of_anisotropic_mulNorm
#print axioms Realization.Tenet.Composition.quaternion_nonannihilable
