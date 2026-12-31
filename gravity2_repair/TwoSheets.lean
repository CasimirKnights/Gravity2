import Realization.Tenet.SphereTear
import Realization.Tenet.StasisHorizonAndCavity
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.Block

/-!
The grading comes from the project. Using a single shared exterior is a
separate assumption. With that gluing, the odd equations are exact.
-/
noncomputable section
namespace GravityTwo.Double
open Realization.Tenet.SphereTear
open scoped Matrix
section Algebra
variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

def grade (p : A × A) : A × A := (p.1,-p.2)

theorem grade_square (p : A × A) : grade (grade p) = p := by simp [grade]

theorem grade_mul (s : Rung R A) (p q : A × A) :
    grade (s.double.mul p q) = s.double.mul (grade p) (grade q) := by
  change (s.mul p.1 q.1 - s.mul (s.st q.2) p.2, -(s.mul q.2 p.1 + s.mul p.2 (s.st q.1))) =
    (s.mul p.1 q.1 - s.mul (s.st (-q.2)) (-p.2), s.mul (-q.2) p.1 + s.mul (-p.2) (s.st q.1))
  simp [add_comm]

theorem grade_isometry (s : Rung R A) (p q : A × A) :
    s.double.ip (grade p) (grade q) = s.double.ip p q := by
  change s.ip p.1 q.1 + s.ip (-p.2) (-q.2) = s.ip p.1 q.1 + s.ip p.2 q.2
  simp
end Algebra

section Shared
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]

/-- Unrestricted exterior x with identical couplings to the two separate copies.
The overall factor 1/2 in the exterior current is included in V. -/
def lifted (L : A →ₗ[ℝ] A) (V : B →ₗ[ℝ] A) (W : A →ₗ[ℝ] B) (D : B →ₗ[ℝ] B)
    (x : A) (a b : B) : A × B × B :=
  (L x + V a + V b, W x + D a, W x + D b)

theorem odd_sector (L : A →ₗ[ℝ] A) (V : B →ₗ[ℝ] A) (W : A →ₗ[ℝ] B)
    (D : B →ₗ[ℝ] B) (a : B) :
    lifted L V W D 0 a (-a) = (0,D a,-D a) := by simp [lifted]

theorem exact_modes (L₁ L₂ : A →ₗ[ℝ] A) (V₁ V₂ : B →ₗ[ℝ] A) (W₁ W₂ : A →ₗ[ℝ] B)
    (S M : B →ₗ[ℝ] B) (a : B) (t : ℝ) (h : S a = t • M a) :
    lifted L₁ V₁ W₁ S 0 a (-a) = t • lifted L₂ V₂ W₂ M 0 a (-a) := by
  simp [odd_sector,h]

/-- A shared linear boundary measurement gives zero on every antisymmetric state. -/
theorem holonomy_cancel (F : B →ₗ[ℝ] A) (a : B) : F a + F (-a) = 0 := by simp

/-- Applies to any evolution commuting with the exchange, and any linear
output invariant under it. The proof is independent of the excitation energy. -/
theorem no_even_output (P E : A →ₗ[ℝ] A) (readout : A →ₗ[ℝ] ℝ) (a : A)
    (hcomm : ∀ x, P (E x) = E (P x)) (hodd : P a = -a)
    (heven : ∀ x, readout (P x) = readout x) : readout (E a) = 0 := by
  have h := heven (E a)
  rw [hcomm,hodd,map_neg,map_neg] at h
  linarith

omit [Module ℝ B] in
/-- A nonlinear force commuting with sheet exchange and odd under total
field inversion preserves a pure difference field. -/
theorem nonlinear_cancel (f : A × B × B → A × B × B) (a : B)
    (swap : ∀ x u v, f (x,v,u) = ((f (x,u,v)).1,(f (x,u,v)).2.2,(f (x,u,v)).2.1))
    (inv : ∀ x u v, f (-x,-u,-v) = -f (x,u,v)) :
    (f (0,a,-a)).1 = 0 ∧ (f (0,a,-a)).2.2 = -(f (0,a,-a)).2.1 := by
  have h := inv 0 a (-a)
  rw [neg_zero,neg_neg,swap 0 a (-a)] at h
  have hf : (f (0,a,-a)).1 = -(f (0,a,-a)).1 := congrArg Prod.fst h
  constructor
  · have hz : (2:ℝ) • (f (0,a,-a)).1 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hf
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · exact congrArg (fun t => t.2.1) h
end Shared

section Moments
open Matrix
variable {n m : Type*} [Fintype n] [Fintype m]

omit [Fintype m] in
theorem sheet_cost (h : Matrix n n ℝ) (e o : Matrix n m ℝ) :
    (e+o)ᵀ*h*(e+o)+(e-o)ᵀ*h*(e-o) =
      eᵀ*h*e + eᵀ*h*e + oᵀ*h*o + oᵀ*h*o := by
  simp only [transpose_add,transpose_sub,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub]
  abel

omit [Fintype n] in
theorem relative_second_moment (u v : Matrix n m ℝ) :
    (u-v)*(u-v)ᵀ = u*uᵀ + v*vᵀ - (u*vᵀ + v*uᵀ) := by
  simp only [transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel
end Moments

section Occupation
/-- The total occupancy p4+p6 includes only positive oscillators.
The lowest occupied multiplet maximizes it at fixed share. -/
theorem odd_fraction (p4 p6 a b D : ℝ) (ha : 0 < a) (hab : a < b)
    (hp : 0 ≤ p6) (hD : 2*a*p4+2*b*p6 = D) :
    p4+p6 ≤ D/(2*a) ∧ (p4+p6 = D/(2*a) ↔ p6=0) := by
  have hu : 0 < 2*a := by positivity
  rw [le_div_iff₀ hu,eq_div_iff (ne_of_gt hu)]
  constructor
  · nlinarith
  · constructor
    · intro h
      by_contra hc
      have pos : 0 < p6 := lt_of_le_of_ne hp (Ne.symm hc)
      nlinarith
    · intro h
      subst p6
      linarith

theorem site_budget (D : ℝ) :
    let E := 3*D/8 + 6*(D/12) + 12*(D/96)
    E = D ∧ (4/3)*E = 4*D/3 ∧ (4*8)*(D/8) = 3*((4/3)*E) ∧
    D/8 + 4*(D/24) + 4*(D/96) = D/3 := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩
end Occupation

#print axioms grade_square
#print axioms grade_mul
#print axioms grade_isometry
#print axioms odd_sector
#print axioms exact_modes
#print axioms holonomy_cancel
#print axioms no_even_output
#print axioms nonlinear_cancel
#print axioms sheet_cost
#print axioms relative_second_moment
#print axioms odd_fraction
#print axioms site_budget
end GravityTwo.Double
