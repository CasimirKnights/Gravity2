import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Notation
import Realization.Tenet.Covariance
import Realization.Tenet.StressBalance

/-!
# StressSpace — the record's equation is the vanishing of the field's trace-free stress

Rewritten 2026-12-16 (the audit of that day, finding 1 and draft D16; the file as it was is kept in
`~/Desktop/sedi/seed_forge/_backups/StressSpace.lean.20261216_before_audit_fix`). The earlier file stated `0 = 0`,
`p = p` and `4a − 4b = 4(a − b)` under three of these names, and its fourth theorem took typed linear forms as
hypotheses. Here the stress map is DEFINED from the moment matrix, and every theorem is about that definition.

The objects. `C` is the 6 × 6 moment matrix of the six two-form components in the order (01, 02, 03, 12, 13, 23)
(`Covariance.pairIdx`). `mom C a b c d = ⟨F_ab F_cd⟩` reads it with the orientation signs (`pairOf`, `pairSign`),
so `mom` is antisymmetric in each index pair (`mom_antisymm_left`, `mom_antisymm_right`). `stressOf C` is the
expected trace-free stress of a Euclidean two-form field in the flat geometry,

  `T_μν = Σ_α ⟨F_μα F_να⟩ − ¼ δ_μν Σ_αβ ⟨F_αβ F_αβ⟩`,

the map `gauge_stress(C, 1)` of `python_algos/sedenion_sm/total_stress_balance.py` (equal on 200 matrices, and the
identities below exact on a general `C`, in `gravity_lean_checks.py`, log target T180). `J` is the actual wedge
pairing `Covariance.Jwedge`.

* `stress_kills_even` : `T(C + J C J) = 0` for every symmetric `C`: the stress does not see the J-even part.
* `stress_recovers_odd` : `oddOf (T C) = C − J C J` for every symmetric `C`: the J-odd part is an explicit linear
  function of the ten stress components.
* `stress_kernel` : for symmetric `C`, `T C = 0 ↔ C = J C J`.
* `odd_determined` : for symmetric `C`, `D`: `T C = T D ↔ C − J C J = D − J D J` (the stress is one-to-one on the
  nine J-odd directions).
* `cross_block_is_stress` : for symmetric `C`, `(1 + J) C (1 − J) = 0 ↔ T C = 0`: the record's equation at the flat
  geometry `H = 1`, in its cross-block form, IS the vanishing of the trace-free stress.
* `equation_is_stress_in_frame` : for every frame `E` of determinant one, with `H = (Λ²E)ᵀ Λ²E` the geometry whose
  orthonormal coframe is `E` (by `KernelSign.twoFormMetric_frame`, the two-form metric of `E⁻¹E⁻ᵀ`), and every
  symmetric `C`: `H C H = J C J ↔ T(Λ²E C (Λ²E)ᵀ) = 0`. The record's equation in a geometry is the vanishing of
  the trace-free stress measured in that geometry's orthonormal frame.
* Non-vacuity: `stress_vacuum` (the uniform vacuum has no stress), `stress_radiation` (a symmetric `C` whose stress is
  not zero: `T₀₀ = −9/2` for `C = diag(1, 1, 1, 4, 4, 4)`).
-/

namespace Realization.Tenet.StressSpace

open Realization.Tenet.Covariance
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- The index of the two-form component `F_ab` in the order (01, 02, 03, 12, 13, 23); the diagonal is never read
(its sign is `0`). -/
def pairOf : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- The orientation sign of `F_ab` relative to the stored component: `+1` for `a < b`, `−1` for `a > b`, `0` for
`a = b`. -/
def pairSign : Fin 4 → Fin 4 → K :=
  ![![0, 1, 1, 1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![-1, -1, -1, 0]]

/-- `pairOf` agrees with `Covariance.pairIdx`, and the stored orientation is `+1`. -/
theorem pairOf_pairIdx (I : Fin 6) :
    pairOf (pairIdx I).1 (pairIdx I).2 = I ∧ (pairSign (pairIdx I).1 (pairIdx I).2 : K) = 1 := by
  fin_cases I <;> simp [pairOf, pairSign, pairIdx]

/-- `F_ba` and `F_ab` are stored in the same component. -/
theorem pairOf_symm : ∀ a b : Fin 4, pairOf b a = pairOf a b := by decide

/-- `F_ba = −F_ab`: the orientation sign is antisymmetric. -/
theorem pairSign_antisymm (a b : Fin 4) : (pairSign b a : K) = -pairSign a b := by
  fin_cases a <;> fin_cases b <;> simp [pairSign]

/-- The moment `⟨F_ab F_cd⟩` read from `C`. -/
def mom (C : Matrix (Fin 6) (Fin 6) K) (a b c d : Fin 4) : K :=
  pairSign a b * pairSign c d * C (pairOf a b) (pairOf c d)

theorem mom_antisymm_left (C : Matrix (Fin 6) (Fin 6) K) (a b c d : Fin 4) : mom C b a c d = -mom C a b c d := by
  unfold mom
  rw [pairSign_antisymm a b, pairOf_symm a b]
  ring

theorem mom_antisymm_right (C : Matrix (Fin 6) (Fin 6) K) (a b c d : Fin 4) :
    mom C a b d c = -mom C a b c d := by
  unfold mom
  rw [pairSign_antisymm c d, pairOf_symm c d]
  ring

/-- Transposing `C` exchanges the two pairs: `⟨F_ab F_cd⟩` of `Cᵀ` is `⟨F_cd F_ab⟩` of `C`. -/
theorem mom_transpose (C : Matrix (Fin 6) (Fin 6) K) (a b c d : Fin 4) : mom Cᵀ a b c d = mom C c d a b := by
  unfold mom
  rw [Matrix.transpose_apply]
  ring

/-- THE STRESS MAP. The expected trace-free stress of the two-form field whose moments are `C`, in the flat
Euclidean geometry: `T_μν = Σ_α ⟨F_μα F_να⟩ − ¼ δ_μν Σ_αβ ⟨F_αβ F_αβ⟩`. -/
def stressOf (C : Matrix (Fin 6) (Fin 6) K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun μ ν =>
    (∑ α, mom C μ α ν α) - (1 / 4 : K) * (if μ = ν then ∑ α, ∑ β, mom C α β α β else 0)

/-- The J-odd part recovered from a symmetric stress `S` (rows read off by hand and checked exactly, T180). -/
def oddOf (S : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 6) (Fin 6) K :=
  !![S 0 0 + S 1 1, S 1 2, S 1 3, -S 0 2, -S 0 3, 0;
     S 1 2, S 0 0 + S 2 2, S 2 3, S 0 1, 0, -S 0 3;
     S 1 3, S 2 3, S 0 0 + S 3 3, 0, S 0 1, S 0 2;
     -S 0 2, S 0 1, 0, -(S 0 0 + S 3 3), S 2 3, -S 1 3;
     -S 0 3, 0, S 0 1, S 2 3, -(S 0 0 + S 2 2), S 1 2;
     0, -S 0 3, S 0 2, -S 1 3, S 1 2, -(S 0 0 + S 1 1)]

set_option maxHeartbeats 1000000 in
/-- The stress of `Cᵀ` is the transposed stress. -/
theorem stressOf_transpose (C : Matrix (Fin 6) (Fin 6) K) : stressOf Cᵀ = (stressOf C)ᵀ := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [stressOf, mom, pairSign, pairOf, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 1000000 in
theorem stressOf_add (C D : Matrix (Fin 6) (Fin 6) K) : stressOf (C + D) = stressOf C + stressOf D := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [stressOf, mom, pairSign, pairOf, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 1000000 in
theorem stressOf_sub (C D : Matrix (Fin 6) (Fin 6) K) : stressOf (C - D) = stressOf C - stressOf D := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [stressOf, mom, pairSign, pairOf, Fin.sum_univ_four] <;> ring

theorem oddOf_zero : oddOf (0 : Matrix (Fin 4) (Fin 4) K) = 0 := by
  ext I L
  fin_cases I <;> fin_cases L <;> simp [oddOf]

theorem oddOf_add (S T : Matrix (Fin 4) (Fin 4) K) : oddOf (S + T) = oddOf S + oddOf T := by
  ext I L
  fin_cases I <;> fin_cases L <;> simp [oddOf] <;> ring

set_option maxHeartbeats 1000000 in
/-- For EVERY `C`, symmetric or not: the stress of the J-even combination `C + J C J` is antisymmetric. -/
theorem stress_even_antisymm (C : Matrix (Fin 6) (Fin 6) K) :
    stressOf (C + Jwedge * C * Jwedge) + (stressOf (C + Jwedge * C * Jwedge))ᵀ = 0 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [stressOf, mom, pairSign, pairOf, Fin.sum_univ_four, Jwedge_conj_apply, jsgn, jpart] <;> ring

set_option maxHeartbeats 1000000 in
/-- For EVERY `C`, symmetric or not: the J-odd part of the symmetrised `C` is `oddOf` of the symmetrised stress. -/
theorem odd_of_stress_sym (C : Matrix (Fin 6) (Fin 6) K) :
    C + Cᵀ - Jwedge * (C + Cᵀ) * Jwedge = oddOf (stressOf C + (stressOf C)ᵀ) := by
  ext I L
  fin_cases I <;> fin_cases L <;>
    simp [oddOf, stressOf, mom, pairSign, pairOf, Fin.sum_univ_four, Jwedge_conj_apply, jsgn, jpart] <;> ring

/-- In characteristic zero, `X + X = 0` forces `X = 0`, entry by entry. -/
theorem eq_zero_of_add_self {m n : Type*} {X : Matrix m n K} (h : X + X = 0) : X = 0 := by
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [Matrix.add_apply, Matrix.zero_apply] at hij
  have h2 : (2 : K) * X i j = 0 := by rw [two_mul]; exact hij
  rw [Matrix.zero_apply]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- THE STRESS DOES NOT SEE THE J-EVEN PART: `T(C + J C J) = 0` for every symmetric `C`. -/
theorem stress_kills_even (C : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) :
    stressOf (C + Jwedge * C * Jwedge) = 0 := by
  have hX : (C + Jwedge * C * Jwedge)ᵀ = C + Jwedge * C * Jwedge := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hC, Jwedge_transpose, Matrix.mul_assoc]
  have h := stress_even_antisymm C
  rw [← stressOf_transpose, hX] at h
  exact eq_zero_of_add_self h

/-- THE STRESS RECOVERS THE J-ODD PART: for every symmetric `C`, `oddOf (T C) = C − J C J`. -/
theorem stress_recovers_odd (C : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) :
    oddOf (stressOf C) = C - Jwedge * C * Jwedge := by
  have hT : (stressOf C)ᵀ = stressOf C := by rw [← stressOf_transpose, hC]
  have h := odd_of_stress_sym C
  rw [hT, hC, oddOf_add] at h
  have h2 : (oddOf (stressOf C) - (C - Jwedge * C * Jwedge)) + (oddOf (stressOf C) - (C - Jwedge * C * Jwedge))
      = 0 := by
    calc (oddOf (stressOf C) - (C - Jwedge * C * Jwedge)) + (oddOf (stressOf C) - (C - Jwedge * C * Jwedge))
        = (oddOf (stressOf C) + oddOf (stressOf C)) - (C + C - Jwedge * (C + C) * Jwedge) := by noncomm_ring
      _ = 0 := by rw [← h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_add_self h2)

/-- THE KERNEL OF THE STRESS IS EXACTLY THE J-EVEN PART: for symmetric `C`, `T C = 0 ↔ C = J C J`. -/
theorem stress_kernel (C : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) :
    stressOf C = 0 ↔ C = Jwedge * C * Jwedge := by
  constructor
  · intro hT
    have h := odd_of_stress_sym C
    rw [hT, hC, Matrix.transpose_zero, add_zero, oddOf_zero] at h
    have h2 : (C - Jwedge * C * Jwedge) + (C - Jwedge * C * Jwedge) = 0 := by
      calc (C - Jwedge * C * Jwedge) + (C - Jwedge * C * Jwedge)
          = C + C - Jwedge * (C + C) * Jwedge := by noncomm_ring
        _ = 0 := h
    exact sub_eq_zero.mp (eq_zero_of_add_self h2)
  · intro hJ
    have h := stress_kills_even C hC
    rw [← hJ, stressOf_add] at h
    exact eq_zero_of_add_self h

/-- THE STRESS IS ONE-TO-ONE ON THE J-ODD PART: for symmetric `C`, `D`, equal stresses exactly when equal J-odd
parts. -/
theorem odd_determined (C D : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) (hD : Dᵀ = D) :
    stressOf C = stressOf D ↔ C - Jwedge * C * Jwedge = D - Jwedge * D * Jwedge := by
  constructor
  · intro h
    rw [← stress_recovers_odd C hC, ← stress_recovers_odd D hD, h]
  · intro h
    have hCD : (C - D)ᵀ = C - D := by rw [Matrix.transpose_sub, hC, hD]
    have hJ : C - D = Jwedge * (C - D) * Jwedge := by
      have e : Jwedge * (C - D) * Jwedge = Jwedge * C * Jwedge - Jwedge * D * Jwedge := by noncomm_ring
      rw [e]
      calc C - D = (C - Jwedge * C * Jwedge) - (D - Jwedge * D * Jwedge)
            + (Jwedge * C * Jwedge - Jwedge * D * Jwedge) := by noncomm_ring
        _ = Jwedge * C * Jwedge - Jwedge * D * Jwedge := by rw [h, sub_self, zero_add]
    have h0 := (stress_kernel (C - D) hCD).mpr hJ
    rw [stressOf_sub] at h0
    exact sub_eq_zero.mp h0

/-- THE RECORD'S EQUATION AT THE FLAT GEOMETRY IS THE VANISHING OF THE TRACE-FREE STRESS: for symmetric `C`, the
cross block of `H = 1`, `(1 + J) C (1 − J)`, vanishes exactly when `T C = 0`. -/
theorem cross_block_is_stress (C : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) :
    (1 + Jwedge) * C * (1 - Jwedge) = 0 ↔ stressOf C = 0 := by
  have h := StressBalance.stress_balance_Jwedge_iff (1 : Matrix (Fin 6) (Fin 6) K) C Matrix.transpose_one hC
    (by rw [Matrix.mul_one, Matrix.one_mul])
  simp only [Matrix.mul_one, Matrix.one_mul] at h
  rw [stress_kernel C hC]
  exact h.symm

/-- THE RECORD'S EQUATION IN ANY GEOMETRY WITH A DETERMINANT-ONE FRAME IS THE VANISHING OF THE TRACE-FREE STRESS
MEASURED IN THAT FRAME. For a frame `E` with inverse `F` and `det E = 1`, the geometry `H = (Λ²E)ᵀ Λ²E` and a
symmetric field `C`: `H C H = J C J` holds exactly when the stress of the field written in the frame,
`T(Λ²E C (Λ²E)ᵀ)`, vanishes. -/
theorem equation_is_stress_in_frame (E F : Matrix (Fin 4) (Fin 4) K) (hEF : E * F = 1) (hFE : F * E = 1)
    (hdet : E.det = 1) (C : Matrix (Fin 6) (Fin 6) K) (hC : Cᵀ = C) :
    ((wedge2 E)ᵀ * wedge2 E) * C * ((wedge2 E)ᵀ * wedge2 E) = Jwedge * C * Jwedge ↔
      stressOf (wedge2 E * C * (wedge2 E)ᵀ) = 0 := by
  have hM : wedge2 E * wedge2 F = 1 := by rw [← wedge2_mul, hEF, wedge2_one]
  have hM' : wedge2 F * wedge2 E = 1 := by rw [← wedge2_mul, hFE, wedge2_one]
  have hdetF : F.det = 1 := by
    have h := congrArg Matrix.det hEF
    rwa [Matrix.det_mul, Matrix.det_one, hdet, one_mul] at h
  have hH1 : (wedge2 F)ᵀ * ((wedge2 E)ᵀ * wedge2 E) * wedge2 F = 1 := by
    calc (wedge2 F)ᵀ * ((wedge2 E)ᵀ * wedge2 E) * wedge2 F
        = (wedge2 E * wedge2 F)ᵀ * (wedge2 E * wedge2 F) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, Matrix.transpose_one, Matrix.mul_one]
  have hCback : wedge2 F * (wedge2 E * C * (wedge2 E)ᵀ) * (wedge2 F)ᵀ = C := by
    calc wedge2 F * (wedge2 E * C * (wedge2 E)ᵀ) * (wedge2 F)ᵀ
        = (wedge2 F * wedge2 E) * C * (wedge2 F * wedge2 E)ᵀ := by
          rw [Matrix.transpose_mul (wedge2 F) (wedge2 E)]; simp only [Matrix.mul_assoc]
      _ = C := by rw [hM', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hC' : (wedge2 E * C * (wedge2 E)ᵀ)ᵀ = wedge2 E * C * (wedge2 E)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hC, Matrix.mul_assoc]
  rw [stress_kernel _ hC']
  constructor
  · intro h
    have h' := selection_frame_covariant E F hEF hFE hdet _ C h
    rw [hH1, Matrix.one_mul, Matrix.mul_one] at h'
    exact h'
  · intro h
    have h1 : (1 : Matrix (Fin 6) (Fin 6) K) * (wedge2 E * C * (wedge2 E)ᵀ) * 1 =
        Jwedge * (wedge2 E * C * (wedge2 E)ᵀ) * Jwedge := by
      rw [Matrix.one_mul, Matrix.mul_one]; exact h
    have h' := selection_frame_covariant F E hFE hEF hdetF 1 _ h1
    rw [hCback, Matrix.mul_one] at h'
    exact h'

/-- Non-vacuity: the uniform vacuum `C = 1` is J-even and has no stress. -/
theorem stress_vacuum : stressOf (1 : Matrix (Fin 6) (Fin 6) K) = 0 :=
  (stress_kernel 1 Matrix.transpose_one).mpr (by rw [Matrix.mul_one, Jwedge_mul_self])

/-- Non-vacuity: the radiation-like field `C = diag(1, 1, 1, 4, 4, 4)` (symmetric, not J-even) has nonzero stress,
`T₀₀ = −9/2`; so by `stress_kernel` it is not J-even, and the flat geometry does not solve the equation for it. -/
theorem stress_radiation :
    stressOf (Matrix.diagonal ![1, 1, 1, 4, 4, 4] : Matrix (Fin 6) (Fin 6) K) 0 0 = -9 / 2 := by
  simp [stressOf, mom, pairSign, pairOf, Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num

end Realization.Tenet.StressSpace
