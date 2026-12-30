import Realization.Tenet.Lorentzian
import Mathlib.Tactic.NormNum

/-!
Section 5B. The integer test uses the third trace of 6 CJ − tr(CJ) I.
All variables represent full matrices, including the mixed blocks. The two
congruences use the actual Jwedge and WickInv from the imported project.
-/

noncomputable section
namespace Gravity2Audit.Frame
open scoped Matrix
open Realization.Tenet.Covariance Realization.Tenet.Lorentzian

abbrev M (R : Type) := Matrix (Fin 6) (Fin 6) R

variable {R : Type} [CommRing R]

def center (A : M R) : M R := (6 : R) • A - A.trace • (1 : M R)
def cubic (C : M R) : R := ((center (C * Jwedge)) ^ 3).trace

theorem shift (C : M R) (t : R) : cubic (C + t • Jwedge) = cubic C := by
  have h : center ((C + t • Jwedge) * Jwedge) = center (C * Jwedge) := by
    rw [add_mul, Matrix.smul_mul, Jwedge_mul_self]
    unfold center
    rw [smul_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, smul_smul, mul_comm t,
        add_smul]
    abel
  unfold cubic
  rw [h]

private theorem trace_conjugate {T U : M R} (hi : U * T = 1) (A : M R) :
    (T * A * U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hi, one_mul]

private theorem center_conjugate {T U : M R} (h : T * U = 1) (hi : U * T = 1)
    (A : M R) (d : R) :
    center (d • (T * A * U)) = d • (T * center A * U) := by
  unfold center
  rw [Matrix.trace_smul, trace_conjugate hi, smul_eq_mul, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, h,
      smul_sub, smul_smul, smul_smul, smul_smul, mul_comm d 6]

private theorem cube_conjugate {T U : M R} (hi : U * T = 1)
    (A : M R) (d : R) : (d • (T * A * U)) ^ 3 = d ^ 3 • (T * A ^ 3 * U) := by
  have hmul (B D : M R) : T * B * U * (T * D * U) = T * (B * D) * U := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (T * B) U, hi, mul_one, mul_assoc T B]
  rw [smul_pow, pow_succ (T * A * U) 2, pow_two (T * A * U), hmul, hmul,
      pow_succ A 2, pow_two A]

theorem congruence (T U C : M R) (d : R) (ht : T * U = 1) (hi : U * T = 1)
    (hj : Tᵀ * Jwedge * T = d • Jwedge) :
    cubic (T * C * Tᵀ) = d ^ 3 * cubic C := by
  have h : T * C * Tᵀ * Jwedge = d • (T * (C * Jwedge) * U) := by
    calc
      _ = T * C * (Tᵀ * Jwedge * T) * U := by simp only [mul_assoc, ht, mul_one]
      _ = _ := by rw [hj, Matrix.mul_smul, Matrix.smul_mul, mul_assoc T C]
  unfold cubic
  rw [h, center_conjugate ht hi, cube_conjugate hi,
      Matrix.trace_smul, trace_conjugate hi, smul_eq_mul]

theorem wick (C : M ℂ) : cubic (WickInv * C * WickInv) = Complex.I * cubic C := by
  have ht : WickInvᵀ = WickInv := Matrix.diagonal_transpose _
  have hj : WickInvᵀ * Jwedge * WickInv = -Complex.I • Jwedge := by
    rw [ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WickInv, Jwedge, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h := congruence _ _ C _ wick_inv_mul wick_mul_inv hj
  rwa [ht, pow_succ, pow_two, neg_mul_neg, Complex.I_mul_I, neg_mul_neg, one_mul] at h

/-- Scalar extension on the entire matrix. -/
def extend (f : R →+* ℂ) : M R →+* M ℂ := f.mapMatrix

private theorem extend_smul (f : R →+* ℂ) (r : R) (A : M R) :
    extend f (r • A) = f r • extend f A := by
  ext i j
  change f (r * (A i j)) = f r * f (A i j)
  rw [map_mul]

private theorem extend_trace (f : R →+* ℂ) (A : M R) :
    (extend f A).trace = f A.trace := (AddMonoidHom.map_trace f A).symm

private theorem extend_pair (f : R →+* ℂ) : extend f Jwedge = Jwedge := by
  ext i j
  change f (Jwedge i j) = Jwedge i j
  fin_cases i <;> fin_cases j <;> simp [Jwedge]

theorem extend_cubic (f : R →+* ℂ) (C : M R) :
    cubic (extend f C) = f (cubic C) := by
  unfold cubic center
  rw [← extend_trace, map_pow, map_sub, extend_smul, extend_smul, map_ofNat, map_one,
      ← extend_trace, map_mul, extend_pair]

theorem cubic_smul (d : R) (C : M R) : cubic (d • C) = d ^ 3 * cubic C := by
  have h : center ((d • C) * Jwedge) = d • center (C * Jwedge) := by
    unfold center
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul,
        smul_smul, smul_smul, mul_comm d 6]
  unfold cubic
  rw [h, smul_pow, Matrix.trace_smul, smul_eq_mul]

/-- K is the integer sum of the exactly scaled binary entries. The equality
of the two extensions is the data premise, with d the full mean divisor. -/
theorem integer_certificate (K : M ℤ) (C : M ℝ) (d : ℂ)
    (hc : cubic K ≠ 0)
    (hs : extend (Int.castRingHom ℂ) K = d • extend Complex.ofRealHom C) :
    cubic C ≠ 0 := by
  intro h
  have he := congrArg cubic hs
  rw [extend_cubic, cubic_smul, extend_cubic, h, map_zero, mul_zero] at he
  change ((cubic K : ℤ) : ℂ) = 0 at he
  exact hc (Int.cast_eq_zero.mp he)

/-- Any complex frame scaling the pairing by a nonzero real number, with
arbitrary shifts on either side of Wick rotation, fails the reality test. -/
theorem no_real (C D : M ℝ) (hc : cubic C ≠ 0)
    (T U : M ℂ) (d : ℝ) (hd : d ≠ 0) (ht : T * U = 1) (hi : U * T = 1)
    (hj : Tᵀ * Jwedge * T = (d : ℂ) • Jwedge) (s t : ℂ) :
    WickInv * (T * (extend Complex.ofRealHom C + s • Jwedge) * Tᵀ) * WickInv +
       t • Jwedge ≠ extend Complex.ofRealHom D := by
  intro h
  have he := congrArg cubic h
  rw [shift, wick, congruence _ _ _ _ ht hi hj, shift, extend_cubic, extend_cubic] at he
  have hzero := congrArg Complex.im he
  rw [Complex.I_mul_im, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im] at hzero
  exact mul_ne_zero (pow_ne_zero _ hd) hc hzero

#print axioms shift
#print axioms congruence
#print axioms wick
#print axioms extend_cubic
#print axioms cubic_smul
#print axioms integer_certificate
#print axioms no_real

end Gravity2Audit.Frame
