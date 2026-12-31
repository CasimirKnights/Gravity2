import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Complex.Basic
import Realization.Tenet.Covariance

/-!
# Lorentzian — the source-metric equation in real-time signature

In any ring, `J * J = 1`. Euclidean: `H * J * H = J`, `H * C * H = J * C * J` (`StressBalance`). Real time:
`H * J * H = -J`, `H * C * H = -(J * C * J)`. With `J` the wedge pairing on two-forms, `H` the two-form metric of a Lorentzian
four-metric and `C` the field's moment matrix, `J * H` is the Hodge star, now a complex structure
(`lorentzian_form.py`).

* `star_complex` : `(J * H) * (J * H) = -1`.
* `H_inverse` : `H * (-(J * H * J)) = 1` and `(-(J * H * J)) * H = 1`.
* `self_adjoint` : the real-time equation gives `J * H * C = C * H * J` — the star is self-adjoint for the correlations.
* `equation_of_self_adjoint` : conversely `J * H * C = C * H * J` gives the real-time equation. No condition on `2`.
* `euclidean_of_self_adjoint` : the same converse in Euclidean signature. So in BOTH signatures the nine equations are the one
  statement `J * H * C = C * H * J`; the signature enters only through the constraint `H * J * H = ± J`.
* `star_balance` : `(J * H) * C * (H * J) = -C`: the part of `C` the star leaves invariant — the trace-free stress — is zero.
* `star_commutes`, `star_X_sq`, `HC_conjugate` : the star commutes with `C * J`, `(⋆ C J)² = −(C J)²`, and `H * C` is conjugate to
  `⋆ C J` — the algebra behind uniqueness (the solution with the spectrum of `H * C` in the right half-plane is the principal root).
* `wick_constraint`, `wick_equation` : with `W * J * W = ι * J`, `ι` central, `ι * ι = -1` (`W = diag(i, i, i, 1, 1, 1)`), a
  Euclidean solution `(HE, CE)` is carried to the real-time solution `(W * HE * W, Wi * CE * Wi)`.

Added 2026-12-16 (the audit of that day, row P16, draft D4): the Wick map for the actual pairing, exhibited.
* `Wick`, `WickInv` : `diag(i, i, i, 1, 1, 1)` and its inverse on complex 6 × 6 matrices (`wick_mul_inv`, `wick_inv_mul`).
* `wick_pairing` : `W J W = i • J` for the actual `J` (`Covariance.Jwedge`); `iota = i • 1` is central with square `−1`.
* `wick_concrete` : every Euclidean solution `(HE, CE)` at the actual `J` goes to a real-time solution.
* `wick_flat` : the flat Euclidean geometry goes to `diag(−1, −1, −1, 1, 1, 1)`, which keeps `J` with the real-time sign;
  `wick_changes_pairing` : `W J W ≠ J`.
The uniqueness of the real-time selection (the checklist's E13 "including uniqueness") is not proved here; the
Euclidean uniqueness is `Selection.Hsel_unique`.
-/

namespace Realization.Tenet.Lorentzian

variable {R : Type*} [Ring R] (H J C : R)

theorem star_complex (hH : H * J * H = -J) (hJ : J * J = 1) : (J * H) * (J * H) = -1 := by
  calc (J * H) * (J * H) = J * (H * J * H) := by noncomm_ring
    _ = J * (-J) := by rw [hH]
    _ = -(J * J) := by noncomm_ring
    _ = -1 := by rw [hJ]

theorem H_inverse (hH : H * J * H = -J) (hJ : J * J = 1) :
    H * (-(J * H * J)) = 1 ∧ (-(J * H * J)) * H = 1 := by
  constructor
  · calc H * (-(J * H * J)) = -((H * J * H) * J) := by noncomm_ring
      _ = -((-J) * J) := by rw [hH]
      _ = J * J := by noncomm_ring
      _ = 1 := hJ
  · calc (-(J * H * J)) * H = -(J * (H * J * H)) := by noncomm_ring
      _ = -(J * (-J)) := by rw [hH]
      _ = J * J := by noncomm_ring
      _ = 1 := hJ

theorem self_adjoint (hH : H * J * H = -J) (hJ : J * J = 1) (hC : H * C * H = -(J * C * J)) :
    J * H * C = C * H * J := by
  have hinv := (H_inverse H J hH hJ).1
  calc J * H * C = J * H * C * (H * (-(J * H * J))) := by rw [hinv]; noncomm_ring
    _ = -(J * (H * C * H) * (J * H * J)) := by noncomm_ring
    _ = -(J * (-(J * C * J)) * (J * H * J)) := by rw [hC]
    _ = (J * J) * C * (J * J) * H * J := by noncomm_ring
    _ = C * H * J := by rw [hJ]; noncomm_ring

theorem equation_of_self_adjoint (hH : H * J * H = -J) (hJ : J * J = 1) (h : J * H * C = C * H * J) :
    H * C * H = -(J * C * J) := by
  calc H * C * H = (J * J) * (H * C * H) := by rw [hJ]; noncomm_ring
    _ = J * (J * H * C) * H := by noncomm_ring
    _ = J * (C * H * J) * H := by rw [h]
    _ = J * C * (H * J * H) := by noncomm_ring
    _ = J * C * (-J) := by rw [hH]
    _ = -(J * C * J) := by noncomm_ring

theorem euclidean_of_self_adjoint (hH : H * J * H = J) (hJ : J * J = 1) (h : J * H * C = C * H * J) :
    H * C * H = J * C * J := by
  calc H * C * H = (J * J) * (H * C * H) := by rw [hJ]; noncomm_ring
    _ = J * (J * H * C) * H := by noncomm_ring
    _ = J * (C * H * J) * H := by rw [h]
    _ = J * C * (H * J * H) := by noncomm_ring
    _ = J * C * J := by rw [hH]

theorem star_balance (hJ : J * J = 1) (hC : H * C * H = -(J * C * J)) :
    (J * H) * C * (H * J) = -C := by
  calc (J * H) * C * (H * J) = J * (H * C * H) * J := by noncomm_ring
    _ = J * (-(J * C * J)) * J := by rw [hC]
    _ = -((J * J) * C * (J * J)) := by noncomm_ring
    _ = -C := by rw [hJ]; noncomm_ring

/-- The star commutes with `C * J` (the equation in its self-adjoint form). -/
theorem star_commutes (hJ : J * J = 1) (h : J * H * C = C * H * J) : (J * H) * (C * J) = (C * J) * (J * H) := by
  calc (J * H) * (C * J) = (J * H * C) * J := by noncomm_ring
    _ = (C * H * J) * J := by rw [h]
    _ = C * H * (J * J) := by noncomm_ring
    _ = C * (J * J) * H := by rw [hJ]; noncomm_ring
    _ = (C * J) * (J * H) := by noncomm_ring

/-- `(⋆ · C J)² = −(C J)²`: with the spectrum of `H * C` in the right half-plane, `⋆ · C J` is the principal square root. -/
theorem star_X_sq (hH : H * J * H = -J) (hJ : J * J = 1) (h : J * H * C = C * H * J) :
    ((J * H) * (C * J)) * ((J * H) * (C * J)) = -((C * J) * (C * J)) := by
  have hc := star_commutes H J C hJ h
  have hs := star_complex H J hH hJ
  calc ((J * H) * (C * J)) * ((J * H) * (C * J)) = (J * H) * ((C * J) * (J * H)) * (C * J) := by noncomm_ring
    _ = (J * H) * ((J * H) * (C * J)) * (C * J) := by rw [← hc]
    _ = ((J * H) * (J * H)) * ((C * J) * (C * J)) := by noncomm_ring
    _ = -((C * J) * (C * J)) := by rw [hs]; noncomm_ring

/-- `H * C` is the conjugate by `J` of `⋆ · C J`: the two have the same spectrum. -/
theorem HC_conjugate (hJ : J * J = 1) : J * ((J * H) * (C * J)) * J = H * C := by
  calc J * ((J * H) * (C * J)) * J = (J * J) * H * C * (J * J) := by noncomm_ring
    _ = H * C := by rw [hJ]; noncomm_ring

variable (W Wi ι HE CE : R)

theorem wick_constraint (hWJ : W * J * W = ι * J) (hι : ∀ x : R, ι * x = x * ι) (hι2 : ι * ι = -1)
    (hHE : HE * J * HE = J) : (W * HE * W) * J * (W * HE * W) = -J := by
  calc (W * HE * W) * J * (W * HE * W) = W * HE * (W * J * W) * HE * W := by noncomm_ring
    _ = W * HE * (ι * J) * HE * W := by rw [hWJ]
    _ = W * (HE * ι) * J * HE * W := by noncomm_ring
    _ = W * (ι * HE) * J * HE * W := by rw [← hι HE]
    _ = (W * ι) * (HE * J * HE) * W := by noncomm_ring
    _ = (ι * W) * J * W := by rw [← hι W, hHE]
    _ = ι * (W * J * W) := by noncomm_ring
    _ = ι * (ι * J) := by rw [hWJ]
    _ = (ι * ι) * J := by noncomm_ring
    _ = -J := by rw [hι2]; noncomm_ring

theorem wick_equation (hW : W * Wi = 1) (hW' : Wi * W = 1) (hWJ : W * J * W = ι * J)
    (hι : ∀ x : R, ι * x = x * ι) (hι2 : ι * ι = -1) (hE : HE * CE * HE = J * CE * J) :
    (W * HE * W) * (Wi * CE * Wi) * (W * HE * W) = -(J * (Wi * CE * Wi) * J) := by
  have h1 : W * J = ι * J * Wi := by
    calc W * J = W * J * (W * Wi) := by rw [hW]; noncomm_ring
      _ = (W * J * W) * Wi := by noncomm_ring
      _ = ι * J * Wi := by rw [hWJ]
  have h2 : J * W = ι * (Wi * J) := by
    calc J * W = (Wi * W) * (J * W) := by rw [hW']; noncomm_ring
      _ = Wi * (W * J * W) := by noncomm_ring
      _ = Wi * (ι * J) := by rw [hWJ]
      _ = (Wi * ι) * J := by noncomm_ring
      _ = (ι * Wi) * J := by rw [← hι Wi]
      _ = ι * (Wi * J) := by noncomm_ring
  calc (W * HE * W) * (Wi * CE * Wi) * (W * HE * W)
      = W * HE * (W * Wi) * CE * (Wi * W) * HE * W := by noncomm_ring
    _ = W * (HE * CE * HE) * W := by rw [hW, hW']; noncomm_ring
    _ = W * (J * CE * J) * W := by rw [hE]
    _ = (W * J) * CE * (J * W) := by noncomm_ring
    _ = (ι * J * Wi) * CE * (ι * (Wi * J)) := by rw [h1, h2]
    _ = (ι * J * Wi * CE) * ι * (Wi * J) := by noncomm_ring
    _ = ι * (ι * J * Wi * CE) * (Wi * J) := by rw [← hι (ι * J * Wi * CE)]
    _ = (ι * ι) * (J * (Wi * CE * Wi) * J) := by noncomm_ring
    _ = -(J * (Wi * CE * Wi) * J) := by rw [hι2]; noncomm_ring

/-! ### The Wick map for the actual pairing (2026-12-16; the audit of that day, row P16, draft D4)

`wick_constraint` and `wick_equation` take any `W` with `W J W = ι J`; no such `W` was exhibited for the actual `J`.
Here it is, over the complex numbers: `i` on the three two-forms with a time index (01, 02, 03), `1` on the three
space–space ones (12, 13, 23). -/

section Wick

open Realization.Tenet.Covariance

/-- THE WICK MAP on two-forms: `diag(i, i, i, 1, 1, 1)`. -/
noncomputable def Wick : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![Complex.I, Complex.I, Complex.I, 1, 1, 1]

/-- Its inverse, `diag(−i, −i, −i, 1, 1, 1)`. -/
noncomputable def WickInv : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![-Complex.I, -Complex.I, -Complex.I, 1, 1, 1]

theorem wick_mul_inv : Wick * WickInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wick, WickInv, Matrix.diagonal_apply, Matrix.one_apply]

theorem wick_inv_mul : WickInv * Wick = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wick, WickInv, Matrix.diagonal_apply, Matrix.one_apply]

/-- THE WICK MAP TURNS THE PAIRING BY A QUARTER: `W J W = i J` for the actual `J` (each pair of `J` joins a two-form
with a time index to one without). -/
theorem wick_pairing : Wick * (Jwedge : Matrix (Fin 6) (Fin 6) ℂ) * Wick = Complex.I • Jwedge := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wick, Jwedge, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The scalar `ι = i • 1`: central, and `ι * ι = -1`. -/
noncomputable def iota : Matrix (Fin 6) (Fin 6) ℂ := Complex.I • (1 : Matrix (Fin 6) (Fin 6) ℂ)

theorem iota_central (x : Matrix (Fin 6) (Fin 6) ℂ) : iota * x = x * iota := by
  unfold iota
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem iota_sq : iota * iota = -1 := by
  unfold iota
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]

theorem wick_pairing_iota : Wick * (Jwedge : Matrix (Fin 6) (Fin 6) ℂ) * Wick = iota * Jwedge := by
  rw [wick_pairing]
  unfold iota
  rw [Matrix.smul_mul, Matrix.one_mul]

/-- THE WICK MAP CARRIES EVERY EUCLIDEAN SOLUTION TO A REAL-TIME ONE, for the actual pairing: if `HE J HE = J` and
`HE CE HE = J CE J`, then `HR = W HE W` and `CR = W⁻¹ CE W⁻¹` satisfy `HR J HR = −J` and `HR CR HR = −J CR J`. -/
theorem wick_concrete (HE CE : Matrix (Fin 6) (Fin 6) ℂ) (hc : HE * Jwedge * HE = Jwedge)
    (hE : HE * CE * HE = Jwedge * CE * Jwedge) :
    (Wick * HE * Wick) * Jwedge * (Wick * HE * Wick) = -Jwedge ∧
      (Wick * HE * Wick) * (WickInv * CE * WickInv) * (Wick * HE * Wick) =
        -(Jwedge * (WickInv * CE * WickInv) * Jwedge) :=
  ⟨wick_constraint (J := Jwedge) (W := Wick) (ι := iota) (HE := HE) wick_pairing_iota iota_central iota_sq hc,
    wick_equation (J := Jwedge) (W := Wick) (Wi := WickInv) (ι := iota) (HE := HE) (CE := CE) wick_mul_inv
      wick_inv_mul wick_pairing_iota iota_central iota_sq hE⟩

/-- Non-vacuity: the flat Euclidean geometry goes to the Minkowski two-form metric `diag(−1, −1, −1, 1, 1, 1)`,
which keeps the pairing with the real-time sign. -/
theorem wick_flat : Wick * 1 * Wick = Matrix.diagonal ![-1, -1, -1, 1, 1, 1] ∧
    Matrix.diagonal ![(-1 : ℂ), -1, -1, 1, 1, 1] * Jwedge * Matrix.diagonal ![(-1 : ℂ), -1, -1, 1, 1, 1] =
      -Jwedge := by
  have hW : Wick * 1 * Wick = Matrix.diagonal ![-1, -1, -1, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Wick, Matrix.diagonal_apply]
  refine ⟨hW, ?_⟩
  rw [← hW]
  exact (wick_concrete 1 1 (by simp only [Matrix.mul_one, Matrix.one_mul])
    (by simp only [Matrix.mul_one, Matrix.one_mul, Jwedge_mul_self])).1

/-- A false variant, shown false: the Wick map does change the pairing, `W J W ≠ J`. -/
theorem wick_changes_pairing : Wick * (Jwedge : Matrix (Fin 6) (Fin 6) ℂ) * Wick ≠ Jwedge := by
  rw [wick_pairing]
  intro h
  have h05 := congrArg Complex.im (congrFun (congrFun h 0) 5)
  simp [Jwedge] at h05

end Wick

end Realization.Tenet.Lorentzian
