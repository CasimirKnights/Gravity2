import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Scale — the tenth equation's invariant and its coefficients

The scale is read from `s(C) = Tr(H(C)·C)/6`, the field's action density at its shape minimum (`shape_and_scale.py` parts 6, 7, 12).
Matrices over any commutative ring, any finite index type (six two-form components in the application).

* `trace_frame_invariant` : under a frame change `H ↦ Ni H Mi`, `C ↦ M C N` with `Mi M = 1`, `N Ni = 1`, the action density
  `Tr(H C)` is unchanged — `s` is the same in every frame.
* `trace_degree_one` : `Tr(H (t•C)) = t·Tr(H C)` — `s` has degree one in `C` while `H` has degree zero (`Covariance.scale_blind`).
* `vacuum_strength` : at the flat geometry `H = 1` and the uniform vacuum `C = c•1` on six components, `Tr(H C) = 6c`: `s(c·1) = c`.
* The tenth equation `γx² + βΛ²x + 2αΛ⁴ = 0` (`shape_and_scale.py` part 7): its coefficients for the forced content
  (4 real scalars with curvature coupling ξ, 48 Weyl fermions, 12 vectors), from the per-species entries
  count −6β = (1 − 6ξ), +1, −4 and anomaly number 180γ = 1 − 30(1 − 6ξ)², 11/2, 62:
  `count_forced` (N = 4(1 − 6ξ)), `anomaly_forced_minimal` (Σa = 892 at ξ = 0), `anomaly_forced_conformal` (1012 at ξ = 1/6),
  `vacuum_count` (N_B − N_F = 28 − 96 = −68, the coefficient shared by the cell's stiffness and the tenth's vacuum term),
  `flat_or_sphere` (with the vacuum term dropped, x·(γx + βΛ²) = 0: flat space or x = −βΛ²/γ).

Corrected 2026-12-16 (the audit of that day, rows P7, P8, K17, K18, draft D20). The equation `γx² + βΛ²x + 2αΛ⁴ = 0`
is the stationarity of the one-loop action in the scale, an ADDED scale equation (checklist note S16), not the law's
tenth; it is now stated as such with the forced content's coefficients (`stationarity_branches`,
`stationarity_conformal_flat`, `stationarity_minimal_branch`), and `flat_or_sphere` is labelled as the algebra it is.
The per-species entries (1 − 6ξ, +1, −4; 1 − 30(1 − 6ξ)², 11/2, 62) and the counts 4, 48, 12 are typed here, as before.
`trace_frame_invariant`, `trace_degree_one` and `vacuum_strength` hold for any `H` carried along; the statements about
the scale of the SELECTED geometry, `s(C) = Tr(H(C) C)/6`, are `Selection.sScale_frame`, `Selection.sScale_smul` and
`Selection.sScale_vacuum`.
-/

namespace Realization.Tenet.Scale

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

theorem trace_frame_invariant (H C M Mi N Ni : Matrix n n R) (hM : Mi * M = 1) (hN : N * Ni = 1) :
    trace ((Ni * H * Mi) * (M * C * N)) = trace (H * C) := by
  have e : (Ni * H * Mi) * (M * C * N) = Ni * (H * C) * N := by
    calc (Ni * H * Mi) * (M * C * N) = Ni * H * (Mi * M) * C * N := by simp only [Matrix.mul_assoc]
      _ = Ni * (H * C) * N := by rw [hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hN, Matrix.one_mul]

omit [DecidableEq n] in
theorem trace_degree_one (H C : Matrix n n R) (t : R) : trace (H * (t • C)) = t * trace (H * C) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem vacuum_strength (c : R) : trace ((1 : Matrix (Fin 6) (Fin 6) R) * (c • (1 : Matrix (Fin 6) (Fin 6) R))) = 6 * c := by
  rw [Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring

/-- the count `N = −6β` of the forced content -/
def count (ξ : ℚ) : ℚ := 4 * (1 - 6 * ξ) + 48 * 1 + 12 * (-4)

/-- the anomaly sum `Σa = 180γ` of the forced content -/
def anomaly (ξ : ℚ) : ℚ := 4 * (1 - 30 * (1 - 6 * ξ) ^ 2) + 48 * (11 / 2) + 12 * 62

theorem count_forced (ξ : ℚ) : count ξ = 4 * (1 - 6 * ξ) := by unfold count; ring

theorem anomaly_forced_minimal : anomaly 0 = 892 := by unfold anomaly; norm_num

theorem anomaly_forced_conformal : anomaly (1 / 6) = 1012 := by unfold anomaly; norm_num

/-- bosonic minus fermionic degrees of freedom of the forced content: 4 scalars + 12 vectors × 2 against 48 Weyl × 2 -/
theorem vacuum_count : (4 + 12 * 2 : ℤ) - 48 * 2 = -68 := by norm_num

/-- THE ROOTS OF A QUADRATIC WITHOUT CONSTANT TERM (relabelled 2026-12-16, audit row K17): if `γ ≠ 0` and
`γ x² + β Λ² x = 0` then `x = 0` or `x = −β Λ²/γ`. As stated it is algebra on symbols; the statement about the
one-loop scale equation with the forced content's coefficients is `stationarity_branches`. That equation is the
stationarity of the one-loop action in the scale, an ADDED scale equation (checklist note S16), not the law's tenth,
which is read from `s(C)` (`Selection.sScale`). -/
theorem flat_or_sphere {K : Type*} [Field K] (γ β Λ x : K) (hγ : γ ≠ 0) (h : γ * x ^ 2 + β * Λ ^ 2 * x = 0) :
    x = 0 ∨ x = -(β * Λ ^ 2) / γ := by
  have hx : x * (γ * x + β * Λ ^ 2) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.mp hx with h0 | h1
  · exact Or.inl h0
  · right; rw [eq_div_iff hγ, mul_comm]; exact eq_neg_of_add_eq_zero_left h1

/-- THE STATIONARITY BRANCHES, NAMED FOR WHAT THEY ARE (audit draft D20). The one-loop action of the forced content on
a four-sphere of radius `L` with cutoff `Λ`, with its `Λ⁴` vacuum term dropped, is stationary in `x = L⁻²` when
`(Σa/180) x² − (N/6) Λ² x = 0`, with `N = count ξ` and `Σa = anomaly ξ` (`shape_and_scale.py` part 7; the per-species
heat-kernel entries are computed there, typed here). The solutions are flat space `x = 0` and
`x = (N/6) Λ² / (Σa/180)`. This is the added scale equation of note S16, not the law's tenth. -/
theorem stationarity_branches (ξ Λ x : ℚ) (hγ : anomaly ξ ≠ 0)
    (h : (anomaly ξ / 180) * x ^ 2 + (-(count ξ) / 6) * Λ ^ 2 * x = 0) :
    x = 0 ∨ x = (count ξ / 6) * Λ ^ 2 / (anomaly ξ / 180) := by
  have hγ' : anomaly ξ / 180 ≠ 0 := div_ne_zero hγ (by norm_num)
  rcases flat_or_sphere _ _ _ _ hγ' h with h0 | h1
  · exact Or.inl h0
  · right; rw [h1]; ring

/-- At the conformal coupling `ξ = 1/6` the count vanishes and the only stationary point is flat space. -/
theorem stationarity_conformal_flat (Λ x : ℚ)
    (h : (anomaly (1 / 6) / 180) * x ^ 2 + (-(count (1 / 6)) / 6) * Λ ^ 2 * x = 0) : x = 0 := by
  have hc : count (1 / 6) = 0 := by unfold count; norm_num
  rw [hc, anomaly_forced_conformal] at h
  have h2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

/-- Non-vacuity: at the minimal coupling `ξ = 0` the second branch is a curved space: `x = 30 Λ²/223`, which is not
`0` when `Λ ≠ 0`, and it does solve the stationarity equation. -/
theorem stationarity_minimal_branch (Λ : ℚ) (hΛ : Λ ≠ 0) :
    (count 0 / 6) * Λ ^ 2 / (anomaly 0 / 180) = 30 * Λ ^ 2 / 223 ∧ 30 * Λ ^ 2 / 223 ≠ 0 ∧
    (anomaly 0 / 180) * (30 * Λ ^ 2 / 223) ^ 2 + (-(count 0) / 6) * Λ ^ 2 * (30 * Λ ^ 2 / 223) = 0 := by
  have hc : count 0 = 4 := by unfold count; norm_num
  rw [hc, anomaly_forced_minimal]
  refine ⟨by ring, div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΛ)) (by norm_num), by ring⟩

end Realization.Tenet.Scale
