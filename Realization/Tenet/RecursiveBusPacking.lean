import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Realization.Tenet.Selection
import Realization.Tenet.SelectionAndSpanCapstone

/-!
# RecursiveBusPacking — `H(C)` squeezed-clock bus reciprocity, 3D 6-port vs 8-corner geometry,
  and scale-invariant `8^L` recursive `8-into-6` bus synchronization

Formalizes the geometry and `H(C)` metric-selection theorems governing hierarchical `K-into-M`
(`8-into-6`) synchronous bus packing across `L` recursive compute layers:

1. **3D Euclidean 6-port vs. 8-node binary doubling mismatch (`octahedronPorts_card`, `cubeCorners_card`,
   `octahedronPorts_normSq`, `cubeCorners_normSq`):**
   In `ℤ³`, the nearest-neighbor coordinate port set `{±e_x, ±e_y, ±e_z}` has cardinality `6` at squared radius `1`,
   whereas the binary octant set `{-1, 1}³` has cardinality `8` at squared radius `3`. Under flat metric (`H = 1`),
   an `8`-slot cycle exceeds a `6`-slot synchronous bus window by `4/3` per layer, compounding exponentially as
   `(4/3)^L > 1` across `L` hierarchical layers (`flat_hierarchy_factor_gt_one`).
2. **Exact `H(C)` selection on paired squeezed bus covariances (`Hsel_squeezed_bus`,
   `squeezed_bus_constitutive_reciprocity`, `squeezed_bus_det_one`):**
   For any `cE, cB > 0`, the actual selection map `Selection.Hsel` evaluated on
   `Csqueeze cE cB = diag(cE, cE, cE, cB, cB, cB)` selects
   `Hsqueeze cE cB = diag(√(cB/cE), √(cB/cE), √(cB/cE), √(cE/cB), √(cE/cB), √(cE/cB))`.
   Every dual channel pair `(i, 5 - i)` satisfies exact reflectionless constitutive reciprocity
   `(Hsel C)_{i,i} · (Hsel C)_{5-i, 5-i} = 1` and `(Hsel C).det = 1`.
3. **Cube-sphere radial equalization and `8-into-6` recursive bus closure
   (`cube_sphere_ratio_equalizes_corner_arrival`, `doubled_sphere_ratio_gives_sqrt3_over_2_clock`,
   `eight_computers_close_in_six_window`, `recursive_8_pow_L_zero_overhang`):**
   - At the inner-to-corner sphere area ratio `cE = 3 · cB`, `√3 · a · (Hsel C)_{0,0} = a` (all `8` cube corners
     arrive in the exact flat transit time `a` of the `6` octahedral face ports).
   - At the outer-to-corner sphere area ratio `cE = (4/3) · cB`, `(Hsel C)_{0,0} = √3 / 2`.
   - At the `8-into-6` slot squeeze `cE = (16/9) · cB`, `(Hsel C)_{0,0} = 3/4`, so `8` computers close inside the
     `6`-slot synchronous bus window (`8 · (Hsel C)_{0,0} = 6`), and across an `L`-layer hierarchy of `8^L`
     computers every layer closes in synchronous window `6` (total tree sync budget `6 · L`, eliminating the
     flat-metric `6 · ∑_{l=1}^L (4/3)^l` compounding bus overhang for every `L ≥ 1`).
-/

noncomputable section

namespace Realization.Tenet.RecursiveBusPacking

open scoped Matrix MatrixOrder BigOperators
open Realization.Tenet.Covariance Realization.Tenet.Selection Realization.Tenet.SelectionAndSpanCapstone

/-! ## 1. 3D Euclidean 6-Port Coordinate Shell vs. 8-Node Binary Cube Corners -/

/-- The `27` integer lattice points `{-1, 0, 1}³` of the unit cube `[-1, 1]³ ∩ ℤ³`. -/
def unitCubeGrid : Finset (ℤ × ℤ × ℤ) :=
  ({-1, 0, 1} : Finset ℤ) ×ˢ (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))

/-- Squared Euclidean norm `x² + y² + z²` on `ℤ³`. -/
def normSqZ3 (v : ℤ × ℤ × ℤ) : ℤ :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2

/-- `L¹` Manhattan norm `|x| + |y| + |z|` on `ℤ³`. -/
def l1NormZ3 (v : ℤ × ℤ × ℤ) : ℕ :=
  v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs

/-- The `6` orthogonal nearest-neighbor face ports `{±e_x, ±e_y, ±e_z}` (`L¹` sphere of radius `1`). -/
def octahedronPorts : Finset (ℤ × ℤ × ℤ) :=
  unitCubeGrid.filter (fun v => l1NormZ3 v = 1)

/-- The `8` binary octant corners `{-1, 1}³` corresponding to `2³ = 8` binary-addressed nodes in 3D. -/
def cubeCorners : Finset (ℤ × ℤ × ℤ) :=
  ({-1, 1} : Finset ℤ) ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ))

/-- 3D orthogonal geometry provides exactly `6` nearest-neighbor face ports. -/
theorem octahedronPorts_card : octahedronPorts.card = 6 := by decide

/-- 3D binary doubling places `8` octant corner nodes around the cell center. -/
theorem cubeCorners_card : cubeCorners.card = 8 := by decide

/-- Every octahedral face port sits at squared Euclidean distance `1`. -/
theorem octahedronPorts_normSq : ∀ v ∈ octahedronPorts, normSqZ3 v = 1 := by decide

/-- Every binary cube corner sits at squared Euclidean distance `3` (`r = √3 · a`, `3×` squared distance). -/
theorem cubeCorners_normSq : ∀ v ∈ cubeCorners, normSqZ3 v = 3 := by decide

/-- In flat metric (`H = 1`), the `8 / 6 = 4 / 3` per-layer bus overhang compounds strictly above `1` for all `L ≥ 1`. -/
theorem flat_hierarchy_factor_gt_one (L : ℕ) (hL : 1 ≤ L) :
    (1 : ℝ) < ((8 : ℝ) / 6) ^ L := by
  have hbase : (1 : ℝ) < (8 : ℝ) / 6 := by norm_num
  have hne : L ≠ 0 := Nat.pos_iff_ne_zero.mp hL
  exact one_lt_pow₀ hbase hne

/-! ## 2. Exact `H(C)` Selection and Constitutive Reciprocity on Squeezed Bus Covariances -/

/-- Paired squeezed two-form covariance `C(cE, cB) = diag(cE, cE, cE, cB, cB, cB)`. -/
def Csqueeze (cE cB : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![cE, cE, cE, cB, cB, cB]

/-- Selected squeezed two-form metric `H(cE, cB) = diag(√(cB/cE) I₃, √(cE/cB) I₃)`. -/
def Hsqueeze (cE cB : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal
    ![Real.sqrt (cB / cE), Real.sqrt (cB / cE), Real.sqrt (cB / cE),
      Real.sqrt (cE / cB), Real.sqrt (cE / cB), Real.sqrt (cE / cB)]

theorem Csqueeze_posDef {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    (Csqueeze cE cB).PosDef := by
  unfold Csqueeze
  exact Matrix.PosDef.diagonal (fun i => by fin_cases i <;> simp [hcE, hcB])

theorem Hsqueeze_posDef {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    (Hsqueeze cE cB).PosDef := by
  have h1 : 0 < Real.sqrt (cB / cE) := Real.sqrt_pos.mpr (div_pos hcB hcE)
  have h2 : 0 < Real.sqrt (cE / cB) := Real.sqrt_pos.mpr (div_pos hcE hcB)
  unfold Hsqueeze
  exact Matrix.PosDef.diagonal (fun i => by fin_cases i <;> simp [h1, h2])

set_option maxHeartbeats 1000000 in
theorem Hsqueeze_solves {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    Hsqueeze cE cB * Csqueeze cE cB * Hsqueeze cE cB =
      Jwedge * Csqueeze cE cB * Jwedge := by
  have hBE : Real.sqrt (cB / cE) * cE * Real.sqrt (cB / cE) = cB := by
    have hnn : 0 ≤ cB / cE := le_of_lt (div_pos hcB hcE)
    calc Real.sqrt (cB / cE) * cE * Real.sqrt (cB / cE)
        = (Real.sqrt (cB / cE) * Real.sqrt (cB / cE)) * cE := by ring
      _ = (cB / cE) * cE := by rw [Real.mul_self_sqrt hnn]
      _ = cB := div_mul_cancel₀ cB (ne_of_gt hcE)
  have hEB : Real.sqrt (cE / cB) * cB * Real.sqrt (cE / cB) = cE := by
    have hnn : 0 ≤ cE / cB := le_of_lt (div_pos hcE hcB)
    calc Real.sqrt (cE / cB) * cB * Real.sqrt (cE / cB)
        = (Real.sqrt (cE / cB) * Real.sqrt (cE / cB)) * cB := by ring
      _ = (cE / cB) * cB := by rw [Real.mul_self_sqrt hnn]
      _ = cE := div_mul_cancel₀ cE (ne_of_gt hcB)
  ext i j
  rw [Jwedge_conj_apply]
  simp only [Hsqueeze, Csqueeze, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [jsgn, jpart, hBE, hEB]

/-- **EXACT `H(C)` SELECTION ON SQUEEZED BUS COVARIANCES.** For all `cE, cB > 0`, the nonlinear geometric
selection map `Hsel` evaluates on `Csqueeze cE cB` to `Hsqueeze cE cB`. -/
theorem Hsel_squeezed_bus {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    Hsel (Csqueeze cE cB) = Hsqueeze cE cB :=
  (Hsel_unique (Csqueeze_posDef hcE hcB) (Hsqueeze cE cB)
    (Hsqueeze_posDef hcE hcB) (Hsqueeze_solves hcE hcB)).symm

/-- **REFLECTIONLESS CONSTITUTIVE RECIPROCITY (`H_EE · H_BB = 1`).** Across every paired dual channel `(i, 5 - i)`,
the product of the squeezed clock factor and its conjugate dual factor equals `1` identically, keeping characteristic
waveguide impedance invariant under arbitrary clock compression. -/
theorem squeezed_bus_constitutive_reciprocity {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    (Hsel (Csqueeze cE cB) 0 0) * (Hsel (Csqueeze cE cB) 5 5) = 1 ∧
    (Hsel (Csqueeze cE cB) 1 1) * (Hsel (Csqueeze cE cB) 4 4) = 1 ∧
    (Hsel (Csqueeze cE cB) 2 2) * (Hsel (Csqueeze cE cB) 3 3) = 1 := by
  have hprod : Real.sqrt (cB / cE) * Real.sqrt (cE / cB) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hcB hcE))]
    have hmul : (cB / cE) * (cE / cB) = 1 := by
      field_simp [ne_of_gt hcE, ne_of_gt hcB]
    rw [hmul, Real.sqrt_one]
  rw [Hsel_squeezed_bus hcE hcB]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Hsqueeze, hprod]

/-- Unit determinant of the squeezed bus metric (`det H(C) = 1`). -/
theorem squeezed_bus_det_one {cE cB : ℝ} (hcE : 0 < cE) (hcB : 0 < cB) :
    (Hsel (Csqueeze cE cB)).det = 1 :=
  Hsel_det_one (Csqueeze_posDef hcE hcB)

/-! ## 3. Cube-Sphere Radial Equalization and Recursive `8-into-6` (`8^L`) Bus Synchronization -/

/-- **RADIAL CUBE-CORNER EQUALIZATION (`3 : 1` SPHERE AREA RATIO).** Setting `cE = 3 · cB` (the exact area ratio
`4 r₁² : 4 r₀² = 3 : 1` between the 8-corner cube sphere and the 6-port octahedron sphere) makes `H(C)` compress
transit clock by `1 / √3`, so all `8` cube corners at Euclidean distance `√3 · a` close in the exact synchronous
time `a` of the `6` face neighbors. -/
theorem cube_sphere_ratio_equalizes_corner_arrival {cB : ℝ} (hcB : 0 < cB) (a : ℝ) :
    (Real.sqrt 3 * a) * (Hsel (Csqueeze (3 * cB) cB) 0 0) = a := by
  have hcE : 0 < 3 * cB := by linarith
  rw [Hsel_squeezed_bus hcE hcB]
  simp only [Hsqueeze, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have hdiv : cB / (3 * cB) = (1 : ℝ) / 3 := by
    field_simp [ne_of_gt hcB]
  rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h3ne]

/-- **DOUBLED-SPHERE `4 : 3` SQUEEZE GIVES `√3 / 2` CLOCK RATIO.** Setting `cE = (4 / 3) · cB` (the outer-to-corner
sphere area ratio `4 : 3`) yields `(H(C))_{0,0} = √3 / 2 ≈ 0.866025`. -/
theorem doubled_sphere_ratio_gives_sqrt3_over_2_clock {cB : ℝ} (hcB : 0 < cB) :
    Hsel (Csqueeze ((4 / 3 : ℝ) * cB) cB) 0 0 = Real.sqrt 3 / 2 := by
  have hcE : 0 < (4 / 3 : ℝ) * cB := by linarith
  rw [Hsel_squeezed_bus hcE hcB]
  simp only [Hsqueeze, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have hdiv : cB / ((4 / 3 : ℝ) * cB) = (3 : ℝ) / 4 := by
    field_simp [ne_of_gt hcB]
  rw [hdiv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  have h4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]

/-- **GENERAL `K-INTO-M` SYNCHRONOUS BUS PACKING THROUGH `H(C)`.** For any `K, M > 0`, precalculating the bus
squeeze `cE = (K / M)² · cB` causes `Hsel` to select `(H(C))_{0,0} = M / K` while keeping constitutive reciprocity
`(H(C))_{0,0} · (H(C))_{5,5} = 1`, so `K` nodes close inside the `M`-slot synchronous bus window (`K · H_{0,0} = M`). -/
theorem k_into_m_bus_closes_synchronously {K M cB : ℝ} (hK : 0 < K) (hM : 0 < M) (hcB : 0 < cB) :
    let C := Csqueeze ((K / M) ^ 2 * cB) cB
    Hsel C 0 0 = M / K ∧
    K * (Hsel C 0 0) = M ∧
    (Hsel C 0 0) * (Hsel C 5 5) = 1 := by
  have hKM : 0 < K / M := div_pos hK hM
  have hcE : 0 < (K / M) ^ 2 * cB := mul_pos (pow_pos hKM 2) hcB
  dsimp only
  have h00 : Hsel (Csqueeze ((K / M) ^ 2 * cB) cB) 0 0 = M / K := by
    rw [Hsel_squeezed_bus hcE hcB]
    simp only [Hsqueeze, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    have hdiv : cB / ((K / M) ^ 2 * cB) = (M / K) ^ 2 := by
      field_simp [ne_of_gt hK, ne_of_gt hM, ne_of_gt hcB]
    rw [hdiv, Real.sqrt_sq (le_of_lt (div_pos hM hK))]
  refine ⟨h00, ?_, (squeezed_bus_constitutive_reciprocity hcE hcB).1⟩
  rw [h00, mul_div_cancel₀ M (ne_of_gt hK)]

/-- **`8-INTO-6` SYNCHRONOUS BUS CLOSURE.** Setting `cE = (16 / 9) · cB` makes `H(C)` select clock factor `3 / 4`,
closing `8` binary compute nodes inside the `6`-port synchronous clock window with reflectionless reciprocity. -/
theorem eight_computers_close_in_six_window {cB : ℝ} (hcB : 0 < cB) :
    let C := Csqueeze ((16 / 9 : ℝ) * cB) cB
    Hsel C 0 0 = 3 / 4 ∧
    (8 : ℝ) * (Hsel C 0 0) = 6 ∧
    (Hsel C 0 0) * (Hsel C 5 5) = 1 := by
  have h := k_into_m_bus_closes_synchronously (K := 8) (M := 6) (by norm_num) (by norm_num) hcB
  have hsq : ((8 : ℝ) / 6) ^ 2 = (16 / 9 : ℝ) := by norm_num
  have h34 : (6 : ℝ) / 8 = (3 / 4 : ℝ) := by norm_num
  simpa only [hsq, h34] using h

/-- **RECURSIVE `8^L` HIERARCHY WITH ZERO COMPOUNDING BUS OVERHANG.** Across an `L`-level hierarchy connecting
`8^L` computers (`8` clusters per bus at every level `l = 0 .. L-1`), precomputed `H(C)` squeezing (`cE = (16/9) cB`)
closes all `L` levels in total synchronous time `6 · L`, strictly less than the compounding flat-metric latency
`6 · ∑_{l=0}^{L-1} (8/6)^(l+1)` for every `L ≥ 1`. -/
theorem recursive_8_pow_L_zero_overhang {cB : ℝ} (hcB : 0 < cB) (L : ℕ) (hL : 1 ≤ L) :
    let C := Csqueeze ((16 / 9 : ℝ) * cB) cB
    cubeCorners.card ^ L = 8 ^ L ∧
    (∑ _l ∈ Finset.range L, (8 : ℝ) * (Hsel C 0 0)) = 6 * (L : ℝ) ∧
    6 * (L : ℝ) < ∑ l ∈ Finset.range L, (6 : ℝ) * ((8 : ℝ) / 6) ^ (l + 1) := by
  dsimp only
  have h86 := (eight_computers_close_in_six_window hcB).2.1
  refine ⟨by rw [cubeCorners_card], ?_, ?_⟩
  · simp only [h86, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · have hsum_lhs : (6 : ℝ) * (L : ℝ) = ∑ _l ∈ Finset.range L, (6 : ℝ) := by
      simp [mul_comm]
    rw [hsum_lhs]
    apply Finset.sum_lt_sum
    · intro l _
      have hgt : (1 : ℝ) < ((8 : ℝ) / 6) ^ (l + 1) :=
        flat_hierarchy_factor_gt_one (l + 1) (Nat.succ_pos l)
      linarith
    · refine ⟨0, Finset.mem_range.mpr hL, ?_⟩
      norm_num

end Realization.Tenet.RecursiveBusPacking

end
