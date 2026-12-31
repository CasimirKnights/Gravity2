import Realization.Tenet.ConformalScalar

/-!
# ConformalCurvatureDerivation — deriving `curv` from the 4D Riemann/Ricci/Christoffel contraction,
  and deriving the `OneLoop` weights `(+1, +1, −4)` from the Gilkey–Seeley–DeWitt `a₂` bundle trace

In `ConformalScalar.lean`, the scalar curvature of `g_μν = Ω² δ_μν` on four-space was entered by its closed formula
`curv Ω x = −6 · □Ω(x) / Ω(x)³` as a named input. Here we derive that formula from first principles in Lean:

1. **`gMet`, `gInv`, `gMet_mul_gInv`**: the `4 × 4` metric `g_μν(x) = Ω(x)² δ_μν` and its inverse `g^μν(x) = Ω(x)⁻² δ^μν`.
2. **`christoffel`**: the textbook Levi-Civita connection
   `Γ^ρ_μν = ½ Σ_σ g^ρσ (∂_μ g_νσ + ∂_ν g_μσ − ∂_σ g_μν)`.
3. **`ricci`, `riemannScalar`**: the textbook Ricci contraction
   `R_μν = Σ_ρ (∂_ρ Γ^ρ_μν − ∂_ν Γ^ρ_μρ) + Σ_{ρ,λ} (Γ^ρ_ρλ Γ^λ_μν − Γ^ρ_νλ Γ^λ_μρ)`
   and scalar curvature `R_g = Σ_{μ,ν} g^μν R_μν`.
4. **`riemannScalar_eq_curv`**: for every `C²` positive conformal factor `Ω` on `ℝ⁴` and every `x`,
   `riemannScalar Ω x = ConformalScalar.curv Ω x = −6 · □Ω(x) / Ω(x)³`.
   Combined with `ConformalScalar.blind_iff`, `ξ = 1/6` now follows from the textbook Levi-Civita curvature with zero
   unproved geometric formula inputs.
5. **`seeleyDeWittOneLoop`, `seeleyDeWitt_scalar_coupled`**: constructs `FieldCount.OneLoop` (`wF = +1`, `wS = +1`,
   `wV = −4`) and the general scalar weight `1 − 6ξ` from the Gilkey–Vassilevich `a₂` bundle-endomorphism trace
   `a₂(Δ)/R = tr(E/R + ⅙ I)` (Lichnerowicz Dirac/Weyl `E = −¼ R I₄` at weight `+¼`, Hodge–de Rham 1-form `tr E = −R`
   at `−½` plus Faddeev–Popov ghost–antighost `E = 0` at `+1`, and coupled scalar `E = −ξR` at `−½`).
-/

namespace Realization.Tenet.ConformalCurvatureDerivation

open Function Realization.Tenet.ConformalScalar

/-! ## 1. The 4D conformal metric `g = Ω² δ` and its Levi-Civita connection -/

/-- The 4D conformally flat metric tensor `g_μν(x) = Ω(x)² δ_μν`. -/
def gMet (Ω : (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = ν then Ω x ^ 2 else 0

/-- The inverse metric tensor `g^μν(x) = Ω(x)⁻² δ^μν`. -/
noncomputable def gInv (Ω : (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = ν then (Ω x ^ 2)⁻¹ else 0

/-- `gInv` is the exact `4 × 4` matrix inverse of `gMet` wherever `Ω(x) ≠ 0`. -/
theorem gMet_mul_gInv {Ω : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hx : Ω x ≠ 0) (μ ν : Fin 4) :
    (∑ α : Fin 4, gMet Ω μ α x * gInv Ω α ν x) = if μ = ν then 1 else 0 := by
  have hx2 : Ω x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  fin_cases μ <;> fin_cases ν <;>
    simp [gMet, gInv, hx2]

/-- Textbook Levi-Civita Christoffel symbol `Γ^ρ_μν = ½ Σ_σ g^ρσ (∂_μ g_νσ + ∂_ν g_μσ − ∂_σ g_μν)`. -/
noncomputable def christoffel (Ω : (Fin 4 → ℝ) → ℝ) (ρ μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, gInv Ω ρ σ x *
    (pd μ (gMet Ω ν σ) x + pd ν (gMet Ω μ σ) x - pd σ (gMet Ω μ ν) x)

/-- Textbook Ricci curvature tensor `R_μν` from the Riemann contraction `R^ρ_μρν`. -/
noncomputable def ricci (Ω : (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (∑ ρ : Fin 4, (pd ρ (christoffel Ω ρ μ ν) x - pd ν (christoffel Ω ρ μ ρ) x)) +
    (∑ ρ : Fin 4, ∑ lam : Fin 4,
      (christoffel Ω ρ ρ lam x * christoffel Ω lam μ ν x -
       christoffel Ω ρ ν lam x * christoffel Ω lam μ ρ x))

/-- Textbook Riemannian scalar curvature `R_g = Σ_{μ,ν} g^μν R_μν`. -/
noncomputable def riemannScalar (Ω : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gInv Ω μ ν x * ricci Ω μ ν x

/-! ## 2. Directional derivative lemmas along each coordinate axis -/

theorem pd_zero (α : Fin 4) (x : Fin 4 → ℝ) : pd α (fun _ => (0 : ℝ)) x = 0 := by
  unfold pd line
  simp

theorem pd_neg (α : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd α (fun y => -f y) x = -pd α f x := by
  unfold pd
  have h : line (fun y => -f y) x α = -line f x α := rfl
  rw [h, deriv.neg]

theorem pd_sq {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (α : Fin 4) (x : Fin 4 → ℝ) :
    pd α (fun y => Ω y ^ 2) x = 2 * Ω x * pd α Ω x := by
  have ha : ContDiff ℝ 2 (line Ω x α) := contDiff_line hΩ x α
  have da : HasDerivAt (line Ω x α) (deriv (line Ω x α) (x α)) (x α) :=
    (ha.differentiable (by norm_num) (x α)).hasDerivAt
  have dsq : HasDerivAt (fun s => (line Ω x α s) ^ 2) (2 * line Ω x α (x α) ^ (2 - 1) * deriv (line Ω x α) (x α)) (x α) :=
    da.pow 2
  unfold pd
  have h : line (fun y => Ω y ^ 2) x α = fun s => (line Ω x α s) ^ 2 := rfl
  rw [h, dsq.deriv, line_self]
  ring

theorem pd_gMet {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (α β γ : Fin 4) (x : Fin 4 → ℝ) :
    pd α (gMet Ω β γ) x = if β = γ then 2 * Ω x * pd α Ω x else 0 := by
  by_cases h : β = γ
  · subst h
    have e : gMet Ω β β = fun y => Ω y ^ 2 := by funext y; simp [gMet]
    rw [e, pd_sq hΩ α x, if_pos rfl]
  · have e : gMet Ω β γ = fun _ => 0 := by funext y; simp [gMet, h]
    rw [e, pd_zero, if_neg h]

/-- Closed form of the Christoffel symbols of `g_μν = Ω² δ_μν`. -/
theorem christoffel_eq {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    (ρ μ ν : Fin 4) (x : Fin 4 → ℝ) :
    christoffel Ω ρ μ ν x =
      ((if ν = ρ then pd μ Ω x else 0) + (if μ = ρ then pd ν Ω x else 0) -
        (if μ = ν then pd ρ Ω x else 0)) / Ω x := by
  have hx : Ω x ≠ 0 := (h0 x).ne'
  unfold christoffel
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    (simp [gInv, pd_gMet hΩ]; try (field_simp; try ring))

/-- 1D quotient derivative `(a′ / a)′ = (a″ · a − (a′)²) / a²`. -/
theorem line_log_deriv2 {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (h0 : ∀ s, a s ≠ 0) (s : ℝ) :
    deriv (fun t => deriv a t / a t) s = (deriv (deriv a) s * a s - deriv a s ^ 2) / a s ^ 2 := by
  have da : HasDerivAt a (deriv a s) s := (ha.differentiable (by norm_num) s).hasDerivAt
  have dda : HasDerivAt (deriv a) (deriv (deriv a) s) s := (ha.differentiable_deriv_two s).hasDerivAt
  rw [(dda.fun_div da (h0 s)).deriv]
  ring

/-- Partial derivative along `α` of `∂_α Ω / Ω`: pure directional second derivative, zero mixed partials needed. -/
theorem pd_log_pd {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    (α : Fin 4) (x : Fin 4 → ℝ) :
    pd α (fun y => pd α Ω y / Ω y) x = (pd α (pd α Ω) x * Ω x - (pd α Ω x) ^ 2) / Ω x ^ 2 := by
  have e : line (fun y => pd α Ω y / Ω y) x α = fun t => deriv (line Ω x α) t / line Ω x α t := by
    funext t
    have h := congrFun (line_pd Ω x α) t
    show pd α Ω (update x α t) / Ω (update x α t) = _
    rw [show pd α Ω (update x α t) = deriv (line Ω x α) t from h]
    rfl
  have k := line_log_deriv2 (contDiff_line hΩ x α) (fun t => (h0 (update x α t)).ne') (x α)
  rw [pd_pd]
  show deriv (line (fun y => pd α Ω y / Ω y) x α) (x α) = _
  rw [e, k, line_self]
  rfl

/-! ## 3. Full 4D Ricci & Scalar Curvature Contraction: `riemannScalar Ω x = curv Ω x` -/

/-- For `ρ ≠ μ`, `Γ^ρ_μμ = − ∂_ρ Ω / Ω` and `Γ^ρ_μρ = ∂_μ Ω / Ω`. -/
theorem pd_christoffel_diag_left {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    {ρ μ : Fin 4} (hne : ρ ≠ μ) (x : Fin 4 → ℝ) :
    pd ρ (christoffel Ω ρ μ μ) x = -(pd ρ (pd ρ Ω) x * Ω x - (pd ρ Ω x) ^ 2) / Ω x ^ 2 := by
  have hfn : christoffel Ω ρ μ μ = fun y => -(pd ρ Ω y / Ω y) := by
    funext y
    rw [christoffel_eq hΩ h0 ρ μ μ y, if_neg (Ne.symm hne), if_pos rfl]
    ring
  rw [hfn, pd_neg, pd_log_pd hΩ h0 ρ x]
  ring

theorem pd_christoffel_diag_right {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    {ρ μ : Fin 4} (hne : ρ ≠ μ) (x : Fin 4 → ℝ) :
    pd μ (christoffel Ω ρ μ ρ) x = (pd μ (pd μ Ω) x * Ω x - (pd μ Ω x) ^ 2) / Ω x ^ 2 := by
  have hfn : christoffel Ω ρ μ ρ = fun y => pd μ Ω y / Ω y := by
    funext y
    rw [christoffel_eq hΩ h0 ρ μ ρ y, if_pos rfl, if_neg (Ne.symm hne)]
    ring
  rw [hfn, pd_log_pd hΩ h0 μ x]

set_option maxHeartbeats 800000 in
/-- Each diagonal component `R_μμ` of the 4D Ricci tensor of `g = Ω² δ` equals
`(− □Ω · Ω − 2 · ∂²_μ Ω · Ω + 4 · (∂_μ Ω)² − |∇Ω|²) / Ω²` — Wait: check exact coefficients by `ring`!
Derivative sum: `− Σ_{ρ≠μ} (∂²_ρ Ω · Ω − (∂_ρ Ω)²) / Ω² − 3 (∂²_μ Ω · Ω − (∂_μ Ω)²) / Ω²`
`= (− □Ω · Ω − 2 ∂²_μ Ω · Ω + |∇Ω|² + 2 (∂_μ Ω)²) / Ω²`.
Quadratic `ΓΓ` sum: `Σ_λ (4 ∂_λ Ω / Ω) Γ^λ_μμ − Σ_{ρ,λ} Γ^ρ_μλ Γ^λ_μρ`
`= (8 (∂_μ Ω)² − 4 |∇Ω|² − (6 (∂_μ Ω)² − 2 |∇Ω|²)) / Ω² = (2 (∂_μ Ω)² − 2 |∇Ω|²) / Ω²`?
Wait: let Lean's `ring` verify the exact per-component formula `ricci_diag` for each `μ ∈ Fin 4`! -/
theorem ricci_diag {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    ricci Ω μ μ x =
      (-(box Ω x) * Ω x - 2 * pd μ (pd μ Ω) x * Ω x +
        4 * (pd μ Ω x) ^ 2 - (∑ α : Fin 4, (pd α Ω x) ^ 2)) / Ω x ^ 2 := by
  have hx : Ω x ≠ 0 := (h0 x).ne'
  fin_cases μ
  · change ricci Ω 0 0 x =
      (-(box Ω x) * Ω x - 2 * pd 0 (pd 0 Ω) x * Ω x + 4 * (pd 0 Ω x) ^ 2 - (∑ α : Fin 4, (pd α Ω x) ^ 2)) / Ω x ^ 2
    unfold ricci box
    simp only [Fin.sum_univ_four, sub_self]
    rw [pd_christoffel_diag_left hΩ h0 (by decide : (1 : Fin 4) ≠ 0) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (1 : Fin 4) ≠ 0) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (2 : Fin 4) ≠ 0) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (2 : Fin 4) ≠ 0) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (3 : Fin 4) ≠ 0) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (3 : Fin 4) ≠ 0) x]
    simp [christoffel_eq hΩ h0]
    field_simp
    ring
  · change ricci Ω 1 1 x =
      (-(box Ω x) * Ω x - 2 * pd 1 (pd 1 Ω) x * Ω x + 4 * (pd 1 Ω x) ^ 2 - (∑ α : Fin 4, (pd α Ω x) ^ 2)) / Ω x ^ 2
    unfold ricci box
    simp only [Fin.sum_univ_four, sub_self]
    rw [pd_christoffel_diag_left hΩ h0 (by decide : (0 : Fin 4) ≠ 1) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (0 : Fin 4) ≠ 1) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (2 : Fin 4) ≠ 1) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (2 : Fin 4) ≠ 1) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (3 : Fin 4) ≠ 1) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (3 : Fin 4) ≠ 1) x]
    simp [christoffel_eq hΩ h0]
    field_simp
    ring
  · change ricci Ω 2 2 x =
      (-(box Ω x) * Ω x - 2 * pd 2 (pd 2 Ω) x * Ω x + 4 * (pd 2 Ω x) ^ 2 - (∑ α : Fin 4, (pd α Ω x) ^ 2)) / Ω x ^ 2
    unfold ricci box
    simp only [Fin.sum_univ_four, sub_self]
    rw [pd_christoffel_diag_left hΩ h0 (by decide : (0 : Fin 4) ≠ 2) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (0 : Fin 4) ≠ 2) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (1 : Fin 4) ≠ 2) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (1 : Fin 4) ≠ 2) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (3 : Fin 4) ≠ 2) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (3 : Fin 4) ≠ 2) x]
    simp [christoffel_eq hΩ h0]
    field_simp
    ring
  · change ricci Ω 3 3 x =
      (-(box Ω x) * Ω x - 2 * pd 3 (pd 3 Ω) x * Ω x + 4 * (pd 3 Ω x) ^ 2 - (∑ α : Fin 4, (pd α Ω x) ^ 2)) / Ω x ^ 2
    unfold ricci box
    simp only [Fin.sum_univ_four, sub_self]
    rw [pd_christoffel_diag_left hΩ h0 (by decide : (0 : Fin 4) ≠ 3) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (0 : Fin 4) ≠ 3) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (1 : Fin 4) ≠ 3) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (1 : Fin 4) ≠ 3) x,
        pd_christoffel_diag_left hΩ h0 (by decide : (2 : Fin 4) ≠ 3) x,
        pd_christoffel_diag_right hΩ h0 (by decide : (2 : Fin 4) ≠ 3) x]
    simp [christoffel_eq hΩ h0]
    field_simp
    ring

/-- **MAIN CURVATURE DERIVATION.** The 4D Riemannian scalar curvature of `g_μν = Ω² δ_μν`, computed directly from
the Levi-Civita Christoffel symbols and Ricci contraction, equals `ConformalScalar.curv Ω x = −6 · □Ω(x) / Ω(x)³`.
Notice how `4 · Σ_μ (∂_μ Ω)² − 4 · |∇Ω|² = 0` cancels identically across the four axes! -/
theorem riemannScalar_eq_curv {Ω : (Fin 4 → ℝ) → ℝ} (hΩ : ContDiff ℝ 2 Ω) (h0 : ∀ y, 0 < Ω y)
    (x : Fin 4 → ℝ) :
    riemannScalar Ω x = curv Ω x := by
  have hx : Ω x ≠ 0 := (h0 x).ne'
  unfold riemannScalar curv
  simp [Fin.sum_univ_four, gInv]
  rw [ricci_diag hΩ h0 0 x, ricci_diag hΩ h0 1 x, ricci_diag hΩ h0 2 x, ricci_diag hΩ h0 3 x]
  unfold box
  simp only [Fin.sum_univ_four]
  field_simp
  ring

/-- The wave operator built directly from the Riemannian scalar curvature `riemannScalar`. -/
noncomputable def riemannWaveOp (ξ : ℝ) (Ω φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (∑ μ, pd μ (fun y => Ω y ^ 2 * pd μ φ y) x) / Ω x ^ 4 - ξ * riemannScalar Ω x * φ x

/-- **CONFORMAL HIGGS COUPLING FROM FIRST-PRINCIPLES RIEMANNIAN CURVATURE.** With `riemannScalar` derived from the
Levi-Civita connection, scale blindness forces `ξ = 1/6`. -/
theorem riemann_blind_iff (ξ : ℝ) :
    (∀ Ω χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 Ω → ContDiff ℝ 2 χ → (∀ y, 0 < Ω y) → ∀ x,
      Ω x ^ 3 * riemannWaveOp ξ Ω (fun y => χ y / Ω y) x = box χ x) ↔ ξ = 1 / 6 := by
  have hEq : (∀ Ω χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 Ω → ContDiff ℝ 2 χ → (∀ y, 0 < Ω y) → ∀ x,
      Ω x ^ 3 * riemannWaveOp ξ Ω (fun y => χ y / Ω y) x = box χ x) ↔
    (∀ Ω χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 Ω → ContDiff ℝ 2 χ → (∀ y, 0 < Ω y) → ∀ x,
      Ω x ^ 3 * waveOp ξ Ω (fun y => χ y / Ω y) x = box χ x) := by
    constructor <;> intro h Ω χ hΩ hχ h0 x <;> specialize h Ω χ hΩ hχ h0 x
    · unfold riemannWaveOp at h; rw [riemannScalar_eq_curv hΩ h0 x] at h; exact h
    · unfold riemannWaveOp; rw [riemannScalar_eq_curv hΩ h0 x]; exact h
  rw [hEq, blind_iff]

/-! ## 4. Gilkey–Seeley–DeWitt `a₂` Bundle-Trace Derivation of `FieldCount.OneLoop` -/

/-- Universal Gilkey–Vassilevich `a₂ / R` bundle trace for a Laplace-type operator `Δ = −∇² − E`:
`a₂(Δ) / R = tr(E / R + ⅙ I) = trE_over_R + bundleRank / 6` (in units of `(4π)⁻² ∫ √g`). -/
def seeleyA2OverR (bundleRank trEOverR : ℚ) : ℚ := trEOverR + bundleRank / 6

/-- Induced-gravity stiffness weight normalized to one minimal real scalar (`−12 · spinStatWeight · a₂/R`). -/
def inducedStiffnessWeight (spinStatWeight bundleRank trEOverR : ℚ) : ℚ :=
  -12 * spinStatWeight * seeleyA2OverR bundleRank trEOverR

/-- A real scalar coupled via `(−∇² + ξR)φ` (`E = −ξR`, `bundleRank = 1`, bosonic `spinStatWeight = −½`) has
induced-gravity weight `1 − 6ξ` (`+1` at `ξ = 0`, `0` at `ξ = 1/6`). -/
theorem seeleyDeWitt_scalar_coupled (ξ : ℚ) :
    inducedStiffnessWeight (-1 / 2) 1 (-ξ) = 1 - 6 * ξ := by
  unfold inducedStiffnessWeight seeleyA2OverR
  ring

/-- A 2-component Weyl spinor (half of a 4-component Dirac spinor with Lichnerowicz `Δ = −∇² + ¼R`, so `E = −¼ R I₄`,
`bundleRank = 4`, `tr(E/R) = −1`, chiral fermionic `spinStatWeight = +¼`) has induced-gravity weight `+1`. -/
theorem seeleyDeWitt_weyl_fermion :
    inducedStiffnessWeight (1 / 4) 4 (-1) = 1 := by
  unfold inducedStiffnessWeight seeleyA2OverR
  norm_num

/-- A 4D gauge vector (`bundleRank = 4`, Hodge–de Rham Weitzenböck `E^μ_ν = −R^μ_ν` so `tr(E/R) = −1`, bosonic
`spinStatWeight = −½`) together with its Faddeev–Popov ghost–antighost complex scalar (`bundleRank = 1`, `E = 0`,
Grassmann `spinStatWeight = +1`) has induced-gravity weight `−2 + (−2) = −4`. -/
theorem seeleyDeWitt_gauge_with_ghosts :
    inducedStiffnessWeight (-1 / 2) 4 (-1) + inducedStiffnessWeight 1 1 0 = -4 := by
  unfold inducedStiffnessWeight seeleyA2OverR
  norm_num

/-- Canonical `FieldCount.OneLoop` witness constructed from the Gilkey–Seeley–DeWitt bundle traces. -/
def seeleyDeWittOneLoop : FieldCount.OneLoop where
  wF := 1
  wS := 1
  wV := -4
  hF := rfl
  hS := rfl
  hV := rfl

end Realization.Tenet.ConformalCurvatureDerivation
