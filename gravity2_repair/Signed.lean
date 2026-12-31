import Realization.Tenet.Lorentzian
import Realization.Tenet.Selection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
Apply the signed constitutive rule to the owner's positive selector on all six
two-form components. The rank-three electric plane is independent input.
The plane must be totally null for the wedge product. No block-diagonality
is imposed on either matrix.
-/
noncomputable section
namespace GravityTwo.Signed

open scoped Matrix MatrixOrder
open Matrix Realization.Tenet.Covariance Realization.Tenet.Selection
open Realization.Tenet.Lorentzian

section RingIdentities
variable {R : Type*} [Ring R]

def flip (p : R) := 1 - 2 * p
def pair (c p q : R) := c - 2 * (p * c * q)

theorem flip_sq (p : R) (hp : p*p=p) : flip p * flip p = 1 := by
  unfold flip
  calc
    _ = 1 - 4*p + 4*(p*p) := by noncomm_ring
    _ = 1 := by rw [hp]; noncomm_ring

theorem pair_twice (c p q : R) (hp : p*p=p) (hq : q*q=q) :
    pair (pair c p q) p q = c := by
  unfold pair
  calc
    _ = c - 4*(p*c*q) + 4*((p*p)*c*(q*q)) := by noncomm_ring
    _ = c := by rw [hp,hq]; noncomm_ring

theorem corners (c p q : R) (hp : p*p=p) (hq : q*q=q) :
    flip p * pair c p q * flip q = -c + 2*((1-p)*c*(1-q)) := by
  have h₁ : flip p*p = -p := by
    unfold flip
    rw [sub_mul, one_mul, mul_assoc, hp]
    noncomm_ring
  have h₂ : q*flip q = -q := by
    unfold flip
    calc
      _ = q - 2*(q*q) := by noncomm_ring
      _ = -q := by rw [hq]; noncomm_ring
  unfold pair
  calc
    _ = flip p*c*flip q - 2*((flip p*p)*c*(q*flip q)) := by noncomm_ring
    _ = _ := by rw [h₁,h₂]; unfold flip; noncomm_ring

theorem signed (h j c p q : R) (hj : j*j=1) (hc : h*c*h=j*c*j)
    (hh : h*j*h=j) (hp : p*p=p) (hq : q*q=q) (hadj : q*h=h*p)
    (hl : h*(1-p)=j*p*j*h) (hr : (1-q)*h=h*j*q*j) :
    let u := h * flip p
    u*j*u = -j ∧ u*pair c p q*u = -(j*pair c p q*j) := by
  have hd : h*flip p = flip q*h := by
    unfold flip
    calc
      _ = h-2*(h*p) := by noncomm_ring
      _ = _ := by rw [←hadj]; noncomm_ring
  have hpp : h*(1-p)*j = j*p*j*h*j := by rw [hl]
  have hcj : h*(1-p)*j*h = j*p := by
    calc
      _ = j*p*j*h*j*h := by rw [hpp]
      _ = j*p*j*(h*j*h) := by noncomm_ring
      _ = j*p*(j*j) := by rw [hh]; noncomm_ring
      _ = _ := by rw [hj,mul_one]
  have hm : h*flip p*j*h = -(j*flip p) := by
    calc
      _ = 2*(h*(1-p)*j*h)-h*j*h := by unfold flip; noncomm_ring
      _ = _ := by rw [hcj,hh]; unfold flip; noncomm_ring
  constructor
  · calc
      _ = (h*flip p*j*h)*flip p := by noncomm_ring
      _ = -j*(flip p*flip p) := by rw [hm]; noncomm_ring
      _ = -j := by rw [flip_sq p hp, mul_one]
  · calc
      _ = h*flip p*pair c p q*(flip q*h) := by rw [←hd]
      _ = h*(flip p*pair c p q*flip q)*h := by noncomm_ring
      _ = -(h*c*h) + 2*((h*(1-p))*c*((1-q)*h)) := by
        rw [corners c p q hp hq]
        noncomm_ring
      _ = -(j*c*j)+2*(j*p*j*(h*c*h)*j*q*j) := by
        rw [hl,hr,←hc]
        noncomm_ring
      _ = -(j*c*j)+2*(j*p*(j*j)*c*(j*j)*q*j) := by rw [hc]; noncomm_ring
      _ = _ := by rw [hj]; unfold pair; noncomm_ring
end RingIdentities

abbrev M := Matrix (Fin 6) (Fin 6) ℝ
abbrev Basis := Matrix (Fin 6) (Fin 3) ℝ

def proj (h : M) (b : Basis) := b * (bᵀ*h*b)⁻¹ * bᵀ * h

theorem splitting (h j : M) (b : Basis) (hh : h.PosDef) (hj : j*j=1)
    (hc : h*j*h=j) (hb : Function.Injective b.mulVec) (hn : bᵀ*j*b=0) :
    let p := proj h b
    p*p=p ∧ pᵀ*h=h*p ∧ p+(j*h)*p*(j*h)=1 := by
  let a := j*h
  let g := bᵀ*h*b
  let l := g⁻¹*bᵀ*h
  have hs : hᵀ=h := by
    have hh' := hh.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at hh'
  have hg : g.PosDef := by
    have u := hh.conjTranspose_mul_mul_same hb
    rwa [conjTranspose_eq_transpose_of_trivial] at u
  have sg : gᵀ=g := by
    have u := hg.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at u
  have hl : l*b=1 := by
    have u := Matrix.nonsing_inv_mul g ((Matrix.isUnit_iff_isUnit_det g).mp hg.isUnit)
    dsimp [l,g] at *
    simpa only [Matrix.mul_assoc] using u
  have ha : a*a=1 := by
    calc
      _ = j*(h*j*h) := by dsimp [a]; noncomm_ring
      _ = 1 := by rw [hc,hj]
  have hz : l*(a*b)=0 := by
    calc
      _ = g⁻¹*(bᵀ*(h*j*h)*b) := by dsimp [l,a]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hc,hn,Matrix.mul_zero]
  have hi : fromRows l (l*a)*fromCols b (a*b) = 1 := by
    rw [fromRows_mul_fromCols, hl, hz, Matrix.mul_assoc l a (a*b), ←Matrix.mul_assoc a a b, ha, Matrix.one_mul,
      hl, Matrix.mul_assoc l a b, hz, fromBlocks_one]
  have hi' := (fromCols_mul_fromRows_eq_one_comm finSumFinEquiv.symm b (a*b) l (l*a)).mpr hi
  rw [fromCols_mul_fromRows] at hi'
  have hp : proj h b=b*l := by dsimp [proj,l,g]; simp only [Matrix.mul_assoc]
  refine ⟨?_,?_,?_⟩
  · change proj h b*proj h b=proj h b
    rw [hp,Matrix.mul_assoc,←Matrix.mul_assoc l b l,hl,Matrix.one_mul]
  · change (b*g⁻¹*bᵀ*h)ᵀ*h=h*(b*g⁻¹*bᵀ*h)
    simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv, sg, hs, Matrix.mul_assoc]
  · change proj h b+a*proj h b*a=1
    rw [hp]
    simpa only [Matrix.mul_assoc] using hi'

/-- Exact application to the original selector for every positive cone input. -/
theorem owner_signed (c : M) (hC : c.PosDef) (b : Basis)
    (hb : Function.Injective b.mulVec) (hn : bᵀ*(Jwedge : M)*b=(0 : Matrix (Fin 3) (Fin 3) ℝ)) :
    let h := Hsel c
    let p := proj h b
    let u := h * flip p
    let v := pair c p pᵀ
    u * Jwedge * u = -Jwedge ∧ u * v * u = -(Jwedge * v * Jwedge) ∧
    (Jwedge*u)*(Jwedge*u) = -1 ∧ pair v p pᵀ = c ∧ u * flip p = h := by
  let h := Hsel c
  let p := proj h b
  have hj : (Jwedge : M)*Jwedge=1 := Jwedge_mul_self
  have hh : h*Jwedge*h=Jwedge := Hsel_constraint hC
  obtain ⟨hp,hadj,hc⟩ := splitting h Jwedge b (Hsel_posDef hC) hj hh hb hn
  have ht : pᵀ*pᵀ=pᵀ := by rw [←transpose_mul]; exact congrArg Matrix.transpose hp
  have hl : h*(1-p)=Jwedge*p*Jwedge*h := by
    have hx : 1-p=Jwedge*h*p*(Jwedge*h) := by
      exact sub_eq_iff_eq_add'.mpr hc.symm
    calc
      _ = h*(Jwedge*h*p*(Jwedge*h)) := by rw [hx]
      _ = (h*Jwedge*h)*p*Jwedge*h := by noncomm_ring
      _ = _ := by rw [hh]
  have hr : (1-pᵀ)*h=h*Jwedge*pᵀ*Jwedge := by
    have hs : hᵀ=h := by
      have u := (Hsel_posDef hC).isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at u
    have u := congrArg Matrix.transpose hl
    simpa only [transpose_mul, transpose_sub, transpose_one, hs, Jwedge_transpose,
                Matrix.mul_assoc] using u
  obtain ⟨h₁,h₂⟩ := signed h Jwedge c p pᵀ hj (Hsel_solves hC) hh hp ht hadj hl hr
  exact ⟨h₁,h₂,star_complex _ _ h₁ hj,pair_twice c p pᵀ hp ht,
    by change h*flip p*flip p=h; rw [mul_assoc,flip_sq p hp,mul_one]⟩

#print axioms flip_sq
#print axioms pair_twice
#print axioms corners
#print axioms signed
#print axioms splitting
#print axioms owner_signed
end GravityTwo.Signed
