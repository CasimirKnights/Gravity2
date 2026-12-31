import Realization.Tenet.Generation.GenerationsAt256

/-!
# Generation / GenerationsAt256Right — what the 256's product does on each block, in all 64 directions

For `a < 64`, block `g`'s restricted product `M⁽ᵍ⁾_a e_m = ε(a, 64g + m, 8) e_(a⊕m)` (`Mb g a`) is, by the doubling
recursion of the cocycle: on B₀ the 64's LEFT multiplication `L_a`; on B₁ and on B₂ the 64's RIGHT multiplication
`R_a e_m = e_m e_a = ε(m, a, 6) e_(m⊕a)`; on B₃ minus the right multiplication (`a ≠ 0`). Decided here for every
`a < 64` (64 directions × 64 states per block). This is why the intertwiners of `GenerationsAt256.lean` exist: the
conjugation turns left multiplication into minus right multiplication (`Φ₃`), and the volume element of Cl(0,10)
turns that sign back (`Φ₁ = Φ₂`). It also says why B₁ and B₂ are literally the same representation.
-/

namespace Realization.Tenet.Generation.Generations256

open Realization.Tenet.Cocycle (epsN Mono Lm)
open Realization.Tenet.Generation.Gauge.Lorentz64 (sc)

set_option maxRecDepth 100000

/-- right multiplication by `e_a` on the 64: `e_m ↦ e_m e_a = ε(m, a, 6) e_(m⊕a)`. -/
def Rm (a : Nat) : Mono := ⟨a, fun m => epsN m a 6⟩

-- B₀: left multiplication, all 64 directions.
set_option maxHeartbeats 0 in
/-- on B₀, for every `a < 64`, the 256's restricted product IS the 64's left multiplication `L_a`. -/
theorem block0_left : ((List.range 64).all fun a => Mono.eq 6 (Mb 0 a) (Lm 6 a)) = true := by
  decide +kernel

-- B₁: right multiplication.
set_option maxHeartbeats 0 in
/-- on B₁, for every `a < 64`, the 256's restricted product IS the 64's right multiplication `R_a`. -/
theorem block1_right : ((List.range 64).all fun a => Mono.eq 6 (Mb 1 a) (Rm a)) = true := by
  decide +kernel

-- B₂: right multiplication.
set_option maxHeartbeats 0 in
/-- on B₂, for every `a < 64`, the 256's restricted product IS the 64's right multiplication `R_a` (so B₁ and B₂
carry literally the same products). -/
theorem block2_right : ((List.range 64).all fun a => Mono.eq 6 (Mb 2 a) (Rm a)) = true := by
  decide +kernel

-- B₃: minus right multiplication.
set_option maxHeartbeats 0 in
/-- on B₃, for every `a < 64`, the 256's restricted product IS minus the 64's right multiplication, `−R_a`, for
`a ≠ 0` (and the identity for `a = 0`). -/
theorem block3_minus_right :
    ((List.range 64).all fun a => Mono.eq 6 (Mb 3 a) (if a = 0 then Rm 0 else sc (-1) (Rm a))) = true := by
  decide +kernel

-- non-vacuity: left and right multiplication differ on the 64.
set_option maxHeartbeats 0 in
/-- NON-VACUITY: on the 64 left and right multiplication by `e_1` differ (the 64 is not commutative), so B₀ and B₁
carry different matrices and the intertwiner of `GenerationsAt256.lean` is doing work. -/
theorem left_ne_right : Mono.eq 6 (Lm 6 1) (Rm 1) = false := by
  decide +kernel

end Realization.Tenet.Generation.Generations256
