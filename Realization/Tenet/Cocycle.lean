/-!
# Cocycle — the Cayley–Dickson sign cocycle, with no imports

`epsN i j n` is the sign of `e_i · e_j` at rung `n` (`e_i e_j = epsN i j n · e_{i ⊕ j}`), defined by the
doubling recursion.  It is the same function as `ZeroDivisorCount.eps` (the bridge
`CocycleBridge.epsN_eq_eps` says so), but this file imports nothing, so a file that needs only the
cocycle, `Nat`, `Int`, `List` and `decide` pays no Mathlib import at all.
-/

namespace Realization.Tenet.Cocycle

def epsN : Nat → Nat → Nat → Int
  | _, _, 0 => 1
  | i, j, (n + 1) =>
    let h := 2 ^ n
    if i / h = 0 ∧ j / h = 0 then epsN (i % h) (j % h) n
    else if i / h = 0 ∧ j / h = 1 then epsN (j % h) (i % h) n
    else if i / h = 1 ∧ j / h = 0 then epsN (i % h) (j % h) n * (if j % h = 0 then 1 else -1)
    else epsN (j % h) (i % h) n * (if j % h = 0 then -1 else 1)

/-- a monomial operator on rung `n`: `e_m ↦ sign m · e_{m ⊕ shift}`. -/
structure Mono where
  shift : Nat
  sign : Nat → Int

namespace Mono
def comp (A B : Mono) : Mono := ⟨A.shift ^^^ B.shift, fun m => B.sign m * A.sign (B.shift ^^^ m)⟩
def neg (A : Mono) : Mono := ⟨A.shift, fun m => -A.sign m⟩
def one : Mono := ⟨0, fun _ => 1⟩
def eq (n : Nat) (A B : Mono) : Bool :=
  A.shift == B.shift && (List.range (2 ^ n)).all fun m => A.sign m == B.sign m
def anticomm (n : Nat) (A B : Mono) : Bool := eq n (comp A B) (neg (comp B A))
def commute (n : Nat) (A B : Mono) : Bool := eq n (comp A B) (comp B A)
def sqIs (n : Nat) (A : Mono) (s : Int) : Bool := eq n (comp A A) ⟨0, fun _ => s⟩
end Mono

/-- left multiplication by `e_a` on rung `n`. -/
def Lm (n a : Nat) : Mono := ⟨a, fun m => epsN a m n⟩

end Realization.Tenet.Cocycle
