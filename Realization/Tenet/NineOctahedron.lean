/-!
# NineOctahedron — the doubling on the nine is the stasis cell's own symmetry

T193 (2026-12-18; `realization_lean_log.md`, the entry "T193, T194, T195 DECLARED BEFORE ANY RUN").

The six corners of the stasis cell's octahedron, in the record's order `+x, -x, +y, -y, +z, -z` (indices `0 … 5`),
carry the characters `1, 8, 2, 7, 4, 5` of the nine.  Doubling `n ↦ 2n mod 9` on the characters is the corner map
`sig`: `+x → +y → +z → -x → -y → -z → +x`.  The statements below say that this map is a symmetry of the cell's
octahedron, that its powers and eigen-sectors are the cell's modes (uniform, triplet, doublet), and two arithmetic
facts of the kernel on the nine.  Every statement is a finite check closed by `decide`; the file imports nothing.
-/

namespace Realization.Tenet.NineOctahedron

/-- the six corners, `+x, -x, +y, -y, +z, -z` -/
def corners : List Nat := List.range 6

/-- the character on each corner: `+x, -x, +y, -y, +z, -z ↦ 1, 8, 2, 7, 4, 5` -/
def ch : Nat → Nat
  | 0 => 1 | 1 => 8 | 2 => 2 | 3 => 7 | 4 => 4 | _ => 5

/-- the opposite corner -/
def opp : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4

/-- the corner map of the doubling: `+x → +y → +z → -x → -y → -z → +x` -/
def sig : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 1 | _ => 0

/-- doubling on the nine -/
def dbl (n : Nat) : Nat := 2 * n % 9

/-- `k` doublings of a corner -/
def sigPow : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => sig (sigPow k i)

/-- two corners are joined by an edge of the octahedron: different and not opposite -/
def adj (i j : Nat) : Bool := i != j && j != opp i

/-! ## The characters and the doubling -/

/-- the six characters are exactly the units of the nine (the residues not divisible by three), each on one corner -/
theorem characters_are_the_units :
    (List.range 9).all (fun n => (n % 3 != 0) == corners.any (fun i => ch i == n)) = true ∧
    corners.all (fun i => corners.all (fun j => (ch i == ch j) == (i == j))) = true := by decide

/-- opposite corners carry `n` and `-n` on the nine -/
theorem opposite_sum_nine : corners.all (fun i => ch i + ch (opp i) == 9) = true := by decide

/-- doubling on the characters is the corner map -/
theorem doubling_is_the_corner_map : corners.all (fun i => dbl (ch i) == ch (sig i)) = true := by decide

/-- the corner map keeps the octahedron's edges -/
theorem keeps_edges :
    corners.all (fun i => corners.all (fun j => adj (sig i) (sig j) == adj i j)) = true := by decide

/-- the corner map keeps opposite pairs: `2(-n) = -(2n)` -/
theorem keeps_opposites : corners.all (fun i => sig (opp i) == opp (sig i)) = true := by decide

/-- three doublings are the inversion through the centre -/
theorem cube_is_inversion : corners.all (fun i => sigPow 3 i == opp i) = true := by decide

/-- six doublings are the identity, and no fewer -/
theorem order_six :
    corners.all (fun i => sigPow 6 i == i) = true ∧
    [1, 2, 3, 4, 5].all (fun k => corners.any (fun i => sigPow k i != i)) = true := by decide

/-- one orbit: from any corner the doubling reaches every corner within six steps (so its time average is even) -/
theorem one_orbit :
    corners.all (fun i => corners.all (fun j => (List.range 6).any (fun k => sigPow k i == j))) = true := by decide

/-! ## The cell's Laplacian and its modes -/

/-- the octahedron's graph Laplacian, `4 − A` -/
def lap (i j : Nat) : Int := if i == j then 4 else if adj i j then -1 else 0

/-- the doubling as a matrix: `e_j ↦ e_(sig j)` -/
def perm (i j : Nat) : Int := if i == sig j then 1 else 0

/-- the product of two six-by-six matrices -/
def mul (A B : Nat → Nat → Int) (i j : Nat) : Int := corners.foldl (fun s k => s + A i k * B k j) 0

/-- the doubling commutes with the cell's Laplacian -/
theorem commutes_with_laplacian :
    corners.all (fun i => corners.all (fun j => mul perm lap i j == mul lap perm i j)) = true := by decide

/-- the Laplacian applied to a function of the corners -/
def lapApply (f : Nat → Int) (i : Nat) : Int := corners.foldl (fun s j => s + lap i j * f j) 0

/-- a function of the corners by its six values -/
def vec (a b c d e g : Int) : Nat → Int
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => g

/-- the uniform mode -/
def uni : Nat → Int := vec 1 1 1 1 1 1
/-- the triplet, axis by axis -/
def tx : Nat → Int := vec 1 (-1) 0 0 0 0
def ty : Nat → Int := vec 0 0 1 (-1) 0 0
def tz : Nat → Int := vec 0 0 0 0 1 (-1)
/-- the doublet -/
def d1 : Nat → Int := vec 1 1 (-1) (-1) 0 0
def d2 : Nat → Int := vec 1 1 1 1 (-2) (-2)
/-- the triplet along the doubling's own axis `(1, -1, 1)`, and two vectors across it, `(1, 1, 0)` and `(0, 1, 1)` -/
def axis : Nat → Int := vec 1 (-1) (-1) 1 1 (-1)
def p1 : Nat → Int := vec 1 (-1) 1 (-1) 0 0
def p2 : Nat → Int := vec 0 0 1 (-1) 1 (-1)

/-- `f` is an eigenvector of the Laplacian with eigenvalue `lam` -/
def eigen (f : Nat → Int) (lam : Int) : Bool := corners.all (fun i => lapApply f i == lam * f i)

/-- the cell's modes: the uniform at 0, the triplet at 4, the doublet at 6 -/
theorem modes_of_the_cell :
    eigen uni 0 = true ∧ eigen tx 4 = true ∧ eigen ty 4 = true ∧ eigen tz 4 = true ∧
    eigen axis 4 = true ∧ eigen p1 4 = true ∧ eigen p2 4 = true ∧
    eigen d1 6 = true ∧ eigen d2 6 = true := by decide

/-- one doubling acting on a function of the corners -/
def pull (f : Nat → Int) (i : Nat) : Int := f (sig i)

/-- a function of the corners that vanishes at every corner -/
def zero6 (f : Nat → Int) : Bool := corners.all (fun i => f i == 0)

/-- the doubling's frequencies are the cell's modes: 0 on the uniform; 2/6 and 4/6 on the doublet
(`x² + x + 1 = 0`); 3/6 on the triplet's axis (`x = -1`) and 1/6, 5/6 across it (`x² - x + 1 = 0`);
three doublings turn every triplet vector over and leave the doublet as it was -/
theorem frequencies_are_the_modes :
    zero6 (fun i => pull uni i - uni i) = true ∧
    zero6 (fun i => pull (pull d1) i + pull d1 i + d1 i) = true ∧
    zero6 (fun i => pull (pull d2) i + pull d2 i + d2 i) = true ∧
    zero6 (fun i => pull axis i + axis i) = true ∧
    zero6 (fun i => pull (pull p1) i - pull p1 i + p1 i) = true ∧
    zero6 (fun i => pull (pull p2) i - pull p2 i + p2 i) = true ∧
    zero6 (fun i => tx (sigPow 3 i) + tx i) = true ∧
    zero6 (fun i => ty (sigPow 3 i) + ty i) = true ∧
    zero6 (fun i => tz (sigPow 3 i) + tz i) = true ∧
    zero6 (fun i => d1 (sigPow 3 i) - d1 i) = true ∧
    zero6 (fun i => d2 (sigPow 3 i) - d2 i) = true := by decide

/-! ## The kernel on the nine -/

/-- the even cell of the eighteen whose character is `c` -/
def evenCell (c : Nat) : Nat := if c % 2 == 0 then c else c + 9

/-- `729 · K(d) / (π⁴/96)` at the even cell, `d = m/9` with `m = min(e/2, 9 − e/2)`: `32m³ − 216m² + 729` -/
def k729 (c : Nat) : Int :=
  let h := evenCell c / 2
  let m : Int := Int.ofNat (min h (9 - h))
  32 * m ^ 3 - 216 * m ^ 2 + 729

/-- the kernel is the same on opposite corners and takes its three values on the three axes -/
theorem kernel_on_the_axes :
    corners.all (fun i => k729 (ch i) == k729 (ch (opp i))) = true ∧
    k729 (ch 0) = -679 ∧ k729 (ch 2) = 545 ∧ k729 (ch 4) = 121 := by decide

/-- `30 · 9⁴ · B₄(m/9) = 30 · (m(9 − m))² − 9⁴` -/
def ret (m : Nat) : Int := 30 * (Int.ofNat (m * (9 - m))) ^ 2 - 6561

/-- the return `S = -(π⁴/3)·B₄`: over the doubling's orbit its mean is `39/(30·9⁴)`, which is `-13/2187` of
`B₄(0) = -1/30`; over all nine it is `-1/(30·9⁴)`, `1/9⁴` of `B₄(0)` -/
theorem returns_over_the_orbit :
    ([1, 2, 4, 5, 7, 8].map ret).foldl (· + ·) 0 = 234 ∧
    ((List.range 9).map ret).foldl (· + ·) 0 = -9 ∧
    (39 : Int) * 2187 = 13 * 6561 ∧ (9 : Int) ^ 4 = 6561 := by decide

end Realization.Tenet.NineOctahedron
