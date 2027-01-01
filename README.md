# Gravity2

**The Eternal XOR** · Chris Forrester · v2.1

[**A sphere, doubling**](a_sphere_doubling.pdf) · [**Light that holds itself**](the_dark_cell.pdf) · [**Full monograph**](conformal_structure_of_matter_and_geometry.pdf)

**We can sell you Time.**

Give me the electric and magnetic variances E and B of an isotropic cell of light, in the same units and with no cross-correlation. I can give you the rate of its clock, √(E/B). Double E at fixed B and the clock runs √2 times as fast.

**Now let the light travel by the clock it sets. Can it hold itself in place?**

In [November’s paper](https://doi.org/10.5281/zenodo.24440325) I proposed that the correlations of a gauge field determine the conformal geometry of spacetime. Let C be the positive-definite correlation matrix of the six field components and J the wedge pairing on two-forms. The equation H C H = J C J has a unique positive-definite solution.

**H(C) = C⁻¹⁄² |C¹⁄² J C¹⁄²| C⁻¹⁄²**

As the light moves, its correlations change. I calculate H again and let the light propagate in the geometry it just set.

## What happens if you stop the simulation too soon?

At t = 400, both packets are still held.

I launched sixteen quanta on a periodic 12³ lattice in the two-sheet Maxwell–Proca model, with no imposed reflecting wall. Between the two runs I changed the launch phase by 0.000125.

| Launch phase | Outcome |
| --- | --- |
| 0.166250 | The packet lets go at t = 564.18. |
| 0.166375 | At t = 700 the cell still holds 5.940 quanta in the relative field. |

Stop at t = 400 and you miss the release. How long the second packet holds beyond t = 700 remains open.

**Does the changing geometry make the difference?** In a separate experiment I launched a 23-quantum packet twice at the same initial energy. At a central coupling of 1.00, the live geometry held 6.203 quanta through t = 250. With H frozen at its initial value, the packet let go at t = 222.51. At a coupling of 0.02, both runs held.

The [monograph](conformal_structure_of_matter_and_geometry.pdf) gives the controls in §16. A separate gravitational equilibrium calculation in §17 gives a horizonless dark matter candidate of **41.01 μg**.

## Where the three generations enter

Start with [A sphere, doubling](a_sphere_doubling.pdf). At dimension 16 the Cayley–Dickson multiplication table carries the algebra I use for one generation of matter. At 64 it carries spacetime spin with it. At 256 there are [four blocks of 64](figures/left_and_right.pdf).

Take an imaginary generator from the first block and multiply across all four. You get **left, right, right, minus right**. The identity stays positive across all four.

You can check all 16,384 signs below. I interpret the first block as the observer’s frame and the other three as matter generations.

There is a second count in §14. Within the model, requiring gravity to attract rules out fewer than three generations. Requiring the cell to sit outside its gravitational radius rules out more.

## How far is the horizon?

[Light that holds itself](the_dark_cell.pdf) follows the calculation from a cell of light to the scale of the universe.

On the mass trajectory in §12, the lightest neutrino comes out at 2.886 meV. Its reduced Compton wavelength is 68.37 μm. Balancing photon and neutrino pressures gives a width of 62.31 μm.

The striking part is the square. The cosmological horizon radius scales as that width **squared**, divided by the Planck length. Every doubling of the width gives two doublings of the radius. Section 19 works through the normalization and gives **202.70 doublings** from a starting length of 0.97656 Planck lengths to the de Sitter horizon.

## What the processors measured

I tested the encoded dynamics on superconducting processors across 23 campaigns and 4,306,944 shots. In one 32-qubit reflection test I sent in the word `1011`.

| Setting | Word returned intact | Fraction of all shots |
| --- | ---: | ---: |
| Mirror on | 2,179 of 4,096 | 53.20% |
| Mirror off | 15 of 4,096 | 0.37% |

The denominator includes every attempt. The [recorded counts](audit/hardware.json) and [audit](audit/REPORT.md) also give the rates after selection. Sections 25–26 describe what the circuits encode.

## Check the multiplication table

From the repository root, run the following with Python 3.9 or later and assertions enabled. The [checker](audit/structure.py) uses only the standard library. Running it in a temporary directory preserves the [archived result](audit/structure.json).

```sh
work=$(mktemp -d)
cp audit/structure.py "$work/"
python3 -B "$work/structure.py"
cmp "$work/structure.json" audit/structure.json && echo "Exact match"
```

The checker tests all 16,384 block relations. It also counts the whole and torn planes at each doubling. At dimension 16, eight are whole and seven are torn.

## Read the objections

The [technical review](audit/Gravity_2_Review.pdf) examines an earlier draft. Read it alongside the [response](audit/AUDIT_RESPONSE_AND_RECONCILIATION_20261227.md) and §§29–30 of the monograph. Those sections cover falsification tests, the cost of the choices in bits and the Lean 4 verification inventory.

**I welcome independent attempts to break the result.** Does the phase boundary move when you change the box size or boundary conditions? Does the 1 + 3 split admit a different physical interpretation? Show me the first step where we disagree and give me enough of the calculation to repeat it.

## Check the Lean proofs

The [Gravity2 target](lakefile.toml) covers **57 Lean source files**. Start with the [four-block multiplication rule](Realization/Tenet/Generation/GenerationsAt256Right.lean), [the three-generation argument](gravity2_repair/Families.lean) or the [post-audit proofs](Realization/Tenet/GravityTwoV20Closures.lean). The [theorem index](audit/lean_references.csv) maps the reviewed paper to source files and declarations.

The [file list](Gravity2.sha256) pins the 46 imported modules, seven [GravityTwo proofs](gravity2_repair/), four [review proofs](audit/README.md) and three project files. Check the exact source bytes from the repository root without running Lean.

```sh
shasum -a 256 -c Gravity2.sha256
```

The project uses [Lean 4.29.0-rc8](lean-toolchain) and [pinned dependencies](lake-manifest.json). In an existing checkout with the dependencies installed, check that every compiled module is current without recompiling anything.

```sh
lake build --no-build Gravity2
```

For a fresh checkout, fetch the Mathlib cache and check it before building the proofs. The cache helper itself may need to compile. The command stops if the Mathlib cache is incomplete.

```sh
lake exe cache get && lake build --no-build +Mathlib && lake build Gravity2
```

The [archived audit](audit/README.md) records an earlier workspace-wide check. Its inventory scripts, the separate Wilson bridge and the raw simulation and hardware runs are outside this build.

## Build the papers

With TeX Live and `latexmk` installed, run this from the repository root.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error \
  a_sphere_doubling.tex the_dark_cell.tex conformal_structure_of_matter_and_geometry.tex
```

**Chris Forrester** · *Conformal Structure of Matter and Geometry: Weighing Unification, Photonic Dark Cells, and a 202-Doubling Horizon in Bits* · [Zenodo, always the latest version](https://doi.org/10.5281/zenodo.25757322) · [v2.3](https://zenodo.org/records/25854640) · [v2.1](https://zenodo.org/records/25757323)
