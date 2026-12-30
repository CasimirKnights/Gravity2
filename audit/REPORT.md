# Gravity 2  /  Independent technical audit

**26 December 2026**  ·  *The Eternal XOR — A sphere, doubling*  
*Light that holds itself — The sphere-and-cube dark-matter cell*  ·  All 12 figures

## Decision  /  Major revision

The most substantial results are the finite algebra, the positive-matrix selection theorem, the explicitly bounded cavity spectra and several reproducible quantum-circuit contrasts. The papers should present a **mathematical construction with conditional physical models**. The present evidence does not establish a theory of gravity, a stable dark-matter particle, or a laboratory observation of a gravitational horizon.

**The central missing implication is testable.** Use the recorded cell populations and cancel the pressure. The filled covariance is $C=I_6/3$, its clock is one and its determinant is $1/729>0$. Joining that cell continuously to the quoted empty vacuum can keep every eigenvalue positive. A singular wall needs its own equation. Section 7A gives a second test. In a regular Schwarzschild frame the signed law admits a horizon with a full-rank moment matrix. In the ordinary timelike perfect-fluid model, none of the 56 equal-area exterior rows permits radial stability at causal sound speed. See section 9A.

## What to change before circulation

1. **Separate the cell, junction and exterior.** Specify the real-time metric and scale, solve a signed matching problem and demonstrate stability and leakage. The eight-doublet scan selects none of the three quoted closures under the variations in section 8A. Correct the factor of two in main Figure 6 and the cap mass statement in the companion.
2. **Correct the clock experiment.** The six paths come from host processing of fixed circuits. The constant-input recurrence has an exact transition at **6.020600 dB**. Its fixed point escapes to infinity. The claimed finite saddle-node and sequential chip feedback are unsupported.
3. **Report denominators and controls.** Three-cell transfer remains strong at **4,069 / 6,144** shots. The printed 97.58% uses 4,170 retained shots. The four-bin radiation fit is sensitive to how the counts are modeled. The archive contains **4,306,944** shots across 28 jobs.
4. **Redraw the sky comparison and qualify the evidence score.** The ACT ordinates are placed on the hypothesis line. The ledger reproduces as a score, with no likelihood-ratio calibration.

**Release check.** Both papers rebuilt from source. All 25 pages matched in text and at 108 dpi. Regenerating the graphics reproduced the plotting errors. The originals are unchanged.

**Reproduction.** All 121 local Lean modules rebuilt using existing external dependencies. I checked 41 additional review results separately. The [isolated replay](runs.json) matched 18,587 non-timing values. See sections 25–26 for scope.


# 1  /  How to read the findings

**Locations.** The [reading copy](Reading_Copy.pdf) pairs each submitted page with review notes and links to this report. M followed by a number refers to a line of [the main TeX file](../a_sphere_doubling.tex). D refers to [the companion](../the_dark_cell.tex). Figure numbers follow each paper. The source and data register at the end identifies the program families, independent checks and machine-readable results. These locations apply to the audited versions. A label such as YM209 is a local experiment identifier.

**Method.** I checked the delivered PDFs against the exact TeX and figure files, inspected the pages and all figures, located the cited declarations, worked back through the original programs to the data, and implemented separate calculations where a result drives a larger inference. The [project’s earlier audit](../../python_algos/sedenion_sm/README.md) at lines 258–267 already flags the shot total, conditioning, dimension, mass scale and several circuit issues. I recomputed these results separately. The supplied job records are local evidence. I made no live submissions, fetched no private device records and cannot authenticate the operator, timestamps or completeness of an external archive from those files.

## How far the evidence goes

| Result | Supported conclusion | Evidence still needed |
|:--|:--|:--|
| One closing lift | A property of the specified algebraic planes | A dynamical reason for selecting physical fields and generations |
| $HCH=JCJ$ | A unique positive solution at positive $C$ | A real-time metric, evolution, scale and matter coupling |
| Vanishing pressure | An isotropic unit clock in the cell construction | A solution for the interface and its physical boundary conditions |
| $1-(1-x)^2$ | A compactness bound on the squared shell equation | A selected branch, equilibrium and stability |
| Finite Maxwell gap | A spectrum with imposed boundaries | Exterior emission rates and cosmological lifetime |
| Chip contrasts | Performance of constructed circuits and estimators | Independent physical predictions tested on appropriate observations |
| BAO fit | A good fit after two parameters are varied | A joint test of all independently fixed inputs |

## Suggested publication split

The main paper can stand on the algebra, the matrix theorem and explicitly conditional emergence results. The companion can stand on a well-specified finite cell, a comparison of candidate gravitational matchings and an experimental methods section. Put each physical identification next to the extra assumption it needs. Give every proposed observational discriminator a numerical exclusion rule, its nuisance parameters and a data cut that has yet to be examined.


# Geometry and the clock  /  Two diagnostic plots

![](cap_and_clock.png)

**Read the axes separately.** The upper panel varies the stiffness of a gravitational model. The shaded span covers the 168 tabulated values. The lower panel evolves the clock in the projected kernel. The circles mark first crossings of 16. See sections 8–11 and the analytic appendix.


# Processor outcomes  /  Two diagnostic plots

![](counts_and_fit.png)

**Read the denominators first.** Each pair above uses one target count. In the lower panel the horizontal axis shows four different mode energies. The logarithmic vertical scale makes the fitted slopes easy to compare. The count fits use both arms jointly and allow the background to vary. See sections 13–15.


# 2  /  The algebra survives several wording errors

## The tear and the count  ·  M30–67

For the stated octonion halves the expansion is correct. Above that step the four individual norm defects of $ac,\bar d b,da,b\bar c$ must also be carried along. They need no correction when the halves compose. Keep the general `sphere_law` separate from the special sedenion identity. See `SphereTear.lean` lines 113, 242, 380 and 760.

The three values $1-\delta,1,1+\delta$ are eigenvalues of $L_q^*L_q$. **Length** changes by $\sqrt{1-\delta},1,\sqrt{1+\delta}$. Figure 1 already uses squares. At $\delta=0$ the eigenspaces coalesce, so a distinguished 4–8–4 splitting needs a nondegeneracy condition. The extreme four-dimensional kernel is consistent with [Biss, Christensen, Dugger and Isaksen, section 7](https://arxiv.org/pdf/0905.2987#page=15).

No two basis units multiply to zero. The count concerns **ordered pairs of distinct two-term supports** $\{i,j\},\{k,l\}$ with $i<j$, $k<l$, matching nonzero XOR and a choice of relative signs giving a zero product. At dimension 16 the count is 168 ordered or 84 unordered. Compare `ZeroDivisorCount.lean` lines 18–30, 1627 and 1788 with [Wilmot's counting convention](https://arxiv.org/pdf/2505.11747#page=20). Write the displayed ordinary arithmetic formula for $n\ge2$ and handle smaller cases separately. Its first factor vanishes at $n=3$ and is negative for smaller $n$. Lean's natural-number subtraction truncates.

## Which planes close  ·  M71–90

Take three linearly independent indices in $\mathbb F_2^n$. This excludes the identity and repetitions. Their span indexes an eight-dimensional real subalgebra. The marking rule works across any such plane. In the already whole case the zero marking suffices.

| Dimension | Whole | Torn | Lift choices checked | Ordered zero supports |
|---:|---:|---:|---:|---:|
| 8 | 1 | 0 | 8 | 0 |
| 16 | 8 | 7 | 120 | 168 |
| 32 | 50 | 105 | 1,240 | 2,520 |
| 64 | 310 | 1,085 | 11,160 | 26,040 |

Independent enumeration from the sign recurrence gave exactly one closing lift in every row, per plane. The all-rung assertion is the separate `one_sphere_closes` theorem. See [structure.json](structure.json).


# 2A  /  What the tear contributes to the codes

## Counting broken pairs  ·  M83–90

The sign $O$ depends on the **pair within the plane**. On the torn plane with nonzero indices $1,2,3,12,13,14,15$ the closing lift marks $12,13,14,15$. I obtain $O(1,12,2)=2$ and $O(1,2,12)=0$. Specify independent triples and distinguish a broken pair from a torn plane. The sign of $O$ selects the relative sign giving zero.

The linear marking law also connects the two counts in section 2. A nonzero binary linear form on a three-space marks four of the seven nonzero points and leaves three unmarked. Thus a torn plane has $4\cdot3=12$ unordered broken pairs. After choosing one as the first support, the four indices outside its span pair into two second supports with the same XOR. Each such configuration spans just one three-space. Consequently
$$
 \#\text{ordered zero supports}=24\,\#\text{torn planes}.
$$
For dimension $D=2^n\ge8$, subtracting the resulting torn count from the total $(D-1)(D-2)(D-4)/168$ leaves $(D-2)(D-4)(D+48)/1344$ whole planes. I checked the pair criterion, signs and lift directly through dimension 64.

## What the eight planes generate  ·  M201

`Rung64CapstoneWeld.lean` lines 178–248 check weights, commutation and syndrome conditions. The **complements** of whole planes give the $X$ rows. The $Z$ construction adds pairwise intersections. I formed both binary spans and exhausted all pure logical supports.

| Code | Rank $X$ | Rank $Z$ | Logical qubits | $d_X$ | $d_Z$ |
|:--|--:|--:|--:|--:|--:|
| Steane | 3 | 3 | 1 | 3 | 3 |
| Reed–Muller | 4 | 10 | 1 | 7 | 3 |

At dimension 16 every plane is a hyperplane over $\mathbb F_2$. Its complement evaluates a nonzero linear functional. **Any eight** distinct functionals span the four-dimensional dual since a proper subspace contains at most seven nonzero elements. Their pair products and original rows therefore span the same quadratic check space by bilinearity. All 6,435 subsets give this result. The whole spheres supply a distinguished generating family. The resulting code cannot identify that family uniquely. See [planes.json](planes.json).

# 3  /  Representations and their physical interpretation

## Where the right action changes sign  ·  M94–137

The sign recurrence works. State that the $q\ne0$ restriction covers **both** lower quadrants. At $q=0$ their signs are $+1,-1$. With the stated basis, the four blocks at 256 carry $L,R,R,-R$ for the imaginary generating units. The identity still acts as $+I$. Figure 4 shows the exception more carefully than the nearby prose. See `GenerationsAt256Right.lean` lines 5–11 and the intertwining statements in `GenerationsAt256.lean` from line 220.

The intertwining checks on the chosen generators are useful evidence. List those operators, the sign convention and the equivalence map. To identify the copies with physical chiral families also requires a field space, statistics, dynamics and a rule for keeping these sectors while removing other copies. Counting translates alone yields $2^k-1$ sectors in this construction.

## What uniqueness means  ·  M112–118

The charge tables and trace checks are concrete internal results. The singlet-annihilation theorem starts with $pA_2+qBL$ and a nonzero projected singlet. It concludes $2p=3q$ **or** $2p=-3q$. State the chosen span, branch, normalization, gauge embedding and chirality. Specify which invariant Yukawa term is used and the matching scale for equalities between couplings. An alternate charge table at eight failing the two sums only tests that assignment.

The prepared-subspace tests measure those operators. Particle content and Lorentz kinematics in an interacting theory require their own argument. D35 could say “no new dark particle field” and specify the sterile state counted in M112 and extra Higgs doublets in M235 and D162.

## The magic number has a state attached  ·  M201

In the chosen binary basis, left multiplication by a basis unit acts by XOR with a sign. The sign's Boolean polynomial has degree at most two through dimension eight and degree three for all 15 nonidentity units at sixteen. This supports the Clifford boundary for these particular permutation gates.

The value 2.023646 bits comes from the **prepared state**
$\psi(x)=\exp(i\pi b(x)/4)/4$, where $b$ counts torn planes through each index. The counts are $0$, seven threes, $0$, seven fours. The normalized fourth Pauli moment is $(4267-168\sqrt2)/16384$. Doubling the phase changes its negative base-two logarithm to about 0.7002. Specify the phase, witness and input in the sentence. A basis state stays a basis state under each such signed permutation. See YM154 lines 342–369 and [structure.py](structure.py).


# 3A  /  What the five and six wires test

## The algebra checks out  ·  M115–118, M204

I solved the commutation equations separately on each XOR diagonal. The real commutants of the first eight left actions have dimensions 1, 4 and 16 at sizes 16, 32 and 64. On 64 the ten specified left actions leave shifts 0, 24, 40, 48. Reconstructing the signed permutations gives all **270** rotation or boost commutators with the 45 force generators exactly zero. The wedge pairing and species ranks agree. See [spin.json](spin.json).

The two signed Pauli identities in `Rung64CapstoneWeld.lean` lines 103–116 are correct. Each overlapping $Z,X$ pair contributes a minus sign. The carry $X_5X_4$ has the same **shift** as $\omega$, while their squares differ. A plain return-probability test of a Pauli group commutator cannot distinguish $-I$ from $I$.

YM153 lines 735–851 tests other operators. At five wires it uses rotations generated by $L_7L_8$ and $L_8L_{16}$ on the zero state. At six it uses force rotations and $\exp(-i\pi Z_5Z_4/4)$ on a projected mixed-helicity state. I recovered the predicted returns. Since $K_3$ is real symmetric and $K_3^2=I$, this unitary phase differs from a real boost $\exp(\eta K_3)$. Remove “tested directly” from M118 or add a phase-sensitive test of the named pair.

## Return counts and the echo correction

Each count uses 8,192 shots. Intervals use 20,000 binomial resamples stratified by twirl. For $q$ qubits the reported statistic before clipping is
$$
 \frac{p-2^{-q}}{\max(0.012,p_{\rm echo}-2^{-q})}.
$$

| Test | CZ | Return | Echo | Ratio | Central 95% |
|:--|--:|--:|--:|--:|--:|
| Five wires | 170 | 423 | 4,236 | 0.042 | 0.032–0.052 |
| Colour | 78 | 4,527 | 4,620 | 0.979 | 0.952–1.008 |
| Weak | 454 | 526 | 594 | 0.854 | 0.735–0.988 |
| Hypercharge | 612 | 342 | 313 | 1.157 | 0.901–1.491 |
| Broken | 290 | 174 | 1,283 | 0.040 | 0.018–0.063 |

CZ counts match within each row. The subsequent “equal-energy” circuits at lines 866–903 all program the same diagonal input with $\epsilon=0.34$ followed by the same cancelling gate blocks. Their spread tests repeatability under different labels.

# 4  /  Three generations and the mass comparisons

## The extra selection rule  ·  M137–156, D162

With zero bare term, the stated one-loop weights and conformally coupled scalars, $N=16n-48$. At $n=3$ this gives **zero**. At seven it gives **+64**. Three is the first allowed count to reach zero. The supplied two-loop settings then give positive values at three. If the intended rule is “choose the first viable rung,” state and justify it. Positivity alone does not select a unique count. A negative kinetic coefficient also needs a stability analysis before interpreting it as a healthy repulsive force.

The conformal scalar calculation answers a precise question. Require the specified massless scalar wave operator to intertwine all local Weyl rescalings with the chosen field weight. The residual vanishes for $\xi=1/6$. Uniform covariance rescaling in the pointwise matrix equation fails to impose this derivative condition by itself. Identify the extra postulate. State the regulator, thresholds and field content that give the numerical two-loop band. The shared count of 48 Weyl fields in [Boyle and Turok](https://arxiv.org/abs/2110.06258) arises in a different cancellation involving 36 dimension-zero scalars.

## Use one renormalization scale  ·  D65

An independent integration following the project's one-loop prescription from the [Huang and Zhou running inputs](https://arxiv.org/pdf/2009.04851#page=10) reproduces the quoted numbers at **different scales**. The first two columns are the down-quark and lepton geometric means.

| Comparison | Step 32 | Step 21 | $t/c$ | $c/u$ |
|:--|--:|--:|--:|--:|
| Cube rule | 27.713 | 64.000 | 256.00 | 512.00 |
| At $M_Z$ | 30.118 | 64.764 | 271.39 | 504.07 |
| At $1.30422\times10^6$ GeV | 29.256 | 64.764 | 287.63 | 504.07 |

At the higher grid point $y_b/y_\tau=1.000176$. The continuous crossing is near $1.31086\times10^6$ GeV in this implementation. Label the matching choices, input uncertainties and finite threshold corrections. Excluding a symmetric term still leaves the spacing and phase to be derived. See [observations.json](observations.json).

An antisymmetric contribution has zero diagonal and can still affect both masses. For example, $\left(\begin{smallmatrix}1&t\\-t&2\end{smallmatrix}\right)$ has singular values $(\sqrt{9+4t^2}\pm1)/2$. YM198 tests such off-diagonal freedom. Its representation exclusion alone cannot determine a mass ratio.


# 4A  /  Inputs to the precision claims

## Nine masses  ·  D65, M112, M235

I reconstructed the seven sets of starting ratios in YM198 lines 1145–1247, then used the YM191 evolution functions. All **63 physical-scale masses** agree with the saved output to the stored precision. The largest relative discrepancy at $M_Z$ is below $10^{-9}$.

| Variant | C0 | C1 | C2 | C3 | C4 | C5 | C6 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| RMS error, % | 8.48 | 4.63 | 6.33 | 4.18 | 1.93 | **1.42** | 6.22 |

C5 uses a magnetic correction in the up sector, a top-dependent correction in the down sector and a $2/9$ rotation in the lepton sector. The up steps at $M_5=730,857$ GeV are **286.29 and 515.57**. The simple step law and the full calculation should have separate rows.

YM191 lines 1293–1337 start with measured running $t,b,\tau$ masses. They set the top and averaged bottom–tau normalization at $M_5$. Varying the inputs separately by $\pm0.1\%$ gives logarithmic sensitivities of the electron mass to bottom and tau of **0.496 and 0.504**. The charm sensitivity to top is 1.319. Omitting the three heavy entries from the summary gives 1.49% RMS. This is an unweighted relative error under specified inputs.

## What the octahedron fixes  ·  M205

The projected doublet matrix is
$$
 \frac1{2187}\begin{pmatrix}-1025&212\sqrt3\\212\sqrt3&999\end{pmatrix}.
$$
It gives the stated $\tan 2\alpha=-53\sqrt3/253$. The bare reactor entry squared is **0.019989**. With the charged-lepton texture in YM207 lines 102–117 it becomes **0.022396**. Replacing the symmetric entry $v_{12}=i$ by 1 gives 0.037114. Assigning the opposite doublet eigenvector to the third column gives 0.647364 with the original lepton choice.

For any $0<r<1$, the same neutrino frame $U$ diagonalizes $U\,\mathrm{diag}(1,1+r,2)U^\dagger$ with splitting ratio $r$ if this is a mass-squared matrix. YM207 line 124 supplies $13/439$ as an input. Separate the derivation of the frame, the charged-lepton structure and the mass eigenvalues. See [flavour.json](flavour.json) and section 17B.

# 5  /  What the matrix theorem selects

## Nine degrees of freedom  ·  M162–174, D39

A four-dimensional symmetric metric has ten components. Removing its local scale leaves **nine**. The same count follows at $H=I$ by diagonalizing $J$ to $(I_3,-I_3)$. A symmetric infinitesimal variation $X$ must satisfy $XJ+JX=0$. Its free off-diagonal block is an arbitrary real $3\times3$ matrix. Replace “five” in M162.

For symmetric positive-definite $C$, put $A=C^{1/2}HC^{1/2}$ and $B=C^{1/2}JC^{1/2}$. Then $A^2=B^2$ and positivity fixes $A=|B|$. This proves uniqueness, gives $HJH=J$ and fixes $\det H=1$. It supports the potential derivative on the open positive cone. The frame covariance must transform the wedge pairing consistently. See `Selection.lean` lines 174–225.

In these conventions $H$ is a positive two-form metric. The Euclidean duality operator is $JH$ and squares to $+I$. For real Lorentzian two-forms it must square to $-I$. The project's `Lorentzian.lean` lines 39–83 and 115–226 explicitly change signs to $HJH=-J$ and $HCH=-JCJ$ via a complex continuation. Give conditions for a real result with the required signature, a time orientation, the lapse relative to a slicing, a scale and consistent source evolution. A positive solution alone gives no causal cone.

## Two useful invariances with precise limits

- For a pure scalar covariance $H(cI)=I$. For $C=\operatorname{diag}(4I_3,I_3)$ with exchange $J$, the first block of $H$ is $I_3/2$. Adding $I_6$ changes it to $\sqrt{2/5}\,I_3$. Hence scalar vacuum added to matter can change the response. The equation also leaves the conformal scale and its gravitational field equation unspecified.
- Adding $tJ$ preserves the equation wherever $C+tJ>0$, directly by $HJH=J$. To apply that statement to a physical $\theta$ dependence, derive the full covariance shift and the other observables in the theory. It gives no bound on a hadronic electric dipole moment.

At singular $C$ the uniqueness proof fails. Even $C\to0$ along different rays gives different $H$ because $H(\alpha C)=H(C)$ for $\alpha>0$. A boundary prescription is essential.


# 5A  /  Testing the real-time prescription

## The real-time branch

The [November preface](../../UNIFICATION_PAPER_20261122.md) lines 94–113 and checklist E13 state the branch condition missing in M162 and D39. For real symmetric $H$ and $C>0$, $HCH$ is positive semidefinite, whereas $-JCJ$ is negative definite. Real time needs a **different moment matrix**.

For a real symmetric signed $C_L$, let $A=C_LJ$. When $A$ has no real eigenvalue take $S=\sqrt{-A^2}A^{-1}$ using the principal square root, and $H_L=JS$. Then $S^2=-I$, $SA=AS$, and $S$ is self-adjoint for $J$ because $A$ is. This gives symmetric $H_L$ with both signed equations. The positive-real-part condition on the eigenvalues of $H_LC_L$ fixes $SA$ to that principal root. I checked 100 perturbations of the signed vacuum. The largest absolute balance residual was below $1.2\times10^{-14}$.

## What happens to the recorded mixed blocks

I averaged `mean_cores` over **24 round-4 chains** as in `lorentzian_form.py` lines 249–271, keeping all nine cells, 175 orbit entries and the electric–magnetic blocks. The positive Euclidean balance holds to $4.1\times10^{-15}$ in relative Frobenius norm. The directional check of $6\,ds$ differs from contraction with $H$ by at most $8.1\times10^{-10}$.

With $W=\mathrm{diag}(iI_3,I_3)$ the prescription is $C_L=W^{-1}CW^{-1}$ and $H_L=WHW$. The median Frobenius norm of one cross block divided by the full norm is **30.81%**. The median imaginary fractions of the full $C_L$ and $H_L$ are **43.57%** and **5.51%**. All 1,575 selected matrices have imaginary fraction above $10^{-9}$. Omitting each chain in turn gives medians of 5.49–5.51%.

Deleting the mixed blocks yields real $H_L$ to rounding but changes the sources. The complex identities hold on the [stored histories](selection.json).

## Does the measure follow the change of frame?  ·  M235

The four [tests](../../python_algos/sedenion_sm/realtime_transduction.py) at lines 83–148 pair 24 chains with the settling run. I kept all nine cells and symmetrized the seven fixed orbits. For $H\mapsto AHA^\mathsf T$, the predicted moment is $P=A^{-\mathsf T}CA^{-1}$. Applying the selector to $P$ gives the predicted metric to $3\times10^{-15}$ relative error.

For the **fixed-grid** reruns I projected the measured change $C'-C$ onto $P-C$. The predicted coefficient is one. Compare uniform 0.1 with a linear ramp from $-0.1$ to 0.1.

| Generator | Uniform | Ramp |
|:--|--:|--:|
| Time–space $02$ | $0.2967\pm0.0011$ | $0.2968\pm0.0019$ |
| Spatial $11-33$ | $0.2923\pm0.0012$ | $0.2715\pm0.0020$ |

Paired jackknife errors describe chain variation. The mismatch norm is 72–77% of the predicted change. Co-moving relabeling remains open. See [code](transport.py) and [cell results](transport.json).

# 5B  /  Can a different frame make the source real?

## An invariant test for the proposed continuation  ·  M162–174, D35–41

The imaginary entries in section 5A invite two remedies. One could pick a frame adapted to each matrix. One could also use the exact freedom $C\mapsto C+tJ$. For the recorded histories these remedies **cannot give a real continued covariance**, even together.

For real $C$ define
$$
 A=CJ,\qquad B=A-\tfrac16\operatorname{Tr}(A)I,\qquad I_3(C)=\operatorname{Tr}(B^3).
$$
A shift $tJ$ adds $tI$ to $A$ and leaves $B$ unchanged. If $T^\mathsf TJT=\delta J$, then
$$
 (TCT^\mathsf T)J=\delta T A T^{-1},\qquad
 I_3(TCT^\mathsf T)=\delta^3 I_3(C).
$$
A real change of four-frame acting on the two-forms scales the wedge pairing by a real determinant. The Wick factor $W^{-1}$ scales it by $-i$. Thus for the combined transformation $\delta$ is nonzero and purely imaginary. The cubic of the result must be purely imaginary. A **real** resulting matrix would make it real. Both are possible only if the original cubic vanishes.

## Checking the sign without eigensolvers

I multiplied the stored binary entries by $2^{72}$ to obtain integers. I summed the chains exactly and formed $6A-\operatorname{Tr}(A)I$ before cubing. The cubic is **strictly positive in all 1,575 means**, all 37,800 individual matrices and all 37,800 means obtained by omitting one chain. It also stays positive in the rounded means used by the source. The dimensionless ratio
$$
 \frac{\operatorname{Tr}(B^3)}{\operatorname{Tr}(B^2)^{3/2}}
$$
has minimum 0.04494 and median 0.18829 over the exact means. Removing the mixed blocks gives exactly zero even after a shear and a pairing shift. See the [integer test](frame_test.py), [results](frame_test.json) and [proof](FrameAudit.lean).

The sign also survives the fixed-orbit symmetrization. Across the measurement, settling baseline and four deformations this gives **9,450 positive cubic traces**. These are repeated tests on related data.

## The metric by itself is different

Take $P=H^{1/2}$ pointwise. Then $P^\mathsf TJP=J$ and $P^{-\mathsf T}HP^{-1}=I$. Wick rotation gives a real signed metric in that adapted frame. My maximum metric discrepancy was below $9\times10^{-15}$. The continued source still had at least 35.8% imaginary norm there. This obstruction applies to the stated congruence on the same moments. It leaves open a different construction from real-time states.

# 5C  /  Three meanings of a small residual

## The potential derivative  ·  M168–169, YM155

On the open positive cone there is a short proof. With $B=C^{1/2}JC^{1/2}$, $CJ$ is similar to $B$ and its spectrum avoids zero. Near the positive and negative eigenvalues take the analytic functions $z$ and $-z$ respectively. The trace derivative of this matrix function gives
$$
 6\,ds=\operatorname{Tr}(\operatorname{sign}(CJ)\,dC\,J)
      =\operatorname{Tr}(H\,dC)
$$
since $J\operatorname{sign}(CJ)=C^{-1/2}|B|C^{-1/2}$. No eigenvector derivative at a repeated eigenvalue is needed. This proves the finite identity. The saved YM155 maximum gradient discrepancy is $2.14\times10^{-9}$. Its maximum stress residual is $1.79\times10^{-13}$. Rechecking all 200 examples using triangular factors gives $4.10\times10^{-10}$ and $1.03\times10^{-13}$ with the same gradient step.

## What cancels in the closed cavity

YM155 lines 153–235 take the second Dirichlet mode of a one-dimensional variable-coefficient eigenproblem. Write $d_i=(\psi_{i+1}-\psi_i)/h$, $B_i=(AN)_{i+1/2}$, $m_i=h(A/N)_i$ and
$$
 r_i=B_{i-1}d_{i-1}-B_i d_i-k^2m_i\psi_i .
$$
Expanding the two reported force terms gives exactly
$$
 F_{\rm ends}+F_{\rm side+medium}=-\tfrac12\sum_i r_i(d_i+d_{i-1}).
$$
This vanishes for **any prescribed positive clock** when the linear solve is exact. My unrelated sloped sinusoidal clock gives a relative force residual of $9.84\times10^{-14}$ despite a relative Euclidean clock mismatch of 7.48. Disturbing one mode entry gives 0.944 relative force error.

At round 12 the archive gives relative cancellation $1.33\times10^{-13}$ and absolute net $3.02\times10^{-9}$ in its normalization. The recorded clock is after the update. The force uses the preceding clock. My separate solve reproduces the clocks and plate terms at the stored six decimals. The maximum pointwise relative mismatch from the **undamped clock target** at that round is 0.815%. It falls below $10^{-10}$ at round 48.

At round 96 the end contribution grows from 22,648 at 250 intervals to 69,330 at 8,000. Cancellation persists. Report linear balance, nonlinear convergence and individual-force resolution separately. See [seven meshes and controls](balance.json).

# 6  /  Long-wavelength gravity and the 600-cell

## An exact positive result with a sharp limit  ·  M176

I regenerated 120 vertices in $\mathbb Q(\sqrt5)$, paired antipodes into 60 lines and found 75 orthogonal four-axis frames. For the uniform vertex measure all 125 even monomials of degrees 2 through 10 match the sphere exactly. Independent sign symmetries kill the odd powers. This extends the selected quartic and sextic checks in `TotalUnificationCapstone.lean` line 480.

At degree 12 the sums of the twelfth powers of projections along $e_1$ and $(e_1+e_2)/\sqrt2$ are respectively $1995/512$ and $31605/8192$. They differ. Restrict the isotropy statement to the tested polynomials and show that the actual kernel requires only those moments. Frame correlations and nonpolynomial dependence require separate treatment. See [structure.json](structure.json).

## The suppression factors have different inputs

I reran YM192, including the optimizer, on the 721-site graph. The three tests reproduced all 276 saved result fields other than timings with NumPy 2.4.6 and SciPy 1.18.1. The definitions in lines 1958–2036 and 2054–2199 separate two results.

| Calculation | What it supports |
|:--|:--|
| Scalar exact pullback, one V1 wave, $k=0.16$, amplitude 0.015 | $1.4598\times10^{10}$ suppression in this example. Bounds are 0.15 for 480 coordinates and 0.05 for four outer coefficients. They are inactive at the solution. |
| Mixed $4$ scalar, $12$ vector, $24$ fermion combination | Extrapolated Schur suppression about $638.3\times$, residual $V/TT=0.001854$. Each phase has a negative definite sampled displacement block. Check sign convention and stability before treating this stationary point as a minimum. |

`TotalUnificationCapstone.lean` line 530 assumes a left inverse and the two covariance identities `hCovH` and `hCovU`. Those identities supply the cancellation. The theorem at `StasisHorizonAndCavity.lean` lines 337–378 fixes a ratio **within the trace-free ansatz**. A trace sector would also allow $k^2(\mathrm{tr}\,h)^2$, unchanged by transverse gauge shifts. The light theorem compares source contractions $3E/4-E/4=2(E/4)$. An observable deflection still needs a solved metric and a null trajectory.

Keep M235's open local covariance problem next to M176. One-loop cancellation and a vanishing Bach tensor on smooth backgrounds leave boundary terms, perturbations and junction stability open. YM195 checks the two smooth regions separately. The cap Weyl tensor vanishes, while the [Schwarzschild vacuum curvature invariant](https://arxiv.org/pdf/gr-qc/0607064#page=4) tends to $48(GM)^2/R^6=12/R^4$ at closure. The jump requires its own matching analysis.


# 6A  /  A cancellation and a numerical floor

## The inverse map explains the result  ·  YM192, test 4C-2

Write $n$ for the unit wave vector, $e\perp n$ for the polarization, $k=0.16$ and $b=0.015/\sqrt2$. The V1 metric is the Euclidean metric pulled back by
$$
 F(x)=x+(b/k)\sin(k n\cdot x)e.
$$
Since $n\cdot F(x)=n\cdot x$, change the plus to minus for the exact inverse. The 484 allowed coefficients include this inverse at every vertex. With exact geodesic lengths it restores every edge and **the scalar action change is exactly zero**. The numerical search recovers the displacements within $3.75\times10^{-8}$ per component. This is a useful test of the solver's response to a prescribed change of coordinates.

## A sign test independent of the optimizer

Let $D$ be the edge incidence, $w_i$ the original weights, $m=0.45$, $d_i=L_i^2/L_{i0}^2-1$ and $K=D^\top\mathrm{diag}(w_i)D+m^2 I$. Change $w_i$ to $w_i/(1+d_i)$ to get $K'$. With $p_i=w_i(DK^{-1}D^\top)_{ii}$ the subtracted scalar action is
$$
 2A=\log(\det K'/\det K)+\sum_i p_i d_i.
$$
By Cauchy–Binet on the stacked rows of $\mathrm{diag}(\sqrt w)D$ and $mI$, the determinant ratio is an average of products of $(1+d_i)^{-1}$ over row subsets. The normalized squared minors are the probabilities. Differentiating $\log\det K$ in $\log w_i$ gives inclusion probability $p_i$. Jensen's inequality gives the lower bound. Applying $\log(1+x)\le x$ to the eigenvalue changes of the normalized operator gives the upper bound.
$$
 0\le\sum_i p_i[d_i-\log(1+d_i)]\ \le\ 2A\ \le\ \sum_i p_i d_i^2/(1+d_i).
$$

For the returned coordinates and the program's three-point rule, $A$ lies between **3.329 and 6.659** times $10^{-14}$ in this evaluation. The implemented subtraction returns **$-3.904\times10^{-13}$** against a baseline near 410. The stable relative determinant in [vertex.py](vertex.py) gives $+5.886\times10^{-14}$. At the same coordinates the apparent factor moves from $1.46\times10^{10}$ to $9.68\times10^{10}$. Report the displacement, absolute residual and numerical floor. The suppression ratio has no stable significant figures.

# 6B  /  Which scalar response was measured?

## An inferred coefficient and two direct checks  ·  YM192, test 4C-1

Here $S,V,TT$ label metric perturbations. All results below use the **mixed** sum of four scalar, twelve vector and twenty-four fermion contributions. At each $k$ and for each phase the program evaluates a Hessian for four displacement coefficients. With $A=Q_{uu}$ and row $b_i=Q_{h_i u}$, the stationary value for mode $i$ is $Q_{ii}-b_i A^+ b_i^\top$.

Lines 1981–1996 apply that operation to the vector and tensor responses. The published scalar coefficient instead uses
$$
 c_S^{\rm local}=c_S^{\rm pinned}-\tfrac32(c_V^{\rm pinned}-c_V^{\rm eff}).
$$
The factor $3/2$ follows if the change consists solely of the local $|hk|^2$ term. A Schur complement can be nonlocal. That premise requires a check before counting the result as evidence for locality.

| Pair of $k$ values | $V/TT$ | Inferred $S/TT$ | Transverse $S/TT$ | Full slope / TT |
|:--|--:|--:|--:|--:|
| 0.08, 0.16 | 0.00638 | −0.4892 | 1.2746 | 2.6501 |
| 0.16, 0.32 | 0.00185 | −0.4973 | 1.2745 | 2.6366 |
| 0.24, 0.48 | 0.00098 | −0.4986 | 1.2749 | 2.6083 |

The middle row uses the original pair. For the transverse check I solved on $u\perp k$ with the pinned zero-mode subtraction. With all four directions the scalar intercept changes. I differenced the two phase-summed stationary values and divided by $2(721)\Delta k^2$, then by the extrapolated tensor coefficient. This last secant retains finite-$k$ error. Halving the first-derivative step changes the middle slope ratio by less than 0.00001.

These definitions answer different questions. Neither direct test produces the inferred local value. Both displacement blocks at $k=0.16$ are negative definite. Explain the allowed displacements, subtraction and stability, then demonstrate that the intended local action follows from elimination. See the [phase-resolved Hessian blocks](vertex_extended.json) and [sensitivity checks](response.json).

# 6C  /  The ultraviolet assumptions

## Pole scales and field content  ·  M112, M137–156, M176, D162

I integrated the stated two-loop gauge system using inverse couplings and a simultaneous solve for the two log intervals. With $\alpha_s(M_Z)=0.1179$, running three then eight doublets and fitting the meeting condition gives $M_5=3.8233\times10^5$ GeV, $M_U=4.4596\times10^{13}$ GeV and $1/\alpha_U=38.8821$. The one-loop hypercharge extrapolations with one doublet and the 3+5 threshold give margins of **21.95 and 16.60 decades** over the largest $1/a$. This checks YM161 lines 737–831. Specify $1/a$ since using $\pi/a$ reduces each by 0.497 decades.

Keep the global algebra separate from the dynamical gauge content. With the displayed weights the 12, 24 and 45 vector choices give $N=0,-48,-132$ respectively. YM161 line 872 and YM190 lines 932–934 recognize this issue. State which vectors actually propagate through the cutoff and why the rest are absent.

## The finite anomaly checks work within their setup

I computed the six-gamma traces by signed Clifford reduction and the two triangle sums at the specified external momenta on the $12^4$ free overlap grid. The single-Weyl divergences are 0.001820921 and 0.000432675. The assigned charge sums $(\sum Y^3,\sum Y)$ are $(0,0)$ on sixteen and $(-1,-2)$ on eight. This tests a **common** momentum kernel times these charges. Give separate evidence for the gauge measure and Ward identities in interacting backgrounds. See [ultraviolet.json](ultraviolet.json).

## Which equality comes from the input?

In YM192 lines 226 and 615 both ratios divide a computed moment by itself. They implement the equal-cutoff hypothesis. The cochain identities have independent content. The unmatched Wilson test shifts the coincident trace by 157% on the graph. In the paper's sensitivity estimate, decreasing $\Lambda_F^2/\Lambda_V^2$ by $N/48$, or 1.25–4.07%, would cancel the residual if other terms were held fixed. Prove the common physical normalization, or explicitly condition the sign on it.

## Reproduction depends on the numerical stack

Test 4A passes with SciPy 1.18.1. The absolute discrepancy at YM192 line 297 is $9.65\times10^{-14}$. With SciPy 1.13.1 and NumPy 2.0.2 I get $1.00528\times10^{-13}$, just above the $10^{-13}$ gate, or $6.05\times10^{-17}$ relative. The integer incidence product is exactly zero in both runs. The [older run](vertex.json) records the failed assertion and continues to 4B and 4C.

Lines 2162–2171 use the optimizer's returned point without checking success. In [the matching run](vertex_modern.json), TTE1 reported abnormal termination at iteration 17. V1 and TTT12 reported success. On the older stack the flags reversed. The two tensor objectives still agree to within $4\times10^{-13}$. Report the residual, gradient and termination status for each mode.


# 7  /  Pressure cancellation does not force a wall

## Reconstructing the original populations  ·  M180–184, D47–76

The six units modulo nine cycle as stated. The graph spectrum is $0,4,4,4,6,6$. From D69–73 the empty cell has
$$
 c_0=0.347061930,\qquad P_0=-0.041185790,\qquad
 E_0=c_0-P_0,\quad B_0=c_0+P_0.
$$
This gives $\sqrt{E_0/B_0}=1.126630894$. At the settled populations in `generator_settles_to_stasis.py` lines 205–233 the occupancy normalization includes **all six** slots. Put
$$
 t_4=\sqrt{4/8},\quad t_6=\sqrt{6/10},\quad
 \bar t=(3t_4+2t_6)/6,\quad n=-4P_0/\bar t.
$$
Then $n=0.269297172$ over six slots. Only $5n/6=0.224414310$ is in the triplet and doublet. D74 should identify the zero-mode share or quote the active total.

The full diagonal calculation gives $E=E_0-n\bar t/3=1/3$ and $B=B_0+n\bar t/6=1/3$. The pressure vanishes, the clock equals one, and
$$
 C_{\rm filled}=I_6/3,\qquad \det C_{\rm filled}=1/729.
$$
`stasis_return_restores_flat` in `TotalUnificationCapstone.lean` line 159 instead keeps $c_0$ fixed while cancelling $P_0$. That gives $c_0 I_6$ and the same clock. The two normalizations matter for a determinant claim.

## A direct counterexample to the inference

Let $u$ increase smoothly from zero to one across a finite interface. Take $C(u)=(1-u)C_{\rm empty}+uC_{\rm filled}$. Each nonzero vector has a positive quadratic form throughout this path. Thus both endpoints, the entire pressure change and the clock shift are compatible with **no singularity anywhere**. A dynamical equation could forbid the path. Neither endpoint condition does so. See [model.json](model.json).

To claim self-confinement, supply that equation, its physical boundary data, the singular limit of the actual covariance including mixed entries, and the exterior flux obtained by matching solutions. Imposing a reflecting link first can test waves in that geometry. It cannot prove the link is generated by filling the cell.


# 7A  /  A horizon can have full rank

## What the lapse argument assumes  ·  M182–191, D41, H23.26

T167, `edge_as_own_horizon.py` lines 66–92, takes $g_E=\mathrm{diag}(N^2,1,1,1)$, $s=s_0\sqrt{\det g_E}$ and $C=sH^{-1}$. The calculation gives $\det C=s_0^6 N^6$. It then identifies $N^2$ with the Schwarzschild lapse squared $f=1-2GM/r$. The static radial metric coefficient in areal radius is $1/f$. Keeping that coefficient changes $\det g_E$ from $f$ to one in a unit angular coframe. Using proper radial distance instead makes the static frame degenerate in the horizon limit.

## A signed solution in a regular frame

Use $dv=dt+dr/f$ and two unit angular forms. In [ingoing Eddington–Finkelstein coordinates](https://arxiv.org/pdf/gr-qc/9712019#page=191) the Schwarzschild geometry gives
$$
 g=\begin{pmatrix}-f&1\\1&0\end{pmatrix}\oplus I_2,\qquad
 g^{rr}=f,\qquad \det g=-1.
$$
The surface $r=2GM$ is null. The metric stays invertible. Write $\wedge^2 g$ for the matrix of two-by-two minors in the oriented two-form basis. Set
$$
 H_L=\wedge^2(g^{-1}),\qquad C_L=s_0\,\wedge^2 g,\qquad s_0>0 .
$$
Direct multiplication gives $H_LJH_L=-J$, $H_LC_LH_L=-JC_LJ$ and $H_LC_L=s_0I_6$. The positive-real-part condition holds. Yet
$$
 \det C_L=s_0^6(\det g)^3=-s_0^6,\qquad
 \mathrm{rank}\, C_L\big|_{f=0}=6 .
$$

I checked the identities symbolically in [selection.py](selection.py) and at unit scale in [Lean](BoundaryAudit.lean). This is a counterexample to **horizon plus signed algebraic law implies determinant zero**. It uses signed real-time moments and makes no assertion that the filled microscopic fields generate this particular $C_L$. A physical wall could impose additional constraints. Show rank loss for the actual source in a regular frame and derive the associated flux condition.

# 8  /  The three mass numbers use two models

## Make the conversions explicit  ·  M184–191, D76–85

In units $\hbar=c=1$ write $\mu_0=M_0 a=32|P_0|=1.317945272$, $\mu=M_{\rm ADM}a$, $R=\rho a$, and $a^2/G=\kappa N$ with $\kappa=2.595934038/4$ from YM156 lines 64–198. Here $N$ is the **stiffness**. The clock iteration uses a different variable. Then $x=GM_0/R=\mu_0/(\kappa N\rho)$ and at $2GM_{\rm ADM}=R$ one needs $N_*=2\mu/(\kappa\rho)$. Conversion to mass uses the unreduced Planck mass, $M_{\rm ADM}=\mu m_P/\sqrt{\kappa N_*}$.

| Assumed matching | $\rho$ | $x_*$ | $\mu$ | $N_*$ | Mass, µg |
|:--|--:|--:|--:|--:|--:|
| Uniform spatial cap | 1.24070 | 1.17810 | 0.55935 | 1.38936 | 12.821 |
| Equal-area shell | 1.38198 | 1 | 0.65897 | 1.46948 | 14.686 |
| Corner shell | 1.73205 | 1 | 0.65897 | 1.17247 | 16.442 |

These values reproduce the intended scales. **D80 incorrectly assigns $x=1$ and half the bare mass to all three.** For the cap $M_0/M_{\rm ADM}=3\pi/4$ and $x_*=3\pi/8$. The cap also changes the energy entering the subsequent merger model.

D51 uses $a,\sqrt3a,2a$. Define $\tilde r_t=r_t/(2a)$. Here the radii come from $(6/\pi)^{1/3}a$, $\sqrt{6/\pi}\,a$ and $\sqrt3a$. Only the corner coincides. The face-centre shell at $a$ would need $N_*=2.03078$, outside the stated interval. Explain the choice to skip edge midpoints at $\sqrt2a$. `ShellSteps.lean` lines 38–84 check the chosen points and steps. The $16^n$ clock factor in D61–64 enters the definition.

## Does the two-loop calculation select a seal?

I read all 168 stored T183 three-generation rows at $\xi=1/6$ across the choices of doublet count, couplings, window and Yukawa input. Their span is 0.602101 to 1.953701. The closest values to the three required stiffnesses are respectively 1.389291, 1.399720 and 1.125234. None equals its target within $10^{-10}$. This is a check on the sampled table, with no exclusion of a continuous interpolation. Define and independently select a physical setting or supply an evolution toward one.


# 8A  /  The stiffness band has gaps

## Rebuilding the count from the kernels  ·  T181–183

I recalculated the first-curvature coefficients, including the longitudinal tail and the three-vector contraction, and compared the count to the database after integration. At quadrature orders 64, 112 and 160 the largest absolute discrepancies across **840 conformal rows** were $7.3\times10^{-11}$, $2.0\times10^{-12}$ and $1.8\times10^{-12}$ or less. This checks the stated regulator and conventions. Physical regulator independence is a separate requirement.

![](stiffness_coverage.png)

**Three generations.** The top panel holds each of eight doublet counts, two coupling choices and three windows fixed while allowing $Y=\sum y^2$ to range continuously from zero to one. The resulting 48 segments cover **7.44% of the full endpoint span** by length. This fraction has no probability interpretation. The lower panel magnifies one group. Open circles show its original samples.

Only the cap is reached, for six doublets, equal couplings and window 4. There $N=1.392022174-0.002731203Y$, giving $Y\approx0.973956$. The nearest segments miss the area and corner targets by 0.06976 and 0.04724. **With the eight doublets advertised in D162, none of the three targets is reached.** The closest cap segment starts at 1.396989. This test extends only $Y$. Other couplings or windows could move the segments.

# 8B  /  Closing the loop with the mass calculation

## A consistency test  ·  M154, M188, D65, D162

The nine-mass calculation in section 4A already takes a **closed cap** as an input. YM191 lines 1208–1291 use that solution to fix $a=0.949565\,\ell_P$, the cell energy and the two threshold scales. Does the resulting gauge trajectory, inserted into the stated three-generation count, return the required $N=1.389362$?

I ran the trajectory back up from $M_U$ to the cell using a separate integrator. Its $g_3$ agrees with the character condition within $10^{-12}$. I get 0.666633, 0.541704 and 0.500302 for $g_1,g_2,g_3$. These differ from T183's cell row $(0.657,0.543,0.489)$. I used $g_Y^2=3g_1^2/5$ in the same count, with eight doublets.

| Window $w$ | Stiffness over $0\le Y\le1$ | $Y$ needed for the cap |
|--:|--:|--:|
| 2 | 0.63819–0.64231 | −181.47 |
| 4 | 1.15901–1.16174 | −83.34 |
| 8 | 1.61922–1.62016 | −243.99 |

Every required $Y$ is negative, whereas $Y$ is a sum of squared magnitudes. Varying the Yukawa input alone cannot restore the cap at these three windows. This is a conditional substitution. The gauge evolution includes eight colour triplets above $M_U$. A fully matched calculation must also specify their contribution to the gravity coefficients and thresholds.

## What would suffice numerically?

Allow the proper-time band $[w^{-2},1]$ to vary continuously. Reintegrating the coefficients gives a cap at **$w=5.603109$** for the reference $Y=0.3956^2$. At $Y=0$ and 1 I find roots at 5.601960 and 5.609255. Moving the quadrature order from 64 to 112 leaves absolute stiffness residuals below $10^{-12}$.

This demonstrates a fit of the regulator window to the desired closure. Predicting the mass would require selecting the window independently or showing that the physically matched answer does not depend on it. See [window.py](window.py) and [the numerical comparison](window.json).

# 9  /  A squared junction loses the branch

## The shell  ·  M188–191, D80

For a momentarily at-rest shell with a flat interior, outward interior normal and Schwarzschild exterior, retain the exterior orientation $\epsilon$ in the [signed junction condition](https://arxiv.org/pdf/gr-qc/9807042#page=8),
$$
 1-\epsilon\sqrt{1-2GM_{\rm ADM}/R}=x.
$$
Squaring gives the paper's $2x-x^2$. For the ordinary exterior $x\le1$. The positive-mass portion with $1<x<2$ needs the opposite orientation. For $x\ge2$ the squared formula yields nonpositive ADM mass. Of the 168 area-shell rows, **56, 80 and 32** fall in these three respective classes. Show the branches explicitly. At $N=4$ the equal-area shell gives 0.59978, the face-centre shell 0.75764. The quoted 0.63 bound depends on the radius convention.

Equality is a limiting compactness condition. A timelike shell at rest outside a horizon needs an equation of state and force balance. A static worldline at the horizon becomes null. Specify the limiting or null junction, surface stress, radial perturbation law and admissible exterior. An extremum of a graph obtained by varying $N$ has no such stability content. Section 9A gives a quantitative test.

## The cap and the plotting error  ·  main Figure 6

The uniform spatial cap has $2GM/R=\sin^2\chi$ and
$$
 \frac{2GM_0}{R}=\frac{3}{4}\frac{2\chi-\sin(2\chi)}{\sin\chi}.
$$
The right-hand side is the quantity called `m0_over_R_cap` in YM160 lines 75–98. Multiply the numerator in the plotted `N_cap` by **two**. The current peak is at 0.69468. At the independently drawn point $N=1.38936$, the plotted curve is at 0.79699. The corrected locus passes through the point.

The ordinary regular static isotropic fluid solution reaches its $8/9$ compactness limit at $N\simeq2.245$ before closure. See [Buchdahl](https://journals.aps.org/pr/abstract/10.1103/PhysRev.116.1027) and [an extension with additional surface physics](https://arxiv.org/abs/1501.03806). A time-symmetric spatial slice can still be studied. At the hemisphere its proper volume is $\pi^2 R^3=6\pi a^3$ under this radius choice. Calling it $8a^3$ uses the Euclidean volume convention. Explain how the same bare energy is transported between these geometries.


# 9A  /  What would hold a static shell up?

## A conditional stability test  ·  M191, D76–85

Consider the **ordinary timelike** shell in section 9 with flat interior, no mass flux and isotropic surface stress. Set $G=c=1$, $m=4\pi R^2\sigma$ for proper mass and $y=\sqrt{1-2M/R}=1-x$ at rest. The angular junction with radial motion gives
$$
 M=m\sqrt{1+\dot R^2}-\frac{m^2}{2R},\qquad
 m'=-8\pi R p .
$$
The second identity is surface conservation. Let $E(R)$ denote the first right-hand side at rest. Equilibrium $E'=0$ requires **positive surface pressure** $p/\sigma=(1-y)/(4y)$. This diverges as a ratio at closure. A vanishing bulk pressure does not supply this surface stress. The dominant energy condition $|p|\le\sigma$ already gives $y\ge1/5$.

A second derivative tests radial stability. Put $b=dp/d\sigma$ along a barotropic equation of state. The kinetic coefficient is positive, so a strict quadratic minimum needs
$$
 \frac{R^2 E''}{m}=(1+3y)\left[b-\frac{(1-y)(1+2y+3y^2)}{4y^2(1+3y)}\right]>0 .
$$
Causality $b\le1$ then requires $15y^3+3y^2-y-1>0$, so $y$ must exceed the positive root $0.395294962\ldots$ and **$2M/R<0.843742$**. I obtained this by differentiating the conserved mass. Compare [Idrissov, equations 19–21](https://arxiv.org/pdf/2610.17629#page=3). Since $x=N_*/N$, this tests the original rows directly.

| Shell | At rest | $\lvert p\rvert\le\sigma$ | Allow a causal stable slope | Required $N$ |
|:--|--:|--:|--:|--:|
| Area | 56 | 24 | **0** | $>2.43007$ |
| Corner | 80 | 56 | **12** | $>1.93892$ |

Each count starts with the same 168 rows. Area would need $b>2.949$ even at its least compact point. The 12 corner cases all use equal couplings, window 8 and five through eight doublets. Each permits a slope. No material law is established. YM156 line 144 tests $x<2$ under the label `valid_static`. That tests positive mass alone.

The calculation excludes this particular static completion near closure. It does not cover an actual null layer, a thick wall, added fields or a different interior. Any such resolution must supply its own junction and perturbation equations. See [derivation and tests](junction.py) and [all qualifying rows](junction.json).

# 9B  /  Which energy and which clock?

## The wall and the interior  ·  D74, T168(k)

`edge_as_own_horizon.py` lines 141–159 verify the exterior Komar identity and separately impose the flat integrated stress relation $3pV+2p_s A=0$. A curved source needs its gravitational balance equation. For example, give the static shell of section 9A a trace-free surface stress, $2p_s=\sigma$. It has $y=1/3$, $M/R=4/9$ and **nonzero mass**. The redshifted active mass $ym(1+2p_s/\sigma)=M$ agrees with the junction. This is a static counterexample to carrying that flat-space zero-mass argument into GR. It is radially unstable for any causal slope.

## The gap comparison  ·  M193, YM156 lines 262–312

The area-wall roots reproduce. I used [trigonometric forms of the radial equations](junction.py). The fermion uses a massless Dirac bag. The quadrupole uses a prescribed spherical Bessel equation.

| Mode | Assumed boundary or spectrum | Local $aE$ | Largest $E_\infty/M$ |
|:--|:--|--:|--:|
| Gauge | $\lambda=4$ | 1.762747 | 0.5313 |
| Dirac | $j_0(z)=j_1(z)$ | 1.478163 | 0.4455 |
| Quadrupole | $(zj_2(z))'=0$ | 2.800509 | 0.8441 |

The last column is a **test-field diagnostic** over the 56 ordinary area rows. In the [static matching](https://arxiv.org/pdf/2610.17629#page=2), interior proper time satisfies $d\tau=y\,dt_\infty$. Thus a mode with local energy $E$ has frequency in exterior time $yE$. In each row $Ma=\mu_0(1+y)/2$ and $y\le0.247850$. The same factor follows from $(\partial M/\partial m)_R=y$ at rest. Using the same clock reverses all three inequalities relative to the unredshifted comparison. The numbers compare fixed backgrounds. They do not compute a decay with backreaction or a mode on the null surface.

The [usual bag boundary](https://arxiv.org/pdf/hep-th/0512311#page=1) mixes chiralities because normal Clifford multiplication anticommutes with $\gamma_5$. Identify the partner or boundary law for a single Weyl field. The quadrupole root is 3.870239, correcting the 3.342094 in the script comments. A gravitational calculation also needs the metric perturbation constraints and matching conditions. The quoted interior gaps alone do not decide the exterior flux.

# 9C  /  What stays fixed when the geometry changes?

## Transporting the density to the cap  ·  M188–191, D80

At the hemisphere the spatial metric is $R^2(d\chi^2+\sin^2\chi\,d\Omega^2)$ and the areal radius is $R$. Proper volume is
$$
 4\pi R^3\int_0^{\pi/2}\sin^2\chi\,d\chi=\pi^2R^3 .
$$
For uniform proper density $u$, $M_0=u\pi^2R^3$ while $M=4\pi uR^3/3$. Their ratio is exactly $3\pi/4$. The input cell has density $u_0=\mu_0/(8a^4)$ in natural units. The paper preserves its bare energy and its Euclidean volume radius. It therefore reduces the proper density to $4/(3\pi)$ of the starting value.

| What is preserved | $R/a$ | $u/u_0$ | $N_*$ | Mass, µg |
|:--|--:|--:|--:|--:|
| Bare energy and volume radius | 1.24070 | 0.42441 | 1.38936 | 12.82 |
| Bare energy and proper volume | 0.93239 | 1 | 1.84878 | 11.11 |
| Initial density and volume radius | 1.24070 | 1 | 3.27361 | 19.68 |

The last two rows are sensitivity checks. They do not enlarge the paper's mass range. A dynamical account of how proper density, pressure and volume change would select which inputs can be preserved. A uniform spatial cap at one instant also needs an evolution law.

## The exponential is a substitution  ·  M194

YM156 lines 281–289 insert $S_E/\hbar=4\pi(M/m_P)^2$ and a Planck-time prefactor. I recover $2S_E/\hbar=11.4440$ for the area shell and 8.72094 for the cap. With $t_P=5.39125\times10^{-44}$ s the area estimate gives $5.032\times10^{-39}$ s. For 13.787 billion years the required logarithm with that prefactor is 140.2433.

This arithmetic is reproducible. To identify the exponent with a two-photon transition one needs a saddle connecting the specified states, a background subtraction, the factor convention and a fluctuation prefactor. Compare the [action difference in a gravitational decay calculation](https://arxiv.org/pdf/1808.02305#page=6). The program contains the mass substitution. It does not construct that transition. Treat the short lifetime as an illustration of sensitivity, without assigning a physical rate or inferring a unique cure. Section 10A tests the separate propagation model.

# 10  /  The cavity spectrum and the on-chip merger

## Which line lies where  ·  M193–195, D101

I enumerated oriented plaquettes, formed the integer curl matrix $F$, and computed characteristic polynomials of $F^\top F$ by exact integer recursion, including the nullspace. In lattice units $\omega=\operatorname{arccosh}(1+\lambda/2)$.

| Geometry | Links | Nullity | Lowest positive tone | Rest energy, shell |
|:--|--:|--:|--:|--:|
| Single | 6 | 1 | 1.762747 | 0.658973 |
| Two touching | 16 | 3 | 1.471607 | 1.317945 |
| Three, L | 26 | 5 | 1.391068 | 1.976918 |
| Three, straight | 26 | 5 | 1.391068 | 1.976918 |

The binary gap holds in the specified **closed Maxwell model**. The L has 21 positive modes and 17 distinct positive tones. The selected line is tenth distinct, thirteenth positive with multiplicity and eighteenth overall. Its $\lambda=5.373634774$ belongs to the stated quartic. Modulo two this becomes $x^4+x^3+1$, with no linear factor and nonzero remainder modulo $x^2+x+1$. This proves irreducibility over the rationals.

$3\mu=1.976917908$ lies **below** the chosen $1.978989226$ by 0.002071318, or 0.1047% of the tone. It does exceed the floor. Supply the extra energy and momentum balance for on-shell emission, or a linewidth and finite-time transition model. Escape to infinity is a separate observable.

## What was programmed  ·  YM157 lines 141–185, YM159 lines 260–279

The circuit selects three modes, explicitly including the nearest L tone, sets $g=(\omega^{(2)}_{\min}-2\mu)/\sqrt{48}=0.0221792$ and $T=\pi/(2g)=70.8231$, then takes three Strang steps. The nominal off gate uses $10^{-4}$. Independent exact transfer is 0.20%, 2.84%, 99.94% for the three settings. For the L, halving or doubling $T$ gives 50.69% or 4.24%. Changing only to the cap mass gives 4.09% in that fixed band. These are sensitivity checks. See [model.py](model.py).

A physical calculation still needs couplings, all allowed channels, the exterior and lifetime. Retain M194's explicit warning that the quoted unwalled exponent 11.44 falls far short of 140.24. Carry this warning into D85 and D140.


# 10A  /  Does the transverse wall fix the lifetime?

## The numerical test survives  ·  M194, M235, D85, D122

The later YM180 calculation is stronger than the unwalled estimate cited in M194. The distinction is the boundary condition. YM180 lines 306–404 start with conducting half-space modes. For distance $y$ from that wall the transverse coefficient $\eta_\perp$ vanishes linearly and the radial coefficient $\eta_r$ grows like $1/|y|$. The four isotropic angular moments are $2/3,2/3,2/15,4/15$. Their ratios give $\eta_\perp\eta_r\to\sqrt2$. Independent cubic lattice quadrature gives 1.14869993 before angular averaging.

The radial potential in lines 549–720 uses that **product**. At the equal-area radius $V_1(R)=2\sqrt2/R^2=1.48096$ exceeds $\omega^2=0.10856$. A finite barrier extends over a diverging optical distance. I solved the scattering equation with flux matching in $u=\operatorname{asinh}(y/\epsilon)$ and recovered all 19 two-photon exponents within 0.00005. The table gives threshold widths for the assumed exponent target 140.2433.

| Imposed transverse zero | $\epsilon/R$ with isotropic product | With cubic product only changed |
|:--|--:|--:|
| Linear | $1.1901\times10^{-9}$ | $9.1971\times10^{-11}$ |
| Quadratic | 0.06981 | 0.06320 |

See [wall.py](wall.py) and [wall.json](wall.json). The final column is a one-input sensitivity check. The quadratic model keeps the product finite as the transverse coefficient vanishes faster. It therefore also requires a stronger radial divergence. Tangency of compactness with respect to a shell parameter does not derive that spatial profile.

## The Lean theorem uses the other limit

The definition in `TotalUnificationCapstone.lean` lines 258–278 uses a barrier with $\eta_\perp/\eta_r$ and assumes **small** $\eta_r$. Under the numerical wall convention this ratio goes to zero. The formal inequality is valid under its hypotheses. It cannot certify that propagation calculation without a derivation relating the variables. See section 25A.

YM180's standing-pair pinch also uses a transverse density $2E_0=0.77650$ in a real-time ansatz. The stasis pressure return $-4P_0=0.16474$ uses another state. Derive the intervening profile, width and all-channel decay law. YM180 lines 1009–1021 mark survival proved and reverse the numerical inequality between 1.9769 and 1.9790. Preserve the open status in M194.

# 11  /  What happens at six decibels?

## What the program actually does  ·  M206, D103

YM209 lines 985–1025 and 1138–1217 prepare fixed measurement circuits. For each setting the host expands the saved histogram, shuffles with a pseudorandom generator, divides 8,192 outcomes into 64 chunks of 128 and updates a classical matrix calculation. The previous clock never controls the next circuit. There is no acquisition order in these histograms.

I recomputed the projected inverse and a separate spectral reduction. They agree to $2.0\times10^{-12}$ relative error on the checked inputs. The seeded reconstruction matches **all 384** archived clocks to their four-decimal precision.

| Reported input, dB | Seeded clock at 64 | First above 16 | Pooled-input clock at 64 |
|---:|---:|---:|---:|
| −2.17 | 1.098 | — | 1.105 |
| 0.00 | 1.196 | — | 1.235 |
| +2.24 | 1.452 | — | 1.486 |
| +4.08 | 2.001 | — | 2.025 |
| +6.87 | 486.14 | 25 | 1,004.03 |
| +7.03 | 1,251.23 | 22 | 2,219.81 |

Across 1,000 reshuffles the same two settings pass the cutoff every time. Their central 95% crossing ranges are steps 18–26 and 16–23. Their final-clock ranges are 454–678 and 1,106–1,618. These are variation with ordering of the same shots. See [clock.json](clock.json). Section 11A separates order from batch membership.

## A stronger, exact claim is available

For **constant** positive $s=\exp(2r)$ the actual update converges from every positive start for $s<4$. For $s\ge4$ it grows without bound. There is one fixed point below threshold, escaping to infinity at $10\log_{10}4=6.020599913$ dB. The [appendix](THRESHOLD.md) and [Lean proof](ClockAudit.lean) use different convergence arguments.

At 6.00 dB the orbit crosses 16 at step 363 and still converges to 18.516. At exactly $s=4$ it reaches only 9.140 after 64 steps and eventually diverges. The finite cutoff can err in both directions. The diagonal determinant remains positive, even asymptotically. T167 instead approaches a vanishing clock with a different normalization. Explain any physical identification before calling this a horizon.


# 11A  /  What survives every batch ordering?

## The split is guaranteed for the fixed groups of 128

Keep each seeded batch intact. For one setting, independently permute the 64 position moments $X$, momentum moments $P$ and their two vacuum references $Z,Q$. Even if the four lists are paired arbitrarily, the four lower settings remain below **1.420, 1.645, 2.164 and 4.071** respectively throughout. The two higher settings must cross 16. The first crossing lies within steps 9–55 and 8–51 respectively. Their final clocks exceed 158.86 and 436.50. These are guaranteed bounds, with no claim of optimality.

## Derivation from the original update

Put $U=N^2$, $s=\sqrt{PZ/(XQ)}$, $a=(1+s)/5$. In the appendix notation $(1+s)q<d$ and $d+1<(1+s)(q+1)$. The first inequality bounds $B/N$ above by $1/(6aU)$. The second, using $1/d+1/(d+2)>2/(d+1)$, bounds it below by $1/[6a(U+1/2)]$. Since $\lambda\ge4$, $E-N/6<B$. Thus
$$
 aU<U_{\rm next}<a(U+1/2)+1.
$$
The lower product after $t$ steps exceeds or equals $[(1+g_t)/5]^t$ by convexity of $\phi(x)=\log[(1+e^x)/5]$, where $g_t$ is the geometric mean of the $s$ inputs. A lower bound uses the smallest $t$ entries of $P,Z$ and the largest $t$ of $X,Q$.

For the upper bound, $U_t+1/2$ is below $3/2$ times the sum of all suffix products of $a$, including the empty product. Maximize each by aligning the four factors in $s$ from largest to smallest, putting the largest last in time. Indeed, the sum of the $k$ largest $\log s$ in any suffix cannot exceed the sum of the four lists' respective $k$ largest log contributions. This bounds sums of $(\log s-c)_+$ for every $c$, hence sums of the increasing convex $\phi$ by integration against its second derivative. [Integer bounds](batch_order.py) use exact calibration, eight disjoint eigenvalue sign brackets and outward rounding. See [results](batch_order.json).

## The grouping itself matters

Repartitioning the shots changes the question. Sort the vacuum outcomes by $(3i+2j,8j+i)$ for low and high three-bit indices $i,j$. Use ascending order for $X,Q$ and descending for $P,Z$. The same two vacuum histograms give $U_2<118$ and $U_3>426$. This deliberately constructed crossing tests identifiability. It says nothing about how probable such grouping is under a random shuffle.

# 12  /  What the archive contains

## A job-by-job reconciliation  ·  M201, M237, D91, D104

The [job ledger](jobs.csv) has one row per distinct job ID with run, device, block count, shot count, storage format, source path and SHA-256. I matched IDs to each run in part one of `EXPERIMENTS.md`, used its device names where metadata were absent and recounted individual records or histogram bins. Run 7 has six pieces. A second representation of run 11 is excluded from the total.

| Device | Shots |
|:--|--:|
| IBM Fez | 3,758,080 |
| IBM Kingston | 393,216 |
| IBM Marrakesh | 155,648 |
| **23 runs · 28 jobs** | **4,306,944** |

The printed 2,447,360 is 1,859,584 short. It can be obtained by adding run 6 and runs 8–23. Run 1 could replace run 6 in this sum. The intended subset is unclear. The [25 December recount](../../python_algos/sedenion_sm/README.md) already notes this discrepancy. Only runs 1, 2 and 8 in the audited selection retain individual shot rows. The others store counts. Replace “raw bitstrings” with the exact formats.

YM158 lines 483–683 directly cover five jobs totaling 985,088 shots, with portions relying on stored summaries or lengths. Later scripts cover additional experiments. A full archive claim requires a table from every job to a checker that recomputes the claimed observable from the corresponding outcomes. An intact hash and a correct shot total test different properties.

The six companion items cite **six distinct jobs**, totaling 1,181,696 shots across their full workloads. Some items share a job and one item uses two. Hardware reuse, calibration and overlapping data prevent a claim of six statistically independent tests. YM175 has 32 circuits of 3,072 shots, giving **98,304**. Correct the 57,344 in D104. A job total also includes unrelated settings.

## How to report every measured percentage

State the input state, ideal target, basis, success event, total shots, acceptance predicate, accepted shots, target count and uncertainty. Report raw event rates and separately any subtraction, normalization, clipping, control, postselection or fitted statistic. Ideal numerical precision and device precision need different columns. All uncertainty estimates below are conditional on the available records. Shot resampling omits calibration drift and device-to-device effects.


# 13  /  Transfer, reflection and the reported tones

## Three-cell counts  ·  M206–212, D95–101

The archive supports a large transfer contrast even when all shots are counted. In the conditional calculation, the program keeps valid single-excitation outcomes before classifying the three target modes.

| Input | Hits | Kept | Total | Hits / kept | Hits / total |
|:--|--:|--:|--:|--:|--:|
| Single | 179 | 4,502 | 6,144 | 3.98% | 2.91% |
| Binary | 247 | 4,185 | 6,144 | 5.90% | 4.02% |
| L-triad | 4,069 | 4,170 | 6,144 | 97.58% | 66.23% |

The all-shot ratio is $4069/247=16.47$. Of the 4,069 L hits, 3,942 are in the chosen high mode. The three lowered-energy controls are useful checks on detuning in this truncated Hamiltonian. Report matched controls, the coupling and transfer time in the figure. No outside detector or open channel enters this readout.

## White-hole profile  ·  M208, D99

At $t=15r_s$ the horizon-bin count is **630 / 3,278 kept** or 19.22%. Relative to all 8,192 outcomes this is 7.69%. Only 37.8–41.9% of shots survive across the six times. Distinguish the conditional interior fraction from leakage into discarded sectors. The quoted tolerance of 0.04 concerns probability bins. The centroid at the first quoted time is 7.91 against 8.18, a discrepancy of 0.27 sites.

## Dispersion  ·  M206, D103

| Component | Ideal | Direct estimate | Relative error |
|:--|--:|--:|--:|
| Uniform | 0 | 0.000651 | — |
| Triplet | 1.762747 | 1.706896 | −3.17% |
| Doublet | 2.063437 | 1.799330 | −12.80% |

The point estimates are ordered. The uncorrected nonzero-mode survival counts are 565 and 523 out of 8,192 each, separated by only 1.32 independent-shot standard errors. Include the second error, a joint uncertainty for the calibrated comparison and the alternative interferometric estimator. See [hardware.json](hardware.json).


# 14  /  Does the radiation follow a thermal law?

## Reproducing the graph  ·  M206–212, D100

YM159 lines 295–308 and 510–544 keep 11,334 of 24,576 signal shots, 11,012 of 24,576 twin shots and 2,570 of 6,144 flat-control shots. The plot subtracts individually normalized populations, clips, retains values above 0.0008 and regresses their logarithms on energy. Four retained points leave two residual degrees of freedom.

| Energy | Signal | Twin | Difference |
|---:|---:|---:|---:|
| 0.07481 | 0.129169 | 0.006992 | 0.122177 |
| 0.21888 | 0.067231 | 0.006538 | 0.060693 |
| 0.34887 | 0.011911 | 0.003723 | 0.008188 |
| 0.46115 | 0.006617 | 0.003996 | 0.002622 |

The reported $T=0.095915$ and $R^2=0.96017$ reproduce. Without subtraction $T=0.121297$ and $R^2=0.95778$. The lower 0.47849 belongs to a different control sample. It is not the fit of a competing model to these same counts.

The inserted $r_s=1.0154$ gives $T_H=0.078371$ in the code. Explain how that radius follows from the selected cell in the same units. The fitted slope implies a temperature 22.4% higher, about 2.4 quoted standard errors. In 10,000 multinomial resamples the standard deviation is 0.00740, with a central interval 0.08049–0.10939. Only 9,702 draws retained four points. Omitting one bin at a time gives 0.07673–0.10234.

## A count-level check

I fitted the two conditional multinomials jointly, with four unknown background probabilities, a residual category and signal excess $A e^{-E/T}$. The free fit gives $T=0.12554$, deviance 107.75 on 2 residual degrees of freedom. Fixing $T_H$ gives 319.32 on 3. Dropping one twirl per arm in all 64 combinations leaves free-fit deviances of 83.9–108.4.

That simple excess model misses the counts by much more than shot noise. Additional noise, transfer functions or mode weights should be specified and tested against held-out settings. This diagnostic tests the estimator and its assumptions. It cannot reject a gravitational theory from a chip experiment. See [contrast.json](contrast.json).


# 15  /  Storage, readout and the Bell witness

## Use the matched background  ·  M221, D102

The T83 computation in YM158 lines 538–550 sums two marginal occupations. A `11` on those sites contributes two. This metric can exceed one. “Held 99.83%” looks like a survival probability. The matched measures differ.

| Input | Sum of means | Any target | Only excitation is in target |
|:--|--:|--:|--:|
| One-hop ordinary | 0.5569 | 51.83% | 37.84% |
| One-hop antisymmetric | 0.9983 | 93.41% | 76.05% |
| Two-hop ordinary | 0.9639 | 90.11% | 66.72% |
| Two-hop antisymmetric | 0.9775 | 89.31% | 64.94% |

The printed 55.69% comparison is the **one-hop** ordinary result. At two hops the ordinary exclusive rate is slightly higher. Use state fidelity or a coherent process test before claiming storage of an arbitrary input.

## Word and single-bit acceptance  ·  M222, D104

Each row starts with 4,096 shots. The rightmost column counts the designated outcome with rejected shots contributing zero. An erasure-aware decoder should report a separate error and erasure rate.

| Setting | Target | Kept | Target / kept | Target / all |
|:--|--:|--:|--:|--:|
| Bit 0, mirror | 3,572 | 3,710 | 96.28% | 87.21% |
| Bit 1, mirror | 3,566 | 3,696 | 96.48% | 87.06% |
| Bit 0, no mirror | 1,021 | 1,982 | 51.51% | 24.93% |
| Bit 1, no mirror | 1,034 | 1,983 | 52.14% | 25.24% |
| Word 1011, mirror | 2,179 | 2,637 | 82.63% | 53.20% |
| Word 1011, no mirror | 15 | 224 | 6.70% | 0.37% |

The all-shot CHSH contrasts survive. I get $S=2.37598\pm0.02511$ for bit 1, 2.31836 for bit 0 and −0.01025 for the available bit-0 control. This tests final correlations. The pre-reflection $6\times10^{-16}$ trace norm is an ideal-state computation. Trace distance usually includes a half. An empirical privacy claim needs a separate pre-reflection measurement and uncertainty. See YM210 lines 525–585 and 641–681.


# 16  /  Noise calibration and the omitted bins

## Reconstructing the 104-qubit test  ·  M220, M228

The 896 CZ figure is a gate count. Report scheduled depth separately. From the calibration correlations I inferred the logical 112-edge graph. I then reconstructed its coloring, the designated angles and the signed contributions for each target. The ideal sums agreed with independent local statevector calculations to $10^{-15}$. The 15 published bin medians reproduce within 0.005 percentage point. See [mitigation.py](mitigation.py) and YM153 lines 414–578.

From 224 edge and target combinations, the sign-strength cut removes 107 and the branch selection removes 13. The remaining 104 observables share shot records. The figure emphasizes the middle 21. The following are median absolute relative errors in percent. Lower is better.

| Region | Count | Raw | Readout | Linear | ZNE | Boost |
|:--|--:|--:|--:|--:|--:|--:|
| Limb | 78 | 57.15 | 55.83 | 48.90 | **40.74** | 41.32 |
| Middle | 21 | 52.68 | 50.83 | 37.42 | 34.30 | **27.19** |
| Far | 5 | 22.47 | 18.03 | 11.56 | 11.26 | **10.60** |
| All retained | 104 | 53.89 | 50.17 | 42.01 | **35.91** | 37.76 |

The middle-bin point estimate favors the boost. Over the pooled retained set the ordering reverses. YM153 lines 535–539 implement “Euclidean” as division by the readout factor and “linear” as scalar rescaling. Neither performs a separate Euclidean matrix solve. Report the target, calibration, sample and classical costs.

## A simpler algebraic baseline

With $A=P+Q$ the sum of the magnitudes of positive and negative **ideal** contributions and $D_\pm$ their modeled attenuations, the implemented boost on the retained data reduces to
$$
 \widehat{z}=\frac{2z_{\rm raw}-A(D_+-D_-)}{D_++D_-}.
$$
Direct affine inversion differs by at most $1.12\times10^{-16}$. This equivalence holds where the floor on the geometric mean is inactive. The algorithm uses the ideal path decomposition, fixed 0.65/0.35 weights, ridge 0.15, clipping and selection thresholds. Disclose those choices and distinguish fixed settings from fitted settings. Use blinded targets and a matched affine baseline to test generalization. These data cannot identify a unique physical decoherence law.


# 16A  /  How stable is the processor ranking?

## Paired shot resampling  ·  YM153, M220

The 21 middle observables **all come from target A**. So do all 78 limb observables. Target B contributes the five far observables. The middle and far bins therefore differ in both the assigned regime and the circuit. A single target does not demonstrate transfer to fresh circuits.

![](paired_medians.png)

Dots give measured differences. Bars give the central 95% of **5,000 paired bootstrap differences**. For each circuit I drew 4,096 complete bit strings with replacement, rebuilt readout and twin calibration, fitted the attenuation again, and applied each calibration replica to both targets. I held the inferred graph, angles and design fixed. The selected set stayed unchanged in every draw. See [resample.json](resample.json).

In the middle group, boost had the lower median in 65.8% of draws. The difference ranged from −17.73 to +14.13 percentage points in the central 95%. The boost won on **10 of the 21 individual comparisons**. The median of paired differences was +1.85 points. A difference of medians and a median of paired differences answer distinct questions.

Across all retained pairs the boost won 47 of 104. Before the final branch cut, the two median errors were 40.29% and 36.88% across 117 pairs. Neither point ranking is robust to the shot variability seen here. Repeated jobs with a fixed decision rule and new target angles would measure variation across devices, runs and circuits that this conditional resampling omits.

# 17  /  Timing and the other circuit witnesses

## The battery has two experiments  ·  M222, M228

T202 gives 8/8 correct sample maxima. Its message resampling score was about 90.3% against a declared 95% requirement. Messages 010 and 101 also fall short of three standard errors against their closest competitors. Preserve both the outcome and the missed criterion.

The later timing data use 150 histograms at 3,072 shots each. YM159 lines 409–445 and 599–670 prepare states calculated for six times near each predicted peak, with calibration shared across the settings. Even the window centres alone give ratios 0.8703 and 1.0000. Exact curves give 0.8711 and 1.0000.

The reconstructed ratios are 0.84115 and 1.05626. With 10,000 resamples, 9,992 give four in-window peaks. Resampling the shared vacuum as well as the signals raises the standard deviation of their difference from 0.0569 to 0.1075. The central 95% range for the difference is **0.0765–0.3701**. Retain the direction of the contrast and qualify the stated $4.12\sigma$. These are inferred times on the simulated trajectory. No end-to-end wall-clock advantage has been timed. See [timing.json](timing.json).

## Define the norm and normalization  ·  M204–205, M221, D104

- The tear witness reproduces, including the 15.38% to 85.68% swing and 47.68% after lifting. The octonion value 0.116 and the sedenion 1.860 use different processing. Section 17C compares the two correction methods. The reported hypercharge ratio is capped at 1.080. Give raw and corrected columns.
- The maximum across the force diagonals is 0.03375 in absolute units. For the topological contrast the ratio is $90.84\times$ using only diagonal changes, $32.05\times$ using the largest matrix entry and $27.73\times$ using Frobenius norms. The two empirical input swings have Frobenius norms 2.107 and 1.091. Specify the “equal norm” calibration. See [contrast.py](contrast.py).
- The six-drain mean 0.55919 reproduces. Keeping within-shot covariance gives SE 0.00398, or 14.88 SE above 0.5 and 21.48 against the separate cooling mean 0.43875. Specify which null gives 16.1. Section 17D derives a bound with explicit input assumptions.


# 17A  /  Parallel buses and the memory claim

## What “eight parallel” means  ·  M221

The 64-bit joint histograms retain the correlations between buses. I split each shot into eight segments and scored a bus as correct when its last site was the sole excited site in the segment. The published value averages each segment's conditional rate, $P(\mathrm{target}\mid\mathrm{one\ excitation})$. The average over all shots and the simultaneous outcome answer different questions.

| Setting | Mean conditional | Mean exclusive, all shots | All eight correct |
|:--|--:|--:|--:|
| Squeezed | 95.28% | 74.64% | 811 / 8,192 |
| Flat | 32.37% | 25.00% | 0 / 8,192 |
| Oversqueezed | 0.87% | 0.67% | 0 / 8,192 |
| Broken reciprocity | 0.44% | 0.33% | 0 / 8,192 |

In the squeezed arm all eight segments simultaneously contain exactly one excitation in 1,170 shots. The joint target rate is 69.32% among these, or **9.90% of all shots**. The direction of the comparison remains strong. Give all three estimands and avoid multiplying averages to infer the joint rate.

The two-layer 15-qubit target is 2,925 / 3,340 accepted shots, or 87.57% before the original rounding convention. The exclusive rate is 35.71% of 8,192. The Ramsey contrast is 85.18% after requiring the other 14 wires to be zero, versus 41.64% on the unconditional last-wire marginal. See YM167 lines 369–415 and 685–713, and [circuits.json](circuits.json).

## Two positive equatorial inputs are insufficient  ·  M223

YM208 lines 282–405 prepares $+X$ and $+Y$. It applies a coherent $R_x(2\arcsin\sqrt{0.35})$ per epoch and folds 256 windings into a phase angle. The readout undoes the known phase. The reported three-epoch rates reproduce as 82.84% active, 37.22% passive and 49.11% late.

A channel ignoring its input and always emitting the state with Bloch vector $(1,1,0)/\sqrt2$ scores **85.36%** on these two tests. This counterexample concerns the sufficiency of the score. It makes no claim that the apparatus implements such a channel. Test antipodal states and the poles or entanglement fidelity against a reference. Give physical duration and stochastic-noise controls before interpreting the rotations as long-term storage.

# 17B  /  Gates, phase estimation and transducers

## Matched phase estimates  ·  M205

YM207 lines 311–374 and 528–545 compare a readout-corrected two-outcome estimator with an uncorrected marginal. I computed both ways for both arms at $K=32$.

| Visibility from both quadratures | Proposed | Compiler control |
|:--|--:|--:|
| Raw central-wire marginal | 29.23% | 1.05% |
| Raw within 000 and 010 | 58.22% | 10.74% |
| Corrected within 000 and 010 | 60.02% | 12.75% |
| Mean raw acceptance for those outcomes | 51.42% | 16.00% |

The advantage survives matching. Compare gate counts for each quadrature. The sine circuit adds operations.

The other track inserts $K\omega$ as an angle at fixed gate count, with $13/439$ encoded in the second phase. The reported 0.348067724 at 4,096 and 0.029616679 at 16,384 reproduce. Resampling all histograms including shared calibration 10,000 times gives a 95% interval of 0.34805734–0.34807790 for the first number. Only 5.19% of draws land within one part per million of the programmed value. “Six digits” measures the observed residual. The $-39.05$ control statistic uses the reference variance for both terms. The controls change programmed phase cancellation. They do not test a physical zero neutrino angle. See [phase.json](phase.json).

## Other headline rates  ·  M221–223

- **YM172 / YM174.** The signed ring correlators give +1.2917 and −1.6003. The $XX+YY$ contrast is 0.9779 raw and 1.0216 after readout correction. The four separately sampled stroke currents give 0.2715, 0.5273, 0.8887 and 1.0996, up 305.04%. Current per measured population rises 288.63%. Give a transduction calibration before inferring physical inductance or acceleration.
- **YM200.** The hit input is prepared as $U_X^\dagger v_0$ and the alternate as $U_X^\dagger v_1$. Receiver 91.06% and certification 93.68% give 86.84% joint. The alternate receiver scores 93.92%, with flag and both ports correct in 82.62%. A frame-rate claim requires end-to-end timing on unknown inputs.
- **YM201.** Basis-corner success is 96.36% versus 93.30%. The three-CZ involution has a relative sign on one basis state. Specify cancellation conditions when used coherently. See [circuits.py](circuits.py).

# 17C  /  Two devices, two corrections

## The apparent match depends on the estimator  ·  M204

I recounted the two eight-wire Bell circuits from individual Marrakesh shot rows, cross-checked the histograms and merged the four twirls per setting on Fez. Each signal and control has $N=8,192$ shots. Write $X=16\sum_j c_j(c_j-1)/(N(N-1))$ for the signal's collision statistic, $Y$ for the control and $u=1/16$. The ideal value of $-\log_2 X$ for the specified state is 2.023646 bits.

| Calculation | Marrakesh | Fez |
|:--|--:|--:|
| CZ count, signal / control | 71 / 71 | 59 / 57 |
| $X$ | 0.09658 | 0.13622 |
| $Y$ | 0.21454 | 0.50651 |
| Unadjusted bits | 3.372 | 2.876 |
| Subtract the uniform floor | **1.875** ± 0.057 | 2.197 ± 0.042 |
| Attenuate per CZ | 1.151 ± 0.035 | **1.860** ± 0.036 |

The bold diagonal is the published comparison. The last two rows apply $-\log_2$ to the respective estimates
$$
 u+(1-u)\frac{X-u}{Y-u},\qquad X/Y^{\,n_{\rm CZ,signal}/n_{\rm CZ,control}}.
$$

Uncertainties are empirical standard deviations over 10,000 shot resamples within setting and twirl. The difference under the first procedure is 0.322 ± 0.071 bits. Neither uncertainty includes a calibration model error.

## Test the shape before correcting the moment

Marrakesh rounds the phase polynomial to a Clifford control. YM154 lines 397–412 build a separate control with two cancelling rounds of CZ gates. The signal histograms track the ideal pattern, with centred cosines 0.928 and 0.980. Still, a mixture of ideal and uniform noise predicts equal probability for all 15 ideal-zero signal outcomes. On Marrakesh their counts range from 4 to 70, totaling 323. None of 10,000 conditional uniform draws had as large a Pearson statistic. On Fez the corresponding count was 14 of 10,000.

Keep the signal–control contrast. The comparison needs a shared, validated calibration rule. See `run2_independent_check.py` lines 31–84, YM153 lines 955–962 and [the recalculation](magic.json).

# 17D  /  When does the 50% bound hold?

## An exact calculation for the two islands  ·  M221, D104

YM175 lines 146–201 build two disconnected copies of a 13-qubit circuit. In each copy four Hadamards prepare **coherent** pumps, each half occupied. Three drains start empty. The $Y_3Z_p$ phase gates commute with the pump number. Later two-site hops conserve the combined pump and drain number.

For control eigenvalue $+1$, the phases cancel and the pumps enter the compression as $|++++\rangle$. For $-1$ they enter as $|+-+-\rangle$. Conditional on either value, each of the first three compression gates mixes donor and target single-excitation amplitudes as
$$
 (a,b)\mapsto (a-b,a+b)/\sqrt2.
$$
The three full swaps then put $15/8$ or $9/8$ expected excitations into the drains. The last two hops preserve their sum. Tracing over the control gives
$$
 \bar n_{\rm drain}=\frac12+\frac{\langle Y_3\rangle}{8}
$$
at full scale. Simulating the control separately reproduced **all six ideal settings** including the reduced-scale test. Preparing four plus states directly also gives 62.5% at full scale.

## Same initial occupations, different bounds

Completely dephase the pumps. For a number-preserving unitary on the seven sites, the sector with $k$ excitations has input rank $\binom4k$ with all nonzero weights $1/16$. The drain-number eigenvalue $j$ has multiplicity $\binom3j\binom4{k-j}$. Summing the largest $\binom4k$ eigenvalues in each sector gives 0, 3, 9, 9, 3. Thus the mean cannot exceed $24/(16\cdot3)=1/2$. The implemented full-scale circuit attains this with dephased pumps.

With four plus states each occupied sector has rank one and weight $\binom4k/16$. Sending that vector into the highest available drain-number subspace gives a possible mean of **$31/48$**. A universal half-occupation bound would omit the supplied coherence.

The six measured counts range from 1,643 to 1,839 of 3,072 each. The raw pump-plus-drain sum is $4.204\pm0.028$ versus the ideal 4. Keep the significant population contrast. Report the conservation test, phase resource and losses separately. See [pumps.json](pumps.json).

# 18  /  Abundance and the sky comparison

## The cancellation and the two anchors  ·  M191, M235, D83–85, D117–121

Substituting $M_{\rm ADM}=R/(2G)$ and $R=\rho a$ gives
$$
 f=\frac{2}{\pi\rho}\frac{\Omega_c}{\Omega_\Lambda}\Lambda a^2 .
$$
D83 and `StasisHorizonAndCavity.lean` line 106 agree. **M191 drops $1/\rho$.** Explicit $G$ cancels after imposing closure. The length still scales with $\sqrt G$ at fixed stiffness, and $\Omega_c$ already enters the result. This rearranges the required filling fraction. A prediction of the abundance requires a formation and survival mechanism.

With the assumed species bookkeeping, $R_{\rm eq}=1/5$ implies $q=\omega_c/\omega_b=2.75+bN_{\rm eff}$ with $b=0.85165244$. At 3.044 one gets **5.34243**, differing from $16/3$ by 0.00910. The two exact anchors intersect at $N_{\rm eff}=3.03332$. At 3.044 the trace ratio requires $R_{\rm eq}=0.200287$. A close numerical match is worth reporting with its residual. `TotalUnificationCapstone.lean` line 619 assumes the ratio. YM199 lines 1251–1274 explicitly leaves the UV-to-IR yield problem open.

## The two plotted ordinates are constructed  ·  companion Figure 3

YM164 lines 277–288 takes the reported $N_{\rm eff}$ values 2.92 and 2.81 and sets their vertical coordinates to **5.2368 and 5.1431 using the hypothesis**. The horizontal errors come from [ACT DR6 with other data, P-ACT-LB DR2](https://orca.cardiff.ac.uk/id/eprint/177192/1/Post-print.pdf#page=89) and the [combined CMB analysis](https://arxiv.org/pdf/2603.22391#page=2). Neither plotted height independently tests the line. Draw vertical marginal bands or joint posterior contours. Distinguish the fixed-species Planck slice.

For a genuine residual $q-2.75-bN_{\rm eff}$ one needs
$$
 \sigma_q^2+b^2\sigma_N^2-2b\,\operatorname{Cov}(q,N_{\rm eff}).
$$
The factor 0.717% is only $b(0.045)/5.34243$. The [63,000-sensor LAT](https://news.stanford.edu/stories/2026/11/simons-observatory-cosmos-studies) is operational. The [0.045 value is a forecast](https://arxiv.org/pdf/2503.00636#page=13). T169 gives 1.80 at zero correlation, 1.67 with one common forecast and 2.74 for the ratio-fixed comparison. T169 marks the line as undecided and the forecast test as failed.


# 19  /  What the distance fit tests

## Reproduction  ·  M235, D121

The [independent implementation](observations.py) uses the 13 distances in seven redshift bins with the quoted pairwise correlations from [DESI DR2, Table IV](https://harvest.aps.org/v2/journals/articles/10.1103/tr6y-kpc6/fulltext#page=15), plus a compressed [Planck constraint](https://arxiv.org/pdf/1807.06209#page=14) on $\Omega_m h^3$ of $0.09633\pm0.00029$. I used a flat background, the stated neutrino correction, numerical distance quadrature, whitening and two-parameter least squares.

| Inputs and fitted quantities | $\chi^2$ | Degrees of freedom |
|:--|--:|--:|
| YM204, fixed $16/3$, fit $\Omega_m,h$ | 10.6305 | 12 |
| Same, ratio from the 3.044 line | 10.6457 | 12 |
| Literal Aubourg sound-horizon fit | 10.6254 | 12 |
| BAO alone, free overall scale and $\Omega_m$ | 10.5517 | 11 |
| T79 matter fraction fixed, fit only $h$ | 37.4363 | 13 |

The published optimum is real. I find $\Omega_m=0.299265$ and $H_0=68.533$ km s$^{-1}$ Mpc$^{-1}$. The prior contributes only 0.000087 to the optimum. Describe it as seven BAO bins plus one compressed CMB constraint. The [Aubourg approximation, equation 16](https://arxiv.org/pdf/1411.1074#page=5) uses cold matter plus baryons. YM204 lines 49–72 and 395–432 use total matter in that factor and a fiducial renormalization of 0.1303%. The numerical difference in the fit is small.

## Joint consistency is a different test

When the project's T79 value $\Omega_m=0.3163254108$ is imposed and $h$ is fixed from the central compressed relation, the same objective gives 37.6174. Profiling $h$ hardly changes this. This sensitivity test applies **if T79 is taken as an independent requirement**. If T79 is exploratory, label it accordingly. Do not attach the free fit to a theory that fixes both numbers.

The small change between the first two rows shows little discrimination between the proposed anchors. This compressed calculation cannot replace a joint CMB posterior, test dependence on all background assumptions, or exclude a time-varying dark-energy model.


# 20  /  Detection figures use an earlier mass

## Recompute all rates from a single choice  ·  M191, D109–122

The old 17.533 µg benchmark in `dark_matter_detection_rates.py` lines 9, 294–310, 336–346 and 428–470 reproduces the quoted flux, impulse, recoil and rock drag. Using the new mass range changes every one. Below I retain the same assumptions, with all local dark matter in cells, density 0.3–0.4 GeV per cubic centimetre and mean speed 356 km/s.

| Mass, µg | Flux per m² per year | Impulse in $10^{-25}$ N s | Xe recoil in $10^{-22}$ eV | Drag in $10^{-23}$ eV/m |
|--:|--:|--:|--:|--:|
| 12.821 | 0.469–0.625 | 4.81 | 1.99 | 4.23 |
| 14.686 | 0.409–0.545 | 5.51 | 2.61 | 5.55 |
| 16.442 | 0.365–0.487 | 6.16 | 3.27 | 6.95 |
| 17.533, earlier | 0.343–0.457 | 6.57 | 3.72 | 7.90 |

The revised interval is **1.60–2.74 years per square metre** for the same swept-area convention. The impulse is $2GMm/(bv)$ at $b=1$ cm and $m=1$ g. The time $b/v=28.09$ ns survives. Xe uses a separate $b=1$ fm and $v=100$ km/s illustration. Drag assumes density 2,700 kg/m³ and a Coulomb logarithm of $\ln(10^{15})$. These are conditional estimates. The Xe value is no universal upper bound without minimum speed and impact-parameter assumptions. See [model.json](model.json).

## The SNR curves disagree with the labels

YM164 lines 302–320 draws a function $A/\sqrt{1+10^{(d_0-d)/5}}$. At $d=d_0$ the amplitude is $A/\sqrt2$. The curves therefore give **0.205 at 79.7 dB** and **10.61 at 94.6 dB**. The values 0.29 and 15 are asymptotes. Section 20A recomputes both by mass. Sections 20B and 20D check the outstanding calibration discrepancy analytically.

A gravity-only interaction is an assumption. A closed-cell gap alone supplies no upper bound on exterior decay, annihilation, elastic scattering or three-body event rates. Quantify those channels before treating the list of observational nulls as successful tests.


# 20A  /  Recomputing the response

## Two different statistics  ·  D113–122

I reconstructed the seeded T171 sample in the plane normal to each track. Of 1,899 proposed lines, 1,200 cross the 5 m cube. I summed the contributions of all $100^3$ sensors per track, both with the source's 700 logarithmic distance bins and directly in the thermal limit. The flux-weighted tracks have a sample mean speed of 410.6 km/s. The field mean is 356.1 km/s. See [calculation](detector.py) and [results](detector.json).

The first array uses the [single-axis impulse](https://arxiv.org/pdf/2503.11645#page=3) and [Qin et al. noise law](https://arxiv.org/pdf/2503.11645#page=6) as implemented locally. T171 lines 430–454 define the onset of the floor as the point where the tenth percentile reaches 90% of its limit, then print the **limiting** value next to it. This onset is **79.722 dB** for every mass since all signals scale with $M$.

| Mass, µg | Array at 79.7 | Array limit | Gas at 94.6 | Gas limit |
|--:|--:|--:|--:|--:|
| 12.821 | 0.189 | 0.210 | 7.97 | 11.23 |
| 14.686 | 0.216 | 0.240 | 9.13 | 12.86 |
| 15.000 | 0.221 | 0.246 | 9.32 | 13.14 |
| 16.442 | 0.242 | 0.269 | 10.22 | 14.40 |
| 17.533 | 0.258 | 0.287 | 10.89 | 15.35 |

Array values are binned tenth percentiles. Direct thermal values are 0.27% higher. At the caption mass no sampled track reaches 10 even in this limit. The maximum is 2.10. The two printed values, 0.29 and 15, are rounded **limits for the earlier mass**.

The gas estimate uses [Carney et al. equation 7](https://arxiv.org/pdf/1903.00492#page=4) at **one speed**, 356.1 km/s. T171 lines 458–470 compare two variances. Adding both gives $S=S_\infty/\sqrt{1+10^{(94.569-d)/5}}$ under the adopted [reduction convention](https://arxiv.org/pdf/2512.10124#page=26), $\xi=10^{d/10}$. At equality one gets $S_\infty/\sqrt2$. The 15 µg example reaches 10 at **95.27 dB** with these assumptions. A 90% track claim would require a separate distribution.

# 20B  /  A bound independent of the track sample

## Why the calibration warning matters  ·  T171(s)

The [earlier record](../../DARK_MATTER_EXPERIMENTS_20261216.md) lines 134–151 flags a factor of about 28 between the Planck-mass result and the sensitivity suggested by [Qin et al. Figure 5](https://arxiv.org/pdf/2503.11645#page=8). I recover a tenth percentile of 0.356 against the target 10. Under the **local** assumptions even perfect removal of quantum noise cannot give 90% success. This can be checked without simulation.

Let $M$ pass at speed $v$, let $m=0.6$ kg and $R=0.023316$ m describe one sensor, and take $\Gamma=4mk_BT\gamma=6.246\times10^{-36}$ N² s. Write $b_i$ for transverse distance and $u_i$ for the cosine of the impact direction with the fixed readout axis. For $n=10^6$ sensors the continuous thermal formula is
$$
 S^2=\sum_i\frac{K u_i^2}{v\max(b_i,R)^3},
 \qquad K=(GMm)^2/\Gamma .
$$
Isotropic incident lines, uniform in area and conditioned on crossing the cube, normalize by mean projected area $A=3L^2/2=37.5$ m². Flux weighting independently gives $\mathbb E(1/v)=1/\bar v$, where $\bar v$ is the field mean. Extend each nonnegative integral from the projected cube to the whole plane. Rotational symmetry gives $\langle u^2\rangle=1/3$, and $2\pi\int_0^\infty b\,db/\max(b,R)^3=3\pi/R$. Hence
$$
 \Pr(S\ge10)\le\mathbb E(S^2)/100\le \frac{n\pi K}{100AR\bar v}.
$$
This is **1.23%** at Planck mass and **0.426–0.701%** over the three closures. The sampled Planck mean square is 1.241 with estimated standard error 0.035, within 0.41 standard errors of the population upper bound 1.227.

## Removing the radius cutoff

Even for point sensors put $x_i=Ku_i^2/(100vb_i^3)$. Then $1_{\sum x_i\ge1}\le\sum_i\min(1,x_i)$. Integrating $\min(1,d^3/b^3)$ over the plane gives $3\pi d^2$. With $d^3=Ku^2/(100v)$, $\langle |u|^{4/3}\rangle=3/7$ and $\mathbb E_{\rm field}v^{1/3}\le\bar v^{1/3}$, the bound becomes
$$
 \Pr(S\ge10)\le\frac{9\pi n}{7A}\left(\frac{K}{100\bar v}\right)^{2/3}.
$$
This is **24.43%** at Planck mass. A change to the radius cutoff alone cannot reconcile the results. Section 20D tests the further explanations suggested in T171(s).

# 20C  /  A comparison with explicit assumptions

![](sky_and_noise.png)

[Planck 2018](https://arxiv.org/pdf/1807.06209#page=16) supplies the central ratio $0.1200/0.02237$ at [fixed species content](https://arxiv.org/pdf/1807.06209#page=49). It is a slice through a different fit. The upper bars use the two marginal errors in section 18. The shaded forecast is centred at 3.044 **by assumption**.

Below, the curves use the caption mass of 15 µg. Their shaded ranges cover the three conditional closures. Each marker follows its own rule from section 20A. Both are model calculations. The horizontal line at 10 marks the detection criterion. A point above that line for one speed cannot establish a population efficiency.

# 20D  /  Can the sensor assumptions explain the gap?

## Give the detector more information  ·  D122, T171(s)

Give every sensor all three force components, the exact trajectory and the entire Newtonian waveform, with independent white thermal noise of impulse variance $\Gamma\tau$ per axis. Remove quantum noise. By Cauchy–Schwarz the best squared signal-to-noise ratio from linear filtering is $\sum_i\int |F_i|^2dt/\Gamma$. For each direction take impacts uniform over the projected cube. Its area is at least $L^2$. Extending each integral to the full plane and using $dz=v\,dt$ gives
$$
 \Pr(S\ge10)\le\frac{n\,\mathbb E(1/v)}{100 L^2\Gamma}
                       \int_{\mathbb R^3}|F(r)|^2\,d^3r .
$$
For a solid sphere, $|F|=GMm\,r/\max(r,R)^3$. In units of $\pi(GMm)^2/R$ the integral is $24/5$, including **tracks through the sensor**. For any shape of the same mass with density bounded by the lead value, the factor is at most 6. Write $U=\int\rho(y)/|r-y|\,d^3y$ and $F=GM\nabla U$. Integration by parts gives $\int|\nabla U|^2=4\pi\int\rho U$. Filling the nearest volume first gives $U\le3m/(2R)$ everywhere.

## Upper bounds at Planck mass

| Speed distribution | Solid sphere | Density bound | Point at 80 dB |
|:-------------------------------|----------:|----------:|----------:|
| Local with flux weighting | 8.84% | 11.05% | 22.14% |
| Local without flux weighting | 10.86% | 13.57% | 29.50% |
| Maxwell, component width 168 km/s | 14.92% | 18.65% | 44.23% |
| Maxwell, RMS speed 168 km/s | 25.84% | 32.30% | 76.05% |

The bounds are rounded up. The Maxwell rows test two readings of [the stated speed scale](https://arxiv.org/pdf/2512.10124#page=14), $238/\sqrt2$ km/s. The two extended-sensor models use no quantum noise. At this spacing the largest nonoverlapping lead sphere weighs 762 g. Using it throughout the signal and noise formulas increases the 600 g bound by 17.30%, since $K/R$ scales as $m^{2/3}$.

For point sensors take the transverse impulse and [Qin’s noise law](https://arxiv.org/pdf/2503.11645#page=6) at $\xi=10^8$. By the arithmetic–geometric mean and $\tau\ge 2b/v$,
$$
 \frac{S_i^2}{100}\le\min\left(\frac{a^2}{b^2},\frac{r^3}{b^3}\right),\qquad
 a^2=\frac{(GMm)^2\xi}{200v^2\sqrt{m\hbar\Gamma}},\qquad r^3=\frac{K}{100v}.
$$
The integral, capped pointwise at one, is $3\pi\min(a,r)^2[1+2\max(0,\log(r/a))]$. I multiplied by $n/L^2$, capped at one and averaged over speed.

These bounds exclude 90% in the cases shown. The discrepancy calls for an independent calibration of units and track sampling. These [calculations](sensor_bounds.py) cannot determine how another team's figure was generated. See [bounds by mass](sensor_bounds.json).

# 21  /  The evidence score and the record of failures

## The arithmetic can be reproduced  ·  D178–194

Running `information_ledger.py` and independently recomputing the contributions from the archived tables in [ledger.py](ledger.py) both give **104.27–135.80** net bits under its menus, priors and two choices of cost. These values can be reported as descriptive scores. Remove the conversion to odds of $10^{31}$–$10^{41}$ and the claim of fully paid search.

- Tier 1's 27.82 also includes $\log_2(8/6)=0.415$ for the generation test. The two quoted parts alone sum to about 27.40. Switching the charge range to $[-2,2]$ moves the total to 33.48. The candidate set presupposes a representation menu, a dimension, charge quantization and a range.
- Tier 3 starts at 17 observables. Combining tiers removes $b/s$, $s/d$, $|V_{us}|$ and $\sin^2\theta_{12}$ for overlap, leaving **13**. Shared masses, calibration inputs and model choices can correlate the rest. Some gains use log-space distance and others linear distance.
- A single unpenalized gain is clamped at zero. If it were a log likelihood ratio for normalized distributions on common support, its exponential base two would be at least one everywhere and strictly larger on a set of positive null probability. Its null expectation would exceed one, contradicting normalization. Data-dependent window widths and global menu costs supply no demonstrated normalization. An actual two-part code needs a decodable specification and verified code lengths.

Define the joint sampling law or use held-out log scores against a declared reference model. Apply identical penalties and validation to unsuccessful branches. A record of checks is useful even without a Bayes factor.

## Distinguish mixed from wholly failed tests

I counted the **status column** of 161 numbered items in `UNIFICATION_CHECKLIST.md`. The initial marks give 111 DONE, 6 FOUND, 14 OPEN, 1 NOT TRIED, **26 FAILED, 1 EXCLUDED and 2 mixed**. B20.47 and B20.48 each have successful and failed parts. The following column compares other work. Treating both mixed rows as failed gives 29, but that rule would also need to address B20.55, whose opening DONE coexists with a failed subtest.

The gating table has 15 entries including G16, the paper release. G15 is marked DONE with a negative answer. Use separate fields for completion and outcome, and name the 14 scientific gates if G16 is excluded.

# 21A  /  Which version of the model was scored?

## Cross-check of the saved records  ·  T167, T172

I enumerated the representation multisets and solved the charge constraints with a separate count of the two singlet charges. The 147 multisets leave 14 after the two listed anomaly tests. The $13^6$ charge assignments leave 197. I then used the archived HN63, HN70, HN73 and HN75 outputs, retained the tier overlap rule, and recomputed both menu costs. The numbers below give the [individual sums](ledger.json) to two decimals.

| Prior span | Tier 1 | Net Tier 2 | Retained Tier 3 before costs | Net A | Net B |
|:--|--:|--:|--:|--:|--:|
| 4 decades | 27.82 | 31.64 | 91.86 | 118.61 | 104.27 |
| 10 decades | 27.82 | 35.61 | 105.08 | 135.80 | 121.46 |

**An earlier gravitational model still earns points.** Lines 113–135 of `information_ledger.py` count T167 at $N=4$ with the entire bare mass and $R=a$. Integrating the lattice Green function gives $r_s/a=1.015392$, worth 4.665 bits at a cost of 4. The revised binding calculation explicitly abandons this as a closure argument. Removing that entry and its cost gives 103.61–135.13. That sensitivity is small. The change of model is important.

## Registration happened at different stages

The local `realization_lean_log.md` places the T172 declaration at 28814 before the recorded execution at 28856. Lines 28852–54 explicitly disclose prior rough knowledge of the gross score and menu cost, and the missing correlated likelihood. Lines 20812–25 document changes to candidate branches, orderings, formulas and tolerances in the inputs to this calculation. T172 does charge several of these searches.

Distinguish writing a rule before running the scoring program from predicting data before seeing it. Preserve the candid disclosures in the manuscript. Keep an immutable version of the selection rule, observables, analysis code and untouched sample for any prospective test.

# 22  /  Comparison tables and tests that could decide

## Apply the same standard to each row  ·  D127–174

Use separate columns for formal proof, physical prediction with fixed inputs, finite simulation on a device and observation of a natural phenomenon.

For loop gravity, replace “None of note” with [photonic simulations of spin networks](https://www.nature.com/articles/s41534-023-00702-y) and [NMR quantum-geometry experiments](https://www.nature.com/articles/s42005-019-0218-5). For detector searches include [transmon-based axion sensing](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.15.021031). These experiments do not establish particle detection.

For “zero knobs” disclose inputs and post hoc choices, including the radius, matching class, formation law, stiffness, mode truncation, coupling, dwell time and detector model.

## Turn the eight proposed falsifiers into tests  ·  M235

- **Gravity and the wall.** Fix one parameter set independently. Require one stable solution to yield the exterior metric, branch, $G$, mass, stress balance and lifetime bound.
- **Matter.** Specify the proton decay channel and lifetime, weak charges of any excluded family, Higgs masses and couplings, and matching scale and tolerance for light mass ratios.
- **Cosmology.** Select one anchor, include theory error and correlations, and freeze the likelihood before the next data release. Distinguish the full abundance from a subpopulation.
- **Device.** Preselect modes, widths, times and controls from an independent Hamiltonian. Predict unseen settings. Give all-shot and retained rates, variation across jobs and a classical baseline.

## A repair for the open box bound  ·  M235, YM206

The [original recursion](../../python_algos/door1_horizon/ym206_pure_math_ym_box_step_and_tail_contraction.py) at lines 829–852 has a positive fixed point **0.014675263…**, or 60.11 times $2^{-12}$. Use 0.014675 as a sufficient bound. Rounding up to 0.01468 permits inputs where that upper estimate exceeds the input.

The printed number works with a sharper estimate. For nonnegative spectral weights $p_i$ put $u=\sum p_i$, $v=\sum p_i^2$, $w=\sum p_i^4$. Then
$$
 2(v^2-w)=4\sum_{i<j}p_i^2p_j^2\le4\left(\sum_{i<j}p_i p_j\right)^2=(u^2-v)^2.
$$
For successive log costs $a=\log(u^2/v)$ and $b=\log(v^2/w)$ this gives $e^{-b}\ge1-(e^a-1)^2/2$. Let $\psi(a)=-\log[1-(e^a-1)^2/2]$. Start at $t_0=x=\Delta_b(N)$ and repeat $t_{j+1}=2t_j+\psi(t_j)$ four times. Side exchange gives $\Delta_b(2N)\le F(x)=t_4-16x$.

The new positive fixed point is **0.014692268…**. At $x=0.01468$ the ratio $F(x)/x$ falls from 1.000367 to 0.999052. The starting SU(3) integral remains open. Five plaquette comparisons for sides 4 and 8 through coupling 5.2 cannot enclose the required box costs through 5.5. See the [derivation](BOX.md), [brackets](box.json) and section 25A.


# 23  /  All eight main figures

The manuscripts use all 12 PDFs in `figures` exactly once between them. I inspected the artwork and page placements and regenerated all 12 graphics in isolation. The first five come from `paper_figures_sphere_doubling.py`. The other three here come from YM160. See the [file comparisons](publication.json).

**1  ·  [Sphere tears](../figures/sphere_tears.pdf)  ·  M59.** Keep the squared ordinate and put “imaginary parts” in the definition of $\delta$. The generator tests 900 cases, then picks the nearest sample to 12 requested values. The first three picks repeat one sample around 0.269. The 36 markers give 30 distinct locations. Choose distinct quantiles or disclose the selection. The plot shows representative eigenvalues, so put the 4–8–4 multiplicities beside it.

**2  ·  [One in eight](../figures/one_in_eight.pdf)  ·  M77.** Both examples reproduce, with 70 sampled products per lift and 1,120 markers in total. Explain horizontal jitter and distinguish these two illustrations from the proof for every plane. Give the two index triples in the caption.

**3  ·  [Sign table](../figures/sign_table.pdf)  ·  M105.** The embedded matrix reproduces. Add the signs at $q=0$ and distinguish a nested algebra from a physical field representation. “Whole” may suggest norm closure, already lost at sixteen.

**4  ·  [Left and right](../figures/left_and_right.pdf)  ·  M127.** All four embedded arrays reproduce. Mark the identity row and state which entries pick up the minus sign in the last block. Distinguish this $16\times16$ excerpt from the operator identity on each full block.

**5  ·  [Which counts attract](../figures/which_counts_attract.pdf)  ·  M151.** The line is the one-loop coefficient. Show the zero at three and, separately, the two-loop scan at three. Label the choice of the first viable rung.

**6  ·  [Self-binding](../figures/stasis_horizon_xi_sixth.pdf)  ·  M188.** Redraw the orange locus with twice its present horizontal coordinate. Split the blue curve by exterior orientation and label the assumed stress model. See section 9.

**7  ·  [Merger and radiation](../figures/three_cell_ignition_fez.pdf)  ·  M212.** Label the kept population and add all-shot rates. State the subtraction, log fit, errors and first-bin anchoring of the dashed slope. Use “simulated transfer” in place of a claim of escaped photons.

**8  ·  [Circuit benchmarks](../figures/tech_tree_fez.pdf)  ·  M228.** Show the three mitigation bins, sample sizes and pooled result. Give storage occupations and timing ratios separate axes. The open circle at 1.000 is the ideal reference. Add the measured unturned 1.056 and uncertainty.


# 24  /  Companion figures and production checks

**1  ·  [Cube geometry](../figures/cube_three_spheres_cell.pdf)  ·  D58.** The central 4 and 5 are projected poles. A planar equatorial section excludes those vertices. A projected cube corner has radius $\sqrt2a$ in the drawing. The orange marker at $\sqrt3a$ shows the 3D distance, outside the drawn square. Call this a schematic projection or add a 3D inset. Label the two panels' differing radius definitions and the two mass laws. The shaded scan includes values that do not give closure.

**2  ·  [Four experiments](../figures/dark_cell_four_proofs_fez.pdf)  ·  D95.** State conditioning at each time, the radiation subtraction, the merger band choice and the storage statistic. Replace the two-hop background by its matched measure. Use a title that describes the implemented tests. Make errors, discarded fractions and the zero-coupling control visible.

**3  ·  [Sky and impulse](../figures/simons_observatory_and_impulse.pdf)  ·  D113.** This is the highest-priority companion redraw. Remove inferred ACT heights from a panel presented as data. Show the joint likelihood if available, otherwise draw vertical bands. Give the forecast an assumed centre. Identify the first marker as 90% of a limiting percentile and the second as variance equality. Section 20C shows an alternative at the caption mass.

**4  ·  [Ledger](../figures/hypothesis_network_ledger.pdf)  ·  D184.** YM164 lines 346–380 hard-code the tally. Regenerate from the row marks. Split failures, exclusions and unasked items, identify the 13 surviving Tier 3 terms, and remove the conversion to likelihood odds.

## PDF and source consistency

- Three isolated pdfLaTeX passes for each source gave identical layout text and identical rendered pixels on all 14 main and 11 companion pages at 108 dpi. These are render comparisons. They do not assert byte identity.
- All figure words matched. Main 6–8 and companion 1–4 matched pixel for pixel. For main 1–5 canvas extents differed by up to two pixels. The tested data paths and marker coordinates matched relative to the plot frames. All five embedded sign arrays matched exactly.
- No unresolved references or overfull boxes appeared. Review shifted marginal notes on main pages 5 and 7, two altered float placements and the companion bookmark warnings. Add PDF titles. Keep the headings on main page 1 and companion pages 1 and 7 with their opening paragraphs.
- Main pages 12–13 split the long satirical footnote across technical material. Moving it to an endnote would keep the final argument together. Enlarge the dense tables on companion pages 8–9. Add a proper bibliography and a public, versioned map from experimental labels to source and data.


# 25  /  What the formal verification covers

## Counting statements  ·  M181, M237, D47–53, D162

The local closure of `Realization.lean` contains **121 project modules**. The YM194 line rule counts 1,286 source theorems and lemmas. It skips **25 declarations** beginning with `@[simp]` on the same line, including `xorIdx_val` in `Generation/Boxes.lean` line 54. I matched all **1,311** headings to distinct compiled names in their defining modules. After excluding comments and strings I found no `sorry`, `admit`, `native_decide` or local `axiom` tokens.

**All 121 rebuilt** with Lean 4.29.0-rc8 and the existing Mathlib dependencies. The fresh and installed inventories agree. The [build record](lean_checks.json) lists 74 warnings, including 40 unused simplification arguments and nine deprecations.

| Counting rule | Result |
|:--|--:|
| All theorem constants by defining module | 2,632 |
| Of these, under the Realization name root | 2,589 |
| After the additional YM194 name filter | **1,636** |
| Filtered names with explicit theorem or lemma headings | 1,307 |

The namespace test drops 32 private names and 11 under `TwinFresh`. The second filter drops 953 more. The surviving 329 names without such headings include 128 numbered simplification helpers and 120 numbered equation entries. Four explicit headings fall outside the filter. See the [name inventory](lean_inventory.tsv). The union of axiom dependencies across all theorem constants is `propext`, `Quot.sound` and `Classical.choice`. I found no custom axiom.

All 13 theorems in `NineOctahedron` are axiom-free. The adjacent citation refers to `k1_stasis_tones_4_and_6` in `StasisHorizonAndCavity`, which uses `propext`. Keep the zero-axiom claim attached to the 13 alone.

## Map each margin note to the exact conclusion

The 77 printed Lean labels comprise 72 occurrences of 64 distinct named declarations, two module labels and three pieces of shorthand. The 64 resolve to 63 theorems and one record definition, `seeleyDeWittOneLoop` at line 287 of `ConformalCurvatureDerivation.lean`. Cite the supporting coefficient proofs as well. Replace `k2` and the two `LEAN` placeholders with exact names.

In `StasisHorizonAndCavity.lean` lines 61–106 compactness and abundance are conditional arithmetic. Lines 211–275 establish integer matrix identities, traces and polynomial sign checks. The binary statement includes the integer comparison $9>8$. The L calculation also checks a nonzero cofactor product and brackets a root. The full mode enumeration, conversion to $\omega$, energy comparison, coupling choices and escape rate are separate claims. In particular an annihilating polynomial alone supplies a set of possible roots.

List the assumptions for local covariance, Lorentzian reality, singular matching, formation and lifetime. Section 25A checks several of these implications independently.


# 25A  /  Independent proofs for this review

All **41 public results** passed against the fresh build. They are separate from the project counts in section 25. The [runner](review_proofs.py) records the Lean version, input digests and [axiom dependencies](review_proofs.json) for each result. Here are the physical and numerical assumptions that stay outside those proofs.

## Reality  ·  [FrameAudit.lean](FrameAudit.lean)

`no_real` at line 117 uses the actual `WickInv` and `Jwedge`. A real source with nonzero centered cubic cannot give a real continued covariance by the indicated congruence. The proof allows any invertible complex matrix scaling the pairing by a **nonzero real** number before the Wick step. It allows arbitrary multiples of the pairing at input and output.

`integer_certificate` carries the nonzero conclusion from a scaled integer matrix to the underlying real matrix. The [binary data check](frame_test.py) supplies the integers. Its cubic uses $6CJ-\operatorname{tr}(CJ)I$, so its unscaled trace is $216I_3(C)$ in section 5B. Lean does not read the chain files.

## Matching  ·  [BoundaryAudit.lean](BoundaryAudit.lean)

| Lines | Checked with the project definitions | Premise or limitation |
|:------|:---------------------------|:-------------------------|
| 27–81 | Continuous positive filling, unit clock and determinant $1/729$ at the endpoint | The two population shifts come from the settling model. No dynamics for the interface. |
| 88–129 | Signed balance and a null normal with full rank | The regular metric is specified, with $s_0=1$. |
| 132–169 | Ordinary sign, $2M/R\le24/25$ under the stress bound, and $2M/R<0.843742$ with a causal stable slope | Section 9A supplies the equilibrium equation and second variation. |
| 172–188 | The reciprocal product can stay $\sqrt2$ while the ratio potential tends to zero | Uses the numerical wall’s radial convention. |

## Clock  ·  [ClockAudit.lean](ClockAudit.lean)

Lines 23–35 start at the spectral reduction in the appendix with $x=N^2$, $e=6E/N$ and $b=6B/N$. The proof uses strict contraction of each nonzero distance in $\log x$ and compactness of a bounded orbit there. For $s<4$ the fixed point lies between $s^2/64$ and $(s+7)/(4-s)$ in $x$. It satisfies $(4-s)(x+1)>3$, which already forces escape as $s$ approaches four.

`clock_below`, `clock_above` and `along_orbit` check convergence, divergence and the positive limiting diagonal determinant. These results assume a constant positive input. The [comparison with the full projected inverse](clock.py) and the varying-input shot analysis are numerical checks.

## Box doubling  ·  [BoxAudit.lean](BoxAudit.lean)

Lines 42–190 prove the spectral inequality for summable weights and the printed endpoint using rational bounds. Given the positive transfer traces and side-exchange inequalities of section 22, $0\le x=\Delta(N)\le0.01468$ gives
$$
 e^{\Delta(2N)}-1\le0.014790644\left[(e^x-1)/0.014796\right]^2.
$$
This proves strict contraction for $x>0$. The [numerical brackets](box.py) are separate.


# 26  /  Evidence and reproduction

[Reading copy](Reading_Copy.pdf)  ·  [Revision checklist](Revision_Checklist.pdf)  ·  [Reproduction](README.md)  ·  [Hashes](manifest.json)  ·  [Checks](verify.py)

## Local sources

The [75 reading notes](notes.tsv) use the submitted TeX line numbers. YM numbers usually pair a program under `door1_horizon` with a result under `ym_closure_20261213`. For example, compare the [YM155 calculation](../../python_algos/door1_horizon/ym155_hc_no_reactionless_emdrive_conservation_proof.py) and [saved values](../../ym_closure_20261213/ym155_hc_no_reactionless_emdrive_conservation_proof_results.json). See the [T-series index](../../python_algos/sedenion_sm/README.md) and the [job ledger](jobs.csv) for local archive paths.

| Sections | Recalculations and comparisons |
|:--------------|:-------------------------------------------------|
| 2–4A | [Products and frames](structure.py) · [Lifts and codes](planes.py) · [Spin](spin.py) · [Mass ratios and oscillation inputs](flavour.py) |
| 5–6C | [Moments](selection.py) · [Frames](frame_test.py) · [Transport](transport.py) · [Conservation](balance.py) · [Cutoff and anomaly](ultraviolet.py) · [Vertex replay](vertex.py) · [Schur analysis](response.py) |
| 7–10A | [Stasis and modes](model.py) · [Static matching](junction.py) · [Curvature coefficients](stiffness.py) · [Coupling substitution](window.py) · [Scattering](wall.py) |
| 11–15 | [Clock](clock.py) · [Ordering](batch_order.py) · [Job ledger](jobs.csv) · [Counts](hardware.py) · [Control contrasts and spectral fit](contrast.py) |
| 16–17D | [Mitigation](mitigation.py) · [Paired resampling](resample.py) · [Timing](timing.py) · [Circuits](circuits.py) · [Phase](phase.py) · [Bell moments](magic.py) · [Brightness](pumps.py) |
| 18–22 | [Distance fit and mass running](observations.py) · [Rates](model.json) · [Tracks](detector.py) · [Evidence ledger](ledger.py) · [Box bound](BOX.md) · [Original checklist](../../UNIFICATION_CHECKLIST.md) |
| 23–24 | [Manuscript and graphics comparison](publication.py) · [File results](publication.json) · [Diagnostic graphics](diagnostics.py) |
| 25 | [Isolated build](lean_recheck.py) · [Environment query](inspect.lean) · [Module results](lean_checks.json) · [Types of the cited declarations](lean_references.csv) |

Most Python checks have a neighboring JSON result of the same name. Named models, coordinate choices, data cuts and controls in this audit apply to these versions. Fresh derivations and altered sensitivity tests are distinguished from replays of the supplied code.

## Scope

The formal audit concerns the imported project and the stated Lean toolchain. The [run record](runs.json) gives the 121 module timings, inspection hashes and replay counts. The numerical checks concern specific cutoffs, circuits and local records. The linked public sources support individual comparisons. The review is selective on the wider research program. No hardware was contacted, and none of the original publication or experiment files was changed.
