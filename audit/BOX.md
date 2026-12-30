# The rounded box bound at M235

**Conclusion.** The bound in [YM206](../../python_algos/door1_horizon/ym206_pure_math_ym_box_step_and_tail_contraction.py) contracts up to a positive fixed point near 0.014675263. Rounding that value to 0.01468 *inside a strict inequality* enlarges the allowed set. A safe printed sufficient condition using the cited argument is 0.014675. A stronger trace estimate below covers 0.01468, including equality at the upper endpoint.

The estimates concern an implication at a fixed coupling. The required small initial value for the physical SU(3) boxes is **still an input**. The following calculation supplies neither a uniform estimate on the requested coupling interval nor a continuum limit.

## A sharper spectral inequality

Use the positive transfer-trace hypothesis of YM206 lines 18–32. Fix all perpendicular lengths and a starting side length $s$. Let $p_i=\lambda_i^s\ge0$ with finite sums $u=\sum p_i$, $v=\sum p_i^2$ and $w=\sum p_i^4$, and suppose $v,w>0$. Put
$$
 a=2\log Z(s)-\log Z(2s),\qquad b=2\log Z(2s)-\log Z(4s).
$$
Thus $e^a=u^2/v$, $e^b=v^2/w$ and $a,b\ge0$. For every finite list,
$$
 2(v^2-w)=4\sum_{i<j} p_i^2p_j^2
 \le 4\left(\sum_{i<j}p_i p_j\right)^2=(u^2-v)^2.
$$
Take limits over finite subsets to obtain the countable version. Equality holds when at most two weights are positive. Divide by $2v^2$. For $0\le a<\log(1+\sqrt2)$ the result is
$$
 e^{-b}\ge 1-\tfrac12(e^a-1)^2,\qquad
 b\le\psi(a)=-\log\left(1-\tfrac12(e^a-1)^2\right).
$$
This keeps the fourth moment of the same spectrum. The older upper bound in YM206 lines 829–851 is
$$
 \phi(a)=2\log\frac{2}{1+\sqrt{1-(e^a-1)^2}}.
$$
Where both apply, $e^{-\psi}-e^{-\phi}=(1-\sqrt{1-(e^a-1)^2})^2/4\ge0$. The improvement is strict for $a>0$.

## Which four costs are combined?

Let $L$ denote the log partition function on the indicated periodic box. Write
$$
 C(s;r)=2L(s,r)-L(2s,r)
$$
for one side with perpendicular lengths $r$. We use the permutation symmetry of $L$ and the nonnegative transfer costs on each such box. Superscripts in the following length tuples denote repetitions. With $\Delta(N)=16 L(N,N,N,N)-L(2N,2N,2N,2N)$ set
$$
 c_j(N)=C(N;(2N)^{[j]},N^{[3-j]}),\quad
 a_j=C(N;(4N)^{[j]},(2N)^{[3-j]}),\quad b_j=c_j(2N),\quad j=0,1,2,3 .
$$
Telescoping gives $\Delta(N)=8c_0(N)+4c_1(N)+2c_2(N)+c_3(N)$. Consequently $a_0=c_3(N)\le\Delta(N)$. For $0\le j<3$ put $r=((4N)^{[j]},(2N)^{[2-j]})$ and expand the definitions. Then
$$
 a_{j+1}=2a_j+b_j-2C(2N;N,r)\le2a_j+b_j .
$$
Each $b_j$ is the next cost after $a_j$ along the same axis with the same perpendicular lengths. The trace estimate gives $b_j\le\psi(a_j)$.

Start at $x=\Delta(N)$ and take $t_0=x$, $t_{j+1}=2t_j+\psi(t_j)$. Since $\psi$ is increasing, $a_j\le t_j$, and
$$
 \Delta(2N)\le F(x)=8\psi(t_0)+4\psi(t_1)+2\psi(t_2)+\psi(t_3)=t_4-16x.
$$
The cited program uses this recursion with $\phi$. Both functions have nonnegative power series starting at degree two on the small positive interval used here. For $\phi$ this follows by expanding $1-\sqrt{1-z}$, then $-\log(1-z)$, with the appropriate argument at each step. Hence $F(x)/x$ is strictly increasing up to the first domain boundary. A sign bracket identifies the unique positive fixed point on this branch.

## Rational checks

[box.py](box.py) evaluates both maps with rational bounds on $r_j=e^{t_j}$. For $\psi$ the update is $r_{j+1}=r_j^2/[1-(r_j-1)^2/2]$. For $\phi$ it is $4r_j^2/(1+\sqrt{1-(r_j-1)^2})^2$. The code uses a positive Taylor series with a geometric tail bound, integer square roots, and outward rounding on a grid of spacing $10^{-58}$. It compares $r_4$ directly with $\exp((16+q)x)$ to decide whether $F(x)/x$ is above or below $q$.

| Envelope | Positive fixed point bracket | $F(0.01468)/0.01468$ | Fixed point divided by $2^{-12}$ |
|---|---:|---:|---:|
| YM206 | (0.01467526304899, 0.01467526304900) | 1.00036747216–1.00036747217 | 60.10988 |
| Pair inequality | (0.01469226812432, 0.01469226812433) | 0.99905186278–0.99905186279 | 60.17953 |

The first line verifies the reported factor of 60.1 relative to **the specified sufficient bound** $2^{-12}$. These are fixed points of upper estimates. Crossing one need not destroy contraction of the underlying partition function.

## A direct proof at the printed endpoint

[BoxAudit.lean](BoxAudit.lean) bypasses fixed-point evaluation. Its `Pair` predicate requires a common nonnegative summable spectrum for the two costs. `Step` assumes the three side-exchange inequalities, the first-cost inequality and the four-term final decomposition. These are exactly the inputs above which refer to the lattice geometry.

For $0\le x\le0.01468$ let $D=e^x-1$. The bound $e^x\le(1-0.01468/16)^{-16}$ gives $D\le d=0.014796$. Set $z=D/d$. In exponentiated variables the spectral bound is $J(u)=u^2/(2-u^2)$, and the side or running-cost update is $K(u,v)=(1+u)^2(1+v)-1$. For $z\in[0,1]$ we have $J(zu)\le z^2J(u)$ and $K(zu,zv)\le zK(u,v)$ on the indicated positive range. Apply the latter inequality with $z^2$ when combining the running costs.

| $j$ | Upper coefficient of $z$ for $e^{a_j}-1$ | Upper coefficient of $z^2$ for $e^{b_j}-1$ | Running upper coefficient of $z^2$ |
|---:|---:|---:|---:|
| 0 | 0.014796 | 0.000109473 | 0.000109473 |
| 1 | 0.029923659 | 0.000447914 | 0.000666971 |
| 2 | 0.061217865 | 0.001877332 | 0.003214224 |
| 3 | 0.128297578 | 0.008298432 | 0.014790644 |

All entries are outward rational bounds. The final result is
$$
 e^{\Delta(2N)}-1\le 0.014790644\left(\frac{e^{\Delta(N)}-1}{0.014796}\right)^2 .
$$
It implies strict contraction for $0<\Delta(N)\le0.01468$. The five checked statements in this file end here. If the hypotheses continue to hold at each doubling and the costs stay nonnegative, write $c=3697661/3699000<1$. The normalized variables then obey $z_{k+1}\le c z_k^2$, hence $z_k\le c^{2^k-1}z_0^{2^k}$.

YM206 lines 1538–1550 instead sample a plaquette difference on sides 4 and 8 at five couplings through 5.2. Such samples do not enclose $\Delta_b(N_0)$ on the entire interval through 5.5, or certify a choice of $N_0$ of 6 or 8. The distinction matters even after repairing the rounded threshold. See [results](box.json) and [Lean dependencies](review_proofs.json).
