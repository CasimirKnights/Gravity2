# Where the clock iteration changes behavior

**Result.** For the isotropic, positive, constant-input recurrence in YM209, every initial clock $N>0$ converges to a unique finite fixed point when $0<s<4$. For $s\ge4$ every orbit grows without bound. Here $s=\exp(2r)$, so the transition is at $10\log_{10}4=6.0205999133$ dB. The fixed point escapes to infinity. A finite saddle-node requires a pair of fixed points that coalesce, which this model does not have.

This is an independent audit derivation for the exact real-arithmetic recurrence at YM209 lines 752–789. The variable $N$ here is the clock. The field-count stiffness used to set the cell length elsewhere in the papers is a different quantity. This derivation applies to fixed $s$ and the same projection and normalization used in that code. The shuffled experimental inputs vary from step to step.

## Reduction of the two-slice kernel

The octahedral Laplacian has eigenvalues $0,4,4,4,6,6$. Work on each nonzero mode $\lambda$, with sums below counting multiplicities. Set
$$
q=\lambda N^2/2,\qquad d=q+s\sqrt{q(q+2)} .
$$
Since $K=I/N$ and $L=N L_0$, the two-slice precision block on that mode is
$$
\frac{1}{N}\begin{pmatrix} d+1&-1\\ -1&d+1\end{pmatrix}.
$$
Its common and difference eigenvalues are $d/N$ and $(d+2)/N$. The uniform spatial mode loses its common vector under the rank-11 projection. Its difference vector remains, contributing $N/6$ to the mean electric entry. With the trace factors in the code the update is
$$
E=\frac{N}{6}+\frac{N}{3}\sum_\lambda\frac{1}{d+2},\qquad
B=\frac{N}{24}\sum_\lambda\lambda\left(\frac{1}{d}+\frac{1}{d+2}\right),\qquad
F_s(N)=\sqrt{E/B}.
$$
Thus both entries stay strictly positive at every finite positive input. [clock.py](clock.py) checks this reduction against a second implementation with a full 12 × 12 projected inverse and checks all 384 archived updates against the recorded four-decimal paths.

## The fixed point

Write $t=\sqrt{q/(q+2)}\in(0,1)$. Direct subtraction gives
$$
\frac{6}{N}(N^2 B-E)=\sum_\lambda f_s(t)-1,\qquad
f_s(t)=\frac{(q-2)d+q}{d(d+2)}
=\frac{3t^3+4st^2-t-2s}{2(s+t)(1+st)} .
$$
For $s>0$ the function increases strictly from $-1$ to $1/(1+s)$. Indeed
$$
2(s+t)^2(1+st)^2 f'_s(t)
=s^3(4t^2+2)+s^2(6t^3+12t)+s(3t^4+14t^2+1)+6t^3>0.
$$
Each $t$ increases with $N$. The sum therefore increases strictly from $-5$ to $5/(1+s)$. For $s<4$ it crosses one exactly once. For $s\ge4$ it stays below one at every finite $N$, so $F_s(N)>N$. A bounded increasing orbit would converge to a finite fixed point by continuity, a contradiction.

## Convergence below threshold

Let $x=N^2$. Both $E/N$ and $B/N$ are positive sums of constants or positive multiples of $1/d$ and $1/(d+2)$. The logarithmic slope of $d$ with respect to $x$ lies strictly between zero and one. It is the weighted mean of $1$ and $(q+1)/(q+2)$ from the two terms of $d$. The slope of $d+2$ is this slope multiplied by $d/(d+2)$.

Consequently both logarithmic slopes of $E/N$ and $B/N$ lie in $(-1,0)$. Their difference lies in $(-1,1)$. That difference is precisely the derivative of $u\mapsto \log F_s(\exp u)$ because the square root cancels the factor of two in $\log x=2u$.

Let $u_*$ be the unique fixed log-clock. On the closed interval centered at $u_*$ with radius $|u_0-u_*|$, continuity makes the maximum absolute derivative strictly less than one. The mean value theorem then keeps all iterates in that interval and contracts their distance to $u_*$. This proves convergence for every finite positive starting value.

## How it diverges

For fixed positive $s$ and $N\to\infty$,
$$
E\sim N/6,\qquad B\sim \frac{5}{6(1+s)N},\qquad
\frac{F_s(N)}{N}\longrightarrow\sqrt{\frac{1+s}{5}}.
$$
Using $t=1-2/(\lambda N^2)+O(N^{-4})$, $f'_s(1)=3/(1+s)$, and $\sum 1/\lambda=13/12$ gives
$$
\sum_\lambda f_s(t)=\frac{5}{1+s}-\frac{13}{2(1+s)N^2}+O(N^{-4}).
$$
Thus $N_*^2\sim 13/[2(4-s)]$ as $s$ increases to 4 from below. At $s=4$, $F_s(N)^2-N^2\to13/10$ and $N_j^2/j\to13/10$. Growth at the critical point is proportional to the square root of the step index. Above it the limiting ratio exceeds one.

**Implication for the proposed wall.** Under the diagonal convention $C=\operatorname{diag}(E I_3,B I_3)$, the determinant has limit $[5/(36(1+s))]^3>0$ as $N\to\infty$. One block shrinks and the other grows. There is no finite limiting matrix on that path. T167 instead takes $E=s_0N^2$, $B=s_0$ and $N\to0$. The two constructions require a physical map between their time conventions and covariance normalizations. In particular $H(\alpha C)=H(C)$ while $\det(\alpha C)=\alpha^6\det C$. A large clock ratio on its own cannot diagnose the determinant. A different completion with mixed blocks requires those blocks to be specified and checked.

## Finite cutoffs

The original bisection at YM209 lines 791–826 places any trajectory that has not settled after 2,500 iterations on the same side as a runaway. Its stored value is 5.982827876 dB. Starting at $N_0=1$, the independent results in [clock.json](clock.json) are

| Constant input, dB | $N_{64}$ | First $N>16$ through step 2,500 | Limit |
|---:|---:|---:|---:|
| 0 | 1.2351 | — | 1.2351 |
| 5.982827876 | 8.2088 | — | 13.6777 |
| 6.000000000 | 8.6108 | 363 | 18.5156 |
| 6.0205999133, exactly $s=4$ | 9.1402 | 197 | unbounded |
| 6.9897000434, exactly $s=5$ | 949.8614 | 20 | unbounded |

At 6.00 dB the cutoff eventually fires on a convergent orbit. At the true critical value the 64-step test misses an unbounded orbit. The original six settings give an interesting separation under a specified finite protocol. They do not locate the transition to hundredths of a decibel or establish a gravitational horizon.
