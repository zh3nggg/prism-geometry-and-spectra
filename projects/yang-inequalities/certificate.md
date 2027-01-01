# Finite certificates for the Yang growth coefficient

For a fixed $d\ge4$, normalize $a_0=1$, put $s=2/d$, $\beta=1+s$, $c=2s$, $\gamma=1+c$, and write

$$
A_n=\sum_{i<n}a_i,\qquad U_n=\sum_{i<n}a_i^2,\qquad
Y_n=n a_n^2-2\beta A_n a_n+\gamma U_n .
$$

Impose $Y_n\le0$ at every step. Write $K$ for the largest possible limit of $a_n/n^s$. No ordering assumption is needed. The unique optimum is strictly increasing.

[Main theorem](extremal.md) · [Lean witnesses](../../lean/Gpt/YangDimensionArrays.lean) · [Generator](../../experiments/yang/generate.mjs) · [Integer checker](../../experiments/yang/fast.mjs)

## A reproducible example

All decimals in the displayed enclosures are rounded outwards. For $d=5$ and $N=400$, the largest possible sum of the first $N$ terms lies between $4667.832780505$ and $4667.832780599$. For the infinite problem we obtain

$$
\boxed{1.48716097<K<1.48716668}.
$$

In this example the sharper upper endpoint uses the energy certificate. The prefix sum alone gives $K<1.48717492$.

From the repository root, run these commands. The first uses the two included integer witnesses and needs only Node. The last three start from scratch with a primal logarithmic barrier. Generating new witnesses is optional.

~~~sh
cd experiments/yang
node fast.mjs 5 400 sum-400.json energy-400.json
node generate.mjs 5 400 sum new-s.json
node generate.mjs 5 400 energy new-e.json
node fast.mjs 5 400 new-s.json new-e.json
~~~

The ten fields are the dimension, length, lower and upper bounds on the sum, relative gaps for the two finite squared objectives, lower bound on $K$, two upper bounds on $K$, and relative width of the sharper interval. The output is decimal with 18 places. Only the generator uses floating point for the line search. The checker uses exact integer arithmetic for all inequalities and decimal conversions.

## Why the finite upper witnesses work

Let $S=10^p$ with the integer $p$ recorded in each file. The entries encode rational numbers with denominator $S$. The checker validates the normalization, order and each Yang inequality after clearing $dS^2$. The lower bound therefore comes from a feasible prefix.

For an upper witness begin with $C'=1,D'=0$ to bound $A_N^2$, or $C'=2\beta,D'=2N$ to bound the energy $B_N=2\beta A_N^2-2NU_N$. Round the initial $C'$ upwards to a multiple of $1/S$. Step backwards from $n=N-1$ to $1$, with $z=a_n$ and any nonnegative rational multiplier $\lambda$ read from the file. Require $w=n\lambda+D'-C'>0$ at every step. Then

$$
\begin{aligned}
 C'A_{n+1}^2-D'U_{n+1}
 &\le C'(A_n+z)^2-D'(U_n+z^2)-\lambda Y_n \\
 &= \left(C'+\frac{(C'+\beta\lambda)^2}{w}\right)A_n^2
    -(D'+\gamma\lambda)U_n
    -w\left(z-\frac{(C'+\beta\lambda)A_n}{w}\right)^2 .
\end{aligned}
$$

Round the first coefficient up and the coefficient of $-U_n$ down in units of $1/S$. Use them as the next $C',D'$. The final upper bound is $C'-D'$ since $A_1=U_1=1$. No assumption about stationarity, convergence of the optimizer or exact duality enters this calculation. The checker also verifies that each bound dominates its corresponding feasible value.

## Passing to the infinite problem

Write $T_N$ for the largest feasible prefix sum, $M_N=\beta T_N/N^\beta$. The [finite theorem](../../lean/Gpt/YangDimensionRate.lean) gives

$$
 \frac{M_N}{1+1/(2N^2)}\le K\le M_N(1+1/N^2).
$$

For the additional energy bound use the [symmetric weight](../../lean/Gpt/YangDimensionSymmetric.lean) on the maximizing infinite sequence. If $B$ bounds $B_N$ over all feasible prefixes, then

$$
 K^2\le\frac{\beta\gamma}{c}\,
 \frac{B}{N(N^2-1/4)^{(1+c)/2}} .
$$

The checker raises these positive expressions to the powers $d$, $2d$ and $4d$, respectively, so even odd dimensions require no floating-point evaluation. It finds the enclosing decimal endpoints by integer bisection. The trial value from the sum certificate and the upper bound from the energy certificate need not come from the same prefix.

## End-to-end Lean check

[Arithmetic.Five.certified](../../lean/Gpt/YangDimensionDigits.lean) proves both displayed intervals, including the decimal constants. The [witness file](../../lean/Gpt/YangDimensionArrays.lean) uses denominator $10^{21}$. The three integer predicates for the lower sum, upper squared sum and upper energy each reduce under `decide +kernel` without any axioms. Theorems connecting them to the analytic problem use the three standard foundational axioms. Two local elaboration depth settings accommodate the concrete rank 400.

To reproduce the compressed arrays, from `experiments/yang` run `node naturals.mjs . candidate.txt 21` after the two original files have been verified. The entries and multipliers are rounded down from the original arrays. In the formal check the initial coefficients and all multipliers are scaled by an additional factor $d$, which removes the denominator from the update for the coefficient of $-U_n$. The first coefficient is rounded by integer division followed by adding one unit. These conservative roundings are verified directly. Lean never calls the generator or the JavaScript verifier. No realization as the spectrum of a Euclidean domain is implied.
