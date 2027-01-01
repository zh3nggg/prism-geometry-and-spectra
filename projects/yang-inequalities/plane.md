# The exact finite-rank envelope for the planar Yang inequalities

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This manuscript has not undergone human peer review.

[Optimal growth in all dimensions](extremal.md) · [Verification](../../VERIFICATION.md)

## Three numerical classes

For $m\ge1$ put
$$
 k=\left\lfloor\frac{3m+2}{4}\right\rfloor,\quad
 A=4k-m,\qquad B=6k^2,\qquad C=3k(4k^2-1),\qquad
 Z_m=\frac{B+\sqrt{B^2-AC}}{A}.
 \tag{1}
$$
In particular $Z_1=3$ and $Z_2=5$.

**Theorem.** The largest possible $a_{m+1}$ in each of the following three classes is $Z_m$.

1. Nondecreasing positive lists $a_1=1,\ldots,a_{m+1}$ satisfying the planar Yang inequalities
$$
 Y_n(a_{n+1})\le0,\qquad
 Y_n(t)=\sum_{i=1}^n(t-a_i)(t-3a_i),\qquad 1\le n\le m.
 \tag{2}
$$
2. Infinite nondecreasing sequences starting at $a_1=1$ and tending to infinity that admit a symmetric nonnegative array $M=(M_{ij})$ with
$$
 \sum_{j\ge1}(a_j-a_i)M_{ij}=2,\qquad
 \sum_{j\ge1}(a_j-a_i)^2 M_{ij}\le 4a_i
 \qquad(i\ge1). \tag{3}
$$
3. The second class with the further requirement that the second moment in (3) equal $4a_i$ for every $i$.

Each sum in (3) must converge. The array realizing the maximum has finite support in each row.

The inequalities
$$
 \frac94m < Z_m < \frac94m+\frac2m
 \tag{4}
$$
hold for every positive $m$. In particular the optimal asymptotic coefficient in each numerical class is $9/4$, taking the supremum **separately at each rank**. The optimizing sequence may depend on $m$.

**Order of limits.** For every single infinite nondecreasing sequence starting at 1, diverging to infinity and satisfying (2) for every rank, $a_n/n$ converges. Among such sequences, and within each of the two infinite matrix classes, its largest possible limit is **2**. Thus maximizing before passing to the limit gives a strictly larger answer.

For a nonempty open planar set of finite area, the scalar Dirichlet levels satisfy
$$
 \lambda_{m+1}\le Z_m\,\lambda_1 .
$$
The numerical arrays need not arise from commuting Cartesian multipliers on a planar domain. We prove that the physical levels in fact satisfy
$$
 \lambda_{m+1}\le\frac{19}{9}m\lambda_1\quad (m\ge2),\qquad
 \lambda_{m+1}\le\frac{361}{192}m\lambda_1\quad (m\ge6).
$$
In particular the numerical envelope is strictly separated from all physical spectra at every rank from the third onwards. No sharp physical constant is asserted.

## The odd progression

Write $x=a_1>0$, $S_n=\sum_{i\le n}a_i$, and $r_i=(2i-1)x$. Put
$$
 e_i=r_i-a_i,\quad D_n=\sum_{i\le n}e_i=n^2 x-S_n,\quad
 B_n=\sum_{i\le n}D_i,\quad Q_n=\sum_{i\le n} e_i^2 .
$$
The letter $B_n$ denotes a partial sum here. Empty sums vanish.

The main inequality behind (1) is
$$
 B_n\ge0,\qquad D_n\ge-x/4 \qquad(1\le n\le m+1).
 \tag{5}
$$
In particular the sum of the first $n$ partial sums is bounded by $x\sum_{i=1}^n i^2$. The odd progression itself attains equality in that weighted bound and in each instance of (2).

To prove (5), expand
$$
 \sum_{i\le n}a_i^2
 =n(4n^2-1)x^2/3 - 2(2n+1)xD_n+4xB_n+Q_n .
$$
If $e=e_{n+1}$ and $d=D_n$, substitution in (2) gives
$$
 2nx D_{n+1}\ge
 12xB_n-(2n+2)xd+ne^2-4ed+3Q_n. \tag{6}
$$
At $n=1$, $D_1=B_1=0$. Assume the assertions through $n$, in particular $B_n\ge d$.

* For $d\le0$, the terms involving $d,e$ on the right of (6) equal
$$
 (e-2d)^2+(n-1)e^2-4d(d+x)-2(n-1)xd .
$$
Their sum is nonnegative since $d+x\ge0$. This gives $D_{n+1}\ge0$.
* For $d,e\ge0$, use $D_{n+1}=d+e$ directly.
* For $d\ge0$ and $e\le0$, add $2nxB_n$ to (6) and use $B_n\ge d$ to obtain $B_{n+1}\ge0$. Alternatively adding $2nxD_{n+1}$ to (6) gives
$$
 4nxD_{n+1}\ge 12xB_n-2xd-4ed+3Q_n+n(e+x)^2-nx^2\ge-nx^2 .
$$
Both estimates hold in this case, closing the induction.

Let $R_2(a,m,t)=\sum_{i=1}^m(t-a_i)_+^2$. For **every** $t\le(2m+1)x$ one has
$$
 R_2(a,m,t)\ge R_2(r,m,t). \tag{7}
$$
For $t\le x$ this is immediate. Otherwise choose $1\le n\le m$ with $r_n\le t\le r_{n+1}$. On the first $n$ entries use the tangent inequality
$$
 (t-a_i)_+^2\ge(t-r_i)^2+2(t-r_i)e_i .
$$
Half the sum of the correction terms is
$$
 2xB_n+(t-r_{n+1})D_n
 =(t-r_n)B_n+(r_{n+1}-t)B_{n-1}\ge0 .
$$
The remaining terms on the right of (7) vanish. The finite cutoff in (7) matters, since (5) permits $D_m<0$. For a full infinite spectrum the comparison applies at any finite threshold by taking $m$ sufficiently large.

## A necessary and sufficient scalar condition

Let $z=a_{m+1}>0$. By Cauchy–Schwarz, (2) implies
$$
 (mz-S_m)(mz-3S_m)\le0 .
$$
Thus $mz\le3S_m$ and by (5) we have $2z/3\le(2m+1)x$. Use (7) at $b=2z/3$ and complete the square as in the [shifted Riesz comparison](../../lean/Gpt/FlatDomainRiseCompare.lean). We get
$$
 9R_2(r,m,b)\le 9\sum_{i=1}^m(b-a_i)^2
 =mz^2+3Y_m(z)\le mz^2 . \tag{8}
$$

Conversely let $x>0$, $z\ge x$ and suppose $9R_2(r,m,2z/3)\le mz^2$. If $2z/3<x$, use $a_1=\cdots=a_m=x$ and terminal level $z$. This satisfies (2) since $z<3x$. Otherwise take
$$
 a_i=\min\{r_i,b\}\quad(1\le i\le m),\qquad a_{m+1}=z . \tag{9}
$$
Now $Y_m(z)\le0$ by the identity in (8). For $n<m$ put $t=a_{n+1}$ and keep the first $s\le n$ odd rungs through $t$. All other summands vanish. Direct summation gives
$$
 Y_n(t)=s(t-(2s-1)x)(t-(2s+1)x)\le0 .
$$
This proves sufficiency for lists satisfying (2).

## Finding the maximum

Normalize $x=1$ for now. If $0\le t\le2m+1$ and $2s-1\le t\le2s+1$ with $0\le s\le m$, direct summation gives
$$
 6R_2(r,m,t)=t^3-(t-2s)^3-2s .
$$
With $\delta=t-2s$, the error is $2s+\delta^3=t+\delta^3-\delta$. This lies between $0$ and $2t$, since $|\delta|\le1$ and $t\ge1$ for $s\ge1$, and the case $s=0$ is immediate. The lower bound is strict when $s\ge1$.

At $z_0=9m/4$, $t_0=2z_0/3$ lies in this range with $s\ge1$. Consequently (8) is strict at $z_0$, so $z_0$ is attainable. Conversely at an attainable $z$ we have $t=2z/3\le2m+1$ and (8) gives
$$
 4z^2\le9mz+18 .
$$
This forces $z<z_1=9m/4+2/m$.

For $z_0\le z\le z_1$ we have $2k-1\le2z/3\le2k+1$ with $k$ from (1). Indeed $3m-1\le4k\le3m+2$ and $4/(3m)\le1/2$ for $m\ge3$. At $m=1,2$ substitute directly. The criterion (8) throughout this interval is precisely
$$
 Q(z):=Az^2-2Bz+C\le0 .
$$
Here $A>0$, $Q(z_0)<0$ and $Q(z_1)>0$. Its upper root $Z_m$ therefore lies strictly between $z_0$ and $z_1$. This proves (1) and (4) for the numerical lists and gives an explicit optimizer (9). Scaling handles arbitrary positive $x$.

## Realization of the coordinate data

The implication from (3) to (2) is the standard [Yang summation](../../lean/Gpt/FlatDomainYang.lean). For clarity, at $t=a_{n+1}$ put $g_i=(t-a_i)_+$. For each $i\le n$,
$$
 2g_i^2\le 4a_i g_i+\sum_{j\le n}g_i g_j(a_j-a_i)M_{ij}.
$$
Indeed, in the first identity (3) multiply by $g_i^2$, use $g_i=g_j+(a_j-a_i)$ for $j\le n$, and $g_i\le a_j-a_i$ for $j>n$. The finite correction cancels after summation by symmetry. Thus the same upper bound applies to (3).

We construct the converse at the upper root. In this part $z=Z_m$, $x=1$, $u=2k-1$, $b=2z/3$ and $c=m-k$. We have $u<b\le u+2$, using the strict lower endpoint of (4). The levels in order are

* $1,3,\ldots,u$, each once,
* $c$ copies of $b$,
* $m$ copies of each $w_s$ for integers $s\ge0$, with $w_0=z$ and the remaining levels defined below.

Index the $m$ copies at each $s$ by a common set of labels. We specify directed edge masses $F_{ij}\ge0$, all pointing strictly upwards. Use
$$
 M_{ij}=\frac{F_{ij}-F_{ji}}{a_j-a_i}
$$
when $a_i\ne a_j$, and set $M_{ij}=0$ at ties. Then (3) asks for net outgoing mass 2 at each vertex and incident mass weighted by the absolute height differences at most four times the vertex level. We enforce equality in that bound everywhere.

Define
$$
 p=\frac{2cz}{z-u},\qquad q=2k-p .
$$
The root equation is $3k(z-u)(z-u-2)=cz^2$. Consequently
$$
 p(b-u)+q(z-u)=4k,\qquad p(z-u)=2cz .
$$
Since $b-u\le2$, the first identity gives $q(z-b)=2k(2-b+u)\ge0$. If $c=0$ then $p=0$ and all instructions concerning the middle level $b$ are omitted.

1. From odd level $2i-1$ with $1\le i<k$, send $2i$ to the next odd level. The incoming mass there and the outgoing mass give exact second moment $4(2i-1)$ at each of these starting vertices.
2. At $u$ the incoming mass is $2(k-1)$. Send $p$ uniformly to the $c$ vertices at $b$ and $q$ uniformly to the $m$ vertices at $z$. The outgoing weighted cost is $4k$. The total incident cost is $4u$.
3. From each vertex at $b$, send $p/c+2$ uniformly to the $m$ vertices at $z$. Its cost including the incoming edges is
$$
 (p/c)(z-u)+2(z-b)=2z+2z/3=4b .
$$
4. Each vertex at $z$ receives $(q+p+2c)/m=2$, at cost
$$
 D=(z-u)q/m+(z-b)(p+2c)/m\le 2z.
$$
5. From each vertex at $w_s$ send $4+2s$ to the same label at $w_{s+1}$. Write $w_{s+1}=w_s+d_s$ and prescribe
$$
 d_0=z-D/4,\qquad d_1=2z/3,\qquad
 d_{s+2}=\frac{2d_{s+1}+(s+2)d_s}{s+4}\qquad(s\ge0).
$$
Both initial steps are at least 1 since $z\ge2$. The remaining steps are convex combinations and so $w_s\to\infty$. The cost at $w_0$ is $D+4d_0=4z$. At $w_1$ it is $4d_0+6d_1=4w_1$. Subtracting two successive identities shows that the recursion propagates
$$
 (4+2s)d_s+(6+2s)d_{s+1}=4w_{s+1} .
$$
Each net outgoing mass is 2. Thus both moments are exact at every row and $a_{m+1}=z$. In particular the symmetry constraint, the presence of all higher rows and equality of the second moments leave the finite-rank maximum unchanged.

## Holding a sequence fixed

Assume now that $a_1=1$, the sequence is nondecreasing and unbounded, and (2) holds at every rank. Write
$$
 R(t)=\sum_{j\ge1}(t-a_j)_+^2,\qquad
 H(t)=R(t)/t^3\quad(t>0).
$$
All these sums are locally finite. The threshold inequality
$$
 3R(t)\le 2t\sum_j(t-a_j)_+
$$
follows directly from (2). In an interval $a_n\le t\le a_{n+1}$ the difference of the left and right sides is $Y_n(t)$, a convex polynomial nonpositive at both ends since $Y_n(a_n)=Y_{n-1}(a_n)$. Repetitions cause no difficulty. The derivative of $H$ is therefore nonnegative. This is the numerical version of the normalized Riesz comparison in [Harrell and Hermi, Theorem 2.1](https://arxiv.org/pdf/0705.3673#page=4).

Consequently $H$ has a limit $L$, possibly infinite. From (7) and the cubic estimate above, $6R(t)\ge t^3-2t$ for $t>0$, using a prefix with $2m+1\ge t$. Thus $L\ge1/6$.

If $L=\infty$, then $H(a_n)\le n/a_n$ gives $a_n/n\to0$. For finite $L$ put $t=a_n$ and $h=\varepsilon t$ with $0<\varepsilon<1/2$. For the function $f(v)=v_+^2$ the second difference $f(v+2h)-2f(v+h)+f(v)$ lies in $[0,2h^2]$ and equals $2h^2$ for $v\ge0$. Hence
$$
 R(t)-2R(t-h)+R(t-2h)
 \le 2h^2 n
 \le R(t+2h)-2R(t+h)+R(t).
$$
On the left all terms after rank $n$ vanish. On the right each of the first $n$ terms gives $2h^2$, even at a tie. Divide by $2\varepsilon^2t^3$ and let $n\to\infty$ to obtain
$$
 3L(1-\varepsilon)\le\liminf_n\frac{n}{a_n}
 \le\limsup_n\frac{n}{a_n}\le3L(1+\varepsilon).
$$
It follows that $a_n/n\to1/(3L)\le2$. The odd progression $a_i=2i-1$ achieves equality. Set $M_{i,i+1}=M_{i+1,i}=i$ and all other entries zero. The first and second moments are $2$ and $4a_i$ respectively. This proves sharpness even for the exact matrix class.

The fixed-sequence conclusion and (4) concern different orders of operations. With the supremum taken over any of the three infinite classes just considered,
$$
 \max_a\lim_{n\to\infty}\frac{a_n}{n}=2
 \quad\text{while}\quad
 \lim_{n\to\infty}\max_a\frac{a_n}{n}=\frac94 .
$$
The second equality follows from the rankwise maximum at $m=n-1$ and $(n-1)/n\to1$.

## The geometric restriction

For the scalar Dirichlet levels of any nonempty open set of finite area in the plane,
$$
 \lambda_2+\lambda_3\le6\lambda_1 .\tag{10}
$$
This is the two-dimensional case of the sum bound of [Ashbaugh and Benguria, 1993](https://doi.org/10.1137/0524091), also stated as a mean bound in [Harrell and Hermi, after Corollary 3.1](https://arxiv.org/pdf/0705.3673#page=15). We give the proof used for our complex form realization. Its key step identifies a restriction that disappears when the positions are replaced by the single nonnegative matrix in (3).

Work first on a bounded open set. Let $u,u_2,\ldots$ be orthonormal energy modes in complex $L^2$, ordered by the variational levels counted with multiplicity. We use inner products linear in the second argument. Write $x=\lambda_1$, $s=\lambda_2-x$ and $t=\lambda_3-x$. The form is $E(v,w)=\langle\nabla v,\nabla w\rangle$ on the closure of smooth compactly supported functions in the graph norm. Put $D(v,w)=E(v,w)-x\langle v,w\rangle$. The weak equation gives $D(u,v)=0$ for every form vector $v$ and
$$
 D(v,v)\ge s\|v\|^2\qquad (v\perp u).
$$
No simplicity of the ground level or choice of real eigenbasis is required.

Choose both coordinates $P,Q$ as smooth real functions with compact support agreeing with the Cartesian coordinates on a ball containing the domain. They act by commuting selfadjoint multiplication on the ambient space. Set
$$
 X=Pu-\langle u,Pu\rangle u,\qquad
 Y=Qu-\langle u,Qu\rangle u .
$$
Then $X,Y\perp u$. Since $PQ$ is selfadjoint, $\langle X,Y\rangle$ is real. Also
$$
 D(X,X)=D(Y,Y)=1,\qquad \operatorname{Re}D(X,Y)=0 .
$$
Indeed, the product rule and integration by parts on the form core, followed by closure, give
$E(v,Qu)-E(Qv,u)=\langle v,-2\partial_2 u\rangle$ and the corresponding identity with $P$. Thus $D(Pu,Qu)=\langle Pu,-2\partial_2 u\rangle$. Its real part vanishes by $\partial_2 P=0$ on the domain. In the corresponding diagonal identity the multiplier derivative is one and the real part is $\|u\|^2$. Subtracting the ground projections leaves $D$ unchanged.

Let $v=aX+bY$ and $v'=\bar a X+\bar b Y$. Their squared masses agree by the real covariance. Summing their shifted energies cancels the imaginary part of the mixed energy and gives
$$
 2s\|v\|^2\le D(v,v)+D(v',v')=2(|a|^2+|b|^2).
$$
Take $a=\overline{\langle u_2,X\rangle}$ and $b=\overline{\langle u_2,Y\rangle}$, and write $C=|a|^2+|b|^2$. Then $\langle u_2,v\rangle=C$, so $sC^2\le s\|v\|^2\le C$. We obtain
$$
 (\lambda_2-\lambda_1)M_{12}\le1,\qquad
 M_{1j}=|\langle u_j,Pu\rangle|^2+|\langle u_j,Qu\rangle|^2 . \tag{11}
$$
Here $u_1=u$. By the [first and second position moments](../../lean/Gpt/FlatDomainYangSums.lean), $F_j=(\lambda_j-x)M_{1j}\ge0$ satisfies $\sum F_j=2$ and $\sum(\lambda_j-x)F_j\le4x$. The first term vanishes, (11) gives $F_2\le1$ and the remaining nonzero terms have gaps at least $t$. Consequently
$$
 2t\le\sum_j(\lambda_j-x)F_j+(t-s)\le4x+t-s,
$$
which proves (10). The maximizing matrix constructed above has $(a_2-a_1)M_{12}=2$ whenever $k\ge2$.

## Upper bounds on the physical levels

Write $z=\lambda_{m+1}$. On bounded open sets the second Riesz mean divided by its argument cubed is nondecreasing. This follows by differentiation and the Yang inequality at each threshold, as in [Harrell and Hermi, Theorem 2.1](https://arxiv.org/pdf/0705.3673#page=4). The [formal comparison](../../lean/Gpt/FlatDomainDerivative.lean) works on a finite prefix whenever every omitted level lies above the entire interval, allowing equality at the upper end.

Let $R_2(t)$ use the first $m$ or more levels, with $m\ge3$. At $t\ge3x$, the tangent inequality for the second and third terms at $3x$, followed by (10), gives
$$
 R_2(t)\ge(t-x)^2+2(t-3x)^2. \tag{12}
$$
With $u=19x/3$ the right-hand side divided by $u^3$ is $72/(361x)$. The number $19/3$ is the larger stationary point of $(3t^2-14t+19)/t^3$ for $t\ge3$. If $u\le b=2z/3$, take the prefix through $m+1$ and apply (8) at $b$. Its last summand vanishes. We get
$$
 \frac{72}{361x}\le\frac{R_2(u)}{u^3}\le
 \frac{R_2(b)}{b^3}\le\frac{3m}{8z}.
$$
If $b<u$, then $z<19x/2$. Either way
$$
 z\le\frac{361}{192}mx\qquad(m\ge6). \tag{13}
$$

For $3\le m\le5$, assuming $9z>19mx$ gives $b\ge3x$, so (12) and (8) imply
$$
 (12-m)z^2-84xz+171x^2\le0.
$$
This is impossible. At $z=19mx/9$ the quadratic is nonnegative for each of $m=3,4,5$, and its derivative is positive there. For $m=2$, put $y=\lambda_2$ and suppose $9z>37x$. In $Y_2(z)$ replacing $y$ with $6x-z$ can only decrease the polynomial, since the difference is
$(6x-z-y)(7z-3y-18x)\ge0$. This would give $(9z-37x)(z-3x)\le0$, a contradiction. Thus
$$
 \lambda_3\le(37/9)x,\qquad
 \lambda_{m+1}\le(19/9)mx<Z_mx\qquad(m\ge2). \tag{14}
$$

For any finite-area open set choose an interior point and intersect the set with balls about it of radii tending to infinity. The variational levels decrease to those of the given set by [compact-core approximation](../../lean/Gpt/FlatDomainSobPlane.lean). This passes (10), (13), (14) and each fixed-index inequality (2) to unbounded sets. It requires no simultaneous bounded coordinate operator on the unbounded set.

## Prior estimates and formal scope

The analytical inputs have substantial precedents. [Cheng and Yang](https://doi.org/10.1007/s00208-006-0030-x) develop a recursion for universal eigenvalue inequalities. [Harrell and Hermi, equations (1.7)–(1.10)](https://arxiv.org/pdf/0705.3673#page=3) compare the corresponding growth estimates with the asymptotic Weyl bound for a fixed geometric domain. Their [Corollary 3.2 and equation (3.6)](https://arxiv.org/pdf/0705.3673#page=15) already combine the first $d+1$ mean bound with Riesz estimates. Equation (13) above keeps the first entry separate and evaluates the terminal comparison at two thirds of the next level. [Goel, preprint, Theorem 1.1](https://hexagonmath.org/pdf/2612.12995v1#page=2) gives a uniform improvement of Yang's second inequality relative to the preceding arithmetic mean for geometric spectra. That result uses additional structure. For the numerical classes here, $a_2/a_1=3$ is attained. The present optimization concerns the full array of scalar constraints at all preceding ranks. We make no priority assertion about the geometric constants.

The [source manifest](../../lean/series/odd.json) starts after the [shifted comparison](../../lean/Gpt/FlatDomainRiseCompare.lean). To check all results import `Gpt.FlatDomainOddGeometry`. The numerical declarations are in `FlatContainers.Riesz.Ladder`. Lean stores a positive-indexed level list as a function on natural numbers with a redundant entry at zero. Matrix rows and columns in Lean start at zero and refer to the levels one place higher.

| Claim | Lean source and entry points |
|---|---|
| Cumulative estimates (5) | [OddReserve](../../lean/Gpt/FlatDomainOddReserve.lean) `invariant`, `weighted`, `partial_sum` |
| Tangent comparison and (8) | [OddTangent](../../lean/Gpt/FlatDomainOddTangent.lean) `comparison`, `terminal` |
| Exact scalar criterion | [OddClip](../../lean/Gpt/FlatDomainOddClip.lean) `characterization` |
| Cubic comparison and asymptotic maximum | [OddGrowth](../../lean/Gpt/FlatDomainOddGrowth.lean) `cubic`, `asymptotic` |
| Physical Yang inequalities and finite-prefix estimates | [OddPhysical](../../lean/Gpt/FlatDomainOddPhysical.lean) `Odd.yang`, `Odd.means`, `Odd.riesz` |
| Upper root and finite-list maximum | [OddRoot](../../lean/Gpt/FlatDomainOddRoot.lean) `maximum`, `upper`, `strict_left` |
| Infinite matrices with saturated second moments | [OddMatrix](../../lean/Gpt/FlatDomainOddMatrix.lean) `coordinate_maximum`, `exact_maximum`, `optimal_limit` |
| Fixed-sequence slope and order of limits | [OddFixed](../../lean/Gpt/FlatDomainOddFixed.lean) `Fixed.limit`, `Fixed.order_of_limits` |
| Commuting coordinates and (10) | [OddContact](../../lean/Gpt/FlatDomainOddContact.lean) `Expansion.Pull.overlap`, `Expansion.Pull.ashbaugh_benguria` |
| Physical estimates and strict separation | [OddGeometry](../../lean/Gpt/FlatDomainOddGeometry.lean) `Odd.third`, `Odd.large`, `Odd.uniform`, `Odd.separation` |

The physical namespace prefix is `FlatContainers.Plane.Dirichlet`. The underlying variational definition is [Dirichlet.eigen](../../lean/Gpt/FlatDomainSobPlane.lean). These statements require neither a prescribed boundary regularity nor an assumed compact embedding. The preceding physical development supplies the entire Dirichlet form construction and compactness argument. The matrix equality is an explicit numerical realization. No assertion here requires physically realizing the extremal matrices.

The local run of Lean 4.37.1 checked ten additional modules with 2,404 lines. The 35 axiom queries cover 34 distinct declarations, with `Odd.finite_ratio` queried twice. They reported only `propext`, `Classical.choice` and `Quot.sound`.
