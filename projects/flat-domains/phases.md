# A different unitary phase at every rank

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This manuscript has not undergone human peer review.

[Main result](#1-statement) · [Planar inputs](#remaining-input-from-the-plane) · [Companion derivation](phase-methods.md) · [Verification](../../VERIFICATION.md)

## Abstract

On a fixed open set in a flat cylinder, take the minimum Dirichlet eigenvalue at each rank over phases around the cylinder. The minimizing phase may change from one rank to the next. Assuming four explicit estimates on planar domains, we prove a discrete Weyl comparison for all Riesz orders at least $0.97$ when the squared circumference is at least $10\pi$ times the area. We also obtain long runs of individual Pólya inequalities at every sufficiently large scale. All runs work at once for every choice of unitary holonomies and every finite fibre dimension.

The proof averages over the phase before passing from opened covers to the cylinder. The [companion derivation](phase-methods.md) gives the analytic construction, intermediate comparisons and the argument for the integer intervals. It also proves an earlier version with a stronger circumference condition and an extra planar assumption. The result below removes that extra assumption.

## 1. Statement

We use the form domains, twists and multiplicities of the [companion derivation](phase-methods.md). Write $U$ for an open set of area $0<V<\infty$ in the flat cylinder of circumference $P>0$, and also for its periodic lift. Put

$$
v=V/\pi,\qquad
\rho=v(\pi/P)^2,\qquad
\beta_j=v\min_{|a|=1}\lambda_j^a(U),\qquad S_k=\sum_{j=1}^k\beta_j .
$$

Here $u(x+P,y)=a u(x,y)$ and the minimum is taken anew at each $j\ge1$. Write $R_s(E)$ for the sum of $(E-\beta_j)_+^s$ and $W_s(E)$ for the same sum with levels $4j$. At $s=0$ we use closed counts. Set $\mathcal N(E)=R_0(E)$.

**Theorem.** Assume the four planar estimates below and

$$
P^2\ge 10\pi V\qquad\text{or equivalently}\qquad \rho\le1/10.
$$

Then the following conclusions hold.

1. $S_k\ge 2k(k+1)$ for every $k$, with the additional term $0.15k\sqrt k$ on the right for every $k\ge6$.
2. For all $E>0$ and all $s\ge0.97$,

   $$
   R_s(E)\le W_s(E)<\frac{E^{s+1}}{4(s+1)}.
   $$

   The first inequality is strict whenever $E>4$.
3. For each integer $N\ge2^{20}$ put $a_N=\sqrt N/512$, $r=\lceil a_N\rceil$. There are disjoint runs of $r+1$ consecutive integers in $[N,16N]$, containing at least $N/1000$ integers altogether. Every $j$ in these runs satisfies

   $$
   \beta_j>4(j+a_N),\qquad R_s(4y)<W_s(4y)
   \quad(j\le y\le j+a_N,\ s\ge0).
   $$

For every finite rank $d\ge1$, let $z_i$ be $v$ times the $i$th level for a unitary holonomy that may be chosen separately at each index $i$. For **every** $P,V$ the pointwise least available sequence is $z_i^*=\beta_{\lceil i/d\rceil}$, and the maximum response is exactly $dR_s(E)$ for $s\ge0$. This is [the companion derivation's matrix reduction](../../lean/Gpt/FlatDomainPhaseOrders.lean#L60). **Under the hypotheses of the theorem**, the second and third conclusions apply to the response of any such sequence with all comparison terms multiplied by $d$. The same runs work for all $d$, all sequences, every $y$ in the stated intervals and every $s\ge0$. In particular $z_i>4(j+a_N)$ for every $i>d(j-1)$ there.

The parameter range changes appreciably. A band of height at most $P/(10\pi)$ now qualifies. The example of a band in the companion derivation still shows that no single phase need minimize even the first two entries. There is no claim of optimality of the geometric threshold.

**Formal statements.** In `FlatContainers.Phase.Wide`, see [comparison](../../lean/Gpt/FlatDomainWideMain.lean#L51), [prefix_bound for the improvement from the sixth level](../../lean/Gpt/FlatDomainWideMain.lean#L55), [unitary comparison and simultaneous windows](../../lean/Gpt/FlatDomainWideMain.lean#L62) and [the all-rank prefix inequality](../../lean/Gpt/FlatDomainWideBase.lean#L80). Lean uses zero-based sequence indices, so index $i$ corresponds to physical rank $i+1$.

### Remaining input from the plane

For any finite positive area open plane set $X$ and any $v>0$, let $M_X(E)$ and $N_X(E)$ be the order-one mean and closed count at threshold $E$ for the levels $v\lambda_j(X)$. Put

$$
 \mathcal E_X(E)=|X|-\frac{8\pi v}{E^2} M_X(E),\qquad
 \mathcal D_X(b)=\inf_{f}\int_X\big((1-f)^2+b|\nabla f|^2\big),
$$

where $0\le f\le1$ and $f\in C_c^\infty(X,\mathbb R)$. For $b>0$, $0<t\le E$ and $s_E=v/(3E)$, the only external assumption in Lean is [`Euclidean`](../../lean/Gpt/FlatDomainPhasePlanar.lean#L56),

$$
\begin{aligned}
\mathcal D_X(s_E)&\le\mathcal E_X(E),&
\mathcal E_X(E)&\le(1+6s_E/b)\mathcal D_X(b),\\
|X|E/(4\pi v)-N_X(E)&\le32 E\mathcal D_X(s_E)/(4\pi v),&
N_X(t)-|X|t/(4\pi v)&\le44\sqrt{tE}\,\mathcal E_X(E)/(4\pi v).
\end{aligned}
\tag{1}
$$

The paper inputs are Dave Goel's [Theorem 3.2](https://hexagonmath.org/pdf/2612.09833v1#page=5), [Theorem 8.1](https://hexagonmath.org/pdf/2612.09833v1#page=14) and [Lemma 5.1](https://hexagonmath.org/pdf/2612.09833v1#page=10). The change of scale, count conventions and smooth truncation of the real loss are described in §2 of the companion derivation. The real and complex test spaces are identified formally below. No planar comparison at fractional order is assumed. The second-level estimate used here also has its own proof.

### Prior work and scope

[Goel's planar result](https://hexagonmath.org/pdf/2612.09833v1#page=12) already gives a discrete Riesz estimate from order $19/20$ and [long intervals of individual comparisons](https://hexagonmath.org/pdf/2612.09833v1#page=18). Those results motivate the estimates here. Our question is what survives on a single flat cylinder when minimizing separately at every index **before** summing. The order $0.97$ here is larger. The intervals depend on the open set and the scale. They are common to all the permitted choices of holonomy.

[Freitas and Wang, Conjecture 1.1](https://arxiv.org/pdf/2506.04341#page=3) ask for individual inequalities at every rank for sufficiently small bounded cylinder domains with the trivial phase. There are ranks outside our intervals. The present theorem leaves that question open. A uniform bound over fluxes at each individual rank would itself permit different fluxes at each index, as in [Li's annular setting](https://arxiv.org/pdf/2610.27707#page=2). The cylinder metric and its class of open sets matter here. Our unitary boundary condition comes from the ambient cylinder, with no independent holonomies assigned to holes in $U$.

We isolate the four plane estimates for clarity. The argument for prefix sums and orders at least one uses the lower comparison in the first line of (1). The fractional orders also use the upper comparison and the upper count. The interval construction uses the lower count as well. The Lean theorem takes all four inputs together. The average over phases and the two-level argument grew out of a separate AI review of the companion derivation.

## 2. A two-level starting estimate

### Real and complex trial spaces

The following fact holds on any nonempty open subset of a nontrivial finite-dimensional real normed space with Haar measure, with any finite list of derivative directions. The positive-index min–max levels for the complex closed gradient graph equal the infima of the Rayleigh bounds of real smooth, compactly supported trial subspaces of the same dimension. There is no volume or compact-resolvent hypothesis in [`realPrice_eq`](../../lean/Gpt/FlatDomainPlaneCoreMin.lean#L63).

Here are details relevant to multiplicities. The existing compact-core approximation first identifies the closed-graph levels with those of the smooth complex core. Real and imaginary parts preserve that core. Consider the inclusion of the real core into its complexification. It is injective, since two continuous functions equal almost everywhere agree everywhere. A real trial basis extends to a complex basis of its complex span, with the same bound since the squared norms of a function and its gradient split into sums of squares over the real and imaginary parts. Conversely, let a complex $j$-plane have Rayleigh bound $a$ and take $b>a$. Write $q$ for the energy form minus $b$ times the mass form, with the associated Hermitian polarization. It is negative definite on this plane and real on pairs of real vectors.

Suppose $n<j$ real vectors already span a negative plane. In the complex trial plane solve the $n$ homogeneous complex equations of $q$-orthogonality to these vectors, taking a nonzero solution. Its real and imaginary parts are each $q$-orthogonal to the real plane, and one has strictly negative $q$. This enlarges the plane by one real dimension. Induct to $j$ and let $b\downarrow a$. See [extraction](../../lean/Gpt/FlatDomainPlaneCoreIndex.lean#L114), [extension](../../lean/Gpt/FlatDomainPlaneCoreExtend.lean#L41) and [the concrete norm identities](../../lean/Gpt/FlatDomainPlaneCoreNorm.lean#L44).

### A direct second-level bound

The classical sharp Hong–Krahn–Szegő inequality gives more than we need. For the finite-measure open-set statement see Brasco and Franzina, [Theorem 3.2, p. 8](https://cvgmt.sns.it/media/doc/paper/520/HKSp_final_rev.pdf#page=8), with $p=2$. We derive the numerical inequality

$$
|X|\lambda_2(X)\ge36.3
\tag{2}
$$

from [the verified first-level bound](../../lean/Gpt/FlatDomainFKFirst.lean#L55) $|X|\lambda_1(X)\ge18.15$.

In any real smooth trial plane with basis $f,g$, the path $u_t=tf+(1-t^2)g$ on $[-1,1]$ never vanishes identically. Its positive and negative squared masses vary continuously by domination on the common compact support. Their difference changes sign between the endpoints, or is zero there. Thus [one member](../../lean/Gpt/FlatDomainWideBalance.lean#L80) has equal masses $M>0$. For this $u$ put $A_\pm=|\{\pm u>0\}|$ and $G_\pm=\int_{\{\pm u>0\}}|\nabla u|^2$.

For a smooth transition $\eta$ from $0$ to $1$ on $[0,1]$, constant outside that interval and valued in $[0,1]$, set

$$
p_\epsilon(x)=\int_0^x\eta((t-\epsilon)/\epsilon)\,dt .
$$

Its composition with $u$ has compact support in $\{u>0\}$. Its gradient has squared integral at most $G_+$ and $x_+^2\le p_\epsilon(x)^2+4\epsilon x_+$. This permits use of the first-level bound followed by $\epsilon\downarrow0$, without assuming regular nodal boundaries. Applying it also to $-u$ gives $18.15M\le A_\pm G_\pm$. By Cauchy–Schwarz,

$$
4\cdot18.15M\le(A_++A_-)(G_++G_-)\le |X|\int|\nabla u|^2.
$$

Since $\int u^2=2M$, the trial-plane argument proves (2). The key steps are [restriction to one sign](../../lean/Gpt/FlatDomainWideNodal.lean#L105) and [the second level](../../lean/Gpt/FlatDomainWideSecond.lean#L87).

### Returning to the cylinder

Apply the planar replacement theorem with area-normalized cutoff $72$. Its six arcs cost at most $30<10\pi$, so the present hypothesis suffices. The resulting plane domain has the same area and dominates from below each phase level whose product with $V$ is at most $72$. For levels above the window the required estimates follow at once from $72/\pi>11.5$. The two planar bounds therefore give

$$
\beta_1\ge5.75,\qquad\beta_2\ge11.5 .
\tag{3}
$$

The [opening estimate](../../lean/Gpt/FlatDomainWideBase.lean#L40) is independent of (1). Only these two ranks need the replacement theorem.

## 3. Averaging the phase

This step does not use (1) or the circumference condition. Put $\omega=\pi/P$. In the frequency coordinate $a=\exp(itP)$ write

$$
L_j(t)=v\lambda_j^{a},\qquad F_j(t)=\sum_{i=1}^j L_i(t),\qquad F_0=0.
$$

The period is $2\omega$ and $v\omega^2=\rho$. An overbar denotes the normalized period integral. For each fixed $t,j$ use one orthonormal family realizing the first $j$ levels. Modulation of all its members by $\exp(ihx)$ preserves their mass matrix. The trace of their energy form has linear term $Bh$ and quadratic term $jvh^2$. The linear coefficient $B$ can be held fixed for all real $h$. By the [minimum trace inequality and modulation](../../lean/Gpt/FlatDomainWideJet.lean#L73),

$$
F_j(t+h)\le F_j(t)+Bh+jvh^2.
$$

Averaging at $h$ and $-h$ removes the linear term. To obtain a lower bound, begin at $t+h$ and return to $t$ with increments $-h$ and $2\omega-h$. For $0\le h\le\omega$ give those increments weights $(2\omega-h)/(2\omega)$ and $h/(2\omega)$. Again the linear term vanishes. By periodicity

$$
F_j(t\pm h)\ge F_j(t)-jvh(2\omega-h).
$$

For the minus sign reverse the increments. Apply the symmetric upper bound at $j$ and this lower bound at $j-1$. Their [difference](../../lean/Gpt/FlatDomainWideDifference.lean#L58) is

$$
\frac{L_j(t+h)+L_j(t-h)}2\le L_j(t)+2(j-1)v\omega h+vh^2.
$$

Integrating from $0$ to $\omega$ at a minimizing $t$ for this particular $j$ gives $\overline L_j-\beta_j\le(j-2/3)\rho$. The square-root modulus from §3 of the companion derivation also gives $\sqrt{L_j(t\pm h)}\le\sqrt{\beta_j}+\sqrt v h$. After squaring and averaging,

$$
0\le\overline L_j-\beta_j\le
\min\left((j-2/3)\rho,\ \sqrt{\rho\beta_j}+\rho/3\right).
\tag{4}
$$

This avoids any assumption that two successive ranks share a minimizing phase.

For $q\ge2$ write $X_q=U\cap((0,qP)\times\mathbb R)$ and let $M_a$ be the first mean of the levels at phase $a$. The opened-cover estimate in §4 of the companion derivation reads

$$
0\le\sum_{l=0}^{q-1} M_{a\exp(2\pi \mathrm i l/q)}(E)-M_{X_q}(E)\le C(E).
$$

Here $C(E)$ is finite and independent of $q$ and $a$. There are at most $\mathcal N(E)$ contributing levels in each phase, and each summand is continuous. Average in $a$ and divide by $q$. Thus for every $E\ge0$,

$$
\begin{aligned}
D(E)&=E^2/8-\overline{M_a(E)},\qquad D_*(E)=E^2/8-R_1(E),\\
0&\le E^2/8-M_{X_q}(E)/q-D(E)\le C(E)/q.
\end{aligned}
\tag{5}
$$

In particular there is an ordinary limit. Every $M_a(E)$ dominates the contribution of the first $k$ levels without positive parts. Summing (4) and using Cauchy–Schwarz therefore gives

$$
D_*(E)\le D(E)\le E^2/8-kE+S_k+
\min\left(\frac{\rho k(3k-1)}6,\ \sqrt{\rho k S_k}+\frac{\rho k}3\right).
\tag{6}
$$

The individual and prefix estimates are [`individual` and `integral_rate`](../../lean/Gpt/FlatDomainWideAverage.lean#L24). See also [the one-sided error, ordinary convergence and (6)](../../lean/Gpt/FlatDomainWideGrid.lean#L68).

Under the circumference assumption we have $P>4\sqrt v$. Apply the scalar bound of §5 of the companion derivation and (1) to $X_q$, whose area is $q\pi v$. Using (5) with the two secants of §6 of that paper gives, for $E>0$ and $H=(\sqrt E+\sqrt\rho)^2$,

$$
\begin{aligned}
D(E)&\ge\frac{E^2}{4(1+\sqrt{1+3E})},\\
D(t)&\le7tD(E)/E &&(0<t\le E),\\
E/4-\mathcal N(E)&\le64D(E)/E,\\
\mathcal N(t)&\le t/4+(H-E)/4+88D(H)/H &&(0\le t<E).
\end{aligned}
\tag{7}
$$

The count inequalities use the ordinary limit only for first means. No limit of the counts at a multiple eigenvalue is assumed. The formal transfer is [`from_sheets`](../../lean/Gpt/FlatDomainWideControl.lean#L27), with (1) entering in [`physical`](../../lean/Gpt/FlatDomainWideControl.lean#L92).

## 4. Prefixes and fractional powers

Set $Q_k=S_k-2k(k+1)$ and $m_k=0.014k+0.09$. All terminating decimals denote exact rationals. We prove

$$
 Q_k\ge km_k\quad(1\le k<2000),\qquad
 Q_k\ge0.65k\sqrt k\quad(k\ge2000).
\tag{8}
$$

For $1\le k\le3$ use (3) and monotonicity. At $E=4(k+1)$, (6) and (7) yield

$$
 B_k:=\frac{(k+1)(\sqrt{12k+13}-7)}3\le
 Q_k+\min\left(\frac{k(3k-1)}{60},\ \sqrt{k S_k/10}+\frac k{30}\right).
\tag{9}
$$

For $k=4$ use $\sqrt{61}\ge7.8$. For $5\le k\le17$ one has $\sqrt{12k+13}\ge k/2+6$ by squaring. The first term in the minimum gives

$$
Q_k\ge7k^2/60-0.15k-1/3 .
$$

This implies (8) on this interval, and also $Q_k\ge0.15k\sqrt k$ on $[6,17]$ by $\sqrt k\le k/2$.

For $k\ge k_0$ the following rows prove $Q_k\ge a k\sqrt k$.

| $k_0$ | $a$ | $l$ | $p$ | $c$ |
| ---: | ---: | ---: | ---: | ---: |
| 18 | 0.15 | 4 | 4.35 | 0.452 |
| 100 | 0.46 | 10 | 10 | 0.453 |
| 1000 | 0.63 | 31.62 | 31.63 | 0.4495 |
| 2000 | 0.65 | 44 | 44 | 0.449 |

Indeed $l^2\le k_0$, $p^2\le k_0+1$, $c^2\ge(2+a/l)/10$, and $(1.1545-a-c)p\ge71/30$. If $Q_k<a k\sqrt k$ then $S_k\le k(k+1)(2+a/l)$ and the second cost in (9) is at most $c k\sqrt{k+1}+k/30$. But $\sqrt{12k+13}\ge3\cdot1.1545\sqrt{k+1}$, so (9) would imply

$$
(1.1545-a-c)(k+1)\sqrt{k+1}<7(k+1)/3+k/30,
$$

a contradiction. The endpoint tests for the concave function $a\sqrt k-m_k$ on $[18,100]$, $[100,1000]$ and $[1000,2000]$ prove the remaining claims in (8). See [the numerical estimates](../../lean/Gpt/FlatDomainWideReserve.lean#L53) and [the complete prefix bound](../../lean/Gpt/FlatDomainWideBase.lean#L70).

### The estimate for $1\le k<2000$

Take $k=\mathcal N(E)$ with $E>4$, $0.97\le s\le1$ and $\delta=1-s$. For the arithmetic ladder use $z^s\ge z+\delta g(z)$ where $g(z)=-z\log z$ on $[0,1]$ with $g(0)=0$. For $x>0$,

$$
\sum_{i=1}^{\lfloor x\rfloor}g(1-i/x)\ge x/4-3/8.
$$

To see this, on each interval $[u,w]\subset[0,1]$ of length at most $1/x$ put $h(u)=g(\min(u,1/e))$. Since $g$ increases to its peak and then decreases, $g(t)\le g(u)+h(w)-h(u)$ throughout the interval. Integrate and multiply by $x$. Sum over the mesh with endpoints $1-i/x$, including the last interval down to $0$. The left endpoints give the stated sum as $g(0)=0$, the differences telescope to $1/e<3/8$, and $\int_0^1g=1/4$. The [formal argument](../../lean/Gpt/FlatDomainWideEntropy.lean#L103) uses the primitive $z^2/4+zg(z)/2$.

Taking $x=E/4$ gives $E^{1-s}W_s(E)\ge W_1(E)+\delta E(E/16-3/8)$. The upper tangent estimate from §7 of the companion derivation gives

$$
E^{1-s}R_s(E)\le(1-0.295\delta)R_1(E)+0.511\delta Ek.
$$

With $y=E-4k$ and $A=W_1(E)-kE+2k(k+1)$, subtraction and (8) bound $E^{1-s}(W_s-R_s)$ below by

$$
A+(1-0.295\delta)km_k+
\delta\left(-0.454k^2-2.09k+(0.284k-3/8)y+y^2/16\right).
$$

We have $A\ge0$, and $A\ge y^2/8$ when $y\le0$, by $W_1(E)\ge E^2/8-E/2$. For $y\le0$ complete the square in $y^2/8+0.284\delta ky$. For $y\ge0$ use $y^2/16-3y/8\ge-9/16$. In both cases the terms involving $y$ together with $A$ are at least $-0.162(\delta k)^2-9\delta/16$. Even using $1-0.295\delta\ge0.99$ leaves

$$
0.0000942 k^2+0.0264k-0.016875>0.
$$

This proves the [moderate-rank comparison](../../lean/Gpt/FlatDomainWideMid.lean#L91). For $k=0$ the strict inequality at $E>4$ is immediate.

## 5. High energy or large active rank

Let $J(E)=W_1(E)-R_1(E)$, $k=\mathcal N(E)$, $J=J(E)$. Either of the hypotheses $k\ge2000$ **or** $E\ge16000$ suffices for

$$
 E\ge4000,\quad
 J\ge\max\{0.65k\sqrt k,\ 29k,\ 7E,\ E\sqrt E/16\}.
\tag{10}
$$

Indeed $S_k\le kE$ and $J\ge Q_k$. If $k\ge2000$, then $E\ge2(k+1)$, $0.65\sqrt k>29$, and, with $y=E-4k$,

$$
J-7E\ge k(0.65\sqrt k-28)+y^2/8-7.5y>0 .
$$

Here we used $W_1(E)\ge E^2/8-E/2$ and $\sqrt k\ge44.7$. For $E\le4.5k$ the bound $E\sqrt E/16\le0.65k\sqrt k$ follows by squaring. For $E\ge4.5k$, including the case $E\ge16000$, $k<2000$, we have

$$
 J\ge2(E/4-k)^2-E/2\ge E^2/648-E/2\ge E^2/800\ge E\sqrt E/16 .
$$

In the last case $E^2/800$ also dominates $7E$, $29k$ and $0.65k\sqrt k$, proving (10).

Since $0\le E^2/8-W_1(E)\le E/2$, we have $J\le D_*(E)\le1.0715J$. The second cost in (6) is at most $0.692J$. Indeed $S_k\le J+2k(k+1)$, so

$$
 \frac{\rho k S_k}{J^2}
 \le0.1\left(\frac1{29}+\frac2{0.65^2}+\frac2{29^2}\right)
 \le0.6908^2,\qquad
 \rho k/3\le J/870 .
$$

Consequently $D(E)\le1.764J$. Also $H-E\le0.635\sqrt E\le0.241\sqrt J$. The bound $2(E/4-k)^2\le D_*(E)$ gives $E/4-k\le0.733\sqrt J$. Apply (6) at $H$ with the *same* $k$, expanding the quadratic around $E$. This gives

$$
 D(H)\le(1.764+0.733\cdot0.241+0.241^2/8)J\le1.95J .
$$

See [the two regimes](../../lean/Gpt/FlatDomainWideRate.lean#L22) and [the shifted estimate](../../lean/Gpt/FlatDomainWideRate.lean#L140).

Set $b=J/E$, $A=12.35$, $B=175$. By (7), for $0\le t<E$,

$$
 J(t)\le D_*(t)\le Atb,\qquad
 \mathcal N(t)-\lfloor t/4\rfloor\le Bb.
\tag{11}
$$

The first bound holds also at $E$. The constants use $7\cdot1.764<12.35$ and $1/7+0.635\cdot16/4+88\cdot1.95<175$.

### Applying a signed sum to concave powers

Let $\mathcal A$ denote the sum of evaluations at the active gaps $E-4j$ minus those at $E-\beta_j$. Its value on the identity is $J$. Put $\theta=(A-1)/(A+B)=227/3747$. The corrected functional

$$
 \mathcal B=\mathcal A+(A+B)b\,\delta_{\theta E}-Ab\,\delta_E
$$

annihilates the identity, where $\delta_x$ is evaluation at $x$. It is nonnegative on $z\mapsto\min(z,c)$ for every $0\le c\le E$. Indeed, for $c\le\theta E$ the second bound of (11) gives $\mathcal A(\min(z,c))\ge-Bbc$ by integrating the counts. For $c\ge\theta E$ this uncorrected value equals $J-J(E-c)\ge J-A(E-c)b$. The added terms compensate exactly for the lower bound on each side.

Interpolate $z^s$ linearly on the finite set of evaluation points together with $0$. For $0<s\le1$ it is there a nonnegative linear combination of the caps and the identity, by monotonicity of the slopes. For $0.97\le s\le1$ this gives

$$
W_s(E)-R_s(E)\ge bE^s\left(A-(A+B)\theta^s\right)>0.
$$

It suffices to check $247^{100}>3747^3\,227^{97}$ at the left endpoint. See [the general signed comparison](../../lean/Gpt/FlatDomainWideHigh.lean#L28) and [its application](../../lean/Gpt/FlatDomainWideHigh.lean#L103).

For $s\ge1$ the same finite interpolation with increasing slopes uses the identity and the functions $(z-c)_+$. The former has positive coefficient whenever the grid contains a positive point. The latter have signed values $J(E-c)\ge0$ by the prefix bound $S_k\ge2k(k+1)$. Strictness at $E>4$ thus follows from the case $s=1$. At $0<E\le4$ both responses vanish. The strict comparison of $W_s(E)$ with the integral follows by summing the decreasing function $(E-4x)_+^s$ at right endpoints. This proves part 2.

## 6. Common windows

We use the integer record argument of §8 of the companion derivation, based on [Goel, §9](https://hexagonmath.org/pdf/2612.09833v1), with new constants. For $E\ge16000$ we now have

$$
 D_*(E)\ge E\sqrt E/16,\qquad
 D_*(t)\le12.35 tD_*(E)/E\quad(0\le t\le E),\qquad
 E/4-\mathcal N(E)\le113D_*(E)/E .
\tag{12}
$$

The last inequality uses $64\cdot1.764<113$. Put

$$
R=D_*(64N),\qquad d_0=R/(2048N),\qquad
F(i)=D_*(4i)-4d_0i\quad(0\le i\le16N).
$$

Then $d_0\ge\sqrt N/64=8a_N$ and $F(16N)=31R/32$. For $i\le1.01N$, (12) gives $F(i)\le 12.35\cdot1.01R/16<0.78R$. Set $K=\lfloor897N/1000\rfloor$. For $N\ge2^{20}$ the cutoff $9K/8$ lies strictly between $1.008N$ and $1.01N$. For $i+1>9K/8$ we may apply (12) at $4i$ to obtain

$$
F(i+1)-F(i)\le4(i-\mathcal N(4i))+2-4d_0
\le4\cdot113\cdot12.35\cdot32d_0+2-4d_0\le180000d_0.
$$

The running maximum thus needs at least $(31/32-0.78)R/(180000d_0)>N/500$ record indices beyond the cutoff.

For such a record $x$ and $0\le m<x$ an integer, the secant slope of $R_1$ from $4m$ to $4x$ is at most $(x+m)/2-d_0$. For $x-d_0\le y\le x-1$ with $y\ge1$, take $m=\lceil y-c/4\rceil$ for $0\le c\le4y$. The slope is at most $y-c/8-2$, since $d_0\ge6$. For $c>0$, shifting the interval $[4y-c,4y]$ to start at $4m$ and extending its right endpoint to $4x$ can only increase the slope. The Weyl increment over the original interval is at least $c(y-c/8-1)$ by integrating $\lfloor t/4\rfloor\ge t/4-1$. This gives strict comparison of the capped sums, and at $c=0$ the secant gives the strict closed count comparison $\mathcal N(4y)\le y-2<\lfloor y\rfloor$. The power comparisons follow by the two interpolations above. This step uses [`Record.all_orders`](../../lean/Gpt/FlatDomainPhaseRecord.lean#L79).

We have $3r\le d_0$ and $375r\le N$. Every run $[x-3r,x-2r]$ lies in $[N,16N]$ and $[j,j+a_N]\subseteq[x-d_0,x-1]$ for each of its integers $j$. Setting $m=j+r$ in the secant gives $\mathcal N(4m)\le(x+m)/2-d_0<j$, proving the individual bound through the whole observation interval. Select a maximal set of records spaced more than $r$ apart. The runs are disjoint, and each retained record accounts for at most $2r+1$ original ones while contributing $r+1$ ranks. This proves part 3 and completes the proof. See [records](../../lean/Gpt/FlatDomainWideMarks.lean#L41), [whole intervals](../../lean/Gpt/FlatDomainWideMarks.lean#L107) and [selection](../../lean/Gpt/FlatDomainWideMarks.lean#L171).

## Verification and scope

The [source manifest](../../lean/series/wide.json) gives the build order after the companion derivation's sources, file hashes and declaration checks. The Lean entry point is [`Gpt.FlatDomainWideMain`](../../lean/Gpt/FlatDomainWideMain.lean). The proof of (2), the identification of the real min–max problem, the starting bounds (3) and the phase averages (4)–(6) have no planar-estimate parameter. The use of (1) is explicit in the final scalar and unitary theorems. All 18 listed axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. A premise in the type of a theorem is distinct from an axiom used to prove it.

This development imports no external proof of (1). Its interpretation in Goel's conventions still uses the paper argument for the coordinate identification and the smooth truncation in the loss. Neither the unqualified individual Pólya inequality at every rank nor the sharp circumference threshold follows here.
