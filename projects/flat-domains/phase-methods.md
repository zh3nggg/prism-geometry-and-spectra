# Phase minimization on opened covers

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This research manuscript has not undergone human peer review.

**Companion to [A different unitary phase at every rank](phases.md).** This file supplies the cover construction and the comparison arguments used there. The stronger theorem in that paper needs just the four estimates in (5) below. Here we retain a second proof under the additional discrete planar inequality and the earlier circumference condition.

## Abstract

On an infinite flat cylinder, minimize the $j$th variational Dirichlet eigenvalue of a fixed open set over the unitary phase around the cylinder. Repeat the minimization independently at every rank. The resulting list can lie below the spectrum for any one fixed phase. We give discrete Weyl inequalities for its Riesz means of all orders from $0.97$ onward when the squared circumference is at least $65$ times the area. In every rank interval $[N,16N]$ with $N\ge2^{20}$, at least $N/1000$ ranks belong to disjoint runs of length at least $\sqrt N/512$ on which the strict comparison holds on whole energy intervals for every nonnegative order. The same runs work for every finite unitary rank.

The argument combines a two-sided estimate for opened covers, an elementary scalar inequality for long strips and a finite comparison of signed sums. The Lean proof of the spectral theorem is conditional on two explicitly stated sets of **planar** inequalities from Goel's preprint. The geometric and variational transfers and the numerical deductions are proved in Lean. In particular, the scalar inequality and the exact reduction from arbitrary finite rank to the scalar envelope are unconditional.

## 1. The question and the result

Let $U$ be open on $(\mathbb R/P\mathbb Z)\times\mathbb R$ with $P>0$ and area $0<V<\infty$. We use the same letter for the periodic lift to the plane. Write $v=V/\pi$. For a unit complex number $a$ let $\lambda_j^a$ be the variational levels in increasing order with multiplicities, starting at $j=1$, obtained from the closure of the gradient form on smooth sections of compact support downstairs. On the cover these sections satisfy $u(x+P,y)=a u(x,y)$. Put

$$
\beta_j=v\min_{|a|=1}\lambda_j^a,\qquad
S_k=\sum_{j=1}^k\beta_j,\qquad
\mathcal N(E)=\#\{j:\beta_j\le E\}.
$$

For $s>0$ write $R_s(E)=\sum_j(E-\beta_j)_+^s$ and $W_s(E)=\sum_{j\ge1}(E-4j)_+^s$. At $s=0$ both sums mean **closed** counts. The minimum exists and $\beta_j\to\infty$ by §3. Physical energy $\Lambda$ corresponds to $E=v\Lambda$.

The order of the operations matters. At each energy the first Riesz mean of the envelope uses the maximum possible contribution separately for each summand. A comparison for a fixed phase, even one uniform in that phase, does not directly bound this larger sum. The minimizing phases at different indices can be coupled to a single planar domain in the low-energy window. For the entire spectrum we instead compare with an explicit finite family of phases.

**Theorem 1.** Suppose $P^2\ge65V$.

1. For every $k\ge12$,
   $$
   S_k\ge 2k(k+1)+0.15k\sqrt k.
   \tag{1}
   $$
   At every positive rank $S_k\ge2k(k+1)$.
2. For every $E>0$ and real $s\ge0.97$,
   $$
   R_s(E)\le W_s(E)<\frac{E^{s+1}}{4(s+1)}.
   \tag{2}
   $$
   The first inequality is strict for $E>4$.
3. For every integer $N\ge2^{20}$, set $a_N=\sqrt N/512$ and $r=\lceil a_N\rceil$. There are disjoint intervals of $r+1$ consecutive integers in $[N,16N]$, containing at least $N/1000$ integers altogether. For every integer $j$ in these intervals,
   $$
   \beta_j>4(j+a_N),\qquad R_s(4y)<W_s(4y)
   \quad(j\le y\le j+a_N,\ s\ge0).
   \tag{3}
   $$
   In particular the energy intervals in one run overlap. At its left endpoint the ordinary Pólya prediction is exceeded by more than $\sqrt N/128$ in normalized energy.

Here and throughout the paper the spectral assertions using planar estimates are relative to the inputs in §2. The result leaves the individual Pólya inequality at intervening ranks open.

**Theorem 2.** Let $d\ge1$ be an arbitrary finite rank. At each index $i\ge1$ choose a unitary holonomy, possibly depending on $i$, and let $y_i$ be $v$ times its $i$th level on $U$. The list need not be increasing. Its pointwise least possible value, simultaneously at all indices with this freedom of choice, is

$$
y_i^*=\beta_{\lceil i/d\rceil}.
\tag{4}
$$

This identity holds for every $P,V$. Thus the greatest possible closed count or Riesz sum of such a list is exactly $dR_s(E)$ for every $s\ge0$. In (2) the two comparison terms acquire a factor $d$. In (3) the same choices of intervals apply simultaneously to all $d$, all such lists, all $y$ and all orders, with upper bound $dW_s(4y)$. For every listed rank $j$ one also has $y_i>4(j+a_N)$ for all $i>d(j-1)$.

A horizontal band of height $h=P/65$ illustrates the distinction. Writing $a=\exp(i\theta)$, separation of variables gives $(\pi m/h)^2+((2\pi n+\theta)/P)^2$ for $m\ge1$ and $n\in\mathbb Z$. The first level has a unique minimizing phase $1$. The second level there is $(\pi/h)^2+4\pi^2/P^2$, whereas at $-1$ the first two levels coincide at $(\pi/h)^2+\pi^2/P^2$. No fixed phase attains both minima. In rank $d$ the first $d$ entries of the least list equal $\beta_1$ and the next $d$ equal $\beta_2$. Taking a single holonomy at every index gives an immediate special case. Nothing in (4) requires one holonomy to attain all minima.

The hypotheses allow disconnected open sets, unbounded vertical extent and arbitrary boundary. The holonomy is that of an ambient flat bundle. A planar Aharonov–Bohm problem has a different metric and operator. For related comparisons in that setting see [Levitin, Polterovich and Speciel](https://arxiv.org/abs/2610.40223) on bounded planar domains and [Li](https://arxiv.org/abs/2610.27707) on annuli. The independent minimizations here use both a fixed geometry and a common circumference.

## 2. Exactly which estimates are external

For a plane open set $X$ of finite positive area write $M_X(E)$ and $N_X(E)$ for the first mean and closed count of the levels $v\lambda_j(X)$. Here $v>0$ is an arbitrary common energy scale. Define

$$
\mathcal E_X(E)=|X|-\frac{8\pi v}{E^2} M_X(E),\qquad
\mathcal D_X(b)=\inf_{f}\int_X\left((1-f)^2+b|\nabla f|^2\right),
$$

where $f\in C_c^\infty(X,\mathbb R)$ and $0\le f\le1$. The formal hypothesis [`Euclidean`](../../lean/Gpt/FlatDomainPhasePlanar.lean#L56) collects the following inequalities for $b>0$, $0<t\le E$ and $s_E=v/(3E)$.

$$
\begin{aligned}
 \mathcal D_X(s_E)&\le\mathcal E_X(E)
        \le (1+6s_E/b)\mathcal D_X(b),\\
 |X|E/(4\pi v)-N_X(E)&\le32 E\mathcal D_X(s_E)/(4\pi v),\\
 N_X(t)-|X|t/(4\pi v)&\le44\sqrt{tE}\,\mathcal E_X(E)/(4\pi v).
\end{aligned}
\tag{5}
$$

The other hypothesis [`EuclideanDiscrete`](../../lean/Gpt/FlatDomainPhaseWindow.lean#L15) is $R_s^X(E)<W_s(E)$ for every $E>4$, $s\ge0.97$ with $v=|X|/\pi$. Both are uniform over all such plane sets. There is no input about a phase, a periodic set or a cover.

The paper sources are Dave Goel's [Theorem 3.2](https://hexagonmath.org/pdf/2612.09833v1#page=5), [Theorem 8.1](https://hexagonmath.org/pdf/2612.09833v1#page=14), [Lemma 5.1](https://hexagonmath.org/pdf/2612.09833v1#page=10) and [Theorem 7.1](https://hexagonmath.org/pdf/2612.09833v1#page=12), respectively. We cite the version at these page anchors. In dimension two the order-one and order-zero Weyl constants are $1/(8\pi)$ and $1/(4\pi)$. The frequency is $\sqrt{E/v}$. A lower bound on the strict count is also a lower bound on the closed count. In Lemma 5.1 dilate $X$ by $\sqrt{E/v}$ and use the relative threshold $t/E$, noting that the deficit is in area units. The constant $12+32\sqrt{2d/(d+2)}$ at $d=2$ is $44$. Theorem 7.1 applies already for $s\ge19/20$.

Goel's [repository](https://github.com/david44hello/paper_riesz_means_below_order_one) reports Lean verification of the relevant planar statements in the version-two numbering. The [registry](https://raw.githubusercontent.com/david44hello/paper_riesz_means_below_order_one/main/lean/RegistryChallenge.lean) uses real smooth test subspaces in Euclidean coordinates and an unrestricted smooth loss. Our levels use the complex closed gradient graph on $\mathbb R\times\mathbb R$. Our proofs contain no import of that repository. The following identification belongs to the paper argument.

The coordinate map is a measure-preserving linear equivalence. Passing from a form core to its closure preserves each min–max value by approximating the finitely many vectors of a trial basis in the form norm. The mass and energy matrices converge entrywise, so positive definiteness is preserved and the Rayleigh quotients converge uniformly on the coefficient sphere. Real and complex multiplicities agree by complexification of a real symmetric compact resolvent. For the loss, take real parts if necessary. For each fixed real smooth compact test compose with $p_\epsilon(r)=\int_0^r\eta_\epsilon(t)\,dt$, where $0\le\eta_\epsilon\le1$ is smooth, compactly supported in $(0,1)$ and tends to one there. This keeps compact support, does not increase the energy and sends the first term to that of clipping to $[0,1]$ by dominated convergence. The latter is no larger than the original first term. Density in the graph norm gives the same infimum over $H^1_0(X)$.

## 3. Minima, arbitrary rank and the initial window

The Lean form stores a wave and two distributional derivatives as three $L^2$ functions. A cylinder test is recorded on $(0,P]$ in the first variable. Extending the test by a second copy times its phase must agree on $(0,2P]$ with an ordinary smooth compact test on the lifted open set, including the derivatives. This is equivalent to the usual test description. Indeed the witness forces smooth matching at the interior seam and the translated copies match on open intervals. The support projects to a compact subset of $U$. Conversely a smooth compact test downstairs can be lifted and multiplied by a smooth cutoff equal to one on the two strips. Taking the closure gives the model used here and in the preceding cylinder development.

Write $L_i(a)=v\lambda_i^a$ and $\rho=v(\pi/P)^2$. Modulation by $\exp(itx)$ sends the closed test graph of phase $a$ into that of phase $a\exp(itP)$. The ordinary product rule and min–max give

$$
\sqrt{L_i(a\exp(itP))}\le\sqrt{L_i(a)}+\sqrt v\,|t|.
\tag{6}
$$

The reverse inequality for the difference of the two square roots follows by using $-t$. Thus each minimum is attained on a compact interval of frequencies. Every phase reaches any other with $|t|\le\pi/P$, so $L_i(b)\le H(\beta_i)$ where $H(t)=(\sqrt t+\sqrt\rho)^2$. Divergence at one fixed phase implies uniform divergence of the minima.

For a fixed $b$, the two target phases $b,-b$ can be reached from a minimizing phase with absolute frequencies summing to $\pi/P$. Squaring (6), adding and using Cauchy–Schwarz gives

$$
\sum_{i=1}^k \big(L_i(b)+L_i(-b)\big)
 \le2\big(S_k+\sqrt{\rho kS_k}+\rho k\big).
\tag{7}
$$

The formal proof takes the infimum directly before summing. The estimate uses only antipodal pairs and works for grids of either parity.

In a unitary eigenbasis the rank-$d$ form is a direct sum of $d$ scalar forms. If $m=\lceil i/d\rceil$, projection onto the first $m-1$ modes of every row uses fewer than $i$ dimensions. Consequently at least one row's $m$th level is no greater than the system's $i$th level. Conversely $d$ copies of a phase minimizing level $m$ supply $dm\ge i$ trial dimensions at this price. This proves (4). A finite sum up to $d\mathcal N(E)$ suffices for every choice and termwise monotonicity proves the assertion on sums. See [`realized`](../../lean/Gpt/FlatDomainPhaseRealize.lean#L46), [`Matrix.exact_min`](../../lean/Gpt/FlatDomainPhaseMatrix.lean#L75) and [`Matrix.optimum`](../../lean/Gpt/FlatDomainPhaseOrders.lean#L60).

For the first eleven ranks we use the earlier [simultaneous replacement theorem](../../lean/Gpt/FlatDomainTightQuota.lean#L134) with window $156$ in area times unscaled energy. The required cost is at most $65$ because the relevant integer arc count is at most $13$. Whenever $\beta_k\le49<156/\pi$, a single plane set of the same area has normalized first $k$ levels bounded above by the corresponding $\beta_i$. This follows by using the phases in the same window and then taking the infimum at every rank. Thus the planar discrete input supplies a strict comparison on any active prefix of this size. In particular $\beta_1>4$ and $S_k\ge2k(k+1)$ for $k\le11$. For $k=1$ the first assertion uses strictness at every $E>4$ and the single Weyl term on $4<E<8$. For larger $k$ use the first mean at $4k$. If $\beta_k>49$ instead, induction works since $4k\le44$. This argument is [`seed`](../../lean/Gpt/FlatDomainPhaseWindow.lean#L49) and the `Small` section of [PhaseConclusion](../../lean/Gpt/FlatDomainPhaseConclusion.lean).

## 4. A uniform estimate for opening a long cover

For $q\ge2$ write $X_q=U\cap((0,qP)\times\mathbb R)$, $M_q=M_{X_q}$ and $\xi_b=a\exp(2\pi i b/q)$ for $0\le b<q$. The scale stays $v$, so $|X_q|=q\pi v$. Let $M_\xi$ be the first mean at phase $\xi$. The next estimate is unconditional and holds for every $P$.

**Proposition 3.** For all $E\ge0$ and all $a$,

$$
0\le A_q^a(E)-M_q(E)\le C(E),\qquad
 A_q^a(E)=\sum_{b=0}^{q-1} M_{\xi_b}(E).
\tag{8}
$$

The bound depends on the one-period problem and $E$. In particular it is independent of $q$ and $a$.

Here are details of both inequalities. If a finite family $u_i$ in a form domain has Bessel bound $B$, meaning $\sum_i|\langle u_i,w\rangle|^2\le B\|w\|^2$ for all $w$, then

$$
 \sum_i(E\|u_i\|^2-v\|\nabla u_i\|^2)\le B M(E).
\tag{9}
$$

Project onto all modes of normalized energy at most $E$. The orthogonal remainders contribute nonpositively by the next variational price. The projected terms are bounded using the Bessel inequality at each such mode. This is the finite-flag [trace estimate](../../lean/Gpt/FlatDomainPhaseTrace.lean#L99).

Fold a test on $X_q$ into one cell by
$$
 F_\xi u(x,y)=\sum_{j=0}^{q-1}\overline{\xi}^{\,j}u(x+jP,y),\qquad 0<x\le P.
$$

It lies in the phase-$\xi$ domain. To check the seam on the second cell use the displayed sum, now defined everywhere by zero extension of $u$, together with the extra term $\xi u(x-P,y)$. This produces the two-cell witness. The same formula holds for the two derivatives and passes to the graph closure. For each $\xi$, folding an orthonormal family gives Bessel bound $q$ because the adjoint places $q$ disjoint phased copies of a one-cell wave. Fourier orthogonality also gives $\sum_b\|F_{\xi_b}u\|^2=q\|u\|^2$ and the derivative identities. Apply (9) in each row to the folded active planar family. Summing and dividing by $q$ proves $M_q\le A_q^a$. See the [seam](../../lean/Gpt/FlatDomainPhaseSeam.lean#L139), [finite Parseval identity](../../lean/Gpt/FlatDomainPhaseGrid.lean#L101) and [reverse comparison](../../lean/Gpt/FlatDomainPhaseReverse.lean#L86).

In the other direction choose a smooth increasing ramp $f$ that equals zero up to $P/4$ and one from $3P/4$ onward, and set $\psi(x)=f(x)-f(x-P)$. Then $\psi$ is supported strictly inside $(0,2P)$ and $\psi(x)+\psi(x+P)=1$ on $[0,P]$. Apply $\psi$ to a two-cell witness. Sum its translates by $jP$ with factors $\xi^j$ for $0\le j<q-1$. The result is a planar trial wave on $X_q$. In one-cell coordinates the multipliers are $f$ on the first cell, $1-f$ on the last and one at each interior position, in addition to the phase factors. The gradients satisfy the same decomposition with the product rule. This follows on the graph closure by continuity of the [two-cell operation](../../lean/Gpt/FlatDomainPhasePatch.lean) and [finite sum](../../lean/Gpt/FlatDomainPhaseSpread.lean#L76).

Start from the orthonormal active modes in every phase. Regard the whole opened family as a single planar family. For arbitrary $w$ on the cover, first split $w$ into cells and apply the same real multipliers to those pieces. Pairing with an opened mode is pairing the original mode with a Fourier transform of these pieces. Bessel in each row, then Parseval across the rows, gives [Bessel bound $q$](../../lean/Gpt/FlatDomainPhaseSignals.lean#L88), since all the cell multipliers are contractions.

For a normalized mode $u$ with $v\|\nabla u\|^2=\lambda\le E$ write $J$ for multiplication by $\psi$ on its first cell. Choose $M\ge1$ bounding the mask and both of its partial derivatives. Then

$$
\|\nabla Ju\|^2\le2M^2(\|\nabla u\|^2+2),\qquad
\|\nabla Ju\|^2+\|\nabla(u-Ju)\|^2
\le 2\|\nabla u\|^2+6M^2(\|\nabla u\|^2+2).
$$

The opened mass is at least $q-2$, so the contribution to (9) is at least $q(E-\lambda)-[2E+6M^2(E+2v)]$. There are at most $q\mathcal N(E)$ starting modes. Application of (9) and division by $q$ prove (8) with $C(E)=\mathcal N(E)[2E+6M^2(E+2v)]$. See [the boundary cost](../../lean/Gpt/FlatDomainPhaseBudget.lean#L48) and [the forward comparison](../../lean/Gpt/FlatDomainPhaseForward.lean#L58).

## 5. The scalar estimate on the cover

**Proposition 4.** For $P>4\sqrt v$, every $q\ge1$ and every smooth nonnegative $g$ of compact support inside $X_q$,

$$
 2\int g\le\sqrt v\int|\nabla g|.
\tag{10}
$$

All integrals in (10) are over the plane. The constant is sharp, as smooth approximations of the indicator of an embedded disk of radius $\sqrt v$ show. The circumference restriction is sufficient. For a horizontal band of area $\pi v$ per period the perimeter-to-area ratio of a long opened strip tends to $2P/(\pi v)$, so an estimate valid uniformly in $q$ would fail when $P<\pi\sqrt v$. No optimal circumference is asserted.

The proof is related to the triangular rearrangement behind the Knothe map, illustrated in [Figalli, Maggi and Pratelli, pp. 4–6, Figure 1.1](https://people.math.ethz.ch/~afigalli/papers-pdf/A-mass-transportation-approach-to-quantitative-isoperimetric-inequalities.pdf#page=5). Only the vertical coordinate is transported. Horizontal variation is estimated on a circle, where a section filling the whole period calls for a separate argument.

Fix $0<k<1/\sqrt v$ with $kP>4$. Choose a continuous function $\chi$ of compact support in $U$, taking values in $[0,1]$ and equal to one on the union of the translates of $\operatorname{supp}g$ by $(-jP,0)$ for $0\le j<q$. This is a finite union of compact sets in $U$. The width $w(y)=\int_0^P\chi(x,y)\,dx$ is continuous and $\int w\le V$. With $G(t)=\int_{-1}^t 2\sqrt{1-z^2}\,dz$ for $-1\le t\le1$, define

$$
 G(T(y))=k^2\int_{-\infty}^y w(z)\,dz +\frac{\pi-k^2V}{2},
 \qquad B(y)=\sqrt{1-T(y)^2}.
$$

Since $G(1)=\pi$ and $k^2V<\pi$, the right side stays in $(0,\pi)$. Thus $T$ is continuously differentiable, $B>0$ and $2BT'=k^2w$.

At a fixed height write $m=\int_\mathbb R g(x,y)\,dx$ and $h=\int_\mathbb R |g_x(x,y)|\,dx$. We claim

$$
 2km\le Bh+T'm.
\tag{11}
$$

If $\chi$ is one on the entire horizontal period, then $w=P$ and $T'\ge k^2P/2>2k$. Here the sign of $g$ matters. Otherwise $F(x)=\sum_{j=0}^{q-1}g(x+jP,y)$ on $[0,P]$ has equal endpoint values and vanishes at some $z$ with $\chi(z,y)<1$. Integrate the derivative on both arcs from $z$ to $x$ to get $2F(x)\le\int_0^P|F'|\le h$. Since $F=0$ wherever $\chi<1$, this yields $2m\le wh$. If $w=0$ then $m=0$. Otherwise (11) follows from $2B/w+k^2w/(2B)\ge2k$.

Integrate in $y$ and use integration by parts on $T'g$. The integrand on the right becomes $B|g_x|-Tg_y\le|\nabla g|$. Let $k$ increase to $1/\sqrt v$. This proves (10). The critical steps are [the inverse disk coordinate](../../lean/Gpt/FlatDomainPhaseDisk.lean#L97), [width control](../../lean/Gpt/FlatDomainPhaseWidth.lean#L25), [the two arcs](../../lean/Gpt/FlatDomainPhaseArc.lean), [the fiber inequality](../../lean/Gpt/FlatDomainPhaseFiber.lean#L110) and [integration by parts](../../lean/Gpt/FlatDomainPhaseFlux.lean#L96).

Apply (10) to $g=2f-f^2$ for a test in the scalar loss. With $A=\int_{X_q}(1-f)^2$ and $C=\int_{X_q}|\nabla f|^2$, completion of a square gives $2(|X_q|-A)\le tA+vC/t$ for every $t>0$. Use $t=\sqrt{1+3E}-1$ to conclude

$$
 \mathcal D_{X_q}(v/(3E))\ge \frac{2|X_q|}{1+\sqrt{1+3E}}.
\tag{12}
$$

Both [`Scalar.cheeger`](../../lean/Gpt/FlatDomainPhaseCheeger.lean#L14) and [`Scalar.scalar_lower`](../../lean/Gpt/FlatDomainPhaseLoss.lean#L78) are proved without any of the planar spectral inputs.

## 6. Passing to the envelope

Write $M=R_1$, $D_q(E)=E^2/8-M_q(E)/q$ and $D_*(E)=E^2/8-M(E)$. The area formula gives $\mathcal E_{X_q}(E)=8q\pi v D_q(E)/E^2$. By (5) and (12), $0\le D_q(E)\le E^2/8$. Take a limit $D$ along a fixed ultrafilter on $q\to\infty$ at all positive energies simultaneously. No assertion about its uniqueness is needed. The following six estimates suffice, with $0<t\le E$ for the scale estimate and $0\le t<E$ for the last inequality.

$$
\begin{aligned}
 D(E)&\le E^2/8-kE+S_k+\sqrt{\rho k S_k}+\rho k &&(k\ge0),\\
 D_*(E)&\le D(E),\\
 D(E)&\ge E^2/(4(1+\sqrt{1+3E})),\\
 D(t)&\le 7t D(E)/E,\\
 E/4-\mathcal N(E)&\le 64D(E)/E,\\
 \mathcal N(t)&\le t/4+(H(E)-E)/4+88D(H(E))/H(E).
\end{aligned}
\tag{13}
$$

For the first line use (7) for each row in the two grids with origins $1$ and $-1$. In each row the first mean dominates the contribution of any initial $k$ levels, even if some terms are negative. Average the two lower bounds and apply (8). For the second, every phase has first mean at most $M(E)$ and $M_q\le A_q^a$. The next two lines are (12) and (5), using test scale $v/(3E)$ at both energies in the upper estimate. More precisely $D_q(t)\le(6+t/E)(t/E)D_q(E)$.

For the counts no deletion of trial vectors is necessary. For any ordered list with first mean $m$ and closed count $n$, at $u<s$ we have

$$
 (s-u)n(u)\le m(s)-m(u)\le(s-u)n(s).
$$

Choose $E<s<\beta_{\mathcal N(E)+1}$. Every row counts at most $\mathcal N(E)$ at $s$. Apply the inequalities to the planar mean and the row means, and (8) at $E$ and $s$. This gives $N_{X_q}(E)\le q\mathcal N(E)+C(E)/(s-E)$. For the reverse comparison set $T=H(t)$ and $s=t+H(E)-E$. Since $\rho>0$, $T<s\le H(E)$. By (6), each row counts at least $\mathcal N(t)$ at $T$. The same secants now give $q\mathcal N(t)\le N_{X_q}(s)+C(s)/(s-T)$. Apply (5) and use $\sqrt{sH(E)}\le H(E)$. Dividing by $q$ and passing to the limit proves the last two lines of (13), including thresholds at multiple eigenvalues. See [the two secants](../../lean/Gpt/FlatDomainPhasePass.lean#L70) and [the common limit](../../lean/Gpt/FlatDomainPhaseLimit.lean#L51).

## 7. The quantitative comparison

We include the numerical details because a loss in the passage from one phase to many can change the range of orders. All finite decimals in this argument are exact rationals. The abstract input is the six estimates (13) with $0\le\rho\le1/20$, and the initial window in §3. Our geometric hypothesis ensures these since $\rho=\pi V/P^2\le\pi/65$ and $P>4\sqrt v$.

### Prefixes

For $k\ge12$ a stronger conclusion than (1) is

$$
 S_k\ge 2k(k+1)+k b_k,\qquad b_k=0.82\sqrt{k+1}-2.39.
\tag{14}
$$

To see this set $E=4(k+1)$. The lower bound on $D$ in (13) is $(k+1)(\sqrt{1+12(k+1)}-1)/3$, at least $(k+1)(1.15\sqrt{k+1}-1/3)$. Were (14) false, $b_k\le0.1(k+1)$ would give $S_k\le2.1(k+1)^2$. Hence $\sqrt{\rho k S_k}+\rho k\le(k+1)(0.33\sqrt{k+1}+0.05)$. Substitution in the first line of (13) gives

$$
 S_k-2k(k+1)\ge(k+1)(0.82\sqrt{k+1}-2-1/3-0.05)> k b_k,
$$

a contradiction. We use $b_k\ge0.15\sqrt k$, $b_k\ge0.70\sqrt k$ for $k\ge1000$ and $b_k>0.022k+0.1$ for $12\le k<1000$. The last bound follows by setting $u=\sqrt{k+1}\in[3.6,32]$ and checking a concave quadratic at both endpoints. These estimates are in [PhasePrefix](../../lean/Gpt/FlatDomainPhasePrefix.lean#L74).

In particular $M(E)\le W_1(E)$ by maximizing $kE-S_k$. Write $J(E)=W_1(E)-M(E)$. For $k=\mathcal N(E)$ and $E\ge0$ the elementary identities give

$$
 2(E/4-k)^2\le D_*(E),\qquad
 J(E)\le D_*(E)\le J(E)+E/2,\qquad
 S_k\le J(E)+2k(k+1).
\tag{15}
$$

### Fewer than one thousand active ranks

Fix $4<E$, $0.97\le s\le1$ and put $\delta=1-s$. If $k=\mathcal N(E)$ is zero the comparison is strict. If $1\le k\le11$ and $\beta_k\le49$, use the plane set of §3. In the remaining cases with $1\le k<1000$,

$$
 M(E)\le kE-2k(k+1)-k(0.022k+0.1).
$$

For $k\le11$ this follows from $S_{k-1}\ge2(k-1)k$ and $\beta_k>49$. Otherwise use (14).

Put $p(z)=z(1-z)+z(1-z)^2/4$. For $0\le z\le1$ we have

$$
 z+\delta p(z)\le z^s\le(1-0.295\delta)z+0.511\delta.
$$

For the lower bound use $-\log z\ge1-z+(1-z)^2/4$ and the tangent bound for the exponential, with zero handled separately. For the upper bound take the tangent to $z^s$ at $1/2$ and use $2^\delta\le1+0.705\delta$ by convexity and the endpoint at $0.03$. The endpoint comparison is verified by raising to power $100$.

Apply the upper bound to actual gaps divided by $E$ and the lower bound to the Weyl gaps divided by $E$. With $x=E/4$, $m=\lfloor x\rfloor$,

$$
 \sum_{i=1}^m p(1-i/x)\ge 3x/16-1/4 .
$$

Indeed after multiplication by $16x^3$ the difference is, for $u=x-m$,

$$
 m^2(4m-3)+um[m(22-10u)-2]+mu^2(20-12u)+u^3(4-3u)\ge0 .
$$

Writing $y=E-4k$ and $A=W_1(E)-kE+2k(k+1)$, a lower bound for $E^{1-s}(W_s(E)-R_s(E))$ is therefore

$$
 A+(1-0.295\delta)k(0.022k+0.1)
 +\delta\left[-0.704k^2-1.59k+(0.159k-1/4)y+3y^2/64\right].
\tag{16}
$$

Here $A\ge0$ and $A\ge y^2/8$ for $y\le0$ by the explicit Weyl sum. Completing a square for $y\le0$ and using $-y/4+3y^2/64\ge-1/3$ for $y\ge0$ shows that the $y$ terms together with $A$ cost at most $0.06(\delta k)^2+\delta/3$. Even replacing $1-0.295\delta$ by $0.99$ leaves (16) positive for $k\ge1$, $\delta\le0.03$. See [the tangent](../../lean/Gpt/FlatDomainPhaseEntropy.lean#L50), [the cubic sum](../../lean/Gpt/FlatDomainPhaseCubic.lean#L26) and [the comparison](../../lean/Gpt/FlatDomainPhaseMid.lean#L43).

### Large ranks and signed sums

Assume now $E\ge8000$ **or** $k=\mathcal N(E)\ge1000$. Write $J=J(E)$. The following bounds hold simultaneously.

$$
 E\ge2000,\qquad
 J\ge\max\{0.70k\sqrt k,\ 22k,\ 4E,\ E\sqrt E/16\}.
\tag{17}
$$

For $k\ge1000$, (14) and (15) give the first two bounds on $J$, and $kE\ge S_k$ gives the energy bound. If $E\le5k$, use $\sqrt5<2.24$ to get the last two bounds. When $5k\le E$, (15) gives $J\ge E^2/400$, sufficient for those two bounds at $E\ge2000$. If $k<1000$ and $E\ge8000$, this latter estimate covers all four bounds directly.

The phase terms $\sqrt{\rho k S_k}+\rho k$ are at most $0.475J$. Indeed $\rho k S_k\le k(J+2k(k+1))/20$ and (17) bounds this by $(0.47J)^2$. Also $D_*(E)\le1.125J$. Apply (13) at $E$ and $H=H(E)$, using the same $k$ at both energies. Since $0\le H-E\le0.45\sqrt E\le0.225\sqrt J$ and $E/4-k\le0.75\sqrt J$, we obtain

$$
 D(E)\le1.6J,\qquad
 D(H)\le1.6J+(H-E)(E/4-k)+(H-E)^2/8\le1.78J.
$$

Consequently, for $0\le t<E$ and $b=J/E$,

$$
 J(t)\le D_*(t)\le 11.2tb,\qquad \mathcal N(t)-\lfloor t/4\rfloor\le160 b.
\tag{18}
$$

For the count use $1+(H-E)/4+88D(H)/H$ and $b\ge4$, $\sqrt E\le16b$. The first inequality holds also at $t=E$.

Consider the signed sum $\mathcal A$ of point evaluations at the active Weyl gaps minus those at the active actual gaps at $E$. Thus $\mathcal A(z)=J$ for the identity function. Add two point evaluations to form

$$
 \mathcal B=\mathcal A+171.2 b\,\delta_{r}-11.2 b\,\delta_E,\qquad r=51E/856.
$$

Here $\delta_u$ means evaluation at $u$. This choice gives $\mathcal B(z)=0$ and $\mathcal B(\min(z,c))\ge0$ for every $c\in[0,E]$. For $c\le r$ the integrated count difference is at least $-160bc$ by (18). For $c\ge r$ the uncorrected capped sum equals $J-J(E-c)\ge J-11.2(E-c)b$. Both expressions give the required signs.

For a finite set of points, linearly interpolate a concave increasing function vanishing at zero. Its nonincreasing slopes express the interpolant as a nonnegative combination of the caps and the identity. Apply this to $z^s$ with $0.97\le s\le1$. We get

$$
 W_s(E)-R_s(E)\ge bE^s\big[11.2-171.2(51/856)^s\big]>0.
$$

The final inequality is exact at $s=0.97$ by raising to power $100$, and the bracket increases thereafter. For $s\ge1$ interpolate instead with nondecreasing slopes, using the identity and the functions $(z-c)_+$. Their signed sums are $J(E)$ and $J(E-c)$, with the first term strictly positive for $E>4$. This proves the first inequality of (2). The second follows by comparing the decreasing Weyl summand with its integral on consecutive unit intervals. See [the shifted estimate](../../lean/Gpt/FlatDomainPhaseRate.lean#L164), [the signed caps](../../lean/Gpt/FlatDomainPhaseFraction.lean#L28) and [the abstract conclusion](../../lean/Gpt/FlatDomainPhaseConclusion.lean#L184).

## 8. Common intervals at all orders

The record argument adapts the method of [Goel, §9](https://hexagonmath.org/pdf/2612.09833v1). We work at integer points throughout and use the same record for every real energy and every order in a run.

For $E\ge8000$, (13), (17) and (18) imply

$$
 D_*(E)\ge E\sqrt E/16,\qquad
 D_*(t)\le11.2tD_*(E)/E\quad(0\le t\le E),\qquad
 E/4-\mathcal N(E)\le103D_*(E)/E .
\tag{19}
$$

Fix $N\ge2^{20}$ and put $R=D_*(64N)$, $d=R/(1024N)$, $F(i)=D_*(4i)-4di$ for $0\le i\le16N$. The letter $d$ in this section denotes a real slope. Then $d\ge\sqrt N/32=16a_N$ and $F(16N)=15R/16$. For $8i\le9N$, (19) gives $F(i)\le0.79R$. For $9N<8(i+1)$ the step size is bounded above by

$$
 F(i+1)-F(i)\le4(i-\mathcal N(4i))+2-4d\le75000d
$$

using $D_*(4i)/(4i)\le11.2\cdot16d$ and (19). Each increase of the running maximum occurs at an integer record $x$ with $F(x)\ge F(j)$ for all $j\le x$. The increase after $9N/8$ requires at least $(15/16-0.79)R/(75000d)\ge N/500$ such records.

Take any one of these records. For each integer $m<x$, the secant slope of $M$ between $4m$ and $4x$ is at most $(x+m)/2-d$. If $x-d\le y\le x-1$ and $0\le c\le4y$, put $m=\lceil y-c/4\rceil$. Then $m<x$ and the secant slope is at most $y-c/8-2$, since $d\ge6$. Convexity, first shifting an interval of length $c$ to the right and then enlarging its right endpoint, gives

$$
 M(4y)-M(4y-c)\le c(y-c/8-2).
$$

The corresponding Weyl increment is at least $c(y-c/8-1)$ by summing or integrating the floor function. At $c=0$ use the secant directly to obtain $\mathcal N(4y)\le y-2$. Thus the closed count comparison is strict. Positive powers up to one follow by the cap interpolation of §7, and all larger powers by the same tail interpolation, since $M\le W_1$ everywhere and $M(4y)<W_1(4y)$.

Every integer $j\in[x-3r,x-2r]$ satisfies $[j,j+a_N]\subset[x-d,x-1]$. At $m=j+r$ the record secant also gives $\mathcal N(4m)\le(x+m)/2-d<j$, proving the strict lower bound on $\beta_j$ through the right endpoint. All the indicated runs lie in $[N,16N]$ since $24r\le N$. Take a maximal subset of records spaced more than $r$ apart. Each retained point accounts for at most $2r+1$ records and contributes $r+1$ disjoint ranks, giving at least $N/1000$ ranks altogether. The selected records are independent of every later choice of rank, phase, energy and order. The relevant proofs are [`Growth.many`](../../lean/Gpt/FlatDomainPhaseMarks.lean#L56), [`Record.all_orders`](../../lean/Gpt/FlatDomainPhaseRecord.lean#L79) and [`blocks`](../../lean/Gpt/FlatDomainPhaseBlocks.lean#L60).

## Verification and limitations

The [source manifest](../../lean/series/phase.json) lists 45 additions, 5,238 lines and 14 axiom queries in build order. The entry is `Gpt.FlatDomainPhaseOrders`. In the table, names are relative to `FlatContainers.Phase`. Index $i$ in `Ladder.z` corresponds to rank $i+1$.

| Statement | Lean declaration | Additional spectral inputs |
|---|---|---|
| Exact scalar minima and least matrix list | [`realized`](../../lean/Gpt/FlatDomainPhaseRealize.lean#L46), [`Matrix.exact_min`](../../lean/Gpt/FlatDomainPhaseMatrix.lean#L75) | None |
| Any sequence of finite-dimensional unitary maps gives an available list | [`Matrix.includes`](../../lean/Gpt/FlatDomainPhaseMatrix.lean#L89) | None |
| Greatest matrix response, closed count included | [`Matrix.optimum`](../../lean/Gpt/FlatDomainPhaseOrders.lean#L60) | None |
| Two-sided estimate on opened covers | [`Cells.reverse`](../../lean/Gpt/FlatDomainPhaseReverse.lean#L86), [`Cells.forward`](../../lean/Gpt/FlatDomainPhaseForward.lean#L58) | None |
| Scalar estimate and variational loss | [`Scalar.cheeger`](../../lean/Gpt/FlatDomainPhaseCheeger.lean#L14), [`Scalar.scalar_lower`](../../lean/Gpt/FlatDomainPhaseLoss.lean#L78) | None |
| Six comparisons for the physical envelope | [`bridge`](../../lean/Gpt/FlatDomainPhaseMain.lean#L34) | `Euclidean` |
| Theorem 1 | [`Small.low`](../../lean/Gpt/FlatDomainPhaseConclusion.lean#L136), [`comparison`](../../lean/Gpt/FlatDomainPhaseMain.lean#L39) and [`Comparison`](../../lean/Gpt/FlatDomainPhaseConclusion.lean#L22) | `Euclidean` and `EuclideanDiscrete` |
| Arbitrary choices at every rank | [`Matrix.global`](../../lean/Gpt/FlatDomainPhaseOrders.lean#L72), [`Matrix.simultaneous`](../../lean/Gpt/FlatDomainPhaseOrders.lean#L86) | `Euclidean` and `EuclideanDiscrete` |

The local Lean 4.37.1 run and combined entry check returned only `propext`, `Classical.choice` and `Quot.sound` on the 14 queries. Hypotheses passed as arguments are visible in the theorem types and do not appear in an axiom list. The argument identifying the two plane conventions in §2, the usual geometric interpretation of the closed strip graph and the disk and band examples are paper arguments. The two manuscripts received a separate AI review, including a check of the match to the planar estimates. That reviewer also suggested the averaging approach used in the stronger theorem. The order $0.97$, circumference threshold, density and run lengths are sufficient constants.
