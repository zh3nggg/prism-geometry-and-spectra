# When Dirichlet spectra on a flat cylinder become planar

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This manuscript has not undergone human peer review.

## Abstract

Fix an area $V$ and a positive integer $n$. On an infinite flat cylinder of circumference $P$ with $P^2\ge 21Vn$, every open set has a single equal-area planar replacement that decreases or preserves the first $dn$ Dirichlet eigenvalues for **every** ambient unitary holonomy of **every** complex rank $d$. The replacement fits in a square of side less than $\sqrt{21Vn}$. We give a smaller explicit threshold, including its endpoint.

Now test any nonempty subfamily of these levels. Whenever no competitor strictly lowers them all, the cylinder can be slit along a missing fibre. Opening it preserves the spectrum at every rank and holonomy, including all higher, untested levels. The sets of full spectral profiles of such domains agree on the cylinder, in the plane and in the square. In particular at most $n$ untwisted scalar tests suffice to identify exactly the same weakly minimal cylindrical domains. A quantitative form bounds the area in a common strip by the best simultaneous relative improvement. A further argument on paper gives a positive strip width even at the comparison endpoint. The proof uses a geometric cut shared by all eigenspaces, an equal-area packing argument and a shifted comparison of Riesz means.

## 1. What is being compared?

Let $C_P=(\mathbb R/P\mathbb Z)\times\mathbb R$. We use open sets of area $V\in(0,\infty)$, allowing disconnected sets, infinite extent and arbitrary boundary. Denote a cylindrical set and its periodic lift by $U$. Area on the lift is measured in one cell. Given a unitary $A$ on a complex Hilbert space of dimension $d\ge1$, use the ordinary gradient with

$$
u(x+P,y)=A u(x,y).
$$

Take the Dirichlet closure of smooth sections compactly supported in the open set on the cylinder. The holonomy comes from the ambient cylinder. In particular there is no independent twist around a hole in $U$. Write $\lambda_j^A(U)$ for the variational levels, numbered from 1 with multiplicities. Denote scalar planar levels by $\lambda_i(Y)$.

A **probe** $q=(A,j)$ has effective index $i(q)=\lceil j/d\rceil$. Use the dimensionless values

$$
p_q(U)=V\lambda_j^A(U),\qquad p_q(Y)=V\lambda_{i(q)}(Y)
$$

on the cylinder and plane respectively. In the plane the trivial bundle repeats each scalar level $d$ times. A **full profile** is the function $p$ on *all* probes. One can index the probes by finite lists of eigenphases and an integer, as explained in §2.

Why should the distinction between holonomies disappear? On a band $0<y<h$ wrapping around the cylinder, separation of variables gives the lowest level at phase $e^{i\theta}$ as

$$
\pi^2/h^2+P^{-2}\operatorname{dist}(\theta,2\pi\mathbb Z)^2.
$$

Even the first level detects the twist. At the opposite extreme, if $U$ misses a whole vertical fibre, the twist can be removed from its entire Dirichlet form. The question is whether competition at just a few spectral levels can force this second situation.

For a nonempty family $J$ of probes, call $U$ **weakly minimal** in a given class if no other member $W$ satisfies $p_q(W)<p_q(U)$ for **every** $q\in J$. The inequalities must all be strict. Competitors always have the same area. Write $\mathcal F_J$ for the set of full profiles of these domains, with the class indicated as an argument. Put $Q_L=(0,L)^2$. Throughout, the square class consists of open subsets of $Q_L$ of area $V$.

**Verification convention.** **L** marks results proved in the linked Lean sources, with the translation between the form model and the usual smooth-section description explained in §2. **P** marks deductions made here on paper, including applications of external existence results. The following constants will recur.

$$
\begin{aligned}
D&=\frac{13}{3}\left(1+\frac{10}{3\sinh^2(9/4)}\right)
       =4.989688\ldots<5,\\
k(E)&=\lfloor E/12\rfloor,\qquad N(E)=\lceil E/12\rceil,\\
a_n&=\left\lfloor\frac{21n}{5}\right\rfloor,\qquad
H_n=12a_n,\qquad L_n=\sqrt{DVa_n}<\sqrt{21Vn}.
\end{aligned}
\tag{1}
$$

### Theorem 1. One replacement and equality of full profiles (L)

Let $n\ge1$ and $P\ge L_n$.

**Replacement.** For each cylindrical $U$ there exists **one** planar $Y\subset Q_{L_n}$ of area $V$ with $V\lambda_n(Y)\le H_n$ and

$$
p_q(Y)\le p_q(U)\qquad(i(q)\le n).
\tag{2}
$$

The comparison is strict for each such $q$ if $U$ meets every vertical fibre. It is also strict at any such $q$ with $p_q(U)>H_n$. For planar input the square replacement needs no period assumption. In this case $V\lambda_n(U)>H_n$ gives strict improvement of the whole prefix.

**Full profiles.** Let $J$ be any nonempty family with $i(q)\le n$ on $J$. Then

$$
\mathcal F_J(C_P)=\mathcal F_J(\mathbb R^2)=\mathcal F_J(Q_{L_n}).
\tag{3}
$$

Every weakly minimal $U$ on $C_P$ misses some fibre $x=b$. The slit $Y_b=U\cap\{b<x<b+P\}$ is a planar weak minimizer with the same full profile, $V\lambda_n(Y_b)\le H_n$, at most $n$ connected components and

$$
\sum_{X\text{ component of }Y_b}\operatorname{diam}X\le L_n .
\tag{4}
$$

The diameters are Euclidean. The distances between components can be arbitrarily large. Formula (3) includes the values at all $j>dn$ and at holonomies absent from $J$. Formula (2) for arbitrary inputs only compares the stated prefix.

[Planar comparison](../../lean/Gpt/FlatDomainRiseCap.lean#L99) · [all probes](../../lean/Gpt/FlatDomainRiseCap.lean#L111) · [arbitrary unitary operators](../../lean/Gpt/FlatDomainRiseCap.lean#L137) · [opening a minimizer](../../lean/Gpt/FlatDomainRiseCap.lean#L208) · [full profiles](../../lean/Gpt/FlatDomainRiseCap.lean#L258)

### Corollary 2. Finite tests identify the actual minimizers (P)

Let $I=\{i(q):q\in J\}$. In Theorem 1, replacing $J$ by the scalar untwisted probes of indices in $I$ leaves the set of weakly minimal cylindrical **domains** unchanged.

Indeed, in the plane the two strict domination tests agree on every pair. Their planar full-profile sets coincide, so (3) identifies the cylindrical full-profile sets too. Weak minimality of an attained profile depends only on its values. Taking inverse images under the same full-profile map on cylindrical domains proves the assertion. This does not require the values at equal effective indices to agree on a general input, as the band example illustrates.

### Theorem 3. A closed energy window (L)

Let $E\ge18$ and $P^2\ge DVN(E)$. For every cylindrical $U$, one planar $Y$ of area $V$ in the square of side $L=\sqrt{DVk(E)}$ satisfies

$$
p_q(Y)\le p_q(U)\qquad\text{for every }q\text{ with }p_q(U)\le E,
\tag{5}
$$

strictly throughout this range if every fibre meets $U$. For plane input one may preserve every scalar level or strictly improve the entire nonempty in-window prefix.

For nonempty $J$, retain in each $\mathcal F_J$ only profiles satisfying $p_q\le E$ on $J$. These filtered sets coincide for $C_P,\mathbb R^2,Q_L$. The slit conclusion holds with the diameter sum at most $L$ and the component count at most the number of scalar levels of the slit through $E/V$, **including** ties. No uniform index bound on $J$ is required. If $I$ is unbounded, the common filtered set is empty by planar spectral divergence.

[Planar endpoint](../../lean/Gpt/FlatDomainTightAttain.lean#L42) · [unitary comparison](../../lean/Gpt/FlatDomainTightQuota.lean#L284) · [profiles](../../lean/Gpt/FlatDomainFoldEquality.lean#L26) · [component count](../../lean/Gpt/FlatDomainRiseCap.lean#L303)

In §6 we bound the cost of occupying every strip of a fixed width. The estimate applies to a whole family at once. Section 7 explains why a smaller period suffices for individual infima.

### Context

In Euclidean space, Mazzoleni and Pratelli give a simultaneous replacement inside a cube for a spectrally bounded prefix and also use a reference domain for high energies. [Proposition 2.1 and proof of Theorem A](https://arxiv.org/pdf/1112.0203#page=5). Bucur and Mazzoleni give a bounded-diameter replacement for every level in a window, with perimeter control as well. [Theorem 1.1](https://arxiv.org/pdf/1410.5179#page=2). We give explicit dimensions for the square and compare one domain against an entire family of twists. We obtain no perimeter estimate.

For cylinders, Bérard, Helffer and Kiwan use a small-area Euclidean comparison for the scalar ground state on finite flat cylinders. [Equation (6.5)](https://arxiv.org/pdf/2007.09219#page=11). Freitas and Wang analyze the two isoperimetric shapes on the infinite cylinder and ask for an area range valid at every index in Pólya's inequality. [Conjecture 1.1](https://arxiv.org/pdf/2506.04341#page=3). Our period conditions depend on the index or the window. Recent Hexagon preprints by Goel concern [convergence of optimizing Euclidean shapes as the rank grows](https://hexagonmath.org/pdf/2612.07153v1#page=1) and [loss of spectral counts when overlaps are removed](https://hexagonmath.org/pdf/2612.10837v1#page=1). Here the area stays fixed and the inequalities hold at the specified indices.

The author's earlier manuscript *Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes*, version 4, Theorem B and Corollaries C–D, contains the surface comparison for a fixed bundle, the common-cut method and bounds on sums of component diameters. Its unrestricted planar squared side is $375Vn/8$. The present argument treats the plane and infinite cylinder, separates the floor and ceiling in (1), and tracks all holonomies together through the comparison and the characterization of weak minima. The higher-dimensional and quasi-open results of that manuscript are outside the Lean statements here.

## 2. Forms, multiplicities and a slit

### 2.1. The planar form

Store a compactly supported smooth wave on an open set $X$ and its two derivatives as zero extensions on $\mathbb R^2$. Take the simultaneous closure in three copies of complex $L^2$. Uniqueness of the gradient by testing against smooth functions makes this a graph. Its projection onto the wave coordinate is $H^1_0(X)$, and the form is $\|\nabla v\|_2^2$. The level at $j$ is the infimum of bounds on the Rayleigh quotient on $j$-dimensional complex trial spaces.

We record the analytic facts used below. On a set of finite area the injection of the form domain, with its graph norm, into $L^2$ is compact. One proof approximates a graph-bounded sequence by smooth tests. Fixed-radius averages are uniformly bounded and equicontinuous, by Cauchy–Schwarz and the translation estimate from the gradient. Extract a diagonal subsequence at radii decreasing to zero. On $X$ the averages converge in $L^2$ for each fixed radius by finite area and dominated convergence. The translation estimate gives uniform approximation in $L^2(X)$ as the radius decreases. The original waves vanish off $X$.

Minimizing on successive orthogonal complements gives orthonormal weak eigenvectors, with their actual min-max levels. Compactness excludes an infinite orthonormal sequence below a finite threshold. Inclusive eigenvalue counts add on disjoint open unions by the orthogonal splitting of the form. A compactly supported test meets only finitely many of the open summands. These observations also justify counting at a multiple eigenvalue. Exhaustion by bounded open subsets recovers each level, by simultaneous approximation of a finite trial basis by compact tests.

[Closed graph](../../lean/Gpt/FlatDomainSobGraph.lean#L79) · [gradient](../../lean/Gpt/FlatDomainSobDomain.lean#L57) · [compactness and resolution](../../lean/Gpt/FlatDomainSobPhysical.lean#L21) · [counts](../../lean/Gpt/FlatDomainSobPhysical.lean#L38) · [trial approximation](../../lean/Gpt/FlatDomainSobPrice.lean#L76)

The numerical Faber–Krahn bound used here is

$$
|X|\lambda_1(X)\ge18.15 .
\tag{6}
$$

For clarity, the formal proof only needs this lower bound. On the unit disk take $s=1.4455|x|^2$ and $p(x)=B(s)$, where

$$
B(s)=14400-14400s+3600s^2-400s^3+25s^4-s^5 .
$$

On this interval $B$ decreases to a positive value and $B+B'+sB''=-s^5$. Hence $-\Delta p\ge5.782p$. Testing with $f^2/p$ proves the disk estimate, first on real compact smooth tests, then on nonnegative Lipschitz tests by truncation and mollification.

Here is the reduction used in the proof. Scale a compact Lipschitz test so its positivity set has area at most $3.14$. Polarizing in a line puts the larger of two reflected values nearer the origin and preserves area, mass, gradient energy, Lipschitz bound and a common enclosing ball. Take a near minimizer of the first radial moment $\int |x|f(x)\,dx$ with these constraints. For any fixed $\epsilon>0$, a value above $\epsilon$ outside the open disk could be paired with a zero inside radius $0.9999$, since $\pi(0.9999)^2>3.14$. On a small ball about that zero, reflection in the perpendicular bisector would decrease the moment by a uniform positive amount depending only on $\epsilon$ and the Lipschitz bound. Choosing the near minimizer closer than this excludes such a value. The disk estimate now applies to $(f-\epsilon)_+$. The common support bound controls the mass error as $\epsilon\downarrow0$. Apply this to moduli of complex tests and rescale, using $3.14\cdot5.782>18.15$.

[Polarization and energy](../../lean/Gpt/FlatDomainFKIntegral.lean) · [moment decrease](../../lean/Gpt/FlatDomainFKGain.lean) · [disk and plane](../../lean/Gpt/FlatDomainFKDisk.lean#L57) · [first level](../../lean/Gpt/FlatDomainFKFirst.lean#L55)

### 2.2. Matching across the seam

For a line phase $\gamma$ of modulus one, put $\tau=(P,0)$. Store the wave and gradient in $0<x\le P$, extended by zero elsewhere. For each of the three entries $v$, tile two cells by $v(z)+\gamma v(z-\tau)$. The test condition asks for one compact smooth jet in the lift $U$ agreeing with this tiled triple almost everywhere on $0<x\le2P$. Take its graph closure.

This describes the usual test core (P). An equivariant smooth lift with compact support modulo the period can be multiplied by a smooth cutoff in $x$ equal to one near $[0,2P]$. Conversely the two cells of the smooth extension satisfy the matching identity everywhere on their open overlap, by continuity. Translate the chart $0<x<2P$ with the phase factors. The charts glue, and support modulo the period lies in the projection of the compact support between $P/2$ and $3P/2$.

Multiplication by nonnegative bounded periodic Lipschitz weights obeys the weak product rule. This follows by smoothing the weights, using the product rule on test jets and taking graph limits. If the weight vanishes on the slit, it may be extended by zero outside the opened cell as a Lipschitz function. The product belongs to the planar Dirichlet space on the part where the weight is positive, by support-preserving approximation. For instance, $|\sin(\pi x/P)|$ and $|\cos(\pi x/P)|$ open at two different slits. Their squares sum to one and their squared gradient costs sum to $\pi^2/P^2$ almost everywhere. The two planar graph estimates give compactness on the cylinder, since the squared $L^2$ distances of the two products sum to the original squared distance. The first weight alone gives uniqueness of the graph gradient, being positive off the seam. This permits the same variational construction of the initial eigenvectors.

[Two-cell tests](../../lean/Gpt/FlatDomainCylCore.lean#L51) · [multiplication](../../lean/Gpt/FlatDomainCylWeight.lean#L122) · [opening](../../lean/Gpt/FlatDomainCylWeight.lean#L245) · [compactness](../../lean/Gpt/FlatDomainCylFK.lean#L263) · [weak modes](../../lean/Gpt/FlatDomainCylResolve.lean#L283)

For $0\le b\le P$, restricting the tiled entries to $b<x<b+P$ preserves their norms. In the other direction a compact planar test $u$ on $Y_b$ folds into the first cell by storing the restriction of

$$
u(z)+\gamma u(z-\tau)+\gamma^{-1}u(z+\tau).
$$

The translated sum gives the required smooth extension on both cells. Opening again recovers the original jet. These bounded maps pass to the closures, with the cell indicators used solely to store representatives in $L^2$. When the fibre at $b$ misses $U$, restriction of the smooth test to the slit is restriction to an open summand. In this case opening maps the whole form domain into $H^1_0(Y_b)$ and is inverse to folding. The open set itself may approach the slit from both sides.

Diagonalize $A$ in an orthonormal basis, listing the phases $\gamma_1,\ldots,\gamma_d$ with multiplicities. Closure of the finite sum of test graphs gives the sum of the closed graphs. Different eigenbases permute the phase list without changing the levels. Two consequences are

$$
\begin{aligned}
\min_{1\le r\le d}\lambda_{i(q)}^{\gamma_r}(U)&\le\lambda_j^A(U),\\
\lambda_j^A(U)&=\lambda_{i(q)}(Y_b)
       \quad\text{if the fibre at }b\text{ is missing}.
\end{aligned}
\tag{7}
$$

For the first inequality project any $j$-dimensional trial space onto the first $i(q)-1$ modes in each row. Since $d(i(q)-1)<j$, a nonzero vector lies in the kernel. Sum its row energy bounds. For the second identity all the rows become copies of the same planar form. In particular any $Y\subset Q_L$ with $L\le P$ can be repeated periodically, preserving its full profile even at $L=P$.

[Unitary decomposition](../../lean/Gpt/FlatDomainCylHolonomy.lean#L86) · [phase lists](../../lean/Gpt/FlatDomainParetoProfile.lean#L34) · [row estimate](../../lean/Gpt/FlatDomainCylRows.lean#L299) · [planar repetition of levels](../../lean/Gpt/FlatDomainMultiGraph.lean#L212) · [inverse form maps](../../lean/Gpt/FlatDomainFoldDomain.lean#L113) · [exact identity](../../lean/Gpt/FlatDomainFoldRows.lean#L109)

## 3. A cut chosen before any spectral test

Assume first that the cylindrical set meets every fibre, and normalize to area one by scaling lengths by $V^{-1/2}$. The new period is $P/\sqrt V$, denoted by $P$ during this section. Dirichlet energy in two dimensions is unchanged by the pullback and the squared mass is divided by $V$. Fix $E\ge18$, $N=N(E)$ and $P^2\ge DN$.

### 3.1. Geometry of the cut

The open vertical sections have measurable width $\ell(x)$, finite almost everywhere by Fubini. A finite cover of $[0,P]$ by projections of small interior rectangles gives a uniform positive lower bound. Change infinite values on a null set. Define

$$
s(x)=\int_0^x\frac{d\xi}{\ell(\xi)},\qquad B=s(P),\qquad
u(s)=\ell(x(s)),\qquad d\mu=u^2\,ds .
$$

The strictly increasing Lipschitz coordinate sends $dx/\ell(x)$ to $ds$ by testing on intervals. Thus $\mu$ is the pushforward of occupied area, $\int u^2ds=1$ and $\int u\,ds=P$. Partition $[0,B]$ into $N$ consecutive arcs of equal $\mu$-mass. Write $\delta$ for distance to the partition points, including both ends, and set

$$
M(t)=\mu\{\delta\ge t\},\qquad
w=\exp\left(\tfrac32(\delta-\tfrac32)_+\right),\qquad
C=3D/13.
$$

There is a first $t>0$ with

$$
a=M(t)\in(0,1),\qquad z=\sinh^2(3t/2),\qquad az\ge10/3.
\tag{8}
$$

Indeed, if the product were always smaller, taking $t=3/2+(2/3)\log r$ for $r>1$ would give

$$
\mu\{w\ge r\}<\frac{10}{3\sinh^2(9/4+\log r)}
                    \le(C-1)r^{-2}.
$$

Layer integration gives $\int w\,d\mu<C$. Integration from the two ends of each arc gives $\int w^{-1}ds\le2N(3/2+2/3)=13N/3$. Thus Cauchy–Schwarz would give $P^2<DN$. The strict inequality covers the endpoint. Each positive level set of $\delta$ is finite, so $M$ is continuous there. The product tends to zero at zero, and $M(t)<1$ for positive $t$ by positivity near the arc ends. This proves (8).

For the retained part $\{\delta<t\}$ the same tail bound holds with the measure restricted to this part, since earlier thresholds fail (8) and later ones miss the retained part. Consequently its physical projection has length at most $\sqrt{DN}$. The removed projection consists of at most $N$ intervals, some possibly degenerate. Positive removed mass gives a slit inside a nondegenerate interval. The set $W$ obtained by opening the retained part there is open and has area $1-a$.

[Width coordinate](../../lean/Gpt/FlatDomainLineClock.lean#L168) · [equal masses](../../lean/Gpt/FlatDomainEqualMass.lean) · [closed period bound](../../lean/Gpt/FlatDomainTightBase.lean#L76) · [first cut](../../lean/Gpt/FlatDomainBandBounded.lean#L179) · [opened survivor](../../lean/Gpt/FlatDomainCylGain.lean#L193)

### 3.2. The derivative cost on a whole initial space

On a vertical open section of finite length $\ell$, the transverse Dirichlet inequality has constant $\pi^2/\ell^2$. One proof uses the cumulative length $b(y)$ of the section to the left of $y$ and $h=(\pi/\ell)\cot(\pi b/\ell)$ on its interior. There $h'=-\pi^2/\ell^2-h^2$. Integrate the derivative of $h|v|^2$ for a compact test, completing the square $|v'-hv|^2$. Integration in $x$ and graph closure give, for every form vector,

$$
\mathcal C(v)=\int\frac{9}{4\ell(x)^2}|v|^2
  \le \frac{9}{4\pi^2}\|\partial_y v\|_2^2
  \le 0.228\|\nabla v\|_2^2.
\tag{9}
$$

Here and below integrals on the cover use one cell. The section argument imposes no boundary condition at the vertical sides of that cell.

Fix **any** phase and index with $\lambda_j^\gamma\le E$. In the initial $j$-dimensional space let $T$ be the diagonal operator of the levels and set $\Lambda=\max(18,\lambda_j^\gamma)$. For a real Lipschitz multiplier $\psi$ as in §2, testing the weak equations against $\psi^2v$ gives

$$
\|\nabla(\psi v)\|_2^2=
 \operatorname{Re}\langle Tv,\psi^2v\rangle+
 \int|\nabla\psi|^2|v|^2.
\tag{10}
$$

Use $\eta=\sinh(3\delta/2)$ and $\chi=(1-\eta^2/z)_+$, composed with the width coordinate. These are bounded Lipschitz functions for the fixed geometry. Put $M_0=\sup\|\eta v\|_2^2$ and $Y_0=\sup\|\nabla(\eta v)\|_2^2$ over unit vectors in this space. Restrict $\eta$ to one arc at a time and extend by zero. Its zeros at the endpoints allow the product to be tested on a planar set of area $1/N$. Summing (6) gives $18.15N M_0\le Y_0$. In particular $E M_0\le0.662Y_0$.

For $\psi=\eta$ the last term of (10) is $\mathcal C(v)+\mathcal C(\eta v)$. The operator bound on multiplication by $\eta$ gives $|\langle\eta Tv,\eta v\rangle|\le\Lambda M_0$. Thus, even allowing the extra nonnegative term used in the general estimate in the sources,

$$
Y_0\le\Lambda M_0+0.228(\Lambda+Y_0)+0.016\Lambda(1+M_0).
$$

Solving the two linear inequalities using $\Lambda\le E$ gives

$$
Y_0\le2.46\Lambda,\qquad M_0\le1.63,\qquad
4(0.228Y_0+0.016\Lambda M_0)\le2.35\Lambda.
\tag{11}
$$

Take a unit vector $v$ and write $B_0=\|\chi v\|_2^2$, $B_1=\|\chi^2v\|_2$. Centering $T$ at $\Lambda/2$ bounds the first term of (10) divided by $\Lambda$ by $(B_0+B_1)/2$. The pointwise inequality $(1-(1-b)_+^2)^2\le32b/27$ for $b\ge0$ gives

$$
1-2B_0+B_1^2\le\frac{32M_0}{27z}\le\frac{1.96}{z}.
$$

Using $(B_1-1)^2\ge0$ yields $(B_0+B_1)/2\le B_0+0.49/z$. On $\eta^2<z$ the derivative cost of $\chi$ is bounded after integration by $4(1+z)\mathcal C(\eta v)/z^2$. Elsewhere its derivative vanishes almost everywhere. By (9)–(11),

$$
Q=\frac{\|\nabla(\chi v)\|_2^2}{\Lambda}
\le B_0+\frac{2.84+2.35/z}{z}.
$$

The tangent to $r\mapsto r_+^2$ at $7/8$ gives $B_0\ge63/64-2.8525/z>0$ by (8). Finally $2.35/z\le0.705a$ and

$$
(1-a)(2.84+0.705a)+\tfrac89\,2.8525a
  <\tfrac89\,\tfrac{63}{64}\,\tfrac{10}{3},
$$

as follows by expanding $(a-0.29)^2\ge0$. Substitution gives $(1-a)Q/B_0\le1-a/9$.

Multiplication by $\chi$ and opening at the chosen slit are therefore injective on the trial space and bound the Rayleigh quotient on **every** direction. The planar minimum principle gives $(1-a)\lambda_j(W)\le(1-a/9)\Lambda$. Its left side is at least $18.15$ by (6), ruling out $\Lambda=18$. Thus

$$
|W|\lambda_j(W)\le(1-a/9)\lambda_j^\gamma(U).
\tag{12}
$$

Everything defining $W$ preceded the choice of $\gamma,j$. Normalizing $W$ to the desired area preserves its normalized levels. The first inequality of (7) now handles all ranks. If a fibre was missing initially, simply use the exact slit instead. We have proved the cylinder-to-plane part of (5), prior to fitting the result in a square.

[Transverse inequality](../../lean/Gpt/FlatDomainLineFlux.lean#L84) · [cylindrical sections](../../lean/Gpt/FlatDomainCylTrace.lean#L205) · [arc localization](../../lean/Gpt/FlatDomainCylPieces.lean#L148) · [operator bounds](../../lean/Gpt/FlatDomainModes.lean#L94) · [centering](../../lean/Prism/ContainerProof.lean#L72) · [cutoff derivative](../../lean/Gpt/FlatDomainCut.lean#L56) · [factor in (12)](../../lean/Gpt/FlatDomainParetoRefine.lean#L140)

## 4. Why the square uses the floor

Here is the planar packing argument for a prefix of length $r\ge1$ ending at $V\lambda_r\le E$. Normalize to area one and put $k=k(E)$. We give the proof with a bounded exhaustion in the reduction step. The formal proof first obtains a preliminary bounded replacement by [splitting the contributing ranks](../../lean/Gpt/FlatDomainPacking.lean), then sharpens its side.

### 4.1. Shortening a projection

Take a bounded open $X$ of unit area with $\lambda_r(X)\le E$. Allow a slightly higher energy $F=12(k+1)>E$, so the cut uses $k+1$ arcs. Fix $L>\sqrt{Dk}$. We claim that if the horizontal projection has length greater than $L$, there is a uniform fractional improvement of the initial list, with the fraction allowed to depend on $X,L$.

First choose a compact subset $K$ of this projection of length greater than $L$. Finitely many rectangles in $X$ give a common lower bound $c>0$ for the widths on $K$. Every union of intervals of total length at most $L$ misses area at least $\delta_0=c(|K|-L)>0$.

Place $X$ in the middle of a very long period of length $P$, above $y=1$. Leave horizontal margins larger than $\sqrt{2D(k+1)}$ on both sides. Adjoin a disjoint open rectangle $(0,P+1)\times(0,\epsilon/(P+1))$ with $\epsilon>0$ small. In this **planar** construction the horizontal coordinate is read modulo $P$, adding the widths of all sheets at the same coordinate. The extra rectangle ensures positive width at every phase. Area on the plane pushes forward with exactly this summed density. Inequality (9) holds on each sheet since its individual width is at most the sum. The multipliers act on planar waves and the pieces at one arc comprise all its sheets. This proves the same cut estimates on the augmented set after scaling to unit area, provided $(1+\epsilon)\lambda_r(X)\le F$.

The retained projection in a period has length at most $\sqrt{(1+\epsilon)D(k+1)}$ in the original coordinates. The two end neighborhoods of reciprocal radius $t$ therefore miss $X$ by the margins. Only the $k$ interior partition points can contribute. On the retained part away from the ends, the length in $s$ with $\delta\le h$ is at most $2kh$. Thus the integral of $w^{-1}$ there is at most $13k/3$, while the same bound $C$ for the integral of $w$ against area still holds. Cauchy–Schwarz gives a union of at most $k$ intervals covering the retained projection of $X$, of total length at most $\sqrt{(1+\epsilon)Dk}<L$.

Denote the planar survivor by $Z$, and the removed area in original units by $m=1+\epsilon-|Z|$. The weaker factor $1/100$ in the planar cutoff suffices. Domain monotonicity on adding the rectangle gives

$$
m\ge\delta_0,\qquad
|Z|\lambda_i(Z)\le(1+\epsilon-m/100)\lambda_i(X)
\quad(1\le i\le r).
\tag{13}
$$

Choose $100\epsilon<\delta_0$. Scaling $Z$ back to unit area strictly improves every entry.

The same obstruction works for unbounded $X$ with projection longer than $L$. Truncate by increasing bounded boxes and normalize the truncations to area one. A fixed finite family of rectangles over $K$ persists, and normalization only enlarges lengths. Thus the same $\delta_0$ works. The levels tend to those of $X$ and the strict margin $F-E$ allows a common sufficiently small $\epsilon$. The uniform improvement in (13) passes the original finite bounds strictly for a sufficiently large truncation.

[Uniform area loss](../../lean/Gpt/FlatDomainSlimProjection.lean#L225) · [interior length](../../lean/Gpt/FlatDomainBandBounded.lean#L269) · [augmented planar domain](../../lean/Gpt/FlatDomainSlimInterior.lean#L174)

### 4.2. Packing without losing area

If the projection $A$ has finite length, replace $x\in A$ by $f(x)=|A\cap(-\infty,x]|$. This is strictly increasing on $A$ and $f(x)-x$ is locally constant there. It translates disjoint open pieces into disjoint open pieces inside $0<x<|A|$. Countable additivity of spectral counts preserves all levels, even with accumulating gaps. The other coordinate is unchanged.

If no strict improvement is possible, §4.1 bounds the projection by $\sqrt{Dk}$. Compress its gaps, turn the domain through a right angle and repeat. The intermediate domain still resists improvement, so this packs it at the exact side with every level unchanged.

Suppose the given unit-area set $X_0$ admits a strict improvement. We first pack with any side $R>\sqrt{Dk}$ without increasing the given prefix. Bounded unit-area competitors obeying all the given upper bounds exist by truncating a strict improvement. Let $b>0$ be the infimum of their first levels, positive by (6). Choose

$$
\sqrt{Dk}<L<R,\qquad \theta=L/R<\sigma<1,
\qquad (1-(1-\sigma)/100)\lambda_1(X)<b
$$

for a bounded competitor $X$ in that class. This last condition persists under any further bounded improvement.

For a long projection apply (13), taking additionally $\theta+100\epsilon<\sigma$ and $\epsilon F<18\theta$. Since $b\le |Z|\lambda_1(Z)$, we get $m<1-\sigma+100\epsilon$ and $|Z|>\theta+\epsilon$. Also $\epsilon\lambda_r(Z)\le\epsilon F/|Z|<18$. By (6), the surviving part of the auxiliary rectangle contributes no level through $\lambda_r(Z)$. Discard it. The portion of $X$ left has area greater than $\theta$, satisfies the same normalized upper bounds and projects into length at most $L$. A short projection needs no cut. In either case compress gaps and renormalize. Repeat in the perpendicular direction. If the two retained areas before renormalization are $u,v>\theta$, the final widths are at most $L/\sqrt{uv}$ and $L/\sqrt v$, both at most $R$.

Finally take a strict improvement $X'$ of $X_0$ and choose $0<t<1$ close enough to one that $\lambda_i(X')<t^2\lambda_i(X_0)$ for $1\le i\le r$. Pack $X'$ at side $\sqrt{Dk}/t$ by the preceding argument, using its own upper bounds. If it resists strict improvement, use the exact packing already proved. Shrink by $t$. The strict inequalities survive, and the area is $t^2$. Unite this set with the portion of the target square to the left of a moving vertical line. The area varies continuously up to $Dk\ge1$, so area one is reached. Domain monotonicity keeps the strict improvement.

Returning to area $V$ proves the planar endpoint. Apply it to the whole finite prefix of the intermediate planar body through $E/V$ from §3. Every eligible $q$ is covered since its effective index lies in that prefix. An empty prefix means there is no eligible $q$, and a square of area $V$ fits. This proves (5).

[Gap compression](../../lean/Gpt/FlatDomainSlimProjection.lean#L96) · [removing the rectangle](../../lean/Gpt/FlatDomainSlimPruning.lean#L46) · [two directions](../../lean/Gpt/FlatDomainSlimEntry.lean#L17) · [exact repacking](../../lean/Gpt/FlatDomainSlimMinimal.lean#L297) · [area restoration](../../lean/Gpt/FlatDomainCylBest.lean#L60)

### 4.3. The original components

Suppose $X$ resists simultaneous strict improvement through $r$, and put $\ell=\lambda_r(X)$. At most $r$ components are needed to supply the first $r$ entries. If any component could be discarded, enlarging the remainder back to area $V$ by dilation would strictly improve the prefix. For each component $B$, let $r_B$ count its levels through $\ell$, so $r_B\ge1$. The component resists strict improvement at its own area through $r_B$. Otherwise shrink the improved component slightly while keeping those levels no larger, place it apart from the remainder and dilate the union to recover the saved area. The required pieces can first be packed separately into bounded boxes preserving the necessary inequalities. Inclusive counts ensure the resulting strict improvement of $X$ through $r$.

Rotate $B$ to align an arbitrary chord with the horizontal direction. Connectedness puts the projected chord inside the projection. Section 4.1 at normalized window $|B|\ell$ gives

$$
\operatorname{diam} B\le\sqrt{D|B|k(|B|\ell)},\qquad
\sum_B\operatorname{diam}B\le\sqrt{DVk(E)}.
\tag{14}
$$

The second estimate follows by Cauchy–Schwarz and $\sum_B k(|B|\ell)\le k(V\ell)\le k(E)$.

[Component obstruction](../../lean/Gpt/FlatDomainStrict.lean) · [chord bound](../../lean/Gpt/FlatDomainSlimMinimal.lean#L158) · [diameter sum](../../lean/Gpt/FlatDomainSlimMinimal.lean#L212)

## 5. Removing the energy bound

### 5.1. A shifted Riesz mean (L)

For planar levels write $S_j=\sum_{i=1}^j\lambda_i$ and $\mu_j=S_j/j$. For $1\le j\le m$ put $x=m/j$. The estimate needed for the square is

$$
\frac{\lambda_{m+1}}{\mu_j}\le
\begin{cases}
3/(2-\sqrt x),&1\le x\le16/9,\\
81x/32,&x\ge16/9 .
\end{cases}
\tag{15}
$$

The branches meet at $9/2$. For $x>1$ this improves the planar bound $3x$ of Harrell and Hermi. [Corollary 2.8, equations (2.22)–(2.25)](https://arxiv.org/pdf/0705.3673#page=11). At $x=1$ the proof keeps Yang's factor 3. Goel's [Hexagon preprint, Theorem 1.1](https://hexagonmath.org/pdf/2612.12995v1#page=2) gives $3-1/3600$ at that index in dimension two.

On a bounded open set let $R_p(t)=\sum_i(t-\lambda_i)_+^p$. The planar Yang inequality gives $3R_2(t)\le2tR_1(t)$, hence $R_2(t)/t^3$ is nondecreasing for $t>0$. To see the form argument, take normalized modes $v_i$ and $c_{ih}=\sum_{\nu=1}^2|\langle v_h,x_\nu v_i\rangle|^2$. The weak equations and integration by parts identify the coefficients of $-2\partial_\nu v_i$ with $(\lambda_h-\lambda_i)\langle v_h,x_\nu v_i\rangle$, using the inner product linear in its second slot. Expansion of $x_\nu v_i$ and Bessel's inequality then give

$$
\sum_h(\lambda_h-\lambda_i)c_{ih}=2,\qquad
\sum_h(\lambda_h-\lambda_i)^2c_{ih}\le4\lambda_i .
$$

Multiply the first identity by $(t-\lambda_i)_+^2$ and subtract the second sum weighted by $(t-\lambda_i)_+$. Terms with both levels below $t$ cancel in pairs by symmetry and the others are nonpositive. This yields Yang's inequality without dividing by eigenvalue gaps.

Set $z=\lambda_{m+1}$ and $b=2z/3$. Completing the square now gives

$$
R_2(b)\le\sum_{i=1}^m(b-\lambda_i)^2
=R_2(z)-\tfrac{2z}{3}R_1(z)+\tfrac{mz^2}{9}
\le\tfrac{mz^2}{9}.
$$

Thus $jb-S_j\le\sqrt{jR_2(b)}\le\sqrt{jm}\,z/3$, giving the first branch. If $b\ge3\mu_j$, Jensen's inequality on the first $j$ terms and monotonicity give

$$
\frac{4j}{27\mu_j}\le\frac{R_2(3\mu_j)}{(3\mu_j)^3}
\le\frac{R_2(b)}{b^3}\le\frac{3m}{8z}.
$$

Otherwise $z<(9/2)\mu_j$, which suffices for the second branch. Exhaustion extends these finite-level comparisons to every open set of finite area.

[Coordinate sums](../../lean/Gpt/FlatDomainYangSums.lean#L74) · [Yang inequality](../../lean/Gpt/FlatDomainYang.lean#L93) · [shifted bound](../../lean/Gpt/FlatDomainRiseCompare.lean#L15) · [physical ratios](../../lean/Gpt/FlatDomainRiseCompare.lean#L174)

### 5.2. Two reference rectangles (L)

We prove a cap at $H_n$ using explicit sine trials. Suppose $\lambda_n(X)\ge H_n$ with **no area normalization** on $X$. One of the unit-area square and the rectangle of sides $\sqrt2,1/\sqrt2$ has all its first $n$ levels no greater than those of $X$ and its last level strictly below $H_n$.

For $1\le j\le19$ let $w_j$ be the successive entries of

$$
4,\ 8,\ 12,\ 16,\ 20,\ 20,\ 26,\ 29,\ 34,\ 37,\ 40,\ 40,\
41,\ 50,\ 52,\ 52,\ 53,\ 61,\ 65 .
$$

Put $r_j=8w_j$ there, $r_j=27j$ for $j\ge20$, and $T_j=r_j\pi^2/16$. For $j<n$ we claim $\mu_j\ge T_j$. Set $m=n-1$ and note that $H_n\ge50m$ and $H_n\ge48n$.

* If $16j\le9m$, (15) yields $\mu_j\ge1600j/81>2\pi^2j\ge T_j$.
* Otherwise $(3j-m)\lambda_n\le6S_j$ by $2\sqrt{jm}\le j+m$. For $j\ge20$, $(3j-m)m\ge2j^2$ by $(m-j)(2j-m)\ge0$. This gives $\mu_j\ge50j/3\ge T_j$.
* In the remaining finite range $j\le19$, $j\le m\le\lfloor16j/9\rfloor\le33$, the integer check is $6j\cdot987r_j\le1600(3j-m)H_{m+1}$. Use $\pi^2<9.87$.

For both rectangles the $j$th level is at most $T_j$ for $j\ge5$. Indeed the squared frequencies are $p^2+q^2$ in units $\pi^2$ on the square and $p^2+4q^2$ in units $\pi^2/2$ on the rectangle, with $p,q$ positive integers. The sine trials are orthogonal separately for mass and each derivative energy. For the finite checks below, $\sum_{q=1}^{12}\lfloor\sqrt{\max(R-gq^2,0)}\rfloor\ge j$.

| Orders | $g$ | $R$ |
|---|---:|---:|
| $5\le j\le21$ | 1 | $\lfloor r_j/16\rfloor$ |
| $22\le j\le84$ | 1 | $\lfloor27(j-1)/16\rfloor$ |
| $5\le j\le42$ | 4 | $\lfloor r_j/8\rfloor$ |

For $j\ge85$ put $h=\lceil j/4\rceil\ge22$. Replace each square point at order $h$ by four points, replacing each coordinate $p$ independently by $2p-1$ or $2p$. Squared radii grow by at most four and $4(h-1)\le j-1$. This continues the middle row by induction, with no restriction on the number of rows of points. For the rectangle at $j\ge43$ double just the first coordinate in this fashion from the square at $h=\lceil j/2\rceil\ge22$. Use $2(h-1)\le j-1$. For the terminal index $n\ge5$, $T_n\le2\pi^2n<48n$. The first four levels of the square and rectangle are bounded in units of $\pi^2$ by $(2,5,5,8)$ and $(5/2,4,13/2,17/2)$ respectively, which also give the terminal bound.

Choose the square unless $n>2$ and $\lambda_2(X)<5\pi^2$. In that case $S_2\ge8\pi^2$ gives $\lambda_1>3\pi^2$ and $\lambda_2\ge4\pi^2$. For $j=3,4$ below the terminal index,

$$
(j-2)\lambda_j\ge S_j-S_2>(2j^2-10)\pi^2
   \ge(j-2)(2j+2)\pi^2 ,
$$

so the rectangle covers the exceptional case. This proves the claimed reference comparison.

For a planar competitor of area $V$ with $V\lambda_n>H_n$, dilate it by $s=\sqrt{\lambda_n/H_n}$. Apply the comparison to this dilate and scale the chosen reference by $\sqrt V$. Since $Vs^2>1$, every entry through $n$ falls strictly. Otherwise keep the input. Pack at window $H_n$ by §4, using $N(H_n)=k(H_n)=a_n$. On the cylinder first use (5) at $H_n$ and then cap the resulting planar list. The terminal bound strictly improves every eligible input above the window as well. This proves (2).

[Sine trials](../../lean/Gpt/FlatDomainRectTrial.lean#L94) · [mean table](../../lean/Gpt/FlatDomainRisePrices.lean#L76) · [lattice checks](../../lean/Gpt/FlatDomainRisePrices.lean#L201) · [reference choice](../../lean/Gpt/FlatDomainRisePrices.lean#L393) · [cap](../../lean/Gpt/FlatDomainRiseCap.lean#L58)

### 5.3. Passing from replacement to full profiles

Fix a candidate full profile satisfying the relevant filter, if any. The existence of a strict improvement on $J$ is the same in all three classes. Indeed, an improving cylinder competitor can be replaced in the square by (2) or (5), and a planar one by §4 or §5.2. Any improving square competitor repeats exactly on the cylinder by (7). In the window case every improved coordinate remains within the filter.

If a weakly minimal cylindrical domain met every fibre, strict improvement followed by repetition would contradict minimality. At a missing fibre, (7) realizes its full profile in the plane. Conversely a weakly minimal planar domain resists strict improvement on the containing scalar prefix. Use the first $n$ levels in Theorem 1, for which the terminal bound follows from the strict high-energy replacement. In Theorem 3 use all scalar levels through $E/V$. This prefix is nonempty because $J$ is nonempty. The exact repacking in §4.2 preserves every scalar level. Equation (14) gives the promised component estimates on the slit. This proves (3) and its closed-window version.

The Lean definition [`tested`](../../lean/Gpt/FlatDomainFoldFront.lean#L23) allows a disjunction of a window and a prefix condition. To read the filtered statement from [`Front.equal`](../../lean/Gpt/FlatDomainFoldEquality.lean#L26), intersect both sides with the same window predicate. For the unrestricted result [`Sharper.full_profiles`](../../lean/Gpt/FlatDomainRiseCap.lean#L258) dispenses with the filter.

**Upper sets (P for arbitrary families).** For any family in these comparisons the coordinatewise **upper sets** of the tested vectors coincide as well. An upper set consists of vectors dominating at least one attainable vector. In a window apply the price restriction to the generating domains in **each** class, leaving the upper vectors unrestricted. The two directions of comparison then give equal infima and equivalent attainment for every real-valued nondecreasing objective on the tested entries, whenever the classes are nonempty. No continuity is needed. For one fixed unitary, the prefix in a closed energy window has [explicit upper-set statements](../../lean/Gpt/FlatDomainTightTransport.lean#L59). The extension to the families of Theorem 1 by the same reasoning is a paper consequence.

## 6. The cost of occupying every strip

For $0<g<P$ put

$$
m=m_g(U)=\min_{0\le x\le P-g}|U\cap((x,x+g)\times\mathbb R)|.
$$

We minimize over strips in the chosen reference cell. The minimum exists by dominated convergence, since the two limiting lines have area zero. It depends only on geometry.

### Theorem 4. A common relative gain (L)

In either row below, a single open $Y$ of area $V$ in the stated square satisfies

$$
p_q(Y)\le\left(1-\frac{m}{10V}\right)p_q(U)
\quad\text{for all indicated probes}.
\tag{16}
$$

| Probes | Sufficient condition | Squared side |
|---|---|---|
| $p_q(U)\le E$ | $18\le E<F$ and $\sqrt{DVN(F)}+N(F)g<P$ | $DVk(E)$ |
| $i(q)\le n$ | $\sqrt{5DVn}+5ng<P$ | $DVk(6\pi^2n)$ |

For the second row, $P^2\ge25Vn$ allows some $g>0$ depending only on the displayed geometric data. The slit conclusion in Theorem 1 by itself specifies no positive width. We discuss the endpoint of that theorem in §6.2.

For a nonempty subfamily $J$ in either row, define

$$
\Delta_J(U)=\sup\{a\in\mathbb R:\exists W\text{ on }C_P,\ |W|=V,\
  p_q(W)\le(1-a)p_q(U)\text{ for all }q\in J\}.
$$

Then $0\le\Delta_J(U)\le1$ and

$$
m_g(U)\le10V\Delta_J(U).
\tag{17}
$$

For a coordinatewise nondecreasing function $\Phi:\mathbb R^J\to\mathbb R$ with $\Phi(tw)=t\Phi(w)$ for $0\le t\le1$, put $B=\inf_W\Phi(p(W)|_J)$ over the same cylinder class. Suppressing restriction to $J$,

$$
m_g(U)\Phi(p(U))\le10V\big(\Phi(p(U))-B\big).
\tag{18}
$$

Thus every $U$ attaining $\Phi(p(U))=B>0$ has an empty open strip of width $g$. So does every weakly minimal $U$. At positive deficit the estimate bounds area. A band winding once around the cylinder can have positive deficit and meet every strip.

**Proof.** In the first row assume full projection. Use the first cut of §3 at $F$. Its removed projection has length at least $P-\sqrt{DVN(F)}>N(F)g$. One removed interval therefore contains a strip of width $g$. Its occupied area is at least $m$. After scaling back, (12) gives an intermediate planar competitor with normalized levels bounded by $(V-m/9)\lambda_j^\gamma(U)$ at every eligible scalar phase and index.

If $m=0$ use (5). Otherwise add a thin horizontal band so that the enlarged cylinder set has full projection and area $V'$ satisfying

$$
V'\le V+m/90,\qquad V'E/V<F,\qquad \sqrt{DV'N(F)}+N(F)g<P.
$$

Inclusion decreases all levels and every width-$g$ strip still contains area at least $m$. Apply the full-projection argument to the enlargement. Normalizing the planar result to area $V$ keeps its normalized levels unchanged. Since $V'-m/9\le V-m/10$, (7) and packing through the window prove (16).

For the second row take $F=60n$ and $E=59.9n$. Cap the intermediate planar list at $6\pi^2 n$ by the two rectangles, or equivalently use §5.2 since $H_n\le6\pi^2n$. If $n\ge2$ then $10g<P$, so ten disjoint strips give $m\le V/10$ and $6\pi^2n<0.99E$. For $n=1$ the unit square gives a first-level cap $2\pi^2<0.9E$ whenever the intermediate price exceeds it. Thus the same factor covers all levels above $E$ in the requested prefix. Pack at $6\pi^2n$.

Repetition makes (16) an admissible gain on the cylinder. Testing against $U$ itself gives zero gain, and all tested levels are positive by (6) and (16). This proves (17). Applying $\Phi$ gives $B\le(1-m/(10V))\Phi(p(U))$, proving (18). An open strip meeting an open domain has positive occupied area.

[Lightest strip](../../lean/Gpt/FlatDomainGapOpening.lean#L274) · [enlargement](../../lean/Gpt/FlatDomainParetoWide.lean#L131) · [window](../../lean/Gpt/FlatDomainParetoWindow.lean#L57) · [prefix](../../lean/Gpt/FlatDomainParetoUnrestricted.lean#L146) · [deficit](../../lean/Gpt/FlatDomainParetoDeficit.lean#L42) · [objectives](../../lean/Gpt/FlatDomainParetoObjectives.lean#L77)

### 6.1. Reducing the best uniform gain to finitely many effective indices (P)

In the settings of Theorem 1 or 3 take $U$ satisfying the applicable conditions on $J$. Then $I=\{i(q):q\in J\}$ is finite, in the window case by (5) and planar divergence. Let

$$
b_i=\inf_{\substack{q\in J\\i(q)=i}}p_q(U),\qquad i\in I.
$$

Every $b_i\ge18.15$ by the common planar comparison. With $L$ the side in the relevant theorem,

$$
1-\Delta_J(U)=\inf_{\substack{Y\subset Q_L\ \mathrm{open}\\|Y|=V}}
     \max_{i\in I}\frac{V\lambda_i(Y)}{b_i}.
\tag{19}
$$

Indeed every square competitor repeats, and the maximum is exactly the least factor it needs against $U$. Conversely a cylindrical competitor with nonnegative gain satisfies all the input window bounds whenever they apply. Its replacement in the square needs at most the same factor. Zero gain is feasible, so this suffices to take the supremum. The same argument transfers attainment in either direction. No infimum defining a particular $b_i$ has to be realized by a probe.

### 6.2. A positive width even at the comparison endpoint (P)

Here is a refinement of the estimates on paper. It uses two strict numerical margins in §3. It is separate from the formal ranges of Theorem 4. Put

$$
D_*=\frac{13}{3}\left(1+\int_1^\infty
       \frac{10\,dr}{3\sinh^2(9/4+\log r)}\right)<D.
$$

In Theorem 3 take $N=N(E)$, and in Theorem 1 take $N=a_n$. In both cases $P\ge\sqrt{DVN}$ permits the fixed choice

$$
0<g\le P/200,\qquad \sqrt{D_*VN}+Ng<P .
\tag{20}
$$

Then (16)–(18) hold with the probes and square of the corresponding theorem.

To verify this, retain the first tail estimate in §3.1 without bounding its denominator by a multiple of $r^2$. The strict inequality $D_*<D$ follows since $\sinh(9/4+\log r)>r\sinh(9/4)$ for $r>1$. The argument for existence of the cut and for retained length now uses $D_*$ in place of $D$. With exactly $N$ equal-mass arcs, (12) remains valid up to the enlarged window $F=12.012N$. In fact the only required relation between this window and the arc count in §3.2 is $F M_0\le0.662Y_0$. It follows from $18.15 N M_0\le Y_0$ and $12.012<0.662\cdot18.15=12.0153$.

Use the enlargement argument with input bound $E'=12.0075N<F$, retaining these $N$ arcs and the strict margin in (20). It gives the intermediate planar gain for prices through $E'$. When $m=0$ the original comparison suffices. For Theorem 3, $E\le12N<E'$, so pack through $E$. For Theorem 1 there are 200 disjoint strips in the reference cell, whence $m\le V/200$. Therefore

$$
(1-m/(10V))E'\ge(1999/2000)\,12.0075N>12N=H_n.
$$

The cap at $H_n$ and the packing in §5 cover the rest of the prefix. This proves the claimed extension.

Consequently even for infinite $J$ in these ranges, **zero best uniform gain is equivalent to weak minimality**. Indeed (17) gives an empty strip at zero gain. By (7) the input now has just one value per effective index. Any strict improvement could be packed in the square and would give a strictly positive uniform gain over the finite set $I$, a contradiction. The converse follows directly from positivity.

## 7. Single levels, nonemptiness and examples

### 7.1. A shorter period for one effective index (L)

Let $e_n$ be the infimum of $\lambda_n$ on open subsets of the plane of area one. Then $18.15\le e_n\le2\pi^2n$ by (6) and the rectangle tests, using the longer rectangle at $n=2$. If $P^2\ge DVN(e_n)$, for each probe of effective index $n$ we have

$$
\inf_{U\subset C_P}p_q(U)=
\inf_{Y\subset Q_{\sqrt{DVk(e_n)}}}V\lambda_n(Y)=e_n ,
\tag{21}
$$

with the same open area-$V$ convention. Attainment in any class implies attainment in all. A single cylindrical competitor realizes values in $[e_n,s)$ for all these probes at once for each $s>e_n$. If attained, the value $e_n$ itself can be realized simultaneously. A set meeting every fibre has value strictly larger than $e_n$.

Indeed a cylinder value at most $e_n$ lies in the window of Theorem 3. Its planar replacement forces equality and planar attainment. Conversely take a unit-area planar set with $\lambda_n<\min(s,12(k(e_n)+1))$. The floor has not changed. Scale to area $V$, pack at its actual value and repeat. The same proof applies at attainment. Since $N(e_n)\le2n$, the simpler period condition $P^2\ge10Vn$ suffices.

Under this last condition choose $g>0$ with $\sqrt{2DVn}+2ng<P$. For every $U$ one [lightest strip](../../lean/Gpt/FlatDomainParetoObjectives.lean#L38) satisfies, simultaneously for $i=i(q)\le n$,

$$
e_i\le (1-m_g(U)/(10V))p_q(U),\qquad
m_g(U)p_q(U)\le10V(p_q(U)-e_i).
\tag{22}
$$

For $p_q(U)\le23n$ apply Theorem 4 with $E=23n,\ F=24n$. For larger values use $m_g\le V$ and $e_i\le2\pi^2i<20n$. These are comparisons to **separate infima**. They do not supply a common prefix replacement at this period.

[Scalar bound](../../lean/Gpt/FlatDomainCylBest.lean#L311) · [infimum](../../lean/Gpt/FlatDomainTightBest.lean#L135) · [square](../../lean/Gpt/FlatDomainTightBest.lean#L217) · [one approximate optimizer](../../lean/Gpt/FlatDomainTightBest.lean#L237) · [attainment](../../lean/Gpt/FlatDomainTightBest.lean#L249) · [single-level deficits](../../lean/Gpt/FlatDomainParetoObjectives.lean#L52)

One may also transfer the planar assertion $|Y|\lambda_n(Y)\ge4\pi n$ at this particular index, **assuming it for all planar competitors**, to the cylinder value $p_q(U)$ under $P^2\ge DVN(4\pi n)$. The same implication holds with strict inequalities. For $n=1$, the window may be raised to 18 without changing $N$. The [conditional implication](../../lean/Gpt/FlatDomainTightBest.lean#L201) leaves the rank-uniform cylinder question in §1 untouched.

### 7.2. Nonempty fronts (P)

For $I=\{1,\ldots,n\}$ there are weakly minimal domains in all three classes of Theorem 1. In the plane the functional

$$
\lambda_n+\epsilon\sum_{j=1}^n\lambda_j
$$

has a unit-area open minimizer for every $\epsilon>0$. It is increasing and locally bi-Lipschitz in each separate variable, so [Bucur, Mazzoleni, Pratelli and Velichkov, Corollary 6.4](https://arxiv.org/pdf/1312.3449#page=21) applies. Such a minimizer resists a simultaneous strict improvement. Dilation and (3) give the conclusion.

In Theorem 3, still with this $I$, if $E>e_n$ choose a unit-area planar $X$ with $\lambda_n(X)<E$ and take $0<\epsilon<(E-\lambda_n(X))/S_n(X)$. The preceding optimizer has terminal price below $E$. At $E=e_n$ nonemptiness is equivalent to open planar attainment of $e_n$, and below $e_n$ the filtered fronts are empty. This argument uses all the indices in the prefix. It makes no general existence assertion for sparse $I$.

### 7.3. Two checks on the geometry (P)

* **Simultaneous strict improvement.** Take $V=1$, $P=9/2$, $E=25$, $F=30$, $g=1/10$. Join the horizontal band $0<y<19/360$ to all period translates of $(1,1+9/10)\times(0,9/10)$. The area per period is $(9/10)^2+(9/2-9/10)(19/360)=1$. Every fibre meets the band and $m_g=19/3600$, attained away from the square. Since $N(F)=3$, $\sqrt{3D}+3/10<P$. The first square mode in each row gives $d$ independent trials at every unitary, with normalized value at most $2\pi^2/(9/10)^2<25$. Theorem 4 therefore improves all the first $d$ levels at every positive rank and holonomy by a common fraction at least $19/36000$. Here $4D<P^2<5D$, so the prefix bound in Theorem 1 already applies at $n=1$.
* **A period restriction is needed.** The untwisted horizontal band of height $V/P$ has $p_1=\pi^2P^2/V$. If $P^2/V<18.15/\pi^2$, even the first planar level cannot be as low by (6). The constants above are sufficient bounds. The least possible periods and square sides are not determined here.

## 8. Formal scope and reproducibility

The single import `Gpt.FlatDomainRiseCap` reaches the full local proof chain. The main sources are under `FlatContainers.Plane`, especially `Dirichlet` for the planar problem and `Roll` for the cylinder. The statements use positive indices and actual Lebesgue areas. The Lean profiles store the levels before multiplication by the fixed positive $V$, which preserves both equality and strict order. The cylindrical representation uses a periodic lift and a finite eigenphase list. The [operator construction](../../lean/Gpt/FlatDomainCylHolonomy.lean#L289) and [basis independence](../../lean/Gpt/FlatDomainCylHolonomy.lean#L261) give the passage from a specified unitary. The identification with sections on an abstract quotient in §2.2 is explanatory mathematics.

The checked dependency closure contains 174 local modules, including the earlier [scalar inequalities](../../lean/Prism/ContainerProof.lean) and shared compactness and transport lemmas. The verification used Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Local declarations were replayed with the same Lean kernel against compiled external dependencies. The 452 distinct axiom queries and the declaration audit found only subsets of `propext`, `Classical.choice` and `Quot.sound`. Three compiler-generated runtime helpers were skipped by kernel replay and have no logical dependents. These checks cover the formal statements. They do not verify the P arguments, literature or interpretation of the model, and they use no second proof checker.

To inspect the central statements in the corresponding Lean environment, use

```lean
import Gpt.FlatDomainRiseCap
open FlatContainers.Plane.Roll
#check Sharper.full_profiles
#check Sharper.slit_minimal
#check Sharper.all_orders
#check Sharper.exact_count
#check Quota.window
#check Pareto.scarcity
#check Pareto.objective
#print axioms FlatContainers.Plane.Roll.Sharper.full_profiles
```
