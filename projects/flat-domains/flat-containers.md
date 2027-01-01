# Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes

**zh3nggg**<br>
Version 4

GPT (OpenAI) contributed to the research, code and writing under the author's direction. This manuscript has not undergone human peer review.

## Abstract

Fix a volume $V$ and a flat unitary vector bundle of rank $d$ on a complete flat $D$-manifold. Write $n=\lceil k/d\rceil$. If the injectivity radius is at least $C_D V^{1/D} n^{(D-1)/D}$, the coordinatewise upper sets of the first $k$ Dirichlet eigenvalues agree exactly on the manifold, in Euclidean space and in a Euclidean cube of side $C'_D V^{1/D} n^{(D-1)/D}$. Each comparison uses one open competitor of the same volume for the entire vector. No input eigenvalue bound is required. In the plane the square can have side $\sqrt{375Vn/8}$. For a spectral window $V\lambda_k\le E$ with $E>12$ we give the side $\sqrt{5VE/8}$ and explicit period conditions for four types of flat surfaces. We prove the comparison by partitioning an interval of parallel or spherical sections into pieces of equal mass and applying a single cutoff to all pieces and all the trial spaces. We also obtain a closed upper set and attainment for lower semicontinuous nondecreasing objectives in the quasi-open class. For minimizing Euclidean domains we bound the sum of the diameters of pieces that preserve the full spectrum.

## 1. Statements

Let $D\ge2$ and let $M$ be a complete connected flat $D$-manifold without boundary. Write $\operatorname{inj}(M)$ for the infimum of its injectivity radii. Let $\mathcal F$ be a flat unitary bundle of finite positive rank $d$ on **all of** $M$. A competitor is a possibly disconnected open set $\Omega\subset M$ of prescribed volume $0<V<\infty$. Its Dirichlet form is the closure of
$$
q(u)=\int_\Omega|\nabla^{\mathcal F}u|^2
$$
on compactly supported smooth sections, in the norm $(q(u)+\|u\|_2^2)^{1/2}$. List the eigenvalues in increasing order with multiplicities and set
$$
p_j(\Omega)=V^{2/D}\lambda_j(\Omega,\mathcal F),\qquad
\mathbf p_k(\Omega)=(p_1,\ldots,p_k),\qquad n=\lceil k/d\rceil .
$$
Euclidean space and its open cubes always carry the trivial rank-$d$ bundle. Their entries are the scalar eigenvalues with index $\lceil j/d\rceil$, multiplied by $V^{2/D}$. We allow arbitrary holonomy of the ambient bundle, including noncommuting holonomies when the fundamental group permits them. Additional holonomy around a hole created by deleting a set from $M$ is outside the assumptions.

For a family of vectors $A\subset\mathbb R^k$ put
$$
A^\uparrow=\{z:\text{some }x\in A\text{ satisfies }x_i\le z_i\text{ for all }i\}.
$$
Equality of two such upper sets means that each competitor in either family has a competitor in the other with no entry larger. This definition involves no limit. In a window $p_k\le E$ apply the definition to the vectors satisfying that condition.

**Theorem A (all dimensions).** There are dimensional constants $C_D,C'_D>0$ with the following properties.

* For $E\ge1$, if $\operatorname{inj}(M)\ge C_D V^{1/D} E^{(D-1)/2}$, then the upper sets in the window $p_k\le E$ agree for $M$, $\mathbb R^D$ and an open Euclidean cube of side $C'_D V^{1/D}E^{(D-1)/2}$.
* Without a window the upper sets agree if
$$
\operatorname{inj}(M)\ge C_D V^{1/D} E_n^{(D-1)/2},
\qquad E_n=5\pi^2(D+4)n^{2/D},
\tag{1}
$$
using a cube of side $C'_D V^{1/D}E_n^{(D-1)/2}$. In particular the required side is $O_D(V^{1/D}n^{(D-1)/D})$.

The assertion from Euclidean space to a cube in each part is independent of any manifold. The statement concerns the existence of a replacement set. The starting set may have infinite diameter.

**Theorem B (explicit surface constants).** In dimension two use the following presentations. In the two compact cases the vertical coordinate is periodic of length $s$ before the gluing in $x$.

| Surface | Gluing across horizontal period $h$ | $r$ |
|---|---|---|
| Flat cylinder | $(x,y)\mapsto(x+h,y)$ | $h$ |
| Open Möbius band | $(x,y)\mapsto(x+h,-y)$ | $h$ |
| Flat torus | $(x,y)\mapsto(x+h,y+\alpha)$ for any real $\alpha$ | $\min(h,s)$ |
| Flat Klein bottle | $(x,y)\mapsto(x+h,-y)$ | $\min(h,s)$ |

For $E>12$, the three upper sets in the window $p_k\le E$ agree when
$$
r^2/V\ge 5E/8,
\tag{2}
$$
with square side $\sqrt{5VE/8}$. The unrestricted upper sets agree when
$$
r^2/V\ge 375n/8,
\tag{3}
$$
with square side $\sqrt{375Vn/8}$. In the window comparison, if the domain cannot be opened into a strip or rectangle by successively cutting along missing fibers in these coordinates, there is a planar competitor strictly improving every entry of the vector.

For any period lattice of a torus, let $\sigma$ be its shortest nonzero length and $A$ the total area. A shortest vector is primitive, so one can take $s=\sigma$ and $h=A/\sigma$. Reduce the vertical component of the other generator into $[-s/2,s/2]$. Its length is at least $s$, so $h\ge\sqrt3\,s/2$. Consequently $\sigma^2/V\ge5E/6$ suffices for (2), and $\sigma^2/V\ge125n/2$ suffices for (3).

**Corollary C.** Under either unrestricted comparison, every real-valued coordinatewise nondecreasing function of the first $k$ entries has the same infimum in the three models. Attainment in one open class implies attainment in all three. No continuity is required for these assertions. In the quasi-open classes the common upper set is the topological closure of the open upper set. Every lower semicontinuous coordinatewise nondecreasing function attains its minimum in each quasi-open class. For continuous coordinatewise nondecreasing functions the minimum equals the open infimum.

For the surfaces in the table let $e_n$ be the infimum of $|\Omega|\lambda_n(\Omega)$ for scalar planar open sets. Then
$$
\inf_{\Omega\subset M,\ |\Omega|=V}p_k(\Omega)=e_n
\quad\text{if}\quad r^2/V\ge5e_n/8.
\tag{4}
$$
For example $r^2/V\ge25n/2$ suffices by the trial set consisting of $n$ equal squares. Likewise any scalar planar bound $|\Omega|\lambda_n(\Omega)>4\pi n$ transfers to all entries with $\lceil j/d\rceil=n$ when $r^2/V\ge5\pi n/2$. The same implication holds for a weak inequality. These are fixed-index statements.

**Corollary D (size of minimizing pieces).** Consider scalar Euclidean open or quasi-open sets. Suppose a set of volume $V$ and $p_n\le E$ has no competitor in its class strictly decreasing every one of the first $n$ entries. If it is open, it has at most $n$ connected components and the sum of their diameters is bounded by
$$
b_D V^{1/D} E^{(D-1)/2}.
$$
Here $b_D$ is the Euclidean cutting coefficient in §4 and one can use $b_2=\sqrt{247/396}$. For a quasi-open set there is a partition modulo a set of zero Sobolev capacity into at most $n$ quasi-open pieces whose Dirichlet forms split as an orthogonal direct sum. This preserves the entire Dirichlet spectrum, and the essential diameters of the pieces obey the same sum bound. The essential diameter is the diameter of the support of the volume measure of the piece. Each piece admits a representative modulo polar sets with this ordinary diameter, and the original quasi-open set has a bounded representative modulo polar sets. One may always use $E=E_n$ from (1), or $E=75n$ in the plane, under the stated minimality hypothesis. For a minimizer of the individual $n$th eigenvalue one may use the optimal normalized value itself. The mutual distances of disconnected pieces need not be bounded.

### 1.1. Relation to earlier results

For scalar Euclidean domains, [Mazzoleni and Pratelli, arXiv:1112.0203v1, Proposition 2.1, p. 5](https://arxiv.org/pdf/1112.0203v1#page=5) already give a simultaneous replacement in a cube for bounded $\lambda_k$. Their opening argument for Theorem A on the same page also uses a reference domain at high energy.

[Bucur and Mazzoleni, arXiv:1410.5179v1, Theorem 1.1 and the discussion on p. 2](https://arxiv.org/pdf/1410.5179v1#page=2) give a unit-volume replacement with a diameter bound depending only on the dimension and the spectral window. One set works for every input eigenvalue in the window. Their theorem also controls perimeter and they discuss the quasi-open case. Immediately before [Theorem 3.3, p. 7](https://arxiv.org/pdf/1410.5179v1#page=7) they use the sum of component diameters for disconnected sets. [Mazzoleni, Rendiconti del Seminario Matematico della Università di Padova 135 (2016)](https://ems.press/journals/rsmup/articles/13888) treats boundedness of minimizers.

Our quantitative targets are the specific side bounds of order $E^{(D-1)/2}$ and $n^{(D-1)/D}$ at unit volume, the explicit planar constants and the corresponding comparisons on flat manifolds with ambient bundles. We make no priority claim for polynomial dependence in general or for a bound independent of the index in a fixed spectral window. We give no perimeter comparison and do not claim that the constants or powers are optimal.

For minimization of the first eigenvalue on Riemannian manifolds, including compact existence and a noncompact counterexample in the general setting, see [Lamboley and Sicbaldi, arXiv:1907.08159v1](https://arxiv.org/abs/1907.08159v1). For scalar small-area Faber–Krahn estimates on flat surfaces compare [Léna, arXiv:1501.02558v1, §§2.1–2.2](https://arxiv.org/pdf/1501.02558v1#page=3) and [Bérard, Helffer and Kiwan, arXiv:2007.09219v1, §3](https://arxiv.org/pdf/2007.09219v1#page=5). [Freitas and Wang, arXiv:2506.04341v1, Conjecture 1.1](https://arxiv.org/pdf/2506.04341v1#page=3) ask for a single small-area range for Pólya's inequality on the cylinder simultaneously at all indices. Our conditions depend on the index and leave this problem open.

Two recent preprints by Goel concern related Euclidean objectives. [Hexagon 2612.07153v1](https://hexagonmath.org/2612.07153v1) studies convergence in measure of near optimizers for Riesz means and sums of eigenvalues. [Hexagon 2612.10837v1](https://hexagonmath.org/2612.10837v1) studies packing and the loss of counts under overlap removal with a change of frequency. Here the comparison gives a competitor for every entry of a finite list at the prescribed volume. We use neither preprint as an input. These identifiers refer to Hexagon.

### 1.2. Proof strategy

Section 2 describes a simultaneous cut of several regions with small individual volume. Section 3 computes the constants for surfaces. Section 4 proves the cube construction by induction on the contributing ranks. Section 5 uses spherical cuts to treat arbitrary complete flat manifolds. Section 6 removes the window by an eigenvalue ratio estimate and proves the individual surface comparison. Section 7 treats quasi-open sets and the diameter bound. Section 8 identifies the formal verification boundary. Appendix A proves the capacity statement needed for the quasi-open assertion in Corollary D.

## 2. One cutoff for a partition of sections

Rescale the metric by $V^{-2/D}$ so the starting volume is one. All normalized entries are unchanged. During the proof a set of volume $v$ is returned to unit volume by the same convention. Thus length parameters are multiplied by $v^{-1/D}$ and eigenvalues by $v^{2/D}$. A rescaling need not be a self-map of the quotient.

### 2.1. Analytic conventions

The finite-volume forms considered here have compact resolvent. For the ambient spaces it suffices to have a positive injectivity radius. Extend by zero and apply a local Sobolev estimate to $|u|$, using $|\nabla |u||\le|\nabla^{\mathcal F}u|$ almost everywhere. A locally finite covering by balls of fixed radius with uniformly bounded overlap gives an ambient $H^1$ to $L^p$ bound for some $p>2$. Such a covering is obtained from a separated net at a radius smaller than one tenth of the injectivity radius, using Euclidean volume comparison inside the enlarged balls. Summing the local bounds uses $\|a\|_{\ell^p}\le\|a\|_{\ell^2}$. On a tail of volume $w$, the squared $L^2$ norm is bounded by $w^{1-2/p}\|u\|_p^2$. Local compactness therefore implies global compactness on the Dirichlet space. The spectra of disjoint components combine with multiplicities, since compactly supported tests meet only finitely many components.

Let $H$ be the Dirichlet operator and $q$ its energy form. For a real bounded Lipschitz function $f$ and $u$ in the operator domain,
$$
q(fu)=\operatorname{Re}\langle Hu,f^2u\rangle
+\int|\nabla f|^2|u|^2 .
\tag{5}
$$
This follows by the product rule in flat charts. When $f\ge0$, $fu$ belongs to the Dirichlet space of the intersection with $\{f>0\}$. Approximate $u$ by smooth compactly supported sections in the form norm. Multiply first by $(f-\xi)_+$ for $\xi>0$. These products have compact support in the new open set and admit smooth approximations there. Let $\xi\downarrow0$ using the Lipschitz product rule and dominated convergence, including the fact that $\nabla f=0$ almost everywhere on $\{f=0\}$.

### 2.2. Distance along a family of sections

Let $x$ range over a circle or a closed interval of length $P$. The families used below are parallel sections over a quotient circle, periodically folded parallel sections in Euclidean space, and concentric spheres over an interval of radii. In a folded family, $L(x)$ is the sum of the $(D-1)$-volumes over all translates of a section. In each case $L$ is the measure occupied by the open domain in that section and $\int L\le1$ by Fubini or polar coordinates. The section measure is lower semicontinuous by openness and Fatou's lemma in local coordinates. For the spherical family the continuous factor $x^{D-1}$ is included. Each section has zero ambient volume. Products with Lipschitz functions of $x$ satisfy $|\nabla f(x)|=|f'(x)|$ almost everywhere in these regions.

If $L$ vanishes somewhere, the corresponding section is empty, because the relative intersection is open. This permits a cut with no loss. Otherwise $L$ has a positive minimum and is finite almost everywhere. Choose a positive integer $N$ and partition the circle or interval into $N$ successive subintervals of equal occupied mass, using a cumulative integral of $L$. This integral is continuous and strictly increasing. On each interval $(b,b')$ put
$$
\delta(x)=\min\left(\int_b^x L(t)^{-1/(D-1)}\,dt,\quad
                          \int_x^{b'}L(t)^{-1/(D-1)}\,dt\right).
\tag{6}
$$
Use zero for the reciprocal on the null set of infinite $L$. Put $\delta=0$ off the family and on all partition boundaries. This is a bounded Lipschitz function on the ambient space, strictly increasing then strictly decreasing as a function of $x$ in each subinterval. In the periodic construction take its periodic lift. On the family $|\delta'|=L^{-1/(D-1)}$ almost everywhere.

For $c>0$ put $\eta=\sinh(c\delta)$ and
$$
m_t=\int_{\{\delta\ge t\}} L(x)\,dx,\qquad z_t=\sinh^2(ct),\qquad t>0 .
$$
Then $m_t<1$ since a neighborhood of each endpoint survives and has positive occupied mass. The desired cutoff will use one level $t$ for the whole partition.

### 2.3. Finding a common level

Suppose $m_t z_t<K$ for all $t>0$. For any $t_0>0$ put $w=\exp(c(\delta-t_0)_+)$. The layer integral gives
$$
\begin{aligned}
U:=\int wL&=\int L+\int_{t_0}^\infty c e^{c(t-t_0)}m_t\,dt
\le 1+K/\sinh^2(ct_0),\\
W:=\int(wL)^{-1/(D-1)}
&\le 2N\left(t_0+\frac{D-1}{c}\right).
\end{aligned}
\tag{7}
$$
Indeed, $\sinh(ct)\ge e^{c(t-t_0)}\sinh(ct_0)$ for $t\ge t_0$. For the second bound change variables from $x$ to $\delta$ on both monotone parts of each interval and use (6). The resulting integral is bounded by the integral of $e^{-c(s-t_0)_+/(D-1)}$ over $s\ge0$ on each part. Hölder's inequality yields
$$
P^D\le U W^{D-1}.
\tag{8}
$$
In particular a larger $P$ forces a level with $m_t z_t\ge K$. It is important that the first integral in (7) uses the **total** mass, whereas the Poincaré estimate below uses the mass of each individual interval.

### 2.4. The trial spaces

Fix $j\le k$ and let $A_j$ be the span of the first $j$ eigensections, ordered arbitrarily inside a multiple eigenvalue. Set $\lambda=\lambda_j\le E$ and
$$
M_0=\sup_{\substack{u\in A_j\\\|u\|=1}}\|\eta u\|^2,\qquad
Y_0=\sup_{\substack{u\in A_j\\\|u\|=1}}q(\eta u).
$$
All norms are ambient $L^2$ norms. Write $S_i$ for the part of the domain over the interior of partition interval $i$. The multiplier $\eta$ vanishes at every partition surface, so its products belong to the orthogonal sum of the form domains on $S_i$. This follows also by applying the approximation in §2.1 to the individual multipliers supported on their respective closed subintervals. A lower bound $\lambda_1(S_i)\ge E/\beta$ on each gives $EM_0\le \beta Y_0$. This step uses small mass on every $S_i$, even if their union is the entire domain up to measure zero.

Suppose further that the transverse sections satisfy
$$
c^2\int_{\mathrm{family}}\frac{|v|^2}{L(x)^{2/(D-1)}}\le
\gamma q(v)+\kappa\lambda\|v\|^2
\tag{9}
$$
for form-domain sections. Apply this to $u$ and $\eta u$ in the bound for $|\nabla\eta|^2$ from (6). The invariance of $A_j$ under $H$ gives
$|\langle Hu,\eta^2u\rangle|\le\|\eta Hu\|\|\eta u\|\le\lambda M_0$
for unit $u$. Thus (5) yields
$$
Y_0\le\lambda M_0+\gamma(\lambda+Y_0)+\kappa\lambda(1+M_0).
\tag{10}
$$
At a chosen level write $z=z_t$, $m=m_t$, $\chi=(1-\eta^2/z)_+$, $N_u=\|\chi u\|^2$. This gives trial sections on the surviving open set $\Omega'=\Omega\cap\{\delta<t\}$. For unit $u\in A_j$,
$$
N_u\ge1-2M_0/z .
\tag{11}
$$
Centering the spectrum of $H|_{A_j}$ at $\lambda/2$ gives
$$
\operatorname{Re}\langle Hu,\chi^2u\rangle
\le(\lambda/2)(N_u+\|\chi^2u\|)
\le\lambda N_u+\tfrac{\lambda}{4}\|(1-\chi^2)u\|^2 .
$$
The second step is $2x\le1+x^2$. For $b\ge0$ one has $(1-(1-b)_+^2)^2\le32b/27$, by maximizing $b(2-b)^2$ on $[0,1]$. Thus the excess is at most $(8/27)M_0\lambda/z$. Differentiating $\chi$ on $\{\eta^2<z\}$ and using (9) on $\eta u$ gives
$$
\int|\nabla\chi|^2|u|^2
\le\frac4z(1+1/z)(\gamma Y_0+\kappa\lambda M_0).
$$
We conclude that
$$
\frac{q(\chi u)}{\lambda}
\le N_u+\frac1z\left(\frac8{27}M_0+
4(1+1/z)(\gamma Y_0/\lambda+\kappa M_0)\right).
\tag{12}
$$
The estimates below ensure $N_u>0$. Consequently the common multiplier preserves the dimension of every trial space and min–max gives the claimed bounds for all prefixes. Since $m z>0$, at least one subinterval has a closed central interval of positive length removed. This separates the portions on either side. For the circle it leaves a subset over a proper open arc. For an interval of radii the cut separates an inner ball from the region outside a larger ball.

## 3. Explicit cuts in dimension two

Throughout this section $V=1$. In the quotient case assume (2). For $E>12$ we have $r^2>\pi$, and the total area in either compact case exceeds two.

### 3.1. A small-area bound on surfaces

For a relatively compact smooth region $F$ of area at most one on any of the four surfaces,
$$
|\partial F|^2\ge4\pi |F|.
\tag{13}
$$
In fact any noncontractible closed curve has length at least $r$, by lifting to the plane. If at least two boundary curves are noncontractible, this gives $|\partial F|\ge2r$. If there is exactly one, it represents zero in $H_1(M;\mathbb Z/2)$ since the entire boundary does. The exponents in its deck transformation are even. For the Klein bottle, reducing the two generator exponents modulo two gives a homomorphism to $(\mathbb Z/2)^2$ compatible with $aba^{-1}=b^{-1}$. On the cylinder and the open Möbius band there is just one exponent. A nonidentity deck transformation with even exponents displaces every point by at least $2r$. Its horizontal displacement has magnitude at least $2h$ if nonzero, and otherwise its vertical displacement has magnitude at least $2s$ in the compact cases.

If every boundary curve is contractible, lift each to a planar Jordan curve. The bounded disk it encloses projects injectively. Indeed its distinct deck translates have disjoint boundaries and equal finite area, hence their interiors cannot overlap. The symmetric difference of $F$ and all the projected disks has no jump across any boundary arc. Its indicator is constant almost everywhere by connectedness. In the compact cases the sum of the disk areas therefore dominates either $|F|$ or $hs-|F|$, both at least $|F|$. In the noncompact cases the symmetric difference cannot have full measure. The planar isoperimetric inequality and summation prove (13).

By Schwarz rearrangement,
$$
|U|\lambda_1(U,\mathcal F)\ge\pi j_{0,1}^2>18.15
\tag{14}
$$
for every open $U$ on these surfaces of area at most one. For clarity, exhaust $U$ by relatively compact smooth subdomains, and on each connected component use the scalar first eigenfunction. Its positive regular levels satisfy (13), so coarea and Cauchy–Schwarz compare its energy from below to that of its radial decreasing rearrangement on the planar disk. This applies to the scalar ground state by the usual Pólya–Szegő argument, with smooth interior levels and no orientation requirement. For bundle sections apply the scalar bound to their modulus using diamagnetism, first on the smooth subdomains, then on $U$ by compactly supported tests. In the plane (14) is Faber–Krahn. The numerical bound follows from $j_{0,1}>2.404$, using $J_1(x)\ge(x/2)(1-x^2/8)>0$ for $0<x\le2.404$ and the positive lower alternating sum for $J_0(2.404)$ through the term of index five.

Thus a nonempty window has $E>18$. In this case $r^2\ge5E/8>63/8$. The comparison below needs only $s^2\ge63/8$ for a circular transverse fiber.

### 3.2. The section estimate

Use the base coordinate $x$ modulo $h$, so $P=h$. Changes of chart across the base point preserve section lengths for both shifted and reflected identifications. The same setup in the Euclidean plane folds parallel lines modulo an arbitrary period $P$. For a compact surface,
$$
\int_\Omega |v|^2/L(x)^2\le
\frac{q(v)}{\pi^2}+\frac{\|v\|^2}{s^2}.
\tag{15}
$$
On every proper open section of the vertical circle the Dirichlet interval inequality applies on each component, whose length is at most $L(x)$. The whole-circle case uses just $L(x)=s$. This explains the second term, which also covers arbitrary vertical holonomy. For a line fiber or a periodically folded planar family omit that term. In the folded case each interval has length at most the sum of section lengths over all translates. Apply the inequalities to compactly supported smooth sections first, and then pass to form limits.

Take
$$
N=\lceil E/12\rceil,\qquad c=3/2,\qquad K=10/3.
$$
Since $E\ge18$, one has $N\le E/8$. For $18\le E\le24$ use $N=2$, and for $E>24$ use $N<E/12+1$. Every interval carries area $1/N\le12/E$. Thus (14) gives $EM_0\le0.662Y_0$. Equation (15) gives (9) with $\gamma=9/(4\pi^2)<0.228$ and $\kappa=9/(4s^2\lambda)\le0.016$ in the compact cases, or $\kappa=0$ on line fibers. By (10),
$$
(1-0.228-1.016\cdot0.662)Y_0\le0.244\lambda,\qquad
Y_0\le2.46\lambda,\qquad M_0\le1.63.
\tag{16}
$$

### 3.3. The common level and gain

In the absence of a missing fiber suppose $m_t z_t<K$ at every level. Apply (7)–(8) with $t_0=3/2$. Since $\sinh^2(9/4)>22$,
$$
P^2<\frac{38}{33}\frac{13N}{3}\le\frac{247}{396}E<\frac58 E.
\tag{17}
$$
For the numerical inequality one may use $e>2.71828$, $(2.71828)^9>(9.487)^4$ and $1/9.487<0.1055$. Hence $P^2\ge247E/396$ already guarantees a common level with $mz\ge10/3$. In particular $0<m<1$ and $z>10/3$.

At this level (11) gives $N_u\ge1-3.26/z>0$. By (12) and (16),
$$
q(\chi u)/\lambda\le N_u+(2.84+2.35/z)/z .
$$
Here $(8/27)M_0\le0.49$ and $4(0.228\cdot2.46+0.016\cdot1.63)<2.35$. To control the excess note
$$
\begin{aligned}
(1-m)(2.84+2.35/z)+0.99\cdot3.26m
&\le(1-m)(2.84+0.705m)+0.99\cdot3.26m\\
&<3.30\le0.99mz .
\end{aligned}
$$
The middle expression is $2.84+1.0924m-0.705m^2$, whose maximum on the real line is below $3.30$. Rearrangement gives
$(1-m)q(\chi u)\le(1-m/100)\lambda N_u$.
By min–max,
$$
p_j(\Omega')\le(1-m/100)p_j(\Omega),\qquad 1\le j\le k .
\tag{18}
$$
Here $|\Omega'|=1-m$ and all the inequalities use the same open set. On the plane this step holds at every cutting period $P$ with $P^2\ge247E/396$. The missing-section case has $m=0$ and requires no multiplier.

### 3.4. Opening the quotient

A missing fiber puts the domain in the chart over the complement of a point in the base circle. This chart preserves the Dirichlet form, since compactly supported tests correspond both ways. A positive area cut puts the remainder over a proper open arc. Either chart gives an open planar strip in the line-fiber cases.

For a compact surface the first chart is an interval times a circle of circumference $s$. View the remainder as an open set in the corresponding infinite cylinder. Its restricted bundle extends over that cylinder with the vertical holonomy, since the base interval is contractible. After normalizing the remaining area $v$ to one, the circumference is $s/\sqrt v\ge r\ge\sqrt{5E/8}$ and all the normalized entries are still in the prescribed window. Repeat the line-fiber comparison with this circle as base. This gives a planar set. A positive loss at either stage strictly improves every entry by (18). If both cuts used missing fibers, the original set already lies in the successive charts with its restricted bundle trivial. Finally normalize the plane set back to the prescribed area. All rescalings preserve the entries $p_j$.

## 4. Fitting a whole vector into a cube

We give the packing argument in dimension $D$. Suppose Euclidean space has the following periodic cutting property at unit volume for each nonempty window $\lambda_n\le E$. Every period
$$
P\ge b_D E^{(D-1)/2}
$$
in any coordinate direction permits either a missing family of parallel hyperplanes or a removal of a volume fraction $m\in(0,1)$ which leaves an open set between successive gaps and multiplies every normalized entry through $n$ by at most $1-\eta_D m$, for some fixed $0<\eta_D<1$. Between successive gaps means that **each connected component** is in one of the parallel strips of width at most $P$. In the missing case set $m=0$. In dimension two §3 proves this with $b_2=\sqrt{247/396}$ and $\eta_2=1/100$. Section 5 establishes the property in all dimensions.

Fix $B_D>b_D$ and put $R(E)=B_D E^{(D-1)/2}$. Every scalar open set of volume one with $\lambda_n\le E$ has a competitor of volume one in $(0,R(E))^D$ whose first $n$ entries are no larger. The proof uses
$$
v^{1/D} R(v^{2/D}E)=v R(E).
\tag{19}
$$
Proceed by induction on $n$, at all feasible window levels simultaneously. Enumerate the first $n$ eigenvalues by contributing connected components, resolving ties so that each listed contribution is an initial segment of the corresponding component spectrum. Discard unused components and dilate the remaining union back to unit volume. Each entry weakly decreases.

If two or more components contribute, let the resulting volumes be $v_i$ and contributing ranks $n_i$. Then $\sum v_i=1$, $\sum n_i=n$, $n_i<n$. The unit-volume normalization of component $i$ has $\lambda_{n_i}\le v_i^{2/D} E$. By induction and (19) it has a replacement of volume $v_i$ fitting a cube of side $v_i R(E)$. Place these open cubes side by side along one coordinate inside the target cube. Boundaries may touch and stay excluded. The contributing ordered union decreases entrywise. Further eigenvalues of the new components can only decrease the ordered prefix.

If only one component contributes, we now have a connected domain of volume one. Fix $b_D E^{(D-1)/2}<P<R(E)$. Apply the periodic cut, discard unused components and normalize again. If several components contribute, the preceding paragraph finishes the step. Otherwise repeat on the new connected domain, cycling through all $D$ coordinate directions.

To check termination, let $m_i$ denote the volume fraction removed by the $i$th cut on the current unit-volume domain, and let $b_i'$ be the fraction of the remainder discarded as unused. In a step with just one contributing component the retained volume before dilation is $a_i=(1-m_i)(1-b_i')$. The first $n$ eigenvalues decrease by a factor at most $(1-\eta_D m_i)(1-b_i')^{2/D}$. If only one component ever contributes, the Euclidean Faber–Krahn lower bound on the first eigenvalue forces $m_i,b_i'\to0$. Otherwise a subsequence of factors bounded away from one would make the first eigenvalue tend to zero. After any $D$ consecutive steps the connected piece lies inside a box with all sides at most
$$
P\,(a_{i-D+1}\cdots a_i)^{-1/D}.
$$
Indeed, the strip in each coordinate is preserved under all later restrictions and enlarged only by the intervening dilations. Eventually the displayed side is smaller than $R(E)$. This proves finite termination and also covers $n=1$.

For a trivial rank-$d$ bundle use the scalar conclusion at index $n=\lceil k/d\rceil$ and repeat each entry $d$ times. In dimension two take $B_2=\sqrt{5/8}$. A square of side at most $r$ embeds in every quotient of the table by using the interior of a fundamental rectangle or strip. The ambient bundle trivializes on the square. Together with §3.4 this proves the window part of Theorem B. In the plane the square side can also be taken to be $c\sqrt{5E/8}$ at unit area, for any fixed $\sqrt{(247/396)/(5/8)}<c\le1$.

## 5. Spherical cuts and complete flat manifolds

This section proves the window comparison of Theorem A. Put $\sigma=2/D$, and let $F_m>0$ denote the Euclidean scalar Faber–Krahn constant in dimension $m$ at unit volume. We allow all $E\ge1$. The Euclidean cut argument below also works for $0<E<1$ whenever the window is nonempty, since then $E\ge F_D$. Constants in this section may depend on $D$ only.

### 5.1. A periodic Euclidean family or a spherical family

For the periodic family use a Euclidean coordinate folded modulo $P$, and let $S_i$ be as in §2. For the spherical family take radii $P\le x\le2P$ from a fixed center in a flat manifold with injectivity radius larger than $2P$. The ball chart is Euclidean, so the bundle on it is trivial. In either family take
$$
N=\left\lceil(4E/F_D)^{D/2}\right\rceil .
$$
Each $S_i$ is contained in a Euclidean chart or is a Euclidean open set, and has volume at most $1/N$. Faber–Krahn gives $\lambda_1(S_i)\ge4E$ and therefore $EM_0\le Y_0/4$. The partition is needed only if no section is missing.

In the periodic family, Euclidean transverse Faber–Krahn in dimension $D-1$ gives (9) with $\gamma=c^2/F_{D-1}$, $\kappa=0$. Each translated section is bounded in measure by the folded measure. In the spherical family we use the elementary estimate on a round sphere of radius $x$,
$$
L^{-2/(D-1)}\int |v|^2
\le C_D^{(1)}\left(\int |\nabla_{\mathrm{tan}}v|^2+x^{-2}\int |v|^2\right),
\tag{20}
$$
where the scalar function or section is supported in an open portion of area $L>0$. To see this on the unit sphere use a fixed finite set of smooth charts with uniformly comparable metric and volume elements on the supports of a smooth partition $\sum\phi_i^2=1$. Apply Euclidean Faber–Krahn on each chart to $\phi_i|v|$, whose nonzero region has coordinate volume at most $C L$. Summing and bounding the partition derivatives gives (20) for $x=1$, and scaling gives the formula at $x$. It suffices to do this for compactly supported smooth tests in the original open domain on each sphere, then integrate and take form limits.

For the spherical application $\lambda$ has a dimensional positive lower bound. Here is a proof independent of the topology. If the injectivity radius exceeds $P$, multiply a test section $u$ by $\varphi(\operatorname{dist}(x,y)/P)$ where the variable is $y$, the center $x$ is arbitrary and $\varphi$ is a fixed nonzero smooth radial bump supported inside the unit ball. On each ball $B_P(x)$ apply Euclidean Faber–Krahn at volume at most one. Integrate in $x$ and use the exact Euclidean ball chart at each $y$. The integrals of the squared bump and of its squared gradient in $x$ are $a_D P^D$ and $b_D' P^{D-2}$, and the cross term integrates to zero by radial symmetry. Thus
$$
\lambda_1\ge F_D-(b_D'/a_D)P^{-2}\ge F_D/2
\tag{21}
$$
for $P$ larger than a dimensional constant. Combining (20) and (21) gives (9) with $\gamma,\kappa\le1/16$ by fixing $c>0$ sufficiently small and $P$ sufficiently large. These choices also work for the periodic family.

### 5.2. The volume gain

By (10),
$$
Y_0\le(21/64)Y_0+\lambda/8,\qquad
Y_0\le\lambda/4,\qquad M_0\le1/16.
$$
Use $t_0=1/c$, $K=8/\sigma$ in (7). The no-cut bound (8) would give
$$
P^D\le (1+K/\sinh^2 1)(2DN/c)^{D-1}.
$$
As $N\le C E^{D/2}$ in the indicated ranges, a sufficiently large dimensional $b_D$ ensures that $P\ge b_D E^{(D-1)/2}$ rules this out and ensures the lower bound on $P$ in (21). Use a common level with $mz\ge8/\sigma$. Then $z>1$, $N_u\ge7/8$, and (12) gives
$$
q(\chi u)/\lambda\le N_u+2/z\le N_u(1+3/z).
$$
Since $(1-m)^\sigma\le1-\sigma m$, it follows that
$$
p_j(\Omega')\le(1-\sigma m/2)p_j(\Omega),\qquad 1\le j\le k .
\tag{22}
$$
This proves the periodic property needed in §4 and the same gain for a spherical cut. When there is a missing section one simply keeps the domain, with $m=0$.

### 5.3. Opening the manifold

Choose $B_D>b_D$ and put $C'_D=B_D$. Work initially at volume one. Choose $P\ge b_D E^{(D-1)/2}$, for instance $P=2b_D E^{(D-1)/2}$. Take $C_D$ sufficiently large that $\operatorname{inj}(M)>2P$ and a cube of side $B_D E^{(D-1)/2}$ lies in an injective Euclidean ball. Such a cube, with its trivial bundle, embeds isometrically by a flat chart. This gives the direction from the cube to the manifold.

Suppose first that the starting open domain is relatively compact. Cover its closure by finitely many balls of radius $P$ centered at $x_1,\ldots,x_l$. In the original metric process the shells $P\le\operatorname{dist}(x_i,\cdot)\le2P$ in sequence, always taking subsets of the current open set. If its volume before a step is $v\le1$, apply the spherical estimate in the metric scaled by $v^{-2/D}$. Both the injectivity radius and the working radius $P$ increase by the factor $v^{-1/D}$, and (22) keeps the normalized spectrum in the same window. Undo the rescaling before going to the next center.

After each step the remainder misses a sphere of radius between $P$ and $2P$ around the chosen center. Subsequent restrictions preserve all previously missing spheres. Every final connected component meets some original radius-$P$ ball and is therefore contained in the corresponding radius-$2P$ ball, by continuity of the distance and connectedness. Each such component is isometric to a Euclidean open set and the bundle on it is trivial. Use at most $k$ components contributing to the first $k$ entries, move their images disjointly into Euclidean space and dilate the union to volume one. Discarding unused components cannot change the first $k$ unnormalized eigenvalues, and dilation only decreases them. This proves the forward direction for relatively compact domains.

For an arbitrary open domain, use a countable radius-$P$ cover. If each shell already contains a missing sphere, the connected component argument just given applies to the original set. Otherwise the first shell without a missing sphere gives a positive removal. By (21) and (22) the resulting normalized entries are strictly smaller than all their original counterparts. Take a relatively compact open subset with unnormalized eigenvalues arbitrarily close from above for all $k$ entries, by compactly supported approximation of a finite trial family. Its volume is no greater than the volume after the cut. The strict improvement therefore survives for an appropriate choice of subset. Normalize to unit volume and use the relatively compact case, whose injectivity-radius hypothesis remains valid. This avoids an infinite limiting sequence of domain modifications. The Euclidean cube argument of §4 completes the window comparison.

## 6. Removing the assumed eigenvalue bound

### 6.1. A Euclidean reference domain

At unit volume write $a_j$ for the scalar Euclidean Dirichlet eigenvalues of an arbitrary open competitor. For $1\le j\le n$,
$$
a_n\le (1+4/D)(n/j)^{2/D}a_j.
\tag{23}
$$
This follows from the Riesz comparison of [Harrell and Hermi, arXiv:0705.3673v1, Theorem 2.1 and Corollary 2.8, (2.25), pp. 11–12](https://arxiv.org/pdf/0705.3673v1#page=11). In (2.25) take the upper index $k=n$ and use $a_n\le a_{n+1}$ and $\overline a_j\le a_j$, where the bar denotes the mean through $j$. We include an argument to specify the constants and the class of domains.

On a bounded open set choose an orthonormal Dirichlet eigenbasis $u_i$ with real entries. For one coordinate function $x$ put $c_{ij}=\langle x u_i,u_j\rangle$. Testing the weak equations and expanding $x u_i$ in the form domain gives
$$
\sum_j(a_j-a_i)c_{ij}^2=1,\qquad
(a_j-a_i)c_{ij}=-2\langle \partial_x u_i,u_j\rangle .
$$
The first identity is the product rule (5) with multiplier $x$, and the second follows by subtracting the equations tested against $x u_i$ and $x u_j$. For $s_i=(z-a_i)_+$, pair terms with $a_i,a_j<z$ and use $s_i-s_j=a_j-a_i$. When $a_i<z\le a_j$ use $s_i\le a_j-a_i$. Thus
$$
\sum_i s_i^2
=\sum_{i,j}s_i^2(a_j-a_i)c_{ij}^2
\le\sum_{i,j}s_i(a_j-a_i)^2 c_{ij}^2
=4\sum_i s_i\|\partial_x u_i\|^2 .
$$
Writing $R_\ell(z)=\sum s_i^\ell$, summing over coordinates gives $(D+4)R_2\le4zR_1$. Since $R_2'=2R_1$, $R_2(z)/z^{2+D/2}$ is nondecreasing. At $b=a_n$ the same inequality and $R_1(b)^2\le nR_2(b)$ give $R_2(b)\le16nb^2/(D+4)^2$. If $z_0=(1+4/D)a_j\le b$, then
$$
\frac{16j}{(D+4)^2 z_0^{D/2}}
\le\frac{R_2(z_0)}{z_0^{2+D/2}}
\le\frac{R_2(b)}{b^{2+D/2}}
\le\frac{16n}{(D+4)^2 b^{D/2}} .
$$
This proves (23), which is immediate also for $b<z_0$. Approximation of a finite trial family by compactly supported tests extends (23) by exhaustion to all finite-volume Euclidean open sets.

The unit cube has scalar eigenvalues $w_j\le 4\pi^2D j^{2/D}$, by counting positive lattice points with all coordinates at most $\lceil j^{1/D}\rceil$. In dimension two use the improvement
$$
w_j\le \tfrac52\pi^2j\qquad(j\ge1).
\tag{24}
$$
For $j\ge2$ choose $m$ with $m^2<j\le(m+1)^2$. If $j\le m(m+1)$ use the $m$ by $m+1$ positive lattice rectangle, whose top squared radius is $2m^2+2m+1$. It is at most $5j/2$ except possibly at $m=2$, $j=5$. In the other case use the $(m+1)$ by $(m+1)$ square with top squared radius $2(m+1)^2$, at most $5j/2$ except possibly at $(m,j)=(1,3),(2,7)$. Direct enumeration gives squared radii $2,5,10,13$ for $j=1,3,5,7$, respectively.

Given any Euclidean open set, if all its first $n$ entries satisfy $a_j\ge w_j$, replace it by the unit cube. Otherwise some $a_j<w_j$, so (23) gives
$$
a_n<4\pi^2(D+4)n^{2/D}<E_n .
$$
In the plane (23)–(24) give $a_n<(15/2)\pi^2n<75n$. Either way every Euclidean vector has a Euclidean competitor below its coordinates with last scalar entry below the required window. Repeat each entry $d$ times for the rank-$d$ bundle.

### 6.2. Completing a list on the manifold

Use $E=E_n$ in Theorem A and $E=75n$ in Theorem B. Given a manifold competitor, let $j$ be the number of entries among its first $k$ at most $E$. If $j>0$, apply the window theorem only to that initial segment. This produces a Euclidean open set improving or preserving those $j$ entries. Now apply the reference-domain argument to its **entire** first $k$ entries. They all lie below $E$, so the remaining entries also improve upon the corresponding manifold entries. When $j=0$ the unit cube itself works. Section 4 then puts the resulting vector inside the prescribed cube. Conversely, first reduce a Euclidean vector by the reference-domain argument and then embed the resulting cube into the manifold. This proves both unrestricted comparisons. Mutual comparison proves the assertions concerning nondecreasing objectives in the open class, including transfer of attainment.

### 6.3. An individual index at the threshold

For (4), Theorem B at $E=e_n$ gives the lower bound. If a surface competitor attains the infimum, neither opening can incur a positive loss. To get the upper bound even at the endpoint in (4), take $\sqrt{(247/396)/(5/8)}<c<1$ and fix $E>e_n$ close enough that $c^2 E<e_n$. The end of §4 places a tail of a scalar planar minimizing sequence in the square of side $c\sqrt{5E/8}$ at unit area. This square embeds in the rescaled surface. Repeating the scalar eigenvalues $d$ times proves (4). The fixed-index transfer at $4\pi n$ follows directly by applying the window theorem to a hypothetical violation.

## 7. Closed upper sets for quasi-open competitors

Take the ordinary Sobolev $H^1$ capacity and the Dirichlet space of sections vanishing quasi-everywhere off the prescribed set, using quasi-continuous representatives. For background on the scalar convention see [Kriventsov and Lin, arXiv:1710.00451v2, §2](https://arxiv.org/pdf/1710.00451v2#page=5). For a bundle the convention applies in orthonormal flat charts. The comparability on overlaps and the scalar modulus make it independent of the charts.

**Cube compactness.** In a fixed bounded open cube take quasi-open competitors of volume $V$ whose first $k$ normalized entries lie below a bounded sequence of target vectors converging coordinatewise. Extend the first $k$ orthonormal eigensections by zero to the cube. A subsequence converges weakly in $H^1_0$, strongly in $L^2$, and almost everywhere, simultaneously for these $k$ sections. Their limits remain orthonormal. The quasi-open set where the sum of squares of their norms is positive has volume at most $V$ by Fatou's lemma. Each limiting section belongs to its Dirichlet space. For any linear combination of the first $j$ limits the energy is bounded by the liminf of the corresponding energies and hence by the limiting $j$th target, divided by $V^{2/D}$, times the squared norm. Thus min–max gives a single set attaining all the upper bounds. If necessary enlarge it to volume exactly $V$ by adding the part of the cube on one side of a moving coordinate hyperplane. The volume varies continuously and domain inclusion preserves the upper bounds. This proves closedness of the cube's quasi-open upper set.

**Transfer into the cube.** For any quasi-open competitor take open supersets of volumes $V_i\to V$ by outer approximation. Their unnormalized eigenvalues are no larger. In §6.2 use a slightly reduced window, for example $(9/2)\pi^2(D+4)n^{2/D}$ in Theorem A or $(149/2)n$ in Theorem B. This is possible by §6.1 and gives room in (1) or (3) for the slight volume increase even at equality. Apply the open comparison to the supersets and normalize the Euclidean replacements back to volume $V$ by homotheties. They all fit inside the fixed target cube. Their normalized entries are bounded above by $V_i^{2/D}$ times the original eigenvalues, and also by the reduced window. Cube compactness gives a single quasi-open competitor below the original vector and within that window. The same argument applies from Euclidean space without a manifold constraint. For the reverse directions embed the open cube by its flat chart. Even when opposite faces meet in the ambient quotient, extension by zero is isometric on the form space of the open cube, first for compactly supported smooth tests and then by density. Polar sets are preserved locally inside the chart. The extension vanishes quasi-everywhere off the chart by membership in its Dirichlet space. Thus all the cube trial sections remain admissible on the embedded quasi-open competitor.

Finally, approximate any quasi-open set in the cube from outside by relatively open supersets in the cube, then shrink toward its center to restore volume. The resulting open vectors are bounded above by the initial vector multiplied by factors tending to one. Hence the quasi-open upper set is exactly the topological closure of the open upper set. For attainment, each vector dominates a cube vector bounded by the chosen common window. Minimize on the resulting nonempty compact part of the upper set, then pass to a realizing competitor by monotonicity. For continuous coordinatewise nondecreasing functions the equality of infima follows by taking the topological closure. These arguments make no assertion that each quasi-open optimizer has an open representative.

### 7.1. Diameter sum for the original optimizer

We prove Corollary D. Normalize to volume one. The ratio (23) holds also for quasi-open competitors. For completeness, on a bounded quasi-open domain a coordinate is a bounded multiplier preserving its Dirichlet space, so the two coordinate identities and summations in §6.1 apply verbatim, using the eigenbasis of the $L^2$ closure of the form domain. Bessel's inequality in the second identity suffices if one sums only over that closure. In the first identity $x u_i$ belongs to the form domain itself. The paired-sum estimate requires only the upper bound furnished by Bessel’s inequality. For an unbounded domain, intersect with increasing balls and approximate the trial family with radial cutoffs. Thus if $p_n\ge E_n$, (23) gives $p_j>w_j$ for all $1\le j\le n$ using the bounds of §6.1. In the plane the same strict conclusion follows at $75n$. This proves the asserted universal choices of $E$.

We use two observations on splitting. If a disjoint splitting with an orthogonal direct sum of Dirichlet forms preserves the first $n$ eigenvalues, each part of positive volume must contribute to that list. Otherwise discarding it and dilating the remainder strictly improves all entries. Resolve any ties by the initial-segment convention in §4. If one contributing part could strictly improve every entry of its own contributing list at its own volume, shrink its replacement slightly and distribute the freed volume by slightly dilating the other contributing parts. Each selected entry then strictly decreases. Sorting preserves strict improvement, since there are finitely many selected entries. The rescaled sets can be made disjoint even if initially unbounded. Before translating them, truncate with large balls and return each to its prescribed volume, preserving the strict inequalities by finite trial approximation. These observations apply recursively to every part, with its contributing rank and its own volume.

For an open domain split first into connected components. At most $n$ have positive volume, by the first observation. For a component of volume $v$ and contributing rank $m$ the normalized window is at most $v^{2/D}E$. If its diameter exceeded $b_D v E^{(D-1)/2}$, there would be a direction with projection length larger than that bound. The projection of a connected open set is an interval. After dilation to unit volume there could be no missing family of hyperplanes of period $b_D(v^{2/D}E)^{(D-1)/2}$ in that direction. The positive removal in §3 or §5 would strictly improve the entire contributing list, a contradiction. Summing over the components gives the open assertion.

We detail the modification for a quasi-open set $Q$, working at unit volume with the current scalar rank $m$ and current window $E'$. Let
$$
F=\mathbf1_{[0,\lambda_m(Q)]}(H_Q)L^2(Q),\qquad m'=\dim F,
$$
and take a real orthonormal eigenbasis $u_1,\ldots,u_{m'}$ of $F$. Thus the entire terminal cluster is included even if $m'>m$. The joint nonzero region $\{\sum_i|u_i|^2>0\}$ fills $Q$ up to measure zero. Indeed this quasi-open subset carries all the first $m$ trial spaces, and any volume deficit could be converted by dilation into strict improvement. The contributing rank used in the induction remains $m$.

In coordinates $(t,y)\in\mathbb R\times\mathbb R^{D-1}$, use the continuous $L^2(\mathbb R^{D-1})$ representatives of $t\mapsto u_i(t,\cdot)$ supplied by the one-dimensional Hilbert-valued Sobolev embedding. At period $P=b_D(E')^{(D-1)/2}$ put
$$
L(t)=\sum_{l\in\mathbb Z}
\left|\left\{y:\sum_{i=1}^{m'}|u_i(t+lP,y)|^2>0\right\}\right|.
$$
The measure of the nonzero set is lower semicontinuous under $L^2$ convergence, by taking an almost everywhere convergent subsequence and applying Fatou's lemma. Thus $L$ is lower semicontinuous and agrees almost everywhere with the folded section measure of $Q$. In particular its integral over a period is one.

If $L>0$ everywhere, the Euclidean cutting argument of §§2–5 gives strict improvement. Here are the details needed at this point. The transverse estimate (9) is used only for the chosen combinations and their products with $\eta$. At almost every section those functions are Sobolev functions supported in the indicated section up to null sets. Faber–Krahn applies to the quasi-open nonzero region of each slice, whose measure is bounded by $L(t)$. The same inequality on the partition pieces uses the quasi-open version of Euclidean Faber–Krahn, obtained by outer approximation. Products with the cutoff vanish quasi-everywhere off $Q\cap\{\delta<t\}$ at level $t$. All integral and min–max estimates therefore remain valid.

Consequently $L(t_0)=0$ for some $t_0$ in every direction. If the essential diameter is larger than $P$, choose a direction in which two points of the measure support have projections differing by more than $P$. Some hyperplane of the family $t=t_0+lP$ strictly separates these two points, so both sides have positive volume. Every eigenfunction in $F$ has zero $L^2$ trace on this hyperplane and remains admissible after deleting it. Indeed the one-dimensional Hardy inequality on the two half-lines normal to the hyperplane gives $\int |u_i|^2/\operatorname{dist}(x,H)^2<\infty$ for this hyperplane $H$. Cutting off in a shrinking neighborhood of $H$ now converges in $H^1$, and the cutoffs lie in $H^1_0(Q\setminus H)$. Min–max and inclusion already preserve the first $m$ entries. More strongly, Appendix A shows that $Q\cap H$ has zero capacity. Thus deleting the interface preserves the entire form domain. After deletion the form is the orthogonal direct sum on the two open half-spaces intersected with $Q$. For this last assertion an admissible function has zero trace on $H$, so the same trace cutoff approximates it by functions vanishing near $H$, which split into the two half-spaces.

Both contributing ranks are strictly smaller than $m$. Recurse on the two pieces. A positive-volume split at rank one would contradict the first observation, so the process terminates in at most $n$ positive-volume pieces. At each split the entire spectrum is preserved and the two contributing ranks add up to the parent rank. Returning a terminal piece of original volume $v$ to its original scale, (19) bounds its essential diameter by $b_D v E^{(D-1)/2}$. Summing proves the claim.

Finally, a quasi-open set $Z$ of measure zero is polar, as in [Mazzoleni (2016), Lemma 2.5, p. 210](https://ems.press/content/serial-article-files/43912?nt=1#page=4). For each $\xi>0$ take open $G$ of capacity less than $\xi$ with $Z\cup G$ open. These two open sets agree almost everywhere, so their capacities agree by the definition using an almost everywhere lower bound on the open set. Hence $\operatorname{cap}(Z)\le\operatorname{cap}(Z\cup G)<\xi$. The portion of a quasi-open piece outside the support of its volume measure is such a $Z$. Deleting it leaves a representative whose closure is the support and whose diameter is the essential diameter. The same reasoning applied to the original set outside the finite union of these supports yields a bounded representative. Only the intersection of each splitting hyperplane with the current piece has been shown to be polar. No capacity assertion about an entire ambient hyperplane is needed.

## 8. Formal verification and dependencies

The analytic proof is independent of the accompanying Lean file. Its background inputs include the Dirichlet variational principle and spectral theorem, Sobolev approximation, compactness and coarea, the Euclidean isoperimetric and Faber–Krahn inequalities, and the explicit spectrum of a Euclidean cube. The ratio estimate (23) is derived in §6.1. No conjectural planar spectral bound is an input.

The companion module [`Prism.ContainerProof`](../../lean/Prism/ContainerProof.lean) imports only Mathlib modules. It was checked with Lean v4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository’s [`lean/`](../../lean/) directory, run `lake build Prism:elabArts` followed by `lake env lean -j2 Check.lean`. The separate [check file](../../lean/Check.lean) queries all 25 public theorems. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`.

| Namespace in the companion file | Scope |
|---|---|
| `FlatContainers.Flat` | Numerical Faber–Krahn check, whole-circle correction, scalar steps in (10)–(12), (16) and the quadratic bound for (18). |
| `FlatContainers.Slices` | Ceiling estimate, hyperbolic sine bound and (17). The theorem `all_prefixes` takes the no-cut integral product bound and scalar form data with min–max as hypotheses and concludes a single improving level for all coordinates. |
| `FlatContainers.Envelope` | The positive-quadrant count for (24), scalar implication from the two-dimensional Riesz comparison, reference-domain argument and repeated entries. The theorem `surface_comparison` deduces the three-way equality from analytic hypotheses on the square, planar ratios, chart embeddings, the low initial segment and its realization in the square. |

To instantiate `surface_comparison`, use complete spectral profiles with entry zero equal to entry one. For positive $d,j$, `index d j` is the ceiling of $j/d$, and `index d 0 = 1`. This convention makes the two chart inclusions literal inclusions of full profiles. The theorem takes the ratio bound `hr`, the low segment comparison `hB` at entries $\le 75n$, and the square realization `hC` for a prefix strictly below $75n$ as hypotheses. It does not invoke `ratio` or `all_prefixes` internally.

The differential and geometric arguments, the existence of the realization maps, the Sobolev limits and the higher-dimensional estimates are outside these Lean proofs. In particular these statements do not constitute a formal proof of Theorems A and B.

The public [Palomar entry PALOMAR-2026-12-24-000295 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000295&version=1), linked from [Hexagon 2612.07153v1](https://hexagonmath.org/2612.07153v1), describes a conditional formalization concerning Riesz means and asymptotic convergence to the ball. We use no theorem or code from that project. The comparison here concerns simultaneous finite spectral vectors and a bounded container. Absence of an identified matching public formalization is not a priority claim.

## Appendix A. Polar splitting

We prove the capacity assertion used in §7.1. Let $Q$ be the quasi-open set at a step of the induction, let $F$ be the full spectral space through $\lambda_m(Q)$ as defined there and suppose its joint nonzero region fills $Q$ up to measure zero. Let $\Pi$ be a hyperplane with $F\subset H^1_0(Q\setminus\Pi)$. We show that $\operatorname{cap}(Q\cap\Pi)=0$.

Let $R=(1+H_Q)^{-1}$ and $R_0=(1+H_{Q\setminus\Pi})^{-1}$, both acting by their variational definitions on real $L^2(Q)$. These are compact self-adjoint operators. On nonnegative inputs $f$, both outputs are nonnegative by testing with the negative part, and $Rf\ge R_0 f$ by subtracting the equations and testing with $(R_0f-Rf)_+$. This is an admissible test in the smaller form domain since $Rf\ge0$ quasi-everywhere and $R_0 f$ vanishes quasi-everywhere off $Q\setminus\Pi$.

The operator $T=R-R_0$ annihilates $F$ because every eigenfunction used there remains admissible in the smaller space and satisfies the same weak equation. Fix $f\ge0$ and let $g=Tf$. Then $g\ge0$ and $g\perp F$. If $u\in F$ is an eigenfunction of $R$ with eigenvalue $\alpha$, then
$$
\beta=\|R|_{F^\perp}\|<\alpha
$$
since the terminal cluster is complete. Positivity preservation gives $R^j|u|\ge|R^ju|=\alpha^j|u|$ for each positive integer $j$. Hence
$$
0\le \alpha^j\langle g,|u|\rangle
\le\langle R^j g,|u|\rangle
\le\beta^j\|g\|_2\|u\|_2.
$$
It follows that $g$ vanishes on the nonzero region of every basis eigenfunction of $F$. Thus $g=0$ almost everywhere. Taking differences of nonnegative inputs gives $T=0$. In particular the form domains coincide. For example, the common resolvent range is dense in either domain in the form norm, since a vector orthogonal to the range in the form inner product is $L^2$-orthogonal to every right-hand side.

To pass to capacity, let $\xi>0$. By quasi-openness choose an open set $G$ with $Q\cup G$ open and a nonnegative $\eta\in H^1(\mathbb R^D)$ such that $\eta\ge1$ quasi-everywhere on $G$ and $\|\eta\|_{H^1}^2<\xi$. Cover $Q\cup G$ by the positive sets of a countable family of nonnegative smooth functions $\phi$ compactly supported there. Each $\phi(1-\eta)_+$ belongs to $H^1_0(Q)$, hence also to $H^1_0(Q\setminus\Pi)$. All vanish quasi-everywhere on $\Pi$. Consequently $\eta\ge1$ quasi-everywhere on $Q\cap\Pi$. This proves that its capacity is at most $\xi$, hence zero.

There are finitely many such splits. Their deleted intersections form a polar set, as do the final deletions outside the supports of the volume measures in §7.1. This proves the claimed partition and completes Corollary D.
