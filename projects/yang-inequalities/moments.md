# Reconstructing symmetric moment matrices from Yang's inequalities

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This manuscript has not undergone human peer review.

[Optimal growth in all dimensions](extremal.md) · [Verification](../../VERIFICATION.md)

## Statement

Fix a **real** number $d>0$. Let
$$
 0<a_0\le a_1\le\cdots,\qquad a_i\longrightarrow\infty .
$$
Indices in this note start at zero. Put
$$
 p(x,t)=(t-x)\bigl(dt-(d+4)x\bigr),\qquad
 Y_n(t)=\sum_{i<n}p(a_i,t).
$$
We compare the following conditions on this one sequence.

* **Yang inequalities.** At every index $n$, $Y_n(a_n)\le0$.
* **Moment bounds.** There is a symmetric array of nonnegative real numbers $M_{ij}$ such that, for every $i$,
$$
 \sum_j(a_j-a_i)M_{ij}=d,\qquad
 \sum_j(a_j-a_i)^2 M_{ij}\le 4a_i. \tag{1}
$$
* **Moment identities.** There is such an array with equality in the second relation of (1) at every row and with $M_{ij}=0$ at equal levels, including the diagonal.
* **Finite tests.** For every pair $f,g$ of finitely supported real lists on the indices satisfying
$$
 f_i-f_j\le (a_j-a_i)(g_i+g_j)\qquad(a_i<a_j), \tag{2}
$$
one has
$$
 d\sum_i f_i\le4\sum_i a_i g_i. \tag{3}
$$

Every sum in (1) is required to converge. The first is automatically absolutely convergent when it converges, since the negative terms in each row are finite in number. The coefficients in (2) may depend on the label even within a repeated level. No sign hypothesis is imposed separately. In fact (2) already forces $g_i\ge0$ by testing against arbitrarily high indices outside both supports.

**Theorem 1.** The four conditions are equivalent. One array satisfying the moment identities realizes the maximal possible support off equal levels, simultaneously for every pair. More precisely, for $a_i<a_j$ it satisfies
$$
 M_{ij}>0
 \quad\Longleftrightarrow\quad
 Y_n(a_n)<0\ \text{for every }n\text{ with }a_i<a_n<a_j. \tag{4}
$$
For every array satisfying only the moment bounds, the implication from left to right still holds.

**Theorem 2.** Strict Yang inequalities at every $n$ with $a_0<a_n$ are equivalent to strict inequality in (3) for every nonzero pair satisfying (2).

**Theorem 3.** A positive nondecreasing finite list $a_0,\ldots,a_m$ is the beginning of some infinite sequence as above satisfying the moment identities if and only if $Y_n(a_n)\le0$ for every $n\le m$. The same criterion applies to continuation with the moment bounds.

Thus the moment equalities place no further restrictions on any prescribed finite prefix or any fixed divergent sequence once the scalar tests at all relevant ranks hold. This concerns numerical diagonal moments. The matrix need not be the sum of squared entries of commuting coordinate operators. For the distinction in dimension two, see the [geometric comparison and strict separation](plane.md).

## Relation with trace identities

For integer $d$, the model is motivated by the sum of the two position moments over the $d$ Cartesian axes. [Levitin and Parnovski, Theorem 1.1 and the discussion of coordinate multiplication](https://arxiv.org/pdf/math/0102144#page=3) describe the first commutator identity. The spectral Cauchy and completeness estimates for the commutator source give the corresponding quadratic cost. For the planar form implementation see [the first and second position sums](../../lean/Gpt/FlatDomainYangSums.lean).

The forward route from commutator sums to spectral bounds is classical. See [Harrell and Hermi, Lemma 2.1 and equation (2.6)](https://arxiv.org/pdf/0705.3673#page=5) for a trace identity with an explicit contribution across the cutoff. The divided-difference condition (2) is the discrete Harrell–Stubbe condition (H1), with $r=-2g$ when the tests are functions of the level. [Ashbaugh and Hermi, pages 10–11 and Theorem 7](https://arxiv.org/pdf/0712.4396#page=10) give that condition and the corresponding operator-based estimate. Their [Theorem 16](https://arxiv.org/pdf/0712.4396#page=23) compares a family of powers with the Yang exponent. Here the inverse question is whether the inequalities at the listed energies alone allow one to **construct** every row of an exact numerical matrix. The following construction also explains the precise effect of equality levels on all possible supports.

## Necessity and forbidden crossings

Fix a matrix satisfying (1). For $t=a_n$ and $i<n$, set $h_i=t-a_i\ge0$. For $j<n$ one has
$$
 h_i^2(a_j-a_i)=h_i(a_j-a_i)^2+h_i h_j(a_j-a_i).
$$
For $j\ge n$ one has $h_i^2(a_j-a_i)\le h_i(a_j-a_i)^2$. Multiply by $M_{ij}$, sum in $j$, and use (1). The result is
$$
 p(a_i,t)\le\sum_{j<n}h_i h_j(a_j-a_i)M_{ij}.
$$
Summing in $i<n$ cancels the right side by symmetry. If $a_i<t<a_j$ and $M_{ij}>0$, the discarded amount $h_i(a_j-a_i)(a_j-t)M_{ij}$ is strictly positive. This proves the Yang inequalities and necessity in (4).

## Grouping and upper roots

Write the distinct levels as $x_0<x_1<\cdots$ with multiplicities $k_n$. Each group is finite. Let
$$
 N_n=\sum_{i<n}k_i,\qquad S_n=\sum_{i<n}k_i x_i,\qquad
 P_n(t)=\sum_{i<n}k_i p(x_i,t).
$$
At every label of group $n$, the Yang expression is $P_n(x_n)$, since entries at the same level contribute zero. Assume from now on that every $P_n(x_n)\le0$.

Set $r_0=x_0$. For $n\ge1$ let $r_n$ be the upper root of $P_n$. This quadratic has leading coefficient $dN_n>0$. Since it is nonpositive at $x_n$, its roots are real and $r_n\ge x_n$. Further,
$$
 d r_n<(d+4)x_n\quad (n\ge1).
$$
Otherwise all its summands at $r_n$ would be strictly positive by the strict ordering of the groups. We have
$$
 P_{n+1}(r_n)=k_n p(x_n,r_n)\le0,
 \qquad x_n\le r_n\le r_{n+1},\qquad r_{n+1}\ge x_{n+1}>x_n.
$$
Define
$$
 \theta_n=\frac{r_{n+1}-r_n}{r_{n+1}-x_n}.
$$
Then $0\le\theta_n\le1$. For $n\ge1$ the share is positive. If $r_n=x_n$ it is one, and if $r_n>x_n$ then $P_{n+1}(r_n)<0$. Also $P_n(x_n)<0$ forces $r_n>x_n$, hence $\theta_n<1$.

Grouping is essential to this formula. For example, with $d=2$ the prefix $1,1,1,1,3,3$ satisfies all scalar tests. If the four identical starting rows were to send their entire masses to the first label at 3, it would already incur cost 16 against a budget of 12. Handling the two labels as a group avoids this excess at the first one.

## A common target mean

We work with directed masses $F_{ij}\ge0$ on groups, moving strictly upwards. A group $i$ needs net outgoing mass $d k_i$. Its cost counts both incoming and outgoing mass, each multiplied by the absolute difference of the endpoint levels. The target cost is $4k_i x_i$.

Immediately before group $n$ is introduced, let $b_i(n)$ be the mass still to be sent by group $i<n$. Unintroduced rows have zero residual. The construction assigns the same required mean destination $r_n$ to all pending masses. The two invariants at this stage are
$$
 \sum_{i<n} b_i(n)=dN_n,\qquad
 \sum_{i<n} x_i b_i(n)=A_n,\qquad
 A_n=(2d+4)S_n-dN_n r_n . \tag{5}
$$
Initially both sums are zero.

At stage $n$ write $x=x_n$, $k=k_n$, $N=N_n$, $S=S_n$, $r=r_n$, $r'=r_{n+1}$, $\theta=\theta_n$. For each $i<n$ set
$$
 F_{in}=\theta b_i(n),\qquad b_i(n+1)=(1-\theta)b_i(n).
$$
The new row starts with
$$
 b_n(n+1)=s_n=dk+\theta dN .
$$
Thus the new row receives $\theta dN$ and the first invariant propagates. The old rows preserve their target means since
$$
 \theta x+(1-\theta)r'=r.
$$
The new row's cost equation is
$$
 (r'-x)s_n+\theta(dNx-A_n)=4kx . \tag{6}
$$
To check it, expand the difference of the two root equations,
$$
 0=P_{n+1}(r')-P_n(r)
  =(r'-r)\bigl(dN(r'+r)-(2d+4)S\bigr)
    +k(r'-x)\bigl(dr'-(d+4)x\bigr).
$$
Divide by $r'-x>0$ and use the definitions of $A_n$ and $s_n$. This gives exactly (6). The incoming cost is $\theta(dNx-A_n)$ by (5), and the reserved outgoing cost is $(r'-x)s_n$. The same identity gives
$$
 (1-\theta)A_n+s_n x
   =(2d+4)(S+kx)-d(N+k)r'=A_{n+1},
$$
proving the second invariant by induction.

## No residual cost at infinity

A finite-stage balance does not suffice for exact moments in infinitely many rows. Fix a row $i$ and take $n>i$. Put $v_n=b_i(n)r_n$. At each step
$$
 b_i(n)-b_i(n+1)=F_{in},\qquad
 v_n-v_{n+1}=x_n F_{in}.
$$
Hence $v_n$ is nonnegative and decreases to some $L\ge0$. Since $r_n\ge x_n\to\infty$, $b_i(n)\to0$. For $m\ge n$ we have
$$
 v_n-v_m\ge x_n\bigl(b_i(n)-b_i(m)\bigr).
$$
Pass first to $m\to\infty$. The root bound then gives
$$
 d v_n\le (d+4)x_n b_i(n)\le(d+4)(v_n-L).
$$
Passing to $n\to\infty$ yields $dL\le0$, hence $L=0$. In particular both nonnegative outgoing series have the exact sums
$$
 \sum_{j>i} F_{ij}=s_i,\qquad
 \sum_{j>i} x_j F_{ij}=s_i r_{i+1}.
$$
Together with the finite incoming sums in (5), these give
$$
 \sum_j(F_{ij}-F_{ji})=dk_i,\qquad
 \sum_j(x_j-x_i)(F_{ij}-F_{ji})=4k_i x_i . \tag{7}
$$
The second equality is (6) at the birth of row $i$.

## Individual rows and maximal support

For a label $p$ in group $i$ and a label $q$ in group $j$ define
$$
 M_{pq}=\frac{F_{ij}-F_{ji}}{k_i k_j(x_j-x_i)}
 \quad(i\ne j),\qquad M_{pq}=0\quad(i=j).
$$
This is symmetric and nonnegative. For each fixed label $p$, first split the four nonnegative series for outgoing and incoming masses and their destination-weighted analogues. A total assigned to group $j$ is divided evenly over its $k_j$ labels. The sums agree at each block endpoint, so monotonicity of partial sums preserves convergence. After division by $k_i$ and subtraction, (7) gives the two identities in (1).

Suppose the levels of the two labels satisfy $x_i<x_j$ and every intermediate group $\ell$ has $P_\ell(x_\ell)<0$. Then $\theta_\ell<1$ throughout the intermediate groups. The positive initial mass $s_i$ still leaves $b_i(j)>0$. Since $\theta_j>0$, $F_{ij}>0$. This proves sufficiency in (4), simultaneously for all pairs. The argument allows equality at either endpoint. At equal levels (1) is insensitive to the entries of the matrix and we have chosen zero.

Two planar examples illustrate the distinction. For $a_n=2n+1$ every scalar inequality is an equality. Each off-diagonal entry other than a nearest-neighbour entry must vanish. The first moments then force $M_{n,n+1}=n+1$ successively. For $a_n=n+1$ direct summation gives $Y_n(a_n)=-n(n+1)$. Now the constructed matrix has positive entries between every pair of distinct levels.

## Finite multiplier tests

For an exact matrix put
$$
 T_{ij}=M_{ij}\bigl((a_j-a_i)f_i-(a_j-a_i)^2 g_i\bigr).
$$
The row sum is $df_i-4a_i g_i$. Symmetry and (2) give $T_{ij}+T_{ji}\le0$, also at equal levels. Choose $n$ so that $f_j=g_j=0$ for $j\ge n$. For $i<n$ the part of its row with $j\ge n$ is termwise nonpositive. Keeping the finite square and adding opposite entries proves (3). There is no exchange of two infinite sums here.

Conversely, fix $n$, put $t=a_n$, and use
$$
 f_i=(t-a_i)_+^2,\qquad g_i=(t-a_i)_+ .
$$
These lists vanish from $n$ onwards and satisfy (2). For $a_i<a_j\le t$ it holds with equality. For $a_i<t<a_j$ it follows by $t-a_i<a_j-a_i$, and above $t$ both sides vanish. In this case the difference of the sides of (3) is $Y_n(a_n)$. This proves the equivalence in Theorem 1.

For strictness, assume all Yang tests with $a_0<a_n$ are strict. Tests at the first level vanish. By (4) there is an exact matrix positive between every two distinct levels. Take a nonzero pair $f,g$ as above and choose $i<n$ with $(f_i,g_i)\ne(0,0)$. Choose $j,k\ge n$ with $a_i<a_j<a_k$. At least one of
$$
 f_i\le(a_j-a_i)g_i,\qquad f_i\le(a_k-a_i)g_i
$$
must be strict, since equality in both would force $f_i=g_i=0$. This gives a strictly negative term in the omitted part of row $i$, and establishes strictness of (3). Conversely the displayed hinge pair is nonzero whenever $a_0<a_n$. Theorem 2 follows.

## Extending any finite prefix

Necessity in Theorem 3 follows from the forward implication of Theorem 1 at each prescribed index. For sufficiency, let $x=a_m$, let $q=1+2/d$, and choose a positive integer $r$ with
$$
 d q^2\le2r(q-1).
$$
Start with $N_0=m+1$ entries. Define $N_{s+1}=(1+r)N_s$. At every index in $[N_s,N_{s+1})$ append $q^s x$. This gives a nondecreasing unbounded sequence and preserves every prescribed entry.

At the first appended level $x$, the scalar test holds by the last prescribed test. To check a later threshold write $y=q^s x$ and test at $qy$. Every one of the first $N_s$ entries $a_i$ is at most $y$ and satisfies
$$
 p(a_i,qy)\le d q^2 y^2 .
$$
Each of the newly included $rN_s$ entries at $y$ contributes
$$
 p(y,qy)=(q-1)y^2\bigl(dq-(d+4)\bigr)=-2(q-1)y^2.
$$
The total is nonpositive by the choice of $r$. Additional copies at the tested level give zero. All scalar tests therefore hold, and Theorem 1 supplies an exact symmetric array on the continuation.

The infinite continuation is part of the assertion. A finite symmetric matrix on a nonempty finite list cannot satisfy the first identity alone at every row, since summing all first moments would give both zero and a positive number.

## Consequences in the plane

For $d=2$, $p(x,t)=2(t-x)(t-3x)$. Thus the numerical classes of the [odd progression comparison](plane.md) have exactly the same infinite sequences after normalization. Their finite projections are precisely the finite Yang lists. The explicit optimizer constructed in that comparison has the additional feature of finite support in every row. The general construction here can distribute mass to infinitely many higher levels, as in the second example above.

On every nonempty open set of finite area in the plane, the scalar Dirichlet levels are positive, ordered and divergent. Their inequalities at each prescribed index follow by [bounded exhaustion](../../lean/Gpt/FlatDomainOddPhysical.lean). Consequently they have a numerical array satisfying both identities, including in the unbounded case. This conclusion requires no bounded position multiplier on the unbounded domain. It also supplies no identification of the reconstructed entries with physical matrix elements. Neither off-diagonal commutator identities nor compatibility between different coordinates is asserted.

## Formal verification scope

The [source manifest](../../lean/series/rows.json) follows the [preceding source group](../../lean/series/odd.json). The entry module is `Gpt.FlatDomainRowsDual`. The main namespace is `FlatContainers.Riesz.Reconstruction`. The parameter $d$ is real with the sole condition $d>0$. The proofs use unordered convergent sums on natural numbers.

| Main result | Source and declaration |
|---|---|
| Positive residuals, row convergence, grouping repeated levels | [RowsFlow](../../lean/Gpt/FlatDomainRowsFlow.lean) `Layers.outgoing`, `Layers.incoming`, `Spectrum.split_sum` |
| Equivalence of the scalar, weak and exact conditions | [RowsMatrix](../../lean/Gpt/FlatDomainRowsMatrix.lean) `Data.scan`, `converse`, `equivalence` |
| Obstructions and one matrix with all permitted edges | [RowsMax](../../lean/Gpt/FlatDomainRowsMax.lean) `Data.required`, `maximal` |
| Extending an arbitrary finite prefix | [RowsExtend](../../lean/Gpt/FlatDomainRowsExtend.lean) `finite_exact`, `finite_weak` |
| Closed and strict finite tests | [RowsDual](../../lean/Gpt/FlatDomainRowsDual.lean) `dual_iff`, `strict_iff` |

The specialized statements `FlatContainers.Riesz.Ladder.Fixed.same_classes` and `FlatContainers.Plane.Dirichlet.Odd.exact_moments` in [RowsMax](../../lean/Gpt/FlatDomainRowsMax.lean) use the positive-indexed level lists of the preceding development. The numerical matrix indices still begin at zero in those statements. All proofs are local.

The five added files comprise 1,418 lines. The local Lean 4.37.1 run completed without warnings and the 15 axiom queries returned only `propext`, `Classical.choice` and `Quot.sound`. The two illustrative examples after (7) are immediate calculations, included as exposition.
