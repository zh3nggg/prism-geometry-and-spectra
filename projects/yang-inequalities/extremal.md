# Optimal growth under Yang’s inequalities

**zh3nggg**

GPT (OpenAI) contributed to the research, formal proofs and writing under the author's direction. This manuscript has not undergone human peer review.

[Theorems](#1-two-ways-to-maximize-growth) · [Proof guide](#8-proof-guide-and-references) · [Moment matrices](moments.md) · [The planar case](plane.md) · [Numerical certificate](certificate.md)

## Abstract

One can try to make a spectrum grow quickly by taking the largest allowed next level at every step. We ask when this rule is optimal for the numerical inequalities of H. C. Yang. For every real dimension $d>0$, the normalized growth coefficient exists and has a unique maximizer, even if the candidates are allowed to be unordered. The maximizer is strictly increasing. Taking the upper root at every step gives a Delannoy polynomial sequence. It is optimal precisely for $d\le4$. Above four dimensions, making just one Yang inequality strict can improve the asymptotic coefficient. Allowing repeated levels while retaining equality everywhere cannot do this.

A second question gives a different answer. If the sequence may be chosen anew at each rank, the limiting coefficient increases by the exact factor $2((d+4)/(2d+4))^{1+2/d}$. This is the factor in a spectral mean inequality of Harrell and Hermi. Despite the increase, every asymptotically maximizing array converges on each fixed initial segment to the unique maximizer of the first problem. In dimensions $d\ge4$ we obtain bounds with relative width at most $2/N^2$ from a finite problem on $N$ entries. At $d=5$ an integer certificate gives $1.48716097<K<1.48716668$.

The results concern numerical sequences. They also apply to prescribed first and second row moments of a nonnegative symmetric array. The identification with that matrix problem does not supply a Euclidean domain.

## 1. Two ways to maximize growth

Write $s=2/d$, $c=2s$, $\beta=1+s$, $\gamma=1+c$. Starting at **index zero**, let $a_0=1$, and put

$$
 A_n=\sum_{i<n}a_i,\qquad U_n=\sum_{i<n}a_i^2,\qquad
 Y_n=\sum_{i<n}(a_n-a_i)(a_n-\gamma a_i)
     =na_n^2-2\beta A_na_n+\gamma U_n .
$$

A sequence of real numbers is *feasible* if $Y_n\le0$ for every $n\ge1$. We also set $Y_0=0$. Repeating the previous level is always allowed, so every feasible prefix extends indefinitely. Completing the square at $\mu_n=A_n/n$ gives

$$
 (a_n-\beta\mu_n)^2+\frac{\gamma}{n}\sum_{i<n}(a_i-\mu_n)^2
 \le s^2\mu_n^2. \tag{1}
$$

In particular $\mu_n\le a_n\le\gamma\mu_n$ by induction from $a_0=1$. The mean cannot decrease. We impose no additional positivity, ordering, divergence or asymptotic assumption unless stated.

**Theorem A (one sequence).** Every feasible sequence has a finite limit

$$
 C(a)=\lim_{n\to\infty}\frac{a_n}{n^s}.
$$

There is a unique feasible $a^*$ with $C(a^*)=K=\sup_a C(a)>0$. It is strictly increasing. Define $r_0=1$ and

$$
 n(r_n+r_{n-1})=2\beta\sum_{i<n}r_i\qquad(n\ge1).
$$

The reference sequence $r$ is strictly increasing and satisfies all Yang inequalities with equality. Its optimality has the exact criterion

$$
 a^*=r\quad\Longleftrightarrow\quad C(r)=K
       \quad\Longleftrightarrow\quad d\le4 .
$$

For $d>4$ and every sufficiently large odd $n$, there exists a strictly increasing sequence agreeing with $r$ before $n$, with $Y_n<0$, all other tests equal to zero and $C(a)>C(r)$. Among nondecreasing feasible sequences with all tests equal to zero, $r$ remains the unique maximizer for every $d$. For bounded sequences this last comparison is immediate from $C(r)>0$.

**Theorem B (one rank at a time).** Let $Z_m$ be the largest possible $a_m$ on nondecreasing feasible prefixes. A maximizing prefix is unique through rank $m$. For $m\ge1$,

$$
 \frac{Z_m}{m^s}\ \text{decreases strictly to}\ \rho_s K,\qquad
 \rho_s=2\left(\frac{\gamma}{2\beta}\right)^\beta>1. \tag{2}
$$

If the rows $a^{(m)}$ are nondecreasing and feasible and $a^{(m)}_m/m^s\to \rho_s K$, then $a_i^{(m)}\to a_i^*$ for every fixed $i$. The same statement holds if the rows are given only through their respective target ranks. A constant extension preserves all earlier coordinates.

The two limits are easy to distinguish in the plane. There $r_n=2n+1$ and $K=2$. Reoptimizing each rank gives limiting coefficient $9/4$. The optimal rows approach the odd integers at each fixed coordinate while their last coordinates retain an asymptotic advantage of $12.5\%$. The [planar calculation](plane.md) gives the finite envelope and explains the additional restrictions encountered for geometric spectra.

**Theorem C (finite computation).** For $d\ge4$ let $T_N$ be the maximum of $A_N$ on the finite nondecreasing feasible prefixes of length $N\ge1$. There are $N-1$ free real variables. Set $M_N=\beta T_N/N^\beta$. Then

$$
 \frac{M_N}{1+1/(2N^2)}\le K\le
 M_N(1+1/N^2). \tag{3}
$$

The ratio of endpoints is at most $1+2/N^2$. The constraints (1) are second-order cone constraints. The theorem controls truncation error and makes no complexity claim for a chosen optimizer. The [worked example](certificate.md) supplies rational lower and upper witnesses whose validity Lean checks independently of any numerical solver.

### Relation to spectral estimates

The normalized Cheng–Yang functional and its growth bounds have a substantial history [1–3]. In the ordered divergent case one can also obtain existence of $C(a)$ from monotonicity of a Riesz mean [4,5] and second differences. Our argument below handles an unordered sequence and keeps the discriminant needed for the structure of the optimum.

The coefficient $\rho_s$ is classical. Harrell and Hermi [4, Corollary 3.1, Eq. (3.4)] bound the ratio of the first $k$ and first $j$ arithmetic means of a Dirichlet spectrum by $\rho_s(k/j)^s$ for $k/j\ge2\beta/\gamma$. Both the constant and that transition scale reappear here. Formula (2) identifies the factor as the exact ratio between two optimization problems and gives the limits of their optimizing prefixes. In §6 we also explain the sharpness of the mean bound within the numerical class.

The sequence $r$ is classical as well [6]. The questions in Theorem A concern its optimality and the effect of replacing one equality by an inequality. More information about an operator can impose stronger constraints. In particular even the first ratio $\gamma$ is attained here. A strict improvement valid on a restricted geometric class cannot be imported without its additional hypotheses.

## 2. A limit without ordering

Write $b=2\beta=2+c$. The following three quantities record the energy of the prefix, its remaining discriminant and the position of the next level relative to the centre of its allowed interval.

$$
 B_n=bA_n^2-2nU_n,\quad
 H_n=2\gamma B_n-cb A_n^2,\quad
 D_n=2na_n-bA_n .
$$

Here $B_n/(2n^2)$ is the Cheng–Yang functional. We use the identities

$$
 \begin{aligned}
 H_n&=D_n^2-4nY_n,\\
 nB_{n+1}-(n+b)B_n&=2nY_n-D_n^2+cn a_n^2 .
 \end{aligned} \tag{4}
$$

In particular $H_n\ge D_n^2$ and $B_n\ge0$. Since $na_n\le bA_n$, we have $cn^2a_n^2\le2\gamma b B_n$. Substituting into (4) gives

$$
 B_{n+1}+\frac{H_n}{2n}
 \le\left(1+\frac b n+\frac{2\gamma b}{n^2}\right)B_n .
$$

For $n>t=2\gamma$ put $G_n=B_n/(n-t)^b$ and $J_n=H_n/(n+1-t)^b$. Bernoulli's inequality gives $(1+1/(n-t))^b\ge1+b/n+bt/n^2$. Thus

$$
 0\le G_{n+1}\le G_n-\frac{J_n}{2n},
 \qquad 0\le J_{n+1}\le J_n+\frac{L}{n}. \tag{5}
$$

For the last estimate use $H_{n+1}-H_n\le2\gamma(B_{n+1}-B_n)$ and the preceding recurrence. Starting at any $n_0>t$ one can take $L=2\gamma b(1+t)G_{n_0}$. In (5) the first inequality alone would still allow sparse large defects. Both together imply that

$$
 J_n^2+4L G_n+\frac{2L^2}{n}
$$

is nonincreasing, by expanding the square and using $1/n^2\le2/n-2/(n+1)$. Since $G_n$ has a limit, so does $J_n$. The summability of $J_n/n$ forces that limit to be zero. If $G=\lim G_n$, then

$$
 \frac{A_n}{n^\beta}\longrightarrow
 \sqrt{\frac{2\gamma G}{cb}},\qquad
 \frac{D_n}{n^\beta}\longrightarrow0,\qquad
 C(a)=\beta\sqrt{\frac{2\gamma G}{cb}} . \tag{6}
$$

This includes $G=0$. In the product topology the feasible class is compact. It is closed by its finite tests, and $a_n\le b^n$ follows from the mean bound. Each $G_n$ is continuous there. Its decreasing limit, and hence $C$, is upper semicontinuous. A maximum exists.

### The reference sequence

Subtracting adjacent equations for $r$ gives $nr_n=\gamma r_{n-1}+(n-1)r_{n-2}$ for $n\ge2$ and $r_1=\gamma$. For the gaps $g_n=r_n-r_{n-1}$, with $g_0=1$, this becomes

$$
 g_1=c,\qquad(n+2)g_{n+2}=c g_{n+1}+n g_n. \tag{7}
$$

All gaps are positive. The linear residual

$$
 R_n(a)=b A_n-n(a_n+a_{n-1})
$$

satisfies $Y_n-Y_{n-1}=-(a_n-a_{n-1})R_n(a)$. This proves $Y_n(r)=0$. Since $r_n>r_{n-1}$, the previous level is the lower root and $r_n$ the upper root. Moreover $nr_n\ge\beta A_n(r)$. Hence $A_{n+1}(r)\ge(1+\beta/n)A_n(r)$, which by Bernoulli gives $A_n(r)\ge((n+\beta)/(1+\beta))^\beta$. Indeed $(1-1/(n+1+\beta))^\beta\ge(n+1)/(n+1+\beta)\ge n/(n+\beta)$. In particular $C(r)>0$.

For orientation, the Delannoy polynomial formula [6] gives the following evaluation on paper.

$$
 r_n=\sum_{j=0}^n2^j\binom nj\binom{s}{j},\qquad
 \sum_{n\ge0} r_n z^n=\frac{(1+z)^s}{(1-z)^{1+s}},\qquad
 C(r)=\frac{2^s}{\Gamma(1+s)}. \tag{8}
$$

The generating function follows either by summation or from the recurrence. For the last equality the coefficients of $(1+z)^s$ are absolutely summable for $s>0$. For nonintegral $s$ their magnitudes are $O_s(j^{-1-s})$ by the gamma ratio formula. Those of $(1-z)^{-\beta}$ increase and are asymptotic to $n^s/\Gamma(1+s)$. Divide the convolution by the latter coefficient and apply dominated convergence. The formal theorems use $C(r)$ directly and do not require the evaluation in (8).

## 3. The maximizing sequence

### Uniqueness and order

For two feasible sequences $a,v$, write $m=(a+v)/2$ and $x=A_n(a)/A_n(v)>0$. Polarization gives

$$
 \begin{aligned}
 4xY_n(m)+Y_n(a-xv)
  &=(1+x)Y_n(a)+x(1+x)Y_n(v),\\
 Y_n(a-xv)&=n(a_n-xv_n)^2+\gamma\sum_{i<n}(a_i-xv_i)^2 .
 \end{aligned}
$$

The second identity uses the vanishing sum of the first $n$ differences. Thus $m$ is feasible. If $a_k\ne v_k$, then for all $n>k$ the second line includes $\gamma((1-x)^2+(a_k-xv_k)^2)$. Divided by $4x$, this last expression has strictly positive infimum over $x>0$. It is continuous, never zero and tends to infinity at both ends. Consequently $Y_n(m)\le-\eta$ for some $\eta>0$ uniformly on the tail.

A maximizer cannot have this property. If the uniform bound starts at $N$, multiply the entries before $N$ by $1-\varepsilon$ and add $\varepsilon A_N$ to the entry at $N$. The earlier tests scale by $(1-\varepsilon)^2$. The test at $N$ stays negative by continuity. In every later test the sum is unchanged, and the change to the sum of squares is the same quantity tending to zero. This preserves feasibility for sufficiently small $\varepsilon>0$ after dividing the whole sequence by $1-\varepsilon$ to restore normalization. The coefficient increases, a contradiction. Two distinct maximizers would yield just such a midpoint.

Suppose now that $a_n=u>v=a_{n+1}$. The monotonicity of the means gives $u\le\gamma\mu_n\le\gamma\mu_{n+1}\le\gamma v$. Swap the two entries. In the first affected test we have removed the positive term $(v-u)(v-\gamma u)$ from the original test at $v$. In the second we add the nonpositive term $(u-v)(u-\gamma v)$ to the original test at $u$. Later tests are unchanged. Such an inversion cannot start at index zero. Swapping it would contradict uniqueness at the maximum. Thus $a^*$ is ordered. The same exchange permits sorting any finite feasible prefix.

### A bound on every step

We now abbreviate $a^*$ to $a$. We will prove the stronger assertion

$$
 a_n<a_{n+1},\qquad 0<D_{n+1},\qquad
 H_{n+1}\le c^2a_n^2 . \tag{9}
$$

For $n\ge1$ and $\Delta=a_{n+1}-a_n>0$, move a small amount $t>0$ from $a_{n+1}$ to $a_n$. Every subsequent test drops by $2\gamma t(\Delta-t)$. The changes in the first two affected tests are

$$
 t(D_n+nt),\qquad
 t(ca_n-b\Delta-D_{n+1}+(n+4+2c)t).
$$

If $Y_n<0$ or $D_n<0$, the first test allows this move. The second must prevent it, since a finite modification leaves the limit unchanged. Uniqueness therefore forces

$$
 Y_{n+1}=0,\qquad D_{n+1}\le ca_n-b\Delta<ca_n. \tag{10}
$$

At such a step $R_{n+1}\le0$ by the difference of the tests, and $D_n+D_{n+1}=ca_n-2R_{n+1}$. In particular $D_n>0$.

It follows that $D_n\ge0$ everywhere. A negative value would have to be followed by a repetition, at which $D_{n+1}=D_n-ca_n$ would be still smaller. This would continue forever, contradicting $K>0$. Starting at $D_0=0$, assume $D_n<ca_n$. Repetition is impossible. If $Y_n=0$, then $R_{n+1}\ge0$, so $D_{n+1}\le ca_n$ by the same sum identity. If $Y_n<0$, apply (10). Either way $D_{n+1}<ca_{n+1}$, completing the induction. If $Y_{n+1}=0$, the sum identity now gives $D_{n+1}\ge ca_n-D_n>0$. Otherwise apply (10) at $n+1$ and the argument following it.

Finally, if $Y_n=0$, the previous level is a root of the next test, giving $H_{n+1}=(D_n-ca_n)^2$. If $Y_n<0$, (10) gives $H_{n+1}=D_{n+1}^2$. Both yield (9). In particular consecutive strict inequalities are impossible. We will use the stronger discriminant bound in §7.

## 4. The critical dimension

The reference gaps and a positive solution of a backward recurrence let us read out $C(a)/C(r)$ without computing $C(r)$. We give the construction because it also locates the instability.

### Two linear identities

For $n\ge1$ put $V_n=\sum_{j=1}^n g_jR_j(a)$ and $x=A_n(a)/A_n(r)$. The following identity is exact.

$$
 xV_n=-Y_n(a)+n(a_n-xr_n)^2+
         \gamma\sum_{i<n}(a_i-xr_i)^2. \tag{11}
$$

Apply the difference formula of §2 to $a-xr$. Since $R_j(r)=0$, summing gives $Y_n(a-xr)=Y_n(a)+xV_n$. The first $n$ entries of $a-xr$ sum to zero. This proves (11). Thus $V_n\ge0$, with equality only if $a_i=r_i$ for all $i\le n$, because $a_0=r_0=1$.

Choose strictly decreasing positive weights satisfying

$$
 q_0=1,\qquad(n+1)(q_n-q_{n+2})=bq_{n+1}.
$$

For existence put $u_n=q_{n+1}/q_n$. The recursion $u_n=(n+1)/(b+(n+1)u_{n+1})$ sends the interval $[(n+2)/(n+2+b),1]$ into $[(n+1)/(n+1+b),1)$. Choose the terminal ratio arbitrarily in its interval for each finite truncation and take a diagonal limit in the product of the closed intervals. The recurrence then gives the strict upper bounds. The limit of $q_n$ is zero, since a positive limit contradicts the recurrence by summation.

Let $p_n=q_n/n$ for $n\ge1$, and define $S_n=q_nA_{n+1}+q_{n+1}A_n$. Substitution gives

$$
 S_0=1,\qquad S_n-S_{n-1}=-p_nR_n(a).
$$

For $r$ the value stays one. Since $A_n(a)/A_n(r)\to C(a)/C(r)$ by (6), the two terms in $S_n$ show that it has this same limit. Both formulas use only finitely many sequence values at each step.

### The decreasing case

Write $E_n=(n+1)g_{n+1}-ng_n$. By (7),

$$
 E_0=c,\quad E_1=c(c-1),\qquad
 (n+2)E_{n+2}=(c-1)E_{n+1}+(n+1)E_n. \tag{12}
$$

For $c\ge1$ all $E_n$ are nonnegative. Hence $w_n=p_n/g_n=q_n/(ng_n)$ decreases strictly. Taking $V_0=0$ gives

$$
 S_n+w_{n+1}V_n=S_{n-1}+w_nV_{n-1}-(w_n-w_{n+1})V_n.
$$

The quantity on the left starts at one, dominates $S_n$ and suffers a strict loss as soon as the prefix differs from $r$. Taking limits proves optimality and rigidity for $d\le4$.

### A single strict inequality

For $0<c<1$, (12) gives $E_{2j}>0>E_{2j+1}$. On odd indices let $e_n=-E_n/g_n>0$. There $g_{n+1}<g_n$, and (7), (12) imply

$$
 (n+2)g_{n+2}\le(n+c)g_n,\qquad
 -(n+2)E_{n+2}\ge-(n+1)E_n .
$$

Thus $e_{n+2}\ge(1+(1-c)/(n+c))e_n$. The product diverges. Once $e_n\ge b$ we have $(n+1+b)g_{n+1}<ng_n$. The weight recursion gives $np_n<(n+1+b)p_{n+1}$. Hence $w_n<w_{n+1}$ at every sufficiently large odd index.

Fix such an $n$ and choose $p_n/p_{n+1}<v<g_n/g_{n+1}$ close to the right endpoint. Set

$$
 e=\frac{2n-c+vn}{n+1},\qquad h=\frac{g_n-vg_{n+1}}{1+ve}>0 .
$$

Starting at $a_0=1$, prescribe the linear residuals by $R_n=nh$, $R_{n+1}=-vnh$, all others zero. This determines one sequence recursively. Through index $n-1$ it agrees with $r$. The next two jumps are $g_n-h$ and $g_{n+1}+eh$. The former is $v$ times the latter, so the two changes in $Y$ cancel exactly. Only $Y_n$ is negative. To check positivity of all jumps, at the endpoint $h=0$ they are the reference gaps. By continuity finitely many jumps through $n+3$ remain positive nearby. All later jumps satisfy (7), with the new initial data, since the residuals vanish from $n+2$ on. The limit of $S_j$ is now

$$
 1+nh(vp_{n+1}-p_n)>1 .
$$

This proves Theorem A except for the assertion about repeated levels. One strict **test** can change infinitely many entries. The construction does not improve the coefficient by changing finitely many entries.

## 5. Equality at repeated levels

When consecutive levels agree, the equality of consecutive tests no longer forces the linear residual to vanish. We need a different nonnegative partial sum. Suppose the sequence is nondecreasing and all $Y_n=0$. Set $z_n=-D_n$ and $h_n=ca_n$. At a repetition,

$$
 z_{n+1}=z_n+h_n=R_{n+1}.
$$

At a strict increase, $R_{n+1}=0$ and $z_{n+1}=-z_n-h_n$. For $h>0$ define

$$
 F(z,h)=\sum_{j\ge0}\left((z-jh)_++(-z-(j+1)h)_+\right).
$$

Only finitely many terms contribute. Shifting the summation index or interchanging the summands gives

$$
 F(z+h,h)-F(z,h)=z+h,\qquad
 F(-z-h,h)=F(z,h).
$$

Since $F$ is nonincreasing in its second argument and $h_n$ is nondecreasing, $F(z_{n+1},h_{n+1})\le F(z_n,h_n)+R_{n+1}$. With $z_0=0$ we obtain

$$
 \sum_{j=1}^n R_j\ge F(z_n,h_n)\ge0 .
$$

Now sum by parts exactly as in §4 with these unweighted partial sums and the strictly decreasing $p_n$. This gives $C(a)\le C(r)$, strictly if any partial sum is positive. If all the sums vanish, then every residual is zero and the recurrence gives $a=r$. This argument works on both sides of the transition. In particular the optimum in dimensions above four really requires slack.

## 6. Optimizing each rank separately

Use all nondecreasing feasible sequences, including bounded ones. At a positive argument $t$ write

$$
 R^{[k]}(t)=\sum_i(t-a_i)_+^k,\qquad
 H(t)=R^{[2]}(t)/t^{2+1/s}.
$$

These symbols refer to Riesz means, distinct from the indexed residual and discriminant. Infinite sums may take the value $+\infty$. Each finite prefix can be used without choosing an extension for arguments up to its last level.

### Monotonicity and asymptotic normalization

Between consecutive distinct levels let $Y(t)=\sum_{a_i<t}(t-a_i)(t-\gamma a_i)$. A quadratic with the same active prefix is nonpositive at both endpoints by feasibility and strictly negative in between by strict convexity. Direct differentiation gives

$$
 H'(t)=-\frac{Y(t)}{s\,t^{3+1/s}} .
$$

This proves strict increase for $1\le t\le a_m$ using just entries before $m$. For a bounded sequence let $T$ be its supremum. As $t$ approaches $T$ from below, monotonicity extends to $T$ by monotone convergence of the unnormalized sum. Above $T$ the sum is infinite.

For a positive limit $C=C(a)$, the counting function $\#\{i:a_i<t\}$ is asymptotic to $(t/C)^{1/s}$. Integrating twice gives

$$
 \sup_{t\ge1}H(t)=\lim_{t\to\infty}H(t)
 =\frac{2s^2}{\beta\gamma}\, C^{-1/s}. \tag{13}
$$

For $C=0$ the supremum is infinite. In the unbounded case this follows by comparison with every positive multiple of $i^s$ on the tail. These observations can also be proved directly by evaluating the means at the levels using (6).

### Contact at the finite optimum

Fix $m\ge1$. Compactness gives a maximizing sequence with $a_m=Z_m=z$. Put $u=\beta z/\gamma$ and $u_m=\beta Z_m/\gamma$. We have $z\ge\gamma$ by taking the first $m$ entries equal to one, so $1<u<z$. Completing the square gives

$$
 Y_m=\gamma\sum_{i<m}(u-a_i)^2-\frac{ms^2z^2}{\gamma}.
$$

Over all ordered feasible sequences put $g(t)=\inf R^{[2]}(t)/t^2$. The preceding equation gives $g(u)\le ms^2/\beta^2$. We claim equality. If the inequality were strict, take a competing sequence with strictly smaller normalized Riesz sum at $u$ and cap its first $m$ entries at $u$. This preserves feasibility. At the first cap, the test at $u$ is nonpositive by interpolation between adjacent levels, and further repetitions do not change it. With $z$ appended, the last square sum is now strictly below its allowed value. One could increase $z$ a little, a contradiction.

Thus every maximizing extension realizes the infimum at $u_m$, with all preceding entries at most $u_m$ and the last test tight. Two different maximizing prefixes would give a feasible midpoint with strictly smaller square sum and unchanged last coordinate. This proves uniqueness of the prefix. For $1<t<t'$ the contribution of the initial entry to $R^{[2]}(t)/t^2$ increases by the same positive amount for all competitors and the others cannot decrease. Hence $g$ is strictly increasing, and so is $u_m$. Moreover $u_m\to\infty$ by comparison with the reference sequence.

Set $h_m=g(u_m)/u_m^{1/s}$. The optimizing row for $m+1$ realizes $h_{m+1}$ and gives a value at least $h_m$ at $u_m$. Strict increase of its normalized Riesz mean up to $Z_{m+1}$ yields $h_m<h_{m+1}$.

By (13), $h_m$ is bounded above by $H_*=(2s^2/(\beta\gamma))K^{-1/s}$. Select any coordinatewise cluster point of maximizing rows. At any fixed $t\ge1$ and fixed finite truncation, the normalized sum for the limiting row is at most $\lim h_m$, since eventually $t<u_m$. Taking the supremum over truncations and then over $t$ gives $\sup H\le\lim h_m\le H_*$. Equation (13) and uniqueness force equality and identify the cluster point as $a^*$. Finally

$$
 \frac{Z_m}{m^s}=\frac{\gamma}{\beta}
 \left(\frac{s^2}{\beta^2 h_m}\right)^s
 \longrightarrow 2\left(\frac{\gamma}{2\beta}\right)^\beta K .
$$

Since $\gamma/(2\beta)=1-1/(2\beta)$ and $\beta>1$, strict Bernoulli gives $\rho_s>1$. The argument for asymptotically maximizing rows uses $u=\beta a_m^{(m)}/\gamma$ in the square completion. Here the row's normalized Riesz sum at $u$ is bounded above by $ms^2/(\beta^2u^{1/s})$, which tends to $H_*$. Every cluster point is again $a^*$. This proves Theorem B.

### The same factor in the mean bound

Here is a short supplementary argument on paper. For $k>j\ge1$ write $x=k/j$ and $\alpha=\gamma/(2\beta)$. Then

$$
 \frac{\mu_k}{\mu_j}\le
 \begin{cases}
  \gamma-(\gamma-1)/x & 1<x\le 1/\alpha,\\
  \rho_s x^s & x\ge 1/\alpha .
 \end{cases} \tag{14}
$$

The second branch is the factor of [4, Eq. (3.4)]. It suffices to treat the first $k$ terms in sorted order. Sorting can only reduce the mean of the first $j$ and preserves the total.

Take a divergent ordered extension, available by the [finite extension theorem](moments.md#extending-any-finite-prefix). Set $t_0=\gamma\mu_j$. The first $j$ entries are at most $t_0$ by the mean bound. Thus $R^{[2]}(t_0)\ge j(2s\mu_j)^2$. From $Y(t)\le0$ we have $\gamma R^{[2]}(t)\le 2stR^{[1]}(t)$. By monotonicity of $H$ we get

$$
 R^{[1]}(t)\ge
 \begin{cases}
  j(t-\mu_j)&0<t\le t_0,\\
  j(2s/\gamma)t(t/t_0)^{1/s}&t\ge t_0.
 \end{cases}
$$

Insert this into $k\mu_k=\sup_{t>0}(kt-R^{[1]}(t))$. The upper comparison is maximized at $t_0$ or at $t_0(\alpha x)^s$ if that point lies in the second range. This gives (14). A prefix of $j$ ones followed by $k-j$ copies of $\gamma$ attains the first branch for every indicated pair. Approximating $1/\alpha$ by rational numbers from below shows that the optimal constant in $\mu_k/\mu_j\le C(k/j)^s$ is precisely $\rho_s$ in the numerical class. Indeed the first branch divided by $x^s$ increases up to the join. This two-level example alone would not prove (2).

## 7. A quadratic truncation error

Assume $0<c\le1$. An estimate depending only on $A_N$ is useful because this is a linear objective over the feasible cone. The two sides of (3) use different ideas. For the lower side we construct a continuation of an arbitrary prefix. For the upper side we use (9) only on the unique infinite optimum.

### Continuation from one finite sum

Given $N$ entries, choose $a_N=\max(a_{N-1},\beta A_N/N)$. Both the previous entry and the centre are admissible. From then on enforce $R_n=0$ for every $n>N$. The Yang tests remain constant, so the resulting sequence is feasible without having to verify an ordering condition. Its sums obey

$$
 A_{n+1}=A_{n-1}+\frac{2\beta}{n}A_n\qquad (n>N).
$$

The powers $n^\beta$ are subsolutions. Indeed
$(n+1)^\beta-(n-1)^\beta\le2\beta n^{\beta-1}$ by integration and concavity of $t^s$. At the first step,

$$
 (1+1/N)^\beta\le(1+1/N)(1+s/N)
 \le(1+\beta/N)(1+1/(2N^2)).
$$

Consequently $A_N/(N^\beta(1+1/(2N^2)))$ is a lower bound for $A_j/j^\beta$ at $j=N,N+1$, and the positive recurrence propagates it to every later $j$. By (6), $\lim A_j/j^\beta=C(a)/\beta$. Maximizing over the initial prefix proves the lower half of (3).

### An upper bound with a symmetric shift

Expanding the energy gives the identity

$$
 \begin{aligned}
 &(2n B_{n+1}-2(n+1)B_n)(n-s)\\
 &\qquad=cb(n+1)A_n^2-n((2n-c)a_n-bA_n)^2 .
 \end{aligned}
$$

Use $cb A_n^2\le2\gamma B_n$. For $n\ge1$ it follows that

$$
 B_{n+1}\le\frac{n+1}{n}\frac{n+1+s}{n-s}\,B_n .
$$

Set $W_n=n(n^2-1/4)^{\gamma/2}$. The factor on the right is at most $W_{n+1}/W_n$. To see this take $v=1/(n+1/2)$ and $\theta=\gamma/2$ in

$$
 \frac{1+\theta v}{1-\theta v}
 \le\left(\frac{1+v}{1-v}\right)^\theta
 \qquad(0\le v<1,\ 0<\theta\le1).
$$

The logarithm of the right side minus that of the left vanishes at zero and has derivative $2\theta((1-v^2)^{-1}-(1-\theta^2v^2)^{-1})\ge0$. Since $W_n/n^{2\beta}\to1$, (6) yields the useful estimate

$$
 \frac{c\, C(a)^2}{\beta\gamma}\le B_N/W_N . \tag{15}
$$

On the infinite maximizer, $D_{N-1}<ca_{N-1}$ gives $2Na_{N-1}\le b A_N$. Hence (9) gives

$$
 H_N\le c^2a_{N-1}^2\le\frac{3}{4N^2}\,cb A_N^2
$$

because $cb\le3$. Substituting $2\gamma B_N=H_N+cb A_N^2$ into (15), and using $W_N/N^{2\beta}\ge1-1/(4N^2)$, gives

$$
 K^2\le M_N^2\,\frac{4N^2+3}{4N^2-1}
 \le M_N^2(1+1/N^2)^2.
$$

This proves Theorem C. We have kept the symmetric shift because it gives a short, self-contained formal proof. The classical unshifted energy monotonicity [1–3] also gives the upper estimate with $N^{2\beta}$ in place of $W_N$. We make no claim of optimal constants in (3).

### Integer witnesses

At dimension five the extremal sum for $N=400$ satisfies

$$
 4667.832780505<T_{400}<4667.832780599 .
$$

One rational list gives the lower bound. Two lists of nonnegative multipliers give upper bounds for $A_{400}^2$ and $B_{400}$ by successive completions of squares, as explained in the [certificate](certificate.md). Combining the feasible value with (15) gives

$$
 1.48716097<K<1.48716668.
$$

The interval encloses the optimizer's coefficient. It is far too wide to resolve the small strict improvement over (8) in dimension five. The proof of strict improvement is the sign argument of §4.

## 8. Proof guide and references

The main proofs use Lean 4.37.1 and the Mathlib revision in the [verification record](../../VERIFICATION.md). The files use the namespace `FlatContainers.Yang`. The parameter `c` is $4/d$. The compactness and variation arguments work in `Energy.Raw`. Ordered sequences allowing bounded tails form `Energy.Relaxed`. `Admissible` adds divergence. The independent recompile and kernel replay covered the dependency graph of the statements below.

| Assertion | Main Lean entry |
|---|---|
| All sequences have a limit, with a unique maximizer and a critical dimension | [sharp_weyl](../../lean/Gpt/YangDimensionWeyl.lean) |
| The maximizing levels are strictly increasing and obey (9) | [Best.structure_bound](../../lean/Gpt/YangDimensionSteep.lean) |
| The weighted identity and a strict step at any sufficiently large odd index | [defect_identity](../../lean/Gpt/YangDimensionForm.lean), [critical_dimension](../../lean/Gpt/YangDimensionTransition.lean) |
| Equality at all ranks, with possible repetitions | [rigidity_with_repetitions](../../lean/Gpt/YangDimensionRepeated.lean) |
| Both optimization orders for the symmetric row-moment model | [order_of_optimization](../../lean/Gpt/YangDimensionRealization.lean) |
| Coordinatewise stability of near-maximizing rows | [Window.stable](../../lean/Gpt/YangDimensionStability.lean) |
| Two-sided estimate (3) and energy estimate (15) | [finite_quadratic](../../lean/Gpt/YangDimensionRate.lean), [sharp_prefix](../../lean/Gpt/YangDimensionSymmetric.lean) |
| Both decimal enclosures | [Arithmetic.Five.certified](../../lean/Gpt/YangDimensionDigits.lean) |

The formal argument for (2) uses finite sums and contact at a moving level. The infinite-sum presentation and the counting-function calculation above explain the same normalization. The evaluation (8), the extra comparison (14) and the bibliographical interpretation are paper arguments.

The library does not identify a Dirichlet operator realizing an optimizing array. A pair of row moments does not encode all the relations between coordinate multiplication operators and a Laplacian. None of the numerical optimality claims is an optimality claim over domains.

1. Q.-M. Cheng and H. Yang, [Bounds on eigenvalues of Dirichlet Laplacian](https://doi.org/10.1007/s00208-006-0030-x), *Math. Ann.* **337** (2007), 159–175. See also Cheng's [survey, §3.4](https://www.cis.fukuoka-u.ac.jp/~cheng/Cheng-ICCM13.pdf#page=10).
2. M. S. Ashbaugh, [Universal inequalities for the eigenvalues of the Dirichlet Laplacian](https://tile.loc.gov/storage-services/master/gdc/gdcebookspublic/20/20/71/98/95/2020719895/2020719895.pdf#page=292), especially §8.5, Theorem 8.8, Lemma 8.9 and (8.135). For the underlying inequality see H. C. Yang, *Estimates of the difference between consecutive eigenvalues*, ICTP preprint IC/91/60 (1991), revised 1995, cited there as [886].
3. B. Hua and A. Yadin, [Universal inequalities for Dirichlet eigenvalues on discrete groups](https://ems.press/content/serial-article-files/48329#page=21), *J. Spectr. Theory* **14** (2024), 933–957, Proposition 12.
4. E. M. Harrell II and L. Hermi, [Differential inequalities for Riesz means and Weyl-type bounds for eigenvalues](https://arxiv.org/pdf/0705.3673#page=14), *J. Funct. Anal.* **254** (2008), 3173–3191. In particular see Theorem 2.1 and [Corollary 3.1, Eq. (3.4)](https://www.sciencedirect.com/science/article/pii/S002212360800075X/pdf#page=14).
5. E. M. Harrell II and J. Stubbe, [Universal bounds and semiclassical estimates for eigenvalues of abstract Schrödinger operators](https://arxiv.org/pdf/0808.1133#page=10), Corollaries 4.1–4.2.
6. Z.-H. Sun, [A kind of orthogonal polynomials and related identities](https://arxiv.org/pdf/1606.08327#page=3), *J. Math. Anal. Appl.* **456** (2017), 912–926, Theorems 2.1–2.2, and [the recurrence and generating function in the sequel](https://arxiv.org/pdf/1711.05985#page=1), Eqs. (1.2)–(1.3).

The sequence in (8), the Cheng–Yang functional and the coefficient in (2) all have explicit precedents. We found no prior proof of the critical dimension and the two extremal statements in this numerical class in the sources checked. Earlier references and corrections are welcome.
