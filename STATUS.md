# Status of every claim

[PRISM](README.md) · [Project directory](projects/README.md) · [Dated source versions](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Optimal growth under Yang’s inequalities

[Optimal growth under Yang’s inequalities](projects/yang-inequalities/extremal.md) · [Row moments](projects/yang-inequalities/moments.md) · [Plane](projects/yang-inequalities/plane.md) · [Certificate](projects/yang-inequalities/certificate.md)

Here d > 0 is real and a₀ = 1. K is the largest possible limit of aₙ/n^(2/d), and Tₙ is the best sum of n ordered entries. The numerical results do not assert that a domain has the extremal spectrum.

| Claim | Grade | Where |
|---|---|---|
| With a₀ = 1 and d > 0, every feasible real sequence has a limiting coefficient. It has a unique maximizer, which is strictly increasing. | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L36) · [sharp_weyl](lean/Gpt/YangDimensionWeyl.lean#L66) · [structure_bound](lean/Gpt/YangDimensionSteep.lean#L103) |
| The upper-root sequence maximizes exactly for d ≤ 4. For d > 4 one strict inequality at any sufficiently large odd index suffices to beat it. | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L48) · [critical_dimension](lean/Gpt/YangDimensionTransition.lean#L103) · [defect_identity](lean/Gpt/YangDimensionForm.lean#L114) |
| With equality at every index, even allowing repeated levels in nondecreasing sequences, the upper-root sequence uniquely maximizes the limiting coefficient. | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L55) · [rigidity_with_repetitions](lean/Gpt/YangDimensionRepeated.lean#L94) |
| Each ordered maximizing prefix is unique. Its last entry divided by m^(2/d) decreases strictly to ρ K, where ρ = 2((d+4)/(2d+4))^(1+2/d). | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L57) · [order_of_optimization](lean/Gpt/YangDimensionRealization.lean#L101) · [prefix_unique](lean/Gpt/YangDimensionRealization.lean#L76) |
| Every array of asymptotically maximizing rows converges at each fixed coordinate to the one-sequence maximizer. | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L64) · [stable](lean/Gpt/YangDimensionStability.lean#L61) |
| For d ≥ 4, explicit bounds for K from an optimal N-term sum have endpoint ratio at most 1 + 2/N². | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L68) · [finite_quadratic](lean/Gpt/YangDimensionRate.lean#L52) · [sharp_prefix](lean/Gpt/YangDimensionSymmetric.lean#L104) |
| At d = 5, 4667.832780505 < T₄₀₀ < 4667.832780599 and 1.48716097 < K < 1.48716668. Lean checks the integer witnesses. | L | [Argument](projects/yang-inequalities/extremal.md?plain=1#L461) · [certified](lean/Gpt/YangDimensionDigits.lean#L21) |
| The upper-root sequence is a known Delannoy polynomial sequence. Its coefficient is 2ˢ/Γ(1+s), with s = 2/d. | P | [Argument](projects/yang-inequalities/extremal.md?plain=1#L151) |
| For positive, ordered, divergent sequences, Yang inequalities are equivalent to exact symmetric nonnegative row moments and to the finite multiplier tests. | L | [Argument](projects/yang-inequalities/moments.md?plain=1#L40) · [equivalence](lean/Gpt/FlatDomainRowsMatrix.lean#L189) · [dual_iff](lean/Gpt/FlatDomainRowsDual.lean#L177) |
| One matrix realizes every permitted edge. Every feasible finite nondecreasing prefix of positive levels has an exact extension. | L | [Argument](projects/yang-inequalities/moments.md?plain=1#L50) · [maximal](lean/Gpt/FlatDomainRowsMax.lean#L134) · [finite_exact](lean/Gpt/FlatDomainRowsExtend.lean#L239) |
| An explicit finite envelope in dimension two. The best single sequence gives coefficient 2. Maximizing anew gives 9/4. | L | [Argument](projects/yang-inequalities/plane.md?plain=1#L20) · [exact_maximum](lean/Gpt/FlatDomainOddMatrix.lean#L604) · [order_of_limits](lean/Gpt/FlatDomainOddFixed.lean#L391) |
| For an open set in the plane of finite positive area, λₘ₊₁ ≤ (19/9)mλ₁ for m ≥ 2 and λₘ₊₁ ≤ (361/192)mλ₁ for m ≥ 6. | L | [Argument](projects/yang-inequalities/plane.md?plain=1#L47) · [uniform](lean/Gpt/FlatDomainOddGeometry.lean#L123) · [large](lean/Gpt/FlatDomainOddGeometry.lean#L116) · [separation](lean/Gpt/FlatDomainOddGeometry.lean#L137) |

## A different unitary phase at every rank

[A different unitary phase at every rank](projects/flat-domains/phases.md) · [Planar inputs](projects/flat-domains/phases.md#remaining-input-from-the-plane) · [Verification](VERIFICATION.md)

The circumference is P, the area V. The scalar levels are minimized separately over unitary phases and multiplied by V/π. The last three statements are Lean implications with the four displayed planar bounds as hypotheses. There is no assertion of a Pólya inequality at every index.

| Claim | Grade | Where |
|---|---|---|
| For unitary holonomies of rank d allowed to vary with the index, the minimum profile repeats each scalar phase minimum d times. No planar estimate is needed. | L | [Argument](projects/flat-domains/phases.md?plain=1#L50) · [exact_min](lean/Gpt/FlatDomainPhaseMatrix.lean#L75) · [optimum](lean/Gpt/FlatDomainPhaseOrders.lean#L60) |
| Assuming the four planar estimates and P² ≥ 10πV, the sum through k is at least 2k(k+1), plus 0.15k√k from k = 6 onwards. | L | [Argument](projects/flat-domains/phases.md?plain=1#L35) · [prefix_bound](lean/Gpt/FlatDomainWideMain.lean#L55) · [Stock.all](lean/Gpt/FlatDomainWideBase.lean#L80) |
| With the same inputs, the discrete Weyl comparison holds for every Riesz order ≥ 0.97, strictly for E > 4. | L | [Argument](projects/flat-domains/phases.md?plain=1#L36) · [comparison](lean/Gpt/FlatDomainWideMain.lean#L51) · [global](lean/Gpt/FlatDomainWideMain.lean#L62) |
| With the same inputs, each [N,16N] for integer N ≥ 2²⁰ contains disjoint runs of ⌈√N/512⌉+1 ranks covering at least N/1000 integers. The accompanying windows work for all orders, ranks and holonomies. | L | [Argument](projects/flat-domains/phases.md?plain=1#L43) · [simultaneous](lean/Gpt/FlatDomainWideMain.lean#L76) · [blocks](lean/Gpt/FlatDomainWideMarks.lean#L171) |

## When Dirichlet spectra on a flat cylinder become planar

[Paper](projects/flat-domains/cylinders.md) · [Lean entry](lean/Gpt/FlatDomainRiseCap.lean) · [Source checksums](lean/CYLINDERS.sha256)

The cylinder paper treats open sets of fixed positive area. A probe specifies an ambient unitary operator of finite complex rank d and an index j. Its effective index is ⌈j/d⌉. The circumference is P, the constant D is (13/3)(1 + 10/(3 sinh²(9/4))), and Lₙ² = DV⌊21n/5⌋ for area V. A weak minimizer admits no strict simultaneous improvement for the chosen nonempty family of tests.

| Claim | Grade | Where |
|---|---|---|
| One square replacement for every rank, unitary and index through dn, and equality of full profiles of weakly minimal domains. P ≥ L_n. Unrestricted input comparison is through effective index n. Only the minimal profiles are preserved beyond that range. | L | [Theorem 1](projects/flat-domains/cylinders.md?plain=1#L54) · [planar](lean/Gpt/FlatDomainRiseCap.lean#L99) · [bundle](lean/Gpt/FlatDomainRiseCap.lean#L111) · [all_orders](lean/Gpt/FlatDomainRiseCap.lean#L137) · [slit_minimal](lean/Gpt/FlatDomainRiseCap.lean#L208) · [full_profiles](lean/Gpt/FlatDomainRiseCap.lean#L258) |
| The actual weakly minimal domains depend only on the finite set of effective indices. Pull back the full-profile equality of Theorem 1 to the fixed space of cylindrical domains. | P | [Corollary 2](projects/flat-domains/cylinders.md?plain=1#L85) |
| Closed-window comparison with a common planar square and equality of filtered full profiles. E ≥ 18 and P² ≥ DV ceil(E/12). The side squared is DV floor(E/12). For filtered fronts intersect the disjunction in Front.tested with the common filter on both sides. | L | [Theorem 3](projects/flat-domains/cylinders.md?plain=1#L91) · [endpoint](lean/Gpt/FlatDomainTightAttain.lean#L42) · [window](lean/Gpt/FlatDomainTightQuota.lean#L284) · [tested](lean/Gpt/FlatDomainFoldFront.lean#L23) · [equal](lean/Gpt/FlatDomainFoldEquality.lean#L26) · [exact_count](lean/Gpt/FlatDomainRiseCap.lean#L303) |
| Slitting at a missing fibre preserves every level for any ambient unitary. The identification of the explicit two-cell tests with sections on the quotient is explained on paper. | L | [§2.2](projects/flat-domains/cylinders.md?plain=1#L147) · [tests](lean/Gpt/FlatDomainCylCore.lean#L51) · [equivalence](lean/Gpt/FlatDomainFoldDomain.lean#L113) · [exact_seam](lean/Gpt/FlatDomainFoldRows.lean#L109) · [operator_level](lean/Gpt/FlatDomainParetoProfile.lean#L34) · [repeated](lean/Gpt/FlatDomainMultiGraph.lean#L212) |
| Uniform fractional gain at a common cut. At unit area and a qualifying equal-mass cut, the normalized cost factor is 1 − a/9. | L | [§3.2](projects/flat-domains/cylinders.md?plain=1#L221) · [bounds](lean/Gpt/FlatDomainModes.lean#L94) · [gain_ninth](lean/Gpt/FlatDomainParetoRefine.lean#L140) |
| Individual component and total diameter bounds on the original minimally tested planar domain. This is a bound on the sum of Euclidean diameters, with no control of mutual separations. | L | [§4.3](projects/flat-domains/cylinders.md?plain=1#L344) · [component](lean/Gpt/FlatDomainSlimMinimal.lean#L158) · [size_window](lean/Gpt/FlatDomainSlimMinimal.lean#L212) |
| Shifted two-branch comparison of the next level with an earlier spectral mean. Applies to planar open sets of finite positive area. The two branches coincide when m/j = 16/9. | L | [§5.1](projects/flat-domains/cylinders.md?plain=1#L362) · [shifted_upper](lean/Gpt/FlatDomainRiseCompare.lean#L15) · [ratios](lean/Gpt/FlatDomainRiseCompare.lean#L174) |
| Two rectangles cap the terminal price at H_n without raising the first n levels. The reference comparison has no input area constraint. The replacement returns to the prescribed area by dilation. | L | [§5.2](projects/flat-domains/cylinders.md?plain=1#L405) · [reference](lean/Gpt/FlatDomainRisePrices.lean#L393) · [cap](lean/Gpt/FlatDomainRiseCap.lean#L58) |
| A quantitative common improvement, with bounds for the uniform deficit and homogeneous objectives. The two sufficient period conditions are given in the table. The objective must attain a positive optimum to force a gap by (18). | L | [Theorem 4](projects/flat-domains/cylinders.md?plain=1#L465) · [window](lean/Gpt/FlatDomainParetoWindow.lean#L57) · [all_orders](lean/Gpt/FlatDomainParetoUnrestricted.lean#L146) · [scarcity](lean/Gpt/FlatDomainParetoDeficit.lean#L42) · [objective](lean/Gpt/FlatDomainParetoObjectives.lean#L77) |
| Exact finite formula for the best uniform relative gain. Input profiles may vary with holonomy. Use the infimum of tested prices at each effective index. | P | [§6.1](projects/flat-domains/cylinders.md?plain=1#L521) |
| Positive empty-strip width at the comparison endpoint for minimizers. Zero best uniform gain is equivalent to weak minimality. Uses sharper tail integration and the strict numerical margin in 18.15 × 0.662. The linked estimates are inputs only. | P | [§6.2](projects/flat-domains/cylinders.md?plain=1#L539) |
| Single-level infimum and transfer of attainment, including uniform near optimizers and separate single-price estimates. P² ≥ DV ceil(e_n/12) suffices for (21). P² ≥ 10Vn also gives (22). The Pólya transfer assumes the corresponding planar inequality. | L | [§7.1](projects/flat-domains/cylinders.md?plain=1#L571) · [infimum](lean/Gpt/FlatDomainTightBest.lean#L135) · [operators](lean/Gpt/FlatDomainTightBest.lean#L237) · [optimizers](lean/Gpt/FlatDomainTightBest.lean#L249) · [individual](lean/Gpt/FlatDomainParetoObjectives.lean#L52) · [polya](lean/Gpt/FlatDomainTightBest.lean#L201) |
| Nonempty weakly minimal families covering the full prefix. Uses the open-set existence theorem of Bucur, Mazzoleni, Pratelli and Velichkov, Corollary 6.4. No assertion for arbitrary sparse index sets. | P | [§7.2](projects/flat-domains/cylinders.md?plain=1#L599) |
| A positive gain for infinitely many probes and an obstruction at small periods. The band-and-square example uses the quantitative closed-window estimate. | P | [§7.3](projects/flat-domains/cylinders.md?plain=1#L611) |

Claims marked L refer to the variational model of the paper. Its connection with smooth sections and compact support is explained in §2. The cylinder sources have 174 implementation modules. Of 3,973 declaration records, the Lean kernel replayed 3,970 logical records. Three compiler-generated runtime helpers have no logical dependents. The 452 named axiom checks use subsets of the three axioms listed below.

## Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes

[Paper](projects/flat-domains/flat-containers.md)

| Claim | Grade | Where |
|---|---|---|
| A cube and a complete flat manifold have the same upper set as Euclidean space under the stated size bounds, in a window and without one. | P | [Theorem A](projects/flat-domains/flat-containers.md?plain=1#L31-L42) |
| Explicit bounds for a cylinder, Möbius band, torus and Klein bottle, with ambient flat unitary bundles. | P | [Theorem B](projects/flat-domains/flat-containers.md?plain=1#L44-L65) |
| Infima, attainment and quasi-open closure for the stated classes of spectral objectives. | P | [Corollary C](projects/flat-domains/flat-containers.md?plain=1#L67-L75) |
| A diameter sum bound for pieces of a weakly minimal set, with the whole spectrum preserved by the quasi-open partition. | P | [Corollary D](projects/flat-domains/flat-containers.md?plain=1#L77-L81) |
| A common improving level from the scalar trial and layer hypotheses. | L | [all_prefixes](lean/Prism/ContainerProof.lean#L213-L219) · [Section 8](projects/flat-domains/flat-containers.md?plain=1#L462-L467) |
| The planar ratio implication given the scalar comparison at the relevant threshold. | L | [ratio](lean/Prism/ContainerProof.lean#L288-L290) · [Section 8](projects/flat-domains/flat-containers.md?plain=1#L468-L470) |
| Equality of three upper sets given the stated spectral and chart hypotheses. | L | [surface_comparison](lean/Prism/ContainerProof.lean#L405-L417) · [Section 8](projects/flat-domains/flat-containers.md?plain=1#L468-L472) |

Mazzoleni and Pratelli already obtained simultaneous bounded replacements in Euclidean space. Bucur and Mazzoleni controlled diameter and perimeter across a spectral window. The paper addresses specific powers of the energy and index, explicit surface constants and comparisons with flat quotients and unitary bundles. Section 1.1 details the relationship to earlier results.

The comparison concerns coordinatewise upper sets. It does not assert equality of the spectra of individual competitors. The constants and powers are not claimed to be optimal. No new holonomy around holes introduced by a competitor is allowed. The fixed-index transfer uses a planar bound only if it is available.

Theorems A and B and Corollaries C and D have complete written proofs, graded P. The Lean supplement checks scalar inequalities, a common-level implication and an abstract comparison of spectral profiles. The analytic estimates and geometric constructions remain outside Lean.

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review.

| Grade | Meaning |
|---|---|
| **L** | A statement verified by the Lean 4 kernel with mathlib, using only the standard axioms of propositional extensionality, classical choice and quotient soundness. |
| **P** | A complete written proof read by an AI reviewer. The full claim has no machine certificate. |
| **C** | A written argument conditional on the inputs stated in the paper. |
