# PRISM

**P**eriodic orbits, **R**igidity, **I**nverse problems and **S**pectral **M**ethods

Two questions meet here. What can one recover about periodic trajectories from a spectrum? How does the geometry of a domain constrain the spectrum itself?

**[Optimal growth under Yang’s inequalities](projects/yang-inequalities/extremal.md)**

Does choosing the largest possible next term give the fastest growth? For the numerical Yang inequalities, it does precisely up to dimension four. In higher dimensions, leaving slack at just one step can give a larger limit. The optimal sequence is unique.

Optimizing one rank at a time gives a different answer. In dimension two the two growth coefficients are **2** and **9/4**. In dimension five the [integer certificate](projects/yang-inequalities/certificate.md) gives **1.48716097 < K < 1.48716668** for the best single sequence. The numerical extremizers need not be spectra of domains.

**[A different unitary phase at every rank](projects/flat-domains/phases.md)**

On a fixed open set in a cylinder, allow the phase to change whenever the spectral index changes. Assuming [four planar estimates](projects/flat-domains/phases.md#remaining-input-from-the-plane) and P² ≥ 10πV, the resulting minimum profile satisfies a discrete Weyl comparison for every Riesz order ≥ 0.97. Long runs of individual inequalities survive every choice of holonomies. Here P is the circumference and V the area.

**[When Dirichlet spectra on a flat cylinder become planar](projects/flat-domains/cylinders.md)**

On an infinite flat cylinder of circumference P, take an open set of area V. If P² ≥ 21 V n, one equal-area set in a planar square does at least as well at all the first dn Dirichlet levels, for every complex rank d and every ambient unitary twist. The actual bound is smaller and includes its endpoint.

Pick any nonempty family of those tests. If no competitor lowers them all strictly, the cylinder can be opened along a missing fibre. This [preserves **every** level](lean/Gpt/FlatDomainRiseCap.lean#L258), including higher levels and twists that were never tested. The paper separates this statement from the comparison for arbitrary input sets.

**[Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes](projects/flat-domains/flat-containers.md)**

For any open set of volume V in Euclidean space, a single replacement of the same volume fits into a cube and has no larger eigenvalue at any of the first k indices. In dimension D ≥ 2 the side required is at most a dimensional constant times V^(1/D) n^((D−1)/D), where n = ⌈k/d⌉ for bundle rank d. The same comparison works in both directions on complete flat manifolds with sufficiently large injectivity radius and a flat unitary bundle defined on the entire manifold.

[Results at a glance](#results-at-a-glance) · [Project directory](projects/README.md) · [Claims and grades](STATUS.md) · [Publication record](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Explore the research

<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#research/yang-ladder"><img src="docs/research.svg" width="49%" alt="Open the three-dimensional research map"></a>
<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Gpt.YangDimensionDigits"><img src="docs/lean.svg" width="49%" alt="Trace direct Lean imports"></a>

**[Research map](https://zh3nggg.github.io/prism-geometry-and-spectra/#research/yang-ladder)** · **[Lean dependencies](https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Gpt.YangDimensionDigits)** · [Text index](https://zh3nggg.github.io/prism-geometry-and-spectra/#index) · [Offline HTML](https://github.com/zh3nggg/prism-geometry-and-spectra/raw/refs/heads/main/docs/index.html)

Colour indicates status. Shape identifies recorded AI assistance. Choose a topic to see the argument and its sources. Unnamed points show relationships only. They make no claim to a result or to priority.

## Research projects

| Project | Central question |
|---|---|
| **[Yang inequalities](projects/yang-inequalities/guide.md)** | How much spectral growth can a sequence of quadratic inequalities permit? |
| **[Area spectra and inverse problems](projects/area-spectrum/guide.md)** | Which orbit data can be heard in a spectrum? |
| **[Spectral comparison on flat domains](projects/flat-domains/guide.md)** | When do flat surfaces and the plane have the same low spectral data for optimisation? |
| **[Periodic orbits and common contacts](projects/periodic-orbits/guide.md)** | How many periodic orbits can pass through the same contact? |
| **[Convex interpolation](projects/convex-interpolation/guide.md)** | What degree is needed to realise finite support data? |
| **[Counting modes](projects/mode-counts/guide.md)** | Which modes decide a uniform spectral inequality? |

## Results at a glance

For the Yang inequalities, fix a₀ = 1 and write K for the best limiting coefficient of n^(2/d). For the phase minima, scale eigenvalues by V/π and minimize anew at each index. The [four planar estimates](projects/flat-domains/phases.md#remaining-input-from-the-plane) are hypotheses in Lean. For the earlier cylinder comparison, use circumference P, area V and effective index ⌈j/d⌉ for level j at rank d. The constant D = (13/3)(1 + 10/(3 sinh²(9/4))) is less than 5. A weak minimizer admits no simultaneous strict improvement on the chosen nonempty tests. The earlier paper uses dimension D in a separate convention.

### Optimal growth under Yang’s inequalities

| Topic | Result | Grade and source |
|---|---|---|
| One sequence | Every feasible sequence has a limiting coefficient. The maximizer is unique and strictly increasing even without imposing order. | **L** · [Limit](lean/Gpt/YangDimensionWeyl.lean#L66) |
| Critical dimension | Taking the larger root at every step is optimal exactly for d ≤ 4. Above four, one strict inequality suffices to do better. Repetitions at equality cannot help. | **L** · [Transition](lean/Gpt/YangDimensionTransition.lean#L103) · [Repetitions](lean/Gpt/YangDimensionRepeated.lean#L94) |
| One rank at a time | Reoptimizing at each rank raises the limiting coefficient by the factor 2((d+4)/(2d+4))^(1+2/d). Near-maximizing rows converge on every fixed prefix. | **L** · [Ratio](lean/Gpt/YangDimensionRealization.lean#L101) · [Stability](lean/Gpt/YangDimensionStability.lean#L61) |
| Finite certification | For d ≥ 4, N entries give relative width ≤ 2/N². At d = 5, an integer certificate gives 1.48716097 < K < 1.48716668. | **L** · [Rate](lean/Gpt/YangDimensionRate.lean#L52) · [Digits](lean/Gpt/YangDimensionDigits.lean#L21) |
| Reference value | The upper-root sequence has coefficient 2ˢ/Γ(1+s), where s = 2/d. Its polynomial formula is classical. | **P** · [Calculation](projects/yang-inequalities/extremal.md?plain=1#L151) |
| Row moments | For positive nondecreasing divergent sequences, the scalar tests characterize exact symmetric nonnegative moment arrays. Every feasible ordered positive prefix extends. | **L** · [Equivalence](lean/Gpt/FlatDomainRowsMatrix.lean#L189) · [Extension](lean/Gpt/FlatDomainRowsExtend.lean#L239) |
| Dimension two | The best fixed sequence gives coefficient 2. The exact finite-rank envelope grows with coefficient 9/4. | **L** · [Envelope](lean/Gpt/FlatDomainOddMatrix.lean#L604) |
| Plane domains | For a plane open set of finite positive area, λₘ₊₁/(mλ₁) ≤ 19/9 for m ≥ 2 and ≤ 361/192 for m ≥ 6. | **L** · [Bounds](lean/Gpt/FlatDomainOddGeometry.lean#L123) |

### A different unitary phase at every rank

| Topic | Result | Grade and source |
|---|---|---|
| Arbitrary holonomy | The smallest profile when the unitary may change at each index repeats each scalar phase minimum d times, at any circumference. | **L** · [Profile](lean/Gpt/FlatDomainPhaseMatrix.lean#L75) |
| Sums and Riesz means | Assuming four planar estimates and P² ≥ 10πV, the sum through k is at least 2k(k+1), plus 0.15k√k from k = 6. The discrete Weyl comparison holds for all Riesz orders ≥ 0.97. | **L** · [Sums](lean/Gpt/FlatDomainWideMain.lean#L55) · [Means](lean/Gpt/FlatDomainWideMain.lean#L51) |
| Individual ranks | With the same inputs and N ≥ 2²⁰, disjoint runs of ⌈√N/512⌉+1 consecutive ranks in [N,16N] cover at least N/1000 integers. The energy windows work even for closed counts. | **L** · [Windows](lean/Gpt/FlatDomainWideMain.lean#L76) |

### Flat cylinders and the plane

| Topic | Result | Grade and source |
|---|---|---|
| All ambient twists | One square replacement works at every rank d and level j ≤ dn. The squared side DV⌊21n/5⌋ is less than 21 V n. At this period threshold, weakly minimal sets retain their full spectra. | **L** · [All ranks](lean/Gpt/FlatDomainRiseCap.lean#L137) · [Slitting](lean/Gpt/FlatDomainFoldRows.lean#L109) |
| Finite tests | Replacing a family of tests by its untwisted effective indices leaves the actual weakly minimal cylindrical domains unchanged. | **P** · [Corollary 2](projects/flat-domains/cylinders.md?plain=1#L85) |
| Closed energy windows | For E ≥ 18 and P² ≥ DV⌈E/12⌉, one square of squared side DV⌊E/12⌋ suffices for all levels with Vλ ≤ E. | **L** · [Window](lean/Gpt/FlatDomainTightQuota.lean#L284) |
| One effective index | For a single test of effective index n, P² ≥ 10 V n suffices for equality of the infima and transfer of attainment. | **L** · [Operators](lean/Gpt/FlatDomainTightBest.lean#L237) |
| Common improvement | Under the strip-width condition, a shared cut yields simultaneous relative gain of at least m/(10 V), where m is the least area in a strip of the prescribed width. | **L** · [Cut](lean/Gpt/FlatDomainParetoRefine.lean#L140) · [Gain](lean/Gpt/FlatDomainParetoUnrestricted.lean#L146) |
| Optimising the gain | Even an infinite family reduces to finitely many effective indices for the gain formula. At the comparison endpoint a weak minimizer still has an empty strip of positive width. | **P** · [§6.1](projects/flat-domains/cylinders.md?plain=1#L521) · [§6.2](projects/flat-domains/cylinders.md?plain=1#L539) |
| Existence and limits | A full-prefix family has weak minimizers. Explicit examples give strict gain on infinitely many tests and an obstruction at small periods. | **P** · [§7.2](projects/flat-domains/cylinders.md?plain=1#L599) · [§7.3](projects/flat-domains/cylinders.md?plain=1#L611) |

### Planar estimates

| Topic | Result | Grade and source |
|---|---|---|
| Size of components | For the stated minimality test the sum of the actual component diameters is bounded, irrespective of how far apart the components lie. | **L** · [Diameter](lean/Gpt/FlatDomainSlimMinimal.lean#L212) |
| Price of the last level | A shifted Riesz estimate and two rectangle comparisons give a cap of 12⌊21n/5⌋ on Vλₙ while keeping every lower level at least as good. | **L** · [Riesz](lean/Gpt/FlatDomainRiseCompare.lean#L15) · [Cap](lean/Gpt/FlatDomainRiseCap.lean#L58) |

### Spectral geometry

| Topic | Result | Grade and source |
|---|---|---|
| Euclidean cubes and flat manifolds | One equal-volume replacement fits in a cube and improves or preserves all k entries. Under the injectivity radius bound the same spectral upper set occurs on a complete flat manifold. | **P** · [Theorem A](projects/flat-domains/flat-containers.md?plain=1#L31-L42) |
| Explicit surface bounds | For the cylinder, Möbius band, torus and Klein bottle, the unrestricted comparison holds for r²/V ≥ 375n/8 with square side √(375Vn/8). Here r is the period scale in the surface table. | **P** · [Theorem B](projects/flat-domains/flat-containers.md?plain=1#L44-L65) |
| Shape optimisation | Under the unrestricted comparison, every coordinatewise nondecreasing objective has the same open infimum in the three models. Quasi-open domains give the closure of the open upper set. | **P** · [Corollary C](projects/flat-domains/flat-containers.md?plain=1#L67-L75) |
| Size of minimising pieces | A weakly minimal scalar Euclidean domain admits a bound on the sum of diameters. In the quasi-open case the partition preserves the entire Dirichlet spectrum. | **P** · [Corollary D](projects/flat-domains/flat-containers.md?plain=1#L77-L81) |

### Lean results with explicit hypotheses

| Topic | Result | Grade and source |
|---|---|---|
| Common cut | The scalar trial and layer hypotheses give one level that strictly improves every entry of the family. | **L** · [Common level](lean/Prism/ContainerProof.lean#L213-L219) |
| Eigenvalue ratios | The scalar comparison at the threshold implies j λₙ ≤ 3n λⱼ for 1 ≤ j ≤ n. | **L** · [Ratio](lean/Prism/ContainerProof.lean#L288-L290) |
| Upper sets | The spectral profile and chart hypotheses imply equality of the three upper sets. | **L** · [Comparison](lean/Prism/ContainerProof.lean#L405-L417) |

## Verification

Lean verifies the numerical growth theorems, including the five-dimensional interval. The evaluation of the reference coefficient is supplied on paper. In the phase comparison four planar estimates enter as explicit hypotheses. See the [verification record](VERIFICATION.md) for precise limits.

The cylinder paper gives Lean proofs of Theorems 1, 3 and 4 in the stated variational model. The geometric interpretation of the model, consequences for arbitrary families of tests, the endpoint strip argument and the use of external existence results are discussed separately. See the [claim register](STATUS.md).

In the earlier paper on general flat manifolds, Theorems A and B and Corollaries C and D retain grade P. Its original Lean supplement verifies the listed implications under their stated hypotheses.

| Grade | Meaning |
|---|---|
| **L** | A statement verified by the Lean 4 kernel with mathlib, using only the standard axioms of propositional extensionality, classical choice and quotient soundness. |
| **P** | A complete written proof read by an AI reviewer. The full claim has no machine certificate. |
| **C** | A written argument conditional on the inputs stated in the paper. |

## Check it yourself

Install [elan](https://github.com/leanprover/elan). The manifest pins mathlib. From the repository root run

```bash
cd lean
lake exe cache get
lake build Prism:elabArts
lake env lean -j2 -DwarningAsError=true CheckGrowth.lean
lake env lean -j2 -DwarningAsError=true CheckCylinders.lean
lake env lean -j2 -DwarningAsError=true Check.lean
```

Lean 4.37.1 and Mathlib are pinned. The three drivers check 128, 452 and 25 different declarations, respectively. See [the full rebuild instructions](VERIFICATION.md) for the [314 source hashes](lean/GROWTH.sha256), independent compilation and kernel replay.

## How this was made

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review. Please report errors, overlooked references or simpler proofs in the [issue tracker](https://github.com/zh3nggg/prism-geometry-and-spectra/issues). Changes to released results are recorded in [CORRECTIONS.md](CORRECTIONS.md).

## Licence

Code is available under Apache-2.0. Text and figures are available under CC BY 4.0. See [LICENSE](LICENSE).
