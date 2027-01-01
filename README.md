# PRISM

**P**eriodic orbits, **R**igidity, **I**nverse problems and **S**pectral **M**ethods

Two questions meet here. What can one recover about periodic trajectories from a spectrum? How does the geometry of a domain constrain the spectrum itself?

**[When Dirichlet spectra on a flat cylinder become planar](projects/flat-domains/cylinders.md)**

On an infinite flat cylinder of circumference P, take an open set of area V. If P² ≥ 21 V n, one equal-area set in a planar square does at least as well at all the first dn Dirichlet levels, for every complex rank d and every ambient unitary twist. The actual bound is smaller and includes its endpoint.

Pick any nonempty family of those tests. If no competitor lowers them all strictly, the cylinder can be opened along a missing fibre. This [preserves **every** level](lean/Gpt/FlatDomainRiseCap.lean#L258), including higher levels and twists that were never tested. The paper separates this statement from the comparison for arbitrary input sets.

**[Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes](projects/flat-domains/flat-containers.md)**

For any open set of volume V in Euclidean space, a single replacement of the same volume fits into a cube and has no larger eigenvalue at any of the first k indices. In dimension D ≥ 2 the side required is at most a dimensional constant times V^(1/D) n^((D−1)/D), where n = ⌈k/d⌉ for bundle rank d. The same comparison works in both directions on complete flat manifolds with sufficiently large injectivity radius and a flat unitary bundle defined on the entire manifold.

[Results at a glance](#results-at-a-glance) · [Project directory](projects/README.md) · [Claims and grades](STATUS.md) · [Publication record](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Explore the research

<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#research/cylinders"><img src="docs/research.svg" width="49%" alt="Open the three-dimensional research map"></a>
<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Gpt.FlatDomainRiseCap"><img src="docs/lean.svg" width="49%" alt="Trace direct Lean imports"></a>

**[Research map](https://zh3nggg.github.io/prism-geometry-and-spectra/#research/cylinders)** · **[Lean dependencies](https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Gpt.FlatDomainRiseCap)** · [Text index](https://zh3nggg.github.io/prism-geometry-and-spectra/#index) · [Offline HTML](https://github.com/zh3nggg/prism-geometry-and-spectra/raw/refs/heads/main/docs/index.html)

Colour indicates status. Shape identifies recorded AI assistance. Choose a topic to see the argument and its sources. Unnamed points show relationships only. They make no claim to a result or to priority.

## Research projects

| Project | Central question |
|---|---|
| **[Area spectra and inverse problems](projects/area-spectrum/guide.md)** | Which orbit data can be heard in a spectrum? |
| **[Spectral comparison on flat domains](projects/flat-domains/guide.md)** | When do flat surfaces and the plane have the same low spectral data for optimisation? |
| **[Periodic orbits and common contacts](projects/periodic-orbits/guide.md)** | How many periodic orbits can pass through the same contact? |
| **[Convex interpolation](projects/convex-interpolation/guide.md)** | What degree is needed to realise finite support data? |
| **[Counting modes](projects/mode-counts/guide.md)** | Which modes decide a uniform spectral inequality? |

## Results at a glance

For the cylinder paper, use circumference P, area V and effective index ⌈j/d⌉ for level j at rank d. The constant D = (13/3)(1 + 10/(3 sinh²(9/4))) is less than 5. A weak minimizer admits no simultaneous strict improvement on the chosen nonempty tests. The earlier paper uses dimension D in a separate convention.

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
lake env lean -j2 -DwarningAsError=true CheckCylinders.lean
lake env lean -j2 -DwarningAsError=true Check.lean
```

Lean 4.37.1 and the Mathlib revision are pinned in the source tree. `CheckCylinders.lean` checks 452 names in the 174-module proof, including shared lemmas. `Check.lean` checks 25 theorems from the earlier supplement. A [SHA-256 inventory](lean/CYLINDERS.sha256) identifies the implementation sources as compiled. From the `lean` directory, `sha256sum -c CYLINDERS.sha256` checks their bytes.

The [cylinder paper, §8](projects/flat-domains/cylinders.md#8-formal-scope-and-reproducibility) explains the formal scope. In the earlier supplement, index zero repeats the first entry. The analytic hypotheses that remain external to that supplement are stated in [the earlier paper](projects/flat-domains/flat-containers.md).

## How this was made

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review. Please report errors, overlooked references or simpler proofs in the [issue tracker](https://github.com/zh3nggg/prism-geometry-and-spectra/issues). Changes to released results are recorded in [CORRECTIONS.md](CORRECTIONS.md).

## Licence

Code is available under Apache-2.0. Text and figures are available under CC BY 4.0. See [LICENSE](LICENSE).
