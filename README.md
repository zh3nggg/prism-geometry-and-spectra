# PRISM

**P**eriodic orbits, **R**igidity, **I**nverse problems and **S**pectral **M**ethods

Two questions meet here. What can one recover about periodic trajectories from a spectrum? How does the geometry of a domain constrain the spectrum itself?

**[Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes](projects/flat-domains/flat-containers.md)**

For any open set of volume V in Euclidean space, a single replacement of the same volume fits into a cube and has no larger eigenvalue at any of the first k indices. In dimension D ≥ 2 the side required is at most a dimensional constant times V^(1/D) n^((D−1)/D), where n = ⌈k/d⌉ for bundle rank d. The same comparison works in both directions on complete flat manifolds with sufficiently large injectivity radius and a flat unitary bundle defined on the entire manifold.

[Results at a glance](#results-at-a-glance) · [Project directory](projects/README.md) · [Claims and grades](STATUS.md) · [Publication record](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Explore the research

<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#research/containers"><img src="docs/research.svg" width="49%" alt="Open the three-dimensional research map"></a>
<a href="https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Prism.ContainerProof"><img src="docs/lean.svg" width="49%" alt="Trace direct Lean imports"></a>

**[Research map](https://zh3nggg.github.io/prism-geometry-and-spectra/#research/containers)** · **[Lean dependencies](https://zh3nggg.github.io/prism-geometry-and-spectra/#lean/Prism.ContainerProof)** · [Text index](https://zh3nggg.github.io/prism-geometry-and-spectra/#index) · [Offline HTML](https://github.com/zh3nggg/prism-geometry-and-spectra/raw/refs/heads/main/docs/index.html)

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

The comparisons concern the first k Dirichlet eigenvalues at fixed volume V, counted with multiplicity. For a flat unitary bundle of rank d defined on the whole ambient manifold, put n = ⌈k/d⌉.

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

Theorems A and B and Corollaries C and D have complete written proofs, graded P. The Lean supplement checks scalar inequalities, a common-level implication and an abstract comparison of spectral profiles. The analytic estimates and geometric constructions remain outside Lean.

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
lake env lean -j2 Check.lean
```

Lean 4.37.1 and the pinned mathlib revision are recorded in the source tree. The check file queries all 25 public theorems. Section 8 of the paper states the analytic hypotheses that remain external. In the formal profiles the entry at zero repeats the first entry.

## How this was made

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review. Please report errors, overlooked references or simpler proofs in the [issue tracker](https://github.com/zh3nggg/prism-geometry-and-spectra/issues). Changes to released results are recorded in [CORRECTIONS.md](CORRECTIONS.md).

## Licence

Code is available under Apache-2.0. Text and figures are available under CC BY 4.0. See [LICENSE](LICENSE).
