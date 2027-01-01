# Status of every claim

[PRISM](README.md) · [Project directory](projects/README.md) · [Dated source versions](HISTORY.md) · [Corrections](CORRECTIONS.md)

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
