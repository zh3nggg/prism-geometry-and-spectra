# Spectral comparison on flat domains

[PRISM](../../README.md) · [Project directory](../README.md) · [Claims and grades](../../STATUS.md) · [Publication record](../../HISTORY.md)

**When do flat surfaces and the plane have the same low spectral data for optimisation?**

An open set of finite area has a sequence of Dirichlet eigenvalues, counted with multiplicity. Multiply the first k by the area to remove the scale. Compare the sets of vectors that can be bounded coordinate by coordinate by these spectra.

## [Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes](flat-containers.md)

A thin tendril can take a set of fixed volume arbitrarily far from its centre. How much space does one actually need to match its first k eigenvalues? A common cutoff treats all the trial spaces at once. The result gives quantitative replacements in cubes and a comparison with complete flat quotients.

For a flat cylinder of circumference r, the first k entries for a rank-d bundle admit the comparison as soon as r²/V ≥ 375⌈k/d⌉/8. A single square of side √(375V⌈k/d⌉/8) then suffices for the replacement. For a prescribed spectral window the required length can be estimated directly from its upper endpoint.

Mazzoleni and Pratelli already obtained simultaneous bounded replacements in Euclidean space. Bucur and Mazzoleni controlled diameter and perimeter across a spectral window. The paper addresses specific powers of the energy and index, explicit surface constants and comparisons with flat quotients and unitary bundles. Section 1.1 details the relationship to earlier results.

The comparison concerns coordinatewise upper sets. It does not assert equality of the spectra of individual competitors. The constants and powers are not claimed to be optimal. No new holonomy around holes introduced by a competitor is allowed. The fixed-index transfer uses a planar bound only if it is available.

Theorems A and B and Corollaries C and D have complete written proofs, graded P. The Lean supplement checks scalar inequalities, a common-level implication and an abstract comparison of spectral profiles. The analytic estimates and geometric constructions remain outside Lean.

[Read the proof](flat-containers.md)

## Spectral vectors

Find a single competing domain that improves all the first k entries simultaneously. Compare flat cylinders, tori and other flat quotients with the plane and a bounded planar container.

## Sums and phases

At fixed circumference, ask how the domain area controls the sum of the first k eigenvalues. All modes see the same ambient phase.

## What to check

Keep comparisons of sums, coordinatewise comparisons and statements about an individual eigenvalue separate. State when a conclusion uses an external planar inequality. Record the class of admissible domains.

## Related questions

[A different spectral question in outer billiards](../area-spectrum/guide.md) · [Pólya inequalities and eigenvalue counts](../mode-counts/guide.md)
