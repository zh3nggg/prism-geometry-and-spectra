# Spectral comparison on flat domains

[PRISM](../../README.md) · [Project directory](../README.md) · [Claims and grades](../../STATUS.md) · [Publication record](../../HISTORY.md)

**When do flat surfaces and the plane have the same low spectral data for optimisation?**

An open set of finite area has a sequence of Dirichlet eigenvalues, counted with multiplicity. Multiply the first k by the area to remove the scale. Compare the sets of vectors that can be bounded coordinate by coordinate by these spectra.

## [A different unitary phase at every rank](phases.md)

Four planar estimates imply a discrete Weyl comparison on a cylinder even if the minimizing phase changes with each index. [The proof](phase-methods.md) opens a long cover and averages over phases. [The main theorem](phases.md#1-statement) takes P² ≥ 10πV and states the hypotheses left explicit in Lean.

## [When Dirichlet spectra on a flat cylinder become planar](cylinders.md)

Fix the area first. Can one choose an equal-area replacement before the rank, the ambient unitary twist and the spectral index are known? The cylinder paper gives three ways to set the required circumference.

| Test family | Sufficient condition | What is controlled |
| --- | --- | --- |
| First dn levels for every rank d and twist | P² ≥ DV⌊21n/5⌋ | One planar replacement for all probes and full spectra for weak minimizers |
| Closed energy window E ≥ 18 | P² ≥ DV⌈E/12⌉ | All probes with Vλ ≤ E |
| One effective index n | P² ≥ 10 V n | Infima and transfer of attainment |

Here P is circumference, V is area, D = (13/3)(1 + 10/(3 sinh²(9/4))) and an index j at rank d has effective index ⌈j/d⌉.

[Main theorem](cylinders.md?plain=1#L54-L83) · [Quantitative gain](cylinders.md?plain=1#L465-L519) · [Lean proof](../../lean/Gpt/FlatDomainRiseCap.lean#L258) · [Verification](../../STATUS.md)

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

At fixed circumference, ask how the domain area controls the sum of the first k eigenvalues. A common phase is one option. Minimizing separately at every index gives the stronger comparison in the [phase paper](phases.md).

## What to check

Keep comparisons of sums, coordinatewise comparisons and statements about an individual eigenvalue separate. State when a conclusion uses an external planar inequality. Record the class of admissible domains.

## Related questions

[A different spectral question in outer billiards](../area-spectrum/guide.md) · [Pólya inequalities and eigenvalue counts](../mode-counts/guide.md)
