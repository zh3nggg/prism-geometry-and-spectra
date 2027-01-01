# Verification of the numerical and phase comparisons

[Yang inequalities](projects/yang-inequalities/extremal.md) · [Phase minima](projects/flat-domains/phases.md) · [Source hashes](lean/GROWTH.sha256)

## Rebuild

Use elan with a working C toolchain and Git. The toolchain file fixes Lean 4.37.1. The Lake manifest pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and fixes the other packages. Run from the repository root.

~~~sh
cd lean
sha256sum -c GROWTH.sha256
lake exe cache get
lake build Prism:elabArts
lake env lean -j2 -DwarningAsError=true CheckGrowth.lean
lake env lean -j2 -DwarningAsError=true CheckCylinders.lean
lake env lean -j2 -DwarningAsError=true Check.lean
~~~

There are 314 implementation modules in the complete import graph. The three entry points below share dependencies. The inventory includes each implementation file once and omits the import wrapper, diagnostics and build products.

| Root | Purpose |
|---|---|
| [Gpt.YangDimensionDigits](lean/Gpt/YangDimensionDigits.lean) | The growth and stability theorems, quadratic approximation and five-dimensional certificate |
| [Gpt.FlatDomainRowsDual](lean/Gpt/FlatDomainRowsDual.lean) | The finite multiplier tests for the row-moment problem |
| [Gpt.FlatDomainWideMain](lean/Gpt/FlatDomainWideMain.lean) | Prefix, Riesz and common-interval comparisons subject to four planar inputs |

The three axiom drivers check 128, 452 and 25 different names respectively, 605 in total. The new groups contain 129 query occurrences. The planar finite ratio occurs twice in its original group, so [CheckGrowth](lean/CheckGrowth.lean) queries it once.

## Scope of verification

The independent build reused the 174 implementation objects from the cylinder release by matching the frozen sources, import graph, environment and object hashes. It compiled the 140 additions separately, with warnings treated as errors. A subsequent pass replayed the local logical declarations using Lean’s kernel replay mechanism in dependency order. The target modules were removed from the initial environment. The pass loaded external declarations from the pinned dependencies. It recorded 7,027 logical declaration occurrences, 7,011 distinct logical names and 5,398 distinct theorems. Shared generated declarations can occur in more than one module. The pass accounted separately for 13 runtime-only entries. The objects were also checked for transitive axiom dependencies. Every named result uses at most propositional extensionality, classical choice and quotient soundness.

These checks are relative to the same Lean kernel, toolchain and external libraries. They check the statements expressed in Lean. Physical interpretation, the mathematical significance of the conclusions and their relation to earlier work require a separate reading. No independent proof assistant or human referee is implied.

### Which assumptions remain?

- The Yang comparison concerns real sequences normalized at the first entry. Its set of feasible candidates is specified in the theorems. The equivalence with a row-moment problem requires an ordered, divergent spectrum. No operator realization is asserted. The [worked example](projects/yang-inequalities/certificate.md) is verified all the way to its decimal endpoints.
- The [phase theorem](projects/flat-domains/phases.md#remaining-input-from-the-plane) takes a structure named [Euclidean](lean/Gpt/FlatDomainPhasePlanar.lean#L56). Its four fields are mathematical premises. Axiom queries cannot discharge them. The external results are cited in the paper. No upstream Lean proof for those four comparisons is imported. The earlier, stronger geometric restriction in the companion derivation also uses a discrete planar estimate.
- The unitary boundary conditions come from the ambient flat cylinder. The conversion of the outside planar results to the conventions of this library includes written arguments about coordinates and approximation. The identification of the real and complex test-space minima has its own [formal proof](lean/Gpt/FlatDomainPlaneCoreMin.lean#L63).

## Source groups

Each manifest gives paths relative to `lean/`, source hashes and named queries. Query generation follows the group index. A module can expose a theorem that is checked later in a combined driver.

| Group | Added modules | Main use |
|---|---:|---|
| [Planar envelope](lean/series/odd.json) | 10 | Exact next-level bound and comparison with domains |
| [Moment reconstruction](lean/series/rows.json) | 5 | Infinite arrays, finite tests and extensions |
| [Growth](lean/series/yang.json) | 43 | Dimension threshold, two orders of optimization and uniqueness |
| [Quadratic rate](lean/series/quadratic.json) | 8 | Shape of the optimizer and finite error bounds |
| [Digits](lean/series/digits.json) | 6 | Integer certificate checkers and rank 400 example |
| [Opened covers](lean/series/phase.json) | 45 | Independent phase minimization, unitary reduction and shared intervals |
| [Phase averaging](lean/series/wide.json) | 23 | Improved circumference bound with fewer inputs |

The numerical scripts are optional. Running Lean on the certificate requires no numerical optimizer. For a thinner first check, build just the corresponding root and inspect the named theorem in the paper. The inventory from [the previous release](lean/CYLINDERS.sha256) remains valid for its original subset.
