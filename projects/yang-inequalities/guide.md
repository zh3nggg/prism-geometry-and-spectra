# Yang inequalities

[PRISM](../../README.md) · [Project directory](../README.md) · [Claims and grades](../../STATUS.md) · [Publication record](../../HISTORY.md)

## [Optimal growth under Yang’s inequalities](extremal.md)

Normalize the first term to one. Each new term is confined to an interval determined by the two preceding sums of powers. To maximize long-term growth, should one always take the right endpoint?

In dimension four the endpoint rule is optimal. In dimension five the failure can be so small that a numerical comparison is misleading. A variation at a single sufficiently late odd index gives an analytic separation. The [Lean proof](../../lean/Gpt/YangDimensionTransition.lean#L103) works for every real dimension greater than four.

| Question | Argument |
|---|---|
| Which sequences satisfy the scalar tests? | [Prescribed moments of a nonnegative symmetric matrix](moments.md) |
| What changes if the target rank is chosen first? | [A limit and a strictly larger limit](extremal.md?plain=1#L57) |
| What does the extremal calculation give in dimension two? | [Finite formula and bounds for actual plane domains](plane.md) |
| How can a finite computation enclose an infinite optimum? | [Integer witnesses at dimension five](certificate.md) |

## Scope

The matrix construction matches first and second moments of the rows. It imposes no commutation condition on underlying coordinate operators. Realization by an open set would require further information.

[Verification](../../VERIFICATION.md) · [Related spectral comparisons](../flat-domains/guide.md)
