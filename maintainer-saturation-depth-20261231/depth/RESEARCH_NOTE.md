# Unconditional quantitative certification depth for finite priced GLN recovery

NIGHTFALL Research · Devin J. Wright · 31 December 2026
AI-assisted mathematical research and formal proof. No global priority determination.

## Verified results

Let d be the flattened ambient dimension, B≥1 the integral test height, and E≥1 the entry bound on all affordable integer offers at the selected price. Write

    D(d,E) = (d−1)! E^(d−1)

with natural truncated subtraction for d=0. The certificate proof system counts only nested integral divisions; signed sums and nonnegative integer scaling cost no rounding rounds.

1. **Unconditional uniform height bound.** Every recoverable integral target at every price cap has a literal derivation with depth at most
   `2 d! B^d (B+2)^d + 1` for d≥1. The actual certified budget is `uniformDepth d B`, no larger than that displayed bound. This is independent of the target coefficients, offer sizes, dictionary size, price scale and price cap. The same conclusion holds for the field-coordinate certificates of every characteristic-zero matrix target.
2. **Exact simultaneous integral dual bound.** The prior optimal-cardinality simultaneous test panel has integer witness directions with entry magnitude at most `D(d,B)`, derived directly as cofactors of its bounded square integer matrix. There is no new assumption on the dictionary.
3. **High-height saturation implies one literal round.** If `B ≥ D(d,E)`, every recoverable integral target is valid on ALL real feasible tests and admits a one-round derivation. The affine dimension, field characteristic-zero and all price choices are as above.
4. **Uniform offer-height bound at every test height.** At arbitrary integral B≥1, depth is at most `2 d! D(d,E)^d (D(d,E)+2)^d+1` (with the explicit d=0 convention in the source). This bound depends only on dimension and affordable entry height, not on B, target, dictionary size or price. For B≥D(d,E), use one round instead.
5. **Exact rank-one depth.** For every bounded real feasible body containing zero whose linear span has dimension at most one, every integral equality valid on the integral points admits a literal one-round proof. This requires no rationality or symmetry of the line, bound on offer sizes, or EmptyFlat hypothesis. The example d=2, B=1, offer (1,−2), target (0,1) needs exactly one round. The genuine real point (1,1/2) blocks depth zero.
6. **Affine-line flatness.** The earlier EmptyFlat geometric input is proved unconditionally in affine dimension one, for arbitrary compact convex integer-free bodies in arbitrary finite ambient dimensions.

## Proof mechanism

The prior exact-price panel has exactly d bounded integral tests. Its square integer panel matrix A is nonsingular: the original integral dual gives A W a diagonal matrix with nonzero diagonal. Replacing the original witnesses by columns of adj(A) preserves this diagonal pairing pattern. Each entry is a signed determinant of a (d−1)-minor, of stated magnitude by the Leibniz expansion. The original boxed-depth theorem now applies only to these bounded dual directions. A bounded dual direction is certified precisely at the price of its test. Every arbitrary integral target is a real-linear combination of affordable dual directions; one final real cut yields a literal derivation at the common budget. For high height, choose instead a bounded primal basis adapted to the affordable offer span. The integral duals of the remaining basis vectors kill every offer and fit inside the test height, proving that a recovered target vanishes on the real body. Finally, choose the better of the uniform height certificate and the high-height one-round certificate to obtain the B-independent offer-height bound.

In dimension one, absence of a positive pairing below one forces the additive subgroup of integer linear evaluations at a nonzero vector to have a least positive element t≥1. Choose a pairing within one of the infimum, then subtract a smaller pairing if one exists. Coordinate floors show the vector is t times an integral vector. On the bounded line, either a nonzero integral survivor spans the entire line or a small positive pairing exists. Integer division by that pairing decomposes each target into signed thin forms handled within a single rounding round. The affine-line extension also treats the coset offset using integral constant forms.

## Scope and reproducibility

This package **does not claim to remove EmptyFlat from the prior dimension-only (independent of both B and E) budget in higher dimensions**. It supplies separately a common target-independent height budget, an E-dependent budget uniform in height, and sharp rank-one/high-height one-round certificates. The full geometric hypothesis beyond affine dimension one remains open in this formalization.

Base source pin: github.com/d3lefts/nightfall-gln-exact-prices at b6c37a5953cefb9c8c3f34b6e8de90b9b12ddfb0.
Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The source was rebuilt in an isolated clone with the matching compiled dependency cache. All ten source modules separately passed leanchecker. All 24 named new endpoints audited in the compiler logs depend only on propext, Classical.choice, Quot.sound. No placeholders or special axioms.
