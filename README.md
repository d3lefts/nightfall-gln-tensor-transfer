# Cardinality-free tensor transfer and mixed-place coefficient recovery

NIGHTFALL Research · Devin J. Wright

## What the result says

An integer test of height H has every entry bounded in absolute value by H. A target is in the H-hull of a finite dictionary when every such test that annihilates all dictionary elements also annihilates the target.

Over any characteristic-zero field, let the real number m ≥ 2 bound the two input dimensions, the dictionary entries and the output test entries. If the inputs belong to their respective hulls at heights m⁴ and m⁷, then their tensor belongs to the height-m hull of the pairwise tensor dictionary. The proof also applies to the actual Kronecker product of matrices, measuring each matrix dimension by its number of entries. The symmetric exponent 7 follows by monotonicity. Neither dictionary needs a cardinality bound.

A subdictionary with at most the ambient dimension many elements preserves the hull at all heights. The proof combines this compression with a powered Dirichlet kernel for the approximation estimate, centered differences of integer approximants and a separate small-dimensional argument.

## From transfer to arithmetic recovery

For finite formal sums with real exponents, the theorem permits local input cutoffs at least 4H and 7H at output cutoff H ≥ 1. The summand and per-summand dictionary budgets are separate. Neither is required to be at most H. With two injective exponent maps and a specified output exponent e, the matching pairs inject into each input index set. The matched count is thus bounded by the smaller summand count.

Suppose that a finite set A of places uses the ordinary triangle inequality and every place outside A satisfies the strong triangle inequality. Let t and t′ be the two log summand budgets, s and s′ the log dictionary budgets, and x and y the local cost offsets. With the integrality, product inequality, dimension, entry, monotonicity and nonnegative κ assumptions in the final theorem, the sufficient margin is

    Σₚ (xₚ + yₚ − X) + κ Σₚ∈A (H + c + min(tₚ, t′ₚ)) < 0.

The coefficient at e is recovered at height exp(H) with tensor costs at most X + e and a dictionary of size at most

    Σₚ exp(min(tₚ, t′ₚ)) exp(sₚ + s′ₚ).

The smaller-count bound uses injectivity of the exponent labels. Repeated labels remain covered by the unrestricted split formula with the full product count. Log-size overheads from summation, coordinates and integer coefficients vanish at strong-triangle places. The formulas concern finite recovery. Neither optimality of exponent 7 nor a new asymptotic consequence for GLN is asserted.

## Twelve compared declarations

All names are relative to Nightfall.GLN.

| Source | Result |
| --- | --- |
| Compression | compress_hull |
| Transfer7 | tensor_asymmetric_cardinality_free7 |
| Transfer7 | hull_tensor_asymmetric_cardinality_free7 |
| Transfer7 | near_kronecker_asymmetric_cardinality_free7 |
| Arithmetic7 | near_kronecker_7 |
| Arithmetic7 | HasBoundedExpansion.kronecker_7 |
| Arithmetic7 | HasSplitExpansion.kronecker_cardinality_free7 |
| Arithmetic7 | split_tensor_product_formula_cardinality_free7 |
| MixedPlaceRecovery | HasCoefficientSlice.product_formula_mixed |
| CoefficientSupport | HasInjectiveExpansion.of_support |
| MatchedCoefficient | HasInjectiveExpansion.matched_slice |
| MatchedCoefficient | matched_tensor_product_formula_mixed |

Challenge imports only Mathlib. Its fourteen concrete definitions fix the mathematical vocabulary. The twelve statement placeholders are confined to Challenge. Solution imports CoefficientSupport and the transitive proof chain and reports the axioms of all twelve targets.

## Provenance

The [previous NIGHTFALL proof](https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597) established exponents 4 and 10 with a count restriction. This development retains the [GLN](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) definitions and adapts its Fourier method under Apache-2.0. It adds ten proof modules and compares only the new endpoints. It is independent of the upstream project build. The pinned Mathlib revision is fc4f59e577feb1a4956671bc04ac18aaaf8cd842 for Lean 4.36.0.

## From the individual statements to the coefficient bound

The bilinear test formulation is a vanishing statement for a fixed integral test. The hull and matrix forms quantify over all such tests and permit any output dictionary containing the pairwise products. The bounded expansion uses the same cutoff 7H twice. Its output has cutoff H and twice the common count budget. For split expansions the two input cutoffs are 4H and 7H, and the summand and dictionary budgets add separately. The unrestricted product theorem permits larger input cutoffs and pays for the sum of both log summand bounds in its strict margin.

For a single coefficient, the mixed formula starts directly from local slices. The required product inequality holds for every nonzero element of the specified subring. The coefficient entries must belong to that subring. At an ordinary place the triangle inequality charges the test height, the coordinate count and the slice count. Elsewhere the strong triangle inequality removes this loss. At zero values the logarithmic bound is vacuous. The strict margin rules out an empty set of places.

A common finite support with the required coefficient witnesses supplies an injectively labelled expansion. At a fixed output exponent, either label of a matching pair determines the other. This is why the last two statements give the smaller-count bound. The final cost conclusion is membership in the tensor cost predicate at X + e. The witness consists of actual Kronecker products with additive cost labels.

## Reading and replay

The mathematical statements are in [Challenge.lean](Challenge.lean). Its proof placeholders let the statements be audited separately. The implementation in [Solution.lean](Solution.lean) imports the actual proofs and has no dependence on Challenge. The [Comparator configuration](comparator-transfer7.json) selects the exact targets. Concrete definitions are fixed in the statement and are not designated as holes.

Use Lean 4.36.0 with the committed Lake manifest. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution
lake comparator --config comparator-transfer7.json
```

The GitHub Actions job calls Palomar's full reusable mechanical workflow at a fixed pipeline commit. Its report is a preflight. The registry separately authenticates the submitter, verifies a pinned public commit, renders the statements and runs an editorial check.

## Authorship and scope

Devin J. Wright directed the research for NIGHTFALL and is the responsible maintainer. AI agents contributed substantially to mathematical discovery, formal proofs, statement preparation and checking. No independent human referee report, claim of global novelty or endorsement by the GLN authors is implied. The licence for this repository snapshot is [Apache-2.0](LICENSE). The cited GLN source is also licensed under Apache-2.0. The distinct prior theorem set is preserved at [the earlier public commit](https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597).
