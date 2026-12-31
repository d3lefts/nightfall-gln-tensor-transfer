# Exact prices and positive-depth compression for bounded integer tests

Devin J. Wright · NIGHTFALL Research · 30 December 2026

## Result

At any fixed price cap a finite dictionary of integral matrices gives a system of homogeneous equations on integer tests inside a coordinate box. An integral test passes when it annihilates every affordable matrix. A target recovers when every passing test annihilates that target. Each price is a bound on the largest individual offer price.

One integral equation can replace any nonempty finite list of these equations in the same coordinates. Every integral inequality derivable with at most n nested divisions remains derivable at that same depth, in both directions, for each n ≥ 1. Every positive Chvátal–Gomory closure is identical. The single row may depend on the cap, and its coefficients may be large. The real relaxation at depth zero may change.

A fixed height H ≥ 1 also admits one panel of exactly d bounded integral tests, where d counts the matrix entries. Each panel member is labeled by the cheapest offer it detects, with +∞ if no offer is detected. The price of every target over every characteristic-zero field in the statement is the maximum label among tests detecting it, with −∞ for the empty maximum. A single subset of at most d original offers preserves recovery for every height and cap.

## Compared endpoints

The Challenge contains 27 theorem statements in Nightfall.GLN.Price and its subnamespaces. Solution imports the proof development and proves the last three corollaries using the concrete four-offer subspace identity. The source definitions and inductive rules are concrete on both sides, with no definition holes. Challenge theorem placeholders are separate from Solution.

- recover_of_product, optimal_iff and product_iff_shift give residual recovery, equality and the exact conversion from independently chosen finite-place bounds to one supported positive divisor.
- realFeasible_stage, stage_one_finite, Merge.merge_all, Merge.compress_closures and Overhead.semantic_gap relate literal derivations to geometric closures, prove one-equation compression and distinguish a one-round collapse from a depth-two derivation.
- near_matrix_certificate, least_matrix_certificate, panel_lower_bound, simultaneous_tests_sharp, universal_matrix_price and sparse_offers establish complete finite certification, optimal simultaneous tests, exact prices and original-offer sparsification.
- quotient_squeeze_rank, box_squeeze, rounds_closed and rank_square give unconditional geometric exclusions and numerical budget estimates.
- near_depth_adaptive_iff, near_matrix_depth_iff and universal_matrix_depth assume the displayed EmptyFlat geometric hypothesis. The problem of formally discharging this width input is outside these statements.
- Persistence.radius_survives, Persistence.schedule_258 and Persistence.lower_258 give contraction and persistence implications. The four support hypotheses imply 1,170 surviving rounds and a literal depth of at least 1,171 for a detected target. The existence of a 258-dimensional body satisfying those hypotheses is not a target here.
- Rank.pool_separation, Rank.pool_unbounded and Rank.pool_repeat exhibit the exact two-round obstruction, arbitrarily large optimal residual products already in six coordinates, and the exact replicated product 21k/20 for k positive blocks.

The matrix interface is adapted from the pinned earlier NIGHTFALL GLN submission at https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597, itself based on https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451. This work concerns the finite matrix problem. It makes no claim about the optimal asymptotic rounding depth, proof size, computational efficiency, or priority.

## The proof system and the price

Depth counts nested divisions with integer rounding. Initial rules, addition, nonnegative integer scaling and weakening cost no rounds. A geometric round keeps every integral linear upper bound obtained by rounding down a real bound. The real feasible set of the literal stage is the corresponding closure whenever signed coordinate bounds are available at depth zero. Equality of feasible sets does not equate syntactic derivability with validity of each real inequality. In the height-three six-coordinate example the real body collapses at round one, yet a specified upper bound needs depth two.

The finite generation theorem gives a finite list of first-stage consequences sufficient for transferring every first-stage consequence to another system. To merge the equations u = 0 and v = 0, replace them by u + Nv = 0. With free two-sided bounds on u, every sufficiently large integer N works simultaneously for all positive stages. The remainder in a first division can be corrected using these free bounds. Iteration handles any nonempty finite list. This strengthens preservation of integer solutions to preservation of the entire positive proof hierarchy. The merged row need not occur among the original offers. By contrast, the sparse dictionary result retains only original offers.

A complete certificate expresses a target as a linear combination of at most d integral directions with finite proofs. For a least real price one bounded test also detects the target and kills every strictly cheaper offer. The sharp test count assumes height at least one, and its lower bound already holds for rational targets. The empty maximum and an undetected test account for the zero target and unattainable prices.

## Residual estimates and depth

For nonnegative rational height B and finitely many primes, each local residual represents the integral target modulo the same rational subspace. The product of B, the ordinary ℓ₁ residual mass and the local coordinate bounds being below one suffices for recovery. At each strict threshold T this product condition is equivalent to finding an ordinary residual r and a positive divisor g supported on those primes with B‖r‖₁ < Tg and the target congruent to g times an integral vector. For a detecting form of height W and positive B and W, the lower bound B/W is attained exactly under the ordinary equality and integral divisibility conditions of Matches and the stated prime support condition.

At height seven the four explicit zero-price offers give a separate example. Outside their rational span the least cap is zero, the minimum depth is two and the residual product is at least 21/20. A primitive family makes the minimum product arbitrarily large in six coordinates. Repeating the third coordinate target over k independent blocks gives exactly 21k/20.

The quotient estimates exclude nonzero projected integer multiples at scales (r+1)^(r+1) for a symmetric convex body and 2[8(⌊√r⌋+1)]^d for a centered box section of positive height. Here r is the dimension of the span of the integer points. With the smaller of those scales k and initial affine dimension m the depth budget is 1 + m + 18k(d+1) Σ_{0 ≤ j < m} j!. For d ≥ 1 the uniform budget is at most 37d(d+1)(16d^(3/2))^d.

EmptyFlat asks that a nonempty compact convex set of positive affine dimension j with no integer point fit in an open unit slab between consecutive integer levels or have a nonconstant integral direction of width below 2j. This is an explicit input to the depth implications. The geometric background includes [Averkov et al.](https://arxiv.org/abs/1210.6280) on affine hulls and the [Wang–Xue preprint](https://arxiv.org/abs/2612.28987) on flatness. [Kannan](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1980/Archive/ERL-m-80-2.pdf) gives background on integer program aggregation.

In the opposite direction a signed feasible ray with the stated projected multiple survives j rounds after rescaling by 2^(-j) if its multiple is at least 2^(j-1), under the symmetry and box hypotheses. The four-step schedule uses signed feasible points and four explicit support bounds at thresholds 4, 3, 2 and 1. The name 258 indicates a motivating application. The compared implication is dimension-independent and constructs no numerical offer.

## Supporting notes

These three mathematical notes document the progression from the divisor criterion to price completeness and proof depth. The linked manuscripts describe additional written mathematics. The formal claims submitted here are precisely the declarations in the Comparator list. Theorems about the existence of high-rank bodies, volume estimates and polytope embeddings in the last note lie outside that list. Counts in each note describe its original research archive.

- [Divisor recovery and equality](notes/NIGHTFALL_GLN_Exact_Price_v2.0.pdf)
- [Universal prices and six-coordinate examples](notes/NIGHTFALL_GLN_Universal_Prices_v3.0.pdf)
- [Rounding depth and one-equation compression](notes/NIGHTFALL_GLN_Rounding_Depth_v4.0.pdf)

## Reading and replay

The mathematical statements are in [Challenge.lean](Challenge.lean). Its proof placeholders let the statements be audited separately. The implementation in [Solution.lean](Solution.lean) imports the actual proofs and has no dependence on Challenge. The [Comparator configuration](comparator-prices.json) selects the exact targets. Concrete definitions are fixed in the statement and are not designated as holes.

Use Lean 4.36.0 with the committed Lake manifest. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution
lake comparator --config comparator-prices.json
```

The GitHub Actions job calls Palomar's full reusable mechanical workflow at a fixed pipeline commit. Its report is a preflight. The registry separately authenticates the submitter, verifies a pinned public commit, renders the statements and runs an editorial check.

## Authorship and scope

Devin J. Wright directed the research for NIGHTFALL and is the responsible maintainer. AI agents contributed substantially to mathematical discovery, formal proofs, statement preparation and checking. No independent human referee report, claim of global novelty or endorsement by the GLN authors is implied. The licence for this repository snapshot is [Apache-2.0](LICENSE). The cited GLN source is also licensed under Apache-2.0. The distinct prior theorem set is preserved at [the earlier public commit](https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597).
