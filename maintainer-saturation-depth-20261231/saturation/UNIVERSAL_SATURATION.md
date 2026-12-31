# Universal exact finite-height recovery and multiplicative tensor demand
NIGHTFALL Research — December 31, 2026. Devin J. Wright. AI-assisted proof development; global novelty and upstream integration not established.

## Exact saturation
Let K be any characteristic-zero field, G a finite collection of integer vectors in d coordinates, every entry bounded in absolute value by M≥1. For every target U in K^d, every natural demand q and every test height H≥(d−1)! M^(d−1), the following are equivalent (with truncated natural subtraction at d=0):
* every integer functional of sup norm ≤H that detects U detects at least q elements of G;
* every K-linear functional that detects U detects at least q elements of G.

The dictionary cardinality, q and target coefficients do not enter the cutoff. There is no d≤M assumption in this theorem. In dimension zero both conditions are vacuous. Formal endpoint: Robust.robustHull_exact_at_minorCutoff.

## Constructive certificate
Given a field functional a detecting U, collect the dictionary vectors g with a.g=0. Choose a Q-basis of their span from these original columns, forming integer matrix X of width r. A full-column-rank integer matrix has an invertible r×r row minor B selected by an injective map e; put S for the corresponding row-selection matrix. The minor projector P = det(B) I − X adj(B) S annihilates X, and aP=det(B)a. Thus at least one row w of P detects U, while w kills every original dictionary element killed by a. At every selected row P vanishes; at an unselected row its entries are either zero, det(B), or the negative of a single row-replacement determinant. By the permutation expansion, each is at most r! M^r in absolute value. Nonzero detection implies r<d. Hence ||w||∞≤(d−1)!M^(d−1). Lean endpoints: integer_row_minor, minorProjection_mul, minorProjection_vecMul, minorProjection_zero_pivot, minorProjection_bound, bounded_detector_of_annihilator_minor.

The earlier rank-adaptive elimination and Gram projector constructions in this archive are independent intermediate upper bounds, not the final quantitative cutoff.

## Lower bound: the power is optimal
For fixed d=p+1, any positive integer c, take the p sparse offers e_i−c e_{i+1} and target e_p. An integer test annihilating every offer has l_0=c^p l_p. At height H<c^p it cannot detect the target. Yet the rational functional with coordinates (c^p,c^(p−1),...,1) kills all offers and detects the target. Thus exact saturation fails below c^(d−1), even at demand one. The fixed-d exponent d−1 in the upper bound cannot be reduced (up to a d-dependent multiplicative constant). The remaining factor (d−1)! is not claimed optimal. Formal endpoint: Optimal.fixed_saturation_lower.

## Universal multiplicative tensor robustness
For output integer test L of entries ≤R, second dictionary G with entries ≤M, and actual second dimension d, suppose F determines T with demand q_F at test height d R M; G determines U with demand q_G at test height (d−1)! M^(d−1). Both targets arbitrary characteristic-zero field vectors; first dictionary entries unrestricted. If L detects T⊗U it detects at least q_F q_G tagged pair offers. Indeed use a=T^t L in the exact saturation theorem; at least q_G distinct g have T^t Lg≠0. For each, the integer test Lg has height ≤dRM and detects at least q_F f. Count distinct pairs. Endpoint: universal_product_minor_asymmetric. The original polynomial GLN transference still offers additive demand at much smaller heights for large d. No universal multiplicative guarantee at those previous cutoffs is asserted. The construction is a specialized application of classical row minors, Cramer's rule and annihilator duality; no claim to have invented those.

## Verification
The parent package (55 endpoints / 19 extension modules) was already clean-built and independently replayed. Six added modules contain 34 public theorem statements. Their fresh isolated source build uses the previously verified dependency environment, followed by independent leanchecker and complete per-theorem axiom audit; final receipts accompany the release. Standard axioms only. Reproduce all source and replay from the pinned mathlib commit using replay.sh. No precompiled objects included.

The direct native-shaped matrix adapter `nearMatrix_exact_span` proves that GLN's original NearMatrix definition is equivalent to ordinary K-linear span membership at this cutoff; no new recovery predicate is needed. `hull_exact_span` gives the flattened counterpart.
