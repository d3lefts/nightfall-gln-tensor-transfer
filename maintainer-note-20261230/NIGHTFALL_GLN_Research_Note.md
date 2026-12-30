# Quantitative tensor transference with finite arithmetic recovery

**Devin J. Wright, NIGHTFALL Research**  
Research note for the maintainers of `constantterm/gln`, 30 December 2026  
AI-assisted mathematical research and formalization.

## Abstract

GLN's approximate-span tensor lemma admits a substantially smaller explicit cutoff. We give an independently mechanically verified asymmetric transfer theorem at input heights `m^4` and `m^10`, a symmetric witness 10 in place of the original witness 70, and the corresponding finite bounded-expansion and arithmetic product-formula estimates. A further powered-Dirichlet argument below yields a candidate replacement of 10 by 7, with a dimension-sensitive cutoff of order `m^5 log m`. A second independently kernel-replayed extension eliminates both dictionary-cardinality restrictions and both dictionary-budget restrictions in the finite arithmetic theorem. We separate the certified transfer and arithmetic results from the powered-Dirichlet proof, whose complete formalization is not yet finished.

## 1. Exact scope and reproducibility

- Original GLN source: [commit 9924a353b78b2920c20fdf585ae0e302d6206451](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), Apache-2.0.
- NIGHTFALL certified implementation: [commit 5839f0d7f04ab29d34d022d5eac861ea94f7e597](https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597).
- Independent Palomar mechanical verification: [run 52653299609](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52653299609), successful on the certified commit. The exact Mathlib-only challenge has eleven theorem endpoints and eleven concrete definitions. The registry's editorial review remains pending; no editorial acceptance is claimed.
- Lean 4.36.0, canonical Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842; permitted axioms `propext`, `Classical.choice`, `Quot.sound`. Source, exact target declarations, comparator configuration and replay instructions are in the pinned repository.

The original GLN theory and Fourier construction belong to GLN's authors. This note concerns quantitative strengthenings of specific lemmas, not a new proof of RH or Langlands, nor a claim about an optimal possible exponent.

## 2. Certified asymmetric theorem

For a finite integer dictionary F in Z^I and characteristic-zero field K, write

    Hull_h(F) = {T in K^I : for every a in Z^I with ||a||∞ ≤ h,
                              (∀ f in F, a·f = 0) ⇒ a·T = 0}.

Let m≥2 bound |I|, |J|, the absolute entries of F and G, and the entries of an integer test matrix L. In the certified flattened endpoint assume additionally |G|≤m; there is no bound on |F|. Suppose fᵀLg=0 for every f in F and g in G. Then

    T ∈ Hull_(m⁴)(F), U ∈ Hull_(m¹⁰)(G) ⇒ TᵀLU = 0.

Consequently the actual Kronecker dictionary determines the tensor at height m when both inputs are determined at height m¹⁰. The matrix wrapper retains both dictionary-size bounds in its certified statement. See `tensor_asymmetric_field`, `near_kronecker_asymmetric`, and `near_kronecker_10` in [Challenge.lean](https://github.com/d3lefts/nightfall-gln-tensor-transfer/blob/5839f0d7f04ab29d34d022d5eac861ea94f7e597/Challenge.lean#L37-L82).

The proof sharpens the central coefficient and cosine bounds in GLN's averaging construction, then centers successive rounded differences before contracting with L. The rational-basis expansion lifts the real argument to all characteristic-zero fields.

## 3. Actual consumer: bounded expansion and finite product formula

GLN's [TensorProduct.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/TensorProduct.lean#L17-L39) supplies the original witness C=70 to [Expansion.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/Expansion.lean#L141-L166), with m=exp(H). The certified replacement `HasBoundedExpansion.kronecker_asymmetric` requires input log cutoffs 4H and 10H; `kronecker_10` gives a symmetric 10H cutoff. The output remains H, with the same sum of coefficient/term-count bounds and the original tensor cost predicate. At fixed H the symmetric input test-height requirement falls by exp(60H).

The next result directly strengthens [ProductFormula.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/ProductFormula.lean#L21-L59). At each place p, let t_p,t'_p bound the logarithms of the numbers of polynomial summands and s_p,s'_p bound the logarithms of the sizes of their integer dictionaries. Let A_p,B_p be the available local log cutoffs. Keep the original monotone cost predicates, product inequality on coefficient subring O, and local absolute values V_p. Assume H≥1, κ≥0, flattened input dimensions and dictionary entries ≤exp(H), output dimension ≤exp(c), and target coefficient entries in O. The independently verified `split_tensor_product_formula` assumes

    A_p ≥ 4H, B_p ≥ 10H, s_p,s'_p ≤ H,
    Σ_p [x_p+y_p−X+κ(H+c+t_p+t'_p)] < 0.

No upper bound on t_p,t'_p by H is required. Its conclusion is the existence of a dictionary of genuine Kronecker cost witnesses at cost ≤X+e, determining the e-th coefficient at height exp(H), with cardinality at most

    Σ_p exp(t_p+t'_p) exp(s_p+s'_p).

The key distinction is that the strict arithmetic margin depends on summand count, not dictionary cardinality. Under the same remaining conditions an available local cutoff B admits H=B/10 instead of B/70 as the symmetric transfer constraint. The strict arithmetic constraint must also hold; no assertion of a universal sevenfold runtime improvement is made.

The consumer route continues through `Made.bilinear`, `Built.tens`, and `HasComplexityLe.tens`. These asymptotic outer statements absorb constants, so their qualitative conclusions do not automatically improve. See the [source-pinned downstream trace](https://github.com/d3lefts/nightfall-gln-tensor-transfer/blob/5839f0d7f04ab29d34d022d5eac861ea94f7e597/GLN_DOWNSTREAM_TRACE.md) and [full finite arithmetic estimate](https://github.com/d3lefts/nightfall-gln-tensor-transfer/blob/5839f0d7f04ab29d34d022d5eac861ea94f7e597/GLN_FINITE_ARITHMETIC_ESTIMATE.md).

## 4. New proof: powered Dirichlet transfer, 4/7

**Status:** written mathematical derivation; the exact scalar parameter inequality in §4.2 is now Lean-certified and independently kernel-replayed in the accompanying `DirichletParameters.lean` (`dirichlet_parameter7`); the full powered-kernel Fourier argument is not yet kernel-certified. It replaces the Fourier-approximation input to the certified centered-contraction proof rather than modifying GLN's global conjectures.

### 4.1 Compact frequency approximation

Let G⊂Z^J be finite, d=|J|, and 0<η≤1/6. Take integers N≥2, k≥1, satisfying

    Nη ≥ 1,        9^k > (k(N−1)+1)^d.

Define the one-dimensional periodic kernel

    P(t) = |N⁻¹ Σ_(j=0)^(N−1) exp(2πijt)|^(2k).

It has nonnegative real Fourier coefficients, all supported in |a|≤k(N−1), and lies in [0,1]. Indeed D(t)^k has nonnegative coefficients c_j whose sum is one; P=|D^k|². Its constant coefficient is Σ_j c_j²≥1/(k(N−1)+1), by Cauchy–Schwarz. If dist(t,Z)≥η, the geometric sum formula and sin(πη)≥3η (concavity on [0,π/6]) imply

    P(t) ≤ (N sin(πη))^(−2k) ≤ 9^(−k).

For U∈Hull_(k(N−1))(G) over R and any r∈R, average ∏_(j∈J) P(rU_j−Σ_(g∈G) θ_g g_j) over θ∈[0,1]^G. A Fourier term at vector a survives precisely when a·g=0 for all g∈G, because all g have integral coordinates. The hull hypothesis then gives a·U=0, so each surviving phase equals one. The average consequently equals the average at zero, and is at least (k(N−1)+1)^(-d), strictly greater than 9^(-k). Some θ therefore makes the product greater than 9^(-k). Since every factor is at most one, none can have distance at least η from Z. Thus

    ∀r∈R, ∃z∈Z^J, v∈span_R(G), ||rU−z−v||∞ < η.

This is the precise rounding input of `rounds_of_hull10` in [FullTransfer.lean](https://github.com/d3lefts/nightfall-gln-tensor-transfer/blob/5839f0d7f04ab29d34d022d5eac861ea94f7e597/FullTransfer.lean#L38-L71). No distributional or probabilistic independence assumption is used.

### 4.2 Uniform cutoff

For m≥3 put η=1/[2(m⁴+1)], N=ceil(2(m⁴+1)), k=ceil(6m²/5), and n=k(N−1). Since

    k ≤ (59/45)m²,   N−1 < (164/81)m⁴,
    n < (9676/3645)m⁶ < (8/3)m⁶ ≤ m⁷,
    n+1 < 3m⁶,

we need only show d log(n+1)<k log9. Using d≤m and the tangent inequality log m≤log3+(m−3)/3,

    log(n+1) < log3+6log m ≤ 7log3+2(m−3)
               < (12/5)m log3.

The last strict inequality holds at m=3 and its right-hand slope (12/5)log3 exceeds 2. Multiplying by m gives the required inequality, as k≥6m²/5. The cutoffs are real; the Fourier frequencies are integers and n is an integer.

For 2≤m<3, d≤2. If rank G=0, coordinate unit annihilators determine U exactly. If rank G=1, choose nonzero g=(a,b); (b,−a) annihilates G and has height ≤m. It forces U into the exact K-span of G. If rank G=d the span is already full. For d=0 or1 the analogous statements are immediate. Contracting L with any g produces an integer vector of height ≤d m²≤m³, annihilating F. Hence the first input at m⁴ suffices. This covers the entire small-m range without the Fourier parameter estimate.

For m≥3 the exact same `exists_small_step`, `asymmetric_reals_from_rounds` and characteristic-zero lifting in the certified proof now apply, with unchanged ε=1/(m⁴+1/2), η and m⁴. The rounding statement of §4.1 meets that proof's weaker non-strict rounding hypothesis. It follows that

    T∈Hull_(m⁴)(F), U∈Hull_(m⁷)(G) ⇒ TᵀLU=0.

### 4.3 Dimension-sensitive finite choice

For fixed m,d, §4.1 gives the explicit admissible height n=k(N−1) with N=ceil(2(m⁴+1)) and any positive integer k satisfying the exact integer inequality 9^k>(n+1)^d. One may choose the smallest such k by an integer search. Uniformly d≤m, choosing k=ceil(5m log m) gives n=O(m⁵ log m). To see this, k≤5m²+1≤(21/4)m² and n+1<12m⁶. Then log(n+1)<log12+6log m<5(log9)log m for m≥2 (check at 2 and compare slopes in log m). Therefore d log(n+1)<k log9. This implies a second exponent 5+o(1) at large m, without an optimality claim.

The source's 70, the independently verified 10, the new analytic 7, and the large-m dimension-sensitive bound refer to the same input annihilator threshold, not to unrelated complexity measures.

## 5. Cardinality-free transfer and finite rank

Let G₀⊆G be a maximal rationally linearly independent subset. It has at most d members, and an integer a annihilates G₀ if and only if it annihilates G. This follows by expressing every g∈G as a rational combination of G₀; it holds over every characteristic-zero field. Thus Hull_h(G)=Hull_h(G₀) at every h. Apply the certified 4/10 theorem (or the new §4 argument) to G₀. The first dictionary can be compressed symmetrically when needed by the matrix wrapper.

Consequences:

1. The 4/10 transfer is now formally verified without any a priori upper bound on either dictionary cardinality. The 4/7 transfer has the same consequence as a written mathematical proof.
2. In the split arithmetic theorem, the hypotheses s_p≤H and s'_p≤H have now been eliminated in Lean, independently of t_p,t'_p. Use the cardinality-free transfer and retain the original cost membership and cardinality controls. Thus none of the four term-count or dictionary-size budgets needs to lie below H. The output dictionary, too, can mathematically be compressed to a subset spanning the same rational space, with cardinality at most the minimum of the output ambient dimension and the established dictionary-size bound; this extra cap is not yet formalized in the accompanying source.
3. Swapping factors is legitimate even per place, since the tensor factors are related by coordinate permutation. Thus the local cutoff requirement can be phrased min(A_p,B_p)≥4H and max(A_p,B_p)≥7H after the new Fourier lemma is formalized. The same statement with 10 in place of 7 follows from the already certified endpoints and compression.

A separate low-rank estimate further improves the first exponent. If rank_Q(G)=r<d, choose r independent columns and r pivot rows having a nonzero r×r determinant. Cramer's rule for each remaining coordinate furnishes an integral annihilator, with coefficients r×r minors bounded by r!m^r, whose collection forces U to lie in the exact K-span of G once the second cutoff reaches max(1,r!m^r). Each first-factor contraction Lg is an integer vector of height at most d m²≤m³ and annihilates F. Thus

    T∈Hull_(m³)(F), U∈Hull_(max(1,r!m^r))(G) ⇒ TᵀLU=0.

The r=0 case uses the coordinate units, and full rank needs no second cutoff. The bound can be tightened to the largest absolute coefficient in the selected Cramer relations; rank- or instance-sensitive certification may beat uniform powers materially.

### 5.1 New independently kernel-replayed endpoints

The accompanying additive Lean modules have been built from the immutable certified package source under Lean 4.36.0 and its pinned Mathlib dependency. Fresh `leanchecker` replays of all three modules exited 0 on 30 December 2026. The six new substantive theorem endpoints below list only the permitted standard axioms:

| Source | Lean declaration | Status |
|---|---|---|
| Compression.lean | `compress_hull` | Basis extraction preserves every bounded-annihilator hull |
| Compression.lean | `tensor_asymmetric_cardinality_free` | 4/10, no dictionary-size assumptions |
| Compression.lean | `near_kronecker_asymmetric_cardinality_free` | Actual Kronecker matrix theorem |
| CardinalityFreeArithmetic.lean | `HasSplitExpansion.kronecker_cardinality_free` | No restrictions s,s'≤H |
| CardinalityFreeArithmetic.lean | `split_tensor_product_formula_cardinality_free` | Full finite arithmetic consumer, no restrictions s_p,s'_p≤H |
| DirichletParameters.lean | `dirichlet_parameter7` | Uniform exact scalar inequality for m≥3 |

The new formal arithmetic endpoints are stronger than the earlier Palomar targets, but have not themselves been submitted to Palomar. The proof-value dependencies use the same certified transfer and arithmetic framework. The new scalar endpoint alone does not certify the powered-kernel step or the full 4/7 theorem.

## 6. Strict applicability example

Take m=16, a first dictionary {e₁} in dimension 2, T=e₁, and a second dictionary in dimension 9 consisting of g_i=e_i−16e_(i+1), i=1,…,8, with U=e₉. Its integer annihilator lattice is generated by (16⁸,16⁷,…,16,1). Consequently U lies in the hull at height 16⁷ but not at height 16¹⁰, and U is outside the exact rational dictionary span. Any height-16 tensor test annihilating all dictionary pairs must have first row zero; the second row may be nonzero. The new argument therefore applies to a nontrivial family of tests not covered by the 4/10 hypothesis. This is an illustration of strictly enlarged hypotheses, not a counterexample to the old result.

## 7. Integration proposal

We propose an additive integration path: retain GLN's existing existential near-Kronecker theorem and downstream interfaces, add the explicitly quantified asymmetric endpoint and 10 witness, then adopt the certified finite arithmetic interfaces as appropriate. The independent registry receipt above allows maintainers to inspect exact targets and proof values without relying on our historic local build. The new cardinality-free tensor and arithmetic modules are ready for independent maintainer replay as an additive extension. The powered-kernel and rank-sensitive estimates warrant a separate full formalization pass before they replace those verified cutoffs. The new analytic proof has a small additional dependency surface: the powered Dirichlet kernel, its coefficient and tail bounds, and the parameter inequalities; the remaining contraction/rational lifting machinery is reused.

We welcome scrutiny of the exact finite theorem statements and the appropriate integration location. We make no claim that GLN's final RH statement becomes stronger merely because an internal finite-cutoff constant decreases.
