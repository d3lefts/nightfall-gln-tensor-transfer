# Finite arithmetic tensor recovery with separated budgets

This is an extension of the **actual** GLN coefficient product-formula
lemma, not a claimed improvement to its ultimate RH or Langlands statements.
Source pin: constantterm/gln, commit
`9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0.
The direct source is
[ProductFormula.lean, 21–59](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/ProductFormula.lean#L21-L59),
Git blob `1d091273db3d748d1fe5f3efd53878add2389b0f`,
SHA-256 `702c43da1f532d4e5890b10e4299bce23a97bf8922304bdd227bfb605db89791`.
It consumes bounded expansions, then its result is used by Built.each
and the global product-formula complexity comparison.

## Main finite estimate

Keep four log budgets distinct at each place p: t_p,t'_p count expansion
summands, s_p,s'_p bound each integer dictionary. A_p and B_p are the
available input log cutoff heights. This separates dictionary cardinality
from expansion summand count, which GLN's existing d parameter couples.

Assume the original product inequality holds on the coefficient subring O
for nonzero elements, all input tensor dimensions and dictionary entries
are bounded by exp(H), and the output ambient coordinate count is at
most exp(c). Assume the original locally bounded coefficient expansion
conditions, with these newly separate budgets. For H≥1 it suffices that

- 4H≤A_p and 10H≤B_p for each p;
- s_p≤H and s'_p≤H; **no condition t_p≤H or t'_p≤H**;
- κ≥0, N is monotone in cost, and the desired coefficient of T⊗T' is in O;
- the strict summed arithmetic margin is
  Σ_p [x_p+y_p−X+κ(H+c+t_p+t'_p)] < 0.

Then an integer dictionary F at combined cost at most X+e annihilator-determines
the coefficient of exponent e in T⊗T', for all integer test matrices of
height ≤exp(H), with
`|F| ≤ Σ_p exp(t_p+t'_p) exp(s_p+s'_p)`.
The dictionary entries are actual Kronecker pairs from the tensor cost
predicate. The condition is the finite product formula: if a bounded
integer test annihilates the retained dictionary yet has nonzero pairing
with the coefficient, its product of absolute values would have log <0,
contradicting the assumption on O.

The core new endpoints are
`Nightfall.GLN.HasSplitExpansion.kronecker`,
`Nightfall.GLN.HasSplitExpansion.product_formula`,
and `Nightfall.GLN.split_tensor_product_formula`.
They retain the new asymmetric tensor budget 4/10 all the way through
arithmetic coefficient recovery. `ArithmeticRecovery.lean` and
`ArithmeticTensor.lean` also prove the unequal-per-place one-budget
versions, including `tensor_product_formula`.

For a nonempty finite P and κ>0, at fixed desired cost X, the explicit
feasible heights satisfy
$$
 \max(1,\log D_1,\log D_2,\log M_1,\log M_2,
       \max_p s_p,\max_p s'_p)\le H
 \le \min_p(A_p/4,B_p/10),
 \quad H < (X-\overline{x+y})/κ-c-\overline{t+t'}.
$$
Here D_i are the actual flattened dimensions, M_i≥1 are actual
dictionary-entry bounds, and bars denote means over places. The last
bound is strict; the upper supremum is not always attained. If all
A_p=B_p=B and the arithmetic margin and local dimensions allow it, H=B/10
is certified in place of B/70 from the original GLN proof's witness,
a sevenfold improvement **in log test height**, not a sevenfold runtime
speedup. The term-count/dictionary separation can also improve the domain
of admissible H and the arithmetic margin when t and s differ. It
does not assert that 70 is optimal or that the improvement is sharp.

## Strict applicability: exact integral witnesses

Take m=16, first dictionary vectors f_i=e_i−m e_{i+1} (i=1,...,n−1),
target T=e_n, second dictionary {e_1} in dimension 2, U=e_1.
The primitive first annihilator vector is
(m^{n−1},...,m,1), and all integer annihilators are integer multiples of it.
For n=7, its height is m^6: the m^4 condition holds, while both m^10
and m^70 fail. The new asymmetric theorem therefore applies strictly
beyond even the symmetric 10 condition. For n=16, height is m^15:
both m^4 and m^10 hold, but m^70 fails. In both examples,
every bounded output annihilator has zero first column (by the same
recurrence), while its second column can be nonzero. Thus the
output test family is nonempty and nontrivial, and the output target
still lies outside the exact tensor dictionary span. These are
ordinary integer matrices, not probabilistic controls or a claim
that the old theorem is false. See check_arithmetic_cutoffs.py.

As a one-place arithmetic specialization choose K=Q, O=Z, usual
absolute value, degree-zero polynomials with the matrices T and U as
coefficients, and constant-cost dictionaries enabled at nonnegative
cost. The local summand log budget is zero; first dictionary log size
log(n−1)≤log 16; second log size zero. For H=log 16 and c=log(2n),
any X>H+c satisfies the product margin with x=y=0 and κ=1.
This gives explicit arithmetic witnesses inside the new theorem's
domain and outside the old proof's 70-height hypotheses.

## Verification scope

All three new source modules were compiled in the historical pinned Lean
4.34.0 and Mathlib 4.34.0 environment; the named endpoints report only
propext, Classical.choice and Quot.sound. Independent leanchecker replay of ArithmeticRecovery, ArithmeticTensor,
and SplitArithmetic succeeded with exit 0 for all three. See KernelArithmetic.log. Source-level correspondence with the original
GLN coefficient product formula is direct. The split theorem is a new
local finite estimate, not an assertion that GLN's later Made, Built, or
HasComplexityLe asymptotic statements change. No global priority or
Palomar acceptance claim is made. These new theorems are kept separate
from the five endpoints currently under the Lean 4.36 registry preflight.
