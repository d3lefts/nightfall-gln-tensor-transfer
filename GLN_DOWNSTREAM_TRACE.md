# Actual GLN use of quantitative near-Kronecker transfer

The upstream source is pinned to commit
`9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0. We separately
downloaded the full 112 Lean files under the CostComplexityMeasures and
PlanarCrossing foundations subtrees and verified every Git blob hash.
The source ledger records six files on the exact dependency route.

## Direct consumer: bounded coefficient expansions

[TensorProduct.lean, lines 17–39](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/TensorProduct.lean#L17-L39)
proves near_kronecker with the explicit witness C=70.

[Expansion.lean, lines 78–82 and 141–166](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/Expansion.lean#L141-L166)
defines HasBoundedExpansion using membership in an approximate integer-annihilator
span with cutoff exp(H). Its kronecker lemma obtains C from near_kronecker at
line 149 and invokes the theorem at lines 161–163. The actual substitution is
m=exp(H), H≥1, with dimensions, dictionary sizes, and dictionary coefficients
bounded by exp(H). Output expansion has the original cutoff H, d+d term-count
parameter, sum of log-coefficient bounds, and tensor dictionary.

The source's proof witness 70 therefore requires input cutoffs exp(70H).
The new symmetric witness 10 requires only exp(10H), a factor exp(60H) smaller.
More strongly, the asymmetric theorem requires exp(4H) and exp(10H), factors
exp(66H) and exp(60H) smaller, respectively. The hypotheses weaken, not the
output conclusion. This is a finite-cutoff reduction, not a measured runtime
speedup or proof of the optimal exponent.

We independently formalized the *direct consumer*, adapting the precise original
HasBoundedExpansion and HasLogSizeLe definitions and proof construction under
Nightfall.GLN. Lean/BoundedExpansion.lean proves:

- Nightfall.GLN.HasBoundedExpansion.kronecker_asymmetric;
- Nightfall.GLN.HasBoundedExpansion.kronecker_10.

Both compiled under the prior pinned Lean 4.34.0 / Mathlib 4.34.0 environment
with only propext, Classical.choice, Quot.sound, and independent leanchecker
replay of BoundedExpansion returned exit 0 (see the logs). All original
coefficient/term/dictionary output controls are retained. This is a certified
standalone adaptation of the actual GLN lemma, not replay of the full upstream
project. No new assumptions in the theorem beyond those of the original
consumer.

## Why the improvement propagates, and what it does not establish

[ArrayFamilies.lean, lines 84–114](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/ArrayFamilies.lean#L84-L114)
uses HasBoundedExpansion.kronecker directly in Made.bilinear. It obtains C₀
at line 92, invokes both input witnesses at C₀ * H (line 103), then contracts
their tensor output (line 108 onward). Thus its proof can request 10H on
both input families instead of 70H; the asymmetric version requests 4H
and 10H. Here H is an auxiliary coefficient multiplying S.sz(ω), so the
actual exponent in the cutoff is 10H*S.sz(ω) or 4H*S.sz(ω), rather than
70H*S.sz(ω). No change to the other assumptions or selected auxiliary H
is needed by this substitution.

Made.tens and Made.mul call Made.bilinear (lines 116–132). Built.tens and
Built.mul in
[AuxiliaryRegisters.lean, lines 98–114](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/AuxiliaryRegisters.lean#L98-L114)
use these results; HasComplexityLe.tens and HasComplexityLe.mul in
[FixedParameterComplexity.lean, lines 77–101](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/FixedParameterComplexity.lean#L77-L101)
then invoke Built.tens and Built.mul. This is an actual route into the
composition and tensor calculus, not an analogy.

However Made (ArrayFamilies.lean 30–32) asks for all real cutoff coefficients
C, and Built and HasComplexityLe are asymptotic. Hence lowering a finite
internal constant does not, by itself, sharpen their qualitative conclusions
or any final analytic/arithmetic invariant. We have not proved a stronger
RH or Langlands statement. The direct finite bounded-expansion theorem is
the genuine new quantitative corollary. The later outer theorem dependency
trace is source-verified, not independently kernel-rebuilt in upstream GLN.

Original source and construction credits belong to constantterm/gln.
The stronger transfer and the explicit asymmetric and symmetric consumer
bounds are NIGHTFALL's contribution.
