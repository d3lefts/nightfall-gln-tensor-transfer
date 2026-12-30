# Quantitative asymmetric tensor transference

NIGHTFALL Research, Devin J. Wright. Standalone registry preparation copy of
the [historical proof](https://github.com/d3lefts/d3lefts/tree/19cadc5380e08efff7ee4067b5b4483f09c13815/research/nightfall/external-methods/gln-20261229),
adapted from [GLN at immutable source commit](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).

## Results

A near-span condition at height H means precisely that every integer
coefficient vector bounded by H that annihilates the dictionary also
annihilates the target. Let m >= 2 bound both vector dimensions, dictionary
entry magnitudes, and the second dictionary size. A tensor-pairing coefficient
array bounded by m that annihilates all dictionary pairs also annihilates the
tensor product of targets when their near-span conditions hold at heights m^4
and m^10. No first-dictionary size bound is needed in this flattened endpoint.
The two matrix endpoints retain both dictionary bounds and use the actual
Kronecker product. In particular the original GLN symmetric witness 70 can
be replaced by 10; minimality of 10 is not asserted.

The actual GLN bounded-expansion tensor consumer also has explicit input cutoffs 4H/10H and 10H/10H; the output cutoff is H. This improves the quantitative consumer bound without establishing new downstream arithmetic conclusions.

The proof uses a sharpened central-binomial bound and Gaussian cosine estimate
in the adapted Fourier averaging argument. Consecutive rounded approximants
have integer differences within a small margin of the dictionary span.
Centering the differences (not absolute rounded vectors) gives the
integer-annihilator contraction needed for the asymmetric bound.
An Archimedean chaining argument and a rational-basis expansion over arbitrary
characteristic-zero fields complete tensor transference.

## Verification

The historical Lean 4.34.0 proof passed all seven independent kernel replays.
This preparation copy uses the registry-supported Lean 4.36.0 with canonical
Mathlib v4.36.0, exact commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run `scripts/verify.sh` in an environment with this toolchain, Mathlib cache,
and bubblewrap support. The independent Challenge imports only Mathlib and
states all five endpoints with their concrete definitions. The Solution
imports the actual proofs, never Challenge. Historical receipts are in
`receipts/`; they are not a claim that the new release build has passed.
The new release build and Comparator must succeed before submission.
The registry's intake is https://submit.palomar-registry.org/ and is not
authorized by mere completion of this preparation copy.

The original Fourier and matrix definitions are adapted from the Apache-2.0
GLN source, credited in source and metadata. This is a mathematical transfer
theorem, not a proof of the full GLN project, exponent optimality, or a
new arithmetic theorem. The independent registry and human reviews have
not occurred.

### Target release gate

The manually triggered workflow is capped at 60 minutes. It installs the
pinned toolchain, restores Mathlib's cache, builds the project, kernel-replays
all eight proof modules and the Solution entrypoint, and invokes the
toolchain's official Comparator with both bundled independent kernels. On a
warm runner the proof build should take minutes; cache recovery and the
independent kernels can dominate, so budget 15–45 minutes provisionally.
This workflow has not been dispatched. It never submits to Palomar.
