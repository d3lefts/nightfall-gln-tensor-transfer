# Native GLN spectral valuation: verified proof substitution

NIGHTFALL Research, Devin J. Wright (AI-assisted research and formalization), 2026-12-31.

This companion documents the exact **successful native Lean 4.34.1 import-cone experiment**, a follow-up to [GLN issue #198](https://github.com/constantterm/gln/issues/198). It is distinct from the previously submitted tensor transference and pricing theorems.

## Mathematical changes
One shared modular-lattice/valuation staircase construction, with a native adapter for GLN's original complete metric lattice and indicator operations, replaces the bodies of `part_inf_torsion`, `restrict_part_pow`, and `val_digitPart` in the actual `GaussianModel/AbcAndZeta/ModuloPrime/SpectralMeasure/Defs.lean`. Two strict generalizations are added:
* `restrict_part_truncated`: the simultaneous restriction law holds for every j+k≤n, rather than only the full-depth case j+k=n.
* `val_digitPart_any`: arbitrary (not necessarily nested) measurable windows U satisfy val(digitPart n U) = Σ_{i<n} measure.real(⋂_{j≤i} U_j). The prefix intersections encode exactly the cumulative loss.

The exact new Lean statements are in [receipts/new-endpoints.log](receipts/new-endpoints.log). [Patch files](patch/) are identical to the tested private run; the original Defs file is modified as documented, original Laws and Vector are not modified. The original GLN source and definitions are credited to GLN's authors at the pinned commit, and the original Apache-2.0 license is included. The new proof code is offered for GLN integration under the corresponding license.

## Verification (pinned environment)
* GLN: `9924a353b78b2920c20fdf585ae0e302d6206451`.
* Lean: 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`).
* Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
* Successful separate baseline and patched builds targeted the same native Vector import cone (129 original project source modules, 9052 and 9054 Lake jobs respectively).
* Independent `leanchecker` exit statuses were zero for native Defs, Laws and Vector in both variants, and the two new shared modules in the patched variant.
* The six original fully printed endpoint types and axiom sets matched byte-for-byte; both added endpoints passed axiom auditing, standard axioms only (propext, Classical.choice, Quot.sound).
* The two original CI artifact ZIPs in `receipts/` match their exact SHA-256 upload digests. The copied CI workflow is a YAML reference, not an activated workflow in this repository. Logs are receipts of the selected cone, not a replay of the entire GLN project. Successful private CI run 52978635727, baseline job 164032027411, patched 164032027837, comparator 164045705182; head 7ecbceb29a70704e90a41fcc205a6de2fc65f2e1. That private run is not publicly accessible; the original artifacts are included to make review independent of access.

## Reproduction
Install the exact toolchain using elan and have a local Git checkout of constantterm/gln containing the pinned commit. From this directory:
```sh
python3 hydrate-source.py /path/to/gln
bash run-native.sh baseline /absolute/new-baseline-directory
bash run-native.sh patched /absolute/new-patched-directory
python3 compare-receipts.py /absolute/new-baseline-directory /absolute/new-patched-directory
```
The materializer selects and verifies every public source blob by both SHA-256 and Git blob identity; it does not modify upstream. The two exact run scripts, Lake manifests/configurations, audits, source pins and patch are reproduced from the successful private commit. For a quick receipt-only comparison:
```sh
cd receipts
sha256sum -c artifact-SHA256SUMS
unzip -q native-baseline.zip -d baseline
unzip -q native-patched.zip -d patched
python3 ../compare-receipts.py baseline/work patched/work
```
The file `native-defs.diff` shows the exact modifications to original Defs for review; `patch/` also includes both helper modules. For eventual upstream integration, the helper module placement/library registration should follow the maintainers' conventions. No full-repository upstream build, global proof compression, novelty, RH or Langlands strengthening is asserted. The verified patch actually grows this selected source cone; the value here is a shared proof mechanism with strictly stronger native statements. A more compact experimental candidate is not included because its native replay is unfinished.
