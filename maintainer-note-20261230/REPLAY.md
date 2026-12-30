# Additive GLN note companion
NIGHTFALL Research, 30 December 2026. This package extends the public source at
https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597 .
It is a private review copy, not a new Palomar registration.

## Reproduce
In a fresh checkout of the pinned repository, obtain Lean 4.36.0 and the exact
Mathlib dependencies from its existing lake-manifest.json. Build the original
project following its README. Copy the three new .lean modules into that
checkout. Use the existing Lake environment, with original compiled modules
on LEAN_PATH, to compile the new modules in the following order (use a writable
new directory for output, also on LEAN_PATH):
  lean -o DirichletParameters.olean DirichletParameters.lean
  lean -o Compression.olean Compression.lean
  lean -o CardinalityFreeArithmetic.olean CardinalityFreeArithmetic.lean
With the pinned Lean executable on PATH and those modules on LEAN_PATH:
  leanchecker DirichletParameters
  leanchecker Compression
  leanchecker CardinalityFreeArithmetic
The included logs record the actual independent checker exits. The original
eleven source modules were rebuilt locally from the exact pinned Git blobs.
The three new modules are not the old Palomar submission: no new registry
verification has been requested, and no human editorial acceptance is claimed.
No new full 4/7 tensor theorem is present in Lean; the scalar inequality is
checked, the analytic proof is in the note.
