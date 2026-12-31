# Exact saturation and unconditional rounding depth

Devin J. Wright · NIGHTFALL Research · 2026-12-31 · AI-assisted mathematics and formalization.

Two complementary source-only packages for GLN maintainer review. The full archives include dependency pins, proof sources, manifests and replay instructions. Browsable files below are newly added modules (not a separate complete build).

- [Exact saturation and robust tensor transfer](saturation/UNIVERSAL_SATURATION.md). Six new Lean modules, 34 newly audited theorem endpoints; prior 55 endpoints included. All six new modules rebuilt in an isolated source directory using the previously verified dependency cache and independently kernel-replayed. The fixed-dimension entry-height exponent d−1 is optimal; the factor (d−1)! is not claimed optimal.
- [Unconditional certificate depth](depth/RESEARCH_NOTE.md). Seven new Lean modules, 24 newly audited theorem endpoints; all ten modules independently kernel-replayed. Uniform budget independent of target, dictionary size and price; one literal rounding round suffices above exact saturation. Dimension-only depth independent of both offer and test heights remains open in higher dimensions.

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Standard axioms only. Prior upstream GLN source pin 9924a353b78b2920c20fdf585ae0e302d6206451; actual upstream port to Lean 4.34.1 is not claimed. These are local verification receipts, not new independent registry acceptance or a priority determination. The original registry repository pin is unchanged. No claim of a stronger RH or Langlands theorem.

## Full reproducible archives

- [Saturation and tensor product ZIP](NIGHTFALL_GLN_Universal_Saturation_and_Tensor_Product_Lean.zip), SHA-256 `15bd889f3572dab64b357f7f70e1e903354d64ce6563d6295034f8eb3f5af3c0`.
- [Quantitative rounding depth ZIP](NIGHTFALL_GLN_Unconditional_Quantitative_Depth_20261231.zip), SHA-256 `c37a8957af3897372a251fc5509b4692dc53cbbdb011ec55828071642535f28c`.

The proofs build on classical Cramer's rule, annihilator duality and integer rounding. We invite review of the precise GLN specializations, not priority claims for those classical ingredients.
