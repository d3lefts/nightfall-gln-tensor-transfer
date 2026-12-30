Supplemental expression alignment audit, independent of official Comparator.
Compile Challenge and Solution with their pinned dependencies. Copy each
Canon*.lean.txt to a temporary .lean file in the project directory, then run
each separately with 'lake env lean' to produce canonical expression output.
The scripts normalize universe parameter names by declaration order and
binder names by alpha-normalization, and remove metadata. Compare stdout
byte-for-byte. This version's Lean 4.34.0 audit had equal SHA-256 digests.
No combined import environment or statement axioms are used in this audit.
The text extension avoids introducing audit utilities into the Lean source
module graph. The proof itself remains in the Solution modules.
