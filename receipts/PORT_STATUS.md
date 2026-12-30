Historical Lean 4.34.0: 11 substantive proof modules compiled and kernel replayed
(7 transfer modules, bounded-expansion consumer, 3 finite arithmetic modules).
Expanded module-system preparation copy: Challenge, all 11 substantive modules
and Solution compiled on Lean 4.34.0. All eleven solution endpoints report only
the standard three axioms. Separate-process canonical expression-tree audit
shows exact byte equality of all 11 theorem types, 11 definition types and
11 definition values after binder/universe normalization and metadata removal.
This is a supplemental local alignment check, not the official Comparator.
The previous five-endpoint target 4.36.0 run #2 passed clean build and all
9 module replays, but Comparator failed on the field endpoint due to actual
Challenge binder differences (omitted CharZero and different Hull argument order).
Both differences are now corrected. Expanded 11-endpoint v4.36.0 build and
official Comparator remain pending, to be dispatched only by the root agent.
Strict applicability witnesses were independently re-executed.
No registration, global priority, RH or other qualitative arithmetic claim.

Expanded run #3: clean target Lean 4.36.0 build passed (5749 jobs), all
12 explicit kernel checks passed, all 11 endpoint axioms are the allowed
standard three. Comparator got past all theorem types then rejected Hull's
definition constant: the section's automatically allocated universe parameter
names differed. Direct observation in local Lean 4.34.0: Challenge Hull had
[u_4,u_5] while Solution Hull had [u_1,u_3]; three matrix definitions
had [u_4,u_5] or [u_4,u_5,u_6] instead of [u_1,u_2] or [u_1,u_2,u_3].
Challenge alone now defines Hull with explicit matching universes and isolates
the vector section; no theorem, proof, or definition body changed. The
separate-process 33-record type/body comparison preserving actual ordered
universe names now matches byte-for-byte on 4.34.0, SHA-256
cdcd5d4891c2b1ced9804df6ec43e7a03159e5f810a2e0e225a43769ec3001fa.
The revised target CI additionally performs this stricter comparison before
the unchanged official Comparator. No successful official run yet.
