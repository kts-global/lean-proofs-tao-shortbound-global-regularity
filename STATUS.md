# Status

Release candidate for tag v0.1.0. Not independently reviewed or independently reproduced: every check named here was run by the package builder on one Linux x86_64 node, before this tree was frozen.

## Established (builder-run, Lean 4.34.1, Mathlib `d13f23b7...`)
- The project builds from source: 8,959 jobs, no errors, **0 unproved-declaration warnings**.
- All 47 declarations of the Tao file (36 theorems, 11 definitions) and the 11 ECR checks depend only on `propext`, `Classical.choice`, `Quot.sound`: `RESULT: PASS (58 axiom-policy checks)`.
- Whole-project audit (`evidence/project-audit.txt`): 544 project constants (384 theorems); the union of axioms over every project theorem is the three standard ones; no postulate, opaque, unsafe, partial, implemented_by or extern declaration.
- `scripts/scan-tokens.sh`: 0 hits in 35 Lean files (code and comments).
- ECR statement battery: all 36 theorems accepted (`docs/ECR.md`, `evidence/ecr-battery.txt`).
- Mutation tests 4/4 (`scripts/mutation-tests.sh`).
- Non-vacuity proved in Lean (`TaoShortBound/ECR.lean`).

## Not established by this file
- Results of the fresh-HOME online run, the offline rebuild, the archive-profile byte comparison and the (cache-assisted) GitHub Actions run, the premise-necessity analysis and the bounded attempt to prove the conclusion without `ShortBound` are recorded in the release notes and the release evidence asset, not in this frozen tree.
- Independent review or reproduction; other platforms; that the formal definitions match Tao's classical statement; `ShortBound`; Fefferman (A)/(B); the converse; mild-equals-classical.
