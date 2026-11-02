# Known limitations

1. `ShortBound` is an open premise. This is a conditional implication; it is not evidence that `ShortBound` holds or is consistent.
2. The statements are about **mild** solutions in a local Fourier formulation. There is no Lean proof here that mild and classical solutions agree; fidelity to Tao's classical-solution statement is not established (`docs/STATEMENT_CORRESPONDENCE.md` is the builder's analysis, not a proof).
3. Only one direction of Tao's equivalence is formalized; the global-in-time bound and the compactness argument are not.
4. No link to Fefferman (A)/(B). The ECR pin ties the main result to this project's own `GlobalRegularityTorus`, not to an independent external formal statement (for example the Formal Conjectures file this package partly derives from).
5. Not independently reviewed or reproduced. All builder runs were on one Linux x86_64 node. GitHub CI is **cache-assisted** (it downloads the Mathlib proof cache); it does not rebuild Mathlib from source. Its result is in the release notes.
6. ECR registry records exist for the two root theorems only (returned jobs); the other 34 theorems were checked by the direct battery run (`docs/ECR.md`).
7. The proofs are recorded as builder-authored, not synthesized by the CHAOS system; internal acceptance records predate the two renames and the removal of three declarations (`docs/NAMING.md`, `docs/SOURCE_CHANGES.md`).
8. `Core.lean` and `NavierStokesComplete.lean` are not identical to the originating files (`docs/PRUNING.md`).
9. The compiler is a prebuilt official binary (offline profile); no compiler-from-source rebuild. The CI workflow installs elan with its public installer script (unpinned); the Lean version is pinned by `lean-toolchain` and Mathlib by `lake-manifest.json`.
10. Linux x86_64 only: Windows, macOS and aarch64 are untested.
