# v0.1.0

Package author: Tim Jacobs (KTS Global; operator-supplied attribution).

An earlier pre-release of this package was published at a different repository name and withdrawn (made private) after its evidence asset was found to contain local file paths. This release replaces it; every asset was leak-scanned before upload, and the evidence asset was rebuilt from redacted receipts.

A Lean 4.34.1 proof of the **conditional** implication `ShortBound -> GlobalRegularityTorus` (`core_global_of_shortBound`) for a local, Fourier-side **mild-solution** formalization of periodic Navier-Stokes, following T. Tao (arXiv:0710.1604).

- `ShortBound` is an **open premise**. This release is not a proof of it, not Fefferman (A) or (B), not Tao's converse, and not a statement about classical solutions.
- Proofs are recorded as builder-authored, not synthesized by CHAOS.
- Pre-release: not independently reviewed or reproduced. Builder-run checks are in `STATUS.md` and the release evidence asset; GitHub CI is cache-assisted (it downloads the Mathlib proof cache); CI results are added below when the run completes.
- Apache-2.0.

Assets: source archive, offline Linux x86_64 asset, release evidence archive, `SHA256SUMS`.
