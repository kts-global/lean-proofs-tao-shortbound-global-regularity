# Provenance and authorship

## Attribution (operator-supplied)
On 2026-11-02 the operator supplied this attribution: **Tim Jacobs (KTS Global)** is the author of this package's KTS Global statements, packaging and corrections. No package record names a person; this line records the operator's statement and nothing in the files independently supports it.

It does **not** change the recorded authorship of the proofs: the records list the proof bodies as builder-authored (`builder_authored_proof_S547_module_receipt`) and `core_global_of_shortBound` as builder-modified, and name no person for either, so none is named here. The publishing organisation is `kts-global`. No ORCID, DOI or affiliation beyond "KTS Global" (operator-supplied) is claimed.

## The Tao source
- Origin: the estate file `CLAY_NS_PACKAGE_S480/Final/Tao_S547_filled.lean` (34,200 bytes; 50 declarations: 39 theorems and 11 definitions). This release's `TaoShortBound/Tao_S547_filled.lean` differs by the changes in `docs/SOURCE_CHANGES.md` (two renames, three declarations removed, comment corrections); its remaining code equals the original's code, checked by comparison with comments and strings stripped.
- Internal records (not distributed): the library deposit holds 37 theorem declarations (module `ChaosVerified.NSLibrary.Tao_S547_filled`, 2026-10-22T19:24:10Z, Lean 4.34.1); 39 theorems have accepted-result records (verdict `ACCEPTED_STANDARD_AXIOMS`, kernel outcome `KERNEL_CHECK_RC0_RECONCILED`). Of this release's 36 theorems, 34 are in the deposit and 2 (`hsNormSq_nonneg'`, `modeSq_pos'`) are accepted but not deposited. The three removed theorems were among the 37 deposited. The two renamed declarations appear under their former names (`docs/NAMING.md`).
- **Authorship:** the records name the proof tactic tag `builder_authored_proof_S547_module_receipt`: the proofs are recorded as **builder-authored**, not as autonomous synthesis by the CHAOS system. Individual authorship of the imported `OpenObligations` modules was not recovered by the packager.

## Builder modification of the main result
`core_global_of_shortBound` is **builder-modified**: its proof body was changed by the package builder (not by CHAOS) from the accepted `shortBound_implies_core_global_unconditional`, and three builder-authored theorems were removed after the ECR statement battery flagged unused hypotheses. The exact diff, with the ECR rows that triggered each removal, is `docs/PROVENANCE_DIFF.md`.

## Other closure files
- `OpenObligations/**` (29 modules): first-party to the KTS Global project, copied from the project tree in which the accepted deposit was checked (comment edits only, `docs/SOURCE_CHANGES.md`; unproved declarations removed, `docs/PRUNING.md`).
- `ComparatorChallenges/NavierStokesComplete.lean`: modified copy of a Formal Conjectures file (Apache-2.0; commit named in the file and in `NOTICE`).

## Packaging additions
`TaoShortBound.lean`, `TaoShortBound/Verification.lean`, `TaoShortBound/ECR.lean`, `lakefile.toml`, `lake-manifest.json` (the originating project's resolved manifest minus the two root-only requirements this package does not use), `lean-toolchain`, `LICENSE`, documents, scripts, evidence. Internal `Sxxx` tags in comments are internal session labels with no meaning outside the originating project.

## Version 0.2.0
`ComparatorChallenges/NavierStokesComplete.lean`, described above for version 0.1.0, is no longer shipped. It declared the same names as `NavierStokes/ComparatorDefinitions.lean`, so the two could not be imported together. `OpenObligations/Torus/Core.lean` now imports the latter.
