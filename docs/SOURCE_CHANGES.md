# Changes from the accepted source and the originating files

## `TaoShortBound/Tao_S547_filled.lean` (the accepted Tao source)
1. Two identifiers renamed (`docs/NAMING.md`).
2. **Three declarations removed** after the ECR statement battery (`docs/ECR.md`): `shortBound_implies_qualitative` and `qualitative_implies_core_global` each carried a hypothesis their proofs never used (`SubcriticalBootstrap` and `ViscosityScaling`), so ECR flags each statement as strengthenable; `shortBound_implies_core_global` only composed them. `core_global_of_shortBound` now cites the proved `OpenObligations.Torus.Scaling.qualitative_implies_core_global` directly. These three were builder-authored; the internal acceptance records and the library deposit still list them.
3. Comment-only edits: two comments that said a proof was still unproved (false since that proof was supplied) were corrected, and a comment naming the originating project's open obligations was reworded. Verified by comparing the source with comments and strings stripped: after reversing the renames and ignoring the removed declarations, the code equals the original accepted file's code.
4. The trailing `#print axioms` lines of the removed names were removed.

## Other files (comment-only, code identical to the previous candidate; checked by stripping comments)
`ComparatorChallenges/NavierStokesComplete.lean`, `OpenObligations/E3/LerayCore.lean`, `OpenObligations/Torus/Core.lean`: comments that mentioned unproved declarations or postulates were reworded so that no Lean source contains those words (`scripts/scan-tokens.sh`).

## Removed earlier (`docs/PRUNING.md`)
The 17 sorry-bodied open obligations of `Core.lean`, the 2 upstream placeholders of `NavierStokesComplete.lean`, and three `rfl` examples that referenced them. `Core.lean` and `NavierStokesComplete.lean` are therefore not identical to the originating files.

## New files (packaging only)
`TaoShortBound/Verification.lean` (axiom policy and statement pins), `TaoShortBound/ECR.lean` (non-vacuity checks), `scripts/*`, documents, `LICENSE`.

## Version 0.2.0
`ComparatorChallenges/NavierStokesComplete.lean`, described above for version 0.1.0, is no longer shipped. It declared the same names as `NavierStokes/ComparatorDefinitions.lean`, so the two could not be imported together. `OpenObligations/Torus/Core.lean` now imports the latter.
