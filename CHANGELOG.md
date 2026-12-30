# Changelog

## 0.2.0
- Adds the equivalence of the encoded Statement (B) with `ShortBound`, the converse direction, and their import closure. Statements in `docs/STATEMENTS_V2.md`. `OpenObligations/**` and the Tao file are unchanged.

## 0.1.0
- The README opens with the conditional / mild-solutions statement; the author is credited as Tim Jacobs (KTS Global) in CITATION.cff, README and docs/PROVENANCE.md (operator-supplied attribution). No Lean source changed.
- Repository name and title follow the community naming convention (`lean-proofs-<proof-name>`; title "Lean 4 - Proof - Tao ShortBound to Global Regularity" as GitHub description, README H1 and CITATION title). No Lean source changed since the previous candidate.
- The evidence asset was rebuilt from redacted receipts and every asset is leak-scanned before upload.
- Release candidate rc4 content: cache-assisted CI labelled as such; `docs/PROVENANCE_DIFF.md`; ECR records and returned-job evidence in `evidence/ecr/`. No Lean source changed since the previous candidate.
- First public release of the Tao short-bound implication package.
- Apache-2.0 `LICENSE`; `NOTICE` for the one derived file.
- `core_global_of_shortBound` and `qualitative_of_shortBound` (formerly `..._unconditional`, `docs/NAMING.md`).
- Three declarations of the accepted source were removed after the ECR statement battery flagged redundant premises (`docs/SOURCE_CHANGES.md`); `core_global_of_shortBound` cites the proved scaling theorem directly.
- The 19 unproved declarations of the originating files were removed (`docs/PRUNING.md`); comment-only corrections; `scripts/scan-tokens.sh` and `scripts/verify-online.sh` fail on any such token.
- `TaoShortBound/ECR.lean` (non-vacuity in Lean), `scripts/mutation-tests.sh`, `docs/ECR.md`.
