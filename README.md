# Lean 4 - Proof - Tao ShortBound and Statement (B) equivalence

## New in 0.2.0: Tao's periodic equivalence proved in both directions
`Jacobs.Geometry.Classical.statementB_iff_shortBound : Clay.NavierStokes.StatementB <-> OpenObligations.Torus.Tao.ShortBound`

Fefferman's periodic Statement (B), in this package's Lean encoding, holds exactly when the `ShortBound` of this formalization holds. **Both sides remain open.** Nothing here proves global regularity, Statement (A), Statement (B) or Tao's bound.

- Statements: `docs/STATEMENTS_V2.md`. Axiom check: `AuditV2.lean`.
- The import closure also contains restricted-data results for (A) and (B).
- Not externally peer reviewed. The fidelity of the encodings to the published prose has not been checked by an independent specialist.

The sections below describe version 0.1.0 (the one-directional mild-solution package). Where they say the converse and (B) are not addressed, version 0.2.0 above extends that.

---

# Lean 4 - Proof - Tao ShortBound to Global Regularity

**Conditional result, mild solutions only.** This package proves the implication `ShortBound -> GlobalRegularityTorus` (`OpenObligations.Torus.Tao.core_global_of_shortBound`) in Lean 4 (v4.34.1), for a *local, Fourier-side mild-solution formalization* of the periodic Navier-Stokes system. `ShortBound` (the short-time a-priori bound of T. Tao, arXiv:0710.1604) is an **open premise** that is **not** proved here; this is not a proof of global regularity, and it says nothing about classical solutions.

[![verify (cache-assisted)](https://github.com/kts-global/lean-proofs-tao-shortbound-global-regularity/actions/workflows/verify.yml/badge.svg)](https://github.com/kts-global/lean-proofs-tao-shortbound-global-regularity/actions/workflows/verify.yml) **CI is cache-assisted**: it downloads the Mathlib proof cache and builds this project against it. The from-source claim rests on the builder's offline rebuild (`docs/REBUILD_OFFLINE.md`).

Prior history: the Clay C/D package of the same owner is at https://github.com/kts-global/lean-proofs-public (release `r2-r3-v1`; this repository does not modify it).

A Lean 4 (v4.34.1) formalization of Tao's short-bound implication for periodic Navier-Stokes (title: Lean 4 - Proof - Tao ShortBound to Global Regularity): the implication

    ShortBound  ->  GlobalRegularityTorus          (OpenObligations.Torus.Tao.core_global_of_shortBound)

for a *local, Fourier-side mild-solution formalization* of the periodic Navier-Stokes system. `ShortBound` formalizes the short-time a-priori bound of T. Tao,
*A quantitative formulation of the global regularity problem for the periodic Navier-Stokes equation* (arXiv:0710.1604). **`ShortBound` is an open premise of the theorem: this is a conditional result.**

## What this is NOT
- It is **not** a proof of `ShortBound`, nor of global regularity or blow-up for Navier-Stokes.
- It is **not** Fefferman's statement (A) or (B).
- It is **not** the converse direction of Tao's equivalence, nor the whole equivalence.
- It is about **mild solutions** (Duhamel formulation, coefficientwise, in a Sobolev class), **not classical solutions**. This package does not prove in Lean that the two notions agree; treat every statement here as a mild-solution theorem (`docs/ECR.md`, `docs/STATEMENT_CORRESPONDENCE.md`).
- Passing the checks listed below does not show that `ShortBound` is true or consistent.

## Who wrote the proofs
The proofs in `TaoShortBound/Tao_S547_filled.lean` are recorded in the builder's internal acceptance records as **builder-authored**; they were not synthesized by the CHAOS system. The checks below (acceptance, ECR battery) were run by the package builder.

## Rebuild
| Profile | How | Needs |
|---|---|---|
| Online | `./scripts/verify-online.sh` | `elan`, `git`, network access to GitHub |
| Offline | the separate offline release asset, `docs/REBUILD_OFFLINE.md` | Linux x86_64, bash, git, zstd, GNU tar |

Both run the token scan, a Lean build of this project's sources, then `TaoShortBound/Verification.lean` and `TaoShortBound/ECR.lean`, and fail unless **every** declaration of the Tao file (47: 36 theorems, 11 definitions) and the 11 ECR checks depend only on `propext`, `Classical.choice`, `Quot.sound` (expected `RESULT: PASS (58 axiom-policy checks)`). `./scripts/mutation-tests.sh` checks that dropping the premise, weakening the conclusion, or listing an unproved theorem each make the build step fail. Tested platform: Linux x86_64 only (`docs/PLATFORM_SUPPORT.md`).

## Layout
- `TaoShortBound/Tao_S547_filled.lean` - the Tao source, derived from the accepted file (`docs/SOURCE_CHANGES.md`).
- `TaoShortBound/Verification.lean`, `TaoShortBound/ECR.lean` - packaging: axiom policy, statement pins, non-vacuity checks. No accepted statement or proof is changed by them.
- `OpenObligations/**` (29 modules) and `ComparatorChallenges/NavierStokesComplete.lean` - the exact import closure; it contains no unproved declaration (`docs/PRUNING.md`).
- `results.json`, `docs/`, `evidence/`, `scripts/`, `RELEASE_MANIFEST.json`.

Start with `STATUS.md`, `docs/STATEMENTS.md`, `docs/ECR.md`, `docs/PROVENANCE_DIFF.md` and `docs/KNOWN_LIMITATIONS.md`.

## Licence
Apache License 2.0 (`LICENSE`), unmodified. `ComparatorChallenges/NavierStokesComplete.lean` is a modified copy of a Formal Conjectures file and keeps its own Apache-2.0 header and attribution (`NOTICE`, `third_party/formal-conjectures/`). Dependencies (Mathlib, Lean, ...) are fetched from their own repositories under their own licences.

## Attribution
Package author: Tim Jacobs (KTS Global). This is operator-supplied attribution (recorded 2026-11-02); see `docs/PROVENANCE.md` for what it does and does not cover. The publishing organisation is `kts-global`.
