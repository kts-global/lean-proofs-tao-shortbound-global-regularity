# ECR statement checks

**What ECR is here.** The estate's evidence-compounding registry admits a result as CLOSING only after a *statement battery*: Lean rows printed by `GATE_BATTERY_S577/BatteryMeta.lean` and checked by `ecr_battery.check_battery`. The battery computes, by elaboration and never by text matching: the axiom closure; a **pin** of the statement to a reference declaration in a different module; **vacuity** (conclusion not defeq to a hypothesis, not `True`, no `False` hypothesis); and **mutants** built from the actual proof term (strengthenings that must fail, weakenings that must prove).

**What was run, and what was not.** The battery was run directly on the builder's node on all 36 theorems of this release (`evidence/ecr-battery.txt`) and judged by the estate's own `check_battery`. The 36-theorem run was direct; the two root theorems were additionally run as returned `DECLARATION_CHECK` jobs with ECR records (below). The ECR contract records its `dimensional` row as `UNDEFINED`.

## The registered ECR records and the returned jobs
The battery was also run as returned `DECLARATION_CHECK` jobs for the two roots (`core_global_of_shortBound`, `qualitative_of_shortBound`) and the ECR owner (`ecr_crystal.register`) admitted each as a CLOSING record: `ECR-CLAY-3-OpenObligations_Torus_Tao_core_global_of_shortBound-v1`, `ECR-CLAY-3-OpenObligations_Torus_Tao_qualitative_of_shortBound-v1`. The returned job results, stdout, receipts and the records are in `evidence/ecr/` (host and path names redacted). The other 34 theorems have no ECR record: their battery rows are in `evidence/ecr-battery.txt` (direct run).

## Result
- All 36 theorems: **accepted** (1 TARGET, 3 BRIDGE, 32 LEMMA).
- `core_global_of_shortBound` (TARGET): axioms `propext`, `Classical.choice`, `Quot.sound` only; pin `PINNED` to `OpenObligations.Torus.GlobalRegularityTorus` (module `OpenObligations.Torus.Core`; the theorem lives in `TaoShortBound.Tao_S547_filled`); vacuity: conclusion not defeq to the hypothesis, not `True`, no `False` hypothesis; mutants `S_drop_0` and `S_false` and `P_converse` fail, `W_extra`, `W_disj`, `P_contra` prove (all as expected).

## First run and the fix
The first run on the pre-release tree refused two supporting declarations (`shortBound_implies_qualitative`, `qualitative_implies_core_global`): the hypothesis `S_drop_0` proved, i.e. a hypothesis the proof does not use. They and the composite built on them were removed (`docs/SOURCE_CHANGES.md`) and the whole battery was rerun: 36 of 36 accepted. No failure is shipped with a disclaimer.

## Non-vacuity, proved in Lean (`TaoShortBound/ECR.lean`, checked on every build)
- `zero_mild`: the zero field with the zero solution is a mild solution for every exponent, viscosity and horizon (the solution class is not empty).
- `const_not_mild`: a constant nonzero field is not a mild solution for zero data (the class is not everything).
- `data_class_nontrivial`: there is a NONZERO initial datum satisfying every hypothesis of `GlobalRegularityTorus` (Sobolev in every `H^r`, divergence-free, real, mean zero), so the theorem is not about the zero solution alone.
- `shortBound_constrains_witness`: `ShortBound` forces `G 0 >= 0` for its witness, because its hypothesis class is non-empty; `ShortBound` is not vacuously true.
- `ECR-DEFEQ` (printed by the build): `ShortBound`, `Qualitative`, `GlobalRegularityTorus` and `True` are pairwise not definitionally equal.

## Mutation tests (`scripts/mutation-tests.sh`)
Removing the premise `ShortBound`, weakening the conclusion to `Qualitative`, and placing an unproved theorem in the axiom-assert list each make the build step fail; the unmutated statement elaborates.

## Mild versus classical: a disclosed limitation, not a proof
The results are about **mild** solutions in a local Fourier formulation. This package does NOT prove in Lean that mild and classical solutions agree under its hypotheses (the originating project's open obligation for that was removed and is not proved). The results are therefore stated, and must be read, as mild-solution theorems. Nothing here is claimed equivalent to Tao's statement about classical solutions; `docs/STATEMENT_CORRESPONDENCE.md` is the builder's analysis of the differences, not a proof.

## What ECR does not show
- It does **not** show `ShortBound` is true, provable or consistent. `ShortBound` is an open premise; the absence of a derivation of `False` is not evidence of consistency.
- The pin is to `GlobalRegularityTorus`, defined in this project's `Core` module. It ties the statement to the project's own reference definition, not to an independent external formal statement (for example the Formal Conjectures file this package partly derives from).
- Passing the battery does not show the formal definitions match the intended mathematics.
