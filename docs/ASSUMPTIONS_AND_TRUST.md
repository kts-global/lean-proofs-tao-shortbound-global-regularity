# Assumptions and trust

## Mathematical premise
`core_global_of_shortBound` takes `ShortBound` as its only hypothesis; nothing here proves `ShortBound`. The viscosity-scaling and subcritical-bootstrap steps are proved in this package.

## Axioms and unproved declarations
- `TaoShortBound/Verification.lean` and `TaoShortBound/ECR.lean` check on every build that each of the 47 Tao declarations and each of the 11 ECR checks depends only on `propext`, `Classical.choice`, `Quot.sound`, and fail the build otherwise (`scripts/check-results.sh` requires all 58 `AXIOM-POLICY OK` lines).
- `scripts/scan-tokens.sh` fails if any Lean source (code or comment) contains the markers for an unproved declaration or a postulate (and `native_decide`, `unsafe`, `implemented_by`, `opaque`, `extern`, `csimp`).
- The verify script fails if the build log contains any unproved-declaration warning.
- `evidence/project-audit.txt` audits every project theorem (384) for its axiom closure and every project constant (544) for postulate, opaque, unsafe, partial, implemented_by and extern declarations.

## What the Lean kernel does not audit
The scripts, the pinned toolchain binaries and the operating system. Standard-axiom compliance does not remove the premise `ShortBound` and does not show that the formal definitions match the intended mathematics.

## Stale comments
Two comments in the accepted source that said a proof was still unproved were corrected (`docs/SOURCE_CHANGES.md`).
