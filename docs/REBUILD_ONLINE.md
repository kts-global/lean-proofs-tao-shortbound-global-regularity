# Online rebuild

Needs `elan` (it installs Lean 4.34.1 from `lean-toolchain`), `git` and network access to GitHub. Linux x86_64 is the only tested platform.

    ./scripts/verify-online.sh            # downloads the Mathlib cache (SKIP_CACHE=1 builds Mathlib from source: hours)
    ./scripts/mutation-tests.sh           # needs the build above

`verify-online.sh`: the token scan; `lake exe cache get` (unless `SKIP_CACHE=1`); `lake build TaoShortBound`; it fails if the build log has any unproved-declaration warning; it elaborates `TaoShortBound/Verification.lean` and `TaoShortBound/ECR.lean` and runs `scripts/check-results.sh`. It never runs `lake update`; the committed `lake-manifest.json` pins every dependency.
Expected: `RESULT: PASS (58 axiom-policy checks)` and `RESULT: PASS (4/4 mutation checks)`. The ECR file also prints `ECR-DEFEQ ShortBound=GlobalRegularityTorus:false ...` lines.
