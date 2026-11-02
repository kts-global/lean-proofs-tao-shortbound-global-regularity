#!/usr/bin/env bash
# Usage: check-results.sh <verification-output-file>
# Fails unless the Lean output of TaoShortBound/Verification.lean shows every axiom-policy check passed.
set -u
f="${1:-}"; [ -n "$f" ] && [ -f "$f" ] || { echo "usage: $0 <verification-output-file>"; exit 2; }
EXPECTED=58
ok=$(grep -c "AXIOM-POLICY OK" "$f" || true); bad=$(grep -c "AXIOM-POLICY FAILED" "$f" || true); err=$(grep -c "error" "$f" || true)
[ "$bad" -eq 0 ] || { echo "RESULT: FAIL ($bad axiom-policy failures)"; exit 1; }
[ "$ok" -eq "$EXPECTED" ] || { echo "RESULT: FAIL (expected $EXPECTED axiom-policy checks, saw $ok)"; exit 1; }
for r in core_global_of_shortBound shortBound_iff_allTimes viscosityScaling_holds; do
  grep "AXIOM-POLICY OK" "$f" | grep -q "OpenObligations.Torus.Tao.$r " || { echo "RESULT: FAIL (root result $r not checked)"; exit 1; }
done
grep -q "sorryAx" "$f" && { echo "RESULT: FAIL (sorryAx appears)"; exit 1; }
[ "$err" -eq 0 ] || { echo "RESULT: FAIL (lean reported errors)"; exit 1; }
echo "RESULT: PASS ($ok axiom-policy checks)"
