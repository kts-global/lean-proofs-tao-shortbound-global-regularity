#!/usr/bin/env bash
# Fails if any Lean source (code OR comment) contains an unproved-declaration marker or a postulate keyword.
set -u
cd "$(dirname "$0")/.."
hits="$(grep -rnwE '(sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque|extern|csimp)' --include='*.lean' . 2>/dev/null | grep -v '^\./\.lake/' || true)"
if [ -n "$hits" ]; then echo "$hits" | head -20; echo "RESULT: FAIL (token scan found $(echo "$hits" | wc -l) hit(s) in Lean sources)"; exit 1; fi
echo "RESULT: PASS (token scan: 0 hits in $(find . -name '*.lean' -not -path './.lake/*' | wc -l) Lean files)"
