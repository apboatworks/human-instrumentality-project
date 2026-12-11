#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
# Theorem declarations follow the one-name-per-line convention used in Audit.lean.
files=(HumanInstrumentalityProject.lean HumanInstrumentalityProject/*/*.lean)
if grep -nE '\b(s[o]rry|a[d]mit|axiom|unsafe|native_decide)\b' "${files[@]}" Audit.lean; then
  echo 'Unexpected declaration or proof escape' >&2
  exit 1
fi
diff -u <(awk '$1=="theorem" {print $2}' "${files[@]}" | sort) \
        <(awk '$1=="#print" && $2=="axioms" {print $3}' Audit.lean | sort)
report=$(lake env lean Audit.lean)
printf '%s\n' "$report"
expected=$(grep -c '^#print axioms ' Audit.lean)
passed=$(grep -c 'does not depend on any axioms$' <<<"$report")
test "$expected" -gt 0
test "$expected" -eq "$passed"
printf 'Checked %d declarations without axiom dependencies.\n' "$passed"
