#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Set REPORT_DIR to an unused location to save a transcript of each audit.
if [[ -n "${REPORT_DIR:-}" ]]; then
  mkdir -- "$REPORT_DIR"
fi

lake build
for check in CheckDefinition19 CheckExpanded CheckTheorem13 CheckPoisson CheckPartition CheckColumns CheckProject; do
  printf '\nRunning %s.lean\n' "$check"
  if [[ -n "${REPORT_DIR:-}" ]]; then
    lake env lean "$check.lean" 2>&1 | tee "$REPORT_DIR/$check.txt"
  else
    lake env lean "$check.lean"
  fi
done
