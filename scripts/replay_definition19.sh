#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Run after lake build. Replay just the new modules in the Lean kernel.
modules=()
for file in NHBandPoisson/Definition19*.lean; do
  module="${file%.lean}"
  modules+=("${module//\//.}")
done
lake env leanchecker --verbose "${modules[@]}" ExpandedDefinition19
printf 'Lean kernel replay exit 0\n'
