#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build CircularLawProof
lake env lean circular-law/CheckCircularProof.lean
