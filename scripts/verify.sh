#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1

JOBS="${VERIFY_JOBS:-4}"

python3 -B scripts/check.py --manifest
lake build -j "$JOBS" Solution
lake build -j "$JOBS" Challenge
./scripts/compare.sh
