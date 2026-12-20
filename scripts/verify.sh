#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
python3 ../scripts/stage.py "$@"
lake exe cache get
lake build JSP036
lake env python3 ../scripts/check.py
lake env leanchecker --verbose Bridge Euler Local Recurrence LBridge Comparison Analytic Statement Transfer JSP036 OAI.NumberTheory.RankCircuits.LT.Coda
lake env lean -DwarningAsError=true ../audit/Check.lean
