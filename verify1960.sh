#!/usr/bin/env bash
set -euo pipefail

if grep -RInE \
  '(^|[^[:alnum:]_])(sorry|admit|unsafe|implemented_by)([^[:alnum:]_]|$)|^[[:space:]]*axiom([[:space:]]|$)' \
  StochToDet1960 StochToDet1960.lean Verify1960.lean; then
  echo "disallowed Lean source construct found" >&2
  exit 1
fi

# Each certificate checker needs roughly 2.5 GB on Lean 4.33.  Build them
# sequentially so a clean verification is safe on a 16 GB machine.
certificate_modules=(
  StochToDet1960.LPCoverage0_10
  StochToDet1960.LPCoverage10_20
  StochToDet1960.LPCoverage20_30
  StochToDet1960.LPCoverage30_40
  StochToDet1960.LPCoverage40_45
  StochToDet1960.LPCoverage45_47
  StochToDet1960.LPCoverage47_48
  StochToDet1960.LPCoverage48_49
  StochToDet1960.LPCoverage49_50
  StochToDet1960.LPCoverage50_51
  StochToDet1960.LPCoverage51_52
  StochToDet1960.LPCoverage52_53
  StochToDet1960.LPCoverage53_55
  StochToDet1960.LPCoverage55_60
  StochToDet1960.LPCoverage60_70
  StochToDet1960.LPCoverage70_80
  StochToDet1960.LPCoverage80_90
  StochToDet1960.LPCoverage90_100
  StochToDet1960.LPCoverage100_110
  StochToDet1960.LPCoverage110_120
  StochToDet1960.LPCoverage120_130
  StochToDet1960.LPCoverage130_140
  StochToDet1960.LPCoverage140_150
)

for module in "${certificate_modules[@]}"; do
  lake build --log-level=error "$module"
done

lake build --log-level=error +StochToDet1960
lake env lean Verify1960.lean
echo "Verification passed: exact LP replay, complete mass coverage, no sorry dependencies, and axiom report emitted."
