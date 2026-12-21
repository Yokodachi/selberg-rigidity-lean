#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for source in SelbergRigidity DirichletShiftFamily DirichletShiftAnalysis SelbergClass \
              DirichletSelbergFE DirichletSelbergEuler DirichletRight SelbergGammaBounds \
              DirichletGrowth SelbergUnconditional SelbergPositiveEuler \
              SelbergPositive SelbergPositiveRigidity; do
  lake env lean -DwarningAsError=true "$source.lean"
done
lake env lean -DwarningAsError=true tools/Audit.lean
