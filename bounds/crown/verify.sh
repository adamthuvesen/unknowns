#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
mkdir "$out/crown"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(Petals Weak EraseStart Clusters Lower Profile ProfileList ProfileSum ProfileTotal Rare Locality Scale Combine CrownLimit FiniteBound Limit)
for name in "${modules[@]}"; do
  echo "Checking crown.$name"
  lean -DwarningAsError=true -o "$out/crown/$name.olean" "crown/$name.lean"
done
for name in "${modules[@]}"; do
  leanchecker -v "crown.$name"
done
