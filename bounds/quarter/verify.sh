#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
mkdir "$out/crown" "$out/four" "$out/quarter"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(crown.Petals four.Definitions four.Support
         quarter.Reduction quarter.Frame quarter.Twelve quarter.Nine
         quarter.Gram quarter.Kernel quarter.Positive quarter.Check quarter.Counts quarter.Bound
         quarter.Chart quarter.Local quarter.Load quarter.Seven quarter.Eight
         quarter.Quarter quarter.Sharp)
for name in "${modules[@]}"; do
  echo "Checking $name"
  path=${name//./\/}
  lean -DwarningAsError=true -o "$out/$path.olean" "$path.lean"
done
for name in "${modules[@]}"; do
  leanchecker -v "$name"
done
