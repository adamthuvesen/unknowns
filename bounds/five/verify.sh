#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
mkdir "$out/crown" "$out/four" "$out/five"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(crown.Petals four.Definitions four.Support four.Local
         five.Moment five.Definitions five.Support five.Local five.Table
         five.Columns five.Upper five.Edge five.Five)
for name in "${modules[@]}"; do
  echo "Checking $name"
  path=${name//./\/}
  lean -DwarningAsError=true -o "$out/$path.olean" "$path.lean"
done
for name in "${modules[@]}"; do
  leanchecker -v "$name"
done
