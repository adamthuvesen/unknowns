#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
mkdir "$out/crown" "$out/four"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(crown.Petals four.Definitions four.Support four.Local four.Upper
         four.Table four.Columns four.Edge four.Four four.Sharp
         four.Tight four.Geometry four.Equality)
for name in "${modules[@]}"; do
  echo "Checking $name"
  path=${name//./\/}
  lean -DwarningAsError=true -o "$out/$path.olean" "$path.lean"
done
for name in "${modules[@]}"; do
  leanchecker -v "$name"
done
