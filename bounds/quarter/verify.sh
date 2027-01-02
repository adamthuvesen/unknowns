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
         quarter.Chart quarter.Local quarter.Load)
build() {
  echo "Checking $1"
  path=${1//./\/}
  lean -DwarningAsError=true -o "$out/$path.olean" "$path.lean"
}
for name in "${modules[@]}"; do
  build "$name"
done

# Seven and Eight depend on Load. Sharp needs only Petals. Replay each
# expensive proof independently while the fourth lane checks the prefix.
check() {
  build "$1"
  leanchecker -v "$1"
}
check quarter.Seven & seven=$!
check quarter.Eight & eight=$!
check quarter.Sharp & sharp=$!
for name in "${modules[@]}"; do
  leanchecker -v "$name"
done
wait "$seven"
wait "$eight"
wait "$sharp"
check quarter.Quarter
