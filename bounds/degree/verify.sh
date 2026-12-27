#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
mkdir "$out/hexagon" "$out/degree"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
build() {
  echo "Checking $1"
  lean -DwarningAsError=true -o "$out/${1//./\/}.olean" "${1//./\/}.lean"
}
# `just hexagon` replays the shared files; here they only need to compile.
for name in Pairs Weighted Model Capacity Link Loss Main; do
  build "hexagon.$name"
done
for name in Sums Exact Cells Local Table Cover Controls; do
  build "degree.$name"
done
# The kernel tests 129,600 matrices, split over four files.
printf '%s\0' Rows1 Rows2 Rows3 Rows4 | xargs -0 -P 4 -n 1 bash -ec '
  echo "Checking degree.$1"
  lean -j1 -DwarningAsError=true -o "$0/degree/$1.olean" "degree/$1.lean"
  leanchecker -v "degree.$1"
' "$out"
build degree.Bound
for name in Sums Exact Cells Local Table Cover Bound; do
  leanchecker -v "degree.$name"
done
echo 'Lean verification and controls passed.'
