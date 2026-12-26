#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
mkdir "$out/hexagon"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(Pairs Weighted Model Capacity Link Loss Main Bernstein Grid Split Leaf Cache Cover RootData Root Replay Sound Factor Computed)
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$out/hexagon/$name.olean" "hexagon/$name.lean"
done
lean -DwarningAsError=true --run hexagon/Controls.lean

# The generator supplies a proof term. Lean must check each leaf and join.
uv run --no-project python hexagon/batches.py "$out/hexagon"
printf '%s\0' "$out"/hexagon/Batch*.lean | xargs -0 -P 4 -n 1 bash -ec '
  file=$1
  name=$(basename "$file" .lean)
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -R "$(dirname "$(dirname "$file")")" -o "${file%.lean}.olean" "$file"
  leanchecker -v "hexagon.$name"
' _
lean -DwarningAsError=true -R "$out" -o "$out/hexagon/Verified.olean" "$out/hexagon/Verified.lean"
lean -DwarningAsError=true -o "$out/hexagon/Hexagon.olean" hexagon/Hexagon.lean
for name in "${modules[@]}" Verified Hexagon; do
  leanchecker -v "hexagon.$name"
done
echo 'Lean verification and controls passed.'
