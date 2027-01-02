#!/usr/bin/env bash
set -euo pipefail
mode=${1:-full}
cd "$(dirname "$0")"
out=$(mktemp -d)
mkdir "$out/hexagon"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version
modules=(Pairs Weighted Model Capacity Link Loss Main Bernstein Grid Split Leaf Cache Cover RootData Root Replay Sound Factor Computed)
# Workers need only the import closure of Factor. The assembly job rebuilds
# all dependencies from the checkout, including the ones used by the workers.
if [[ $mode == batch ]]; then
  modules=(Bernstein Grid Split Cache RootData Replay Factor)
elif [[ $mode != full && $mode != assemble ]]; then
  exit 2
fi
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$out/hexagon/$name.olean" "hexagon/$name.lean"
done
# Replay is already available on each worker. Fail on bad controls before
# the first batch instead of waiting for the final assembly job.
if [[ $mode == full || ( $mode == batch && $2 == 0 ) ]]; then
  lean -DwarningAsError=true --run hexagon/Controls.lean
fi

# The generator supplies a proof term. Lean must check each leaf and join.
uv run --no-project python hexagon/batches.py "$out/hexagon"
files=("$out"/hexagon/Batch*.lean)
if [[ $mode == assemble ]]; then
  for file in "${files[@]}"; do
    name=$(basename "$file" .lean)
    # Accept only the expected modules from this run, with identical inputs.
    cmp "$file" "$2/$name.lean"
    cp "$2/$name.olean" "$out/hexagon/"
  done
else
  if [[ $mode == batch ]]; then
    # Round-robin over the generated files, including any future tail.
    selected=()
    for ((i=$2; i<${#files[@]}; i+=$3)); do
      selected+=("${files[i]}")
    done
    files=("${selected[@]}")
  fi
  printf '%s\0' "${files[@]}" | xargs -0 -P 4 -n 1 bash -ec '
  file=$1
  name=$(basename "$file" .lean)
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -R "$(dirname "$(dirname "$file")")" -o "${file%.lean}.olean" "$file"
  leanchecker -v "hexagon.$name"
' _
  if [[ $mode == batch ]]; then
    mkdir "$4"
    cp "${files[@]}" "$out"/hexagon/Batch*.olean "$4/"
    exit 0
  fi
fi
lean -DwarningAsError=true -R "$out" -o "$out/hexagon/Verified.olean" "$out/hexagon/Verified.lean"
lean -DwarningAsError=true -o "$out/hexagon/Hexagon.olean" hexagon/Hexagon.lean
if [[ $mode == assemble ]]; then
  printf 'hexagon.%s\n' "${modules[@]}" Verified Hexagon | xargs -P 4 -n 1 leanchecker -v
else
  for name in "${modules[@]}" Verified Hexagon; do
    leanchecker -v "hexagon.$name"
  done
fi
echo 'Lean verification and controls passed.'
