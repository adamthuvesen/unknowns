#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
uv run --no-project python hexagon/RootData.py | cmp - hexagon/RootData.lean
echo 'The factored Lean grid matches both direct coefficient arrays.'
uv run --no-project python hexagon/replay.py
uv run --no-project python hexagon/certificate.py
uv run --no-project --with numpy==2.5.5 python hexagon/independent.py
