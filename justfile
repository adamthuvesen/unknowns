check:
    uv run --no-project python bounds/hexagon/replay.py

verify: four crown uniform hexagon crosscheck degree

four:
    bash bounds/four/verify.sh

crown:
    bash bounds/crown/verify.sh

bounds-setup:
    cd bounds && lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' four/*.lean crown/*.lean uniform/*.lean hexagon/*.lean | sort -u)

hexagon:
    bash bounds/verify.sh

crosscheck:
    bash bounds/crosscheck.sh

uniform:
    bash bounds/uniform/verify.sh

degree:
    uv run --no-project python bounds/degree/wall.py
    uv run --no-project python bounds/degree/check.py
