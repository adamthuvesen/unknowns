check:
    uv run --no-project python bounds/hexagon/replay.py

verify: four five quarter crown uniform hexagon crosscheck degree

four:
    bash bounds/four/verify.sh

five:
    bash bounds/five/verify.sh

quarter:
    bash bounds/quarter/verify.sh

crown:
    bash bounds/crown/verify.sh

bounds-setup:
    cd bounds && lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' four/*.lean five/*.lean quarter/*.lean crown/*.lean uniform/*.lean hexagon/*.lean degree/*.lean | sort -u)

hexagon:
    bash bounds/verify.sh

crosscheck:
    bash bounds/crosscheck.sh

uniform:
    bash bounds/uniform/verify.sh

degree:
    uv run --no-project python bounds/degree/wall.py
    bash bounds/degree/verify.sh
