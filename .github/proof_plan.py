"""Plan proof checks without downloading any proof artifacts."""

import json
import os
import subprocess
from pathlib import Path
from urllib.request import urlopen

# The verify scripts and their dependency closures were inspected at this commit.
# Include changes since this revision even after they merge. This way new readers,
# imports or generated inputs cannot silently make the graph stale.
REVIEWED = "0253a1f0e51a911bd4d39c210b767072303af0fd"
GROUPS = ("hexagon", "quarter", "degree crosscheck", "four five crown uniform")
CONSUMERS = {
    "crown": {"crown", "four", "five", "quarter", "uniform"},
    "four": {"four", "five", "quarter", "uniform"},
    "five": {"five"},
    "quarter": {"quarter"},
    "uniform": {"uniform"},
    "hexagon": {"hexagon", "degree", "crosscheck"},
    "degree": {"degree"},
}


def tree(ref):
    records = subprocess.check_output(["git", "ls-tree", "-rz", ref]).split(b"\0")
    return {
        path.decode(): meta for meta, path in (r.split(b"\t", 1) for r in records if r)
    }


def changes(old, new):
    return {p for p in old.keys() | new.keys() if old.get(p) != new.get(p)}


def plan(reviewed, head, base):
    # A new recipe must run even before its independent group is known.
    if reviewed["justfile"] != head.get("justfile"):
        return ["verify"]
    if base is None:
        return list(GROUPS)

    changed = changes(base, head)
    # Ignore planner-only drift after a verified merge. Changes on
    # the PR itself still force the full matrix.
    changed |= changes(reviewed, head) - {
        ".github/proof_plan.py",
        ".github/test_proof_plan.py",
        ".github/workflows/verify.yml",
    }
    needed = set()
    for path in changed:
        # Only regular, previously reviewed files can use selective verification.
        if not all(
            t.get(path, b"").startswith(b"100644 blob ") for t in (reviewed, head, base)
        ):
            return list(GROUPS)
        if path == "README.md":
            continue
        parts = path.split("/")
        if len(parts) != 3 or parts[0] != "bounds" or parts[1] not in CONSUMERS:
            return list(GROUPS)
        if parts[2] == "README.md" or parts[2].endswith((".pdf", ".tex")):
            continue
        if not parts[2].endswith(".lean"):
            return list(GROUPS)
        needed.update(CONSUMERS[parts[1]])
    selected = [" ".join(r for r in group.split() if r in needed) for group in GROUPS]
    return [group for group in selected if group]


def successful_push(run, sha):
    return (
        run["event"] == "push"
        and run["head_branch"] == "main"
        and run["head_sha"] == sha
        and run["path"] == ".github/workflows/verify.yml"
        and run["status"] == "completed"
        and run["conclusion"] == "success"
    )


def verified_base():
    if os.environ["GITHUB_EVENT_NAME"] != "pull_request":
        return None
    base = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())[
        "pull_request"
    ]["base"]
    parent = subprocess.check_output(["git", "rev-parse", "HEAD^1"], text=True).strip()
    if base["ref"] != "main" or base["sha"] != parent:
        return None
    # Public read. Missing history, rate limits and outages all mean full verification.
    repo = os.environ["GITHUB_REPOSITORY"]
    url = (
        f"https://api.github.com/repos/{repo}/actions/workflows/verify.yml/runs"
        f"?event=push&branch=main&head_sha={parent}"
    )
    try:
        response = urlopen(url, timeout=10)
    except OSError as error:
        print(f"Cannot confirm main run, running all groups: {error}")
        return None
    with response:
        for run in json.load(response)["workflow_runs"]:
            if successful_push(run, parent):
                print(f"Verified main {parent} in run {run['id']}")
                return tree(parent)
    return None


def schedule(targets):
    # The fallback recipe still runs the entire original local verification.
    return [t for t in targets if t != "hexagon"], "hexagon" in targets


if __name__ == "__main__":
    try:
        targets = plan(tree(REVIEWED), tree("HEAD"), verified_base())
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.CalledProcessError,
    ) as error:
        print(f"Cannot establish inputs, running just verify: {error}")
        targets = ["verify"]
    print(f"Proof groups to run: {targets}")
    targets, hexagon = schedule(targets)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"targets={json.dumps(targets)}", file=out)
        print(f"hexagon={json.dumps(hexagon)}", file=out)
