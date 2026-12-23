"""Check the kernel dependency output for every entry in checks/Audit.lean."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def validate(stdout, identifiers):
    found = []
    for line in stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match:
            raise ValueError(f"Unexpected Lean output: {line}")
        found.append(match[1])
        extra = set(filter(None, (match[2] or "").split(", "))) - ALLOWED
        if extra:
            raise ValueError(f"{match[1]} depends on {sorted(extra)}")
    if not identifiers or found != identifiers:
        raise ValueError("Incomplete or out-of-order axiom report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source = ROOT / "checks/Audit.lean"
    ids = re.findall(r"^#print axioms (.*)", source.read_text(), re.M)
    proc = subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, encoding="utf-8")
    if proc.returncode:
        sys.exit(proc.stdout)
    validate(proc.stdout, ids)
    target = ROOT / "checks/axioms.txt"
    if args.write:
        target.write_text(proc.stdout, encoding="utf-8")
    elif proc.stdout != target.read_text(encoding="utf-8"):
        sys.exit("The axiom report is stale. Run make refresh.")
    print(f"Verified {len(ids)} named theorems, all within the standard Lean axiom set.")


if __name__ == "__main__":
    main()
