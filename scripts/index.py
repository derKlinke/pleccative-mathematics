"""Generate the public Lean imports, audit statements and clickable theorem index."""
from pathlib import Path
import argparse
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOF = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([\w.'₀-₉]+)", re.M)


def sources():
    return sorted((ROOT / "Tripod").rglob("*.lean"))


def render():
    imports = ["module", ""]
    audit = ["module", "", "import Tripod"]
    index = []
    seen = set()
    for file in sources():
        name = file.relative_to(ROOT)
        module = ".".join(name.with_suffix("").parts)
        imports.append("public import " + module)
        text = file.read_text(encoding="utf-8")
        rows = []
        audit += ["", "-- " + name.as_posix()]
        for match in PROOF.finditer(text):
            ident = match[1]
            if ident in seen:
                raise ValueError(f"Duplicate theorem {ident}")
            seen.add(ident)
            line = text.count("\n", 0, match.start()) + 1
            audit.append("#print axioms Tripod." + ident)
            rows.append(f"[`{ident}`](../{name.as_posix()}#L{line})")
        index.extend(["", f"## {module}", "", f"{len(rows)} named proofs", "",
                      " · ".join(rows)])
    intro = ["# Theorem index", "",
             f"These {len(seen)} theorems are in the `Tripod` namespace. Each link opens its definition.",
             "Run `make refresh` after editing Lean files to update line references and the dependency report."]
    return {"Tripod.lean": imports, "checks/Audit.lean": audit, "docs/theorems.md": intro + index}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if generated files are stale")
    parser.add_argument("--imports", action="store_true", help="list direct Mathlib dependencies")
    args = parser.parse_args()
    if args.imports:
        names = {m.replace(".", "/") + ".lean" for p in sources()
                 for m in re.findall(r"^(?:public )?import (Mathlib[.\w]+)", p.read_text(), re.M)}
        print(" ".join(sorted(names)))
        return
    stale = []
    for file, lines in render().items():
        target = ROOT / file
        data = "\n".join(lines) + "\n"
        if args.check:
            if not target.exists() or target.read_text(encoding="utf-8") != data:
                stale.append(file)
        else:
            target.write_text(data, encoding="utf-8")
    if stale:
        sys.exit("Run make refresh to update " + ", ".join(stale))


if __name__ == "__main__":
    main()
