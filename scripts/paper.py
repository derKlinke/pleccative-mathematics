"""Validate the paper's Lean references, typeset one PDF and bundle its sources."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys
import zipfile

from index import PROOF, ROOT, sources

PAPER = ROOT / "paper"
DEFINITION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|structure|inductive)\s+([\w.'₀-₉]+)", re.M)


def review():
    """Link the manuscript's source annotations to definitions and named proofs."""
    known = {}
    ids = []
    counts = []
    for path in sources():
        text = path.read_text(encoding="utf-8")
        names = PROOF.findall(text)
        ids.extend("Tripod." + name for name in names)
        relative = path.relative_to(ROOT).as_posix()
        counts.append((relative, len(names)))
        for pattern in (PROOF, DEFINITION):
            for match in pattern.finditer(text):
                line = text.count("\n", 0, match.start()) + 1
                ident = match[1]
                if ident in known:
                    sys.exit(f"Ambiguous declaration {ident} in {relative}.")
                known[ident] = f"../{relative}#L{line}"

    report = (ROOT / "checks/axioms.txt").read_text(encoding="utf-8")
    if re.findall(r"^'([^']+)' ", report, re.M) != ids:
        sys.exit("The report and library have different theorem lists. Run make refresh.")

    main = (PAPER / "main.tex").read_text(encoding="utf-8")
    sections = re.findall(r"\\input\{sections/([^}]+)\}", main)
    if sorted(sections) != sorted(p.stem for p in (PAPER / "sections").glob("*.tex")):
        sys.exit("Include each manuscript section exactly once in main.tex.")
    cited = set()
    links = []
    number = 0
    for name in sections:
        path = PAPER / "sections" / (name + ".tex")
        text = path.read_text(encoding="utf-8")
        title = re.search(r"^\\section\{([^}]+)\}", text, re.M)
        if title:
            number += 1
        tags = list(re.finditer(r"\\lean\{([^}]+)\}", text))
        if not tags:
            continue
        if not title or len(re.findall(r"^\\section\{", text, re.M)) != 1:
            sys.exit(f"Use one numbered section in {path.name}.")
        links += ["", f"## {number}. {title[1]}", "",
                  f"[LaTeX source](../paper/sections/{path.name})", ""]
        for tag in tags:
            line = text.count("\n", 0, tag.start()) + 1
            decls = []
            for ident in tag[1].split(","):
                ident = ident.strip()
                if ident not in known:
                    sys.exit(f"{path.name} cites unknown Lean declaration {ident!r}")
                cited.add(ident)
                decls.append(f"[\x60{ident}\x60]({known[ident]})")
            links.append(f"- [Line {line}](../paper/sections/{path.name}#L{line}) · " + ", ".join(decls))
    print(f"Matched {len(cited)} distinct declaration names in the paper.")
    lines = ["# Paper and formalization", "",
             "Each line link opens a source annotation in the [article](../paper/pleccative.pdf). "
             "The following links open the corresponding Lean definitions and proofs. "
             "These associations are an editorial guide. The build checks names and line references. "
             "Only the Lean statements are machine checked.", "",
             f"The library has **{len(ids)} named theorems**. "
             f"The paper points to {len(cited)} distinct declarations, including definitions. "
             "See the [theorem index](theorems.md) and [axiom report](../checks/axioms.txt).", "",
             "| Lean module | Theorems |", "| --- | ---: |"]
    lines += [f"| [{path[7:-5].replace('/', '.')}](../{path}) | {n} |" for path, n in counts]
    return "\n".join(lines + links) + "\n"


def build(directory):
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1767225600")
    for _ in range(3):
        result = subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
             "main.tex"],
            cwd=directory, env=env, stdout=subprocess.PIPE, text=True, errors="replace")
        if result.returncode:
            sys.exit("\n".join(result.stdout.splitlines()[-30:]))
    log = (directory / "main.log").read_text(encoding="utf-8", errors="replace")
    problems = [s for s in log.splitlines()
                if re.search(r"Warning:|Overfull|Missing character:|^!", s)]
    if problems:
        sys.exit("\n".join(problems))
    print(next(s for s in log.splitlines() if s.startswith("Output written")))


def bundle(archive):
    files = [PAPER / name for name in ("main.tex", "arxiv.sty", "arxiv-license.txt",
                                       "references.tex")]
    files += sorted((PAPER / "sections").glob("*.tex"))
    with zipfile.ZipFile(archive, "w") as bundle_file:
        for path in files:
            info = zipfile.ZipInfo(path.relative_to(PAPER).as_posix())
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            bundle_file.writestr(info, path.read_bytes())
    print(f"Packed {len(files)} files in {archive.name}")


def standalone(check_only):
    """Run pdfLaTeX using only the files a reader receives."""
    with tempfile.TemporaryDirectory(prefix="pleccative-") as tmp:
        archive = Path(tmp) / "pleccative-source.zip"
        directory = Path(tmp) / "source"
        bundle(archive)
        with zipfile.ZipFile(archive) as source:
            source.extractall(directory)
        build(directory)
        result = (directory / "main.pdf").read_bytes()
        pdf = PAPER / "pleccative.pdf"
        if check_only:
            if not pdf.is_file() or pdf.read_bytes() != result:
                sys.exit("The standalone build differs from paper/pleccative.pdf. "
                         "Check the TeX distribution, fonts and source revision.")
            print("The standalone source archive reproduced the PDF byte for byte.")
        else:
            pdf.write_bytes(result)
            (PAPER / archive.name).write_bytes(archive.read_bytes())
            print(f"Wrote paper/{pdf.name} and paper/{archive.name}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check the concordance without typesetting")
    mode.add_argument("--reproduce", action="store_true",
                      help="rebuild in a temporary directory and compare the PDF without updating files")
    args = parser.parse_args()
    concordance = review()
    target = ROOT / "docs/formalization.md"
    if args.check or args.reproduce:
        if not target.is_file() or target.read_text(encoding="utf-8") != concordance:
            sys.exit("Run make paper to refresh the concordance.")
        if args.reproduce:
            standalone(check_only=True)
    else:
        standalone(check_only=False)
        target.write_text(concordance, encoding="utf-8")


if __name__ == "__main__":
    main()
