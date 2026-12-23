"""Validate the paper's Lean references, typeset one PDF and bundle its sources."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

from index import PROOF, ROOT, sources

PAPER = ROOT / "paper"
DEFINITION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|structure|inductive)\s+([\w.'₀-₉]+)", re.M)


def review():
    """Count theorem declarations and check all printed declaration names."""
    known = set()
    ids = []
    counts = []
    for path in sources():
        text = path.read_text(encoding="utf-8")
        names = PROOF.findall(text)
        known.update(names)
        known.update(DEFINITION.findall(text))
        ids.extend("Tripod." + name for name in names)
        module = ".".join(path.relative_to(ROOT / "Tripod").with_suffix("").parts)
        counts.append((module, len(names)))
    report = (ROOT / "checks/axioms.txt").read_text(encoding="utf-8")
    if re.findall(r"^'([^']+)' ", report, re.M) != ids:
        sys.exit("The report and library have different theorem lists. Run make refresh.")
    cited = set()
    main = (PAPER / "main.tex").read_text(encoding="utf-8")
    for section in sorted((PAPER / "sections").glob("*.tex")):
        if main.count(r"\input{sections/" + section.stem + "}") != 1:
            sys.exit(f"Expected one input for {section.name} in main.tex")
        for group in re.findall(r"\\lean\{([^}]+)\}", section.read_text(encoding="utf-8")):
            for name in group.split(","):
                name = name.strip()
                if not name.isascii():
                    sys.exit(f"Use an ASCII identifier in {section.name}. The TeX macro detokenizes bytes.")
                if name not in known:
                    sys.exit(f"{section.name} cites unknown Lean declaration {name!r}")
                cited.add(name)
    print(f"Matched {len(cited)} distinct declaration names in the paper.")
    lines = [r"\begin{tabular}{@{}lr@{}}", r"\toprule",
             r"Module in \texttt{Tripod} & Named theorems\\", r"\midrule"]
    lines += [rf"\texttt{{{m}}} & {n}\\" for m, n in counts]
    lines.extend([r"\midrule", rf"\textbf{{Total}} & \textbf{{{len(ids)}}}\\",
                  r"\bottomrule", r"\end{tabular}"])
    return "\n".join(lines) + "\n"


def build():
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1767225600")
    for _ in range(3):
        result = subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
             "-jobname=pleccative", "main.tex"],
            cwd=PAPER, env=env, stdout=subprocess.PIPE, text=True, errors="replace")
        if result.returncode:
            sys.exit("\n".join(result.stdout.splitlines()[-30:]))
    log = (PAPER / "pleccative.log").read_text(encoding="utf-8", errors="replace")
    problems = [s for s in log.splitlines()
                if re.search(r"Warning:|Overfull|Missing character:|^!", s)]
    if problems:
        sys.exit("\n".join(problems))
    print(next(s for s in log.splitlines() if s.startswith("Output written")))


def bundle():
    files = [PAPER / name for name in ("main.tex", "arxiv.sty", "arxiv-license.txt",
                                       "counts.tex", "references.tex")]
    files += sorted((PAPER / "sections").glob("*.tex"))
    archive = PAPER / "pleccative-source.zip"
    with zipfile.ZipFile(archive, "w") as bundle_file:
        for path in files:
            info = zipfile.ZipInfo(path.relative_to(PAPER).as_posix())
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            bundle_file.writestr(info, path.read_bytes())
    print(f"Packed {len(files)} files in {archive.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check links and counts without typesetting")
    args = parser.parse_args()
    counts = review()
    target = PAPER / "counts.tex"
    if args.check:
        if target.read_text(encoding="utf-8") != counts:
            sys.exit("Run make paper to refresh the proof counts.")
    else:
        target.write_text(counts, encoding="utf-8")
        build()
        bundle()


if __name__ == "__main__":
    main()
