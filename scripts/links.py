"""Check local Markdown links, including the concordance and theorem index."""
from functools import lru_cache
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

from index import ROOT

# The repository uses inline links with relative paths and optional #L anchors.
LINK = re.compile(r"\]\(([^)\s]+)\)")


@lru_cache(None)
def line_count(path: Path):
    return len(path.read_text(encoding="utf-8").splitlines())


def documents():
    yield from ROOT.glob("*.md")
    for name in ("Tripod", "checks", "docs", "paper"):
        yield from (ROOT / name).rglob("*.md")


def main():
    count = anchors = 0
    failures = []
    for page in sorted(documents()):
        for number, line in enumerate(page.read_text(encoding="utf-8").splitlines(), 1):
            for dest in LINK.findall(line):
                url = urlsplit(dest)
                if url.scheme or url.netloc or not url.path:
                    continue
                path = (page.parent / unquote(url.path)).resolve()
                count += 1
                if not path.is_relative_to(ROOT) or not path.exists():
                    failures.append(f"{page.relative_to(ROOT)}:{number}: missing target {dest}")
                elif (anchor := re.fullmatch(r"L(\d+)", url.fragment)):
                    anchors += 1
                    if not path.is_file() or not 1 <= int(anchor[1]) <= line_count(path):
                        failures.append(f"{page.relative_to(ROOT)}:{number}: invalid line {dest}")
    if failures:
        sys.exit("\n".join(failures))
    print(f"Checked {count} local Markdown links including {anchors} source line references.")


if __name__ == "__main__":
    main()
