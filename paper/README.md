# Manuscript

[Read the preprint](pleccative.pdf) · [Main source](main.tex) · [Sections](sections/) · [Bibliography](references.tex)

The [concordance](../docs/formalization.md) links source annotations in the
article to the corresponding Lean declarations. The manuscript omits an
author byline and a date. It has not been submitted to a journal or arXiv.

## Reading guide

The [guide on page 3](pleccative.pdf#page=3) links to each numbered
section after the introduction and lists the notation used throughout.
The opening equation on page 1 returns in the shear in §4.2 and in the
mean calculation in §13.1. Readers interested in one topic can start
with the scalar operations in §2, then use the guide to choose a section.

The [worked calculations](../checks/Examples.lean) include separate Lean
checks of the inverse problem, the gradients along a shared edge, the
ordered Taylor sums and the sample mean.

## Rebuild from the repository root

Use Python 3.10+, GNU Make and a TeX Live installation with pdfLaTeX, Latin
Modern, Times, AMS, TikZ, microtype, booktabs, needspace and hyperref. Run

```sh
make paper
```

This checks the names in `\lean{...}` source annotations against Lean declarations,
packages the LaTeX sources and runs pdfLaTeX three times on the extracted
archive in a temporary directory. A successful build updates the concordance and creates
`pleccative.pdf` and `pleccative-source.zip`. The zip contains the files
needed to compile independently with `pdflatex main.tex` from the extracted
directory. Repeat the command to settle the equation numbers and references.

Run `make reproduce` to compare the PDF in the working tree with a fresh
standalone build. This leaves both the PDF and the source archive untouched.
Byte identity depends on the TeX tools and fonts. The reference build uses
pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) and `SOURCE_DATE_EPOCH=1767225600`.

Use `make review` for the name, count and local Markdown link checks. The check confirms
that cited names exist. Matching the mathematical meaning of a paragraph to
its cited statements still requires human review. The [Lean verification
guide](../checks/README.md) explains the kernel checks.

## Template

The article uses George Kour's [arxiv-style](https://github.com/kourgeorge/arxiv-style)
at commit `920514696f6e7270cab0558fd97c44515c63b4c4`. Its
[MIT license](arxiv-license.txt) applies to the template. Use of the style
does not imply a submission to arXiv.
