# Manuscript

[Read the preprint](pleccative.pdf) · [Main source](main.tex) · [Sections](sections/) · [Bibliography](references.tex)

The [concordance](../docs/formalization.md) links source annotations in the
article to the corresponding Lean declarations. The manuscript omits an
author byline and a date. It has not been submitted to a journal or arXiv.

## Rebuild from the repository root

Use Python 3.10+, GNU Make and a TeX Live installation with pdfLaTeX, Latin
Modern, Times, AMS, TikZ, microtype, booktabs and hyperref. Run

```sh
make paper
```

This checks the names in `\lean{...}` source annotations against Lean declarations,
updates the concordance, runs pdfLaTeX three times, and creates
`pleccative.pdf` and `pleccative-source.zip`. The zip contains the files
needed to compile independently with `pdflatex main.tex` from the extracted
directory. Repeat the command to settle the equation numbers and references.

Use `make review` for the quick name and count checks. The check confirms
that cited names exist. Matching the mathematical meaning of a paragraph to
its cited statements still requires human review. The [Lean verification
guide](../checks/README.md) explains the kernel checks.

## Template

The article uses George Kour's [arxiv-style](https://github.com/kourgeorge/arxiv-style)
at commit `920514696f6e7270cab0558fd97c44515c63b4c4`. Its
[MIT license](arxiv-license.txt) applies to the template. Use of the style
does not imply a submission to arXiv.
