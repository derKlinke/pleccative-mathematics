# Pleccative mathematics

This project studies the real three-ray metric tripod using Lean 4 and Mathlib.
The three signs are labelled 0 (positive), 1 (negative) and 2 (pleccative).
A point carries one positive radius or is the common origin.
The order of parentheses is part of any sum with three or more terms.

## Reading the project

Start with [the scalar theory](Tripod.lean). The three labels form a cyclic
group under multiplication of signs, while addition is nonassociative.
[Coordinates](Tripod/Coordinates.lean) develops matrix products, conjugation and a
collapse theorem for associative images. [Euclidean geometry](Tripod/Euclidean.lean)
provides lengths and the product metric. [Analysis](Tripod/Analysis.lean),
[series](Tripod/Series.lean) and [functions](Tripod/Functions.lean) cover limits and
exponentials. The [circle](Tripod/Circle.lean), [routes](Tripod/Routes.lean) and
[junction](Tripod/Junction.lean) modules give the unit graph and waves.

Download [UnitGraph.html](UnitGraph.html) and open it locally to compare the
four-arc and six-arc routes. It runs offline.

The unified paper and its extensions to determinants, eigenvalues, calculus
and probability are in development on this branch.

## Reproduction

With elan installed, run the following commands in the project directory.

    lake exe cache get
    lake build
    lake env lean Examples.lean
    lake env lean AuditAll.lean

The first run downloads dependencies. The exact Mathlib commit and Lean version
are pinned. The build uses the standard Lean library and Mathlib. The output of
the dependency audit is recorded in [audit-all.txt](audit-all.txt). After
adding named theorems, run the audit generator with Python 3.

The included [arXiv preprint style](arxiv.sty) is from
[George Kour](https://github.com/kourgeorge/arxiv-style) under the
[MIT license](arxiv-license.txt).
