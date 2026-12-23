# Pleccative mathematics

What happens when a number can point in **three** directions? This project
studies a real metric tripod, with cancellation across different rays and
cyclic multiplication of signs. The proofs use Lean 4 and Mathlib.

[Read the paper](paper/pleccative.pdf) · [LaTeX sources](paper/main.tex) · [Theorem index](docs/theorems.md) · [Interactive unit graph](demos/unit-graph.html) · [Verification report](checks/axioms.txt) · [Contributing](CONTRIBUTING.md)

## Explore

| Question | Start here |
| --- | --- |
| When does subtraction have two answers? | [Scalar arithmetic](Tripod/Algebra/Scalar.lean) |
| Can a matrix fail to be linear? | [Coordinate algebra](Tripod/Algebra/Coordinates.lean) |
| When does a two-by-two matrix have a nonzero null vector? | [Determinants](Tripod/Algebra/Determinants.lean) |
| Can a 2×2 matrix have three eigenvalues? | [Spectral reduction](Tripod/Algebra/SpectralReduction.lean) |
| Which derivatives agree at a shared face? | [Orthants](Tripod/Analysis/Chambers.lean) and [Jacobians](Tripod/Analysis/Jacobians.lean) |
| Where does the exponential of the negative unit land? | [Series](Tripod/Analysis/Series.lean) |
| What takes the place of the unit circle? | [Unit graph and routes](Tripod/Geometry/README.md) |
| How do waves scatter at the origin? | [Junction calculus](Tripod/Analysis/Junction.lean) |

The [single preprint](paper/pleccative.pdf) gives proofs, diagrams and worked examples.
Use the [notation guide](Tripod/README.md) to translate formulas into Lean.
For instance, `kernel_criterion` recognizes a nonzero null vector by taking an
ordinary determinant of radii. The example `inverse_paradox` shows why this
calculation alone cannot tell you whether a two-sided matrix inverse exists.

## Run locally

Install [elan](https://lean-lang.org/install/), Python 3.10+ and GNU Make.
The toolchain and dependency commits are pinned. From the project root run

```sh
make cache
make verify
```

The first command requests the Mathlib modules imported here and their dependencies.
The second builds the Lean sources, checks worked examples, and verifies the
axiom report. It also checks declaration names and proof counts in the paper. [Checks](checks/README.md) explains what is covered.
With TeX Live installed, run `make paper` to rebuild the PDF and its source archive.

## Layout

- [Tripod/](Tripod/README.md) contains the mathematical definitions and proofs.
- [paper/](paper/README.md) contains the LaTeX preprint.
- [demos/](demos/README.md) contains interactive local visualizations.
- [docs/](docs/theorems.md) indexes theorem names and exact source lines.
- [checks/](checks/README.md) contains examples and dependency checks.
- [scripts/](scripts/) contains the index and audit tools.
