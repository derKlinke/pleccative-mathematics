# Pleccative Mathematics

*Arithmetic and analysis on the real tripod*

The [pleccative numbers meme](https://knowyourmeme.com/memes/pleccative-numbers)
suggests a third sign alongside positive and negative. What happens if
ordinary addition has to work on every pair of rays? With real magnitudes,
a specified unit and distributivity on both sides, the answer is unique.
Even the cyclic multiplication of signs follows from those requirements.
The proof library is written in Lean 4 with Mathlib.

[Read the paper](paper/pleccative.pdf) · [LaTeX sources](paper/main.tex) · [Paper-to-proof concordance](docs/formalization.md) · [Theorem index](docs/theorems.md) · [Verification report](checks/axioms.txt) · [Contributing](CONTRIBUTING.md)

## Explore

| Question | Start here |
| --- | --- |
| What forces the arithmetic on the three rays? | [The three axioms and uniqueness theorem](Tripod/Algebra/DistributiveProducts.lean) |
| When does subtraction have two answers? | [Scalar arithmetic](Tripod/Algebra/Scalar.lean) |
| Which self-maps preserve addition? | [Rigidity of additive maps](Tripod/Analysis/Additive.lean) |
| When is a matrix action linear? | [Counterexamples](Tripod/Algebra/Coordinates.lean) and [exact criterion](Tripod/Algebra/LinearMaps.lean) |
| When does a two-by-two matrix have a nonzero null vector? | [Determinants](Tripod/Algebra/Determinants.lean) |
| When does a determinant detect bijectivity? | [Additive maps in every finite dimension](Tripod/Algebra/AdditiveDeterminant.lean) |
| How many eigenvalues can a 2×2 matrix have? | [One, two or three](Tripod/Algebra/SpectrumExistence.lean) |
| Are spectra finite in every dimension? | [Signed real matrices](Tripod/Algebra/SignedRadii.lean) and [dependence on order](Tripod/Algebra/OrderExample.lean) |
| Which derivatives agree at a shared face? | [Orthants](Tripod/Analysis/Chambers.lean) and [Jacobians](Tripod/Analysis/Jacobians.lean) |
| How does the exponential act on the three units? | [Ordered series](Tripod/Analysis/Series.lean) and [exact values](Tripod/Analysis/UnitExponential.lean) |
| How can an exponential have uncountably many zeros? | [Coding theorem](Tripod/Analysis/Decode.lean) and [Cantor set](Tripod/Analysis/CantorZeros.lean) |
| Why does the exponential vanish at radius π/4? | [The alternating itinerary](Tripod/Analysis/PiOverFour.lean) |
| Where are the first and last zeros in (0, 1)? | [Equations](Tripod/Analysis/ZeroEquations.lean) and [certified intervals](Tripod/Analysis/ZeroBounds.lean) |
| How much of the interval do the zeros occupy? | [Hausdorff dimension zero](Tripod/Analysis/ZeroDimension.lean) |
| Can the exponential be constant along an interval? | [All level sets have dimension zero](Tripod/Analysis/ExpFibres.lean) via [signed series](Tripod/Analysis/SignedLevels.lean) |
| Why does the unit circle have nine arcs? | [Unit circle and routes](Tripod/Geometry/README.md) |
| Can the unit circle rotate continuously? | [Classification of the 72 chord isometries](Tripod/Geometry/CircleSymmetry.lean) |
| How does integration count the junction? | [Length and Green’s identity](Tripod/Measure/README.md) |
| How do waves scatter at the origin? | [Junction calculus](Tripod/Analysis/Junction.lean) |
| Which frequencies can occur with fixed outer endpoints? | [Spectrum of the finite tripod](Tripod/Measure/StarSpectrum.lean) and [multiplicities](Tripod/Measure/StarModes.lean) |
| When does the sample mean reach the origin and stay there? | [Probability and Fréchet means](Tripod/Probability/README.md) |

The [preprint](paper/pleccative.pdf) gives proofs, diagrams and worked examples.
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
axiom report and paper-to-proof concordance. [Checks](checks/README.md) explains what is covered.
With TeX Live installed, `make paper` updates the PDF and its source archive.
Use `make reproduce` to compare an isolated build with the existing PDF.
See the [manuscript guide](paper/README.md) for the reference TeX environment.

## Layout

- [Tripod/](Tripod/README.md) contains the mathematical definitions and proofs.
- [paper/](paper/README.md) contains the LaTeX preprint.
- [docs/](docs/formalization.md) connects sections of the paper to Lean source lines.
- [checks/](checks/README.md) contains examples and dependency checks.
- [scripts/](scripts/) contains the index and audit tools.

## Terminology

The popular names [pleccative numbers](https://knowyourmeme.com/memes/pleccative-numbers)
and [pord](https://knowyourmeme.com/memes/pord) motivated this project.
The paper uses *metric tripod* for the space and *three-sign arithmetic*
for the chosen operations. The mathematical background and related work are
given in the introduction.
