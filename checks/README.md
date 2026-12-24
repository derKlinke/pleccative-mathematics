# Verification

`make verify` checks the generated files, builds every module in the library,
elaborates [worked examples](Examples.lean), then runs [Audit.lean](Audit.lean).
It also checks the [concordance](../docs/formalization.md) against the current
article and Lean sources and checks that local Markdown links and line numbers resolve.
`make reproduce` independently rebuilds the manuscript from its bundled sources
and checks byte identity using the [reference TeX environment](../paper/README.md).
The audit asks Lean for the transitive axiom dependencies of each named theorem.
The [recorded report](axioms.txt) must match the live output. Only
`propext`, `Classical.choice` and `Quot.sound` are accepted.
These are standard Lean principles. A proof using `sorry` introduces a
different dependency and fails this check.

The audit covers the named Lean statements. It cannot by itself verify the
choice of definitions, mathematical exposition, diagrams or external citations.

## Worked examples

Run `make examples` to check [Examples.lean](Examples.lean) after building
the library. Section numbers in comments refer to the
[preprint](../paper/pleccative.pdf). The examples include the two answers
to the opening equation, the Jacobian on the entire square in §6.2 and
the mean of three observations as one radius varies in §13.1.

For the table at π/4 in §8.1, Lean bounds each of the nine displayed
lengths within half a unit of the last decimal place. The proof that the
infinite series vanishes uses the
[full sequence of comparisons](../Tripod/Analysis/PiOverFour.lean).
The finite table illustrates the argument.

The examples are anonymous Lean statements. They are compiled separately
from the named theorems counted in the axiom report.
