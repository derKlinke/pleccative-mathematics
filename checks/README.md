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
