# Lean library

Use `import Tripod` for all results, or import one module such as
`Tripod.Algebra.Scalar`. Definitions and theorems live in namespace `Tripod`.
The generated [index](../docs/theorems.md) links to individual declarations.

| In the paper | In Lean | Meaning |
| --- | --- | --- |
| o | `Point.O` | Shared origin |
| [i,r] | `Point.ray i r hr` | A sign and a strictly positive real radius with proof `hr` |
| A, B, P | `0, 1, 2 : Sign` | Ray labels modulo three with multiplicative identity on A |
| ρ, d | `radius`, `d` | Distance to the root and tree distance |
| ⊕, ⊗ | `plus`, `times` | Written `⊕ₚ` and `⊗ₚ` in proofs |
| y ⊖ x | `diff y x` | All solutions of x ⊕ z = y |
| Δ, δ | `detRel`, `detR` | Translation determinant and real determinant of radii |
| Φ, D | `chart`, `D` | Product orthant chart and product distance |
| H | `dot` | Right-nested conjugate dot product on an ordered list |
| Fᵢ, b, V | `fold`, `baryPoint`, `varianceP` | Signed distance, barycenter in folded coordinates and variance |

Start with [Algebra](Algebra/README.md), then [Analysis](Analysis/README.md),
[Geometry](Geometry/README.md), [Measure](Measure/README.md) and
[Probability](Probability/README.md). Repeating an operation in different orders is
mathematically significant. In particular `partials` in the series module and
`reduce` in the coordinate module deliberately use different parentheses.
