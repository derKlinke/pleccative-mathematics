# Algebra

[Scalar](Scalar.lean) defines the three signs, their common origin, the path
metric, the complete subtraction relation, and the multiplicative group of
nonzero points. The formula for all roots uses multiplication modulo three.

[Coordinates](Coordinates.lean) lifts operations to tuples, fixes an evaluation
order for reductions, and gives small counterexamples. Read `collapse` for
a short obstruction to representing addition by an associative operation.

[Determinants](Determinants.lean) separates two questions about a two-by-two matrix.
The set `detRel` solves the diagonal-product subtraction equation. The real
number `detR` is the determinant after taking entrywise radii. Its vanishing
is equivalent to a nonzero null vector (`kernel_criterion`). For the limits
of this test see `inverse_paradox` and `shear_not_injective`.
