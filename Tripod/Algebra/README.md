# Algebra

[Scalar](Scalar.lean) defines the three signs, their common origin, the path
metric, the complete subtraction relation, and the multiplicative group of
nonzero points. The formula for all roots uses multiplication modulo three.

[Distributive products](DistributiveProducts.lean) gives three axioms for
the arithmetic and proves uniqueness in `scalar_characterization`. Even
without the unit axiom, `biadditive_classification` describes all products
that distribute over addition on both sides.

[Coordinates](Coordinates.lean) lifts operations to tuples, fixes an evaluation
order for reductions, and gives small counterexamples. Read `collapse` for
a short obstruction to representing addition by an associative operation.

[Additive rows](AdditiveRows.lean) shows that an additive map from a finite
product to one tripod uses at most one input coordinate. [Linear maps](LinearMaps.lean)
classifies the matrices preserving addition and proves a representation theorem.
Every row has at most one nonzero entry. Matrix multiplication represents composition
whenever the matrix on the left satisfies this condition.

[Determinants](Determinants.lean) separates two questions about a two-by-two matrix.
The set `detRel` solves the diagonal-product subtraction equation. The real
number `detR` is the determinant after taking entrywise radii. Its vanishing
is equivalent to a nonzero null vector (`kernel_criterion`). For the limits
of this test see `inverse_paradox` and `shear_not_injective`.

[Map radii](MapRadii.lean) computes fibres, distances and the criterion for an
additive map to preserve distances. [Additive determinant](AdditiveDeterminant.lean)
proves that the real determinant of the radii is multiplicative for additive
maps on finite products and detects bijectivity. In dimension two this is
exactly the earlier determinant `detR`.

[Eigenvalues](Eigenvalues.lean) defines the spectrum by a nonzero vector
equation. For a weighted shift in dimension n, see `shift_matrix_spectrum`.
[Spectral reduction](SpectralReduction.lean) gives an exact two-by-two test.
Look at `spectral_reduction` for the three possible relative signs and
`positive_test` for the real inequalities. The worked `threeMatrix_spectrum`
has three eigenvalues even though there are only two coordinates.

[Spectral gaps](SpectralGaps.lean) groups candidates by the signs of the two
folded diagonal gaps. [Spectrum bound](SpectrumBound.lean) proves that every
two-by-two spectrum has at most three points. The twelve test candidates in
`SpectralReduction` include roots that fail the sign tests.

[Spectrum existence](SpectrumExistence.lean) proves sufficiency of the sign
conditions, the triangular formula, and existence by real intermediate values.
The theorem `spectrum_all_sizes` gives the complete list of possible cardinalities.

[Signed radii](SignedRadii.lean) proves that every square matrix has finite
spectrum when its rows are evaluated in a fixed order through all columns.
The theorem `finite_spectrum` gives a bound in every dimension.
[Order example](OrderExample.lean) shows why the two-by-two null-vector
criterion does not extend to three-by-three matrices. Changing one label
or just the evaluation order can change the answer.
