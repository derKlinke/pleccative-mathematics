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
