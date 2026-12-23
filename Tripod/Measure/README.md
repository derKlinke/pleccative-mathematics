# Measure and integration

[Length](Length.lean) equips the tripod with its Borel measurable space and
constructs length from the three open rays. See `length_ball` for the
dependence on the distance from the vertex.

[Integral](Integral.lean) proves a change of variables on each ray, formulas
for radial moments and a fundamental theorem of calculus with three initial
endpoint terms.

[Green](Green.lean) works on a finite star with three edges of equal length.
It treats the vertex flux and outer boundary terms separately. The domain
in `StarField.boundary` imposes Kirchhoff matching at the centre and a
Dirichlet condition at the three outer endpoints. `laplace_orthogonal`
concerns ordinary real edge functions.

[Area](Area.lean) equips the product with product length. Start with
`quadrant_fubini` and `disc_slice`, then compare `area_derivative_unit`
with the independent calculation in
[Routes](../Geometry/Routes.lean). The final two theorems concern ordinary
Lebesgue measure in a single open orthant.
