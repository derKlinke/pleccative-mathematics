# Paper and formalization

Each line link opens a source annotation in the [article](../paper/pleccative.pdf). The following links open the corresponding Lean definitions and proofs. These associations are an editorial guide. The build checks names and line references. Only the Lean statements are machine checked.

The library has **525 named theorems**. The paper points to 489 distinct declarations, including definitions. See the [theorem index](theorems.md) and [axiom report](../checks/axioms.txt).

| Lean module | Theorems |
| --- | ---: |
| [Algebra.Coordinates](../Tripod/Algebra/Coordinates.lean) | 23 |
| [Algebra.Determinants](../Tripod/Algebra/Determinants.lean) | 34 |
| [Algebra.Eigenvalues](../Tripod/Algebra/Eigenvalues.lean) | 17 |
| [Algebra.Scalar](../Tripod/Algebra/Scalar.lean) | 76 |
| [Algebra.SpectralGaps](../Tripod/Algebra/SpectralGaps.lean) | 6 |
| [Algebra.SpectralReduction](../Tripod/Algebra/SpectralReduction.lean) | 16 |
| [Algebra.SpectrumBound](../Tripod/Algebra/SpectrumBound.lean) | 17 |
| [Algebra.SpectrumExistence](../Tripod/Algebra/SpectrumExistence.lean) | 15 |
| [Analysis.Chambers](../Tripod/Analysis/Chambers.lean) | 22 |
| [Analysis.Functions](../Tripod/Analysis/Functions.lean) | 12 |
| [Analysis.Gradients](../Tripod/Analysis/Gradients.lean) | 13 |
| [Analysis.Jacobians](../Tripod/Analysis/Jacobians.lean) | 18 |
| [Analysis.Junction](../Tripod/Analysis/Junction.lean) | 15 |
| [Analysis.Metric](../Tripod/Analysis/Metric.lean) | 32 |
| [Analysis.Series](../Tripod/Analysis/Series.lean) | 16 |
| [Geometry.Circle](../Tripod/Geometry/Circle.lean) | 20 |
| [Geometry.Euclidean](../Tripod/Geometry/Euclidean.lean) | 13 |
| [Geometry.Routes](../Tripod/Geometry/Routes.lean) | 10 |
| [Measure.Area](../Tripod/Measure/Area.lean) | 18 |
| [Measure.Green](../Tripod/Measure/Green.lean) | 20 |
| [Measure.Integral](../Tripod/Measure/Integral.lean) | 9 |
| [Measure.Length](../Tripod/Measure/Length.lean) | 9 |
| [Probability.Comparison](../Tripod/Probability/Comparison.lean) | 14 |
| [Probability.Expectation](../Tripod/Probability/Expectation.lean) | 25 |
| [Probability.FiniteSample](../Tripod/Probability/FiniteSample.lean) | 14 |
| [Probability.Folds](../Tripod/Probability/Folds.lean) | 13 |
| [Probability.Samples](../Tripod/Probability/Samples.lean) | 8 |
| [Probability.StrongLaw](../Tripod/Probability/StrongLaw.lean) | 6 |
| [Probability.UnitLaw](../Tripod/Probability/UnitLaw.lean) | 14 |

## 2. Scalar operations on the real tripod

[LaTeX source](../paper/sections/scalars.tex)

- [Line 26](../paper/sections/scalars.tex#L26) · [`fold_short`](../Tripod/Algebra/Scalar.lean#L354), [`fold_exact`](../Tripod/Algebra/Scalar.lean#L359), [`d_nonneg`](../Tripod/Algebra/Scalar.lean#L372), [`d_zero`](../Tripod/Algebra/Scalar.lean#L47), [`d_symm`](../Tripod/Algebra/Scalar.lean#L44), [`d_triangle`](../Tripod/Algebra/Scalar.lean#L403)
- [Line 38](../paper/sections/scalars.tex#L38) · [`before_refl`](../Tripod/Algebra/Scalar.lean#L390), [`before_antisymm`](../Tripod/Algebra/Scalar.lean#L391), [`before_trans`](../Tripod/Algebra/Scalar.lean#L394), [`before_path`](../Tripod/Algebra/Scalar.lean#L396)
- [Line 52](../paper/sections/scalars.tex#L52) · [`plus`](../Tripod/Algebra/Scalar.lean#L52), [`plus_O`](../Tripod/Algebra/Scalar.lean#L62), [`O_plus`](../Tripod/Algebra/Scalar.lean#L63), [`plus_comm`](../Tripod/Algebra/Scalar.lean#L65), [`cancel`](../Tripod/Algebra/Scalar.lean#L69)
- [Line 66](../paper/sections/scalars.tex#L66) · [`pair_closed`](../Tripod/Algebra/Scalar.lean#L458), [`fold_linear`](../Tripod/Algebra/Scalar.lean#L463), [`fold_faithful`](../Tripod/Algebra/Scalar.lean#L468), [`pair_assoc`](../Tripod/Algebra/Scalar.lean#L472)
- [Line 67](../paper/sections/scalars.tex#L67) · [`fails_assoc`](../Tripod/Algebra/Scalar.lean#L72), [`fails_cancel`](../Tripod/Algebra/Scalar.lean#L78)
- [Line 114](../paper/sections/scalars.tex#L114) · [`diff_O`](../Tripod/Algebra/Scalar.lean#L85), [`diff_to_O`](../Tripod/Algebra/Scalar.lean#L100), [`diff_out`](../Tripod/Algebra/Scalar.lean#L116), [`diff_equal`](../Tripod/Algebra/Scalar.lean#L108), [`diff_in`](../Tripod/Algebra/Scalar.lean#L127), [`diff_across`](../Tripod/Algebra/Scalar.lean#L138)
- [Line 122](../paper/sections/scalars.tex#L122) · [`diff_radius`](../Tripod/Algebra/Scalar.lean#L151), [`others_two`](../Tripod/Algebra/Scalar.lean#L93), [`one_or_two`](../Tripod/Algebra/Scalar.lean#L436), [`two_iff`](../Tripod/Algebra/Scalar.lean#L420)
- [Line 159](../paper/sections/scalars.tex#L159) · [`times_comm`](../Tripod/Algebra/Scalar.lean#L172), [`times_assoc`](../Tripod/Algebra/Scalar.lean#L175), [`recip_right`](../Tripod/Algebra/Scalar.lean#L195), [`recip_left`](../Tripod/Algebra/Scalar.lean#L200), [`nonzero_product`](../Tripod/Algebra/Scalar.lean#L478)
- [Line 160](../paper/sections/scalars.tex#L160) · [`distribute`](../Tripod/Algebra/Scalar.lean#L178), [`distribute_right`](../Tripod/Algebra/Scalar.lean#L186), [`similarity`](../Tripod/Algebra/Scalar.lean#L376)
- [Line 173](../paper/sections/scalars.tex#L173) · [`division_formula`](../Tripod/Algebra/Scalar.lean#L213), [`division_iff`](../Tripod/Algebra/Scalar.lean#L205), [`unique_division`](../Tripod/Algebra/Scalar.lean#L481), [`mixed`](../Tripod/Algebra/Scalar.lean#L217)
- [Line 180](../paper/sections/scalars.tex#L180) · [`power`](../Tripod/Algebra/Scalar.lean#L230), [`power_add`](../Tripod/Algebra/Scalar.lean#L243), [`power_ray`](../Tripod/Algebra/Scalar.lean#L234), [`power_O`](../Tripod/Algebra/Scalar.lean#L240), [`cube`](../Tripod/Algebra/Scalar.lean#L305)
- [Line 196](../paper/sections/scalars.tex#L196) · [`root_iff`](../Tripod/Algebra/Scalar.lean#L261), [`roots_O`](../Tripod/Algebra/Scalar.lean#L251), [`sign_solve`](../Tripod/Algebra/Scalar.lean#L271), [`roots_single`](../Tripod/Algebra/Scalar.lean#L274), [`roots_three`](../Tripod/Algebra/Scalar.lean#L283), [`roots_none`](../Tripod/Algebra/Scalar.lean#L291)
- [Line 197](../paper/sections/scalars.tex#L197) · [`rootAt_inj`](../Tripod/Algebra/Scalar.lean#L258), [`sign_count`](../Tripod/Algebra/Scalar.lean#L484), [`square_roots`](../Tripod/Algebra/Scalar.lean#L299)
- [Line 212](../paper/sections/scalars.tex#L212) · [`quadratic`](../Tripod/Algebra/Scalar.lean#L486)

## 3. Products and matrix actions

[LaTeX source](../paper/sections/coordinates.tex)

- [Line 4](../paper/sections/coordinates.tex#L4) · [`witness`](../Tripod/Algebra/Coordinates.lean#L29)
- [Line 18](../paper/sections/coordinates.tex#L18) · [`collapse`](../Tripod/Algebra/Coordinates.lean#L133), [`real_obstruction`](../Tripod/Analysis/Metric.lean#L128), [`exp_obstruction`](../Tripod/Analysis/Metric.lean#L124)
- [Line 21](../paper/sections/coordinates.tex#L21) · [`homogeneous_maps`](../Tripod/Analysis/Functions.lean#L8), [`homogeneous_additive`](../Tripod/Analysis/Functions.lean#L20), [`homogeneous_cont`](../Tripod/Analysis/Functions.lean#L14), [`similarity`](../Tripod/Algebra/Scalar.lean#L376)
- [Line 25](../paper/sections/coordinates.tex#L25) · [`sumV`](../Tripod/Algebra/Coordinates.lean#L10), [`act`](../Tripod/Algebra/Coordinates.lean#L11), [`vector_unit`](../Tripod/Algebra/Coordinates.lean#L17), [`vector_assoc`](../Tripod/Algebra/Coordinates.lean#L19), [`vector_distrib`](../Tripod/Algebra/Coordinates.lean#L21), [`scalar_distrib`](../Tripod/Algebra/Coordinates.lean#L24), [`vector_failure`](../Tripod/Algebra/Coordinates.lean#L31)
- [Line 42](../paper/sections/coordinates.tex#L42) · [`D_zero`](../Tripod/Geometry/Euclidean.lean#L18), [`D_symm`](../Tripod/Geometry/Euclidean.lean#L13), [`D_nonneg`](../Tripod/Geometry/Euclidean.lean#L12), [`D_triangle`](../Tripod/Geometry/Euclidean.lean#L23), [`D_scale`](../Tripod/Geometry/Euclidean.lean#L48), [`D_length`](../Tripod/Geometry/Euclidean.lean#L41), [`length_scale`](../Tripod/Geometry/Euclidean.lean#L53), [`norm_triangle`](../Tripod/Geometry/Euclidean.lean#L86)
- [Line 61](../paper/sections/coordinates.tex#L61) · [`star_sum`](../Tripod/Algebra/Coordinates.lean#L42), [`star_product`](../Tripod/Algebra/Coordinates.lean#L40), [`hermitian`](../Tripod/Algebra/Coordinates.lean#L61), [`dot_scale`](../Tripod/Algebra/Coordinates.lean#L66), [`energy`](../Tripod/Algebra/Coordinates.lean#L79), [`self_dot`](../Tripod/Geometry/Euclidean.lean#L58), [`dot_bound`](../Tripod/Geometry/Euclidean.lean#L70), [`schwarz`](../Tripod/Geometry/Euclidean.lean#L80)
- [Line 70](../paper/sections/coordinates.tex#L70) · [`applyM`](../Tripod/Algebra/Coordinates.lean#L94), [`product`](../Tripod/Algebra/Coordinates.lean#L92), [`reduce_scale`](../Tripod/Algebra/Coordinates.lean#L51), [`homogeneous`](../Tripod/Algebra/Coordinates.lean#L97), [`id_left`](../Tripod/Algebra/Coordinates.lean#L112), [`id_right`](../Tripod/Algebra/Coordinates.lean#L114)
- [Line 91](../paper/sections/coordinates.tex#L91) · [`matrix_failure`](../Tripod/Algebra/Coordinates.lean#L116), [`linear_failure`](../Tripod/Algebra/Coordinates.lean#L122)

## 4. Determinants and null vectors

[LaTeX source](../paper/sections/determinants.tex)

- [Line 13](../paper/sections/determinants.tex#L13) · [`detRel_zero`](../Tripod/Algebra/Determinants.lean#L47), [`detRel_size`](../Tripod/Algebra/Determinants.lean#L50), [`detRel_radius`](../Tripod/Algebra/Determinants.lean#L53), [`detRel_bound`](../Tripod/Algebra/Determinants.lean#L56), [`detR_products`](../Tripod/Algebra/Determinants.lean#L44)
- [Line 14](../paper/sections/determinants.tex#L14) · [`detRel_identity`](../Tripod/Algebra/Determinants.lean#L61), [`detR_identity`](../Tripod/Algebra/Determinants.lean#L64), [`diff_scale`](../Tripod/Algebra/Determinants.lean#L67), [`detRel_scale`](../Tripod/Algebra/Determinants.lean#L86), [`detR_scale`](../Tripod/Algebra/Determinants.lean#L91), [`detR_swap`](../Tripod/Algebra/Determinants.lean#L95)
- [Line 28](../paper/sections/determinants.tex#L28) · [`radial_balance_iff`](../Tripod/Algebra/Determinants.lean#L124), [`avoid_two`](../Tripod/Algebra/Determinants.lean#L99), [`balanced_row`](../Tripod/Algebra/Determinants.lean#L102), [`scale_witness`](../Tripod/Algebra/Determinants.lean#L110), [`kernel_criterion`](../Tripod/Algebra/Determinants.lean#L147)
- [Line 29](../paper/sections/determinants.tex#L29) · [`detRel_implies_null`](../Tripod/Algebra/Determinants.lean#L166)
- [Line 46](../paper/sections/determinants.tex#L46) · [`paradox_null`](../Tripod/Algebra/Determinants.lean#L176), [`paradox_det`](../Tripod/Algebra/Determinants.lean#L179), [`null_vector_explicit`](../Tripod/Algebra/Determinants.lean#L236), [`opposite_units`](../Tripod/Algebra/Determinants.lean#L191), [`inverse_paradox`](../Tripod/Algebra/Determinants.lean#L200)
- [Line 56](../paper/sections/determinants.tex#L56) · [`no_kernel_determinant`](../Tripod/Algebra/Determinants.lean#L213), [`no_native_determinant`](../Tripod/Algebra/Determinants.lean#L244), [`no_relational_multiplicativity`](../Tripod/Algebra/Determinants.lean#L220)
- [Line 60](../paper/sections/determinants.tex#L60) · [`shear_regular`](../Tripod/Algebra/Determinants.lean#L253), [`shear_surjective`](../Tripod/Algebra/Determinants.lean#L256), [`shear_not_injective`](../Tripod/Algebra/Determinants.lean#L267)

## 5. Spectra of tripod matrix actions

[LaTeX source](../paper/sections/eigenvalues.tex)

- [Line 7](../paper/sections/eigenvalues.tex#L7) · [`specP`](../Tripod/Algebra/Eigenvalues.lean#L13), [`eigen_scale`](../Tripod/Algebra/Eigenvalues.lean#L26), [`zero_eigen_iff`](../Tripod/Algebra/Eigenvalues.lean#L21), [`eigen_two_iff`](../Tripod/Algebra/Eigenvalues.lean#L37), [`diag_spectrum`](../Tripod/Algebra/Eigenvalues.lean#L57)
- [Line 15](../paper/sections/eigenvalues.tex#L15) · [`anti_spectrum`](../Tripod/Algebra/Eigenvalues.lean#L70), [`swap_unique`](../Tripod/Algebra/Eigenvalues.lean#L179)
- [Line 26](../paper/sections/eigenvalues.tex#L26) · [`reduce_one`](../Tripod/Algebra/Eigenvalues.lean#L96), [`select_action`](../Tripod/Algebra/Eigenvalues.lean#L109), [`shift_rec`](../Tripod/Algebra/Eigenvalues.lean#L124), [`shift_spectrum`](../Tripod/Algebra/Eigenvalues.lean#L135), [`shift_action`](../Tripod/Algebra/Eigenvalues.lean#L162), [`shift_matrix_spectrum`](../Tripod/Algebra/Eigenvalues.lean#L171)
- [Line 29](../paper/sections/eigenvalues.tex#L29) · [`roots_single`](../Tripod/Algebra/Scalar.lean#L274), [`roots_three`](../Tripod/Algebra/Scalar.lean#L283), [`roots_none`](../Tripod/Algebra/Scalar.lean#L291), [`spectrum_empty`](../Tripod/Algebra/Eigenvalues.lean#L175)
- [Line 52](../paper/sections/eigenvalues.tex#L52) · [`sum_ray_iff`](../Tripod/Algebra/Scalar.lean#L340), [`fold_product`](../Tripod/Algebra/Scalar.lean#L344), [`row_ray_iff`](../Tripod/Algebra/Scalar.lean#L348), [`full_support_iff`](../Tripod/Algebra/SpectralReduction.lean#L33), [`spectral_reduction`](../Tripod/Algebra/SpectralReduction.lean#L50)
- [Line 59](../paper/sections/eigenvalues.tex#L59) · [`positivePair_iff`](../Tripod/Algebra/SpectralReduction.lean#L24), [`block_polynomial`](../Tripod/Algebra/SpectralReduction.lean#L77), [`positive_test`](../Tripod/Algebra/SpectralReduction.lean#L87)
- [Line 66](../paper/sections/eigenvalues.tex#L66) · [`eigen_root`](../Tripod/Algebra/SpectralReduction.lean#L116), [`six_quadratics`](../Tripod/Algebra/SpectralReduction.lean#L126), [`candidate_rule`](../Tripod/Algebra/SpectralReduction.lean#L162), [`candidates_bound`](../Tripod/Algebra/SpectralReduction.lean#L155), [`spectrum_subset`](../Tripod/Algebra/SpectralReduction.lean#L175), [`spectrum_bound`](../Tripod/Algebra/SpectralReduction.lean#L188)
- [Line 75](../paper/sections/eigenvalues.tex#L75) · [`fold_label`](../Tripod/Algebra/Scalar.lean#L326), [`fold_off`](../Tripod/Algebra/Scalar.lean#L329), [`fold_pos_label`](../Tripod/Algebra/Scalar.lean#L332), [`spectral_product`](../Tripod/Algebra/SpectralGaps.lean#L31), [`spectrum_triangular`](../Tripod/Algebra/SpectralGaps.lean#L96), [`row_solve`](../Tripod/Algebra/SpectrumExistence.lean#L12), [`triangular_spectrum`](../Tripod/Algebra/SpectrumExistence.lean#L21)
- [Line 78](../paper/sections/eigenvalues.tex#L78) · [`crossSize`](../Tripod/Algebra/SpectralGaps.lean#L12), [`leftGap`](../Tripod/Algebra/SpectralGaps.lean#L14), [`rightGap`](../Tripod/Algebra/SpectralGaps.lean#L15), [`upperSpectrum`](../Tripod/Algebra/SpectralGaps.lean#L20), [`lowerSpectrum`](../Tripod/Algebra/SpectralGaps.lean#L23), [`mixedSpectrum`](../Tripod/Algebra/SpectralGaps.lean#L26), [`spectral_partition`](../Tripod/Algebra/SpectralGaps.lean#L39)
- [Line 97](../paper/sections/eigenvalues.tex#L97) · [`aligned`](../Tripod/Algebra/SpectralGaps.lean#L17), [`spectral_signs`](../Tripod/Algebra/SpectralGaps.lean#L56), [`upper_aligned`](../Tripod/Algebra/SpectralGaps.lean#L82), [`mixed_unaligned`](../Tripod/Algebra/SpectralGaps.lean#L88), [`gap_labels`](../Tripod/Algebra/SpectrumExistence.lean#L44), [`match_gap`](../Tripod/Algebra/SpectrumExistence.lean#L60), [`gap_sufficient`](../Tripod/Algebra/SpectrumExistence.lean#L67), [`gap_criterion`](../Tripod/Algebra/SpectrumExistence.lean#L102)
- [Line 108](../paper/sections/eigenvalues.tex#L108) · [`upper_quadratic`](../Tripod/Algebra/SpectrumExistence.lean#L117), [`lower_quadratic`](../Tripod/Algebra/SpectrumExistence.lean#L142), [`mixed_quadratic`](../Tripod/Algebra/SpectrumExistence.lean#L156), [`upper_exists`](../Tripod/Algebra/SpectrumExistence.lean#L167), [`lower_exists`](../Tripod/Algebra/SpectrumExistence.lean#L183), [`mixed_exists`](../Tripod/Algebra/SpectrumExistence.lean#L206), [`spectrum_nonempty`](../Tripod/Algebra/SpectrumExistence.lean#L230)
- [Line 124](../paper/sections/eigenvalues.tex#L124) · [`gap_equation_unique`](../Tripod/Algebra/SpectrumBound.lean#L14), [`upper_product`](../Tripod/Algebra/SpectrumBound.lean#L26), [`upper_bound`](../Tripod/Algebra/SpectrumBound.lean#L30), [`lower_nonzero`](../Tripod/Algebra/SpectrumBound.lean#L38), [`lower_bound`](../Tripod/Algebra/SpectrumBound.lean#L56), [`lower_det`](../Tripod/Algebra/SpectrumBound.lean#L71), [`upper_label`](../Tripod/Algebra/SpectrumBound.lean#L89)
- [Line 125](../paper/sections/eigenvalues.tex#L125) · [`mixed_product`](../Tripod/Algebra/SpectrumBound.lean#L76), [`mixed_label`](../Tripod/Algebra/SpectrumBound.lean#L80), [`mixed_trace_pos`](../Tripod/Algebra/SpectrumBound.lean#L97), [`mixed_single_label`](../Tripod/Algebra/SpectrumBound.lean#L107), [`mixed_unique`](../Tripod/Algebra/SpectrumBound.lean#L113), [`mixed_ray_bound`](../Tripod/Algebra/SpectrumBound.lean#L130), [`mixed_bound`](../Tripod/Algebra/SpectrumBound.lean#L144), [`mixed_outer_bound`](../Tripod/Algebra/SpectrumBound.lean#L159), [`spectrum_bound_three`](../Tripod/Algebra/SpectrumBound.lean#L179), [`spectrum_bound_sharp`](../Tripod/Algebra/SpectrumBound.lean#L198), [`spectrum_size`](../Tripod/Algebra/SpectrumExistence.lean#L242), [`spectrum_all_sizes`](../Tripod/Algebra/SpectrumExistence.lean#L246)
- [Line 176](../paper/sections/eigenvalues.tex#L176) · [`threeMatrix_vectors`](../Tripod/Algebra/SpectralReduction.lean#L196), [`threeMatrix_excludes_eight`](../Tripod/Algebra/SpectralReduction.lean#L207), [`threeMatrix_spectrum`](../Tripod/Algebra/SpectralReduction.lean#L218)

## 6. Differential calculus on products of tripods

[LaTeX source](../paper/sections/calculus.tex)

- [Line 14](../paper/sections/calculus.tex#L14) · [`radii_chart`](../Tripod/Analysis/Chambers.lean#L22), [`chart_covers`](../Tripod/Analysis/Chambers.lean#L25), [`chart_gluing`](../Tripod/Analysis/Chambers.lean#L31), [`chart_distance_sq`](../Tripod/Analysis/Chambers.lean#L63), [`charts_continuous_iff`](../Tripod/Analysis/Chambers.lean#L147)
- [Line 24](../paper/sections/calculus.tex#L24) · [`orthant_unique`](../Tripod/Analysis/Chambers.lean#L81), [`HasChartDeriv.unique`](../Tripod/Analysis/Chambers.lean#L94), [`HasChartDeriv.interior`](../Tripod/Analysis/Chambers.lean#L97), [`HasChartDeriv.add`](../Tripod/Analysis/Chambers.lean#L170)
- [Line 25](../paper/sections/calculus.tex#L25) · [`HasChartDeriv.mul`](../Tripod/Analysis/Chambers.lean#L174), [`HasChartDeriv.post`](../Tripod/Analysis/Chambers.lean#L101), [`HasChartDeriv.pullback`](../Tripod/Analysis/Chambers.lean#L106)
- [Line 34](../paper/sections/calculus.tex#L34) · [`HasChartDeriv.outgoing`](../Tripod/Analysis/Chambers.lean#L112), [`HasChartDeriv.face`](../Tripod/Analysis/Chambers.lean#L122), [`HasChartDeriv.min_nonneg`](../Tripod/Analysis/Chambers.lean#L136), [`HasChartDeriv.interior_min`](../Tripod/Analysis/Chambers.lean#L179)
- [Line 52](../paper/sections/calculus.tex#L52) · [`square_fold`](../Tripod/Analysis/Chambers.lean#L48), [`chart_distance_to`](../Tripod/Analysis/Chambers.lean#L71), [`pairing_apply`](../Tripod/Analysis/Gradients.lean#L16), [`pairing_basis`](../Tripod/Analysis/Gradients.lean#L19), [`square_differential`](../Tripod/Analysis/Gradients.lean#L33)
- [Line 53](../paper/sections/calculus.tex#L53) · [`square_hessian`](../Tripod/Analysis/Gradients.lean#L46), [`hessian_form`](../Tripod/Analysis/Gradients.lean#L50), [`hessian_pos`](../Tripod/Analysis/Gradients.lean#L54), [`square_taylor`](../Tripod/Analysis/Gradients.lean#L62)
- [Line 69](../paper/sections/calculus.tex#L69) · [`project_fixed`](../Tripod/Analysis/Gradients.lean#L80), [`projection_bound`](../Tripod/Analysis/Gradients.lean#L89), [`projection_optimal`](../Tripod/Analysis/Gradients.lean#L102), [`project_short`](../Tripod/Analysis/Gradients.lean#L112)
- [Line 89](../paper/sections/calculus.tex#L89) · [`chart_action_iff`](../Tripod/Analysis/Jacobians.lean#L49), [`cell_open`](../Tripod/Analysis/Jacobians.lean#L60), [`cell_action`](../Tripod/Analysis/Jacobians.lean#L66), [`cell_derivative`](../Tripod/Analysis/Jacobians.lean#L74), [`cell_jacobian`](../Tripod/Analysis/Jacobians.lean#L80), [`cell_bijection`](../Tripod/Analysis/Jacobians.lean#L103)
- [Line 92](../paper/sections/calculus.tex#L92) · [`eigen_jacobian`](../Tripod/Analysis/Jacobians.lean#L85)
- [Line 102](../paper/sections/calculus.tex#L102) · [`paradox_block`](../Tripod/Analysis/Jacobians.lean#L118), [`paradox_jacobian`](../Tripod/Analysis/Jacobians.lean#L122), [`shear_abs`](../Tripod/Analysis/Jacobians.lean#L132), [`shear_cusp`](../Tripod/Analysis/Jacobians.lean#L138)

## 7. Ordered series and exponential maps

[LaTeX source](../paper/sections/series.tex)

- [Line 17](../paper/sections/series.tex#L17) · [`half_iso`](../Tripod/Analysis/Metric.lean#L74), [`all_rays`](../Tripod/Analysis/Metric.lean#L80), [`complete_tripod`](../Tripod/Analysis/Metric.lean#L87), [`fold_cont`](../Tripod/Analysis/Metric.lean#L107), [`radius_cont`](../Tripod/Analysis/Metric.lean#L23), [`translation_short`](../Tripod/Analysis/Functions.lean#L43)
- [Line 18](../paper/sections/series.tex#L18) · [`sum_bound`](../Tripod/Analysis/Functions.lean#L60), [`product_bound`](../Tripod/Analysis/Functions.lean#L25), [`continuous_sum`](../Tripod/Analysis/Functions.lean#L66), [`continuous_product`](../Tripod/Analysis/Functions.lean#L30), [`powers_cont`](../Tripod/Analysis/Functions.lean#L76), [`polynomial_cont`](../Tripod/Analysis/Functions.lean#L81)
- [Line 36](../paper/sections/series.tex#L36) · [`partials`](../Tripod/Analysis/Series.lean#L13), [`step_distance`](../Tripod/Analysis/Series.lean#L10), [`prefix_bound`](../Tripod/Analysis/Series.lean#L25), [`series_limit`](../Tripod/Analysis/Series.lean#L17)
- [Line 43](../paper/sections/series.tex#L43) · [`growth_cont`](../Tripod/Analysis/Metric.lean#L136), [`growth_pos`](../Tripod/Analysis/Metric.lean#L137), [`growth_pair`](../Tripod/Analysis/Metric.lean#L138), [`growth_log`](../Tripod/Analysis/Metric.lean#L141), [`growth_separates`](../Tripod/Analysis/Metric.lean#L142), [`radial_log`](../Tripod/Analysis/Metric.lean#L147)
- [Line 52](../paper/sections/series.tex#L52) · [`growth_ray`](../Tripod/Analysis/Metric.lean#L159), [`unit_growth`](../Tripod/Analysis/Metric.lean#L165), [`outward_deriv`](../Tripod/Analysis/Metric.lean#L182), [`growth_integral`](../Tripod/Analysis/Metric.lean#L173), [`outgoing_sum`](../Tripod/Analysis/Metric.lean#L189)
- [Line 68](../paper/sections/series.tex#L68) · [`term_size`](../Tripod/Analysis/Series.lean#L48), [`exp_exists`](../Tripod/Analysis/Series.lean#L52), [`size_limit`](../Tripod/Analysis/Series.lean#L61), [`exp_error`](../Tripod/Analysis/Series.lean#L67), [`prefix_cont`](../Tripod/Analysis/Functions.lean#L86), [`expP_cont`](../Tripod/Analysis/Functions.lean#L89)
- [Line 78](../paper/sections/series.tex#L78) · [`origin_exp`](../Tripod/Analysis/Series.lean#L75), [`pos_exp`](../Tripod/Analysis/Series.lean#L81), [`e_value`](../Tripod/Analysis/Series.lean#L106), [`e_limit`](../Tripod/Analysis/Metric.lean#L155), [`e_bounds`](../Tripod/Analysis/Metric.lean#L153)
- [Line 111](../paper/sections/series.tex#L111) · [`negative_prefix`](../Tripod/Analysis/Series.lean#L108), [`negative_exp`](../Tripod/Analysis/Series.lean#L113), [`series_not_exp_law`](../Tripod/Analysis/Series.lean#L132)

## 8. The unit circle and trigonometric coordinates

[LaTeX source](../paper/sections/circle.tex)

- [Line 17](../paper/sections/circle.tex#L17) · [`unit_points`](../Tripod/Geometry/Circle.lean#L14), [`unit_separation`](../Tripod/Geometry/Circle.lean#L16), [`arc_cont`](../Tripod/Geometry/Circle.lean#L22), [`arc_unit`](../Tripod/Geometry/Circle.lean#L33), [`covers`](../Tripod/Geometry/Circle.lean#L42), [`angle_unique`](../Tripod/Geometry/Circle.lean#L58), [`interior_unique`](../Tripod/Geometry/Circle.lean#L66)
- [Line 18](../paper/sections/circle.tex#L18) · [`arc_start`](../Tripod/Geometry/Circle.lean#L24), [`arc_end`](../Tripod/Geometry/Circle.lean#L25), [`endpoints`](../Tripod/Geometry/Circle.lean#L74), [`arc_count`](../Tripod/Geometry/Circle.lean#L77)
- [Line 52](../paper/sections/circle.tex#L52) · [`chart_distance`](../Tripod/Geometry/Circle.lean#L79)
- [Line 55](../paper/sections/circle.tex#L55) · [`chart_derivatives`](../Tripod/Geometry/Circle.lean#L88), [`speed_one`](../Tripod/Geometry/Circle.lean#L93), [`arc_length`](../Tripod/Geometry/Circle.lean#L96), [`arc_areas`](../Tripod/Geometry/Circle.lean#L98), [`graph_length`](../Tripod/Geometry/Routes.lean#L123), [`pi_bounds`](../Tripod/Geometry/Circle.lean#L20)
- [Line 97](../paper/sections/circle.tex#L97) · [`Route.join`](../Tripod/Geometry/Routes.lean#L37), [`Route.reverse`](../Tripod/Geometry/Routes.lean#L27), [`Route.wave_cont`](../Tripod/Geometry/Routes.lean#L66), [`Route.wave_period`](../Tripod/Geometry/Routes.lean#L71), [`Route.trig`](../Tripod/Geometry/Routes.lean#L88)
- [Line 98](../paper/sections/circle.tex#L98) · [`four_period`](../Tripod/Geometry/Routes.lean#L94), [`six_period`](../Tripod/Geometry/Routes.lean#L99), [`six_at_two_pi`](../Tripod/Geometry/Routes.lean#L105), [`six_not_two_pi`](../Tripod/Geometry/Routes.lean#L115)

## 9. Kirchhoff conditions on the tripod

[LaTeX source](../paper/sections/junction.tex)

- [Line 18](../paper/sections/junction.tex#L18) · [`flux`](../Tripod/Analysis/Junction.lean#L10), [`balanced_iff`](../Tripod/Analysis/Junction.lean#L16), [`mode_cont`](../Tripod/Analysis/Junction.lean#L56), [`mode_ray`](../Tripod/Analysis/Junction.lean#L63), [`profile_deriv`](../Tripod/Analysis/Junction.lean#L75), [`harmonic`](../Tripod/Analysis/Junction.lean#L81), [`mode_derivative`](../Tripod/Analysis/Junction.lean#L86)
- [Line 33](../paper/sections/junction.tex#L33) · [`scatter_formula`](../Tripod/Analysis/Junction.lean#L23), [`scatter_total`](../Tripod/Analysis/Junction.lean#L25), [`scatter_twice`](../Tripod/Analysis/Junction.lean#L27), [`scatter_const`](../Tripod/Analysis/Junction.lean#L29), [`scatter_balanced`](../Tripod/Analysis/Junction.lean#L31)
- [Line 34](../paper/sections/junction.tex#L34) · [`conserved`](../Tripod/Analysis/Junction.lean#L35), [`decompose`](../Tripod/Analysis/Junction.lean#L37), [`continuity_rule`](../Tripod/Analysis/Junction.lean#L43), [`flux_rule`](../Tripod/Analysis/Junction.lean#L46)

## 10. Length measure and integration

[LaTeX source](../paper/sections/integration.tex)

- [Line 7](../paper/sections/integration.tex#L7) · [`compact_closed_ball`](../Tripod/Measure/Length.lean#L14), [`rayLength_apply`](../Tripod/Measure/Length.lean#L32), [`length_apply`](../Tripod/Measure/Length.lean#L37), [`length_singleton`](../Tripod/Measure/Length.lean#L41)
- [Line 19](../paper/sections/integration.tex#L19) · [`branch_distance_formula`](../Tripod/Measure/Length.lean#L53), [`ball_preimage`](../Tripod/Measure/Length.lean#L59), [`ray_ball`](../Tripod/Measure/Length.lean#L69), [`length_ball`](../Tripod/Measure/Length.lean#L78), [`length_ball_root`](../Tripod/Measure/Length.lean#L100)
- [Line 31](../paper/sections/integration.tex#L31) · [`integrable_length_iff`](../Tripod/Measure/Integral.lean#L11), [`length_integral`](../Tripod/Measure/Integral.lean#L18), [`root_ball_restrict`](../Tripod/Measure/Integral.lean#L26), [`length_integral_ball`](../Tripod/Measure/Integral.lean#L41)
- [Line 32](../paper/sections/integration.tex#L32) · [`continuous_integrable_ball`](../Tripod/Measure/Integral.lean#L53), [`radial_integral`](../Tripod/Measure/Integral.lean#L58), [`radial_derivative`](../Tripod/Measure/Integral.lean#L73), [`radial_moment`](../Tripod/Measure/Integral.lean#L68)
- [Line 39](../paper/sections/integration.tex#L39) · [`star_FTC`](../Tripod/Measure/Integral.lean#L82)
- [Line 49](../paper/sections/integration.tex#L49) · [`StarField`](../Tripod/Measure/Green.lean#L14), [`starPair_integral`](../Tripod/Measure/Green.lean#L106), [`energyPair`](../Tripod/Measure/Green.lean#L36), [`laplacePair`](../Tripod/Measure/Green.lean#L37)
- [Line 66](../paper/sections/integration.tex#L66) · [`green_identity`](../Tripod/Measure/Green.lean#L40), [`green_boundary`](../Tripod/Measure/Green.lean#L52), [`energyPair_symm`](../Tripod/Measure/Green.lean#L57), [`laplace_symmetric`](../Tripod/Measure/Green.lean#L65), [`energyPair_nonneg`](../Tripod/Measure/Green.lean#L69)
- [Line 67](../paper/sections/integration.tex#L67) · [`laplace_eigen_pair`](../Tripod/Measure/Green.lean#L77), [`laplace_orthogonal`](../Tripod/Measure/Green.lean#L89), [`rayleigh_quotient`](../Tripod/Measure/Green.lean#L96), [`laplace_nonneg`](../Tripod/Measure/Green.lean#L101)
- [Line 72](../paper/sections/integration.tex#L72) · [`harmonic_first`](../Tripod/Measure/Green.lean#L123), [`harmonic_second`](../Tripod/Measure/Green.lean#L128), [`oscillation_equation`](../Tripod/Measure/Green.lean#L144), [`oscillation_flux`](../Tripod/Measure/Green.lean#L149)
- [Line 73](../paper/sections/integration.tex#L73) · [`symmetric_mode`](../Tripod/Measure/Green.lean#L153), [`balanced_mode`](../Tripod/Measure/Green.lean#L159), [`distinct_modes`](../Tripod/Measure/Green.lean#L165)

## 11. Area on the product of two tripods

[LaTeX source](../paper/sections/area.tex)

- [Line 9](../paper/sections/area.tex#L9) · [`box_area`](../Tripod/Measure/Area.lean#L17), [`tripod_fubini`](../Tripod/Measure/Area.lean#L23), [`quadrant_fubini`](../Tripod/Measure/Area.lean#L28)
- [Line 27](../paper/sections/area.tex#L27) · [`disc_measurable`](../Tripod/Measure/Area.lean#L41), [`disc_iff`](../Tripod/Measure/Area.lean#L45), [`disc_slice`](../Tripod/Measure/Area.lean#L49), [`disc_finite`](../Tripod/Measure/Area.lean#L55), [`slice_integral`](../Tripod/Measure/Area.lean#L64)
- [Line 28](../paper/sections/area.tex#L28) · [`quarter_unit`](../Tripod/Measure/Area.lean#L73), [`quarter_area`](../Tripod/Measure/Area.lean#L85), [`disc_area_real`](../Tripod/Measure/Area.lean#L98), [`disc_area`](../Tripod/Measure/Area.lean#L112), [`disc_derivative`](../Tripod/Measure/Area.lean#L116), [`area_derivative_unit`](../Tripod/Measure/Area.lean#L124)
- [Line 29](../paper/sections/area.tex#L29) · [`radius_level_null`](../Tripod/Measure/Area.lean#L128), [`circle_area_zero`](../Tripod/Measure/Area.lean#L136)
- [Line 41](../paper/sections/area.tex#L41) · [`cell_image_volume`](../Tripod/Measure/Area.lean#L150), [`cell_change_variables`](../Tripod/Measure/Area.lean#L160)

## 12. Fréchet means and probability on the tripod

[LaTeX source](../paper/sections/probability.tex)

- [Line 18](../paper/sections/probability.tex#L18) · [`feasible`](../Tripod/Probability/Folds.lean#L11), [`fold_pair`](../Tripod/Algebra/Scalar.lean#L320), [`finiteFirst`](../Tripod/Probability/Expectation.lean#L13), [`moments`](../Tripod/Probability/Expectation.lean#L19), [`moments_feasible`](../Tripod/Probability/Expectation.lean#L41), [`feasible.unique`](../Tripod/Probability/Folds.lean#L17), [`baryPoint`](../Tripod/Probability/Folds.lean#L23), [`bary_active`](../Tripod/Probability/Folds.lean#L35), [`bary_origin`](../Tripod/Probability/Folds.lean#L28), [`meanP`](../Tripod/Probability/Expectation.lean#L22), [`mean_active`](../Tripod/Probability/Expectation.lean#L49), [`mean_origin`](../Tripod/Probability/Expectation.lean#L46)
- [Line 45](../paper/sections/probability.tex#L45) · [`fold_square`](../Tripod/Algebra/Scalar.lean#L323), [`square_distance`](../Tripod/Probability/Folds.lean#L13), [`square_expansion`](../Tripod/Probability/Expectation.lean#L86), [`centered_expansion`](../Tripod/Probability/Expectation.lean#L95), [`finiteFirst.centered_loss`](../Tripod/Probability/Expectation.lean#L99), [`centered_formula`](../Tripod/Probability/Expectation.lean#L106), [`score_bary`](../Tripod/Probability/Folds.lean#L87), [`score_gap`](../Tripod/Probability/Folds.lean#L95), [`centered_inequality`](../Tripod/Probability/Expectation.lean#L114), [`centered_minimizer`](../Tripod/Probability/Expectation.lean#L119), [`centered_exists_unique`](../Tripod/Probability/Expectation.lean#L124)
- [Line 46](../paper/sections/probability.tex#L46) · [`finiteSecond`](../Tripod/Probability/Expectation.lean#L16), [`finiteSecond.first`](../Tripod/Probability/Expectation.lean#L78), [`finiteSecond.loss`](../Tripod/Probability/Expectation.lean#L90), [`risk_ray`](../Tripod/Probability/Expectation.lean#L139), [`variance_identity`](../Tripod/Probability/Expectation.lean#L147), [`variance_inequality`](../Tripod/Probability/Expectation.lean#L151), [`frechet_minimizer`](../Tripod/Probability/Expectation.lean#L156), [`frechet_exists_unique`](../Tripod/Probability/Expectation.lean#L161)
- [Line 52](../paper/sections/probability.tex#L52) · [`variance_zero_iff`](../Tripod/Probability/Expectation.lean#L166), [`metric_chebyshev`](../Tripod/Probability/Expectation.lean#L174)
- [Line 68](../paper/sections/probability.tex#L68) · [`bary_fold`](../Tripod/Probability/Folds.lean#L43), [`bary_majorizes`](../Tripod/Probability/Folds.lean#L55), [`bary_radius_upper`](../Tripod/Probability/Folds.lean#L58), [`bary_radius_le`](../Tripod/Probability/Folds.lean#L61), [`bary_radius_difference`](../Tripod/Probability/Folds.lean#L69), [`bary_lipschitz`](../Tripod/Probability/Folds.lean#L74), [`mean_radius_bound`](../Tripod/Probability/Expectation.lean#L52), [`distance_integrable`](../Tripod/Probability/Expectation.lean#L58), [`moments_coupling`](../Tripod/Probability/Expectation.lean#L66), [`mean_contraction`](../Tripod/Probability/Expectation.lean#L73)
- [Line 73](../paper/sections/probability.tex#L73) · [`probWeights`](../Tripod/Probability/UnitLaw.lean#L14), [`unitLaw`](../Tripod/Probability/UnitLaw.lean#L11), [`unitLaw_probability`](../Tripod/Probability/UnitLaw.lean#L18), [`integrable_unitLaw`](../Tripod/Probability/UnitLaw.lean#L24), [`integral_unitLaw`](../Tripod/Probability/UnitLaw.lean#L28), [`unitLaw_second`](../Tripod/Probability/UnitLaw.lean#L36), [`unitLaw_moments`](../Tripod/Probability/UnitLaw.lean#L39), [`unitLaw_origin`](../Tripod/Probability/UnitLaw.lean#L49), [`unitLaw_active`](../Tripod/Probability/UnitLaw.lean#L57), [`unitLaw_variance`](../Tripod/Probability/UnitLaw.lean#L63), [`uniform_unit_mean`](../Tripod/Probability/UnitLaw.lean#L74), [`uniform_unit_variance`](../Tripod/Probability/UnitLaw.lean#L77)
- [Line 86](../paper/sections/probability.tex#L86) · [`sampleFolds`](../Tripod/Probability/Samples.lean#L10), [`sampleMean`](../Tripod/Probability/Samples.lean#L13), [`sampleRisk`](../Tripod/Probability/Samples.lean#L15), [`sample_feasible`](../Tripod/Probability/Samples.lean#L18), [`sample_risk_formula`](../Tripod/Probability/Samples.lean#L24), [`sample_variance_gap`](../Tripod/Probability/Samples.lean#L33), [`sample_minimizer`](../Tripod/Probability/Samples.lean#L38), [`sample_contraction`](../Tripod/Probability/Samples.lean#L43), [`sample_continuous`](../Tripod/Probability/Samples.lean#L66), [`empirical_measurable`](../Tripod/Probability/StrongLaw.lean#L21)
- [Line 99](../paper/sections/probability.tex#L99) · [`empiricalMean`](../Tripod/Probability/StrongLaw.lean#L15), [`empiricalFold`](../Tripod/Probability/StrongLaw.lean#L18), [`bary_tendsto`](../Tripod/Probability/Samples.lean#L53), [`bary_clipped`](../Tripod/Probability/Samples.lean#L75), [`fold_strong_law`](../Tripod/Probability/StrongLaw.lean#L31), [`tripod_strong_law`](../Tripod/Probability/StrongLaw.lean#L40), [`sticky_strong_law`](../Tripod/Probability/StrongLaw.lean#L45), [`active_strong_law`](../Tripod/Probability/StrongLaw.lean#L53), [`clipped_strong_law`](../Tripod/Probability/StrongLaw.lean#L62)
- [Line 116](../paper/sections/probability.tex#L116) · [`pairVariance`](../Tripod/Probability/UnitLaw.lean#L83), [`unitLaw_risk`](../Tripod/Probability/UnitLaw.lean#L86), [`unitLaw_pair`](../Tripod/Probability/UnitLaw.lean#L93), [`uniform_unit_pair`](../Tripod/Probability/UnitLaw.lean#L103)
- [Line 131](../paper/sections/probability.tex#L131) · [`single_fold_comparison`](../Tripod/Probability/Comparison.lean#L169)
- [Line 139](../paper/sections/probability.tex#L139) · [`rayShare`](../Tripod/Probability/Comparison.lean#L16), [`firstOnRay`](../Tripod/Probability/Comparison.lean#L91), [`directional_linear`](../Tripod/Probability/Comparison.lean#L21), [`directional_cont`](../Tripod/Probability/Comparison.lean#L32), [`directional_energy`](../Tripod/Probability/Comparison.lean#L37), [`directional_lower`](../Tripod/Probability/Comparison.lean#L41), [`triangle_directions`](../Tripod/Probability/Comparison.lean#L54), [`directional_mean`](../Tripod/Probability/Comparison.lean#L101), [`moments_from_rays`](../Tripod/Probability/Comparison.lean#L111), [`centered_directions`](../Tripod/Probability/Comparison.lean#L123), [`directional_average`](../Tripod/Probability/Comparison.lean#L140), [`planar_sample_bound`](../Tripod/Probability/Comparison.lean#L149), [`comparison_observables`](../Tripod/Probability/Comparison.lean#L182)
- [Line 166](../paper/sections/probability.tex#L166) · [`avgReal_mean`](../Tripod/Probability/FiniteSample.lean#L18), [`avgReal_memLp`](../Tripod/Probability/FiniteSample.lean#L28), [`avgReal_variance`](../Tripod/Probability/FiniteSample.lean#L34), [`observable_memLp`](../Tripod/Probability/FiniteSample.lean#L49), [`observable_error`](../Tripod/Probability/FiniteSample.lean#L60), [`comparison_variances`](../Tripod/Probability/FiniteSample.lean#L79), [`empirical_risk_bound`](../Tripod/Probability/FiniteSample.lean#L98), [`empirical_chebyshev`](../Tripod/Probability/FiniteSample.lean#L116)
- [Line 167](../paper/sections/probability.tex#L167) · [`fold_pair_zero`](../Tripod/Probability/FiniteSample.lean#L130), [`bary_on_line`](../Tripod/Probability/FiniteSample.lean#L139), [`sample_on_line`](../Tripod/Probability/FiniteSample.lean#L143), [`moments_on_line`](../Tripod/Probability/FiniteSample.lean#L149), [`line_variance`](../Tripod/Probability/FiniteSample.lean#L159), [`empirical_risk_line`](../Tripod/Probability/FiniteSample.lean#L172)
