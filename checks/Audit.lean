module

import Tripod

-- Tripod/Algebra/AdditiveDeterminant.lean
#print axioms Tripod.active_permutation
#print axioms Tripod.additive_surjective_of_full
#print axioms Tripod.mapRadii_id
#print axioms Tripod.mapDet_id
#print axioms Tripod.mapDet_comp
#print axioms Tripod.mapDet_ne_of_surjective
#print axioms Tripod.full_of_mapDet_ne
#print axioms Tripod.mapDet_ne_iff
#print axioms Tripod.mapDet_injective_iff
#print axioms Tripod.mapDet_surjective_iff
#print axioms Tripod.mapDet_kernel_iff
#print axioms Tripod.mapDet_two
#print axioms Tripod.additive_inverse
#print axioms Tripod.linear_inverse
#print axioms Tripod.linear_permutation
#print axioms Tripod.mapDet_product

-- Tripod/Algebra/AdditiveRows.lean
#print axioms Tripod.axis_decomposition
#print axioms Tripod.axis_sum
#print axioms Tripod.axis_act
#print axioms Tripod.axis_off_assoc
#print axioms Tripod.right_nucleus
#print axioms Tripod.axis_additive
#print axioms Tripod.vanishes_off_axis
#print axioms Tripod.row_factors
#print axioms Tripod.unique_active_axis
#print axioms Tripod.row_origin
#print axioms Tripod.row_zero_finite_support
#print axioms Tripod.row_zero
#print axioms Tripod.additive_row_classification

-- Tripod/Algebra/Coordinates.lean
#print axioms Tripod.vector_comm
#print axioms Tripod.vector_zero
#print axioms Tripod.vector_unit
#print axioms Tripod.vector_assoc
#print axioms Tripod.vector_distrib
#print axioms Tripod.scalar_distrib
#print axioms Tripod.witness
#print axioms Tripod.vector_failure
#print axioms Tripod.star_twice
#print axioms Tripod.star_product
#print axioms Tripod.star_sum
#print axioms Tripod.reduce_scale
#print axioms Tripod.reduce_star
#print axioms Tripod.hermitian
#print axioms Tripod.dot_scale
#print axioms Tripod.pos_add
#print axioms Tripod.energy
#print axioms Tripod.homogeneous
#print axioms Tripod.id_left
#print axioms Tripod.id_right
#print axioms Tripod.matrix_failure
#print axioms Tripod.linear_failure
#print axioms Tripod.collapse

-- Tripod/Algebra/Determinants.lean
#print axioms Tripod.mult₂_apply
#print axioms Tripod.sum_zero_radii
#print axioms Tripod.detR_formula
#print axioms Tripod.detR_products
#print axioms Tripod.detRel_zero
#print axioms Tripod.detRel_size
#print axioms Tripod.detRel_radius
#print axioms Tripod.detRel_bound
#print axioms Tripod.detRel_identity
#print axioms Tripod.detR_identity
#print axioms Tripod.diff_scale
#print axioms Tripod.detRel_scale
#print axioms Tripod.detR_scale
#print axioms Tripod.detR_swap
#print axioms Tripod.avoid_two
#print axioms Tripod.balanced_row
#print axioms Tripod.scale_witness
#print axioms Tripod.radial_balance_iff
#print axioms Tripod.kernel_criterion
#print axioms Tripod.detRel_implies_null
#print axioms Tripod.paradox_null
#print axioms Tripod.paradox_det
#print axioms Tripod.mm_right_scale
#print axioms Tripod.mm_left_scale
#print axioms Tripod.opposite_units
#print axioms Tripod.diagonal_two
#print axioms Tripod.inverse_paradox
#print axioms Tripod.no_kernel_determinant
#print axioms Tripod.no_relational_multiplicativity
#print axioms Tripod.null_vector_explicit
#print axioms Tripod.no_native_determinant
#print axioms Tripod.shear_regular
#print axioms Tripod.shear_surjective
#print axioms Tripod.shear_not_injective

-- Tripod/Algebra/DistributiveProducts.lean
#print axioms Tripod.times_biadditive
#print axioms Tripod.times_unital
#print axioms Tripod.square_reflection
#print axioms Tripod.product_unique
#print axioms Tripod.product_axioms
#print axioms Tripod.twist_unit
#print axioms Tripod.twist_twice
#print axioms Tripod.twist_additive
#print axioms Tripod.additive_twist
#print axioms Tripod.biadditive_zero
#print axioms Tripod.biadditive_normalization
#print axioms Tripod.biadditive_classification
#print axioms Tripod.covered_by_pair
#print axioms Tripod.addition_axiom
#print axioms Tripod.scalar_characterization

-- Tripod/Algebra/Eigenvalues.lean
#print axioms Tripod.right_cancel_point
#print axioms Tripod.zero_eigen_iff
#print axioms Tripod.eigen_scale
#print axioms Tripod.col_ne_zero
#print axioms Tripod.eigen_two_iff
#print axioms Tripod.diag_spectrum
#print axioms Tripod.anti_spectrum
#print axioms Tripod.reduce_one
#print axioms Tripod.select_action
#print axioms Tripod.shift_step
#print axioms Tripod.shift_last
#print axioms Tripod.shift_rec
#print axioms Tripod.shift_spectrum
#print axioms Tripod.shift_action
#print axioms Tripod.shift_matrix_spectrum
#print axioms Tripod.spectrum_empty
#print axioms Tripod.swap_unique

-- Tripod/Algebra/LinearMaps.lean
#print axioms Tripod.additive_components
#print axioms Tripod.additive_columns
#print axioms Tripod.reduce_zeros
#print axioms Tripod.applyM_axis
#print axioms Tripod.recover_matrix
#print axioms Tripod.matrix_action_injective
#print axioms Tripod.zero_row_action
#print axioms Tripod.sparse_action
#print axioms Tripod.sparse_additive
#print axioms Tripod.matrix_additive_iff
#print axioms Tripod.sparse_order_independent
#print axioms Tripod.represent_linear
#print axioms Tripod.linear_representation
#print axioms Tripod.sparse_composition
#print axioms Tripod.sparse_product

-- Tripod/Algebra/MapRadii.lean
#print axioms Tripod.mapRadii_apply
#print axioms Tripod.row_distance
#print axioms Tripod.map_origin
#print axioms Tripod.map_fibres
#print axioms Tripod.additive_kernel
#print axioms Tripod.inactive_axis
#print axioms Tripod.axis_ne_zero
#print axioms Tripod.map_injective_iff
#print axioms Tripod.sum_mapRadii
#print axioms Tripod.mapRadii_comp
#print axioms Tripod.squared_distance_row
#print axioms Tripod.additive_distance
#print axioms Tripod.column_length
#print axioms Tripod.axis_length
#print axioms Tripod.additive_isometry_iff

-- Tripod/Algebra/OrderExample.lean
#print axioms Tripod.same_radii_three
#print axioms Tripod.radius_det_three
#print axioms Tripod.ordered_kernel_trivial
#print axioms Tripod.reordered_zero_eigen
#print axioms Tripod.relabelled_zero_eigen
#print axioms Tripod.signed_null_not_sufficient
#print axioms Tripod.no_radial_kernel_test

-- Tripod/Algebra/Scalar.lean
#print axioms Tripod.radius_nonneg
#print axioms Tripod.rad_zero
#print axioms Tripod.rad_pos
#print axioms Tripod.d_symm
#print axioms Tripod.d_zero
#print axioms Tripod.plus_O
#print axioms Tripod.O_plus
#print axioms Tripod.plus_comm
#print axioms Tripod.cancel
#print axioms Tripod.fails_assoc
#print axioms Tripod.fails_cancel
#print axioms Tripod.diff_O
#print axioms Tripod.other_labels
#print axioms Tripod.others_two
#print axioms Tripod.diff_to_O
#print axioms Tripod.diff_equal
#print axioms Tripod.diff_out
#print axioms Tripod.diff_in
#print axioms Tripod.diff_across
#print axioms Tripod.diff_radius
#print axioms Tripod.O_times
#print axioms Tripod.times_O
#print axioms Tripod.unit_times
#print axioms Tripod.times_unit
#print axioms Tripod.times_comm
#print axioms Tripod.times_assoc
#print axioms Tripod.distribute
#print axioms Tripod.distribute_right
#print axioms Tripod.recip_right
#print axioms Tripod.recip_left
#print axioms Tripod.division_iff
#print axioms Tripod.division_formula
#print axioms Tripod.mixed
#print axioms Tripod.power_ray
#print axioms Tripod.power_O
#print axioms Tripod.power_add
#print axioms Tripod.roots_O
#print axioms Tripod.rootAt_inj
#print axioms Tripod.root_iff
#print axioms Tripod.sign_solve
#print axioms Tripod.roots_single
#print axioms Tripod.roots_three
#print axioms Tripod.roots_none
#print axioms Tripod.square_roots
#print axioms Tripod.cube
#print axioms Tripod.fold_abs
#print axioms Tripod.fold_pair
#print axioms Tripod.fold_square
#print axioms Tripod.fold_label
#print axioms Tripod.fold_off
#print axioms Tripod.fold_pos_label
#print axioms Tripod.fold_le_radius
#print axioms Tripod.sum_ray_iff
#print axioms Tripod.fold_product
#print axioms Tripod.row_ray_iff
#print axioms Tripod.fold_short
#print axioms Tripod.fold_exact
#print axioms Tripod.d_nonneg
#print axioms Tripod.similarity
#print axioms Tripod.before_refl
#print axioms Tripod.before_antisymm
#print axioms Tripod.before_trans
#print axioms Tripod.before_path
#print axioms Tripod.d_triangle
#print axioms Tripod.two_others
#print axioms Tripod.not_two
#print axioms Tripod.two_iff
#print axioms Tripod.one_or_two
#print axioms Tripod.pair_closed
#print axioms Tripod.fold_linear
#print axioms Tripod.fold_faithful
#print axioms Tripod.pair_assoc
#print axioms Tripod.nonzero_product
#print axioms Tripod.unique_division
#print axioms Tripod.sign_count
#print axioms Tripod.quadratic

-- Tripod/Algebra/SignedRadii.lean
#print axioms Tripod.polarity_mul
#print axioms Tripod.polarity_sq
#print axioms Tripod.signed_radius_add
#print axioms Tripod.signed_radius_reduce
#print axioms Tripod.signed_action
#print axioms Tripod.signed_eigenvector
#print axioms Tripod.signed_charpoly
#print axioms Tripod.signed_null_test
#print axioms Tripod.column_polarity
#print axioms Tripod.normalized_eigenvector
#print axioms Tripod.normalized_root
#print axioms Tripod.column_count
#print axioms Tripod.signed_candidates_cover
#print axioms Tripod.signed_test_bound
#print axioms Tripod.signed_candidates_bound
#print axioms Tripod.finite_spectrum

-- Tripod/Algebra/SpectralGaps.lean
#print axioms Tripod.spectral_product
#print axioms Tripod.spectral_partition
#print axioms Tripod.spectral_signs
#print axioms Tripod.upper_aligned
#print axioms Tripod.mixed_unaligned
#print axioms Tripod.spectrum_triangular

-- Tripod/Algebra/SpectralReduction.lean
#print axioms Tripod.positivePair_iff
#print axioms Tripod.full_support_iff
#print axioms Tripod.spectral_reduction
#print axioms Tripod.block_polynomial
#print axioms Tripod.positive_test
#print axioms Tripod.eigen_root
#print axioms Tripod.six_quadratics
#print axioms Tripod.testValues_bound
#print axioms Tripod.candidates_bound
#print axioms Tripod.candidate_rule
#print axioms Tripod.spectrum_subset
#print axioms Tripod.spectrum_finite
#print axioms Tripod.spectrum_bound
#print axioms Tripod.threeMatrix_vectors
#print axioms Tripod.threeMatrix_excludes_eight
#print axioms Tripod.threeMatrix_spectrum

-- Tripod/Algebra/SpectrumBound.lean
#print axioms Tripod.gap_equation_unique
#print axioms Tripod.upper_product
#print axioms Tripod.upper_bound
#print axioms Tripod.lower_nonzero
#print axioms Tripod.lower_bound
#print axioms Tripod.lower_det
#print axioms Tripod.mixed_product
#print axioms Tripod.mixed_label
#print axioms Tripod.upper_label
#print axioms Tripod.mixed_trace_pos
#print axioms Tripod.mixed_single_label
#print axioms Tripod.mixed_unique
#print axioms Tripod.mixed_ray_bound
#print axioms Tripod.mixed_bound
#print axioms Tripod.mixed_outer_bound
#print axioms Tripod.spectrum_bound_three
#print axioms Tripod.spectrum_bound_sharp

-- Tripod/Algebra/SpectrumExistence.lean
#print axioms Tripod.row_solve
#print axioms Tripod.triangular_spectrum
#print axioms Tripod.gap_labels
#print axioms Tripod.match_gap
#print axioms Tripod.gap_sufficient
#print axioms Tripod.gap_criterion
#print axioms Tripod.upper_quadratic
#print axioms Tripod.lower_quadratic
#print axioms Tripod.mixed_quadratic
#print axioms Tripod.upper_exists
#print axioms Tripod.lower_exists
#print axioms Tripod.mixed_exists
#print axioms Tripod.spectrum_nonempty
#print axioms Tripod.spectrum_size
#print axioms Tripod.spectrum_all_sizes

-- Tripod/Analysis/Additive.lean
#print axioms Tripod.radius_double
#print axioms Tripod.double_eq_zero
#print axioms Tripod.additive_origin
#print axioms Tripod.inward_pair
#print axioms Tripod.additive_before
#print axioms Tripod.before_radius
#print axioms Tripod.before_radius_add
#print axioms Tripod.branch_before
#print axioms Tripod.branch_add
#print axioms Tripod.profile_mono
#print axioms Tripod.profile_add
#print axioms Tripod.profile_nat_mul
#print axioms Tripod.profile_linear
#print axioms Tripod.cancel_radius
#print axioms Tripod.profile_unit
#print axioms Tripod.additive_radius
#print axioms Tripod.additive_similarity
#print axioms Tripod.additive_continuous
#print axioms Tripod.additive_trivial
#print axioms Tripod.additive_nonzero
#print axioms Tripod.comparable_label
#print axioms Tripod.additive_direction
#print axioms Tripod.additive_sign_injective
#print axioms Tripod.sign_permutation
#print axioms Tripod.additive_on_ray
#print axioms Tripod.additive_classification
#print axioms Tripod.additive_surjective
#print axioms Tripod.additive_bijective
#print axioms Tripod.additive_unital

-- Tripod/Analysis/CantorZeros.lean
#print axioms Tripod.expand_zero
#print axioms Tripod.expand_one
#print axioms Tripod.expand_admissible
#print axioms Tripod.nextWord_admissible
#print axioms Tripod.nextWord_expand
#print axioms Tripod.parse_expand
#print axioms Tripod.shift_parse
#print axioms Tripod.expand_parse
#print axioms Tripod.expandBits_continuous
#print axioms Tripod.zero_cantor
#print axioms Tripod.zero_compact

-- Tripod/Analysis/Chambers.lean
#print axioms Tripod.radii_nonneg
#print axioms Tripod.radii_chart
#print axioms Tripod.chart_covers
#print axioms Tripod.chart_cont
#print axioms Tripod.chart_gluing
#print axioms Tripod.square_fold
#print axioms Tripod.chart_distance_sq
#print axioms Tripod.chart_distance_to
#print axioms Tripod.orthant_nhds
#print axioms Tripod.orthant_unique
#print axioms Tripod.HasChartDeriv.unique
#print axioms Tripod.HasChartDeriv.interior
#print axioms Tripod.HasChartDeriv.post
#print axioms Tripod.HasChartDeriv.pullback
#print axioms Tripod.HasChartDeriv.outgoing
#print axioms Tripod.HasChartDeriv.face
#print axioms Tripod.HasChartDeriv.min_nonneg
#print axioms Tripod.radii_cont
#print axioms Tripod.charts_continuous_iff
#print axioms Tripod.HasChartDeriv.add
#print axioms Tripod.HasChartDeriv.mul
#print axioms Tripod.HasChartDeriv.interior_min

-- Tripod/Analysis/Decode.lean
#print axioms Tripod.zero_radius_bound
#print axioms Tripod.zero_next_small
#print axioms Tripod.zero_off_ray
#print axioms Tripod.zero_no_tie
#print axioms Tripod.zero_recursion
#print axioms Tripod.decoded_admissible
#print axioms Tripod.radius_difference
#print axioms Tripod.decode_zero
#print axioms Tripod.unitZeros_image
#print axioms Tripod.zero_bijection
#print axioms Tripod.zero_cardinality

-- Tripod/Analysis/ExpFibres.lean
#print axioms Tripod.prefix_sign_step
#print axioms Tripod.lifted_radius
#print axioms Tripod.lifted_prefix_sum
#print axioms Tripod.signed_negate
#print axioms Tripod.exponential_signed
#print axioms Tripod.branch_lipschitz
#print axioms Tripod.exp_level_signed
#print axioms Tripod.exp_level_subset
#print axioms Tripod.exp_level_dimension
#print axioms Tripod.exp_level_hausdorff
#print axioms Tripod.exp_level_closed
#print axioms Tripod.exp_level_length
#print axioms Tripod.exp_level_nowhere_dense
#print axioms Tripod.exp_fibre_subset
#print axioms Tripod.exp_fibre_dimension
#print axioms Tripod.exp_fibre_length
#print axioms Tripod.exp_fibre_nowhere_dense

-- Tripod/Analysis/ExtremalWords.lean
#print axioms Tripod.extremal_prefix
#print axioms Tripod.state_succ
#print axioms Tripod.extremal_admissible
#print axioms Tripod.state_sign
#print axioms Tripod.extremal_sign
#print axioms Tripod.prefix_minimum
#print axioms Tripod.prefix_maximum

-- Tripod/Analysis/Functions.lean
#print axioms Tripod.homogeneous_maps
#print axioms Tripod.homogeneous_cont
#print axioms Tripod.homogeneous_additive
#print axioms Tripod.product_bound
#print axioms Tripod.continuous_product
#print axioms Tripod.translation_short
#print axioms Tripod.sum_bound
#print axioms Tripod.continuous_sum
#print axioms Tripod.powers_cont
#print axioms Tripod.polynomial_cont
#print axioms Tripod.prefix_cont
#print axioms Tripod.expP_cont

-- Tripod/Analysis/Gradients.lean
#print axioms Tripod.pairing_apply
#print axioms Tripod.pairing_basis
#print axioms Tripod.squareGradient_apply
#print axioms Tripod.square_differential
#print axioms Tripod.square_hessian
#print axioms Tripod.hessian_form
#print axioms Tripod.hessian_pos
#print axioms Tripod.square_taylor
#print axioms Tripod.projectR_nonneg
#print axioms Tripod.project_fixed
#print axioms Tripod.projection_bound
#print axioms Tripod.projection_optimal
#print axioms Tripod.project_short

-- Tripod/Analysis/Itineraries.lean
#print axioms Tripod.stepSign_abs
#print axioms Tripod.stepSign_sq
#print axioms Tripod.codeSign_abs
#print axioms Tripod.codeSign_sq
#print axioms Tripod.codeTerm_abs
#print axioms Tripod.code_summable
#print axioms Tripod.codeTail_abs
#print axioms Tripod.codeTail_succ
#print axioms Tripod.codeRadius_abs
#print axioms Tripod.codeRadius_succ
#print axioms Tripod.codeRadius_pos
#print axioms Tripod.codeTail_continuous
#print axioms Tripod.codeValue_continuous
#print axioms Tripod.codeValue_zero
#print axioms Tripod.codeValue_one
#print axioms Tripod.codeTail_change
#print axioms Tripod.codeValue_slope
#print axioms Tripod.codeValue_strict
#print axioms Tripod.code_equation
#print axioms Tripod.codeRoot_mem
#print axioms Tripod.codeRoot_eq
#print axioms Tripod.codeRoot_unique
#print axioms Tripod.codeRoot_initial

-- Tripod/Analysis/Jacobians.lean
#print axioms Tripod.asLinear_mul
#print axioms Tripod.asLinear_det
#print axioms Tripod.strict_open
#print axioms Tripod.planeR_chart
#print axioms Tripod.chart_action_iff
#print axioms Tripod.cell_open
#print axioms Tripod.cell_action
#print axioms Tripod.cell_radii
#print axioms Tripod.cell_derivative
#print axioms Tripod.cell_jacobian
#print axioms Tripod.eigen_jacobian
#print axioms Tripod.inverse_left
#print axioms Tripod.inverse_right
#print axioms Tripod.cell_bijection
#print axioms Tripod.paradox_block
#print axioms Tripod.paradox_jacobian
#print axioms Tripod.shear_abs
#print axioms Tripod.shear_cusp

-- Tripod/Analysis/Junction.lean
#print axioms Tripod.balanced_iff
#print axioms Tripod.scatter_formula
#print axioms Tripod.scatter_total
#print axioms Tripod.scatter_twice
#print axioms Tripod.scatter_const
#print axioms Tripod.scatter_balanced
#print axioms Tripod.conserved
#print axioms Tripod.decompose
#print axioms Tripod.continuity_rule
#print axioms Tripod.flux_rule
#print axioms Tripod.mode_cont
#print axioms Tripod.mode_ray
#print axioms Tripod.profile_deriv
#print axioms Tripod.harmonic
#print axioms Tripod.mode_derivative

-- Tripod/Analysis/Metric.lean
#print axioms Tripod.radius_dist
#print axioms Tripod.radius_cont
#print axioms Tripod.branch_zero
#print axioms Tripod.branch_pos
#print axioms Tripod.radius_branch
#print axioms Tripod.rad_branch
#print axioms Tripod.point_rep
#print axioms Tripod.product_branch
#print axioms Tripod.cancel_branch
#print axioms Tripod.branch_dist
#print axioms Tripod.branch_cont
#print axioms Tripod.half_iso
#print axioms Tripod.all_rays
#print axioms Tripod.complete_tripod
#print axioms Tripod.fold_cont
#print axioms Tripod.scalar_cont
#print axioms Tripod.exp_obstruction
#print axioms Tripod.real_obstruction
#print axioms Tripod.growth_cont
#print axioms Tripod.growth_pos
#print axioms Tripod.growth_pair
#print axioms Tripod.growth_log
#print axioms Tripod.growth_separates
#print axioms Tripod.radial_log
#print axioms Tripod.e_bounds
#print axioms Tripod.e_limit
#print axioms Tripod.growth_ray
#print axioms Tripod.unit_growth
#print axioms Tripod.ray_derivative
#print axioms Tripod.growth_integral
#print axioms Tripod.outward_deriv
#print axioms Tripod.outgoing_sum

-- Tripod/Analysis/PiOverFour.lean
#print axioms Tripod.alternating_admissible
#print axioms Tripod.alternating_pair
#print axioms Tripod.alternating_sign
#print axioms Tripod.trig_sum
#print axioms Tripod.alternating_term
#print axioms Tripod.alternating_value
#print axioms Tripod.pi_over_four_root
#print axioms Tripod.pi_over_four_zero
#print axioms Tripod.pi_over_four_code

-- Tripod/Analysis/PrefixWidth.lean
#print axioms Tripod.samePrefix.symm
#print axioms Tripod.codeSign_prefix
#print axioms Tripod.codeTail_prefix
#print axioms Tripod.codeValue_prefix
#print axioms Tripod.codeRoot_change
#print axioms Tripod.codeRoot_distance
#print axioms Tripod.prefixWidth_pos
#print axioms Tripod.prefixWidth_limit
#print axioms Tripod.eventually_samePrefix
#print axioms Tripod.codeRoot_continuous

-- Tripod/Analysis/Series.lean
#print axioms Tripod.step_distance
#print axioms Tripod.series_limit
#print axioms Tripod.prefix_bound
#print axioms Tripod.radius_power
#print axioms Tripod.radius_product
#print axioms Tripod.term_size
#print axioms Tripod.exp_exists
#print axioms Tripod.expP_limit
#print axioms Tripod.size_limit
#print axioms Tripod.exp_error
#print axioms Tripod.origin_exp
#print axioms Tripod.pos_exp
#print axioms Tripod.e_value
#print axioms Tripod.negative_prefix
#print axioms Tripod.negative_exp
#print axioms Tripod.series_not_exp_law

-- Tripod/Analysis/SignedLevels.lean
#print axioms Tripod.signed_prefix
#print axioms Tripod.signed_cover
#print axioms Tripod.patch_cover
#print axioms Tripod.patch_width
#print axioms Tripod.tail_scale
#print axioms Tripod.tail_cost
#print axioms Tripod.patch_null
#print axioms Tripod.simple_hausdorff
#print axioms Tripod.signed_hausdorff
#print axioms Tripod.signed_dimension
#print axioms Tripod.signed_null

-- Tripod/Analysis/SignedSeries.lean
#print axioms Tripod.skipSigns_zero
#print axioms Tripod.skipSigns_succ
#print axioms Tripod.taylor_abs
#print axioms Tripod.signed_summable
#print axioms Tripod.signed_tail_bound
#print axioms Tripod.signed_bound
#print axioms Tripod.signed_at_zero
#print axioms Tripod.taylor_antidiagonal
#print axioms Tripod.signed_translation
#print axioms Tripod.signed_simple
#print axioms Tripod.signed_remainder
#print axioms Tripod.signed_level_split
#print axioms Tripod.signed_local
#print axioms Tripod.signed_deriv

-- Tripod/Analysis/TaylorTails.lean
#print axioms Tripod.taylor_pos
#print axioms Tripod.taylor_nonneg
#print axioms Tripod.taylor_mono
#print axioms Tripod.taylor_summable
#print axioms Tripod.taylor_tail_exp
#print axioms Tripod.taylor_tail_succ
#print axioms Tripod.taylor_tail_nonneg
#print axioms Tripod.taylor_tail_mono
#print axioms Tripod.taylor_tail_limit
#print axioms Tripod.taylor_step
#print axioms Tripod.taylor_ratio
#print axioms Tripod.taylor_tail_half
#print axioms Tripod.taylor_tail_bound
#print axioms Tripod.unit_power_change
#print axioms Tripod.taylor_change

-- Tripod/Analysis/UnitExponential.lean
#print axioms Tripod.star_isometry
#print axioms Tripod.star_power
#print axioms Tripod.star_term
#print axioms Tripod.star_prefix
#print axioms Tripod.star_exp
#print axioms Tripod.partial_distance_three
#print axioms Tripod.unit_prefix_ray
#print axioms Tripod.unit_term_fold
#print axioms Tripod.unit_prefix_fold
#print axioms Tripod.cubicPhase_cube
#print axioms Tripod.cubicPhase_coeff
#print axioms Tripod.cubicFilter_sum
#print axioms Tripod.phase_hasSum
#print axioms Tripod.unitRadius_trig
#print axioms Tripod.unitRadius_fold
#print axioms Tripod.unitRadius_approx
#print axioms Tripod.unitRadius_bounds
#print axioms Tripod.unitRadius_pos
#print axioms Tripod.exp_second_unit
#print axioms Tripod.exp_third_unit

-- Tripod/Analysis/ZeroBounds.lean
#print axioms Tripod.polynomial_error
#print axioms Tripod.bracket_root
#print axioms Tripod.first_zero_bounds
#print axioms Tripod.switch_zero_bounds
#print axioms Tripod.last_zero_bounds
#print axioms Tripod.zero_interval

-- Tripod/Analysis/ZeroDimension.lean
#print axioms Tripod.zero_cover
#print axioms Tripod.cylinder_width
#print axioms Tripod.prefix_cost_limit
#print axioms Tripod.binary_cover_zero
#print axioms Tripod.dimension_zero_of_null
#print axioms Tripod.hausdorff_zero
#print axioms Tripod.zero_dimension
#print axioms Tripod.unitZeros_null

-- Tripod/Analysis/ZeroEquations.lean
#print axioms Tripod.switch_admissible
#print axioms Tripod.switch_sign
#print axioms Tripod.switch_value
#print axioms Tripod.left_filter_term
#print axioms Tripod.right_filter_term
#print axioms Tripod.filter_prefix
#print axioms Tripod.left_value
#print axioms Tripod.right_value
#print axioms Tripod.left_equation
#print axioms Tripod.right_equation
#print axioms Tripod.switch_equation
#print axioms Tripod.switch_zero

-- Tripod/Analysis/ZeroGaps.lean
#print axioms Tripod.fork_admissible
#print axioms Tripod.fork_false
#print axioms Tripod.fork_prefix
#print axioms Tripod.switch_split
#print axioms Tripod.fork_bounds
#print axioms Tripod.zoom_one
#print axioms Tripod.zoom_two
#print axioms Tripod.zoom_three
#print axioms Tripod.switch_prefix_one
#print axioms Tripod.zero_gap

-- Tripod/Analysis/ZeroOrder.lean
#print axioms Tripod.firstCodeDifference
#print axioms Tripod.firstSign_opposite
#print axioms Tripod.codeValue_order
#print axioms Tripod.codeRoot_order
#print axioms Tripod.left_admissible
#print axioms Tripod.right_admissible
#print axioms Tripod.left_sign
#print axioms Tripod.right_sign
#print axioms Tripod.difference_after_switch
#print axioms Tripod.leftCode_le
#print axioms Tripod.le_rightCode
#print axioms Tripod.first_zero
#print axioms Tripod.last_unit_zero

-- Tripod/Analysis/ZeroSet.lean
#print axioms Tripod.incoming_step
#print axioms Tripod.initial_prefix
#print axioms Tripod.incoming_term
#print axioms Tripod.prefix_step
#print axioms Tripod.ordered_tail_bound
#print axioms Tripod.realized_prefix
#print axioms Tripod.realized_radius
#print axioms Tripod.codeRoot_zero
#print axioms Tripod.recover_code
#print axioms Tripod.codeRoot_injective
#print axioms Tripod.unitZeros_symmetry
#print axioms Tripod.unitZeros_positive
#print axioms Tripod.spaced_admissible
#print axioms Tripod.spaced_injective
#print axioms Tripod.zeroEmbedding_injective
#print axioms Tripod.unitZeros_uncountable

-- Tripod/Geometry/Circle.lean
#print axioms Tripod.unit_points
#print axioms Tripod.unit_separation
#print axioms Tripod.qpos
#print axioms Tripod.pi_bounds
#print axioms Tripod.arc_cont
#print axioms Tripod.arc_start
#print axioms Tripod.arc_end
#print axioms Tripod.trig_nonneg
#print axioms Tripod.arc_unit
#print axioms Tripod.branch_rep
#print axioms Tripod.covers
#print axioms Tripod.angle_unique
#print axioms Tripod.interior_unique
#print axioms Tripod.endpoints
#print axioms Tripod.arc_count
#print axioms Tripod.chart_distance
#print axioms Tripod.chart_derivatives
#print axioms Tripod.speed_one
#print axioms Tripod.arc_length
#print axioms Tripod.arc_areas

-- Tripod/Geometry/CircleSymmetry.lean
#print axioms Tripod.relabel_radius
#print axioms Tripod.relabel_distance
#print axioms Tripod.relabel_left
#print axioms Tripod.symmetry_X
#print axioms Tripod.symmetry_Y
#print axioms Tripod.circleSymmetry_injective
#print axioms Tripod.iso_vertex
#print axioms Tripod.vertex_distance_two
#print axioms Tripod.image_vertex_classes
#print axioms Tripod.iso_ext
#print axioms Tripod.circleSymmetry_surjective
#print axioms Tripod.circle_symmetry_count
#print axioms Tripod.circle_isometric_family

-- Tripod/Geometry/Euclidean.lean
#print axioms Tripod.D_nonneg
#print axioms Tripod.D_symm
#print axioms Tripod.D_sq
#print axioms Tripod.D_zero
#print axioms Tripod.D_triangle
#print axioms Tripod.D_length
#print axioms Tripod.D_scale
#print axioms Tripod.length_scale
#print axioms Tripod.self_dot
#print axioms Tripod.add_bound
#print axioms Tripod.dot_bound
#print axioms Tripod.schwarz
#print axioms Tripod.norm_triangle

-- Tripod/Geometry/Routes.lean
#print axioms Tripod.Route.wave_cont
#print axioms Tripod.Route.wave_period
#print axioms Tripod.Route.wave_unit
#print axioms Tripod.Route.initial
#print axioms Tripod.Route.trig
#print axioms Tripod.four_period
#print axioms Tripod.six_period
#print axioms Tripod.six_at_two_pi
#print axioms Tripod.six_not_two_pi
#print axioms Tripod.graph_length

-- Tripod/Geometry/UnitGraph.lean
#print axioms Tripod.arcMap_continuous
#print axioms Tripod.arcMap_surjective
#print axioms Tripod.arcMap_fibre
#print axioms Tripod.realizeGraph_bijective
#print axioms Tripod.realizeGraph_continuous
#print axioms Tripod.unitGraph_homeomorphism
#print axioms Tripod.circle_compact

-- Tripod/Geometry/Vertices.lean
#print axioms Tripod.circle_radii
#print axioms Tripod.chord_symm
#print axioms Tripod.unit_fold_distance
#print axioms Tripod.vertex_chord
#print axioms Tripod.vertex_distance
#print axioms Tripod.vertex_injective
#print axioms Tripod.folds_determine
#print axioms Tripod.vertex_distances_determine
#print axioms Tripod.vertex_antipode
#print axioms Tripod.vertex_condition
#print axioms Tripod.interior_fails_condition
#print axioms Tripod.vertex_iff_antipodes

-- Tripod/Measure/Area.lean
#print axioms Tripod.box_area
#print axioms Tripod.tripod_fubini
#print axioms Tripod.quadrant_fubini
#print axioms Tripod.disc_measurable
#print axioms Tripod.disc_iff
#print axioms Tripod.disc_slice
#print axioms Tripod.disc_finite
#print axioms Tripod.slice_integral
#print axioms Tripod.quarter_unit
#print axioms Tripod.quarter_area
#print axioms Tripod.disc_area_real
#print axioms Tripod.disc_area
#print axioms Tripod.disc_derivative
#print axioms Tripod.area_derivative_unit
#print axioms Tripod.radius_level_null
#print axioms Tripod.circle_area_zero
#print axioms Tripod.cell_image_volume
#print axioms Tripod.cell_change_variables

-- Tripod/Measure/Green.lean
#print axioms Tripod.green_identity
#print axioms Tripod.green_boundary
#print axioms Tripod.energyPair_symm
#print axioms Tripod.starPair_symm
#print axioms Tripod.laplace_symmetric
#print axioms Tripod.energyPair_nonneg
#print axioms Tripod.starPair_nonneg
#print axioms Tripod.laplace_eigen_pair
#print axioms Tripod.laplace_orthogonal
#print axioms Tripod.rayleigh_quotient
#print axioms Tripod.laplace_nonneg
#print axioms Tripod.starPair_integral
#print axioms Tripod.sum_amplitudes
#print axioms Tripod.harmonic_first
#print axioms Tripod.harmonic_second
#print axioms Tripod.oscillation_equation
#print axioms Tripod.oscillation_flux
#print axioms Tripod.symmetric_mode
#print axioms Tripod.balanced_mode
#print axioms Tripod.distinct_modes

-- Tripod/Measure/Integral.lean
#print axioms Tripod.integrable_length_iff
#print axioms Tripod.length_integral
#print axioms Tripod.root_ball_restrict
#print axioms Tripod.length_integral_ball
#print axioms Tripod.continuous_integrable_ball
#print axioms Tripod.radial_integral
#print axioms Tripod.radial_moment
#print axioms Tripod.radial_derivative
#print axioms Tripod.star_FTC

-- Tripod/Measure/Length.lean
#print axioms Tripod.compact_closed_ball
#print axioms Tripod.rayLength_apply
#print axioms Tripod.length_apply
#print axioms Tripod.length_singleton
#print axioms Tripod.branch_distance_formula
#print axioms Tripod.ball_preimage
#print axioms Tripod.ray_ball
#print axioms Tripod.length_ball
#print axioms Tripod.length_ball_root

-- Tripod/Measure/StarModes.lean
#print axioms Tripod.balanced_dimension
#print axioms Tripod.cosine_dimension
#print axioms Tripod.sine_dimension
#print axioms Tripod.cosine_solutions
#print axioms Tripod.sine_solutions
#print axioms Tripod.star_multiplicity

-- Tripod/Measure/StarSpectrum.lean
#print axioms Tripod.starPair_pos
#print axioms Tripod.edge_constant
#print axioms Tripod.star_affine
#print axioms Tripod.star_zero_trivial
#print axioms Tripod.star_eigen_pos
#print axioms Tripod.edge_uniqueness
#print axioms Tripod.star_profiles
#print axioms Tripod.star_coefficients_unique
#print axioms Tripod.wave_nontrivial
#print axioms Tripod.balanced_parameters
#print axioms Tripod.wave_boundary
#print axioms Tripod.star_solution
#print axioms Tripod.star_frequency
#print axioms Tripod.star_frequency_iff
#print axioms Tripod.star_spectrum

-- Tripod/Probability/Comparison.lean
#print axioms Tripod.rayShare_cont
#print axioms Tripod.directional_linear
#print axioms Tripod.directional_cont
#print axioms Tripod.directional_energy
#print axioms Tripod.directional_lower
#print axioms Tripod.triangle_directions
#print axioms Tripod.finiteFirst.share
#print axioms Tripod.directional_mean
#print axioms Tripod.moments_from_rays
#print axioms Tripod.centered_directions
#print axioms Tripod.directional_average
#print axioms Tripod.planar_sample_bound
#print axioms Tripod.single_fold_comparison
#print axioms Tripod.comparison_observables

-- Tripod/Probability/Expectation.lean
#print axioms Tripod.finiteFirst.fold
#print axioms Tripod.moments_feasible
#print axioms Tripod.mean_origin
#print axioms Tripod.mean_active
#print axioms Tripod.mean_radius_bound
#print axioms Tripod.distance_integrable
#print axioms Tripod.moments_coupling
#print axioms Tripod.mean_contraction
#print axioms Tripod.finiteSecond.first
#print axioms Tripod.square_expansion
#print axioms Tripod.finiteSecond.loss
#print axioms Tripod.centered_expansion
#print axioms Tripod.finiteFirst.centered_loss
#print axioms Tripod.centered_formula
#print axioms Tripod.centered_inequality
#print axioms Tripod.centered_minimizer
#print axioms Tripod.centered_exists_unique
#print axioms Tripod.risk_formula
#print axioms Tripod.risk_ray
#print axioms Tripod.variance_identity
#print axioms Tripod.variance_inequality
#print axioms Tripod.frechet_minimizer
#print axioms Tripod.frechet_exists_unique
#print axioms Tripod.variance_zero_iff
#print axioms Tripod.metric_chebyshev

-- Tripod/Probability/FiniteSample.lean
#print axioms Tripod.avgReal_mean
#print axioms Tripod.avgReal_memLp
#print axioms Tripod.avgReal_variance
#print axioms Tripod.observable_memLp
#print axioms Tripod.observable_error
#print axioms Tripod.comparison_variances
#print axioms Tripod.empirical_risk_bound
#print axioms Tripod.empirical_chebyshev
#print axioms Tripod.fold_pair_zero
#print axioms Tripod.bary_on_line
#print axioms Tripod.sample_on_line
#print axioms Tripod.moments_on_line
#print axioms Tripod.line_variance
#print axioms Tripod.empirical_risk_line

-- Tripod/Probability/Folds.lean
#print axioms Tripod.square_distance
#print axioms Tripod.feasible.unique
#print axioms Tripod.bary_origin
#print axioms Tripod.bary_active
#print axioms Tripod.bary_fold
#print axioms Tripod.bary_majorizes
#print axioms Tripod.bary_radius_upper
#print axioms Tripod.bary_radius_le
#print axioms Tripod.bary_radius_difference
#print axioms Tripod.bary_lipschitz
#print axioms Tripod.score_bary
#print axioms Tripod.score_gap
#print axioms Tripod.score_minimizer

-- Tripod/Probability/Samples.lean
#print axioms Tripod.sample_feasible
#print axioms Tripod.sample_risk_formula
#print axioms Tripod.sample_variance_gap
#print axioms Tripod.sample_minimizer
#print axioms Tripod.sample_contraction
#print axioms Tripod.bary_tendsto
#print axioms Tripod.sample_continuous
#print axioms Tripod.bary_clipped

-- Tripod/Probability/StrongLaw.lean
#print axioms Tripod.empirical_measurable
#print axioms Tripod.fold_strong_law
#print axioms Tripod.tripod_strong_law
#print axioms Tripod.sticky_strong_law
#print axioms Tripod.active_strong_law
#print axioms Tripod.clipped_strong_law

-- Tripod/Probability/UnitLaw.lean
#print axioms Tripod.unitLaw_probability
#print axioms Tripod.integrable_unitLaw
#print axioms Tripod.integral_unitLaw
#print axioms Tripod.unitLaw_second
#print axioms Tripod.unitLaw_moments
#print axioms Tripod.unitLaw_origin
#print axioms Tripod.unitLaw_active
#print axioms Tripod.unitLaw_variance
#print axioms Tripod.uniform_weights
#print axioms Tripod.uniform_unit_mean
#print axioms Tripod.uniform_unit_variance
#print axioms Tripod.unitLaw_risk
#print axioms Tripod.unitLaw_pair
#print axioms Tripod.uniform_unit_pair
