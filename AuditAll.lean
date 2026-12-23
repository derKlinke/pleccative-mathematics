module

import Tripod
import Tripod.Analysis
import Tripod.Circle
import Tripod.Coordinates
import Tripod.Euclidean
import Tripod.Functions
import Tripod.Junction
import Tripod.Routes
import Tripod.Series

-- Tripod.lean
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

-- Tripod/Analysis.lean
#print axioms Tripod.radius_nonneg
#print axioms Tripod.radius_dist
#print axioms Tripod.radius_cont
#print axioms Tripod.branch_zero
#print axioms Tripod.branch_pos
#print axioms Tripod.radius_branch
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

-- Tripod/Circle.lean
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

-- Tripod/Coordinates.lean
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

-- Tripod/Euclidean.lean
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

-- Tripod/Functions.lean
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

-- Tripod/Junction.lean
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

-- Tripod/Routes.lean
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

-- Tripod/Series.lean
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
