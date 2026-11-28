import Disk7.Equality
import Disk7.Numerics
import Disk7.Variance

/-! Kernel dependencies of the public results, in dependency order. -/

-- W
#print axioms Disk7.sin_pos
#print axioms Disk7.cos_pos
#print axioms Disk7.pi_six_mem
#print axioms Disk7.mul_sin_mem
#print axioms Disk7.H_pos
#print axioms Disk7.H_sq
#print axioms Disk7.L_pos
#print axioms Disk7.sin_beta
#print axioms Disk7.cos_beta
#print axioms Disk7.one_sub_mul_cos_beta
#print axioms Disk7.hasDerivAt_W_path
#print axioms Disk7.hasDerivAt_W_x
#print axioms Disk7.hasDerivAt_W_t
#print axioms Disk7.continuous_W
#print axioms Disk7.W_strictAntiOn
#print axioms Disk7.W_one
#print axioms Disk7.W_neg_one
#print axioms Disk7.G_strictAntiOn

-- Jensen
#print axioms Disk7.xi_spec
#print axioms Disk7.hasDerivAt_xi
#print axioms Disk7.levelCos_second_deriv
#print axioms Disk7.levelCos_strictConcaveOn
#print axioms Disk7.jensen_step

-- OneVar
#print axioms Disk7.equilateralArea_strictMonoOn
#print axioms Disk7.existsUnique_root
#print axioms Disk7.d_mem
#print axioms Disk7.d_equation
#print axioms Disk7.G_two_d
#print axioms Disk7.one_variable_attains
#print axioms Disk7.one_variable_max

-- Triangle
#print axioms Disk7.Noncollinear.cycle
#print axioms Disk7.halfAngle_mem
#print axioms Disk7.sum_halfAngles
#print axioms Disk7.norm_edge_sum
#print axioms Disk7.bisector_identity
#print axioms Disk7.norm_bisector
#print axioms Disk7.projection_mem
#print axioms Disk7.semiperimeter_identity
#print axioms Disk7.heron
#print axioms Disk7.triangleArea_le

-- Area
#print axioms Disk7.volume_verticalStrip
#print axioms Disk7.slice_centering
#print axioms Disk7.wedge_disk_volume
#print axioms Disk7.slice_le_W

-- Pieces
#print axioms Disk7.trianglePiece_eq
#print axioms Disk7.volume_triangle
#print axioms Disk7.volume_trianglePiece
#print axioms Disk7.coordinates_preserving
#print axioms Disk7.coordinates_fst
#print axioms Disk7.disk_eq_preimage
#print axioms Disk7.oriented_slice_le_W
#print axioms Disk7.oppositeCone_eq_wedge
#print axioms Disk7.corner_volume_le_W

-- Main
#print axioms Disk7.disk_three_lines
#print axioms Disk7.disk_three_lines_cartesian

-- Signs
#print axioms Disk7.card_sevenSigns
#print axioms Disk7.signRegion_volume_pos
#print axioms Disk7.side_line
#print axioms Disk7.seven_region_bound
#print axioms Disk7.volume_signRegion_univ
#print axioms Disk7.volume_signRegion_singleton

-- Attainment
#print axioms Disk7.symV_cartesian
#print axioms Disk7.symV_norm_lt_one
#print axioms Disk7.equilateral_halfAngle
#print axioms Disk7.symV_noncollinear
#print axioms Disk7.equilateral_bisector
#print axioms Disk7.symV_region_ge
#print axioms Disk7.symV_min_eq

-- Equality
#print axioms Disk7.seven_region_equality
#print axioms Disk7.seven_region_equality_set

-- Numerical enclosures
#print axioms Disk7.d_bounds_tight
#print axioms Disk7.d_bounds
#print axioms Disk7.Astar_div_pi_bounds_tight
#print axioms Disk7.Astar_div_pi_bounds

-- Variance of the seven pieces
#print axioms Disk7.integral_disk_chord
#print axioms Disk7.triangle_coords_ae_nonzero
#print axioms Disk7.Variance.seven_sum
#print axioms Disk7.Variance.moment_table
#print axioms Disk7.Variance.parseval
#print axioms Disk7.Variance.parseval_eight
#print axioms Disk7.Variance.moment_identities
#print axioms Disk7.Variance.energy_lower
#print axioms Disk7.Variance.weighted_cauchy
#print axioms Disk7.Variance.sliceF_integral
#print axioms Disk7.Variance.sliceF_factor
#print axioms Disk7.Variance.ratio_abs
#print axioms Disk7.Variance.ratio_antitone
#print axioms Disk7.Variance.ratio_zero
#print axioms Disk7.Variance.ratio_bounds
#print axioms Disk7.Variance.sliceF_mono
#print axioms Disk7.Variance.sliceF_abs
#print axioms Disk7.Variance.sliceF_neg
#print axioms Disk7.Variance.sliceF_strictMonoOn
#print axioms Disk7.Variance.sliceF_half
#print axioms Disk7.Variance.disk_side_area
#print axioms Disk7.Variance.cycle_sum
#print axioms Disk7.Variance.vertex_noncollinear
#print axioms Disk7.Variance.angle_mem
#print axioms Disk7.Variance.sum_angles
#print axioms Disk7.Variance.sin_angle_pos
#print axioms Disk7.Variance.side_pos
#print axioms Disk7.Variance.cyclic_area
#print axioms Disk7.Variance.area_sine
#print axioms Disk7.Variance.area_pos
#print axioms Disk7.Variance.altitude_pos
#print axioms Disk7.Variance.displacement
#print axioms Disk7.Variance.side_normal
#print axioms Disk7.Variance.offset_abs_le
#print axioms Disk7.Variance.offset_area
#print axioms Disk7.Variance.incident_offsets
#print axioms Disk7.Variance.empty_region
#print axioms Disk7.Variance.total_area
#print axioms Disk7.Variance.central_area
#print axioms Disk7.Variance.single_slice
#print axioms Disk7.Variance.pair_upper
#print axioms Disk7.Variance.fixed_offsets
#print axioms Disk7.Variance.fixed_tan
#print axioms Disk7.Variance.fixed_vertex
#print axioms Disk7.Variance.fixed_sines
#print axioms Disk7.Variance.fixed_K
#print axioms Disk7.Variance.fixed_product
#print axioms Disk7.Variance.slope_order
#print axioms Disk7.Variance.angle_sum_bound
#print axioms Disk7.Variance.K_identity
#print axioms Disk7.Variance.energy_strict
#print axioms Disk7.seven_region_variance
#print axioms Disk7.seven_region_variance_sharp
