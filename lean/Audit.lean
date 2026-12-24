import FiniteJulia

/-! Run with `lake env lean lean/Audit.lean` after building the project.
The printed types expose any hypotheses independently of the axiom lists. -/
open FiniteJulia
#check julia_interval_convergence
#check finite_julia_interval_convergence
#check finite_julia_neighborhood_convergence
#check julia_kneser_limits
#check julia_coefficient_convergence
#check LiftedCharts.uniform_edge_bound
#check TipZoom.vanish
#check WeldingBranch.exists
#check WeldSystem.core_unique
#check finite_julia_angular_divergence
#check juliaSystem_iff_bigO
#print JuliaSystem
#print juliaEval
#print M
#check julia_existsUnique
#check kneser_chart
#check RealAbelChart.unique
#check compact_estimate
#check coeff_estimate
#check conditional_convergence
#check convergence_of_linear
#check convergence_of_quadratic
#check l2_estimate
#check inverse_shift_product
#check julia_linear_coeff_bound
#check julia_coeff_cramer_bound
#check all_degree_boundary_bound
#check unconditional_residual_disk
#check finite_boundary_bound
#check first_two_at_rate
#check julia_at_shrinking_scale
#print weightedTail
#check convergence_of_weighted_tail
#check julia_coeff_power_bound
#check julia_coeff_at_rate
#check fixed_disk_weighted_little_o
#check fixed_disk_uniform_little_o
#check fixed_disk_one_uniform_little_o
#check convergence_of_log_tail
#check julia_coeff_uniform
#check julia_uniform_weighted_disk
#check julia_uniform_disk
#check julia_germ_subsequence
#check julia_euler_moments
#check julia_bound_strip
#check julia_interval_bounded
#check julia_interval_subsequence
#check interval_limit_of_samples
#check coeff_limit_of_samples
#print juliaHarmonic
#check juliaHarmonic_distinct
#check inverse_adjacent_nonneg
#check convergence_of_dyadic_blocks
#check julia_disk_subsequence_of_cover
#check julia_limit_of_dyadic_shell_transfer
#check julia_short_shell
#check julia_limit_of_long_shell_transfer
#check julia_uniform_sector
#check julia_uniform_negative_sector
#check no_slow_tip
#check julia_circleMax_exponential
#check julia_weighted_exterior_exponential
#check julia_eleven_eighths_exponential
#check julia_no_larger_disk_bound
#check SlowOn.exterior_peaks
#check juliaRoot_exterior_rate
#check juliaRoot_critical_tendsto
#check juliaRoot_liminf_tendsto_radius
#check juliaRoot_limsup_tendsto_radius
#check exists_juliaWelding
#check JuliaWelding.exponential_growth
#check JuliaWelding.not_juliaLimit
#check StripMap.turn_budget
#check StripMap.lift_end_bound
#check StripMap.welding_lift
#check StripMap.sphere_turn_cover
#check StripMap.exp_stripLift_lower_edge
#check StripMap.stripLift_upper_edge
#check WeldingLift.charts
#check LiftedCharts.match_circle
#check StripMap.chart_around
#check StripMap.welding
#check critical_welding
#check julia_no_slow_critical
#check julia_critical_exponential
#check julia_not_full_disk
#check julia_critical_superpolynomial
#check julia_weighted_critical_exponential
#check julia_no_quadratic_coeff_bound
#check julia_high_coeff_exponential
#check circleMax_outer
#check circleMax_inward
#check julia_interior_exponential
#check julia_interior_peaks
#check julia_no_disk_bound
#check julia_no_uniform_subsequence
#check julia_no_compact_convergence
#check juliaRoot_critical_rate
#check juliaRoot_radius_bounds
#check continuousAt_juliaRoot_liminf
#check continuousAt_juliaRoot_limsup
#check juliaRoot_liminf_tendsto_critical
#check juliaRoot_limsup_tendsto_critical
#check polynomial_log_majorant
#check polynomial_peak_measure
#check normalizedRoot_le_one
#check normalizedRoot_off_peak
#check normalizedRoot_inner_max
#check normalizedRoot_poisson
#check polynomial_poisson_peak
#check angularMeasure_limsup
#check julia_poisson_limsup
#check julia_angular_obstruction
#check sqrt_angular_improvement
#check JuliaAngleBound.divergence
#check julia_no_pointwise_subsequence
#check peakAngles_of_lt_limsup
#check peakAngles_of_gt_limsup
#check juliaRoot_essSup_angleRate
#print normalizedRoot
#print angularMeasure
#print peakAngles
#print JuliaAngleBound
#print angleRate
#check highFixed_spec
#check highFixed_log
#check highFixed_norm_tendsto
#check highFixed_beta_tendsto
#check highFixed_real_ratio_tendsto
#check UpperFixed.precise_bounds
#check UpperFixed.strip_at_infinity
#check StripMap.ray_distortion_tendsto
#check StripMap.ray_length_tendsto
#check StripMap.ray_length_cutoff
#check UpperFixed.windingFactor_eq
#check UpperFixed.windingFactor_bounds
#check stripFrequency_div_gamma
#check stripFrequency_components
#check StripMap.height_mid_geometry
#check UpperFixed.stripBase_log_norm_lt
#check weldingMobius_logs
#check Schanuel.independent_exponent

#print axioms julia_interval_convergence
#print axioms finite_julia_interval_convergence
#print axioms finite_julia_neighborhood_convergence
#print axioms julia_kneser_limits
#print axioms julia_coefficient_convergence
#print axioms LiftedCharts.uniform_edge_bound
#print axioms TipProfile.zero
#print axioms TipZoom.control
#print axioms TipZoom.layer_vanish
#print axioms TipZoom.wide_vanish
#print axioms TipZoom.vanish
#print axioms WeldingBranch.exists
#print axioms WeldSystem.η_mem
#print axioms WeldSystem.core_unique
#print axioms juliaSystem_iff_bigO
#print axioms finite_julia_angular_divergence
#print axioms julia_existsUnique
#print axioms JuliaSystem.rational
#print axioms upperFixedPoint_spec
#print axioms kneser_chart
#print axioms RealAbelChart.unique
#print axioms InitialAbel.eq_kneser
#print axioms P_analytic
#print axioms P_zero
#print axioms P_one
#print axioms P_julia
#print axioms compact_estimate
#print axioms coeff_estimate
#print axioms conditional_convergence
#print axioms convergence_of_linear
#print axioms convergence_of_quadratic
#print axioms convergence_of_weighted_l1_little_o
#print axioms l2_estimate
#print axioms convergence_of_l2
#print axioms UpperFixed.radius_lt_eleven_eighths
#print axioms UpperFixed.rate_bounds
#print axioms one_le_linearSystem_det
#print axioms linearSystem_det_lower
#print axioms frozen_det_nonneg
#print axioms frozen_det_le
#print axioms inverse_shift_diagonal
#print axioms inverse_shift_product
#print axioms julia_linear_coeff_bound
#print axioms julia_coeff_cramer_bound
#print axioms all_degree_boundary_bound
#print axioms unconditional_residual_bound
#print axioms unconditional_residual_uniform
#print axioms unconditional_residual_disk
#print axioms finite_weighted_coeff_sum
#print axioms finite_weighted_coeff_norm_sum
#print axioms finite_weighted_coeff_sum_strict_max
#print axioms finite_weighted_coeff_sum_sixteen
#print axioms finite_boundary_bound
#print axioms frozen_det_fischer
#print axioms frozen_det_union_cost
#print axioms prefix_cost
#print axioms rareMass_le
#print axioms shifted_det_moment
#print axioms first_two_bound
#print axioms first_two_at_rate
#print axioms julia_at_shrinking_scale
#print axioms weighted_head_little_o
#print axioms convergence_of_weighted_tail
#print axioms rareMass_gaussian
#print axioms defectAverage_moment
#print axioms sparse_swap
#print axioms sparse_grid
#print axioms sparse_lift
#print axioms power_product_bound
#print axioms power_limit_bound
#print axioms cardinalNumerator_grid
#print axioms julia_coeff_power_bound
#print axioms julia_coeff_at_rate
#print axioms fixed_disk_weighted_little_o
#print axioms fixed_disk_uniform_little_o
#print axioms fixed_disk_one_uniform_little_o
#print axioms convergence_of_log_tail
#print axioms cardinalNumerator_transfer
#print axioms coeffMass_transfer
#print axioms julia_weight_le_mass
#print axioms cardinalMass_below
#print axioms cardinalMass_above
#print axioms julia_weight_uniform_tail
#print axioms thin_event_bound
#print axioms free_nodes_moment
#print axioms julia_weight_uniform_small
#print axioms julia_coeff_uniform
#print axioms julia_uniform_weighted_disk
#print axioms julia_uniform_disk
#print axioms julia_germ_subsequence
#print axioms free_moments
#print axioms free_exponents_card
#print axioms prefixCoeff_bound
#print axioms thin_below_general
#print axioms prefix_rows
#print axioms euler_moment_bound
#print axioms euler_prefix_bound
#print axioms euler_frozen
#print axioms euler_reduction
#print axioms julia_euler_moments
#print axioms exponential_strip
#print axioms julia_bound_strip
#print axioms julia_interval_bounded
#print axioms julia_interval_subsequence
#print axioms interval_limit_of_samples
#print axioms coeff_limit_of_samples
#print axioms juliaHarmonic_analytic
#print axioms juliaHarmonic_julia
#print axioms juliaHarmonic_normal
#print axioms juliaHarmonic_conj
#print axioms juliaHarmonic_deriv
#print axioms juliaHarmonic_distinct
#print axioms inverse_adjacent_nonneg
#print axioms convergence_of_dyadic_blocks
#print axioms julia_disk_subsequence_of_cover
#print axioms julia_limit_of_dyadic_shell_transfer
#print axioms julia_short_shell
#print axioms julia_limit_of_long_shell_transfer
#print axioms julia_uniform_sector
#print axioms julia_uniform_negative_sector
#print axioms no_slow_tip
#print axioms julia_circleMax_exponential
#print axioms julia_weighted_exterior_exponential
#print axioms julia_eleven_eighths_exponential
#print axioms julia_no_larger_disk_bound
#print axioms SlowOn.exterior_peaks
#print axioms juliaRoot_exterior_rate
#print axioms juliaRoot_critical_tendsto
#print axioms juliaRoot_liminf_tendsto_radius
#print axioms juliaRoot_limsup_tendsto_radius
#print axioms exists_juliaWelding
#print axioms JuliaWelding.exponential_growth
#print axioms JuliaWelding.not_juliaLimit
#print axioms StripMap.turn_budget
#print axioms StripMap.lift_end_bound
#print axioms StripMap.welding_lift
#print axioms StripMap.sphere_turn_cover
#print axioms StripMap.exp_stripLift_lower_edge
#print axioms StripMap.stripLift_upper_edge
#print axioms WeldingLift.charts
#print axioms LiftedCharts.match_circle
#print axioms StripMap.chart_around
#print axioms StripMap.welding
#print axioms critical_welding
#print axioms julia_no_slow_critical
#print axioms julia_critical_exponential
#print axioms julia_not_full_disk
#print axioms julia_critical_superpolynomial
#print axioms julia_weighted_critical_exponential
#print axioms julia_no_quadratic_coeff_bound
#print axioms julia_high_coeff_exponential
#print axioms circleMax_outer
#print axioms circleMax_inward
#print axioms julia_interior_exponential
#print axioms julia_interior_peaks
#print axioms julia_no_disk_bound
#print axioms julia_no_uniform_subsequence
#print axioms julia_no_compact_convergence
#print axioms juliaRoot_critical_rate
#print axioms juliaRoot_radius_bounds
#print axioms continuousAt_juliaRoot_liminf
#print axioms continuousAt_juliaRoot_limsup
#print axioms juliaRoot_liminf_tendsto_critical
#print axioms juliaRoot_limsup_tendsto_critical
#print axioms polynomial_log_majorant
#print axioms polynomial_peak_measure
#print axioms normalizedRoot_le_one
#print axioms normalizedRoot_off_peak
#print axioms normalizedRoot_inner_max
#print axioms normalizedRoot_poisson
#print axioms polynomial_poisson_peak
#print axioms angularMeasure_limsup
#print axioms julia_poisson_limsup
#print axioms julia_angular_obstruction
#print axioms sqrt_angular_improvement
#print axioms JuliaAngleBound.divergence
#print axioms julia_no_pointwise_subsequence
#print axioms peakAngles_of_lt_limsup
#print axioms peakAngles_of_gt_limsup
#print axioms juliaRoot_essSup_angleRate
#print axioms juliaRoot_bounded
#print axioms mirrored_extension
#print axioms disk_chart_extension
#print axioms upper_arc_identity
#print axioms lower_arc_identity
#print axioms WeldingLift.exterior_chart
#print axioms disk_dirichlet_nonneg_bound
#print axioms angular_log_average
#print axioms polynomial_log_threshold
#print axioms polynomial_exponential_peak_measure
#print axioms recurring_circle_peaks
#print axioms recurring_measure_lower
#print axioms recurring_measureReal_lower
#print axioms angularMeasure_recurring
#print axioms julia_midpoint_angles
#print axioms julia_sqrt_angles
#print axioms angleRate_bounds
#print axioms angleRate_peak
#print axioms highFixed_spec
#print axioms highFixed_log
#print axioms highFixed_norm_tendsto
#print axioms highFixed_beta_tendsto
#print axioms highFixed_real_ratio_tendsto
#print axioms UpperFixed.precise_bounds
#print axioms UpperFixed.strip_at_infinity
#print axioms StripMap.ray_distortion_tendsto
#print axioms StripMap.ray_length_tendsto
#print axioms StripMap.ray_length_cutoff
#print axioms UpperFixed.windingFactor_eq
#print axioms UpperFixed.windingFactor_bounds
#print axioms stripFrequency_div_gamma
#print axioms stripFrequency_components
#print axioms StripMap.height_mid_geometry
#print axioms UpperFixed.stripBase_log_norm_lt
#print axioms weldingMobius_logs
#print axioms exponent_sine_formula
#print axioms Schanuel.independent_angle_rate
#print axioms Schanuel.independent_angle_exponent

#print axioms FiniteJulia.Preprint.geometry
#check FiniteJulia.Reconstruction.finite_julia_tetration
#check FiniteJulia.Reconstruction.identifies_Kneser
#print axioms FiniteJulia.Reconstruction.normalization_limit
#print axioms FiniteJulia.Reconstruction.normalized_integral
#print axioms FiniteJulia.Reconstruction.eventual_roots
#print axioms FiniteJulia.Reconstruction.slab_limit
#print axioms FiniteJulia.Reconstruction.tetration_limit
#print axioms FiniteJulia.Reconstruction.identifies_Kneser
#print axioms FiniteJulia.Reconstruction.finite_recurrence
#print axioms FiniteJulia.Reconstruction.full_real_limit
#print axioms FiniteJulia.Reconstruction.finite_julia_tetration

-- OpenQuestions theorems
#print axioms FiniteJulia.angular_endpoint_pos_small_radius
#print axioms FiniteJulia.angular_endpoint_empty_of_littleO
#print axioms FiniteJulia.angular_endpoint_dichotomy
#print axioms FiniteJulia.residual_quotient_tendsto_zero
#print axioms FiniteJulia.exterior_quotient_tendsto_zero
#print axioms FiniteJulia.leading_coeff_exterior_decay
#print axioms FiniteJulia.critical_juliaRoot_bounds
#print axioms FiniteJulia.critical_circleMax_div_exteriorRadius_tendsto_zero
#print axioms FiniteJulia.rotated_tip_symbol_positive
#print axioms FiniteJulia.flatProfile_zero_of_gamma
#print axioms FiniteJulia.LiftedCharts.uniform_edge_bound_rpow
#print axioms FiniteJulia.juliaEval_upperFixedPoint_growth
#print axioms FiniteJulia.residual_uniform_edge_bound_rpow
#print axioms FiniteJulia.harmonic_coeff_decay
#print axioms FiniteJulia.harmonic_coeff_decay_sharp
#print axioms FiniteJulia.julia_polynomial_rate_sharp
#print axioms FiniteJulia.julia_interval_polynomial_rate_sharp
#print axioms FiniteJulia.julia_coeff_polynomial_rate_sharp
#print axioms FiniteJulia.tetration_polynomial_rate_sharp

-- Milestone A & B OpenQuestions headline theorems
#print axioms FiniteJulia.halfPlane_exp_decay_zero
#print axioms FiniteJulia.halfPlane_poly_asymmetric_type_zero
#print axioms FiniteJulia.entire_wideStrip_doubleExp_decay_zero
#print axioms FiniteJulia.scalar_rh_formula
#print axioms FiniteJulia.juliaLimitField_rh_collapsed
#print axioms FiniteJulia.koenigs_quotient_analyticAt_tip
#print axioms FiniteJulia.koenigs_rh_exponential_decay
#print axioms FiniteJulia.juliaEval_upperFixedPoint_decay
#print axioms FiniteJulia.harmonic_coeff_decay_beta
#print axioms FiniteJulia.tetration_polynomial_rate_beta
#print axioms FiniteJulia.one_le_firstDefectOrder
#print axioms FiniteJulia.defectNorm_bound
#print axioms FiniteJulia.harmonic_coeff_decay_shifted
#print axioms FiniteJulia.julia_polynomial_rate_two_beta
#print axioms FiniteJulia.julia_interval_polynomial_rate_two_beta
#print axioms FiniteJulia.julia_coeff_polynomial_rate_two_beta
#print axioms FiniteJulia.tetration_polynomial_rate_two_beta
#print axioms FiniteJulia.zoomDefectSeq_tendsto
#print axioms FiniteJulia.zoomResidual_ne_zero
#print axioms FiniteJulia.harmonicError_cpow_asymptotic_limit
#print axioms FiniteJulia.harmonicError_conj_cpow_asymptotic_limit
#print axioms FiniteJulia.exists_nonzero_harmonic_limit
#print axioms FiniteJulia.harmonicError_oscillates
#print axioms FiniteJulia.julia_interval_error_lower_bound
#print axioms FiniteJulia.finite_julia_harmonic_oscillation
#print axioms FiniteJulia.juliaRoot_tendsto_exteriorRadius
#print axioms FiniteJulia.juliaRoot_subseq_liminf_eq_limsup
#print axioms FiniteJulia.critical_juliaRoot_tendsto
#print axioms FiniteJulia.angular_endpoint_empty_of_crit_le
#print axioms FiniteJulia.exact_growth_rate_and_angular_endpoint
