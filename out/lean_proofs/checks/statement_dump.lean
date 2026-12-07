import Bias
set_option pp.all true
#print Bias.contract
#print Bias.cov
#print Bias.blockOf
#print Bias.cbbCount
#print Bias.mbbCount
#print Bias.UniformlyToZero
#print Bias.UniformlyRootM
#print Bias.UniformlyBounded
#print Bias.UniformlyConsistent
#print Bias.betaOf
#print Bias.HOf
#print Bias.ROf
#print Bias.COf
#print Bias.SigmaOf
#print Bias.Fplug
#print Bias.wOf
#print Bias.phiPlug
#print Bias.BoundedInProbability
#print Bias.UniformlyIntegrable
#print Bias.lag
#check @Bias.integral_mulVec
#print axioms Bias.integral_mulVec
#check @Bias.integral_quadratic_form
#print axioms Bias.integral_quadratic_form
#check @Bias.integrable_quadratic_form
#print axioms Bias.integrable_quadratic_form
#check @Bias.B2_second_term
#print axioms Bias.B2_second_term
#check @Bias.B4_mean_delta2
#print axioms Bias.B4_mean_delta2
#check @Bias.B4_algebra
#print axioms Bias.B4_algebra
#check @Bias.B4_bias_formula
#print axioms Bias.B4_bias_formula
#check @Bias.inv_smul_of_ne_zero
#print axioms Bias.inv_smul_of_ne_zero
#check @Bias.B5_scaling_invariance
#print axioms Bias.B5_scaling_invariance
#check @Bias.B5_contract_scales
#print axioms Bias.B5_contract_scales
#check @Bias.B5_C_scales
#print axioms Bias.B5_C_scales
#check @Bias.B6_ols_score_affine
#print axioms Bias.B6_ols_score_affine
#check @Bias.B6_ols_second_derivative_zero
#print axioms Bias.B6_ols_second_derivative_zero
#check @Bias.B6_ols_bias
#print axioms Bias.B6_ols_bias
#check @Bias.DB1_expected_counts
#print axioms Bias.DB1_expected_counts
#check @Bias.DB1_fails_for_moving_block
#print axioms Bias.DB1_fails_for_moving_block
#check @Bias.DB2_control_variate_mean
#print axioms Bias.DB2_control_variate_mean
#check @Bias.DB2_estimator_mean
#print axioms Bias.DB2_estimator_mean
#check @Bias.sum_outer_eq_gram
#print axioms Bias.sum_outer_eq_gram
#check @Bias.DB3_score_at_estimate
#print axioms Bias.DB3_score_at_estimate
#check @Bias.DB3_weighted_normal_equations
#print axioms Bias.DB3_weighted_normal_equations
#check @Bias.DB3_control_variate_ols
#print axioms Bias.DB3_control_variate_ols
#check @Bias.eq_4_4_vector
#print axioms Bias.eq_4_4_vector
#check @Bias.eq_4_4
#print axioms Bias.eq_4_4
#check @Bias.DB2_summand_orders
#print axioms Bias.DB2_summand_orders
#check @Bias.DB2_variance_ratio
#print axioms Bias.DB2_variance_ratio
#check @Bias.root_error_bound
#print axioms Bias.root_error_bound
#check @Bias.B9_lipschitz_constant_bounded
#print axioms Bias.B9_lipschitz_constant_bounded
#check @Bias.B9_root_T_consistency_of_score
#print axioms Bias.B9_root_T_consistency_of_score
#check @Bias.B9_root_T_consistency
#print axioms Bias.B9_root_T_consistency
#check @Bias.lipschitz_of_assumption_C
#print axioms Bias.lipschitz_of_assumption_C
#check @Bias.B9_root_T_consistency_of_C_of_score
#print axioms Bias.B9_root_T_consistency_of_C_of_score
#check @Bias.B9_root_T_consistency_of_C
#print axioms Bias.B9_root_T_consistency_of_C
#check @Bias.average_norm_boundedInProbability
#print axioms Bias.average_norm_boundedInProbability
#check @Bias.moment_of_linear_bound
#print axioms Bias.moment_of_linear_bound
#check @Bias.measurable_coord
#print axioms Bias.measurable_coord
#check @Bias.coord_tendstoInMeasure
#print axioms Bias.coord_tendstoInMeasure
#check @Bias.coord_le_one_add_sq
#print axioms Bias.coord_le_one_add_sq
#check @Bias.coord_mul_le_sq
#print axioms Bias.coord_mul_le_sq
#check @Bias.B7_mean_tendsto_zero_of_uniformlyIntegrable
#print axioms Bias.B7_mean_tendsto_zero_of_uniformlyIntegrable
#check @Bias.B7_variance_of_uniformlyIntegrable
#print axioms Bias.B7_variance_of_uniformlyIntegrable
#check @Bias.sq_rpow_half
#print axioms Bias.sq_rpow_half
#check @Bias.sq_norm_uniformlyIntegrable_of_moment
#print axioms Bias.sq_norm_uniformlyIntegrable_of_moment
#check @Bias.B7_mean_tendsto_zero
#print axioms Bias.B7_mean_tendsto_zero
#check @Bias.B7_variance
#print axioms Bias.B7_variance
#check @Bias.bilinear_coord
#print axioms Bias.bilinear_coord
#check @Bias.amgm_three
#print axioms Bias.amgm_three
#check @Bias.B1_ols_remainder
#print axioms Bias.B1_ols_remainder
#check @Bias.B1_ols_remainder_moment
#print axioms Bias.B1_ols_remainder_moment
#check @Bias.B1_expansion_bias
#print axioms Bias.B1_expansion_bias
#check @Bias.B1_exact_bias_of_mean_remainder
#print axioms Bias.B1_exact_bias_of_mean_remainder
#check @Bias.tendsto_scaled_mean_of_abs
#print axioms Bias.tendsto_scaled_mean_of_abs
#check @Bias.B1_exact_bias
#print axioms Bias.B1_exact_bias
#check @Bias.B1_remainder_rate
#print axioms Bias.B1_remainder_rate
#check @Bias.B4_exact_bias_formula
#print axioms Bias.B4_exact_bias_formula
#check @Bias.sigma_replacement
#print axioms Bias.sigma_replacement
#check @Bias.mul_rpow_le_half_sum
#print axioms Bias.mul_rpow_le_half_sum
#check @Bias.abs_coord_le
#print axioms Bias.abs_coord_le
#check @Bias.B3_exact_covariance_of_uniformlyIntegrable
#print axioms Bias.B3_exact_covariance_of_uniformlyIntegrable
#check @Bias.abs_scaled_coord_le
#print axioms Bias.abs_scaled_coord_le
#check @Bias.uniformlyIntegrable_of_le_mul
#print axioms Bias.uniformlyIntegrable_of_le_mul
#check @Bias.B3_exact_covariance
#print axioms Bias.B3_exact_covariance
#check @Bias.sqrt_nat_cases
#print axioms Bias.sqrt_nat_cases
#check @Bias.tendsto_sqrt_nat
#print axioms Bias.tendsto_sqrt_nat
#check @Bias.scaled_sum_le
#print axioms Bias.scaled_sum_le
#check @Bias.bounded_scaled_increment
#print axioms Bias.bounded_scaled_increment
#check @Bias.prob_outside_ball
#print axioms Bias.prob_outside_ball
#check @Bias.B1_remainder_bound
#print axioms Bias.B1_remainder_bound
#check @Bias.B1_expansion_remainder
#print axioms Bias.B1_expansion_remainder
#check @Bias.boundedInProbability_const
#print axioms Bias.boundedInProbability_const
#check @Bias.lipschitz_derivative_remainder
#print axioms Bias.lipschitz_derivative_remainder
#check @Bias.B3_remainder_bound_norm
#print axioms Bias.B3_remainder_bound_norm
#check @Bias.B3_remainder_bound
#print axioms Bias.B3_remainder_bound
#check @Bias.B3_expansion_remainder
#print axioms Bias.B3_expansion_remainder
#check @Bias.B3_expansion_remainder_of_tendsto
#print axioms Bias.B3_expansion_remainder_of_tendsto
#check @Bias.integrable_pow_of_memLp_four
#print axioms Bias.integrable_pow_of_memLp_four
#check @Bias.indepFun_sum_next
#print axioms Bias.indepFun_sum_next
#check @Bias.memLp_partial_sum
#print axioms Bias.memLp_partial_sum
#check @Bias.product_moment
#print axioms Bias.product_moment
#check @Bias.partial_sum_mean
#print axioms Bias.partial_sum_mean
#check @Bias.partial_sum_second_moment
#print axioms Bias.partial_sum_second_moment
#check @Bias.partial_sum_fourth_moment
#print axioms Bias.partial_sum_fourth_moment
#check @Bias.eq_2_5a
#print axioms Bias.eq_2_5a
#check @Bias.mean_second_moment
#print axioms Bias.mean_second_moment
#check @Bias.eq_2_5b
#print axioms Bias.eq_2_5b
#check @Bias.gap_sd_ratio
#print axioms Bias.gap_sd_ratio
#check @Bias.gap_variance
#print axioms Bias.gap_variance
#check @Bias.indepFun_sums_next
#print axioms Bias.indepFun_sums_next
#check @Bias.pair_moment
#print axioms Bias.pair_moment
#check @Bias.memLp_sq_of_memLp_four
#print axioms Bias.memLp_sq_of_memLp_four
#check @Bias.memLp_sum_sq
#print axioms Bias.memLp_sum_sq
#check @Bias.sum_sq_mean
#print axioms Bias.sum_sq_mean
#check @Bias.sum_sq_second_moment
#print axioms Bias.sum_sq_second_moment
#check @Bias.sum_sq_partial_sum_sq_moment
#print axioms Bias.sum_sq_partial_sum_sq_moment
#check @Bias.sample_variance_moments
#print axioms Bias.sample_variance_moments
#check @Bias.ols_estimator_error
#print axioms Bias.ols_estimator_error
#check @Bias.ols_hessian_constant
#print axioms Bias.ols_hessian_constant
#check @Bias.ols_expansion_orders
#print axioms Bias.ols_expansion_orders
#check @Bias.ols_moment_reduction
#print axioms Bias.ols_moment_reduction
#check @Bias.weight_split_le
#print axioms Bias.weight_split_le
#check @Bias.second_moment_about
#print axioms Bias.second_moment_about
#check @Bias.T1_expected_naive_loss
#print axioms Bias.T1_expected_naive_loss
#check @Bias.T1_nuisance_rewrite
#print axioms Bias.T1_nuisance_rewrite
#check @Bias.T3_corrected_loss_unbiased
#print axioms Bias.T3_corrected_loss_unbiased
#check @Bias.T3_without_bias_terms
#print axioms Bias.T3_without_bias_terms
#check @Bias.T5_expected_square_difference
#print axioms Bias.T5_expected_square_difference
#check @Bias.T5_scaled_square_unbiased
#print axioms Bias.T5_scaled_square_unbiased
#check @Bias.T5_conditional_gap
#print axioms Bias.T5_conditional_gap
#check @Bias.T5_gap_mean_zero
#print axioms Bias.T5_gap_mean_zero
#check @Bias.T6_bias_term_gap
#print axioms Bias.T6_bias_term_gap
#check @Bias.T6_unconditional_mean
#print axioms Bias.T6_unconditional_mean
#check @Bias.T6_differential_shift
#print axioms Bias.T6_differential_shift
#check @Bias.T6_minus_sign_is_wrong
#print axioms Bias.T6_minus_sign_is_wrong
#check @Bias.one_le_sqrt_of_two_le
#print axioms Bias.one_le_sqrt_of_two_le
#check @Bias.measureReal_le_of_subset_union
#print axioms Bias.measureReal_le_of_subset_union
#check @Bias.uniformlyRootM_add
#print axioms Bias.uniformlyRootM_add
#check @Bias.uniformlyRootM_const_mul
#print axioms Bias.uniformlyRootM_const_mul
#check @Bias.uniformlyRootM_sum
#print axioms Bias.uniformlyRootM_sum
#check @Bias.uniformlyRootM_of_sq_moment
#print axioms Bias.uniformlyRootM_of_sq_moment
#check @Bias.uniformlyRootM_of_abs_moment
#print axioms Bias.uniformlyRootM_of_abs_moment
#check @Bias.uniformlyRootM_det
#print axioms Bias.uniformlyRootM_det
#check @Bias.uniformlyBounded_of_rootM
#print axioms Bias.uniformlyBounded_of_rootM
#check @Bias.uniformlyBounded_add_const
#print axioms Bias.uniformlyBounded_add_const
#check @Bias.uniformlyToZero_add
#print axioms Bias.uniformlyToZero_add
#check @Bias.uniformlyToZero_sum
#print axioms Bias.uniformlyToZero_sum
#check @Bias.uniformlyToZero_mul_bounded
#print axioms Bias.uniformlyToZero_mul_bounded
#check @Bias.uniformlyToZero_det
#print axioms Bias.uniformlyToZero_det
#check @Bias.sample_mean_uniformlyToZero
#print axioms Bias.sample_mean_uniformlyToZero
#check @Bias.uniformlyConsistent_pi
#print axioms Bias.uniformlyConsistent_pi
#check @Bias.continuous_coord_uniformlyToZero
#print axioms Bias.continuous_coord_uniformlyToZero
#check @Bias.B8_plugin
#print axioms Bias.B8_plugin
#check @Bias.uniformlyRootM_congr
#print axioms Bias.uniformlyRootM_congr
#check @Bias.sum_sq_moment_le
#print axioms Bias.sum_sq_moment_le
#check @Bias.sum_centered_prod
#print axioms Bias.sum_centered_prod
#check @Bias.sample_cov_rootM_of_second_moments
#print axioms Bias.sample_cov_rootM_of_second_moments
#check @Bias.second_moments_of_fourth
#print axioms Bias.second_moments_of_fourth
#check @Bias.sample_cov_rootM
#print axioms Bias.sample_cov_rootM
#check @Bias.Fplug_linear
#print axioms Bias.Fplug_linear
#check @Bias.phiPlug_continuousAt
#print axioms Bias.phiPlug_continuousAt
#check @Bias.tendsto_zero_of_eventually_le
#print axioms Bias.tendsto_zero_of_eventually_le
#check @Bias.rpow_add_le_two_rpow
#print axioms Bias.rpow_add_le_two_rpow
#check @Bias.integrable_of_rpow_moment
#print axioms Bias.integrable_of_rpow_moment
#check @Bias.integrable_of_nonneg_le
#print axioms Bias.integrable_of_nonneg_le
#check @Bias.boundedInProbability_of_moment
#print axioms Bias.boundedInProbability_of_moment
#check @Bias.tendstoInMeasure_add
#print axioms Bias.tendstoInMeasure_add
#check @Bias.tendstoInMeasure_mul_bounded
#print axioms Bias.tendstoInMeasure_mul_bounded
#check @Bias.boundedInProbability_mono
#print axioms Bias.boundedInProbability_mono
#check @Bias.measurable_tail
#print axioms Bias.measurable_tail
#check @Bias.tail_nonneg
#print axioms Bias.tail_nonneg
#check @Bias.tail_le_self
#print axioms Bias.tail_le_self
#check @Bias.tail_anti
#print axioms Bias.tail_anti
#check @Bias.tail_mono
#print axioms Bias.tail_mono
#check @Bias.tail_add
#print axioms Bias.tail_add
#check @Bias.tail_le_rpow
#print axioms Bias.tail_le_rpow
#check @Bias.integrable_tail
#print axioms Bias.integrable_tail
#check @Bias.uniformlyIntegrable_of_abs_le
#print axioms Bias.uniformlyIntegrable_of_abs_le
#check @Bias.UniformlyIntegrable
#print axioms Bias.UniformlyIntegrable
#check @Bias.uniformlyIntegrable_add
#print axioms Bias.uniformlyIntegrable_add
#check @Bias.uniformlyIntegrable_const
#print axioms Bias.uniformlyIntegrable_const
#check @Bias.uniformlyIntegrable_sub
#print axioms Bias.uniformlyIntegrable_sub
#check @Bias.UniformlyIntegrable
#print axioms Bias.UniformlyIntegrable
#check @Bias.UniformlyIntegrable
#print axioms Bias.UniformlyIntegrable
#check @Bias.tendsto_integral_of_uniformlyIntegrable
#print axioms Bias.tendsto_integral_of_uniformlyIntegrable
#check @Bias.uniformlyIntegrable_of_moment
#print axioms Bias.uniformlyIntegrable_of_moment
#check @Bias.tendsto_integral_of_tendstoInMeasure
#print axioms Bias.tendsto_integral_of_tendstoInMeasure
#check @Bias.tendstoInMeasure_of_le_off
#print axioms Bias.tendstoInMeasure_of_le_off
#check @Bias.boundedInProbability_of_tendstoInMeasure
#print axioms Bias.boundedInProbability_of_tendstoInMeasure
#check @Bias.boundedInProbability_of_le_off
#print axioms Bias.boundedInProbability_of_le_off
#check @Bias.boundedInProbability_const_le
#print axioms Bias.boundedInProbability_const_le
#check @Bias.boundedInProbability_add
#print axioms Bias.boundedInProbability_add
#check @Bias.boundedInProbability_mul
#print axioms Bias.boundedInProbability_mul
#check @Bias.tendsto_prob_ge_of_scaled_bounded
#print axioms Bias.tendsto_prob_ge_of_scaled_bounded
#check @Bias.sum_lag_le
#print axioms Bias.sum_lag_le
#check @Bias.mean_rootT_bounded_of_autocov
#print axioms Bias.mean_rootT_bounded_of_autocov
#check @Bias.boundedInProbability_finset_sum
#print axioms Bias.boundedInProbability_finset_sum
#check @Bias.opNorm_le_sum_entries
#print axioms Bias.opNorm_le_sum_entries
#check @Bias.P1_of_summable_autocovariances
#print axioms Bias.P1_of_summable_autocovariances
#check @Bias.tendstoInMeasure_of_rootT_bounded
#print axioms Bias.tendstoInMeasure_of_rootT_bounded
#check @Bias.P4_tendsto
#print axioms Bias.P4_tendsto
#check @Bias.P4_tendsto_of_P1
#print axioms Bias.P4_tendsto_of_P1
#check @Bias.integral_abs_tendsto_zero_of_scaled
#print axioms Bias.integral_abs_tendsto_zero_of_scaled
#check @Bias.hyp2_beta
#print axioms Bias.hyp2_beta
#check @Bias.hyp2_H
#print axioms Bias.hyp2_H
#check @Bias.hyp2_R
#print axioms Bias.hyp2_R
#check @Bias.hyp2_sample_mean
#print axioms Bias.hyp2_sample_mean
#check @Bias.eLpNorm_one_tail
#print axioms Bias.eLpNorm_one_tail
#check @Bias.uniformlyIntegrable_iff_uniformIntegrable
#print axioms Bias.uniformlyIntegrable_iff_uniformIntegrable
