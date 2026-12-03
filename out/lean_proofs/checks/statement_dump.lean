import Bias
set_option pp.all true
#print Bias.contract
#print Bias.cov
#print Bias.blockOf
#print Bias.cbbCount
#print Bias.mbbCount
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
