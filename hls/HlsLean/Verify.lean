import HlsLean.Main

/-!
# Independent Axiom Verification of `HlsLean.Main`

Prints the exact kernel axiom dependencies of all 85 public theorems exported
by `HlsLean.Main`. Every output must be a subset of
`{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

#print axioms HlsLean.Main.theorem_0_bound_and_existence
#print axioms HlsLean.Main.theorem_1_global_uniqueness_all_orders
#print axioms HlsLean.Main.theorem_2i_full_spectrum_and_kernel
#print axioms HlsLean.Main.theorem_3i_classification
#print axioms HlsLean.Main.theorem_3ii_strip_and_compactness
#print axioms HlsLean.Main.theorem_3iii_lane_emden
#print axioms HlsLean.Main.theorem_4_global_two_slot_all_orders
#print axioms HlsLean.Main.theorem_4_power_sharpness_all_orders
#print axioms HlsLean.Main.theorem_4_exact_local_constant
#print axioms HlsLean.Main.theorem_4_mazur_exponent_two
#print axioms HlsLean.Main.theorem_4_dual_unit_mazur
#print axioms HlsLean.Main.theorem_4_mixed_quadratic
#print axioms HlsLean.Main.theorem_4_dual_map
#print axioms HlsLean.Main.theorem_5_small_weight_bounds
#print axioms HlsLean.Main.pure_prop_15_conformal_dichotomy
#print axioms HlsLean.Main.theorem_6_smooth_analytic_hessian
#print axioms HlsLean.Main.remark_1_admissibility
#print axioms HlsLean.Main.nonvacuity_all_regimes
#print axioms HlsLean.Main.pure_endpoint_mass_identity
#print axioms HlsLean.Main.pure_endpoint_both_edges
#print axioms HlsLean.Main.pure_conformal_reduction_exact
#print axioms HlsLean.Main.pure_conformal_optimizer
#print axioms HlsLean.Main.pure_diagonal_hessian_exact
#print axioms HlsLean.Main.pure_lieb_diagonal_n4_alpha3_funk_hecke
#print axioms HlsLean.Main.pure_theorem_6_unified_with_lieb_diagonal
#print axioms HlsLean.Main.pure_prop_conformal_hessian_order
#print axioms HlsLean.Main.pure_prop_conformal_hessian_coefficients
#print axioms HlsLean.Main.pure_prop_conformal_hessian_four_squares
#print axioms HlsLean.Main.pure_prop_conformal_hessian_diag_curv
#print axioms HlsLean.Main.pure_prop_1_sym
#print axioms HlsLean.Main.pure_lem_1_rad_comp
#print axioms HlsLean.Main.pure_prop_8_chart
#print axioms HlsLean.Main.pure_prop_1_unweighted_smooth_at_zero
#print axioms HlsLean.Main.pure_prop_16_chord_variance_eq_trigamma
#print axioms HlsLean.Main.pure_section6_fixed_sign_product
#print axioms HlsLean.Main.pure_prop_2_tails_uniform
#print axioms HlsLean.Main.pure_prop_5_full_angular_spectrum
#print axioms HlsLean.Main.pure_lem_3_general_monotone_weights
#print axioms HlsLean.Main.pure_prop_7_morse_comp_full
#print axioms HlsLean.Main.pure_rem_1_admissibility_necessity
#print axioms HlsLean.Main.pure_prop_10_sublinear_strip
#print axioms HlsLean.Main.pure_prop_11_bounded_idx
#print axioms HlsLean.Main.pure_lem_7_and_prop_12_local_const
#print axioms HlsLean.Main.pure_prop_13_nonradial_comp
#print axioms HlsLean.Main.pure_rem_2_dual_dist
#print axioms HlsLean.Main.pure_prop_17_app_tp2
#print axioms HlsLean.Main.pure_theorem_1_exact_biimplication
#print axioms HlsLean.Main.pure_theorem_3ii_strong_varying_Lp
#print axioms HlsLean.Main.pure_rem_2_dual_mixed_bound
#print axioms HlsLean.Main.pure_section6_fixed_phase_product
#print axioms HlsLean.Main.pure_section6_dual_mixed_and_fixed_phase
#print axioms HlsLean.Main.pure_theorem_6_contDiffOn_open
#print axioms HlsLean.Main.pure_prop3_spatial_smoothness
#print axioms HlsLean.Main.I_m_eq
#print axioms HlsLean.Main.I_w_eq
#print axioms HlsLean.Main.N_slot_eq
#print axioms HlsLean.Main.N_eq
#print axioms HlsLean.Main.ℓ_thm5_eq
#print axioms HlsLean.Main.centered_mass
#print axioms HlsLean.Main.D_sq_mazur
#print axioms HlsLean.Main.firstSpace_eq
#print axioms HlsLean.Main.firstSpace_one
#print axioms HlsLean.Main.C₁Norm_eq
#print axioms HlsLean.Main.angular_norm_bounds
#print axioms HlsLean.Main.ratioSet_eq
#print axioms HlsLean.Main.localRatio_eq
#print axioms HlsLean.Main.nonnegative_distances
#print axioms HlsLean.Main.ratios_subset
#print axioms HlsLean.Main.c_bestReal_eq
#print axioms HlsLean.Main.c_locReal_eq
#print axioms HlsLean.Main.c_bestComplex_eq
#print axioms HlsLean.Main.c_locComplex_eq
#print axioms HlsLean.Main.ratioFamilies_forall
#print axioms HlsLean.Main.coefficient_limits_iff
#print axioms HlsLean.Main.small_weight_best_upper
#print axioms HlsLean.Main.small_weight_best_isBigO
#print axioms HlsLean.Main.translation_quotient_limit
#print axioms HlsLean.Main.small_weight_dichotomy
#print axioms HlsLean.Main.conformal_quotient
#print axioms HlsLean.Main.conformal_dichotomy
#print axioms HlsLean.Main.theorem_5_global_slope
#print axioms HlsLean.Main.theorem_5_local_slope
#print axioms HlsLean.Main.theorem_5_angular_rate
#print axioms HlsLean.Main.theorem_5_conformal_dichotomy_physical
#print axioms HlsLean.Main.theorem_5_physical_limits
