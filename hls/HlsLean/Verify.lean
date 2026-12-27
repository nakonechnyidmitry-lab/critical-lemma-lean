import HlsLean.Main
import Lean.Elab.Command

/-!
# Independent Axiom Verification of `HlsLean.Main`

1. Prints the exact kernel axiom dependencies of all 85 public theorems exported
   by `HlsLean.Main` via `#print axioms`.
2. Independently traverses the raw kernel `ConstantInfo` dependency graph
   (`type`, `value? (allowOpaque := true)`, and `recInfo.rules`) without calling
   `Lean.collectAxioms`, failing with a nonzero exit code if any theorem is
   missing, duplicated, depends on `sorryAx` or an `unsafe` declaration, or
   reaches any axiom outside `{propext, Classical.choice, Quot.sound}`.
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

section IndependentRawWalk

open Lean Elab Command

private def expectedTargets : Array Name := #[
  `HlsLean.Main.theorem_0_bound_and_existence,
  `HlsLean.Main.theorem_1_global_uniqueness_all_orders,
  `HlsLean.Main.theorem_2i_full_spectrum_and_kernel,
  `HlsLean.Main.theorem_3i_classification,
  `HlsLean.Main.theorem_3ii_strip_and_compactness,
  `HlsLean.Main.theorem_3iii_lane_emden,
  `HlsLean.Main.theorem_4_global_two_slot_all_orders,
  `HlsLean.Main.theorem_4_power_sharpness_all_orders,
  `HlsLean.Main.theorem_4_exact_local_constant,
  `HlsLean.Main.theorem_4_mazur_exponent_two,
  `HlsLean.Main.theorem_4_dual_unit_mazur,
  `HlsLean.Main.theorem_4_mixed_quadratic,
  `HlsLean.Main.theorem_4_dual_map,
  `HlsLean.Main.theorem_5_small_weight_bounds,
  `HlsLean.Main.pure_prop_15_conformal_dichotomy,
  `HlsLean.Main.theorem_6_smooth_analytic_hessian,
  `HlsLean.Main.remark_1_admissibility,
  `HlsLean.Main.nonvacuity_all_regimes,
  `HlsLean.Main.pure_endpoint_mass_identity,
  `HlsLean.Main.pure_endpoint_both_edges,
  `HlsLean.Main.pure_conformal_reduction_exact,
  `HlsLean.Main.pure_conformal_optimizer,
  `HlsLean.Main.pure_diagonal_hessian_exact,
  `HlsLean.Main.pure_lieb_diagonal_n4_alpha3_funk_hecke,
  `HlsLean.Main.pure_theorem_6_unified_with_lieb_diagonal,
  `HlsLean.Main.pure_prop_conformal_hessian_order,
  `HlsLean.Main.pure_prop_conformal_hessian_coefficients,
  `HlsLean.Main.pure_prop_conformal_hessian_four_squares,
  `HlsLean.Main.pure_prop_conformal_hessian_diag_curv,
  `HlsLean.Main.pure_prop_1_sym,
  `HlsLean.Main.pure_lem_1_rad_comp,
  `HlsLean.Main.pure_prop_8_chart,
  `HlsLean.Main.pure_prop_1_unweighted_smooth_at_zero,
  `HlsLean.Main.pure_prop_16_chord_variance_eq_trigamma,
  `HlsLean.Main.pure_section6_fixed_sign_product,
  `HlsLean.Main.pure_prop_2_tails_uniform,
  `HlsLean.Main.pure_prop_5_full_angular_spectrum,
  `HlsLean.Main.pure_lem_3_general_monotone_weights,
  `HlsLean.Main.pure_prop_7_morse_comp_full,
  `HlsLean.Main.pure_rem_1_admissibility_necessity,
  `HlsLean.Main.pure_prop_10_sublinear_strip,
  `HlsLean.Main.pure_prop_11_bounded_idx,
  `HlsLean.Main.pure_lem_7_and_prop_12_local_const,
  `HlsLean.Main.pure_prop_13_nonradial_comp,
  `HlsLean.Main.pure_rem_2_dual_dist,
  `HlsLean.Main.pure_prop_17_app_tp2,
  `HlsLean.Main.pure_theorem_1_exact_biimplication,
  `HlsLean.Main.pure_theorem_3ii_strong_varying_Lp,
  `HlsLean.Main.pure_rem_2_dual_mixed_bound,
  `HlsLean.Main.pure_section6_fixed_phase_product,
  `HlsLean.Main.pure_section6_dual_mixed_and_fixed_phase,
  `HlsLean.Main.pure_theorem_6_contDiffOn_open,
  `HlsLean.Main.pure_prop3_spatial_smoothness,
  `HlsLean.Main.I_m_eq,
  `HlsLean.Main.I_w_eq,
  `HlsLean.Main.N_slot_eq,
  `HlsLean.Main.N_eq,
  `HlsLean.Main.ℓ_thm5_eq,
  `HlsLean.Main.centered_mass,
  `HlsLean.Main.D_sq_mazur,
  `HlsLean.Main.firstSpace_eq,
  `HlsLean.Main.firstSpace_one,
  `HlsLean.Main.C₁Norm_eq,
  `HlsLean.Main.angular_norm_bounds,
  `HlsLean.Main.ratioSet_eq,
  `HlsLean.Main.localRatio_eq,
  `HlsLean.Main.nonnegative_distances,
  `HlsLean.Main.ratios_subset,
  `HlsLean.Main.c_bestReal_eq,
  `HlsLean.Main.c_locReal_eq,
  `HlsLean.Main.c_bestComplex_eq,
  `HlsLean.Main.c_locComplex_eq,
  `HlsLean.Main.ratioFamilies_forall,
  `HlsLean.Main.coefficient_limits_iff,
  `HlsLean.Main.small_weight_best_upper,
  `HlsLean.Main.small_weight_best_isBigO,
  `HlsLean.Main.translation_quotient_limit,
  `HlsLean.Main.small_weight_dichotomy,
  `HlsLean.Main.conformal_quotient,
  `HlsLean.Main.conformal_dichotomy,
  `HlsLean.Main.theorem_5_global_slope,
  `HlsLean.Main.theorem_5_local_slope,
  `HlsLean.Main.theorem_5_angular_rate,
  `HlsLean.Main.theorem_5_conformal_dichotomy_physical,
  `HlsLean.Main.theorem_5_physical_limits
]

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_cmd do
  let env ← getEnv
  unless expectedTargets.size == 85 && expectedTargets.toList.Nodup do
    throwError "Expected 85 distinct theorem names in Verify.lean, got {expectedTargets.size}"
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for n in expectedTargets do
    let some (.thmInfo _) := env.find? n
      | throwError "Missing public theorem {n}"
    if !visited.contains n then
      visited := visited.insert n
      stack := stack.push n
  let mut foundAxioms : Array Name := #[]
  let mut badAxioms : Array Name := #[]
  let mut unsafeDeps : Array Name := #[]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    let some ci := env.find? cur
      | throwError "Missing dependency {cur} in raw dependency walk"
    if ci.isUnsafe then
      unsafeDeps := unsafeDeps.push cur
    match ci with
    | .axiomInfo _ =>
      if !foundAxioms.contains cur then
        foundAxioms := foundAxioms.push cur
      if !allowedAxioms.contains cur && !badAxioms.contains cur then
        badAxioms := badAxioms.push cur
    | _ => pure ()
    for dep in ci.type.getUsedConstants do
      if !visited.contains dep then
        visited := visited.insert dep
        stack := stack.push dep
    if let some val := ci.value? (allowOpaque := true) then
      for dep in val.getUsedConstants do
        if !visited.contains dep then
          visited := visited.insert dep
          stack := stack.push dep
    if let .recInfo info := ci then
      for rule in info.rules do
        for dep in rule.rhs.getUsedConstants do
          if !visited.contains dep then
            visited := visited.insert dep
            stack := stack.push dep
  unless badAxioms.isEmpty do
    throwError "Forbidden axiom(s) reached in raw dependency walk: {badAxioms}"
  unless unsafeDeps.isEmpty do
    throwError "Unsafe declaration(s) reached in raw dependency walk: {unsafeDeps}"
  logInfo m!"PASS Verify independentRawWalk theorems={expectedTargets.size} visited={visited.size} axioms={foundAxioms} unsafe=0 sorry=0"

end IndependentRawWalk
