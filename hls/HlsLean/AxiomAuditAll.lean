import HlsLean.Main
import Lean.Elab.Print
import Lean.Util.CollectAxioms

/-!
# Exhaustive Axiom Audit for `HlsLean.Main` (`HlsLean.AxiomAuditAll`)

Prints the exact axiom dependencies of EVERY top-level theorem in `HlsLean.Main`, and
programmatically verifies via `Lean.collectAxioms` that every declaration in `HlsLean.Main`,
`HlsLean.BareDefinitions`, and `HlsLean.Foundations.BareBridge` depends **strictly** on the
three standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` — with zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

#print axioms HlsLean.Main.theorem_0_stein_weiss_bound_and_lieb_existence
#print axioms HlsLean.Main.theorem_1_weighted_hls_uniqueness
#print axioms HlsLean.Main.theorem_1_unweighted_hls_uniqueness
#print axioms HlsLean.Main.theorem_2_nondegeneracy_morse_index
#print axioms HlsLean.Main.theorem_3_global_classification
#print axioms HlsLean.Main.theorem_4_bianchi_egnell_stability
#print axioms HlsLean.Main.theorem_5_small_weight_dichotomy
#print axioms HlsLean.Main.theorem_6_sharp_constant_convexity_hessian
#print axioms HlsLean.Main.theorem_6b_sharp_constant_smooth_C1
#print axioms HlsLean.Main.theorem_7_fractional_lane_emden
#print axioms HlsLean.Main.nonvacuity_witness_lieb_bubble

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.Main.theorem_0_stein_weiss_bound_and_lieb_existence,
    `HlsLean.Main.theorem_1_weighted_hls_uniqueness,
    `HlsLean.Main.theorem_1_unweighted_hls_uniqueness,
    `HlsLean.Main.theorem_2_nondegeneracy_morse_index,
    `HlsLean.Main.theorem_3_global_classification,
    `HlsLean.Main.theorem_4_bianchi_egnell_stability,
    `HlsLean.Main.theorem_5_small_weight_dichotomy,
    `HlsLean.Main.theorem_6_sharp_constant_convexity_hessian,
    `HlsLean.Main.theorem_6b_sharp_constant_smooth_C1,
    `HlsLean.Main.theorem_7_fractional_lane_emden,
    `HlsLean.Main.nonvacuity_witness_lieb_bubble
  ]
  for name in targets do
    let deps ← collectAxioms name
    for a in deps do
      unless allowed.contains a do
        throwError "FORBIDDEN AXIOM in {name}: {a}"
    let some info := env.find? name
      | throwError "Missing theorem {name}"
    for c in info.type.getUsedConstants do
      if `HlsLean |>.isPrefixOf c then
        unless (`HlsLean.Bare).isPrefixOf c do
          throwError "NON-BARE INTERNAL CONSTANT in type of {name}: {c}"
  let mut checkedMods : Array Name := #[]
  let mut totalDecls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `HlsLean.Main || mod == `HlsLean.BareDefinitions ||
        mod == `HlsLean.Foundations.BareBridge do continue
    checkedMods := checkedMods.push mod
    for decl in data.constants do
      let name := decl.name
      if let .axiomInfo _ := decl then
        throwError "FORBIDDEN LOCAL AXIOM DECLARATION in {mod}: {name}"
      let deps ← collectAxioms name
      for a in deps do
        unless allowed.contains a do
          throwError "FORBIDDEN AXIOM in {mod}.{name}: {a}"
      totalDecls := totalDecls + 1
  for req in #[`HlsLean.Main, `HlsLean.BareDefinitions, `HlsLean.Foundations.BareBridge] do
    unless checkedMods.contains req do
      throwError "Required module missing from audit: {req}"
  logInfo m!"ALL-CLEAR AXIOM + BARE-TYPE AUDIT PASSED: {targets.size} main theorems (100% pure Mathlib + HlsLean.Bare types) + {totalDecls} total declarations across {checkedMods.size} modules strictly in [propext, Classical.choice, Quot.sound]"
