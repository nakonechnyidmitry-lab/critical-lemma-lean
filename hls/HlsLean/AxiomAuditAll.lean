import HlsLean.Main
import Lean.Elab.Frontend
import Lean.Elab.BuiltinCommand
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

/-!
# Audit of the public Stein–Weiss theorems

Run from the package root. Compare source headers with compiled imports
throughout the project graph. The only project edge inside the two
dictionaries is from PureBareThm5Defs to PureBareDefinitions.

Follow all public signatures through Init and Mathlib signatures, and
through both signatures and implementations in the dictionaries. Check
also dictionary declarations unused by the façade. Independently check
the transitive postulates of every loaded project declaration, including
private and generated declarations and the current driver.
-/

open Lean Elab Command

namespace HlsLean.Main

private def dictionary : Name := `HlsLean.PureBareDefinitions
private def supplement : Name := `HlsLean.PureBareThm5Defs
private def bridge : Name := `HlsLean.Foundations.PureBareCoreEquiv
private def surface : Name := `HlsLean.Main
private def driver : Name := `HlsLean.AxiomAuditAll

private def isDictionary (m : Name) : Bool := m == dictionary || m == supplement

private def project (m : Name) : Bool :=
  (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout" ||
    #[`BiharmonicLean, `KlpLean, `MaxCutLean].any (·.isPrefixOf m)

private def library (m : Name) : Bool :=
  (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Theorems proved in the façade. -/
private def directResults : Array Name := #[
  `theorem_0_bound_and_existence,
  `theorem_1_global_uniqueness_all_orders,
  `theorem_2i_full_spectrum_and_kernel,
  `theorem_3i_classification,
  `theorem_3ii_strip_and_compactness,
  `theorem_3iii_lane_emden,
  `theorem_4_global_two_slot_all_orders,
  `theorem_4_power_sharpness_all_orders,
  `theorem_4_exact_local_constant,
  `theorem_4_mazur_exponent_two,
  `theorem_4_dual_unit_mazur,
  `theorem_4_mixed_quadratic,
  `theorem_4_dual_map,
  `theorem_5_small_weight_bounds,
  `pure_prop_15_conformal_dichotomy,
  `theorem_6_smooth_analytic_hessian,
  `remark_1_admissibility,
  `nonvacuity_all_regimes
]

/-- Each group fixes its defining module, namespace and exact inventory.
Copies must preserve the entire type, universe parameters and proof reference. -/
private def leaves : Array (Name × Name × Array Name) := #[
  (`HlsLean.Foundations.ConformalPureSurface, `HlsLean.ConformalPure, #[
    `pure_endpoint_mass_identity,
    `pure_endpoint_both_edges,
    `pure_conformal_reduction_exact,
    `pure_conformal_optimizer,
    `pure_diagonal_hessian_exact
  ]),
  (`HlsLean.Foundations.FunkHeckeLiebCounterexample, `HlsLean.FunkHeckeEx, #[
    `pure_lieb_diagonal_n4_alpha3_funk_hecke,
    `pure_theorem_6_unified_with_lieb_diagonal
  ]),
  (`HlsLean.Foundations.ConformalHessianFourSquares, `HlsLean.ConformalHessian, #[
    `pure_prop_conformal_hessian_order,
    `pure_prop_conformal_hessian_coefficients,
    `pure_prop_conformal_hessian_four_squares,
    `pure_prop_conformal_hessian_diag_curv
  ]),
  (`HlsLean.Foundations.PaperPropositionsPart1, `HlsLean.PaperProps1, #[
    `pure_prop_1_sym,
    `pure_lem_1_rad_comp,
    `pure_prop_8_chart
  ]),
  (`HlsLean.Foundations.FinalPolishA, `HlsLean.FinalPolishA, #[
    `pure_prop_1_unweighted_smooth_at_zero,
    `pure_prop_16_chord_variance_eq_trigamma,
    `pure_section6_fixed_sign_product
  ]),
  (`HlsLean.Foundations.FinalPolishB, `HlsLean.FinalPolishB, #[
    `pure_prop_2_tails_uniform,
    `pure_prop_5_full_angular_spectrum,
    `pure_lem_3_general_monotone_weights,
    `pure_prop_7_morse_comp_full
  ]),
  (`HlsLean.Foundations.PaperPropositionsPart2, `HlsLean.PaperProps2, #[
    `pure_rem_1_admissibility_necessity,
    `pure_prop_10_sublinear_strip,
    `pure_prop_11_bounded_idx,
    `pure_lem_7_and_prop_12_local_const,
    `pure_prop_13_nonradial_comp,
    `pure_rem_2_dual_dist,
    `pure_prop_17_app_tp2
  ]),
  (`HlsLean.Foundations.ParityStrengthenings, `HlsLean.ParityPolish, #[
    `pure_theorem_1_exact_biimplication,
    `pure_theorem_3ii_strong_varying_Lp,
    `pure_rem_2_dual_mixed_bound,
    `pure_section6_fixed_phase_product,
    `pure_section6_dual_mixed_and_fixed_phase,
    `pure_theorem_6_contDiffOn_open,
    `pure_prop3_spatial_smoothness
  ]),
  (`HlsLean.Foundations.PureBareThm5Equiv, `HlsLean.PureBareThm5Equiv, #[
    `I_m_eq,
    `I_w_eq,
    `N_slot_eq,
    `N_eq,
    `ℓ_thm5_eq,
    `centered_mass,
    `D_sq_mazur,
    `firstSpace_eq,
    `firstSpace_one,
    `C₁Norm_eq,
    `angular_norm_bounds,
    `ratioSet_eq,
    `localRatio_eq,
    `nonnegative_distances,
    `ratios_subset,
    `c_bestReal_eq,
    `c_locReal_eq,
    `c_bestComplex_eq,
    `c_locComplex_eq,
    `ratioFamilies_forall,
    `coefficient_limits_iff,
    `small_weight_best_upper,
    `small_weight_best_isBigO,
    `translation_quotient_limit,
    `small_weight_dichotomy,
    `conformal_quotient,
    `conformal_dichotomy
  ])
]

/-- Each of the five small-weight results has its own source module. -/
private def smallWeight : Array (Name × Name) := #[
  (`HlsLean.Foundations.Thm5PureGlobalSlope, `theorem_5_global_slope),
  (`HlsLean.Foundations.Thm5PureLocalSlope, `theorem_5_local_slope),
  (`HlsLean.Foundations.Thm5PureAngularRate, `theorem_5_angular_rate),
  (`HlsLean.Foundations.Thm5PureConformal, `theorem_5_conformal_dichotomy_physical),
  (`HlsLean.Foundations.Thm5PurePhysicalLimits, `theorem_5_physical_limits)
]

private def moduleData (env : Environment) (m : Name) : CommandElabM ModuleData := do
  let some i := env.getModuleIdx? m | throwError "Missing module {m}"
  let some data := env.header.moduleData[i.toNat]? | throwError "No module data for {m}"
  return data

private def origin (env : Environment) (n : Name) : CommandElabM Name := do
  let some i := env.getModuleIdxFor? n | throwError "No imported origin for {n}"
  let some m := env.header.modules[i.toNat]? | throwError "Bad module index for {n}"
  return m.module

/-- Compare actual import headers, including the Init imports added by Lean. -/
private def checkHeader (env : Environment) (m : Name) : CommandElabM Unit := do
  let path := modToFilePath "." m "lean"
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, _, msgs) ← Parser.parseHeader input
  let compiled := (← moduleData env m).imports.map (·.module)
  if msgs.hasErrors || (Elab.headerToImports header).map (·.module) != compiled then
    throwError "Source and compiled imports disagree for {m}"
  if isDictionary m then
    let explicit := compiled.filter (· != `Init)
    unless explicit.any (fun imp => (`Mathlib).isPrefixOf imp) do
      throwError "No specific Mathlib imports in {m}"
    unless explicit.filter project == (if m == supplement then #[dictionary] else #[]) do
      throwError "Unexpected dictionary edge in {m}"
    for imp in explicit do
      if m == supplement && imp == dictionary then continue
      unless (`Mathlib).isPrefixOf imp && imp != `Mathlib do
        throwError "Expected a specific Mathlib import in {m}, got {imp}"

/-- Traverse each root independently, keeping the single dictionary edge explicit. -/
private def importsOf (env : Environment) (root : Name) :
    CommandElabM (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut pending := (← moduleData env root).imports.map (·.module)
  while let some m := pending.back? do
    pending := pending.pop
    if seen.contains m then continue
    if m == root || m == `HlsLean.MainCandidate || m == `HlsLean.Foundations.PureBareEquiv then
      throwError "Forbidden import {m} reachable from {root}"
    if isDictionary root && project m && !(root == supplement && m == dictionary) then
      throwError "Unexpected project dependency {m} below {root}"
    if m == `Mathlib then throwError "Monolithic import below {root}"
    seen := seen.insert m
    for imp in (← moduleData env m).imports do
      unless seen.contains imp.module do pending := pending.push imp.module
  return seen

private def checkImports (env : Environment) : CommandElabM (Nat × Nat × Nat × Nat) := do
  let base ← importsOf env dictionary
  let small ← importsOf env supplement
  let deps ← importsOf env surface
  let direct := (← moduleData env surface).imports.map (·.module)
  for m in #[dictionary, supplement, bridge] ++ leaves.map Prod.fst ++ smallWeight.map Prod.fst do
    unless direct.contains m && deps.contains m do throwError "Missing direct import {m}"
  unless small.contains dictionary do throwError "Missing base dictionary"
  for m in #[`HlsLean.MainCandidate, `HlsLean.Foundations.PureBareEquiv] do
    if (env.getModuleIdx? m).isSome then throwError "Legacy module loaded by audit: {m}"
  let mut checked := 0
  for entry in env.header.modules do
    if project entry.module then
      unless entry.module == surface || deps.contains entry.module do
        throwError "Extraneous project import in audit: {entry.module}"
      checkHeader env entry.module
      checked := checked + 1
  return (base.size, small.size, deps.size, checked)

/-- A re-export is a kernel theorem in the façade, with the exact source
theorem as its proof. A name-resolution alias alone cannot pass. -/
private def checkCopy (env : Environment) (m dest src : Name) : CommandElabM Unit := do
  let some (.thmInfo copy) := env.find? dest | throwError "Missing theorem {dest}"
  let some (.thmInfo orig) := env.find? src | throwError "Missing theorem {src}"
  unless (← origin env src) == m do throwError "Unexpected source module for {src}"
  unless copy.type == orig.type && copy.levelParams == orig.levelParams &&
      copy.value == mkConst src (orig.levelParams.map mkLevelParam) do
    throwError "Re-export mismatch between {dest} and {src}"

private def checkCopies (env : Environment) : CommandElabM Nat := do
  let mut matched := 0
  for (m, ns, results) in leaves do
    for short in results do
      checkCopy env m (surface ++ short) (ns ++ short)
      matched := matched + 1
  for (m, short) in smallWeight do
    checkCopy env m (surface ++ short) (Name.str `HlsLean.Thm5Pure ("pure_" ++ short.toString))
    matched := matched + 1
  return matched

/-- The theorem statements agree term for term after moving the dictionary.
This check needs only the lower-level theorems in the acyclic graph. -/
private def checkConformal (env : Environment) : CommandElabM Unit := do
  for key in #["conformal_reduction_exact", "conformal_optimizer", "diagonal_hessian_exact",
      "endpoint_mass_identity", "endpoint_both_edges"] do
    let n := Name.str surface ("pure_" ++ key)
    let src := Name.str `HlsLean.ConformalEndpoint ("bare_" ++ key)
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    let some (.thmInfo orig) := env.find? src | throwError "Missing theorem {src}"
    unless (← origin env src) == `HlsLean.Foundations.ConformalAndEndpointLimit do
      throwError "Unexpected origin for {src}"
    let translated := orig.type.replace fun
      | .const c us =>
        if (`HlsLean.Bare).isPrefixOf c then
          some (.const (c.replacePrefix `HlsLean.Bare `HlsLean.PureBare) us)
        else none
      | _ => none
    unless thm.type == translated do throwError "Signature mismatch between {n} and {src}"

/-- Extract dictionary references beyond the type. Projections in raw
expressions are included by Expr.getUsedConstants. -/
private def bodyReferences (env : Environment) (ci : ConstantInfo) :
    CommandElabM (Array Name) := do
  let mut refs := #[]
  if let some v := ci.value? (allowOpaque := true) then refs := v.getUsedConstants
  match ci with
  | .axiomInfo _ => throwError "Dictionary postulate {ci.name}"
  | .inductInfo ind =>
    refs := refs ++ ind.all.toArray ++ ind.ctors.toArray
    if isStructure env ind.name then
      for field in getStructureFields env ind.name do
        let some proj := getProjFnForField? env ind.name field
          | throwError "Missing projection {ind.name}.{field}"
        refs := refs.push proj
  | .ctorInfo ctor => refs := refs.push ctor.induct
  | .recInfo recInfo =>
    refs := refs ++ recInfo.all.toArray
    for rule in recInfo.rules do
      refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return refs

/-- Share the visited set across all statement roots. The second pass
checks even dictionary declarations outside the public dependency graph. -/
private def checkGraph (env : Environment) (roots : Array Name) :
    CommandElabM (Nat × Nat × Nat × Nat) := do
  let base ← moduleData env dictionary
  let small ← moduleData env supplement
  let allNames := base.constNames ++ small.constNames
  let mut seen : Std.HashSet Name := {}
  let mut count := 0
  let mut used := 0
  let mut publicTotal := 0
  for fromTypes in #[true, false] do
    let mut pending := if fromTypes then roots else allNames
    while let some n := pending.back? do
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let m ← origin env n
      let some ci := env.find? n | throwError "Unknown constant {n} from {m}"
      if (mkConst n).hasSorry then throwError "Placeholder in type closure"
      pending := pending ++ ci.type.getUsedConstants
      if isDictionary m then
        unless (`HlsLean.PureBare).isPrefixOf (privateToUserName n) do
          throwError "Unexpected dictionary name {n}"
        count := count + 1
        pending := pending ++ (← bodyReferences env ci)
      else
        unless library m do throwError "Forbidden origin {m} for {n}, public pass = {fromTypes}"
    if fromTypes then
      used := count
      publicTotal := seen.size
  unless count == base.constants.size + small.constants.size do
    throwError "Dictionary coverage mismatch {count} / {base.constants.size} + {small.constants.size}"
  return (publicTotal, used, seen.size, count)

private def checkAxioms (n : Name) : CommandElabM Unit := do
  let deps ← Lean.collectAxioms n
  for ax in deps do
    unless allowed.contains ax do throwError "Forbidden postulate {ax} in {n}"

/-- The census checks the reverse inclusion, including unexpected public names. -/
private def checkPublic (env : Environment) :
    CommandElabM (Array Name × Array Name) := do
  let names := directResults ++ leaves.flatMap (fun g => g.2.2) ++ smallWeight.map Prod.snd
  unless smallWeight.size == 5 && names.size == 85 && names.toList.Nodup do
    throwError "Expected 85 distinct named theorems including five small-weight results"
  let targets := names.map (surface ++ ·)
  let mut roots := #[]
  for short in names do
    let n := surface ++ short
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    unless (← origin env n) == surface do throwError "Wrong origin for {n}"
    checkAxioms n
    roots := roots ++ thm.type.getUsedConstants
  return (targets, roots)

private def checkDeclaration (m : Name) (ci : ConstantInfo) : CommandElabM Unit := do
  if let .axiomInfo _ := ci then throwError "Local postulate {ci.name} in {m}"
  if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
    throwError "Unfinished declaration {ci.name} in {m}"
  if let .recInfo info := ci then
    if info.rules.any (·.rhs.hasSorry) then throwError "Unfinished recursor {ci.name}"
  checkAxioms ci.name

/-- Include all project modules in the environment, even those unused by
the named proofs. Inspect the running audit itself from the local map. -/
private def census (env : Environment) (targets : Array Name) :
    CommandElabM (Nat × Nat × Nat × Nat) := do
  unless env.mainModule == driver do throwError "Run this file as {driver}"
  let mut hls := 0
  let mut other := 0
  let mut decls := 0
  let mut unexpected : Array Name := #[]
  let mut found := 0
  for entry in env.header.modules do
    let m := entry.module
    let some i := env.getModuleIdx? m | throwError "Missing index for {m}"
    for (a, b) in aliasExtension.getModuleEntries env i do
      if surface.isPrefixOf a then throwError "Alias {a} for {b} in {m}"
    let data ← moduleData env m
    unless project m do
      if let some n := data.constNames.find? (surface.isPrefixOf ·) then
        throwError "Foreign declaration {n} in {m}"
      continue
    unless entry.hasData do throwError "No loaded declarations for {m}"
    if (`HlsLean).isPrefixOf m then hls := hls + 1 else other := other + 1
    for ci in data.constants do
      checkDeclaration m ci
      let n := ci.name
      if (surface.isPrefixOf n && (ci.isTheorem || !n.isInternal)) ||
          (m == surface && !isPrivateName n && !n.isInternal) then
        unless m == surface && ci.isTheorem && targets.contains n do
          unexpected := unexpected.push n
          continue
        found := found + 1
    decls := decls + data.constants.size
  unless found == targets.size do throwError "Public inventory mismatch {found} / {targets.size}"
  let mut localCount := 0
  for (n, ci) in env.constants.map₂ do
    if surface.isPrefixOf n then throwError "Audit introduced a public name {n}"
    checkDeclaration driver ci
    localCount := localCount + 1
  unless unexpected.isEmpty do throwError "Unlisted declarations {unexpected}"
  return (hls, other, decls, localCount)

private def audit : CommandElabM Unit := do
  let env ← getEnv
  let (base, small, deps, headers) ← checkImports env
  let copies ← checkCopies env
  checkConformal env
  let (targets, roots) ← checkPublic env
  let (symbols, used, total, full) ← checkGraph env roots
  let (hls, other, decls, localCount) ← census env targets
  logInfo m!"PASS Main theorems={targets.size} exactCopies={copies} conformalMatches=5 thm5={smallWeight.size} typeLeaks=0\n\
    baseImports={base} thm5Imports={small} baseProjectImports=0 thm5ProjectImports=1\n\
    headers={headers} mainImports={deps} legacyEquiv=0\n\
    typeSymbols={symbols} dictionaryUsed={used} fullSymbols={total} dictionarySize={full}\n\
    loadedHLS={hls} otherProjectModules={other} importedDecls={decls} auditDecls={localCount}\n\
    localAxioms=0 forbiddenAxioms=0 placeholders=0 allowedPostulates={allowed}"

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_cmd audit

end HlsLean.Main
