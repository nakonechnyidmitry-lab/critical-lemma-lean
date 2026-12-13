import HlsLean.MainCandidate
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

namespace HlsLean.AxiomAuditCandidate

private def dictionary : Name := `HlsLean.PureBareDefinitions
private def supplement : Name := `HlsLean.PureBareThm5Defs
private def bridge : Name := `HlsLean.Foundations.PureBareCoreEquiv
private def surface : Name := `HlsLean.MainCandidate
private def driver : Name := `HlsLean.AxiomAuditCandidate

private def isDictionary (m : Name) : Bool := m == dictionary || m == supplement

private def project (m : Name) : Bool :=
  (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout" ||
    #[`BiharmonicLean, `KlpLean, `MaxCutLean].any (·.isPrefixOf m)

private def library (m : Name) : Bool :=
  (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Theorems proved in the façade. The fingerprints include all implicit arguments. -/
private def directResults : Array (Name × UInt64) := #[
  (`theorem_0_bound_and_existence, 2124964748),
  (`theorem_1_global_uniqueness_all_orders, 743223303),
  (`theorem_2i_full_spectrum_and_kernel, 2975913870),
  (`theorem_3i_classification, 1417787489),
  (`theorem_3ii_strip_and_compactness, 994871423),
  (`theorem_3iii_lane_emden, 3433331181),
  (`theorem_4_global_two_slot_all_orders, 3192237456),
  (`theorem_4_power_sharpness_all_orders, 2338009270),
  (`theorem_4_exact_local_constant, 1482824885),
  (`theorem_4_mazur_exponent_two, 307708751),
  (`theorem_4_dual_unit_mazur, 2370119761),
  (`theorem_4_mixed_quadratic, 130764116),
  (`theorem_4_dual_map, 32259074),
  (`theorem_5_small_weight_bounds, 828800884),
  (`pure_prop_15_conformal_dichotomy, 2873522729),
  (`theorem_6_smooth_analytic_hessian, 240495681),
  (`remark_1_admissibility, 1643140504),
  (`nonvacuity_all_regimes, 3860963890)
]

/-- Each group fixes its defining module, namespace and exact inventory.
Copies must preserve the entire type, universe parameters and proof reference. -/
private def leaves : Array (Name × Name × Array (Name × UInt64)) := #[
  (`HlsLean.Foundations.ConformalPureSurface, `HlsLean.ConformalPure, #[
    (`pure_endpoint_mass_identity, 262476829),
    (`pure_endpoint_both_edges, 1281454075),
    (`pure_conformal_reduction_exact, 2339857571),
    (`pure_conformal_optimizer, 2852318725),
    (`pure_diagonal_hessian_exact, 2624578518)
  ]),
  (`HlsLean.Foundations.FunkHeckeLiebCounterexample, `HlsLean.FunkHeckeEx, #[
    (`pure_lieb_diagonal_n4_alpha3_funk_hecke, 3728524272),
    (`pure_theorem_6_unified_with_lieb_diagonal, 1517644190)
  ]),
  (`HlsLean.Foundations.ConformalHessianFourSquares, `HlsLean.ConformalHessian, #[
    (`pure_prop_conformal_hessian_order, 2994100302),
    (`pure_prop_conformal_hessian_coefficients, 2560764542),
    (`pure_prop_conformal_hessian_four_squares, 657277298),
    (`pure_prop_conformal_hessian_diag_curv, 2125134225)
  ]),
  (`HlsLean.Foundations.PaperPropositionsPart1, `HlsLean.PaperProps1, #[
    (`pure_prop_1_sym, 1365610855),
    (`pure_lem_1_rad_comp, 2695692321),
    (`pure_prop_2_tails, 830716046),
    (`pure_prop_3_reg_op, 3392398481),
    (`pure_lem_2_and_prop_4_hardy, 2863655182),
    (`pure_cor_1_rad_simp, 1756208383),
    (`pure_prop_5_angular, 1768996055),
    (`pure_lem_3_and_prop_6_pq_ge_1, 1599674571),
    (`pure_prop_7_morse_comp, 1364387812),
    (`pure_prop_8_chart, 3763487958)
  ]),
  (`HlsLean.Foundations.PaperPropositionsPart2, `HlsLean.PaperProps2, #[
    (`pure_rem_1_admissibility_necessity, 2122189446),
    (`pure_lem_4_5_6_and_prop_9_left_edge, 1370565503),
    (`pure_prop_10_sublinear_strip, 240687022),
    (`pure_prop_11_bounded_idx, 637907366),
    (`pure_lem_7_and_prop_12_local_const, 1540488833),
    (`pure_prop_13_nonradial_comp, 3634720732),
    (`pure_lem_8_vanishing_weights, 3376003108),
    (`pure_rem_2_dual_dist, 1076538976),
    (`pure_prop_17_app_tp2, 2262271170)
  ]),
  (`HlsLean.Foundations.ParityStrengthenings, `HlsLean.ParityPolish, #[
    (`pure_theorem_1_exact_biimplication, 627656783),
    (`pure_theorem_3ii_strong_varying_Lp, 3213368582),
    (`pure_rem_2_dual_mixed_bound, 3510067041),
    (`pure_section6_fixed_phase_product, 2642246611),
    (`pure_section6_dual_mixed_and_fixed_phase, 1152708032),
    (`pure_theorem_6_contDiffOn_open, 1495252510),
    (`pure_prop3_spatial_smoothness, 946466449)
  ]),
  (`HlsLean.Foundations.PureBareThm5Equiv, `HlsLean.PureBareThm5Equiv, #[
    (`I_m_eq, 3259999101),
    (`I_w_eq, 2965890571),
    (`N_slot_eq, 1353608383),
    (`N_eq, 4075378916),
    (`ℓ_thm5_eq, 3350878911),
    (`centered_mass, 922513617),
    (`D_sq_mazur, 2363799437),
    (`firstSpace_eq, 2196958922),
    (`firstSpace_one, 1564796119),
    (`C₁Norm_eq, 1459597139),
    (`angular_norm_bounds, 2143643843),
    (`ratioSet_eq, 1249624147),
    (`localRatio_eq, 3640047627),
    (`nonnegative_distances, 2372661719),
    (`ratios_subset, 3752542872),
    (`c_bestReal_eq, 3940072887),
    (`c_locReal_eq, 1000170446),
    (`c_bestComplex_eq, 4037309725),
    (`c_locComplex_eq, 2213189431),
    (`ratioFamilies_forall, 1815939134),
    (`coefficient_limits_iff, 3796218034),
    (`small_weight_best_upper, 3787983030),
    (`small_weight_best_isBigO, 3842145097),
    (`translation_quotient_limit, 702464830),
    (`small_weight_dichotomy, 381557237),
    (`conformal_quotient, 2347960012),
    (`conformal_dichotomy, 1805638)
  ])
]

private def expected : Array (Name × UInt64) :=
  directResults ++ leaves.flatMap (fun g => g.2.2)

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
    unless explicit.contains dictionary == (m == supplement) do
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
    if m == root || m == `HlsLean.Main || m == `HlsLean.Foundations.PureBareEquiv then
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
  for m in #[dictionary, supplement, bridge] ++ leaves.map Prod.fst do
    unless direct.contains m && deps.contains m do throwError "Missing direct import {m}"
  unless small.contains dictionary do throwError "Missing base dictionary"
  for m in #[`HlsLean.Main, `HlsLean.Foundations.PureBareEquiv] do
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
private def checkCopies (env : Environment) : CommandElabM Nat := do
  let mut matched := 0
  for (m, ns, results) in leaves do
    for (short, _) in results do
      let dest := surface ++ short
      let src := ns ++ short
      let some (.thmInfo copy) := env.find? dest | throwError "Missing theorem {dest}"
      let some (.thmInfo orig) := env.find? src | throwError "Missing theorem {src}"
      unless (← origin env src) == m do throwError "Unexpected source module for {src}"
      unless copy.type == orig.type && copy.levelParams == orig.levelParams &&
          copy.value == mkConst src (orig.levelParams.map mkLevelParam) do
        throwError "Re-export mismatch between {dest} and {src}"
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
      if n == `sorryAx then throwError "Placeholder in type closure"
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

private def checkAxioms (n : Name) (requireAll := false) : CommandElabM Unit := do
  let deps ← Lean.collectAxioms n
  for ax in deps do
    unless allowed.contains ax do throwError "Forbidden postulate {ax} in {n}"
  if requireAll && !allowed.all (fun ax => deps.contains ax) then
    throwError "Unexpected postulate set {deps} in {n}"

/-- The limits theorem can be a direct re-export or a transport to the
pure dictionary. In both cases its proof must use a theorem from the
completed module. Follow any intermediate proofs in the façade. -/
private def usesTheoremFrom (env : Environment) (m : Name) (proof : Expr) :
    CommandElabM Bool := do
  let mut pending := proof.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let src ← origin env n
    if src != m && src != surface then continue
    let some ci := env.find? n | throwError "Missing proof dependency {n}"
    if src == m && ci.isTheorem then return true
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
  return false

/-- Only an explicit import activates the reserved name. The same type,
postulate and inventory checks apply to it as to the existing results. -/
private def checkLimitsSlot (env : Environment) : CommandElabM (Array Name) := do
  let m := `HlsLean.Foundations.Theorem5LimitsCompletion
  unless (← moduleData env surface).imports.any (·.module == m) do
    if (env.getModuleIdx? m).isSome then throwError "Indirect import of {m}"
    return #[]
  let n := surface ++ `theorem_5_small_weight_limits
  let some (.thmInfo dest) := env.find? n | throwError "Missing theorem {n}"
  unless ← usesTheoremFrom env m dest.value do
    throwError "The proof of {n} must use a theorem from {m}"
  return #[n]

/-- The census checks the reverse inclusion, including unexpected public names. -/
private def checkPublic (env : Environment) :
    CommandElabM (Array Name × Array Name × Array String) := do
  unless expected.size == 82 && (expected.map Prod.fst).toList.Nodup do
    throwError "Expected 82 distinct named theorems before the limits block"
  let targets := (expected.map fun item => surface ++ item.1) ++ (← checkLimitsSlot env)
  let mut roots := #[]
  let mut items := #[]
  for n in targets do
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    unless (← origin env n) == surface do throwError "Wrong origin for {n}"
    let short := n.replacePrefix surface Name.anonymous
    match expected.find? (·.1 == short) with
    | some (_, signature) =>
      unless hash thm.type == signature do
        throwError "Changed type for {n}, expected {signature}, got {hash thm.type}"
    | none =>
      unless short == `theorem_5_small_weight_limits do throwError "Unregistered theorem {n}"
    checkAxioms n true
    roots := roots ++ thm.type.getUsedConstants
    items := items.push s!"{short}={hash thm.type}"
  return (targets, roots, items)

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
  let (targets, roots, items) ← checkPublic env
  let (symbols, used, total, full) ← checkGraph env roots
  let (hls, other, decls, localCount) ← census env targets
  logInfo m!"PASS MainCandidate theorems={items.size} exactCopies={copies} conformalMatches=5 typeLeaks=0 limitsSlot={targets.size - expected.size}\n\
    baseImports={base} thm5Imports={small} dictionaryEdges=1 foreignProjectImports=0\n\
    headers={headers} candidateImports={deps} legacyMain=0 legacyEquiv=0\n\
    typeSymbols={symbols} dictionaryUsed={used} fullSymbols={total} dictionarySize={full}\n\
    loadedHLS={hls} otherProjectModules={other} importedDecls={decls} auditDecls={localCount}\n\
    localAxioms=0 forbiddenAxioms=0 sorryAx=0 publicPostulates={allowed}\n\
    {String.intercalate " " items.toList}"

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_cmd audit

end HlsLean.AxiomAuditCandidate
