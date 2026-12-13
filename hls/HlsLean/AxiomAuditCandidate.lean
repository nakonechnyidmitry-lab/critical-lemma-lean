import HlsLean.MainCandidate
import Lean.Elab.Frontend
import Lean.Elab.BuiltinCommand
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

/-!
# Audit of the public Stein–Weiss theorems

Run this file from the package root with the three mathematical source
headers and their compiled modules available. The driver never imports
legacy façades. It compares the two import closures, checks every public
type recursively and scans all loaded project declarations, including
private helpers and generated code. A mismatch fails elaboration.

At the Init and Mathlib boundary the type walk continues through signatures.
Inside the dictionary it also follows bodies, proof fields, inductive
families, recursor rules and projections. Proof dependencies are checked
separately using Lean's transitive axiom collector.
-/

open Lean Elab Command

namespace HlsLean.AxiomAuditCandidate

private def dictionary : Name := `HlsLean.PureBareDefinitions
private def bridge : Name := `HlsLean.Foundations.PureBareCoreEquiv
private def surface : Name := `HlsLean.MainCandidate
private def driver : Name := `HlsLean.AxiomAuditCandidate

private def project (m : Name) : Bool :=
  (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout"

private def library (m : Name) : Bool :=
  (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Reviewed type fingerprints. The five geometric statements also have
a direct structural check against the original bare formulation. -/
private def expected : Array (Name × UInt64) := #[
  (`theorem_0_bound_and_existence, 2124964748),
  (`theorem_1_global_uniqueness_all_orders, 743223303),
  (`theorem_2i_full_spectrum_and_kernel, 2975913870),
  (`pure_endpoint_mass_identity, 262476829),
  (`pure_endpoint_both_edges, 1281454075),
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
  (`pure_conformal_reduction_exact, 2339857571),
  (`pure_conformal_optimizer, 2852318725),
  (`theorem_5_small_weight_bounds, 828800884),
  (`theorem_6_smooth_analytic_hessian, 240495681),
  (`pure_diagonal_hessian_exact, 2624578518),
  (`remark_1_admissibility, 1643140504),
  (`nonvacuity_all_regimes, 3860963890)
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
  if m == dictionary then
    let explicit := compiled.filter (· != `Init)
    if explicit.isEmpty then throwError "Empty dictionary import list"
    for imp in explicit do
      unless (`Mathlib).isPrefixOf imp && imp != `Mathlib do
        throwError "Expected a specific Mathlib import, got {imp}"

/-- Traverse the edges belonging to a single root, independently of what
else is present in the driver. No project import may enter the dictionary. -/
private def importsOf (env : Environment) (root : Name) :
    CommandElabM (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut pending := (← moduleData env root).imports.map (·.module)
  while let some m := pending.back? do
    pending := pending.pop
    if seen.contains m then continue
    if m == root || m == `HlsLean.Main || m == `HlsLean.Foundations.PureBareEquiv then
      throwError "Forbidden import {m} reachable from {root}"
    if root == dictionary && project m then throwError "Dictionary imports {m}"
    if m == `Mathlib then throwError "Monolithic import below {root}"
    seen := seen.insert m
    for imp in (← moduleData env m).imports do
      unless seen.contains imp.module do pending := pending.push imp.module
  return seen

private def checkImports (env : Environment) : CommandElabM (Nat × Nat) := do
  for m in #[dictionary, bridge, surface] do checkHeader env m
  let base ← importsOf env dictionary
  let deps ← importsOf env surface
  for m in #[dictionary, bridge, `HlsLean.Foundations.ConformalAndEndpointLimit] do
    unless deps.contains m do throwError "Missing required dependency {m}"
  for m in #[`HlsLean.Main, `HlsLean.Foundations.PureBareEquiv] do
    if (env.getModuleIdx? m).isSome then throwError "Legacy module loaded by audit: {m}"
  return (base.size, deps.size)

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
  let data ← moduleData env dictionary
  let mut seen : Std.HashSet Name := {}
  let mut count := 0
  let mut used := 0
  let mut publicTotal := 0
  for fromTypes in #[true, false] do
    let mut pending := if fromTypes then roots else data.constNames
    while let some n := pending.back? do
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let m ← origin env n
      let some ci := env.find? n | throwError "Unknown constant {n} from {m}"
      if n == `sorryAx then throwError "Placeholder in type closure"
      pending := pending ++ ci.type.getUsedConstants
      if m == dictionary then
        unless (`HlsLean.PureBare).isPrefixOf (privateToUserName n) do
          throwError "Unexpected dictionary name {n}"
        count := count + 1
        pending := pending ++ (← bodyReferences env ci)
      else
        unless library m do throwError "Forbidden origin {m} for {n}, public pass = {fromTypes}"
    if fromTypes then
      used := count
      publicTotal := seen.size
  unless count == data.constants.size do
    throwError "Dictionary coverage mismatch {count} / {data.constants.size}"
  return (publicTotal, used, seen.size, count)

private def checkAxioms (n : Name) : CommandElabM Unit := do
  for ax in ← Lean.collectAxioms n do
    unless allowed.contains ax do throwError "Forbidden axiom {ax} in {n}"

/-- Require a theorem in this exact module for every manifest entry.
The reverse inclusion is checked in the project census. -/
private def checkPublic (env : Environment) : CommandElabM (Array Name × Array String) := do
  unless expected.size == 22 && (expected.map Prod.fst).toList.Nodup do
    throwError "Expected 22 distinct named theorems"
  let mut roots := #[]
  let mut items := #[]
  for (short, signature) in expected do
    let n := surface ++ short
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    unless (← origin env n) == surface do throwError "Wrong origin for {n}"
    unless hash thm.type == signature do
      throwError "Changed type for {n}, expected {signature}, got {hash thm.type}"
    checkAxioms n
    roots := roots ++ thm.type.getUsedConstants
    items := items.push s!"{short}={hash thm.type}"
  return (roots, items)

private def checkDeclaration (m : Name) (ci : ConstantInfo) : CommandElabM Unit := do
  if let .axiomInfo _ := ci then throwError "Local postulate {ci.name} in {m}"
  if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
    throwError "Unfinished declaration {ci.name} in {m}"
  if let .recInfo info := ci then
    if info.rules.any (·.rhs.hasSorry) then throwError "Unfinished recursor {ci.name}"
  checkAxioms ci.name

/-- Include all project modules in the environment, even those unused by
the named proofs. Inspect the running audit itself from the local map. -/
private def census (env : Environment) : CommandElabM (Nat × Nat × Nat × Nat) := do
  unless env.mainModule == driver do throwError "Run this file as {driver}"
  let targets := expected.map fun item => surface ++ item.1
  let mut hls := 0
  let mut scouts := 0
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
    if (`HlsLean).isPrefixOf m then hls := hls + 1 else scouts := scouts + 1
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
  return (hls, scouts, decls, localCount)

private def audit : CommandElabM Unit := do
  let env ← getEnv
  let (base, deps) ← checkImports env
  checkConformal env
  let (roots, items) ← checkPublic env
  let (symbols, used, total, full) ← checkGraph env roots
  let (hls, scouts, decls, localCount) ← census env
  logInfo m!"PASS MainCandidate theorems={items.size} conformalMatches=5 typeLeaks=0\n\
    dictionaryImports={base} projectImports=0 candidateImports={deps} legacyMain=0 legacyEquiv=0\n\
    typeSymbols={symbols} dictionaryUsed={used} fullSymbols={total} dictionarySize={full}\n\
    loadedHLS={hls} loadedScout={scouts} importedDecls={decls} auditDecls={localCount}\n\
    localAxioms=0 forbiddenAxioms=0 sorryAx=0 allowed={allowed}\n\
    {String.intercalate " " items.toList}"

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_cmd audit

end HlsLean.AxiomAuditCandidate
