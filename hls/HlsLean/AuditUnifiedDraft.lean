import HlsLean.UnifiedMainDraft
import HlsLean.Foundations.ConformalAndEndpointLimit
import HlsLean.Foundations.Theorem5LimitsCompletion
import Lean

/-!
# Audit of the unified HLS statements

The two limit modules enter the audit only. The theorem file is independent
of their development. Run this driver from the package root after building
the mathematical modules.

We follow the dictionary's own imports, then inspect the transitive graph
of each public type, including dictionary implementations and proof fields.
We also inspect every dictionary declaration outside the public closure.
Proof dependencies are checked separately by Lean's postulate collector.

The census covers every HLS and Scout source, including files outside the
import graph. Build-only scratch objects without source files are excluded.
-/

open Lean Meta

namespace HlsLean.AuditUnifiedDraft

private def dictionary : Name := `HlsLean.PureBareDefinitions
private def surface : Name := `HlsLean.UnifiedMainDraft
private def publicNS : Name := `HlsLean.UnifiedMain
private def driver : Name := `HlsLean.AuditUnifiedDraft

private def project (m : Name) : Bool :=
  (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout"

private def externalModule (m : Name) : Bool :=
  #[`Init, `Std, `Lean, `Mathlib].any (·.isPrefixOf m)

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Signature fingerprints for Lean 4.34.0-rc2. A weakened statement
would still pass an origin check, so detect changes in its type as well. -/
private def expected : Array (Name × UInt64) := #[
  (`unified_theorem_0_bound_and_existence, 2124964748),
  (`unified_theorem_1_global_uniqueness_all_orders, 743223303),
  (`unified_theorem_2i_full_spectrum_and_kernel, 2975913870),
  (`unified_theorem_3i_classification, 1417787489),
  (`unified_theorem_3ii_strip_and_compactness, 994871423),
  (`unified_theorem_3iii_lane_emden, 3433331181),
  (`unified_theorem_4_global_two_slot_all_orders, 3192237456),
  (`unified_theorem_4_power_sharpness_all_orders, 2338009270),
  (`unified_theorem_4_exact_local_constant, 1482824885),
  (`unified_theorem_4_dual_map, 32259074),
  (`unified_theorem_5_conformal_and_partial, 828800884),
  (`unified_theorem_6_smooth_analytic_hessian, 240495681),
  (`unified_nonvacuity_all_regimes, 3860963890)
]

/-- Lower bound on inventory. The directory walk below also picks up
new modules even if no other module imports them. -/
private def required : Array Name := #[
  `HlsLean, `HlsLean.AuditHardened, `HlsLean.AuditUnifiedDraft, `HlsLean.AxiomAuditAll,
  `HlsLean.AxiomCheck, `HlsLean.BareDefinitions, `HlsLean.Foundations.BareBridge,
  `HlsLean.Foundations.BareSurfaceExtras, `HlsLean.Foundations.ChartEstimates,
  `HlsLean.Foundations.ComplexExtension, `HlsLean.Foundations.ConformalAndEndpointLimit,
  `HlsLean.Foundations.EdgeExtraction, `HlsLean.Foundations.HLSBound,
  `HlsLean.Foundations.HighOrderGlobalUniqueness, `HlsLean.Foundations.HighOrderTwoSlotStability,
  `HlsLean.Foundations.LeftEdgeGap, `HlsLean.Foundations.LiebExistence,
  `HlsLean.Foundations.LocalBianchiEgnell, `HlsLean.Foundations.MainUpgrades,
  `HlsLean.Foundations.MorseCompactness, `HlsLean.Foundations.MovingPlanesReg,
  `HlsLean.Foundations.OperatorCompactness, `HlsLean.Foundations.PowerSharpnessAllOrders,
  `HlsLean.Foundations.PowerSharpnessHLS, `HlsLean.Foundations.PureBareEquiv,
  `HlsLean.Foundations.RieszRearrangement, `HlsLean.Foundations.SecantSpectrum,
  `HlsLean.Foundations.SmallWeightAndStrip, `HlsLean.Foundations.SmoothAnalyticHessian,
  `HlsLean.Foundations.SmoothDependence, `HlsLean.Foundations.StabilityFull,
  `HlsLean.Foundations.SublinearChartBridge, `HlsLean.Foundations.TailsAndChart,
  `HlsLean.Foundations.Theorem2FullSpectrum, `HlsLean.Foundations.Theorem3iiStripCompletion,
  `HlsLean.Foundations.Theorem5LimitsCompletion, `HlsLean.Foundations.Theorem6IFTCompletion,
  `HlsLean.Foundations.TwoSlotStability, `HlsLean.Foundations.UnconditionalPath,
  `HlsLean.Foundations.UnweightedCentering, `HlsLean.GlobalUniqueness, `HlsLean.HardyIsometry,
  `HlsLean.Main, `HlsLean.OddReflection, `HlsLean.PureBareDefinitions, `HlsLean.RieszSubharmonic,
  `HlsLean.SecantTheoremB, `HlsLean.StabilityAndSW, `HlsLean.UnifiedMainDraft, `Scout1,
  `Scout1.HLSCore, `Scout1.Track1Ready, `Scout2, `Scout2.ConcentrationCompactness,
  `Scout2.LiebExistence, `Scout2.RieszRearrangement, `Scout3, `Scout3.Bridges,
  `Scout3.Integration, `Scout3.MinMax, `Scout3.NormPower, `Scout3.OrderedSVD, `Scout3.PdeAdjoint,
  `Scout3.PdeSpectral, `Scout3.PhysParam, `Scout3.Plane, `Scout3.RealKernel,
  `Scout3.RieszKolmogorov, `Scout4, `Scout4.Scout4, `Scout4.Scout4Bridges, `Scout4.Scout4Clarkson,
  `Scout4.Scout4Fractional
]

private def origin (env : Environment) (n : Name) : MetaM Name := do
  let some i := env.getModuleIdxFor? n | throwError "No imported origin for {n}"
  let some m := env.header.modules[i.toNat]? | throwError "Bad module index for {n}"
  return m.module

private def moduleData (env : Environment) (m : Name) : MetaM ModuleData := do
  let some i := env.getModuleIdx? m | throwError "Missing module {m}"
  let some data := env.header.moduleData[i.toNat]? | throwError "Missing module data for {m}"
  return data

/-- Walk only the dictionary's own import edges, never the ambient set of
imports. The two implicit Init entries are inserted by the Lean frontend. -/
private def checkImports (env : Environment) : MetaM Nat := do
  let direct := (← moduleData env dictionary).imports.map (·.module)
  let src ← IO.FS.readFile (modToFilePath "." dictionary "lean")
  let (header, _, msgs) ← Parser.parseHeader (Parser.mkInputContext src dictionary.toString)
  if msgs.hasErrors || (Elab.headerToImports header).map (·.module) != direct then
    throwError "Dictionary source and compiled import lists disagree"
  let explicit := direct.filter (· != `Init)
  if explicit.isEmpty then throwError "Empty dictionary import list"
  for m in explicit do
    unless (`Mathlib).isPrefixOf m && m != `Mathlib do
      throwError "Expected a specific Mathlib import, got {m}"
  let mut visited : Std.HashSet Name := {}
  let mut pending := direct
  while let some m := pending.back? do
    pending := pending.pop
    if visited.contains m then continue
    if m == `Mathlib then throwError "Monolithic Mathlib dependency"
    if project m then throwError "Project module {m} in dictionary closure"
    visited := visited.insert m
    let data ← moduleData env m
    for imp in data.imports do
      if !visited.contains imp.module then pending := pending.push imp.module
  return visited.size

/-- Read all expression-bearing components. Lean's getUsedConstants traverses
implicit arguments, let values, metadata and the type name of raw projections.
Inductives, recursors and structure projections carry additional named edges. -/
private def references (env : Environment) (ci : ConstantInfo) : MetaM (Array Name) := do
  let mut refs := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    refs := refs ++ v.getUsedConstants
  match ci with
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

/-- Iterative depth-first traversal. First finish the public closure, then
seed the same traversal with every remaining dictionary declaration, including
generated and private declarations. External constants must have trusted origins.
Their types are also checked. Their implementations remain on the trusted side. -/
private def checkGraph (env : Environment) (roots : Array Name) :
    MetaM (Nat × Nat × Nat × Nat) := do
  let pureData ← moduleData env dictionary
  let mut visited : Std.HashSet Name := {}
  let mut symbols : Nat := 0
  let mut statementSymbols : Nat := 0
  let mut statementTotal : Nat := 0
  for publicPhase in #[true, false] do
    let mut pending := if publicPhase then roots else pureData.constNames
    while let some n := pending.back? do
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      let m ← origin env n
      let some ci := env.find? n | throwError "Cannot resolve {n} in {m}"
      if m == dictionary then
        symbols := symbols + 1
        pending := pending ++ (← references env ci)
      else
        unless externalModule m do throwError "Forbidden statement origin {m} / {n}"
        pending := pending ++ ci.type.getUsedConstants
    if publicPhase then
      statementSymbols := symbols
      statementTotal := visited.size
  unless symbols == pureData.constants.size do
    throwError "Dictionary census mismatch: {symbols} / {pureData.constants.size}"
  return (statementSymbols, statementTotal, symbols, visited.size)

private def checkAxioms (n : Name) : MetaM (Array Name) := do
  let deps ← collectAxioms n
  for ax in deps do
    unless allowed.contains ax do throwError "Forbidden dependency {ax} of {n}"
  return deps

/-- Check the manifest in both directions. The census below also rejects
foreign declarations and aliases in the protected namespace. -/
private def checkPublic (env : Environment) : MetaM (Array Name × Array String) := do
  unless expected.size == 13 && (expected.map Prod.fst).toList.Nodup do
    throwError "Expected thirteen distinct named results"
  let mut roots := #[]
  let mut lines := #[]
  for (short, signature) in expected do
    let n := publicNS ++ short
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    unless (← origin env n) == surface do throwError "Wrong module for {n}"
    unless hash thm.type == signature do
      throwError "Changed type for {n}, expected hash {signature}, found {hash thm.type}"
    for c in thm.type.getUsedConstants do
      if (← origin env c) == dictionary && !(`HlsLean.PureBare).isPrefixOf c then
        throwError "Unexpected dictionary name {c} in {n}"
    let deps ← checkAxioms n
    roots := roots ++ thm.type.getUsedConstants
    lines := lines.push s!"{n}  type={hash thm.type}  {deps}"
  return (roots, lines)

private def sources : IO (Array Name) := do
  let mut found := #[]
  -- One mirror keeps the Scout libraries under Bank.
  let mut roots : Array System.FilePath := #["."]
  if !(← System.FilePath.isDir "Scout1") && (← System.FilePath.isDir "Bank") then
    roots := roots.push "Bank"
  for root in roots do
    for entry in ← root.readDir do
      let name := entry.fileName
      if name == "HlsLean" || name.startsWith "Scout" then
        if ← entry.path.isDir then
          for path in ← entry.path.walkDir do
            if path.extension == some "lean" then
              found := found.push (← moduleNameOfFileName path (some root))
      if entry.path.extension == some "lean" &&
          (name == "HlsLean.lean" || name.startsWith "Scout") then
        found := found.push (← moduleNameOfFileName entry.path (some root))
  return found.qsort Name.lt

/-- Some standalone audit drivers have no build artifact. Elaborate their
commands in a disposable environment with the package already loaded.
Command output is captured. Any elaboration failure aborts the census. -/
private def driverDeclarations (base : Environment) (m : Name) : IO (Array ConstantInfo) := do
  let file := modToFilePath "." m "lean"
  let input := Parser.mkInputContext (← IO.FS.readFile file) file.toString
  let (header, parserState, messages) ← Parser.parseHeader input
  for imp in Elab.headerToImports header do
    unless (base.getModuleIdx? imp.module).isSome do
      -- The old HlsLean root is a pure aggregator of already loaded modules.
      let (data, _) ← readModuleData (← findOLean imp.module)
      unless data.constants.isEmpty && data.imports.all (fun i =>
          (base.getModuleIdx? i.module).isSome) do
        throw <| IO.userError s!"Missing driver dependency {imp.module} of {m}"
  let initial := Elab.Command.mkState (base.setMainModule m) messages {}
  let (_, result) ← IO.FS.withIsolatedStreams (Elab.IO.processCommands input parserState initial)
  let state := result.commandState
  if state.messages.hasErrors then
    for msg in state.messages.toList do
      if msg.severity == .error then throw <| IO.userError (← msg.toString)
    throw <| IO.userError s!"Failed to elaborate {m}"
  let mut found := #[]
  for (n, ci) in state.env.constants.map₂ do
    unless base.constants.map₂.contains n do found := found.push ci
  return found

/-- The archived Scout1.HLSCore and Scout1.Track1Ready share theorem names.
Inspect independent module data directly, without merging their namespaces.
The current driver is checked in the live environment, never via an old build. -/
private def declarations (env : Environment) (m : Name) :
    MetaM (String × Array ConstantInfo) := do
  if m == driver then
    let mut found := #[]
    for (_, ci) in env.constants.map₂ do found := found.push ci
    return ("current", found)
  if let some i := env.getModuleIdx? m then
    unless env.header.modules[i.toNat]!.hasData do throwError "No module data for {m}"
    for (a, b) in aliasExtension.getModuleEntries env i do
      if publicNS.isPrefixOf a then throwError "Alias {a} for {b} in {m}"
    return ("import", (← moduleData env m).constants)
  let path ← findOLean m
  if ← path.pathExists then
    let (data, _) ← readModuleData path
    if data.isModule then throwError "Private module data required for {m}"
    return ("standalone", data.constants)
  unless m == `HlsLean.AxiomCheck || m == `HlsLean.AuditHardened do
    throwError "Missing build for {m}"
  return ("in-memory", ← driverDeclarations env m)

/-- All project declarations are inspected for local postulates, including
private, auxiliary and generated constants. For the entire imported graph
also check the postulate closure of every single declaration. -/
private def census (env : Environment) : MetaM (Nat × Nat × Array String) := do
  unless env.mainModule == driver do throwError "Run the audit as {driver}"
  let files ← sources
  let mut inventory : Std.HashSet Name := .ofArray files
  unless inventory.size == files.size do throwError "Duplicate module in source inventory"
  for m in required do
    unless inventory.contains m do throwError "Missing project source {m}"
  for entry in env.header.modules do
    if project entry.module then inventory := inventory.insert entry.module
  let targets := expected.map (fun entry => publicNS ++ entry.1)
  let mut unexpected : Array Name := #[]
  let mut count := 0
  let mut checked := 0
  let mut lines := #[]
  for m in inventory.toArray.qsort Name.lt do
    let (kind, decls) ← declarations env m
    for ci in decls do
      if let .axiomInfo _ := ci then throwError "Local postulate {ci.name} in {m}"
      if publicNS.isPrefixOf ci.name && (ci.isTheorem || !ci.name.isInternal) then
        unless m == surface && targets.contains ci.name do
          unexpected := unexpected.push ci.name
      else if m == surface && !ci.name.isInternal && !isPrivateName ci.name &&
          !targets.contains ci.name then
        unexpected := unexpected.push ci.name
      if kind == "import" then
        let _ ← checkAxioms ci.name
        checked := checked + 1
    count := count + decls.size
    lines := lines.push s!"{m}  {kind}  {decls.size}"
  unless unexpected.isEmpty do throwError "Unlisted public declarations {unexpected}"
  return (count, checked, lines)

private def audit : MetaM Unit := do
  let env ← getEnv
  let imports ← checkImports env
  let (roots, theorems) ← checkPublic env
  let (used, closure, full, total) ← checkGraph env roots
  let (decls, checked, modules) ← census env
  IO.println "Module | data source | declarations"
  for line in modules do IO.println line
  IO.println "Unified theorem | statement hash | transitive postulates"
  for line in theorems do IO.println line
  IO.println s!"PureBareDefinitions has {imports} transitive imports, 0 project imports."
  IO.println s!"The {theorems.size} public types reach {used} dictionary symbols, {closure} symbols in all."
  IO.println s!"Full dictionary checked recursively, {full} declarations, {total} symbols in all."
  IO.println s!"Checked {modules.size} project modules, {decls} declarations, 0 local postulates."
  IO.println s!"Checked transitive postulates for all {checked} imported project declarations."
  IO.println s!"PASS  {theorems.size} unified theorems, 0 type leaks, allowed dependencies {allowed}."

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
#eval audit

end HlsLean.AuditUnifiedDraft
