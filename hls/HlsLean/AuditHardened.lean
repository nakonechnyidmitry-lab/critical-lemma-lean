import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareEquiv
import Lean

/-!
# Public statement and implementation audit

Run this file as the audit target. It imports the three public source modules
through the transport layer. No public theorem depends on the audit driver.

The trust boundary for a statement consists of the four external module families
below. Within the dictionary we examine values as well as types, including
proof fields. For analytic proofs the separate check is transitive postulate
collection. The module census covers the loaded graph, not unrelated files on disk.
-/

open Lean Meta

namespace HlsLean.AuditHardened

private def dictionary : Name := `HlsLean.PureBareDefinitions
private def transport : Name := `HlsLean.Foundations.PureBareEquiv
private def publicNS : Name := `HlsLean.PureBare

private def project (m : Name) : Bool :=
  (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout"

private def externalModule (m : Name) : Bool :=
  #[`Init, `Std, `Lean, `Mathlib].any (·.isPrefixOf m)

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Module, namespace and reviewed theorem signatures for Lean 4.34.0-rc2.
A fingerprint detects drift even if both APIs change together. The independent
definitional-equality check below compares the actual types on every run. -/
private def groups : Array (Name × Name × Array (Name × UInt64)) := #[
  (`HlsLean.Main, `HlsLean.Main, #[
    (`theorem_0_stein_weiss_bound_and_lieb_existence, 711251352),
    (`theorem_1_weighted_hls_uniqueness, 1675597290),
    (`theorem_1_unweighted_hls_uniqueness, 3249688399),
    (`theorem_2_nondegeneracy_morse_index, 767771687),
    (`theorem_3_global_classification, 983874366),
    (`theorem_4_bianchi_egnell_stability, 3286494111),
    (`theorem_5_small_weight_dichotomy, 1347329522),
    (`theorem_6_sharp_constant_convexity_hessian, 1056406750),
    (`theorem_6b_sharp_constant_smooth_C1, 3494718044),
    (`theorem_7_fractional_lane_emden, 3433331181),
    (`nonvacuity_witness_lieb_bubble, 2602033963)
  ]),
  (`HlsLean.Foundations.MainUpgrades, `HlsLean.MainUpgrades, #[
    (`bare_theorem_0_complex, 250864009),
    (`bare_theorem_1_complex_uniqueness, 836983080),
    (`bare_theorem_1_signed_real_uniqueness, 3412890489),
    (`bare_theorem_2_weighted_full_kernel_dim_one, 1860028922),
    (`bare_theorem_2_unweighted_full_kernel_dim_n_plus_one, 175807556),
    (`bare_theorem_2_high_order_nondegeneracy, 3530556887)
  ]),
  (`HlsLean.Foundations.BareSurfaceExtras, `HlsLean.BareExtras, #[
    (`bare_sharpSWConstant_pos_and_lt_top, 3268664686),
    (`bare_extremal_witness, 2327756970),
    (`witness_1d_weighted_sublinear, 369033379),
    (`witness_1d_unweighted, 1195708397),
    (`witness_low_order_weighted_superlinear, 2227774064),
    (`witness_low_order_unweighted_sublinear, 1975231276),
    (`witness_high_order_weighted, 1761795589),
    (`witness_high_order_unweighted, 2127856328),
    (`witness_critical_alpha_two_sublinear, 4010401990),
    (`witness_linear_boundary, 1072860596),
    (`bare_liebBubble_witness, 1333886036),
    (`bare_theorem_3i_superlinear_classification, 1399892651),
    (`bare_superlinear_radial_morse, 971930187),
    (`bare_theorem_2_superlinear_nondegeneracy_unconditional, 1861543999),
    (`bare_theorem_4_power_sharpness_nonnegative, 4176467340),
    (`bare_theorem_4_power_sharpness_p, 1670740677),
    (`bare_theorem_4_power_sharpness_q, 458246977),
    (`bare_theorem_4_power_sharpness_no_constants, 2152006553),
    (`bare_theorem_4_power_sharpness_full, 3278074639)
  ])
]

/-- A lower bound on coverage by name. Any additional loaded project module
is audited as well, even if it contributes nothing to the target proofs. -/
private def required : Array Name := #[
  `HlsLean.BareDefinitions, `HlsLean.Foundations.BareBridge,
  `HlsLean.Foundations.BareSurfaceExtras, `HlsLean.Foundations.ChartEstimates,
  `HlsLean.Foundations.ComplexExtension, `HlsLean.Foundations.EdgeExtraction,
  `HlsLean.Foundations.HLSBound, `HlsLean.Foundations.LeftEdgeGap,
  `HlsLean.Foundations.LiebExistence, `HlsLean.Foundations.MainUpgrades,
  `HlsLean.Foundations.MorseCompactness, `HlsLean.Foundations.MovingPlanesReg,
  `HlsLean.Foundations.OperatorCompactness, `HlsLean.Foundations.PowerSharpnessHLS,
  `HlsLean.Foundations.PureBareEquiv, `HlsLean.Foundations.RieszRearrangement,
  `HlsLean.Foundations.SecantSpectrum, `HlsLean.Foundations.SmoothDependence,
  `HlsLean.Foundations.StabilityFull, `HlsLean.Foundations.SublinearChartBridge,
  `HlsLean.Foundations.TailsAndChart, `HlsLean.Foundations.UnconditionalPath,
  `HlsLean.Foundations.UnweightedCentering, `HlsLean.GlobalUniqueness, `HlsLean.HardyIsometry,
  `HlsLean.Main, `HlsLean.OddReflection, `HlsLean.PureBareDefinitions,
  `HlsLean.RieszSubharmonic, `HlsLean.SecantTheoremB, `HlsLean.StabilityAndSW,
  `Scout1.Track1Ready, `Scout2.ConcentrationCompactness, `Scout2.LiebExistence,
  `Scout2.RieszRearrangement, `Scout3.Bridges, `Scout3.Integration, `Scout3.MinMax,
  `Scout3.NormPower, `Scout3.OrderedSVD, `Scout3.PdeAdjoint, `Scout3.PdeSpectral,
  `Scout3.PhysParam, `Scout3.Plane, `Scout3.RealKernel, `Scout3.RieszKolmogorov, `Scout4.Scout4,
  `Scout4.Scout4Bridges, `Scout4.Scout4Clarkson, `Scout4.Scout4Fractional
]

/-- Explicit vocabulary for public signatures. A new wrapper cannot acquire
public status just by being placed in the right module or namespace. -/
private def vocabulary : Array Name := #[
  `BareExponents, `BareExponents.mk, `BareExponents.rec, `BareExponents.hn, `BareExponents.α,
  `BareExponents.p, `BareExponents.q, `BareExponents.β, `BareExponents.γ, `BareExponents.hα_pos,
  `BareExponents.hα_lt, `BareExponents.hp, `BareExponents.hq, `BareExponents.hβ,
  `BareExponents.hγ, `BareExponents.hβγ_lt, `BareExponents.hβ_lt, `BareExponents.hγ_lt,
  `BareExponents.hcrit, `BareExponents.P, `BareExponents.Q, `BareExponents.a, `BareExponents.b,
  `BareExponents.δ, `BareExponents.lam, `swKernel, `swKernelENNReal, `swFunctional,
  `swFunctionalENNReal, `sharpSWConstant, `IsBareExtremal, `IsBareEulerLagrange,
  `IsBarePotentialSystem, `IsRadialDecreasing, `IsStrictlyRadialDecreasing, `SameSymmetryOrbit,
  `SameNormalizedOrbit, `SamePotentialOrbit, `IsCenteredNormalization, `RadialMorseTest,
  `bianchiEgnellDeficit, `bareMazurMap, `bareMazurDistSq, `bareLpPowerDist,
  `IsUnweightedSymmetric, `IsWeighted, `IsSublinear, `IsSuperlinear, `IsDiagonalLieb,
  `IsFractional, `IsLowOrder, `BareExponents.swap, `liebDiagonalExponents, `liebBubble,
  `IsHighOrder, `X, `RF, `CF, `mass, `sharpEnergy, `potL, `potR, `FromOpt, `UnitR, `rowL, `rowR,
  `HasCoupledKernelDim, `sqSV, `law, `LU, `LV, `Forward, `Backward, `Coupled, `RadAt, `OffRad,
  `Physical, `CountAbove, `HasIndex, `Third, `profileAt, `testPair, `testOutput,
  `boundedProfile, `UniqueOrbit, `Classified, `Score, `IsMode, `KernelConclusion, `AtOrder,
  `tilt, `area, `rieszRow, `rieszT, `edgeQ, `edgeP, `EdgeSource, `subtracted, `EdgeEq, `LogL2,
  `LogOp, `lagAvg, `rootRho, `edgeB, `edgeKernel, `EdgeOp, `StableEdge, `SourceLimit, `AtEdge,
  `StripOrder, `Subarc, `OnArc, `Cyl, `Profiles, `EnergyLimit, `UnitC, `prodC, `opL,
  `UnitNonneg, `swFunctionalComplex, `bianchiEgnellDeficitReal, `bianchiEgnellDeficitComplex,
  `IsBareExtremalReal, `IsBareExtremalComplex, `SameRealOrbit, `SameComplexOrbit,
  `bareMazurMapComplex, `bareMazurDistSqReal, `bareMazurDistSqComplex, `powerDistAt,
  `barePowerDistAt, `barePowerDistAtReal, `barePowerDistAtComplex, `bareLpPowerDistReal,
  `bareLpPowerDistComplex, `stabilityRatios, `localCoefficient, `globalCoefficient, `c_loc,
  `c_locReal, `c_locComplex, `c_best, `c_bestReal, `c_bestComplex, `Coordinates, `coordinates,
  `orderAt, `coordinateDomain, `coordinateEquiv, `logSharpAt, `MedianOne, `symbol7, `lap7,
  `fracLap, `rieszPot, `DistributionalSystem, `RieszSystem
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
  let approved : Std.HashSet Name := .ofArray (vocabulary.map (publicNS ++ ·))
  for n in approved do
    unless (← origin env n) == dictionary do throwError "Missing dictionary symbol {n}"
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
        if publicPhase && !approved.contains n && !n.isInternal then
          throwError "Unreviewed dictionary dependency {n}"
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

/-- Translate the *source type*, independently of the proof term and its
inferred arguments. In this API the exponent projections are named constants.
The second pass also handles any raw structure projections. -/
private def translated (ty : Expr) : Expr :=
  let rename := fun n : Name => n.replacePrefix `HlsLean.Bare publicNS
  let ty := ty.replace fun
    | .const n us => if (`HlsLean.Bare).isPrefixOf n then some (.const (rename n) us) else none
    | _ => none
  ty.replace fun
    | .proj n i obj => if (`HlsLean.Bare).isPrefixOf n then some (.proj (rename n) i obj) else none
    | _ => none

private def checkAxioms (n : Name) : MetaM (Array Name) := do
  let deps ← collectAxioms n
  for ax in deps do
    unless allowed.contains ax do throwError "Forbidden dependency {ax} of {n}"
  return deps

private def theoremType (env : Environment) (m n : Name) : MetaM Expr := do
  let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
  unless (← origin env n) == m do throwError "Unexpected origin of {n}, expected {m}"
  return info.type

/-- Check the three source inventories in both directions, also rejecting
non-theorem public entries and aliases installed by the export command. -/
private def checkPublic (env : Environment) : MetaM (Array Name × Array String) := do
  unless groups.map (fun g => g.2.2.size) == #[11, 6, 19] do
    throwError "Expected groups of 11, 6 and 19 theorems"
  let mut targets : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  let mut lines : Array String := #[]
  for (m, ns, names) in groups do
    let data ← moduleData env m
    for ci in data.constants do
      if ns.isPrefixOf ci.name && !ci.name.isInternal then
        unless names.any (fun t => ns ++ t.1 == ci.name) do
          throwError "Unlisted public declaration in {m}: {ci.name}"
    for (n, expected) in names do
      let old := ns ++ n
      let target := publicNS ++ n
      if targets.contains target then throwError "Duplicate export {target}"
      targets := targets.insert target
      let oldTy ← theoremType env m old
      let ty ← theoremType env transport target
      unless ← withTransparency .all (isDefEq (translated oldTy) ty) do
        throwError "Statement mismatch between {old} and {target}"
      unless hash ty == expected do
        throwError "Changed public type {target}: expected hash {expected}, got {hash ty}"
      let deps ← checkAxioms target
      roots := roots ++ ty.getUsedConstants
      lines := lines.push s!"{target}  type={hash ty}  {deps}"
  for ci in (← moduleData env transport).constants do
    if ci.name.isInternal then continue
    if (`HlsLean.PureBareEquiv).isPrefixOf ci.name then continue
    unless targets.contains ci.name do throwError "Unlisted transport export {ci.name}"
  return (roots, lines)

/-- Census of every loaded project module. The fingerprint is an inexpensive
Lean hash of the declaration names, types and values, not a source revision. -/
private def census (env : Environment) : MetaM (Nat × Nat × Array String) := do
  for m in required do
    unless (env.getModuleIdx? m).isSome do throwError "Required module missing: {m}"
  let mut count : Nat := 0
  let mut aliases : Nat := 0
  let mut lines : Array String := #[]
  for entry in env.header.modules do
    let m := entry.module
    unless project m do continue
    unless entry.hasData do throwError "No declaration data for {m}"
    let data ← moduleData env m
    let some i := env.getModuleIdx? m | throwError "No index for {m}"
    let exports := aliasExtension.getModuleEntries env i
    for (a, b) in exports do
      if publicNS.isPrefixOf a || groups.any (fun g => g.2.1.isPrefixOf a) ||
          m == transport || m == dictionary then
        throwError "Unexpected public alias {a} for {b} in {m}"
    aliases := aliases + exports.size
    let mut digest := hash m
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Local postulate {ci.name} in {m}"
      if publicNS.isPrefixOf ci.name && m != dictionary && m != transport then
        throwError "Declaration in protected public namespace {ci.name} from {m}"
      for (src, ns, _) in groups do
        if ns.isPrefixOf ci.name && m != src && !ci.name.isInternal then
          throwError "Unexpected public declaration {ci.name} from {m}"
      let _ ← checkAxioms ci.name
      digest := mixHash digest (hash (ci.name, ci.type, ci.value? (allowOpaque := true)))
      count := count + 1
    lines := lines.push s!"{m}  {data.constants.size}  {digest}"
  for (n, ci) in env.constants.map₂ do
    if let .axiomInfo _ := ci then throwError "Local postulate in audit driver: {n}"
  return (count, aliases, lines)

private def audit : MetaM Unit := do
  let env ← getEnv
  let imports ← checkImports env
  let (decls, aliases, modules) ← census env
  let (roots, theorems) ← checkPublic env
  let (used, closureSize, full, allSymbols) ← checkGraph env roots
  IO.println "Project modules | declarations | Lean fingerprint"
  for line in modules do IO.println line
  IO.println "Theorems | statement hash | transitive postulates"
  for line in theorems do IO.println line
  IO.println s!"Dictionary: Mathlib only, {imports} transitive imports, 0 project imports."
  IO.println s!"Project: {modules.size} imported modules, {decls} declarations, {aliases} resolution aliases, 0 local postulates."
  IO.println s!"Public closure: {used} dictionary symbols, {closureSize} symbols including external types."
  IO.println s!"Full dictionary: {full} declarations, {allSymbols} symbols including external types."
  IO.println s!"PASS: {theorems.size} transported theorems (11 + 6 + 19). Allowed dependencies: {allowed}."

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
#eval audit

end HlsLean.AuditHardened
