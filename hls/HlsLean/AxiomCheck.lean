import HlsLean
import Lean.Elab.Print
import Lean.Util.CollectAxioms

/-! Validate the transitive dependencies of every local declaration, including
private proofs, and run #print axioms on each named public theorem. -/
open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut k : Nat := 0
  let mut seen : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HlsLean).isPrefixOf mod do continue
    seen := seen.push mod
    let mut count : Nat := 0
    for decl in data.constants do
      let name := decl.name
      if let .axiomInfo _ := decl then throwError "Forbidden local declaration {name}"
      let deps ← collectAxioms name
      for a in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{name} depends on forbidden dependency {a}"
      k := k+1
      unless decl.isTheorem && !name.isInternal && !isPrivateName name do continue
      elabCommand (← `(#print axioms $(mkIdent name):ident))
      count := count+1
    logInfo m!"CHECKED {mod} · {count} public theorems"
    n := n+count
  for required in #[`HlsLean.HardyIsometry, `HlsLean.RieszSubharmonic,
      `HlsLean.OddReflection, `HlsLean.SecantTheoremB, `HlsLean.StabilityAndSW,
      `HlsLean.GlobalUniqueness] do
    unless seen.contains required do throwError "Module omitted from the audit: {required}"
  logInfo m!"AUDIT PASSED · {n} public theorems · {k} declarations"

