import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Theorem5LimitsCompletion

/-! # The common linear rate of the two angular gaps -/

namespace HlsLean.Thm5Pure

open MeasureTheory Filter Topology Set PureBare
open PureBareCoreEquiv (toBare)

set_option maxHeartbeats 2400000 in
/-- The normal norm and the first angular norm have gaps with the same
positive linear coefficient. In dimension one the first sector is odd.
One normalized pair and both norm sequences work for every unit direction. -/
theorem pure_theorem_5_angular_rate {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)) :
    ∃ (m w : RF n) (s z : ℕ → ℝ),
      (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => w x ^ (1 / e.q)) ∧
        IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
        Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
        (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
        (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
        (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
        (∀ x, (w x ^ (1 / e.q)) ^ e.q = w x) ∧
        (∀ (v : X n) (h : ℝ),
          let D := fun (f : RF n) (a : ℝ) =>
            ∫ x, (√(f (x + h • v)) - √(dilation f a x)) ^ 2
          D_sq m w v h = sInf ((fun a => D m a + D w a) '' Ioi 0))) ∧
      (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
        (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧
      ∀ v : X n, ‖v‖ = 1 →
        let L := ℓ_thm5 m w v b
        let A := angularSlope e L
        let T := fun i => totalWeight (E i)
        let rate := fun (u : ℕ → ℝ) =>
          let D := fun i => angularGap (E i) (u i)
          Tendsto (fun i => D i / T i) atTop (𝓝 A) ∧
          Asymptotics.IsLittleO atTop (fun i => D i - T i * A) T
        0 < L ∧ 0 < A ∧ rate z ∧ rate s :=
  Thm5Limits.bare_theorem_5_angular_rate (toBare e) o (fun i => toBare (E i)) h g b t l

end HlsLean.Thm5Pure

/- Compare the full signature after changing dictionaries. Follow every
referenced type, including the bodies and structure fields of pure definitions. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let target := `HlsLean.Thm5Pure.pure_theorem_5_angular_rate
  let some (.thmInfo thm) := env.constants.map₂.find? target
    | throwError "Missing local theorem {target}"
  let some (.thmInfo src) := env.find? `HlsLean.Thm5Limits.bare_theorem_5_angular_rate
    | throwError "Missing original angular rate theorem"
  let expected := src.type.replace fun
    | .const c us =>
      if (`HlsLean.Bare).isPrefixOf c then
        some (.const (c.replacePrefix `HlsLean.Bare `HlsLean.PureBare) us)
      else none
    | _ => none
  unless Kernel.isDefEqGuarded env {} thm.type expected do
    throwError "Angular rate signature differs from the original"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.map₂ do
    if info.isAxiom then throwError "Local postulate {name}"
    if info.isTheorem && name != target then throwError "Unexpected theorem {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden postulate {ax} in {name}"
  let mut pending := thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  let mut count : Nat := 0
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let some m := env.header.moduleNames[i.toNat]? | throwError "Unknown module for {c}"
    let some ci := env.find? c | throwError "Unknown constant {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m then continue
    unless m == `HlsLean.PureBareDefinitions || m == `HlsLean.PureBareThm5Defs do
      throwError "Forbidden type dependency {c} from {m}"
    count := count + 1
    if ci.isAxiom then throwError "Dictionary postulate {c}"
    if let some body := ci.value? (allowOpaque := true) then
      pending := pending ++ body.getUsedConstants
    match ci with
    | .inductInfo ind =>
      pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
      if isStructure env c then
        for field in getStructureFields env c do
          let some proj := getProjFnForField? env c field
            | throwError "Missing projection {c}.{field}"
          pending := pending.push proj
    | .ctorInfo ctor => pending := pending.push ctor.induct
    | .recInfo recInfo =>
      pending := pending ++ recInfo.all.toArray
      for rule in recInfo.rules do
        pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"{target} matches the original, axioms {← collectAxioms target}."
  logInfo m!"{seen.size} constants ({count} PureBare), 0 type leaks, 0 local postulates."
