import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Theorem5LimitsCompletion

open MeasureTheory Set Filter Topology
open HlsLean.PureBare

namespace HlsLean.Thm5Pure

set_option maxHeartbeats 3200000 in
/-- The conformal density gives the global and local slopes for every sequence
of scalar classes, and the same first-order gap for both angular norms.
In dimensions one and two the minimizing positive length is unique. -/
theorem pure_theorem_5_conformal_dichotomy_physical {n : ℕ} (e : BareExponents n)
    (o : IsDiagonalLieb e) (v : X n) (hv : ‖v‖ = 1)
    (E : ℕ → BareExponents n) (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)) :
    let m : RF n := conformal
    let Q := q_w m m v b
    let G := sInf (Q '' Ioi 0)
    let L := conformalSlope n
    let T := fun i => totalWeight (E i)
    let A := angularSlope e L
    let gap := fun z : ℕ → ℝ =>
      Tendsto (fun i => angularGap (E i) (z i) / T i) atTop (𝓝 A) ∧
      Asymptotics.IsLittleO atTop (fun i => angularGap (E i) (z i) - T i * A) T
    (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => m x ^ (1 / e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing m ∧
      Continuous m ∧ Continuous m ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < m x) ∧
      (∫ x, m x) = 1 ∧ (∫ x, m x) = 1 ∧ (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
      (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
      (∀ x, (m x ^ (1 / e.q)) ^ e.q = m x) ∧
      (∀ (w : X n) (r : ℝ),
        let D := fun a : ℝ => ∫ x, (√(m (x + r • w)) - √(dilation m a x)) ^ 2
        D_sq m m w r = sInf ((fun a => D a + D a) '' Ioi 0))) ∧
    0 < G ∧ 0 < L ∧ Tendsto Q (𝓝[>] 0) (𝓝 L) ∧ L = ℓ_thm5 m m v b ∧
    (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
      Tendsto (fun i => sInf (R i univ) / T i) atTop (𝓝 G) ∧
      Tendsto (fun i => localRatio (R i) / T i) atTop (𝓝 L)) ∧
    (∃ s z : ℕ → ℝ, (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧ gap z ∧ gap s) ∧
    ((3 ≤ n ∧ G = L ∧ ∀ r > 0, L < Q r) ∨
      ((n = 1 ∨ n = 2) ∧ G < L ∧ (∃! r : ℝ, 0 < r ∧ Q r = G) ∧
        ∀ᶠ i in atTop, ∀ R ∈ ratioFamilies (E i), sInf (R univ) < localRatio R)) := by
  -- Rewrite the entire family so that the same equality covers both quantifiers.
  rw [funext (PureBareThm5Equiv.ratioFamilies_eq (n := n))]
  exact Thm5Limits.bare_theorem_5_conformal_dichotomy_physical
    (PureBareCoreEquiv.toBare e) o v hv (fun i => PureBareCoreEquiv.toBare (E i)) h g b t l

end HlsLean.Thm5Pure

/- Check proof axioms separately from the recursive closure of the statement.
Follow all types and also unfold the two dictionaries, including recursor rules. -/
open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let target := `HlsLean.Thm5Pure.pure_theorem_5_conformal_dichotomy_physical
  let some (.thmInfo thm) := env.constants.map₂.find? target
    | throwError "Missing local theorem {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.map₂ do
    if info.isAxiom then throwError "Local axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if name != target && !name.isInternal && !isPrivateName name then
      if let .thmInfo _ := info then throwError "Unexpected theorem {name}"
  let mut pending := thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "Local type dependency {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    let some ci := env.find? name | throwError "Unresolved constant {name}"
    pending := pending ++ ci.type.getUsedConstants
    if mod == `HlsLean.PureBareDefinitions || mod == `HlsLean.PureBareThm5Defs then
      if ci.isAxiom then throwError "Dictionary axiom {name}"
      if let some body := ci.value? (allowOpaque := true) then
        pending := pending ++ body.getUsedConstants
      match ci with
      | .inductInfo ind =>
        pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
        if isStructure env name then
          for field in getStructureFields env name do
            let some proj := getProjFnForField? env name field
              | throwError "Missing projection {name}.{field}"
            pending := pending.push proj
      | .ctorInfo ctor => pending := pending.push ctor.induct
      | .recInfo recInfo =>
        pending := pending ++ recInfo.all.toArray
        for rule in recInfo.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
    else
      unless (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod do
        throwError "Forbidden type dependency {mod} / {name}"
  logInfo m!"{target}: axioms {← collectAxioms target}, 0 local axioms, {seen.size} reachable constants, 0 leaks."
