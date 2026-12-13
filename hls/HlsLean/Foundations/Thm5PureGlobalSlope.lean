import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Theorem5LimitsCompletion

open MeasureTheory Set Filter Topology HlsLean.PureBare

namespace HlsLean.Thm5Pure

open PureBareCoreEquiv (toBare)
open PureBareThm5Equiv (ratioFamilies_eq)

set_option maxHeartbeats 2400000 in
/-- The global stability slope along a path of positive total weights.
The same median-normalized densities work in every direction, and the class
of inputs (nonnegative, real or complex) may vary with the index. -/
theorem pure_theorem_5_global_slope {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)) :
    ∃ m w : RF n,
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
      ∀ v : X n, ‖v‖ = 1 →
        let G := g_thm5 m w v b
        0 < G ∧ (∀ h > 0, 0 < D_sq m w v h) ∧
        ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
          Tendsto (fun i => sInf (R i univ) / totalWeight (E i)) atTop (𝓝 G) := by
  obtain ⟨m, w, profile, slope⟩ := Thm5Limits.bare_theorem_5_global_slope
    (toBare e) o (fun i => toBare (E i)) h g b t l
  refine ⟨m, w, profile, ?_⟩
  intro v hv
  obtain ⟨pos, cost, limit⟩ := slope v hv
  refine ⟨pos, cost, ?_⟩
  intro R hR
  refine limit R ?_
  intro i
  have hi := hR i
  rw [ratioFamilies_eq] at hi
  exact hi

end HlsLean.Thm5Pure

/- Follow every type recursively and unfold both pure dictionaries, including
the generated declarations of structures. Check proof axioms separately. -/
open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let target := `HlsLean.Thm5Pure.pure_theorem_5_global_slope
  let some (.thmInfo thm) := env.constants.map₂.find? target
    | throwError "Missing local theorem {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.map₂ do
    if info.isAxiom then throwError "Local axiom {name}"
    if name.getPrefix == `HlsLean.Thm5Pure && info.isTheorem && name != target then
      throwError "Unexpected theorem {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden axiom {ax} in {name}"
  let mut pending := thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  let mut count : Nat := 0
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some idx := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let mod := env.header.moduleNames[idx.toNat]!
    let some ci := env.find? c | throwError "Unknown constant {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod then continue
    unless mod == `HlsLean.PureBareDefinitions || mod == `HlsLean.PureBareThm5Defs do
      throwError "Forbidden type dependency {c} from {mod}"
    count := count + 1
    if ci.isAxiom then throwError "Dictionary axiom {c}"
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
  logInfo m!"{target}: {seen.size} constants ({count} PureBare), 0 leaks, 0 local axioms."
  logInfo m!"Axioms: {← collectAxioms target}"
