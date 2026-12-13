import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Theorem5LimitsCompletion

/-! # Theorem 5. Local slope for the three scalar classes -/

open MeasureTheory Set Filter Topology HlsLean.PureBare

namespace HlsLean.Thm5Pure

open PureBareCoreEquiv (toBare)

set_option maxHeartbeats 2400000 in
/-- The right limit of the translation quotient and the normalized punctured
local liminf have the same positive slope. The scalar class may vary with `i`. -/
theorem pure_theorem_5_local_slope {n : ℕ} (e : BareExponents n)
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
        0 < N m w v ∧ 0 < ℓ_thm5 m w v b ∧
        Tendsto (q_w m w v b) (𝓝[>] 0) (𝓝 (ℓ_thm5 m w v b)) ∧
        ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
          Tendsto (fun i => localRatio (R i) / totalWeight (E i)) atTop
            (𝓝 (ℓ_thm5 m w v b)) := by
  -- After identifying the sets of ratios, the entire statement agrees by reduction.
  simp only [PureBareThm5Equiv.ratioFamilies_eq]
  exact Thm5Limits.bare_theorem_5_local_slope (toBare e) o (fun i => toBare (E i)) h g b t l

end HlsLean.Thm5Pure

/-! ## Audit of proof axioms and recursive type dependencies -/

open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let target := `HlsLean.Thm5Pure.pure_theorem_5_local_slope
  let some (.thmInfo thm) := env.constants.map₂.find? target
    | throwError "Missing local theorem {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (name, ci) in env.constants.map₂ do
    if ci.isAxiom then throwError "Local postulate {name}"
    if name.getPrefix == `HlsLean.Thm5Pure && ci.isTheorem && name != target then
      throwError "Unexpected theorem {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden postulate {ax} in {name}"
  let mut pending := thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let mod := env.header.moduleNames[i.toNat]!
    let some ci := env.find? c | throwError "Unknown type dependency {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod then continue
    unless mod == `HlsLean.PureBareDefinitions || mod == `HlsLean.PureBareThm5Defs do
      throwError "Forbidden type dependency {c} from {mod}"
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
  logInfo m!"{target} axioms {← collectAxioms target}, 0 local postulates, {seen.size} constants, 0 type leaks."
