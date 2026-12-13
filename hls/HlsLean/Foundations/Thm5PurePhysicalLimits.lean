import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Theorem5LimitsCompletion

open MeasureTheory Set Filter Topology HlsLean.PureBare

namespace HlsLean.Thm5Pure

open PureBareCoreEquiv (toBare)

set_option maxHeartbeats 3200000 in
/-- One median-normalized pair works along every path of positive weights.
The two angular norms are chosen before the direction, and the scalar
class in the global and punctured local limits may vary with the index. -/
theorem pure_theorem_5_physical_limits {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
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
    ∀ E : ℕ → BareExponents n, (∀ i, based e (E i)) → (∀ i, IsWeighted (E i)) →
    ∀ b : ℝ, Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0) →
    Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b) →
    ∃ s z : ℕ → ℝ,
    (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧
    ∀ v : X n, ‖v‖ = 1 →
      let T := fun i => totalWeight (E i)
      let G := g_thm5 m w v b
      let Λ := ℓ_thm5 m w v b
      let A := angularSlope e Λ
      let gap := fun r : ℕ → ℝ =>
        let D := fun i => angularGap (E i) (r i)
        Tendsto (fun i => D i / T i) atTop (𝓝 A) ∧
        Asymptotics.IsLittleO atTop (fun i => D i - T i * A) T
      0 < N m w v ∧ 0 < I_m m v ∧ 0 < I_w w v ∧ 0 < G ∧ G ≤ Λ ∧ 0 < Λ ∧
      (∀ h > 0, 0 < D_sq m w v h) ∧
      Tendsto (fun h => D_sq m w v h / h ^ 2) (𝓝[>] 0) (𝓝 (N m w v)) ∧
      Tendsto (fun h => L_m m v h / h ^ 2) (𝓝[>] 0) (𝓝 (I_m m v / 2)) ∧
      Tendsto (fun h => L_w w v h / h ^ 2) (𝓝[>] 0) (𝓝 (I_w w v / 2)) ∧
      Tendsto (q_w m w v b) (𝓝[>] 0) (𝓝 Λ) ∧
      (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
        Tendsto (fun i => sInf (R i univ) / T i) atTop (𝓝 G) ∧
        Tendsto (fun i => localRatio (R i) / T i) atTop (𝓝 Λ)) ∧
      gap s ∧ gap z := by
  obtain ⟨m, w, profile, paths⟩ := Thm5Limits.bare_theorem_5_physical_limits (toBare e) o
  refine ⟨m, w, profile, ?_⟩
  intro E h g b t l
  obtain ⟨s, z, norms, limits⟩ := paths (fun i => toBare (E i)) h g b t l
  refine ⟨s, z, ?_, ?_⟩
  · intro i
    exact ⟨(PureBareThm5Equiv.AngularData_iff (E i) (s i) (z i)).mpr (norms i).1,
      (norms i).2⟩
  intro v hv T G Λ A gap
  obtain ⟨hn, hi, hj, hg, hle, hΛ, hd, d, u, w', q, classes, rates⟩ := limits v hv
  refine ⟨hn, hi, hj, hg, hle, hΛ, hd, d, u, w', q, ?_, rates⟩
  intro R hR
  apply classes R
  intro i
  have mem := hR i
  rw [PureBareThm5Equiv.ratioFamilies_eq] at mem
  exact mem

end HlsLean.Thm5Pure

/- Check proof axioms separately from the recursive dependencies of the statement. -/
open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let target := `HlsLean.Thm5Pure.pure_theorem_5_physical_limits
  let some (.thmInfo thm) := env.constants.map₂.find? target
    | throwError "Missing local theorem {target}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.map₂ do
    if info.isAxiom then throwError "Local axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden axiom {ax} in {name}"
  let dictionaries := #[`HlsLean.PureBareDefinitions, `HlsLean.PureBareThm5Defs]
  let mut pending := thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | throwError "Local type dependency {name}"
    let mod := env.header.moduleNames[i.toNat]!
    let some ci := env.find? name | throwError "Unresolved dependency {name}"
    pending := pending ++ ci.type.getUsedConstants
    if dictionaries.contains mod then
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
  logInfo m!"{target}: 0 local axioms, axioms {← collectAxioms target}, {seen.size} constants, 0 leaks."
