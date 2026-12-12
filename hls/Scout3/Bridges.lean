import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.HausdorffDistance
import HlsLean.SecantTheoremB

/-! Banach Fredholm reduction, fixed-space approximation numbers and a chart
for solutions expressed in local coordinates. Works at endpoints of parameter paths. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Scout3
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Distance to maps with range dimension at most n. Index zero is the top value. -/
def approx (n : ℕ) (T : E →L[ℝ] F) : ℝ :=
  Metric.infDist T {A : E →L[ℝ] F | Module.rank ℝ A.range ≤ (n : Cardinal)}

theorem approx_lipschitz (n : ℕ) :
    LipschitzWith 1 (approx (E := E) (F := F) n) :=
  Metric.lipschitz_infDist_pt _

theorem approx_continuous (n : ℕ) :
    Continuous (approx (E := E) (F := F) n) :=
  (approx_lipschitz n).continuous

theorem approx_gap_bound (n : ℕ) (T S : E →L[ℝ] F) :
    |approx n T - approx n S| ≤ ‖T - S‖ := by
  simpa [Real.dist_eq, dist_eq_norm] using (approx_lipschitz n).dist_le_mul T S

variable [CompleteSpace E]

theorem fredholm_bijective (K : E →L[ℝ] E) (hc : IsCompactOperator K)
    (hi : Function.Injective ⇑(1 - K : E →L[ℝ] E)) :
    Function.Bijective ⇑(1 - K : E →L[ℝ] E) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with he | hr
  · obtain ⟨v, hv, hn⟩ := he.exists_hasEigenvector
    have eq : K v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
    exact (hn (hi (by simp [eq]))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one] at hr
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hr

theorem fredholm_invertible (K : E →L[ℝ] E) (hc : IsCompactOperator K)
    (hi : Function.Injective ⇑(1 - K : E →L[ℝ] E)) :
    (1 - K : E →L[ℝ] E).IsInvertible := by
  have h := fredholm_bijective K hc hi
  exact ⟨ContinuousLinearEquiv.ofBijective (1 - K : E →L[ℝ] E)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2), rfl⟩

/-- Border an identity-minus-compact derivative by one scalar equation. -/
theorem bordered_invertible (A : E × ℝ →L[ℝ] E × ℝ)
    (K : E × ℝ →L[ℝ] E) (hc : IsCompactOperator K)
    (hrow : ∀ z, (A z).1 = z.1 - K z) (hi : Function.Injective A) :
    A.IsInvertible := by
  let L : E × ℝ →L[ℝ] ℝ := .snd ℝ E ℝ - (ContinuousLinearMap.snd ℝ E ℝ).comp A
  let R := K.prod L
  have hL : IsCompactOperator L := isCompactOperator_of_locallyCompactSpace_dom L
  have hR : IsCompactOperator R := by
    have h := (hc.clm_comp (ContinuousLinearMap.inl ℝ E ℝ)).add
      (hL.clm_comp (ContinuousLinearMap.inr ℝ E ℝ))
    have eq : ⇑R = _ := show ⇑R = (ContinuousLinearMap.inl ℝ E ℝ ∘ K) +
        (ContinuousLinearMap.inr ℝ E ℝ ∘ L) from by
      funext z
      simp [R]
    rw [eq]
    exact h
  have ha : A = 1 - R := by
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_
    · simpa [R] using hrow z
    · simp [R, L]
  rw [ha] at hi ⊢
  exact fredholm_invertible R hR hi

variable {I P : Type*} [TopologicalSpace I] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [CompleteSpace P] [CompleteSpace F]

/-- The local solution criterion is only required near the base pair.
Parameter p may take values on a segment and need only be continuous at s. -/
def chartOfImplicit {sol : I → Set E} {s : I} {x : E} {p : I → P}
    (hp : ContinuousAt p s) {f : P × E → F} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (p s, x)) (hn : n ≠ 0)
    (hi : (fderiv ℝ f (p s, x) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible)
    (he : ∀ᶠ q in 𝓝 (s,x), q.2 ∈ sol q.1 ↔ f (p q.1, q.2) = f (p s,x)) :
    HlsLean.Secant.Chart sol s x := by
  classical
  let g := hf.implicitFunction hn hi
  have hg : g (p s) = x := hf.implicitFunction_apply_self hn hi
  have hc : ContinuousAt (g ∘ p) s :=
    (show ContinuousAt g (p s) from (hf.contDiffAt_implicitFunction hn hi).continuousAt).comp hp
  have hmap : Tendsto (fun q : I × E => (p q.1,q.2)) (𝓝 (s,x)) (𝓝 (p s,x)) :=
    (hp.tendsto.comp (continuousAt_fst (p := (s,x))).tendsto).prodMk_nhds
      (continuousAt_snd (p := (s,x))).tendsto
  have uniq : ∀ᶠ q in 𝓝 (s,x), q.2 ∈ sol q.1 ↔ g (p q.1) = q.2 := by
    filter_upwards [he, hmap.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi)]
      with q hq hq'
    exact hq.trans hq'
  have hr := mem_nhds_prod_iff.mp uniq
  let u := hr.choose
  let v := hr.choose_spec.2.choose
  have hrect : u ×ˢ v ⊆ {q : I × E | q.2 ∈ sol q.1 ↔ g (p q.1) = q.2} :=
    hr.choose_spec.2.choose_spec.2
  refine ⟨interior v, isOpen_interior, mem_interior_iff_mem_nhds.mpr
    hr.choose_spec.2.choose_spec.1, g ∘ p, hg, hc, ?_, ?_⟩
  · have hm : Tendsto (fun t => (t, (g ∘ p) t)) (𝓝 s) (𝓝 (s,x)) := by
      simpa only [Function.comp_apply, id_eq, hg] using
        (tendsto_id.prodMk_nhds hc.tendsto)
    filter_upwards [hm.eventually uniq] with t ht
    exact ht.mpr rfl
  · filter_upwards [show u ∈ 𝓝 s from hr.choose_spec.1] with t ht y hy hyv
    exact ((hrect (a := (t,y)) ⟨ht, interior_subset hyv⟩).mp hy).symm
end Scout3
