import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-
Adapted from artnoage/lean_for_optimal_transport, GradientFlows/Ch2/Helly.lean.
CC0 1.0 Universal, see CC0.txt.
Modified in this scout for Lean / Mathlib v4.34.0-rc2. See README.md for attribution and changes.
-/


/- Written by codex. -/


/-!
# Helly selection for antitone functions

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Lemma 3.3.3, p. 70.
The time domain may be any subset of the real line, including an unbounded interval.
-/


namespace GradientFlows

open Set Filter TopologicalSpace Topology

/-- A subset of a second-countable linearly ordered space has a countable cofinal subset. -/
private theorem exists_countable_cofinal_subset {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [SecondCountableTopology α] [ClosedIicTopology α] (s : Set α) :
    ∃ d : Set α, d.Countable ∧ d ⊆ s ∧ ∀ x ∈ s, ∃ y ∈ d, x ≤ y := by
  by_cases h : ∃ a, IsGreatest s a
  · obtain ⟨a, ha, hmax⟩ := h
    exact ⟨{a}, countable_singleton _, singleton_subset_iff.mpr ha,
      fun x hx ↦ ⟨a, rfl, hmax hx⟩⟩
  obtain ⟨t, ht, hd⟩ := exists_countable_dense s
  let d : Set α := Subtype.val '' t
  have hc : d.Countable := ht.image Subtype.val
  have hsub : d ⊆ s := Subtype.coe_image_subset s t
  have hcl : s ⊆ closure d := fun y hy ↦
    mem_closure_image continuous_subtype_val.continuousAt (hd ⟨y, hy⟩)
  refine ⟨d, hc, hsub, fun x hx ↦ ?_⟩
  have he : ∃ y ∈ s, x < y := by
    by_contra! hle
    exact h ⟨x, hx, fun y hy ↦ hle y hy⟩
  obtain ⟨y, hy, hxy⟩ := he
  obtain ⟨z, hxz, hz⟩ := mem_closure_iff.mp (hcl hy) (Ioi x) isOpen_Ioi hxy
  exact ⟨z, hz, hxz.le⟩

/-- **Helly's selection theorem** (AGS Lemma 3.3.3). A sequence of antitone functions into a
compact second-countable linear order has a pointwise convergent subsequence
with antitone limit. In particular this applies to `EReal` on `[0, T]` or `[0, ∞)`. -/
theorem helly_selection {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [CompactSpace β]
    (u : ℕ → α → β) (hu : ∀ n, Antitone (u n)) :
    ∃ (k : ℕ → ℕ) (f : α → β), StrictMono k ∧ Antitone f ∧
      ∀ x, Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x)) := by
  classical
  -- First take a common ultrafilter limit at all times.
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let f (x : α) := (U.map (fun n ↦ u n x)).lim
  have hlim (x : α) : Tendsto (fun n ↦ u n x) U (𝓝 (f x)) :=
    (U.map (fun n ↦ u n x)).le_nhds_lim
  have hf : Antitone f := fun _ _ hxy ↦
    le_of_tendsto_of_tendsto' (hlim _) (hlim _) (fun n ↦ hu n hxy)
  -- Take countably many test times, cofinal or coinitial in the strict level sets of `f`.
  obtain ⟨q, hq, htop⟩ := exists_countable_generateFrom_Ioi_Iio β
  let : Countable q := hq.to_subtype
  choose L hLc hLsub hL using fun c : q ↦
    exists_countable_cofinal_subset {x | c.val < f x}
  choose R hRc hRsub hR using fun c : q ↦
    exists_countable_cofinal_subset (α := αᵒᵈ) {x | f x < c.val}
  let D : Set α := (⋃ c, L c) ∪ (⋃ c, R c)
  have hD : D.Countable := (countable_iUnion hLc).union (countable_iUnion hRc)
  let : Countable D := hD.to_subtype
  have hcluster : MapClusterPt (fun x : D ↦ f x) atTop (fun n (x : D) ↦ u n x) :=
    mapClusterPt_iff_ultrafilter.mpr
      ⟨U, Ultrafilter.of_le _, tendsto_pi_nhds.mpr fun x ↦ hlim x⟩
  obtain ⟨k, hk, htest⟩ := hcluster.tendsto_subseq
  have hDlim (x : α) (hx : x ∈ D) : Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x)) :=
    tendsto_pi_nhds.mp htest ⟨x, hx⟩
  -- Monotonicity transfers the strict bounds at the test times to every time.
  refine ⟨k, f, hk, hf, fun x ↦ ?_⟩
  rw [htop, tendsto_nhds_generateFrom_iff]
  rintro _ ⟨b, hb, rfl | rfl⟩ hbx
  · let v : q := ⟨b, hb⟩
    obtain ⟨y, hy, hxy⟩ := hL v x hbx
    have hb' : b < f y := hLsub v hy
    exact ((hDlim y (Or.inl (mem_iUnion_of_mem v hy))).eventually (eventually_gt_nhds hb')).mono
      fun n hn ↦ hn.trans_le (hu (k n) hxy)
  · let v : q := ⟨b, hb⟩
    obtain ⟨y, hy, hyx⟩ := hR v x hbx
    have hb' : f y < b := hRsub v hy
    exact ((hDlim y (Or.inr (mem_iUnion_of_mem v hy))).eventually (eventually_lt_nhds hb')).mono
      fun n hn ↦ (hu (k n) hyx).trans_lt hn

end GradientFlows


open Set Filter Topology
open scoped ENNReal
theorem radial_selection (u : ℕ → Ioi (0 : ℝ) → ℝ≥0∞)
    (hu : ∀ n, Antitone (u n)) :
    ∃ (k : ℕ → ℕ) (f : Ioi (0 : ℝ) → ℝ≥0∞), StrictMono k ∧ Antitone f ∧
      ∀ x, Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x)) :=
  GradientFlows.helly_selection u hu

#print axioms GradientFlows.helly_selection
#print axioms radial_selection


/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Adapted from mathlib4 PR 43904 by t4v1.
Released under the Apache 2.0 license as described in LICENSE.
Modified in this scout for Lean / Mathlib v4.34.0-rc2. See README.md for attribution and changes.
-/

open Set Function Metric MeasurableSpace
open scoped Pointwise ENNReal NNReal
local notation "dim" => Module.finrank ℝ
noncomputable section
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [Nontrivial E] (μ : Measure E) [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
/-- **Polar coordinates for a Lebesgue integral against an additive Haar measure.**

Let `μ` be an additive Haar measure on a nontrivial finite-dimensional real normed space `E`
of dimension `n`. Then the integral of a non-negative measurable function against `μ`
decomposes as an integral over the unit sphere, with respect to the sphere measure
`MeasureTheory.Measure.toSphere`, of a radial integral carrying the density `r ^ (n - 1)`.

This is the `lintegral` form of
`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`, for a general integrand.
The Bochner and integrability corollaries of that theorem,
`MeasureTheory.integral_fun_norm_addHaar` and
`MeasureTheory.integrableOn_fun_norm_addHaar`, are both restricted to radial integrands. -/
theorem lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ ω : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (dim E - 1)) * f (r • (ω : E))) ∂μ.toSphere := by
  -- `homeomorphUnitSphereProd` carries `μ` on `{0}ᶜ` to `μ.toSphere.prod (volumeIoiPow _)`
  have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) fun p ↦ f ((homeomorphUnitSphereProd E).symm p)
  simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
    lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton] at h
  -- Tonelli, then unfold the density of `volumeIoiPow` on the radial factor
  rw [h, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi, Pi.mul_def]

/-- **Polar coordinates on a ball.** For a measurable `f : E → ℝ≥0∞`, the integral of `f` over
`ball c R` against `μ` is the integral over the unit sphere, against `μ.toSphere`, of the radial
integral of `ρ ^ (n - 1) * f (c + ρ • ω)` over `Ioo 0 R`, where `n = Module.finrank ℝ E`.

This is `lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi` centred at `c` and localised to
a ball. -/
theorem setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo (c : E) (R : ℝ) {f : E → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y in ball c R, f y ∂μ = ∫⁻ ω : sphere (0 : E) 1,
      (∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal (ρ ^ (dim E - 1)) * f (c + ρ • (ω : E)))
      ∂μ.toSphere := by
  -- extend `f` by zero off the ball and translate the centre to `0`
  rw [← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self ((ball c R).indicator f) c,
    lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi μ
      (by fun_prop (disch := exact measurableSet_ball))]
  -- on each ray, the indicator of the ball cuts `Ioi 0` down to `Ioo 0 R`
  refine lintegral_congr fun ω ↦ ?_
  rw [← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  simp [indicator, dist_self_add_left, norm_smul, abs_of_pos hρ]

end MeasureTheory
end

#print axioms MeasureTheory.lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi
#print axioms MeasureTheory.setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo


namespace HlsScout

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-- Power form of the sharp radial envelope. No division at the origin. -/
theorem radial_pow_mul_ball_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) {f : E → ℝ≥0∞}
    (hf : ∀ x y, ‖x‖ ≤ ‖y‖ → f y ≤ f x) {p : ℝ} (hp : 0 ≤ p) (x : E) :
    f x ^ p * μ (ball 0 ‖x‖) ≤ ∫⁻ y, f y ^ p ∂μ := by
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_ball ?_)
    (setLIntegral_le_lintegral (ball 0 ‖x‖) (fun y ↦ f y ^ p))
  intro y hy
  have h : ‖y‖ < ‖x‖ := by simpa [Metric.mem_ball] using hy
  exact ENNReal.rpow_le_rpow (hf y x h.le) hp

/-- Helly for two profiles with a single subsequence, at every positive radius. -/
theorem radial_selection_pair (u v : ℕ → Ioi (0 : ℝ) → ℝ≥0∞)
    (hu : ∀ n, Antitone (u n)) (hv : ∀ n, Antitone (v n)) :
    ∃ (k : ℕ → ℕ) (f g : Ioi (0 : ℝ) → ℝ≥0∞),
      StrictMono k ∧ Antitone f ∧ Antitone g ∧
      (∀ x, Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x))) ∧
      (∀ x, Tendsto (fun n ↦ v (k n) x) atTop (𝓝 (g x))) := by
  obtain ⟨k, f, hk, hf, h₁⟩ := radial_selection u hu
  obtain ⟨l, g, hl, hg, h₂⟩ := radial_selection (fun n ↦ v (k n)) (fun n ↦ hv (k n))
  exact ⟨k ∘ l, f, g, hk.comp hl, hf, hg, fun x ↦ (h₁ x).comp hl.tendsto_atTop, h₂⟩

end HlsScout
#print axioms HlsScout.radial_pow_mul_ball_le
#print axioms HlsScout.radial_selection_pair


section

/-
Adapted from the-omega-institute/trureturing, D5/S3/Topology/Measures.
Released under the Apache 2.0 license as described in LICENSE.
Modified in this scout for Lean / Mathlib v4.34.0-rc2. See README.md for attribution and changes.
-/


set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Topology

namespace D5.S3.Topology.Measures.IntegralEpsilonDomination

universe u

/-- Integral convergence with controls that may vary with epsilon. -/
theorem tendsto_integral_of_epsilon_domination {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (M : ℝ)
    (hf : ∀ n, Integrable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → Ω → ℝ) (b : Ω → ℝ),
      (∀ n, Integrable (a n) μ) ∧ Integrable b μ ∧
      (∀ n x, 0 ≤ a n x) ∧ (∀ x, 0 ≤ b x) ∧
      (∀ n, ∫ x, a n x ∂μ ≤ M) ∧
      (∀ n x, f n x ≤ ε * a n x + b x)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  have hM : 0 ≤ M := by
    obtain ⟨a, _, _, _, ha_nonneg, _, henergy, _⟩ := hcontrol 1 zero_lt_one
    exact (integral_nonneg (ha_nonneg 0)).trans (henergy 0)
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun n => hc.trans_le (integral_nonneg (hf_nonneg n))
  · intro η hη
    let ε : ℝ := η / (2 * (M + 1))
    have hε : 0 < ε := div_pos hη (by linarith)
    obtain ⟨a, b, ha, hb, ha_nonneg, hb_nonneg, henergy, hbound⟩ := hcontrol ε hε
    let F : ℕ → Ω → ℝ := fun n x => max (f n x - ε * a n x) 0
    have hF_nonneg : ∀ n x, 0 ≤ F n x := fun _ _ => le_max_right _ _
    have hFbound : ∀ n x, F n x ≤ b x := by
      intro n x
      apply max_le
      · linarith [hbound n x]
      · exact hb_nonneg x
    have hF_le : ∀ n x, F n x ≤ f n x := by
      intro n x
      apply max_le
      · linarith [mul_nonneg hε.le (ha_nonneg n x)]
      · exact hf_nonneg n x
    have hFi : ∀ n, Integrable (F n) μ := by
      intro n
      apply hb.mono'
      · have hmeas := ((hf n).sub ((ha n).const_mul ε)).aestronglyMeasurable
        simpa only [F, Pi.sub_apply, id_eq] using
          (continuous_id.max continuous_const).comp_aestronglyMeasurable hmeas
      · exact ae_of_all μ (fun x => by
          rw [Real.norm_of_nonneg (hF_nonneg n x)]
          exact hFbound n x)
    have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
      filter_upwards [hlim] with x hx
      exact squeeze_zero (fun n => hF_nonneg n x) (fun n => hF_le n x) hx
    have hFint : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
      have ht := tendsto_setToFun_of_dominated_convergence
        (dominatedFinMeasAdditive_weightedSMul μ) b
        (fun n => (hFi n).aestronglyMeasurable) hb
        (fun n => ae_of_all μ (fun x => by
          rw [Real.norm_of_nonneg (hF_nonneg n x)]
          exact hFbound n x)) hFlim
      simpa only [← integral_eq_setToFun, integral_zero] using ht
    have hεM : ε * M < η / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (M + 1))]
      nlinarith
    filter_upwards [(tendsto_order.1 hFint).2 (η / 2) (by linarith)] with n hn
    have hle : ∫ x, f n x ∂μ ≤ ε * M + ∫ x, F n x ∂μ := by
      calc
        _ ≤ ∫ x, ε * a n x + F n x ∂μ := by
          apply integral_mono (hf n) (((ha n).const_mul ε).add (hFi n))
          intro x
          have hm := le_max_left (f n x - ε * a n x) 0
          dsimp [F]
          linarith
        _ = ε * (∫ x, a n x ∂μ) + ∫ x, F n x ∂μ := by
          rw [integral_add ((ha n).const_mul ε) (hFi n), integral_const_mul]
        _ ≤ ε * M + ∫ x, F n x ∂μ := by
          linarith [mul_le_mul_of_nonneg_left (henergy n) hε.le]
    linarith


end D5.S3.Topology.Measures.IntegralEpsilonDomination


set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace D5.S3.Topology.Measures.BrezisLiebPowerDefect

universe u

private theorem power_increment_bound (p : ℝ) (hp : 0 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1
    (Real.continuousAt_rpow_const 1 p (Or.inr hp.le)) ε hε
  let A : ℝ := δ⁻¹
  have hA : 0 ≤ A := inv_nonneg.mpr hδ.le
  refine ⟨(A + 1) ^ p + A ^ p, add_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg hA _), ?_⟩
  intro a b
  by_cases hsmall : ‖b‖ < δ * ‖a‖
  · have ha : 0 < ‖a‖ := by nlinarith [norm_nonneg b]
    have hratio : |‖a + b‖ / ‖a‖ - 1| < δ := by
      rw [div_sub_one ha.ne', abs_div, abs_of_pos ha]
      apply (div_lt_iff₀ ha).2
      have hn : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := by
        simpa using abs_norm_sub_norm_le (a + b) a
      exact hn.trans_lt hsmall
    have hc : |(‖a + b‖ / ‖a‖) ^ p - 1| < ε := by
      simpa only [Real.dist_eq, Real.one_rpow] using hclose hratio
    have heq : |‖a + b‖ ^ p - ‖a‖ ^ p| =
        |(‖a + b‖ / ‖a‖) ^ p - 1| * ‖a‖ ^ p := by
      have hraw : ‖a + b‖ ^ p - ‖a‖ ^ p =
          ((‖a + b‖ / ‖a‖) ^ p - 1) * ‖a‖ ^ p := by
        rw [sub_mul, one_mul, ← Real.mul_rpow (div_nonneg (norm_nonneg _) ha.le) ha.le,
          div_mul_cancel₀ _ ha.ne']
      rw [hraw, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a) p)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg (norm_nonneg a) p)).trans
      (le_add_of_nonneg_right (mul_nonneg
        (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hA _))
        (Real.rpow_nonneg (norm_nonneg b) p)))
  · have hlarge : δ * ‖a‖ ≤ ‖b‖ := le_of_not_gt hsmall
    have hab : ‖a‖ ≤ A * ‖b‖ := by
      dsimp only [A]
      rw [inv_mul_eq_div, le_div_iff₀ hδ]
      nlinarith
    have hsum : ‖a + b‖ ≤ (A + 1) * ‖b‖ :=
      (norm_add_le a b).trans (by nlinarith)
    have hpa := Real.rpow_le_rpow (norm_nonneg a) hab hp.le
    have hps := Real.rpow_le_rpow (norm_nonneg (a + b)) hsum hp.le
    rw [Real.mul_rpow hA (norm_nonneg b)] at hpa
    rw [Real.mul_rpow (by linarith : 0 ≤ A + 1) (norm_nonneg b)] at hps
    calc
      |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ‖a + b‖ ^ p + ‖a‖ ^ p :=
        abs_sub_le_iff.2 ⟨by linarith [Real.rpow_nonneg (norm_nonneg a) p],
          by linarith [Real.rpow_nonneg (norm_nonneg (a + b)) p]⟩
      _ ≤ ε * ‖a‖ ^ p + ((A + 1) ^ p + A ^ p) * ‖b‖ ^ p := by
        nlinarith [mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg a) p)]

/-- Full L1 Brézis–Lieb power splitting on an arbitrary measure space. -/
theorem brezis_lieb_power_defect {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ) (hp : 0 < p) (M : ℝ≥0)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hM : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ ≤ (M : ℝ≥0∞)) :
    AEStronglyMeasurable g μ ∧
    (∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ (M : ℝ≥0∞)) ∧
    Integrable (fun x => ‖g x‖ ^ p) μ ∧
    (∀ n, Integrable (fun x => ‖f n x‖ ^ p) μ ∧
      Integrable (fun x => ‖f n x - g x‖ ^ p) μ ∧
      Integrable (fun x => ‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p) μ) ∧
    Tendsto (fun n => ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ x, ‖f n x‖ ^ p ∂μ) - (∫ x, ‖f n x - g x‖ ^ p ∂μ))
      atTop (𝓝 (∫ x, ‖g x‖ ^ p ∂μ)) := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hfg
  have hgmass : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ (M : ℝ≥0∞) := by
    calc
      _ = ∫⁻ x, liminf (fun n => ‖f n x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hfg] with x hx
        exact (hx.enorm.ennrpow_const p).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hf n).enorm.pow_const p)
      _ ≤ (M : ℝ≥0∞) := liminf_le_of_frequently_le' (Eventually.of_forall hM).frequently
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ := by
    intro n
    refine ⟨hf n, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpt).2 ?_⟩
    simpa only [ENNReal.toReal_ofReal hp.le] using (hM n).trans_lt ENNReal.coe_lt_top
  have hgp : MemLp g (ENNReal.ofReal p) μ := by
    refine ⟨hg, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpt).2 ?_⟩
    simpa only [ENNReal.toReal_ofReal hp.le] using hgmass.trans_lt ENNReal.coe_lt_top
  have hgi : Integrable (fun x => ‖g x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using hgp.integrable_norm_rpow hp0 hpt
  have hfi : ∀ n, Integrable (fun x => ‖f n x‖ ^ p) μ := by
    intro n
    simpa only [ENNReal.toReal_ofReal hp.le] using (hfp n).integrable_norm_rpow hp0 hpt
  have hri : ∀ n, Integrable (fun x => ‖f n x - g x‖ ^ p) μ := by
    intro n
    simpa only [ENNReal.toReal_ofReal hp.le, Pi.sub_apply] using
      ((hfp n).sub hgp).integrable_norm_rpow hp0 hpt
  let d : ℕ → Ω → ℝ := fun n x => ‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p
  have hdi : ∀ n, Integrable (d n) μ := fun n => ((hfi n).sub (hri n)).sub hgi
  have hdlim : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 0) := by
    filter_upwards [hfg] with x hx
    have h₁ := hx.norm.rpow_const (Or.inr hp.le)
    have h₂ := (hx.sub_const (g x)).norm.rpow_const (Or.inr hp.le)
    simpa only [d, sub_self, norm_zero, Real.zero_rpow hp.ne', sub_zero] using
      (h₁.sub h₂).sub_const (‖g x‖ ^ p)
  have henergy : ∀ n, ∫ x, ‖f n x‖ ^ p ∂μ ≤ (M : ℝ) := by
    intro n
    have heq : ENNReal.ofReal (∫ x, ‖f n x‖ ^ p ∂μ) = ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hfi n)]
      · congr 1
        funext x
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
      · exact ae_of_all μ (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    have hb := hM n
    rw [← heq, ← ENNReal.ofReal_coe_nnreal] at hb
    exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 hb
  have habs : Tendsto (fun n => ∫ x, |d n x| ∂μ) atTop (𝓝 0) := by
    refine IntegralEpsilonDomination.tendsto_integral_of_epsilon_domination μ
      (fun n x => |d n x|) (M : ℝ) (fun n => (hdi n).abs) ?_
      (fun n x => abs_nonneg _) ?_
    · filter_upwards [hdlim] with x hx
      simpa only [abs_zero] using hx.abs
    · intro ε hε
      obtain ⟨C, hC, hbound⟩ := power_increment_bound p hp ε hε
      refine ⟨(fun n x => ‖f n x‖ ^ p), (fun x => (C + 1) * ‖g x‖ ^ p),
        hfi, hgi.const_mul (C + 1), (fun n x => Real.rpow_nonneg (norm_nonneg _) _),
        (fun x => mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)),
        henergy, ?_⟩
      intro n x
      have hb := hbound (f n x) (-g x)
      simp only [← sub_eq_add_neg, norm_neg] at hb
      have ht := abs_sub (‖f n x‖ ^ p - ‖f n x - g x‖ ^ p) (‖g x‖ ^ p)
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at ht
      rw [abs_sub_comm] at hb
      dsimp only [d]
      linarith
  refine ⟨hg, hgmass, hgi, fun n => ⟨hfi n, hri n, hdi n⟩, habs, ?_⟩
  have hsigned : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) habs
    exact norm_integral_le_integral_norm (d n)
  have ht := hsigned.add_const (∫ x, ‖g x‖ ^ p ∂μ)
  have heq (n : ℕ) : (∫ x, d n x ∂μ) =
      (∫ x, ‖f n x‖ ^ p ∂μ) - (∫ x, ‖f n x - g x‖ ^ p ∂μ) -
        (∫ x, ‖g x‖ ^ p ∂μ) := by
    dsimp only [d]
    simpa only [Pi.sub_apply, integral_sub (hfi n) (hri n)] using
      integral_sub ((hfi n).sub (hri n)) hgi
  simp_rw [heq, sub_add_cancel] at ht
  simpa only [zero_add] using ht


end D5.S3.Topology.Measures.BrezisLiebPowerDefect

#print axioms D5.S3.Topology.Measures.IntegralEpsilonDomination.tendsto_integral_of_epsilon_domination
#print axioms D5.S3.Topology.Measures.BrezisLiebPowerDefect.brezis_lieb_power_defect


end

