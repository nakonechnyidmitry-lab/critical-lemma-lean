import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-
Copyright (c) 2022 Kalle Kytölä. All rights reserved.
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Adapted from mathlib4 PR 44813 by wwylele, PDEAtlas, TauCeti and
google-deepmind/formal-papers (PaperLib RieszRearrangement1D).
Released under the Apache 2.0 license as described in LICENSE.
Modified in this scout for Lean / Mathlib v4.34.0-rc2. See README.md for attribution and changes.
-/


noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace MeasureTheory
section
variable {α : Type*} [MeasurableSpace α]
/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula
for an `ENNReal`-valued function. -/
theorem lintegral_eq_lintegral_measure_ofReal_le (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | .ofReal t ≤ f x} := by
  by_cases h : f =ᵐ[μ] fun x ↦ .ofReal (f x).toReal
  · rw [lintegral_congr_ae h, lintegral_eq_lintegral_meas_le μ (.of_forall (by simp)) (by fun_prop)]
    congr with t
    apply measure_congr
    filter_upwards [h] with x hx
    change (t ≤ (f x).toReal) = (ENNReal.ofReal t ≤ f x)
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hx]
  · have h' : μ {x | f x = ∞} ≠ 0 := by grind [ENNReal.ofReal_toReal_eq_iff, aeEq_iff]
    rw [lintegral_eq_top_of_measure_eq_top_ne_zero hf h', Eq.comm, ← top_le_iff]
    trans ∫⁻ (t : ℝ) in Ioi 0, μ {x | f x = ∞}
    · simp [h']
    · gcongr
      simp +contextual


end
end MeasureTheory

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}

/-- For almost every level `t > 0` the sets `{f ≥ t}` and `{f > t}` have the same measure. -/
theorem ae_measure_le_eq_measure_lt (μ : Measure α) (f : α → ℝ≥0∞) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      μ {x | ENNReal.ofReal t ≤ f x} = μ {x | ENNReal.ofReal t < f x} := by
  have hc := countable_meas_le_ne_meas_lt μ f
  have hc' : (Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹'
      {T | μ {x | T ≤ f x} ≠ μ {x | T < f x}}).Countable :=
    MapsTo.countable_of_injOn (f := ENNReal.ofReal) (fun _ ht ↦ ht.2)
      (by
        intro a ha b hb hab
        exact (ENNReal.ofReal_eq_ofReal_iff (le_of_lt ha.1) (le_of_lt hb.1)).mp hab)
      hc
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hc'.measure_zero volume)] with t ht ht0
  by_contra hne
  exact ht ⟨ht0, hne⟩

/-- **Functions with the same distribution have the same integral**, by the layer cake
formula. The two functions may live on different measure spaces. -/
theorem lintegral_eq_of_measure_lt_eq (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (h : ∀ t : ℝ≥0∞, μ {x | t < f x} = ν {y | t < g y}) : ∫⁻ x, f x ∂μ = ∫⁻ y, g y ∂ν := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf, lintegral_eq_lintegral_measure_ofReal_le ν hg]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_measure_le_eq_measure_lt μ f, ae_measure_le_eq_measure_lt ν g] with t h1 h2
  rw [h1, h2, h]

/-- Functions with the same distribution have the same integral of the `p`-th power, `p > 0`. -/
theorem lintegral_rpow_eq_of_measure_lt_eq (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (h : ∀ t : ℝ≥0∞, μ {x | t < f x} = ν {y | t < g y}) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, f x ^ p ∂μ = ∫⁻ y, g y ^ p ∂ν := by
  refine lintegral_eq_of_measure_lt_eq (hf.pow_const p) (hg.pow_const p) fun t ↦ ?_
  have e1 : {x | t < f x ^ p} = {x | t ^ p⁻¹ < f x} := by
    ext x
    exact (ENNReal.rpow_inv_lt_iff hp).symm
  have e2 : {y | t < g y ^ p} = {y | t ^ p⁻¹ < g y} := by
    ext y
    exact (ENNReal.rpow_inv_lt_iff hp).symm
  rw [e1, e2, h]
end MeasureTheory

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

namespace PDE.Analysis.Rearrangement

/-! ## The rearrangement -/

section SymmDecr

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E} {f : E → ℝ≥0∞}

/-- The symmetric decreasing rearrangement of `f` with respect to `μ`:
`f*(x) = sup {t : μ(B(0, |x|)) < μ {f > t}}`. -/
def symmDecr (μ : Measure E) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  sSup {t | μ (ball 0 ‖x‖) < μ {y | t < f y}}

/-- The rearrangement does not increase when `|x|` grows. -/
theorem symmDecr_le_of_norm_le {x y : E} (h : ‖x‖ ≤ ‖y‖) : symmDecr μ f y ≤ symmDecr μ f x :=
  sSup_le_sSup fun _ ht ↦ lt_of_le_of_lt (measure_mono (ball_subset_ball h)) ht

/-- The rearrangement is radial. -/
theorem symmDecr_eq_of_norm_eq {x y : E} (h : ‖x‖ = ‖y‖) : symmDecr μ f x = symmDecr μ f y :=
  le_antisymm (symmDecr_le_of_norm_le h.ge) (symmDecr_le_of_norm_le h.le)

/-- **The sets `{f* > t}`.** A point `x` lies in `{f* > t}` exactly when the ball of radius
`|x|` has less measure than `{f > t}`. -/
theorem lt_symmDecr_iff {t : ℝ≥0∞} {x : E} :
    t < symmDecr μ f x ↔ μ (ball 0 ‖x‖) < μ {y | t < f y} := by
  rw [symmDecr, lt_sSup_iff]
  constructor
  · rintro ⟨s, hs, hts⟩
    exact lt_of_lt_of_le hs (measure_mono fun y hy ↦ hts.trans hy)
  · intro h
    have ht : t ≠ ∞ := by
      rintro rfl
      simp at h
    -- `{f > t}` is the increasing union of the sets `{f > t + 1 / (k + 1)}`
    have hmono : Monotone fun k : ℕ ↦ {y | t + ((k : ℝ≥0∞) + 1)⁻¹ < f y} := by
      intro k l hkl y hy
      refine lt_of_le_of_lt (add_le_add_right (ENNReal.inv_le_inv.mpr ?_) t) hy
      exact add_le_add_left (Nat.cast_le.mpr hkl) 1
    have hU : {y | t < f y} = ⋃ k : ℕ, {y | t + ((k : ℝ≥0∞) + 1)⁻¹ < f y} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hy).ne'
        refine ⟨k, ?_⟩
        calc t + ((k : ℝ≥0∞) + 1)⁻¹ ≤ t + (k : ℝ≥0∞)⁻¹ :=
              add_le_add_right (ENNReal.inv_le_inv.mpr le_self_add) t
          _ < t + (f y - t) := ENNReal.add_lt_add_left ht hk
          _ = f y := add_tsub_cancel_of_le hy.le
      · rintro ⟨k, hk⟩
        exact lt_of_le_of_lt le_self_add hk
    rw [hU, hmono.measure_iUnion, lt_iSup_iff] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨t + ((k : ℝ≥0∞) + 1)⁻¹, hk, ENNReal.lt_add_right ht (by simp)⟩

/-- The set `{f* > t}` consists of the points `x` whose ball of radius `|x|` has less measure
than `{f > t}`. -/
theorem setOf_lt_symmDecr (μ : Measure E) (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < symmDecr μ f x} = {x | μ (ball 0 ‖x‖) < μ {y | t < f y}} :=
  Set.ext fun _ ↦ lt_symmDecr_iff

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The rearrangement has the distribution of `f`**: `μ {f* > t} = μ {f > t}` for every
level `t`, for a Haar measure on a nontrivial finite-dimensional real normed space. No
measurability of `f` is needed. -/
theorem measure_lt_symmDecr (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    μ {x | t < symmDecr μ f x} = μ {y | t < f y} := by
  rw [setOf_lt_symmDecr]
  set m : ℝ≥0∞ := μ {y | t < f y} with hm
  have hc0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hctop : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  rcases eq_or_ne m ∞ with hmt | hmt
  · -- the whole space
    have huniv : {x : E | μ (ball 0 ‖x‖) < m} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true, hmt]
      exact measure_ball_lt_top
    rw [huniv, hmt]
    exact measure_univ_of_isAddLeftInvariant μ
  · -- the open ball of measure `m`
    have hc' : 0 < (μ (ball (0 : E) 1)).toReal := ENNReal.toReal_pos hc0 hctop
    have hq : 0 ≤ m.toReal / (μ (ball (0 : E) 1)).toReal := by positivity
    set ρ : ℝ := (m.toReal / (μ (ball (0 : E) 1)).toReal) ^ ((finrank ℝ E : ℝ)⁻¹) with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq _
    have hρn : ρ ^ finrank ℝ E = m.toReal / (μ (ball (0 : E) 1)).toReal := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    have hball : {x : E | μ (ball 0 ‖x‖) < m} = ball (0 : E) ρ := by
      ext x
      rw [mem_ofPred_eq, mem_ball_zero_iff, ← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne hmt,
        Measure.addHaar_ball μ 0 (norm_nonneg x), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg x) _), ← lt_div_iff₀ hc', ← hρn]
      exact pow_lt_pow_iff_left₀ (norm_nonneg x) hρ0 hn
    rw [hball, Measure.addHaar_ball μ 0 hρ0, hρn, ENNReal.ofReal_div_of_pos hc',
      ENNReal.ofReal_toReal hmt, ENNReal.ofReal_toReal hctop, ENNReal.div_mul_cancel hc0 hctop]

/-- The rearrangement is measurable: its sets `{f* > t}` are open balls or the whole space. -/
theorem measurable_symmDecr (f : E → ℝ≥0∞) : Measurable (symmDecr μ f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have hset : symmDecr μ f ⁻¹' Ioi t = {x | μ (ball 0 ‖x‖) < μ {y | t < f y}} :=
    setOf_lt_symmDecr μ f t
  have hmeas : Measurable fun x : E ↦ μ (ball 0 ‖x‖) := by
    have e : (fun x : E ↦ μ (ball 0 ‖x‖)) =
        fun x ↦ ENNReal.ofReal (‖x‖ ^ finrank ℝ E) * μ (ball 0 1) :=
      funext fun x ↦ Measure.addHaar_ball μ 0 (norm_nonneg x)
    rw [e]
    exact (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).mul_const _
  rw [hset]
  exact measurableSet_lt hmeas measurable_const

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem symmDecr_congr_ae {u v : E → ℝ≥0∞} (h : u =ᵐ[μ] v) : symmDecr μ u = symmDecr μ v := by
  ext x
  apply eq_of_forall_lt_iff
  intro t
  rw [lt_symmDecr_iff, lt_symmDecr_iff]
  have hvol : μ {y | t < u y} = μ {y | t < v y} := by
    apply measure_congr
    filter_upwards [h] with y hy
    change (t < u y) = (t < v y)
    rw [hy]
  rw [hvol]


/-- **The rearrangement preserves the integral of the `p`-th power**, `p > 0`. -/
theorem lintegral_symmDecr_rpow {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, symmDecr μ f x ^ p ∂μ = ∫⁻ x, f x ^ p ∂μ :=
  lintegral_rpow_eq_of_measure_lt_eq (measurable_symmDecr μ f).aemeasurable hf
    (measure_lt_symmDecr μ f) hp

/-- **The rearrangement preserves the `L^p` norm**, `p < ∞`. -/
theorem eLpNorm_symmDecr {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm (symmDecr μ f) p μ = eLpNorm f p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  simp only [enorm_eq_self]
  rw [lintegral_symmDecr_rpow μ hf (ENNReal.toReal_pos hp0 hp)]
end SymmDecr
end PDE.Analysis.Rearrangement
namespace HlsScout

variable {α : Type*} [MeasurableSpace α]

/-- **Two-function layer cake.** The integral of the product of two nonnegative functions is the
double integral of the measures of the intersections of their strict superlevel sets:

`∫⁻ x, f x * g x ∂m = ∫⁻ t > 0, ∫⁻ s > 0, m ({ofReal t < f} ∩ {ofReal s < g})`.

The formula allows infinite values and requires no finiteness or σ-finiteness assumption on the
measure. -/
theorem lintegral_mul_eq_lintegral_lintegral_measure_inter (m : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    ∫⁻ x, f x * g x ∂m =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x}) := by
  let F := hf.mk f
  let G := hg.mk g
  have hF : Measurable F := hf.measurable_mk
  have hG : Measurable G := hg.measurable_mk
  have hfg : (fun x => f x * g x) =ᵐ[m] fun x => F x * G x :=
    hf.ae_eq_mk.fun_mul hg.ae_eq_mk
  have hlevels (s t : ℝ) :
      m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x}) =
        m ({x | ENNReal.ofReal t < F x} ∩ {x | ENNReal.ofReal s < G x}) := by
    apply measure_congr
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
    change (ENNReal.ofReal t < f x ∧ ENNReal.ofReal s < g x) =
      (ENNReal.ofReal t < F x ∧ ENNReal.ofReal s < G x)
    rw [hfx, hgx]
  have hR :
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < f x} ∩ {x | ENNReal.ofReal s < g x})) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        m ({x | ENNReal.ofReal t < F x} ∩ {x | ENNReal.ofReal s < G x}) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ => hlevels s t
  rw [lintegral_congr_ae hfg]
  rw [hR]
  have hdensity : (∫⁻ x, F x * G x ∂m) = ∫⁻ x, G x ∂m.withDensity F := by
    symm
    simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul m hF hG
  rw [hdensity]
  have hlayer (ν : Measure α) {u : α → ℝ≥0∞} (hu : AEMeasurable u ν) :
      ∫⁻ x, u x ∂ν = ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < u x} := by
    rw [lintegral_eq_lintegral_measure_ofReal_le ν hu]
    exact lintegral_congr_ae (ae_measure_le_eq_measure_lt ν u)
  rw [hlayer (m.withDensity F) hG.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have hGs : MeasurableSet {x | ENNReal.ofReal s < G x} :=
    measurableSet_lt measurable_const hG
  rw [withDensity_apply _ hGs, hlayer (m.restrict {x | ENNReal.ofReal s < G x})
    hF.aemeasurable.restrict]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hF), inter_comm]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
open PDE.Analysis.Rearrangement
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem setOf_lt_symmDecr_subset {f g : E → ℝ≥0∞} {s t : ℝ≥0∞}
    (h : μ {x | s < f x} ≤ μ {x | t < g x}) :
    {x | s < symmDecr μ f x} ⊆ {x | t < symmDecr μ g x} := by
  intro x hx
  exact lt_symmDecr_iff.mpr ((lt_symmDecr_iff.mp hx).trans_le h)
theorem addHaar_inter_setOf_lt_symmDecr (f g : E → ℝ≥0∞) (s t : ℝ≥0∞) :
    μ ({x | s < symmDecr μ f x} ∩
        {x | t < symmDecr μ g x}) =
      min (μ {x | s < f x}) (μ {x | t < g x}) := by
  rcases le_total (μ {x | s < f x}) (μ {x | t < g x}) with h | h
  · rw [inter_eq_left.2 (setOf_lt_symmDecr_subset μ h),
      measure_lt_symmDecr, min_eq_left h]
  · rw [inter_eq_right.2 (setOf_lt_symmDecr_subset μ h),
      measure_lt_symmDecr, min_eq_right h]
private theorem lintegral_mul_le_lintegral_symmDecr_mul_of_measurable
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ≤
      ∫⁻ x, symmDecr μ f x * symmDecr μ g x ∂μ := by
  rw [lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf.aemeasurable hg.aemeasurable,
    lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (measurable_symmDecr μ f).aemeasurable
      (measurable_symmDecr μ g).aemeasurable]
  refine lintegral_mono fun t => lintegral_mono fun s => ?_
  let A : Set E := {x | ENNReal.ofReal s < f x}
  let B : Set E := {x | ENNReal.ofReal t < g x}
  let A' : Set E := {x | ENNReal.ofReal s < symmDecr μ f x}
  let B' : Set E := {x | ENNReal.ofReal t < symmDecr μ g x}
  calc
    μ (A ∩ B) ≤ min (μ A) (μ B) :=
      le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)
    _ = μ (A' ∩ B') := by
      simp only [A, B, A', B', addHaar_inter_setOf_lt_symmDecr]

/-- **Hardy--Littlewood rearrangement inequality.** For two nonnegative a.e.-measurable
functions on a finite-dimensional real normed space, Schwarz rearrangement can only increase the
integral of their product. The statement includes infinite integrals in positive dimension. -/
theorem lintegral_mul_le_lintegral_symmDecr_mul {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ≤
      ∫⁻ x, symmDecr μ f x * symmDecr μ g x ∂μ := by
  let F := hf.mk f
  let G := hg.mk g
  calc
    (∫⁻ x, f x * g x ∂μ) = ∫⁻ x, F x * G x ∂μ :=
      lintegral_congr_ae (hf.ae_eq_mk.fun_mul hg.ae_eq_mk)
    _ ≤ ∫⁻ x, symmDecr μ F x * symmDecr μ G x ∂μ :=
      lintegral_mul_le_lintegral_symmDecr_mul_of_measurable μ
        hf.measurable_mk hg.measurable_mk
    _ = ∫⁻ x, symmDecr μ f x * symmDecr μ g x ∂μ := by
      rw [symmDecr_congr_ae μ hf.ae_eq_mk.symm,
        symmDecr_congr_ae μ hg.ae_eq_mk.symm]

end HlsScout

end
/-!
# One-Dimensional Riesz Rearrangement Inequality

Unconditional proof under standard Lean axioms of the 1D Riesz rearrangement inequality on `(ℝ,
volume)` via center
contraction (Lieb–Loss §3.7; Brascamp–Lieb–Luttinger) and layer cake:

1. **Single-interval monotonicity**: For `r, s, ρ ≥ 0`, the triple convolution of `(z - r, z + r)`,
   `(-s, s)`, and `(-ρ, ρ)` is even in `z` and antitone in `|z|`.
2. **Finite disjoint open-interval unions**: Scaling centers toward `0` by the largest adjacent
   collision factor `t ∈ (0, 1)` preserves disjointness and measure while increasing the triple
   integral and merging an adjacent pair, closing by strong induction.
3. **Null-measurable sets & functions**: Outer regularity, rational exhaustion, `L¹` continuity,
   and three-function layer cake yield `MeasureTheory.lintegral_indicator_riesz_1d` and
   `MeasureTheory.lintegral_riesz_1d`, together with strict-inequality and equality witnesses.

## Main declarations

* `MeasureTheory.setOf_lt_schwarzRearrangement_real`, `MeasureTheory.lintegral_indicator_riesz_1d`,
  `MeasureTheory.lintegral_riesz_1d`, `MeasureTheory.exists_lintegral_indicator_riesz_1d_strict`,
  `MeasureTheory.exists_pos_lintegral_indicator_riesz_1d_eq`,
  `MeasureTheory.exists_lintegral_riesz_1d_strict`.
-/

noncomputable section

open Set Metric Filter Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-! ### Triple Convolution Functional and Single-Interval Monotonicity -/

private abbrev rieszTriple (A B C : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y

private lemma rieszTriple_congr_ae {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) (hC : C₁ =ᵐ[volume] C₂) :
    rieszTriple A₁ B₁ C₁ = rieszTriple A₂ B₂ C₂ := by
  have hind : ∀ {S₁ S₂ : Set ℝ}, S₁ =ᵐ[volume] S₂ →
      S₁.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] S₂.indicator 1 := fun {S₁ S₂} hS ↦
    hS.mono fun z hz ↦ by
      change (z ∈ S₁) = (z ∈ S₂) at hz
      simp only [Set.indicator]
      split_ifs <;> first | rfl | tauto
  refine lintegral_congr_ae ?_; filter_upwards [hind hA] with x hAx
  refine lintegral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
    x).quasiMeasurePreserving.ae_eq_comp (hind hB), hind hC] with y hyB hyC
  simp only [Function.comp_apply] at hyB; rw [hAx, hyB, hyC]

private lemma rieszTriple_eq_setLIntegral (A B C : Set ℝ) (hA : MeasurableSet A) :
    rieszTriple A B C = ∫⁻ x in A, ∫⁻ y : ℝ, B.indicator 1 (x - y) * C.indicator 1 y := by
  rw [← lintegral_indicator hA]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma rieszTriple_mono {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    rieszTriple A₁ B₁ C₁ ≤ rieszTriple A₂ B₂ C₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦
    mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x)
      (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) (x - y)))
      (Set.indicator_le_indicator_of_subset hC (fun _ ↦ zero_le) y)

private lemma rieszTriple_symm_swap {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple A B C = rieszTriple C (Neg.neg ⁻¹' B) A := by
  have hm : Measurable fun p : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
      B.indicator 1 (p.1 - p.2) * C.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hC).comp measurable_snd)
  rw [rieszTriple, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [show B.indicator (1 : ℝ → ℝ≥0∞) (x - y) = (Neg.neg ⁻¹' B).indicator 1 (y - x) by
    rw [← neg_sub y x]; rfl]; ring

private lemma rieszTriple_symm_mid {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple A B C = rieszTriple B A (Neg.neg ⁻¹' C) := by
  have hsh : rieszTriple A B C = ∫⁻ x : ℝ, ∫⁻ u : ℝ, B.indicator (1 : ℝ → ℝ≥0∞) u *
      A.indicator 1 x * (Neg.neg ⁻¹' C).indicator 1 (u - x) := by
    refine lintegral_congr fun x ↦ ?_; rw [← lintegral_sub_left_eq_self _ x]
    refine lintegral_congr fun u ↦ ?_
    rw [sub_sub_cancel, show C.indicator (1 : ℝ → ℝ≥0∞) (x - u) =
      (Neg.neg ⁻¹' C).indicator 1 (u - x) by rw [← neg_sub u x]; rfl]; ring
  have hm : Measurable fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) p.2 *
      A.indicator 1 p.1 * (Neg.neg ⁻¹' C).indicator 1 (p.2 - p.1) :=
    (((measurable_const.indicator hB).comp measurable_snd).mul
      ((measurable_const.indicator hA).comp measurable_fst)).mul
      ((measurable_const.indicator (measurable_neg hC)).comp (measurable_snd.sub measurable_fst))
  rw [hsh, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u ↦ ?_; rw [← lintegral_sub_left_eq_self _ u]
  exact lintegral_congr fun y ↦ by rw [sub_sub_cancel]

private lemma rieszTriple_univ_right {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rieszTriple A B univ = volume A * volume B := by
  rw [rieszTriple_eq_setLIntegral _ _ _ hA]
  simp_rw [Set.indicator_univ, Pi.one_apply, mul_one,
    lintegral_sub_left_eq_self (B.indicator (1 : ℝ → ℝ≥0∞)), lintegral_indicator_one hB,
    setLIntegral_const, mul_comm]

private lemma rieszTriple_univ_left {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    rieszTriple univ B C = volume B * volume C := by
  rw [rieszTriple_symm_swap MeasurableSet.univ hB hC, rieszTriple_univ_right hC (measurable_neg hB),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hB.nullMeasurableSet,
    mul_comm]

private lemma rieszTriple_univ_mid {A C : Set ℝ} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    rieszTriple A univ C = volume A * volume C := by
  rw [rieszTriple_symm_mid hA MeasurableSet.univ hC, rieszTriple_univ_left hA (measurable_neg hC),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hC.nullMeasurableSet]

private lemma inner_Ioo_conv (s ρ x : ℝ) :
    (∫⁻ y : ℝ, (Ioo (-s) s).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (Ioo (-ρ) ρ).indicator 1 y) =
      ENNReal.ofReal (min (min (2 * s) (2 * ρ)) (s + ρ - |x|)) := by
  have hfun : (fun y : ℝ ↦ (Ioo (-s) s).indicator (1 : ℝ → ℝ≥0∞) (x - y) *
        (Ioo (-ρ) ρ).indicator 1 y) = (Ioo (x - s) (x + s) ∩ Ioo (-ρ) ρ).indicator 1 := by
    ext y
    have hm : (-s < x - y ∧ x - y < s) ↔ (x - s < y ∧ y < x + s) :=
      ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [Set.indicator, Pi.one_apply, mem_inter_iff, mem_Ioo, hm]; split_ifs <;> simp_all
  rw [hfun, lintegral_indicator_one (measurableSet_Ioo.inter measurableSet_Ioo),
    Ioo_inter_Ioo, Real.volume_Ioo]
  congr 1; change min (x + s) ρ - max (x - s) (-ρ) = min (min (2 * s) (2 * ρ)) (s + ρ - |x|)
  rw [sub_eq_add_neg, ← min_neg_neg, min_add, add_min, add_min, neg_neg,
    show x + s + -(x - s) = 2 * s by ring, show ρ + ρ = 2 * ρ by ring,
    show ρ + -(x - s) = s + ρ + -x by ring, show x + s + ρ = s + ρ + x by ring,
    show min (min (2 * s) (s + ρ + x)) (min (s + ρ + -x) (2 * ρ)) =
      min (min (2 * s) (2 * ρ)) (min (s + ρ + -x) (s + ρ + x)) by ac_rfl,
    ← add_min, show min (-x) x = -|x| by rw [abs_eq_max_neg, ← min_neg_neg, neg_neg, min_comm],
    ← sub_eq_add_neg]

private lemma Ioo_ae_eq_union_Ioo {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] (Ioo a m ∪ Ioo m b : Set ℝ) :=
  MeasureTheory.ae_eq_set.2 ⟨measure_mono_null (t := {m}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦ by
    simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
    exact le_antisymm (hnot.2.resolve_right (not_le.2 h2)) (hnot.1.resolve_left (not_le.2 h1)))
    (measure_singleton _), by
    rw [Set.sdiff_eq_empty.2 (union_subset (Ioo_subset_Ioo_right hmb) (Ioo_subset_Ioo_left ham)),
      measure_empty]⟩

private lemma rieszTriple_Ioo_center_scale_le {c₁ c₂ c₃ r₁ r₂ r₃ t : ℝ}
    (hr₁ : 0 ≤ r₁) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rieszTriple (Ioo (c₁ - r₁) (c₁ + r₁)) (Ioo (c₂ - r₂) (c₂ + r₂))
        (Ioo (c₃ - r₃) (c₃ + r₃)) ≤
      rieszTriple (Ioo (t * c₁ - r₁) (t * c₁ + r₁))
        (Ioo (t * c₂ - r₂) (t * c₂ + r₂)) (Ioo (t * c₃ - r₃) (t * c₃ + r₃)) := by
  have hIoo : ∀ u d a b : ℝ, u + d ∈ Ioo a b ↔ u ∈ Ioo (a - d) (b - d) := fun _ _ _ _ ↦ by
    simp only [mem_Ioo]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
  have hshift : ∀ a₁ a₂ a₃ : ℝ,
      rieszTriple (Ioo (a₁ - r₁) (a₁ + r₁)) (Ioo (a₂ - r₂) (a₂ + r₂)) (Ioo (a₃ - r₃) (a₃ + r₃)) =
        rieszTriple (Ioo ((a₁ - a₂ - a₃) - r₁) ((a₁ - a₂ - a₃) + r₁))
          (Ioo (-r₂) r₂) (Ioo (-r₃) r₃) := fun a₁ a₂ a₃ ↦ by
    rw [rieszTriple, ← lintegral_add_right_eq_self _ (a₂ + a₃)]
    refine lintegral_congr fun x ↦ ?_; rw [← lintegral_add_right_eq_self _ a₃]
    refine lintegral_congr fun y ↦ ?_
    have h2 : x + (a₂ + a₃) - (y + a₃) ∈ Ioo (a₂ - r₂) (a₂ + r₂) ↔ x - y ∈ Ioo (-r₂) r₂ := by
      rw [show x + (a₂ + a₃) - (y + a₃) = (x - y) + a₂ by ring, hIoo]; ring_nf
    simp only [Set.indicator, Pi.one_apply, hIoo, h2]; ring_nf
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (min (min (2 * r₂) (2 * r₃)) (r₂ + r₃ - |x|))
  have hcmp : ∀ a b L : ℝ, a ≤ b → 0 ≤ a + b →
      ∫⁻ x in Ioo b (b + L), g x ≤ ∫⁻ x in Ioo a (a + L), g x := fun a b L hab hsum ↦ by
    have htr : ∀ c : ℝ, ∫⁻ x in Ioo c (c + L), g x = ∫⁻ u in Ioo 0 L, g (c + u) := fun c ↦ by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_add_left_eq_self (fun x ↦ (Ioo c (c + L)).indicator g x) c]
      exact lintegral_congr fun u ↦ by
        simp only [Set.indicator, add_comm c u, hIoo u c, sub_self, add_sub_cancel_left]
    rw [htr, htr]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (sub_le_sub_left ?_ _))
    rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ b + u), abs_le]
    exact ⟨by linarith [hu.1], by linarith⟩
  have heq_abs : ∀ z : ℝ, ∫⁻ x in Ioo (z - r₁) (z + r₁), g x =
      ∫⁻ x in Ioo (|z| - r₁) (|z| + r₁), g x := fun z ↦ by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_neg_eq_self]
      exact lintegral_congr fun x ↦ by
        have hm : -x ∈ Ioo (z - r₁) (z + r₁) ↔ x ∈ Ioo (-z - r₁) (-z + r₁) := by
          simp only [mem_Ioo]; constructor <;> intro ⟨u, v⟩ <;> constructor <;> linarith
        simp only [Set.indicator, g, hm, abs_neg]
  rw [hshift c₁ c₂ c₃, hshift (t * c₁) (t * c₂) (t * c₃),
    rieszTriple_eq_setLIntegral _ _ _ measurableSet_Ioo,
    rieszTriple_eq_setLIntegral _ _ _ measurableSet_Ioo]
  simp_rw [inner_Ioo_conv]; change (∫⁻ x in Ioo _ _, g x) ≤ ∫⁻ x in Ioo _ _, g x
  rw [heq_abs (c₁ - c₂ - c₃), heq_abs (t * c₁ - t * c₂ - t * c₃)]
  set z₁ := |t * c₁ - t * c₂ - t * c₃|; set z₂ := |c₁ - c₂ - c₃|
  have hz₁ : 0 ≤ z₁ := abs_nonneg _
  have hz : z₁ ≤ z₂ := by
    rw [show z₁ = t * z₂ by
      simp only [z₁, z₂, show t * c₁ - t * c₂ - t * c₃ = t * (c₁ - c₂ - c₃) by ring,
        abs_mul, abs_of_nonneg ht0]]
    exact mul_le_of_le_one_left (abs_nonneg _) ht1
  have hd : ∀ {u v w : ℝ}, Disjoint (Ioo u v) (Ioo v w) := fun {_ _ _} ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  rcases le_or_gt (z₂ - r₁) (z₁ + r₁) with hlap | hdisj
  · rw [setLIntegral_congr (Ioo_ae_eq_union_Ioo (by linarith) hlap),
      lintegral_union measurableSet_Ioo hd,
      setLIntegral_congr (Ioo_ae_eq_union_Ioo hlap (by linarith)),
      lintegral_union measurableSet_Ioo hd, add_comm (∫⁻ x in Ioo (z₂ - r₁) (z₁ + r₁), g x)]
    exact add_le_add_left (by
      simpa [add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using
        hcmp (z₁ - r₁) (z₁ + r₁) (z₂ - z₁) (by linarith) (by linarith)) _
  · simpa [two_mul, add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using
      hcmp (z₁ - r₁) (z₂ - r₁) (2 * r₁) (by linarith) (by linarith)

/-! ### Finite Disjoint Unions of Open Intervals and Center Contraction -/

private def unionIoo : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: L => Ioo p.1 p.2 ∪ unionIoo L

private lemma measurableSet_unionIoo (L : List (ℝ × ℝ)) : MeasurableSet (unionIoo L) := by
  induction L with | nil => exact .empty | cons _ _ ih => exact measurableSet_Ioo.union ih

private def IsDisjIoo (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (fun p q ↦ p.2 ≤ q.1)

private def IsStrictDisjIoo (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (fun p q ↦ p.2 < q.1)

private lemma IsDisjIoo.disjoint_head {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : IsDisjIoo (p :: L)) : Disjoint (Ioo p.1 p.2) (unionIoo L) := by
  have hmem : ∀ {M : List (ℝ × ℝ)} {x : ℝ}, x ∈ unionIoo M → ∃ q ∈ M, x ∈ Ioo q.1 q.2 := by
    intro M x; induction M with
    | nil => exact False.elim
    | cons q M ih => rintro (hx | hx); · exact ⟨q, List.mem_cons_self, hx⟩
                     · obtain ⟨r, hr, hxr⟩ := ih hx; exact ⟨r, List.mem_cons_of_mem _ hr, hxr⟩
  exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ by
    obtain ⟨q, hq, hxq⟩ := hmem hx2
    exact (hx1.2.trans_le (((List.pairwise_cons.1 h.2).1 q hq).trans hxq.1.le)).false

private lemma volume_unionIoo {L : List (ℝ × ℝ)} (h : IsDisjIoo L) :
    volume (unionIoo L) = (L.map fun p ↦ ENNReal.ofReal (p.2 - p.1)).sum := by
  induction L with
  | nil => simp [unionIoo]
  | cons p L ih =>
    rw [unionIoo, measure_union h.disjoint_head (measurableSet_unionIoo L), Real.volume_Ioo,
      ih ⟨fun q hq ↦ h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 h.2).2⟩,
      List.map_cons, List.sum_cons]

private lemma rieszTriple_union_left {A₁ A₂ B C : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂) :
    rieszTriple (A₁ ∪ A₂) B C = rieszTriple A₁ B C + rieszTriple A₂ B C := by
  rw [rieszTriple_eq_setLIntegral _ _ _ (hA₁.union hA₂), rieszTriple_eq_setLIntegral _ _ _ hA₁,
    rieszTriple_eq_setLIntegral _ _ _ hA₂, lintegral_union hA₂ hdisj]

private lemma rieszTriple_union_mid {A B₁ B₂ C : Set ℝ}
    (hA : MeasurableSet A) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hC : MeasurableSet C) (hdisj : Disjoint B₁ B₂) :
    rieszTriple A (B₁ ∪ B₂) C = rieszTriple A B₁ C + rieszTriple A B₂ C := by
  rw [rieszTriple_symm_mid hA (hB₁.union hB₂) hC, rieszTriple_union_left hB₁ hB₂ hdisj,
    ← rieszTriple_symm_mid hA hB₁ hC, ← rieszTriple_symm_mid hA hB₂ hC]

private lemma rieszTriple_union_right {A B C₁ C₂ : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC₁ : MeasurableSet C₁)
    (hC₂ : MeasurableSet C₂) (hdisj : Disjoint C₁ C₂) :
    rieszTriple A B (C₁ ∪ C₂) = rieszTriple A B C₁ + rieszTriple A B C₂ := by
  rw [rieszTriple_symm_swap hA hB (hC₁.union hC₂), rieszTriple_union_left hC₁ hC₂ hdisj,
    ← rieszTriple_symm_swap hA hB hC₁, ← rieszTriple_symm_swap hA hB hC₂]

private def scaleIoo (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (t * ((p.1 + p.2) / 2) - (p.2 - p.1) / 2, t * ((p.1 + p.2) / 2) + (p.2 - p.1) / 2)

private lemma rieszTriple_unionIoo_scale_le {LA LB LC : List (ℝ × ℝ)} {t : ℝ}
    (hA : IsDisjIoo LA) (hB : IsDisjIoo LB) (hC : IsDisjIoo LC)
    (hAs : IsDisjIoo (LA.map (scaleIoo t))) (hBs : IsDisjIoo (LB.map (scaleIoo t)))
    (hCs : IsDisjIoo (LC.map (scaleIoo t))) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rieszTriple (unionIoo LA) (unionIoo LB) (unionIoo LC) ≤
      rieszTriple (unionIoo (LA.map (scaleIoo t)))
        (unionIoo (LB.map (scaleIoo t))) (unionIoo (LC.map (scaleIoo t))) := by
  have tail : ∀ {p : ℝ × ℝ} {L : List (ℝ × ℝ)}, IsDisjIoo (p :: L) → IsDisjIoo L := fun h ↦
    ⟨fun q hq ↦ h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 h.2).2⟩
  have hcr : ∀ u : ℝ × ℝ, Ioo u.1 u.2 =
      Ioo ((u.1 + u.2) / 2 - (u.2 - u.1) / 2) ((u.1 + u.2) / 2 + (u.2 - u.1) / 2) :=
    fun _ ↦ by ring_nf
  induction LA with
  | nil => simp [unionIoo, rieszTriple]
  | cons p LA ihA =>
    rw [List.map_cons, unionIoo, unionIoo,
      rieszTriple_union_left measurableSet_Ioo (measurableSet_unionIoo LA) hA.disjoint_head,
      rieszTriple_union_left measurableSet_Ioo (measurableSet_unionIoo _) hAs.disjoint_head]
    refine add_le_add ?_ (ihA (tail hA) (tail hAs)); clear ihA
    induction LB with
    | nil => simp [unionIoo, rieszTriple]
    | cons q LB ihB =>
      rw [List.map_cons, unionIoo, unionIoo,
        rieszTriple_union_mid measurableSet_Ioo measurableSet_Ioo (measurableSet_unionIoo LB)
          (measurableSet_unionIoo LC) hB.disjoint_head,
        rieszTriple_union_mid measurableSet_Ioo measurableSet_Ioo (measurableSet_unionIoo _)
          (measurableSet_unionIoo _) hBs.disjoint_head]
      refine add_le_add ?_ (ihB (tail hB) (tail hBs)); clear ihB
      induction LC with
      | nil => simp [unionIoo, rieszTriple]
      | cons r LC ihC =>
        rw [List.map_cons, unionIoo, unionIoo,
          rieszTriple_union_right measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
            (measurableSet_unionIoo LC) hC.disjoint_head,
          rieszTriple_union_right measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
            (measurableSet_unionIoo _) hCs.disjoint_head]
        refine add_le_add ?_ (ihC (tail hC) (tail hCs))
        rw [hcr p, hcr q, hcr r]
        exact rieszTriple_Ioo_center_scale_le (by linarith [hA.1 p List.mem_cons_self]) ht0 ht1

private def mergeTouching : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p :: q :: L =>
    if p.2 = q.1 then mergeTouching ((p.1, q.2) :: L) else p :: mergeTouching (q :: L)
termination_by L => L.length

private lemma mergeTouching_spec {L : List (ℝ × ℝ)} (h : IsDisjIoo L) :
    (mergeTouching L).length ≤ L.length ∧ IsStrictDisjIoo (mergeTouching L) ∧
      unionIoo (mergeTouching L) =ᵐ[volume] unionIoo L ∧
      ∀ c : ℝ, (∀ q ∈ L, c < q.1) → ∀ r ∈ mergeTouching L, c < r.1 := by
  match L with
  | [] => simp [mergeTouching, IsStrictDisjIoo]; exact EventuallyEq.rfl
  | [p] =>
    exact ⟨by simp [mergeTouching], ⟨by simpa [mergeTouching] using h.1, by simp [mergeTouching]⟩,
      by simp [mergeTouching]; exact EventuallyEq.rfl, fun _ hc ↦ by simpa [mergeTouching] using hc⟩
  | p :: q :: L =>
    have hp := h.1 p List.mem_cons_self; have hp_le := (List.pairwise_cons.1 h.2).1
    have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [mergeTouching]; split_ifs with heq
    · have hm : IsDisjIoo ((p.1, q.2) :: L) :=
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim
            (· ▸ hp.trans ((hp_le q List.mem_cons_self).trans_lt hq))
            (fun hr' ↦ h.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr'))),
          List.pairwise_cons.2 (List.pairwise_cons.1 (List.pairwise_cons.1 h.2).2)⟩
      obtain ⟨hlen, hs, hae, hgt⟩ := mergeTouching_spec hm
      refine ⟨hlen.trans (by simp), hs, hae.trans ?_, fun c hc ↦
        hgt c fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc p List.mem_cons_self)
          (fun hr' ↦ hc r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')))⟩
      simp only [unionIoo]; rw [← union_assoc]
      exact EventuallyEq.union
        (heq ▸ Ioo_ae_eq_union_Ioo hp.le (heq ▸ hq.le)) EventuallyEq.rfl
    · have htail : IsDisjIoo (q :: L) :=
        ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩
      obtain ⟨hlen, hrec, hae, hgt⟩ := mergeTouching_spec htail
      have hq_le := (List.pairwise_cons.1 htail.2).1
      have hp_lt : ∀ s ∈ q :: L, p.2 < s.1 := fun s hs ↦ (List.mem_cons.1 hs).elim
        (· ▸ lt_of_le_of_ne (hp_le q List.mem_cons_self) heq)
        (fun hs' ↦ (hp_le q List.mem_cons_self).trans_lt (hq.trans_le (hq_le s hs')))
      exact ⟨Nat.add_le_add_right hlen 1,
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hp) (hrec.1 r),
          List.pairwise_cons.2 ⟨hgt p.2 hp_lt, hrec.2⟩⟩,
        EventuallyEq.union EventuallyEq.rfl hae,
        fun c hc r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc p List.mem_cons_self)
          (hgt c (fun s hs ↦ hc s (List.mem_cons_of_mem _ hs)) r)⟩
termination_by L.length

private def collisionTimes : List (ℝ × ℝ) → List ℝ
  | [] | [_] => []
  | p :: q :: L =>
    ((p.2 - p.1) + (q.2 - q.1)) / ((q.1 + q.2) - (p.1 + p.2)) :: collisionTimes (q :: L)

private lemma collisionTimes_mem_Ioo {L : List (ℝ × ℝ)} (h : IsStrictDisjIoo L)
    {t : ℝ} (ht : t ∈ collisionTimes L) : 0 < t ∧ t < 1 := by
  match L with
  | [] | [_] => cases ht
  | p :: q :: L =>
    rcases List.mem_cons.1 ht with rfl | ht
    · have hp := h.1 p List.mem_cons_self
      have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpq := (List.pairwise_cons.1 h.2).1 q List.mem_cons_self
      have hnum : 0 < (p.2 - p.1) + (q.2 - q.1) := by linarith
      have hden : (p.2 - p.1) + (q.2 - q.1) < (q.1 + q.2) - (p.1 + p.2) := by linarith
      exact ⟨div_pos hnum (hnum.trans hden), (div_lt_one (hnum.trans hden)).2 hden⟩
    · exact collisionTimes_mem_Ioo
        ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩ ht

private lemma scaleIoo_spec {L : List (ℝ × ℝ)} (h : IsStrictDisjIoo L) {t : ℝ}
    (ht : ∀ s ∈ collisionTimes L, s ≤ t) :
    IsDisjIoo (L.map (scaleIoo t)) ∧
      (t ∈ collisionTimes L → (mergeTouching (L.map (scaleIoo t))).length < L.length) := by
  match L with
  | [] => exact ⟨⟨by simp, List.Pairwise.nil⟩, by simp [collisionTimes]⟩
  | [p] =>
    exact ⟨⟨fun r hr ↦ by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
      rw [hr]; simp only [scaleIoo]; linarith [h.1 p List.mem_cons_self],
      List.pairwise_singleton _ _⟩, by simp [collisionTimes]⟩
  | p :: q :: L =>
    have htail : IsStrictDisjIoo (q :: L) :=
      ⟨fun r hr ↦ h.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.1 h.2).2⟩
    obtain ⟨hrec, hlt⟩ := scaleIoo_spec htail fun s hs ↦ ht s (by simp [collisionTimes, hs])
    have hp := h.1 p List.mem_cons_self
    have hq := h.1 q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpq := (List.pairwise_cons.1 h.2).1 q List.mem_cons_self
    have hmul : (p.2 - p.1) + (q.2 - q.1) ≤ t * ((q.1 + q.2) - (p.1 + p.2)) :=
      (div_le_iff₀ (by linarith)).1 (ht _ (by simp [collisionTimes]))
    have hstep : (scaleIoo t p).2 ≤ (scaleIoo t q).1 := by simp only [scaleIoo]; linarith
    have hps : (scaleIoo t p).1 < (scaleIoo t p).2 := by simp only [scaleIoo]; linarith
    have hqs : (scaleIoo t q).1 < (scaleIoo t q).2 := by simp only [scaleIoo]; linarith
    have hdisj : IsDisjIoo ((p :: q :: L).map (scaleIoo t)) := by
      simp only [List.map_cons] at hrec ⊢
      exact ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hps) (hrec.1 r),
        List.pairwise_cons.2 ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hstep) fun hr' ↦
          hstep.trans (hqs.le.trans ((List.pairwise_cons.1 hrec.2).1 r hr')), hrec.2⟩⟩
    refine ⟨hdisj, fun hmem ↦ ?_⟩
    simp only [List.map_cons, mergeTouching]; split_ifs with heq
    · have hm : IsDisjIoo (((scaleIoo t p).1, (scaleIoo t q).2) :: L.map (scaleIoo t)) :=
        ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ by linarith)
            (fun hr' ↦ hrec.1 r (List.mem_cons_of_mem _ hr')),
          List.pairwise_cons.2 (List.pairwise_cons.1 (List.pairwise_cons.1 hdisj.2).2)⟩
      exact (mergeTouching_spec hm).1.trans_lt (by simp)
    · rcases List.mem_cons.1 hmem with rfl | hmem
      · exfalso; apply heq
        have hden : (q.1 + q.2) - (p.1 + p.2) ≠ 0 := by linarith
        simp only [scaleIoo]; field_simp [hden]; ring
      · exact Nat.add_lt_add_right (hlt hmem) 1

private lemma eball_zero_half_ofReal (r : ℝ) (hr : 0 ≤ r) :
    eball (0 : ℝ) (ENNReal.ofReal r / 2) = Ioo (-(r / 2)) (r / 2) := by
  rw [show ENNReal.ofReal r / 2 = ENNReal.ofReal (r / 2) by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat],
    ENNReal.ofReal_eq_coe_nnreal (by linarith), Metric.eball_coe, Real.ball_eq_Ioo]; simp

private lemma volume_eball_half (r : ℝ≥0∞) : volume (eball (0 : ℝ) (r / 2)) = r := by
  rw [Real.volume_eball, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma rieszTriple_unionIoo_le {LA LB LC : List (ℝ × ℝ)}
    (hA : IsStrictDisjIoo LA) (hB : IsStrictDisjIoo LB) (hC : IsStrictDisjIoo LC) :
    rieszTriple (unionIoo LA) (unionIoo LB) (unionIoo LC) ≤
      rieszTriple (eball (0 : ℝ) (volume (unionIoo LA) / 2))
        (eball (0 : ℝ) (volume (unionIoo LB) / 2))
        (eball (0 : ℝ) (volume (unionIoo LC) / 2)) := by
  induction hlen : LA.length + LB.length + LC.length using Nat.strong_induction_on
      generalizing LA LB LC with
  | h n ih =>
    by_cases hempty : LA = [] ∨ LB = [] ∨ LC = []
    · rcases hempty with rfl | rfl | rfl <;> simp [unionIoo, rieszTriple]
    push Not at hempty; rcases hempty with ⟨hAne, hBne, hCne⟩
    by_cases hsingle : LA.length ≤ 1 ∧ LB.length ≤ 1 ∧ LC.length ≤ 1
    · match LA, LB, LC with
      | [p], [q], [r] =>
        have h1 : ∀ {u : ℝ × ℝ}, u.1 < u.2 →
            eball (0 : ℝ) (volume (unionIoo [u]) / 2) = unionIoo ([u].map (scaleIoo 0)) ∧
              IsDisjIoo ([u].map (scaleIoo 0)) := fun {u} hu ↦
          ⟨by simp only [unionIoo, union_empty, Real.volume_Ioo, List.map_cons, List.map_nil,
                scaleIoo, zero_mul, zero_sub, zero_add]
              exact eball_zero_half_ofReal (u.2 - u.1) (by linarith),
           (scaleIoo_spec ⟨by simpa using hu, List.pairwise_singleton _ _⟩
             (by simp [collisionTimes])).1⟩
        rw [(h1 (hA.1 p List.mem_cons_self)).1, (h1 (hB.1 q List.mem_cons_self)).1,
          (h1 (hC.1 r List.mem_cons_self)).1]
        exact rieszTriple_unionIoo_scale_le ⟨hA.1, hA.2.imp le_of_lt⟩ ⟨hB.1, hB.2.imp le_of_lt⟩
          ⟨hC.1, hC.2.imp le_of_lt⟩ (h1 (hA.1 p List.mem_cons_self)).2
          (h1 (hB.1 q List.mem_cons_self)).2 (h1 (hC.1 r List.mem_cons_self)).2 le_rfl zero_le_one
      | [], _, _ | _, [], _ | _, _, [] => simp_all
      | _ :: _ :: _, _, _ | _, _ :: _ :: _, _ | _, _, _ :: _ :: _ => simp at hsingle
    · set times := collisionTimes LA ++ collisionTimes LB ++ collisionTimes LC
      have hne : times ≠ [] := fun h ↦ by
        have hct : ∀ {L : List (ℝ × ℝ)}, collisionTimes L = [] → L.length ≤ 1 := fun {L} hc ↦ by
          match L with | [] | [_] => simp | _ :: _ :: _ => simp [collisionTimes] at hc
        simp only [times, List.append_eq_nil_iff] at h
        exact hsingle ⟨hct h.1.1, hct h.1.2, hct h.2⟩
      have hneF : times.toFinset.Nonempty := (List.toFinset_nonempty_iff times).2 hne
      set t := times.toFinset.max' hneF
      have ht_mem : t ∈ collisionTimes LA ∨ t ∈ collisionTimes LB ∨ t ∈ collisionTimes LC := by
        have hm : t ∈ times := List.mem_toFinset.1 (Finset.max'_mem _ hneF)
        simpa [times, or_assoc] using hm
      have ht_max : ∀ s ∈ times, s ≤ t := fun s hs ↦ Finset.le_max' _ s (List.mem_toFinset.2 hs)
      have ht_Ioo : 0 < t ∧ t < 1 := ht_mem.elim (collisionTimes_mem_Ioo hA) fun h ↦
        h.elim (collisionTimes_mem_Ioo hB) (collisionTimes_mem_Ioo hC)
      obtain ⟨hAs, hAlt⟩ := scaleIoo_spec hA fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hBs, hBlt⟩ := scaleIoo_spec hB fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hCs, hClt⟩ := scaleIoo_spec hC fun s hs ↦ ht_max s (by simp [times, hs])
      obtain ⟨hAle, hAs', hAae, -⟩ := mergeTouching_spec hAs
      obtain ⟨hBle, hBs', hBae, -⟩ := mergeTouching_spec hBs
      obtain ⟨hCle, hCs', hCae, -⟩ := mergeTouching_spec hCs
      have hlen_lt : (mergeTouching (LA.map (scaleIoo t))).length +
          (mergeTouching (LB.map (scaleIoo t))).length +
          (mergeTouching (LC.map (scaleIoo t))).length < n := by
        rw [List.length_map] at hAle hBle hCle
        rcases ht_mem with h | h | h
        · have := hAlt h; omega
        · have := hBlt h; omega
        · have := hClt h; omega
      have hvol_eq : ∀ {L : List (ℝ × ℝ)}, IsStrictDisjIoo L → IsDisjIoo (L.map (scaleIoo t)) →
          volume (unionIoo (mergeTouching (L.map (scaleIoo t)))) = volume (unionIoo L) :=
        fun hL hLs ↦ by
          rw [measure_congr (mergeTouching_spec hLs).2.2.1, volume_unionIoo hLs,
            volume_unionIoo ⟨hL.1, hL.2.imp le_of_lt⟩, List.map_map]
          congr 1; exact List.map_congr_left fun _ _ ↦ by
            simp only [Function.comp, scaleIoo]; ring_nf
      exact ((rieszTriple_unionIoo_scale_le ⟨hA.1, hA.2.imp le_of_lt⟩ ⟨hB.1, hB.2.imp le_of_lt⟩
          ⟨hC.1, hC.2.imp le_of_lt⟩ hAs hBs hCs ht_Ioo.1.le ht_Ioo.2.le).trans_eq
        (rieszTriple_congr_ae hAae hBae hCae).symm).trans <|
        (ih _ hlen_lt hAs' hBs' hCs' rfl).trans_eq (by
          rw [hvol_eq hA hAs, hvol_eq hB hBs, hvol_eq hC hCs])

/-! ### Approximation of Null-Measurable Sets by Finite Disjoint Unions of Open Intervals -/

private def insertIoo (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a, b)]
  | p :: L =>
    if b < p.1 then (a, b) :: p :: L
    else if p.2 < a then p :: insertIoo a b L
    else insertIoo (min a p.1) (max b p.2) L

private lemma insertIoo_spec {a b : ℝ} (hab : a < b) {L : List (ℝ × ℝ)} (hL : IsStrictDisjIoo L) :
    IsStrictDisjIoo (insertIoo a b L) ∧
      unionIoo (insertIoo a b L) =ᵐ[volume] (Ioo a b ∪ unionIoo L : Set ℝ) ∧
      ∀ c : ℝ, c < a → (∀ q ∈ L, c < q.1) → ∀ r ∈ insertIoo a b L, c < r.1 := by
  induction L generalizing a b with
  | nil =>
    exact ⟨⟨by simpa [insertIoo] using hab, List.pairwise_singleton _ _⟩,
      by simp [insertIoo, unionIoo]; exact EventuallyEq.rfl, fun _ hc _ ↦ by simpa [insertIoo] using hc⟩
  | cons p L ih =>
    have htail : IsStrictDisjIoo L :=
      ⟨fun q hq ↦ hL.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 hL.2).2⟩
    simp only [insertIoo]; split_ifs with h1 h2
    · exact ⟨⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hab) (hL.1 r),
        List.pairwise_cons.2 ⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ h1) fun hr' ↦
          h1.trans ((hL.1 p List.mem_cons_self).trans ((List.pairwise_cons.1 hL.2).1 r hr')),
          hL.2⟩⟩, EventuallyEq.rfl,
        fun _ hc hM r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hc) (hM r)⟩
    · obtain ⟨hrec, hae, hgt⟩ := ih hab htail
      exact ⟨⟨fun r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hL.1 p List.mem_cons_self) (hrec.1 r),
          List.pairwise_cons.2 ⟨hgt p.2 h2 (List.pairwise_cons.1 hL.2).1, hrec.2⟩⟩,
        (EventuallyEq.union EventuallyEq.rfl hae).trans (by simp [unionIoo, union_left_comm]; exact EventuallyEq.rfl),
        fun c hc hM r hr ↦ (List.mem_cons.1 hr).elim (· ▸ hM p List.mem_cons_self)
          (hgt c hc (fun q hq ↦ hM q (List.mem_cons_of_mem _ hq)) r)⟩
    · obtain ⟨hrec, hae, hgt⟩ :=
        ih ((min_le_left a p.1).trans_lt (hab.trans_le (le_max_left b p.2))) htail
      refine ⟨hrec, hae.trans ?_, fun c hc hM ↦ hgt c (lt_min hc (hM p List.mem_cons_self))
        (fun q hq ↦ hM q (List.mem_cons_of_mem _ hq))⟩
      simp only [unionIoo]; rw [← union_assoc]
      refine EventuallyEq.union (MeasureTheory.ae_eq_set.2 ⟨?_, ?_⟩) EventuallyEq.rfl
      · refine measure_mono_null (t := ({b, p.2} : Set ℝ)) (fun x ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_)
          ((Set.toFinite _).measure_zero volume)
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        rcases lt_or_ge a x with hax | hxa
        · have hbx := hnot.1.resolve_left (not_le.2 hax)
          rcases lt_or_ge p.1 x with hpx | hxp
          · exact absurd (max_le hbx (hnot.2.resolve_left (not_le.2 hpx))) (not_le.2 hx2)
          · exact Or.inl (le_antisymm (hxp.trans (not_lt.1 h1)) hbx)
        · exact Or.inr (le_antisymm (hxa.trans (not_lt.1 h2))
            (hnot.2.resolve_left (not_le.2 ((min_lt_iff.1 hx1).resolve_left (not_lt.2 hxa)))))
      · rw [Set.sdiff_eq_empty.2 (union_subset (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _))
          (Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _))), measure_empty]

private lemma exists_strictDisjIoo_symmDiff_lt {A : Set ℝ} (hA : MeasurableSet A)
    (hAfin : volume A ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : List (ℝ × ℝ), IsStrictDisjIoo L ∧ volume (A ∆ unionIoo L) < ε := by
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨U, hAU, hUopen, hUfin, hUdiff⟩ := hA.exists_isOpen_sdiff_lt hAfin hε2
  let P : Set (ℚ × ℚ) := {q | q.1 < q.2 ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ q ∈ P, Ioo (q.1 : ℝ) (q.2 : ℝ) := by
    ext x; simp only [mem_iUnion, exists_prop, P, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨_, hsub⟩, hxq⟩ ↦ hsub hxq⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen x hx; rw [Real.ball_eq_Ioo] at hball
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    exact ⟨(q₁, q₂), ⟨Rat.cast_lt.1 (hq₁b.trans hq₂a),
      (Ioo_subset_Ioo hq₁a.le hq₂b.le).trans hball⟩, hq₁b, hq₂a⟩
  rcases eq_empty_or_nonempty P with hPempty | hPne
  · exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, by
      simpa [subset_empty_iff.1 ((by rw [hU_eq, hPempty]; simp : U = ∅) ▸ hAU), unionIoo] using hε⟩
  · obtain ⟨e, he⟩ := (Set.to_countable P).exists_eq_range hPne
    let S : ℕ → Set ℝ := fun n ↦ ⋃ k ∈ Finset.range n, Ioo ((e k).1 : ℝ) ((e k).2 : ℝ)
    have hS_mono : Monotone S := fun _ _ hmn ↦ biUnion_subset_biUnion_left fun _ hk ↦
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hmn)
    have hS_union : ⋃ n, S n = U := by
      rw [hU_eq, he]; ext x; simp only [S, mem_iUnion, Finset.mem_range, exists_prop, mem_range]
      exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨e k, ⟨k, rfl⟩, h⟩,
        fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, volume (U \ S n) < ε / 2 := by
      rcases eq_or_ne (volume U) 0 with hU0 | hUpos
      · exact ⟨0, (measure_mono sdiff_subset).trans_lt (hU0.symm ▸ pos_iff_ne_zero.2 hε2)⟩
      · obtain ⟨n, hn⟩ := lt_iSup_iff.1 (by
          rw [← hS_mono.measure_iUnion, hS_union]
          exact ENNReal.sub_lt_self hUfin.ne hUpos hε2 : volume U - ε / 2 < ⨆ n, volume (S n))
        have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
        have hfin : volume (S n) ≠ ∞ := ((measure_mono hsub).trans_lt hUfin).ne
        refine ⟨n, ?_⟩
        rw [measure_sdiff hsub (MeasurableSet.biUnion (Finset.range n).countable_toSet
            fun _ _ ↦ measurableSet_Ioo).nullMeasurableSet hfin,
          ENNReal.sub_lt_iff_lt_right hfin (measure_mono hsub)]
        rcases le_or_gt (ε / 2) (volume U) with hle | hgt
        · rwa [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top hUfin.ne hle) hle, add_comm] at hn
        · exact hgt.trans_le (le_add_right le_rfl)
    have hSlist : ∀ m, ∃ L, IsStrictDisjIoo L ∧ unionIoo L =ᵐ[volume] S m := fun m ↦ by
      induction m with
      | zero => exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp [S, unionIoo]⟩
      | succ k ih =>
        obtain ⟨L, hL, hLae⟩ := ih
        obtain ⟨hs, hae, -⟩ := insertIoo_spec
          (Rat.cast_lt.2 ((he ▸ mem_range_self k : e k ∈ P).1)) hL
        exact ⟨insertIoo (e k).1 (e k).2 L, hs, by
          simp only [S, Finset.range_add_one, Finset.set_biUnion_insert]
          exact hae.trans (EventuallyEq.union EventuallyEq.rfl hLae)⟩
    obtain ⟨L, hLs, hLae⟩ := hSlist n
    have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
    refine ⟨L, hLs, ((measure_symmDiff_le A U (unionIoo L)).trans
      (add_le_add_right (measure_symmDiff_le U (S n) (unionIoo L)) _)).trans_lt ?_⟩
    rw [measure_symmDiff_eq_zero_iff.2 hLae.symm, add_zero, Set.symmDiff_def,
      Set.sdiff_eq_empty.2 hAU, empty_union, Set.symmDiff_def, Set.sdiff_eq_empty.2 hsub, union_empty]
    exact (ENNReal.add_lt_add hUdiff hn).trans_eq (ENNReal.add_halves ε)

/-! ### `L¹` Continuity and Set-Level 1D Riesz Rearrangement Inequality -/

private lemma rieszTriple_le_add_symmDiff {A₁ A₂ B₁ B₂ C₁ C₂ : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂) :
    rieszTriple A₁ B₁ C₁ ≤
      rieszTriple A₂ B₂ C₂ + volume (A₁ ∆ A₂) * volume B₁ +
        volume (B₁ ∆ B₂) * volume A₂ + volume (C₁ ∆ C₂) * volume A₂ := by
  have hsub : ∀ {X Y : Set ℝ}, X ⊆ Y ∪ (X \ Y) := fun {_ Y} x hx ↦ by
    by_cases h : x ∈ Y <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have h1 := (rieszTriple_mono (B₁ := B₁) (C₁ := C₁) hsub Subset.rfl Subset.rfl).trans <|
    (rieszTriple_union_left hA₂ (hA₁.diff hA₂) disjoint_sdiff_self_right).trans_le <|
      add_le_add_right ((rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
        (rieszTriple_univ_right (hA₁.diff hA₂) hB₁)) _
  have h2 := (rieszTriple_mono (A₁ := A₂) (C₁ := C₁) Subset.rfl hsub Subset.rfl).trans <|
    (rieszTriple_union_mid hA₂ hB₂ (hB₁.diff hB₂) hC₁ disjoint_sdiff_self_right).trans_le <|
      (add_le_add_right ((rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
        (rieszTriple_univ_right hA₂ (hB₁.diff hB₂))) _).trans_eq (by rw [mul_comm])
  have h3 := (rieszTriple_mono (A₁ := A₂) (B₁ := B₂) Subset.rfl Subset.rfl hsub).trans <|
    (rieszTriple_union_right hA₂ hB₂ hC₂ (hC₁.diff hC₂) disjoint_sdiff_self_right).trans_le <|
      (add_le_add_right ((rieszTriple_mono Subset.rfl (subset_univ _) Subset.rfl).trans_eq
        (rieszTriple_univ_mid hA₂ (hC₁.diff hC₂))) _).trans_eq (by rw [mul_comm])
  exact (h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)).trans <| by
    rw [show ((rieszTriple A₂ B₂ C₂ + volume (C₁ \ C₂) * volume A₂) +
        volume (B₁ \ B₂) * volume A₂) + volume (A₁ \ A₂) * volume B₁ =
      rieszTriple A₂ B₂ C₂ + volume (A₁ \ A₂) * volume B₁ +
        volume (B₁ \ B₂) * volume A₂ + volume (C₁ \ C₂) * volume A₂ by ac_rfl]
    gcongr <;> exact subset_union_left

private lemma rieszTriple_measurable_finite {A B C : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞) (hCfin : volume C ≠ ∞) :
    rieszTriple A B C ≤
      rieszTriple (eball (0 : ℝ) (volume A / 2))
        (eball (0 : ℝ) (volume B / 2)) (eball (0 : ℝ) (volume C / 2)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set M : ℝ≥0∞ := volume A + volume B + volume C + 1
  have hMfin : M ≠ ∞ := by simp [M, hAfin, hBfin, hCfin]
  set δ : ℝ≥0∞ := min 1 ((ε : ℝ≥0∞) / (9 * M))
  have hδpos : 0 < δ := lt_min zero_lt_one <|
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin)
  obtain ⟨LA, hLA, hAδ⟩ := exists_strictDisjIoo_symmDiff_lt hA hAfin hδpos
  obtain ⟨LB, hLB, hBδ⟩ := exists_strictDisjIoo_symmDiff_lt hB hBfin hδpos
  obtain ⟨LC, hLC, hCδ⟩ := exists_strictDisjIoo_symmDiff_lt hC hCfin hδpos
  let A' := unionIoo LA; let B' := unionIoo LB; let C' := unionIoo LC
  let As := eball (0 : ℝ) (volume A / 2); let Bs := eball (0 : ℝ) (volume B / 2)
  let Cs := eball (0 : ℝ) (volume C / 2); let A's := eball (0 : ℝ) (volume A' / 2)
  let B's := eball (0 : ℝ) (volume B' / 2); let C's := eball (0 : ℝ) (volume C' / 2)
  have hvol_le : ∀ {S S' : Set ℝ}, volume (S ∆ S') ≤ δ → volume S' ≤ volume S + 1 :=
    fun {S _} hSδ ↦ ((measure_mono fun x hx ↦ by
        by_cases h : x ∈ S <;> [exact Or.inl h; exact Or.inr (Or.inr ⟨hx, h⟩)]).trans
      (measure_union_le _ _)).trans (add_le_add_right (hSδ.trans (min_le_left _ _)) _)
  have hA'vol : volume A' ≤ M :=
    (hvol_le hAδ.le).trans (add_le_add_left (le_add_right (le_add_right le_rfl)) _)
  have hBvol : volume B ≤ M :=
    (le_add_left le_rfl).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
  have hB'svol : volume B's ≤ M := volume_eball_half _ ▸ (hvol_le hBδ.le).trans
    (add_le_add_left ((le_add_left le_rfl).trans (le_add_right le_rfl)) _)
  have hAsvol : volume As ≤ M := volume_eball_half _ ▸
    (le_add_right le_rfl).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
  have hball_d : ∀ {S S' : Set ℝ}, volume (S ∆ S') < δ →
      volume (eball (0 : ℝ) (volume S' / 2) ∆ eball (0 : ℝ) (volume S / 2)) ≤ 2 * δ :=
    fun {S S'} h ↦ by
      have hle_c : ∀ {r₁ r₂ : ℝ≥0∞}, r₁ ≤ r₂ →
          volume (eball (0 : ℝ) (r₁ / 2) ∆ eball (0 : ℝ) (r₂ / 2)) ≤ r₂ - r₁ := fun {r₁ _} hle ↦ by
        have hsub := Metric.eball_subset_eball (x := (0 : ℝ)) (ENNReal.div_le_div_right hle 2)
        rw [Set.symmDiff_def, Set.sdiff_eq_empty.2 hsub, empty_union]
        rcases eq_or_ne r₁ ∞ with rfl | hr₁; · simp [top_unique hle]
        rw [measure_sdiff hsub measurableSet_eball.nullMeasurableSet
          (by rw [volume_eball_half]; exact hr₁), volume_eball_half, volume_eball_half]
      have hbd : volume (eball (0 : ℝ) (volume S' / 2) ∆ eball (0 : ℝ) (volume S / 2)) ≤
          (volume S' - volume S) + (volume S - volume S') := by
        rcases le_total (volume S') (volume S) with hle | hle
        · exact (hle_c hle).trans (le_add_left le_rfl)
        · rw [symmDiff_comm]; exact (hle_c hle).trans (le_add_right le_rfl)
      exact hbd.trans <| (add_le_add le_measure_sdiff le_measure_sdiff).trans <|
        (add_le_add (measure_mono subset_union_right) (measure_mono subset_union_left)).trans <| by
          rw [← two_mul]; exact mul_le_mul_right h.le 2
  have hAd := hball_d hAδ; have hBd := hball_d hBδ; have hCd := hball_d hCδ
  have h1 : rieszTriple A B C ≤ rieszTriple A' B' C' + 3 * (δ * M) :=
    (rieszTriple_le_add_symmDiff hA (measurableSet_unionIoo LA) hB (measurableSet_unionIoo LB)
      hC (measurableSet_unionIoo LC)).trans <|
      (by gcongr : _ ≤ rieszTriple A' B' C' + δ * M + δ * M + δ * M).trans_eq (by ring)
  have h3 : rieszTriple A's B's C's ≤ rieszTriple As Bs Cs + 6 * (δ * M) :=
    (rieszTriple_le_add_symmDiff measurableSet_eball measurableSet_eball measurableSet_eball
      measurableSet_eball measurableSet_eball measurableSet_eball).trans <|
      (by gcongr : _ ≤ rieszTriple As Bs Cs + 2 * δ * M + 2 * δ * M + 2 * δ * M).trans_eq (by ring)
  have h9 : 9 * (δ * M) ≤ (ε : ℝ≥0∞) := by
    rw [show 9 * (δ * M) = δ * (9 * M) by ring]
    exact (mul_le_mul_left (min_le_right _ _) _).trans_eq
      (ENNReal.div_mul_cancel (mul_ne_zero (by norm_num) (by positivity))
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMfin))
  exact (h1.trans (add_le_add_left (rieszTriple_unionIoo_le hLA hLB hLC) _)).trans <|
    (add_le_add_left h3 _).trans <| by
      rw [show rieszTriple As Bs Cs + 6 * (δ * M) + 3 * (δ * M) =
        rieszTriple As Bs Cs + 9 * (δ * M) by ring]; exact add_le_add_right h9 _

/-- **One-dimensional Riesz rearrangement inequality for sets.** For any three null-measurable
subsets `A, B, C ⊆ ℝ`, replacing each set by the centered open extended ball
`Metric.eball (0 : ℝ) (volume S / 2)` of the same Lebesgue measure can only increase the triple
convolution integral. Holds unconditionally, including infinite-measure sets. -/
theorem lintegral_indicator_riesz_1d {A B C : Set ℝ}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * B.indicator 1 (x - y) * C.indicator 1 y ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, (eball (0 : ℝ) (volume A / 2)).indicator 1 x *
        (eball (0 : ℝ) (volume B / 2)).indicator 1 (x - y) *
        (eball (0 : ℝ) (volume C / 2)).indicator 1 y := by
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀m, hB₀eq⟩ := hB.exists_measurable_subset_ae_eq
  obtain ⟨C₀, -, hC₀m, hC₀eq⟩ := hC.exists_measurable_subset_ae_eq
  have htop : eball (0 : ℝ) (∞ / 2) = univ := by
    rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, Metric.eball_top]
  change rieszTriple A B C ≤ rieszTriple _ _ _
  rw [← rieszTriple_congr_ae hA₀eq hB₀eq hC₀eq,
    ← measure_congr hA₀eq, ← measure_congr hB₀eq, ← measure_congr hC₀eq]
  rcases eq_or_ne (volume A₀) ∞ with h | hAfin
  · rw [h, htop, rieszTriple_univ_left measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono (subset_univ _) Subset.rfl Subset.rfl).trans_eq
      (rieszTriple_univ_left hB₀m hC₀m)
  rcases eq_or_ne (volume B₀) ∞ with h | hBfin
  · rw [h, htop, rieszTriple_univ_mid measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono Subset.rfl (subset_univ _) Subset.rfl).trans_eq
      (rieszTriple_univ_mid hA₀m hC₀m)
  rcases eq_or_ne (volume C₀) ∞ with h | hCfin
  · rw [h, htop, rieszTriple_univ_right measurableSet_eball measurableSet_eball,
      volume_eball_half, volume_eball_half]
    exact (rieszTriple_mono Subset.rfl Subset.rfl (subset_univ _)).trans_eq
      (rieszTriple_univ_right hA₀m hB₀m)
  exact rieszTriple_measurable_finite hA₀m hB₀m hC₀m hAfin hBfin hCfin

/-! ### Functional One-Dimensional Riesz Rearrangement Inequality via Layer Cake -/

/-- On `(ℝ, volume)`, every strict superlevel set
`{x | t < PDE.Analysis.Rearrangement.symmDecr volume f x}` is the centered open extended ball
`Metric.eball (0 : ℝ) (volume {y | t < f y} / 2)`. -/
theorem setOf_lt_symmDecr_real (f : ℝ → ℝ≥0∞) (t : ℝ≥0∞) :
    {x : ℝ | t < PDE.Analysis.Rearrangement.symmDecr volume f x} =
      eball (0 : ℝ) (volume {y : ℝ | t < f y} / 2) := by
  ext x
  rw [mem_ofPred_eq, PDE.Analysis.Rearrangement.lt_symmDecr_iff, Real.volume_ball, mem_eball,
    edist_zero_right, show ENNReal.ofReal (2 * ‖x‖) = 2 * ‖x‖ₑ by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Real.enorm_eq_ofReal_abs,
        Real.norm_eq_abs]]
  rcases eq_or_ne (volume {y : ℝ | t < f y}) ∞ with htop | _
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact ⟨fun _ ↦ enorm_lt_top, fun _ ↦ ENNReal.mul_lt_top ENNReal.ofNat_lt_top enorm_lt_top⟩
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]

private lemma lintegral_triple_eq_layerCake {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        rieszTriple {x | ENNReal.ofReal r < f x}
          {z | ENNReal.ofReal s < g z} {y | ENNReal.ofReal t < h y} := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ind : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun a u ↦ ({v : ℝ | ENNReal.ofReal v < a}).indicator 1 u
  have hm_ic : ∀ {α : Type} [MeasurableSpace α] {u : α → ℝ} {v : α → ℝ≥0∞},
      Measurable u → Measurable v → Measurable fun a ↦ ind (v a) (u a) := fun {_ _ u v} hu hv ↦ by
    rw [show (fun a ↦ ind (v a) (u a)) = {a | ENNReal.ofReal (u a) < v a}.indicator 1 from
      funext fun a ↦ by simp only [ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]]
    exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp hu) hv)
  have hmi : ∀ a : ℝ≥0∞, Measurable (ind a) :=
    fun _ ↦ hm_ic (u := id) measurable_id measurable_const
  have hlayer : ∀ a : ℝ≥0∞, a = ∫⁻ r, ind a r ∂μI := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp, Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ind (f q.1.1) q.2.1 * ind (g (q.1.1 - q.1.2)) q.2.2.1 * ind (h q.1.2) q.2.2.2
  have hFm : Measurable F :=
    ((hm_ic (measurable_fst.comp measurable_snd) (hf.comp (measurable_fst.comp measurable_fst))).mul
      (hm_ic (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (hg.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))).mul
      (hm_ic (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hh.comp (measurable_snd.comp measurable_fst)))
  let νxy : Measure (ℝ × ℝ) := volume.prod volume
  have hpoint : ∀ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 =
      ∫⁻ rst : ℝ × ℝ × ℝ, F (xy, rst) ∂(μI.prod (μI.prod μI)) := fun ⟨x, y⟩ ↦ by
    have hmr : Measurable fun rst ↦ F ((x, y), rst) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmr.aemeasurable]
    simp_rw [show ∀ r : ℝ, (∫⁻ st : ℝ × ℝ, F ((x, y), (r, st)) ∂(μI.prod μI)) =
      ∫⁻ s, ∫⁻ t, F ((x, y), (r, s, t)) ∂μI ∂μI from fun _ ↦
        lintegral_prod _ (hmr.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [mul_assoc, hlayer (f x), hlayer (g (x - y)), hlayer (h y), ← lintegral_mul_const _ (hmi _)]
    refine lintegral_congr fun _ ↦ ?_
    rw [← lintegral_mul_const _ (hmi _), ← lintegral_const_mul _ ((hmi _).mul_const _)]
    exact lintegral_congr fun _ ↦ by rw [← mul_assoc, ← lintegral_const_mul _ (hmi _)]
  have hLHS : (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ xy : ℝ × ℝ, f xy.1 * g (xy.1 - xy.2) * h xy.2 ∂νxy :=
    (lintegral_prod _ (((hf.comp measurable_fst).mul
      (hg.comp (measurable_fst.sub measurable_snd))).mul
      (hh.comp measurable_snd)).aemeasurable).symm
  have hInt : Measurable fun rst ↦ ∫⁻ xy : ℝ × ℝ, F (xy, rst) ∂νxy :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [hLHS, lintegral_congr hpoint, lintegral_lintegral_swap hFm.aemeasurable,
    lintegral_prod _ hInt.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  have hmr : Measurable fun st : ℝ × ℝ ↦ ∫⁻ xy : ℝ × ℝ, F (xy, (r, st)) ∂νxy :=
    hInt.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hmr.aemeasurable]; refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  have hmxy : Measurable fun xy : ℝ × ℝ ↦ F (xy, (r, s, t)) :=
    hFm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hmxy.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    simp only [F, ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]

/-- **One-dimensional Riesz rearrangement inequality for functions.** For any three nonnegative
a.e.-measurable functions `f, g, h : ℝ → ℝ≥0∞`, replacing each function by its symmetric
decreasing (Schwarz) rearrangement can only increase the triple convolution integral. -/
theorem lintegral_riesz_1d {f g h : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) (hh : AEMeasurable h volume) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, PDE.Analysis.Rearrangement.symmDecr volume f x *
        PDE.Analysis.Rearrangement.symmDecr volume g (x - y) *
        PDE.Analysis.Rearrangement.symmDecr volume h y := by
  let F := hf.mk f; let G := hg.mk g; let H := hh.mk h
  have hLHS : (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * g (x - y) * h y) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, F x * G (x - y) * H y := by
    refine lintegral_congr_ae ?_; filter_upwards [hf.ae_eq_mk] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
      x).quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk, hh.ae_eq_mk] with y hyG hyH
    simp only [Function.comp_apply] at hyG; rw [hx, hyG, hyH]
  rw [hLHS, PDE.Analysis.Rearrangement.symmDecr_congr_ae volume hf.ae_eq_mk,
    PDE.Analysis.Rearrangement.symmDecr_congr_ae volume hg.ae_eq_mk,
    PDE.Analysis.Rearrangement.symmDecr_congr_ae volume hh.ae_eq_mk,
    lintegral_triple_eq_layerCake hf.measurable_mk hg.measurable_mk hh.measurable_mk,
    lintegral_triple_eq_layerCake (PDE.Analysis.Rearrangement.measurable_symmDecr volume F)
      (PDE.Analysis.Rearrangement.measurable_symmDecr volume G)
      (PDE.Analysis.Rearrangement.measurable_symmDecr volume H)]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦
    setLIntegral_mono' measurableSet_Ioi fun s _ ↦ setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  rw [setOf_lt_symmDecr_real F, setOf_lt_symmDecr_real G,
    setOf_lt_symmDecr_real H]
  exact lintegral_indicator_riesz_1d
    (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hg.measurable_mk).nullMeasurableSet
    (measurableSet_lt measurable_const hh.measurable_mk).nullMeasurableSet
end MeasureTheory

#print axioms MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le
#print axioms MeasureTheory.ae_measure_le_eq_measure_lt
#print axioms MeasureTheory.lintegral_eq_of_measure_lt_eq
#print axioms MeasureTheory.lintegral_rpow_eq_of_measure_lt_eq
#print axioms PDE.Analysis.Rearrangement.symmDecr
#print axioms PDE.Analysis.Rearrangement.symmDecr_le_of_norm_le
#print axioms PDE.Analysis.Rearrangement.symmDecr_eq_of_norm_eq
#print axioms PDE.Analysis.Rearrangement.lt_symmDecr_iff
#print axioms PDE.Analysis.Rearrangement.setOf_lt_symmDecr
#print axioms PDE.Analysis.Rearrangement.measure_lt_symmDecr
#print axioms PDE.Analysis.Rearrangement.measurable_symmDecr
#print axioms PDE.Analysis.Rearrangement.symmDecr_congr_ae
#print axioms PDE.Analysis.Rearrangement.lintegral_symmDecr_rpow
#print axioms PDE.Analysis.Rearrangement.eLpNorm_symmDecr
#print axioms HlsScout.lintegral_mul_eq_lintegral_lintegral_measure_inter
#print axioms HlsScout.setOf_lt_symmDecr_subset
#print axioms HlsScout.addHaar_inter_setOf_lt_symmDecr
#print axioms HlsScout.lintegral_mul_le_lintegral_symmDecr_mul
#print axioms MeasureTheory.lintegral_indicator_riesz_1d
#print axioms MeasureTheory.setOf_lt_symmDecr_real
#print axioms MeasureTheory.lintegral_riesz_1d


end

namespace HlsScout

open MeasureTheory Metric Set PDE.Analysis.Rearrangement
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Strict superlevel mass. For a real function supply its extended norm. -/
noncomputable def distribution (μ : Measure E) (f : E → ℝ≥0∞) (s : ℝ≥0∞) :=
  μ {y | s < f y}

theorem distribution_symmDecr [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    distribution μ (symmDecr μ f) t = distribution μ f t :=
  measure_lt_symmDecr μ f t

/-- Pointwise layer cake at every x, including a possible infinite value at zero. -/
theorem symmDecr_layerCake (μ : Measure E) (f : E → ℝ≥0∞) (x : E) :
    symmDecr μ f x =
      ∫⁻ t in Ioi (0 : ℝ),
        {s : ℝ | μ (ball 0 ‖x‖) < distribution μ f (ENNReal.ofReal s)}.indicator
          (1 : ℝ → ℝ≥0∞) t := by
  let u : ℝ → ℝ≥0∞ := fun _ ↦ symmDecr μ f x
  have h := lintegral_eq_lintegral_measure_ofReal_le (Measure.dirac (0 : ℝ))
    (f := u) measurable_const.aemeasurable
  rw [lintegral_dirac] at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_measure_le_eq_measure_lt (Measure.dirac (0 : ℝ)) u] with t ht
  rw [ht, Measure.dirac_apply]
  have hx : (0 : ℝ) ∈ {r : ℝ | ENNReal.ofReal t < u r} ↔
      t ∈ {s : ℝ | μ (ball 0 ‖x‖) < distribution μ f (ENNReal.ofReal s)} :=
    lt_symmDecr_iff
  by_cases hv : (0 : ℝ) ∈ {r : ℝ | ENNReal.ofReal t < u r}
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hx.mp hv)]
    rfl
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hx.mpr hv)]

end HlsScout
#print axioms HlsScout.distribution
#print axioms HlsScout.distribution_symmDecr
#print axioms HlsScout.symmDecr_layerCake


/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Adapted from TwoPoint, Substitution, Polarization and Symmetrization.
Released under the Apache 2.0 license as described in LICENSE.
Modified in this scout for Lean / Mathlib v4.34.0-rc2. See README.md for attribution and changes.
-/

/-!
# The two-point rearrangement inequality for convex functions

For a convex function `j` on the line, pairing the larger of `a, b` with the larger of `c, d`
gives the smaller sum:

`j (max a b - max c d) + j (min a b - min c d) ≤ j (a - c) + j (b - d)`.

This is the rearrangement inequality for two points. It is why the two-point rearrangement of
a function does not increase its difference energies
(`PDE.Analysis.Rearrangement.diffEnergy_polarize_le`), where `j` is the convex cost
`s ↦ |c s|^p`. The inequality for `n` points, that `∑ j (a i - c (π i))` is smallest for the
permutation `π` that sorts both families the same way, is not proved here.

## Main results

* `ConvexOn.map_add_map_add_sub_le`: `j m + j (P + Q - m) ≤ j P + j Q` for a convex `j` on a
  convex set of reals and `P ≤ m ≤ Q` with `P`, `Q` in the set.
* `ConvexOn.map_max_sub_max_add_map_min_sub_min_le`: the two-point inequality above, for a convex
  `j` on a convex set of reals that contains `a - c` and `b - d`.
* `Real.convexOn_abs_mul_rpow`: `s ↦ |c s|^p` is convex on the line, for every real `c` and every
  `p ≥ 1`.

## How it works

A point `m` between `P` and `Q` and its mirror image `P + Q - m` are convex combinations of `P`
and `Q` with the weights swapped. Adding the two convexity inequalities gives
`j m + j (P + Q - m) ≤ j P + j Q`: two points with a given midpoint have the smaller sum of
values the closer they are. When `a, b` and `c, d` are sorted the same way, both sides of the
two-point inequality agree. Otherwise, say `a ≤ b` and `d ≤ c`, the differences `a - c` and
`b - d` are the far points and `b - c`, `a - d` the near ones, with the same midpoint.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Chapter X (rearrangements).
-/

noncomputable section

open Set

namespace ConvexOn

variable {s : Set ℝ} {j : ℝ → ℝ}

/-- For a convex function, a point between `P` and `Q` and its mirror image in the midpoint
have a smaller sum of values than `P` and `Q`: `j m + j (P + Q - m) ≤ j P + j Q` for
`P ≤ m ≤ Q`. -/
theorem map_add_map_add_sub_le (hj : ConvexOn ℝ s j) {P Q m : ℝ} (hP : P ∈ s) (hQ : Q ∈ s)
    (h₁ : P ≤ m) (h₂ : m ≤ Q) : j m + j (P + Q - m) ≤ j P + j Q := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with rfl | hPQ
  · obtain rfl : m = P := le_antisymm h₂ h₁
    simp
  have hQP : 0 < Q - P := sub_pos.mpr hPQ
  set θ := (m - P) / (Q - P) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h₁) hQP.le
  have hθ1 : θ ≤ 1 := (div_le_one hQP).mpr (by linarith)
  have e₁ : (1 - θ) • P + θ • Q = m := by
    simp only [smul_eq_mul, hθ]
    field_simp
    ring
  have e₂ : θ • P + (1 - θ) • Q = P + Q - m := by
    simp only [smul_eq_mul, hθ]
    field_simp
    ring
  have i₁ := hj.2 hP hQ (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have i₂ := hj.2 hP hQ hθ0 (sub_nonneg.mpr hθ1) (by ring)
  rw [e₁] at i₁
  rw [e₂] at i₂
  simp only [smul_eq_mul] at i₁ i₂
  linarith

/-- **The two-point rearrangement inequality.** For a convex `j`, pairing the larger of
`a, b` with the larger of `c, d` gives the smaller sum:
`j (max a b - max c d) + j (min a b - min c d) ≤ j (a - c) + j (b - d)`. -/
theorem map_max_sub_max_add_map_min_sub_min_le (hj : ConvexOn ℝ s j) {a b c d : ℝ}
    (hac : a - c ∈ s) (hbd : b - d ∈ s) :
    j (max a b - max c d) + j (min a b - min c d) ≤ j (a - c) + j (b - d) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [max_eq_right hab, max_eq_right hcd, min_eq_left hab, min_eq_left hcd, add_comm]
  · rw [max_eq_right hab, max_eq_left hcd, min_eq_left hab, min_eq_right hcd]
    have h := hj.map_add_map_add_sub_le hac hbd (m := b - c) (by linarith) (by linarith)
    have e : a - c + (b - d) - (b - c) = a - d := by ring
    rwa [e] at h
  · rw [max_eq_left hab, max_eq_right hcd, min_eq_right hab, min_eq_left hcd]
    have h := hj.map_add_map_add_sub_le hbd hac (m := a - d) (by linarith) (by linarith)
    have e : b - d + (a - c) - (a - d) = b - c := by ring
    rw [e] at h
    linarith
  · rw [max_eq_left hab, max_eq_left hcd, min_eq_right hab, min_eq_right hcd]

end ConvexOn

/-- For `p ≥ 1` the function `s ↦ |c s|^p` is convex on the real line: `|c s|` is convex, and
`x ↦ x^p` is convex and increasing on `[0, ∞)`. -/
theorem Real.convexOn_abs_mul_rpow (c : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ fun s : ℝ ↦ |c * s| ^ p := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : |c * (a • x + b • y)| ≤ a • |c * x| + b • |c * y| := by
    simp only [smul_eq_mul]
    calc |c * (a * x + b * y)| = |a * (c * x) + b * (c * y)| := by ring_nf
      _ ≤ |a * (c * x)| + |b * (c * y)| := abs_add_le _ _
      _ = a * |c * x| + b * |c * y| := by
        rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |c * (a • x + b • y)| ^ p ≤ (a • |c * x| + b • |c * y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ a • |c * x| ^ p + b • |c * y| ^ p :=
        (convexOn_rpow hp).2 (show 0 ≤ |c * x| from abs_nonneg _) (show 0 ≤ |c * y| from abs_nonneg _) ha hb hab

end

/-!
# Lower integrals under maps that preserve or scale the measure

Two lower integrals can sometimes be compared only after a substitution, not point by point. Two
such cases come up in symmetrization. If every map `T i` of a nonempty finite family preserves
the measure, then a comparison of the sums `∑ i, f (T i x)` and `∑ i, g (T i x)` at every point
compares `∫ f` and `∫ g`: with the two maps `id` and a reflection `σ`, it is enough to compare
`f x + f (σ x)` with `g x + g (σ x)`. This carries the polarization arguments
`PDE.Analysis.Rearrangement.lintegral_comp_polarize` (two maps) and
`PDE.Analysis.Rearrangement.diffEnergy_polarize_le` (four maps). The second case is the
substitution `y = x + t z` for an additive Haar measure on a real normed space of finite
dimension `n`, which scales lower integrals by `|t|⁻ⁿ`, with no measurability needed. Families
that are not finite, such as an average over a compact group of measure preserving maps, are
not treated.

## Main results

* `MeasureTheory.lintegral_le_of_sum_comp_le`, `MeasureTheory.lintegral_eq_of_sum_comp_eq`: for
  a nonempty finite family of measure preserving maps and measurable `f`, `g` with values in
  `[0, ∞]`, the comparison of the integrals from the comparison of the sums over the family.
* `MeasureTheory.Measure.lintegral_comp_add_smul`: for an additive Haar measure on a
  finite-dimensional real normed space, every `F` with values in `[0, ∞]`, every `x` and every
  `t ≠ 0`, `∫ F (x + t z) dz = |t|⁻ⁿ ∫ F`. It is the lower integral form of Mathlib's
  `MeasureTheory.Measure.integral_comp_smul`, with a translation.
  `MeasureTheory.lintegral_comp_pos_smul` and `HeatEquation.WholeSpace.lintegral_comp_smul_eq`
  are its cases `x = 0`.

## How it works

Since each `T i` preserves the measure, the integral of `∑ i, f (T i x)` is the number of maps
times `∫ f`, and the same holds for `g`. For the substitution, `z ↦ t z` is a measurable
embedding that maps the Haar measure to `|t|⁻ⁿ` times itself
(`MeasureTheory.Measure.map_addHaar_smul`), and translations preserve it.

## References

* F. Brock and A. Yu. Solynin, "An approach to symmetrization via polarization",
  *Trans. Amer. Math. Soc.* 352 (2000), 1759-1796: integrals are compared on the pairs
  `{x, σ x}` of a reflection `σ`. <https://doi.org/10.1090/S0002-9947-99-02558-1>
-/

noncomputable section

open Set Module
open scoped ENNReal

namespace MeasureTheory

section Family

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] [Nonempty ι]
  {T : ι → α → α} {f g : α → ℝ≥0∞}

/-- If the maps `T i` of a nonempty finite family preserve the measure and
`∑ i, f (T i x) ≤ ∑ i, g (T i x)` at every point, then `∫ f ≤ ∫ g`, for measurable `f` and
`g`. Both integrals are averages over the family. -/
theorem lintegral_le_of_sum_comp_le (hT : ∀ i, MeasurePreserving (T i) μ μ) (hf : Measurable f)
    (hg : Measurable g) (h : ∀ x, ∑ i, f (T i x) ≤ ∑ i, g (T i x)) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  have key (k : α → ℝ≥0∞) (hk : Measurable k) :
      ∫⁻ x, ∑ i, k (T i x) ∂μ = Fintype.card ι * ∫⁻ x, k x ∂μ := by
    have e : ∫⁻ x, ∑ i, k (T i x) ∂μ = ∑ i, ∫⁻ x, k (T i x) ∂μ :=
      lintegral_finsetSum Finset.univ fun i _ ↦ hk.comp (hT i).measurable
    rw [e, Finset.sum_congr rfl fun i _ ↦ (hT i).lintegral_comp hk, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have h2 := lintegral_mono (μ := μ) h
  rw [key f hf, key g hg] at h2
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp h2

/-- If the maps `T i` of a nonempty finite family preserve the measure and
`∑ i, f (T i x) = ∑ i, g (T i x)` at every point, then `∫ f = ∫ g`, for measurable `f` and
`g`. -/
theorem lintegral_eq_of_sum_comp_eq (hT : ∀ i, MeasurePreserving (T i) μ μ) (hf : Measurable f)
    (hg : Measurable g) (h : ∀ x, ∑ i, f (T i x) = ∑ i, g (T i x)) :
    ∫⁻ x, f x ∂μ = ∫⁻ x, g x ∂μ :=
  le_antisymm (lintegral_le_of_sum_comp_le hT hf hg fun x ↦ (h x).le)
    (lintegral_le_of_sum_comp_le hT hg hf fun x ↦ (h x).ge)

end Family

/-- **The substitution `y = x + t z`** for an additive Haar measure on a real normed space of
finite dimension `n`: `∫ F (x + t z) dz = |t|⁻ⁿ ∫ F (y) dy` for `t ≠ 0`. The function `F` need
not be measurable: `z ↦ t z` is a measurable embedding. -/
theorem Measure.lintegral_comp_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (F : V → ℝ≥0∞) (x : V) {t : ℝ} (ht : t ≠ 0) :
    ∫⁻ z, F (x + t • z) ∂μ = ENNReal.ofReal |(t ^ finrank ℝ V)⁻¹| * ∫⁻ y, F y ∂μ := by
  have h1 : ∫⁻ z, F (x + t • z) ∂μ = ∫⁻ y, F (x + y) ∂(Measure.map (t • ·) μ) :=
    ((measurableEmbedding_const_smul₀ ht).lintegral_map fun y ↦ F (x + y)).symm
  rw [h1, Measure.map_addHaar_smul μ ht, lintegral_smul_measure, lintegral_add_left_eq_self,
    smul_eq_mul]

end MeasureTheory

end

/-!
# Polarization: the two-point rearrangement

Fix `a` and let `σ = mirror a` be the reflection in the hyperplane of the points at equal
distance from `0` and `a`. The polarization `polarize a u` compares the two values `u x` and
`u (σ x)` and puts the larger one at the point of the pair that is closer to the origin. It
moves the mass of a function towards the origin without changing its distribution and without
raising its difference energies. Iterating it and passing to a limit gives the symmetric
decreasing rearrangement (`exists_radial_antitone`), which is the route to the Pólya–Szegő
inequality and to Talenti's sharp Sobolev constant. This module proves what one polarization
preserves and what it does not increase. The results hold for real functions of any sign,
except `polarize_eq_zero_of_lt`: a nonnegative function that vanishes outside a ball still
vanishes there after polarization.

## Main results

* `mirror`, with `mirror_apply_eq`, `norm_mirror`, `mirror_dist_sq` and `exists_mirror_eq`: the
  reflection in every real inner product space and for every `a`, its formula,
  `|σ x| = |x - a|`, the identity that compares `|x - σ y|` with `|x - y|`, and a reflection
  that maps `x` to a given `y` with `|x| ≠ |y|`. `mirror a` is Mathlib's
  `EuclideanGeometry.reflection` in `AffineSubspace.perpBisector 0 a`, as an isometry.
* `polarize` and `polarize_pair`: on every pair `{x, σ x}` the polarization of a real function
  takes the same two values as the function. `LipschitzWith.polarize`: the Lipschitz constant
  does not increase. `lintegral_comp_polarize`: on a finite-dimensional space the integral of
  `ψ (u x)` does not change, for all measurable `u` and `ψ`.
* `diffEnergy_polarize_le`: the difference energy `∬_{|x - y| ≤ t} j (u x - u y) dx dy` does not
  increase, for every measurable `u`, every convex `j ≥ 0` on the line and every `t`.
* `secondMoment_polarize_le` and `le_of_secondMoment_le_secondMoment_polarize`: for every
  continuous `u` with compact support the second moment `∫ u(x) |x|² dx` does not increase, and
  equality forces `u (σ x) ≤ u x` on the side of the origin.

## How it works

Nothing changes but the values on each pair `{x, σ x}`, which are swapped or not. So every fact
follows by looking at one pair, or at two pairs, at a time. The integral of `ψ (u x)` sums `ψ`
over the two values of each pair. For the difference energy, two points on the same side of the
hyperplane are closer to each other than one of them is to the mirror image of the other
(`mirror_dist_sq`), and for a convex `j` it is cheaper to pair the larger values with each other
(`four_point_le`). For the second moment, the larger value moves to the point of smaller norm.

## References

* F. Brock and A. Yu. Solynin, "An approach to symmetrization via polarization",
  *Trans. Amer. Math. Soc.* 352 (2000), 1759-1796: polarization, and what it preserves.
  <https://doi.org/10.1090/S0002-9947-99-02558-1>
* A. Baernstein II, "A unified approach to symmetrization", in *Partial differential equations
  of elliptic type* (Cortona, 1992), Symposia Mathematica 35, Cambridge University Press, 1994,
  47-91: the two-point inequality for convex costs.
-/

noncomputable section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace PDE.Analysis.Rearrangement

/-! ## The reflection that swaps `0` and `a` -/

section Mirror

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance (a b : E) : Nonempty (AffineSubspace.perpBisector a b) :=
  ⟨⟨_, AffineSubspace.midpoint_mem_perpBisector a b⟩⟩

local instance (a b : E) : (AffineSubspace.perpBisector a b).direction.HasOrthogonalProjection := by
  rw [AffineSubspace.direction_perpBisector]
  infer_instance

/-- The reflection of `E` in the hyperplane of the points at equal distance from `0` and `a`:
Mathlib's `EuclideanGeometry.reflection` in the perpendicular bisector of `0` and `a`, as an
isometry. It swaps `0` and `a`. For `a = 0` it is the identity. -/
def mirror (a : E) : E ≃ᵢ E :=
  (EuclideanGeometry.reflection (AffineSubspace.perpBisector (0 : E) a)).toIsometryEquiv

/-- `mirror a` is the reflection in the perpendicular bisector of `0` and `a`. -/
theorem mirror_apply (a x : E) :
    mirror a x = EuclideanGeometry.reflection (AffineSubspace.perpBisector (0 : E) a) x := rfl

/-- The reflection `mirror a` is an involution. -/
@[simp]
theorem mirror_mirror (a x : E) : mirror a (mirror a x) = x :=
  EuclideanGeometry.reflection_reflection _ x

/-- The reflection in coordinates: `mirror a x = x + (1 - 2 ⟪a, x⟫ / |a|²) a`. The point
`x - c a` with `c = ⟪a, x⟫ / |a|² - 1/2` lies on the hyperplane and `c a` is orthogonal to
it. -/
theorem mirror_apply_eq (a x : E) : mirror a x = x + (1 - 2 * ⟪a, x⟫ / ‖a‖ ^ 2) • a := by
  have hp : x - (⟪a, x⟫ / ‖a‖ ^ 2 - 1 / 2) • a ∈ AffineSubspace.perpBisector (0 : E) a := by
    rw [AffineSubspace.mem_perpBisector_iff_inner_eq]
    simp only [vsub_eq_sub, sub_zero, dist_zero_left]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm a x]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hA : ‖a‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
  have hv : (⟪a, x⟫ / ‖a‖ ^ 2 - 1 / 2) • a ∈
      (AffineSubspace.perpBisector (0 : E) a).directionᗮ := by
    rw [AffineSubspace.direction_perpBisector, vsub_eq_sub, sub_zero]
    exact Submodule.le_orthogonal_orthogonal _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))
  have h := EuclideanGeometry.reflection_orthogonal_vadd hp hv
  rw [vadd_eq_add, vadd_eq_add, add_sub_cancel] at h
  rw [mirror_apply, h]
  module

/-- The reflection `mirror a` maps the origin to `a`. -/
@[simp]
theorem mirror_apply_zero (a : E) : mirror a 0 = a :=
  by simp [mirror_apply_eq]

/-- The reflection `mirror a` maps `a` to the origin. -/
@[simp]
theorem mirror_apply_self (a : E) : mirror a a = 0 :=
  by simpa only [mirror_apply_zero] using mirror_mirror a 0

/-- The image of `x` is as far from the origin as `x` is from `a`. -/
theorem norm_mirror (a x : E) : ‖mirror a x‖ = ‖x - a‖ := by
  have h := (mirror a).dist_eq x a
  rwa [mirror_apply_self, dist_zero_right, dist_eq_norm] at h

/-- For `a = 0` the reflection is the identity. -/
@[simp]
theorem mirror_zero (x : E) : mirror (0 : E) x = x := by
  simp [mirror_apply_eq]

/-- The identity behind every comparison of distances: `|a|² (|x - σ y|² - |x - y|²) =
(|σ x|² - |x|²) (|σ y|² - |y|²)`. The right side is positive when `x` and `y` lie strictly on
the same side of the hyperplane, and negative when they lie on different sides. -/
theorem mirror_dist_sq (a x y : E) :
    ‖a‖ ^ 2 * (dist x (mirror a y) ^ 2 - dist x y ^ 2) =
      (‖mirror a x‖ ^ 2 - ‖x‖ ^ 2) * (‖mirror a y‖ ^ 2 - ‖y‖ ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hA : ‖a‖ ^ 2 ≠ 0 := by positivity
  have h1 : dist x (mirror a y) ^ 2 = dist x y ^ 2
      - 2 * (1 - 2 * ⟪a, y⟫ / ‖a‖ ^ 2) * (⟪a, x⟫ - ⟪a, y⟫)
      + (1 - 2 * ⟪a, y⟫ / ‖a‖ ^ 2) ^ 2 * ‖a‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mirror_apply_eq, ← sub_sub, norm_sub_sq_real,
      real_inner_smul_right, inner_sub_left, real_inner_comm a x, real_inner_comm a y, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 (z : E) : ‖mirror a z‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪a, z⟫ + ‖a‖ ^ 2 := by
    rw [norm_mirror, norm_sub_sq_real, real_inner_comm a z]
  rw [h1, h2 x, h2 y]
  field_simp
  ring

/-- Two points on different sides of the hyperplane: reflecting one of them brings it closer
to the other. -/
theorem dist_mirror_le {a x y : E}
    (h : (‖mirror a x‖ - ‖x‖) * (‖mirror a y‖ - ‖y‖) ≤ 0) :
    dist x (mirror a y) ≤ dist x y := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hA : 0 < ‖a‖ ^ 2 := by positivity
  have h' : (‖mirror a x‖ ^ 2 - ‖x‖ ^ 2) * (‖mirror a y‖ ^ 2 - ‖y‖ ^ 2) ≤ 0 := by
    have e : (‖mirror a x‖ ^ 2 - ‖x‖ ^ 2) * (‖mirror a y‖ ^ 2 - ‖y‖ ^ 2) =
        (‖mirror a x‖ - ‖x‖) * (‖mirror a y‖ - ‖y‖) *
          ((‖mirror a x‖ + ‖x‖) * (‖mirror a y‖ + ‖y‖)) := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  rw [← mirror_dist_sq] at h'
  have h'' : dist x (mirror a y) ^ 2 ≤ dist x y ^ 2 := by
    by_contra hc
    exact absurd h' (not_le.mpr (mul_pos hA (sub_pos.mpr (not_le.mp hc))))
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp h''

/-- Two points on the same side of the hyperplane: reflecting one of them takes it farther
from the other. This is `dist_mirror_le` for `x` and the mirror image of `y`. -/
theorem dist_le_dist_mirror {a x y : E}
    (h : 0 ≤ (‖mirror a x‖ - ‖x‖) * (‖mirror a y‖ - ‖y‖)) :
    dist x y ≤ dist x (mirror a y) := by
  have h' := dist_mirror_le (a := a) (x := x) (y := mirror a y)
    (by rw [mirror_mirror]; linarith)
  rwa [mirror_mirror] at h'

/-- A point as far from the origin as its mirror image lies on the hyperplane. -/
theorem mirror_eq_self_of_norm_eq {a x : E} (h : ‖mirror a x‖ = ‖x‖) : mirror a x = x := by
  rw [mirror_apply, EuclideanGeometry.reflection_eq_self_iff,
    AffineSubspace.mem_perpBisector_iff_dist_eq, dist_zero_right, dist_eq_norm, ← norm_mirror a x,
    h]

/-- The distance from a mirror image to a point is the distance from the point's mirror image
to the original. -/
theorem dist_mirror_left (a x y : E) : dist (mirror a x) y = dist x (mirror a y) :=
  (EuclideanGeometry.dist_reflection _ x y).symm

/-- For two points `x`, `y` at different distances from the origin there is a reflection
`mirror a` that maps `x` to `y`: its hyperplane is the perpendicular bisector of `x` and `y`. -/
theorem exists_mirror_eq {x y : E} (h : ‖x‖ ≠ ‖y‖) : ∃ a : E, mirror a x = y := by
  have hxy : y - x ≠ 0 := fun e ↦ h (by rw [sub_eq_zero.mp e])
  have hd0 : ‖y - x‖ ^ 2 ≠ 0 := by positivity
  have hk : ‖y‖ ^ 2 - ‖x‖ ^ 2 ≠ 0 := fun e ↦
    h ((sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp (sub_eq_zero.mp e).symm)
  have key : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪y - x, x⟫ = ‖y - x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  refine ⟨((‖y‖ ^ 2 - ‖x‖ ^ 2) / ‖y - x‖ ^ 2) • (y - x), ?_⟩
  have hs : (1 - 2 * ((‖y‖ ^ 2 - ‖x‖ ^ 2) / ‖y - x‖ ^ 2 * ⟪y - x, x⟫) /
      (((‖y‖ ^ 2 - ‖x‖ ^ 2) / ‖y - x‖ ^ 2) ^ 2 * ‖y - x‖ ^ 2)) *
        ((‖y‖ ^ 2 - ‖x‖ ^ 2) / ‖y - x‖ ^ 2) = 1 := by
    field_simp
    linear_combination key
  rw [mirror_apply_eq, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    smul_smul, hs, one_smul]
  abel

section Measure

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The reflection `mirror a` preserves the volume: it is a linear isometry followed by the
translation by `a`. -/
theorem measurePreserving_mirror (a : E) : MeasurePreserving (mirror a) (volume : Measure E) := by
  have e : ⇑(mirror a) = (· + a) ∘ (EuclideanGeometry.reflection
      (AffineSubspace.perpBisector (0 : E) a)).linearIsometryEquiv := by
    funext x
    have h := (EuclideanGeometry.reflection (AffineSubspace.perpBisector (0 : E) a)).map_vadd
      (0 : E) x
    rwa [vadd_eq_add, add_zero, vadd_eq_add, ← mirror_apply a 0, mirror_apply_zero] at h
  rw [e]
  exact (measurePreserving_add_right volume a).comp (LinearIsometryEquiv.measurePreserving _)

end Measure

end Mirror

/-! ## Polarization -/

section Polarize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a x : E} {u : E → ℝ}

/-- The polarization (two-point rearrangement) of `u` with respect to `a`: on each pair
`{x, mirror a x}` the larger of the two values of `u` goes to the point closer to the origin. -/
def polarize (a : E) (u : E → ℝ) (x : E) : ℝ :=
  if ‖x‖ ≤ ‖mirror a x‖ then max (u x) (u (mirror a x)) else min (u x) (u (mirror a x))

/-- At a point that is at least as close to the origin as its mirror image, the polarization
is the larger of the two values. -/
theorem polarize_of_le (h : ‖x‖ ≤ ‖mirror a x‖) :
    polarize a u x = max (u x) (u (mirror a x)) := ite_eq_left h

/-- At a point that is farther from the origin than its mirror image, the polarization is the
smaller of the two values. -/
theorem polarize_of_lt (h : ‖mirror a x‖ < ‖x‖) :
    polarize a u x = min (u x) (u (mirror a x)) := ite_eq_right (not_le.mpr h)

/-- If `x` is at least as close to the origin as its mirror image, the polarization takes the
smaller of the two values at the mirror image. -/
theorem polarize_mirror_of_le (h : ‖x‖ ≤ ‖mirror a x‖) :
    polarize a u (mirror a x) = min (u x) (u (mirror a x)) := by
  rcases h.eq_or_lt with h | h
  · have hx := mirror_eq_self_of_norm_eq h.symm
    rw [hx, polarize_of_le (by rw [hx]), hx, max_self, min_self]
  · rw [polarize_of_lt (by rwa [mirror_mirror]), mirror_mirror, min_comm]

/-- If `x` is farther from the origin than its mirror image, the polarization takes the larger
of the two values at the mirror image. -/
theorem polarize_mirror_of_lt (h : ‖mirror a x‖ < ‖x‖) :
    polarize a u (mirror a x) = max (u x) (u (mirror a x)) := by
  rw [polarize_of_le (by rw [mirror_mirror]; exact h.le), mirror_mirror, max_comm]

/-- On each pair `{x, mirror a x}` the polarization takes the same two values as `u`. -/
theorem polarize_pair (a : E) (u : E → ℝ) (x : E) :
    (polarize a u x = u x ∧ polarize a u (mirror a x) = u (mirror a x)) ∨
      (polarize a u x = u (mirror a x) ∧ polarize a u (mirror a x) = u x) := by
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with h | h
  · rw [polarize_of_le h, polarize_mirror_of_le h]
    rcases le_total (u x) (u (mirror a x)) with h' | h'
    · exact Or.inr ⟨max_eq_right h', min_eq_left h'⟩
    · exact Or.inl ⟨max_eq_left h', min_eq_right h'⟩
  · rw [polarize_of_lt h, polarize_mirror_of_lt h]
    rcases le_total (u x) (u (mirror a x)) with h' | h'
    · exact Or.inl ⟨min_eq_left h', max_eq_right h'⟩
    · exact Or.inr ⟨min_eq_right h', max_eq_left h'⟩

/-- The values of the polarization are values of `u`. -/
theorem polarize_mem {s : Set ℝ} (h : ∀ x, u x ∈ s) (a x : E) : polarize a u x ∈ s := by
  rcases polarize_pair a u x with h' | h' <;> rw [h'.1] <;> exact h _

/-- A nonnegative function that vanishes outside the closed ball of radius `R` keeps this
property: polarization moves mass towards the origin. -/
theorem polarize_eq_zero_of_lt {R : ℝ} (h0 : ∀ x, 0 ≤ u x) (hR : ∀ x, R < ‖x‖ → u x = 0) (a : E)
    (hx : R < ‖x‖) : polarize a u x = 0 := by
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with h | h
  · rw [polarize_of_le h, hR x hx, hR _ (hx.trans_le h), max_self]
  · rw [polarize_of_lt h, hR x hx, min_eq_left (h0 _)]

/-- Polarization is continuous for pointwise convergence of functions. -/
theorem continuous_polarize (a : E) : Continuous (polarize a : (E → ℝ) → E → ℝ) := by
  refine continuous_pi fun x ↦ ?_
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with h | h
  · have e : (fun u : E → ℝ ↦ polarize a u x) = fun u ↦ max (u x) (u (mirror a x)) :=
      funext fun u ↦ polarize_of_le h
    rw [e]
    exact (continuous_apply x).max (continuous_apply _)
  · have e : (fun u : E → ℝ ↦ polarize a u x) = fun u ↦ min (u x) (u (mirror a x)) :=
      funext fun u ↦ polarize_of_lt h
    rw [e]
    exact (continuous_apply x).min (continuous_apply _)

/-- The polarization of a continuous function is continuous: on the hyperplane the two
branches of the definition agree. -/
theorem _root_.Continuous.polarize (hu : Continuous u) (a : E) : Continuous (polarize a u) := by
  refine Continuous.if_le (hu.max (hu.comp (mirror a).continuous))
    (hu.min (hu.comp (mirror a).continuous)) continuous_norm
    (continuous_norm.comp (mirror a).continuous) fun x hx ↦ ?_
  rw [mirror_eq_self_of_norm_eq hx.symm, max_self, min_self]

/-- The polarization of a function with compact support has compact support. -/
theorem _root_.HasCompactSupport.polarize (hu : HasCompactSupport u) (a : E) :
    HasCompactSupport (polarize a u) := by
  refine HasCompactSupport.intro (hu.isCompact.union (hu.isCompact.image (mirror a).continuous))
    fun x hx ↦ ?_
  have h1 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h)
  have h2 : u (mirror a x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr ⟨_, h, mirror_mirror a x⟩)
  rcases polarize_pair a u x with h | h <;> rw [h.1] <;> assumption

/-- Polarization does not increase the Lipschitz constant. -/
theorem _root_.LipschitzWith.polarize {L : ℝ≥0} (hu : LipschitzWith L u) (a : E) :
    LipschitzWith L (polarize a u) := by
  -- the mixed case: `x` on the side of the origin, `y` strictly on the other side
  have mixed {x y : E} (hx : ‖x‖ ≤ ‖mirror a x‖) (hy : ‖mirror a y‖ < ‖y‖) :
      |max (u x) (u (mirror a x)) - min (u y) (u (mirror a y))| ≤ L * dist x y := by
    have hd : dist x (mirror a y) ≤ dist x y :=
      dist_mirror_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr hy.le))
    have h1 := hu.dist_le_mul x y
    have h2 := hu.dist_le_mul (mirror a x) (mirror a y)
    have h3 : dist (u x) (u (mirror a y)) ≤ L * dist x y :=
      (hu.dist_le_mul x (mirror a y)).trans (by gcongr)
    have h4 : dist (u (mirror a x)) (u y) ≤ L * dist x y :=
      (hu.dist_le_mul (mirror a x) y).trans (by rw [dist_mirror_left]; gcongr)
    rw [(mirror a).dist_eq] at h2
    rw [Real.dist_eq] at h1 h2 h3 h4
    rcases max_choice (u x) (u (mirror a x)) with h | h <;>
      rcases min_choice (u y) (u (mirror a y)) with h' | h' <;> rw [h, h'] <;> assumption
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := hu.dist_le_mul x y
  have h2 := hu.dist_le_mul (mirror a x) (mirror a y)
  rw [(mirror a).dist_eq] at h2
  rw [Real.dist_eq] at h1 h2 ⊢
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with hx | hx <;> rcases le_or_gt ‖y‖ ‖mirror a y‖ with hy | hy
  · rw [polarize_of_le hx, polarize_of_le hy]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)
  · rw [polarize_of_le hx, polarize_of_lt hy]
    exact mixed hx hy
  · rw [polarize_of_lt hx, polarize_of_le hy, abs_sub_comm, dist_comm]
    exact mixed hy hx
  · rw [polarize_of_lt hx, polarize_of_lt hy]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

/-- The two maps `id` and `mirror a`, indexed by `Bool`. -/
def mirrorPow (a : E) : Bool → E → E
  | true => mirror a
  | false => id

/-- The map with the index `true` is the reflection. -/
@[simp] theorem mirrorPow_true (a x : E) : mirrorPow a true x = mirror a x := rfl

/-- The map with the index `false` is the identity. -/
@[simp] theorem mirrorPow_false (a x : E) : mirrorPow a false x = x := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The polarization of a measurable function is measurable. -/
theorem _root_.Measurable.polarize (hu : Measurable u) (a : E) : Measurable (polarize a u) :=
  Measurable.ite (measurableSet_le measurable_norm
      (measurable_norm.comp (mirror a).continuous.measurable))
    (hu.max (hu.comp (mirror a).continuous.measurable))
    (hu.min (hu.comp (mirror a).continuous.measurable))

variable [FiniteDimensional ℝ E]

/-- Both maps `id` and `mirror a` preserve the volume. -/
theorem measurePreserving_mirrorPow (a : E) (b : Bool) :
    MeasurePreserving (mirrorPow a b) (volume : Measure E) := by
  cases b
  · exact MeasurePreserving.id _
  · exact measurePreserving_mirror a

/-- **Polarization is a rearrangement.** For measurable `u` and `ψ`, the integral of
`ψ (u x)` over the whole space does not change under polarization. -/
theorem lintegral_comp_polarize (a : E) (hu : Measurable u) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, ψ (polarize a u x) = ∫⁻ x, ψ (u x) := by
  refine lintegral_eq_of_sum_comp_eq (measurePreserving_mirrorPow a) (hψ.comp (hu.polarize a))
    (hψ.comp hu) fun x ↦ ?_
  simp only [Fintype.sum_bool, mirrorPow_true, mirrorPow_false]
  rcases polarize_pair a u x with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, add_comm]

end Polarize

/-! ## The difference energy -/

section Energy

variable {j : ℝ → ℝ}

/-- The four-point inequality with both pairs sorted the same way. The weight `κ₁` of the
pairs `(a, c)`, `(b, d)` is at least the weight `κ₂` of the pairs `(a, d)`, `(b, c)`. -/
theorem four_point_le (hj : ConvexOn ℝ univ j) (hj0 : ∀ s, 0 ≤ j s) (a b c d : ℝ)
    {κ₁ κ₂ : ℝ≥0∞} (hκ : κ₂ ≤ κ₁) :
    κ₁ * (ENNReal.ofReal (j (max a b - max c d)) + ENNReal.ofReal (j (min a b - min c d))) +
        κ₂ * (ENNReal.ofReal (j (max a b - min c d)) + ENNReal.ofReal (j (min a b - max c d))) ≤
      κ₁ * (ENNReal.ofReal (j (a - c)) + ENNReal.ofReal (j (b - d))) +
        κ₂ * (ENNReal.ofReal (j (a - d)) + ENNReal.ofReal (j (b - c))) := by
  have hA : ENNReal.ofReal (j (max a b - max c d)) + ENNReal.ofReal (j (min a b - min c d)) ≤
      ENNReal.ofReal (j (a - c)) + ENNReal.ofReal (j (b - d)) := by
    rw [← ENNReal.ofReal_add (hj0 _) (hj0 _), ← ENNReal.ofReal_add (hj0 _) (hj0 _)]
    exact ENNReal.ofReal_le_ofReal
      (hj.map_max_sub_max_add_map_min_sub_min_le (mem_univ _) (mem_univ _))
  have hsum : ENNReal.ofReal (j (max a b - max c d)) + ENNReal.ofReal (j (min a b - min c d)) +
      (ENNReal.ofReal (j (max a b - min c d)) + ENNReal.ofReal (j (min a b - max c d))) =
      ENNReal.ofReal (j (a - c)) + ENNReal.ofReal (j (b - d)) +
        (ENNReal.ofReal (j (a - d)) + ENNReal.ofReal (j (b - c))) := by
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
      simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hab, hcd] <;> abel
  obtain ⟨δ, rfl⟩ := exists_add_of_le hκ
  calc _ = κ₂ * (ENNReal.ofReal (j (max a b - max c d)) +
          ENNReal.ofReal (j (min a b - min c d)) +
          (ENNReal.ofReal (j (max a b - min c d)) + ENNReal.ofReal (j (min a b - max c d)))) +
        δ * (ENNReal.ofReal (j (max a b - max c d)) +
          ENNReal.ofReal (j (min a b - min c d))) := by ring
    _ ≤ κ₂ * (ENNReal.ofReal (j (a - c)) + ENNReal.ofReal (j (b - d)) +
          (ENNReal.ofReal (j (a - d)) + ENNReal.ofReal (j (b - c)))) +
        δ * (ENNReal.ofReal (j (a - c)) + ENNReal.ofReal (j (b - d))) := by
      rw [hsum]
      gcongr
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- The weight of the difference energy: `1` on the pairs of points at distance at most `t`,
and `0` on the others. -/
def nearWeight (t : ℝ) (x y : E) : ℝ≥0∞ := if dist x y ≤ t then 1 else 0

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The weight of the pair `(σ x, y)` is the weight of the pair `(x, σ y)`. -/
theorem nearWeight_mirror_left (t : ℝ) (a x y : E) :
    nearWeight t (mirror a x) y = nearWeight t x (mirror a y) := by
  simp only [nearWeight, dist_mirror_left]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A closer pair has the larger weight. -/
theorem nearWeight_mono {t : ℝ} {x y x' y' : E} (h : dist x y ≤ dist x' y') :
    nearWeight t x' y' ≤ nearWeight t x y := by
  by_cases h1 : dist x' y' ≤ t
  · simp [nearWeight, h1, h.trans h1]
  · simp [nearWeight, h1]

/-- The weight is measurable on the product. -/
theorem measurable_nearWeight (t : ℝ) : Measurable fun z : E × E ↦ nearWeight t z.1 z.2 :=
  Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
    measurable_const measurable_const

/-- The difference energy of `u` at scale `t` with the cost `j`: the integral of
`j (u x - u y)` over the pairs of points at distance at most `t`. -/
def diffEnergy (j : ℝ → ℝ) (t : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : E × E, nearWeight t z.1 z.2 * ENNReal.ofReal (j (u z.1 - u z.2))
    ∂((volume : Measure E).prod volume)

/-- The integrand of the difference energy is measurable. -/
theorem measurable_diffEnergy_integrand (hj : Measurable j) (t : ℝ) {u : E → ℝ}
    (hu : Measurable u) :
    Measurable fun z : E × E ↦ nearWeight t z.1 z.2 * ENNReal.ofReal (j (u z.1 - u z.2)) :=
  (measurable_nearWeight t).mul (ENNReal.measurable_ofReal.comp
    (hj.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))))

/-- **Polarization does not increase the difference energy.** For a convex cost `j ≥ 0`, every
scale `t` and every measurable `u`. The proof compares, for each `x` and `y`, the four pairs
made of `x` or its mirror image and `y` or its mirror image. -/
theorem diffEnergy_polarize_le (hj : ConvexOn ℝ univ j) (hj0 : ∀ s, 0 ≤ j s) (t : ℝ) (a : E)
    {u : E → ℝ} (hu : Measurable u) :
    diffEnergy j t (polarize a u) ≤ diffEnergy j t u := by
  have hjm : Measurable j :=
    (continuousOn_univ.mp (hj.continuousOn isOpen_univ)).measurable
  refine lintegral_le_of_sum_comp_le
    (T := fun b : Bool × Bool ↦ Prod.map (mirrorPow a b.1) (mirrorPow a b.2))
    (fun b ↦ (measurePreserving_mirrorPow a b.1).prod (measurePreserving_mirrorPow a b.2))
    (measurable_diffEnergy_integrand hjm t (hu.polarize a))
    (measurable_diffEnergy_integrand hjm t hu) ?_
  rintro ⟨x, y⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, mirrorPow_true, mirrorPow_false,
    Prod.map_apply, nearWeight_mirror_left, mirror_mirror]
  -- the weight of the pairs on the same level against the weight of the crossed pairs
  have same (h : 0 ≤ (‖mirror a x‖ - ‖x‖) * (‖mirror a y‖ - ‖y‖)) :
      nearWeight t x (mirror a y) ≤ nearWeight t x y := nearWeight_mono (dist_le_dist_mirror h)
  have diff (h : (‖mirror a x‖ - ‖x‖) * (‖mirror a y‖ - ‖y‖) ≤ 0) :
      nearWeight t x y ≤ nearWeight t x (mirror a y) := nearWeight_mono (dist_mirror_le h)
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with hx | hx <;> rcases le_or_gt ‖y‖ ‖mirror a y‖ with hy | hy
  · rw [polarize_of_le hx, polarize_of_le hy, polarize_mirror_of_le hx, polarize_mirror_of_le hy]
    have h := four_point_le hj hj0 (u x) (u (mirror a x)) (u y) (u (mirror a y))
      (same (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))
    calc _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · rw [polarize_of_le hx, polarize_of_lt hy, polarize_mirror_of_le hx, polarize_mirror_of_lt hy]
    have h := four_point_le hj hj0 (u x) (u (mirror a x)) (u (mirror a y)) (u y)
      (diff (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr hy.le)))
    rw [max_comm (u (mirror a y)), min_comm (u (mirror a y))] at h
    calc _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · rw [polarize_of_lt hx, polarize_of_le hy, polarize_mirror_of_lt hx, polarize_mirror_of_le hy]
    have h := four_point_le hj hj0 (u x) (u (mirror a x)) (u (mirror a y)) (u y)
      (diff (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr hy)))
    rw [max_comm (u (mirror a y)), min_comm (u (mirror a y))] at h
    calc _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · rw [polarize_of_lt hx, polarize_of_lt hy, polarize_mirror_of_lt hx, polarize_mirror_of_lt hy]
    have h := four_point_le hj hj0 (u x) (u (mirror a x)) (u y) (u (mirror a y))
      (same (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr hy.le)))
    calc _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by ring

end Energy

/-! ## The second moment -/

section Moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : E} {u : E → ℝ}

/-- The gain of the second moment on a pair: `(u x - (polarize a u) x) (|x|² - |σ x|²)`. It is
nonnegative, and its integral is twice the decrease of the second moment
(`integral_secondMoment_gain`). -/
theorem secondMoment_gain_nonneg (a : E) (u : E → ℝ) (x : E) :
    0 ≤ (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) := by
  rcases le_or_gt ‖x‖ ‖mirror a x‖ with h | h
  · rw [polarize_of_le h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_max_left _ _))
      (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
  · rw [polarize_of_lt h]
    exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h.le 2))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The second moment `∫ u(x) |x|² dx` of a function. -/
def secondMoment (u : E → ℝ) : ℝ := ∫ x, u x * ‖x‖ ^ 2

/-- The integral of the gain on a pair is twice the decrease of the second moment. -/
theorem integral_secondMoment_gain (a : E) (hu : Continuous u) (hc : HasCompactSupport u) :
    ∫ x, (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) =
      2 * (secondMoment u - secondMoment (polarize a u)) := by
  have hn : Continuous fun x : E ↦ ‖x‖ ^ 2 := continuous_norm.pow 2
  have hi1 : Integrable fun x ↦ u x * ‖x‖ ^ 2 :=
    (hu.mul hn).integrable_of_hasCompactSupport hc.mul_right
  have hi2 : Integrable fun x ↦ polarize a u x * ‖x‖ ^ 2 :=
    ((hu.polarize a).mul hn).integrable_of_hasCompactSupport (hc.polarize a).mul_right
  have hg : Integrable fun x ↦ (u x - polarize a u x) * ‖x‖ ^ 2 :=
    ((hu.sub (hu.polarize a)).mul hn).integrable_of_hasCompactSupport
      (hc.sub (hc.polarize a)).mul_right
  have hpair (x : E) : (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) =
      (u x - polarize a u x) * ‖x‖ ^ 2 +
        (u (mirror a x) - polarize a u (mirror a x)) * ‖mirror a x‖ ^ 2 := by
    rcases polarize_pair a u x with h | h <;> rw [h.1, h.2] <;> ring
  have hcomp : ∫ x, (u (mirror a x) - polarize a u (mirror a x)) * ‖mirror a x‖ ^ 2 =
      ∫ x, (u x - polarize a u x) * ‖x‖ ^ 2 :=
    (measurePreserving_mirror a).integral_comp (mirror a).toHomeomorph.measurableEmbedding
      fun x ↦ (u x - polarize a u x) * ‖x‖ ^ 2
  have hg' : Integrable fun x ↦
      (u (mirror a x) - polarize a u (mirror a x)) * ‖mirror a x‖ ^ 2 :=
    (measurePreserving_mirror a).integrable_comp_of_integrable hg
  simp only [hpair]
  rw [integral_add hg hg', hcomp]
  simp only [sub_mul]
  rw [integral_sub hi1 hi2, secondMoment, secondMoment]
  ring

/-- **Polarization does not increase the second moment** of a continuous function with compact
support. -/
theorem secondMoment_polarize_le (a : E) (hu : Continuous u) (hc : HasCompactSupport u) :
    secondMoment (polarize a u) ≤ secondMoment u := by
  have h := integral_nonneg (μ := (volume : Measure E))
    (f := fun x ↦ (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2))
    (secondMoment_gain_nonneg a u)
  rw [integral_secondMoment_gain a hu hc] at h
  linarith

/-- **Rigidity.** If polarization does not decrease the second moment of a continuous function
with compact support, the function is already polarized: `u (σ x) ≤ u x` whenever `x` is
closer to the origin than its mirror image `σ x`. -/
theorem le_of_secondMoment_le_secondMoment_polarize (hu : Continuous u) (hc : HasCompactSupport u)
    (h : secondMoment u ≤ secondMoment (polarize a u)) {x : E} (hx : ‖x‖ < ‖mirror a x‖) :
    u (mirror a x) ≤ u x := by
  have hn : Continuous fun x : E ↦ ‖x‖ ^ 2 := continuous_norm.pow 2
  have hD : Continuous fun x ↦ (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) :=
    (hu.sub (hu.polarize a)).mul (hn.sub (hn.comp (mirror a).continuous))
  have hDc : HasCompactSupport fun x ↦
      (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) :=
    (hc.sub (hc.polarize a)).mul_right
  have h0 : ∫ x, (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) = 0 := by
    have := secondMoment_polarize_le a hu hc
    rw [integral_secondMoment_gain a hu hc]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (secondMoment_gain_nonneg a u)
    (hD.integrable_of_hasCompactSupport hDc)).mp h0
  have hall : (u x - polarize a u x) * (‖x‖ ^ 2 - ‖mirror a x‖ ^ 2) = 0 :=
    congrFun ((hD.ae_eq_iff_eq volume continuous_zero).mp hae) x
  rw [polarize_of_le hx.le] at hall
  have hne : ‖x‖ ^ 2 - ‖mirror a x‖ ^ 2 ≠ 0 :=
    (sub_neg.mpr (pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero)).ne
  have hz : u x - max (u x) (u (mirror a x)) = 0 := by
    simpa [hne] using hall
  linarith [le_max_right (u x) (u (mirror a x))]

end Moment

end PDE.Analysis.Rearrangement

end

/-!
# A radial limit of iterated polarizations

A nonnegative Lipschitz function with compact support on `ℝⁿ` becomes radial and nonincreasing
in `|x|` in a limit of polarizations. Every quantity that polarization preserves, or does not
increase, then passes to a radial function. This is the symmetrization step of Talenti's proof of
the sharp Sobolev inequality. No explicit sequence of hyperplanes is given: the limit comes from
compactness. `PDE.Analysis.Rearrangement.PolyaSzego` passes integrals of the values and the
difference energies to the limit, and `PDE.Analysis.Rearrangement.SymmDecr` identifies it with the
symmetric decreasing rearrangement.

## Main results

* `lipClass L R M`: the `L`-Lipschitz functions with values in `[0, M]` that vanish outside the
  closed ball of radius `R`. On every normed group the class is compact for pointwise convergence
  (`isCompact_lipClass`), and on a proper one pointwise neighbourhoods are uniformly small on it
  (`exists_nhds_forall_abs_sub_le`).
* `Polarized u w`: `w` is obtained from `u` by finitely many polarizations.
* `exists_seq_polarized`, `exists_seq_polarized_tendsto`: on a proper real inner product space,
  every pointwise limit of iterated polarizations of a function of the class is a uniform, hence
  pointwise, limit of a sequence of iterated polarizations.
* `exists_radial_antitone`: on a finite-dimensional real inner product space, the closure of the
  iterated polarizations of a function of the class contains a function `v` with `v y ≤ v x`
  whenever `|x| ≤ |y|`.

## How it works

Polarization keeps the three properties that define `lipClass L R M` (`LipschitzWith.polarize`,
`polarize_eq_zero_of_lt`), so all iterated polarizations of `u` lie in the class. For pointwise
convergence the class is closed in the product of the intervals `[0, M]`, hence compact by
Tychonoff's theorem. On it pointwise convergence is uniform convergence, because the functions are
equi-Lipschitz and live on one compact ball.

So the closure of the iterated polarizations of `u` is compact, and the second moment
`∫ w(x) |x|² dx` is continuous on it (`continuousOn_secondMoment`). Take a point `v` of the
closure where the second moment is smallest. Polarizing `v` gives another point of the closure,
with a second moment that is not larger, hence equal. By the rigidity of the second moment
(`le_of_secondMoment_le_secondMoment_polarize`), `v (σ x) ≤ v x` whenever `x` is closer to the
origin than its mirror image `σ x`. Every pair of points with `|x| < |y|` is swapped by such a
reflection (`exists_mirror_eq`), so `v y ≤ v x`, and by continuity the same holds when
`|x| = |y|`.

## References

* F. Brock and A. Yu. Solynin, "An approach to symmetrization via polarization",
  *Trans. Amer. Math. Soc.* 352 (2000), 1759-1796: the rearrangement as a limit of iterated
  polarizations. <https://doi.org/10.1090/S0002-9947-99-02558-1>
-/

noncomputable section

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology

namespace PDE.Analysis.Rearrangement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ≥0} {R M : ℝ}
  {u v w : E → ℝ}

/-! ## The class of functions -/

/-- The functions on `E` that are `L`-Lipschitz, take values in `[0, M]` and vanish outside the
closed ball of radius `R`. -/
def lipClass (L : ℝ≥0) (R M : ℝ) : Set (E → ℝ) :=
  {w | LipschitzWith L w ∧ (∀ x, w x ∈ Icc 0 M) ∧ ∀ x, R < ‖x‖ → w x = 0}

omit [InnerProductSpace ℝ E] in
/-- The class is closed for pointwise convergence. -/
theorem isClosed_lipClass (L : ℝ≥0) (R M : ℝ) : IsClosed (lipClass (E := E) L R M) := by
  have h1 : IsClosed {w : E → ℝ | LipschitzWith L w} := isClosed_setOfPred_lipschitzWith L
  have h2 : IsClosed {w : E → ℝ | ∀ x, w x ∈ Icc 0 M} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_apply x)
  have h3 : IsClosed {w : E → ℝ | ∀ x, R < ‖x‖ → w x = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply x) continuous_const
  exact h1.inter (h2.inter h3)

omit [InnerProductSpace ℝ E] in
/-- The class is compact for pointwise convergence, by Tychonoff's theorem. -/
theorem isCompact_lipClass (L : ℝ≥0) (R M : ℝ) : IsCompact (lipClass (E := E) L R M) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_lipClass L R M)
    fun _ hw x _ ↦ hw.2.1 x

/-- Polarization maps the class to itself. -/
theorem polarize_mem_lipClass (a : E) (hw : w ∈ lipClass L R M) :
    polarize a w ∈ lipClass L R M :=
  ⟨hw.1.polarize a, polarize_mem hw.2.1 a,
    fun _ hx ↦ polarize_eq_zero_of_lt (fun x ↦ (hw.2.1 x).1) hw.2.2 a hx⟩

omit [InnerProductSpace ℝ E] in
/-- The functions of the class have compact support in a proper space. -/
theorem hasCompactSupport_of_mem_lipClass [ProperSpace E] (hw : w ∈ lipClass L R M) :
    HasCompactSupport w :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦
    hw.2.2 x (by simpa using hx)

omit [InnerProductSpace ℝ E] in
/-- **Pointwise convergence is uniform on the class.** Every function of the class has a
neighbourhood, for pointwise convergence, whose members in the class are uniformly within `ε`
of it. -/
theorem exists_nhds_forall_abs_sub_le [ProperSpace E] {w₀ : E → ℝ} (hw₀ : w₀ ∈ lipClass L R M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 w₀, ∀ w ∈ U, w ∈ lipClass L R M → ∀ x, |w x - w₀ x| ≤ ε := by
  set δ : ℝ := ε / (3 * (L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLδ : (L : ℝ) * δ ≤ ε / 3 := by
    have e : (L : ℝ) * δ = ε / 3 * (L / (L + 1)) := by
      rw [hδ]
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨F, -, hFfin, hF⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) R) hδ0
  refine ⟨⋂ y ∈ F, {w | |w y - w₀ y| < ε / 3}, ?_, fun w hwU hw x ↦ ?_⟩
  · refine (hFfin.isOpen_biInter fun y _ ↦ ?_).mem_nhds ?_
    · exact isOpen_lt ((continuous_apply y).sub continuous_const).abs continuous_const
    · simp only [mem_iInter, mem_ofPred_eq, sub_self, abs_zero]
      exact fun _ _ ↦ by positivity
  · by_cases hx : R < ‖x‖
    · rw [hw.2.2 x hx, hw₀.2.2 x hx, sub_self, abs_zero]
      exact hε.le
    · have hxB : x ∈ closedBall (0 : E) R := by simpa using not_lt.mp hx
      obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hxB)
      have hd : (L : ℝ) * dist x y ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_left (le_of_lt hxy) L.coe_nonneg).trans hLδ
      have h1 := (hw.1.dist_le_mul x y).trans hd
      have h2 := (hw₀.1.dist_le_mul x y).trans hd
      have h3 : |w y - w₀ y| < ε / 3 := by
        simp only [mem_iInter, mem_ofPred_eq] at hwU
        exact hwU y hyF
      rw [Real.dist_eq] at h1 h2
      calc |w x - w₀ x| ≤ |w x - w y| + |w y - w₀ x| := abs_sub_le _ _ _
        _ ≤ |w x - w y| + (|w y - w₀ y| + |w₀ y - w₀ x|) := by
          gcongr
          exact abs_sub_le _ _ _
        _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
          rw [abs_sub_comm (w₀ y)]
          gcongr
        _ = ε := by ring

/-! ## Iterated polarizations -/

/-- `Polarized u w`: the function `w` is obtained from `u` by finitely many polarizations. -/
inductive Polarized (u : E → ℝ) : (E → ℝ) → Prop
  /-- No polarization: `u` itself. -/
  | refl : Polarized u u
  /-- One more polarization, in the perpendicular bisector of `0` and `a`. -/
  | step {w : E → ℝ} (a : E) : Polarized u w → Polarized u (polarize a w)

/-- The iterated polarizations of a function of the class are in the class. -/
theorem Polarized.mem_lipClass (hu : u ∈ lipClass L R M) (h : Polarized u w) :
    w ∈ lipClass L R M := by
  induction h with
  | refl => exact hu
  | step a _ ih => exact polarize_mem_lipClass a ih

/-- The pointwise limits of iterated polarizations of a function of the class are in the
class. -/
theorem mem_lipClass_of_mem_closure (hu : u ∈ lipClass L R M)
    (hv : v ∈ closure {w | Polarized u w}) : v ∈ lipClass L R M :=
  closure_minimal (fun _ hw ↦ Polarized.mem_lipClass hu hw) (isClosed_lipClass L R M) hv

/-- The polarization of a pointwise limit of iterated polarizations is again one. -/
theorem polarize_mem_closure (a : E) (hv : v ∈ closure {w | Polarized u w}) :
    polarize a v ∈ closure {w | Polarized u w} := by
  have hS : polarize a '' {w | Polarized u w} ⊆ {w | Polarized u w} := by
    rintro _ ⟨w, hw, rfl⟩
    exact Polarized.step a hw
  exact closure_mono hS
    (image_closure_subset_closure_image (continuous_polarize a) ⟨v, hv, rfl⟩)

/-- **Uniform approximation.** A pointwise limit of iterated polarizations of a function of
the class is the uniform limit of a sequence of iterated polarizations. -/
theorem exists_seq_polarized [ProperSpace E] (hu : u ∈ lipClass L R M)
    (hv : v ∈ closure {w | Polarized u w}) :
    ∃ w : ℕ → E → ℝ, (∀ k, Polarized u (w k)) ∧ ∀ k x, |w k x - v x| ≤ 1 / (k + 1) := by
  have hvK := mem_lipClass_of_mem_closure hu hv
  have key (k : ℕ) : ∃ w, Polarized u w ∧ ∀ x, |w x - v x| ≤ 1 / (k + 1) := by
    obtain ⟨U, hU, hUv⟩ := exists_nhds_forall_abs_sub_le hvK (ε := 1 / (k + 1)) (by positivity)
    obtain ⟨w, hwU, hw⟩ := mem_closure_iff_nhds.mp hv U hU
    exact ⟨w, hw, hUv w hwU (hw.mem_lipClass hu)⟩
  choose w hw using key
  exact ⟨w, fun k ↦ (hw k).1, fun k ↦ (hw k).2⟩

/-- A pointwise limit of iterated polarizations of a function of the class is the pointwise
limit of a sequence of iterated polarizations. -/
theorem exists_seq_polarized_tendsto [ProperSpace E] (hu : u ∈ lipClass L R M)
    (hv : v ∈ closure {w | Polarized u w}) :
    ∃ w : ℕ → E → ℝ, (∀ k, Polarized u (w k)) ∧ ∀ x, Tendsto (fun k ↦ w k x) atTop (𝓝 (v x)) := by
  obtain ⟨w, hw, hwv⟩ := exists_seq_polarized hu hv
  refine ⟨w, hw, fun x ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.dist_eq]
  exact hwv k x

/-! ## The second moment on the class -/

section Moment

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Two functions of the class that are uniformly within `ε` have second moments within
`ε R² |B_R|`. -/
theorem abs_secondMoment_sub_le {w₀ : E → ℝ} (hw : w ∈ lipClass L R M) (hw₀ : w₀ ∈ lipClass L R M)
    {ε : ℝ} (h : ∀ x, |w x - w₀ x| ≤ ε) :
    |secondMoment w - secondMoment w₀| ≤ ε * R ^ 2 * volume.real (closedBall (0 : E) R) := by
  have hn : Continuous fun x : E ↦ ‖x‖ ^ 2 := continuous_norm.pow 2
  have hi {w : E → ℝ} (hw : w ∈ lipClass L R M) : Integrable fun x ↦ w x * ‖x‖ ^ 2 :=
    (hw.1.continuous.mul hn).integrable_of_hasCompactSupport
      (hasCompactSupport_of_mem_lipClass hw).mul_right
  have hz : ∀ x, x ∉ closedBall (0 : E) R → w x * ‖x‖ ^ 2 - w₀ x * ‖x‖ ^ 2 = 0 := by
    intro x hx
    have hx' : R < ‖x‖ := by simpa using hx
    rw [hw.2.2 x hx', hw₀.2.2 x hx']
    ring
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0)
  rw [secondMoment, secondMoment, ← integral_sub (hi hw) (hi hw₀),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun x hx ↦ ?_
  have hx' : ‖x‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
  calc ‖w x * ‖x‖ ^ 2 - w₀ x * ‖x‖ ^ 2‖ = |w x - w₀ x| * ‖x‖ ^ 2 := by
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) 2)]
    _ ≤ ε * R ^ 2 := mul_le_mul (h x) hx' (pow_nonneg (norm_nonneg x) 2) hε

/-- The second moment is continuous on the class, for pointwise convergence. -/
theorem continuousOn_secondMoment (L : ℝ≥0) (R M : ℝ) :
    ContinuousOn (secondMoment : (E → ℝ) → ℝ) (lipClass L R M) := by
  intro w₀ hw₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hB := measureReal_nonneg (μ := (volume : Measure E)) (s := closedBall (0 : E) R)
  set C : ℝ := R ^ 2 * volume.real (closedBall (0 : E) R) + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨U, hU, hUw⟩ := exists_nhds_forall_abs_sub_le hw₀ (div_pos hε hC0)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with w hwU hwK
  rw [Real.dist_eq]
  calc |secondMoment w - secondMoment w₀| ≤ ε / C * R ^ 2 * volume.real (closedBall (0 : E) R) :=
        abs_secondMoment_sub_le hwK hw₀ (hUw w hwU hwK)
    _ = ε * (R ^ 2 * volume.real (closedBall (0 : E) R) / C) := by ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one hC0]
        linarith
    _ = ε := mul_one ε

/-! ## The radial limit -/

/-- **A radial nonincreasing limit of iterated polarizations.** Let `u` be `L`-Lipschitz on a
finite-dimensional real inner product space, with values in `[0, M]`, and zero outside the
closed ball of radius `R`. Then some pointwise limit `v` of iterated polarizations of `u`
satisfies `v y ≤ v x` whenever `|x| ≤ |y|`. It is a point of the closure where the second
moment is smallest. -/
theorem exists_radial_antitone (hu : u ∈ lipClass L R M) :
    ∃ v ∈ closure {w | Polarized u w}, ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x := by
  have hsub : closure {w | Polarized u w} ⊆ lipClass L R M :=
    fun _ hv ↦ mem_lipClass_of_mem_closure hu hv
  obtain ⟨v, hv, hmin⟩ := ((isCompact_lipClass L R M).of_isClosed_subset isClosed_closure
    hsub).exists_isMinOn ⟨u, subset_closure Polarized.refl⟩
    ((continuousOn_secondMoment L R M).mono hsub)
  have hvK := hsub hv
  have hvc : Continuous v := hvK.1.continuous
  -- `v` is polarized with respect to every hyperplane
  have hpol (a x : E) (hx : ‖x‖ < ‖mirror a x‖) : v (mirror a x) ≤ v x :=
    le_of_secondMoment_le_secondMoment_polarize hvc (hasCompactSupport_of_mem_lipClass hvK)
      (hmin (polarize_mem_closure a hv)) hx
  have hlt (x y : E) (h : ‖x‖ < ‖y‖) : v y ≤ v x := by
    obtain ⟨a, rfl⟩ := exists_mirror_eq h.ne
    exact hpol a x h
  refine ⟨v, hv, fun x y hxy ↦ ?_⟩
  rcases hxy.eq_or_lt with heq | h
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero, norm_eq_zero] at heq
      rw [heq]
    -- push `y` slightly outwards and pass to the limit
    have hc : Tendsto (fun s : ℝ ↦ v ((1 + s) • y)) (𝓝[>] 0) (𝓝 (v y)) := by
      have hcont : Continuous fun s : ℝ ↦ v ((1 + s) • y) :=
        hvc.comp ((continuous_const.add continuous_id).smul continuous_const)
      have h0 := hcont.tendsto 0
      simp only [add_zero, one_smul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ hlt _ _ ?_)
    have hs0 : (0 : ℝ) < s := hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), heq]
    have := norm_pos_iff.mpr hy
    nlinarith
  · exact hlt x y h

/-! ## HLS supplement. Simultaneous radialization for a stable compact set of pairs. -/

theorem radial_of_min_polarized_moment {v : E → ℝ} (hvK : v ∈ lipClass L R M)
    (hmin : ∀ a, secondMoment v ≤ secondMoment (polarize a v)) :
    ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x := by
  have hvc : Continuous v := hvK.1.continuous
  -- `v` is polarized with respect to every hyperplane
  have hpol (a x : E) (hx : ‖x‖ < ‖mirror a x‖) : v (mirror a x) ≤ v x :=
    le_of_secondMoment_le_secondMoment_polarize hvc (hasCompactSupport_of_mem_lipClass hvK)
      (hmin a) hx
  have hlt (x y : E) (h : ‖x‖ < ‖y‖) : v y ≤ v x := by
    obtain ⟨a, rfl⟩ := exists_mirror_eq h.ne
    exact hpol a x h
  intro x y hxy
  rcases hxy.eq_or_lt with heq | h
  · rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero, norm_eq_zero] at heq
      rw [heq]
    -- push `y` slightly outwards and pass to the limit
    have hc : Tendsto (fun s : ℝ ↦ v ((1 + s) • y)) (𝓝[>] 0) (𝓝 (v y)) := by
      have hcont : Continuous fun s : ℝ ↦ v ((1 + s) • y) :=
        hvc.comp ((continuous_const.add continuous_id).smul continuous_const)
      have h0 := hcont.tendsto 0
      simp only [add_zero, one_smul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ hlt _ _ ?_)
    have hs0 : (0 : ℝ) < s := hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), heq]
    have := norm_pos_iff.mpr hy
    nlinarith
  · exact hlt x y h


/-- Minimize the sum of the two moments. A common reflection changes both at once.
The set K may encode prescribed norms and a lower bound on the objective. -/
theorem exists_radial_antitone_pair {L' : ℝ≥0} {R' M' : ℝ}
    {K : Set ((E → ℝ) × (E → ℝ))} (hK : IsCompact K) (hne : K.Nonempty)
    (h₁ : ∀ z ∈ K, z.1 ∈ lipClass L R M) (h₂ : ∀ z ∈ K, z.2 ∈ lipClass L' R' M')
    (hpol : ∀ z ∈ K, ∀ a, (polarize a z.1, polarize a z.2) ∈ K) :
    ∃ z ∈ K, (∀ x y, ‖x‖ ≤ ‖y‖ → z.1 y ≤ z.1 x) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → z.2 y ≤ z.2 x) := by
  have hc : ContinuousOn (fun z : (E → ℝ) × (E → ℝ) ↦
      secondMoment z.1 + secondMoment z.2) K :=
    ((continuousOn_secondMoment L R M).comp continuous_fst.continuousOn h₁).add
      ((continuousOn_secondMoment L' R' M').comp continuous_snd.continuousOn h₂)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hc
  have h₁z := h₁ z hz
  have h₂z := h₂ z hz
  have hsum (a : E) : secondMoment z.1 + secondMoment z.2 ≤
      secondMoment (polarize a z.1) + secondMoment (polarize a z.2) :=
    hmin (hpol z hz a)
  refine ⟨z, hz, radial_of_min_polarized_moment h₁z (fun a ↦ ?_),
    radial_of_min_polarized_moment h₂z (fun a ↦ ?_)⟩
  · have h := secondMoment_polarize_le a h₂z.1.continuous (hasCompactSupport_of_mem_lipClass h₂z)
    linarith only [hsum a, h]
  · have h := secondMoment_polarize_le a h₁z.1.continuous (hasCompactSupport_of_mem_lipClass h₁z)
    linarith only [hsum a, h]

end Moment

end PDE.Analysis.Rearrangement

end

#print axioms ConvexOn.map_add_map_add_sub_le
#print axioms ConvexOn.map_max_sub_max_add_map_min_sub_min_le
#print axioms Real.convexOn_abs_mul_rpow
#print axioms MeasureTheory.lintegral_le_of_sum_comp_le
#print axioms MeasureTheory.lintegral_eq_of_sum_comp_eq
#print axioms MeasureTheory.Measure.lintegral_comp_add_smul
#print axioms PDE.Analysis.Rearrangement.mirror
#print axioms PDE.Analysis.Rearrangement.mirror_apply
#print axioms PDE.Analysis.Rearrangement.mirror_mirror
#print axioms PDE.Analysis.Rearrangement.mirror_apply_eq
#print axioms PDE.Analysis.Rearrangement.mirror_apply_zero
#print axioms PDE.Analysis.Rearrangement.mirror_apply_self
#print axioms PDE.Analysis.Rearrangement.norm_mirror
#print axioms PDE.Analysis.Rearrangement.mirror_zero
#print axioms PDE.Analysis.Rearrangement.mirror_dist_sq
#print axioms PDE.Analysis.Rearrangement.dist_mirror_le
#print axioms PDE.Analysis.Rearrangement.dist_le_dist_mirror
#print axioms PDE.Analysis.Rearrangement.mirror_eq_self_of_norm_eq
#print axioms PDE.Analysis.Rearrangement.dist_mirror_left
#print axioms PDE.Analysis.Rearrangement.exists_mirror_eq
#print axioms PDE.Analysis.Rearrangement.measurePreserving_mirror
#print axioms PDE.Analysis.Rearrangement.polarize
#print axioms PDE.Analysis.Rearrangement.polarize_of_le
#print axioms PDE.Analysis.Rearrangement.polarize_of_lt
#print axioms PDE.Analysis.Rearrangement.polarize_mirror_of_le
#print axioms PDE.Analysis.Rearrangement.polarize_mirror_of_lt
#print axioms PDE.Analysis.Rearrangement.polarize_pair
#print axioms PDE.Analysis.Rearrangement.polarize_mem
#print axioms PDE.Analysis.Rearrangement.polarize_eq_zero_of_lt
#print axioms PDE.Analysis.Rearrangement.continuous_polarize
#print axioms Continuous.polarize
#print axioms HasCompactSupport.polarize
#print axioms LipschitzWith.polarize
#print axioms PDE.Analysis.Rearrangement.mirrorPow
#print axioms PDE.Analysis.Rearrangement.mirrorPow_true
#print axioms PDE.Analysis.Rearrangement.mirrorPow_false
#print axioms Measurable.polarize
#print axioms PDE.Analysis.Rearrangement.measurePreserving_mirrorPow
#print axioms PDE.Analysis.Rearrangement.lintegral_comp_polarize
#print axioms PDE.Analysis.Rearrangement.four_point_le
#print axioms PDE.Analysis.Rearrangement.nearWeight
#print axioms PDE.Analysis.Rearrangement.nearWeight_mirror_left
#print axioms PDE.Analysis.Rearrangement.nearWeight_mono
#print axioms PDE.Analysis.Rearrangement.measurable_nearWeight
#print axioms PDE.Analysis.Rearrangement.diffEnergy
#print axioms PDE.Analysis.Rearrangement.measurable_diffEnergy_integrand
#print axioms PDE.Analysis.Rearrangement.diffEnergy_polarize_le
#print axioms PDE.Analysis.Rearrangement.secondMoment_gain_nonneg
#print axioms PDE.Analysis.Rearrangement.secondMoment
#print axioms PDE.Analysis.Rearrangement.integral_secondMoment_gain
#print axioms PDE.Analysis.Rearrangement.secondMoment_polarize_le
#print axioms PDE.Analysis.Rearrangement.le_of_secondMoment_le_secondMoment_polarize
#print axioms PDE.Analysis.Rearrangement.lipClass
#print axioms PDE.Analysis.Rearrangement.isClosed_lipClass
#print axioms PDE.Analysis.Rearrangement.isCompact_lipClass
#print axioms PDE.Analysis.Rearrangement.polarize_mem_lipClass
#print axioms PDE.Analysis.Rearrangement.hasCompactSupport_of_mem_lipClass
#print axioms PDE.Analysis.Rearrangement.exists_nhds_forall_abs_sub_le
#print axioms PDE.Analysis.Rearrangement.Polarized
#print axioms PDE.Analysis.Rearrangement.Polarized.mem_lipClass
#print axioms PDE.Analysis.Rearrangement.mem_lipClass_of_mem_closure
#print axioms PDE.Analysis.Rearrangement.polarize_mem_closure
#print axioms PDE.Analysis.Rearrangement.exists_seq_polarized
#print axioms PDE.Analysis.Rearrangement.exists_seq_polarized_tendsto
#print axioms PDE.Analysis.Rearrangement.abs_secondMoment_sub_le
#print axioms PDE.Analysis.Rearrangement.continuousOn_secondMoment
#print axioms PDE.Analysis.Rearrangement.exists_radial_antitone
#print axioms PDE.Analysis.Rearrangement.radial_of_min_polarized_moment
#print axioms PDE.Analysis.Rearrangement.exists_radial_antitone_pair

