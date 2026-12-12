/-
SPDX-License-Identifier: Apache-2.0
Adapted from ai-pde/PDEResLib, a0a849d3ed170f556521e7d293d301fc1216fc84.
https://github.com/ai-pde/PDEResLib/tree/a0a849d3ed170f556521e7d293d301fc1216fc84/PDEResLib/Toolkit
See LICENSE-Apache-2.0.txt. Keep the license and attribution with redistributed copies.
Changes on 2026-12-13: combined the radial dependency (selected lines 1–129, 319–332,
593–601 of MeasureTheory/Integrals/RadialIntegrals.lean), HarmonicAnalysis/Potential/
MaximalFunction.lean and RieszPotentialLp.lean. Consolidated Mathlib imports, closed
sections, omitted module overviews and updated deprecated names for Lean 4.34.0-rc2.
Appended HLSScout bridges for real functions and HlsLean.Global.Exponents,
including the interior Hölder exponent for weighted tails.
-/
import HlsLean.GlobalUniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Set Metric Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- `∫₀ᴿ rᵇ dr = Rᵇ⁺¹ / (b + 1)` for `b > -1`, as a lower Lebesgue integral. -/
theorem lintegral_Ioo_rpow {b R : ℝ} (hb : -1 < b) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ b) = ENNReal.ofReal (R ^ (b + 1) / (b + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hb)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl hb), Real.zero_rpow (by linarith), sub_zero]

/-- `∫_R^∞ rᵇ dr = -Rᵇ⁺¹ / (b + 1)` for `b < -1` and `R > 0`, as a lower Lebesgue integral. -/
theorem lintegral_Ioi_rpow {b R : ℝ} (hb : b < -1) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ b) = ENNReal.ofReal (-(R ^ (b + 1) / (b + 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb hR)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => Real.rpow_nonneg (hR.trans hr).le _),
    integral_Ioi_rpow_of_lt hb hR, neg_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Polar coordinates** for radial functions (lower-integral version of Mathlib's
`integral_fun_norm_addHaar`): for an additive Haar measure `μ` on a nontrivial `E` of dimension
`n` and a measurable `f : ℝ → ℝ≥0∞`,
`∫ f(‖x‖) dμ = n μ(B(0,1)) ∫_{(0,∞)} rⁿ⁻¹ f(r) dr`. -/
theorem lintegral_fun_norm_addHaar [Nontrivial E] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * f r := by
  calc ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap (↑)) := by
        rw [lintegral_subtype_comap (μ := μ) (measurableSet_singleton _).compl
          (fun y : E => f ‖y‖),
          restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
        simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun x => f x.2.1)
    _ = μ.toSphere univ * ∫⁻ r, f r ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) := by
        have h := lintegral_prod (μ := μ.toSphere)
          (ν := Measure.volumeIoiPow (finrank ℝ E - 1)) (fun x => f x.2.1)
          (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable
        simp only at h
        rw [h, lintegral_const, mul_comm]
    _ = _ := by
        have h := lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
          (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (finrank ℝ E - 1))) (by fun_prop)
          (g := fun r => f r.1) (hf.comp measurable_subtype_coe)
        rw [Measure.toSphere_apply_univ, Measure.volumeIoiPow, h,
          ← lintegral_subtype_comap measurableSet_Ioi]
        rfl

/-- Polar coordinates for a power of the norm over a radial set `{x | ‖x‖ ∈ S}`:
`∫_{‖x‖ ∈ S} ‖x‖ᵇ dμ = n μ(B(0,1)) ∫_{(0,∞) ∩ S} rⁿ⁻¹⁺ᵇ dr`. -/
theorem setLIntegral_norm_preimage_rpow [Nontrivial E] {S : Set ℝ} (hS : MeasurableSet S)
    (b : ℝ) : ∫⁻ x in norm ⁻¹' S, ‖x‖ₑ ^ b ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi 0 ∩ S, ENNReal.ofReal (r ^ (finrank ℝ E - 1 + b)) := by
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hg : Measurable (S.indicator fun r : ℝ => ENNReal.ofReal r ^ b) :=
    (ENNReal.measurable_ofReal.pow_const b).indicator hS
  have h1 : (norm ⁻¹' S).indicator (fun x : E => ‖x‖ₑ ^ b) =
      fun x => S.indicator (fun r => ENNReal.ofReal r ^ b) ‖x‖ := by
    ext x; by_cases hx : ‖x‖ ∈ S <;> simp [indicator, hx]
  rw [← lintegral_indicator (measurable_norm hS), h1, lintegral_fun_norm_addHaar μ hg]
  simp_rw [← indicator_mul_right S (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ E - 1)))
    (fun r : ℝ => ENNReal.ofReal r ^ b)]
  rw [setLIntegral_indicator hS, inter_comm]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_Ioi.inter hS) fun r hr => ?_
  have hr0 : 0 < r := hr.1
  rw [ENNReal.ofReal_rpow_of_pos hr0, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one]

/-- `∫_{B(0,R)} ‖x‖ᵇ dμ = n Rⁿ⁺ᵇ / (n + b) · μ(B(0,1))` for `b > -n`, `R > 0`, `n = dim E`. -/
theorem lintegral_ball_norm_rpow [Nontrivial E] {b R : ℝ} (hb : -(finrank ℝ E : ℝ) < b)
    (hR : 0 < R) : ∫⁻ x in ball 0 R, ‖x‖ₑ ^ b ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ (finrank ℝ E + b) / (finrank ℝ E + b)) * μ (ball 0 1) := by
  have hset : ball (0 : E) R = norm ⁻¹' Iio R := by ext; simp
  rw [hset, setLIntegral_norm_preimage_rpow μ measurableSet_Iio, Ioi_inter_Iio,
    lintegral_Ioo_rpow (by linarith) hR, show (finrank ℝ E : ℝ) - 1 + b + 1 = finrank ℝ E + b by
    ring, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- `∫_{‖x‖ ≥ R} ‖x‖ᵇ dμ = n Rⁿ⁺ᵇ / (-(n + b)) · μ(B(0,1))` for `b < -n`, `R > 0`,
`n = dim E`. -/
theorem lintegral_compl_ball_norm_rpow [Nontrivial E] {b R : ℝ} (hb : b < -(finrank ℝ E : ℝ))
    (hR : 0 < R) : ∫⁻ x in (ball 0 R)ᶜ, ‖x‖ₑ ^ b ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ (finrank ℝ E + b) / -(finrank ℝ E + b)) *
        μ (ball 0 1) := by
  have hset : (ball (0 : E) R)ᶜ = norm ⁻¹' Ici R := by ext; simp
  rw [hset, setLIntegral_norm_preimage_rpow μ measurableSet_Ici,
    inter_eq_right.2 (Ici_subset_Ioi.2 hR), setLIntegral_congr Ioi_ae_eq_Ici.symm,
    lintegral_Ioi_rpow (by linarith) hR, show (finrank ℝ E : ℝ) - 1 + b + 1 = finrank ℝ E + b by
    ring, ← div_neg, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation of an integral over a ball: `∫_{B(x,R)} f(y - x) dμ(y) = ∫_{B(0,R)} f dμ`. -/
theorem setLIntegral_ball_norm_sub (f : E → ℝ≥0∞) (x : E) (R : ℝ) :
    ∫⁻ y in ball x R, f (y - x) ∂μ = ∫⁻ h in ball 0 R, f h ∂μ := by
  have hpre : (· - x) ⁻¹' ball (0 : E) R = ball x R := by ext y; simp [dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right μ x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight x) f _


end PDEResLib
end

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

section LayerCake

/-- `∫_{(0,∞)} 1_{s < a} p s^{p-1} ds = aᵖ` for every `a ∈ [0, ∞]` and `p > 0`. -/
theorem lintegral_Ioi_indicator_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator
      (fun s => ENNReal.ofReal (p * s ^ (p - 1))) s = a ^ p := by
  have key : ∀ g : ℝ, 0 < g →
      ∫⁻ s in Ioo 0 g, ENNReal.ofReal (p * s ^ (p - 1)) = ENNReal.ofReal (g ^ p) := by
    intro g hg
    simp_rw [ENNReal.ofReal_mul hp.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow (by linarith) hg,
      ← ENNReal.ofReal_mul hp.le, sub_add_cancel, mul_div_cancel₀ _ hp.ne']
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp only [ENNReal.ofReal_lt_top, ofPred_true, indicator_univ, ENNReal.top_rpow_of_pos hp]
    refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
    set g : ℝ := ((N : ℝ) + 1) ^ (1 / p)
    have hg : 0 < g := Real.rpow_pos_of_pos (by positivity) _
    calc (N : ℝ≥0∞) ≤ ENNReal.ofReal (g ^ p) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one,
            ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal]
          exact le_self_add
      _ = ∫⁻ s in Ioo 0 g, ENNReal.ofReal (p * s ^ (p - 1)) := (key g hg).symm
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
  obtain ⟨g, hg0, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ ENNReal.ofReal g = a :=
    ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha⟩
  rcases hg0.eq_or_lt with rfl | hg
  · simp [ENNReal.zero_rpow_of_pos hp]
  have hset : {s : ℝ | ENNReal.ofReal s < ENNReal.ofReal g} = Iio g := by
    ext s; simp [ENNReal.ofReal_lt_ofReal_iff hg]
  rw [hset, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio, key g hg,
    ENNReal.ofReal_rpow_of_nonneg hg.le hp.le]

variable {α : Type*} [MeasurableSpace α]

/-- **The layer-cake formula** for an a.e.-measurable `G : α → ℝ≥0∞` (which may take the value `∞`)
and `p > 0`: `∫ Gᵖ dν = ∫_{(0,∞)} ν{G > s} p s^{p-1} ds`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {ν : Measure α} [SFinite ν] {G : α → ℝ≥0∞}
    (hG : AEMeasurable G ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, G x ^ p ∂ν =
      ∫⁻ s in Ioi (0 : ℝ), ν {x | ENNReal.ofReal s < G x} * ENNReal.ofReal (p * s ^ (p - 1)) := by
  set G' := hG.mk G
  have hGG : G =ᵐ[ν] G' := hG.ae_eq_mk
  have hset : ∀ s : ℝ, ν {x | ENNReal.ofReal s < G x} = ν {x | ENNReal.ofReal s < G' x} :=
    fun s => measure_congr (hGG.mono fun x hx => by
      show (ENNReal.ofReal s < G x) = (ENNReal.ofReal s < G' x); rw [hx])
  simp_rw [hset]
  rw [lintegral_congr_ae (hGG.mono fun x hx => show G x ^ p = G' x ^ p by rw [hx])]
  have hG' : Measurable G' := hG.measurable_mk
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 1))
  have hφ : Measurable φ := by fun_prop
  calc ∫⁻ x, G' x ^ p ∂ν
      = ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s) ∂ν := by
        simp_rw [φ, lintegral_Ioi_indicator_rpow _ hp]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s ∂ν := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have hm : MeasurableSet {q : α × ℝ | ENNReal.ofReal q.2 < G' q.1} :=
          measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            (hG'.comp measurable_fst)
        exact (hφ.comp measurable_snd).indicator hm
    _ = _ := by
        refine lintegral_congr fun s => ?_
        have h : (fun x => {s : ℝ | ENNReal.ofReal s < G' x}.indicator φ s) =
            {x | ENNReal.ofReal s < G' x}.indicator fun _ => φ s := by
          ext x; simp [indicator_apply]
        rw [h, lintegral_indicator_const (measurableSet_lt measurable_const hG'), mul_comm]

end LayerCake

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The **centred maximal function** `M f (x) = sup_{r > 0} μ(B(x, r))⁻¹ ∫_{B(x, r)} f dμ` of
`f : E → ℝ≥0∞`, over the open balls of the norm of `E`. -/
def maximalFunction (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ

variable {μ}

omit [BorelSpace E] in
/-- `∫_{B(x,r)} f ≤ μ(B(x,r)) M f (x)` for `r > 0`. -/
theorem lintegral_ball_le_measure_mul_maximalFunction (f : E → ℝ≥0∞) (x : E) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in ball x r, f y ∂μ ≤ μ (ball x r) * maximalFunction μ f x := by
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in ball x r, f y ∂μ
      = μ (ball x r) * ((μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : 0 < r) => (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ)
          r hr

omit [BorelSpace E] in
/-- If `∫_{B(x,r)} f ≤ c μ(B(x,r))` for every `r > 0`, then `M f (x) ≤ c`. -/
theorem maximalFunction_le_of_forall {f : E → ℝ≥0∞} {x : E} {c : ℝ≥0∞}
    (h : ∀ r > 0, ∫⁻ y in ball x r, f y ∂μ ≤ c * μ (ball x r)) : maximalFunction μ f x ≤ c := by
  refine iSup₂_le fun r hr => ?_
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ ≤ (μ (ball x r))⁻¹ * (c * μ (ball x r)) := by
        gcongr; exact h r hr
    _ = c := by rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The maximal function only depends on the a.e. class of `f`. -/
theorem maximalFunction_congr_ae {f g : E → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    maximalFunction μ f = maximalFunction μ g := by
  ext x
  simp only [maximalFunction]
  congr! 4 with r hr
  exact lintegral_congr_ae (ae_restrict_of_ae h)

/-- **Lower semicontinuity** of the maximal function (for every `f`). -/
theorem lowerSemicontinuous_maximalFunction (f : E → ℝ≥0∞) :
    LowerSemicontinuous (maximalFunction μ f) := by
  intro x t ht
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 ht
  obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
  set I := ∫⁻ y in ball x r, f y ∂μ
  set ω := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  -- the mean of `f` over `B(x, r)`, with the measure of a larger ball in the denominator
  set m : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal (s ^ finrank ℝ E) * ω)⁻¹ * I
  have hm : Tendsto m (𝓝 r) (𝓝 (m r)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ?_)
    · refine Tendsto.inv (ENNReal.Tendsto.mul_const ?_ (Or.inr hωt))
      exact ENNReal.tendsto_ofReal ((continuous_pow _).tendsto r)
    · rw [Ne, ENNReal.inv_eq_zero]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
  have hmr : t < m r := by
    simpa [m, Measure.addHaar_ball_of_pos μ x hr0] using hr
  obtain ⟨s, hst, hrs⟩ := ((hm.eventually (lt_mem_nhds hmr)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] r)
  have hs0 : 0 < s := hr0.trans hrs
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrs)] with x' hx'
  have hsub : ball x r ⊆ ball x' s := by
    intro y hy
    rw [mem_ball] at hy hx' ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < r + (s - r) := add_lt_add hy (by rwa [dist_comm])
      _ = s := by ring
  refine hst.trans_le ?_
  calc m s ≤ (μ (ball x' s))⁻¹ * ∫⁻ y in ball x' s, f y ∂μ := by
        rw [Measure.addHaar_ball_of_pos μ x' hs0]
        exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ ≤ maximalFunction μ f x' :=
        le_iSup₂ (f := fun r (_ : 0 < r) => (μ (ball x' r))⁻¹ * ∫⁻ y in ball x' r, f y ∂μ) s hs0

/-- The maximal function is measurable (for every `f`). -/
theorem measurable_maximalFunction (f : E → ℝ≥0∞) : Measurable (maximalFunction μ f) :=
  (lowerSemicontinuous_maximalFunction f).measurable

/-- Weak type `(1, 1)` with the constant `τⁿ`, for every `τ > 3`. -/
private theorem mul_measure_lt_maximalFunction_le_of_three_lt (f : E → ℝ≥0∞) (t : ℝ≥0∞) {τ : ℝ}
    (hτ : 3 < τ) :
    t * μ {x | t < maximalFunction μ f x} ≤
      ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  set U := {x | t < maximalFunction μ f x}
  have hU : IsOpen U := (lowerSemicontinuous_maximalFunction f).isOpen_preimage t
  rw [hU.measure_eq_iSup_isCompact μ, ENNReal.mul_iSup]
  refine iSup_le fun K => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKU => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hK => ?_
  -- every point of `U` is the centre of a ball on which the mean of `f` exceeds `t`
  have hball : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ t * μ (ball x r) < ∫⁻ y in ball x r, f y ∂μ := by
    intro x hx
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 (show t < maximalFunction μ f x from hx)
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    refine ⟨r, hr0, ?_⟩
    rw [← ENNReal.div_eq_inv_mul, ENNReal.lt_div_iff_mul_lt (Or.inl (measure_ball_pos μ x hr0).ne')
      (Or.inl measure_ball_lt_top.ne)] at hr
    exact hr
  choose! r hr0 hr using hball
  obtain ⟨s, hsK, hKs⟩ := hK.elim_nhds_subcover (fun x => ball x (r x))
    fun x hx => ball_mem_nhds x (hr0 x (hKU hx))
  have hrR : ∀ a ∈ (s : Set E), r a ≤ ∑ x ∈ s, r x := fun a ha =>
    Finset.single_le_sum (fun x hx => (hr0 x (hKU (hsK x hx))).le) ha
  obtain ⟨u, hus, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (s : Set E) id r _ hrR τ hτ
  have hufin : u.Finite := s.finite_toSet.subset hus
  set u' := hufin.toFinset
  have hu' : ∀ b ∈ u', b ∈ s := fun b hb => hus (hufin.mem_toFinset.1 hb)
  have hτ0 : 0 ≤ τ := by linarith
  -- the enlarged balls have measure `τⁿ μ(B)`
  have hmeas : ∀ b ∈ u', μ (ball b (τ * r b)) =
      ENNReal.ofReal (τ ^ finrank ℝ E) * μ (ball b (r b)) :=
    fun b hb => by
      have hrb := hr0 b (hKU (hsK b (hu' b hb)))
      rw [Measure.addHaar_ball_of_pos μ b (mul_pos (by linarith) hrb),
        Measure.addHaar_ball_of_pos μ b hrb, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  calc t * μ K ≤ t * μ (⋃ b ∈ u', ball b (τ * r b)) := by
        gcongr
        intro y hy
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hKs hy)
        obtain ⟨b, hbu, hab⟩ := hcov a ha
        exact mem_iUnion₂.2 ⟨b, hufin.mem_toFinset.2 hbu, hab hya⟩
    _ ≤ t * ∑ b ∈ u', μ (ball b (τ * r b)) := by gcongr; exact measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (τ ^ finrank ℝ E) * ∑ b ∈ u', t * μ (ball b (r b)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hmeas b hb]; ring
    _ ≤ ENNReal.ofReal (τ ^ finrank ℝ E) * ∑ b ∈ u', ∫⁻ y in ball b (r b), f y ∂μ := by
        gcongr with b hb
        exact (hr b (hKU (hsK b (hu' b hb)))).le
    _ = ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ y in ⋃ b ∈ u', ball b (r b), f y ∂μ := by
        rw [lintegral_biUnion_finset _ (fun b _ => measurableSet_ball)]
        intro a ha b hb hab
        exact hdisj (hufin.mem_toFinset.1 ha) (hufin.mem_toFinset.1 hb) hab
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- **Weak type `(1, 1)` of the maximal function**: `t · μ{M f > t} ≤ 3ⁿ ∫ f` for every
`f : E → ℝ≥0∞` (not necessarily measurable) and every `t`, `n = dim E`. -/
theorem mul_measure_lt_maximalFunction_le (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < maximalFunction μ f x} ≤ 3 ^ finrank ℝ E * ∫⁻ x, f x ∂μ := by
  have hlim : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ) (𝓝[>] 3)
      (𝓝 (ENNReal.ofReal (3 ^ finrank ℝ E) * ∫⁻ x, f x ∂μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    exact (ENNReal.tendsto_ofReal ((continuous_pow _).tendsto 3)).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ =>
    mul_measure_lt_maximalFunction_le_of_three_lt f t (μ := μ) hτ)
  rwa [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h

omit [BorelSpace E] in
/-- `M f ≤ M (f 1_{f > s}) + s`. -/
theorem maximalFunction_le_add {f : E → ℝ≥0∞} (s : ℝ≥0∞) (x : E) :
    maximalFunction μ f x ≤ maximalFunction μ ({y | s < f y}.indicator f) x + s := by
  refine maximalFunction_le_of_forall fun r hr => ?_
  calc ∫⁻ y in ball x r, f y ∂μ ≤ ∫⁻ y in ball x r, ({y | s < f y}.indicator f y + s) ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : s < f y
        · rw [indicator_of_mem (show y ∈ {y | s < f y} from hy)]; exact le_self_add
        · exact (not_lt.1 hy).trans le_add_self
    _ = ∫⁻ y in ball x r, {y | s < f y}.indicator f y ∂μ + s * μ (ball x r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ maximalFunction μ ({y | s < f y}.indicator f) x * μ (ball x r) + s * μ (ball x r) := by
        gcongr
        rw [mul_comm]
        exact lintegral_ball_le_measure_mul_maximalFunction _ x hr
    _ = _ := by ring

/-- The good-λ form of the weak type: `μ{M f > 2s} ≤ 3ⁿ s⁻¹ ∫_{f > s} f`. -/
private theorem measure_lt_maximalFunction_div_two_le (f : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * μ {x | s < maximalFunction μ f x / 2} ≤
      3 ^ finrank ℝ E * ∫⁻ x, {y | s < f y}.indicator f x ∂μ := by
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) (mul_measure_lt_maximalFunction_le _ s)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  have h2 : s * 2 < maximalFunction μ f x := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at hx
  by_contra hle
  have := (maximalFunction_le_add (μ := μ) (f := f) s x).trans (add_le_add (not_lt.1 hle) le_rfl)
  rw [← two_mul, mul_comm] at this
  exact absurd (h2.trans_le this) (lt_irrefl _)

omit [BorelSpace E] in
/-- Tonelli for the strong-type bound: `∫_{(0,∞)} (∫_{g > s} g) p s^{p-2} ds = p/(p-1) ∫ gᵖ`. -/
private theorem lintegral_Ioi_lintegral_indicator_mul {g : E → ℝ≥0∞} (hg : Measurable g) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) *
      ENNReal.ofReal (p * s ^ (p - 2)) = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  set c : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 2))
  have hc : Measurable c := by fun_prop
  have hm : MeasurableSet {q : E × ℝ | ENNReal.ofReal q.2 < g q.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
  calc ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s
      = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, g x * {s : ℝ | ENNReal.ofReal s < g x}.indicator c s ∂μ := by
        refine lintegral_congr fun s => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        by_cases h : ENNReal.ofReal s < g x <;> simp [indicator, h, c]
    _ = ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ), g x * {s : ℝ | ENNReal.ofReal s < g x}.indicator c s) ∂μ := by
        refine (lintegral_lintegral_swap (Measurable.aemeasurable ?_)).symm
        exact (hg.comp measurable_fst).mul ((hc.comp measurable_snd).indicator hm)
    _ = ∫⁻ x, g x * (ENNReal.ofReal (p / (p - 1)) * g x ^ (p - 1)) ∂μ := by
        refine lintegral_congr fun x => ?_
        have hind : ∀ s : ℝ, {s : ℝ | ENNReal.ofReal s < g x}.indicator c s =
            ENNReal.ofReal (p / (p - 1)) * {s : ℝ | ENNReal.ofReal s < g x}.indicator
              (fun s => ENNReal.ofReal ((p - 1) * s ^ (p - 1 - 1))) s := fun s => by
          by_cases h : ENNReal.ofReal s < g x
          · simp only [indicator, mem_ofPred_eq, h, ite_true, c]
            rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hp1.le), ← mul_assoc,
              div_mul_cancel₀ _ hp1.ne', show p - 1 - 1 = p - 2 by ring]
          · simp [indicator, h]
        rw [lintegral_const_mul _ (hc.indicator (measurableSet_lt ENNReal.measurable_ofReal
          measurable_const))]
        simp_rw [hind]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_indicator_rpow _ hp1]
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have h : g x ^ p = g x * g x ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
        rw [h]; ring

/-- **Strong type `(p, p)` of the maximal function** (maximal theorem): for `1 < p < ∞` and
a.e.-measurable `f : E → ℝ≥0∞`, `∫ (M f)ᵖ ≤ 2ᵖ 3ⁿ p/(p-1) ∫ fᵖ`, `n = dim E`. -/
theorem lintegral_maximalFunction_rpow_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, f x ^ p ∂μ := by
  rw [maximalFunction_congr_ae hf.ae_eq_mk,
    lintegral_congr_ae (hf.ae_eq_mk.mono fun x hx => show f x ^ p = hf.mk f x ^ p by rw [hx])]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hp0 : 0 < p := by linarith
  set G : E → ℝ≥0∞ := fun x => maximalFunction μ g x / 2
  have hG : Measurable G := (measurable_maximalFunction g).div_const 2
  have hMG : ∀ x, maximalFunction μ g x ^ p = 2 ^ p * G x ^ p := fun x => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_div_cancel two_ne_zero
      ENNReal.ofNat_ne_top]
  simp_rw [hMG]
  rw [lintegral_const_mul _ (hG.pow_const p), mul_assoc, mul_assoc]
  gcongr
  rw [lintegral_rpow_eq_lintegral_meas_lt hG.aemeasurable hp0]
  set c : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (p * s ^ (p - 2))
  -- the level sets of `M g / 2`
  have hlevel : ∀ s ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal s < G x} * ENNReal.ofReal
      (p * s ^ (p - 1)) ≤ 3 ^ finrank ℝ E *
        ((∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have hsplit : ENNReal.ofReal (p * s ^ (p - 1)) = ENNReal.ofReal s * c s := by
      rw [← ENNReal.ofReal_mul hs0.le]
      congr 1
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hs0.ne']
      ring
    rw [hsplit]
    calc μ {x | ENNReal.ofReal s < G x} * (ENNReal.ofReal s * c s)
        = ENNReal.ofReal s * μ {x | ENNReal.ofReal s < G x} * c s := by ring
      _ ≤ 3 ^ finrank ℝ E * (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) * c s :=
          mul_le_mul' (measure_lt_maximalFunction_div_two_le (μ := μ) g _) le_rfl
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Ioi hlevel).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioi_lintegral_indicator_mul hg hp]

end PDEResLib

end

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The **Riesz potential** of order `α`, `I_α f (x) = ∫ ‖x - y‖^{α-n} f(y) dμ(y)` (`n = dim E`),
of `f : E → ℝ≥0∞`. The kernel is the `ℝ≥0∞`-power, `∞` on the diagonal for `α < n`. -/
def rieszPotential (α : ℝ) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ

/-- The constant of the Hardy–Littlewood–Sobolev inequality for `I_α : Lᵖ → L^q`,
`1/q = 1/p - α/n`:
`(n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) · (2ᵖ 3ⁿ p/(p-1))^{1/p - α/n}`,
`ω = μ(B(0,1))`, `n = dim E`. -/
def rieszPotentialConst (α p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) +
    (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) * μ (ball (0 : E) 1)) ^
      ((p - 1) / p)) *
    (2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1))) ^ (1 / p - α / finrank ℝ E)

variable {μ}

omit [BorelSpace E] in
/-- The constant of the Hardy–Littlewood–Sobolev inequality is finite for `p > 1`, `αp < n`. -/
theorem rieszPotentialConst_lt_top {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E) : rieszPotentialConst μ α p < ⊤ := by
  have hn : (0 : ℝ) < finrank ℝ E := by nlinarith
  have hq : 0 ≤ 1 / p - α / finrank ℝ E := by
    rw [sub_nonneg, div_le_div_iff₀ hn (by linarith)]; linarith
  refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    measure_ball_lt_top, ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)⟩)
    (ENNReal.rpow_lt_top_of_nonneg hq ?_)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (by simp)) ENNReal.ofReal_ne_top
  exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)

/-- The Riesz potential of a measurable function is measurable. -/
theorem measurable_rieszPotential {α : ℝ} {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rieszPotential μ α f) :=
  Measurable.lintegral_prod_right' (f := fun q : E × E => ‖q.1 - q.2‖ₑ ^ (α - finrank ℝ E) * f q.2)
    (((measurable_fst.sub measurable_snd).enorm.pow_const _).mul (hf.comp measurable_snd))

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The Riesz potential only depends on the a.e. class of `f`. -/
theorem rieszPotential_congr_ae {α : ℝ} {f g : E → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    rieszPotential μ α f = rieszPotential μ α g := by
  ext x
  exact lintegral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- The Riesz potential of an a.e.-measurable function is measurable. -/
theorem measurable_rieszPotential_of_aemeasurable {α : ℝ} {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) : Measurable (rieszPotential μ α f) := by
  rw [rieszPotential_congr_ae hf.ae_eq_mk]
  exact measurable_rieszPotential hf.measurable_mk

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The Riesz potential of an a.e. vanishing function vanishes. -/
theorem rieszPotential_eq_zero_of_ae_eq_zero {α : ℝ} {f : E → ℝ≥0∞} (h : f =ᵐ[μ] 0) (x : E) :
    rieszPotential μ α f x = 0 := by
  rw [rieszPotential_congr_ae h]; simp [rieszPotential]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation of an integral over the complement of a ball:
`∫_{B(x,R)ᶜ} F(y - x) dμ(y) = ∫_{B(0,R)ᶜ} F dμ`. -/
theorem setLIntegral_compl_ball_comp_sub (F : E → ℝ≥0∞) (x : E) (R : ℝ) :
    ∫⁻ y in (ball x R)ᶜ, F (y - x) ∂μ = ∫⁻ z in (ball 0 R)ᶜ, F z ∂μ := by
  have hpre : (· - x) ⁻¹' (ball (0 : E) R)ᶜ = (ball x R)ᶜ := by ext y; simp [dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right μ x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight x) F _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The superlevel sets of the truncated kernel are balls: for `b < 0`, `R > 0` and `s > 0`,
`{y ∈ B(x, R) | ‖x - y‖ᵇ > s} = B(x, min R (s^{1/b}))`. -/
theorem ball_inter_setOf_lt_rpow {b R s : ℝ} (hb : b < 0) (hR : 0 < R) (hs : 0 < s) (x : E) :
    ball x R ∩ {y | ENNReal.ofReal s < ‖x - y‖ₑ ^ b} = ball x (min R (s ^ (1 / b))) := by
  have hsb : 0 < s ^ (1 / b) := Real.rpow_pos_of_pos hs _
  ext y
  simp only [mem_inter_iff, mem_ball, mem_ofPred_eq, lt_min_iff]
  rcases eq_or_ne y x with rfl | hyx
  · simp [ENNReal.zero_rpow_of_neg hb, hR, Real.rpow_pos_of_pos hs]
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
  have hdist : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [hdist, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hd _)]
  have hs' : s = (s ^ (1 / b)) ^ b := by
    rw [one_div, Real.rpow_inv_rpow hs.le hb.ne]
  conv_lhs => rw [hs', Real.rpow_lt_rpow_iff_of_neg hsb hd hb]

/-- **The layer-cake decomposition of the truncated kernel**: for `α < n`, `R > 0` and measurable
`g`, `∫_{B(x,R)} ‖x-y‖^{α-n} g(y) dμ(y) = ∫_{(0,∞)} ∫_{B(x, ρ(s))} g dμ ds` with
`ρ(s) = min R (s^{1/(α-n)})`. -/
theorem lintegral_ball_rpow_mul_eq {α : ℝ} (hα : α < finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {g : E → ℝ≥0∞} (hg : Measurable g) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * g y ∂μ =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in ball x (min R (s ^ (1 / (α - finrank ℝ E)))), g y ∂μ := by
  set b : ℝ := α - finrank ℝ E
  have hb : b < 0 := by simp only [b]; linarith
  set k : E → ℝ≥0∞ := fun y => ‖x - y‖ₑ ^ b
  have hk : Measurable k := (measurable_const.sub measurable_id).enorm.pow_const _
  have hk1 : ∀ y, ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < k y}.indicator 1 s = k y :=
    fun y => by
      have := lintegral_Ioi_indicator_rpow (k y) one_pos
      simp only [sub_self, Real.rpow_zero, mul_one, ENNReal.ofReal_one, ENNReal.rpow_one] at this
      exact this
  have hm : MeasurableSet {q : E × ℝ | ENNReal.ofReal q.2 < k q.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hk.comp measurable_fst)
  calc ∫⁻ y in ball x R, k y * g y ∂μ
      = ∫⁻ y in ball x R, (∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < k y}.indicator (fun _ => g y) s) ∂μ := by
        refine lintegral_congr fun y => ?_
        calc k y * g y = (∫⁻ s in Ioi (0 : ℝ),
              {s : ℝ | ENNReal.ofReal s < k y}.indicator 1 s) * g y := by rw [hk1 y]
          _ = _ := by
            rw [← lintegral_mul_const _ (measurable_one.indicator
              (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
            refine lintegral_congr fun s => ?_
            by_cases h : ENNReal.ofReal s < k y <;> simp [indicator, h]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in ball x R,
          {s : ℝ | ENNReal.ofReal s < k y}.indicator (fun _ => g y) s ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have : Function.uncurry (fun y s => {s : ℝ | ENNReal.ofReal s < k y}.indicator
            (fun _ => g y) s) = {q : E × ℝ | ENNReal.ofReal q.2 < k q.1}.indicator
              (fun q => g q.1) := by
          ext ⟨y, s⟩; simp [indicator]
        rw [this]
        exact (hg.comp measurable_fst).indicator hm
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h : (fun y => {s : ℝ | ENNReal.ofReal s < k y}.indicator (fun _ => g y) s) =
            {y | ENNReal.ofReal s < k y}.indicator g := by
          ext y; simp [indicator]
        simp only [h]
        rw [setLIntegral_indicator (measurableSet_lt measurable_const hk), inter_comm,
          ball_inter_setOf_lt_rpow hb hR hs x]

/-- `∫_{B(x,R)} ‖x - y‖^{α-n} dμ(y) = n R^α ω / α` for `0 < α`, `R > 0`, `n = dim E ≥ 1`. -/
theorem setLIntegral_ball_enorm_sub_rpow [Nontrivial E] {α : ℝ} (hα0 : 0 < α) {R : ℝ}
    (hR : 0 < R) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) := by
  simp_rw [enorm_sub_rev x]
  rw [setLIntegral_ball_norm_sub μ (fun z => ‖z‖ₑ ^ (α - finrank ℝ E)) x R,
    lintegral_ball_norm_rpow μ (by linarith) hR, add_sub_cancel]

/-- **The near part of the kernel**: for `0 < α < n`, `R > 0` and a.e.-measurable `f`,
`∫_{B(x,R)} ‖x - y‖^{α-n} f(y) dμ(y) ≤ n R^α ω / α · M f (x)`. -/
theorem lintegral_ball_rpow_mul_le_maximalFunction {α : ℝ} (hα0 : 0 < α)
    (hα : α < finrank ℝ E) {R : ℝ} (hR : 0 < R) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * maximalFunction μ f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hα0.trans hα)
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ =
      ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * g y ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae (hf.ae_eq_mk.mono fun y hy => by simp only [hy]; rfl))
  rw [hfg, maximalFunction_congr_ae hf.ae_eq_mk, lintegral_ball_rpow_mul_eq hα hR hg x]
  set M := maximalFunction μ g x
  calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in ball x (min R (s ^ (1 / (α - finrank ℝ E)))), g y ∂μ
      ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in ball x (min R (s ^ (1 / (α - finrank ℝ E)))),
          (fun _ => M) y ∂μ := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        rw [setLIntegral_const, mul_comm]
        exact lintegral_ball_le_measure_mul_maximalFunction g x
          (lt_min hR (Real.rpow_pos_of_pos hs _))
    _ = ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * M ∂μ :=
        (lintegral_ball_rpow_mul_eq hα hR measurable_const x).symm
    _ = (∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ) * M :=
        lintegral_mul_const _ ((measurable_const.sub measurable_id).enorm.pow_const _)
    _ = _ := by rw [setLIntegral_ball_enorm_sub_rpow hα0 hR x]

/-- **The far part of the kernel**: for `1 < p`, `α p < n`, `R > 0` and a.e.-measurable `f`,
`∫_{B(x,R)ᶜ} ‖x - y‖^{α-n} f(y) dμ(y) ≤ (n (p-1) ω / (n - α p))^{(p-1)/p} R^{α - n/p} ‖f‖_{Lᵖ}`
(Hölder's inequality). -/
theorem lintegral_compl_ball_rpow_mul_le {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ≤
      (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) * μ (ball (0 : E) 1)) ^
        ((p - 1) / p) * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) *
          (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hnαp : 0 < n - α * p := by linarith
  have hn : 0 < n := by nlinarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn_def] at hn; exact_mod_cast hn)
  set p' : ℝ := p.conjExponent
  have hp' : p' = p / (p - 1) := rfl
  have hconj : p'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  set b : ℝ := α - n
  have hbp : b * p' < -n := by
    rw [hp', ← mul_div_assoc, div_lt_iff₀ hp1]; simp only [b]; nlinarith
  have hk : AEMeasurable (fun y => ‖x - y‖ₑ ^ b) (μ.restrict (ball x R)ᶜ) :=
    ((measurable_const.sub measurable_id).enorm.pow_const _).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x R)ᶜ) hconj hk hf.restrict
  simp only [Pi.mul_apply] at hH
  -- the kernel integral
  have hK : ∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ b) ^ p' ∂μ =
      ENNReal.ofReal (n * R ^ (n + b * p') / -(n + b * p')) * μ (ball (0 : E) 1) := by
    simp_rw [← ENNReal.rpow_mul, enorm_sub_rev x]
    rw [setLIntegral_compl_ball_comp_sub (fun z => ‖z‖ₑ ^ (b * p')) x R,
      lintegral_compl_ball_norm_rpow μ hbp hR]
  have he : n + b * p' = -((n - α * p) / (p - 1)) := by
    simp only [b, hp']; field_simp; ring
  have hK' : ENNReal.ofReal (n * R ^ (n + b * p') / -(n + b * p')) * μ (ball (0 : E) 1) =
      ENNReal.ofReal (n * (p - 1) / (n - α * p)) * μ (ball (0 : E) 1) *
        ENNReal.ofReal (R ^ (n + b * p')) := by
    rw [mul_comm _ (ENNReal.ofReal (R ^ _)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [he, neg_neg]; field_simp
  have hexp : 1 / p' = (p - 1) / p := by rw [hp']; field_simp
  have hR' : ENNReal.ofReal (R ^ (n + b * p')) ^ ((p - 1) / p) =
      ENNReal.ofReal (R ^ (α - n / p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hR.le, he]
    congr 2
    field_simp
    ring
  calc ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ b * f y ∂μ
      ≤ (∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ b) ^ p' ∂μ) ^ (1 / p') *
          (∫⁻ y in (ball x R)ᶜ, f y ^ p ∂μ) ^ (1 / p) := hH
    _ ≤ (∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ b) ^ p' ∂μ) ^ (1 / p') *
          (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [hK, hK', hexp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hR']

omit [BorelSpace E] in
/-- A function vanishing a.e. on every ball around `x` vanishes a.e. -/
private theorem ae_eq_zero_of_maximalFunction_eq_zero {f : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    {x : E} (h : maximalFunction μ f x = 0) : f =ᵐ[μ] 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ y ∂μ.restrict (ball x (k + 1)), f y = 0 := fun k => by
    have h0 := lintegral_ball_le_measure_mul_maximalFunction (μ := μ) f x
      (r := k + 1) (by positivity)
    rw [h, mul_zero, nonpos_iff_eq_zero] at h0
    exact (lintegral_eq_zero_iff' hf.restrict).1 h0
  have := (ae_restrict_iUnion_iff (fun k : ℕ => ball x (k + 1)) (fun y => f y = 0)).2 hk
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- `∫ fᵖ = 0` forces `f = 0` a.e. (`p > 0`). -/
private theorem ae_eq_zero_of_lintegral_rpow_eq_zero {f : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 0 < p) (h : ∫⁻ y, f y ^ p ∂μ = 0) : f =ᵐ[μ] 0 := by
  filter_upwards [(lintegral_eq_zero_iff' (hf.pow_const p)).1 h] with y hy
  simpa [ENNReal.rpow_eq_zero_iff, hp, not_lt.2 hp.le] using hy

/-- **Hedberg's pointwise inequality**: for `0 < α`, `1 < p`, `α p < n` and a.e.-measurable
`f : E → ℝ≥0∞`,
`I_α f (x) ≤ (n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) (∫ fᵖ)^{α/n} (M f (x))^{1 - αp/n}`,
`ω = μ(B(0,1))`. Note `(∫ fᵖ)^{α/n} = ‖f‖_{Lᵖ}^{αp/n}`. -/
theorem rieszPotential_le_mul_maximalFunction_rpow {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    rieszPotential μ α f x ≤
      (ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) +
        (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) *
          μ (ball (0 : E) 1)) ^ ((p - 1) / p)) *
        (∫⁻ y, f y ^ p ∂μ) ^ (α / finrank ℝ E) *
          maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hp0 : 0 < p := by linarith
  have hn : 0 < n := by nlinarith
  have hα : α < n := by nlinarith
  set ω := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  set A := ENNReal.ofReal (n / α) * ω
  set B := (ENNReal.ofReal (n * (p - 1) / (n - α * p)) * ω) ^ ((p - 1) / p)
  set θ : ℝ := α * p / n
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one hn]; exact hαp
  set J := ∫⁻ y, f y ^ p ∂μ
  set M := maximalFunction μ f x
  -- degenerate cases
  rcases eq_or_ne J 0 with hJ | hJ
  · rw [rieszPotential_eq_zero_of_ae_eq_zero (ae_eq_zero_of_lintegral_rpow_eq_zero hf hp0 hJ) x]
    exact bot_le
  rcases eq_or_ne M 0 with hM | hM
  · rw [rieszPotential_eq_zero_of_ae_eq_zero (ae_eq_zero_of_maximalFunction_eq_zero hf hM) x]
    exact bot_le
  have hA0 : A + B ≠ 0 := by
    refine (add_pos_of_pos_of_nonneg ?_ bot_le).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos hn hα0)).ne' hω0
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hM, sub_pos.2 hθ1, hθ1.le]
  have hJθ : J ^ (α / n) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hJ, div_pos hα0 hn, (div_pos hα0 hn).le]
  rcases eq_or_ne J ⊤ with hJt | hJt
  · rw [hJt, ENNReal.top_rpow_of_pos (div_pos hα0 hn), ENNReal.mul_top hA0,
      ENNReal.top_mul hMθ]
    exact le_top
  rcases eq_or_ne M ⊤ with hMt | hMt
  · rw [hMt, ENNReal.top_rpow_of_pos (sub_pos.2 hθ1), ENNReal.mul_top (mul_ne_zero hA0 hJθ)]
    exact le_top
  -- the near/far splitting at every radius
  have hsplit : ∀ R : ℝ, 0 < R → rieszPotential μ α f x ≤
      A * (ENNReal.ofReal (R ^ α) * M) + B * (ENNReal.ofReal (R ^ (α - n / p)) * J ^ (1 / p)) := by
    intro R hR
    rw [rieszPotential, ← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := R))]
    refine add_le_add ((lintegral_ball_rpow_mul_le_maximalFunction hα0 hα hR hf x).trans
      (le_of_eq ?_)) ((lintegral_compl_ball_rpow_mul_le hα0 hp hαp hR hf x).trans (le_of_eq ?_))
    · simp only [A]
      rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg hn.le hα0.le)]
      ring
    · ring
  -- the optimal radius
  set m := M.toReal
  set j := J.toReal
  have hm : 0 < m := ENNReal.toReal_pos hM hMt
  have hj : 0 < j := ENNReal.toReal_pos hJ hJt
  set ν : ℝ := j ^ (1 / p)
  have hν : 0 < ν := Real.rpow_pos_of_pos hj _
  have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMt).symm
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJt).symm
  have hJν : J ^ (1 / p) = ENNReal.ofReal ν := by
    rw [hJj, ENNReal.ofReal_rpow_of_pos hj]
  have hJθ' : J ^ (α / n) = ENNReal.ofReal (ν ^ θ) := by
    rw [hJj, ENNReal.ofReal_rpow_of_pos hj, ← Real.rpow_mul hj.le]
    congr 2
    simp only [θ]; field_simp
  have hMθ' : M ^ (1 - θ) = ENNReal.ofReal (m ^ (1 - θ)) := by
    rw [hMm, ENNReal.ofReal_rpow_of_pos hm]
  set R : ℝ := (ν / m) ^ (p / n)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hν hm) _
  have hX : ν ^ θ * m ^ (1 - θ) = R ^ α * m := by
    rw [← Real.rpow_mul (div_pos hν hm).le, Real.div_rpow hν.le hm.le, Real.rpow_sub hm,
      Real.rpow_one, show p / n * α = θ by simp only [θ]; ring]
    ring
  have hY : ν ^ θ * m ^ (1 - θ) = R ^ (α - n / p) * ν := by
    rw [← Real.rpow_mul (div_pos hν hm).le, show p / n * (α - n / p) = θ - 1 by
      simp only [θ]; field_simp, Real.div_rpow hν.le hm.le, Real.rpow_sub hm,
      Real.rpow_sub hν, Real.rpow_sub hm]
    simp only [Real.rpow_one]
    field_simp
  refine (hsplit R hR).trans (le_of_eq ?_)
  rw [hJν, hMm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← hX, ← hY, hJθ', ENNReal.ofReal_rpow_of_pos hm,
    ENNReal.ofReal_mul (Real.rpow_nonneg hν.le θ)]
  ring

/-- **The Hardy–Littlewood–Sobolev inequality** (strong type `(p, q)`), integral form: for
`0 < α < n`, `1 < p`, `q > 0` with `1/q = 1/p - α/n` and a.e.-measurable `f : E → ℝ≥0∞`,
`∫ (I_α f)^q ≤ C^q (∫ fᵖ)^{q/p}`, `C = rieszPotentialConst μ α p`. -/
theorem lintegral_rieszPotential_rpow_le {α p q : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - α / finrank ℝ E) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, rieszPotential μ α f x ^ q ∂μ ≤
      rieszPotentialConst μ α p ^ q * (∫⁻ y, f y ^ p ∂μ) ^ (q / p) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : 0 < n := hα0.trans hα
  have hp0 : 0 < p := by linarith
  have hαp : α * p < n := by
    have h1 : α / n < p⁻¹ := by linarith [inv_pos.2 hq]
    rw [div_lt_iff₀ hn] at h1
    have := mul_lt_mul_of_pos_right h1 hp0
    rwa [mul_comm p⁻¹ n, mul_assoc, inv_mul_cancel₀ hp0.ne', mul_one] at this
  set A := ENNReal.ofReal (n / α) * μ (ball (0 : E) 1) +
    (ENNReal.ofReal (n * (p - 1) / (n - α * p)) * μ (ball (0 : E) 1)) ^ ((p - 1) / p)
  set K : ℝ≥0∞ := 2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1))
  set J := ∫⁻ y, f y ^ p ∂μ
  have hθq : (1 - α * p / n) * q = p := by
    have : 1 - α * p / n = p * q⁻¹ := by rw [hpq]; field_simp
    rw [this, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
  have hJq : α / n * q + 1 = q / p := by
    have : α / n = p⁻¹ - q⁻¹ := by linarith
    rw [this]; field_simp; ring
  have hpw : ∀ x, rieszPotential μ α f x ^ q ≤
      A ^ q * J ^ (α / n * q) * maximalFunction μ f x ^ p := fun x => by
    calc rieszPotential μ α f x ^ q
        ≤ (A * J ^ (α / n) * maximalFunction μ f x ^ (1 - α * p / n)) ^ q :=
          ENNReal.rpow_le_rpow (rieszPotential_le_mul_maximalFunction_rpow hα0 hp hαp hf x) hq.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hθq]
  have hconst : rieszPotentialConst μ α p ^ q = A ^ q * K := by
    rw [rieszPotentialConst, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
      show (1 / p - α / finrank ℝ E) * q = 1 by
        rw [one_div, ← hn_def, ← hpq, inv_mul_cancel₀ hq.ne'],
      ENNReal.rpow_one]
  calc ∫⁻ x, rieszPotential μ α f x ^ q ∂μ
      ≤ ∫⁻ x, A ^ q * J ^ (α / n * q) * maximalFunction μ f x ^ p ∂μ := lintegral_mono hpw
    _ = A ^ q * J ^ (α / n * q) * ∫⁻ x, maximalFunction μ f x ^ p ∂μ :=
        lintegral_const_mul _ ((measurable_maximalFunction f).pow_const p)
    _ ≤ A ^ q * J ^ (α / n * q) * (K * J) := by
        gcongr; exact lintegral_maximalFunction_rpow_le hf hp
    _ = _ := by
        rw [hconst, ← hJq, ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one,
          ENNReal.rpow_one]
        ring

/-- **The bilinear Hardy–Littlewood–Sobolev inequality**: for `0 < α < n`, `p, r > 1` with
`1/p + 1/r + (n - α)/n = 2` and a.e.-measurable `f, g : E → ℝ≥0∞`,
`∫ g · I_α f ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}`, `C = rieszPotentialConst μ α p`. -/
theorem lintegral_mul_rieszPotential_le {α p r : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hr : 1 < r) (hpr : p⁻¹ + r⁻¹ + (finrank ℝ E - α) / finrank ℝ E = 2)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, g x * rieszPotential μ α f x ∂μ ≤
      rieszPotentialConst μ α p * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hn : (0 : ℝ) < finrank ℝ E := hα0.trans hα
  set q := r.conjExponent
  have hconj : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hq : 0 < q := hconj.symm.pos
  have hpq : q⁻¹ = p⁻¹ - α / finrank ℝ E := by
    have h1 := hconj.inv_add_inv_eq_one
    have h2 : ((finrank ℝ E : ℝ) - α) / finrank ℝ E = 1 - α / finrank ℝ E := by field_simp
    linarith
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hg
    (measurable_rieszPotential_of_aemeasurable (α := α) hf).aemeasurable
  simp only [Pi.mul_apply] at hH
  refine hH.trans ?_
  rw [mul_comm _ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r))]
  gcongr
  calc (∫⁻ x, rieszPotential μ α f x ^ q ∂μ) ^ (1 / q)
      ≤ (rieszPotentialConst μ α p ^ q * (∫⁻ y, f y ^ p ∂μ) ^ (q / p)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_rieszPotential_rpow_le hα0 hα hp hq hpq hf)
          (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        congr 2
        field_simp

/-- **The bilinear Hardy–Littlewood–Sobolev inequality, double-integral form**: for `0 < α < n`,
`p, r > 1` with `1/p + 1/r + (n - α)/n = 2` and a.e.-measurable `f, g : E → ℝ≥0∞`,
`∫∫ g(x) ‖x - y‖^{α-n} f(y) dμ(y) dμ(x) ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}`,
`C = rieszPotentialConst μ α p`. -/
theorem lintegral_lintegral_mul_rpow_mul_le {α p r : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hr : 1 < r) (hpr : p⁻¹ + r⁻¹ + (finrank ℝ E - α) / finrank ℝ E = 2)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, ∫⁻ y, g x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ∂μ ≤
      rieszPotentialConst μ α p * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have h : ∀ x, ∫⁻ y, g x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ =
      g x * rieszPotential μ α f x := fun x => by
    simp_rw [mul_assoc]
    exact lintegral_const_mul'' _
      (((measurable_const.sub measurable_id).enorm.pow_const _).aemeasurable.mul hf)
  simp_rw [h]
  exact lintegral_mul_rieszPotential_le hα0 hα hp hr hpr hf hg

end PDEResLib

end

namespace HLSScout
open MeasureTheory Module PDEResLib Filter
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A direct form of the nonnegative HLS estimate using mathlib's extended norm. -/
theorem hlsENorm {α p q : ℝ} (ha : 0 < α) (han : α < finrank ℝ E)
    (hp : 1 < p) (hq : 0 < q) (he : q⁻¹ = p⁻¹ - α / finrank ℝ E)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm (rieszPotential μ α f) (ENNReal.ofReal q) μ ≤
      rieszPotentialConst μ α p * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq.le]
  refine (ENNReal.rpow_le_rpow (lintegral_rieszPotential_rpow_le ha han hp hq he hf)
    (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    show q / p * (1 / q) = 1 / p by field_simp]

/-- HLS for real input with absolute convergence of the sections almost everywhere.
The order α is the gain, so the kernel has exponent α−dim E. -/
theorem hlsReal {α p q : ℝ} (ha : 0 < α) (han : α < finrank ℝ E)
    (hp : 1 < p) (hq : 0 < q) (he : q⁻¹ = p⁻¹ - α / finrank ℝ E)
    {f : E → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (α - finrank ℝ E) * f y) μ) ∧
    MemLp (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) * f y ∂μ) (ENNReal.ofReal q) μ ∧
    eLpNorm (fun x => ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) * f y ∂μ) (ENNReal.ofReal q) μ ≤
      rieszPotentialConst μ α p * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hn : (0 : ℝ) < finrank ℝ E := ha.trans han
  have hap : α * p < finrank ℝ E := by
    have t : α / finrank ℝ E < 1 / p := by rw [one_div]; linarith [inv_pos.mpr hq]
    simpa only [one_mul] using (div_lt_div_iff₀ hn hp0).mp t
  let F : E → ℝ≥0∞ := fun y => ‖f y‖ₑ
  let U := rieszPotential μ α F
  let K : E → E → ℝ := fun x y => ‖x - y‖ ^ (α - finrank ℝ E) * f y
  have hF : AEMeasurable F μ := hf.aestronglyMeasurable.enorm
  have hU : Measurable U := measurable_rieszPotential_of_aemeasurable hF
  have hB : eLpNorm U (ENNReal.ofReal q) μ ≤
      rieszPotentialConst μ α p * eLpNorm f (ENNReal.ofReal p) μ := by
    simpa only [F, U, eLpNorm_enorm] using hlsENorm ha han hp hq he hF
  have hfin := hB.trans_lt (ENNReal.mul_lt_top (rieszPotentialConst_lt_top ha hp hap) hf.2)
  have hufin : ∀ᵐ x ∂μ, U x < ⊤ := by
    have hb := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hfin
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hq.le] at hb
    filter_upwards [ae_lt_top (hU.pow_const q) hb.ne] with x hx
    exact lt_top_iff_ne_top.mpr fun e => hx.ne (by rw [e, ENNReal.top_rpow_of_pos hq])
  have hK (x : E) : ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ U x := by
    refine lintegral_mono fun y => ?_
    dsimp [K, F]
    rw [enorm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases e : x = y
    · simp only [e, sub_self, enorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr han)]
      exact le_top
    · have h : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
      rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_rpow_of_pos h, ofReal_norm]
  have hmeas : AEStronglyMeasurable (fun z : E × E => K z.1 z.2) (μ.prod μ) :=
    (show Measurable (fun z : E × E => ‖z.1 - z.2‖ ^ (α - finrank ℝ E)) by
      fun_prop).aestronglyMeasurable.mul hf.1.comp_snd
  have bound : eLpNorm (fun x => ∫ y, K x y ∂μ) (ENNReal.ofReal q) μ ≤
      eLpNorm U (ENNReal.ofReal q) μ :=
    eLpNorm_mono_enorm fun x => (enorm_integral_le_lintegral_enorm _).trans (hK x)
  refine ⟨?_, ⟨hmeas.integral_prod_right', bound.trans_lt hfin⟩, bound.trans hB⟩
  filter_upwards [hufin] with x hx
  exact ⟨(show Measurable (fun y => ‖x - y‖ ^ (α - finrank ℝ E)) by
    fun_prop).aestronglyMeasurable.mul hf.1, (hK x).trans_lt hx⟩
end
end HLSScout

/-! ## Specialization to the project and exponent selection -/

namespace HLSScout
open MeasureTheory HlsLean HlsLean.Global
open scoped ENNReal
noncomputable section

/-- The gain in the direction used in `Exponents.pairing`. -/
theorem criticalGain {n α β γ p r : ℝ} (h : Riesz.Critical n α β γ p r) :
    (1 / (p - 1) + 1)⁻¹ = r⁻¹ - (α - β - γ) / n := by
  have hn : 0 < n := by linarith [h.dim]
  have hp := (Riesz.steinWeiss h).p_gt
  have hp0 : 0 < p := by linarith
  have hm : 0 < p - 1 := by linarith
  have he : (1 / (p - 1) + 1)⁻¹ = 1 - 1 / p := by
    rw [show 1 / (p - 1) + 1 = p / (p - 1) by field_simp; ring, inv_div]
    field_simp
  rw [he, ← one_div r]
  have hk : (β + γ + n - α) / n = 1 - (α - β - γ) / n := by field_simp; ring
  linarith [h.hyperbola]

/-- An interior Hölder exponent for the smaller input radius.
Use with `r,q,γ` on one tail and the transposed parameters on the other. -/
theorem exists_tailExponent {n d γ r q : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hr : 1 < r) (hq : 0 < q)
    (hγ : 0 ≤ γ) (hw : γ < n / (r / (r - 1))) (he : q⁻¹ = r⁻¹ - d / n) :
    ∃ s : ℝ, 1 < s ∧ s < r ∧ γ * (s / (s - 1)) < n ∧ 0 < s * d ∧ s * d < n ∧
      1 < r / s ∧ 0 < q / s ∧ (q / s)⁻¹ = (r / s)⁻¹ - (s * d) / n := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hwr : γ / n < 1 - r⁻¹ := by
    apply (div_lt_iff₀ hn).mpr
    rwa [show (1 - r⁻¹) * n = n / (r / (r - 1)) by field_simp]
  let a := (r⁻¹ + 1 - γ / n) / 2
  have ha : r⁻¹ < a := by dsimp [a]; linarith
  have ha0 : 0 < a := lt_trans (inv_pos.mpr hr0) ha
  have haw : a < 1 - γ / n := by dsimp [a]; linarith
  have ha1 : a < 1 := by linarith [div_nonneg hγ hn.le]
  let s := 1 / a
  have hs : 1 < s := (lt_div_iff₀ ha0).mpr (by simpa using ha1)
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hsi : s⁻¹ = a := by simp [s]
  have hsr : s < r := by
    rw [← hsi] at ha
    exact (inv_lt_inv₀ hr0 hs0).mp ha
  have hw' : γ * (s / (s - 1)) < n := by
    have hh : γ / n < 1 - s⁻¹ := by rw [hsi]; linarith
    have hh' := (div_lt_iff₀ hn).mp hh
    rw [← mul_div_assoc, div_lt_iff₀ hs1]
    field_simp at hh'
    nlinarith
  have hsd : s * d < n := by
    have h : d / n < 1 / s := by rw [one_div, hsi]; linarith [inv_pos.mpr hq]
    have hi := (div_lt_div_iff₀ hn hs0).mp h
    simpa only [mul_comm d s, one_mul] using hi
  refine ⟨s, hs, hsr, hw', mul_pos hs0 hd, hsd, (one_lt_div hs0).mpr hsr,
    div_pos hq hs0, ?_⟩
  rw [inv_div, inv_div, div_eq_mul_inv s q, he]
  ring

/-- Unnormalized real potential in the project's existing convention. -/
theorem hlsPotential {n : ℕ} (e : Exponents n) (hb : e.β = 0) (hc : e.γ = 0)
    {g : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    (∀ᵐ x, Integrable (fun y => OddReflection.riesz ((n : ℝ) - e.α) x y * g y)) ∧
    MemLp (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ∧
    eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
      PDEResLib.rieszPotentialConst (volume : Measure (Space n)) e.α e.r *
        eLpNorm g (ENNReal.ofReal e.r) volume := by
  have I := Riesz.steinWeiss e.admissible
  have he : (e.P + 1)⁻¹ = e.r⁻¹ - e.α / (Module.finrank ℝ (Space n) : ℝ) := by
    simpa [Space, Exponents.P, hb, hc, finrank_euclideanSpace_fin] using criticalGain e.admissible
  have han : e.α < (Module.finrank ℝ (Space n) : ℝ) := by
    simpa [Space, finrank_euclideanSpace_fin] using e.admissible.subdim
  have hP : 0 < e.P := I.P_pos
  have h := hlsReal e.admissible.order han I.r_gt (show 0 < e.P + 1 by linarith) he hg
  have hv : e.potential e.β e.γ g = fun x => ∫ y, ‖x - y‖ ^ (e.α - (n : ℝ)) * g y := by
    funext x
    simp only [hb, hc, Exponents.potential, OddReflection.riesz, neg_sub, neg_zero,
      Real.rpow_zero, one_mul, mul_one]
  rw [hv]
  simpa only [OddReflection.riesz, neg_sub, Space, finrank_euclideanSpace_fin] using h

end
end HLSScout

/-! ## Axiom checks -/
#print axioms PDEResLib.lintegral_Ioo_rpow
#print axioms PDEResLib.lintegral_Ioi_rpow
#print axioms PDEResLib.lintegral_fun_norm_addHaar
#print axioms PDEResLib.setLIntegral_norm_preimage_rpow
#print axioms PDEResLib.lintegral_ball_norm_rpow
#print axioms PDEResLib.lintegral_compl_ball_norm_rpow
#print axioms PDEResLib.setLIntegral_ball_norm_sub
#print axioms PDEResLib.lintegral_Ioi_indicator_rpow
#print axioms PDEResLib.lintegral_rpow_eq_lintegral_meas_lt
#print axioms PDEResLib.maximalFunction
#print axioms PDEResLib.lintegral_ball_le_measure_mul_maximalFunction
#print axioms PDEResLib.maximalFunction_le_of_forall
#print axioms PDEResLib.maximalFunction_congr_ae
#print axioms PDEResLib.lowerSemicontinuous_maximalFunction
#print axioms PDEResLib.measurable_maximalFunction
#print axioms PDEResLib.mul_measure_lt_maximalFunction_le
#print axioms PDEResLib.maximalFunction_le_add
#print axioms PDEResLib.lintegral_maximalFunction_rpow_le
#print axioms PDEResLib.rieszPotential
#print axioms PDEResLib.rieszPotentialConst
#print axioms PDEResLib.rieszPotentialConst_lt_top
#print axioms PDEResLib.measurable_rieszPotential
#print axioms PDEResLib.rieszPotential_congr_ae
#print axioms PDEResLib.measurable_rieszPotential_of_aemeasurable
#print axioms PDEResLib.rieszPotential_eq_zero_of_ae_eq_zero
#print axioms PDEResLib.setLIntegral_compl_ball_comp_sub
#print axioms PDEResLib.ball_inter_setOf_lt_rpow
#print axioms PDEResLib.lintegral_ball_rpow_mul_eq
#print axioms PDEResLib.setLIntegral_ball_enorm_sub_rpow
#print axioms PDEResLib.lintegral_ball_rpow_mul_le_maximalFunction
#print axioms PDEResLib.lintegral_compl_ball_rpow_mul_le
#print axioms PDEResLib.rieszPotential_le_mul_maximalFunction_rpow
#print axioms PDEResLib.lintegral_rieszPotential_rpow_le
#print axioms PDEResLib.lintegral_mul_rieszPotential_le
#print axioms PDEResLib.lintegral_lintegral_mul_rpow_mul_le
#print axioms HLSScout.hlsENorm
#print axioms HLSScout.hlsReal
#print axioms HLSScout.criticalGain
#print axioms HLSScout.exists_tailExponent
#print axioms HLSScout.hlsPotential
