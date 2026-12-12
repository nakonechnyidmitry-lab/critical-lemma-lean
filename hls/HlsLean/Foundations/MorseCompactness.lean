import HlsLean.GlobalUniqueness
import Scout3.MinMax
import Scout3.OrderedSVD
import Scout3.PdeSpectral
import Scout2.ConcentrationCompactness
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Foundations Track 07: Morse-Index-One Compactness, Euler–Lagrange, Second Variation, Dilation Mode, and Median Pinning

This module discharges from Mathlib4 first principles (plus the precompiled `Scout2`/`Scout3`
libraries and read-only `HlsLean` core modules) the foundational analytic pillars for:
1. **Median pinning uniqueness** (`Anchor.median` & `Representatives` scale fixing);
2. **Euler–Lagrange system** for positive $L^p \times L^r$ extremizers (`Path.euler` &
   `Exponents.extremal → Exponents.solves`);
3. **Second variation inequality** (`Path.variation`: $PQ \lambda_2(C_0) \le 1$);
4. **Dilation invariance & exact dilation singular value** (`Path.scale`, `Path.dilation`,
   `extremizer_morse`, and singular-value lower bound via `Scout3.MinMax`);
5. **Uniform energy & second-moment bounds** for radial Morse-index-1 solutions via the
   conditional prediction/variance inequality and median mass splitting (`prop:morse-comp`(i)),
   plus Lions concentration-compactness non-vanishing via `Scout2.ConcentrationCompactness`;
6. **$C_0(\mathbb{R})^2$ Arzelà–Ascoli & compactness of the Morse-1 family graph**
   (`Path.compact`: `IsCompact (Secant.familyGraph ...)`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace InnerProduct ENNReal NNReal BoundedContinuousFunction ZeroAtInfty

namespace HlsLean.MorseCompactness

/-! ## Section 1: Median Pinning Uniqueness & `Anchor.median` -/

section MedianPinning

/-- The median balance functional `μ((h, ∞)) - μ((-∞, h))` for a finite measure on `ℝ`. -/
def medianFunctional (μ : Measure ℝ) (h : ℝ) : ℝ :=
  μ.real (Ioi h) - μ.real (Iio h)

/-- The cylindrical signed-mass median integral `∫ t, sgn(t - h) * w(t) dt`. -/
def medianIntegral (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ t, Real.sign (t - h) * w t

/-- The physical radial median integral `∫_{r > 0} sgn(log r - h) u(r)^(P+1) r^(n-1) dr`. -/
def radialMedianIntegral (u : ℝ → ℝ) (P : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.sign (Real.log r - h) * u r ^ (P + 1) * r ^ ((n : ℝ) - 1)

theorem medianFunctional_eq (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (h : ℝ) :
    medianFunctional μ h = μ.real univ - 2 * μ.real (Iio h) := by
  unfold medianFunctional
  have h1 : μ.real (Ioi h) = μ.real (Ici h) := by
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
  have h2 : μ.real (Iio h) + μ.real (Ici h) = μ.real univ := by
    rw [← compl_Iio, ← measureReal_union (disjoint_compl_right) measurableSet_Iio.compl,
      union_compl_self]
  linarith

theorem medianFunctional_strictAnti (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hfull : ∀ a b : ℝ, a < b → 0 < μ (Ioo a b)) :
    StrictAnti (medianFunctional μ) := by
  intro a b hab
  rw [medianFunctional_eq, medianFunctional_eq]
  have hsub : Iio a ∪ Ioo a b ⊆ Iio b := by
    rintro x (hx | hx)
    · exact lt_trans hx hab
    · exact hx.2
  have hdisj : Disjoint (Iio a) (Ioo a b) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hy.1.le hx
  have hpos : 0 < μ.real (Ioo a b) :=
    ENNReal.toReal_pos (hfull a b hab).ne' (measure_ne_top _ _)
  have hle : μ.real (Iio a) + μ.real (Ioo a b) ≤ μ.real (Iio b) := by
    rw [← measureReal_union hdisj measurableSet_Ioo]
    exact measureReal_mono hsub
  linarith

theorem continuous_measureReal_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun h : ℝ => μ.real (Iio h)) := by
  rw [continuous_iff_continuousAt]
  intro h
  have hleft : Tendsto (fun x : ℝ => μ.real (Iio x)) (𝓝[<] h) (𝓝 (μ.real (Iio h))) := by
    have hseq : Tendsto (fun n : ℕ => μ (Ico (h - 1 / ((n : ℝ) + 1)) h)) atTop (𝓝 0) := by
      have hempty : (⋂ n : ℕ, Ico (h - 1 / ((n : ℝ) + 1)) h) = ∅ := by
        ext x
        simp only [mem_iInter, mem_Ico, mem_empty_iff_false, iff_false, not_forall]
        by_cases hx : x < h
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, fun hmem => by linarith [hmem.1]⟩
        · exact ⟨0, fun hmem => hx hmem.2⟩
      have hanti : Antitone (fun n : ℕ => Ico (h - 1 / ((n : ℝ) + 1)) h) := by
        intro m n hmn
        apply Ico_subset_Ico_left
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        linarith
      have ht := tendsto_measure_iInter_atTop (μ := μ)
        (fun _ => measurableSet_Ico.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rwa [hempty, measure_empty] at ht
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hreal : Tendsto (fun n : ℕ => μ.real (Ico (h - 1 / ((n : ℝ) + 1)) h)) atTop (𝓝 0) := by
      have := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hseq
      simpa [Function.comp_def, measureReal_def] using this
    obtain ⟨n, hn⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx hdist => ?_⟩
    have hxh : x < h := hx
    have hlow : h - 1 / ((n : ℝ) + 1) < x := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxh)] at hdist
      linarith
    have hdiff : μ.real (Iio h) - μ.real (Iio x) = μ.real (Ico x h) := by
      have hu : Iio x ∪ Ico x h = Iio h := Iio_union_Ico_eq_Iio hxh.le
      have hd : Disjoint (Iio x) (Ico x h) :=
        Set.disjoint_left.mpr fun _ ha hb => not_lt.mpr hb.1 ha
      have := measureReal_union (μ := μ) hd measurableSet_Ico
      rw [hu] at this
      linarith
    have hle : μ.real (Ico x h) ≤ μ.real (Ico (h - 1 / ((n : ℝ) + 1)) h) :=
      measureReal_mono (Ico_subset_Ico_left hlow.le)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [measureReal_nonneg (μ := μ) (s := Ico x h)])]
    linarith
  have hright : Tendsto (fun x : ℝ => μ.real (Iio x)) (𝓝[>] h) (𝓝 (μ.real (Iio h))) := by
    have hseq : Tendsto (fun n : ℕ => μ (Ico h (h + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hsing : (⋂ n : ℕ, Ico h (h + 1 / ((n : ℝ) + 1))) = {h} := by
        ext x
        simp only [mem_iInter, mem_Ico, mem_singleton_iff]
        constructor
        · intro hall
          refine le_antisymm ?_ (hall 0).1
          by_contra hlt
          push Not at hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          linarith [(hall n).2]
        · rintro rfl n
          exact ⟨le_rfl, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      have hanti : Antitone (fun n : ℕ => Ico h (h + 1 / ((n : ℝ) + 1))) := by
        intro m n hmn
        apply Ico_subset_Ico_right
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        linarith
      have ht := tendsto_measure_iInter_atTop (μ := μ)
        (fun _ => measurableSet_Ico.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rwa [hsing, measure_singleton] at ht
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hreal : Tendsto (fun n : ℕ => μ.real (Ico h (h + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hseq
      simpa [Function.comp_def, measureReal_def] using this
    obtain ⟨n, hn⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx hdist => ?_⟩
    have hhx : h < x := hx
    have hup : x < h + 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hhx)] at hdist
      linarith
    have hdiff : μ.real (Iio x) - μ.real (Iio h) = μ.real (Ico h x) := by
      have hu : Iio h ∪ Ico h x = Iio x := Iio_union_Ico_eq_Iio hhx.le
      have hd : Disjoint (Iio h) (Ico h x) :=
        Set.disjoint_left.mpr fun _ ha hb => not_lt.mpr hb.1 ha
      have := measureReal_union (μ := μ) hd measurableSet_Ico
      rw [hu] at this
      linarith
    have hle : μ.real (Ico h x) ≤ μ.real (Ico h (h + 1 / ((n : ℝ) + 1))) :=
      measureReal_mono (Ico_subset_Ico_right hup.le)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [measureReal_nonneg (μ := μ) (s := Ico h x)])]
    linarith
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩

theorem medianFunctional_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (medianFunctional μ) := by
  have heq : medianFunctional μ = fun h => μ.real univ - 2 * μ.real (Iio h) :=
    funext (medianFunctional_eq μ)
  rw [heq]
  exact continuous_const.sub (continuous_const.mul (continuous_measureReal_Iio μ))

theorem tendsto_measureReal_Iio_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun h : ℝ => μ.real (Iio h)) atBot (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ => μ (Iio (-(n : ℝ)))) atTop (𝓝 0) := by
    have hempty : (⋂ n : ℕ, Iio (-(n : ℝ))) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Iio, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    have hanti : Antitone (fun n : ℕ => Iio (-(n : ℝ))) := fun m n hmn =>
      Iio_subset_Iio (by gcongr)
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun _ => measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hempty, measure_empty] at ht
  have hreal : Tendsto (fun n : ℕ => μ.real (Iio (-(n : ℝ)))) atTop (𝓝 0) := by
    have := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hseq
    simpa [Function.comp_def, measureReal_def] using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
  rw [eventually_atBot]
  refine ⟨-(n : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Iio_subset_Iio hx)).trans_lt hn

theorem tendsto_measureReal_Iio_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun h : ℝ => μ.real (Iio h)) atTop (𝓝 (μ.real univ)) := by
  have hseq : Tendsto (fun n : ℕ => μ (Iio (n : ℝ))) atTop (𝓝 (μ univ)) := by
    have huniv : (⋃ n : ℕ, Iio (n : ℝ)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
      exact exists_nat_gt x
    have hmono : Monotone (fun n : ℕ => Iio (n : ℝ)) := fun m n hmn =>
      Iio_subset_Iio (by exact_mod_cast hmn)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [huniv] at ht
  have hreal : Tendsto (fun n : ℕ => μ.real (Iio (n : ℝ))) atTop (𝓝 (μ.real univ)) := by
    have := (ENNReal.continuousAt_toReal (measure_ne_top μ univ)).tendsto.comp hseq
    simpa [Function.comp_def, measureReal_def] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hreal ε hε)
  refine ⟨(n : ℝ), fun x hx => ?_⟩
  have h1 : μ.real (Iio (n : ℝ)) ≤ μ.real (Iio x) := measureReal_mono (Iio_subset_Iio hx)
  have h2 : μ.real (Iio x) ≤ μ.real univ := measureReal_mono (subset_univ _)
  have h3 := hn n le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (subset_univ _)))] at h3
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

theorem medianFunctional_tendsto_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Tendsto (medianFunctional μ) atBot (𝓝 (μ.real univ)) := by
  have heq : medianFunctional μ = fun h => μ.real univ - 2 * μ.real (Iio h) :=
    funext (medianFunctional_eq μ)
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_measureReal_Iio_atBot μ))

theorem medianFunctional_tendsto_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Tendsto (medianFunctional μ) atTop (𝓝 (-μ.real univ)) := by
  have heq : medianFunctional μ = fun h => μ.real univ - 2 * μ.real (Iio h) :=
    funext (medianFunctional_eq μ)
  rw [heq]
  have := (tendsto_const_nhds (x := μ.real univ)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_measureReal_Iio_atTop μ))
  convert this using 2
  ring

/-- Any nonzero finite atomless measure on `ℝ` with positive mass on every nonempty open interval
has a unique median. -/
theorem existsUnique_median (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hfull : ∀ a b : ℝ, a < b → 0 < μ (Ioo a b)) :
    ∃! h : ℝ, medianFunctional μ h = 0 := by
  have hpos : 0 < μ.real univ := by
    have h01 : 0 < μ (Ioo (0 : ℝ) 1) := hfull 0 1 zero_lt_one
    exact ENNReal.toReal_pos ((h01.trans_le (measure_mono (subset_univ _))).ne') (measure_ne_top _ _)
  obtain ⟨a, ha⟩ := ((medianFunctional_tendsto_atBot μ).eventually (lt_mem_nhds hpos)).exists
  obtain ⟨b, hb⟩ := ((medianFunctional_tendsto_atTop μ).eventually (gt_mem_nhds (neg_lt_zero.mpr hpos))).exists
  have hab : a < b := by
    by_contra hba
    push Not at hba
    have hle := (medianFunctional_strictAnti μ hfull).antitone hba
    linarith
  obtain ⟨h, _, hh⟩ := intermediate_value_Icc' hab.le (medianFunctional_continuous μ).continuousOn ⟨hb.le, ha.le⟩
  refine ⟨h, hh, fun h' hh' => ?_⟩
  exact (medianFunctional_strictAnti μ hfull).injective (hh'.trans hh.symm)

theorem median_half_mass (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : medianFunctional μ 0 = 0) :
    μ.real (Iic 0) = μ.real univ / 2 ∧ μ.real (Ici 0) = μ.real univ / 2 := by
  have h1 := medianFunctional_eq μ 0
  rw [hm] at h1
  have hIio : μ.real (Iio 0) = μ.real univ / 2 := by linarith
  have hIic : μ.real (Iic 0) = μ.real (Iio 0) := by
    rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic.symm]
  have hIci : μ.real (Iio 0) + μ.real (Ici 0) = μ.real univ := by
    rw [← compl_Iio, ← measureReal_union disjoint_compl_right measurableSet_Iio.compl, union_compl_self]
  exact ⟨by linarith, by linarith⟩

theorem median_half_mass_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hm : medianFunctional μ 0 = 0) :
    μ.real (Iic 0) = 1 / 2 ∧ μ.real (Ici 0) = 1 / 2 := by
  simpa using median_half_mass μ hm

/-- Express the signed median integral as the difference of right and left half-line integrals. -/
theorem medianIntegral_eq {w : ℝ → ℝ} (hw : Integrable w volume) (h : ℝ) :
    medianIntegral w h = (∫ t in Ioi h, w t) - ∫ t in Iio h, w t := by
  unfold medianIntegral
  have hint : Integrable (fun t => Real.sign (t - h) * w t) volume := by
    refine hw.norm.mono' ?_ (ae_of_all _ fun t => ?_)
    · have hsm : Measurable (fun t : ℝ => Real.sign (t - h)) := by
        unfold Real.sign
        exact Measurable.ite (measurableSet_lt (measurable_id.sub_const h) measurable_const)
          measurable_const
          (Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub_const h))
            measurable_const measurable_const)
      exact hsm.aestronglyMeasurable.mul hw.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      have habs : |Real.sign (t - h)| ≤ 1 := by
        rcases Real.sign_apply_eq (t - h) with h' | h' | h' <;> simp [h']
      simpa using mul_le_mul_of_nonneg_right habs (norm_nonneg (w t))
  have hsplit := integral_add_compl (measurableSet_Iio (a := h)) hint
  rw [compl_Iio] at hsplit
  rw [← hsplit]
  have hleft : (∫ t in Iio h, Real.sign (t - h) * w t) = -(∫ t in Iio h, w t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Iio
    intro t ht
    dsimp only
    rw [Real.sign_of_neg (sub_neg.mpr ht)]
    ring
  have hright : (∫ t in Ici h, Real.sign (t - h) * w t) = ∫ t in Ioi h, w t := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.sign_of_pos (sub_pos.mpr ht), one_mul]
  rw [hleft, hright]
  ring

theorem medianIntegral_eq_medianFunctional {w : ℝ → ℝ} (hw : Integrable w volume)
    (hpos : ∀ᵐ t, 0 ≤ w t) (h : ℝ) :
    medianIntegral w h = medianFunctional (volume.withDensity (fun t => ENNReal.ofReal (w t))) h := by
  rw [medianIntegral_eq hw h, medianFunctional]
  have hμ (s : Set ℝ) (hs : MeasurableSet s) :
      (volume.withDensity (fun t => ENNReal.ofReal (w t))).real s = ∫ t in s, w t := by
    rw [measureReal_def, withDensity_apply _ hs,
      ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hpos) hw.aestronglyMeasurable.restrict]
  rw [hμ (Ioi h) measurableSet_Ioi, hμ (Iio h) measurableSet_Iio]

private lemma withDensity_finite_atomless_full {w : ℝ → ℝ} (hw : Integrable w volume)
    (hpos : ∀ᵐ t, 0 < w t) :
    let μ := volume.withDensity (fun t => ENNReal.ofReal (w t))
    IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ ∀ a b : ℝ, a < b → 0 < μ (Ioo a b) := by
  intro μ
  have hnn : ∀ᵐ t, 0 ≤ w t := hpos.mono fun _ h => h.le
  refine ⟨?_, ?_, ?_⟩
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt
      (lintegral_mono_ae (hnn.mono fun t ht => by
        rw [← ofReal_norm, Real.norm_of_nonneg ht]))
      hw.2
  · constructor
    intro x
    rw [withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]
  · intro a b hab
    rw [withDensity_apply _ measurableSet_Ioo]
    by_contra hle
    have hz : ∫⁻ t in Ioo a b, ENNReal.ofReal (w t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hae := (lintegral_eq_zero_iff' (hw.aemeasurable.ennreal_ofReal.restrict)).mp hz
    have hvol : (volume (Ioo a b)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have : (ae (volume.restrict (Ioo a b))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hvol)
    obtain ⟨t, ht1, ht2⟩ := (hae.and (ae_restrict_of_ae hpos)).exists
    exact (ENNReal.ofReal_pos.mpr ht2).ne' ht1

/-- Every strictly positive a.e. integrable density on `ℝ` has a continuous, strictly decreasing
median integral with a unique zero. -/
theorem medianIntegral_strictAnti_continuous_existsUnique {w : ℝ → ℝ} (hw : Integrable w volume)
    (hpos : ∀ᵐ t, 0 < w t) :
    StrictAnti (medianIntegral w) ∧ Continuous (medianIntegral w) ∧ ∃! h : ℝ, medianIntegral w h = 0 := by
  obtain ⟨hfin, hatom, hfull⟩ := withDensity_finite_atomless_full hw hpos
  let μ := volume.withDensity (fun t => ENNReal.ofReal (w t))
  have heq : medianIntegral w = medianFunctional μ :=
    funext (medianIntegral_eq_medianFunctional hw (hpos.mono fun _ h => h.le))
  rw [heq]
  exact ⟨medianFunctional_strictAnti μ hfull,
    medianFunctional_continuous μ,
    existsUnique_median μ hfull⟩

/-- Translation covariance of the cylindrical median integral. -/
theorem medianIntegral_shift (w : ℝ → ℝ) (h : ℝ) :
    (∫ t, Real.sign t * w (t + h)) = medianIntegral w h := by
  unfold medianIntegral
  have := integral_add_right_eq_self (μ := volume) (fun t : ℝ => Real.sign (t - h) * w t) h
  simpa [add_sub_cancel_right] using this

/-- Two translates of the same positive integrable density that are both median-zero must coincide
with zero shift. -/
theorem shift_eq_zero_of_medianIntegral_zero {w : ℝ → ℝ} (hw : Integrable w volume)
    (hpos : ∀ᵐ t, 0 < w t) (h0 : medianIntegral w 0 = 0)
    {h : ℝ} (hh : (∫ t, Real.sign t * w (t + h)) = 0) : h = 0 := by
  rw [medianIntegral_shift] at hh
  exact (medianIntegral_strictAnti_continuous_existsUnique hw hpos).1.injective (hh.trans h0.symm)

/-- Exponential change of variables `r = exp t` identifies the physical radial median integral
with the cylindrical median integral whenever `a * (P + 1) = n`. -/
theorem radialMedianIntegral_eq_cylindrical {u : ℝ → ℝ} {P a : ℝ} {n : ℕ}
    (hpos : ∀ r > 0, 0 ≤ u r) (hscale : a * (P + 1) = (n : ℝ)) (h : ℝ) :
    radialMedianIntegral u P n h =
      medianIntegral (fun t => (Real.exp (a * t) * u (Real.exp t)) ^ (P + 1)) h := by
  unfold radialMedianIntegral medianIntegral
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  congr 1
  ext t
  have hexp : 0 < Real.exp t := Real.exp_pos t
  dsimp only
  rw [abs_of_pos hexp, smul_eq_mul, Real.log_exp,
    Real.mul_rpow (Real.exp_pos _).le (hpos _ hexp),
    ← Real.exp_mul, ← Real.exp_mul,
    show a * t * (P + 1) = t * (a * (P + 1)) by ring, hscale]
  have hsplit : Real.exp (t * ((n : ℝ) - 1)) * Real.exp t = Real.exp (t * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp t * (Real.sign (t - h) * u (Real.exp t) ^ (P + 1) * Real.exp (t * ((n : ℝ) - 1)))
      = Real.sign (t - h) * (Real.exp (t * ((n : ℝ) - 1)) * Real.exp t) * u (Real.exp t) ^ (P + 1) := by ring
    _ = Real.sign (t - h) * (Real.exp (t * (n : ℝ)) * u (Real.exp t) ^ (P + 1)) := by rw [hsplit]; ring

/-- Physical radial median uniqueness: for any strictly positive radial profile `u` with
finite critical energy `∫_{r>0} u(r)^(P+1) r^(n-1) dr < ∞`, the radial median integral
`h ↦ ∫_{r>0} sgn(log r - h) u(r)^(P+1) r^(n-1) dr` is strictly decreasing, continuous,
and admits a unique zero. -/
theorem existsUnique_radialMedian {u : ℝ → ℝ} {P a : ℝ} {n : ℕ}
    (hpos : ∀ r > 0, 0 < u r) (hscale : a * (P + 1) = (n : ℝ))
    (hint : Integrable (fun t => (Real.exp (a * t) * u (Real.exp t)) ^ (P + 1)) volume) :
    StrictAnti (radialMedianIntegral u P n) ∧
    Continuous (radialMedianIntegral u P n) ∧
    ∃! h : ℝ, radialMedianIntegral u P n h = 0 := by
  have heq : radialMedianIntegral u P n =
      medianIntegral (fun t => (Real.exp (a * t) * u (Real.exp t)) ^ (P + 1)) :=
    funext (radialMedianIntegral_eq_cylindrical (fun r hr => (hpos r hr).le) hscale)
  rw [heq]
  exact medianIntegral_strictAnti_continuous_existsUnique hint
    (ae_of_all _ fun t => Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (hpos _ (Real.exp_pos _))) _)

/-- For any two `Secant.Solution π` profiles whose cylindrical densities are integrable and
median-zero, `Secant.SameScale z w h` forces `h = 0` and equality on `(0, ∞)`. -/
theorem sameScale_eq_zero_of_median {π : Secant.Parameters} {z w : Secant.Solution π} {h : ℝ}
    (hsame : Secant.SameScale z w h)
    (hint : Integrable (fun t => Secant.cylinder π.A w.X t ^ (π.P + 1)) volume)
    (hz : medianIntegral (fun t => Secant.cylinder π.A z.X t ^ (π.P + 1)) 0 = 0)
    (hw : medianIntegral (fun t => Secant.cylinder π.A w.X t ^ (π.P + 1)) 0 = 0) :
    h = 0 ∧ EqOn w.X z.X (Ioi 0) ∧ EqOn w.Y z.Y (Ioi 0) := by
  have hshift : ∀ t : ℝ, Secant.cylinder π.A w.X (t + h) = Secant.cylinder π.A z.X t := by
    intro t
    rw [Secant.cylinder_shift, hsame.1 (Real.exp_pos t)]
    rfl
  have hpos : ∀ᵐ t, 0 < Secant.cylinder π.A w.X t ^ (π.P + 1) :=
    ae_of_all _ fun t => Real.rpow_pos_of_pos
      (mul_pos (Real.exp_pos _) (w.x.1 _ (Real.exp_pos _))) _
  have hhz : (∫ t, Real.sign t * Secant.cylinder π.A w.X (t + h) ^ (π.P + 1)) = 0 := by
    simpa only [medianIntegral, sub_zero, hshift] using hz
  have hh0 : h = 0 := shift_eq_zero_of_medianIntegral_zero hint hpos hw hhz
  subst hh0
  refine ⟨rfl, ?_, ?_⟩
  · simpa [Secant.SameScale, Secant.dilate_zero] using hsame.1
  · simpa [Secant.SameScale, Secant.dilate_zero] using hsame.2

/-- Direct discharge of `HlsLean.Global.Anchor.median` from median normalization and an
injective encoding into `Secant.Solution π` (modulo values on `Ioi 0`). -/
theorem anchor_median_of_normalized {Z : Type*} [TopologicalSpace Z] {B : Global.Path Z}
    {π : Secant.Parameters} (profile : B.morse 0 → Secant.Solution π)
    (hint : ∀ x, Integrable (fun t => Secant.cylinder π.A (profile x).X t ^ (π.P + 1)) volume)
    (hmed : ∀ x, medianIntegral (fun t => Secant.cylinder π.A (profile x).X t ^ (π.P + 1)) 0 = 0)
    (hinj : ∀ x y, EqOn (profile y).X (profile x).X (Ioi 0) →
      EqOn (profile y).Y (profile x).Y (Ioi 0) → x = y) :
    ∀ x y h, Secant.SameScale (profile x) (profile y) h → x = y := by
  intro x y h hsame
  obtain ⟨_, hX, hY⟩ := sameScale_eq_zero_of_median hsame (hint y) (hmed x) (hmed y)
  exact hinj x y hX hY

/-- Every positive finite-energy cylindrical profile admits a unique shift normalizing its median
to `0` (used for scale fixing in `Global.Representatives`). -/
theorem existsUnique_shift_median_zero {u : ℝ → ℝ} {P : ℝ}
    (hpos : ∀ᵐ t, 0 < u t) (hint : Integrable (fun t => u t ^ (P + 1)) volume) :
    ∃! h : ℝ, medianIntegral (fun t => u (t + h) ^ (P + 1)) 0 = 0 := by
  have hwpos : ∀ᵐ t, 0 < u t ^ (P + 1) := hpos.mono fun _ ht => Real.rpow_pos_of_pos ht _
  have heq : ∀ h : ℝ, medianIntegral (fun t => u (t + h) ^ (P + 1)) 0 =
      medianIntegral (fun t => u t ^ (P + 1)) h := by
    intro h
    simpa [medianIntegral, sub_zero] using medianIntegral_shift (fun t => u t ^ (P + 1)) h
  simp_rw [heq]
  exact (medianIntegral_strictAnti_continuous_existsUnique hint hwpos).2.2

end MedianPinning

/-! ## Section 2: Euler–Lagrange Equation (`Path.euler` & `Exponents.extremal → Exponents.solves`) -/

section EulerLagrange

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  field_simp [hp0.ne', hpm.ne']
  ring

private lemma holderConjugate_P_add_one {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (1 / (p - 1) + 1) := by
  have hpm : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have heq : 1 / (p - 1) + 1 = p / (p - 1) := by
    field_simp [hpm]
    ring
  rw [heq]
  exact holderConjugate_of_one_lt hp

private lemma memLp_of_integrable_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => |f x| ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hp.le]
  have hconv : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hconv]
  exact lt_of_le_of_lt
    (lintegral_mono fun x => by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)])
    hi.2

/-- First-principles Euler–Lagrange equation for a one-sided `L^p` linear maximizer via the
equality case of Young's / Hölder's inequality (requiring no differentiability assumptions). -/
theorem euler_lagrange_of_extremal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {F H : α → ℝ}
    (hF_mem : MemLp F (ENNReal.ofReal p) μ)
    (hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hF_unit : (∫ x, |F x| ^ p ∂μ) = 1)
    (hH_mem : MemLp H (ENNReal.ofReal (p / (p - 1))) μ)
    (hH_nn : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hC_pos : 0 < ∫ x, F x * H x ∂μ)
    (hmax : ∀ f : α → ℝ, MemLp f (ENNReal.ofReal p) μ →
      (∫ x, |f x| ^ p ∂μ) = 1 → |∫ x, f x * H x ∂μ| ≤ |∫ x, F x * H x ∂μ|) :
    let q := p / (p - 1)
    let C := ∫ x, F x * H x ∂μ
    (∫ x, H x ^ q ∂μ) = C ^ q ∧ H =ᵐ[μ] fun x => C * F x ^ (p - 1) := by
  intro q C
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt hp
  have hq0 : 0 < q := hpq.symm.pos
  have hqm : 0 < q - 1 := sub_pos.mpr hpq.symm.lt
  have hpqm : p * (q - 1) = q := by
    dsimp only [q]
    field_simp [hpm.ne']
    ring
  have hF_int : Integrable (fun x => F x ^ p) μ := by
    have h1 := hF_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (hF_nn.mono fun x hx => by simp [Real.norm_of_nonneg hx])
  have hF_unit' : (∫ x, F x ^ p ∂μ) = 1 := by
    rw [← hF_unit]
    exact integral_congr_ae (hF_nn.mono fun x hx => by dsimp only; rw [abs_of_nonneg hx])
  have hH_int : Integrable (fun x => H x ^ q) μ := by
    have h1 := hH_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h1
    exact h1.congr (hH_nn.mono fun x hx => by simp [Real.norm_of_nonneg hx])
  have hFH_int : Integrable (fun x => F x * H x) μ := by
    refine ((hF_int.div_const p).add (hH_int.div_const q)).mono'
      (hF_mem.aestronglyMeasurable.mul hH_mem.aestronglyMeasurable) ?_
    filter_upwards [hF_nn, hH_nn] with x hx hy
    rw [Real.norm_of_nonneg (mul_nonneg hx hy)]
    exact Real.young_inequality_of_nonneg hx hy hpq
  have hHolder : C ≤ (∫ x, H x ^ q ∂μ) ^ (1 / q) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hF_nn hH_nn hF_mem hH_mem
    rw [hF_unit', Real.one_rpow, one_mul] at h
    exact h
  set N := (∫ x, H x ^ q ∂μ) ^ (1 / q) with hN_def
  have hN_pos : 0 < N := lt_of_lt_of_le hC_pos hHolder
  have hHq_pos : 0 < ∫ x, H x ^ q ∂μ := by
    by_contra hle
    push Not at hle
    have hz : (∫ x, H x ^ q ∂μ) = 0 :=
      le_antisymm hle (integral_nonneg_of_ae (hH_nn.mono fun _ hx => Real.rpow_nonneg hx _))
    rw [hz, Real.zero_rpow (one_div_pos.mpr hq0).ne'] at hN_def
    linarith
  have hNq : N ^ q = ∫ x, H x ^ q ∂μ := by
    rw [hN_def, ← Real.rpow_mul hHq_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  -- Construct the dual competitor `f₀ = N^{-(q-1)} * H^{q-1}`
  let f₀ : α → ℝ := fun x => N ^ (-(q - 1)) * H x ^ (q - 1)
  have hf₀_pow : (fun x => |f₀ x| ^ p) =ᵐ[μ] fun x => (∫ y, H y ^ q ∂μ)⁻¹ * H x ^ q := by
    filter_upwards [hH_nn] with x hx
    have hf₀_nn : 0 ≤ f₀ x := mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hx _)
    rw [abs_of_nonneg hf₀_nn]
    dsimp only [f₀]
    rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hx _),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hx,
      show -(q - 1) * p = -q by linarith, show (q - 1) * p = q by linarith,
      Real.rpow_neg hN_pos.le, hNq]
  have hf₀_unit : (∫ x, |f₀ x| ^ p ∂μ) = 1 := by
    rw [integral_congr_ae hf₀_pow, integral_const_mul, inv_mul_cancel₀ hHq_pos.ne']
  have hf₀_mem : MemLp f₀ (ENNReal.ofReal p) μ := by
    refine memLp_of_integrable_abs_rpow hp0 ?_ ?_
    · exact aestronglyMeasurable_const.mul
        (hH_mem.aestronglyMeasurable.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
    · exact (hH_int.const_mul _).congr hf₀_pow.symm
  have hf₀_pair : (∫ x, f₀ x * H x ∂μ) = N := by
    have hprod : (fun x => f₀ x * H x) =ᵐ[μ] fun x => N ^ (-(q - 1)) * H x ^ q := by
      filter_upwards [hH_nn] with x hx
      dsimp only [f₀]
      rw [mul_assoc]
      congr 1
      by_cases hx0 : H x = 0
      · rw [hx0, Real.zero_rpow hqm.ne', zero_mul, Real.zero_rpow hq0.ne']
      · rw [← Real.rpow_add_one hx0, sub_add_cancel]
    rw [integral_congr_ae hprod, integral_const_mul, ← hNq, ← Real.rpow_add hN_pos]
    simp
  have hNC : N ≤ C := by
    have hm := hmax f₀ hf₀_mem hf₀_unit
    rw [hf₀_pair, abs_of_pos hN_pos, abs_of_pos hC_pos] at hm
    exact hm
  have hNeqC : N = C := le_antisymm hNC hHolder
  have hHq_eq : (∫ x, H x ^ q ∂μ) = C ^ q := by rw [← hNq, hNeqC]
  -- Apply Young's equality characterization to `a = F`, `b = H / C`
  let diff : α → ℝ := fun x => F x ^ p / p + (H x / C) ^ q / q - F x * (H x / C)
  have hdiff_nn : ∀ᵐ x ∂μ, 0 ≤ diff x := by
    filter_upwards [hF_nn, hH_nn] with x hx hy
    exact sub_nonneg.mpr (Real.young_inequality_of_nonneg hx (div_nonneg hy hC_pos.le) hpq)
  have hHdiv_int : Integrable (fun x => (H x / C) ^ q) μ := by
    have hcongr : (fun x => (H x / C) ^ q) =ᵐ[μ] fun x => C ^ (-q) * H x ^ q := by
      filter_upwards [hH_nn] with x hx
      rw [Real.div_rpow hx hC_pos.le, div_eq_inv_mul, ← Real.rpow_neg hC_pos.le]
    exact (hH_int.const_mul _).congr hcongr.symm
  have hdiff_int : Integrable diff μ :=
    ((hF_int.div_const p).add (hHdiv_int.div_const q)).sub (by
      simpa only [mul_div_assoc] using hFH_int.div_const C)
  have hHdiv_val : (∫ x, (H x / C) ^ q ∂μ) = 1 := by
    have hcongr : (fun x => (H x / C) ^ q) =ᵐ[μ] fun x => C ^ (-q) * H x ^ q := by
      filter_upwards [hH_nn] with x hx
      rw [Real.div_rpow hx hC_pos.le, div_eq_inv_mul, ← Real.rpow_neg hC_pos.le]
    rw [integral_congr_ae hcongr, integral_const_mul, hHq_eq, Real.rpow_neg hC_pos.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hC_pos q).ne']
  have hdiff_zero : (∫ x, diff x ∂μ) = 0 := by
    dsimp only [diff]
    have h1 := integral_sub
      (f := fun x => F x ^ p / p + (H x / C) ^ q / q)
      (g := fun x => F x * (H x / C))
      ((hF_int.div_const p).add (hHdiv_int.div_const q))
      (by simpa only [mul_div_assoc] using hFH_int.div_const C)
    have h2 := integral_add (f := fun x => F x ^ p / p) (g := fun x => (H x / C) ^ q / q)
      (hF_int.div_const p) (hHdiv_int.div_const q)
    rw [h1, h2, integral_div, integral_div, hF_unit', hHdiv_val]
    have hFH_div : (∫ x, F x * (H x / C) ∂μ) = 1 := by
      have : (fun x => F x * (H x / C)) = fun x => (F x * H x) / C := by ext x; ring
      rw [this, integral_div, div_self hC_pos.ne']
    rw [hFH_div]
    simp only [one_div]
    linarith [hpq.inv_add_inv_eq_one]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  refine ⟨hHq_eq, ?_⟩
  filter_upwards [hF_nn, hH_nn, hae_zero] with x hx hy hzx
  have heq_y : F x * (H x / C) = F x ^ p / p + (H x / C) ^ q / q :=
    (sub_eq_zero.mp hzx).symm
  have hpow := (Real.young_inequality_eq_iff_of_nonneg hx (div_nonneg hy hC_pos.le) hpq).mp heq_y
  have hpow' := congrArg (fun t : ℝ => t ^ (1 / q)) hpow
  rw [← Real.rpow_mul hx, ← Real.rpow_mul (div_nonneg hy hC_pos.le),
    mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow'
  have hpdivq : p * (1 / q) = p - 1 := by
    dsimp only [q]
    field_simp [hp0.ne', hpm.ne']
  rw [hpdivq] at hpow'
  exact ((eq_div_iff hC_pos.ne').mp hpow').symm.trans (mul_comm _ _)

/-- Rescaling an `Exponents.extremal` pair `(F, G)` produces a positive finite-energy solution
`(U, V)` of the coefficient-one Euler–Lagrange system `e.solves (U, V)` with common energy
`E = C_#^{-n/δ}` (`Path.euler` discharge!). -/
theorem extremal_to_solves {n : ℕ} (e : Global.Exponents n) {f : Global.Pair n}
    (hext : e.extremal f)
    (hC_pos : 0 < e.pairing f)
    (hS_mem : MemLp (e.potential e.β e.γ f.2) (ENNReal.ofReal (e.P + 1)) volume)
    (hSt_mem : MemLp (e.potential e.γ e.β f.1) (ENNReal.ofReal (e.Q + 1)) volume)
    (hS_pos : ∀ᵐ x, 0 < e.potential e.β e.γ f.2 x)
    (hSt_pos : ∀ᵐ y, 0 < e.potential e.γ e.β f.1 y)
    (hadj : ∀ g : Global.Space n → ℝ, MemLp g (ENNReal.ofReal e.r) volume →
      (∫ x, f.1 x * e.potential e.β e.γ g x) = ∫ y, g y * e.potential e.γ e.β f.1 y) :
    let C := e.pairing f
    let E := C ^ (-(n : ℝ) / (e.α - e.β - e.γ))
    let U : Global.Space n → ℝ := fun x => E ^ (1 / (e.P + 1)) * f.1 x ^ (e.p - 1)
    let V : Global.Space n → ℝ := fun y => E ^ (1 / (e.Q + 1)) * f.2 y ^ (e.r - 1)
    e.solves (U, V) ∧ (∫ x, U x ^ (e.P + 1)) = E ∧ (∫ y, V y ^ (e.Q + 1)) = E := by
  intro C E U V
  have hadm := e.admissible
  have hid := Riesz.steinWeiss hadm
  have hp : 1 < e.p := hid.p_gt
  have hr : 1 < e.r := hid.r_gt
  have hpm : 0 < e.p - 1 := sub_pos.mpr hp
  have hrm : 0 < e.r - 1 := sub_pos.mpr hr
  have hP_pos : 0 < e.P := div_pos zero_lt_one hpm
  have hQ_pos : 0 < e.Q := div_pos zero_lt_one hrm
  have hP1 : e.P + 1 = e.p / (e.p - 1) := by
    unfold Global.Exponents.P
    field_simp [hpm.ne']
    ring
  have hQ1 : e.Q + 1 = e.r / (e.r - 1) := by
    unfold Global.Exponents.Q
    field_simp [hrm.ne']
    ring
  have hδ : 0 < e.α - e.β - e.γ := by linarith [hadm.strict]
  have hn : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hadm.dim
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hC_pos _
  -- Apply Euler–Lagrange to the left component
  have hEL_left := euler_lagrange_of_extremal hp hext.1.1 (hext.2.1.mono fun _ h => h.1)
    hext.1.2.2.1 (hP1 ▸ hS_mem) (hS_pos.mono fun _ h => h.le) hC_pos
    (fun g hg hgu => hext.2.2 (g, f.2) ⟨hg, hext.1.2.1, hgu, hext.1.2.2.2⟩)
  -- Apply Euler–Lagrange to the right component via adjoint symmetry
  have hC_right : (∫ y, f.2 y * e.potential e.γ e.β f.1 y) = C :=
    (hadj f.2 hext.1.2.1).symm
  have hEL_right := euler_lagrange_of_extremal hr hext.1.2.1 (hext.2.1.mono fun _ h => h.2)
    hext.1.2.2.2 (hQ1 ▸ hSt_mem) (hSt_pos.mono fun _ h => h.le) (hC_right.symm ▸ hC_pos)
    (fun g hg hgu => by
      rw [← hadj g hg, hC_right]
      exact hext.2.2 (f.1, g) ⟨hext.1.1, hg, hext.1.2.2.1, hgu⟩)
  rw [hC_right] at hEL_right
  -- Positivity a.e. of f.1, f.2, U, V
  have hf1_pos : ∀ᵐ x, 0 < f.1 x := by
    filter_upwards [hext.2.1, hS_pos, hEL_left.2] with x hnn hs heq
    have hpow : 0 < f.1 x ^ (e.p - 1) := pos_of_mul_pos_right (heq ▸ hs) hC_pos.le
    rcases lt_or_eq_of_le hnn.1 with hlt | heq0
    · exact hlt
    · exfalso; rw [← heq0, Real.zero_rpow hpm.ne'] at hpow; exact lt_irrefl 0 hpow
  have hf2_pos : ∀ᵐ y, 0 < f.2 y := by
    filter_upwards [hext.2.1, hSt_pos, hEL_right.2] with y hnn hs heq
    have hpow : 0 < f.2 y ^ (e.r - 1) := pos_of_mul_pos_right (heq ▸ hs) hC_pos.le
    rcases lt_or_eq_of_le hnn.2 with hlt | heq0
    · exact hlt
    · exfalso; rw [← heq0, Real.zero_rpow hrm.ne'] at hpow; exact lt_irrefl 0 hpow
  have hUV_pos : ∀ᵐ x, 0 < U x ∧ 0 < V x := by
    filter_upwards [hf1_pos, hf2_pos] with x h1 h2
    exact ⟨mul_pos (Real.rpow_pos_of_pos hE_pos _) (Real.rpow_pos_of_pos h1 _),
      mul_pos (Real.rpow_pos_of_pos hE_pos _) (Real.rpow_pos_of_pos h2 _)⟩
  -- Critical scaling exponent identities
  have hcrit : 1 / e.p + 1 / e.r = 1 + (e.α - e.β - e.γ) / (n : ℝ) := by
    have hhyp := hadm.hyperbola
    have h1 : (e.β + e.γ + (n : ℝ) - e.α) / (n : ℝ) = 1 - (e.α - e.β - e.γ) / (n : ℝ) := by
      field_simp [hn.ne']; ring
    linarith
  have hscale_L : E ^ (e.Q / (e.Q + 1)) * C = E ^ (1 / (e.P + 1)) := by
    have hexp1 : e.Q / (e.Q + 1) = 1 / e.r := by
      rw [hQ1]; unfold Global.Exponents.Q
      have hr0 : e.r ≠ 0 := (zero_lt_one.trans hr).ne'
      field_simp [hrm.ne', hr0]
    have hexp2 : 1 / (e.P + 1) = 1 - 1 / e.p := by
      rw [hP1]
      have hp0 : e.p ≠ 0 := (zero_lt_one.trans hp).ne'
      field_simp [hpm.ne', hp0]
    have hdiff : e.Q / (e.Q + 1) - 1 / (e.P + 1) = (e.α - e.β - e.γ) / (n : ℝ) := by
      rw [hexp1, hexp2]; linarith
    have hCeq : C = E ^ (-((e.α - e.β - e.γ) / (n : ℝ))) := by
      dsimp only [E]
      rw [← Real.rpow_mul hC_pos.le]
      have : -(n : ℝ) / (e.α - e.β - e.γ) * -((e.α - e.β - e.γ) / (n : ℝ)) = 1 := by
        field_simp [hδ.ne', hn.ne']
      rw [this, Real.rpow_one]
    rw [hCeq, ← Real.rpow_add hE_pos]
    congr 1; linarith
  have hscale_R : E ^ (e.P / (e.P + 1)) * C = E ^ (1 / (e.Q + 1)) := by
    have hexp1 : e.P / (e.P + 1) = 1 / e.p := by
      rw [hP1]; unfold Global.Exponents.P
      have hp0 : e.p ≠ 0 := (zero_lt_one.trans hp).ne'
      field_simp [hpm.ne', hp0]
    have hexp2 : 1 / (e.Q + 1) = 1 - 1 / e.r := by
      rw [hQ1]
      have hr0 : e.r ≠ 0 := (zero_lt_one.trans hr).ne'
      field_simp [hrm.ne', hr0]
    have hdiff : e.P / (e.P + 1) - 1 / (e.Q + 1) = (e.α - e.β - e.γ) / (n : ℝ) := by
      rw [hexp1, hexp2]; linarith
    have hCeq : C = E ^ (-((e.α - e.β - e.γ) / (n : ℝ))) := by
      dsimp only [E]
      rw [← Real.rpow_mul hC_pos.le]
      have : -(n : ℝ) / (e.α - e.β - e.γ) * -((e.α - e.β - e.γ) / (n : ℝ)) = 1 := by
        field_simp [hδ.ne', hn.ne']
      rw [this, Real.rpow_one]
    rw [hCeq, ← Real.rpow_add hE_pos]
    congr 1; linarith
  -- Energy integrals and MemLp
  have hUpow : (fun x => U x ^ (e.P + 1)) =ᵐ[volume] fun x => E * |f.1 x| ^ e.p := by
    filter_upwards [hext.2.1] with x hnn
    dsimp only [U]
    rw [abs_of_nonneg hnn.1, Real.mul_rpow (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hnn.1 _),
      ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hnn.1,
      one_div_mul_cancel (by linarith : e.P + 1 ≠ 0), Real.rpow_one]
    have : (e.p - 1) * (e.P + 1) = e.p := by rw [hP1]; field_simp [hpm.ne']
    rw [this]
  have hVpow : (fun y => V y ^ (e.Q + 1)) =ᵐ[volume] fun y => E * |f.2 y| ^ e.r := by
    filter_upwards [hext.2.1] with y hnn
    dsimp only [V]
    rw [abs_of_nonneg hnn.2, Real.mul_rpow (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hnn.2 _),
      ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hnn.2,
      one_div_mul_cancel (by linarith : e.Q + 1 ≠ 0), Real.rpow_one]
    have : (e.r - 1) * (e.Q + 1) = e.r := by rw [hQ1]; field_simp [hrm.ne']
    rw [this]
  have hU_en : (∫ x, U x ^ (e.P + 1)) = E := by
    rw [integral_congr_ae hUpow, integral_const_mul, hext.1.2.2.1, mul_one]
  have hV_en : (∫ y, V y ^ (e.Q + 1)) = E := by
    rw [integral_congr_ae hVpow, integral_const_mul, hext.1.2.2.2, mul_one]
  have hf1p_int : Integrable (fun x => |f.1 x| ^ e.p) volume := by
    have h1 := hext.1.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] at h1
  have hf2r_int : Integrable (fun y => |f.2 y| ^ e.r) volume := by
    have h1 := hext.1.2.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hr)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (zero_lt_one.trans hr).le] at h1
  have hU_mem : MemLp U (ENNReal.ofReal (e.P + 1)) volume := by
    refine memLp_of_integrable_abs_rpow (by positivity)
      (aestronglyMeasurable_const.mul
        (hext.1.1.aestronglyMeasurable.aemeasurable.pow_const (e.p - 1)).aestronglyMeasurable) ?_
    refine (hf1p_int.const_mul E).congr ?_
    filter_upwards [hUV_pos, hUpow] with x hpos hpow
    rw [abs_of_pos hpos.1, hpow]
  have hV_mem : MemLp V (ENNReal.ofReal (e.Q + 1)) volume := by
    refine memLp_of_integrable_abs_rpow (by positivity)
      (aestronglyMeasurable_const.mul
        (hext.1.2.1.aestronglyMeasurable.aemeasurable.pow_const (e.r - 1)).aestronglyMeasurable) ?_
    refine (hf2r_int.const_mul E).congr ?_
    filter_upwards [hUV_pos, hVpow] with y hpos hpow
    rw [abs_of_pos hpos.2, hpow]
  -- Potential equations `U = S(V^Q)` and `V = S^*(U^P)` a.e.
  have hVQ : (fun y => V y ^ e.Q) =ᵐ[volume] fun y => E ^ (e.Q / (e.Q + 1)) * f.2 y := by
    filter_upwards [hext.2.1] with y hnn
    dsimp only [V]
    rw [Real.mul_rpow (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hnn.2 _),
      ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hnn.2, one_div_mul_eq_div]
    have : (e.r - 1) * e.Q = 1 := by unfold Global.Exponents.Q; field_simp [hrm.ne']
    rw [this, Real.rpow_one]
  have hUP : (fun x => U x ^ e.P) =ᵐ[volume] fun x => E ^ (e.P / (e.P + 1)) * f.1 x := by
    filter_upwards [hext.2.1] with x hnn
    dsimp only [U]
    rw [Real.mul_rpow (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hnn.1 _),
      ← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hnn.1, one_div_mul_eq_div]
    have : (e.p - 1) * e.P = 1 := by unfold Global.Exponents.P; field_simp [hpm.ne']
    rw [this, Real.rpow_one]
  have hpot_U : U =ᵐ[volume] e.potential e.β e.γ (fun y => V y ^ e.Q) := by
    filter_upwards [hEL_left.2] with x hx
    change ‖x‖ ^ (-e.β) * ∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * f.2 y =
      C * f.1 x ^ (e.p - 1) at hx
    unfold Global.Exponents.potential
    have hint_eq : (∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * V y ^ e.Q) =
        E ^ (e.Q / (e.Q + 1)) * ∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * f.2 y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hVQ.mono fun y hy => ?_)
      dsimp only at hy ⊢
      rw [hy]; ring
    rw [hint_eq, ← mul_left_comm, hx]
    dsimp only [U]
    rw [← mul_assoc, hscale_L]
  have hpot_V : V =ᵐ[volume] e.potential e.γ e.β (fun x => U x ^ e.P) := by
    filter_upwards [hEL_right.2] with y hy
    change ‖y‖ ^ (-e.γ) * ∫ x, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) y x * ‖x‖ ^ (-e.β) * f.1 x =
      C * f.2 y ^ (e.r - 1) at hy
    unfold Global.Exponents.potential
    have hint_eq : (∫ x, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) y x * ‖x‖ ^ (-e.β) * U x ^ e.P) =
        E ^ (e.P / (e.P + 1)) * ∫ x, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) y x * ‖x‖ ^ (-e.β) * f.1 x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hUP.mono fun x hx => ?_)
      dsimp only at hx ⊢
      rw [hx]; ring
    rw [hint_eq, ← mul_left_comm, hy]
    dsimp only [V]
    rw [← mul_assoc, hscale_R]
  exact ⟨⟨hUV_pos, hU_mem, hV_mem, hpot_U, hpot_V⟩, hU_en, hV_en⟩

end EulerLagrange

/-! ## Section 3: Second Variation Inequality (`Path.variation`: `PQ * D.second ≤ 1`) -/

section SecondVariation

/-- Elementary cubic remainder bound for `(1 + u)^p` on `[-1/2, 1/2]` (`p > 1`), proved from
first principles by three applications of the mean value theorem. -/
theorem rpow_one_add_sub_quadratic_le (p : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(1 + u) ^ p - (1 + p * u + (p * (p - 1) / 2) * u ^ 2)| ≤ K * |u| ^ 3 := by
  let M3 : ℝ := |p * (p - 1) * (p - 2)| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3))
  have hM3_nn : 0 ≤ M3 := by positivity
  refine ⟨M3, hM3_nn, fun u hu => ?_⟩
  let g : ℝ → ℝ := fun t => (1 + t) ^ p - (1 + p * t + (p * (p - 1) / 2) * t ^ 2)
  let g1 : ℝ → ℝ := fun t => p * (1 + t) ^ (p - 1) - p - p * (p - 1) * t
  let g2 : ℝ → ℝ := fun t => p * (p - 1) * ((1 + t) ^ (p - 2) - 1)
  let g3 : ℝ → ℝ := fun t => p * (p - 1) * (p - 2) * (1 + t) ^ (p - 3)
  have hpos : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + t := fun t ht => by linarith [ht.1]
  have hg1 : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g (g1 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have := ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inl (hpos t ht).ne')
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ => 1 + p * x + (p * (p - 1) / 2) * x ^ 2)
        (0 + p * 1 + (p * (p - 1) / 2) * (2 * t ^ 1)) t := by
      refine ((hasDerivAt_const t 1).add ((hasDerivAt_id t).const_mul p)).add ?_
      exact ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) / 2))
    exact (h1.sub h2).congr_deriv (by dsimp only [g1]; ring)
  have hg2 : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g1 (g2 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => p * (1 + x) ^ (p - 1)) (p * ((p - 1) * (1 + t) ^ (p - 2))) t := by
      have := (((hasDerivAt_id t).const_add 1).rpow_const (p := p - 1)
        (Or.inl (hpos t ht).ne')).const_mul p
      exact this.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring]; simp)
    have h2 : HasDerivAt (fun x : ℝ => p * (p - 1) * x) (p * (p - 1) * 1) t :=
      (hasDerivAt_id t).const_mul (p * (p - 1))
    exact ((h1.sub (hasDerivAt_const t p)).sub h2).congr_deriv (by dsimp only [g2]; ring)
  have hg3 : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt g2 (g3 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (p - 2) - 1) ((p - 2) * (1 + t) ^ (p - 3)) t := by
      have := (((hasDerivAt_id t).const_add 1).rpow_const (p := p - 2)
        (Or.inl (hpos t ht).ne')).sub (hasDerivAt_const t 1)
      exact this.congr_deriv (by rw [show p - 2 - 1 = p - 3 by ring]; simp)
    exact (h1.const_mul (p * (p - 1))).congr_deriv (by dsimp only [g3]; ring)
  have hg3_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ‖g3 t‖ ≤ M3 := by
    intro t ht
    rw [Real.norm_eq_abs]
    dsimp only [g3, M3]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos t ht) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total (p - 3) 0 with hle | hge
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [ht.1]) hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (hpos t ht).le (by linarith [ht.2]) hge).trans (le_max_right _ _)
  let r : ℝ := |u|
  have hr_le : r ≤ 1 / 2 := hu
  have hsub : Icc (-r) r ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := Icc_subset_Icc (by linarith) hr_le
  have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [abs_nonneg u], abs_nonneg u⟩
  have hu_mem : u ∈ Icc (-r) r := ⟨neg_abs_le u, le_abs_self u⟩
  have hg2_bound : ∀ t ∈ Icc (-r) r, ‖g2 t‖ ≤ M3 * r := by
    intro t ht
    have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg3 x (hsub hx)).hasDerivWithinAt) (fun x hx => hg3_bound x (hsub hx)) h0_mem ht
    have hg20 : g2 0 = 0 := by simp [g2]
    rw [hg20, sub_zero, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hM3_nn)
  have hg1_bound : ∀ t ∈ Icc (-r) r, ‖g1 t‖ ≤ M3 * r ^ 2 := by
    intro t ht
    have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg2 x (hsub hx)).hasDerivWithinAt) hg2_bound h0_mem ht
    have hg10 : g1 0 = 0 := by simp [g1]
    rw [hg10, sub_zero, sub_zero, Real.norm_eq_abs] at h
    have hab : |t| ≤ r := abs_le.mpr ht
    calc
      ‖g1 t‖ ≤ M3 * r * |t| := h
      _ ≤ M3 * r * r := mul_le_mul_of_nonneg_left hab (mul_nonneg hM3_nn (abs_nonneg u))
      _ = M3 * r ^ 2 := by ring
  have hg_bound := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hg1 x (hsub hx)).hasDerivWithinAt) hg1_bound h0_mem hu_mem
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hg_bound
  simpa only [g, r, pow_succ, mul_assoc] using hg_bound

/-- Second variation quadratic bound on bounded centered perturbations `(h, k)` for any
bilinear pairing controlled by the `L^p × L^r` norms (`1 < p, r < ∞`). -/
theorem second_variation_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {h : α → ℝ} {k : β → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmh : AEStronglyMeasurable h μ) (hmk : AEStronglyMeasurable k ν)
    (hbh : ∀ᵐ x ∂μ, |h x| ≤ B) (hbk : ∀ᵐ y ∂ν, |k y| ≤ B)
    (hch : (∫ x, h x ∂μ) = 0) (hck : (∫ y, k y ∂ν) = 0)
    {Jhk : ℝ}
    (hvar : ∀ ε : ℝ, 0 < ε → ε * B ≤ 1 / 2 →
      1 + ε ^ 2 * Jhk ≤
        (∫ x, (1 + ε * h x) ^ p ∂μ) ^ (1 / p) * (∫ y, (1 + ε * k y) ^ r ∂ν) ^ (1 / r)) :
    Jhk ≤ ((p - 1) / 2) * (∫ x, h x ^ 2 ∂μ) + ((r - 1) / 2) * (∫ y, k y ^ 2 ∂ν) := by
  obtain ⟨Kp, hKp, htp⟩ := rpow_one_add_sub_quadratic_le p
  obtain ⟨Kr, hKr, htr⟩ := rpow_one_add_sub_quadratic_le r
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hh_int : Integrable h μ :=
    Integrable.of_bound hmh B (hbh.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  have hk_int : Integrable k ν :=
    Integrable.of_bound hmk B (hbk.mono fun y hy => by simpa [Real.norm_eq_abs] using hy)
  have hh2_int : Integrable (fun x => h x ^ 2) μ :=
    Integrable.of_bound (hmh.pow 2) (B ^ 2) (hbh.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hk2_int : Integrable (fun y => k y ^ 2) ν :=
    Integrable.of_bound (hmk.pow 2) (B ^ 2) (hbk.mono fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  let A : ℝ := ((p - 1) / 2) * ∫ x, h x ^ 2 ∂μ
  let D : ℝ := ((r - 1) / 2) * ∫ y, k y ^ 2 ∂ν
  let Cp : ℝ := Kp * B ^ 3 / p
  let Cr : ℝ := Kr * B ^ 3 / r
  have hstep : ∀ ε : ℝ, 0 < ε → ε * B ≤ 1 / 2 →
      Jhk ≤ A + D + ε * (Cp + Cr + ε * (A + ε * Cp) * (D + ε * Cr)) := by
    intro ε hε hεB
    have hph : (∫ x, (1 + ε * h x) ^ p ∂μ) ≤
        1 + ε ^ 2 * (p * (p - 1) / 2) * (∫ x, h x ^ 2 ∂μ) + ε ^ 3 * (Kp * B ^ 3) := by
      have hrhs_int : Integrable (fun x =>
          1 + p * (ε * h x) + (p * (p - 1) / 2) * (ε * h x) ^ 2 + Kp * (ε * B) ^ 3) μ :=
        (((integrable_const (1 : ℝ)).add ((hh_int.const_mul ε).const_mul p)).add
          (by
            have : (fun x => (p * (p - 1) / 2) * (ε * h x) ^ 2) =
                fun x => (p * (p - 1) / 2 * ε ^ 2) * h x ^ 2 := by ext x; ring
            rw [this]; exact hh2_int.const_mul _)).add (integrable_const _)
      have hlhs_int : Integrable (fun x => (1 + ε * h x) ^ p) μ := by
        refine Integrable.of_bound
          ((aestronglyMeasurable_const.add (hmh.const_mul ε)).aemeasurable.pow_const p).aestronglyMeasurable
          ((3 / 2 : ℝ) ^ p) ?_
        filter_upwards [hbh] with x hx
        have hab : |ε * h x| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hx hε.le).trans hεB
        have hpos1 : 0 ≤ 1 + ε * h x := by linarith [(abs_le.mp hab).1]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1 p)]
        exact Real.rpow_le_rpow hpos1 (by linarith [(abs_le.mp hab).2]) hp0.le
      have hmono := integral_mono_ae hlhs_int hrhs_int (by
        filter_upwards [hbh] with x hx
        have hab : |ε * h x| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hx hε.le).trans hεB
        have h1 := (abs_le.mp (htp (ε * h x) hab)).2
        have h2 : |ε * h x| ^ 3 ≤ (ε * B) ^ 3 := by
          rw [abs_mul, abs_of_pos hε]
          exact pow_le_pow_left₀ (mul_nonneg hε.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hx hε.le) 3
        linarith [mul_le_mul_of_nonneg_left h2 hKp])
      refine hmono.trans_eq ?_
      have he1 : (fun x => (p * (p - 1) / 2) * (ε * h x) ^ 2) =
          fun x => (ε ^ 2 * (p * (p - 1) / 2)) * h x ^ 2 := by ext x; ring
      have ha1 := integral_add
        (f := fun x => 1 + p * (ε * h x) + (p * (p - 1) / 2) * (ε * h x) ^ 2)
        (g := fun _ => Kp * (ε * B) ^ 3)
        (((integrable_const (1 : ℝ)).add ((hh_int.const_mul ε).const_mul p)).add
          (he1 ▸ hh2_int.const_mul _)) (integrable_const _)
      have ha2 := integral_add
        (f := fun x => 1 + p * (ε * h x))
        (g := fun x => (p * (p - 1) / 2) * (ε * h x) ^ 2)
        ((integrable_const (1 : ℝ)).add ((hh_int.const_mul ε).const_mul p))
        (he1 ▸ hh2_int.const_mul _)
      have ha3 := integral_add (f := fun _ : α => (1 : ℝ)) (g := fun x => p * (ε * h x))
        (integrable_const (1 : ℝ)) ((hh_int.const_mul ε).const_mul p)
      rw [ha1, ha2, ha3, he1, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, integral_const, probReal_univ, one_smul, one_smul, hch]
      ring
    have hpk : (∫ y, (1 + ε * k y) ^ r ∂ν) ≤
        1 + ε ^ 2 * (r * (r - 1) / 2) * (∫ y, k y ^ 2 ∂ν) + ε ^ 3 * (Kr * B ^ 3) := by
      have hrhs_int : Integrable (fun y =>
          1 + r * (ε * k y) + (r * (r - 1) / 2) * (ε * k y) ^ 2 + Kr * (ε * B) ^ 3) ν :=
        (((integrable_const (1 : ℝ)).add ((hk_int.const_mul ε).const_mul r)).add
          (by
            have : (fun y => (r * (r - 1) / 2) * (ε * k y) ^ 2) =
                fun y => (r * (r - 1) / 2 * ε ^ 2) * k y ^ 2 := by ext y; ring
            rw [this]; exact hk2_int.const_mul _)).add (integrable_const _)
      have hlhs_int : Integrable (fun y => (1 + ε * k y) ^ r) ν := by
        refine Integrable.of_bound
          ((aestronglyMeasurable_const.add (hmk.const_mul ε)).aemeasurable.pow_const r).aestronglyMeasurable
          ((3 / 2 : ℝ) ^ r) ?_
        filter_upwards [hbk] with y hy
        have hab : |ε * k y| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hy hε.le).trans hεB
        have hpos1 : 0 ≤ 1 + ε * k y := by linarith [(abs_le.mp hab).1]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1 r)]
        exact Real.rpow_le_rpow hpos1 (by linarith [(abs_le.mp hab).2]) hr0.le
      have hmono := integral_mono_ae hlhs_int hrhs_int (by
        filter_upwards [hbk] with y hy
        have hab : |ε * k y| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hy hε.le).trans hεB
        have h1 := (abs_le.mp (htr (ε * k y) hab)).2
        have h2 : |ε * k y| ^ 3 ≤ (ε * B) ^ 3 := by
          rw [abs_mul, abs_of_pos hε]
          exact pow_le_pow_left₀ (mul_nonneg hε.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hy hε.le) 3
        linarith [mul_le_mul_of_nonneg_left h2 hKr])
      refine hmono.trans_eq ?_
      have he1 : (fun y => (r * (r - 1) / 2) * (ε * k y) ^ 2) =
          fun y => (ε ^ 2 * (r * (r - 1) / 2)) * k y ^ 2 := by ext y; ring
      have ha1 := integral_add
        (f := fun y => 1 + r * (ε * k y) + (r * (r - 1) / 2) * (ε * k y) ^ 2)
        (g := fun _ => Kr * (ε * B) ^ 3)
        (((integrable_const (1 : ℝ)).add ((hk_int.const_mul ε).const_mul r)).add
          (he1 ▸ hk2_int.const_mul _)) (integrable_const _)
      have ha2 := integral_add
        (f := fun y => 1 + r * (ε * k y))
        (g := fun y => (r * (r - 1) / 2) * (ε * k y) ^ 2)
        ((integrable_const (1 : ℝ)).add ((hk_int.const_mul ε).const_mul r))
        (he1 ▸ hk2_int.const_mul _)
      have ha3 := integral_add (f := fun _ : β => (1 : ℝ)) (g := fun y => r * (ε * k y))
        (integrable_const (1 : ℝ)) ((hk_int.const_mul ε).const_mul r)
      rw [ha1, ha2, ha3, he1, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, integral_const, probReal_univ, one_smul, one_smul, hck]
      ring
    -- Apply Bernoulli `(1 + x)^{1/p} ≤ 1 + x / p`
    have hnn_h : 0 ≤ ∫ x, (1 + ε * h x) ^ p ∂μ :=
      integral_nonneg_of_ae (hbh.mono fun x hx => by
        have hab : |ε * h x| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hx hε.le).trans hεB
        exact Real.rpow_nonneg (by linarith [(abs_le.mp hab).1]) p)
    have hnn_k : 0 ≤ ∫ y, (1 + ε * k y) ^ r ∂ν :=
      integral_nonneg_of_ae (hbk.mono fun y hy => by
        have hab : |ε * k y| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hε]
          exact (mul_le_mul_of_nonneg_left hy hε.le).trans hεB
        exact Real.rpow_nonneg (by linarith [(abs_le.mp hab).1]) r)
    have hbern_p : (∫ x, (1 + ε * h x) ^ p ∂μ) ^ (1 / p) ≤ 1 + ε ^ 2 * (A + ε * Cp) := by
      have hx_nn : 0 ≤ ε ^ 2 * (p * (p - 1) / 2) * (∫ x, h x ^ 2 ∂μ) + ε ^ 3 * (Kp * B ^ 3) := by
        have : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        positivity
      have h1 := Real.rpow_le_rpow hnn_h (by linarith :
        (∫ x, (1 + ε * h x) ^ p ∂μ) ≤
          1 + (ε ^ 2 * (p * (p - 1) / 2) * (∫ x, h x ^ 2 ∂μ) + ε ^ 3 * (Kp * B ^ 3)))
        (one_div_nonneg.mpr hp0.le)
      have h2 := rpow_one_add_le_one_add_mul_self (by linarith : (-1 : ℝ) ≤
        ε ^ 2 * (p * (p - 1) / 2) * (∫ x, h x ^ 2 ∂μ) + ε ^ 3 * (Kp * B ^ 3))
        (one_div_nonneg.mpr hp0.le) (div_le_one_of_le₀ hp.le hp0.le)
      refine h1.trans (h2.trans_eq ?_)
      dsimp only [A, Cp]
      field_simp [hp0.ne']
    have hbern_r : (∫ y, (1 + ε * k y) ^ r ∂ν) ^ (1 / r) ≤ 1 + ε ^ 2 * (D + ε * Cr) := by
      have hx_nn : 0 ≤ ε ^ 2 * (r * (r - 1) / 2) * (∫ y, k y ^ 2 ∂ν) + ε ^ 3 * (Kr * B ^ 3) := by
        have : 0 ≤ ∫ y, k y ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
        positivity
      have h1 := Real.rpow_le_rpow hnn_k (by linarith :
        (∫ y, (1 + ε * k y) ^ r ∂ν) ≤
          1 + (ε ^ 2 * (r * (r - 1) / 2) * (∫ y, k y ^ 2 ∂ν) + ε ^ 3 * (Kr * B ^ 3)))
        (one_div_nonneg.mpr hr0.le)
      have h2 := rpow_one_add_le_one_add_mul_self (by linarith : (-1 : ℝ) ≤
        ε ^ 2 * (r * (r - 1) / 2) * (∫ y, k y ^ 2 ∂ν) + ε ^ 3 * (Kr * B ^ 3))
        (one_div_nonneg.mpr hr0.le) (div_le_one_of_le₀ hr.le hr0.le)
      refine h1.trans (h2.trans_eq ?_)
      dsimp only [D, Cr]
      field_simp [hr0.ne']
    have hprod := (hvar ε hε hεB).trans (mul_le_mul hbern_p hbern_r
      (Real.rpow_nonneg hnn_k _) (by
        have hA_nn : 0 ≤ A := mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _)
        have hCp_nn : 0 ≤ Cp := by positivity
        positivity))
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    apply le_of_mul_le_mul_left _ hε2
    linarith
  -- Pass `ε ↓ 0`
  have hlim : Tendsto (fun ε : ℝ => A + D + ε * (Cp + Cr + ε * (A + ε * Cp) * (D + ε * Cr)))
      (𝓝[>] (0 : ℝ)) (𝓝 (A + D)) := by
    have hc : Continuous (fun ε : ℝ => A + D + ε * (Cp + Cr + ε * (A + ε * Cp) * (D + ε * Cr))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  have hδ : 0 < (1 / (2 * (B + 1))) := by positivity
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ] with ε hε hεIoo
  have hεB : ε * B ≤ 1 / 2 := by
    have h1 : ε * B ≤ ε * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have h2 : ε * (B + 1) ≤ (1 / (2 * (B + 1))) * (B + 1) :=
      mul_le_mul_of_nonneg_right hεIoo.2.le (by positivity)
    have h3 : (1 / (2 * (B + 1))) * (B + 1) = 1 / 2 := by
      field_simp [(show (0 : ℝ) < B + 1 by positivity).ne']
    linarith
  exact hstep ε hε hεB

/-- Truncation and recentering approximates any centered `L²` function on a probability space
by bounded centered `L²` functions. -/
theorem exists_bounded_centered_approx {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (f : Riesz.L2 μ) (hf : Riesz.Centered f) :
    ∃ (seq : ℕ → Riesz.L2 μ) (B : ℕ → ℝ),
      (∀ n, 0 ≤ B n ∧ Riesz.Centered (seq n) ∧ ∀ᵐ x ∂μ, |seq n x| ≤ B n) ∧
      Tendsto seq atTop (𝓝 f) := by
  let t : ℕ → ℝ → ℝ := fun n x => max (-(n : ℝ)) (min (f x) (n : ℝ))
  let m : ℕ → ℝ := fun n => ∫ x, t n x ∂μ
  let g : ℕ → ℝ → ℝ := fun n x => t n x - m n
  have htm : ∀ n, AEStronglyMeasurable (t n) μ := fun n =>
    aestronglyMeasurable_const.sup ((Lp.memLp f).aestronglyMeasurable.inf aestronglyMeasurable_const)
  have htb : ∀ n x, |t n x| ≤ (n : ℝ) := fun n x => by
    dsimp only [t]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩
  have htle : ∀ n x, |t n x| ≤ |f x| := fun n x => by
    dsimp only [t]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        rcases le_total (-(n : ℝ)) (f x) with h1 | h1
        · exact Or.inr (le_min (neg_abs_le _) (by linarith [abs_nonneg (f x)]))
        · exact Or.inl (by linarith [neg_abs_le (f x)]))
    · exact max_le (by linarith [abs_nonneg (f x)]) ((min_le_left _ _).trans (le_abs_self _))
  have hmem_t : ∀ n, MemLp (t n) 2 μ := fun n =>
    MemLp.of_bound (htm n) (n : ℝ) (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htb n x)
  have hmem_g : ∀ n, MemLp (g n) 2 μ := fun n => (hmem_t n).sub (memLp_const (m n))
  let seq : ℕ → Riesz.L2 μ := fun n => (hmem_g n).toLp (g n)
  let B : ℕ → ℝ := fun n => (n : ℝ) + |m n|
  refine ⟨seq, B, ?_, ?_⟩
  · intro n
    refine ⟨by positivity, ?_, ?_⟩
    · unfold Riesz.Centered
      rw [integral_congr_ae (hmem_g n).coeFn_toLp]
      dsimp only [g, m]
      rw [integral_sub ((hmem_t n).integrable (by norm_num)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    · filter_upwards [(hmem_g n).coeFn_toLp] with x hx
      rw [hx]
      dsimp only [g, B]
      exact (abs_sub _ _).trans (add_le_add (htb n x) le_rfl)
  · have hpt : ∀ x, Tendsto (fun n : ℕ => t n x) atTop (𝓝 (f x)) := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt |f x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hfx : |f x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
      dsimp only [t]
      rw [min_eq_left (le_trans (le_abs_self _) hfx), max_eq_right (by linarith [(abs_le.mp hfx).1])]
    have hm_lim : Tendsto m atTop (𝓝 0) := by
      rw [← hf]
      refine tendsto_integral_of_dominated_convergence (fun x => |f x|) htm
        ((Lp.memLp f).integrable (by norm_num)).norm ?_ (ae_of_all _ hpt)
      intro n
      exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htle n x
    have hsq_lim : Tendsto (fun n : ℕ => ∫ x, (g n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hm_le : ∀ n, |m n| ≤ ∫ x, |f x| ∂μ := fun n => by
        dsimp only [m]
        calc
          |∫ x, t n x ∂μ| ≤ ∫ x, |t n x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (t n)
          _ ≤ ∫ x, |f x| ∂μ :=
            integral_mono_ae ((hmem_t n).integrable (by norm_num)).abs
              ((Lp.memLp f).integrable (by norm_num)).abs (ae_of_all _ (htle n))
      let Mf := ∫ x, |f x| ∂μ
      have hdom_int : Integrable (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2) μ :=
        ((Lp.memLp f).integrable_sq.const_mul 8).add (integrable_const _)
      have hlim0 : (∫ x : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← hlim0]
      refine tendsto_integral_of_dominated_convergence (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2)
        (fun n => ((hmem_g n).sub (Lp.memLp f)).aestronglyMeasurable.pow 2) hdom_int ?_ ?_
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [g]
        have h1 : (t n x - m n - f x) ^ 2 ≤ 2 * (t n x - f x) ^ 2 + 2 * (m n) ^ 2 := by
          nlinarith [sq_nonneg ((t n x - f x) + m n)]
        have h2 : (t n x - f x) ^ 2 ≤ 4 * f x ^ 2 := by
          have h3 : |t n x - f x| ≤ 2 * |f x| := by
            calc
              |t n x - f x| ≤ |t n x| + |f x| := abs_sub _ _
              _ ≤ |f x| + |f x| := add_le_add (htle n x) le_rfl
              _ = 2 * |f x| := by ring
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs, mul_pow, sq_abs] at h4
          linarith
        have h3 : (m n) ^ 2 ≤ Mf ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm_le n) 2
        linarith
      · refine ae_of_all _ fun x => ?_
        have hsub : Tendsto (fun n : ℕ => g n x - f x) atTop (𝓝 (f x - 0 - f x)) :=
          ((hpt x).sub hm_lim).sub tendsto_const_nhds
        simpa using hsub.pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n, ‖seq n - f‖ ^ 2 = ∫ x, (g n x - f x) ^ 2 ∂μ := fun n => by
      rw [Riesz.sq_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (seq n) f, (hmem_g n).coeFn_toLp] with x hsub hgn
      rw [hsub, Pi.sub_apply, hgn]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

/-- Density extension of the second-variation quadratic bound to all centered `L²` vectors,
yielding `P * Q * ‖(C†) h‖^2 ≤ ‖h‖^2` for every centered `h : L2 μ`. -/
theorem second_variation_centered_bound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ}
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hrow : C (Riesz.unitFn ν) = Riesz.unitFn μ)
    (hquad : ∀ (h : Riesz.L2 μ) (k : Riesz.L2 ν) (B : ℝ), 0 ≤ B →
      Riesz.Centered h → Riesz.Centered k →
      (∀ᵐ x ∂μ, |h x| ≤ B) → (∀ᵐ y ∂ν, |k y| ≤ B) →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2) :
    let P := 1 / (p - 1)
    let Q := 1 / (r - 1)
    ∀ h : Riesz.L2 μ, Riesz.Centered h → P * Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  intro P Q
  have hP : 0 < P := div_pos zero_lt_one (sub_pos.mpr hp)
  have hQ : 0 < Q := div_pos zero_lt_one (sub_pos.mpr hr)
  -- First extend the bilinear inequality to all centered `(h, k)` by density
  have hfull : ∀ (h : Riesz.L2 μ) (k : Riesz.L2 ν),
      Riesz.Centered h → Riesz.Centered k →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2 := by
    intro h k hh hk
    obtain ⟨sh, Bh, hsh, hth⟩ := exists_bounded_centered_approx h hh
    obtain ⟨sk, Bk, hsk, htk⟩ := exists_bounded_centered_approx k hk
    have hlhs : Tendsto (fun n => ⟪sh n, C (sk n)⟫) atTop (𝓝 ⟪h, C k⟫) :=
      hth.inner (C.continuous.tendsto k |>.comp htk)
    have hrhs : Tendsto (fun n => ((p - 1) / 2) * ‖sh n‖ ^ 2 + ((r - 1) / 2) * ‖sk n‖ ^ 2)
        atTop (𝓝 (((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2)) :=
      (((hth.norm.pow 2).const_mul _).add ((htk.norm.pow 2).const_mul _))
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
    let B := max (Bh n) (Bk n)
    exact hquad (sh n) (sk n) B (le_trans (hsh n).1 (le_max_left _ _))
      (hsh n).2.1 (hsk n).2.1
      ((hsh n).2.2.mono fun _ hx => hx.trans (le_max_left _ _))
      ((hsk n).2.2.mono fun _ hy => hy.trans (le_max_right _ _))
  -- Now plug in `k = Q • (C†) h`
  intro h hh
  have hCh_cen : Riesz.Centered ((C†) h) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left, hrow, Riesz.unit_inner]
    exact hh
  have hk_cen : Riesz.Centered (Q • (C†) h) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, real_inner_smul_left, Riesz.unit_inner, hCh_cen, mul_zero]
  have hineq := hfull h (Q • (C†) h) hh hk_cen
  rw [map_smul, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hQ.le, mul_pow] at hineq
  have hp1 : p - 1 = P⁻¹ := by dsimp only [P]; simp
  have hr1 : r - 1 = Q⁻¹ := by dsimp only [Q]; simp
  rw [hp1, hr1] at hineq
  have hQeq : Q⁻¹ / 2 * (Q ^ 2 * ‖(C†) h‖ ^ 2) = (Q / 2) * ‖(C†) h‖ ^ 2 := by
    field_simp [hQ.ne']
  rw [hQeq] at hineq
  have hstep : (Q / 2) * ‖(C†) h‖ ^ 2 ≤ (P⁻¹ / 2) * ‖h‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * P by positivity)
  have hL : 2 * P * (Q / 2 * ‖(C†) h‖ ^ 2) = P * Q * ‖(C†) h‖ ^ 2 := by ring
  have hR : 2 * P * (P⁻¹ / 2 * ‖h‖ ^ 2) = ‖h‖ ^ 2 := by field_simp [hP.ne']
  linarith

/-- Direct discharge of `Path.variation`: if `P * Q * ‖(D.C†) h‖^2 ≤ ‖h‖^2` on centered vectors,
then `P * Q * D.second ≤ 1` for `D : Global.RadialData`. -/
theorem radialData_second_variation (D : Global.RadialData) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hcen : ∀ h : Riesz.L2 D.μ, Riesz.Centered h → P * Q * ‖(D.C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    P * Q * D.second ≤ 1 := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hPQ : 0 < P * Q := mul_pos hP hQ
  have hbound : ‖D.T†‖ ≤ (Real.sqrt (P * Q))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    let h := ((Riesz.Dop D.μ)†) v
    obtain ⟨hh_cen, hh_norm⟩ := Riesz.lift_centered v
    have htr : ‖(D.T†) v‖ = ‖(D.C†) h‖ := by
      have := Riesz.transfer_norm D.law D.reprC hh_cen
      rw [Riesz.Dop_coisometry] at this
      exact this
    have hsq := hcen h hh_cen
    rw [← htr, hh_norm] at hsq
    have hsq2 : ‖(D.T†) v‖ ^ 2 ≤ ((Real.sqrt (P * Q))⁻¹ * ‖v‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hPQ.le, inv_mul_eq_div, le_div_iff₀ hPQ, mul_comm]
      exact hsq
    nlinarith [norm_nonneg ((D.T†) v), mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (P * Q))) (norm_nonneg v)]
  have hTnorm : ‖D.T‖ ≤ (Real.sqrt (P * Q))⁻¹ := by
    rwa [← (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map D.T]
  unfold Global.RadialData.second
  have hsq : ‖D.T‖ ^ 2 ≤ (P * Q)⁻¹ := by
    have := pow_le_pow_left₀ (norm_nonneg D.T) hTnorm 2
    rwa [inv_pow, Real.sq_sqrt hPQ.le] at this
  exact (mul_le_mul_of_nonneg_left hsq hPQ.le).trans_eq (mul_inv_cancel₀ hPQ.ne')

/-- Multiplicative variational inequality at an `Exponents.extremal` pair `(F, G)`:
any bounded centered perturbations `(h, k)` satisfy the exact second-order inequality feeding
directly into `second_variation_bounded`. -/
theorem extremal_multiplicative_variation {n : ℕ} (e : Global.Exponents n) {f : Global.Pair n}
    (hext : e.extremal f) (hC_pos : 0 < e.pairing f)
    (hEL_left : e.potential e.β e.γ f.2 =ᵐ[volume] fun x => e.pairing f * f.1 x ^ (e.p - 1))
    (hEL_right : e.potential e.γ e.β f.1 =ᵐ[volume] fun y => e.pairing f * f.2 y ^ (e.r - 1))
    (hbilin : ∀ (a b : Global.Space n → ℝ),
      MemLp a (ENNReal.ofReal e.p) volume → MemLp b (ENNReal.ofReal e.r) volume →
      e.pairing (fun x => f.1 x + a x, fun y => f.2 y + b y) =
        e.pairing f + e.pairing (a, f.2) + e.pairing (f.1, b) + e.pairing (a, b))
    (hadj : ∀ b : Global.Space n → ℝ, MemLp b (ENNReal.ofReal e.r) volume →
      e.pairing (f.1, b) = ∫ y, b y * e.potential e.γ e.β f.1 y)
    {h k : Global.Space n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmh : AEStronglyMeasurable h volume) (hmk : AEStronglyMeasurable k volume)
    (hbh : ∀ᵐ x, |h x| ≤ B) (hbk : ∀ᵐ y, |k y| ≤ B)
    (hch : (∫ x, h x * f.1 x ^ e.p) = 0) (hck : (∫ y, k y * f.2 y ^ e.r) = 0)
    (ε : ℝ) (hε : 0 < ε) (hεB : ε * B ≤ 1 / 2) :
    1 + ε ^ 2 * (e.pairing (fun x => f.1 x * h x, fun y => f.2 y * k y) / e.pairing f) ≤
      (∫ x, (1 + ε * h x) ^ e.p * f.1 x ^ e.p) ^ (1 / e.p) *
      (∫ y, (1 + ε * k y) ^ e.r * f.2 y ^ e.r) ^ (1 / e.r) := by
  have hid := Riesz.steinWeiss e.admissible
  have hp0 : 0 < e.p := zero_lt_one.trans hid.p_gt
  have hr0 : 0 < e.r := zero_lt_one.trans hid.r_gt
  let fε : Global.Space n → ℝ := fun x => f.1 x * (1 + ε * h x)
  let gε : Global.Space n → ℝ := fun y => f.2 y * (1 + ε * k y)
  have hfε_nn : ∀ᵐ x, 0 ≤ 1 + ε * h x := hbh.mono fun x hx => by
    have : |ε * h x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε]; exact (mul_le_mul_of_nonneg_left hx hε.le).trans hεB
    linarith [(abs_le.mp this).1]
  have hgε_nn : ∀ᵐ y, 0 ≤ 1 + ε * k y := hbk.mono fun y hy => by
    have : |ε * k y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε]; exact (mul_le_mul_of_nonneg_left hy hε.le).trans hεB
    linarith [(abs_le.mp this).1]
  have hεB_le : ∀ {x : ℝ}, |x| ≤ B → |ε * x| ≤ 1 / 2 := fun hx => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hx hε.le).trans hεB
  have hfε_mem : MemLp fε (ENNReal.ofReal e.p) volume := by
    refine (hext.1.1.const_mul (3 / 2 : ℝ)).mono
      (hext.1.1.aestronglyMeasurable.mul (aestronglyMeasurable_const.add (hmh.const_mul ε))) ?_
    filter_upwards [hbh] with x hx
    have hab := hεB_le hx
    dsimp only [fε]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [mul_comm (3 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hab).1, (abs_le.mp hab).2]
  have hgε_mem : MemLp gε (ENNReal.ofReal e.r) volume := by
    refine (hext.1.2.1.const_mul (3 / 2 : ℝ)).mono
      (hext.1.2.1.aestronglyMeasurable.mul (aestronglyMeasurable_const.add (hmk.const_mul ε))) ?_
    filter_upwards [hbk] with y hy
    have hab := hεB_le hy
    dsimp only [gε]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [mul_comm (3 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hab).1, (abs_le.mp hab).2]
  have ha_mem : MemLp (fun x => ε * (f.1 x * h x)) (ENNReal.ofReal e.p) volume := by
    refine (hext.1.1.const_mul (ε * B)).mono
      ((hext.1.1.aestronglyMeasurable.mul hmh).const_mul ε) ?_
    filter_upwards [hbh] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos hε, abs_of_nonneg (mul_nonneg hε.le hB)]
    have : ε * (|f.1 x| * |h x|) = (ε * |h x|) * |f.1 x| := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hε.le) (abs_nonneg _)
  have hb_mem : MemLp (fun y => ε * (f.2 y * k y)) (ENNReal.ofReal e.r) volume := by
    refine (hext.1.2.1.const_mul (ε * B)).mono
      ((hext.1.2.1.aestronglyMeasurable.mul hmk).const_mul ε) ?_
    filter_upwards [hbk] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos hε, abs_of_nonneg (mul_nonneg hε.le hB)]
    have : ε * (|f.2 y| * |k y|) = (ε * |k y|) * |f.2 y| := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hε.le) (abs_nonneg _)
  -- Norm integrals are strictly positive
  have hf1p_int : Integrable (fun x => f.1 x ^ e.p) volume := by
    have h1 := hext.1.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (hext.2.1.mono fun x hx => by simp [Real.norm_of_nonneg hx.1])
  have hf2r_int : Integrable (fun y => f.2 y ^ e.r) volume := by
    have h1 := hext.1.2.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h1
    exact h1.congr (hext.2.1.mono fun y hy => by simp [Real.norm_of_nonneg hy.2])
  have hfεp_eq : (fun x => |fε x| ^ e.p) =ᵐ[volume] fun x => (1 + ε * h x) ^ e.p * f.1 x ^ e.p := by
    filter_upwards [hext.2.1, hfε_nn] with x hnn h1
    dsimp only [fε]
    rw [abs_of_nonneg (mul_nonneg hnn.1 h1), Real.mul_rpow hnn.1 h1, mul_comm]
  have hgεr_eq : (fun y => |gε y| ^ e.r) =ᵐ[volume] fun y => (1 + ε * k y) ^ e.r * f.2 y ^ e.r := by
    filter_upwards [hext.2.1, hgε_nn] with y hnn h1
    dsimp only [gε]
    rw [abs_of_nonneg (mul_nonneg hnn.2 h1), Real.mul_rpow hnn.2 h1, mul_comm]
  have hfεp_int : Integrable (fun x => (1 + ε * h x) ^ e.p * f.1 x ^ e.p) volume := by
    have h1 := hfε_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (hfεp_eq.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  have hgεr_int : Integrable (fun y => (1 + ε * k y) ^ e.r * f.2 y ^ e.r) volume := by
    have h1 := hgε_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h1
    exact h1.congr (hgεr_eq.mono fun y hy => by simpa [Real.norm_eq_abs] using hy)
  set Ip := ∫ x, (1 + ε * h x) ^ e.p * f.1 x ^ e.p
  set Ir := ∫ y, (1 + ε * k y) ^ e.r * f.2 y ^ e.r
  have hIp_pos : 0 < Ip := by
    have hlow : (1 / 2 : ℝ) ^ e.p ≤ Ip := by
      have hf1_unit : (∫ x, f.1 x ^ e.p) = 1 := by
        rw [← hext.1.2.2.1]
        exact integral_congr_ae (hext.2.1.mono fun x hx => by dsimp only; rw [abs_of_nonneg hx.1])
      have := integral_mono_ae (hf1p_int.const_mul ((1 / 2 : ℝ) ^ e.p)) hfεp_int (by
        filter_upwards [hext.2.1, hbh] with x hnn hx
        have hab := hεB_le hx
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by norm_num) (by linarith [(abs_le.mp hab).1]) hp0.le)
          (Real.rpow_nonneg hnn.1 e.p))
      rwa [integral_const_mul, hf1_unit, mul_one] at this
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) e.p) hlow
  have hIr_pos : 0 < Ir := by
    have hlow : (1 / 2 : ℝ) ^ e.r ≤ Ir := by
      have hf2_unit : (∫ y, f.2 y ^ e.r) = 1 := by
        rw [← hext.1.2.2.2]
        exact integral_congr_ae (hext.2.1.mono fun y hy => by dsimp only; rw [abs_of_nonneg hy.2])
      have := integral_mono_ae (hf2r_int.const_mul ((1 / 2 : ℝ) ^ e.r)) hgεr_int (by
        filter_upwards [hext.2.1, hbk] with y hnn hy
        have hab := hεB_le hy
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by norm_num) (by linarith [(abs_le.mp hab).1]) hr0.le)
          (Real.rpow_nonneg hnn.2 e.r))
      rwa [integral_const_mul, hf2_unit, mul_one] at this
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) e.r) hlow
  set Np := Ip ^ (1 / e.p)
  set Nr := Ir ^ (1 / e.r)
  have hNp_pos : 0 < Np := Real.rpow_pos_of_pos hIp_pos _
  have hNr_pos : 0 < Nr := Real.rpow_pos_of_pos hIr_pos _
  -- Normalize `(fε, gε)` to a unit pair and apply `hext.2.2`
  let fn : Global.Space n → ℝ := fun x => Np⁻¹ * fε x
  let gn : Global.Space n → ℝ := fun y => Nr⁻¹ * gε y
  have hunit_ng : e.unitPair (fn, gn) := by
    refine ⟨hfε_mem.const_mul _, hgε_mem.const_mul _, ?_, ?_⟩
    · have hpow : (fun x => |fn x| ^ e.p) =ᵐ[volume] fun x => Ip⁻¹ * ((1 + ε * h x) ^ e.p * f.1 x ^ e.p) := by
        filter_upwards [hfεp_eq] with x hx
        dsimp only [fn]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNp_pos),
          Real.mul_rpow (inv_nonneg.mpr hNp_pos.le) (abs_nonneg _), hx,
          Real.inv_rpow hNp_pos.le]
        dsimp only [Np]
        rw [← Real.rpow_mul hIp_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [integral_congr_ae hpow, integral_const_mul, inv_mul_cancel₀ hIp_pos.ne']
    · have hpow : (fun y => |gn y| ^ e.r) =ᵐ[volume] fun y => Ir⁻¹ * ((1 + ε * k y) ^ e.r * f.2 y ^ e.r) := by
        filter_upwards [hgεr_eq] with y hy
        dsimp only [gn]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNr_pos),
          Real.mul_rpow (inv_nonneg.mpr hNr_pos.le) (abs_nonneg _), hy,
          Real.inv_rpow hNr_pos.le]
        dsimp only [Nr]
        rw [← Real.rpow_mul hIr_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
      rw [integral_congr_ae hpow, integral_const_mul, inv_mul_cancel₀ hIr_pos.ne']
  have hscale_pair : ∀ (c₁ c₂ : ℝ) (u v : Global.Space n → ℝ),
      e.pairing (fun x => c₁ * u x, fun y => c₂ * v y) = c₁ * c₂ * e.pairing (u, v) := by
    intro c₁ c₂ u v
    unfold Global.Exponents.pairing Global.Exponents.potential
    have h1 : ∀ x, c₁ * u x * (‖x‖ ^ (-e.β) * ∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * (c₂ * v y)) =
        (c₁ * c₂) * (u x * (‖x‖ ^ (-e.β) * ∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * v y)) := by
      intro x
      have hi : (∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * (c₂ * v y)) =
          c₂ * ∫ y, HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * v y := by
        rw [← integral_const_mul]
        congr 1; ext y; ring
      rw [hi]; ring
    simp_rw [h1]
    exact integral_const_mul _ _
  have hmax_ng := hext.2.2 (fn, gn) hunit_ng
  rw [hscale_pair Np⁻¹ Nr⁻¹ fε gε, abs_of_pos hC_pos] at hmax_ng
  have hle_raw : e.pairing (fε, gε) ≤ e.pairing f * (Np * Nr) := by
    have h1 := le_trans (le_abs_self _) hmax_ng
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hNp_pos hNr_pos).le
    have hL : Np * Nr * (Np⁻¹ * Nr⁻¹ * e.pairing (fε, gε)) = e.pairing (fε, gε) := by
      field_simp [hNp_pos.ne', hNr_pos.ne']
    linarith
  -- Expand `e.pairing (fε, gε)` using bilinearity and Euler–Lagrange
  have hfε_add : fε = fun x => f.1 x + ε * (f.1 x * h x) := by ext x; dsimp only [fε]; ring
  have hgε_add : gε = fun y => f.2 y + ε * (f.2 y * k y) := by ext y; dsimp only [gε]; ring
  have hexp : e.pairing (fε, gε) =
      e.pairing f + ε ^ 2 * e.pairing (fun x => f.1 x * h x, fun y => f.2 y * k y) := by
    rw [hfε_add, hgε_add, hbilin _ _ ha_mem hb_mem]
    have hL0 : e.pairing (fun x => ε * (f.1 x * h x), f.2) = 0 := by
      unfold Global.Exponents.pairing
      have hc : (fun x => ε * (f.1 x * h x) * e.potential e.β e.γ f.2 x) =ᵐ[volume]
          fun x => (ε * e.pairing f) * (h x * f.1 x ^ e.p) := by
        filter_upwards [hext.2.1, hEL_left] with x hnn hpot
        rw [hpot]
        have hpow : f.1 x * f.1 x ^ (e.p - 1) = f.1 x ^ e.p := by
          rcases eq_or_lt_of_le hnn.1 with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow hp0.ne']
          · rw [mul_comm, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
        calc
          ε * (f.1 x * h x) * (e.pairing f * f.1 x ^ (e.p - 1))
            = (ε * e.pairing f) * (h x * (f.1 x * f.1 x ^ (e.p - 1))) := by ring
          _ = (ε * e.pairing f) * (h x * f.1 x ^ e.p) := by rw [hpow]
      rw [integral_congr_ae hc, integral_const_mul, hch, mul_zero]
    have hR0 : e.pairing (f.1, fun y => ε * (f.2 y * k y)) = 0 := by
      rw [hadj _ hb_mem]
      have hc : (fun y => ε * (f.2 y * k y) * e.potential e.γ e.β f.1 y) =ᵐ[volume]
          fun y => (ε * e.pairing f) * (k y * f.2 y ^ e.r) := by
        filter_upwards [hext.2.1, hEL_right] with y hnn hpot
        rw [hpot]
        have hpow : f.2 y * f.2 y ^ (e.r - 1) = f.2 y ^ e.r := by
          rcases eq_or_lt_of_le hnn.2 with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow hr0.ne']
          · rw [mul_comm, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
        calc
          ε * (f.2 y * k y) * (e.pairing f * f.2 y ^ (e.r - 1))
            = (ε * e.pairing f) * (k y * (f.2 y * f.2 y ^ (e.r - 1))) := by ring
          _ = (ε * e.pairing f) * (k y * f.2 y ^ e.r) := by rw [hpow]
      rw [integral_congr_ae hc, integral_const_mul, hck, mul_zero]
    have hQ : e.pairing (fun x => ε * (f.1 x * h x), fun y => ε * (f.2 y * k y)) =
        ε ^ 2 * e.pairing (fun x => f.1 x * h x, fun y => f.2 y * k y) := by
      rw [hscale_pair ε ε, sq]
    rw [hL0, hR0, hQ]
    ring
  rw [hexp] at hle_raw
  have hdiv := div_le_div_of_nonneg_right hle_raw hC_pos.le
  rw [add_div, div_self hC_pos.ne', mul_div_assoc, mul_div_cancel_left₀ _ hC_pos.ne'] at hdiv
  exact hdiv

end SecondVariation

/-! ## Section 4: Dilation Invariance & Exact Dilation Singular Value (`Path.scale`, `Path.dilation`) -/

section DilationMode

/-- A positive differentiable function with bounded logarithmic derivative `|v'/v| ≤ M`
satisfies the two-sided exponential comparison `v(s + τ) ≤ exp(M |τ|) v(s)`. -/
theorem log_deriv_bound_exp {v v' : ℝ → ℝ} {M : ℝ}
    (hv_pos : ∀ t, 0 < v t) (hv_deriv : ∀ t, HasDerivAt v (v' t) t)
    (hv_log : ∀ t, |v' t| ≤ M * v t) (s τ : ℝ) :
    v (s + τ) ≤ Real.exp (M * |τ|) * v s := by
  have hlog : ∀ t, HasDerivAt (fun x => Real.log (v x)) (v' t / v t) t := fun t =>
    (hv_deriv t).log (hv_pos t).ne'
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖v' t / v t‖ ≤ M := fun t _ => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hv_pos t), div_le_iff₀ (hv_pos t)]
    exact hv_log t
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hlog t).hasDerivWithinAt) hbound (mem_univ s) (mem_univ (s + τ))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  have hle : Real.log (v (s + τ)) ≤ Real.log (v s) + M * |τ| := by
    linarith [(abs_le.mp hmvt).2]
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (hv_pos _), Real.exp_add, Real.exp_log (hv_pos _), mul_comm] at hexp
  exact hexp

/-- Differentiating the translation family `τ ↦ u(t + τ) = ∫ G(t - s) v(s + τ)^Q ds` under the
integral sign using the uniform log-derivative bound `|v'/v| ≤ M`. -/
theorem hasDerivAt_cylindrical_left {G u u' v v' : ℝ → ℝ} {Q M : ℝ}
    (hQ : 0 < Q) (hM : 0 ≤ M)
    (hG_meas : Measurable G) (hG_nn : ∀ w, 0 ≤ G w)
    (hv_pos : ∀ s, 0 < v s) (hv_deriv : ∀ s, HasDerivAt v (v' s) s)
    (hv_log : ∀ s, |v' s| ≤ M * v s)
    (hu_deriv : ∀ t, HasDerivAt u (u' t) t)
    (heq : ∀ t, Integrable (fun s => G (t - s) * v s ^ Q) volume ∧ u t = ∫ s, G (t - s) * v s ^ Q) :
    ∀ t, Integrable (fun s => G (t - s) * (Q * v s ^ (Q - 1) * v' s)) volume ∧
      u' t = Q * ∫ s, G (t - s) * v s ^ (Q - 1) * v' s := by
  intro t
  have hv_cont : Continuous v := Differentiable.continuous fun s => (hv_deriv s).differentiableAt
  have hv'_eq : v' = deriv v := funext fun s => (hv_deriv s).deriv.symm
  have hv'_meas : Measurable v' := hv'_eq ▸ measurable_deriv v
  let F : ℝ → ℝ → ℝ := fun τ a => G (t - a) * v (a + τ) ^ Q
  let F' : ℝ → ℝ → ℝ := fun τ a => G (t - a) * (Q * v (a + τ) ^ (Q - 1) * v' (a + τ))
  let bound : ℝ → ℝ := fun a => (Q * M * Real.exp (Q * M)) * (G (t - a) * v a ^ Q)
  have hF_meas : ∀ᶠ τ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F τ) volume :=
    Eventually.of_forall fun τ =>
      ((hG_meas.comp (measurable_const.sub measurable_id)).mul
        (((hv_cont.comp (continuous_id.add continuous_const)).measurable).pow_const Q)).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    simpa only [F, add_zero] using (heq t).1
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hm : Measurable (fun a => G (t - a) * (Q * v a ^ (Q - 1) * v' a)) :=
      (hG_meas.comp (measurable_const.sub measurable_id)).mul
        ((measurable_const.mul (hv_cont.measurable.pow_const (Q - 1))).mul hv'_meas)
    simpa only [F', add_zero] using hm.aestronglyMeasurable
  have h_bound : ∀ᵐ a ∂volume, ∀ τ ∈ Ioo (-1 : ℝ) 1, ‖F' τ a‖ ≤ bound a := by
    refine ae_of_all _ fun a τ hτ => ?_
    have hτ1 : |τ| ≤ 1 := by rw [abs_le]; exact ⟨hτ.1.le, hτ.2.le⟩
    have hv_le : v (a + τ) ≤ Real.exp M * v a := by
      have h1 := log_deriv_bound_exp hv_pos hv_deriv hv_log a τ
      have h2 : Real.exp (M * |τ|) ≤ Real.exp M :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hv_pos a).le)
    have hvQ_le : v (a + τ) ^ Q ≤ Real.exp (Q * M) * v a ^ Q := by
      have h1 := Real.rpow_le_rpow (hv_pos _).le hv_le hQ.le
      rw [Real.mul_rpow (Real.exp_pos M).le (hv_pos a).le, ← Real.exp_mul, mul_comm M Q] at h1
      exact h1
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn _), abs_mul, abs_mul,
      abs_of_pos hQ, abs_of_pos (Real.rpow_pos_of_pos (hv_pos _) _)]
    have hv_prod : v (a + τ) ^ (Q - 1) * v (a + τ) = v (a + τ) ^ Q := by
      rw [← Real.rpow_add_one (hv_pos _).ne', sub_add_cancel]
    calc
      G (t - a) * (Q * v (a + τ) ^ (Q - 1) * |v' (a + τ)|)
        ≤ G (t - a) * (Q * v (a + τ) ^ (Q - 1) * (M * v (a + τ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hv_log (a + τ))
              (mul_nonneg hQ.le (Real.rpow_nonneg (hv_pos _).le _))) (hG_nn _)
      _ = Q * M * G (t - a) * (v (a + τ) ^ (Q - 1) * v (a + τ)) := by ring
      _ = Q * M * G (t - a) * v (a + τ) ^ Q := by rw [hv_prod]
      _ ≤ Q * M * G (t - a) * (Real.exp (Q * M) * v a ^ Q) :=
          mul_le_mul_of_nonneg_left hvQ_le (mul_nonneg (mul_nonneg hQ.le hM) (hG_nn _))
      _ = Q * M * Real.exp (Q * M) * (G (t - a) * v a ^ Q) := by ring
  have hbound_int : Integrable bound volume := (heq t).1.const_mul _
  have h_diff : ∀ᵐ a ∂volume, ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => F x a) (F' τ a) τ := by
    refine ae_of_all _ fun a τ _ => ?_
    have h1 : HasDerivAt (fun x => a + x) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add a
    have h2 : HasDerivAt (fun x => v (a + x)) (v' (a + τ)) τ := by
      have := (hv_deriv (a + τ)).comp τ h1
      simpa only [Function.comp_def, mul_one] using this
    have h3 : HasDerivAt (fun x => v (a + x) ^ Q) (Q * v (a + τ) ^ (Q - 1) * v' (a + τ)) τ := by
      convert h2.rpow_const (p := Q) (Or.inl (hv_pos (a + τ)).ne') using 1
      ring
    exact h3.const_mul (G (t - a))
  obtain ⟨hF'0_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hshift_eq : (fun τ => ∫ a, F τ a) = fun τ => u (t + τ) := by
    ext τ
    rw [(heq (t + τ)).2]
    have htr := integral_add_right_eq_self (μ := volume) (fun y => G (t + τ - y) * v y ^ Q) τ
    simpa only [F, add_sub_add_right_eq_sub] using htr
  rw [hshift_eq] at hderiv_int
  have hu_shift : HasDerivAt (fun τ => u (t + τ)) (u' t) 0 := by
    have h1 : HasDerivAt (fun τ => t + τ) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have := (hu_deriv (t + 0)).comp 0 h1
    simpa only [Function.comp_def, add_zero, mul_one] using this
  have hu'_eq : u' t = ∫ a, F' 0 a := hu_shift.unique hderiv_int
  refine ⟨by simpa only [F', add_zero] using hF'0_int, ?_⟩
  rw [hu'_eq]
  have hpull : (fun a => F' 0 a) = fun a => Q * (G (t - a) * v a ^ (Q - 1) * v' a) := by
    ext a; dsimp only [F']; rw [add_zero]; ring
  rw [hpull, integral_const_mul]

/-- Symmetric differentiation of the second cylindrical equation `v(s) = ∫ G(t - s) u(t)^P dt`. -/
theorem hasDerivAt_cylindrical_right {G u u' v v' : ℝ → ℝ} {P M : ℝ}
    (hP : 0 < P) (hM : 0 ≤ M)
    (hG_meas : Measurable G) (hG_nn : ∀ w, 0 ≤ G w)
    (hu_pos : ∀ t, 0 < u t) (hu_deriv : ∀ t, HasDerivAt u (u' t) t)
    (hu_log : ∀ t, |u' t| ≤ M * u t)
    (hv_deriv : ∀ s, HasDerivAt v (v' s) s)
    (heq : ∀ s, Integrable (fun t => G (t - s) * u t ^ P) volume ∧ v s = ∫ t, G (t - s) * u t ^ P) :
    ∀ s, Integrable (fun t => G (t - s) * (P * u t ^ (P - 1) * u' t)) volume ∧
      v' s = P * ∫ t, G (t - s) * u t ^ (P - 1) * u' t := by
  have hGrev : Measurable (fun w => G (-w)) := hG_meas.comp measurable_neg
  have hres := hasDerivAt_cylindrical_left (G := fun w => G (-w)) (u := v) (u' := v')
    (v := u) (v' := u') hP hM hGrev (fun w => hG_nn (-w)) hu_pos hu_deriv hu_log hv_deriv
    (fun s => by simpa [neg_sub] using heq s)
  intro s
  simpa [neg_sub] using hres s

/-- A positive differentiable finite-energy cylindrical profile `u` with bounded log-derivative
cannot have `u' / u = 0` almost everywhere (otherwise `u` is a positive constant on `ℝ`,
contradicting finite `L^{P+1}` energy). -/
theorem dilation_mode_not_ae_zero {u u' : ℝ → ℝ} {P M : ℝ}
    (hM : 0 ≤ M)
    (hu_pos : ∀ t, 0 < u t) (hu_deriv : ∀ t, HasDerivAt u (u' t) t)
    (hu_log : ∀ t, |u' t| ≤ M * u t)
    (hint : Integrable (fun t => u t ^ (P + 1)) volume) :
    ¬ (∀ᵐ t ∂volume, u' t / u t = 0) := by
  intro hzero
  have hu'_ae : ∀ᵐ t ∂volume, u' t = 0 := by
    filter_upwards [hzero] with t ht
    exact (div_eq_zero_iff.mp ht).resolve_right (hu_pos t).ne'
  have hu_cont : Continuous u := Differentiable.continuous fun t => (hu_deriv t).differentiableAt
  have hu'_meas : Measurable u' := by
    have : u' = deriv u := funext fun t => (hu_deriv t).deriv.symm
    exact this ▸ measurable_deriv u
  have hconst : ∀ t : ℝ, u t = u 0 := by
    intro t
    obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      hu_cont.continuousOn
    have hu'_int : IntervalIntegrable u' volume 0 t := by
      rw [intervalIntegrable_iff]
      refine IntegrableOn.of_bound measure_Ioc_lt_top hu'_meas.aestronglyMeasurable.restrict
        (M * max C 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]
      have hx_mem : x ∈ uIcc (0 : ℝ) t := Ioc_subset_Icc_self hx
      have hux : u x ≤ C := by
        have := hC x hx_mem
        rwa [Real.norm_of_nonneg (hu_pos x).le] at this
      exact (hu_log x).trans (mul_le_mul_of_nonneg_left (hux.trans (le_max_left _ _)) hM)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hu_deriv x) hu'_int
    have hzero_int : (∫ x in (0 : ℝ)..t, u' x) = 0 := by
      rw [intervalIntegral.integral_congr_ae (hu'_ae.mono fun x hx _ => hx),
        intervalIntegral.integral_zero]
    linarith
  have hconst_int : Integrable (fun _ : ℝ => u 0 ^ (P + 1)) volume := by
    simpa only [hconst] using hint
  rcases integrable_const_iff.mp hconst_int with h0 | hfin
  · exact (Real.rpow_pos_of_pos (hu_pos 0) (P + 1)).ne' h0
  · exact hfin.measure_univ_lt_top.ne (by simp)

/-- From the differentiated cylindrical equations (`u' = Q G*(v^{Q-1} v')`, `v' = P G^∨*(u^{P-1} u')`),
construct the dilation singular pair `(hD, kD) = (u'/u, v'/v)` in `L²(μ_cyl) × L²(ν_cyl)` and prove
`C kD = Q⁻¹ • hD`, `(C†) hD = P⁻¹ • kD`, `hD = (P*Q) • C ((C†) hD)`, `hD ≠ 0`, and `Centered hD`. -/
theorem cylindrical_dilation_singular_pair {G u u' v v' : ℝ → ℝ} {P Q M S : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hM : 0 ≤ M) (hS : 0 < S)
    (hG_meas : Measurable G) (hG_nn : ∀ w, 0 ≤ G w)
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ s, 0 < v s)
    (hu_deriv : ∀ t, HasDerivAt u (u' t) t) (hv_deriv : ∀ s, HasDerivAt v (v' s) s)
    (hu_log : ∀ t, |u' t| ≤ M * u t) (hv_log : ∀ s, |v' s| ≤ M * v s)
    (heqL : ∀ t, Integrable (fun s => G (t - s) * v s ^ Q) volume ∧ u t = ∫ s, G (t - s) * v s ^ Q)
    (heqR : ∀ s, Integrable (fun t => G (t - s) * u t ^ P) volume ∧ v s = ∫ t, G (t - s) * u t ^ P)
    (hu_en : Integrable (fun t => u t ^ (P + 1)) volume ∧ (∫ t, u t ^ (P + 1)) = S)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_eq : μ = volume.withDensity (fun t => ENNReal.ofReal (S⁻¹ * u t ^ (P + 1))))
    (hν_eq : ν = volume.withDensity (fun s => ENNReal.ofReal (S⁻¹ * v s ^ (Q + 1))))
    (C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ)
    (hrepr : Riesz.Represents C (fun t s => S * G (t - s) / (u t * v s)))
    (hrepr_adj : Riesz.Represents (C†) (fun s t => S * G (t - s) / (u t * v s))) :
    ∃ (hD : Riesz.L2 μ) (kD : Riesz.L2 ν),
      hD ≠ 0 ∧ kD ≠ 0 ∧
      (∀ᵐ t ∂μ, hD t = u' t / u t) ∧
      (∀ᵐ s ∂ν, kD s = v' s / v s) ∧
      C kD = Q⁻¹ • hD ∧
      (C†) hD = P⁻¹ • kD ∧
      hD = (P * Q) • C ((C†) hD) := by
  have hu_cont : Continuous u := Differentiable.continuous fun t => (hu_deriv t).differentiableAt
  have hv_cont : Continuous v := Differentiable.continuous fun s => (hv_deriv s).differentiableAt
  have hu'_meas : Measurable u' := by
    have : u' = deriv u := funext fun t => (hu_deriv t).deriv.symm
    exact this ▸ measurable_deriv u
  have hv'_meas : Measurable v' := by
    have : v' = deriv v := funext fun s => (hv_deriv s).deriv.symm
    exact this ▸ measurable_deriv v
  let hD_fn : ℝ → ℝ := fun t => u' t / u t
  let kD_fn : ℝ → ℝ := fun s => v' s / v s
  have hhD_mem : MemLp hD_fn 2 μ := by
    refine MemLp.of_bound (hu'_meas.div hu_cont.measurable).aestronglyMeasurable M (ae_of_all _ fun t => ?_)
    dsimp only [hD_fn]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hu_pos t), div_le_iff₀ (hu_pos t)]
    exact hu_log t
  have hkD_mem : MemLp kD_fn 2 ν := by
    refine MemLp.of_bound (hv'_meas.div hv_cont.measurable).aestronglyMeasurable M (ae_of_all _ fun s => ?_)
    dsimp only [kD_fn]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hv_pos s), div_le_iff₀ (hv_pos s)]
    exact hv_log s
  let hD : Riesz.L2 μ := hhD_mem.toLp hD_fn
  let kD : Riesz.L2 ν := hkD_mem.toLp kD_fn
  have hhD_ae : ∀ᵐ t ∂μ, hD t = hD_fn t := hhD_mem.coeFn_toLp
  have hkD_ae : ∀ᵐ s ∂ν, kD s = kD_fn s := hkD_mem.coeFn_toLp
  have hderivL := hasDerivAt_cylindrical_left hQ hM hG_meas hG_nn hv_pos hv_deriv hv_log hu_deriv heqL
  have hderivR := hasDerivAt_cylindrical_right hP hM hG_meas hG_nn hu_pos hu_deriv hu_log hv_deriv heqR
  have hC_left : C kD = Q⁻¹ • hD := by
    apply Lp.ext
    filter_upwards [hrepr kD, hhD_ae, Lp.coeFn_smul Q⁻¹ hD] with t ht hhDt hsmul
    rw [ht.2, hsmul, Pi.smul_apply, smul_eq_mul, hhDt]
    have hcongr : (∫ s, S * G (t - s) / (u t * v s) * kD s ∂ν) =
        ∫ s, S * G (t - s) / (u t * v s) * kD_fn s ∂ν :=
      integral_congr_ae (hkD_ae.mono fun s hs => by dsimp only; rw [hs])
    rw [hcongr, hν_eq]
    have hwd : (∫ s, S * G (t - s) / (u t * v s) * kD_fn s
        ∂volume.withDensity (fun s => ENNReal.ofReal (S⁻¹ * v s ^ (Q + 1)))) =
        ∫ s, (S⁻¹ * v s ^ (Q + 1)) * (S * G (t - s) / (u t * v s) * kD_fn s) := by
      rw [integral_withDensity_eq_integral_toReal_smul]
      · refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        have hnn : 0 ≤ S⁻¹ * v s ^ (Q + 1) := mul_nonneg (inv_nonneg.mpr hS.le) (Real.rpow_nonneg (hv_pos s).le _)
        rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      · exact (measurable_const.mul (hv_cont.measurable.pow_const (Q + 1))).ennreal_ofReal
      · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [hwd]
    have hsimp : (fun s => (S⁻¹ * v s ^ (Q + 1)) * (S * G (t - s) / (u t * v s) * kD_fn s)) =
        fun s => (u t)⁻¹ * (G (t - s) * v s ^ (Q - 1) * v' s) := by
      ext s
      dsimp only [kD_fn]
      have hvs : 0 < v s := hv_pos s
      have hut : 0 < u t := hu_pos t
      have hvpow : v s ^ (Q + 1) / (v s * v s) = v s ^ (Q - 1) := by
        rw [← sq, ← Real.rpow_two, ← Real.rpow_sub hvs]
        congr 1; ring
      calc
        S⁻¹ * v s ^ (Q + 1) * (S * G (t - s) / (u t * v s) * (v' s / v s))
          = (S⁻¹ * S) * (u t)⁻¹ * G (t - s) * (v s ^ (Q + 1) / (v s * v s)) * v' s := by
            field_simp [hS.ne', hut.ne', hvs.ne']
        _ = (u t)⁻¹ * (G (t - s) * v s ^ (Q - 1) * v' s) := by
            rw [inv_mul_cancel₀ hS.ne', one_mul, hvpow]; ring
    rw [hsimp, integral_const_mul]
    have hQeq : (∫ s, G (t - s) * v s ^ (Q - 1) * v' s) = Q⁻¹ * u' t := by
      have := (hderivL t).2
      rw [this, inv_mul_cancel_left₀ hQ.ne']
    rw [hQeq]
    dsimp only [hD_fn]
    field_simp [hQ.ne', (hu_pos t).ne']
  have hC_right : (C†) hD = P⁻¹ • kD := by
    apply Lp.ext
    filter_upwards [hrepr_adj hD, hkD_ae, Lp.coeFn_smul P⁻¹ kD] with s hs hkDs hsmul
    rw [hs.2, hsmul, Pi.smul_apply, smul_eq_mul, hkDs]
    have hcongr : (∫ t, S * G (t - s) / (u t * v s) * hD t ∂μ) =
        ∫ t, S * G (t - s) / (u t * v s) * hD_fn t ∂μ :=
      integral_congr_ae (hhD_ae.mono fun t ht => by dsimp only; rw [ht])
    rw [hcongr, hμ_eq]
    have hwd : (∫ t, S * G (t - s) / (u t * v s) * hD_fn t
        ∂volume.withDensity (fun t => ENNReal.ofReal (S⁻¹ * u t ^ (P + 1)))) =
        ∫ t, (S⁻¹ * u t ^ (P + 1)) * (S * G (t - s) / (u t * v s) * hD_fn t) := by
      rw [integral_withDensity_eq_integral_toReal_smul]
      · refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        have hnn : 0 ≤ S⁻¹ * u t ^ (P + 1) := mul_nonneg (inv_nonneg.mpr hS.le) (Real.rpow_nonneg (hu_pos t).le _)
        rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      · exact (measurable_const.mul (hu_cont.measurable.pow_const (P + 1))).ennreal_ofReal
      · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [hwd]
    have hsimp : (fun t => (S⁻¹ * u t ^ (P + 1)) * (S * G (t - s) / (u t * v s) * hD_fn t)) =
        fun t => (v s)⁻¹ * (G (t - s) * u t ^ (P - 1) * u' t) := by
      ext t
      dsimp only [hD_fn]
      have hut : 0 < u t := hu_pos t
      have hvs : 0 < v s := hv_pos s
      have hupow : u t ^ (P + 1) / (u t * u t) = u t ^ (P - 1) := by
        rw [← sq, ← Real.rpow_two, ← Real.rpow_sub hut]
        congr 1; ring
      calc
        S⁻¹ * u t ^ (P + 1) * (S * G (t - s) / (u t * v s) * (u' t / u t))
          = (S⁻¹ * S) * (v s)⁻¹ * G (t - s) * (u t ^ (P + 1) / (u t * u t)) * u' t := by
            field_simp [hS.ne', hut.ne', hvs.ne']
        _ = (v s)⁻¹ * (G (t - s) * u t ^ (P - 1) * u' t) := by
            rw [inv_mul_cancel₀ hS.ne', one_mul, hupow]; ring
    rw [hsimp, integral_const_mul]
    have hPeq : (∫ t, G (t - s) * u t ^ (P - 1) * u' t) = P⁻¹ * v' s := by
      have := (hderivR s).2
      rw [this, inv_mul_cancel_left₀ hP.ne']
    rw [hPeq]
    dsimp only [kD_fn]
    field_simp [hP.ne', (hv_pos s).ne']
  have hgram : hD = (P * Q) • C ((C†) hD) := by
    rw [hC_right, map_smul, hC_left, smul_smul, smul_smul]
    have h1 : P * Q * P⁻¹ * Q⁻¹ = 1 := by field_simp [hP.ne', hQ.ne']
    rw [h1, one_smul]
  have hhD_ne : hD ≠ 0 := by
    intro h0
    have hae0 : ∀ᵐ t ∂μ, hD_fn t = 0 := by
      filter_upwards [hhD_ae, (by rw [h0]; exact Lp.coeFn_zero ℝ 2 μ : ∀ᵐ t ∂μ, hD t = 0)] with t ht htz
      exact ht.symm.trans htz
    have hvol0 : ∀ᵐ t ∂volume, hD_fn t = 0 := by
      have hmeas_d : Measurable (fun t => ENNReal.ofReal (S⁻¹ * u t ^ (P + 1))) :=
        (measurable_const.mul (hu_cont.measurable.pow_const (P + 1))).ennreal_ofReal
      rw [hμ_eq, ae_withDensity_iff hmeas_d] at hae0
      filter_upwards [hae0] with t ht
      exact ht (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hS) (Real.rpow_pos_of_pos (hu_pos t) _))).ne'
    exact dilation_mode_not_ae_zero hM hu_pos hu_deriv hu_log hu_en.1 hvol0
  have hkD_ne : kD ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC_left
    exact hhD_ne ((smul_eq_zero.mp hC_left.symm).resolve_left (inv_ne_zero hQ.ne'))
  exact ⟨hD, kD, hhD_ne, hkD_ne, hhD_ae, hkD_ae, hC_left, hC_right, hgram⟩

/-- Direct discharge of `Path.scale` and `Path.dilation` on `Global.RadialData` from the two
linearized dilation singular equations `C kD = Q⁻¹ • hD`, `(C†) hD = P⁻¹ • kD`. -/
theorem radialData_dilation_eigen (D : Global.RadialData) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    {hD : Riesz.L2 D.μ} {kD : Riesz.L2 D.ν} (hhD : hD ≠ 0)
    (hL : D.C kD = Q⁻¹ • hD) (hR : (D.C†) hD = P⁻¹ • kD) :
    hD = (P * Q) • D.C ((D.C†) hD) ∧
    Riesz.Centered hD ∧
    (P * Q * D.second = 1 ∨ 1 ≤ P * Q * D.third) := by
  have hgram : hD = (P * Q) • D.C ((D.C†) hD) := by
    rw [hR, map_smul, hL, smul_smul, smul_smul]
    have : P * Q * P⁻¹ * Q⁻¹ = 1 := by field_simp [hP.ne', hQ.ne']
    rw [this, one_smul]
  exact ⟨hgram, D.centered_eigen hPQ.ne' hgram,
    D.occurrence (mul_pos hP hQ) hPQ.ne' hhD hgram⟩

/-- Combining the second-variation inequality (`Path.variation`) with the dilation mode
(`Path.scale`) forces every extremizer to satisfy exact radial Morse index one:
`P * Q * D.second = 1` and `P * Q * D.third < 1`. -/
theorem extremizer_morse_exact (D : Global.RadialData) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    (hvar : P * Q * D.second ≤ 1)
    (hscale : ∃ f : Riesz.L2 D.μ, f ≠ 0 ∧ f = (P * Q) • D.C ((D.C†) f)) :
    P * Q * D.second = 1 ∧ P * Q * D.third < 1 := by
  obtain ⟨f, hf, hgram⟩ := hscale
  have hdich := D.occurrence (mul_pos hP hQ) hPQ.ne' hf hgram
  have hlt : P * Q * D.third < P * Q * D.second :=
    mul_lt_mul_of_pos_left D.gap.1 (mul_pos hP hQ)
  have hsec : P * Q * D.second = 1 :=
    hdich.resolve_right (not_le.mpr (hlt.trans_le hvar))
  exact ⟨hsec, hlt.trans_eq hsec⟩

/-- Using `Scout3.MinMax.le_singularValue_of_linearIndependent` on the 2-dimensional subspace
spanned by the constant vector `1` and the centered dilation mode `hD`, prove that the second
singular value of `D.C†` is bounded below by `(P * Q)^{-1/2}`. -/
theorem dilation_singularValue_le (D : Global.RadialData) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    {hD : Riesz.L2 D.μ} (hhD : hD ≠ 0)
    (hgram : hD = (P * Q) • D.C ((D.C†) hD)) :
    1 / Real.sqrt (P * Q) ≤ ((D.C†).singularValue 1 : ℝ) := by
  let _ := D.probμ
  let _ := D.probν
  have hPQ_pos : 0 < P * Q := mul_pos hP hQ
  have hcen : Riesz.Centered hD := D.centered_eigen hPQ.ne' hgram
  have horth : ⟪hD, Riesz.unitFn D.μ⟫ = 0 := (Riesz.unit_inner hD).trans hcen
  have hu_norm : ‖Riesz.unitFn D.μ‖ = 1 := by
    have hsq : ‖Riesz.unitFn D.μ‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have : (fun x => (Riesz.unitFn D.μ x) ^ 2) =ᵐ[D.μ] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.μ)).mono fun x hx => by dsimp only; rw [hx, one_pow]
      rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
    nlinarith [norm_nonneg (Riesz.unitFn D.μ)]
  have hcol : (D.C†) (Riesz.unitFn D.μ) = Riesz.unitFn D.ν :=
    Riesz.col_unit D.law D.measurable (D.positive.mono fun _ h => h.mono fun _ h' => h'.le) D.reprC
  have hv_norm : ‖Riesz.unitFn D.ν‖ = 1 := by
    have hsq : ‖Riesz.unitFn D.ν‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have : (fun y => (Riesz.unitFn D.ν y) ^ 2) =ᵐ[D.ν] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.ν)).mono fun y hy => by dsimp only; rw [hy, one_pow]
      rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
    nlinarith [norm_nonneg (Riesz.unitFn D.ν)]
  have hCh_orth : ⟪(D.C†) hD, Riesz.unitFn D.ν⟫ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit D.law D.reprC, Riesz.unit_inner]
    exact hcen
  have hCh_norm_sq : ‖(D.C†) hD‖ ^ 2 = (P * Q)⁻¹ * ‖hD‖ ^ 2 := by
    have he := congrArg (fun u => ⟪u, hD⟫) hgram
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    have : P * Q * ‖(D.C†) hD‖ ^ 2 = ‖hD‖ ^ 2 := he.symm
    exact eq_inv_mul_iff_mul_eq₀ hPQ_pos.ne' |>.mpr this
  let vecs : Fin 2 → Riesz.L2 D.μ := ![Riesz.unitFn D.μ, hD]
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
    have h0 : c 0 = 0 := by
      have ip := congrArg (fun x => ⟪x, Riesz.unitFn D.μ⟫) hc
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, horth, mul_zero, add_zero,
        inner_zero_left] at ip
      exact ip
    have h1 : c 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hhD
    intro i
    fin_cases i
    · exact h0
    · exact h1
  refine ContinuousLinearMap.le_singularValue_of_linearIndependent (D.C†) hli ?_
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Fin.sum_univ_two]
  dsimp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hnx : ‖c 0 • Riesz.unitFn D.μ + c 1 • hD‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 * ‖hD‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu_norm, mul_one, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm hD (Riesz.unitFn D.μ), horth]
    ring
  have hnTx : ‖(D.C†) (c 0 • Riesz.unitFn D.μ + c 1 • hD)‖ ^ 2 =
      c 0 ^ 2 + c 1 ^ 2 * ((P * Q)⁻¹ * ‖hD‖ ^ 2) := by
    rw [map_add, map_smul, map_smul, hcol, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, hv_norm, mul_one, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm ((D.C†) hD) (Riesz.unitFn D.ν), hCh_orth,
      hCh_norm_sq]
    ring
  have hinv_le : (P * Q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPQ.le
  have hsq_le : ((1 / Real.sqrt (P * Q)) * ‖c 0 • Riesz.unitFn D.μ + c 1 • hD‖) ^ 2 ≤
      ‖(D.C†) (c 0 • Riesz.unitFn D.μ + c 1 • hD)‖ ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hPQ_pos.le, hnx, hnTx]
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg ‖hD‖]
  nlinarith [norm_nonneg ((D.C†) (c 0 • Riesz.unitFn D.μ + c 1 • hD)),
    mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg (P * Q)))
      (norm_nonneg (c 0 • Riesz.unitFn D.μ + c 1 • hD))]

/-- Spectral characterization of radial Morse index one using `Scout3.PdeSpectral` on the
compact self-adjoint Gram operator `G = D.C ∘L D.C†`: if `P * Q * D.second = 1`, then every
eigenvector of `G` with eigenvalue `> (P * Q)⁻¹` is a scalar multiple of the constant function
`1` (hence the strict super-threshold eigenspace is exactly 1-dimensional). -/
theorem radial_morse_index_one_eigenvectors (D : Global.RadialData) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hmorse : P * Q * D.second = 1) :
    let G := D.C ∘L (D.C†)
    (∃ (ι : Type) (b : HilbertBasis ι ℝ (Riesz.L2 D.μ)) (lam : ι → ℝ),
      ∀ i, Module.End.HasEigenvector G.toLinearMap (lam i) (b i)) ∧
    (∀ (μ_ev : ℝ) (v : Riesz.L2 D.μ), (P * Q)⁻¹ < μ_ev →
      G v = μ_ev • v → v ∈ ℝ ∙ (@Riesz.unitFn D.μ D.probμ)) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  intro G
  have hG_comp : IsCompactOperator G :=
    D.compactC.comp_clm (D.C†)
  have hG_symm : (G : Riesz.L2 D.μ →ₗ[ℝ] Riesz.L2 D.μ).IsSymmetric := by
    intro x y
    change ⟪D.C ((D.C†) x), y⟫ = ⟪x, D.C ((D.C†) y)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨PDE.Analysis.Spectral.exists_hilbertBasis_eigenvectors G hG_comp hG_symm, ?_⟩
  intro μ_ev v hμ_gt hGv
  have hPQ_pos : 0 < P * Q := mul_pos hP hQ
  -- Decompose `v = c • 1 + w` with `w` centered
  let c : ℝ := ∫ x, v x ∂D.μ
  let w : Riesz.L2 D.μ := v - c • Riesz.unitFn D.μ
  have hw_cen : Riesz.Centered w := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner]
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, Riesz.unit_inner, Riesz.unit_inner]
    have h1 : (∫ x, Riesz.unitFn D.μ x ∂D.μ) = 1 := by
      rw [integral_congr_ae (Riesz.unit_ae (μ := D.μ)), integral_const, probReal_univ, one_smul]
    rw [h1, mul_one, sub_self]
  have hG_unit : G (Riesz.unitFn D.μ) = Riesz.unitFn D.μ := by
    dsimp only [G]
    rw [ContinuousLinearMap.comp_apply,
      Riesz.col_unit D.law D.measurable (D.positive.mono fun _ h => h.mono fun _ h' => h'.le) D.reprC,
      Riesz.row_unit D.law D.reprC]
  have hGw_cen : Riesz.Centered (G w) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner]
    have := hG_symm w (Riesz.unitFn D.μ)
    change ⟪G w, Riesz.unitFn D.μ⟫ = ⟪w, G (Riesz.unitFn D.μ)⟫ at this
    rw [this, hG_unit, Riesz.unit_inner]
    exact hw_cen
  -- Test `G v = μ_ev • v` against `w`: since `⟪1, w⟫ = 0`, we get `‖(C†) w‖^2 = μ_ev * ‖w‖^2`
  have hinner : ⟪G w, w⟫ = μ_ev * ‖w‖ ^ 2 := by
    have hGw : G w = μ_ev • w + (μ_ev - 1) • (c • Riesz.unitFn D.μ) := by
      dsimp only [w]
      rw [map_sub, map_smul, hGv, hG_unit]
      module
    rw [hGw, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm w (Riesz.unitFn D.μ), Riesz.unit_inner, hw_cen]
    ring
  have hnorm_w : ‖(D.C†) w‖ ^ 2 = μ_ev * ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
    exact hinner
  -- On centered vectors, `‖(C†) w‖^2 ≤ D.second * ‖w‖^2 = (P*Q)⁻¹ * ‖w‖^2`
  have hbound : ‖(D.C†) w‖ ^ 2 ≤ D.second * ‖w‖ ^ 2 := by
    have htr := Riesz.transfer_norm D.law D.reprC hw_cen
    have hnw : ‖Riesz.Dop D.μ w‖ = ‖w‖ := by
      have := (Riesz.lift_centered (Riesz.Dop D.μ w)).2
      rw [Riesz.Dop_inverse hw_cen] at this
      exact this.symm
    have hle := (D.T†).le_opNorm (Riesz.Dop D.μ w)
    unfold Global.RadialData.T at hle
    rw [htr, hnw, (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (Riesz.conjugate D.μ D.ν D.C)] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    exact hsq
  have hsec_eq : D.second = (P * Q)⁻¹ := by
    have := eq_inv_mul_iff_mul_eq₀ hPQ_pos.ne' |>.mpr hmorse
    simpa only [mul_one] using this
  rw [hnorm_w, hsec_eq] at hbound
  have hw_zero : w = 0 := by
    by_contra hne
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith
  have hv_eq : v = c • Riesz.unitFn D.μ := sub_eq_zero.mp hw_zero
  rw [hv_eq]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

end DilationMode

/-! ## Section 5: Uniform A Priori Bounds, Conditional Variance & Morse-1 Energy Bound (`prop:morse-comp`(i)) -/

section MorseBounds

/-- Radial monotonicity `U(r) = r^{-a} u(log r)` antitone implies the one-sided cylindrical
lower comparison `exp(a (s - t)) u(t) ≤ u(s)` for all `s ≤ t`. -/
theorem cylindrical_lower_of_antitone {u : ℝ → ℝ} {a : ℝ}
    (hanti : Antitone (fun t => Real.exp (-a * t) * u t)) {s t : ℝ} (hst : s ≤ t) :
    Real.exp (a * (s - t)) * u t ≤ u s := by
  have h1 := hanti hst
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * s)).le
  have hL : Real.exp (a * s) * (Real.exp (-a * t) * u t) = Real.exp (a * (s - t)) * u t := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hR : Real.exp (a * s) * (Real.exp (-a * s) * u s) = u s := by
    rw [← mul_assoc, ← Real.exp_add, show a * s + -a * s = 0 by ring, Real.exp_zero, one_mul]
  linarith

/-- One-sided integral lower comparison `c_Q * v(t)^Q ≤ u(t)` from radial decrease of `V`
and `u = G * v^Q`. -/
theorem cylindrical_cross_lower {G u v : ℝ → ℝ} {Q b : ℝ} (hQ : 0 < Q)
    (hG_nn : ∀ w, 0 ≤ G w) (hv_pos : ∀ s, 0 < v s)
    (hanti : Antitone (fun s => Real.exp (-b * s) * v s))
    (hG_loc : IntegrableOn (fun w => G w * Real.exp (-Q * b * w)) (Icc 0 1) volume)
    (heq : ∀ t, Integrable (fun s => G (t - s) * v s ^ Q) volume ∧ u t = ∫ s, G (t - s) * v s ^ Q)
    (t : ℝ) :
    (∫ w in Icc (0 : ℝ) 1, G w * Real.exp (-Q * b * w)) * v t ^ Q ≤ u t := by
  rw [(heq t).2]
  have hsub : (∫ s in Icc (t - 1) t, G (t - s) * v s ^ Q) ≤ ∫ s, G (t - s) * v s ^ Q :=
    setIntegral_le_integral (heq t).1
      (ae_of_all _ fun s => mul_nonneg (hG_nn _) (Real.rpow_nonneg (hv_pos s).le _))
  have hshift : (∫ w in Icc (0 : ℝ) 1, G w * Real.exp (-Q * b * w)) =
      ∫ s in Icc (t - 1) t, G (t - s) * Real.exp (-Q * b * (t - s)) := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have htr := integral_sub_left_eq_self (μ := volume)
      (fun w => (Icc (0 : ℝ) 1).indicator (fun z => G z * Real.exp (-Q * b * z)) w) t
    rw [← htr]
    congr 1; ext s
    by_cases hs : s ∈ Icc (t - 1) t
    · have hw : t - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp [Set.indicator, hs, hw]
    · have hw : t - s ∉ Icc (0 : ℝ) 1 := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator, hs, hw]
  have hloc_s : IntegrableOn (fun s => G (t - s) * Real.exp (-Q * b * (t - s))) (Icc (t - 1) t) volume := by
    rw [← integrable_indicator_iff measurableSet_Icc]
    have h1 := (integrable_indicator_iff measurableSet_Icc).mpr hG_loc
    have h2 := h1.comp_sub_left t
    refine h2.congr (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Icc (t - 1) t
    · have hw : t - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp [Set.indicator, hs, hw]
    · have hw : t - s ∉ Icc (0 : ℝ) 1 := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator, hs, hw]
  rw [hshift, ← integral_mul_const]
  refine le_trans ?_ hsub
  refine setIntegral_mono_on (hloc_s.mul_const _) (heq t).1.integrableOn measurableSet_Icc ?_
  intro s hs
  have hv_low : Real.exp (b * (s - t)) * v t ≤ v s := cylindrical_lower_of_antitone hanti hs.2
  have hvQ_low : Real.exp (-Q * b * (t - s)) * v t ^ Q ≤ v s ^ Q := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (hv_pos t).le) hv_low hQ.le
    rw [Real.mul_rpow (Real.exp_pos _).le (hv_pos t).le, ← Real.exp_mul] at h1
    convert h1 using 2
    ring
  calc
    G (t - s) * Real.exp (-Q * b * (t - s)) * v t ^ Q
      = G (t - s) * (Real.exp (-Q * b * (t - s)) * v t ^ Q) := by ring
    _ ≤ G (t - s) * v s ^ Q := mul_le_mul_of_nonneg_left hvQ_low (hG_nn _)

/-- Universal pointwise supremum upper bound from the cross lower bounds `c₁ v^Q ≤ u`,
`c₂ u^P ≤ v` when `P * Q > 1`. -/
theorem universal_sup_upper {P Q c₁ c₂ u v : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 0 < u) (hv : 0 < v)
    (hL : c₁ * v ^ Q ≤ u) (hR : c₂ * u ^ P ≤ v) :
    u ≤ (c₁ * c₂ ^ Q) ^ (-(1 / (P * Q - 1))) ∧
    v ≤ (c₂ * c₁ ^ P) ^ (-(1 / (P * Q - 1))) := by
  have hPQm : 0 < P * Q - 1 := sub_pos.mpr hPQ
  have aux : ∀ {a b p q k₁ k₂ : ℝ}, 0 < p → 0 < q → 1 < p * q →
      0 < k₁ → 0 < k₂ → 0 < a → 0 < b → k₁ * b ^ q ≤ a → k₂ * a ^ p ≤ b →
      a ≤ (k₁ * k₂ ^ q) ^ (-(1 / (p * q - 1))) := by
    intro a b p q k₁ k₂ hp hq hpq hk₁ hk₂ ha hb hl hr
    have hpqm : 0 < p * q - 1 := sub_pos.mpr hpq
    have hk_pos : 0 < k₁ * k₂ ^ q := mul_pos hk₁ (Real.rpow_pos_of_pos hk₂ q)
    have h1 : k₁ * k₂ ^ q * a ^ (p * q) ≤ a := by
      have h2 := Real.rpow_le_rpow (mul_nonneg hk₂.le (Real.rpow_nonneg ha.le p)) hr hq.le
      rw [Real.mul_rpow hk₂.le (Real.rpow_nonneg ha.le p), ← Real.rpow_mul ha.le] at h2
      exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left h2 hk₁.le).trans hl)
    have h2 : a ^ (p * q - 1) ≤ (k₁ * k₂ ^ q)⁻¹ := by
      have ha_split : a ^ (p * q) = a ^ (p * q - 1) * a := by
        rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
      rw [ha_split, ← mul_assoc] at h1
      have h3 : k₁ * k₂ ^ q * a ^ (p * q - 1) ≤ 1 :=
        le_of_mul_le_mul_right (by rw [one_mul]; exact h1) ha
      exact by simpa only [mul_one] using (le_inv_mul_iff₀ hk_pos).mpr h3
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) h2 (inv_nonneg.mpr hpqm.le)
    rw [← Real.rpow_mul ha.le, mul_inv_cancel₀ hpqm.ne', Real.rpow_one,
      Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, ← one_div] at h3
    exact h3
  exact ⟨aux hP hQ hPQ hc₁ hc₂ hu hv hL hR,
    by simpa only [mul_comm Q P] using aux hQ hP (by linarith) hc₂ hc₁ hv hu hR hL⟩

/-- Universal supremum lower bound from `Mu ≤ IG * Mv^Q` and `Mv ≤ IG * Mu^P` (`P * Q > 1`). -/
theorem sup_lower_bound {P Q IG Mu Mv : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    (hIG : 0 < IG) (hMu : 0 < Mu) (hMv : 0 < Mv)
    (hL : Mu ≤ IG * Mv ^ Q) (hR : Mv ≤ IG * Mu ^ P) :
    IG ^ (-(1 + Q) / (P * Q - 1)) ≤ Mu ∧ IG ^ (-(1 + P) / (P * Q - 1)) ≤ Mv := by
  have aux : ∀ {a b p q I : ℝ}, 0 < p → 0 < q → 1 < p * q → 0 < I → 0 < a → 0 < b →
      a ≤ I * b ^ q → b ≤ I * a ^ p → I ^ (-(1 + q) / (p * q - 1)) ≤ a := by
    intro a b p q I hp hq hpq hI ha hb hl hr
    have hpqm : 0 < p * q - 1 := sub_pos.mpr hpq
    have h1 : a ≤ I ^ (1 + q) * a ^ (p * q) := by
      have h2 := Real.rpow_le_rpow hb.le hr hq.le
      rw [Real.mul_rpow hI.le (Real.rpow_nonneg ha.le p), ← Real.rpow_mul ha.le] at h2
      have h3 := hl.trans (mul_le_mul_of_nonneg_left h2 hI.le)
      rw [← mul_assoc, ← Real.rpow_one_add' hI.le (by positivity : (1 : ℝ) + q ≠ 0)] at h3
      exact h3
    have h2 : I ^ (-(1 + q)) ≤ a ^ (p * q - 1) := by
      have ha_split : a ^ (p * q) = a ^ (p * q - 1) * a := by
        rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
      rw [ha_split, ← mul_assoc] at h1
      have h3 : 1 ≤ I ^ (1 + q) * a ^ (p * q - 1) :=
        le_of_mul_le_mul_right (by rw [one_mul]; exact h1) ha
      rw [Real.rpow_neg hI.le]
      exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hI _)).mpr (by rwa [mul_comm])
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hI.le _) h2 (inv_nonneg.mpr hpqm.le)
    rw [← Real.rpow_mul hI.le, ← Real.rpow_mul ha.le, mul_inv_cancel₀ hpqm.ne',
      Real.rpow_one, ← div_eq_mul_inv] at h3
    exact h3
  exact ⟨aux hP hQ hPQ hIG hMu hMv hL hR,
    by simpa only [mul_comm Q P] using aux hQ hP (by linarith) hIG hMv hMu hR hL⟩

/-- Convolution modulus of continuity controlled by the `L¹` translation modulus of the kernel `G`. -/
theorem convolution_diff_le {G f u : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hG_int : Integrable G volume) (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ s, |f s| ≤ M)
    (heq : ∀ t, u t = ∫ s, G (t - s) * f s) (t₁ t₂ : ℝ) :
    |u t₁ - u t₂| ≤ M * ∫ w, |G (w + (t₁ - t₂)) - G w| := by
  have hint : ∀ t, Integrable (fun s => G (t - s) * f s) volume := fun t => by
    refine (hG_int.comp_sub_left t).norm.const_mul M |>.mono'
      ((hG_int.comp_sub_left t).aestronglyMeasurable.mul hf_meas) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bound s) (abs_nonneg _)
  rw [heq t₁, heq t₂, ← integral_sub (hint t₁) (hint t₂)]
  have hsub : (fun s => G (t₁ - s) * f s - G (t₂ - s) * f s) =
      fun s => (G (t₁ - s) - G (t₂ - s)) * f s := by ext s; ring
  rw [hsub]
  have h1 : |∫ s, (G (t₁ - s) - G (t₂ - s)) * f s| ≤ ∫ s, |(G (t₁ - s) - G (t₂ - s)) * f s| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s => (G (t₁ - s) - G (t₂ - s)) * f s)
  have hGdiff_int : Integrable (fun s => |G (t₁ - s) - G (t₂ - s)|) volume :=
    ((hG_int.comp_sub_left t₁).sub (hG_int.comp_sub_left t₂)).abs
  have h2 : (∫ s, |(G (t₁ - s) - G (t₂ - s)) * f s|) ≤ M * ∫ s, |G (t₁ - s) - G (t₂ - s)| := by
    rw [← integral_const_mul]
    have hsub_int : Integrable (fun s => (G (t₁ - s) - G (t₂ - s)) * f s) volume :=
      ((hint t₁).sub (hint t₂)).congr (ae_of_all _ fun s => by dsimp only [Pi.sub_apply]; ring)
    refine integral_mono_ae hsub_int.abs (hGdiff_int.const_mul M) (ae_of_all _ fun s => ?_)
    dsimp only
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bound s) (abs_nonneg _)
  refine h1.trans (h2.trans_eq ?_)
  congr 1
  have htr := integral_sub_left_eq_self (μ := volume) (fun w => |G (w + (t₁ - t₂)) - G w|) t₂
  rw [← htr]
  congr 1; ext s
  rw [show t₂ - s + (t₁ - t₂) = t₁ - s by ring]

/-- Lower energy bound from a positive peak `u(t₀) ≥ c₀` and a uniform modulus of continuity. -/
theorem energy_lower_of_modulus {u : ℝ → ℝ} {P t₀ c₀ δ : ℝ}
    (hP : 0 < P) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_int : Integrable (fun t => u t ^ (P + 1)) volume)
    (hpeak : c₀ ≤ u t₀) (hmod : ∀ t, |t - t₀| ≤ δ → |u t - u t₀| ≤ c₀ / 2) :
    2 * δ * (c₀ / 2) ^ (P + 1) ≤ ∫ t, u t ^ (P + 1) := by
  have hsub : (∫ t in Icc (t₀ - δ) (t₀ + δ), u t ^ (P + 1)) ≤ ∫ t, u t ^ (P + 1) :=
    setIntegral_le_integral hu_int (ae_of_all _ fun t => Real.rpow_nonneg (hu_nn t) _)
  have hlow : (∫ _ in Icc (t₀ - δ) (t₀ + δ), (c₀ / 2) ^ (P + 1)) ≤
      ∫ t in Icc (t₀ - δ) (t₀ + δ), u t ^ (P + 1) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hu_int.integrableOn measurableSet_Icc ?_
    intro t ht
    have hdist : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hmt := (abs_le.mp (hmod t hdist)).1
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hconst_val : (∫ _ in Icc (t₀ - δ) (t₀ + δ), (c₀ / 2) ^ (P + 1)) =
      2 * δ * (c₀ / 2) ^ (P + 1) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      show t₀ + δ - (t₀ - δ) = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity)]
  linarith

/-- Weighted AM–GM inequality `x^P y^Q ≤ M^{P+Q} (x^{P+1} + y^{Q+1})` for `0 ≤ x, y ≤ M`
(`M ≥ 1`, `P, Q > 0`, `P * Q > 1`). -/
theorem weighted_amgm_power {P Q M x y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q) (hM : 1 ≤ M)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    x ^ P * y ^ Q ≤ M ^ (P + Q) * (x ^ (P + 1) + y ^ (Q + 1)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow hP.ne', zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hM) _)
      (add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hy0 _))
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · rw [Real.zero_rpow hQ.ne', mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hM) _)
      (add_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg le_rfl _))
  let σ : ℝ := P / (P + 1) + Q / (Q + 1)
  have hσ_gt : 1 < σ := by
    have h1 : σ - 1 = (P * Q - 1) / ((P + 1) * (Q + 1)) := by
      dsimp only [σ]
      field_simp [(by positivity : P + 1 ≠ 0), (by positivity : Q + 1 ≠ 0)]
      ring
    have h2 : 0 < (P * Q - 1) / ((P + 1) * (Q + 1)) :=
      div_pos (sub_pos.mpr hPQ) (by positivity)
    linarith
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ_gt
  let α₁ : ℝ := (P / (P + 1)) / σ
  let α₂ : ℝ := (Q / (Q + 1)) / σ
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hα_sum : α₁ + α₂ = 1 := by
    dsimp only [α₁, α₂]
    rw [← add_div, div_self hσ_pos.ne']
  have hrem_pos : 0 < 1 - σ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hσ_gt)
  have hrem_le : 1 - σ⁻¹ ≤ 1 := by linarith [inv_pos.mpr hσ_pos]
  have hP_split : P = α₁ * (P + 1) + P * (1 - σ⁻¹) := by
    dsimp only [α₁]
    field_simp [(by positivity : P + 1 ≠ 0), hσ_pos.ne']
    ring
  have hQ_split : Q = α₂ * (Q + 1) + Q * (1 - σ⁻¹) := by
    dsimp only [α₂]
    field_simp [(by positivity : Q + 1 ≠ 0), hσ_pos.ne']
    ring
  have hfac : x ^ P * y ^ Q =
      ((x ^ (P + 1)) ^ α₁ * (y ^ (Q + 1)) ^ α₂) * (x ^ (P * (1 - σ⁻¹)) * y ^ (Q * (1 - σ⁻¹))) := by
    rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hy_pos.le, mul_mul_mul_comm,
      ← Real.rpow_add hx_pos, ← Real.rpow_add hy_pos, mul_comm (P + 1) α₁, mul_comm (Q + 1) α₂,
      ← hP_split, ← hQ_split]
  rw [hfac]
  have hamgm : (x ^ (P + 1)) ^ α₁ * (y ^ (Q + 1)) ^ α₂ ≤ x ^ (P + 1) + y ^ (Q + 1) := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted hα₁.le hα₂.le
      (Real.rpow_nonneg hx_pos.le (P + 1)) (Real.rpow_nonneg hy_pos.le (Q + 1)) hα_sum
    have hα₁_le : α₁ ≤ 1 := by linarith
    have hα₂_le : α₂ ≤ 1 := by linarith
    calc
      (x ^ (P + 1)) ^ α₁ * (y ^ (Q + 1)) ^ α₂
        ≤ α₁ * x ^ (P + 1) + α₂ * y ^ (Q + 1) := h1
      _ ≤ 1 * x ^ (P + 1) + 1 * y ^ (Q + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hα₁_le (Real.rpow_nonneg hx_pos.le _))
            (mul_le_mul_of_nonneg_right hα₂_le (Real.rpow_nonneg hy_pos.le _))
      _ = x ^ (P + 1) + y ^ (Q + 1) := by ring
  have hM_bound : x ^ (P * (1 - σ⁻¹)) * y ^ (Q * (1 - σ⁻¹)) ≤ M ^ (P + Q) := by
    have hx1 : x ^ (P * (1 - σ⁻¹)) ≤ M ^ (P * (1 - σ⁻¹)) :=
      Real.rpow_le_rpow hx_pos.le hxM (mul_nonneg hP.le hrem_pos.le)
    have hy1 : y ^ (Q * (1 - σ⁻¹)) ≤ M ^ (Q * (1 - σ⁻¹)) :=
      Real.rpow_le_rpow hy_pos.le hyM (mul_nonneg hQ.le hrem_pos.le)
    have hprod := mul_le_mul hx1 hy1 (Real.rpow_nonneg hy_pos.le _)
      (Real.rpow_nonneg (zero_le_one.trans hM) _)
    rw [← Real.rpow_add (zero_lt_one.trans_le hM),
      show P * (1 - σ⁻¹) + Q * (1 - σ⁻¹) = (P + Q) * (1 - σ⁻¹) by ring] at hprod
    exact hprod.trans (Real.rpow_le_rpow_of_exponent_le hM (by nlinarith))
  rw [mul_comm (M ^ (P + Q))]
  exact mul_le_mul hamgm hM_bound
    (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hy_pos.le _))
    (add_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hy_pos.le _))

/-- Uniform lag second moment `E_π[(t - s)^2] ≤ 2 M^{P+Q} J₂` independent of energy `S`,
proved directly by weighted AM–GM and Tonelli's theorem (cancelling `S`). -/
theorem uniform_lag_second_moment {G u v : ℝ → ℝ} {P Q M S J₂ : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q) (hM : 1 ≤ M) (hS : 0 < S)
    (hG_meas : Measurable G) (hG_nn : ∀ w, 0 ≤ G w)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_b : ∀ t, 0 ≤ u t ∧ u t ≤ M) (hv_b : ∀ s, 0 ≤ v s ∧ v s ≤ M)
    (hG2 : Integrable (fun w => w ^ 2 * G w) volume ∧ (∫ w, w ^ 2 * G w) = J₂)
    (hu_en : Integrable (fun t => u t ^ (P + 1)) volume ∧ (∫ t, u t ^ (P + 1)) = S)
    (hv_en : Integrable (fun s => v s ^ (Q + 1)) volume ∧ (∫ s, v s ^ (Q + 1)) = S) :
    Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q)
      (volume.prod volume) ∧
    S⁻¹ * (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q
      ∂(volume.prod volume)) ≤ 2 * M ^ (P + Q) * J₂ := by
  let f1 : ℝ × ℝ → ℝ := fun z => (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ (P + 1)
  let f2 : ℝ × ℝ → ℝ := fun z => (z.1 - z.2) ^ 2 * G (z.1 - z.2) * v z.2 ^ (Q + 1)
  have hf1_meas : Measurable f1 :=
    (((measurable_fst.sub measurable_snd).pow_const 2).mul
      (hG_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((hu_meas.comp measurable_fst).pow_const (P + 1))
  have hf2_meas : Measurable f2 :=
    (((measurable_fst.sub measurable_snd).pow_const 2).mul
      (hG_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((hv_meas.comp measurable_snd).pow_const (Q + 1))
  have hf1_int : Integrable f1 (volume.prod volume) := by
    rw [integrable_prod_iff hf1_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ?_, ?_⟩
    · have := (hG2.1.comp_sub_left t).mul_const (u t ^ (P + 1))
      simpa only [f1] using this
    · have hinner : (fun t => ∫ s, ‖f1 (t, s)‖) = fun t => J₂ * u t ^ (P + 1) := by
        ext t
        have hpos : ∀ s, ‖f1 (t, s)‖ = ((t - s) ^ 2 * G (t - s)) * u t ^ (P + 1) := fun s =>
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hG_nn _))
            (Real.rpow_nonneg (hu_b t).1 _))
        simp_rw [hpos, integral_mul_const]
        rw [integral_sub_left_eq_self (μ := volume) (fun w => w ^ 2 * G w) t, hG2.2]
      rw [hinner]
      exact hu_en.1.const_mul J₂
  have hf2_int : Integrable f2 (volume.prod volume) := by
    rw [integrable_prod_iff' hf2_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · have := (hG2.1.comp_sub_right s).mul_const (v s ^ (Q + 1))
      simpa only [f2] using this
    · have hinner : (fun s => ∫ t, ‖f2 (t, s)‖) = fun s => J₂ * v s ^ (Q + 1) := by
        ext s
        have hpos : ∀ t, ‖f2 (t, s)‖ = ((t - s) ^ 2 * G (t - s)) * v s ^ (Q + 1) := fun t =>
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hG_nn _))
            (Real.rpow_nonneg (hv_b s).1 _))
        simp_rw [hpos, integral_mul_const]
        rw [integral_sub_right_eq_self (μ := volume) (fun w => w ^ 2 * G w) s, hG2.2]
      rw [hinner]
      exact hv_en.1.const_mul J₂
  have hdom_meas : Measurable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q) :=
    ((((measurable_fst.sub measurable_snd).pow_const 2).mul
      (hG_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((hu_meas.comp measurable_fst).pow_const P)).mul
      ((hv_meas.comp measurable_snd).pow_const Q)
  have hpt : ∀ z : ℝ × ℝ,
      (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q ≤
        M ^ (P + Q) * (f1 z + f2 z) := fun z => by
    have ham := weighted_amgm_power hP hQ hPQ hM (hu_b z.1).1 (hu_b z.1).2 (hv_b z.2).1 (hv_b z.2).2
    have hG2_nn : 0 ≤ (z.1 - z.2) ^ 2 * G (z.1 - z.2) := mul_nonneg (sq_nonneg _) (hG_nn _)
    calc
      (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q
        = ((z.1 - z.2) ^ 2 * G (z.1 - z.2)) * (u z.1 ^ P * v z.2 ^ Q) := by ring
      _ ≤ ((z.1 - z.2) ^ 2 * G (z.1 - z.2)) * (M ^ (P + Q) * (u z.1 ^ (P + 1) + v z.2 ^ (Q + 1))) :=
          mul_le_mul_of_nonneg_left ham hG2_nn
      _ = M ^ (P + Q) * (f1 z + f2 z) := by dsimp only [f1, f2]; ring
  have hmain_int : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q)
      (volume.prod volume) := by
    refine ((hf1_int.add hf2_int).const_mul (M ^ (P + Q))).mono' hdom_meas.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hG_nn _))
      (Real.rpow_nonneg (hu_b z.1).1 _)) (Real.rpow_nonneg (hv_b z.2).1 _))]
    exact hpt z
  refine ⟨hmain_int, ?_⟩
  have h1 : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * G (z.1 - z.2) * u z.1 ^ P * v z.2 ^ Q ∂(volume.prod volume)) ≤
      M ^ (P + Q) * ((∫ z, f1 z ∂(volume.prod volume)) + ∫ z, f2 z ∂(volume.prod volume)) := by
    rw [← integral_add hf1_int hf2_int, ← integral_const_mul]
    exact integral_mono hmain_int ((hf1_int.add hf2_int).const_mul _) hpt
  have hf1_val : (∫ z, f1 z ∂(volume.prod volume)) = J₂ * S := by
    rw [integral_prod _ hf1_int]
    have hi : ∀ t, (∫ s, f1 (t, s)) = J₂ * u t ^ (P + 1) := fun t => by
      dsimp only [f1]
      rw [integral_mul_const, integral_sub_left_eq_self (μ := volume) (fun w => w ^ 2 * G w) t, hG2.2]
    simp_rw [hi, integral_const_mul, hu_en.2]
  have hf2_val : (∫ z, f2 z ∂(volume.prod volume)) = J₂ * S := by
    rw [integral_prod_symm _ hf2_int]
    have hi : ∀ s, (∫ t, f2 (t, s)) = J₂ * v s ^ (Q + 1) := fun s => by
      dsimp only [f2]
      rw [integral_mul_const, integral_sub_right_eq_self (μ := volume) (fun w => w ^ 2 * G w) s, hG2.2]
    simp_rw [hi, integral_const_mul, hv_en.2]
  rw [hf1_val, hf2_val] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hS.le)
  refine hmul.trans_eq ?_
  field_simp [hS.ne']
  ring

/-- Conditional prediction / variance inequality: for any bounded measurable observable `f`,
`(1 - θ) * Var_μ(f) ≤ ∬ (f(t) - f(s))^2 K(t, s) dμ(t) dν(s)` whenever `‖(C†) g‖^2 ≤ θ ‖g‖^2`
on centered `g ∈ L²_0(μ)` (proved purely by completing the square around `(C†)(f - m)`). -/
theorem conditional_variance_bound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    {C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ} (hrepr : Riesz.Represents C K)
    {θ : ℝ} (hθ : ∀ g : Riesz.L2 μ, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ θ * ‖g‖ ^ 2)
    {f : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) (hmf : Measurable f) (hbf : ∀ x, |f x| ≤ L) :
    let m := ∫ x, f x ∂μ
    (1 - θ) * (∫ x, (f x - m) ^ 2 ∂μ) ≤
      ∫ z : ℝ × ℝ, (f z.1 - f z.2) ^ 2 * K z.1 z.2 ∂(μ.prod ν) := by
  intro m
  have hf_mem_μ : MemLp f 2 μ :=
    MemLp.of_bound hmf.aestronglyMeasurable L (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbf x)
  have hf_mem_ν : MemLp f 2 ν :=
    MemLp.of_bound hmf.aestronglyMeasurable L (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbf y)
  have hm_le : |m| ≤ L := by
    dsimp only [m]
    calc
      |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _, L ∂μ := integral_mono_ae (hf_mem_μ.integrable (by norm_num)).abs (integrable_const L)
          (ae_of_all _ hbf)
      _ = L := by rw [integral_const, probReal_univ, one_smul]
  let ft : ℝ → ℝ := fun x => f x - m
  have hft_b : ∀ x, |ft x| ≤ 2 * L := fun x => by
    dsimp only [ft]; exact (abs_sub _ _).trans (by linarith [hbf x, hm_le])
  have hft_mem_μ : MemLp ft 2 μ := hf_mem_μ.sub (memLp_const m)
  have hft_mem_ν : MemLp ft 2 ν := hf_mem_ν.sub (memLp_const m)
  let uL : Riesz.L2 μ := hft_mem_μ.toLp ft
  let vR : Riesz.L2 ν := hft_mem_ν.toLp ft
  have huL_ae : uL =ᵐ[μ] ft := hft_mem_μ.coeFn_toLp
  have hvR_ae : vR =ᵐ[ν] ft := hft_mem_ν.coeFn_toLp
  have huL_cen : Riesz.Centered uL := by
    unfold Riesz.Centered
    rw [integral_congr_ae huL_ae]
    dsimp only [ft, m]
    rw [integral_sub (hf_mem_μ.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  -- Integrability of the three expanded terms on `μ.prod ν`
  have hterm1 : Integrable (fun z : ℝ × ℝ => ft z.1 ^ 2 * K z.1 z.2) (μ.prod ν) := by
    refine (hl.joint.norm.const_mul ((2 * L) ^ 2)).mono'
      (((hmf.sub measurable_const).comp measurable_fst |>.pow_const 2).aestronglyMeasurable.mul
        hl.joint.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : ft z.1 ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hft_b z.1) 2
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hterm2 : Integrable (fun z : ℝ × ℝ => ft z.2 ^ 2 * K z.1 z.2) (μ.prod ν) := by
    refine (hl.joint.norm.const_mul ((2 * L) ^ 2)).mono'
      (((hmf.sub measurable_const).comp measurable_snd |>.pow_const 2).aestronglyMeasurable.mul
        hl.joint.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : ft z.2 ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hft_b z.2) 2
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hterm3 : Integrable (fun z : ℝ × ℝ => 2 * ft z.1 * ft z.2 * K z.1 z.2) (μ.prod ν) := by
    refine (hl.joint.norm.const_mul (2 * (2 * L) ^ 2)).mono'
      ((((measurable_const.mul ((hmf.sub measurable_const).comp measurable_fst)).mul
        ((hmf.sub measurable_const).comp measurable_snd)).aestronglyMeasurable).mul
        hl.joint.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hprod : 2 * |ft z.1| * |ft z.2| ≤ 2 * (2 * L) ^ 2 := by
      have := mul_le_mul (hft_b z.1) (hft_b z.2) (abs_nonneg _) (by positivity)
      nlinarith
    exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  have hexpand : (fun z : ℝ × ℝ => (f z.1 - f z.2) ^ 2 * K z.1 z.2) =
      fun z => (ft z.1 ^ 2 * K z.1 z.2 - 2 * ft z.1 * ft z.2 * K z.1 z.2) + ft z.2 ^ 2 * K z.1 z.2 := by
    ext z; dsimp only [ft]; ring
  have hia := integral_add
    (f := fun z : ℝ × ℝ => ft z.1 ^ 2 * K z.1 z.2 - 2 * ft z.1 * ft z.2 * K z.1 z.2)
    (g := fun z : ℝ × ℝ => ft z.2 ^ 2 * K z.1 z.2) (hterm1.sub hterm3) hterm2
  have his := integral_sub
    (f := fun z : ℝ × ℝ => ft z.1 ^ 2 * K z.1 z.2)
    (g := fun z : ℝ × ℝ => 2 * ft z.1 * ft z.2 * K z.1 z.2) hterm1 hterm3
  rw [hexpand, hia, his]
  -- Evaluate the three integrals via Fubini and `Riesz.Represents C K`
  have hi1 : (∫ z : ℝ × ℝ, ft z.1 ^ 2 * K z.1 z.2 ∂(μ.prod ν)) = ‖uL‖ ^ 2 := by
    rw [integral_prod _ hterm1, Riesz.sq_norm]
    refine integral_congr_ae ?_
    filter_upwards [hl.row, huL_ae] with x hrow hx
    rw [integral_const_mul, hrow.2, mul_one, hx]
  have hi2 : (∫ z : ℝ × ℝ, ft z.2 ^ 2 * K z.1 z.2 ∂(μ.prod ν)) = ‖vR‖ ^ 2 := by
    rw [integral_prod_symm _ hterm2, Riesz.sq_norm]
    refine integral_congr_ae ?_
    filter_upwards [hl.col, hvR_ae] with y hcol hy
    change (∫ x, ft y ^ 2 * Function.swap K y x ∂μ) = _
    rw [integral_const_mul, hcol.2, mul_one, hy]
  have hi3 : (∫ z : ℝ × ℝ, 2 * ft z.1 * ft z.2 * K z.1 z.2 ∂(μ.prod ν)) = 2 * ⟪(C†) uL, vR⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def, ← integral_const_mul,
      integral_prod _ hterm3]
    refine integral_congr_ae ?_
    filter_upwards [hrepr vR, huL_ae] with x hCx hx
    rw [Real.inner_apply, hx, hCx.2]
    have hpull : (fun y => 2 * ft x * ft y * K x y) = fun y => (2 * ft x) * (K x y * ft y) := by
      ext y; ring
    rw [hpull, integral_const_mul]
    have hcongr : (∫ y, K x y * ft y ∂ν) = ∫ y, K x y * vR y ∂ν :=
      integral_congr_ae (hvR_ae.mono fun y hy => by dsimp only; rw [hy])
    rw [hcongr]; ring
  rw [hi1, hi2, hi3]
  have hV_eq : (∫ x, (f x - m) ^ 2 ∂μ) = ‖uL‖ ^ 2 := by
    rw [Riesz.sq_norm]
    exact integral_congr_ae (huL_ae.mono fun x hx => by show (f x - m) ^ 2 = (uL x) ^ 2; rw [hx])
  rw [hV_eq]
  -- Complete the square: `‖uL‖^2 - 2⟪C† uL, vR⟫ + ‖vR‖^2 = ‖uL‖^2 - ‖C† uL‖^2 + ‖vR - C† uL‖^2`
  have hcomp : ‖vR - (C†) uL‖ ^ 2 = ‖vR‖ ^ 2 - 2 * ⟪(C†) uL, vR⟫ + ‖(C†) uL‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm ((C†) uL) vR]
  have hθ_u := hθ uL huL_cen
  nlinarith [sq_nonneg ‖vR - (C†) uL‖]

/-- Median mean-to-variance inequality: if at least half the mass lies on each side of `0`
and `f` preserves the sign of its argument (`f(t) ≤ 0` for `t ≤ 0`, `f(t) ≥ 0` for `t ≥ 0`),
then `(E_μ f)^2 ≤ 2 Var_μ(f)` and `E_μ[f^2] ≤ 3 Var_μ(f)`. -/
theorem median_mean_sq_le_two_var {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hleft : (1 / 2 : ℝ) ≤ μ.real (Iic 0)) (hright : (1 / 2 : ℝ) ≤ μ.real (Ici 0))
    {f : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) (hmf : Measurable f) (hbf : ∀ x, |f x| ≤ L)
    (hneg : ∀ t ≤ 0, f t ≤ 0) (hpos : ∀ t ≥ 0, 0 ≤ f t) :
    let m := ∫ x, f x ∂μ
    m ^ 2 ≤ 2 * (∫ x, (f x - m) ^ 2 ∂μ) ∧
    (∫ x, f x ^ 2 ∂μ) ≤ 3 * (∫ x, (f x - m) ^ 2 ∂μ) := by
  intro m
  have hf_mem : MemLp f 2 μ :=
    MemLp.of_bound hmf.aestronglyMeasurable L (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbf x)
  have hvar_int : Integrable (fun x => (f x - m) ^ 2) μ := (hf_mem.sub (memLp_const m)).integrable_sq
  have hm2_le : m ^ 2 ≤ 2 * (∫ x, (f x - m) ^ 2 ∂μ) := by
    rcases le_total 0 m with hm_nn | hm_np
    · have h1 : (∫ _ in Iic (0 : ℝ), m ^ 2 ∂μ) ≤ ∫ x in Iic (0 : ℝ), (f x - m) ^ 2 ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hvar_int.integrableOn measurableSet_Iic ?_
        intro t ht
        have hft : f t ≤ 0 := hneg t ht
        nlinarith
      have h2 := h1.trans (setIntegral_le_integral hvar_int (ae_of_all _ fun _ => sq_nonneg _))
      rw [setIntegral_const, smul_eq_mul] at h2
      nlinarith [sq_nonneg m]
    · have h1 : (∫ _ in Ici (0 : ℝ), m ^ 2 ∂μ) ≤ ∫ x in Ici (0 : ℝ), (f x - m) ^ 2 ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          hvar_int.integrableOn measurableSet_Ici ?_
        intro t ht
        have hft : 0 ≤ f t := hpos t ht
        nlinarith
      have h2 := h1.trans (setIntegral_le_integral hvar_int (ae_of_all _ fun _ => sq_nonneg _))
      rw [setIntegral_const, smul_eq_mul] at h2
      nlinarith [sq_nonneg m]
  have hvar_id : (∫ x, f x ^ 2 ∂μ) = (∫ x, (f x - m) ^ 2 ∂μ) + m ^ 2 := by
    have hexp : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 := by
      ext x; ring
    have ha1 := integral_add (f := fun x => f x ^ 2 - (2 * m) * f x) (g := fun _ => m ^ 2)
      (hf_mem.integrable_sq.sub ((hf_mem.integrable (by norm_num)).const_mul _)) (integrable_const _)
    have hs1 := integral_sub (f := fun x => f x ^ 2) (g := fun x => (2 * m) * f x)
      hf_mem.integrable_sq ((hf_mem.integrable (by norm_num)).const_mul _)
    rw [hexp, ha1, hs1, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [m]; ring
  exact ⟨hm2_le, by linarith⟩

/-- Uniform second moments on both marginals from the conditional variance bound, median
normalization, and uniform lag second moment (`prop:morse-comp`(i), passing `L = n → ∞` by
monotone convergence). -/
theorem uniform_second_moments_of_morse {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hK_nn : ∀ᵐ z ∂(μ.prod ν), 0 ≤ K z.1 z.2)
    {C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ} (hrepr : Riesz.Represents C K)
    {θ C₂ : ℝ} (hθ_lt : θ < 1) (hC₂ : 0 ≤ C₂)
    (hθ : ∀ g : Riesz.L2 μ, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ θ * ‖g‖ ^ 2)
    (hleft : (1 / 2 : ℝ) ≤ μ.real (Iic 0)) (hright : (1 / 2 : ℝ) ≤ μ.real (Ici 0))
    (hlag_int : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * K z.1 z.2) (μ.prod ν))
    (hlag : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * K z.1 z.2 ∂(μ.prod ν)) ≤ C₂) :
    Integrable (fun t => t ^ 2) μ ∧ (∫ t, t ^ 2 ∂μ) ≤ 3 * C₂ / (1 - θ) ∧
    Integrable (fun s => s ^ 2) ν ∧ (∫ s, s ^ 2 ∂ν) ≤ 6 * C₂ / (1 - θ) + 2 * C₂ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let f : ℕ → ℝ → ℝ := fun n t => max (-(n : ℝ)) (min t (n : ℝ))
  have hf_lip : ∀ n t s, |f n t - f n s| ≤ |t - s| := fun n t s => by
    dsimp only [f]
    have hmin : |min t (n : ℝ) - min s (n : ℝ)| ≤ |t - s| := by
      rcases le_total t n with ht | ht <;> rcases le_total s n with hs | hs
      · rw [min_eq_left ht, min_eq_left hs]
      · rw [min_eq_left ht, min_eq_right hs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ht, min_eq_left hs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ht, min_eq_right hs, sub_self, abs_zero]; exact abs_nonneg _
    rcases le_total (-(n : ℝ)) (min t (n : ℝ)) with ht | ht <;>
      rcases le_total (-(n : ℝ)) (min s (n : ℝ)) with hs | hs
    · rw [max_eq_right ht, max_eq_right hs]; exact hmin
    · rw [max_eq_right ht, max_eq_left hs]
      have h1 : 0 ≤ min t (n : ℝ) - -(n : ℝ) := by linarith
      rw [abs_of_nonneg h1]
      have h2 : min t (n : ℝ) - -(n : ℝ) ≤ min t (n : ℝ) - min s (n : ℝ) := by linarith
      exact (h2.trans (le_abs_self _)).trans hmin
    · rw [max_eq_left ht, max_eq_right hs]
      have h1 : -(n : ℝ) - min s (n : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      have h2 : -(-(n : ℝ) - min s (n : ℝ)) ≤ -(min t (n : ℝ) - min s (n : ℝ)) := by linarith
      exact (h2.trans (neg_le_abs _)).trans hmin
    · rw [max_eq_left ht, max_eq_left hs, sub_self, abs_zero]; exact abs_nonneg _
  have hf_bound : ∀ n t, |f n t| ≤ (n : ℝ) := fun n t => by
    dsimp only [f]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    measurable_const.max (measurable_id.min measurable_const)
  have hf_sq_le : ∀ n : ℕ, (∫ t, f n t ^ 2 ∂μ) ≤ 3 * C₂ / (1 - θ) := fun n => by
    have hvar := conditional_variance_bound hl hrepr hθ (Nat.cast_nonneg n) (hf_meas n) (hf_bound n)
    have hmed := (median_mean_sq_le_two_var hleft hright (Nat.cast_nonneg n) (hf_meas n) (hf_bound n)
      (fun t ht => max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) ((min_le_left _ _).trans ht))
      (fun t ht => le_max_iff.mpr (Or.inr (le_min ht (Nat.cast_nonneg n))))).2
    have hfl_int : Integrable (fun z : ℝ × ℝ => (f n z.1 - f n z.2) ^ 2 * K z.1 z.2) (μ.prod ν) := by
      refine (hl.joint.norm.const_mul ((2 * (n : ℝ)) ^ 2)).mono'
        (((((hf_meas n).comp measurable_fst).sub ((hf_meas n).comp measurable_snd)).pow_const 2).aestronglyMeasurable.mul
          hl.joint.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |f n z.1 - f n z.2| ≤ 2 * (n : ℝ) :=
        (abs_sub _ _).trans (by linarith [hf_bound n z.1, hf_bound n z.2])
      have h2 : (f n z.1 - f n z.2) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hcomp : (∫ z : ℝ × ℝ, (f n z.1 - f n z.2) ^ 2 * K z.1 z.2 ∂(μ.prod ν)) ≤ C₂ := by
      refine (integral_mono_ae hfl_int hlag_int ?_).trans hlag
      filter_upwards [hK_nn] with z hz
      have hsq : (f n z.1 - f n z.2) ^ 2 ≤ (z.1 - z.2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (z.1 - z.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_lip n z.1 z.2) 2
      exact mul_le_mul_of_nonneg_right hsq hz
    have hV_le : (∫ x, (f n x - ∫ y, f n y ∂μ) ^ 2 ∂μ) ≤ C₂ / (1 - θ) :=
      (le_div_iff₀' h1θ).mpr (hvar.trans hcomp)
    have h3eq : 3 * (C₂ / (1 - θ)) = 3 * C₂ / (1 - θ) := by ring
    linarith
  -- Pass `n → ∞` via monotone convergence (`lintegral_iSup`)
  have hmono_fn : Monotone (fun n t => ENNReal.ofReal (f n t ^ 2)) := by
    intro m n hmn t
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs, ← sq_abs (f n t)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [f]
    rcases le_total t 0 with ht | ht
    · rw [min_eq_left (ht.trans hm0), min_eq_left (ht.trans hn0),
        abs_of_nonpos (max_le (by linarith) ht), abs_of_nonpos (max_le (by linarith) ht)]
      linarith [max_le_max_right t (neg_le_neg hmn')]
    · rw [max_eq_right (le_min (by linarith) (by linarith)),
        max_eq_right (le_min (by linarith) (by linarith)),
        abs_of_nonneg (le_min ht hm0), abs_of_nonneg (le_min ht hn0)]
      exact min_le_min_left t hmn'
  have hiSup_eq : (fun t : ℝ => ⨆ n : ℕ, ENNReal.ofReal (f n t ^ 2)) = fun t => ENNReal.ofReal (t ^ 2) := by
    ext t
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [← sq_abs, ← sq_abs t]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h0 : f n 0 = 0 := by simp [f]
      simpa [h0] using hf_lip n t 0
    · obtain ⟨N, hN⟩ := exists_nat_gt |t|
      refine le_iSup_of_le N ?_
      have hfeq : f N t = t := by
        dsimp only [f]
        rw [min_eq_left ((le_abs_self t).trans hN.le), max_eq_right (by linarith [(abs_le.mp hN.le).1])]
      rw [hfeq]
  have hlint_μ : (∫⁻ t, ENNReal.ofReal (t ^ 2) ∂μ) ≤ ENNReal.ofReal (3 * C₂ / (1 - θ)) := by
    rw [← hiSup_eq, lintegral_iSup (fun n => ((hf_meas n).pow_const 2).ennreal_ofReal) hmono_fn]
    refine iSup_le fun n => ?_
    have hfi : Integrable (fun t => f n t ^ 2) μ :=
      Integrable.of_bound ((hf_meas n).pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
        (ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound n t) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hf_sq_le n)
  have hμ_int : Integrable (fun t => t ^ 2) μ := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ t, ‖t ^ 2‖ₑ ∂μ) = ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂μ :=
      lintegral_congr fun t => by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint_μ ENNReal.ofReal_lt_top
  have hμ_bound : (∫ t, t ^ 2 ∂μ) ≤ 3 * C₂ / (1 - θ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_μ
    rw [← ofReal_integral_eq_lintegral_ofReal hμ_int (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  -- Bound the right marginal second moment via `s^2 ≤ 2 t^2 + 2 (t - s)^2`
  have hμK_int : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 * K z.1 z.2) (μ.prod ν) := by
    have hmeas_z1 : AEStronglyMeasurable (fun z : ℝ × ℝ => z.1 ^ 2 * K z.1 z.2) (μ.prod ν) :=
      ((measurable_fst.pow_const 2).aestronglyMeasurable).mul hl.joint.aestronglyMeasurable
    rw [integrable_prod_iff hmeas_z1]
    refine ⟨?_, ?_⟩
    · filter_upwards [hl.row] with t hrow
      exact hrow.1.const_mul (t ^ 2)
    · refine hμ_int.congr ?_
      filter_upwards [hl.row, (Measure.ae_ae_of_ae_prod hK_nn)] with t hrow hKpos
      have heq : (fun s => ‖t ^ 2 * K t s‖) =ᵐ[ν] fun s => t ^ 2 * K t s :=
        hKpos.mono fun s hs => Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hs)
      rw [integral_congr_ae heq, integral_const_mul, hrow.2, mul_one]
  have hνK_int : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * K z.1 z.2) (μ.prod ν) := by
    refine ((hμK_int.const_mul 2).add (hlag_int.const_mul 2)).mono'
      (((measurable_snd.pow_const 2).aestronglyMeasurable).mul hl.joint.aestronglyMeasurable) ?_
    filter_upwards [hK_nn] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hz)]
    have hsq : z.2 ^ 2 ≤ 2 * z.1 ^ 2 + 2 * (z.1 - z.2) ^ 2 := by
      nlinarith [sq_nonneg (2 * z.1 - z.2)]
    have := mul_le_mul_of_nonneg_right hsq hz
    dsimp only [Pi.add_apply]
    linarith
  have hν_int : Integrable (fun s => s ^ 2) ν := by
    have h1 := hνK_int.integral_prod_right
    refine h1.congr ?_
    filter_upwards [hl.col] with s hcol
    change (∫ t, s ^ 2 * Function.swap K s t ∂μ) = s ^ 2
    rw [integral_const_mul, hcol.2, mul_one]
  have hν_bound : (∫ s, s ^ 2 ∂ν) ≤ 6 * C₂ / (1 - θ) + 2 * C₂ := by
    have hL : (∫ s, s ^ 2 ∂ν) = ∫ z : ℝ × ℝ, z.2 ^ 2 * K z.1 z.2 ∂(μ.prod ν) := by
      rw [integral_prod_symm _ hνK_int]
      refine integral_congr_ae ?_
      filter_upwards [hl.col] with s hcol
      change s ^ 2 = ∫ t, s ^ 2 * Function.swap K s t ∂μ
      rw [integral_const_mul, hcol.2, mul_one]
    have hM1 : (∫ z : ℝ × ℝ, z.1 ^ 2 * K z.1 z.2 ∂(μ.prod ν)) = ∫ t, t ^ 2 ∂μ := by
      rw [integral_prod _ hμK_int]
      refine integral_congr_ae ?_
      filter_upwards [hl.row] with t hrow
      rw [integral_const_mul, hrow.2, mul_one]
    have hineq : (∫ z : ℝ × ℝ, z.2 ^ 2 * K z.1 z.2 ∂(μ.prod ν)) ≤
        2 * (∫ z : ℝ × ℝ, z.1 ^ 2 * K z.1 z.2 ∂(μ.prod ν)) +
        2 * (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * K z.1 z.2 ∂(μ.prod ν)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hμK_int.const_mul 2) (hlag_int.const_mul 2)]
      refine integral_mono_ae hνK_int ((hμK_int.const_mul 2).add (hlag_int.const_mul 2)) ?_
      filter_upwards [hK_nn] with z hz
      have hsq : z.2 ^ 2 ≤ 2 * z.1 ^ 2 + 2 * (z.1 - z.2) ^ 2 := by
        nlinarith [sq_nonneg (2 * z.1 - z.2)]
      have := mul_le_mul_of_nonneg_right hsq hz
      linarith
    have h6 : 2 * (3 * C₂ / (1 - θ)) = 6 * C₂ / (1 - θ) := by ring
    rw [hL]
    linarith [hM1, hμ_bound, hlag, h6]
  exact ⟨hμ_int, hμ_bound, hν_int, hν_bound⟩

/-- Markov tail bound and uniform mass concentration on `[-R, R]` from a finite second moment. -/
theorem markov_mass_Icc_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] {M₂ R : ℝ}
    (hR : 0 < R) (hint : Integrable (fun t => t ^ 2) μ) (hM₂ : (∫ t, t ^ 2 ∂μ) ≤ M₂) :
    1 - M₂ / R ^ 2 ≤ μ.real (Icc (-R) R) := by
  have hcompl : (Icc (-R) R)ᶜ = {t : ℝ | R < |t|} := by
    ext t
    simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq]
    rw [← abs_le, not_le]
  have htail : R ^ 2 * μ.real (Icc (-R) R)ᶜ ≤ ∫ t, t ^ 2 ∂μ := by
    have h1 : (∫ _ in (Icc (-R) R)ᶜ, R ^ 2 ∂μ) ≤ ∫ t in (Icc (-R) R)ᶜ, t ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint.integrableOn measurableSet_Icc.compl ?_
      intro t ht
      rw [hcompl] at ht
      rw [← sq_abs t]
      exact pow_le_pow_left₀ hR.le ht.le 2
    have h2 := h1.trans (setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
    exact h2
  have hcompl_le : μ.real (Icc (-R) R)ᶜ ≤ M₂ / R ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hR)).mpr (htail.trans hM₂)
  have hadd : μ.real (Icc (-R) R) + μ.real (Icc (-R) R)ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right measurableSet_Icc.compl,
      union_compl_self, probReal_univ]
  linarith

/-- Uniform energy upper bound `S ≤ 4 √(2 M₂ + 1) M^{P+1}` from the second-moment bound
and universal sup bound `0 ≤ u ≤ M`. -/
theorem uniform_energy_upper_of_second_moment {u : ℝ → ℝ} {P M S M₂ : ℝ}
    (hP : 0 < P) (hM : 0 ≤ M) (hS : 0 < S) (hM₂ : 0 ≤ M₂)
    (hu_b : ∀ t, 0 ≤ u t ∧ u t ≤ M)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_eq : μ = volume.withDensity (fun t => ENNReal.ofReal (S⁻¹ * u t ^ (P + 1))))
    (hint : Integrable (fun t => t ^ 2) μ) (hmom : (∫ t, t ^ 2 ∂μ) ≤ M₂) :
    S ≤ 4 * Real.sqrt (2 * M₂ + 1) * M ^ (P + 1) := by
  let R : ℝ := Real.sqrt (2 * M₂ + 1)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * M₂ + 1 := Real.sq_sqrt (by positivity)
  have hmarkov := markov_mass_Icc_ge hR_pos hint hmom
  have hhalf : (1 / 2 : ℝ) ≤ μ.real (Icc (-R) R) := by
    have hdiv : M₂ / R ^ 2 ≤ 1 / 2 := by
      rw [hR_sq, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hμ_Icc : μ.real (Icc (-R) R) ≤ S⁻¹ * (2 * R * M ^ (P + 1)) := by
    rw [hμ_eq, measureReal_def, withDensity_apply _ measurableSet_Icc]
    have hle : (∫⁻ t in Icc (-R) R, ENNReal.ofReal (S⁻¹ * u t ^ (P + 1))) ≤
        ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (S⁻¹ * M ^ (P + 1)) := by
      refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu_b t).1 (hu_b t).2 (by positivity)) (inv_nonneg.mpr hS.le)
    rw [setLIntegral_const, Real.volume_Icc, show R - -R = 2 * R by ring,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hS.le) (Real.rpow_nonneg hM _))] at hle
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto.trans_eq (by ring)
  have h1 : (1 / 2 : ℝ) ≤ S⁻¹ * (2 * R * M ^ (P + 1)) := hhalf.trans hμ_Icc
  have h2 := mul_le_mul_of_nonneg_left h1 hS.le
  rw [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at h2
  linarith

/-- Direct link to `Scout2.ConcentrationCompactness.levyConcentration`: a uniform second
moment `∫ t^2 dμ ≤ M₂` implies uniform Lévy concentration `1 - M₂ / R^2 ≤ levyConcentration μ R`,
ruling out both vanishing and dichotomy in Lions' trichotomy. -/
theorem levyConcentration_ge_of_second_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M₂ R : ℝ} (hR : 0 < R) (hint : Integrable (fun t => t ^ 2) μ)
    (hM₂ : (∫ t, t ^ 2 ∂μ) ≤ M₂) :
    1 - M₂ / R ^ 2 ≤ MeasureTheory.Measure.levyConcentration μ R := by
  have hball : Metric.closedBall (0 : ℝ) R = Icc (-R) R := by
    ext t; simp [Metric.mem_closedBall, abs_le]
  refine (markov_mass_Icc_ge hR hint hM₂).trans ?_
  rw [← hball, measureReal_def]
  exact MeasureTheory.Measure.toReal_closedBall_le_levyConcentration μ 0 R

end MorseBounds

/-! ## Section 6: Uniform Vanishing, `C₀(ℝ)²` Arzelà–Ascoli & `Path.compact` -/

section Compactness

/-- Uniform equicontinuity + uniform weighted second moment `∫ t^2 u_i(t)^{P_i+1} ≤ M₂`
forces uniform vanishing `sup_{|t| ≥ R} u_i(t) → 0` as `R → ∞`. -/
theorem uniform_vanishing_of_moment {ι : Type*} {u : ι → ℝ → ℝ} {P : ι → ℝ} {p_max M₂ : ℝ}
    (_hp_max : 0 ≤ p_max) (hM₂ : 0 ≤ M₂)
    (hP_b : ∀ i, 0 ≤ P i ∧ P i ≤ p_max)
    (hu_nn : ∀ i t, 0 ≤ u i t)
    (hmom : ∀ i, Integrable (fun t => t ^ 2 * u i t ^ (P i + 1)) volume ∧
      (∫ t, t ^ 2 * u i t ^ (P i + 1)) ≤ M₂)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ i t s, |t - s| ≤ δ → |u i t - u i s| ≤ ε) :
    ∀ ε > 0, ∃ R > 0, ∀ i t, R ≤ |t| → u i t ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hmod⟩ := hequi (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  let c : ℝ := min (1 : ℝ) ((ε / 2) ^ (p_max + 1))
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hε) _)
  let R : ℝ := max 2 (2 * Real.sqrt (M₂ / (2 * δ * c) + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  refine ⟨R, hR_pos, fun i t₀ ht₀ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hc_le : c ≤ (ε / 2) ^ (P i + 1) := by
    rcases le_total 1 (ε / 2) with h1 | h1
    · exact (min_le_left _ _).trans (Real.one_le_rpow h1 (by linarith [(hP_b i).1]))
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_exponent_ge (half_pos hε) h1 (by linarith [(hP_b i).2]))
  have hlow : (∫ _ in Icc (t₀ - δ) (t₀ + δ), (R / 2) ^ 2 * c) ≤
      ∫ t in Icc (t₀ - δ) (t₀ + δ), t ^ 2 * u i t ^ (P i + 1) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hmom i).1.integrableOn measurableSet_Icc ?_
    intro t ht
    have htd : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hu_t : ε / 2 ≤ u i t := by
      have hm := (abs_le.mp (hmod i t t₀ (htd.trans hδ_le0))).1
      linarith
    have ht_abs : R / 2 ≤ |t| := by
      have htri : |t₀| - |t - t₀| ≤ |t| := by
        have := abs_sub_abs_le_abs_sub t₀ t
        rw [abs_sub_comm] at this
        linarith
      linarith
    have ht_sq : (R / 2) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (by positivity) ht_abs 2
    have hu_pow : c ≤ u i t ^ (P i + 1) :=
      hc_le.trans (Real.rpow_le_rpow (half_pos hε).le hu_t (by linarith [(hP_b i).1]))
    exact mul_le_mul ht_sq hu_pow hc_pos.le (sq_nonneg _)
  have hsub : (∫ t in Icc (t₀ - δ) (t₀ + δ), t ^ 2 * u i t ^ (P i + 1)) ≤ M₂ :=
    (setIntegral_le_integral (hmom i).1
      (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_nn i t) _))).trans (hmom i).2
  have hconst : (∫ _ in Icc (t₀ - δ) (t₀ + δ), (R / 2) ^ 2 * c) = 2 * δ * ((R / 2) ^ 2 * c) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      show t₀ + δ - (t₀ - δ) = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity)]
  have hR_sq : M₂ / (2 * δ * c) + 1 ≤ (R / 2) ^ 2 := by
    have h1 : Real.sqrt (M₂ / (2 * δ * c) + 1) ≤ R / 2 := by
      have := le_max_right (2 : ℝ) (2 * Real.sqrt (M₂ / (2 * δ * c) + 1))
      linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hcontra : M₂ + 2 * δ * c ≤ 2 * δ * ((R / 2) ^ 2 * c) := by
    have h1 := mul_le_mul_of_nonneg_left hR_sq (by positivity : 0 ≤ 2 * δ * c)
    have hL : 2 * δ * c * (M₂ / (2 * δ * c) + 1) = M₂ + 2 * δ * c := by
      field_simp [(by positivity : 2 * δ * c ≠ 0)]
    linarith
  have h2dc : 0 < 2 * δ * c := by positivity
  linarith [hlow, hsub, hconst, hcontra, h2dc]

/-- Arzelà–Ascoli precompactness criterion in `C₀(ℝ, ℝ)` (`ZeroAtInftyContinuousMap ℝ ℝ`):
uniformly bounded, uniformly equicontinuous, and uniformly vanishing sets are totally bounded
and have compact closure. -/
theorem isCompact_closure_zeroAtInfty {S : Set C₀(ℝ, ℝ)}
    (hbdd : ∃ M : ℝ, ∀ f ∈ S, ‖f‖ ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ S, ∀ x y : ℝ, |x - y| < δ → |f x - f y| < ε)
    (hvanish : ∀ ε > 0, ∃ R > 0, ∀ f ∈ S, ∀ t : ℝ, R ≤ |t| → |f t| ≤ ε) :
    TotallyBounded S ∧ IsCompact (closure S) := by
  obtain ⟨M, hM⟩ := hbdd
  have htb : TotallyBounded S := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨R, hR, hvan⟩ := hvanish (ε / 4) (by positivity)
    let K : Set ℝ := Icc (-R) R
    have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    let res : C₀(ℝ, ℝ) → (K →ᵇ ℝ) := fun f =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : K => f x.1, f.continuous.comp continuous_subtype_val⟩
    let A : Set (K →ᵇ ℝ) := res '' S
    have hA_compact : IsCompact (closure A) := by
      refine BoundedContinuousFunction.arzela_ascoli (Icc (-max M 0) (max M 0)) isCompact_Icc A ?_ ?_
      · rintro _ x ⟨f, hf, rfl⟩
        have hfx : |f x.1| ≤ ‖f‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          change |f.toBCF x.1| ≤ ‖f.toBCF‖
          simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f.toBCF x.1
        have hle : |f x.1| ≤ max M 0 := hfx.trans ((hM f hf).trans (le_max_left _ _))
        exact abs_le.mp hle
      · intro x₀
        rw [Metric.equicontinuousAt_iff]
        intro ε' hε'
        obtain ⟨δ, hδ, hmod⟩ := hequi ε' hε'
        refine ⟨δ, hδ, fun x hx ⟨_, f, hf, rfl⟩ => ?_⟩
        rw [Real.dist_eq]
        change |f x₀.1 - f x.1| < ε'
        exact hmod f hf x₀.1 x.1 (by simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hx)
    have hA_tb : TotallyBounded A := hA_compact.totallyBounded.subset subset_closure
    obtain ⟨tA, htA_sub, htA_fin, htA_cov⟩ := Metric.finite_approx_of_totallyBounded hA_tb (ε / 2) (half_pos hε)
    have : Finite tA := htA_fin.to_subtype
    have hpick : ∀ y ∈ tA, ∃ g ∈ S, res g = y := fun y hy => htA_sub hy
    choose g hgS hgres using fun (y : tA) => hpick y.1 y.2
    let tS : Set C₀(ℝ, ℝ) := Set.range g
    refine ⟨tS, Set.finite_range g, fun f hf => ?_⟩
    have hfA : res f ∈ A := ⟨f, hf, rfl⟩
    obtain ⟨y, hy_mem, hy_ball⟩ := mem_iUnion₂.mp (htA_cov hfA)
    refine mem_iUnion₂.mpr ⟨g ⟨y, hy_mem⟩, ⟨⟨y, hy_mem⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    have hdist_le : dist f (g ⟨y, hy_mem⟩) ≤ ε / 2 := by
      rw [← ZeroAtInftyContinuousMap.isometry_toBCF.dist_eq,
        BoundedContinuousFunction.dist_le (half_pos hε).le]
      intro x
      change |f x - g ⟨y, hy_mem⟩ x| ≤ ε / 2
      by_cases hx : |x| ≤ R
      · have hxK : x ∈ K := abs_le.mp hx
        have h1 : |f x - g ⟨y, hy_mem⟩ x| = dist (res f ⟨x, hxK⟩) (res (g ⟨y, hy_mem⟩) ⟨x, hxK⟩) := by
          rw [Real.dist_eq]; rfl
        rw [h1, hgres ⟨y, hy_mem⟩]
        exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hxK⟩).trans hy_ball.le
      · push Not at hx
        have h1 : |f x| ≤ ε / 4 := hvan f hf x hx.le
        have h2 : |g ⟨y, hy_mem⟩ x| ≤ ε / 4 := hvan _ (hgS ⟨y, hy_mem⟩) x hx.le
        exact (abs_sub _ _).trans (by linarith)
    linarith
  exact ⟨htb, isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩⟩

/-- Product version of Arzelà–Ascoli precompactness in `C₀(ℝ, ℝ) × C₀(ℝ, ℝ)`. -/
theorem isCompact_closure_zeroAtInfty_prod {S : Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ))}
    (hbdd : ∃ M : ℝ, ∀ p ∈ S, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ S, ∀ x y : ℝ, |x - y| < δ →
      |p.1 x - p.1 y| < ε ∧ |p.2 x - p.2 y| < ε)
    (hvanish : ∀ ε > 0, ∃ R > 0, ∀ p ∈ S, ∀ t : ℝ, R ≤ |t| → |p.1 t| ≤ ε ∧ |p.2 t| ≤ ε) :
    IsCompact (closure S) := by
  obtain ⟨M, hM⟩ := hbdd
  have hc1 : IsCompact (closure (Prod.fst '' S)) :=
    (isCompact_closure_zeroAtInfty ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact (hM p hp).1⟩
      (fun ε hε => by
        obtain ⟨δ, hδ, h⟩ := hequi ε hε
        exact ⟨δ, hδ, by rintro _ ⟨p, hp, rfl⟩ x y hxy; exact (h p hp x y hxy).1⟩)
      (fun ε hε => by
        obtain ⟨R, hR, h⟩ := hvanish ε hε
        exact ⟨R, hR, by rintro _ ⟨p, hp, rfl⟩ t ht; exact (h p hp t ht).1⟩)).2
  have hc2 : IsCompact (closure (Prod.snd '' S)) :=
    (isCompact_closure_zeroAtInfty ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact (hM p hp).2⟩
      (fun ε hε => by
        obtain ⟨δ, hδ, h⟩ := hequi ε hε
        exact ⟨δ, hδ, by rintro _ ⟨p, hp, rfl⟩ x y hxy; exact (h p hp x y hxy).2⟩)
      (fun ε hε => by
        obtain ⟨R, hR, h⟩ := hvanish ε hε
        exact ⟨R, hR, by rintro _ ⟨p, hp, rfl⟩ t ht; exact (h p hp t ht).2⟩)).2
  refine (hc1.prod hc2).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
  intro p hp
  exact ⟨subset_closure ⟨p, hp, rfl⟩, subset_closure ⟨p, hp, rfl⟩⟩

/-- Joint uniform convergence of `(u_k)^{P_k} → u_0^{P_0}` on `[0, M]` when `P_k → P_0 ∈ [p_min, p_max]`
with `0 < p_min` (using uniform continuity of `(y, m) ↦ y^m` on the compact rectangle). -/
theorem tendsto_rpow_uniform {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {P : ℕ → ℝ} {P₀ M p_min p_max : ℝ}
    (_hM : 0 ≤ M) (hp_min : 0 < p_min)
    (hu_b : ∀ k t, 0 ≤ u k t ∧ u k t ≤ M)
    (hu₀_b : ∀ t, 0 ≤ u₀ t ∧ u₀ t ≤ M)
    (hP_b : ∀ k, p_min ≤ P k ∧ P k ≤ p_max)
    (hP₀_b : p_min ≤ P₀ ∧ P₀ ≤ p_max)
    (hu_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, |u k t - u₀ t| < ε)
    (hP_lim : Tendsto P atTop (𝓝 P₀)) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, |u k t ^ P k - u₀ t ^ P₀| < ε := by
  let K : Set (ℝ × ℝ) := Icc 0 M ×ˢ Icc p_min p_max
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ p.2) K := fun p hp =>
    (Real.continuousAt_rpow_of_pos p (lt_of_lt_of_le hp_min hp.2.1)).continuousWithinAt
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => p.1 ^ p.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := hunif ε hε
  obtain ⟨N₁, hN₁⟩ := hu_unif δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hP_lim δ hδ
  refine ⟨max N₁ N₂, fun k hk t => ?_⟩
  have h1 : dist (u k t, P k) (u₀ t, P₀) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [Real.dist_eq] using hN₁ k (le_of_max_le_left hk) t)
      (hN₂ k (le_of_max_le_right hk))
  simpa only [Real.dist_eq] using hdist (u k t, P k) ⟨hu_b k t, hP_b k⟩ (u₀ t, P₀) ⟨hu₀_b t, hP₀_b⟩ h1

/-- Passing a cylindrical convolution equation `u_k = G_k * v_k^{Q_k}` to the limit under `L¹`
kernel convergence and uniform convergence of `v_k^{Q_k}`. -/
theorem limit_preserves_convolution {G : ℕ → ℝ → ℝ} {G₀ : ℝ → ℝ}
    {v : ℕ → ℝ → ℝ} {v₀ : ℝ → ℝ} {Q : ℕ → ℝ} {Q₀ M : ℝ}
    (hM : 0 ≤ M)
    (hG_int : ∀ k, Integrable (G k) volume) (hG₀_int : Integrable G₀ volume)
    (hG_lim : Tendsto (fun k => ∫ w, |G k w - G₀ w|) atTop (𝓝 0))
    (hv_meas : ∀ k, Measurable (v k)) (hv₀_meas : Measurable v₀)
    (hv_pow_b : ∀ k s, |v k s ^ Q k| ≤ M) (hv₀_pow_b : ∀ s, |v₀ s ^ Q₀| ≤ M)
    (hv_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ s, |v k s ^ Q k - v₀ s ^ Q₀| < ε)
    (t : ℝ) :
    Tendsto (fun k => ∫ s, G k (t - s) * v k s ^ Q k) atTop (𝓝 (∫ s, G₀ (t - s) * v₀ s ^ Q₀)) := by
  have hint_k : ∀ k, Integrable (fun s => G k (t - s) * v k s ^ Q k) volume := fun k => by
    refine ((hG_int k).comp_sub_left t).norm.const_mul M |>.mono'
      (((hG_int k).comp_sub_left t).aestronglyMeasurable.mul
        ((hv_meas k).pow_const (Q k)).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hv_pow_b k s) (abs_nonneg _)
  have hint_0 : Integrable (fun s => G₀ (t - s) * v₀ s ^ Q₀) volume := by
    refine (hG₀_int.comp_sub_left t).norm.const_mul M |>.mono'
      ((hG₀_int.comp_sub_left t).aestronglyMeasurable.mul
        (hv₀_meas.pow_const Q₀).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hv₀_pow_b s) (abs_nonneg _)
  have hint_mix : ∀ k, Integrable (fun s => G₀ (t - s) * v k s ^ Q k) volume := fun k => by
    refine (hG₀_int.comp_sub_left t).norm.const_mul M |>.mono'
      ((hG₀_int.comp_sub_left t).aestronglyMeasurable.mul
        ((hv_meas k).pow_const (Q k)).aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hv_pow_b k s) (abs_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let IG₀ : ℝ := ∫ w, |G₀ w|
  have hIG₀_nn : 0 ≤ IG₀ := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hG_lim.eventually (gt_mem_nhds (show 0 < ε / (2 * (M + 1)) by positivity)))
  obtain ⟨N₂, hN₂⟩ := hv_unif (ε / (2 * (IG₀ + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_k k) hint_0]
  have hsplit : (fun s => G k (t - s) * v k s ^ Q k - G₀ (t - s) * v₀ s ^ Q₀) =
      fun s => (G k (t - s) - G₀ (t - s)) * v k s ^ Q k + G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀) := by
    ext s; ring
  have hA_int : Integrable (fun s => (G k (t - s) - G₀ (t - s)) * v k s ^ Q k) volume :=
    ((hint_k k).sub (hint_mix k)).congr (ae_of_all _ fun s => by dsimp only [Pi.sub_apply]; ring)
  have hB_int : Integrable (fun s => G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀)) volume :=
    ((hint_mix k).sub hint_0).congr (ae_of_all _ fun s => by dsimp only [Pi.sub_apply]; ring)
  rw [hsplit, integral_add hA_int hB_int]
  have h1 : |∫ s, (G k (t - s) - G₀ (t - s)) * v k s ^ Q k| ≤ M * ∫ w, |G k w - G₀ w| := by
    calc
      |∫ s, (G k (t - s) - G₀ (t - s)) * v k s ^ Q k|
        ≤ ∫ s, |(G k (t - s) - G₀ (t - s)) * v k s ^ Q k| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s => (G k (t - s) - G₀ (t - s)) * v k s ^ Q k)
      _ ≤ ∫ s, M * |G k (t - s) - G₀ (t - s)| := by
          refine integral_mono_ae hA_int.abs ((((hG_int k).comp_sub_left t).sub (hG₀_int.comp_sub_left t)).abs.const_mul M)
            (ae_of_all _ fun s => ?_)
          dsimp only; rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hv_pow_b k s) (abs_nonneg _)
      _ = M * ∫ s, |G k (t - s) - G₀ (t - s)| := integral_const_mul _ _
      _ = M * ∫ w, |G k w - G₀ w| := by
          congr 1; exact integral_sub_left_eq_self (μ := volume) (fun w => |G k w - G₀ w|) t
  have h2 : |∫ s, G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀)| ≤ (ε / (2 * (IG₀ + 1))) * IG₀ := by
    calc
      |∫ s, G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀)|
        ≤ ∫ s, |G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s => G₀ (t - s) * (v k s ^ Q k - v₀ s ^ Q₀))
      _ ≤ ∫ s, (ε / (2 * (IG₀ + 1))) * |G₀ (t - s)| := by
          refine integral_mono_ae hB_int.abs ((hG₀_int.comp_sub_left t).abs.const_mul _)
            (ae_of_all _ fun s => ?_)
          dsimp only; rw [abs_mul, mul_comm (ε / (2 * (IG₀ + 1)))]
          exact mul_le_mul_of_nonneg_left (hN₂ k (le_of_max_le_right hk) s).le (abs_nonneg _)
      _ = (ε / (2 * (IG₀ + 1))) * ∫ s, |G₀ (t - s)| := integral_const_mul _ _
      _ = (ε / (2 * (IG₀ + 1))) * IG₀ := by
          congr 1; exact integral_sub_left_eq_self (μ := volume) (fun w => |G₀ w|) t
  have h1' : M * ∫ w, |G k w - G₀ w| < ε / 2 := by
    have hg := hN₁ k (le_of_max_le_left hk)
    have hnn : 0 ≤ ∫ w, |G k w - G₀ w| := integral_nonneg fun _ => abs_nonneg _
    have hmul : M * ∫ w, |G k w - G₀ w| ≤ (M + 1) * ∫ w, |G k w - G₀ w| :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have hlt : (M + 1) * ∫ w, |G k w - G₀ w| < (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_left hg (by positivity)
    have heq : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
    linarith
  have h2' : (ε / (2 * (IG₀ + 1))) * IG₀ < ε / 2 := by
    have hlt : (ε / (2 * (IG₀ + 1))) * IG₀ < (ε / (2 * (IG₀ + 1))) * (IG₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have heq : (ε / (2 * (IG₀ + 1))) * (IG₀ + 1) = ε / 2 := by
      field_simp [(by positivity : IG₀ + 1 ≠ 0)]
    linarith
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence + uniform weighted second moment `∫ t^2 w_k(t) ≤ B` passes both total
energy `∫ w_k` and median integral `∫ sgn(t) w_k(t)` to the limit `w₀`. -/
theorem limit_preserves_energy_and_median {w : ℕ → ℝ → ℝ} {w₀ : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hw_meas : ∀ k, Measurable (w k)) (hw₀_meas : Measurable w₀)
    (hw_nn : ∀ k t, 0 ≤ w k t) (hw₀_nn : ∀ t, 0 ≤ w₀ t)
    (hw_int : ∀ k, Integrable (w k) volume)
    (hmom : ∀ k, Integrable (fun t => t ^ 2 * w k t) volume ∧ (∫ t, t ^ 2 * w k t) ≤ B)
    (hw_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, |w k t - w₀ t| < ε) :
    Integrable w₀ volume ∧
    Tendsto (fun k => ∫ t, w k t) atTop (𝓝 (∫ t, w₀ t)) ∧
    Tendsto (fun k => medianIntegral (w k) 0) atTop (𝓝 (medianIntegral w₀ 0)) := by
  have hpt : ∀ t, Tendsto (fun k => w k t) atTop (𝓝 (w₀ t)) := fun t => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hw_unif ε hε
    exact ⟨N, fun k hk => by simpa only [Real.dist_eq] using hN k hk t⟩
  -- Uniform tail bound on `(Icc (-R) R)ᶜ` for `w k`
  have htail_k : ∀ k (R : ℝ), 0 < R → (∫ t in (Icc (-R) R)ᶜ, w k t) ≤ B / R ^ 2 := by
    intro k R hR
    have h1 : (∫ t in (Icc (-R) R)ᶜ, R ^ 2 * w k t) ≤ ∫ t in (Icc (-R) R)ᶜ, t ^ 2 * w k t := by
      refine setIntegral_mono_on ((hw_int k).const_mul (R ^ 2)).integrableOn
        (hmom k).1.integrableOn measurableSet_Icc.compl ?_
      intro t ht
      have hRt : R < |t| := by
        simp only [mem_compl_iff, mem_Icc] at ht
        rwa [← abs_le, not_le] at ht
      have hsq : R ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hR.le hRt.le 2
      exact mul_le_mul_of_nonneg_right hsq (hw_nn k t)
    rw [integral_const_mul] at h1
    have h2 := h1.trans ((setIntegral_le_integral (hmom k).1
      (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (hw_nn k t))).trans (hmom k).2)
    exact (le_div_iff₀' (sq_pos_of_pos hR)).mpr h2
  -- Fatou gives integrability of `w₀` and the same tail bound `B / R^2`
  have htail_0_lint : ∀ (R : ℝ), 0 < R →
      (∫⁻ t in (Icc (-R) R)ᶜ, ENNReal.ofReal (w₀ t)) ≤ ENNReal.ofReal (B / R ^ 2) := by
    intro R hR
    have hfat := lintegral_liminf_le (u := atTop) (μ := volume.restrict (Icc (-R) R)ᶜ)
      (fun k => (hw_meas k).ennreal_ofReal)
    have hlim_eq : ∀ t, liminf (fun k => ENNReal.ofReal (w k t)) atTop = ENNReal.ofReal (w₀ t) :=
      fun t => ((ENNReal.continuous_ofReal.tendsto (w₀ t)).comp (hpt t)).liminf_eq
    simp_rw [hlim_eq] at hfat
    refine hfat.trans ?_
    refine liminf_le_of_le (by isBoundedDefault) (fun b hb => ?_)
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_int k).integrableOn
      (ae_of_all _ fun t => hw_nn k t)]
    exact ENNReal.ofReal_le_ofReal (htail_k k R hR)
  have hw₀_int_Icc : ∀ R : ℝ, IntegrableOn w₀ (Icc (-R) R) volume := fun R => by
    obtain ⟨N, hN⟩ := hw_unif 1 zero_lt_one
    have hdom : IntegrableOn (fun t => w N t + 1) (Icc (-R) R) volume :=
      (hw_int N).integrableOn.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hdom.mono' hw₀_meas.aestronglyMeasurable.restrict (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hw₀_nn t)]
    have h1 := (abs_le.mp (hN N le_rfl t).le).1
    linarith
  have hw₀_int : Integrable w₀ volume := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
    refine ⟨hw₀_int_Icc 1, ⟨hw₀_meas.aestronglyMeasurable.restrict, ?_⟩⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => hw₀_nn t)]
    exact lt_of_le_of_lt (htail_0_lint 1 zero_lt_one) ENNReal.ofReal_lt_top
  have htail_0 : ∀ (R : ℝ), 0 < R → (∫ t in (Icc (-R) R)ᶜ, w₀ t) ≤ B / R ^ 2 := by
    intro R hR
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_0_lint R hR)
    rw [← ofReal_integral_eq_lintegral_ofReal hw₀_int.integrableOn (ae_of_all _ fun t => hw₀_nn t),
      ENNReal.toReal_ofReal (integral_nonneg fun t => hw₀_nn t),
      ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  -- Unified convergence for `∫ φ(t) * w_k(t)` for any measurable `φ` with `|φ| ≤ 1`
  have hconv_weighted : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ t, |φ t| ≤ 1) →
      Tendsto (fun k => ∫ t, φ t * w k t) atTop (𝓝 (∫ t, φ t * w₀ t)) := by
    intro φ hφ_meas hφ_b
    have hφk_int : ∀ k, Integrable (fun t => φ t * w k t) volume := fun k =>
      (hw_int k).norm.mono' (hφ_meas.aestronglyMeasurable.mul (hw_meas k).aestronglyMeasurable)
        (ae_of_all _ fun t => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ_b t) (abs_nonneg _))
    have hφ0_int : Integrable (fun t => φ t * w₀ t) volume :=
      hw₀_int.norm.mono' (hφ_meas.aestronglyMeasurable.mul hw₀_meas.aestronglyMeasurable)
        (ae_of_all _ fun t => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ_b t) (abs_nonneg _))
    rw [Metric.tendsto_atTop]
    intro ε hε
    let R : ℝ := Real.sqrt (4 * B / ε + 1)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = 4 * B / ε + 1 := Real.sq_sqrt (by positivity)
    have hBR : 2 * (B / R ^ 2) < ε / 2 := by
      have h1 : 4 * B < ε * R ^ 2 := by
        rw [hR_sq, mul_add, mul_div_cancel₀ _ hε.ne']
        linarith
      rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      linarith
    obtain ⟨N, hN⟩ := hw_unif (ε / (4 * (2 * R))) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, ← integral_add_compl measurableSet_Icc (hφk_int k),
      ← integral_add_compl measurableSet_Icc hφ0_int]
    have hdiff_eq :
        ((∫ t in Icc (-R) R, φ t * w k t) + ∫ t in (Icc (-R) R)ᶜ, φ t * w k t) -
        ((∫ t in Icc (-R) R, φ t * w₀ t) + ∫ t in (Icc (-R) R)ᶜ, φ t * w₀ t) =
        ((∫ t in Icc (-R) R, φ t * w k t) - ∫ t in Icc (-R) R, φ t * w₀ t) +
        (∫ t in (Icc (-R) R)ᶜ, φ t * w k t) - ∫ t in (Icc (-R) R)ᶜ, φ t * w₀ t := by ring
    rw [hdiff_eq]
    have hcore : |(∫ t in Icc (-R) R, φ t * w k t) - ∫ t in Icc (-R) R, φ t * w₀ t| ≤ ε / 2 := by
      rw [← integral_sub (hφk_int k).integrableOn hφ0_int.integrableOn]
      calc
        |∫ t in Icc (-R) R, (φ t * w k t - φ t * w₀ t)|
          ≤ ∫ t in Icc (-R) R, |φ t * w k t - φ t * w₀ t| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := volume.restrict (Icc (-R) R))
                (fun t => φ t * w k t - φ t * w₀ t)
        _ ≤ ∫ _ in Icc (-R) R, (ε / (4 * (2 * R))) := by
            refine setIntegral_mono_on ((hφk_int k).integrableOn.sub hφ0_int.integrableOn).abs
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t _ => ?_
            have hfac : φ t * w k t - φ t * w₀ t = φ t * (w k t - w₀ t) := by ring
            rw [hfac, abs_mul]
            exact (mul_le_mul_of_nonneg_right (hφ_b t) (abs_nonneg _)).trans
              (by rw [one_mul]; exact (hN k hk t).le)
        _ = 2 * R * (ε / (4 * (2 * R))) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
              show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by positivity)]
        _ = ε / 4 := by field_simp [(by positivity : 2 * R ≠ 0)]
        _ ≤ ε / 2 := by linarith
    have ht1 : |∫ t in (Icc (-R) R)ᶜ, φ t * w k t| ≤ B / R ^ 2 := by
      calc
        |∫ t in (Icc (-R) R)ᶜ, φ t * w k t|
          ≤ ∫ t in (Icc (-R) R)ᶜ, |φ t * w k t| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := volume.restrict (Icc (-R) R)ᶜ) (fun t => φ t * w k t)
        _ ≤ ∫ t in (Icc (-R) R)ᶜ, w k t := by
            refine setIntegral_mono_on (hφk_int k).integrableOn.abs (hw_int k).integrableOn
              measurableSet_Icc.compl fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn k t)]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ_b t) (hw_nn k t)
        _ ≤ B / R ^ 2 := htail_k k R hR_pos
    have ht2 : |∫ t in (Icc (-R) R)ᶜ, φ t * w₀ t| ≤ B / R ^ 2 := by
      calc
        |∫ t in (Icc (-R) R)ᶜ, φ t * w₀ t|
          ≤ ∫ t in (Icc (-R) R)ᶜ, |φ t * w₀ t| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := volume.restrict (Icc (-R) R)ᶜ) (fun t => φ t * w₀ t)
        _ ≤ ∫ t in (Icc (-R) R)ᶜ, w₀ t := by
            refine setIntegral_mono_on hφ0_int.integrableOn.abs hw₀_int.integrableOn
              measurableSet_Icc.compl fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (hw₀_nn t)]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hφ_b t) (hw₀_nn t)
        _ ≤ B / R ^ 2 := htail_0 R hR_pos
    have htri := abs_sub ((∫ t in Icc (-R) R, φ t * w k t) - (∫ t in Icc (-R) R, φ t * w₀ t) +
        (∫ t in (Icc (-R) R)ᶜ, φ t * w k t)) (∫ t in (Icc (-R) R)ᶜ, φ t * w₀ t)
    have htri2 := abs_add_le ((∫ t in Icc (-R) R, φ t * w k t) - (∫ t in Icc (-R) R, φ t * w₀ t))
        (∫ t in (Icc (-R) R)ᶜ, φ t * w k t)
    linarith
  refine ⟨hw₀_int, ?_, ?_⟩
  · simpa only [one_mul] using hconv_weighted (fun _ => 1) measurable_const (fun _ => by simp)
  · have hsign_meas : Measurable Real.sign := by
      unfold Real.sign
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
    have hsign_b : ∀ t, |Real.sign t| ≤ 1 := fun t => by
      rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
    simpa only [medianIntegral, sub_zero] using hconv_weighted Real.sign hsign_meas hsign_b

/-- Strict positivity of a nontrivial continuous nonnegative solution of the cylindrical system
`u₀ = G₀ * v₀^{Q₀}`, `v₀ = G₀^∨ * u₀^{P₀}` with a.e. positive kernel `G₀`. -/
theorem limit_strictly_positive {G₀ u₀ v₀ : ℝ → ℝ} {P₀ Q₀ : ℝ}
    (hP₀ : 0 < P₀) (_hQ₀ : 0 < Q₀)
    (hu₀_cont : Continuous u₀) (_hv₀_cont : Continuous v₀)
    (hu₀_nn : ∀ t, 0 ≤ u₀ t) (hv₀_nn : ∀ s, 0 ≤ v₀ s)
    (hG₀_pos : ∀ᵐ w ∂volume, 0 < G₀ w)
    (hS₀_pos : 0 < ∫ t, u₀ t ^ (P₀ + 1))
    (heqL : ∀ t, Integrable (fun s => G₀ (t - s) * v₀ s ^ Q₀) volume ∧ u₀ t = ∫ s, G₀ (t - s) * v₀ s ^ Q₀)
    (heqR : ∀ s, Integrable (fun t => G₀ (t - s) * u₀ t ^ P₀) volume ∧ v₀ s = ∫ t, G₀ (t - s) * u₀ t ^ P₀) :
    (∀ t, 0 < u₀ t) ∧ (∀ s, 0 < v₀ s) := by
  have hu_ex : ∃ t₀, 0 < u₀ t₀ := by
    by_contra hall
    push Not at hall
    have hz : ∀ t, u₀ t ^ (P₀ + 1) = 0 := fun t => by
      rw [le_antisymm (hall t) (hu₀_nn t), Real.zero_rpow (by positivity)]
    simp [hz] at hS₀_pos
  obtain ⟨t₀, ht₀⟩ := hu_ex
  have hpos_v : ∀ s, 0 < v₀ s := by
    intro s
    rw [(heqR s).2]
    have hopen : IsOpen {t : ℝ | 0 < u₀ t} := isOpen_lt continuous_const hu₀_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
    have hG_shift : ∀ᵐ t ∂volume, 0 < G₀ (t - s) :=
      (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hG₀_pos
    have hnn : ∀ᵐ t ∂volume, 0 ≤ G₀ (t - s) * u₀ t ^ P₀ :=
      hG_shift.mono fun t ht =>
        mul_nonneg ht.le (Real.rpow_nonneg (hu₀_nn t) _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (heqR s).1).mp h0.symm
    have hvol : volume (Ioo (t₀ - δ) (t₀ + δ)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have : (ae (volume.restrict (Ioo (t₀ - δ) (t₀ + δ)))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hvol)
    obtain ⟨t, ht_int, ht_G, ht_0⟩ := ((ae_restrict_mem (s := Ioo (t₀ - δ) (t₀ + δ)) measurableSet_Ioo).and
      ((ae_restrict_of_ae hG_shift).and (ae_restrict_of_ae hae0))).exists
    have htu : 0 < u₀ t := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht_int.1], by linarith [ht_int.2]⟩)
    exact (mul_pos ht_G (Real.rpow_pos_of_pos htu P₀)).ne' ht_0
  have hpos_u : ∀ t, 0 < u₀ t := by
    intro t
    rw [(heqL t).2]
    have hG_sub : ∀ᵐ s ∂volume, 0 < G₀ (t - s) :=
      (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hG₀_pos
    have hnn : ∀ᵐ s ∂volume, 0 ≤ G₀ (t - s) * v₀ s ^ Q₀ :=
      hG_sub.mono fun s hs => mul_nonneg hs.le (Real.rpow_nonneg (hv₀_nn s) _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 => ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (heqL t).1).mp h0.symm
    obtain ⟨s, hsG, hs0⟩ := (hG_sub.and hae0).exists
    exact (mul_pos hsG (Real.rpow_pos_of_pos (hpos_v s) Q₀)).ne' hs0
  exact ⟨hpos_u, hpos_v⟩

/-- Direct discharge of `HlsLean.Global.Path.compact`:
for any family of solutions `sol : Global.Segment → Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ))` whose Morse-1
locus `F s := {x ∈ sol s | pq s * (radial s x).second = 1}` satisfies the uniform sup,
equicontinuity, and second-moment bounds established in Section 5, and is closed under limits
in `Segment × (C₀(ℝ, ℝ) × C₀(ℝ, ℝ))`, the family graph `Secant.familyGraph F` is compact. -/
theorem isCompact_morse_familyGraph
    (sol : Global.Segment → Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)))
    (pq : Global.Segment → ℝ)
    (radial : Global.Segment → (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) → Global.RadialData)
    (hbdd : ∃ M : ℝ, ∀ s x, x ∈ sol s → pq s * (radial s x).second = 1 → ‖x.1‖ ≤ M ∧ ‖x.2‖ ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ s x, x ∈ sol s → pq s * (radial s x).second = 1 →
      ∀ t₁ t₂ : ℝ, |t₁ - t₂| < δ → |x.1 t₁ - x.1 t₂| < ε ∧ |x.2 t₁ - x.2 t₂| < ε)
    (hvanish : ∀ ε > 0, ∃ R > 0, ∀ s x, x ∈ sol s → pq s * (radial s x).second = 1 →
      ∀ t : ℝ, R ≤ |t| → |x.1 t| ≤ ε ∧ |x.2 t| ≤ ε)
    (hclosed : IsClosed (Secant.familyGraph (fun s => {x ∈ sol s | pq s * (radial s x).second = 1}))) :
    IsCompact (Secant.familyGraph (fun s => {x ∈ sol s | pq s * (radial s x).second = 1})) := by
  let F : Global.Segment → Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) :=
    fun s => {x ∈ sol s | pq s * (radial s x).second = 1}
  let S : Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) := Prod.snd '' Secant.familyGraph F
  have hS_comp : IsCompact (closure S) := by
    refine isCompact_closure_zeroAtInfty_prod ?_ ?_ ?_
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, by rintro _ ⟨⟨s, x⟩, ⟨hxs, hxm⟩, rfl⟩; exact hM s x hxs hxm⟩
    · intro ε hε
      obtain ⟨δ, hδ, h⟩ := hequi ε hε
      exact ⟨δ, hδ, by rintro _ ⟨⟨s, x⟩, ⟨hxs, hxm⟩, rfl⟩ t₁ t₂ ht; exact h s x hxs hxm t₁ t₂ ht⟩
    · intro ε hε
      obtain ⟨R, hR, h⟩ := hvanish ε hε
      exact ⟨R, hR, by rintro _ ⟨⟨s, x⟩, ⟨hxs, hxm⟩, rfl⟩ t ht; exact h s x hxs hxm t ht⟩
  have : CompactSpace Global.Segment := isCompact_iff_compactSpace.mp isCompact_Icc
  have hbox : IsCompact ((univ : Set Global.Segment) ×ˢ closure S) :=
    isCompact_univ.prod hS_comp
  refine hbox.of_isClosed_subset hclosed ?_
  rintro ⟨s, x⟩ hmem
  exact ⟨mem_univ s, subset_closure ⟨(s, x), hmem, rfl⟩⟩

/-- Complete end-to-end Morse-index-1 compactness theorem (`prop:morse-comp` + `Path.compact`):
derives `IsCompact (Secant.familyGraph (fun s => {x ∈ sol s | pq s * (radial s x).second = 1}))`
directly from:
- continuous exponents `(P, Q)` on `Segment` with `1 < P * Q`,
- continuous `L¹` positive kernels `G : Segment → ℝ → ℝ` with uniform 2nd lag moment and
  uniform local `L¹` modulus of continuity,
- the cylindrical solution equations, universal sup bound, median-zero pinning, and conditional
  operator realization for `radial s x`, plus continuity of `pq * second` on `sol`. -/
theorem morse_one_familyGraph_isCompact
    (P Q : Global.Segment → ℝ) (G : Global.Segment → ℝ → ℝ)
    (sol : Global.Segment → Set (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)))
    (radial : Global.Segment → (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) → Global.RadialData)
    (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hP_pos : ∀ s, 0 < P s) (hQ_pos : ∀ s, 0 < Q s) (hPQ_gt : ∀ s, 1 < P s * Q s)
    (hG_meas : ∀ s, Measurable (G s))
    (hG_pos : ∀ s, ∀ᵐ w ∂volume, 0 < G s w)
    (hG_nn : ∀ s w, 0 ≤ G s w)
    (hG_int : ∀ s, Integrable (G s) volume)
    (hG_cont : ∀ s₀, Tendsto (fun s => ∫ w, |G s w - G s₀ w|) (𝓝 s₀) (𝓝 0))
    (hG_mod : ∀ ε > 0, ∃ δ > 0, ∀ s h, |h| < δ → (∫ w, |G s (w + h) - G s w|) < ε)
    (J₂ : ℝ) (hJ₂ : ∀ s, Integrable (fun w => w ^ 2 * G s w) volume ∧ (∫ w, w ^ 2 * G s w) ≤ J₂)
    (M : ℝ) (hM : 1 ≤ M)
    (hsol_char : ∀ s (x : C₀(ℝ, ℝ) × C₀(ℝ, ℝ)), x ∈ sol s ↔
      (∀ t, 0 < x.1 t ∧ 0 < x.2 t) ∧
      (∀ t, x.1 t ≤ M ∧ x.2 t ≤ M) ∧
      (∀ t, Integrable (fun y => G s (t - y) * x.2 y ^ Q s) volume ∧
        x.1 t = ∫ y, G s (t - y) * x.2 y ^ Q s) ∧
      (∀ y, Integrable (fun t => G s (t - y) * x.1 t ^ P s) volume ∧
        x.2 y = ∫ t, G s (t - y) * x.1 t ^ P s) ∧
      Integrable (fun t => x.1 t ^ (P s + 1)) volume ∧
      Integrable (fun y => x.2 y ^ (Q s + 1)) volume ∧
      (∫ t, x.1 t ^ (P s + 1)) = (∫ y, x.2 y ^ (Q s + 1)) ∧
      medianIntegral (fun t => x.1 t ^ (P s + 1)) 0 = 0)
    -- Uniform energy lower bound (from `sup_lower_bound` + `energy_lower_of_modulus`)
    (c₁ : ℝ) (hc₁ : 0 < c₁)
    (henergy_low : ∀ s x, x ∈ sol s → c₁ ≤ ∫ t, x.1 t ^ (P s + 1))
    -- Cylindrical conditional operator realization matching `radial s x`
    (hsecond_bound : ∀ s x, x ∈ sol s →
      let S := ∫ t, x.1 t ^ (P s + 1)
      let μ := volume.withDensity (fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (P s + 1)))
      let ν := volume.withDensity (fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (Q s + 1)))
      ∃ (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
        (C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ),
        Hardy.Law μ ν (fun t y => S * G s (t - y) / (x.1 t * x.2 y)) ∧
        Riesz.Represents C (fun t y => S * G s (t - y) / (x.1 t * x.2 y)) ∧
        (∀ g : Riesz.L2 μ, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ (radial s x).second * ‖g‖ ^ 2))
    -- Continuity of `second` on the solution graph (from `Scout3.MinMax.continuous_singularValue`)
    (hsec_cont : ∀ (sn : ℕ → Global.Segment) (xn : ℕ → C₀(ℝ, ℝ) × C₀(ℝ, ℝ))
      (s₀ : Global.Segment) (x₀ : C₀(ℝ, ℝ) × C₀(ℝ, ℝ)),
      (∀ k, xn k ∈ sol (sn k)) → x₀ ∈ sol s₀ →
      Tendsto sn atTop (𝓝 s₀) → Tendsto xn atTop (𝓝 x₀) →
      Tendsto (fun k => (radial (sn k) (xn k)).second) atTop (𝓝 (radial s₀ x₀).second)) :
    IsCompact (Secant.familyGraph (fun s => {x ∈ sol s | (P s * Q s) * (radial s x).second = 1})) := by
  have : CompactSpace Global.Segment := isCompact_iff_compactSpace.mp isCompact_Icc
  -- Step 1: Compact parameter bounds on `Segment`
  have hne_seg : (univ : Set Global.Segment).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
  obtain ⟨sPmin, _, hPmin⟩ := isCompact_univ.exists_isMinOn hne_seg hP_cont.continuousOn
  obtain ⟨sPmax, _, hPmax⟩ := isCompact_univ.exists_isMaxOn hne_seg hP_cont.continuousOn
  obtain ⟨sQmin, _, hQmin⟩ := isCompact_univ.exists_isMinOn hne_seg hQ_cont.continuousOn
  obtain ⟨sQmax, _, hQmax⟩ := isCompact_univ.exists_isMaxOn hne_seg hQ_cont.continuousOn
  obtain ⟨sPQmin, _, hPQmin⟩ := isCompact_univ.exists_isMinOn hne_seg (hP_cont.mul hQ_cont).continuousOn
  let p_min := P sPmin; let p_max := P sPmax
  let q_min := Q sQmin; let q_max := Q sQmax
  let pq_min := P sPQmin * Q sPQmin
  have hp_min_pos : 0 < p_min := hP_pos sPmin
  have hq_min_pos : 0 < q_min := hQ_pos sQmin
  have hpq_min_gt : 1 < pq_min := hPQ_gt sPQmin
  let θ : ℝ := pq_min⁻¹
  have hθ_lt : θ < 1 := inv_lt_one_of_one_lt₀ hpq_min_gt
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let J₂' := max J₂ 0
  have hJ₂'_nn : 0 ≤ J₂' := le_max_right _ _
  let C₂ : ℝ := 2 * M ^ (p_max + q_max) * J₂'
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let M₂ : ℝ := 3 * C₂ / (1 - θ)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  let M₂_R : ℝ := 6 * C₂ / (1 - θ) + 2 * C₂
  have hM₂_R_nn : 0 ≤ M₂_R := by positivity
  let S_max : ℝ := 4 * Real.sqrt (2 * M₂ + 1) * M ^ (p_max + 1)
  have hS_max_nn : 0 ≤ S_max := by positivity
  -- Step 2: Uniform sup bound, equicontinuity, second moment, and energy upper bound on the Morse-1 locus
  have hsup : ∀ s x, x ∈ sol s → P s * Q s * (radial s x).second = 1 → ‖x.1‖ ≤ M ∧ ‖x.2‖ ≤ M := by
    intro s x hxs _
    obtain ⟨hpos, hle, _⟩ := (hsol_char s x).mp hxs
    constructor
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (zero_le_one.trans hM)]
      intro t; change |x.1 t| ≤ M; rw [abs_of_pos (hpos t).1]; exact (hle t).1
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (zero_le_one.trans hM)]
      intro t; change |x.2 t| ≤ M; rw [abs_of_pos (hpos t).2]; exact (hle t).2
  have hequi : ∀ ε > 0, ∃ δ > 0, ∀ s x, x ∈ sol s → P s * Q s * (radial s x).second = 1 →
      ∀ t₁ t₂ : ℝ, |t₁ - t₂| < δ → |x.1 t₁ - x.1 t₂| < ε ∧ |x.2 t₁ - x.2 t₂| < ε := by
    intro ε hε
    let Mpow : ℝ := M ^ max p_max q_max + 1
    have hMpow_pos : 0 < Mpow := by positivity
    obtain ⟨δ, hδ, hGm⟩ := hG_mod (ε / Mpow) (div_pos hε hMpow_pos)
    refine ⟨δ, hδ, fun s x hxs _ t₁ t₂ ht => ?_⟩
    obtain ⟨hpos, hle, heq1, heq2, _⟩ := (hsol_char s x).mp hxs
    have h1 : |x.1 t₁ - x.1 t₂| ≤ M ^ Q s * ∫ w, |G s (w + (t₁ - t₂)) - G s w| :=
      convolution_diff_le (f := fun y => x.2 y ^ Q s) (Real.rpow_nonneg (zero_le_one.trans hM) _) (hG_int s)
        (x.2.continuous.measurable.pow_const (Q s)).aestronglyMeasurable
        (fun y => by rw [abs_of_pos (Real.rpow_pos_of_pos (hpos y).2 _)]; exact Real.rpow_le_rpow (hpos y).2.le (hle y).2 (hQ_pos s).le)
        (fun t => (heq1 t).2) t₁ t₂
    have h2 : |x.2 t₁ - x.2 t₂| ≤ M ^ P s * ∫ w, |G s (-(w + (t₁ - t₂))) - G s (-w)| :=
      convolution_diff_le (f := fun t => x.1 t ^ P s) (Real.rpow_nonneg (zero_le_one.trans hM) _) (hG_int s).comp_neg
        (x.1.continuous.measurable.pow_const (P s)).aestronglyMeasurable
        (fun t => by rw [abs_of_pos (Real.rpow_pos_of_pos (hpos t).1 _)]; exact Real.rpow_le_rpow (hpos t).1.le (hle t).1 (hP_pos s).le)
        (fun y => by simpa [neg_sub] using (heq2 y).2) t₁ t₂
    have hG_symm : (∫ w, |G s (-(w + (t₁ - t₂))) - G s (-w)|) = ∫ w, |G s (w + (t₂ - t₁)) - G s w| := by
      have := integral_neg_eq_self (fun w : ℝ => |G s (w + (t₂ - t₁)) - G s w|) volume
      rw [← this]
      congr 1; ext w
      rw [show -w + (t₂ - t₁) = -(w + (t₁ - t₂)) by ring]
    rw [hG_symm] at h2
    have hMQ : M ^ Q s < Mpow := lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le hM ((hQmax (mem_univ s)).trans (le_max_right _ _))) (by dsimp only [Mpow]; linarith)
    have hMP : M ^ P s < Mpow := lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le hM ((hPmax (mem_univ s)).trans (le_max_left _ _))) (by dsimp only [Mpow]; linarith)
    have hgm1 := hGm s (t₁ - t₂) ht
    have hgm2 := hGm s (t₂ - t₁) (by rwa [abs_sub_comm])
    have hnn1 : 0 ≤ ∫ w, |G s (w + (t₁ - t₂)) - G s w| := integral_nonneg fun _ => abs_nonneg _
    have hnn2 : 0 ≤ ∫ w, |G s (w + (t₂ - t₁)) - G s w| := integral_nonneg fun _ => abs_nonneg _
    constructor
    · calc
        |x.1 t₁ - x.1 t₂| ≤ Mpow * ∫ w, |G s (w + (t₁ - t₂)) - G s w| :=
          h1.trans (mul_le_mul_of_nonneg_right hMQ.le hnn1)
        _ < Mpow * (ε / Mpow) := mul_lt_mul_of_pos_left hgm1 hMpow_pos
        _ = ε := mul_div_cancel₀ ε hMpow_pos.ne'
    · calc
        |x.2 t₁ - x.2 t₂| ≤ Mpow * ∫ w, |G s (w + (t₂ - t₁)) - G s w| :=
          h2.trans (mul_le_mul_of_nonneg_right hMP.le hnn2)
        _ < Mpow * (ε / Mpow) := mul_lt_mul_of_pos_left hgm2 hMpow_pos
        _ = ε := mul_div_cancel₀ ε hMpow_pos.ne'
  -- Step 3: Uniform weighted second moments & energy upper bound on the Morse-1 locus
  have hmoments : ∀ s x, x ∈ sol s → P s * Q s * (radial s x).second = 1 →
      (∫ t, x.1 t ^ (P s + 1)) ≤ S_max ∧
      Integrable (fun t => t ^ 2 * x.1 t ^ (P s + 1)) volume ∧
      (∫ t, t ^ 2 * x.1 t ^ (P s + 1)) ≤ S_max * M₂ ∧
      Integrable (fun y => y ^ 2 * x.2 y ^ (Q s + 1)) volume ∧
      (∫ y, y ^ 2 * x.2 y ^ (Q s + 1)) ≤ S_max * M₂_R := by
    intro s x hxs hmorse
    obtain ⟨hpos, hle, _, _, hu_en, hv_en, hSeq, hmed⟩ := (hsol_char s x).mp hxs
    set S := ∫ t, x.1 t ^ (P s + 1)
    have hS_pos : 0 < S := lt_of_lt_of_le hc₁ (henergy_low s x hxs)
    obtain ⟨hprobμ, hprobν, C, hlaw, hrepr, hCbound⟩ := hsecond_bound s x hxs
    let μ := volume.withDensity (fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (P s + 1)))
    let ν := volume.withDensity (fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (Q s + 1)))
    have hsec_le : (radial s x).second ≤ θ := by
      have hPQ_s : pq_min ≤ P s * Q s := hPQmin (mem_univ s)
      have hsec_eq : (radial s x).second = (P s * Q s)⁻¹ := by
        simpa only [mul_one] using (eq_inv_mul_iff_mul_eq₀ (mul_pos (hP_pos s) (hQ_pos s)).ne').mpr hmorse
      rw [hsec_eq]
      exact inv_anti₀ (zero_lt_one.trans hpq_min_gt) hPQ_s
    have hθ_C : ∀ g : Riesz.L2 μ, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ θ * ‖g‖ ^ 2 := fun g hg =>
      (hCbound g hg).trans (mul_le_mul_of_nonneg_right hsec_le (sq_nonneg _))
    -- Half-mass at 0 from median-zero
    have hatomμ : NullSingletonClass μ := by
      constructor; intro a
      rw [withDensity_apply _ (measurableSet_singleton a),
        Measure.restrict_eq_zero.mpr (measure_singleton a), lintegral_zero_measure]
    have hmed_μ : medianFunctional μ 0 = 0 := by
      have h1 := medianIntegral_eq_medianFunctional (hu_en.const_mul S⁻¹)
        (ae_of_all _ fun t => mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.rpow_nonneg (hpos t).1.le _)) 0
      have h2 : medianIntegral (fun t => S⁻¹ * x.1 t ^ (P s + 1)) 0 = 0 := by
        unfold medianIntegral at hmed ⊢
        have : (fun t => Real.sign (t - 0) * (S⁻¹ * x.1 t ^ (P s + 1))) =
            fun t => S⁻¹ * (Real.sign (t - 0) * x.1 t ^ (P s + 1)) := by ext t; ring
        rw [this, integral_const_mul, hmed, mul_zero]
      exact h1.symm.trans h2
    obtain ⟨hleft, hright⟩ := median_half_mass_prob μ hmed_μ
    -- Uniform lag second moment in `(μ.prod ν)` coordinates
    obtain ⟨hlag_vol_int, hlag_vol⟩ := uniform_lag_second_moment (hP_pos s) (hQ_pos s) (hPQ_gt s) hM hS_pos
      (hG_meas s) (hG_nn s) x.1.continuous.measurable x.2.continuous.measurable
      (fun t => ⟨(hpos t).1.le, (hle t).1⟩) (fun y => ⟨(hpos y).2.le, (hle y).2⟩)
      ⟨(hJ₂ s).1, rfl⟩ ⟨hu_en, rfl⟩ ⟨hv_en, hSeq.symm⟩
    have hlag_C2 : S⁻¹ * (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * G s (z.1 - z.2) * x.1 z.1 ^ P s * x.2 z.2 ^ Q s
        ∂(volume.prod volume)) ≤ C₂ := by
      refine hlag_vol.trans ?_
      have hMPQ : M ^ (P s + Q s) ≤ M ^ (p_max + q_max) :=
        Real.rpow_le_rpow_of_exponent_le hM (add_le_add (hPmax (mem_univ s)) (hQmax (mem_univ s)))
      have hJle : (∫ w, w ^ 2 * G s w) ≤ J₂' := (hJ₂ s).2.trans (le_max_left _ _)
      have hJnn : 0 ≤ ∫ w, w ^ 2 * G s w := integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hG_nn s w)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMPQ (by norm_num)) hJle hJnn (by positivity)
    -- Convert product integral from `μ.prod ν` to `volume.prod volume`
    have hprod_eq : μ.prod ν = (volume.prod volume).withDensity
        (fun z : ℝ × ℝ => ENNReal.ofReal (S⁻¹ * x.1 z.1 ^ (P s + 1)) * ENNReal.ofReal (S⁻¹ * x.2 z.2 ^ (Q s + 1))) :=
      prod_withDensity
        ((measurable_const.mul (x.1.continuous.measurable.pow_const (P s + 1))).ennreal_ofReal)
        ((measurable_const.mul (x.2.continuous.measurable.pow_const (Q s + 1))).ennreal_ofReal)
    have hdens_eq : ∀ z : ℝ × ℝ,
        (ENNReal.ofReal (S⁻¹ * x.1 z.1 ^ (P s + 1)) * ENNReal.ofReal (S⁻¹ * x.2 z.2 ^ (Q s + 1))).toReal *
          ((z.1 - z.2) ^ 2 * (S * G s (z.1 - z.2) / (x.1 z.1 * x.2 z.2))) =
        S⁻¹ * ((z.1 - z.2) ^ 2 * G s (z.1 - z.2) * x.1 z.1 ^ P s * x.2 z.2 ^ Q s) := by
      intro z
      have h1nn : 0 ≤ S⁻¹ * x.1 z.1 ^ (P s + 1) := mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.rpow_nonneg (hpos z.1).1.le _)
      have h2nn : 0 ≤ S⁻¹ * x.2 z.2 ^ (Q s + 1) := mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.rpow_nonneg (hpos z.2).2.le _)
      rw [← ENNReal.ofReal_mul h1nn, ENNReal.toReal_ofReal (mul_nonneg h1nn h2nn)]
      have hx1 : x.1 z.1 ^ (P s + 1) = x.1 z.1 ^ P s * x.1 z.1 := Real.rpow_add_one (hpos z.1).1.ne' _
      have hx2 : x.2 z.2 ^ (Q s + 1) = x.2 z.2 ^ Q s * x.2 z.2 := Real.rpow_add_one (hpos z.2).2.ne' _
      rw [hx1, hx2]
      field_simp [hS_pos.ne', (hpos z.1).1.ne', (hpos z.2).2.ne']
    have hlag_μν_int : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * (S * G s (z.1 - z.2) / (x.1 z.1 * x.2 z.2))) (μ.prod ν) := by
      rw [hprod_eq, integrable_withDensity_iff_integrable_smul₀']
      · refine (hlag_vol_int.const_mul S⁻¹).congr (ae_of_all _ fun z => ?_)
        dsimp only; rw [smul_eq_mul, hdens_eq z]; rfl
      · exact (((measurable_const.mul (x.1.continuous.measurable.pow_const (P s + 1))).ennreal_ofReal).comp measurable_fst).mul
          (((measurable_const.mul (x.2.continuous.measurable.pow_const (Q s + 1))).ennreal_ofReal).comp measurable_snd) |>.aemeasurable
      · exact ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hlag_μν_le : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 * (S * G s (z.1 - z.2) / (x.1 z.1 * x.2 z.2)) ∂(μ.prod ν)) ≤ C₂ := by
      rw [hprod_eq, integral_withDensity_eq_integral_toReal_smul]
      · have : (fun z : ℝ × ℝ =>
            (ENNReal.ofReal (S⁻¹ * x.1 z.1 ^ (P s + 1)) * ENNReal.ofReal (S⁻¹ * x.2 z.2 ^ (Q s + 1))).toReal •
              ((z.1 - z.2) ^ 2 * (S * G s (z.1 - z.2) / (x.1 z.1 * x.2 z.2)))) =
            fun z => S⁻¹ * ((z.1 - z.2) ^ 2 * G s (z.1 - z.2) * x.1 z.1 ^ P s * x.2 z.2 ^ Q s) := by
          ext z; rw [smul_eq_mul, hdens_eq z]
        rw [this, integral_const_mul]
        exact hlag_C2
      · exact (((measurable_const.mul (x.1.continuous.measurable.pow_const (P s + 1))).ennreal_ofReal).comp measurable_fst).mul
          (((measurable_const.mul (x.2.continuous.measurable.pow_const (Q s + 1))).ennreal_ofReal).comp measurable_snd)
      · exact ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hK_nn : ∀ᵐ z ∂(μ.prod ν), 0 ≤ S * G s (z.1 - z.2) / (x.1 z.1 * x.2 z.2) :=
      ae_of_all _ fun z => div_nonneg (mul_nonneg hS_pos.le (hG_nn s _)) (mul_pos (hpos z.1).1 (hpos z.2).2).le
    obtain ⟨hμ2_int, hμ2_le, hν2_int, hν2_le⟩ :=
      uniform_second_moments_of_morse hlaw hK_nn hrepr hθ_lt hC₂_nn hθ_C hleft.ge hright.ge hlag_μν_int hlag_μν_le
    have hS_le : S ≤ S_max := by
      have h1 := uniform_energy_upper_of_second_moment (hP_pos s) (zero_le_one.trans hM) hS_pos hM₂_nn
        (fun t => ⟨(hpos t).1.le, (hle t).1⟩) rfl hμ2_int hμ2_le
      refine h1.trans ?_
      have hPs_le : P s ≤ p_max := hPmax (mem_univ s)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) (by positivity)
    -- Unpack weighted second moments back to Lebesgue measure
    have hμ2_vol : Integrable (fun t => t ^ 2 * x.1 t ^ (P s + 1)) volume ∧
        (∫ t, t ^ 2 * x.1 t ^ (P s + 1)) ≤ S_max * M₂ := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀'
        (f := fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (P s + 1)))
        ((measurable_const.mul (x.1.continuous.measurable.pow_const (P s + 1))).ennreal_ofReal).aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hμ2_int
      have hcongr : (fun t => (ENNReal.ofReal (S⁻¹ * x.1 t ^ (P s + 1))).toReal • (t ^ 2)) =
          fun t => S⁻¹ * (t ^ 2 * x.1 t ^ (P s + 1)) := by
        ext t
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.rpow_nonneg (hpos t).1.le _))]
        ring
      rw [hcongr] at h1
      have hint_w : Integrable (fun t => t ^ 2 * x.1 t ^ (P s + 1)) volume := by
        simpa [← mul_assoc, mul_inv_cancel₀ hS_pos.ne'] using h1.const_mul S
      refine ⟨hint_w, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (P s + 1)))
        ((measurable_const.mul (x.1.continuous.measurable.pow_const (P s + 1))).ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hμ2_le
      rw [hcongr, integral_const_mul] at hμ2_le
      have hmul := mul_le_mul_of_nonneg_left hμ2_le hS_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right hS_le hM₂_nn)
    have hν2_vol : Integrable (fun y => y ^ 2 * x.2 y ^ (Q s + 1)) volume ∧
        (∫ y, y ^ 2 * x.2 y ^ (Q s + 1)) ≤ S_max * M₂_R := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀'
        (f := fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (Q s + 1)))
        ((measurable_const.mul (x.2.continuous.measurable.pow_const (Q s + 1))).ennreal_ofReal).aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hν2_int
      have hcongr : (fun y => (ENNReal.ofReal (S⁻¹ * x.2 y ^ (Q s + 1))).toReal • (y ^ 2)) =
          fun y => S⁻¹ * (y ^ 2 * x.2 y ^ (Q s + 1)) := by
        ext y
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.rpow_nonneg (hpos y).2.le _))]
        ring
      rw [hcongr] at h1
      have hint_w : Integrable (fun y => y ^ 2 * x.2 y ^ (Q s + 1)) volume := by
        simpa [← mul_assoc, mul_inv_cancel₀ hS_pos.ne'] using h1.const_mul S
      refine ⟨hint_w, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (Q s + 1)))
        ((measurable_const.mul (x.2.continuous.measurable.pow_const (Q s + 1))).ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hν2_le
      rw [hcongr, integral_const_mul] at hν2_le
      have hmul := mul_le_mul_of_nonneg_left hν2_le hS_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right hS_le hM₂_R_nn)
    exact ⟨hS_le, hμ2_vol.1, hμ2_vol.2, hν2_vol.1, hν2_vol.2⟩
  -- Step 4: Uniform vanishing from uniform second moments + equicontinuity
  let MorseType := {p : Global.Segment × (C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) //
    p.2 ∈ sol p.1 ∧ P p.1 * Q p.1 * (radial p.1 p.2).second = 1}
  have hvan1 := uniform_vanishing_of_moment (ι := MorseType)
    (u := fun i => i.1.2.1) (P := fun i => P i.1.1) (p_max := p_max) (M₂ := S_max * M₂)
    (hP_pos sPmax).le (mul_nonneg hS_max_nn hM₂_nn)
    (fun i => ⟨(hP_pos i.1.1).le, hPmax (mem_univ i.1.1)⟩)
    (fun i t => ((hsol_char i.1.1 i.1.2).mp i.2.1 |>.1 t).1.le)
    (fun i => let hm := hmoments i.1.1 i.1.2 i.2.1 i.2.2; ⟨hm.2.1, hm.2.2.1⟩)
    (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hequi ε hε
      exact ⟨δ / 2, half_pos hδ, fun i t s hts =>
        (h i.1.1 i.1.2 i.2.1 i.2.2 t s (hts.trans_lt (half_lt_self hδ))).1.le⟩)
  have hvan2 := uniform_vanishing_of_moment (ι := MorseType)
    (u := fun i => i.1.2.2) (P := fun i => Q i.1.1) (p_max := q_max) (M₂ := S_max * M₂_R)
    (hQ_pos sQmax).le (mul_nonneg hS_max_nn hM₂_R_nn)
    (fun i => ⟨(hQ_pos i.1.1).le, hQmax (mem_univ i.1.1)⟩)
    (fun i t => ((hsol_char i.1.1 i.1.2).mp i.2.1 |>.1 t).2.le)
    (fun i => let hm := hmoments i.1.1 i.1.2 i.2.1 i.2.2; ⟨hm.2.2.2.1, hm.2.2.2.2⟩)
    (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hequi ε hε
      exact ⟨δ / 2, half_pos hδ, fun i t s hts =>
        (h i.1.1 i.1.2 i.2.1 i.2.2 t s (hts.trans_lt (half_lt_self hδ))).2.le⟩)
  have hvanish : ∀ ε > 0, ∃ R > 0, ∀ s x, x ∈ sol s → P s * Q s * (radial s x).second = 1 →
      ∀ t : ℝ, R ≤ |t| → |x.1 t| ≤ ε ∧ |x.2 t| ≤ ε := by
    intro ε hε
    obtain ⟨R₁, hR₁, hv1⟩ := hvan1 ε hε
    obtain ⟨R₂, hR₂, hv2⟩ := hvan2 ε hε
    refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), fun s x hxs hxm t ht => ?_⟩
    have hpos := ((hsol_char s x).mp hxs).1 t
    rw [abs_of_pos hpos.1, abs_of_pos hpos.2]
    exact ⟨hv1 ⟨(s, x), hxs, hxm⟩ t ((le_max_left _ _).trans ht),
      hv2 ⟨(s, x), hxs, hxm⟩ t ((le_max_right _ _).trans ht)⟩
  -- Step 5: Sequential closedness of the Morse-1 family graph
  have hclosed : IsClosed (Secant.familyGraph (fun s => {x ∈ sol s | P s * Q s * (radial s x).second = 1})) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq_mem hseq_lim
    let sn : ℕ → Global.Segment := fun k => (seq k).1
    let xn : ℕ → C₀(ℝ, ℝ) × C₀(ℝ, ℝ) := fun k => (seq k).2
    have hsn_lim : Tendsto sn atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hseq_lim
    have hxn_lim : Tendsto xn atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hseq_lim
    have hP_lim : Tendsto (fun k => P (sn k)) atTop (𝓝 (P p.1)) := (hP_cont.tendsto p.1).comp hsn_lim
    have hQ_lim : Tendsto (fun k => Q (sn k)) atTop (𝓝 (Q p.1)) := (hQ_cont.tendsto p.1).comp hsn_lim
    have hG_lim : Tendsto (fun k => ∫ w, |G (sn k) w - G p.1 w|) atTop (𝓝 0) :=
      (hG_cont p.1).comp hsn_lim
    have hu_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, |(xn k).1 t - p.2.1 t| < ε := by
      intro ε hε
      have h1 : Tendsto (fun k => (xn k).1) atTop (𝓝 p.2.1) := (continuous_fst.tendsto p.2).comp hxn_lim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 ε hε
      refine ⟨N, fun k hk t => ?_⟩
      have hd : dist ((xn k).1 t) (p.2.1 t) ≤ dist (xn k).1 p.2.1 := by
        rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := (xn k).1.toBCF) (g := p.2.1.toBCF) t
      rw [Real.dist_eq] at hd
      exact hd.trans_lt (hN k hk)
    have hv_unif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ s, |(xn k).2 s - p.2.2 s| < ε := by
      intro ε hε
      have h1 : Tendsto (fun k => (xn k).2) atTop (𝓝 p.2.2) := (continuous_snd.tendsto p.2).comp hxn_lim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 ε hε
      refine ⟨N, fun k hk s => ?_⟩
      have hd : dist ((xn k).2 s) (p.2.2 s) ≤ dist (xn k).2 p.2.2 := by
        rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := (xn k).2.toBCF) (g := p.2.2.toBCF) s
      rw [Real.dist_eq] at hd
      exact hd.trans_lt (hN k hk)
    have hp_b : ∀ t, (0 ≤ p.2.1 t ∧ p.2.1 t ≤ M) ∧ (0 ≤ p.2.2 t ∧ p.2.2 t ≤ M) := fun t => by
      have ht1 : Tendsto (fun k => (xn k).1 t) atTop (𝓝 (p.2.1 t)) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hu_unif ε hε
        exact ⟨N, fun k hk => by simpa only [Real.dist_eq] using hN k hk t⟩
      have ht2 : Tendsto (fun k => (xn k).2 t) atTop (𝓝 (p.2.2 t)) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hv_unif ε hε
        exact ⟨N, fun k hk => by simpa only [Real.dist_eq] using hN k hk t⟩
      refine ⟨⟨ge_of_tendsto ht1 (Eventually.of_forall fun k => (((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le),
        le_of_tendsto ht1 (Eventually.of_forall fun k => (((hsol_char _ _).mp (hseq_mem k).1).2.1 t).1)⟩,
        ⟨ge_of_tendsto ht2 (Eventually.of_forall fun k => (((hsol_char _ _).mp (hseq_mem k).1).1 t).2.le),
        le_of_tendsto ht2 (Eventually.of_forall fun k => (((hsol_char _ _).mp (hseq_mem k).1).2.1 t).2)⟩⟩
    -- Uniform power convergence for `u_k^{P_k}`, `v_k^{Q_k}`, `u_k^{P_k+1}`, `v_k^{Q_k+1}`
    have huP_unif := tendsto_rpow_uniform (zero_le_one.trans hM) hp_min_pos
      (fun k t => ⟨(((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le, (((hsol_char _ _).mp (hseq_mem k).1).2.1 t).1⟩)
      (fun t => (hp_b t).1) (fun k => ⟨hPmin (mem_univ _), hPmax (mem_univ _)⟩)
      ⟨hPmin (mem_univ _), hPmax (mem_univ _)⟩ hu_unif hP_lim
    have hvQ_unif := tendsto_rpow_uniform (zero_le_one.trans hM) hq_min_pos
      (fun k y => ⟨(((hsol_char _ _).mp (hseq_mem k).1).1 y).2.le, (((hsol_char _ _).mp (hseq_mem k).1).2.1 y).2⟩)
      (fun y => (hp_b y).2) (fun k => ⟨hQmin (mem_univ _), hQmax (mem_univ _)⟩)
      ⟨hQmin (mem_univ _), hQmax (mem_univ _)⟩ hv_unif hQ_lim
    have huP1_unif := tendsto_rpow_uniform (P := fun k => P (sn k) + 1) (P₀ := P p.1 + 1)
      (p_min := p_min + 1) (p_max := p_max + 1) (zero_le_one.trans hM) (by positivity)
      (fun k t => ⟨(((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le, (((hsol_char _ _).mp (hseq_mem k).1).2.1 t).1⟩)
      (fun t => (hp_b t).1)
      (fun k => ⟨add_le_add (show p_min ≤ P (sn k) from hPmin (mem_univ (sn k))) le_rfl,
        add_le_add (show P (sn k) ≤ p_max from hPmax (mem_univ (sn k))) le_rfl⟩)
      ⟨add_le_add (show p_min ≤ P p.1 from hPmin (mem_univ p.1)) le_rfl,
        add_le_add (show P p.1 ≤ p_max from hPmax (mem_univ p.1)) le_rfl⟩
      hu_unif (hP_lim.add tendsto_const_nhds)
    have hvQ1_unif := tendsto_rpow_uniform (P := fun k => Q (sn k) + 1) (P₀ := Q p.1 + 1)
      (p_min := q_min + 1) (p_max := q_max + 1) (zero_le_one.trans hM) (by positivity)
      (fun k y => ⟨(((hsol_char _ _).mp (hseq_mem k).1).1 y).2.le, (((hsol_char _ _).mp (hseq_mem k).1).2.1 y).2⟩)
      (fun y => (hp_b y).2)
      (fun k => ⟨add_le_add (show q_min ≤ Q (sn k) from hQmin (mem_univ (sn k))) le_rfl,
        add_le_add (show Q (sn k) ≤ q_max from hQmax (mem_univ (sn k))) le_rfl⟩)
      ⟨add_le_add (show q_min ≤ Q p.1 from hQmin (mem_univ p.1)) le_rfl,
        add_le_add (show Q p.1 ≤ q_max from hQmax (mem_univ p.1)) le_rfl⟩
      hv_unif (hQ_lim.add tendsto_const_nhds)
    -- Pass integral equations to the limit
    have heq1_lim : ∀ t, Integrable (fun y => G p.1 (t - y) * p.2.2 y ^ Q p.1) volume ∧
        p.2.1 t = ∫ y, G p.1 (t - y) * p.2.2 y ^ Q p.1 := fun t => by
      have hint0 : Integrable (fun y => G p.1 (t - y) * p.2.2 y ^ Q p.1) volume := by
        refine ((hG_int p.1).comp_sub_left t).norm.const_mul (M ^ q_max) |>.mono'
          (((hG_int p.1).comp_sub_left t).aestronglyMeasurable.mul
            (p.2.2.continuous.measurable.pow_const (Q p.1)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (M ^ q_max),
          abs_of_nonneg (Real.rpow_nonneg (hp_b y).2.1 _)]
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (hp_b y).2.1 (hp_b y).2.2 (hQ_pos p.1).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hQmax (mem_univ p.1)))) (abs_nonneg _)
      have hconv := limit_preserves_convolution (v := fun k y => (xn k).2 y) (v₀ := fun y => p.2.2 y)
        (Real.rpow_nonneg (zero_le_one.trans hM) q_max)
        (fun k => hG_int (sn k)) (hG_int p.1) hG_lim
        (fun k => (xn k).2.continuous.measurable) p.2.2.continuous.measurable
        (fun k y => by
          rw [abs_of_nonneg (Real.rpow_nonneg ((((hsol_char _ _).mp (hseq_mem k).1).1 y).2.le) _)]
          exact (Real.rpow_le_rpow ((((hsol_char _ _).mp (hseq_mem k).1).1 y).2.le)
            ((((hsol_char _ _).mp (hseq_mem k).1).2.1 y).2) (hQ_pos _).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hQmax (mem_univ _))))
        (fun y => by
          rw [abs_of_nonneg (Real.rpow_nonneg (hp_b y).2.1 _)]
          exact (Real.rpow_le_rpow (hp_b y).2.1 (hp_b y).2.2 (hQ_pos _).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hQmax (mem_univ _))))
        hvQ_unif t
      have hLHS : Tendsto (fun k => (xn k).1 t) atTop (𝓝 (p.2.1 t)) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hu_unif ε hε
        exact ⟨N, fun k hk => by simpa only [Real.dist_eq] using hN k hk t⟩
      have hEq_k : (fun k => (xn k).1 t) = fun k => ∫ y, G (sn k) (t - y) * (xn k).2 y ^ Q (sn k) :=
        funext fun k => (((hsol_char _ _).mp (hseq_mem k).1).2.2.1 t).2
      rw [hEq_k] at hLHS
      exact ⟨hint0, tendsto_nhds_unique hLHS hconv⟩
    have heq2_lim : ∀ y, Integrable (fun t => G p.1 (t - y) * p.2.1 t ^ P p.1) volume ∧
        p.2.2 y = ∫ t, G p.1 (t - y) * p.2.1 t ^ P p.1 := fun y => by
      have hint0 : Integrable (fun t => G p.1 (t - y) * p.2.1 t ^ P p.1) volume := by
        refine ((hG_int p.1).comp_sub_right y).norm.const_mul (M ^ p_max) |>.mono'
          (((hG_int p.1).comp_sub_right y).aestronglyMeasurable.mul
            (p.2.1.continuous.measurable.pow_const (P p.1)).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (M ^ p_max),
          abs_of_nonneg (Real.rpow_nonneg (hp_b t).1.1 _)]
        exact mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (hp_b t).1.1 (hp_b t).1.2 (hP_pos p.1).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hPmax (mem_univ p.1)))) (abs_nonneg _)
      have hG_lim_neg : Tendsto (fun k => ∫ w, |G (sn k) (-w) - G p.1 (-w)|) atTop (𝓝 0) := by
        have heq : (fun k => ∫ w, |G (sn k) (-w) - G p.1 (-w)|) = fun k => ∫ w, |G (sn k) w - G p.1 w| :=
          funext fun k => integral_neg_eq_self (fun w => |G (sn k) w - G p.1 w|) volume
        rwa [heq]
      have hconv := limit_preserves_convolution (G := fun k w => G (sn k) (-w)) (G₀ := fun w => G p.1 (-w))
        (v := fun k t => (xn k).1 t) (v₀ := fun t => p.2.1 t)
        (Real.rpow_nonneg (zero_le_one.trans hM) p_max)
        (fun k => (hG_int (sn k)).comp_neg) (hG_int p.1).comp_neg hG_lim_neg
        (fun k => (xn k).1.continuous.measurable) p.2.1.continuous.measurable
        (fun k t => by
          rw [abs_of_nonneg (Real.rpow_nonneg ((((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le) _)]
          exact (Real.rpow_le_rpow ((((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le)
            ((((hsol_char _ _).mp (hseq_mem k).1).2.1 t).1) (hP_pos _).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hPmax (mem_univ _))))
        (fun t => by
          rw [abs_of_nonneg (Real.rpow_nonneg (hp_b t).1.1 _)]
          exact (Real.rpow_le_rpow (hp_b t).1.1 (hp_b t).1.2 (hP_pos _).le).trans
            (Real.rpow_le_rpow_of_exponent_le hM (hPmax (mem_univ _))))
        huP_unif y
      simp only [neg_sub] at hconv
      have hLHS : Tendsto (fun k => (xn k).2 y) atTop (𝓝 (p.2.2 y)) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hv_unif ε hε
        exact ⟨N, fun k hk => by simpa only [Real.dist_eq] using hN k hk y⟩
      have hEq_k : (fun k => (xn k).2 y) = fun k => ∫ t, G (sn k) (t - y) * (xn k).1 t ^ P (sn k) :=
        funext fun k => (((hsol_char _ _).mp (hseq_mem k).1).2.2.2.1 y).2
      rw [hEq_k] at hLHS
      exact ⟨hint0, tendsto_nhds_unique hLHS hconv⟩
    -- Pass energies and median to the limit
    obtain ⟨hu0_en_int, hu0_en_lim, hmed_lim⟩ := limit_preserves_energy_and_median
      (w := fun k t => (xn k).1 t ^ (P (sn k) + 1)) (w₀ := fun t => p.2.1 t ^ (P p.1 + 1))
      (mul_nonneg hS_max_nn hM₂_nn)
      (fun k => (xn k).1.continuous.measurable.pow_const (P (sn k) + 1))
      (p.2.1.continuous.measurable.pow_const (P p.1 + 1))
      (fun k t => Real.rpow_nonneg ((((hsol_char _ _).mp (hseq_mem k).1).1 t).1.le) _)
      (fun t => Real.rpow_nonneg (hp_b t).1.1 _)
      (fun k => ((hsol_char _ _).mp (hseq_mem k).1).2.2.2.2.1)
      (fun k => let hm := hmoments (sn k) (xn k) (hseq_mem k).1 (hseq_mem k).2; ⟨hm.2.1, hm.2.2.1⟩)
      huP1_unif
    obtain ⟨hv0_en_int, hv0_en_lim, _⟩ := limit_preserves_energy_and_median
      (w := fun k y => (xn k).2 y ^ (Q (sn k) + 1)) (w₀ := fun y => p.2.2 y ^ (Q p.1 + 1))
      (mul_nonneg hS_max_nn hM₂_R_nn)
      (fun k => (xn k).2.continuous.measurable.pow_const (Q (sn k) + 1))
      (p.2.2.continuous.measurable.pow_const (Q p.1 + 1))
      (fun k y => Real.rpow_nonneg ((((hsol_char _ _).mp (hseq_mem k).1).1 y).2.le) _)
      (fun y => Real.rpow_nonneg (hp_b y).2.1 _)
      (fun k => ((hsol_char _ _).mp (hseq_mem k).1).2.2.2.2.2.1)
      (fun k => let hm := hmoments (sn k) (xn k) (hseq_mem k).1 (hseq_mem k).2; ⟨hm.2.2.2.1, hm.2.2.2.2⟩)
      hvQ1_unif
    have hS0_ge : c₁ ≤ ∫ t, p.2.1 t ^ (P p.1 + 1) :=
      ge_of_tendsto hu0_en_lim (Eventually.of_forall fun k => henergy_low (sn k) (xn k) (hseq_mem k).1)
    have hS0_eq : (∫ t, p.2.1 t ^ (P p.1 + 1)) = ∫ y, p.2.2 y ^ (Q p.1 + 1) := by
      have heq_k : (fun k => ∫ t, (xn k).1 t ^ (P (sn k) + 1)) =
          fun k => ∫ y, (xn k).2 y ^ (Q (sn k) + 1) :=
        funext fun k => ((hsol_char _ _).mp (hseq_mem k).1).2.2.2.2.2.2.1
      rw [heq_k] at hu0_en_lim
      exact tendsto_nhds_unique hu0_en_lim hv0_en_lim
    have hmed0 : medianIntegral (fun t => p.2.1 t ^ (P p.1 + 1)) 0 = 0 := by
      have hz_k : (fun k => medianIntegral (fun t => (xn k).1 t ^ (P (sn k) + 1)) 0) = fun _ => 0 :=
        funext fun k => ((hsol_char _ _).mp (hseq_mem k).1).2.2.2.2.2.2.2
      rw [hz_k] at hmed_lim
      exact tendsto_nhds_unique hmed_lim tendsto_const_nhds
    obtain ⟨hpos1, hpos2⟩ := limit_strictly_positive (hP_pos p.1) (hQ_pos p.1)
      p.2.1.continuous p.2.2.continuous (fun t => (hp_b t).1.1) (fun y => (hp_b y).2.1)
      (hG_pos p.1) (lt_of_lt_of_le hc₁ hS0_ge) heq1_lim heq2_lim
    have hp_sol : p.2 ∈ sol p.1 := (hsol_char p.1 p.2).mpr
      ⟨fun t => ⟨hpos1 t, hpos2 t⟩, fun t => ⟨(hp_b t).1.2, (hp_b t).2.2⟩,
        heq1_lim, heq2_lim, hu0_en_int, hv0_en_int, hS0_eq, hmed0⟩
    -- Pass `P s * Q s * (radial s x).second = 1` to the limit
    have hsec_lim := hsec_cont sn xn p.1 p.2 (fun k => (hseq_mem k).1) hp_sol hsn_lim hxn_lim
    have hprod_lim : Tendsto (fun k => P (sn k) * Q (sn k) * (radial (sn k) (xn k)).second)
        atTop (𝓝 (P p.1 * Q p.1 * (radial p.1 p.2).second)) :=
      (hP_lim.mul hQ_lim).mul hsec_lim
    have h1_k : (fun k => P (sn k) * Q (sn k) * (radial (sn k) (xn k)).second) = fun _ => 1 :=
      funext fun k => (hseq_mem k).2
    rw [h1_k] at hprod_lim
    exact ⟨hp_sol, tendsto_nhds_unique hprod_lim tendsto_const_nhds⟩
  exact isCompact_morse_familyGraph sol (fun s => P s * Q s) radial ⟨M, hsup⟩ hequi hvanish hclosed

end Compactness

end HlsLean.MorseCompactness

