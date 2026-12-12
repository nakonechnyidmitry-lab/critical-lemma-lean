/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- SPDX-License-Identifier: Apache-2.0
Adapted from PaperLib for Lean 4.34.0-rc2. Changed imports and namespaces.
Replaced the Lp norm bridge. See NOTICE for the source revision.
-/
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Tactic
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Scout4.Clarkson
open ENNReal

section ReverseMinkowski

private lemma lintegral_rpow_le_lintegral_mul_rpow_sub_one {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hH_top : (∫⁻ a, (f a + g a) ^ s ∂μ) ≠ ⊤) :
    (∫⁻ a, f a ^ s ∂μ) ^ (1 / s) ≤
      (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) *
        (∫⁻ a, (f a + g a) ^ s ∂μ) ^ ((1 - s) / s) := by
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  have hpq : (1 / s).HolderConjugate (1 / (1 - s)) :=
    Real.holderConjugate_one_div hs0 hs1' (add_sub_cancel s 1)
  have hae_top : ∀ᵐ a ∂μ, (f a + g a) ^ s < ⊤ :=
    ae_lt_top' ((hf.add hg).pow_const s) hH_top
  set F : α → ℝ≥0∞ := fun a ↦ (f a * (f a + g a) ^ (s - 1)) ^ s
  set G : α → ℝ≥0∞ := fun a ↦ ((f a + g a) ^ s) ^ (1 - s)
  have hF_meas : AEMeasurable F μ :=
    (hf.mul ((hf.add hg).pow_const (s - 1))).pow_const s
  have hG_meas : AEMeasurable G μ :=
    ((hf.add hg).pow_const s).pow_const (1 - s)
  have hFG : ∀ᵐ a ∂μ, f a ^ s ≤ (F * G) a := by
    filter_upwards [hae_top] with a ha
    by_cases h0 : f a + g a = 0
    · have hf0 : f a = 0 := (add_eq_zero.mp h0).1
      simp [hf0, hs0]
    · have htop : f a + g a ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos hs0] at ha
        exact lt_irrefl ⊤ ha
      have hexp : (s - 1) * s + s * (1 - s) = 0 := by ring
      refine le_of_eq ?_
      dsimp only [F, G, Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_assoc, ← ENNReal.rpow_add _ _ h0 htop, hexp, ENNReal.rpow_zero, mul_one]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas hG_meas
  have hF_int : (∫⁻ a, F a ^ (1 / s) ∂μ) = ∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ := by
    refine lintegral_congr fun a ↦ ?_
    dsimp only [F]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  have hG_int : (∫⁻ a, G a ^ (1 / (1 - s)) ∂μ) = ∫⁻ a, (f a + g a) ^ s ∂μ := by
    refine lintegral_congr fun a ↦ ?_
    dsimp only [G]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs1'.ne', ENNReal.rpow_one]
  have hmain : ∫⁻ a, f a ^ s ∂μ ≤
      (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) ^ s *
        (∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 - s) := by
    calc ∫⁻ a, f a ^ s ∂μ
        ≤ ∫⁻ a, (F * G) a ∂μ := lintegral_mono_ae hFG
      _ ≤ (∫⁻ a, F a ^ (1 / s) ∂μ) ^ (1 / (1 / s)) *
            (∫⁻ a, G a ^ (1 / (1 - s)) ∂μ) ^ (1 / (1 / (1 - s))) := hholder
      _ = (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) ^ s *
            (∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 - s) := by
          rw [hF_int, hG_int, one_div_one_div, one_div_one_div]
  calc (∫⁻ a, f a ^ s ∂μ) ^ (1 / s)
      ≤ ((∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) ^ s *
          (∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 - s)) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hmain (one_div_nonneg.2 hs0.le)
    _ = ((∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) ^ s) ^ (1 / s) *
          ((∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 - s)) ^ (1 / s) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le)
    _ = (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) *
          (∫⁻ a, (f a + g a) ^ s ∂μ) ^ ((1 - s) / s) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul, mul_one_div]

/-- **Reverse Minkowski's inequality in `ℝ≥0∞`.** For `0 < s ≤ 1` and `μ`-almost everywhere
measurable functions `f, g : α → ℝ≥0∞`,
`(∫⁻ a, f a ^ s ∂μ) ^ (1 / s) + (∫⁻ a, g a ^ s ∂μ) ^ (1 / s) ≤`
`(∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 / s)`. -/
theorem lintegral_rpow_add_ge_add_lintegral_rpow {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a ^ s ∂μ) ^ (1 / s) + (∫⁻ a, g a ^ s ∂μ) ^ (1 / s) ≤
      (∫⁻ a, (f a + g a) ^ s ∂μ) ^ (1 / s) := by
  have h1s_pos : 0 < 1 / s := one_div_pos.2 hs0
  rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
  · simp only [one_div_one, ENNReal.rpow_one]
    exact (lintegral_add_left' hf g).ge
  set H : ℝ≥0∞ := ∫⁻ a, (f a + g a) ^ s ∂μ
  by_cases hH_top : H = ⊤
  · simp only [H, hH_top, ENNReal.top_rpow_of_pos h1s_pos, le_top]
  by_cases hH_zero : H = 0
  · have hae_zero : ∀ᵐ a ∂μ, (f a + g a) ^ s = 0 :=
      (lintegral_eq_zero_iff' ((hf.add hg).pow_const s)).mp hH_zero
    have hf_zero : ∫⁻ a, f a ^ s ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (hf.pow_const s)]
      filter_upwards [hae_zero] with a ha
      have hfg0 : f a + g a = 0 :=
        ((ENNReal.rpow_eq_zero_iff.mp ha).resolve_right fun h ↦ not_lt.2 hs0.le h.2).1
      simp [(add_eq_zero.mp hfg0).1, hs0]
    have hg_zero : ∫⁻ a, g a ^ s ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (hg.pow_const s)]
      filter_upwards [hae_zero] with a ha
      have hfg0 : f a + g a = 0 :=
        ((ENNReal.rpow_eq_zero_iff.mp ha).resolve_right fun h ↦ not_lt.2 hs0.le h.2).1
      simp [(add_eq_zero.mp hfg0).2, hs0]
    simp only [H, hH_zero, hf_zero, hg_zero, ENNReal.zero_rpow_of_pos h1s_pos, add_zero, le_rfl]
  have h1 := lintegral_rpow_le_lintegral_mul_rpow_sub_one hs0 hs1_lt hf hg hH_top
  have h2_raw := lintegral_rpow_le_lintegral_mul_rpow_sub_one hs0 hs1_lt hg hf
    (by simpa only [add_comm] using hH_top)
  have h2 : (∫⁻ a, g a ^ s ∂μ) ^ (1 / s) ≤
      (∫⁻ a, g a * (f a + g a) ^ (s - 1) ∂μ) * H ^ ((1 - s) / s) := by
    simpa only [add_comm (g _), H] using h2_raw
  have hsum_int :
      (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) +
        (∫⁻ a, g a * (f a + g a) ^ (s - 1) ∂μ) = H := by
    have hmeas : AEMeasurable (fun a ↦ (f a + g a) ^ (s - 1)) μ :=
      (hf.add hg).pow_const (s - 1)
    rw [← lintegral_add_left' (hf.fun_mul hmeas)]
    refine lintegral_congr_ae ?_
    have hae_top : ∀ᵐ a ∂μ, (f a + g a) ^ s < ⊤ :=
      ae_lt_top' ((hf.add hg).pow_const s) hH_top
    filter_upwards [hae_top] with a ha
    rw [← add_mul]
    by_cases h0 : f a + g a = 0
    · simp [h0, hs0]
    · have htop : f a + g a ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos hs0] at ha
        exact lt_irrefl ⊤ ha
      nth_rw 1 [← ENNReal.rpow_one (f a + g a)]
      rw [← ENNReal.rpow_add _ _ h0 htop, add_sub_cancel]
  calc (∫⁻ a, f a ^ s ∂μ) ^ (1 / s) + (∫⁻ a, g a ^ s ∂μ) ^ (1 / s)
      ≤ (∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) * H ^ ((1 - s) / s) +
          (∫⁻ a, g a * (f a + g a) ^ (s - 1) ∂μ) * H ^ ((1 - s) / s) := add_le_add h1 h2
    _ = ((∫⁻ a, f a * (f a + g a) ^ (s - 1) ∂μ) +
          (∫⁻ a, g a * (f a + g a) ^ (s - 1) ∂μ)) * H ^ ((1 - s) / s) := (add_mul _ _ _).symm
    _ = H * H ^ ((1 - s) / s) := by rw [hsum_int]
    _ = H ^ (1 / s) := by
        nth_rw 1 [← ENNReal.rpow_one H]
        rw [← ENNReal.rpow_add _ _ hH_zero hH_top]
        congr 1
        field_simp [hs0.ne']
        ring

end ReverseMinkowski

end Scout4.Clarkson

namespace Scout4.Clarkson
open MeasureTheory.Lp

section ScalarPointwise

private lemma scalar_clarkson_Icc {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 + t) ^ p + (1 - t) ^ p ≤ 2 * (1 + t ^ q) ^ (p - 1) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp0 : p ≠ 0 := hp_pos.ne'
  have hq0 : q ≠ 0 := hq_pos.ne'
  have hq_gt_one : 1 < q := hpq.symm.lt
  have hq_le_two : q ≤ 2 := by
    have hinv : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp
    have hqinv : (2 : ℝ)⁻¹ ≤ q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact inv_le_inv₀ zero_lt_two hq_pos |>.mp hqinv
  rcases eq_or_lt_of_le hp with rfl | hp_gt_two
  · have hq2 : q = 2 := by
      have h := hpq.conjugate_eq
      norm_num at h
      exact h
    subst hq2
    norm_num
    ring_nf
    exact le_rfl
  have hp1_gt_one : 1 < p - 1 := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq_gt_one
  have h2q_pos : 0 < 2 - q := by
    rcases eq_or_lt_of_le hq_le_two with rfl | hq_lt_two
    · have hp2 : p = 2 := by
        have h := hpq.symm.conjugate_eq
        norm_num at h
        exact h
      linarith
    · exact sub_pos.2 hq_lt_two
  have hpq_sub : (p - 1) * (q - 1) = 1 := by
    linarith [hpq.mul_eq_add]
  have hpq_mul : (p - 1) * q = p := hpq.sub_one_mul_conj
  set φ : ℝ → ℝ := fun u ↦ ((1 + u) ^ p + (1 - u) ^ p) / (1 + u ^ q) ^ (p - 1)
  have hφ0 : φ 0 = 2 := by
    dsimp only [φ]
    rw [add_zero, sub_zero, Real.zero_rpow hq0, add_zero, Real.one_rpow, Real.one_rpow,
      one_add_one_eq_two, div_one]
  have hφ1 : φ 1 = 2 := by
    dsimp only [φ]
    rw [sub_self, Real.zero_rpow hp0, add_zero, Real.one_rpow, one_add_one_eq_two]
    nth_rw 1 [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two _).ne']
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
    · exact ((continuous_const.add continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hp_pos.le).add
        ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hp_pos.le)
    · exact ((continuous_const.add (continuous_id.rpow_const
          fun _ ↦ Or.inr hq_pos.le)).continuousOn.rpow_const
        fun u hu ↦ Or.inl (by dsimp; linarith [Real.rpow_nonneg hu.1 q]))
    · have h1 : 0 < 1 + u ^ q := by linarith [Real.rpow_nonneg hu.1 q]
      exact (Real.rpow_pos_of_pos h1 _).ne'
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hφ_cont
  suffices hφt₀ : φ t₀ ≤ 2 by
    have hle : φ t ≤ 2 := (ht₀_max ht).trans hφt₀
    have hden_pos : 0 < (1 + t ^ q) ^ (p - 1) := by
      have h1 : 0 < 1 + t ^ q := by linarith [Real.rpow_nonneg ht.1 q]
      exact Real.rpow_pos_of_pos h1 _
    exact (div_le_iff₀ hden_pos).mp hle
  rcases eq_or_lt_of_le ht₀_mem.1 with rfl | ht₀_pos
  · exact hφ0.le
  rcases eq_or_lt_of_le ht₀_mem.2 with rfl | ht₀_lt_one
  · exact hφ1.le
  have h1t₀ : 0 < 1 + t₀ := by linarith
  have h2t₀ : 0 < 1 - t₀ := by linarith
  have ht₀q : 0 < t₀ ^ q := Real.rpow_pos_of_pos ht₀_pos q
  have hden_base : 0 < 1 + t₀ ^ q := by linarith
  have hden_pos : 0 < (1 + t₀ ^ q) ^ (p - 1) := Real.rpow_pos_of_pos hden_base _
  have hd_num : HasDerivAt (fun u ↦ (1 + u) ^ p + (1 - u) ^ p)
      (1 * p * (1 + t₀) ^ (p - 1) + (-1) * p * (1 - t₀) ^ (p - 1)) t₀ := by
    refine (((hasDerivAt_id t₀).const_add 1).rpow_const (Or.inl h1t₀.ne')).add ?_
    simpa [sub_eq_add_neg] using
      (((hasDerivAt_id t₀).neg.const_add 1).rpow_const (Or.inl h2t₀.ne'))
  have hd_den : HasDerivAt (fun u ↦ (1 + u ^ q) ^ (p - 1))
      ((1 * q * t₀ ^ (q - 1)) * (p - 1) * (1 + t₀ ^ q) ^ (p - 1 - 1)) t₀ :=
    (((hasDerivAt_id t₀).rpow_const (Or.inl ht₀_pos.ne')).const_add 1).rpow_const
      (Or.inl hden_base.ne')
  have hd_φ := hd_num.div hd_den hden_pos.ne'
  have hderiv_zero := (ht₀_max.isLocalMax (Icc_mem_nhds ht₀_pos ht₀_lt_one)).hasDerivAt_eq_zero hd_φ
  have hnum_zero :
      (1 * p * (1 + t₀) ^ (p - 1) + (-1) * p * (1 - t₀) ^ (p - 1)) * (1 + t₀ ^ q) ^ (p - 1) -
        ((1 + t₀) ^ p + (1 - t₀) ^ p) *
          ((1 * q * t₀ ^ (q - 1)) * (p - 1) * (1 + t₀ ^ q) ^ (p - 1 - 1)) = 0 :=
    (div_eq_zero_iff.mp hderiv_zero).resolve_right (sq_pos_of_pos hden_pos).ne'
  have hden_split : (1 + t₀ ^ q) ^ (p - 1) = (1 + t₀ ^ q) ^ (p - 2) * (1 + t₀ ^ q) := by
    have h := Real.rpow_add_one hden_base.ne' (p - 2)
    ring_nf at h ⊢
    exact h
  have h1p_split : (1 + t₀) ^ p = (1 + t₀) ^ (p - 1) * (1 + t₀) := by
    simpa using Real.rpow_add_one h1t₀.ne' (p - 1)
  have h2p_split : (1 - t₀) ^ p = (1 - t₀) ^ (p - 1) * (1 - t₀) := by
    simpa using Real.rpow_add_one h2t₀.ne' (p - 1)
  have htq_split : t₀ ^ q = t₀ ^ (q - 1) * t₀ := by
    simpa using Real.rpow_add_one ht₀_pos.ne' (q - 1)
  have hfac_pos : 0 < p * (1 + t₀ ^ q) ^ (p - 2) :=
    mul_pos hp_pos (Real.rpow_pos_of_pos hden_base _)
  have hcrit_alg :
      (p * (1 + t₀ ^ q) ^ (p - 2)) *
        ((1 + t₀) ^ (p - 1) * (1 - t₀ ^ (q - 1)) -
          (1 - t₀) ^ (p - 1) * (1 + t₀ ^ (q - 1))) = 0 := by
    have hsub_eq : p - 1 - 1 = p - 2 := by ring
    rw [hsub_eq, hden_split, h1p_split, h2p_split, htq_split] at hnum_zero
    rw [htq_split]
    linear_combination hnum_zero +
      ((1 + t₀) ^ (p - 1) * (1 + t₀) + (1 - t₀) ^ (p - 1) * (1 - t₀)) *
        t₀ ^ (q - 1) * (1 + t₀ ^ (q - 1) * t₀) ^ (p - 2) * hpq_mul
  have hcrit :
      (1 + t₀) ^ (p - 1) * (1 - t₀ ^ (q - 1)) =
        (1 - t₀) ^ (p - 1) * (1 + t₀ ^ (q - 1)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcrit_alg).resolve_left hfac_pos.ne')
  set x : ℝ := (1 + t₀) ^ (p - 1)
  set y : ℝ := (1 - t₀) ^ (p - 1)
  set u : ℝ := t₀ ^ (q - 1)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos h1t₀ _
  have hy_pos : 0 < y := Real.rpow_pos_of_pos h2t₀ _
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  have hxu : u * (x + y) = x - y := by
    dsimp only [x, y, u] at hcrit ⊢
    linarith
  have hxq1 : x ^ (q - 1) = 1 + t₀ := by
    dsimp only [x]
    rw [← Real.rpow_mul h1t₀.le, hpq_sub, Real.rpow_one]
  have hyq1 : y ^ (q - 1) = 1 - t₀ := by
    dsimp only [y]
    rw [← Real.rpow_mul h2t₀.le, hpq_sub, Real.rpow_one]
  have hxq : x ^ q = (1 + t₀) ^ p := by
    dsimp only [x]
    rw [← Real.rpow_mul h1t₀.le, hpq_mul]
  have hyq : y ^ q = (1 - t₀) ^ p := by
    dsimp only [y]
    rw [← Real.rpow_mul h2t₀.le, hpq_mul]
  have hsum_q1 : x ^ (q - 1) + y ^ (q - 1) = 2 := by
    rw [hxq1, hyq1]
    ring
  have hden_rel : (1 + t₀ ^ q) * (x + y) = x ^ q + y ^ q := by
    calc (1 + t₀ ^ q) * (x + y)
        = (1 + t₀ * u) * (x + y) := by rw [htq_split, mul_comm (t₀ ^ (q - 1))]
      _ = (x + y) + t₀ * (u * (x + y)) := by ring
      _ = (x + y) + t₀ * (x - y) := by rw [hxu]
      _ = (1 + t₀) * x + (1 - t₀) * y := by ring
      _ = (1 + t₀) ^ p + (1 - t₀) ^ p := by
          rw [h1p_split, h2p_split]
          dsimp only [x, y]
          ring
      _ = x ^ q + y ^ q := by rw [hxq, hyq]
  set S : ℝ := x ^ q + y ^ q
  have hS_pos : 0 < S := add_pos (Real.rpow_pos_of_pos hx_pos q) (Real.rpow_pos_of_pos hy_pos q)
  have hw_sum : (q - 1) + (2 - q) = 1 := by ring
  have hyoung (z : ℝ) (hz : 0 < z) :
      z / (2 ^ (q - 1) * S ^ (2 - q)) ≤
        (q - 1) * (z ^ (q - 1) / 2) + (2 - q) * (z ^ q / S) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := z ^ (q - 1) / 2)
      (p₂ := z ^ q / S) hq1_pos.le h2q_pos.le
      (div_nonneg (Real.rpow_nonneg hz.le (q - 1)) zero_le_two)
      (div_nonneg (Real.rpow_nonneg hz.le q) hS_pos.le) hw_sum
    have hexp_z : (q - 1) * (q - 1) + q * (2 - q) = 1 := by ring
    have hlhs : (z ^ (q - 1) / 2) ^ (q - 1) * (z ^ q / S) ^ (2 - q) =
        z / (2 ^ (q - 1) * S ^ (2 - q)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hz.le _) zero_le_two,
        Real.div_rpow (Real.rpow_nonneg hz.le _) hS_pos.le,
        ← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le, div_mul_div_comm,
        ← Real.rpow_add hz, hexp_z, Real.rpow_one]
    exact hlhs ▸ hgm
  have hxy_le : x + y ≤ 2 ^ (q - 1) * S ^ (2 - q) := by
    have hsum_young := add_le_add (hyoung x hx_pos) (hyoung y hy_pos)
    have hrhs :
        ((q - 1) * (x ^ (q - 1) / 2) + (2 - q) * (x ^ q / S)) +
          ((q - 1) * (y ^ (q - 1) / 2) + (2 - q) * (y ^ q / S)) = 1 := by
      calc _ = (q - 1) * ((x ^ (q - 1) + y ^ (q - 1)) / 2) +
              (2 - q) * ((x ^ q + y ^ q) / S) := by ring
        _ = (q - 1) * (2 / 2) + (2 - q) * (S / S) := by rw [hsum_q1]
        _ = 1 := by
            rw [div_self two_ne_zero, div_self hS_pos.ne']
            ring
    rw [← add_div, hrhs, div_le_one (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos hS_pos _))] at hsum_young
    exact hsum_young
  have hxy_rpow : (x + y) ^ (p - 1) ≤ 2 * S ^ (p - 2) := by
    have hexp_2q : (2 - q) * (p - 1) = p - 2 := by
      linarith [hpq_mul]
    calc (x + y) ^ (p - 1)
        ≤ (2 ^ (q - 1) * S ^ (2 - q)) ^ (p - 1) :=
          Real.rpow_le_rpow hxy_pos.le hxy_le (by linarith)
      _ = (2 ^ (q - 1)) ^ (p - 1) * (S ^ (2 - q)) ^ (p - 1) :=
          Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hS_pos.le _)
      _ = 2 * S ^ (p - 2) := by
          rw [← Real.rpow_mul zero_le_two, mul_comm (q - 1), hpq_sub, Real.rpow_one,
            ← Real.rpow_mul hS_pos.le, hexp_2q]
  have hS_bound : S ≤ 2 * (1 + t₀ ^ q) ^ (p - 1) := by
    have hxy_p1_pos : 0 < (x + y) ^ (p - 1) := Real.rpow_pos_of_pos hxy_pos _
    have hS_split : S ^ (p - 1) = S ^ (p - 2) * S := by
      have h := Real.rpow_add_one hS_pos.ne' (p - 2)
      ring_nf at h ⊢
      exact h
    refine le_of_mul_le_mul_right ?_ hxy_p1_pos
    calc S * (x + y) ^ (p - 1)
        ≤ S * (2 * S ^ (p - 2)) := mul_le_mul_of_nonneg_left hxy_rpow hS_pos.le
      _ = 2 * (S ^ (p - 2) * S) := by ring
      _ = 2 * S ^ (p - 1) := by rw [hS_split]
      _ = 2 * ((1 + t₀ ^ q) * (x + y)) ^ (p - 1) := by rw [← hden_rel]
      _ = (2 * (1 + t₀ ^ q) ^ (p - 1)) * (x + y) ^ (p - 1) := by
          rw [Real.mul_rpow hden_base.le hxy_pos.le, mul_assoc]
  dsimp only [φ]
  rw [← hxq, ← hyq]
  exact (div_le_iff₀ hden_pos).mpr hS_bound

private lemma convex_rpow_pair {γ x y m M : ℝ} (hγ : 1 ≤ γ) (hm0 : 0 ≤ m)
    (hxM : x ≤ M) (hyM : y ≤ M) (hsum : x + y = M + m) :
    x ^ γ + y ^ γ ≤ M ^ γ + m ^ γ := by
  have hmM : m ≤ M := by linarith
  rcases eq_or_lt_of_le hmM with rfl | hmM_lt
  · have hx_eq : x = m := by linarith
    have hy_eq : y = m := by linarith
    rw [hx_eq, hy_eq]
  have hden : 0 < M - m := sub_pos.2 hmM_lt
  set w₁ : ℝ := (M - x) / (M - m)
  set w₂ : ℝ := (x - m) / (M - m)
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.2 hxM) hden.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.2 (by linarith)) hden.le
  have hw12 : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hw21 : w₂ + w₁ = 1 := by linarith
  have hx_comb : w₁ * m + w₂ * M = x := by
    dsimp only [w₁, w₂]
    field_simp [hden.ne']
    ring
  have hy_comb : w₂ * m + w₁ * M = y := by
    dsimp only [w₁, w₂]
    field_simp [hden.ne']
    linear_combination -(M - m) * hsum
  have hconv := convexOn_rpow hγ
  have h1 := hconv.2 (mem_Ici.2 hm0) (mem_Ici.2 (hm0.trans hmM)) hw₁ hw₂ hw12
  have h2 := hconv.2 (mem_Ici.2 hm0) (mem_Ici.2 (hm0.trans hmM)) hw₂ hw₁ hw21
  dsimp only [smul_eq_mul] at h1 h2
  rw [hx_comb] at h1
  rw [hy_comb] at h2
  calc x ^ γ + y ^ γ
      ≤ (w₁ * m ^ γ + w₂ * M ^ γ) + (w₂ * m ^ γ + w₁ * M ^ γ) := add_le_add h1 h2
    _ = (w₁ + w₂) * (m ^ γ + M ^ γ) := by ring
    _ = M ^ γ + m ^ γ := by
        rw [hw12]
        ring

private lemma pointwise_clarkson_ge_two_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpaceable E] {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {a b : E} (hba : ‖b‖ ≤ ‖a‖) :
    ‖a + b‖ ^ p + ‖a - b‖ ^ p ≤ 2 * (‖a‖ ^ q + ‖b‖ ^ q) ^ (p - 1) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | ha_pos
  · have hb0 : ‖b‖ = 0 := le_antisymm (ha0 ▸ hba) (norm_nonneg b)
    have ha_eq : a = 0 := norm_eq_zero.mp ha0.symm
    have hb_eq : b = 0 := norm_eq_zero.mp hb0
    simp [ha_eq, hb_eq, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne',
      Real.zero_rpow hpq.sub_one_pos.ne']
  set t : ℝ := ‖b‖ / ‖a‖
  have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg b) ha_pos.le, (div_le_one ha_pos).mpr hba⟩
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 + (‖a‖ - ‖b‖) ^ 2 := by
    have h := InnerProductSpaceable.parallelogram_identity a b
    simp only [sq] at h ⊢
    linarith
  have hconv := convex_rpow_pair (by linarith : 1 ≤ p / 2) (sq_nonneg (‖a‖ - ‖b‖))
    (sq_le_sq' (by linarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]) (norm_add_le a b))
    (sq_le_sq' (by linarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]) (norm_sub_le a b))
    hpar
  have hsq_rpow {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (p / 2) = u ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    congr 1
    ring
  have hab_sub_nonneg : 0 ≤ ‖a‖ - ‖b‖ := sub_nonneg.2 hba
  have hstep1 : ‖a + b‖ ^ p + ‖a - b‖ ^ p ≤ (‖a‖ + ‖b‖) ^ p + (‖a‖ - ‖b‖) ^ p := by
    rw [← hsq_rpow (norm_nonneg (a + b)), ← hsq_rpow (norm_nonneg (a - b)),
      ← hsq_rpow (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← hsq_rpow hab_sub_nonneg]
    exact hconv
  have h1t : ‖a‖ + ‖b‖ = ‖a‖ * (1 + t) := by
    dsimp only [t]
    field_simp [ha_pos.ne']
  have h2t : ‖a‖ - ‖b‖ = ‖a‖ * (1 - t) := by
    dsimp only [t]
    field_simp [ha_pos.ne']
  have hbt : ‖b‖ = ‖a‖ * t := by
    dsimp only [t]
    field_simp [ha_pos.ne']
  calc ‖a + b‖ ^ p + ‖a - b‖ ^ p
      ≤ (‖a‖ + ‖b‖) ^ p + (‖a‖ - ‖b‖) ^ p := hstep1
    _ = ‖a‖ ^ p * ((1 + t) ^ p + (1 - t) ^ p) := by
        rw [h1t, h2t, Real.mul_rpow ha_pos.le (by linarith [ht_mem.1]),
          Real.mul_rpow ha_pos.le (by linarith [ht_mem.2]), mul_add]
    _ ≤ ‖a‖ ^ p * (2 * (1 + t ^ q) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (scalar_clarkson_Icc hp hpq ht_mem)
          (Real.rpow_nonneg ha_pos.le p)
    _ = 2 * ((‖a‖ ^ q) ^ (p - 1) * (1 + t ^ q) ^ (p - 1)) := by
        rw [← Real.rpow_mul ha_pos.le, mul_comm q, hpq.sub_one_mul_conj]
        ring
    _ = 2 * (‖a‖ ^ q + ‖b‖ ^ q) ^ (p - 1) := by
        rw [← Real.mul_rpow (Real.rpow_nonneg ha_pos.le q)
          (by linarith [Real.rpow_nonneg ht_mem.1 q]),
          mul_add, mul_one, ← Real.mul_rpow ha_pos.le ht_mem.1, ← hbt]

private lemma pointwise_clarkson_ge_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpaceable E] {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (a b : E) :
    ‖a + b‖ ^ p + ‖a - b‖ ^ p ≤ 2 * (‖a‖ ^ q + ‖b‖ ^ q) ^ (p - 1) := by
  rcases le_total ‖b‖ ‖a‖ with hba | hab
  · exact pointwise_clarkson_ge_two_of_le hp hpq hba
  · simpa only [add_comm b a, norm_sub_rev b a, add_comm (‖b‖ ^ q)] using
      pointwise_clarkson_ge_two_of_le hp hpq hab

private lemma real_rpow_half_add_le {γ a b : ℝ} (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1 / 2) * (a + b)) ^ γ ≤ (1 / 2) * (a ^ γ + b ^ γ) := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h : (((1 / 2 : ℝ≥0) * a + (1 / 2 : ℝ≥0) * b) ^ γ : ℝ≥0) ≤
      (1 / 2 : ℝ≥0) * (a ^ γ + b ^ γ) := by
    simpa only [mul_add] using
      NNReal.rpow_arith_mean_le_arith_mean2_rpow (1 / 2) (1 / 2) a b (by norm_num) hγ
  have h' : (((1 / 2 : ℝ) * (a : ℝ) + (1 / 2 : ℝ) * (b : ℝ)) ^ γ) ≤
      (1 / 2 : ℝ) * ((a : ℝ) ^ γ + (b : ℝ) ^ γ) := by
    exact_mod_cast h
  have heq : (1 / 2 : ℝ) * ((a : ℝ) + (b : ℝ)) = (1 / 2 : ℝ) * (a : ℝ) + (1 / 2 : ℝ) * (b : ℝ) := by
    ring
  rwa [heq]

end ScalarPointwise

section LpInequalities

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpaceable E]

omit [InnerProductSpaceable E] in
private lemma lintegral_ofReal_norm_rpow_eq {r : ℝ} (hr0 : 0 < r)
    (f : Lp E (ENNReal.ofReal r) μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) ∂μ = ENNReal.ofReal (‖f‖ ^ r) := by
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ := by
    simpa only [hr_toReal] using (Lp.memLp f).integrable_norm_rpow hr_ne hr_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ r ∂μ := integral_nonneg (fun _ => by positivity)
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hr_ne hr_top, hr_toReal,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, inv_mul_cancel₀ hr0.ne',
    Real.rpow_one]

/-- **Strong Clarkson inequality for `2 ≤ p < ∞`.** For Hölder conjugates `p⁻¹ + q⁻¹ = 1` with
`2 ≤ p` and `f, g : Lp E (ENNReal.ofReal p) μ`,
`‖f + g‖ ^ p + ‖f - g‖ ^ p ≤ 2 * (‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_two_mul_rpow_add {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : Lp E (ENNReal.ofReal p) μ) :
    ‖f + g‖ ^ p + ‖f - g‖ ^ p ≤ 2 * (‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hp_pos : 0 < p := hpq.pos
  have hp1_ge : 1 ≤ p - 1 := by linarith
  have hp1_pos : 0 < p - 1 := hpq.sub_one_pos
  have hfq_nonneg : 0 ≤ ‖f‖ ^ q := Real.rpow_nonneg (norm_nonneg f) q
  have hgq_nonneg : 0 ≤ ‖g‖ ^ q := Real.rpow_nonneg (norm_nonneg g) q
  have hfp_nonneg : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hgp_nonneg : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) p
  set F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖f x‖ ^ q)
  set G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖g x‖ ^ q)
  have hF_meas : AEMeasurable F μ :=
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const q).ennreal_ofReal
  have hG_meas : AEMeasurable G μ :=
    ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const q).ennreal_ofReal
  have hF_rpow (x : α) : F x ^ (p - 1) = ENNReal.ofReal (‖f x‖ ^ p) := by
    change ENNReal.ofReal (‖f x‖ ^ q) ^ (p - 1) = ENNReal.ofReal (‖f x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hp1_pos.le,
      ← Real.rpow_mul (norm_nonneg _), mul_comm q, hpq.sub_one_mul_conj]
  have hG_rpow (x : α) : G x ^ (p - 1) = ENNReal.ofReal (‖g x‖ ^ p) := by
    change ENNReal.ofReal (‖g x‖ ^ q) ^ (p - 1) = ENNReal.ofReal (‖g x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hp1_pos.le,
      ← Real.rpow_mul (norm_nonneg _), mul_comm q, hpq.sub_one_mul_conj]
  have hFG_rpow (x : α) :
      (F + G) x ^ (p - 1) = ENNReal.ofReal ((‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) := by
    change (ENNReal.ofReal (‖f x‖ ^ q) + ENNReal.ofReal (‖g x‖ ^ q)) ^ (p - 1) = _
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) q)
        (Real.rpow_nonneg (norm_nonneg _) q),
      ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (Real.rpow_nonneg (norm_nonneg _) q))
        hp1_pos.le]
  have hmink := ENNReal.lintegral_Lp_add_le hF_meas hG_meas hp1_ge
  have hF_int : (∫⁻ x, F x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) = ENNReal.ofReal (‖f‖ ^ q) := by
    simp_rw [hF_rpow]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos f,
      ENNReal.ofReal_rpow_of_nonneg hfp_nonneg (one_div_nonneg.2 hp1_pos.le),
      ← Real.rpow_mul (norm_nonneg f), mul_one_div, ← hpq.conjugate_eq]
  have hG_int : (∫⁻ x, G x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) = ENNReal.ofReal (‖g‖ ^ q) := by
    simp_rw [hG_rpow]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos g,
      ENNReal.ofReal_rpow_of_nonneg hgp_nonneg (one_div_nonneg.2 hp1_pos.le),
      ← Real.rpow_mul (norm_nonneg g), mul_one_div, ← hpq.conjugate_eq]
  have hFG_int : ∫⁻ x, ENNReal.ofReal ((‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) ∂μ ≤
      ENNReal.ofReal ((‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1)) := by
    have h1 : (∫⁻ x, (F + G) x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) ≤
        ENNReal.ofReal (‖f‖ ^ q + ‖g‖ ^ q) := by
      calc (∫⁻ x, (F + G) x ^ (p - 1) ∂μ) ^ (1 / (p - 1))
          ≤ (∫⁻ x, F x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) +
              (∫⁻ x, G x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) := hmink
        _ = ENNReal.ofReal (‖f‖ ^ q) + ENNReal.ofReal (‖g‖ ^ q) := by rw [hF_int, hG_int]
        _ = ENNReal.ofReal (‖f‖ ^ q + ‖g‖ ^ q) := (ENNReal.ofReal_add hfq_nonneg hgq_nonneg).symm
    have h2 := ENNReal.rpow_le_rpow h1 hp1_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg hfq_nonneg hgq_nonneg) hp1_pos.le] at h2
    simpa only [hFG_rpow] using h2
  have hae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖(f + g) x‖ ^ p) + ENNReal.ofReal (‖(f - g) x‖ ^ p) ≤
        ENNReal.ofReal (2 * (‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (pointwise_clarkson_ge_two hp hpq (f x) (g x))
  have hmeas_add : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(f + g) x‖ ^ p)) μ :=
    ((Lp.aestronglyMeasurable (f + g)).norm.aemeasurable.pow_const p).ennreal_ofReal
  have hfg_add_nonneg : 0 ≤ ‖f + g‖ ^ p := Real.rpow_nonneg (norm_nonneg (f + g)) p
  have hfg_sub_nonneg : 0 ≤ ‖f - g‖ ^ p := Real.rpow_nonneg (norm_nonneg (f - g)) p
  have htotal : ENNReal.ofReal (‖f + g‖ ^ p + ‖f - g‖ ^ p) ≤
      ENNReal.ofReal (2 * (‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1)) := by
    calc ENNReal.ofReal (‖f + g‖ ^ p + ‖f - g‖ ^ p)
        = ENNReal.ofReal (‖f + g‖ ^ p) + ENNReal.ofReal (‖f - g‖ ^ p) :=
          ENNReal.ofReal_add hfg_add_nonneg hfg_sub_nonneg
      _ = (∫⁻ x, ENNReal.ofReal (‖(f + g) x‖ ^ p) ∂μ) +
            ∫⁻ x, ENNReal.ofReal (‖(f - g) x‖ ^ p) ∂μ := by
          rw [lintegral_ofReal_norm_rpow_eq hp_pos (f + g),
            lintegral_ofReal_norm_rpow_eq hp_pos (f - g)]
      _ = ∫⁻ x, (ENNReal.ofReal (‖(f + g) x‖ ^ p) + ENNReal.ofReal (‖(f - g) x‖ ^ p)) ∂μ :=
          (lintegral_add_left' hmeas_add _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * (‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) ∂μ :=
          lintegral_mono_ae hae
      _ = ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal ((‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) ∂μ := by
          refine lintegral_congr fun _ ↦ ?_
          exact ENNReal.ofReal_mul zero_le_two
      _ = ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal ((‖f x‖ ^ q + ‖g x‖ ^ q) ^ (p - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1)) := by
          gcongr
      _ = ENNReal.ofReal (2 * (‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1)) :=
          (ENNReal.ofReal_mul zero_le_two).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    (Real.rpow_nonneg (add_nonneg hfq_nonneg hgq_nonneg) _))).mp htotal

/-- **Strong Clarkson inequality for `2 ≤ p < ∞` (power-mean form).** For Hölder conjugates
`p⁻¹ + q⁻¹ = 1` with `2 ≤ p` and `f, g : Lp E (ENNReal.ofReal p) μ`,
`((1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p)) ^ (1 / (p - 1)) ≤ ‖f‖ ^ q + ‖g‖ ^ q`. -/
theorem rpow_half_norm_add_rpow_add_norm_sub_rpow_le {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (f g : Lp E (ENNReal.ofReal p) μ) :
    ((1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p)) ^ (1 / (p - 1)) ≤ ‖f‖ ^ q + ‖g‖ ^ q := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hp1_pos : 0 < p - 1 := hpq.sub_one_pos
  have hfq_nonneg : 0 ≤ ‖f‖ ^ q := Real.rpow_nonneg (norm_nonneg f) q
  have hgq_nonneg : 0 ≤ ‖g‖ ^ q := Real.rpow_nonneg (norm_nonneg g) q
  have hnonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
  have h1 : (1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) ≤ (‖f‖ ^ q + ‖g‖ ^ q) ^ (p - 1) := by
    linarith [norm_add_rpow_add_norm_sub_rpow_le_two_mul_rpow_add hp hpq f g]
  have h2 := Real.rpow_le_rpow hnonneg h1 (one_div_nonneg.2 hp1_pos.le)
  rwa [← Real.rpow_mul (add_nonneg hfq_nonneg hgq_nonneg),
    mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at h2

/-- **Strong Clarkson inequality for `1 < p ≤ 2`.** For Hölder conjugates `p⁻¹ + q⁻¹ = 1` with
`1 < p ≤ 2` and `f, g : Lp E (ENNReal.ofReal p) μ`,
`‖f + g‖ ^ q + ‖f - g‖ ^ q ≤ 2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_of_le_two {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) (f g : Lp E (ENNReal.ofReal p) μ) :
    ‖f + g‖ ^ q + ‖f - g‖ ^ q ≤ 2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_ge_two : 2 ≤ q := by
    have hinv : (2 : ℝ)⁻¹ ≤ p⁻¹ := inv_anti₀ hp_pos hp2
    have hqinv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact inv_le_inv₀ hq_pos zero_lt_two |>.mp hqinv
  have hq1_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  have hfp_nonneg : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hgp_nonneg : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) p
  have hfg_add_q : 0 ≤ ‖f + g‖ ^ q := Real.rpow_nonneg (norm_nonneg (f + g)) q
  have hfg_sub_q : 0 ≤ ‖f - g‖ ^ q := Real.rpow_nonneg (norm_nonneg (f - g)) q
  set s : ℝ := p / q
  have hs_eq : s = 1 / (q - 1) := by
    dsimp only [s]
    rw [hpq.symm.conjugate_eq]
    field_simp [hq_pos.ne', hq1_pos.ne']
  have hs0 : 0 < s := div_pos hp_pos hq_pos
  have hs1 : s ≤ 1 := (div_le_one hq_pos).mpr (hp2.trans hq_ge_two)
  have h1s : 1 / s = q / p := one_div_div p q
  have h1s' : 1 / s = q - 1 := by
    rw [h1s, hpq.symm.div_conj_eq_sub_one]
  set F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖(f + g) x‖ ^ q)
  set G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖(f - g) x‖ ^ q)
  have hF_meas : AEMeasurable F μ :=
    ((Lp.aestronglyMeasurable (f + g)).norm.aemeasurable.pow_const q).ennreal_ofReal
  have hG_meas : AEMeasurable G μ :=
    ((Lp.aestronglyMeasurable (f - g)).norm.aemeasurable.pow_const q).ennreal_ofReal
  have hFs (x : α) : F x ^ s = ENNReal.ofReal (‖(f + g) x‖ ^ p) := by
    change ENNReal.ofReal (‖(f + g) x‖ ^ q) ^ (p / q) = ENNReal.ofReal (‖(f + g) x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hs0.le,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
  have hGs (x : α) : G x ^ s = ENNReal.ofReal (‖(f - g) x‖ ^ p) := by
    change ENNReal.ofReal (‖(f - g) x‖ ^ q) ^ (p / q) = ENNReal.ofReal (‖(f - g) x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hs0.le,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
  have hF_int : (∫⁻ x, F x ^ s ∂μ) ^ (1 / s) = ENNReal.ofReal (‖f + g‖ ^ q) := by
    simp_rw [hFs]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos (f + g),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (f + g)) p)
        (one_div_nonneg.2 hs0.le),
      ← Real.rpow_mul (norm_nonneg (f + g)), h1s, mul_div_cancel₀ _ hp_pos.ne']
  have hG_int : (∫⁻ x, G x ^ s ∂μ) ^ (1 / s) = ENNReal.ofReal (‖f - g‖ ^ q) := by
    simp_rw [hGs]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos (f - g),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (f - g)) p)
        (one_div_nonneg.2 hs0.le),
      ← Real.rpow_mul (norm_nonneg (f - g)), h1s, mul_div_cancel₀ _ hp_pos.ne']
  have hae : ∀ᵐ x ∂μ,
      (F x + G x) ^ s ≤ ENNReal.ofReal (2 ^ (1 / (q - 1)) * (‖f x‖ ^ p + ‖g x‖ ^ p)) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
    change (ENNReal.ofReal (‖(f + g) x‖ ^ q) + ENNReal.ofReal (‖(f - g) x‖ ^ q)) ^ s ≤ _
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) q)
        (Real.rpow_nonneg (norm_nonneg _) q),
      ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (Real.rpow_nonneg (norm_nonneg _) q))
        hs0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbase_nonneg : 0 ≤ (‖f x‖ ^ p + ‖g x‖ ^ p) ^ (q - 1) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)) _
    calc (‖f x + g x‖ ^ q + ‖f x - g x‖ ^ q) ^ s
        ≤ (2 * (‖f x‖ ^ p + ‖g x‖ ^ p) ^ (q - 1)) ^ s :=
          Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
              (Real.rpow_nonneg (norm_nonneg _) q))
            (pointwise_clarkson_ge_two hq_ge_two hpq.symm (f x) (g x)) hs0.le
      _ = 2 ^ s * ((‖f x‖ ^ p + ‖g x‖ ^ p) ^ (q - 1)) ^ s :=
          Real.mul_rpow zero_le_two hbase_nonneg
      _ = 2 ^ (1 / (q - 1)) * (‖f x‖ ^ p + ‖g x‖ ^ p) := by
          rw [hs_eq, ← Real.rpow_mul
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
              (Real.rpow_nonneg (norm_nonneg _) p)),
            mul_one_div_cancel hq1_pos.ne', Real.rpow_one]
  have hmeas_f : AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ p)) μ :=
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const p).ennreal_ofReal
  have hFG_int : (∫⁻ x, (F x + G x) ^ s ∂μ) ^ (1 / s) ≤
      ENNReal.ofReal (2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1)) := by
    have h1 : ∫⁻ x, (F x + G x) ^ s ∂μ ≤
        ENNReal.ofReal (2 ^ (1 / (q - 1)) * (‖f‖ ^ p + ‖g‖ ^ p)) := by
      calc ∫⁻ x, (F x + G x) ^ s ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (1 / (q - 1)) * (‖f x‖ ^ p + ‖g x‖ ^ p)) ∂μ :=
            lintegral_mono_ae hae
        _ = ∫⁻ x, ENNReal.ofReal (2 ^ (1 / (q - 1))) *
              (ENNReal.ofReal (‖f x‖ ^ p) + ENNReal.ofReal (‖g x‖ ^ p)) ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
              ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) p)
                (Real.rpow_nonneg (norm_nonneg _) p)]
        _ = ENNReal.ofReal (2 ^ (1 / (q - 1))) *
              ∫⁻ x, (ENNReal.ofReal (‖f x‖ ^ p) + ENNReal.ofReal (‖g x‖ ^ p)) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (2 ^ (1 / (q - 1))) *
              ((∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) +
                ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ p) ∂μ) := by
            rw [lintegral_add_left' hmeas_f _]
        _ = ENNReal.ofReal (2 ^ (1 / (q - 1))) *
              (ENNReal.ofReal (‖f‖ ^ p) + ENNReal.ofReal (‖g‖ ^ p)) := by
            rw [lintegral_ofReal_norm_rpow_eq hp_pos f, lintegral_ofReal_norm_rpow_eq hp_pos g]
        _ = ENNReal.ofReal (2 ^ (1 / (q - 1)) * (‖f‖ ^ p + ‖g‖ ^ p)) := by
            rw [← ENNReal.ofReal_add hfp_nonneg hgp_nonneg,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    calc (∫⁻ x, (F x + G x) ^ s ∂μ) ^ (1 / s)
        ≤ (ENNReal.ofReal (2 ^ (1 / (q - 1)) * (‖f‖ ^ p + ‖g‖ ^ p))) ^ (1 / s) :=
          ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hs0.le)
      _ = ENNReal.ofReal ((2 ^ (1 / (q - 1)) * (‖f‖ ^ p + ‖g‖ ^ p)) ^ (q - 1)) := by
          rw [h1s', ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Real.rpow_nonneg zero_le_two _) (add_nonneg hfp_nonneg hgp_nonneg))
            hq1_pos.le]
      _ = ENNReal.ofReal (2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (add_nonneg hfp_nonneg hgp_nonneg),
            ← Real.rpow_mul zero_le_two, one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
  have hrev := lintegral_rpow_add_ge_add_lintegral_rpow hs0 hs1 hF_meas hG_meas
  have htotal : ENNReal.ofReal (‖f + g‖ ^ q + ‖f - g‖ ^ q) ≤
      ENNReal.ofReal (2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1)) := by
    calc ENNReal.ofReal (‖f + g‖ ^ q + ‖f - g‖ ^ q)
        = ENNReal.ofReal (‖f + g‖ ^ q) + ENNReal.ofReal (‖f - g‖ ^ q) :=
          ENNReal.ofReal_add hfg_add_q hfg_sub_q
      _ = (∫⁻ x, F x ^ s ∂μ) ^ (1 / s) + (∫⁻ x, G x ^ s ∂μ) ^ (1 / s) := by
          rw [hF_int, hG_int]
      _ ≤ (∫⁻ x, (F x + G x) ^ s ∂μ) ^ (1 / s) := hrev
      _ ≤ ENNReal.ofReal (2 * (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1)) := hFG_int
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    (Real.rpow_nonneg (add_nonneg hfp_nonneg hgp_nonneg) _))).mp htotal

/-- **Strong Clarkson inequality for `1 < p ≤ 2` (power-mean form).** For Hölder conjugates
`p⁻¹ + q⁻¹ = 1` with `1 < p ≤ 2` and `f, g : Lp E (ENNReal.ofReal p) μ`,
`((1 / 2) * (‖f + g‖ ^ q + ‖f - g‖ ^ q)) ^ (1 / (q - 1)) ≤ ‖f‖ ^ p + ‖g‖ ^ p`. -/
theorem rpow_half_norm_add_rpow_add_norm_sub_rpow_le_of_le_two {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) (f g : Lp E (ENNReal.ofReal p) μ) :
    ((1 / 2) * (‖f + g‖ ^ q + ‖f - g‖ ^ q)) ^ (1 / (q - 1)) ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hq1_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  have hfp_nonneg : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hgp_nonneg : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) p
  have hnonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ q + ‖f - g‖ ^ q) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (Real.rpow_nonneg (norm_nonneg _) q))
  have h1 : (1 / 2) * (‖f + g‖ ^ q + ‖f - g‖ ^ q) ≤ (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1) := by
    linarith [norm_add_rpow_add_norm_sub_rpow_le_of_le_two hp1 hp2 hpq f g]
  have h2 := Real.rpow_le_rpow hnonneg h1 (one_div_nonneg.2 hq1_pos.le)
  rwa [← Real.rpow_mul (add_nonneg hfp_nonneg hgp_nonneg),
    mul_one_div_cancel hq1_pos.ne', Real.rpow_one] at h2

/-- **Weak Clarkson inequality for `1 < p ≤ 2`.** For `1 < p ≤ 2` and
`f, g : Lp E (ENNReal.ofReal p) μ`,
`(1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) ≤ ‖f‖ ^ p + ‖g‖ ^ p`. -/
theorem half_norm_add_rpow_add_norm_sub_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f g : Lp E (ENNReal.ofReal p) μ) :
    (1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq_ge_two : 2 ≤ q := by
    have hinv : (2 : ℝ)⁻¹ ≤ p⁻¹ := inv_anti₀ hp_pos hp2
    have hqinv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact inv_le_inv₀ hpq.symm.pos zero_lt_two |>.mp hqinv
  have hq1_ge : 1 ≤ q - 1 := by linarith
  have hq1_pos : 0 < q - 1 := hpq.symm.sub_one_pos
  have hfp_nonneg : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hgp_nonneg : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) p
  have hfp_add : 0 ≤ ‖f + g‖ ^ p := Real.rpow_nonneg (norm_nonneg (f + g)) p
  have hfp_sub : 0 ≤ ‖f - g‖ ^ p := Real.rpow_nonneg (norm_nonneg (f - g)) p
  have hnonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) :=
    mul_nonneg (by norm_num) (add_nonneg hfp_add hfp_sub)
  have hmean := real_rpow_half_add_le hq1_ge hfp_add hfp_sub
  have hexp (u : ℝ) (hu : 0 ≤ u) : (u ^ p) ^ (q - 1) = u ^ q := by
    rw [← Real.rpow_mul hu, mul_comm p, hpq.symm.sub_one_mul_conj]
  have h1 : ((1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p)) ^ (q - 1) ≤
      (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1) := by
    calc ((1 / 2) * (‖f + g‖ ^ p + ‖f - g‖ ^ p)) ^ (q - 1)
        ≤ (1 / 2) * ((‖f + g‖ ^ p) ^ (q - 1) + (‖f - g‖ ^ p) ^ (q - 1)) := hmean
      _ = (1 / 2) * (‖f + g‖ ^ q + ‖f - g‖ ^ q) := by
          rw [hexp _ (norm_nonneg (f + g)), hexp _ (norm_nonneg (f - g))]
      _ ≤ (‖f‖ ^ p + ‖g‖ ^ p) ^ (q - 1) := by
          linarith [norm_add_rpow_add_norm_sub_rpow_le_of_le_two hp1 hp2 hpq f g]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h1 (one_div_nonneg.2 hq1_pos.le)
  rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hq1_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (add_nonneg hfp_nonneg hgp_nonneg),
    mul_one_div_cancel hq1_pos.ne', Real.rpow_one] at h2

/-- **Subcritical `(r, s)` Clarkson inequality (conjugate power-mean form).** For `1 < p` with
Hölder conjugate `q`, and `1 < r ≤ min p q` with Hölder conjugate `s`,
`((1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s)) ^ (1 / (s - 1)) ≤ ‖f‖ ^ r + ‖g‖ ^ r`. -/
theorem clarkson_subcritical_rpow_le {p q r s : ℝ} (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hr1 : 1 < r) (hr : r ≤ min p q) (hrs : r.HolderConjugate s)
    (f g : Lp E (ENNReal.ofReal p) μ) :
    ((1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s)) ^ (1 / (s - 1)) ≤ ‖f‖ ^ r + ‖g‖ ^ r := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hs_pos : 0 < s := hrs.symm.pos
  have hs1_pos : 0 < s - 1 := hrs.symm.sub_one_pos
  have hr_le_p : r ≤ p := hr.trans (min_le_left p q)
  have hr_le_q : r ≤ q := hr.trans (min_le_right p q)
  have hp_le_s : p ≤ s := by
    have hinv : q⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hr_le_q
    have hsinv : s⁻¹ ≤ p⁻¹ := by linarith [hpq.inv_add_inv_eq_one, hrs.inv_add_inv_eq_one]
    exact (inv_le_inv₀ hs_pos hp_pos).mp hsinv
  have hr2 : r ≤ 2 := by
    by_contra! hr_gt
    have h1 : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hr_gt.trans_le hr_le_p)
    have h2 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hr_gt.trans_le hr_le_q)
    linarith [hpq.inv_add_inv_eq_one]
  have hs_ge_two : 2 ≤ s := by
    have hinv : (2 : ℝ)⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hr2
    have hsinv : s⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hrs.inv_add_inv_eq_one]
    exact (inv_le_inv₀ hs_pos zero_lt_two).mp hsinv
  have hfr_nonneg : 0 ≤ ‖f‖ ^ r := Real.rpow_nonneg (norm_nonneg f) r
  have hgr_nonneg : 0 ≤ ‖g‖ ^ r := Real.rpow_nonneg (norm_nonneg g) r
  have hfp_nonneg : 0 ≤ ‖f‖ ^ p := Real.rpow_nonneg (norm_nonneg f) p
  have hgp_nonneg : 0 ≤ ‖g‖ ^ p := Real.rpow_nonneg (norm_nonneg g) p
  have hfg_add_s : 0 ≤ ‖f + g‖ ^ s := Real.rpow_nonneg (norm_nonneg (f + g)) s
  have hfg_sub_s : 0 ≤ ‖f - g‖ ^ s := Real.rpow_nonneg (norm_nonneg (f - g)) s
  set t : ℝ := p / s
  set u : ℝ := p / r
  have ht0 : 0 < t := div_pos hp_pos hs_pos
  have ht1 : t ≤ 1 := (div_le_one hs_pos).mpr hp_le_s
  have hu1 : 1 ≤ u := (one_le_div hr_pos).mpr hr_le_p
  have hu_pos : 0 < u := div_pos hp_pos hr_pos
  have h1t : 1 / t = s / p := one_div_div p s
  have h1u : 1 / u = r / p := one_div_div p r
  have ht_mul : (s - 1) * t = u := by
    dsimp only [t, u]
    rw [hrs.symm.div_conj_eq_sub_one.symm]
    field_simp [hs_pos.ne', hr_pos.ne']
  have hu_div_t : u * (1 / t) = s - 1 := by
    dsimp only [u]
    rw [h1t, hrs.symm.div_conj_eq_sub_one.symm]
    field_simp [hp_pos.ne', hs_pos.ne', hr_pos.ne']
  set F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖(f + g) x‖ ^ s)
  set G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖(f - g) x‖ ^ s)
  have hF_meas : AEMeasurable F μ :=
    ((Lp.aestronglyMeasurable (f + g)).norm.aemeasurable.pow_const s).ennreal_ofReal
  have hG_meas : AEMeasurable G μ :=
    ((Lp.aestronglyMeasurable (f - g)).norm.aemeasurable.pow_const s).ennreal_ofReal
  have hFt (x : α) : F x ^ t = ENNReal.ofReal (‖(f + g) x‖ ^ p) := by
    change ENNReal.ofReal (‖(f + g) x‖ ^ s) ^ (p / s) = ENNReal.ofReal (‖(f + g) x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg ((f + g) x)) s) ht0.le,
      ← Real.rpow_mul (norm_nonneg ((f + g) x)), mul_div_cancel₀ _ hs_pos.ne']
  have hGt (x : α) : G x ^ t = ENNReal.ofReal (‖(f - g) x‖ ^ p) := by
    change ENNReal.ofReal (‖(f - g) x‖ ^ s) ^ (p / s) = ENNReal.ofReal (‖(f - g) x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg ((f - g) x)) s) ht0.le,
      ← Real.rpow_mul (norm_nonneg ((f - g) x)), mul_div_cancel₀ _ hs_pos.ne']
  have hF_int : (∫⁻ x, F x ^ t ∂μ) ^ (1 / t) = ENNReal.ofReal (‖f + g‖ ^ s) := by
    simp_rw [hFt]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos (f + g),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (f + g)) p)
        (one_div_nonneg.2 ht0.le),
      ← Real.rpow_mul (norm_nonneg (f + g)), h1t, mul_div_cancel₀ _ hp_pos.ne']
  have hG_int : (∫⁻ x, G x ^ t ∂μ) ^ (1 / t) = ENNReal.ofReal (‖f - g‖ ^ s) := by
    simp_rw [hGt]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos (f - g),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (f - g)) p)
        (one_div_nonneg.2 ht0.le),
      ← Real.rpow_mul (norm_nonneg (f - g)), h1t, mul_div_cancel₀ _ hp_pos.ne']
  set U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖f x‖ ^ r)
  set V : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖g x‖ ^ r)
  have hU_meas : AEMeasurable U μ :=
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const r).ennreal_ofReal
  have hV_meas : AEMeasurable V μ :=
    ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const r).ennreal_ofReal
  have hUu (x : α) : U x ^ u = ENNReal.ofReal (‖f x‖ ^ p) := by
    change ENNReal.ofReal (‖f x‖ ^ r) ^ (p / r) = ENNReal.ofReal (‖f x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) r) hu_pos.le,
      ← Real.rpow_mul (norm_nonneg (f x)), mul_div_cancel₀ _ hr_pos.ne']
  have hVu (x : α) : V x ^ u = ENNReal.ofReal (‖g x‖ ^ p) := by
    change ENNReal.ofReal (‖g x‖ ^ r) ^ (p / r) = ENNReal.ofReal (‖g x‖ ^ p)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) r) hu_pos.le,
      ← Real.rpow_mul (norm_nonneg (g x)), mul_div_cancel₀ _ hr_pos.ne']
  have hUV_rpow (x : α) :
      (U + V) x ^ u = ENNReal.ofReal ((‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) := by
    change (ENNReal.ofReal (‖f x‖ ^ r) + ENNReal.ofReal (‖g x‖ ^ r)) ^ u = _
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg (f x)) r)
        (Real.rpow_nonneg (norm_nonneg (g x)) r),
      ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) r)
          (Real.rpow_nonneg (norm_nonneg (g x)) r))
        hu_pos.le]
  have hU_int : (∫⁻ x, U x ^ u ∂μ) ^ (1 / u) = ENNReal.ofReal (‖f‖ ^ r) := by
    simp_rw [hUu]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos f,
      ENNReal.ofReal_rpow_of_nonneg hfp_nonneg (one_div_nonneg.2 hu_pos.le),
      ← Real.rpow_mul (norm_nonneg f), h1u, mul_div_cancel₀ _ hp_pos.ne']
  have hV_int : (∫⁻ x, V x ^ u ∂μ) ^ (1 / u) = ENNReal.ofReal (‖g‖ ^ r) := by
    simp_rw [hVu]
    rw [lintegral_ofReal_norm_rpow_eq hp_pos g,
      ENNReal.ofReal_rpow_of_nonneg hgp_nonneg (one_div_nonneg.2 hu_pos.le),
      ← Real.rpow_mul (norm_nonneg g), h1u, mul_div_cancel₀ _ hp_pos.ne']
  have hUV_int : ∫⁻ x, ENNReal.ofReal ((‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) ∂μ ≤
      ENNReal.ofReal ((‖f‖ ^ r + ‖g‖ ^ r) ^ u) := by
    have h1 : (∫⁻ x, (U + V) x ^ u ∂μ) ^ (1 / u) ≤ ENNReal.ofReal (‖f‖ ^ r + ‖g‖ ^ r) := by
      calc (∫⁻ x, (U + V) x ^ u ∂μ) ^ (1 / u)
          ≤ (∫⁻ x, U x ^ u ∂μ) ^ (1 / u) + (∫⁻ x, V x ^ u ∂μ) ^ (1 / u) :=
            ENNReal.lintegral_Lp_add_le hU_meas hV_meas hu1
        _ = ENNReal.ofReal (‖f‖ ^ r) + ENNReal.ofReal (‖g‖ ^ r) := by rw [hU_int, hV_int]
        _ = ENNReal.ofReal (‖f‖ ^ r + ‖g‖ ^ r) := (ENNReal.ofReal_add hfr_nonneg hgr_nonneg).symm
    have h2 := ENNReal.rpow_le_rpow h1 hu_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hu_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg hfr_nonneg hgr_nonneg) hu_pos.le] at h2
    simpa only [hUV_rpow] using h2
  have hae : ∀ᵐ x ∂μ,
      (F x + G x) ^ t ≤ ENNReal.ofReal (2 ^ t * (‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
    change (ENNReal.ofReal (‖(f + g) x‖ ^ s) + ENNReal.ofReal (‖(f - g) x‖ ^ s)) ^ t ≤ _
    have hfx_nonneg : 0 ≤ ‖f x‖ ^ r + ‖g x‖ ^ r :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) r) (Real.rpow_nonneg (norm_nonneg (g x)) r)
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg (f x + g x)) s)
        (Real.rpow_nonneg (norm_nonneg (f x - g x)) s),
      ENNReal.ofReal_rpow_of_nonneg
        (add_nonneg (Real.rpow_nonneg (norm_nonneg (f x + g x)) s)
          (Real.rpow_nonneg (norm_nonneg (f x - g x)) s))
        ht0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (‖f x + g x‖ ^ s + ‖f x - g x‖ ^ s) ^ t
        ≤ (2 * (‖f x‖ ^ r + ‖g x‖ ^ r) ^ (s - 1)) ^ t :=
          Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg (norm_nonneg (f x + g x)) s)
              (Real.rpow_nonneg (norm_nonneg (f x - g x)) s))
            (pointwise_clarkson_ge_two hs_ge_two hrs.symm (f x) (g x)) ht0.le
      _ = 2 ^ t * ((‖f x‖ ^ r + ‖g x‖ ^ r) ^ (s - 1)) ^ t :=
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hfx_nonneg (s - 1))
      _ = 2 ^ t * (‖f x‖ ^ r + ‖g x‖ ^ r) ^ u := by
          rw [← Real.rpow_mul hfx_nonneg, ht_mul]
  have hFG_int : (∫⁻ x, (F x + G x) ^ t ∂μ) ^ (1 / t) ≤
      ENNReal.ofReal (2 * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1)) := by
    have h1 : ∫⁻ x, (F x + G x) ^ t ∂μ ≤ ENNReal.ofReal (2 ^ t * (‖f‖ ^ r + ‖g‖ ^ r) ^ u) := by
      calc ∫⁻ x, (F x + G x) ^ t ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (2 ^ t * (‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) ∂μ :=
            lintegral_mono_ae hae
        _ = ∫⁻ x, ENNReal.ofReal (2 ^ t) *
              ENNReal.ofReal ((‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) ∂μ := by
            refine lintegral_congr fun x ↦ ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two t)
        _ = ENNReal.ofReal (2 ^ t) *
              ∫⁻ x, ENNReal.ofReal ((‖f x‖ ^ r + ‖g x‖ ^ r) ^ u) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 ^ t) * ENNReal.ofReal ((‖f‖ ^ r + ‖g‖ ^ r) ^ u) := by
            gcongr
        _ = ENNReal.ofReal (2 ^ t * (‖f‖ ^ r + ‖g‖ ^ r) ^ u) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two t)).symm
    calc (∫⁻ x, (F x + G x) ^ t ∂μ) ^ (1 / t)
        ≤ (ENNReal.ofReal (2 ^ t * (‖f‖ ^ r + ‖g‖ ^ r) ^ u)) ^ (1 / t) :=
          ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 ht0.le)
      _ = ENNReal.ofReal ((2 ^ t * (‖f‖ ^ r + ‖g‖ ^ r) ^ u) ^ (1 / t)) :=
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Real.rpow_nonneg zero_le_two t)
              (Real.rpow_nonneg (add_nonneg hfr_nonneg hgr_nonneg) u))
            (one_div_nonneg.2 ht0.le)
      _ = ENNReal.ofReal (2 * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two t)
              (Real.rpow_nonneg (add_nonneg hfr_nonneg hgr_nonneg) u),
            ← Real.rpow_mul zero_le_two, mul_one_div_cancel ht0.ne', Real.rpow_one,
            ← Real.rpow_mul (add_nonneg hfr_nonneg hgr_nonneg), hu_div_t]
  have hrev := lintegral_rpow_add_ge_add_lintegral_rpow ht0 ht1 hF_meas hG_meas
  have htotal : ENNReal.ofReal (‖f + g‖ ^ s + ‖f - g‖ ^ s) ≤
      ENNReal.ofReal (2 * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1)) := by
    calc ENNReal.ofReal (‖f + g‖ ^ s + ‖f - g‖ ^ s)
        = ENNReal.ofReal (‖f + g‖ ^ s) + ENNReal.ofReal (‖f - g‖ ^ s) :=
          ENNReal.ofReal_add hfg_add_s hfg_sub_s
      _ = (∫⁻ x, F x ^ t ∂μ) ^ (1 / t) + (∫⁻ x, G x ^ t ∂μ) ^ (1 / t) := by
          rw [hF_int, hG_int]
      _ ≤ (∫⁻ x, (F x + G x) ^ t ∂μ) ^ (1 / t) := hrev
      _ ≤ ENNReal.ofReal (2 * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1)) := hFG_int
  have hmain : ‖f + g‖ ^ s + ‖f - g‖ ^ s ≤ 2 * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
      (Real.rpow_nonneg (add_nonneg hfr_nonneg hgr_nonneg) (s - 1)))).mp htotal
  have hhalf : (1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) ≤ (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) := by
    linarith
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (by norm_num) (add_nonneg hfg_add_s hfg_sub_s))
    hhalf (one_div_nonneg.2 hs1_pos.le)
  rwa [← Real.rpow_mul (add_nonneg hfr_nonneg hgr_nonneg),
    mul_one_div_cancel hs1_pos.ne', Real.rpow_one] at hpow

/-- **Subcritical `(r, s)` Clarkson inequality (supercritical `s`-norm form).** For `1 < p` with
Hölder conjugate `q`, and `1 < r ≤ min p q` with Hölder conjugate `s`,
`(1 / 2 ^ (s - 1)) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) ≤ ‖f‖ ^ s + ‖g‖ ^ s`. -/
theorem clarkson_supercritical_rpow_le {p q r s : ℝ} (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hr1 : 1 < r) (hr : r ≤ min p q) (hrs : r.HolderConjugate s)
    (f g : Lp E (ENNReal.ofReal p) μ) :
    (1 / 2 ^ (s - 1)) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) ≤ ‖f‖ ^ s + ‖g‖ ^ s := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hr2 : r ≤ 2 := by
    refine hr.trans ?_
    rcases le_total p q with hpq_le | hqp_le
    · rw [min_eq_left hpq_le]
      by_contra! hp_gt
      have h1 : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two hp_gt
      have h2 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hp_gt.trans_le hpq_le)
      linarith [hpq.inv_add_inv_eq_one]
    · rw [min_eq_right hqp_le]
      by_contra! hq_gt
      have h1 : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hq_gt.trans_le hqp_le)
      have h2 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two hq_gt
      linarith [hpq.inv_add_inv_eq_one]
  have hs_ge_two : 2 ≤ s := by
    have hinv : (2 : ℝ)⁻¹ ≤ r⁻¹ := inv_anti₀ (zero_lt_one.trans hr1) hr2
    have hsinv : s⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hrs.inv_add_inv_eq_one]
    exact inv_le_inv₀ hrs.symm.pos zero_lt_two |>.mp hsinv
  have hs1_ge : 1 ≤ s - 1 := by linarith
  have hs1_pos : 0 < s - 1 := hrs.symm.sub_one_pos
  have hfr_nonneg : 0 ≤ ‖f‖ ^ r := Real.rpow_nonneg (norm_nonneg f) r
  have hgr_nonneg : 0 ≤ ‖g‖ ^ r := Real.rpow_nonneg (norm_nonneg g) r
  have hnonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) s) (Real.rpow_nonneg (norm_nonneg _) s))
  have hsub := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _)
    (clarkson_subcritical_rpow_le hp1 hpq hr1 hr hrs f g) hs1_pos.le
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hs1_pos.ne', Real.rpow_one] at hsub
  have hmean := real_rpow_half_add_le hs1_ge hfr_nonneg hgr_nonneg
  have hexp (u : ℝ) (hu : 0 ≤ u) : (u ^ r) ^ (s - 1) = u ^ s := by
    rw [← Real.rpow_mul hu, mul_comm r, hrs.symm.sub_one_mul_conj]
  have h2pow : (2 : ℝ) ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    have h := Real.rpow_add_one two_ne_zero (s - 2)
    ring_nf at h ⊢
    linarith
  have hmean' : (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) ≤
      2 ^ (s - 2) * (‖f‖ ^ s + ‖g‖ ^ s) := by
    have hmul := mul_le_mul_of_nonneg_left hmean
      (Real.rpow_nonneg zero_le_two (s - 1))
    have hlhs : (2 : ℝ) ^ (s - 1) * ((1 / 2) * (‖f‖ ^ r + ‖g‖ ^ r)) ^ (s - 1) =
        (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) := by
      rw [← Real.mul_rpow zero_le_two (mul_nonneg (by norm_num) (add_nonneg hfr_nonneg hgr_nonneg))]
      congr 1
      ring
    rw [hlhs, hexp _ (norm_nonneg f), hexp _ (norm_nonneg g), h2pow] at hmul
    linarith
  have h2s2_nonneg : 0 ≤ 1 / (2 : ℝ) ^ (s - 2) :=
    one_div_nonneg.2 (Real.rpow_nonneg zero_le_two _)
  calc (1 / 2 ^ (s - 1)) * (‖f + g‖ ^ s + ‖f - g‖ ^ s)
      = (1 / 2 ^ (s - 2)) * ((1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s)) := by
        rw [h2pow]
        ring
    _ ≤ (1 / 2 ^ (s - 2)) * (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left hsub h2s2_nonneg
    _ ≤ (1 / 2 ^ (s - 2)) * (2 ^ (s - 2) * (‖f‖ ^ s + ‖g‖ ^ s)) :=
        mul_le_mul_of_nonneg_left hmean' h2s2_nonneg
    _ = ‖f‖ ^ s + ‖g‖ ^ s := by
        have hpos : (2 : ℝ) ^ (s - 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [hpos]

/-- **Subcritical `(r, s)` Clarkson inequality (subcritical `r`-norm form).** For `1 < p` with
Hölder conjugate `q`, and `1 < r ≤ min p q` with Hölder conjugate `s`,
`(1 / 2) * (‖f + g‖ ^ r + ‖f - g‖ ^ r) ≤ ‖f‖ ^ r + ‖g‖ ^ r`. -/
theorem clarkson_subcritical_half_le {p q r s : ℝ} (hp1 : 1 < p) (hpq : p.HolderConjugate q)
    (hr1 : 1 < r) (hr : r ≤ min p q) (hrs : r.HolderConjugate s)
    (f g : Lp E (ENNReal.ofReal p) μ) :
    (1 / 2) * (‖f + g‖ ^ r + ‖f - g‖ ^ r) ≤ ‖f‖ ^ r + ‖g‖ ^ r := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hr2 : r ≤ 2 := by
    refine hr.trans ?_
    rcases le_total p q with hpq_le | hqp_le
    · rw [min_eq_left hpq_le]
      by_contra! hp_gt
      have h1 : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two hp_gt
      have h2 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hp_gt.trans_le hpq_le)
      linarith [hpq.inv_add_inv_eq_one]
    · rw [min_eq_right hqp_le]
      by_contra! hq_gt
      have h1 : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (hq_gt.trans_le hqp_le)
      have h2 : q⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two hq_gt
      linarith [hpq.inv_add_inv_eq_one]
  have hs_ge_two : 2 ≤ s := by
    have hinv : (2 : ℝ)⁻¹ ≤ r⁻¹ := inv_anti₀ (zero_lt_one.trans hr1) hr2
    have hsinv : s⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith [hrs.inv_add_inv_eq_one]
    exact inv_le_inv₀ hrs.symm.pos zero_lt_two |>.mp hsinv
  have hs1_ge : 1 ≤ s - 1 := by linarith
  have hs1_pos : 0 < s - 1 := hrs.symm.sub_one_pos
  have hfr_nonneg : 0 ≤ ‖f‖ ^ r := Real.rpow_nonneg (norm_nonneg f) r
  have hgr_nonneg : 0 ≤ ‖g‖ ^ r := Real.rpow_nonneg (norm_nonneg g) r
  have hfr_add : 0 ≤ ‖f + g‖ ^ r := Real.rpow_nonneg (norm_nonneg (f + g)) r
  have hfr_sub : 0 ≤ ‖f - g‖ ^ r := Real.rpow_nonneg (norm_nonneg (f - g)) r
  have hnonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ r + ‖f - g‖ ^ r) :=
    mul_nonneg (by norm_num) (add_nonneg hfr_add hfr_sub)
  have hsub_nonneg : 0 ≤ (1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) s) (Real.rpow_nonneg (norm_nonneg _) s))
  have hsub := Real.rpow_le_rpow (Real.rpow_nonneg hsub_nonneg _)
    (clarkson_subcritical_rpow_le hp1 hpq hr1 hr hrs f g) hs1_pos.le
  rw [← Real.rpow_mul hsub_nonneg, one_div_mul_cancel hs1_pos.ne', Real.rpow_one] at hsub
  have hmean := real_rpow_half_add_le hs1_ge hfr_add hfr_sub
  have hexp (u : ℝ) (hu : 0 ≤ u) : (u ^ r) ^ (s - 1) = u ^ s := by
    rw [← Real.rpow_mul hu, mul_comm r, hrs.symm.sub_one_mul_conj]
  have h1 : ((1 / 2) * (‖f + g‖ ^ r + ‖f - g‖ ^ r)) ^ (s - 1) ≤
      (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) := by
    calc ((1 / 2) * (‖f + g‖ ^ r + ‖f - g‖ ^ r)) ^ (s - 1)
        ≤ (1 / 2) * ((‖f + g‖ ^ r) ^ (s - 1) + (‖f - g‖ ^ r) ^ (s - 1)) := hmean
      _ = (1 / 2) * (‖f + g‖ ^ s + ‖f - g‖ ^ s) := by
          rw [hexp _ (norm_nonneg (f + g)), hexp _ (norm_nonneg (f - g))]
      _ ≤ (‖f‖ ^ r + ‖g‖ ^ r) ^ (s - 1) := hsub
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h1 (one_div_nonneg.2 hs1_pos.le)
  rwa [← Real.rpow_mul hnonneg, mul_one_div_cancel hs1_pos.ne', Real.rpow_one,
    ← Real.rpow_mul (add_nonneg hfr_nonneg hgr_nonneg),
    mul_one_div_cancel hs1_pos.ne', Real.rpow_one] at h2

end LpInequalities

end Scout4.Clarkson

/- Added for this backport. These are explicit witnesses, with no global instance. -/
namespace Scout4.Clarkson

theorem uniformConvexSpace_of_sphere_bound {X : Type*} [SeminormedAddCommGroup X]
    {r : ℝ} (hr : 0 < r)
    (h : ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ‖x + y‖ ^ r + ‖x - y‖ ^ r ≤ (2 : ℝ) ^ r) :
    UniformConvexSpace X where
  uniform_convex := by
    intro ε hε
    let a := max ((2 : ℝ) ^ r - ε ^ r) 0
    have ha : 0 ≤ a := le_max_right _ _
    have hlt : a < (2 : ℝ) ^ r :=
      max_lt (sub_lt_self _ (Real.rpow_pos_of_pos hε r)) (by positivity)
    have hroot : 0 ≤ a ^ r⁻¹ := Real.rpow_nonneg ha _
    refine ⟨2 - a ^ r⁻¹, sub_pos.mpr ?_, ?_⟩
    · apply (Real.rpow_lt_rpow_iff hroot (by norm_num) hr).mp
      rwa [Real.rpow_inv_rpow ha hr.ne']
    · intro x hx y hy hxy
      rw [sub_sub_cancel]
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) hroot hr).mp
      rw [Real.rpow_inv_rpow ha hr.ne']
      exact le_trans (le_sub_iff_add_le.mpr
        ((add_le_add_right (Real.rpow_le_rpow hε.le hxy hr.le) _).trans
          (h x y hx hy))) (le_max_left _ _)

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpaceable E]

private theorem unit_sphere_rhs (p : ℝ) : 2 * ((1 : ℝ) + 1) ^ (p - 1) = 2 ^ p := by
  rw [one_add_one_eq_two, Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem uniformConvexSpace_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    UniformConvexSpace (Lp E (ENNReal.ofReal p) μ) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  rcases le_total 2 p with h | h
  · apply uniformConvexSpace_of_sphere_bound (r := p) hpq.pos
    intro x y hx hy
    simpa only [hx, hy, Real.one_rpow, unit_sphere_rhs] using
      norm_add_rpow_add_norm_sub_rpow_le_two_mul_rpow_add h hpq x y
  · apply uniformConvexSpace_of_sphere_bound (r := p.conjExponent) hpq.symm.pos
    intro x y hx hy
    simpa only [hx, hy, Real.one_rpow, unit_sphere_rhs] using
      norm_add_rpow_add_norm_sub_rpow_le_of_le_two hp h hpq x y

theorem uniformConvexSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞) :
    UniformConvexSpace (Lp E p μ) := by
  have h1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞) ht).mpr hp
  generalize he : p.toReal = r at h1
  have heq : ENNReal.ofReal r = p := he ▸ ENNReal.ofReal_toReal ht
  subst p
  exact uniformConvexSpace_ofReal h1

end Scout4.Clarkson
