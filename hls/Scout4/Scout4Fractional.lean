/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- SPDX-License-Identifier: Apache-2.0
Backport of TauCeti SingularWeight and RieszDerivative.Basic for Lean 4.34.0-rc2.
Modified imports, namespaces, and field notation. See NOTICE.
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic
open scoped SchwartzMap
open SchwartzMap
section
open MeasureTheory Metric Module Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

namespace Scout4.Fractional

/-- On a finite-dimensional real normed space of dimension `d ≥ 1`, the weight
`‖x‖ ^ t (1 + ‖x‖) ^ (-r)` is integrable for every Haar measure when `-d < t` (integrability at
`0`) and `t + d < r` (integrability at infinity). -/
theorem integrable_norm_rpow_mul_one_add_norm_rpow_neg {t r : ℝ}
    (ht : -(finrank ℝ E : ℝ) < t) (hr : t + finrank ℝ E < r) :
    Integrable (fun x : E ↦ ‖x‖ ^ t * (1 + ‖x‖) ^ (-r)) μ := by
  have hd : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 (finrank_pos (R := ℝ) (M := E)).ne'
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ t * (1 + ‖x‖) ^ (-r)) μ :=
    ((measurable_norm.pow_const t).mul
      ((measurable_const.add measurable_norm).pow_const (-r))).aestronglyMeasurable
  have hφ (x : E) : 0 ≤ ‖x‖ ^ t * (1 + ‖x‖) ^ (-r) := by positivity
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
  refine IntegrableOn.union ?_ ?_
  · -- Near `0` the weight is at most `‖x‖ ^ t`.
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -t) hd (by linarith)
      (ae_of_all _ fun x ↦ ?_) hmeas
    rw [Real.norm_of_nonneg (hφ x), neg_neg, one_mul]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith))
  · -- Away from `0`, `(1 + ‖x‖) / 2 ≤ ‖x‖ ≤ 1 + ‖x‖`, so `‖x‖ ^ t ≤ 2 ^ |t| (1 + ‖x‖) ^ t`.
    refine (((integrable_one_add_norm (μ := μ) (r := r - t) (by linarith)).const_mul
      (2 ^ |t|)).integrableOn).mono' hmeas.restrict
      ((ae_restrict_mem measurableSet_ball.compl).mono fun x hx ↦ ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    have hpos : 0 < 1 + ‖x‖ := by positivity
    have key : ‖x‖ ^ t ≤ 2 ^ |t| * (1 + ‖x‖) ^ t := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        exact (Real.rpow_le_rpow (norm_nonneg x) (by linarith) h).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two h))
      · calc ‖x‖ ^ t ≤ ((1 + ‖x‖) / 2) ^ t :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h
          _ = 2 ^ |t| * (1 + ‖x‖) ^ t := by
              rw [Real.div_rpow hpos.le zero_le_two, abs_of_nonpos h, Real.rpow_neg zero_le_two,
                div_eq_mul_inv, mul_comm]
    calc ‖‖x‖ ^ t * (1 + ‖x‖) ^ (-r)‖ = ‖x‖ ^ t * (1 + ‖x‖) ^ (-r) := Real.norm_of_nonneg (hφ x)
      _ ≤ 2 ^ |t| * (1 + ‖x‖) ^ t * (1 + ‖x‖) ^ (-r) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = 2 ^ |t| * (1 + ‖x‖) ^ (-(r - t)) := by
          rw [mul_assoc, ← Real.rpow_add hpos, neg_sub, sub_eq_add_neg]

end Scout4.Fractional

namespace Scout4.Fractional

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- The Schwartz decay bound `‖x‖ ^ t ‖f x‖ ≤ 2 ^ m S(f) ‖x‖ ^ t (1 + ‖x‖) ^ (-m)`, where `S` is
the supremum of the seminorms of index at most `(m, 0)`. -/
private theorem norm_rpow_mul_norm_le (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (f : 𝓢(E, F)) (t : ℝ) (m : ℕ) (x : E) :
    ‖x‖ ^ t * ‖f x‖ ≤ 2 ^ m * (Finset.Iic (m, 0)).sup (schwartzSeminormFamily 𝕜 E F) f *
      (‖x‖ ^ t * (1 + ‖x‖) ^ (-(m : ℝ))) := by
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have h := f.one_add_le_sup_seminorm_apply (𝕜 := 𝕜) (m := (m, 0)) le_rfl le_rfl x
  rw [norm_iteratedFDeriv_zero] at h
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  calc ‖x‖ ^ t * ‖f x‖ = ‖x‖ ^ t * ((1 + ‖x‖) ^ m * ‖f x‖) * ((1 + ‖x‖) ^ m)⁻¹ := by
        field_simp
    _ ≤ ‖x‖ ^ t * (2 ^ m * (Finset.Iic (m, 0)).sup (schwartzSeminormFamily 𝕜 E F) f) *
        ((1 + ‖x‖) ^ m)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) ?_
        positivity
    _ = _ := by ring

/-- **Integrability against a singular power weight.** For a Schwartz function `f` on a
finite-dimensional real normed space of dimension `d ≥ 1` and a real `t > -d`, the function
`‖x‖ ^ t ‖f x‖` is integrable for every Haar measure. -/
theorem integrable_norm_rpow_mul_norm_of_neg_finrank_lt (f : 𝓢(E, F)) {t : ℝ}
    (ht : -(finrank ℝ E : ℝ) < t) :
    Integrable (fun x ↦ ‖x‖ ^ t * ‖f x‖) μ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t + finrank ℝ E)
  refine ((Scout4.Fractional.integrable_norm_rpow_mul_one_add_norm_rpow_neg μ ht hm).const_mul
    (2 ^ m * (Finset.Iic (m, 0)).sup (schwartzSeminormFamily ℝ E F) f)).mono'
    ((measurable_norm.pow_const t).aestronglyMeasurable.mul
      f.continuous.norm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_rpow_mul_norm_le ℝ f t m x

/-- **Seminorm bound for the singular power weight.** For a real `t > -d`, the integral
`∫ ‖x‖ ^ t ‖f x‖ dμ` is bounded by a constant times a finite supremum of Schwartz seminorms of
`f`. -/
theorem exists_integral_norm_rpow_mul_norm_le (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {t : ℝ} (ht : -(finrank ℝ E : ℝ) < t) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(E, F),
      ∫ x, ‖x‖ ^ t * ‖f x‖ ∂μ ≤ C * s.sup (schwartzSeminormFamily 𝕜 E F) f := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t + finrank ℝ E)
  have hint := Scout4.Fractional.integrable_norm_rpow_mul_one_add_norm_rpow_neg μ ht hm
  refine ⟨Finset.Iic (m, 0), 2 ^ m * ∫ x, ‖x‖ ^ t * (1 + ‖x‖) ^ (-(m : ℝ)) ∂μ,
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ by positivity), fun f ↦ ?_⟩
  calc ∫ x, ‖x‖ ^ t * ‖f x‖ ∂μ
      ≤ ∫ x, 2 ^ m * (Finset.Iic (m, 0)).sup (schwartzSeminormFamily 𝕜 E F) f *
          (‖x‖ ^ t * (1 + ‖x‖) ^ (-(m : ℝ))) ∂μ :=
        integral_mono (integrable_norm_rpow_mul_norm_of_neg_finrank_lt μ f ht)
          (hint.const_mul _) fun x ↦ norm_rpow_mul_norm_le 𝕜 f t m x
    _ = _ := by rw [integral_const_mul]; ring

end Scout4.Fractional

end
open FourierTransform MeasureTheory
open scoped SchwartzMap

namespace Scout4.Fractional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The order-`s` Riesz derivative is the inverse Fourier transform of the Fourier transform
weighted by `(2 * Real.pi * ‖ξ‖) ^ s`. See `integrable_rieszDeriv_symbol_smul_fourier` for the
convergence range. The output is a function, not a Schwartz map. -/
noncomputable def rieszDeriv (f : 𝓢(E, ℂ)) (s : ℝ) : E → ℂ :=
  𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ)

/-- Evaluating the Riesz derivative at `x` evaluates the inverse Fourier transform of the
weighted transform at `x`. This theorem must stay out of the simp set so simplification preserves
the operator instead of expanding every application into the Fourier integral. -/
theorem rieszDeriv_apply (f : 𝓢(E, ℂ)) (s : ℝ) (x : E) :
    rieszDeriv f s x = 𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) x := by
  rw [rieszDeriv]

/-- The weighted Fourier transform defining `rieszDeriv` is integrable when the order is
strictly greater than minus the dimension. -/
theorem integrable_rieszDeriv_symbol_smul_fourier (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) := by
  have hc : 0 ≤ 2 * Real.pi := by positivity
  simp only [Real.mul_rpow hc (norm_nonneg _), mul_smul]
  apply Integrable.smul
  cases subsingleton_or_nontrivial E with
  | inr hE =>
    have hmeas : AEStronglyMeasurable (fun ξ ↦ ‖ξ‖ ^ s • 𝓕 f ξ) volume :=
      ((measurable_norm.pow_const s).smul (𝓕 f).continuous.measurable).aestronglyMeasurable
    apply (integrable_norm_iff hmeas).mp
    simpa only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume (𝓕 f) hs
  | inl hE =>
    have hdim : Module.finrank ℝ E = 0 := Module.finrank_eq_zero_of_subsingleton ℝ E
    have hs0 : 0 < s := by simpa [hdim] using hs
    have hzero : (fun ξ : E ↦ ‖ξ‖ ^ s • 𝓕 f ξ) = 0 := by
      funext ξ
      have hξ : ξ = 0 := Subsingleton.elim _ _
      simp only [hξ, norm_zero, Real.zero_rpow hs0.ne', zero_smul, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero E ℂ volume

/-- The order-zero Riesz derivative is the original Schwartz function. -/
theorem rieszDeriv_zero (f : 𝓢(E, ℂ)) : rieszDeriv f 0 = (f : E → ℂ) := by
  have h : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (0 : ℝ) • 𝓕 f ξ) =
      ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) := by
    funext ξ
    simp only [Real.rpow_zero, one_smul]
  funext x
  rw [rieszDeriv_apply, h, ← fourierInv_coe, fourierInv_fourier_eq]

end Scout4.Fractional
