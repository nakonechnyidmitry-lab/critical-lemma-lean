/- Ported to mathlib v4.34.0-rc2. Combined imports and sections. See source map in the accompanying catalog. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The ball average of an `Lᵖ` function (ported from TauCeti)

The **ball average** of `f` at scale `r` is `A_r f x = ⨍ y in ball x r, f y ∂μ`. For
`1 ≤ p < ∞` and an additive Haar measure `μ` on a proper normed additive group, with
`V = μ (ball 0 r)`:

* `‖A_r f x‖ ≤ V ^ (-1/p) ‖f‖_p` (`enorm_ballAverage_le`);
* `‖A_r f (x + e) - A_r f x‖ ≤ V ^ (-1/p) ‖f(· + e) - f‖_p`
  (`enorm_ballAverage_add_sub_ballAverage_le`, `uniformEquicontinuous_ballAverage`);
* `‖A_r f - f‖_p ≤ C` whenever `‖f(· + e) - f‖_p ≤ C` for all `e ∈ ball 0 r`
  (`eLpNorm_ballAverage_sub_le`).

These are the smoothing half of the Fréchet–Kolmogorov criterion
(`Sobolev/FrechetKolmogorov.lean`).

## References

H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Universitext,
Springer, New York, 2011, Theorem 4.26 and Lemma 4.3; H. Hanche-Olsen, H. Holden, *The
Kolmogorov–Riesz compactness theorem*, Expo. Math. 28 (2010), no. 4, 385–394.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Path: `TauCeti/MeasureTheory/Function/Lp/BallAverage.lean`
* Commit: 91f66a0514e6523efdccddb9e35fb82c96dd6405 (2026-09-24)
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: `enorm_setAverage_rpow_le`, `enorm_setAverage_le`, `ballAverage`, `ballAverage_apply`,
  `ballAverage_zero`, `ballAverage_congr_ae`, `ballAverage_eq_setAverage_ball_zero`,
  `ballAverage_comp_add`, `enorm_ballAverage_le`, `ballAverage_sub_ballAverage`,
  `enorm_ballAverage_add_sub_ballAverage_le`, `uniformEquicontinuous_ballAverage`,
  `ballAverage_sub_self`, `lintegral_enorm_setAverage_rpow_le`,
  `eLpNorm_ballAverage_sub_le_of_stronglyMeasurable`, `eLpNorm_ballAverage_sub_le`.
* Changes: ported from Lean v4.34.0-rc2 to Lean/Mathlib v4.30.0; namespace `TauCeti` →
  `TauCeti`; `ballAverage_add`,
  `ballAverage_sub`, `ballAverage_smul`, `ballAverage_const`, `continuous_ballAverage`,
  `eLpNorm_ballAverage_le`, `memLp_ballAverage` dropped (the last four depend on TauCeti's
  `Translation.lean`); module docstring shortened; proofs adapted where the older Mathlib lacks
  lemmas, via two new helpers `rpow_lintegral_enorm_le_measure_univ_rpow_mul` and
  `setAverage_sub'` (W. M. Feldman).
-/

@[expose] public noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

section SetAverage

variable {α F : Type*} [MeasurableSpace α] {mu : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : α → F} {p : ℝ≥0∞} {s : Set α}

omit [NormedSpace ℝ F] in
/-- Hölder's inequality against the constant `1`: `(∫⁻ ‖f‖)^q ≤ μ(univ)^(q-1) ∫⁻ ‖f‖^q` for
`q ≥ 1`. (Added in the port; TauCeti uses a later Mathlib lemma.) -/
theorem rpow_lintegral_enorm_le_measure_univ_rpow_mul {q : ℝ} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable f mu) :
    (∫⁻ y, ‖f y‖ₑ ∂mu) ^ q ≤ mu Set.univ ^ (q - 1) * ∫⁻ y, ‖f y‖ₑ ^ q ∂mu := by
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
  have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ one_pos hq hf
  simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.rpow_one, div_one] at h
  have h2 := ENNReal.rpow_le_rpow h hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, sub_mul, one_mul, one_div_mul_cancel hq0.ne',
    mul_comm] at h2
  exact h2

/-- The set average of a difference. (Added in the port; TauCeti uses a later Mathlib lemma.) -/
theorem setAverage_sub' {g : α → F} (hf : IntegrableOn f s mu) (hg : IntegrableOn g s mu) :
    ⨍ x in s, (f x - g x) ∂mu = (⨍ x in s, f x ∂mu) - ⨍ x in s, g x ∂mu := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hf hg, smul_sub]

/-- **Hölder's bound on an average**, in `∫⁻` form: the `q`-th power of the average of `f` over a
set `s` of finite positive measure is at most `(μ s)⁻¹` times the integral of `‖f‖ ^ q` over `s`.
The single factor `(μ s)⁻¹` is what survives after the `q`-th power of the normalization
`(μ s)⁻¹` cancels against the `(μ s) ^ (q - 1)` of Hölder's inequality. -/
theorem enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) (hf : AEStronglyMeasurable f mu)
    (hs0 : mu s ≠ 0) (hs : mu s ≠ ∞) :
    ‖⨍ y in s, f y ∂mu‖ₑ ^ q ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
  have h0 : ‖⨍ y in s, f y ∂mu‖ₑ ≤ (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ∂mu := by
    rw [setAverage_eq, enorm_smul]
    have hinv : ‖(mu.real s)⁻¹‖ₑ = (mu s)⁻¹ := by
      rw [Real.enorm_eq_ofReal (by positivity), measureReal_def, ← ENNReal.toReal_inv,
        ENNReal.ofReal_toReal (by simp [hs0])]
    rw [hinv]
    exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
  have hholder : (∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q ≤ mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
    have := rpow_lintegral_enorm_le_measure_univ_rpow_mul (mu := mu.restrict s) hq hf.restrict
    rwa [Measure.restrict_apply_univ] at this
  have hexp : -q + (q - 1) = (-1 : ℝ) := by ring
  calc ‖⨍ y in s, f y ∂mu‖ₑ ^ q
      ≤ ((mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q := ENNReal.rpow_le_rpow h0 hq0.le
    _ = (mu s)⁻¹ ^ q * (∫⁻ y in s, ‖f y‖ₑ ∂mu) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq0.le
    _ ≤ (mu s)⁻¹ ^ q * (mu s ^ (q - 1) * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu) := mul_le_mul' le_rfl hholder
    _ = (mu s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ^ q ∂mu := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hs0 hs,
          hexp, ENNReal.rpow_neg_one]

/-- **Hölder's bound on an average**: the average of `f` over a set `s` of finite positive
measure is at most `μ s ^ (-1/p)` times the `Lᵖ` seminorm of `f` on `s`. At `p = 1` this is the
bound by the average of `‖f‖`, and the volume factor sharpens as `p` grows because a larger
exponent controls the mass of `s` more efficiently. -/
theorem enorm_setAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : AEStronglyMeasurable f mu)
    (hs0 : mu s ≠ 0) (hs : mu s ≠ ∞) :
    ‖⨍ y in s, f y ∂mu‖ₑ ≤ mu s ^ (-(p.toReal)⁻¹) * eLpNorm f p (mu.restrict s) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hroot := ENNReal.rpow_le_rpow (enorm_setAverage_rpow_le (q := p.toReal) hq hf hs0 hs)
    (inv_pos.mpr hq0).le
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp', one_div]

end SetAverage

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {mu : Measure E} {f : E → F} {r : ℝ}

/-- The **ball average** of `f` at scale `r`: the mean of `f` over the ball of radius `r`
centred at the point. -/
def ballAverage (mu : Measure E) (r : ℝ) (f : E → F) (x : E) : F := ⨍ y in ball x r, f y ∂mu

/-- The defining equation of the ball average. -/
theorem ballAverage_apply (mu : Measure E) (r : ℝ) (f : E → F) (x : E) :
    ballAverage mu r f x = ⨍ y in ball x r, f y ∂mu := by rw [ballAverage]

/-- The ball average of the zero function is zero. -/
@[simp]
theorem ballAverage_zero (mu : Measure E) (r : ℝ) (x : E) :
    ballAverage mu r (0 : E → F) x = 0 :=
  average_zero (mu.restrict (ball x r))

/-- The ball average depends on `f` only through its almost-everywhere class. -/
theorem ballAverage_congr_ae [OpensMeasurableSpace E] {g : E → F} (h : f =ᵐ[mu] g) :
    ballAverage mu r f = ballAverage mu r g :=
  funext fun _ => setAverage_congr_fun measurableSet_ball (h.mono fun _ hx _ => hx)

end Defs

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : Measure E} [mu.IsAddHaarMeasure] {f : E → F}
  {r : ℝ}

/-- Recentring the ball at the origin: the ball average is the average of `f` over the
translates of the point by the vectors of the ball of radius `r`. -/
theorem ballAverage_eq_setAverage_ball_zero (x : E) :
    ballAverage mu r f x = ⨍ e in ball (0 : E) r, f (x + e) ∂mu := by
  have hset : ∀ e : E, (ball (0 : E) r).indicator (fun e => f (x + e)) e =
      (ball x r).indicator f (x + e) := by
    intro e
    by_cases he : e ∈ ball (0 : E) r
    · rw [indicator_of_mem he, indicator_of_mem (by simpa [dist_eq_norm] using he)]
    · rw [indicator_of_notMem he, indicator_of_notMem (by simpa [dist_eq_norm] using he)]
  rw [ballAverage_apply, setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center,
    ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  congr 1
  rw [integral_congr_ae (Filter.Eventually.of_forall hset), integral_add_left_eq_self]

/-- The ball average commutes with translation. -/
theorem ballAverage_comp_add (e x : E) :
    ballAverage mu r (fun y => f (y + e)) x = ballAverage mu r f (x + e) := by
  rw [ballAverage_eq_setAverage_ball_zero, ballAverage_eq_setAverage_ball_zero]
  exact setAverage_congr_fun measurableSet_ball
    (Filter.Eventually.of_forall fun y _ => by rw [add_right_comm])

end Translation

section Estimates

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {mu : Measure E} [mu.IsAddHaarMeasure] {f : E → F} {p : ℝ≥0∞} {r : ℝ}

omit [CompleteSpace F] in
/-- The `L^∞` bound on the ball average: it is controlled by the `Lᵖ` seminorm of `f`, at the
cost of the volume factor `μ (ball 0 r) ^ (-1/p)`, which blows up as `r → 0`. -/
theorem enorm_ballAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : AEStronglyMeasurable f mu)
    (hr : 0 < r) (x : E) :
    ‖ballAverage mu r f x‖ₑ ≤ mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) * eLpNorm f p mu := by
  have hball : mu (ball x r) = mu (ball (0 : E) r) := Measure.addHaar_ball_center mu x r
  rw [ballAverage_apply, ← hball]
  refine (enorm_setAverage_le hp hp' hf (by rw [hball]; exact (measure_ball_pos mu 0 hr).ne')
    (by rw [hball]; exact measure_ball_lt_top.ne)).trans ?_
  exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)

omit [CompleteSpace F] in
/-- The increment of the ball average is the ball average of the increment. -/
theorem ballAverage_sub_ballAverage (hp : 1 ≤ p) (hf : MemLp f p mu) (e x : E) :
    ballAverage mu r f (x + e) - ballAverage mu r f x =
      ballAverage mu r (fun y => f (y + e) - f y) x := by
  have : IsFiniteMeasure (mu.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hshift : MemLp (fun y => f (y + e)) p mu :=
    hf.comp_measurePreserving (measurePreserving_add_right mu e)
  rw [← ballAverage_comp_add, ballAverage_apply, ballAverage_apply, ballAverage_apply,
    setAverage_sub' ((hshift.restrict _).integrable hp) ((hf.restrict _).integrable hp)]

omit [CompleteSpace F] in
/-- **The equicontinuity estimate**: the ball average moves by at most the `Lᵖ` modulus of
continuity of `f` itself, up to the scale-dependent volume factor
`μ (ball 0 r) ^ (-1/p)`. Thus, at each fixed positive `r`, a family whose translates move
uniformly little in `Lᵖ` has uniformly equicontinuous ball averages. -/
theorem enorm_ballAverage_add_sub_ballAverage_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p mu)
    (hr : 0 < r) (e x : E) :
    ‖ballAverage mu r f (x + e) - ballAverage mu r f x‖ₑ ≤
      mu (ball (0 : E) r) ^ (-(p.toReal)⁻¹) * eLpNorm (fun y => f (y + e) - f y) p mu := by
  have hshift : MemLp (fun y => f (y + e)) p mu :=
    hf.comp_measurePreserving (measurePreserving_add_right mu e)
  rw [ballAverage_sub_ballAverage hp hf]
  exact enorm_ballAverage_le hp hp'
    (hshift.aestronglyMeasurable.sub hf.aestronglyMeasurable) hr x

omit [CompleteSpace F] in
/-- At a fixed positive scale, the ball averages of a family of `Lᵖ` functions whose translation
increments are uniformly small in `Lᵖ` form a uniformly equicontinuous family. -/
theorem uniformEquicontinuous_ballAverage {ι : Type*} {u : ι → E → F}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hu : ∀ i, MemLp (u i) p mu) (hr : 0 < r)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ i, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => u i (x + h) - u i x) p mu ≤ ε) :
    UniformEquicontinuous fun i => ballAverage mu r (u i) := by
  set V : ℝ≥0∞ := mu (ball (0 : E) r)
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hVinv : V ^ (p.toReal)⁻¹ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hVinvt : V ^ (p.toReal)⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hV0 hVt
  have hcancel : ∀ c : ℝ≥0∞, V ^ (-(p.toReal)⁻¹) * (c * V ^ (p.toReal)⁻¹) = c := fun c => by
    rw [ENNReal.rpow_neg, mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hVinv hVinvt, one_mul]
  rw [Metric.uniformEquicontinuous_iff]
  intro c hc
  obtain ⟨δ, hδ, hδS⟩ := htrans (ENNReal.ofReal (c / 2) * V ^ (p.toReal)⁻¹)
    (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' hVinv)
  refine ⟨δ, hδ, fun x y hxy i => ?_⟩
  have hyx : ‖y - x‖ < δ := by rwa [← dist_eq_norm, dist_comm]
  have hbound := enorm_ballAverage_add_sub_ballAverage_le (mu := mu) (r := r) hp hp' (hu i) hr
    (y - x) x
  rw [add_sub_cancel] at hbound
  have hb2 := hbound.trans (mul_le_mul' (le_refl (V ^ (-(p.toReal)⁻¹))) (hδS i _ hyx))
  rw [hcancel] at hb2
  have hb3 : ‖ballAverage mu r (u i) y - ballAverage mu r (u i) x‖ ≤ c / 2 := by
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hb2
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  linarith

/-- Writing the deviation of `f` from its ball average as an average of increments. -/
theorem ballAverage_sub_self (hp : 1 ≤ p) (hf : MemLp f p mu) (hr : 0 < r) (x : E) :
    ballAverage mu r f x - f x = ⨍ e in ball (0 : E) r, (f (x + e) - f x) ∂mu := by
  have : IsFiniteMeasure (mu.restrict (ball (0 : E) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hshift : MemLp (fun e => f (x + e)) p mu :=
    hf.comp_measurePreserving (measurePreserving_add_left mu x)
  rw [ballAverage_eq_setAverage_ball_zero]
  calc
    (⨍ e in ball (0 : E) r, f (x + e) ∂mu) - f x =
        (⨍ e in ball (0 : E) r, f (x + e) ∂mu) -
          ⨍ _e in ball (0 : E) r, f x ∂mu := by
      rw [setAverage_const (measure_ball_pos mu 0 hr).ne' measure_ball_lt_top.ne]
    _ = ⨍ e in ball (0 : E) r, (f (x + e) - f x) ∂mu := by
      exact (setAverage_sub' ((hshift.restrict _).integrable hp)
          (integrableOn_const measure_ball_lt_top.ne)).symm

omit [BorelSpace E] [CompleteSpace F] in
/-- The analytic core shared by the two `Lᵖ` estimates below: after Hölder's inequality in the
translation variable and Tonelli's theorem, an integral of averages over the ball of radius `r`
becomes an average, over the translations of size less than `r`, of integrals. -/
private theorem lintegral_enorm_setAverage_rpow_le {q : ℝ} (hq : 1 ≤ q) {G : E → E → F}
    (hG : StronglyMeasurable (Function.uncurry G)) (hr : 0 < r) :
    ∫⁻ x, ‖⨍ e in ball (0 : E) r, G x e ∂mu‖ₑ ^ q ∂mu ≤
      (mu (ball (0 : E) r))⁻¹ * ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖G x e‖ₑ ^ q ∂mu ∂mu := by
  have hV0 : mu (ball (0 : E) r) ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hjoint : Measurable fun z : E × E => ‖G z.1 z.2‖ₑ ^ q :=
    ENNReal.continuous_rpow_const.measurable.comp hG.enorm
  calc ∫⁻ x, ‖⨍ e in ball (0 : E) r, G x e ∂mu‖ₑ ^ q ∂mu
      ≤ ∫⁻ x, (mu (ball (0 : E) r))⁻¹ * ∫⁻ e in ball (0 : E) r, ‖G x e‖ₑ ^ q ∂mu ∂mu :=
        lintegral_mono fun x => enorm_setAverage_rpow_le hq
          (hG.comp_measurable measurable_prodMk_left).aestronglyMeasurable hV0
          measure_ball_lt_top.ne
    _ = (mu (ball (0 : E) r))⁻¹ *
          ∫⁻ x, ∫⁻ e in ball (0 : E) r, ‖G x e‖ₑ ^ q ∂mu ∂mu :=
        lintegral_const_mul' _ _ (by finiteness)
    _ = (mu (ball (0 : E) r))⁻¹ *
          ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖G x e‖ₑ ^ q ∂mu ∂mu := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]

/-- The `Lᵖ` approximation estimate for a strongly measurable representative. -/
private theorem eLpNorm_ballAverage_sub_le_of_stronglyMeasurable (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hfm : StronglyMeasurable f) (hf : MemLp f p mu) (hr : 0 < r) {C : ℝ≥0∞}
    (hC : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => f (y + e) - f y) p mu ≤ C) :
    eLpNorm (fun x => ballAverage mu r f x - f x) p mu ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : (0 : ℝ) < p.toReal := one_pos.trans_le hq
  have hV0 : mu (ball (0 : E) r) ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : mu (ball (0 : E) r) ≠ ∞ := measure_ball_lt_top.ne
  have hcore := lintegral_enorm_setAverage_rpow_le (mu := mu) (q := p.toReal) hq
    (G := fun x e => f (x + e) - f x)
    ((hfm.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hfm.comp_measurable measurable_fst)) hr
  simp only [← ballAverage_sub_self hp hf hr] at hcore
  -- Each slice of the exchanged integral is a translation increment of `f`.
  have hinner : ∀ e ∈ ball (0 : E) r,
      ∫⁻ x, ‖f (x + e) - f x‖ₑ ^ p.toReal ∂mu ≤ C ^ p.toReal := by
    intro e he
    have h := ENNReal.rpow_le_rpow (hC e he) hq0.le
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp',
      ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h
  have hmain : ∫⁻ x, ‖ballAverage mu r f x - f x‖ₑ ^ p.toReal ∂mu ≤ C ^ p.toReal := by
    refine hcore.trans ?_
    calc (mu (ball (0 : E) r))⁻¹ *
            ∫⁻ e in ball (0 : E) r, ∫⁻ x, ‖f (x + e) - f x‖ₑ ^ p.toReal ∂mu ∂mu
        ≤ (mu (ball (0 : E) r))⁻¹ * ∫⁻ _e in ball (0 : E) r, C ^ p.toReal ∂mu :=
          mul_le_mul' le_rfl
            (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hinner))
      _ = C ^ p.toReal := by
          rw [setLIntegral_const, ← mul_assoc, mul_comm (mu (ball (0 : E) r))⁻¹,
            mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
  calc (∫⁻ x, ‖ballAverage mu r f x - f x‖ₑ ^ p.toReal ∂mu) ^ (1 / p.toReal)
      ≤ (C ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hmain (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **The `Lᵖ` approximation estimate**: `f` is close to its ball average at scale `r` by no more
than the largest `Lᵖ` translation increment of `f` over translations of size less than `r`. This
is the half of the Fréchet--Kolmogorov criterion that pays for the smoothing: a family whose
translates move uniformly little in `Lᵖ` is uniformly close to the family of its ball
averages. -/
theorem eLpNorm_ballAverage_sub_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p mu) (hr : 0 < r)
    {C : ℝ≥0∞} (hC : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => f (y + e) - f y) p mu ≤ C) :
    eLpNorm (fun x => ballAverage mu r f x - f x) p mu ≤ C := by
  have hff' : f =ᵐ[mu] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  have hC' : ∀ e ∈ ball (0 : E) r, eLpNorm (fun y => hf.aestronglyMeasurable.mk f (y + e) -
      hf.aestronglyMeasurable.mk f y) p mu ≤ C := by
    intro e he
    have hae : (fun y => f (y + e) - f y) =ᵐ[mu]
        fun y => hf.aestronglyMeasurable.mk f (y + e) - hf.aestronglyMeasurable.mk f y :=
      Filter.EventuallyEq.sub
        ((measurePreserving_add_right mu e).quasiMeasurePreserving.ae_eq_comp hff') hff'
    rw [← eLpNorm_congr_ae hae]
    exact hC e he
  have hball : ballAverage mu r f = ballAverage mu r (hf.aestronglyMeasurable.mk f) :=
    ballAverage_congr_ae hff'
  have hgoal : (fun x => ballAverage mu r f x - f x) =ᵐ[mu]
      fun x => ballAverage mu r (hf.aestronglyMeasurable.mk f) x -
        hf.aestronglyMeasurable.mk f x := hff'.mono fun x hx => by simp only [hball, hx]
  rw [eLpNorm_congr_ae hgoal]
  exact eLpNorm_ballAverage_sub_le_of_stronglyMeasurable hp hp'
    hf.aestronglyMeasurable.stronglyMeasurable_mk (hf.ae_eq hff') hr hC'

end Estimates

end TauCeti


/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The Fréchet--Kolmogorov compactness criterion in `Lᵖ`

The **Fréchet--Kolmogorov** (or Kolmogorov--Riesz) theorem is the `Lᵖ` analogue of
Arzelà--Ascoli: it identifies the sets of `Lᵖ` functions that are relatively compact. This file
proves its sufficiency direction, for `1 ≤ p < ∞` and functions on a proper normed additive group
`E` carrying an additive Haar measure, with values in a finite-dimensional real normed space. A
family `S` of `Lᵖ` functions is totally bounded as soon as

* it is **bounded** in `Lᵖ`;
* its **translation increments are uniformly small**: for every `ε > 0` there is a `δ > 0` with
  `‖f(· + h) - f‖_p ≤ ε` for every `f ∈ S` and every `‖h‖ < δ`;
* it is **uniformly tight** in the sense of `MeasureTheory.UnifTight`.

Neither of the last two hypotheses can be dropped. On `ℝ`, the concentrating family
`n ^ (1/p) 1_{[0, 1/n]}` is bounded and tight but has translation increments of size of order one
at every scale, and the escaping family `f(· - n)` of translates of a single nonzero `f` is
bounded and has a translation-invariant modulus but is not tight; neither is totally bounded. The
`Lᵖ` bound is carried explicitly, as in the classical statements.

The tightness hypothesis is automatic for a family vanishing almost everywhere off a fixed bounded
set, which is the form
`TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl` records. This is the form
that Rellich--Kondrachov for `W^{1,p}_0(Ω)` consumes: extending by zero makes a function vanish off
`Ω`, and its translation increments are controlled by `‖h‖ ‖∇u‖_p` through
`TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient`. The `W^{1,p}(Ω)` clause of
Lane A.6 additionally needs an extension operator and boundary regularity.

## The proof

The two halves of the argument are already available. Smoothing is done by the **ball average**
`TauCeti.ballAverage`, whose four estimates are in
`TauCeti/MeasureTheory/Function/Lp/BallAverage.lean`: at a fixed scale `r` the ball averages of
the family are uniformly bounded (`TauCeti.enorm_ballAverage_le`), uniformly equicontinuous
(`TauCeti.enorm_ballAverage_add_sub_ballAverage_le`, packaged for a family as
`TauCeti.uniformEquicontinuous_ballAverage`) and, once `r` is smaller than the translation modulus
of the family at `ε`, uniformly within `ε` of the family itself
(`TauCeti.eLpNorm_ballAverage_sub_le`). Compactness of that smoothed family is
Mathlib's `BoundedContinuousFunction.arzela_ascoli`, applied after restricting the ball averages
to a large compact closed ball `K`.

Putting the two together, `‖f - f'‖_p` for `f'` the chosen approximant is split as the `Lᵖ`
seminorm over `K` plus the one over its complement. Off `K` tightness bounds each of `f` and `f'`
separately; on `K` the difference is compared with the difference of the two ball averages, which
is uniformly at most `η` there, and `μ K ^ (1/p) η` is made small by the choice of `η`.

## Main declarations

* `TauCeti.totallyBounded_of_comp_add_sub_of_unifTight`,
  `TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight`: the Fréchet--Kolmogorov criterion, in
  totally bounded and in relatively compact form.
* `TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`,
  `TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`: the criterion for a
  family vanishing almost everywhere off a fixed bounded set, in totally bounded and in relatively
  compact form.

## References

Lane A.6 of `TauCetiRoadmap/PDE/README.md`; H. Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Theorem 4.26 and Corollary 4.27; H. Hanche-Olsen, H. Holden,
*The Kolmogorov--Riesz compactness theorem*, Expo. Math. 28 (2010).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section ArzelaAscoli

variable {X F ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The finite uniform net on a compact set extracted from Arzelà--Ascoli. -/
private theorem exists_finite_approx_on_isCompact {K : Set X} (hK : IsCompact K)
    {g : ι → X → F} {C η : ℝ}
    (hC : ∀ i x, g i x ∈ closedBall (0 : F) C) (hequi : UniformEquicontinuous g) (hη : 0 < η) :
    ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, ∀ x ∈ K, dist (g i x) (g j x) ≤ η := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : ι → BoundedContinuousFunction K F := fun i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => g i x, (hequi.equicontinuous.continuous i).comp continuous_subtype_val⟩
  let 𝒜 : Set (BoundedContinuousFunction K F) := Set.range φ
  have hφcoe : ∀ i : ι, ⇑(φ i) = K.domRestrict (g i) := fun i => by
    rfl
  have hφequi : Equicontinuous fun i : ι => (φ i : K → F) := by
    rw [funext hφcoe]
    exact (equicontinuous_restrict_iff _).2 (hequi.equicontinuous.equicontinuousOn K)
  have h𝒜equi : Equicontinuous ((↑) : 𝒜 → K → F) := by
    rw [← Set.comp_rangeSplitting φ]
    exact hφequi.comp (Set.rangeSplitting φ)
  have h𝒜compact : IsCompact (closure 𝒜) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : F) C)
      (isCompact_closedBall _ _) 𝒜 (by
        intro q x hq
        obtain ⟨i, rfl⟩ := hq
        simpa only [φ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
          hC i x) h𝒜equi
  have h𝒜tb : TotallyBounded 𝒜 := h𝒜compact.totallyBounded.subset subset_closure
  obtain ⟨u, hu𝒜, hufin, hucover⟩ := h𝒜tb.exists_subset (dist_mem_uniformity hη)
  let _ : Finite u := hufin.to_subtype
  choose idx hidx using fun q : u => hu𝒜 q.2
  refine ⟨Set.range idx, Set.finite_range idx, fun i => ?_⟩
  obtain ⟨q, hqu, hiq⟩ : ∃ q ∈ u, dist (φ i) q < η := by
    simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using hucover (Set.mem_range_self i)
  let q' : u := ⟨q, hqu⟩
  refine ⟨idx q', Set.mem_range_self q', fun x hx => ?_⟩
  have hφdist : dist (φ i) (φ (idx q')) < η := by rw [hidx q']; exact hiq
  simpa only [φ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
    (BoundedContinuousFunction.dist_coe_le_dist (f := φ i) (g := φ (idx q'))
      ⟨x, hx⟩).trans hφdist.le

end ArzelaAscoli

section LpApproximation

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {mu : Measure α} {p : ℝ≥0∞}

/-- The comparison estimate used internally below: `f` and `f'` are approximated in `Lᵖ` by
`A` and `A'`, the approximants are uniformly close on `K`, and the original functions have small
`Lᵖ` tails off `K`. -/
private theorem eLpNorm_sub_le_of_approx_of_dist_bdd_on {K : Set α}
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hK : MeasurableSet K) {f f' A A' : α → F} {η : ℝ}
    (hf : AEStronglyMeasurable f mu) (hf' : AEStronglyMeasurable f' mu)
    (hA : AEStronglyMeasurable A mu) (hA' : AEStronglyMeasurable A' mu)
    (hη : 0 ≤ η) (hmid : ∀ x ∈ K, dist (A x) (A' x) ≤ η) :
    eLpNorm (f - f') p mu ≤
      eLpNorm (A - f) p mu +
        (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) +
        (eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu) := by
  have hsplit : (f - f' : α → F) = K.indicator (f - f') + Kᶜ.indicator (f - f') :=
    (Set.indicator_self_add_compl K _).symm
  have htail_sub : eLpNorm (Kᶜ.indicator (f - f')) p mu ≤
      eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu := by
    rw [Set.indicator_sub']
    exact eLpNorm_sub_le (hf.indicator hK.compl) (hf'.indicator hK.compl) hp
  have hnear : eLpNorm (K.indicator (f - f')) p mu ≤
      eLpNorm (A - f) p mu +
        (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) := by
    have hdecomp : K.indicator (f - f' : α → F) =
        K.indicator (f - A) + (K.indicator (A - A') + K.indicator (A' - f')) := by
      rw [← Set.indicator_add', ← Set.indicator_add']
      congr 1
      abel
    rw [hdecomp]
    refine (eLpNorm_add_le ((hf.sub hA).indicator hK)
      (((hA.sub hA').indicator hK).add ((hA'.sub hf').indicator hK)) hp).trans ?_
    refine add_le_add ?_ ((eLpNorm_add_le ((hA.sub hA').indicator hK)
      ((hA'.sub hf').indicator hK) hp).trans (add_le_add ?_ ?_))
    · refine (eLpNorm_indicator_le _).trans ?_
      rw [← neg_sub A f, eLpNorm_neg]
    · exact eLpNorm_indicator_sub_le_of_dist_bdd mu hp' hK hη hmid
    · exact eLpNorm_indicator_le _
  calc
    eLpNorm (f - f') p mu
        ≤ eLpNorm (K.indicator (f - f')) p mu + eLpNorm (Kᶜ.indicator (f - f')) p mu := by
          conv_lhs => rw [hsplit]
          exact eLpNorm_add_le ((hf.sub hf').indicator hK) ((hf.sub hf').indicator hK.compl) hp
    _ ≤ eLpNorm (A - f) p mu +
          (ENNReal.ofReal η * mu K ^ (1 / p.toReal) + eLpNorm (A' - f') p mu) +
          (eLpNorm (Kᶜ.indicator f) p mu + eLpNorm (Kᶜ.indicator f') p mu) :=
      add_le_add hnear htail_sub

/-- A small tail off `s`, a small approximation error, and a uniformly bounded approximant give a
small tail off `K` when `s \ K` has sufficiently small measure. -/
private theorem eLpNorm_indicator_compl_le_of_approx_of_bound
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {K s : Set α} (hK : MeasurableSet K)
    (hs : MeasurableSet s) {f A : α → F} (hf : AEStronglyMeasurable f mu)
    (hA : AEStronglyMeasurable A mu) {B ε : ℝ≥0∞} (hBt : B ≠ ∞)
    (htail : eLpNorm (sᶜ.indicator f) p mu ≤ ε) (happrox : eLpNorm (A - f) p mu ≤ ε)
    (hbound : ∀ x, A x ∈ closedBall (0 : F) B.toReal)
    (hsmall : B * mu (s ∩ Kᶜ) ^ (1 / p.toReal) ≤ ε) :
    eLpNorm (Kᶜ.indicator f) p mu ≤ ε + ε + ε := by
  have hsplit : Kᶜ.indicator f =
      (Kᶜ ∩ sᶜ).indicator f + (Kᶜ ∩ s).indicator f := by
    ext x
    by_cases hxK : x ∈ K <;> by_cases hxs : x ∈ s <;> simp [hxK, hxs]
  rw [hsplit]
  refine (eLpNorm_add_le (hf.indicator (hK.compl.inter hs.compl))
    (hf.indicator (hK.compl.inter hs)) hp).trans ?_
  have hfirst : eLpNorm ((Kᶜ ∩ sᶜ).indicator f) p mu ≤ ε :=
    (eLpNorm_mono_enorm fun x =>
      enorm_indicator_le_of_subset inter_subset_right _ x).trans htail
  have hsecond : eLpNorm ((Kᶜ ∩ s).indicator f) p mu ≤ ε + ε := by
    have hsplit' : (Kᶜ ∩ s).indicator f =
        (Kᶜ ∩ s).indicator (f - A) + (Kᶜ ∩ s).indicator A := by
      rw [← Set.indicator_add']
      congr 1
      abel
    rw [hsplit']
    refine (eLpNorm_add_le ((hf.sub hA).indicator (hK.compl.inter hs))
      (hA.indicator (hK.compl.inter hs)) hp).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_indicator_le _).trans ?_
      rw [← neg_sub A f, eLpNorm_neg]
      exact happrox
    · have hA' : eLpNorm ((Kᶜ ∩ s).indicator A) p mu ≤
          B * mu (s ∩ Kᶜ) ^ (1 / p.toReal) := by
        have hbound' := eLpNorm_indicator_sub_le_of_dist_bdd (p := p) mu hp'
          (hK.compl.inter hs) ENNReal.toReal_nonneg
          (c := B.toReal) (f := A) (g := 0) (fun x _ => by
            simpa only [mem_closedBall, Pi.zero_apply, dist_zero_right, dist_comm] using hbound x)
        simpa only [Pi.zero_apply, sub_zero, ENNReal.ofReal_toReal hBt, inter_comm] using hbound'
      exact hA'.trans hsmall
  calc
    eLpNorm ((Kᶜ ∩ sᶜ).indicator f) p mu +
        eLpNorm ((Kᶜ ∩ s).indicator f) p mu ≤ ε + (ε + ε) :=
      add_le_add hfirst hsecond
    _ = ε + ε + ε := by ac_rfl

end LpApproximation

section FrechetKolmogorov

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Fréchet--Kolmogorov compactness criterion.** For `1 ≤ p < ∞`, a family `S` of `Lᵖ`
functions is totally bounded as soon as it is bounded in `Lᵖ`, its translation increments are
uniformly small in `Lᵖ`, and it is uniformly tight in the sense of `MeasureTheory.UnifTight`.

Dropping either of the last two hypotheses breaks the conclusion: on `ℝ` the concentrating family
`n ^ (1/p) 1_{[0, 1/n]}` satisfies all but the smallness of translations, and the escaping family
`f(· - n)` of translates of a single nonzero `f` satisfies all but tightness, and neither is
totally bounded. -/
theorem totallyBounded_of_comp_add_sub_of_unifTight (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε)
    (htight : UnifTight (fun i : S => ⇑(i : Lp F p mu)) p mu) :
    TotallyBounded S := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε₁ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 16) := ENNReal.ofReal_pos.2 (by linarith)
  set ε₁ : ℝ≥0∞ := ENNReal.ofReal (ε / 16)
  obtain ⟨r, hr, hrS⟩ := htrans ε₁ hε₁
  obtain ⟨s, hmeasS, hmuS, htailS⟩ := htight.exists_measurableSet_indicator hε₁.ne'
  set V : ℝ≥0∞ := mu (ball (0 : E) r)
  -- The uniform `L^∞` bound on the ball averages of the family.
  set Bₑ : ℝ≥0∞ := V ^ (-(p.toReal)⁻¹) * M
  have hV0 : V ≠ 0 := (measure_ball_pos mu 0 hr).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hBₑt : Bₑ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt) hM
  have hgB : ∀ i : S, ∀ x : E,
      ballAverage mu r ⇑(i : Lp F p mu) x ∈ closedBall (0 : F) Bₑ.toReal := fun i x => by
    rw [mem_closedBall, dist_zero_right]
    have h := (enorm_ballAverage_le hp hp' (Lp.aestronglyMeasurable (i : Lp F p mu)) hr x).trans
      (mul_le_mul' le_rfl (hbdd _ i.2))
    simpa [Bₑ, V] using ENNReal.toReal_mono hBₑt h
  -- The uniform equicontinuity of the ball averages, at the fixed scale `r`.
  have hequi : UniformEquicontinuous fun i : S => ballAverage mu r ⇑(i : Lp F p mu) :=
    uniformEquicontinuous_ballAverage hp hp' (fun i => Lp.memLp (i : Lp F p mu)) hr
      fun c hc => by
        obtain ⟨δ, hδ, hδS⟩ := htrans c hc
        exact ⟨δ, hδ, fun i => hδS _ i.2⟩
  have hsmooth : ∀ g ∈ S, eLpNorm (ballAverage mu r ⇑g - ⇑g) p mu ≤ ε₁ := by
    intro g hg
    exact eLpNorm_ballAverage_sub_le hp hp' (Lp.memLp g) hr
      (fun e he => hrS g hg e (by simpa [dist_eq_norm] using he))
  -- A finite-measure tightness set has arbitrarily small intersection with the complement of a
  -- sufficiently large closed ball.
  let _ : IsFiniteMeasure (mu.restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hmuS⟩
  have hmeasure :
      Tendsto (fun R : ℝ => mu (s ∩ (closedBall (0 : E) R)ᶜ)) atTop (𝓝 0) := by
    have h := tendsto_measure_compl_closedBall_of_isTightMeasureSet
      (S := {mu.restrict s}) isTightMeasureSet_singleton (0 : E)
    simpa only [iSup_singleton, Measure.restrict_apply measurableSet_closedBall.compl,
      inter_comm] using h
  have hsmall : Tendsto
      (fun R : ℝ => Bₑ * mu (s ∩ (closedBall (0 : E) R)ᶜ) ^ (1 / p.toReal))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hBₑt (by positivity)).comp hmeasure
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hsmall).2 ε₁ hε₁).exists
  set K : Set E := closedBall (0 : E) R
  have hmeasK : MeasurableSet K := measurableSet_closedBall
  have hRS : ∀ f ∈ S,
      eLpNorm (Kᶜ.indicator ⇑f) p mu ≤ ε₁ + ε₁ + ε₁ := by
    intro f hf
    exact eLpNorm_indicator_compl_le_of_approx_of_bound hp hp' hmeasK hmeasS
      (Lp.aestronglyMeasurable f)
      ((hequi.equicontinuous.continuous ⟨f, hf⟩).aestronglyMeasurable) hBₑt
      (htailS ⟨f, hf⟩) (hsmooth f hf) (hgB ⟨f, hf⟩) hR.le
  -- The scale of the uniform approximation on `K`, calibrated by the measure of `K`.
  have hKt : mu K ≠ ∞ := measure_closedBall_lt_top.ne
  set W : ℝ≥0∞ := mu K ^ (1 / p.toReal)
  have hWt : W ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKt).ne
  have hWnn : (0 : ℝ) ≤ W.toReal := ENNReal.toReal_nonneg
  set η : ℝ := ε / (4 * (W.toReal + 1)) with hηdef
  have hη : 0 < η := by
    rw [hηdef]; positivity
  have hWη : ENNReal.ofReal η * W ≤ ENNReal.ofReal (ε / 4) := by
    have hkey : W.toReal * η ≤ ε / 4 := by
      have hstep : (W.toReal + 1) * η = ε / 4 := by
        rw [hηdef]; field_simp
      nlinarith [hη.le]
    calc ENNReal.ofReal η * W = ENNReal.ofReal (W.toReal * η) := by
          rw [ENNReal.ofReal_mul hWnn, ENNReal.ofReal_toReal hWt, mul_comm]
      _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hkey
  -- Arzelà--Ascoli supplies a finite uniform net for the restricted ball averages.
  obtain ⟨t, htfin, ht⟩ := exists_finite_approx_on_isCompact
    (isCompact_closedBall (0 : E) R) hgB hequi hη
  refine ⟨Subtype.val '' t, htfin.image (fun i : S => (i : Lp F p mu)), fun f hf => ?_⟩
  obtain ⟨j, hjt, hmid⟩ := ht ⟨f, hf⟩
  refine mem_iUnion₂.2 ⟨(j : Lp F p mu), ⟨j, hjt, rfl⟩, ?_⟩
  set f' : Lp F p mu := (j : Lp F p mu)
  set A : E → F := ballAverage mu r ⇑f
  set A' : E → F := ballAverage mu r ⇑f'
  have hfm : AEStronglyMeasurable (⇑f) mu := Lp.aestronglyMeasurable f
  have hf'm : AEStronglyMeasurable (⇑f') mu := Lp.aestronglyMeasurable f'
  have hAm : AEStronglyMeasurable A mu :=
    (hequi.equicontinuous.continuous ⟨f, hf⟩).aestronglyMeasurable
  have hA'm : AEStronglyMeasurable A' mu :=
    (hequi.equicontinuous.continuous j).aestronglyMeasurable
  -- The three estimates: smoothing, uniform approximation on `K`, and tightness off `K`.
  have hmain : eLpNorm (⇑f - ⇑f') p mu ≤ ENNReal.ofReal (3 * ε / 4) := by
    calc eLpNorm (⇑f - ⇑f') p mu
        ≤ eLpNorm (A - ⇑f) p mu +
            (ENNReal.ofReal η * W + eLpNorm (A' - ⇑f') p mu) +
            (eLpNorm (Kᶜ.indicator ⇑f) p mu + eLpNorm (Kᶜ.indicator ⇑f') p mu) :=
          eLpNorm_sub_le_of_approx_of_dist_bdd_on hp hp' hmeasK hfm hf'm hAm hA'm hη.le hmid
      _ ≤ ε₁ + (ENNReal.ofReal (ε / 4) + ε₁) +
            ((ε₁ + ε₁ + ε₁) + (ε₁ + ε₁ + ε₁)) := by
          exact add_le_add
            (add_le_add (by simpa only [A] using hsmooth f hf)
              (add_le_add hWη (by simpa only [A', f'] using hsmooth (j : Lp F p mu) j.2)))
            (add_le_add (hRS f hf) (by simpa only [f'] using hRS (j : Lp F p mu) j.2))
      _ = ENNReal.ofReal (3 * ε / 4) := by
          simp (disch := positivity) only [ε₁, ← ENNReal.ofReal_add]
          congr 1
          ring
  rw [mem_ball, Lp.dist_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- **Relative compactness in `Lᵖ` under the Fréchet--Kolmogorov hypotheses**: the closure of an
`Lᵖ`-bounded, uniformly tight family whose translation increments are uniformly small in `Lᵖ` is
compact. This is the relative-compactness form of
`TauCeti.totallyBounded_of_comp_add_sub_of_unifTight`. -/
theorem isCompact_closure_of_comp_add_sub_of_unifTight (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)} {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε)
    (htight : UnifTight (fun i : S => ⇑(i : Lp F p mu)) p mu) :
    IsCompact (closure S) :=
  ((totallyBounded_of_comp_add_sub_of_unifTight hp' hM hbdd htrans
    htight).closure).isCompact_of_isClosed isClosed_closure

/-- **The Fréchet--Kolmogorov criterion for a family vanishing almost everywhere off a fixed bounded
set**, the form that Rellich--Kondrachov for `W^{1,p}_0(Ω)` consumes. For such functions the
tightness hypothesis is automatic, so an `Lᵖ`-bounded family whose translation increments are
uniformly small in `Lᵖ` is totally bounded. -/
theorem totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)}
    {s : Set E} (hs : Bornology.IsBounded s) (hsupp : ∀ f ∈ S, ∀ᵐ x ∂mu, x ∉ s → f x = 0)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε) :
    TotallyBounded S := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine totallyBounded_of_comp_add_sub_of_unifTight hp' hM hbdd htrans ?_
  intro ε _
  refine ⟨closedBall (0 : E) R, measure_closedBall_lt_top.ne, fun f => ?_⟩
  have h0 : (closedBall (0 : E) R)ᶜ.indicator ⇑(f : Lp F p mu) =ᵐ[mu] 0 := by
    filter_upwards [hsupp (f : Lp F p mu) f.2] with x hx
    by_cases hxK : x ∈ (closedBall (0 : E) R)ᶜ
    · rw [Set.indicator_of_mem hxK, Pi.zero_apply, hx fun hxs => hxK (hR hxs)]
    · rw [Set.indicator_of_notMem hxK, Pi.zero_apply]
  rw [eLpNorm_congr_ae h0, eLpNorm_zero]
  exact zero_le

/-- **Relative compactness in `Lᵖ` of a family vanishing almost everywhere off a fixed bounded
set** whose translation increments are uniformly small: the closure of such an `Lᵖ`-bounded
family is compact. This is the shape in which a compact embedding theorem is stated. -/
theorem isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl (hp' : p ≠ ∞)
    {S : Set (Lp F p mu)}
    {s : Set E} (hs : Bornology.IsBounded s) (hsupp : ∀ f ∈ S, ∀ᵐ x ∂mu, x ∉ s → f x = 0)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbdd : ∀ f ∈ S, eLpNorm f p mu ≤ M)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p mu ≤ ε) :
    IsCompact (closure S) :=
  ((totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl hp' hs hsupp hM hbdd
    htrans).closure).isCompact_of_isClosed isClosed_closure

end FrechetKolmogorov

end TauCeti
