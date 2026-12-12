/-
SPDX-License-Identifier: Apache-2.0
Backport of parts of RieszKernel.lean and RpowLaplace.lean to Lean 4.34.0-rc2.
Modified imports, namespaces, local integrability argument and API usage. See NOTICE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-
SPDX-License-Identifier: Apache-2.0
Derived from Lean-FunctionSpaces and mathlib4. Modified for Lean 4.34.0-rc2.
Adaptations include namespacing, older measurability APIs and RCLike scalar generality.
See NOTICE for commit pins, copyright and modifications. Preserve LICENSE and NOTICE.
-/
section
open Filter intervalIntegral Set Real MeasureTheory
open scoped Nat Topology Real
/- Adapted from mathlib4 PR 44677, lines 546–582. See NOTICE. -/
namespace Scout4.Beta

private lemma ofReal_rpow_mul_one_sub_rpow {a b x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) =
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
  push_cast
  rfl

theorem ofReal_integral_rpow_mul_one_sub_rpow (a b : ℝ) :
    ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) =
      Complex.betaIntegral a b := by
  rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact ofReal_rpow_mul_one_sub_rpow hx

/-- The real Beta integral: for `0 < a` and `0 < b`,
`∫ x in 0..1, x ^ (a - 1) * (1 - x) ^ (b - 1) = Γ(a) Γ(b) / Γ(a + b)`. -/
theorem integral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) = Gamma a * Gamma b / Gamma (a + b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div a b (by simpa) (by simpa)
  rw [← ofReal_integral_rpow_mul_one_sub_rpow, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem intervalIntegrable_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)).norm
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioc
  dsimp only
  rw [← ofReal_rpow_mul_one_sub_rpow (Ioc_subset_Icc_self hx), Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_nonneg.2 hx.2) _))]

end Scout4.Beta
end
section
open Set Function Metric MeasurableSpace intervalIntegral
open scoped Pointwise ENNReal NNReal

local notation "dim" => Module.finrank ℝ

noncomputable section
open MeasureTheory
/- Adapted from mathlib4 PR 43904, lines 328–361. See NOTICE. -/
namespace Scout4.Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Nontrivial E] (μ : Measure E) [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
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

end Scout4.Polar
end
end
section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


open scoped ENNReal NNReal

open MeasureTheory
namespace Scout4.Kernel
variable {𝕜 : Type*} [RCLike 𝕜]

/-- `L_p` norms through `L_p` integrals: `‖g‖_p^p = ∫ ‖g‖^p` for `0 < p < ∞` and every
almost everywhere strongly measurable `g` with values in a space with an extended norm, such as
`𝕜` or `[0, ∞]`. This is Mathlib's `eLpNorm_nnreal_pow_eq_lintegral`, with the exponent given in
`[0, ∞]` instead of `[0, ∞)`. -/
theorem eLpNorm_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {g : α → ε} (_hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm g p μ ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
  lift p to ℝ≥0 using hp
  exact eLpNorm_nnreal_pow_eq_lintegral (by exact_mod_cast hp0)

/-- `‖g‖_p^p = ∫ g^p` for `0 < p < ∞` and `g : α → [0, ∞]` measurable: the case `[0, ∞]` of
`MeasureTheory.eLpNorm_rpow_eq`, with `‖g(x)‖ₑ = g(x)`. -/
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm g p μ ^ p.toReal = ∫⁻ x, g x ^ p.toReal ∂μ := by
  simpa only [enorm_eq_self] using eLpNorm_rpow_eq hg.aestronglyMeasurable hp0 hp

/-- **The `L_p` norm through the integral of the `p`-th power, as an inequality**: for
`0 < p < ∞`, every `B ∈ [0, ∞]` and every almost everywhere strongly measurable `g` with values
in a space with an extended norm, `∫ ‖g‖^p ≤ B^p` gives `‖g‖_p ≤ B`. This is
`MeasureTheory.eLpNorm_rpow_eq` combined with the monotonicity of `t ↦ t^p`. -/
theorem eLpNorm_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {g : α → ε}
    (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {B : ℝ≥0∞}
    (h : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ ≤ B ^ p.toReal) : eLpNorm g p μ ≤ B := by
  rw [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp0 hp), eLpNorm_rpow_eq hg hp0 hp]
  exact h

/-- `L_2` norms through integrals of squares: `∫ ‖g‖² = ‖g‖_2²` for every almost everywhere
strongly measurable `g` with values in a space with an extended norm. This is Mathlib's
`eLpNorm_nnreal_pow_eq_lintegral` for `p = 2`, with natural-number powers in place of real
powers. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {g : α → ε}
    (_hg : AEStronglyMeasurable g μ) : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := g) (μ := μ) two_ne_zero).symm

/-- **From integrals of powers to `L_p` norms, for two measure spaces**: if
`∫ ‖F‖^p dν ≤ C ∫ ‖G‖^p dμ` for `0 < p < ∞` and almost everywhere strongly measurable `F`, `G`,
then `‖F‖_{L_p(ν)} ≤ C^(1/p) ‖G‖_{L_p(μ)}`: take `p`-th roots in `MeasureTheory.eLpNorm_rpow_eq`. -/
theorem eLpNorm_le_rpow_mul_of_lintegral_enorm_le {α α' : Type*} [MeasurableSpace α]
    [MeasurableSpace α'] {μ : Measure α} {ν : Measure α'} {ε ε' : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {F : α' → ε} {G : α → ε'} (hF : AEStronglyMeasurable F ν)
    (hG : AEStronglyMeasurable G μ) {C : ℝ≥0∞}
    (h : ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂ν ≤ C * ∫⁻ x, ‖G x‖ₑ ^ p.toReal ∂μ) :
    eLpNorm F p ν ≤ C ^ (1 / p.toReal) * eLpNorm G p μ := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, one_div,
    ENNReal.rpow_inv_rpow hr.ne', eLpNorm_rpow_eq hF hp0 hp, eLpNorm_rpow_eq hG hp0 hp]
  exact h

/-- **From integrals of powers to `L_p` norms**: if `∫ F^p ≤ C ∫ G^p` for `0 < p < ∞` and
almost everywhere measurable `F, G : α → [0, ∞]`, then `‖F‖_p ≤ C^(1/p) ‖G‖_p`: the case
`[0, ∞]` of `MeasureTheory.eLpNorm_le_rpow_mul_of_lintegral_enorm_le`, with `‖F(x)‖ₑ = F(x)`. -/
theorem eLpNorm_le_rpow_mul_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hG : AEMeasurable G μ) {C : ℝ≥0∞}
    (h : ∫⁻ x, F x ^ p.toReal ∂μ ≤ C * ∫⁻ x, G x ^ p.toReal ∂μ) :
    eLpNorm F p μ ≤ C ^ (1 / p.toReal) * eLpNorm G p μ :=
  eLpNorm_le_rpow_mul_of_lintegral_enorm_le hp0 hp hF.aestronglyMeasurable
    hG.aestronglyMeasurable (by simpa only [enorm_eq_self] using h)

end Scout4.Kernel

end
section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


open scoped ENNReal Convolution

open MeasureTheory
namespace Scout4.Kernel
variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The weighted Jensen inequality -/

/-- **Weighted Jensen inequality**: for `1 ≤ p` and nonnegative `a`, `g`,
`(∫ a g)^p ≤ (∫ a)^(p-1) ∫ a g^p`. This is Hölder's inequality for the measure `a dμ`: split
`a g = a^(1/q) (a^(1/p) g)` with the conjugate exponent `q` (Mathlib's
`ENNReal.lintegral_mul_le_Lp_mul_Lq`). -/
theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) {a g : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hg : AEMeasurable g μ) :
    (∫⁻ y, a y * g y ∂μ) ^ p ≤ (∫⁻ y, a y ∂μ) ^ (p - 1) * ∫⁻ y, a y * g y ^ p ∂μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / q + 1 / p = 1 := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hsplit : ∀ y, a y * g y = a y ^ (1 / q) * (a y ^ (1 / p) * g y) := fun y => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm (ha.pow_const (1 / q))
    ((ha.pow_const (1 / p)).mul hg)
  have h1 : ∀ y, (a y ^ (1 / q)) ^ q = a y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have h2 : ∀ y, (a y ^ (1 / p) * g y) ^ p = a y * g y ^ p := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  simp only [Pi.mul_apply, h1, h2] at hH
  have hexp : 1 / q * p = p - 1 := by
    have h : 1 / q = 1 - 1 / p := by linarith
    rw [h]
    field_simp
  calc (∫⁻ y, a y * g y ∂μ) ^ p
      = (∫⁻ y, a y ^ (1 / q) * (a y ^ (1 / p) * g y) ∂μ) ^ p := by
        rw [lintegral_congr fun y => hsplit y]
    _ ≤ ((∫⁻ y, a y ∂μ) ^ (1 / q) * (∫⁻ y, a y * g y ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = (∫⁻ y, a y ∂μ) ^ (p - 1) * ∫⁻ y, a y * g y ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hexp]

/-- **Young's inequality for kernels**, for nonnegative functions: for `1 ≤ q`, s-finite measures
`μ` on `X` and `ν` on `Y`, an almost everywhere measurable `a : Y → [0, ∞]` and a jointly almost
everywhere measurable `κ : X × Y → [0, ∞]` with `∫ κ(x, y)^q dμ(x) ≤ C` for every `y`,
`∫ (∫ a(y) κ(x, y) dν(y))^q dμ(x) ≤ (∫ a dν)^q C`. By the weighted Jensen inequality the inner
power is at most `(∫ a)^(q-1) ∫ a(y) κ(x, y)^q dν(y)`, and Tonelli's theorem gives
`(∫ a)^(q-1) ∫ a(y) C dν(y)`. -/
theorem lintegral_rpow_lintegral_kernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {q : ℝ} (hq1 : 1 ≤ q)
    {a : Y → ℝ≥0∞} (ha : AEMeasurable a ν) {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ y, ∫⁻ x, K x y ^ q ∂μ ≤ C) :
    ∫⁻ x, (∫⁻ y, a y * K x y ∂ν) ^ q ∂μ ≤ (∫⁻ y, a y ∂ν) ^ q * C := by
  have hprod : AEMeasurable (Function.uncurry fun x y => a y * K x y ^ q) (μ.prod ν) :=
    ha.comp_snd.mul (hK.pow_const q)
  have hx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hy : ∀ᵐ y ∂ν, AEMeasurable (fun x => K x y ^ q) μ :=
    hK.prod_swap.aestronglyMeasurable.prodMk_left.mono fun y hy => hy.aemeasurable.pow_const q
  calc ∫⁻ x, (∫⁻ y, a y * K x y ∂ν) ^ q ∂μ
      ≤ ∫⁻ x, (∫⁻ y, a y ∂ν) ^ (q - 1) * ∫⁻ y, a y * K x y ^ q ∂ν ∂μ :=
        lintegral_mono_ae (hx.mono fun x hx => lintegral_mul_rpow_le hq1 ha hx)
    _ = (∫⁻ y, a y ∂ν) ^ (q - 1) * ∫⁻ x, ∫⁻ y, a y * K x y ^ q ∂ν ∂μ :=
        lintegral_const_mul'' _ hprod.lintegral_prod_right'
    _ = (∫⁻ y, a y ∂ν) ^ (q - 1) * ∫⁻ y, ∫⁻ x, a y * K x y ^ q ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hprod]
    _ ≤ (∫⁻ y, a y ∂ν) ^ (q - 1) * ∫⁻ y, a y * C ∂ν := by
        gcongr 1
        refine lintegral_mono_ae (hy.mono fun y hy => ?_)
        rw [lintegral_const_mul'' _ hy]
        gcongr
        exact hC y
    _ = (∫⁻ y, a y ∂ν) ^ q * C := by
        rw [lintegral_mul_const'' _ ha, ← mul_assoc]
        congr 1
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

/-! ### Young's inequality -/

section Young

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-- **The integral form of Young's inequality** for nonnegative functions: for `1 ≤ q`,
`∫ (∫ a(y) b(x - y) dy)^q dx ≤ (∫ a)^q ∫ b^q`. This is the kernel form
`Scout4.Kernel.lintegral_rpow_lintegral_kernel_le` for `κ(x, y) = b(x - y)`, since
`∫ b(x - y)^q dx = ∫ b^q` by the invariance of `μ`. -/
theorem lintegral_rpow_lintegral_mul_le {q : ℝ} (hq1 : 1 ≤ q) {a b : G → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ q ∂μ ≤ (∫⁻ y, a y ∂μ) ^ q * ∫⁻ x, b x ^ q ∂μ :=
  lintegral_rpow_lintegral_kernel_le hq1 ha (K := fun x y => b (x - y))
    (hb.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant μ μ))
    fun y => (lintegral_sub_right_eq_self (fun x => b x ^ q) y).le

/-- The integrand of `x ↦ ∫ |κ(y)| |f(x - y)|^q dy` is measurable on the product. -/
theorem aemeasurable_kernel_rpow {K f : G → 𝕜} (hK : AEStronglyMeasurable K μ)
    (hf : AEStronglyMeasurable f μ) (q : ℝ) :
    AEMeasurable (Function.uncurry fun x y => ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ q) (μ.prod μ) :=
  hK.enorm.comp_snd.mul ((hf.enorm.pow_const q).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_of_right_invariant μ μ))

/-- The function `x ↦ ∫ |κ(y)| |f(x - y)| dy` is measurable. -/
theorem aemeasurable_lintegral_kernel {K f : G → 𝕜} (hK : AEStronglyMeasurable K μ)
    (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun x => ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ) μ := by
  have h := (aemeasurable_kernel_rpow hK hf 1).lintegral_prod_right'
  simpa only [ENNReal.rpow_one, Function.uncurry_apply_pair] using h

/-- **The integral form of Young's inequality**: for `1 ≤ p < ∞`,
`∫ (∫ |κ(y)| |f(x - y)| dy)^p dx ≤ (‖κ‖_1 ‖f‖_p)^p`. -/
theorem lintegral_rpow_lintegral_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K f : G → 𝕜}
    (hK : AEStronglyMeasurable K μ) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ) ^ p.toReal ∂μ ≤
      (eLpNorm K 1 μ * eLpNorm f p μ) ^ p.toReal := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp hp1
    rwa [ENNReal.toReal_one] at h
  refine (lintegral_rpow_lintegral_mul_le hq1 hK.enorm hf.enorm).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_rpow_eq hf hp0 hp]

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The pointwise bound `|(κ ⋆ f)(x)| ≤ ∫ |κ(y)| |f(x - y)| dy`. -/
theorem enorm_convolution_le_lintegral (K f : G → 𝕜) (x : G) :
    ‖(K ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] f) x‖ₑ ≤ ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun y => enorm_mul _ _

/-- **Young's inequality** for an integrable kernel on a measurable group:
`‖κ ⋆ f‖_p ≤ ‖κ‖_1 ‖f‖_p`, `1 ≤ p < ∞`. -/
theorem eLpNorm_convolution_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K f : G → 𝕜}
    (hK : AEStronglyMeasurable K μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (K ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] f) p μ ≤ eLpNorm K 1 μ * eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine eLpNorm_le_of_lintegral_le
    (hK.convolution_integrand (ContinuousLinearMap.mul 𝕜 𝕜) hf).integral_prod_right' hp0 hp ?_
  exact (lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_convolution_le_lintegral K f x)
    hq.le).trans (lintegral_rpow_lintegral_le hp1 hp hK hf)

/-- The convolution of an integrable kernel with an `L_p` function is in `L_p`. -/
theorem memLp_convolution {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K f : G → 𝕜}
    (hK : Integrable K μ) (hf : MemLp f p μ) :
    MemLp (K ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] f) p μ :=
  ⟨(hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul 𝕜 𝕜) hf.aestronglyMeasurable).integral_prod_right',
  lt_top_iff_ne_top.2 (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (memLp_one_iff_integrable.2 hK).eLpNorm_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_convolution_le hp1 hp hK.aestronglyMeasurable hf.aestronglyMeasurable))⟩

/-- **The convolution integral converges absolutely almost everywhere** for an integrable
kernel and `f ∈ L_p`, `1 ≤ p < ∞`: the integral form of Young's inequality is finite. -/
theorem ae_convolutionExistsAt {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K f : G → 𝕜}
    (hK : Integrable K μ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt K f x (ContinuousLinearMap.mul 𝕜 𝕜) μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hK1 : eLpNorm K 1 μ ≠ ∞ := (memLp_one_iff_integrable.2 hK).eLpNorm_ne_top
  have hfin : ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ) ^ p.toReal ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.mul_ne_top hK1
      hf.eLpNorm_ne_top))
      (lintegral_rpow_lintegral_le hp1 hp hK.aestronglyMeasurable hf.aestronglyMeasurable)
  have hmeas : AEMeasurable (fun x => (∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ) ^ p.toReal) μ :=
    (aemeasurable_lintegral_kernel hK.aestronglyMeasurable hf.aestronglyMeasurable).pow_const _
  filter_upwards [ae_lt_top' hmeas hfin] with x hx
  have hx' : ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ∂μ < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hq] at hx
    exact lt_irrefl _ hx
  refine ⟨hK.aestronglyMeasurable.convolution_integrand_snd (ContinuousLinearMap.mul 𝕜 𝕜)
    hf.aestronglyMeasurable x, ?_⟩
  simpa [HasFiniteIntegral, enorm_mul] using hx'

end Young

/-! ### Weighted averages -/

section Average

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]

/-- **Weighted averages in `L_p`** (Minkowski's integral inequality, in the form of the weighted
Jensen inequality): for `1 ≤ p < ∞`, a weight `Φ` on `β` and a jointly measurable `G`,
`‖∫ Φ(z) G(·, z) dν(z)‖_p^p ≤ ‖Φ‖_1^(p-1) ∫ |Φ(z)| ‖G(·, z)‖_p^p dν(z)`. -/
theorem eLpNorm_integral_kernel_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Φ : β → 𝕜}
    (hΦ : AEStronglyMeasurable Φ ν) {G : α → β → 𝕜} (hG : Measurable (Function.uncurry G)) :
    eLpNorm (fun x => ∫ z, Φ z * G x z ∂ν) p μ ^ p.toReal ≤
      (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
        ∫⁻ z, ‖Φ z‖ₑ * eLpNorm (fun x => G x z) p μ ^ p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp hp1
    rwa [ENNReal.toReal_one] at h
  have hprod : AEMeasurable (Function.uncurry fun x z => ‖Φ z‖ₑ * ‖G x z‖ₑ ^ p.toReal)
      (μ.prod ν) :=
    hΦ.enorm.comp_snd.mul (hG.enorm.pow_const _).aemeasurable
  have hint : AEStronglyMeasurable (fun x => ∫ z, Φ z * G x z ∂ν) μ :=
    (hΦ.comp_snd.mul hG.aestronglyMeasurable).integral_prod_right'
  rw [eLpNorm_rpow_eq hint hp0 hp]
  calc ∫⁻ x, ‖∫ z, Φ z * G x z ∂ν‖ₑ ^ p.toReal ∂μ
      ≤ ∫⁻ x, (∫⁻ z, ‖Φ z‖ₑ * ‖G x z‖ₑ ∂ν) ^ p.toReal ∂μ := lintegral_mono fun x => by
        refine ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans_eq ?_) hq.le
        simp_rw [enorm_mul]
    _ ≤ ∫⁻ x, (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
          ∫⁻ z, ‖Φ z‖ₑ * ‖G x z‖ₑ ^ p.toReal ∂ν ∂μ :=
        lintegral_mono fun x => lintegral_mul_rpow_le hq1 hΦ.enorm
          (hG.comp measurable_prodMk_left).enorm.aemeasurable
    _ = (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
          ∫⁻ x, ∫⁻ z, ‖Φ z‖ₑ * ‖G x z‖ₑ ^ p.toReal ∂ν ∂μ :=
        lintegral_const_mul'' _ hprod.lintegral_prod_right'
    _ = (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
          ∫⁻ z, ∫⁻ x, ‖Φ z‖ₑ * ‖G x z‖ₑ ^ p.toReal ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hprod]
    _ = (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
          ∫⁻ z, ‖Φ z‖ₑ * eLpNorm (fun x => G x z) p μ ^ p.toReal ∂ν := by
        congr 1
        refine lintegral_congr fun z => ?_
        have hGz : AEStronglyMeasurable (fun x => G x z) μ :=
          (hG.comp measurable_prodMk_right).aestronglyMeasurable
        rw [lintegral_const_mul' _ _ enorm_ne_top, eLpNorm_rpow_eq hGz hp0 hp]

/-- **Weighted averages of uniformly bounded functions**: if `‖G(·, z)‖_p ≤ M` for every `z` with
`Φ(z) ≠ 0` and `0 < ‖Φ‖_1 < ∞`, then `‖∫ Φ(z) G(·, z) dν(z)‖_p ≤ ‖Φ‖_1 M`
(`MeasureTheory.eLpNorm_integral_kernel_le`). -/
theorem eLpNorm_integral_kernel_le_of_bound {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Φ : β → 𝕜}
    (hΦ : AEStronglyMeasurable Φ ν) (hΦ0 : ∫⁻ z, ‖Φ z‖ₑ ∂ν ≠ 0) (hΦt : ∫⁻ z, ‖Φ z‖ₑ ∂ν ≠ ∞)
    {G : α → β → 𝕜} (hG : Measurable (Function.uncurry G)) {M : ℝ≥0∞}
    (hM : ∀ z, Φ z ≠ 0 → eLpNorm (fun x => G x z) p μ ≤ M) :
    eLpNorm (fun x => ∫ z, Φ z * G x z ∂ν) p μ ≤ (∫⁻ z, ‖Φ z‖ₑ ∂ν) * M := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.rpow_le_rpow_iff hq]
  refine (eLpNorm_integral_kernel_le hp1 hp hΦ hG).trans ?_
  calc (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) *
        ∫⁻ z, ‖Φ z‖ₑ * eLpNorm (fun x => G x z) p μ ^ p.toReal ∂ν
      ≤ (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) * ∫⁻ z, ‖Φ z‖ₑ * M ^ p.toReal ∂ν :=
        mul_le_mul' le_rfl (lintegral_mono fun z => by
          by_cases hz : Φ z = 0
          · simp [hz]
          · exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hM z hz) hq.le))
    _ = (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (p.toReal - 1) * (∫⁻ z, ‖Φ z‖ₑ ∂ν) ^ (1 : ℝ) * M ^ p.toReal := by
        rw [lintegral_mul_const'' _ hΦ.enorm, ENNReal.rpow_one, mul_assoc]
    _ = ((∫⁻ z, ‖Φ z‖ₑ ∂ν) * M) ^ p.toReal := by
        rw [← ENNReal.rpow_add _ _ hΦ0 hΦt, sub_add_cancel, ENNReal.mul_rpow_of_nonneg _ _ hq.le]

end Average

end Scout4.Kernel

end
section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


open scoped ENNReal

open MeasureTheory
namespace Scout4.Kernel
variable {𝕜 : Type*} [RCLike 𝕜]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

/-- **Schur's test in `[0, ∞]`**, the power form: for `1 ≤ p < ∞`, a jointly almost everywhere
measurable kernel `κ : X → Y → [0, ∞]` with `∫ κ(x, y) dν(y) ≤ A` for almost every `x` and
`∫ κ(x, y) dμ(x) ≤ B` for almost every `y`, and an almost everywhere measurable `f ≥ 0`,
`∫ (∫ κ(x, y) f(y) dν(y))^p dμ(x) ≤ A^(p-1) B ∫ f^p dν`. The weighted Jensen inequality
(`Scout4.Kernel.lintegral_mul_rpow_le`) with the weight `κ(x, ·)` bounds the inner power by
`A^(p-1) ∫ κ(x, y) f(y)^p dν(y)`; Tonelli's theorem and the column bound do the rest. -/
theorem lintegral_rpow_lintegral_mul_le_of_schur {p : ℝ} (hp : 1 ≤ p) {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, f y ^ p ∂ν := by
  have hprod : AEMeasurable (Function.uncurry fun x y => K x y * f y ^ p) (μ.prod ν) :=
    hK.mul (hf.pow_const p).comp_snd
  have hx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hy : ∀ᵐ y ∂ν, AEMeasurable (fun x => K x y) μ :=
    hK.prod_swap.aestronglyMeasurable.prodMk_left.mono fun y hy => hy.aemeasurable
  calc ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, A ^ (p - 1) * ∫⁻ y, K x y * f y ^ p ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx, hA] with x hx hAx
        refine (lintegral_mul_rpow_le hp hx hf).trans ?_
        gcongr
    _ = A ^ (p - 1) * ∫⁻ x, ∫⁻ y, K x y * f y ^ p ∂ν ∂μ :=
        lintegral_const_mul'' _ hprod.lintegral_prod_right'
    _ = A ^ (p - 1) * ∫⁻ y, ∫⁻ x, K x y * f y ^ p ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hprod]
    _ ≤ A ^ (p - 1) * ∫⁻ y, B * f y ^ p ∂ν := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [hy, hB] with y hy hBy
        rw [lintegral_mul_const'' _ hy]
        gcongr
    _ = A ^ (p - 1) * B * ∫⁻ y, f y ^ p ∂ν := by
        rw [lintegral_const_mul'' _ (hf.pow_const p), mul_assoc]

omit [SFinite μ] in
/-- The integral `x ↦ ∫ κ(x, y) f(y) dν(y)` of a jointly almost everywhere measurable kernel
against an almost everywhere measurable `f ≥ 0` is almost everywhere strongly measurable
(Tonelli's theorem, `AEMeasurable.lintegral_prod_right'`). -/
theorem aestronglyMeasurable_lintegral_mul {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν) :
    AEStronglyMeasurable (fun x => ∫⁻ y, K x y * f y ∂ν) μ :=
  (hK.mul hf.comp_snd).lintegral_prod_right'.aestronglyMeasurable

omit [SFinite μ] in
/-- **Schur's test in `[0, ∞]` for `p = ∞`**: if `∫ κ(x, y) dν(y) ≤ A` for almost every `x`, then
`‖∫ κ(·, y) f(y) dν(y)‖_∞ ≤ A ‖f‖_∞`, since `f ≤ ‖f‖_∞` almost everywhere. -/
theorem eLpNorm_top_lintegral_mul_le_of_schur {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (_hf : AEMeasurable f ν)
    {A : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) :
    eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) ∞ μ ≤ A * eLpNorm f ∞ ν := by
  have hx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hfy : ∀ᵐ y ∂ν, f y ≤ eLpNorm f ∞ ν := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
    rw [enorm_eq_self] at hy
    exact by simpa only [eLpNorm_exponent_top] using hy
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [hx, hA] with x hx hAx
  rw [enorm_eq_self]
  calc ∫⁻ y, K x y * f y ∂ν ≤ ∫⁻ y, K x y * eLpNorm f ∞ ν ∂ν :=
        lintegral_mono_ae (hfy.mono fun y hy => by gcongr)
    _ = (∫⁻ y, K x y ∂ν) * eLpNorm f ∞ ν := lintegral_mul_const'' _ hx
    _ ≤ A * eLpNorm f ∞ ν := by gcongr

/-- **Schur's test in `[0, ∞]`** for every `1 ≤ p ≤ ∞`: under the row bound `A` and the column
bound `B`, both almost everywhere, `‖∫ κ(·, y) f(y) dν(y)‖_p ≤ A^(1 - 1/p) B^(1/p) ‖f‖_p`, with
`1/∞ = 0`. For `p < ∞` this is the `p`-th root of
`Scout4.Kernel.lintegral_rpow_lintegral_mul_le_of_schur`; for `p = ∞` it is
`MeasureTheory.eLpNorm_top_lintegral_mul_le_of_schur`. -/
theorem eLpNorm_lintegral_mul_le_of_schur {p : ℝ≥0∞} (hp : 1 ≤ p) {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ B) :
    eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) p μ ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · simpa using eLpNorm_top_lintegral_mul_le_of_schur hK hf hA
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  simp only [enorm_eq_self]
  calc (∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (A ^ (p.toReal - 1) * B * ∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        gcongr
        exact lintegral_rpow_lintegral_mul_le_of_schur hq hK hf hA hB
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * (∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div]
        congr 3
        field_simp

/-- **Schur's test** for integral operators on `L_p`, `1 ≤ p ≤ ∞`: for s-finite measures `μ` on
`X` and `ν` on `Y`, a jointly almost everywhere strongly measurable kernel `κ : X → Y → 𝕜` with
the row bound `∫ |κ(x, y)| dν(y) ≤ A` for almost every `x` and the column bound
`∫ |κ(x, y)| dμ(x) ≤ B` for almost every `y`, and an almost everywhere strongly measurable `f`,
`‖∫ κ(·, y) f(y) dν(y)‖_p ≤ A^(1 - 1/p) B^(1/p) ‖f‖_p`. The bound `|∫ κ f| ≤ ∫ |κ| |f|` reduces it
to `Scout4.Kernel.eLpNorm_lintegral_mul_le_of_schur`. The statement has the shape of Tau Ceti's
`Scout4.Euler.eLpNorm_lintegral_mul_le`. -/
theorem eLpNorm_integral_mul_le_of_schur {p : ℝ≥0∞} (hp : 1 ≤ p) {K : X → Y → 𝕜}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → 𝕜}
    (hf : AEStronglyMeasurable f ν) {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    eLpNorm (fun x => ∫ y, K x y * f y ∂ν) p μ ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂ν) μ :=
    (hK.mul hf.comp_snd).integral_prod_right'
  calc eLpNorm (fun x => ∫ y, K x y * f y ∂ν) p μ
      ≤ eLpNorm (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) p μ := by
        refine eLpNorm_mono_enorm fun x => ?_
        rw [enorm_eq_self]
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ ≤ A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm (fun y => ‖f y‖ₑ) p ν :=
        eLpNorm_lintegral_mul_le_of_schur hp (K := fun x y => ‖K x y‖ₑ) hK.aemeasurable.enorm
          hf.aemeasurable.enorm hA hB
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
        rw [eLpNorm_enorm f]

omit [SFinite ν] in
/-- **Schur's test at one point**, in `[0, ∞]`: for `1 ≤ p ≤ ∞`, an almost everywhere measurable
`g : Y → [0, ∞]` with `∫ g dν ≤ A` and `g ≤ M` almost everywhere, and an almost everywhere
measurable `f : Y → [0, ∞]`, `∫ g f dν ≤ A^(1 - 1/p) M^(1/p) ‖f‖_p`, with `1/∞ = 0`. For `p < ∞`
the weighted Jensen inequality (`Scout4.Kernel.lintegral_mul_rpow_le`) gives
`(∫ g f)^p ≤ A^(p-1) ∫ g f^p ≤ A^(p-1) M ∫ f^p`; for `p = ∞`, `f ≤ ‖f‖_∞` almost everywhere. -/
theorem lintegral_mul_le_of_schur_row {p : ℝ≥0∞} (hp : 1 ≤ p) {g f : Y → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hf : AEMeasurable f ν) {A M : ℝ≥0∞} (hA : ∫⁻ y, g y ∂ν ≤ A)
    (hM : ∀ᵐ y ∂ν, g y ≤ M) :
    ∫⁻ y, g y * f y ∂ν ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · have hfy : ∀ᵐ y ∂ν, f y ≤ eLpNorm f ∞ ν := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
      rw [enorm_eq_self] at hy
      exact by simpa only [eLpNorm_exponent_top] using hy
    simp only [ENNReal.toReal_top, inv_zero, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero,
      mul_one]
    calc ∫⁻ y, g y * f y ∂ν ≤ ∫⁻ y, g y * eLpNorm f ∞ ν ∂ν :=
          lintegral_mono_ae (hfy.mono fun y hy => by gcongr)
      _ = (∫⁻ y, g y ∂ν) * eLpNorm f ∞ ν := lintegral_mul_const'' _ hg
      _ ≤ A * eLpNorm f ∞ ν := by gcongr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hpow : (∫⁻ y, g y * f y ∂ν) ^ p.toReal ≤
      A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν :=
    calc (∫⁻ y, g y * f y ∂ν) ^ p.toReal
        ≤ (∫⁻ y, g y ∂ν) ^ (p.toReal - 1) * ∫⁻ y, g y * f y ^ p.toReal ∂ν :=
          lintegral_mul_rpow_le hq hg hf
      _ ≤ A ^ (p.toReal - 1) * ∫⁻ y, M * f y ^ p.toReal ∂ν :=
          mul_le_mul' (ENNReal.rpow_le_rpow hA (sub_nonneg.2 hq))
            (lintegral_mono_ae (hM.mono fun y hy => by gcongr))
      _ = A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν := by
          rw [lintegral_const_mul'' _ (hf.pow_const _), mul_assoc]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  simp only [enorm_eq_self]
  calc ∫⁻ y, g y * f y ∂ν = ((∫⁻ y, g y * f y ∂ν) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by gcongr
    _ = A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * (∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div]
        congr 3
        field_simp

omit [SFinite ν] in
/-- **Schur's test at one point**: for `1 ≤ p ≤ ∞`, an almost everywhere strongly measurable
`g : Y → 𝕜` with `∫ |g| dν ≤ A` and `|g| ≤ M` almost everywhere, and an almost everywhere strongly
measurable `f : Y → 𝕜`, `|∫ g f dν| ≤ A^(1 - 1/p) M^(1/p) ‖f‖_p`, with `1/∞ = 0`. For a row
`g = κ(x, ·)` of a kernel this bounds the integral operator at the point `x`. The bound
`|∫ g f| ≤ ∫ |g| |f|` reduces it to `Scout4.Kernel.lintegral_mul_le_of_schur_row`. -/
theorem enorm_integral_mul_le_of_schur_row {p : ℝ≥0∞} (hp : 1 ≤ p) {g f : Y → 𝕜}
    (hg : AEStronglyMeasurable g ν) (hf : AEStronglyMeasurable f ν) {A M : ℝ≥0∞}
    (hA : ∫⁻ y, ‖g y‖ₑ ∂ν ≤ A) (hM : ∀ᵐ y ∂ν, ‖g y‖ₑ ≤ M) :
    ‖∫ y, g y * f y ∂ν‖ₑ ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν :=
  calc ‖∫ y, g y * f y ∂ν‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ * ‖f y‖ₑ ∂ν := by
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm (fun y => ‖f y‖ₑ) p ν :=
        lintegral_mul_le_of_schur_row hp hg.aemeasurable.enorm hf.aemeasurable.enorm hA hM
    _ = A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν := by
        rw [eLpNorm_enorm f]

end Scout4.Kernel

end

/- Adapted from TauCeti RealCharts and Beta.Basic, with the real Beta integral above. -/
namespace Scout4.Euler
open Set MeasureTheory

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-! ### The chart `u ↦ u / (1 - u)` -/

/-- The chart `u ↦ u / (1 - u)` is strictly increasing on `(-∞, 1)`. -/
lemma strictMonoOn_div_one_sub : StrictMonoOn (fun u : α => u / (1 - u)) (Iio 1) := by
  intro u hu v hv huv
  rw [div_lt_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hv)]
  nlinarith

/-- The chart `u ↦ u / (1 - u)` carries `(u₀, 1)` onto `(u₀ / (1 - u₀), ∞)` for `u₀ < 1`. -/
lemma image_div_one_sub_Ioo {u0 : α} (hu1 : u0 < 1) :
    (fun u : α => u / (1 - u)) '' Ioo u0 1 = Ioi (u0 / (1 - u0)) := by
  have heq : EqOn (fun u : α => u / (1 - u)) ((· - 1) ∘ (·⁻¹) ∘ (1 - ·)) (Ioo u0 1) :=
    fun u hu => by
      have : (1 : α) - u ≠ 0 := (sub_pos.2 hu.2).ne'
      simp only [Function.comp_apply]
      field_simp
      ring
  have h0 : (0 : α) < 1 - u0 := sub_pos.2 hu1
  rw [heq.image_eq, image_comp, image_comp, image_const_sub_Ioo, sub_self, image_inv_eq_inv,
    inv_Ioo_0_left h0, image_sub_const_Ioi]
  congr 1
  field_simp
  ring

/-- The derivative of the chart `u ↦ u / (1 - u)` is `(1 - u) ^ (-2)`. -/
lemma hasDerivAt_div_one_sub {u : 𝕜} (hu : u ≠ 1) :
    HasDerivAt (fun t : 𝕜 => t / (1 - t)) ((1 - u) ^ 2)⁻¹ u :=
  ((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_sub 1)
    (sub_ne_zero.2 hu.symm)).congr_deriv (by ring)

/-- The substitution `v = u / (1 - u)` identifies integration over the ray starting at
`ρ / (1 - ρ)` with integration over `(ρ, 1)`, including totalized integrals without convergence
hypotheses. The positive Jacobian is `(1 - u)⁻²`. -/
theorem integral_Ioi_eq_integral_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    ∫ v in Ioi (ρ / (1 - ρ)), f v =
      ∫ u in Ioo ρ 1, ((1 - u) ^ 2)⁻¹ • f (u / (1 - u)) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f

/-- Absolute integrability is preserved by the substitution `v = u / (1 - u)` from `(ρ, 1)`
onto the ray starting at `ρ / (1 - ρ)`, with its Jacobian included in the pulled-back function. -/
theorem integrableOn_Ioi_iff_integrableOn_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    IntegrableOn f (Ioi (ρ / (1 - ρ))) ↔
      IntegrableOn (fun u ↦ ((1 - u) ^ 2)⁻¹ • f (u / (1 - u))) (Ioo ρ 1) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f

open Scout4.Beta Real intervalIntegral
variable {a b : ℝ}
lemma inv_sq_smul_rpow_mul_one_add_rpow (a b : ℝ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1) :
    ((1 - u) ^ 2)⁻¹ • ((u / (1 - u)) ^ (a - 1) * (1 + u / (1 - u)) ^ (-(a + b))) =
      u ^ (a - 1) * (1 - u) ^ (b - 1) := by
  have h1u : (0 : ℝ) < 1 - u := by linarith
  have hbase : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp; ring
  have e1 : ((1 - u) ^ (2 : ℕ))⁻¹ = (1 - u) ^ (-2 : ℝ) := by
    have hneg : (-2 : ℝ) = -(2 : ℕ) := by norm_num
    rw [hneg, Real.rpow_neg h1u.le, Real.rpow_natCast]
  have e2 : ((1 - u)⁻¹) ^ (-(a + b)) = (1 - u) ^ (a + b) := by
    rw [Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le, neg_neg]
  have e3 : (1 - u) ^ (-2 : ℝ) * (((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b)) =
      (1 - u) ^ (b - 1) := by
    rw [← Real.rpow_neg h1u.le, ← Real.rpow_add h1u, ← Real.rpow_add h1u]
    congr 1
    ring
  rw [smul_eq_mul, hbase, Real.div_rpow hu0.le h1u.le,
    e1, e2, div_eq_mul_inv]
  calc (1 - u) ^ (-2 : ℝ) * (u ^ (a - 1) * ((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b))
      = u ^ (a - 1) *
        ((1 - u) ^ (-2 : ℝ) * (((1 - u) ^ (a - 1))⁻¹ * (1 - u) ^ (a + b))) := by ring
    _ = u ^ (a - 1) * (1 - u) ^ (b - 1) := by rw [e3]

theorem integrableOn_rpow_mul_one_add_rpow (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (Ioi 0) := by
  have hIoo : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegrable_rpow_mul_one_sub_rpow ha hb)
  have hchart := (integrableOn_Ioi_iff_integrableOn_div_one_sub
    (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (ρ := 0) zero_lt_one).2
  simp only [zero_div] at hchart
  apply hchart
  refine hIoo.congr_fun (fun u hu => ?_) measurableSet_Ioo
  exact (inv_sq_smul_rpow_mul_one_add_rpow a b hu.1 hu.2).symm

theorem integral_rpow_mul_one_add_rpow (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ (a - 1) * (1 + x) ^ (-(a + b)) = ProbabilityTheory.beta a b := by
  unfold ProbabilityTheory.beta
  have hchart := integral_Ioi_eq_integral_div_one_sub
    (fun x : ℝ => x ^ (a - 1) * (1 + x) ^ (-(a + b))) (ρ := 0) zero_lt_one
  simp only [zero_div] at hchart
  rw [hchart, setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_),
    ← integral_rpow_mul_one_sub_rpow ha hb,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  · exact setIntegral_congr_set Ioo_ae_eq_Ioc
  · exact inv_sq_smul_rpow_mul_one_add_rpow a b hu.1 hu.2


end Scout4.Euler

namespace Scout4.Euler
open Real MeasureTheory Set
/-- The integrand `t ^ (a - 1) exp (-r t)` of Euler's integral is integrable on the positive
half-line for `0 < a` and `0 < r`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * exp (-(r * t))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith)
    one_pos hr).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [neg_mul]

/-- The substitution `t ↦ t⁻¹` turns the integrand `t ^ (a - 1) exp (-r t)` of Euler's integral,
multiplied by the Jacobian `t⁻²`, into `t ^ (-(a + 1)) exp (-r / t)`. -/
private lemma abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul {a r t : ℝ} (ht : 0 < t) :
    (|-1| * t ^ (-1 - 1 : ℝ)) • ((t ^ (-1 : ℝ)) ^ (a - 1) * exp (-(r * t ^ (-1 : ℝ)))) =
      t ^ (-(a + 1)) * exp (-(r / t)) := by
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul, rpow_neg_one]
  rw [inv_rpow ht.le, ← rpow_neg ht.le, div_eq_mul_inv, ← mul_assoc, ← rpow_add ht]
  ring_nf

/-- **Euler's integral in the inverted variable**:
`∫₀^∞ t ^ (-(a + 1)) exp (-r / t) dt = (1 / r) ^ a Γ(a)` for `0 < a` and `0 < r`, by the
substitution `t ↦ 1 / t` in `Real.integral_rpow_mul_exp_neg_mul_Ioi`. -/
theorem integral_rpow_mul_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(a + 1)) * exp (-(r / t)) = (1 / r) ^ a * Gamma a := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    ← integral_comp_rpow_Ioi (fun t ↦ t ^ (a - 1) * exp (-(r * t))) (p := -1) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
    (abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul ht).symm

/-- The integrand `t ^ (-(a + 1)) exp (-r / t)` of Euler's integral in the inverted variable is
integrable on the positive half-line for `0 < a` and `0 < r`. -/
theorem integrableOn_rpow_mul_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(a + 1)) * exp (-(r / t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)] at h
  exact h.congr_fun (fun t (ht : 0 < t) ↦ abs_neg_mul_rpow_smul_rpow_mul_exp_neg_mul ht)
    measurableSet_Ioi

end Scout4.Euler

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Scout4.Riesz

/-! ### 1. Riesz Constant, Riesz Kernel, Riesz Potential, and Angular Fourier Transform -/

/-- The Samko normalization constant
`γ_n(α) = 2^α π^(n/2) Γ(α/2) / Γ((n - α)/2)` for the Riesz potential on `ℝ^n`. -/
noncomputable def rieszConst (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) /
    Real.Gamma (((n : ℝ) - α) / 2)

/-- Definitional unfolding of `rieszConst`. -/
theorem rieszConst_def (n : ℕ) (α : ℝ) :
    rieszConst n α =
      (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) /
        Real.Gamma (((n : ℝ) - α) / 2) := rfl

/-- For `0 < α < n`, `rieszConst n α` is strictly positive. -/
theorem rieszConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) : 0 < rieszConst n α := by
  rw [rieszConst_def]
  have h1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have h2 : 0 < Real.Gamma (((n : ℝ) - α) / 2) :=
    Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))
  positivity

/-- For `0 < α < n`, `rieszConst n α` is nonzero. -/
theorem rieszConst_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    rieszConst n α ≠ 0 :=
  (rieszConst_pos hα hαn).ne'

/-- The real-valued Riesz kernel `K_α(y) = ‖y‖ ^ (α - n) / γ_n(α)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rieszKernel (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α

/-- Definitional unfolding of `rieszKernel`. -/
theorem rieszKernel_def (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α y = ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α := rfl

/-- Pointwise evaluation of `rieszKernel`. -/
@[simp, grind =]
theorem rieszKernel_apply (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α y = ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α := rfl

/-- For `0 < α < n`, `rieszKernel n α` is everywhere nonnegative. -/
theorem rieszKernel_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ rieszKernel n α y :=
  div_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (rieszConst_pos hα hαn).le

/-- For `0 < α < n` and `y ≠ 0`, `rieszKernel n α y` is strictly positive. -/
theorem rieszKernel_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) : 0 < rieszKernel n α y :=
  div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (rieszConst_pos hα hαn)

/-- At `y = 0` with `α < n`, `rieszKernel n α 0 = 0`. -/
theorem rieszKernel_zero {n : ℕ} {α : ℝ} (hαn : α < n) : rieszKernel n α 0 = 0 := by
  simp [rieszKernel_apply, Real.zero_rpow (sub_ne_zero.mpr hαn.ne)]

/-- The Riesz kernel is even. -/
theorem rieszKernel_neg (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α (-y) = rieszKernel n α y := by
  simp [rieszKernel_apply]

/-- The Riesz kernel is Borel measurable. -/
@[fun_prop]
theorem measurable_rieszKernel (n : ℕ) (α : ℝ) : Measurable (rieszKernel n α) := by
  unfold rieszKernel; fun_prop

/-- The real-valued Riesz potential `I^α f x = ∫ y, rieszKernel n α (x - y) * f y`. -/
noncomputable def rieszPotential (n : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y

/-- Definitional unfolding of `rieszPotential`. -/
theorem rieszPotential_def (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y := rfl

/-- Pointwise evaluation of `rieszPotential`. -/
@[simp, grind =]
theorem rieszPotential_apply (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y := rfl

/-- The complex-valued Riesz potential `I^α f x = ∫ y, (rieszKernel n α (x - y) : ℂ) * f y`. -/
noncomputable def rieszPotentialComplex (n : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y

/-- Definitional unfolding of `rieszPotentialComplex`. -/
theorem rieszPotentialComplex_def (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialComplex n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y := rfl

/-- Pointwise evaluation of `rieszPotentialComplex`. -/
@[simp, grind =]
theorem rieszPotentialComplex_apply (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialComplex n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y := rfl

/-- The angular-frequency Fourier transform `φ ↦ 𝓕 φ ((2π)⁻¹ • x)`, matching the integral
`∫ y, exp (-i ⟪y, x⟫) * φ y`. -/
noncomputable def angularFourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x)

/-- Definitional unfolding of `angularFourier`. -/
theorem angularFourier_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x = FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x) := rfl

/-- Pointwise evaluation of `angularFourier`. -/
@[simp, grind =]
theorem angularFourier_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x = FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x) := rfl

/-- Integral representation of `angularFourier`. -/
theorem angularFourier_eq_integral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x =
      ∫ y : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * ⟪y, x⟫) * f y := by
  rw [angularFourier_apply, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, smul_eq_mul]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  congr 2; push_cast; field_simp

/-- The angular-frequency Fourier transform as a continuous `ℂ`-linear map on Schwartz space. -/
noncomputable def angularFourierCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    { toFun := fun x ↦ (2 * Real.pi)⁻¹ • x
      invFun := fun x ↦ (2 * Real.pi) • x
      left_inv := fun x ↦ by
        dsimp; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      right_inv := fun x ↦ by
        dsimp; rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }) ∘L
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))

/-- Pointwise evaluation of `angularFourierCLM`. -/
@[simp, grind =]
theorem angularFourierCLM_apply {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourierCLM n φ x = angularFourier φ x := by
  simp [angularFourierCLM, angularFourier_apply, SchwartzMap.fourier_coe]

/-- `angularFourier` is integrable for every Schwartz function. -/
theorem integrable_angularFourier {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ angularFourier φ x) volume := by
  have h : (fun x ↦ angularFourier φ x) = ⇑(angularFourierCLM n φ) :=
    funext fun x ↦ (angularFourierCLM_apply φ x).symm
  rw [h]; exact (angularFourierCLM n φ).integrable

/-- `angularFourierCLM n` maps `𝓢(EuclideanSpace ℝ (Fin n), ℂ)` surjectively onto itself. -/
theorem surjective_angularFourier_schwartz (n : ℕ) :
    Function.Surjective (angularFourierCLM n) := by
  intro ψ
  let ψs : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      { toFun := fun x ↦ (2 * Real.pi) • x
        invFun := fun x ↦ (2 * Real.pi)⁻¹ • x
        left_inv := fun x ↦ by
          dsimp; rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
        right_inv := fun x ↦ by
          dsimp; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun _ _ ↦ smul_comm _ _ _
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ } ψ
  refine ⟨𝓕⁻ ψs, ?_⟩
  ext x
  rw [angularFourierCLM_apply, angularFourier_apply, ← SchwartzMap.fourier_coe,
    FourierInvPair.fourier_fourierInv_eq]
  change ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • x)) = ψ x
  rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- Self-adjointness of `angularFourier` for integrable functions. -/
theorem angularFourier_selfAdjoint {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g volume) (hφ : Integrable φ volume) :
    ∫ y, g y * angularFourier φ y = ∫ x, angularFourier g x * φ x := by
  simp_rw [angularFourier_eq_integral]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g p.1 * (Complex.exp (-Complex.I * ⟪p.2, p.1⟫) * φ p.2)) (volume.prod volume) := by
    refine (hg.norm.mul_prod hφ.norm).mono ?_ (.of_forall fun p ↦ ?_)
    · exact hg.1.comp_fst.mul ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ.1.comp_snd)
    · have hexp : ‖Complex.exp (-Complex.I * ⟪p.2, p.1⟫)‖ = 1 := by
        rw [show (-Complex.I * ⟪p.2, p.1⟫) = ((-⟪p.2, p.1⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp, one_mul,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ∫ y, g y * ∫ x, Complex.exp (-Complex.I * ⟪x, y⟫) * φ x
      = ∫ y, ∫ x, g y * (Complex.exp (-Complex.I * ⟪x, y⟫) * φ x) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [← integral_const_mul]
    _ = ∫ x, ∫ y, g y * (Complex.exp (-Complex.I * ⟪x, y⟫) * φ x) :=
        integral_integral_swap hint
    _ = ∫ x, (∫ y, Complex.exp (-Complex.I * ⟪y, x⟫) * g y) * φ x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [real_inner_comm x y]; ring

/-! ### 2. Distributional Angular Fourier Transform and Integrability of Radial Powers -/

/-- A function `g : EuclideanSpace ℝ (Fin n) → ℂ` has distributional angular Fourier transform
`g_hat` if for every Schwartz test function `φ`, `g * angularFourier φ` and `g_hat * φ` are
integrable and `∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x`. -/
def HasAngularFourier {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
    Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
      Integrable (fun x ↦ g_hat x * φ x) volume ∧
      ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x

/-- Definitional unfolding of `HasAngularFourier`. -/
theorem hasAngularFourier_def {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasAngularFourier g g_hat ↔
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
          Integrable (fun x ↦ g_hat x * φ x) volume ∧
          ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x := Iff.rfl

/-- Equivalence characterization of `HasAngularFourier`. -/
theorem hasAngularFourier_iff {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasAngularFourier g g_hat ↔
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
          Integrable (fun x ↦ g_hat x * φ x) volume ∧
          ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x := Iff.rfl

/-- A real kernel `K` and real symbol `m` form a distributional angular Fourier pair if both are
locally integrable, `m` is continuous away from `0`, `K * f` is pointwise integrable for every
real Schwartz `f`, `K` has distributional angular Fourier transform `m`, and `K * f` has
distributional angular Fourier transform `m * angularFourier f`. -/
def HasDistributionalAngularFourier {n : ℕ} (K m : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable K volume ∧
    LocallyIntegrable m volume ∧
    ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ K (x - y) * f y) volume) ∧
    HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      HasAngularFourier
        (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
        (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x))

/-- Definitional unfolding of `HasDistributionalAngularFourier`. -/
theorem hasDistributionalAngularFourier_def {n : ℕ}
    (K m : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasDistributionalAngularFourier K m ↔
      LocallyIntegrable K volume ∧
      LocallyIntegrable m volume ∧
      ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ K (x - y) * f y) volume) ∧
      HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        HasAngularFourier
          (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
          (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x)) := Iff.rfl

/-- Equivalence characterization of `HasDistributionalAngularFourier`. -/
theorem hasDistributionalAngularFourier_iff {n : ℕ}
    (K m : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasDistributionalAngularFourier K m ↔
      LocallyIntegrable K volume ∧
      LocallyIntegrable m volume ∧
      ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ K (x - y) * f y) volume) ∧
      HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        HasAngularFourier
          (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
          (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x)) := Iff.rfl


private theorem localPower {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s) :
    LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -s)
    (by simpa using hn) (by linarith) (.of_forall fun x ↦ ?_) (Measurable.aestronglyMeasurable (by fun_prop))
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]

private theorem powerBall {n : ℕ} (hn : 1 ≤ n) {s R : ℝ}
    (hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) (Metric.ball 0 R) volume :=
  (localPower hn hs).integrableOn_isCompact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall

/-- For `1 ≤ n`, `β < n`, and `R > 0`, `y ↦ ‖y‖ ^ (-β)` is integrable on `Metric.ball 0 R`. -/
theorem integrableOn_norm_rpow_ball {n : ℕ} (hn : 1 ≤ n) {β R : ℝ} (hβ : β < n) (_hR : 0 < R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-β))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have _ := hn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact powerBall hn hs

/-- For `1 ≤ n` and `β < n`, `y ↦ ‖y‖ ^ (-β)` is locally integrable. -/
theorem locallyIntegrable_norm_rpow {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : β < n) :
    LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-β)) volume := by
  have _ := hn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact localPower hn hs

/-- For `0 < α < n`, `rieszKernel n α` is integrable on every ball about `0`. -/
theorem integrableOn_rieszKernel_ball {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) (R : ℝ) :
    IntegrableOn (rieszKernel n α) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have _ := hα; have _ := hαn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have h0 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (α - (n : ℝ)))
      (Metric.ball 0 R) volume := powerBall (by exact_mod_cast (hα.trans hαn)) hs
  change Integrable (rieszKernel n α) (volume.restrict (Metric.ball 0 R))
  refine (h0.mul_const (rieszConst n α)⁻¹).congr (.of_forall fun y ↦ ?_)
  rw [rieszKernel_apply, div_eq_mul_inv]

/-- For `0 < α < n`, `rieszKernel n α` is locally integrable. -/
theorem locallyIntegrable_rieszKernel {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    LocallyIntegrable (rieszKernel n α) volume := by
  have _ := hα; have _ := hαn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hloc : LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (α - (n : ℝ)))
      volume := by
    exact localPower (by exact_mod_cast (hα.trans hαn)) hs
  have heq : rieszKernel n α = fun y ↦ (rieszConst n α)⁻¹ • ‖y‖ ^ (α - (n : ℝ)) := by
    ext y; rw [rieszKernel_apply, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [heq]; exact hloc.smul (rieszConst n α)⁻¹

private theorem integrable_norm_rpow_mul_of_bounded_integrable {n : ℕ} {s : ℝ}
    (hs : -(n : ℝ) < s) (hs0 : s ≤ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_int : Integrable g volume)
    {C : ℝ} (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s • g y) volume := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s := by
    rw [finrank_euclideanSpace_fin]; exact hs
  have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      (Metric.ball 0 1) volume := powerBall (by exact_mod_cast (show 0 < (n : ℝ) by linarith)) hs'
  have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s • g y) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop)).smul hg_int.1
  have h1 : IntegrableOn (fun y ↦ ‖y‖ ^ s • g y) (Metric.ball 0 1) volume := by
    refine (hball.const_mul C).mono' hm.restrict ?_
    filter_upwards with y
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hg_bdd y) (Real.rpow_nonneg (norm_nonneg y) _)
  have h2 : IntegrableOn (fun y ↦ ‖y‖ ^ s • g y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
    refine (hg_int.norm.integrableOn (s := (Metric.ball 0 1)ᶜ)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hpow : ‖y‖ ^ s ≤ 1 := by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hy1 hs0
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hpow
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
  exact h1.union h2

/-- For `0 < α < n` and any real Schwartz function `f`, `y ↦ rieszKernel n α (x - y) * f y`
is integrable. -/
theorem rieszKernel_smul_schwartz_integrable {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ rieszKernel n α (x - y) * f y) volume := by
  have hpres := Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x
  have hemb := (MeasurableEquiv.subLeft x :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
  have hf_int : Integrable (fun u ↦ f (x - u)) volume := by
    simpa [Function.comp_def] using (hpres.integrable_comp_emb hemb).mpr f.integrable
  have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := α - (n : ℝ))
    (by linarith) (by linarith) hf_int (fun u ↦ f.norm_le_seminorm ℝ _)
  have hmain' := hmain.const_mul (rieszConst n α)⁻¹
  rw [← hpres.integrable_comp_emb hemb]
  refine hmain'.congr (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_def]
  rw [sub_sub_cancel, rieszKernel_apply, div_eq_mul_inv, smul_eq_mul]
  ring

private noncomputable def gauss {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(t / 2) * ‖y‖ ^ 2)

private lemma gauss_nonneg {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ gauss t y :=
  (Real.exp_pos _).le

private lemma integrable_gauss {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) volume := by
  simpa [gauss, Complex.ofReal_exp] using
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := ((t / 2 : ℝ) : ℂ))
      (by simpa using half_pos ht) 0 (0 : EuclideanSpace ℝ (Fin n)))

private lemma angularFourier_gauss {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) x =
      (((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t) : ℝ) : ℂ) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) =
      fun y ↦ Complex.exp (-((t / 2 : ℝ) : ℂ) * ‖y‖ ^ 2) := by
    ext y; rw [gauss, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [angularFourier_apply, heq, fourier_gaussian_innerProductSpace (by simpa using half_pos ht),
    finrank_euclideanSpace_fin]
  have hcpow : ((Real.pi : ℂ) / ((t / 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) =
      (((2 * Real.pi / t) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    congr 1
    · congr 1; field_simp
    · push_cast; ring
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 / ((t / 2 : ℝ) : ℂ)) =
      ((Real.exp (-(‖x‖ ^ 2 / 2) / t) : ℝ) : ℂ) := by
    conv_rhs => rw [Complex.ofReal_exp]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht0 : t ≠ 0 := ht.ne'
    push_cast; field_simp
  rw [hcpow, hexp, ← Complex.ofReal_mul]

private noncomputable def rieszSubordConst (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + α) / 2) * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2)

private lemma rieszSubordConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) : 0 < rieszSubordConst n α := by
  unfold rieszSubordConst
  have hΓ : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  positivity

private lemma rieszSubordConst_eq {n : ℕ} {α : ℝ} (hαn : α < n) :
    2 ^ (((n : ℝ) - α) / 2) * Real.Gamma (((n : ℝ) - α) / 2) * rieszConst n α =
      rieszSubordConst n α := by
  have hΓ : Real.Gamma (((n : ℝ) - α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))).ne'
  rw [rieszConst_def, rieszSubordConst]
  calc 2 ^ (((n : ℝ) - α) / 2) * Real.Gamma (((n : ℝ) - α) / 2) * ((2 : ℝ) ^ α *
        Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) / Real.Gamma (((n : ℝ) - α) / 2))
      = (2 ^ (((n : ℝ) - α) / 2) * (2 : ℝ) ^ α) *
          Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) := by field_simp [hΓ]
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 3; ring

private lemma integral_kernelSubord {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y =
      rieszSubordConst n α * rieszKernel n α y := by
  have hy2 : 0 < ‖y‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hy]
  have ha : 0 < ((n : ℝ) - α) / 2 := half_pos (sub_pos.mpr hαn)
  have heq : (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y) =
      fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * Real.exp (-((‖y‖ ^ 2 / 2) * t)) := by
    ext t; rw [gauss]; ring_nf
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hy2, one_div, Real.inv_rpow hy2.le,
    ← Real.rpow_neg hy2.le, Real.div_rpow (sq_nonneg ‖y‖) zero_le_two,
    ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
    show ((2 : ℕ) : ℝ) * (-(((n : ℝ) - α) / 2)) = α - (n : ℝ) by push_cast; ring,
    Real.rpow_neg zero_le_two, div_inv_eq_mul, ← rieszSubordConst_eq hαn, rieszKernel_apply]
  field_simp [rieszConst_ne_zero hα hαn]

private lemma integrableOn_kernelSubord {n : ℕ} {α : ℝ} (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y) (Ioi 0) := by
  have hy2 : 0 < ‖y‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hy]
  refine (Scout4.Euler.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos (sub_pos.mpr hαn))
    hy2).congr_fun (fun t _ ↦ by rw [gauss]; ring_nf) measurableSet_Ioi

private lemma freqSubord_rewrite {n : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 < t) :
    t ^ (((n : ℝ) - α) / 2 - 1) *
        ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (t ^ (-(α / 2 + 1)) * Real.exp (-((‖x‖ ^ 2 / 2) / t))) := by
  rw [Real.div_rpow (by positivity) ht.le, div_eq_mul_inv _ (t ^ ((n : ℝ) / 2)),
    ← Real.rpow_neg ht.le]
  have htpow : t ^ (((n : ℝ) - α) / 2 - 1) * t ^ (-((n : ℝ) / 2)) = t ^ (-(α / 2 + 1)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (((n : ℝ) - α) / 2 - 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) *
        Real.exp (-(‖x‖ ^ 2 / 2) / t))
      = (2 * Real.pi) ^ ((n : ℝ) / 2) * ((t ^ (((n : ℝ) - α) / 2 - 1) *
          t ^ (-((n : ℝ) / 2))) * Real.exp (-((‖x‖ ^ 2 / 2) / t))) := by rw [neg_div]; ring
    _ = _ := by rw [htpow]

private lemma integral_freqSubord {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (((n : ℝ) - α) / 2 - 1) *
        ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) =
      rieszSubordConst n α * (1 / ‖x‖ ^ α) := by
  have hx2 : 0 < ‖x‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hx]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ freqSubord_rewrite ht),
    integral_const_mul, Scout4.Euler.integral_rpow_mul_exp_neg_div_Ioi (half_pos hα) hx2,
    Real.div_rpow zero_le_one hx2.le, Real.one_rpow,
    Real.div_rpow (sq_nonneg ‖x‖) zero_le_two, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul (norm_nonneg x),
    show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring,
    Real.mul_rpow zero_le_two Real.pi_pos.le, rieszSubordConst]
  have h2pow : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (((n : ℝ) + α) / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hxα : ‖x‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
  rw [one_div_div]
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) *
        ((2 : ℝ) ^ (α / 2) / ‖x‖ ^ α * Real.Gamma (α / 2))
      = ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α / 2)) * Real.pi ^ ((n : ℝ) / 2) *
          Real.Gamma (α / 2) * (1 / ‖x‖ ^ α) := by field_simp [hxα]
    _ = _ := by rw [h2pow]

private lemma integrableOn_freqSubord {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) *
      ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t))) (Ioi 0) := by
  have hx2 : 0 < ‖x‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hx]
  have h : IntegrableOn (fun t : ℝ ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) *
      (t ^ (-(α / 2 + 1)) * Real.exp (-((‖x‖ ^ 2 / 2) / t)))) (Ioi 0) volume :=
    (Scout4.Euler.integrableOn_rpow_mul_exp_neg_div_Ioi (half_pos hα) hx2).const_mul _
  exact h.congr_fun (fun t (ht : 0 < t) ↦ (freqSubord_rewrite ht).symm) measurableSet_Ioi

/-- Almost every point of `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) is nonzero. -/
theorem ae_ne_zero_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  exact Measure.ae_ne volume 0

private lemma integrable_subord_swap_aux {n : ℕ} (hn : 1 ≤ n)
    {K : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hKm : Measurable (Function.uncurry K))
    (hwm : AEStronglyMeasurable w volume)
    (hK_int : ∀ y ≠ 0, IntegrableOn (fun t ↦ K t y) (Ioi 0))
    (hK_nn : ∀ t > 0, ∀ y, 0 ≤ K t y) (hL_nn : ∀ y, 0 ≤ L y)
    (hK_eq : ∀ y ≠ 0, ∫ t in Ioi (0 : ℝ), K t y = C * L y)
    (hwL : Integrable (fun y ↦ (L y : ℂ) * w y) volume) :
    Integrable (Function.uncurry fun t y ↦ ((K t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun t y ↦ ((K t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (Complex.continuous_ofReal.measurable.comp hKm).aestronglyMeasurable.mul hwm.comp_snd
  rw [integrable_prod_iff' hm]
  refine ⟨?_, (hwL.norm.const_mul C).congr ?_⟩
  · filter_upwards [ae_ne_zero_euclidean hn] with y hy
    dsimp only [Function.uncurry]
    exact ((hK_int y hy).ofReal (𝕜 := ℂ)).mul_const _
  · filter_upwards [ae_ne_zero_euclidean hn] with y hy
    dsimp only [Function.uncurry]
    have hnorm : (fun t : ℝ ↦ ‖((K t y : ℝ) : ℂ) * w y‖) = fun t ↦ |K t y| * ‖w y‖ :=
      funext fun t ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : EqOn (fun t : ℝ ↦ |K t y|) (fun t : ℝ ↦ K t y) (Ioi 0) := fun t (ht : 0 < t) ↦
      abs_of_nonneg (hK_nn t ht y)
    rw [hnorm, integral_mul_const, setIntegral_congr_fun measurableSet_Ioi hpos,
      hK_eq y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hL_nn y), mul_assoc]

private lemma integrable_kernelSubord_swap {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (hn : 1 ≤ n) {w : EuclideanSpace ℝ (Fin n) → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw_ker : Integrable (fun y ↦ (rieszKernel n α y : ℂ) * w y) volume) :
    Integrable (Function.uncurry fun t y ↦
      ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  integrable_subord_swap_aux hn (by unfold Function.uncurry gauss; fun_prop) hwm
    (fun _ hy ↦ integrableOn_kernelSubord hαn hy)
    (fun t ht y ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t y))
    (rieszKernel_nonneg hα hαn) (fun _ hy ↦ integral_kernelSubord hα hαn hy) hw_ker

private lemma integrable_freqSubord_swap {n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw_sym : Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * w x) volume) :
    Integrable (Function.uncurry fun t x ↦
      ((t ^ (((n : ℝ) - α) / 2 - 1) * ((2 * Real.pi / t) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) * w x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  integrable_subord_swap_aux hn (by unfold Function.uncurry; fun_prop) hwm
    (fun _ hx ↦ integrableOn_freqSubord hα hx)
    (fun t ht _ ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (by positivity))
    (fun _ ↦ by positivity) (fun _ hx ↦ integral_freqSubord hα hx) hw_sym

private lemma angularFourier_pairing_mul {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun x ↦ angularFourier (fun y ↦ (f y : ℂ)) x * φ x) u =
      ∫ y, (f y : ℂ) * angularFourier φ (u + y) := by
  simp_rw [angularFourier_eq_integral]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Complex.exp (-Complex.I * ⟪p.1, u⟫) * Complex.exp (-Complex.I * ⟪p.2, p.1⟫)) *
        ((f p.2 : ℂ) * φ p.1)) (volume.prod volume) := by
    refine (φ.integrable.norm.mul_prod f.integrable.norm).mono ?_ (.of_forall fun p ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.comp_snd.mul
          φ.continuous.aestronglyMeasurable.comp_fst)
    · have hexp : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
        rw [show (-Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp ⟪p.1, u⟫, hexp ⟪p.2, p.1⟫, one_mul, one_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm ‖φ p.1‖]
  calc ∫ x, Complex.exp (-Complex.I * ⟪x, u⟫) *
          ((∫ y, Complex.exp (-Complex.I * ⟪y, x⟫) * (f y : ℂ)) * φ x)
      = ∫ x, ∫ y, (Complex.exp (-Complex.I * ⟪x, u⟫) * Complex.exp (-Complex.I * ⟪y, x⟫)) *
          ((f y : ℂ) * φ x) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; ring
    _ = ∫ y, ∫ x, (Complex.exp (-Complex.I * ⟪x, u⟫) * Complex.exp (-Complex.I * ⟪y, x⟫)) *
          ((f y : ℂ) * φ x) := integral_integral_swap hint
    _ = ∫ y, (f y : ℂ) * ∫ x, Complex.exp (-Complex.I * ⟪x, u + y⟫) * φ x := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [inner_add_right, real_inner_comm y x]
        push_cast; rw [mul_add, Complex.exp_add]; ring

/-- For `0 < α < n`, the Riesz kernel `rieszKernel n α` and the radial symbol
`x ↦ 1 / ‖x‖ ^ α` satisfy `HasDistributionalAngularFourier`. -/
theorem rieszKernel_hasDistributionalAngularFourier {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    HasDistributionalAngularFourier (rieszKernel n α) (fun x ↦ 1 / ‖x‖ ^ α) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := hα.trans hαn
    exact_mod_cast this
  have hm_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α) = fun x ↦ ‖x‖ ^ (-α) := by
    ext x; by_cases hx : x = 0
    · subst hx; simp [Real.zero_rpow hα.ne', Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
    · rw [Real.rpow_neg (norm_nonneg x), one_div]
  have hlocm : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α) volume := by
    rw [hm_eq]; exact locallyIntegrable_norm_rpow hn hαn
  have hcontm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α)
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := by
    refine ContinuousOn.div continuousOn_const
      ((continuous_norm.rpow_const fun x ↦ Or.inr hα.le).continuousOn) fun x hx ↦ ?_
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
  have hsch := rieszKernel_smul_schwartz_integrable hα hαn
  have hker_int : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun y ↦ (rieszKernel n α y : ℂ) * angularFourier φ y) volume := fun φ ↦ by
    have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := α - (n : ℝ))
      (by linarith) (by linarith) (integrable_angularFourier φ) fun y ↦ by
        rw [← angularFourierCLM_apply]; exact (angularFourierCLM n φ).norm_le_seminorm ℝ y
    refine (hmain.const_mul ((rieszConst n α)⁻¹ : ℂ)).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [rieszKernel_apply, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv]
    ring
  have hsym_int : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * φ x) volume := fun φ ↦ by
    have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := -α)
      (by linarith) (by linarith) φ.integrable fun x ↦ φ.norm_le_seminorm ℝ x
    refine hmain.congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [← congrFun hm_eq x, Complex.real_smul]
  have hC0pos : 0 < rieszSubordConst n α := rieszSubordConst_pos hα
  have hC0ne : (rieszSubordConst n α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0pos.ne'
  have hK_pair : HasAngularFourier (fun y ↦ (rieszKernel n α y : ℂ))
      (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ)) := fun φ ↦ by
    refine ⟨hker_int φ, hsym_int φ, ?_⟩
    have hF_int := integrable_kernelSubord_swap hα hαn hn
      (integrable_angularFourier φ).1 (hker_int φ)
    have hG_int := integrable_freqSubord_swap hα hn φ.continuous.aestronglyMeasurable (hsym_int φ)
    have hLHS : (rieszSubordConst n α : ℂ) *
        ∫ y, (rieszKernel n α y : ℂ) * angularFourier φ y =
        ∫ t in Ioi (0 : ℝ), ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) *
          angularFourier φ y := by
      have hF_swap := integral_integral_swap hF_int
      rw [hF_swap, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclidean hn] with y hy
      rw [integral_mul_const, integral_complex_ofReal, integral_kernelSubord hα hαn hy]
      push_cast; ring
    have hMID : (∫ t in Ioi (0 : ℝ), ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) *
          angularFourier φ y) =
        ∫ t in Ioi (0 : ℝ), ∫ x, ((t ^ (((n : ℝ) - α) / 2 - 1) *
          ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) *
            φ x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      calc ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) * angularFourier φ y
          = ((t ^ (((n : ℝ) - α) / 2 - 1) : ℝ) : ℂ) *
              ∫ y, (gauss t y : ℂ) * angularFourier φ y := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun y ↦ by push_cast; ring)
        _ = ((t ^ (((n : ℝ) - α) / 2 - 1) : ℝ) : ℂ) *
              ∫ x, angularFourier (fun y ↦ (gauss t y : ℂ)) x * φ x := by
            rw [angularFourier_selfAdjoint (integrable_gauss ht) φ.integrable]
        _ = _ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only; rw [angularFourier_gauss ht x]; push_cast; ring
    have hRHS : (∫ t in Ioi (0 : ℝ), ∫ x, ((t ^ (((n : ℝ) - α) / 2 - 1) *
          ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) * φ x) =
        (rieszSubordConst n α : ℂ) * ∫ x, ((1 / ‖x‖ ^ α : ℝ) : ℂ) * φ x := by
      have hG_swap := integral_integral_swap hG_int
      rw [hG_swap, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclidean hn] with x hx
      rw [integral_mul_const, integral_complex_ofReal, integral_freqSubord hα hx]
      push_cast; ring
    exact mul_left_cancel₀ hC0ne (hLHS.trans (hMID.trans hRHS))
  refine ⟨locallyIntegrable_rieszKernel hα hαn, hlocm, hcontm, hsch, hK_pair, fun f φ ↦ ?_⟩
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (angularFourierCLM n (f.postcompCLM Complex.ofRealCLM)) φ
  have hψ_val : ∀ x, ψ x = angularFourier (fun y ↦ (f y : ℂ)) x * φ x := fun x ↦ by
    change angularFourierCLM n (f.postcompCLM Complex.ofRealCLM) x * φ x = _
    rw [angularFourierCLM_apply, angularFourier_apply, ← angularFourier_apply]
    rfl
  have hRHS_int : Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) *
      angularFourier (fun y ↦ (f y : ℂ)) x * φ x) volume :=
    (hK_pair ψ).2.1.congr (.of_forall fun x ↦ by dsimp only; rw [hψ_val, mul_assoc])
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun u y ↦ (rieszKernel n α u : ℂ) * (f y : ℂ) * angularFourier φ (u + y)
  have hφc : Continuous (angularFourier φ) :=
    (angularFourierCLM n φ).continuous.congr fun x ↦ angularFourierCLM_apply φ x
  have hHm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
    have hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (rieszKernel n α p.1 : ℂ) * (f p.2 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_rieszKernel n α).comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp (f.continuous.measurable.comp measurable_snd))
    exact hf_meas.aestronglyMeasurable.mul
      (hφc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    let Mφ : ℝ := SchwartzMap.seminorm ℝ 0 0 (angularFourierCLM n φ)
    have hφ_bdd : ∀ x, ‖angularFourier φ x‖ ≤ Mφ := fun x ↦ by
      rw [← angularFourierCLM_apply]; exact (angularFourierCLM n φ).norm_le_seminorm ℝ x
    have h1 : IntegrableOn (Function.uncurry H)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.univ) (volume.prod volume) := by
      have hKball : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α u * Mφ)
          (volume.restrict (Metric.ball 0 1)) :=
        (integrableOn_rieszKernel_ball hα hαn 1).mul_const Mφ
      have hprod := hKball.mul_prod ((f.integrable (μ := volume)).norm.integrableOn (s := Set.univ))
      rw [Measure.prod_restrict] at hprod
      refine hprod.mono' hHm.restrict ?_
      filter_upwards with ⟨u, y⟩
      simp only [Function.uncurry_apply_pair, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rieszKernel_nonneg hα hαn _)]
      rw [mul_comm (rieszKernel n α u * Mφ)]
      calc rieszKernel n α u * |f y| * ‖angularFourier φ (u + y)‖
          ≤ rieszKernel n α u * |f y| * Mφ :=
            mul_le_mul_of_nonneg_left (hφ_bdd _)
              (mul_nonneg (rieszKernel_nonneg hα hαn _) (abs_nonneg _))
        _ = |f y| * (rieszKernel n α u * Mφ) := by ring
    have h2 : IntegrableOn (Function.uncurry H)
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ×ˢ Set.univ) (volume.prod volume) := by
      have hbase_m : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖(f p.2 : ℂ)‖ * ‖angularFourier φ (p.1 + p.2)‖) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.norm.comp_snd.mul
          (hφc.norm.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      have hbase : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (rieszConst n α)⁻¹ * (‖(f p.2 : ℂ)‖ * ‖angularFourier φ (p.1 + p.2)‖))
          (volume.prod volume) := by
        refine Integrable.const_mul ?_ _
        rw [integrable_prod_iff' hbase_m]
        refine ⟨.of_forall fun y ↦ ?_, ?_⟩
        · change Integrable (fun u ↦ ‖(f y : ℂ)‖ * ‖angularFourier φ (u + y)‖) volume
          exact ((integrable_angularFourier φ).norm.comp_add_right y).const_mul ‖(f y : ℂ)‖
        · refine (f.integrable.norm.mul_const (∫ z, ‖angularFourier φ z‖)).congr
            (.of_forall fun y ↦ ?_)
          dsimp only
          have hnn : (fun x ↦ ‖‖(f y : ℂ)‖ * ‖angularFourier φ (x + y)‖‖) =
              fun x ↦ ‖(f y : ℂ)‖ * ‖angularFourier φ (x + y)‖ := funext fun x ↦
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          rw [hnn, integral_const_mul,
            integral_add_right_eq_self (fun z ↦ ‖angularFourier φ z‖) y, Complex.norm_real]
      refine hbase.integrableOn.mono' hHm.restrict ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.compl.prod MeasurableSet.univ)] with
        ⟨u, y⟩ ⟨hu, _⟩
      have hu1 : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hpow : ‖u‖ ^ (α - (n : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 (by linarith)
      simp only [Function.uncurry_apply_pair, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        rieszKernel_apply, div_eq_mul_inv]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
        abs_of_nonneg (inv_nonneg.mpr (rieszConst_pos hα hαn).le)]
      calc ‖u‖ ^ (α - (n : ℝ)) * (rieszConst n α)⁻¹ * |f y| * ‖angularFourier φ (u + y)‖
          ≤ 1 * (rieszConst n α)⁻¹ * (|f y| * ‖angularFourier φ (u + y)‖) := by
            rw [mul_assoc (‖u‖ ^ _ * _)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
              (inv_nonneg.mpr (rieszConst_pos hα hαn).le)) (mul_nonneg (abs_nonneg _)
              (norm_nonneg _))
        _ = (rieszConst n α)⁻¹ * (|f y| * ‖angularFourier φ (u + y)‖) := by rw [one_mul]
    rw [← integrableOn_univ,
      show (Set.univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
        Metric.ball 0 1 ×ˢ Set.univ ∪ (Metric.ball 0 1)ᶜ ×ˢ Set.univ by
        ext ⟨u, y⟩; simp [lt_or_ge]]
    exact h1.union h2
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun z y ↦ (rieszKernel n α (z - y) : ℂ) * (f y : ℂ) * angularFourier φ z
  have hH'm : AEStronglyMeasurable (Function.uncurry H') (volume.prod volume) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (rieszKernel n α (p.1 - p.2) : ℂ) * (f p.2 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_rieszKernel n α).comp (measurable_fst.sub measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp (f.continuous.measurable.comp measurable_snd))
    exact hm1.aestronglyMeasurable.mul hφc.aestronglyMeasurable.comp_fst
  have hH'_int : Integrable (Function.uncurry H') (volume.prod volume) := by
    rw [integrable_prod_iff' hH'm]
    have hH_prod := (integrable_prod_iff' hHm).mp hH_int
    refine ⟨?_, ?_⟩
    · filter_upwards [hH_prod.1] with y hy
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
      have hemb := (MeasurableEquiv.addRight y :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      rw [← hpres.integrable_comp_emb hemb]
      exact hy.congr (.of_forall fun u ↦ by
        dsimp only [Function.comp_def, Function.uncurry, H, H']; rw [add_sub_cancel_right])
    · refine hH_prod.2.congr ?_
      filter_upwards with y
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
      have hemb := (MeasurableEquiv.addRight y :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      dsimp only [Function.uncurry]
      conv_rhs => rw [← hpres.integral_comp hemb]
      exact integral_congr_ae (.of_forall fun u ↦ by
        dsimp only [Function.comp_def, H, H']; rw [add_sub_cancel_right])
  have hLHS_int : Integrable
      (fun z ↦ ((∫ y, rieszKernel n α (z - y) * f y : ℝ) : ℂ) * angularFourier φ z) volume := by
    refine hH'_int.integral_prod_left.congr (.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry, H']
    rw [← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    push_cast; ring
  refine ⟨hLHS_int, hRHS_int, ?_⟩
  calc ∫ z, ((∫ y, rieszKernel n α (z - y) * f y : ℝ) : ℂ) * angularFourier φ z
      = ∫ z, ∫ y, H' z y := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [H']
        rw [← integral_complex_ofReal, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun y ↦ by push_cast; ring)
    _ = ∫ y, ∫ z, H' z y := integral_integral_swap hH'_int
    _ = ∫ y, ∫ u, H u y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
        have hemb := (MeasurableEquiv.addRight y :
          EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
        rw [← hpres.integral_comp hemb]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only [Function.comp_def, H, H']; rw [add_sub_cancel_right]
    _ = ∫ u, ∫ y, H u y := (integral_integral_swap hH_int).symm
    _ = ∫ u, (rieszKernel n α u : ℂ) * angularFourier (⇑ψ) u := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only [H]
        simp_rw [mul_assoc]
        rw [integral_const_mul, ← angularFourier_pairing_mul f φ u]
        rfl
    _ = ∫ x, ((1 / ‖x‖ ^ α : ℝ) : ℂ) * ψ x := (hK_pair ψ).2.2
    _ = _ := integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hψ_val, mul_assoc])

/-! ### 3. Riesz Kernel and Potential Semigroup Identity -/

private lemma gauss_mul_gauss_identity {n : ℕ} (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (u y : EuclideanSpace ℝ (Fin n)) :
    gauss t (u - y) * gauss s y =
      gauss (t + s) (y - (t / (t + s)) • u) *
        Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)) := by
  have hts : t + s ≠ 0 := (add_pos ht hs).ne'
  simp only [gauss, ← Real.exp_add]
  congr 1
  have hsq1 : ‖u - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real u y
  have hsq2 : ‖y - (t / (t + s)) • u‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (t / (t + s)) * ⟪y, u⟫ + (t / (t + s)) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [hsq1, hsq2, real_inner_comm u y]; field_simp [hts]; ring

private lemma integral_gauss_mul_gauss {n : ℕ} (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), gauss t (u - y) * gauss s y =
      (2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
        Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)) := by
  simp_rw [gauss_mul_gauss_identity t s ht hs u, integral_mul_const,
    integral_sub_right_eq_self _ ((t / (t + s)) • u)]
  have hb : 0 < (t + s) / 2 := half_pos (add_pos ht hs)
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  rw [finrank_euclideanSpace_fin] at h1
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ gauss (t + s) y) =
      fun y ↦ Real.exp (-((t + s) / 2) * ‖y‖ ^ 2) := rfl
  rw [heq, h1, show Real.pi / ((t + s) / 2) = 2 * Real.pi / (t + s) by
    field_simp [(add_pos ht hs).ne']]

private lemma semigroup_s_to_v_integrand {n : ℕ} {α β t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (u : EuclideanSpace ℝ (Fin n)) :
    t * (t ^ (((n : ℝ) - α) / 2 - 1) * (t * v) ^ (((n : ℝ) - β) / 2 - 1) *
      ((2 * Real.pi / (t + t * v)) ^ ((n : ℝ) / 2) *
        Real.exp (-(t * (t * v) / (t + t * v)) * (‖u‖ ^ 2 / 2)))) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
        (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
          Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))) := by
  rw [Real.mul_rpow ht.le hv.le, Real.div_rpow (by positivity) (by positivity),
    show t + t * v = t * (1 + v) by ring, Real.mul_rpow ht.le (by positivity),
    div_eq_mul_inv _ (_ * _), mul_inv, ← Real.rpow_neg ht.le,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + v)]
  have hexp : -(t * (t * v) / (t * (1 + v))) * (‖u‖ ^ 2 / 2) =
      -((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t) := by
    have ht0 : t ≠ 0 := ht.ne'; field_simp [ht0]
  have ht_pow : t * t ^ (((n : ℝ) - α) / 2 - 1) * t ^ (((n : ℝ) - β) / 2 - 1) *
      t ^ (-((n : ℝ) / 2)) = t ^ (((n : ℝ) - (α + β)) / 2 - 1) := by
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  rw [hexp, ← ht_pow]; ring

private lemma semigroup_s_to_v_step {n : ℕ} {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) (ht : 0 < t) (u : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
        ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
          Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2))))) =
      ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))) := by
  have ha : 0 < ((n : ℝ) - β) / 2 := half_pos (sub_pos.mpr (by linarith))
  have hb : 0 < β / 2 := half_pos hβ
  let g : ℝ → ℝ := fun s ↦ t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
    ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
      Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)))
  let h : ℝ → ℝ := fun v ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) *
    (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
    (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
      Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))
  have hh_int : IntegrableOn h (Ioi 0) := by
    have hbeta := (Scout4.Euler.integrableOn_rpow_mul_one_add_rpow ha hb).const_mul
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (((n : ℝ) - (α + β)) / 2 - 1))
    refine hbeta.mono' (Measurable.aestronglyMeasurable (by unfold h; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hexp : Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity))]
    have hneg_n : -((n : ℝ) / 2) = -((((n : ℝ) - β) / 2) + β / 2) := by ring
    calc h v ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) * 1) := by dsimp [h]; gcongr
      _ = _ := by rw [mul_one, hneg_n]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    rw [show (0 : ℝ) = t * 0 by rw [mul_zero], ← integrableOn_Ioi_comp_mul_left_iff g 0 ht]
    have hh' : IntegrableOn (fun v ↦ t⁻¹ * h v) (Ioi 0) volume := hh_int.const_mul t⁻¹
    refine hh'.congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    dsimp [g, h]; rw [← semigroup_s_to_v_integrand ht hv u, inv_mul_cancel_left₀ ht.ne']
  have hg_nn : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))
      (by positivity)
  have hh_nn : ∀ᵐ v ∂(volume.restrict (Ioi 0)), 0 ≤ h v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity)
  have hsub : ∫ s in Ioi (0 : ℝ), g s = ∫ v in Ioi (0 : ℝ), h v := by
    calc ∫ s in Ioi (0 : ℝ), g s
        = t * ∫ v in Ioi (0 : ℝ), g (t * v) := by
          rw [integral_comp_mul_left_Ioi g 0 ht, mul_zero, smul_eq_mul,
            mul_inv_cancel_left₀ ht.ne']
      _ = ∫ v in Ioi (0 : ℝ), t * g (t * v) := (integral_const_mul t _).symm
      _ = ∫ v in Ioi (0 : ℝ), h v :=
          setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦
            semigroup_s_to_v_integrand ht hv u
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hsub,
    ofReal_integral_eq_lintegral_ofReal hh_int hh_nn]

private lemma semigroup_v_t_eval {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    (∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
        (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
          Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))))) =
      ENNReal.ofReal (rieszSubordConst n α * rieszSubordConst n β *
        rieszKernel n (α + β) u) := by
  have haγ : 0 < ((n : ℝ) - (α + β)) / 2 := half_pos (sub_pos.mpr hαβ)
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))))) =
      ENNReal.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (2 ^ (((n : ℝ) - (α + β)) / 2) * Real.Gamma (((n : ℝ) - (α + β)) / 2)) *
        ‖u‖ ^ (α + β - (n : ℝ))) *
        (v ^ (α / 2 - 1) * (1 + v) ^ (-(α / 2 + β / 2)))) := by
    intro v (hv : 0 < v)
    have hr : 0 < v / (1 + v) * (‖u‖ ^ 2 / 2) := by positivity [norm_pos_iff.mpr hu]
    have ht_int := (Scout4.Euler.integrableOn_rpow_mul_exp_neg_mul_Ioi haγ hr).const_mul
      ((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))))
    have ht_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        0 ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) * (v ^ (((n : ℝ) - β) / 2 - 1) *
          (1 + v) ^ (-((n : ℝ) / 2))) * (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity)
    have hrpow : (v / (1 + v) * (‖u‖ ^ 2 / 2)) ^ (-(((n : ℝ) - (α + β)) / 2)) =
        ((1 + v) ^ (((n : ℝ) - (α + β)) / 2) / v ^ (((n : ℝ) - (α + β)) / 2)) *
          (‖u‖ ^ (α + β - (n : ℝ)) * 2 ^ (((n : ℝ) - (α + β)) / 2)) := by
      rw [Real.mul_rpow (div_pos hv (by positivity)).le (div_nonneg (sq_nonneg ‖u‖) zero_le_two),
        Real.rpow_neg (div_pos hv (by positivity)).le, Real.div_rpow hv.le (by positivity), inv_div,
        Real.div_rpow (sq_nonneg ‖u‖) zero_le_two, ← Real.rpow_natCast ‖u‖ 2,
        ← Real.rpow_mul (norm_nonneg u),
        show ((2 : ℕ) : ℝ) * (-(((n : ℝ) - (α + β)) / 2)) = α + β - (n : ℝ) by push_cast; ring,
        Real.rpow_neg zero_le_two, div_inv_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal ht_int ht_nn, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi haγ hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, hrpow]
    have hv1 : v ^ (((n : ℝ) - β) / 2 - 1) / v ^ (((n : ℝ) - (α + β)) / 2) =
        v ^ (α / 2 - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hv.le, ← Real.rpow_add hv]; congr 1; ring
    have h1v : (1 + v) ^ (-((n : ℝ) / 2)) * (1 + v) ^ (((n : ℝ) - (α + β)) / 2) =
        (1 + v) ^ (-(α / 2 + β / 2)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + v)]; congr 1; ring
    congr 1; rw [← hv1, ← h1v]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  let C' : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) *
    (2 ^ (((n : ℝ) - (α + β)) / 2) * Real.Gamma (((n : ℝ) - (α + β)) / 2)) *
    ‖u‖ ^ (α + β - (n : ℝ))
  have hv_int :=
    (Scout4.Euler.integrableOn_rpow_mul_one_add_rpow (half_pos hα) (half_pos hβ)).const_mul C'
  have hv_nn : ∀ᵐ v ∂(volume.restrict (Ioi 0)),
      0 ≤ C' * (v ^ (α / 2 - 1) * (1 + v) ^ (-(α / 2 + β / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos haγ).le))
      (Real.rpow_nonneg (norm_nonneg u) _)) (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hv_int hv_nn, integral_const_mul,
    Scout4.Euler.integral_rpow_mul_one_add_rpow (half_pos hα) (half_pos hβ), ProbabilityTheory.beta]
  congr 1
  have h2ab_c : (2 : ℝ) ^ (((n : ℝ) + α) / 2) * (2 : ℝ) ^ (((n : ℝ) + β) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) - (α + β)) / 2) * (2 : ℝ) ^ (α + β) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  simp only [C', rieszSubordConst, rieszKernel_apply, rieszConst_def]
  rw [Real.mul_rpow two_pos.le Real.pi_pos.le, show α / 2 + β / 2 = (α + β) / 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos (half_pos (add_pos hα hβ))).ne',
    (Real.Gamma_pos_of_pos haγ).ne', (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)).ne', (Real.rpow_pos_of_pos two_pos (α + β)).ne']
  exact h2ab_c.symm

/-- **Riesz kernel semigroup identity**: for `0 < α`, `0 < β`, `α + β < n`, and `u ≠ 0`,
`y ↦ rieszKernel n α (u - y) * rieszKernel n β y` is integrable and integrates to
`rieszKernel n (α + β) u`. -/
theorem integral_rieszKernel_mul_rieszKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Integrable (fun y ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume ∧
      ∫ y, rieszKernel n α (u - y) * rieszKernel n β y = rieszKernel n (α + β) u := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := (add_pos hα hβ).trans hαβ
    exact_mod_cast this
  have hαn : α < n := by linarith
  have hβn : β < n := by linarith
  have hCα_pos : 0 < rieszSubordConst n α := rieszSubordConst_pos hα
  have hCβ_pos : 0 < rieszSubordConst n β := rieszSubordConst_pos hβ
  have hsub_K (γ : ℝ) (hγ : 0 < γ) (hγn : γ < n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
      ENNReal.ofReal (rieszKernel n γ w) =
        ENNReal.ofReal (rieszSubordConst n γ)⁻¹ *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (((n : ℝ) - γ) / 2 - 1) * gauss t w) := by
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t ^ (((n : ℝ) - γ) / 2 - 1) * gauss t w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t w)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_kernelSubord hγn hw) hnn,
      integral_kernelSubord hγ hγn hw,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (rieszSubordConst_pos hγ).le),
      inv_mul_cancel_left₀ (rieszSubordConst_pos hγ).ne']
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0 ∧ u - y ≠ 0 := by
    have hsub := (Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) u).quasiMeasurePreserving.ae
      (ae_ne_zero_euclidean hn)
    exact (ae_ne_zero_euclidean hn).and hsub
  have hlintegral_eq :
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) =
        ENNReal.ofReal (rieszKernel n (α + β) u) := by
    have hstep1 :
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) =
        ENNReal.ofReal ((rieszSubordConst n α)⁻¹ * (rieszSubordConst n β)⁻¹) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
              (gauss t (u - y) * gauss s y)) := by
      rw [← lintegral_const_mul _ (by unfold gauss; fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y ⟨hy0, huy⟩
      rw [ENNReal.ofReal_mul (rieszKernel_nonneg hα hαn _),
        hsub_K α hα hαn huy, hsub_K β hβ hβn hy0, mul_mul_mul_comm,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hCα_pos.le)]
      congr 1
      rw [← lintegral_mul_const _ (by unfold gauss; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [← lintegral_const_mul _ (by unfold gauss; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t _))]
      congr 1; ring
    have hstep2 :
        (∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y)) := by
      have hswap1 := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun y t ↦ ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) (by
        refine (Measurable.lintegral_prod_right'
          (f := fun (p : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) ↦
            ENNReal.ofReal (p.1.2 ^ (((n : ℝ) - α) / 2 - 1) * p.2 ^ (((n : ℝ) - β) / 2 - 1) *
              (gauss p.1.2 (u - p.1.1) * gauss p.2 p.1.1))) ?_).aemeasurable
        unfold gauss; fun_prop)
      rw [hswap1]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
          (f := fun y s ↦ ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) *
            s ^ (((n : ℝ) - β) / 2 - 1) * (gauss t (u - y) * gauss s y)))
          (Measurable.aemeasurable (by unfold gauss; fun_prop))
    have hstep3 :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
              Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y)) volume := by
        refine ((integrable_gauss hs).norm.mono
          (Measurable.aestronglyMeasurable (by unfold gauss; fun_prop))
          (.of_forall fun y ↦ ?_)).const_mul _
        simp_rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (gauss_nonneg t _) (gauss_nonneg s _)),
          Real.norm_of_nonneg (gauss_nonneg s y)]
        have hgt : gauss t (u - y) ≤ 1 := by
          unfold gauss
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (half_pos ht).le) (sq_nonneg _))
        exact mul_le_of_le_one_left (gauss_nonneg s y) hgt
      rw [← ofReal_integral_eq_lintegral_ofReal hy_int (.of_forall fun y ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))
            (mul_nonneg (gauss_nonneg t _) (gauss_nonneg s _))),
        integral_const_mul, integral_gauss_mul_gauss t s ht hs u]
    have hstep4 :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
              Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2))))) =
        ∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
            (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
            (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
              Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        semigroup_s_to_v_step hα hβ hαβ ht u]
      exact lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    rw [hstep1, hstep2, hstep3, hstep4, semigroup_v_t_eval hα hβ hαβ hu,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hCα_pos.le) (inv_nonneg.mpr hCβ_pos.le))]
    congr 1; field_simp [hCα_pos.ne', hCβ_pos.ne']
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hint : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume := by
    refine ⟨hmeas, ?_⟩
    have heq_enorm : (fun y ↦ ‖rieszKernel n α (u - y) * rieszKernel n β y‖ₑ) =
        fun y ↦ ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) := by
      ext y
      rw [Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))]
    rw [HasFiniteIntegral, heq_enorm, hlintegral_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq_int := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun y ↦ mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))
  rw [hlintegral_eq] at heq_int
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))
    (rieszKernel_nonneg (add_pos hα hβ) hαβ u)).mp heq_int

/-- **Riesz potential semigroup law**: for `0 < α`, `0 < β`, `α + β < n`, and `f : 𝓢(V, ℝ)`,
`y ↦ rieszKernel n α (x - y) * rieszPotential n β f y` is integrable at every `x` and integrates
to `rieszPotential n (α + β) f x`. -/
theorem rieszPotential_comp_rieszPotential {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ rieszKernel n α (x - y) * rieszPotential n β f y) volume ∧
      ∫ y, rieszKernel n α (x - y) * rieszPotential n β f y = rieszPotential n (α + β) f x := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := (add_pos hα hβ).trans hαβ
    exact_mod_cast this
  have hαn : α < n := by linarith
  have hβn : β < n := by linarith
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y z ↦ rieszKernel n α (x - y) * rieszKernel n β (y - z) * f z
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
    Measurable.aestronglyMeasurable (by unfold Function.uncurry G; fun_prop)
  have hae_z : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, x - z ≠ 0 :=
    (Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) x).quasiMeasurePreserving.ae
      (ae_ne_zero_euclidean hn)
  have heq_w (z w : EuclideanSpace ℝ (Fin n)) :
      G (w + z) z = (rieszKernel n α ((x - z) - w) * rieszKernel n β w) * f z := by
    simp only [G, add_sub_cancel_right]; rw [sub_add_eq_sub_sub, sub_right_comm]
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    rw [integrable_prod_iff' hGm]
    have hinner : ∀ z, x - z ≠ 0 → Integrable (fun y ↦ G y z) volume ∧
        ∫ y, ‖G y z‖ = rieszKernel n (α + β) (x - z) * ‖f z‖ := fun z hxz ↦ by
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) z
      have hemb := (MeasurableEquiv.addRight z :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      obtain ⟨hker_int, hker_eq⟩ := integral_rieszKernel_mul_rieszKernel hα hβ hαβ hxz
      have hint_z : Integrable (fun y ↦ G y z) volume := by
        rw [← hpres.integrable_comp_emb hemb]
        exact (hker_int.mul_const (f z)).congr (.of_forall fun w ↦ (heq_w z w).symm)
      refine ⟨hint_z, ?_⟩
      rw [← hpres.integral_comp hemb]
      have hnn : (fun w ↦ ‖(fun y ↦ G y z) (w + z)‖) =
          fun w ↦ (rieszKernel n α ((x - z) - w) * rieszKernel n β w) * ‖f z‖ := funext fun w ↦ by
        dsimp only; rw [heq_w, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _)),
          Real.norm_eq_abs]
      rw [hnn, integral_mul_const, hker_eq]
    refine ⟨hae_z.mono fun z hz ↦ (hinner z hz).1, ?_⟩
    refine ((rieszKernel_smul_schwartz_integrable (add_pos hα hβ) hαβ f x).norm).congr ?_
    filter_upwards [hae_z] with z hz
    dsimp only [Function.uncurry]
    rw [(hinner z hz).2, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rieszKernel_nonneg (add_pos hα hβ) hαβ _), Real.norm_eq_abs]
  have h1' : Integrable (fun y ↦ rieszKernel n α (x - y) * rieszPotential n β f y) volume := by
    refine hG_int.integral_prod_left.congr (.of_forall fun y ↦ ?_)
    dsimp only [Function.uncurry, G]; rw [rieszPotential_apply]; simp_rw [mul_assoc]
    rw [integral_const_mul]
  refine ⟨h1', ?_⟩
  have hLHS : ∫ y, ∫ z, G y z = ∫ y, rieszKernel n α (x - y) * rieszPotential n β f y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [G, rieszPotential_apply, mul_assoc]; rw [integral_const_mul]
  have hRHS : ∫ z, ∫ y, G y z = rieszPotential n (α + β) f x := by
    rw [rieszPotential_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae_z] with z hxz
    have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) z
    have hemb := (MeasurableEquiv.addRight z :
      EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
    rw [← hpres.integral_comp hemb]
    change ∫ w, G (w + z) z = _
    simp_rw [heq_w z]
    rw [integral_mul_const, (integral_rieszKernel_mul_rieszKernel hα hβ hαβ hxz).2]
  exact hLHS.symm.trans ((integral_integral_swap hG_int).trans hRHS)

end Scout4.Riesz

namespace Scout4.Riesz

/-- The exact real potential used by HlsLean.Global.rieszPotential after unfolding
the project definitions. The equality also respects totalized Bochner integrals. -/
theorem rieszPotential_eq_project_formula {n : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α g x =
      (Real.Gamma (((n : ℝ) - α) / 2) /
        (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2))) *
        ∫ y, ‖x - y‖ ^ (-((n : ℝ) - α)) * g y := by
  rw [rieszPotential, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [rieszKernel, rieszConst, neg_sub, div_eq_mul_inv, inv_div]
  ring

end Scout4.Riesz
