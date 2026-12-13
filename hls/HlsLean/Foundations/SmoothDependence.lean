import Mathlib.Analysis.Calculus.DerivativeTest
import HlsLean.Foundations.SublinearChartBridge
import HlsLean.Foundations.ChartEstimates
import HlsLean.Foundations.StabilityFull
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.LiebExistence
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace HlsLean.SmoothDependence

open Global LiebExistence Stability
open Foundations.StabilityFull
variable {n : ℕ}

/-! ## The physical variational family in affine coordinates -/

/-- The entries are derivatives of 1/p, 1/r, β and γ in this order. -/
abbrev Velocity := ℝ × ℝ × ℝ × ℝ

def alphaDot (n : ℕ) (v : Velocity) : ℝ :=
  n * (v.1 + v.2.1) + v.2.2.1 + v.2.2.2

def displacement (e d : Exponents n) : Velocity :=
  (1/d.p - 1/e.p, 1/d.r - 1/e.r, d.β - e.β, d.γ - e.γ)

def Along (e d : Exponents n) (v : Velocity) (s : ℝ) : Prop :=
  displacement e d = s • v

def logSharp (e : Exponents n) : ℝ := Real.log (sharpConst e)

private theorem affine_alpha (e d : Exponents n) :
    d.α - e.α = alphaDot n (displacement e d) := by
  have h (u : Exponents n) := u.admissible.hyperbola
  have hn := dim_pos e
  -- Clear only the dimension in the original affine constraint.
  have aux (u : Exponents n) :
      u.β + u.γ + n - u.α = (2 - (1/u.p + 1/u.r)) * n :=
    (div_eq_iff hn.ne').mp (by linarith [h u])
  dsimp [alphaDot, displacement]
  linarith only [aux e, aux d]

/-- A density is understood up to Lebesgue null sets. -/
structure Density (n : ℕ) where
  val : Space n → ℝ
  int : Integrable val
  pos : ∀ᵐ x, 0 < val x
  mass : (∫ x, val x) = 1

def Density.input (m : Density n) (p : ℝ) (x : Space n) := m.val x ^ (1/p)

theorem Density.unit (m : Density n) {p : ℝ} (hp : 0 < p) :
    UnitLp volume p (m.input p) := by
  have h : (fun x => ‖m.input p x‖ ^ p) =ᵐ[volume] m.val := by
    filter_upwards [m.pos] with x hx
    dsimp [input]
    rw [abs_of_nonneg (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨?_, (integral_congr_ae h).trans m.mass⟩
  have hm : AEStronglyMeasurable (m.input p) volume :=
    (m.int.aemeasurable.pow_const _).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact m.int.congr h.symm

def inputs (e : Exponents n) (m w : Density n) : Pair n :=
  (m.input e.p, w.input e.r)

theorem inputs_unit (e : Exponents n) (m w : Density n) : e.unitPair (inputs e m w) := by
  obtain ⟨hf, hf'⟩ := m.unit (p_pos e)
  obtain ⟨hg, hg'⟩ := w.unit (r_pos e)
  exact ⟨hf, hg, by simpa only [inputs, Stability.moment, Real.norm_eq_abs] using hf',
    by simpa only [inputs, Stability.moment, Real.norm_eq_abs] using hg'⟩

private theorem unit_support {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (h : (∫ x, |f x| ^ p) = 1) : 0 < volume (Function.support f) := by
  by_contra! hn
  have hz : f =ᵐ[volume] 0 := ae_iff.mpr (le_bot_iff.mp hn)
  have hi : (∫ x, |f x| ^ p) = 0 := by
    rw [integral_congr_ae (show (fun x => |f x| ^ p) =ᵐ[volume] fun _ => (0 : ℝ)
      from hz.mono fun x hx => by simp [hx, Real.zero_rpow hp.ne']), integral_zero]
  exact zero_ne_one (hi.symm.trans h)

private theorem pairing_swap (e : Exponents n) {f : Pair n} (hf : e.unitPair f) :
    e.pairing f = (swapExp e).pairing f.swap := by
  have h := SteinWeiss.adjoint (μ := (volume : Measure (Space n)))
    (admissible_finrank e) hf.1 hf.2.1
  simpa only [SteinWeiss.weighted, Exponents.pairing, Exponents.potential,
    swapExp, Prod.swap, OddReflection.riesz, neg_sub, Space, finrank_euclideanSpace_fin] using h

private theorem euler (e : Exponents n) {f : Pair n} (hf : e.extremal f)
    (hc : 0 < e.pairing f) :
    (∀ᵐ x, 0 < f.1 x) ∧ e.potential e.β e.γ f.2 =ᵐ[volume]
      fun x => e.pairing f * f.1 x ^ (e.p-1) := by
  obtain ⟨_, _, h⟩ := e.steinWeiss
  have hpos := e.potential_pos hf.1.2.1 (hf.2.1.mono fun _ h => h.2)
    (unit_support (r_pos e) hf.1.2.2.2)
  have hp := p_gt_one e
  have hp' : 0 < e.p - 1 := sub_pos.mpr hp
  have he : e.P + 1 = e.p / (e.p-1) := by unfold Exponents.P; field_simp; ring
  have hmem := (h hf.1.2.1).2.1
  rw [he] at hmem
  have hel := (MorseCompactness.euler_lagrange_of_extremal hp hf.1.1
    (hf.2.1.mono fun _ h => h.1) hf.1.2.2.1 hmem (hpos.mono fun _ h => h.le) hc
    (fun g hg hgu => hf.2.2 (g, f.2) ⟨hg, hf.1.2.1, hgu, hf.1.2.2.2⟩)).2
  refine ⟨?_, hel⟩
  filter_upwards [hf.2.1, hpos, hel] with x hx hs heq
  rcases hx.1.eq_or_lt with h0|hlt
  · simp [heq, ← h0, Real.zero_rpow hp'.ne'] at hs
  exact hlt

private theorem density_of_unit {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hpos : ∀ᵐ x, 0 < f x)
    (h : (∫ x, |f x| ^ p) = 1) :
    ∃ m : Density n, m.input p =ᵐ[volume] f := by
  have hi : Integrable (fun x => |f x| ^ p) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine ⟨⟨_, hi, hpos.mono fun x hx => Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _, h⟩, ?_⟩
  filter_upwards [hpos] with x hx
  dsimp [Density.input]
  rw [abs_of_pos hx, ← Real.rpow_mul hx.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Both densities are strictly positive, even when either or both weights vanish. -/
theorem exists_frozen (e : Exponents n) :
    ∃ m w : Density n, e.pairing (inputs e m w) = sharpConst e := by
  obtain ⟨f, hf, hc, _⟩ := exists_extremal e
  have hpos : 0 < e.pairing f := hc.symm ▸ sharpConst_pos e
  have hswap : (swapExp e).extremal f.swap := by
    refine ⟨⟨hf.1.2.1, hf.1.1, hf.1.2.2.2, hf.1.2.2.1⟩,
      hf.2.1.mono fun _ h => h.symm, fun g hg => ?_⟩
    have hu : e.unitPair g.swap := ⟨hg.2.1, hg.1, hg.2.2.2, hg.2.2.1⟩
    simpa only [pairing_swap e hu, pairing_swap e hf.1, Prod.swap_swap] using hf.2.2 _ hu
  obtain ⟨m, hm⟩ := density_of_unit (p_pos e) hf.1.1 (euler e hf hpos).1 hf.1.2.2.1
  obtain ⟨w, hw⟩ := density_of_unit (r_pos e) hf.1.2.1
    (euler _ hswap ((pairing_swap e hf.1) ▸ hpos)).1 hf.1.2.2.2
  refine ⟨m, w, Eq.trans ?_ hc⟩
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  dsimp [inputs, Exponents.potential]
  rw [hx]
  congr 2
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  rw [hy]

/-- The affine log of the unnormalized joint density. -/
def logKernel (e : Exponents n) (m w : Density n) (z : Space n × Space n) : ℝ :=
  1/e.p * Real.log (m.val z.1) + 1/e.r * Real.log (w.val z.2) -
  e.β * Real.log ‖z.1‖ - e.γ * Real.log ‖z.2‖ + (e.α-n) * Real.log ‖z.1-z.2‖

def observable (m w : Density n) (v : Velocity) (z : Space n × Space n) : ℝ :=
  v.1 * Real.log (m.val z.1) + v.2.1 * Real.log (w.val z.2) -
  v.2.2.1 * Real.log ‖z.1‖ - v.2.2.2 * Real.log ‖z.2‖ +
  alphaDot n v * Real.log ‖z.1-z.2‖

private theorem shift_log {e d : Exponents n} {s : ℝ} {v : Velocity} (h : Along e d v s)
    (m w : Density n) (z : Space n × Space n) :
    logKernel d m w z = logKernel e m w z + s * observable m w v z := by
  have ht := affine_alpha e d
  rw [show displacement e d = s • v from h] at ht
  simp only [Along, displacement, smul_eq_mul,
    Prod.ext_iff, Prod.smul_fst, Prod.smul_snd] at h
  rcases h with ⟨hp, hr, hb, hg⟩
  simp only [alphaDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht
  unfold logKernel observable alphaDot
  rw [sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hr, sub_eq_iff_eq_add.mp hb,
    sub_eq_iff_eq_add.mp hg, sub_eq_iff_eq_add.mp ht]
  ring

abbrev baseMeasure (n : ℕ) : Measure (Space n × Space n) := volume.prod volume

theorem frozen_integral (e : Exponents n) (m w : Density n) :
    Integrable (fun z => Real.exp (logKernel e m w z)) (baseMeasure n) ∧
    (∫ z, Real.exp (logKernel e m w z) ∂baseMeasure n) = e.pairing (inputs e m w) := by
  have hu := inputs_unit e m w
  let F := fun z : Space n × Space n => m.input e.p z.1 * (‖z.1‖ ^ (-e.β) *
    (‖z.1-z.2‖ ^ (e.α-(n:ℝ)) * ‖z.2‖ ^ (-e.γ) * w.input e.r z.2))
  have hi : Integrable F (baseMeasure n) := by
    simpa only [F, inputs, Space, finrank_euclideanSpace_fin] using
      SteinWeiss.integrable_product (μ := (volume : Measure (Space n)))
        (admissible_finrank e) hu.1 hu.2.1
  have he : (fun z => Real.exp (logKernel e m w z)) =ᵐ[baseMeasure n] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,
      Measure.quasiMeasurePreserving_snd.ae w.pos,
      Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero e),
      Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero e), ae_prod_ne e] with z hm hw hx hy hxy
    dsimp [F, logKernel, Density.input]
    rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hw,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hx), Real.rpow_def_of_pos (norm_pos_iff.mpr hy),
      Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
    simp only [← Real.exp_add]
    congr 1
    ring
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_prod F hi]
  simp only [F, Exponents.pairing, inputs, Exponents.potential, OddReflection.riesz, neg_sub, integral_const_mul]

/-- The physical Gibbs law at a maximizing pair. Its density is strictly positive
off the diagonal and axes, and the chosen log convention fills in their null sets. -/
def joint (e : Exponents n) (m w : Density n) : Measure (Space n × Space n) :=
  (baseMeasure n).withDensity fun z => ENNReal.ofReal
    (Real.exp (logKernel e m w z) / sharpConst e)

private theorem joint_meas (e : Exponents n) (m w : Density n) :
    AEMeasurable (fun z => ENNReal.ofReal
      (Real.exp (logKernel e m w z) / sharpConst e)) (baseMeasure n) :=
  ((frozen_integral e m w).1.aemeasurable.div_const _).ennreal_ofReal

theorem joint_prob {e : Exponents n} {m w : Density n}
    (h : e.pairing (inputs e m w) = sharpConst e) : IsProbabilityMeasure (joint e m w) := by
  have hp := sharpConst_pos e
  constructor
  rw [joint, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((frozen_integral e m w).1.div_const _)
      (ae_of_all _ fun z => (div_pos (Real.exp_pos _) hp).le),
    integral_div, (frozen_integral e m w).2, h, div_self hp.ne', ENNReal.ofReal_one]

/-- Finite exponential moments in every admissible displacement, including
displacements ending on a zero-weight face. -/
theorem frozen_mgf {e d : Exponents n} {s : ℝ} {v : Velocity} (h : Along e d v s)
    (m w : Density n) :
    s ∈ integrableExpSet (observable m w v) (joint e m w) ∧
    mgf (observable m w v) (joint e m w) s = d.pairing (inputs d m w) / sharpConst e := by
  have hh := joint_meas e m w
  have ht : ∀ᵐ z ∂baseMeasure n,
      ENNReal.ofReal (Real.exp (logKernel e m w z) / sharpConst e) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (z : Space n × Space n) :
      (ENNReal.ofReal (Real.exp (logKernel e m w z) / sharpConst e)).toReal •
        Real.exp (s * observable m w v z) = Real.exp (logKernel d m w z) / sharpConst e := by
    rw [ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) (sharpConst_pos e)).le,
      smul_eq_mul, shift_log h, Real.exp_add, div_mul_eq_mul_div]
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hh ht).mpr
    exact ((frozen_integral d m w).1.div_const _).congr (ae_of_all _ fun z => (he z).symm)
  · unfold mgf joint
    rw [integral_withDensity_eq_integral_toReal_smul₀ hh ht]
    simp only [he, integral_div, (frozen_integral d m w).2]

private theorem no_power (e : Exponents n) (m : Density n) {a b c : ℝ}
    (h : ∀ᵐ x, a * Real.log (m.val x) - b * Real.log ‖x‖ = c) : a = 0 ∧ b = 0 := by
  let := space_nontrivial e
  have ha : a = 0 := by
    by_contra hn
    have hi : Integrable (fun x : Space n => Real.exp (c/a) * ‖x‖ ^ (b/a)) := by
      apply m.int.congr
      filter_upwards [m.pos, ae_ne_zero e, h] with x hx hx' he
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hx'), ← Real.exp_add,
        show c/a + Real.log ‖x‖ * (b/a) = Real.log (m.val x) by field_simp; linarith,
        Real.exp_log hx]
    have hk := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos (c/a)).ne')
      (fun x : Space n => ‖x‖ ^ (b/a))).mp hi
    have hr := (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun r => r ^ (b/a))).mp hk
    apply not_integrableOn_Ioi_rpow (((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ) + b/a)
    refine hr.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [smul_eq_mul, Real.rpow_add (show 0 < x from hx), Real.rpow_natCast]
  refine ⟨ha, ?_⟩
  by_contra hb
  have hh : (fun x : Space n => ‖x‖) =ᵐ[volume] fun _ => Real.exp (-c/b) := by
    filter_upwards [ae_ne_zero e, h] with x hx he
    rw [show -c/b = Real.log ‖x‖ by rw [div_eq_iff hb]; rw [ha] at he; linarith,
      Real.exp_log (norm_pos_iff.mpr hx)]
  have hz := congrFun (Measure.eq_of_ae_eq hh continuous_norm continuous_const) 0
  exact (Real.exp_pos (-c/b)).ne' (by simpa using hz.symm)

private theorem separated_logs (e : Exponents n) {f g : Space n → ℝ} {d c : ℝ}
    (h : ∀ᵐ z ∂baseMeasure n, f z.1 + g z.2 + d * Real.log ‖z.1-z.2‖ = c) :
    d = 0 ∧ (∃ a, ∀ᵐ x, f x = a) ∧ (∃ b, ∀ᵐ y, g y = b) := by
  let := space_nontrivial e
  have hs := Measure.ae_ae_of_ae_prod h
  obtain ⟨x, hx⟩ := hs.exists
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨u, hu, hux⟩ := (hs.and (volume.ae_ne x)).exists
    have he : (fun y => ‖x-y‖) =ᵐ[volume] fun y => Real.exp ((f u-f x)/d) * ‖u-y‖ := by
      filter_upwards [hx, hu, volume.ae_ne x, volume.ae_ne u] with y h₁ h₂ hy hy'
      have hr : (f u - f x)/d = Real.log ‖x-y‖ - Real.log ‖u-y‖ := by
        rw [div_eq_iff hn]
        linarith
      rw [hr, Real.exp_sub, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)),
        Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hy'.symm)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy'.symm))]
    have hz := congrFun (Measure.eq_of_ae_eq he (by fun_prop) (by fun_prop)) x
    rw [sub_self, norm_zero] at hz
    exact (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hux))).ne hz
  refine ⟨hd, ⟨f x, ?_⟩, ⟨c-f x, ?_⟩⟩
  · filter_upwards [hs] with u hu
    obtain ⟨y, hy, hy'⟩ := (hx.and hu).exists
    simp only [hd, zero_mul, add_zero] at hy hy'
    linarith
  · filter_upwards [hx] with y hy
    simp only [hd, zero_mul, add_zero] at hy
    linarith

/-- Section 8, including dimension one. Proportionality of two distances a.e.
would extend by continuity to the first pole. A pure power is never integrable
on the whole Euclidean space. No regularity of either density is needed. -/
theorem observable_nonconstant (e : Exponents n) (m w : Density n) {v : Velocity} (hv : v ≠ 0) :
    Nonconstant (joint e m w) (observable m w v) := by
  intro c h
  have h' := (ae_withDensity_iff' (joint_meas e m w)).mp h
  let f := fun x => v.1 * Real.log (m.val x) - v.2.2.1 * Real.log ‖x‖
  let g := fun y => v.2.1 * Real.log (w.val y) - v.2.2.2 * Real.log ‖y‖
  have hs : ∀ᵐ z ∂baseMeasure n, f z.1 + g z.2 + alphaDot n v * Real.log ‖z.1-z.2‖ = c := by
    filter_upwards [h'] with z hz
    have he := hz (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (sharpConst_pos e))).ne'
    dsimp [observable] at he
    dsimp [f, g]
    linarith
  obtain ⟨_, ⟨_, hf⟩, ⟨_, hg⟩⟩ := separated_logs e hs
  obtain ⟨h₁,h₃⟩ := no_power e m hf
  obtain ⟨h₂,h₄⟩ := no_power e w hg
  exact hv (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄)))

/-! ## Strict log convexity without a differentiability or gap hypothesis -/

private theorem strict_exp_mean {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {Z : X → ℝ} (hi : Integrable Z π)
    (hn : Nonconstant π Z) {s : ℝ} (hs : s ≠ 0) (he : s ∈ integrableExpSet Z π) :
    s * (∫ z, Z z ∂π) < cgf Z π s := by
  let a := s * (∫ z, Z z ∂π)
  let D := fun z => Real.exp (s * Z z - a) - ((s * Z z - a) + 1)
  have he' : Integrable (fun z => Real.exp (s * Z z - a)) π := by
    simp only [Real.exp_sub]
    exact (integrable_of_mem_integrableExpSet he).div_const _
  have hi' : Integrable (fun z => s * Z z - a) π := (hi.const_mul s).sub (integrable_const a)
  have hi'' : Integrable (fun z => s * Z z - a + 1) π := hi'.add (integrable_const 1)
  have hD : Integrable D π := he'.sub (hi'.add (integrable_const 1))
  have hp : 0 ≤ᵐ[π] D := ae_of_all _ fun z => sub_nonneg.mpr (Real.add_one_le_exp _)
  have hne : (∫ z, D z ∂π) ≠ 0 := by
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg_ae hp hD).mp h
    apply hn (∫ z, Z z ∂π)
    filter_upwards [hh] with z hz
    by_contra hne
    have hlt : s * Z z - a + 1 < Real.exp (s * Z z - a) := Real.add_one_lt_exp (sub_ne_zero.mpr (fun heq => hne (mul_left_cancel₀ hs heq)))
    exact (sub_pos.mpr hlt).ne' hz
  have hd := (integral_nonneg_of_ae hp).lt_of_ne (Ne.symm hne)
  unfold D at hd
  rw [integral_sub he' hi'',
    integral_add hi' (integrable_const 1), integral_sub (hi.const_mul s) (integrable_const a),
    integral_const_mul, integral_const, integral_const] at hd
  simp only [probReal_univ, one_smul, Real.exp_sub, integral_div, a, sub_self, zero_add] at hd
  have hm : Real.exp a < mgf Z π s := (one_lt_div (Real.exp_pos a)).mp (sub_pos.mp hd)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos a).trans hm)).mpr hm

theorem log_support {e d : Exponents n} {m w : Density n} {s : ℝ} {v : Velocity}
    (hf : e.pairing (inputs e m w) = sharpConst e) (h : Along e d v s) :
    logSharp e + cgf (observable m w v) (joint e m w) s ≤ logSharp d := by
  let := joint_prob hf
  have hp := sharpConst_pos e
  obtain ⟨hi, hm⟩ := frozen_mgf h m w
  have hle := (le_abs_self _).trans (abs_pairing_le_sharpConst_unit d (inputs_unit d m w))
  have hpos := mgf_pos (integrable_of_mem_integrableExpSet hi)
  rw [hm] at hpos
  unfold logSharp cgf
  rw [hm, Real.log_div ((div_pos_iff_of_pos_right hp).mp hpos).ne' hp.ne']
  linarith [Real.log_le_log ((div_pos_iff_of_pos_right hp).mp hpos) hle]

/-- Any two-sided affine direction at a point has a strict supporting plane.
The expectation is computed with the actual extremizing joint law. -/
theorem strict_support {e d : Exponents n} {m w : Density n} {s : ℝ} {v : Velocity}
    (hf : e.pairing (inputs e m w) = sharpConst e) (h : Along e d v s)
    (hs : s ≠ 0) (hv : v ≠ 0)
    (hi : 0 ∈ interior (integrableExpSet (observable m w v) (joint e m w))) :
    logSharp e + s * (∫ z, observable m w v z ∂joint e m w) < logSharp d := by
  let := joint_prob hf
  exact (add_lt_add_right (strict_exp_mean (integrable_of_mem_interior_integrableExpSet hi)
    (observable_nonconstant e m w hv) hs (frozen_mgf h m w).1) _).trans_le (log_support hf h)

/-- Exact four-coordinate affine parametrization on an arbitrary interval. -/
def AffineOn (I : Set ℝ) (E : ℝ → Exponents n) (v : Velocity) : Prop :=
  ∀ t ∈ I, ∀ u ∈ I, Along (E t) (E u) v (u-t)

theorem interior_exp {I : Set ℝ} {E : ℝ → Exponents n} {v : Velocity} {t : ℝ}
    (h : AffineOn I E v) (ht : t ∈ interior I) (m w : Density n) :
    0 ∈ interior (integrableExpSet (observable m w v) (joint (E t) m w)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hs : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (show Continuous (fun s : ℝ => t + s) by fun_prop).tendsto 0
  filter_upwards [hs.eventually (mem_interior_iff_mem_nhds.mp ht)] with s hts
  have ha := h t (interior_subset ht) _ hts
  rw [add_sub_cancel_left] at ha
  exact (frozen_mgf ha m w).1

private theorem between_exp {e d f : Exponents n} {s t : ℝ} {v : Velocity}
    (hd : Along e d v s) (hf : Along e f v t) (hs : s < 0) (ht : 0 < t)
    (m w : Density n) :
    0 ∈ interior (integrableExpSet (observable m w v) (joint e m w)) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hs ht)
    (convex_integrableExpSet.ordConnected.out (frozen_mgf hd m w).1 (frozen_mgf hf m w).1))

/-- Strict convexity for the unrestricted sharp physical constant in every
nonzero affine direction. The endpoint weights are allowed to vanish. -/
theorem sharp_constant_log_convexity_unconditional {I : Set ℝ} {E : ℝ → Exponents n}
    {v : Velocity} (hi : Convex ℝ I) (h : AffineOn I E v) (hv : v ≠ 0) :
    StrictConvexOn ℝ I (fun t => Real.log (E t).sharp.toReal) := by
  refine ⟨hi, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let t := a • x + b • y
  have ht : t ∈ I := hi hx hy ha.le hb.le hab
  have htx := h t ht x hx
  have hty := h t ht y hy
  have he : a * (x-t) + b * (y-t) = 0 := by
    have h₁ : a*x + b*y = t := rfl
    linear_combination h₁ - t * hab
  have hne : x-t ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_add] at he
    exact hxy ((sub_eq_zero.mp hz).trans
      (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb.ne')).symm)
  have hne' : y-t ≠ 0 := by
    intro hz
    rw [hz, mul_zero, add_zero] at he
    exact hne ((mul_eq_zero.mp he).resolve_left ha.ne')
  obtain ⟨m, w, hf⟩ := exists_frozen (E t)
  have hi' : 0 ∈ interior (integrableExpSet (observable m w v) (joint (E t) m w)) := by
    rcases lt_or_gt_of_ne hne with hs|hs
    · exact between_exp htx hty hs (pos_of_mul_pos_right
        (show 0 < b * (y-t) by linarith [mul_neg_of_pos_of_neg ha hs]) hb.le) _ _
    · exact between_exp hty htx (neg_of_mul_neg_right
        (show b * (y-t) < 0 by linarith [mul_pos ha hs]) hb.le) hs _ _
  have hx' := mul_lt_mul_of_pos_left (strict_support hf htx hne hv hi') ha
  have hy' := mul_lt_mul_of_pos_left (strict_support hf hty hne' hv hi') hb
  change logSharp (E t) < a * logSharp (E x) + b * logSharp (E y)
  have hz := congrArg (· * (∫ z, observable m w v z ∂joint (E t) m w)) he
  have hu := congrArg (· * logSharp (E t)) hab
  linarith only [hx', hy', hz, hu]

/-! ## Envelope formula and a quantitative curvature bound -/

private theorem second_min {F : ℝ → ℝ} {t : ℝ} (h : IsLocalMin F t)
    (hd : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ F x)
    (hd' : DifferentiableAt ℝ (deriv F) t) : 0 ≤ deriv (deriv F) t := by
  by_contra! hn
  have hl := hd'.hasDerivAt.tendsto_slope.eventually (gt_mem_nhds hn)
  have hm : ∀ᶠ x in 𝓝 t, F t ≤ F x := h
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp
    ((hm.and hd).and (eventually_nhdsWithin_iff.mp hl))
  let b := t + δ / 2
  have hb : t < b := by dsimp [b]; linarith
  have hsub (x : ℝ) (hx : x ∈ Icc t b) : dist x t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    dsimp [b] at hx
    linarith [hx.2]
  obtain ⟨x, hx, hsl⟩ := exists_deriv_eq_slope F hb
    (fun y hy => (he (hsub y hy)).1.2.continuousAt.continuousWithinAt)
    (fun y hy => (he (hsub y (Ioo_subset_Icc_self hy))).1.2.differentiableWithinAt)
  have hneg := (he (hsub x (Ioo_subset_Icc_self hx))).2 (ne_of_gt hx.1)
  rw [slope_def_field, h.deriv_eq_zero, sub_zero, hsl] at hneg
  exact hneg.not_ge (div_nonneg
    (div_nonneg (sub_nonneg.mpr (he (hsub b (right_mem_Icc.mpr hb.le))).1.1)
      (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr hx.1.le))

section Envelope

variable {I : Set ℝ} {E : ℝ → Exponents n} {v : Velocity} {t : ℝ} {m w : Density n}

private theorem contact (h : AffineOn I E v) (ht : t ∈ interior I)
    (hf : (E t).pairing (inputs (E t) m w) = sharpConst (E t)) :
    IsLocalMin (fun u => logSharp (E u) -
      cgf (observable m w v) (joint (E t) m w) (u-t)) t := by
  let := joint_prob hf
  have ht' : ∀ᶠ u in 𝓝 t, u ∈ I := mem_interior_iff_mem_nhds.mp ht
  filter_upwards [ht'] with u hu
  rw [sub_self, cgf_zero, sub_zero, le_sub_iff_add_le]
  exact log_support hf (h _ (interior_subset ht) u hu)

/-- Hellmann–Feynman formula on an affine line. Only differentiability of
the optimized scalar value at this point is used, with no differentiability
assumption on the maximizing densities. -/
theorem first_variation (h : AffineOn I E v) (ht : t ∈ interior I)
    (hf : (E t).pairing (inputs (E t) m w) = sharpConst (E t))
    (hd : DifferentiableAt ℝ (fun u => logSharp (E u)) t) :
    HasDerivAt (fun u => logSharp (E u))
      (∫ z, observable m w v z ∂joint (E t) m w) t := by
  let := joint_prob hf
  have hi := interior_exp h ht m w
  have hc := (analyticAt_cgf hi).differentiableAt.hasDerivAt
  have hg := hc.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have he := (contact h ht hf).hasDerivAt_eq_zero (hd.hasDerivAt.sub hg)
  rw [mul_one, deriv_cgf_zero hi, probReal_univ, div_one] at he
  exact (sub_eq_zero.mp he) ▸ hd.hasDerivAt

/-- The actual Hessian dominates the variance in every direction where the
first derivative exists in a neighborhood and is differentiable at the point.
In particular it cannot be singular at any twice differentiable interior point. -/
theorem hessian_lower_bound (h : AffineOn I E v) (ht : t ∈ interior I) (hv : v ≠ 0)
    (hf : (E t).pairing (inputs (E t) m w) = sharpConst (E t))
    (hd : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => logSharp (E u)) x)
    (h₂ : DifferentiableAt ℝ (deriv (fun u => logSharp (E u))) t) :
    0 < Stability.variance (joint (E t) m w) (observable m w v) ∧
      Stability.variance (joint (E t) m w) (observable m w v) ≤
        deriv (deriv (fun u => logSharp (E u))) t := by
  let := joint_prob hf
  let π := joint (E t) m w
  let Z := observable m w v
  let G := cgf Z π
  let L := fun u => logSharp (E u)
  have hi : 0 ∈ interior (integrableExpSet Z π) := interior_exp h ht m w
  have ha : AnalyticAt ℝ G 0 := analyticAt_cgf hi
  have hm : MemLp Z 2 π := by simpa using memLp_of_mem_interior_integrableExpSet hi 2
  refine ⟨Stability.variance_pos hm (observable_nonconstant _ _ _ hv), ?_⟩
  have hdg : ∀ᶠ u in 𝓝 t, HasDerivAt (fun y => G (y-t)) (deriv G (u-t)) u := by
    have ht' : Tendsto (fun u : ℝ => u-t) (𝓝 t) (𝓝 0) := by
      simpa using ((hasDerivAt_id' t).sub_const t).continuousAt.tendsto
    filter_upwards [ht'.eventually (isOpen_interior.eventually_mem hi)] with u hu
    have hh : DifferentiableAt ℝ G (u-t) := (analyticAt_cgf hu).differentiableAt
    simpa only [Function.comp_def, mul_one] using hh.hasDerivAt.comp u
      ((hasDerivAt_id' u).sub_const t)
  let F := fun u => L u - G (u-t)
  have he : deriv F =ᶠ[𝓝 t] fun u => deriv L u - deriv G (u-t) := by
    filter_upwards [hd, hdg] with u hu hg
    exact (hu.hasDerivAt.sub hg).deriv
  have hgg := ha.deriv.differentiableAt.hasDerivAt.comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hd₂ : HasDerivAt (deriv F) (deriv (deriv L) t - deriv (deriv G) 0) t := by
    rw [mul_one] at hgg
    exact (h₂.hasDerivAt.sub hgg).congr_of_eventuallyEq he
  have hnn := second_min (contact h ht hf)
    ((hd.and hdg).mono fun u hu => hu.1.sub hu.2.differentiableAt) hd₂.differentiableAt
  change 0 ≤ deriv (deriv F) t at hnn
  rw [hd₂.deriv] at hnn
  have hc : deriv (deriv G) 0 = Stability.variance π Z := by
    have hh := iteratedDeriv_two_cgf_eq_integral hi
    rw [iteratedDeriv_succ, iteratedDeriv_one, mgf_zero, div_one, deriv_cgf_zero hi,
      probReal_univ, div_one] at hh
    simpa only [zero_mul, Real.exp_zero, mul_one, Stability.variance, centered] using hh
  rw [hc] at hnn
  exact sub_nonneg.mp hnn

end Envelope

/-! ## The median-slice implicit function and its energy -/

section Chart
open TailsAndChart
open ChartEstimates (model)
open SecantSpectrum (standardPole standardPole_unit standardData standardParameters)

/-- Multiplying the phase by its sign recovers the energy integrand almost
everywhere. This transfers the full local derivative bound to the energy. -/
private theorem unsigned_phase {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → ℝ → ℝ} {x : H} (h : DominatedPhase (fun y t => Real.sign t * F y t) x) :
    ContDiffAt ℝ 1 (fun y => ∫ t, F y t) x := by
  have hk : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hs : ∀ᵐ t : ℝ, ‖Real.sign t‖ ≤ 1 :=
    ae_of_all _ fun t => by unfold Real.sign; split_ifs <;> norm_num
  let G := fun y t => Real.sign t * (Real.sign t * F y t)
  let g : DominatedPhase G x := {
    U := h.U
    op := h.op
    mem := h.mem
    d := fun y t => Real.sign t • h.d y t
    b := h.b
    integrable := fun y hy => (h.integrable y hy).bdd_mul hk.aestronglyMeasurable hs
    measurable := fun y hy v => hk.aestronglyMeasurable.mul (h.measurable y hy v)
    bound := h.bound
    dom := by
      filter_upwards [h.dom, hs] with t ht hst y hy
      exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hst).trans (ht y hy))
    cont := h.cont.mono fun t ht => (continuousOn_const (c := Real.sign t)).smul ht
    diff := h.diff.mono fun t ht y hy => (ht y hy).const_smul (Real.sign t)
  }
  have he : (fun y => ∫ t, F y t) = fun y => ∫ t, G y t := by
    funext y
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    rcases lt_or_gt_of_ne ht with ht|ht
    · simp [G, Real.sign_of_neg ht]
    · simp [G, Real.sign_of_pos ht]
  rw [he]
  exact g.smooth

def mass (p : Cylinder) (u : Raw) := ∫ t, power (p.P+1) u.1 t

private theorem model_rows (e : Exponents n) :
    (∃ w₀, Kernel (model e).B w₀ (model e).G ∧ Kernel (model e).A w₀ (rev (model e).G)) ∧
    MovingPlanes.Separated (model e).G ∧ MovingPlanes.Separated (rev (model e).G) := by
  have he := standardPole_unit (n := n) (by exact_mod_cast e.admissible.dim)
  have hk := subcritical_path (p := fun _ : Unit => model e)
    (l := fun _ => (n:ℝ)-e.α) () (fun _ => A_pos e) (fun _ => B_pos e)
    (fun _ => ⟨P_pos e, Q_pos e, e.product⟩) continuousAt_const continuousAt_const
    continuousAt_const continuousAt_const (fun _ => lambda_pos e)
    (fun _ => sub_lt_self _ e.admissible.order) continuous_const he (fun _ _ _ => rfl)
  exact ⟨hk.kernels (), spherical_separated he (lambda_pos e) (A_pos e) (B_pos e)
    (p := model e) (fun _ _ => rfl)⟩

def chartValue (C : ℝ → Cylinder) (t : ℝ) (g : ℝ → Tangent) (u : ℝ) :=
  forward (frozen (C t)) (C u) (g u)

/-- A local C¹ branch in the fixed two-ended chart, with physical reconstruction,
vanishing multiplier, local uniqueness and C¹ dependence of its mass. -/
theorem implicit_branch {E : ℝ → Exponents n} {t : ℝ} {x : Fields}
    (hx : x ∈ fiber (model (E t))) {D : RadialData}
    (law : RadialLaw D (model (E t)) (fields x))
    (hm : (E t).P * (E t).Q * D.second = 1)
    (est : TailsAndChart.ChartEstimates (model ∘ E) t (fields x)) :
    let C := model ∘ E
    let a := frozen (C t)
    let y := inverseCoord a (C t) (fields x)
    ∃ g : ℝ → Tangent, g t = y ∧ ContDiffAt ℝ 1 g t ∧ chartValue C t g t = fields x ∧
      ContDiffAt ℝ 1 (fun u => mass (C u) (chartValue C t g u)) t ∧
      (∀ᶠ q in 𝓝 (t,y), residual a C q = 0 ↔ g q.1 = q.2) ∧
      ∀ᶠ u in 𝓝 t, (g u).2 = 0 ∧ ∃ z ∈ fiber (C u), chartValue C t g u = fields z := by
  intro C a y
  obtain ⟨⟨_, k, j⟩, sg, sj⟩ := model_rows (E t)
  have hp := P_pos (E t)
  have hq := Q_pos (E t)
  have hpq := (E t).product
  have hc : Compatible a (C t) := compatible_frozen (A_pos (E t)) (B_pos (E t)) hp hpq
  obtain ⟨hz, hf, hv, hl, hr⟩ := hx
  obtain ⟨z,hz',_⟩ := physical_lift k j hf hv hl hr hp hq hpq hc hz.1
  have base := centered_lift (C := C) (r := t) (a := a) hz ⟨z,hz'⟩
  have hroot : residual a C (t,y) = 0 := base.1
  obtain ⟨δ,hδ,hb⟩ := positive_coordinates k j hf hv hl hr hp hq hpq hc hz.1
  have reg := positive_root k j hp hq sg sj hδ (hb _ (Metric.mem_ball_self hδ)) hroot
  have hreg : Regular (C t).P (fields x).1 ∧ Regular (C t).Q (fields x).2 ∧
      LogBound (fields x).1 ∧ LogBound (fields x).2 := by
    rw [← base.2]
    exact reg.2.2
  obtain ⟨hu, hw, bu, bw⟩ := hreg
  obtain ⟨d, hd, he⟩ := law.scale k j hp hq hu hw bu bw hz.1
  have hs : ContDiffAt ℝ 1 (residual a C) (t,y) :=
    residual_smooth est.first est.second est.phase
  obtain ⟨scores, obs⟩ := physical_scores (a := a) (C := C) (r := t) k j hp hq hδ hb
    hs.differentiableAt_one hroot base.2 hu hw law d hd he
  have hi : (linearization a C (t,y)).IsInvertible :=
    linearization_invertible est.first est.second est.phase scores hp hpq hm hu obs
      (congrArg Prod.fst base.2)
  let g := hs.implicitFunction one_ne_zero hi
  have hg : g t = y := hs.implicitFunction_apply_self one_ne_zero hi
  have hg' : ContDiffAt ℝ 1 g t := hs.contDiffAt_implicitFunction one_ne_zero hi
  have hq' : ∀ᶠ q in 𝓝 (t,y), residual a C q = 0 ↔ g q.1 = q.2 := by
    rw [← hroot]
    exact hs.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  have hm' : ContDiffAt ℝ 1 (fun q : ℝ × Tangent => mass (C q.1) (forward a (C q.1) q.2))
      (t,y) := unsigned_phase (F := fun q : ℝ × Tangent =>
        power ((C q.1).P+1) (forward a (C q.1) q.2).1) est.phase
  refine ⟨g,hg,hg',by unfold chartValue; rw [hg]; exact base.2,?_,hq',?_⟩
  · rw [← hg] at hm'
    exact hm'.comp (f := fun u => (u, g u)) t (contDiffAt_id.prodMk hg')
  have hm₀ : Tendsto (fun u => (u,g u)) (𝓝 t) (𝓝 (t,y)) := by
    rw [← hg]
    exact continuousAt_id.tendsto.prodMk_nhds hg'.continuousAt.tendsto
  have hv₀ : Tendsto (fun u => (g u).1) (𝓝 t) (𝓝 y.1) := by
    rw [← hg]
    exact hg'.continuousAt.fst.tendsto
  filter_upwards [hm₀.eventually hq', hv₀.eventually (Metric.ball_mem_nhds y.1 hδ)] with u he' hu'
  obtain ⟨⟨_, k', j'⟩, sg', sj'⟩ := model_rows (E u)
  obtain ⟨hξ, hphys, hu₀, hv₁, _⟩ := positive_root k' j' (P_pos (E u)) (Q_pos (E u))
    sg' sj' hδ (hb _ hu') (show residual a C (u,g u) = 0 from he'.mpr rfl)
  obtain ⟨z, hz⟩ := fields_space.realizes _ hu₀.diff.continuous hv₁.diff.continuous
    (hu₀.cocompact (P_pos (E u))) (hv₁.cocompact (Q_pos (E u)))
  exact ⟨hξ, z, show physicalSolution (C u) (fields z) by rw [hz]; exact hphys, hz.symm⟩

/-- The fixed-order C¹ branch for a general spectral base, allowing sublinear powers. -/
theorem branch_of_path {E : ℝ → Exponents n} {t : ℝ} {x : Fields}
    (hx : x ∈ fiber (model (E t))) {D : RadialData}
    (law : RadialLaw D (model (E t)) (fields x))
    (hm : (E t).P * (E t).Q * D.second = 1)
    (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (ha : ContDiffAt ℝ 1 (fun u => (E u).a - (E u).β) t)
    (hb : ContDiffAt ℝ 1 (fun u => (E u).b - (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).P) t)
    (hq : ContDiffAt ℝ 1 (fun u => (E u).Q) t) :
    let C := model ∘ E
    ∃ g : ℝ → Tangent, ContDiffAt ℝ 1 g t ∧ chartValue C t g t = fields x ∧
      ContDiffAt ℝ 1 (fun u => mass (C u) (chartValue C t g u)) t ∧
      ∀ᶠ u in 𝓝 t, (g u).2 = 0 ∧ ∃ z ∈ fiber (C u), chartValue C t g u = fields z := by
  intro C
  have he := standardPole_unit (n := n) (by exact_mod_cast (E t).admissible.dim)
  have H : TailsAndChart.ChartEstimates C t (fields x) :=
    ChartEstimates.of_path (C := C) he (lambda_pos (E t))
      (sub_lt_self _ (E t).admissible.order) ha hb hp hq
      (A_pos (E t)) (B_pos (E t)) (P_pos (E t)) (Q_pos (E t)) (E t).product
      (hl.mono fun u hu => (Riesz.steinWeiss (E u).admissible).sumAB.trans (by rw [hu]))
      (hl.mono fun u hu _ _ => by simp only [C, Function.comp_apply, model, hu]) hx
  obtain ⟨g,_,hg,hg',hM,_,hu⟩ := implicit_branch (E := E) hx law hm H
  exact ⟨g,hg,hg',hM,hu⟩

open PDE.Analysis.Rearrangement

/-- An antitone radial function dominates its rearrangement off the origin.
Equality follows from conservation of the moment. -/
theorem radial_eq_star [Nonempty (Fin n)] {q : ℝ} (hq : 0 < q) {u : Space n → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) (hr : RadialAntitonePos u) :
    u =ᵐ[volume] Rearrangement.realStar u := by
  let v := Rearrangement.realStar u
  have hv (x) : 0 ≤ v x := ENNReal.toReal_nonneg
  have he (x : Space n) (hx : x ≠ 0) : v x ≤ u x := by
    have hl : symmDecr volume (fun y => ‖u y‖ₑ) x ≤ ‖u x‖ₑ := by
      by_contra! h
      apply ((lt_symmDecr_iff.mp h).not_ge)
      apply measure_mono
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      by_contra! hn
      change ‖u x‖ₑ < ‖u y‖ₑ at hy
      rw [Real.enorm_eq_ofReal (hr.1 x), Real.enorm_eq_ofReal (hr.1 y)] at hy
      exact hy.not_ge (ENNReal.ofReal_le_ofReal (hr.2 x y hx hn))
    have hh := ENNReal.toReal_mono enorm_ne_top hl
    rwa [Real.enorm_eq_ofReal (hr.1 x), ENNReal.toReal_ofReal (hr.1 x)] at hh
  have hi {f : Space n → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
      Integrable (fun x => |f x| ^ q) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have h₁ := hi hu
  have h₂ := hi (Rearrangement.realStar_memLp hq hu).1
  have hh : (fun x => |u x| ^ q - |v x| ^ q) =ᵐ[volume] 0 := by
    have hint : Integrable (fun x => |u x| ^ q - |v x| ^ q) volume := h₁.sub h₂
    have hnn : 0 ≤ᵐ[volume] fun x => |u x| ^ q - |v x| ^ q := by
      filter_upwards [volume.ae_ne (0 : Space n)] with x hx
      apply sub_nonneg.mpr
      rw [abs_of_nonneg (hv x), abs_of_nonneg (hr.1 x)]
      exact Real.rpow_le_rpow (hv x) (he x hx) hq.le
    apply (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
    unfold v
    rw [integral_sub h₁ h₂, Rearrangement.integral_realStar_pow hq hu, sub_self]
  filter_upwards [hh] with x hx
  have hh' := sub_eq_zero.mp hx
  rw [abs_of_nonneg (hv x), abs_of_nonneg (hr.1 x)] at hh'
  exact (Real.rpow_left_inj (hr.1 x) (hv x) hq.ne').mp hh'

private theorem radial_solution (e : Exponents n) :
    ∃ u : Pair n, e.solves u ∧ u.2 =ᵐ[volume] Rearrangement.realStar u.2 ∧
      (∫ x, u.1 x ^ (e.P+1)) = sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ)) := by
  let := finNonempty e
  obtain ⟨f, hf, hc, _, hr, _⟩ := exists_extremal e
  have hpos := hc.symm ▸ sharpConst_pos e
  obtain ⟨_, _, hl⟩ := e.steinWeiss
  obtain ⟨_, _, hk⟩ := e.steinWeiss_swap
  have hs := e.potential_pos hf.1.2.1 (hf.2.1.mono fun _ h => h.2)
    (unit_support (r_pos e) hf.1.2.2.2)
  have hs' := (swapExp e).potential_pos hf.1.1 (hf.2.1.mono fun _ h => h.1)
    (unit_support (p_pos e) hf.1.2.2.1)
  have hadj (g : Space n → ℝ) (hg : MemLp g (ENNReal.ofReal e.r) volume) :
      (∫ x, f.1 x * e.potential e.β e.γ g x) = ∫ y, g y * e.potential e.γ e.β f.1 y := by
    simpa only [SteinWeiss.weighted, Exponents.potential, OddReflection.riesz, neg_sub,
      Space, finrank_euclideanSpace_fin] using SteinWeiss.adjoint (μ := (volume : Measure (Space n)))
        (admissible_finrank e) hf.1.1 hg
  have h := MorseCompactness.extremal_to_solves e hf hpos (hl hf.1.2.1).2.1
    (hk hf.1.1).2.1 hs hs' hadj
  rw [hc] at h
  let B := sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ))
  have hB : 0 < B := Real.rpow_pos_of_pos (sharpConst_pos e) _
  let u : Pair n := (fun x => B ^ (1 / (e.P + 1)) * f.1 x ^ (e.p - 1),
    fun x => B ^ (1 / (e.Q + 1)) * f.2 x ^ (e.r - 1))
  have hu : e.solves u := h.1
  refine ⟨u, hu, radial_eq_star (rConj_pos e) hu.2.2.1 ⟨?_,?_⟩, h.2.1⟩
  · exact fun x => mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg (hr.1 x) _)
  · exact fun x y hx hxy => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr.1 y) (hr.2 x y hx hxy) (sub_pos.mpr (r_gt_one e)).le)
      (Real.rpow_nonneg hB.le _)

private theorem fiber_eq (e : Exponents n) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    fiber (model e) = SecantSpectrum.normalizedFiber (standardParameters e hp hq) := by
  let d := standardData e hp hq ho
  have hh (z : ℝ) (hz : z ≠ 0) : d.system.G z = (model e).G z := by
    change _ = MovingPlanes.sphericalLag ((n:ℝ)-e.α) (e.a-e.β) (e.b-e.γ) (standardPole n) z
    have hs : e.a-e.β+(e.b-e.γ) = (n:ℝ)-e.α := (Riesz.steinWeiss e.admissible).sumAB
    rw [← hs]
    cases n with
    | zero => have h := e.admissible.dim; norm_num at h
    | succ n =>
      cases n <;> exact (standardData e hp hq ho).sphericalLag (standardData e hp hq ho).geometry
        (standardData e hp hq ho).angular z hz
  rw [← ChartEstimates.standard_fiber e hp hq ho]
  ext x
  have ht : T (model e) 0 (fields x) = T d.system 0 (fields x) := by
    apply Prod.ext
    · funext y
      apply congrArg (Real.exp (0 * ψ y) * ·)
      apply integral_congr_ae
      filter_upwards [volume.ae_ne 0] with z hz
      exact congrArg (· * (fields x).2 (y-z) ^ e.Q) (hh z hz).symm
    · funext y
      apply integral_congr_ae
      filter_upwards [volume.ae_ne 0] with z hz
      exact congrArg (· * (fields x).1 (y+z) ^ e.P) (hh z hz).symm
  exact ⟨fun h => ⟨⟨h.1.1.trans ht,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.1.1.trans ht.symm,h.1.2⟩,h.2⟩⟩

private theorem radial_energy (e : Exponents n) {hp : 1 ≤ e.P} {hq : 1 ≤ e.Q}
    (z : Secant.Solution (standardParameters e hp hq)) {u : Pair n}
    (hu : ∀ᵐ x, u.1 x = Secant.physical e.β z.X ‖x‖)
    (hc : (∫ x, u.1 x ^ (e.P+1)) = sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ))) :
    MovingPlanes.surface n * (∫ t, Secant.cylinder (e.a-e.β) z.X t ^ (e.P+1)) =
      sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ)) := by
  let _ : NeZero n := ⟨(nat_dim_pos e).ne'⟩
  let F := fun r => Secant.physical e.β z.X r ^ (e.P+1)
  have hh : (∫ y : Space n, F ‖y‖) = sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ)) :=
    (integral_congr_ae (hu.mono fun _ h => congrArg (fun b : ℝ => b ^ (e.P+1)) h.symm)).trans hc
  have hi : Integrable (fun y : Space n => F ‖y‖) :=
    Integrable.of_integral_ne_zero (hh.trans_ne (Real.rpow_pos_of_pos (sharpConst_pos e) _).ne')
  rw [← hh, (MovingPlanes.polar_log F hi).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hn : e.a * (e.P+1) = n := div_mul_cancel₀ _ (pConj_pos e).ne'
  have hp' := (z.x.1 _ (Real.exp_pos t)).le
  simp only [F, MovingPlanes.R, Secant.physical, Secant.factor, Secant.cylinder,
    Real.mul_rpow (Real.exp_pos _).le hp', ← Real.exp_mul]
  have he : (e.a-e.β)*t*(e.P+1) = (n:ℝ)*t + t*(-e.β)*(e.P+1) := by
    linear_combination t * hn
  rw [he, Real.exp_add]
  ring

/-- Identification of the median fiber with a singleton, and of its actual
energy with the unrestricted sharp constant, including the polar area factor. -/
theorem singleton_energy (e : Exponents n) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ x, fiber (model e) = {x} ∧ MovingPlanes.surface n * mass (model e) (fields x) =
      sharpConst e ^ (-(n:ℝ) / (e.α-e.β-e.γ)) := by
  let d := standardData e hp hq ho
  obtain ⟨u,hu,hstar,hc⟩ := radial_solution e
  obtain ⟨z,hz,_⟩ := SecantSpectrum.star_realization hp hq ho hu hstar
  have he := standardPole_unit (n := n) (by exact_mod_cast e.admissible.dim)
  have hur := (Rearrangement.representative_solves e he hu hstar).1
  have hphys : ∀ᵐ x, u.1 x = Secant.physical e.β z.X ‖x‖ := by
    filter_upwards [ae_ne_zero e, hur] with x hx hy
    simpa only [sub_zero] using hy.trans (hz.2 x hx).1
  have hmass := radial_energy e z hphys hc
  obtain ⟨x,hx⟩ := d.pinned_singleton z
  refine ⟨x,(fiber_eq e hp hq ho).trans hx,?_⟩
  have hx' : x ∈ SecantSpectrum.normalizedFiber (standardParameters e hp hq) :=
    hx.symm ▸ mem_singleton x
  obtain ⟨w, hw, _⟩ := hx'
  obtain ⟨s, hs, _⟩ := d.sameScale w z
  have hu' (t : ℝ) : x.1 t = Secant.cylinder (e.a-e.β) z.X (t+s) := by
    rw [congrFun hw t, Secant.cylinder_shift]
    exact congrArg (Real.exp ((e.a-e.β)*t) * ·) (hs (Real.exp_pos t)).symm
  change MovingPlanes.surface n * (∫ t, x.1 t ^ (e.P+1)) = _
  simp_rw [hu']
  rw [integral_add_right_eq_self (fun t => Secant.cylinder (e.a-e.β) z.X t ^ (e.P+1))]
  exact hmass

/-- The sharp power of the energy at an actual median solution. -/
theorem sharp_of_fiber (e : Exponents n) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2)
    {x : Fields} (hx : x ∈ fiber (model e)) :
    0 < MovingPlanes.surface n * mass (model e) (fields x) ∧
    sharpConst e = (MovingPlanes.surface n * mass (model e) (fields x)) ^
      ((e.α-e.β-e.γ)/(-(n:ℝ))) := by
  obtain ⟨z,hz,he⟩ := singleton_energy e hp hq ho
  rw [hz, mem_singleton_iff] at hx
  rw [hx, he]
  have hn := dim_pos e
  have hδ := alpha_net_pos e
  refine ⟨Real.rpow_pos_of_pos (sharpConst_pos e) _, ?_⟩
  rw [← Real.rpow_mul (sharpConst_pos e).le, div_mul_div_cancel₀ hδ.ne',
    div_self (neg_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Spectral and extremal assembly on fixed-order C¹ curves
in the standard secant range. The local branch belongs to the actual median
fiber in physical variables. Both the sharp and log-sharp values are C¹. -/
theorem smooth_dependence_unconditional {E : ℝ → Exponents n} {t : ℝ}
    (ho : (E t).α ≤ 2) (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (hs : ∀ᶠ u in 𝓝 t, 1 ≤ (E u).P ∧ 1 ≤ (E u).Q)
    (hβ : ContDiffAt ℝ 1 (fun u => (E u).β) t)
    (hγ : ContDiffAt ℝ 1 (fun u => (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).p) t)
    (hr : ContDiffAt ℝ 1 (fun u => (E u).r) t) :
    (∃ g : ℝ → Tangent, ContDiffAt ℝ 1 g t ∧
      ∀ᶠ u in 𝓝 t, (g u).2 = 0 ∧ ∃ z, fiber (model (E u)) = {z} ∧
        chartValue (model ∘ E) t g u = fields z) ∧
    ContDiffAt ℝ 1 (fun u => (E u).sharp.toReal) t ∧
    ContDiffAt ℝ 1 (fun u => Real.log (E u).sharp.toReal) t := by
  obtain ⟨hP₀,hQ₀⟩ := hs.self_of_nhds
  obtain ⟨x,hx,_⟩ := singleton_energy (E t) hP₀ hQ₀ ho
  have hxf : x ∈ fiber (model (E t)) := hx.symm ▸ mem_singleton x
  obtain ⟨D,⟨law⟩,hm,_⟩ := ChartEstimates.diagonal _ hP₀ hQ₀ ho hxf
  have hP : ContDiffAt ℝ 1 (fun u => (E u).P) t :=
    contDiffAt_const.div (hp.sub contDiffAt_const) (sub_pos.mpr (p_gt_one (E t))).ne'
  have hQ : ContDiffAt ℝ 1 (fun u => (E u).Q) t :=
    contDiffAt_const.div (hr.sub contDiffAt_const) (sub_pos.mpr (r_gt_one (E t))).ne'
  have ha : ContDiffAt ℝ 1 (fun u => (E u).a) t :=
    contDiffAt_const.div (hP.add contDiffAt_const) (pConj_pos (E t)).ne'
  have hb : ContDiffAt ℝ 1 (fun u => (E u).b) t :=
    contDiffAt_const.div (hQ.add contDiffAt_const) (rConj_pos (E t)).ne'
  obtain ⟨g,hg,hg',hM,hz⟩ := branch_of_path (E := E) hxf law hm hl
    (ha.sub hβ) (hb.sub hγ) hP hQ
  have hut : ∀ᶠ u in 𝓝 t, (E u).α ≤ 2 := hl.mono fun _ h => h.trans_le ho
  refine ⟨⟨g,hg,?_⟩, ?_⟩
  · filter_upwards [hs,hut,hz] with u hu ho' h
    obtain ⟨z,hz',he⟩ := h.2
    obtain ⟨y,hy,_⟩ := singleton_energy (E u) hu.1 hu.2 ho'
    rw [Function.comp_apply,hy,mem_singleton_iff] at hz'
    exact ⟨h.1,y,hy,he.trans (congrArg fields hz')⟩
  have hα : ContDiffAt ℝ 1 (fun u => (E u).α) t :=
    (contDiffAt_const (c := (E t).α)).congr_of_eventuallyEq hl
  have hσ : ContDiffAt ℝ 1 (fun u => ((E u).α-(E u).β-(E u).γ)/(-(n:ℝ))) t :=
    ((hα.sub hβ).sub hγ).div contDiffAt_const (neg_ne_zero.mpr (dim_pos (E t)).ne')
  have hne := (sharp_of_fiber (E t) hP₀ hQ₀ ho hxf).1.ne'
  have hC : ContDiffAt ℝ 1 (fun u => sharpConst (E u)) t := by
    refine (((contDiffAt_const (c := MovingPlanes.surface n)).mul hM).rpow hσ ?_).congr_of_eventuallyEq ?_
    · change MovingPlanes.surface n * mass (model (E t)) (chartValue (model ∘ E) t g t) ≠ 0
      rwa [hg']
    · filter_upwards [hs,hut,hz] with u hu ho' h
      obtain ⟨z,hz',he⟩ := h.2
      rw [he]
      exact (sharp_of_fiber (E u) hu.1 hu.2 ho' hz').2
  exact ⟨hC,hC.log (sharpConst_pos (E t)).ne'⟩

end Chart

/-- The envelope identity with no differentiability assumptions on either
the value or the optimizer. All derivatives are in affine coordinates. -/
theorem first_variation_unconditional {I : Set ℝ} {E : ℝ → Exponents n}
    {t : ℝ} {v : Velocity} (ha : AffineOn I E v) (ht : t ∈ interior I)
    (ho : (E t).α ≤ 2) (hv : alphaDot n v = 0)
    (hs : ∀ᶠ u in 𝓝 t, 1 ≤ (E u).P ∧ 1 ≤ (E u).Q) :
    ContDiffAt ℝ 1 (fun u => logSharp (E u)) t ∧
    ∃ m w : Density n, (E t).pairing (inputs (E t) m w) = sharpConst (E t) ∧
      IsProbabilityMeasure (joint (E t) m w) ∧
      HasDerivAt (fun u => logSharp (E u))
        (∫ z, observable m w v z ∂joint (E t) m w) t := by
  have hh : ∀ᶠ u in 𝓝 t, Along (E t) (E u) v (u-t) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ I from mem_interior_iff_mem_nhds.mp ht).mono
      (ha _ (interior_subset ht))
  have hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α := by
    filter_upwards [hh] with u hu
    have he := affine_alpha (E t) (E u)
    unfold Along at hu
    rw [hu] at he
    simp only [alphaDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv he
    linear_combination he + (u-t)*hv
  simp only [Along, displacement, smul_eq_mul, Prod.ext_iff, Prod.smul_fst,
    Prod.smul_snd] at hh
  have hsmooth (f : ℝ → ℝ) (a : ℝ) (h : ∀ᶠ u in 𝓝 t, f u - f t = (u-t)*a) :
      ContDiffAt ℝ 1 f t := by
    exact (show ContDiffAt ℝ 1 (fun u => (u-t)*a + f t) t by fun_prop).congr_of_eventuallyEq
      (h.mono fun _ he => sub_eq_iff_eq_add.mp he)
  have hp := hsmooth (fun u => 1/(E u).p) v.1 (hh.mono fun _ h => h.1)
  have hr := hsmooth (fun u => 1/(E u).r) v.2.1 (hh.mono fun _ h => h.2.1)
  have hβ := hsmooth (fun u => (E u).β) v.2.2.1 (hh.mono fun _ h => h.2.2.1)
  have hγ := hsmooth (fun u => (E u).γ) v.2.2.2 (hh.mono fun _ h => h.2.2.2)
  have hp' : ContDiffAt ℝ 1 (fun u => (E u).p) t := by
    exact (hp.inv (one_div_ne_zero (p_pos (E t)).ne')).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)
  have hr' : ContDiffAt ℝ 1 (fun u => (E u).r) t := by
    exact (hr.inv (one_div_ne_zero (r_pos (E t)).ne')).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)
  have hd := (smooth_dependence_unconditional ho hl hs hβ hγ hp' hr').2.2
  obtain ⟨m,w,hf⟩ := exists_frozen (E t)
  exact ⟨hd,m,w,hf,joint_prob hf,first_variation ha ht hf hd.differentiableAt_one⟩

/-! ## The cylindrical joint law and closed normal coordinates -/

section Radial
local postfix:max "†" => ContinuousLinearMap.adjoint

variable (D : RadialData)

/-- The radial pair law, in the radial variables of the conditional operator. -/
def coupling : Measure (ℝ × ℝ) :=
  (D.μ.prod D.ν).withDensity (fun z => ENNReal.ofReal (D.K z.1 z.2))

theorem coupling_fst : MeasurePreserving Prod.fst (coupling D) D.μ := by
  let := D.probν
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  have h : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s) := measurable_fst hs
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (D.K z.1 z.2)) :=
    D.measurable.ennreal_ofReal
  rw [Measure.map_apply measurable_fst hs, coupling, withDensity_apply _ h,
    ← lintegral_indicator h, lintegral_prod _ (hm.indicator h).aemeasurable,
    ← lintegral_indicator_one hs]
  refine lintegral_congr_ae ?_
  filter_upwards [D.law.row, D.positive] with x hx hpos
  by_cases hxs : x ∈ s
  · simp only [indicator, mem_preimage, hxs, ite_true, Pi.one_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1 (hpos.mono fun _ h' => h'.le), hx.2,
      ENNReal.ofReal_one]
  · simp [indicator, hxs]

theorem coupling_snd : MeasurePreserving Prod.snd (coupling D) D.ν := by
  let := D.probμ
  let := D.probν
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  have h : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' s) := measurable_snd hs
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (D.K z.1 z.2)) :=
    D.measurable.ennreal_ofReal
  rw [Measure.map_apply measurable_snd hs, coupling, withDensity_apply _ h,
    ← lintegral_indicator h, lintegral_prod_symm _
      (hm.indicator h).aemeasurable, ← lintegral_indicator_one hs]
  have hp := (Measure.ae_ae_comm (p := fun x y => 0 < D.K x y)
    (measurableSet_lt measurable_const D.measurable)).mp D.positive
  refine lintegral_congr_ae ?_
  filter_upwards [D.law.col, hp] with y hy hpos
  by_cases hys : y ∈ s
  · simp only [indicator, mem_preimage, hys, ite_true, Pi.one_apply]
    change (∫⁻ x, ENNReal.ofReal (Function.swap D.K y x) ∂D.μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hy.1 (hpos.mono fun _ h' => h'.le), hy.2,
      ENNReal.ofReal_one]
  · simp [indicator, hys]

theorem coupling_prob : IsProbabilityMeasure (coupling D) := by
  let := D.probμ
  constructor
  exact ((coupling_fst D).measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ

def liftFirst : Riesz.L2 D.μ →ₗᵢ[ℝ] Lp ℝ 2 (coupling D) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (coupling_fst D)

def liftSecond : Riesz.L2 D.ν →ₗᵢ[ℝ] Lp ℝ 2 (coupling D) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (coupling_snd D)

/-- The actual conditional operator represents the cross term of the joint law. -/
theorem coupling_inner (f : Riesz.L2 D.μ) (g : Riesz.L2 D.ν) :
    ⟪liftFirst D f, liftSecond D g⟫ = ⟪f, D.C g⟫ := by
  let := D.probμ
  let := D.probν
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (D.K z.1 z.2)) :=
    D.measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂D.μ.prod D.ν, ENNReal.ofReal (D.K z.1 z.2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let F := fun z : ℝ × ℝ => f z.1 * g z.2
  have he : (fun z => liftFirst D f z * liftSecond D g z) =ᵐ[coupling D] F :=
    (Lp.coeFn_compMeasurePreserving f (coupling_fst D)).mul
      (Lp.coeFn_compMeasurePreserving g (coupling_snd D))
  have hi : Integrable F (coupling D) :=
    ((Lp.memLp (liftFirst D f)).integrable_mul (Lp.memLp (liftSecond D g))).congr he
  have hi' := (integrable_withDensity_iff_integrable_smul' hm ht).mp hi
  rw [inner_Lp_eq_corr, inner_Lp_eq_corr]
  unfold corr
  rw [integral_congr_ae he, coupling, integral_withDensity_eq_integral_toReal_smul hm ht,
    integral_prod _ hi']
  refine integral_congr_ae ?_
  filter_upwards [D.positive, D.reprC g] with x hx h
  rw [h.2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [F, ENNReal.toReal_ofReal hy.le, smul_eq_mul]
  ring

/-- Hardy's adjoint is an isometric parametrization of the centered marginal. -/
def hardyLift (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Riesz.L2 μ →ₗᵢ[ℝ] Riesz.L2 μ where
  toLinearMap := ((Riesz.Dop μ)†).toLinearMap
  norm_map' := fun x => (Riesz.lift_centered x).2

/-- Gauge choice: fix the left dilation coefficient. The right centered
coordinate is unrestricted, so this only removes one real dimension. -/
def normalFirst : D.complement →ₗᵢ[ℝ] Lp ℝ 2 (coupling D) :=
  let := D.probμ
  let := D.atomμ
  (liftFirst D).comp ((hardyLift D.μ).comp D.complement.subtypeₗᵢ)

def normalSecond : Riesz.L2 D.ν →ₗᵢ[ℝ] Lp ℝ 2 (coupling D) :=
  let := D.probν
  let := D.atomν
  (liftSecond D).comp (hardyLift D.ν)

def compression := D.complement.orthogonalProjectionOnto ∘L D.T

theorem normal_inner (f : D.complement) (g : Riesz.L2 D.ν) :
    ⟪normalFirst D f, normalSecond D g⟫ = ⟪f, compression D g⟫ := by
  let := D.probμ
  let := D.probν
  let := D.atomμ
  let := D.atomν
  change ⟪liftFirst D (((Riesz.Dop D.μ)†) f.val), liftSecond D (((Riesz.Dop D.ν)†) g)⟫ =
    ⟪f, D.complement.orthogonalProjectionOnto (D.T g)⟫
  rw [coupling_inner, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left D.complement.orthogonalProjectionOnto,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

theorem normal_gap (f : D.complement) (g : Riesz.L2 D.ν) :
    |⟪normalFirst D f, normalSecond D g⟫| ≤ ‖compression D‖ * ‖f‖ * ‖g‖ := by
  rw [normal_inner, mul_comm _ ‖f‖, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((compression D).le_opNorm g) (norm_nonneg _))

end Radial

section Response
set_option maxSynthPendingDepth 6

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

/-- The equation on a transverse slice, including the vector realizing
the Schur correction and the equation tested against *every* slice variation. -/
def Solved (M N : Submodule ℝ (Lp ℝ 2 π)) (θ η : ℝ)
    {Z : X → ℝ} (hz : MemLp Z 2 π) : Prop :=
  ∃ (H K : X → ℝ) (u : WithLp 2 (↥M × ↥N)),
    H = (u.ofLp.1 : Lp ℝ 2 π) ∧ K = (u.ofLp.2 : Lp ℝ 2 π) ∧
    Stability.Response π Z H K θ η ∧
    (∀ v, responseBilin M N θ η u v = ⟪centeredLp hz, responseMix M N θ η v⟫) ∧
    corr π (centered π Z) (score π Z H K θ η) =
      Stability.variance π Z + responseBilin M N θ η u u

private theorem solve_slice (M N : Submodule ℝ (Lp ℝ 2 π)) [CompleteSpace M] [CompleteSpace N]
    {θ η σ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hη : η ∈ Ioo (0:ℝ) 1)
    (hσ : θ * η * σ ^ 2 < (1-θ)*(1-η))
    (hgap : ∀ f : M, ∀ g : N,
      |⟪f.val, g.val⟫| ≤ σ * ‖f.val‖ * ‖g.val‖)
    {Z : X → ℝ} (hz : MemLp Z 2 π) : Solved M N θ η hz := by
  let L := LinearMap.ker (responseOp M N θ η).toLinearMap
  have hc (W : Submodule ℝ (WithLp 2 (↥M × ↥N))) :
      IsCoercive ((responseBilin M N θ η).bilinearComp W.subtypeL W.subtypeL) :=
    isCoercive_of_spectral_gap M N hθ hη hσ W (fun _ => hgap _ _)
  have hn (v) (hv : v ∈ L) : v = 0 := by
    obtain ⟨c, hc', hb⟩ := hc ⊤
    have he : responseOp M N θ η v = 0 := hv
    have h₁ : c * ‖v‖ * ‖v‖ ≤ responseBilin M N θ η v v := hb ⟨v, Submodule.mem_top⟩
    rw [← responseOp_inner, he, inner_zero_left] at h₁
    by_contra hne
    have hv' := norm_pos_iff.mpr hne
    exact h₁.not_gt (mul_pos (mul_pos hc' hv') hv')
  have hspec (f : M) (g : N) :
      θ * η * ⟪f.val, g.val⟫ ^ 2 ≤ (1-θ)*(1-η)*‖f.val‖^2*‖g.val‖^2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hgap f g) 2
    rw [sq_abs, mul_pow, mul_pow] at hb
    refine (mul_le_mul_of_nonneg_left hb (mul_pos hθ.1 hη.1).le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ.le (sq_nonneg _))
      (sq_nonneg _)
  have hsol (v) (hv : v ∈ L) : ⟪centeredLp hz, responseMix M N θ η v⟫ = 0 := by
    rw [hn v hv, map_zero, inner_zero_right]
  obtain ⟨H,K,x,h₁,h₂,h₃,h₄,h₅⟩ := exists_response_of_laxMilgram M N hθ hη
    hspec (hc Lᗮ) hz hsol
  exact ⟨H,K,x.val,h₁,h₂,h₃,h₄,h₅⟩

end Response

def leftSpace (D : RadialData) := LinearMap.range (normalFirst D).toLinearMap
def rightSpace (D : RadialData) := LinearMap.range (normalSecond D).toLinearMap

private theorem affine_gap (e : Exponents n) {σ : ℝ} (h : e.P * e.Q * σ^2 < 1) :
    (1/e.p) * (1/e.r) * σ^2 < (1-1/e.p)*(1-1/e.r) := by
  have hp := p_pos e
  have hr := r_pos e
  have hp' := sub_pos.mpr (p_gt_one e)
  have hr' := sub_pos.mpr (r_gt_one e)
  unfold Exponents.P Exponents.Q at h
  field_simp at h ⊢
  linarith

/-- The strict third-value gap alone suffices on the left gauge slice.
No extra Fredholm orthogonality, spectral estimate or response is assumed. -/
theorem cylindrical_response (e : Exponents n) (D : RadialData)
    (hg : e.P * e.Q * D.third < 1) {Z : ℝ × ℝ → ℝ} (hz : MemLp Z 2 (coupling D)) :
    let := coupling_prob D
    Solved (leftSpace D) (rightSpace D) (1/e.p) (1/e.r) hz := by
  let := coupling_prob D
  have hL : IsClosed (leftSpace D : Set (Lp ℝ 2 (coupling D))) :=
    (normalFirst D).isometry.isClosedEmbedding.isClosed_range
  have hR : IsClosed (rightSpace D : Set (Lp ℝ 2 (coupling D))) :=
    (normalSecond D).isometry.isClosedEmbedding.isClosed_range
  let := hL.completeSpace_coe
  let := hR.completeSpace_coe
  have hθ : 1/e.p ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr (p_pos e),
    (div_lt_iff₀ (p_pos e)).mpr (by simpa using p_gt_one e)⟩
  have hη : 1/e.r ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr (r_pos e),
    (div_lt_iff₀ (r_pos e)).mpr (by simpa using r_gt_one e)⟩
  refine solve_slice (leftSpace D) (rightSpace D) hθ hη
    (affine_gap e (σ := ‖compression D‖) hg) ?_ hz
  rintro ⟨_,f,rfl⟩ ⟨_,g,rfl⟩
  change |⟪normalFirst D f, normalSecond D g⟫| ≤
    ‖compression D‖ * ‖normalFirst D f‖ * ‖normalSecond D g‖
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact normal_gap D f g

/-- The Schur form on the cylindrical optimizer is positive on nonconstant data. -/
theorem cylindrical_schur (e : Exponents n) (D : RadialData)
    (hg : e.P * e.Q * D.third < 1) {Z : ℝ × ℝ → ℝ} (hz : MemLp Z 2 (coupling D))
    (hn : Nonconstant (coupling D) Z) :
    let π := coupling D
    let θ := 1/e.p
    let η := 1/e.r
    ∃ H K, Stability.Response π Z H K θ η ∧
      0 < corr π (centered π Z) (score π Z H K θ η) ∧
      corr π (centered π Z) (score π Z H K θ η) =
        Stability.variance π Z + θ*(1-θ)*corr π H H + η*(1-η)*corr π K K -
          2*θ*η*corr π H K := by
  let := coupling_prob D
  obtain ⟨H,K,_,_,_,h,_,_⟩ := cylindrical_response e D hg hz
  exact ⟨H,K,h,hessian_positive h hn,hessian_identity h⟩

/-- At standard exponents the entire radial operator, marginal coupling and
response solver come from the unique normalized physical optimizer. -/
theorem response_at_exponents (e : Exponents n) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ x D, TailsAndChart.fiber (ChartEstimates.model e) = {x} ∧
      Nonempty (TailsAndChart.RadialLaw D (ChartEstimates.model e) (TailsAndChart.fields x)) ∧
      e.P * e.Q * D.third < 1 ∧
      ∀ Z : ℝ × ℝ → ℝ, ∀ hz : MemLp Z 2 (coupling D),
        let := coupling_prob D
        Solved (leftSpace D) (rightSpace D) (1/e.p) (1/e.r) hz := by
  obtain ⟨x,hx,_⟩ := singleton_energy e hp hq ho
  obtain ⟨D,hD,_,hg⟩ := ChartEstimates.diagonal e hp hq ho (x := x) (hx.symm ▸ mem_singleton x)
  exact ⟨x,D,hx,hD,hg,fun _ hz => cylindrical_response e D hg hz⟩

/-! ## Physical Bianchi–Egnell quantities -/

/-- Nonnegative unit pairs, with no regularity or centering assumption. -/
def PositiveUnit (e : Exponents n) (z : Pair n) : Prop :=
  e.unitPair z ∧ ∀ᵐ x, 0 ≤ z.1 x ∧ 0 ≤ z.2 x

def optimizers (e : Exponents n) := {z | e.extremal z}

def deficit (e : Exponents n) (z : Pair n) := 1 - |e.pairing z| / sharpConst e

def distanceSq (e : Exponents n) (z : Pair n) :=
  sInf (mazurCost volume e.p e.r z.1 z.2 '' optimizers e)

def powerDistance (e : Exponents n) (z : Pair n) :=
  sInf (powerCost volume e.p e.r z.1 z.2 '' optimizers e)

theorem unit_slots {e : Exponents n} {z : Pair n} (h : e.unitPair z) :
    UnitLp volume e.p z.1 ∧ UnitLp volume e.r z.2 :=
  ⟨⟨h.1, by simpa only [Stability.moment, Real.norm_eq_abs] using h.2.2.1⟩,
   ⟨h.2.1, by simpa only [Stability.moment, Real.norm_eq_abs] using h.2.2.2⟩⟩

theorem optimizers_ne (e : Exponents n) : (optimizers e).Nonempty := by
  obtain ⟨f,hf,_⟩ := exists_extremal e
  exact ⟨f,hf⟩

theorem optimizer_slots (e : Exponents n) (z : Pair n) (h : z ∈ optimizers e) :
    UnitLp volume e.p z.1 ∧ UnitLp volume e.r z.2 := unit_slots h.1

theorem mazur_glb (e : Exponents n) (z : Pair n) :
    IsGLB (mazurCost volume e.p e.r z.1 z.2 '' optimizers e) (distanceSq e z) := by
  refine isGLB_csInf ((optimizers_ne e).image _) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)

theorem power_glb (e : Exponents n) (z : Pair n) :
    IsGLB (powerCost volume e.p e.r z.1 z.2 '' optimizers e) (powerDistance e z) := by
  refine isGLB_csInf ((optimizers_ne e).image _) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact add_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (moment_nonneg _ _ _) _) _)
    (Real.rpow_nonneg (Real.rpow_nonneg (moment_nonneg _ _ _) _) _)

/-- The basic bounds are valid even for signed input pairs. -/
theorem physical_bounds {e : Exponents n} {z : Pair n} (h : e.unitPair z) :
    deficit e z ∈ Icc (0:ℝ) 1 ∧ distanceSq e z ∈ Icc (0:ℝ) 8 ∧
      0 ≤ powerDistance e z ∧
      powerDistance e z ≤ max (comparison 2 e.p) (comparison 2 e.r) * distanceSq e z := by
  have hc := sharpConst_pos e
  obtain ⟨hf,hg⟩ := unit_slots h
  have hm := mazur_glb e z
  have hd := inf_mazurCost_mem_Icc_eight (p_pos e) (r_pos e) hf hg
    (optimizers_ne e) (optimizer_slots e) hm
  have hk := comparison_pos (p := 2) (q := e.p) two_pos (p_pos e)
  have hk' := hk.trans_le (le_max_left _ (comparison 2 e.r))
  refine ⟨⟨sub_nonneg.mpr ((div_le_one hc).mpr (abs_pairing_le_sharpConst_unit e h)),
    sub_le_self _ (div_nonneg (abs_nonneg _) hc.le)⟩,hd, (power_glb e z).2 ?_, ?_⟩
  · rintro _ ⟨u,_,rfl⟩
    exact add_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (moment_nonneg _ _ _) _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (moment_nonneg _ _ _) _) _)
  · have hh := (Global.sharp_hls_stability (p_gt_one e) (r_gt_one e) hf hg (optimizer_slots e)
      hk' le_rfl hm (power_glb e z)).2
    rwa [div_self hk'.ne',one_mul] at hh

theorem optimizer_value {e : Exponents n} {F : Pair n} (h : e.extremal F) :
    e.pairing F = sharpConst e := by
  obtain ⟨f,hf,hc,_⟩ := exists_extremal e
  have hh := h.2.2 f hf.1
  have hn : 0 ≤ e.pairing F := pairing_nonneg e h.1.1 h.1.2.1
    (h.2.1.mono fun _ hx => hx.1) (h.2.1.mono fun _ hx => hx.2)
  rw [hc,abs_of_pos (sharpConst_pos e),abs_of_nonneg hn] at hh
  exact le_antisymm ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit e h.1)) hh

theorem deficit_zero {e : Exponents n} {z : Pair n} (hz : PositiveUnit e z) :
    deficit e z = 0 ↔ e.extremal z := by
  have hc := sharpConst_pos e
  unfold deficit
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hc.ne']
  exact ⟨fun h => ⟨hz.1,hz.2,fun _ hu => (abs_pairing_le_sharpConst_unit e hu).trans_eq h.symm⟩,
    fun h => by rw [optimizer_value h, abs_of_pos hc]⟩

theorem distance_zero {e : Exponents n} {z : Pair n} (hz : e.extremal z) :
    distanceSq e z = 0 := by
  have h := (mazur_glb e z).1 (mem_image_of_mem _ (show z ∈ optimizers e from hz))
  exact le_antisymm (by simpa [mazurCost, mazurDistSq] using h) (physical_bounds hz.1).2.1.1

private theorem swap_optimizer {e : Exponents n} {F : Pair n} (h : e.extremal F) :
    (swapExp e).extremal F.swap := by
  refine ⟨⟨h.1.2.1, h.1.1, h.1.2.2.2, h.1.2.2.1⟩, h.2.1.mono fun _ hx => hx.symm, ?_⟩
  intro g hg
  have hu : e.unitPair g.swap := ⟨hg.2.1, hg.1, hg.2.2.2, hg.2.2.1⟩
  simpa only [pairing_swap e hu, pairing_swap e h.1, Prod.swap_swap] using h.2.2 _ hu

private theorem swap_sharp (e : Exponents n) : sharpConst (swapExp e) = sharpConst e := by
  obtain ⟨F,hF,_⟩ := exists_extremal e
  rw [← optimizer_value (swap_optimizer hF), ← pairing_swap e hF.1, optimizer_value hF]

private theorem optimizer_euler {e : Exponents n} {F : Pair n} (h : e.extremal F) :
    (∀ᵐ x, 0 < F.1 x) ∧ e.potential e.β e.γ F.2 =ᵐ[volume]
      fun x => sharpConst e * F.1 x ^ (e.p-1) := by
  rw [← optimizer_value h]
  exact euler e h ((optimizer_value h).symm ▸ sharpConst_pos e)

def kernelPair (e : Exponents n) (z : Pair n) (xy : Space n × Space n) :=
  z.1 xy.1 * ‖xy.1‖ ^ (-e.β) * OddReflection.riesz ((n:ℝ)-e.α) xy.1 xy.2 *
    ‖xy.2‖ ^ (-e.γ) * z.2 xy.2

private theorem kernelPair_nonneg {e : Exponents n} {F : Pair n} (h : e.extremal F) :
    ∀ᵐ z ∂baseMeasure n, 0 ≤ kernelPair e F z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.2.1,
    Measure.quasiMeasurePreserving_snd.ae h.2.1] with z hx hy
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1 (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)) hy.2

private theorem left_weight {e : Exponents n} {F : Pair n} (h : e.extremal F)
    {f : Space n → ℝ} (hf : Integrable f) :
    let T := fun z : Space n × Space n => kernelPair e F z * (f z.1 / F.1 z.1 ^ e.p)
    Integrable T (baseMeasure n) ∧ (∫ z, T z ∂baseMeasure n) = sharpConst e * ∫ x, f x := by
  intro T
  have hi : Integrable (kernelPair e F) (baseMeasure n) := pairing_integrable_prod e h.1.1 h.1.2.1
  have hm : AEStronglyMeasurable T (baseMeasure n) :=
    hi.1.mul (hf.aemeasurable.div (h.1.1.aemeasurable.pow_const _)).aestronglyMeasurable.comp_fst
  obtain ⟨hp,he⟩ := optimizer_euler h
  have hrow : ∀ᵐ x, (∫ y, kernelPair e F (x,y)) = sharpConst e * F.1 x ^ e.p := by
    filter_upwards [he,hp] with x hx hx'
    calc
      _ = F.1 x * e.potential e.β e.γ F.2 x := by
        unfold Exponents.potential
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        unfold kernelPair
        ring
      _ = _ := by rw [hx, Real.rpow_sub_one hx'.ne']; field_simp
  have ht : Integrable T (baseMeasure n) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨hi.prod_right_ae.mono fun x hx => hx.mul_const (f x / F.1 x ^ e.p), ?_⟩
    apply (hf.norm.const_mul (sharpConst e)).congr
    filter_upwards [hp,hrow, Measure.ae_ae_of_ae_prod (kernelPair_nonneg h)] with x hx hr hn
    have hx' := Real.rpow_pos_of_pos hx e.p
    have heq : (fun y => ‖T (x,y)‖) =ᵐ[volume]
        fun y => kernelPair e F (x,y) * (‖f x‖ / F.1 x ^ e.p) := by
      filter_upwards [hn] with y hy
      unfold T
      rw [norm_mul, norm_div, Real.norm_of_nonneg hy, Real.norm_of_nonneg hx'.le]
    rw [integral_congr_ae heq, integral_mul_const, hr]
    field_simp
  refine ⟨ht, ?_⟩
  rw [integral_prod _ ht, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hp,hrow] with x hx hr
  have hx' := Real.rpow_pos_of_pos hx e.p
  dsimp only [T]
  rw [integral_mul_const, hr]
  field_simp

private theorem right_weight {e : Exponents n} {F : Pair n} (h : e.extremal F)
    {f : Space n → ℝ} (hf : Integrable f) :
    let T := fun z : Space n × Space n => kernelPair e F z * (f z.2 / F.2 z.2 ^ e.r)
    Integrable T (baseMeasure n) ∧ (∫ z, T z ∂baseMeasure n) = sharpConst e * ∫ x, f x := by
  intro T
  let S := fun z : Space n × Space n => kernelPair (swapExp e) F.swap z * (f z.1 / F.2 z.1 ^ e.r)
  have he : T = fun z => S z.swap := by
    funext z
    dsimp only [S,T,kernelPair,swapExp,Prod.swap,OddReflection.riesz]
    rw [norm_sub_rev z.1 z.2]
    ring
  obtain ⟨hi,hh⟩ := left_weight (swap_optimizer h) hf
  rw [he, integral_prod_swap S, ← swap_sharp e]
  exact ⟨hi.swap,hh⟩

/-! ## A global upper bound and exact one-slot coercivity -/

private theorem half_square {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a ^ (p/2)) ^ 2 = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha, div_mul_cancel₀ _ two_ne_zero]

private theorem scalar_gap {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    kappa p * (a^(p/2)-1)^2 ≤ a^p / p + (1-1/p) - a ∧
    a^p / p + (1-1/p) - a ≤ (a^(p/2)-1)^2 := by
  have hp' := zero_lt_one.trans hp
  have h := positive_cost hp (Real.rpow_nonneg ha (p/2))
  unfold cost Stability.displacement at h
  rw [half_square ha, ← Real.rpow_mul ha, show p/2*(2/p) = 1 by field_simp,
    Real.rpow_one, one_mul, mul_one] at h
  have he : (a^(p/2)-1)^2 = 1 + a^p - 2*a^(p/2) := by
    rw [← half_square ha p]; ring
  rw [he]
  exact ⟨h.1, h.2.trans (mul_le_of_le_one_left (he ▸ sq_nonneg (a^(p/2)-1))
    (sub_le_self _ (kappa_pos hp).le))⟩

private theorem cross_bound {a b p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (a-1)*(1-b) ≤ 3*((a^(p/2)-1)^2+(b^(r/2)-1)^2) := by
  let s := a^(p/2)
  let t := b^(r/2)
  have ha' := zero_le_one.trans ha
  have hs : 1 ≤ s := Real.one_le_rpow ha (by linarith)
  have hs' : a ≤ s^2 := (Real.self_le_rpow_of_one_le ha hp.le).trans_eq (half_square ha' p).symm
  have ht : t^2 ≤ b := (half_square hb r).trans_le (Real.rpow_le_self_of_le_one hb hb' hr.le)
  have h₁ : 1-b ≤ 2*(1-t) := by nlinarith [sq_nonneg (1-t)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs)
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1) (sq_nonneg (s-1))
  change (a-1)*(1-b) ≤ 3*((s-1)^2+(t-1)^2)
  nlinarith [sq_nonneg (s-1-(1-t)), sq_nonneg (t-1),
    mul_le_mul_of_nonneg_right (sub_le_sub_right hs' 1) (sub_nonneg.mpr hb')]

private theorem product_gap {a b p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1-a*b ≤ ((1-a^p)/p + 4*(a^(p/2)-1)^2) + ((1-b^r)/r + 4*(b^(r/2)-1)^2) := by
  have hc : (a-1)*(1-b) ≤ 3*((a^(p/2)-1)^2+(b^(r/2)-1)^2) := by
    rcases le_total 1 a with h|h <;> rcases le_total b 1 with h'|h'
    · exact cross_bound hp hr h hb h'
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
        (sub_nonpos.mpr h')).trans (by positivity)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (sub_nonneg.mpr h')).trans (by positivity)
    · linarith only [cross_bound hr hp h' ha h]
  rw [sub_div, sub_div (1:ℝ) (b^r)]
  linarith only [hc,(scalar_gap hp ha).2,(scalar_gap hr hb).2]

private def distanceTerm (p : ℝ) (a A : ℝ) := ‖mazur p a - mazur p A‖^2
private def upperTerm (p : ℝ) (a A : ℝ) :=
  (|A|^p - |a|^p)/p + 4*distanceTerm p a A

private theorem distanceTerm_ratio {a A p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hA : 0 < A) :
    distanceTerm p a A = A^p * ((a/A)^(p/2)-1)^2 := by
  unfold distanceTerm
  rw [mazur_nonnegative ha hp, mazur_nonnegative hA.le hp, Real.norm_eq_abs, sq_abs,
    Real.div_rpow ha hA.le, ← half_square hA.le p]
  have h := Real.rpow_pos_of_pos hA (p/2)
  field_simp

private theorem upperTerm_ratio {a A p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hA : 0 < A) :
    upperTerm p a A / A^p = (1-(a/A)^p)/p + 4*((a/A)^(p/2)-1)^2 := by
  unfold upperTerm
  rw [distanceTerm_ratio hp ha hA,abs_of_nonneg ha,abs_of_pos hA,Real.div_rpow ha hA.le p]
  have h := Real.rpow_pos_of_pos hA p
  field_simp

private theorem distanceTerm_int {p : ℝ} (hp : 0 < p) {f g : Space n → ℝ}
    (hf : UnitLp volume p f) (hg : UnitLp volume p g) :
    Integrable (fun x => distanceTerm p (f x) (g x)) := by
  have hm := (radial_mem hp two_pos hf.1).sub (radial_mem hp two_pos hg.1)
  simpa only [Pi.sub_apply, Real.rpow_two, distanceTerm, mazur] using moment_int two_pos hm

private theorem upperTerm_int {p : ℝ} (hp : 0 < p) {f g : Space n → ℝ}
    (hf : UnitLp volume p f) (hg : UnitLp volume p g) :
    Integrable (fun x => upperTerm p (f x) (g x)) ∧
    (∫ x, upperTerm p (f x) (g x)) = 4 * mazurDistSq volume p f g := by
  have hi : Integrable (fun x => |f x|^p) := moment_int hp hf.1
  have hj : Integrable (fun x => |g x|^p) := moment_int hp hg.1
  have hk : Integrable (fun x => (|g x|^p - |f x|^p)/p) := (hj.sub hi).div_const _
  have hm := (distanceTerm_int hp hf hg).const_mul 4
  refine ⟨hk.add hm,?_⟩
  unfold upperTerm
  rw [integral_add hk hm, integral_div, integral_sub hj hi, integral_const_mul]
  change (Stability.moment volume p g - Stability.moment volume p f)/p + _ = _
  rw [hg.2, hf.2, sub_self, zero_div, zero_add]
  rfl

/-- A direct global upper bound on the nonnegative cone, before taking the
infimum over extremizers. No small deficit, compactness or regularity needed. -/
theorem physical_upper_at {e : Exponents n} {z F : Pair n}
    (hz : PositiveUnit e z) (hF : e.extremal F) :
    deficit e z ≤ 4 * mazurCost volume e.p e.r z.1 z.2 F := by
  obtain ⟨hf,hg⟩ := unit_slots hz.1
  obtain ⟨hA,hB⟩ := unit_slots hF.1
  obtain ⟨hi,hI⟩ := upperTerm_int (p_pos e) hf hA
  obtain ⟨hj,hJ⟩ := upperTerm_int (r_pos e) hg hB
  obtain ⟨hu,hU⟩ := left_weight hF hi
  obtain ⟨hv,hV⟩ := right_weight hF hj
  let U := fun t : Space n × Space n => kernelPair e F t *
      (upperTerm e.p (z.1 t.1) (F.1 t.1) / F.1 t.1 ^ e.p)
  let V := fun t : Space n × Space n => kernelPair e F t *
      (upperTerm e.r (z.2 t.2) (F.2 t.2) / F.2 t.2 ^ e.r)
  have h₁ : Integrable (kernelPair e F) (baseMeasure n) := pairing_integrable_prod e hA.1 hB.1
  have h₂ : Integrable (kernelPair e z) (baseMeasure n) := pairing_integrable_prod e hf.1 hg.1
  have hle : ∀ᵐ t ∂baseMeasure n, kernelPair e F t - kernelPair e z t ≤ U t + V t := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz.2,
      Measure.quasiMeasurePreserving_snd.ae hz.2,
      Measure.quasiMeasurePreserving_fst.ae (optimizer_euler hF).1,
      Measure.quasiMeasurePreserving_snd.ae (optimizer_euler (swap_optimizer hF)).1,
      kernelPair_nonneg hF] with t hf' hg' hx hy hk
    change 0 < F.2 t.2 at hy
    have he : kernelPair e z t = kernelPair e F t * ((z.1 t.1 / F.1 t.1) * (z.2 t.2 / F.2 t.2)) := by
      unfold kernelPair
      field_simp
    unfold U V
    rw [upperTerm_ratio (p_pos e) hf'.1 hx, upperTerm_ratio (r_pos e) hg'.2 hy,
      he, ← mul_add, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (product_gap (p_gt_one e) (r_gt_one e)
      (div_nonneg hf'.1 hx.le) (div_nonneg hg'.2 hy.le)) hk
  have h₃ := integral_mono_ae (show Integrable (fun t => kernelPair e F t - kernelPair e z t)
      (baseMeasure n) from h₁.sub h₂) (show Integrable (fun t => U t + V t) (baseMeasure n)
      from hu.add hv) hle
  have h₄ : (∫ t, kernelPair e F t ∂baseMeasure n) = sharpConst e :=
    (pairing_eq_integral_prod e hA.1 hB.1).symm.trans (optimizer_value hF)
  have h₅ : (∫ t, kernelPair e z t ∂baseMeasure n) = e.pairing z :=
    (pairing_eq_integral_prod e hf.1 hg.1).symm
  rw [integral_sub h₁ h₂, integral_add (f := U) (g := V) hu hv, h₄, h₅] at h₃
  unfold U V at h₃
  rw [hU, hV, hI, hJ] at h₃
  have hc := sharpConst_pos e
  unfold deficit mazurCost
  rw [← div_self hc.ne', ← sub_div, div_le_iff₀ hc]
  linarith only [h₃, le_abs_self (e.pairing z)]

theorem physical_upper {e : Exponents n} {z : Pair n} (hz : PositiveUnit e z) :
    deficit e z ≤ 4 * distanceSq e z := by
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  apply (mazur_glb e z).2
  rintro _ ⟨F,hF,rfl⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
  exact physical_upper_at hz hF

private theorem slot_pointwise {p a A : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hA : 0 < A) :
    kappa p * distanceTerm p a A ≤ |a|^p / p + (1-1/p) * |A|^p - a * A^(p-1) ∧
    |a|^p / p + (1-1/p) * |A|^p - a * A^(p-1) ≤ distanceTerm p a A := by
  have hA' := Real.rpow_pos_of_pos hA p
  have hs := scalar_gap hp (div_nonneg ha hA.le)
  rw [distanceTerm_ratio (zero_lt_one.trans hp) ha hA, abs_of_nonneg ha, abs_of_pos hA,
    Real.rpow_sub_one hA.ne']
  have he : a^p / p + (1-1/p) * A^p - a * (A^p/A) =
      A^p * ((a/A)^p / p + (1-1/p) - a/A) := by
    rw [Real.div_rpow ha hA.le p]
    have hp' := zero_lt_one.trans hp
    field_simp
  rw [he, mul_left_comm (kappa p)]
  exact ⟨mul_le_mul_of_nonneg_left hs.1 hA'.le, mul_le_mul_of_nonneg_left hs.2 hA'.le⟩

/-- The exact scalar coercivity coefficient survives integration when the
other slot is an optimizer. The varying input has no radiality condition. -/
theorem first_slot {e : Exponents n} {F : Pair n} (hF : e.extremal F)
    {f : Space n → ℝ} (hf : UnitLp volume e.p f) (hn : ∀ᵐ x, 0 ≤ f x) :
    kappa e.p * mazurDistSq volume e.p f F.1 ≤ deficit e (f,F.2) ∧
    deficit e (f,F.2) ≤ mazurDistSq volume e.p f F.1 := by
  have hc := sharpConst_pos e
  have h₁ := (unit_slots hF.1).1
  have hD := distanceTerm_int (p_pos e) hf h₁
  have hi : Integrable (fun x => |f x| ^ e.p) := moment_int (p_pos e) hf.1
  have hj : Integrable (fun x => |F.1 x| ^ e.p) := moment_int (p_pos e) h₁.1
  have hk := e.pairing_integrable hf.1 hF.1.2.1
  let G := fun x => |f x| ^ e.p / e.p + (1-1/e.p) * |F.1 x| ^ e.p
  let B := fun x => G x - (f x * e.potential e.β e.γ F.2 x) / sharpConst e
  have hG : Integrable G := (hi.div_const _).add (hj.const_mul _)
  have hB : Integrable B := hG.sub (hk.div_const _)
  have H : (∫ x, B x) = deficit e (f,F.2) := by
    have hnn := pairing_nonneg e hf.1 hF.1.2.1 hn (hF.2.1.mono fun _ h => h.2)
    unfold B deficit
    rw [integral_sub hG (hk.div_const _), integral_div, abs_of_nonneg hnn]
    have hgg : (∫ x, G x) = 1 := by
      unfold G
      rw [integral_add (hi.div_const _) (hj.const_mul _), integral_div, integral_const_mul]
      change Stability.moment volume e.p f / e.p + (1-1/e.p) * Stability.moment volume e.p F.1 = 1
      rw [hf.2, h₁.2]
      ring
    rw [hgg]
    rfl
  have hpt : ∀ᵐ x, kappa e.p * distanceTerm e.p (f x) (F.1 x) ≤ B x ∧
      B x ≤ distanceTerm e.p (f x) (F.1 x) := by
    obtain ⟨ha,he⟩ := optimizer_euler hF
    filter_upwards [ha, he, hn] with x hx he' hn'
    unfold B G
    rw [he', mul_left_comm, mul_div_cancel_left₀ _ hc.ne']
    exact slot_pointwise (p_gt_one e) hn' hx
  rw [← H]
  constructor
  · unfold mazurDistSq
    rw [← integral_const_mul]
    exact integral_mono_ae (hD.const_mul _) hB (hpt.mono fun _ h => h.1)
  exact integral_mono_ae hB hD (hpt.mono fun _ h => h.2)

theorem second_slot {e : Exponents n} {F : Pair n} (hF : e.extremal F)
    {g : Space n → ℝ} (hg : UnitLp volume e.r g) (hn : ∀ᵐ x, 0 ≤ g x) :
    kappa e.r * mazurDistSq volume e.r g F.2 ≤ deficit e (F.1,g) ∧
    deficit e (F.1,g) ≤ mazurDistSq volume e.r g F.2 := by
  have h := first_slot (swap_optimizer hF) hg hn
  have hu : e.unitPair (F.1,g) := ⟨hF.1.1, hg.1, hF.1.2.2.1, hg.2⟩
  unfold deficit at *
  rw [pairing_swap e hu, ← swap_sharp e]
  exact h

/-- For any competitor with one slot fixed at a nonnegative optimizer,
the common-orbit lower bound has completely explicit constants. -/
theorem stability_one_slot {e : Exponents n} {z F : Pair n}
    (hz : PositiveUnit e z) (hF : e.extremal F) (he : z.1 = F.1 ∨ z.2 = F.2) :
    let c := min (kappa e.p) (kappa e.r)
    0 < c ∧ c * distanceSq e z ≤ deficit e z ∧ deficit e z ≤ 4 * distanceSq e z ∧
      c / max (comparison 2 e.p) (comparison 2 e.r) * powerDistance e z ≤ deficit e z := by
  intro c
  have hc : 0 < c := lt_min (kappa_pos (p_gt_one e)) (kappa_pos (r_gt_one e))
  obtain ⟨hf,hg⟩ := unit_slots hz.1
  have hm := mazur_glb e z
  have hb : c * distanceSq e z ≤ deficit e z := by
    apply (mul_le_mul_of_nonneg_left (hm.1 (mem_image_of_mem _ (show F ∈ optimizers e from hF)))
      hc.le).trans
    rcases z with ⟨f,g⟩
    rcases he with he|he
    · change f = F.1 at he
      subst f
      have hl := (second_slot hF hg (hz.2.mono fun _ h => h.2)).1
      change c * (mazurDistSq volume e.p F.1 F.1 + mazurDistSq volume e.r g F.2) ≤ _
      rw [show mazurDistSq volume e.p F.1 F.1 = 0 by simp [mazurDistSq], zero_add]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mazurDistSq_nonneg _ _)).trans hl
    · change g = F.2 at he
      subst g
      have hl := (first_slot hF hf (hz.2.mono fun _ h => h.1)).1
      change c * (mazurDistSq volume e.p f F.1 + mazurDistSq volume e.r F.2 F.2) ≤ _
      rw [show mazurDistSq volume e.r F.2 F.2 = 0 by simp [mazurDistSq], add_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (mazurDistSq_nonneg _ _)).trans hl
  exact ⟨hc,hb,physical_upper hz,(Global.sharp_hls_stability (p_gt_one e) (r_gt_one e)
    hf hg (optimizer_slots e) hc hb hm (power_glb e z)).2⟩

/-! ## Dilation, quantitative distances and compactness -/

def RadialUnit (e : Exponents n) (z : Pair n) : Prop :=
  e.unitPair z ∧ RadialAntitonePos z.1 ∧ RadialAntitonePos z.2

theorem RadialUnit.positive {e : Exponents n} {z : Pair n} (h : RadialUnit e z) :
    PositiveUnit e z :=
  ⟨h.1, ae_of_all _ fun x => ⟨h.2.1.1 x,h.2.2.1 x⟩⟩

private theorem radial_scale {f : Space n → ℝ} (hf : RadialAntitonePos f) {ρ : ℝ}
    (hρ : 0 < ρ) (q : ℝ) : RadialAntitonePos (fun x => ρ ^ q * f (ρ • x)) := by
  have h := (Real.rpow_pos_of_pos hρ q).le
  refine ⟨fun x => mul_nonneg h (hf.1 _), fun x y hx hxy => mul_le_mul_of_nonneg_left
    (hf.2 _ _ (smul_ne_zero hρ.ne' hx) ?_) h⟩
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)

private theorem pull_error {q ρ : ℝ} (hp : 0 < q) (hρ : 0 < ρ) (f F : Space n → ℝ) :
    (∫ x, |f x - (ρ⁻¹)^((n:ℝ)/q) * F (ρ⁻¹ • x)| ^ q) =
    ∫ y, |ρ^((n:ℝ)/q) * f (ρ • y) - F y| ^ q := by
  rw [← integral_abs_rpow_dilate hp hρ (fun x => f x - (ρ⁻¹)^((n:ℝ)/q) * F (ρ⁻¹ • x))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [inv_smul_smul₀ hρ.ne', Real.inv_rpow hρ.le, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne', one_mul]

theorem mazur_tendsto {p : ℝ} (hp : 1 < p) {u v : ℕ → Space n → ℝ}
    (hu : ∀ i, UnitLp volume p (u i)) (hv : ∀ i, UnitLp volume p (v i))
    (h : Tendsto (fun i => ∫ x, |u i x - v i x| ^ p) atTop (𝓝 0)) :
    Tendsto (fun i => mazurDistSq volume p (u i) (v i)) atTop (𝓝 0) := by
  let a := max p 2 / 2
  have ha : 0 < a := div_pos (lt_max_of_lt_right two_pos) two_pos
  have hb : Tendsto (fun i => mazurDistSq volume p (u i) (v i) ^ a) atTop (𝓝 0) := by
    have hc := h.const_mul (comparison p 2)
    rw [mul_zero] at hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => Real.rpow_nonneg (mazurDistSq_nonneg _ _) _)
      (fun i => (Stability.mazur_two_sided hp (hu i).1 (hv i).1 (hu i).2 (hv i).2).2)
  have hc := hb.rpow_const (p := a⁻¹) (Or.inr (inv_pos.mpr ha).le)
  rw [Real.zero_rpow (inv_pos.mpr ha).ne'] at hc
  refine hc.congr fun i => ?_
  rw [← Real.rpow_mul (mazurDistSq_nonneg _ _), mul_inv_cancel₀ ha.ne', Real.rpow_one]

theorem distance_tendsto {e : Exponents n} {u F : ℕ → Pair n}
    (hu : ∀ i, e.unitPair (u i)) (hF : ∀ i, e.extremal (F i))
    (hf : Tendsto (fun i => ∫ x, |(u i).1 x - (F i).1 x| ^ e.p) atTop (𝓝 0))
    (hg : Tendsto (fun i => ∫ x, |(u i).2 x - (F i).2 x| ^ e.r) atTop (𝓝 0)) :
    Tendsto (fun i => distanceSq e (u i)) atTop (𝓝 0) := by
  have h₁ := mazur_tendsto (p_gt_one e) (fun i => (unit_slots (hu i)).1)
    (fun i => (unit_slots (hF i).1).1) hf
  have h₂ := mazur_tendsto (r_gt_one e) (fun i => (unit_slots (hu i)).2)
    (fun i => (unit_slots (hF i).1).2) hg
  have h := h₁.add h₂
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (physical_bounds (hu i)).2.1.1)
    (fun i => (mazur_glb e (u i)).1 (mem_image_of_mem _ (show F i ∈ optimizers e from hF i)))

/-- No centering is assumed on the input. The two slots are compared with
the *same* rescaled maximizer along a single subsequence. -/
theorem radial_compactness (e : Exponents n) {u : ℕ → Pair n} (hu : ∀ i, RadialUnit e (u i))
    (hd : Tendsto (deficit e ∘ u) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (distanceSq e ∘ u ∘ φ) atTop (𝓝 0) := by
  have hm := fun i => exists_median_radius e (hu i).1.1 (hu i).1.2.2.1
  choose ρ hρ hmed using hm
  let v := fun i => dilatePair e (ρ i) (u i)
  have hv : ∀ i, RadialUnit e (v i) := fun i => ⟨unitPair_dilate e (hρ i) (hu i).1,
    radial_scale (hu i).2.1 (hρ i) _, radial_scale (hu i).2.2 (hρ i) _⟩
  have hv' : ∀ i, (∫ x in Metric.closedBall (0 : Space n) 1, |(v i).1 x| ^ e.p) = 1 / 2 := by
    intro i
    dsimp only [v, dilatePair]
    rw [setIntegral_closedBall_dilate (p_pos e) (hρ i)]
    exact hmed i
  have hv'' : Tendsto (fun i => e.pairing (v i)) atTop (𝓝 (sharpConst e)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul_const (sharpConst e)
    rw [sub_zero,one_mul] at h
    refine h.congr fun i => ?_
    have hn := pairing_nonneg e (hu i).1.1 (hu i).1.2.1 (ae_of_all _ (hu i).2.1.1)
      (ae_of_all _ (hu i).2.2.1)
    dsimp only [Function.comp_def, deficit, v]
    rw [pairing_dilate e (hρ i), abs_of_nonneg hn, sub_sub_cancel, div_mul_cancel₀ _ (sharpConst_pos e).ne']
  obtain ⟨φ,F,hφ,hF,_,hA,hB,_,hf,hg⟩ := radial_maximizing_seq_compact e
    (fun i => (hv i).1) (fun i => (hv i).2.1) (fun i => (hv i).2.2) hv' hv''
  let G := fun i => dilatePair e (ρ (φ i))⁻¹ F
  have hG : ∀ i, e.extremal (G i) := by
    intro i
    have hs := inv_pos.mpr (hρ (φ i))
    refine ⟨unitPair_dilate e hs hF.1, ae_of_all _ (fun x =>
      ⟨(radial_scale hA hs _).1 x, (radial_scale hB hs _).1 x⟩), ?_⟩
    unfold G
    rw [pairing_dilate e hs]
    exact hF.2.2
  refine ⟨φ,hφ,distance_tendsto (u := u ∘ φ) (fun i => (hu (φ i)).1) hG ?_ ?_⟩
  · exact hf.congr fun i => (pull_error (p_pos e) (hρ (φ i)) (u (φ i)).1 F.1).symm
  exact hg.congr fun i => (pull_error (r_pos e) (hρ (φ i)) (u (φ i)).2 F.2).symm

/-- Small deficit forces small uncentered Mazur distance, uniformly over
the entire nonnegative radially decreasing unit sphere. -/
theorem radial_threshold (e : Exponents n) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ z, RadialUnit e z → deficit e z < ε → distanceSq e z < r := by
  by_contra! h
  choose u hu hD hR using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity)
  have hd : Tendsto (deficit e ∘ u) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (physical_bounds (hu i).1).1.1)
      (fun i => (hD i).le)
  obtain ⟨φ,_,hφ⟩ := radial_compactness e hu hd
  obtain ⟨i,hi⟩ := (hφ.eventually (gt_mem_nhds hr)).exists
  exact (hR (φ i)).not_gt hi

open HlsLean.Rearrangement in
def rearrange (z : Pair n) : Pair n := (realStar z.1, realStar z.2)

theorem rearrange_radial {e : Exponents n} {z : Pair n} (h : e.unitPair z) :
    RadialUnit e (rearrange z) ∧ deficit e (rearrange z) ≤ deficit e z := by
  let := finNonempty e
  refine ⟨⟨Rearrangement.unitPair_star e h, ⟨fun _ => ENNReal.toReal_nonneg,
    fun _ _ => Rearrangement.realStar_order (p_pos e) h.1⟩, ⟨fun _ => ENNReal.toReal_nonneg,
    fun _ _ => Rearrangement.realStar_order (r_pos e) h.2.1⟩⟩, ?_⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    ((abs_pairing_le_pairing_realStar e h).trans (le_abs_self _)) (sharpConst_pos e).le) _

/-- For arbitrary real unit input this controls the rearranged pair.
The estimate is for every term of a tail, with no subsequence extraction. -/
theorem rearranged_compactness (e : Exponents n) {u : ℕ → Pair n}
    (hu : ∀ i, e.unitPair (u i)) (hd : Tendsto (deficit e ∘ u) atTop (𝓝 0)) :
    Tendsto (distanceSq e ∘ rearrange ∘ u) atTop (𝓝 0) ∧
      Tendsto (powerDistance e ∘ rearrange ∘ u) atTop (𝓝 0) := by
  have ha := fun i => rearrange_radial (hu i)
  have hb := fun i => physical_bounds (ha i).1.1
  have ht : Tendsto (distanceSq e ∘ rearrange ∘ u) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    obtain ⟨ε,hε,h⟩ := radial_threshold e hr
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with i hi
    rw [Real.dist_eq, sub_zero, Function.comp_apply, Function.comp_apply, abs_of_nonneg (hb i).2.1.1]
    exact h _ (ha i).1 ((ha i).2.trans_lt hi)
  have hm := ht.const_mul (max (comparison 2 e.p) (comparison 2 e.r))
  rw [mul_zero] at hm
  exact ⟨ht, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun i => (hb i).2.2.1) (fun i => (hb i).2.2.2)⟩

/-- The coefficient of the real nonnegative radial normal form. -/
def radialCoefficient (e : Exponents n) (D : RadialData) : ℝ :=
  min (min (kappa e.p) (kappa e.r))
    (lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)))

theorem radial_coefficient_exact (e : Exponents n) (D : RadialData)
    (h : e.P * e.Q * D.third < 1) :
    0 < radialCoefficient e D ∧
    IsGreatest (realAdmissible (kappa e.p) (kappa e.r) (dq e.p) (dq e.r)
      (2 * ‖compression D‖ / (e.p * e.r))) (radialCoefficient e D) := by
  have hs : ‖compression D‖^2 < (e.p-1)*(e.r-1) := by
    have hp := sub_pos.mpr (p_gt_one e)
    have hr := sub_pos.mpr (r_gt_one e)
    change e.P * e.Q * ‖compression D‖^2 < 1 at h
    unfold Exponents.P Exponents.Q at h
    field_simp at h
    linarith
  exact ⟨lt_min (lt_min (kappa_pos (p_gt_one e)) (kappa_pos (r_gt_one e)))
    (Stability.normal_spectral (p_gt_one e) (r_gt_one e) hs).1, Stability.local_constant_real _ _ _ _ _⟩

section AllPowers

open TailsAndChart
open ChartEstimates (model)

/-- At a specified median solution, the strict third-value test is sufficient.
The dilation occurrence dichotomy supplies the missing second-value identity.
This works at every positive power, including sublinear ones. -/
theorem branch_of_third_gap {E : ℝ → Exponents n} {t : ℝ} {x : Fields}
    (ho : (E t).α ≤ 2) (hx : x ∈ fiber (model (E t)))
    (hg : (E t).P * (E t).Q * (SublinearChart.sublinear_radialData (E t) ho hx).third < 1)
    (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (ha : ContDiffAt ℝ 1 (fun u => (E u).a - (E u).β) t)
    (hb : ContDiffAt ℝ 1 (fun u => (E u).b - (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).P) t)
    (hq : ContDiffAt ℝ 1 (fun u => (E u).Q) t) :
    let C := model ∘ E
    ∃ g : ℝ → Tangent, ContDiffAt ℝ 1 g t ∧ chartValue C t g t = fields x ∧
      ContDiffAt ℝ 1 (fun u => mass (C u) (chartValue C t g u)) t ∧
      ∀ᶠ u in 𝓝 t, (g u).2 = 0 ∧ ∃ z ∈ fiber (C u), chartValue C t g u = fields z := by
  let D := SublinearChart.sublinear_radialData (E t) ho hx
  obtain ⟨d,hd,he⟩ := SublinearChart.sublinear_scale _ ho hx
  have hh := (E t).product
  have hm := (D.occurrence (zero_lt_one.trans hh) hh.ne' hd he).resolve_right hg.not_ge
  exact branch_of_path (E := E) hx (SublinearChart.sublinear_radialLaw _ ho hx) hm hl ha hb hp hq

end AllPowers

/-! ## Global estimates for physical classes -/

def LocalLower (e : Exponents n) (s : Set (Pair n)) : Prop :=
  ∃ r > 0, ∃ k > 0, ∀ z ∈ s, distanceSq e z ≤ r → k * distanceSq e z ≤ deficit e z

def CompactAtSharp (e : Exponents n) (s : Set (Pair n)) : Prop :=
  ∀ u : ℕ → Pair n, (∀ i, u i ∈ s) → Tendsto (deficit e ∘ u) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (distanceSq e ∘ u ∘ φ) atTop (𝓝 0)

def GlobalEstimate (e : Exponents n) (s : Set (Pair n)) : Prop :=
  ∃ c > 0, 0 < c / max (comparison 2 e.p) (comparison 2 e.r) ∧
    ∀ z ∈ s, c * distanceSq e z ≤ deficit e z ∧ deficit e z ≤ 4 * distanceSq e z ∧
      c / max (comparison 2 e.p) (comparison 2 e.r) * powerDistance e z ≤ deficit e z

/-- Apply compactness transfer on the joint range of the deficit and
distance to all nonnegative extremizers. This works also for weighted
problems where the origin is fixed. -/
theorem physical_transfer (e : Exponents n) {s : Set (Pair n)}
    (hs : ∀ z ∈ s, PositiveUnit e z) (hF : ∃ z ∈ s, e.extremal z)
    (hcomp : CompactAtSharp e s) {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hloc : ∀ z ∈ s, distanceSq e z ≤ r → k * distanceSq e z ≤ deficit e z) :
    GlobalEstimate e s ∧ (∃ ε > 0, ∀ z ∈ s, deficit e z < ε → distanceSq e z ≤ r) := by
  let q : s → ℝ × ℝ := fun z => (deficit e z.val, distanceSq e z.val)
  let X := ↥(Set.range q)
  let Q : s → X := fun z => ⟨q z, mem_range_self z⟩
  let D : X → ℝ := fun x => x.val.1
  let R : X → ℝ := fun x => x.val.2
  have hb (z : s) := physical_bounds (hs z z.property).1
  have hc : Continuous D := continuous_subtype_val.fst
  have hc' : Continuous R := continuous_subtype_val.snd
  have hconv : ∀ u : ℕ → X, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ (_ : ℕ → Unit) (φ : ℕ → ℕ) (x : X), StrictMono φ ∧
        Tendsto (fun i => u (φ i)) atTop (𝓝 x) := by
    intro u hu
    choose v hv using fun i => (u i).property
    have he (i : ℕ) : Q (v i) = u i := Subtype.ext (hv i)
    have hd : Tendsto (fun i => deficit e (v i).val) atTop (𝓝 0) :=
      hu.congr fun i => congrArg D (he i).symm
    obtain ⟨φ,hφ,hd'⟩ := hcomp (fun i => (v i).val) (fun i => (v i).property) hd
    obtain ⟨F,hF',h⟩ := hF
    have h0 : q ⟨F,hF'⟩ = (0,0) := Prod.ext ((deficit_zero (hs F hF')).mpr h) (distance_zero h)
    refine ⟨fun _ => (),φ,Q ⟨F,hF'⟩,hφ, ?_⟩
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun i => (u (φ i)).val) atTop (𝓝 (q ⟨F,hF'⟩))
    rw [h0]
    exact ((hd.comp hφ.tendsto_atTop).prodMk_nhds hd').congr fun i => hv (φ i)
  have hsurj : Function.Surjective Q := fun x => by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,Subtype.ext hy⟩
  obtain ⟨hseq,_,⟨ε,hε,hsmall⟩⟩ := bianchi_egnell_compactness_transfer
    (D := D) (R := R) (act := fun (_ : Unit) (x : X) => x)
    (by intro x; obtain ⟨z,rfl⟩ := hsurj x; exact (hb z).1.1)
    (fun _ _ => rfl) hc.lowerSemicontinuous
    (by intro x; obtain ⟨z,rfl⟩ := hsurj x; exact (hb z).2.1.1)
    (by norm_num : (0:ℝ) < 8)
    (by intro x; obtain ⟨z,rfl⟩ := hsurj x; exact (hb z).2.1.2)
    (fun _ _ => rfl) hc'
    (by
      intro x h
      obtain ⟨z,rfl⟩ := hsurj x
      exact distance_zero ((deficit_zero (hs z z.property)).mp h))
    hconv hr hk (by intro x; obtain ⟨z,rfl⟩ := hsurj x; exact hloc z z.property)
  obtain ⟨_,⟨c,hc,_,_,hm,hp,hpower⟩,_⟩ := theorem4_global_stability_full
    (ι := s) (μ := volume) (f := fun z => z.val.1) (g := fun z => z.val.2)
    (D := D ∘ Q) (d₂ := R ∘ Q) (cost := fun z => powerDistance e z.val)
    (K := 4) (p_gt_one e) (r_gt_one e) hr hk (optimizers_ne e) (optimizer_slots e)
    (fun z => (unit_slots (hs z z.property).1).1) (fun z => (unit_slots (hs z z.property).1).2)
    (fun z => (hb z).1.1) (fun z => (hb z).1.2)
    (fun z => mazur_glb e z.val) (fun z => power_glb e z.val)
    (fun z hz => ⟨hloc z z.property hz,physical_upper (hs z z.property)⟩)
    (fun u hu => hseq (Q ∘ u) hu)
  exact ⟨⟨c,hc,hp,fun z hz => ⟨(hm ⟨z,hz⟩).1,physical_upper (hs z hz),hpower ⟨z,hz⟩⟩⟩,
    ε,hε,fun z hz => hsmall (Q ⟨z,hz⟩)⟩

/-- The converse uses the very same physical deficit and orbit. -/
theorem estimate_iff (e : Exponents n) {s : Set (Pair n)} (hs : ∀ z ∈ s, PositiveUnit e z)
    (hF : ∃ z ∈ s, e.extremal z) :
    GlobalEstimate e s ↔ LocalLower e s ∧ CompactAtSharp e s := by
  constructor
  · rintro ⟨c,hc,_,hb⟩
    refine ⟨⟨1,one_pos,c,hc,fun z hz _ => (hb z hz).1⟩,?_⟩
    intro u hu hd
    refine ⟨id,strictMono_id,?_⟩
    have hh := hd.div_const c
    rw [zero_div] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => (physical_bounds (hs _ (hu i)).1).2.1.1)
      (fun i => (le_div_iff₀' hc).mpr (hb _ (hu i)).1)
  rintro ⟨⟨_,hr,_,hk,h⟩,hc⟩
  exact (physical_transfer e hs hF hc hr hk h).1

/-- Unconditional reduction on physical nonnegative unit pairs. The radial
compactness input is discharged, leaving only the local lower inequality
in that class. No compactness or local estimate is assumed in this theorem. -/
theorem physical_bianchi_egnell_unconditional (e : Exponents n) :
    (∀ z, PositiveUnit e z → deficit e z ≤ 4 * distanceSq e z) ∧
    (GlobalEstimate e {z | PositiveUnit e z} ↔
      LocalLower e {z | PositiveUnit e z} ∧ CompactAtSharp e {z | PositiveUnit e z}) ∧
    CompactAtSharp e {z | RadialUnit e z} ∧
    (GlobalEstimate e {z | RadialUnit e z} ↔ LocalLower e {z | RadialUnit e z}) := by
  obtain ⟨F,hF,_,ha,hb,_⟩ := exists_extremal e
  have hr : RadialUnit e F := ⟨hF.1,ha,hb⟩
  have hc : CompactAtSharp e {z | RadialUnit e z} := fun _ hu => radial_compactness e hu
  have he := estimate_iff e (s := {z | RadialUnit e z})
    (fun _ h => RadialUnit.positive h) ⟨F,hr,hF⟩
  exact ⟨fun _ => physical_upper, estimate_iff e (fun _ h => h) ⟨F,hr.positive,hF⟩,
    hc,he.trans ⟨And.left, fun h => ⟨h,hc⟩⟩⟩

/-! ## Unconditional interior curvature in the sense of touching parabolas -/

private theorem quadratic_support {G : ℝ → ℝ} (ha : AnalyticAt ℝ G 0)
    {c : ℝ} (hc : c < deriv (deriv G) 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), G 0 + s * deriv G 0 + c / 2 * s^2 ≤ G s := by
  let F := fun s => G s - s * deriv G 0 - c / 2 * (s*s)
  let H := fun s => deriv G s - deriv G 0 - c / 2 * (s+s)
  have hF : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt F (H s) s := by
    filter_upwards [ha.eventually_analyticAt] with s hs
    have h := hasDerivAt_id' s
    have h' := (hs.differentiableAt.hasDerivAt.sub (h.mul_const (deriv G 0))).sub
      ((h.mul h).const_mul (c/2))
    simp only [one_mul, mul_one] at h'
    exact h'
  have h₀ := hF.self_of_nhds
  have h₁ : deriv F =ᶠ[𝓝 (0:ℝ)] H := hF.mono fun _ hs => hs.deriv
  have h₂ : HasDerivAt H (deriv (deriv G) 0 - c / 2 * (1+1)) 0 :=
    (ha.deriv.differentiableAt.hasDerivAt.sub_const (deriv G 0)).sub
      (((hasDerivAt_id' (0:ℝ)).add (hasDerivAt_id' 0)).const_mul (c/2))
  have hpos : 0 < deriv (deriv F) 0 := by
    rw [(h₂.congr_of_eventuallyEq h₁).deriv]
    linarith
  have hmin : ∀ᶠ s in 𝓝 (0:ℝ), F 0 ≤ F s :=
    isLocalMin_of_deriv_deriv_pos hpos (by rw [h₀.deriv]; simp [H]) h₀.continuousAt
  filter_upwards [hmin] with s hs
  unfold F at hs
  linarith

/-- At every interior point, even without assuming any regularity of the
optimizer, each nonzero affine direction has a strictly positive lower
second variation. Every curvature strictly below the physical variance works. -/
theorem positive_second_variation {I : Set ℝ} {E : ℝ → Exponents n} {v : Velocity} {t : ℝ}
    (h : AffineOn I E v) (ht : t ∈ interior I) (hv : v ≠ 0) :
    ∃ m w : Density n, (E t).pairing (inputs (E t) m w) = sharpConst (E t) ∧
      let π := joint (E t) m w
      let Z := observable m w v
      0 < Stability.variance π Z ∧
      ∀ c < Stability.variance π Z, ∀ᶠ s in 𝓝 (0:ℝ),
        logSharp (E t) + s * (∫ z, Z z ∂π) + c / 2 * s^2 ≤ logSharp (E (t+s)) := by
  obtain ⟨m,w,hf⟩ := exists_frozen (E t)
  let := joint_prob hf
  refine ⟨m,w,hf,?_⟩
  intro π Z
  have hi : 0 ∈ interior (integrableExpSet Z π) := interior_exp h ht m w
  have hm : MemLp Z 2 π := by simpa using memLp_of_mem_interior_integrableExpSet hi 2
  refine ⟨Stability.variance_pos hm (observable_nonconstant _ _ _ hv),?_⟩
  intro c hc
  have he : deriv (deriv (cgf Z π)) 0 = Stability.variance π Z := by
    have hh := iteratedDeriv_two_cgf_eq_integral hi
    rw [iteratedDeriv_succ, iteratedDeriv_one, mgf_zero, div_one, deriv_cgf_zero hi,
      probReal_univ, div_one] at hh
    simpa only [zero_mul, Real.exp_zero, mul_one, Stability.variance, centered] using hh
  have hq := quadratic_support (analyticAt_cgf hi) (hc.trans_eq he.symm)
  have ht' : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  have ht'' : ∀ᶠ s : ℝ in 𝓝 0, t+s ∈ I := ht' (mem_interior_iff_mem_nhds.mp ht)
  filter_upwards [hq, ht''] with s hs hu
  have hb := log_support hf (h _ (interior_subset ht) _ hu)
  rw [add_sub_cancel_left] at hb
  rw [cgf_zero,zero_add,deriv_cgf_zero hi,probReal_univ,div_one] at hs
  change logSharp (E t) + cgf Z π s ≤ logSharp (E (t+s)) at hb
  linarith only [hs,hb]

/-! ## Differentiating the physical envelope on one reference measure -/

def likelihood (e d : Exponents n) (m w a b : Density n) (z : Space n × Space n) :=
  (Real.exp (logKernel d a b z) / sharpConst d) /
    (Real.exp (logKernel e m w z) / sharpConst e)

theorem joint_change (e d : Exponents n) (m w a b : Density n) (f : Space n × Space n → ℝ) :
    (∫ z, f z ∂joint d a b) =
      ∫ z, f z * likelihood e d m w a b z ∂joint e m w := by
  unfold joint
  rw [integral_withDensity_eq_integral_toReal_smul₀ (joint_meas d a b)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ (joint_meas e m w)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hp := div_pos (Real.exp_pos (logKernel e m w z)) (sharpConst_pos e)
  have hq := div_pos (Real.exp_pos (logKernel d a b z)) (sharpConst_pos d)
  dsimp only
  rw [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le, smul_eq_mul, smul_eq_mul]
  unfold likelihood
  rw [mul_left_comm, mul_comm (Real.exp (logKernel e m w z) / sharpConst e),
    div_mul_cancel₀ _ hp.ne', mul_comm]

/-- The exact Hessian follows from two first derivatives on the *fixed*
physical probability space. The observable is centered by the constant
at the base point. The zero integral condition on
its variation is the differentiated mass constraint. -/
theorem moving_schur {I : Set ℝ} {E : ℝ → Exponents n} {v : Velocity} {t : ℝ}
    (h : AffineOn I E v) (ht : t ∈ interior I) (hv : v ≠ 0)
    (m w : ℝ → Density n)
    (hf : ∀ᶠ u in 𝓝 t, (E u).pairing (inputs (E u) (m u) (w u)) = sharpConst (E u))
    (hd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun s => logSharp (E s)) u) :
    let π := joint (E t) (m t) (w t)
    let Z := fun u => observable (m u) (w u) v
    let θ := 1/(E t).p
    let η := 1/(E t).r
    ∀ (H K : Space n × Space n → ℝ), Stability.Response π (Z t) H K θ η →
    ∀ (Y R : ℝ → Lp ℝ 2 π) (A S : Lp ℝ 2 π),
      (∀ᶠ u in 𝓝 t, Y u =ᵐ[π] (fun z => Z u z - ∫ y, Z t y ∂π)) →
      (∀ᶠ u in 𝓝 t, R u =ᵐ[π] likelihood (E t) (E u) (m t) (w t) (m u) (w u)) →
      HasDerivAt Y A t → HasDerivAt R S t → (∫ z, A z ∂π) = 0 →
      S =ᵐ[π] score π (Z t) H K θ η →
      HasDerivAt (deriv (fun u => logSharp (E u)))
        (Stability.variance π (Z t) + θ*(1-θ)*corr π H H + η*(1-η)*corr π K K -
          2*θ*η*corr π H K) t ∧ 0 < deriv (deriv (fun u => logSharp (E u))) t := by
  intro π Z θ η H K hres Y R A S hy hr ha hs hA hS
  let := joint_prob hf.self_of_nhds
  let L := fun s => logSharp (E s)
  let c := ∫ y, Z t y ∂π
  have he : (fun u => deriv L u - c) =ᶠ[𝓝 t] fun u => ⟪Y u, R u⟫ := by
    filter_upwards [isOpen_interior.eventually_mem ht, hf, hd, hy, hr] with u hu hu' hd' hy' hr'
    let π' := joint (E u) (m u) (w u)
    let := joint_prob hu'
    have hi : Integrable (Z u) π' := by
      have hm : MemLp (Z u) 2 π' := by
        simpa using memLp_of_mem_interior_integrableExpSet (interior_exp h hu (m u) (w u)) 2
      exact hm.integrable (by norm_num)
    have h₁ : deriv L u = ∫ z, Z u z ∂π' := (first_variation h hu hu' hd').deriv
    have h₂ : (∫ z, Z u z ∂π') - c = ∫ z, Z u z - c ∂π' := by
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h₁,h₂]
    unfold π'
    rw [joint_change (E t) (E u) (m t) (w t) (m u) (w u),inner_Lp_eq_corr]
    refine integral_congr_ae ?_
    filter_upwards [hy',hr'] with z h₁' h₂'
    exact (congrArg₂ (· * ·) h₁' h₂').symm
  have hzero : ⟪A, R t⟫ = 0 := by
    rw [inner_Lp_eq_corr, ← hA]
    refine integral_congr_ae ?_
    filter_upwards [hr.self_of_nhds] with z hz
    rw [hz, likelihood, div_self (div_pos (Real.exp_pos _) (sharpConst_pos _)).ne', mul_one]
  have hc : ⟪Y t, S⟫ = corr π (centered π (Z t)) (score π (Z t) H K θ η) := by
    rw [inner_Lp_eq_corr]
    refine integral_congr_ae ?_
    filter_upwards [hy.self_of_nhds,hS] with z h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  have hh := ((HasDerivAt.inner ℝ ha hs).congr_of_eventuallyEq he).add_const c
  rw [hzero,add_zero,hc] at hh
  have hd₂ : HasDerivAt (deriv L) (corr π (centered π (Z t)) (score π (Z t) H K θ η)) t := by
    simpa only [sub_add_cancel] using hh
  exact ⟨(hessian_identity hres) ▸ hd₂,
    (hessian_positive hres (observable_nonconstant _ _ _ hv)).trans_eq hd₂.deriv.symm⟩

/-- With absolute deficit and a nonnegative reference set, a signed lower
bound is false even for a sign change of one exact maximizing slot.
For such data the reference set would have to include independent signs. -/
theorem signed_obstruction (e : Exponents n) :
    ∃ z : Pair n, e.unitPair z ∧ deficit e z = 0 ∧ 2 ≤ distanceSq e z := by
  obtain ⟨F,hF,hc,ha,_,_⟩ := exists_extremal e
  let z : Pair n := (fun x => -F.1 x,F.2)
  have hu : e.unitPair z := by
    refine ⟨hF.1.1.neg,hF.1.2.1,?_,hF.1.2.2.2⟩
    simpa only [z,abs_neg] using hF.1.2.2.1
  have he : e.pairing z = -e.pairing F := by
    simp only [Exponents.pairing,z,neg_mul,integral_neg]
  refine ⟨z,hu,by rw [deficit,he,abs_neg,hc,abs_of_pos (sharpConst_pos e),
    div_self (sharpConst_pos e).ne',sub_self],(mazur_glb e z).2 ?_⟩
  rintro _ ⟨G,hG,rfl⟩
  have hG' : e.extremal G := hG
  have hp := p_pos e
  have h₁ : Integrable (fun x => |F.1 x| ^ e.p) := moment_int hp hF.1.1
  have h₂ : Integrable (fun x => |G.1 x| ^ e.p) := moment_int hp hG'.1.1
  have hle : 2 ≤ mazurDistSq volume e.p z.1 G.1 := by
    calc
      (2:ℝ) = ∫ x, |F.1 x|^e.p + |G.1 x|^e.p := by
        rw [integral_add h₁ h₂, hF.1.2.2.1, hG'.1.2.2.1]
        norm_num
      _ ≤ mazurDistSq volume e.p z.1 G.1 := by
        apply integral_mono_ae (h₁.add h₂)
          (distanceTerm_int hp (unit_slots hu).1 (unit_slots hG'.1).1)
        filter_upwards [hG'.2.1] with x hx
        have hn : mazur e.p (z.1 x) = -mazur e.p (F.1 x) := by
          simp only [z,mazur,radial,norm_neg,smul_neg]
        change |F.1 x|^e.p + |G.1 x|^e.p ≤ distanceTerm e.p (z.1 x) (G.1 x)
        rw [distanceTerm,hn,mazur_nonnegative (ha.1 x) hp,mazur_nonnegative hx.1 hp,
          Real.norm_eq_abs,sq_abs,abs_of_nonneg (ha.1 x),abs_of_nonneg hx.1,
          ← half_square (ha.1 x) e.p,← half_square hx.1 e.p]
        nlinarith only [mul_nonneg (Real.rpow_nonneg (ha.1 x) (e.p/2))
          (Real.rpow_nonneg hx.1 (e.p/2))]
  exact hle.trans (le_add_of_nonneg_right (mazurDistSq_nonneg _ _))


#print axioms Velocity
#print axioms alphaDot
#print axioms displacement
#print axioms Along
#print axioms logSharp
#print axioms affine_alpha
#print axioms Density.input
#print axioms Density.unit
#print axioms inputs
#print axioms inputs_unit
#print axioms unit_support
#print axioms pairing_swap
#print axioms euler
#print axioms density_of_unit
#print axioms exists_frozen
#print axioms logKernel
#print axioms observable
#print axioms shift_log
#print axioms baseMeasure
#print axioms frozen_integral
#print axioms joint
#print axioms joint_meas
#print axioms joint_prob
#print axioms frozen_mgf
#print axioms no_power
#print axioms separated_logs
#print axioms observable_nonconstant
#print axioms strict_exp_mean
#print axioms log_support
#print axioms strict_support
#print axioms AffineOn
#print axioms interior_exp
#print axioms between_exp
#print axioms sharp_constant_log_convexity_unconditional
#print axioms second_min
#print axioms contact
#print axioms first_variation
#print axioms hessian_lower_bound
#print axioms unsigned_phase
#print axioms mass
#print axioms model_rows
#print axioms chartValue
#print axioms implicit_branch
#print axioms branch_of_path
#print axioms radial_eq_star
#print axioms radial_solution
#print axioms fiber_eq
#print axioms radial_energy
#print axioms singleton_energy
#print axioms sharp_of_fiber
#print axioms smooth_dependence_unconditional
#print axioms first_variation_unconditional
#print axioms coupling
#print axioms coupling_fst
#print axioms coupling_snd
#print axioms coupling_prob
#print axioms liftFirst
#print axioms liftSecond
#print axioms coupling_inner
#print axioms hardyLift
#print axioms normalFirst
#print axioms normalSecond
#print axioms compression
#print axioms normal_inner
#print axioms normal_gap
#print axioms Solved
#print axioms solve_slice
#print axioms leftSpace
#print axioms rightSpace
#print axioms affine_gap
#print axioms cylindrical_response
#print axioms cylindrical_schur
#print axioms response_at_exponents
#print axioms PositiveUnit
#print axioms optimizers
#print axioms deficit
#print axioms distanceSq
#print axioms powerDistance
#print axioms unit_slots
#print axioms optimizers_ne
#print axioms optimizer_slots
#print axioms mazur_glb
#print axioms power_glb
#print axioms physical_bounds
#print axioms optimizer_value
#print axioms deficit_zero
#print axioms distance_zero
#print axioms swap_optimizer
#print axioms swap_sharp
#print axioms optimizer_euler
#print axioms kernelPair
#print axioms kernelPair_nonneg
#print axioms left_weight
#print axioms right_weight
#print axioms half_square
#print axioms scalar_gap
#print axioms cross_bound
#print axioms product_gap
#print axioms distanceTerm
#print axioms upperTerm
#print axioms distanceTerm_ratio
#print axioms upperTerm_ratio
#print axioms distanceTerm_int
#print axioms upperTerm_int
#print axioms physical_upper_at
#print axioms physical_upper
#print axioms slot_pointwise
#print axioms first_slot
#print axioms second_slot
#print axioms stability_one_slot
#print axioms RadialUnit
#print axioms RadialUnit.positive
#print axioms radial_scale
#print axioms pull_error
#print axioms mazur_tendsto
#print axioms distance_tendsto
#print axioms radial_compactness
#print axioms radial_threshold
#print axioms rearrange
#print axioms rearrange_radial
#print axioms rearranged_compactness
#print axioms radialCoefficient
#print axioms radial_coefficient_exact
#print axioms branch_of_third_gap
#print axioms LocalLower
#print axioms CompactAtSharp
#print axioms GlobalEstimate
#print axioms physical_transfer
#print axioms estimate_iff
#print axioms physical_bianchi_egnell_unconditional
#print axioms quadratic_support
#print axioms positive_second_variation
#print axioms likelihood
#print axioms joint_change
#print axioms moving_schur
#print axioms signed_obstruction

end HlsLean.SmoothDependence
