import Scout1.Track1Ready
import Scout4.Scout4

/-!
# The two-weight Stein–Weiss inequality in the strict critical range

The ordinary HLS input, including Hedberg's estimate, is in `Scout1.Track1Ready`.
Put d = α - β - γ. On comparable radii the kernel is dominated by the Riesz
kernel of order d. On each of the two other regions we use Hölder with an
interior exponent s and then ordinary HLS at order s*d on the s-th power.
Tonelli gives the second region by transposition. A truncated duality test
recovers the strong norm, including almost everywhere absolute convergence.

The measure can be any additive Haar measure on a finite-dimensional real
normed space. The final statements use the project's unnormalized potential
and the actual unit-pair supremum from the paper.

* `SteinWeiss.bilinear`, `SteinWeiss.strong` and `SteinWeiss.real` prove the
  bounds. `SteinWeiss.line` specializes the result to Lebesgue measure on ℝ.
* `SteinWeiss.integrable_product` and `SteinWeiss.adjoint` justify Fubini.
* `Global.Exponents.sharp_bounds`, `sharp_isLeast` and `sharp_isLeast_swap`
  identify one positive finite optimal constant in both directions.
  `sharp_toReal` gives the literal real supremum, independently of attainment.
-/

noncomputable section
open MeasureTheory Module Metric Set Filter
open scoped ENNReal

namespace HlsLean.SteinWeiss

variable {E : Type*} [NormedAddCommGroup E]

/-- The unnormalized positive kernel, with extended real powers on the null sets. -/
def kernel (n α β γ : ℝ) (x y : E) : ℝ≥0∞ :=
  ‖x‖ₑ ^ (-β) * ‖x - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (-γ)

-- The ball is deliberately enlarged from radius ‖x‖/2 to ‖x‖.
-- The prefactor makes the s'-moment independent of x away from zero.
private def weight (n γ s : ℝ) (x y : E) : ℝ≥0∞ :=
  (ball (0 : E) ‖x‖).indicator
    (fun z => ‖x‖ₑ ^ (γ - n / s.conjExponent) * ‖z‖ₑ ^ (-γ)) y

private def side (n d γ s : ℝ) (x y : E) : ℝ≥0∞ :=
  weight n γ s x y * ‖x - y‖ₑ ^ ((s * d - n) / s)

private def cost (n β γ s : ℝ) : ℝ≥0∞ :=
  (3 : ℝ≥0∞) ^ β * (3 : ℝ≥0∞) ^ (n / s.conjExponent - γ)

private lemma compare {u v : E} {b : ℝ} (hb : 0 ≤ b)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ‖v‖ ≤ 3 * ‖u‖) :
    ‖u‖ₑ ^ (-b) ≤ (3 : ℝ≥0∞) ^ b * ‖v‖ₑ ^ (-b) := by
  have hu' := norm_pos_iff.mpr hu
  have hv' := norm_pos_iff.mpr hv
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hpow : ‖u‖ ^ (-b) ≤ (3 : ℝ) ^ b * ‖v‖ ^ (-b) := by
    calc
      _ ≤ (‖v‖ / 3) ^ (-b) := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow hv'.le h3.le, Real.rpow_neg h3.le, div_inv_eq_mul, mul_comm]
  have hh := ENNReal.ofReal_le_ofReal hpow
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hu',
    ← ENNReal.ofReal_rpow_of_pos hv', ← ENNReal.ofReal_rpow_of_pos h3, ofReal_norm, ofReal_norm] at hh
  norm_num at hh
  exact hh

private lemma small {n α β γ s : ℝ} (hb : 0 ≤ β) (hs : 1 < s)
    (hw : γ * s.conjExponent < n) {x y : E}
    (hx : x ≠ 0) (hxy : x ≠ y) (hy : 2 * ‖y‖ < ‖x‖) :
    kernel n α β γ x y ≤ cost n β γ s * side n (α - β - γ) γ s x y := by
  have hc := Real.HolderConjugate.conjExponent hs
  have hsp := hc.symm.pos
  have hz := sub_ne_zero.mpr hxy
  have h₁ := compare hb hx hz (by linarith [norm_sub_le x y, norm_nonneg y])
  have h₂ := compare (sub_nonneg.mpr ((lt_div_iff₀ hsp).mpr hw).le) hz hx
    (by linarith [norm_sub_norm_le x y, norm_nonneg y])
  have hm : y ∈ ball (0 : E) ‖x‖ := by
    rw [mem_ball, dist_zero_right]
    linarith [norm_nonneg y]
  have he : -β + (α - n) =
      -(n / s.conjExponent - γ) + (s * (α - β - γ) - n) / s := by
    have hs0 := hc.ne_zero
    rw [sub_div, mul_div_cancel_left₀ _ hs0, div_eq_mul_inv n s.conjExponent,
      div_eq_mul_inv n s]
    linear_combination n * hc.inv_add_inv_eq_one
  unfold kernel cost side weight
  rw [indicator_of_mem hm]
  calc
    _ ≤ ((3 : ℝ≥0∞) ^ β * ‖x - y‖ₑ ^ (-β)) * ‖x - y‖ₑ ^ (α - n) * ‖y‖ₑ ^ (-γ) := by
      gcongr
    _ = (3 : ℝ≥0∞) ^ β * (‖x - y‖ₑ ^ (-(n / s.conjExponent - γ)) *
        ‖x - y‖ₑ ^ ((s * (α - β - γ) - n) / s)) * ‖y‖ₑ ^ (-γ) := by
      rw [mul_assoc ((3 : ℝ≥0∞) ^ β), ← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hz)
        enorm_ne_top, he, ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hz) enorm_ne_top]
    _ ≤ (3 : ℝ≥0∞) ^ β * (((3 : ℝ≥0∞) ^ (n / s.conjExponent - γ) *
        ‖x‖ₑ ^ (-(n / s.conjExponent - γ))) * ‖x - y‖ₑ ^ ((s * (α - β - γ) - n) / s)) *
        ‖y‖ₑ ^ (-γ) := by gcongr
    _ = _ := by rw [neg_sub]; ac_rfl

private lemma middle {n α β γ : ℝ} (hb : 0 ≤ β) (hg : 0 ≤ γ)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h₁ : ‖x‖ ≤ 2 * ‖y‖) (h₂ : ‖y‖ ≤ 2 * ‖x‖) :
    kernel n α β γ x y ≤ ((3 : ℝ≥0∞) ^ β * (3 : ℝ≥0∞) ^ γ) *
      ‖x - y‖ₑ ^ (α - β - γ - n) := by
  have hz := sub_ne_zero.mpr hxy
  have hz' := enorm_ne_zero.mpr hz
  have hb' := compare hb hx hz (by linarith [norm_sub_le x y])
  have hg' := compare hg hy hz (by linarith [norm_sub_le x y])
  unfold kernel
  calc
    _ ≤ ((3 : ℝ≥0∞) ^ β * ‖x - y‖ₑ ^ (-β)) * ‖x - y‖ₑ ^ (α - n) *
        ((3 : ℝ≥0∞) ^ γ * ‖x - y‖ₑ ^ (-γ)) := by gcongr
    _ = _ := by
      rw [show α - β - γ - n = -β + (α - n) + -γ by ring,
        ENNReal.rpow_add _ _ hz' enorm_ne_top, ENNReal.rpow_add _ _ hz' enorm_ne_top]
      ac_rfl

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "N" => (finrank ℝ E : ℝ)

private def mass (μ : Measure E) (γ s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (N / (N + -γ * s.conjExponent)) * μ (ball 0 1)

private lemma weight_moment [Nontrivial E] {γ s : ℝ} (hs : 1 < s)
    (hw : γ * s.conjExponent < N) {x : E} (hx : x ≠ 0) :
    ∫⁻ y, weight N γ s x y ^ s.conjExponent ∂μ = mass μ γ s := by
  let t := s.conjExponent
  have ht : 0 < t := (Real.HolderConjugate.conjExponent hs).symm.pos
  have hpos := norm_pos_iff.mpr hx
  have he : (γ - N / t) * t = -(N + -γ * t) := by
    rw [sub_mul, div_mul_cancel₀ _ ht.ne']
    ring
  have hb : -N < -γ * t := by dsimp [t]; linarith
  have hpow : (fun y => weight N γ s x y ^ t) =
      (ball (0 : E) ‖x‖).indicator (fun y => ‖x‖ₑ ^ (-(N + -γ * t)) * ‖y‖ₑ ^ (-γ * t)) := by
    funext y
    by_cases hy : y ∈ ball (0 : E) ‖x‖
    · unfold weight
      rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, he]
    · simp only [weight, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht]
  change (∫⁻ y, weight N γ s x y ^ t ∂μ) = _
  rw [hpow, lintegral_indicator measurableSet_ball,
    lintegral_const_mul _ (show Measurable (fun y : E => ‖y‖ₑ ^ (-γ * t)) from
      measurable_id.enorm.pow_const _),
    PDEResLib.lintegral_ball_norm_rpow μ hb hpos,
    show N * ‖x‖ ^ (N + -γ * t) / (N + -γ * t) =
      ‖x‖ ^ (N + -γ * t) * (N / (N + -γ * t)) by ring,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) _),
    ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, ← mul_assoc, ← mul_assoc,
    ← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hx) enorm_ne_top, neg_add_cancel,
    ENNReal.rpow_zero, one_mul]
  rfl

private lemma measurable_side (n d γ s : ℝ) :
    Measurable (Function.uncurry (side n d γ s : E → E → ℝ≥0∞)) := by
  have hw : Measurable (fun z : E × E => weight n γ s z.1 z.2) := by
    have h : (fun z : E × E => weight n γ s z.1 z.2) =
        {z : E × E | ‖z.2‖ < ‖z.1‖}.indicator
          (fun z => ‖z.1‖ₑ ^ (γ - n / s.conjExponent) * ‖z.2‖ₑ ^ (-γ)) := by
      funext z
      simp [weight, indicator]
    rw [h]
    exact ((measurable_fst.enorm.pow_const _).mul
      (measurable_snd.enorm.pow_const _)).indicator
      (measurableSet_lt measurable_snd.norm measurable_fst.norm)
  exact hw.mul ((measurable_fst.sub measurable_snd).enorm.pow_const _)

private lemma side_pointwise [Nontrivial E] {γ s d : ℝ} (hs : 1 < s)
    (hw : γ * s.conjExponent < N) {G : E → ℝ≥0∞} (hG : AEMeasurable G μ)
    {x : E} (hx : x ≠ 0) :
    ∫⁻ y, side N d γ s x y * G y ∂μ ≤
      (mass μ γ s) ^ (1 / s.conjExponent) *
        (PDEResLib.rieszPotential μ (s*d) (fun y => G y ^ s) x) ^ (1 / s) := by
  have hc := Real.HolderConjugate.conjExponent hs
  have hW : Measurable (weight N γ s x) :=
    (measurable_const.mul (measurable_id.enorm.pow_const _)).indicator measurableSet_ball
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc.symm hW.aemeasurable
    (((measurable_const (a := x) |>.sub measurable_id).enorm.pow_const
      ((s*d - N) / s)).aemeasurable.mul hG)
  simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hc.pos.le, ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ hc.ne_zero, weight_moment hs hw hx, ← mul_assoc] at hH
  exact hH

/-- Nonnegative bilinear integral on the product measure. -/
def form (μ : Measure E) (K : E → E → ℝ≥0∞) (F G : E → ℝ≥0∞) :=
  ∫⁻ z, F z.1 * (K z.1 z.2 * G z.2) ∂μ.prod μ

omit [BorelSpace E] in
private lemma form_eq {K : E → E → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    form μ K F G = ∫⁻ x, F x * (∫⁻ y, K x y * G y ∂μ) ∂μ := by
  unfold form
  refine (lintegral_prod _ (hF.comp_fst.mul (hK.aemeasurable.mul hG.comp_snd))).trans ?_
  exact lintegral_congr fun x => lintegral_const_mul'' (F x) (f := fun y => K x y * G y)
    ((hK.comp ((measurable_const (a := x)).prodMk measurable_id)).aemeasurable.mul hG)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma norm_eq {p : ℝ} (hp : 0 < p) (F : E → ℝ≥0∞) :
    eLpNorm F (ENNReal.ofReal p) μ = (∫⁻ x, F x ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp only [enorm_eq_self]

-- Take s-th roots of ordinary HLS at order s*d, with input G^s in L^(r/s).
private lemma rooted_hls {d s q r : ℝ}
    (hs : 1 < s) (hr : 0 < r) (hq : 0 < q) (hsd : 0 < s*d) (hsn : s*d < N)
    (hrs : 1 < r/s) (he : (q/s)⁻¹ = (r/s)⁻¹ - (s*d) / N)
    {G : E → ℝ≥0∞} (hG : AEMeasurable G μ) :
    eLpNorm (fun x => (PDEResLib.rieszPotential μ (s*d) (fun y => G y ^ s) x) ^ (1/s))
        (ENNReal.ofReal q) μ ≤
      PDEResLib.rieszPotentialConst μ (s*d) (r/s) ^ (1/s) *
        eLpNorm G (ENNReal.ofReal r) μ := by
  have hs0 : 0 < s := by linarith
  have h := HLSScout.hlsENorm hsd hsn hrs (div_pos hq hs0) he (hG.pow_const s)
  rw [norm_eq (div_pos hq hs0), norm_eq (div_pos hr hs0)] at h
  have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/s)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / (q/s) * (1/s) = 1/q by field_simp,
    show 1 / (r/s) * (1/s) = 1/r by field_simp] at h'
  simp only [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne'] at h'
  rw [norm_eq hq, norm_eq hr]
  simp only [← ENNReal.rpow_mul, one_div_mul_eq_div]
  exact h'

private lemma side_bound [Nontrivial E] {γ d s p r q : ℝ}
    (hc : p.HolderConjugate q) (hr : 0 < r) (hs : 1 < s)
    (hw : γ * s.conjExponent < N) (hsd : 0 < s*d) (hsn : s*d < N)
    (hrs : 1 < r/s) (he : (q/s)⁻¹ = (r/s)⁻¹ - (s*d) / N)
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    form μ (side N d γ s) F G ≤
      (mass μ γ s ^ (1 / s.conjExponent) *
      PDEResLib.rieszPotentialConst μ (s*d) (r/s) ^ (1/s)) *
      eLpNorm F (ENNReal.ofReal p) μ * eLpNorm G (ENNReal.ofReal r) μ := by
  let U := fun x => (PDEResLib.rieszPotential μ (s*d) (fun y => G y ^ s) x) ^ (1/s)
  let A := mass μ γ s ^ (1 / s.conjExponent)
  have hu : Measurable U :=
    (PDEResLib.measurable_rieszPotential_of_aemeasurable (hG.pow_const s)).pow_const _
  have hh : ∫⁻ x, F x * U x ∂μ ≤
      eLpNorm F (ENNReal.ofReal p) μ * eLpNorm U (ENNReal.ofReal q) μ := by
    rw [norm_eq hc.pos, norm_eq hc.symm.pos]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hF hu.aemeasurable
  rw [form_eq (measurable_side ..) hF hG]
  calc
    _ ≤ ∫⁻ x, A * (F x * U x) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [μ.ae_ne 0] with x hx
      rw [mul_left_comm]
      exact mul_le_mul_right (side_pointwise hs hw hG hx) _
    _ = A * ∫⁻ x, F x * U x ∂μ := lintegral_const_mul'' _ (hF.mul hu.aemeasurable)
    _ ≤ A * (eLpNorm F (ENNReal.ofReal p) μ *
        (PDEResLib.rieszPotentialConst μ (s*d) (r/s) ^ (1/s) *
          eLpNorm G (ENNReal.ofReal r) μ)) := by
      exact mul_le_mul_right (hh.trans (mul_le_mul_right
        (rooted_hls hs hr hc.symm.pos hsd hsn hrs he hG) _)) _
    _ = _ := by dsimp [A]; ac_rfl

private lemma three_fin (a : ℝ) : (3 : ℝ≥0∞) ^ a < ⊤ :=
  lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))

private lemma cost_fin (n β γ s : ℝ) : cost n β γ s < ⊤ :=
  ENNReal.mul_lt_top (three_fin _) (three_fin _)

-- Bound the kernel by a sum on the whole product. The enlarged regions
-- may overlap because every majorant is nonnegative.
private lemma split [Nontrivial E] {α β γ s t : ℝ}
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : 1 < s) (ht : 1 < t)
    (hw : γ * s.conjExponent < N) (hv : β * t.conjExponent < N)
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    let d := α - β - γ
    form μ (kernel N α β γ) F G ≤
      cost N β γ s * form μ (side N d γ s) F G +
      cost N γ β t * form μ (side N d β t) G F +
      ((3 : ℝ≥0∞) ^ β * (3 : ℝ≥0∞) ^ γ) *
        form μ (fun x y => ‖x - y‖ₑ ^ (d - N)) F G := by
  intro d
  let A (z : E × E) := F z.1 * (side N d γ s z.1 z.2 * G z.2)
  let B (z : E × E) := G z.1 * (side N d β t z.1 z.2 * F z.2)
  let C (z : E × E) := F z.1 * (‖z.1 - z.2‖ₑ ^ (d - N) * G z.2)
  have hA : AEMeasurable A (μ.prod μ) :=
    hF.comp_fst.mul ((measurable_side ..).aemeasurable.mul hG.comp_snd)
  have hB : AEMeasurable B (μ.prod μ) :=
    hG.comp_fst.mul ((measurable_side ..).aemeasurable.mul hF.comp_snd)
  have hC : AEMeasurable C (μ.prod μ) :=
    hF.comp_fst.mul (((measurable_fst.sub measurable_snd).enorm.pow_const _).aemeasurable.mul
      hG.comp_snd)
  let a := cost N β γ s
  let b := cost N γ β t
  let c := (3 : ℝ≥0∞) ^ β * (3 : ℝ≥0∞) ^ γ
  have ha : AEMeasurable (fun z => a * A z) (μ.prod μ) := aemeasurable_const.mul hA
  have hbs : AEMeasurable (fun z : E × E => b * B z.swap) (μ.prod μ) :=
    aemeasurable_const.mul hB.prod_swap
  have hne : ∀ᵐ z : E × E ∂μ.prod μ, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((isOpen_ne_fun continuous_fst continuous_const).measurableSet.inter
      ((isOpen_ne_fun continuous_snd continuous_const).measurableSet.inter
        (isOpen_ne_fun continuous_fst continuous_snd).measurableSet))).mpr
    filter_upwards [μ.ae_ne 0] with x hx
    filter_upwards [μ.ae_ne 0, μ.ae_ne x] with y hy hyx
    exact ⟨hx, hy, hyx.symm⟩
  calc
    _ ≤ ∫⁻ z, a * A z + b * B z.swap + c * C z ∂μ.prod μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hne] with ⟨x, y⟩ h
      obtain ⟨hx, hy, hxy⟩ := h
      dsimp only at hx hy hxy
      rcases lt_or_ge (2 * ‖y‖) ‖x‖ with h₁ | h₁
      · refine le_add_right (le_add_right ?_)
        calc
          _ ≤ F x * (cost N β γ s * side N d γ s x y * G y) :=
            mul_le_mul_right (mul_le_mul_left (small hb hs hw hx hxy h₁) _) _
          _ = _ := by dsimp [A, a]; ac_rfl
      rcases lt_or_ge (2 * ‖x‖) ‖y‖ with h₂ | h₂
      · refine le_add_right (le_add_left ?_)
        have hk : kernel N α β γ x y ≤ b * side N d β t y x := by
          have h' := small hg ht hv hy (Ne.symm hxy) h₂ (α := α)
          rw [show α - γ - β = d by dsimp [d]; ring] at h'
          refine le_trans (le_of_eq ?_) h'
          unfold kernel
          rw [enorm_sub_rev x y, mul_comm, mul_comm (‖x‖ₑ ^ (-β)), ← mul_assoc]
        calc
          _ ≤ F x * (b * side N d β t y x * G y) :=
            mul_le_mul_right (mul_le_mul_left hk _) _
          _ = _ := by dsimp [B]; ac_rfl
      · refine le_add_left ?_
        calc
          _ ≤ F x * (c * ‖x - y‖ₑ ^ (d - N) * G y) :=
            mul_le_mul_right (mul_le_mul_left (middle hb hg hx hy hxy h₁ h₂) _) _
          _ = _ := by dsimp [C]; ac_rfl
    _ = _ := by
      have hab : AEMeasurable (fun z => a * A z + b * B z.swap) (μ.prod μ) := ha.add hbs
      rw [lintegral_add_left' hab, lintegral_add_left' ha, lintegral_const_mul'' a hA,
        lintegral_const_mul'' b (show AEMeasurable (fun z => B z.swap) (μ.prod μ)
          from hB.prod_swap), lintegral_prod_swap B, lintegral_const_mul'' c hC]
      rfl

/-- Admissibility is invariant under simultaneous exchange of weights and inputs. -/
theorem _root_.HlsLean.Riesz.Critical.swap {n α β γ p r : ℝ}
    (h : Riesz.Critical n α β γ p r) : Riesz.Critical n α γ β r p :=
  ⟨h.dim, h.order, h.subdim, h.right, h.left, by linarith [h.strict],
    by rw [add_comm (1/r), add_comm γ]; exact h.hyperbola, h.rightWeight, h.leftWeight⟩

/-- Identify the conjugate exponent in the convention of the critical system. -/
theorem holder {p : ℝ} (hp : 1 < p) : p.HolderConjugate (1 / (p - 1) + 1) := by
  have h := Real.HolderConjugate.conjExponent hp
  rw [show 1 / (p - 1) + 1 = p.conjExponent by
    rw [h.conjugate_eq]; have := h.sub_one_pos; field_simp; ring]
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma below {d r q : ℝ} (hd : 0 < d) (hn : d < N)
    (hr : 1 < r) (hq : 0 < q) (he : q⁻¹ = r⁻¹ - d / N) : d * r < N := by
  have h : d / N < 1 / r := by rw [one_div]; linarith [inv_pos.mpr hq]
  simpa only [one_mul] using
    (div_lt_div_iff₀ (hd.trans hn) (zero_lt_one.trans hr)).mp h

-- The strict condition on the input weight gives 1 < s < r and γ*s' < N.
private lemma one_side (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {γ d p r q : ℝ} (hn : 0 < N) (hd : 0 < d) (hr : 1 < r)
    (hc : p.HolderConjugate q) (hg : 0 ≤ γ) (hw : γ < N / (r / (r - 1)))
    (he : q⁻¹ = r⁻¹ - d / N) :
    ∃ s : ℝ, 1 < s ∧ γ * s.conjExponent < N ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {F G : E → ℝ≥0∞}, AEMeasurable F μ → AEMeasurable G μ →
        form μ (side N d γ s) F G ≤
          C * eLpNorm F (ENNReal.ofReal p) μ * eLpNorm G (ENNReal.ofReal r) μ := by
  obtain ⟨s, hs, _, hw', hsd, hsn, hrs, hqs, he'⟩ :=
    HLSScout.exists_tailExponent hn hd hr hc.symm.pos hg hw he
  refine ⟨s, hs, hw', _, ?_, fun hf hh =>
    side_bound hc (zero_lt_one.trans hr) hs hw' hsd hsn hrs he' hf hh⟩
  have ht := (Real.HolderConjugate.conjExponent hs).symm.pos
  have hs0 : 0 < s := by linarith
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (PDEResLib.rieszPotentialConst_lt_top hsd hrs (below hsd hsn hrs hqs he')).ne)

private lemma center_bound {d p r : ℝ} (hd : 0 < d) (hn : d < N)
    (hp : 1 < p) (hr : 1 < r) (he : r⁻¹ + p⁻¹ + (N - d) / N = 2)
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    form μ (fun x y => ‖x - y‖ₑ ^ (d - N)) F G ≤
      PDEResLib.rieszPotentialConst μ d r *
        eLpNorm F (ENNReal.ofReal p) μ * eLpNorm G (ENNReal.ofReal r) μ := by
  rw [form_eq (by exact (measurable_fst.sub measurable_snd).enorm.pow_const _) hF hG,
    norm_eq (zero_lt_one.trans hp), norm_eq (zero_lt_one.trans hr), mul_right_comm]
  exact PDEResLib.lintegral_mul_rieszPotential_le hd hn hr hp he hG hF

/-- The two-weight bound for the positive form. The same constant works for all
a.e.-measurable inputs, including those with infinite extended norm. -/
theorem bilinear (μ : Measure E) [μ.IsAddHaarMeasure] {α β γ p r : ℝ}
    (h : Riesz.Critical N α β γ p r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {F G : E → ℝ≥0∞}, AEMeasurable F μ → AEMeasurable G μ →
      form μ (kernel N α β γ) F G ≤
        C * eLpNorm F (ENNReal.ofReal p) μ * eLpNorm G (ENNReal.ofReal r) μ := by
  let d := α - β - γ
  have hn : 0 < N := h.order.trans h.subdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hn)
  have hd : 0 < d := by dsimp [d]; linarith [h.strict]
  have hdn : d < N := by dsimp [d]; linarith [h.left, h.right, h.subdim]
  have hp := (Riesz.steinWeiss h).p_gt
  have hr := (Riesz.steinWeiss h).r_gt
  obtain ⟨s, hs, hw, A, ha, hA⟩ := one_side μ hn hd hr (holder hp)
    h.right h.rightWeight (HLSScout.criticalGain h)
  have ht' := HLSScout.criticalGain h.swap
  rw [show α - γ - β = d by dsimp [d]; ring] at ht'
  obtain ⟨t, ht, hv, B, hb, hB⟩ := one_side μ hn hd hp (holder hr)
    h.left h.leftWeight ht'
  have he : r⁻¹ + p⁻¹ + (N - d) / N = 2 := by
    rw [show N - d = β + γ + N - α by dsimp [d]; ring, add_comm r⁻¹, ← one_div, ← one_div r]
    exact h.hyperbola
  have hc : PDEResLib.rieszPotentialConst μ d r < ⊤ :=
    PDEResLib.rieszPotentialConst_lt_top hd hr
      (below hd hdn hr (holder hp).symm.pos (HLSScout.criticalGain h))
  refine ⟨cost N β γ s * A + cost N γ β t * B +
    ((3 : ℝ≥0∞) ^ β * (3 : ℝ≥0∞) ^ γ) * PDEResLib.rieszPotentialConst μ d r, ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (cost_fin ..) ha, ENNReal.mul_lt_top (cost_fin ..) hb⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (three_fin _) (three_fin _)) hc⟩
  intro F G hF hG
  refine (split h.left h.right hs ht hw hv hF hG).trans ?_
  simp only [add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_right (hA hF hG) _).trans_eq (by simp only [mul_assoc])
  · exact (mul_le_mul_right (hB hG hF) _).trans_eq (by ac_rfl)
  · exact (mul_le_mul_right (center_bound hd hdn hp hr he hF hG) _).trans_eq
      (by simp only [mul_assoc])

/-! ## Positive duality and the strong bound -/

section Duality

/-- Test the positive operator against finite-moment inputs. Using simple
minorants of U^q avoids assuming even a.e. finiteness of U in this step. -/
theorem norm_le_of_testing {X : Type*} [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    {p q : ℝ} (hc : p.HolderConjugate q) {U : X → ℝ≥0∞} {C : ℝ≥0∞}
    (test : ∀ F : X → ℝ≥0∞, Measurable F → eLpNorm F (ENNReal.ofReal p) ν < ⊤ →
      ∫⁻ x, F x * U x ∂ν ≤ eLpNorm F (ENNReal.ofReal p) ν * C) :
    eLpNorm U (ENNReal.ofReal q) ν ≤ C := by
  rw [norm_eq hc.symm.pos, one_div, ENNReal.rpow_inv_le_iff hc.symm.pos]
  by_contra! h
  rw [lintegral_eq_nnreal] at h
  simp only [lt_iSup_iff] at h
  obtain ⟨v, hv, hv'⟩ := h
  have hv'' : C ^ q < ∫⁻ x, v x ∂ν :=
    hv'.trans_eq (SimpleFunc.lintegral_eq_lintegral ..).symm
  obtain ⟨w, hw, hwf, hwl⟩ := SimpleFunc.exists_lt_lintegral_simpleFunc_of_lt_lintegral hv''
  let W := fun x => (w x : ℝ≥0∞)
  let J := ∫⁻ x, W x ∂ν
  let F := fun x => W x ^ p⁻¹
  have hj : 0 < J := lt_of_le_of_lt bot_le hwl
  have hn : eLpNorm F (ENNReal.ofReal p) ν = J ^ p⁻¹ := by
    rw [norm_eq hc.pos, one_div]
    simp only [F, ENNReal.rpow_inv_rpow hc.ne_zero]
    rfl
  have hm : Measurable F := w.measurable.coe_nnreal_ennreal.pow_const _
  have hfin : J ^ p⁻¹ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hc.inv_pos.le hwf.ne
  have split_pow (z : ℝ≥0∞) : z ^ p⁻¹ * z ^ q⁻¹ = z := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hc.inv_pos.le hc.symm.inv_pos.le,
      hc.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hb : J ^ p⁻¹ * J ^ q⁻¹ ≤ J ^ p⁻¹ * C := by
    rw [split_pow, ← hn]
    refine le_trans ?_ (test F hm (hn.trans_lt hfin))
    refine lintegral_mono fun x => ?_
    exact (split_pow (W x)).symm.le.trans
      (mul_le_mul_right ((ENNReal.rpow_inv_le_iff hc.symm.pos).mpr
        ((ENNReal.coe_le_coe.mpr (hw x)).trans (hv x))) _)
  have hle := (ENNReal.mul_le_mul_iff_right
    (ENNReal.rpow_pos hj hwf.ne).ne' hfin.ne).mp hb
  exact hwl.not_ge ((ENNReal.rpow_inv_le_iff hc.symm.pos).mp hle)

end Duality

private lemma measurable_kernel (n α β γ : ℝ) :
    Measurable (Function.uncurry (kernel n α β γ : E → E → ℝ≥0∞)) :=
  ((measurable_fst.enorm.pow_const _).mul
    ((measurable_fst.sub measurable_snd).enorm.pow_const _)).mul
      (measurable_snd.enorm.pow_const _)

/-- The strong positive Stein–Weiss estimate for arbitrary nonnegative inputs. -/
theorem strong (μ : Measure E) [μ.IsAddHaarMeasure] {α β γ p r : ℝ}
    (h : Riesz.Critical N α β γ p r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {G : E → ℝ≥0∞}, AEMeasurable G μ →
      eLpNorm (fun x => ∫⁻ y, kernel N α β γ x y * G y ∂μ)
        (ENNReal.ofReal (1 / (p - 1) + 1)) μ ≤ C * eLpNorm G (ENNReal.ofReal r) μ := by
  obtain ⟨C, hc, hC⟩ := bilinear μ h
  refine ⟨C, hc, fun {G} hG => norm_le_of_testing (holder (Riesz.steinWeiss h).p_gt) ?_⟩
  intro F hF _
  rw [← form_eq (measurable_kernel ..) hF.aemeasurable hG, mul_left_comm, ← mul_assoc]
  exact hC hF.aemeasurable hG

/-! ## Real inputs -/

/-- Unnormalized weighted fractional integral. Specialize to E = ℝ for the line,
or take both weights zero for the Riesz potential. -/
def weighted (μ : Measure E) (α β γ : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ‖x‖ ^ (-β) * ∫ y, ‖x - y‖ ^ (α - N) * ‖y‖ ^ (-γ) * g y ∂μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma power_le (x : E) (a : ℝ) : ‖‖x‖ ^ a‖ₑ ≤ ‖x‖ₑ ^ a := by
  by_cases hx : x = 0
  · by_cases ha : a = 0
    · simp [ha]
    · simp [hx, Real.zero_rpow ha]
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) _),
    ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx), ofReal_norm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma kernel_dom (n α β γ : ℝ) (x y : E) (v : ℝ) :
    ‖‖x‖ ^ (-β) * (‖x - y‖ ^ (α - n) * ‖y‖ ^ (-γ) * v)‖ₑ ≤
      kernel n α β γ x y * ‖v‖ₑ := by
  simp only [kernel, enorm_mul, mul_assoc]
  gcongr <;> exact power_le _ _

/-- Real Stein–Weiss with absolute convergence of the defining integrals a.e.
This includes every positive dimension, both zero-weight faces and their intersection. -/
theorem real (μ : Measure E) [μ.IsAddHaarMeasure] {α β γ p r : ℝ}
    (h : Riesz.Critical N α β γ p r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {g : E → ℝ}, MemLp g (ENNReal.ofReal r) μ →
      (∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (α - N) * ‖y‖ ^ (-γ) * g y) μ) ∧
      MemLp (weighted μ α β γ g) (ENNReal.ofReal (1 / (p - 1) + 1)) μ ∧
      eLpNorm (weighted μ α β γ g) (ENNReal.ofReal (1 / (p - 1) + 1)) μ ≤
        C * eLpNorm g (ENNReal.ofReal r) μ := by
  obtain ⟨C, hc, hb⟩ := strong μ h
  refine ⟨C, hc, ?_⟩
  intro g hg
  let q := 1 / (p - 1) + 1
  have hq : 0 < q := (holder (Riesz.steinWeiss h).p_gt).symm.pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    exact_mod_cast h.order.trans h.subdim)
  let G := fun y => ‖g y‖ₑ
  let U := fun x => ∫⁻ y, kernel N α β γ x y * G y ∂μ
  have hG : AEMeasurable G μ := hg.1.enorm
  have hU : AEMeasurable U μ :=
    ((measurable_kernel N α β γ).aemeasurable.mul hG.comp_snd).lintegral_prod_right'
  have hnorm : eLpNorm U (ENNReal.ofReal q) μ ≤ C * eLpNorm g (ENNReal.ofReal r) μ := by
    simpa only [G, eLpNorm_enorm] using hb hG
  have hfin := hnorm.trans_lt (ENNReal.mul_lt_top hc hg.2)
  have hufin : ∀ᵐ x ∂μ, U x < ⊤ := by
    have he := Scout4.Kernel.eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hU
    rw [ENNReal.toReal_ofReal hq.le] at he
    have hf := ae_lt_top' (hU.pow_const q)
      (he ▸ ENNReal.rpow_ne_top_of_nonneg hq.le hfin.ne)
    filter_upwards [hf] with x hx
    exact lt_top_iff_ne_top.mpr fun e => hx.ne (by rw [e, ENNReal.top_rpow_of_pos hq])
  let K (x y : E) := ‖x‖ ^ (-β) * (‖x - y‖ ^ (α - N) * ‖y‖ ^ (-γ) * g y)
  have hK (x : E) : ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ U x := by
    exact lintegral_mono fun y => kernel_dom N α β γ x y (g y)
  have hmeas : AEStronglyMeasurable (fun z : E × E => K z.1 z.2) (μ.prod μ) :=
    (show Measurable (fun z : E × E => ‖z.1‖ ^ (-β)) by fun_prop).aestronglyMeasurable.mul
      ((show Measurable (fun z : E × E =>
        ‖z.1 - z.2‖ ^ (α - N) * ‖z.2‖ ^ (-γ)) by fun_prop).aestronglyMeasurable.mul
        hg.1.comp_snd)
  have hrepr : weighted μ α β γ g = fun x => ∫ y, K x y ∂μ := by
    funext x
    exact (integral_const_mul _ _).symm
  have hle : eLpNorm (fun x => ∫ y, K x y ∂μ) (ENNReal.ofReal q) μ ≤
      eLpNorm U (ENNReal.ofReal q) μ :=
    eLpNorm_mono_enorm fun x => (enorm_integral_le_lintegral_enorm _).trans (hK x)
  rw [hrepr]
  refine ⟨?_, ⟨hmeas.integral_prod_right', hle.trans_lt hfin⟩, hle.trans hnorm⟩
  filter_upwards [hufin, μ.ae_ne 0] with x hx hx'
  have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx') (-β)
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') _).mp
  exact ⟨aestronglyMeasurable_const.mul
    ((show Measurable (fun y => ‖x - y‖ ^ (α - N) * ‖y‖ ^ (-γ)) by
      fun_prop).aestronglyMeasurable.mul hg.1), (hK x).trans_lt hx⟩

/-- The signed integrand is absolutely integrable on the product space. -/
theorem integrable_product {α β γ p r : ℝ} (h : Riesz.Critical N α β γ p r)
    {f g : E → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal r) μ) :
    Integrable (fun z : E × E => f z.1 * (‖z.1‖ ^ (-β) *
      (‖z.1 - z.2‖ ^ (α - N) * ‖z.2‖ ^ (-γ) * g z.2))) (μ.prod μ) := by
  obtain ⟨C, hc, hC⟩ := bilinear μ h
  have hh := hC hf.1.enorm hg.1.enorm
  rw [eLpNorm_enorm, eLpNorm_enorm] at hh
  refine ⟨hf.1.comp_fst.mul ?_, lt_of_le_of_lt ?_ <|
    hh.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc hf.2) hg.2)⟩
  · exact (show Measurable (fun z : E × E => ‖z.1‖ ^ (-β)) by fun_prop).aestronglyMeasurable.mul
      ((show Measurable (fun z : E × E =>
        ‖z.1 - z.2‖ ^ (α - N) * ‖z.2‖ ^ (-γ)) by fun_prop).aestronglyMeasurable.mul
        hg.1.comp_snd)
  · refine lintegral_mono fun z => ?_
    rw [enorm_mul]
    exact mul_le_mul_right (kernel_dom N α β γ z.1 z.2 (g z.2)) _

/-- Fubini exchanges the two real potentials, with both weights transposed. -/
theorem adjoint {α β γ p r : ℝ} (h : Riesz.Critical N α β γ p r)
    {f g : E → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal r) μ) :
    (∫ x, f x * weighted μ α β γ g x ∂μ) = ∫ y, g y * weighted μ α γ β f y ∂μ := by
  let K (x y : E) := f x * (‖x‖ ^ (-β) * (‖x - y‖ ^ (α - N) * ‖y‖ ^ (-γ) * g y))
  have hK : Integrable (Function.uncurry K) (μ.prod μ) := integrable_product h hf hg
  calc
    _ = ∫ x, ∫ y, K x y ∂μ ∂μ := by simp only [K, weighted, integral_const_mul]
    _ = ∫ y, ∫ x, K x y ∂μ ∂μ := integral_integral_swap hK
    _ = ∫ y, ∫ x, g y * (‖y‖ ^ (-γ) * (‖y - x‖ ^ (α - N) * ‖x‖ ^ (-β) * f x)) ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
      dsimp only [K]
      rw [norm_sub_rev x y]
      ring
    _ = _ := by simp only [weighted, integral_const_mul]

/-- The line, stated with real absolute values and Lebesgue measure. -/
theorem line {α β γ p r : ℝ} (h : Riesz.Critical 1 α β γ p r) :
    let S := fun (g : ℝ → ℝ) (x : ℝ) =>
      |x| ^ (-β) * ∫ y, |x - y| ^ (α - 1) * |y| ^ (-γ) * g y
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {g : ℝ → ℝ}, MemLp g (ENNReal.ofReal r) volume →
      (∀ᵐ x, Integrable (fun y => |x - y| ^ (α - 1) * |y| ^ (-γ) * g y)) ∧
      MemLp (S g) (ENNReal.ofReal (1 / (p - 1) + 1)) volume ∧
      eLpNorm (S g) (ENNReal.ofReal (1 / (p - 1) + 1)) volume ≤
        C * eLpNorm g (ENNReal.ofReal r) volume := by
  intro S
  have hd : Riesz.Critical (finrank ℝ ℝ) α β γ p r := by simpa using h
  have he (g : ℝ → ℝ) : weighted volume α β γ g = S g := by
    funext x
    simp [weighted, S, Real.norm_eq_abs]
  simpa only [he, Real.norm_eq_abs, finrank_self, Nat.cast_one] using real volume hd

end HlsLean.SteinWeiss

/-! ## Both directions in the core normalization -/

namespace HlsLean.Global.Exponents
open OddReflection

variable {n : ℕ} (e : Exponents n)

private lemma admissible_dim : Riesz.Critical (finrank ℝ (Space n)) e.α e.β e.γ e.p e.r := by
  simpa only [Space, finrank_euclideanSpace_fin] using e.admissible

private lemma weighted_eq (β γ : ℝ) (g : Space n → ℝ) :
    SteinWeiss.weighted volume e.α β γ g = e.potential β γ g := by
  funext x
  simp only [SteinWeiss.weighted, potential, riesz, neg_sub, Space, finrank_euclideanSpace_fin]

/-- The operator in `pairing` maps L^r to L^(P+1) = L^(p'). -/
theorem steinWeiss :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal e.r) volume →
      (∀ᵐ x, Integrable (fun y => riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.γ) * g y)) ∧
      MemLp (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ∧
      eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
        C * eLpNorm g (ENNReal.ofReal e.r) volume := by
  simpa only [e.weighted_eq, P, riesz, neg_sub, Space,
    finrank_euclideanSpace_fin] using SteinWeiss.real volume e.admissible_dim

/-- The transposed operator maps L^p to L^(Q+1) = L^(r'). -/
theorem steinWeiss_swap :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Space n → ℝ}, MemLp f (ENNReal.ofReal e.p) volume →
      (∀ᵐ x, Integrable (fun y => riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-e.β) * f y)) ∧
      MemLp (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ∧
      eLpNorm (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ≤
        C * eLpNorm f (ENNReal.ofReal e.p) volume := by
  simpa only [e.weighted_eq, Q, riesz, neg_sub, Space,
    finrank_euclideanSpace_fin] using SteinWeiss.real volume e.admissible_dim.swap

/-- Absolute convergence of the outer integral in the core pairing. -/
theorem pairing_integrable {f g : Space n → ℝ} (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    Integrable (fun x => f x * e.potential e.β e.γ g x) := by
  obtain ⟨_, _, hb⟩ := e.steinWeiss
  have hc := SteinWeiss.holder (Riesz.steinWeiss e.admissible).p_gt
  have : (ENNReal.ofReal e.p).HolderConjugate (ENNReal.ofReal (e.P + 1)) :=
    ENNReal.HolderConjugate.of_toReal (by
      simpa only [P, ENNReal.toReal_ofReal hc.pos.le, ENNReal.toReal_ofReal hc.symm.pos.le]
        using hc)
  exact hf.integrable_mul (hb hg).2.1

/-! ## The variational constant -/

/-- Supremum of the absolute pairing over the core unit pairs. -/
def sharp : ℝ≥0∞ := ⨆ z : Pair n, ⨆ _ : e.unitPair z, ‖e.pairing z‖ₑ

/-- A normalized pair never exceeds the sharp constant. -/
theorem unit_le_sharp {z : Pair n} (hz : e.unitPair z) : ‖e.pairing z‖ₑ ≤ e.sharp :=
  le_iSup₂_of_le z hz le_rfl

private lemma unit_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 0 < p) {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hu : ∫ x, |f x| ^ p ∂μ = 1) : eLpNorm f (ENNReal.ofReal p) μ = 1 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, hu, Real.one_rpow, ENNReal.ofReal_one]

private lemma dual_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ}
    (hc : p.HolderConjugate q) {f u : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hu : MemLp u (ENNReal.ofReal q) μ) :
    ‖∫ x, f x * u x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm u (ENNReal.ofReal q) μ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [enorm_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hc.pos).ne'
    ENNReal.ofReal_ne_top, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr hc.symm.pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc.pos.le, ENNReal.toReal_ofReal hc.symm.pos.le]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf.1.enorm hu.1.enorm

private lemma pairing_holder {z : Pair n} (hf : MemLp z.1 (ENNReal.ofReal e.p) volume)
    (hg : MemLp z.2 (ENNReal.ofReal e.r) volume) :
    ‖e.pairing z‖ₑ ≤ eLpNorm z.1 (ENNReal.ofReal e.p) volume *
      eLpNorm (e.potential e.β e.γ z.2) (ENNReal.ofReal (e.P + 1)) volume := by
  obtain ⟨_, _, hb⟩ := e.steinWeiss
  exact dual_bound (SteinWeiss.holder (Riesz.steinWeiss e.admissible).p_gt) hf (hb hg).2.1

/-- Any operator bound is at least the unit-pair supremum. -/
theorem sharp_le_of_bound {C : ℝ≥0∞} (hb : ∀ g, MemLp g (ENNReal.ofReal e.r) volume →
    eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
      C * eLpNorm g (ENNReal.ofReal e.r) volume) : e.sharp ≤ C := by
  have h := Riesz.steinWeiss e.admissible
  refine iSup₂_le fun z hz => ?_
  obtain ⟨hf, hg, hu, hv⟩ := hz
  refine (e.pairing_holder (z := z) hf hg).trans ?_
  rw [unit_norm (zero_lt_one.trans h.p_gt) hf hu, one_mul]
  simpa only [unit_norm (zero_lt_one.trans h.r_gt) hg hv, mul_one] using hb z.2 hg

/-- Finiteness of the extended supremum over signed unit pairs. -/
theorem sharp_lt_top : e.sharp < ⊤ := by
  obtain ⟨_, hC, hb⟩ := e.steinWeiss
  exact (e.sharp_le_of_bound fun _ hg => (hb hg).2.2).trans_lt hC

/-! ## Sharp strong type by a norming functional -/

section Norming

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma normalize {q : ℝ} (hq : 0 < q) {u : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) μ) (h0 : eLpNorm u (ENNReal.ofReal q) μ ≠ 0) :
    ∃ v : X → ℝ, MemLp v (ENNReal.ofReal q) μ ∧ (∫ x, |v x| ^ q ∂μ) = 1 ∧
      u = fun x => (eLpNorm u (ENNReal.ofReal q) μ).toReal * v x := by
  let a := (eLpNorm u (ENNReal.ofReal q) μ).toReal
  have ha : 0 < a := ENNReal.toReal_pos h0 hu.2.ne
  have ha' : a ^ q = ∫ x, |u x| ^ q ∂μ := by
    have hj : 0 ≤ ∫ x, |u x| ^ q ∂μ := integral_nonneg fun _ => by positivity
    dsimp [a]
    rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le]
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.rpow_nonneg hj _),
      Real.rpow_inv_rpow hj hq.ne']
  refine ⟨_, hu.const_mul a⁻¹, ?_, funext fun x => mul_inv_cancel_left₀ ha.ne' (u x) |>.symm⟩
  simp_rw [abs_mul, abs_of_pos (inv_pos.mpr ha), Real.mul_rpow (inv_nonneg.mpr ha.le)
    (abs_nonneg _), integral_const_mul, Real.inv_rpow ha.le, ← ha']
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos ha q).ne'

/-- A unit L^p function attaining the dual norm of a given nonzero real L^q input. -/
theorem norming {p q : ℝ} (hc : p.HolderConjugate q) {u : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) μ) (h0 : eLpNorm u (ENNReal.ofReal q) μ ≠ 0) :
    ∃ f : X → ℝ, MemLp f (ENNReal.ofReal p) μ ∧ (∫ x, |f x| ^ p ∂μ) = 1 ∧
      (∫ x, f x * u x ∂μ) = (eLpNorm u (ENNReal.ofReal q) μ).toReal := by
  obtain ⟨v, hv, hv1, hu'⟩ := normalize hc.symm.pos hu h0
  let f := fun x => v x * |v x| ^ (q - 2)
  have hm : AEStronglyMeasurable f μ :=
    hv.1.mul (by simpa only [Real.norm_eq_abs] using
      (hv.1.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable)
  have hpow (x : X) : |f x| = |v x| ^ (q - 1) := by
    by_cases h : v x = 0
    · simp [f, h, Real.zero_rpow hc.symm.sub_one_ne_zero]
    have hh := abs_pos.mpr h
    dsimp [f]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh _),
      show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hh, Real.rpow_one]
  have hfp (x : X) : |f x| ^ p = |v x| ^ q := by
    rw [hpow, ← Real.rpow_mul (abs_nonneg _), hc.symm.sub_one_mul_conj]
  have hfv (x : X) : f x * v x = |v x| ^ q := by
    have hnn : 0 ≤ f x * v x := by
      dsimp [f]
      rw [mul_right_comm]
      exact mul_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← abs_of_nonneg hnn, abs_mul, hpow, ← Real.rpow_add_one' (abs_nonneg _)
      (by simpa using hc.symm.ne_zero), sub_add_cancel]
  refine ⟨f, ?_, by simpa only [hfp] using hv1, ?_⟩
  · have hp0 := (ENNReal.ofReal_pos.mpr hc.pos).ne'
    apply (memLp_norm_rpow_iff hm hp0 ENNReal.ofReal_ne_top).mp
    rw [div_eq_mul_inv, ENNReal.mul_inv_cancel hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.pos.le]
    simpa only [Real.norm_eq_abs, hfp, ENNReal.toReal_ofReal hc.symm.pos.le]
      using hv.norm_rpow (ENNReal.ofReal_pos.mpr hc.symm.pos).ne' ENNReal.ofReal_ne_top
  · let a := (eLpNorm u (ENNReal.ofReal q) μ).toReal
    calc
      _ = ∫ x, a * |v x| ^ q ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [congrFun hu' x, mul_left_comm, hfv]
      _ = _ := by rw [integral_const_mul, hv1, mul_one]

-- Normalize only the input. On its image the unit norming functional
-- turns a unit-pair estimate into the full operator bound.
private lemma norm_bound {p q r : ℝ} (hc : p.HolderConjugate q) (hr : 0 < r)
    {S : (X → ℝ) → X → ℝ} {C D : ℝ≥0∞}
    (hS : ∀ {g}, MemLp g (ENNReal.ofReal r) μ →
      MemLp (S g) (ENNReal.ofReal q) μ ∧
      eLpNorm (S g) (ENNReal.ofReal q) μ ≤ D * eLpNorm g (ENNReal.ofReal r) μ)
    (hscale : ∀ (a : ℝ) g, S (fun x => a * g x) = fun x => a * S g x)
    (htest : ∀ f g, MemLp f (ENNReal.ofReal p) μ → MemLp g (ENNReal.ofReal r) μ →
      (∫ x, |f x| ^ p ∂μ) = 1 → (∫ x, |g x| ^ r ∂μ) = 1 →
      ‖∫ x, f x * S g x ∂μ‖ₑ ≤ C)
    {g : X → ℝ} (hg : MemLp g (ENNReal.ofReal r) μ) :
    eLpNorm (S g) (ENNReal.ofReal q) μ ≤ C * eLpNorm g (ENNReal.ofReal r) μ := by
  by_cases hz : eLpNorm g (ENNReal.ofReal r) μ = 0
  · exact (hS hg).2.trans (by simp [hz])
  obtain ⟨v, hv, hv1, hgv⟩ := normalize hr hg hz
  have hle : eLpNorm (S v) (ENNReal.ofReal q) μ ≤ C := by
    rcases eq_or_ne (eLpNorm (S v) (ENNReal.ofReal q) μ) 0 with h | h
    · exact h.le.trans bot_le
    have hu := (hS hv).1
    obtain ⟨f, hf, hf1, he⟩ := norming hc hu h
    have ht := htest f v hf hv hf1 hv1
    rwa [he, Real.enorm_toReal hu.2.ne] at ht
  let a := (eLpNorm g (ENNReal.ofReal r) μ).toReal
  have hsg : S g = a • S v := (congrArg S hgv).trans (hscale a v)
  rw [hsg]
  refine (eLpNorm_const_smul_le ..).trans ?_
  rw [show ‖a‖ₑ = eLpNorm g (ENNReal.ofReal r) μ from Real.enorm_toReal hg.2.ne, mul_comm]
  exact mul_le_mul_left hle _

end Norming

private lemma scale_potential (β γ a : ℝ) (g : Space n → ℝ) :
    e.potential β γ (fun x => a * g x) = fun x => a * e.potential β γ g x := by
  funext x
  simp only [potential]
  simp_rw [mul_left_comm _ a (g _), integral_const_mul, mul_left_comm _ a]

/-- The actual unit-pair supremum controls the operator with no loss. -/
theorem steinWeiss_sharp {g : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
      e.sharp * eLpNorm g (ENNReal.ofReal e.r) volume := by
  obtain ⟨D, _, hb⟩ := e.steinWeiss
  have h := Riesz.steinWeiss e.admissible
  exact norm_bound (μ := volume) (D := D) (SteinWeiss.holder h.p_gt) (zero_lt_one.trans h.r_gt)
    (fun hv => (hb hv).2) (e.scale_potential e.β e.γ)
    (fun f v hf hv hf1 hv1 => e.unit_le_sharp (z := (f, v)) ⟨hf, hv, hf1, hv1⟩) hg

/-- Characterization of the sharp constant as the least operator bound. -/
theorem sharp_isLeast :
    IsLeast {C : ℝ≥0∞ | ∀ g, MemLp g (ENNReal.ofReal e.r) volume →
      eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
        C * eLpNorm g (ENNReal.ofReal e.r) volume} e.sharp :=
  ⟨fun _ hg => e.steinWeiss_sharp hg, fun _ hC => e.sharp_le_of_bound hC⟩

/-- Sharp bilinear inequality for arbitrary signed inputs, including zero norms. -/
theorem pairing_le {f g : Space n → ℝ} (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    ‖e.pairing (f, g)‖ₑ ≤ e.sharp * eLpNorm f (ENNReal.ofReal e.p) volume *
      eLpNorm g (ENNReal.ofReal e.r) volume := by
  refine (e.pairing_holder (z := (f, g)) hf hg).trans ?_
  rw [mul_assoc, mul_left_comm e.sharp]
  exact mul_le_mul_right (e.steinWeiss_sharp hg) _

/-- A nonzero nonnegative input has strictly positive potential almost everywhere. -/
theorem potential_pos {g : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal e.r) volume)
    (hn : 0 ≤ᵐ[volume] g) (hs : 0 < volume (Function.support g)) :
    ∀ᵐ x, 0 < e.potential e.β e.γ g x := by
  have : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos (by
    exact_mod_cast e.admissible_dim.order.trans e.admissible_dim.subdim)
  obtain ⟨_, _, hb⟩ := e.steinWeiss
  filter_upwards [(hb hg).1, volume.ae_ne 0] with x hi hx
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _) ?_
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr (hs.trans_le (measure_mono_ae ?_))
  · filter_upwards [hn] with y hy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hy
  · filter_upwards [volume.ae_ne 0, volume.ae_ne x] with y hy hyx
    intro h
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) _).ne'
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).ne') h

/-- Positivity uses a single ball indicator and does not require attainment. -/
theorem sharp_pos : 0 < e.sharp := by
  let B := ball (0 : Space n) 1
  let g := B.indicator (fun _ => (1 : ℝ))
  have hg : MemLp g (ENNReal.ofReal e.r) volume :=
    memLp_indicator_const _ measurableSet_ball 1 (Or.inr measure_ball_lt_top.ne)
  have hn : 0 ≤ᵐ[volume] g := ae_of_all _ fun x => by
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hs : 0 < volume (Function.support g) := by
    refine lt_of_lt_of_le (measure_ball_pos volume (0 : Space n) one_pos) (measure_mono ?_)
    intro x hx
    change g x ≠ 0
    rw [show g x = 1 from indicator_of_mem (show x ∈ B from hx) _]
    exact one_ne_zero
  have hp : 0 < e.P := (Riesz.steinWeiss e.admissible).P_pos
  obtain ⟨_, _, hb⟩ := e.steinWeiss
  have ht : 0 < eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume := by
    rw [pos_iff_ne_zero, ne_eq, eLpNorm_eq_zero_iff (hb hg).2.1.1
      (ENNReal.ofReal_pos.mpr (show 0 < e.P + 1 by positivity)).ne']
    intro hz
    obtain ⟨x, hx, he⟩ := ((e.potential_pos hg hn hs).and hz).exists
    exact hx.ne' he
  exact pos_of_mul_pos_left (ht.trans_le (e.steinWeiss_sharp hg)) bot_le

/-- Finite, strictly positive sharp norm on the entire strict admissible domain. -/
theorem sharp_bounds : 0 < e.sharp ∧ e.sharp < ⊤ := ⟨e.sharp_pos, e.sharp_lt_top⟩

/-- The same sharp constant controls the L^p to L^(r') direction. -/
theorem steinWeiss_sharp_swap {f : Space n → ℝ} (hf : MemLp f (ENNReal.ofReal e.p) volume) :
    eLpNorm (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ≤
      e.sharp * eLpNorm f (ENNReal.ofReal e.p) volume := by
  obtain ⟨D, _, hb⟩ := e.steinWeiss_swap
  have h := Riesz.steinWeiss e.admissible
  refine norm_bound (μ := volume) (D := D) (SteinWeiss.holder h.r_gt) (zero_lt_one.trans h.p_gt)
    (fun hv => (hb hv).2) (e.scale_potential e.γ e.β) ?_ hf
  intro g v hg hv hg1 hv1
  have ht := SteinWeiss.adjoint e.admissible_dim hv hg
  rw [e.weighted_eq, e.weighted_eq] at ht
  rw [← ht]
  exact e.unit_le_sharp (z := (v, g)) ⟨hv, hg, hv1, hg1⟩

/-- The adjoint has the very same least operator bound. -/
theorem sharp_isLeast_swap :
    IsLeast {C : ℝ≥0∞ | ∀ f, MemLp f (ENNReal.ofReal e.p) volume →
      eLpNorm (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ≤
        C * eLpNorm f (ENNReal.ofReal e.p) volume} e.sharp := by
  refine ⟨fun _ hf => e.steinWeiss_sharp_swap hf, ?_⟩
  intro C hC
  obtain ⟨_, _, hb⟩ := e.steinWeiss_swap
  have h := Riesz.steinWeiss e.admissible
  refine iSup₂_le fun z hz => ?_
  obtain ⟨hf, hg, hu, hv⟩ := hz
  have ht := SteinWeiss.adjoint e.admissible_dim hf hg
  rw [e.weighted_eq, e.weighted_eq] at ht
  rw [pairing, ht]
  refine (dual_bound (SteinWeiss.holder h.r_gt) hg (hb hf).2.1).trans ?_
  rw [unit_norm (zero_lt_one.trans h.r_gt) hg hv, one_mul]
  simpa only [unit_norm (zero_lt_one.trans h.p_gt) hf hu, mul_one, Q] using hC z.1 hf

/-- Identification with the real supremum in the paper. -/
theorem sharp_toReal :
    e.sharp.toReal = sSup {a : ℝ | ∃ z : Pair n, e.unitPair z ∧ a = |e.pairing z|} := by
  let A := {a : ℝ≥0∞ | ∃ z : Pair n, e.unitPair z ∧ a = ‖e.pairing z‖ₑ}
  have he : e.sharp = sSup A := by
    refine le_antisymm (iSup₂_le fun z hz => le_sSup ⟨z, hz, rfl⟩) (sSup_le ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact e.unit_le_sharp hz
  have hfin : ∀ a ∈ A, a ≠ ⊤ := by
    rintro _ ⟨z, _, rfl⟩
    exact enorm_ne_top
  rw [he, ENNReal.toReal_sSup A hfin]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [Real.norm_eq_abs]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by simp [Real.norm_eq_abs]⟩

end HlsLean.Global.Exponents

end

/-! ## Admissible test cases

Check the parameter conventions on the line with unequal exponents, on one
zero-weight face, and at an unweighted HLS point.
-/

section
open HlsLean.Global

example : ∃ e : Exponents 1, 0 < e.β ∧ 0 < e.γ ∧ e.p ≠ e.r ∧ 0 < e.sharp ∧ e.sharp < ⊤ := by
  let e : Exponents 1 := ⟨1/2, 1/8, 5/24, 3/2, 2, by constructor <;> norm_num⟩
  exact ⟨e, by norm_num [e], by norm_num [e], by norm_num [e], e.sharp_bounds⟩

example : ∃ e : Exponents 2, 0 < e.β ∧ e.γ = 0 ∧ 0 < e.sharp ∧ e.sharp < ⊤ := by
  let e : Exponents 2 := ⟨1, 1/3, 0, 3/2, 3/2, by constructor <;> norm_num⟩
  exact ⟨e, by norm_num [e], rfl, e.sharp_bounds⟩

example : ∃ e : Exponents 3, e.β = 0 ∧ e.γ = 0 ∧ 0 < e.sharp ∧ e.sharp < ⊤ := by
  let e : Exponents 3 := ⟨1, 0, 0, 3/2, 3/2, by constructor <;> norm_num⟩
  exact ⟨e, rfl, rfl, e.sharp_bounds⟩

end

/-! ## Axiom audit -/

-- Maximal, Hedberg, signed HLS and the choice of the interior exponent.
#print axioms PDEResLib.mul_measure_lt_maximalFunction_le
#print axioms PDEResLib.lintegral_maximalFunction_rpow_le
#print axioms PDEResLib.rieszPotential_le_mul_maximalFunction_rpow
#print axioms HLSScout.hlsReal
#print axioms HLSScout.hlsPotential
#print axioms HLSScout.exists_tailExponent

-- All public definitions and theorems of this module.
#print axioms HlsLean.SteinWeiss.kernel
#print axioms HlsLean.SteinWeiss.form
#print axioms HlsLean.SteinWeiss.weighted
#print axioms HlsLean.Global.Exponents.sharp
#print axioms HlsLean.Riesz.Critical.swap
#print axioms HlsLean.SteinWeiss.holder
#print axioms HlsLean.SteinWeiss.bilinear
#print axioms HlsLean.SteinWeiss.norm_le_of_testing
#print axioms HlsLean.SteinWeiss.strong
#print axioms HlsLean.SteinWeiss.real
#print axioms HlsLean.SteinWeiss.integrable_product
#print axioms HlsLean.SteinWeiss.adjoint
#print axioms HlsLean.SteinWeiss.line
#print axioms HlsLean.Global.Exponents.steinWeiss
#print axioms HlsLean.Global.Exponents.steinWeiss_swap
#print axioms HlsLean.Global.Exponents.pairing_integrable
#print axioms HlsLean.Global.Exponents.unit_le_sharp
#print axioms HlsLean.Global.Exponents.sharp_le_of_bound
#print axioms HlsLean.Global.Exponents.sharp_lt_top
#print axioms HlsLean.Global.Exponents.norming
#print axioms HlsLean.Global.Exponents.steinWeiss_sharp
#print axioms HlsLean.Global.Exponents.sharp_isLeast
#print axioms HlsLean.Global.Exponents.pairing_le
#print axioms HlsLean.Global.Exponents.potential_pos
#print axioms HlsLean.Global.Exponents.sharp_pos
#print axioms HlsLean.Global.Exponents.sharp_bounds
#print axioms HlsLean.Global.Exponents.steinWeiss_sharp_swap
#print axioms HlsLean.Global.Exponents.sharp_isLeast_swap
#print axioms HlsLean.Global.Exponents.sharp_toReal
