import HlsLean.GlobalUniqueness
import HlsLean.Foundations.OperatorCompactness
import HlsLean.RieszSubharmonic
import Scout4.Scout4Bridges
import Scout4.Scout4
import Scout4.Scout4Fractional
import Scout1.Track1Ready
import Scout3.RealKernel
import Scout3.MinMax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Critical HLS, §5. The left endpoint

* `cut_of_integral` derives the modal formula and the positive cut with γ.
* `edge_mass` uses the error relative to the negative half-line. The pairing
  is justified without a first moment.
* `series_projection_limit` constructs the finite and limiting operators.
  `radial_tail` and `prefix_antitone` give normalization and the sign for
  the infinite marginal. `uniform_gap` uses physical subsequence extraction
  and chart identities as recorded in `EdgeLimit`.
* `valley_of_integral` derives (5.9) and the dichotomy from the shell
  equations and radial monotonicity. `prediction_of_bins` and
  `prediction_energy` give the energy comparison from the bin and truncation data.
* `fractional_lane_emden` proves the distributional equivalence for the
  real fractional Laplacian. Summing smooth frequency annuli and mollifying
  the inverse image supplies the full test calculus, including at high orders.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace HlsLean.LeftEdge

/-! ## Exponential histories and the integrated two-rectangle identity -/

def past (c : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  exp (-c*t) * ∫ x in Iio t, exp (c*x) * F x

def future (c : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  exp (c*t) * ∫ x in Ioi t, exp (-c*x) * F x

private theorem prefix_deriv {F : ℝ → ℝ} (hm : Measurable F)
    (hi : ∀ x, IntegrableOn F (Iio x)) (t : ℝ) (hc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ y in Iio x, F y) (F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := F) (a := t) (μ := volume))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  refine (h.add_const (∫ y in Iio t, F y)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_Iio_sub_Iio' (hi x) (hi t), sub_add_cancel]

private theorem suffix_deriv {F : ℝ → ℝ} (hm : Measurable F)
    (hi : ∀ x, IntegrableOn F (Ioi x)) (t : ℝ) (hc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ y in Ioi x, F y) (-F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := F) (a := t) (μ := volume))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  refine (h.const_sub (∫ y in Ioi t, F y)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi t) (hi x), sub_sub_cancel]

section Histories
variable {c : ℝ} {F : ℝ → ℝ}

private theorem past_int (hc : 0 < c) (hi : Integrable F) (t : ℝ) :
    IntegrableOn (fun x => exp (c*x) * F x) (Iio t) := by
  refine hi.integrableOn.bdd_mul (c := exp (c*t)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le)

private theorem future_int (hc : 0 < c) (hi : Integrable F) (t : ℝ) :
    IntegrableOn (fun x => exp (-c*x) * F x) (Ioi t) := by
  refine hi.integrableOn.bdd_mul (c := exp (-c*t)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hx) (neg_nonpos.mpr hc.le))

theorem past_deriv (hc : 0 < c) (hi : Integrable F) (hf : Continuous F) (t : ℝ) :
    HasDerivAt (past c F) (F t - c * past c F t) t := by
  have e := ((hasDerivAt_id' t).const_mul (-c)).exp
  refine (e.fun_mul (prefix_deriv (by fun_prop) (past_int hc hi) t (by fun_prop))).congr_deriv ?_
  simp only [past, neg_mul, Real.exp_neg]
  field_simp
  ring

theorem future_deriv (hc : 0 < c) (hi : Integrable F) (hf : Continuous F) (t : ℝ) :
    HasDerivAt (future c F) (c * future c F t - F t) t := by
  have e := ((hasDerivAt_id' t).const_mul c).exp
  refine (e.fun_mul (suffix_deriv (by fun_prop) (future_int hc hi) t (by fun_prop))).congr_deriv ?_
  simp only [future, neg_mul, Real.exp_neg]
  field_simp
  ring

private theorem past_nonneg (hf : ∀ t, 0 ≤ F t) (c t : ℝ) : 0 ≤ past c F t :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun x => mul_nonneg (exp_pos _).le (hf x))

private theorem future_nonneg (hf : ∀ t, 0 ≤ F t) (c t : ℝ) : 0 ≤ future c F t :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun x => mul_nonneg (exp_pos _).le (hf x))

private theorem past_le (hc : 0 < c) (hi : Integrable F) (hf : ∀ t, 0 ≤ F t) (t : ℝ) :
    past c F t ≤ ∫ x in Iio t, F x := by
  rw [past, ← integral_const_mul]
  refine integral_mono_ae ((past_int hc hi t).const_mul _) hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_left (hf x)
    (Real.exp_le_one_iff.mpr (by linarith [mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le]))

private theorem past_zero (hc : 0 < c) (hi : Integrable F) (hf : ∀ t, 0 ≤ F t) :
    Tendsto (past c F) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_integral_Iio_zero (f := F) (μ := volume) tendsto_id)
    (past_nonneg hf c) (past_le hc hi hf)

private theorem future_bound (hc : 0 < c) (hi : Integrable F) (hf : ∀ t, 0 ≤ F t) (t : ℝ) :
    future c F t ≤ ∫ x, F x := by
  refine le_trans ?_ (setIntegral_le_integral hi (ae_of_all _ hf) (s := Ioi t))
  rw [future, ← integral_const_mul]
  refine integral_mono_ae ((future_int hc hi t).const_mul _) hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_of_le_one_left (hf x)
    (Real.exp_le_one_iff.mpr (by linarith [mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le]))

end Histories

/-- The past rate is A and the future rate is B. For the other marginal swap them. -/
def mode (A B : ℝ) (F : ℝ → ℝ) (t : ℝ) := past A F t + future B F t

/-- Regularity of a cylindrical source. No derivative of a kernel series occurs. -/
structure Source (F : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ F x
  integ : Integrable F
  diff : Differentiable ℝ F
  variation : Integrable (deriv F)
  left : Tendsto F atBot (𝓝 0)

section Modes
variable {F H : ℝ → ℝ} {A B : ℝ}

private theorem Source.mode_d (h : Source F) (ha : 0 < A) (hb : 0 < B) (t : ℝ) :
    HasDerivAt (mode A B F) (B * future B F t - A * past A F t) t := by
  refine ((past_deriv ha h.integ h.diff.continuous t).add
    (future_deriv hb h.integ h.diff.continuous t)).congr_deriv ?_
  ring

private theorem Source.mode_nn (h : Source F) (A B t : ℝ) : 0 ≤ mode A B F t :=
  add_nonneg (past_nonneg h.nonneg _ _) (future_nonneg h.nonneg _ _)

private theorem Source.mode_bound (h : Source F) (ha : 0 < A) (hb : 0 < B) (t : ℝ) :
    ‖mode A B F t‖ ≤ (∫ x, F x) + ∫ x, F x := by
  rw [norm_of_nonneg (h.mode_nn _ _ _)]
  exact add_le_add ((past_le ha h.integ h.nonneg t).trans
    (setIntegral_le_integral h.integ (ae_of_all _ h.nonneg))) (future_bound hb h.integ h.nonneg t)

private theorem Source.pair_int (h : Source F) (g : Source H) (ha : 0 < A) (hb : 0 < B) :
    Integrable (fun x => deriv F x * mode A B H x) :=
  h.variation.mul_bdd (Continuous.aestronglyMeasurable
    (continuous_iff_continuousAt.mpr fun t => (g.mode_d ha hb t).continuousAt))
    (ae_of_all _ (g.mode_bound ha hb))

private theorem Source.pair_zero (h : Source F) (g : Source H) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun x => F x * mode A B H x) atBot (𝓝 0) :=
  h.left.zero_mul_isBoundedUnder_le ⟨_, eventually_map.mpr (Eventually.of_forall (g.mode_bound ha hb))⟩

private theorem Source.rect_zero (h : Source F) (g : Source H) (ha : 0 < A) :
    Tendsto (fun x => past A F x * future A H x) atBot (𝓝 0) := by
  refine (past_zero ha h.integ h.nonneg).zero_mul_isBoundedUnder_le
    ⟨∫ x, H x, eventually_map.mpr (Eventually.of_forall fun x => ?_)⟩
  change ‖future A H x‖ ≤ _
  rw [norm_of_nonneg (future_nonneg g.nonneg _ _)]
  exact future_bound ha g.integ g.nonneg x

/-- Transfer both derivatives in a mode before summing. -/
theorem mode_identity (h : Source F) (g : Source H) (ha : 0 < A) (hb : 0 < B) (t : ℝ) :
    A * (past A F t * future A H t) + B * (past B H t * future B F t) =
      (F t * mode B A H t - ∫ x in Iic t, deriv F x * mode B A H x) +
      (H t * mode A B F t - ∫ x in Iic t, deriv H x * mode A B F x) := by
  let J := fun x => F x * mode B A H x + H x * mode A B F x -
    (A * (past A F x * future A H x) + B * (future B F x * past B H x))
  have jd (x : ℝ) : HasDerivAt J
      (deriv F x * mode B A H x + deriv H x * mode A B F x) x := by
    have d := Scout4.Edge.cutMode_deriv (past_deriv ha h.integ h.diff.continuous x)
      (future_deriv ha g.integ g.diff.continuous x) (future_deriv hb h.integ h.diff.continuous x)
      (past_deriv hb g.integ g.diff.continuous x)
    refine ((((h.diff x).hasDerivAt.fun_mul (g.mode_d hb ha x)).add
      ((g.diff x).hasDerivAt.fun_mul (h.mode_d ha hb x))).sub d).congr_deriv ?_
    ring
  have lim : Tendsto J atBot (𝓝 0) := by
    have z := (((h.pair_zero g hb ha).add (g.pair_zero h ha hb)).sub
      (((h.rect_zero g ha).const_mul A).add ((g.rect_zero h hb).const_mul B)))
    simp only [mul_zero, add_zero, sub_zero] at z
    exact z.congr (fun x => by dsimp [J]; rw [mul_comm (past B H x)])
  have i := (h.pair_int g hb ha).integrableOn (s := Iic t)
  have k := (g.pair_int h ha hb).integrableOn (s := Iic t)
  have e := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => jd x) (i.add k) lim
  rw [integral_add i k] at e
  dsimp [J] at e
  rw [mul_comm (past B H t)]
  linarith only [e]

end Modes

section Flux
variable {a b P Q γ ω α : ℝ} {n : ℕ} {F H u v : ℝ → ℝ}

/-- Cylindrical equation expressed as a positive series of exponential histories.
The left equation uses rates (b,a) and coefficient γω, the right uses (a,b) and ω. -/
def Modes (n : ℕ) (α a b d : ℝ) (H u : ℝ → ℝ) : Prop :=
  ∀ t, HasSum (fun j : ℕ => d * Riesz.a_j n α j * mode (a+2*j) (b+2*j) H t) (u t)

private theorem transfer {d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (h : Source F) (g : Source H)
    (he : Modes n α a b d H u) (hi : Integrable (fun x => deriv F x * u x)) (t : ℝ) :
    HasSum (fun j : ℕ => d * Riesz.a_j n α j *
      (F t * mode (a+2*j) (b+2*j) H t -
        ∫ x in Iic t, deriv F x * mode (a+2*j) (b+2*j) H x))
      (F t * u t - ∫ x in Iic t, deriv F x * u x) := by
  let W (j : ℕ) (x : ℝ) := d * Riesz.a_j n α j * mode (a+2*j) (b+2*j) H x
  have hw (j : ℕ) (x : ℝ) : 0 ≤ W j x :=
    mul_nonneg (mul_pos hd (Riesz.a_pos hp ho j)).le (g.mode_nn _ _ _)
  have hwc (j : ℕ) : Continuous (W j) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (g.mode_d (by positivity : 0 < a+2*j) (by positivity : 0 < b+2*j) x).continuousAt)
  have hs : HasSum (fun j => ∫ x in Iic t, deriv F x * W j x)
      (∫ x in Iic t, deriv F x * u x) := by
    refine hasSum_integral_of_dominated_convergence (F := fun j x => deriv F x * W j x)
      (fun j x => ‖deriv F x‖ * W j x)
      (fun j => h.variation.integrableOn.aestronglyMeasurable.mul
        (hwc j).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro j
      exact ae_of_all _ fun x => by rw [norm_mul, Real.norm_of_nonneg (hw j x)]
    · exact ae_of_all _ fun x => ((he x).mul_left ‖deriv F x‖).summable
    · refine hi.norm.integrableOn.congr (ae_of_all _ fun x => ?_)
      have hu : 0 ≤ u x := (he x).nonneg (fun j => hw j x)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg hu]
      exact ((he x).mul_left ‖deriv F x‖).tsum_eq.symm
    · exact ae_of_all _ fun x => (he x).mul_left _
  refine (((he t).mul_left (F t)).sub hs).congr_fun fun j => ?_
  dsimp [W]
  rw [mul_sub, ← integral_const_mul]
  congr 1
  · ring
  · exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem power_transfer (h : Source (fun x => u x ^ P))
    (hu : ∀ t, 0 < u t) (hd : Differentiable ℝ u) (hz : Tendsto u atBot (𝓝 0))
    (hi : Integrable (fun x => deriv (fun y => u y ^ P) x * u x))
    (hp : 0 < P) (hn : 0 < (n : ℝ)) (he : a*(P+1) = n) (t : ℝ) :
    u t ^ P * u t - (∫ x in Iic t, deriv (fun y => u y ^ P) x * u x) =
      a * u t ^ (P+1) / n := by
  let R := fun x => (P/(P+1)) * u x ^ (P+1)
  have d (x : ℝ) : HasDerivAt R (deriv (fun y => u y ^ P) x * u x) x := by
    rw [((hd x).hasDerivAt.rpow_const (p := P) (Or.inl (hu x).ne')).deriv]
    refine (((hd x).hasDerivAt.rpow_const (p := P+1) (Or.inl (hu x).ne')).const_mul
      (P/(P+1))).congr_deriv ?_
    rw [add_sub_cancel_right, Real.rpow_sub_one (hu x).ne']
    have hx := hu x
    field_simp
  have lim : Tendsto R atBot (𝓝 0) := by
    have z := (h.left.mul hz).const_mul (P/(P+1))
    simp only [mul_zero] at z
    exact z.congr (fun x => by simp only [R, Real.rpow_add_one (hu x).ne'])
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => d x) hi.integrableOn lim]
  have h₁ : a = n / (P+1 : ℝ) := (eq_div_iff (by positivity)).mpr he
  dsimp [R]
  rw [Real.rpow_add_one (hu t).ne', h₁]
  field_simp
  ring

/-- Data on the regular representatives, separated from the mode equation. -/
structure Profile (P : ℝ) (u : ℝ → ℝ) : Prop where
  exponent : 0 < P
  pos : ∀ t, 0 < u t
  diff : Differentiable ℝ u
  left : Tendsto u atBot (𝓝 0)
  bound : ∃ C, ∀ x, ‖u x‖ ≤ C
  source : Source (fun x => u x ^ P)

private theorem Profile.int (h : Profile P u) :
    Integrable (fun x => deriv (fun y => u y ^ P) x * u x) := by
  obtain ⟨C,hC⟩ := h.bound
  exact h.source.variation.mul_bdd h.diff.continuous.aestronglyMeasurable (ae_of_all _ hC)

private theorem rect (A : ℝ) (F H : ℝ → ℝ) (t : ℝ) :
    past A F t * future A H t =
      (∫ s in Iio t, exp (A*s) * F s) * (∫ y in Ioi t, exp (-A*y) * H y) := by
  rw [past, future, mul_mul_mul_comm, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- Exact flux of all modes. Positivity provides a summable majorant after
integration by parts. The two independent critical relations fix both coefficients. -/
theorem flux_limit (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hω : 0 < ω)
    (hu : Profile P u) (hv : Profile Q v) (hP : a*(P+1) = n) (hQ : b*(Q+1) = n)
    (leftEq : Modes n α b a (γ*ω) (fun x => v x ^ Q) u)
    (rightEq : Modes n α a b ω (fun x => u x ^ P) v) (t : ℝ) :
    let I := fun j : ℕ => (∫ s in Iio t, exp ((a+2*j)*s) * u s ^ P) *
      (∫ y in Ioi t, exp (-(a+2*j)*y) * v y ^ Q)
    let J := fun j : ℕ => (∫ s in Ioi t, exp (-(b+2*j)*s) * u s ^ P) *
      (∫ y in Iio t, exp ((b+2*j)*y) * v y ^ Q)
    Tendsto (fun N => γ * ω * ∑ j ∈ Finset.range (N+1),
      Secant.crossings a b (Riesz.a_j n α) I J j) atTop
        (𝓝 ((a * u t ^ (P+1) + γ * b * v t ^ (Q+1)) / n)) := by
  intro I J
  have hn := hp.trans (lt_min_iff.mp ho).2
  have hl := transfer hb ha (mul_pos hγ hω) hp ho hu.source hv.source leftEq hu.int t
  have hr := transfer ha hb hω hp ho hv.source hu.source rightEq hv.int t
  rw [power_transfer hu.source hu.pos hu.diff hu.left hu.int hu.exponent hn hP] at hl
  rw [power_transfer hv.source hv.pos hv.diff hv.left hv.int hv.exponent hn hQ] at hr
  have hs : HasSum (fun j => γ * ω * Secant.crossings a b (Riesz.a_j n α) I J j)
      ((a * u t ^ (P+1) + γ * b * v t ^ (Q+1)) / n) := by
    rw [add_div, mul_assoc γ b, mul_div_assoc γ]
    refine (hl.add (hr.mul_left γ)).congr_fun fun j => ?_
    let A := a + 2*(j:ℝ)
    let B := b + 2*(j:ℝ)
    have hi : I j = past A (fun x => u x ^ P) t * future A (fun x => v x ^ Q) t :=
      (rect _ _ _ _).symm
    have hj : J j = past B (fun x => v x ^ Q) t * future B (fun x => u x ^ P) t :=
      (mul_comm _ _).trans (rect _ _ _ _).symm
    have h := mode_identity hu.source hv.source (show 0 < A by unfold A; positivity)
      (show 0 < B by unfold B; positivity) t
    unfold Secant.crossings
    rw [hi, hj]
    dsimp [A, B] at *
    rw [h]
    ring
  simpa only [Function.comp_def, ← Finset.mul_sum] using
    hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Lemma 5.1 with γ on the forward rectangle and on the second energy. -/
theorem repaired_cut (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hω : 0 < ω)
    (hu : Profile P u) (hv : Profile Q v) (hP : a*(P+1) = n) (hQ : b*(Q+1) = n)
    (leftEq : Modes n α b a (γ*ω) (fun x => v x ^ Q) u)
    (rightEq : Modes n α a b ω (fun x => u x ^ P) v) (t : ℝ) :
    γ * ω * a * (∫ s in Iio t, exp (a*s) * u s ^ P) *
      (∫ y in Ioi t, exp (-a*y) * v y ^ Q) ≤
      (a * u t ^ (P+1) + γ * b * v t ^ (Q+1)) / n :=
  Global.cylindrical_cut hp ho ha hb hγ hω hu.pos hv.pos P Q t
    (flux_limit hp ho ha hb hγ hω hu hv hP hQ leftEq rightEq t)

end Flux

section Cylindrical
variable {n : ℕ} {α a b d P Q γ ω : ℝ} {F u v : ℝ → ℝ}

/-- The spherical series in the radial lag convention of Track 05. -/
def seriesLag (n : ℕ) (α a b : ℝ) :=
  Compactness.cylG0 (fun z => Riesz.omegaSer n α (exp (-z)) 1) b a

private def historyTerm (a b t : ℝ) (F : ℝ → ℝ) (s : ℝ) :=
  exp (-a*t) * (Iio t).indicator (fun y => exp (a*y) * F y) s +
  exp (b*t) * (Ioi t).indicator (fun y => exp (-b*y) * F y) s

private theorem future_int_nonneg (hb : 0 ≤ b) (h : Integrable F) (t : ℝ) :
    IntegrableOn (fun x => exp (-b*x) * F x) (Ioi t) := by
  rcases hb.eq_or_lt with e | p
  · subst b
    simpa using (h.integrableOn (s := Ioi t))
  exact future_int p h t

private theorem history_int (ha : 0 < a) (hb : 0 ≤ b) (h : Integrable F) (t : ℝ) :
    Integrable (historyTerm a b t F) ∧ (∫ s, historyTerm a b t F s) = mode a b F t := by
  have hp := ((past_int ha h t).integrable_indicator measurableSet_Iio).const_mul (exp (-a*t))
  have hf := ((future_int_nonneg hb h t).integrable_indicator measurableSet_Ioi).const_mul (exp (b*t))
  refine ⟨hp.add hf, ?_⟩
  unfold historyTerm
  rw [integral_add hp hf, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
  rfl

private theorem series_at (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (a b d t s : ℝ) (F : ℝ → ℝ) (hne : s ≠ t) :
    HasSum (fun j : ℕ => d * Riesz.a_j n α j *
      historyTerm (a+2*j) (b+2*j) t F s)
      (d * (seriesLag n α a b (t-s) * F s)) := by
  have hts := sub_ne_zero.mpr hne.symm
  have hm : exp (-|t-s|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hts))⟩
  unfold seriesLag Compactness.cylG0 Riesz.omegaSer
  simp only [ite_eq_right hts,Real.one_rpow,one_mul]
  refine (((((Riesz.series_summable hp ho.le hm).hasSum).mul_left _).mul_right _).mul_left
    d).congr_fun fun j => ?_
  simp only [Riesz.term,div_one, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat,
    historyTerm, indicator_apply, mem_Iio, mem_Ioi]
  have shuffle (e f g h : ℝ) (hx : e + f = g + h) :
      d * (exp e * (Riesz.a_j n α j * exp f) * F s) =
        d * Riesz.a_j n α j * (exp g * (exp h * F s)) := by
    have he : exp e * exp f = exp g * exp h := by rw [← exp_add, ← exp_add, hx]
    linear_combination d * Riesz.a_j n α j * F s * he
  rcases lt_or_gt_of_ne hne with h | h
  · have e := sub_pos.mpr h
    rw [ite_eq_left h,ite_eq_right h.not_gt, mul_zero,add_zero, abs_of_pos e,
      max_eq_left e.le, max_eq_right (neg_nonpos.mpr e.le)]
    symm
    apply shuffle
    ring
  · have e := sub_neg.mpr h
    rw [ite_eq_right h.not_gt,ite_eq_left h, mul_zero,zero_add, abs_of_neg e,
      max_eq_right e.le, max_eq_left (neg_nonneg.mpr e.le)]
    symm
    apply shuffle
    ring

private theorem mode_sum (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) (hiF : Integrable F) (hnF : ∀ s, 0 ≤ F s)
    (t : ℝ) (hi : Integrable (fun s => seriesLag n α a b (t-s) * F s)) :
    HasSum (fun j : ℕ => d * Riesz.a_j n α j * mode (a+2*j) (b+2*j) F t)
      (d * ∫ s, seriesLag n α a b (t-s) * F s) := by
  let G (s : ℝ) := seriesLag n α a b (t-s) * F s
  let W (j : ℕ) (s : ℝ) :=
    d * Riesz.a_j n α j * historyTerm (a+2*j) (b+2*j) t F s
  have i (j : ℕ) : Integrable (W j) :=
    (history_int (by positivity : 0 < a+2*j) (by positivity : 0 ≤ b+2*j) hiF t).1.const_mul _
  have hw (j : ℕ) (s) : 0 ≤ W j s := by
    have hj := Riesz.a_pos hp ho j
    have hs := hnF s
    unfold W historyTerm
    simp only [indicator_apply]
    split_ifs <;> positivity
  have hs : ∀ᵐ s, HasSum (fun j => W j s) (d * G s) :=
    (volume.ae_ne t).mono fun s hne => series_at hp ho a b d t s F hne
  have hsum : HasSum (fun j => ∫ s, W j s) (∫ s, d * G s) :=
    hasSum_integral_of_dominated_convergence W (fun j => (i j).1)
      (fun j => ae_of_all _ fun s => (Real.norm_of_nonneg (hw j s)).le)
      (hs.mono fun _ h' => h'.summable)
      ((hi.const_mul d).congr (hs.mono fun _ h' => h'.tsum_eq.symm)) hs
  rw [integral_const_mul] at hsum
  refine hsum.congr_fun fun j => ?_
  simp only [W, integral_const_mul,
    (history_int (by positivity : 0 < a+2*j) (by positivity : 0 ≤ b+2*j) hiF t).2]

/-- The modal equations follow from the integral equation. Positivity rules
out the nonintegrable case of the totalized integral. -/
theorem modes_of_integral (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : Source F) (hu : ∀ t, 0 < u t)
    (eq : ∀ t, u t = d * ∫ s, seriesLag n α a b (t-s) * F s) :
    Modes n α a b d F u := by
  intro t
  let G (s : ℝ) := seriesLag n α a b (t-s) * F s
  have hi : Integrable G := by
    by_contra he
    have hz : u t = d * ∫ s, G s := eq t
    rw [integral_undef he, mul_zero] at hz
    exact (hu t).ne' hz
  rw [eq t]
  exact mode_sum hp ho ha hb.le hd h.integ h.nonneg t hi

/-- Positive cut, directly from the two cylindrical integral equations. -/
theorem cut_of_integral (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hω : 0 < ω)
    (hu : Profile P u) (hv : Profile Q v) (hP : a*(P+1) = n) (hQ : b*(Q+1) = n)
    (leftEq : ∀ t, u t = γ*ω * ∫ s, seriesLag n α b a (t-s) * (v s)^Q)
    (rightEq : ∀ t, v t = ω * ∫ s, seriesLag n α a b (t-s) * (u s)^P) (t : ℝ) :
    γ * ω * a * (∫ s in Iio t, exp (a*s) * u s ^ P) *
      (∫ y in Ioi t, exp (-a*y) * v y ^ Q) ≤
      (a * u t ^ (P+1) + γ * b * v t ^ (Q+1)) / n :=
  repaired_cut hp ho ha hb hγ hω hu hv hP hQ
    (modes_of_integral hp ho hb ha (mul_pos hγ hω) hv.source hu.pos leftEq)
    (modes_of_integral hp ho ha hb hω hu.source hv.pos rightEq) t

end Cylindrical

/-! ## Mass without a moment hypothesis -/

/-- The correction to the *step*, also used for the projected kernel. -/
def residual (k : ℝ → ℝ) (z : ℝ) := k z - (if z < 0 then 1 else 0)

def revConv (g f : ℝ → ℝ) (x : ℝ) := ∫ z, g z * f (x + z)
def conv (g f : ℝ → ℝ) (x : ℝ) := ∫ z, g z * f (x - z)
def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in Iio t, f x

section Mass
variable {ρ g f D B Φ : ℝ → ℝ} {q n C : ℝ}

/-- Finite variation follows from the one-sided differential inequality.
Only the left limit is needed initially. -/
theorem variation_of_log_bound (hn : 0 < n) (hp : ∀ t, 0 ≤ ρ t) (hi : Integrable ρ)
    (hd : Differentiable ℝ ρ) (hl : LocallyIntegrable (deriv ρ) volume)
    (hz : Tendsto ρ atBot (𝓝 0)) (hle : ∀ x, deriv ρ x ≤ n * ρ x) :
    Integrable (deriv ρ) := by
  let w := fun x => n * ρ x - deriv ρ x
  have hw : Integrable w := by
    refine (aecover_Icc tendsto_neg_atTop_atBot tendsto_id).integrable_of_integral_bounded_of_nonneg_ae
      (n * (∫ x, ρ x) + 1) (fun i => (hi.const_mul n).integrableOn.sub
        (hl.integrableOn_isCompact isCompact_Icc)) (ae_of_all _ fun x => sub_nonneg.mpr (hle x)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (hz.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds zero_lt_one)] with i hi₀ hi₁
    change ρ (-i) < 1 at hi₁
    have li : IntervalIntegrable (deriv ρ) volume (-i) i :=
      intervalIntegrable_iff.mpr ((hl.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd x).hasDerivAt) li
    rw [intervalIntegral.integral_of_le (by linarith)] at hh
    change (∫ x in Icc (-i) i, n * ρ x - deriv ρ x) ≤ _
    rw [integral_Icc_eq_integral_Ioc, integral_sub (hi.const_mul _).integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp li),
      integral_const_mul, hh]
    linarith [hp i, mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (ae_of_all _ hp) (s := Ioc (-i) i)) hn.le]
  exact ((hi.const_mul n).sub hw).congr (ae_of_all _ fun x => sub_sub_cancel _ _)

private theorem rev_prod (hg : Integrable g) (hgm : Measurable g)
    (hf : Integrable f) (hfm : Measurable f) :
    Integrable (Function.uncurry fun x z => g z * f (x+z)) (volume.prod volume) := by
  refine (integrable_prod_iff' (by unfold Function.uncurry; fun_prop)).mpr
    ⟨ae_of_all _ (fun z => (hf.comp_add_right z).const_mul (g z)), ?_⟩
  refine (hg.norm.mul_const (∫ x, ‖f x‖)).congr (ae_of_all _ fun z => ?_)
  dsimp only [Function.uncurry]
  simp_rw [norm_mul, integral_const_mul, integral_add_right_eq_self (fun x => ‖f x‖)]

/-- Transpose the convolution without requiring integrability of the test function. -/
theorem reverse_pairing (hg : Integrable g) (hgm : Measurable g)
    (hi : Integrable ρ) (hm : Measurable ρ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, revConv g ρ x * f x) = ∫ x, ρ x * conv g f x := by
  have a : Integrable (Function.uncurry fun x z => g z * ρ (x+z) * f x)
      (volume.prod volume) :=
    (rev_prod hg hgm hi hm).mul_bdd (hf.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1)
  have b : Integrable (Function.uncurry fun x z => ρ x * (g z * f (x-z)))
      (volume.prod volume) := by
    have h := (hi.mul_prod hg).mul_bdd
      (hf.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => hb (p.1-p.2))
    exact h.congr (ae_of_all _ fun p => mul_assoc _ _ _)
  unfold revConv conv
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap a, integral_integral_swap b]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun x => ρ x * (g z * f (x-z))) z]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; rw [add_sub_cancel_right]; ring)

/-- Fubini on a half-line expresses the reflected convolution as a primitive. -/
theorem reverse_primitive (hg : Integrable g) (hgm : Measurable g)
    (hi : Integrable (deriv ρ)) (hd : Differentiable ℝ ρ) (hz : Tendsto ρ atBot (𝓝 0))
    (t : ℝ) : revConv g ρ t = prim (revConv g (deriv ρ)) t := by
  have h := (rev_prod hg hgm hi (measurable_deriv ρ)).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := Iio t)) le_rfl)
  unfold prim revConv
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e := integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (f := fun x => ρ (x+z)) (f' := fun x => deriv ρ (x+z))
    (fun x _ => by simpa [Function.comp_def] using! ((hd (x+z)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const z)))
    (hi.comp_add_right z).integrableOn (hz.comp (tendsto_atBot_add_const_right atBot z tendsto_id))
  rw [integral_Iic_eq_integral_Iio, sub_zero] at e
  dsimp only
  rw [integral_const_mul, e]

private theorem prim_diff (hi : Integrable D) (x y : ℝ) :
    (∫ v in x..y, D v) = prim D y - prim D x :=
  (intervalIntegral.integral_Iio_sub_Iio' hi.integrableOn hi.integrableOn).symm

private theorem prim_ac (hi : Integrable D) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (prim D) a b := by
  have ac := (hi.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp)
  simp_rw [prim_diff hi] at ac
  simpa [AbsolutelyContinuousOnInterval, dist_sub_right] using ac

private theorem prim_ae (hi : Integrable D) :
    ∀ᵐ x, HasDerivAt (prim D) (D x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with x hx
  have h := (hx 0).add_const (prim D 0)
  simpa only [prim_diff hi, sub_add_cancel] using h

/-- The full derivative formula in the absolutely continuous sense, with both limits. -/
theorem edge_derivative (hg : Integrable g) (hgm : Measurable g)
    (hr : Integrable ρ) (hi : Integrable (deriv ρ)) (hd : Differentiable ℝ ρ)
    (hz : Tendsto ρ atBot (𝓝 0)) (he : ∀ t, B t = prim ρ t + revConv g ρ t) :
    let d := fun t => ρ t + revConv g (deriv ρ) t
    Integrable d ∧ B = prim d ∧ (∀ᵐ t, HasDerivAt B (d t) t) ∧
      Tendsto B atBot (𝓝 0) ∧ Tendsto B atTop (𝓝 (∫ x, ρ x)) := by
  intro d
  have hi' := rev_prod hg hgm hi (measurable_deriv ρ)
  have j : Integrable (revConv g (deriv ρ)) := hi'.integral_prod_left
  have i : Integrable d := hr.add j
  have eq : B = prim d := by
    funext t
    rw [he, reverse_primitive hg hgm hi hd hz]
    exact (integral_add hr.integrableOn j.integrableOn).symm
  have e : (∫ x, revConv g (deriv ρ) x) = 0 := by
    unfold revConv
    rw [integral_integral_swap hi']
    have z := integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt) hi hr
    simp_rw [integral_const_mul, integral_add_right_eq_self (deriv ρ), z, mul_zero, integral_zero]
  have eq' : (∫ x, d x) = ∫ x, ρ x := by
    unfold d
    rw [integral_add hr j, e, add_zero]
  refine ⟨i,eq,eq.symm ▸ prim_ae i, ?_, ?_⟩
  · rw [eq]
    exact tendsto_integral_Iio_zero tendsto_id
  · rw [eq, ← eq']
    exact ((aecover_Iic tendsto_id).integral_tendsto_of_countably_generated i).congr
      (fun x => integral_Iic_eq_integral_Iio)


private theorem prim_cont (hi : Integrable D) : Continuous (prim D) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (prim_ac hi (x-1) (x+1)).continuousOn.continuousAt
    (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))

private theorem prim_bound (hi : Integrable D) (x : ℝ) : ‖prim D x‖ ≤ ∫ t, ‖D t‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _))

private theorem prim_power_ac (hi : Integrable D) (hq : 0 < q)
    (hp : ∀ x, 0 ≤ prim D x) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => prim D x ^ (q+1)) a b := by
  let R := ∫ x, ‖D x‖
  let C := (q+1)*R^q
  have mem (x : ℝ) : prim D x ∈ Icc 0 R :=
    ⟨hp x, (le_abs_self _).trans (prim_bound hi x)⟩
  have lip (x y : ℝ) :
      dist (prim D x ^ (q+1)) (prim D y ^ (q+1)) ≤ C * dist (prim D x) (prim D y) := by
    simp only [dist_eq_norm]
    refine (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => z ^ (q+1)) (f' := fun z => (q+1) * z ^ (q+1-1))
      (fun z _ => (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).hasDerivWithinAt)
      ?_ (mem y) (mem x)
    intro z hz
    rw [add_sub_cancel_right, Real.norm_of_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 hq.le) (by linarith)
  have ac := prim_ac hi a b
  unfold AbsolutelyContinuousOnInterval at ac ⊢
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) _
    (by simpa only [mul_zero] using ac.const_mul C)
  intro t
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => lip _ _

/-- Chain rule on finite intervals, followed by the two improper limits.
The derivative may only exist a.e. -/
theorem prim_power_integral {m : ℝ} (hi : Integrable D) (hq : 0 < q)
    (hp : ∀ x, 0 ≤ prim D x) (ht : Tendsto (prim D) atTop (𝓝 m)) :
    (q+1) * (∫ x, D x * prim D x ^ q) = m ^ (q+1) := by
  have hb (x : ℝ) : ‖prim D x ^ q‖ ≤ (∫ t, ‖D t‖) ^ q := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp x) _)]
    exact Real.rpow_le_rpow (hp x) ((le_abs_self _).trans (prim_bound hi x)) hq.le
  have h := (hi.mul_bdd ((Real.continuous_rpow_const hq.le).comp
    (prim_cont hi)).aestronglyMeasurable (ae_of_all _ hb)).const_mul (q+1)
  have lim := intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id
  have e (a b : ℝ) : (∫ x in a..b, (q+1) * (D x * prim D x ^ q)) =
      prim D b ^ (q+1) - prim D a ^ (q+1) := by
    rw [← (prim_power_ac hi hq hp a b).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [prim_ae hi] with x hx _
    rw [(hx.rpow_const (p := q+1) (Or.inr (by linarith))).deriv, add_sub_cancel_right]
    ring
  have z : Tendsto (prim D) atBot (𝓝 0) := tendsto_integral_Iio_zero tendsto_id
  have w := (ht.rpow_const (p := q+1) (Or.inr (by linarith))).sub
    ((z.comp tendsto_neg_atTop_atBot).rpow_const (p := q+1) (Or.inr (by linarith)))
  rw [Real.zero_rpow (by linarith : q+1 ≠ 0), sub_zero] at w
  rw [← integral_const_mul]
  exact tendsto_nhds_unique lim (w.congr fun x => (e (-x) x).symm)

private theorem split_bounded {ρ : ℝ → ℝ} {C : ℝ} (k : ℝ → ℝ)
    (hg : Integrable (residual k)) (hr : Integrable ρ) (hm : Measurable ρ)
    (bound : ∀ x, ‖ρ x‖ ≤ C) (t : ℝ) :
    revConv k ρ t = prim ρ t + revConv (residual k) ρ t := by
  let h (x : ℝ) := (Iio t).indicator ρ x
  have line : Integrable h := hr.indicator measurableSet_Iio
  have lag : Integrable (fun z => residual k z * ρ (t+z)) :=
    hg.mul_bdd (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => bound _)
  have e : (fun z => k z * ρ (t+z)) =
      fun z => h (t+z) + residual k z * ρ (t+z) := by
    funext z
    simp only [h, Set.indicator, mem_Iio, show t + z < t ↔ z < 0 by constructor <;> intro h₀ <;> linarith, residual]
    split <;> ring
  rw [revConv, e, integral_add (line.comp_add_left t) lag,
    integral_add_left_eq_self h t, show (∫ x, h x) = prim ρ t from integral_indicator measurableSet_Iio]
  rfl

/-- The exact correction restores the primitive in the B equation. -/
theorem split_B (k : ℝ → ℝ) (hg : Integrable (residual k)) (hr : Integrable ρ)
    (hd : Differentiable ℝ ρ) (hi : Integrable (deriv ρ)) (hz : Tendsto ρ atBot (𝓝 0))
    (t : ℝ) : revConv k ρ t = prim ρ t + revConv (residual k) ρ t := by
  have bound (x : ℝ) : ‖ρ x‖ ≤ ∫ t, ‖deriv ρ t‖ := by
    have e := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun u _ =>
      (hd u).hasDerivAt) hi.integrableOn hz
    rw [integral_Iic_eq_integral_Iio, sub_zero] at e
    rw [← e]
    exact prim_bound hi x
  exact split_bounded k hg hr hd.continuous.measurable bound t

/-- Whole-line integration by parts only on the bounded correction.
The unbounded primitive and the phase need no integrability at +∞. -/
theorem mass_balance (hg : Integrable g) (hgm : Measurable g)
    (hr : Integrable ρ) (hi : Integrable (deriv ρ)) (hd : Differentiable ℝ ρ)
    (hc : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) (hl : ∀ x, IntegrableOn f (Iio x))
    (hΦ : Differentiable ℝ Φ) (logd : ∀ x, ρ x * deriv Φ x = deriv ρ x - n * ρ x)
    (he : ∀ x, Φ x = n * (q+1) * (-prim f x + conv g f x)) :
    n * (∫ x, ρ x) = -(∫ x, ρ x * deriv Φ x) ∧
    -(∫ x, ρ x * deriv Φ x) = n * (q+1) *
      ∫ x, (ρ x + revConv g (deriv ρ) x) * f x := by
  let p := n * (q+1)
  have logi : Integrable (fun x => ρ x * deriv Φ x) := by
    simp_rw [logd]
    exact hi.sub (hr.const_mul _)
  constructor
  · simp_rw [logd]
    rw [integral_sub hi (hr.const_mul _), integral_const_mul,
      integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt) hi hr]
    ring
  let U := fun x => p * conv g f x
  let dU := fun x => deriv Φ x + p * f x
  have d (x : ℝ) : HasDerivAt U (dU x) x := by
    refine ((hΦ x).hasDerivAt.add ((prefix_deriv hc.measurable hl x hc.continuousAt).const_mul p)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    change p * conv g f y = Φ y + p * prim f y
    rw [he]; unfold p; ring
  have ub (x : ℝ) : ‖U x‖ ≤ ‖p‖ * (∫ z, ‖g z‖ * C) := by
    unfold U conv
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le (hg.norm.mul_const C) (ae_of_all _ fun z => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have um : AEStronglyMeasurable U volume :=
    (continuous_iff_continuousAt.mpr fun x => (d x).continuousAt).aestronglyMeasurable
  have rfi := hr.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hb)
  have ri : Integrable (ρ * dU) := by
    refine (logi.add (rfi.const_mul p)).congr (ae_of_all _ fun x => ?_)
    change ρ x * deriv Φ x + p * (ρ x * f x) = ρ x * (deriv Φ x + p * f x)
    ring
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hd x).hasDerivAt) (fun x _ => d x) ri
    (hi.mul_bdd um (ae_of_all _ ub)) (hr.mul_bdd um (ae_of_all _ ub))
  have e : (fun x => ρ x * dU x) =
      fun x => ρ x * deriv Φ x + p * (ρ x * f x) := by funext x; unfold dU; ring
  have e' : (fun x => deriv ρ x * U x) =
      fun x => p * (deriv ρ x * conv g f x) := by funext x; unfold U; ring
  rw [e,e',integral_add logi (rfi.const_mul p), integral_const_mul, integral_const_mul,
    ← reverse_pairing hg hgm hi (measurable_deriv ρ) hc.measurable hb] at ibp
  have ji : Integrable (revConv g (deriv ρ)) :=
    (rev_prod hg hgm hi (measurable_deriv ρ)).integral_prod_left
  simp_rw [add_mul]
  rw [integral_add rfi (ji.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hb))]
  change _ = p * _
  linarith only [ibp]


/-- The normalized mass for the limiting log equation. Local regularity,
the left limit of ρ, and the left-hand integrability of B^q suffice.
There is no assumption on the first moment or on global integrability of B^q. -/
theorem edge_mass (k : ℝ → ℝ) (hn : 0 < n) (hq : 0 < q)
    (hg : Integrable (residual k)) (hgm : Measurable (residual k))
    (hp : ∀ x, 0 ≤ ρ x) (hr : Integrable ρ) (hm : 0 < ∫ x, ρ x)
    (hd : Differentiable ℝ ρ) (hloc : LocallyIntegrable (deriv ρ) volume)
    (hz : Tendsto ρ atBot (𝓝 0)) (hle : ∀ x, deriv ρ x ≤ n * ρ x)
    (hΦ : Differentiable ℝ Φ) (logd : ∀ x, ρ x * deriv Φ x = deriv ρ x - n * ρ x)
    (hB : B = revConv k ρ) (hpos : ∀ x, 0 ≤ B x)
    (hl : ∀ t, IntegrableOn (fun x => B x ^ q) (Iio t))
    (he : ∀ t, Φ t = n * (q+1) * (-prim (fun x => B x ^ q) t +
      conv (residual k) (fun x => B x ^ q) t)) :
    (∫ x, ρ x) = 1 := by
  have hi := variation_of_log_bound hn hp hr hd hloc hz hle
  have eq (t : ℝ) : B t = prim ρ t + revConv (residual k) ρ t := by
    rw [hB]; exact split_B k hg hr hd hi hz t
  obtain ⟨i, e, _, _, top⟩ := edge_derivative hg hgm hr hi hd hz eq
  have hc : Continuous B := e.symm ▸ prim_cont i
  have hb (x : ℝ) : ‖B x ^ q‖ ≤ (∫ t, ‖ρ t + revConv (residual k) (deriv ρ) t‖) ^ q := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x) _)]
    refine Real.rpow_le_rpow (hpos x) ((le_abs_self _).trans ?_) hq.le
    rw [e]
    exact prim_bound i x
  obtain ⟨e₁,e₂⟩ := mass_balance hg hgm hr hi hd
    ((Real.continuous_rpow_const hq.le).comp hc) hb hl hΦ logd he
  apply Scout4.Edge.mass_one hm hq hn
  rw [e₁,e₂,mul_assoc n, e]
  rw [e] at top hpos
  exact congrArg (n * ·) (prim_power_integral i hq hpos top)

end Mass

/-! ## Hardy transformation with an infinite marginal -/

open Hardy
section Infinite
variable {η : Measure ℝ} {f : ℝ → ℝ}

theorem no_constant (hinf : η univ = ⊤) (c : ℝ) :
    MemLp (fun _ => c) 2 η ↔ c = 0 := by
  rw [memLp_const_iff (by norm_num) (by norm_num), hinf]
  simp

theorem prefix_diverges (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤) :
    Tendsto (M η) atTop atTop := by
  have h := tendsto_measure_iUnion_atTop (μ := η) (s := Iio)
    (fun _ _ h => Iio_subset_Iio h)
  have hu : (⋃ r : ℝ, Iio r) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨x+1, show x < x+1 by linarith⟩
  rw [hu, hinf] at h
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := max b 0)))] with x hx
  exact (le_max_left b 0).trans
    ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right b 0) (hfin x)).mp hx).le

private theorem restrict_D (η : Measure ℝ) (r : ℝ) (f : ℝ → ℝ) :
    D η f =ᵐ[η.restrict (Iio r)] D (η.restrict (Iio r)) f := by
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  have sub : Iio x ⊆ Iio r := Iio_subset_Iio (le_of_lt hx)
  rw [D,D,H,H,M,M,measureReal_restrict_apply measurableSet_Iio, inter_eq_left.mpr sub,
    Measure.restrict_restrict_of_subset sub]

private theorem shift_square {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - c)^2 ∂μ) =
      (∫ x, f x^2 ∂μ) - 2 * (∫ x, f x ∂μ) * c + μ.real univ * c^2 := by
  have i := ((hf.integrable (by norm_num)).const_mul 2).mul_const c
  simp_rw [sub_sq]
  have j : Integrable (fun x => f x ^ 2 - 2 * f x * c) μ := hf.integrable_sq.sub i
  rw [integral_add j (integrable_const _), integral_sub hf.integrable_sq i,
    integral_mul_const, integral_const_mul, integral_const, smul_eq_mul]

variable [NullSingletonClass η]

private theorem finite_balance {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hf : MemLp f 2 μ) (c : ℝ) (hc : (∫ x, f x ∂μ) = μ.real univ * c) :
    (∫ x, D μ f x ^ 2 ∂μ) = ∫ x, (f x - c)^2 ∂μ := by
  have fi := hf.integrable (by norm_num)
  have h : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  have z : (∫ x, f x - c ∂μ) = 0 := by
    rw [integral_sub fi (integrable_const _), integral_const, smul_eq_mul, hc, sub_self]
  rw [← (Hardy.isometry h z).2]
  apply integral_congr_ae
  filter_upwards [Hardy.positive_ae (μ := μ)] with x hx
  have e : H μ (fun y => f y - c) x = H μ f x - H μ (fun _ => c) x := by
    simp only [H, integral_sub fi.integrableOn (integrable_const _), mul_sub]
  dsimp only [D]
  rw [e,H_const hx]
  ring

/-- On a prefix exactly one constant is lost, its mean on that prefix. -/
theorem prefix_balance (hfin : ∀ r, η (Iio r) ≠ ⊤) (hf : MemLp f 2 η) (r : ℝ) :
    MemLp (D η f) 2 (η.restrict (Iio r)) ∧
    (∫ x in Iio r, D η f x ^ 2 ∂η) = (∫ x in Iio r, (f x - H η f r)^2 ∂η) ∧
    (∫ x in Iio r, D η f x ^ 2 ∂η) + M η r * H η f r ^ 2 =
      ∫ x in Iio r, f x ^ 2 ∂η := by
  let μ := η.restrict (Iio r)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hfin r)
  have fr : MemLp f 2 μ := hf.restrict _
  have he : μ.real univ = M η r := by
    simp only [μ, M, Measure.real, Measure.restrict_apply_univ]
  have hc : (∫ x, f x ∂μ) = μ.real univ * H η f r := by
    rw [he]
    by_cases z : η (Iio r) = 0
    · have zm : μ = 0 := Measure.restrict_eq_zero.mpr z
      rw [zm]; simp [M, Measure.real, z]
    have p := ENNReal.toReal_pos z (hfin r)
    exact (mul_inv_cancel_left₀ p.ne' _).symm
  have eq : (∫ x, D η f x ^ 2 ∂μ) = (∫ x, (f x - H η f r)^2 ∂μ) := by
    rw [← finite_balance fr _ hc]
    exact integral_congr_ae ((restrict_D η r f).mono fun _ hx => congrArg (· ^ 2) hx)
  refine ⟨(memLp_congr_ae (restrict_D η r f)).mpr (fr.sub (Hardy.H_mem fr)),eq,?_⟩
  change (∫ x, D η f x ^ 2 ∂μ) + _ = ∫ x, f x ^ 2 ∂μ
  rw [eq, shift_square fr, hc, he]
  ring

theorem prefix_mean_zero (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤)
    (hf : MemLp f 2 η) : Tendsto (H η f) atTop (𝓝 0) := by
  have hm := prefix_diverges hfin hinf
  have up : Tendsto (fun r => (∫ x, f x ^ 2 ∂η) / M η r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  have sq : Tendsto (fun r => H η f r ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ up
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with r hr
    rw [le_div_iff₀ hr, mul_comm]
    exact (le_add_of_nonneg_left (integral_nonneg
      (μ := η.restrict (Iio r)) (f := fun x => D η f x ^ 2) fun _ => sq_nonneg _)).trans
      ((prefix_balance hfin hf r).2.2.le.trans (setIntegral_le_integral
        hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq_eq_abs] using sq.sqrt

/-- Exhaustion by finite prefixes. The lower bound first fixes a smaller
prefix and lets the mean on the outer prefix tend to zero. -/
theorem infinite_energy (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤)
    (hf : MemLp f 2 η) :
    MemLp (D η f) 2 η ∧ (∫ x, D η f x ^ 2 ∂η) = ∫ x, f x ^ 2 ∂η := by
  have cover : AECover η atTop Iio := aecover_Iio tendsto_id
  have e (r : ℝ) := prefix_balance hfin hf r
  have up (r : ℝ) : (∫ x in Iio r, D η f x ^ 2 ∂η) ≤ ∫ x, f x ^ 2 ∂η := by
    refine le_trans ?_ (setIntegral_le_integral (s := Iio r)
      hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _))
    rw [← (e r).2.2]
    exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have i := cover.integrable_of_integral_bounded_of_nonneg_ae _
    (fun r => (e r).1.integrable_sq) (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall up)
  refine ⟨(memLp_two_iff_integrable_sq
    (cover.aestronglyMeasurable fun r => (e r).1.aestronglyMeasurable)).mpr i,
    le_antisymm (le_of_tendsto (cover.integral_tendsto_of_countably_generated i)
      (Eventually.of_forall up)) ?_⟩
  apply le_of_tendsto (cover.integral_tendsto_of_countably_generated hf.integrable_sq)
  refine Eventually.of_forall fun R => ?_
  let μ := η.restrict (Iio R)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hfin R)
  have h := prefix_mean_zero hfin hinf hf
  have lim : Tendsto (fun r => ∫ x in Iio R, (f x - H η f r)^2 ∂η)
      atTop (𝓝 (∫ x in Iio R, f x ^ 2 ∂η)) := by
    simp_rw [shift_square (hf.restrict (Iio R))]
    simpa [μ] using (tendsto_const_nhds (x := ∫ x, f x ^ 2 ∂μ) |>.sub
      (h.const_mul (2 * ∫ x, f x ∂μ))).add ((h.pow 2).const_mul (μ.real univ))
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop R] with r hr
  refine le_trans ?_ (setIntegral_le_integral (s := Iio r) i (ae_of_all _ fun _ => sq_nonneg _))
  rw [(e r).2.1]
  let _ : IsFiniteMeasure (η.restrict (Iio r)) := isFiniteMeasure_restrict.mpr (hfin r)
  exact setIntegral_mono_set (((hf.restrict (Iio r)).sub
    (memLp_const (H η f r))).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => Iio_subset_Iio hr hx)


private def edgeIso (η : Measure ℝ) [NullSingletonClass η]
    (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤) :
    Riesz.L2 η →ₗᵢ[ℝ] Riesz.L2 η := by
  let E (u : Riesz.L2 η) := (infinite_energy hfin hinf (Lp.memLp u)).1
  let T (u : Riesz.L2 η) := (E u).toLp _
  have t (u : Riesz.L2 η) : T u =ᵐ[η] D η u := (E u).coeFn_toLp
  have i (u : Riesz.L2 η) (x : ℝ) : IntegrableOn (u : ℝ → ℝ) (Iio x) η := by
    let _ : IsFiniteMeasure (η.restrict (Iio x)) := isFiniteMeasure_restrict.mpr (hfin x)
    exact ((Lp.memLp u).restrict _).integrable (by norm_num)
  refine { toFun := T, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro u v
    apply Lp.ext
    refine ((t _).trans (Riesz.D_congr (Lp.coeFn_add u v))).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [t u,t v] with x hu hv
    simp only [Pi.add_apply, hu, hv, D, H, integral_add (i u x) (i v x)]
    ring
  · intro c u
    apply Lp.ext
    refine ((t _).trans (Riesz.D_congr (Lp.coeFn_smul c u))).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [t u] with x hu
    simp only [Pi.smul_apply, smul_eq_mul, hu, D, H, integral_const_mul]
    ring
  · intro u
    have e : ‖T u‖^2 = ‖u‖^2 := by
      rw [Riesz.sq_norm, Riesz.sq_norm, ← (infinite_energy hfin hinf (Lp.memLp u)).2]
      exact integral_congr_ae ((t u).mono fun _ hx => congrArg (· ^ 2) hx)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Extension of the finite coisometry. The mean of the preimage is zero,
so its extension introduces no tail beyond the cutoff. -/
private theorem explicit_preimage (hfin : ∀ r, η (Iio r) ≠ ⊤) (hf : MemLp f 2 η) (r : ℝ) :
    let w := (Iio r).indicator (Dstar (η.restrict (Iio r)) f)
    MemLp w 2 η ∧ D η w =ᵐ[η] (Iio r).indicator f := by
  let μ := η.restrict (Iio r)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hfin r)
  obtain ⟨hi,hz,he⟩ := Hardy.coisometry (hf.restrict (Iio r))
  let v := Dstar μ f
  let w := (Iio r).indicator v
  have eq : w =ᵐ[μ] v := indicator_ae_eq_restrict measurableSet_Iio
  have e : D η w =ᵐ[μ] f :=
    (restrict_D η r w).trans ((Riesz.D_congr eq).trans he)
  change MemLp w 2 η ∧ D η w =ᵐ[η] (Iio r).indicator f
  refine ⟨(memLp_indicator_iff_restrict measurableSet_Iio).mpr hi, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp e] with x hx
  by_cases h : x ∈ Iio r
  · rw [hx h, indicator_of_mem h]
  · have sub := Iio_subset_Iio (le_of_not_gt (show ¬ x < r from h))
    rw [D,H, show w x = 0 from indicator_of_notMem h v, indicator_of_notMem h f,
      show (∫ y in Iio x, w y ∂η) = 0 by
        rw [show w = _ from (rfl : w = (Iio r).indicator v),
          setIntegral_indicator measurableSet_Iio, inter_eq_right.mpr sub]; exact hz]
    simp

theorem prefix_preimage (hfin : ∀ r, η (Iio r) ≠ ⊤) (hf : MemLp f 2 η) (r : ℝ) :
    ∃ w : ℝ → ℝ, MemLp w 2 η ∧ D η w =ᵐ[η] (Iio r).indicator f :=
  ⟨_,explicit_preimage hfin hf r⟩

private theorem onto (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤) :
    Function.Surjective (edgeIso η hfin hinf) := by
  intro u
  let T := edgeIso η hfin hinf
  let g (r : ℝ) := ((Lp.memLp u).indicator (s := Iio r) measurableSet_Iio).toLp _
  have gr (r : ℝ) : (g r : ℝ → ℝ) =ᵐ[η] (Iio r).indicator (u : ℝ → ℝ) := MemLp.coeFn_toLp _
  have mem (r : ℝ) : g r ∈ range T := by
    obtain ⟨w,hw,he⟩ := prefix_preimage hfin (Lp.memLp u) r
    refine ⟨hw.toLp w, Lp.ext ?_⟩
    have e : T (hw.toLp w) =ᵐ[η] D η (hw.toLp w) :=
      (infinite_energy hfin hinf (Lp.memLp _)).1.coeFn_toLp
    exact e.trans ((Riesz.D_congr hw.coeFn_toLp).trans (he.trans (gr r).symm))
  have lim : Tendsto g atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := (tendsto_integral_Ici_zero (μ := η) (f := fun x => u x ^ 2)
      (a := fun x => x) tendsto_id).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun r => ?_
    rw [dist_comm,dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (u - g r)), Riesz.sq_norm,
      ← integral_indicator measurableSet_Ici]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (g r),gr r] with x hx hy
    dsimp only [Pi.sub_apply] at hx
    rw [hx,hy,← compl_Iio]
    by_cases hxr : x ∈ Iio r <;> simp only [Set.indicator, Set.mem_compl_iff, hxr] <;> simp
  exact T.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto lim (Eventually.of_forall mem)

/-- The infinite side is unitary on all of L²(η). -/
def infiniteHardy (η : Measure ℝ) [NullSingletonClass η]
    (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤) :
    Riesz.L2 η ≃ₗᵢ[ℝ] Riesz.L2 η :=
  LinearIsometryEquiv.ofSurjective (edgeIso η hfin hinf) (onto hfin hinf)

theorem infiniteHardy_apply (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤) (u : Riesz.L2 η) :
    infiniteHardy η hfin hinf u =ᵐ[η] D η u :=
  (infinite_energy hfin hinf (Lp.memLp u)).1.coeFn_toLp

end Infinite

/-! ## Positivity at the endpoint. Only columns have unit mass. -/

section Positive
variable {μ η : Measure ℝ} {K : ℝ → ℝ → ℝ} {r s : ℝ}

private theorem strict_D (hs : 0 < M η s) {F : ℝ → ℝ}
    (hi : IntegrableOn F (Iio s) η)
    (hlt : ∀ᵐ x ∂η.restrict (Iio s), F x < F s) :
    0 < D η F s := by
  have fp : η (Iio s) ≠ ⊤ := by
    intro h
    simp [M,Measure.real,h] at hs
  have hn : η (Iio s) ≠ 0 := by
    intro h
    simp [M,Measure.real,h] at hs
  let _ : IsFiniteMeasure (η.restrict (Iio s)) := isFiniteMeasure_restrict.mpr fp
  have i : IntegrableOn (fun x => F s - F x) (Iio s) η := (integrable_const _).sub hi
  have p := Hardy.integral_pos_on (pos_of_ne_zero hn) i
    (hlt.mono fun _ h => sub_pos.mpr h)
  rw [integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul] at p
  rw [D, H, sub_pos, inv_mul_lt_iff₀ hs]
  exact sub_pos.mp p

/-- All Fubini operations here use only a finite input prefix. -/
private theorem prefix_flip [IsFiniteMeasure μ] (hcol : Integrable (Function.swap K s) μ)
    (hrow : IntegrableOn (K r) (Iio s) η)
    (hi : Integrable (Function.uncurry K) (μ.prod (η.restrict (Iio s))))
    (hs : η (Iio s) ≠ ⊤) :
    L μ η K r s = D η (fun y => D μ (Function.swap K y) r) s := by
  let _ : IsFiniteMeasure (η.restrict (Iio s)) := isFiniteMeasure_restrict.mpr hs
  have h := hi.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := Iio r)) le_rfl)
  have i : Integrable (fun x => H η (K x) s) μ := hi.integral_prod_left.const_mul _
  have j : IntegrableOn (fun y => H μ (Function.swap K y) r) (Iio s) η :=
    h.integral_prod_right.const_mul _
  have comm : H μ (fun x => H η (K x) s) r = H η (fun y => H μ (Function.swap K y) r) s := by
    simp only [H, Function.swap, integral_const_mul, integral_integral_swap (f := K) h]
    ring
  have e : H μ (fun x => D η (K x) s) r =
      H μ (Function.swap K s) r - H μ (fun x => H η (K x) s) r := by
    change H μ (fun x => Function.swap K s x - H η (K x) s) r = _
    rw [H,H,H,integral_sub hcol.integrableOn i.integrableOn, mul_sub]
  have e' : H η (fun y => D μ (Function.swap K y) r) s =
      H η (K r) s - H η (fun y => H μ (Function.swap K y) r) s := by
    change H η (fun y => K r y - H μ (Function.swap K y) r) s = _
    rw [H,H,H,integral_sub hrow j, mul_sub]
  rw [L,D,e,comm,D,D,e',D]
  simp only [Function.swap]
  ring

/-- Strictness on both triangles. The truncated input potential decreases
in the first variable. On the other triangle use column cancellation. -/
theorem edge_positive [IsFiniteMeasure μ] (hfin : ∀ s, η (Iio s) ≠ ⊤)
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hη : ∀ᵐ y ∂η, 0 < y)
    (col : ∀ y, 0 < y → Marginal μ (Function.swap K y))
    (hi : Integrable (Function.uncurry K) (μ.prod (η.restrict (Iio s))))
    (hrow : IntegrableOn (K r) (Iio s) η)
    (hx : Riesz.Smaller K) (hy : Riesz.Smaller (Function.swap K))
    (dec : AntitoneOn (fun x => H η (K x) s) (Ioo 0 s))
    (pr : 0 < M μ r) (ps : 0 < M η s) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    0 < L μ η K r s := by
  let _ : IsFiniteMeasure (η.restrict (Iio s)) := isFiniteMeasure_restrict.mpr (hfin s)
  rcases lt_or_gt_of_ne hne with h | h
  · have top : Integrable (fun x => D η (K x) s) μ :=
      (col s hs).1.sub (hi.integral_prod_left.const_mul _)
    refine strict_D pr top.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hμ,ae_restrict_mem measurableSet_Iio] with x xp xr
    change K x s - H η (K x) s < K r s - H η (K r) s
    have e : H η (K r) s ≤ H η (K x) s := dec ⟨xp,lt_trans xr h⟩ ⟨hr,h⟩ (le_of_lt xr)
    have lt : K x s < K r s := hx s hs ⟨xp,lt_trans xr h⟩ ⟨hr,h⟩ xr
    linarith
  · rw [prefix_flip (col s hs).1 hrow hi (hfin s)]
    have h' := hi.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := Iio r)) le_rfl)
    have i : IntegrableOn (fun y => D μ (Function.swap K y) r) (Iio s) η :=
      hrow.sub (h'.integral_prod_right.const_mul _)
    refine strict_D ps i ?_
    filter_upwards [ae_restrict_of_ae hη,ae_restrict_mem measurableSet_Iio] with y yp ys
    rw [← sub_pos, Riesz.cancel_row (col s hs) (col y yp)]
    have d (x : ℝ) (hx : r ≤ x) : K x y < K x s :=
      hy x (hr.trans_le hx) ⟨yp,lt_trans ys (h.trans_le hx)⟩ ⟨hs,h.trans_le hx⟩ ys
    refine add_pos_of_pos_of_nonneg (sub_pos.mpr (d r le_rfl)) (mul_nonneg
      (inv_nonneg.mpr pr.le) (integral_nonneg_of_ae ?_))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x xr
    exact (sub_pos.mpr (d x xr)).le

end Positive

/-! ## Simplicity and the supremum argument -/

open scoped InnerProduct
section Singular
variable {μ η : Measure ℝ} [IsProbabilityMeasure μ]
  {T : Riesz.L2 η →L[ℝ] Riesz.L2 μ} {K : ℝ → ℝ → ℝ}

private theorem nonneg_pair {x y : Riesz.L2 η}
    (hx : ∀ᵐ z ∂η, 0 ≤ x z) (hy : ∀ᵐ z ∂η, 0 ≤ y z) : 0 ≤ ⟪x,y⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hy] with z hz hz'
  rw [Real.inner_apply]
  exact mul_nonneg hz hz'

/-- The difference of two orthogonal positive maximizers would be a
sign-changing maximizer. This avoids testing the operator on 1 ∈ L²(η). -/
private theorem incompatible (hk : Riesz.Represents T K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂η, 0 < K x y)
    {x y : Riesz.L2 η} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (hx : ∀ᵐ z ∂η, 0 ≤ x z) (hy : ∀ᵐ z ∂η, 0 ≤ y z)
    (mx : ‖T x‖ = ‖T‖) (my : ‖T y‖ = ‖T‖)
    (hxy : ⟪x,y⟫ = 0) (ht : ⟪T x,T y⟫ = 0) : False := by
  have e : ‖x-y‖ ^ 2 = 2 := by rw [norm_sub_sq_real,nx,ny,hxy]; norm_num
  have d : 0 < ‖x-y‖ := by nlinarith [norm_nonneg (x-y)]
  let w := ‖x-y‖⁻¹ • (x-y)
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,d.ne']
  have ew : ‖T w‖ = ‖T‖ := by
    have z : ‖T x - T y‖ = ‖x-y‖ * ‖T‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [norm_sub_sq_real,ht,mx,my,mul_pow,e]
      ring
    rw [show w = _ from (rfl : w = ‖x-y‖⁻¹ • (x-y)),map_smul,map_sub,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr d).le,z,inv_mul_cancel_left₀ d.ne']
  rcases Riesz.maximizer_sign hk hp hw ew with h | h
  · have l := nonneg_pair h hy
    simp only [w,real_inner_smul_left,inner_sub_left,hxy,real_inner_self_eq_norm_sq,ny] at l
    linarith [inv_pos.mpr d]
  · have l := nonneg_pair h hx
    simp only [w,inner_neg_left,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
      nx,show ⟪y,x⟫ = 0 by rw [real_inner_comm,hxy]] at l
    linarith [inv_pos.mpr d]

/-- Input mass can be infinite. The approximation numbers here are zero-indexed. -/
theorem edge_simple (hc : IsCompactOperator T) (hk : Riesz.Represents T K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂η, 0 < K x y) (ht : 0 < ‖T‖) :
    (T.singularValue 1 : ℝ) < ‖T‖ := by
  obtain ⟨v,hv,he⟩ := Riesz.compact_max hc ht
  obtain ⟨w,hw,tw,aw⟩ := Riesz.singular_pair ht hv he
  have mw : ‖T w‖ = ‖T‖ := by rw [tw,norm_smul,hv,Real.norm_of_nonneg ht.le,mul_one]
  let V := ℝ ∙ w
  have rank : Module.rank ℝ V ≤ ((1:ℕ) : Cardinal) := by
    have hn : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
    unfold V
    rw [← Module.finrank_eq_rank,finrank_span_singleton hn]
  let A := T ∘L Vᗮ.subtypeL
  have bound : (T.singularValue 1 : ℝ) ≤ ‖A‖ :=
    NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_comp_orthogonal rank)
  refine bound.trans_lt ?_
  by_contra! bad
  have ca : IsCompactOperator A := hc.comp_clm _
  have ha := ht.trans_le bad
  obtain ⟨z,hz,ez⟩ := Riesz.compact_max ca ha
  obtain ⟨u,hu,tu,_⟩ := Riesz.singular_pair ha hz ez
  have nz : ‖(u : Riesz.L2 η)‖ = 1 := hu
  have mu : ‖T (u : Riesz.L2 η)‖ = ‖T‖ := by
    apply le_antisymm ((T.le_opNorm _).trans_eq (by rw [nz,mul_one]))
    change ‖T‖ ≤ ‖A u‖
    rwa [tu,norm_smul,hz,Real.norm_of_nonneg ha.le,mul_one]
  have o : ⟪(u : Riesz.L2 η),w⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property
  have o' : ⟪T (u : Riesz.L2 η),T w⟫ = 0 := by
    rw [tw,real_inner_smul_right,← ContinuousLinearMap.adjoint_inner_right,aw,
      real_inner_smul_right,o,mul_zero,mul_zero]
  rcases Riesz.maximizer_sign hk hp nz mu with a | a <;>
    rcases Riesz.maximizer_sign hk hp hw mw with b | b
  · exact incompatible hk hp nz hw a b mu mw o o'
  · exact incompatible hk hp nz (by simpa) a b mu (by simpa) (by simp [o]) (by simp [o'])
  · exact incompatible hk hp (by simpa) hw a b (by simpa) mw (by simp [o]) (by simp [o'])
  · exact incompatible hk hp (by simpa) (by simpa) a b (by simpa) (by simpa)
      (by simp [o]) (by simp [o'])

end Singular

section Transport
variable {μ η : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] [NullSingletonClass η]
  {C : Riesz.L2 η →L[ℝ] Riesz.L2 μ}

def endpointConjugate (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤)
    (T : Riesz.L2 η →L[ℝ] Riesz.L2 μ) :=
  Riesz.Dop μ ∘L T ∘L
    (infiniteHardy η hfin hinf).symm.toLinearIsometry.toContinuousLinearMap

/-- Transport approximation numbers in both directions, with no right projection. -/
theorem conjugate_values (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤)
    (hcen : ∀ u, Riesz.Centered (C u)) (i : ℕ) :
    (endpointConjugate hfin hinf C).singularValue i = C.singularValue i := by
  let U := infiniteHardy η hfin hinf
  let R := U.toLinearIsometry.toContinuousLinearMap
  let A := Riesz.Dop μ
  have hA : ‖A†‖ ≤ 1 := ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    (fun v hv => (Riesz.lift_centered v).2.le.trans hv.le)
  have a : ‖A‖ ≤ 1 := by simpa using hA
  have b (V : Riesz.L2 η ≃ₗᵢ[ℝ] Riesz.L2 η) :
      ‖V.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => (V.norm_map x).le.trans hx.le
  refine le_antisymm
    (ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one a (b U.symm) C i) ?_
  have recov : A† ∘L (endpointConjugate hfin hinf C) ∘L R = C := by
    apply ContinuousLinearMap.ext
    intro x
    change ((Riesz.Dop μ)†) (Riesz.Dop μ (C (U.symm (U x)))) = C x
    rw [U.symm_apply_apply, Riesz.Dop_inverse (hcen x)]
  have h := ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    hA (b U) (endpointConjugate hfin hinf C) i
  change ((A†) ∘L (endpointConjugate hfin hinf C) ∘L R).singularValue i ≤ _ at h
  rwa [recov] at h

theorem endpoint_simple (hfin : ∀ r, η (Iio r) ≠ ⊤) (hinf : η univ = ⊤)
    (hcen : ∀ u, Riesz.Centered (C u)) (hc : IsCompactOperator C)
    {K : ℝ → ℝ → ℝ} (hk : Riesz.Represents (endpointConjugate hfin hinf C) K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂η, 0 < K x y) (hn : 0 < ‖C‖) :
    C.singularValue 1 < C.singularValue 0 := by
  let T := endpointConjugate hfin hinf C
  have ht : IsCompactOperator T :=
    (hc.comp_clm (infiniteHardy η hfin hinf).symm.toLinearIsometry.toContinuousLinearMap).clm_comp
      (Riesz.Dop μ)
  have e : ‖T‖₊ = ‖C‖₊ := by
    simpa only [ContinuousLinearMap.singularValue_zero] using conjugate_values hfin hinf hcen 0
  have p : 0 < ‖T‖ := hn.trans_eq (congrArg NNReal.toReal e.symm)
  rw [← conjugate_values hfin hinf hcen 1, ← conjugate_values hfin hinf hcen 0,
    ContinuousLinearMap.singularValue_zero]
  exact NNReal.coe_lt_coe.mp (edge_simple ht hk hp p)

end Transport

/-! ## Projected kernel and compact operator-norm convergence -/

open Scout4.Edge
def jump (t s : ℝ) : ℝ := (if t < s then 1 else 0) - (if 0 < s then 1 else 0)
def strip (t : ℝ) := Ioc (min t 0) (max t 0)

private theorem strip_size (t : ℝ) : volume.real (strip t) = |t| := by
  unfold strip
  rw [Real.volume_real_Ioc]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h,min_eq_left h,zero_sub,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  · rw [max_eq_left h,min_eq_right h,sub_zero,max_eq_left h,abs_of_nonneg h]

private theorem jump_abs (t s : ℝ) :
    ‖jump t s‖ = (strip t).indicator (fun _ => (1:ℝ)) s := by
  unfold jump
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,step_sq]
  by_cases h : s ∈ Ioc (min t 0) (max t 0)
  · rw [indicator_of_mem (show s ∈ strip t from h),ite_eq_left h,Real.sqrt_one]
  · rw [indicator_of_notMem (show s ∉ strip t from h),ite_eq_right h,Real.sqrt_zero]

private theorem strip_le {s t : ℝ} (h : s ∈ strip t) : max (-s) 0 ≤ max (-t) 0 := by
  have e : min t 0 < s := h.1
  rw [min_lt_iff] at e
  exact max_le (e.elim (fun h => (neg_le_neg h.le).trans (le_max_left _ _))
    (fun h => (neg_nonpos.mpr h.le).trans (le_max_right _ _))) (le_max_right _ _)

/-- The exact weighted split, with neither step treated as a separate operator. -/
def projected (k A b : ℝ → ℝ) (t s : ℝ) :=
  A t * b s * (k (t-s) - if 0 < s then 1 else 0)

theorem projected_split (k A b : ℝ → ℝ) (t s : ℝ) :
    projected k A b t s = A t * b s * (residual k (t-s) + jump t s) := by
  rw [projected,step_split]
  rfl

/-- Uniform Hilbert-Schmidt row bound for the paired steps. -/
theorem step_row {b : ℝ → ℝ} {θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (hm : Measurable b) (hb : ∀ s, ‖b s‖ ≤ C * exp (θ * max (-s) 0)) (t A : ℝ) :
    Integrable (fun s => (A * b s * jump t s)^2) ∧
    (∫ s, (A * b s * jump t s)^2) ≤ |t| * A^2 * C^2 * exp (2*θ*max (-t) 0) := by
  let D := A^2 * C^2 * exp (2*θ*max (-t) 0)
  let F := (strip t).indicator (fun _ => D)
  have hf : Integrable F :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have h (s : ℝ) : (A * b s * jump t s)^2 ≤ F s := by
    rw [mul_pow,mul_pow,show jump t s ^ 2 = _ from step_sq t s]
    by_cases hs : s ∈ Ioc (min t 0) (max t 0)
    · rw [ite_eq_left hs, mul_one,show F s = D from indicator_of_mem hs _]
      have est := (hb s).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (strip_le hs) hθ)) hC)
      have sq := pow_le_pow_left₀ (norm_nonneg _) est 2
      rw [Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul] at sq
      norm_num at sq
      dsimp [D]
      rw [mul_assoc (2:ℝ),mul_assoc (A^2)]
      exact mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    · rw [ite_eq_right hs,mul_zero,show F s = 0 from indicator_of_notMem hs _]
  have jm : Measurable (jump t) :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  have i : Integrable (fun s => (A * b s * jump t s)^2) :=
    hf.mono' (by fun_prop) (ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h s)
  refine ⟨i,(integral_mono i hf h).trans_eq ?_⟩
  unfold F
  rw [integral_indicator (show MeasurableSet (strip t) from measurableSet_Ioc), setIntegral_const, smul_eq_mul, strip_size]
  unfold D
  ring

abbrev Line := Riesz.L2 (volume : Measure ℝ)
abbrev Op := Line →L[ℝ] Line
abbrev Kernel := ℝ → ℝ → ℝ

section Approximation
variable {T S : Op} {K J : Kernel}

/-- Schur on the discarded part. Both constants are the same lag integral. -/
private theorem schur_lag {w : ℝ → ℝ} (hw : Integrable w)
    (hm : Measurable (Function.uncurry K))
    (le : ∀ t s, ‖K t s‖ ≤ ‖w (t-s)‖) :
    ∃ T : Op, Riesz.Represents T K ∧ ‖T‖ ≤ ∫ t, ‖w t‖ := by
  let c := ∫ t, ‖w t‖
  have hc : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  have e := ofReal_integral_norm_eq_lintegral_enorm hw
  have a (t : ℝ) : (∫⁻ s, ‖K t s‖ₑ) ≤ ENNReal.ofReal c := by
    rw [show ENNReal.ofReal c = _ from e, ← lintegral_sub_left_eq_self (fun z => ‖w z‖ₑ) t]
    exact lintegral_mono fun s => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (le t s)
  have b (s : ℝ) : (∫⁻ t, ‖K t s‖ₑ) ≤ ENNReal.ofReal c := by
    rw [show ENNReal.ofReal c = _ from e, ← lintegral_sub_right_eq_self (fun z => ‖w z‖ₑ) s]
    exact lintegral_mono fun t => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (le t s)
  have repr := Compactness.schurOp_representsGen hm.aestronglyMeasurable
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ae_of_all volume a) (ae_of_all volume b)
  refine ⟨_,repr,?_⟩
  exact (Compactness.norm_schurOp_le _ _ _ _ _).trans_eq (by
    rw [ENNReal.toReal_ofReal hc, ← sq, Real.sqrt_sq hc])

private theorem hs_bound (hT : Riesz.Represents T K)
    (h : MemLp (Function.uncurry K) 2 ((volume : Measure ℝ).prod volume)) :
    ‖T‖ ^ 2 ≤ ∫ p, (K p.1 p.2)^2 ∂((volume : Measure ℝ).prod volume) := by
  have eq : T = Scout3HS.L2KernelOp h :=
    Compactness.representsGen_eq hT (Scout3HS.compact_represents h).2
  rw [eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Scout3HS.norm_L2KernelOp_le h) 2).trans_eq ?_
  rw [Scout3HS.norm_sq_eq_integral]
  exact integral_congr_ae (h.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)

/-- The lag weight is integrable, possibly unbounded at zero.
The square-integrable factor is only on the output variable. -/
structure Envelope where
  E : ℝ → ℝ
  w : ℝ → ℝ
  C : ℝ
  nn : ∀ t, 0 ≤ E t
  bound : ∀ t, E t ≤ C
  lag : ∀ z, 0 ≤ w z
  em : Measurable E
  wm : Measurable w
  ei : Integrable (fun t => E t ^ 2)
  si : Integrable (fun t => E t ^ 2 * |t|)
  wi : Integrable w

def Dominated (d : Envelope) (K : Kernel) : Prop :=
  Measurable (Function.uncurry K) ∧
    ∀ t s, ‖K t s‖ ≤ d.E t * (d.w (t-s) + ‖jump t s‖)

private def cap (d : Envelope) (N : ℕ) (K : Kernel) (t s : ℝ) :=
  if d.w (t-s) ≤ N then K t s else 0

private def excess (d : Envelope) (N : ℕ) (z : ℝ) :=
  if d.w z ≤ N then 0 else 2*d.C*d.w z

private theorem excess_limit (d : Envelope) :
    Tendsto (fun N => ∫ z, ‖excess d N z‖) atTop (𝓝 0) := by
  have h : ∀ N, Measurable (excess d N) := fun N => Measurable.ite
    (measurableSet_le d.wm measurable_const) measurable_const (measurable_const.mul d.wm)
  have lim : ∀ z, Tendsto (fun N => ‖excess d N z‖) atTop (𝓝 (0:ℝ)) := by
    intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d.w z))]
      with n hn
    simp [excess,hn]
  have e := tendsto_integral_of_dominated_convergence (F := fun N z => ‖excess d N z‖)
    (f := fun _ => (0:ℝ)) _ (fun N => (h N).norm.aestronglyMeasurable)
    (d.wi.const_mul (2*d.C)).norm (fun N => ae_of_all _ fun z => by
      rw [norm_norm]; unfold excess; split <;> simp; positivity) (ae_of_all _ lim)
  simpa using e

private theorem cap_error (d : Envelope) (N : ℕ) (hn : 1 ≤ (N : ℝ)) (hK : Dominated d K) :
    ∃ R : Op, Riesz.Represents R (fun t s => K t s - cap d N K t s) ∧
      ‖R‖ ≤ ∫ z, ‖excess d N z‖ := by
  have he : Measurable (excess d N) := Measurable.ite (measurableSet_le d.wm measurable_const)
    measurable_const (measurable_const.mul d.wm)
  have ei : Integrable (excess d N) := (d.wi.const_mul (2*d.C)).norm.mono'
    he.aestronglyMeasurable (ae_of_all _ fun z => by unfold excess; split <;> simp; positivity)
  have hm : Measurable (Function.uncurry (cap d N K)) :=
    Measurable.ite (measurableSet_le (d.wm.comp (measurable_fst.sub measurable_snd))
      measurable_const) hK.1 measurable_const
  refine schur_lag (K := fun x y => K x y - cap d N K x y) ei (hK.1.sub hm) (fun t s => ?_)
  unfold cap excess
  split
  · simp
  · rename_i h
    rw [sub_zero]
    have jl : ‖jump t s‖ ≤ d.w (t-s) := by
      rw [jump_abs]
      have e := hn.trans (not_le.mp h).le
      by_cases hs : s ∈ strip t
      · rw [indicator_of_mem hs]; exact e
      · rw [indicator_of_notMem hs]; exact d.lag _
    refine (hK.2 _ _).trans ?_
    calc
      _ ≤ d.E t * (d.w (t-s) + d.w (t-s)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl jl) (d.nn t)
      _ ≤ d.C * (d.w (t-s) + d.w (t-s)) :=
        mul_le_mul_of_nonneg_right (d.bound t) (add_nonneg (d.lag _) (d.lag _))
      _ = 2 * d.C * d.w (t-s) := by ring
      _ ≤ _ := le_abs_self _

private theorem cap_norm (d : Envelope) (N : ℕ) (hn : 1 ≤ (N : ℝ)) (hK : Dominated d K)
    (hT : Riesz.Represents T K) (hS : Riesz.Represents S (cap d N K)) :
    ‖T-S‖ ≤ ∫ z, ‖excess d N z‖ := by
  obtain ⟨R,rep,b⟩ := cap_error d N hn hK
  have e : T - S = R := Compactness.representsGen_eq (Compactness.representsGen_sub hT hS) rep
  rwa [e]

private def major (d : Envelope) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  2 * d.E p.1 ^ 2 * ((N:ℝ) * d.w (p.1-p.2) + ‖jump p.1 p.2‖)

private theorem major_int (d : Envelope) (N : ℕ) :
    Integrable (major d N) ((volume : Measure ℝ).prod volume) := by
  have jm : Measurable (fun p : ℝ × ℝ => jump p.1 p.2) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_const)
  have hm : Measurable (major d N) := by
    have em := d.em
    have wm := d.wm
    unfold major
    exact (measurable_const.mul ((em.comp measurable_fst).pow_const _)).mul
      ((measurable_const.mul (wm.comp (measurable_fst.sub measurable_snd))).add jm.norm)
  have j (t : ℝ) : Integrable (fun s => ‖jump t s‖) := by
    simp_rw [jump_abs]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have w (t : ℝ) : Integrable (fun s => (N:ℝ) * d.w (t-s)) :=
    (d.wi.comp_sub_left t).const_mul _
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun t => ((w t).add (j t)).const_mul (2*d.E t ^ 2)), ?_⟩
  refine (((d.ei.mul_const ((N:ℝ) * ∫ x, d.w x)).add d.si).const_mul 2).congr
    (ae_of_all _ fun t => ?_)
  have nn (s : ℝ) : 0 ≤ major d N (t,s) := by
    unfold major
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (by positivity) (d.lag _)) (norm_nonneg _))
  dsimp only [Pi.add_apply]
  simp_rw [Real.norm_of_nonneg (nn _)]
  unfold major
  dsimp only
  rw [integral_const_mul,integral_add (w t) (j t),integral_const_mul,
    integral_sub_left_eq_self d.w volume t]
  simp_rw [jump_abs]
  rw [integral_indicator (show MeasurableSet (strip t) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul,strip_size]
  ring

private theorem cap_meas {d : Envelope} (hk : Dominated d K) (N : ℕ) :
    Measurable (Function.uncurry (cap d N K)) :=
  Measurable.ite (measurableSet_le (d.wm.comp (measurable_fst.sub measurable_snd))
    measurable_const) hk.1 measurable_const

private theorem cap_major {d : Envelope} (hk : Dominated d K) (N : ℕ) (t s : ℝ) :
    (cap d N K t s)^2 ≤ major d N (t,s) := by
  have hw := d.lag (t-s)
  have hj : ‖jump t s‖ ≤ 1 := by
    rw [jump_abs]
    by_cases h : s ∈ strip t
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; norm_num
  unfold cap major
  dsimp only
  split
  · rename_i h
    have h1 := mul_le_mul_of_nonneg_right h hw
    have h2 := mul_le_mul_of_nonneg_right hj (norm_nonneg (jump t s))
    have b := pow_le_pow_left₀ (norm_nonneg _) (hk.2 t s) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at b
    refine b.trans ?_
    rw [mul_assoc, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d.w (t-s) - ‖jump t s‖)])
      (sq_nonneg _)
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

private theorem cap_mem {d : Envelope} (hk : Dominated d K) (N : ℕ) :
    MemLp (Function.uncurry (cap d N K)) 2 ((volume : Measure ℝ).prod volume) := by
  have m := (cap_meas hk N).aestronglyMeasurable (μ := (volume : Measure ℝ).prod volume)
  refine (memLp_two_iff_integrable_sq m).mpr
    ((major_int d N).mono' (((cap_meas hk N).pow_const (2:ℕ)).aestronglyMeasurable) (ae_of_all _ fun p => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact cap_major hk N p.1 p.2

private def approx {d : Envelope} (hk : Dominated d K) (N : ℕ) : Op :=
  Scout3HS.L2KernelOp (cap_mem hk N)

private theorem approx_repr {d : Envelope} (hk : Dominated d K) (N : ℕ) :
    Riesz.Represents (approx hk N) (cap d N K) :=
  (Scout3HS.compact_represents (cap_mem hk N)).2

/-- Construct the full projected kernel operator by adding a Schur tail to
a Hilbert-Schmidt part. No operator realization is needed as input. -/
theorem Dominated.exists_operator {d : Envelope} (hk : Dominated d K) :
    ∃ T : Op, Riesz.Represents T K := by
  obtain ⟨R,hr,_⟩ := cap_error d 1 (by norm_num) hk
  have h := Compactness.representsGen_add hr (approx_repr hk 1)
  simp only [sub_add_cancel] at h
  exact ⟨_,h⟩

def Dominated.operator {d : Envelope} (hk : Dominated d K) : Op :=
  hk.exists_operator.choose

theorem Dominated.representation {d : Envelope} (hk : Dominated d K) :
    Riesz.Represents hk.operator K :=
  hk.exists_operator.choose_spec

private theorem capped_limit {d : Envelope} {U : ℕ → Kernel} (h : ∀ j, Dominated d (U j))
    (hk : Dominated d K) (l : ∀ t s, Tendsto (fun j => U j t s) atTop (𝓝 (K t s))) (N : ℕ) :
    Tendsto (fun j => approx (h j) N) atTop (𝓝 (approx hk N)) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let F (j : ℕ) (p : ℝ × ℝ) := cap d N (U j) p.1 p.2 - cap d N K p.1 p.2
  have mem (j) : MemLp (F j) 2 μ := (cap_mem (h j) N).sub (cap_mem hk N)
  have z : Tendsto (fun j => ∫ p, (F j p)^2 ∂μ) atTop (𝓝 0) := by
    have lim (p : ℝ × ℝ) : Tendsto (fun j => (F j p)^2) atTop (𝓝 (0:ℝ)) := by
      have e : Tendsto (fun j => cap d N (U j) p.1 p.2) atTop (𝓝 (cap d N K p.1 p.2)) := by
        unfold cap
        by_cases hh : d.w (p.1-p.2) ≤ N
        · simpa only [hh,↓reduceIte] using l p.1 p.2
        · simp only [hh,↓reduceIte]; exact tendsto_const_nhds
      simpa [F] using (e.sub_const (cap d N K p.1 p.2)).pow 2
    have bound (j) (p : ℝ × ℝ) : ‖(F j p)^2‖ ≤ 4 * major d N p := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rcases p with ⟨t,s⟩
      dsimp [F]
      nlinarith [cap_major hk N t s,cap_major (h j) N t s,
        sq_nonneg (cap d N (U j) t s + cap d N K t s)]
    have e := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun j p => (F j p)^2)
      (f := fun _ => (0:ℝ)) _ (fun j => (mem j).integrable_sq.aestronglyMeasurable)
      ((major_int d N).const_mul 4) (fun j => ae_of_all _ (bound j)) (ae_of_all _ lim)
    simpa using e
  rw [tendsto_iff_dist_tendsto_zero]
  have e := z.sqrt
  rw [Real.sqrt_zero] at e
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) e
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (hs_bound (Compactness.representsGen_sub (approx_repr (h j) N) (approx_repr hk N)) (mem j))

/-- An integrable tilted lag may have a singularity. Truncate by *height*
of its majorant. The discarded rows and columns cost at most twice its
L¹ excess times the row bound. At fixed height the paired steps and the
remaining lag are jointly Hilbert-Schmidt. -/
theorem envelope_limit {d : Envelope} {U : ℕ → Kernel} {V : ℕ → Op}
    (h : ∀ j, Dominated d (U j)) (hk : Dominated d K)
    (v : ∀ j, Riesz.Represents (V j) (U j)) (t : Riesz.Represents T K)
    (l : ∀ x y, Tendsto (fun j => U j x y) atTop (𝓝 (K x y))) :
    Tendsto V atTop (𝓝 T) ∧ IsCompactOperator T := by
  have hn : ∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have c (N : ℕ) (hN : 1 ≤ (N:ℝ)) := cap_norm d N hN hk t (approx_repr hk N)
  have z : Tendsto (approx hk) atTop (𝓝 T) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (excess_limit d)
    filter_upwards [hn] with N hN
    rw [dist_comm,dist_eq_norm]
    exact c N hN
  refine ⟨Metric.tendsto_nhds.mpr ?_, isClosed_setOfPred_isCompactOperator.mem_of_tendsto
    z (Eventually.of_forall fun N => (Scout3HS.compact_represents (cap_mem hk N)).1)⟩
  intro ε hε
  obtain ⟨N,hN,b⟩ := (hn.and ((excess_limit d).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
  filter_upwards [Metric.tendsto_nhds.mp (capped_limit h hk l N) (ε/3) (by positivity)] with j hj
  have e₁ : dist (V j) (approx (h j) N) ≤ ∫ z, ‖excess d N z‖ := by
    rw [dist_eq_norm]; exact cap_norm d N hN (h j) (v j) (approx_repr (h j) N)
  have e₂ : dist (approx hk N) T ≤ ∫ z, ‖excess d N z‖ := by
    rw [dist_comm,dist_eq_norm]; exact c N hN
  exact (dist_triangle4 (V j) (approx (h j) N) (approx hk N) T).trans_lt (by linarith)

end Approximation

/-- The tilt estimate also shows why the paired step uses the negative
part of the row variable only. -/
theorem projected_bound {k A b : ℝ → ℝ} {θ C : ℝ} (d : Envelope) (hC : 0 ≤ C)
    (hm : Measurable k) (ha : Measurable A) (hb : Measurable b) (hθ : 0 ≤ θ)
    (a : ∀ t, ‖A t‖ * (C * exp (θ * max (-t) 0)) ≤ d.E t)
    (b₀ : ∀ s, ‖b s‖ ≤ C * exp (θ * max (-s) 0))
    (w : ∀ z, exp (θ * max z 0) * ‖residual k z‖ ≤ d.w z) :
    Dominated d (projected k A b) := by
  constructor
  · have i : Measurable (fun p : ℝ × ℝ => if 0 < p.2 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        measurable_const measurable_const
    exact ((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
      ((hm.comp (measurable_fst.sub measurable_snd)).sub i)
  intro t s
  rw [projected_split, norm_mul,norm_mul,mul_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity :
    0 ≤ ‖A t‖ * ‖b s‖)).trans ?_
  rw [mul_add]
  apply add_le_add
  · have e : max (-s) 0 ≤ max (-t) 0 + max (t-s) 0 :=
      max_le (by linarith [le_max_left (-t) 0,le_max_left (t-s) 0])
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have z := (b₀ s).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e hθ)) hC)
    rw [mul_add, Real.exp_add, ← mul_assoc C] at z
    calc
      _ ≤ ‖A t‖ * (C * exp (θ * max (-t) 0) * exp (θ * max (t-s) 0)) * ‖residual k (t-s)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (norm_nonneg _)) (norm_nonneg _)
      _ ≤ d.E t * d.w (t-s) := by
        rw [← mul_assoc, mul_assoc (‖A t‖ * _)]
        exact mul_le_mul (a t) (w _) (by positivity) (d.nn _)
  · by_cases hs : s ∈ strip t
    · have z := (b₀ s).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (strip_le hs) hθ)) hC)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left z (norm_nonneg _)).trans (a t)) (norm_nonneg _)
    · rw [jump_abs,indicator_of_notMem hs,mul_zero,mul_zero]

/-! ## Direct summation of the repaired one-sided residual -/

section SeriesResidual
variable {n : ℕ} {α l θ : ℝ}

private theorem coefficient_ratio (n : ℕ) (α : ℝ) (j : ℕ) :
    Riesz.a_j n α (j+1) =
      Riesz.a_j n α j * ((((n:ℝ)-α)/2+j) / ((n:ℝ)/2+j)) *
        ((1-α/2+j) / (j+1)) := by
  unfold Riesz.a_j
  rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval,ascPochhammer_succ_eval,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,div_mul_div_comm,div_mul_div_comm]
  congr 1 <;> ring

/-- The second Pochhammer factor supplies a summable difference without
Stirling asymptotics. This estimates the integral even across the diagonal. -/
theorem coefficient_drop (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (j : ℕ) :
    α / 2 * (Riesz.a_j n α j / (j+1 : ℝ)) ≤
      Riesz.a_j n α j - Riesz.a_j n α (j+1) := by
  obtain ⟨ht,hn⟩ := lt_min_iff.mp ho
  have p := Riesz.a_pos hp ho j
  have a : 0 < (n:ℝ)/2 + j := by have := hp.trans hn; positivity
  have b : 0 < 1-α/2+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have e := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right p.le ((div_le_one a).mpr
      (show ((n:ℝ)-α)/2+j ≤ (n:ℝ)/2+j by linarith)))
    (div_pos b (show 0 < (j:ℝ)+1 by positivity)).le
  rw [coefficient_ratio]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left e (Riesz.a_j n α j))
  field_simp
  ring

theorem weighted_coefficients (hp : 0 < α) (ho : α < min 2 (n : ℝ)) :
    Summable fun j : ℕ => Riesz.a_j n α j / (j+1 : ℝ) := by
  refine summable_of_sum_range_le (c := 2/α)
    (fun j => div_nonneg (Riesz.a_pos hp ho j).le (by positivity)) fun m => ?_
  have h := Finset.sum_le_sum (s := Finset.range m)
    (fun j _ => coefficient_drop hp ho j)
  rw [Finset.sum_range_sub' (Riesz.a_j n α), Riesz.a_zero,← Finset.mul_sum] at h
  rw [le_div_iff₀ hp]
  linarith [Riesz.a_pos hp ho m]

private theorem exponential_family {a d : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hd : ∀ i, 0 < d i) (h : Summable fun i => a i/d i) :
    IntegrableOn (fun z : ℝ => ∑' j, a j * exp (-d j * z)) (Ioi 0) := by
  let F := fun j z => a j * exp (-d j * z)
  have i (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hd j)) 0).const_mul _
  have e (j : ℕ) : (∫ z in Ioi 0, F j z) = a j / d j := by
    rw [show F j = fun z => a j * exp (-d j*z) from rfl,integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (hd j)),mul_zero,exp_zero,neg_div_neg_eq]
    ring
  have s : Summable (fun j => ∫ z in Ioi 0, ‖F j z‖) := by
    have z (j : ℕ) (x : ℝ) : ‖F j x‖ = F j x :=
      Real.norm_of_nonneg (mul_pos (ha j) (exp_pos _)).le
    simp_rw [z,e]
    exact h
  have t := hasSum_integral_of_summable_integral_norm i s
  simp_rw [e] at t
  have r := (div_pos (ha 0) (hd 0)).trans_le
    (le_hasSum t 0 (fun j _ => (div_pos (ha j) (hd j)).le))
  exact Integrable.of_integral_ne_zero r.ne'

theorem seriesLag_measurable (n : ℕ) (α a b : ℝ) : Measurable (seriesLag n α a b) := by
  have m : Measurable (fun z => Riesz.omegaSer n α (exp (-|z|)) 1) := by
    simp only [Riesz.omegaSer,Real.one_rpow,one_mul]
    exact Measurable.tsum (fun j => by unfold Riesz.term; fun_prop)
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    ((show Measurable (fun z : ℝ => exp (-a * max z 0 - b * max (-z) 0)) by fun_prop).mul m)

private theorem series_right (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (ht : θ < l) :
    IntegrableOn (fun z => exp (θ*max z 0) * residual (seriesLag n α l 0) z) (Ioi 0) := by
  let c := min (l-θ) 2
  have hc : 0 < c := lt_min (sub_pos.mpr ht) (by norm_num)
  have d (j : ℕ) : 0 < l-θ+2*j := by have := sub_pos.mpr ht; positivity
  have s : Summable fun j : ℕ => Riesz.a_j n α j / (l-θ+2*j) := by
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (Riesz.a_pos hp ho j).le (d j).le)
      (fun j => ?_) ((weighted_coefficients hp ho).div_const c)
    rw [show Riesz.a_j n α j / (j+1 : ℝ) / c = Riesz.a_j n α j / (((j:ℝ)+1)*c) by field_simp]
    have h : ((j:ℝ)+1)*c ≤ l-θ+2*j := by
      have h₁ : c ≤ l-θ := min_le_left _ _
      have h₂ : c ≤ 2 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_le_div_of_nonneg_left (Riesz.a_pos hp ho j).le (by positivity) h
  refine (exponential_family (Riesz.a_pos hp ho) d s).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have h : 0 < z := hz
  simp only [residual,ite_eq_right h.not_gt,sub_zero,seriesLag,Compactness.cylG0,
    ite_eq_right h.ne',abs_of_pos h,max_eq_left h.le,zero_mul,Riesz.omegaSer,
    Real.one_rpow,one_mul,← mul_assoc]
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Riesz.term,div_one,← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_left_comm _ (Riesz.a_j n α j),← exp_add,← exp_add]
  congr 2
  ring

private theorem series_left (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (l θ : ℝ) :
    IntegrableOn (fun z => exp (θ*max z 0) * residual (seriesLag n α l 0) z) (Iio 0) := by
  have d (j : ℕ) : 0 < 2*((j:ℝ)+1) := by positivity
  have s : Summable fun j : ℕ => Riesz.a_j n α (j+1) / (2*((j:ℝ)+1)) := by
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (Riesz.a_pos hp ho _).le (d j).le)
      (fun j => ?_) (weighted_coefficients hp ho)
    have m := coefficient_drop hp ho j
    have p := Riesz.a_pos hp ho j
    have e : Riesz.a_j n α (j+1) ≤ Riesz.a_j n α j :=
      sub_nonneg.mp ((show (0:ℝ) ≤ α/2 * (Riesz.a_j n α j / (j+1 : ℝ)) by positivity).trans m)
    exact div_le_div₀ p.le e (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have i := exponential_family (fun j => Riesz.a_pos hp ho (j+1)) d s
  rw [← neg_zero (G := ℝ)] at i
  refine i.comp_neg_Iio.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
  have h : z < 0 := hz
  have p : exp z ∈ Ioo 0 1 := ⟨exp_pos _,exp_lt_one_iff.mpr h⟩
  simp only [residual,ite_eq_left h,seriesLag,Compactness.cylG0,
    ite_eq_right h.ne,abs_of_neg h,neg_neg,max_eq_right h.le,mul_zero,
    zero_mul,sub_zero,exp_zero,Riesz.omegaSer,Real.one_rpow,one_mul,
    (Riesz.series_summable hp ho.le p).tsum_eq_zero_add]
  have h0 : Riesz.term n α (exp z) 1 0 = 1 := by simp [Riesz.term]
  rw [h0, add_sub_cancel_left]
  refine tsum_congr fun j => ?_
  simp only [Riesz.term,div_one,← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]
  congr 2
  ring

/-- Only the negative half-line loses the constant mode. The weight on
positive lags is allowed up to any strict margin below l. -/
theorem residual_series_L1 (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (ht : θ < l) :
    Integrable (fun z => exp (θ*max z 0) * residual (seriesLag n α l 0) z) := by
  have i := (integrableOn_Iic_iff_integrableOn_Iio).mpr (series_left hp ho l θ)
  simpa only [Iic_union_Ioi,integrableOn_univ] using i.union (series_right hp ho ht)

end SeriesResidual

section LagEnvelope
variable {n : ℕ} {α l θ ρ σ C : ℝ}

private theorem residual_measurable {k : ℝ → ℝ} (h : Measurable k) :
    Measurable (residual k) :=
  h.sub (Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const)

/-- The error hypotheses of the mass identity for the actual lag. -/
theorem series_error (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (hl : 0 < l) :
    Integrable (residual (seriesLag n α l 0)) ∧ Measurable (residual (seriesLag n α l 0)) :=
  ⟨by simpa using residual_series_L1 hp ho hl,
    residual_measurable (seriesLag_measurable _ _ _ _)⟩

private theorem exp_row {a : ℝ} (ha : 0 < a) (C p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun t : ℝ => (C * exp (-a*|t|))^2 * |t|^p) := by
  let G := fun t : ℝ => (C * exp (-a*|t|))^2 * |t|^p
  have i : IntegrableOn G (Ioi 0) := by
    have j := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := 2*a)
      (by linarith) zero_lt_one (by positivity)
    refine (j.const_mul (C^2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    dsimp [G]
    rw [abs_of_pos ht,Real.rpow_one,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,
      show 2*(-a*t) = -(2*a)*t by ring]
    ring
  have j : IntegrableOn G (Iio 0) := by
    have h : IntegrableOn G (Ioi (-0)) := by simpa
    simpa [G] using h.comp_neg_Iio
  have k := (integrableOn_Iic_iff_integrableOn_Iio).mpr j
  simpa only [Iic_union_Ioi,integrableOn_univ] using k.union i

/-- The explicit integrable envelope for every pair of factors satisfying
the two exponential estimates in the projected chart. -/
def series_envelope (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ht : θ < l) (hρ : θ < ρ) (hσ : 0 < σ) (C : ℝ) : Envelope where
  E t := C^2 * exp (-min (ρ-θ) σ * |t|)
  w z := exp (θ*max z 0) * ‖residual (seriesLag n α l 0) z‖
  C := C^2
  nn _ := by positivity
  bound t := mul_le_of_le_one_right (sq_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (lt_min (sub_pos.mpr hρ) hσ).le) (abs_nonneg t)))
  lag _ := by positivity
  em := by fun_prop
  wm := (show Measurable (fun z => exp (θ*max z 0)) by fun_prop).mul
    (residual_measurable (seriesLag_measurable _ _ _ _)).norm
  ei := by simpa using exp_row (lt_min (sub_pos.mpr hρ) hσ) (C^2) 0 le_rfl
  si := by simpa using exp_row (lt_min (sub_pos.mpr hρ) hσ) (C^2) 1 zero_le_one
  wi := by
    have i := (residual_series_L1 hp ho ht).norm
    simp only [norm_mul,Real.norm_of_nonneg (exp_pos _).le] at i
    exact i

theorem series_projected (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (hθ : 0 ≤ θ) (ht : θ < l) (hρ : θ < ρ) (hσ : 0 < σ) (hC : 0 ≤ C)
    {A b : ℝ → ℝ} (ha : Measurable A) (hb : Measurable b)
    (xa : ∀ t, ‖A t‖ ≤ C * exp (-ρ * max (-t) 0 - σ * max t 0))
    (xb : ∀ s, ‖b s‖ ≤ C * exp (θ * max (-s) 0)) :
    Dominated (series_envelope hp ho ht hρ hσ C) (projected (seriesLag n α l 0) A b) := by
  refine projected_bound _ hC (seriesLag_measurable _ _ _ _) ha hb hθ ?_ xb (fun _ => le_rfl)
  intro t
  refine (mul_le_mul_of_nonneg_right (xa t) (by positivity :
    0 ≤ C * exp (θ * max (-t) 0))).trans ?_
  change _ ≤ C^2 * exp (-min (ρ-θ) σ * |t|)
  rw [mul_mul_mul_comm,← sq,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    nlinarith [min_le_right (ρ-θ) σ]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    nlinarith [min_le_left (ρ-θ) σ]

end LagEnvelope

open InnerProductSpace

/-- Orthogonal projection off the limiting square-root marginal. -/
def off (v : Line) : Op :=
  ContinuousLinearMap.id ℝ Line - (‖v‖^2)⁻¹ • rankOne ℝ v v

theorem off_self (v : Line) : off v v = 0 := by
  by_cases h : v = 0
  · simp [h]
  change v - (‖v‖^2)⁻¹ • (⟪v,v⟫ • v) = 0
  rw [real_inner_self_eq_norm_sq, smul_smul, inv_mul_cancel₀ (by positivity),one_smul,sub_self]

theorem off_cont {v : Line} (hv : v ≠ 0) : ContinuousAt off v := by
  have h : Continuous (fun x : Line => rankOne ℝ x x) := by
    let L : Line →L[ℝ] Line →L[ℝ] Op := rankOne ℝ
    exact L.continuous.clm_apply continuous_id
  exact continuousAt_const.sub
    (((continuousAt_id.norm.pow 2).inv₀ (by change ‖v‖ ^ 2 ≠ 0; positivity)).smul h.continuousAt)

/-- Hellinger estimate in the form needed to pass to the projected operators. -/
theorem root_marginal {v : ℕ → Line} {u : Line}
    (hv : ∀ j, ∀ᵐ x, 0 ≤ v j x) (hu : ∀ᵐ x, 0 ≤ u x)
    (he : Tendsto (fun j => ∫ x, |v j x ^ 2 - u x ^ 2|) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have z := he.sqrt
  rw [Real.sqrt_zero] at z
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) z
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [Riesz.sq_norm]
  refine integral_mono_ae (Lp.memLp _).integrable_sq
    (((Lp.memLp (v j)).integrable_sq.sub (Lp.memLp u).integrable_sq).abs) ?_
  filter_upwards [hv j,hu,Lp.coeFn_sub (v j) u] with x hx hy eq
  simp only [eq,Pi.sub_apply]
  rcases le_total (v j x) (u x) with h | h
  · nlinarith [neg_le_abs (v j x ^ 2 - u x ^ 2)]
  · nlinarith [le_abs_self (v j x ^ 2 - u x ^ 2)]

/-- The cost of changing wχ into χ, in the two separately controlled factors. -/
theorem correction_zero {x y : ℕ → Line} {ε : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ j, 0 < ε j) (hz : Tendsto ε atTop (𝓝 0))
    (hx : ∀ j, ‖x j‖ ≤ C * ε j) (hy : ∀ j, ‖y j‖ ≤ C / √(ε j)) :
    Tendsto (fun j => rankOne ℝ (x j) (y j)) atTop (𝓝 (0:Op)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have z := hz.sqrt.const_mul (C^2)
  rw [Real.sqrt_zero,mul_zero] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) z
  rw [norm_rankOne]
  have e := he j
  refine (mul_le_mul (hx j) (hy j) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  nlinarith only [congrArg (fun r => C^2 * r) (Real.sq_sqrt e.le)]

/-- Input to the projection already has the leading divergent column removed.
x ⊗ y is the cost of replacing wχ by χ. The scalar can in particular be
√(PQτ), independently of the exponential in b. -/
def projectedOp (a : ℝ) (v : Line) (T : Op) := a • (off v ∘L T)

theorem projected_limit {d : Envelope} {U : ℕ → Kernel} {K : Kernel}
    {V : ℕ → Op} {T : Op} {v x y : ℕ → Line} {u : Line}
    {a : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, Dominated d (U j)) (hk : Dominated d K)
    (r : ∀ j, Riesz.Represents (V j) (U j)) (t : Riesz.Represents T K)
    (l : ∀ s t, Tendsto (fun j => U j s t) atTop (𝓝 (K s t)))
    (hv : Tendsto v atTop (𝓝 u)) (hu : u ≠ 0) (ha : Tendsto a atTop (𝓝 c))
    (err : Tendsto (fun j => rankOne ℝ (x j) (y j)) atTop (𝓝 (0:Op))) :
    Tendsto (fun j => projectedOp (a j) (v j) (V j + rankOne ℝ (x j) (y j)))
      atTop (𝓝 (projectedOp c u T)) ∧ IsCompactOperator (projectedOp c u T) := by
  obtain ⟨lim,comp⟩ := envelope_limit h hk r t l
  have z := lim.add err
  rw [add_zero] at z
  have op := (off_cont hu).tendsto.comp hv
  have prod : Continuous (fun p : Op × Op => p.1 ∘L p.2) := by fun_prop
  exact ⟨ha.smul (prod.continuousAt.tendsto.comp (op.prodMk_nhds z)),
    (comp.clm_comp (off u)).smul c⟩

section PhysicalProjection

variable {C ρ σ : ℝ}

private theorem row_decay (hC : 0 ≤ C) {A : ℝ → ℝ}
    (ha : ∀ t, ‖A t‖ ≤ C * exp (-ρ * max (-t) 0 - σ * max t 0)) (t : ℝ) :
    ‖A t‖ ≤ C * exp (-min ρ σ * |t|) := by
  refine (ha t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    nlinarith [min_le_right ρ σ]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    nlinarith [min_le_left ρ σ]

private theorem line_bound {g F : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (hi : Integrable F) (hf : ∀ᵐ x, g x ^ 2 ≤ F x) :
    ∃ z : Line, z =ᵐ[volume] g ∧ ‖z‖ ^ 2 ≤ ∫ x, F x := by
  have i : Integrable (fun x => g x ^ 2) :=
    hi.mono' (hg.aemeasurable.pow_const (2:ℕ) |>.aestronglyMeasurable) (hf.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have m := (memLp_two_iff_integrable_sq hg).mpr i
  refine ⟨m.toLp g,m.coeFn_toLp,?_⟩
  rw [Riesz.sq_norm, integral_congr_ae (m.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)]
  exact integral_mono_ae i hi hf

/-- The actual correction factors belong to L². The first costs O(ε)
while the positive half of the second costs O(1/√ε). -/
theorem correction_bounds (hC : 0 ≤ C) (hd : 0 < ρ) :
    ∃ B ≥ 0, ∀ (ε : ℝ) (A w b : ℝ → ℝ) (v : Line), 0 < ε →
    Measurable A → Measurable b →
    (∀ t, ‖A t‖ ≤ C * exp (-ρ * |t|)) →
    (∀ t, ‖1 - w t‖ ≤ C * ε * (1 + |t|)) →
    (∀ s, 0 < s → ‖b s‖ ≤ C * exp (-(ε/2)*s)) →
    (∀ᵐ t, v t = A t * w t) →
    ∃ x y : Line, (∀ᵐ t, (x+v : Line) t = A t) ∧
      y =ᵐ[volume] (Ioi 0).indicator b ∧ ‖x‖ ≤ B * ε ∧ ‖y‖ ≤ B / √ε := by
  let R t := (C^2 * exp (-ρ * |t|))^2
  let F t := 2 * (R t + R t * |t|^2)
  have ir : Integrable R := by simpa [R] using exp_row hd (C^2) 0 le_rfl
  have it : Integrable (fun t => R t * |t|^2) := by
    simpa [R] using exp_row hd (C^2) 2 (by norm_num)
  have i : Integrable F := (ir.add it).const_mul 2
  let B := max C (√(∫ t, F t))
  refine ⟨B,hC.trans (le_max_left _ _),?_⟩
  intro ε A w b v he ma mb ha hw hb hv
  let g t := A t - v t
  have mg : AEStronglyMeasurable g volume := ma.aestronglyMeasurable.sub (Lp.memLp v).1
  have p : ∀ᵐ t, g t ^ 2 ≤ ε^2 * F t := by
    filter_upwards [hv] with t h
    have a : ‖g t‖ ≤ C * exp (-ρ*|t|) * (C*ε*(1+|t|)) := by
      rw [show g t = A t * (1-w t) by unfold g; rw [h]; ring,norm_mul]
      exact mul_le_mul (ha t) (hw t) (norm_nonneg _) (by positivity)
    have z := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [Real.norm_eq_abs,sq_abs] at z
    refine z.trans ?_
    have m := mul_nonneg (show 0 ≤ ε^2 * R t by unfold R; positivity) (sq_nonneg (1-|t|))
    dsimp [F,R] at m ⊢
    linarith only [m]
  obtain ⟨x,hx,px⟩ := line_bound mg (i.const_mul (ε^2)) p
  let S := (Ioi (0:ℝ)).indicator (fun s => C^2 * exp (-ε*s))
  have j : Integrable S := IntegrableOn.integrable_indicator
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).const_mul (C^2)) measurableSet_Ioi
  have q (s : ℝ) : ((Ioi (0:ℝ)).indicator b s)^2 ≤ S s := by
    by_cases h : 0 < s
    · simp only [S,indicator_of_mem (mem_Ioi.mpr h)]
      have z := pow_le_pow_left₀ (norm_nonneg _) (hb s h) 2
      rw [Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,show 2*(-(ε/2)*s) = -ε*s by ring] at z
      exact z
    · simp [S,indicator_of_notMem (mt mem_Ioi.mp h)]
  obtain ⟨y,hy,py⟩ := line_bound (mb.indicator measurableSet_Ioi).aestronglyMeasurable j
    (ae_of_all _ q)
  refine ⟨x,y,?_,hy,?_,?_⟩
  · filter_upwards [hx,Lp.coeFn_add x v] with t h e
    rw [e,Pi.add_apply,h]
    exact sub_add_cancel _ _
  · rw [integral_const_mul] at px
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C _) he.le)
    exact (Real.le_sqrt_of_sq_le px).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq he.le,mul_comm])
  · unfold S at py
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr he),mul_zero,exp_zero,neg_div_neg_eq,
      ← mul_div_assoc,mul_one] at py
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    exact (Real.le_sqrt_of_sq_le py).trans_eq (by rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hC])

end PhysicalProjection

private theorem strong_rows {a C : ℝ} (ha : 0 < a)
    {v : ℕ → Line} {u : Line} {A : ℕ → ℝ → ℝ} {A₀ : ℝ → ℝ}
    (eq : ∀ j, v j =ᵐ[volume] A j) (eq₀ : u =ᵐ[volume] A₀)
    (hm : ∀ j, Measurable (A j)) (hm₀ : Measurable A₀)
    (b : ∀ j t, ‖A j t‖ ≤ C * exp (-a * |t|))
    (h : ∀ t, Tendsto (fun j => A j t) atTop (𝓝 (A₀ t))) :
    Tendsto v atTop (𝓝 u) := by
  have b₀ (t : ℝ) := le_of_tendsto (h t).norm (Eventually.of_forall fun j => b j t)
  let H (t : ℝ) := (2*C*exp (-a*|t|))^2
  have i : Integrable H := by simpa [H] using exp_row ha (2*C) 0 le_rfl
  have l : Tendsto (fun j => ∫ t, (A j t-A₀ t)^2) atTop (𝓝 0) := by
    have p (j : ℕ) : ∀ᵐ t, ‖(A j t-A₀ t)^2‖ ≤ H t := by
      refine ae_of_all _ fun t => ?_
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add (b j t) (b₀ t)).trans_eq (by ring))
    have z (t : ℝ) : Tendsto (fun j => (A j t-A₀ t)^2) atTop (𝓝 0) := by
      simpa using ((h t).sub_const (A₀ t)).pow 2
    simpa using tendsto_integral_of_dominated_convergence (F := fun j t => (A j t-A₀ t)^2)
      (f := fun _ => (0:ℝ)) H (fun j => by have := hm j; fun_prop) i p (ae_of_all _ z)
  rw [tendsto_iff_dist_tendsto_zero]
  have e := l.sqrt
  rw [Real.sqrt_zero] at e
  refine e.congr (fun j => ?_)
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v j - u)), Riesz.sq_norm]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [eq j,eq₀,Lp.coeFn_sub (v j) u] with t h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂]

private theorem step_correction {A b : ℝ → ℝ} {z y : Line}
    (hz : z =ᵐ[volume] A) (hy : y =ᵐ[volume] (Ioi 0).indicator b) :
    Riesz.Represents (rankOne ℝ z y)
      (fun t s => A t * b s * (if 0 < s then 1 else 0)) := by
  intro u
  change ∀ᵐ t, _ ∧ (⟪y,u⟫ • z : Line) t = _
  filter_upwards [hz,Lp.coeFn_smul (⟪y,u⟫ : ℝ) z] with t ht e
  have i : Integrable (fun s => ⟪y s,u s⟫) := MeasureTheory.L2.integrable_inner y u
  have j : (fun s => A t * b s * (if 0 < s then 1 else 0) * u s) =ᵐ[volume]
      fun s => A t * ⟪y s,u s⟫ := by
    filter_upwards [hy] with s hs
    simp only [Real.inner_apply,hs,indicator_apply,mem_Ioi]
    split_ifs <;> ring
  refine ⟨(i.const_mul (A t)).congr j.symm,?_⟩
  rw [e,Pi.smul_apply,smul_eq_mul,ht,integral_congr_ae j,integral_const_mul,
    MeasureTheory.L2.inner_def,mul_comm]

private theorem raw_to_projected {k A b : ℝ → ℝ} {v x y : Line} {P : Op}
    (hP : Riesz.Represents P (projected k A b))
    (hx : (x+v : Line) =ᵐ[volume] A) (hy : y =ᵐ[volume] (Ioi 0).indicator b) (a : ℝ) :
    Riesz.Represents (P + rankOne ℝ (x+v) y) (fun t s => A t * b s * k (t-s)) ∧
    projectedOp a v (P + rankOne ℝ (x+v) y) = projectedOp a v (P + rankOne ℝ x y) := by
  constructor
  · have h := Compactness.representsGen_add hP (step_correction hx hy)
    have e : (fun t s => projected k A b t s + A t * b s * (if 0 < s then 1 else 0)) =
        fun t s => A t * b s * k (t-s) := by
      funext t s
      unfold projected
      ring
    rw [e] at h
    exact h
  · ext1 w
    change a • off v (P w + ⟪y,w⟫ • (x+v)) = a • off v (P w + ⟪y,w⟫ • x)
    rw [smul_add,map_add,map_add,map_smul,map_smul,off_self,smul_zero,add_zero,map_add,map_smul]

/-- The repaired projected norm limit, now for the actual uncentered
finite kernels. The limiting operator is built only from the paired
steps and the one-sided lag. In particular there is no unprojected
infinite-measure operator hypothesis. -/
theorem series_projection_limit {n : ℕ} {α l θ ρ σ C c : ℝ}
    (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (hθ : 0 ≤ θ)
    (ht : θ < l) (hρ : θ < ρ) (hσ : 0 < σ) (hC : 0 ≤ C)
    {A b w : ℕ → ℝ → ℝ} {A₀ b₀ : ℝ → ℝ} {v : ℕ → Line} {u : Line}
    {ε a : ℕ → ℝ} (he : ∀ j, 0 < ε j) (hz : Tendsto ε atTop (𝓝 0))
    (scale : Tendsto a atTop (𝓝 c))
    (ma : ∀ j, Measurable (A j)) (mb : ∀ j, Measurable (b j))
    (rows : ∀ t, Tendsto (fun j => A j t) atTop (𝓝 (A₀ t)))
    (cols : ∀ s, Tendsto (fun j => b j s) atTop (𝓝 (b₀ s)))
    (xa : ∀ j t, ‖A j t‖ ≤ C * exp (-ρ * max (-t) 0 - σ * max t 0))
    (xb : ∀ j s, ‖b j s‖ ≤ C * exp (θ * max (-s) 0 - ε j/2 * max s 0))
    (hw : ∀ j t, ‖1 - w j t‖ ≤ C * ε j * (1 + |t|))
    (hv : ∀ j, ∀ᵐ t, v j t = A j t * w j t) (hu : u =ᵐ[volume] A₀) (nu : u ≠ 0) :
    let k := seriesLag n α l 0
    ∃ (N : ℕ → Op) (T : Op),
      (∀ j, Riesz.Represents (N j) (fun t s => A j t * b j s * k (t-s))) ∧
      Riesz.Represents T (projected k A₀ b₀) ∧ IsCompactOperator T ∧
      Tendsto (fun j => projectedOp (a j) (v j) (N j)) atTop (𝓝 (projectedOp c u T)) ∧
      IsCompactOperator (projectedOp c u T) := by
  intro k
  have hd := lt_min (hθ.trans_lt hρ) hσ
  have hA j := row_decay hC (xa j)
  have right_tail (j : ℕ) (s : ℝ) (hs : 0 < s) : ‖b j s‖ ≤ C * exp (-(ε j/2)*s) := by
    simpa only [max_eq_left hs.le,max_eq_right (neg_nonpos.mpr hs.le),mul_zero,
      zero_sub,neg_mul] using xb j s
  obtain ⟨B,hB,corr⟩ := correction_bounds hC hd
  choose x y hxy using fun j => corr (ε j) (A j) (w j) (b j) (v j) (he j)
    (ma j) (mb j) (hA j) (hw j) (right_tail j) (hv j)
  have sx (j) := (hxy j).2.2.1
  have sy (j) := (hxy j).2.2.2
  have hx : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) sx (by simpa using hz.const_mul B)
  have ma₀ : Measurable A₀ :=
    measurable_of_tendsto_metrizable ma (tendsto_pi_nhds.mpr rows)
  have mb₀ : Measurable b₀ :=
    measurable_of_tendsto_metrizable mb (tendsto_pi_nhds.mpr cols)
  have ts : Tendsto (fun j => x j + v j) atTop (𝓝 u) :=
    strong_rows hd (fun j => (hxy j).1) hu ma ma₀ hA rows
  have tv : Tendsto v atTop (𝓝 u) := by simpa using ts.sub hx
  have b' (j s) : ‖b j s‖ ≤ C * exp (θ * max (-s) 0) := by
    have p := he j
    refine (xb j s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
    exact sub_le_self _ (mul_nonneg (by positivity) (le_max_right _ _))
  have mj (j) := series_projected hp ho hθ ht hρ hσ hC (ma j) (mb j) (xa j) (b' j)
  have m := series_projected hp ho hθ ht hρ hσ hC ma₀ mb₀
    (fun t => le_of_tendsto (rows t).norm (Eventually.of_forall fun j => xa j t))
    (fun s => le_of_tendsto (cols s).norm (Eventually.of_forall fun j => b' j s))
  let N := fun j => (mj j).operator + rankOne ℝ (x j + v j) (y j)
  have rep (j) := raw_to_projected (mj j).representation (x := x j) (v := v j)
    (hxy j).1 (hxy j).2.1 (a j)
  have lim (t s) : Tendsto (fun j => projected k (A j) (b j) t s)
      atTop (𝓝 (projected k A₀ b₀ t s)) := ((rows t).mul (cols s)).mul_const _
  have lr := fun j => (mj j).representation
  have comp := (envelope_limit mj m lr m.representation lim).2
  obtain ⟨t,d⟩ := projected_limit mj m lr m.representation lim tv nu scale
    (correction_zero hB he hz sx sy)
  exact ⟨N,m.operator,fun j => (rep j).1,m.representation,comp,
    t.congr (fun j => (rep j).2.symm),d⟩

/-- Log profiles on an extracted subsequence. The series lag, exponential
bounds and pointwise limits give the operators and their norm convergence.
The coordinate maps are fixed along the subsequence. -/
structure ProjectedFamily (μ η : Measure ℝ) (n : ℕ) (α : ℝ) where
  toLine : Riesz.L2 η →L[ℝ] Line
  fromLine : Line →L[ℝ] Riesz.L2 μ
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  A : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  w : ℕ → ℝ → ℝ
  A₀ : ℝ → ℝ
  b₀ : ℝ → ℝ
  v : ℕ → Line
  u : Line
  nz : u ≠ 0
  root : ∀ j, ∀ᵐ t, v j t = A j t * w j t
  root₀ : u =ᵐ[volume] A₀
  ma : ∀ j, Measurable (A j)
  mb : ∀ j, Measurable (b j)
  rows : ∀ t, Tendsto (fun j => A j t) atTop (𝓝 (A₀ t))
  cols : ∀ s, Tendsto (fun j => b j s) atTop (𝓝 (b₀ s))
  ε : ℕ → ℝ
  eps : ∀ j, 0 < ε j
  zero : Tendsto ε atTop (𝓝 0)
  decay : ∃ σ > 0, ∃ C ≥ 0,
    (∀ j t, ‖A j t‖ ≤ C * exp (-((n:ℝ)/2) * max (-t) 0 - σ * max t 0)) ∧
    (∀ j s, ‖b j s‖ ≤ C * exp (max ((n:ℝ)/2-α) 0 * max (-s) 0 - ε j/2 * max s 0)) ∧
    (∀ j t, ‖1-w j t‖ ≤ C * ε j * (1+|t|))
  a : ℕ → ℝ
  c : ℝ
  cpos : 0 < c
  scale : Tendsto a atTop (𝓝 c)

section Lift
variable {μ η : Measure ℝ} {n : ℕ} {α : ℝ}

theorem ProjectedFamily.available (F : ProjectedFamily μ η n α) :
    let k := seriesLag n α ((n:ℝ)-α) 0
    ∃ (N : ℕ → Op) (T : Op),
      (∀ j, Riesz.Represents (N j) (fun t s => F.A j t * F.b j s * k (t-s))) ∧
      Riesz.Represents T (projected k F.A₀ F.b₀) ∧ IsCompactOperator T ∧
      Tendsto (fun j => projectedOp (F.a j) (F.v j) (N j)) atTop (𝓝 (projectedOp F.c F.u T)) ∧
      IsCompactOperator (projectedOp F.c F.u T) := by
  obtain ⟨σ,hσ,C,hC,a,b,w⟩ := F.decay
  have hn := (lt_min_iff.mp F.ho).2
  have hp := F.hp
  have h : max ((n:ℝ)/2-α) 0 < (n:ℝ)-α := max_lt (by linarith) (by linarith)
  have k : max ((n:ℝ)/2-α) 0 < (n:ℝ)/2 := max_lt (by linarith) (by linarith)
  exact series_projection_limit hp F.ho (le_max_right _ _) h k hσ hC F.eps F.zero F.scale
    F.ma F.mb F.rows F.cols a b w F.root F.root₀ F.nz

def ProjectedFamily.raw (F : ProjectedFamily μ η n α) := F.available.choose

def ProjectedFamily.paired (F : ProjectedFamily μ η n α) := F.available.choose_spec.choose

theorem ProjectedFamily.kernels (F : ProjectedFamily μ η n α) :
    let k := seriesLag n α ((n:ℝ)-α) 0
    (∀ j, Riesz.Represents (F.raw j) (fun t s => F.A j t * F.b j s * k (t-s))) ∧
      Riesz.Represents F.paired (projected k F.A₀ F.b₀) ∧ IsCompactOperator F.paired := by
  obtain ⟨h,k,c,_⟩ := F.available.choose_spec.choose_spec
  exact ⟨h,k,c⟩

def ProjectedFamily.seq (F : ProjectedFamily μ η n α) (j : ℕ) :=
  F.fromLine ∘L projectedOp (F.a j) (F.v j) (F.raw j) ∘L F.toLine

def ProjectedFamily.limitOp (F : ProjectedFamily μ η n α) :=
  F.fromLine ∘L projectedOp F.c F.u F.paired ∘L F.toLine

theorem ProjectedFamily.convergence (F : ProjectedFamily μ η n α) :
    Tendsto F.seq atTop (𝓝 F.limitOp) ∧ IsCompactOperator F.limitOp := by
  obtain ⟨_,_,_,ht,hc⟩ := F.available.choose_spec.choose_spec
  have tr : Continuous (fun S : Op => F.fromLine ∘L S ∘L F.toLine) := by fun_prop
  exact ⟨tr.continuousAt.tendsto.comp ht, (hc.comp_clm F.toLine).clm_comp F.fromLine⟩

end Lift

/-! ## The spherical kernel at the infinite marginal -/
open Hardy

/-- The endpoint requires strict growth of the unnormalised mean.
In the series case both order inequalities must be strict. -/
def subcritical : Global.SphericalMean → Prop
  | .rays _ _ => True
  | .polar _ α _ _ => α < 2
  | .series m α _ _ => α < min 2 (m : ℝ)

def sphere (Ω : Global.SphericalMean) (r s : ℝ) :=
  if r < s then Ω.value r s else Ω.value s r

def endpointKernel (Ω : Global.SphericalMean) (V : ℝ → ℝ) (r s : ℝ) :=
  sphere Ω r s / V s

/-- Strict subharmonicity supplies the missing first denominator. Only
weak decrease is needed of the potential in the other variable. -/
theorem normalized_smaller {Ω : Global.SphericalMean} {V : ℝ → ℝ}
    (ho : subcritical Ω) (hv : ∀ y, 0 < y → 0 < V y) (hd : AntitoneOn V (Ioi 0)) :
    Riesz.Smaller (endpointKernel Ω V) ∧
      Riesz.Smaller (Function.swap (endpointKernel Ω V)) := by
  have mono (y : ℝ) : StrictMonoOn (fun x => Ω.value x y) (Ioo 0 y) := by
    cases Ω with
    | rays _ hl => exact Riesz.omegaOne_strictMonoOn hl y
    | polar m α _ _ => exact Riesz.angular_strictMonoOn m (α := α) ho y
    | series m α hα _ => exact Riesz.omega_strictMonoOn (n := m) hα ho y
  constructor
  · intro y hy x hx z hz h
    simp only [endpointKernel, sphere, ite_eq_left hx.2, ite_eq_left hz.2]
    exact div_lt_div_of_pos_right (mono y hx hz h) (hv y hy)
  · intro y _ x hx z hz h
    simp only [Function.swap, endpointKernel, sphere, ite_eq_right (not_lt.mpr hx.2.le),
      ite_eq_right (not_lt.mpr hz.2.le)]
    exact (div_lt_div_of_pos_right (mono y hx hz h) (hv x hx.1)).trans_le
      (div_le_div_of_nonneg_left (Ω.pos hz).le (hv z hz.1) (hd hx.1 hz.1 h.le))

theorem normalized_column {μ : Measure ℝ} {Ω : Global.SphericalMean} {V : ℝ → ℝ}
    {s : ℝ} (hi : Integrable (fun r => sphere Ω r s) μ)
    (he : ∫ r, sphere Ω r s ∂μ = V s) (hv : 0 < V s) :
    Marginal μ (Function.swap (endpointKernel Ω V) s) := by
  refine ⟨hi.div_const _, ?_⟩
  simp only [Function.swap, endpointKernel, integral_div, he, div_self hv.ne']

/-- Unit columns on finite prefixes give joint L¹ there and simultaneously
all local row integrals. No assertion on the full row integral is necessary. -/
theorem prefix_columns {μ η : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Ω : Global.SphericalMean} {V : ℝ → ℝ}
    (hfin : ∀ s, η (Iio s) ≠ ⊤) (hμ : ∀ᵐ r ∂μ, 0 < r) (hη : ∀ᵐ s ∂η, 0 < s)
    (hv : ∀ s, 0 < s → 0 < V s) (hm : Measurable (Function.uncurry (endpointKernel Ω V)))
    (col : ∀ s, 0 < s → Marginal μ (Function.swap (endpointKernel Ω V) s)) :
    (∀ s, Integrable (Function.uncurry (endpointKernel Ω V)) (μ.prod (η.restrict (Iio s)))) ∧
    (∀ᵐ r ∂μ, ∀ s, IntegrableOn (endpointKernel Ω V r) (Iio s) η) := by
  have joint (s : ℝ) :
      Integrable (Function.uncurry (endpointKernel Ω V)) (μ.prod (η.restrict (Iio s))) := by
    let _ : IsFiniteMeasure (η.restrict (Iio s)) := isFiniteMeasure_restrict.mpr (hfin s)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_of_ae hη).mono fun y hy => (col y hy).1
    · refine (integrable_const (1:ℝ)).congr ?_
      filter_upwards [ae_restrict_of_ae hη] with y hy
      refine (col y hy).2.symm.trans (integral_congr_ae ?_)
      filter_upwards [hμ, μ.ae_ne y] with x hx hne
      change endpointKernel Ω V x y = ‖endpointKernel Ω V x y‖
      refine (Real.norm_of_nonneg (div_nonneg ?_ (hv y hy).le)).symm
      rcases lt_or_gt_of_ne hne with h | h
      · simpa only [sphere, ite_eq_left h] using (Ω.pos (x := x) (y := y) ⟨hx,h⟩).le
      · simpa only [sphere, ite_eq_right h.not_gt] using (Ω.pos (x := y) (y := x) ⟨hy,h⟩).le
  refine ⟨joint, ?_⟩
  have rows (i : ℕ) : ∀ᵐ r ∂μ, IntegrableOn (endpointKernel Ω V r) (Iio i) η := by
    let _ : IsFiniteMeasure (η.restrict (Iio (i:ℝ))) := isFiniteMeasure_restrict.mpr (hfin i)
    exact (joint i).prod_right_ae
  filter_upwards [ae_all_iff.mpr rows] with r hr
  intro s
  obtain ⟨i,hi⟩ := exists_nat_gt s
  exact (show IntegrableOn (endpointKernel Ω V r) (Iio i) η from hr i).mono_set
    (Iio_subset_Iio hi.le)

/-! ## Extending the identity on bounded annular tests -/
section Annulus
variable {μ η : Measure ℝ}

def Annular (w : Riesz.L2 η) : Prop :=
  ∃ a b C : ℝ, 0 < a ∧ ∀ᵐ y ∂η, |w y| ≤ C ∧ (y ∉ Ioo a b → w y = 0)

def OnAnnuli (T : Riesz.L2 η →L[ℝ] Riesz.L2 μ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : Riesz.L2 η, Annular w → ∀ᵐ x ∂μ, Integrable (fun y => K x y * w y) η ∧
    T w x = ∫ y, K x y * w y ∂η

theorem annular_dense (hη : ∀ᵐ y ∂η, 0 < y) (w : Riesz.L2 η) :
    ∃ u : ℕ → Riesz.L2 η, (∀ j, Annular (u j)) ∧ Tendsto u atTop (𝓝 w) ∧
      ∀ᵐ y ∂η, (∀ j, |u j y| ≤ |w y|) ∧ ∀ᶠ j in atTop, u j y = w y := by
  let a (i : ℕ) := 1 / ((i:ℝ)+1)
  let S (i : ℕ) := Ioo (a i) (i : ℝ) ∩ {y | |w y| ≤ i}
  have hm (i : ℕ) : MeasurableSet (S i) :=
    measurableSet_Ioo.inter (measurableSet_le (continuous_abs.measurable.comp (Lp.stronglyMeasurable w).measurable)
      measurable_const)
  let u (i : ℕ) := ((Lp.memLp w).indicator (hm i)).toLp _
  have he : ∀ᵐ y ∂η, ∀ i, u i y = (S i).indicator w y :=
    ae_all_iff.mpr fun i => ((Lp.memLp w).indicator (hm i)).coeFn_toLp
  have control : ∀ᵐ y ∂η, (∀ i, |u i y| ≤ |w y|) ∧ ∀ᶠ i in atTop, u i y = w y := by
    filter_upwards [hη,he] with y hy e
    constructor
    · intro i
      rw [e, indicator_apply]
      split
      · exact le_rfl
      · simp
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hy),
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop y),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |w y|)] with i h₁ h₂ h₃
      exact (e i).trans (indicator_of_mem (show y ∈ S i from ⟨⟨h₁,h₂⟩,h₃⟩) _)
  refine ⟨u, fun i => ⟨a i,i,i,by unfold a; positivity, ?_⟩, ?_, control⟩
  · filter_upwards [he] with y e
    rw [e, indicator_apply]
    split
    · next h => exact ⟨h.2,fun h' => (h' h.1).elim⟩
    · simp
  · have sub : ∀ᵐ y ∂η, ∀ i, (u i-w) y = u i y - w y :=
      ae_all_iff.mpr fun i => Lp.coeFn_sub (u i) w
    have ht : Tendsto (fun i => ∫ y, (u i-w) y ^ 2 ∂η) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂η)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => 4 * w y ^ 2)
        (fun i => (Lp.memLp (u i-w)).integrable_sq.1)
        ((Lp.memLp w).integrable_sq.const_mul _) (fun i => ?_) ?_
      · filter_upwards [control,sub] with y h e
        rw [e, Real.norm_of_nonneg (sq_nonneg _)]
        have b : u i y ^ 2 ≤ w y ^ 2 := sq_le_sq.mpr (h.1 i)
        nlinarith [sq_nonneg (u i y + w y)]
      · filter_upwards [control,sub] with y h e
        exact tendsto_const_nhds.congr' (h.2.mono fun i hi => by
          change 0 = (u i-w) y ^ 2
          rw [e i, hi, sub_self]; norm_num)
    simp only [integral_zero, ← Riesz.sq_norm] at ht
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

/-- First use positivity on |w| and Fatou to obtain absolute integrability,
then use dominated convergence on w. This is valid also for infinite η. -/
theorem represents_of_annular {T : Riesz.L2 η →L[ℝ] Riesz.L2 μ} {K : ℝ → ℝ → ℝ}
    (hη : ∀ᵐ y ∂η, 0 < y) (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂η, 0 < K x y)
    (h : OnAnnuli T K) : Riesz.Represents T K := by
  intro w
  obtain ⟨u,hu,ht,hc⟩ := annular_dense hη w
  have hu' (i) : Annular |u i| := by
    obtain ⟨a,b,C,ha,hb⟩ := hu i
    refine ⟨a,b,C,ha,?_⟩
    filter_upwards [hb,Lp.coeFn_abs (u i)] with y hy e
    rw [e, abs_abs]
    exact ⟨hy.1,fun z => by rw [hy.2 z,abs_zero]⟩
  obtain ⟨φ,hφ,t⟩ := (tendstoInMeasure_of_tendsto_Lp
    (T.continuous.continuousAt.tendsto.comp ht)).exists_seq_tendsto_ae
  have ht' : Tendsto (fun i => |u i|) atTop (𝓝 |w|) := by
    have cc : Continuous (fun p : Riesz.L2 η × Riesz.L2 η => p.1 ⊔ p.2) :=
      continuous_fst.sup continuous_snd
    exact (cc.tendsto (w,-w)).comp (ht.prodMk_nhds ht.neg)
  obtain ⟨ψ,hψ,t'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (T.continuous.continuousAt.tendsto.comp ht')).exists_seq_tendsto_ae
  filter_upwards [hp,t,t',ae_all_iff.mpr (fun i => h _ (hu i)),
    ae_all_iff.mpr (fun i => h _ (hu' i))] with x hx h₁ h₂ e e'
  let G (i : ℕ) (y : ℝ) := K x y * u i y
  have lim : ∀ᵐ y ∂η, Tendsto (fun i => G i y) atTop (𝓝 (K x y * w y)) :=
    hc.mono fun y hy => tendsto_const_nhds.congr'
      (hy.2.mono fun i hi => by simp [G,hi])
  have hnorm (i) : (∫⁻ y, ‖G i y‖ₑ ∂η) = ENNReal.ofReal (T |u i| x) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (e i).1, (e' i).2]
    apply congrArg ENNReal.ofReal
    refine integral_congr_ae ?_
    filter_upwards [hx,Lp.coeFn_abs (u i)] with y ky ey
    simp only [ey, norm_mul, Real.norm_eq_abs, abs_of_pos ky]
  have hi : Integrable (fun y => K x y * w y) η := by
    refine integrable_of_tendsto (G := fun i => G (ψ i))
      (lim.mono fun y hy => hy.comp hψ.tendsto_atTop) (fun i => (e (ψ i)).1.1) ?_
    simp_rw [hnorm]
    exact (ENNReal.tendsto_ofReal h₂).liminf_eq.trans_ne ENNReal.ofReal_ne_top
  have lt : Tendsto (fun i => ∫ y, G i y ∂η) atTop (𝓝 (∫ y, K x y * w y ∂η)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun i => (e i).1.1) hi.norm
      (fun i => ?_) lim
    filter_upwards [hc] with y hy
    simp only [G, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hy.1 i) (abs_nonneg _)
  refine ⟨hi, tendsto_nhds_unique ?_ (lt.comp hφ.tendsto_atTop)⟩
  exact h₁.congr (fun i => (e (φ i)).2)

end Annulus

/-! ## Identifying the centered operator on initial balls -/

section Identification
variable {μ η : Measure ℝ} [NullSingletonClass η]

/-- Pairing a locally L¹ row with a bounded test away from zero. -/
theorem prefix_adjoint [IsFiniteMeasure η] {f g : ℝ → ℝ} {a C : ℝ}
    (ha : 0 < M η a) (hf : Integrable f η) (hg : MemLp g 2 η)
    (bound : ∀ᵐ y ∂η, |g y| ≤ C ∧ (y < a → g y = 0)) :
    Integrable (fun y => (M η y)⁻¹ * g y) η ∧
    Integrable (fun y => D η f y * g y) η ∧
    (∫ y, D η f y * g y ∂η) = ∫ y, f y * Dstar η g y ∂η := by
  have h₁ : Integrable (fun y => (M η y)⁻¹ * g y) η := by
    have hi := inv_int (hg.integrable (by norm_num)).integrableOn ha
    refine (hi.integrable_indicator measurableSet_Ici).congr ?_
    filter_upwards [bound] with y h
    by_cases e : y ∈ Ici a
    · exact indicator_of_mem e _
    · rw [indicator_of_notMem e]
      simp only [h.2 (not_le.mp e), mul_zero]
  have h₂ : Integrable (fun y => f y * g y) η :=
    hf.mul_bdd hg.1 (c := C) (bound.mono fun _ h => h.1)
  have h₃ : Integrable (fun y => H η f y * g y) η := by
    have hi : IntegrableOn (fun y => H η f y * g y) (Ici a) η :=
      (H_local hf ha).integrable_mul (hg.restrict _)
    refine (hi.integrable_indicator measurableSet_Ici).congr ?_
    filter_upwards [bound] with y h
    by_cases e : y ∈ Ici a
    · exact indicator_of_mem e _
    · rw [indicator_of_notMem e]
      simp only [h.2 (not_le.mp e),mul_zero]
  have tri := Hardy.triangle hf h₁
  have h₄ : Integrable (fun y => f y * Hstar η g y) η := tri.1
  simp only [D,Dstar,sub_mul,mul_sub]
  refine ⟨h₁,h₂.sub h₃,?_⟩
  rw [integral_sub h₂ h₃, integral_sub h₂ h₄]
  unfold Hstar
  rw [tri.2]
  congr 1
  exact integral_congr_ae (.of_forall fun y => by simp only [H]; ring)

/-- The inverse on an input supported in a finite initial ball, including
the portion below an annular test where the adjoint is constant. -/
theorem inverse_on_ball (hf : ∀ r, η (Iio r) ≠ ⊤) (hi : η univ = ⊤)
    (g : Riesz.L2 η) (b : ℝ) (hb : ∀ᵐ y ∂η, y ∉ Iio b → g y = 0) :
    (infiniteHardy η hf hi).symm g =ᵐ[η]
      (Iio b).indicator (Dstar (η.restrict (Iio b)) g) := by
  obtain ⟨h,e⟩ := explicit_preimage hf (Lp.memLp g) b
  have he : (infiniteHardy η hf hi) (h.toLp _) = g := by
    apply Lp.ext
    refine (infiniteHardy_apply hf hi _).trans ((Riesz.D_congr h.coeFn_toLp).trans
      (e.trans ?_))
    filter_upwards [hb] with y hy
    by_cases sy : y ∈ Iio b
    · exact indicator_of_mem sy _
    · exact (indicator_of_notMem sy _).trans (hy sy).symm
  have eq : (infiniteHardy η hf hi).symm g = h.toLp _ :=
    (infiniteHardy η hf hi).symm_apply_eq.mpr he.symm
  rw [eq]
  exact h.coeFn_toLp

/-- The operator agrees up to an output constant with the ordinary row
formula on bounded inputs supported in initial balls. -/
def CenteredRows (T : Riesz.L2 η →L[ℝ] Riesz.L2 μ) (K : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ w : Riesz.L2 η, (∃ b C : ℝ, ∀ᵐ y ∂η, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
    ∃ e : ℝ, T w =ᵐ[μ] fun r => c * (∫ y, K r y * w y ∂η) - e

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

omit [NullSingletonClass μ] in
private theorem output_row {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {C c e r : ℝ}
    (hi : Integrable (Function.uncurry K) (μ.prod ν))
    (hv : MemLp v 2 ν) (b : ∀ᵐ y ∂ν, ‖v y‖ ≤ C)
    (row : Integrable (K r) ν) (hr : 0 < M μ r) :
    Integrable (fun y => D μ (Function.swap K y) r) ν ∧
    D μ (fun x => c * (∫ y, K x y * v y ∂ν) - e) r =
      c * ∫ y, D μ (Function.swap K y) r * v y ∂ν := by
  have h := hi.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := Iio r)) le_rfl)
  have ih : Integrable (fun y => H μ (Function.swap K y) r) ν :=
    h.integral_prod_right.const_mul _
  have joint : Integrable (fun z : ℝ × ℝ => K z.1 z.2 * v z.2)
      ((μ.restrict (Iio r)).prod ν) :=
    h.mul_bdd hv.1.comp_snd (c := C) (Measure.quasiMeasurePreserving_snd.ae b)
  have hh : (∫ y, H μ (Function.swap K y) r * v y ∂ν) =
      H μ (fun x => ∫ y, K x y * v y ∂ν) r := by
    rw [H, integral_integral_swap (f := fun x y => K x y * v y) joint, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [H, Function.swap, integral_mul_const, mul_assoc])
  refine ⟨row.sub ih, ?_⟩
  have he : H μ (fun x => c * (∫ y, K x y * v y ∂ν) - e) r =
      c * H μ (fun x => ∫ y, K x y * v y ∂ν) r - e := by
    rw [H, integral_sub (joint.integral_prod_left.const_mul c) (integrable_const _),
      integral_const_mul, mul_sub, show (M μ r)⁻¹ * (∫ _ in Iio r, e ∂μ) = e from H_const hr e]
    unfold H
    ring
  rw [D]
  rw [he]
  simp only [D, sub_mul]
  rw [integral_sub (row.mul_bdd hv.1 b) (ih.mul_bdd hv.1 b), hh]
  ring

/-- Conjugation on the endpoint. Only the original centered action on
bounded initial balls is required. The mass of η may be infinite. -/
theorem conjugate_on_annuli {T : Riesz.L2 η →L[ℝ] Riesz.L2 μ} {K : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ∀ r, η (Iio r) ≠ ⊤) (hi : η univ = ⊤)
    (hη : ∀ᵐ y ∂η, 0 < y) (init : ∀ s, 0 < s → 0 < M η s)
    (col : ∀ s, 0 < s → Marginal μ (Function.swap K s))
    (joint : ∀ s, Integrable (Function.uncurry K) (μ.prod (η.restrict (Iio s))))
    (rows : ∀ᵐ r ∂μ, ∀ s, IntegrableOn (K r) (Iio s) η)
    (rep : CenteredRows T K c) :
    OnAnnuli (endpointConjugate hf hi T) (fun r s => c * L μ η K r s) := by
  intro g hg
  obtain ⟨a,b,C,ha,hg⟩ := hg
  let R := max b (a+1)
  let ν := η.restrict (Iio R)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hf R)
  have hb : ∀ᵐ y ∂η, y ∉ Iio R → g y = 0 := by
    filter_upwards [hg] with y hy h
    exact hy.2 (fun h' => h (lt_of_lt_of_le h'.2 (le_max_left _ _)))
  have ha' : 0 < M ν a := by
    have hlt : a ≤ R := (by linarith : a ≤ a+1).trans (le_max_right _ _)
    rw [M, show ν = η.restrict (Iio R) from rfl, measureReal_restrict_apply measurableSet_Iio,
      inter_eq_left.mpr (Iio_subset_Iio hlt)]
    exact init a ha
  have bound : ∀ᵐ y ∂ν, |g y| ≤ C ∧ (y < a → g y = 0) :=
    ae_restrict_of_ae (hg.mono fun y hy =>
      ⟨hy.1, fun h => hy.2 (fun h' => h.asymm h'.1)⟩)
  have gi : MemLp g 2 ν := (Lp.memLp g).restrict _
  let v := Dstar ν g
  let w := (infiniteHardy η hf hi).symm g
  have ew : w =ᵐ[η] (Iio R).indicator v := inverse_on_ball hf hi g R hb
  have vi : MemLp v 2 ν := (Hardy.coisometry gi).1
  let Z (y : ℝ) := (M ν y)⁻¹ * g y
  have zi : Integrable Z ν :=
    (prefix_adjoint ha' (integrable_const (0:ℝ)) gi bound).1
  let B := max 0 (C + ∫ y, ‖Z y‖ ∂ν)
  have vb : ∀ᵐ y ∂ν, ‖v y‖ ≤ B := by
    filter_upwards [bound] with y hy
    refine (norm_sub_le (g y) (Hstar ν g y)).trans
      ((add_le_add (show ‖g y‖ ≤ C from hy.1) ?_).trans (le_max_right _ _))
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral zi.norm (ae_of_all _ fun _ => norm_nonneg _))
  obtain ⟨e,he⟩ := rep w ⟨R,B,by
    filter_upwards [ew,(ae_restrict_iff' measurableSet_Iio).mp vb] with y h hy
    by_cases sy : y ∈ Iio R
    · rw [h,indicator_of_mem sy]
      exact ⟨hy sy,fun h' => (h' sy).elim⟩
    · rw [h,indicator_of_notMem sy,norm_zero]
      exact ⟨le_max_left _ _,fun _ => rfl⟩⟩
  have act : T w =ᵐ[μ] fun x => c * (∫ y, K x y * v y ∂ν) - e := by
    filter_upwards [he] with x hx
    have eq : (∫ y, K x y * w y ∂η) = ∫ y, K x y * v y ∂ν := by
      unfold ν
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ew.mono fun y h => ?_)
      simp only [h,indicator_apply]
      split <;> simp
    exact hx.trans (by rw [eq])
  have dh := (Riesz.Dop_apply (T w)).trans (Riesz.D_congr act)
  filter_upwards [dh,rows,Hardy.positive_ae (μ := μ)] with r hr ir pr
  let f := fun y => D μ (Function.swap K y) r
  obtain ⟨fi, de⟩ := output_row (c := c) (e := e) (joint R) vi vb (ir R) pr
  obtain ⟨_,di,du⟩ := prefix_adjoint ha' fi gi bound
  have hL : (fun y => c * L μ η K r y * g y) =ᵐ[η]
      (Iio R).indicator (fun y => c * (D ν f y * g y)) := by
    filter_upwards [hη,hb,(ae_restrict_iff' measurableSet_Iio).mp (restrict_D η R f)]
      with y hy hn hd
    by_cases sy : y ∈ Iio R
    · rw [indicator_of_mem sy, prefix_flip (col y hy).1 (ir y) (joint y) (hf y),
        mul_assoc, ← hd sy]
    · rw [hn sy, mul_zero, indicator_of_notMem sy]
  refine ⟨(IntegrableOn.integrable_indicator (s := Iio R) (μ := η) (di.const_mul c) measurableSet_Iio).congr hL.symm, ?_⟩
  rw [integral_congr_ae hL, integral_indicator measurableSet_Iio, integral_const_mul]
  exact hr.trans (de.trans (congrArg (c * ·) du.symm))

end Identification

/-! ## The limiting input measure from log coordinates -/

def log_marginal (B : ℝ → ℝ) (q : ℝ) : Measure ℝ :=
  (volume.withDensity (fun t => ENNReal.ofReal (B t ^ (q+1)))).map Real.exp

theorem eta_infinite {B : ℝ → ℝ} {q : ℝ} (ht : Tendsto B atTop (𝓝 1)) :
    log_marginal B q univ = ⊤ := by
  have lim : Tendsto (fun t => B t ^ (q+1)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ht.rpow_const (p := q+1) (Or.inl one_ne_zero)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (lim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  rw [log_marginal, Measure.map_apply Real.measurable_exp MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  apply top_unique
  calc
    ⊤ = ∫⁻ _ in Ioi a, ENNReal.ofReal ((1:ℝ)/2) := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by positivity)]
    _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (B t ^ (q+1)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      exact ENNReal.ofReal_le_ofReal (ha t (le_of_lt ht')).le
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem exp_measure_law (d : ℝ → ℝ≥0∞) :
    let μ := (volume.withDensity d).map exp
    NullSingletonClass μ ∧ (∀ᵐ s ∂μ, 0 < s) := by
  intro μ
  refine ⟨⟨fun s => ?_⟩,?_⟩
  · unfold μ
    rw [Measure.map_apply Real.measurable_exp (measurableSet_singleton _)]
    exact measure_mono_null (show exp ⁻¹' {s} ⊆ {log s} from
      fun x hx => by
        change exp x = s at hx
        simp only [mem_singleton_iff, ← hx,Real.log_exp]) (measure_singleton _)
  · unfold μ
    rw [(Real.measurable_exp.measurableEmbedding Real.exp_injective).ae_map_iff]
    exact ae_of_all _ Real.exp_pos

/-- All measure hypotheses of the infinite Hardy construction, in
particular finite nonzero mass for every strictly positive radius. -/
theorem log_marginal_law {B : ℝ → ℝ} {q : ℝ}
    (ht : Tendsto B atTop (𝓝 1)) (hp : ∀ t, 0 < B t)
    (hl : ∀ t, IntegrableOn (fun x => B x ^ (q+1)) (Iio t)) :
    let η := log_marginal B q
    NullSingletonClass η ∧ (∀ s, η (Iio s) ≠ ⊤) ∧ η univ = ⊤ ∧
      (∀ᵐ s ∂η, 0 < s) ∧ (∀ s, 0 < s → 0 < Hardy.M η s) := by
  intro η
  have law (s : ℝ) (hs : 0 < s) :
      η (Iio s) = ENNReal.ofReal (∫ x in Iio (log s), B x ^ (q+1)) := by
    have e : exp ⁻¹' Iio s = Iio (log s) := by
      ext t
      simp only [mem_preimage,mem_Iio]
      exact (show exp t < s ↔ t < log s by
        conv_lhs => rw [← Real.exp_log hs]
        exact Real.exp_lt_exp)
    unfold η log_marginal
    rw [Measure.map_apply measurable_exp measurableSet_Iio,e,
      withDensity_apply _ measurableSet_Iio,ofReal_integral_eq_lintegral_ofReal (hl _)
        (ae_of_all _ fun x => Real.rpow_nonneg (hp x).le _)]
  have u : NullSingletonClass η ∧ (∀ᵐ s ∂η, 0 < s) := exp_measure_law _
  refine ⟨u.1,fun s => ?_,eta_infinite ht,u.2,fun s hs => ?_⟩
  · have h : 0 < max 1 s := lt_max_of_lt_left zero_lt_one
    exact ne_of_lt ((measure_mono (Iio_subset_Iio (le_max_right 1 s))).trans_lt
      (by rw [law _ h]; exact ENNReal.ofReal_lt_top))
  · have hi : 0 < ∫ x in Iio (log s), B x ^ (q+1) :=
      Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp) (hl _)
        (ae_of_all _ fun t => Real.rpow_pos_of_pos (hp t) _)
    rw [Hardy.M,Measure.real,law s hs,ENNReal.toReal_ofReal hi.le]
    exact hi

private theorem past_exp {D : ℝ} (hd : 0 < D) (T : ℝ) :
    IntegrableOn (fun s => exp (D*(s-T))) (Iic T) ∧
      (∫ s in Iic T, exp (D*(s-T))) = 1/D := by
  simp_rw [mul_sub, exp_sub]
  refine ⟨(integrableOn_exp_mul_Iic hd T).div_const _, ?_⟩
  rw [integral_div,integral_exp_mul_Iic hd]
  field_simp


/-! ## Truncated radial potentials by adjacent modes -/

section TruncatedPotential
variable {α a b Z : ℝ} {F : ℝ → ℝ} {n : ℕ}

private theorem local_mode (ha : 0 < a) (hb : 0 ≤ b) (hi : Integrable F) (hm : Measurable F)
    {x : ℝ} (hx : ContinuousAt F x) :
    HasDerivAt (mode a b F) (b * future b F x - a * past a F x) x := by
  have h := ((hasDerivAt_id' x).const_mul (-a)).exp
  have i := ((hasDerivAt_id' x).const_mul b).exp
  have p := h.fun_mul (prefix_deriv (by fun_prop) (past_int ha hi) x (by fun_prop))
  have q := i.fun_mul (suffix_deriv (by fun_prop) (future_int_nonneg hb hi) x (by fun_prop))
  refine (p.add q).congr_deriv ?_
  simp only [past,future,neg_mul,Real.exp_neg]
  field_simp
  ring

private theorem mode_lower (ha : 0 < a) (hp : 0 < α) (hi : Integrable F)
    {x : ℝ} (h : ∀ y, y < x → exp (α*(y-x)) * F x ≤ F y) :
    F x/(a+α) ≤ past a F x := by
  obtain ⟨i,e⟩ := past_exp (add_pos ha hp) x
  rw [← setIntegral_congr_set Iio_ae_eq_Iic] at e
  rw [past,← integral_const_mul,show F x/(a+α) = 1/(a+α)*F x by ring,← e,← integral_mul_const]
  refine integral_mono_ae ((i.mono_set Iio_subset_Iic_self).mul_const _)
    ((past_int ha hi x).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h y hy) (exp_pos _).le) (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

private theorem mode_upper (hp : 0 < α) (hb : α < b) (hi : Integrable F)
    {x : ℝ} (h : ∀ y, x < y → F y ≤ exp (α*(y-x)) * F x) :
    future b F x ≤ F x/(b-α) := by
  have d := neg_lt_zero.mpr (sub_pos.mpr hb)
  have i : IntegrableOn (fun y => exp (-(b-α)*(y-x))) (Ioi x) := by
    simp_rw [mul_sub,exp_sub]
    exact (integrableOn_exp_mul_Ioi d x).div_const _
  have e : (∫ y in Ioi x, exp (-(b-α)*(y-x))) = 1/(b-α) := by
    simp_rw [mul_sub,exp_sub]
    rw [integral_div,integral_exp_mul_Ioi d]
    have : 0 < b-α := sub_pos.mpr hb
    field_simp
  rw [future,← integral_const_mul,show F x/(b-α) = 1/(b-α)*F x by ring,← e,← integral_mul_const]
  refine integral_mono_ae ((future_int (hp.trans hb) hi x).const_mul _) (i.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h y hy)
    (exp_pos _).le) (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

private theorem adjacent_ratio (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (j : ℕ) :
    Riesz.a_j n α (j+1) * (2*((j:ℝ)+1)) / (2*((j:ℝ)+1)-α) =
      Riesz.a_j n α j * ((n:ℝ)-α+2*j) / ((n:ℝ)+2*j) := by
  have hn := hp.trans (lt_min_iff.mp ho).2
  have hj : 0 < 2*((j:ℝ)+1)-α := by linarith [(lt_min_iff.mp ho).1,Nat.cast_nonneg (α := ℝ) j]
  rw [coefficient_ratio]
  field_simp
  ring

/-- Loss in the preceding past dominates gain in the next future.
The factor equality is exact even before summation. -/
private theorem gain_le_loss (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hi : Integrable F) (sc : ∀ x y, x < y → F y ≤ exp (α*(y-x)) * F x)
    (x : ℝ) (j : ℕ) :
    Riesz.a_j n α (j+1) * (2*((j:ℝ)+1)) * future (2*((j:ℝ)+1)) F x ≤
      Riesz.a_j n α j * ((n:ℝ)-α+2*j) * past ((n:ℝ)-α+2*j) F x := by
  have hl := sub_pos.mpr (lt_min_iff.mp ho).2
  have p := Riesz.a_pos hp ho j
  have q := Riesz.a_pos hp ho (j+1)
  have h (y : ℝ) (hy : y < x) : exp (α*(y-x)) * F x ≤ F y := by
    have e := mul_le_mul_of_nonneg_left (sc y x hy) (exp_pos (α*(y-x))).le
    rwa [← mul_assoc,← exp_add,show α*(y-x)+α*(x-y) = 0 by ring,exp_zero,one_mul] at e
  have g : α < 2*((j:ℝ)+1) := by linarith [(lt_min_iff.mp ho).1,Nat.cast_nonneg (α := ℝ) j]
  have f : 0 < (n:ℝ)-α+2*j := by positivity
  refine (mul_le_mul_of_nonneg_left (mode_upper hp g hi (sc x)) (by positivity :
    0 ≤ Riesz.a_j n α (j+1) * (2*((j:ℝ)+1)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mode_lower f hp hi h)
    (mul_pos p f).le)
  rw [← mul_div_assoc,mul_div_right_comm,adjacent_ratio hp ho,
    show (n:ℝ)-α+2*j+α = (n:ℝ)+2*j by ring]
  ring

private theorem partial_antitone (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hi : Integrable F) (hm : Measurable F) (hn : ∀ t, 0 ≤ F t)
    (sc : ∀ x y, x < y → F y ≤ exp (α*(y-x)) * F x)
    (hc : ∀ x < Z, ContinuousAt F x) (m : ℕ) :
    AntitoneOn (fun x => ∑ j ∈ Finset.range m,
      Riesz.a_j n α j * mode ((n:ℝ)-α+2*j) (2*j) F x) (Iio Z) := by
  let W (j : ℕ) := fun x => Riesz.a_j n α j * mode ((n:ℝ)-α+2*j) (2*j) F x
  let R (j : ℕ) (x : ℝ) := Riesz.a_j n α j * (2*j) * future (2*j) F x
  let L (j : ℕ) (x : ℝ) :=
    Riesz.a_j n α j * ((n:ℝ)-α+2*j) * past ((n:ℝ)-α+2*j) F x
  have hl := sub_pos.mpr (lt_min_iff.mp ho).2
  have d (x : ℝ) (hx : x < Z) : HasDerivAt (fun y => ∑ j ∈ Finset.range m, W j y)
      (∑ j ∈ Finset.range m, (R j x - L j x)) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine ((local_mode (by positivity : 0 < (n:ℝ)-α+2*j)
      (by positivity : 0 ≤ 2*(j:ℝ)) hi hm (hc _ hx)).const_mul _).congr_deriv ?_
    unfold R L
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Iio Z)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (mem_Iio.mp (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  change deriv (fun y => ∑ j ∈ Finset.range m, W j y) x ≤ 0
  rw [(d x (mem_Iio.mp (interior_subset hx))).deriv,Finset.sum_sub_distrib,sub_nonpos]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ' (fun j => R j x),Finset.sum_range_succ (fun j => L j x),
      show R 0 x = 0 by simp [R],add_zero]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) ?_
    · simpa only [R,L,Nat.cast_succ] using gain_le_loss hp ho hi sc x j
    · unfold L
      exact mul_nonneg (mul_nonneg (Riesz.a_pos hp ho m).le (by positivity))
        (past_nonneg hn _ _)

/-- Truncated potentials are nonincreasing inside the cutoff. This is the
sign needed for the Hardy difference. Only the tilted source is used. -/
theorem truncated_series_antitone (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hi : Integrable F) (hm : Measurable F) (hn : ∀ t, 0 ≤ F t)
    {C : ℝ} (hb : ∀ t, ‖F t‖ ≤ C)
    (sc : ∀ x y, x < y → F y ≤ exp (α*(y-x)) * F x)
    (hc : ∀ x < Z, ContinuousAt F x) :
    AntitoneOn (fun x => ∫ t, seriesLag n α ((n:ℝ)-α) 0 (x-t) * F t) (Iio Z) := by
  have ha := sub_pos.mpr (lt_min_iff.mp ho).2
  let k := seriesLag n α ((n:ℝ)-α) 0
  have i (x : ℝ) : Integrable (fun t => k (x-t) * F t) := by
    have j := ((series_error hp ho ha).1.comp_sub_left x).mul_bdd
      hm.aestronglyMeasurable (ae_of_all _ hb)
    refine (j.add (hi.indicator (measurableSet_Ioi (a := x)))).congr ?_
    refine ae_of_all _ fun t => ?_
    simp only [k,residual,Pi.add_apply,indicator_apply,mem_Ioi,sub_neg]
    split_ifs <;> ring
  have h (x : ℝ) := (mode_sum hp ho ha (le_refl 0) zero_lt_one hi hn x (i x)).tendsto_sum_nat
  simp only [one_mul,zero_add] at h
  intro x hx y hy xy
  exact le_of_tendsto_of_tendsto (h y) (h x)
    (.of_forall fun m => partial_antitone hp ho hi hm hn sc hc m hx hy xy)

end TruncatedPotential

section BallPotential
variable {n : ℕ} {α : ℝ}

/-- Ball integrals with an arbitrary bounded decreasing log density.
No differentiability of the source at the truncation radius is used. -/
theorem ball_potential (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {W : ℝ → ℝ} (hc : Continuous W) (hn : ∀ t, 0 ≤ W t) (hd : Antitone W)
    {C : ℝ} (hb : ∀ t, W t ≤ C) (Z : ℝ) :
    AntitoneOn (fun x => ∫ t in Iio Z, seriesLag n α ((n:ℝ)-α) 0 (x-t) *
      (exp (α*t) * W t)) (Iio Z) := by
  let G := fun t => exp (α*t)*W t
  let F := (Iio Z).indicator G
  have c : Continuous G := by unfold G; fun_prop
  have i : Integrable F := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Iio
    exact ((integrableOn_exp_mul_Iic hp Z).mono_set Iio_subset_Iic_self).mul_bdd
      hc.aestronglyMeasurable (c := C) (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (hn t)]; exact hb t)
  have hF : ∀ x, 0 ≤ F x := indicator_nonneg (fun t _ => mul_nonneg (exp_pos _).le (hn _))
  have b (t : ℝ) : ‖F t‖ ≤ exp (α*Z) * C := by
    rw [Real.norm_of_nonneg (hF _)]
    have p := (hn t).trans (hb t)
    by_cases h : t < Z
    · rw [show F t = G t from indicator_of_mem (mem_Iio.mpr h) _]
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hp.le))
        (hb t) (hn t) (exp_pos _).le
    rw [show F t = 0 from indicator_of_notMem (mt mem_Iio.mp h) _]
    positivity
  have sc (x y : ℝ) (h : x < y) : F y ≤ exp (α*(y-x))*F x := by
    by_cases hy : y < Z
    · simp only [F,G,indicator_of_mem (mem_Iio.mpr hy),indicator_of_mem (mem_Iio.mpr (h.trans hy)),
        ← mul_assoc,← exp_add,show α*(y-x)+α*x = α*y by ring]
      exact mul_le_mul_of_nonneg_left (hd h.le) (exp_pos _).le
    rw [show F y = 0 from indicator_of_notMem (mt mem_Iio.mp hy) _]
    exact mul_nonneg (exp_pos _).le (hF x)
  have cc (x : ℝ) (hx : x < Z) : ContinuousAt F x := by
    refine c.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    exact indicator_of_mem (mem_Iio.mpr ht) _
  have e (x : ℝ) : (∫ t, seriesLag n α ((n:ℝ)-α) 0 (x-t) * F t) =
      ∫ t in Iio Z, seriesLag n α ((n:ℝ)-α) 0 (x-t) * (exp (α*t) * W t) := by
    rw [← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (ae_of_all _ fun t => by simp [F,G,indicator_apply])
  have u := truncated_series_antitone hp ho i (c.measurable.indicator measurableSet_Iio)
    hF b sc cc
  simp_rw [e] at u
  exact u

private theorem sphere_series {hp : 0 < α} {ho : α ≤ min 2 (n:ℝ)}
    {x z : ℝ} (hne : x ≠ z) :
    sphere (.series n α hp ho) (exp x) (exp z) =
      exp (-((n:ℝ)-α)*z) * seriesLag n α ((n:ℝ)-α) 0 (x-z) := by
  simp only [sphere,Real.exp_lt_exp,seriesLag,Compactness.cylG0,
    ite_eq_right (sub_ne_zero.mpr hne),zero_mul,sub_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,max_eq_right (sub_nonpos.mpr h.le),mul_zero,exp_zero,one_mul,
      abs_of_neg (sub_neg.mpr h),neg_neg]
    simp only [Global.SphericalMean.value,Riesz.omegaSer,Riesz.term,div_one,Real.one_rpow,one_mul,
      Real.rpow_def_of_pos (exp_pos z),log_exp,exp_sub,mul_comm z]
  · rw [ite_eq_right h.not_gt,max_eq_left (sub_nonneg.mpr h.le),abs_of_pos (sub_pos.mpr h),
      neg_sub x z,← mul_assoc,← exp_add,show -((n:ℝ)-α)*z + -((n:ℝ)-α)*(x-z) =
        x * -((n:ℝ)-α) by ring]
    simp only [Global.SphericalMean.value,Riesz.omegaSer,Riesz.term,div_one,Real.one_rpow,one_mul,
      Real.rpow_def_of_pos (exp_pos x),log_exp,exp_sub]

/-- Polar measure of a physical source W in log coordinates, with the
surface area absorbed into W. -/
def radialMeasure (n : ℕ) (W : ℝ → ℝ) :=
  (volume.withDensity (fun t => ENNReal.ofReal (exp ((n:ℝ)*t) * W t))).map exp

private theorem polar_ball {hp : 0 < α} {ho : α ≤ min 2 (n:ℝ)}
    {ν : Measure ℝ} {Y W d : ℝ → ℝ} (md : Measurable d) (pd : ∀ t, 0 ≤ d t)
    (hν : ν = (volume.withDensity (fun t => ENNReal.ofReal (d t))).map exp)
    (hd : ∀ t, d t * Y (exp t) = exp ((n:ℝ)*t) * W t)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ y in Iio s, sphere (.series n α hp ho) r y * Y y ∂ν) =
      ∫ t in Iio (log s), seriesLag n α ((n:ℝ)-α) 0 (log r-t) * (exp (α*t) * W t) := by
  have e : exp ⁻¹' Iio s = Iio (log s) := by
    ext x
    exact (Real.lt_log_iff_exp_lt hs).symm
  rw [hν,(Real.measurable_exp.measurableEmbedding Real.exp_injective).setIntegral_map, e,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (show Measurable (fun t => ENNReal.ofReal (d t)) from ENNReal.measurable_ofReal.comp md)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iio]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (log r))] with t ht
  have h := sphere_series (hp := hp) (ho := ho) ht.symm
  rw [exp_log hr] at h
  simp only [ENNReal.toReal_ofReal (pd t),smul_eq_mul,h]
  rw [mul_left_comm,hd,← mul_assoc, mul_right_comm _ (seriesLag _ _ _ _ _),← exp_add,
    show -((n:ℝ)-α)*t + (n:ℝ)*t = α*t by ring]
  ring

/-- The truncated normalized input average is decreasing where r < s.
This replaces the truncated-potential hypothesis by the marginal formula. -/
theorem prefix_antitone (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {q : ℝ} (hq : 0 < q) (he : ((n:ℝ)-α)*(q+1) = (n:ℝ))
    {V B : ℝ → ℝ} (pv : ∀ x, 0 < x → 0 < V x)
    (cv : Continuous (fun t => V (exp t))) (av : AntitoneOn V (Ioi 0))
    {C : ℝ} (bv : ∀ t, V (exp t) ≤ C)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) {s : ℝ} (hs : 0 < s) :
    AntitoneOn (fun r => H (log_marginal B q)
      (endpointKernel (.series n α hp ho.le) V r) s) (Ioo 0 s) := by
  let W := fun t => V (exp t)^q
  let d := fun t => B t^(q+1)
  have hv (t : ℝ) := pv _ (exp_pos t)
  have pb (t : ℝ) : 0 < B t := by rw [hB]; exact mul_pos (exp_pos _) (hv t)
  have cb : Continuous B := by
    rw [show B = _ from funext hB]
    exact Continuous.mul (by fun_prop) cv
  have md : Measurable d :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ q+1)).comp cb).measurable
  have pd (t : ℝ) : 0 ≤ d t := (rpow_pos_of_pos (pb t) _).le
  have e (t : ℝ) : d t * (V (exp t))⁻¹ = exp ((n:ℝ)*t) * W t := by
    unfold d W
    rw [hB,Real.mul_rpow (exp_pos _).le (hv t).le,← exp_mul,
      show ((n:ℝ)-α)*t*(q+1) = (n:ℝ)*t by rw [mul_right_comm,he],
      Real.rpow_add_one (hv t).ne',mul_assoc,mul_inv_cancel_right₀ (hv t).ne']
  have a (r : ℝ) (hr : 0 < r) :
      (∫ y in Iio s, endpointKernel (.series n α hp ho.le) V r y ∂log_marginal B q) =
      ∫ t in Iio (log s), seriesLag n α ((n:ℝ)-α) 0 (log r-t) * (exp (α*t)*W t) := by
    simp only [endpointKernel,div_eq_mul_inv]
    exact polar_ball (Y := fun y => (V y)⁻¹) md pd rfl e hr hs
  have u := ball_potential hp ho ((Real.continuous_rpow_const hq.le).comp cv)
    (fun t => (rpow_pos_of_pos (hv t) q).le)
    (fun x y xy => rpow_le_rpow (hv y).le
      (av (exp_pos x) (exp_pos y) (exp_le_exp.mpr xy)) hq.le)
    (fun t => rpow_le_rpow (hv t).le (bv t) hq.le) (log s)
  intro x hx y hy xy
  simp only [H]
  rw [a x hx.1,a y hy.1]
  exact mul_le_mul_of_nonneg_left (u (Real.log_lt_log hx.1 hx.2)
    (Real.log_lt_log hy.1 hy.2) (Real.log_le_log hx.1 xy))
    (inv_nonneg.mpr (by unfold M; exact measureReal_nonneg))

/-- Expanding balls give decrease of the full potential. -/
theorem radial_potential_antitone (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {W V : ℝ → ℝ} (hc : Continuous W) (hn : ∀ t, 0 ≤ W t) (hd : Antitone W)
    {C : ℝ} (hb : ∀ t, W t ≤ C)
    (pot : ∀ s, 0 < s →
      Integrable (fun r => sphere (.series n α hp ho.le) r s) (radialMeasure n W) ∧
      (∫ r, sphere (.series n α hp ho.le) r s ∂radialMeasure n W) = V s) :
    AntitoneOn V (Ioi 0) := by
  let Ω := Global.SphericalMean.series n α hp ho.le
  have symm (r y : ℝ) : sphere Ω r y = sphere Ω y r := by
    unfold sphere
    rcases lt_trichotomy r y with e|e|e
    · simp [e,e.not_gt]
    · rw [e]
    · simp [e,e.not_gt]
  have lim (r : ℝ) (hr : 0 < r) :
      Tendsto (fun s => ∫ y in Iio s, sphere Ω r y ∂radialMeasure n W) atTop (𝓝 (V r)) := by
    simp_rw [symm r]
    rw [← (pot r hr).2]
    exact (aecover_Iio tendsto_id).integral_tendsto_of_countably_generated (pot r hr).1
  have m : Measurable (fun t => exp ((n:ℝ)*t)*W t) := by fun_prop
  have p (t : ℝ) := mul_nonneg (exp_pos ((n:ℝ)*t)).le (hn t)
  have a (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      (∫ y in Iio s, sphere Ω r y ∂radialMeasure n W) =
      ∫ t in Iio (log s), seriesLag n α ((n:ℝ)-α) 0 (log r-t) * (exp (α*t)*W t) := by
    simpa only [mul_one] using polar_ball (hp := hp) (ho := ho.le) (Y := fun _ => 1) (W := W)
      (ν := radialMeasure n W) m p rfl (fun _ => mul_one _) hr hs
  intro x hx y hy xy
  refine le_of_tendsto_of_tendsto (lim y hy) (lim x hx) ?_
  filter_upwards [eventually_gt_atTop y] with s hs
  rw [a y s hy (lt_trans hy hs),a x s hx (lt_trans hy hs)]
  exact ball_potential hp ho hc hn hd hb (log s) (Real.log_lt_log hx (xy.trans_lt hs))
    (Real.log_lt_log hy hs) (Real.log_le_log hx xy)

/-- The finite-prefix condition at the infinite marginal follows from the
bounded physical potential and the critical relation. -/
theorem prefix_integrable {q : ℝ} (hq : 0 < q) (he : ((n:ℝ)-α)*(q+1) = (n:ℝ))
    (hn : 0 < (n:ℝ)) {V B : ℝ → ℝ} (pv : ∀ x, 0 < x → 0 < V x)
    (cv : Continuous (fun t => V (exp t))) {C : ℝ} (bv : ∀ t, V (exp t) ≤ C)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) (s : ℝ) :
    IntegrableOn (fun t => B t^(q+1)) (Iio s) := by
  have m := ((Real.continuous_rpow_const (by positivity : 0 ≤ q+1)).comp cv)
  have e (t : ℝ) : B t^(q+1) = exp ((n:ℝ)*t) * V (exp t)^(q+1) := by
    rw [hB,Real.mul_rpow (exp_pos _).le (pv _ (exp_pos _)).le,← exp_mul,
      show ((n:ℝ)-α)*t*(q+1) = (n:ℝ)*t by rw [mul_right_comm,he]]
  simp_rw [e]
  refine ((integrableOn_exp_mul_Iic hn s).mono_set Iio_subset_Iic_self).mul_bdd
    m.aestronglyMeasurable (c := C^(q+1)) (ae_of_all _ fun t => ?_)
  have p := pv _ (exp_pos t)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg p.le _)]
  exact Real.rpow_le_rpow p.le (bv t) (by positivity)

private theorem measurable_series_kernel (hp : 0 < α) (ho : α ≤ min 2 (n:ℝ))
    {V : ℝ → ℝ} (m : Measurable V) :
    Measurable (Function.uncurry (endpointKernel (.series n α hp ho) V)) := by
  have e : Measurable (fun p : ℝ × ℝ => Riesz.omegaSer n α p.1 p.2) := by
    unfold Riesz.omegaSer
    exact (measurable_snd.pow_const _).mul
      (Measurable.tsum (fun j => by unfold Riesz.term; fun_prop))
  exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    e (e.comp measurable_swap)).div (m.comp measurable_snd)

private theorem density_tail {ρ : ℝ → ℝ} (hp : 0 < (n:ℝ)) (hc : Continuous ρ)
    (hi : Integrable ρ) (hn : ∀ t, 0 ≤ ρ t) (he : (∫ t, ρ t) = 1)
    (h : ∀ x y, y < x → exp ((n:ℝ)*(y-x)) * ρ x ≤ ρ y) :
    (∀ t, ‖ρ t‖ ≤ 1 + (n:ℝ)) ∧ Tendsto ρ atTop (𝓝 0) := by
  have e (x : ℝ) := (div_le_iff₀ (by positivity : 0 < 1+(n:ℝ))).mp
    (mode_lower zero_lt_one hp hi (h x))
  constructor
  · intro x
    rw [Real.norm_of_nonneg (hn x)]
    apply (e x).trans
    apply mul_le_of_le_one_left (by positivity)
    exact (past_le zero_lt_one hi hn x).trans
      ((setIntegral_le_integral hi (ae_of_all _ hn)).trans_eq he)
  let f := fun x => (Iio x).indicator (fun y => exp (y-x) * ρ y)
  have a (x y : ℝ) : ‖f x y‖ ≤ ρ y := by
    by_cases hy : y < x
    · rw [show f x y = _ from indicator_of_mem (mem_Iio.mpr hy) _,
        Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hn _))]
      exact mul_le_of_le_one_left (hn _) (exp_le_one_iff.mpr (sub_nonpos.mpr hy.le))
    · simp only [f,indicator_of_notMem (mt mem_Iio.mp hy),norm_zero]
      exact hn _
  have l (y : ℝ) : Tendsto (fun x => f x y) atTop (𝓝 0) := by
    have d : Tendsto (fun x => exp (y-x)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (show Tendsto (fun x : ℝ => y-x) atTop atBot from
        tendsto_atBot.mpr fun b => (eventually_ge_atTop (y-b)).mono fun x hx => by
          linarith)
    refine (show Tendsto (fun x => exp (y-x)*ρ y) atTop (𝓝 0) by
      simpa using d.mul_const (ρ y)).congr' ?_
    filter_upwards [eventually_gt_atTop y] with x hx
    exact (indicator_of_mem (mem_Iio.mpr hx) (fun t => exp (t-x)*ρ t)).symm
  have m (x) : AEStronglyMeasurable (f x) volume :=
    (show Measurable (fun y => exp (y-x) * ρ y) by fun_prop).indicator
      measurableSet_Iio |>.aestronglyMeasurable
  have z := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ => (0:ℝ)) ρ
    (Eventually.of_forall m) (Eventually.of_forall fun x => ae_of_all _ (a x)) hi (ae_of_all _ l)
  have k (x) : (∫ y, f x y) = past 1 ρ x := by
    unfold f past
    rw [integral_indicator measurableSet_Iio,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [← mul_assoc,← exp_add]; ring_nf)
  simp_rw [k,integral_zero] at z
  exact squeeze_zero hn e (by simpa using z.mul_const (1+(n:ℝ)))

/-- The far end of the log density is normalized by the total mass alone.
No prescribed potential asymptotics enter the argument. -/
theorem radial_tail (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {W V B : ℝ → ℝ} (hc : Continuous W) (hn : ∀ t, 0 ≤ W t) (hd : Antitone W)
    (prob : IsProbabilityMeasure (radialMeasure n W))
    (pot : ∀ s, 0 < s → (∫ r, sphere (.series n α hp ho.le) r s ∂radialMeasure n W) = V s)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) :
    Tendsto B atTop (𝓝 1) := by
  let ρ (t : ℝ) := exp ((n:ℝ)*t) * W t
  let k := seriesLag n α ((n:ℝ)-α) 0
  have c : Continuous ρ := by unfold ρ; fun_prop
  have p (t : ℝ) : 0 ≤ ρ t := mul_nonneg (exp_pos _).le (hn t)
  have m (f : ℝ → ℝ) : (∫ r, f r ∂radialMeasure n W) = ∫ t, ρ t * f (exp t) := by
    unfold radialMeasure
    rw [(Real.measurable_exp.measurableEmbedding Real.exp_injective).integral_map,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun t => ENNReal.ofReal (ρ t)) from
          ENNReal.measurable_ofReal.comp c.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (p _),smul_eq_mul]
  have mass : (∫ t, ρ t) = 1 := by
    simpa using (m (fun _ => 1)).symm
  have i := Integrable.of_integral_ne_zero (mass.trans_ne one_ne_zero)
  have d (x y : ℝ) (h : y < x) : exp ((n:ℝ)*(y-x))*ρ x ≤ ρ y := by
    unfold ρ
    rw [← mul_assoc,← exp_add,show (n:ℝ)*(y-x)+n*x = n*y by ring]
    exact mul_le_mul_of_nonneg_left (hd h.le) (exp_pos _).le
  obtain ⟨bound,tail⟩ := density_tail (hp.trans (lt_min_iff.mp ho).2) c i p mass d
  have e (x : ℝ) : B x = revConv k ρ x := by
    rw [hB,← pot _ (exp_pos x),m,revConv,← integral_const_mul]
    conv_rhs => rw [← integral_add_left_eq_self _ (-x)]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne x] with t ht
    rw [sphere_series ht, show x + (-x+t) = t by ring,← sub_eq_neg_add,
      neg_mul,exp_neg]
    unfold k
    field_simp
  obtain ⟨ik,_⟩ := series_error hp ho (sub_pos.mpr (lt_min_iff.mp ho).2)
  have t : Tendsto (prim ρ) atTop (𝓝 1) := by
    rw [← mass]
    exact (aecover_Iio tendsto_id).integral_tendsto_of_countably_generated i
  have z : Tendsto (revConv (residual k) ρ) atTop (𝓝 0) := by
    have r := tendsto_integral_filter_of_dominated_convergence
      (F := fun x y => residual k y * ρ (x+y)) (f := fun _ => (0:ℝ))
      (fun y => ‖residual k y‖*(1+n))
      (Eventually.of_forall (fun x => (ik.mul_bdd
        (c.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y => bound (x+y))).1))
      (Eventually.of_forall fun x => ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))
      (ik.norm.mul_const _) (ae_of_all _ fun y => by
        simpa using (tail.comp (tendsto_atTop_add_const_right atTop y tendsto_id)).const_mul
          (residual k y))
    rw [integral_zero] at r
    exact r
  rw [show B = _ from funext e,show revConv k ρ = _ from
    funext (split_bounded k ik i c.measurable bound)]
  simpa only [add_zero] using t.add z

end BallPotential

/-! ## Finite members of the family. Dropping the constant direction -/

open scoped InnerProduct
open InnerProductSpace
section FiniteMember
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem one_dim_image (A : E →L[ℝ] F) (v : F)
    (h : ∀ u, A u ∈ Submodule.span ℝ ({v} : Set F)) :
    A.singularValue 1 = 0 := by
  apply ContinuousLinearMap.singularValue_eq_zero_of_rank_le
  have incl : LinearMap.range A.toLinearMap ≤ Submodule.span ℝ ({v} : Set F) := by
    rintro _ ⟨u,rfl⟩
    exact h u
  refine (Submodule.rank_mono incl).trans ?_
  simpa using (rank_span_le (R := ℝ) ({v} : Set F))

variable [CompleteSpace E] [CompleteSpace F]

private theorem adj_le (T : E →L[ℝ] F) (i : ℕ) :
    (T†).singularValue i ≤ T.singularValue i := by
  apply ContinuousLinearMap.le_singularValue_iff.mpr
  intro R hR
  let W := LinearMap.range R.toLinearMap
  have hr : Module.rank ℝ W ≤ i := hR
  let _ : FiniteDimensional ℝ W :=
    Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let V : E →L[ℝ] W := R.rangeRestrict
  have he : R = W.subtypeL ∘L V := rfl
  have r : (R†).rank ≤ i := by
    rw [he, ContinuousLinearMap.adjoint_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans ((rank_range_le (V†).toLinearMap).trans hr)
  refine ((T†).singularValue_le_nnnorm_sub r).trans_eq ?_
  rw [← map_sub]
  exact NNReal.eq (ContinuousLinearMap.adjoint.norm_map (T-R))

theorem adjoint_numbers (T : E →L[ℝ] F) (i : ℕ) :
    (T†).singularValue i = T.singularValue i :=
  le_antisymm (adj_le T i) (by simpa using adj_le (T†) i)

/-- A rank-one approximation by projecting the output onto the principal
line. Only the upper estimate is needed here. -/
private theorem third_bound (D : Global.RadialData) :
    (D.T.singularValue 1 : ℝ) ≤ D.nextNorm := by
  let U := Submodule.span ℝ ({D.principal} : Set (Riesz.L2 D.μ))
  let R := U.starProjection ∘L D.T
  have r : R.singularValue 1 = 0 :=
    one_dim_image R D.principal (fun x => (U.orthogonalProjectionOnto (D.T x)).2)
  have h := R.singularValue_add_index_le (D.T - R) 1 0
  rw [show R + (D.T-R) = D.T by abel, r, zero_add, ContinuousLinearMap.singularValue_zero] at h
  refine (NNReal.coe_le_coe.mpr h).trans ?_
  change ‖D.T - R‖ ≤ ‖Uᗮ.orthogonalProjectionOnto ∘L D.T‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Uᗮ.orthogonalProjectionOnto ∘L D.T)) fun x => ?_
  have hx := (Uᗮ.orthogonalProjectionOnto ∘L D.T).le_opNorm x
  rw [ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_orthogonal] at hx
  exact hx

private theorem zero_unit {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Riesz.Dop μ (Riesz.unitFn μ) = 0 := by
  apply Lp.ext
  exact (Riesz.Dop_apply _).trans ((Riesz.D_congr Riesz.unit_ae).trans
    (Hardy.D_one.trans (Lp.coeFn_zero ℝ 2 μ).symm))

private theorem strip_constant {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (f : Riesz.L2 μ) :
    ((Riesz.Dop μ)†) (Riesz.Dop μ f) = f - ⟪Riesz.unitFn μ, f⟫ • Riesz.unitFn μ := by
  let u := Riesz.unitFn μ
  have hu : ⟪u,u⟫ = 1 := by
    rw [Riesz.unit_inner, integral_congr_ae (Riesz.unit_ae (μ := μ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hz : Riesz.Centered (f - ⟪u,f⟫ • u) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner,inner_sub_left,real_inner_smul_left,
      show ⟪u, Riesz.unitFn μ⟫ = 1 from hu, mul_one,real_inner_comm f u,sub_self]
  have e := Riesz.Dop_inverse hz
  rw [map_sub, map_smul, zero_unit, smul_zero, sub_zero] at e
  exact e

/-- Remove the probability-space constant singular pair before passing
to the infinite marginal. -/
def deflated (D : Global.RadialData) :=
  D.C - rankOne ℝ (@Riesz.unitFn D.μ D.probμ) (@Riesz.unitFn D.ν D.probν)

private theorem deflated_eq (D : Global.RadialData) :
    deflated D = (@Riesz.Dop D.μ D.probμ D.atomμ)† ∘L D.T ∘L
      (@Riesz.Dop D.ν D.probν D.atomν) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have col := Riesz.col_unit D.law D.measurable
    (D.positive.mono fun _ hh => hh.mono fun _ h => h.le) D.reprC
  apply ContinuousLinearMap.ext
  intro x
  let u := Riesz.unitFn D.μ
  let v := Riesz.unitFn D.ν
  change D.C x - ⟪v,x⟫ • u =
    ((Riesz.Dop D.μ)†) (Riesz.Dop D.μ (D.C (((Riesz.Dop D.ν)†) (Riesz.Dop D.ν x))))
  rw [strip_constant x, map_sub, map_smul, Riesz.row_unit D.law D.reprC,
    map_sub, map_smul, zero_unit, smul_zero, sub_zero, strip_constant,
    ← ContinuousLinearMap.adjoint_inner_left, col]

private theorem deflated_le (D : Global.RadialData) (i : ℕ) :
    (deflated D).singularValue i ≤ D.T.singularValue i := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have c (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
      ‖(Riesz.Dop μ)†‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      (fun v hv => (Riesz.lift_centered v).2.le.trans hv.le)
  rw [deflated_eq]
  exact ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    (c D.μ) (show ‖Riesz.Dop D.ν‖ ≤ 1 by simpa using c D.ν) _ i

private theorem deflated_ge (D : Global.RadialData) (i : ℕ) :
    (D.C†).singularValue (i+1) ≤ (deflated D).singularValue i := by
  let _ := D.probμ
  let _ := D.probν
  let R := rankOne ℝ (Riesz.unitFn D.μ) (Riesz.unitFn D.ν)
  have hz : R.singularValue 1 = 0 :=
    one_dim_image R (Riesz.unitFn D.μ) (fun x => Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))
  have h := (deflated D).singularValue_add_index_le R i 1
  rw [show deflated D + R = D.C from sub_add_cancel _ _, hz, add_zero] at h
  rwa [adjoint_numbers]

/-- The first two singular levels after projection are exactly the second
and third levels of the original radial equation, with multiplicity. -/
theorem deflated_values (D : Global.RadialData) :
    ‖deflated D‖ ^ 2 = D.second ∧ ((deflated D).singularValue 1 : ℝ) ^ 2 = D.third := by
  have lo (i : ℕ) := NNReal.coe_le_coe.mpr (deflated_ge D i)
  have hi (i : ℕ) := NNReal.coe_le_coe.mpr (deflated_le D i)
  constructor
  · have a := lo 0
    have b := hi 0
    rw [zero_add, Compactness.radialData_singularValue_one, ContinuousLinearMap.singularValue_zero] at a
    rw [ContinuousLinearMap.singularValue_zero, ContinuousLinearMap.singularValue_zero] at b
    exact congrArg (· ^ 2 : ℝ → ℝ) (le_antisymm b a)
  · have a := lo 1
    rw [show 1+1 = (2:ℕ) by rfl, Compactness.radialData_singularValue_two] at a
    exact congrArg (· ^ 2 : ℝ → ℝ) (le_antisymm ((hi 1).trans (third_bound D)) a)

end FiniteMember

/-- The finite member in a fixed chart. The two chart isometries may
depend on the index. The factor p is PQ, not the lifted kernel scale. -/
def FiniteChart {μ η : Measure ℝ} (A : Riesz.L2 η →L[ℝ] Riesz.L2 μ) (g : ℝ) : Prop :=
  ∃ (D : Global.RadialData) (p : ℝ)
    (U : Riesz.L2 D.ν ≃ₗᵢ[ℝ] Riesz.L2 η) (V : Riesz.L2 D.μ ≃ₗᵢ[ℝ] Riesz.L2 μ),
    0 < p ∧ p * D.second = 1 ∧ g = p * D.third ∧
    A = √p • (Compactness.isoCLM V ∘L deflated D ∘L Compactness.isoCLM U.symm)

theorem FiniteChart.values {μ η : Measure ℝ} {A : Riesz.L2 η →L[ℝ] Riesz.L2 μ} {g : ℝ}
    (h : FiniteChart A g) : ‖A‖ = 1 ∧ g = (A.singularValue 1 : ℝ)^2 := by
  obtain ⟨D,p,U,V,hp,h₂,h₃,eq⟩ := h
  have vals (i : ℕ) : (A.singularValue i : ℝ)^2 =
      p * ((deflated D).singularValue i : ℝ)^2 := by
    rw [eq,ContinuousLinearMap.singularValue_smul,Compactness.singularValue_unitary_conj,
      NNReal.coe_mul,coe_nnnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hp.le]
  have h0 := vals 0
  rw [ContinuousLinearMap.singularValue_zero,ContinuousLinearMap.singularValue_zero,
    coe_nnnorm,coe_nnnorm,(deflated_values D).1,h₂] at h0
  exact ⟨by nlinarith [norm_nonneg A],by rw [vals, (deflated_values D).2, h₃]⟩

/-- In the fixed chart the probability constant corresponds to the
square root of the output density. Thus projection centers every output. -/
theorem ProjectedFamily.centered {μ η : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {α : ℝ} (F : ProjectedFamily μ η n α) (h : (F.fromLine†) (Riesz.unitFn μ) = F.u)
    (x : Riesz.L2 η) : Riesz.Centered (F.limitOp x) := by
  have sa : (off F.u)† = off F.u := by simp [off, ContinuousLinearMap.adjoint_id]
  rw [Riesz.Centered, ← Riesz.unit_inner]
  change ⟪F.fromLine (F.c • off F.u (F.paired (F.toLine x))),Riesz.unitFn μ⟫ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,h,real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right,sa,off_self,inner_zero_right,mul_zero]

/-! ## Identification on finite initial balls -/

section LogChart
variable {μ η : Measure ℝ} {n : ℕ} {α q : ℝ} {B V W : ℝ → ℝ}

/-- Output coordinate change. The inverse identity only matters where
the limiting density is positive. -/
def OutputChart (F : ProjectedFamily μ η n α) (W : ℝ → ℝ) : Prop :=
  (∀ᵐ t, F.A₀ t ^ 2 = exp ((n:ℝ)*t) * W t) ∧
  ∀ z : Line, ∀ᵐ t, F.A₀ t ≠ 0 → F.fromLine z (exp t) * F.A₀ t = z t

/-- The two input factors are kept separate. Their product has the
power q, the exponent of the source in the truncated potential. -/
def InputChart (F : ProjectedFamily μ η n α) (B : ℝ → ℝ) (q : ℝ) : Prop :=
  (∀ᵐ t, F.b₀ t = B t ^ ((q-1)/2)) ∧
  ∀ w : Riesz.L2 η, ∀ᵐ t, F.toLine w t = B t ^ ((q+1)/2) * w (exp t)

theorem chart_constant [IsProbabilityMeasure μ] (F : ProjectedFamily μ η n α)
    (hc : Continuous W) (hμ : μ = radialMeasure n W) (hout : OutputChart F W) :
    (F.fromLine†) (Riesz.unitFn μ) = F.u := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right,Riesz.unit_inner,MeasureTheory.L2.inner_def]
  have e (v : ℝ → ℝ) : (∫ r, v r ∂μ) =
      ∫ t, (ENNReal.ofReal (exp ((n:ℝ)*t)*W t)).toReal * v (exp t) := by
    rw [hμ,radialMeasure,(measurable_exp.measurableEmbedding exp_injective).integral_map,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun t => ENNReal.ofReal (exp ((n:ℝ)*t)*W t)) by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [hout.1,hout.2 z,F.root₀] with t h a v
  rw [← h, ENNReal.toReal_ofReal (sq_nonneg _),Real.inner_apply,v]
  by_cases hn : F.A₀ t = 0
  · simp [hn]
  rw [← a hn]
  ring

private theorem bounded_pullback (he : η = log_marginal B q) (hc : Continuous B)
    (hb : ∀ x, 0 < B x) {w : Riesz.L2 η} {b C : ℝ}
    (h : ∀ᵐ y ∂η, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) :
    ∀ᵐ t, ‖w (exp t)‖ ≤ C ∧ (exp t ∉ Iio b → w (exp t) = 0) := by
  have a (p : ℝ → Prop) (hp : ∀ᵐ y ∂η, p y) : ∀ᵐ t, p (exp t) := by
    rw [he,log_marginal,(measurable_exp.measurableEmbedding exp_injective).ae_map_iff,
      ae_withDensity_iff (show Measurable (fun t => ENNReal.ofReal (B t^(q+1))) by fun_prop)] at hp
    exact hp.mono fun t ht => ht (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (hb _) _)).ne'
  exact a _ h

private theorem integrable_step_test (he : η = log_marginal B q) (hc : Continuous B)
    (hb : ∀ x, 0 < B x) (hq : 0 < q) {w : Riesz.L2 η} {b C : ℝ}
    (h : ∀ᵐ y ∂η, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) :
    Integrable ((Ioi (0:ℝ)).indicator (fun t => B t ^ q * w (exp t))) := by
  let r := log (max 1 b)
  have p : 0 < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have u := bounded_pullback he hc hb h
  have i : IntegrableOn (fun t => B t^q * w (exp t)) (Ioc 0 r) :=
    ((((Real.continuous_rpow_const hq.le).comp hc).integrableOn_Icc (a := 0) (b := r)).mono_set
      Ioc_subset_Icc_self).mul_bdd
      ((Lp.stronglyMeasurable w).measurable.comp measurable_exp).aestronglyMeasurable
      (c := C) ((ae_restrict_of_ae u).mono fun _ ht => ht.1)
  refine (i.integrable_indicator measurableSet_Ioc).congr ?_
  filter_upwards [u] with t ht
  by_cases h₀ : 0 < t
  · by_cases h₁ : t ≤ r
    · simp [h₀,h₁]
    have e : b ≤ exp t := (le_max_right _ _).trans
      ((exp_log p).symm.trans_le (exp_le_exp.mpr (le_of_not_ge h₁)))
    simp [h₀,h₁,ht.2 (mt mem_Iio.mp (not_lt.mpr e))]
  · simp [h₀]

private theorem endpoint_test (F : ProjectedFamily μ η n α)
    (he : η = log_marginal B q) (hc : Continuous B) (hb : ∀ x, 0 < B x)
    (hV : ∀ y, 0 < y → 0 < V y)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) (w : Riesz.L2 η) (t : ℝ) :
    (∫ y, endpointKernel (.series n α F.hp F.ho.le) V (exp t) y * w y ∂η) =
      ∫ s, seriesLag n α ((n:ℝ)-α) 0 (t-s) * (B s ^ q * w (exp s)) := by
  have e (v : ℝ → ℝ) : (∫ y, v y ∂η) = ∫ s, B s ^ (q+1) * v (exp s) := by
    rw [he,log_marginal,(measurable_exp.measurableEmbedding exp_injective).integral_map,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun t => ENNReal.ofReal (B t ^ (q+1))) by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (hb _).le _),smul_eq_mul]
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne t] with s hs
  simp only [endpointKernel,sphere_series hs.symm,Real.rpow_add_one (hb s).ne' q]
  have hv := hV _ (exp_pos s)
  rw [hB,neg_mul,exp_neg]
  field_simp

private theorem paired_action (F : ProjectedFamily μ η n α)
    (he : η = log_marginal B q) (hc : Continuous B) (hb : ∀ x, 0 < B x)
    (hV : ∀ y, 0 < y → 0 < V y)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) (hin : InputChart F B q)
    (w : Riesz.L2 η)
    (hi : Integrable ((Ioi (0:ℝ)).indicator (fun t => B t ^ q * w (exp t)))) :
    ∀ᵐ t, F.paired (F.toLine w) t = F.A₀ t *
      ((∫ y, endpointKernel (.series n α F.hp F.ho.le) V (exp t) y * w y ∂η) -
        ∫ s, (Ioi (0:ℝ)).indicator (fun z => B z ^ q * w (exp z)) s) := by
  let k := seriesLag n α ((n:ℝ)-α) 0
  let H s := B s^q * w (exp s)
  let X := (Ioi (0:ℝ)).indicator H
  filter_upwards [F.kernels.2.1 (F.toLine w)] with t ht
  let L s := projected k F.A₀ F.b₀ t s * F.toLine w s
  have i : Integrable L := ht.1
  have u : (fun s => L s + F.A₀ t * X s) =ᵐ[volume] fun s => F.A₀ t * (k (t-s) * H s) := by
    filter_upwards [hin.1,hin.2 w] with s b p
    have e : F.b₀ s * F.toLine w s = H s := by
      rw [b,p,← mul_assoc,← rpow_add (hb s),show (q-1)/2+(q+1)/2 = q by ring]
    dsimp only [L,projected,X]
    rw [← e]
    by_cases h : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr h),← e,ite_eq_left h]
      ring
    rw [indicator_of_notMem (mt mem_Ioi.mp h),ite_eq_right h]
    ring
  have a := integral_congr_ae u
  rw [integral_add i (hi.const_mul (F.A₀ t)), integral_const_mul,integral_const_mul] at a
  rw [ht.2,endpoint_test F he hc hb hV hB w,mul_sub]
  exact eq_sub_of_add_eq a

/-- For a bounded test supported on an initial ball, the removed step
and the rank-one projection each contribute a scalar independent of r.
The input marginal need not have finite mass. -/
theorem ProjectedFamily.centered_rows (F : ProjectedFamily μ η n α)
    (cW : Continuous W) (hμ : μ = radialMeasure n W) (hout : OutputChart F W)
    (he : η = log_marginal B q) (hc : Continuous B) (hb : ∀ x, 0 < B x) (hq : 0 < q)
    (hV : ∀ y, 0 < y → 0 < V y)
    (hB : ∀ t, B t = exp (((n:ℝ)-α)*t)*V (exp t)) (hin : InputChart F B q) :
    CenteredRows F.limitOp (endpointKernel (.series n α F.hp F.ho.le) V) F.c := by
  rintro w ⟨b,C,h⟩
  have hi := integrable_step_test he hc hb hq h
  have action := paired_action F he hc hb hV hB hin w hi
  let z := F.paired (F.toLine w)
  let d : ℝ := (‖F.u‖^2)⁻¹ * ⟪F.u,z⟫
  let E := ∫ s, (Ioi (0:ℝ)).indicator (fun y => B y ^ q * w (exp y)) s
  let L : Line := F.c • (z - d • F.u)
  have eq : F.limitOp w = F.fromLine L := by
    change F.fromLine (F.c • (z - (‖F.u‖^2)⁻¹ • (⟪F.u,z⟫ • F.u))) = _
    unfold L d
    rw [mul_smul]
  refine ⟨F.c * (E+d), ?_⟩
  rw [eq]
  have pull (P : ℝ → Prop) (hp : ∀ᵐ t, exp ((n:ℝ)*t) * W t ≠ 0 → P (exp t)) :
      ∀ᵐ r ∂μ, P r := by
    rw [hμ,radialMeasure,(measurable_exp.measurableEmbedding exp_injective).ae_map_iff,
      ae_withDensity_iff (show Measurable (fun t => ENNReal.ofReal (exp ((n:ℝ)*t)*W t)) by fun_prop)]
    filter_upwards [hp] with t ht
    intro hn
    exact ht (fun h0 => hn (by rw [h0,ENNReal.ofReal_zero]))
  refine pull (fun r => F.fromLine L r =
    F.c * (∫ y, endpointKernel (.series n α F.hp F.ho.le) V r y * w y ∂η) - F.c * (E+d)) ?_
  filter_upwards [hout.1,hout.2 L,F.root₀,action,
    Lp.coeFn_smul F.c (z - d • F.u), Lp.coeFn_sub z (d • F.u),
    Lp.coeFn_smul d F.u] with t dens back root row c1 c2 c3
  intro hn
  have ne : F.A₀ t ≠ 0 := by
    intro heq
    apply hn
    rw [← dens,heq]
    simp
  apply mul_right_cancel₀ ne
  rw [back ne]
  unfold L
  rw [c1, Pi.smul_apply, smul_eq_mul, c2, Pi.sub_apply, c3, Pi.smul_apply,
    smul_eq_mul,root]
  unfold z E
  rw [row]
  ring

end LogChart

/-- One endpoint extraction in physical variables. W is the decreasing
radial source in log coordinates (including the surface area). B, the
far-end normalization and both potential monotonicity statements are
recovered from the two radial measures and the integral equation. -/
structure EdgeLimit (g : ℕ → ℝ) where
  n : ℕ
  α : ℝ
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  q : ℝ
  hq : 0 < q
  critical : ((n:ℝ)-α)*(q+1) = (n:ℝ)
  μ : Measure ℝ
  η : Measure ℝ
  W : ℝ → ℝ
  source : μ = radialMeasure n W
  prob : IsProbabilityMeasure μ
  continuous : Continuous W
  nonnegative : ∀ t, 0 ≤ W t
  decreasing : Antitone W
  bounded : ∃ C, ∀ t, W t ≤ C
  V : ℝ → ℝ
  positive : ∀ s, 0 < s → 0 < V s
  measurable : Measurable V
  regular : Continuous (fun t => V (exp t))
  bound : ∃ C, ∀ t, V (exp t) ≤ C
  potential : ∀ s, 0 < s →
    Integrable (fun r => sphere (.series n α hp ho.le) r s) μ ∧
    (∫ r, sphere (.series n α hp ho.le) r s ∂μ) = V s
  density : η = log_marginal (fun t => exp (((n:ℝ)-α)*t)*V (exp t)) q
  F : ProjectedFamily μ η n α
  output : OutputChart F W
  finiteChart : ∀ j, FiniteChart (F.seq j) (g j)
  input : InputChart F (fun t => exp (((n:ℝ)-α)*t)*V (exp t)) q

/-- The two largest values of the projected limit cannot both be one. -/
theorem EdgeLimit.gap {g : ℕ → ℝ} (d : EdgeLimit g) :
    Tendsto g atTop (𝓝 ((d.F.limitOp.singularValue 1 : ℝ)^2)) ∧ (d.F.limitOp.singularValue 1 : ℝ)^2 < 1 := by
  let _ := d.prob
  let Ω := Global.SphericalMean.series d.n d.α d.hp d.ho.le
  let B t := exp (((d.n:ℝ)-d.α)*t)*d.V (exp t)
  have hB (t) : B t = exp (((d.n:ℝ)-d.α)*t)*d.V (exp t) := rfl
  obtain ⟨_,bW⟩ := d.bounded
  obtain ⟨_,bV⟩ := d.bound
  have pot := d.potential
  have prob := d.prob
  rw [d.source] at pot prob
  have reg : NullSingletonClass d.μ ∧ (∀ᵐ t ∂d.μ, 0 < t) := by
    rw [d.source]
    exact exp_measure_law _
  obtain ⟨atom,supp⟩ := reg
  have anti := radial_potential_antitone d.hp d.ho d.continuous d.nonnegative
    d.decreasing bW pot
  have hb := radial_tail d.hp d.ho d.continuous d.nonnegative d.decreasing prob
    (fun s hs => (pot s hs).2) hB
  have leftInt := prefix_integrable d.hq d.critical (d.hp.trans (lt_min_iff.mp d.ho).2)
    d.positive d.regular bV hB
  have pb (t) : 0 < B t := mul_pos (exp_pos _) (d.positive _ (exp_pos _))
  have law := log_marginal_law hb pb leftInt
  dsimp only at law
  rw [← d.density] at law
  obtain ⟨inst,finite,infinite,supp',initial⟩ := law
  have dec (s : ℝ) (hs : 0 < s) :
      AntitoneOn (fun r => H d.η (endpointKernel Ω d.V r) s) (Ioo 0 s) := by
    rw [d.density]
    exact prefix_antitone d.hp d.ho d.hq d.critical d.positive d.regular anti bV hB hs
  obtain ⟨lim,comp⟩ := d.F.convergence
  have ht : ‖d.F.limitOp‖ = 1 := tendsto_nhds_unique lim.norm
    (tendsto_const_nhds.congr (fun j => (d.finiteChart j).values.1.symm))
  have col (s) (hs : 0 < s) : Marginal d.μ (Function.swap (endpointKernel Ω d.V) s) :=
    normalized_column (d.potential s hs).1 (d.potential s hs).2 (d.positive s hs)
  obtain ⟨left,right⟩ := normalized_smaller (show subcritical Ω from d.ho) d.positive anti
  obtain ⟨joint,rows⟩ := prefix_columns finite supp supp' d.positive
    (measurable_series_kernel d.hp d.ho.le d.measurable) col
  have hp : ∀ᵐ r ∂d.μ, ∀ᵐ s ∂d.η, 0 < d.F.c * L d.μ d.η (endpointKernel Ω d.V) r s := by
    filter_upwards [supp, rows, Hardy.positive_ae (μ := d.μ)] with r hr i pr
    filter_upwards [supp', d.η.ae_ne r] with s hs hne
    exact mul_pos d.F.cpos (edge_positive finite supp supp' col (joint s)
      (i s) left right (dec s hs) pr (initial s hs) hr hs hne.symm)
  have cb : Continuous B := Continuous.mul (by fun_prop) d.regular
  have hconst := chart_constant d.F d.continuous d.source d.output
  have rep := d.F.centered_rows d.continuous d.source d.output d.density cb pb d.hq
    d.positive hB d.input
  have lt := endpoint_simple finite infinite (d.F.centered hconst) comp
    (represents_of_annular supp' hp (conjugate_on_annuli finite infinite supp'
      initial col joint rows rep)) hp
    (by rw [ht]; norm_num)
  rw [ContinuousLinearMap.singularValue_zero] at lt
  have b : (d.F.limitOp.singularValue 1 : ℝ) < 1 := (NNReal.coe_lt_coe.mpr lt).trans_eq ht
  have h := (ContinuousLinearMap.continuous_singularValue 1).continuousAt.tendsto.comp lim
  exact ⟨((NNReal.continuous_coe.continuousAt.tendsto.comp h).pow 2).congr
    (fun j => (d.finiteChart j).values.2.symm), by nlinarith [NNReal.coe_nonneg (d.F.limitOp.singularValue 1)]⟩

/-- Theorem 2(ii), given interior continuity, the Morse normalization and
endpoint compactness in the sense above. No continuous endpoint extension
or uniqueness of the limiting profile is required. -/
theorem uniform_gap (P Q lam₃ : ℝ → ℝ)
    (cont : ContinuousOn (fun c => P c * Q c * lam₃ c) (Ioo 0 1))
    (interior : ∀ c ∈ Ioo (0:ℝ) 1, ∃ R : Global.RadialData, 0 < P c * Q c ∧
      P c * Q c * R.second = 1 ∧ lam₃ c = R.third)
    (ends : ∀ (u : ℕ → ℝ), (∀ i, u i ∈ Ioo (0:ℝ) 1) →
      (Tendsto u atTop (𝓝 0) ∨ Tendsto u atTop (𝓝 1)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Nonempty (EdgeLimit (fun i => P (u (φ i)) * Q (u (φ i)) * lam₃ (u (φ i))))) :
    sSup ((fun c => P c * Q c * lam₃ c) '' Ioo 0 1) < 1 := by
  let g := fun c => P c * Q c * lam₃ c
  have point (c) (hc : c ∈ Ioo (0:ℝ) 1) : g c < 1 := by
    obtain ⟨R,hp,hm,hval⟩ := interior c hc
    unfold g
    rw [hval]
    exact R.morse_gap hp hm
  have ne : (g '' Ioo (0:ℝ) 1).Nonempty := (nonempty_Ioo.mpr zero_lt_one).image g
  by_contra! hn
  have pick (j : ℕ) : ∃ x ∈ Ioo (0:ℝ) 1, 1 - 1 / ((j:ℝ)+1) < g x := by
    by_contra! bad
    have b : sSup (g '' Ioo (0:ℝ) 1) ≤ 1 - 1 / ((j:ℝ)+1) :=
      csSup_le ne (by rintro _ ⟨x,hx,rfl⟩; exact bad x hx)
    exact (not_lt_of_ge (le_trans hn b)) (sub_lt_self _ (by positivity))
  choose u hu h using pick
  have l : Tendsto (g ∘ u) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at z
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le z tendsto_const_nhds
      (fun i => (h i).le) (fun i => (point _ (hu i)).le)
  obtain ⟨c,hc,ψ,hs,t⟩ := isCompact_Icc.tendsto_subseq
    (fun i => Ioo_subset_Icc_self (hu i))
  by_cases m : c ∈ Ioo (0:ℝ) 1
  · have e := (cont c m).tendsto.comp (t.mono_right (le_of_eq (nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds m)).symm))
    exact (point c m).ne (tendsto_nhds_unique e (l.comp hs.tendsto_atTop))
  have endpt : c = 0 ∨ c = 1 := by
    simp only [mem_Icc,mem_Ioo] at hc m
    grind
  obtain ⟨φ,hφ,⟨d⟩⟩ := ends (u ∘ ψ) (fun i => hu (ψ i))
    (by rcases endpt with e | e
        · left; rwa [← e]
        · right; rwa [← e])
  exact d.gap.2.ne (tendsto_nhds_unique d.gap.1
    ((l.comp hs.tendsto_atTop).comp hφ.tendsto_atTop))

/-! ## Closed alternatives in a sublinear valley -/

section Valleys
variable {P Q R c K u v N L a δ : ℝ}

private theorem power_sum_bound (hc : 0 < c) (hq : 0 < Q)
    (hu : 0 < u) (hl : 0 < L) (hv : 0 < v) (b : v ≤ c * (L + u ^ R)) :
    v ^ Q ≤ (2*c)^Q * (L^Q + u^(R*Q)) := by
  rw [Real.rpow_mul hu.le]
  rcases le_total L (u^R) with h | h
  · have e : v ≤ 2*c * u^R := by nlinarith
    have p := Real.rpow_le_rpow hv.le e hq.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at p
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have e : v ≤ 2*c * L := by nlinarith
    have p := Real.rpow_le_rpow hv.le e hq.le
    rw [Real.mul_rpow (by positivity) hl.le] at p
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

def valleyConstant (c Q : ℝ) := c * (c * (1+(2*c)^(Q+1)) + (2*c)^Q)

/-- Eliminate N and v in (5.9). R stands for b/a. -/
theorem valley_reduce (hc : 0 < c) (hq : 0 < Q) (hu : 0 < u) (hl : 0 < L) (hv : 0 < v)
    (ex : R * (Q+1) = P+1) (cut : L * N ≤ c * (u^(P+1) + v^(Q+1)))
    (b : v ≤ c * (L + u ^ R)) (d : u ≤ c * (N + v^Q)) :
    u ≤ valleyConstant c Q * (L^Q + u^(R*Q) + u^(P+1)/L) := by
  let E := (2*c)^(Q+1)
  let F := (2*c)^Q
  have pe : 0 < E := by unfold E; positivity
  have pf : 0 < F := by unfold F; positivity
  have z := power_sum_bound hc (show 0 < Q+1 by positivity) hu hl hv b
  rw [ex,Real.rpow_add_one hl.ne'] at z
  have e : N ≤ c * (E * L^Q + (1+E) * (u^(P+1)/L)) := by
    apply le_of_mul_le_mul_right _ hl
    calc
      _ = L*N := mul_comm _ _
      _ ≤ c * (u^(P+1) + E * (L^Q * L + u^(P+1))) :=
        cut.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl z) hc.le)
      _ = _ := by field_simp; ring
  have f := power_sum_bound hc hq hu hl hv b
  refine d.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add e f) hc.le) ?_)
  change c * (_ + F * _) ≤ c * (c * (1+E) + F) * _
  rw [mul_assoc c (c * _ + F)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  nlinarith only [show 0 ≤ c * L^Q by positivity, show 0 ≤ c * (1+E) * u^(R*Q) by positivity,
    show 0 ≤ F * (u^(P+1)/L) by positivity]

private theorem small_power (hu : 0 < u) (hle : u ≤ δ) (h : 1 < R) :
    u^R ≤ δ^(R-1)*u := by
  have e := Real.rpow_le_rpow hu.le hle (sub_nonneg.mpr h.le)
  rw [Real.rpow_sub_one hu.ne'] at e
  exact (div_le_iff₀ hu).mp e

theorem valley_choice (hK : 4*c ≤ K) (hu : 0 < u) (hl : 0 < L)
    (hsmall : 4*c * u^R ≤ u)
    (he : u ≤ c * (L^Q + u^R + u^(P+1)/L)) :
    u ≤ K * L^Q ∨ L ≤ K * u^P := by
  by_contra! h
  have e : 4*c * (u^(P+1)/L) < u := by
    rw [← mul_div_assoc,div_lt_iff₀ hl,Real.rpow_add_one hu.ne']
    have b := (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ u^P)).trans_lt h.2
    nlinarith only [mul_lt_mul_of_pos_right b hu]
  have f := (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ L^Q)).trans_lt h.1
  linarith only [e,f,hsmall,he,hu]

theorem valley_exclusive (hK : 0 < K) (hu : 0 < u) (hl : 0 < L) (hq : 0 < Q)
    (hs : K^(1+Q) * u^(P*Q-1) < 1) (a₁ : u ≤ K * L^Q) (a₂ : L ≤ K * u^P) : False := by
  have b := a₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le a₂ hq.le) hK.le)
  rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hu.le] at b
  rw [Real.rpow_add hK,Real.rpow_one,Real.rpow_sub_one hu.ne',← mul_div_assoc,
    div_lt_iff₀ hu,one_mul] at hs
  exact hs.not_ge (by rwa [mul_assoc])

/-- Uniform over the component. Constants depend only on the scalar
comparison bounds and the exponents, not on the functions or the component.
The two derivative conclusions also rule out the wrong orientation. -/
theorem valley_component (hc : 0 < c) (ha : 0 < a) (hq : 0 < Q)
    (hpq : 1 < P*Q) (hr : 1 < R*Q) (ex : R*(Q+1) = P+1) :
    ∃ K > 0, ∃ δ > 0, ∀ (S : Set ℝ) (u v L N : ℝ → ℝ),
      IsPreconnected S → Continuous u → Continuous L →
      (∀ t ∈ S, 0 < u t ∧ u t ≤ δ ∧ 0 < v t ∧ 0 < L t ∧
        L t * N t ≤ c * (u t ^ (P+1) + v t ^ (Q+1)) ∧
        v t ≤ c * (L t + u t ^ R) ∧ u t ≤ c * (N t + v t ^ Q) ∧
        HasDerivAt L (u t ^ P - a * L t) t ∧ HasDerivAt N (a * N t - v t ^ Q) t) →
      (∀ t ∈ S, u t ≤ K * L t ^ Q ∧ K * u t ^ P < L t ∧ deriv L t ≤ -(a/2) * L t) ∨
      (∀ t ∈ S, L t ≤ K * u t ^ P ∧ K * L t ^ Q < u t ∧ a/2 * N t ≤ deriv N t) := by
  let d := valleyConstant c Q
  have hd : 0 < d := by unfold d valleyConstant; positivity
  let K := max (4*d) (2/a)
  have hk : 4*d ≤ K := le_max_left _ _
  have kp : 0 < K := (show 0 < 4*d by positivity).trans_le hk
  have ka : 2 ≤ K * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  let E := (2*c)^Q
  have ep : 0 < E := by unfold E; positivity
  have z (r : ℝ) (h : 1 < r) : Tendsto (fun x : ℝ => x^(r-1)) (𝓝 0) (𝓝 0) := by
    have w := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const
      (p := r-1) (Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : r-1 ≠ 0)] using w
  have z₁ := (z (R*Q) hr).const_mul (4*d)
  have z₂ := (z (P*Q) hpq).const_mul (K^(1+Q))
  have z₃ := (((z (P*Q) hpq).const_mul (K^Q)).add (z (R*Q) hr)).const_mul ((2+a)*c*E)
  simp only [mul_zero,add_zero] at z₁ z₂ z₃
  have ev := ((z₁.eventually (gt_mem_nhds zero_lt_one)).and
    (z₂.eventually (gt_mem_nhds zero_lt_one))).and (z₃.eventually (gt_mem_nhds ha))
  obtain ⟨δ,hδ,low⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨K,kp,δ/2,by positivity,?_⟩
  intro S u v L N hs cu cl h
  let A := {t | u t ≤ K * L t ^ Q}
  let B := {t | L t ≤ K * u t ^ P}
  have p : 0 < P := pos_of_mul_pos_left (by linarith : 0 < P*Q) hq.le
  have ca : IsClosed A := isClosed_le cu
    (continuous_const.mul ((Real.continuous_rpow_const hq.le).comp cl))
  have cb : IsClosed B := isClosed_le cl
    (continuous_const.mul ((Real.continuous_rpow_const p.le).comp cu))
  have lo (t) (ht : t ∈ S) := low (y := u t) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (h t ht).1]; linarith [(h t ht).2.1])
  have cover : S ⊆ A ∪ B := by
    intro t ht
    obtain ⟨hu,_,hv,hl,cut,b,e,_⟩ := h t ht
    have sm : 4*d * u t ^ (R*Q) ≤ u t := by
      have w := (lo t ht).1.1
      rw [Real.rpow_sub_one hu.ne',← mul_div_assoc,div_lt_iff₀ hu,one_mul] at w
      exact w.le
    exact valley_choice hk hu hl sm (valley_reduce hc hq hu hl hv ex cut b e)
  have dis (t) (ht : t ∈ S) (x : t ∈ A) (y : t ∈ B) : False :=
    valley_exclusive kp (h t ht).1 (h t ht).2.2.2.1 hq (lo t ht).1.2 x y
  have empty : S ∩ (A ∩ B) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun t ht => dis t ht.1 ht.2.1 ht.2.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs A B ca cb cover empty with hA | hB
  · left
    intro t ht
    obtain ⟨hu,_,_,_,_,_,_,dl,_⟩ := h t ht
    have gt : K * u t ^ P < L t := lt_of_not_ge (dis t ht (hA ht))
    refine ⟨hA ht,gt,?_⟩
    rw [dl.deriv]
    nlinarith only [mul_le_mul_of_nonneg_right ka (Real.rpow_pos_of_pos hu P).le,
      mul_lt_mul_of_pos_left gt ha]
  · right
    intro t ht
    obtain ⟨hu,_,hv,hl,_,b,e,_,dn⟩ := h t ht
    refine ⟨hB ht,lt_of_not_ge (fun hx => dis t ht hx (hB ht)),?_⟩
    have z := power_sum_bound hc hq hu hl hv b
    have ll := Real.rpow_le_rpow hl.le (show L t ≤ K * u t ^ P from hB ht) hq.le
    rw [Real.mul_rpow kp.le (by positivity), ← Real.rpow_mul hu.le] at ll
    have z' : v t ^ Q ≤ E * (K^Q * u t ^ (P*Q) + u t ^ (R*Q)) :=
      z.trans (mul_le_mul_of_nonneg_left (add_le_add ll le_rfl) ep.le)
    have s := mul_lt_mul_of_pos_right (lo t ht).2 hu
    rw [mul_assoc _ _ (u t), add_mul _ _ (u t), mul_assoc (K^Q),
      Real.rpow_sub_one hu.ne',Real.rpow_sub_one hu.ne',
      div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hu.ne'] at s
    have w := mul_le_mul_of_nonneg_left z' (show 0 ≤ (2+a)*c by positivity)
    rw [dn.deriv]
    apply le_of_mul_le_mul_left _ hc
    linarith only [w,s,mul_le_mul_of_nonneg_left e ha.le]

end Valleys

section ValleyBounds
variable {a b P Q γ ω α c M : ℝ} {n : ℕ} {u v : ℝ → ℝ}

/-- Split the future integral at the point where the exponential upper
bound for u reaches 1. There is no restriction on the size of u(t). -/
theorem valley_future (ha : 0 < a) (hb : 0 < b) (hd : b < a*P) (hu : Profile P u)
    (hM : ∀ s, u s ≤ M) (scale : ∀ t s, t < s → u s ≤ exp (a*(s-t)) * u t) (t : ℝ) :
    future b (fun s => u s^P) t ≤ (1/(a*P-b) + M^P/b) * u t^(b/a) := by
  let T := t - log (u t) / a
  let x := u t^(b/a)
  have hx : 0 < x := rpow_pos_of_pos (hu.pos _) _
  have hm := (hu.pos t).trans_le (hM t)
  have ex : x = exp (b*(t-T)) := by
    rw [show x = exp (log (u t)*(b/a)) from Real.rpow_def_of_pos (hu.pos t) _]
    congr 1
    dsimp [T]
    field_simp
    ring
  let F := (Ioi t).indicator (fun s => exp (b*t) * (exp (-b*s) * u s^P))
  have i : Integrable F :=
    IntegrableOn.integrable_indicator ((future_int hb hu.source.integ t).const_mul (exp (b*t)))
      measurableSet_Ioi
  have l : (∫ s in Iic T, F s) ≤ x * (1/(a*P-b)) := by
    obtain ⟨j,k⟩ := past_exp (sub_pos.mpr hd) T
    rw [← k, ← integral_const_mul]
    refine integral_mono_ae i.integrableOn (j.const_mul _) (ae_of_all _ fun s => ?_)
    dsimp [F]
    by_cases st : t < s
    · rw [indicator_of_mem (mem_Ioi.mpr st)]
      have us : u s ≤ exp (a*(s-T)) := by
        refine (scale t s st).trans_eq ?_
        conv_lhs => rhs; rw [← Real.exp_log (hu.pos t)]
        rw [← exp_add]
        congr 1
        dsimp [T]
        field_simp
        ring
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu.pos s).le us hu.exponent.le) (exp_pos _).le)
        (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_mul,ex, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem (mt mem_Ioi.mp st)]
      positivity
  have r : (∫ s in Ioi T, F s) ≤ x * M^P * (1/b) := by
    have j : IntegrableOn (fun s => exp (-b*(s-T))) (Ioi T) := by
      simp_rw [mul_sub,exp_sub]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) T).div_const _
    have k : (∫ s in Ioi T, exp (-b*(s-T))) = 1/b := by
      simp_rw [mul_sub,exp_sub]
      rw [integral_div,integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
      field_simp
    rw [← k, ← integral_const_mul]
    refine integral_mono_ae i.integrableOn (j.const_mul _) (ae_of_all _ fun s => ?_)
    dsimp [F]
    by_cases st : t < s
    · rw [indicator_of_mem (mem_Ioi.mpr st)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hu.pos s).le (hM s) hu.exponent.le) (exp_pos _).le)
        (exp_pos _).le).trans_eq ?_
      rw [← mul_assoc,← exp_add,mul_right_comm x,ex,← exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem (mt mem_Ioi.mp st)]
      positivity
  have z := integral_add_compl (measurableSet_Iic (a := T)) i
  rw [compl_Iic] at z
  have f : future b (fun s => u s ^ P) t = ∫ s, F s := by
    rw [future, show (∫ s, F s) = _ from integral_indicator measurableSet_Ioi, integral_const_mul]
  rw [f,← z]
  exact (add_le_add l r).trans_eq (by dsimp [x]; ring)

/-- The second history estimate needed in (5.9) uses b − aQ > 0. -/
theorem valley_past (hb : 0 < b) (hd : a*Q < b) (hv : Profile Q v)
    (hc : 0 < c) (scale : ∀ t s, s < t → v s ≤ exp (a*(t-s)) * (c * v t)) (t : ℝ) :
    past b (fun s => v s^Q) t ≤ 1/(b-a*Q) * (c * v t)^Q := by
  obtain ⟨i,e⟩ := past_exp (sub_pos.mpr hd) t
  rw [← setIntegral_congr_set Iio_ae_eq_Iic] at e
  rw [past, ← integral_const_mul, ← e, ← integral_mul_const]
  refine integral_mono_ae ((past_int hb hv.source.integ t).const_mul _)
    ((i.mono_set Iio_subset_Iic_self).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with s st
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hv.pos s).le (scale t s st) hv.exponent.le) (exp_pos _).le)
    (exp_pos _).le).trans_eq ?_
  rw [Real.mul_rpow (exp_pos _).le (mul_pos hc (hv.pos t)).le, ← Real.exp_mul, ← mul_assoc,
    ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

variable {d D : ℝ} {F : ℝ → ℝ}

/-- Retaining just the constant spherical coefficient gives both lower bounds
in (5.9), with the normalization of the source equation. -/
theorem first_mode_le (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (hd : 0 < d)
    (h : Source F) (eq : Modes n α a b d F u) (t : ℝ) :
    d * mode a b F t ≤ u t := by
  simpa using le_hasSum (eq t) 0 (fun j _ =>
    mul_nonneg (mul_pos hd (Riesz.a_pos hp ho j)).le (h.mode_nn _ _ _))

private def weight (a b z : ℝ) := exp (-a * max z 0 - b * max (-z) 0)

private theorem weight_history (ha : 0 < a) (hb : 0 < b) (h : Source F) (t : ℝ) :
    Integrable (fun s => weight a b (t-s) * F s) ∧
    (∫ s, weight a b (t-s) * F s) = mode a b F t := by
  have e : historyTerm a b t F =ᵐ[volume] fun s => weight a b (t-s) * F s := by
    filter_upwards [volume.ae_ne t] with s hs
    rcases lt_or_gt_of_ne hs with p | p
    · have q := sub_pos.mpr p
      simp only [historyTerm, weight, indicator_apply, mem_Iio, mem_Ioi,
        ite_eq_left p, ite_eq_right p.not_gt, max_eq_left q.le,
        max_eq_right (neg_nonpos.mpr q.le),mul_zero,add_zero,sub_zero,← mul_assoc,← exp_add]
      congr 2
      ring
    · have q := sub_neg.mpr p
      simp only [historyTerm, weight, indicator_apply, mem_Iio, mem_Ioi,
        ite_eq_left p, ite_eq_right p.not_gt, max_eq_right q.le,
        max_eq_left (neg_nonneg.mpr q.le),mul_zero,zero_add,← mul_assoc,← exp_add]
      congr 2
      ring
  obtain ⟨i,j⟩ := history_int ha hb.le h.integ t
  exact ⟨i.congr e, (integral_congr_ae e.symm).trans j⟩

/-- The past growth estimate of the two-sided exponential potential is exact. -/
theorem mode_backward (ha : 0 < a) (hb : 0 < b) (h : Source F)
    {s t : ℝ} (hst : s ≤ t) :
    mode a b F s ≤ exp (a*(t-s)) * mode a b F t := by
  obtain ⟨i,xi⟩ := weight_history ha hb h s
  obtain ⟨j,xj⟩ := weight_history ha hb h t
  rw [← xi, ← xj, ← integral_const_mul]
  refine integral_mono i (j.const_mul _) fun z => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.nonneg z)
  rw [weight,weight,← exp_add,exp_le_exp]
  have k : max (t-z) 0 ≤ max (s-z) 0 + (t-s) :=
    max_le (by linarith [le_max_left (s-z) 0]) (by linarith [le_max_right (s-z) 0])
  have l := max_le_max_left (α := ℝ) 0 (show -(t-z) ≤ -(s-z) by linarith)
  rw [max_comm 0, max_comm 0] at l
  linarith only [mul_le_mul_of_nonneg_left k ha.le, mul_le_mul_of_nonneg_left l hb.le]

/-- Logarithmic form of monotonicity of the underlying radial function. -/
def RadialDecrease (D : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ t s, t < s → F s ≤ exp (D*(s-t)) * F t

theorem RadialDecrease.source (hu : Profile P u) (h : RadialDecrease a u) :
    RadialDecrease (a*P) (fun t => u t ^ P) := by
  intro t s ts
  refine (rpow_le_rpow (hu.pos s).le (h t s ts) hu.exponent.le).trans_eq ?_
  rw [Real.mul_rpow (exp_pos _).le (hu.pos t).le,← Real.exp_mul]
  congr 2
  ring

private theorem radial_past_lower (ha : 0 < a) (hD : 0 < D) (h : Source F)
    (dec : RadialDecrease D F) (t : ℝ) :
    F (t-1) ≤ ((a+D)*exp a) * past a F t := by
  let T := t-1
  have hpos := add_pos ha hD
  obtain ⟨i,j⟩ := past_exp hpos T
  rw [← setIntegral_congr_set Iio_ae_eq_Iic] at j
  have m : exp (-a)*F T * (1/(a+D)) ≤ past a F t := by
    rw [past,← integral_const_mul, ← j,← integral_const_mul]
    have hi := (past_int ha h.integ t).const_mul (exp (-a*t))
    have sub : Iio T ⊆ Iio t := Iio_subset_Iio (by dsimp [T]; linarith)
    refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun x =>
      mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (h.nonneg x))) sub.eventuallyLE)
    refine integral_mono_ae ((i.mono_set Iio_subset_Iic_self).const_mul _)
      (hi.mono_measure (Measure.restrict_mono sub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with s st
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dec s T st) (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, mul_right_comm _ (F s), ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    dsimp [T]
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (a+D)*exp a))
  rw [exp_neg]
  dsimp [T]
  field_simp

private theorem lag_nonneg (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (a b z : ℝ) :
    0 ≤ seriesLag n α a b z := by
  by_cases hz : z = 0
  · simp [seriesLag, Compactness.cylG0, hz]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right hz]
  exact mul_nonneg (exp_pos _).le (Riesz.omega_pos hp ho.le
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))⟩).le

/-- The local mass is independent of the profile used to establish its finiteness. -/
def localLag (n : ℕ) (α a b : ℝ) :=
  (Ioo (-1) 1).indicator (seriesLag n α a b)

private theorem localLag_int (h : Source F) (hf : ∀ t, 0 < F t)
    (i : Integrable (fun s => seriesLag n α a b (0-s) * F s)) :
    Integrable (localLag n α a b) := by
  let g := fun s : ℝ => (F (-s))⁻¹
  have cg : Continuous g :=
    (h.diff.continuous.comp continuous_neg).inv₀ (fun x => (hf _).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    cg.continuousOn
  have j : IntegrableOn (fun s => g s * (seriesLag n α a b (0-(0-s)) * F (0-s)))
      (Ioo (-1) 1) := by
    refine (i.comp_sub_left 0).integrableOn.bdd_mul cg.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Ioo_subset_Icc_self hs)
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
  refine j.congr (ae_of_all _ fun x => ?_)
  dsimp [g]
  rw [zero_sub,zero_sub,neg_neg, mul_comm _ (F (-x)),inv_mul_cancel_left₀ (hf _).ne']

/-- Constants in the comparison with the zeroth mode. -/
def radialFactor (n : ℕ) (α a b D : ℝ) :=
  Riesz.omegaSer n α (exp (-1)) 1 +
    exp (2*D) * ((a+D)*exp a) * ∫ z, localLag n α a b z

private theorem localLag_nn (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (a b z : ℝ) :
    0 ≤ localLag n α a b z :=
  indicator_nonneg (fun z _ => lag_nonneg hp ho a b z) z

theorem radialFactor_pos (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (ha : 0 < a)
    (hD : 0 < D) (b : ℝ) : 0 < radialFactor n α a b D :=
  add_pos_of_pos_of_nonneg (Riesz.omega_pos hp ho.le
    ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩)
    (mul_nonneg (by positivity) (integral_nonneg (localLag_nn hp ho a b)))

/-- Upper comparison (2.1) for the cylindrical lag. A translated unit
neighborhood is charged to the earlier history at t−1. Outside it,
monotonicity of the spherical series gives a uniform kernel bound. -/
theorem radial_mode_upper (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hd : 0 < d)
    (h : Source F) (hf : ∀ t, 0 < F t) (hu : ∀ t, 0 < u t) (dec : RadialDecrease D F)
    (eq : ∀ t, u t = d * ∫ s, seriesLag n α a b (t-s) * F s) (t : ℝ) :
    u t ≤ (d * radialFactor n α a b D) * mode a b F t := by
  let J := Riesz.omegaSer n α (exp (-1)) 1
  let C := exp (2*D) * ((a+D)*exp a)
  have pj : 0 < J := Riesz.omega_pos hp ho.le ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩
  have pc : 0 < C := by unfold C; positivity
  have pm := h.mode_nn a b t
  have i (r : ℝ) : Integrable (fun s => seriesLag n α a b (r-s) * F s) := by
    by_contra hn
    exact (hu r).ne' ((eq r).trans (by rw [integral_undef hn,mul_zero]))
  have j := (localLag_int h hf (i 0)).comp_sub_left t
  obtain ⟨k,e⟩ := weight_history ha hb h t
  let W := fun s => J * (weight a b (t-s) * F s)
  let Y := fun s => (C * mode a b F t) * localLag n α a b (t-s)
  have m (s : ℝ) : seriesLag n α a b (t-s) * F s ≤ W s + Y s := by
    by_cases hs : |t-s| < 1
    · apply le_add_of_nonneg_of_le (mul_nonneg pj.le
        (mul_nonneg (exp_pos _).le (h.nonneg s)))
      have hm := abs_lt.mp hs
      have l : F s ≤ C * mode a b F t := by
        refine (dec (t-1) s (by linarith [hm.2])).trans ?_
        unfold C
        rw [show exp (2*D)*((a+D)*exp a)*mode a b F t =
          exp (2*D) * (((a+D)*exp a)*mode a b F t) by ring]
        refine mul_le_mul (exp_le_exp.mpr ?_) ((radial_past_lower ha hD h dec t).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (future_nonneg h.nonneg b t))
            (by positivity))) (h.nonneg _) (exp_pos _).le
        nlinarith [hm.1]
      dsimp [Y,localLag]
      rw [indicator_of_mem (show t-s ∈ Ioo (-1:ℝ) 1 from hm), mul_comm _ (F s)]
      exact mul_le_mul_of_nonneg_right l (lag_nonneg hp ho _ _ _)
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg pc.le pm)
        (localLag_nn hp ho _ _ _))
      have p := lt_of_lt_of_le zero_lt_one (le_of_not_gt hs)
      have l : Riesz.omegaSer n α (exp (-|t-s|)) 1 ≤ J :=
        Riesz.omega_mono hp ho.le 1 ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
          ⟨exp_pos _,exp_lt_one_iff.mpr (by norm_num)⟩
          (exp_le_exp.mpr (neg_le_neg (le_of_not_gt hs)))
      dsimp [seriesLag,Compactness.cylG0,W,weight]
      rw [ite_eq_right (abs_pos.mp p), ← mul_assoc, mul_comm J]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (exp_pos _).le) (h.nonneg _)
  have w := integral_mono (i t) ((k.const_mul J).add (j.const_mul (C * mode a b F t))) m
  rw [eq t,mul_assoc]
  refine mul_le_mul_of_nonneg_left (w.trans_eq ?_) hd.le
  simp only [Pi.add_apply]
  rw [integral_add (k.const_mul J) (j.const_mul (C * mode a b F t)),
    integral_const_mul,integral_const_mul,e, integral_sub_left_eq_self]
  dsimp [radialFactor,J,C]
  ring

private theorem scale_from_mode (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : Source F) (eq : Modes n α a b d F u)
    (hc : 0 < c) (upper : ∀ t, u t ≤ (d*c) * mode a b F t)
    (t s : ℝ) (st : s < t) : u s ≤ exp (a*(t-s)) * (c * u t) := by
  refine (upper s).trans ((mul_le_mul_of_nonneg_left (mode_backward ha hb h st.le)
    (mul_pos hd hc).le).trans ?_)
  have e := first_mode_le hp ho hd h eq t
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hc.le) (exp_pos _).le)
  ring

private theorem valley_combine {x y z d e C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (h₁ : c ≤ C) (h₂ : c*d ≤ C) (h₃ : z ≤ c * (x+e)) (h₄ : e ≤ d * y) :
    z ≤ C * (x+y) := by
  rw [mul_add] at h₃ ⊢
  exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ hx)
    ((mul_le_mul_of_nonneg_left h₄ hc.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ hy)))

/-- From the two shell equations to (5.9) and the alternatives on each
connected set in a small sublevel. The same constants work for every
profile with the given upper bound M and the same parameters. -/
theorem valley_of_integral (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hω : 0 < ω)
    (hP : a*(P+1) = n) (hQ : b*(Q+1) = n) (pq : 1 < P*Q)
    (p : 0 < P) (q : 0 < Q) (ab : b < a*P) (ba : a < b*Q) (sub : a*Q < b) (hm : 0 < M) :
    ∃ C > 0, ∃ K > 0, ∃ δ > 0, ∀ (u v : ℝ → ℝ),
      Profile P u → Profile Q v → (∀ s, u s ≤ M) → RadialDecrease a u → RadialDecrease b v →
      (∀ t, u t = γ*ω * ∫ s, seriesLag n α b a (t-s) * (v s)^Q) →
      (∀ t, v t = ω * ∫ s, seriesLag n α a b (t-s) * (u s)^P) →
      let L := past a (fun s => u s ^ P)
      let N := future a (fun s => v s ^ Q)
      (∀ t, ω * L t ≤ v t ∧ γ*ω * N t ≤ u t ∧
        L t * N t ≤ C * (u t ^ (P+1) + v t ^ (Q+1)) ∧
        v t ≤ C * (L t + u t ^ (b/a)) ∧ u t ≤ C * (N t + v t ^ Q) ∧
        HasDerivAt L (u t ^ P - a * L t) t ∧ HasDerivAt N (a * N t - v t ^ Q) t) ∧
      ∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ δ) →
        (∀ t ∈ S, u t ≤ K * L t ^ Q ∧ K * u t ^ P < L t ∧ deriv L t ≤ -(a/2) * L t) ∨
        (∀ t ∈ S, L t ≤ K * u t ^ P ∧ K * L t ^ Q < u t ∧ a/2 * N t ≤ deriv N t) := by
  let A := radialFactor n α a b (a*P)
  let B := radialFactor n α b a (b*Q)
  let d := 1/(a*P-b) + M^P/b
  let e := (1/(b-a*Q)) * A^Q
  let l := (a+γ*b) / ((n:ℝ)*(γ*ω*a))
  let c := ω*A
  let f := γ*ω*B
  let C := l+c+c*d+f+f*e
  have pa : 0 < A := radialFactor_pos hp ho ha (mul_pos ha p) b
  have pb : 0 < B := radialFactor_pos hp ho hb (mul_pos hb q) a
  have hn : 0 < (n:ℝ) := hp.trans (lt_min_iff.mp ho).2
  have pd : 0 < d := add_pos (one_div_pos.mpr (sub_pos.mpr ab)) (by positivity)
  have pe : 0 < e := mul_pos (one_div_pos.mpr (sub_pos.mpr sub)) (by positivity)
  have pl : 0 < l := by unfold l; positivity
  have pc : 0 < c := mul_pos hω pa
  have pf : 0 < f := mul_pos (mul_pos hγ hω) pb
  have hcd := mul_pos pc pd
  have hfe := mul_pos pf pe
  have hC : 0 < C := by unfold C; positivity
  have r : 1 < b/a*Q := by rw [div_mul_eq_mul_div,lt_div_iff₀ ha,one_mul]; exact ba
  have ex : b/a*(Q+1) = P+1 := by
    rw [div_mul_eq_mul_div,div_eq_iff ha.ne']
    linarith
  obtain ⟨K,hk,δ,hδ,component⟩ := valley_component hC ha q pq r ex
  refine ⟨C,hC,K,hk,δ,hδ,?_⟩
  intro u v hu hv hM du dv leq req
  let L := past a (fun s => u s ^ P)
  let N := future a (fun s => v s ^ Q)
  have lp (t : ℝ) : 0 < L t :=
    mul_pos (exp_pos _) (Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp)
      (past_int ha hu.source.integ t) (ae_of_all _ fun s =>
        mul_pos (exp_pos _) (rpow_pos_of_pos (hu.pos s) _)))
  have dl (t : ℝ) := past_deriv ha hu.source.integ hu.source.diff.continuous t
  have dn (t : ℝ) := future_deriv ha hv.source.integ hv.source.diff.continuous t
  have eq₁ := modes_of_integral hp ho hb ha (mul_pos hγ hω) hv.source hu.pos leq
  have eq₂ := modes_of_integral hp ho ha hb hω hu.source hv.pos req
  have ru := radial_mode_upper hp ho ha hb (mul_pos ha p) hω hu.source
    (fun s => rpow_pos_of_pos (hu.pos s) _) hv.pos (du.source hu) req
  have rv := radial_mode_upper hp ho hb ha (mul_pos hb q) (mul_pos hγ hω) hv.source
    (fun s => rpow_pos_of_pos (hv.pos s) _) hu.pos (dv.source hv) leq
  have sc := scale_from_mode hp ho ha hb hω hu.source eq₂ pa ru
  have hv' (t : ℝ) : v t ≤ C * (L t + u t ^ (b/a)) :=
    valley_combine (lp t).le (rpow_nonneg (hu.pos t).le _) pc
      (by unfold C; linarith) (d := d) (by unfold C; linarith)
      (ru t) (valley_future ha hb ab hu hM du t)
  have hu' (t : ℝ) : u t ≤ C * (N t + v t ^ Q) := by
    have j := valley_past hb sub hv pa sc t
    rw [Real.mul_rpow pa.le (hv.pos t).le,← mul_assoc] at j
    have m := rv t
    rw [mode,add_comm] at m
    exact valley_combine (future_nonneg hv.source.nonneg a t) (rpow_nonneg (hv.pos t).le _) pf
      (by unfold C; linarith) (d := e) (by unfold C; linarith) m j
  have cut (t : ℝ) : L t * N t ≤ C * (u t ^ (P+1) + v t ^ (Q+1)) := by
    have k := (le_div_iff₀ hn).mp (repaired_cut hp ho ha hb hγ hω hu hv hP hQ eq₁ eq₂ t)
    have pu := rpow_pos_of_pos (hu.pos t) (P+1)
    have pv := rpow_pos_of_pos (hv.pos t) (Q+1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show l ≤ C by unfold C; linarith)
      (add_pos pu pv).le)
    unfold L N l
    rw [rect,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [k, mul_pos ha pv,mul_pos (mul_pos hγ hb) pu]
  constructor
  · intro t
    refine ⟨?_,?_,cut t,hv' t,hu' t,dl t,dn t⟩
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (future_nonneg hu.source.nonneg b t)) hω.le).trans
        (first_mode_le hp ho hω hu.source eq₂ t)
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (past_nonneg hv.source.nonneg b t)) (mul_pos hγ hω).le).trans
        (first_mode_le hp ho (mul_pos hγ hω) hv.source eq₁ t)
  · intro S hs low
    exact component S u v L N hs hu.diff.continuous
      (continuous_iff_continuousAt.mpr (fun t => (dl t).continuousAt))
      (fun t ht => ⟨hu.pos t,low t ht,hv.pos t,lp t,cut t,hv' t,hu' t,dl t,dn t⟩)

end ValleyBounds

/-! ## Conditional prediction and the energy-index comparison -/

section Prediction
variable {m : ℕ} {S W τ C : ℝ}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Row and column leakage are counted together. Each bin has at most
two boundary cuts, even when the second marginal is different. -/
theorem bin_error {ι : Type*} [Fintype ι] [DecidableEq ι] (pij : ι → ι → ℝ)
    (hp : ∀ i j, 0 ≤ pij i j)
    (cross : ∀ i, (∑ j, if j = i then 0 else pij i j + pij j i) ≤ 2*W) (x : ι → ℝ) :
    (∑ i, ∑ j, pij i j * (x i - x j)^2) ≤ 4*W * ∑ i, x i ^ 2 := by
  let f (i j : ι) := if j = i then 0 else 2 * pij i j * (x i)^2
  let g (i j : ι) := if j = i then 0 else 2 * pij j i * (x i)^2
  calc
    _ ≤ ∑ i, ∑ j, (f i j + g j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j; simp [f,g]
      · simp only [f,g, h,Ne.symm h, ↓reduceIte]
        nlinarith only [mul_nonneg (hp i j) (sq_nonneg (x i + x j))]
    _ = ∑ i, ∑ j, (f i j + g i j) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => g j i)]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have z (j) : f i j + g i j =
          (if j = i then 0 else pij i j + pij j i) * (2 * (x i)^2) := by
        unfold f g; split <;> ring
      simp_rw [z]
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (cross i) (by positivity : 0 ≤ 2 * x i ^ 2)).trans_eq
        (by ring)

omit [InnerProductSpace ℝ E] in
/-- The conditional predictor beats copying the coefficients to the
other side. The table entries are the masses of the joint rectangles. -/
theorem prediction {ι : Type*} [Fintype ι] (pij : ι → ι → ℝ)
    (x : ι → ℝ) (u : E) (v w : F)
    (left : ‖u‖^2 = ∑ i, ∑ j, pij i j * (x i)^2)
    (right : ‖w‖^2 = ∑ i, ∑ j, pij i j * (x j)^2)
    (joint : ⟪v,w⟫ = ∑ i, ∑ j, pij i j * x i * x j) :
    ‖u‖^2 - ‖v‖^2 ≤ ∑ i, ∑ j, pij i j * (x i - x j)^2 := by
  have e : (∑ i, ∑ j, pij i j * (x i - x j)^2) = ‖u‖^2 - 2*⟪v,w⟫ + ‖w‖^2 := by
    rw [left,right,joint]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  linarith [norm_sub_sq_real v w, sq_nonneg ‖v-w‖]

/-- Equal-mass intervals give a coercive (m+1)-dimensional test space.
Only the joint bin masses and their evaluation on the two step families occur. -/
theorem prediction_minmax (T : E →L[ℝ] F) (hs : 0 < S)
    (pij : Fin (m+1) → Fin (m+1) → ℝ) (hp : ∀ i j, 0 ≤ pij i j)
    (rows : ∀ i, (∑ j, pij i j) = S/((m:ℝ)+1))
    (cross : ∀ i, (∑ j, if j = i then 0 else pij i j + pij j i) ≤ 2*W)
    (X : Fin (m+1) → E)
    (bins : ∀ x : Fin (m+1) → ℝ,
      ‖∑ i, x i • X i‖^2 = ∑ i, ∑ j, pij i j * (x i)^2)
    (test : ∀ x : Fin (m+1) → ℝ, ∃ w : F,
      ‖w‖^2 = ∑ i, ∑ j, pij i j * (x j)^2 ∧
      ⟪T (∑ i, x i • X i),w⟫ = ∑ i, ∑ j, pij i j * x i * x j) :
    1 - 4*((m:ℝ)+1)*W/S ≤ (T.singularValue m : ℝ)^2 := by
  let c := 1 - 4*((m:ℝ)+1)*W/S
  have L (x : Fin (m+1) → ℝ) :
      ‖∑ i, x i • X i‖^2 = S/((m:ℝ)+1) * ∑ i, (x i)^2 := by
    rw [bins]
    simp_rw [← Finset.sum_mul,rows,Finset.mul_sum]
  have li : LinearIndependent ℝ X := by
    rw [Fintype.linearIndependent_iff]
    intro x hx i
    have h := L x
    rw [hx,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    have z := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp z i (Finset.mem_univ _))
  by_cases hc : 0 ≤ c
  · have lb : √c ≤ (T.singularValue m : ℝ) := by
      apply T.le_singularValue_of_linearIndependent li
      intro u hu
      obtain ⟨x,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
      obtain ⟨w,r,j⟩ := test x
      have b := (prediction pij x _ _ w (bins x) r j).trans (bin_error pij hp cross x)
      have e : 4*W * (∑ i, (x i)^2) =
          (1-c) * ‖∑ i, x i • X i‖^2 := by
        rw [L]
        unfold c
        field_simp
        ring
      rw [e] at b
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hc]
      linarith only [b]
    exact (Real.sq_sqrt hc).symm.le.trans (pow_le_pow_left₀ (by positivity) lb 2)
  · exact (not_le.mp hc).le.trans (sq_nonneg _)

end Prediction

/-! ## Leakage across a physical cut -/

/-- Indicator of a pair crossing the cut, with the cut point assigned to
the left interval. -/
def gate (c t s : ℝ) : ℝ :=
  if (t ≤ c ∧ c < s) ∨ (s ≤ c ∧ c < t) then 1 else 0

set_option maxHeartbeats 500000 in
theorem crossing_lag (J : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (c C : ℝ)
    (hj : Measurable (Function.uncurry J)) (hg : Measurable G)
    (hi : Integrable (fun z => |z| * G z)) (hc : 0 ≤ C)
    (hp : ∀ z, 0 ≤ G z) (h : ∀ t s, 0 ≤ J t s ∧ J t s ≤ C * G (t-s)) :
    (∫ t, ∫ s, gate c t s * J t s) ≤ C * ∫ z, |z| * G z := by
  let I (z : ℝ) := Ioc (min c (c+z)) (max c (c+z))
  let U (z t : ℝ) := (I z).indicator (fun _ => C * G z) t
  let F (z t : ℝ) := gate c t (t-z) * J t (t-z)
  have um : Measurable (Function.uncurry U) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ I p.1} :=
      (measurableSet_lt (measurable_const.min (measurable_const.add measurable_fst))
        measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.max (measurable_const.add measurable_fst)))
    exact (measurable_const.mul (hg.comp measurable_fst)).indicator hm
  have un (z t) : 0 ≤ U z t :=
    indicator_nonneg (fun _ _ => mul_nonneg hc (hp z)) _
  have uint (z) : (∫ t, U z t) = C * (|z| * G z) := by
    have len : volume.real (I z) = |z| := by
      unfold I
      rw [Real.volume_real_Ioc]
      rcases le_total z 0 with e | e
      · have hle : c+z ≤ c := by linarith
        rw [max_eq_left hle,min_eq_right hle,max_eq_left (by linarith),
          abs_of_nonpos e]; ring
      · have hle : c ≤ c+z := by linarith
        rw [max_eq_right hle,min_eq_left hle,max_eq_left (by linarith),
          abs_of_nonneg e]; ring
    unfold U
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, len, smul_eq_mul]; ring
  have ui : Integrable (Function.uncurry U) ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff um.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine ae_of_all _ fun z => ?_
      change Integrable ((I z).indicator (fun _ => C * G z)) volume
      apply (integrable_indicator_iff measurableSet_Ioc).2
      exact integrableOn_const (by simp)
    · refine (hi.const_mul C).congr (.of_forall fun z => ?_)
      simpa only [Function.uncurry_apply_pair,Real.norm_of_nonneg (un z _)] using (uint z).symm
  have le (z t : ℝ) : 0 ≤ F z t ∧ F z t ≤ U z t := by
    have g : gate c t (t-z) = if t ∈ I z then 1 else 0 := by
      simp only [gate,I,mem_Ioc,min_lt_iff,le_max_iff]
      split_ifs <;> grind
    unfold F U
    rw [g, indicator_apply]
    split
    · rw [one_mul]
      simpa only [sub_sub_cancel] using h t (t-z)
    · simp
  have fm : Measurable (Function.uncurry F) := by
    have hm : Measurable (fun p : ℝ × ℝ => gate c p.2 (p.2-p.1)) := by
      unfold gate
      exact Measurable.ite
        (((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst))).union
         ((measurableSet_le (measurable_snd.sub measurable_fst) measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd))) measurable_const measurable_const
    exact hm.mul (hj.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst)))
  have fi : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod volume) :=
    ui.mono' fm.aestronglyMeasurable (ae_of_all _ fun p => by
      change ‖F p.1 p.2‖ ≤ U p.1 p.2
      rw [Real.norm_of_nonneg (le p.1 p.2).1]
      exact (le p.1 p.2).2)
  have eq (t : ℝ) : (∫ s, gate c t s * J t s) = ∫ z, F z t :=
    (integral_sub_left_eq_self (fun s => gate c t s * J t s) volume t).symm
  simp_rw [eq]
  rw [← integral_integral_swap (f := F) fi, ← integral_const_mul]
  refine (integral_prod _ fi).symm.trans_le ?_
  refine (integral_mono fi ui (fun p => (le p.1 p.2).2)).trans_eq ?_
  rw [integral_prod _ ui]
  exact integral_congr_ae (.of_forall uint)

section Cuts
variable {m : ℕ} {S W : ℝ}

def passage (p : Fin m → Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, if i.val < k ∧ k ≤ j.val then p i j + p j i else 0

/-- Only the cuts on the two sides of bin i are needed. -/
theorem bin_leakage (p : Fin m → Fin m → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (cut : ∀ k, passage p k ≤ W) (i : Fin m) :
    (∑ j, if j = i then 0 else p i j + p j i) ≤ 2 * W := by
  let D (k : ℕ) (x y : Fin m) :=
    if x.val < k ∧ k ≤ y.val then p x y + p y x else 0
  have hn (k x y) : 0 ≤ D k x y := by
    unfold D
    split
    · exact add_nonneg (hp _ _) (hp _ _)
    · exact le_rfl
  have left : ∑ j, D i.val j i ≤ passage p i.val :=
    Finset.sum_le_sum fun j _ => Finset.single_le_sum
      (f := D i.val j) (fun y _ => hn _ _ y) (Finset.mem_univ i)
  have right : ∑ j, D (i.val+1) i j ≤ passage p (i.val+1) :=
    Finset.single_le_sum (f := fun x => ∑ j, D (i.val+1) x j)
      (fun x _ => Finset.sum_nonneg fun y _ => hn _ x y) (Finset.mem_univ i)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (left.trans (cut _)) (right.trans (cut _)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold D
  split_ifs <;> first | omega | linarith [hp i j,hp j i]

private theorem grid_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → Fin m → ℝ) (X : Fin m → E)
    (gram : ∀ i j, ⟪X i, X j⟫ = if i = j then ∑ l, p i l else 0)
    (x : Fin m → ℝ) :
    ‖∑ i, x i • X i‖^2 = ∑ i, ∑ j, p i j * (x i)^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,gram,mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

/-- Prediction with the physical cut estimate and the Gram matrices of
the individual bin indicators. No prediction-error bound is assumed. -/
theorem prediction_of_bins {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (hs : 0 < S)
    (p : Fin (m+1) → Fin (m+1) → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (rows : ∀ i, (∑ j, p i j) = S/((m:ℝ)+1))
    (X : Fin (m+1) → E) (Y : Fin (m+1) → F)
    (gx : ∀ i j, ⟪X i, X j⟫ = if i = j then ∑ l, p i l else 0)
    (gy : ∀ i j, ⟪Y i, Y j⟫ = if i = j then ∑ l, p l i else 0)
    (joint : ∀ i j, ⟪T (X i), Y j⟫ = p i j)
    (J : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (C : ℝ)
    (hj : Measurable (Function.uncurry J)) (hg : Measurable G)
    (hi : Integrable (fun z => |z| * G z)) (hc : 0 ≤ C)
    (hG : ∀ z, 0 ≤ G z) (h : ∀ t s, 0 ≤ J t s ∧ J t s ≤ C * G (t-s))
    (cuts : ∀ k, passage p k = 0 ∨ ∃ c, passage p k = ∫ t, ∫ s, gate c t s * J t s) :
    1 - 4*((m:ℝ)+1)*(C * ∫ z, |z| * G z)/S ≤ (T.singularValue m : ℝ)^2 := by
  have cut (k) : passage p k ≤ C * ∫ z, |z| * G z := by
    rcases cuts k with e | ⟨c,e⟩
    · rw [e]
      exact mul_nonneg hc (integral_nonneg fun z => mul_nonneg (abs_nonneg _) (hG _))
    · rw [e]
      exact crossing_lag J G c C hj hg hi hc hG h
  refine prediction_minmax T hs p hp rows (bin_leakage p hp cut) X (grid_norm p X gx)
    (fun x => ⟨∑ j, x j • Y j,?_,?_⟩)
  · rw [grid_norm (Function.swap p) Y gy, Finset.sum_comm]
  · rw [map_sum, sum_inner]
    simp only [map_smul, inner_sum, real_inner_smul_left,
      real_inner_smul_right, joint]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Cuts

section Truncated
variable {μ η : Measure ℝ} [SigmaFinite μ] [SigmaFinite η] {m : ℕ}
    {T U : Riesz.L2 μ →L[ℝ] Riesz.L2 η} {K : ℝ × ℝ → ℝ} {S C W τ : ℝ}

/-- Bessel is used on the retained kernel only, evaluated on the index directions. -/
theorem truncated_index (hτ : 0 < τ)
    (hK : MemLp K 2 (η.prod μ)) (rep : Riesz.Represents U (Function.curry K))
    (near : ‖T - U‖ ≤ τ / 2) {u : Fin m → Riesz.L2 μ} (hu : Orthonormal ℝ u)
    (above : ∀ i, τ ≤ ‖T (u i)‖) :
    (m:ℝ) * (τ/2)^2 ≤ ‖hK.toLp K‖^2 := by
  have lo (i : Fin m) : τ/2 ≤ ‖U (u i)‖ := by
    have z := (T-U).le_opNorm (u i)
    rw [sub_apply,hu.norm_eq_one,mul_one] at z
    linarith [norm_sub_norm_le (T (u i)) (U (u i)),above i]
  have sq (i) := pow_le_pow_left₀ (by positivity) (lo i) 2
  have top := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sq i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at top
  refine top.trans ?_
  obtain ⟨hi,he⟩ := Scout3HS.integrable_fibre_sq hK
  have hi' (i : Fin m) := (Lp.memLp (U (u i))).integrable_sq
  simp_rw [Riesz.sq_norm]
  rw [← integral_finsetSum _ (fun i _ => hi' i),← he]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi' i)) hi ?_
  filter_upwards [Scout3HS.ae_norm_kFibre_sq hK, ae_all_iff.mpr (fun i => rep (u i)),
    ae_all_iff.mpr (fun i => Scout3HS.ae_inner_kFibre hK (u i))] with x hx r k
  rw [← hx]
  refine le_trans (le_of_eq ?_) (hu.sum_inner_products_le
    (Scout3HS.kFibre (ν := μ) K x) (s := Finset.univ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,real_inner_comm, k i,(r i).2]
  rfl

/-- Combine the (m+1)-bin conditional prediction and the m retained
directions. S is E/ω. The untruncated operator needs no HS bound. -/
theorem prediction_energy (hm : 1 ≤ m) (hs : 0 < S) (hw : 0 ≤ W)
    (ht : 0 < τ) (hlt : τ < 1)
    (pij : Fin (m+1) → Fin (m+1) → ℝ) (hp : ∀ i j, 0 ≤ pij i j)
    (rows : ∀ i, (∑ j, pij i j) = S/((m:ℝ)+1))
    (cross : ∀ i, (∑ j, if j = i then 0 else pij i j + pij j i) ≤ 2*W)
    (X : Fin (m+1) → Riesz.L2 μ)
    (bins : ∀ x : Fin (m+1) → ℝ,
      ‖∑ i, x i • X i‖^2 = ∑ i, ∑ j, pij i j * (x i)^2)
    (test : ∀ x : Fin (m+1) → ℝ, ∃ w : Riesz.L2 η,
      ‖w‖^2 = ∑ i, ∑ j, pij i j * (x j)^2 ∧
      ⟪T (∑ i, x i • X i),w⟫ = ∑ i, ∑ j, pij i j * x i * x j)
    (index : (T.singularValue m : ℝ) ≤ τ)
    (hK : MemLp K 2 (η.prod μ)) (rep : Riesz.Represents U (Function.curry K))
    (near : ‖T - U‖ ≤ τ / 2) {u : Fin m → Riesz.L2 μ} (hu : Orthonormal ℝ u)
    (above : ∀ i, τ ≤ ‖T (u i)‖) (cost : ‖hK.toLp K‖^2 ≤ C*S) :
    S ≤ (8 * W / (1 - τ ^ 2)) * m ∧ (m : ℝ) ≤ (C / (τ / 2) ^ 2) * S :=
  Secant.index_energy hm hs hw ht hlt (prediction_minmax T hs pij hp rows cross X bins test)
    (pow_le_pow_left₀ (NNReal.coe_nonneg _) index 2)
    ((truncated_index ht hK rep near hu above).trans cost)

end Truncated

/-! ## §5.3. Transposition of the normalized potential -/
open scoped SchwartzMap FourierTransform ContDiff Convolution
open Global (Space Test)
open Scout4.Riesz (angularFourier angularFourierCLM angularFourierCLM_apply
  angularFourier_selfAdjoint rieszKernel_hasDistributionalAngularFourier)

variable {n : ℕ} {α p q : ℝ}

/-- Modulate by translating the ordinary Fourier transform, with the
conversion from angular frequency built into the translation vector. -/
theorem angular_shift (ψ : 𝓢(Space n, ℂ)) (x : Space n) :
    ∃ χ : 𝓢(Space n, ℂ), (∀ y, angularFourier χ y = angularFourier ψ (y+x)) ∧
      ∀ z, χ z = Complex.exp (-Complex.I * ⟪z, x⟫) * ψ z := by
  let a := (2 * Real.pi)⁻¹ • x
  let F : 𝓢(Space n, ℂ) := 𝓕 ψ
  let G := F.compSubConstCLM ℂ (-a)
  refine ⟨𝓕⁻ G, fun y => ?_, fun z => ?_⟩
  · rw [Scout4.Riesz.angularFourier_apply, ← SchwartzMap.fourier_coe,
      FourierInvPair.fourier_fourierInv_eq, Scout4.Riesz.angularFourier_apply, smul_add,
      ← SchwartzMap.fourier_coe]
    simp only [G, a, F, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  · have hz : (𝓕⁻ F) z = ψ z := by simp [F]
    rw [← hz, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
    conv_rhs => rw [← integral_add_right_eq_self _ a]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [G, SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
    rw [sub_neg_eq_add, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    rw [inner_add_left, show ⟪a,z⟫ = (2*Real.pi)⁻¹ * ⟪z,x⟫ by
      rw [show a = _ from rfl, real_inner_smul_left, real_inner_comm]]
    push_cast
    field_simp
    ring

/-- Translate the distributional kernel formula. The identity is pointwise
for Schwartz input and uses exactly the normalization in the core. -/
theorem potential_fourier (ha : 0 < α) (han : α < n)
    (g : 𝓢(Space n, ℝ)) (ψ : 𝓢(Space n, ℂ))
    (hg : ∀ x, angularFourier ψ x = (g x : ℂ)) (x : Space n) :
    (Global.rieszPotential α g x : ℂ) =
      angularFourier (fun z => ((1 / ‖z‖ ^ α : ℝ) : ℂ) * ψ z) x := by
  obtain ⟨χ, hχ, hχ'⟩ := angular_shift ψ x
  have h := (rieszKernel_hasDistributionalAngularFourier ha han).2.2.2.2.1 χ
  have he : Global.rieszPotential α g x = Scout4.Riesz.rieszPotential n α g x :=
    (Scout4.Riesz.rieszPotential_eq_project_formula α g x).symm
  rw [he, Scout4.Riesz.rieszPotential_apply, ← integral_complex_ofReal,
    Scout4.Riesz.angularFourier_eq_integral]
  refine Eq.trans ?_ (h.2.2.trans ?_)
  · conv_lhs => rw [← integral_add_right_eq_self _ x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hχ, hg, Complex.ofReal_mul, Scout4.Riesz.rieszKernel,
      show x - (y+x) = -y by abel, norm_neg]
  · exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [hχ']; ring)

/-- The smooth-source testing identity. The symbol only cancels away
from the origin, and the exceptional point has measure zero. -/
theorem inverse_schwartz (ha : 0 < α) (han : α < n) (g : 𝓢(Space n, ℝ))
    {f φ : Space n → ℝ} (hf : Integrable f) (hφ : Integrable φ)
    (hs : ∀ ξ, angularFourier (fun x => (f x : ℂ)) ξ =
      (‖ξ‖ ^ α : ℝ) • angularFourier (fun x => (φ x : ℂ)) ξ) :
    (∫ x, Global.rieszPotential α g x * f x) = ∫ x, g x * φ x := by
  obtain ⟨ψ, hψ⟩ := Scout4.Riesz.surjective_angularFourier_schwartz n
    (g.postcompCLM Complex.ofRealCLM)
  have hg (x) : angularFourier ψ x = (g x : ℂ) := by
    rw [← angularFourierCLM_apply, hψ]; rfl
  have hmul := ((rieszKernel_hasDistributionalAngularFourier ha han).2.2.2.2.1 ψ).2.1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, potential_fourier ha han g ψ hg, ← hg]
  simp_rw [mul_comm _ (↑(f _):ℂ), mul_comm _ (↑(φ _):ℂ)]
  refine (angularFourier_selfAdjoint hf.ofReal hmul).trans
    (Eq.trans ?_ (angularFourier_selfAdjoint hφ.ofReal ψ.integrable).symm)
  have hn : 1 ≤ n := by exact_mod_cast (show 0 < (n : ℝ) from ha.trans han)
  refine integral_congr_ae ?_
  filter_upwards [Scout4.Riesz.ae_ne_zero_euclidean hn] with ξ hξ
  refine (congrArg (fun z : ℂ => z * (((1 / ‖ξ‖ ^ α : ℝ) : ℂ) * ψ ξ))
    (hs ξ)).trans ?_
  simp only [Complex.real_smul]
  have hne : (‖ξ‖^α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) α).ne'
  have hnz : ((‖ξ‖ ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  push_cast
  field_simp [hnz]
  exact mul_comm _ _

/-- Joint integrability and transposition follow from the HLS bound applied
to the absolute value. Neither function has to be smooth. -/
theorem potential_pairing {r : ℝ} (ha : 0 < α) (han : α < n) (hp : 1 < p)
    (hqr : Real.HolderConjugate q r) (he : q⁻¹ = p⁻¹ - α / n)
    {g f : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal r) volume) :
    MemLp (Global.rieszPotential α g) (ENNReal.ofReal q) volume ∧
    (∫ x, Global.rieszPotential α g x * f x) = ∫ y, g y * Global.rieszPotential α f y := by
  have hc : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal r) :=
    hqr.ennrealOfReal
  let K := fun x y : Space n => ‖x-y‖ ^ (α - n)
  have hls (w : Space n → ℝ) (hw : MemLp w (ENNReal.ofReal p) volume) :
      (∀ᵐ x, Integrable (fun y => K x y * w y)) ∧
      MemLp (fun x => ∫ y, K x y * w y) (ENNReal.ofReal q) volume := by
    obtain ⟨u,v,_⟩ := HLSScout.hlsReal ha (by simpa [Space] using han) hp hqr.pos
      (by simpa [Space] using he) hw
    exact ⟨by simpa [Space,K] using u, by simpa [Space,K] using v⟩
  let J := fun z : Space n × Space n => K z.1 z.2 * g z.2 * f z.1
  have hj : Integrable J (volume.prod volume) := by
    have hm : AEStronglyMeasurable J (volume.prod volume) :=
      ((show Measurable (fun z : Space n × Space n => K z.1 z.2) from
        by unfold K; fun_prop).aestronglyMeasurable.mul hg.1.comp_snd).mul hf.1.comp_fst
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [(hls g hg).1] with x hx
      exact hx.mul_const (f x)
    · refine ((hls _ hg.norm).2.integrable_mul hf.norm).congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply, J, norm_mul, K, Real.norm_of_nonneg
        (Real.rpow_nonneg (norm_nonneg (_ : Space n)) (α - n)), integral_mul_const]
  have swap := integral_integral_swap (f := fun x y => K x y * g y * f x) hj
  have sym (y x) : K x y = K y x := by unfold K; rw [norm_sub_rev]
  simp only [integral_mul_const] at swap
  constructor
  · unfold Global.rieszPotential OddReflection.riesz
    simp only [neg_sub]
    exact (hls g hg).2.const_mul _
  · let C := Real.Gamma (((n : ℝ)-α)/2) /
      (2 ^ α * Real.pi ^ ((n : ℝ)/2) * Real.Gamma (α/2))
    simp only [Global.rieszPotential, OddReflection.riesz, neg_sub]
    change (∫ x, C * (∫ y, K x y * g y) * f x) =
      ∫ y, g y * (C * ∫ x, K y x * f x)
    simp only [mul_assoc C]
    rw [integral_const_mul, swap, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [sym y x]; ring)

/-- Physical inversion for a general HLS input. Smoothness is imposed only
on the test, and the transformed test need only be in L¹ and the dual space. -/
theorem testing_inverse {r s : ℝ} (ha : 0 < α) (han : α < n)
    (hps : Real.HolderConjugate p s) (hqr : Real.HolderConjugate q r)
    (he : q⁻¹ = p⁻¹ - α / n)
    {g f φ : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal r) volume) (hfi : Integrable f) (hφ : Test φ)
    (hs : ∀ ξ, angularFourier (fun x => (f x : ℂ)) ξ =
      (‖ξ‖ ^ α : ℝ) • angularFourier (fun x => (φ x : ℂ)) ξ) :
    MemLp (Global.rieszPotential α g) (ENNReal.ofReal q) volume ∧
    (∫ x, Global.rieszPotential α g x * f x) = ∫ x, g x * φ x := by
  obtain ⟨hmap, hswap⟩ := potential_pairing ha han hps.lt hqr he hg hf
  refine ⟨hmap, hswap.trans ?_⟩
  have he' : s⁻¹ = r⁻¹ - α / n := by
    linarith [hps.inv_add_inv_eq_one, hqr.inv_add_inv_eq_one]
  have hfi' := (potential_pairing ha han hqr.symm.lt hps.symm he' hf hg).1
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have htest : Global.rieszPotential α f =ᵐ[volume] φ := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (hfi'.locallyIntegrable (ENNReal.one_le_ofReal.mpr hps.symm.lt.le)) hi.locallyIntegrable
    intro u hu hcu
    let v := hcu.toSchwartzMap hu
    exact (potential_pairing ha han hps.lt hqr he (v.memLp _ volume) hf).2.symm.trans
      (inverse_schwartz ha han v hfi hi hs)
  exact integral_congr_ae (htest.mono fun x hx => congrArg (g x * ·) hx)

/-- Dilate a Fourier cutoff with the exact physical L¹ normalization. -/
theorem scaled_inverse (φ : 𝓢(Space n, ℂ)) {R : ℝ} (hR : 0 < R) :
    ∃ h : 𝓢(Space n, ℂ), (∀ ξ, (𝓕 h) ξ = φ (R • ξ)) ∧
      (∫ x, ‖h x‖) = (∫ x, ‖(𝓕⁻ φ) x‖) ∧
      ∀ x, ‖h x‖ = (R ^ n)⁻¹ * ‖(𝓕⁻ φ) (R⁻¹ • x)‖ := by
  let H : 𝓢(Space n, ℂ) := 𝓕⁻ φ
  let D : Space n ≃L[ℝ] Space n :=
    { toFun := fun x => R • x
      invFun := fun x => R⁻¹ • x
      left_inv := fun _ => inv_smul_smul₀ hR.ne' _
      right_inv := fun _ => smul_inv_smul₀ hR.ne' _
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun _ _ => smul_comm _ _ _
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
  let h : 𝓢(Space n, ℂ) := 𝓕⁻ ψ
  have hv (x) : h x = (R ^ n)⁻¹ • H (R⁻¹ • x) := by
    change (𝓕⁻ ψ) x = _ • (𝓕⁻ φ) _
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq', Real.fourierInv_eq']
    have heq := Measure.integral_comp_smul_of_nonneg volume
      (fun ξ : Space n => Complex.exp ((↑(2 * Real.pi * ⟪ξ,R⁻¹ • x⟫) * Complex.I)) • φ ξ)
      R (hR := hR.le)
    rw [finrank_euclideanSpace_fin] at heq
    rw [← heq]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc R R⁻¹,
      mul_inv_cancel₀ hR.ne', one_mul]
    rfl
  have hv' (x) : ‖h x‖ = (R ^ n)⁻¹ * ‖H (R⁻¹ • x)‖ := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ n)⁻¹)]
  refine ⟨h, fun ξ => ?_, ?_, hv'⟩
  · unfold h
    rw [FourierInvPair.fourier_fourierInv_eq]
    rfl
  · simp_rw [hv']
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x => ‖H x‖) hR.le, smul_eq_mul, finrank_euclideanSpace_fin,
      inv_mul_cancel_left₀ (by positivity)]

/-- A family of kernels of uniformly bounded L¹ norm with vanishing
supremum norm. Each Fourier transform is one on a neighborhood of zero. -/
theorem low_band (n : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ R : ℝ, 0 < R →
      ∃ h : 𝓢(Space n, ℂ), (∀ᶠ ξ in 𝓝 0, (𝓕 h) ξ = 1) ∧
        (∫ x, ‖h x‖) = A ∧ ∀ x, ‖h x‖ ≤ (R ^ n)⁻¹ * B := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ := (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM
  let H : 𝓢(Space n, ℂ) := 𝓕⁻ φ
  refine ⟨∫ x, ‖H x‖, SchwartzMap.seminorm ℝ 0 0 H,
    integral_nonneg (fun _ => norm_nonneg _), (norm_nonneg (H 0)).trans (H.norm_le_seminorm ℝ _), fun R hR => ?_⟩
  obtain ⟨h,hh,hi,hv⟩ := scaled_inverse φ hR
  refine ⟨h, ?_, hi, fun x => by
    rw [hv]; exact mul_le_mul_of_nonneg_left (H.norm_le_seminorm ℝ _) (by positivity)⟩
  have hD : Tendsto (fun ξ : Space n => R • ξ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := R)).smul (tendsto_id (α := Space n) (x := 𝓝 0))
  filter_upwards [hD.eventually (b.eventuallyEq_one_of_mem_ball
    (Metric.mem_ball_self b.rIn_pos))] with ξ hξ
  rw [hh]
  change (b (R • ξ) : ℂ) = 1
  rw [show b (R • ξ) = 1 from hξ, Complex.ofReal_one]
/-- L¹ and uniform estimates for the discarded low frequencies. -/
theorem low_pass_bounds (g h : 𝓢(Space n, ℂ)) {C : ℝ} (b : ∀ x, ‖h x‖ ≤ C) :
    let u := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g h
    (∫ x, ‖u x‖) ≤ (∫ y, ‖g y‖) * (∫ z, ‖h z‖) ∧
    ∀ x, ‖u x‖ ≤ (∫ y, ‖g y‖) * C := by
  intro u
  have hle (x) : ‖u x‖ ≤ ∫ y, ‖g y‖ * ‖h (x-y)‖ := by
    rw [show u x = _ from SchwartzMap.convolution_apply _ g h x, convolution_def]
    simpa only [ContinuousLinearMap.mul_apply', norm_mul] using
      (norm_integral_le_integral_norm (fun y => g y * h (x-y)))
  constructor
  · refine (integral_mono u.integrable.norm
      (g.integrable.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
        h.integrable.norm) hle).trans_eq ?_
    rw [integral_convolution _ g.integrable.norm h.integrable.norm]
    rfl
  · intro x
    refine (hle x).trans ?_
    rw [← integral_mul_const]
    have he : Integrable (fun y => ‖g y‖ * ‖h (x-y)‖) :=
      (g.integrable.norm.mul_const C).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => by
          simp only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
    exact integral_mono he (g.integrable.norm.mul_const C)
      (fun y => mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))

/-- Real parts of Schwartz functions with a spectral hole suffice to
approximate all real tests in every finite exponent strictly above one. -/
theorem high_pass_dense (hn : 0 < n) {r : ℝ} (hr : 1 < r)
    {f : Space n → ℝ} (hf : Test f) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : 𝓢(Space n, ℂ), (∀ᶠ ξ in 𝓝 0, (𝓕 v) ξ = 0) ∧
      (∫ x, ‖f x - (v x).re‖ ^ r) < ε := by
  let g := (hf.2.toSchwartzMap hf.1).postcompCLM Complex.ofRealCLM
  let M := ∫ y, ‖g y‖
  have hm : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨A,B,hA,hB,hex⟩ := low_band n
  have ht : Tendsto (fun R : ℝ => M * A * (M * ((R ^ n)⁻¹ * B)) ^ (r - 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => (R ^ n)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop hn.ne').inv_tendsto_atTop
    have h1 := ((h0.mul_const B).const_mul M).rpow_const (p := r-1)
      (Or.inr (sub_pos.mpr hr).le)
    simpa only [zero_mul, mul_zero, Real.zero_rpow (sub_pos.mpr hr).ne'] using
      h1.const_mul (M*A)
  obtain ⟨R,hR,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨h,hh,hint,hb⟩ := hex R hR
  let u := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g h
  let v := g - u
  obtain ⟨hl,hu⟩ := low_pass_bounds g h hb
  rw [hint] at hl
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hh] with ξ hξ
    have hs : 𝓕 (g-u) = 𝓕 g - 𝓕 u := map_sub (FourierTransform.fourierCLM ℂ _) g u
    rw [show v = g-u from rfl, hs]
    simp [u, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, hξ]
  · have hi : Integrable (fun x => ‖(u x).re‖ ^ r) := by
      have hr0 := zero_lt_one.trans hr
      have hh := ((u.postcompCLM Complex.reCLM).memLp (ENNReal.ofReal r) volume).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hr0.le] at hh
      exact hh
    have he (x) : f x - (v x).re = (u x).re := by
      change f x - ((f x : ℂ) - u x).re = _
      simp
    simp_rw [he]
    let C := M * ((R ^ n)⁻¹ * B)
    calc
      _ ≤ ∫ x, ‖u x‖ * C ^ (r-1) := by
        apply integral_mono hi (u.integrable.norm.mul_const _)
        intro x
        have h0 := norm_nonneg (u x)
        calc
          _ ≤ ‖u x‖ ^ r := Real.rpow_le_rpow (norm_nonneg _)
            (Complex.abs_re_le_norm _) (by linarith)
          _ = ‖u x‖ * ‖u x‖ ^ (r-1) := by
            have hx := Real.rpow_add_of_nonneg h0 (by norm_num : (0:ℝ) ≤ 1)
              (sub_pos.mpr hr).le
            rw [Real.rpow_one, show (1:ℝ) + (r - 1) = r by ring] at hx
            exact hx
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow h0 (hu x) (by linarith)) h0
      _ = (∫ x, ‖u x‖) * C ^ (r-1) := integral_mul_const _ _
      _ ≤ M * A * C ^ (r-1) := mul_le_mul_of_nonneg_right hl (by unfold C; positivity)
      _ < ε := hsmall

/-- Passing a zero pairing through approximation in the dual exponent. -/
theorem annihilator_closure {r : ℝ} (hqr : Real.HolderConjugate q r)
    {w f : Space n → ℝ} (hw : MemLp w (ENNReal.ofReal q) volume)
    (hf : MemLp f (ENNReal.ofReal r) volume)
    (approximants : ∀ ε : ℝ, 0 < ε → ∃ u : Space n → ℝ, MemLp u (ENNReal.ofReal r) volume ∧
      (∫ x, w x * u x) = 0 ∧ (∫ x, ‖f x - u x‖ ^ r) < ε) :
    (∫ x, w x * f x) = 0 := by
  have hc := hqr.ennrealOfReal
  let C := (∫ x, ‖w x‖ ^ q) ^ (1/q)
  have hc0 : 0 ≤ C :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  let Z := ‖∫ x, w x * f x‖
  by_contra hn
  have hz : 0 < Z := norm_pos_iff.mpr hn
  have ht : Tendsto (fun ε : ℝ => C * ε ^ (1/r)) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using
      (he.rpow_const_nhds_zero (one_div_pos.mpr hqr.symm.pos)).const_mul C
  obtain ⟨ε,hε,hle⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hz))).exists
  obtain ⟨u,hu,hwu,hsmall⟩ := approximants ε hε
  apply (not_le_of_gt hle)
  calc
    Z = ‖∫ x, w x * (f x-u x)‖ := by
      simp only [mul_sub]
      have h1 : Integrable (fun x => w x * f x) := hw.integrable_mul hf
      have h2 : Integrable (fun x => w x * u x) := hw.integrable_mul hu
      rw [integral_sub h1 h2, hwu, sub_zero]
    _ ≤ ∫ x, ‖w x‖ * ‖f x-u x‖ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => w x * (f x-u x))
    _ ≤ C * (∫ x, ‖f x-u x‖ ^ r) ^ (1/r) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hqr
        (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
        hw.norm (hf.sub hu).norm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsmall.le
      (one_div_pos.mpr hqr.symm.pos).le) hc0

/-- Analytic test-space inputs. The last field is graph approximation
only for Schwartz functions whose Fourier transforms vanish near zero.
It does not quantify over solutions or distributional annihilators. -/
structure TestCalculus (L : (Space n → ℝ) → Space n → ℝ) (α r : ℝ) : Prop where
  integrable : ∀ φ, Test φ → Integrable (L φ)
  dual : ∀ φ, Test φ → MemLp (L φ) (ENNReal.ofReal r) volume
  multiplier : ∀ φ, Test φ → ∀ ξ, angularFourier (fun x => (L φ x : ℂ)) ξ =
    (‖ξ‖ ^ α : ℝ) • angularFourier (fun x => (φ x : ℂ)) ξ
  cutoff : ∀ v : 𝓢(Space n, ℂ), (∀ᶠ ξ in 𝓝 0, (𝓕 v) ξ = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ φ, Test φ ∧ (∫ x, ‖(v x).re - L φ x‖ ^ r) < ε

/-- Homogeneous uniqueness without a structure theorem for distributions
supported at one point. Use the two density steps in the dual space. -/
theorem TestCalculus.liouville {L : (Space n → ℝ) → Space n → ℝ} {r : ℝ}
    (cal : TestCalculus L α r) (hn : 0 < n) (hqr : Real.HolderConjugate q r)
    {w : Space n → ℝ} (hw : MemLp w (ENNReal.ofReal q) volume)
    (hw0 : ∀ φ, Test φ → (∫ x, w x * L φ x) = 0) :
    w =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hw.locallyIntegrable (ENNReal.one_le_ofReal.mpr hqr.lt.le))
  intro f hd hc
  simp only [smul_eq_mul, mul_comm (f _) (w _)]
  apply annihilator_closure hqr hw ((hc.toSchwartzMap hd).memLp _ volume)
  intro ε hε
  obtain ⟨v,hv,he⟩ := high_pass_dense hn hqr.symm.lt (f := f) ⟨hd,hc⟩ hε
  have hm : MemLp (fun x => (v x).re) (ENNReal.ofReal r) volume :=
    (v.postcompCLM Complex.reCLM).memLp _ _
  refine ⟨_, hm, annihilator_closure hqr hw hm ?_, he⟩
  intro δ hδ
  obtain ⟨φ,hφ,he'⟩ := cal.cutoff v hv δ hδ
  exact ⟨_, cal.dual φ hφ, hw0 φ hφ, he'⟩

/-- All four fields of the core inverse interface for arbitrary Lᵖ input. -/
theorem inverse_data {L : (Space n → ℝ) → Space n → ℝ} {r s : ℝ}
    (ha : 0 < α) (han : α < n)
    (hps : Real.HolderConjugate p s) (hqr : Real.HolderConjugate q r)
    (he : q⁻¹ = p⁻¹ - α / n) (cal : TestCalculus L α r)
    {g : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    Global.InverseData L α q g := by
  have hc := hqr.ennrealOfReal
  have hn : 0 < n := by exact_mod_cast ha.trans han
  exact ⟨(potential_pairing ha han hps.lt hqr he hg (f := fun _ => (0 : ℝ)) MemLp.zero').1,
    fun u hu φ hφ => hu.integrable_mul (cal.dual φ hφ),
    fun φ hφ => (testing_inverse ha han hps hqr he hg (cal.dual φ hφ)
      (cal.integrable φ hφ) hφ (cal.multiplier φ hφ)).2,
    fun _ hw => cal.liouville hn hqr hw⟩

/-- The Lane–Emden system. The nonlinear sources have the correct HLS
exponents automatically. Only the action on tests is supplied. -/
theorem lane_emden {L : (Space n → ℝ) → Space n → ℝ} {P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P+1)⁻¹ + (Q+1)⁻¹ = 1 - α / n)
    (c₁ : TestCalculus L α ((P+1)/P)) (c₂ : TestCalculus L α ((Q+1)/Q))
    {U V : Space n → ℝ} (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P+1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q+1)) volume) :
    (Global.Distributional L U (fun x => V x ^ Q) ∧
      Global.Distributional L V (fun x => U x ^ P)) ↔
      U =ᵐ[volume] Global.rieszPotential α (fun x => V x ^ Q) ∧
      V =ᵐ[volume] Global.rieszPotential α (fun x => U x ^ P) := by
  have conj (a : ℝ) (ha' : 0 < a) : Real.HolderConjugate (a+1) ((a+1)/a) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr (by ring_nf)
  have power (a : ℝ) (ha' : 0 < a) (w : Space n → ℝ) (pw : ∀ᵐ x, 0 ≤ w x)
      (hw : MemLp w (ENNReal.ofReal (a+1)) volume) :
      MemLp (fun x => w x ^ a) (ENNReal.ofReal ((a+1)/a)) volume := by
    rw [ENNReal.ofReal_div_of_pos ha']
    have h := hw.norm_rpow_div (ENNReal.ofReal a)
    rw [ENNReal.toReal_ofReal ha'.le] at h
    exact h.ae_eq (pw.mono fun x hx => by simp [Real.norm_of_nonneg hx])
  apply Global.lane_emden_equivalence hu hv
  · apply inverse_data ha han (conj Q hq).symm (conj P hp) _ c₁ (power Q hq V pv hv)
    linarith [(conj Q hq).inv_add_inv_eq_one]
  · apply inverse_data ha han (conj P hp).symm (conj Q hq) _ c₂ (power P hp U pu hu)
    linarith [(conj P hp).inv_add_inv_eq_one]

/-! ## An L¹ realization of the homogeneous symbol -/

/-- Absolute summability of the L¹ costs allows summation on the Fourier side. -/
private theorem fourier_sum (f : ℕ → Space n → ℂ) (hi : ∀ j, Integrable (f j))
    (hs : Summable fun j => ∫ x, ‖f j x‖) :
    ∃ g : Space n → ℂ, Integrable g ∧ ∀ ξ, HasSum (fun j => 𝓕 (f j) ξ) (𝓕 g ξ) := by
  let g x := ∑' j, f j x
  have he (ξ : Space n) : HasSum (fun j => 𝓕 (f j) ξ) (𝓕 g ξ) := by
    let W := fun j (x : Space n) => 𝐞 (-⟪x,ξ⟫) • f j x
    have i (j : ℕ) : Integrable (W j) := (Real.fourierIntegral_convergent_iff ξ).2 (hi j)
    have z : Summable fun j => ∫ x, ‖W j x‖ := by simpa only [W,Circle.norm_smul] using hs
    have u := hasSum_integral_of_summable_integral_norm i z
    simp only [Real.fourier_eq,g,Circle.smul_def,smul_eq_mul,← tsum_mul_left]
    simpa only [W,Circle.smul_def,smul_eq_mul,tsum_mul_left] using u
  by_cases hg : Integrable g
  · exact ⟨g,hg,he⟩
  · refine ⟨fun _ => 0,integrable_zero _ _ _,fun ξ => ?_⟩
    have u := he ξ
    rw [Real.fourier_eq,integral_undef (mt (Real.fourierIntegral_convergent_iff ξ).mp hg)] at u
    simpa [Real.fourier_eq] using u

def bump (n : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def freq (ξ : Space n) := 2 * Real.pi * ‖ξ‖

private theorem freq_pos {ξ : Space n} (h : ξ ≠ 0) : 0 < freq ξ :=
  mul_pos (by positivity) (norm_pos_iff.mpr h)

private theorem band_smooth {h : Space n → ℂ} (hd : ContDiff ℝ ∞ h)
    (hz : ∀ᶠ ξ in 𝓝 (0 : Space n), h ξ = 0) (β : ℝ) :
    ContDiff ℝ ∞ (fun ξ => (freq ξ)^β • h ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hx : ξ = 0
  · subst ξ
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (hz.mono fun x he => by simp [he])
  · exact ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).rpow contDiffAt_const
      (freq_pos hx).ne').smul (hd.contDiffAt)

private theorem annular_symbol {R : ℝ} (hr : 0 < R) (β : ℝ) (n : ℕ) :
    ∃ φ : 𝓢(Space n, ℂ), ∀ ξ,
      φ ξ = freq ξ^β • ((bump n ξ - bump n (R • ξ) : ℝ) : ℂ) := by
  let b := bump n
  let h := fun ξ => ((b ξ - b (R • ξ) : ℝ) : ℂ)
  have hd : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp
    (b.contDiff.sub (b.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space n => R • x) by fun_prop)))
  have hc : HasCompactSupport h :=
    (b.hasCompactSupport.sub (b.hasCompactSupport.comp_smul hr.ne')).comp_left
      Complex.ofReal_zero
  have hz : ∀ᶠ ξ in 𝓝 (0 : Space n), h ξ = 0 := by
    have hD : Tendsto (fun ξ : Space n => R • ξ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R)).smul (tendsto_id (α := Space n) (x := 𝓝 0))
    have u := b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos)
    filter_upwards [u,hD.eventually u] with ξ h₁ h₂
    simp only [h, show b ξ = 1 from h₁,show b (R • ξ) = 1 from h₂,sub_self,Complex.ofReal_zero]
  exact ⟨(hc.smul_left (f := fun ξ => freq ξ^β)).toSchwartzMap
    (band_smooth hd hz β),fun _ => rfl⟩

/-- Telescoping the annuli, either inwards (R > 1, β > 0, E = 0)
or outwards (R < 1, β < 0, E = 1). The price of each annulus in L¹
is multiplied by R^(-β), strictly below one. -/
theorem dyadic_multiplier {R β E : ℝ} (hr : 0 < R) (hb : β ≠ 0) (hs : R^(-β) < 1)
    (hl : ∀ ξ : Space n, ξ ≠ 0 →
      Tendsto (fun j : ℕ => bump n (R^j • ξ)) atTop (𝓝 E)) :
    ∃ g : Space n → ℂ, Integrable g ∧
      ∀ ξ, 𝓕 g ξ = freq ξ^β • ((bump n ξ - E : ℝ) : ℂ) := by
  obtain ⟨φ,hφ⟩ := annular_symbol hr β n
  choose h φh hi _ using fun j : ℕ => scaled_inverse φ (pow_pos hr j)
  let a := R^(-β)
  have ha : 0 < a := Real.rpow_pos_of_pos hr _
  let f (j : ℕ) (x : Space n) := a^j • h j x
  have i (j) : Integrable (f j) := (h j).integrable.smul (a^j)
  have m (j : ℕ) : (∫ x, ‖f j x‖) = a^j * ∫ x, ‖(𝓕⁻ φ) x‖ := by
    simp_rw [f,norm_smul,Real.norm_of_nonneg (pow_pos ha j).le]
    rw [integral_const_mul,hi]
  have z : Summable fun j => ∫ x, ‖f j x‖ := by
    simp_rw [m]
    exact (summable_geometric_of_lt_one ha.le hs).mul_right _
  obtain ⟨g,hg,e⟩ := fourier_sum f i z
  refine ⟨g,hg,fun ξ => ?_⟩
  let u (j : ℕ) := freq ξ^β • (bump n (R^j • ξ) : ℂ)
  have step (j : ℕ) : 𝓕 (f j) ξ = u j - u (j+1) := by
    have e₁ : 𝓕 (f j) ξ = a^j • (𝓕 (h j)) ξ := by
      rw [SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq,← integral_smul]
      exact integral_congr_ae (.of_forall fun x => smul_comm _ _ _)
    have e₂ : freq (R^j • ξ) = R^j * freq ξ := by
      rw [freq,freq,norm_smul,Real.norm_of_nonneg (pow_pos hr j).le]
      ring
    have e₃ : a^j * (R^j)^β = 1 := by
      rw [← Real.rpow_natCast_mul hr.le,mul_comm (j:ℝ),Real.rpow_mul_natCast hr.le,
        show a = (R^β)⁻¹ from Real.rpow_neg hr.le β,inv_pow,inv_mul_cancel₀ (by positivity)]
    rw [e₁,φh,hφ,e₂,Real.mul_rpow (by positivity) (by unfold freq; positivity),
      smul_smul,← mul_assoc,e₃,one_mul,Complex.ofReal_sub,smul_sub]
    simp only [u,pow_succ',mul_smul]
  have lim : Tendsto u atTop (𝓝 (freq ξ^β • (E : ℂ))) := by
    by_cases hx : ξ = 0
    · subst ξ
      simp [u,freq,Real.zero_rpow hb]
    · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hl ξ hx)).const_smul _
  have w := (e ξ).tendsto_sum_nat
  simp_rw [step,Finset.sum_range_sub'] at w
  have t := tendsto_nhds_unique w (tendsto_const_nhds.sub lim)
  simpa only [u,pow_zero,one_smul,Complex.ofReal_sub,smul_sub] using t

private theorem smooth_lift (F : 𝓢(Space n, ℂ)) :
    ∃ g : Space n → ℂ, Continuous g ∧ Integrable g ∧ ∀ ξ, 𝓕 g ξ = F ξ := by
  let h : 𝓢(Space n, ℂ) := 𝓕⁻ F
  refine ⟨⇑h,h.continuous,h.integrable,fun ξ => ?_⟩
  unfold h
  rw [← SchwartzMap.fourier_coe,FourierInvPair.fourier_fourierInv_eq]

private theorem product_lift {g : Space n → ℂ} (hg : Integrable g) (F : 𝓢(Space n, ℂ)) :
    ∃ h : Space n → ℂ, Continuous h ∧ Integrable h ∧ ∀ ξ, 𝓕 h ξ = 𝓕 g ξ * F ξ := by
  let f : 𝓢(Space n, ℂ) := 𝓕⁻ F
  have b : BddAbove (range fun x => ‖f x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 f,forall_mem_range.mpr (fun x => f.norm_le_seminorm ℝ x)⟩
  refine ⟨_,b.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
    hg f.continuous,hg.integrable_convolution _ f.integrable,fun ξ => ?_⟩
  rw [fourier_mul_convolution_eq hg f.integrable,← SchwartzMap.fourier_coe]
  simp only [f, FourierInvPair.fourier_fourierInv_eq]

private theorem low_lift {β : ℝ} (F : 𝓢(Space n, ℂ))
    (h : 0 < β ∨ ∀ᶠ ξ in 𝓝 0, F ξ = 0) :
    ∃ g : Space n → ℂ, Continuous g ∧ Integrable g ∧
      ∀ ξ, 𝓕 g ξ = freq ξ^β • ((bump n ξ : ℂ) * F ξ) := by
  rcases h with hp | hz
  · have hl (ξ : Space n) (hx : ξ ≠ 0) :
        Tendsto (fun j : ℕ => bump n ((2:ℝ)^j • ξ)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
        (norm_pos_iff.mpr hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht.eventually (eventually_ge_atTop (bump n).rOut)] with j hj
      exact ((bump n).zero_of_le_dist (by
        rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)]
        exact hj)).symm
    obtain ⟨g,hg,eg⟩ := dyadic_multiplier (by norm_num : (0:ℝ) < 2) hp.ne'
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) hl
    obtain ⟨k,ck,ik,ek⟩ := product_lift hg F
    refine ⟨k,ck,ik,fun ξ => ?_⟩
    rw [ek,eg,sub_zero,smul_mul_assoc]
  · let b := bump n
    let H := fun ξ => (b ξ : ℂ) * F ξ
    have hH : HasCompactSupport H :=
      (b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
    have dH : ContDiff ℝ ∞ H := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (F.smooth ⊤)
    have z : ∀ᶠ ξ in 𝓝 0, H ξ = 0 := hz.mono fun ξ hξ => by simp [H,hξ]
    exact smooth_lift ((hH.smul_left (f := fun ξ => freq ξ^β)).toSchwartzMap
      (band_smooth dH z β))

private theorem high_lift (β : ℝ) (F : 𝓢(Space n, ℂ)) :
    ∃ g : Space n → ℂ, Continuous g ∧ Integrable g ∧
      ∀ ξ, 𝓕 g ξ = freq ξ^β • (((bump n ξ - 1 : ℝ) : ℂ) * F ξ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|β|+1)
  let s := β - ((2*k : ℕ) : ℝ)
  have hneg : s < 0 := by unfold s; push_cast; linarith [le_abs_self β]
  have b0 : bump n (0 : Space n) = 1 := (bump n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (bump n).rIn_pos.le)
  have hl (ξ : Space n) (_ : ξ ≠ 0) :
      Tendsto (fun j : ℕ => bump n ((1/2:ℝ)^j • ξ)) atTop (𝓝 1) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).smul_const ξ
    rw [zero_smul] at hz
    simpa only [b0, Function.comp_def] using ((bump n).continuous.continuousAt.tendsto.comp hz)
  obtain ⟨g,hg,eg⟩ := dyadic_multiplier (by norm_num : (0:ℝ) < 1/2) hneg.ne
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)) hl
  let P := fun ξ : Space n => freq ξ^(2*k)
  have ht : Function.HasTemperateGrowth P := by
    have w := ((Function.HasTemperateGrowth.const (E := Space n) ((2*Real.pi)^2)).mul
      (Function.hasTemperateGrowth_norm_sq (Space n))).pow k
    have he : P = ((fun _ : Space n => (2*Real.pi)^2) * fun x => ‖x‖^2)^k := by
      ext x
      simp only [P,freq,Pi.pow_apply,Pi.mul_apply,pow_mul,mul_pow]
    exact he.symm ▸ w
  obtain ⟨u,cu,iu,eu⟩ := product_lift hg (SchwartzMap.smulLeftCLM ℂ P F)
  refine ⟨u,cu,iu,fun ξ => ?_⟩
  rw [eu,eg,SchwartzMap.smulLeftCLM_apply_apply ht]
  by_cases hx : ξ = 0
  · subst ξ
    simp [b0]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,show P ξ = freq ξ^((2*k : ℕ):ℝ)
    from (Real.rpow_natCast _ _).symm, ← Real.rpow_add (freq_pos hx),show s + ((2*k:ℕ):ℝ) = β from sub_add_cancel _ _]

/-! ## The concrete fractional Laplacian on real tests -/

open scoped ComplexConjugate

def symbol (α : ℝ) (φ : Space n → ℝ) (ξ : Space n) : ℂ :=
  (2 * Real.pi * ‖ξ‖) ^ α • 𝓕 (fun x => (φ x : ℂ)) ξ

def fractional (α : ℝ) (φ : Space n → ℝ) (x : Space n) : ℝ :=
  (𝓕⁻ (symbol α φ) x).re

private theorem symbol_symmetry (α : ℝ) (φ : Space n → ℝ) (ξ : Space n) :
    conj (symbol α φ ξ) = symbol α φ (-ξ) := by
  have he : conj (𝓕 (fun x => (φ x : ℂ)) ξ) = 𝓕 (fun x => (φ x : ℂ)) (-ξ) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I,inner_neg_right,mul_neg,Complex.ofReal_neg]
    simp only [neg_mul]
  simp only [symbol,Complex.real_smul, map_mul,Complex.conj_ofReal, he, norm_neg]

theorem fractional_real (α : ℝ) (φ : Space n → ℝ) :
    (fun x => (fractional α φ x : ℂ)) = 𝓕⁻ (symbol α φ) := by
  funext x
  have e : conj (𝓕⁻ (symbol α φ) x) = 𝓕⁻ (symbol α φ) x := by
    rw [Real.fourierInv_eq',← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I,inner_neg_left,mul_neg,neg_mul,Complex.ofReal_neg, symbol_symmetry]
  apply Complex.ext
  · rfl
  · have z := congrArg Complex.im e
    rw [Complex.conj_im] at z
    rw [Complex.ofReal_im]
    linarith

theorem fractional_scout (α : ℝ) {φ : Space n → ℝ} (hφ : Test φ) :
    (fun x => (fractional α φ x : ℂ)) =
    Scout4.Fractional.rieszDeriv ((hφ.2.toSchwartzMap hφ.1).postcompCLM Complex.ofRealCLM) α :=
  fractional_real α φ

private theorem symbol_integrable (ha : 0 < α) {φ : Space n → ℝ} (hφ : Test φ) :
    Integrable (symbol α φ) := by
  let ψ := (hφ.2.toSchwartzMap hφ.1).postcompCLM Complex.ofRealCLM
  exact Scout4.Fractional.integrable_rieszDeriv_symbol_smul_fourier ψ
    (s := α) (by simp [Space]; linarith)

/-- A continuous L¹ inverse transform of the homogeneous multiplier on a
Schwartz function. For negative orders we require a hole around the origin. -/
theorem power_lift {β : ℝ} (F : 𝓢(Space n, ℂ))
    (h : 0 < β ∨ ∀ᶠ ξ in 𝓝 0, F ξ = 0) :
    ∃ g : Space n → ℂ, Continuous g ∧ Integrable g ∧
      ∀ ξ, 𝓕 g ξ = freq ξ^β • F ξ := by
  obtain ⟨l,cl,il,el⟩ := low_lift F h
  obtain ⟨r,cr,ir,er⟩ := high_lift β F
  refine ⟨fun x => l x - r x,cl.sub cr,il.sub ir,fun ξ => ?_⟩
  have e : 𝓕 (fun x => l x - r x) ξ = 𝓕 l ξ - 𝓕 r ξ := by
    simp_rw [Real.fourier_eq,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 il)
      ((Real.fourierIntegral_convergent_iff ξ).2 ir)
  rw [e,el,er,← smul_sub,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,sub_sub_cancel]

/-- For all positive orders, the physical representative of a test image
is continuous and integrable. -/
theorem fractional_transform (ha : 0 < α) {φ : Space n → ℝ} (hφ : Test φ) :
    Continuous (fractional α φ) ∧ Integrable (fractional α φ) ∧
    𝓕 (fun x => (fractional α φ x : ℂ)) = symbol α φ := by
  let v := (hφ.2.toSchwartzMap hφ.1).postcompCLM Complex.ofRealCLM
  obtain ⟨g,c,i,h⟩ := power_lift (𝓕 v) (Or.inl ha)
  have e : 𝓕 g = symbol α φ := funext h
  have j : Integrable (𝓕 g) := by rw [e]; exact symbol_integrable ha hφ
  rw [fractional_real]
  unfold fractional
  rw [← e,c.fourierInv_fourier_eq i j]
  exact ⟨Complex.continuous_re.comp c,i.re,rfl⟩

theorem fractional_L1 (ha : 0 < α) {φ : Space n → ℝ} (hφ : Test φ) :
    Integrable (fractional α φ) := (fractional_transform ha hφ).2.1

/-- An L¹ source for any Schwartz datum with a spectral hole. -/
theorem highpass_preimage (α : ℝ) (v : 𝓢(Space n, ℂ))
    (hv : ∀ᶠ ξ in 𝓝 0, (𝓕 v) ξ = 0) :
    ∃ f : Space n → ℂ, Integrable f ∧
      ∀ ξ, freq ξ ^ α • 𝓕 f ξ = (𝓕 v) ξ := by
  obtain ⟨f,_,i,h⟩ := power_lift (β := -α) (𝓕 v) (Or.inr hv)
  refine ⟨f,i,fun ξ => ?_⟩
  by_cases hx : ξ = 0
  · subst ξ
    rw [h,hv.self_of_nhds,smul_zero,smul_zero]
  rw [h,smul_smul,← Real.rpow_add (freq_pos hx),add_neg_cancel,Real.rpow_zero,one_smul]

private theorem test_bound (α : ℝ) (φ : Space n → ℝ) :
    ∃ M > 0, ∀ x, ‖fractional α φ x‖ ≤ M := by
  refine ⟨(∫ ξ, ‖symbol α φ ξ‖)+1,add_pos_of_nonneg_of_pos
    (integral_nonneg (fun _ => norm_nonneg _)) one_pos,fun x => ?_⟩
  have he := congrFun (fractional_real α φ) x
  rw [← Complex.norm_real, he, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [Circle.norm_smul]
  exact le_add_of_nonneg_right zero_le_one

private def realConvolution (f g : Space n → ℝ) := f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g

private theorem conv_to_complex (f g : Space n → ℝ) :
    (fun x => (realConvolution f g x : ℂ)) =
      ((fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] fun x => (g x : ℂ)) := by
  funext x
  rw [realConvolution,convolution_mul,convolution_mul]
  simp_rw [← Complex.ofReal_mul]
  exact (integral_ofReal (𝕜 := ℂ) (f := fun t => f t * g (x-t))).symm

private theorem conv_test {f g : Space n → ℝ} (hf : Integrable f)
    (hc : HasCompactSupport f) (hg : Test g) : Test (realConvolution f g) :=
  ⟨hg.2.contDiff_convolution_right _ hf.locallyIntegrable hg.1,hc.convolution _ hg.2⟩

/-- Testing commutes with convolution by a compactly supported L¹ function. -/
private theorem conv_fractional (ha : 0 < α) {f g : Space n → ℝ} (hf : Integrable f)
    (hc : HasCompactSupport f) (hg : Test g) :
    fractional α (realConvolution f g) = realConvolution f (fractional α g) := by
  obtain ⟨cg,ig,eg⟩ := fractional_transform ha hg
  obtain ⟨M,_,hm⟩ := test_bound α g
  let G := fun x => (fractional α g x : ℂ)
  let T := ((fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] G)
  have b : BddAbove (range fun x => ‖G x‖) :=
    ⟨M,forall_mem_range.mpr (fun x => by simpa [G] using hm x)⟩
  have c : Continuous T := b.continuous_convolution_right_of_integrable _
    hf.ofReal (Complex.continuous_ofReal.comp cg)
  have i : Integrable T := hf.ofReal.integrable_convolution _ ig.ofReal
  have j : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have jf : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have jg : Integrable (fun x => (fractional α g x : ℂ)) := ig.ofReal
  have jr : Integrable (fun x => (g x : ℂ)) := j.ofReal
  have e : 𝓕 T = symbol α (realConvolution f g) := by
    funext ξ
    unfold T G
    rw [fourier_mul_convolution_eq jf jg,eg,symbol,symbol,conv_to_complex,
      fourier_mul_convolution_eq jf jr,mul_smul_comm]
  have it : Integrable (𝓕 T) := e.symm ▸ symbol_integrable ha (conv_test hf hc hg)
  funext x
  apply Complex.ofReal_injective
  rw [show (fractional α (realConvolution f g) x : ℂ) = _ from congrFun (fractional_real _ _) x,
    ← e,c.fourierInv_fourier_eq i it]
  exact (congrFun (conv_to_complex f (fractional α g)) x).symm

private theorem conv_real_part {f : Space n → ℂ} {g : Space n → ℝ}
    (hf : Integrable f) (cg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : Space n) :
    ((f ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] (fun y => (g y : ℂ)) : Space n → ℂ) x).re =
      realConvolution (fun y => (f y).re) g x := by
  have i : Integrable (fun t => f t * (g (x-t) : ℂ)) := by
    simp_rw [mul_comm (f _)]
    exact hf.bdd_mul (c := M) (by fun_prop)
      (.of_forall fun t => by simpa using hM (x-t))
  rw [realConvolution,convolution_mul,convolution_mul]
  have j := integral_re i
  simpa [Complex.mul_re] using j.symm

private theorem conv_spectral (ha : 0 < α) {f : Space n → ℂ}
    (v : 𝓢(Space n, ℂ)) (hf : Integrable f)
    (eq : ∀ ξ, freq ξ ^ α • 𝓕 f ξ = (𝓕 v) ξ)
    {g : Space n → ℝ} (hg : Test g) :
    realConvolution (fun x => (f x).re) (fractional α g) = realConvolution (fun x => (v x).re) g := by
  obtain ⟨cg,ig,eg⟩ := fractional_transform ha hg
  obtain ⟨M,_,hm⟩ := test_bound α g
  let G := fun x => (fractional α g x : ℂ)
  let T := f ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] G
  have b : BddAbove (range fun x => ‖G x‖) :=
    ⟨M,forall_mem_range.mpr (fun x => by simpa [G] using hm x)⟩
  have c : Continuous T := b.continuous_convolution_right_of_integrable _
    hf (Complex.continuous_ofReal.comp cg)
  have i : Integrable T := hf.integrable_convolution _ ig.ofReal
  let ψ := (hg.2.toSchwartzMap hg.1).postcompCLM Complex.ofRealCLM
  let V := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) v ψ
  have jg : Integrable (fun x => (fractional α g x : ℂ)) := ig.ofReal
  have e : 𝓕 T = fun ξ => (𝓕 V) ξ := by
    funext ξ
    unfold T G V
    rw [fourier_mul_convolution_eq hf jg,eg,symbol,mul_smul_comm,
      SchwartzMap.fourier_convolution_apply, fourier_mul_convolution_eq v.integrable ψ.integrable,
      ← SchwartzMap.fourier_coe v,← eq,smul_mul_assoc]
    rfl
  have j : Integrable (𝓕 T) := by rw [e]; exact (𝓕 V).integrable
  have w : T = ⇑V := by
    rw [← c.fourierInv_fourier_eq i j,e,← SchwartzMap.fourierInv_coe]
    simp
  have mb (x : Space n) : ‖g x‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
    rw [← Complex.norm_real]; exact ψ.norm_le_seminorm ℝ x
  funext x
  rw [← conv_real_part hf cg hm,← conv_real_part v.integrable hg.1.continuous mb]
  have h := congrFun w x
  unfold V at h
  rw [SchwartzMap.convolution_apply] at h
  exact congrArg Complex.re h

private theorem conv_norm {f g : Space n → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, ‖realConvolution f g x‖) ≤ (∫ x, ‖f x‖) * ∫ y, ‖g y‖ := by
  have i : Integrable (realConvolution f g) := hf.integrable_convolution _ hg
  refine (integral_mono i.norm (hf.norm.integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) hg.norm) (fun x => ?_)).trans_eq ?_
  · rw [realConvolution,convolution_mul,convolution_mul]
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y => f y * g (x-y))
  · rw [integral_convolution _ hf.norm hg.norm]
    rfl

private theorem conv_change {f k g : Space n → ℝ}
    (hf : Integrable f) (hk : Integrable k) (hg : Continuous g)
    {M : ℝ} (hm : ∀ x, ‖g x‖ ≤ M) :
    (fun x => realConvolution f g x - realConvolution k g x) = realConvolution (fun y => f y - k y) g ∧
      ∀ x, ‖realConvolution f g x - realConvolution k g x‖ ≤ M * ∫ y, ‖f y - k y‖ := by
  have i (x) (l : Space n → ℝ) (hl : Integrable l) :
      Integrable (fun y => g (x-y)*l y) :=
    hl.bdd_mul (c := M) (by fun_prop) (ae_of_all _ fun y => hm (x-y))
  have e (x : Space n) : realConvolution f g x - realConvolution k g x = realConvolution (fun y => f y - k y) g x := by
    simp only [realConvolution,convolution_mul,mul_comm _ (g _),mul_sub]
    rw [integral_sub (i x _ hf) (i x _ hk)]
  refine ⟨funext e,fun x => ?_⟩
  rw [e,realConvolution,convolution_mul,← integral_const_mul]
  simp_rw [mul_comm _ (g _)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (i x _ (hf.sub hk)).norm ((hf.sub hk).norm.const_mul M) fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

private theorem compact_part {f : Space n → ℝ} (hf : Integrable f) {δ : ℝ} (hd : 0 < δ) :
    ∃ k, Integrable k ∧ HasCompactSupport k ∧ (∫ y, ‖f y - k y‖) < δ := by
  have z := (aecover_closedBall (x := (0 : Space n)) (tendsto_id (x := atTop))).integral_tendsto_of_countably_generated hf.norm
  obtain ⟨R,hR⟩ := (z.eventually (lt_mem_nhds (sub_lt_self _ hd))).exists
  let S := Metric.closedBall (0 : Space n) R
  have m : MeasurableSet S := measurableSet_closedBall
  refine ⟨S.indicator f,hf.indicator m,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) support_indicator_subset,?_⟩
  have e : (fun y => ‖f y - S.indicator f y‖) = Sᶜ.indicator (fun y => ‖f y‖) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [e,integral_indicator m.compl]
  change (∫ y, ‖f y‖) - δ < (∫ y in S, ‖f y‖) at hR
  linarith [integral_add_compl m hf.norm]

private theorem mollify (v : 𝓢(Space n, ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : Space n → ℝ, Test g ∧ (∀ x, ‖v x - realConvolution v g x‖ ≤ δ) ∧
      (∫ x, ‖realConvolution v g x‖) ≤ ∫ x, ‖v x‖ := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (v.continuous.uniformContinuous_of_tendsto_cocompact v.tendsto_cocompact) δ hd
  let b : ContDiffBump (0 : Space n) := ⟨r/2,r,by positivity,by linarith⟩
  let g := b.normed volume
  have hg : Test g := ⟨b.contDiff_normed,b.hasCompactSupport_normed⟩
  have i : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  refine ⟨g,hg,fun x => ?_,?_⟩
  · have e : realConvolution v g x =
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (⇑v) : Space n → ℝ) x := by
      rw [realConvolution,convolution_mul_swap,convolution_lsmul]
      simp only [smul_eq_mul,mul_comm]
    rw [e,← dist_eq_norm,dist_comm]
    exact ContDiffBump.dist_normed_convolution_le (φ := b) v.continuous.aestronglyMeasurable
      (fun y hy => (h (Metric.mem_ball.mp hy)).le)
  · have eq : (∫ x, ‖g x‖) = 1 := by
      simp_rw [g,Real.norm_of_nonneg (b.nonneg_normed (μ := volume) _)]
      exact b.integral_normed
    exact (conv_norm v.integrable i).trans_eq (by rw [eq,mul_one])

private theorem int_triangle {u v : Space n → ℝ} (hu : Integrable u) (hv : Integrable v) :
    (∫ x, ‖u x‖) ≤ (∫ x, ‖v x‖) + ∫ x, ‖v x - u x‖ := by
  have i : Integrable (fun x => ‖v x - u x‖) := (hv.sub hu).norm
  rw [← integral_add hv.norm i]
  refine integral_mono hu.norm (hv.norm.add (hv.sub hu).norm) fun x => ?_
  simpa only [sub_sub_cancel] using norm_sub_le (v x) (v x - u x)

/-- First smooth at a fixed scale. Only then truncate the inverse image,
paying the L¹ and uniform costs of that fixed smooth kernel. -/
private theorem compact_image (ha : 0 < α) (v : 𝓢(Space n, ℂ))
    (hv : ∀ᶠ ξ in 𝓝 0, (𝓕 v) ξ = 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ φ, Test φ ∧ (∀ x, ‖(v x).re - fractional α φ x‖ ≤ δ) ∧
      (∫ x, ‖fractional α φ x‖) ≤ (∫ x, ‖(v x).re‖) + 1 := by
  let V := v.postcompCLM Complex.reCLM
  obtain ⟨f,hf,ef⟩ := highpass_preimage α v hv
  obtain ⟨g,hg,ug,bg⟩ := mollify V (half_pos hd)
  have h := conv_spectral ha v hf ef hg
  let F := fun x => (f x).re
  let Y := fractional α g
  let B := ∫ x, ‖Y x‖
  have hb : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨M,hm,hM⟩ := test_bound α g
  have hF : Integrable F := hf.re
  obtain ⟨k,hk,hc,small⟩ := compact_part hF
    (show 0 < min ((δ/2)/M) (1/(B+1)) from lt_min (by positivity) (by positivity))
  have a := (lt_div_iff₀ hm).mp (lt_min_iff.mp small).1
  have b := (lt_div_iff₀ (by positivity : 0 < B+1)).mp (lt_min_iff.mp small).2
  have i : Integrable Y := fractional_L1 ha hg
  obtain ⟨z,p⟩ := conv_change hF hk (fractional_transform ha hg).1 hM
  refine ⟨realConvolution k g,conv_test hk hc hg,?_⟩
  rw [conv_fractional ha hk hc hg]
  change realConvolution F Y = realConvolution V g at h
  change (∀ x, ‖V x - realConvolution k Y x‖ ≤ δ) ∧ (∫ x, ‖realConvolution k Y x‖) ≤ (∫ x, ‖V x‖) + 1
  constructor
  · intro x
    have q : ‖realConvolution F Y x - realConvolution k Y x‖ ≤ δ/2 :=
      (p x).trans (by rw [mul_comm]; exact a.le)
    rw [h] at q
    exact (norm_sub_le_norm_sub_add_norm_sub (V x) (realConvolution V g x) (realConvolution k Y x)).trans
      ((add_le_add (ug x) q).trans_eq (add_halves δ))
  · have i₁ : Integrable (realConvolution k Y) := hk.integrable_convolution _ i
    have i₂ : Integrable (realConvolution F Y) := hF.integrable_convolution _ i
    refine (int_triangle i₁ i₂).trans (add_le_add ?_ ?_)
    · rw [h]
      exact bg
    · change (∫ x, ‖(fun y => realConvolution F Y y - realConvolution k Y y) x‖) ≤ 1
      change (fun x => realConvolution F Y x - realConvolution k Y x) = realConvolution (fun y => F y - k y) Y at z
      rw [z]
      refine (conv_norm (hF.sub hk) i).trans ?_
      change (∫ x, ‖F x - k x‖) * B ≤ 1
      linarith [show 0 ≤ ∫ x, ‖F x - k x‖ from integral_nonneg (fun _ => norm_nonneg _)]

/-- Approximation in any finite dual exponent above one. -/
theorem fractional_cutoff (ha : 0 < α) {r : ℝ} (hr : 1 < r) (v : 𝓢(Space n, ℂ))
    (hv : ∀ᶠ ξ in 𝓝 0, (𝓕 v) ξ = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ φ, Test φ ∧ (∫ x, ‖(v x).re - fractional α φ x‖^r) < ε := by
  let C := 2 * (∫ x, ‖(v x).re‖) + 1
  have hp := sub_pos.mpr hr
  have ht : Tendsto (fun δ : ℝ => δ^(r-1) * C) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using (z.rpow_const_nhds_zero hp).mul_const C
  obtain ⟨δ,hd,hs⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨φ,hφ,ub,ib⟩ := compact_image ha v hv hd
  have i : Integrable (fun x => (v x).re) := v.integrable.re
  have j := fractional_L1 ha hφ
  have ji : Integrable (fun x => ‖(v x).re - fractional α φ x‖) := (i.sub j).norm
  have h₁ : (∫ x, ‖(v x).re - fractional α φ x‖) ≤ C := by
    have u := integral_mono ji (i.norm.add j.norm) (fun x => norm_sub_le _ _)
    simp only [Pi.add_apply] at u
    rw [integral_add i.norm j.norm] at u
    unfold C
    linarith
  refine ⟨φ,hφ,lt_of_le_of_lt ?_ hs⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ δ^(r-1) from (Real.rpow_pos_of_pos hd _).le))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (ji.const_mul _) (ae_of_all _ fun x => ?_)
  let z := ‖(v x).re - fractional α φ x‖
  have e := Real.rpow_add_of_nonneg (show 0 ≤ z from norm_nonneg _) hp.le
    (show (0:ℝ) ≤ 1 by norm_num)
  rw [sub_add_cancel,Real.rpow_one] at e
  exact e.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (ub x) hp.le) (norm_nonneg _))

/-- The exact angular multiplier, including at ξ = 0. -/
theorem fractional_symbol (ha : 0 < α) {φ : Space n → ℝ} (hφ : Test φ)
    (ξ : Space n) :
    angularFourier (fun x => (fractional α φ x : ℂ)) ξ =
      (‖ξ‖ ^ α : ℝ) • angularFourier (fun x => (φ x : ℂ)) ξ := by
  rw [Scout4.Riesz.angularFourier_apply, (fractional_transform ha hφ).2.2, symbol,
    Scout4.Riesz.angularFourier_apply,norm_smul, Real.norm_of_nonneg (by positivity :
      0 ≤ (2*Real.pi)⁻¹), ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]

/-- Uniform boundedness follows from the integrability of the weighted
symbol in the bank. Interpolation with L¹ yields every finite dual norm. -/
theorem fractional_dual {φ : Space n → ℝ}
    (hi : Integrable (fractional α φ)) {r : ℝ} (hr : 1 < r) :
    MemLp (fractional α φ) (ENNReal.ofReal r) volume := by
  obtain ⟨M,_,hb⟩ := test_bound α φ
  have h0 := zero_lt_one.trans hr
  refine (integrable_norm_rpow_iff hi.1 (ENNReal.ofReal_ne_zero_iff.mpr h0)
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal h0.le]
  refine (hi.norm.mul_const (M ^ (r-1))).mono'
    (hi.1.norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have eq := Real.rpow_add_of_nonneg (norm_nonneg (fractional α φ x))
    (by norm_num : (0:ℝ) ≤ 1) (sub_pos.mpr hr).le
  rw [Real.rpow_one, show (1:ℝ)+(r-1) = r by ring] at eq
  exact eq.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hb x) (sub_pos.mpr hr).le) (norm_nonneg _))

/-- All four test-space properties for the concrete fractional Laplacian. -/
theorem fractional_test_calculus {r : ℝ} (ha : 0 < α) (hr : 1 < r) :
    TestCalculus (n := n) (fractional α) α r :=
  ⟨fun _ h => fractional_L1 ha h,fun _ h => fractional_dual (fractional_L1 ha h) hr,
    fun _ h => fractional_symbol ha h,fractional_cutoff ha hr⟩
/-- The real fractional Laplacian of §5.3 on the full open critical hyperbola. -/
theorem fractional_lane_emden {P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P+1)⁻¹ + (Q+1)⁻¹ = 1 - α / n)
    {U V : Space n → ℝ} (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P+1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q+1)) volume) :
    (Global.Distributional (fractional α) U (fun x => V x ^ Q) ∧
      Global.Distributional (fractional α) V (fun x => U x ^ P)) ↔
      U =ᵐ[volume] Global.rieszPotential α (fun x => V x ^ Q) ∧
      V =ᵐ[volume] Global.rieszPotential α (fun x => U x ^ P) := by
  have hc (a : ℝ) (h : 0 < a) : 1 < (a+1)/a := by
    rw [lt_div_iff₀ h]
    linarith
  exact lane_emden ha han hp hq crit (fractional_test_calculus ha (hc _ hp))
    (fractional_test_calculus ha (hc _ hq)) pu pv hu hv

/-! ## Axiom audit -/
#print axioms past
#print axioms future
#print axioms prefix_deriv
#print axioms suffix_deriv
#print axioms past_int
#print axioms future_int
#print axioms past_deriv
#print axioms future_deriv
#print axioms past_nonneg
#print axioms future_nonneg
#print axioms past_le
#print axioms past_zero
#print axioms future_bound
#print axioms mode
#print axioms Source
#print axioms Source.mode_d
#print axioms Source.mode_nn
#print axioms Source.mode_bound
#print axioms Source.pair_int
#print axioms Source.pair_zero
#print axioms Source.rect_zero
#print axioms mode_identity
#print axioms Modes
#print axioms transfer
#print axioms power_transfer
#print axioms Profile
#print axioms Profile.int
#print axioms rect
#print axioms flux_limit
#print axioms repaired_cut
#print axioms seriesLag
#print axioms historyTerm
#print axioms future_int_nonneg
#print axioms history_int
#print axioms series_at
#print axioms mode_sum
#print axioms modes_of_integral
#print axioms cut_of_integral
#print axioms residual
#print axioms revConv
#print axioms conv
#print axioms prim
#print axioms variation_of_log_bound
#print axioms rev_prod
#print axioms reverse_pairing
#print axioms reverse_primitive
#print axioms prim_diff
#print axioms prim_ac
#print axioms prim_ae
#print axioms edge_derivative
#print axioms prim_cont
#print axioms prim_bound
#print axioms prim_power_ac
#print axioms prim_power_integral
#print axioms split_bounded
#print axioms split_B
#print axioms mass_balance
#print axioms edge_mass
#print axioms no_constant
#print axioms prefix_diverges
#print axioms restrict_D
#print axioms shift_square
#print axioms finite_balance
#print axioms prefix_balance
#print axioms prefix_mean_zero
#print axioms infinite_energy
#print axioms edgeIso
#print axioms explicit_preimage
#print axioms prefix_preimage
#print axioms onto
#print axioms infiniteHardy
#print axioms infiniteHardy_apply
#print axioms strict_D
#print axioms prefix_flip
#print axioms edge_positive
#print axioms nonneg_pair
#print axioms incompatible
#print axioms edge_simple
#print axioms endpointConjugate
#print axioms conjugate_values
#print axioms endpoint_simple
#print axioms jump
#print axioms strip
#print axioms strip_size
#print axioms jump_abs
#print axioms strip_le
#print axioms projected
#print axioms projected_split
#print axioms step_row
#print axioms Line
#print axioms Op
#print axioms Kernel
#print axioms schur_lag
#print axioms hs_bound
#print axioms Envelope
#print axioms Dominated
#print axioms cap
#print axioms excess
#print axioms excess_limit
#print axioms cap_error
#print axioms cap_norm
#print axioms major
#print axioms major_int
#print axioms cap_meas
#print axioms cap_major
#print axioms cap_mem
#print axioms approx
#print axioms approx_repr
#print axioms Dominated.exists_operator
#print axioms Dominated.operator
#print axioms Dominated.representation
#print axioms capped_limit
#print axioms envelope_limit
#print axioms projected_bound
#print axioms coefficient_ratio
#print axioms coefficient_drop
#print axioms weighted_coefficients
#print axioms exponential_family
#print axioms seriesLag_measurable
#print axioms series_right
#print axioms series_left
#print axioms residual_series_L1
#print axioms residual_measurable
#print axioms series_error
#print axioms exp_row
#print axioms series_envelope
#print axioms series_projected
#print axioms off
#print axioms off_self
#print axioms off_cont
#print axioms root_marginal
#print axioms correction_zero
#print axioms projectedOp
#print axioms projected_limit
#print axioms row_decay
#print axioms line_bound
#print axioms correction_bounds
#print axioms strong_rows
#print axioms step_correction
#print axioms raw_to_projected
#print axioms series_projection_limit
#print axioms ProjectedFamily
#print axioms ProjectedFamily.available
#print axioms ProjectedFamily.raw
#print axioms ProjectedFamily.paired
#print axioms ProjectedFamily.kernels
#print axioms ProjectedFamily.seq
#print axioms ProjectedFamily.limitOp
#print axioms ProjectedFamily.convergence
#print axioms subcritical
#print axioms sphere
#print axioms endpointKernel
#print axioms normalized_smaller
#print axioms normalized_column
#print axioms prefix_columns
#print axioms Annular
#print axioms OnAnnuli
#print axioms annular_dense
#print axioms represents_of_annular
#print axioms prefix_adjoint
#print axioms inverse_on_ball
#print axioms CenteredRows
#print axioms output_row
#print axioms conjugate_on_annuli
#print axioms log_marginal
#print axioms eta_infinite
#print axioms exp_measure_law
#print axioms log_marginal_law
#print axioms past_exp
#print axioms local_mode
#print axioms mode_lower
#print axioms mode_upper
#print axioms adjacent_ratio
#print axioms gain_le_loss
#print axioms partial_antitone
#print axioms truncated_series_antitone
#print axioms ball_potential
#print axioms sphere_series
#print axioms radialMeasure
#print axioms polar_ball
#print axioms prefix_antitone
#print axioms radial_potential_antitone
#print axioms prefix_integrable
#print axioms measurable_series_kernel
#print axioms density_tail
#print axioms radial_tail
#print axioms one_dim_image
#print axioms adj_le
#print axioms adjoint_numbers
#print axioms third_bound
#print axioms zero_unit
#print axioms strip_constant
#print axioms deflated
#print axioms deflated_eq
#print axioms deflated_le
#print axioms deflated_ge
#print axioms deflated_values
#print axioms FiniteChart
#print axioms FiniteChart.values
#print axioms ProjectedFamily.centered
#print axioms OutputChart
#print axioms InputChart
#print axioms chart_constant
#print axioms bounded_pullback
#print axioms integrable_step_test
#print axioms endpoint_test
#print axioms paired_action
#print axioms ProjectedFamily.centered_rows
#print axioms EdgeLimit
#print axioms EdgeLimit.gap
#print axioms uniform_gap
#print axioms power_sum_bound
#print axioms valleyConstant
#print axioms valley_reduce
#print axioms small_power
#print axioms valley_choice
#print axioms valley_exclusive
#print axioms valley_component
#print axioms valley_future
#print axioms valley_past
#print axioms first_mode_le
#print axioms weight
#print axioms weight_history
#print axioms mode_backward
#print axioms RadialDecrease
#print axioms RadialDecrease.source
#print axioms radial_past_lower
#print axioms lag_nonneg
#print axioms localLag
#print axioms localLag_int
#print axioms radialFactor
#print axioms localLag_nn
#print axioms radialFactor_pos
#print axioms radial_mode_upper
#print axioms scale_from_mode
#print axioms valley_combine
#print axioms valley_of_integral
#print axioms bin_error
#print axioms prediction
#print axioms prediction_minmax
#print axioms gate
#print axioms crossing_lag
#print axioms passage
#print axioms bin_leakage
#print axioms grid_norm
#print axioms prediction_of_bins
#print axioms truncated_index
#print axioms prediction_energy
#print axioms angular_shift
#print axioms potential_fourier
#print axioms inverse_schwartz
#print axioms potential_pairing
#print axioms testing_inverse
#print axioms scaled_inverse
#print axioms low_band
#print axioms low_pass_bounds
#print axioms high_pass_dense
#print axioms annihilator_closure
#print axioms TestCalculus
#print axioms TestCalculus.liouville
#print axioms inverse_data
#print axioms lane_emden
#print axioms fourier_sum
#print axioms bump
#print axioms freq
#print axioms freq_pos
#print axioms band_smooth
#print axioms annular_symbol
#print axioms dyadic_multiplier
#print axioms smooth_lift
#print axioms product_lift
#print axioms low_lift
#print axioms high_lift
#print axioms symbol
#print axioms fractional
#print axioms symbol_symmetry
#print axioms fractional_real
#print axioms fractional_scout
#print axioms symbol_integrable
#print axioms power_lift
#print axioms fractional_transform
#print axioms fractional_L1
#print axioms highpass_preimage
#print axioms test_bound
#print axioms realConvolution
#print axioms conv_to_complex
#print axioms conv_test
#print axioms conv_fractional
#print axioms conv_real_part
#print axioms conv_spectral
#print axioms conv_norm
#print axioms conv_change
#print axioms compact_part
#print axioms mollify
#print axioms int_triangle
#print axioms compact_image
#print axioms fractional_cutoff
#print axioms fractional_symbol
#print axioms fractional_dual
#print axioms fractional_test_calculus
#print axioms fractional_lane_emden

end HlsLean.LeftEdge
