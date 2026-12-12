import Scout2.RieszRearrangement
import Scout3.Plane
import HlsLean.GlobalUniqueness
import Scout1.Track1Ready

/-!
# Radial convolution, intersections of balls and rearrangement

For real input `u`, use `HlsScout.distribution volume (fun y => ‖u y‖ₑ)`
and `PDE.Analysis.Rearrangement.symmDecr volume (fun y => ‖u y‖ₑ)` from Scout2.
Its strict quantile, layer cake, equimeasurability, finite-exponent norm identity,
Hardy–Littlewood and one-dimensional Riesz–Sobolev are used directly.

* Reflection pairing (Scout3) proves strict ball overlap loss and strict
  decrease of Riesz potentials, even for sources with flat regions.
* `layer_convolution_antitone` handles infinite lower integrals. Combined
  with the a.e. HLS bound (Scout1), it gives finiteness off the origin.
* `lintegral_rearrangement` uses simultaneous polarization (Scout2),
  upper sets of Lipschitz functions and a monotone truncation. It treats
  both exterior weights as well as a fixed radial interaction kernel.
* `steiner_step` treats three arbitrary functions in product coordinates.
* `strict_of_solves_star` and `secant_of_solves_star` connect the physical
  a.e. system to the positive-radius profiles in the core.

Real negative powers are only compared off the diagonal. All results using
Bochner integrals either prove the needed finiteness or make it explicit.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open PDE.Analysis.Rearrangement Papers.arxiv_2607_05922

namespace HlsLean.Rearrangement

open Global OddReflection

variable {n : ℕ} {e : Space n} {r s R S : ℝ}

private def integrand (k f : ℝ → ℝ) (x z : Space n) : ℝ :=
  k ‖x - z‖ * f ‖z‖

private theorem radial_integral (k f : ℝ → ℝ) {x y : Space n} (h : ‖x‖ = ‖y‖) :
    (∫ z, integrand k f x z) = ∫ z, integrand k f y z := by
  refine isRadial_of_forall_reflectMovingPlane_zero_eq
    (f := fun w : Space n => ∫ z, integrand k f w z) ?_ h
  intro a ha w
  have hp := measurePreserving_reflectMovingPlane ha 0
  rw [← hp.integral_comp (measurableEmbedding_reflectMovingPlane ha 0)
    (integrand k f (reflectMovingPlane a 0 w))]
  apply integral_congr_ae
  filter_upwards with z
  have hz := norm_reflectMovingPlane_sub_reflectMovingPlane ha 0 z 0
  have h0 : reflectMovingPlane a 0 0 = 0 := by simp [reflectMovingPlane_def]
  simp only [h0, sub_zero] at hz
  simp only [integrand, norm_reflectMovingPlane_sub_reflectMovingPlane ha, hz]

private theorem axisNorm (he : ‖e‖ = 1) (t : ℝ) : ‖t • e‖ = |t| := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]

private theorem axisReflect (he : ‖e‖ = 1) (r s t : ℝ) :
    reflectMovingPlane e ((r+s)/2) (t • e) = (r+s-t) • e := by
  rw [reflectMovingPlane_def, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one, ← sub_smul]
  congr 1
  ring

private def paired (e : Space n) (r s : ℝ) (k f : ℝ → ℝ) (z : Space n) : ℝ :=
  (k ‖r • e - z‖ - k ‖s • e - z‖) *
    (f ‖z‖ - f ‖reflectMovingPlane e ((r+s)/2) z‖)

private theorem paired_integral (he : ‖e‖ = 1) {k f : ℝ → ℝ}
    (hr : Integrable (integrand k f (r • e)))
    (hs : Integrable (integrand k f (s • e))) :
    Integrable (paired e r s k f) ∧
    (∫ z, paired e r s k f z) =
      2 * ((∫ z, integrand k f (r • e) z) - ∫ z, integrand k f (s • e) z) := by
  let d := fun z => integrand k f (r • e) z - integrand k f (s • e) z
  let σ := reflectMovingPlane e ((r+s)/2)
  have hi : Integrable d := hr.sub hs
  have hj : Integrable (fun z => d (σ z)) :=
    (integrable_comp_reflectMovingPlane he _).mpr hi
  have hq : paired e r s k f = fun z => d z + d (σ z) := by
    funext z
    have h₁ := norm_reflectMovingPlane_sub he ((r+s)/2) (r • e) z
    have h₂ := norm_reflectMovingPlane_sub he ((r+s)/2) (s • e) z
    rw [axisReflect he r s, add_sub_cancel_left] at h₁
    rw [axisReflect he r s, add_sub_cancel_right] at h₂
    simp only [paired, d, σ, integrand, ← h₁, ← h₂]
    ring
  rw [hq]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, (measurePreserving_reflectMovingPlane he ((r+s)/2)).integral_comp
    (measurableEmbedding_reflectMovingPlane he _) d, ← two_mul]
  exact congrArg (2 * ·) (integral_sub hr hs)

private theorem paired_nonneg (he : ‖e‖ = 1) (hr : 0 ≤ r) (hrs : r ≤ s)
    {k f : ℝ → ℝ} (hk : AntitoneOn k (Ioi 0)) (hf : AntitoneOn f (Ioi 0)) :
    0 ≤ᵐ[volume] paired e r s k f := by
  have : Nonempty (Fin n) := by
    by_contra! h
    exact one_ne_zero (he.symm.trans (norm_eq_zero.mpr (Subsingleton.elim _ _)))
  let m := (r+s)/2
  let σ := reflectMovingPlane e m
  have hm : 0 ≤ m := by unfold m; linarith
  have hd : 0 ≤ m - inner ℝ (r • e) e := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    unfold m
    linarith
  filter_upwards [volume.ae_ne (r • e), volume.ae_ne (s • e), volume.ae_ne (0 : Space n),
    (measurePreserving_reflectMovingPlane he m).quasiMeasurePreserving.ae
      (volume.ae_ne 0)] with z hz hz' hz₀ hσ
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr hz'.symm)
  have c := norm_pos_iff.mpr hz₀
  have d : 0 < ‖σ z‖ := norm_pos_iff.mpr hσ
  have h₁ := norm_reflectMovingPlane_sub_sq_sub_norm_sub_sq he ((r+s)/2) (r • e) z
  rw [axisReflect he r s, add_sub_cancel_left] at h₁
  have h₂ := norm_sq_sub_norm_reflectMovingPlane_sq he m z
  change 0 ≤ (k ‖r • e - z‖ - k ‖s • e - z‖) * (f ‖z‖ - f ‖σ z‖)
  rcases le_total (inner ℝ z e) m with h | h
  · have hx : ‖r • e - z‖ ≤ ‖s • e - z‖ := by
      have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd) (sub_nonneg.mpr h)
      unfold m at hp
      rw [← h₁] at hp
      exact (sq_le_sq₀ a.le b.le).mp (sub_nonneg.mp hp)
    have hy : ‖z‖ ≤ ‖σ z‖ := by
      have hp := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num : (-4:ℝ) ≤ 0) hm) (sub_nonneg.mpr h)
      nlinarith only [c,d,h₂,hp]
    exact mul_nonneg (sub_nonneg.mpr (hk a b hx)) (sub_nonneg.mpr (hf c d hy))
  · have hx : ‖s • e - z‖ ≤ ‖r • e - z‖ := by
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd) (sub_nonpos.mpr h)
      unfold m at hp
      rw [← h₁] at hp
      exact (sq_le_sq₀ b.le a.le).mp (sub_nonpos.mp hp)
    have hy : ‖σ z‖ ≤ ‖z‖ := by
      have hp := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num : (-4:ℝ) ≤ 0) hm) (sub_nonpos.mpr h)
      nlinarith only [c,d,h₂,hp]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hk b a hx))
      (sub_nonpos.mpr (hf d c hy))

private theorem compare_axis (he : ‖e‖ = 1) (hr : 0 ≤ r) (hrs : r ≤ s)
    {k f : ℝ → ℝ} (hk : AntitoneOn k (Ioi 0)) (hf : AntitoneOn f (Ioi 0))
    (hi : Integrable (integrand k f (r • e))) (hj : Integrable (integrand k f (s • e))) :
    (∫ z, integrand k f (s • e) z) ≤ (∫ z, integrand k f (r • e) z) ∧
    ((∃ w, ∀ᶠ z in 𝓝 w, 0 < paired e r s k f z) →
      (∫ z, integrand k f (s • e) z) < ∫ z, integrand k f (r • e) z) := by
  have h := paired_nonneg he hr hrs hk hf
  obtain ⟨h₁,h₂⟩ := paired_integral he hi hj
  constructor
  · have hn := integral_nonneg_of_ae h
    rw [h₂] at hn
    linarith
  · rintro ⟨w,hw⟩
    have hp := (integral_pos_iff_support_of_nonneg_ae h h₁).mpr
      (volume.measure_pos_of_mem_nhds (x := w) (hw.mono fun _ h => h.ne'))
    rw [h₂] at hp
    linarith

/-! ## Balls with arbitrary centres -/

private def cut (R t : ℝ) : ℝ := if t < R then 1 else 0

private theorem anti_cut (R : ℝ) : AntitoneOn (cut R) (Ioi 0) := by
  intro x _ y _ h
  unfold cut
  split_ifs <;> first | norm_num; done | linarith

private theorem lens_indicator (x : Space n) (R S : ℝ) :
    integrand (cut S) (cut R) x =
      (ball (0 : Space n) R ∩ ball x S).indicator (fun _ => (1 : ℝ)) := by
  funext z
  simp only [integrand, cut, indicator, mem_inter_iff, mem_ball, sub_zero,
    dist_comm z x, dist_eq_norm]
  split_ifs <;> simp_all

private theorem lens_finite (a b : Space n) (R S : ℝ) :
    volume (ball a R ∩ ball b S) ≠ ⊤ :=
  (measure_mono inter_subset_left).trans_lt measure_ball_lt_top |>.ne

private theorem lens_int (x : Space n) (R S : ℝ) :
    Integrable (integrand (cut S) (cut R) x) := by
  rw [lens_indicator, integrable_indicator_iff (measurableSet_ball.inter measurableSet_ball)]
  exact integrableOn_const (lens_finite _ _ _ _)

private theorem lens_axis (he : ‖e‖ = 1) (a b : Space n) (R S : ℝ) :
    (volume (ball a R ∩ ball b S)).toReal =
      ∫ z, integrand (cut S) (cut R) (dist a b • e) z := by
  have h : ‖dist a b • e‖ = ‖b - a‖ := by
    rw [axisNorm he, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  rw [radial_integral _ _ h, lens_indicator, integral_indicator_const _
    (measurableSet_ball.inter measurableSet_ball), smul_eq_mul, mul_one, measureReal_def]
  have ht : (fun z => a + z) ⁻¹' (ball a R ∩ ball b S) =
      ball (0 : Space n) R ∩ ball (b - a) S := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, add_sub_cancel_left,
      sub_zero, show z - (b - a) = a + z - b by abel]
  rw [← ht, (measurePreserving_add_left volume a).measure_preimage
    (MeasurableSet.nullMeasurableSet (show MeasurableSet (ball a R ∩ ball b S) from
      measurableSet_ball.inter measurableSet_ball))]

/-- No positivity assumptions on the radii. Includes equality on spheres of separations. -/
theorem volume_inter_ball_antitone {a b c d : Space n} (h : dist a b ≤ dist c d) (R S : ℝ) :
    volume (ball c R ∩ ball d S) ≤ volume (ball a R ∩ ball b S) := by
  by_cases hn : 1 ≤ n
  · have he := norm_stdUnitVec hn
    rw [← ENNReal.toReal_le_toReal (lens_finite _ _ _ _) (lens_finite _ _ _ _),
      lens_axis he, lens_axis he]
    exact (compare_axis he dist_nonneg h (anti_cut S) (anti_cut R)
      (lens_int _ _ _) (lens_int _ _ _)).1
  · have : IsEmpty (Fin n) := by
      have : n = 0 := by omega
      subst n
      infer_instance
    rw [Subsingleton.elim c a, Subsingleton.elim d b]

private theorem lens_witness (he : ‖e‖ = 1) (hr : 0 ≤ r) (hrs : r < s)
    (hR : 0 < R) (hS : 0 < S) (h₁ : r < R + S) (h₂ : |R - S| < s) :
    ∃ w, ∀ᶠ z in 𝓝 w, 0 < paired e r s (cut S) (cut R) z := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h₂
  have h : max (-R) (r-S) < min (min R (r+S)) (min (s-S) (r+s-R)) := by
    simp only [max_lt_iff, lt_min_iff]
    constructor <;> repeat' first | constructor | linarith
  obtain ⟨t,ht,hv⟩ := exists_between h
  simp only [max_lt_iff, lt_min_iff] at ht hv
  let w := t • e
  let σ := reflectMovingPlane e ((r+s)/2)
  have hw : ‖w‖ < R := by rw [axisNorm he]; exact abs_lt.mpr ⟨ht.1,hv.1.1⟩
  have hi : ‖r • e - w‖ < S := by
    unfold w
    rw [← sub_smul, axisNorm he, abs_lt]
    constructor <;> linarith
  have ho : S < ‖s • e - w‖ := by
    unfold w
    rw [← sub_smul, axisNorm he]
    exact lt_of_lt_of_le (by linarith : S < s-t) (le_abs_self _)
  have hj : R < ‖σ w‖ := by
    unfold σ w
    rw [axisReflect he, axisNorm he]
    exact lt_of_lt_of_le (by linarith : R < r+s-t) (le_abs_self _)
  have hc : Continuous σ := (reflectMovingPlaneIsom e _ he).continuous
  refine ⟨w, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hw,
    (continuous_const.sub continuous_id).norm.continuousAt.eventually_lt continuousAt_const hi,
    continuousAt_const.eventually_lt (continuous_const.sub continuous_id).norm.continuousAt ho,
    continuousAt_const.eventually_lt hc.norm.continuousAt hj] with z hz ha hb hd
  change ‖r • e - z‖ < S at ha
  change S < ‖s • e - z‖ at hb
  change R < ‖reflectMovingPlane e ((r+s)/2) z‖ at hd
  simp [paired, cut, hz, ha, hb.not_gt, hd.not_gt]

/-- Strict loss whenever the interval of separations crosses the non-nested
overlap range, even if either endpoint itself is on a plateau. -/
theorem volume_inter_ball_strict {a b c d : Space n} (h : dist a b < dist c d)
    (hR : 0 < R) (hS : 0 < S) (h₁ : dist a b < R + S) (h₂ : |R - S| < dist c d) :
    volume (ball c R ∩ ball d S) < volume (ball a R ∩ ball b S) := by
  have hn : 1 ≤ n := by
    by_contra! hn
    have : n = 0 := by omega
    subst n
    rw [Subsingleton.elim c a, Subsingleton.elim d b] at h
    exact lt_irrefl _ h
  have he := norm_stdUnitVec hn
  rw [← ENNReal.toReal_lt_toReal (lens_finite _ _ _ _) (lens_finite _ _ _ _),
    lens_axis he, lens_axis he]
  exact (compare_axis he dist_nonneg h.le (anti_cut S) (anti_cut R)
    (lens_int _ _ _) (lens_int _ _ _)).2 (lens_witness he dist_nonneg h hR hS h₁ h₂)

#print axioms volume_inter_ball_antitone
#print axioms volume_inter_ball_strict

/-! ## Riesz potentials of decreasing profiles

The stronger strict statement below allows plateaux, including truncated
profiles. A single drop somewhere on the positive axis suffices. -/

variable {l : ℝ} {f : ℝ → ℝ}

/-- Unnormalised potential on a ray, using exactly the kernel in the core. -/
def radialRiesz (e : Space n) (l : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z, riesz l (r • e) z * f ‖z‖

theorem riesz_radial (he : ‖e‖ = 1) (l : ℝ) (f : ℝ → ℝ) (x : Space n) :
    (∫ z, riesz l x z * f ‖z‖) = radialRiesz e l f ‖x‖ :=
  radial_integral (fun t => t ^ (-l)) f (show ‖x‖ = ‖‖x‖ • e‖ by
    rw [axisNorm he, abs_of_nonneg (norm_nonneg x)])

private theorem short_drop (hf : AntitoneOn f (Ioi 0))
    (h : ∃ a > 0, ∃ b > a, f b < f a) {d : ℝ} (hd : 0 < d) :
    ∃ a > 0, ∃ b > a, b < a + d ∧ f b < f a := by
  obtain ⟨u,hu,v,hv,hlt⟩ := h
  by_contra! h
  have H (i : ℕ) : f u ≤ f (u + i * (d/2)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (h _ (by positivity) _ (by linarith) (by linarith))
  obtain ⟨i,hi⟩ := exists_nat_gt ((v - u) / (d/2))
  have hb : v ≤ u + i * (d/2) := by linarith [(div_lt_iff₀ (half_pos hd)).mp hi]
  exact (not_lt_of_ge ((H i).trans (hf (hu.trans hv) ((hu.trans hv).trans_le hb) hb))) hlt

private theorem riesz_witness (he : ‖e‖ = 1) (hl : 0 < l) (hr : 0 ≤ r) (hrs : r < s)
    (hf : AntitoneOn f (Ioi 0)) (h : ∃ a > 0, ∃ b > a, f b < f a) :
    ∃ w, ∀ᶠ z in 𝓝 w, 0 < paired e r s (fun t => t ^ (-l)) f z := by
  obtain ⟨a,ha,b,hb,hb',hba⟩ := short_drop hf h (show 0 < r+s by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 0 (b-(r+s)) < a by
    rw [max_lt_iff]; exact ⟨ha, by linarith⟩)
  obtain ⟨ht₀,htb⟩ := max_lt_iff.mp ht
  let w := (-t) • e
  let σ := reflectMovingPlane e ((r+s)/2)
  have hw : ‖w‖ = t := by rw [axisNorm he, abs_neg, abs_of_pos ht₀]
  have hw' : b < ‖σ w‖ := by
    unfold σ w
    rw [axisReflect he, axisNorm he]
    exact lt_of_lt_of_le (by linarith : b < r+s- -t) (le_abs_self _)
  have h₁ : 0 < ‖r • e - w‖ := by
    unfold w
    rw [← sub_smul, axisNorm he, abs_of_pos (by linarith : 0 < r - -t)]
    linarith
  have h₂ : ‖r • e - w‖ < ‖s • e - w‖ := by
    unfold w
    rw [← sub_smul, ← sub_smul, axisNorm he, axisNorm he, abs_of_pos (by linarith : 0 < r - -t),
      abs_of_pos (by linarith : 0 < s - -t)]
    linarith
  have hc : Continuous σ := (reflectMovingPlaneIsom e _ he).continuous
  have hcr : Continuous (fun z => ‖r • e - z‖) := (continuous_const.sub continuous_id).norm
  have hcs : Continuous (fun z => ‖s • e - z‖) := (continuous_const.sub continuous_id).norm
  refine ⟨w, ?_⟩
  filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
      (show 0 < ‖w‖ by rwa [hw]),
    continuous_norm.continuousAt.eventually_lt continuousAt_const (hw.trans_lt ht'),
    continuousAt_const.eventually_lt hc.norm.continuousAt hw',
    continuousAt_const.eventually_lt hcr.continuousAt h₁,
    hcr.continuousAt.eventually_lt hcs.continuousAt h₂] with z hz ha' hb' hd he'
  exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hd he' (neg_lt_zero.mpr hl)))
    (sub_pos.mpr ((hf (ha.trans hb) ((ha.trans hb).trans hb') hb'.le).trans_lt
      (hba.trans_le (hf hz ha ha'.le))))

theorem riesz_antitone (he : ‖e‖ = 1) (hl : 0 < l) (hf : AntitoneOn f (Ioi 0))
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * f ‖z‖)) :
    AntitoneOn (radialRiesz e l f) (Ioi 0) := by
  intro r hr s hs hrs
  exact (compare_axis he (le_of_lt hr) hrs (k := fun t => t ^ (-l))
    (fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr hl.le)) hf
    (hi _ hr) (hi _ hs)).1

theorem riesz_strict (he : ‖e‖ = 1) (hl : 0 < l) (hf : AntitoneOn f (Ioi 0))
    (h : ∃ a > 0, ∃ b > a, f b < f a)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * f ‖z‖)) :
    StrictAntiOn (radialRiesz e l f) (Ioi 0) := by
  intro r hr s hs hrs
  exact (compare_axis he (le_of_lt hr) hrs.le (k := fun t => t ^ (-l))
    (fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr hl.le)) hf
    (hi _ hr) (hi _ hs)).2 (riesz_witness he hl (le_of_lt hr) hrs hf h)

private theorem drop_of_not_constant (hf : AntitoneOn f (Ioi 0))
    (h : ¬ ∀ a b, 0 < a → 0 < b → f a = f b) : ∃ a > 0, ∃ b > a, f b < f a := by
  by_contra! hc
  apply h
  intro a b ha hb
  rcases lt_trichotomy a b with h | h | h
  · exact le_antisymm (hc a ha b h) (hf ha hb h.le)
  · rw [h]
  · exact le_antisymm (hf hb ha h.le) (hc b hb a h)

private theorem const_kernel_zero (x : Space n) (hl : l < n) :
    (∫ z, riesz l x z) = 0 := by
  have ht := integral_sub_left_eq_self (fun z : Space n => ‖z‖ ^ (-l)) volume x
  unfold riesz
  rw [ht]
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z : Space n => ‖z‖ ^ (-l))
    2 (hR := by norm_num)
  simp only [Space, finrank_euclideanSpace_fin, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _),
    integral_const_mul, smul_eq_mul] at h
  by_contra hne
  have hh := mul_right_cancel₀ hne h
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_neg hl)).ne hh.symm

/-- A nonzero finite potential excludes a constant source. Thus the original
positive representatives suffice to upgrade weak decrease to strict decrease. -/
theorem strict_of_positive_riesz (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (hf : AntitoneOn f (Ioi 0)) {X : ℝ → ℝ} (hp : ∀ r, 0 < r → 0 < X r)
    (hx : ∀ r, 0 < r → X r = radialRiesz e l f r) : StrictAntiOn X (Ioi 0) := by
  have h : Nonempty (Fin n) := by
    have hn' : 0 < n := by exact_mod_cast hl.trans hn
    exact Fin.pos_iff_nonempty.mp hn'
  have hdrop : ∃ a > 0, ∃ b > a, f b < f a := by
    refine drop_of_not_constant hf ?_
    intro heq
    have hz : radialRiesz e l f 1 = 0 := by
      unfold radialRiesz
      calc
        _ = ∫ z, riesz l ((1:ℝ) • e) z * f 1 := by
          apply integral_congr_ae
          filter_upwards [volume.ae_ne (0 : Space n)] with z hz
          rw [heq ‖z‖ 1 (norm_pos_iff.mpr hz) one_pos]
        _ = 0 := by rw [integral_mul_const, const_kernel_zero _ hn, zero_mul]
    exact (hp 1 one_pos).ne' ((hx 1 one_pos).trans hz)
  have hi (r : ℝ) (hr : 0 < r) :
      Integrable (fun z => riesz l (r • e) z * f ‖z‖) :=
    Integrable.of_integral_ne_zero ((hx r hr).symm.trans_ne (hp r hr).ne')
  intro a ha b hb hab
  rw [hx _ ha, hx _ hb]
  exact riesz_strict he hl hf hdrop hi ha hb hab

#print axioms radialRiesz
#print axioms riesz_radial
#print axioms riesz_antitone
#print axioms riesz_strict
#print axioms strict_of_positive_riesz

/-! ## Adapters to the physical and radial systems -/

open Secant

/-- A positive source gives positivity and both orders. Singularities at the
origin of the source and at the observation point are discarded separately. -/
theorem riesz_decreasing (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (hf : Decreasing f) {X : Profile} (hx : ∀ r, 0 < r → X r = radialRiesz e l f r)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * f ‖z‖)) :
    Decreasing X ∧ StrictAntiOn X (Ioi 0) := by
  have h : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hl.trans hn)
  have hp (r : ℝ) (hr : 0 < r) : 0 < X r := by
    rw [hx r hr, radialRiesz]
    have ha : ∀ᵐ z, 0 < riesz l (r • e) z * f ‖z‖ := by
      filter_upwards [volume.ae_ne (r • e), volume.ae_ne (0 : Space n)] with z hz hz₀
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)) _)
        (hf.1 _ (norm_pos_iff.mpr hz₀))
    rw [integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ a => a.le) (hi r hr)]
    have hsup : Function.support (fun z => riesz l (r • e) z * f ‖z‖) =ᵐ[volume] univ := by
      filter_upwards [ha] with z hz
      exact propext (iff_of_true hz.ne' (mem_univ z))
    rw [measure_congr hsup]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hd := strict_of_positive_riesz he hl hn hf.2 hp hx
  exact ⟨⟨hp,hd.antitoneOn⟩,hd⟩

/-- The actual weighted source of the second equation. -/
theorem source_decreasing {β m : ℝ} {X : Profile} (hβ : 0 ≤ β) (hm : 0 < m)
    (hx : Decreasing X) : Decreasing (source β m X) := by
  have hu := hx.phys hβ
  have hp : Decreasing (fun r => physical β X r ^ m) := by
    refine ⟨fun r hr => Real.rpow_pos_of_pos (hu.1 r hr) m, ?_⟩
    exact fun _ hr _ hs h => Real.rpow_le_rpow (hu.1 _ hs).le (hu.2 hr hs h) hm.le
  exact hp.phys hβ

theorem physical_potential_eq (E : Exponents n) (he : ‖e‖ = 1) (β γ m : ℝ)
    (Y : Profile) (x : Space n) :
    E.potential β γ (fun z => physical γ Y ‖z‖ ^ m) x =
    physical β (radialRiesz e ((n : ℝ) - E.α) (source γ m Y)) ‖x‖ := by
  unfold Exponents.potential physical
  rw [← riesz_radial he]
  simp only [source, physical, factor, mul_assoc]

/-- One decreasing input density suffices. The other density acquires its
order from the first potential. Neither output order is a hypothesis. -/
theorem system_decreasing (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m) {X Y : Profile} (hf : Decreasing f)
    (hx : ∀ r, 0 < r → X r = radialRiesz e l f r)
    (hy : ∀ r, 0 < r → Y r = radialRiesz e l (source β m X) r)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * f ‖z‖))
    (hj : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * source β m X ‖z‖)) :
    (Decreasing X ∧ StrictAntiOn X (Ioi 0)) ∧ (Decreasing Y ∧ StrictAntiOn Y (Ioi 0)) := by
  have h := riesz_decreasing he hl hn hf hx hi
  exact ⟨h, riesz_decreasing he hl hn (source_decreasing hβ hm h.1) hy hj⟩

/-- The conditional kernel on each open triangle. The diagonal value is immaterial. -/
def triangleKernel (q : SphericalMean) (mass : ℝ) (X Y : Profile) (x y : ℝ) : ℝ :=
  if x < y then mass * q.value x y / (X x * Y y)
  else mass * q.value y x / (Y y * X x)

/-- A concrete instance of the core geometry. The two strictly decreasing
fields, positivity fields and both triangular identities are proved here. -/
def trianglesOfRiesz (q : SphericalMean) {mass : ℝ} (hM : 0 < mass)
    (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n) {X Y g : Profile}
    (hf : Decreasing f) (hg : Decreasing g)
    (hx : ∀ r, 0 < r → X r = radialRiesz e l f r)
    (hy : ∀ r, 0 < r → Y r = radialRiesz e l g r)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * f ‖z‖))
    (hj : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * g ‖z‖)) :
    Triangles (triangleKernel q mass X Y) := by
  have u := riesz_decreasing he hl hn hf hx hi
  have v := riesz_decreasing he hl hn hg hy hj
  exact ⟨q,mass,X,Y,hM,u.1.1,v.1.1,u.2,v.2,fun _ _ _ h => ite_eq_left h,
    fun _ _ _ h => ite_eq_right h.not_gt⟩

/-- The remaining dilation, energy and endpoint data are separate fields of
the core. Only the source in the first equation is assumed decreasing. -/
def solutionOfRiesz {π : Parameters} {X Y : Profile}
    (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (hf : Decreasing (source π.γ π.Q Y))
    (hx : ∀ r, 0 < r → X r = radialRiesz e l (source π.γ π.Q Y) r)
    (hy : ∀ r, 0 < r → Y r = radialRiesz e l (source π.β π.P X) r)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * source π.γ π.Q Y ‖z‖))
    (hj : ∀ r : ℝ, 0 < r → Integrable (fun z => riesz l (r • e) z * source π.β π.P X ‖z‖))
    (ex : ∀ h, Equation π.T (source π.γ π.Q (dilate π.B h Y)) (dilate π.A h X))
    (ey : ∀ h, Equation π.T (source π.β π.P (dilate π.A h X)) (dilate π.B h Y))
    (ux : ∀ h, Energy π.T.μ π.β π.P (dilate π.A h X))
    (uy : ∀ h, Energy π.T.μ π.γ π.Q (dilate π.B h Y))
    (bt : Tendsto (cylinder π.A X) atBot (𝓝 0))
    (tp : Tendsto (cylinder π.A X) atTop (𝓝 0)) : Solution π := by
  have h := system_decreasing he hl hn π.beta (zero_lt_one.trans_le π.p) hf hx hy hi hj
  exact ⟨X,Y,h.1.1,h.2.1,ex,ey,ux,uy,bt,tp⟩

#print axioms riesz_decreasing
#print axioms source_decreasing
#print axioms physical_potential_eq
#print axioms system_decreasing
#print axioms triangleKernel
#print axioms trianglesOfRiesz
#print axioms solutionOfRiesz

/-! ## Double layer cake and the endpoint norm -/

/-- At every fixed height the superlevel is a ball or the full space,
modulo a null boundary sphere and the centre. -/
private theorem level_shape [Nonempty (Fin n)] {F : ℝ → ℝ≥0∞}
    (hF : AntitoneOn F (Ioi 0)) (t : ℝ≥0∞) :
    (∀ c : Space n, {z | t < F (dist z c)} =ᵐ[volume] univ) ∨
    ∃ R : ℝ, ∀ c : Space n, {z | t < F (dist z c)} =ᵐ[volume] ball c R := by
  by_cases h : ∀ r > 0, t < F r
  · left
    intro c
    filter_upwards [volume.ae_ne c] with z hz
    exact propext (iff_of_true (h _ (dist_pos.mpr hz)) (mem_univ z))
  push Not at h
  obtain ⟨u,hu,hut⟩ := h
  let A := {r | 0 < r ∧ t < F r}
  have hA : BddAbove A := by
    refine ⟨u, fun r hr => le_of_not_gt (fun huv => ?_)⟩
    exact hr.2.not_ge ((hF hu hr.1 huv.le).trans hut)
  refine Or.inr ⟨sSup A, fun c => ?_⟩
  filter_upwards [volume.ae_ne c, compl_mem_ae_iff.mpr
    (Measure.addHaar_sphere volume c (sSup A))] with z hz hs
  have hn : dist z c ≠ sSup A := hs
  have hp := dist_pos.mpr hz
  apply propext
  change t < F (dist z c) ↔ dist z c < sSup A
  constructor
  · exact fun h => lt_of_le_of_ne (le_csSup hA ⟨hp,h⟩) hn
  · intro hd
    by_cases hne : A.Nonempty
    · obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup hne hd
      exact hr.2.trans_le (hF hp hr.1 hr'.le)
    · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hd
      exact (hp.not_gt hd).elim

private theorem layer_lens [Nonempty (Fin n)] {F K : ℝ → ℝ≥0∞}
    (hF : AntitoneOn F (Ioi 0)) (hK : AntitoneOn K (Ioi 0))
    {x y : Space n} (hxy : ‖x‖ ≤ ‖y‖) (s t : ℝ≥0∞) :
    volume ({z | t < F (dist z (0 : Space n))} ∩ {z | s < K (dist z y)}) ≤
    volume ({z | t < F (dist z (0 : Space n))} ∩ {z | s < K (dist z x)}) := by
  rcases level_shape (n := n) hF t with h | ⟨R,h⟩ <;>
    rcases level_shape (n := n) hK s with g | ⟨S,g⟩
  all_goals
    rw [measure_congr (EventuallyEq.inter (h 0) (g y)),
        measure_congr (EventuallyEq.inter (h 0) (g x))]
  · rw [univ_inter, univ_inter, Measure.addHaar_ball_center volume y,
      Measure.addHaar_ball_center volume x]
  · exact volume_inter_ball_antitone (by simpa only [dist_zero_left] using hxy) _ _

/-- Double layer cake gives the full extended-valued inequality. No decay,
local boundedness, or integrability of either profile is needed. -/
theorem layer_convolution_antitone [Nonempty (Fin n)] {F K : ℝ → ℝ≥0∞}
    (hF : AntitoneOn F (Ioi 0)) (hK : AntitoneOn K (Ioi 0))
    (mF : Measurable F) (mK : Measurable K) {x y : Space n} (hxy : ‖x‖ ≤ ‖y‖) :
    (∫⁻ z, F ‖z‖ * K ‖y - z‖) ≤ ∫⁻ z, F ‖z‖ * K ‖x - z‖ := by
  have hm (x : Space n) : Measurable (fun z => K ‖x - z‖) :=
    mK.comp (measurable_const.sub measurable_id).norm
  have hf : Measurable (fun z : Space n => F ‖z‖) := mF.comp measurable_norm
  rw [HlsScout.lintegral_mul_eq_lintegral_lintegral_measure_inter volume hf.aemeasurable
        (hm y).aemeasurable,
      HlsScout.lintegral_mul_eq_lintegral_lintegral_measure_inter volume hf.aemeasurable
        (hm x).aemeasurable]
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro t
  simpa only [sub_zero, dist_comm _ y, dist_comm _ x, dist_eq_norm] using
    layer_lens hF hK hxy (ENNReal.ofReal s) (ENNReal.ofReal t)

/-- Application to the actual Schwarz rearrangement, with the value of the
singular power at distance zero taken in the extended nonnegative reals. -/
theorem riesz_symmDecr [Nonempty (Fin n)] (u : Space n → ℝ≥0∞) (hl : 0 ≤ l)
    {x y : Space n} (hxy : ‖x‖ ≤ ‖y‖) :
    (∫⁻ z, symmDecr volume u z * ‖y-z‖ₑ ^ (-l)) ≤
      ∫⁻ z, symmDecr volume u z * ‖x-z‖ₑ ^ (-l) := by
  let v := stdUnitVec (Fin.pos_iff_nonempty.mpr (by infer_instance : Nonempty (Fin n)))
  have hv : ‖v‖ = 1 := norm_stdUnitVec _
  let F := fun t : ℝ => symmDecr volume u (t • v)
  let K := fun t : ℝ => (ENNReal.ofReal t) ^ (-l)
  have hF : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    exact symmDecr_le_of_norm_le (by
      rw [axisNorm hv, axisNorm hv, abs_of_pos ha, abs_of_pos hb]; exact hab)
  have hK : AntitoneOn K (Ioi 0) := by
    intro a _ b _ hab
    unfold K
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) hl)
  have mF : Measurable F := (measurable_symmDecr volume u).comp
    (continuous_id.smul continuous_const).measurable
  have mK : Measurable K := ENNReal.measurable_ofReal.pow_const _
  have eF (z : Space n) : F ‖z‖ = symmDecr volume u z :=
    symmDecr_eq_of_norm_eq (by rw [axisNorm hv, abs_of_nonneg (norm_nonneg z)])
  simpa only [eF, K, ofReal_norm] using layer_convolution_antitone hF hK mF mK hxy

/-- The endpoint omitted from the bank's finite-exponent lemma. -/
theorem eLpNorm_top_symmDecr [Nonempty (Fin n)] (u : Space n → ℝ≥0∞) :
    eLpNorm (symmDecr volume u) ∞ volume = eLpNorm u ∞ volume := by
  simp only [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm, enorm_eq_self]
  have h (f g : Space n → ℝ≥0∞)
      (he : ∀ t, volume {x | t < f x} = volume {x | t < g x}) :
      essSup f volume ≤ essSup g volume := by
    refine essSup_le_of_ae_le _ ?_
    rw [EventuallyLE, ae_iff]
    simp only [not_le, he]
    simpa only [ae_iff, not_le] using ENNReal.ae_le_essSup (μ := volume) g
  exact le_antisymm (h _ _ (measure_lt_symmDecr volume u))
    (h _ _ fun t => (measure_lt_symmDecr volume u t).symm)

#print axioms layer_convolution_antitone
#print axioms riesz_symmDecr
#print axioms eLpNorm_top_symmDecr
#print axioms HlsScout.distribution
#print axioms PDE.Analysis.Rearrangement.symmDecr
#print axioms PDE.Analysis.Rearrangement.lt_symmDecr_iff
#print axioms PDE.Analysis.Rearrangement.symmDecr_le_of_norm_le
#print axioms PDE.Analysis.Rearrangement.measure_lt_symmDecr
#print axioms HlsScout.distribution_symmDecr
#print axioms HlsScout.symmDecr_layerCake
#print axioms PDE.Analysis.Rearrangement.eLpNorm_symmDecr
#print axioms HlsScout.lintegral_mul_le_lintegral_symmDecr_mul
#print axioms MeasureTheory.lintegral_indicator_riesz_1d
#print axioms MeasureTheory.lintegral_riesz_1d
#print axioms PDE.Analysis.Rearrangement.exists_radial_antitone_pair

/-! ## Common polarization for two inputs and three radial factors

Use real bounded factors first. For the singular kernel we will apply this
to monotone caps in the extended reals, including on the diagonal.
-/

section Polarization

variable {A B k : ℝ → ℝ} {u v : Space n → ℝ}

private def weight (A B k : ℝ → ℝ) (p : Space n × Space n) : ℝ :=
  k (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖

private def pairTerm (A B k : ℝ → ℝ) (u v : Space n → ℝ) (p : Space n × Space n) : ℝ :=
  weight A B k p * u p.1 * v p.2

private theorem near_sum (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v)
    {a x y : Space n} (hx : ‖x‖ ≤ ‖mirror a x‖) (hy : ‖y‖ ≤ ‖mirror a y‖) :
    let T := pairTerm A B k u v
    let T' := pairTerm A B k (polarize a u) (polarize a v)
    T (mirror a x,mirror a y) + T (mirror a x,y) + (T (x,mirror a y) + T (x,y)) ≤
    T' (mirror a x,mirror a y) + T' (mirror a x,y) + (T' (x,mirror a y) + T' (x,y)) := by
  have h := Stability.polarization (k₀ _) (hk (dist_le_dist_mirror
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))))
    (a₀ _) (hA hx) (b₀ _) (hB hy) (u₀ (mirror a x)) (u₀ x) (v₀ (mirror a y)) (v₀ y)
  rw [Stability.gain, sub_nonneg] at h
  simp only [pairTerm, weight, (mirror a).dist_eq, dist_mirror_left,
    polarize_of_le hx, polarize_of_le hy, polarize_mirror_of_le hx, polarize_mirror_of_le hy]
  rw [min_comm (u (mirror a x)), max_comm (u (mirror a x)),
      min_comm (v (mirror a y)), max_comm (v (mirror a y))] at h
  unfold Stability.four at h
  linarith only [h]

private def orbitSum (a : Space n) (T : Space n × Space n → ℝ) (x y : Space n) : ℝ :=
  T (mirror a x,mirror a y) + T (mirror a x,y) + (T (x,mirror a y) + T (x,y))

private theorem all_sum (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v)
    (a x y : Space n) :
    orbitSum a (pairTerm A B k u v) x y ≤
    orbitSum a (pairTerm A B k (polarize a u) (polarize a v)) x y := by
  have flip₁ (T : Space n × Space n → ℝ) (x y : Space n) :
      orbitSum a T (mirror a x) y = orbitSum a T x y := by
    simp only [orbitSum, mirror_mirror]
    ac_rfl
  have flip₂ (T : Space n × Space n → ℝ) (x y : Space n) :
      orbitSum a T x (mirror a y) = orbitSum a T x y := by
    simp only [orbitSum, mirror_mirror]
    ac_rfl
  have near (x y : Space n) (hx : ‖x‖ ≤ ‖mirror a x‖) (hy : ‖y‖ ≤ ‖mirror a y‖) :
      orbitSum a (pairTerm A B k u v) x y ≤
      orbitSum a (pairTerm A B k (polarize a u) (polarize a v)) x y :=
    near_sum hA hB hk a₀ b₀ k₀ u₀ v₀ hx hy
  rcases le_total ‖x‖ ‖mirror a x‖ with hx|hx <;>
    rcases le_total ‖y‖ ‖mirror a y‖ with hy|hy
  · exact near _ _ hx hy
  · simpa only [flip₂] using near x (mirror a y) hx (by rwa [mirror_mirror])
  · simpa only [flip₁] using near (mirror a x) y (by rwa [mirror_mirror]) hy
  · simpa only [flip₁,flip₂] using near (mirror a x) (mirror a y)
      (by rwa [mirror_mirror]) (by rwa [mirror_mirror])

/-- Weighted interaction on the product, including the two exterior weights. -/
def interaction (A B k : ℝ → ℝ) (u v : Space n → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (k (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖ * u p.1 * v p.2)
    ∂((volume : Measure (Space n)).prod volume)

/-- Integrated four-point inequality for simultaneous polarization. -/
theorem polarization_le (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k)
    (hu : Measurable u) (hv : Measurable v) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) (a : Space n) :
    interaction A B k u v ≤ interaction A B k (polarize a u) (polarize a v) := by
  have m {u v : Space n → ℝ} (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun p => ENNReal.ofReal (pairTerm A B k u v p)) :=
    (((((hk.measurable.comp (measurable_fst.dist measurable_snd)).mul
      (hA.measurable.comp measurable_fst.norm)).mul (hB.measurable.comp measurable_snd.norm)).mul
      (hu.comp measurable_fst)).mul (hv.comp measurable_snd)).ennreal_ofReal
  refine lintegral_le_of_sum_comp_le
    (T := fun b : Bool × Bool => Prod.map (mirrorPow a b.1) (mirrorPow a b.2))
    (fun b => (measurePreserving_mirrorPow a b.1).prod (measurePreserving_mirrorPow a b.2))
    (m hu hv) (m (hu.polarize a) (hv.polarize a)) ?_
  rintro ⟨x,y⟩
  have eq {f g : Space n → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
      (∑ b : Bool × Bool, ENNReal.ofReal (pairTerm A B k f g
        (Prod.map (mirrorPow a b.1) (mirrorPow a b.2) (x,y)))) =
      ENNReal.ofReal (orbitSum a (pairTerm A B k f g) x y) := by
    have nn (p : Space n × Space n) : 0 ≤ pairTerm A B k f g p :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (k₀ _) (a₀ _)) (b₀ _)) (hf _)) (hg _)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, orbitSum, Prod.map_apply,
      mirrorPow_true, mirrorPow_false, ENNReal.ofReal_add (add_nonneg (nn _) (nn _))
        (add_nonneg (nn _) (nn _)), ENNReal.ofReal_add (nn _) (nn _)]
  have hp {f : Space n → ℝ} (hf : 0 ≤ f) : 0 ≤ polarize a f :=
    fun x => polarize_mem (s := Ici (0:ℝ)) hf a x
  exact (eq u₀ v₀).trans_le ((ENNReal.ofReal_le_ofReal
    (all_sum hA hB hk a₀ b₀ k₀ u₀ v₀ a x y)).trans_eq (eq (hp u₀) (hp v₀)).symm)

#print axioms HlsLean.Stability.polarization
#print axioms interaction
#print axioms polarization_le


/-! ### Simultaneous polarization of closed superlevel sets -/

private def upper {α : Type*} (f : α → ℝ) (t : ℝ) : Set α := {x | t ≤ f x}

private theorem upper_polarize (hu : Measurable u) (a : Space n) (t : ℝ) :
    volume (upper (polarize a u) t) = volume (upper u t) := by
  let ψ := (Ici t).indicator (1 : ℝ → ℝ≥0∞)
  have eq {f : Space n → ℝ} (hf : Measurable f) :
      (∫⁻ x, ψ (f x)) = volume (upper f t) := by
    rw [← lintegral_indicator_one (show MeasurableSet (upper f t) from
      measurableSet_le measurable_const hf)]
    exact lintegral_congr fun x => by
      by_cases hx : t ≤ f x <;> simp [ψ, upper, Set.indicator, hx]
  rw [← eq (hu.polarize a), ← eq hu]
  exact lintegral_comp_polarize a hu (measurable_one.indicator measurableSet_Ici)

private theorem upper_commute (a : Space n) (u : Space n → ℝ) (t : ℝ) :
    (upper (polarize a u) t).indicator (1 : Space n → ℝ) =
    polarize a ((upper u t).indicator (1 : Space n → ℝ)) := by
  funext x
  by_cases hx : ‖x‖ ≤ ‖mirror a x‖ <;> by_cases h : t ≤ u x <;>
    by_cases h' : t ≤ u (mirror a x) <;>
      simp [upper, indicator, polarize, hx, le_max_iff, h, h']

private abbrev pairVol (n : ℕ) := (volume : Measure (Space n)).prod (volume : Measure (Space n))

/-- Product volume weighted by a distance kernel and two exterior profiles. -/
def weightedMeasure (n : ℕ) (A B k : ℝ → ℝ) :=
  ((volume : Measure (Space n)).prod (volume : Measure (Space n))).withDensity fun p =>
    ENNReal.ofReal (k (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖)

private theorem weight_finite (n : ℕ) (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k) :
    IsFiniteMeasureOnCompacts (weightedMeasure n A B k) := by
  let C := ENNReal.ofReal (k 0 * A 0 * B 0)
  have : IsFiniteMeasureOnCompacts (C • pairVol n) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have h : weightedMeasure n A B k ≤ C • pairVol n := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards with p
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (mul_le_mul (hk dist_nonneg) (hA (norm_nonneg _)) (a₀ _) (k₀ _))
      (hB (norm_nonneg _)) (b₀ _) (mul_nonneg (k₀ _) (a₀ _))
  exact ⟨fun _ hs => (h _).trans_lt hs.measure_lt_top⟩

private theorem interaction_sets {U V : Set (Space n)} (hU : MeasurableSet U)
    (hV : MeasurableSet V) :
    weightedMeasure n A B k (U ×ˢ V) =
      interaction A B k (U.indicator 1) (V.indicator 1) := by
  rw [weightedMeasure, withDensity_apply _ (hU.prod hV), ← lintegral_indicator (hU.prod hV)]
  apply lintegral_congr
  intro p
  by_cases h : p.1 ∈ U <;> by_cases g : p.2 ∈ V <;>
    simp [indicator, h, g]

private theorem polarize_upper_pair (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k)
    (hu : Measurable u) (hv : Measurable v) (a : Space n) :
    weightedMeasure n A B k (upper u 1 ×ˢ upper v 1) ≤
      weightedMeasure n A B k (upper (polarize a u) 1 ×ˢ upper (polarize a v) 1) := by
  have m {w : Space n → ℝ} (hw : Measurable w) : MeasurableSet (upper w 1) :=
    measurableSet_le measurable_const hw
  rw [interaction_sets (m hu) (m hv), interaction_sets (m (hu.polarize a)) (m (hv.polarize a)),
    upper_commute, upper_commute]
  exact polarization_le hA hB hk a₀ b₀ k₀ (measurable_one.indicator (m hu))
    (measurable_one.indicator (m hv)) (indicator_nonneg fun _ _ => zero_le_one)
    (indicator_nonneg fun _ _ => zero_le_one) a

private theorem recover_upper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : Measurable w) (hf : μ (upper w (1/2)) ≠ ∞)
    {c : ℝ≥0∞} (h : ∀ t : ℝ, 0 < t → t < 1 → c ≤ μ (upper w t)) :
    c ≤ μ (upper w 1) := by
  let t (j : ℕ) : ℝ := 1 - 1 / ((j:ℝ) + 2)
  have hm : Monotone t := by
    intro i j hij
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ) + 2)
      (add_le_add_left (Nat.cast_le.mpr hij) 2)) 1
  have ha : Antitone (fun j => upper w (t j)) :=
    fun _ _ hij _ hx => (hm hij).trans hx
  have he : upper w 1 = ⋂ j, upper w (t j) := by
    ext x
    simp only [upper, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hx j => (sub_le_self _ (by positivity : 0 ≤ 1 / ((j:ℝ)+2))).trans hx
    · intro hx
      by_contra! hlt
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hle := one_div_le_one_div_of_le (by positivity : 0 < (j:ℝ)+1)
        (by linarith : (j:ℝ)+1 ≤ (j:ℝ)+2)
      have hx' := hx j
      unfold t at hx'
      linarith
  have h0 : t 0 = 1/2 := by norm_num [t]
  rw [he, ha.measure_iInter (fun j => (show MeasurableSet (upper w (t j)) from
    measurableSet_le measurable_const hw).nullMeasurableSet) ⟨0,by simpa only [h0] using hf⟩]
  exact le_iInf fun j => h _ ((show 0 < t 0 by rw [h0]; norm_num).trans_le
    (hm (Nat.zero_le j))) (sub_lt_self _ (by positivity : 0 < 1 / ((j:ℝ)+2)))

private theorem upper_finite {R : ℝ} (hu : u ∈ lipClass 1 R 1) :
    IsCompact (upper u (1/2)) := by
  refine (isCompact_closedBall (0 : Space n) R).of_isClosed_subset
    (isClosed_le continuous_const hu.1.continuous) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  change 1 / 2 ≤ u x at hx
  rw [hu.2.2 x h] at hx
  norm_num at hx

private theorem compact_profile {U : Set (Space n)} (hU : IsCompact U) (hne : U.Nonempty) :
    ∃ R : ℝ, ∃ u : Space n → ℝ, u ∈ lipClass 1 R 1 ∧ upper u 1 = U := by
  obtain ⟨R,hR⟩ := hU.isBounded.subset_closedBall 0
  refine ⟨R+1, fun x => max (1 - infDist x U) 0, ⟨?_,?_,?_⟩,?_⟩
  · apply LipschitzWith.of_le_add
    intro x y
    apply max_le
    · have h := infDist_le_infDist_add_dist (x := y) (y := x) (s := U)
      rw [dist_comm] at h
      linarith [le_max_left (1 - infDist y U) (0 : ℝ)]
    · exact add_nonneg (le_max_right _ _) dist_nonneg
  · exact fun _ => ⟨le_max_right _ _, max_le (sub_le_self _ infDist_nonneg) zero_le_one⟩
  · intro x hx
    apply max_eq_right
    apply sub_nonpos.mpr
    rw [le_infDist hne]
    intro y hy
    have hy' := hR hy
    rw [mem_closedBall, dist_zero_right] at hy'
    have ht := dist_triangle x y 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  · ext x
    rw [hU.isClosed.mem_iff_infDist_zero hne]
    change 1 ≤ max (1 - infDist x U) 0 ↔ _
    rw [le_max_iff]
    constructor
    · rintro (h|h) <;> linarith [show 0 ≤ infDist x U from infDist_nonneg]
    · intro h; simp [h]


/-- Compactness is used only for two bounded Lipschitz orbits. At a limit
point uniform approximation controls upper sets from one side. Continuity of
measure from above is enough, even for a plateau at the top value. -/
private theorem radial_upper_pair {μ : Measure (Space n × Space n)}
    [IsFiniteMeasureOnCompacts μ]
    (hpol : ∀ (u v : Space n → ℝ), Measurable u → Measurable v → ∀ a,
      μ (upper u 1 ×ˢ upper v 1) ≤ μ (upper (polarize a u) 1 ×ˢ upper (polarize a v) 1))
    {R S : ℝ} (hu : u ∈ lipClass 1 R 1) (hv : v ∈ lipClass 1 S 1) :
    ∃ U V : Set (Space n), volume U ≤ volume (upper u 1) ∧ volume V ≤ volume (upper v 1) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → y ∈ U → x ∈ U) ∧ (∀ x y, ‖x‖ ≤ ‖y‖ → y ∈ V → x ∈ V) ∧
      μ (upper u 1 ×ˢ upper v 1) ≤ μ (U ×ˢ V) := by
  let K : Set ((Space n → ℝ) × (Space n → ℝ)) := {p |
    p.1 ∈ lipClass 1 R 1 ∧ p.2 ∈ lipClass 1 S 1 ∧
    (∀ t, volume (upper p.1 t) = volume (upper u t)) ∧
    (∀ t, volume (upper p.2 t) = volume (upper v t)) ∧
    μ (upper u 1 ×ˢ upper v 1) ≤ μ (upper p.1 1 ×ˢ upper p.2 1)}
  have hsub : K ⊆ (lipClass 1 R 1 ×ˢ lipClass 1 S 1) :=
    fun _ h => ⟨h.1,h.2.1⟩
  have hc : IsCompact (closure K) :=
    ((isCompact_lipClass _ _ _).prod (isCompact_lipClass _ _ _)).closure_of_subset hsub
  have hs := closure_minimal hsub ((isClosed_lipClass _ _ _).prod (isClosed_lipClass _ _ _))
  have hn : (closure K).Nonempty :=
    ⟨(u,v),subset_closure (show (u,v) ∈ K from ⟨hu,hv,fun _ => rfl,fun _ => rfl,le_rfl⟩)⟩
  have hstable (p) (hp : p ∈ closure K) (a : Space n) :
      (polarize a p.1, polarize a p.2) ∈ closure K := by
    let T := fun p : (Space n → ℝ) × (Space n → ℝ) => (polarize a p.1, polarize a p.2)
    have hT : Continuous T := ((continuous_polarize a).comp continuous_fst).prodMk
      ((continuous_polarize a).comp continuous_snd)
    have hK : T '' K ⊆ K := by
      rintro _ ⟨z,⟨hx,hy,h₁,h₂,h₃⟩,rfl⟩
      have mx := hx.1.continuous.measurable
      have my := hy.1.continuous.measurable
      exact ⟨polarize_mem_lipClass _ hx,polarize_mem_lipClass _ hy,
        fun t => (upper_polarize mx a t).trans (h₁ t),
        fun t => (upper_polarize my a t).trans (h₂ t),h₃.trans (hpol _ _ mx my a)⟩
    exact closure_mono hK (image_closure_subset_closure_image hT ⟨p,hp,rfl⟩)
  obtain ⟨z,hz,hx,hy⟩ := exists_radial_antitone_pair hc hn
    (fun _ h => (hs h).1) (fun _ h => (hs h).2) hstable
  obtain ⟨h₁,h₂⟩ := hs hz
  have approx (t : ℝ) (ht : t < 1) : ∃ w ∈ K,
      upper z.1 1 ⊆ upper w.1 t ∧ upper z.2 1 ⊆ upper w.2 t ∧
      upper w.1 1 ⊆ upper z.1 t ∧ upper w.2 1 ⊆ upper z.2 t := by
    obtain ⟨P,hP,hp⟩ := exists_nhds_forall_abs_sub_le h₁ (sub_pos.mpr ht)
    obtain ⟨Q,hQ,hq⟩ := exists_nhds_forall_abs_sub_le h₂ (sub_pos.mpr ht)
    obtain ⟨w,⟨hw₁,hw₂⟩,hw⟩ := mem_closure_iff_nhds.mp hz (P ×ˢ Q) (prod_mem_nhds hP hQ)
    have h₃ := hp w.1 hw₁ hw.1
    have h₄ := hq w.2 hw₂ hw.2.1
    refine ⟨w,hw,?_,?_,?_,?_⟩
    all_goals
      intro x h
      simp only [upper,mem_ofPred_eq] at h ⊢
      linarith [(abs_le.mp (h₃ x)).1, (abs_le.mp (h₃ x)).2, (abs_le.mp (h₄ x)).1,
        (abs_le.mp (h₄ x)).2]
  refine ⟨upper z.1 1,upper z.2 1,?_,?_,fun x y h a => le_trans a (hx x y h),
    fun x y h a => le_trans a (hy x y h),?_⟩
  · apply recover_upper hu.1.continuous.measurable (upper_finite hu).measure_ne_top
    intro t _ ht
    obtain ⟨w,hw,hw₁,_⟩ := approx t ht
    exact (measure_mono hw₁).trans_eq (hw.2.2.1 t)
  · apply recover_upper hv.1.continuous.measurable (upper_finite hv).measure_ne_top
    intro t _ ht
    obtain ⟨w,hw,_,hw₂,_⟩ := approx t ht
    exact (measure_mono hw₂).trans_eq (hw.2.2.2.1 t)
  · let F := fun p : Space n × Space n => min (z.1 p.1) (z.2 p.2)
    have hm : Measurable F := (h₁.1.continuous.measurable.comp measurable_fst).min
      (h₂.1.continuous.measurable.comp measurable_snd)
    have eq (t : ℝ) : upper F t = upper z.1 t ×ˢ upper z.2 t := by
      ext p
      simp only [upper, F, mem_ofPred_eq, mem_prod, le_min_iff]
    rw [← eq]
    refine recover_upper hm (by rw [eq]; exact
      ((upper_finite h₁).prod (upper_finite h₂)).measure_ne_top) ?_
    intro t _ ht
    obtain ⟨w,hw,_,_,hp,hq⟩ := approx t ht
    rw [eq]
    exact hw.2.2.2.2.trans (measure_mono (prod_mono hp hq))


variable [Nonempty (Fin n)]

/-- Domination by an open mass ball. Only its boundary can be missed. -/
private theorem radial_subset {U : Set (Space n)}
    (hU : ∀ x y, ‖x‖ ≤ ‖y‖ → y ∈ U → x ∈ U) {m : ℝ≥0∞} (hm : volume U ≤ m) :
    U ≤ᵐ[volume] {x | volume (ball (0 : Space n) ‖x‖) < m} := by
  have h₀ : ∀ᵐ x : Space n, volume (ball (0 : Space n) ‖x‖) ≠ m := by
    by_cases h : ∃ y : Space n, volume (ball (0 : Space n) ‖y‖) = m
    · obtain ⟨y,rfl⟩ := h
      filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume
        (0 : Space n) ‖y‖)] with x hx
      have hlt (a b : Space n) (hab : ‖a‖ < ‖b‖) :
          volume (ball (0 : Space n) ‖a‖) < volume (ball (0 : Space n) ‖b‖) := by
        rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne,
          Measure.addHaar_ball volume _ (norm_nonneg a),
          Measure.addHaar_ball volume _ (norm_nonneg b), ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        exact mul_lt_mul_of_pos_right
          ((pow_lt_pow_iff_left₀ (norm_nonneg a) (norm_nonneg b)
            (Module.finrank_pos (R := ℝ) (M := Space n)).ne').mpr hab)
          (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
      have hne : ‖x‖ ≠ ‖y‖ := by simpa only [mem_compl_iff, mem_sphere, dist_zero_right] using hx
      exact hne.lt_or_gt.elim (fun h => (hlt _ _ h).ne) (fun h => (hlt _ _ h).ne')
    · exact ae_of_all _ (not_exists.mp h)
  filter_upwards [h₀] with x hx
  intro h
  exact lt_of_le_of_ne ((measure_mono (show ball 0 ‖x‖ ⊆ U from
    fun z hz => hU z x (mem_ball_zero_iff.mp hz).le h)).trans hm) hx

/-- Set-level rearrangement for bounded weights. The right hand side uses
the same open mass balls as the strict quantile in Scout2. -/
theorem set_rearrangement (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k) {U V : Set (Space n)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    weightedMeasure n A B k (U ×ˢ V) ≤ weightedMeasure n A B k
      ({x | volume (ball (0 : Space n) ‖x‖) < volume U} ×ˢ
       {y | volume (ball (0 : Space n) ‖y‖) < volume V}) := by
  let μ := weightedMeasure n A B k
  have : IsFiniteMeasureOnCompacts μ := weight_finite n hA hB hk a₀ b₀ k₀
  have hp : ∀ (u v : Space n → ℝ), Measurable u → Measurable v → ∀ a,
      μ (upper u 1 ×ˢ upper v 1) ≤ μ (upper (polarize a u) 1 ×ˢ upper (polarize a v) 1) :=
    fun _ _ hu hv => polarize_upper_pair hA hB hk a₀ b₀ k₀ hu hv
  by_contra! h
  obtain ⟨C,hsub,hC,h₁⟩ := (hU.prod hV).exists_lt_isCompact (μ := μ) h
  have hne : C.Nonempty := by
    by_contra! h'
    rw [h',measure_empty] at h₁
    exact not_lt_of_ge bot_le h₁
  obtain ⟨R,u,hu,eq₁⟩ := compact_profile (hC.image continuous_fst) (hne.image _)
  obtain ⟨S,v,hv,eq₂⟩ := compact_profile (hC.image continuous_snd) (hne.image _)
  obtain ⟨L,M,hL,hM,dL,dM,h₂⟩ := radial_upper_pair hp hu hv
  rw [eq₁] at hL h₂
  rw [eq₂] at hM h₂
  have hu' : Prod.fst '' C ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hsub hp).1
  have hv' : Prod.snd '' C ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hsub hp).2
  have h₃ : μ C ≤ μ (L ×ˢ M) :=
    (measure_mono (show C ⊆ (Prod.fst '' C) ×ˢ (Prod.snd '' C) from
      fun p hp => ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩)).trans h₂
  apply (h₁.trans_le h₃).not_ge
  apply measure_mono_ae
  have hμ : μ ≪ pairVol n := withDensity_absolutelyContinuous _ _
  apply hμ.ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (radial_subset dL
    (hL.trans (measure_mono hu'))), Measure.quasiMeasurePreserving_snd.ae
    (radial_subset dM (hM.trans (measure_mono hv')))] with p h₄ h₅
  exact fun hp => ⟨h₄ hp.1,h₅ hp.2⟩

private theorem layer_pair (hA : Antitone A) (hB : Antitone B) (hk : Antitone k)
    (a₀ : 0 ≤ A) (b₀ : 0 ≤ B) (k₀ : 0 ≤ k) {F G : Space n → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ p, F p.1 * G p.2 ∂weightedMeasure n A B k) ≤
      ∫⁻ p, symmDecr volume F p.1 * symmDecr volume G p.2 ∂weightedMeasure n A B k := by
  let μ := weightedMeasure n A B k
  rw [HlsScout.lintegral_mul_eq_lintegral_lintegral_measure_inter (weightedMeasure n A B k)
        (f := fun p => F p.1) (g := fun p => G p.2)
        (hF.comp measurable_fst).aemeasurable (hG.comp measurable_snd).aemeasurable,
      HlsScout.lintegral_mul_eq_lintegral_lintegral_measure_inter (weightedMeasure n A B k)
        (f := fun p => symmDecr volume F p.1) (g := fun p => symmDecr volume G p.2)
        ((measurable_symmDecr volume F).comp measurable_fst).aemeasurable
        ((measurable_symmDecr volume G).comp measurable_snd).aemeasurable]
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro t
  change μ ({x | ENNReal.ofReal t < F x} ×ˢ {y | ENNReal.ofReal s < G y}) ≤
    μ ({x | ENNReal.ofReal t < symmDecr volume F x} ×ˢ
       {y | ENNReal.ofReal s < symmDecr volume G y})
  rw [setOf_lt_symmDecr, setOf_lt_symmDecr]
  exact set_rearrangement hA hB hk a₀ b₀ k₀ (measurableSet_lt measurable_const hF)
    (measurableSet_lt measurable_const hG)

#print axioms weightedMeasure
#print axioms set_rearrangement


end Polarization

/-! ## Extended kernels and the two-function rearrangement theorem -/

section Extended

variable {A B K : ℝ → ℝ≥0∞} {F G : Space n → ℝ≥0∞}

/-- The extended, nonnegative weighted interaction on the product space. -/
def integralPair (A B K : ℝ → ℝ≥0∞) (F G : Space n → ℝ≥0∞) :=
  ∫⁻ p, K (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖ * (F p.1 * G p.2)
    ∂((volume : Measure (Space n)).prod volume)

private def cap (i : ℕ) (A : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := A t ⊓ (i : ℝ≥0∞)

private theorem cap_le (A : ℝ → ℝ≥0∞) (t : ℝ) (i : ℕ) : cap i A t ≤ A t :=
  inf_le_left

private theorem cap_top (A : ℝ → ℝ≥0∞) (t : ℝ) (i : ℕ) : cap i A t ≠ ∞ :=
  ((inf_le_right : A t ⊓ (i : ℝ≥0∞) ≤ i).trans_lt (ENNReal.natCast_lt_top _)).ne

private theorem cap_mono (A : ℝ → ℝ≥0∞) (t : ℝ) : Monotone fun i => cap i A t :=
  fun _ _ hij => inf_le_inf_left _ (Nat.cast_le.mpr hij)

private theorem cap_anti (hA : Antitone A) (i : ℕ) : Antitone (cap i A) :=
  fun _ _ h => inf_le_inf_right _ (hA h)

private theorem cap_sup (A : ℝ → ℝ≥0∞) (t : ℝ) : (⨆ i, cap i A t) = A t := by
  unfold cap
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

private theorem capped_pair (hA : Antitone A) (hB : Antitone B) (hK : Antitone K)
    (hF : Measurable F) (hG : Measurable G) :
    integralPair A B K F G =
      ⨆ i, integralPair (cap i A) (cap i B) (cap i K) F G := by
  let W (i : ℕ) (p : Space n × Space n) := cap i K (dist p.1 p.2) * cap i A ‖p.1‖ *
    cap i B ‖p.2‖ * (F p.1 * G p.2)
  have hm (i : ℕ) : Measurable (W i) :=
    ((((cap_anti hK i).measurable.comp (measurable_fst.dist measurable_snd)).mul
      ((cap_anti hA i).measurable.comp measurable_fst.norm)).mul
      ((cap_anti hB i).measurable.comp measurable_snd.norm)).mul
      ((hF.comp measurable_fst).mul (hG.comp measurable_snd))
  have hd : Monotone W := by
    intro i j h p
    unfold W
    gcongr <;> exact cap_mono _ _ h
  change _ = ⨆ i, ∫⁻ p, W i p ∂pairVol n
  rw [← lintegral_iSup hm hd]
  refine lintegral_congr fun p => ?_
  apply le_antisymm
  · rw [← cap_sup K (dist p.1 p.2), ← cap_sup A ‖p.1‖, ← cap_sup B ‖p.2‖]
    simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine iSup_le fun i => iSup_le fun j => iSup_le fun k => ?_
    refine le_iSup_of_le (max (max i j) k) ?_
    unfold W
    gcongr <;> apply cap_mono <;> omega
  · refine iSup_le fun i => ?_
    unfold W
    gcongr <;> apply cap_le

private def bounded (i : ℕ) (A : ℝ → ℝ≥0∞) (r : ℝ) := (cap i A r).toReal

private theorem cap_identity (hA : Antitone A) (hB : Antitone B) (hK : Antitone K)
    (hF : Measurable F) (hG : Measurable G) (i : ℕ) :
    integralPair (cap i A) (cap i B) (cap i K) F G =
      ∫⁻ p, F p.1 * G p.2 ∂weightedMeasure n (bounded i A) (bounded i B) (bounded i K) := by
  have m {A : ℝ → ℝ≥0∞} (h : Antitone A) : Measurable (bounded i A) :=
    (cap_anti h i).measurable.ennreal_toReal
  have mw : Measurable (fun p : Space n × Space n => ENNReal.ofReal
      (bounded i K (dist p.1 p.2) * bounded i A ‖p.1‖ * bounded i B ‖p.2‖)) :=
    ((((m hK).comp (measurable_fst.dist measurable_snd)).mul
      ((m hA).comp measurable_fst.norm)).mul ((m hB).comp measurable_snd.norm)).ennreal_ofReal
  have mg : Measurable (fun p : Space n × Space n => F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul _ mw mg]
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply, bounded, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (cap_top _ _ _)]

private theorem integralPair_congr {u v : Space n → ℝ≥0∞}
    (hu : F =ᵐ[volume] u) (hv : G =ᵐ[volume] v) :
    integralPair A B K F G = integralPair A B K u v := by
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hp hq
  rw [hp,hq]

/-- Weighted Riesz rearrangement in any positive dimension. Both exterior
weights and the fixed interaction kernel may be unbounded. No finite integral
hypotheses and no topological regularity of the inputs are required. -/
theorem lintegral_rearrangement [Nonempty (Fin n)] (hA : Antitone A)
    (hB : Antitone B) (hK : Antitone K) (hF : AEMeasurable F volume) (hG : AEMeasurable G volume) :
    integralPair A B K F G ≤ integralPair A B K (symmDecr volume F) (symmDecr volume G) := by
  have hu := hF.measurable_mk
  have hv := hG.measurable_mk
  rw [integralPair_congr hF.ae_eq_mk hG.ae_eq_mk, symmDecr_congr_ae volume hF.ae_eq_mk,
    symmDecr_congr_ae volume hG.ae_eq_mk, capped_pair hA hB hK hu hv,
    capped_pair hA hB hK (measurable_symmDecr volume _) (measurable_symmDecr volume _)]
  refine iSup_mono fun i => ?_
  have anti {C : ℝ → ℝ≥0∞} (h : Antitone C) : Antitone (bounded i C) :=
    fun _ _ hst => ENNReal.toReal_mono (cap_top _ _ _) (cap_anti h i hst)
  have hp (C : ℝ → ℝ≥0∞) : 0 ≤ bounded i C := fun _ => ENNReal.toReal_nonneg
  rw [cap_identity hA hB hK hu hv i,
    cap_identity hA hB hK (measurable_symmDecr volume _) (measurable_symmDecr volume _) i]
  exact layer_pair (anti hA) (anti hB) (anti hK) (hp _) (hp _) (hp _) hu hv

private theorem pair_iterated (hA : Antitone A) (hB : Antitone B) (hK : Antitone K)
    (hF : AEMeasurable F volume) (hG : AEMeasurable G volume) :
    integralPair A B K F G =
      ∫⁻ x, ∫⁻ y, K (dist x y) * A ‖x‖ * B ‖y‖ * (F x * G y) := by
  have h : Measurable (fun p : Space n × Space n => K (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖) :=
    ((hK.measurable.comp (measurable_fst.dist measurable_snd)).mul
      (hA.measurable.comp measurable_fst.norm)).mul (hB.measurable.comp measurable_snd.norm)
  apply lintegral_prod
  exact h.aemeasurable.mul ((hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

private theorem negativePower {l : ℝ} (hl : 0 ≤ l) :
    Antitone fun t : ℝ => (ENNReal.ofReal t) ^ (-l) := by
  intro a b h
  dsimp only
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hl)

/-- The doubly weighted HLS integrand, with singular factors interpreted in
the extended reals. The diagonal and the axes do not require exclusions. -/
theorem steinWeiss_rearrangement [Nonempty (Fin n)] {β γ : ℝ}
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (hl : 0 ≤ l)
    (hF : AEMeasurable F volume) (hG : AEMeasurable G volume) :
    (∫⁻ x, ∫⁻ y, ‖x-y‖ₑ ^ (-l) * ‖x‖ₑ ^ (-β) * ‖y‖ₑ ^ (-γ) * (F x * G y)) ≤
      ∫⁻ x, ∫⁻ y, ‖x-y‖ₑ ^ (-l) * ‖x‖ₑ ^ (-β) * ‖y‖ₑ ^ (-γ) *
        (symmDecr volume F x * symmDecr volume G y) := by
  have a := negativePower hb
  have b := negativePower hg
  have k := negativePower hl
  have h := lintegral_rearrangement a b k hF hG
  rw [pair_iterated a b k hF hG, pair_iterated a b k
    (measurable_symmDecr volume _).aemeasurable (measurable_symmDecr volume _).aemeasurable] at h
  simpa only [dist_eq_norm, ofReal_norm] using h

/-- Fixed Riesz kernel in all dimensions, with both named rearrangements. -/
theorem riesz_rearrangement [Nonempty (Fin n)] (hl : 0 ≤ l)
    (hF : AEMeasurable F volume) (hG : AEMeasurable G volume) :
    (∫⁻ x, ∫⁻ y, F x * G y * ‖x-y‖ₑ ^ (-l)) ≤
      ∫⁻ x, ∫⁻ y, symmDecr volume F x * symmDecr volume G y * ‖x-y‖ₑ ^ (-l) := by
  simpa only [neg_zero, ENNReal.rpow_zero, mul_one, one_mul, mul_comm (_ ^ (-l) : ℝ≥0∞)] using
    steinWeiss_rearrangement le_rfl le_rfl hl hF hG

#print axioms integralPair
#print axioms lintegral_rearrangement
#print axioms steinWeiss_rearrangement
#print axioms riesz_rearrangement

end Extended


/-! ## A simultaneous Steiner step

In coordinates along a line, rearrange all three one-dimensional sections
over the same base pair. The base measure need only be s-finite.
-/

section Steiner

variable {E : Type*} [MeasurableSpace E] {F G H : E × ℝ → ℝ≥0∞}

/-- Steiner symmetrisation in the last coordinate. -/
def steiner (F : E × ℝ → ℝ≥0∞) (p : E × ℝ) : ℝ≥0∞ :=
  symmDecr volume (fun t => F (p.1,t)) p.2

theorem measurable_steiner (hF : Measurable F) : Measurable (steiner F) := by
  refine measurable_of_Ioi fun a => ?_
  have hm : Measurable (fun p : E × ℝ => volume (ball (0 : ℝ) ‖p.2‖)) := by
    simp only [Real.volume_ball]
    exact (measurable_const.mul measurable_snd.norm).ennreal_ofReal
  have hn : Measurable (fun x : E => volume {s : ℝ | a < F (x,s)}) :=
    measurable_measure_prodMk_left (ν := volume) (measurableSet_lt measurable_const hF)
  simp only [preimage, mem_Ioi, steiner, lt_symmDecr_iff]
  exact measurableSet_lt hm (hn.comp measurable_fst)

theorem steiner_equidistributed (μ : Measure E) (hF : Measurable F) (a : ℝ≥0∞) :
    (μ.prod volume) {x | a < steiner F x} = (μ.prod volume) {x | a < F x} := by
  rw [Measure.prod_apply (measurableSet_lt measurable_const (measurable_steiner hF)),
    Measure.prod_apply (measurableSet_lt measurable_const hF)]
  exact lintegral_congr fun x => measure_lt_symmDecr volume (fun t => F (x,t)) a

variable [Sub E] [MeasurableSub₂ E] (μ : Measure E) [SFinite μ]

private theorem slice_triple (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ x, ∫⁻ y, F x * G (x - y) * H y ∂μ.prod volume ∂μ.prod volume) =
      ∫⁻ x, ∫⁻ y, ∫⁻ t : ℝ, ∫⁻ s : ℝ,
        F (x,t) * G (x-y,t-s) * H (y,s) ∂volume ∂volume ∂μ ∂μ := by
  let W (x y : E × ℝ) := F x * G (x-y) * H y
  have hm : Measurable (Function.uncurry W) :=
    ((hF.comp measurable_fst).mul (hG.comp
      ((measurable_fst.fst.sub measurable_snd.fst).prodMk
        (measurable_fst.snd.sub measurable_snd.snd)))).mul (hH.comp measurable_snd)
  have hx : Measurable (fun x => ∫⁻ y, W x y ∂μ.prod volume) := hm.lintegral_prod_right
  rw [lintegral_prod _ hx.aemeasurable]
  refine lintegral_congr fun x => ?_
  have e (t : ℝ) : (∫⁻ y, W (x,t) y ∂μ.prod volume) =
      ∫⁻ y, ∫⁻ s : ℝ, W (x,t) (y,s) ∂volume ∂μ :=
    lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [e]
  have h : Measurable (fun p : (ℝ × E) × ℝ => W (x,p.1.1) (p.1.2,p.2)) :=
    hm.comp ((measurable_const.prodMk measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  exact lintegral_lintegral_swap (f := fun t y => ∫⁻ s : ℝ, W (x,t) (y,s))
    h.lintegral_prod_right'.aemeasurable

/-- One full step with no restriction to radial kernels or finite level sets. -/
theorem steiner_step (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ x, ∫⁻ y, F x * G (x - y) * H y ∂μ.prod volume ∂μ.prod volume) ≤
      ∫⁻ x, ∫⁻ y, steiner F x * steiner G (x-y) * steiner H y ∂μ.prod volume ∂μ.prod volume := by
  rw [slice_triple μ hF hG hH, slice_triple μ (measurable_steiner hF)
    (measurable_steiner hG) (measurable_steiner hH)]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  exact lintegral_riesz_1d (f := fun t => F (x,t)) (g := fun t => G (x-y,t))
    (h := fun t => H (y,t)) (hF.comp measurable_prodMk_left).aemeasurable
    (hG.comp measurable_prodMk_left).aemeasurable (hH.comp measurable_prodMk_left).aemeasurable

#print axioms steiner
#print axioms measurable_steiner
#print axioms steiner_equidistributed
#print axioms steiner_step

end Steiner


/-! ## Real representatives for the unit sphere of the core

The value assigned by `toReal` at infinity is harmless at the origin only.
We first prove finiteness away from the origin and keep all order claims
for these representatives on positive radii.
-/

section RealRepresentative

variable {p q α : ℝ} {u v : Space n → ℝ}

/-- The real representative of the Schwarz rearrangement of the absolute value. -/
def realStar (u : Space n → ℝ) (x : Space n) : ℝ :=
  (symmDecr volume (fun y => ‖u y‖ₑ) x).toReal

private theorem finite_off_zero {F : Space n → ℝ≥0∞}
    (hm : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (hf : ∀ᵐ y, F y < ∞)
    {x : Space n} (hx : x ≠ 0) : F x < ∞ := by
  obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : Space n) (norm_pos_iff.mpr hx)).ne' (ae_restrict_of_ae hf)
  exact (hm z x (mem_ball_zero_iff.mp hz).le).trans_lt hz'

variable [Nonempty (Fin n)]

theorem realStar_finite (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) volume)
    {x : Space n} (hx : x ≠ 0) :
    symmDecr volume (fun y => ‖u y‖ₑ) x < ∞ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hu.2
  rw [ENNReal.toReal_ofReal hp.le, ← lintegral_symmDecr_rpow volume hu.1.enorm hp] at h
  refine finite_off_zero (fun _ _ h => symmDecr_le_of_norm_le h) ?_ hx
  filter_upwards [ae_lt_top ((measurable_symmDecr volume _).pow_const p) h.ne] with y hy
  exact lt_top_iff_ne_top.mpr fun e => hy.ne (by rw [e, ENNReal.top_rpow_of_pos hp])

theorem realStar_ae (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) volume) :
    (fun x => ‖realStar u x‖ₑ) =ᵐ[volume] symmDecr volume (fun y => ‖u y‖ₑ) := by
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  exact (Real.enorm_eq_ofReal ENNReal.toReal_nonneg).trans
    (ENNReal.ofReal_toReal (realStar_finite hp hu hx).ne)

theorem realStar_order (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) volume)
    {x y : Space n} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    realStar u y ≤ realStar u x :=
  ENNReal.toReal_mono (realStar_finite hp hu hx).ne (symmDecr_le_of_norm_le hxy)

theorem realStar_memLp (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) volume) :
    MemLp (realStar u) (ENNReal.ofReal p) volume ∧
    ∀ b, eLpNorm (realStar u) b volume = eLpNorm u b volume := by
  have h (b : ℝ≥0∞) : eLpNorm (realStar u) b volume = eLpNorm u b volume := by
    rw [← eLpNorm_enorm (realStar u), eLpNorm_congr_ae (realStar_ae hp hu)]
    rcases eq_or_ne b ∞ with rfl|hb
    · rw [eLpNorm_top_symmDecr, eLpNorm_enorm]
    · rw [eLpNorm_symmDecr volume hu.1.enorm hb, eLpNorm_enorm]
  exact ⟨⟨(measurable_symmDecr volume _).ennreal_toReal.aestronglyMeasurable,
    (h _).trans_lt hu.2⟩,h⟩

theorem integral_realStar_pow (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) volume) :
    (∫ x, |realStar u x| ^ p) = ∫ x, |u x| ^ p := by
  have eq {v : Space n → ℝ} (hv : MemLp v (ENNReal.ofReal p) volume) :
      (∫ x, |v x| ^ p) = (∫⁻ x, ‖v x‖ₑ ^ p).toReal := by
    have hi := hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] at hi
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
      Real.rpow_nonneg (abs_nonneg (v x)) p) hi.aestronglyMeasurable]
    simp only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [eq (realStar_memLp hp hu).1, eq hu, ← lintegral_symmDecr_rpow volume hu.1.enorm hp]
  exact congrArg ENNReal.toReal (lintegral_congr_ae
    ((realStar_ae hp hu).mono fun x hx => congrArg (fun t : ℝ≥0∞ => t ^ p) hx))

/-- Both physical normalizations are preserved, including the real power integrals. -/
theorem unitPair_star (E : Exponents n) {z : Pair n} (hz : E.unitPair z) :
    E.unitPair (realStar z.1,realStar z.2) := by
  have h := Riesz.steinWeiss E.admissible
  have hp := zero_lt_one.trans h.p_gt
  have hr := zero_lt_one.trans h.r_gt
  exact ⟨(realStar_memLp hp hz.1).1,(realStar_memLp hr hz.2.1).1,
    (integral_realStar_pow hp hz.1).trans hz.2.2.1,
    (integral_realStar_pow hr hz.2.1).trans hz.2.2.2⟩

/-- Signed Hardy–Littlewood. It suffices to know integrability on the right
because the norm of any Bochner integral is bounded by the lower integral. -/
theorem hardyLittlewood (hp : 0 < p) (hq : 0 < q)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal q) volume)
    (hi : Integrable (fun x => realStar u x * realStar v x)) :
    |∫ x, u x * v x| ≤ ∫ x, realStar u x * realStar v x := by
  have nn (x : Space n) : 0 ≤ realStar u x * realStar v x :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h : ‖∫ x, u x * v x‖ₑ ≤ ENNReal.ofReal (∫ x, realStar u x * realStar v x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ nn)]
    apply (enorm_integral_le_lintegral_enorm _).trans
    simp only [enorm_mul]
    refine (HlsScout.lintegral_mul_le_lintegral_symmDecr_mul volume hu.1.enorm hv.1.enorm).trans_eq
      (lintegral_congr_ae ?_)
    filter_upwards [realStar_ae hp hu,realStar_ae hq hv] with x hx hy
    rw [← hx, ← hy, ← enorm_mul, Real.enorm_eq_ofReal (nn x)]
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg nn)).mp h

#print axioms realStar
#print axioms realStar_finite
#print axioms realStar_ae
#print axioms realStar_order
#print axioms realStar_memLp
#print axioms integral_realStar_pow
#print axioms unitPair_star
#print axioms hardyLittlewood


/-- Absolute convergence propagates from a.e. observations to every nonzero
observation. The proof uses the extended layer formula before taking any
Bochner integral, also for a source unbounded at the origin. -/
theorem integrable_off_zero (hl : 0 ≤ l) (hm : Measurable f)
    (hf : AntitoneOn f (Ioi 0)) (hn : ∀ r, 0 < r → 0 ≤ f r)
    (hi : ∀ᵐ x : Space n, Integrable (fun z => riesz l x z * f ‖z‖))
    {x : Space n} (hx : x ≠ 0) : Integrable (fun z => riesz l x z * f ‖z‖) := by
  let g := fun r => ‖f r‖ₑ
  let k := fun r => (ENNReal.ofReal r) ^ (-l)
  have hg : AntitoneOn g (Ioi 0) := by
    intro r hr s hs h
    unfold g
    rw [Real.enorm_eq_ofReal (hn r hr), Real.enorm_eq_ofReal (hn s hs)]
    exact ENNReal.ofReal_le_ofReal (hf hr hs h)
  have hk : Antitone k := negativePower hl
  have eq (a : Space n) : (∫⁻ z, ‖riesz l a z * f ‖z‖‖ₑ) = ∫⁻ z, g ‖z‖ * k ‖a-z‖ := by
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne a] with z hz
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
    unfold g k riesz
    rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_pos_of_pos h _).le,
      ENNReal.ofReal_rpow_of_pos h, mul_comm]
  refine ⟨(show Measurable (fun z => riesz l x z * f ‖z‖) from
    ((measurable_const.sub measurable_id).norm.pow_const _).mul
      (hm.comp measurable_norm)).aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖riesz l x z * f ‖z‖‖ₑ) < ∞
  rw [eq x]
  refine finite_off_zero (F := fun a => ∫⁻ z, g ‖z‖ * k ‖a-z‖)
    (fun a b h => layer_convolution_antitone hg (hk.antitoneOn _) hm.enorm hk.measurable h) ?_ hx
  filter_upwards [hi] with a ha
  rw [← eq]
  exact ha.2

omit [Nonempty (Fin n)] in
private theorem on_ray (he : ‖e‖ = 1) (u : Space n → ℝ) (z : Space n) :
    realStar u (‖z‖ • e) = realStar u z :=
  congrArg ENNReal.toReal (symmDecr_eq_of_norm_eq (by
    rw [axisNorm he,abs_of_nonneg (norm_nonneg z)]))

private theorem profile_anti (he : ‖e‖ = 1) (hp : 0 < p)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    AntitoneOn (fun r : ℝ => realStar u (r • e)) (Ioi 0) := by
  intro a ha b hb hab
  have ea : ‖a • e‖ = a := by rw [axisNorm he,abs_of_pos ha]
  have eb : ‖b • e‖ = b := by rw [axisNorm he,abs_of_pos hb]
  exact realStar_order hp hu (norm_pos_iff.mp (ea.symm ▸ ha : 0 < ‖a • e‖))
    (by rw [ea,eb]; exact hab)

/-- At HLS exponents there is no residual convergence assumption at a positive
radius, even though the HLS estimate itself only controls a.e. sections. -/
theorem riesz_realStar_integrable (ha : 0 < α) (hn : α < n)
    (hp : 1 < p) (hq : 0 < q) (hcrit : q⁻¹ = p⁻¹ - α / n)
    (hu : MemLp u (ENNReal.ofReal p) volume) {x : Space n} (hx : x ≠ 0) :
    Integrable (fun z => riesz ((n : ℝ) - α) x z * realStar u z) := by
  let e := stdUnitVec (Fin.pos_iff_nonempty.mpr (by infer_instance : Nonempty (Fin n)))
  have he : ‖e‖ = 1 := norm_stdUnitVec _
  have hu' := (realStar_memLp (zero_lt_one.trans hp) hu).1
  have hs := (HLSScout.hlsReal ha (by simpa [Space] using hn) hp hq
    (by simpa [Space] using hcrit) hu').1
  let f : ℝ → ℝ := fun t => realStar u (t • e)
  have hm : Measurable f := (measurable_symmDecr volume _).ennreal_toReal.comp
    (continuous_id.smul continuous_const).measurable
  have hi : ∀ᵐ a : Space n, Integrable (fun z => riesz ((n:ℝ) - α) a z * f ‖z‖) := by
    simpa only [f, on_ray he, riesz, neg_sub, Space, finrank_euclideanSpace_fin] using hs
  have h := integrable_off_zero (sub_nonneg.mpr hn.le) hm
    (profile_anti he (zero_lt_one.trans hp) hu) (fun _ _ => ENNReal.toReal_nonneg) hi hx
  simpa only [f,on_ray he] using h

/-- In the HLS range every nonzero input, after Schwarz rearrangement, has a
strictly decreasing Riesz potential. In particular the source need not be
strictly decreasing, everywhere positive, or continuous. -/
theorem riesz_realStar_strict (ha : 0 < α) (hn : α < n)
    (hp : 1 < p) (hq : 0 < q) (hcrit : q⁻¹ = p⁻¹ - α / n)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h0 : (∫ z, |u z| ^ p) ≠ 0)
    {x y : Space n} (hx : x ≠ 0) (hxy : ‖x‖ < ‖y‖) :
    (∫ z, riesz ((n:ℝ) - α) y z * realStar u z) <
    (∫ z, riesz ((n:ℝ) - α) x z * realStar u z) := by
  let e := stdUnitVec (Fin.pos_iff_nonempty.mpr (by infer_instance : Nonempty (Fin n)))
  have he : ‖e‖ = 1 := norm_stdUnitVec _
  let F : ℝ → ℝ := fun t => realStar u (t • e)
  have hp₀ := zero_lt_one.trans hp
  have hd : AntitoneOn F (Ioi 0) := profile_anti he hp₀ hu
  have hdrop : ∃ a > 0, ∃ b > a, F b < F a := by
    refine drop_of_not_constant hd ?_
    intro hc
    apply h0
    rw [← integral_realStar_pow hp₀ hu]
    calc
      _ = ∫ _z : Space n, |F 1| ^ p := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0 : Space n)] with z hz
        have h : realStar u z = F 1 :=
          (on_ray he u z).symm.trans (hc _ 1 (norm_pos_iff.mpr hz) one_pos)
        rw [h]
      _ = 0 := by rw [integral_const,measureReal_def,measure_univ_of_isAddLeftInvariant,
        ENNReal.toReal_top,zero_smul]
  have hi (r : ℝ) (hr : 0 < r) :
      Integrable (fun z => riesz ((n:ℝ) - α) (r • e) z * F ‖z‖) := by
    have hne : r • e ≠ 0 := norm_pos_iff.mp (by rw [axisNorm he,abs_of_pos hr]; exact hr)
    simpa only [F,on_ray he] using riesz_realStar_integrable ha hn hp hq hcrit hu hne
  have id (w : Space n) : (∫ z, riesz ((n:ℝ)-α) w z * realStar u z) =
      radialRiesz e ((n:ℝ)-α) F ‖w‖ := by
    rw [← riesz_radial he]
    simp only [F,on_ray he]
  rw [id x,id y]
  exact riesz_strict he (sub_pos.mpr hn) hd hdrop hi (norm_pos_iff.mpr hx)
    ((norm_pos_iff.mpr hx).trans hxy) hxy

/-- The same comparison with the Gamma normalization used in the PDE section. -/
theorem normalized_realStar_strict (ha : 0 < α) (hn : α < n)
    (hp : 1 < p) (hq : 0 < q) (hcrit : q⁻¹ = p⁻¹ - α / n)
    (hu : MemLp u (ENNReal.ofReal p) volume) (h0 : (∫ z, |u z| ^ p) ≠ 0)
    {x y : Space n} (hx : x ≠ 0) (hxy : ‖x‖ < ‖y‖) :
    Global.rieszPotential α (realStar u) y < Global.rieszPotential α (realStar u) x := by
  unfold Global.rieszPotential
  exact mul_lt_mul_of_pos_left (riesz_realStar_strict ha hn hp hq hcrit hu h0 hx hxy)
    (div_pos (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hn))) (mul_pos
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (half_pos ha))))

#print axioms HLSScout.hlsReal
#print axioms integrable_off_zero
#print axioms riesz_realStar_integrable
#print axioms riesz_realStar_strict
#print axioms normalized_realStar_strict

end RealRepresentative

/-- Renormalised first potential of a solution whose second component has
already been rearranged. The value at the origin need not be finite. -/
def starX (E : Exponents n) (e : Space n) (z : Pair n) : Profile :=
  radialRiesz e ((n:ℝ) - E.α) (physical E.γ (fun r => realStar z.2 (r • e) ^ E.Q))

/-- Evaluate the second equation using the first potential just obtained. -/
def starY (E : Exponents n) (e : Space n) (z : Pair n) : Profile :=
  radialRiesz e ((n:ℝ) - E.α) (source E.β E.P (starX E e z))

private theorem from_physical_row (E : Exponents n) (he : ‖e‖ = 1)
    {β γ m : ℝ} (hg : 0 ≤ γ) (hm : 0 < m) {U V : Space n → ℝ} {v : Profile}
    (hv : Decreasing v) (mv : Measurable v)
    (hV : V =ᵐ[volume] fun z => v ‖z‖)
    (hp : ∀ᵐ x, 0 < U x)
    (hU : U =ᵐ[volume] E.potential β γ (fun z => V z ^ m)) :
    let X := radialRiesz e ((n:ℝ) - E.α) (physical γ (fun r => v r ^ m))
    (U =ᵐ[volume] fun z => physical β X ‖z‖) ∧
      Measurable X ∧ Decreasing X ∧ StrictAntiOn X (Ioi 0) := by
  have hdim : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp
    (by exact_mod_cast E.admissible.order.trans E.admissible.subdim)
  let l := (n:ℝ) - E.α
  let f := physical γ (fun r => v r ^ m)
  have hl : 0 < l := sub_pos.mpr E.admissible.subdim
  have hn : l < n := sub_lt_self _ E.admissible.order
  have hf : Decreasing f := by
    have h : Decreasing (fun r => v r ^ m) := by
      refine ⟨fun r hr => Real.rpow_pos_of_pos (hv.1 r hr) _, ?_⟩
      exact fun _ hr _ hs h => Real.rpow_le_rpow (hv.1 _ hs).le (hv.2 hr hs h) hm.le
    exact h.phys hg
  have mf : Measurable f := (measurable_id.pow_const (-γ)).mul (mv.pow_const m)
  have eq (x : Space n) :
      E.potential β γ (fun z => V z ^ m) x =
        ‖x‖ ^ (-β) * ∫ y, riesz l x y * f ‖y‖ := by
    unfold Exponents.potential
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hV] with y hy
    simp only [hy, f, l, physical, factor, mul_assoc]
  have hi : ∀ᵐ x : Space n, Integrable (fun y => riesz l x y * f ‖y‖) := by
    filter_upwards [hp,hU] with x hx hxu
    apply Integrable.of_integral_ne_zero
    intro h
    rw [hxu,eq,h,mul_zero] at hx
    exact lt_irrefl _ hx
  have hor (r : ℝ) (hr : 0 < r) :
      Integrable (fun y => riesz l (r • e) y * f ‖y‖) :=
    integrable_off_zero hl.le mf hf.2 (fun _ h => (hf.1 _ h).le) hi
      (norm_pos_iff.mp (by rw [axisNorm he, abs_of_pos hr]; exact hr))
  have hx := riesz_decreasing he hl hn hf (X := radialRiesz e l f) (fun _ _ => rfl) hor
  refine ⟨?_,?_,hx⟩
  · filter_upwards [hU] with x hx
    rw [hx,eq,riesz_radial he]
    rfl
  · have mp : Measurable (fun p : ℝ × Space n => riesz l (p.1 • e) p.2 * f ‖p.2‖) :=
      ((((measurable_fst.smul measurable_const).sub measurable_snd).norm).pow_const
        (-l)).mul (mf.comp measurable_snd.norm)
    exact mp.stronglyMeasurable.integral_prod_right'.measurable

/-- Starting directly from the a.e. physical equations, it suffices that
**one** component agrees a.e. with its rearrangement. No pointwise equation,
continuity, strictness, or separate integrability assumption is required. -/
theorem strict_of_solves_star (E : Exponents n) (he : ‖e‖ = 1) {z : Pair n}
    (hz : E.solves z) (hstar : z.2 =ᵐ[volume] realStar z.2) :
    (z.1 =ᵐ[volume] fun x => physical E.β (starX E e z) ‖x‖) ∧
    (z.2 =ᵐ[volume] fun x => physical E.γ (starY E e z) ‖x‖) ∧
    (Decreasing (starX E e z) ∧ StrictAntiOn (starX E e z) (Ioi 0)) ∧
    (Decreasing (starY E e z) ∧ StrictAntiOn (starY E e z) (Ioi 0)) := by
  have h := Riesz.steinWeiss E.admissible
  have hq : 0 < E.Q := h.Q_pos
  have hp : 0 < E.P := h.P_pos
  have hn : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp
    (by exact_mod_cast E.admissible.order.trans E.admissible.subdim)
  let V : Profile := fun r => realStar z.2 (r • e)
  have mv : Measurable V := (measurable_symmDecr volume _).ennreal_toReal.comp
    (continuous_id.smul continuous_const).measurable
  have hv : z.2 =ᵐ[volume] fun x => V ‖x‖ :=
    hstar.trans (ae_of_all _ fun x => (on_ray he z.2 x).symm)
  have hd : AntitoneOn V (Ioi 0) := profile_anti he (by linarith : 0 < E.Q + 1) hz.2.2.1
  have hdec : Decreasing V := by
    refine ⟨fun r hr => ?_,hd⟩
    have hne : {x : Space n | r < ‖x‖}.Nonempty :=
      ⟨(r+1) • e, by
        rw [mem_ofPred_eq, axisNorm he, abs_of_pos (by linarith : 0 < r + 1)]
        linarith⟩
    have hpos := (isOpen_lt continuous_const continuous_norm).measure_pos volume hne
    obtain ⟨x,hx,hx',hx''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hpos.ne' (ae_restrict_of_ae (hz.1.and hv))
    exact (hx'.2.trans_eq hx'' : 0 < V ‖x‖).trans_le (hd hr (hr.trans hx) (le_of_lt hx))
  obtain ⟨hx,mx,dx⟩ := from_physical_row E he E.admissible.right hq hdec mv hv
    (hz.1.mono fun _ h => h.1) hz.2.2.2.1
  have mx' : Measurable (physical E.β (starX E e z)) :=
    (measurable_id.pow_const (-E.β)).mul mx
  obtain ⟨hy,_,dy⟩ := from_physical_row E he E.admissible.left hp (dx.1.phys E.admissible.left)
    mx' hx (hz.1.mono fun _ h => h.2) hz.2.2.2.2
  exact ⟨hx,hy,dx,dy⟩

/-- Concrete triangle data directly from the a.e. system and one rearranged component. -/
def trianglesOfSolvesStar (E : Exponents n) (he : ‖e‖ = 1) {z : Pair n}
    (hz : E.solves z) (hstar : z.2 =ᵐ[volume] realStar z.2)
    (q : SphericalMean) {mass : ℝ} (hM : 0 < mass) :
    Triangles (triangleKernel q mass (starX E e z) (starY E e z)) := by
  obtain ⟨_,_,u,v⟩ := strict_of_solves_star E he hz hstar
  exact ⟨q,mass,_,_,hM,u.1.1,v.1.1,u.2,v.2,fun _ _ _ h => ite_eq_left h,
    fun _ _ _ h => ite_eq_right h.not_gt⟩

#print axioms starX
#print axioms starY
#print axioms strict_of_solves_star
#print axioms trianglesOfSolvesStar


/-- Pointwise physical representatives associated to the two radial potentials.
Only equality almost everywhere with the original pair is claimed. -/
def representative (E : Exponents n) (e : Space n) (z : Pair n) : Pair n :=
  (fun x => physical E.β (starX E e z) ‖x‖, fun x => physical E.γ (starY E e z) ‖x‖)

theorem representative_solves (E : Exponents n) (he : ‖e‖ = 1) {z : Pair n}
    (hz : E.solves z) (hstar : z.2 =ᵐ[volume] realStar z.2) :
    let w := representative E e z
    (z.1 =ᵐ[volume] w.1) ∧ (z.2 =ᵐ[volume] w.2) ∧ E.solves w ∧
      w.1 = E.potential E.β E.γ (fun x => w.2 x ^ E.Q) ∧
      w.2 = E.potential E.γ E.β (fun x => w.1 x ^ E.P) := by
  let w := representative E e z
  obtain ⟨hx,hy,_⟩ := strict_of_solves_star E he hz hstar
  have hx' : z.1 =ᵐ[volume] w.1 := hx
  have hy' : z.2 =ᵐ[volume] w.2 := hy
  have hw : w.2 =ᵐ[volume] realStar z.2 := hy'.symm.trans hstar
  have ex : w.1 = E.potential E.β E.γ (fun x => w.2 x ^ E.Q) := by
    funext x
    change physical E.β (starX E e z) ‖x‖ = _
    rw [starX,physical,← riesz_radial he,Exponents.potential]
    refine congrArg (fun a => ‖x‖ ^ (-E.β) * a) (integral_congr_ae ?_)
    filter_upwards [hw] with y h
    simp only [physical,factor,h,on_ray he,mul_assoc]
  have ey : w.2 = E.potential E.γ E.β (fun x => w.1 x ^ E.P) :=
    funext fun x => (physical_potential_eq E he E.γ E.β E.P (starX E e z) x).symm
  refine ⟨hx',hy',⟨?_,MemLp.ae_eq hx' hz.2.1,MemLp.ae_eq hy' hz.2.2.1,
    EventuallyEq.of_eq ex,EventuallyEq.of_eq ey⟩,ex,ey⟩
  filter_upwards [hz.1,hx',hy'] with x hp hu hv
  exact ⟨hp.1.trans_eq hu,hp.2.trans_eq hv⟩

/-- Adapter to the core's exact `secantParameters` and `radialAt` predicates.
The radial measure and kernel are external to the physical system. The
corresponding equations under dilation, energies and ends are independent
inputs. No order, positivity, or regularity of the profiles is assumed. -/
theorem secant_of_solves_star (E : Exponents n) (he : ‖e‖ = 1) {z : Pair n}
    (hz : E.solves z) (hstar : z.2 =ᵐ[volume] realStar z.2)
    (K : RadialKernel) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ex : ∀ h, Equation K (source E.γ E.Q (dilate (E.b-E.γ) h (starY E e z)))
      (dilate (E.a-E.β) h (starX E e z)))
    (ey : ∀ h, Equation K (source E.β E.P (dilate (E.a-E.β) h (starX E e z)))
      (dilate (E.b-E.γ) h (starY E e z)))
    (ux : ∀ h, Energy K.μ E.β E.P (dilate (E.a-E.β) h (starX E e z)))
    (uy : ∀ h, Energy K.μ E.γ E.Q (dilate (E.b-E.γ) h (starY E e z)))
    (bt : Tendsto (cylinder (E.a-E.β) (starX E e z)) atBot (𝓝 0))
    (tp : Tendsto (cylinder (E.a-E.β) (starX E e z)) atTop (𝓝 0)) :
    ∃ w : Solution (E.secantParameters K hp hq),
      E.radialAt 0 (representative E e z) w ∧
      StrictAntiOn w.X (Ioi 0) ∧ StrictAntiOn w.Y (Ioi 0) := by
  obtain ⟨_,_,hx,hy⟩ := strict_of_solves_star E he hz hstar
  refine ⟨⟨starX E e z,starY E e z,hx.1,hy.1,ex,ey,ux,uy,bt,tp⟩,⟨fun _ => rfl,?_⟩,
    hx.2,hy.2⟩
  intro x _
  rw [sub_zero]
  exact ⟨rfl,rfl⟩

#print axioms representative
#print axioms representative_solves
#print axioms secant_of_solves_star

end HlsLean.Rearrangement

