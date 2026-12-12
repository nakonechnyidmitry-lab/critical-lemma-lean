import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Hardy's co-isometry on a finite atomless law. We work on ℝ, so positive
radii are obtained by extending a measure by zero. No smoothness or strict
increase of the distribution function is needed for the isometry. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HlsLean.Hardy

def M (μ : Measure ℝ) (r : ℝ) := μ.real (Iio r)
def H (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (M μ r)⁻¹ * ∫ x in Iio r, f x ∂μ
def D (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) := f r - H μ f r
def tail (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) := ∫ x in Ici r, f x ∂μ
def Hstar (μ : Measure ℝ) (g : ℝ → ℝ) := tail μ (fun y => (M μ y)⁻¹ * g y)
def Dstar (μ : Measure ℝ) (g : ℝ → ℝ) (x : ℝ) := g x - Hstar μ g x

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f g : ℝ → ℝ} {a b : ℝ}

theorem M_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (M μ) :=
  fun _ _ h => measureReal_mono (Iio_subset_Iio h)

theorem M_pos (ha : 0 < μ (Iio a)) : 0 < M μ a :=
  ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)

omit [IsFiniteMeasure μ] in
theorem tail_eq (hf : Integrable f μ) (x : ℝ) :
    tail μ f x = (∫ t, f t ∂μ) - ∫ t in Iio x, f t ∂μ := by
  rw [tail, ← compl_Iio, setIntegral_compl measurableSet_Iio hf]

/-- Fubini on a strict triangle. The closed lower endpoint on the tail
is immaterial for an atomless law. -/
theorem triangle [NullSingletonClass μ] (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x * tail μ g x) μ ∧
    (∫ x, f x * tail μ g x ∂μ) = ∫ y, (∫ x in Iio y, f x ∂μ) * g y ∂μ := by
  let k := fun x y : ℝ => if x < y then f x * g y else 0
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := by
    exact
      (hf.mul_prod hg).indicator (measurableSet_lt measurable_fst measurable_snd)
  have e (x : ℝ) : (∫ y, k x y ∂μ) = f x * tail μ g x := by
    rw [show k x = (Ioi x).indicator (fun y => f x * g y) by rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul, tail,
      setIntegral_congr_set Ioi_ae_eq_Ici]
  have e' (y : ℝ) : (∫ x, k x y ∂μ) = (∫ x in Iio y, f x ∂μ) * g y := by
    rw [show (fun x => k x y) = (Iio y).indicator (fun x => f x * g y) by rfl,
      integral_indicator measurableSet_Iio, integral_mul_const]
  constructor
  · simpa only [Function.uncurry_apply_pair, e] using hk.integral_prod_left
  · simpa only [e, e'] using integral_integral_swap (f := k) hk

theorem tail_int [NullSingletonClass μ] (hf : Integrable f μ) : Integrable (tail μ f) μ := by
  simpa using (triangle (integrable_const (1 : ℝ)) hf).1

private theorem twice [NullSingletonClass μ] (hf : Integrable f μ) :
    2 * (∫ x, f x * tail μ f x ∂μ) = (∫ x, f x ∂μ)^2 := by
  obtain ⟨hi, he⟩ := triangle hf hf
  have e (x : ℝ) : (∫ t in Iio x, f t ∂μ) * f x =
      f x * (∫ t, f t ∂μ) - f x * tail μ f x := by rw [tail_eq hf]; ring
  simp_rw [e] at he
  rw [integral_sub (hf.mul_const _) hi, integral_mul_const] at he
  linarith

theorem positive_ae [NullSingletonClass μ] : ∀ᵐ x ∂μ, 0 < M μ x := by
  let S := {x | ¬ 0 < M μ x}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const (M_mono μ).measurable).compl
  let ρ := μ.restrict S
  have z : (∫ x, (1 : ℝ) * tail ρ (fun _ => 1) x ∂ρ) = 0 := by
    rw [(triangle (integrable_const _) (integrable_const _)).2]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := μ) hs] with y hy
    have h : ρ.real (Iio y) ≤ M μ y := by
      rw [show ρ = μ.restrict S from rfl, measureReal_restrict_apply measurableSet_Iio]
      exact measureReal_mono inter_subset_left
    have h0 := le_antisymm (h.trans (not_lt.mp hy)) measureReal_nonneg
    simp [h0]
  have q := twice (μ := ρ) (integrable_const (1 : ℝ))
  rw [z, integral_const, smul_eq_mul, mul_one, mul_zero] at q
  exact ae_iff.mpr ((measureReal_eq_zero_iff (μ := μ) (s := S)).mp (by
    simpa [ρ, measureReal_restrict_apply_univ] using (sq_eq_zero_iff.mp q.symm)))

omit [IsFiniteMeasure μ] in
theorem D_one_at (ha : 0 < M μ a) : D μ (fun _ => 1) a = 0 := by
  simp [D, H, ← show M μ a = μ.real (Iio a) from rfl, ha.ne']

theorem D_one [NullSingletonClass μ] : D μ (fun _ => 1) =ᵐ[μ] 0 :=
  positive_ae.mono fun _ hx => D_one_at hx

omit [IsFiniteMeasure μ] in
theorem mh (f : ℝ → ℝ) (ha : 0 < M μ a) :
    M μ a * H μ f a = ∫ x in Iio a, f x ∂μ := by
  rw [H, mul_inv_cancel_left₀ ha.ne']

theorem inv_int (hf : IntegrableOn f (Ici a) μ) (ha : 0 < M μ a) :
    IntegrableOn (fun x => (M μ x)⁻¹ * f x) (Ici a) μ := by
  apply Integrable.bdd_mul hf (M_mono μ).measurable.inv.aestronglyMeasurable (c := (M μ a)⁻¹)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have h := M_mono μ (mem_Ici.mp hx)
  rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans h))]
  simpa using one_div_le_one_div_of_le ha h

theorem H_local [NullSingletonClass μ] (hf : Integrable f μ) (ha : 0 < M μ a) :
    MemLp (H μ f) 2 (μ.restrict (Ici a)) := by
  have hi : Integrable (fun x => ∫ t in Iio x, f t ∂μ) μ := by
    simp_rw [show ∀ x, (∫ t in Iio x, f t ∂μ) = (∫ t, f t ∂μ) - tail μ f x from
      fun x => by rw [tail_eq hf]; ring]
    exact (integrable_const _).sub (tail_int hf)
  refine MemLp.of_bound (inv_int hi.integrableOn ha).aestronglyMeasurable
    ((M μ a)⁻¹ * ∫ t, ‖f t‖ ∂μ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have h := M_mono μ (mem_Ici.mp hx)
  rw [H, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans h))]
  exact mul_le_mul (by simpa using one_div_le_one_div_of_le ha h)
    ((norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _)))
    (norm_nonneg _) (inv_nonneg.mpr ha.le)

omit [IsFiniteMeasure μ] in
theorem tail_restrict (f : ℝ → ℝ) (hab : a ≤ b) :
    tail (μ.restrict (Ici a)) f b = tail μ f b := by
  rw [tail, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_self_of_subset_left (Ici_subset_Ici.mpr hab)]
  rfl

theorem triangle_cut [NullSingletonClass μ] (hf : Integrable f μ) (hg : IntegrableOn g (Ici a) μ) :
    (∫ x in Ici a, f x * tail μ g x ∂μ) =
      ∫ y in Ici a, ((∫ x in Iio y, f x ∂μ) - ∫ x in Iio a, f x ∂μ) * g y ∂μ := by
  refine Eq.trans ?_ ((triangle (hf.integrableOn (s := Ici a)) hg).2.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    dsimp only
    rw [tail_restrict g (mem_Ici.mp hx)]
  · apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    change (∫ x in Iio y, f x ∂μ.restrict (Ici a)) * g y = _
    rw [Measure.restrict_restrict measurableSet_Iio, ← compl_Iio, ← sdiff_eq,
      setIntegral_sdiff measurableSet_Iio hf.integrableOn (Iio_subset_Iio (mem_Ici.mp hy))]

section Atomless
variable [NullSingletonClass μ]

/-- A homogeneous backward integral equation has no residual term:
its pairing with the unknown is at once nonpositive and a square. -/
private theorem backward_unique (hg : IntegrableOn g (Ici a) μ)
    (he : ∀ x, a ≤ x → tail μ g x = -M μ x * g x) (ha : 0 < M μ a) : g a = 0 := by
  let ρ := μ.restrict (Ici a)
  have hi : Integrable g ρ := hg
  have hi' := (triangle hi hi).1
  have eq : ∀ᵐ x ∂ρ, 0 ≤ -(g x * tail ρ g x) := by
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
    rw [show ρ = μ.restrict (Ici a) from rfl, tail_restrict g hx, he _ hx]
    nlinarith [mul_nonneg (show 0 ≤ M μ x from measureReal_nonneg) (sq_nonneg (g x))]
  have hz : (∫ x, -(g x * tail ρ g x) ∂ρ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae eq)
    rw [integral_neg]
    nlinarith [twice hi, sq_nonneg (∫ x, g x ∂ρ)]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae eq hi'.neg).mp hz
  have hzero : g =ᵐ[ρ] 0 := by
    filter_upwards [h0, ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx hax
    have hpos := ha.trans_le (M_mono μ (mem_Ici.mp hax))
    change -(g x * tail (μ.restrict (Ici a)) g x) = 0 at hx
    rw [tail_restrict g hax, he _ hax] at hx
    simpa [mul_eq_zero, hpos.ne'] using hx
  have e0 : tail μ g a = 0 := integral_eq_zero_of_ae hzero
  rw [he a le_rfl] at e0
  exact (mul_eq_zero.mp e0).resolve_left (neg_ne_zero.mpr ha.ne')

theorem tail_Hstar (hg : IntegrableOn g (Ici a) μ) (ha : 0 < M μ a) :
    tail μ (Hstar μ g) a = tail μ g a - M μ a * Hstar μ g a := by
  have hi := inv_int hg ha
  have e := triangle_cut (integrable_const (1 : ℝ)) hi
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at e
  rw [tail, Hstar, e, tail, tail, ← integral_const_mul, ← integral_sub hg
    (Integrable.const_mul hi _)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  have hy' := ha.trans_le (M_mono μ (mem_Ici.mp hy))
  change (M μ y - M μ a) * ((M μ y)⁻¹ * g y) = _
  rw [sub_mul, mul_inv_cancel_left₀ hy'.ne']

theorem Hstar_local (hg : IntegrableOn g (Ici a) μ) (ha : 0 < M μ a) :
    IntegrableOn (Hstar μ g) (Ici a) μ := by
  refine (tail_int (inv_int hg ha)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  exact tail_restrict _ hx

/-- Exact pointwise inversion for a centered integrable input, even at
radii which are not Lebesgue points. -/
theorem primitive_identity (hf : Integrable f μ) (hc : ∫ x, f x ∂μ = 0)
    (ha : 0 < M μ a) : H μ f a = -Hstar μ (D μ f) a := by
  have hloc {r} (hr : 0 < M μ r) : IntegrableOn (H μ f) (Ici r) μ :=
    (H_local hf hr).integrable (by norm_num)
  have dloc {r} (hr : 0 < M μ r) : IntegrableOn (D μ f) (Ici r) μ :=
    hf.integrableOn.sub (hloc hr)
  apply eq_neg_of_add_eq_zero_left
  refine backward_unique (g := fun x => H μ f x + Hstar μ (D μ f) x) ((hloc ha).add (Hstar_local (dloc ha) ha)) ?_ ha
  intro r hr
  have hm := ha.trans_le (M_mono μ hr)
  have h1 : tail μ (D μ f) r = -M μ r * H μ f r - tail μ (H μ f) r := by
    unfold tail D
    rw [integral_sub hf.integrableOn (hloc hm), neg_mul]
    have h2 := tail_eq hf r
    rw [hc, zero_sub, ← mh f hm] at h2
    rw [show (∫ x in Ici r, f x ∂μ) = _ from h2]
  rw [tail, integral_add (hloc hm) (Hstar_local (dloc hm) hm)]
  change tail μ (H μ f) r + tail μ (Hstar μ (D μ f)) r =
    -M μ r * (H μ f r + Hstar μ (D μ f) r)
  rw [tail_Hstar (dloc hm) hm, h1]
  ring

theorem Dstar_D (hf : Integrable f μ) (hc : ∫ x, f x ∂μ = 0) :
    Dstar μ (D μ f) =ᵐ[μ] f := by
  filter_upwards [positive_ae (μ := μ)] with x hx
  change D μ f x - Hstar μ (D μ f) x = f x
  rw [← neg_eq_iff_eq_neg.mpr (primitive_identity hf hc hx), D]
  ring

/-- Exact energy balance above a cutoff. The boundary term is the
energy of the projection onto constants on the discarded interval. -/
theorem cut_energy (hf : MemLp f 2 μ) (hc : ∫ x, f x ∂μ = 0) (ha : 0 < M μ a) :
    (∫ x in Ici a, D μ f x ^ 2 ∂μ) = (∫ x in Ici a, f x ^ 2 ∂μ) + M μ a * H μ f a ^ 2 ∧
    (∫ x in Ici a, D μ f x ^ 2 ∂μ) + (∫ x in Iio a, (f x - H μ f a)^2 ∂μ) =
      ∫ x, f x ^ 2 ∂μ := by
  have fi := hf.integrable (by norm_num)
  have hi := H_local fi ha
  have di : MemLp (D μ f) 2 (μ.restrict (Ici a)) := (hf.restrict _).sub hi
  have wi := inv_int (di.integrable (by norm_num)) ha
  have e := triangle_cut fi wi
  have hi1 : IntegrableOn (fun x => f x * H μ f x) (Ici a) μ :=
    (hf.restrict _).integrable_mul hi
  have hi2 : IntegrableOn (fun x => D μ f x * H μ f x) (Ici a) μ :=
    di.integrable_mul hi
  have bal : -(∫ x in Ici a, f x * H μ f x ∂μ) =
      (∫ x in Ici a, D μ f x * H μ f x ∂μ) + M μ a * H μ f a ^ 2 := by
    refine Eq.trans ?_ (e.trans ?_)
    · rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      dsimp only
      rw [primitive_identity fi hc (ha.trans_le (M_mono μ hx)), mul_neg, neg_neg]
      rfl
    · rw [show M μ a * H μ f a ^ 2 = -(∫ x in Iio a, f x ∂μ) * Hstar μ (D μ f) a by
        rw [← mh f ha, ← neg_eq_iff_eq_neg.mpr (primitive_identity fi hc ha)]; ring,
        Hstar, tail, ← integral_const_mul, ← integral_add hi2 (Integrable.const_mul wi _)]
      apply setIntegral_congr_fun measurableSet_Ici
      intro y hy
      have hp := ha.trans_le (M_mono μ (mem_Ici.mp hy))
      dsimp only
      rw [← mh f hp, sub_mul, mul_comm (M μ y), mul_assoc, mul_inv_cancel_left₀ hp.ne']
      ring
  have e1 : (∫ x in Ici a, D μ f x ^ 2 ∂μ) = (∫ x in Ici a, f x ^ 2 ∂μ) +
      M μ a * H μ f a ^ 2 := by
    rw [show M μ a * H μ f a ^ 2 = -(∫ x in Ici a, f x * H μ f x ∂μ) -
      ∫ x in Ici a, D μ f x * H μ f x ∂μ by linarith only [bal],
      ← integral_neg, ← integral_sub (f := fun x => -(f x * H μ f x)) (Integrable.neg hi1) hi2,
      ← integral_add (g := fun x => -(f x * H μ f x) - D μ f x * H μ f x) hf.integrable_sq.integrableOn ((Integrable.neg hi1).sub hi2)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [D]; ring
  have e2 : (∫ x in Iio a, (f x - H μ f a)^2 ∂μ) =
      (∫ x in Iio a, f x ^ 2 ∂μ) - M μ a * H μ f a ^ 2 := by
    simp_rw [sub_sq]
    have hi : IntegrableOn (fun x => f x ^ 2 - 2 * f x * H μ f a) (Iio a) μ :=
      (hf.integrable_sq.sub ((fi.const_mul 2).mul_const (H μ f a))).integrableOn
    rw [integral_add hi (integrable_const _),
      integral_sub hf.integrable_sq.integrableOn ((fi.const_mul 2).mul_const _).integrableOn,
      integral_mul_const, integral_const_mul, ← mh f ha, setIntegral_const, smul_eq_mul]
    unfold M
    ring
  have e3 := integral_add_compl (measurableSet_Iio (a := a)) hf.integrable_sq
  rw [compl_Iio] at e3
  refine ⟨e1, ?_⟩
  linarith only [e1, e2, e3]

private theorem cuts [NeZero μ] : ∃ (ι : Type) (_ : LinearOrder ι) (_ : Nonempty ι)
    (_ : Countable ι) (r : ι → ℝ), (∀ i, 0 < M μ (r i)) ∧
      AECover μ atBot (fun i => Ici (r i)) := by
  let S := {q : ℚ | 0 < M μ (q : ℝ)}
  have h (x : ℝ) (hx : 0 < M μ x) : ∃ q : S, (q.val : ℝ) ≤ x := by
    have hμ : μ (Iio x) ≠ 0 := mt (measureReal_eq_zero_iff (μ := μ) (s := Iio x)).mpr hx.ne'
    have : (ae (μ.restrict (Iio x))).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hμ)
    obtain ⟨y, hy, hxy⟩ := ((ae_restrict_of_ae (s := Iio x) (positive_ae (μ := μ))).and
      (ae_restrict_mem measurableSet_Iio)).exists
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (mem_Iio.mp hxy)
    exact ⟨⟨q, hy.trans_le (M_mono μ hq.le)⟩, hqx.le⟩
  obtain ⟨x, hx⟩ := (positive_ae (μ := μ)).exists
  refine ⟨S, inferInstance, ⟨(h x hx).choose⟩, inferInstance, fun q => (q.val : ℝ),
    fun q => q.property, ⟨?_, fun _ => measurableSet_Ici⟩⟩
  filter_upwards [positive_ae (μ := μ)] with y hy
  obtain ⟨q, hq⟩ := h y hy
  filter_upwards [eventually_le_atBot q] with t ht
  exact le_trans (Rat.cast_le.mpr (show t.val ≤ q.val from ht)) hq

/-- Hardy isometry on the centered subspace, with square integrability
of the output as part of the conclusion (Bochner integrals are total). -/
theorem isometry (hf : MemLp f 2 μ) (hc : ∫ x, f x ∂μ = 0) :
    MemLp (D μ f) 2 μ ∧ (∫ x, D μ f x ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ := by
  by_cases hμ : μ = 0
  · subst μ
    simp
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨ι, loi, ne, cnt, r, hr, cov⟩ := cuts (μ := μ)
  let E := ∫ x, f x ^ 2 ∂μ
  have bal (i : ι) := cut_energy hf hc (hr i)
  have lo (i : ι) : (∫ x in Ici (r i), f x ^ 2 ∂μ) ≤
      (∫ x in Ici (r i), D μ f x ^ 2 ∂μ) := by
    rw [(bal i).1]
    exact le_add_of_nonneg_right (mul_nonneg (hr i).le (sq_nonneg _))
  have up (i : ι) : (∫ x in Ici (r i), D μ f x ^ 2 ∂μ) ≤ E := by
    rw [← show _ = E from (bal i).2]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have lim : Tendsto (fun i => ∫ x in Ici (r i), D μ f x ^ 2 ∂μ) atBot (𝓝 E) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (cov.integral_tendsto_of_countably_generated hf.integrable_sq) tendsto_const_nhds lo up
  have di (i : ι) : MemLp (D μ f) 2 (μ.restrict (Ici (r i))) :=
    (hf.restrict _).sub (H_local (hf.integrable (by norm_num)) (hr i))
  have hdi := cov.integrable_of_integral_tendsto_of_nonneg_ae E
    (fun i => (di i).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _) lim
  exact ⟨(memLp_two_iff_integrable_sq (cov.aestronglyMeasurable fun i =>
    (di i).aestronglyMeasurable)).mpr hdi,
    tendsto_nhds_unique (cov.integral_tendsto_of_countably_generated hdi) lim⟩

theorem inner_preservation (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hc : ∫ x, f x ∂μ = 0) (hd : ∫ x, g x ∂μ = 0) :
    (∫ x, D μ f x * D μ g x ∂μ) = ∫ x, f x * g x ∂μ := by
  have pol {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      (∫ x, (u x + v x)^2 ∂μ) = (∫ x, u x ^ 2 ∂μ) +
        2 * (∫ x, u x * v x ∂μ) + ∫ x, v x ^ 2 ∂μ := by
    have hi : Integrable (fun x => u x * v x) μ := hu.integrable_mul hv
    rw [← integral_const_mul, ← integral_add hu.integrable_sq (hi.const_mul 2),
      ← integral_add (f := fun x => u x ^ 2 + 2 * (u x * v x))
        (hu.integrable_sq.add (hi.const_mul 2)) hv.integrable_sq]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have fi := hf.integrable (by norm_num)
  have gi := hg.integrable (by norm_num)
  have he := (isometry (hf.add hg) (by simp [integral_add fi gi, hc, hd])).2
  have d (x : ℝ) : D μ (f + g) x = D μ f x + D μ g x := by
    simp only [D, H, Pi.add_apply, integral_add fi.integrableOn gi.integrableOn]
    ring
  simp_rw [d, Pi.add_apply] at he
  obtain ⟨h1, e1⟩ := isometry hf hc
  obtain ⟨h2, e2⟩ := isometry hg hd
  rw [pol h1 h2, pol hf hg, e1, e2] at he
  linarith

theorem H_mem (hf : MemLp f 2 μ) : MemLp (H μ f) 2 μ := by
  by_cases hm : μ = 0
  · simp [hm]
  have : NeZero μ := ⟨hm⟩
  let c := (μ.real univ)⁻¹ * ∫ x, f x ∂μ
  have hi := hf.integrable (by norm_num)
  have ha : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  have hz : (∫ x, f x - c ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul,
      show μ.real univ * c = _ from mul_inv_cancel_left₀ measureReal_univ_ne_zero _, sub_self]
  refine (hf.sub (isometry ha hz).1).ae_eq ?_
  filter_upwards [positive_ae (μ := μ)] with x hx
  simp only [Pi.sub_apply, D, H, integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul]
  change f x - (f x - c - (M μ x)⁻¹ * (_ - M μ x * c)) = _
  rw [mul_sub, inv_mul_cancel_left₀ hx.ne']
  ring

/-- Tonelli majorant for moving a Hardy average onto the other factor.
The first argument only needs to be integrable. -/
theorem dual_fubini (hf : Integrable f μ) (hg : Integrable g μ)
    (h : Integrable (fun y => H μ (fun t => ‖f t‖) y * ‖g y‖) μ) :
    Integrable (fun x => f x * Hstar μ g x) μ ∧
    (∫ x, f x * Hstar μ g x ∂μ) = ∫ y, H μ f y * g y ∂μ := by
  let w := fun y => (M μ y)⁻¹ * g y
  let k := fun x y : ℝ => if x < y then f x * w y else 0
  have hw : AEStronglyMeasurable w μ :=
    (M_mono μ).measurable.inv.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := by
    apply (integrable_prod_iff' _).mpr
    · constructor
      · exact ae_of_all _ fun y => (hf.mul_const (w y)).indicator measurableSet_Iio
      · refine h.congr (ae_of_all _ fun y => ?_)
        change _ = ∫ x, ‖k x y‖ ∂μ
        have e (x : ℝ) : ‖k x y‖ = (Iio y).indicator (fun t => ‖f t‖ * ‖w y‖) x := by
          by_cases hxy : x < y <;> simp [k, Set.indicator, hxy, norm_mul]
        simp_rw [e]
        rw [integral_indicator measurableSet_Iio, integral_mul_const, H]
        unfold w
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr
          (show 0 ≤ M μ y from measureReal_nonneg))]
        ring
    · exact (hf.aestronglyMeasurable.comp_fst.mul hw.comp_snd).indicator
        (measurableSet_lt measurable_fst measurable_snd)
  have e (x : ℝ) : (∫ y, k x y ∂μ) = f x * Hstar μ g x := by
    rw [show k x = (Ioi x).indicator (fun y => f x * w y) by rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul, Hstar, tail,
      setIntegral_congr_set Ioi_ae_eq_Ici]
  have e' (y : ℝ) : (∫ x, k x y ∂μ) = H μ f y * g y := by
    rw [show (fun x => k x y) = (Iio y).indicator (fun x => f x * w y) by rfl,
      integral_indicator measurableSet_Iio, integral_mul_const, H]
    unfold w
    ring
  constructor
  · simpa only [Function.uncurry_apply_pair, e] using hk.integral_prod_left
  · simpa only [e, e'] using integral_integral_swap (f := k) hk

theorem H_adjoint (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * Hstar μ g x) μ ∧
    (∫ x, f x * Hstar μ g x ∂μ) = ∫ y, H μ f y * g y ∂μ :=
  dual_fubini (hf.integrable (by norm_num)) (hg.integrable (by norm_num))
    ((H_mem hf.norm).integrable_mul hg.norm)

theorem adjoint (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * Dstar μ g x ∂μ) = ∫ x, D μ f x * g x ∂μ := by
  obtain ⟨hi, he⟩ := H_adjoint hf hg
  have h1 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have h2 : Integrable (fun x => H μ f x * g x) μ := (H_mem hf).integrable_mul hg
  simp only [Dstar, D, mul_sub, sub_mul, integral_sub h1 hi, integral_sub h1 h2, he]

theorem Hstar_mass (hg : MemLp g 2 μ) : Integrable (Hstar μ g) μ ∧
    (∫ x, Hstar μ g x ∂μ) = ∫ x, g x ∂μ := by
  obtain ⟨hi, he⟩ := H_adjoint (memLp_const (1 : ℝ)) hg
  simp only [one_mul] at hi he
  refine ⟨hi, he.trans (integral_congr_ae ?_)⟩
  filter_upwards [positive_ae (μ := μ)] with x hx
  have h := sub_eq_zero.mp (show 1 - H μ (fun _ => 1) x = 0 from D_one_at hx)
  simp [← h]

theorem H_Hstar (hg : MemLp g 2 μ) (ha : 0 < M μ a) :
    H μ (Hstar μ g) a = H μ g a + Hstar μ g a := by
  have e := tail_Hstar (hg.integrable (by norm_num)).integrableOn ha
  rw [tail_eq (Hstar_mass hg).1, (Hstar_mass hg).2,
    tail_eq (hg.integrable (by norm_num)), ← mh _ ha, ← mh _ ha] at e
  apply mul_left_cancel₀ ha.ne'
  linarith

theorem D_Dstar (hg : MemLp g 2 μ) : D μ (Dstar μ g) =ᵐ[μ] g := by
  filter_upwards [positive_ae (μ := μ)] with x hx
  have e := H_Hstar hg hx
  have h : H μ (Dstar μ g) x = H μ g x - H μ (Hstar μ g) x := by
    simp only [Dstar, H, integral_sub (hg.integrable (by norm_num)).integrableOn
      (Hstar_mass hg).1.integrableOn, mul_sub]
  rw [D, h, e, Dstar]
  ring

theorem Hstar_mem (hg : MemLp g 2 μ) : MemLp (Hstar μ g) 2 μ := by
  let v := Hstar μ (fun y => ‖g y‖)
  have vi : Integrable v μ := (Hstar_mass hg.norm).1
  have vn (x) : ‖v x‖ = v x := by
    apply Real.norm_of_nonneg
    exact integral_nonneg fun y => mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (norm_nonneg _)
  have prod : Integrable (fun x => H μ (fun y => ‖v y‖) x * ‖g x‖) μ := by
    have h1 : Integrable (fun x => H μ (fun y => ‖g y‖) x * ‖g x‖) μ :=
      (H_mem hg.norm).integrable_mul hg.norm
    refine (h1.add (H_adjoint hg.norm hg.norm).1).congr ?_
    filter_upwards [positive_ae (μ := μ)] with x hx
    simp only [Pi.add_apply, vn, v, H_Hstar hg.norm hx, add_mul]
    ring
  have hv := (dual_fubini vi (hg.norm.integrable (by norm_num)) (by simpa using prod)).1
  refine (memLp_two_iff_integrable_sq (Hstar_mass hg).1.aestronglyMeasurable).mpr
    (hv.mono' ((Hstar_mass hg).1.aestronglyMeasurable.pow 2) ?_)
  filter_upwards [positive_ae (μ := μ)] with x hx
  have h : ‖Hstar μ g x‖ ≤ v x := by
    apply (norm_integral_le_integral_norm _).trans
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr
      (show 0 ≤ M μ y from measureReal_nonneg))]
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq _)

theorem coisometry (hg : MemLp g 2 μ) :
    MemLp (Dstar μ g) 2 μ ∧ (∫ x, Dstar μ g x ∂μ) = 0 ∧ D μ (Dstar μ g) =ᵐ[μ] g := by
  refine ⟨hg.sub (Hstar_mem hg), ?_, D_Dstar hg⟩
  simp only [Dstar, integral_sub (hg.integrable (by norm_num)) (Hstar_mass hg).1,
    (Hstar_mass hg).2, sub_self]

omit [NullSingletonClass μ] [IsFiniteMeasure μ] in
theorem integral_pos_on {s : Set ℝ} (hs : 0 < μ s) (hi : IntegrableOn f s μ)
    (hp : ∀ᵐ x ∂μ.restrict s, 0 < f x) : 0 < ∫ x in s, f x ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict s] f := hp.mono fun _ e => e.le
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hs.ne')
  refine (integral_nonneg_of_ae hn).lt_of_ne fun h => ?_
  obtain ⟨x, hx, he⟩ := (hp.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm)).exists
  exact hx.ne' he

theorem primitive (hf : MemLp f 2 μ) (hc : ∫ x, f x ∂μ = 0)
    (hv : ∀ᵐ x ∂μ, 0 < D μ f x)
    (hm : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)) :
    (∀ x ∈ Ioi (0 : ℝ), H μ f x < 0) ∧ StrictMonoOn (H μ f) (Ioi 0) ∧
      Tendsto (H μ f) atTop (𝓝 0) := by
  let w := fun x => (M μ x)⁻¹ * D μ f x
  have hp {x : ℝ} (hx : 0 < x) : 0 < M μ x :=
    M_pos ((hm 0 x le_rfl hx).trans_le (measure_mono Ioo_subset_Iio_self))
  have he {x : ℝ} (hx : 0 < x) : H μ f x = -∫ y in Ici x, w y ∂μ :=
    primitive_identity (hf.integrable (by norm_num)) hc (hp hx)
  have hi {x : ℝ} (hx : 0 < x) : IntegrableOn w (Ici x) μ :=
    inv_int ((isometry hf hc).1.integrable (by norm_num)).integrableOn (hp hx)
  have hw : ∀ᵐ x ∂μ, 0 < w x := by
    filter_upwards [positive_ae (μ := μ), hv] with x hx hvx
    exact mul_pos (inv_pos.mpr hx) hvx
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [he hx, neg_lt_zero]
    exact integral_pos_on ((hm x (x+1) (le_of_lt hx) (lt_add_one _)).trans_le
      (measure_mono fun _ h => h.1.le)) (hi hx) (ae_restrict_of_ae hw)
  · intro x hx y hy hxy
    rw [he hx, he hy, neg_lt_neg_iff, ← sub_pos,
      ← setIntegral_sdiff measurableSet_Ici (hi hx) (Ici_subset_Ici.mpr hxy.le)]
    exact integral_pos_on ((hm x y (le_of_lt hx) hxy).trans_le
      (measure_mono fun _ h => ⟨h.1.le, not_le.mpr h.2⟩))
      ((hi hx).mono_set sdiff_subset) (ae_restrict_of_ae hw)
  · have ht : Tendsto (fun x => ∫ y in Ici x, w y ∂μ) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero tendsto_id
    simpa only [neg_zero] using ht.neg.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx => (he hx).symm)

end Atomless

theorem secant_contradiction {d : ℝ → ℝ} (h₀ : Tendsto d (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto d atTop (𝓝 0))
    (h : StrictMonoOn d (Ioi 0) ∨ StrictAntiOn d (Ioi 0)) : False := by
  have aux {u : ℝ → ℝ} (hl : Tendsto u (𝓝[>] 0) (𝓝 0))
      (hr : Tendsto u atTop (𝓝 0)) (hu : StrictMonoOn u (Ioi 0)) : False := by
    have h1 : (1 : ℝ) ∈ Ioi 0 := by norm_num
    have hl' : 0 ≤ u 1 := le_of_tendsto hl (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx he using (hu hx h1 he).le)
    have h2 : (2 : ℝ) ∈ Ioi 0 := by norm_num
    have hr' : u 2 ≤ 0 := ge_of_tendsto hr (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx using
        (hu h2 (lt_trans h2 hx) hx).le)
    exact (hu h1 h2 (by norm_num)).not_ge (hr'.trans hl')
  rcases h with h | h
  · exact aux h₀ htop h
  · exact aux (u := fun x => -d x) (by simpa using h₀.neg) (by simpa using htop.neg)
      (fun _ hx _ hy hxy => neg_lt_neg (h hx hy hxy))

/-! ### Conjugated kernels and weighted TP₂ transfer -/

def L (μ ν : Measure ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) :=
  D μ (fun x => D ν (K x) s) t

def Marginal (ν : Measure ℝ) (f : ℝ → ℝ) :=
  Integrable f ν ∧ (∫ y, f y ∂ν) = 1

structure Law (μ ν : Measure ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  joint : Integrable (Function.uncurry K) (μ.prod ν)
  row : ∀ᵐ x ∂μ, Marginal ν (K x)
  col : ∀ᵐ y ∂ν, Marginal μ (Function.swap K y)

variable {K : ℝ → ℝ → ℝ} {t s : ℝ}

theorem Law.flip (h : Law μ ν K) : Law ν μ (Function.swap K) :=
  ⟨h.joint.swap, h.col, h.row⟩

omit [IsFiniteMeasure μ] in
theorem Law.avg_int (h : Law μ ν K) (s : ℝ) :
    Integrable (fun x => H ν (K x) s) μ := by
  have hi : Integrable (Function.uncurry K) (μ.prod (ν.restrict (Iio s))) :=
    h.joint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact hi.integral_prod_left.const_mul _

theorem Law.avg_comm (h : Law μ ν K) (t s : ℝ) :
    H μ (fun x => H ν (K x) s) t = H ν (fun y => H μ (Function.swap K y) t) s := by
  have hi : Integrable (Function.uncurry K) ((μ.restrict (Iio t)).prod (ν.restrict (Iio s))) :=
    h.joint.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  simp only [H, Function.swap, integral_const_mul, integral_integral_swap (f := K) hi]
  ring

omit [IsFiniteMeasure μ] in
theorem L_expand (h : Law μ ν K) (hs : Marginal μ (Function.swap K s)) (t : ℝ) :
    L μ ν K t s = K t s - H μ (Function.swap K s) t - H ν (K t) s +
      H μ (fun x => H ν (K x) s) t := by
  have hi : Integrable (fun x => K x s) μ := hs.1
  simp only [L, D, H, Function.swap]
  have hi' : Integrable (fun x => (M ν s)⁻¹ * ∫ y in Iio s, K x y ∂ν) μ := h.avg_int s
  rw [integral_sub hi.integrableOn hi'.integrableOn]
  ring

theorem L_flip (h : Law μ ν K) (ht : Marginal ν (K t))
    (hs : Marginal μ (Function.swap K s)) :
    L μ ν K t s = L ν μ (Function.swap K) s t := by
  rw [L_expand h hs, L_expand h.flip ht, h.avg_comm]
  simp only [Function.swap]
  ring

omit [IsFiniteMeasure μ] in
theorem H_le (hf : IntegrableOn f (Iio a) μ) (hg : IntegrableOn g (Iio a) μ)
    (h : ∀ᵐ x ∂μ.restrict (Iio a), f x ≤ g x) : H μ f a ≤ H μ g a :=
  mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_nonneg.mpr measureReal_nonneg)

theorem avg_strict {b : ℝ} (hb : 0 < M μ b) (hba : b ≤ a)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ.restrict (Iio a), f x ≤ g x)
    (h' : ∀ᵐ x ∂μ.restrict (Iio b), f x < g x) : H μ f a < H μ g a := by
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (hb.trans_le (M_mono μ hba)))
  rw [← sub_pos, ← integral_sub hg.integrableOn hf.integrableOn]
  have he : 0 ≤ᵐ[μ.restrict (Iio a)] (fun x => g x - f x) :=
    h.mono fun _ hx => sub_nonneg.mpr hx
  refine lt_of_le_of_ne (integral_nonneg_of_ae he) fun hc => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae he
    (hg.sub hf).integrableOn).mp hc.symm
  have hp : μ (Iio b) ≠ 0 := mt (measureReal_eq_zero_iff (μ := μ) (s := Iio b)).mpr hb.ne'
  have : (ae (μ.restrict (Iio b))).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp)
  obtain ⟨x, hx, hx'⟩ := (h'.and ((ae_mono (Measure.restrict_mono
    (Iio_subset_Iio hba) le_rfl)) hz)).exists
  exact (sub_pos.mpr hx).ne' hx'

omit [IsFiniteMeasure μ] in
theorem H_const (ha : 0 < M μ a) (c : ℝ) : H μ (fun _ => c) a = c := by
  rw [H, setIntegral_const, smul_eq_mul]
  exact inv_mul_cancel_left₀ ha.ne' _

theorem H_mul (μ : Measure ℝ) (f : ℝ → ℝ) (a c : ℝ) :
    H μ (fun x => f x * c) a = H μ f a * c := by
  rw [H, H, integral_mul_const, mul_assoc]

theorem tp2_identity (m k b c : ℝ) :
    m * (k - b - c + m) = (m*k - b*c) + (m-b)*(m-c) := by ring

theorem tp2_positive {m k b c : ℝ} (hm : 0 < m) (hd : b*c < m*k)
    (hb : b ≤ m) (hc : c ≤ m) : 0 < k - b - c + m := by
  apply pos_of_mul_pos_right _ hm.le
  rw [tp2_identity]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hd)
    (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc))

omit [IsFiniteMeasure ν] in
/-- The unit marginal turns ordered minors with one point above the
cut into stochastic ordering of the rows. -/
theorem tp2_row (hf : Marginal ν f) (hg : Marginal ν g)
    (h : ∀ y z, y < z → g y * f z ≤ f y * g z) (s : ℝ) : H ν g s ≤ H ν f s := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  have h1 : (∫ y in Iio s, g y ∂ν) * tail ν f s ≤
      (∫ y in Iio s, f y ∂ν) * tail ν g s := by
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_mono_ae (hg.1.mul_const _).integrableOn (hf.1.mul_const _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [tail, tail, ← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae (hf.1.const_mul _).integrableOn (hg.1.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    exact h y z (lt_of_lt_of_le hy hz)
  rw [tail_eq hf.1, tail_eq hg.1, hf.2, hg.2] at h1
  linarith

def TP2 (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t y s, x < t → y < s → K x s * K t y ≤ K x y * K t s

theorem TP2.flip (h : TP2 K) : TP2 (Function.swap K) := by
  intro y s x t hy hx
  simpa [Function.swap, mul_comm] using h x t y s hx hy

theorem TP2.avg (h : TP2 K) (hl : Law μ ν K) (ht : Marginal ν (K t))
    (hp : 0 < M μ t) (s : ℝ) : H ν (K t) s ≤ H μ (fun x => H ν (K x) s) t := by
  rw [← H_const hp (H ν (K t) s)]
  apply H_le (integrable_const _) (hl.avg_int s).integrableOn
  filter_upwards [ae_restrict_of_ae hl.row, ae_restrict_mem measurableSet_Iio] with x hx hxt
  exact tp2_row hx ht (fun y z hyz => (mul_comm _ _).le.trans (h x t y z hxt hyz)) s

/-- Strictness on overlapping rectangles is sufficient even at order 2. -/
def OverlapStrict (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t y s, x < min t s → y < min t s → K x s * K t y < K x y * K t s

theorem tp2_minor (h : TP2 K) (hs : OverlapStrict K) (hl : Law μ ν K)
    (ht : Marginal ν (K t)) (hu : Marginal μ (Function.swap K s))
    (hp : 0 < M μ (min t s)) (hq : 0 < M ν (min t s)) :
    H μ (Function.swap K s) t * H ν (K t) s <
      H μ (fun x => H ν (K x) s) t * K t s := by
  rw [← H_mul, ← H_mul]
  apply avg_strict hp (min_le_left _ _) (hu.1.mul_const _) ((hl.avg_int _).mul_const _)
  · filter_upwards [ae_restrict_of_ae hl.row, ae_restrict_mem measurableSet_Iio] with x hx hxt
    dsimp only [Function.swap]
    rw [mul_comm (K x s), ← H_mul, ← H_mul]
    apply H_le (ht.1.mul_const _).integrableOn (hx.1.mul_const _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact (mul_comm _ _).le.trans (h x t y s hxt hy)
  · filter_upwards [ae_restrict_of_ae hl.row, ae_restrict_mem measurableSet_Iio] with x hx hxm
    dsimp only [Function.swap]
    rw [mul_comm (K x s), ← H_mul, ← H_mul]
    apply avg_strict hq (min_le_right _ _) (ht.1.mul_const _) (hx.1.mul_const _)
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      exact (mul_comm _ _).le.trans (h x t y s (lt_of_lt_of_le hxm (min_le_left _ _)) hy)
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      exact (mul_comm _ _).trans_lt (hs x t y s hxm hy)

theorem tp2_transfer (h : TP2 K) (hs : OverlapStrict K) (hl : Law μ ν K)
    (hk : ∀ x y, 0 < K x y) (ht : Marginal ν (K t)) (hu : Marginal μ (Function.swap K s))
    (hp : 0 < M μ (min t s)) (hq : 0 < M ν (min t s)) : 0 < L μ ν K t s := by
  have h1 := hp.trans_le (M_mono μ (min_le_left _ _))
  have h2 := hq.trans_le (M_mono ν (min_le_right _ _))
  have hc := h.avg hl ht h1 s
  have hb := h.flip.avg hl.flip hu h2 t
  rw [← hl.avg_comm] at hb
  have hν : 0 < ν (Iio s) := pos_of_ne_zero
    (mt (measureReal_eq_zero_iff (μ := ν) (s := Iio s)).mpr h2.ne')
  have cpos : 0 < H ν (K t) s := mul_pos (inv_pos.mpr h2)
    (integral_pos_on hν ht.1.integrableOn (ae_of_all _ (hk t)))
  rw [L_expand hl hu]
  exact tp2_positive (cpos.trans_le hc) (tp2_minor h hs hl ht hu hp hq) hb hc

/-- Appendix A(ii). The hypotheses on the minors cover both strict
TP₂ and the overlap-only strictness of the Newtonian kernel. -/
theorem tp2_transfer_ae (h : TP2 K) (hs : OverlapStrict K) (hl : Law μ ν K)
    (hk : ∀ x y, 0 < K x y) (hp : ∀ t, 0 < M μ t) (hq : ∀ s, 0 < M ν s) :
    ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 < L μ ν K t s := by
  filter_upwards [hl.row] with t ht
  filter_upwards [hl.col] with s hu
  exact tp2_transfer h hs hl hk ht hu (hp _) (hq _)

/-- Separable reweighting, including division by the singular profiles. -/
theorem weighted_minors {u v : ℝ → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y)
    (h : TP2 K) (hs : OverlapStrict K) :
    TP2 (fun x y => u x * K x y * v y) ∧ OverlapStrict (fun x y => u x * K x y * v y) := by
  constructor
  · intro x t y s hx hy
    convert mul_le_mul_of_nonneg_left (h x t y s hx hy)
      (mul_pos (mul_pos (hu x) (hu t)) (mul_pos (hv y) (hv s))).le using 1 <;> first | rfl | ring
  · intro x t y s hx hy
    convert mul_lt_mul_of_pos_left (hs x t y s hx hy)
      (mul_pos (mul_pos (hu x) (hu t)) (mul_pos (hv y) (hv s))) using 1 <;> first | rfl | ring

end HlsLean.Hardy
