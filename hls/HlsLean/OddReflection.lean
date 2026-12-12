import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Hyperplane reflections, the half-space operator, and the translation span. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace HlsLean.OddReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection across the hyperplane perpendicular to e. -/
def σ (e : E) : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ e)ᗮ

@[simp] theorem reflect_twice (e x : E) : σ e (σ e x) = x :=
  Submodule.reflection_reflection _ _

@[simp] theorem reflect_normal (e : E) : σ e e = -e :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem reflect_coord (e x : E) : ⟪e, σ e x⟫ = -⟪e, x⟫ := by
  have h := (σ e).inner_map_map e x
  rw [reflect_normal, inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

def half (e : E) : Set E := {x | 0 < ⟪e, x⟫}
def evenPart (e : E) (f : E → ℝ) (x : E) := (f x + f (σ e x)) / 2
def oddPart (e : E) (f : E → ℝ) (x : E) := (f x - f (σ e x)) / 2

theorem even_add_odd (e : E) (f : E → ℝ) : evenPart e f + oddPart e f = f := by
  funext x
  simp only [Pi.add_apply, evenPart, oddPart]
  ring

theorem even_reflect (e : E) (f : E → ℝ) (x : E) :
    evenPart e f (σ e x) = evenPart e f x := by simp [evenPart, add_comm]

theorem odd_reflect (e : E) (f : E → ℝ) (x : E) :
    oddPart e f (σ e x) = -oddPart e f x := by
  simp only [oddPart, reflect_twice]
  ring

theorem closer {e x y : E} (hx : x ∈ half e) (hy : y ∈ half e) :
    ‖x - y‖ < ‖x - σ e y‖ := by
  change 0 < ⟪e, x⟫ at hx
  change 0 < ⟪e, y⟫ at hy
  have he : e ≠ 0 := by intro h; simp [h] at hx
  have h₁ : 0 < ⟪x, e⟫ := by rw [real_inner_comm]; exact hx
  have h₂ : 0 < ⟪e, y⟫ / ‖e‖ ^ 2 * ⟪x, e⟫ :=
    mul_pos (div_pos hy (pow_pos (norm_pos_iff.mpr he) _)) h₁
  have key : ⟪x, σ e y⟫ < ⟪x, y⟫ := by
    rw [σ, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
        inner_neg_right, inner_sub_right, two_smul ℕ, inner_add_right, real_inner_smul_right]
    change -(⟪e, y⟫ / ‖e‖ ^ 2 * ⟪x, e⟫ + ⟪e, y⟫ / ‖e‖ ^ 2 * ⟪x, e⟫ - ⟪x, y⟫) < ⟪x, y⟫
    linarith
  have hsq : ‖x - y‖ ^ 2 < ‖x - σ e y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, (σ e).norm_map]
    linarith
  exact lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)

def riesz (l : ℝ) (x y : E) := ‖x - y‖ ^ (-l)
def difference (l : ℝ) (e x y : E) := riesz l x y - riesz l x (σ e y)

/-- Real powers are totalized at zero. The diagonal is discarded for the
    integral operator, as required for a singular Riesz kernel. -/
theorem kernel_pos {l : ℝ} (hl : 0 < l) {e x y : E}
    (hx : x ∈ half e) (hy : y ∈ half e) (hxy : x ≠ y) : 0 < difference l e x y :=
  sub_pos.mpr (Real.rpow_lt_rpow_of_neg (norm_sub_pos_iff.mpr hxy)
    (closer hx hy) (neg_lt_zero.mpr hl))

/-- The extended kernel, including its pole on the diagonal. -/
def extendedRiesz (l : ℝ) (x y : E) : ℝ≥0∞ :=
  open Classical in if x = y then ⊤ else ENNReal.ofReal (riesz l x y)

theorem extended_kernel_pos {l : ℝ} (hl : 0 < l) {e x y : E}
    (hx : x ∈ half e) (hy : y ∈ half e) :
    0 < extendedRiesz l x y - extendedRiesz l x (σ e y) := by
  have hσ : x ≠ σ e y := norm_sub_pos_iff.mp ((norm_nonneg _).trans_lt (closer hx hy))
  rw [tsub_pos_iff_lt, extendedRiesz, extendedRiesz, ite_eq_right hσ]
  split
  · exact ENNReal.ofReal_lt_top
  · rename_i hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos
      (norm_sub_pos_iff.mpr hxy) _)).mpr (sub_pos.mp (kernel_pos hl hx hy hxy))

theorem coordinate_kernel_pos {n : ℕ} (i : Fin n) {l : ℝ} (hl : 0 < l)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : 0 < x i) (hy : 0 < y i) (hxy : x ≠ y) :
    0 < difference l (EuclideanSpace.single i 1) x y := by
  apply kernel_pos hl _ _ hxy
  · simpa [half, EuclideanSpace.inner_single_left] using hx
  · simpa [half, EuclideanSpace.inner_single_left] using hy

/-- Reflection in the perpendicular bisector carries either point of a sphere
    to the other. Coordinate symmetries alone would not suffice. -/
theorem invariant_radial (f : E → ℝ) (h : ∀ e, e ≠ 0 → ∀ x, f (σ e x) = f x)
    {x y : E} (hxy : ‖x‖ = ‖y‖) : f x = f y := by
  by_cases he : x = y
  · rw [he]
  have hr : σ (x - y) x = y := Submodule.reflection_sub hxy
  exact (h (x - y) (sub_ne_zero.mpr he) x).symm.trans (congrArg f hr)

/-- The negative directional derivative of a radial profile with radial
    derivative D. Only positive radii are tested. -/
def translation (D : ℝ → ℝ) (e x : E) := -D ‖x‖ / ‖x‖ * ⟪e, x⟫

theorem translation_pos {D : ℝ → ℝ} (hd : ∀ r, 0 < r → D r < 0)
    {e x : E} (hx : x ∈ half e) : 0 < translation D e x := by
  have hx' : x ≠ 0 := by intro h; simp [h, half] at hx
  have hp := norm_pos_iff.mpr hx'
  exact mul_pos (div_pos (neg_pos.mpr (hd _ hp)) hp) hx

/-- Interpret the translation formula as an actual derivative along a line. -/
theorem radial_deriv {u : ℝ → ℝ} {D : ℝ} {x : E} (hx : x ≠ 0)
    (hu : HasDerivAt u D ‖x‖) (e : E) :
    HasDerivAt (fun t : ℝ => u ‖x + t • e‖) (D / ‖x‖ * ⟪e, x⟫) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa only [zero_add, one_smul] using! (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const e)
  have hn := h.norm_sq.sqrt (by simp [hx])
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at hn
  rw [real_inner_comm] at hn
  have hu' : HasDerivAt u D ‖x + (0 : ℝ) • e‖ := by simpa using hu
  have ht := hu'.comp (0 : ℝ) hn
  rw [show D / ‖x‖ * ⟪e, x⟫ = D * (2 * ⟪e, x⟫ / (2 * ‖x‖)) by ring]
  exact ht

theorem negative_deriv_pos {u : ℝ → ℝ} {D : ℝ} {x e : E} (hx : x ∈ half e)
    (hu : HasDerivAt u D ‖x‖) (hd : D < 0) :
    0 < -deriv (fun t : ℝ => u ‖x + t • e‖) 0 := by
  have hn : x ≠ 0 := by intro h; simp [h, half] at hx
  rw [(radial_deriv hn hu e).deriv, ← neg_mul, ← neg_div]
  exact mul_pos (div_pos (neg_pos.mpr hd) (norm_pos_iff.mpr hn)) hx

theorem translation_odd (D : ℝ → ℝ) (e x : E) :
    translation D e (σ e x) = -translation D e x := by
  rw [translation, translation, (σ e).norm_map, reflect_coord, mul_neg]

section Integral
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem half_measurable (e : E) : MeasurableSet (half e) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem kernel_pos_ae [NullSingletonClass μ] {l : ℝ} (hl : 0 < l) {e x : E}
    (hx : x ∈ half e) : ∀ᵐ y ∂μ.restrict (half e), 0 < difference l e x y := by
  filter_upwards [ae_restrict_mem (half_measurable e), (μ.restrict (half e)).ae_ne x]
    with y hy hxy
  exact kernel_pos hl hx hy hxy.symm

/-- Split the integral by indicators. The fixed hyperplane needs no null-set
    hypothesis here because the integrand vanishes there. -/
theorem split_integral {e : E} (hm : MeasurePreserving (σ e) μ μ)
    {f : E → ℝ} (hi : Integrable f μ) (hz : ∀ y, ⟪e, y⟫ = 0 → f y = 0) :
    (∫ y, f y ∂μ) = ∫ y in half e, f y + f (σ e y) ∂μ := by
  have emb := (σ e).toHomeomorph.isClosedEmbedding.measurableEmbedding
  let g := (half e).indicator f
  have hg : Integrable g μ := hi.indicator (half_measurable e)
  let q := (half e).indicator (f ∘ σ e)
  have hc : Integrable (fun y => f (σ e y)) μ := hm.integrable_comp_of_integrable hi
  have hq : Integrable q μ := hc.indicator (half_measurable e)
  have hs : f = g + q ∘ σ e := by
    funext y
    rcases lt_trichotomy 0 ⟪e, y⟫ with h | h | h
    · have h' : ¬0 < -⟪e, y⟫ := not_lt.mpr (neg_nonpos.mpr h.le)
      simp [g, q, indicator, half, reflect_coord, h, h']
    · simp [g, q, indicator, half, reflect_coord, ← h, hz y h.symm]
    · simp [g, q, indicator, half, reflect_coord, h.not_gt, neg_pos.mpr h]
  calc
    _ = ∫ y, (g + q ∘ σ e) y ∂μ := congrArg (fun u : E → ℝ => ∫ y, u y ∂μ) hs
    _ = (∫ y, g y ∂μ) + ∫ y, q (σ e y) ∂μ :=
      integral_add hg (hm.integrable_comp_of_integrable hq)
    _ = _ := by
      rw [hm.integral_comp emb q, integral_add hi.integrableOn hc.integrableOn]
      exact congrArg₂ (· + ·) (integral_indicator (half_measurable e))
        (integral_indicator (half_measurable e))

theorem odd_reduction {e : E} (hm : MeasurePreserving (σ e) μ μ)
    {f : E → ℝ} (ho : ∀ y, f (σ e y) = -f y) (l : ℝ) (x : E)
    (hi : Integrable (fun y => riesz l x y * f y) μ) :
    (∫ y, riesz l x y * f y ∂μ) = ∫ y in half e, difference l e x y * f y ∂μ := by
  have hz (y : E) (hy : ⟪e, y⟫ = 0) : riesz l x y * f y = 0 := by
    have he : σ e y = y := Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy)
    have hh := ho y
    rw [he] at hh
    rw [show f y = 0 by linarith, mul_zero]
  rw [split_integral hm hi hz]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [ho, difference]; ring

theorem integral_positive {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {K f : α → ℝ} (hk : ∀ᵐ y ∂ν, 0 < K y) (hf : 0 ≤ᵐ[ν] f)
    (hn : ¬ f =ᵐ[ν] 0) (hi : Integrable (fun y => K y * f y) ν) :
    0 < ∫ y, K y * f y ∂ν := by
  have h : 0 ≤ᵐ[ν] fun y => K y * f y :=
    (hk.and hf).mono fun _ hy => mul_nonneg hy.1.le hy.2
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) fun he => hn ?_
  filter_upwards [hk, (integral_eq_zero_iff_of_nonneg_ae h hi).mp he.symm] with y hy heq
  exact (mul_eq_zero.mp heq).resolve_left hy.ne'

theorem odd_operator_positive [NullSingletonClass μ] {e x : E} (hx : x ∈ half e)
    {l : ℝ} (hl : 0 < l) {f : E → ℝ}
    (hf : 0 ≤ᵐ[μ.restrict (half e)] f) (hn : ¬ f =ᵐ[μ.restrict (half e)] 0)
    (hi : IntegrableOn (fun y => difference l e x y * f y) (half e) μ) :
    0 < ∫ y in half e, difference l e x y * f y ∂μ :=
  integral_positive (kernel_pos_ae hl hx) hf hn hi

/-- Actual odd chamber kernel in the probability normalizations of the paper. -/
def conditional (l β γ mass : ℝ) (U V : E → ℝ) (e x y : E) :=
  mass / (U x * V y * ‖x‖ ^ β * ‖y‖ ^ γ) * difference l e x y

omit [MeasurableSpace E] [BorelSpace E] in
theorem conditional_pos {e x y : E} {l β γ mass : ℝ} {U V : E → ℝ}
    (hx : x ∈ half e) (hy : y ∈ half e) (hxy : x ≠ y)
    (hl : 0 < l) (hm : 0 < mass) (hu : 0 < U x) (hv : 0 < V y) :
    0 < conditional l β γ mass U V e x y := by
  have nx : x ≠ 0 := by intro h; simp [h, half] at hx
  have ny : y ≠ 0 := by intro h; simp [h, half] at hy
  exact mul_pos (div_pos hm (mul_pos (mul_pos (mul_pos hu hv)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr nx) _))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr ny) _))) (kernel_pos hl hx hy hxy)

/-- The scaled kernel of Cₑ Cₑ* is positive even though each real-valued
factor has a diagonal singularity. -/
theorem two_step_pos [NullSingletonClass μ] {e x z : E} {l β γ mass c : ℝ} {U V : E → ℝ}
    (hx : x ∈ half e) (hz : z ∈ half e) (hl : 0 < l) (hm : 0 < mass) (hc : 0 < c)
    (hu : ∀ y ∈ half e, 0 < U y) (hv : ∀ y ∈ half e, 0 < V y) (hh : μ (half e) ≠ 0)
    (hi : IntegrableOn (fun y => conditional l β γ mass U V e x y *
      conditional l β γ mass U V e z y) (half e) μ) :
    0 < c * ∫ y in half e, conditional l β γ mass U V e x y *
      conditional l β γ mass U V e z y ∂μ := by
  have ne : (ae (μ.restrict (half e))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hh)
  have pos (a : E) (ha : a ∈ half e) :
      ∀ᵐ y ∂μ.restrict (half e), 0 < conditional l β γ mass U V e a y := by
    filter_upwards [ae_restrict_mem (half_measurable e), (μ.restrict (half e)).ae_ne a]
      with y hy hn
    exact conditional_pos ha hy hn.symm hl hm (hu _ ha) (hv _ hy)
  apply mul_pos hc
  refine integral_positive (pos x hx) ((pos z hz).mono fun _ h => h.le) ?_ hi
  intro he
  obtain ⟨_,hp,h0⟩ := ((pos z hz).and he).exists
  exact hp.ne' h0

/-- Differentiating the HLS potential after reflection gives the integral
on the right. Strict positivity requires a nonzero nonnegative source
derivative, even if that derivative vanishes at some radii. -/
theorem reflected_derivative_pos [NullSingletonClass μ] {e x : E} (hx : x ∈ half e)
    {l : ℝ} (hl : 0 < l) {f u : E → ℝ}
    (hf : 0 ≤ᵐ[μ.restrict (half e)] f) (hn : ¬ f =ᵐ[μ.restrict (half e)] 0)
    (hi : IntegrableOn (fun y => difference l e x y * f y) (half e) μ)
    (derivative : -deriv (fun t : ℝ => u (x + t • e)) 0 =
      ∫ y in half e, difference l e x y * f y ∂μ) :
    0 < -deriv (fun t : ℝ => u (x + t • e)) 0 :=
  derivative.symm ▸ odd_operator_positive hx hl hf hn hi

/-- A strictly decreasing smooth radial source need only have a nonpositive
derivative pointwise. The mean value theorem finds a genuinely decreasing
radius, and continuity gives a nonzero restriction to the chamber. -/
theorem source_mode [Measure.IsOpenPosMeasure μ] {W D : ℝ → ℝ}
    (hw : StrictAntiOn W (Ioi 0)) (hd : ∀ r > 0, HasDerivAt W (D r) r)
    (hc : ContinuousOn D (Ioi 0)) {e : E} (he : e ≠ 0) :
    0 ≤ᵐ[μ.restrict (half e)] translation D e ∧
      ¬ translation D e =ᵐ[μ.restrict (half e)] 0 := by
  have hp (x : E) (hx : x ∈ half e) : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro hz
    simp [half, hz] at hx)
  constructor
  · filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
    have h : D ‖x‖ ≤ 0 := by
      rw [← (hd _ (hp x hx)).deriv, ← derivWithin_of_isOpen isOpen_Ioi
        (show ‖x‖ ∈ Ioi (0 : ℝ) from hp x hx)]
      exact hw.antitoneOn.derivWithin_nonpos
    exact mul_nonneg (div_nonneg (neg_nonneg.mpr h) (norm_nonneg _)) (le_of_lt hx)
  · intro zero
    have ht : ContinuousOn (translation D e) (half e) := by
      have h : ContinuousOn (fun x => D ‖x‖) (half e) :=
        hc.comp continuous_norm.continuousOn (fun x hx => hp x hx)
      exact (h.neg.div continuous_norm.continuousOn (fun x hx => (hp x hx).ne')).mul
        (continuous_const.inner continuous_id).continuousOn
    have hzero := Measure.eqOn_open_of_ae_eq zero
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)) ht continuousOn_const
    have h₁ : (0 : ℝ) < 1 := zero_lt_one
    have h₂ : (1 : ℝ) < 2 := one_lt_two
    obtain ⟨r,hr,heq⟩ := exists_hasDerivAt_eq_slope W D h₂
      (fun x hx => (hd _ (h₁.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd _ (h₁.trans hx.1))
    have hneg : D r < 0 := heq.trans_lt (div_neg_of_neg_of_pos
      (sub_neg.mpr (hw h₁ (h₁.trans h₂) h₂)) (sub_pos.mpr h₂))
    let y := (r / ‖e‖) • e
    have he' := norm_pos_iff.mpr he
    have hr' := h₁.trans hr.1
    have hy : y ∈ half e := by
      change 0 < ⟪e, (r / ‖e‖) • e⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_pos (div_pos hr' he') (pow_pos he' _)
    have hy' : ‖y‖ = r := by
      rw [show y = (r / ‖e‖) • e from rfl, norm_smul,
        Real.norm_of_nonneg (div_pos hr' he').le, div_mul_cancel₀ _ he'.ne']
    have pos : 0 < translation D e y := by
      unfold translation
      rw [hy']
      exact mul_pos (div_pos (neg_pos.mpr hneg) hr') hy
    exact pos.ne' (hzero hy)

/-- In particular, transferring the derivative to a C¹ strictly decreasing
radial source gives pointwise strictness of the potential's translation. -/
theorem potential_mode [Measure.IsOpenPosMeasure μ] [NullSingletonClass μ]
    {e x : E} (hx : x ∈ half e) {l : ℝ} (hl : 0 < l)
    {W D : ℝ → ℝ} {u : E → ℝ} (hw : StrictAntiOn W (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt W (D r) r) (hc : ContinuousOn D (Ioi 0))
    (hi : IntegrableOn (fun y => difference l e x y * translation D e y) (half e) μ)
    (derivative : -deriv (fun t : ℝ => u (x + t • e)) 0 =
      ∫ y in half e, difference l e x y * translation D e y ∂μ) :
    0 < -deriv (fun t : ℝ => u (x + t • e)) 0 := by
  have he : e ≠ 0 := by intro h; simp [h, half] at hx
  obtain ⟨h,h'⟩ := source_mode (μ := μ) hw hd hc he
  exact reflected_derivative_pos hx hl h h' hi derivative

end Integral


/-! The Perron argument on an odd chamber. We only need integration against
    the translation eigenfunction, not a spectral theorem for this step. -/
section Perron
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

def applyK (ν : Measure α) (K : α → α → ℝ) (f : α → ℝ) (x : α) :=
  ∫ y, K x y * f y ∂ν

/-- A.e. operator and Fubini data for one test vector. The balance identity
    is pairing the absolute value with the adjoint eigenfunction w. -/
structure RowData (ν : Measure α) (K : α → α → ℝ) (w f : α → ℝ) : Prop where
  row : ∀ᵐ x ∂ν, Integrable (fun y => K x y * f y) ν
  fixed : applyK ν K f =ᵐ[ν] f
  weighted : Integrable (fun x => w x * f x) ν
  weightedAbs : Integrable (fun x => w x * |f x|) ν
  imageAbs : Integrable (fun x => w x * applyK ν K (fun y => |f y|) x) ν
  adjoint : applyK ν (flip K) w =ᵐ[ν] w
  transfer : (∫ x, w x * applyK ν K (fun y => |f y|) x ∂ν) =
    ∫ x, applyK ν (flip K) w x * |f x| ∂ν

theorem RowData.balance {K : α → α → ℝ} {w f : α → ℝ} (d : RowData ν K w f) :
    (∫ x, w x * applyK ν K (fun y => |f y|) x ∂ν) = ∫ x, w x * |f x| ∂ν := by
  rw [d.transfer]
  exact integral_congr_ae (d.adjoint.mono fun _ h => congrArg (· * _) h)

private theorem both_signs {w f : α → ℝ} (hw : ∀ᵐ x ∂ν, 0 < w x)
    (hi : Integrable (fun x => w x * f x) ν)
    (hm : (∫ x, w x * f x ∂ν) = 0) (hn : ¬ f =ᵐ[ν] 0) :
    (¬ (fun x => |f x| + f x) =ᵐ[ν] 0) ∧ (¬ (fun x => |f x| - f x) =ᵐ[ν] 0) := by
  constructor
  · intro he
    have hf : 0 ≤ᵐ[ν] -f := by
      filter_upwards [he] with x hx
      change |f x| + f x = 0 at hx
      change 0 ≤ -f x
      linarith [abs_nonneg (f x)]
    have hne : ¬ -f =ᵐ[ν] 0 := by
      intro hh
      exact hn (hh.mono fun x hx => neg_eq_zero.mp hx)
    have h := integral_positive hw hf hne (by simp only [Pi.neg_apply, mul_neg]; exact hi.neg)
    simp only [Pi.neg_apply, mul_neg, integral_neg, hm, neg_zero, lt_self_iff_false] at h
  · intro he
    have hf : 0 ≤ᵐ[ν] f := by
      filter_upwards [he] with x hx
      change |f x| - f x = 0 at hx
      change 0 ≤ f x
      linarith [abs_nonneg (f x)]
    exact (integral_positive hw hf hn hi).ne' hm

/-- Strict positivity forces a fixed vector orthogonal to w to vanish. -/
theorem no_orthogonal_fixed {K : α → α → ℝ} {w f : α → ℝ}
    (hk : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 < K x y) (hw : ∀ᵐ x ∂ν, 0 < w x)
    (data : RowData ν K w f) (hm : (∫ x, w x * f x ∂ν) = 0) :
    f =ᵐ[ν] 0 := by
  by_contra hn
  obtain ⟨hp, hm'⟩ := both_signs hw data.weighted hm hn
  have strict : ∀ᵐ x ∂ν, w x * |f x| < w x * applyK ν K (fun y => |f y|) x := by
    filter_upwards [hk, hw, data.row, data.fixed] with x hx hwx hi he
    have hi' : Integrable (fun y => K x y * |f y|) ν := by
      refine hi.abs.congr ?_
      filter_upwards [hx] with y hy
      simp [abs_mul, abs_of_pos hy]
    have hi₁ : Integrable (fun y => K x y * (|f y| + f y)) ν := by
      simp only [mul_add]; exact hi'.add hi
    have hi₂ : Integrable (fun y => K x y * (|f y| - f y)) ν := by
      simp only [mul_sub]; exact hi'.sub hi
    have h₁ := integral_positive hx (f := fun y => |f y| + f y)
      (Eventually.of_forall fun y => by
        change 0 ≤ |f y| + f y
        linarith [neg_le_abs (f y)]) hp hi₁
    have h₂ := integral_positive hx (f := fun y => |f y| - f y)
      (Eventually.of_forall fun y => sub_nonneg.mpr (le_abs_self (f y))) hm' hi₂
    simp only [mul_add, integral_add hi' hi] at h₁
    simp only [mul_sub, integral_sub hi' hi] at h₂
    unfold applyK at he ⊢
    apply mul_lt_mul_of_pos_left _ hwx
    rw [abs_lt]
    constructor <;> linarith
  have heq := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[ν] fun x => w x * applyK ν K (fun y => |f y|) x - w x * |f x| from
      strict.mono fun _ h => (sub_pos.mpr h).le)
    (data.imageAbs.sub data.weightedAbs)).mp
    (by rw [integral_sub data.imageAbs data.weightedAbs, data.balance, sub_self])
  apply hn
  filter_upwards [strict, heq] with x hx hx'
  exact False.elim ((sub_pos.mpr hx).ne' hx')

end Perron

section Weighted
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- Strict part of (ang1-id), also when one of the two weights is zero. -/
theorem score_strict {β γ b B p y x : ℝ} (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (hs : 0 < β + γ) (h : 0 < b) (h' : 0 < B)
    (he : x = β * b + (p * y + γ * B)) : p * y < x := by
  rcases hb.eq_or_lt with hz | hp
  · have hg' : 0 < γ := by linarith
    linarith [mul_pos hg' h', mul_nonneg hb h.le]
  · linarith [mul_pos hp h, mul_nonneg hg h'.le]

/-- Row form of the weighted Schur estimate, by integrating a square.
The auxiliary functions need not belong to L². -/
theorem schur_row {k Y K : α → ℝ} {Q X : ℝ}
    (hK : ∀ᵐ y ∂ν, 0 < K y) (hY : ∀ᵐ y ∂ν, 0 < Y y)
    (hk : Integrable (fun y => K y * k y) ν)
    (hy : Integrable (fun y => K y * Y y) ν)
    (hr : Integrable (fun y => K y * (k y ^ 2 / Y y)) ν)
    (hQ : 0 < Q) (hx : 0 < X) (dom : Q * (∫ y, K y * Y y ∂ν) ≤ X) :
    Q * (∫ y, K y * k y ∂ν) ^ 2 ≤ X * ∫ y, K y * (k y ^ 2 / Y y) ∂ν := by
  let u := ∫ y, K y * k y ∂ν
  let a := Q * u / X
  have hp : ∀ᵐ y ∂ν, (2*a) * (K y * k y) - a^2 * (K y * Y y) ≤
      K y * (k y ^ 2 / Y y) := by
    filter_upwards [hK, hY] with y hy' hY'
    rw [← mul_div_assoc (K y), le_div_iff₀ hY']
    nlinarith only [mul_nonneg hy'.le (sq_nonneg (k y - a * Y y))]
  have hl := integral_mono_ae ((hk.const_mul (2*a)).sub (hy.const_mul (a^2))) hr hp
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (hk.const_mul (2*a)) (hy.const_mul (a^2)),
    integral_const_mul, integral_const_mul] at hl
  have he : X * a = Q * u := mul_div_cancel₀ _ hx.ne'
  have e : Q * (Q * u ^ 2) =
      X * (Q * (2 * a * u) - a ^ 2 * X) := by
    linear_combination (X * a - Q * u) * he
  apply le_of_mul_le_mul_left _ hQ
  change Q * (Q * u ^ 2) ≤ _
  rw [e, mul_left_comm Q X]
  apply mul_le_mul_of_nonneg_left _ hx.le
  change 2 * a * u - _ ≤ _ at hl
  linarith only [mul_le_mul_of_nonneg_left hl hQ.le,
    mul_le_mul_of_nonneg_left dom (sq_nonneg a)]

/-- Chamber data before the Schur estimate. The transfer is Tonelli for
X(x) K(x,y) k(y)² / Y(y), with the right integral finite. -/
structure ScoreData (μ ν : Measure α) (P Q β γ : ℝ) (K : α → α → ℝ)
    (X Y b k : α → ℝ) : Prop where
  kernel : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y
  xp : ∀ᵐ x ∂μ, 0 < X x
  yp : ∀ᵐ y ∂ν, 0 < Y y
  left : ∀ᵐ x ∂μ, 0 < b x ∧ 0 < applyK ν K b x ∧
    X x = β * b x + (Q * applyK ν K Y x + γ * applyK ν K b x)
  right : ∀ᵐ y ∂ν, 0 < b y ∧ 0 < applyK μ (flip K) b y ∧
    Y y = γ * b y + (P * applyK μ (flip K) X y + β * applyK μ (flip K) b y)
  row : ∀ᵐ x ∂μ, Integrable (fun y => K x y * k y) ν ∧
    Integrable (fun y => K x y * Y y) ν ∧
    Integrable (fun y => K x y * (k y ^ 2 / Y y)) ν
  sq : Integrable (fun y => k y ^ 2) ν
  image : Integrable (fun x => applyK ν K k x ^ 2) μ
  lhs : Integrable (fun x => X x * applyK ν K (fun y => k y ^ 2 / Y y) x) μ
  rhs : Integrable (fun y => applyK μ (flip K) X y * (k y ^ 2 / Y y)) ν
  transfer : (∫ x, X x * applyK ν K (fun y => k y ^ 2 / Y y) x ∂μ) =
    ∫ y, applyK μ (flip K) X y * (k y ^ 2 / Y y) ∂ν

theorem weighted_gap {P Q β γ : ℝ} {K : α → α → ℝ} {X Y b k : α → ℝ}
    (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : 0 < β + γ)
    (d : ScoreData μ ν P Q β γ K X Y b k) (hn : ¬ k =ᵐ[ν] 0) :
    P * Q * (∫ x, applyK ν K k x ^ 2 ∂μ) < ∫ y, k y ^ 2 ∂ν := by
  have upper : Q * (∫ x, applyK ν K k x ^ 2 ∂μ) ≤
      ∫ x, X x * applyK ν K (fun y => k y ^ 2 / Y y) x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (d.image.const_mul Q) d.lhs
    filter_upwards [d.kernel, d.xp, d.left, d.row] with x hK hx hl hr
    exact schur_row hK d.yp hr.1 hr.2.1 hr.2.2 hq hx
      (score_strict hb hg hs hl.1 hl.2.1 hl.2.2).le
  rw [d.transfer] at upper
  rw [mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper hp.le) ?_
  let g := fun y => applyK μ (flip K) X y * (k y ^ 2 / Y y)
  have less : ∀ᵐ y ∂ν, P * g y ≤ k y ^ 2 ∧ (P * g y = k y ^ 2 → k y = 0) := by
    filter_upwards [d.yp, d.right] with y hy hr
    have h := score_strict hg hb (add_comm β γ ▸ hs) hr.1 hr.2.1 hr.2.2
    by_cases hk : k y = 0
    · simp [g, hk]
    have lt : P * g y < k y ^ 2 := by
      unfold g
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right h (div_pos (sq_pos_of_ne_zero hk) hy)).trans_eq
        (mul_div_cancel₀ _ hy.ne')
    exact ⟨lt.le, fun he => (lt.ne he).elim⟩
  rw [← integral_const_mul]
  refine lt_of_le_of_ne (integral_mono_ae (d.rhs.const_mul P) d.sq
    (less.mono fun _ h => h.1)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[ν] fun y => k y ^ 2 - P * g y from
      less.mono fun _ h => sub_nonneg.mpr h.1)
    (d.sq.sub (d.rhs.const_mul P))).mp
      (by rw [integral_sub d.sq (d.rhs.const_mul P), he, sub_self])
  apply hn
  filter_upwards [hz, less] with y hy h
  exact h.2 (sub_eq_zero.mp hy).symm

end Weighted

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Radial and purely nonradial vectors, in the Hilbert realization where
    functions are identified modulo null sets. -/
def Radial (R : E → H ≃ₗᵢ[ℝ] H) (v : H) : Prop := ∀ e, e ≠ 0 → R e v = v

def NonradialPart (R : E → H ≃ₗᵢ[ℝ] H) (v : H) : Prop :=
  ∀ w, Radial R w → ⟪v, w⟫ = 0

/-- Analytic realization of an odd left vector on a chamber. K is the
    kernel of the scaled two-step operator, w the restricted translation.
    Restriction of an odd vector is faithful, and pairing on one chamber
    gives half of the full inner product. -/
structure Chamber (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v t : H) where
  α : Type
  measurable : MeasurableSpace α
  ν : @Measure α measurable
  K : α → α → ℝ
  w : α → ℝ
  f : α → ℝ
  pos : letI := measurable; ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, 0 < K x y
  translation_pos : letI := measurable; ∀ᵐ x ∂ν, 0 < w x
  nontrivial : letI := measurable; ν ≠ 0
  sq : letI := measurable; Integrable (fun x => w x * w x) ν
  norm : letI := measurable; (∫ x, w x * w x ∂ν) = ⟪t, t⟫ / 2
  rows : letI := measurable; RowData ν K w f
  pairing : letI := measurable; (∫ x, w x * f x ∂ν) = ⟪t, v⟫ / 2
  faithful : letI := measurable; f =ᵐ[ν] 0 → v = 0

theorem Chamber.vanish {v t : H} (d : Chamber H v t) (h : ⟪t, v⟫ = 0) : v = 0 := by
  let _ := d.measurable
  apply d.faithful
  apply no_orthogonal_fixed d.pos d.translation_pos d.rows
  rw [d.pairing, h, zero_div]

/-- The assumptions are invariant-subspace and integral-representation data.
    No simplicity, spectral gap or classification is assumed. -/
structure System (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  ker : Submodule ℝ H
  R : E → H ≃ₗᵢ[ℝ] H
  τ : E →ₗ[ℝ] H
  twice : ∀ e v, R e (R e v) = v
  invariant : ∀ e v, v ∈ ker → R e v ∈ ker
  derivative : ∀ e, τ e ∈ ker
  odd : ∀ e, R e (τ e) = -τ e
  chamber : ∀ e, e ≠ 0 → ∀ v, v ∈ ker → R e v = -v → Chamber H v (τ e)

variable (S : System E H)

/-- Faithful translation directions follow from a positive score on a
chamber of positive measure. -/
theorem translation_injective : Function.Injective S.τ := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro e he
  by_contra hn
  let d := S.chamber e hn (S.τ e) (S.derivative e) (S.odd e)
  let _ := d.measurable
  have ne : (ae d.ν).NeBot := ae_neBot.mpr d.nontrivial
  have nz : ¬ d.w =ᵐ[d.ν] 0 := by
    intro h
    obtain ⟨_,hp,hz⟩ := (d.translation_pos.and h).exists
    exact hp.ne' hz
  have pos := integral_positive d.translation_pos
    (d.translation_pos.mono fun _ h => h.le) nz d.sq
  exact pos.ne' (d.norm.trans (by rw [he, inner_zero_left, zero_div]))

/-- The odd eigenspace in any direction is the corresponding translation line. -/
theorem odd_unique {e : E} (he : e ≠ 0) {v : H} (hv : v ∈ S.ker)
    (ho : S.R e v = -v) : ∃ c : ℝ, v = c • S.τ e := by
  let c : ℝ := ⟪S.τ e, v⟫ / ⟪S.τ e, S.τ e⟫
  have hk := S.ker.sub_mem hv (S.ker.smul_mem c (S.derivative e))
  have h : S.R e (v - c • S.τ e) = -(v - c • S.τ e) := by
    rw [map_sub, map_smul, ho, S.odd, smul_neg, neg_sub_neg, neg_sub]
  refine ⟨c, sub_eq_zero.mp ((S.chamber e he _ hk h).vanish ?_)⟩
  rw [inner_sub_right, real_inner_smul_right]
  by_cases hz : S.τ e = 0
  · simp [hz]
  · have hn : ⟪S.τ e, S.τ e⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm

theorem radial_of_orthogonal {v : H} (hv : v ∈ S.ker)
    (h : ∀ e, ⟪S.τ e, v⟫ = 0) : Radial S.R v := by
  intro e he
  have hk := S.ker.sub_mem hv (S.invariant e v hv)
  have ho : S.R e (v - S.R e v) = -(v - S.R e v) := by
    rw [map_sub, S.twice, neg_sub]
  have hp := (S.R e).inner_map_map (S.τ e) v
  rw [S.odd, inner_neg_left, h e] at hp
  symm
  apply sub_eq_zero.mp
  apply (S.chamber e he _ hk ho).vanish
  rw [inner_sub_right, h e, neg_eq_zero.mp hp, sub_zero]

theorem radial_of_coordinates {n : ℕ} (A : System (EuclideanSpace ℝ (Fin n)) H)
    {v : H} (hv : v ∈ A.ker)
    (h : ∀ i, ⟪A.τ (EuclideanSpace.single i 1), v⟫ = 0) : Radial A.R v := by
  apply radial_of_orthogonal A hv
  intro e
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr e, map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left, EuclideanSpace.basisFun_apply, h,
    mul_zero, Finset.sum_const_zero]

variable [FiniteDimensional ℝ E]

/-- Subtract the projection onto the translations. Every reflection fixes
    the residual, including the two-ray case in dimension one. -/
theorem kernel_decomposition {v : H} (hv : v ∈ S.ker) :
    ∃ e : E, v - S.τ e ∈ S.ker ∧ Radial S.R (v - S.τ e) := by
  let M := LinearMap.range S.τ
  have hm : M.starProjection v ∈ M := M.starProjection_apply_mem v
  obtain ⟨e, he⟩ := hm
  have hk := S.ker.sub_mem hv (S.derivative e)
  refine ⟨e, hk, radial_of_orthogonal S hk ?_⟩
  intro a
  rw [he]
  exact (Submodule.mem_orthogonal _ _).mp (M.sub_starProjection_mem_orthogonal v)
    (S.τ a) ⟨a, rfl⟩

theorem nonradial_kernel {v : H} (hv : v ∈ S.ker) (hn : NonradialPart S.R v) :
    ∃ e : E, v = S.τ e := by
  obtain ⟨e, _, hr⟩ := kernel_decomposition S hv
  have ht : ⟪S.τ e, v - S.τ e⟫ = 0 := by
    by_cases he : e = 0
    · simp [he]
    have h := (S.R e).inner_map_map (S.τ e) (v - S.τ e)
    rw [S.odd, hr e he, inner_neg_left] at h
    linarith
  refine ⟨e, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  rw [inner_sub_left, hn _ hr, ht, sub_zero]

theorem translation_span {n : ℕ} (A : System (EuclideanSpace ℝ (Fin n)) H)
    {v : H} (hv : v ∈ A.ker) (hn : NonradialPart A.R v) :
    ∃ c : Fin n → ℝ, v = ∑ i, c i • A.τ (EuclideanSpace.single i 1) := by
  obtain ⟨e, he⟩ := nonradial_kernel A hv hn
  refine ⟨fun i => e i, ?_⟩
  have h : ∑ i, e i • EuclideanSpace.single i (1 : ℝ) = e :=
    by simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr e
  conv_lhs => rw [he, ← h, map_sum]
  simp only [map_smul]

/-- Identification of the radial eigenspace in a Hilbert realization. -/
structure DilationLine (M : Submodule ℝ H) (R : E → H ≃ₗᵢ[ℝ] H) (d : H) : Prop where
  nonzero : d ≠ 0
  mem : d ∈ M
  radial : Radial R d
  unique : ∀ v ∈ M, Radial R v → ∃ c : ℝ, v = c • d

/-- The linear map with columns given by translations and the dilation. -/
def modes (d : H) : E × ℝ →ₗ[ℝ] H :=
  S.τ.coprod (LinearMap.toSpanSingleton ℝ H d)

theorem full_kernel {d : H} (line : DilationLine S.ker S.R d)
    :
    S.ker = LinearMap.range (modes S d) ∧
    Module.finrank ℝ S.ker = Module.finrank ℝ E + 1 := by
  have eq : S.ker = LinearMap.range (modes S d) := by
    ext v
    constructor
    · intro hv
      obtain ⟨e, hk, hr⟩ := kernel_decomposition S hv
      obtain ⟨c, hc⟩ := line.unique _ hk hr
      exact ⟨(e, c), show S.τ e + c • d = v by rw [← hc, add_sub_cancel]⟩
    · rintro ⟨⟨e, c⟩, rfl⟩
      exact S.ker.add_mem (S.derivative e) (S.ker.smul_mem c line.mem)
  have inj : Function.Injective (modes S d) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨e, c⟩ h
    change S.τ e + c • d = 0 at h
    have he : e = 0 := by
      by_contra he
      have hr := congrArg (S.R e) h
      rw [map_zero, map_add, map_smul, S.odd, line.radial e he] at hr
      have hτ : S.τ e = 0 := by
        have h' := add_right_cancel (h.trans hr.symm)
        have h2 : (2 : ℝ) • S.τ e = 0 := by
          rw [two_smul]
          exact eq_neg_iff_add_eq_zero.mp h'
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      exact he (translation_injective S (hτ.trans (map_zero S.τ).symm))
    rw [he, map_zero, zero_add] at h
    exact Prod.ext he ((smul_eq_zero.mp h).resolve_right line.nonzero)
  refine ⟨eq, ?_⟩
  rw [eq, LinearMap.finrank_range_of_inj inj, Module.finrank_prod, Module.finrank_self]

/-- Chamber coordinates for a right vector, including the zero vector.
The two energies identify the input and its scaled image. -/
structure OddTest (P Q β γ input output : ℝ) where
  α : Type
  measurable : MeasurableSpace α
  μ : @Measure α measurable
  ν : @Measure α measurable
  K : α → α → ℝ
  X : α → ℝ
  Y : α → ℝ
  b : α → ℝ
  k : α → ℝ
  data : letI := measurable; ScoreData μ ν P Q β γ K X Y b k
  mass : letI := measurable; (∫ y, k y ^ 2 ∂ν) = input
  image : letI := measurable; P * Q * (∫ x, applyK ν K k x ^ 2 ∂μ) = output

theorem OddTest.strict {P Q β γ a b : ℝ} (d : OddTest P Q β γ a b)
    (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : 0 < β + γ)
    (ha : 0 < a) : b < a := by
  let _ := d.measurable
  have hn : ¬ d.k =ᵐ[d.ν] 0 := by
    intro he
    have hz : (∫ y, d.k y ^ 2 ∂d.ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with y hy
      simp only [hy, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)]
    exact ha.ne (hz.symm.trans d.mass)
  exact d.image.symm.trans_lt ((weighted_gap hp hq hb hg hs d.data hn).trans_eq d.mass)

/-- Apply strictness to a normalized maximizing vector (compact attainment). -/
theorem weighted_norm_gap {P Q β γ σ : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : 0 < β + γ)
    (d : OddTest P Q β γ 1 (P * Q * σ^2)) : Real.sqrt (P*Q) * σ < 1 := by
  have h : (Real.sqrt (P*Q) * σ) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hp hq).le]
    exact d.strict hp hq hb hg hs zero_lt_one
  nlinarith

structure WeightedSystem (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P Q β γ : ℝ) where
  ker : Submodule ℝ H
  R : E → H ≃ₗᵢ[ℝ] H
  twice : ∀ e v, R e (R e v) = v
  invariant : ∀ e v, v ∈ ker → R e v ∈ ker
  chamber : ∀ e, e ≠ 0 → ∀ v ∈ ker, R e v = -v →
    OddTest P Q β γ (‖v‖ ^ 2 / 2) (‖v‖ ^ 2 / 2)

variable {P Q β γ : ℝ} (W : WeightedSystem E H P Q β γ)

omit [FiniteDimensional ℝ E] in
theorem weighted_radial (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (hs : 0 < β + γ) {v : H} (hv : v ∈ W.ker) : Radial W.R v := by
  intro e he
  by_contra hne
  have ho : W.R e (v - W.R e v) = -(v - W.R e v) := by
    rw [map_sub, W.twice, neg_sub]
  let d := W.chamber e he _ (W.ker.sub_mem hv (W.invariant e v hv)) ho
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact (d.strict hp hq hb hg hs (half_pos (pow_pos hn _))).false

omit [FiniteDimensional ℝ E] in
theorem weighted_kernel (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (hs : 0 < β + γ) {d : H} (line : DilationLine W.ker W.R d) :
    W.ker = ℝ ∙ d ∧ Module.finrank ℝ W.ker = 1 := by
  have eq : W.ker = ℝ ∙ d := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr line.mem))
    intro v hv
    obtain ⟨c, hc⟩ := line.unique v hv (weighted_radial W hp hq hb hg hs hv)
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  exact ⟨eq, by rw [eq, finrank_span_singleton line.nonzero]⟩

end Hilbert

section Physical
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The logarithmic score of a positive potential on its open chamber. -/
def score (U : F → ℝ) (e x : F) :=
  -deriv (fun t : ℝ => U (x + t • e)) 0 / U x

/-- Kernel of the left Gram operator scaled by PQ. -/
def gram (ν : Measure F) (l mass pq : ℝ) (U V : F → ℝ) (e x z : F) :=
  pq * ∫ y in half e, conditional l 0 0 mass U V e x y *
    conditional l 0 0 mass U V e z y ∂ν

/-- Build the chamber used by odd_unique from the unweighted Riesz
kernel and the differentiated potential. Both positivity inputs to the
Perron argument follow here. The derivative transfer and the L² realization
are separate analytic hypotheses. Integrability of the Gram kernel is
needed only almost everywhere, never on the diagonal. -/
def Chamber.of_potential {v t : H} {e : F} {μ ν ρ : Measure F}
    [NullSingletonClass ν] [NullSingletonClass ρ] [Measure.IsOpenPosMeasure ρ]
    {l mass pq : ℝ} {U V f : F → ℝ} {W D : ℝ → ℝ}
    (hl : 0 < l) (hm : 0 < mass) (hpq : 0 < pq)
    (hu : ∀ x ∈ half e, 0 < U x) (hv : ∀ y ∈ half e, 0 < V y)
    (hμ : μ (half e) ≠ 0) (hν : ν (half e) ≠ 0)
    (hw : StrictAntiOn W (Ioi 0)) (hd : ∀ r > 0, HasDerivAt W (D r) r)
    (hc : ContinuousOn D (Ioi 0))
    (diff : ∀ᵐ x ∂μ.restrict (half e),
      IntegrableOn (fun y => difference l e x y * translation D e y) (half e) ρ ∧
      -deriv (fun s : ℝ => U (x + s • e)) 0 =
        ∫ y in half e, difference l e x y * translation D e y ∂ρ)
    (product : ∀ᵐ x ∂μ.restrict (half e), ∀ᵐ z ∂μ.restrict (half e),
      IntegrableOn (fun y => conditional l 0 0 mass U V e x y *
        conditional l 0 0 mass U V e z y) (half e) ν)
    (hs : IntegrableOn (fun x => score U e x * score U e x) (half e) μ)
    (hn : (∫ x in half e, score U e x * score U e x ∂μ) = ⟪t,t⟫ / 2)
    (row : RowData (μ.restrict (half e)) (gram ν l mass pq U V e) (score U e) f)
    (pair : (∫ x in half e, score U e x * f x ∂μ) = ⟪t,v⟫ / 2)
    (faith : f =ᵐ[μ.restrict (half e)] 0 → v = 0) : Chamber H v t := by
  refine ⟨F, inferInstance, μ.restrict (half e), gram ν l mass pq U V e, score U e, f,
    ?_, ?_, mt Measure.restrict_eq_zero.mp hμ, hs, hn, row, pair, faith⟩
  · filter_upwards [ae_restrict_mem (half_measurable e), product] with x hx hi
    filter_upwards [ae_restrict_mem (half_measurable e), hi] with z hz h
    exact two_step_pos hx hz hl hm hpq hu hv hν h
  · filter_upwards [ae_restrict_mem (half_measurable e), diff] with x hx h
    exact div_pos (potential_mode hx hl hw hd hc h.1 h.2) (hu x hx)

end Physical

end HlsLean.OddReflection

