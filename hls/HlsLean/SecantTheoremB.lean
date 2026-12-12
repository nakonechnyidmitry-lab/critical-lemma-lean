import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Secants of critical powers, spectral continuation and matching of centers. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace HlsLean.Secant

/-- The physical-radius power secant, including the diagonal. -/
def d_m (m z w : ℝ) : ℝ :=
  m * ∫ t in Icc (0 : ℝ) 1, ((1 - t) * z + t * w) ^ (m - 1)

/-- Integrating the derivative after the affine substitution works even at zero
    endpoints for sublinear powers. There is no division by the secant length. -/
theorem d_m_identity {m : ℝ} (hm : 0 < m) (z w : ℝ) :
    d_m m z w * (z - w) = z ^ m - w ^ m := by
  have h := intervalIntegral.smul_integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (m - 1)) (w - z) z
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at h
  rw [integral_rpow (Or.inl (by linarith : -1 < m - 1)), sub_add_cancel] at h
  simp_rw [show ∀ t : ℝ, (w - z) * t + z = (1 - t) * z + t * w from fun t => by ring] at h
  rw [d_m, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have e := (eq_div_iff hm.ne').mp h
  linear_combination -e

theorem d_m_diag (m z : ℝ) : d_m m z z = m * z ^ (m - 1) := by
  simp [d_m, show ∀ t : ℝ, (1 - t) * z + t * z = z from fun t => by ring]

theorem d_m_one (z w : ℝ) : d_m 1 z w = 1 := by simp [d_m]

theorem d_m_pos {m z w : ℝ} (hm : 0 < m) (hz : 0 < z) (hw : 0 < w) :
    0 < d_m m z w := by
  have he := d_m_identity hm z w
  rcases lt_trichotomy z w with h | h | h
  · by_contra! hc
    exact (sub_neg.mpr (Real.rpow_lt_rpow hz.le h hm)).not_ge
      (he ▸ mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr h.le))
  · rw [h, d_m_diag]
    exact mul_pos hm (Real.rpow_pos_of_pos hw _)
  · exact pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr (Real.rpow_lt_rpow hw.le h hm))
      (sub_nonneg.mpr h.le)

theorem d_m_energy {m z w : ℝ} (hm : 0 < m) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    d_m m z w * (z - w) ^ 2 ≤ z ^ (m + 1) + w ^ (m + 1) := by
  rw [sq, ← mul_assoc, d_m_identity hm, Real.rpow_add_one' hz (by linarith : m + 1 ≠ 0),
    Real.rpow_add_one' hw (by linarith : m + 1 ≠ 0)]
  linarith only [mul_nonneg (Real.rpow_nonneg hz m) hw, mul_nonneg (Real.rpow_nonneg hw m) hz]

/-- Monotonicity of the multiplier in both entries, also on the axes. -/
theorem d_m_mono {m z w Z W : ℝ} (hm : 1 ≤ m) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hzZ : z ≤ Z) (hwW : w ≤ W) : d_m m z w ≤ d_m m Z W := by
  have hi (a b : ℝ) : IntegrableOn
      (fun t : ℝ => ((1 - t) * a + t * b) ^ (m - 1)) (Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => (1 - t) * a + t * b) := by fun_prop
    exact (hc.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hm))).continuousOn.integrableOn_Icc
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hm)
  refine setIntegral_mono_on (hi z w) (hi Z W) measurableSet_Icc ?_
  intro t ht
  have hn := sub_nonneg.mpr ht.2
  exact Real.rpow_le_rpow (add_nonneg (mul_nonneg hn hz) (mul_nonneg ht.1 hw))
    (add_le_add (mul_le_mul_of_nonneg_left hzZ hn) (mul_le_mul_of_nonneg_left hwW ht.1))
    (sub_nonneg.mpr hm)

theorem d_m_antitone {ι : Type*} [Preorder ι] {m : ℝ} (hm : 1 ≤ m)
    {u v : ι → ℝ} (hu : Antitone u) (hv : Antitone v)
    (pu : ∀ r, 0 ≤ u r) (pv : ∀ r, 0 ≤ v r) :
    Antitone (fun r => d_m m (u r) (v r)) :=
  fun _ s hrs => d_m_mono hm (pu s) (pv s) (hu hrs) (hv hrs)

/-- The third number bounds the entire remaining spectrum from above. -/
theorem second_persistence {s₁ s₂ s₃ : ℝ → ℝ}
    (h₁ : Continuous s₁) (h₂ : Continuous s₂) (h₃ : Continuous s₃)
    (gap : ∀ h, s₃ h < s₂ h ∧ s₂ h < s₁ h)
    (occurs : ∀ h, s₁ h = 1 ∨ s₂ h = 1 ∨ 1 ≤ s₃ h)
    (far : ∀ᶠ h in atTop, s₂ h = 1) : ∀ h, s₂ h = 1 := by
  have op : IsOpen {h | s₂ h = 1} := by
    have he : {h | s₂ h = 1} = {h | 1 < s₁ h} ∩ {h | s₃ h < 1} := by
      ext h
      change s₂ h = 1 ↔ 1 < s₁ h ∧ s₃ h < 1
      constructor
      · intro hx
        rw [← hx]
        exact (gap h).symm
      · rintro ⟨ht, hb⟩
        exact ((occurs h).resolve_left ht.ne').resolve_right hb.not_ge
    rw [he]
    exact (isOpen_lt continuous_const h₁).inter (isOpen_lt h₃ continuous_const)
  have hc : IsClopen {h | s₂ h = 1} := ⟨isClosed_eq h₂ continuous_const, op⟩
  intro h
  change h ∈ {h | s₂ h = 1}
  rw [hc.eq_univ far.exists]
  exact mem_univ _


/-- A positive dilation of a radial profile. We use constant extensions to negative
    radii so that profiles can be composed without subtype coercions. -/
def dilate (a h : ℝ) (u : ℝ → ℝ) (r : ℝ) := Real.exp (a * h) * u (Real.exp h * r)

def matchShift (a : ℝ) (u₀ u₁ : ℝ → ℝ) : ℝ := a⁻¹ * Real.log (u₀ 0 / u₁ 0)

theorem center_matching {a : ℝ} (ha : 0 < a) {u₀ u₁ : ℝ → ℝ}
    (p₀ : 0 < u₀ 0) (p₁ : 0 < u₁ 0) :
    dilate a (matchShift a u₀ u₁) u₁ 0 - u₀ 0 = 0 := by
  rw [dilate, matchShift, mul_zero, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
      Real.exp_log (div_pos p₀ p₁), div_mul_cancel₀ _ p₁.ne', sub_self]

theorem dilate_antitone {u : ℝ → ℝ} (hu : Antitone u) (a h : ℝ) :
    Antitone (dilate a h u) := fun _ _ hrs =>
  mul_le_mul_of_nonneg_left (hu (mul_le_mul_of_nonneg_left hrs (Real.exp_pos _).le))
    (Real.exp_pos _).le

theorem dilate_pos {u : ℝ → ℝ} (hu : ∀ r, 0 < u r) (a h r : ℝ) :
    0 < dilate a h u r := mul_pos (Real.exp_pos _) (hu _)

/-- The weighted differences are in the energy space, without comparing the
    two total energies. -/
theorem secant_integrable_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℝ} (hm : 0 < m) {u v : α → ℝ} (pu : ∀ᵐ r ∂μ, 0 < u r) (pv : ∀ᵐ r ∂μ, 0 < v r)
    (hu : Integrable (fun r => u r ^ (m + 1)) μ)
    (hv : Integrable (fun r => v r ^ (m + 1)) μ)
    (hmu : Measurable u) (hmv : Measurable v) :
    Integrable (fun r => d_m m (u r) (v r) * (u r - v r) ^ 2) μ := by
  have eq : (fun r => d_m m (u r) (v r) * (u r - v r) ^ 2) =
      (fun r => (u r ^ m - v r ^ m) * (u r - v r)) := by
    funext r
    rw [sq, ← mul_assoc, d_m_identity hm]
  refine (hu.add hv).mono' ?_ ?_
  · rw [eq]
    exact ((hmu.pow_const m |>.sub (hmv.pow_const m)).mul (hmu.sub hmv)).aestronglyMeasurable
  · filter_upwards [pu,pv] with r hr hs
    rw [Real.norm_of_nonneg (mul_nonneg (d_m_pos hm hr hs).le (sq_nonneg _))]
    exact d_m_energy hm hr.le hs.le

theorem secant_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℝ} (hm : 0 < m) {u v : α → ℝ} (pu : ∀ r, 0 < u r) (pv : ∀ r, 0 < v r)
    (hu : Integrable (fun r => u r ^ (m + 1)) μ)
    (hv : Integrable (fun r => v r ^ (m + 1)) μ)
    (hmu : Measurable u) (hmv : Measurable v) :
    Integrable (fun r => d_m m (u r) (v r) * (u r - v r) ^ 2) μ  :=
  secant_integrable_ae hm (Eventually.of_forall pu) (Eventually.of_forall pv) hu hv hmu hmv

abbrev Profile := ℝ → ℝ
abbrev Potential := Profile →ₗ[ℝ] Profile

/-- Multiplication by the square root on each side of the radial potential. -/
def weighted (T : Potential) (B A f : Profile) : Profile :=
  fun r => Real.sqrt (B r) * T (fun s => Real.sqrt (A s) * f s) r

def weight (m : ℝ) (u v : Profile) : Profile := fun r => d_m m (u r) (v r)
def vec (A u v : Profile) : Profile := fun r => Real.sqrt (A r) * (u r - v r)

/-- Subtraction in one equation. Interchanging the entries gives the adjoint equation. -/
theorem subtract_equation (T : Potential) (B : Profile) {m : ℝ} (hm : 0 < m)
    {u v : Profile} (pu : ∀ r, 0 < u r) (pv : ∀ r, 0 < v r) :
    weighted T B (weight m u v) (vec (weight m u v) u v) =
      vec B (T (fun r => u r ^ m)) (T (fun r => v r ^ m)) := by
  have he : (fun r => Real.sqrt (weight m u v r) * vec (weight m u v) u v r) =
      (fun r => u r ^ m) - (fun r => v r ^ m) := by
    funext r
    simp only [weight, vec, Pi.sub_apply, ← mul_assoc,
      Real.mul_self_sqrt (d_m_pos hm (pu r) (pv r)).le, d_m_identity hm]
  unfold weighted
  rw [he, map_sub]
  rfl

/-- The elementary part of the double-well argument. A translated positive C₀
    profile has opposite differences at the two centers. -/
theorem separated_sign {u₀ u₁ : Profile} (p₀ : 0 < u₀ 0) (p₁ : 0 < u₁ 0)
    (l₀ : Tendsto u₀ atBot (𝓝 0)) (l₁ : Tendsto u₁ atTop (𝓝 0)) :
    ∀ᶠ h in atTop, 0 < u₁ (-h + h) - u₀ (-h) ∧ u₁ (0 + h) - u₀ 0 < 0 := by
  filter_upwards [(l₀.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds p₁),
    l₁.eventually (gt_mem_nhds p₀)] with h ha hb
  rw [neg_add_cancel, zero_add]
  exact ⟨sub_pos.mpr ha, sub_neg.mpr hb⟩

/-- A function strictly monotone between the ends cannot have the same two limits. -/
theorem incompatible_limits {F : Profile} (h₀ : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hInf : Tendsto F atTop (𝓝 0))
    (h : StrictMonoOn F (Ioi 0) ∨ StrictAntiOn F (Ioi 0)) : False := by
  have aux {G : Profile} (l : Tendsto G (𝓝[>] 0) (𝓝 0)) (u : Tendsto G atTop (𝓝 0))
      (inc : StrictMonoOn G (Ioi 0)) : False := by
    have a : 0 ≤ G 1 := le_of_tendsto l (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx'
      exact (inc hx (show (0 : ℝ) < 1 from zero_lt_one) hx').le)
    have b : G 2 ≤ 0 := ge_of_tendsto u (by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      exact (inc (show 0 < (2 : ℝ) by norm_num) (lt_trans (by norm_num : (0 : ℝ) < 2) hx) hx).le)
    exact (inc (show 0 < (1 : ℝ) by norm_num) (show 0 < (2 : ℝ) by norm_num)
      (by norm_num)).not_ge (b.trans a)
  rcases h with h | h
  · exact aux h₀ hInf h
  · exact aux (G := fun r => -F r) (by simpa using h₀.neg) (by simpa using hInf.neg)
      (fun _ hx _ hy hxy => neg_lt_neg (h hx hy hxy))

theorem secant_swap {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    d_m m x y = d_m m y x := by
  by_cases h : x = y
  · rw [h]
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [d_m_identity hm]
  linear_combination d_m_identity hm y x

private theorem normalized_secant {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (hz' : z ≤ 1) :
    min 1 m * (1-z) ≤ 1-z^m ∧ 1-z^m ≤ max 1 m * (1-z) := by
  have h : -1 ≤ z-1 := by linarith
  rcases le_total m 1 with h₁ | h₁
  · have ha := rpow_one_add_le_one_add_mul_self h hm.le h₁
    have hb := Real.rpow_le_rpow_of_exponent_ge hz hz' h₁
    rw [Real.rpow_one] at hb
    rw [add_sub_cancel] at ha
    rw [min_eq_right h₁, max_eq_left h₁]
    constructor <;> linarith
  · have ha := one_add_mul_self_le_rpow_one_add h h₁
    have hb := Real.rpow_le_rpow_of_exponent_ge hz hz' h₁
    rw [Real.rpow_one] at hb
    rw [add_sub_cancel] at ha
    rw [min_eq_left h₁, max_eq_right h₁]
    constructor <;> linarith

private theorem secant_ordered {m x y : ℝ} (hm : 0 < m) (hy : 0 < y) (h : y ≤ x) :
    min 1 m * x^(m-1) ≤ d_m m x y ∧ d_m m x y ≤ max 1 m * x^(m-1) := by
  have hx := hy.trans_le h
  rcases h.eq_or_lt with he | h
  · rw [he, d_m_diag]
    exact ⟨mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.le _),
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)⟩
  obtain ⟨hl, hu⟩ := normalized_secant hm (div_pos hy hx) (div_le_one_of_le₀ h.le hx.le)
  have hp := Real.rpow_pos_of_pos hx m
  have eq : (1 - (y/x)^m) * x^m = d_m m x y * (x-y) := by
    rw [d_m_identity hm, Real.div_rpow hy.le hx.le, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have eq' (c : ℝ) : c * (1 - y/x) * x^m = c * x^(m-1) * (x-y) := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  rw [eq', eq] at hl'
  rw [eq', eq] at hu'
  exact ⟨le_of_mul_le_mul_right hl' (sub_pos.mpr h), le_of_mul_le_mul_right hu' (sub_pos.mpr h)⟩

/-- Sharp two-sided bound (secant-max), including the diagonal. -/
theorem secant_max {m x y : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) :
    min 1 m * (max x y)^(m-1) ≤ d_m m x y ∧
      d_m m x y ≤ max 1 m * (max x y)^(m-1) := by
  rcases le_total y x with h | h
  · rw [max_eq_left h]
    exact secant_ordered hm hy h
  · rw [max_eq_right h, secant_swap hm]
    exact secant_ordered hm hx h

/-- Strict convexity for the superlinear powers. At m=1 use d_m_one. -/
theorem convex_power {m : ℝ} (hm : 1 < m) :
    StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ m) := strictConvexOn_rpow hm

/-- On rows dominated by the first profile, the column bound uses the
*same* profile even if the second column is larger (Appendix A). -/
theorem sublinear_row {P Q u v U V : ℝ} (hp : 1 ≤ P) (hq : 0 < Q) (hq' : Q ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hU : 0 < U) (hV : 0 < V) (h : U ≤ u) :
    d_m P u U * d_m Q v V ≤ P * u^(P-1) * v^(Q-1) := by
  have hP := zero_lt_one.trans_le hp
  have a := (secant_max hP hu hU).2
  have b := (secant_max hq hv hV).2
  rw [max_eq_right hp, max_eq_left h] at a
  rw [max_eq_left hq', one_mul] at b
  exact mul_le_mul a (b.trans (Real.rpow_le_rpow_of_nonpos hv (le_max_left _ _)
    (sub_nonpos.mpr hq'))) (d_m_pos hq hv hV).le ((d_m_pos hP hu hU).le.trans a)

theorem sublinear_split {P Q u v U V : ℝ} (hp : 1 ≤ P) (hq : 0 < Q) (hq' : Q ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hU : 0 < U) (hV : 0 < V) :
    d_m P u U * d_m Q v V ≤
      if U ≤ u then P * u^(P-1) * v^(Q-1) else P * U^(P-1) * V^(Q-1) := by
  split
  · exact sublinear_row hp hq hq' hu hv hU hV ‹_›
  · rename_i h
    rw [secant_swap (zero_lt_one.trans_le hp), secant_swap hq v]
    exact sublinear_row hp hq hq' hU hV hu hv (le_of_not_ge h)

/-! ## Weighted radial equations in the renormalized variables X and Y -/

def factor (β r : ℝ) := r ^ (-β)
def physical (β : ℝ) (X : Profile) : Profile := fun r => factor β r * X r
def source (β m : ℝ) (X : Profile) : Profile := fun r => factor β r * physical β X r ^ m

def multiplier (β m : ℝ) (X Z : Profile) : Profile :=
  fun r => factor β r ^ 2 * d_m m (physical β X r) (physical β Z r)

def Decreasing (X : Profile) : Prop :=
  (∀ r, 0 < r → 0 < X r) ∧ AntitoneOn X (Ioi 0)

theorem Decreasing.shift {X : Profile} (hx : Decreasing X) (a h : ℝ) :
    Decreasing (dilate a h X) := by
  constructor
  · exact fun r hr => mul_pos (Real.exp_pos _) (hx.1 _ (mul_pos (Real.exp_pos _) hr))
  · intro r hr s hs h
    exact mul_le_mul_of_nonneg_left (hx.2 (mul_pos (Real.exp_pos _) (show 0 < r from hr))
      (mul_pos (Real.exp_pos _) (show 0 < s from hs))
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)) (Real.exp_pos _).le

theorem Decreasing.phys {X : Profile} {β : ℝ} (hx : Decreasing X) (hb : 0 ≤ β) :
    Decreasing (physical β X) := by
  constructor
  · exact fun r hr => mul_pos (Real.rpow_pos_of_pos hr _) (hx.1 _ hr)
  · intro r hr s hs h
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr h (neg_nonpos.mpr hb))
      (hx.2 hr hs h) (hx.1 _ hs).le (Real.rpow_pos_of_pos hr _).le

theorem multiplier_decreasing {X Z : Profile} {m β : ℝ}
    (hm : 1 ≤ m) (hb : 0 ≤ β) (hx : Decreasing X) (hz : Decreasing Z) :
    Decreasing (multiplier β m X Z) := by
  have h := hx.phys hb
  have k := hz.phys hb
  have hp := zero_lt_one.trans_le hm
  constructor
  · exact fun r hr => mul_pos (pow_pos (Real.rpow_pos_of_pos hr _) _)
      (d_m_pos hp (h.1 _ hr) (k.1 _ hr))
  · intro r hr s hs hrs
    exact mul_le_mul
      (pow_le_pow_left₀ (Real.rpow_pos_of_pos hs _).le
        (Real.rpow_le_rpow_of_nonpos hr hrs (neg_nonpos.mpr hb)) _)
      (d_m_mono hm (h.1 _ hs).le (k.1 _ hs).le (h.2 hr hs hrs) (k.2 hr hs hrs))
      (d_m_pos hp (h.1 _ hs) (k.1 _ hs)).le (sq_nonneg _)

theorem weighted_secant_identity {m : ℝ} (hm : 0 < m) (β : ℝ) (X Z : Profile) (r : ℝ) :
    multiplier β m X Z r * (X r - Z r) = source β m X r - source β m Z r := by
  unfold multiplier source
  rw [← mul_sub, ← d_m_identity hm]
  unfold physical
  ring

/-- Integrals are over positive radii. No extension of a Riesz potential
to a linear functional on all (possibly nonintegrable) functions is used. -/
structure RadialKernel where
  μ : Measure ℝ
  K : ℝ → ℝ → ℝ

def Equation (T : RadialKernel) (f X : Profile) : Prop :=
  ∀ r, 0 < r → IntegrableOn (fun s => T.K r s * f s) (Ioi 0) T.μ ∧
    X r = ∫ s in Ioi 0, T.K r s * f s ∂T.μ

def SingularEq (T : RadialKernel) (D H f g : Profile) : Prop :=
  ∀ r, 0 < r → f r = Real.sqrt (D r) *
    ∫ s in Ioi 0, T.K r s * (Real.sqrt (H s) * g s) ∂T.μ

theorem weighted_subtract {T : RadialKernel} {D X Z Y W : Profile} {m β : ℝ}
    (hm : 1 ≤ m) (hb : 0 ≤ β) (hy : Decreasing Y) (hw : Decreasing W)
    (hX : Equation T (source β m Y) X) (hZ : Equation T (source β m W) Z) :
    SingularEq T D (multiplier β m Y W) (vec D X Z) (vec (multiplier β m Y W) Y W) := by
  intro r hr
  unfold vec
  rw [(hX r hr).2, (hZ r hr).2, ← integral_sub (hX r hr).1 (hZ r hr).1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp := (multiplier_decreasing hm hb hy hw).1 t ht
  dsimp only
  rw [← mul_assoc (Real.sqrt _), Real.mul_self_sqrt hp.le,
    weighted_secant_identity (zero_lt_one.trans_le hm), mul_sub]

structure Parameters where
  T : RadialKernel
  P : ℝ
  Q : ℝ
  β : ℝ
  γ : ℝ
  A : ℝ
  B : ℝ
  p : 1 ≤ P
  q : 1 ≤ Q
  pq : 1 < P * Q
  beta : 0 ≤ β
  gamma : 0 ≤ γ
  a : 0 < A
  b : 0 < B

def cylinder (a : ℝ) (u : Profile) (t : ℝ) := Real.exp (a*t) * u (Real.exp t)

def Energy (μ : Measure ℝ) (β m : ℝ) (X : Profile) : Prop :=
  Measurable (physical β X) ∧
  IntegrableOn (fun r => physical β X r ^ (m+1)) (Ioi 0) μ

theorem vec_energy {μ : Measure ℝ} {X Z : Profile} {β m : ℝ}
    (hm : 1 ≤ m) (hb : 0 ≤ β) (hx : Decreasing X) (hz : Decreasing Z)
    (he : Energy μ β m X) (he' : Energy μ β m Z) :
    IntegrableOn (fun r => vec (multiplier β m X Z) X Z r ^ 2) (Ioi 0) μ := by
  have pos {Y : Profile} (hy : Decreasing Y) :
      ∀ᵐ r ∂μ.restrict (Ioi 0), 0 < physical β Y r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (hy.phys hb).1 r hr
  apply (secant_integrable_ae (zero_lt_one.trans_le hm) (pos hx) (pos hz)
    he.2 he'.2 he.1 he'.1).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [vec, mul_pow, Real.sq_sqrt ((multiplier_decreasing hm hb hx hz).1 r hr).le]
  unfold multiplier physical
  ring

/-- The scale covariance of the integral equations and tail bounds are
analytic inputs. X,Y denote the weighted potentials of the paper. -/
structure Solution (π : Parameters) where
  X : Profile
  Y : Profile
  x : Decreasing X
  y : Decreasing Y
  eqX : ∀ h, Equation π.T (source π.γ π.Q (dilate π.B h Y)) (dilate π.A h X)
  eqY : ∀ h, Equation π.T (source π.β π.P (dilate π.A h X)) (dilate π.B h Y)
  energyX : ∀ h, Energy π.T.μ π.β π.P (dilate π.A h X)
  energyY : ∀ h, Energy π.T.μ π.γ π.Q (dilate π.B h Y)
  bot : Tendsto (cylinder π.A X) atBot (𝓝 0)
  top : Tendsto (cylinder π.A X) atTop (𝓝 0)

@[simp] theorem dilate_zero (a : ℝ) (u : Profile) : dilate a 0 u = u := by
  ext r
  simp [dilate]

section Sliding
variable {π : Parameters}

def SameScale (z w : Solution π) (h : ℝ) : Prop :=
  EqOn (dilate π.A h w.X) z.X (Ioi 0) ∧ EqOn (dilate π.B h w.Y) z.Y (Ioi 0)

def leftWeight (z w : Solution π) (h : ℝ) := multiplier π.β π.P (dilate π.A h w.X) z.X
def rightWeight (z w : Solution π) (h : ℝ) := multiplier π.γ π.Q (dilate π.B h w.Y) z.Y
def leftVec (z w : Solution π) (h : ℝ) := vec (leftWeight z w h) (dilate π.A h w.X) z.X
def rightVec (z w : Solution π) (h : ℝ) := vec (rightWeight z w h) (dilate π.B h w.Y) z.Y

structure UnitPair (z w : Solution π) (h : ℝ) : Prop where
  left : SingularEq π.T (leftWeight z w h) (rightWeight z w h) (leftVec z w h) (rightVec z w h)
  right : SingularEq π.T (rightWeight z w h) (leftWeight z w h) (rightVec z w h) (leftVec z w h)
  left_energy : IntegrableOn (fun r => leftVec z w h r ^ 2) (Ioi 0) π.T.μ
  right_energy : IntegrableOn (fun r => rightVec z w h r ^ 2) (Ioi 0) π.T.μ
  nonzero : ¬ (EqOn (leftVec z w h) 0 (Ioi 0) ∧ EqOn (rightVec z w h) 0 (Ioi 0))

theorem weights (z w : Solution π) (h : ℝ) :
    Decreasing (leftWeight z w h) ∧ Decreasing (rightWeight z w h) :=
  ⟨multiplier_decreasing π.p π.beta (w.x.shift _ _) z.x,
    multiplier_decreasing π.q π.gamma (w.y.shift _ _) z.y⟩

theorem unit_pair {z w : Solution π} {h : ℝ} (hd : ¬ SameScale z w h) : UnitPair z w h := by
  refine ⟨weighted_subtract π.q π.gamma (w.y.shift _ _) z.y (w.eqX h)
    (by simpa using z.eqX 0), weighted_subtract π.p π.beta (w.x.shift _ _) z.x (w.eqY h)
    (by simpa using z.eqY 0),
    vec_energy π.p π.beta (w.x.shift _ _) z.x (w.energyX h) (by simpa using z.energyX 0),
    vec_energy π.q π.gamma (w.y.shift _ _) z.y (w.energyY h) (by simpa using z.energyY 0), ?_⟩
  rintro ⟨hL,hR⟩
  apply hd
  constructor
  · intro r hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hL hr)).resolve_left
      (Real.sqrt_pos.2 ((weights z w h).1.1 _ hr)).ne')
  · intro r hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hR hr)).resolve_left
      (Real.sqrt_pos.2 ((weights z w h).2.1 _ hr)).ne')

/-! ## Second-vector primitive and the finite center -/

def average (μ : Measure ℝ) (f : Profile) (r : ℝ) :=
  (μ.real (Iio r))⁻¹ * ∫ x in Iio r, f x ∂μ

/-- Oriented second vector f = ±d / X*. The annulus bound on the positive
first potential gives the majorant without any regularity of X* at zero. -/
structure SecondVector (d : Profile) where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  atomless : NullSingletonClass μ
  support : ∀ᵐ x ∂μ, 0 < x
  intervals : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)
  f : Profile
  mem : MemLp f 2 μ
  centered : (∫ x, f x ∂μ) = 0
  oriented : ∀ᵐ x ∂μ, 0 < f x - average μ f x
  majorant : ∃ C > 0, ∀ᵐ x ∂μ, x ≤ 1 → |f x| ≤ C * |d x|

def PrimitivePrinciple : Prop := ∀ {d : Profile} (v : SecondVector d),
  StrictMonoOn (average v.μ v.f) (Ioi 0) ∧ Tendsto (average v.μ v.f) atTop (𝓝 0)

theorem average_at_center {d : Profile} (v : SecondVector d)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (average v.μ v.f) (𝓝[>] 0) (𝓝 0) := by
  let _ := v.finite
  obtain ⟨C,hC,hb⟩ := v.majorant
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd (ε/2/C) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro r hr h
  rw [Real.dist_eq, sub_zero, abs_of_pos (show 0 < r from hr)] at h
  have bound : ∀ᵐ x ∂v.μ.restrict (Iio r), ‖v.f x‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_of_ae v.support, ae_restrict_of_ae hb,
      ae_restrict_mem measurableSet_Iio] with x hx hx' hxr
    have hxδ := hh (show x ∈ Ioi 0 from hx) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact (show x < r from hxr).trans (lt_min_iff.mp h).1)
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ hC, mul_comm _ C] at hxδ
    rw [Real.norm_eq_abs]
    exact (hx' ((show x < r from hxr).trans (lt_min_iff.mp h).2).le).trans hxδ.le
  have hi := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top v.μ (Iio r)) bound
  have hm : 0 < v.μ.real (Iio r) :=
    ENNReal.toReal_pos ((v.intervals 0 r le_rfl hr).trans_le (measure_mono Ioo_subset_Iio_self)).ne'
      (measure_lt_top _ _).ne
  rw [dist_zero_right, average, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hm.le)) ?_
  rw [mul_left_comm, inv_mul_cancel₀ hm.ne', mul_one]
  exact half_lt_self he

theorem second_cannot_match (hp : PrimitivePrinciple) {d : Profile} (v : SecondVector d)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) : False :=
  incompatible_limits (average_at_center v hd) (hp v).2 (.inl (hp v).1)

def Center (X : Profile) : Prop := 0 < X 0 ∧ Tendsto X (𝓝[>] 0) (𝓝 (X 0))

theorem center_limit {X Z : Profile} (hx : Center X) (hz : Center Z) (a h : ℝ) :
    Tendsto (dilate a h Z - X) (𝓝[>] 0) (𝓝 (dilate a h Z 0 - X 0)) := by
  have ht : Tendsto (fun r : ℝ => Real.exp h * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (continuous_const.mul continuous_id |>.tendsto (0 : ℝ)) :
        Tendsto (fun r => Real.exp h * r) (𝓝[>] 0) (𝓝 (Real.exp h * 0)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (Real.exp_pos _) (show 0 < r from hr)
  unfold dilate
  rw [mul_zero]
  exact ((hz.2.comp ht).const_mul _).sub hx.2

theorem match_limit {X Z : Profile} (hx : Center X) (hz : Center Z) {a : ℝ} (ha : 0 < a) :
    Tendsto (dilate a (matchShift a X Z) Z - X) (𝓝[>] 0) (𝓝 0) := by
  have h := center_limit hx hz a (matchShift a X Z)
  rwa [center_matching ha hx.1 hz.1] at h

theorem cylinder_shift (a h t : ℝ) (X : Profile) :
    cylinder a X (t+h) = Real.exp (a*t) * dilate a h X (Real.exp t) := by
  unfold cylinder dilate
  rw [mul_add, Real.exp_add, Real.exp_add, mul_comm (Real.exp t), mul_assoc]

theorem sign_change (z w : Solution π) : ∀ᶠ h in atTop,
    ∃ r > 0, ∃ s > 0, 0 < leftVec z w h r ∧ leftVec z w h s < 0 := by
  have pos (v : Solution π) : 0 < cylinder π.A v.X 0 :=
    mul_pos (Real.exp_pos _) (v.x.1 _ (Real.exp_pos _))
  filter_upwards [separated_sign (pos z) (pos w) z.bot w.top] with h hsign
  refine ⟨Real.exp (-h), Real.exp_pos _, Real.exp 0, Real.exp_pos _, ?_⟩
  have hp (r : ℝ) (hr : 0 < r) := Real.sqrt_pos.mpr ((weights z w h).1.1 r hr)
  have eq (t : ℝ) :
      cylinder π.A w.X (t+h) - cylinder π.A z.X t =
      Real.exp (π.A*t) * (dilate π.A h w.X (Real.exp t) - z.X (Real.exp t)) := by
    rw [cylinder_shift, mul_sub]
    rfl
  rw [eq, eq] at hsign
  exact ⟨mul_pos (hp _ (Real.exp_pos _)) (pos_of_mul_pos_right hsign.1 (Real.exp_pos _).le),
    mul_neg_of_pos_of_neg (hp _ (Real.exp_pos _))
      (neg_of_mul_neg_right hsign.2 (Real.exp_pos _).le)⟩

/-- Spectral inputs to the sliding argument. Occurrence and the sign rule
are used only on actual nonzero singular pairs. The third-value limit is
the norm splitting / Weyl input, separate from tracking the second value. -/
structure Spectrum (z w : Solution π) where
  s₁ : Profile
  s₂ : Profile
  s₃ : Profile
  c₁ : Continuous s₁
  c₂ : Continuous s₂
  c₃ : Continuous s₃
  occurs : ∀ h, UnitPair z w h → s₁ h = 1 ∨ s₂ h = 1 ∨ 1 ≤ s₃ h
  first : ∀ h, UnitPair z w h → s₁ h = 1 →
    ∀ r > 0, ∀ s > 0, 0 ≤ leftVec z w h r * leftVec z w h s
  split : ∃ L < 1, Tendsto s₃ atTop (𝓝 L)

def SecondModes {z w : Solution π} (S : Spectrum z w) : Prop :=
  ∀ h, UnitPair z w h → S.s₂ h = 1 →
    Nonempty (SecondVector (dilate π.A h w.X - z.X)) ∧
    Nonempty (SecondVector (dilate π.B h w.Y - z.Y))

/-- The global module supplies this via Hardy conjugation and the two
min-max bounds, independently of spectral tracking. -/
def Gaps {z w : Solution π} (S : Spectrum z w) : Prop :=
  ∀ h, Decreasing (leftWeight z w h) → Decreasing (rightWeight z w h) →
    S.s₃ h < S.s₂ h ∧ S.s₂ h < S.s₁ h

theorem far_second {z w : Solution π} (S : Spectrum z w) :
    ∀ᶠ h in atTop, ¬ SameScale z w h → S.s₂ h = 1 := by
  obtain ⟨L,hL,hl⟩ := S.split
  filter_upwards [hl.eventually (gt_mem_nhds hL), sign_change z w] with h hh hs
  intro hd
  have hp := unit_pair hd
  obtain ⟨r,hr,s,hs,hp',hn⟩ := hs
  have hne : S.s₁ h ≠ 1 := fun he =>
    (mul_neg_of_pos_of_neg hp' hn).not_ge (S.first h hp he r hr s hs)
  exact ((S.occurs h hp).resolve_left hne).resolve_right (not_le.mpr hh)

/-- Classification, including either choice of the finite renormalized center. -/
theorem sliding_secants (hp : PrimitivePrinciple) {z w : Solution π} (S : Spectrum z w)
    (gap : Gaps S) (modes : SecondModes S)
    (hc : (Center z.X ∧ Center w.X) ∨ (Center z.Y ∧ Center w.Y)) :
    ∃ h, SameScale z w h := by
  by_contra! hn
  have hs := second_persistence S.c₁ S.c₂ S.c₃
    (fun h => gap h (weights z w h).1 (weights z w h).2)
    (fun h => S.occurs h (unit_pair (hn h))) ((far_second S).mono fun h hh => hh (hn h))
  have test (h : ℝ) := modes h (unit_pair (hn h)) (hs h)
  rcases hc with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · exact second_cannot_match hp (Classical.choice (test _).1) (match_limit hx hz π.a)
  · exact second_cannot_match hp (Classical.choice (test _).2) (match_limit hx hz π.b)

theorem no_positive_period (z : Solution π) {h : ℝ} (hh : 0 < h) : ¬ SameScale z z h := by
  intro he
  have per : Function.Periodic (cylinder π.A z.X) h := by
    intro t
    rw [cylinder_shift, he.1 (show Real.exp t ∈ Ioi (0 : ℝ) from Real.exp_pos _)]
    rfl
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have hp : 0 < cylinder π.A z.X 0 := mul_pos (Real.exp_pos _) (z.x.1 _ (Real.exp_pos _))
  obtain ⟨n,hn⟩ := ((z.top.comp ht).eventually (gt_mem_nhds hp)).exists
  exact (per.nat_mul_eq n).not_lt hn

/-- Track self-comparisons on the positive half-line via h = exp(t).
No singular pair is assumed at the zero difference. -/
theorem self_second {z : Solution π} (S : Spectrum z z) (gap : Gaps S) :
    S.s₂ 0 = 1 ∧ S.s₃ 0 < 1 := by
  have hd (t : ℝ) := no_positive_period z (Real.exp_pos t)
  have hs := second_persistence (S.c₁.comp Real.continuous_exp)
    (S.c₂.comp Real.continuous_exp) (S.c₃.comp Real.continuous_exp)
    (fun t => gap _ (weights z z _).1 (weights z z _).2)
    (fun t => S.occurs _ (unit_pair (hd t)))
    ((Real.tendsto_exp_atTop.eventually (far_second S)).mono fun t h => h (hd t))
  have ht : S.s₂ 0 = 1 :=
    tendsto_nhds_unique ((S.c₂.tendsto _).comp Real.tendsto_exp_atBot)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hs t).symm))
  exact ⟨ht, (gap 0 (weights z z 0).1 (weights z z 0).2).1.trans_eq ht⟩

end Sliding

/-! ## Crossing terms, first contact and the index estimates -/

def crossings (a b : ℝ) (c I J : ℕ → ℝ) (j : ℕ) :=
  c j * ((a + 2*j) * I j + (b + 2*j) * J j)

/-- Retain the j=0 forward rectangle and pass to the limit of partial
fluxes. The convergence here is the analytic integration-by-parts input. -/
theorem positive_cut {a b κ E : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < κ)
    {c I J : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (hc₀ : c 0 = 1)
    (hi : ∀ j, 0 ≤ I j) (hj : ∀ j, 0 ≤ J j)
    (flux : Tendsto (fun N => κ * ∑ j ∈ Finset.range (N+1), crossings a b c I J j)
      atTop (𝓝 E)) : κ * a * I 0 ≤ E := by
  apply ge_of_tendsto flux
  filter_upwards with N
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  have h (j : ℕ) : 0 ≤ crossings a b c I J j := mul_nonneg (hc j)
    (add_nonneg (mul_nonneg (by positivity) (hi j)) (mul_nonneg (by positivity) (hj j)))
  refine le_trans ?_ (Finset.single_le_sum (f := crossings a b c I J)
    (fun j _ => h j) (Finset.mem_range.mpr (Nat.succ_pos N)))
  simp only [crossings, hc₀, Nat.cast_zero, mul_zero, add_zero, one_mul]
  exact le_add_of_nonneg_right (mul_nonneg hb.le (hj 0))

theorem no_cut_contact {a K C C₃ C₄ P Q m : ℝ}
    (hp : 1 < P * Q) (hk : 0 < K) (hm : 0 < m) {τ : ℝ} (ht : m ≤ τ)
    (h₄ : 0 ≤ C₄) (large : 2*C₄ < a*(K/C-C₃))
    (small : K^(P+1) * τ^(P*Q-1) ≤ 1)
    (cut : a*(K/C-C₃) ≤ C₄ * (1 + K^(P+1) * m^(P*Q-1))) : False := by
  have h := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hm.le ht (sub_nonneg.mpr hp.le))
    (Real.rpow_pos_of_pos hk (P+1)).le).trans small
  linarith [mul_le_mul_of_nonneg_left h h₄]

/-- The cut estimate is only needed on a first-contact interval, where
the bootstrap hypotheses are still valid. -/
theorem cut_barrier {u M : Profile} {t₀ a K C C₃ C₄ P Q τ : ℝ}
    (hp : 1 < P * Q) (hk : 0 < K) (h₄ : 0 ≤ C₄) (large : 2*C₄ < a*(K/C-C₃))
    (small : K^(P+1) * τ^(P*Q-1) ≤ 1)
    (hc : ContinuousOn (fun t => u t - K * M t ^ Q) (Ici t₀))
    (start : u t₀ < K * M t₀ ^ Q)
    (contact : ∀ T ≥ t₀, u T = K * M T ^ Q → (∀ t ∈ Icc t₀ T, u t ≤ K * M t ^ Q) →
      0 < M T ∧ M T ≤ τ ∧ a*(K/C-C₃) ≤ C₄ * (1 + K^(P+1) * M T^(P*Q-1))) :
    ∀ t ≥ t₀, u t < K * M t ^ Q := by
  intro t ht
  by_contra! h
  let F := fun x => u x - K * M x ^ Q
  have cont : ContinuousOn F (Icc t₀ t) := hc.mono Icc_subset_Ici_self
  have ne : (Icc t₀ t ∩ F ⁻¹' {0}).Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc ht cont
      (show 0 ∈ Icc (F t₀) (F t) from ⟨(sub_neg.mpr start).le, sub_nonneg.mpr h⟩)
    exact ⟨x,hx,he⟩
  have compact : IsCompact (Icc t₀ t ∩ F ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨T,⟨hT,hz⟩,hmin⟩ := compact.exists_isMinOn ne continuousOn_id
  have bound : ∀ x ∈ Icc t₀ T, u x ≤ K * M x ^ Q := by
    intro x hx
    by_contra! hh
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1 (hc.mono Icc_subset_Ici_self)
      (show 0 ∈ Icc (F t₀) (F x) from ⟨(sub_neg.mpr start).le, (sub_pos.mpr hh).le⟩)
    have hle : T ≤ y := hmin (show y ∈ Icc t₀ t ∩ F ⁻¹' {0} from
      ⟨⟨hy.1, hy.2.trans (hx.2.trans hT.2)⟩,he⟩)
    have eq : x = y := le_antisymm (hx.2.trans hle) hy.2
    exact (sub_pos.mpr hh).ne' (show F x = 0 by rw [eq]; exact he)
  obtain ⟨hm,ht',hcut⟩ := contact T hT.1 (sub_eq_zero.mp (show F T = 0 from hz)) bound
  exact no_cut_contact hp hk hm ht' h₄ large small hcut

/-- Lower and upper energy-index estimates from the equal-mass partition
and the Hilbert-Schmidt bound for the *truncated* operator only. -/
theorem index_energy {S W τ C lamK : ℝ} {m : ℕ} (hm : 1 ≤ m) (hs : 0 < S)
    (hw : 0 ≤ W) (ht : 0 < τ) (ht' : τ < 1)
    (partition : 1 - 4 * ((m : ℝ) + 1) * W / S ≤ lamK)
    (index : lamK ≤ τ ^ 2) (truncated : (m : ℝ) * (τ / 2) ^ 2 ≤ C * S) :
    S ≤ (8 * W / (1 - τ ^ 2)) * m ∧ (m : ℝ) ≤ (C / (τ / 2) ^ 2) * S := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < 1 - τ ^ 2 := by nlinarith
  have h : (1 - τ ^ 2) * S ≤ 4 * ((m : ℝ) + 1) * W :=
    (le_div_iff₀ hs).mp (by linarith)
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hm' hw]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact truncated

theorem gap_from_limit {ι : Type*} {l : Filter ι} {s₃ s₂ : ι → ℝ} {L : ℝ}
    (ht : Tendsto s₃ l (𝓝 L)) (hl : L < 1)
    (hd : ∀ i, s₂ i = 1 ∨ 1 ≤ s₃ i) :
    ∀ᶠ i in l, s₂ i = 1 ∧ s₃ i < 1 := by
  filter_upwards [ht.eventually (gt_mem_nhds hl)] with i hi
  exact ⟨(hd i).resolve_right (not_le.mpr hi),hi⟩

theorem uniform_gap {g : Profile} (hc : ContinuousOn g (Icc 0 1))
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, g t < 1) (h₀ : g 0 < 1) (h₁ : g 1 < 1) :
    ∃ c < 1, ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ c := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  refine ⟨g x, ?_, fun _ ht => hm ht⟩
  rcases hx.1.eq_or_lt with hz | hz
  · rwa [← hz]
  rcases hx.2.eq_or_lt with he | he
  · rwa [he]
  exact hi x ⟨hz,he⟩

/-! ## Local charts and the cardinality of a compact family of normalized solutions -/

section Branches

variable {I Z : Type*} [TopologicalSpace I] [T2Space I] [TopologicalSpace Z]

def familyGraph (F : I → Set Z) : Set (I × Z) := {p | p.2 ∈ F p.1}

/-- A local inverse at a normalized solution, with an isolating neighborhood.
Only continuity at the base parameter is used. -/
structure Chart (F : I → Set Z) (s : I) (x : Z) where
  U : Set Z
  op : IsOpen U
  mem : x ∈ U
  branch : I → Z
  base : branch s = x
  cont : ContinuousAt branch s
  solves : ∀ᶠ t in 𝓝 s, branch t ∈ F t
  isolated : ∀ᶠ t in 𝓝 s, ∀ y ∈ F t, y ∈ U → y = branch t

variable {F : I → Set Z}

theorem compact_fiber (hc : IsCompact (familyGraph F)) (s : I) : IsCompact (F s) := by
  have eq : F s = Prod.snd '' (familyGraph F ∩ Prod.fst ⁻¹' {s}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(s,x), ⟨hx,rfl⟩, rfl⟩
    · rintro ⟨⟨t,y⟩,⟨hy,ht⟩,rfl⟩
      change t = s at ht
      subst t
      exact hy
  rw [eq]
  exact (hc.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem finite_fiber (hc : IsCompact (familyGraph F)) (s : I)
    (c : ∀ x : F s, Chart F s x) : (F s).Finite := by
  apply (compact_fiber hc s).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  let d := c ⟨x,hx⟩
  refine ⟨d.U, d.op, ?_⟩
  ext y
  exact ⟨fun hy => (d.isolated.self_of_nhds _ hy.2 hy.1).trans d.base,
    fun hy => (show y = x from hy).symm ▸ (show x ∈ d.U ∩ F s from ⟨d.mem,hx⟩)⟩

/-- Compactness excludes any new solutions outside the chart neighborhoods. -/
theorem no_escape (hc : IsCompact (familyGraph F)) {s : I} {U : Set Z}
    (hu : IsOpen U) (hs : F s ⊆ U) : ∀ᶠ t in 𝓝 s, F t ⊆ U := by
  let bad := familyGraph F ∩ Prod.snd ⁻¹' Uᶜ
  have closed : IsClosed (Prod.fst '' bad) :=
    ((hc.inter_right (hu.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have off : s ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨t,x⟩,⟨hx,hxu⟩,rfl⟩
    exact hxu (hs hx)
  filter_upwards [closed.isOpen_compl.mem_nhds off] with t ht
  intro x hx
  by_contra hn
  exact ht ⟨(t,x),⟨hx,hn⟩,rfl⟩

/-- Each chart contributes one distinct solution and the resulting list
exhausts the nearby fiber. This works at the endpoints of a closed path. -/
theorem local_count [T2Space Z] (hc : IsCompact (familyGraph F)) (s : I)
    (c : ∀ x : F s, Chart F s x) : ∀ᶠ t in 𝓝 s, Nat.card (F t) = Nat.card (F s) := by
  let _ := (finite_fiber hc s c).to_subtype
  have cover := no_escape hc (isOpen_iUnion (fun x => (c x).op))
    (s := s) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, (c ⟨x,hx⟩).mem⟩)
  have inj : ∀ᶠ t in 𝓝 s, Function.Injective (fun x => (c x).branch t) := by
    have aux : ∀ᶠ t in 𝓝 s, ∀ x y : F s, (c x).branch t = (c y).branch t → x = y := by
      refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
      by_cases h : x = y
      · exact Eventually.of_forall fun _ _ => h
      have ne : (c x).branch s ≠ (c y).branch s := by
        rw [(c x).base, (c y).base]
        exact fun he => h (Subtype.ext he)
      filter_upwards [((c x).cont.ne_iff_eventually_ne (c y).cont).mp ne] with t ht
      exact fun he => (ht he).elim
    exact aux.mono fun _ h _ _ => h _ _
  filter_upwards [cover, inj, eventually_all.mpr (fun x => (c x).solves),
    eventually_all.mpr (fun x => (c x).isolated)] with t ht hi hv hu
  let f : F s → F t := fun x => ⟨(c x).branch t, hv x⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := mem_iUnion.mp (ht y.property)
      exact ⟨x,Subtype.ext (hu x _ y.property hx).symm⟩
  exact Nat.card_congr (Equiv.ofBijective f bij).symm

theorem branch_counting [T2Space Z] [PreconnectedSpace I] (hc : IsCompact (familyGraph F))
    (c : ∀ s, ∀ x : F s, Chart F s x) (s t : I) : Nat.card (F s) = Nat.card (F t) := by
  have hl : IsLocallyConstant (fun t => Nat.card (F t)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun r => local_count hc r (c r))
  exact hl.apply_eq_of_preconnectedSpace s t

end Branches

end HlsLean.Secant
