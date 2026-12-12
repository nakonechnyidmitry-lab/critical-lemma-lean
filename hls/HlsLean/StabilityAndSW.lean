import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Radial power maps on a real normed space (in particular ℝ or ℂ),
second variation, and the small-weight comparison. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HlsLean.Stability

section Mazur
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a p q : ℝ}

/-- Radius raised to a power with unchanged phase. -/
def radial (a : ℝ) (x : E) := ‖x‖ ^ (a-1) • x
def mazur (p : ℝ) (x : E) := radial (p/2) x

private theorem shift (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) : x ^ (a-1) * x = x ^ a := by
  simpa using (Real.rpow_add_one' (y := a-1) hx (by linarith)).symm

theorem norm_radial (ha : 0 < a) (x : E) : ‖radial a x‖ = ‖x‖ ^ a := by
  rw [radial, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact shift ha (norm_nonneg _)

theorem radial_inverse (ha : 0 < a) (x : E) : radial a⁻¹ (radial a x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial]
  have hn := norm_pos_iff.mpr hx
  rw [radial, norm_radial ha, radial, smul_smul, ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    show a * (a⁻¹ - 1) + (a-1) = 0 by field_simp; ring, Real.rpow_zero, one_smul]

private theorem radial_split (a : ℝ) (x y : E) :
    ‖radial a x - radial a y‖ ≤ ‖x‖ ^ (a-1) * ‖x-y‖ +
        |‖x‖ ^ (a-1) - ‖y‖ ^ (a-1)| * ‖y‖ := by
  have h : radial a x - radial a y = ‖x‖ ^ (a-1) • (x-y) +
      (‖x‖ ^ (a-1) - ‖y‖ ^ (a-1)) • y := by
    rw [radial, radial, smul_sub, sub_smul, sub_add_sub_cancel]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs]

theorem radial_holder (ha : 0 < a) (ha' : a ≤ 1) (x y : E) :
    ‖radial a x - radial a y‖ ≤ 2 * ‖x-y‖ ^ a := by
  wlog he : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact this y x (le_of_not_ge he)
  by_cases h : ‖x‖ ≤ ‖x-y‖
  · apply (norm_sub_le _ _).trans
    rw [norm_radial ha, norm_radial ha, two_mul]
    exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) h ha.le)
      (Real.rpow_le_rpow (norm_nonneg _) (he.trans h) ha.le)
  by_cases he' : x = y
  · simp [he', Real.zero_rpow ha.ne']
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he')
  have h1 : ‖x‖ ^ (a-1) * ‖x-y‖ ≤ ‖x-y‖ ^ a :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd (le_of_not_ge h)
      (sub_nonpos.mpr ha')) hd.le).trans_eq (shift ha hd.le)
  apply (radial_split a x y).trans
  rw [two_mul]
  apply add_le_add h1
  by_cases hy : y = 0
  · simp [hy, Real.rpow_nonneg]
  have h2 := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) he (sub_nonpos.mpr ha')
  rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub, sub_mul, shift ha (norm_nonneg _)]
  apply le_trans _ h1
  have h3 := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y)
    (Real.rpow_nonneg (norm_nonneg x) (a-1))
  rw [mul_sub, shift ha (norm_nonneg _)] at h3
  linarith only [h3, Real.rpow_le_rpow (norm_nonneg _) he ha.le]

private theorem slope {x y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) (he : y ≤ x) :
    x ^ a - y ^ a ≤ a * x ^ (a-1) * (x-y) := by
  have hp : 0 < a := by linarith
  rcases (hy.trans he).eq_or_lt with h | hx
  · have : y = 0 := by linarith
    simp [← h, this]
  have h := one_add_mul_self_le_rpow_one_add
    (s := y/x - 1) (by linarith [div_nonneg hy hx.le]) ha.le
  rw [show 1 + (y/x - 1) = y/x by ring, Real.div_rpow hy hx.le,
    le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at h
  rw [Real.rpow_sub_one hx.ne']
  field_simp at h ⊢
  linarith

theorem radial_lipschitz (ha : 1 < a) (x y : E) :
    ‖radial a x - radial a y‖ ≤
      (1+a) * ‖x-y‖ * (max ‖x‖ ‖y‖) ^ (a-1) := by
  wlog he : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y, max_comm]
    exact this y x (le_of_not_ge he)
  have hp : 0 < a := by linarith
  apply (radial_split a x y).trans
  rw [max_eq_left he, abs_of_nonneg (sub_nonneg.mpr
    (Real.rpow_le_rpow (norm_nonneg _) he (by linarith : 0 ≤ a-1))), sub_mul,
    shift hp (norm_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (norm_nonneg x) (a-1))
  rw [shift hp (norm_nonneg _)] at h1
  have h2 := (slope ha (norm_nonneg y) he).trans (mul_le_mul_of_nonneg_left
    (norm_sub_norm_le x y) (by positivity))
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem power_mem {f : X → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (ha : 0 < a) : MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) μ := by
  have hm := (hf.aemeasurable.pow_const a).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by positivity) (by simp),
    ENNReal.toReal_ofReal (by positivity)]
  simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) a), Real.rpow_rpow_inv (hn _) ha.ne']
  exact hf

private theorem geometric {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (ha : 0 < a) (hb : a < 1) :
    Integrable (fun x => f x ^ a * g x ^ (1-a)) μ ∧
    (∫ x, f x ^ a * g x ^ (1-a) ∂μ) ≤ (∫ x, f x ∂μ) ^ a * (∫ x, g x ∂μ) ^ (1-a) := by
  have hp := sub_pos.mpr hb
  have h := Real.HolderConjugate.inv_inv ha hp (by ring)
  have h1 := power_mem hf hn ha
  have h2 := power_mem hg hm hp
  have := h.ennrealOfReal
  refine ⟨h1.integrable_mul h2, ?_⟩
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg h
    (ae_of_all _ fun x => Real.rpow_nonneg (hn x) a)
    (ae_of_all _ fun x => Real.rpow_nonneg (hm x) (1-a)) h1 h2
  simp_rw [Real.rpow_rpow_inv (hn _) ha.ne', Real.rpow_rpow_inv (hm _) hp.ne',
    one_div, inv_inv] at e
  exact e

def moment (μ : Measure X) (p : ℝ) (f : X → E) : ℝ := ∫ x, ‖f x‖ ^ p ∂μ
def powerNorm (μ : Measure X) (p : ℝ) (f : X → E) := moment μ p f ^ (1/p)

omit [NormedSpace ℝ E] in
theorem moment_nonneg (μ : Measure X) (p : ℝ) (f : X → E) :
    0 ≤ moment μ p f := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

omit [NormedSpace ℝ E] in
theorem moment_int {f : X → E} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow (by positivity) (by simp)

theorem radial_mem {f : X → E} (hp : 0 < p) (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x => radial (p/q) (f x)) (ENNReal.ofReal q) μ := by
  have hm : AEStronglyMeasurable (fun x => radial (p/q) (f x)) μ :=
    (hf.1.norm.aemeasurable.pow_const (p/q - 1)).aestronglyMeasurable.smul hf.1
  rw [← integrable_norm_rpow_iff hm (by positivity) (by simp), ENNReal.toReal_ofReal hq.le]
  simp_rw [norm_radial (div_pos hp hq), ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hq.ne']
  exact moment_int hp hf

/-- A dimension-independent constant. No optimality is claimed for this
multiplicative constant. -/
def comparison (p q : ℝ) := if p ≤ q then (2 : ℝ) ^ q else
    ((1+p/q)^q * (2 : ℝ)^(1-q/p))^(p/q)

theorem comparison_pos (hp : 0 < p) (hq : 0 < q) : 0 < comparison p q := by
  unfold comparison
  split <;> positivity

/-- Transport from the unit sphere in Lᵖ to the unit sphere in Lᑫ.
The source distance is raised to p and the target to max(p,q). -/
theorem power_transport {f g : X → E} (hp : 0 < p) (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hfu : moment μ p f = 1) (hgu : moment μ p g = 1) :
    powerNorm μ q (fun x => radial (p/q) (f x) - radial (p/q) (g x)) ^ max p q ≤
      comparison p q * moment μ p (fun x => f x - g x) := by
  let F := fun x => radial (p/q) (f x) - radial (p/q) (g x)
  let A := fun x => ‖f x - g x‖ ^ p
  let B := fun x => ‖f x‖ ^ p + ‖g x‖ ^ p
  have hn (x) : 0 ≤ A x := Real.rpow_nonneg (norm_nonneg _) _
  have hm (x) : 0 ≤ B x := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hi : Integrable A μ := moment_int hp (hf.sub hg)
  have hj : Integrable B μ := (moment_int hp hf).add (moment_int hp hg)
  have hF : Integrable (fun x => ‖F x‖ ^ q) μ :=
    moment_int hq ((radial_mem hp hq hf).sub (radial_mem hp hq hg))
  rw [powerNorm, ← Real.rpow_mul (moment_nonneg _ _ _), one_div, inv_mul_eq_div, comparison]
  change moment μ q F ^ (max p q / q) ≤ _ * ∫ x, A x ∂μ
  split
  next h =>
    rw [max_eq_right h, div_self hq.ne', Real.rpow_one, moment, ← integral_const_mul]
    apply integral_mono hF (hi.const_mul _)
    intro x
    have e := Real.rpow_le_rpow (norm_nonneg _)
      (radial_holder (div_pos hp hq) ((div_le_one hq).mpr h) (f x) (g x)) hq.le
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ _ hq.ne'] at e
    exact e
  next h =>
    rw [max_eq_left (le_of_not_ge h)]
    have ha := div_pos hq hp
    have hb := (div_lt_one hp).mpr (lt_of_not_ge h)
    obtain ⟨hi', hb'⟩ := geometric hi hj hn hm ha hb
    have hb2 : (∫ x, B x ∂μ) = 2 := by
      unfold B
      rw [integral_add (moment_int hp hf) (moment_int hp hg)]
      unfold moment at hfu hgu
      rw [hfu, hgu]
      norm_num
    rw [hb2] at hb'
    have hq' : 1 < p/q := (one_lt_div hq).mpr (lt_of_not_ge h)
    have hbound : moment μ q F ≤ ((1+p/q)^q * (2 : ℝ)^(1-q/p)) * (∫ x, A x ∂μ)^(q/p) := by
      rw [mul_right_comm, mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left hb' (by positivity))
      rw [← integral_const_mul, moment]
      apply integral_mono hF (hi'.const_mul _)
      intro x
      let z := max ‖f x‖ ‖g x‖
      have hz : 0 ≤ z := le_trans (norm_nonneg _) (le_max_left _ _)
      have hB : z ^ p ≤ B x := by
        unfold z B
        rcases le_total ‖f x‖ ‖g x‖ with he | he
        · rw [max_eq_right he]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left he]; exact le_add_of_nonneg_right (by positivity)
      have hA : A x ^ (q/p) = ‖f x - g x‖ ^ q := by
        unfold A
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne']
      have e := Real.rpow_le_rpow (norm_nonneg _)
        (radial_lipschitz hq' (f x) (g x)) hq.le
      change ‖F x‖ ^ q ≤ (1+p/q)^q * (A x ^ (q/p) * B x ^ (1-q/p))
      apply e.trans
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hz _),
        Real.mul_rpow (by positivity) (norm_nonneg _), mul_assoc, hA]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_mul hz, show (p/q-1)*q = p*(1-q/p) by field_simp,
        Real.rpow_mul hz]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hz _) hB (by linarith)
    refine (Real.rpow_le_rpow (moment_nonneg μ q F) hbound (div_pos hp hq).le).trans_eq ?_
    have hA : 0 ≤ ∫ x, A x ∂μ := integral_nonneg (fun x => hn x)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA,
      show q/p * (p/q) = 1 by field_simp, Real.rpow_one]

/-- Actual squared Mazur distance, with the phase retained. -/
def mazurDistSq (μ : Measure X) (p : ℝ) (f g : X → E) :=
  ∫ x, ‖mazur p (f x) - mazur p (g x)‖ ^ 2 ∂μ

theorem mazur_two_sided {f g : X → E} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hfu : moment μ p f = 1) (hgu : moment μ p g = 1) :
    powerNorm μ p (fun x => f x - g x) ^ max 2 p ≤ comparison 2 p * mazurDistSq μ p f g ∧
    mazurDistSq μ p f g ^ (max p 2 / 2) ≤
      comparison p 2 * moment μ p (fun x => f x - g x) := by
  have hp' : 0 < p := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hu (u : X → E) (he : moment μ p u = 1) :
      moment μ 2 (fun x => radial (p/2) (u x)) = 1 := by
    unfold moment
    simp_rw [norm_radial (div_pos hp' h2), ← Real.rpow_mul (norm_nonneg _),
      div_mul_cancel₀ _ h2.ne']
    exact he
  have hM : moment μ 2 (fun x => radial (p/2) (f x) - radial (p/2) (g x)) =
      mazurDistSq μ p f g := by simp only [moment, mazurDistSq, mazur, Real.rpow_two]
  constructor
  · have e := power_transport h2 hp' (radial_mem hp' h2 hf) (radial_mem hp' h2 hg)
      (hu f hfu) (hu g hgu)
    rw [hM, show 2/p = (p/2)⁻¹ by rw [inv_div]] at e
    simp_rw [radial_inverse (div_pos hp' h2)] at e
    exact e
  · have e := power_transport hp' h2 hf hg hfu hgu
    rw [powerNorm, ← Real.rpow_mul (moment_nonneg _ _ _), one_div, inv_mul_eq_div, hM] at e
    exact e

theorem mazur_nonnegative {x : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : mazur p x = x ^ (p/2) := by
  rw [mazur, radial, Real.norm_of_nonneg hx, smul_eq_mul, shift (by positivity) hx]

/-- Sharp constant one for the nonnegative superquadratic pointwise bound. -/
theorem mazur_large {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 2 ≤ p) :
    |x-y| ^ p ≤ (x ^ (p/2) - y ^ (p/2)) ^ 2 := by
  wlog he : y ≤ x generalizing x y
  · rw [abs_sub_comm, ← neg_sub (y ^ (p/2)), neg_sq]
    exact this hy hx (le_of_not_ge he)
  have h := Real.add_rpow_le_rpow_add (sub_nonneg.mpr he) hy (show 1 ≤ p/2 by linarith)
  rw [sub_add_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (sub_nonneg.mpr he) (p/2))
    (le_sub_iff_add_le.mpr h) 2
  rwa [← Real.rpow_two, ← Real.rpow_mul (sub_nonneg.mpr he), div_mul_cancel₀ _ two_ne_zero] at hh

/-- Sharp tangent coefficient for nonnegative subquadratic inputs. -/
theorem mazur_small {x y : ℝ} (hy : 0 ≤ y) (he : y ≤ x) (hp : 1 < p) (hp' : p ≤ 2) :
    (p/2) * (x-y) ≤ (x ^ (p/2) - y ^ (p/2)) * x ^ (1-p/2) := by
  rcases (hy.trans he).eq_or_lt with h | hx
  · have : y = 0 := by linarith
    simp [← h, this]
  have h := rpow_one_add_le_one_add_mul_self
    (s := y/x-1) (by linarith [div_nonneg hy hx.le]) (show 0 ≤ p/2 by linarith) (by linarith)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le] at h
  rw [Real.rpow_sub hx, Real.rpow_one]
  have h1 := Real.rpow_pos_of_pos hx (p/2)
  field_simp at h ⊢
  linarith

end Mazur

/-! ### Optimal block constants and phase alignment -/
section Blocks
variable {a b c x y : ℝ}

def lowerRoot (a b c : ℝ) := (a + b - Real.sqrt ((a-b)^2 + 4*c^2))/2
def block (a b c x y : ℝ) := a*x^2 + b*y^2 - 2*c*x*y

theorem root_control (a b c : ℝ) :
    lowerRoot a b c ≤ a ∧ lowerRoot a b c ≤ b ∧
      (a - lowerRoot a b c)*(b - lowerRoot a b c) = c^2 := by
  have h := Real.sqrt_nonneg ((a-b)^2 + 4*c^2)
  have e := Real.sq_sqrt (show 0 ≤ (a-b)^2 + 4*c^2 by positivity)
  have f := Real.sqrt_le_sqrt (show (a-b)^2 ≤ (a-b)^2 + 4*c^2 by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at f
  unfold lowerRoot
  refine ⟨by linarith [(abs_le.mp f).1], by linarith [(abs_le.mp f).2], ?_⟩
  linear_combination e / 4

theorem root_pos (ha : 0 < a) (hb : 0 < b) (hc : c^2 < a*b) : 0 < lowerRoot a b c := by
  unfold lowerRoot
  refine div_pos (sub_pos.mpr ?_) (by norm_num)
  nlinarith [Real.sq_sqrt (show 0 ≤ (a-b)^2 + 4*c^2 by positivity)]

theorem block_nonnegative (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) (x y : ℝ) :
    0 ≤ block a b c x y := by
  rcases ha.eq_or_lt with h | h
  · have : c = 0 := by rw [← h, zero_mul] at hc; nlinarith
    simp [block, ← h, this, mul_nonneg hb (sq_nonneg y)]
  apply nonneg_of_mul_nonneg_right _ h
  unfold block
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y), sq_nonneg (a*x-c*y)]

theorem block_le (a b c x y : ℝ) : lowerRoot a b c * (x^2+y^2) ≤ block a b c x y := by
  obtain ⟨ha,hb,he⟩ := root_control a b c
  have e := block_nonnegative (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) he.symm.le x y
  unfold block at *
  linarith

theorem block_best {l : ℝ} (h : ∀ x y, l*(x^2+y^2) ≤ block a b c x y) :
    l ≤ lowerRoot a b c := by
  let d := lowerRoot a b c
  obtain ⟨ha, hb, he⟩ := root_control a b c
  change (a-d)*(b-d) = c^2 at he
  change l ≤ d
  by_cases hx : a = d
  · have hh := h 1 0
    simp [block] at hh
    exact hh.trans_eq hx
  have hn : 0 < c^2 + (a-d)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  apply le_of_mul_le_mul_right _ hn
  refine (h c (a-d)).trans_eq ?_
  unfold block
  linear_combination (a-d)*he

def dq (p : ℝ) := 2*(p-1)/p^2

theorem normal_spectral {p r σ : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hs : σ^2 < (p-1)*(r-1)) :
    0 < lowerRoot (dq p) (dq r) (2*σ/(p*r)) ∧
      lowerRoot (dq p) (dq r) (2*σ/(p*r)) =
        (dq p + dq r - Real.sqrt ((dq p-dq r)^2 + 16*σ^2/(p^2*r^2)))/2 := by
  have hp' : 0 < p := by linarith
  have hr' : 0 < r := by linarith
  constructor
  · apply root_pos <;> unfold dq
    · exact div_pos (by linarith) (by positivity)
    · exact div_pos (by linarith) (by positivity)
    · field_simp
      linarith
  · unfold lowerRoot
    rw [show 4*(2*σ/(p*r))^2 = 16*σ^2/(p^2*r^2) by ring]

def realAdmissible (kp kr a b c : ℝ) : Set ℝ :=
  {l | ∀ e f x y : ℝ, 0 ≤ e → 0 ≤ f →
    l*(e+f+x^2+y^2) ≤ kp*e + kr*f + block a b c x y}

theorem local_constant_real (kp kr a b c : ℝ) :
    IsGreatest (realAdmissible kp kr a b c) (min (min kp kr) (lowerRoot a b c)) := by
  constructor
  · intro e f x y he hf
    let l := min (min kp kr) (lowerRoot a b c)
    have h1 : l ≤ kp := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : l ≤ kr := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : l ≤ lowerRoot a b c := min_le_right _ _
    change l * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right h1 he, mul_le_mul_of_nonneg_right h2 hf,
      mul_le_mul_of_nonneg_right h3 (add_nonneg (sq_nonneg x) (sq_nonneg y)), block_le a b c x y]
  · intro l hl
    refine le_min (le_min ?_ ?_) (block_best ?_)
    · simpa [block] using hl 1 0 0 0 zero_le_one le_rfl
    · simpa [block] using hl 0 1 0 0 le_rfl zero_le_one
    · intro x y
      simpa using hl 0 0 x y le_rfl le_rfl

def Admissible (kp kr a b c c₀ : ℝ) : Set ℝ :=
  {l | ∀ e f x y u v : ℝ, 0 ≤ e → 0 ≤ f →
    l*(e+f+x^2+y^2+u^2+v^2) ≤ kp*e + kr*f + block a b c x y + (u^2+v^2)/2 + c₀*u*v}

/-- Exact minimization of the two concentration masses, a real singular
block and the phase block. Pure tests in each summand give sharpness. -/
theorem local_constant (kp kr a b c c₀ : ℝ) (hc : 0 ≤ c₀) :
    IsGreatest (Admissible kp kr a b c c₀)
      (min (min kp kr) (min (lowerRoot a b c) ((1-c₀)/2))) := by
  rw [← min_assoc]
  let m := min (min kp kr) (lowerRoot a b c)
  have hb := local_constant_real kp kr a b c
  constructor
  · intro e f x y u v he hf
    let l := min m ((1-c₀)/2)
    have h1 : l ≤ m := min_le_left _ _
    have h2 : l ≤ (1-c₀)/2 := min_le_right _ _
    change l * _ ≤ _
    have he' : m*(e+f+x^2+y^2) ≤ _ := hb.1 e f x y he hf
    linarith only [mul_le_mul_of_nonneg_right h1
      (show 0 ≤ e+f+x^2+y^2 by positivity), he',
      mul_le_mul_of_nonneg_right h2 (add_nonneg (sq_nonneg u) (sq_nonneg v)),
      mul_nonneg hc (sq_nonneg (u+v))]
  · intro l hl
    refine le_min (hb.2 ?_) ?_
    · intro e f x y he hf
      simpa using hl e f x y 0 0 he hf
    · have h := hl 0 0 0 0 1 (-1) le_rfl le_rfl
      unfold block at h
      linarith

/-- Quantitative phase alignment in terms of the norms of the two means,
their real scalar product, and the norm of their sum. -/
theorem phase_alignment {a b s z c₀ T : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hz : z ≤ a*b) (hs0 : 0 ≤ s) (hs : s^2 = a^2+b^2+2*z) (hc : c₀ ∈ Ico (0 : ℝ) 1)
    (ht : 1-z-c₀*Real.sqrt ((1-a^2)*(1-b^2)) ≤ T) :
    4-2*s ≤ 4*T/(1-c₀) := by
  have ha' : 0 ≤ 1-a^2 := by nlinarith [ha.1, ha.2]
  have hb' : 0 ≤ 1-b^2 := by nlinarith [hb.1, hb.2]
  have h1 : Real.sqrt ((1-a^2)*(1-b^2)) ≤ 1-z := by
    have h : 0 ≤ 1-z := by nlinarith [ha.1, ha.2, hb.2]
    have h2 : (1-a^2)*(1-b^2) ≤ (1-a*b)^2 := by nlinarith [sq_nonneg (a-b)]
    have h3 : (1-a*b)^2 ≤ (1-z)^2 :=
      pow_le_pow_left₀ (by nlinarith [ha.1, ha.2, hb.2]) (by linarith) 2
    nlinarith [Real.sq_sqrt (mul_nonneg ha' hb'), h2.trans h3]
  have h2 : (1-c₀)*(1-z) ≤ T := by nlinarith [mul_le_mul_of_nonneg_left h1 hc.1]
  have h3 : s ≤ 2 := by nlinarith [sq_nonneg (a-b)]
  have h4 : 4*z ≤ s^2 := by nlinarith [sq_nonneg (a-b)]
  rw [le_div_iff₀ (sub_pos.mpr hc.2)]
  nlinarith [mul_le_mul_of_nonneg_right (show 4-2*s ≤ 4*(1-z) by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h3)]) (sub_nonneg.mpr hc.2.le)]
end Blocks

/-! ### Logarithmic Hessian and linear response
All functions in this section live on the joint space. Thus H and K
mean the two lifted marginal scores. -/
section Curvature
variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

def centered (π : Measure X) (Z : X → ℝ) (x : X) := Z x - ∫ t, Z t ∂π
def variance (π : Measure X) (Z : X → ℝ) := ∫ x, centered π Z x ^ 2 ∂π
def corr (π : Measure X) (F G : X → ℝ) := ∫ x, F x * G x ∂π

def Nonconstant (π : Measure X) (Z : X → ℝ) : Prop := ∀ c : ℝ, ¬ Z =ᵐ[π] fun _ => c

theorem variance_pos {Z : X → ℝ} (hz : MemLp Z 2 π) (hn : Nonconstant π Z) :
    0 < variance π Z := by
  have h : MemLp (centered π Z) 2 π := hz.sub (memLp_const _)
  refine (integral_nonneg fun _ => sq_nonneg _).lt_of_ne fun e => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all π (fun x => sq_nonneg (centered π Z x))) h.integrable_sq).mp e.symm
  exact hn (∫ t, Z t ∂π) (he.mono fun _ hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-- The two response equations tested against their own scores and the
squared centered operator bound. These are first-order data. -/
structure Response (π : Measure X) (Z H K : X → ℝ) (θ η : ℝ) : Prop where
  left : θ ∈ Ioo (0:ℝ) 1
  right : η ∈ Ioo (0:ℝ) 1
  z2 : MemLp Z 2 π
  h2 : MemLp H 2 π
  k2 : MemLp K 2 π
  testingH : corr π (centered π Z) H = (1-θ)*corr π H H - η*corr π H K
  testingK : corr π (centered π Z) K = (1-η)*corr π K K - θ*corr π H K
  spectral : θ*η*(corr π H K)^2 ≤ (1-θ)*(1-η)*corr π H H*corr π K K

def score (π : Measure X) (Z H K : X → ℝ) (θ η : ℝ) (x : X) :=
  centered π Z x + θ*H x + η*K x

variable {Z H K : X → ℝ} {θ η : ℝ}

omit [IsProbabilityMeasure π] in
theorem schur_nonneg (h : Response π Z H K θ η) :
    0 ≤ θ*(1-θ)*corr π H H + η*(1-η)*corr π K K - 2*θ*η*corr π H K := by
  have a : 0 ≤ corr π H H := integral_nonneg (fun _ => mul_self_nonneg _)
  have b : 0 ≤ corr π K K := integral_nonneg (fun _ => mul_self_nonneg _)
  have u := h.left.1
  have v := h.right.1
  have ha := sub_pos.mpr h.left.2
  have hb := sub_pos.mpr h.right.2
  have he : (θ*η*corr π H K)^2 ≤ (θ*(1-θ)*corr π H H)*(η*(1-η)*corr π K K) := by
    convert mul_le_mul_of_nonneg_left h.spectral (mul_pos u v).le using 1 <;> first | rfl | ring
  have q := block_nonnegative (by positivity) (by positivity) he 1 1
  unfold block at q
  linarith

theorem hessian_identity (h : Response π Z H K θ η) :
    corr π (centered π Z) (score π Z H K θ η) =
      variance π Z + θ*(1-θ)*corr π H H + η*(1-η)*corr π K K - 2*θ*η*corr π H K := by
  have hm : MemLp (centered π Z) 2 π := h.z2.sub (memLp_const _)
  have h1 : Integrable (fun x => centered π Z x * H x) π := hm.integrable_mul h.h2
  have h2 : Integrable (fun x => centered π Z x * K x) π := hm.integrable_mul h.k2
  have e : corr π (centered π Z) (score π Z H K θ η) =
      variance π Z + θ*corr π (centered π Z) H + η*corr π (centered π Z) K := by
    unfold corr variance score
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hm.integrable_sq (h1.const_mul θ),
      ← integral_add (f := fun x => centered π Z x ^ 2 + θ*(centered π Z x * H x))
        (hm.integrable_sq.add (h1.const_mul θ)) (h2.const_mul η)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [e, h.testingH, h.testingK]
  ring

theorem hessian_positive (h : Response π Z H K θ η) (hn : Nonconstant π Z) :
    0 < corr π (centered π Z) (score π Z H K θ η) := by
  rw [hessian_identity h]
  linarith only [variance_pos h.z2 hn, schur_nonneg h]

/-- At each point the scalar derivative identity is the differentiated
expectation of Z. The positivity and strict convexity follow here. -/
theorem strict_log_convexity {I : Set ℝ} {C : ℝ → ℝ} (hi : Convex ℝ I)
    (hc : ContinuousOn (fun t => Real.log (C t)) I)
    (hd : ∀ t ∈ interior I, ∃ (π : Measure X) (Z H K : X → ℝ) (θ η : ℝ),
      IsProbabilityMeasure π ∧ Response π Z H K θ η ∧ Nonconstant π Z ∧
      deriv (deriv (fun u => Real.log (C u))) t =
        corr π (centered π Z) (score π Z H K θ η)) :
    StrictConvexOn ℝ I (fun t => Real.log (C t)) := by
  apply strictConvexOn_of_deriv2_pos hi hc
  intro t ht
  obtain ⟨π, z, h, k, θ, η, pr, r, n, e⟩ := hd t ht
  change 0 < deriv (deriv (fun u => Real.log (C u))) t
  rw [e]
  exact hessian_positive r n

omit [IsProbabilityMeasure π] in
theorem log_nonproportional {f g : X → ℝ} (hf : ∀ᵐ x ∂π, 0 < f x) (hg : ∀ᵐ x ∂π, 0 < g x)
    (hn : ∀ c : ℝ, 0 < c → ¬ f =ᵐ[π] fun x => c * g x) :
    Nonconstant π (fun x => Real.log (f x) - Real.log (g x)) := by
  intro c he
  apply hn (Real.exp c) (Real.exp_pos _)
  filter_upwards [hf, hg, he] with x hx hy heq
  change Real.log (f x) - Real.log (g x) = c at heq
  rw [← heq, Real.exp_sub, Real.exp_log hx, Real.exp_log hy, div_mul_cancel₀ _ hy.ne']
end Curvature

/-! ### Two-point rearrangement and conformal comparison -/
section Polarization
def four (k j a A b B f F g G : ℝ) :=
  j*(a*f+A*F)*(b*g+B*G) + (k-j)*(a*b*f*g + A*B*F*G)

def gain (k j a A b B f F g G : ℝ) :=
  four k j a A b B (min f F) (max f F) (min g G) (max g G) -
  four k j a A b B f F g G

variable {k j a A b B f F g G : ℝ}

theorem gain_formula (hf : F ≤ f) (hg : G ≤ g) :
    gain k j a A b B f F g G =
      k*(A*B-a*b)*(f*g-F*G) + j*(A*b-a*B)*(f*G-F*g) := by
  rw [gain, min_eq_right hf, max_eq_left hf, min_eq_right hg, max_eq_left hg]
  unfold four
  ring

private theorem pairs (ha : a ≤ A) (hf : F ≤ f) : a*f+A*F ≤ a*F+A*f := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hf)]

theorem gain_lower (hj : 0 ≤ j) (ha : 0 ≤ a) (ha' : a ≤ A) (hb : 0 ≤ b) (hb' : b ≤ B)
    (hF : 0 ≤ F) (hf : F ≤ f) (hG : 0 ≤ G) (hg : G ≤ g) :
    (k-j)*(A*B-a*b)*(f*g-F*G) ≤ gain k j a A b B f F g G := by
  have hA := ha.trans ha'
  have hB := hb.trans hb'
  have hf' := hF.trans hf
  have hg' := hG.trans hg
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (pairs ha' hf) (pairs hb' hg) (by positivity) (by positivity)) hj
  rw [gain_formula hf hg]
  linarith only [h]

theorem polarization (hj : 0 ≤ j) (hk : j ≤ k) (ha : 0 ≤ a) (ha' : a ≤ A)
    (hb : 0 ≤ b) (hb' : b ≤ B) (hf : 0 ≤ f) (hF : 0 ≤ F) (hg : 0 ≤ g) (hG : 0 ≤ G) :
    0 ≤ gain k j a A b B f F g G := by
  have hA := ha.trans ha'
  have hB := hb.trans hb'
  have hab := mul_le_mul ha' hb' hb hA
  have hkj := sub_nonneg.mpr hk
  rcases le_total F f with ef | ef <;> rcases le_total G g with eg | eg
  · exact (mul_nonneg (mul_nonneg hkj (sub_nonneg.mpr hab))
      (sub_nonneg.mpr (mul_le_mul ef eg hG hf))).trans
        (gain_lower hj ha ha' hb hb' hF ef hG eg)
  · rw [gain, min_eq_right ef, max_eq_left ef, min_eq_left eg, max_eq_right eg]
    unfold four
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pairs ha' ef) hj)
      (show 0 ≤ b*g+B*G by positivity)
    have h2 := mul_nonneg hkj (mul_nonneg (sub_nonneg.mpr ef)
      (sub_nonneg.mpr (mul_le_mul hab eg hg (by positivity))))
    linarith only [h1,h2]
  · rw [gain, min_eq_left ef, max_eq_right ef, min_eq_right eg, max_eq_left eg]
    unfold four
    have h1 := mul_le_mul_of_nonneg_left (pairs hb' eg)
      (show 0 ≤ j*(a*f+A*F) by positivity)
    have h2 := mul_nonneg hkj (mul_nonneg (sub_nonneg.mpr eg)
      (sub_nonneg.mpr (mul_le_mul hab ef hf (by positivity))))
    linarith only [h1,h2]
  · simp [gain, min_eq_left ef, max_eq_right ef, min_eq_left eg, max_eq_right eg]

def residual (n v : ℝ) := (4-2*n)*v - 6*v^2 + (n/2)^2*(n+v)

theorem high_dimension {n v : ℝ} (hn : 3 ≤ n) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < residual n v := by
  have hp : 0 < n := by linarith
  have h1 : 0 < (n/2)^2 - 2 := by nlinarith
  have e : residual n v = (1-v)*((n/2)^2*n) + v*((n+1)*((n/2)^2-2)) + 6*v*(1-v) := by
    unfold residual
    ring
  rw [e]
  have hh := hv.1
  have h := sub_nonneg.mpr hv.2
  rcases hh.eq_or_lt with he | he
  · rw [← he]; norm_num; positivity
  · positivity

theorem low_dimension {n : ℝ} (hn : n ∈ Icc (1 : ℝ) 2) : residual n 1 < 0 := by
  rw [show residual n 1 = (n+1)*((n/2)^2-2) by unfold residual; ring]
  exact mul_neg_of_pos_of_neg (by linarith [hn.1]) (by nlinarith [hn.1, hn.2])

theorem low_near_zero {n : ℝ} (hn : n ∈ Icc (1 : ℝ) 2) :
    ∀ᶠ u : ℝ in 𝓝 0, residual n (Real.cosh u ^ 2)⁻¹ < 0 := by
  have hc : ContinuousAt (fun u => residual n (Real.cosh u ^ 2)⁻¹) 0 := by
    unfold residual
    fun_prop (disch := simp)
  exact hc.eventually (gt_mem_nhds (by simpa using low_dimension hn))
end Polarization
/-! The conformal comparison in divergence form, with the regular
positive solution of the spherical overlap equation as input. -/
section Wronskian
open Real

def weight (n : ℕ) (u : ℝ) := sinh u ^ n
def profile (n : ℕ) (u : ℝ) := ((n:ℝ)+(cosh u ^ 2)⁻¹)/(n+1)
def shiftCost (u : ℝ) := log (cosh u)
def slopeQuotient (h : ℝ → ℝ) (u : ℝ) := shiftCost u / (4*(1-h u))
def loc (n : ℕ) := ((n:ℝ)+1)/(n:ℝ)^2
private def costFlux (n : ℕ) (u : ℝ) := sinh u ^ (n+1) / cosh u
private def profileFlux (n : ℕ) (u : ℝ) :=
  (-2/((n:ℝ)+1)) * (sinh u ^ (n+1) / cosh u ^ 3)

structure Overlap (n : ℕ) (h A : ℝ → ℝ) : Prop where
  dim : 0 < n
  initial : h 0 = 1
  rest : A 0 = 0
  reg : ContinuousOn h (Ici 0)
  regA : ContinuousOn A (Ici 0)
  positive : ∀ u, 0 < u → 0 < h u
  eq1 : ∀ u, 0 < u → HasDerivAt h (A u / weight n u) u
  eq2 : ∀ u, 0 < u → HasDerivAt A (-((n:ℝ)/2)^2 * weight n u * h u) u

variable {n : ℕ} {h A : ℝ → ℝ} {u ε : ℝ}

private theorem wp (n : ℕ) (hu : 0 < u) : 0 < weight n u := pow_pos (sinh_pos_iff.mpr hu) _

private theorem dp (n : ℕ) (hu : 0 < u) :
    HasDerivAt (profile n) (profileFlux n u / weight n u) u := by
  have hs := sinh_pos_iff.mpr hu
  have hc := cosh_pos u
  convert ((((hasDerivAt_cosh u).pow 2).inv (by exact pow_ne_zero 2 hc.ne')).const_add
    (n:ℝ)).div_const (n+1) using 1 <;> first | rfl | skip
  simp only [profileFlux, weight, pow_succ (sinh u) n, Pi.pow_apply]
  norm_num
  field_simp

private theorem dl (n : ℕ) (hu : 0 < u) :
    HasDerivAt shiftCost (costFlux n u / weight n u) u := by
  have hs := sinh_pos_iff.mpr hu
  convert (hasDerivAt_cosh u).log (cosh_pos u).ne' using 1 <;> first | rfl | skip
  rw [costFlux, weight, pow_succ]
  field_simp

private theorem dlf (n : ℕ) (u : ℝ) :
    HasDerivAt (costFlux n) (weight n u * (n+1) * profile n u) u := by
  have hc := cosh_pos u
  convert ((hasDerivAt_sinh u).pow (n+1)).div (hasDerivAt_cosh u) hc.ne'
    using 1 <;> first | rfl | skip
  simp only [profile, weight, Pi.pow_apply, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, pow_succ (sinh u) n]
  field_simp
  linear_combination -sinh u ^ n * cosh_sq_sub_sinh_sq u

private theorem dpf (n : ℕ) (u : ℝ) :
    HasDerivAt (profileFlux n)
      (weight n u * (residual n (cosh u ^ 2)⁻¹ / (n+1) - ((n:ℝ)/2)^2 * profile n u)) u := by
  have hc := cosh_pos u
  convert (((hasDerivAt_sinh u).pow (n+1)).div ((hasDerivAt_cosh u).pow 3)
    (by exact pow_ne_zero 3 hc.ne')).const_mul (-2/((n:ℝ)+1))
    using 1 <;> first | rfl | skip
  simp only [profile, residual, weight, Pi.pow_apply, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, pow_succ (sinh u) n]
  norm_num
  field_simp
  linear_combination 24*sinh u ^ n * cosh_sq_sub_sinh_sq u

private theorem increase {f : ℝ → ℝ} (hu : 0 < u) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x ∈ Ioo 0 u, 0 < ε * deriv f x) : 0 < ε * (f u - f 0) := by
  have h : StrictMonoOn (fun x => ε * f x) (Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_const.mul (hc.mono Icc_subset_Ici_self))
    intro x hx
    rw [interior_Icc] at hx
    have he := hd x hx
    have hf := differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul he.ne')
    change 0 < deriv (fun z => ε * f z) x
    rw [(hf.hasDerivAt.const_mul ε).deriv]
    exact he
  rw [mul_sub]
  exact sub_pos.mpr (h (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu)

private theorem Overlap.negative (d : Overlap n h A) (hu : 0 < u) : A u < 0 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr d.dim
  have hneg (x) (hx : 0 < x) : A x < 0 := by
    have e := increase (ε := -1) hx d.regA (by
      intro y hy
      rw [(d.eq2 y hy.1).deriv]
      have hw := wp n hy.1
      have hh := d.positive y hy.1
      rw [neg_one_mul, neg_mul, neg_mul, neg_neg]
      positivity)
    rw [d.rest] at e
    linarith
  exact hneg u hu

private theorem Overlap.below (d : Overlap n h A) (hu : 0 < u) : h u < 1 := by
  have e := increase (ε := -1) hu d.reg (by
    intro y hy
    rw [(d.eq1 y hy.1).deriv, neg_one_mul]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (d.negative hy.1) (wp n hy.1)))
  rw [d.initial] at e
  linarith

private def W (n : ℕ) (h A : ℝ → ℝ) (u : ℝ) := h u * profileFlux n u - profile n u * A u

private theorem wronskian (d : Overlap n h A) (hu : 0 < u) :
    HasDerivAt (W n h A)
      (h u * weight n u * (residual n (cosh u ^ 2)⁻¹ / (n+1))) u := by
  convert ((d.eq1 u hu).mul (dpf n u)).sub ((dp n hu).mul (d.eq2 u hu)) using 1
    <;> first | rfl | ring

private theorem profile_cont (n : ℕ) : Continuous (profile n) := by
  unfold profile
  fun_prop (disch := intro x; exact pow_ne_zero _ (cosh_pos x).ne')

private theorem compare_profile (d : Overlap n h A) (hu : 0 < u)
    (he : ∀ x ∈ Ioo 0 u, 0 < ε * residual n (cosh x ^ 2)⁻¹) :
    0 < ε * (profile n u - h u) := by
  have h0 : W n h A 0 = 0 := by simp [W, d.rest, profileFlux]
  have hc : ContinuousOn (W n h A) (Ici 0) :=
    (d.reg.mul (show Continuous (profileFlux n) from continuous_iff_continuousAt.mpr
      fun x => (dpf n x).continuousAt).continuousOn).sub ((profile_cont n).continuousOn.mul d.regA)
  have hw (x) (hx : x ∈ Ioo 0 u) : 0 < ε * W n h A x := by
    have e := increase (ε := ε) hx.1 hc (by
      intro y hy
      rw [(wronskian d hy.1).deriv]
      have hp := he y ⟨hy.1, lt_trans hy.2 hx.2⟩
      have hpos := mul_pos (d.positive y hy.1) (wp n hy.1)
      convert mul_pos hpos (div_pos hp (show 0 < (n:ℝ)+1 by positivity)) using 1
        <;> first | rfl | ring)
    simpa [h0] using e
  have hreg : ContinuousOn (fun x => profile n x / h x) (Ici 0) := by
    refine (profile_cont n).continuousOn.div d.reg ?_
    intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | h
    · rw [d.initial]; norm_num
    · exact (d.positive x h).ne'
  have e := increase (ε := ε) hu hreg (by
    intro x hx
    have hp := d.positive x hx.1
    change 0 < ε * deriv (profile n / h) x
    rw [((dp n hx.1).div (d.eq1 x hx.1) hp.ne').deriv]
    convert div_pos (hw x hx) (mul_pos (wp n hx.1) (sq_pos_of_pos hp)) using 1
      <;> first | rfl | (unfold W; ring))
  have h1 : profile n 0 = 1 := by
    simp [profile, div_self (show (n:ℝ) + 1 ≠ 0 by positivity)]
  rw [h1, d.initial, div_one] at e
  convert mul_pos e (d.positive u hu) using 1 <;> first | rfl | skip
  have := d.positive u hu
  field_simp

theorem slope_compare (d : Overlap n h A) (hu : 0 < u)
    (he : ∀ x ∈ Ioo 0 u, 0 < ε * residual n (cosh x ^ 2)⁻¹) :
    0 < ε * (slopeQuotient h u - loc n) := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr d.dim
  let a := ((n:ℝ)/2)^2 / (n+1)
  let P := fun x => a * costFlux n x + A x
  have pc : ContinuousOn P (Ici 0) := (continuousOn_const.mul
    (show Continuous (costFlux n) from continuous_iff_continuousAt.mpr fun x =>
      (dlf n x).continuousAt).continuousOn).add d.regA
  have pe (x) (hx : x ∈ Ioo 0 u) : 0 < ε * P x := by
    have e := increase (ε := ε) hx.1 pc (by
      intro y hy
      change 0 < ε * deriv ((fun z => a * costFlux n z) + A) y
      rw [(((dlf n y).const_mul a).add (d.eq2 y hy.1)).deriv]
      have ep := compare_profile d hy.1
        (fun z hz => he z ⟨hz.1, lt_trans hz.2 (hy.2.trans hx.2)⟩)
      convert mul_pos (mul_pos (sq_pos_of_pos (half_pos hn)) (wp n hy.1)) ep using 1
        <;> first | rfl | skip
      unfold a
      field_simp
      ring)
    have h0 : P 0 = 0 := by simp [P, costFlux, d.rest]
    simpa only [h0, sub_zero] using e
  have l : Continuous shiftCost :=
    Real.continuous_cosh.log (fun x => (cosh_pos x).ne')
  have e := increase (ε := ε) (f := fun x => a*shiftCost x + h x) hu
    ((continuousOn_const.mul l.continuousOn).add d.reg) (by
      intro y hy
      change 0 < ε * deriv ((fun z => a * shiftCost z) + h) y
      rw [(((dl n hy.1).const_mul a).add (d.eq1 y hy.1)).deriv]
      convert div_pos (pe y hy) (wp n hy.1) using 1 <;> first | rfl | (unfold P; ring))
  rw [d.initial, show shiftCost 0 = 0 by simp [shiftCost], mul_zero, zero_add] at e
  have hd := sub_pos.mpr (d.below hu)
  convert mul_pos e (div_pos (show 0 < (n:ℝ)+1 by positivity)
    (mul_pos (sq_pos_of_pos hn) hd)) using 1 <;> first | rfl | skip
  unfold slopeQuotient loc a
  field_simp
  ring

theorem local_slope (d : Overlap n h A) :
    Tendsto (slopeQuotient h) (𝓝[>] 0) (𝓝 (loc n)) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr d.dim
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hh : Tendsto h (𝓝[>] 0) (𝓝 1) := d.initial ▸
    (d.reg 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have hA : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have ht := (d.regA 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    simpa only [ContinuousWithinAt, d.rest] using ht
  have ht : Tendsto (fun x => costFlux n x / (-4*A x)) (𝓝[>] 0) (𝓝 (loc n)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun x => weight n x * (n+1) * profile n x)
      (g' := fun x => -4 * (-((n:ℝ)/2)^2 * weight n x * h x))
      (hu.mono fun x _ => dlf n x) (hu.mono fun x hx => (d.eq2 x hx).const_mul (-4)) 
    · filter_upwards [hu] with x hx
      have := wp n hx
      have := d.positive x hx
      apply mul_ne_zero (by norm_num)
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (wp n hx).ne')
        (d.positive x hx).ne'
    · have e : costFlux n 0 = 0 := by simp [costFlux]
      simpa only [e] using (dlf n 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · simpa using hA.const_mul (-4)
    · have h1 : profile n 0 = 1 := by
        simp [profile, div_self (show (n:ℝ) + 1 ≠ 0 by positivity)]
      have h2 : Tendsto (profile n) (𝓝[>] 0) (𝓝 1) := by
        simpa only [h1] using ((profile_cont n).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      have lim := (h2.const_mul ((n:ℝ)+1)).div (hh.const_mul ((n:ℝ)^2)) (by positivity)
      simp only [mul_one] at lim
      refine lim.congr' ?_
      filter_upwards [hu] with x hx
      have := wp n hx
      have := d.positive x hx
      simp only [Pi.div_apply]
      field_simp
      ring
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f := shiftCost) (g := fun x => 4*(1-h x))
    (f' := fun x => costFlux n x / weight n x)
    (g' := fun x => 4*(-(A x / weight n x)))
    (hu.mono fun _ hx => dl n hx)
    (hu.mono fun _ hx => ((d.eq1 _ hx).const_sub 1).const_mul _)
  · filter_upwards [hu] with x hx
    exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (div_ne_zero
      (d.negative hx).ne (wp n hx).ne'))
  · have hc : Continuous shiftCost := continuous_cosh.log (fun x => (cosh_pos x).ne')
    simpa [shiftCost] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · simpa using (hh.const_sub 1).const_mul (4 : ℝ)
  · refine ht.congr' ?_
    filter_upwards [hu] with x hx
    have := wp n hx
    have := d.negative hx
    field_simp

theorem high_slope (d : Overlap n h A) (hn : 3 ≤ n) :
    IsGLB (slopeQuotient h '' Ioi 0) (loc n) ∧
      ∀ u, 0 < u → loc n < slopeQuotient h u := by
  have e (u : ℝ) (hu : 0 < u) : loc n < slopeQuotient h u := by
    have hh := slope_compare (ε := 1) d hu (by
      intro y hy
      rw [one_mul]
      apply high_dimension (by exact_mod_cast hn)
      exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh y))⟩)
    linarith
  refine ⟨⟨?_, ?_⟩, e⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (e x hx).le
  · intro b hb
    apply ge_of_tendsto (local_slope d)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb (mem_image_of_mem _ hx)

theorem low_slope (d : Overlap n h A) (hn : n ≤ 2) :
    sInf (slopeQuotient h '' Ioi 0) < loc n := by
  have hh := low_near_zero (n:=(n:ℝ)) ⟨by exact_mod_cast d.dim, by exact_mod_cast hn⟩
  obtain ⟨u, hu, hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hh)
  have e := slope_compare (ε := -1) d hu (by
    intro y hy
    rw [neg_one_mul, neg_pos]
    exact hneg hy)
  have b : BddBelow (slopeQuotient h '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (log_nonneg (one_le_cosh _))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (d.below hx).le))
  exact lt_of_le_of_lt (csInf_le b (mem_image_of_mem _ (mem_Ioi.mpr hu))) (by linarith)
end Wronskian
/-! Sharpness of the power in the Mazur comparison on nonnegative unit
vectors. The test pair is (x,y,z) and (x,z,y) on three atoms. -/
section SharpExponent
variable {p e : ℝ}

private theorem small_scale (C : ℝ) (hC : 0 < C) (he : e < max 2 p) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ 32*C*t^(max 2 p) < t^e := by
  have hm := sub_pos.mpr he
  have hx : 0 < (32*C)⁻¹ := by positivity
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/4)
    (Real.rpow_pos_of_pos hx (max 2 p - e)⁻¹))
  have h := Real.rpow_lt_rpow ht.le (lt_min_iff.mp hu).2 hm
  rw [Real.rpow_inv_rpow hx.le hm.ne', Real.rpow_sub ht] at h
  rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  exact ⟨t, ht, (lt_min_iff.mp hu).1, by linarith⟩

private theorem choose_shift (hp : 1 < p) {t : ℝ} (ht : 0 < t) (hu : t < 1/4) :
    ∃ y z : ℝ, 0 ≤ z ∧ y-z = t ∧ y^p+z^p ≤ 1 ∧
      (y^(p/2)-z^(p/2))^2 ≤ 16*t^(max 2 p) := by
  have hp' : 0 < p := by linarith
  have h2 : 0 < p/2 := by linarith
  rcases le_total 2 p with h | h
  · refine ⟨t,0,le_rfl,sub_zero _, ?_, ?_⟩
    · rw [Real.zero_rpow hp'.ne', add_zero]
      exact Real.rpow_le_one ht.le (by linarith) hp'.le
    · rw [max_eq_right h, Real.zero_rpow h2.ne', sub_zero, ← Real.rpow_two,
        ← Real.rpow_mul ht.le, div_mul_cancel₀ _ two_ne_zero]
      linarith [Real.rpow_nonneg ht.le p]
  · let z : ℝ := 1/4
    have hz : 0 < z := by norm_num [z]
    have hz1 : z ≤ 1 := by norm_num [z]
    have htz : t+z ≤ 1 := by unfold z; linarith
    refine ⟨t+z, z, hz.le, add_sub_cancel_right _ _, ?_, ?_⟩
    · have h1 := Real.rpow_le_self_of_le_one (add_pos ht hz).le htz hp.le
      have h2' := Real.rpow_le_self_of_le_one hz.le hz1 hp.le
      unfold z at *
      linarith
    · have hlo := Real.rpow_le_rpow hz.le (le_add_of_nonneg_left ht.le) h2.le
      have hu' : ((t+z)/z) ^ (p/2) ≤ (t+z)/z :=
        Real.rpow_le_self_of_one_le ((one_le_div hz).mpr (le_add_of_nonneg_left ht.le))
          (by linarith)
      rw [Real.div_rpow (add_pos ht hz).le hz.le,
        div_le_div_iff₀ (by positivity) hz] at hu'
      have h3 : (t+z)^(p/2)-z^(p/2) ≤ 4*t := by
        have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hz.le hz1 h2.le) ht.le
        unfold z at *
        linarith
      rw [max_eq_left h, Real.rpow_two]
      nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hlo) h3 2]

/-- No positive exponent smaller than max(2,p) works uniformly, even
for just one component of a pair and even on the positive cone. -/
theorem optimal_exponent (hp : 1 < p) (he : 0 < e) (he' : e < max 2 p)
    (C : ℝ) (hC : 0 < C) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x^p+y^p+z^p = 1 ∧
      C * (2*(y^(p/2)-z^(p/2))^2) < ((2*|y-z|^p)^(1/p))^e := by
  have hp' : 0 < p := by linarith
  obtain ⟨t,ht,hu,h⟩ := small_scale C hC he'
  obtain ⟨y,z,hz,heq,hle,he2⟩ := choose_shift hp ht hu
  let r := 1-(y^p+z^p)
  have hr : 0 ≤ r := sub_nonneg.mpr hle
  refine ⟨r^p⁻¹,y,z,Real.rpow_nonneg hr _, by linarith, hz, ?_, ?_⟩
  · rw [Real.rpow_inv_rpow hr hp'.ne']
    unfold r
    ring
  · rw [heq, abs_of_pos ht, one_div]
    have h1 : t ≤ (2*t^p) ^ p⁻¹ := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg ht.le p)
        (show t^p ≤ 2*t^p by linarith [Real.rpow_nonneg ht.le p]) (inv_nonneg.mpr hp'.le)
      rwa [Real.rpow_rpow_inv ht.le hp'.ne'] at hh
    apply lt_of_lt_of_le _ (Real.rpow_le_rpow ht.le h1 he.le)
    nlinarith only [h, mul_le_mul_of_nonneg_left he2 hC.le]
end SharpExponent
/-! Concentration cost. The variables s and t are the Mazur radius
and the cosine of the phase, respectively. -/
section Concentration
variable {q s t l : ℝ}

def cost (q s t : ℝ) := s^2/q + (1 - 1/q) - t*s^(2/q)
def displacement (s t : ℝ) := 1 + s^2 - 2*s*t
def kappa (q : ℝ) := min 1 (q-1) / q

private theorem reciprocal {k : ℝ} (hs : 0 < s) :
    s^2 * (s⁻¹)^(2-k) = s^k := by
  rw [Real.inv_rpow hs.le, Real.rpow_sub hs, Real.rpow_two, inv_div]
  field_simp

private theorem tangent {k : ℝ} (hk : 0 < k) (hk2 : k < 2) (hs : 0 ≤ s) :
    (k ≤ 1 → (2-k)*s + (k-1)*s^2 ≤ s^k ∧ s^k ≤ 1 + k*(s-1)) ∧
    (1 ≤ k → 1 + k*(s-1) ≤ s^k ∧ s^k ≤ (2-k)*s + (k-1)*s^2) := by
  have a {x z : ℝ} (hx : 0 ≤ x) (hz : 1 ≤ z) : 1 + z*(x-1) ≤ x^z := by
    simpa only [show 1+(x-1)=x by ring] using one_add_mul_self_le_rpow_one_add
      (show -1 ≤ x-1 by linarith) hz
  have b {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1) : x^z ≤ 1 + z*(x-1) := by
    simpa only [show 1+(x-1)=x by ring] using rpow_one_add_le_one_add_mul_self
      (show -1 ≤ x-1 by linarith) hz hz'
  rcases hs.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow hk.ne']
    constructor <;> intro h <;> constructor <;> linarith
  have h : s^2 * (1+(2-k)*(s⁻¹-1)) = (2-k)*s+(k-1)*s^2 := by field_simp; ring
  constructor
  · intro h1
    have e := mul_le_mul_of_nonneg_left (a (inv_nonneg.mpr hs)
      (show 1 ≤ 2-k by linarith)) (sq_nonneg s)
    rw [h, reciprocal he] at e
    exact ⟨e,b hs hk.le h1⟩
  · intro h1
    have e := mul_le_mul_of_nonneg_left (b (inv_nonneg.mpr hs)
      (show 0 ≤ 2-k by linarith) (by linarith)) (sq_nonneg s)
    rw [h, reciprocal he] at e
    exact ⟨a hs h1,e⟩

theorem positive_cost (hq : 1 < q) (hs : 0 ≤ s) :
    kappa q * displacement s 1 ≤ cost q s 1 ∧
      cost q s 1 ≤ (1 - kappa q) * displacement s 1 := by
  have hp : 0 < q := by linarith
  have h := tangent (show 0 < 2/q by positivity) ((div_lt_iff₀ hp).mpr (by linarith)) hs
  unfold kappa cost displacement
  rcases le_total 2 q with e | e
  · rw [min_eq_left (by linarith : 1 ≤ q-1)]
    obtain ⟨a,b⟩ := h.1 ((div_le_one hp).mpr e)
    simp only [div_eq_mul_inv] at a b ⊢
    constructor <;> linarith
  · rw [min_eq_right (by linarith : q-1 ≤ 1), show (q-1)/q = 1-1/q by field_simp]
    obtain ⟨a,b⟩ := h.2 ((one_le_div hp).mpr e)
    simp only [div_eq_mul_inv] at a b ⊢
    constructor <;> linarith

def ConcentrationBounds (q : ℝ) : Set ℝ :=
  {l | ∀ s : ℝ, 0 ≤ s → l * displacement s 1 ≤ cost q s 1}

theorem kappa_exact (hq : 1 < q) : IsGreatest (ConcentrationBounds q) (kappa q) := by
  have hp : 0 < q := by linarith
  refine ⟨fun _ hs => (positive_cost hq hs).1, ?_⟩
  intro l hl
  have h0 := hl 0 le_rfl
  simp [displacement, cost, Real.zero_rpow (show 2/q ≠ 0 by positivity)] at h0
  have h1 : l ≤ 1/q := by
    by_contra! he
    have hl' : 0 < l := (by positivity : 0 < 1/q).trans he
    obtain ⟨s, hs⟩ := exists_gt (max 1 ((2*l+1)/(l-1/q)))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hs
    have hs0 : 0 < s := by linarith
    have h := hl s hs0.le
    have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by linarith : 0 < l-1/q)).mp hb) hs0
    unfold cost displacement at h
    simp only [div_eq_mul_inv] at h e
    linarith only [h, e, Real.rpow_nonneg hs0.le (2*q⁻¹), ha, hl', show 0 < q⁻¹ by positivity]
  rw [kappa, le_div_iff₀ hp, le_min_iff]
  exact ⟨(le_div_iff₀ hp).mp h1, (le_div_iff₀ hp).mp
    (by rw [show (q-1)/q=1-1/q by field_simp]; simpa using h0)⟩

private theorem phase_interpolation (ht : t ∈ Icc (-1:ℝ) 1)
    (h1 : l * displacement s 1 ≤ cost q s 1)
    (h2 : l * displacement s (-1) ≤ cost q s (-1)) :
    l * displacement s t ≤ cost q s t := by
  have a := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+t by linarith [ht.1])
  have b := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-t by linarith [ht.2])
  unfold cost displacement at *
  linarith only [a,b]

theorem phase_extrema (hq : 1 < q) :
    (∀ s, 0 ≤ s → ∀ t ∈ Icc (-1:ℝ) 1, l * displacement s t ≤ cost q s t) ↔
      l ≤ kappa q ∧ ∀ s, 0 ≤ s → l * (1+s)^2 ≤ cost q s (-1) := by
  constructor
  · intro h
    refine ⟨(kappa_exact hq).2 (fun s hs => h s hs 1 (by norm_num)), ?_⟩
    intro s hs
    rw [show (1+s)^2 = displacement s (-1) by unfold displacement; ring]
    exact h s hs _ (by norm_num)
  · rintro ⟨h1,h2⟩ s hs t ht
    apply phase_interpolation ht
    · have he : 0 ≤ displacement s 1 := by unfold displacement; nlinarith [sq_nonneg (s-1)]
      exact (mul_le_mul_of_nonneg_right h1 he).trans (positive_cost hq hs).1
    · rw [show displacement s (-1) = (1+s)^2 by unfold displacement; ring]
      exact h2 _ hs
end Concentration
section PhaseCost

theorem phase_cost {q s t : ℝ} (hq : 1 < q) (hs : 0 ≤ s) (ht : t ∈ Icc (-1:ℝ) 1) :
    kappa q / 2 * displacement s t ≤ cost q s t ∧
      cost q s t ≤ 2 * displacement s t := by
  have hp : 0 < q := by linarith
  have hk : 0 < kappa q := div_pos (lt_min zero_lt_one (by linarith)) hp
  have hm : kappa q ≤ 1/q := div_le_div_of_nonneg_right (min_le_left _ _) hp.le
  have hm' : kappa q ≤ 1-1/q := by
    rw [show 1-1/q=(q-1)/q by field_simp]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hp.le
  obtain ⟨h1,h2⟩ := positive_cost hq hs
  have hd : 0 ≤ displacement s 1 := by unfold displacement; nlinarith [sq_nonneg (s-1)]
  have hl : kappa q / 2 * displacement s (-1) ≤ cost q s (-1) := by
    unfold displacement cost
    simp only [div_eq_mul_inv] at hm hm' ⊢
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg s), hm',
      mul_nonneg hk.le (sq_nonneg (s-1)), Real.rpow_nonneg hs (2*q⁻¹)]
  have hu : cost q s (-1) ≤ 2 * displacement s (-1) := by
    have he := rpow_one_add_le_one_add_mul_self (s := s^2-1) (by nlinarith)
      (show 0 ≤ 1/q by positivity) ((div_le_one hp).mpr hq.le)
    rw [show 1+(s^2-1)=s^2 by ring, ← Real.rpow_two, ← Real.rpow_mul hs,
      ← mul_div_assoc, mul_one] at he
    rw [Real.rpow_two s] at he
    have ha := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hq.le) (sq_nonneg s)
    unfold cost displacement
    simp only [div_eq_mul_inv] at he ha ⊢
    linarith only [ha,he,hs,show 0 < q⁻¹ by positivity]
  refine ⟨phase_interpolation ht ((mul_le_mul_of_nonneg_right (half_le_self hk.le) hd).trans h1)
    hl, ?_⟩
  have h := h2.trans (mul_le_mul_of_nonneg_right (by linarith : 1 - kappa q ≤ 2) hd)
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+t by linarith [ht.1])
  have b := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-t by linarith [ht.2])
  unfold cost displacement at *
  linarith only [a,b]

theorem phase_quantitative {s c₀ T D d e C : ℝ} (hc : c₀ < 1)
    (h1 : 4-2*s ≤ 4*T/(1-c₀)) (h2 : T ≤ 4*D+2*C*e)
    (h3 : d ≤ 2*e+2*(4-2*s)) :
    d ≤ 2*e+(32*D+16*C*e)/(1-c₀) := by
  have ht := (le_div_iff₀ (sub_pos.mpr hc)).mp h1
  rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hc)]
  linarith only [ht, h2, mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hc.le)]

end PhaseCost
end HlsLean.Stability
