import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.SmoothAnalyticHessian
import HlsLean.Foundations.Theorem6IFTCompletion
import HlsLean.Foundations.ConformalAndEndpointLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Batteries.Tactic.OpenPrivate
import Lean.Util.CollectAxioms

/-!
# Conformal curvature in affine coordinates

The unweighted point is a corner of the parameter domain. We use a smooth
ambient representative agreeing with the sharp value near that corner on
every admissible point. The order tangent and the fixed-order tilt are
different directions.

For fixed order we first work on the cylinder. The two logarithmic
probability densities have affine tails and a twice differentiable
bounded remainder. Differentiating their normalized Euler equations
twice eliminates the second density derivatives by mass conservation.
The degree-zero convolution identity generates the higher eigenmodes by
differentiation in log radius. We prove the needed Parseval identity by
polynomial approximation of the logarithms, so no general completeness
assumption on spherical harmonics is required.

The first variation in a fixed-order direction is constant along the
Lieb family. This gives the mixed terms. The pure order derivative comes
from the sharp Gamma formula, and polarization gives all real velocities.
-/

noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal ContDiff ZeroAtInfty RealInnerProductSpace

namespace HlsLean.ConformalHessian

open PureBare PureBareCoreEquiv Foundations.StabilityFull
open private gamma_analytic ratio_first
  ratio_second psiDiff triTerm
  beta_variance from HlsLean.Foundations.ConformalAndEndpointLimit
open private ray ray_first ray_second
  ray_in ray_lim ray_hasDeriv from HlsLean.Foundations.SmoothAnalyticHessian
open ConformalEndpoint SmoothAnalytic

variable {n : ℕ} {α : ℝ}

/-! ## The order coefficient, with trigamma defined by two derivatives -/

private def psi₁ := deriv (deriv (Real.log ∘ Real.Gamma))

private theorem trigamma_diff {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    psi₁ x - psi₁ (x+b) = ∑' k : ℕ, triTerm b k x := by
  let F := Real.log ∘ Real.Gamma
  have reg {z : ℝ} (hz : 0 < z) : AnalyticAt ℝ F z :=
    (gamma_analytic hz).log (Real.Gamma_pos_of_pos hz)
  have h : psiDiff b =ᶠ[𝓝 x] fun y => deriv F y - deriv F (y+b) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have d := ((reg (add_pos hy hb)).differentiableAt.hasDerivAt.comp y
      ((hasDerivAt_id' y).add_const b))
    rw [mul_one] at d
    exact (ratio_first hb hy).unique ((reg hy).differentiableAt.hasDerivAt.sub d)
  have d := (reg (add_pos hx hb)).deriv.differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const b)
  rw [mul_one] at d
  exact (((reg hx).deriv.differentiableAt.hasDerivAt.sub d).congr_of_eventuallyEq h).unique
    (ratio_second hb hx).1

private def orderCoeff (n : ℕ) (α : ℝ) :=
  (1 / 4 : ℝ) * (psi₁ (α/2) - psi₁ (((n:ℝ)+α)/2))

private theorem orderCoeff_spec (ha : 0 < α) (han : α < n) :
    orderCoeff n α = 1/4 * Stability.variance (betaProbMeasure (α/2) ((n:ℝ)/2)) log ∧
    0 < orderCoeff n α := by
  have pn := half_pos (ha.trans han)
  have pa := half_pos ha
  unfold orderCoeff
  rw [show ((n:ℝ)+α)/2 = α/2 + n/2 by ring, trigamma_diff pa pn, beta_variance pa pn]
  exact ⟨rfl, mul_pos (by norm_num) (ratio_second pn pa).2.2⟩

/-! ## The spectral series -/

private def plusTerm (n : ℕ) (α : ℝ) (l : ℕ) :=
  if 2 ≤ l ∧ Even l then logMomentSq n l * resolventPlus n α l else 0

private def minusTerm (n : ℕ) (α : ℝ) (l : ℕ) :=
  if 2 ≤ l ∧ Even l then logMomentSq n l * resolventMinus n α l else 0

private def oddTerm (n : ℕ) (α : ℝ) (l : ℕ) :=
  if 1 ≤ l ∧ Odd l then logMomentSq n l * resolventMinus n α l else 0

private def evenTerm (n : ℕ) (α b d : ℝ) (l : ℕ) :=
  if 2 ≤ l ∧ Even l then
    logMomentSq n l * (b^2 * resolventPlus n α l + d^2 * resolventMinus n α l)
  else 0

private theorem even_hasSum (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) (b d : ℝ) :
    HasSum (evenTerm n α b d)
      (b^2 * conformalEvenPlusCoeff n α + d^2 * conformalEvenMinusCoeff n α) := by
  have p : HasSum (plusTerm n α) (conformalEvenPlusCoeff n α) :=
    (summable_conformalEvenPlus hn ha han).hasSum
  have m : HasSum (minusTerm n α) (conformalEvenMinusCoeff n α) :=
    (summable_conformalEvenMinus hn ha han).hasSum
  refine ((p.mul_left (b^2)).add (m.mul_left (d^2))).congr_fun fun l => ?_
  simp only [evenTerm, plusTerm, minusTerm]
  split <;> ring

private theorem eigRatio (ha : 0 < α) (han : α < n) (l : ℕ) :
    conformalEig n α (l+1) / conformalEig n α l =
      ((l:ℝ) + ((n:ℝ)-α)/2) / ((l:ℝ) + ((n:ℝ)+α)/2) := by
  have p := (conformalEig_pos ha han l).ne'
  rw [eq_comm, eq_div_iff p]
  unfold conformalEig
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm,
    add_comm (l:ℝ), add_comm (l:ℝ), mul_comm]

private theorem tilt_hasSum (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    HasSum (fun l : ℕ => if 1 ≤ l then logMomentSq n l * resolventMinus n α l else 0)
      (conformalEvenMinusCoeff n α + conformalOddMinusCoeff n α) := by
  have m : HasSum (minusTerm n α) (conformalEvenMinusCoeff n α) :=
    (summable_conformalEvenMinus hn ha han).hasSum
  have o : HasSum (oddTerm n α) (conformalOddMinusCoeff n α) :=
    (summable_conformalOddMinus hn ha han).hasSum
  refine (m.add o).congr_fun fun l => ?_
  simp only [minusTerm, oddTerm, Nat.odd_iff, Nat.even_iff]
  split_ifs <;> first | ring1 | omega

private def changeOrder (n : ℕ) (v : Coordinates) :=
  (n:ℝ) * (v.1 + v.2.1) + v.2.2.1 + v.2.2.2

private def tilt (n : ℕ) (v : Coordinates) := (n:ℝ) * (v.1 - v.2.1)

private theorem expansion (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) (v : Coordinates) :
    let b := v.2.2.1 + v.2.2.2
    let d := tilt n v
    let c := d + v.2.2.1 - v.2.2.2
    conformalHessian n α v =
      changeOrder n v ^ 2 * orderCoeff n α +
      1/2 * (∑' l, evenTerm n α b d l) +
      c^2 / 2 * ∑' l, oddTerm n α l := by
  intro b d c
  rw [(orderCoeff_spec ha han).1, (even_hasSum hn ha han b d).tsum_eq]
  change _ = _ + _ + c^2 / 2 * conformalOddMinusCoeff n α
  simp only [conformalHessian, changeOrder, c, d, b, tilt]
  ring

/-! ## Ambient second derivatives of the sharp value -/

private def Represents (e : BareExponents n) (L : Coordinates → ℝ) : Prop :=
  ContDiffAt ℝ ∞ L (coordinates e) ∧
  ∀ᶠ y in 𝓝 (coordinates e), ∀ d : BareExponents n, coordinates d = y →
    L y = log (sharpSWConstant d).toReal

private theorem representative (e : BareExponents n) :
    ∃ L : Coordinates → ℝ, Represents e L ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (coordinates e)) (coordinates e) ∧
      ∀ v : Coordinates, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) (coordinates e) v v := by
  obtain ⟨L,hd,he,hf,hp⟩ := Thm6IFT.bare_theorem_6_everywhere_hessian_pos_def (toBare e)
  exact ⟨L,⟨hd,he.mono fun y h d => h (toBare d)⟩,hf,hp⟩

private def tangent (n : ℕ) : Coordinates := (1/(2*(n:ℝ)), 1/(2*(n:ℝ)), 0, 0)

private theorem tangent_order (hn : 1 ≤ n) : changeOrder n (tangent n) = 1 := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  simp only [changeOrder,tangent,add_zero]
  field_simp
  ring

private theorem base_coord (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    coordinates (liebDiagonalExponents n hn α ha han) =
      (conformalTheta n α, conformalTheta n α, 0, 0) := by
  simp only [coordinates,liebDiagonalExponents,conformalTheta,one_div,inv_div]

private theorem tangent_coord (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (n:ℝ)) :
    coordinates (liebDiagonalExponents n hn t ht.1 ht.2) =
      ray (coordinates (liebDiagonalExponents n hn α ha han)) (tangent n) (t-α) := by
  rw [base_coord, base_coord]
  ext <;> simp [ray, tangent, conformalTheta] <;> ring

private theorem order_hessian (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {L : Coordinates → ℝ} (h : Represents (liebDiagonalExponents n hn α ha han) L) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    fderiv ℝ (fderiv ℝ L) y (tangent n) (tangent n) = orderCoeff n α := by
  intro y
  let C := fun t : ℝ => if ht : t ∈ Ioo (0:ℝ) (n:ℝ)
      then (sharpSWConstant (liebDiagonalExponents n hn t ht.1 ht.2)).toReal else 0
  have a : α ∈ Ioo (0:ℝ) (n:ℝ) := ⟨ha,han⟩
  have H : deriv (deriv (log ∘ C)) α = conformalHessian n α (tangent n) :=
    diagonal_order_hessian hn a
  have h₂ : ContDiffAt ℝ 2 L y := h.1.of_le (by decide)
  let r := ray y (tangent n)
  have sub : ∀ t : ℝ, HasDerivAt (fun s => s - α) 1 t :=
    fun t => (hasDerivAt_id' t).sub_const _
  have z : Tendsto (fun t => t - α) (𝓝 α) (𝓝 0) := by
    simpa using (sub α).continuousAt.tendsto
  have eq : (log ∘ C) =ᶠ[𝓝 α] fun t => L (r (t-α)) := by
    filter_upwards [isOpen_Ioo.mem_nhds a, (ray_lim y (tangent n) |>.comp z).eventually h.2]
      with t ht he
    simp only [Function.comp_apply, C, dite_eq_left ht]
    exact (he _ (tangent_coord hn ha han ht)).symm
  have diff : deriv (log ∘ C) =ᶠ[𝓝 α] fun t => fderiv ℝ L (r (t-α)) (tangent n) := by
    filter_upwards [eq.eventuallyEq_nhds, z.eventually (ray_first h₂ (tangent n))] with t he hd
    have g := hd.comp t (sub t)
    rw [mul_one] at g
    exact (g.congr_of_eventuallyEq he).deriv
  have d := (ray_second h₂ (tangent n)).comp_of_eq α (sub α) (sub_self α).symm
  rw [mul_one] at d
  rw [diff.deriv_eq] at H
  have H' := d.deriv.symm.trans H
  rw [H', (orderCoeff_spec ha han).1]
  simp only [conformalHessian, tangent, sub_self, add_zero, mul_zero,
    show (n:ℝ) * (1/(2*(n:ℝ)) + 1/(2*(n:ℝ))) = 1 by
      simpa only [changeOrder, tangent, add_zero] using tangent_order hn]
  ring

/-- Along the Lieb family the affine order is the parameter. -/
theorem pure_prop_conformal_hessian_order (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    let e := liebDiagonalExponents n hn α ha han
    let y := coordinates e
    let v : Coordinates := (1/(2*(n:ℝ)),1/(2*(n:ℝ)),0,0)
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let a := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    0 < a ∧ ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ d : BareExponents n, coordinates d = z →
        L z = Real.log (sharpSWConstant d).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      (∀ w : Coordinates, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y w w) ∧
      fderiv ℝ (fderiv ℝ L) y v v = a := by
  intro e y v ψ₁ a
  obtain ⟨L,h,hd,hp⟩ := representative e
  exact ⟨(orderCoeff_spec ha han).2,L,h.1,h.2,hd,hp,order_hessian hn ha han h⟩

/-- Absolute convergence and all strict signs in the spectral expansion. -/
theorem pure_prop_conformal_hessian_coefficients (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let Rp := fun l => (1+k l)/(1-θ*(1+k l))
    let Rm := fun l => (1-k l)/(1-θ*(1-k l))
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let A := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < A ∧
    (∀ l ≥ 2, 0 < a l * Rp l) ∧ (∀ l ≥ 1, 0 < a l * Rm l) ∧
    (∀ b d : ℝ, Summable (fun l => if 2 ≤ l ∧ Even l then
      a l * (b^2 * Rp l + d^2 * Rm l) else 0)) ∧
    Summable (fun l => if 1 ≤ l ∧ Odd l then a l * Rm l else 0) ∧
    Summable (fun l => if 1 ≤ l then a l * Rm l else 0) := by
  intro D k a θ Rp Rm ψ₁ A
  refine ⟨conformalEig_zero n α, ?_, eigRatio ha han, conformalEig_strictAnti ha han,
    conformalEig_pos ha han, (orderCoeff_spec ha han).2,
    fun _ hl => mul_pos (logMomentSq_pos hn) (resolventPlus_pos hn ha han hl),
    fun _ hl => mul_pos (logMomentSq_pos hn) (resolventMinus_pos hn ha han hl),
    fun b d => (even_hasSum hn ha han b d).summable, summable_conformalOddMinus hn ha han,
    (tilt_hasSum hn ha han).summable⟩
  simp only [k, ascPochhammer_one, Polynomial.eval_X]
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]

/-! ## Test functions on the logarithmic radius

All functions evaluated by a marginal below grow more slowly than every
exponential. This algebra includes the two logarithms and both derivatives
of the logarithmic densities in the median chart.
-/

open Thm6IFT
open private abs_decay bounded_remainder from HlsLean.Foundations.TailsAndChart

private abbrev Test := ℝ → ℝ

private def Moderate (f : Test) : Prop :=
  Continuous f ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖f t‖ ≤ C * exp (r * |t|)

namespace Moderate

variable {f g : Test}

private theorem bounded (hc : Continuous f) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) : Moderate f := by
  have hp := (norm_nonneg _).trans (hb 0)
  refine ⟨hc,fun r hr => ⟨C,hp,fun t => (hb t).trans ?_⟩⟩
  exact le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by positivity))

private theorem const (c : ℝ) : Moderate (fun _ => c) :=
  bounded continuous_const (fun _ => le_refl ‖c‖)

private theorem one : Moderate 1 := const 1

private theorem id : Moderate (fun t => t) := by
  refine ⟨continuous_id,fun r hr => ⟨r⁻¹,by positivity,fun t => ?_⟩⟩
  rw [Real.norm_eq_abs,← div_eq_inv_mul,le_div_iff₀' hr]
  linarith [Real.add_one_le_exp (r * |t|)]

private theorem add (hf : Moderate f) (hg : Moderate g) :
    Moderate (f+g) := by
  refine ⟨hf.1.add hg.1, fun r hr => ?_⟩
  obtain ⟨C,c,h⟩ := hf.2 r hr
  obtain ⟨D,d,j⟩ := hg.2 r hr
  refine ⟨C+D,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h t) (j t))

private theorem neg (hf : Moderate f) : Moderate (-f) := by
  refine ⟨hf.1.neg,fun r hr => ?_⟩
  obtain ⟨C,c,h⟩ := hf.2 r hr
  exact ⟨C,c,fun t => by rw [Pi.neg_apply,norm_neg]; exact h t⟩

private theorem sub (hf : Moderate f) (hg : Moderate g) :
    Moderate (f-g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

private theorem mul (hf : Moderate f) (hg : Moderate g) :
    Moderate (f*g) := by
  refine ⟨hf.1.mul hg.1,fun r hr => ?_⟩
  obtain ⟨C,c,h⟩ := hf.2 _ (half_pos hr)
  obtain ⟨D,d,j⟩ := hg.2 _ (half_pos hr)
  refine ⟨C*D,by positivity,fun t => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul (h t) (j t) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves]

private theorem smul (r : ℝ) (hf : Moderate f) : Moderate (r • f) :=
  (const r).mul hf

private theorem pow (hf : Moderate f) (k : ℕ) : Moderate (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

private theorem bnd (F : Bnd) : Moderate F := bounded F.continuous F.norm_coe_le_norm

end Moderate

private def height (t : ℝ) := log (exp t + exp (-t))

private theorem height_deriv (t : ℝ) : HasDerivAt height (tanh t) t := by
  have h := ((Real.hasDerivAt_exp t).add (hasDerivAt_id' t).neg.exp).log (by change exp t + exp (-t) ≠ 0; positivity)
  rw [Real.tanh_eq]
  simpa only [mul_neg_one,sub_eq_add_neg,Pi.neg_apply,Pi.add_apply] using! h

private theorem tanh_deriv (t : ℝ) : HasDerivAt tanh (1-tanh t ^ 2) t := by
  have a := Real.hasDerivAt_exp t
  have b := (hasDerivAt_id' t).neg.exp
  have h := (a.sub b).div (a.add b) (by change exp t + exp (-t) ≠ 0; positivity)
  simp only [mul_neg_one,← sub_eq_add_neg,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,sub_neg_eq_add] at h
  simp_rw [Real.tanh_eq]
  convert! h using 1
  · exact funext Real.tanh_eq
  · field_simp

private theorem height_range (t : ℝ) : |t| ≤ height t ∧ height t ≤ |t| + log 2 := by
  have a := Real.exp_le_exp.mpr (le_abs_self t)
  have b := Real.exp_le_exp.mpr (neg_le_abs t)
  unfold height
  rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
  constructor
  · rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le
  · rw [← Real.exp_le_exp,Real.exp_log (by positivity),Real.exp_add,Real.exp_log (by norm_num)]
    linarith

private theorem height_good : Moderate height := by
  have h : Continuous height := continuous_iff_continuousAt.mpr fun t => (height_deriv t).continuousAt
  have j : Moderate (fun t : ℝ => |t|) := by
    refine ⟨continuous_id.abs,fun r hr => ?_⟩
    simpa only [Real.norm_eq_abs,abs_abs] using Moderate.id.2 r hr
  refine ⟨h,fun r hr => ?_⟩
  obtain ⟨C,c,hC⟩ := (j.add (.const (log 2))).2 r hr
  refine ⟨C,c,fun t => le_trans ?_ (hC t)⟩
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans (height_range t).1)]
  exact (height_range t).2.trans (le_abs_self _)

private theorem tanh_good : Moderate tanh := Moderate.bounded
  (continuous_iff_continuousAt.mpr fun t => (tanh_deriv t).continuousAt)
  (fun t => (abs_tanh_lt_one t).le)

private def bell (a r t : ℝ) := exp (a - r * height t)

private theorem bell_deriv (a r t : ℝ) :
    HasDerivAt (bell a r) (-r * tanh t * bell a r t) t := by
  simpa only [bell, neg_mul, mul_neg, mul_comm (Real.exp _)] using!
    (((height_deriv t).const_mul r).const_sub a).exp

private theorem bell_decay {r : ℝ} (hr : 0 < r) (a : ℝ) {f : Test} (hf : Moderate f) :
    Integrable (bell a r * f) ∧ ∃ M, ∀ t, ‖(bell a r * f) t‖ ≤ M := by
  obtain ⟨C,hc,h⟩ := hf.2 _ (half_pos hr)
  have hB (t : ℝ) : ‖(bell a r * f) t‖ ≤ exp (-(r/2)*|t|) * (C * exp a) := by
    rw [Pi.mul_apply,norm_mul,bell,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (h t) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,mul_left_comm (exp _),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Real.exp_le_exp]
    nlinarith [(height_range t).1]
  have hcont : Continuous (bell a r) :=
    continuous_iff_continuousAt.mpr fun t => (bell_deriv a r t).continuousAt
  refine ⟨((abs_decay (half_pos hr)).mul_const (C*exp a)).mono'
    (hcont.mul hf.1).aestronglyMeasurable (.of_forall hB), C*exp a, fun t => (hB t).trans ?_⟩
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))

/-- Linear notation for integration. The extension outside the integrable
subspace is immaterial. Every use as a Lebesgue integral is guarded by
an integrability proof. -/
private def intSpace : Submodule ℝ Test where
  carrier := {f : Test | Integrable f volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

private def intMap : intSpace →ₗ[ℝ] ℝ where
  toFun f := ∫ t, f.val t
  map_add' f g := integral_add f.property g.property
  map_smul' c f := integral_const_mul c f.val

private def primitive : Test →ₗ[ℝ] ℝ :=
  intMap.comp intSpace.subtype.leftInverse

private theorem primitive_eq {f : Test} (hf : Integrable f) :
    primitive f = ∫ t, f t := by
  let x : intSpace := ⟨f,hf⟩
  change intMap (intSpace.subtype.leftInverse (intSpace.subtype x)) = _
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr intSpace.subtype_injective)]
  rfl

private def expect (area₀ : ℝ) (m : Test) : Test →ₗ[ℝ] ℝ :=
  area₀ • (primitive.comp (LinearMap.mul ℝ Test m))

private theorem expect_eq {area₀ : ℝ} {m f : Test} (h : Integrable (m*f)) :
    expect area₀ m f = area₀ * ∫ t, m t * f t := by
  change area₀ * primitive (m*f) = _
  rw [primitive_eq h]
  rfl

private theorem conv_switch_aux {G f g : Test} (hG : Integrable G)
    (hf : Integrable f) (hg : Continuous g) {C : ℝ} (hc : ∀ t, ‖g t‖ ≤ C) :
    (∫ t, f t * TailsAndChart.conv G g t) = ∫ z, ∫ t, G z * f t * g (t-z) := by
  have j : Integrable (fun p : ℝ × ℝ => G p.2 * f p.1) := by
    simpa only [mul_comm] using! hf.mul_prod hG
  have i : Integrable (Function.uncurry (fun t z => G z * f t * g (t-z))) :=
    j.mul_bdd (hg.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (.of_forall fun p => hc _)
  rw [← integral_integral_swap i]
  simp only [TailsAndChart.conv,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun z => by dsimp only; ring))

private theorem conv_switch {G f g : Test} (hG : Integrable G) (hs : ∀ z, G (-z) = G z)
    (hf : Integrable f) (hg : Integrable g) (cf : Continuous f) (cg : Continuous g)
    {C D : ℝ} (hc : ∀ t, ‖f t‖ ≤ C) (hd : ∀ t, ‖g t‖ ≤ D) :
    (∫ t, f t * TailsAndChart.conv G g t) = ∫ t, g t * TailsAndChart.conv G f t := by
  rw [conv_switch_aux hG hf cg hd,conv_switch_aux hG hg cf hc,← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  rw [hs,← integral_add_right_eq_self (fun t => G z * f t * g (t - -z)) (-z)]
  exact integral_congr_ae (.of_forall fun t => by dsimp only; rw [add_sub_cancel_right,sub_eq_add_neg]; ring)

private theorem bell_cont (a r : ℝ) : Continuous (bell a r) :=
  continuous_iff_continuousAt.mpr fun t => (bell_deriv a r t).continuousAt

private theorem conv_deriv {G f f' : Test} (hG : Integrable G)
    (df : ∀ t, HasDerivAt f (f' t) t) (cf' : Continuous f')
    {C D : ℝ} (hc : ∀ t, ‖f t‖ ≤ C) (hd : ∀ t, ‖f' t‖ ≤ D) (t : ℝ) :
    HasDerivAt (TailsAndChart.conv G f) (TailsAndChart.conv G f' t) t := by
  have cf := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have hi (x : ℝ) : Integrable (fun z => G z * f (x-z)) := bounded_remainder hG cf hc x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x z => G z * f (x-z))
    (F' := fun x z => G z * f' (x-z)) (s := univ) univ_mem
    (.of_forall fun x => (hi x).aestronglyMeasurable) (hi t)
    (bounded_remainder hG cf' hd t).aestronglyMeasurable ?_ (hG.norm.mul_const D) ?_).2
  · exact .of_forall fun z x _ => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _))
  · refine .of_forall fun z x _ => ?_
    simpa only [Function.comp_def,mul_one] using
      ((df (x-z)).comp x ((hasDerivAt_id' x).sub_const z)).const_mul (G z)

/-! ## Zonal modes and the radial Funk–Hecke identity

The variable is z = tanh t. Differentiation commutes with convolution in
t. Applying it to the degree zero identity and then to each successive
mode yields the complete list of eigenvalues, including for n = 1.
-/

private def Zl (n : ℕ) : ℕ → Test
  | 0 => 1
  | 1 => tanh
  | j+2 => fun t => (((n:ℝ)+2*j+1) * tanh t * Zl n (j+1) t -
      (j+1:ℝ) * Zl n j t) / (n+j:ℝ)

private theorem zl_step (hn : 1 ≤ n) (j : ℕ) (t : ℝ) :
    ((n:ℝ)+j) * Zl n (j+2) t = ((n:ℝ)+2*j+1) * tanh t * Zl n (j+1) t -
      ((j:ℝ)+1) * Zl n j t := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  rw [Zl,mul_div_cancel₀ _ (by positivity)]

private theorem zl_good (n j : ℕ) : Moderate (Zl n j) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Zl]; exact .one
  | one => rw [Zl]; exact tanh_good
  | more j h k =>
    rw [Zl]
    have H := ((((tanh_good.smul ((n:ℝ)+2*j+1)).mul k).sub
      (h.smul ((j:ℝ)+1)))).smul ((n:ℝ)+j)⁻¹
    simpa only [div_eq_inv_mul] using! H

private theorem zl_diff (hn : 1 ≤ n) (j : ℕ) (t : ℝ) :
    HasDerivAt (Zl n j) (((n:ℝ)+j-1) * (tanh t * Zl n j t - Zl n (j+1) t)) t ∧
    HasDerivAt (Zl n (j+1)) (((j:ℝ)+1) * (Zl n j t - tanh t * Zl n (j+1) t)) t := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero =>
    simp only [Zl,Pi.one_apply,Nat.cast_zero,zero_add,mul_one,one_mul,sub_self,mul_zero,← sq]
    exact ⟨hasDerivAt_const t (1:ℝ),tanh_deriv t⟩
  | succ j ih =>
    have h := zl_step hn j t
    constructor
    · convert! ih.2 using 1
      push_cast
      linear_combination -h
    · have d := (((((tanh_deriv t).const_mul ((n:ℝ)+2*j+1)).mul ih.2).sub
        (ih.1.const_mul ((j:ℝ)+1))).div_const ((n:ℝ)+j))
      rw [show Zl n (j+1+1) = (fun x => (((n:ℝ)+2*j+1) * tanh x * Zl n (j+1) x -
        ((j:ℝ)+1) * Zl n j x) / ((n:ℝ)+j)) from rfl]
      convert! d using 1
      push_cast
      field_simp
      ring

private def raised (n : ℕ) (r : ℝ) (j : ℕ) : Test :=
  (((j:ℝ)+1)*((n:ℝ)+j-r)/((n:ℝ)+2*j+1)) • Zl n j -
  ((r+j+1)*((n:ℝ)+j)/((n:ℝ)+2*j+1)) • Zl n (j+2)

private theorem raised_good (n : ℕ) (r : ℝ) (j : ℕ) : Moderate (raised n r j) :=
  ((zl_good n j).smul _).sub ((zl_good n (j+2)).smul _)

private theorem raised_eq (hn : 1 ≤ n) (r : ℝ) (j : ℕ) (t : ℝ) :
    raised n r j t = ((j:ℝ)+1)*Zl n j t - (r+j+1)*tanh t*Zl n (j+1) t := by
  simp only [raised,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination -(r+j+1) * zl_step hn j t

private theorem bell_zl_deriv (hn : 1 ≤ n) (a r : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (bell a r * Zl n (j+1)) ((bell a r * raised n r j) t) t := by
  convert! (bell_deriv a r t).mul (zl_diff hn j t).2 using 1
  simp only [Pi.mul_apply,raised_eq hn]
  ring

open TailsAndChart (conv)

private def op (G : Test) : Test →ₗ[ℝ] Test where
  toFun f t := primitive (fun z => G z * f (t-z))
  map_add' f g := by
    funext t
    change primitive _ = primitive _ + primitive _
    rw [← map_add]
    exact congrArg primitive (funext fun z => mul_add _ _ _)
  map_smul' c f := by
    funext t
    change primitive _ = c • primitive _
    rw [← map_smul]
    exact congrArg primitive (funext fun z => mul_left_comm _ _ _)

private theorem op_eq {G : Test} (hg : Integrable G) {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f : Test} (hf : Moderate f) :
    op G (bell a r * f) = conv G (bell a r * f) := by
  obtain ⟨M,hM⟩ := (bell_decay hr a hf).2
  funext t
  exact primitive_eq (bounded_remainder hg ((bell_cont a r).mul hf.1) hM t)

private theorem op_deriv {G : Test} (hg : Integrable G) {r : ℝ} (hr : 0 < r)
    (a : ℝ) {f g : Test} (hf : Moderate f) (hd : Moderate g)
    (h : ∀ t, HasDerivAt (bell a r * f) ((bell a r * g) t) t) (t : ℝ) :
    HasDerivAt (op G (bell a r * f)) (op G (bell a r * g) t) t := by
  rw [op_eq hg hr a hf,op_eq hg hr a hd]
  obtain ⟨M,hM⟩ := (bell_decay hr a hf).2
  obtain ⟨N,hN⟩ := (bell_decay hr a hd).2
  exact conv_deriv hg h ((bell_cont a r).mul hd.1) hM hN t

private theorem eigStep (ha : 0 < α) (han : α < n) (j : ℕ) :
    conformalEig n α (j+1) * (((n:ℝ)+α)/2 + j) =
      conformalEig n α j * (((n:ℝ)-α)/2 + j) := by
  have h := eigRatio ha han j
  rw [div_eq_div_iff (conformalEig_pos ha han j).ne' (by positivity),
    add_comm (j:ℝ),add_comm (j:ℝ),mul_comm _ (conformalEig n α j)] at h
  exact h

private theorem eig_raised (ha : 0 < α) (han : α < n) (j : ℕ)
    (S T : Test →ₗ[ℝ] Test)
    (h : S (Zl n j) = conformalEig n α j • T (Zl n j))
    (d : S (raised n (((n:ℝ)+α)/2) j) =
      conformalEig n α (j+1) • T (raised n (((n:ℝ)-α)/2) j)) :
    S (Zl n (j+2)) = conformalEig n α (j+2) • T (Zl n (j+2)) := by
  let p := ((n:ℝ)-α)/2
  let q := ((n:ℝ)+α)/2
  let k := conformalEig n α
  have pn := ha.trans han
  have eq₁ : (((j:ℝ)+1)*(n+j-q)/(n+2*j+1)) * k j =
      k (j+1) * (((j:ℝ)+1)*(n+j-p)/(n+2*j+1)) := by
    unfold p q k
    field_simp
    linear_combination -2 * eigStep ha han j
  have eq₂ : ((q+j+1)*(n+j)/(n+2*j+1)) * k (j+2) =
      k (j+1) * ((p+j+1)*(n+j)/(n+2*j+1)) := by
    have hh := eigStep ha han (j+1)
    push_cast at hh
    unfold p q k
    field_simp
    linear_combination 2 * hh
  have ne : ((q+j+1)*(n+j)/(n+2*j+1)) ≠ 0 := by unfold q; positivity
  change S (raised n q j) = k (j+1) • T (raised n p j) at d
  change S (Zl n j) = k j • T (Zl n j) at h
  simp only [raised,map_sub,map_smul,h,smul_sub,smul_smul,eq₁,← eq₂] at d
  exact smul_right_injective _ ne (by dsimp only; rw [smul_smul]; exact sub_right_inj.mp d)

private theorem funk_hecke (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) {G : Test}
    (hg : Integrable G) {a b : ℝ}
    (h : conv G (bell a (((n:ℝ)+α)/2)) = bell b (((n:ℝ)-α)/2)) (l : ℕ) :
    op G (bell a (((n:ℝ)+α)/2) * Zl n l) =
      conformalEig n α l • (bell b (((n:ℝ)-α)/2) * Zl n l) := by
  let p := ((n:ℝ)-α)/2
  let q := ((n:ℝ)+α)/2
  have hp : 0 < p := half_pos (sub_pos.mpr han)
  have hq : 0 < q := by unfold q; positivity
  let S := (op G).comp (LinearMap.mul ℝ Test (bell a q))
  let T := LinearMap.mul ℝ Test (bell b p)
  change S (Zl n l) = conformalEig n α l • T (Zl n l)
  have h₀ : op G (bell a q * 1) = bell b p := by
    rw [op_eq hg hq a Moderate.one,mul_one]
    exact h
  induction l using Nat.twoStepInduction with
  | zero =>
    change op G (bell a q * Zl n 0) = _ • (bell b p * Zl n 0)
    rw [Zl,h₀,conformalEig_zero,one_smul,mul_one]
  | one =>
    have d : S ((-q) • tanh) = (-p) • T tanh := by
      funext t
      have u := op_deriv hg hq a Moderate.one (tanh_good.smul (-q)) (fun x => by
        rw [mul_one]
        convert! bell_deriv a q x using 1
        simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        ring) t
      rw [h₀] at u
      exact u.unique (by simpa only [T,Pi.smul_apply,smul_eq_mul,LinearMap.mul_apply',
        Pi.mul_apply,mul_assoc,mul_comm,mul_left_comm] using! bell_deriv b p t)
    rw [map_smul] at d
    have e : -q * conformalEig n α 1 = -p := by
      have j := eigStep ha han 0
      rw [conformalEig_zero,Nat.cast_zero,add_zero,add_zero,one_mul] at j
      rw [neg_mul,mul_comm]
      exact congrArg Neg.neg j
    rw [Zl]
    exact smul_right_injective _ (neg_ne_zero.mpr hq.ne') (by dsimp only; rw [smul_smul,e]; exact d)
  | more j ih ih' =>
    apply eig_raised ha han j S T ih
    funext t
    have d := op_deriv hg hq a (zl_good n (j+1)) (raised_good n q j)
      (bell_zl_deriv hn a q j) t
    change op G (bell a q * Zl n (j+1)) =
      conformalEig n α (j+1) • (bell b p * Zl n (j+1)) at ih'
    rw [ih'] at d
    exact d.unique ((bell_zl_deriv hn b p j t).const_smul _)


/-! ## Orthogonality, multiplicities and logarithmic moments -/

private structure Model (n : ℕ) (α : ℝ) where
  hn : 1 ≤ n
  ha : 0 < α
  han : α < n
  c : ℝ
  L : ℝ
  area : ℝ
  pos : 0 < area
  G : Test
  int : Integrable G
  symm : ∀ z, G (-z) = G z
  mass : expect area (bell c n) 1 = 1
  row : conv G (bell (conformalTheta n α*c) (((n:ℝ)+α)/2)) =
    bell (L+(1-conformalTheta n α)*c) (((n:ℝ)-α)/2)

namespace Model

variable (M : Model n α)

private def E : Test →ₗ[ℝ] ℝ := expect M.area (bell M.c n)
private def src := bell (conformalTheta n α*M.c) (((n:ℝ)+α)/2)
private def dst := bell (M.L+(1-conformalTheta n α)*M.c) (((n:ℝ)-α)/2)
private def Row (f g : Test) : Prop := op M.G (M.src * f) = M.dst * g

include M in
private theorem pn : (0:ℝ) < n := M.ha.trans M.han
include M in
private theorem pq : 0 < ((n:ℝ)+α)/2 := half_pos (add_pos M.pn M.ha)
include M in
private theorem pp : 0 < ((n:ℝ)-α)/2 := half_pos (sub_pos.mpr M.han)
private theorem unit : M.E 1 = 1 := M.mass

private theorem integral {f : Test} (h : Moderate f) :
    M.E f = M.area * ∫ t, bell M.c n t * f t :=
  expect_eq (bell_decay M.pn M.c h).1

private theorem nonneg {f : Test} (h : Moderate f) (p : ∀ t, 0 ≤ f t) : 0 ≤ M.E f := by
  rw [M.integral h]
  exact mul_nonneg M.pos.le (integral_nonneg fun t => mul_nonneg (exp_pos _).le (p t))

private theorem prod (t : ℝ) : M.src t * M.dst t = exp M.L * bell M.c n t := by
  simp only [src,dst,bell,← Real.exp_add]
  congr 1
  ring

private theorem eigen (l : ℕ) : M.Row (Zl n l) (conformalEig n α l • Zl n l) := by
  unfold Row
  rw [mul_smul_comm]
  exact funk_hecke M.hn M.ha M.han M.int M.row l

private theorem swap {f g u v : Test} (hf : Moderate f) (hg : Moderate g)
    (hu : Moderate u) (hv : Moderate v) (h₁ : M.Row f u) (h₂ : M.Row g v) :
    M.E (g*u) = M.E (f*v) := by
  have hs {a b c : Test} (ha : Moderate a) (hb : Moderate b) (hc : Moderate c)
      (h : M.Row b c) :
      M.area * (∫ t, (M.src*a) t * conv M.G (M.src*b) t) = exp M.L * M.E (a*c) := by
    have h' : conv M.G (M.src*b) = M.dst*c := (op_eq M.int M.pq _ hb).symm.trans h
    rw [h',M.integral (ha.mul hc),mul_left_comm (exp _),← integral_const_mul (exp M.L)]
    refine congrArg (M.area * ·) (integral_congr_ae (.of_forall fun t => ?_))
    simp only [Pi.mul_apply]
    linear_combination a t * c t * M.prod t
  obtain ⟨i,C,hC⟩ := bell_decay M.pq (conformalTheta n α*M.c) hf
  obtain ⟨j,D,hD⟩ := bell_decay M.pq (conformalTheta n α*M.c) hg
  apply mul_left_cancel₀ (Real.exp_pos M.L).ne'
  rw [← hs hg hf hu h₁, ← hs hf hg hv h₂]
  exact congrArg _ (conv_switch M.int M.symm j i ((bell_cont _ _).mul hg.1)
    ((bell_cont _ _).mul hf.1) hD hC)

private theorem project {f g : Test} (hf : Moderate f) (hg : Moderate g) (h : M.Row f g) (l : ℕ) :
    M.E (Zl n l * g) = conformalEig n α l * M.E (Zl n l * f) := by
  rw [M.swap hf (zl_good n l) hg ((zl_good n l).smul _) h (M.eigen l),mul_smul_comm,
    map_smul,smul_eq_mul,mul_comm f]

private theorem mean {f g : Test} (hf : Moderate f) (hg : Moderate g) (h : M.Row f g) :
    M.E g = M.E f := by
  simpa only [Zl,one_mul,conformalEig_zero] using M.project hf hg h 0

private theorem orth {i j : ℕ} (h : i ≠ j) : M.E (Zl n i * Zl n j) = 0 := by
  have e := M.project (zl_good n j) ((zl_good n j).smul _) (M.eigen j) i
  rw [mul_smul_comm,map_smul,smul_eq_mul] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left
    (fun a => h ((conformalEig_strictAnti M.ha M.han).injective a.symm))

private theorem centered (j : ℕ) : M.E (Zl n (j+1)) = 0 := by
  simpa only [Zl,one_mul] using M.orth (i := 0) (j := j+1) (by omega)

private theorem three (j : ℕ) (f : Test) :
    ((n:ℝ)+2*j+1) * M.E (f * (tanh * Zl n (j+1))) =
    ((n:ℝ)+j) * M.E (f * Zl n (j+2)) + ((j:ℝ)+1) * M.E (f * Zl n j) := by
  change ((n:ℝ)+2*j+1) • M.E (f * (tanh * Zl n (j+1))) =
    ((n:ℝ)+j) • M.E (f * Zl n (j+2)) + ((j:ℝ)+1) • M.E (f * Zl n j)
  rw [← map_smul,← map_smul,← map_smul,← map_add]
  apply congrArg M.E
  funext t
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  linear_combination -f t * zl_step M.hn j t

private theorem dim_prod (hn : 1 ≤ n) (j : ℕ) :
    zonalDim n (j+1) * ((j:ℝ)+1) =
      ((n:ℝ)+2*j+1) * (Nat.choose (n+j-1) j : ℝ) := by
  cases j with
  | zero => simp [zonalDim]
  | succ i =>
    have he := Nat.choose_succ_right_eq (n+i) (i+1)
    rw [show n+i-(i+1) = n-1 by omega] at he
    have h : (Nat.choose (n+i) (i+2) : ℝ) * (i+1+1:ℝ) =
        (Nat.choose (n+i) (i+1) : ℝ) * ((n:ℝ)-1) := by
      have h' := congrArg (Nat.cast (R := ℝ)) he
      push_cast [Nat.cast_sub hn] at h'
      exact h'
    simp only [zonalDim, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte,
      show n + (i+1+1) = n+i+1+1 by omega,show n + (i+1) = n+i+1 by omega,
      Nat.add_sub_cancel,show n+i+1+1-2 = n+i by omega,
      show i+1+1-2 = i by omega, Nat.choose_succ_succ', Nat.cast_add, Nat.cast_one]
    linear_combination h

private theorem dim_next (hn : 1 ≤ n) (j : ℕ) :
    zonalDim n (j+2) * (((j:ℝ)+2)*((n:ℝ)+2*j+1)) =
      zonalDim n (j+1) * (((n:ℝ)+j)*((n:ℝ)+2*j+3)) := by
  have a := dim_prod hn (j+1)
  have b := dim_prod hn j
  have c := Nat.add_one_mul_choose_eq (n+j-1) j
  rw [show n+j-1+1 = n+j by omega] at c
  rw [show n+(j+1)-1 = n+j by omega] at a
  have d := congrArg (Nat.cast (R := ℝ)) c
  push_cast at a d
  apply mul_right_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
  linear_combination ((n:ℝ)+2*j+1)*((j:ℝ)+1)*a -
    ((n:ℝ)+j)*((n:ℝ)+2*j+3)*b - ((n:ℝ)+2*j+1)*((n:ℝ)+2*j+3)*d

private theorem norm_id (j : ℕ) :
    zonalDim n j * M.E (Zl n j * Zl n j) = 1 := by
  cases j with
  | zero => simp [zonalDim,Zl,M.unit]
  | succ j =>
    induction j with
    | zero =>
      have a := M.three 0 1
      rw [one_mul, one_mul,one_mul,M.centered] at a
      simpa only [zonalDim,Zl,Nat.cast_zero,mul_zero,add_zero,M.unit,mul_one,
        one_ne_zero,↓reduceIte,zero_add] using a
    | succ j ih =>
      have a := M.three j (Zl n (j+2))
      have b := M.three (j+1) (Zl n (j+1))
      rw [M.orth (i := j+2) (j := j) (by omega),mul_zero,add_zero] at a
      rw [M.orth (i := j+1) (j := j+1+2) (by omega),mul_zero,zero_add] at b
      rw [show Zl n (j+1) * (tanh * Zl n (j+1+1)) =
        Zl n (j+2) * (tanh * Zl n (j+1)) by ring] at b
      push_cast at b
      have pn := M.pn
      have d := dim_next M.hn j
      apply mul_left_cancel₀ (show ((n:ℝ)+j)*((n:ℝ)+2*j+3) ≠ 0 by positivity)
      linear_combination
        -(zonalDim n (j+2))*((n:ℝ)+2*j+3)*a +
        (zonalDim n (j+2))*((n:ℝ)+2*j+1)*b +
        M.E (Zl n (j+1) * Zl n (j+1))*d +
        ((n:ℝ)+j)*((n:ℝ)+2*j+3)*ih

private theorem ibp {f g : Test} (hf : Moderate f) (hg : Moderate g)
    (d : ∀ t, HasDerivAt f (g t) t) :
    M.E g = (n:ℝ) * M.E (tanh * f) := by
  have h := hg.sub ((tanh_good.mul hf).smul (n:ℝ))
  have de (t : ℝ) : HasDerivAt (bell M.c n * f)
      ((bell M.c n * (g - (n:ℝ) • (tanh*f))) t) t := by
    convert! (bell_deriv M.c n t).mul (d t) using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have v := integral_eq_zero_of_hasDerivAt_of_integrable de
    (bell_decay M.pn M.c h).1 (bell_decay M.pn M.c hf).1
  rw [← sub_eq_zero,← smul_eq_mul (n:ℝ) (M.E _),← map_smul,← map_sub,M.integral h]
  exact congrArg (M.area * ·) v |>.trans (mul_zero _)

private theorem parts {f g : Test} (hf : Moderate f) (hg : Moderate g)
    (d : ∀ t, HasDerivAt f (g t) t) (j : ℕ) :
    ((n:ℝ)+2*j+1) * M.E (Zl n (j+1) * g) =
      ((n:ℝ)+j+1)*((n:ℝ)+j) * M.E (Zl n (j+2) * f) -
        ((j:ℝ)+1)*j * M.E (Zl n j * f) := by
  have h := M.ibp ((zl_good n (j+1)).mul hf)
    (((((zl_good n j).sub (tanh_good.mul (zl_good n (j+1)))).smul ((j:ℝ)+1)).mul hf).add
      ((zl_good n (j+1)).mul hg)) (fun t => ((zl_diff M.hn j t).2.mul (d t)))
  rw [smul_mul_assoc,sub_mul,map_add,map_smul,smul_eq_mul,map_sub,← mul_assoc tanh] at h
  have q := M.three j f
  rw [mul_comm f, mul_comm f, mul_comm f] at q
  linear_combination ((n:ℝ)+2*j+1)*h + ((n:ℝ)+j+1)*q

end Model

private def moment (n j : ℕ) :=
  (Nat.factorial (j-1) : ℝ) / (ascPochhammer ℝ j).eval (n:ℝ)

private def radial (a b c : ℝ) : Test :=
  a • height + b • (fun t : ℝ => t) + c • (1 : Test)

private theorem radial_good (a b c : ℝ) : Moderate (radial a b c) :=
  ((height_good.smul a).add (Moderate.id.smul b)).add (Moderate.one.smul c)

private theorem radial_deriv (a b c : ℝ) (t : ℝ) :
    HasDerivAt (radial a b c) ((a • tanh + b • (1 : Test)) t) t := by
  simp only [radial,show c • (1 : Test) = fun _ : ℝ => c by ext; simp]
  simpa only [add_zero] using!
    (((height_deriv t).const_smul a).add ((hasDerivAt_id' t).const_smul b)).add
      (hasDerivAt_const t c)

private theorem moment_next (hn : 1 ≤ n) (j : ℕ) (hj : j ≠ 0) :
    ((n:ℝ)+j+1)*((n:ℝ)+j) * moment n (j+2) =
      ((j:ℝ)+1)*j * moment n j := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have d := ascPochhammer_eval_pos pn j
  cases j with
  | zero => contradiction
  | succ j =>
    simp only [moment,ascPochhammer_succ_eval,Nat.succ_sub_one,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
    ring

namespace Model
variable (M : Model n α)

private theorem radial_moment (a b c : ℝ) (l : ℕ) (hl : 1 ≤ l) :
    M.E (Zl n l * radial a b c) = (if Even l then a else b) * moment n l := by
  let f := radial a b c
  let g := a • tanh + b • (1 : Test)
  have hf := radial_good a b c
  have hg : Moderate g := (tanh_good.smul a).add (Moderate.one.smul b)
  have pn := M.pn
  have e : M.E tanh = 0 := M.centered 0
  have d := radial_deriv a b c
  have step := M.parts hf hg d
  induction l using Nat.twoStepInduction with
  | zero => omega
  | one =>
    have h := M.ibp hf hg d
    simp only [g,map_add,map_smul,smul_eq_mul,e,M.unit,mul_zero,zero_add,mul_one] at h
    simp only [Zl,show ¬Even (1:ℕ) by decide,↓reduceIte,moment,Nat.sub_self,Nat.factorial_zero,
      Nat.cast_one,ascPochhammer_one,Polynomial.eval_X]
    field_simp
    linarith
  | more j ih _ =>
    by_cases hj : j = 0
    · subst j
      have h := step 0
      have h₁ : ((n:ℝ)+1)*M.E (Zl n 1 * tanh) = 1 := by
        simpa only [zonalDim,one_ne_zero,↓reduceIte] using! M.norm_id 1
      simp only [g,mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul,
        M.centered,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero] at h
      rw [ite_eq_left (show Even (0+2:ℕ) by decide),Nat.zero_add]
      simp only [moment,show 2-1 = (1:ℕ) by rfl,Nat.factorial_one,
        Nat.cast_one,show 2 = (1:ℕ)+1 by rfl,ascPochhammer_succ_eval,ascPochhammer_one,
        Polynomial.eval_X]
      field_simp
      linear_combination a*h₁ - h
    · have h := step j
      have e₁ : M.E (Zl n (j+1)*tanh) = 0 := M.orth (j := 1) (by omega)
      simp only [g,mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul,e₁,
        M.centered,mul_zero,zero_add] at h
      have par : Even (j+2) ↔ Even j := by simp only [Nat.even_iff]; omega
      rw [if_congr par rfl rfl]
      apply mul_left_cancel₀ (show ((n:ℝ)+j+1)*((n:ℝ)+j) ≠ 0 by positivity)
      rw [ih (by omega)] at h
      linear_combination -h - (if Even j then a else b) * moment_next M.hn j hj

/-! Completeness is only needed for the logarithms. The residual after
orthogonal projection annihilates every polynomial of lower degree.
The elementary Taylor polynomials for -log(1 ± tanh t) suffice. -/

private def projection (h : Test) (N : ℕ) : Test :=
  ∑ j ∈ Finset.range N, (zonalDim n j * M.E (Zl n j * h)) • Zl n j

private def rem (h : Test) (N : ℕ) := h - M.projection h N

private theorem rem_good {h : Test} (hh : Moderate h) (N : ℕ) :
    Moderate (M.rem h N) := by
  refine hh.sub ?_
  unfold projection
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact Moderate.const 0
  | succ N ih => rw [Finset.sum_range_succ]; exact ih.add ((zl_good n N).smul _)

private theorem rem_orth (h : Test) {N j : ℕ} (hj : j < N) :
    M.E (Zl n j * M.rem h N) = 0 := by
  rw [rem, mul_sub, map_sub,sub_eq_zero, projection, Finset.mul_sum,map_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm (zonalDim n j),mul_assoc,M.norm_id,mul_one]
  · intro k _ hk
    rw [mul_smul_comm,map_smul,smul_eq_mul,M.orth (Ne.symm hk),mul_zero]

private theorem rem_norm {h : Test} (hh : Moderate h) (N : ℕ) :
    M.E (M.rem h N ^ 2) ≤ M.E (h^2) := by
  let p := M.projection h N
  let r := M.rem h N
  have hr := M.rem_good hh N
  have hp : Moderate p := by
    rw [show p = h-r by unfold r rem p; abel]
    exact hh.sub hr
  have z : M.E (p*r) = 0 := by
    unfold p projection
    rw [Finset.sum_mul,map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [smul_mul_assoc,map_smul,M.rem_orth h (Finset.mem_range.mp hj),smul_zero]
  have e : h^2 = r^2 + (2:ℝ) • (p*r) + p^2 := by
    rw [show h = r+p by unfold r rem p; abel] -- keep r and p opaque
    funext t
    simp only [Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  rw [e,map_add,map_add,map_smul,z,smul_zero,add_zero]
  exact le_add_of_nonneg_right (M.nonneg (hp.pow 2) fun t => sq_nonneg _)

private theorem rem_power (h : Test) (N k j : ℕ) (hj : j+k < N) :
    M.E (tanh^k * (Zl n j * M.rem h N)) = 0 := by
  induction k generalizing j with
  | zero => rw [pow_zero,one_mul]; exact M.rem_orth h (by omega)
  | succ k ih =>
    rw [pow_succ,mul_assoc,← mul_assoc tanh]
    cases j with
    | zero =>
      rw [Zl,mul_one]
      exact ih 1 (by omega)
    | succ j =>
      have eq := M.three j (tanh^k * M.rem h N)
      rw [show (tanh^k * M.rem h N)*(Zl n (j+2)) =
          tanh^k * (Zl n (j+2)*M.rem h N) by ring, ih (j+2) (by omega),
        show (tanh^k * M.rem h N)*Zl n j = tanh^k * (Zl n j*M.rem h N) by ring,
        ih j (by omega),mul_zero,mul_zero,zero_add] at eq
      rw [show tanh^k * ((tanh * Zl n (j+1)) * M.rem h N) =
        (tanh^k * M.rem h N) * (tanh * Zl n (j+1)) by ring]
      exact (mul_eq_zero.mp eq).resolve_left (by positivity)

private theorem cs {f g : Test} (hf : Moderate f) (hg : Moderate g) :
    M.E (f*g)^2 ≤ M.E (f^2) * M.E (g^2) := by
  have pos (a : ℝ) : 0 ≤ M.E (f^2) - 2*a*M.E (f*g) + a^2*M.E (g^2) := by
    have h := M.nonneg ((hf.sub (hg.smul a)).pow 2) fun t => sq_nonneg _
    rw [show (f - a • g)^2 = f^2 - (2*a) • (f*g) + (a^2) • (g^2) by
      funext t; simp only [Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,
        smul_eq_mul]; ring,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact h
  have hn := M.nonneg (hg.pow 2) fun t => sq_nonneg _
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,mul_zero]
    by_cases he : M.E (f*g) = 0
    · rw [he]; norm_num
    have h := pos ((M.E (f^2)+1) / (2*M.E (f*g)))
    rw [← hz,mul_zero,add_zero] at h
    field_simp at h
    linarith
  · have h := pos (M.E (f*g) / M.E (g^2))
    field_simp at h
    linarith

end Model

private def approxLog (s : ℝ) (N : ℕ) : Test :=
  ∑ j ∈ Finset.range N, (s^(j+1) / ((j:ℝ)+1)) • ((tanh : Test)^(j+1))

private def logMode (s : ℝ) := radial 1 s (-log 2)

private theorem approx_good (s : ℝ) (N : ℕ) : Moderate (approxLog s N) := by
  unfold approxLog
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact Moderate.const 0
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((tanh_good.pow _).smul _)

private theorem approx_apply (s : ℝ) (N : ℕ) (t : ℝ) :
    approxLog s N t = ∑ j ∈ Finset.range N, (s*tanh t)^(j+1) / ((j:ℝ)+1) := by
  simp only [approxLog,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,mul_pow,
    div_mul_eq_mul_div]

private theorem logMode_eq {s : ℝ} (hs : |s| = 1) (t : ℝ) :
    logMode s t = -log (1 - s*tanh t) := by
  have e : 1 - s*tanh t = 2 * exp (-(s*t)) / (exp t + exp (-t)) := by
    rw [tanh_eq]
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with h|h
    · rw [h,one_mul]
      field_simp; ring
    · rw [h,neg_one_mul,neg_one_mul,neg_neg]
      field_simp; ring
  rw [e,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_exp]
  simp only [logMode,radial,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,height]
  ring

private theorem approx_limit {s : ℝ} (hs : |s| = 1) (t : ℝ) :
    Tendsto (fun N => approxLog s N t) atTop (𝓝 (logMode s t)) := by
  simp only [approx_apply, logMode_eq hs]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_mul,hs,one_mul]; exact abs_tanh_lt_one t)
    (x := s*tanh t)).tendsto_sum_nat

private theorem approx_bound {s : ℝ} (hs : |s| = 1) (t : ℝ) (N : ℕ) :
    |approxLog s N t| ≤ 2 * height t := by
  rw [approx_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e₀ (j : ℕ) : |(j:ℝ)+1| = (j:ℝ)+1 := by rw [abs_of_pos (by positivity)]
  simp only [abs_div,abs_pow,abs_mul,hs,one_mul,e₀]
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := |tanh t|)
    (by rw [abs_abs]; exact abs_tanh_lt_one t)
  refine (h.summable.sum_le_tsum _ (fun j _ => by positivity)).trans (h.tsum_eq.trans_le ?_)
  obtain ⟨u,hu,hut⟩ : ∃ u : ℝ, |u| = 1 ∧ |tanh t| = u*tanh t := by
    rcases le_total 0 (tanh t) with hx|hx
    · exact ⟨1,by simp,by rw [one_mul,abs_of_nonneg hx]⟩
    · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos hx]⟩
  rw [hut,← logMode_eq hu]
  simp only [logMode,radial,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,one_mul,mul_one]
  have e := le_abs_self (u*t)
  rw [abs_mul,hu,one_mul] at e
  linarith [(height_range t).1,Real.log_pos (show (1:ℝ)<2 by norm_num)]

namespace Model
variable (M : Model n α)

private theorem approx_sq {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun N => M.E ((logMode s - approxLog s N)^2)) atTop (𝓝 0) := by
  let f := fun N => (logMode s - approxLog s N)^2
  have hf (N) : Moderate (f N) := ((radial_good _ _ _).sub (approx_good s N)).pow 2
  let B := bell M.c n * (((4:ℝ) • height)^2)
  have hB : Integrable B := (bell_decay M.pn M.c ((height_good.smul 4).pow 2)).1
  have h : Tendsto (fun N => ∫ t, bell M.c n t * f N t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun N => ((bell_cont _ _).mul (hf N).1).aestronglyMeasurable) hB ?_ ?_
    · intro N
      filter_upwards with t
      have a := le_of_tendsto (approx_limit hs t).abs (.of_forall (approx_bound hs t))
      have j := (abs_sub _ _).trans (add_le_add a (approx_bound hs t N))
      simp only [B,f,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,Pi.sub_apply]
      have hp : 0 ≤ bell M.c n t := (exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hp
      apply sq_le_sq.mpr
      exact (j.trans (by linarith : 2*height t + 2*height t ≤ 4*height t)).trans (le_abs_self _)
    · filter_upwards with t
      simpa only [f,Pi.pow_apply,Pi.sub_apply,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
        using (((tendsto_const_nhds (x := logMode s t)).sub (approx_limit hs t)).pow 2).const_mul
          (bell M.c n t)
  rw [integral_zero] at h
  simpa only [mul_zero] using! (h.const_mul M.area).congr'
    (Eventually.of_forall fun N => (M.integral (hf N)).symm)

private theorem rem_limit {h : Test} (hh : Moderate h) {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun N => M.E (logMode s * M.rem h N)) atTop (𝓝 0) := by
  let a := fun N => M.E (logMode s * M.rem h N)
  have sub : Tendsto (fun m : ℕ => m-1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+1)] with m hm
    omega
  have ht := ((M.approx_sq hs).comp sub).mul_const (M.E (h^2))
  rw [zero_mul] at ht
  have l : Tendsto (fun N => (a N)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact .of_forall fun N => sq_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with N hN
      let g := logMode s - approxLog s (N-1)
      have hg : Moderate g := (radial_good _ _ _).sub (approx_good _ _)
      have he : a N = M.E (g * M.rem h N) := by
        unfold g a
        rw [sub_mul,map_sub,eq_comm,sub_eq_self,approxLog,Finset.sum_mul,map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have q := M.rem_power h N (j+1) 0 (by omega)
        rw [Zl,one_mul] at q
        rw [smul_mul_assoc,map_smul,q,smul_zero]
      rw [he]
      refine (M.cs hg (M.rem_good hh N)).trans ?_
      exact mul_le_mul_of_nonneg_left (M.rem_norm hh N) (M.nonneg (hg.pow 2) fun _ => sq_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using! l.sqrt

private theorem parseval {h : Test} (hh : Moderate h) (a b c : ℝ) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, zonalDim n j * M.E (Zl n j * h) *
      M.E (Zl n j * radial a b c)) atTop (𝓝 (M.E (radial a b c * h))) := by
  let f := radial a b c
  have e : f = ((a+b)/2) • logMode 1 + ((a-b)/2) • logMode (-1) + (c + a*log 2) • (1 : Test) := by
    funext x
    simp only [f,logMode,radial,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.one_apply]; ring
  have z : Tendsto (fun N => M.E (f*M.rem h N)) atTop (𝓝 0) := by
    have l := (M.rem_limit hh (s := 1) (by simp)).const_mul ((a+b)/2)
    have r := (M.rem_limit hh (s := -1) (by simp)).const_mul ((a-b)/2)
    have u := l.add r
    rw [mul_zero,mul_zero,zero_add] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have o : M.E (1 * M.rem h N) = 0 := M.rem_orth _ hN
    rw [e,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_add,map_add,
      map_smul,map_smul,map_smul,o,smul_zero,add_zero]
    rfl
  have k := z.const_sub (M.E (f*h))
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards with N
  rw [rem,mul_sub,map_sub,sub_sub_cancel,projection,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm f]

end Model

/-! ## Solving the two marginal equations -/

private def inX (θ : ℝ) (u H : Test) := θ • H + u
private def outX (D θ : ℝ) (u H : Test) := D • (1:Test) + H - inX θ u H
private def inY (θ δ : ℝ) (H H₂ : Test) := θ • H₂ + (2*δ) • H
private def outY (W θ δ : ℝ) (H H₂ : Test) := W • (1:Test) + H₂ - inY θ δ H H₂

private theorem inX_good {u H : Test} (θ : ℝ) (hu : Moderate u) (hh : Moderate H) :
    Moderate (inX θ u H) := (hh.smul θ).add hu

private theorem outX_good {u H : Test} (D θ : ℝ) (hu : Moderate u) (hh : Moderate H) :
    Moderate (outX D θ u H) :=
  ((Moderate.one.smul D).add hh).sub (inX_good θ hu hh)

private theorem inY_good {H H₂ : Test} (θ δ : ℝ) (hh : Moderate H) (hh₂ : Moderate H₂) :
    Moderate (inY θ δ H H₂) := (hh₂.smul θ).add (hh.smul _)

private theorem outY_good {H H₂ : Test} (W θ δ : ℝ) (hh : Moderate H) (hh₂ : Moderate H₂) :
    Moderate (outY W θ δ H H₂) :=
  ((Moderate.one.smul W).add hh₂).sub (inY_good θ δ hh hh₂)

private def lagSpeed (n : ℕ) (v : Coordinates) := (n:ℝ)*v.1 + v.2.2.1

namespace Model
variable (M : Model n α)

private def u (v : Coordinates) := radial (-(n:ℝ)*v.1) (-lagSpeed n v) (v.1*M.c)
private def w (v : Coordinates) := radial (-(n:ℝ)*v.2.1) (lagSpeed n v) (v.2.1*M.c)

private theorem ug (v : Coordinates) : Moderate (M.u v) := radial_good _ _ _
private theorem wg (v : Coordinates) : Moderate (M.w v) := radial_good _ _ _

private theorem mean_row {D θ : ℝ} {u w H K : Test}
    (hu : Moderate u) (hw : Moderate w) (hh : Moderate H) (hk : Moderate K)
    (eh : M.E H = 0) (ek : M.E K = 0) (r : M.Row (inX θ w K) (outX D θ u H)) :
    D = M.E u + M.E w := by
  have h := M.mean (inX_good θ hw hk) (outX_good D θ hu hh) r
  simp only [inX,outX,map_sub,map_add,map_smul,smul_eq_mul,M.unit,eh,ek] at h
  linarith

private theorem mean_second {D W θ δ ε : ℝ} {u w H K H₂ K₂ : Test}
    (hu : Moderate u) (hw : Moderate w) (hh : Moderate H) (hk : Moderate K)
    (hh₂ : Moderate H₂) (hk₂ : Moderate K₂)
    (eh : M.E H = 0) (ek : M.E K = 0)
    (eh₂ : M.E (H₂+H^2) = 0) (ek₂ : M.E (K₂+K^2) = 0)
    (r : M.Row (inY θ ε K K₂ + inX θ w K ^ 2)
      (outY W θ δ H H₂ + outX D θ u H ^ 2)) :
    W + D^2 - 2*D*M.E u + θ*(θ-1)*(M.E (H^2)-M.E (K^2)) -
      2*(1-θ)*M.E (u*H) - 2*θ*M.E (w*K) + M.E (u^2) - M.E (w^2) = 0 := by
  have h := M.mean ((inY_good θ ε hk hk₂).add ((inX_good θ hw hk).pow 2))
    ((outY_good W θ δ hh hh₂).add ((outX_good D θ hu hh).pow 2)) r
  have e : outX D θ u H ^ 2 = (D^2) • (1:Test) + (2*D*(1-θ)) • H -
      (2*D) • u + ((1-θ)^2) • (H^2) - (2*(1-θ)) • (u*H) + u^2 := by
    funext t
    simp only [outX,inX,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,
      Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
    ring
  have j : inX θ w K ^ 2 = (θ^2) • (K^2) + (2*θ) • (w*K) + w^2 := by
    funext t
    simp only [inX,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul]
    ring
  rw [e,j] at h
  simp only [outY,inY,map_add,map_sub,map_smul,smul_eq_mul,eh,ek,M.unit] at h
  rw [map_add] at eh₂ ek₂
  linear_combination h - (1-θ)*eh₂ + θ*ek₂

private theorem mode {D θ : ℝ} {u w H K : Test}
    (hu : Moderate u) (hw : Moderate w) (hh : Moderate H) (hk : Moderate K)
    (r : M.Row (inX θ w K) (outX D θ u H)) {l : ℕ} (hl : 1 ≤ l) :
    (1-θ)*M.E (Zl n l * H) - θ*conformalEig n α l*M.E (Zl n l * K) =
    M.E (Zl n l * u) + conformalEig n α l*M.E (Zl n l * w) := by
  have h := M.project (inX_good θ hw hk) (outX_good D θ hu hh) r l
  have e : M.E (Zl n l) = 0 := by cases l with
    | zero => omega
    | succ j => exact M.centered j
  simp only [outX,inX,mul_add,mul_sub,mul_smul_comm,mul_one,map_add,map_sub,map_smul,
    smul_eq_mul,e] at h
  linear_combination h

end Model

private theorem block {θ k u w H K : ℝ}
    (r : (1-θ)*H - θ*k*K = u + k*w)
    (s : (1-θ)*K - θ*k*H = w + k*u)
    (p : u+w = 0 ∨ 1-θ*(1+k) ≠ 0) (m : 1-θ*(1-k) ≠ 0) :
    H*u + K*w = ((u+w)^2/2)*((1+k)/(1-θ*(1+k))) +
      ((u-w)^2/2)*((1-k)/(1-θ*(1-k))) := by
  rw [add_comm w (k*u)] at s
  have h := conformal_mode_schur_identity r s p m
  rw [show (if u+w = 0 then 0 else ((u+w)^2/2)*((1+k)/(1-θ*(1+k)))) =
      ((u+w)^2/2)*((1+k)/(1-θ*(1+k))) by
          split
          · next h0 => rw [h0]; ring
          · rfl] at h
  linear_combination h + u*r + w*s

namespace Model
variable (M : Model n α)

private def contribution (H K : Test) (v : Coordinates) (l : ℕ) :=
  zonalDim n l * M.E (Zl n l * H) * M.E (Zl n l * M.u v) +
  zonalDim n l * M.E (Zl n l * K) * M.E (Zl n l * M.w v)

set_option maxHeartbeats 1000000 in
private theorem contribution_eq (v : Coordinates) (hv : changeOrder n v = 0)
    {H K : Test} {D : ℝ} (hh : Moderate H) (hk : Moderate K)
    (eh : M.E H = 0) (ek : M.E K = 0)
    (r : M.Row (inX (conformalTheta n α) (M.w v) K)
      (outX D (conformalTheta n α) (M.u v) H))
    (s : M.Row (inX (conformalTheta n α) (M.u v) H)
      (outX D (conformalTheta n α) (M.w v) K)) (l : ℕ) :
    M.contribution H K v l = 1/2 * evenTerm n α (v.2.2.1 + v.2.2.2) (tilt n v) l +
      (tilt n v + v.2.2.1 - v.2.2.2)^2 / 2 * oddTerm n α l := by
  by_cases hl : 1 ≤ l
  · let X := M.E (Zl n l * M.u v)
    let Y := M.E (Zl n l * M.w v)
    have hx : X = (if Even l then -(n:ℝ)*v.1 else -lagSpeed n v) * moment n l :=
      M.radial_moment _ _ _ l hl
    have hy : Y = (if Even l then -(n:ℝ)*v.2.1 else lagSpeed n v) * moment n l :=
      M.radial_moment _ _ _ l hl
    have he (h : Even l) : 2 ≤ l := by rw [Nat.even_iff] at h; omega
    have p : X + Y = 0 ∨ 1-conformalTheta n α*(1+conformalEig n α l) ≠ 0 := by
      by_cases h : Even l
      · exact Or.inr (resolventPlus_denom_pos M.hn M.ha M.han (he h)).ne'
      · left; rw [hx,hy,ite_eq_right h,ite_eq_right h]; ring
    have h := block (M.mode (M.ug v) (M.wg v) hh hk r hl)
      (M.mode (M.wg v) (M.ug v) hk hh s hl) p
      (resolventMinus_denom_pos M.hn M.ha M.han l).ne'
    have eq : M.contribution H K v l = zonalDim n l *
        (((X+Y)^2/2)*resolventPlus n α l + ((X-Y)^2/2)*resolventMinus n α l) := by
      unfold contribution
      rw [mul_assoc,mul_assoc,← mul_add,h]
      rfl
    rw [eq]
    unfold changeOrder at hv
    by_cases hpar : Even l
    · have a : X+Y = (v.2.2.1+v.2.2.2)*moment n l := by
        rw [hx,hy,ite_eq_left hpar,ite_eq_left hpar]
        linear_combination -moment n l * hv
      have b : X-Y = -tilt n v*moment n l := by
        rw [hx,hy,ite_eq_left hpar,ite_eq_left hpar,tilt]; ring
      rw [a,b]
      simp only [evenTerm,oddTerm,hpar,he hpar,hl,Nat.not_odd_iff_even.mpr hpar,
        and_true,and_false,↓reduceIte,logMomentSq,moment]
      ring
    · have a : X+Y = 0 := by rw [hx,hy,ite_eq_right hpar,ite_eq_right hpar]; ring
      have b : X-Y = -(tilt n v + v.2.2.1 - v.2.2.2)*moment n l := by
        rw [hx,hy,ite_eq_right hpar,ite_eq_right hpar,lagSpeed,tilt]
        linear_combination -moment n l * hv
      rw [a,b]
      simp only [evenTerm,oddTerm,hpar,hl,Nat.not_even_iff_odd.mp hpar,
        and_false,and_true,↓reduceIte,logMomentSq,moment]
      ring
  · have h0 : l = 0 := by omega
    simp [h0,contribution,Zl,eh,ek,evenTerm,oddTerm]

private theorem spectral (v : Coordinates) (hv : changeOrder n v = 0)
    {H K : Test} {D : ℝ} (hh : Moderate H) (hk : Moderate K)
    (eh : M.E H = 0) (ek : M.E K = 0)
    (r : M.Row (inX (conformalTheta n α) (M.w v) K)
      (outX D (conformalTheta n α) (M.u v) H))
    (s : M.Row (inX (conformalTheta n α) (M.u v) H)
      (outX D (conformalTheta n α) (M.w v) K)) :
    M.E (M.u v * H) + M.E (M.w v * K) = conformalHessian n α v := by
  let b := v.2.2.1 + v.2.2.2
  let c := tilt n v + v.2.2.1 - v.2.2.2
  have a := even_hasSum M.hn M.ha M.han b (tilt n v)
  have o : HasSum (oddTerm n α) (conformalOddMinusCoeff n α) :=
    (summable_conformalOddMinus M.hn M.ha M.han).hasSum
  have hs := ((a.mul_left (1/2)).add (o.mul_left (c^2/2))).tendsto_sum_nat
  have ht : Tendsto (fun N => ∑ j ∈ Finset.range N, M.contribution H K v j)
      atTop (𝓝 (M.E (M.u v * H) + M.E (M.w v * K))) := by
    simp only [contribution,u,w,Finset.sum_add_distrib]
    exact (M.parseval hh _ _ _).add (M.parseval hk _ _ _)
  simp_rw [M.contribution_eq v hv hh hk eh ek r s] at ht
  rw [tendsto_nhds_unique ht hs, expansion M.hn M.ha M.han v]
  rw [hv, (even_hasSum M.hn M.ha M.han _ _).tsum_eq,o.tsum_eq]
  unfold b c
  ring

end Model

/-! ## Second differentiation in the supremum norm

The sharp value is only prescribed for nonnegative weights. Two germs
that agree on a right half interval have identical first and second
derivatives at its endpoint. No continuation of the extremal property to
negative weights is used.
-/

private structure Jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (x a b : V) : Prop where
  val : f 0 = x
  reg : ContDiffAt ℝ 2 f 0
  d : HasDerivAt f a 0
  dd : HasDerivAt (deriv f) b 0

namespace Jet

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : ℝ → V} {x a b y c d : V}

private theorem of_smooth (h : ContDiffAt ℝ 2 f 0) :
    Jet f (f 0) (deriv f 0) (deriv (deriv f) 0) :=
  ⟨rfl,h,(h.differentiableAt (by decide)).hasDerivAt,
    (h.derivWithin (m := 1) (by decide)).differentiableAt_one.hasDerivAt⟩

private theorem near (h : Jet f x a b) : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (deriv f t) t :=
  (h.reg.eventually (by decide)).mono fun t ht => (ht.differentiableAt (by decide)).hasDerivAt

private theorem congr (h : Jet f x a b) (e : g =ᶠ[𝓝 (0:ℝ)] f) : Jet g x a b :=
  ⟨e.self_of_nhds.trans h.val,h.reg.congr_of_eventuallyEq e,h.d.congr_of_eventuallyEq e,
    h.dd.congr_of_eventuallyEq e.deriv⟩

private theorem right (h : Jet f x a b) (j : Jet g y c d) (e : f =ᶠ[𝓝[>] (0:ℝ)] g) :
    x = y ∧ a = c ∧ b = d := by
  have e₀ := tendsto_nhds_unique_of_eventuallyEq
    (h.d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    (j.d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) e
  have e₁ : deriv f =ᶠ[𝓝[>] (0:ℝ)] deriv g := by
    have h' := eventually_nhdsWithin_iff.mp e
    filter_upwards [h'.eventually_nhds.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht'
    exact EventuallyEq.deriv_eq (f₁ := f) (f := g)
      ((ht.and (isOpen_Ioi.eventually_mem ht')).mono fun _ hu => hu.1 hu.2)
  have d₁ := h.d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have d₂ := j.d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have h₁ := (d₁.symm.trans (e.derivWithin_eq e₀)).trans d₂
  have eq := h.d.deriv.trans (h₁.trans j.d.deriv.symm)
  exact ⟨h.val.symm.trans (e₀.trans j.val),h₁,
    ((h.dd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (e₁.derivWithin_eq eq)).trans (j.dd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))⟩

private theorem clm (h : Jet f x a b) (T : V →L[ℝ] W) :
    Jet (fun t => T (f t)) (T x) (T a) (T b) := by
  refine ⟨congrArg T h.val,T.contDiff.contDiffAt.comp _ h.reg,
    T.hasFDerivAt.comp_hasDerivAt _ h.d,?_⟩
  refine (T.hasFDerivAt.comp_hasDerivAt _ h.dd).congr_of_eventuallyEq ?_
  filter_upwards [h.near] with t ht
  exact (T.hasFDerivAt.comp_hasDerivAt _ ht).deriv

private theorem add (h : Jet f x a b) (j : Jet g y c d) :
    Jet (fun t => f t + g t) (x+y) (a+c) (b+d) := by
  refine ⟨congrArg₂ (·+·) h.val j.val,h.reg.add j.reg,h.d.add j.d,
    (h.dd.add j.dd).congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near,j.near] with t ht jt
  exact (ht.add jt).deriv

private theorem sub (h : Jet f x a b) (j : Jet g y c d) :
    Jet (fun t => f t - g t) (x-y) (a-c) (b-d) := by
  refine ⟨congrArg₂ (·-·) h.val j.val,h.reg.sub j.reg,h.d.sub j.d,
    (h.dd.sub j.dd).congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near,j.near] with t ht jt
  exact (ht.sub jt).deriv

private theorem const (x : V) : Jet (fun _ => x) x 0 0 := by
  refine ⟨rfl,contDiffAt_const,hasDerivAt_const _ _,?_⟩
  simpa using (hasDerivAt_const (0:ℝ) (0:V))

private theorem affine (x a : ℝ) : Jet (fun t : ℝ => x+t*a) x a 0 := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => x+t*a) a t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const a).const_add x
  exact ⟨by simp,by fun_prop,h 0,(hasDerivAt_const _ _).congr_of_eventuallyEq
    (.of_forall fun t => (h t).deriv)⟩

section Scalar
variable {F G : ℝ → ℝ} {X Y A B C D : ℝ}

private theorem mul (h : Jet F X A B) (j : Jet G Y C D) :
    Jet (fun t => F t * G t) (X*Y) (A*Y + X*C) (B*Y + 2*A*C + X*D) := by
  have p := h.d.mul j.d
  have q := (h.dd.mul j.d).add (h.d.mul j.dd)
  rw [h.val,j.val] at p
  rw [h.val,j.val,h.d.deriv,j.d.deriv,show B*Y+A*C+(A*C+X*D)=B*Y+2*A*C+X*D by ring] at q
  refine ⟨congrArg₂ (·*·) h.val j.val,h.reg.mul j.reg,p,q.congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near,j.near] with t ht jt
  exact (ht.mul jt).deriv

private theorem exp (h : Jet F X A B) :
    Jet (fun t => Real.exp (F t)) (Real.exp X) (Real.exp X * A) (Real.exp X * (B+A^2)) := by
  have p := h.d.exp
  rw [h.val] at p
  have q := p.mul h.dd
  rw [h.d.deriv,h.val,show Real.exp X*A*A+Real.exp X*B=Real.exp X*(B+A^2) by ring] at q
  refine ⟨congrArg _ h.val,h.reg.exp,p,q.congr_of_eventuallyEq ?_⟩
  filter_upwards [h.near] with t ht
  exact ht.exp.deriv

end Scalar
end Jet

private theorem linear_test {F : ℝ → Test} {x a b : Test} (h : Family 2 (0:ℝ) F)
    (d : ∀ z, Jet (fun t => F t z) (x z) (a z) (b z))
    {k : Test} (hk : Integrable k) :
    Jet (fun t => ∫ z, k z * F t z) (∫ z, k z * x z) (∫ z, k z * a z)
      (∫ z, k z * b z) := by
  obtain ⟨U,hU,hu⟩ := h
  have u := Jet.of_smooth hU
  have e (z : ℝ) : U 0 z = x z ∧ deriv U 0 z = a z ∧ deriv (deriv U) 0 z = b z :=
    (u.clm (Loss.ev z)).right (d z) ((hu.mono fun _ ht => ht z).filter_mono nhdsWithin_le_nhds)
  have q := u.clm (Scale.average hk)
  change Jet (fun t => ∫ z, k z * U t z) (∫ z, k z * U 0 z)
    (∫ z, k z * deriv U 0 z) (∫ z, k z * deriv (deriv U) 0 z) at q
  simp_rw [fun z => (e z).1,fun z => (e z).2.1,fun z => (e z).2.2] at q
  refine q.congr ?_
  filter_upwards [hu] with t ht
  exact integral_congr_ae (.of_forall fun z => congrArg (k z * ·) (ht z).symm)

private theorem conv_test {F : ℝ → Test} {x a b : Test} (h : Family 2 (0:ℝ) F)
    (d : ∀ z, Jet (fun t => F t z) (x z) (a z) (b z))
    {k : Test} (hk : Integrable k) (s : ℝ) :
    Jet (fun t => conv k (F t) s) (conv k x s) (conv k a s) (conv k b s) := by
  have j : Family 2 (0:ℝ) (fun t z => F t (s-z)) := by
    obtain ⟨U,hU,hu⟩ := h
    let T : Bnd →L[ℝ] Bnd := BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨fun z => s-z, by fun_prop⟩
    exact ⟨T ∘ U,T.contDiff.contDiffAt.comp _ hU,hu.mono fun t ht z => ht (s-z)⟩
  exact linear_test j (x := fun z => x (s-z)) (a := fun z => a (s-z))
    (b := fun z => b (s-z)) (fun z => d (s-z)) hk

private theorem mass_test {F : ℝ → Test} {x a b : Test} {r : ℝ} (hr : 0 < r)
    (h : Family 2 (0:ℝ) (fun t z => Real.exp (r*|z|) * F t z))
    (d : ∀ z, Jet (fun t => F t z) (x z) (a z) (b z)) :
    Jet (fun t => ∫ z, F t z) (∫ z, x z) (∫ z, a z) (∫ z, b z) := by
  let u := fun z : ℝ => Real.exp (r*|z|)
  have j := linear_test h (x := u*x) (a := u*a) (b := u*b) (fun z => by
    simpa only [Pi.mul_apply,zero_mul,zero_add,mul_zero,add_zero] using!
      (Jet.const (u z)).mul (d z)) (abs_decay hr)
  have e (z : ℝ) (v : ℝ) : Real.exp (-r*|z|) * (u z * v) = v := by
    rw [← mul_assoc,show u z = Real.exp (r*|z|) from rfl,← Real.exp_add,
      neg_mul,neg_add_cancel,Real.exp_zero,one_mul]
  unfold u at e j
  simp only [Pi.mul_apply,e] at j
  exact j

/-! ## Affine tails of the logarithms -/

private def LogPath (F : ℝ → Test) (r : ℝ) : Prop :=
  ∃ A B : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧ A 0 = r ∧ B 0 = r ∧
    Family 2 (0:ℝ) (fun t z => F t z + A t * max (-z) 0 + B t * max z 0)

private def incoming (θ δ γ : ℝ) (F : ℝ → Test) (t z : ℝ) :=
  (θ+t*δ)*F t z + t*(γ*z)

private def outgoing (θ δ γ : ℝ) (L : ℝ → ℝ) (F : ℝ → Test) (t z : ℝ) :=
  L t + F t z - incoming θ δ γ F t z

private theorem abs_parts (z : ℝ) :
    max z 0 - max (-z) 0 = z ∧ max (-z) 0 + max z 0 = |z| := by
  rcases le_total 0 z with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]

namespace LogPath
variable {F : ℝ → Test} {r : ℝ}

private theorem tilted (h : LogPath F r) (θ δ γ : ℝ) :
    LogPath (incoming θ δ γ F) (θ*r) := by
  obtain ⟨A,B,hA,hB,a,b,H⟩ := h
  have d : AnalyticAt ℝ (fun t : ℝ => θ+t*δ) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have g : AnalyticAt ℝ (fun t : ℝ => t*γ) 0 := analyticAt_id.mul analyticAt_const
  refine ⟨fun t => (θ+t*δ)*A t+t*γ,fun t => (θ+t*δ)*B t-t*γ,
    (d.mul hA).add g,(d.mul hB).sub g,by simp [a],by simp [b],?_⟩
  refine (H.scale d.contDiffAt).congr (.of_forall fun t z => ?_)
  unfold incoming
  linear_combination t*γ * (abs_parts z).1

private theorem damp (h : LogPath F r) {d : ℝ} (hd : d < r) :
    Family 2 (0:ℝ) (fun t z => exp (d*|z|) * exp (F t z)) := by
  obtain ⟨A,B,hA,hB,a,b,H⟩ := h
  have j := Family.decay (k := 2) (a := fun t => A t-d) (b := fun t => B t-d)
    (hA.sub analyticAt_const) (hB.sub analyticAt_const) (by simpa [a] using sub_pos.mpr hd)
    (by simpa [b] using sub_pos.mpr hd)
  refine (j.mul H.exp).congr (.of_forall fun t z => ?_)
  rw [TailsAndChart.weight,← Real.exp_add,← Real.exp_add]
  congr 1
  linear_combination d*(abs_parts z).2

private theorem family (h : LogPath F r) (hr : 0 < r) :
    Family 2 (0:ℝ) (fun t z => exp (F t z)) := by
  simpa only [zero_mul,Real.exp_zero,one_mul] using h.damp hr

private theorem derivatives (h : LogPath F r) :
    ∃ H H₂ : Test, Moderate H ∧ Moderate H₂ ∧
      ∀ z, Jet (fun t => F t z) (F 0 z) (H z) (H₂ z) := by
  obtain ⟨A,B,hA,hB,_,_,U,hU,e⟩ := h
  let X : Test := fun z => max (-z) 0
  let Y : Test := fun z => max z 0
  have hx : Moderate X := by
    refine ⟨by unfold X; fun_prop,fun r hr => ?_⟩
    obtain ⟨C,c,hC⟩ := Moderate.id.2 r hr
    exact ⟨C,c,fun t => le_trans (by
      rw [Real.norm_of_nonneg (show 0 ≤ X t from le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)) (hC t)⟩
  have hy : Moderate Y := by
    refine ⟨by unfold Y; fun_prop,fun r hr => ?_⟩
    obtain ⟨C,c,hC⟩ := Moderate.id.2 r hr
    exact ⟨C,c,fun t => le_trans (by
      rw [Real.norm_of_nonneg (show 0 ≤ Y t from le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)) (hC t)⟩
  let S (u : Bnd) (a b : ℝ) : Test := (u : Test) - b • Y - a • X
  have g (u : Bnd) (a b : ℝ) : Moderate (S u a b) :=
    ((Moderate.bnd u).sub (hy.smul b)).sub (hx.smul a)
  refine ⟨_,_,g (deriv U 0) (deriv A 0) (deriv B 0),
    g (deriv (deriv U) 0) (deriv (deriv A) 0) (deriv (deriv B) 0),fun z => ?_⟩
  have d := (((Jet.of_smooth hU).clm (Loss.ev z)).sub
    ((Jet.of_smooth hB.contDiffAt).mul (Jet.const (Y z)))).sub
      ((Jet.of_smooth hA.contDiffAt).mul (Jet.const (X z)))
  simp only [mul_zero,add_zero] at d
  have a : F 0 z = Loss.ev z (U 0) - B 0*Y z - A 0*X z := by
    change F 0 z = U 0 z - B 0 * max z 0 - A 0 * max (-z) 0
    rw [e.self_of_nhds]; ring
  rw [a]
  refine d.congr ?_
  filter_upwards [e] with t ht
  change F t z = U t z - B t * max z 0 - A t * max (-z) 0
  rw [ht]; ring

end LogPath

namespace Model
variable (M : Model n α)

private def base (z : ℝ) := M.c - (n:ℝ)*height z

private theorem src_eq (z : ℝ) : M.src z = exp (conformalTheta n α * M.base z) := by
  have pn := M.pn
  unfold src bell base conformalTheta
  congr 1
  field_simp

private theorem dst_eq (z : ℝ) :
    M.dst z = exp (M.L + M.base z - conformalTheta n α * M.base z) := by
  have pn := M.pn
  unfold dst bell base conformalTheta
  congr 1
  field_simp
  ring

private def force (δ γ : ℝ) : Test := radial (-(n:ℝ)*δ) γ (δ*M.c)

private theorem jet_in {F : ℝ → Test} {H H₂ : Test}
    (h : ∀ z, Jet (fun t => F t z) (M.base z) (H z) (H₂ z)) (δ γ z : ℝ) :
    let θ := conformalTheta n α
    Jet (fun t => incoming θ δ γ F t z) (θ * M.base z)
      (inX θ (M.force δ γ) H z) (inY θ δ H H₂ z) := by
  intro θ
  have a := ((Jet.affine θ δ).mul (h z)).add (Jet.affine 0 (γ*z))
  simp only [zero_add,add_zero,zero_mul] at a
  convert! a using 1 <;>
    simp only [inX,inY,force,radial,base,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
      smul_eq_mul] <;> ring

private theorem mass_diff {F : ℝ → Test} (h : LogPath F n) {H H₂ : Test}
    (hh : Moderate H) (hh₂ : Moderate H₂)
    (d : ∀ z, Jet (fun t => F t z) (M.base z) (H z) (H₂ z))
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), M.area * (∫ z, exp (F t z)) = 1) :
    M.E H = 0 ∧ M.E (H₂ + H^2) = 0 := by
  have q := mass_test (half_pos M.pn) (h.damp (half_lt_self M.pn))
    (x := bell M.c n) (a := bell M.c n * H) (b := bell M.c n * (H₂+H^2))
    (fun z => by simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply]; exact (d z).exp)
  have j := ((Jet.const M.area).mul q).right (Jet.const 1) e
  rw [M.integral hh,M.integral (hh₂.add (hh.pow _))]
  simpa only [zero_mul,zero_add,mul_zero,Pi.mul_apply] using! j.2

set_option maxHeartbeats 800000 in
private theorem row_diff {F B : ℝ → Test} {L : ℝ → ℝ} {D W : ℝ}
    (dL : Jet L M.L D W) (hB : LogPath B n)
    {H H₂ K K₂ : Test}
    (h : ∀ z, Jet (fun t => F t z) (M.base z) (H z) (H₂ z))
    (k : ∀ z, Jet (fun t => B t z) (M.base z) (K z) (K₂ z))
    (hk : Moderate K) (hk₂ : Moderate K₂) (δ γ ε ρ : ℝ)
    (e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      conv M.G (fun x => exp (incoming (conformalTheta n α) ε ρ B t x)) z =
        exp (outgoing (conformalTheta n α) δ γ L F t z)) :
    let θ := conformalTheta n α
    M.Row (inX θ (M.force ε ρ) K) (outX D θ (M.force δ γ) H) ∧
    M.Row (inY θ ε K K₂ + inX θ (M.force ε ρ) K ^ 2)
      (outY W θ δ H H₂ + outX D θ (M.force δ γ) H ^ 2) := by
  intro θ
  let X := inX θ (M.force ε ρ) K
  let Y := inY θ ε K K₂ + X^2
  have hx : Moderate X := inX_good θ (radial_good _ _ _) hk
  have hy : Moderate Y := (inY_good θ ε hk hk₂).add (hx.pow 2)
  have ht : 0 < θ := (conformalTheta_mem_Ioo M.hn M.ha M.han).1
  have j (z : ℝ) := conv_test ((hB.tilted θ ε ρ).family (mul_pos ht M.pn))
    (x := M.src) (a := M.src * X) (b := M.src * Y) (fun x => by
      simp only [Pi.mul_apply,M.src_eq]
      exact (M.jet_in k ε ρ x).exp) M.int z
  have r (z : ℝ) := (j z).right (((dL.add (h z)).sub (M.jet_in h δ γ z)).exp)
    (e.mono fun _ he => he z)
  have a : op M.G (M.src*X) = conv M.G (M.src*X) := op_eq M.int M.pq _ hx
  have b : op M.G (M.src*Y) = conv M.G (M.src*Y) := op_eq M.int M.pq _ hy
  change op M.G (M.src*X) = _ ∧ op M.G (M.src*Y) = _
  rw [a,b]
  constructor <;> funext z <;> rw [Pi.mul_apply,M.dst_eq]
  · simpa only [θ,outX,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      using! (r z).2.1
  · simpa only [θ,outY,outX,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.smul_apply,
      Pi.one_apply,smul_eq_mul,mul_one] using! (r z).2.2

end Model

namespace Model
variable (M : Model n α)

private structure Curve (v : Coordinates) (L : ℝ → ℝ) where
  F : ℝ → Test
  B : ℝ → Test
  p : LogPath F n
  q : LogPath B n
  f₀ : F 0 = M.base
  b₀ : B 0 = M.base
  massF : ∀ᶠ t in 𝓝[>] (0:ℝ), M.area * (∫ z, exp (F t z)) = 1
  massB : ∀ᶠ t in 𝓝[>] (0:ℝ), M.area * (∫ z, exp (B t z)) = 1
  first : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
    conv M.G (fun x => exp (incoming (conformalTheta n α) v.2.1 (lagSpeed n v) B t x)) z =
      exp (outgoing (conformalTheta n α) v.1 (-lagSpeed n v) L F t z)
  second : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
    conv M.G (fun x => exp (incoming (conformalTheta n α) v.1 (-lagSpeed n v) F t x)) z =
      exp (outgoing (conformalTheta n α) v.2.1 (lagSpeed n v) L B t z)

set_option maxHeartbeats 1200000 in
private theorem differentiate {L : ℝ → ℝ} {v : Coordinates} {D W : ℝ}
    (hv : changeOrder n v = 0) (dL : Jet L M.L D W) (p : M.Curve v L) :
    D = M.E (M.u v) + M.E (M.w v) ∧ W = conformalHessian n α v := by
  obtain ⟨H,H₂,hh,hh₂,d⟩ := p.p.derivatives
  obtain ⟨K,K₂,hk,hk₂,e⟩ := p.q.derivatives
  rw [p.f₀] at d
  rw [p.b₀] at e
  obtain ⟨eh,eh₂⟩ := M.mass_diff p.p hh hh₂ d p.massF
  obtain ⟨ek,ek₂⟩ := M.mass_diff p.q hk hk₂ e p.massB
  obtain ⟨r,r₂⟩ := M.row_diff dL p.q d e hk hk₂ v.1 (-lagSpeed n v)
    v.2.1 (lagSpeed n v) p.first
  obtain ⟨s,s₂⟩ := M.row_diff dL p.p e d hh hh₂ v.2.1 (lagSpeed n v)
    v.1 (-lagSpeed n v) p.second
  have a := M.mean_row (M.ug v) (M.wg v) hh hk eh ek r
  have b := M.mean_second (M.ug v) (M.wg v) hh hk hh₂ hk₂ eh ek eh₂ ek₂ r₂
  have c := M.mean_second (M.wg v) (M.ug v) hk hh hk₂ hh₂ ek eh ek₂ eh₂ s₂
  refine ⟨a,?_⟩
  rw [← M.spectral v hv hh hk eh ek r s]
  linear_combination b / 2 + c / 2 - D*a

end Model

/-! ## Identification with the optimal radial probability densities -/

open Unconditional
open private identify_density from HlsLean.Foundations.Theorem6IFTCompletion
open private attains input_F power_input medianPair
  from HlsLean.Foundations.SmoothAnalyticHessian

private def leftLog (e : Bare.BareExponents n) (z : ℝ) :=
  (e.P+1)*log ((profile e).1 z) - log (total e)

private def rightLog (e : Bare.BareExponents n) (z : ℝ) :=
  (e.Q+1)*log ((profile e).2 z) - log (total e)

private def valueLog (e : Bare.BareExponents n) := log (Bare.sharpSWConstant e).toReal

private theorem exp_left (e : Bare.BareExponents n) (z : ℝ) :
    exp (leftLog e z) = (profile e).1 z ^ (e.P+1) / total e := by
  rw [leftLog,exp_sub,exp_log (total_pos e),
    Real.rpow_def_of_pos (show 0 < (profile e).1 z from (optimal e).1.2.1.pos z),mul_comm]

private theorem exp_right (e : Bare.BareExponents n) (z : ℝ) :
    exp (rightLog e z) = (profile e).2 z ^ (e.Q+1) / total e := by
  rw [rightLog,exp_sub,exp_log (total_pos e),
    Real.rpow_def_of_pos (show 0 < (profile e).2 z from (optimal e).1.2.2.1.pos z),mul_comm]

private theorem mass_logs (e : Bare.BareExponents n) :
    Thm6IFT.area n * (∫ z, exp (leftLog e z)) = 1 ∧ Thm6IFT.area n * (∫ z, exp (rightLog e z)) = 1 := by
  have b : (∫ t, (profile e).1 t ^ (e.P+1)) = ∫ t, (profile e).2 t ^ (e.Q+1) :=
    (fiber_regular_and_energy e.toGlobal (optimal e).1).2.2.2.2.2.2.2
  simp_rw [exp_left,exp_right,integral_div,← b,← mul_div_assoc]
  exact ⟨div_self (total_pos e).ne',div_self (total_pos e).ne'⟩

private def normalizer (n : ℕ) := -log (Diagonal.mass₀ n)

private theorem base_logs (e : Bare.BareExponents n) (h : Bare.IsDiagonalLieb e) :
    leftLog e = (fun z => normalizer n - (n:ℝ)*height z) ∧
    rightLog e = (fun z => normalizer n - (n:ℝ)*height z) := by
  let m := Diagonal.rho e.hn
  have rad : LiebExistence.RadialAntitonePos m.val := by
    refine ⟨fun x => mul_nonneg (inv_pos.mpr (Diagonal.mass₀_pos e.hn)).le
      (Real.rpow_nonneg (Diagonal.bracket_pos x).le _),fun x y _ hxy => ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Diagonal.bracket_pos x)
      ?_ (by simp)) (inv_pos.mpr (Diagonal.mass₀_pos e.hn)).le
    unfold Diagonal.bracket
    gcongr
  have med : medianPair m m := by
    refine ⟨rad,rad,?_⟩
    rw [← Diagonal.median_one h,← input_F h]
    exact integral_congr_ae (.of_forall fun x => (power_input rad e.p_pos x).symm)
  obtain ⟨l,r⟩ := identify_density e med (attains h)
  have hn : NeZero n := ⟨e.nat_dim_pos.ne'⟩
  let f := fun z => normalizer n - (n:ℝ)*height z
  have eq (x : Global.Space n) (z : ℝ) (hx : ‖x‖ = exp z) :
      exp ((n:ℝ)*z) * m.val x = exp (f z) := by
    have p := Diagonal.mass₀_pos e.hn
    have b : Diagonal.bracket x = exp z * (exp z + exp (-z)) := by
      rw [Diagonal.bracket,hx,mul_add,← Real.exp_add z (-z),add_neg_cancel,Real.exp_zero,sq,add_comm]
    change exp _ * ((Diagonal.mass₀ n)⁻¹ * Diagonal.bracket x ^ (-(n:ℝ))) = _
    rw [Real.rpow_def_of_pos (Diagonal.bracket_pos _),b,
      Real.log_mul (exp_pos _).ne' (by positivity),log_exp,← (show Real.exp (-log (Diagonal.mass₀ n)) = (Diagonal.mass₀ n)⁻¹ by rw [Real.exp_neg,Real.exp_log p])]
    unfold f normalizer height
    simp only [← Real.exp_add]
    congr 1
    ring
  have ident (F : Test) (hc : Continuous F)
      (u : ∀ᵐ x : Global.Space n, exp (F (log ‖x‖)) = exp (f (log ‖x‖))) : F = f := by
    let S := ({0} : Set (Global.Space n))ᶜ
    have j : ContinuousOn (fun x : Global.Space n => log ‖x‖) S :=
      continuous_norm.continuousOn.log fun x hx => norm_ne_zero_iff.mpr hx
    have hf : Continuous f := continuous_const.sub (continuous_const.mul height_good.1)
    have v := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (s := S) u)
      isClosed_singleton.isOpen_compl (Real.continuous_exp.comp_continuousOn (hc.comp_continuousOn j))
      (Real.continuous_exp.comp_continuousOn (hf.comp_continuousOn j))
    funext z
    let x := exp z • SecantSpectrum.standardPole n
    have hnx : ‖x‖ = exp z := by
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le,SecantSpectrum.standardPole_unit e.hn,mul_one]
    have hx : x ∈ S := norm_ne_zero_iff.mp (by rw [hnx]; positivity)
    simpa only [hnx,log_exp] using Real.exp_injective (v hx)
  constructor
  · apply ident (leftLog e) ((continuous_const.mul ((profile e).1.continuous.log fun z =>
      ((optimal e).1.2.1.pos z).ne')).sub continuous_const)
    filter_upwards [l,volume.ae_ne (0 : Global.Space n)] with x hx hx'
    have p := Real.exp_log (norm_pos_iff.mpr hx')
    rw [exp_left,← first_log,← eq x _ p.symm,hx,p]
  · apply ident (rightLog e) ((continuous_const.mul ((profile e).2.continuous.log fun z =>
      ((optimal e).1.2.2.1.pos z).ne')).sub continuous_const)
    filter_upwards [r,volume.ae_ne (0 : Global.Space n)] with x hx hx'
    have p := Real.exp_log (norm_pos_iff.mpr hx')
    rw [exp_right,← second_log,← eq x _ p.symm,hx,p]

private theorem log_value_eq (e : Bare.BareExponents n) :
    valueLog e = (1-1/e.p-1/e.q) * log (total e) := by
  rw [valueLog,(profile_energy e).2]
  exact Real.log_rpow (total_pos e) _

private theorem input_factor {p m u : ℝ} (h : (1/p)*(m+1) = m)
    (hu : 0 < u) (T : ℝ) :
    exp (1/p*((m+1)*log u - log T)) = exp (-(1/p)*log T) * u^m := by
  rw [mul_sub,← mul_assoc,h,Real.rpow_def_of_pos hu,← Real.exp_add]
  congr 1
  ring

private theorem factor_rel {p : ℝ} (hp : 1 < p) : 1/p*(1/(p-1)+1) = 1/(p-1) := by
  have hp' := zero_lt_one.trans hp
  field_simp [(sub_pos.mpr hp).ne']
  ring

private theorem output_factor {θ η m u T : ℝ} (h : θ*(m+1) = m) (hu : 0 < u) :
    exp ((1-θ-η)*log T + ((m+1)*log u - log T) - θ*((m+1)*log u-log T)) =
      exp (-η*log T)*u := by
  rw [show (1-θ-η)*log T + ((m+1)*log u - log T) - θ*((m+1)*log u-log T) =
    -η*log T + log u by linear_combination -log u * h, Real.exp_add,Real.exp_log hu]

private def lag (e : Bare.BareExponents n) := (cylOfExponents e.toGlobal).G

private theorem normalized_rows (e : Bare.BareExponents n) (z : ℝ) :
    conv (lag e) (fun s => exp (1/e.q * rightLog e s)) z =
      exp (valueLog e + leftLog e z - 1/e.p * leftLog e z) ∧
    conv (TailsAndChart.rev (lag e)) (fun s => exp (1/e.p * leftLog e s)) z =
      exp (valueLog e + rightLog e z - 1/e.q * rightLog e z) := by
  have h := (optimal e).1.1.1
  have l : (profile e).1 z = conv (lag e) (fun s => (profile e).2 s ^ e.Q) z := by
    have a := congrFun (congrArg Prod.fst h) z
    simp only [TailsAndChart.T,zero_mul,exp_zero,one_mul] at a
    exact a
  have r : (profile e).2 z =
      conv (TailsAndChart.rev (lag e)) (fun s => (profile e).1 s ^ e.P) z := by
    rw [← TailsAndChart.convRev_eq]
    exact congrFun (congrArg Prod.snd h) z
  have a : 1/e.p*(e.P+1) = e.P := factor_rel e.hp
  have b : 1/e.q*(e.Q+1) = e.Q := factor_rel e.hq
  have hp : ∀ x, 0 < (profile e).1 x := (optimal e).1.2.1.pos
  have hq : ∀ x, 0 < (profile e).2 x := (optimal e).1.2.2.1.pos
  rw [log_value_eq]
  constructor
  · simp only [leftLog,rightLog,fun s => input_factor b (hq s) (total e),output_factor a (hp z)]
    rw [l,conv,conv,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
  · rw [show 1-1/e.p-1/e.q = 1-1/e.q-1/e.p by ring]
    simp only [leftLog,rightLog,fun s => input_factor a (hp s) (total e),output_factor b (hq z)]
    rw [r,conv,conv,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

private theorem lag_symm (e : Bare.BareExponents n) (h : Bare.IsDiagonalLieb e) :
    ∀ z, lag e (-z) = lag e z := by
  have a : e.a-e.β = e.b-e.γ := by rw [e.a_eq,e.b_eq,h.1,h.2.1,h.2.2]
  intro z
  change TailsAndChart.rev (MovingPlanes.sphericalLag ((n:ℝ)-e.α) (e.a-e.β) (e.b-e.γ)
    (SecantSpectrum.standardPole n)) z = MovingPlanes.sphericalLag ((n:ℝ)-e.α) (e.a-e.β)
      (e.b-e.γ) (SecantSpectrum.standardPole n) z
  rw [sphericalLag_rev,a]

private def modelAt (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) : Model n α := by
  let e := Bare.liebDiagonalExponents n hn α ha han
  have h : Bare.IsDiagonalLieb e := ⟨rfl,rfl,rfl⟩
  have b := base_logs e h
  have t : 1/e.p = conformalTheta n α := congrArg Prod.fst (base_coord hn ha han)
  have pn := ha.trans han
  refine ⟨hn,ha,han,normalizer n,valueLog e,Thm6IFT.area n,surface_real_univ_pos hn,lag e,
    (cylOfExponents_kernels e.toGlobal).1.integrable,lag_symm e h,?_,?_⟩
  · have m := (mass_logs e).1
    rw [b.1] at m
    rw [expect_eq (bell_decay (ha.trans han) (normalizer n) Moderate.one).1]
    simpa only [Pi.one_apply,mul_one] using! m
  · funext z
    have a := (normalized_rows e z).1
    rw [b.1,b.2,← h.2.2,t] at a
    have q : conformalTheta n α * n = ((n:ℝ)+α)/2 := by
      unfold conformalTheta; field_simp
    have i (s : ℝ) : conformalTheta n α * (normalizer n - n*height s) =
        conformalTheta n α*normalizer n - ((n:ℝ)+α)/2 * height s := by
      rw [mul_sub,← mul_assoc,q]
    simp_rw [i] at a
    unfold bell
    rw [a]
    congr 1
    ring


/-! ## Restricting the implicit chart to a line -/

private theorem no_cut (e : Bare.BareExponents n) (h : Bare.IsDiagonalLieb e) :
    marks e = fun _ => none := by
  have a : e.a-e.β = e.b-e.γ := by rw [e.a_eq,e.b_eq,h.1,h.2.1,h.2.2]
  have b := unweighted_gaps e h.1 h.2.1
  rw [A₀,B₀,P₀,Q₀,a] at b
  funext i
  change (if i then TailsAndChart.mark e.P e.Q (e.a-e.β) (e.b-e.γ)
    else TailsAndChart.mark e.P e.Q (e.b-e.γ) (e.a-e.β)) = none
  simp [a,TailsAndChart.mark,not_le.mpr b.1,not_le.mpr b.2]

private theorem plain_chart (e : Bare.BareExponents n) (h : Bare.IsDiagonalLieb e)
    (y : Coordinates) (w : TailsAndChart.Tangent) :
    reconstructAt e (y,w) = TailsAndChart.W (system n y) w.1 := by
  have q : TailsAndChart.N (marks e) (system n y) w.2
      (TailsAndChart.W (system n y) w.1) = 0 := by
    ext <;> simp [TailsAndChart.N,TailsAndChart.cutRow,TailsAndChart.χ,no_cut e h]
  exact (congrArg (_ + ·) q).trans (add_zero _)

private def logLift (a b m T : ℝ → ℝ) (u : ℝ → C(EReal,ℝ)) (t z : ℝ) :=
  (m t + 1)*(log (u t z) - a t * max (-z) 0 - b t * max z 0) - log (T t)

private theorem logLift_path {a b m T : ℝ → ℝ} {u : ℝ → C(EReal,ℝ)} {δ : ℝ}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (hm : AnalyticAt ℝ m 0)
    (ha₀ : a 0 * (m 0+1) = n) (hb₀ : b 0 * (m 0+1) = n)
    (hT : ContDiffAt ℝ 2 T 0) (hp : 0 < T 0) (hu : ContDiffAt ℝ 2 u 0)
    (hd : 0 < δ) (hz : ∀ z, δ ≤ u 0 z) : LogPath (logLift a b m T u) n := by
  have d : AnalyticAt ℝ (fun t => m t+1) 0 := hm.add analyticAt_const
  refine ⟨fun t => a t*(m t+1), fun t => b t*(m t+1), ha.mul d,hb.mul d,ha₀,hb₀,?_⟩
  have f := ((Family.chart hu).log hd (fun z => hz z)).scale d.contDiffAt
  have g := Family.one.scale (hT.log hp.ne').neg
  refine (f.add g).congr (.of_forall fun t z => ?_)
  unfold logLift
  ring

private theorem logLift_eval (a b z w : ℝ) (hw : 0 < w) :
    log w - a * max (-z) 0 - b * max z 0 = log (TailsAndChart.weight a b z * w) := by
  rw [TailsAndChart.weight,Real.log_mul (exp_pos _).ne' hw.ne',Real.log_exp]
  ring

set_option maxHeartbeats 900000 in
private theorem lifted_paths (e : Bare.BareExponents n) (h : Bare.IsDiagonalLieb e)
    (v : Coordinates) :
    ∃ F B : ℝ → Test, LogPath F n ∧ LogPath B n ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ d : Bare.BareExponents n, coord d = ray (coord e) v t →
        F t = leftLog d ∧ B t = rightLog d := by
  obtain ⟨g,hg,hd,he⟩ := identified_chart e (k := ∞) (by decide) (regular e).1
  let r := ray (coord e) v
  have r₀ : r 0 = coord e := by simp [r,ray]
  have hr : AnalyticAt ℝ r 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let W := g ∘ r
  let s := fun t => (r t,W t)
  have W₀ : W 0 = point e := by simp [W,r₀,hg]
  have s₀ : s 0 = Thm6IFT.center e := by simp [s,r₀,W₀,Thm6IFT.center]
  have hw : ContDiffAt ℝ 2 W 0 := by
    rw [← r₀] at hd
    exact (hd.of_le (by decide)).comp 0 hr.contDiffAt
  let T := massAt e ∘ s
  have hT : ContDiffAt ℝ 2 T 0 := by
    have a := (regular e).2
    rw [← s₀] at a
    exact (a.of_le (by decide)).comp 0 (hr.contDiffAt.prodMk hw)
  have hp : 0 < T 0 := by simpa only [T,Function.comp_apply,s₀,base_mass] using total_pos e
  obtain ⟨δ,hδ,hb⟩ := base_positive e
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, δ < (W t).1.1 z ∧ δ < (W t).1.2 z := by
    have f := hw.fst.continuousAt
    have m : ∀ᶠ w in 𝓝 (W 0).1, w ∈ Metric.ball (point e).1 δ := by
      rw [W₀]; exact Metric.ball_mem_nhds _ hδ
    exact (f.eventually m).mono fun t ht => hb _ ht
  have pos := near.self_of_nhds
  let a := Thm6IFT.left n ∘ r
  let b := Thm6IFT.right n ∘ r
  let p := fun t => (system n (r t)).P
  let q := fun t => (system n (r t)).Q
  have eq : e.a = e.b := by rw [e.a_eq,e.b_eq,h.2.2]
  have a₀ : a 0 = e.a := by
    change (system n (r 0)).A = e.a
    rw [r₀,system_coord]; change e.a - e.β = _; rw [h.1,sub_zero]
  have b₀ : b 0 = e.b := by
    change (system n (r 0)).B = e.b
    rw [r₀,system_coord]; change e.b - e.γ = _; rw [h.2.1,sub_zero]
  have p₀ : p 0 = e.P := by unfold p; rw [r₀,system_coord]; rfl
  have q₀ : q 0 = e.Q := by unfold q; rw [r₀,system_coord]; rfl
  obtain ⟨i,j,k,l,_⟩ := rates_analytic e
  refine ⟨logLift a b p T (fun t => (W t).1.1),logLift b a q T (fun t => (W t).1.2),
    logLift_path (i.comp_of_eq hr r₀) (j.comp_of_eq hr r₀) (k.comp_of_eq hr r₀)
      (by rw [a₀,p₀]; exact (first_exponent e).1) (by rw [b₀,p₀,← eq]; exact (first_exponent e).1)
      hT hp hw.fst.fst hδ (fun z => (pos z).1.le),
    logLift_path (j.comp_of_eq hr r₀) (i.comp_of_eq hr r₀) (l.comp_of_eq hr r₀)
      (by rw [b₀,q₀]; exact (second_exponent e).1) (by rw [a₀,q₀,eq]; exact (second_exponent e).1)
      hT hp hw.fst.snd hδ (fun z => (pos z).2.le),?_⟩
  filter_upwards [near,(ray_lim (coord e) v).eventually he] with t ht h' d hd'
  obtain ⟨_,_,hf,hm⟩ := h' d hd'
  change reconstructAt e (r t,W t) = _ at hf
  rw [plain_chart e h] at hf
  change T t = total d at hm
  have pi : p t = d.P := by unfold p; rw [show r t = coord d from hd'.symm,system_coord]; rfl
  have qi : q t = d.Q := by unfold q; rw [show r t = coord d from hd'.symm,system_coord]; rfl
  constructor
  · funext z
    have h₁ : TailsAndChart.weight (a t) (b t) z * (W t).1.1 z = (profile d).1 z :=
      congrFun (congrArg Prod.fst hf) z
    rw [logLift,leftLog,logLift_eval _ _ _ _ (hδ.trans (ht z).1),h₁,pi,hm]
  · funext z
    have h₂ : TailsAndChart.weight (b t) (a t) z * (W t).1.2 z = (profile d).2 z :=
      congrFun (congrArg Prod.snd hf) z
    rw [logLift,rightLog,logLift_eval _ _ _ _ (hδ.trans (ht z).2),h₂,qi,hm]

/-! ## Fixed-order directions in the admissible cone -/

private theorem lag_move {e d : Bare.BareExponents n} {v : Coordinates} {t : ℝ}
    (h : Bare.IsDiagonalLieb e) (hv : changeOrder n v = 0) (hc : coord d = ray (coord e) v t) :
    (∀ z, lag d z = exp (-(t*lagSpeed n v)*z) * lag e z) ∧
    (∀ z, TailsAndChart.rev (lag d) z = exp (-(t*(-lagSpeed n v))*z) * lag e z) := by
  have q : order n (coord d) = order n (coord e) := by
    rw [hc]
    simp only [order,ray,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold changeOrder at hv
    linear_combination t*hv
  have a : Thm6IFT.left n (coord d) = Thm6IFT.left n (coord e) - t*lagSpeed n v := by
    rw [hc]
    simp [Thm6IFT.left,ray,lagSpeed]
    ring
  have b : Thm6IFT.right n (coord d) = Thm6IFT.right n (coord e) + t*lagSpeed n v := by
    rw [hc]
    simp [Thm6IFT.right,ray,lagSpeed]
    unfold changeOrder at hv
    linear_combination -t*hv
  have p (z : ℝ) : lag d z = exp (-(t*lagSpeed n v)*z) * lag e z := by
    rw [lag,lag,← system_coord,← system_coord]
    simp only [system,q,a,b,MovingPlanes.sphericalLag,← mul_assoc,← Real.exp_add]
    congr 2
    linear_combination -(t*lagSpeed n v)*(abs_parts z).1
  refine ⟨p,fun z => ?_⟩
  rw [TailsAndChart.rev,p,lag_symm e h]
  simp

private theorem transport_row {G J : Test} {θ δ ε g t : ℝ} {L : ℝ → ℝ} {F B : ℝ → Test}
    (hj : ∀ z, J z = exp (-(t*g)*z)*G z)
    (row : ∀ z, conv J (fun x => exp ((θ+t*ε)*B t x)) z =
      exp (L t + F t z - (θ+t*δ)*F t z)) (z : ℝ) :
    conv G (fun x => exp (incoming θ ε g B t x)) z =
      exp (outgoing θ δ (-g) L F t z) := by
  have a : conv G (fun x => exp (incoming θ ε g B t x)) z =
      exp (t*(g*z))*conv J (fun x => exp ((θ+t*ε)*B t x)) z := by
    rw [conv,conv,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hj,incoming,mul_comm (exp (-(t*g)*x)),mul_assoc,mul_left_comm (exp (t*(g*z)))]
    simp only [← Real.exp_add]
    congr 2
    ring
  rw [a,row,← Real.exp_add,outgoing,incoming]
  congr 1
  ring

private theorem value_jet {e : Bare.BareExponents n} {L : Coordinates → ℝ}
    (h : ContDiffAt ℝ 2 L (coord e)) (he : L (coord e) = valueLog e) (v : Coordinates) :
    Jet (L ∘ ray (coord e) v) (valueLog e) (fderiv ℝ L (coord e) v)
      (fderiv ℝ (fderiv ℝ L) (coord e) v v) := by
  have z : ray (coord e) v 0 = coord e := by simp [ray]
  refine ⟨by rw [Function.comp_apply,z,he],?_,?_,?_⟩
  · have d : ContDiffAt ℝ 2 (ray (coord e) v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (show ContDiffAt ℝ 2 L (ray (coord e) v 0) by rw [z]; exact h).comp _ d
  · simpa only [z] using (ray_first h v).self_of_nhds
  · exact (ray_second h v).congr_of_eventuallyEq ((ray_first h v).mono fun _ a => a.deriv)

private def slope (n : ℕ) (v : Coordinates) :=
  let E := expect (Thm6IFT.area n) (bell (normalizer n) n)
  E (radial (-(n:ℝ)*v.1) (-lagSpeed n v) (v.1*normalizer n)) +
  E (radial (-(n:ℝ)*v.2.1) (lagSpeed n v) (v.2.1*normalizer n))

set_option maxHeartbeats 1400000 in
private theorem fixed_order (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {v : Coordinates} (hv : changeOrder n v = 0) (hb : 0 ≤ v.2.2.1) (hg : 0 ≤ v.2.2.2)
    {L : Coordinates → ℝ} :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    ContDiffAt ℝ 2 L y →
    (∀ᶠ z in 𝓝 y, ∀ d : BareExponents n, coordinates d = z →
      L z = log (sharpSWConstant d).toReal) →
    fderiv ℝ L y v = slope n v ∧
    fderiv ℝ (fderiv ℝ L) y v v = conformalHessian n α v := by
  intro y hL he
  let e := Bare.liebDiagonalExponents n hn α ha han
  have h : Bare.IsDiagonalLieb e := ⟨rfl,rfl,rfl⟩
  let M := modelAt hn ha han
  let r := ray (coord e) v
  have h₀ : L (coord e) = valueLog e := he.self_of_nhds (ofBare e) rfl
  have j := value_jet (e := e) hL h₀ v
  obtain ⟨F,B,hF,hB,eq⟩ := lifted_paths e h v
  have b := eq.self_of_nhds e (by simp [ray])
  obtain ⟨f₀,b₀⟩ := base_logs e h
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : Bare.BareExponents n, coord d = r t ∧
      F t = leftLog d ∧ B t = rightLog d ∧ L (r t) = valueLog d := by
    filter_upwards [ray_in e hb hg,eq.filter_mono nhdsWithin_le_nhds,
      ((ray_lim (coord e) v).eventually he).filter_mono nhdsWithin_le_nhds] with t ht hp hj
    obtain ⟨d,hd⟩ := ht
    exact ⟨d,hd,(hp d hd).1,(hp d hd).2,hj (ofBare d) hd⟩
  have rows : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ z, conv M.G (fun x => exp (incoming (conformalTheta n α) v.2.1 (lagSpeed n v) B t x)) z =
        exp (outgoing (conformalTheta n α) v.1 (-lagSpeed n v) (L ∘ r) F t z)) ∧
      (∀ z, conv M.G (fun x => exp (incoming (conformalTheta n α) v.1 (-lagSpeed n v) F t x)) z =
        exp (outgoing (conformalTheta n α) v.2.1 (lagSpeed n v) (L ∘ r) B t z)) := by
    filter_upwards [near] with t ht
    obtain ⟨d,hd,hf,hb',hl⟩ := ht
    have p := lag_move h hv hd
    have hx : coord e = (conformalTheta n α,conformalTheta n α,0,0) := base_coord hn ha han
    have i : 1/d.p = conformalTheta n α + t*v.1 := by
      change (coord d).1 = _; rw [hd]; unfold r; rw [hx]; rfl
    have k : 1/d.q = conformalTheta n α + t*v.2.1 := by
      change (coord d).2.1 = _; rw [hd]; unfold r; rw [hx]; rfl
    constructor
    · refine transport_row (F := F) (B := B) p.1 fun z => ?_
      rw [Function.comp_apply,hl,hf,hb',← i,← k]
      exact (normalized_rows d z).1
    · have a := transport_row (F := B) (B := F) (θ := conformalTheta n α)
        (ε := v.1) (δ := v.2.1) (L := L ∘ r) p.2 (fun z => by
          rw [Function.comp_apply,hl,hf,hb',← i,← k]
          exact (normalized_rows d z).2)
      rw [neg_neg] at a
      exact a
  apply M.differentiate hv j
  refine ⟨F,B,hF,hB,b.1.trans f₀,b.2.trans b₀,?_,?_,rows.mono fun _ p => p.1,rows.mono fun _ p => p.2⟩
  · filter_upwards [near] with t ht
    obtain ⟨d,_,hf,_⟩ := ht
    rw [hf]; exact (mass_logs d).1
  · filter_upwards [near] with t ht
    obtain ⟨d,_,_,hb',_⟩ := ht
    rw [hb']; exact (mass_logs d).2

/-! ## The order tangent, the mixed terms, and polarization at the corner -/

/-- The fixed-order first derivative is independent of the order. This
uses the same local representative at every point of the diagonal line. -/
private theorem mixed_zero (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {v : Coordinates} (hv : changeOrder n v = 0) (hb : 0 ≤ v.2.2.1) (hg : 0 ≤ v.2.2.2)
    {L : Coordinates → ℝ} (h : Represents (liebDiagonalExponents n hn α ha han) L) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    fderiv ℝ (fderiv ℝ L) y (tangent n) v = 0 := by
  intro y
  have h₂ : ContDiffAt ℝ 2 L y := h.1.of_le (by decide)
  let r := ray y (tangent n)
  have hr := ray_lim y (tangent n)
  have ht : Tendsto (fun t : ℝ => α+t) (𝓝 0) (𝓝 α) := by
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := α)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  have eq : (fun t => fderiv ℝ L (r t) v) =ᶠ[𝓝 (0:ℝ)] fun _ => slope n v := by
    filter_upwards [hr.eventually (h₂.eventually (by decide)), hr.eventually h.2.eventually_nhds,
      ht.eventually (isOpen_Ioo.eventually_mem (show α ∈ Ioo (0:ℝ) (n:ℝ) from ⟨ha,han⟩))]
      with t hd he hp
    have hy : coordinates (liebDiagonalExponents n hn (α+t) hp.1 hp.2) = r t := by
      simpa only [add_sub_cancel_left] using tangent_coord hn ha han hp
    change ContDiffAt ℝ 2 L (r t) at hd
    change ∀ᶠ z in 𝓝 (r t), ∀ d : BareExponents n, coordinates d = z →
      L z = log (sharpSWConstant d).toReal at he
    rw [← hy] at hd he ⊢
    exact (fixed_order hn hp.1 hp.2 hv hb hg hd he).1
  have hd : ContDiffAt ℝ 1 (fderiv ℝ L) y := h₂.fderiv_right (by decide)
  have hh := hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ray_hasDeriv y (tangent n) 0) (by simp [ray])
  have d : HasDerivAt (fun t => fderiv ℝ L (r t) v)
      (fderiv ℝ (fderiv ℝ L) y (tangent n) v) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero] using hh.clm_apply (hasDerivAt_const (0:ℝ) v)
  exact d.unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq eq)

private theorem split_order (ha : 0 < α) (han : α < n) (v : Coordinates)
    (hw : changeOrder n (v - changeOrder n v • tangent n) = 0) :
    conformalHessian n α (v - changeOrder n v • tangent n) +
      changeOrder n v ^ 2 * orderCoeff n α = conformalHessian n α v := by
  let w := v - changeOrder n v • tangent n
  have b : w.2.2.1 = v.2.2.1 := by simp [w,tangent]
  have g : w.2.2.2 = v.2.2.2 := by simp [w,tangent]
  have d : w.1 - w.2.1 = v.1 - v.2.1 := by simp [w,tangent]
  have form (x : Coordinates) : conformalHessian n α x =
      changeOrder n x^2 * orderCoeff n α +
      ((x.2.2.1 + x.2.2.2)^2/2) * conformalEvenPlusCoeff n α +
      ((n*(x.1-x.2.1))^2/2) * conformalEvenMinusCoeff n α +
      ((n*(x.1-x.2.1)+x.2.2.1-x.2.2.2)^2/2) * conformalOddMinusCoeff n α := by
    rw [(orderCoeff_spec ha han).1]
    rfl
  rw [form w,form v,hw,b,g,d]
  ring

private theorem inward_hessian (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {v : Coordinates} (hb : 0 ≤ v.2.2.1) (hg : 0 ≤ v.2.2.2)
    {L : Coordinates → ℝ} (h : Represents (liebDiagonalExponents n hn α ha han) L) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    fderiv ℝ (fderiv ℝ L) y v v = conformalHessian n α v := by
  intro y
  let w := v - changeOrder n v • tangent n
  have hw : changeOrder n w = 0 := by
    have q := tangent_order hn
    unfold changeOrder at q
    simp only [w,changeOrder,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -((n:ℝ)*(v.1+v.2.1)+v.2.2.1+v.2.2.2) * q
  have b : 0 ≤ w.2.2.1 := by simpa [w,tangent] using hb
  have g : 0 ≤ w.2.2.2 := by simpa [w,tangent] using hg
  have h₂ : ContDiffAt ℝ 2 L y := h.1.of_le (by decide)
  have i := (fixed_order hn ha han hw b g h₂ h.2).2
  have j := mixed_zero hn ha han hw b g h
  have k := order_hessian hn ha han h
  change fderiv ℝ (fderiv ℝ L) y w w = conformalHessian n α w at i
  change fderiv ℝ (fderiv ℝ L) y (tangent n) w = 0 at j
  change fderiv ℝ (fderiv ℝ L) y (tangent n) (tangent n) = orderCoeff n α at k
  have l := h₂.isSymmSndFDerivAt (by simp) w (tangent n)
  have e : v = w + changeOrder n v • tangent n := (sub_add_cancel ..).symm
  rw [← split_order ha han v hw]
  conv_lhs => rw [e]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,l,j,k,i]
  ring

set_option maxHeartbeats 800000 in
private theorem parallelogram (n : ℕ) (α : ℝ) (x y : Coordinates) :
    conformalHessian n α (x+y) + conformalHessian n α (x-y) =
      2*conformalHessian n α x + 2*conformalHessian n α y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  simp only [conformalHessian, Prod.mk_sub_mk]
  ring

private theorem all_directions (hn : 1 ≤ n) (ha : 0 < α) (han : α < n)
    {L : Coordinates → ℝ} (h : Represents (liebDiagonalExponents n hn α ha han) L)
    (v : Coordinates) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    fderiv ℝ (fderiv ℝ L) y v v = conformalHessian n α v := by
  intro y
  let x : Coordinates := (0,0,|v.2.2.1|,|v.2.2.2|)
  have i := inward_hessian hn ha han (v := x) (abs_nonneg _) (abs_nonneg _) h
  have p := inward_hessian hn ha han (v := x+v)
    (neg_le_iff_add_nonneg.mp (neg_le_abs v.2.2.1)) (neg_le_iff_add_nonneg.mp (neg_le_abs v.2.2.2)) h
  have m := inward_hessian hn ha han (v := x-v)
    (sub_nonneg.mpr (le_abs_self _)) (sub_nonneg.mpr (le_abs_self _)) h
  have e := parallelogram n α x v
  rw [← p,← m,← i] at e
  simp only [map_add,map_sub,add_apply,sub_apply] at e
  linear_combination e / 2

/-! ## Pure statements of the two curvature identities -/

/-- The four squares of §8, with an ambient smooth sharp value, the exact
Funk–Hecke ratios, strict coefficient signs and absolute summability.
The degree-one symmetric mode is omitted. -/
theorem pure_prop_conformal_hessian_four_squares (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let Rp := fun l => (1+k l)/(1-θ*(1+k l))
    let Rm := fun l => (1-k l)/(1-θ*(1-k l))
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let A := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < A ∧
    (∀ l ≥ 2, 0 < a l * Rp l) ∧ (∀ l ≥ 1, 0 < a l * Rm l) ∧
    ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ e : BareExponents n, coordinates e = z →
        L z = Real.log (sharpSWConstant e).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      (∀ w : Coordinates, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y w w) ∧
      ∀ v : Coordinates,
        let dα := (n:ℝ)*(v.1+v.2.1)+v.2.2.1+v.2.2.2
        let b := v.2.2.1+v.2.2.2
        let d := (n:ℝ)*(v.1-v.2.1)
        let c := d+v.2.2.1-v.2.2.2
        let evenPart := fun l => if 2 ≤ l ∧ Even l then
          a l * (b^2 * Rp l + d^2 * Rm l) else 0
        let oddPart := fun l => if 1 ≤ l ∧ Odd l then a l * Rm l else 0
        Summable evenPart ∧ Summable oddPart ∧
        fderiv ℝ (fderiv ℝ L) y v v =
          dα^2 * A + 1/2 * (∑' l, evenPart l) + c^2/2 * ∑' l, oddPart l := by
  intro y D k a θ Rp Rm ψ₁ A
  obtain ⟨z,o,r,m,p,q,u,w,ev,od,_⟩ := pure_prop_conformal_hessian_coefficients hn ha han
  obtain ⟨L,h,hd,hp⟩ := representative (liebDiagonalExponents n hn α ha han)
  refine ⟨z,o,r,m,p,q,u,w,L,h.1,h.2,hd,hp,?_⟩
  intro v dα b d c evenPart oddPart
  exact ⟨ev b d,od,(all_directions hn ha han h v).trans (expansion hn ha han v)⟩

/-- The fixed-order diagonal tilt combines the even and odd antisymmetric
modes into one strictly positive series, including degree one. -/
theorem pure_prop_conformal_hessian_diag_curv (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    let v : Coordinates := (1,-1,0,0)
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let term := fun l : ℕ => if 1 ≤ l then
      a l * ((1-k l)/(1-θ+θ*k l)) else 0
    Summable term ∧ (∀ l ≥ 1, 0 < term l) ∧
    ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ e : BareExponents n, coordinates e = z →
        L z = Real.log (sharpSWConstant e).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      fderiv ℝ (fderiv ℝ L) y v v = 2*(n:ℝ)^2 * (∑' l, term l) ∧
      0 < fderiv ℝ (fderiv ℝ L) y v v ∧ 0 < 2*(n:ℝ)^2 * (∑' l, term l) := by
  intro y v D k a θ term
  have e : term = fun l : ℕ =>
      if 1 ≤ l then logMomentSq n l * resolventMinus n α l else 0 := by
    funext l
    unfold term
    rw [show 1-θ+θ*k l = 1-θ*(1-k l) by ring]
    rfl
  obtain ⟨L,h,hd,hp⟩ := representative (liebDiagonalExponents n hn α ha han)
  have i : fderiv ℝ (fderiv ℝ L) y v v = 2*(n:ℝ)^2 * (∑' l, term l) := by
    rw [e]
    exact (all_directions hn ha han h v).trans (conformal_hessian_tilt_eq hn ha han)
  have p := hp v (by simp [v])
  refine ⟨e.symm ▸ (tilt_hasSum hn ha han).summable,?_,L,h.1,h.2,hd,i,p,p.trans_eq i⟩
  intro l hl
  simp only [e,ite_eq_left (show 1 ≤ l from hl)]
  exact mul_pos (logMomentSq_pos hn) (resolventMinus_pos hn ha han hl)

/-! ## Kernel and signature audit

Check the proof dependencies of every local declaration. In each public
signature follow types transitively, including all bodies, constructors,
projections and recursion rules in the pure dictionary. Only the library
boundary stops traversal of bodies.
-/

open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[
    `HlsLean.ConformalHessian.pure_prop_conformal_hessian_order,
    `HlsLean.ConformalHessian.pure_prop_conformal_hessian_coefficients,
    `HlsLean.ConformalHessian.pure_prop_conformal_hessian_four_squares,
    `HlsLean.ConformalHessian.pure_prop_conformal_hessian_diag_curv]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut localCount : Nat := 0
  for (c,ci) in env.constants.map₂ do
    localCount := localCount + 1
    if let .axiomInfo _ := ci then throwError "Local postulate {c}"
    if c.getPrefix == `HlsLean.ConformalHessian && ci.isTheorem && !roots.contains c then
      throwError "Unlisted public theorem {c}"
    for a in (← Lean.collectAxioms c) do
      unless allowed.contains a do throwError "Forbidden dependency {a} in {c}"
  let mut pending : Array Name := #[]
  for name in roots do
    let some (.thmInfo th) := env.constants.map₂.find? name
      | throwError "Missing local theorem {name}"
    let deps ← Lean.collectAxioms name
    for a in deps do
      unless allowed.contains a do throwError "Forbidden dependency {a} in {name}"
    pending := pending ++ th.type.getUsedConstants
    logInfo m!"{name} uses {deps}"
  let mut seen : Std.HashSet Name := {}
  let mut dictionary : Nat := 0
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some idx := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let some src := env.header.moduleNames[idx.toNat]? | throwError "No module for {c}"
    let some ci := env.find? c | throwError "Unknown dependency {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf src || (`Mathlib).isPrefixOf src then continue
    unless src == `HlsLean.PureBareDefinitions &&
        (`HlsLean.PureBare).isPrefixOf (privateToUserName c) do
      throwError "Forbidden dependency {c} from {src} in a signature"
    dictionary := dictionary + 1
    if let some body := ci.value? (allowOpaque := true) then
      pending := pending ++ body.getUsedConstants
    match ci with
    | .axiomInfo _ => throwError "Dictionary postulate {c}"
    | .inductInfo ind =>
      pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
      if isStructure env c then
        for field in getStructureFields env c do
          let some proj := getProjFnForField? env c field
            | throwError "Missing projection {c}.{field}"
          pending := pending.push proj
    | .ctorInfo ctor => pending := pending.push ctor.induct
    | .recInfo recInfo =>
      pending := pending ++ recInfo.all.toArray
      for rule in recInfo.rules do
        pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"PASS {localCount} local declarations, {roots.size} public signatures, {seen.size} dependencies ({dictionary} PureBare), 0 type leaks, 0 local postulates."


end HlsLean.ConformalHessian
