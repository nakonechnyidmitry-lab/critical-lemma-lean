import HlsLean.BareDefinitions
import HlsLean.Foundations.HLSBound
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.OperatorCompactness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Complex and Signed Real Extensions for Critical HLS and Stein–Weiss

This module extends the nonnegative critical Hardy–Littlewood–Sobolev and doubly-weighted
Stein–Weiss theory (`HlsLean.BareDefinitions`, `HlsLean.Foundations.HLSBound`,
`HlsLean.Foundations.MorseCompactness`, `HlsLean.Foundations.OperatorCompactness`) to
**arbitrary real (`ℝⁿ → ℝ`) and complex (`ℝⁿ → ℂ`) functions**, with zero `sorry`,
zero custom axioms, and zero unproved spectral-gap assumptions:

1. **Complex & Real Stein–Weiss Functionals and Triangle Inequality:**
   - `swFunctionalComplex`, `complexDeficit`, `phaseDeficit`, `unitPhase`, `unitSign`.
   - `norm_swFunctionalComplex_le` & `norm_swFunctionalComplex_le_of_memLp`:
     `‖∬ f(x) K(x, y) g(y) dx dy‖ ≤ ∬ ‖f(x)‖ K(x, y) ‖g(y)‖ dx dy`.
   - `sharpSWConstant_eq_global_sharp` and `isBareExtremal_iff_global_extremal`.

2. **Phase Rigidity (`ℂ`) and Sign Rigidity (`ℝ`) for Strictly Positive Kernel `swKernel > 0` a.e.:**
   - `complex_phase_rigidity`: equality `‖ℐ_ℂ(f, g)‖ = ℐ(|f|, |g|) > 0` forces constant unit
     phases `u, v ∈ 𝕊¹` with `f =ᵐ u * ‖f‖` and `g =ᵐ v * ‖g‖`.
   - `real_sign_rigidity`: equality `|ℐ(f, g)| = ℐ(|f|, |g|) > 0` forces constant signs
     `s₁, s₂ ∈ {-1, 1}` with `f =ᵐ s₁ * |f|` and `g =ᵐ s₂ * |g|`.
   - `complex_extremal_phase_rigidity`, `real_extremal_sign_rigidity`,
     `complex_uniqueness_of_nonneg_uniqueness`, `signed_real_uniqueness_of_nonneg_uniqueness`.

3. **Unconditional Coupling Contraction (`c₀ < 1`) & Orbit Invariance:**
   - `bareExtremal_euler_equations`: every bare extremizer `(F, G)` satisfies `F > 0, G > 0` a.e.
     and both Euler–Lagrange equations with constant `C_♯`.
   - `extremizer_coupling_contraction`: using `OperatorCompactness.schurOp`,
     `gain_of_bilinear_enorm`, `isCompactOperator_of_hypercontractive`, and `Riesz.compact_max`,
     we prove unconditionally that the probability coupling `dπ = C_♯⁻¹ F K G dx dy` of any
     extremizer `(F, G)` has a strict centered contraction constant `c₀ ∈ [0, 1)`.
   - `couplingContraction_of_orbit`: affine change of variables proves `c₀` is invariant across
     the entire geometric symmetry orbit `SameNormalizedOrbit`.

4. **Quantitative Phase-Deficit Decomposition & Bianchi–Egnell Transfer to `ℂ` and `ℝ`:**
   - `complex_deficit_decomp`:
     `1 - ‖ℐ_ℂ(f, g)‖ / C_♯ = (1 - ℐ(|f|, |g|) / C_♯) + (ℐ(|f|, |g|) - ‖ℐ_ℂ(f, g)‖) / C_♯`.
   - `phaseDeficit_eq_integral_phase_diff`: exact quadratic identity via
     `1 - Re(ϕ * star ψ) = ‖ϕ - ψ‖² / 2`.
   - `complex_phase_deviation_control` & `real_sign_deviation_control`: explicit lower control of
     both the weighted phase deviation `∫ ‖f‖^p ‖ϕ - u‖² + ∫ ‖g‖^q ‖ψ - v‖²` and the complex/real
     Mazur distance via `Stability.phase_alignment` and `Stability.phase_quantitative`.
   - `complex_bianchi_egnell_of_nonneg` & `real_bianchi_egnell_of_nonneg`: full quantitative
     transfer of nonnegative Bianchi–Egnell stability (both Mazur and optimal-power `L^p × L^q`)
     to arbitrary complex (`ℂ`) and sign-changing real (`ℝ`) unit pairs with explicit constants.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology RealInnerProductSpace

namespace HlsLean.ComplexExt

open HlsLean.Bare

/-! ### Private Utility Lemmas (Product a.e., Complex Coercions, Unit Circle, `L²` Norm) -/

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ z : α × β ∂μ.prod ν, P z.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : β → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ z : α × β ∂μ.prod ν, P z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

private lemma measurable_ofReal_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => (f x : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp hf

private lemma aemeasurable_ofReal_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEMeasurable f μ) : AEMeasurable (fun x => (f x : ℂ)) μ :=
  Complex.continuous_ofReal.measurable.comp_aemeasurable hf

private lemma memLp_ofReal_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x => (f x : ℂ)) p μ :=
  ⟨Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.1,
    by rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => Complex.norm_real (f x))]; exact hf.2⟩

private lemma complex_mul_star_self {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma complex_star_mul_self {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact complex_mul_star_self hz

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma ennreal_enorm_self (x : ℝ≥0∞) : ‖x‖ₑ = x := rfl

private lemma toReal_enorm_eq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    (‖x‖ₑ).toReal = ‖x‖ := by
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg x)]

private lemma l2_sq_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply, sq]

/-! ## Section 1: Complex & Real Functionals, Elementary Complex Identities & `sharpSWConstant` -/

/-- The complex-valued bilinear Stein–Weiss integral functional on `ℝⁿ`:
`ℐ_{α,β,γ}^{ℂ}(f, g) = ∬_{ℝⁿ × ℝⁿ} f(x) * K_{α,β,γ}(x, y) * g(y) dx dy`. -/
def swFunctionalComplex {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume

/-- Complex Bianchi–Egnell stability deficit `1 - ‖ℐ_ℂ(f, g)‖ / C_♯`. -/
def complexDeficit {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  1 - ‖swFunctionalComplex e f g‖ / (sharpSWConstant e).toReal

/-- Nonnegative phase deficit `(ℐ(|f|, |g|) - ‖ℐ_ℂ(f, g)‖) / C_♯`. -/
def phaseDeficit {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  (swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) -
    ‖swFunctionalComplex e f g‖) / (sharpSWConstant e).toReal

/-- Pointwise unit phase `z / ‖z‖` for `z ≠ 0`, defaulted to `1` at `z = 0`. -/
def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Pointwise unit sign `-1` for `r < 0` and `+1` for `r ≥ 0`. -/
def unitSign (r : ℝ) : ℝ :=
  if r < 0 then -1 else 1

theorem unitPhase_norm (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem unitPhase_mul_norm (z : ℂ) : unitPhase z * (‖z‖ : ℂ) = z := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

theorem measurable_unitPhase : Measurable unitPhase := by
  unfold unitPhase
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (measurable_id.div (measurable_ofReal_comp continuous_norm.measurable))

theorem unitPhase_ofReal_im (r : ℝ) : (unitPhase (r : ℂ)).im = 0 := by
  unfold unitPhase
  split_ifs with hr
  · simp
  · rw [show ((‖(r : ℂ)‖ : ℝ) : ℂ) = ((|r| : ℝ) : ℂ) by simp [Complex.norm_real, Real.norm_eq_abs],
      ← Complex.ofReal_div, Complex.ofReal_im]

theorem unitPhase_ofReal_re_mem (r : ℝ) :
    (unitPhase (r : ℂ)).re ∈ ({-1, 1} : Set ℝ) := by
  have him := unitPhase_ofReal_im r
  have hn := unitPhase_norm (r : ℂ)
  have hsq := Complex.normSq_eq_norm_sq (unitPhase (r : ℂ))
  rw [Complex.normSq_apply, him, hn] at hsq
  have h1 : (unitPhase (r : ℂ)).re ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp h1 with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem unitSign_mem (r : ℝ) : unitSign r ∈ ({-1, 1} : Set ℝ) := by
  unfold unitSign; split_ifs <;> simp

theorem unitSign_mul_abs (r : ℝ) : unitSign r * |r| = r := by
  unfold unitSign
  split_ifs with hr
  · rw [abs_of_neg hr]; ring
  · rw [abs_of_nonneg (not_lt.mp hr)]; ring

theorem complex_norm_sub_sq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem complex_one_sub_re_mul_star {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    1 - (a * star b).re = ‖a - b‖ ^ 2 / 2 := by
  have h := complex_norm_sub_sq a b
  rw [ha, hb] at h
  linarith

theorem complex_re_eq_norm_iff (z : ℂ) : z.re = ‖z‖ ↔ z = (‖z‖ : ℂ) := by
  constructor
  · intro h
    apply Complex.ext
    · simpa using h
    · simp only [Complex.ofReal_im]
      have hsq := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, h] at hsq
      nlinarith [sq_nonneg z.im]
  · intro h
    conv_lhs => rw [h]
    exact Complex.ofReal_re ‖z‖

theorem swKernel_nonneg (n : ℕ) (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ swKernel n α β γ x y := by
  unfold swKernel
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)

theorem measurable_swKernel (n : ℕ) (α β γ : ℝ) :
    Measurable (Function.uncurry (swKernel n α β γ)) := by
  unfold Function.uncurry swKernel
  fun_prop

theorem swKernel_pos_ae {n : ℕ} (e : BareExponents n) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
      0 < swKernel n e.α e.β e.γ z.1 z.2 := by
  have : Nonempty (Fin n) := ⟨⟨0, e.nat_dim_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      0 < swKernel n e.α e.β e.γ z.1 z.2} :=
    measurableSet_lt measurable_const (measurable_swKernel n e.α e.β e.γ)
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ (Fin n))] with x hx
  filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)), volume.ae_ne x] with y hy hyx
  unfold swKernel
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hyx.symm) _))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _)

private lemma critical_dim {n : ℕ} (e : BareExponents n) :
    HlsLean.Riesz.Critical (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      e.α e.β e.γ e.p e.q := by
  rw [finrank_euclideanSpace_fin]
  exact e.toGlobal.admissible

/-- Product integrability of `f(x) * g(y) * swKernel(x, y)` for real `L^p × L^q` functions,
directly from `HlsLean.SteinWeiss.integrable_product`. -/
theorem swProd_real_integrable_of_memLp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) := by
  have hi := HlsLean.SteinWeiss.integrable_product (μ := volume) (critical_dim e) hf hg
  refine hi.congr (ae_of_all _ fun z => ?_)
  dsimp only [swKernel]
  rw [finrank_euclideanSpace_fin, show -(n : ℝ) + e.α = e.α - (n : ℝ) by ring]
  ring

/-- Product integrability of `‖f(x)‖ * ‖g(y)‖ * swKernel(x, y)` for complex `L^p × L^q`
functions. -/
theorem swProd_norm_integrable_of_memLp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) :=
  swProd_real_integrable_of_memLp e hf.norm hg.norm

/-- Product integrability of the complex Stein–Weiss integrand `f(x) * K(x, y) * g(y)` for
arbitrary `f ∈ L^p(ℝⁿ, ℂ)` and `g ∈ L^q(ℝⁿ, ℂ)`. -/
theorem swProd_complex_integrable_of_memLp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) (volume.prod volume) := by
  have hnorm := swProd_norm_integrable_of_memLp e hf hg
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) (volume.prod volume) :=
    (hf.1.comp_fst.mul
      (measurable_ofReal_comp (measurable_swKernel n e.α e.β e.γ)).aestronglyMeasurable).mul
      hg.1.comp_snd
  refine hnorm.mono' hmeas (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (swKernel_nonneg ..)]
  ring_nf
  exact le_rfl

/-- Iterated Bochner integral `swFunctional` equals the product integral when jointly integrable. -/
theorem swFunctional_eq_integral_prod {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume)) :
    swFunctional n e.α e.β e.γ F G =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 ∂volume.prod volume :=
  (integral_prod _ hint).symm

/-- Real inputs embedded into `ℂ` recover the real `swFunctional`. -/
theorem swFunctionalComplex_ofReal {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume)) :
    swFunctionalComplex e (fun x => (f x : ℂ)) (fun y => (g y : ℂ)) =
      (swFunctional n e.α e.β e.γ f g : ℂ) := by
  unfold swFunctionalComplex
  rw [swFunctional_eq_integral_prod e hint]
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (f z.1 : ℂ) * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * (g z.2 : ℂ)) =
      (fun z => ((f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2 : ℝ) : ℂ)) := by
    funext z
    push_cast
    ring
  rw [heq]
  have hc := Complex.ofRealCLM.integral_comp_comm hint
  simpa only [Complex.ofRealCLM_apply] using hc

theorem norm_swFunctionalComplex_ofReal {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume)) :
    ‖swFunctionalComplex e (fun x => (f x : ℂ)) (fun y => (g y : ℂ))‖ =
      |swFunctional n e.α e.β e.γ f g| := by
  rw [swFunctionalComplex_ofReal e hint, Complex.norm_real, Real.norm_eq_abs]

/-- **Exact Triangle Inequality for the Complex Stein–Weiss Functional:**
`‖∬ f(x) K(x, y) g(y) dx dy‖ ≤ ∬ ‖f(x)‖ K(x, y) ‖g(y)‖ dx dy`. -/
theorem norm_swFunctionalComplex_le {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) (volume.prod volume)) :
    ‖swFunctionalComplex e f g‖ ≤
      swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) := by
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2‖) =
      (fun z => ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) := by
    funext z
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (swKernel_nonneg ..)]
    ring
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) := by
    simpa only [hnorm_eq] using hint.norm
  rw [swFunctional_eq_integral_prod e hnorm_int, ← hnorm_eq]
  exact norm_integral_le_integral_norm _

/-- Triangle inequality directly from `MemLp` membership (no separate integrability hypothesis). -/
theorem norm_swFunctionalComplex_le_of_memLp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    ‖swFunctionalComplex e f g‖ ≤
      swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) :=
  norm_swFunctionalComplex_le e (swProd_complex_integrable_of_memLp e hf hg)

/-- Real triangle inequality directly from `MemLp`. -/
theorem abs_swFunctional_le_of_memLp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    |swFunctional n e.α e.β e.γ f g| ≤
      swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) := by
  have hint := swProd_real_integrable_of_memLp e hf hg
  rw [← norm_swFunctionalComplex_ofReal e hint]
  have h := norm_swFunctionalComplex_le_of_memLp e (memLp_ofReal_comp hf) (memLp_ofReal_comp hg)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-! ### Exact Identification of `sharpSWConstant` and `IsBareExtremal` with `HLSBound` -/

/-- For nonnegative `L^p × L^q` functions, `swFunctionalENNReal` equals `ENNReal.ofReal` of
`swFunctional` (ruling out any Bochner junk value). -/
theorem swFunctionalENNReal_eq_ofReal_swFunctional {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume)
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hg_nn : ∀ᵐ y, 0 ≤ g y) :
    swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
      ENNReal.ofReal (swFunctional n e.α e.β e.γ f g) := by
  have : Nonempty (Fin n) := ⟨⟨0, e.nat_dim_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hint := swProd_real_integrable_of_memLp e hf hg
  have hnn : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
      0 ≤ f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2 := by
    have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hf_nn
    have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hg_nn
    filter_upwards [h1, h2] with z hzx hzy
    exact mul_nonneg (mul_nonneg hzx hzy) (swKernel_nonneg ..)
  rw [swFunctional_eq_integral_prod e hint, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hker_m : Measurable (Function.uncurry (swKernelENNReal n e.α e.β e.γ)) := by
    unfold Function.uncurry swKernelENNReal; fun_prop
  have hmeas_prod : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
          swKernelENNReal n e.α e.β e.γ z.1 z.2) (volume.prod volume) :=
    ((hf.1.aemeasurable.comp_fst.ennreal_ofReal).mul
      (hg.1.aemeasurable.comp_snd.ennreal_ofReal)).mul hker_m.aemeasurable
  have hlprod : swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
      ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
          swKernelENNReal n e.α e.β e.γ z.1 z.2 ∂volume.prod volume :=
    (lintegral_prod _ hmeas_prod).symm
  rw [hlprod]
  refine lintegral_congr_ae ?_
  have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hf_nn
  have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hg_nn
  have hx0 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))
  have hy0 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))
  have hxy : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
      z.1 ≠ z.2 := by
    have hms : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 ≠ z.2} :=
      (isClosed_diagonal.isOpen_compl).measurableSet
    rw [Measure.ae_prod_iff_ae_ae hms]
    exact ae_of_all _ fun x => (volume.ae_ne x).mono fun _ h => h.symm
  filter_upwards [h1, h2, hx0, hy0, hxy] with z hzx hzy hx hy hneq
  rw [ENNReal.ofReal_mul (mul_nonneg hzx hzy), ENNReal.ofReal_mul hzx]
  congr 1
  unfold swKernel swKernelENNReal
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx),
      ← ENNReal.ofReal_rpow_of_pos (norm_sub_pos_iff.mpr hneq),
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hy),
      ofReal_norm, ofReal_norm, ofReal_norm]

/-- Exact equality `sharpSWConstant e = e.toGlobal.sharp` for all admissible `e : BareExponents n`. -/
theorem sharpSWConstant_eq_global_sharp {n : ℕ} (e : BareExponents n) :
    sharpSWConstant e = e.toGlobal.sharp := by
  refine le_antisymm ?_ ?_
  · unfold sharpSWConstant
    refine iSup_le fun f => iSup_le fun g => iSup_le fun hfm => iSup_le fun hgm =>
      iSup_le fun hf_nn => iSup_le fun hg_nn => iSup_le fun hfn => iSup_le fun hgn => ?_
    have hunit : e.toGlobal.unitPair (f, g) :=
      (unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm.aemeasurable, hgm.aemeasurable, hfn, hgn⟩
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hunit.1 hunit.2.1
      (ae_of_all _ hf_nn) (ae_of_all _ hg_nn), swFunctional_eq_global_pairing]
    have hnn : 0 ≤ e.toGlobal.pairing (f, g) := by
      rw [← swFunctional_eq_global_pairing]
      refine integral_nonneg fun x => integral_nonneg fun y =>
        mul_nonneg (mul_nonneg (hf_nn x) (hg_nn y)) (swKernel_nonneg ..)
    rw [← Real.enorm_of_nonneg hnn]
    exact e.toGlobal.unit_le_sharp hunit
  · refine iSup₂_le fun z hz => ?_
    have hle : |e.toGlobal.pairing z| ≤ swFunctional n e.α e.β e.γ (fun x => |z.1 x|) (fun y => |z.2 y|) := by
      rw [← swFunctional_eq_global_pairing]
      exact abs_swFunctional_le_of_memLp e hz.1 hz.2.1
    have hnn : 0 ≤ swFunctional n e.α e.β e.γ (fun x => |z.1 x|) (fun y => |z.2 y|) :=
      (abs_nonneg _).trans hle
    have hunit_abs : e.toGlobal.unitPair (fun x => |z.1 x|, fun y => |z.2 y|) := by
      refine ⟨hz.1.norm, hz.2.1.norm, ?_, ?_⟩
      · simpa only [abs_abs] using hz.2.2.1
      · simpa only [abs_abs] using hz.2.2.2
    obtain ⟨hfm, hgm, hfn, hgn⟩ := (unitPair_iff_eLpNorm_eq_one e _ _).mp hunit_abs
    calc
      ‖e.toGlobal.pairing z‖ₑ
        = ENNReal.ofReal |e.toGlobal.pairing z| := by
            rw [Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (swFunctional n e.α e.β e.γ (fun x => |z.1 x|) (fun y => |z.2 y|)) :=
            ENNReal.ofReal_le_ofReal hle
      _ = swFunctionalENNReal n e.α e.β e.γ
            (fun x => ENNReal.ofReal |z.1 x|) (fun y => ENNReal.ofReal |z.2 y|) :=
            (swFunctionalENNReal_eq_ofReal_swFunctional e hunit_abs.1 hunit_abs.2.1
              (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)).symm
      _ ≤ sharpSWConstant e :=
            swFunctionalENNReal_le_sharpSWConstant_of_ae e hfm hgm
              (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hfn hgn

theorem sharpSWConstant_pos {n : ℕ} (e : BareExponents n) : 0 < sharpSWConstant e := by
  rw [sharpSWConstant_eq_global_sharp]; exact e.toGlobal.sharp_pos

theorem sharpSWConstant_lt_top {n : ℕ} (e : BareExponents n) : sharpSWConstant e < ⊤ := by
  rw [sharpSWConstant_eq_global_sharp]; exact e.toGlobal.sharp_lt_top

theorem sharpSWConstant_toReal_pos {n : ℕ} (e : BareExponents n) :
    0 < (sharpSWConstant e).toReal :=
  ENNReal.toReal_pos (sharpSWConstant_pos e).ne' (sharpSWConstant_lt_top e).ne

/-- Exact unconditional equivalence `IsBareExtremal e f g ↔ e.toGlobal.extremal (f, g)`. -/
theorem isBareExtremal_iff_global_extremal {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBareExtremal e f g ↔ e.toGlobal.extremal (f, g) := by
  refine isBareExtremal_iff_global_extremal_of_bridge e ?_ ?_ ?_ ?_ f g
  · intro u v huv hun hvn
    rw [← swFunctional_eq_global_pairing]
    exact swFunctionalENNReal_eq_ofReal_swFunctional e huv.1 huv.2.1 hun hvn
  · intro u v huv hun hvn
    rw [← swFunctional_eq_global_pairing,
      swFunctional_eq_integral_prod e (swProd_real_integrable_of_memLp e huv.1 huv.2.1)]
    refine integral_nonneg_of_ae ?_
    have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hun
    have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hvn
    filter_upwards [h1, h2] with z hzx hzy
    exact mul_nonneg (mul_nonneg hzx hzy) (swKernel_nonneg ..)
  · intro z hz
    rw [sharpSWConstant_eq_global_sharp, ← Real.enorm_eq_ofReal_abs]
    exact e.toGlobal.unit_le_sharp hz
  · intro C hC
    rw [sharpSWConstant_eq_global_sharp]
    refine iSup₂_le fun z hz => ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact hC z hz

/-- Sharp bound on the complex Stein–Weiss functional for unit-norm `f ∈ L^p(ℂ), g ∈ L^q(ℂ)`. -/
theorem norm_swFunctionalComplex_le_sharp_of_unit {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume)
    (hfn : eLpNorm f (ENNReal.ofReal e.p) volume = 1)
    (hgn : eLpNorm g (ENNReal.ofReal e.q) volume = 1) :
    ‖swFunctionalComplex e f g‖ ≤ (sharpSWConstant e).toReal := by
  have h1 := norm_swFunctionalComplex_le_of_memLp e hf hg
  have hfn' : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal e.p) volume = 1 := by
    simpa [eLpNorm_norm] using hfn
  have hgn' : eLpNorm (fun y => ‖g y‖) (ENNReal.ofReal e.q) volume = 1 := by
    simpa [eLpNorm_norm] using hgn
  have hle : swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal ‖f x‖) (fun y => ENNReal.ofReal ‖g y‖) ≤ sharpSWConstant e :=
    swFunctionalENNReal_le_sharpSWConstant_of_ae e hf.norm.1.aemeasurable hg.norm.1.aemeasurable
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hfn' hgn'
  rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf.norm hg.norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)] at hle
  have h2 := ENNReal.toReal_mono (sharpSWConstant_lt_top e).ne hle
  have hnn : 0 ≤ swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) :=
    (norm_nonneg _).trans h1
  rw [ENNReal.toReal_ofReal hnn] at h2
  exact h1.trans h2

/-! ## Section 2: Phase Rigidity (`ℂ`), Sign Rigidity (`ℝ`) & Uniqueness Transfer -/

/-- **Complex Phase Rigidity for Strictly Positive Kernel `swKernel > 0` a.e.:**
If `f, g : ℝⁿ → ℂ` have integrable Stein–Weiss product and achieve equality in the triangle
inequality `‖ℐ_ℂ(f, g)‖ = ℐ(|f|, |g|) > 0`, then there exist constant unit phases `u, v ∈ 𝕊¹`
such that `f(x) = u * ‖f(x)‖` a.e. and `g(y) = v * ‖g(y)‖` a.e.
(In particular, this holds without assuming `‖f‖, ‖g‖ > 0` a.e.) -/
theorem complex_phase_rigidity {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) (volume.prod volume))
    (heq : ‖swFunctionalComplex e f g‖ =
      swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖))
    (hpos : 0 < swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖)) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ᵐ x, f x = u * (‖f x‖ : ℂ)) ∧ (∀ᵐ y, g y = v * (‖g y‖ : ℂ)) := by
  set I : ℂ := swFunctionalComplex e f g
  have hI_pos : 0 < ‖I‖ := heq ▸ hpos
  have hI_ne : I ≠ 0 := norm_pos_iff.mp hI_pos
  set ζ : ℂ := unitPhase I
  have hζ_norm : ‖ζ‖ = 1 := unitPhase_norm I
  have hζI : star ζ * I = (‖I‖ : ℂ) := by
    have hmul : ζ * (‖I‖ : ℂ) = I := unitPhase_mul_norm I
    have hss : star ζ * ζ = 1 := complex_star_mul_self hζ_norm
    calc
      star ζ * I = star ζ * (ζ * (‖I‖ : ℂ)) := by rw [hmul]
      _ = (star ζ * ζ) * (‖I‖ : ℂ) := by ring
      _ = (‖I‖ : ℂ) := by rw [hss, one_mul]
  -- Define nonnegative defect integrand H(x, y) = ‖f x‖ ‖g y‖ K - Re(star ζ * f x * K * g y)
  let H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 -
      (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2‖) =
      (fun z => ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) := by
    funext z
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (swKernel_nonneg ..)]
    ring
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) := by
    simpa only [hnorm_eq] using hint.norm
  have hre_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re) (volume.prod volume) :=
    Complex.reCLM.integrable_comp (hint.const_mul (star ζ))
  have hH_int : Integrable H (volume.prod volume) := hnorm_int.sub hre_int
  have hH_nn : ∀ z, 0 ≤ H z := fun z => by
    dsimp only [H]
    have hre_le : (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re ≤
        ‖star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)‖ :=
      Complex.re_le_norm _
    rw [norm_mul, norm_star, hζ_norm, one_mul, congrFun hnorm_eq z] at hre_le
    linarith
  have hH_zero : (∫ z, H z ∂volume.prod volume) = 0 := by
    dsimp only [H]
    rw [integral_sub hnorm_int hre_int,
      ← swFunctional_eq_integral_prod e (F := fun x => ‖f x‖) (G := fun y => ‖g y‖) hnorm_int]
    have hre_val : (∫ z, (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re
        ∂volume.prod volume) = ‖I‖ := by
      have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint.const_mul (star ζ))
      dsimp only [Complex.reCLM_apply] at h1
      rw [h1, integral_const_mul]
      change (star ζ * I).re = ‖I‖
      rw [hζI, Complex.ofReal_re]
    rw [hre_val, heq, sub_self]
  have hH_ae : H =ᵐ[volume.prod volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hH_nn hH_int).mp hH_zero
  -- Pointwise phase lock a.e. on ℝⁿ × ℝⁿ
  have hlock_prod : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
      star ζ * f z.1 * g z.2 = ((‖f z.1‖ * ‖g z.2‖ : ℝ) : ℂ) := by
    filter_upwards [hH_ae, swKernel_pos_ae e] with z hz hK
    dsimp only [H, Pi.zero_apply] at hz
    have hK_ne : swKernel n e.α e.β e.γ z.1 z.2 ≠ 0 := hK.ne'
    have hre_mul : (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re =
        swKernel n e.α e.β e.γ z.1 z.2 * (star ζ * f z.1 * g z.2).re := by
      have : star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) =
          (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * (star ζ * f z.1 * g z.2) := by ring
      rw [this, Complex.re_ofReal_mul]
    have hre_eq : (star ζ * f z.1 * g z.2).re = ‖star ζ * f z.1 * g z.2‖ := by
      rw [norm_mul, norm_mul, norm_star, hζ_norm, one_mul]
      nlinarith [hz, hre_mul, hK]
    have hcomplex := (complex_re_eq_norm_iff _).mp hre_eq
    simpa [norm_mul, norm_star, hζ_norm] using hcomplex
  -- Extract a.e. slice in y (swap) and a.e. slice in x
  have hlock_xy : ∀ᵐ x, ∀ᵐ y, star ζ * f x * g y = ((‖f x‖ * ‖g y‖ : ℝ) : ℂ) :=
    Measure.ae_ae_of_ae_prod hlock_prod
  have hlock_yx : ∀ᵐ y, ∀ᵐ x, star ζ * f x * g y = ((‖f x‖ * ‖g y‖ : ℝ) : ℂ) := by
    have hswap := Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hlock_prod)
  -- Pick y₀ with g y₀ ≠ 0 and ∀ᵐ x, lock holds at (x, y₀)
  have hg_exists : ∃ y₀, g y₀ ≠ 0 ∧ ∀ᵐ x, star ζ * f x * g y₀ = ((‖f x‖ * ‖g y₀‖ : ℝ) : ℂ) := by
    by_contra hnone
    have hg0 : g =ᵐ[volume] 0 := hlock_yx.mono fun y hy => by
      by_contra hne
      exact hnone ⟨y, hne, hy⟩
    have hI0 : swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) = 0 := by
      rw [swFunctional_eq_integral_prod e hnorm_int]
      have hz : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) =ᵐ[volume.prod volume] fun _ => (0 : ℝ) :=
        (ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hg0).mono fun z hz => by
          dsimp only [Pi.zero_apply] at hz ⊢; simp [hz]
      rw [integral_congr_ae hz, integral_zero]
    exact hpos.ne' hI0
  obtain ⟨y₀, hgy₀, hlock_y₀⟩ := hg_exists
  set v : ℂ := unitPhase (g y₀)
  set u : ℂ := ζ * star v
  have hv_norm : ‖v‖ = 1 := unitPhase_norm (g y₀)
  have hu_norm : ‖u‖ = 1 := by rw [norm_mul, norm_star, hζ_norm, hv_norm, mul_one]
  have hgy₀_eq : g y₀ = v * (‖g y₀‖ : ℂ) := (unitPhase_mul_norm (g y₀)).symm
  have hgy₀_n : (‖g y₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgy₀)
  have hvv : v * star v = 1 := complex_mul_star_self hv_norm
  have hζζ : ζ * star ζ = 1 := complex_mul_star_self hζ_norm
  have hf_ae : ∀ᵐ x, f x = u * (‖f x‖ : ℂ) := by
    filter_upwards [hlock_y₀] with x hx
    conv_lhs at hx => rw [hgy₀_eq]
    have h1 : star ζ * f x * v = (‖f x‖ : ℂ) := by
      apply mul_right_cancel₀ hgy₀_n
      calc
        star ζ * f x * v * (‖g y₀‖ : ℂ) = star ζ * f x * (v * (‖g y₀‖ : ℂ)) := by ring
        _ = ((‖f x‖ * ‖g y₀‖ : ℝ) : ℂ) := hx
        _ = (‖f x‖ : ℂ) * (‖g y₀‖ : ℂ) := by push_cast; rfl
    calc
      f x = (ζ * star ζ) * f x * (v * star v) := by rw [hζζ, hvv, one_mul, mul_one]
      _ = (ζ * star v) * (star ζ * f x * v) := by ring
      _ = u * (‖f x‖ : ℂ) := by rw [h1]
  -- Pick x₀ with f x₀ ≠ 0, f x₀ = u * ‖f x₀‖, and ∀ᵐ y, lock holds at (x₀, y)
  have hf_exists : ∃ x₀, f x₀ ≠ 0 ∧ f x₀ = u * (‖f x₀‖ : ℂ) ∧
      ∀ᵐ y, star ζ * f x₀ * g y = ((‖f x₀‖ * ‖g y‖ : ℝ) : ℂ) := by
    by_contra hnone
    have hf0 : f =ᵐ[volume] 0 := (hf_ae.and hlock_xy).mono fun x ⟨hfx, hxy⟩ => by
      by_contra hne
      exact hnone ⟨x, hne, hfx, hxy⟩
    have hI0 : swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) = 0 := by
      rw [swFunctional_eq_integral_prod e hnorm_int]
      have hz : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) =ᵐ[volume.prod volume] fun _ => (0 : ℝ) :=
        (ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hf0).mono fun z hz => by
          dsimp only [Pi.zero_apply] at hz ⊢; simp [hz]
      rw [integral_congr_ae hz, integral_zero]
    exact hpos.ne' hI0
  obtain ⟨x₀, hfx₀, hfx₀_eq, hlock_x₀⟩ := hf_exists
  have hfx₀_n : (‖f x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfx₀)
  have hzu : star ζ * u = star v := by
    dsimp only [u]
    calc
      star ζ * (ζ * star v) = (ζ * star ζ) * star v := by ring
      _ = star v := by rw [hζζ, one_mul]
  have hg_ae : ∀ᵐ y, g y = v * (‖g y‖ : ℂ) := by
    filter_upwards [hlock_x₀] with y hy
    conv_lhs at hy => rw [hfx₀_eq]
    have h1 : star v * g y = (‖g y‖ : ℂ) := by
      apply mul_left_cancel₀ hfx₀_n
      calc
        (‖f x₀‖ : ℂ) * (star v * g y) = (star ζ * u) * (‖f x₀‖ : ℂ) * g y := by
          rw [hzu]; ring
        _ = star ζ * (u * (‖f x₀‖ : ℂ)) * g y := by ring
        _ = ((‖f x₀‖ * ‖g y‖ : ℝ) : ℂ) := hy
        _ = (‖f x₀‖ : ℂ) * (‖g y‖ : ℂ) := by push_cast; rfl
    calc
      g y = (v * star v) * g y := by rw [hvv, one_mul]
      _ = v * (star v * g y) := by ring
      _ = v * (‖g y‖ : ℂ) := by rw [h1]
  exact ⟨u, v, hu_norm, hv_norm, hf_ae, hg_ae⟩

/-- **Real Sign Rigidity Corollary:**
If real functions `f, g : ℝⁿ → ℝ` have integrable Stein–Weiss product and satisfy
`|ℐ(f, g)| = ℐ(|f|, |g|) > 0`, then there exist constant signs `s₁, s₂ ∈ {-1, 1}` such that
`f(x) = s₁ * |f(x)|` a.e. and `g(y) = s₂ * |g(y)|` a.e. -/
theorem real_sign_rigidity {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume))
    (heq : |swFunctional n e.α e.β e.γ f g| =
      swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|))
    (hpos : 0 < swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|)) :
    ∃ s₁ s₂ : ℝ, s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
      (∀ᵐ x, f x = s₁ * |f x|) ∧ (∀ᵐ y, g y = s₂ * |g y|) := by
  have hintC : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (f z.1 : ℂ) * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * (g z.2 : ℂ)) (volume.prod volume) := by
    have heq' : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (f z.1 : ℂ) * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * (g z.2 : ℂ)) =
        (fun z => ((f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2 : ℝ) : ℂ)) := by
      funext z; push_cast; ring
    rw [heq']
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp hint
  have heqC : ‖swFunctionalComplex e (fun x => (f x : ℂ)) (fun y => (g y : ℂ))‖ =
      swFunctional n e.α e.β e.γ (fun x => ‖(f x : ℂ)‖) (fun y => ‖(g y : ℂ)‖) := by
    rw [norm_swFunctionalComplex_ofReal e hint]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using heq
  have hposC : 0 < swFunctional n e.α e.β e.γ (fun x => ‖(f x : ℂ)‖) (fun y => ‖(g y : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hpos
  obtain ⟨u, v, hu_norm, hv_norm, hf_ae, hg_ae⟩ :=
    complex_phase_rigidity e (f := fun x => (f x : ℂ)) (g := fun y => (g y : ℂ)) hintC heqC hposC
  -- Show u and v are real because f and g are not a.e. zero
  have extract_sign : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℂ},
      ‖w‖ = 1 → (∀ᵐ x, (h x : ℂ) = w * (‖(h x : ℂ)‖ : ℂ)) →
      (∃ x₀, h x₀ ≠ 0 ∧ (h x₀ : ℂ) = w * (‖(h x₀ : ℂ)‖ : ℂ)) →
      ∃ s : ℝ, s ∈ ({-1, 1} : Set ℝ) ∧ ∀ᵐ x, h x = s * |h x| := by
    intro h w hw h_ae ⟨x₀, hx₀, hx₀_eq⟩
    have him0 : w.im = 0 := by
      have him := congrArg Complex.im hx₀_eq
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add,
        Complex.norm_real, Real.norm_eq_abs] at him
      exact (mul_eq_zero.mp him.symm).resolve_right (abs_ne_zero.mpr hx₀)
    have hre_mem : w.re ∈ ({-1, 1} : Set ℝ) := by
      have hsq := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, him0, hw] at hsq
      rcases sq_eq_one_iff.mp (show w.re ^ 2 = 1 by nlinarith only [hsq]) with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    refine ⟨w.re, hre_mem, ?_⟩
    filter_upwards [h_ae] with x hx
    have hre := congrArg Complex.re hx
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs] at hre
    exact hre
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      |f z.1| * |g z.2| * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) := by
    refine hint.norm.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (swKernel_nonneg ..)]
  have hf_ex : ∃ x₀, f x₀ ≠ 0 ∧ (f x₀ : ℂ) = u * (‖(f x₀ : ℂ)‖ : ℂ) := by
    by_contra hnone
    have hf0 : f =ᵐ[volume] 0 := hf_ae.mono fun x hx => by
      by_contra hne; exact hnone ⟨x, hne, hx⟩
    have h0 : swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) = 0 := by
      rw [swFunctional_eq_integral_prod e hnorm_int]
      have hz : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          |f z.1| * |g z.2| * swKernel n e.α e.β e.γ z.1 z.2) =ᵐ[volume.prod volume] fun _ => (0 : ℝ) :=
        (ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hf0).mono fun z hz => by
          dsimp only [Pi.zero_apply] at hz ⊢
          rw [hz, abs_zero, zero_mul, zero_mul]
      rw [integral_congr_ae hz, integral_zero]
    exact hpos.ne' h0
  have hg_ex : ∃ y₀, g y₀ ≠ 0 ∧ (g y₀ : ℂ) = v * (‖(g y₀ : ℂ)‖ : ℂ) := by
    by_contra hnone
    have hg0 : g =ᵐ[volume] 0 := hg_ae.mono fun y hy => by
      by_contra hne; exact hnone ⟨y, hne, hy⟩
    have h0 : swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) = 0 := by
      rw [swFunctional_eq_integral_prod e hnorm_int]
      have hz : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          |f z.1| * |g z.2| * swKernel n e.α e.β e.γ z.1 z.2) =ᵐ[volume.prod volume] fun _ => (0 : ℝ) :=
        (ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hg0).mono fun z hz => by
          dsimp only [Pi.zero_apply] at hz ⊢
          rw [hz, abs_zero, mul_zero, zero_mul]
      rw [integral_congr_ae hz, integral_zero]
    exact hpos.ne' h0
  obtain ⟨s₁, hs₁, hf_s⟩ := extract_sign hu_norm hf_ae hf_ex
  obtain ⟨s₂, hs₂, hg_s⟩ := extract_sign hv_norm hg_ae hg_ex
  exact ⟨s₁, s₂, hs₁, hs₂, hf_s, hg_s⟩

/-- Arbitrary complex unit-norm extremizer of the critical Stein–Weiss inequality on `ℝⁿ`. -/
def IsComplexBareExtremal {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
  ‖swFunctionalComplex e f g‖ₑ = sharpSWConstant e

/-- Arbitrary (possibly sign-changing) real unit-norm extremizer of the critical Stein–Weiss
inequality on `ℝⁿ`. -/
def IsSignedRealBareExtremal {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
  ‖swFunctional n e.α e.β e.γ f g‖ₑ = sharpSWConstant e

/-- Full complex geometric symmetry orbit (common dilation `lam > 0`, common translation `x₀`
forced to `0` when `β + γ > 0`, and two independent constant unit phases `u, v ∈ 𝕊¹`). -/
def SameComplexSymmetryOrbit {n : ℕ} (e : BareExponents n)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ (u v : ℂ) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, f₂ x = u * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * f₁ (lam • (x - x₀))) ∧
    (∀ᵐ x, g₂ x = v * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * g₁ (lam • (x - x₀)))

/-- Full signed real geometric symmetry orbit (common dilation `lam > 0`, common translation `x₀`
forced to `0` when `β + γ > 0`, and two independent constant signs `s₁, s₂ ∈ {-1, 1}`). -/
def SameSignedRealSymmetryOrbit {n : ℕ} (e : BareExponents n)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (s₁ s₂ lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
    s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
    0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, f₂ x = s₁ * lam ^ ((n : ℝ) / e.p) * f₁ (lam • (x - x₀))) ∧
    (∀ᵐ x, g₂ x = s₂ * lam ^ ((n : ℝ) / e.q) * g₁ (lam • (x - x₀)))

/-- **Extremizer Phase Rigidity (`ℂ`):**
Every complex extremizer `(f, g)` has nonnegative bare extremizer moduli `(‖f‖, ‖g‖)` and
agrees a.e. with `(u * ‖f‖, v * ‖g‖)` for constant unit phases `u, v ∈ 𝕊¹`. -/
theorem complex_extremal_phase_rigidity {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (h : IsComplexBareExtremal e f g) :
    IsBareExtremal e (fun x => ‖f x‖) (fun y => ‖g y‖) ∧
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ᵐ x, f x = u * (‖f x‖ : ℂ)) ∧ (∀ᵐ y, g y = v * (‖g y‖ : ℂ)) := by
  rcases h with ⟨hfm, hgm, hfn, hgn, hatt⟩
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hfm.aestronglyMeasurable, hfn.trans_lt ENNReal.one_lt_top⟩
  have hg_mem : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hgm.aestronglyMeasurable, hgn.trans_lt ENNReal.one_lt_top⟩
  have hfn' : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal e.p) volume = 1 := by
    simpa [eLpNorm_norm] using hfn
  have hgn' : eLpNorm (fun y => ‖g y‖) (ENNReal.ofReal e.q) volume = 1 := by
    simpa [eLpNorm_norm] using hgn
  have hint := swProd_complex_integrable_of_memLp e hf_mem hg_mem
  have htri := norm_swFunctionalComplex_le e hint
  have hreal_att : ‖swFunctionalComplex e f g‖ = (sharpSWConstant e).toReal := by
    have := congrArg ENNReal.toReal hatt
    rwa [toReal_enorm_eq] at this
  have hmod_le : swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) ≤
      (sharpSWConstant e).toReal := by
    have hle := swFunctionalENNReal_le_sharpSWConstant_of_ae e
      hf_mem.norm.1.aemeasurable hg_mem.norm.1.aemeasurable
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hfn' hgn'
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf_mem.norm hg_mem.norm
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)] at hle
    have h2 := ENNReal.toReal_mono (sharpSWConstant_lt_top e).ne hle
    rwa [ENNReal.toReal_ofReal ((norm_nonneg _).trans htri)] at h2
  have hmod_eq : swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) =
      (sharpSWConstant e).toReal := le_antisymm hmod_le (hreal_att ▸ htri)
  have hpos : 0 < swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) :=
    hmod_eq ▸ sharpSWConstant_toReal_pos e
  have hext_mod : IsBareExtremal e (fun x => ‖f x‖) (fun y => ‖g y‖) := by
    refine ⟨hf_mem.norm.1.aemeasurable, hg_mem.norm.1.aemeasurable,
      ae_of_all _ fun _ => norm_nonneg _, ae_of_all _ fun _ => norm_nonneg _, hfn', hgn', ?_⟩
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf_mem.norm hg_mem.norm
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _),
      hmod_eq, ENNReal.ofReal_toReal (sharpSWConstant_lt_top e).ne]
  exact ⟨hext_mod, complex_phase_rigidity e hint (hreal_att.trans hmod_eq.symm) hpos⟩

/-- **Extremizer Sign Rigidity (`ℝ`):**
Every signed real extremizer `(f, g)` has nonnegative bare extremizer moduli `(|f|, |g|)` and
agrees a.e. with `(s₁ * |f|, s₂ * |g|)` for constant signs `s₁, s₂ ∈ {-1, 1}`. -/
theorem real_extremal_sign_rigidity {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSignedRealBareExtremal e f g) :
    IsBareExtremal e (fun x => |f x|) (fun y => |g y|) ∧
    ∃ s₁ s₂ : ℝ, s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
      (∀ᵐ x, f x = s₁ * |f x|) ∧ (∀ᵐ y, g y = s₂ * |g y|) := by
  rcases h with ⟨hfm, hgm, hfn, hgn, hatt⟩
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hfm.aestronglyMeasurable, hfn.trans_lt ENNReal.one_lt_top⟩
  have hg_mem : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hgm.aestronglyMeasurable, hgn.trans_lt ENNReal.one_lt_top⟩
  have hfn' : eLpNorm (fun x => |f x|) (ENNReal.ofReal e.p) volume = 1 := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (μ := volume) (p := ENNReal.ofReal e.p)
      (f := f)).trans hfn
  have hgn' : eLpNorm (fun y => |g y|) (ENNReal.ofReal e.q) volume = 1 := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (μ := volume) (p := ENNReal.ofReal e.q)
      (f := g)).trans hgn
  have hf_abs : MemLp (fun x => |f x|) (ENNReal.ofReal e.p) volume := by
    simpa only [Real.norm_eq_abs] using hf_mem.norm
  have hg_abs : MemLp (fun y => |g y|) (ENNReal.ofReal e.q) volume := by
    simpa only [Real.norm_eq_abs] using hg_mem.norm
  have hint := swProd_real_integrable_of_memLp e hf_mem hg_mem
  have htri := abs_swFunctional_le_of_memLp e hf_mem hg_mem
  have hreal_att : |swFunctional n e.α e.β e.γ f g| = (sharpSWConstant e).toReal := by
    have := congrArg ENNReal.toReal hatt
    rwa [toReal_enorm_eq, Real.norm_eq_abs] at this
  have hmod_le : swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) ≤
      (sharpSWConstant e).toReal := by
    have hle := swFunctionalENNReal_le_sharpSWConstant_of_ae e
      hf_abs.1.aemeasurable hg_abs.1.aemeasurable
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hfn' hgn'
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf_abs hg_abs
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)] at hle
    have h2 := ENNReal.toReal_mono (sharpSWConstant_lt_top e).ne hle
    rwa [ENNReal.toReal_ofReal ((abs_nonneg _).trans htri)] at h2
  have hmod_eq : swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) =
      (sharpSWConstant e).toReal := le_antisymm hmod_le (hreal_att ▸ htri)
  have hpos : 0 < swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) :=
    hmod_eq ▸ sharpSWConstant_toReal_pos e
  have hext_mod : IsBareExtremal e (fun x => |f x|) (fun y => |g y|) := by
    refine ⟨hf_abs.1.aemeasurable, hg_abs.1.aemeasurable,
      ae_of_all _ fun _ => abs_nonneg _, ae_of_all _ fun _ => abs_nonneg _, hfn', hgn', ?_⟩
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf_abs hg_abs
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _),
      hmod_eq, ENNReal.ofReal_toReal (sharpSWConstant_lt_top e).ne]
  exact ⟨hext_mod, real_sign_rigidity e hint (hreal_att.trans hmod_eq.symm) hpos⟩

private lemma ae_comp_affine {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ᵐ x, P x) : ∀ᵐ x, P (lam • (x - x₀)) :=
  (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hlam.ne').ae hP)

/-- Instant uniqueness transfer from nonnegative extremizers to arbitrary complex extremizers. -/
theorem complex_uniqueness_of_nonneg_uniqueness {n : ℕ} (e : BareExponents n)
    (huniq : ∀ F₁ G₁ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₁ G₁ → IsBareExtremal e F₂ G₂ → SameNormalizedOrbit e F₁ G₁ F₂ G₂)
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : IsComplexBareExtremal e f₁ g₁) (h₂ : IsComplexBareExtremal e f₂ g₂) :
    SameComplexSymmetryOrbit e f₁ g₁ f₂ g₂ := by
  obtain ⟨hext₁, u₁, v₁, hu₁, hv₁, hf₁, hg₁⟩ := complex_extremal_phase_rigidity e h₁
  obtain ⟨hext₂, u₂, v₂, hu₂, hv₂, hf₂, hg₂⟩ := complex_extremal_phase_rigidity e h₂
  obtain ⟨lam, x₀, hlam, hx₀, hF, hG⟩ := huniq _ _ _ _ hext₁ hext₂
  have hu₁_inv : star u₁ * u₁ = 1 := complex_star_mul_self hu₁
  have hv₁_inv : star v₁ * v₁ = 1 := complex_star_mul_self hv₁
  refine ⟨u₂ * star u₁, v₂ * star v₁, lam, x₀,
    by rw [norm_mul, norm_star, hu₂, hu₁, mul_one],
    by rw [norm_mul, norm_star, hv₂, hv₁, mul_one], hlam, hx₀, ?_, ?_⟩
  · filter_upwards [hf₂, hF, ae_comp_affine hlam x₀ hf₁] with x hx₂ hFx hx₁
    rw [hx₂, hFx, Complex.ofReal_mul]
    calc
      u₂ * (((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * (‖f₁ (lam • (x - x₀))‖ : ℂ))
        = u₂ * (star u₁ * u₁) * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * (‖f₁ (lam • (x - x₀))‖ : ℂ) := by
            rw [hu₁_inv, mul_one]; ring
      _ = u₂ * star u₁ * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * (u₁ * (‖f₁ (lam • (x - x₀))‖ : ℂ)) := by
            ring
      _ = u₂ * star u₁ * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * f₁ (lam • (x - x₀)) := by
            rw [← hx₁]
  · filter_upwards [hg₂, hG, ae_comp_affine hlam x₀ hg₁] with x hx₂ hGx hx₁
    rw [hx₂, hGx, Complex.ofReal_mul]
    calc
      v₂ * (((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * (‖g₁ (lam • (x - x₀))‖ : ℂ))
        = v₂ * (star v₁ * v₁) * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * (‖g₁ (lam • (x - x₀))‖ : ℂ) := by
            rw [hv₁_inv, mul_one]; ring
      _ = v₂ * star v₁ * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * (v₁ * (‖g₁ (lam • (x - x₀))‖ : ℂ)) := by
            ring
      _ = v₂ * star v₁ * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * g₁ (lam • (x - x₀)) := by
            rw [← hx₁]

/-- Instant uniqueness transfer from nonnegative extremizers to arbitrary sign-changing real
extremizers. -/
theorem signed_real_uniqueness_of_nonneg_uniqueness {n : ℕ} (e : BareExponents n)
    (huniq : ∀ F₁ G₁ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₁ G₁ → IsBareExtremal e F₂ G₂ → SameNormalizedOrbit e F₁ G₁ F₂ G₂)
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsSignedRealBareExtremal e f₁ g₁) (h₂ : IsSignedRealBareExtremal e f₂ g₂) :
    SameSignedRealSymmetryOrbit e f₁ g₁ f₂ g₂ := by
  obtain ⟨hext₁, s₁, t₁, hs₁, ht₁, hf₁, hg₁⟩ := real_extremal_sign_rigidity e h₁
  obtain ⟨hext₂, s₂, t₂, hs₂, ht₂, hf₂, hg₂⟩ := real_extremal_sign_rigidity e h₂
  obtain ⟨lam, x₀, hlam, hx₀, hF, hG⟩ := huniq _ _ _ _ hext₁ hext₂
  have mul_mem : ∀ {a b : ℝ}, a ∈ ({-1, 1} : Set ℝ) → b ∈ ({-1, 1} : Set ℝ) →
      a * b ∈ ({-1, 1} : Set ℝ) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have sq_one : ∀ {a : ℝ}, a ∈ ({-1, 1} : Set ℝ) → a * a = 1 := by
    rintro a (rfl | rfl) <;> norm_num
  refine ⟨s₂ * s₁, t₂ * t₁, lam, x₀, mul_mem hs₂ hs₁, mul_mem ht₂ ht₁, hlam, hx₀, ?_, ?_⟩
  · filter_upwards [hf₂, hF, ae_comp_affine hlam x₀ hf₁] with x hx₂ hFx hx₁
    rw [hx₂, hFx]
    have hsq := sq_one hs₁
    calc
      s₂ * (lam ^ ((n : ℝ) / e.p) * |f₁ (lam • (x - x₀))|)
        = s₂ * (s₁ * s₁) * lam ^ ((n : ℝ) / e.p) * |f₁ (lam • (x - x₀))| := by
            rw [hsq, mul_one]; ring
      _ = s₂ * s₁ * lam ^ ((n : ℝ) / e.p) * (s₁ * |f₁ (lam • (x - x₀))|) := by ring
      _ = s₂ * s₁ * lam ^ ((n : ℝ) / e.p) * f₁ (lam • (x - x₀)) := by rw [← hx₁]
  · filter_upwards [hg₂, hG, ae_comp_affine hlam x₀ hg₁] with x hx₂ hGx hx₁
    rw [hx₂, hGx]
    have hsq := sq_one ht₁
    calc
      t₂ * (lam ^ ((n : ℝ) / e.q) * |g₁ (lam • (x - x₀))|)
        = t₂ * (t₁ * t₁) * lam ^ ((n : ℝ) / e.q) * |g₁ (lam • (x - x₀))| := by
            rw [hsq, mul_one]; ring
      _ = t₂ * t₁ * lam ^ ((n : ℝ) / e.q) * (t₁ * |g₁ (lam • (x - x₀))|) := by ring
      _ = t₂ * t₁ * lam ^ ((n : ℝ) / e.q) * g₁ (lam • (x - x₀)) := by rw [← hx₁]

/-! ## Section 3: Unconditional Coupling Contraction (`c₀ < 1`) & Orbit Invariance -/

/-- Every bare extremizer `(F, G)` is strictly positive a.e. and satisfies both Euler–Lagrange
equations with constant `C_♯ = (sharpSWConstant e).toReal`. -/
theorem bareExtremal_euler_equations {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsBareExtremal e F G) :
    (∀ᵐ x, 0 < F x ∧ 0 < G x) ∧
    (∀ᵐ x, e.toGlobal.potential e.β e.γ G x = (sharpSWConstant e).toReal * F x ^ (e.p - 1)) ∧
    (∀ᵐ y, e.toGlobal.potential e.γ e.β F y = (sharpSWConstant e).toReal * G y ^ (e.q - 1)) := by
  have hext : e.toGlobal.extremal (F, G) := (isBareExtremal_iff_global_extremal e F G).mp h
  have hC_pos : 0 < (sharpSWConstant e).toReal := sharpSWConstant_toReal_pos e
  have hpair_eq : e.toGlobal.pairing (F, G) = (sharpSWConstant e).toReal := by
    have hnn : 0 ≤ e.toGlobal.pairing (F, G) := by
      rw [← swFunctional_eq_global_pairing,
        swFunctional_eq_integral_prod e (swProd_real_integrable_of_memLp e hext.1.1 hext.1.2.1)]
      refine integral_nonneg_of_ae ?_
      have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hext.2.1.mono fun _ h => h.1)
      have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hext.2.1.mono fun _ h => h.2)
      filter_upwards [h1, h2] with z hzx hzy
      exact mul_nonneg (mul_nonneg hzx hzy) (swKernel_nonneg ..)
    have h1 := h.2.2.2.2.2.2
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hext.1.1 hext.1.2.1
      (hext.2.1.mono fun _ h => h.1) (hext.2.1.mono fun _ h => h.2),
      swFunctional_eq_global_pairing] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal hnn] at h2
  -- First Euler–Lagrange equation via MorseCompactness.euler_lagrange_of_extremal
  obtain ⟨_, _, hsw⟩ := e.toGlobal.steinWeiss
  obtain ⟨_, _, hsw_swap⟩ := e.toGlobal.steinWeiss_swap
  have hSG_mem : MemLp (e.toGlobal.potential e.β e.γ G)
      (ENNReal.ofReal (e.p / (e.p - 1))) volume := by
    simpa only [← e.p_conj_eq, BareExponents.toGlobal_P, BareExponents.toGlobal_β,
      BareExponents.toGlobal_γ] using (hsw hext.1.2.1).2.1
  have hSF_mem : MemLp (e.toGlobal.potential e.γ e.β F)
      (ENNReal.ofReal (e.q / (e.q - 1))) volume := by
    simpa only [← e.q_conj_eq, BareExponents.toGlobal_Q, BareExponents.toGlobal_β,
      BareExponents.toGlobal_γ] using (hsw_swap hext.1.1).2.1
  have hsupp : ∀ {p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}, 0 < p →
      (∫ x, |u x| ^ p) = 1 → 0 < volume (Function.support u) := by
    intro p u hp h1
    rw [pos_iff_ne_zero]
    intro hz
    have hu0 : u =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa [Function.support] using hz
    have hi0 : (∫ x, |u x| ^ p) = 0 := by
      have hae : (fun x => |u x| ^ p) =ᵐ[volume] fun _ => (0 : ℝ) :=
        hu0.mono fun x hx => by
          dsimp only [Pi.zero_apply] at hx ⊢
          rw [hx, abs_zero, Real.zero_rpow hp.ne']
      rw [integral_congr_ae hae, integral_zero]
    linarith
  have hSG_pos : ∀ᵐ x, 0 < e.toGlobal.potential e.β e.γ G x :=
    e.toGlobal.potential_pos hext.1.2.1 (hext.2.1.mono fun _ h => h.2)
      (hsupp e.q_pos hext.1.2.2.2)
  have hSF_pos : ∀ᵐ y, 0 < e.toGlobal.potential e.γ e.β F y := by
    have hswp := e.swap.toGlobal.potential_pos hext.1.1 (hext.2.1.mono fun _ h => h.1)
      (hsupp e.p_pos hext.1.2.2.1)
    exact hswp
  have hEL1 : e.toGlobal.potential e.β e.γ G =ᵐ[volume]
      fun x => (sharpSWConstant e).toReal * F x ^ (e.p - 1) := by
    have hEL := HlsLean.MorseCompactness.euler_lagrange_of_extremal e.hp
      hext.1.1 (hext.2.1.mono fun _ h => h.1) hext.1.2.2.1
      hSG_mem (hSG_pos.mono fun _ h => h.le)
      (by change 0 < e.toGlobal.pairing (F, G); rw [hpair_eq]; exact hC_pos)
      (fun f hf hf1 => hext.2.2 (f, G) ⟨hf, hext.1.2.1, hf1, hext.1.2.2.2⟩)
    have hEL' := hEL.2
    have hpe : (∫ x, F x * e.toGlobal.potential e.β e.γ G x) = (sharpSWConstant e).toReal := hpair_eq
    simpa only [hpe] using hEL'
  have hEL2 : e.toGlobal.potential e.γ e.β F =ᵐ[volume]
      fun y => (sharpSWConstant e).toReal * G y ^ (e.q - 1) := by
    have hadj : ∀ g, MemLp g (ENNReal.ofReal e.q) volume →
        (∫ y, g y * e.toGlobal.potential e.γ e.β F y) = e.toGlobal.pairing (F, g) := by
      intro g hg
      have h1 := HlsLean.SteinWeiss.adjoint (μ := volume) (critical_dim e) hext.1.1 hg
      have hw1 : ∀ x, HlsLean.SteinWeiss.weighted volume e.α e.β e.γ g x =
          e.toGlobal.potential e.β e.γ g x := fun x => by
        unfold HlsLean.SteinWeiss.weighted HlsLean.Global.Exponents.potential HlsLean.OddReflection.riesz
        rw [finrank_euclideanSpace_fin]
        congr 1; congr 1; funext y; congr 2
        rw [show e.α - (n : ℝ) = -((n : ℝ) - e.toGlobal.α) by simp only [BareExponents.toGlobal_α]; ring]
      have hw2 : ∀ y, HlsLean.SteinWeiss.weighted volume e.α e.γ e.β F y =
          e.toGlobal.potential e.γ e.β F y := fun y => by
        unfold HlsLean.SteinWeiss.weighted HlsLean.Global.Exponents.potential HlsLean.OddReflection.riesz
        rw [finrank_euclideanSpace_fin]
        congr 1; congr 1; funext x; congr 2
        rw [show e.α - (n : ℝ) = -((n : ℝ) - e.toGlobal.α) by simp only [BareExponents.toGlobal_α]; ring]
      simp_rw [hw1, hw2] at h1
      exact h1.symm
    have hEL := HlsLean.MorseCompactness.euler_lagrange_of_extremal e.hq
      hext.1.2.1 (hext.2.1.mono fun _ h => h.2) hext.1.2.2.2
      hSF_mem (hSF_pos.mono fun _ h => h.le)
      (by rw [hadj G hext.1.2.1, hpair_eq]; exact hC_pos)
      (fun g hg hg1 => by
        rw [hadj g hg, hadj G hext.1.2.1]
        exact hext.2.2 (F, g) ⟨hext.1.1, hg, hext.1.2.2.1, hg1⟩)
    simpa only [hadj G hext.1.2.1, hpair_eq] using hEL.2
  have hpos_ae : ∀ᵐ x, 0 < F x ∧ 0 < G x := by
    filter_upwards [hext.2.1, hSG_pos, hSF_pos, hEL1, hEL2] with x hnn hSG hSF h1 h2
    refine ⟨lt_of_le_of_ne hnn.1 (fun h0 => ?_), lt_of_le_of_ne hnn.2 (fun h0 => ?_)⟩
    · rw [← h0, Real.zero_rpow (sub_pos.mpr e.hp).ne', mul_zero] at h1
      linarith
    · rw [← h0, Real.zero_rpow (sub_pos.mpr e.hq).ne', mul_zero] at h2
      linarith
  exact ⟨hpos_ae, hEL1, hEL2⟩

/-- Strict centered contraction property of the extremizer coupling
`dπ(x, y) = C_♯⁻¹ F(x) K(x, y) G(y) dx dy` with constant `c₀ ∈ [0, 1)` on bounded complex
functions `u, v : ℝⁿ → ℂ`. -/
def CouplingContraction {n : ℕ} (e : BareExponents n)
    (F G : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ : ℝ) : Prop :=
  c₀ ∈ Ico (0 : ℝ) 1 ∧
  ∀ (u v : EuclideanSpace ℝ (Fin n) → ℂ),
    AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
    (∀ x, ‖u x‖ = 1) → (∀ y, ‖v y‖ = 1) →
    let ubar : ℂ := ∫ x, u x * ((F x ^ e.p : ℝ) : ℂ)
    let vbar : ℂ := ∫ y, v y * ((G y ^ e.q : ℝ) : ℂ)
    ((1 / (sharpSWConstant e).toReal) *
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((u z.1 - ubar) * star (v z.2 - vbar)).re ∂volume.prod volume) ≤
      c₀ * Real.sqrt ((∫ x, ‖u x - ubar‖ ^ 2 * F x ^ e.p) *
                      (∫ y, ‖v y - vbar‖ ^ 2 * G y ^ e.q))

private lemma strict_centered_contraction_lt_one
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Kπ : α → β → ℝ} (hKπ_nn : ∀ x y, 0 ≤ Kπ x y)
    (hKπ_pos_prod : ∀ᵐ z ∂(μ.prod ν), 0 < Kπ z.1 z.2)
    (C_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (hC_norm : ‖C_op‖ ≤ 1)
    (hC_rep : HlsLean.Compactness.RepresentsGen C_op Kπ)
    (hC_compact : IsCompactOperator C_op) :
    let unitV : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    let H₀' : Submodule ℝ (Lp ℝ 2 ν) := (ℝ ∙ unitV)ᗮ
    ‖C_op.comp H₀'.subtypeL‖ < 1 := by
  intro unitV H₀'
  let B : H₀' →L[ℝ] Lp ℝ 2 μ := C_op.comp H₀'.subtypeL
  have hB_compact : IsCompactOperator B := hC_compact.comp_clm H₀'.subtypeL
  have hB_le : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    calc
      ‖B w‖ = ‖C_op (w : Lp ℝ 2 ν)‖ := rfl
      _ ≤ ‖C_op‖ * ‖(w : Lp ℝ 2 ν)‖ := C_op.le_opNorm _
      _ ≤ 1 * ‖w‖ := by gcongr; exact le_rfl
  refine lt_of_le_of_ne hB_le fun hB_eq => ?_
  obtain ⟨u₀, hu₀_norm, hBadj⟩ :=
    HlsLean.Riesz.compact_max hB_compact (by rw [hB_eq]; exact zero_lt_one)
  rw [hB_eq] at hBadj
  let w : H₀' := ContinuousLinearMap.adjoint B u₀
  have hw_norm : ‖(w : Lp ℝ 2 ν)‖ = 1 := hBadj
  have hw_cent : (∫ y, (w : Lp ℝ 2 ν) y ∂ν) = 0 := by
    have horth : ⟪(w : Lp ℝ 2 ν), unitV⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp w.property unitV
        (Submodule.mem_span_singleton_self unitV)
    rw [L2.inner_def] at horth
    have h1 : (fun y => inner ℝ ((w : Lp ℝ 2 ν) y) (unitV y)) =ᵐ[ν] fun y => (w : Lp ℝ 2 ν) y := by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, one_mul]
    rwa [integral_congr_ae h1] at horth
  have hCw_norm : ‖C_op (w : Lp ℝ 2 ν)‖ = 1 := by
    have hle : ‖C_op (w : Lp ℝ 2 ν)‖ ≤ 1 := by
      calc
        ‖C_op (w : Lp ℝ 2 ν)‖ ≤ ‖C_op‖ * ‖(w : Lp ℝ 2 ν)‖ := C_op.le_opNorm _
        _ ≤ 1 * 1 := by rw [hw_norm]; gcongr
        _ = 1 := one_mul 1
    have hge : 1 ≤ ‖C_op (w : Lp ℝ 2 ν)‖ := by
      have h1 : (1 : ℝ) = ⟪B w, u₀⟫ := by
        calc
          (1 : ℝ) = ‖w‖ ^ 2 := by rw [show ‖w‖ = 1 from hw_norm, one_pow]
          _ = ⟪w, ContinuousLinearMap.adjoint B u₀⟫ := (real_inner_self_eq_norm_sq w).symm
          _ = ⟪B w, u₀⟫ := ContinuousLinearMap.adjoint_inner_right B w u₀
      have h2 : ⟪B w, u₀⟫ ≤ ‖B w‖ * ‖u₀‖ := real_inner_le_norm (B w) u₀
      rw [hu₀_norm, mul_one] at h2
      exact h1.le.trans h2
    exact le_antisymm hle hge
  let w_abs : Lp ℝ 2 ν := ((Lp.memLp (w : Lp ℝ 2 ν)).norm).toLp (fun y => |(w : Lp ℝ 2 ν) y|)
  have hw_abs_ae : (w_abs : β → ℝ) =ᵐ[ν] fun y => |(w : Lp ℝ 2 ν) y| :=
    ((Lp.memLp (w : Lp ℝ 2 ν)).norm).coeFn_toLp
  have hw_abs_norm : ‖w_abs‖ = 1 := by
    rw [← hw_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae hw_abs_ae]
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (f := (w : Lp ℝ 2 ν)) (p := 2) (μ := ν)
  have hpt_le : ∀ᵐ x ∂μ, |(C_op (w : Lp ℝ 2 ν)) x| ≤ (C_op w_abs) x := by
    filter_upwards [hC_rep (w : Lp ℝ 2 ν), hC_rep w_abs] with x ⟨hiw, hew⟩ ⟨hia, hea⟩
    rw [hew, hea]
    calc
      |∫ y, Kπ x y * (w : Lp ℝ 2 ν) y ∂ν|
        ≤ ∫ y, |Kπ x y * (w : Lp ℝ 2 ν) y| ∂ν := abs_integral_le_integral_abs
      _ = ∫ y, Kπ x y * |(w : Lp ℝ 2 ν) y| ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hKπ_nn x y)]
      _ = ∫ y, Kπ x y * w_abs y ∂ν :=
          integral_congr_ae (hw_abs_ae.symm.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  have hsq_eq : (∫ x, ((C_op w_abs) x ^ 2 - |(C_op (w : Lp ℝ 2 ν)) x| ^ 2) ∂μ) = 0 := by
    have h1 : (∫ x, |(C_op (w : Lp ℝ 2 ν)) x| ^ 2 ∂μ) = 1 := by
      have hsq := l2_sq_norm (C_op (w : Lp ℝ 2 ν))
      rw [hCw_norm, one_pow] at hsq
      exact (integral_congr_ae (ae_of_all _ fun x => sq_abs _)).trans hsq.symm
    have h2 : (∫ x, (C_op w_abs) x ^ 2 ∂μ) ≤ 1 := by
      have hsq := l2_sq_norm (C_op w_abs)
      rw [← hsq]
      have hle : ‖C_op w_abs‖ ≤ 1 := by
        calc
          ‖C_op w_abs‖ ≤ ‖C_op‖ * ‖w_abs‖ := C_op.le_opNorm _
          _ ≤ 1 * 1 := by rw [hw_abs_norm]; gcongr
          _ = 1 := one_mul 1
      nlinarith only [hle, norm_nonneg (C_op w_abs)]
    have hi1 : Integrable (fun x => (C_op w_abs) x ^ 2) μ := by
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (C_op w_abs)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hi2 : Integrable (fun x => |(C_op (w : Lp ℝ 2 ν)) x| ^ 2) μ := by
      simpa [Real.rpow_two, Real.norm_eq_abs] using
        (Lp.memLp (C_op (w : Lp ℝ 2 ν))).integrable_norm_rpow (by norm_num) (by norm_num)
    have hnonneg : 0 ≤ ∫ x, ((C_op w_abs) x ^ 2 - |(C_op (w : Lp ℝ 2 ν)) x| ^ 2) ∂μ :=
      integral_nonneg_of_ae (hpt_le.mono fun x hx => by
        dsimp only [Pi.zero_apply]
        have : |(C_op (w : Lp ℝ 2 ν)) x| ^ 2 ≤ (C_op w_abs) x ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        linarith)
    rw [integral_sub hi1 hi2, h1] at hnonneg ⊢
    linarith
  have hpt_eq : ∀ᵐ x ∂μ, |(C_op (w : Lp ℝ 2 ν)) x| = (C_op w_abs) x := by
    have hi1 : Integrable (fun x => (C_op w_abs) x ^ 2) μ := by
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (C_op w_abs)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hi2 : Integrable (fun x => |(C_op (w : Lp ℝ 2 ν)) x| ^ 2) μ := by
      simpa [Real.rpow_two, Real.norm_eq_abs] using
        (Lp.memLp (C_op (w : Lp ℝ 2 ν))).integrable_norm_rpow (by norm_num) (by norm_num)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (hpt_le.mono fun x hx => by
        dsimp only [Pi.sub_apply, Pi.zero_apply]
        have : |(C_op (w : Lp ℝ 2 ν)) x| ^ 2 ≤ (C_op w_abs) x ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        linarith) (hi1.sub hi2)).mp hsq_eq
    filter_upwards [hzero, hpt_le] with x hx hle
    dsimp only [Pi.sub_apply, Pi.zero_apply] at hx
    nlinarith only [hx, hle, abs_nonneg ((C_op (w : Lp ℝ 2 ν)) x)]
  have hx₀_ev : ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, 0 < Kπ x y) ∧
      Integrable (fun y => Kπ x y * (w : Lp ℝ 2 ν) y) ν ∧
      Integrable (fun y => Kπ x y * w_abs y) ν ∧
      |∫ y, Kπ x y * (w : Lp ℝ 2 ν) y ∂ν| = ∫ y, Kπ x y * w_abs y ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hKπ_pos_prod, hC_rep (w : Lp ℝ 2 ν),
      hC_rep w_abs, hpt_eq] with x hpos ⟨hiw, hew⟩ ⟨hia, hea⟩ heq
    rw [hew, hea] at heq
    exact ⟨hpos, hiw, hia, heq⟩
  obtain ⟨x₀, hpos_x₀, hiw_x₀, hia_x₀, heq_x₀⟩ := hx₀_ev.exists
  have hia_abs : Integrable (fun y => Kπ x₀ y * |(w : Lp ℝ 2 ν) y|) ν :=
    hia_x₀.congr (hw_abs_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  have heq_abs : |∫ y, Kπ x₀ y * (w : Lp ℝ 2 ν) y ∂ν| =
      ∫ y, Kπ x₀ y * |(w : Lp ℝ 2 ν) y| ∂ν := by
    rw [heq_x₀]
    exact integral_congr_ae (hw_abs_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  have hw_zero_ae : (w : Lp ℝ 2 ν) =ᵐ[ν] 0 := by
    have hw_int : Integrable (fun y => (w : Lp ℝ 2 ν) y) ν :=
      (Lp.memLp (w : Lp ℝ 2 ν)).integrable one_le_two
    rcases le_total 0 (∫ y, Kπ x₀ y * (w : Lp ℝ 2 ν) y ∂ν) with hge | hle
    · rw [abs_of_nonneg hge] at heq_abs
      have hdiff : (∫ y, Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| - (w : Lp ℝ 2 ν) y) ∂ν) = 0 := by
        have : (fun y => Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| - (w : Lp ℝ 2 ν) y)) =
            fun y => Kπ x₀ y * |(w : Lp ℝ 2 ν) y| - Kπ x₀ y * (w : Lp ℝ 2 ν) y := by
          funext y; ring
        rw [this, integral_sub hia_abs hiw_x₀, ← heq_abs, sub_self]
      have hzero := (integral_eq_zero_iff_of_nonneg
        (fun y => mul_nonneg (hKπ_nn x₀ y) (sub_nonneg.mpr (le_abs_self _)))
        (by
          have : (fun y => Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| - (w : Lp ℝ 2 ν) y)) =
              fun y => Kπ x₀ y * |(w : Lp ℝ 2 ν) y| - Kπ x₀ y * (w : Lp ℝ 2 ν) y := by
            funext y; ring
          rw [this]; exact hia_abs.sub hiw_x₀)).mp hdiff
      have hnn : ∀ᵐ y ∂ν, 0 ≤ (w : Lp ℝ 2 ν) y := by
        filter_upwards [hzero, hpos_x₀] with y hy hKy
        dsimp only [Pi.zero_apply] at hy
        have hsub : |(w : Lp ℝ 2 ν) y| - (w : Lp ℝ 2 ν) y = 0 :=
          (mul_eq_zero.mp hy).resolve_left hKy.ne'
        linarith [abs_nonneg ((w : Lp ℝ 2 ν) y)]
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hw_int).mp hw_cent
    · rw [abs_of_nonpos hle] at heq_abs
      have hdiff : (∫ y, Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| + (w : Lp ℝ 2 ν) y) ∂ν) = 0 := by
        have : (fun y => Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| + (w : Lp ℝ 2 ν) y)) =
            fun y => Kπ x₀ y * |(w : Lp ℝ 2 ν) y| + Kπ x₀ y * (w : Lp ℝ 2 ν) y := by
          funext y; ring
        rw [this, integral_add hia_abs hiw_x₀, ← heq_abs, neg_add_cancel]
      have hzero := (integral_eq_zero_iff_of_nonneg
        (fun y => mul_nonneg (hKπ_nn x₀ y) (by linarith [neg_le_abs ((w : Lp ℝ 2 ν) y)]))
        (by
          have : (fun y => Kπ x₀ y * (|(w : Lp ℝ 2 ν) y| + (w : Lp ℝ 2 ν) y)) =
              fun y => Kπ x₀ y * |(w : Lp ℝ 2 ν) y| + Kπ x₀ y * (w : Lp ℝ 2 ν) y := by
            funext y; ring
          rw [this]; exact hia_abs.add hiw_x₀)).mp hdiff
      have hnp : ∀ᵐ y ∂ν, 0 ≤ -((w : Lp ℝ 2 ν) y) := by
        filter_upwards [hzero, hpos_x₀] with y hy hKy
        dsimp only [Pi.zero_apply] at hy
        have hadd : |(w : Lp ℝ 2 ν) y| + (w : Lp ℝ 2 ν) y = 0 :=
          (mul_eq_zero.mp hy).resolve_left hKy.ne'
        linarith [abs_nonneg ((w : Lp ℝ 2 ν) y)]
      have hneg0 : (fun y => -((w : Lp ℝ 2 ν) y)) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnp hw_int.neg).mp (by rw [integral_neg, hw_cent, neg_zero])
      exact hneg0.mono fun y hy => by dsimp only [Pi.zero_apply] at hy ⊢; linarith
  have hw0 : (w : Lp ℝ 2 ν) = 0 := Lp.ext (hw_zero_ae.trans (Lp.coeFn_zero ℝ 2 ν).symm)
  rw [hw0, norm_zero] at hw_norm
  norm_num at hw_norm

/-- **Unconditional Coupling Contraction (`c₀ < 1`) at Every Nonnegative Extremizer `(F, G)`:**
Using `OperatorCompactness.schurOp`, `gain_of_bilinear_enorm`,
`isCompactOperator_of_hypercontractive`, and `Riesz.compact_max`, we prove with zero extra
hypotheses that every bare extremizer `(F, G)` admits a strict centered contraction constant
`c₀ ∈ [0, 1)`. -/
theorem extremizer_coupling_contraction {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (hext : IsBareExtremal e F G) :
    ∃ c₀ : ℝ, CouplingContraction e F G c₀ := by
  have hGext : e.toGlobal.extremal (F, G) := (isBareExtremal_iff_global_extremal e F G).mp hext
  obtain ⟨hpos_ae, hEL1, hEL2⟩ := bareExtremal_euler_equations e hext
  set C_s : ℝ := (sharpSWConstant e).toReal
  have hC_pos : 0 < C_s := sharpSWConstant_toReal_pos e
  have hFm : AEMeasurable F volume := hext.1
  have hGm : AEMeasurable G volume := hext.2.1
  -- Strictly positive measurable representatives F₀ =ᵐ F, G₀ =ᵐ G
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if 0 < hFm.mk F x then hFm.mk F x else 1
  let G₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => if 0 < hGm.mk G y then hGm.mk G y else 1
  have hF₀_m : Measurable F₀ :=
    Measurable.ite (measurableSet_lt measurable_const hFm.measurable_mk) hFm.measurable_mk measurable_const
  have hG₀_m : Measurable G₀ :=
    Measurable.ite (measurableSet_lt measurable_const hGm.measurable_mk) hGm.measurable_mk measurable_const
  have hF₀_pos : ∀ x, 0 < F₀ x := fun x => by dsimp only [F₀]; split_ifs with h <;> linarith
  have hG₀_pos : ∀ y, 0 < G₀ y := fun y => by dsimp only [G₀]; split_ifs with h <;> linarith
  have hF₀_ae : F₀ =ᵐ[volume] F := by
    filter_upwards [hFm.ae_eq_mk, hpos_ae] with x hmk hp
    simp only [F₀, ← hmk, hp.1, ↓reduceIte]
  have hG₀_ae : G₀ =ᵐ[volume] G := by
    filter_upwards [hGm.ae_eq_mk, hpos_ae] with y hmk hp
    simp only [G₀, ← hmk, hp.2, ↓reduceIte]
  -- Marginal probability measures μ = F₀^p dx, ν = G₀^q dy
  let wμ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ENNReal.ofReal (F₀ x ^ e.p)
  let wν : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y => ENNReal.ofReal (G₀ y ^ e.q)
  have hwμ_m : Measurable wμ := (hF₀_m.pow_const e.p).ennreal_ofReal
  have hwν_m : Measurable wν := (hG₀_m.pow_const e.q).ennreal_ofReal
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity wμ
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity wν
  have hFp_int : Integrable (fun x => F₀ x ^ e.p) volume := by
    have hi := hGext.1.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.p_pos).ne' ENNReal.ofReal_ne_top
    simp only [BareExponents.toGlobal_p, ENNReal.toReal_ofReal e.p_pos.le] at hi
    exact hi.congr (hF₀_ae.symm.mono fun x hx => by
      dsimp only at hx ⊢; rw [Real.norm_eq_abs, hx, abs_of_pos (hF₀_pos x)])
  have hGq_int : Integrable (fun y => G₀ y ^ e.q) volume := by
    have hi := hGext.1.2.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.q_pos).ne' ENNReal.ofReal_ne_top
    simp only [BareExponents.toGlobal_r, ENNReal.toReal_ofReal e.q_pos.le] at hi
    exact hi.congr (hG₀_ae.symm.mono fun y hy => by
      dsimp only at hy ⊢; rw [Real.norm_eq_abs, hy, abs_of_pos (hG₀_pos y)])
  have hFp_one : (∫ x, F₀ x ^ e.p) = 1 := by
    have h1 : (∫ x, |F x| ^ e.p) = 1 := by
      simpa only [BareExponents.toGlobal_p] using hGext.1.2.2.1
    rw [← h1]
    exact integral_congr_ae (hF₀_ae.mono fun x hx => by
      dsimp only at hx ⊢; rw [← hx, abs_of_pos (hF₀_pos x)])
  have hGq_one : (∫ y, G₀ y ^ e.q) = 1 := by
    have h1 : (∫ y, |G y| ^ e.q) = 1 := by
      simpa only [BareExponents.toGlobal_r] using hGext.1.2.2.2
    rw [← h1]
    exact integral_congr_ae (hG₀_ae.mono fun y hy => by
      dsimp only at hy ⊢; rw [← hy, abs_of_pos (hG₀_pos y)])
  have hprobμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change volume.withDensity wμ Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFp_int (ae_of_all _ fun x => (Real.rpow_pos_of_pos (hF₀_pos x) _).le),
      hFp_one, ENNReal.ofReal_one]
  have hprobν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change volume.withDensity wν Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hGq_int (ae_of_all _ fun y => (Real.rpow_pos_of_pos (hG₀_pos y) _).le),
      hGq_one, ENNReal.ofReal_one]
  -- Mutual absolute continuity μ ↔ volume and ν ↔ volume (since F₀, G₀ > 0 everywhere)
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume wμ
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous volume wν
  have hvol_ac_μ : volume ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs => by
    change (volume.withDensity wμ) s = 0 at hμs
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hwμ_m] at hμs
    have hfalse : ∀ x, wμ x ≠ 0 := fun x =>
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hF₀_pos x) _)).ne'
    have hz : volume.restrict s Set.univ = 0 := by
      have hae : ∀ᵐ x ∂volume.restrict s, False := hμs.mono fun x hx => hfalse x hx
      simpa [ae_iff] using hae
    simpa [Measure.restrict_apply_univ] using hz
  have hvol_ac_ν : volume ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hνs => by
    change (volume.withDensity wν) s = 0 at hνs
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hwν_m] at hνs
    have hfalse : ∀ y, wν y ≠ 0 := fun y =>
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hG₀_pos y) _)).ne'
    have hz : volume.restrict s Set.univ = 0 := by
      have hae : ∀ᵐ y ∂volume.restrict s, False := hνs.mono fun y hy => hfalse y hy
      simpa [ae_iff] using hae
    simpa [Measure.restrict_apply_univ] using hz
  -- Normalized conditional kernel Kπ on ℝⁿ × ℝⁿ
  let Kπ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x y =>
    swKernel n e.α e.β e.γ x y / (C_s * F₀ x ^ (e.p - 1) * G₀ y ^ (e.q - 1))
  have hKπ_m : Measurable (Function.uncurry Kπ) := by
    have hnum : Measurable (Function.uncurry (swKernel n e.α e.β e.γ)) :=
      measurable_swKernel n e.α e.β e.γ
    have hden : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        C_s * F₀ z.1 ^ (e.p - 1) * G₀ z.2 ^ (e.q - 1)) := by
      exact ((measurable_const.mul ((hF₀_m.comp measurable_fst).pow_const _)).mul
        ((hG₀_m.comp measurable_snd).pow_const _))
    exact hnum.div hden
  have hKπ_nn : ∀ x y, 0 ≤ Kπ x y := fun x y =>
    div_nonneg (swKernel_nonneg ..)
      (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (hF₀_pos x).le _))
        (Real.rpow_nonneg (hG₀_pos y).le _))
  have hKπ_pos_prod : ∀ᵐ z ∂(μ.prod ν), 0 < Kπ z.1 z.2 := by
    refine (hμ_ac.prod hν_ac) ?_
    filter_upwards [swKernel_pos_ae e] with z hKz
    exact div_pos hKz (mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos (hF₀_pos z.1) _))
      (Real.rpow_pos_of_pos (hG₀_pos z.2) _))
  -- Row sum = 1 μ-a.e. and column sum = 1 ν-a.e.
  obtain ⟨_, _, hsw⟩ := e.toGlobal.steinWeiss
  obtain ⟨_, _, hsw_swap⟩ := e.toGlobal.steinWeiss_swap
  have hKπ_y_m : ∀ x, Measurable (fun y => ‖Kπ x y‖ₑ) := fun x =>
    (hKπ_m.comp (measurable_const.prodMk measurable_id)).enorm
  have hKπ_x_m : ∀ y, Measurable (fun x => ‖Kπ x y‖ₑ) := fun y =>
    (hKπ_m.comp (measurable_id.prodMk measurable_const)).enorm
  have hrow_vol : ∀ᵐ x, (∫⁻ y, ‖Kπ x y‖ₑ ∂ν) = 1 := by
    filter_upwards [hEL1, hF₀_ae, (hsw hGext.1.2.1).1] with x hxEL hxF hxint
    have hden_pos : 0 < C_s * F₀ x ^ (e.p - 1) :=
      mul_pos hC_pos (Real.rpow_pos_of_pos (hF₀_pos x) _)
    dsimp only [ν]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwν_m.aemeasurable (hKπ_y_m x).aemeasurable]
    simp only [Pi.mul_apply]
    have hsimp : (fun y => wν y * ‖Kπ x y‖ₑ) =
        fun y => ENNReal.ofReal (swKernel n e.α e.β e.γ x y * G₀ y / (C_s * F₀ x ^ (e.p - 1))) := by
      funext y
      rw [Real.enorm_of_nonneg (hKπ_nn x y), ← ENNReal.ofReal_mul (Real.rpow_nonneg (hG₀_pos y).le _)]
      congr 1
      have hGq_split : G₀ y ^ e.q = G₀ y ^ (e.q - 1) * G₀ y := by
        rw [← Real.rpow_add_one (hG₀_pos y).ne', sub_add_cancel]
      have hGq1_ne : G₀ y ^ (e.q - 1) ≠ 0 := (Real.rpow_pos_of_pos (hG₀_pos y) _).ne'
      dsimp only [Kπ]
      rw [hGq_split]
      field_simp [hGq1_ne, hden_pos.ne']
    rw [hsimp]
    have hint_y : Integrable (fun y => swKernel n e.α e.β e.γ x y * G₀ y) volume := by
      have h1 : Integrable (fun y => ‖x‖ ^ (-e.β) * (HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y *
          ‖y‖ ^ (-e.γ) * G y)) volume := hxint.const_mul _
      refine h1.congr ?_
      filter_upwards [hG₀_ae] with y hy
      rw [swKernel_eq_riesz, hy]; ring
    have hint_div : Integrable (fun y => swKernel n e.α e.β e.γ x y * G₀ y / (C_s * F₀ x ^ (e.p - 1))) volume :=
      hint_y.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun y =>
        div_nonneg (mul_nonneg (swKernel_nonneg ..) (hG₀_pos y).le) hden_pos.le),
      integral_div]
    have hint_eq : (∫ y, swKernel n e.α e.β e.γ x y * G₀ y) = e.toGlobal.potential e.β e.γ G x := by
      rw [← integral_swKernel_mul_eq_potential]
      exact integral_congr_ae (hG₀_ae.mono fun y hy => by dsimp only; rw [hy])
    rw [hint_eq, hxEL, ← hxF, div_self hden_pos.ne', ENNReal.ofReal_one]
  have hcol_vol : ∀ᵐ y, (∫⁻ x, ‖Kπ x y‖ₑ ∂μ) = 1 := by
    filter_upwards [hEL2, hG₀_ae, (hsw_swap hGext.1.1).1] with y hyEL hyG hyint
    have hden_pos : 0 < C_s * G₀ y ^ (e.q - 1) :=
      mul_pos hC_pos (Real.rpow_pos_of_pos (hG₀_pos y) _)
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwμ_m.aemeasurable (hKπ_x_m y).aemeasurable]
    simp only [Pi.mul_apply]
    have hsimp : (fun x => wμ x * ‖Kπ x y‖ₑ) =
        fun x => ENNReal.ofReal (swKernel n e.α e.γ e.β y x * F₀ x / (C_s * G₀ y ^ (e.q - 1))) := by
      funext x
      rw [Real.enorm_of_nonneg (hKπ_nn x y), ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF₀_pos x).le _)]
      congr 1
      have hFp_split : F₀ x ^ e.p = F₀ x ^ (e.p - 1) * F₀ x := by
        rw [← Real.rpow_add_one (hF₀_pos x).ne', sub_add_cancel]
      have hFp1_ne : F₀ x ^ (e.p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hF₀_pos x) _).ne'
      have hker_sym : swKernel n e.α e.β e.γ x y = swKernel n e.α e.γ e.β y x := by
        unfold swKernel; rw [norm_sub_rev]; ring
      dsimp only [Kπ]
      rw [hFp_split, hker_sym]
      field_simp [hFp1_ne, hden_pos.ne']
    rw [hsimp]
    have hint_x : Integrable (fun x => swKernel n e.α e.γ e.β y x * F₀ x) volume := by
      have h1 : Integrable (fun x => ‖y‖ ^ (-e.γ) * (HlsLean.OddReflection.riesz ((n : ℝ) - e.α) y x *
          ‖x‖ ^ (-e.β) * F x)) volume := hyint.const_mul _
      refine h1.congr ?_
      filter_upwards [hF₀_ae] with x hx
      rw [swKernel_eq_riesz, hx]; ring
    have hint_div : Integrable (fun x => swKernel n e.α e.γ e.β y x * F₀ x / (C_s * G₀ y ^ (e.q - 1))) volume :=
      hint_x.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun x =>
        div_nonneg (mul_nonneg (swKernel_nonneg ..) (hF₀_pos x).le) hden_pos.le),
      integral_div]
    have hint_eq : (∫ x, swKernel n e.α e.γ e.β y x * F₀ x) = e.toGlobal.potential e.γ e.β F y := by
      rw [← integral_swKernel_mul_eq_potential_swap]
      exact integral_congr_ae (hF₀_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [hint_eq, hyEL, ← hyG, div_self hden_pos.ne', ENNReal.ofReal_one]
  have hrow_μ : ∀ᵐ x ∂μ, (∫⁻ y, ‖Kπ x y‖ₑ ∂ν) = 1 := hμ_ac hrow_vol
  have hcol_ν : ∀ᵐ y ∂ν, (∫⁻ x, ‖Kπ x y‖ₑ ∂μ) = 1 := hν_ac hcol_vol
  -- Joint integrability of Kπ on μ × ν
  have hKπ_int : Integrable (Function.uncurry Kπ) (μ.prod ν) := by
    refine ⟨hKπ_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hKπ_m.enorm.aemeasurable]
    calc
      ∫⁻ x, ∫⁻ y, ‖Kπ x y‖ₑ ∂ν ∂μ = ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := lintegral_congr_ae hrow_μ
      _ = 1 := by simp [measure_univ]
      _ < ⊤ := ENNReal.one_lt_top
  -- Bilinear L^p(μ) × L^q(ν) bound for hypercontractive compactness (OperatorCompactness)
  obtain ⟨M_sw, hM_lt, hM_bil⟩ :=
    HlsLean.SteinWeiss.bilinear (volume : Measure (EuclideanSpace ℝ (Fin n))) (critical_dim e)
  have hbil_enorm : ∀ (h k : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
      AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, ‖Kπ x y‖ₑ * h x * k y ∂ν ∂μ ≤
        ((ENNReal.ofReal C_s)⁻¹ * M_sw) *
          eLpNorm h (ENNReal.ofReal e.p) μ * eLpNorm k (ENNReal.ofReal e.q) ν := by
    intro h k hh hk
    have hh_vol : AEMeasurable h volume := hh.mono_ac hvol_ac_μ
    have hk_vol : AEMeasurable k volume := hk.mono_ac hvol_ac_ν
    let A : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ENNReal.ofReal (F₀ x) * h x
    let B : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y => ENNReal.ofReal (G₀ y) * k y
    have hA_m : AEMeasurable A volume := hF₀_m.ennreal_ofReal.aemeasurable.mul hh_vol
    have hB_m : AEMeasurable B volume := hG₀_m.ennreal_ofReal.aemeasurable.mul hk_vol
    have hA_norm : eLpNorm A (ENNReal.ofReal e.p) volume = eLpNorm h (ENNReal.ofReal e.p) μ := by
      have hp0 : ENNReal.ofReal e.p ≠ 0 := (ENNReal.ofReal_pos.mpr e.p_pos).ne'
      simp only [eLpNorm, hp0, ↓reduceIte, ENNReal.ofReal_ne_top, eLpNorm',
        ENNReal.toReal_ofReal e.p_pos.le]
      congr 1
      dsimp only [μ]
      simp_rw [ennreal_enorm_self]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hwμ_m.aemeasurable (hh_vol.pow_const e.p)]
      refine lintegral_congr fun x => ?_
      dsimp only [A, wμ, Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ e.p_pos.le,
        ENNReal.ofReal_rpow_of_pos (hF₀_pos x)]
    have hB_norm : eLpNorm B (ENNReal.ofReal e.q) volume = eLpNorm k (ENNReal.ofReal e.q) ν := by
      have hq0 : ENNReal.ofReal e.q ≠ 0 := (ENNReal.ofReal_pos.mpr e.q_pos).ne'
      simp only [eLpNorm, hq0, ↓reduceIte, ENNReal.ofReal_ne_top, eLpNorm',
        ENNReal.toReal_ofReal e.q_pos.le]
      congr 1
      dsimp only [ν]
      simp_rw [ennreal_enorm_self]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hwν_m.aemeasurable (hk_vol.pow_const e.q)]
      refine lintegral_congr fun y => ?_
      dsimp only [B, wν, Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ e.q_pos.le,
        ENNReal.ofReal_rpow_of_pos (hG₀_pos y)]
    have hLHS_eq : (∫⁻ x, ∫⁻ y, ‖Kπ x y‖ₑ * h x * k y ∂ν ∂μ) =
        (ENNReal.ofReal C_s)⁻¹ *
          HlsLean.SteinWeiss.form volume
            (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
              e.α e.β e.γ) A B := by
      have : Nonempty (Fin n) := ⟨⟨0, e.nat_dim_pos⟩⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
      have hprod_eq : (∫⁻ x, ∫⁻ y, ‖Kπ x y‖ₑ * h x * k y ∂ν ∂μ) =
          ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (wμ z.1 * wν z.2) * (‖Kπ z.1 z.2‖ₑ * h z.1 * k z.2) ∂volume.prod volume := by
        have hstep1 : ∀ x, (∫⁻ y, ‖Kπ x y‖ₑ * h x * k y ∂ν) =
            ∫⁻ y, wν y * (‖Kπ x y‖ₑ * h x * k y) := fun x => by
          dsimp only [ν]
          have hf_y : AEMeasurable (fun y => ‖Kπ x y‖ₑ * h x * k y) volume :=
            ((hKπ_y_m x).aemeasurable.mul aemeasurable_const).mul hk_vol
          exact lintegral_withDensity_eq_lintegral_mul₀ hwν_m.aemeasurable hf_y
        simp_rw [hstep1]
        have hinner_m : AEMeasurable
            (fun x => ∫⁻ y, wν y * (‖Kπ x y‖ₑ * h x * k y)) volume := by
          have hfm : AEMeasurable
              (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
                wν z.2 * (‖Kπ z.1 z.2‖ₑ * h z.1 * k z.2)) (volume.prod volume) :=
            (hwν_m.aemeasurable.comp_snd).mul
              ((hKπ_m.enorm.aemeasurable.mul hh_vol.comp_fst).mul hk_vol.comp_snd)
          exact hfm.lintegral_prod_right'
        dsimp only [μ]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hwμ_m.aemeasurable hinner_m]
        simp only [Pi.mul_apply]
        have hpull : ∀ x, wμ x * ∫⁻ y, wν y * (‖Kπ x y‖ₑ * h x * k y) =
            ∫⁻ y, (wμ x * wν y) * (‖Kπ x y‖ₑ * h x * k y) := fun x => by
          have hf_y : AEMeasurable (fun y => wν y * (‖Kπ x y‖ₑ * h x * k y)) volume :=
            hwν_m.aemeasurable.mul (((hKπ_y_m x).aemeasurable.mul aemeasurable_const).mul hk_vol)
          rw [← lintegral_const_mul'' (wμ x) hf_y]
          refine lintegral_congr fun y => by ac_rfl
        simp_rw [hpull]
        have hprod_m : AEMeasurable
            (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
              (wμ z.1 * wν z.2) * (‖Kπ z.1 z.2‖ₑ * h z.1 * k z.2)) (volume.prod volume) :=
          ((hwμ_m.aemeasurable.comp_fst).mul (hwν_m.aemeasurable.comp_snd)).mul
            ((hKπ_m.enorm.aemeasurable.mul hh_vol.comp_fst).mul hk_vol.comp_snd)
        exact (lintegral_prod _ hprod_m).symm
      rw [hprod_eq]
      unfold HlsLean.SteinWeiss.form
      have hform_m : AEMeasurable
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            A z.1 * (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
              e.α e.β e.γ z.1 z.2 * B z.2)) (volume.prod volume) := by
        have hk_m : Measurable (Function.uncurry
            (HlsLean.SteinWeiss.kernel (E := EuclideanSpace ℝ (Fin n))
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) e.α e.β e.γ)) := by
          unfold Function.uncurry HlsLean.SteinWeiss.kernel; fun_prop
        exact hA_m.comp_fst.mul (hk_m.aemeasurable.mul hB_m.comp_snd)
      rw [← lintegral_const_mul'' (ENNReal.ofReal C_s)⁻¹ hform_m]
      refine lintegral_congr_ae ?_
      have hx0 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))
      have hy0 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (volume.ae_ne (0 : EuclideanSpace ℝ (Fin n)))
      have hxy : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
          z.1 ≠ z.2 := by
        have hms : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 ≠ z.2} :=
          (isClosed_diagonal.isOpen_compl).measurableSet
        rw [Measure.ae_prod_iff_ae_ae hms]
        exact ae_of_all _ fun x => (volume.ae_ne x).mono fun _ h => h.symm
      filter_upwards [hx0, hy0, hxy] with z hx hy hneq
      have hker_id : wμ z.1 * wν z.2 * ‖Kπ z.1 z.2‖ₑ =
          (ENNReal.ofReal C_s)⁻¹ *
            (ENNReal.ofReal (F₀ z.1) *
              (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
                e.α e.β e.γ z.1 z.2 * ENNReal.ofReal (G₀ z.2))) := by
        have hFp_split : F₀ z.1 ^ e.p = F₀ z.1 ^ (e.p - 1) * F₀ z.1 := by
          rw [← Real.rpow_add_one (hF₀_pos z.1).ne', sub_add_cancel]
        have hGq_split : G₀ z.2 ^ e.q = G₀ z.2 ^ (e.q - 1) * G₀ z.2 := by
          rw [← Real.rpow_add_one (hG₀_pos z.2).ne', sub_add_cancel]
        have hK_real : ‖Kπ z.1 z.2‖ₑ = ENNReal.ofReal (Kπ z.1 z.2) :=
          Real.enorm_of_nonneg (hKπ_nn z.1 z.2)
        have hsw_enn : ENNReal.ofReal (swKernel n e.α e.β e.γ z.1 z.2) =
            HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
              e.α e.β e.γ z.1 z.2 := by
          unfold swKernel HlsLean.SteinWeiss.kernel
          rw [finrank_euclideanSpace_fin,
            show -(n : ℝ) + e.α = e.α - (n : ℝ) by ring,
            ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)),
            ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx),
            ← ENNReal.ofReal_rpow_of_pos (norm_sub_pos_iff.mpr hneq),
            ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hy),
            ofReal_norm, ofReal_norm, ofReal_norm]
        dsimp only [wμ, wν]
        rw [hK_real, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF₀_pos z.1).le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hF₀_pos z.1).le _)
            (Real.rpow_nonneg (hG₀_pos z.2).le _))]
        have halg : F₀ z.1 ^ e.p * G₀ z.2 ^ e.q * Kπ z.1 z.2 =
            C_s⁻¹ * (F₀ z.1 * (swKernel n e.α e.β e.γ z.1 z.2 * G₀ z.2)) := by
          dsimp only [Kπ]
          rw [hFp_split, hGq_split]
          have h1 : F₀ z.1 ^ (e.p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hF₀_pos z.1) _).ne'
          have h2 : G₀ z.2 ^ (e.q - 1) ≠ 0 := (Real.rpow_pos_of_pos (hG₀_pos z.2) _).ne'
          field_simp [hC_pos.ne', h1, h2]
        rw [halg, ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
          ENNReal.ofReal_inv_of_pos hC_pos,
          ENNReal.ofReal_mul (hF₀_pos z.1).le,
          ENNReal.ofReal_mul (swKernel_nonneg ..), hsw_enn]
      calc
        wμ z.1 * wν z.2 * (‖Kπ z.1 z.2‖ₑ * h z.1 * k z.2)
          = (wμ z.1 * wν z.2 * ‖Kπ z.1 z.2‖ₑ) * h z.1 * k z.2 := by ac_rfl
        _ = (ENNReal.ofReal C_s)⁻¹ *
              (A z.1 * (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
                e.α e.β e.γ z.1 z.2 * B z.2)) := by
            rw [hker_id]; dsimp only [A, B]; ac_rfl
    rw [hLHS_eq, ← hA_norm, ← hB_norm]
    calc
      (ENNReal.ofReal C_s)⁻¹ *
          HlsLean.SteinWeiss.form volume
            (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) e.α e.β e.γ) A B
        ≤ (ENNReal.ofReal C_s)⁻¹ *
            (M_sw * eLpNorm A (ENNReal.ofReal e.p) volume * eLpNorm B (ENNReal.ofReal e.q) volume) := by
          gcongr; exact hM_bil hA_m hB_m
      _ = ((ENNReal.ofReal C_s)⁻¹ * M_sw) *
            eLpNorm A (ENNReal.ofReal e.p) volume * eLpNorm B (ENNReal.ofReal e.q) volume := by ac_rfl
  -- Construct compact conditional expectation operator C_op : L²(ν) →L[ℝ] L²(μ)
  let C_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
    HlsLean.Compactness.schurOp hKπ_m.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top
      (hrow_μ.mono fun _ h => h.le) (hcol_ν.mono fun _ h => h.le)
  have hC_norm : ‖C_op‖ ≤ 1 := by
    have h1 := HlsLean.Compactness.norm_schurOp_le hKπ_m.aestronglyMeasurable
      ENNReal.one_ne_top ENNReal.one_ne_top (hrow_μ.mono fun _ h => h.le) (hcol_ν.mono fun _ h => h.le)
    simpa using h1
  have hC_rep : HlsLean.Compactness.RepresentsGen C_op Kπ :=
    HlsLean.Compactness.schurOp_representsGen hKπ_m.aestronglyMeasurable
      ENNReal.one_ne_top ENNReal.one_ne_top (hrow_μ.mono fun _ h => h.le) (hcol_ν.mono fun _ h => h.le)
  have hM_fin : (ENNReal.ofReal C_s)⁻¹ * M_sw ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hC_pos).ne') hM_lt.ne
  have hKπ_enorm_m : AEMeasurable (Function.uncurry (fun x y => ‖Kπ x y‖ₑ)) (μ.prod ν) :=
    hKπ_m.enorm.aemeasurable
  obtain ⟨q₀, M₀, hq₀, hM₀_top, hgain_enorm⟩ :=
    HlsLean.Compactness.gain_of_bilinear_enorm (μ := μ) (ν := ν)
      hKπ_enorm_m (hrow_μ.mono fun _ h => h.le) (hcol_ν.mono fun _ h => h.le)
      e.hp e.hq e.inv_p_add_inv_q_gt_one hM_fin hbil_enorm
  have hC_compact : IsCompactOperator C_op := by
    refine HlsLean.Compactness.isCompactOperator_of_hypercontractive hKπ_m
      (ae_of_all _ fun p => hKπ_nn p.1 p.2) hKπ_int (hcol_ν.mono fun _ h => h.le)
      hC_rep hq₀ hM₀_top (fun f => ?_)
    have hpt : ∀ᵐ x ∂μ, ‖(C_op f) x‖ₑ ≤ ∫⁻ y, ‖Kπ x y‖ₑ * ‖f y‖ₑ ∂ν := by
      filter_upwards [hC_rep f] with x ⟨_, hxe⟩
      rw [hxe]
      calc
        ‖∫ y, Kπ x y * f y ∂ν‖ₑ
          ≤ ∫⁻ y, ‖Kπ x y * f y‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y, ‖Kπ x y‖ₑ * ‖f y‖ₑ ∂ν := by simp_rw [enorm_mul]
    calc
      eLpNorm (C_op f) (ENNReal.ofReal q₀) μ
        ≤ eLpNorm (fun x => ∫⁻ y, ‖Kπ x y‖ₑ * ‖f y‖ₑ ∂ν) (ENNReal.ofReal q₀) μ :=
          eLpNorm_mono_enorm_ae (hpt.mono fun x hx => by simpa [ennreal_enorm_self] using hx)
      _ ≤ M₀ * eLpNorm (fun y => ‖f y‖ₑ) 2 ν := hgain_enorm _ (Lp.aestronglyMeasurable f).enorm
      _ = M₀ * eLpNorm f 2 ν := by rw [eLpNorm_enorm]
  -- Restrict C_op to centered L²₀(ν) = (ℝ ∙ 1)ᗮ and invoke strict_centered_contraction_lt_one
  let unitV : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  let H₀' : Submodule ℝ (Lp ℝ 2 ν) := (ℝ ∙ unitV)ᗮ
  let B : H₀' →L[ℝ] Lp ℝ 2 μ := C_op.comp H₀'.subtypeL
  have hB_lt : ‖B‖ < 1 :=
    strict_centered_contraction_lt_one hKπ_nn hKπ_pos_prod C_op hC_norm hC_rep hC_compact
  -- Deduce complex centered contraction bound with c₀ = ‖B‖ ∈ [0, 1)
  refine ⟨‖B‖, ⟨norm_nonneg B, hB_lt⟩, ?_⟩
  intro u v hu_m hv_m hu_unit hv_unit ubar vbar
  -- Real and imaginary centered components
  let hr : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (u x - ubar).re
  let hi : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (u x - ubar).im
  let kr : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (v y - vbar).re
  let ki : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (v y - vbar).im
  have hubar_le : ‖ubar‖ ≤ 1 := by
    dsimp only [ubar]
    calc
      ‖∫ x, u x * ((F x ^ e.p : ℝ) : ℂ)‖
        ≤ ∫ x, ‖u x * ((F x ^ e.p : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ x, F₀ x ^ e.p := by
          refine integral_congr_ae (hF₀_ae.symm.mono fun x hx => ?_)
          dsimp only at hx ⊢
          rw [norm_mul, hu_unit x, one_mul, Complex.norm_real, hx,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos (hF₀_pos x) _).le]
      _ = 1 := hFp_one
  have hvbar_le : ‖vbar‖ ≤ 1 := by
    dsimp only [vbar]
    calc
      ‖∫ y, v y * ((G y ^ e.q : ℝ) : ℂ)‖
        ≤ ∫ y, ‖v y * ((G y ^ e.q : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ y, G₀ y ^ e.q := by
          refine integral_congr_ae (hG₀_ae.symm.mono fun y hy => ?_)
          dsimp only at hy ⊢
          rw [norm_mul, hv_unit y, one_mul, Complex.norm_real, hy,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos (hG₀_pos y) _).le]
      _ = 1 := hGq_one
  have hhr_m : MemLp hr 2 μ :=
    MemLp.of_bound ((Complex.reCLM.continuous.comp_aestronglyMeasurable
      (hu_m.sub aestronglyMeasurable_const)).mono_ac hμ_ac)
      2 (ae_of_all _ fun x => by
        have h1 : |hr x| ≤ ‖u x - ubar‖ := Complex.abs_re_le_norm _
        have h2 : ‖u x - ubar‖ ≤ ‖u x‖ + ‖ubar‖ := norm_sub_le _ _
        rw [Real.norm_eq_abs]; linarith [hu_unit x])
  have hhi_m : MemLp hi 2 μ :=
    MemLp.of_bound ((Complex.imCLM.continuous.comp_aestronglyMeasurable
      (hu_m.sub aestronglyMeasurable_const)).mono_ac hμ_ac)
      2 (ae_of_all _ fun x => by
        have h1 : |hi x| ≤ ‖u x - ubar‖ := Complex.abs_im_le_norm _
        have h2 : ‖u x - ubar‖ ≤ ‖u x‖ + ‖ubar‖ := norm_sub_le _ _
        rw [Real.norm_eq_abs]; linarith [hu_unit x])
  have hkr_m : MemLp kr 2 ν :=
    MemLp.of_bound ((Complex.reCLM.continuous.comp_aestronglyMeasurable
      (hv_m.sub aestronglyMeasurable_const)).mono_ac hν_ac)
      2 (ae_of_all _ fun y => by
        have h1 : |kr y| ≤ ‖v y - vbar‖ := Complex.abs_re_le_norm _
        have h2 : ‖v y - vbar‖ ≤ ‖v y‖ + ‖vbar‖ := norm_sub_le _ _
        rw [Real.norm_eq_abs]; linarith [hv_unit y])
  have hki_m : MemLp ki 2 ν :=
    MemLp.of_bound ((Complex.imCLM.continuous.comp_aestronglyMeasurable
      (hv_m.sub aestronglyMeasurable_const)).mono_ac hν_ac)
      2 (ae_of_all _ fun y => by
        have h1 : |ki y| ≤ ‖v y - vbar‖ := Complex.abs_im_le_norm _
        have h2 : ‖v y - vbar‖ ≤ ‖v y‖ + ‖vbar‖ := norm_sub_le _ _
        rw [Real.norm_eq_abs]; linarith [hv_unit y])
  -- Centeredness of kr, ki in L²(ν)
  have hν_int_eq : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∫ y, f y ∂ν) = ∫ y, f y * G₀ y ^ e.q := fun f => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwν_m.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [wν]
    rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (hG₀_pos y) _).le, smul_eq_mul, mul_comm]
  have hμ_int_eq : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∫ x, f x ∂μ) = ∫ x, f x * F₀ x ^ e.p := fun f => by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwμ_m.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [wμ]
    rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (hF₀_pos x) _).le, smul_eq_mul, mul_comm]
  have hvG_int : Integrable (fun y => v y * ((G y ^ e.q : ℝ) : ℂ)) volume := by
    have h1 : Integrable (fun y => G₀ y ^ e.q) volume := hGq_int
    refine h1.mono' (hv_m.mul
      (aemeasurable_ofReal_comp (hGext.1.2.1.1.aemeasurable.pow_const e.q)).aestronglyMeasurable) ?_
    filter_upwards [hG₀_ae] with y hy
    rw [norm_mul, hv_unit y, one_mul, Complex.norm_real, ← hy,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (hG₀_pos y) _).le]
  have hkr_cent : (∫ y, kr y ∂ν) = 0 := by
    rw [hν_int_eq]
    have h1 : (∫ y, (v y - vbar).re * G₀ y ^ e.q) =
        (∫ y, (v y * ((G y ^ e.q : ℝ) : ℂ)).re) - vbar.re * (∫ y, G₀ y ^ e.q) := by
      have hi1 : Integrable (fun y => (v y * ((G y ^ e.q : ℝ) : ℂ)).re) volume :=
        Complex.reCLM.integrable_comp hvG_int
      have hi2 : Integrable (fun y => vbar.re * G₀ y ^ e.q) volume := hGq_int.const_mul _
      rw [← integral_const_mul, ← integral_sub hi1 hi2]
      refine integral_congr_ae (hG₀_ae.mono fun y hy => ?_)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hy]
      ring
    have h2 : (∫ y, (v y * ((G y ^ e.q : ℝ) : ℂ)).re) = vbar.re := by
      have hc := ContinuousLinearMap.integral_comp_comm Complex.reCLM hvG_int
      simpa [Complex.reCLM_apply, vbar] using hc
    rw [h1, h2, hGq_one, mul_one, sub_self]
  have hki_cent : (∫ y, ki y ∂ν) = 0 := by
    rw [hν_int_eq]
    have h1 : (∫ y, (v y - vbar).im * G₀ y ^ e.q) =
        (∫ y, (v y * ((G y ^ e.q : ℝ) : ℂ)).im) - vbar.im * (∫ y, G₀ y ^ e.q) := by
      have hi1 : Integrable (fun y => (v y * ((G y ^ e.q : ℝ) : ℂ)).im) volume :=
        Complex.imCLM.integrable_comp hvG_int
      have hi2 : Integrable (fun y => vbar.im * G₀ y ^ e.q) volume := hGq_int.const_mul _
      rw [← integral_const_mul, ← integral_sub hi1 hi2]
      refine integral_congr_ae (hG₀_ae.mono fun y hy => ?_)
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, hy]
      ring
    have h2 : (∫ y, (v y * ((G y ^ e.q : ℝ) : ℂ)).im) = vbar.im := by
      have hc := ContinuousLinearMap.integral_comp_comm Complex.imCLM hvG_int
      simpa [Complex.imCLM_apply, vbar] using hc
    rw [h1, h2, hGq_one, mul_one, sub_self]
  have mem_H0 : ∀ {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : MemLp k 2 ν),
      (∫ y, k y ∂ν) = 0 → hk.toLp k ∈ H₀' := by
    intro k hk h0
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, L2.inner_def]
    have h1 : (fun y => inner ℝ (hk.toLp k y) (unitV y)) =ᵐ[ν] k := by
      filter_upwards [hk.coeFn_toLp, (memLp_const (1 : ℝ)).coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, conj_trivial, one_mul]
    rw [integral_congr_ae h1, h0]
  -- Evaluate the two inner products ⟨h_re, C_op k_re⟩ and ⟨h_im, C_op k_im⟩
  have hinner_eval : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ} {k : EuclideanSpace ℝ (Fin n) → ℝ}
      (hh : MemLp h 2 μ) (hk : MemLp k 2 ν),
      (∀ x, |h x| ≤ 2) → (∀ y, |k y| ≤ 2) →
      ⟪hh.toLp h, C_op (hk.toLp k)⟫ =
        (1 / C_s) * ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (h z.1 * k z.2) ∂volume.prod volume := by
    intro h k hh hk hhb hkb
    have hL2 : ⟪hh.toLp h, C_op (hk.toLp k)⟫ =
        ∫ x, (∫ y, Kπ x y * (h x * k y) ∂ν) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, hC_rep (hk.toLp k)] with x hx ⟨_, hcx⟩
      rw [hx, hcx, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
      refine integral_congr_ae (hk.coeFn_toLp.mono fun y hy => ?_)
      dsimp only at hy ⊢; rw [hy]; ring
    have hprod_vol_int : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          (1 / C_s) * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (h z.1 * k z.2)))
        (volume.prod volume) := by
      have hFG_int := swProd_real_integrable_of_memLp e hGext.1.1 hGext.1.2.1
      refine ((hFG_int.norm.const_mul 4).const_mul (1 / C_s)).mono'
        (aestronglyMeasurable_const.mul
          (hFG_int.1.mul ((hh.1.mono_ac hvol_ac_μ).comp_fst.mul (hk.1.mono_ac hvol_ac_ν).comp_snd)))
        (ae_of_all _ fun z => ?_)
      have h4 : ‖h z.1 * k z.2‖ ≤ 4 := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul (hhb z.1) (hkb z.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      calc
        ‖(1 / C_s) * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (h z.1 * k z.2))‖
          = (1 / C_s) * (‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖h z.1 * k z.2‖) := by
              rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / C_s), norm_mul]
        _ ≤ (1 / C_s) * (‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) (by positivity)
        _ = (1 / C_s) * (4 * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖) := by ring
    have hpt_ae : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        Kπ z.1 z.2 * (h z.1 * k z.2) * G₀ z.2 ^ e.q * F₀ z.1 ^ e.p) =ᵐ[volume.prod volume]
        fun z => (1 / C_s) * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (h z.1 * k z.2)) := by
      have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hF₀_ae
      have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG₀_ae
      filter_upwards [h1, h2] with z hzx hzy
      dsimp only [Kπ]
      rw [← hzx, ← hzy]
      have hFp_split : F₀ z.1 ^ e.p = F₀ z.1 ^ (e.p - 1) * F₀ z.1 := by
        rw [← Real.rpow_add_one (hF₀_pos z.1).ne', sub_add_cancel]
      have hGq_split : G₀ z.2 ^ e.q = G₀ z.2 ^ (e.q - 1) * G₀ z.2 := by
        rw [← Real.rpow_add_one (hG₀_pos z.2).ne', sub_add_cancel]
      have h1' : F₀ z.1 ^ (e.p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hF₀_pos z.1) _).ne'
      have h2' : G₀ z.2 ^ (e.q - 1) ≠ 0 := (Real.rpow_pos_of_pos (hG₀_pos z.2) _).ne'
      rw [hFp_split, hGq_split]
      field_simp [hC_pos.ne', h1', h2']
    have hprod_Kπ_vol : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          Kπ z.1 z.2 * (h z.1 * k z.2) * G₀ z.2 ^ e.q * F₀ z.1 ^ e.p) (volume.prod volume) :=
      hprod_vol_int.congr hpt_ae.symm
    rw [hL2]
    simp_rw [hν_int_eq]
    rw [hμ_int_eq]
    have hpull : (fun x => (∫ y, Kπ x y * (h x * k y) * G₀ y ^ e.q) * F₀ x ^ e.p) =
        fun x => ∫ y, Kπ x y * (h x * k y) * G₀ y ^ e.q * F₀ x ^ e.p := by
      funext x
      rw [← integral_mul_const]
    rw [hpull, ← integral_prod _ hprod_Kπ_vol, integral_congr_ae hpt_ae, integral_const_mul]
  have hhr_bd : ∀ x, |hr x| ≤ 2 := fun x =>
    (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hu_unit x]))
  have hhi_bd : ∀ x, |hi x| ≤ 2 := fun x =>
    (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hu_unit x]))
  have hkr_bd : ∀ y, |kr y| ≤ 2 := fun y =>
    (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hv_unit y]))
  have hki_bd : ∀ y, |ki y| ≤ 2 := fun y =>
    (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith [hv_unit y]))
  have hint_prod_re : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (hr z.1 * kr z.2)) (volume.prod volume) := by
    have hFG_int := swProd_real_integrable_of_memLp e hGext.1.1 hGext.1.2.1
    refine (hFG_int.norm.const_mul 4).mono'
      ((hFG_int.1).mul ((hhr_m.1.mono_ac hvol_ac_μ).comp_fst.mul (hkr_m.1.mono_ac hvol_ac_ν).comp_snd))
      (ae_of_all _ fun z => ?_)
    have h4 : ‖hr z.1 * kr z.2‖ ≤ 4 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hhr_bd z.1) (hkr_bd z.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    calc
      ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (hr z.1 * kr z.2)‖
        = ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖hr z.1 * kr z.2‖ := norm_mul _ _
      _ ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * 4 :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = 4 * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
  have hint_prod_im : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (hi z.1 * ki z.2)) (volume.prod volume) := by
    have hFG_int := swProd_real_integrable_of_memLp e hGext.1.1 hGext.1.2.1
    refine (hFG_int.norm.const_mul 4).mono'
      ((hFG_int.1).mul ((hhi_m.1.mono_ac hvol_ac_μ).comp_fst.mul (hki_m.1.mono_ac hvol_ac_ν).comp_snd))
      (ae_of_all _ fun z => ?_)
    have h4 : ‖hi z.1 * ki z.2‖ ≤ 4 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hhi_bd z.1) (hki_bd z.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    calc
      ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (hi z.1 * ki z.2)‖
        = ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖hi z.1 * ki z.2‖ := norm_mul _ _
      _ ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * 4 :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = 4 * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
  have hsplit : (1 / C_s) *
      (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((u z.1 - ubar) * star (v z.2 - vbar)).re ∂volume.prod volume) =
      ⟪hhr_m.toLp hr, B ⟨hkr_m.toLp kr, mem_H0 hkr_m hkr_cent⟩⟫ +
        ⟪hhi_m.toLp hi, B ⟨hki_m.toLp ki, mem_H0 hki_m hki_cent⟩⟫ := by
    change _ = ⟪hhr_m.toLp hr, C_op (hkr_m.toLp kr)⟫ + ⟪hhi_m.toLp hi, C_op (hki_m.toLp ki)⟫
    rw [hinner_eval hhr_m hkr_m hhr_bd hkr_bd, hinner_eval hhi_m hki_m hhi_bd hki_bd,
      ← mul_add, ← integral_add hint_prod_re hint_prod_im]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [hr, hi, kr, ki]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  -- Norms squared in L²(μ) and L²(ν)
  have hsq_u : ‖hhr_m.toLp hr‖ ^ 2 + ‖hhi_m.toLp hi‖ ^ 2 =
      ∫ x, ‖u x - ubar‖ ^ 2 * F x ^ e.p := by
    have hhr2 : (fun x => (hhr_m.toLp hr) x ^ 2) =ᵐ[μ] fun x => hr x ^ 2 :=
      hhr_m.coeFn_toLp.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
    have hhi2 : (fun x => (hhi_m.toLp hi) x ^ 2) =ᵐ[μ] fun x => hi x ^ 2 :=
      hhi_m.coeFn_toLp.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
    rw [l2_sq_norm, l2_sq_norm, integral_congr_ae hhr2, integral_congr_ae hhi2,
      hμ_int_eq, hμ_int_eq]
    have hi1 : Integrable (fun x => hr x ^ 2 * F₀ x ^ e.p) volume := by
      refine (hFp_int.const_mul 4).mono'
        (((hhr_m.1.mono_ac hvol_ac_μ).pow 2).mul (hF₀_m.pow_const e.p).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_pos_of_pos (hF₀_pos x) _).le]
      have hsq4 : hr x ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hhr_bd x) 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq4 (Real.rpow_pos_of_pos (hF₀_pos x) e.p).le
    have hi2 : Integrable (fun x => hi x ^ 2 * F₀ x ^ e.p) volume := by
      refine (hFp_int.const_mul 4).mono'
        (((hhi_m.1.mono_ac hvol_ac_μ).pow 2).mul (hF₀_m.pow_const e.p).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_pos_of_pos (hF₀_pos x) _).le]
      have hsq4 : hi x ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hhi_bd x) 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq4 (Real.rpow_pos_of_pos (hF₀_pos x) e.p).le
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (hF₀_ae.mono fun x hx => ?_)
    dsimp only at hx ⊢
    rw [← hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp only [hr, hi]; ring
  have hsq_v : ‖hkr_m.toLp kr‖ ^ 2 + ‖hki_m.toLp ki‖ ^ 2 =
      ∫ y, ‖v y - vbar‖ ^ 2 * G y ^ e.q := by
    have hkr2 : (fun y => (hkr_m.toLp kr) y ^ 2) =ᵐ[ν] fun y => kr y ^ 2 :=
      hkr_m.coeFn_toLp.mono fun y hy => by dsimp only at hy ⊢; rw [hy]
    have hki2 : (fun y => (hki_m.toLp ki) y ^ 2) =ᵐ[ν] fun y => ki y ^ 2 :=
      hki_m.coeFn_toLp.mono fun y hy => by dsimp only at hy ⊢; rw [hy]
    rw [l2_sq_norm, l2_sq_norm, integral_congr_ae hkr2, integral_congr_ae hki2,
      hν_int_eq, hν_int_eq]
    have hi1 : Integrable (fun y => kr y ^ 2 * G₀ y ^ e.q) volume := by
      refine (hGq_int.const_mul 4).mono'
        (((hkr_m.1.mono_ac hvol_ac_ν).pow 2).mul (hG₀_m.pow_const e.q).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_pos_of_pos (hG₀_pos y) _).le]
      have hsq4 : kr y ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hkr_bd y) 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq4 (Real.rpow_pos_of_pos (hG₀_pos y) e.q).le
    have hi2 : Integrable (fun y => ki y ^ 2 * G₀ y ^ e.q) volume := by
      refine (hGq_int.const_mul 4).mono'
        (((hki_m.1.mono_ac hvol_ac_ν).pow 2).mul (hG₀_m.pow_const e.q).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_pos_of_pos (hG₀_pos y) _).le]
      have hsq4 : ki y ^ 2 ≤ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hki_bd y) 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hsq4 (Real.rpow_pos_of_pos (hG₀_pos y) e.q).le
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (hG₀_ae.mono fun y hy => ?_)
    dsimp only at hy ⊢
    rw [← hy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp only [kr, ki]; ring
  -- Combine via Cauchy–Schwarz in ℝ²
  rw [hsplit, ← hsq_u, ← hsq_v]
  have hb1 : ⟪hhr_m.toLp hr, B ⟨hkr_m.toLp kr, mem_H0 hkr_m hkr_cent⟩⟫ ≤
      ‖B‖ * ‖hhr_m.toLp hr‖ * ‖hkr_m.toLp kr‖ := by
    calc
      ⟪hhr_m.toLp hr, B ⟨hkr_m.toLp kr, mem_H0 hkr_m hkr_cent⟩⟫
        ≤ ‖hhr_m.toLp hr‖ * ‖B ⟨hkr_m.toLp kr, mem_H0 hkr_m hkr_cent⟩‖ := real_inner_le_norm _ _
      _ ≤ ‖hhr_m.toLp hr‖ * (‖B‖ * ‖hkr_m.toLp kr‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * ‖hhr_m.toLp hr‖ * ‖hkr_m.toLp kr‖ := by ring
  have hb2 : ⟪hhi_m.toLp hi, B ⟨hki_m.toLp ki, mem_H0 hki_m hki_cent⟩⟫ ≤
      ‖B‖ * ‖hhi_m.toLp hi‖ * ‖hki_m.toLp ki‖ := by
    calc
      ⟪hhi_m.toLp hi, B ⟨hki_m.toLp ki, mem_H0 hki_m hki_cent⟩⟫
        ≤ ‖hhi_m.toLp hi‖ * ‖B ⟨hki_m.toLp ki, mem_H0 hki_m hki_cent⟩‖ := real_inner_le_norm _ _
      _ ≤ ‖hhi_m.toLp hi‖ * (‖B‖ * ‖hki_m.toLp ki‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * ‖hhi_m.toLp hi‖ * ‖hki_m.toLp ki‖ := by ring
  have hcs : ‖hhr_m.toLp hr‖ * ‖hkr_m.toLp kr‖ + ‖hhi_m.toLp hi‖ * ‖hki_m.toLp ki‖ ≤
      Real.sqrt ((‖hhr_m.toLp hr‖ ^ 2 + ‖hhi_m.toLp hi‖ ^ 2) *
                 (‖hkr_m.toLp kr‖ ^ 2 + ‖hki_m.toLp ki‖ ^ 2)) := by
    have hnn : 0 ≤ ‖hhr_m.toLp hr‖ * ‖hkr_m.toLp kr‖ + ‖hhi_m.toLp hi‖ * ‖hki_m.toLp ki‖ := by
      positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith only [sq_nonneg (‖hhr_m.toLp hr‖ * ‖hki_m.toLp ki‖ - ‖hhi_m.toLp hi‖ * ‖hkr_m.toLp kr‖)]
  calc
    ⟪hhr_m.toLp hr, B ⟨hkr_m.toLp kr, mem_H0 hkr_m hkr_cent⟩⟫ +
        ⟪hhi_m.toLp hi, B ⟨hki_m.toLp ki, mem_H0 hki_m hki_cent⟩⟫
      ≤ ‖B‖ * (‖hhr_m.toLp hr‖ * ‖hkr_m.toLp kr‖ + ‖hhi_m.toLp hi‖ * ‖hki_m.toLp ki‖) := by
        linarith
    _ ≤ ‖B‖ * Real.sqrt ((‖hhr_m.toLp hr‖ ^ 2 + ‖hhi_m.toLp hi‖ ^ 2) *
                          (‖hkr_m.toLp kr‖ ^ 2 + ‖hki_m.toLp ki‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (norm_nonneg B)

/-- **Orbit Invariance of Coupling Contraction:**
If `(F, G)` lies in the normalized geometric orbit `SameNormalizedOrbit` of nonnegative `(F₀, G₀)`,
then the exact same contraction constant `c₀ ∈ [0, 1)` holds at `(F, G)`. -/
theorem couplingContraction_of_orbit {n : ℕ} (e : BareExponents n)
    {F₀ G₀ F G : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hF₀_nn : ∀ᵐ x, 0 ≤ F₀ x) (hG₀_nn : ∀ᵐ y, 0 ≤ G₀ y)
    (horb : SameNormalizedOrbit e F₀ G₀ F G)
    (hc : CouplingContraction e F₀ G₀ c₀) :
    CouplingContraction e F G c₀ := by
  obtain ⟨lam, x₀, hlam, hx₀, hF, hG⟩ := horb
  refine ⟨hc.1, ?_⟩
  intro u v hu_m hv_m hu_unit hv_unit ubar vbar
  let Φinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => lam⁻¹ • z + x₀
  let u₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun z => u (Φinv z)
  let v₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun w => v (Φinv w)
  have hΦ_qmp : Measure.QuasiMeasurePreserving Φinv volume volume :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (inv_pos.mpr hlam).ne')
  have hu₀_m : AEStronglyMeasurable u₀ volume := hu_m.comp_quasiMeasurePreserving hΦ_qmp
  have hv₀_m : AEStronglyMeasurable v₀ volume := hv_m.comp_quasiMeasurePreserving hΦ_qmp
  have hu₀_unit : ∀ z, ‖u₀ z‖ = 1 := fun z => hu_unit (Φinv z)
  have hv₀_unit : ∀ w, ‖v₀ w‖ = 1 := fun w => hv_unit (Φinv w)
  have hΦ_inv : ∀ x, Φinv (lam • (x - x₀)) = x := fun x => by
    dsimp only [Φinv]
    rw [inv_smul_smul₀ hlam.ne', sub_add_cancel]
  have hcov : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : EuclideanSpace ℝ (Fin n) → E),
      (∫ x, (lam ^ n : ℝ) • f (lam • (x - x₀))) = ∫ z, f z := by
    intro E _ _ f
    rw [integral_smul, integral_sub_right_eq_self (fun y => f (lam • y)) x₀,
      Measure.integral_comp_smul_of_nonneg (hR := hlam.le)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) f lam,
      finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_pos hlam n).ne', one_smul]
  have hFp_ae : ∀ᵐ x, F x ^ e.p = lam ^ n * F₀ (lam • (x - x₀)) ^ e.p := by
    filter_upwards [hF, ae_comp_affine hlam x₀ hF₀_nn] with x hx hnn
    rw [hx, Real.mul_rpow (Real.rpow_nonneg hlam.le _) hnn, ← Real.rpow_mul hlam.le,
      div_mul_cancel₀ _ e.p_pos.ne', Real.rpow_natCast]
  have hGq_ae : ∀ᵐ y, G y ^ e.q = lam ^ n * G₀ (lam • (y - x₀)) ^ e.q := by
    filter_upwards [hG, ae_comp_affine hlam x₀ hG₀_nn] with y hy hnn
    rw [hy, Real.mul_rpow (Real.rpow_nonneg hlam.le _) hnn, ← Real.rpow_mul hlam.le,
      div_mul_cancel₀ _ e.q_pos.ne', Real.rpow_natCast]
  have hubar_eq : ubar = ∫ z, u₀ z * ((F₀ z ^ e.p : ℝ) : ℂ) := by
    dsimp only [ubar]
    rw [← hcov (fun z => u₀ z * ((F₀ z ^ e.p : ℝ) : ℂ))]
    refine integral_congr_ae (hFp_ae.mono fun x hx => ?_)
    dsimp only [u₀]
    rw [hΦ_inv, hx, Complex.real_smul]
    push_cast; ring
  have hvbar_eq : vbar = ∫ w, v₀ w * ((G₀ w ^ e.q : ℝ) : ℂ) := by
    dsimp only [vbar]
    rw [← hcov (fun w => v₀ w * ((G₀ w ^ e.q : ℝ) : ℂ))]
    refine integral_congr_ae (hGq_ae.mono fun y hy => ?_)
    dsimp only [v₀]
    rw [hΦ_inv, hy, Complex.real_smul]
    push_cast; ring
  have hvar_u : (∫ x, ‖u x - ubar‖ ^ 2 * F x ^ e.p) =
      ∫ z, ‖u₀ z - ubar‖ ^ 2 * F₀ z ^ e.p := by
    rw [← hcov (fun z => ‖u₀ z - ubar‖ ^ 2 * F₀ z ^ e.p)]
    refine integral_congr_ae (hFp_ae.mono fun x hx => ?_)
    dsimp only [u₀]
    rw [hΦ_inv, hx, smul_eq_mul]; ring
  have hvar_v : (∫ y, ‖v y - vbar‖ ^ 2 * G y ^ e.q) =
      ∫ w, ‖v₀ w - vbar‖ ^ 2 * G₀ w ^ e.q := by
    rw [← hcov (fun w => ‖v₀ w - vbar‖ ^ 2 * G₀ w ^ e.q)]
    refine integral_congr_ae (hGq_ae.mono fun y hy => ?_)
    dsimp only [v₀]
    rw [hΦ_inv, hy, smul_eq_mul]; ring
  -- Kernel scaling identity: swKernel x y = lam^(n - α + β + γ) * swKernel (Φ x) (Φ y)
  have hker_scale : ∀ x y : EuclideanSpace ℝ (Fin n),
      swKernel n e.α e.β e.γ x y =
        lam ^ ((n : ℝ) - e.α + e.β + e.γ) *
          swKernel n e.α e.β e.γ (lam • (x - x₀)) (lam • (y - x₀)) := by
    intro x y
    have hdiff : lam • (x - x₀) - lam • (y - x₀) = lam • (x - y) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have h1 : ‖lam • (x - x₀) - lam • (y - x₀)‖ ^ (-(n : ℝ) + e.α) =
        lam ^ (-(n : ℝ) + e.α) * ‖x - y‖ ^ (-(n : ℝ) + e.α) := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hlam.le,
        Real.mul_rpow hlam.le (norm_nonneg _)]
    have h2 : ‖lam • (x - x₀)‖ ^ (-e.β) = lam ^ (-e.β) * ‖x‖ ^ (-e.β) := by
      by_cases hβ0 : e.β = 0
      · simp [hβ0]
      · have hβp : 0 < e.β := lt_of_le_of_ne e.hβ (Ne.symm hβ0)
        have hx0 : x₀ = 0 := hx₀ (by linarith [e.hγ])
        rw [hx0, sub_zero, norm_smul, Real.norm_of_nonneg hlam.le,
          Real.mul_rpow hlam.le (norm_nonneg _)]
    have h3 : ‖lam • (y - x₀)‖ ^ (-e.γ) = lam ^ (-e.γ) * ‖y‖ ^ (-e.γ) := by
      by_cases hγ0 : e.γ = 0
      · simp [hγ0]
      · have hγp : 0 < e.γ := lt_of_le_of_ne e.hγ (Ne.symm hγ0)
        have hx0 : x₀ = 0 := hx₀ (by linarith [e.hβ])
        rw [hx0, sub_zero, norm_smul, Real.norm_of_nonneg hlam.le,
          Real.mul_rpow hlam.le (norm_nonneg _)]
    unfold swKernel
    rw [h1, h2, h3]
    have hcancel : lam ^ ((n : ℝ) - e.α + e.β + e.γ) *
        (lam ^ (-e.β) * lam ^ (-(n : ℝ) + e.α) * lam ^ (-e.γ)) = 1 := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
      have : ((n : ℝ) - e.α + e.β + e.γ) + (-e.β) + (-(n : ℝ) + e.α) + (-e.γ) = 0 := by ring
      rw [show (n : ℝ) - e.α + e.β + e.γ + (-e.β + (-(n : ℝ) + e.α) + -e.γ) = 0 by ring,
        Real.rpow_zero]
    calc
      ‖x‖ ^ (-e.β) * ‖x - y‖ ^ (-(n : ℝ) + e.α) * ‖y‖ ^ (-e.γ)
        = (lam ^ ((n : ℝ) - e.α + e.β + e.γ) *
            (lam ^ (-e.β) * lam ^ (-(n : ℝ) + e.α) * lam ^ (-e.γ))) *
            (‖x‖ ^ (-e.β) * ‖x - y‖ ^ (-(n : ℝ) + e.α) * ‖y‖ ^ (-e.γ)) := by
          rw [hcancel, one_mul]
      _ = _ := by ring
  -- Product integral change of variables on ℝⁿ × ℝⁿ
  have hprod_eq :
      (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((u z.1 - ubar) * star (v z.2 - vbar)).re ∂volume.prod volume) =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        F₀ z.1 * G₀ z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((u₀ z.1 - ubar) * star (v₀ z.2 - vbar)).re ∂volume.prod volume := by
    let Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
      F₀ z.1 * G₀ z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
        ((u₀ z.1 - ubar) * star (v₀ z.2 - vbar)).re
    let e2 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      { toFun := Prod.map (fun x => lam • (x - x₀)) (fun x => lam • (x - x₀))
        invFun := Prod.map Φinv Φinv
        left_inv := fun z => Prod.ext (hΦ_inv z.1) (hΦ_inv z.2)
        right_inv := fun z => Prod.ext
          (by dsimp only [Prod.map, Φinv]; rw [add_sub_cancel_right, smul_inv_smul₀ hlam.ne'])
          (by dsimp only [Prod.map, Φinv]; rw [add_sub_cancel_right, smul_inv_smul₀ hlam.ne'])
        measurable_toFun :=
          ((measurable_const_smul lam).comp (measurable_sub_const x₀)).prodMap
            ((measurable_const_smul lam).comp (measurable_sub_const x₀))
        measurable_invFun :=
          ((measurable_add_const x₀).comp (measurable_const_smul lam⁻¹)).prodMap
            ((measurable_add_const x₀).comp (measurable_const_smul lam⁻¹)) }
    have hmap1 : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => lam • (x - x₀)) volume =
        ENNReal.ofReal |(lam ^ n)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      change Measure.map ((fun y : EuclideanSpace ℝ (Fin n) => lam • y) ∘ (fun x => x - x₀)) volume = _
      rw [← Measure.map_map (measurable_const_smul lam) (measurable_sub_const x₀),
        (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀).map_eq,
        Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hlam.ne',
        finrank_euclideanSpace_fin]
    have hmap2 : Measure.map e2 (volume.prod volume) =
        ENNReal.ofReal (lam ^ (2 * n))⁻¹ • (volume.prod volume) := by
      change Measure.map (Prod.map (fun x => lam • (x - x₀)) (fun x => lam • (x - x₀)))
        (volume.prod volume) = _
      have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) => lam • (x - x₀)) :=
        (measurable_const_smul lam).comp (measurable_sub_const x₀)
      rw [← Measure.map_prod_map volume volume hm1 hm1, hmap1,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hlam.le n)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hlam.le n)),
        ← mul_inv, ← pow_add, ← two_mul]
    have hcov2 : (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        lam ^ (2 * n) * Ψ (lam • (z - (x₀, x₀))) ∂volume.prod volume) =
        ∫ z, Ψ z ∂volume.prod volume := by
      have he2_eq : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          lam • (z - (x₀, x₀)) = e2 z := fun z => rfl
      simp_rw [he2_eq]
      rw [integral_const_mul, ← integral_map_equiv e2 Ψ, hmap2,
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hlam.le _)),
        smul_eq_mul, mul_inv_cancel_left₀ (pow_pos hlam (2 * n)).ne']
    rw [← hcov2]
    have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hF
    have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with z hzx hzy
    dsimp only [Ψ, u₀, v₀]
    change F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
        ((u z.1 - ubar) * star (v z.2 - vbar)).re =
      lam ^ (2 * n) * (F₀ (lam • (z.1 - x₀)) * G₀ (lam • (z.2 - x₀)) *
        swKernel n e.α e.β e.γ (lam • (z.1 - x₀)) (lam • (z.2 - x₀)) *
        ((u (Φinv (lam • (z.1 - x₀))) - ubar) * star (v (Φinv (lam • (z.2 - x₀))) - vbar)).re)
    rw [hΦ_inv, hΦ_inv, hzx, hzy, hker_scale z.1 z.2]
    have hexp : lam ^ ((n : ℝ) / e.p) * lam ^ ((n : ℝ) / e.q) *
        lam ^ ((n : ℝ) - e.α + e.β + e.γ) = lam ^ (2 * n) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_natCast]
      congr 1
      have hcrit := congrArg (· * (n : ℝ)) e.hcrit
      have hn0 : (n : ℝ) ≠ 0 := e.dim_pos.ne'
      push_cast
      field_simp [hn0] at hcrit ⊢
      linarith
    calc
      lam ^ ((n : ℝ) / e.p) * F₀ (lam • (z.1 - x₀)) *
          (lam ^ ((n : ℝ) / e.q) * G₀ (lam • (z.2 - x₀))) *
          (lam ^ ((n : ℝ) - e.α + e.β + e.γ) *
            swKernel n e.α e.β e.γ (lam • (z.1 - x₀)) (lam • (z.2 - x₀))) *
          ((u z.1 - ubar) * star (v z.2 - vbar)).re
        = (lam ^ ((n : ℝ) / e.p) * lam ^ ((n : ℝ) / e.q) *
            lam ^ ((n : ℝ) - e.α + e.β + e.γ)) *
          (F₀ (lam • (z.1 - x₀)) * G₀ (lam • (z.2 - x₀)) *
            swKernel n e.α e.β e.γ (lam • (z.1 - x₀)) (lam • (z.2 - x₀)) *
            ((u z.1 - ubar) * star (v z.2 - vbar)).re) := by ring
      _ = _ := by rw [hexp]
  rw [hprod_eq, hvar_u, hvar_v, hubar_eq, hvbar_eq]
  exact hc.2 u₀ v₀ hu₀_m hv₀_m hu₀_unit hv₀_unit

/-! ## Section 4: Quantitative Phase-Deficit Decomposition & Bianchi–Egnell Transfer (`ℂ`, `ℝ`) -/

/-- Squared `L² ⊕ L²` Mazur distance from complex `(f, g)` to the complex-rotated bare
optimizer manifold `{ (u • F, v • G) | IsBareExtremal e F G, ‖u‖ = 1, ‖v‖ = 1 }`. -/
def complexMazurDistSq {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
    IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    d = HlsLean.Stability.mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
        HlsLean.Stability.mazurDistSq volume e.q g (fun y => v * (G y : ℂ))}

/-- Optimal-power `L^p × L^q` distance from complex `(f, g)` to the complex-rotated bare
optimizer manifold. -/
def complexLpPowerDist {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
    IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    d = HlsLean.Global.powerCost volume e.p e.q f g
      (fun x => u * (F x : ℂ), fun y => v * (G y : ℂ))}

/-- Squared `L² ⊕ L²` Mazur distance from signed real `(f, g)` to the sign-flipped bare
optimizer manifold `{ (s₁ • F, s₂ • G) | IsBareExtremal e F G, s₁, s₂ ∈ {-1, 1} }`. -/
def signedRealMazurDistSq {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s₁ s₂ : ℝ),
    IsBareExtremal e F G ∧ s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
    d = HlsLean.Stability.mazurDistSq volume e.p f (fun x => s₁ * F x) +
        HlsLean.Stability.mazurDistSq volume e.q g (fun y => s₂ * G y)}

/-- Optimal-power `L^p × L^q` distance from signed real `(f, g)` to the sign-flipped bare
optimizer manifold. -/
def signedRealLpPowerDist {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s₁ s₂ : ℝ),
    IsBareExtremal e F G ∧ s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
    d = HlsLean.Global.powerCost volume e.p e.q f g
      (fun x => s₁ * F x, fun y => s₂ * G y)}

/-- **Exact Phase-Deficit Decomposition:**
`1 - ‖ℐ_ℂ(f, g)‖ / C_♯ = (1 - ℐ(|f|, |g|) / C_♯) + (ℐ(|f|, |g|) - ‖ℐ_ℂ(f, g)‖) / C_♯`,
with both summands nonnegative for unit pairs `(f, g) ∈ L^p(ℂ) × L^q(ℂ)`. -/
theorem complex_deficit_decomp {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume)
    (hfn : eLpNorm f (ENNReal.ofReal e.p) volume = 1)
    (hgn : eLpNorm g (ENNReal.ofReal e.q) volume = 1) :
    complexDeficit e f g =
      bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) + phaseDeficit e f g ∧
    0 ≤ bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) ∧
    0 ≤ phaseDeficit e f g := by
  have hC_pos : 0 < (sharpSWConstant e).toReal := sharpSWConstant_toReal_pos e
  have htri := norm_swFunctionalComplex_le_of_memLp e hf hg
  have hmod_nn : 0 ≤ swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) :=
    (norm_nonneg _).trans htri
  have hmod_le : swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) ≤
      (sharpSWConstant e).toReal := by
    have hfn' : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal e.p) volume = 1 := by
      simpa [eLpNorm_norm] using hfn
    have hgn' : eLpNorm (fun y => ‖g y‖) (ENNReal.ofReal e.q) volume = 1 := by
      simpa [eLpNorm_norm] using hgn
    have hle := swFunctionalENNReal_le_sharpSWConstant_of_ae e
      hf.norm.1.aemeasurable hg.norm.1.aemeasurable
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hfn' hgn'
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hf.norm hg.norm
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)] at hle
    have h2 := ENNReal.toReal_mono (sharpSWConstant_lt_top e).ne hle
    rwa [ENNReal.toReal_ofReal hmod_nn] at h2
  refine ⟨?_, ?_, ?_⟩
  · unfold complexDeficit bianchiEgnellDeficit phaseDeficit
    rw [abs_of_nonneg hmod_nn]
    ring
  · unfold bianchiEgnellDeficit
    rw [abs_of_nonneg hmod_nn, sub_nonneg, div_le_one hC_pos]
    exact hmod_le
  · unfold phaseDeficit
    exact div_nonneg (sub_nonneg.mpr htri) hC_pos.le

/-- **Exact Quadratic Phase Identity (`1 - Re(ϕ * star ψ) = ‖ϕ - ψ‖² / 2`):**
For any `f ∈ L^p(ℂ), g ∈ L^q(ℂ)` and `ζ = unitPhase (swFunctionalComplex e f g)`,
the phase deficit equals `(1 / (2 C_♯)) * ∬ ‖f(x)‖ ‖g(y)‖ K(x, y) ‖ϕ(x) - ψ(y)‖² dx dy`
where `ϕ(x) = unitPhase (f x)` and `ψ(y) = ζ * star (unitPhase (g y))`. -/
theorem phaseDeficit_eq_integral_phase_diff {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    let ζ : ℂ := unitPhase (swFunctionalComplex e f g)
    let ϕ : EuclideanSpace ℝ (Fin n) → ℂ := fun x => unitPhase (f x)
    let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ζ * star (unitPhase (g y))
    phaseDeficit e f g =
      (1 / (2 * (sharpSWConstant e).toReal)) *
        ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 *
            ‖ϕ z.1 - ψ z.2‖ ^ 2 ∂volume.prod volume := by
  intro ζ ϕ ψ
  have hC_pos : 0 < (sharpSWConstant e).toReal := sharpSWConstant_toReal_pos e
  have hζ_norm : ‖ζ‖ = 1 := unitPhase_norm _
  have hζζ : star ζ * ζ = 1 := complex_star_mul_self hζ_norm
  have hintC := swProd_complex_integrable_of_memLp e hf hg
  have hintN := swProd_norm_integrable_of_memLp e hf hg
  have hζI : (star ζ * swFunctionalComplex e f g).re = ‖swFunctionalComplex e f g‖ := by
    have hmul : ζ * (‖swFunctionalComplex e f g‖ : ℂ) = swFunctionalComplex e f g :=
      unitPhase_mul_norm _
    calc
      (star ζ * swFunctionalComplex e f g).re
        = (star ζ * (ζ * (‖swFunctionalComplex e f g‖ : ℂ))).re := by rw [hmul]
      _ = ((star ζ * ζ) * (‖swFunctionalComplex e f g‖ : ℂ)).re := by ring_nf
      _ = ‖swFunctionalComplex e f g‖ := by rw [hζζ, one_mul, Complex.ofReal_re]
  have hre_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re) (volume.prod volume) :=
    Complex.reCLM.integrable_comp (hintC.const_mul (star ζ))
  have hre_val : (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re ∂volume.prod volume) =
      ‖swFunctionalComplex e f g‖ := by
    have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hintC.const_mul (star ζ))
    dsimp only [Complex.reCLM_apply] at h1
    rw [h1, integral_const_mul]
    exact hζI
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 -
        (star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)).re =
      (1 / 2) * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) := by
    intro z
    have hϕ_n : ‖ϕ z.1‖ = 1 := unitPhase_norm (f z.1)
    have hψ_n : ‖ψ z.2‖ = 1 := by
      dsimp only [ψ]; rw [norm_mul, norm_star, hζ_norm, unitPhase_norm, mul_one]
    have h1 := complex_one_sub_re_mul_star hϕ_n hψ_n
    have hfg : star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) =
        ((‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 : ℝ) : ℂ) *
          (ϕ z.1 * star (ψ z.2)) := by
      have hf1 : f z.1 = ϕ z.1 * (‖f z.1‖ : ℂ) := (unitPhase_mul_norm (f z.1)).symm
      have hg1 : g z.2 = unitPhase (g z.2) * (‖g z.2‖ : ℂ) := (unitPhase_mul_norm (g z.2)).symm
      have hstar_ψ : star (ψ z.2) = star ζ * unitPhase (g z.2) := by
        dsimp only [ψ]; rw [star_mul, star_star, mul_comm]
      calc
        star ζ * (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)
          = star ζ * ((ϕ z.1 * (‖f z.1‖ : ℂ)) * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) *
              (unitPhase (g z.2) * (‖g z.2‖ : ℂ))) := by
              conv_lhs => rw [hf1, hg1]
        _ = ((‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 : ℝ) : ℂ) *
              (ϕ z.1 * (star ζ * unitPhase (g z.2))) := by push_cast; ring
        _ = ((‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 : ℝ) : ℂ) *
              (ϕ z.1 * star (ψ z.2)) := by rw [← hstar_ψ]
    rw [hfg, Complex.re_ofReal_mul]
    have hmul := congrArg (fun t => (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2) * t) h1
    linarith
  unfold phaseDeficit
  rw [swFunctional_eq_integral_prod e hintN, ← hre_val, ← integral_sub hintN hre_int]
  simp_rw [hpt]
  rw [integral_const_mul]
  field_simp [hC_pos.ne']

/-- Explicit elementary cutoff constant `K(r) = 4 / (1 - (1/2)^(r/2))² > 0`. -/
def phaseCutConst (r : ℝ) : ℝ :=
  4 / (1 - (1 / 2 : ℝ) ^ (r / 2)) ^ 2

theorem phaseCutConst_pos {r : ℝ} (hr : 0 < r) : 0 < phaseCutConst r := by
  unfold phaseCutConst
  have hlt : (1 / 2 : ℝ) ^ (r / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hr)
  exact div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hlt))

private lemma pointwise_phase_cut {p q a b w : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw0 : 0 ≤ w) (hw4 : w ≤ 4) :
    w ≤ 4 * (a * b) * w + phaseCutConst p * (a ^ (p / 2) - 1) ^ 2 +
      phaseCutConst q * (b ^ (q / 2) - 1) ^ 2 := by
  have hKp : 0 < phaseCutConst p := phaseCutConst_pos hp
  have hKq : 0 < phaseCutConst q := phaseCutConst_pos hq
  have ht1 : 0 ≤ 4 * (a * b) * w := by positivity
  have ht2 : 0 ≤ phaseCutConst p * (a ^ (p / 2) - 1) ^ 2 := by positivity
  have ht3 : 0 ≤ phaseCutConst q * (b ^ (q / 2) - 1) ^ 2 := by positivity
  by_cases ha' : 1 / 2 ≤ a
  · by_cases hb' : 1 / 2 ≤ b
    · have hab : 1 / 4 ≤ a * b := by nlinarith
      have h1 : w ≤ 4 * (a * b) * w := by nlinarith
      linarith
    · push Not at hb'
      have hbr : b ^ (q / 2) ≤ (1 / 2 : ℝ) ^ (q / 2) :=
        Real.rpow_le_rpow hb hb'.le (half_pos hq).le
      have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (q / 2) :=
        sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hq))
      have hsq : (1 - (1 / 2 : ℝ) ^ (q / 2)) ^ 2 ≤ (b ^ (q / 2) - 1) ^ 2 := by
        have hsub : 1 - (1 / 2 : ℝ) ^ (q / 2) ≤ 1 - b ^ (q / 2) := by linarith
        have := pow_le_pow_left₀ hpos.le hsub 2
        simpa [show (1 - b ^ (q / 2)) ^ 2 = (b ^ (q / 2) - 1) ^ 2 by ring] using this
      have hbound : 4 ≤ phaseCutConst q * (b ^ (q / 2) - 1) ^ 2 := by
        unfold phaseCutConst
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hpos)]
        nlinarith
      linarith
  · push Not at ha'
    have har : a ^ (p / 2) ≤ (1 / 2 : ℝ) ^ (p / 2) :=
      Real.rpow_le_rpow ha ha'.le (half_pos hp).le
    have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (p / 2) :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hp))
    have hsq : (1 - (1 / 2 : ℝ) ^ (p / 2)) ^ 2 ≤ (a ^ (p / 2) - 1) ^ 2 := by
      have hsub : 1 - (1 / 2 : ℝ) ^ (p / 2) ≤ 1 - a ^ (p / 2) := by linarith
      have := pow_le_pow_left₀ hpos.le hsub 2
      simpa [show (1 - a ^ (p / 2)) ^ 2 = (a ^ (p / 2) - 1) ^ 2 by ring] using this
    have hbound : 4 ≤ phaseCutConst p * (a ^ (p / 2) - 1) ^ 2 := by
      unfold phaseCutConst
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hpos)]
      nlinarith
    linarith

/-- **Quantitative Phase Alignment & Complex Mazur Control at Any Extremizer `(F, G)`:**
For any nonnegative bare extremizer `(F, G)` with coupling contraction constant `c₀ ∈ [0, 1)`
and any complex unit pair `(f, g) ∈ L^p(ℂ) × L^q(ℂ)`, there exist constant unit phases
`u, v ∈ 𝕊¹` (which are automatically real signs `∈ {-1, 1}` whenever `f, g` are real-valued!)
simultaneously controlling BOTH:
1. the weighted phase deviation `∫ ‖f‖^p ‖unitPhase f - u‖² + ∫ ‖g‖^q ‖unitPhase g - v‖²`, and
2. the full complex Mazur distance `mazurDistSq_ℂ p f (u • F) + mazurDistSq_ℂ q g (v • G)`
by explicit linear combinations of `phaseDeficit e f g` and the nonnegative modulus Mazur distance
`d_M(|f|, F)² + d_M(|g|, G)²`! -/
theorem complex_phase_deviation_control {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hext : IsBareExtremal e F G) (hcontr : CouplingContraction e F G c₀)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    let K_pq : ℝ := max (phaseCutConst e.p) (phaseCutConst e.q)
    let emod : ℝ :=
      (∫ x, (bareMazurMap e.p ‖f x‖ - bareMazurMap e.p (F x)) ^ 2) +
      (∫ y, (bareMazurMap e.q ‖g y‖ - bareMazurMap e.q (G y)) ^ 2)
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ((∀ x, (f x).im = 0) → (∀ y, (g y).im = 0) → u.im = 0 ∧ v.im = 0) ∧
      (∫ x, ‖f x‖ ^ e.p * ‖unitPhase (f x) - u‖ ^ 2) +
        (∫ y, ‖g y‖ ^ e.q * ‖unitPhase (g y) - v‖ ^ 2) ≤
        (8 + 4 * K_pq / (1 - c₀)) * emod + (32 / (1 - c₀)) * phaseDeficit e f g ∧
      HlsLean.Stability.mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
        HlsLean.Stability.mazurDistSq volume e.q g (fun y => v * (G y : ℂ)) ≤
        (2 + 4 * K_pq / (1 - c₀)) * emod + (32 / (1 - c₀)) * phaseDeficit e f g := by
  intro K_pq emod
  have hGext : e.toGlobal.extremal (F, G) := (isBareExtremal_iff_global_extremal e F G).mp hext
  obtain ⟨hpos_ae, hEL1, hEL2⟩ := bareExtremal_euler_equations e hext
  set C_s : ℝ := (sharpSWConstant e).toReal
  have hC_pos : 0 < C_s := sharpSWConstant_toReal_pos e
  have hc₀_pos : 0 < 1 - c₀ := sub_pos.mpr hcontr.1.2
  -- Define unit phases ζ, ϕ, ψ
  set ζ : ℂ := unitPhase (swFunctionalComplex e f g)
  let ϕ : EuclideanSpace ℝ (Fin n) → ℂ := fun x => unitPhase (f x)
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ζ * star (unitPhase (g y))
  have hζ_n : ‖ζ‖ = 1 := unitPhase_norm _
  have hϕ_n : ∀ x, ‖ϕ x‖ = 1 := fun x => unitPhase_norm (f x)
  have hψ_n : ∀ y, ‖ψ y‖ = 1 := fun y => by
    dsimp only [ψ]; rw [norm_mul, norm_star, hζ_n, unitPhase_norm, mul_one]
  have hϕ_m : AEStronglyMeasurable ϕ volume :=
    (measurable_unitPhase.comp_aemeasurable hf.1.aemeasurable).aestronglyMeasurable
  have hψ_m : AEStronglyMeasurable ψ volume :=
    aestronglyMeasurable_const.mul
      (Complex.conjCLE.continuous.measurable.comp_aemeasurable
        (measurable_unitPhase.comp_aemeasurable hg.1.aemeasurable)).aestronglyMeasurable
  -- Integrability of F^p, G^q, and F G K
  have hFp_int : Integrable (fun x => F x ^ e.p) volume := by
    have hi := hGext.1.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.p_pos).ne' ENNReal.ofReal_ne_top
    simp only [BareExponents.toGlobal_p, ENNReal.toReal_ofReal e.p_pos.le] at hi
    exact hi.congr (hpos_ae.mono fun x hx => by simp [Real.norm_eq_abs, abs_of_pos hx.1])
  have hGq_int : Integrable (fun y => G y ^ e.q) volume := by
    have hi := hGext.1.2.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.q_pos).ne' ENNReal.ofReal_ne_top
    simp only [BareExponents.toGlobal_r, ENNReal.toReal_ofReal e.q_pos.le] at hi
    exact hi.congr (hpos_ae.mono fun y hy => by simp [Real.norm_eq_abs, abs_of_pos hy.2])
  have hFp_one : (∫ x, F x ^ e.p) = 1 := by
    have h1 : (∫ x, |F x| ^ e.p) = 1 := by
      simpa only [BareExponents.toGlobal_p] using hGext.1.2.2.1
    rw [← h1]
    exact integral_congr_ae (hpos_ae.mono fun x hx => by dsimp only; rw [abs_of_pos hx.1])
  have hGq_one : (∫ y, G y ^ e.q) = 1 := by
    have h1 : (∫ y, |G y| ^ e.q) = 1 := by
      simpa only [BareExponents.toGlobal_r] using hGext.1.2.2.2
    rw [← h1]
    exact integral_congr_ae (hpos_ae.mono fun y hy => by dsimp only; rw [abs_of_pos hy.2])
  have hFG_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) :=
    swProd_real_integrable_of_memLp e hGext.1.1 hGext.1.2.1
  have hFG_val : (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 ∂volume.prod volume) = C_s := by
    rw [← swFunctional_eq_integral_prod e hFG_int]
    have hnn : 0 ≤ swFunctional n e.α e.β e.γ F G := by
      rw [swFunctional_eq_integral_prod e hFG_int]
      refine integral_nonneg_of_ae ?_
      have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hpos_ae.mono fun _ h => h.1.le)
      have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (hpos_ae.mono fun _ h => h.2.le)
      filter_upwards [h1, h2] with z h1' h2'
      exact mul_nonneg (mul_nonneg h1' h2') (swKernel_nonneg ..)
    have h1 := hext.2.2.2.2.2.2
    rw [swFunctionalENNReal_eq_ofReal_swFunctional e hGext.1.1 hGext.1.2.1
      (hpos_ae.mono fun _ h => h.1.le) (hpos_ae.mono fun _ h => h.2.le)] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal hnn] at h2
  -- Define coupling averages ubar, vbar and alignment parameters
  let ubar : ℂ := ∫ x, ϕ x * ((F x ^ e.p : ℝ) : ℂ)
  let vbar : ℂ := ∫ y, ψ y * ((G y ^ e.q : ℝ) : ℂ)
  let ω : ℂ := unitPhase (ubar + vbar)
  have hω_n : ‖ω‖ = 1 := unitPhase_norm _
  let u : ℂ := ω
  let v : ℂ := ζ * star ω
  have hu_n : ‖u‖ = 1 := hω_n
  have hv_n : ‖v‖ = 1 := by rw [norm_mul, norm_star, hζ_n, hω_n, mul_one]
  -- Define coupling phase energy T = (1 / (2 C_s)) * ∬ F G K ‖ϕ - ψ‖²
  set T : ℝ := (1 / (2 * C_s)) *
    ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
        ‖ϕ z.1 - ψ z.2‖ ^ 2 ∂volume.prod volume
  -- Step 1: Upper bound T ≤ 4 * phaseDeficit + (K_pq / 2) * emod via pointwise_phase_cut
  have hT_le : T ≤ 4 * phaseDeficit e f g + (K_pq / 2) * emod := by
    have hKpq_pos : 0 < K_pq := (phaseCutConst_pos e.p_pos).trans_le (le_max_left _ _)
    have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2)
        (volume.prod volume) := by
      refine (hFG_int.norm.const_mul 4).mono'
        (hFG_int.1.mul (((hϕ_m.comp_fst.sub hψ_m.comp_snd).norm).pow 2))
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h4 : ‖ϕ z.1 - ψ z.2‖ ^ 2 ≤ 4 := by
        have hle : ‖ϕ z.1 - ψ z.2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hϕ_n z.1, hψ_n z.2])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
      calc
        ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖ϕ z.1 - ψ z.2‖ ^ 2
          ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * 4 :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = 4 * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
    have h2_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2))
        (volume.prod volume) := by
      have hfn_int := swProd_norm_integrable_of_memLp e hf hg
      refine (hfn_int.norm.const_mul 16).mono'
        ((hfn_int.1.mul (((hϕ_m.comp_fst.sub hψ_m.comp_snd).norm).pow 2)).const_mul 4)
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        Real.norm_of_nonneg (sq_nonneg _)]
      have h4 : ‖ϕ z.1 - ψ z.2‖ ^ 2 ≤ 4 := by
        have hle : ‖ϕ z.1 - ψ z.2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hϕ_n z.1, hψ_n z.2])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
      calc
        4 * (‖‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖ϕ z.1 - ψ z.2‖ ^ 2)
          ≤ 4 * (‖‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2‖ * 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) (by norm_num)
        _ = 16 * ‖‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2‖ := by ring
    -- Modulus Mazur terms
    have hmaz_f_int : Integrable (fun x => (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) volume := by
      have h1 : MemLp (fun x => ‖f x‖ ^ (e.p / 2)) 2 volume := by
        have hm := (hf.norm.1.aemeasurable.pow_const (e.p / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        have hi := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.p_pos).ne' ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal e.p_pos.le] at hi
        refine hi.congr (ae_of_all _ fun x => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h2 : MemLp (fun x => F x ^ (e.p / 2)) 2 volume := by
        have hm := (hGext.1.1.1.aemeasurable.pow_const (e.p / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        refine hFp_int.congr (hpos_ae.mono fun x hx => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
          ← Real.rpow_mul hx.1.le, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (h1.sub h2).integrable_norm_rpow (by norm_num) (by norm_num)
    have hmaz_g_int : Integrable (fun y => (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2) volume := by
      have h1 : MemLp (fun y => ‖g y‖ ^ (e.q / 2)) 2 volume := by
        have hm := (hg.norm.1.aemeasurable.pow_const (e.q / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        have hi := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.q_pos).ne' ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal e.q_pos.le] at hi
        refine hi.congr (ae_of_all _ fun y => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h2 : MemLp (fun y => G y ^ (e.q / 2)) 2 volume := by
        have hm := (hGext.1.2.1.1.aemeasurable.pow_const (e.q / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        refine hGq_int.congr (hpos_ae.mono fun y hy => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg hy.2.le _),
          ← Real.rpow_mul hy.2.le, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (h1.sub h2).integrable_norm_rpow (by norm_num) (by norm_num)
    -- Product integrability and exact marginal integrals of the two cutoff terms
    obtain ⟨_, _, hsw⟩ := e.toGlobal.steinWeiss
    obtain ⟨_, _, hsw_swap⟩ := e.toGlobal.steinWeiss_swap
    have hcut_f_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) (volume.prod volume) ∧
        (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2 ∂volume.prod volume) =
          C_s * ∫ x, (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2 := by
      have hm_prod : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) (volume.prod volume) :=
        hFG_int.1.mul (((((hf.norm.1.aemeasurable.div hGext.1.1.1.aemeasurable).pow_const _).aestronglyMeasurable.sub
          aestronglyMeasurable_const).pow 2).comp_fst)
      have hslice_int : ∀ᵐ x, Integrable (fun y =>
          F x * G y * swKernel n e.α e.β e.γ x y * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2) volume := by
        filter_upwards [(hsw hGext.1.2.1).1] with x hx
        have h1 : Integrable (fun y => ‖x‖ ^ (-e.β) * (HlsLean.OddReflection.riesz ((n : ℝ) - e.α) x y *
            ‖y‖ ^ (-e.γ) * G y)) volume := hx.const_mul _
        have h2 := (h1.const_mul (F x * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2))
        refine h2.congr (ae_of_all _ fun y => ?_)
        dsimp only
        rw [swKernel_eq_riesz]; ring
      have hslice_val : ∀ᵐ x, (∫ y,
          F x * G y * swKernel n e.α e.β e.γ x y * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2) =
          C_s * (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2 := by
        filter_upwards [hpos_ae, hEL1] with x hx hxEL
        have hpull : (fun y => F x * G y * swKernel n e.α e.β e.γ x y *
            ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2) =
            fun y => (F x * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2) *
              (swKernel n e.α e.β e.γ x y * G y) := by funext y; ring
        rw [hpull, integral_const_mul, integral_swKernel_mul_eq_potential, hxEL]
        have hFp : F x * F x ^ (e.p - 1) = (F x ^ (e.p / 2)) ^ 2 := by
          rw [← Real.rpow_one_add' hx.1.le (by linarith [e.p_pos]),
            show 1 + (e.p - 1) = e.p by ring, ← Real.rpow_two, ← Real.rpow_mul hx.1.le,
            div_mul_cancel₀ _ two_ne_zero]
        have hdiv : F x ^ (e.p / 2) * ((‖f x‖ / F x) ^ (e.p / 2) - 1) =
            ‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2) := by
          rw [Real.div_rpow (norm_nonneg _) hx.1.le, mul_sub, mul_one,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx.1 _).ne']
        calc
          F x * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2 * (C_s * F x ^ (e.p - 1))
            = C_s * (F x * F x ^ (e.p - 1)) * ((‖f x‖ / F x) ^ (e.p / 2) - 1) ^ 2 := by ring
          _ = C_s * (F x ^ (e.p / 2) * ((‖f x‖ / F x) ^ (e.p / 2) - 1)) ^ 2 := by
              rw [hFp]; ring
          _ = C_s * (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2 := by rw [hdiv]
      have hprod_i : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) (volume.prod volume) := by
        rw [integrable_prod_iff hm_prod]
        refine ⟨hslice_int, ?_⟩
        have hnn_int : Integrable (fun x => C_s * (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) volume :=
          hmaz_f_int.const_mul C_s
        refine hnn_int.congr ?_
        filter_upwards [hpos_ae, hslice_val] with x hx hval
        rw [← hval]
        refine integral_congr_ae (hpos_ae.mono fun y hy => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1.le hy.2.le)
          (swKernel_nonneg ..)) (sq_nonneg _))]
      refine ⟨hprod_i, ?_⟩
      rw [integral_prod _ hprod_i, integral_congr_ae hslice_val, integral_const_mul]
    have hcut_g_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) (volume.prod volume) ∧
        (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2 ∂volume.prod volume) =
          C_s * ∫ y, (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2 := by
      have hm_prod : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) (volume.prod volume) :=
        hFG_int.1.mul (((((hg.norm.1.aemeasurable.div hGext.1.2.1.1.aemeasurable).pow_const _).aestronglyMeasurable.sub
          aestronglyMeasurable_const).pow 2).comp_snd)
      have hslice_int : ∀ᵐ y, Integrable (fun x =>
          F x * G y * swKernel n e.α e.β e.γ x y * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2) volume := by
        filter_upwards [(hsw_swap hGext.1.1).1] with y hy
        have h1 : Integrable (fun x => ‖y‖ ^ (-e.γ) * (HlsLean.OddReflection.riesz ((n : ℝ) - e.α) y x *
            ‖x‖ ^ (-e.β) * F x)) volume := hy.const_mul _
        have h2 := (h1.const_mul (G y * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2))
        refine h2.congr (ae_of_all _ fun x => ?_)
        dsimp only
        have hsym : swKernel n e.α e.β e.γ x y = swKernel n e.α e.γ e.β y x := by
          unfold swKernel; rw [norm_sub_rev]; ring
        rw [hsym, swKernel_eq_riesz]; ring
      have hslice_val : ∀ᵐ y, (∫ x,
          F x * G y * swKernel n e.α e.β e.γ x y * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2) =
          C_s * (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2 := by
        filter_upwards [hpos_ae, hEL2] with y hy hyEL
        have hpull : (fun x => F x * G y * swKernel n e.α e.β e.γ x y *
            ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2) =
            fun x => (G y * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2) *
              (swKernel n e.α e.γ e.β y x * F x) := by
          funext x
          have hsym : swKernel n e.α e.β e.γ x y = swKernel n e.α e.γ e.β y x := by
            unfold swKernel; rw [norm_sub_rev]; ring
          rw [hsym]; ring
        rw [hpull, integral_const_mul, integral_swKernel_mul_eq_potential_swap, hyEL]
        have hGq : G y * G y ^ (e.q - 1) = (G y ^ (e.q / 2)) ^ 2 := by
          rw [← Real.rpow_one_add' hy.2.le (by linarith [e.q_pos]),
            show 1 + (e.q - 1) = e.q by ring, ← Real.rpow_two, ← Real.rpow_mul hy.2.le,
            div_mul_cancel₀ _ two_ne_zero]
        have hdiv : G y ^ (e.q / 2) * ((‖g y‖ / G y) ^ (e.q / 2) - 1) =
            ‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2) := by
          rw [Real.div_rpow (norm_nonneg _) hy.2.le, mul_sub, mul_one,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy.2 _).ne']
        calc
          G y * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2 * (C_s * G y ^ (e.q - 1))
            = C_s * (G y * G y ^ (e.q - 1)) * ((‖g y‖ / G y) ^ (e.q / 2) - 1) ^ 2 := by ring
          _ = C_s * (G y ^ (e.q / 2) * ((‖g y‖ / G y) ^ (e.q / 2) - 1)) ^ 2 := by
              rw [hGq]; ring
          _ = C_s * (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2 := by rw [hdiv]
      have hprod_i : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) (volume.prod volume) := by
        rw [integrable_prod_iff' hm_prod]
        refine ⟨hslice_int, ?_⟩
        have hnn_int : Integrable (fun y => C_s * (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2) volume :=
          hmaz_g_int.const_mul C_s
        refine hnn_int.congr ?_
        filter_upwards [hpos_ae, hslice_val] with y hy hval
        rw [← hval]
        refine integral_congr_ae (hpos_ae.mono fun x hx => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1.le hy.2.le)
          (swKernel_nonneg ..)) (sq_nonneg _))]
      refine ⟨hprod_i, ?_⟩
      rw [integral_prod_symm _ hprod_i, integral_congr_ae hslice_val, integral_const_mul]
    -- Apply pointwise_phase_cut and integrate over ℝⁿ × ℝⁿ
    have hpt_cut : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂volume.prod volume,
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2 ≤
        4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) +
          K_pq * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) +
          K_pq * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) := by
      have h1 := ae_prod_fst (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hpos_ae
      have h2 := ae_prod_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hpos_ae
      filter_upwards [h1, h2] with z hzx hzy
      have hw4 : ‖ϕ z.1 - ψ z.2‖ ^ 2 ≤ 4 := by
        have hle : ‖ϕ z.1 - ψ z.2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hϕ_n z.1, hψ_n z.2])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
      have hcut := pointwise_phase_cut e.p_pos e.q_pos
        (div_nonneg (norm_nonneg (f z.1)) hzx.1.le) (div_nonneg (norm_nonneg (g z.2)) hzy.2.le)
        (sq_nonneg _) hw4
      have hW_nn : 0 ≤ F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 :=
        mul_nonneg (mul_nonneg hzx.1.le hzy.2.le) (swKernel_nonneg ..)
      have hmul := mul_le_mul_of_nonneg_left hcut hW_nn
      have hcancel : F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          (4 * (‖f z.1‖ / F z.1 * (‖g z.2‖ / G z.2)) * ‖ϕ z.1 - ψ z.2‖ ^ 2) =
          4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) := by
        field_simp [hzx.1.ne', hzy.2.ne']
      have hkp : phaseCutConst e.p ≤ K_pq := le_max_left _ _
      have hkq : phaseCutConst e.q ≤ K_pq := le_max_right _ _
      calc
        F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2
          ≤ F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              (4 * (‖f z.1‖ / F z.1 * (‖g z.2‖ / G z.2)) * ‖ϕ z.1 - ψ z.2‖ ^ 2 +
                phaseCutConst e.p * ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2 +
                phaseCutConst e.q * ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) := hmul
        _ = 4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) +
              phaseCutConst e.p * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
                ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) +
              phaseCutConst e.q * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
                ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2) := by
            rw [mul_add, mul_add, hcancel]; ring
        _ ≤ _ := by gcongr
    have h2f_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) +
          K_pq * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2)) (volume.prod volume) :=
      h2_int.add (hcut_f_int.1.const_mul K_pq)
    have h2fg_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        4 * (‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) +
          K_pq * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖f z.1‖ / F z.1) ^ (e.p / 2) - 1) ^ 2) +
          K_pq * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((‖g z.2‖ / G z.2) ^ (e.q / 2) - 1) ^ 2)) (volume.prod volume) :=
      h2f_int.add (hcut_g_int.1.const_mul K_pq)
    have hint_le := integral_mono_ae h1_int h2fg_int hpt_cut
    rw [integral_add h2f_int (hcut_g_int.1.const_mul K_pq),
      integral_add h2_int (hcut_f_int.1.const_mul K_pq),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hcut_f_int.2, hcut_g_int.2] at hint_le
    -- Match bareMazurMap with rpow (p/2) for nonnegative reals
    have hmaz_eq : emod =
        (∫ x, (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) +
        (∫ y, (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2) := by
      dsimp only [emod]
      congr 1
      · refine integral_congr_ae (hpos_ae.mono fun x hx => ?_)
        dsimp only
        unfold bareMazurMap
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hx.1,
          ← Real.rpow_add_one' (norm_nonneg _) (by linarith [e.p_pos]),
          ← Real.rpow_add_one' hx.1.le (by linarith [e.p_pos]), sub_add_cancel]
      · refine integral_congr_ae (hpos_ae.mono fun y hy => ?_)
        dsimp only
        unfold bareMazurMap
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hy.2,
          ← Real.rpow_add_one' (norm_nonneg _) (by linarith [e.q_pos]),
          ← Real.rpow_add_one' hy.2.le (by linarith [e.q_pos]), sub_add_cancel]
    have hph : phaseDeficit e f g =
        (1 / (2 * C_s)) *
          ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 *
              ‖ϕ z.1 - ψ z.2‖ ^ 2 ∂volume.prod volume :=
      phaseDeficit_eq_integral_phase_diff e hf hg
    dsimp only [T]
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ 1 / (2 * C_s) by positivity)
    rw [hmaz_eq]
    calc
      1 / (2 * C_s) * ∫ z, F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
          ‖ϕ z.1 - ψ z.2‖ ^ 2 ∂volume.prod volume
        ≤ 1 / (2 * C_s) * (4 * (∫ z, ‖f z.1‖ * ‖g z.2‖ * swKernel n e.α e.β e.γ z.1 z.2 *
              ‖ϕ z.1 - ψ z.2‖ ^ 2 ∂volume.prod volume) +
            K_pq * (C_s * ∫ x, (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) +
            K_pq * (C_s * ∫ y, (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2)) := hmul_le
      _ = 4 * phaseDeficit e f g +
            K_pq / 2 * ((∫ x, (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) +
                        (∫ y, (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2)) := by
          rw [hph]
          field_simp [hC_pos.ne']
          ring
  -- Step 2: Apply Stability.phase_alignment via CouplingContraction to bound 4 - 2 ‖ubar + vbar‖ ≤ 4 T / (1 - c₀)
  have halign : (∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q) ≤
      4 * T / (1 - c₀) := by
    have hϕF_int : Integrable (fun x => ϕ x * ((F x ^ e.p : ℝ) : ℂ)) volume := by
      refine hFp_int.mono'
        (hϕ_m.mul (aemeasurable_ofReal_comp (hGext.1.1.1.aemeasurable.pow_const e.p)).aestronglyMeasurable) ?_
      filter_upwards [hpos_ae] with x hx
      rw [norm_mul, hϕ_n x, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le]
    have hψG_int : Integrable (fun y => ψ y * ((G y ^ e.q : ℝ) : ℂ)) volume := by
      refine hGq_int.mono'
        (hψ_m.mul (aemeasurable_ofReal_comp (hGext.1.2.1.1.aemeasurable.pow_const e.q)).aestronglyMeasurable) ?_
      filter_upwards [hpos_ae] with y hy
      rw [norm_mul, hψ_n y, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hy.2 _).le]
    have ha_le : ‖ubar‖ ≤ 1 := by
      calc
        ‖ubar‖ ≤ ∫ x, ‖ϕ x * ((F x ^ e.p : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ x, F x ^ e.p := integral_congr_ae (hpos_ae.mono fun x hx => by
            dsimp only
            rw [norm_mul, hϕ_n x, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le])
        _ = 1 := hFp_one
    have hb_le : ‖vbar‖ ≤ 1 := by
      calc
        ‖vbar‖ ≤ ∫ y, ‖ψ y * ((G y ^ e.q : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ y, G y ^ e.q := integral_congr_ae (hpos_ae.mono fun y hy => by
            dsimp only
            rw [norm_mul, hψ_n y, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos hy.2 _).le])
        _ = 1 := hGq_one
    -- Variance identities: ∫ ‖ϕ - c‖² F^p = 1 + ‖c‖² - 2 Re(ubar * star c)
    have hvar_c_u : ∀ c : ℂ, (∫ x, ‖ϕ x - c‖ ^ 2 * F x ^ e.p) =
        1 + ‖c‖ ^ 2 - 2 * (ubar * star c).re := fun c => by
      have hre_i : Integrable (fun x => (ϕ x * star c).re * F x ^ e.p) volume := by
        have h1 := Complex.reCLM.integrable_comp (hϕF_int.mul_const (star c))
        refine h1.congr (ae_of_all _ fun x => ?_)
        dsimp only [Complex.reCLM_apply]
        have : ϕ x * ((F x ^ e.p : ℝ) : ℂ) * star c = ((F x ^ e.p : ℝ) : ℂ) * (ϕ x * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      have hpt_c : ∀ x, ‖ϕ x - c‖ ^ 2 * F x ^ e.p =
          (1 + ‖c‖ ^ 2) * F x ^ e.p - 2 * ((ϕ x * star c).re * F x ^ e.p) := fun x => by
        rw [complex_norm_sub_sq, hϕ_n x, one_pow]; ring
      simp_rw [hpt_c]
      rw [integral_sub (hFp_int.const_mul _) (hre_i.const_mul 2), integral_const_mul,
        integral_const_mul, hFp_one, mul_one]
      have hre_val : (∫ x, (ϕ x * star c).re * F x ^ e.p) = (ubar * star c).re := by
        have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hϕF_int.mul_const (star c))
        dsimp only [Complex.reCLM_apply] at h1
        dsimp only [ubar]
        rw [← integral_mul_const, ← h1]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have : ϕ x * ((F x ^ e.p : ℝ) : ℂ) * star c = ((F x ^ e.p : ℝ) : ℂ) * (ϕ x * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      rw [hre_val]
    have hvar_c_v : ∀ c : ℂ, (∫ y, ‖ψ y - c‖ ^ 2 * G y ^ e.q) =
        1 + ‖c‖ ^ 2 - 2 * (vbar * star c).re := fun c => by
      have hre_i : Integrable (fun y => (ψ y * star c).re * G y ^ e.q) volume := by
        have h1 := Complex.reCLM.integrable_comp (hψG_int.mul_const (star c))
        refine h1.congr (ae_of_all _ fun y => ?_)
        dsimp only [Complex.reCLM_apply]
        have : ψ y * ((G y ^ e.q : ℝ) : ℂ) * star c = ((G y ^ e.q : ℝ) : ℂ) * (ψ y * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      have hpt_c : ∀ y, ‖ψ y - c‖ ^ 2 * G y ^ e.q =
          (1 + ‖c‖ ^ 2) * G y ^ e.q - 2 * ((ψ y * star c).re * G y ^ e.q) := fun y => by
        rw [complex_norm_sub_sq, hψ_n y, one_pow]; ring
      simp_rw [hpt_c]
      rw [integral_sub (hGq_int.const_mul _) (hre_i.const_mul 2), integral_const_mul,
        integral_const_mul, hGq_one, mul_one]
      have hre_val : (∫ y, (ψ y * star c).re * G y ^ e.q) = (vbar * star c).re := by
        have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hψG_int.mul_const (star c))
        dsimp only [Complex.reCLM_apply] at h1
        dsimp only [vbar]
        rw [← integral_mul_const, ← h1]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        have : ψ y * ((G y ^ e.q : ℝ) : ℂ) * star c = ((G y ^ e.q : ℝ) : ℂ) * (ψ y * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      rw [hre_val]
    have hvar_u : (∫ x, ‖ϕ x - ubar‖ ^ 2 * F x ^ e.p) = 1 - ‖ubar‖ ^ 2 := by
      rw [hvar_c_u ubar, complex_mul_star_re]; ring
    have hvar_v : (∫ y, ‖ψ y - vbar‖ ^ 2 * G y ^ e.q) = 1 - ‖vbar‖ ^ 2 := by
      rw [hvar_c_v vbar, complex_mul_star_re]; ring
    -- Coupling decomposition: T = 1 - Re(ubar * star vbar) - (1/C_s) ∬ F G K Re((ϕ - ubar) star (ψ - vbar))
    have hT_decomp : T = 1 - (ubar * star vbar).re -
        (1 / C_s) * ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re ∂volume.prod volume := by
      -- Marginal integrals of ϕ z.1 and ψ z.2 under F G K dx dy
      obtain ⟨_, _, hsw⟩ := e.toGlobal.steinWeiss
      obtain ⟨_, _, hsw_swap⟩ := e.toGlobal.steinWeiss_swap
      have hmarg_u : ∀ c : ℂ,
          (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star c).re
              ∂volume.prod volume) = C_s * (ubar * star c).re := by
        intro c
        have hi_p : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star c).re)
            (volume.prod volume) := by
          refine (hFG_int.norm.const_mul ‖c‖).mono'
            (hFG_int.1.mul (Complex.reCLM.continuous.comp_aestronglyMeasurable
              (hϕ_m.mul_const (star c))).comp_fst)
            (ae_of_all _ fun z => ?_)
          have hc_le : ‖(ϕ z.1 * star c).re‖ ≤ ‖c‖ := by
            rw [Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hϕ_n z.1, one_mul, norm_star])
          calc
            ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star c).re‖
              = ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖(ϕ z.1 * star c).re‖ := norm_mul _ _
            _ ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖c‖ :=
                mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
            _ = ‖c‖ * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
        rw [integral_prod _ hi_p]
        have hslice : ∀ᵐ x, (∫ y, F x * G y * swKernel n e.α e.β e.γ x y * (ϕ x * star c).re) =
            C_s * ((ϕ x * star c).re * F x ^ e.p) := by
          filter_upwards [hpos_ae, hEL1] with x hx hxEL
          have hpull : (fun y => F x * G y * swKernel n e.α e.β e.γ x y * (ϕ x * star c).re) =
              fun y => (F x * (ϕ x * star c).re) * (swKernel n e.α e.β e.γ x y * G y) := by
            funext y; ring
          rw [hpull, integral_const_mul, integral_swKernel_mul_eq_potential, hxEL]
          have hFp : F x * F x ^ (e.p - 1) = F x ^ e.p := by
            rw [← Real.rpow_one_add' hx.1.le (by linarith [e.p_pos]),
              show 1 + (e.p - 1) = e.p by ring]
          calc
            F x * (ϕ x * star c).re * (C_s * F x ^ (e.p - 1))
              = C_s * ((ϕ x * star c).re * (F x * F x ^ (e.p - 1))) := by ring
            _ = C_s * ((ϕ x * star c).re * F x ^ e.p) := by rw [hFp]
        rw [integral_congr_ae hslice, integral_const_mul]
        congr 1
        have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hϕF_int.mul_const (star c))
        dsimp only [Complex.reCLM_apply] at h1
        dsimp only [ubar]
        rw [← integral_mul_const, ← h1]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have : ϕ x * ((F x ^ e.p : ℝ) : ℂ) * star c = ((F x ^ e.p : ℝ) : ℂ) * (ϕ x * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      have hmarg_v : ∀ c : ℂ,
          (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (c * star (ψ z.2)).re
              ∂volume.prod volume) = C_s * (c * star vbar).re := by
        intro c
        have hi_p : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (c * star (ψ z.2)).re)
            (volume.prod volume) := by
          refine (hFG_int.norm.const_mul ‖c‖).mono'
            (hFG_int.1.mul (Complex.reCLM.continuous.comp_aestronglyMeasurable
              (aestronglyMeasurable_const.mul
                (Complex.conjCLE.continuous.measurable.comp_aemeasurable hψ_m.aemeasurable).aestronglyMeasurable)).comp_snd)
            (ae_of_all _ fun z => ?_)
          have hc_le : ‖(c * star (ψ z.2)).re‖ ≤ ‖c‖ := by
            rw [Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star, hψ_n z.2, mul_one])
          calc
            ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (c * star (ψ z.2)).re‖
              = ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖(c * star (ψ z.2)).re‖ := norm_mul _ _
            _ ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖c‖ :=
                mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
            _ = ‖c‖ * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
        rw [integral_prod_symm _ hi_p]
        have hslice : ∀ᵐ y, (∫ x, F x * G y * swKernel n e.α e.β e.γ x y * (c * star (ψ y)).re) =
            C_s * ((c * star (ψ y)).re * G y ^ e.q) := by
          filter_upwards [hpos_ae, hEL2] with y hy hyEL
          have hpull : (fun x => F x * G y * swKernel n e.α e.β e.γ x y * (c * star (ψ y)).re) =
              fun x => (G y * (c * star (ψ y)).re) * (swKernel n e.α e.γ e.β y x * F x) := by
            funext x
            have hsym : swKernel n e.α e.β e.γ x y = swKernel n e.α e.γ e.β y x := by
              unfold swKernel; rw [norm_sub_rev]; ring
            rw [hsym]; ring
          rw [hpull, integral_const_mul, integral_swKernel_mul_eq_potential_swap, hyEL]
          have hGq : G y * G y ^ (e.q - 1) = G y ^ e.q := by
            rw [← Real.rpow_one_add' hy.2.le (by linarith [e.q_pos]),
              show 1 + (e.q - 1) = e.q by ring]
          calc
            G y * (c * star (ψ y)).re * (C_s * G y ^ (e.q - 1))
              = C_s * ((c * star (ψ y)).re * (G y * G y ^ (e.q - 1))) := by ring
            _ = C_s * ((c * star (ψ y)).re * G y ^ e.q) := by rw [hGq]
        rw [integral_congr_ae hslice, integral_const_mul]
        congr 1
        have hre_sym : ∀ w : ℂ, (c * star w).re = (w * star c).re := fun w => by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        simp_rw [hre_sym]
        have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hψG_int.mul_const (star c))
        dsimp only [Complex.reCLM_apply] at h1
        dsimp only [vbar]
        rw [← integral_mul_const, ← h1]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        have : ψ y * ((G y ^ e.q : ℝ) : ℂ) * star c = ((G y ^ e.q : ℝ) : ℂ) * (ψ y * star c) := by ring
        rw [this, Complex.re_ofReal_mul]; ring
      -- Expand ‖ϕ - ψ‖² / 2 = 1 - Re(ϕ star ψ) = 1 - Re((ϕ - ubar) star (ψ - vbar)) - Re(ϕ star vbar) - Re(ubar star ψ) + Re(ubar star vbar)
      have hbd_int : ∀ (g_f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) (B : ℝ),
          AEStronglyMeasurable g_f (volume.prod volume) → (∀ z, |g_f z| ≤ B) →
          Integrable (fun z => F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * g_f z)
            (volume.prod volume) := fun g_f B hm hB => by
        refine (hFG_int.norm.const_mul B).mono' (hFG_int.1.mul hm) (ae_of_all _ fun z => ?_)
        have hBz : ‖g_f z‖ ≤ B := by rw [Real.norm_eq_abs]; exact hB z
        calc
          ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * g_f z‖
            = ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * ‖g_f z‖ := norm_mul _ _
          _ ≤ ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ * B :=
              mul_le_mul_of_nonneg_left hBz (norm_nonneg _)
          _ = B * ‖F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2‖ := mul_comm _ _
      have hi_cent : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
            ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re) (volume.prod volume) :=
        hbd_int _ 4
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            ((hϕ_m.comp_fst.sub aestronglyMeasurable_const).mul
              (Complex.conjCLE.continuous.measurable.comp_aemeasurable
                (hψ_m.comp_snd.sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable))
          (fun z => (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, norm_star]
            have h1 : ‖ϕ z.1 - ubar‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hϕ_n z.1, ha_le])
            have h2 : ‖ψ z.2 - vbar‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hψ_n z.2, hb_le])
            exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)))
      have hi_u : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star vbar).re)
          (volume.prod volume) :=
        hbd_int _ 1 (Complex.reCLM.continuous.comp_aestronglyMeasurable (hϕ_m.mul_const _)).comp_fst
          (fun z => (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, hϕ_n z.1, one_mul, norm_star]; exact hb_le))
      have hi_v : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ubar * star (ψ z.2)).re)
          (volume.prod volume) :=
        hbd_int _ 1
          (Complex.reCLM.continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.mul
              (Complex.conjCLE.continuous.measurable.comp_aemeasurable hψ_m.aemeasurable).aestronglyMeasurable)).comp_snd
          (fun z => (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, norm_star, hψ_n z.2, mul_one]; exact ha_le))
      have hi_c : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ubar * star vbar).re)
          (volume.prod volume) := hFG_int.mul_const _
      have hexp_pt : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          (1 / 2 : ℝ) * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2) =
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star vbar).re -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ubar * star (ψ z.2)).re +
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ubar * star vbar).re := by
        intro z
        have h1 := complex_one_sub_re_mul_star (hϕ_n z.1) (hψ_n z.2)
        have h2 : (ϕ z.1 * star (ψ z.2)).re =
            ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re +
            (ϕ z.1 * star vbar).re + (ubar * star (ψ z.2)).re - (ubar * star vbar).re := by
          have : ϕ z.1 * star (ψ z.2) =
              (ϕ z.1 - ubar) * star (ψ z.2 - vbar) + ϕ z.1 * star vbar +
              ubar * star (ψ z.2) - ubar * star vbar := by
            rw [star_sub]; ring
          rw [this]; simp
        have h3 : ‖ϕ z.1 - ψ z.2‖ ^ 2 / 2 =
            1 - ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re -
            (ϕ z.1 * star vbar).re - (ubar * star (ψ z.2)).re + (ubar * star vbar).re := by
          linarith [h1, h2]
        calc
          (1 / 2 : ℝ) * (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2)
            = F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (‖ϕ z.1 - ψ z.2‖ ^ 2 / 2) := by ring
          _ = F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
                (1 - ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re -
                  (ϕ z.1 * star vbar).re - (ubar * star (ψ z.2)).re + (ubar * star vbar).re) := by rw [h3]
          _ = _ := by ring
      dsimp only [T]
      have hfactor : 1 / (2 * C_s) *
          (∫ z, F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2
            ∂volume.prod volume) =
          (1 / C_s) * ∫ z, (1 / 2 : ℝ) *
            (F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * ‖ϕ z.1 - ψ z.2‖ ^ 2)
            ∂volume.prod volume := by
        rw [integral_const_mul]; field_simp [hC_pos.ne']
      rw [hfactor]
      simp_rw [hexp_pt]
      have hs1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re) (volume.prod volume) := hFG_int.sub hi_cent
      have hs2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star vbar).re)
          (volume.prod volume) := hs1.sub hi_u
      have hs3 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 *
              ((ϕ z.1 - ubar) * star (ψ z.2 - vbar)).re -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ϕ z.1 * star vbar).re -
            F z.1 * G z.2 * swKernel n e.α e.β e.γ z.1 z.2 * (ubar * star (ψ z.2)).re)
          (volume.prod volume) := hs2.sub hi_v
      rw [integral_add hs3 hi_c, integral_sub hs2 hi_v, integral_sub hs1 hi_u,
        integral_sub hFG_int hi_cent,
        hmarg_u vbar, hmarg_v ubar, integral_mul_const, hFG_val]
      field_simp [hC_pos.ne']
      ring
    -- Apply CouplingContraction and Stability.phase_alignment!
    have hct := hcontr.2 ϕ ψ hϕ_m hψ_m hϕ_n hψ_n
    dsimp only at hct
    rw [hvar_u, hvar_v] at hct
    have hT_low : 1 - (ubar * star vbar).re -
        c₀ * Real.sqrt ((1 - ‖ubar‖ ^ 2) * (1 - ‖vbar‖ ^ 2)) ≤ T := by
      linarith [hT_decomp, hct]
    have hpa := HlsLean.Stability.phase_alignment
      (a := ‖ubar‖) (b := ‖vbar‖) (s := ‖ubar + vbar‖) (z := (ubar * star vbar).re)
      (c₀ := c₀) (T := T)
      ⟨norm_nonneg _, ha_le⟩ ⟨norm_nonneg _, hb_le⟩
      ((Complex.re_le_norm _).trans (by rw [norm_mul, norm_star]))
      (norm_nonneg _)
      (by
        have hsq := complex_norm_sub_sq ubar (-vbar)
        simp only [sub_neg_eq_add, norm_neg, star_neg, mul_neg, Complex.neg_re] at hsq
        linarith)
      hcontr.1 hT_low
    -- Identify LHS = 4 - 2 ‖ubar + vbar‖
    have hsum_eq : (∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q) =
        4 - 2 * ‖ubar + vbar‖ := by
      rw [hvar_c_u ω, hvar_c_v ω, hω_n, one_pow]
      have hre_uv : ((ubar + vbar) * star ω).re = ‖ubar + vbar‖ := by
        have hmul : ω * (‖ubar + vbar‖ : ℂ) = ubar + vbar := unitPhase_mul_norm _
        have hωω : ω * star ω = 1 := complex_mul_star_self hω_n
        calc
          ((ubar + vbar) * star ω).re = ((ω * (‖ubar + vbar‖ : ℂ)) * star ω).re := by rw [hmul]
          _ = ((ω * star ω) * (‖ubar + vbar‖ : ℂ)).re := by ring_nf
          _ = ‖ubar + vbar‖ := by rw [hωω, one_mul, Complex.ofReal_re]
      have hadd_re : (ubar * star ω).re + (vbar * star ω).re = ((ubar + vbar) * star ω).re := by
        rw [add_mul, Complex.add_re]
      linarith
    rw [hsum_eq]
    exact hpa
  -- Combine halign and hT_le: ∫ ‖ϕ - ω‖² F^p + ∫ ‖ψ - ω‖² G^q ≤ (16 / (1 - c₀)) * phaseDeficit + (2 K_pq / (1 - c₀)) * emod
  have hphase_mu_nu : (∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q) ≤
      (2 * K_pq / (1 - c₀)) * emod + (16 / (1 - c₀)) * phaseDeficit e f g := by
    have h1 := halign.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT_le (by norm_num : (0 : ℝ) ≤ 4)) hc₀_pos.le)
    calc
      (∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q)
        ≤ 4 * (4 * phaseDeficit e f g + K_pq / 2 * emod) / (1 - c₀) := h1
      _ = 2 * K_pq / (1 - c₀) * emod + 16 / (1 - c₀) * phaseDeficit e f g := by ring
  -- Note ‖unitPhase (g y) - v‖ = ‖ψ y - ω‖ (since v = ζ * star ω and ψ y = ζ * star (unitPhase (g y)))
  have hψ_dist : ∀ y, ‖unitPhase (g y) - v‖ = ‖ψ y - ω‖ := fun y => by
    have h1 : ψ y - ω = ζ * star (unitPhase (g y) - v) := by
      dsimp only [ψ, v]
      have hζζ : ζ * star ζ = 1 := complex_mul_star_self hζ_n
      rw [star_sub, star_mul, star_star, mul_sub]
      congr 1
      calc
        ω = (ζ * star ζ) * ω := by rw [hζζ, one_mul]
        _ = ζ * (ω * star ζ) := by ring
    rw [h1, norm_mul, hζ_n, one_mul, norm_star]
  -- Step 3: Pointwise triangle inequality for Mazur distance AND weighted phase deviation
  have hmaz_eq_rpow : emod =
      (∫ x, (‖f x‖ ^ (e.p / 2) - F x ^ (e.p / 2)) ^ 2) +
      (∫ y, (‖g y‖ ^ (e.q / 2) - G y ^ (e.q / 2)) ^ 2) := by
    dsimp only [emod]
    congr 1
    · refine integral_congr_ae (hpos_ae.mono fun x hx => ?_)
      dsimp only
      unfold bareMazurMap
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hx.1,
        ← Real.rpow_add_one' (norm_nonneg _) (by linarith [e.p_pos]),
        ← Real.rpow_add_one' hx.1.le (by linarith [e.p_pos]), sub_add_cancel]
    · refine integral_congr_ae (hpos_ae.mono fun y hy => ?_)
      dsimp only
      unfold bareMazurMap
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hy.2,
        ← Real.rpow_add_one' (norm_nonneg _) (by linarith [e.q_pos]),
        ← Real.rpow_add_one' hy.2.le (by linarith [e.q_pos]), sub_add_cancel]
  -- Helper: integrable bounds for the two slots
  have hslot_bounds : ∀ {r : ℝ} (hr : 1 < r) {h : EuclideanSpace ℝ (Fin n) → ℂ}
      {H : EuclideanSpace ℝ (Fin n) → ℝ} {w : ℂ} (hw : ‖w‖ = 1)
      (hh : MemLp h (ENNReal.ofReal r) volume) (hH : MemLp H (ENNReal.ofReal r) volume)
      (hH_pos : ∀ᵐ x, 0 < H x),
      (∫ x, ‖h x‖ ^ r * ‖unitPhase (h x) - w‖ ^ 2) ≤
        8 * (∫ x, (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2) +
          2 * (∫ x, ‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) ∧
      HlsLean.Stability.mazurDistSq volume r h (fun x => w * (H x : ℂ)) ≤
        2 * (∫ x, (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2) +
          2 * (∫ x, ‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) := by
    intro r hr h H w hw hh hH hH_pos
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hph_m : AEStronglyMeasurable (fun x => unitPhase (h x)) volume :=
      (measurable_unitPhase.comp_aemeasurable hh.1.aemeasurable).aestronglyMeasurable
    have hhr_int : Integrable (fun x => ‖h x‖ ^ r) volume := by
      simpa [ENNReal.toReal_ofReal hr0.le] using
        hh.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    have hHr_int : Integrable (fun x => H x ^ r) volume := by
      have hi := hH.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hr0.le] at hi
      exact hi.congr (hH_pos.mono fun x hx => by simp [Real.norm_eq_abs, abs_of_pos hx])
    have hmaz_diff_int : Integrable (fun x => (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2) volume := by
      have h1 : MemLp (fun x => ‖h x‖ ^ (r / 2)) 2 volume := by
        have hm := (hh.norm.1.aemeasurable.pow_const (r / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        refine hhr_int.congr (ae_of_all _ fun x => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h2 : MemLp (fun x => H x ^ (r / 2)) 2 volume := by
        have hm := (hH.1.aemeasurable.pow_const (r / 2)).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
        refine hHr_int.congr (hH_pos.mono fun x hx => ?_)
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
          ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (h1.sub h2).integrable_norm_rpow (by norm_num) (by norm_num)
    have hH_ph_int : Integrable (fun x => ‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) volume := by
      refine (hHr_int.const_mul 4).mono'
        (((hph_m.sub aestronglyMeasurable_const).norm.pow 2).mul
          (hH.1.aemeasurable.pow_const r).aestronglyMeasurable) ?_
      filter_upwards [hH_pos] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.le _))]
      have h4 : ‖unitPhase (h x) - w‖ ^ 2 ≤ 4 := by
        have hle : ‖unitPhase (h x) - w‖ ≤ 2 :=
          (norm_sub_le (unitPhase (h x)) w).trans (by linarith [unitPhase_norm (h x), hw])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hx r).le
    have hh_ph_int : Integrable (fun x => ‖h x‖ ^ r * ‖unitPhase (h x) - w‖ ^ 2) volume := by
      refine (hhr_int.const_mul 4).mono'
        ((hh.norm.1.aemeasurable.pow_const r).aestronglyMeasurable.mul
          ((hph_m.sub aestronglyMeasurable_const).norm.pow 2))
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
      have h4 : ‖unitPhase (h x) - w‖ ^ 2 ≤ 4 := by
        have hle : ‖unitPhase (h x) - w‖ ≤ 2 :=
          (norm_sub_le (unitPhase (h x)) w).trans (by linarith [unitPhase_norm (h x), hw])
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
      calc
        ‖h x‖ ^ r * ‖unitPhase (h x) - w‖ ^ 2 ≤ ‖h x‖ ^ r * 4 :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (norm_nonneg (h x)) r)
        _ = 4 * ‖h x‖ ^ r := mul_comm _ _
    have hmaz_C_int : Integrable (fun x =>
        ‖HlsLean.Stability.mazur r (h x) - HlsLean.Stability.mazur r (w * (H x : ℂ))‖ ^ 2) volume := by
      have hH_C : MemLp (fun x => w * (H x : ℂ)) (ENNReal.ofReal r) volume :=
        (memLp_ofReal_comp hH).const_mul w
      have hsub := (HlsLean.Stability.radial_mem hr0 two_pos hh).sub
        (HlsLean.Stability.radial_mem hr0 two_pos hH_C)
      simpa [HlsLean.Stability.mazur, Real.rpow_two] using
        HlsLean.Stability.moment_int two_pos hsub
    constructor
    · have hpt : ∀ᵐ x, ‖h x‖ ^ r * ‖unitPhase (h x) - w‖ ^ 2 ≤
          8 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 + 2 * (‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) := by
        filter_upwards [hH_pos] with x hx
        have hsq_h : ‖h x‖ ^ r = (‖h x‖ ^ (r / 2)) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ two_ne_zero]
        have hsq_H : H x ^ r = (H x ^ (r / 2)) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ two_ne_zero]
        have h4 : ‖unitPhase (h x) - w‖ ^ 2 ≤ 4 := by
          have hle : ‖unitPhase (h x) - w‖ ≤ 2 :=
            (norm_sub_le (unitPhase (h x)) w).trans (by linarith [unitPhase_norm (h x), hw])
          exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by norm_num)
        have htri : (‖h x‖ ^ (r / 2)) ^ 2 ≤
            2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 + 2 * (H x ^ (r / 2)) ^ 2 := by
          nlinarith only [sq_nonneg (‖h x‖ ^ (r / 2) - 2 * H x ^ (r / 2))]
        rw [hsq_h, hsq_H]
        calc
          (‖h x‖ ^ (r / 2)) ^ 2 * ‖unitPhase (h x) - w‖ ^ 2
            ≤ (2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 + 2 * (H x ^ (r / 2)) ^ 2) *
                ‖unitPhase (h x) - w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right htri (sq_nonneg _)
          _ = 2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 * ‖unitPhase (h x) - w‖ ^ 2 +
                2 * (‖unitPhase (h x) - w‖ ^ 2 * (H x ^ (r / 2)) ^ 2) := by ring
          _ ≤ 2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 * 4 +
                2 * (‖unitPhase (h x) - w‖ ^ 2 * (H x ^ (r / 2)) ^ 2) := by
              gcongr
          _ = 8 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 +
                2 * (‖unitPhase (h x) - w‖ ^ 2 * (H x ^ (r / 2)) ^ 2) := by ring
      have hrhs1 : Integrable (fun x =>
          8 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 +
            2 * (‖unitPhase (h x) - w‖ ^ 2 * H x ^ r)) volume :=
        (hmaz_diff_int.const_mul 8).add (hH_ph_int.const_mul 2)
      have hi := integral_mono_ae hh_ph_int hrhs1 hpt
      rw [integral_add (hmaz_diff_int.const_mul 8) (hH_ph_int.const_mul 2),
        integral_const_mul, integral_const_mul] at hi
      exact hi
    · unfold HlsLean.Stability.mazurDistSq
      have hpt : ∀ᵐ x, ‖HlsLean.Stability.mazur r (h x) - HlsLean.Stability.mazur r (w * (H x : ℂ))‖ ^ 2 ≤
          2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 + 2 * (‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) := by
        filter_upwards [hH_pos] with x hx
        have hmh : HlsLean.Stability.mazur r (h x) = ((‖h x‖ ^ (r / 2) : ℝ) : ℂ) * unitPhase (h x) := by
          unfold HlsLean.Stability.mazur HlsLean.Stability.radial
          rw [Complex.real_smul]
          nth_rw 2 [← unitPhase_mul_norm (h x)]
          have : ((‖h x‖ ^ (r / 2 - 1) : ℝ) : ℂ) * (unitPhase (h x) * (‖h x‖ : ℂ)) =
              ((‖h x‖ ^ (r / 2 - 1) * ‖h x‖ : ℝ) : ℂ) * unitPhase (h x) := by push_cast; ring
          rw [this, ← Real.rpow_add_one' (norm_nonneg _) (by linarith [hr0]), sub_add_cancel]
        have hmH : HlsLean.Stability.mazur r (w * (H x : ℂ)) = ((H x ^ (r / 2) : ℝ) : ℂ) * w := by
          unfold HlsLean.Stability.mazur HlsLean.Stability.radial
          rw [Complex.real_smul, norm_mul, hw, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hx.le]
          have : ((H x ^ (r / 2 - 1) : ℝ) : ℂ) * (w * (H x : ℂ)) =
              ((H x ^ (r / 2 - 1) * H x : ℝ) : ℂ) * w := by push_cast; ring
          rw [this, ← Real.rpow_add_one' hx.le (by linarith [hr0]), sub_add_cancel]
        rw [hmh, hmH]
        have hsplit : ((‖h x‖ ^ (r / 2) : ℝ) : ℂ) * unitPhase (h x) - ((H x ^ (r / 2) : ℝ) : ℂ) * w =
            ((‖h x‖ ^ (r / 2) - H x ^ (r / 2) : ℝ) : ℂ) * unitPhase (h x) +
              ((H x ^ (r / 2) : ℝ) : ℂ) * (unitPhase (h x) - w) := by push_cast; ring
        rw [hsplit]
        have htri := norm_add_le
          (((‖h x‖ ^ (r / 2) - H x ^ (r / 2) : ℝ) : ℂ) * unitPhase (h x))
          (((H x ^ (r / 2) : ℝ) : ℂ) * (unitPhase (h x) - w))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, unitPhase_norm, mul_one,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at htri
        have hsq_H : (H x ^ (r / 2)) ^ 2 = H x ^ r := by
          rw [← Real.rpow_two, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ two_ne_zero]
        have hsq1 : ‖((‖h x‖ ^ (r / 2) - H x ^ (r / 2) : ℝ) : ℂ) * unitPhase (h x) +
              ((H x ^ (r / 2) : ℝ) : ℂ) * (unitPhase (h x) - w)‖ ^ 2 ≤
            (|‖h x‖ ^ (r / 2) - H x ^ (r / 2)| +
              H x ^ (r / 2) * ‖unitPhase (h x) - w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (|‖h x‖ ^ (r / 2) - H x ^ (r / 2)| +
              H x ^ (r / 2) * ‖unitPhase (h x) - w‖) ^ 2 ≤
            2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 +
              2 * (‖unitPhase (h x) - w‖ ^ 2 * H x ^ r) := by
          have ha2 : |‖h x‖ ^ (r / 2) - H x ^ (r / 2)| ^ 2 = (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 :=
            sq_abs _
          have hb2 : (H x ^ (r / 2) * ‖unitPhase (h x) - w‖) ^ 2 =
              ‖unitPhase (h x) - w‖ ^ 2 * H x ^ r := by
            rw [mul_pow, hsq_H, mul_comm]
          nlinarith only [ha2, hb2, sq_nonneg (|‖h x‖ ^ (r / 2) - H x ^ (r / 2)| -
            H x ^ (r / 2) * ‖unitPhase (h x) - w‖)]
        exact hsq1.trans hsq2
      have hrhs2 : Integrable (fun x =>
          2 * (‖h x‖ ^ (r / 2) - H x ^ (r / 2)) ^ 2 +
            2 * (‖unitPhase (h x) - w‖ ^ 2 * H x ^ r)) volume :=
        (hmaz_diff_int.const_mul 2).add (hH_ph_int.const_mul 2)
      have hi := integral_mono_ae hmaz_C_int hrhs2 hpt
      rw [integral_add (hmaz_diff_int.const_mul 2) (hH_ph_int.const_mul 2),
        integral_const_mul, integral_const_mul] at hi
      exact hi
  -- Reality preservation: if f and g are real-valued, u and v are real (im = 0)!
  have hreal_im : (∀ x, (f x).im = 0) → (∀ y, (g y).im = 0) → u.im = 0 ∧ v.im = 0 := by
    intro hfi hgi
    have hI_im : (swFunctionalComplex e f g).im = 0 := by
      have hintC := swProd_complex_integrable_of_memLp e hf hg
      have h1 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hintC
      dsimp only [Complex.imCLM_apply] at h1
      unfold swFunctionalComplex
      rw [← h1]
      have h0 : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          (f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2).im) = fun _ => (0 : ℝ) := by
        funext z
        simp [Complex.mul_im, hfi z.1, hgi z.2]
      rw [h0, integral_zero]
    have hζ_im : ζ.im = 0 := by
      have hI_eq : swFunctionalComplex e f g = ((swFunctionalComplex e f g).re : ℂ) :=
        Complex.ext rfl (by simp [hI_im])
      dsimp only [ζ]; rw [hI_eq]; exact unitPhase_ofReal_im _
    have hϕ_im : ∀ x, (ϕ x).im = 0 := fun x => by
      have hx : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [hfi x])
      dsimp only [ϕ]; rw [hx]; exact unitPhase_ofReal_im _
    have hψ_im : ∀ y, (ψ y).im = 0 := fun y => by
      have hy : g y = ((g y).re : ℂ) := Complex.ext rfl (by simp [hgi y])
      have hgy_im : (unitPhase (g y)).im = 0 := by rw [hy]; exact unitPhase_ofReal_im _
      dsimp only [ψ]
      simp [Complex.mul_im, hζ_im, hgy_im]
    have hubar_im : ubar.im = 0 := by
      have hϕF_int : Integrable (fun x => ϕ x * ((F x ^ e.p : ℝ) : ℂ)) volume := by
        refine hFp_int.mono'
          (hϕ_m.mul (aemeasurable_ofReal_comp (hGext.1.1.1.aemeasurable.pow_const e.p)).aestronglyMeasurable) ?_
        filter_upwards [hpos_ae] with x hx
        rw [norm_mul, hϕ_n x, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le]
      have h1 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hϕF_int
      dsimp only [Complex.imCLM_apply] at h1
      rw [← h1]
      have h0 : (fun x => (ϕ x * ((F x ^ e.p : ℝ) : ℂ)).im) = fun _ => (0 : ℝ) := by
        funext x; simp [Complex.mul_im, hϕ_im x]
      rw [h0, integral_zero]
    have hvbar_im : vbar.im = 0 := by
      have hψG_int : Integrable (fun y => ψ y * ((G y ^ e.q : ℝ) : ℂ)) volume := by
        refine hGq_int.mono'
          (hψ_m.mul (aemeasurable_ofReal_comp (hGext.1.2.1.1.aemeasurable.pow_const e.q)).aestronglyMeasurable) ?_
        filter_upwards [hpos_ae] with y hy
        rw [norm_mul, hψ_n y, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos hy.2 _).le]
      have h1 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hψG_int
      dsimp only [Complex.imCLM_apply] at h1
      rw [← h1]
      have h0 : (fun y => (ψ y * ((G y ^ e.q : ℝ) : ℂ)).im) = fun _ => (0 : ℝ) := by
        funext y; simp [Complex.mul_im, hψ_im y]
      rw [h0, integral_zero]
    have hu_im : u.im = 0 := by
      have huv : ubar + vbar = (((ubar + vbar).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simp [hubar_im, hvbar_im])
      dsimp only [u, ω]; rw [huv]; exact unitPhase_ofReal_im _
    have hv_im : v.im = 0 := by
      have hω_im : ω.im = 0 := hu_im
      dsimp only [v]; simp [Complex.mul_im, hζ_im, hω_im]
    exact ⟨hu_im, hv_im⟩
  -- Assemble both final inequalities
  obtain ⟨hdev_f, hmaz_f⟩ := hslot_bounds e.hp hu_n hf hGext.1.1 (hpos_ae.mono fun _ h => h.1)
  obtain ⟨hdev_g, hmaz_g⟩ := hslot_bounds e.hq hv_n hg hGext.1.2.1 (hpos_ae.mono fun _ h => h.2)
  have hdev_g' : (∫ y, ‖unitPhase (g y) - v‖ ^ 2 * G y ^ e.q) = ∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q := by
    simp_rw [hψ_dist]
  rw [hdev_g'] at hdev_g hmaz_g
  refine ⟨u, v, hu_n, hv_n, hreal_im, ?_, ?_⟩
  · calc
      (∫ x, ‖f x‖ ^ e.p * ‖unitPhase (f x) - u‖ ^ 2) +
          (∫ y, ‖g y‖ ^ e.q * ‖unitPhase (g y) - v‖ ^ 2)
        ≤ 8 * emod + 2 * ((∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q)) := by
          rw [hmaz_eq_rpow]; linarith
      _ ≤ 8 * emod + 2 * ((2 * K_pq / (1 - c₀)) * emod + (16 / (1 - c₀)) * phaseDeficit e f g) := by
          linarith [hphase_mu_nu]
      _ = (8 + 4 * K_pq / (1 - c₀)) * emod + (32 / (1 - c₀)) * phaseDeficit e f g := by ring
  · calc
      HlsLean.Stability.mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
          HlsLean.Stability.mazurDistSq volume e.q g (fun y => v * (G y : ℂ))
        ≤ 2 * emod + 2 * ((∫ x, ‖ϕ x - ω‖ ^ 2 * F x ^ e.p) + (∫ y, ‖ψ y - ω‖ ^ 2 * G y ^ e.q)) := by
          rw [hmaz_eq_rpow]; linarith
      _ ≤ 2 * emod + 2 * ((2 * K_pq / (1 - c₀)) * emod + (16 / (1 - c₀)) * phaseDeficit e f g) := by
          linarith [hphase_mu_nu]
      _ = (2 + 4 * K_pq / (1 - c₀)) * emod + (32 / (1 - c₀)) * phaseDeficit e f g := by ring

/-- **Real Sign Deviation & Signed Mazur Control at Any Extremizer `(F, G)`:**
Specialization of `complex_phase_deviation_control` to arbitrary sign-changing real functions
`f ∈ L^p(ℝⁿ, ℝ), g ∈ L^q(ℝⁿ, ℝ)`, producing explicit constant signs `s₁, s₂ ∈ {-1, 1}`. -/
theorem real_sign_deviation_control {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : ℝ}
    (hext : IsBareExtremal e F G) (hcontr : CouplingContraction e F G c₀)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    let K_pq : ℝ := max (phaseCutConst e.p) (phaseCutConst e.q)
    let emod : ℝ :=
      (∫ x, (bareMazurMap e.p |f x| - bareMazurMap e.p (F x)) ^ 2) +
      (∫ y, (bareMazurMap e.q |g y| - bareMazurMap e.q (G y)) ^ 2)
    let phDef : ℝ :=
      (swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) -
        |swFunctional n e.α e.β e.γ f g|) / (sharpSWConstant e).toReal
    ∃ s₁ s₂ : ℝ, s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
      HlsLean.Stability.mazurDistSq volume e.p f (fun x => s₁ * F x) +
        HlsLean.Stability.mazurDistSq volume e.q g (fun y => s₂ * G y) ≤
        (2 + 4 * K_pq / (1 - c₀)) * emod + (32 / (1 - c₀)) * phDef := by
  intro K_pq emod phDef
  obtain ⟨u, v, hu_n, hv_n, hreal, _, hmaz⟩ :=
    complex_phase_deviation_control e hext hcontr (memLp_ofReal_comp hf) (memLp_ofReal_comp hg)
  obtain ⟨hu_im, hv_im⟩ := hreal (fun x => Complex.ofReal_im (f x)) (fun y => Complex.ofReal_im (g y))
  have hs_mem : ∀ {w : ℂ}, ‖w‖ = 1 → w.im = 0 → w.re ∈ ({-1, 1} : Set ℝ) ∧ w = (w.re : ℂ) := by
    intro w hw him
    have hsq := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, him, hw] at hsq
    refine ⟨?_, Complex.ext rfl (by simp [him])⟩
    rcases sq_eq_one_iff.mp (show w.re ^ 2 = 1 by nlinarith) with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨hs₁, hu_eq⟩ := hs_mem hu_n hu_im
  obtain ⟨hs₂, hv_eq⟩ := hs_mem hv_n hv_im
  refine ⟨u.re, v.re, hs₁, hs₂, ?_⟩
  have hph_eq : phaseDeficit e (fun x => (f x : ℂ)) (fun y => (g y : ℂ)) = phDef := by
    unfold phaseDeficit
    rw [norm_swFunctionalComplex_ofReal e (swProd_real_integrable_of_memLp e hf hg)]
    simp only [Complex.norm_real, Real.norm_eq_abs, phDef]
  have hmaz_real : ∀ {r : ℝ} (h H : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ),
      HlsLean.Stability.mazurDistSq volume r h (fun x => s * H x) =
      HlsLean.Stability.mazurDistSq volume r (fun x => (h x : ℂ)) (fun x => (s : ℂ) * (H x : ℂ)) := by
    intro r h H s
    unfold HlsLean.Stability.mazurDistSq HlsLean.Stability.mazur HlsLean.Stability.radial
    congr 1; funext x
    have hnorm_sH : ‖(s : ℂ) * (H x : ℂ)‖ = |s * H x| := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_sH]
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.real_smul, smul_eq_mul]
    rw [show ((|h x| ^ (r / 2 - 1) : ℝ) : ℂ) * (h x : ℂ) -
          ((|s * H x| ^ (r / 2 - 1) : ℝ) : ℂ) * ((s : ℂ) * (H x : ℂ)) =
          ((|h x| ^ (r / 2 - 1) * h x - |s * H x| ^ (r / 2 - 1) * (s * H x) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hmaz_real f F u.re, hmaz_real g G v.re, ← hu_eq, ← hv_eq]
  simpa only [Complex.norm_real, Real.norm_eq_abs, hph_eq] using hmaz

/-- **FLAGSHIP COMPLEX BIANCHI–EGNELL TRANSFER (`ℂ`):**
Given any nonnegative Bianchi–Egnell stability constant `c_nn > 0` on `ℝⁿ`, nonnegative
extremizer existence, and nonnegative orbit uniqueness (all proved unconditionally for `α ≤ 2`),
there exist explicit positive constants `c_ℂ > 0` and `c_Lp > 0` such that for EVERY complex
unit-norm pair `(f, g) ∈ L^p(ℝⁿ, ℂ) × L^q(ℝⁿ, ℂ)`:
1. `c_ℂ * complexMazurDistSq e f g ≤ complexDeficit e f g`, and
2. `c_Lp * complexLpPowerDist e f g ≤ complexDeficit e f g`! -/
theorem complex_bianchi_egnell_of_nonneg {n : ℕ} (e : BareExponents n)
    (hex : ∃ F₀ G₀, IsBareExtremal e F₀ G₀)
    (huniq : ∀ F₁ G₁ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₁ G₁ → IsBareExtremal e F₂ G₂ → SameNormalizedOrbit e F₁ G₁ F₂ G₂)
    {c_nn : ℝ} (hc_nn : 0 < c_nn)
    (hstab : ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable F volume → AEMeasurable G volume →
      (∀ᵐ x, 0 ≤ F x) → (∀ᵐ y, 0 ≤ G y) →
      eLpNorm F (ENNReal.ofReal e.p) volume = 1 →
      eLpNorm G (ENNReal.ofReal e.q) volume = 1 →
      c_nn * bareMazurDistSq e F G ≤ bianchiEgnellDeficit e F G) :
    ∃ c_C > (0 : ℝ), ∃ c_Lp > (0 : ℝ),
      ∀ (f g : EuclideanSpace ℝ (Fin n) → ℂ),
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        c_C * complexMazurDistSq e f g ≤ complexDeficit e f g ∧
        c_Lp * complexLpPowerDist e f g ≤ complexDeficit e f g := by
  obtain ⟨F₀, G₀, hFG₀⟩ := hex
  obtain ⟨c₀, hcontr₀⟩ := extremizer_coupling_contraction e hFG₀
  have hc₀_pos : 0 < 1 - c₀ := sub_pos.mpr hcontr₀.1.2
  let K_pq : ℝ := max (phaseCutConst e.p) (phaseCutConst e.q)
  have hKpq_pos : 0 < K_pq := (phaseCutConst_pos e.p_pos).trans_le (le_max_left _ _)
  let M_mod : ℝ := (2 + 4 * K_pq / (1 - c₀)) / c_nn
  let M_ph : ℝ := 32 / (1 - c₀)
  let M : ℝ := max M_mod M_ph
  have hM_pos : 0 < M := (div_pos (by norm_num) hc₀_pos).trans_le (le_max_right _ _)
  let c_C : ℝ := M⁻¹
  have hc_C : 0 < c_C := inv_pos.mpr hM_pos
  let C_comp : ℝ := max (HlsLean.Stability.comparison 2 e.p) (HlsLean.Stability.comparison 2 e.q)
  have hC_comp : 0 < C_comp :=
    (HlsLean.Stability.comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  refine ⟨c_C, hc_C, c_C / C_comp, div_pos hc_C hC_comp, ?_⟩
  intro f g hfm hgm hfn hgn
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hfm.aestronglyMeasurable, hfn.trans_lt ENNReal.one_lt_top⟩
  have hg_mem : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hgm.aestronglyMeasurable, hgn.trans_lt ENNReal.one_lt_top⟩
  have hfn' : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal e.p) volume = 1 := by
    simpa [eLpNorm_norm] using hfn
  have hgn' : eLpNorm (fun y => ‖g y‖) (ENNReal.ofReal e.q) volume = 1 := by
    simpa [eLpNorm_norm] using hgn
  -- Complex orbit set O_C for sharp_hls_stability
  let O_C : Set ((EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ)) :=
    {z | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
      IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      z = (fun x => u * (F x : ℂ), fun y => v * (G y : ℂ))}
  have hO_ne : O_C.Nonempty := ⟨(fun x => (1 : ℂ) * (F₀ x : ℂ), fun y => (1 : ℂ) * (G₀ y : ℂ)),
    F₀, G₀, 1, 1, hFG₀, norm_one, norm_one, rfl⟩
  have hO_unit : ∀ z ∈ O_C, HlsLean.Global.UnitLp volume e.p z.1 ∧
      HlsLean.Global.UnitLp volume e.q z.2 := by
    rintro _ ⟨F, G, u, v, hFG, hu, hv, rfl⟩
    have hGext := (isBareExtremal_iff_global_extremal e F G).mp hFG
    refine ⟨⟨(memLp_ofReal_comp hGext.1.1).const_mul u, ?_⟩,
      ⟨(memLp_ofReal_comp hGext.1.2.1).const_mul v, ?_⟩⟩
    · unfold HlsLean.Stability.moment
      simpa only [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
        BareExponents.toGlobal_p] using hGext.1.2.2.1
    · unfold HlsLean.Stability.moment
      simpa only [norm_mul, hv, one_mul, Complex.norm_real, Real.norm_eq_abs,
        BareExponents.toGlobal_r] using hGext.1.2.2.2
  have hmaz_glb : IsGLB (HlsLean.Global.mazurCost volume e.p e.q f g '' O_C)
      (complexMazurDistSq e f g) := by
    have hset : HlsLean.Global.mazurCost volume e.p e.q f g '' O_C =
        {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = HlsLean.Stability.mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
              HlsLean.Stability.mazurDistSq volume e.q g (fun y => v * (G y : ℂ))} := by
      ext d; constructor
      · rintro ⟨_, ⟨F, G, u, v, hFG, hu, hv, rfl⟩, rfl⟩
        exact ⟨F, G, u, v, hFG, hu, hv, rfl⟩
      · rintro ⟨F, G, u, v, hFG, hu, hv, rfl⟩
        exact ⟨(_, _), ⟨F, G, u, v, hFG, hu, hv, rfl⟩, rfl⟩
    rw [complexMazurDistSq, ← hset]
    refine isGLB_csInf (hO_ne.image _) ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hpow_glb : IsGLB (HlsLean.Global.powerCost volume e.p e.q f g '' O_C)
      (complexLpPowerDist e f g) := by
    have hset : HlsLean.Global.powerCost volume e.p e.q f g '' O_C =
        {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = HlsLean.Global.powerCost volume e.p e.q f g
            (fun x => u * (F x : ℂ), fun y => v * (G y : ℂ))} := by
      ext d; constructor
      · rintro ⟨_, ⟨F, G, u, v, hFG, hu, hv, rfl⟩, rfl⟩
        exact ⟨F, G, u, v, hFG, hu, hv, rfl⟩
      · rintro ⟨F, G, u, v, hFG, hu, hv, rfl⟩
        exact ⟨(_, _), ⟨F, G, u, v, hFG, hu, hv, rfl⟩, rfl⟩
    rw [complexLpPowerDist, ← hset]
    refine isGLB_csInf (hO_ne.image _) ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact add_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (HlsLean.Stability.moment_nonneg _ _ _) _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (HlsLean.Stability.moment_nonneg _ _ _) _) _)
  -- Step 1: Prove c_C * complexMazurDistSq e f g ≤ complexDeficit e f g
  have hmaz_bound : c_C * complexMazurDistSq e f g ≤ complexDeficit e f g := by
    obtain ⟨hdecomp, hD_nn, hph_nn⟩ := complex_deficit_decomp e hf_mem hg_mem hfn hgn
    have hstab_mod := hstab (fun x => ‖f x‖) (fun y => ‖g y‖)
      hf_mem.norm.1.aemeasurable hg_mem.norm.1.aemeasurable
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hfn' hgn'
    -- Bound complexMazurDistSq by (2 + 4 K_pq/(1-c₀)) * bareMazurDistSq + (32/(1-c₀)) * phaseDeficit
    have hle_inf : complexMazurDistSq e f g ≤
        (2 + 4 * K_pq / (1 - c₀)) * bareMazurDistSq e (fun x => ‖f x‖) (fun y => ‖g y‖) +
          (32 / (1 - c₀)) * phaseDeficit e f g := by
      have hfactor_pos : 0 < 2 + 4 * K_pq / (1 - c₀) := by positivity
      rw [← sub_le_iff_le_add, ← div_le_iff₀' hfactor_pos]
      -- Show (complexMazurDistSq - M_ph * phaseDeficit) / (2 + 4 K_pq/(1-c₀)) is a lower bound for bareMazurDistSq set
      unfold bareMazurDistSq
      refine le_csInf ⟨_, F₀, G₀, hFG₀, rfl⟩ ?_
      rintro d ⟨F, G, hFG, rfl⟩
      rw [div_le_iff₀' hfactor_pos, sub_le_iff_le_add]
      have hcontr_FG : CouplingContraction e F G c₀ :=
        couplingContraction_of_orbit e hFG₀.2.2.1 hFG₀.2.2.2.1 (huniq F₀ G₀ F G hFG₀ hFG) hcontr₀
      obtain ⟨u, v, hu, hv, _, _, hmaz_uv⟩ :=
        complex_phase_deviation_control e hFG hcontr_FG hf_mem hg_mem
      have hdist_le : complexMazurDistSq e f g ≤
          HlsLean.Stability.mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
            HlsLean.Stability.mazurDistSq volume e.q g (fun y => v * (G y : ℂ)) :=
        hmaz_glb.1 ⟨(fun x => u * (F x : ℂ), fun y => v * (G y : ℂ)),
          ⟨F, G, u, v, hFG, hu, hv, rfl⟩, rfl⟩
      exact hdist_le.trans hmaz_uv
    have hbare_le : bareMazurDistSq e (fun x => ‖f x‖) (fun y => ‖g y‖) ≤
        bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) / c_nn :=
      (le_div_iff₀' hc_nn).mpr hstab_mod
    have hcomb : complexMazurDistSq e f g ≤ M * complexDeficit e f g := by
      calc
        complexMazurDistSq e f g
          ≤ (2 + 4 * K_pq / (1 - c₀)) * (bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) / c_nn) +
              (32 / (1 - c₀)) * phaseDeficit e f g := by
            have hfp : 0 ≤ 2 + 4 * K_pq / (1 - c₀) := by positivity
            linarith [mul_le_mul_of_nonneg_left hbare_le hfp]
        _ = M_mod * bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) +
              M_ph * phaseDeficit e f g := by dsimp only [M_mod, M_ph]; ring
        _ ≤ M * bianchiEgnellDeficit e (fun x => ‖f x‖) (fun y => ‖g y‖) +
              M * phaseDeficit e f g :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_nn)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hph_nn)
        _ = M * complexDeficit e f g := by rw [← mul_add, ← hdecomp]
    calc
      c_C * complexMazurDistSq e f g ≤ M⁻¹ * (M * complexDeficit e f g) :=
        mul_le_mul_of_nonneg_left hcomb hc_C.le
      _ = complexDeficit e f g := inv_mul_cancel_left₀ hM_pos.ne' _
  -- Step 2: Transfer to optimal-power L^p × L^q via Global.sharp_hls_stability (on E = ℂ!)
  have hf_unit : HlsLean.Global.UnitLp volume e.p f := by
    refine ⟨hf_mem, ?_⟩
    have := ((eLpNorm_eq_one_iff_memLp_integral e.p_pos hf_mem.norm.1.aemeasurable).mp hfn').2
    simpa only [HlsLean.Stability.moment, abs_of_nonneg (norm_nonneg _)] using this
  have hg_unit : HlsLean.Global.UnitLp volume e.q g := by
    refine ⟨hg_mem, ?_⟩
    have := ((eLpNorm_eq_one_iff_memLp_integral e.q_pos hg_mem.norm.1.aemeasurable).mp hgn').2
    simpa only [HlsLean.Stability.moment, abs_of_nonneg (norm_nonneg _)] using this
  have hpow_bound := (HlsLean.Global.sharp_hls_stability e.hp e.hq hf_unit hg_unit
    hO_unit hc_C hmaz_bound hmaz_glb hpow_glb).2
  exact ⟨hmaz_bound, hpow_bound⟩

/-- **FLAGSHIP SIGNED REAL BIANCHI–EGNELL TRANSFER (`ℝ`):**
Same quantitative transfer to arbitrary (possibly sign-changing) real unit-norm pairs
`(f, g) ∈ L^p(ℝⁿ, ℝ) × L^q(ℝⁿ, ℝ)`, with explicit positive constants for both
`signedRealMazurDistSq` and `signedRealLpPowerDist`! -/
theorem real_bianchi_egnell_of_nonneg {n : ℕ} (e : BareExponents n)
    (hex : ∃ F₀ G₀, IsBareExtremal e F₀ G₀)
    (huniq : ∀ F₁ G₁ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₁ G₁ → IsBareExtremal e F₂ G₂ → SameNormalizedOrbit e F₁ G₁ F₂ G₂)
    {c_nn : ℝ} (hc_nn : 0 < c_nn)
    (hstab : ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable F volume → AEMeasurable G volume →
      (∀ᵐ x, 0 ≤ F x) → (∀ᵐ y, 0 ≤ G y) →
      eLpNorm F (ENNReal.ofReal e.p) volume = 1 →
      eLpNorm G (ENNReal.ofReal e.q) volume = 1 →
      c_nn * bareMazurDistSq e F G ≤ bianchiEgnellDeficit e F G) :
    ∃ c_R > (0 : ℝ), ∃ c_Lp > (0 : ℝ),
      ∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ),
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        c_R * signedRealMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
        c_Lp * signedRealLpPowerDist e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨F₀, G₀, hFG₀⟩ := hex
  obtain ⟨c₀, hcontr₀⟩ := extremizer_coupling_contraction e hFG₀
  have hc₀_pos : 0 < 1 - c₀ := sub_pos.mpr hcontr₀.1.2
  let K_pq : ℝ := max (phaseCutConst e.p) (phaseCutConst e.q)
  let M_mod : ℝ := (2 + 4 * K_pq / (1 - c₀)) / c_nn
  let M_ph : ℝ := 32 / (1 - c₀)
  let M : ℝ := max M_mod M_ph
  have hM_pos : 0 < M := (div_pos (by norm_num) hc₀_pos).trans_le (le_max_right _ _)
  let c_R : ℝ := M⁻¹
  have hc_R : 0 < c_R := inv_pos.mpr hM_pos
  let C_comp : ℝ := max (HlsLean.Stability.comparison 2 e.p) (HlsLean.Stability.comparison 2 e.q)
  have hC_comp : 0 < C_comp :=
    (HlsLean.Stability.comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  refine ⟨c_R, hc_R, c_R / C_comp, div_pos hc_R hC_comp, ?_⟩
  intro f g hfm hgm hfn hgn
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hfm.aestronglyMeasurable, hfn.trans_lt ENNReal.one_lt_top⟩
  have hg_mem : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hgm.aestronglyMeasurable, hgn.trans_lt ENNReal.one_lt_top⟩
  have hfn' : eLpNorm (fun x => |f x|) (ENNReal.ofReal e.p) volume = 1 := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (μ := volume) (p := ENNReal.ofReal e.p)
      (f := f)).trans hfn
  have hgn' : eLpNorm (fun y => |g y|) (ENNReal.ofReal e.q) volume = 1 := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (μ := volume) (p := ENNReal.ofReal e.q)
      (f := g)).trans hgn
  let O_R : Set ((EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ)) :=
    {z | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s₁ s₂ : ℝ),
      IsBareExtremal e F G ∧ s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
      z = (fun x => s₁ * F x, fun y => s₂ * G y)}
  have hO_ne : O_R.Nonempty := ⟨(fun x => 1 * F₀ x, fun y => 1 * G₀ y),
    F₀, G₀, 1, 1, hFG₀, Or.inr rfl, Or.inr rfl, rfl⟩
  have hO_unit : ∀ z ∈ O_R, HlsLean.Global.UnitLp volume e.p z.1 ∧
      HlsLean.Global.UnitLp volume e.q z.2 := by
    rintro _ ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩
    have hGext := (isBareExtremal_iff_global_extremal e F G).mp hFG
    have ha1 : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have ha2 : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    refine ⟨⟨hGext.1.1.const_mul s₁, ?_⟩, ⟨hGext.1.2.1.const_mul s₂, ?_⟩⟩
    · unfold HlsLean.Stability.moment
      simpa only [Real.norm_eq_abs, abs_mul, ha1, one_mul, BareExponents.toGlobal_p] using hGext.1.2.2.1
    · unfold HlsLean.Stability.moment
      simpa only [Real.norm_eq_abs, abs_mul, ha2, one_mul, BareExponents.toGlobal_r] using hGext.1.2.2.2
  have hmaz_glb : IsGLB (HlsLean.Global.mazurCost volume e.p e.q f g '' O_R)
      (signedRealMazurDistSq e f g) := by
    have hset : HlsLean.Global.mazurCost volume e.p e.q f g '' O_R =
        {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s₁ s₂ : ℝ),
          IsBareExtremal e F G ∧ s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
          d = HlsLean.Stability.mazurDistSq volume e.p f (fun x => s₁ * F x) +
              HlsLean.Stability.mazurDistSq volume e.q g (fun y => s₂ * G y)} := by
      ext d; constructor
      · rintro ⟨_, ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩, rfl⟩
        exact ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩
      · rintro ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩
        exact ⟨(_, _), ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩, rfl⟩
    rw [signedRealMazurDistSq, ← hset]
    refine isGLB_csInf (hO_ne.image _) ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hpow_glb : IsGLB (HlsLean.Global.powerCost volume e.p e.q f g '' O_R)
      (signedRealLpPowerDist e f g) := by
    have hset : HlsLean.Global.powerCost volume e.p e.q f g '' O_R =
        {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s₁ s₂ : ℝ),
          IsBareExtremal e F G ∧ s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
          d = HlsLean.Global.powerCost volume e.p e.q f g
            (fun x => s₁ * F x, fun y => s₂ * G y)} := by
      ext d; constructor
      · rintro ⟨_, ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩, rfl⟩
        exact ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩
      · rintro ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩
        exact ⟨(_, _), ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩, rfl⟩
    rw [signedRealLpPowerDist, ← hset]
    refine isGLB_csInf (hO_ne.image _) ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact add_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (HlsLean.Stability.moment_nonneg _ _ _) _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (HlsLean.Stability.moment_nonneg _ _ _) _) _)
  -- Step 1: Prove c_R * signedRealMazurDistSq e f g ≤ bianchiEgnellDeficit e f g
  have hmaz_bound : c_R * signedRealMazurDistSq e f g ≤ bianchiEgnellDeficit e f g := by
    have hfC_n : eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal e.p) volume = 1 := by
      rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => Complex.norm_real (f x))]
      exact hfn
    have hgC_n : eLpNorm (fun y => (g y : ℂ)) (ENNReal.ofReal e.q) volume = 1 := by
      rw [eLpNorm_congr_norm_ae (ae_of_all _ fun y => Complex.norm_real (g y))]
      exact hgn
    obtain ⟨hdecompC, hD_nn, hph_nn⟩ :=
      complex_deficit_decomp e (memLp_ofReal_comp hf_mem) (memLp_ofReal_comp hg_mem) hfC_n hgC_n
    have hintR := swProd_real_integrable_of_memLp e hf_mem hg_mem
    have hdef_eq : complexDeficit e (fun x => (f x : ℂ)) (fun y => (g y : ℂ)) =
        bianchiEgnellDeficit e f g := by
      unfold complexDeficit bianchiEgnellDeficit
      rw [norm_swFunctionalComplex_ofReal e hintR]
    let phDef : ℝ :=
      (swFunctional n e.α e.β e.γ (fun x => |f x|) (fun y => |g y|) -
        |swFunctional n e.α e.β e.γ f g|) / (sharpSWConstant e).toReal
    have hph_eq : phaseDeficit e (fun x => (f x : ℂ)) (fun y => (g y : ℂ)) = phDef := by
      unfold phaseDeficit; rw [norm_swFunctionalComplex_ofReal e hintR]
      simp only [Complex.norm_real, Real.norm_eq_abs, phDef]
    have hdecomp : bianchiEgnellDeficit e f g =
        bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) + phDef := by
      rw [← hdef_eq, ← hph_eq]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hdecompC
    have hD_nn' : 0 ≤ bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hD_nn
    have hph_nn' : 0 ≤ phDef := hph_eq ▸ hph_nn
    have hstab_mod := hstab (fun x => |f x|) (fun y => |g y|)
      hf_mem.norm.1.aemeasurable hg_mem.norm.1.aemeasurable
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hfn' hgn'
    have hle_inf : signedRealMazurDistSq e f g ≤
        (2 + 4 * K_pq / (1 - c₀)) * bareMazurDistSq e (fun x => |f x|) (fun y => |g y|) +
          (32 / (1 - c₀)) * phDef := by
      have hKpq_pos : 0 < K_pq := (phaseCutConst_pos e.p_pos).trans_le (le_max_left _ _)
      have hfactor_pos : 0 < 2 + 4 * K_pq / (1 - c₀) := by positivity
      rw [← sub_le_iff_le_add, ← div_le_iff₀' hfactor_pos]
      unfold bareMazurDistSq
      refine le_csInf ⟨_, F₀, G₀, hFG₀, rfl⟩ ?_
      rintro d ⟨F, G, hFG, rfl⟩
      rw [div_le_iff₀' hfactor_pos, sub_le_iff_le_add]
      have hcontr_FG : CouplingContraction e F G c₀ :=
        couplingContraction_of_orbit e hFG₀.2.2.1 hFG₀.2.2.2.1 (huniq F₀ G₀ F G hFG₀ hFG) hcontr₀
      obtain ⟨s₁, s₂, hs₁, hs₂, hmaz_s⟩ :=
        real_sign_deviation_control e hFG hcontr_FG hf_mem hg_mem
      have hdist_le : signedRealMazurDistSq e f g ≤
          HlsLean.Stability.mazurDistSq volume e.p f (fun x => s₁ * F x) +
            HlsLean.Stability.mazurDistSq volume e.q g (fun y => s₂ * G y) :=
        hmaz_glb.1 ⟨(fun x => s₁ * F x, fun y => s₂ * G y),
          ⟨F, G, s₁, s₂, hFG, hs₁, hs₂, rfl⟩, rfl⟩
      exact hdist_le.trans hmaz_s
    have hbare_le : bareMazurDistSq e (fun x => |f x|) (fun y => |g y|) ≤
        bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) / c_nn :=
      (le_div_iff₀' hc_nn).mpr hstab_mod
    have hcomb : signedRealMazurDistSq e f g ≤ M * bianchiEgnellDeficit e f g := by
      have hKpq_pos : 0 < K_pq := (phaseCutConst_pos e.p_pos).trans_le (le_max_left _ _)
      calc
        signedRealMazurDistSq e f g
          ≤ (2 + 4 * K_pq / (1 - c₀)) * (bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) / c_nn) +
              (32 / (1 - c₀)) * phDef := by
            have hfp : 0 ≤ 2 + 4 * K_pq / (1 - c₀) := by positivity
            linarith [mul_le_mul_of_nonneg_left hbare_le hfp]
        _ = M_mod * bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) + M_ph * phDef := by
            dsimp only [M_mod, M_ph]; ring
        _ ≤ M * bianchiEgnellDeficit e (fun x => |f x|) (fun y => |g y|) + M * phDef :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_nn')
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hph_nn')
        _ = M * bianchiEgnellDeficit e f g := by rw [← mul_add, ← hdecomp]
    calc
      c_R * signedRealMazurDistSq e f g ≤ M⁻¹ * (M * bianchiEgnellDeficit e f g) :=
        mul_le_mul_of_nonneg_left hcomb hc_R.le
      _ = bianchiEgnellDeficit e f g := inv_mul_cancel_left₀ hM_pos.ne' _
  -- Step 2: Transfer to optimal-power L^p × L^q via Global.sharp_hls_stability
  have hf_unit : HlsLean.Global.UnitLp volume e.p f := by
    refine ⟨hf_mem, ?_⟩
    have := ((eLpNorm_eq_one_iff_memLp_integral e.p_pos hfm).mp hfn).2
    simpa only [HlsLean.Stability.moment, Real.norm_eq_abs] using this
  have hg_unit : HlsLean.Global.UnitLp volume e.q g := by
    refine ⟨hg_mem, ?_⟩
    have := ((eLpNorm_eq_one_iff_memLp_integral e.q_pos hgm).mp hgn).2
    simpa only [HlsLean.Stability.moment, Real.norm_eq_abs] using this
  have hpow_bound := (HlsLean.Global.sharp_hls_stability e.hp e.hq hf_unit hg_unit
    hO_unit hc_R hmaz_bound hmaz_glb hpow_glb).2
  exact ⟨hmaz_bound, hpow_bound⟩

end HlsLean.ComplexExt


