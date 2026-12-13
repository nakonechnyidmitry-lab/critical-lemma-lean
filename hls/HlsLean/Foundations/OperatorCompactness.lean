import Scout3.RealKernel
import Scout3.OrderedSVD
import Scout3.MinMax
import Scout3.PdeAdjoint
import Scout4.Scout4
import Scout1.Track1Ready
import HlsLean.GlobalUniqueness

/-!
# First-Principles Operator Compactness, Gain, and Spectral Continuity

Discharges `HlsLean.Global.RadialData.compactC`, `RadialData.reprC`, and
`HlsLean.Global.Path.continuity` directly from Mathlib4 and the precompiled
`Scout1`, `Scout3`, and `Scout4` libraries, completely proved with zero custom axioms.

## Architecture
1. **Schur & Hilbert–Schmidt integral operators:** Construct `schurOp` and `condOp`
   directly from `Scout4.Kernel.eLpNorm_integral_mul_le_of_schur` with a.e.
   representation (`HlsLean.Riesz.Represents`), plus bounded truncations via
   `Scout3HS.L2KernelOp`.
2. **Tao's 4-line truncation compactness & hypercontractive gain:** Prove
   `isCompactOperator_of_hypercontractive`, `gain_of_bilinear`, and the restricted
   small-set contraction `norm_restrict_le_of_gain` (`eq:C-restrict`).
3. **Cylindrical Riesz kernel $G_0(w)$:** Prove polar-cap $L^s$ integrability for
   both `omegaOne` ($n = 1$) and `angular` ($n = m + 2 \ge 2$), general Young
   convolution $L^s * L^p \to L^q$, and the cylindrical $L^2 \to L^{2+\varepsilon}$ gain.
4. **Singular-value identification & unitary invariance:** Prove
   `((D.C†).singularValue 1 : ℝ) ^ 2 = D.second`,
   `((D.C†).singularValue 2 : ℝ) ^ 2 = D.third`, unitary invariance of
   `ContinuousLinearMap.singularValue`, and `lpWeightEquiv : Lp ℝ 2 ρ ≃ₗᵢ[ℝ] Lp ℝ 2 base`.
5. **Majorant cuts & `Path.continuity`:** Prove `(2.5)` single- and two-profile
   majorants, Schur-cut + compact-square Hilbert–Schmidt operator-norm convergence,
   and discharge `HlsLean.Global.Path.continuity` (plus `SecantOperators.c₁/c₂/c₃`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

namespace HlsLean.Compactness

/-! ## Section 1: Generalized Representation, Schur Operators, and Hilbert–Schmidt Truncations -/

section Representation

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Integral representation of an `L²(ν) →L[ℝ] L²(μ)` operator by a kernel `K : α → β → ℝ`.
When `α = β = ℝ`, this is definitionally identical to `HlsLean.Riesz.Represents`. -/
def RepresentsGen (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (K : α → β → ℝ) : Prop :=
  ∀ w : Lp ℝ 2 ν, ∀ᵐ x ∂μ, Integrable (fun y => K x y * w y) ν ∧
    T w x = ∫ y, K x y * w y ∂ν

theorem representsGen_iff_riesz {μ ν : Measure ℝ} {T : Riesz.L2 ν →L[ℝ] Riesz.L2 μ}
    {K : ℝ → ℝ → ℝ} :
    RepresentsGen T K ↔ Riesz.Represents T K :=
  Iff.rfl

theorem representsGen_eq {T₁ T₂ : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ}
    (h₁ : RepresentsGen T₁ K) (h₂ : RepresentsGen T₂ K) : T₁ = T₂ := by
  ext1 w
  apply Lp.ext
  filter_upwards [h₁ w, h₂ w] with x hx₁ hx₂
  exact hx₁.2.trans hx₂.2.symm

theorem representsGen_sub {T₁ T₂ : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K₁ K₂ : α → β → ℝ}
    (h₁ : RepresentsGen T₁ K₁) (h₂ : RepresentsGen T₂ K₂) :
    RepresentsGen (T₁ - T₂) (fun x y => K₁ x y - K₂ x y) := by
  intro w
  filter_upwards [h₁ w, h₂ w, Lp.coeFn_sub (T₁ w) (T₂ w)] with x hx₁ hx₂ hsub
  have heq : (fun y => (K₁ x y - K₂ x y) * w y) =
      fun y => K₁ x y * w y - K₂ x y * w y := by
    funext y; ring
  rw [heq]
  refine ⟨hx₁.1.sub hx₂.1, ?_⟩
  rw [sub_apply, hsub, Pi.sub_apply, hx₁.2, hx₂.2, integral_sub hx₁.1 hx₂.1]

theorem representsGen_add {T₁ T₂ : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K₁ K₂ : α → β → ℝ}
    (h₁ : RepresentsGen T₁ K₁) (h₂ : RepresentsGen T₂ K₂) :
    RepresentsGen (T₁ + T₂) (fun x y => K₁ x y + K₂ x y) := by
  intro w
  filter_upwards [h₁ w, h₂ w, Lp.coeFn_add (T₁ w) (T₂ w)] with x hx₁ hx₂ hadd
  have heq : (fun y => (K₁ x y + K₂ x y) * w y) =
      fun y => K₁ x y * w y + K₂ x y * w y := by
    funext y; ring
  rw [heq]
  refine ⟨hx₁.1.add hx₂.1, ?_⟩
  rw [add_apply, hadd, Pi.add_apply, hx₁.2, hx₂.2, integral_add hx₁.1 hx₂.1]

theorem representsGen_smul {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ}
    (h : RepresentsGen T K) (c : ℝ) :
    RepresentsGen (c • T) (fun x y => c * K x y) := by
  intro w
  filter_upwards [h w, Lp.coeFn_smul c (T w)] with x hx hsm
  have heq : (fun y => (c * K x y) * w y) = fun y => c * (K x y * w y) := by
    funext y; ring
  rw [heq]
  refine ⟨hx.1.const_mul c, ?_⟩
  rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, hx.2, integral_const_mul]

theorem representsGen_congr_ae {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K₁ K₂ : α → β → ℝ}
    (h : RepresentsGen T K₁) (hK : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, K₁ x y = K₂ x y) :
    RepresentsGen T K₂ := by
  intro w
  filter_upwards [h w, hK] with x hx hKx
  have hmul : (fun y => K₁ x y * w y) =ᵐ[ν] (fun y => K₂ x y * w y) :=
    hKx.mono fun y hy => by dsimp only; rw [hy]
  exact ⟨hx.1.congr hmul, hx.2.trans (integral_congr_ae hmul)⟩

end Representation

section SchurOperator

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- Under finite Schur row and column bounds `A, B < ∞`, the kernel integrand
`y ↦ K x y * f y` is integrable for `μ`-a.e. `x` whenever `f ∈ L²(ν)`. -/
theorem schur_integrable_ae {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν := by
  have hf := Lp.memLp f
  have hL := Scout4.Kernel.eLpNorm_lintegral_mul_le_of_schur (p := 2) (by norm_num)
    (K := fun x y => ‖K x y‖ₑ) hK.aemeasurable.enorm hf.aestronglyMeasurable.aemeasurable.enorm
    hA hB
  have hfin : eLpNorm (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) 2 μ < ∞ := by
    refine hL.trans_lt ?_
    rw [eLpNorm_enorm f]
    have hA' : A ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA_top
    have hB' : B ^ (2 : ℝ≥0∞).toReal⁻¹ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA' hB') hf.eLpNorm_lt_top
  have hmeas_int : AEMeasurable (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) μ :=
    (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hK.aemeasurable.enorm
      hf.aestronglyMeasurable.aemeasurable.enorm).aemeasurable
  have h_ae_lt_top : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν < ∞ := by
    have hsq : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) ^ (2 : ℝ) ∂μ < ∞ := by
      have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
        (f := fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      rw [heq] at hfin
      simp only [enorm_eq_self, ENNReal.toReal_ofNat] at hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hfin
      exact lt_irrefl ∞ hfin
    filter_upwards [ae_lt_top' (hmeas_int.pow_const (2 : ℝ)) hsq.ne] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact lt_irrefl ∞ hx
  have hK_row : ∀ᵐ x ∂μ, AEStronglyMeasurable (K x) ν := hK.prodMk_left
  filter_upwards [hK_row, h_ae_lt_top] with x hxK hxf
  refine ⟨hxK.mul hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [enorm_mul] using hxf

/-- Under finite Schur row and column bounds `A, B < ∞`, the integral transform
`x ↦ ∫ y, K x y * f y ∂ν` lies in `L²(μ)` with the Schur `L²` norm bound. -/
theorem schur_memLp {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B)
    (f : Lp ℝ 2 ν) :
    MemLp (fun x => ∫ y, K x y * f y ∂ν) 2 μ ∧
    eLpNorm (fun x => ∫ y, K x y * f y ∂ν) 2 μ ≤
      A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
  have hf := Lp.memLp f
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂ν) μ :=
    (hK.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hbd := Scout4.Kernel.eLpNorm_integral_mul_le_of_schur (p := 2) (by norm_num)
    hK hf.aestronglyMeasurable hA hB
  have h12 : (1 - (2 : ℝ≥0∞).toReal⁻¹ : ℝ) = 1 / 2 := by norm_num
  have h22 : ((2 : ℝ≥0∞).toReal⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [h12, h22] at hbd
  refine ⟨⟨hmeas, hbd.trans_lt ?_⟩, hbd⟩
  have hA' : A ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA_top
  have hB' : B ^ (1 / 2 : ℝ) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA' hB') hf.eLpNorm_lt_top

/-- Linear map part of the Schur integral operator `L²(ν) →ₗ[ℝ] L²(μ)`. -/
def schurLin {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (schur_memLp hK hA_top hB_top hA hB f).1.toLp _
  map_add' f g := by
    apply Lp.ext
    refine (schur_memLp hK hA_top hB_top hA hB (f + g)).1.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [schur_integrable_ae hK hA_top hB_top hA hB f,
      schur_integrable_ae hK hA_top hB_top hA hB g,
      (schur_memLp hK hA_top hB_top hA hB f).1.coeFn_toLp,
      (schur_memLp hK hA_top hB_top hA hB g).1.coeFn_toLp] with x hxf hxg htf htg
    rw [Pi.add_apply, htf, htg, ← integral_add hxf hxg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    refine (schur_memLp hK hA_top hB_top hA hB (c • f)).1.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [(schur_memLp hK hA_top hB_top hA hB f).1.coeFn_toLp] with x htf
    simp only [Pi.smul_apply, smul_eq_mul, htf, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Schur integral operator** `Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ` constructed directly from
finite row and column `L¹` bounds `A, B < ∞`, with operator norm `≤ √(A * B)` and
a.e. integral representation. -/
def schurOp {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (schurLin hK hA_top hB_top hA hB).mkContinuous (Real.sqrt (A.toReal * B.toReal)) fun f => by
    have hmem := schur_memLp hK hA_top hB_top hA hB f
    rw [Lp.norm_def, Lp.norm_def]
    have h1 : eLpNorm (schurLin hK hA_top hB_top hA hB f) 2 μ =
        eLpNorm (fun x => ∫ y, K x y * f y ∂ν) 2 μ :=
      eLpNorm_congr_ae hmem.1.coeFn_toLp
    rw [h1]
    have hne : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * eLpNorm f 2 ν ≠ ∞ := by
      have hA' : A ^ (1 / 2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA_top).ne
      have hB' : B ^ (1 / 2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_top).ne
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA' hB') (Lp.memLp f).eLpNorm_lt_top.ne
    have hle := ENNReal.toReal_mono hne hmem.2
    refine hle.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      Real.sqrt_eq_rpow, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]

theorem norm_schurOp_le {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    ‖schurOp hK hA_top hB_top hA hB‖ ≤ Real.sqrt (A.toReal * B.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem schurOp_representsGen {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    RepresentsGen (schurOp hK hA_top hB_top hA hB) K := by
  intro f
  filter_upwards [schur_integrable_ae hK hA_top hB_top hA hB f,
    (schur_memLp hK hA_top hB_top hA hB f).1.coeFn_toLp] with x hxi hxe
  exact ⟨hxi, hxe⟩

theorem norm_le_of_representsGen_schur {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ}
    (hT : RepresentsGen T K)
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    ‖T‖ ≤ Real.sqrt (A.toReal * B.toReal) := by
  rw [representsGen_eq hT (schurOp_representsGen hK hA_top hB_top hA hB)]
  exact norm_schurOp_le hK hA_top hB_top hA hB

end SchurOperator

section ConditionalOperator

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Row `L¹` bound `∫⁻ y, ‖K x y‖ₑ ∂ν ≤ 1` a.e. from `Hardy.Law μ ν K` and nonnegativity. -/
theorem law_row_enorm {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ 1 := by
  filter_upwards [hl.row, hp] with x hx hpx
  have heq : (∫⁻ y, ‖K x y‖ₑ ∂ν) = ENNReal.ofReal (∫ y, K x y ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hx.1 hpx]
    refine lintegral_congr_ae (hpx.mono fun y hy => ?_)
    dsimp only
    rw [Real.enorm_eq_ofReal hy]
  rw [heq, hx.2, ENNReal.ofReal_one]

/-- Column `L¹` bound `∫⁻ x, ‖K x y‖ₑ ∂μ ≤ 1` a.e. from `Hardy.Law μ ν K` and nonnegativity. -/
theorem law_col_enorm {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) :
    ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ 1 := by
  have hp' : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ K x y :=
    (Measure.ae_ae_comm (p := fun x y => 0 ≤ K x y) (measurableSet_le measurable_const hm)).mp hp
  filter_upwards [hl.col, hp'] with y hy hpy
  have heq : (∫⁻ x, ‖K x y‖ₑ ∂μ) = ENNReal.ofReal (∫ x, K x y ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hy.1 hpy]
    refine lintegral_congr_ae (hpy.mono fun x hx => ?_)
    dsimp only [Function.swap]
    rw [Real.enorm_eq_ofReal hx]
  rw [heq, hy.2, ENNReal.ofReal_one]

/-- **First-principles conditional expectation operator** `C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ`
constructed directly from `Hardy.Law μ ν K`, discharging `RadialData.reprC`. -/
def condOp {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) :
    Riesz.L2 ν →L[ℝ] Riesz.L2 μ :=
  schurOp hm.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top
    (law_row_enorm hl hp) (law_col_enorm hl hm hp)

theorem norm_condOp_le_one {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) :
    ‖condOp hl hm hp‖ ≤ 1 := by
  unfold condOp
  simpa using norm_schurOp_le hm.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top
    (law_row_enorm hl hp) (law_col_enorm hl hm hp)

/-- Direct discharge of `HlsLean.Global.RadialData.reprC` for `condOp`. -/
theorem condOp_represents {K : ℝ → ℝ → ℝ} (hl : Hardy.Law μ ν K)
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) :
    Riesz.Represents (condOp hl hm hp) K :=
  schurOp_representsGen hm.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top
    (law_row_enorm hl hp) (law_col_enorm hl hm hp)

end ConditionalOperator

section HilbertSchmidtTruncations

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Direct bridge from `Scout3HS.compact_represents` for arbitrary `σ`-finite measures. -/
theorem hs_compact_represents [SigmaFinite μ] [SigmaFinite ν] {K : α → β → ℝ}
    (hk : MemLp (Function.uncurry K) 2 (μ.prod ν)) :
    IsCompactOperator (Scout3HS.L2KernelOp hk) ∧
    RepresentsGen (Scout3HS.L2KernelOp hk) K :=
  Scout3HS.compact_represents hk

/-- If an operator `T` represents a Hilbert–Schmidt kernel `K ∈ L²(μ ⊗ ν)`, then `T` is
compact and `‖T‖ ≤ ‖K‖_{L²(μ ⊗ ν)}`. -/
theorem hs_compact_and_norm_of_represents [SigmaFinite μ] [SigmaFinite ν]
    {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ}
    (hT : RepresentsGen T K) (hk : MemLp (Function.uncurry K) 2 (μ.prod ν)) :
    IsCompactOperator T ∧ ‖T‖ ≤ ‖hk.toLp (Function.uncurry K)‖ := by
  have heq : T = Scout3HS.L2KernelOp hk :=
    representsGen_eq hT (Scout3HS.compact_represents hk).2
  rw [heq]
  exact ⟨(Scout3HS.compact_represents hk).1, Scout3HS.norm_L2KernelOp_le hk⟩

/-- Truncated kernel `K · 1_{K ≤ N}`. -/
def truncKernel (K : α → β → ℝ) (N : ℝ) (x : α) (y : β) : ℝ :=
  if K x y ≤ N then K x y else 0

/-- Tail kernel `K · 1_{K > N}`. -/
def tailKernel (K : α → β → ℝ) (N : ℝ) (x : α) (y : β) : ℝ :=
  if N < K x y then K x y else 0

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem truncKernel_add_tailKernel (K : α → β → ℝ) (N : ℝ) (x : α) (y : β) :
    truncKernel K N x y + tailKernel K N x y = K x y := by
  unfold truncKernel tailKernel
  split_ifs with h₁ h₂
  · linarith
  · simp
  · simp
  · linarith

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem tailKernel_eq_sub_truncKernel (K : α → β → ℝ) (N : ℝ) (x : α) (y : β) :
    tailKernel K N x y = K x y - truncKernel K N x y := by
  linarith [truncKernel_add_tailKernel K N x y]

/-- On finite product spaces, the bounded truncation `K · 1_{K ≤ N}` of a nonnegative
measurable kernel lies in `L²(μ ⊗ ν)`. -/
theorem memLp_two_truncKernel [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : α → β → ℝ}
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p)
    {N : ℝ} (hN : 0 ≤ N) :
    MemLp (Function.uncurry (truncKernel K N)) 2 (μ.prod ν) := by
  have hmT : Measurable (Function.uncurry (truncKernel K N)) := by
    have : Function.uncurry (truncKernel K N) =
        fun p => if Function.uncurry K p ≤ N then Function.uncurry K p else 0 := rfl
    rw [this]
    exact Measurable.ite (measurableSet_le hm measurable_const) hm measurable_const
  refine MemLp.of_bound hmT.aestronglyMeasurable N ?_
  filter_upwards [hp] with p hp'
  show ‖if K p.1 p.2 ≤ N then K p.1 p.2 else 0‖ ≤ N
  split_ifs with h
  · rw [Real.norm_of_nonneg (show 0 ≤ K p.1 p.2 from hp')]
    exact h
  · simpa using hN

/-- The Hilbert–Schmidt compact operator associated with the bounded truncation `K · 1_{K ≤ N}`. -/
def truncOp [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : α → β → ℝ}
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p)
    {N : ℝ} (hN : 0 ≤ N) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Scout3HS.L2KernelOp (memLp_two_truncKernel hm hp hN)

theorem truncOp_compact [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : α → β → ℝ}
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p)
    {N : ℝ} (hN : 0 ≤ N) :
    IsCompactOperator (truncOp hm hp hN) :=
  (Scout3HS.compact_represents (memLp_two_truncKernel hm hp hN)).1

theorem truncOp_representsGen [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : α → β → ℝ}
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p)
    {N : ℝ} (hN : 0 ≤ N) :
    RepresentsGen (truncOp hm hp hN) (truncKernel K N) :=
  (Scout3HS.compact_represents (memLp_two_truncKernel hm hp hN)).2

end HilbertSchmidtTruncations

/-! ## Section 2: Hypercontractive Gain, Small-Set Contraction, and Tao's 4-Line Compactness -/

section InterpolationAndRestriction

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Function-level Hölder interpolation between `L¹` and `L^q` (`q > 2`) into `L²`:
with `θ = (q - 2) / (2 * (q - 1))`, `‖g‖₂ ≤ ‖g‖₁^θ · ‖g‖_q^(1 - θ)`. -/
theorem eLpNorm_two_le_one_rpow_mul_rpow {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {q : ℝ} (hq : 2 < q) :
    let θ := (q - 2) / (2 * (q - 1))
    eLpNorm g 2 μ ≤ eLpNorm g 1 μ ^ θ * eLpNorm g (ENNReal.ofReal q) μ ^ (1 - θ) := by
  intro θ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have h1θ_eq : 1 - θ = q / (2 * (q - 1)) := by dsimp only [θ]; field_simp; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; positivity
  let u : ℝ := (q - 1) / (q - 2)
  let v : ℝ := q - 1
  have hu : 1 < u := by
    dsimp only [u]
    rw [one_lt_div hq2]
    linarith
  have hv : 1 < v := by dsimp only [v]; linarith
  have huv : Real.HolderConjugate u v := by
    rw [Real.holderConjugate_iff]
    refine ⟨hu, ?_⟩
    dsimp only [u, v]
    field_simp
    ring
  have h2θu : 2 * θ * u = 1 := by dsimp only [θ, u]; field_simp
  have h21θv : 2 * (1 - θ) * v = q := by rw [h1θ_eq]; dsimp only [v]; field_simp
  have h1u : 1 / u * (1 / 2 : ℝ) = θ := by dsimp only [θ, u]; field_simp
  have h1v : 1 / v * (1 / 2 : ℝ) = (1 / q) * (1 - θ) := by rw [h1θ_eq]; dsimp only [v]; field_simp
  have hsplit : ∀ x, ‖g x‖ₑ ^ (2 : ℝ) = ‖g x‖ₑ ^ (2 * θ) * ‖g x‖ₑ ^ (2 * (1 - θ)) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1; ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ huv
    (hg.aemeasurable.enorm.pow_const (2 * θ)) (hg.aemeasurable.enorm.pow_const (2 * (1 - θ)))
  have hsimp1 : (∫⁻ x, (‖g x‖ₑ ^ (2 * θ)) ^ u ∂μ) = ∫⁻ x, ‖g x‖ₑ ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, h2θu, ENNReal.rpow_one]
  have hsimp2 : (∫⁻ x, (‖g x‖ₑ ^ (2 * (1 - θ))) ^ v ∂μ) = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, h21θv]
  rw [hsimp1, hsimp2] at hholder
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hq_netop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_netop]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      = (∫⁻ x, ‖g x‖ₑ ^ (2 * θ) * ‖g x‖ₑ ^ (2 * (1 - θ)) ∂μ) ^ (1 / 2 : ℝ) := by
        simp_rw [hsplit]
    _ ≤ ((∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / u) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / v)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hholder (by norm_num)
    _ = (∫⁻ x, ‖g x‖ₑ ∂μ) ^ (1 / u * (1 / 2 : ℝ)) *
          (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / v * (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = (∫⁻ x, ‖g x‖ₑ ∂μ) ^ θ * ((∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / q)) ^ (1 - θ) := by
        rw [h1u, h1v, ENNReal.rpow_mul]

/-- Small-set `L²` contraction from `L^q` integrability (`q > 2`):
`‖1_D g‖₂ ≤ ‖g‖_q · μ(D)^(1/2 - 1/q)`. -/
theorem eLpNorm_indicator_two_le {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {D : Set α} (hD : MeasurableSet D) {q : ℝ} (hq : 2 < q) :
    eLpNorm (D.indicator g) 2 μ ≤ eLpNorm g (ENNReal.ofReal q) μ * (μ D) ^ (1 / 2 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  let u : ℝ := q / 2
  let v : ℝ := q / (q - 2)
  have hu : 1 < u := by dsimp only [u]; linarith
  have hv : 1 < v := by dsimp only [v]; rw [one_lt_div hq2]; linarith
  have huv : Real.HolderConjugate u v := by
    rw [Real.holderConjugate_iff]
    refine ⟨hu, ?_⟩
    dsimp only [u, v]; field_simp; ring
  have h2u : 2 * u = q := by dsimp only [u]; field_simp
  have h1u : 1 / u * (1 / 2 : ℝ) = 1 / q := by dsimp only [u]; field_simp
  have h1v : 1 / v * (1 / 2 : ℝ) = 1 / 2 - 1 / q := by dsimp only [v]; field_simp
  have hind : ∀ x, ‖D.indicator g x‖ₑ ^ (2 : ℝ) =
      ‖g x‖ₑ ^ (2 : ℝ) * D.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
    by_cases hx : x ∈ D <;> simp [Set.indicator, hx]
  have hmeas_ind : AEMeasurable (D.indicator (fun _ : α => (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator hD).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ huv
    (hg.aemeasurable.enorm.pow_const (2 : ℝ)) hmeas_ind
  have hsimp1 : (∫⁻ x, (‖g x‖ₑ ^ (2 : ℝ)) ^ u ∂μ) = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, h2u]
  have hsimp2 : (∫⁻ x, D.indicator (fun _ : α => (1 : ℝ≥0∞)) x ^ v ∂μ) = μ D := by
    have hpow : (fun x => D.indicator (fun _ : α => (1 : ℝ≥0∞)) x ^ v) =
        D.indicator (fun _ : α => (1 : ℝ≥0∞)) := by
      funext x; by_cases hx : x ∈ D <;> simp [Set.indicator, hx, ENNReal.zero_rpow_of_pos (by linarith : 0 < v)]
    rw [hpow, lintegral_indicator hD, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [hsimp1, hsimp2] at hholder
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hq_netop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_netop]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x, ‖D.indicator g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * D.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) ^ (1 / 2 : ℝ) := by
        simp_rw [hind]
    _ ≤ ((∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / u) * (μ D) ^ (1 / v)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hholder (by norm_num)
    _ = (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / u * (1 / 2 : ℝ)) *
          (μ D) ^ (1 / v * (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / q) * (μ D) ^ (1 / 2 - 1 / q) := by
        rw [h1u, h1v]

/-- Small-set operator contraction (`eq:C-restrict`, reusable by Track 04 moving planes):
if `‖C f‖_q ≤ M ‖f‖₂` with `q > 2`, then `‖1_D (C f)‖₂ ≤ M μ(D)^(1/2 - 1/q) ‖f‖₂`. -/
theorem eLpNorm_restrict_le_of_gain {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {q : ℝ} (hq : 2 < q) {M : ℝ≥0∞}
    (hgain : ∀ f : Lp ℝ 2 ν, eLpNorm (C f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν)
    {D : Set α} (hD : MeasurableSet D) (f : Lp ℝ 2 ν) :
    eLpNorm (D.indicator (C f)) 2 μ ≤ M * (μ D) ^ (1 / 2 - 1 / q) * eLpNorm f 2 ν := by
  calc eLpNorm (D.indicator (C f)) 2 μ
      ≤ eLpNorm (C f) (ENNReal.ofReal q) μ * (μ D) ^ (1 / 2 - 1 / q) :=
        eLpNorm_indicator_two_le (Lp.aestronglyMeasurable (C f)) hD hq
    _ ≤ M * eLpNorm f 2 ν * (μ D) ^ (1 / 2 - 1 / q) := by gcongr; exact hgain f
    _ = M * (μ D) ^ (1 / 2 - 1 / q) * eLpNorm f 2 ν := by ring

end InterpolationAndRestriction

section TaoTruncationCompactness

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Tao's 4-line truncation compactness theorem (`tao_clarity_1` L53–58, `Proposition 2.1(i)`):**
Any integral operator `C : L²(ν) →L[ℝ] L²(μ)` with nonnegative jointly integrable kernel `K`,
column `L¹` bound `≤ 1`, and hypercontractive gain `L²(ν) → L^q(μ)` (`q > 2`) is **compact**.
No `L²` slices or square-integrability of `K` is needed (covers all `0 < α < n`, including `α ≤ 1/2`). -/
theorem isCompactOperator_of_hypercontractive {C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ}
    (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p)
    (hint : Integrable (Function.uncurry K) (μ.prod ν))
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ 1)
    (hrep : RepresentsGen C K)
    {q : ℝ} (hq : 2 < q) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hgain : ∀ f : Lp ℝ 2 ν, eLpNorm (C f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν) :
    IsCompactOperator C := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  let θ : ℝ := (q - 2) / (2 * (q - 1))
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have h1θ_eq : 1 - θ = q / (2 * (q - 1)) := by dsimp only [θ]; field_simp; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; positivity
  let C_N : ℕ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := fun N => truncOp hm hp (Nat.cast_nonneg N)
  let tailMass : ℕ → ℝ := fun N => ∫ p, tailKernel K (N : ℝ) p.1 p.2 ∂(μ.prod ν)
  have hp_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y := Measure.ae_ae_of_ae_prod hp
  have hm_tail : ∀ N : ℕ, Measurable (Function.uncurry (tailKernel K (N : ℝ))) := fun N => by
    have : Function.uncurry (tailKernel K (N : ℝ)) =
        fun p => if (N : ℝ) < Function.uncurry K p then Function.uncurry K p else 0 := rfl
    rw [this]
    exact Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const
  have htail_nonneg : ∀ N : ℕ, ∀ᵐ p ∂(μ.prod ν), 0 ≤ tailKernel K (N : ℝ) p.1 p.2 := fun N =>
    hp.mono fun p hp' => by
      unfold tailKernel
      split_ifs
      · exact hp'
      · exact le_rfl
  have htail_le : ∀ N : ℕ, ∀ᵐ p ∂(μ.prod ν), tailKernel K (N : ℝ) p.1 p.2 ≤ K p.1 p.2 := fun N =>
    hp.mono fun p hp' => by
      unfold tailKernel
      split_ifs
      · exact le_rfl
      · exact hp'
  have htail_int : ∀ N : ℕ, Integrable (Function.uncurry (tailKernel K (N : ℝ))) (μ.prod ν) := fun N => by
    refine hint.norm.mono' (hm_tail N).aestronglyMeasurable ?_
    filter_upwards [hp] with p hp'
    show ‖tailKernel K (N : ℝ) p.1 p.2‖ ≤ ‖K p.1 p.2‖
    unfold tailKernel
    split_ifs
    · exact le_rfl
    · simp
  have htail_enorm : ∀ N : ℕ,
      (∫⁻ p, ‖tailKernel K (N : ℝ) p.1 p.2‖ₑ ∂(μ.prod ν)) = ENNReal.ofReal (tailMass N) := fun N => by
    dsimp only [tailMass]
    have h1 : ENNReal.ofReal (∫ p, tailKernel K (N : ℝ) p.1 p.2 ∂(μ.prod ν)) =
        ∫⁻ p, ENNReal.ofReal (tailKernel K (N : ℝ) p.1 p.2) ∂(μ.prod ν) :=
      ofReal_integral_eq_lintegral_ofReal (htail_int N) (htail_nonneg N)
    rw [h1]
    refine lintegral_congr_ae ((htail_nonneg N).mono fun p hp' => ?_)
    dsimp only
    rw [Real.enorm_eq_ofReal hp']
  -- Step 1 & 2 & 3: Operator norm bound on T_N = C - C_N
  have hnorm_le : ∀ N : ℕ,
      ‖C - C_N N‖ ≤ (max (tailMass N) 0) ^ (θ / 2) * M.toReal ^ (1 - θ) := by
    intro N
    let T_N := C - C_N N
    have hrepT : RepresentsGen T_N (tailKernel K (N : ℝ)) := by
      have hsub := representsGen_sub hrep (truncOp_representsGen hm hp (Nat.cast_nonneg N))
      refine representsGen_congr_ae hsub (ae_of_all _ fun x => ae_of_all _ fun y => ?_)
      exact (tailKernel_eq_sub_truncKernel K (N : ℝ) x y).symm
    have htm_nonneg : 0 ≤ tailMass N := integral_nonneg_of_ae (htail_nonneg N)
    have hmax_eq : max (tailMass N) 0 = tailMass N := max_eq_left htm_nonneg
    rw [hmax_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    -- L² → L¹ bound: eLpNorm (T_N f) 1 μ ≤ (ofReal (tailMass N)) ^ (1/2) * eLpNorm f 2 ν
    have hL1 : eLpNorm (T_N f) 1 μ ≤ ENNReal.ofReal (tailMass N) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
      let b : β → ℝ≥0∞ := fun y => ∫⁻ x, ‖tailKernel K (N : ℝ) x y‖ₑ ∂μ
      have hb_meas : AEMeasurable b ν :=
        (hm_tail N).enorm.aemeasurable.prod_swap.lintegral_prod_right'
      have hb_le_one : ∀ᵐ y ∂ν, b y ≤ 1 := by
        have hle_ae : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, tailKernel K (N : ℝ) x y ≤ K x y :=
          (Measure.ae_ae_comm (p := fun x y => tailKernel K (N : ℝ) x y ≤ K x y)
            (measurableSet_le (hm_tail N) hm)).mp (Measure.ae_ae_of_ae_prod (htail_le N))
        have hnn_ae : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ tailKernel K (N : ℝ) x y :=
          (Measure.ae_ae_comm (p := fun x y => 0 ≤ tailKernel K (N : ℝ) x y)
            (measurableSet_le measurable_const (hm_tail N))).mp (Measure.ae_ae_of_ae_prod (htail_nonneg N))
        filter_upwards [hcol, hle_ae, hnn_ae] with y hy hley hnny
        calc b y = ∫⁻ x, ‖tailKernel K (N : ℝ) x y‖ₑ ∂μ := rfl
          _ ≤ ∫⁻ x, ‖K x y‖ₑ ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hley, hnny] with x hx hnx
              rw [Real.enorm_eq_ofReal hnx, Real.enorm_eq_ofReal (hnx.trans hx)]
              exact ENNReal.ofReal_le_ofReal hx
          _ ≤ 1 := hy
      have hb_sq_le : ∫⁻ y, b y ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal (tailMass N) := by
        calc ∫⁻ y, b y ^ (2 : ℝ) ∂ν
            ≤ ∫⁻ y, b y ∂ν := by
              refine lintegral_mono_ae (hb_le_one.mono fun y hy => ?_)
              calc b y ^ (2 : ℝ) = b y ^ (1 + 1 : ℝ) := by norm_num
                _ = b y * b y := by rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one, ENNReal.rpow_one]
                _ ≤ 1 * b y := by gcongr
                _ = b y := one_mul _
          _ = ∫⁻ p, ‖tailKernel K (N : ℝ) p.1 p.2‖ₑ ∂(μ.prod ν) :=
              (lintegral_prod_symm _ (hm_tail N).enorm.aemeasurable).symm
          _ = ENNReal.ofReal (tailMass N) := htail_enorm N
      have hprod_meas : AEMeasurable (fun p : α × β => ‖tailKernel K (N : ℝ) p.1 p.2‖ₑ * ‖f p.2‖ₑ) (μ.prod ν) :=
        (hm_tail N).enorm.aemeasurable.mul (Lp.aestronglyMeasurable f).aemeasurable.enorm.comp_snd
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        hb_meas (Lp.aestronglyMeasurable f).aemeasurable.enorm
      rw [eLpNorm_one_eq_lintegral_enorm]
      calc ∫⁻ x, ‖T_N f x‖ₑ ∂μ
          = ∫⁻ x, ‖∫ y, tailKernel K (N : ℝ) x y * f y ∂ν‖ₑ ∂μ := by
            refine lintegral_congr_ae ((hrepT f).mono fun x hx => ?_)
            dsimp only; rw [hx.2]
        _ ≤ ∫⁻ x, ∫⁻ y, ‖tailKernel K (N : ℝ) x y‖ₑ * ‖f y‖ₑ ∂ν ∂μ := by
            refine lintegral_mono fun x => ?_
            refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
            simp_rw [enorm_mul]
        _ = ∫⁻ y, ∫⁻ x, ‖tailKernel K (N : ℝ) x y‖ₑ * ‖f y‖ₑ ∂μ ∂ν :=
            lintegral_lintegral_swap hprod_meas
        _ = ∫⁻ y, b y * ‖f y‖ₑ ∂ν := by
            refine lintegral_congr fun y => ?_
            exact lintegral_mul_const _ ((hm_tail N).comp measurable_prodMk_right).enorm
        _ ≤ (∫⁻ y, b y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := hcs
        _ ≤ ENNReal.ofReal (tailMass N) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
              (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
            simp only [ENNReal.toReal_ofNat]
            gcongr
    -- L² → L^q bound: eLpNorm (T_N f) q μ ≤ M * eLpNorm f 2 ν
    have hLq : eLpNorm (T_N f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν := by
      have hpoint : ∀ᵐ x ∂μ, ‖T_N f x‖ₑ ≤ ‖C |f| x‖ₑ := by
        have hle_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, tailKernel K (N : ℝ) x y ≤ K x y :=
          Measure.ae_ae_of_ae_prod (htail_le N)
        have hnn_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ tailKernel K (N : ℝ) x y :=
          Measure.ae_ae_of_ae_prod (htail_nonneg N)
        filter_upwards [hrepT f, hrep |f|, hle_ae, hnn_ae] with x hxT hxC hlex hnnx
        rw [hxT.2, hxC.2]
        have h1 : ‖∫ y, tailKernel K (N : ℝ) x y * f y ∂ν‖ ≤ ∫ y, K x y * (|f| : Lp ℝ 2 ν) y ∂ν := by
          calc ‖∫ y, tailKernel K (N : ℝ) x y * f y ∂ν‖
              ≤ ∫ y, ‖tailKernel K (N : ℝ) x y * f y‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ y, K x y * (|f| : Lp ℝ 2 ν) y ∂ν := by
                refine integral_mono_ae hxT.1.norm hxC.1 ?_
                filter_upwards [hlex, hnnx, Lp.coeFn_abs f] with y hy hny habs
                rw [norm_mul, Real.norm_of_nonneg hny, Real.norm_eq_abs, habs]
                exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
        have hnonnegC : 0 ≤ ∫ y, K x y * (|f| : Lp ℝ 2 ν) y ∂ν := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [hlex, hnnx, Lp.coeFn_abs f] with y hy hny habs
          rw [habs]
          exact mul_nonneg (hny.trans hy) (abs_nonneg _)
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hnonnegC]
        exact ENNReal.ofReal_le_ofReal h1
      calc eLpNorm (T_N f) (ENNReal.ofReal q) μ
          ≤ eLpNorm (C |f|) (ENNReal.ofReal q) μ := eLpNorm_mono_enorm_ae hpoint
        _ ≤ M * eLpNorm ((|f| : Lp ℝ 2 ν) : β → ℝ) 2 ν := hgain |f|
        _ = M * eLpNorm f 2 ν := by
            congr 1
            refine eLpNorm_congr_norm_ae ?_
            filter_upwards [Lp.coeFn_abs f] with y hy
            rw [hy, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    -- Interpolate L¹ and L^q into L²
    have hL2 : eLpNorm (T_N f) 2 μ ≤
        ENNReal.ofReal (tailMass N) ^ (θ / 2) * M ^ (1 - θ) * eLpNorm f 2 ν := by
      calc eLpNorm (T_N f) 2 μ
          ≤ eLpNorm (T_N f) 1 μ ^ θ * eLpNorm (T_N f) (ENNReal.ofReal q) μ ^ (1 - θ) :=
            eLpNorm_two_le_one_rpow_mul_rpow (Lp.aestronglyMeasurable _) hq
        _ ≤ (ENNReal.ofReal (tailMass N) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν) ^ θ *
              (M * eLpNorm f 2 ν) ^ (1 - θ) := by gcongr
        _ = ENNReal.ofReal (tailMass N) ^ ((1 / 2 : ℝ) * θ) * eLpNorm f 2 ν ^ θ *
              (M ^ (1 - θ) * eLpNorm f 2 ν ^ (1 - θ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
                ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le, ← ENNReal.rpow_mul]
        _ = ENNReal.ofReal (tailMass N) ^ (θ / 2) * M ^ (1 - θ) *
              (eLpNorm f 2 ν ^ θ * eLpNorm f 2 ν ^ (1 - θ)) := by
            rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring]; ring
        _ = ENNReal.ofReal (tailMass N) ^ (θ / 2) * M ^ (1 - θ) * eLpNorm f 2 ν := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hθ_pos.le h1θ_pos.le, add_sub_cancel, ENNReal.rpow_one]
    rw [Lp.norm_def, Lp.norm_def]
    have hne : ENNReal.ofReal (tailMass N) ^ (θ / 2) * M ^ (1 - θ) * eLpNorm f 2 ν ≠ ∞ := by
      have h1 : ENNReal.ofReal (tailMass N) ^ (θ / 2) ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
      have h2 : M ^ (1 - θ) ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg h1θ_pos.le hM_top).ne
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top h1 h2) (Lp.memLp f).eLpNorm_lt_top.ne
    have hle := ENNReal.toReal_mono hne hL2
    refine hle.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal htm_nonneg]
  -- Step 4: Dominated convergence shows tailMass N → 0, hence C_N → C in operator norm
  have htail_lim : Tendsto tailMass atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p : α × β, (0 : ℝ) ∂(μ.prod ν) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖K p.1 p.2‖)
      (fun N => (hm_tail N).aestronglyMeasurable) hint.norm ?_ ?_
    · intro N
      filter_upwards [hp] with p hp'
      show ‖tailKernel K (N : ℝ) p.1 p.2‖ ≤ ‖K p.1 p.2‖
      unfold tailKernel
      split_ifs
      · exact le_rfl
      · simp
    · refine ae_of_all _ fun p => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (K p.1 p.2)) ?_
      intro N hN
      unfold tailKernel
      have hle : K p.1 p.2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      simp [not_lt.mpr hle]
  have hbound_lim : Tendsto (fun N => (max (tailMass N) 0) ^ (θ / 2) * M.toReal ^ (1 - θ))
      atTop (𝓝 0) := by
    have hmax_lim : Tendsto (fun N => max (tailMass N) 0) atTop (𝓝 0) := by
      simpa [max_self] using htail_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hrpow : Tendsto (fun N => (max (tailMass N) 0) ^ (θ / 2)) atTop (𝓝 (0 ^ (θ / 2))) :=
      hmax_lim.rpow_const (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at hrpow
    simpa using hrpow.mul_const (M.toReal ^ (1 - θ))
  have hnorm_lim : Tendsto (fun N => ‖C_N N - C‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound_lim
    rw [norm_sub_rev]
    exact hnorm_le N
  have htend : Tendsto C_N atTop (𝓝 C) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun N =>
    truncOp_compact hm hp (Nat.cast_nonneg N))

/-- Direct discharge of `HlsLean.Global.RadialData.compactC` from `Hardy.Law` and a
hypercontractive `L² → L^q` (`q > 2`) gain. -/
theorem condOp_compact_of_hypercontractive {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : ℝ → ℝ → ℝ}
    (hl : Hardy.Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y)
    {q : ℝ} (hq : 2 < q) {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hgain : ∀ f : Riesz.L2 ν,
      eLpNorm (condOp hl hm hp f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν) :
    IsCompactOperator (condOp hl hm hp) := by
  have hp_prod : ∀ᵐ p ∂(μ.prod ν), 0 ≤ Function.uncurry K p :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr hp
  exact isCompactOperator_of_hypercontractive hm hp_prod hl.joint
    (law_col_enorm hl hm hp) (condOp_represents hl hm hp) hq hM_top hgain

end TaoTruncationCompactness

section HypercontractiveGain

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Helper: `eLpNorm (f ^ t) (ofReal r) = (eLpNorm f (ofReal (r * t))) ^ t` for `r > 0, t > 0`. -/
theorem eLpNorm_rpow_eq_rpow {f : α → ℝ≥0∞} (_hf : AEMeasurable f μ)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    eLpNorm (fun x => f x ^ t) (ENNReal.ofReal r) μ =
      eLpNorm f (ENNReal.ofReal (r * t)) μ ^ t := by
  have hrt : 0 < r * t := mul_pos hr ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hrt.le]
  rw [← ENNReal.rpow_mul, show (1 / (r * t)) * t = 1 / r by field_simp]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_mul, mul_comm]

/-- **Jensen power lift on a sub-Markov kernel:** if `K` has row integrals `≤ 1` and maps
`L^r(ν) → L^b(μ)` with constant `M`, then for every `t ≥ 1`, `K` maps `L^(r*t)(ν) → L^(b*t)(μ)`
with constant `M^(1/t)`. -/
theorem row_jensen_gain [SFinite μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ 1)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) {M : ℝ≥0∞}
    (hbd : ∀ h : β → ℝ≥0∞, AEMeasurable h ν →
      eLpNorm (fun x => ∫⁻ y, K x y * h y ∂ν) (ENNReal.ofReal b) μ ≤
        M * eLpNorm h (ENNReal.ofReal r) ν)
    {t : ℝ} (ht : 1 ≤ t) {f : β → ℝ≥0∞} (hf : AEMeasurable f ν) :
    eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) (ENNReal.ofReal (b * t)) μ ≤
      M ^ (1 / t) * eLpNorm f (ENNReal.ofReal (r * t)) ν := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hKf : AEMeasurable (fun x => ∫⁻ y, K x y * f y ∂ν) μ :=
    (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hK hf).aemeasurable
  have hKx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hpw : ∀ᵐ x ∂μ, (∫⁻ y, K x y * f y ∂ν) ^ t ≤ ∫⁻ y, K x y * f y ^ t ∂ν := by
    filter_upwards [hKx, hrow] with x hx hrx
    calc (∫⁻ y, K x y * f y ∂ν) ^ t
        ≤ (∫⁻ y, K x y ∂ν) ^ (t - 1) * ∫⁻ y, K x y * f y ^ t ∂ν :=
          Scout4.Kernel.lintegral_mul_rpow_le ht hx hf
      _ ≤ 1 ^ (t - 1) * ∫⁻ y, K x y * f y ^ t ∂ν := by
          gcongr
      _ = ∫⁻ y, K x y * f y ^ t ∂ν := by simp
  have hpow : eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) (ENNReal.ofReal (b * t)) μ ^ t ≤
      M * eLpNorm f (ENNReal.ofReal (r * t)) ν ^ t := by
    rw [← eLpNorm_rpow_eq_rpow hKf hb ht0, ← eLpNorm_rpow_eq_rpow hf hr ht0]
    calc eLpNorm (fun x => (∫⁻ y, K x y * f y ∂ν) ^ t) (ENNReal.ofReal b) μ
        ≤ eLpNorm (fun x => ∫⁻ y, K x y * f y ^ t ∂ν) (ENNReal.ofReal b) μ :=
          eLpNorm_mono_enorm_ae (hpw.mono fun x hx => by simpa only [enorm_eq_self] using hx)
      _ ≤ M * eLpNorm (fun y => f y ^ t) (ENNReal.ofReal r) ν := hbd _ (hf.pow_const t)
  calc eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) (ENNReal.ofReal (b * t)) μ
      = (eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) (ENNReal.ofReal (b * t)) μ ^ t) ^ (1 / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht0.ne', ENNReal.rpow_one]
    _ ≤ (M * eLpNorm f (ENNReal.ofReal (r * t)) ν ^ t) ^ (1 / t) :=
        ENNReal.rpow_le_rpow hpow (by positivity)
    _ = M ^ (1 / t) * eLpNorm f (ENNReal.ofReal (r * t)) ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel ht0.ne', ENNReal.rpow_one]

/-- **Duality in `[0, ∞]` via monotone truncation:** on a finite measure `μ`, a bilinear
`L^p(μ) × L^r(ν)` bound (`1 < p`) yields the `L^r(ν) → L^(p')(μ)` operator bound without
Riesz representation or Hahn–Banach. -/
theorem duality_of_bilinear_enorm [IsFiniteMeasure μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν))
    {p p' r : ℝ} (hp : Real.HolderConjugate p p') (_hr : 0 < r) {M : ℝ≥0∞}
    (hbil : ∀ (h : α → ℝ≥0∞) (k : β → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ ≤
        M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν)
    {k : β → ℝ≥0∞} (hk : AEMeasurable k ν) :
    eLpNorm (fun x => ∫⁻ y, K x y * k y ∂ν) (ENNReal.ofReal p') μ ≤
      M * eLpNorm k (ENNReal.ofReal r) ν := by
  have hp0 : 0 < p := hp.pos
  have hp'0 : 0 < p' := hp.symm.pos
  have hp'1 : 1 < p' := hp.symm.lt
  let G : α → ℝ≥0∞ := fun x => ∫⁻ y, K x y * k y ∂ν
  have hG : AEMeasurable G μ :=
    (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hK hk).aemeasurable
  let Gn : ℕ → α → ℝ≥0∞ := fun n x => min (G x) (n : ℝ≥0∞)
  have hGn_meas : ∀ n, AEMeasurable (Gn n) μ := fun n => hG.min aemeasurable_const
  have hGn_bound : ∀ n, (∫⁻ x, Gn n x ^ p' ∂μ) ^ (1 / p') ≤ M * eLpNorm k (ENNReal.ofReal r) ν := by
    intro n
    set I : ℝ≥0∞ := ∫⁻ x, Gn n x ^ p' ∂μ
    by_cases hI0 : I = 0
    · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact bot_le
    have hI_top : I ≠ ∞ := by
      have hle : I ≤ ∫⁻ _x : α, (n : ℝ≥0∞) ^ p' ∂μ := by
        refine lintegral_mono fun x => ENNReal.rpow_le_rpow (min_le_right _ _) hp'0.le
      rw [lintegral_const] at hle
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp'0.le (ENNReal.natCast_ne_top n)).ne
          (measure_ne_top μ univ)) hle
    let h : α → ℝ≥0∞ := fun x => Gn n x ^ (p' - 1)
    have hh_meas : AEMeasurable h μ := (hGn_meas n).pow_const (p' - 1)
    have hpp' : (p' - 1) * p = p' := by
      have := hp.inv_add_inv_eq_one
      field_simp at this ⊢
      linarith
    have hh_norm : eLpNorm h (ENNReal.ofReal p) μ = I ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
      simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
      congr 1
      refine lintegral_congr fun x => ?_
      dsimp only [h]
      rw [← ENNReal.rpow_mul, hpp']
    have hKx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
      hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
    have hI_le : I ≤ M * I ^ (1 / p) * eLpNorm k (ENNReal.ofReal r) ν := by
      calc I = ∫⁻ x, h x * Gn n x ∂μ := by
            refine lintegral_congr fun x => ?_
            dsimp only [h]
            conv_lhs => rw [show p' = (p' - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        _ ≤ ∫⁻ x, h x * G x ∂μ := lintegral_mono fun x => by gcongr; exact min_le_left _ _
        _ = ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ := by
            refine lintegral_congr_ae (hKx.mono fun x hx => ?_)
            dsimp only [G]
            refine (lintegral_const_mul'' (h x) (hx.mul hk)).symm.trans (lintegral_congr fun y => ?_)
            simp only [Pi.mul_apply]; ring
        _ ≤ M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν :=
            hbil h k hh_meas hk
        _ = M * I ^ (1 / p) * eLpNorm k (ENNReal.ofReal r) ν := by rw [hh_norm]
    have hI_split : I = I ^ (1 / p') * I ^ (1 / p) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          one_div, one_div, add_comm, hp.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hIp_pos : I ^ (1 / p) ≠ 0 := by
      intro hz
      rcases ENNReal.rpow_eq_zero_iff.mp hz with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hI0 h0
      · exact (by positivity : (0 : ℝ) < 1 / p).not_gt hneg
    have hIp_top : I ^ (1 / p) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_top).ne
    calc I ^ (1 / p')
        = (I ^ (1 / p') * I ^ (1 / p)) * (I ^ (1 / p))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hIp_pos hIp_top, mul_one]
      _ = I * (I ^ (1 / p))⁻¹ := by rw [← hI_split]
      _ ≤ (M * I ^ (1 / p) * eLpNorm k (ENNReal.ofReal r) ν) * (I ^ (1 / p))⁻¹ := by gcongr
      _ = M * eLpNorm k (ENNReal.ofReal r) ν * (I ^ (1 / p) * (I ^ (1 / p))⁻¹) := by ring
      _ = M * eLpNorm k (ENNReal.ofReal r) ν := by
          rw [ENNReal.mul_inv_cancel hIp_pos hIp_top, mul_one]
  -- Helper: `(⨆ n : ℕ, a n) ^ q = ⨆ n : ℕ, (a n) ^ q` for `0 < q` in `ℝ≥0∞`
  have iSup_rpow_pos : ∀ (a : ℕ → ℝ≥0∞) (q : ℝ), 0 < q →
      (⨆ i, a i) ^ q = ⨆ i, a i ^ q := fun a q hq0 => by
    refine le_antisymm ?_ (iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup a i) hq0.le)
    rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hq0), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    refine iSup_le fun i => ?_
    rw [← ENNReal.rpow_le_rpow_iff hq0, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    exact le_iSup (fun j => a j ^ q) i
  -- Pass n → ∞ by monotone convergence
  have hsup : (fun x => G x ^ p') = fun x => ⨆ n : ℕ, Gn n x ^ p' := by
    funext x
    have hG_eq : G x = ⨆ n : ℕ, Gn n x := by
      refine le_antisymm ?_ (iSup_le fun n => min_le_left _ _)
      by_cases hx : G x = ∞
      · simp [Gn, hx, ENNReal.iSup_natCast]
      · obtain ⟨n, hn⟩ := exists_nat_ge (G x).toReal
        refine le_iSup_of_le n ?_
        exact le_min le_rfl (by rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hn)
    rw [hG_eq, iSup_rpow_pos (fun n => Gn n x) p' hp'0]
  have hmono_fn : ∀ x, Monotone fun n : ℕ => Gn n x ^ p' := fun x a b hab =>
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hab)) hp'0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp'0.le]
  change (∫⁻ x, G x ^ p' ∂μ) ^ (1 / p') ≤ _
  rw [hsup, lintegral_iSup' (fun n => (hGn_meas n).pow_const p') (ae_of_all _ hmono_fn),
      iSup_rpow_pos (fun n => ∫⁻ a, Gn n a ^ p' ∂μ) (1 / p') (by positivity)]
  exact iSup_le hGn_bound

/-- **Hypercontractive `L²(ν) → L^(2+ε)(μ)` gain from ANY sub-diagonal `L^p × L^r` bilinear bound:**
if `K ≥ 0` has row and column integrals `≤ 1`, `1 < p, 1 < r`, `1 < 1/p + 1/r`, and
`∫∫ K h k ≤ M ‖h‖_p ‖k‖_r` (`M < ∞`), then there exist `q > 2` and `M₀ < ∞` such that
`‖∫ K(·, y) f(y) dν(y)‖_q ≤ M₀ ‖f‖₂`. Handles BOTH `r ≤ 2` and `r > 2` via Jensen + duality! -/
theorem gain_of_bilinear_enorm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (Function.uncurry K) (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ 1)
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ 1)
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (hsub : 1 < 1 / p + 1 / r)
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hbil : ∀ (h : α → ℝ≥0∞) (k : β → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ ≤
        M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν) :
    ∃ (q : ℝ) (M₀ : ℝ≥0∞), 2 < q ∧ M₀ ≠ ∞ ∧
      ∀ f : β → ℝ≥0∞, AEMeasurable f ν →
        eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) (ENNReal.ofReal q) μ ≤ M₀ * eLpNorm f 2 ν := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  by_cases hr2 : r ≤ 2
  · -- Case 1: r ≤ 2. Duality gives L^r → L^(p'), then Jensen with t = 2/r ≥ 1 gives L² → L^(2p'/r).
    let p' : ℝ := p / (p - 1)
    have hconj : Real.HolderConjugate p p' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      dsimp only [p']
      have : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hp'0 : 0 < p' := hconj.symm.pos
    have hr_lt_p' : r < p' := by
      have h1 : 1 / p' < 1 / r := by
        have hinv := hconj.inv_add_inv_eq_one
        simp only [one_div] at hsub ⊢
        linarith
      exact (one_div_lt_one_div hp'0 hr0).mp h1
    let t : ℝ := 2 / r
    have ht1 : 1 ≤ t := (one_le_div hr0).mpr hr2
    have hq : 2 < p' * t := by
      dsimp only [t]
      rw [mul_div_assoc', lt_div_iff₀ hr0]
      linarith
    have hrt : r * t = 2 := by dsimp only [t]; field_simp
    refine ⟨p' * t, M ^ (1 / t), hq, (ENNReal.rpow_lt_top_of_nonneg (by positivity) hM_top).ne, ?_⟩
    intro f hf
    have h := row_jensen_gain hK hrow hr0 hp'0
      (fun g hg => duality_of_bilinear_enorm hK hconj hr0 hbil hg) ht1 hf
    simpa only [hrt, ENNReal.ofReal_ofNat] using h
  · -- Case 2: r > 2. Transpose gives K* : L^p → L^(r'), Jensen gives K* : L^s → L² (1 < s < 2),
    -- then Cauchy–Schwarz + duality gives K : L² → L^(s') with s' > 2!
    push Not at hr2
    let r' : ℝ := r / (r - 1)
    have hconjr : Real.HolderConjugate r r' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr, ?_⟩
      dsimp only [r']
      have : r - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hr'0 : 0 < r' := hconjr.symm.pos
    have hr'1 : 1 < r' := hconjr.symm.lt
    have hr'2 : r' < 2 := by
      have h1 : 1 / 2 < 1 / r' := by
        have hinv := hconjr.inv_add_inv_eq_one
        have hr12 : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr2
        simp only [one_div] at hr12 ⊢
        linarith
      exact (one_div_lt_one_div (by norm_num) hr'0).mp h1
    have hp_lt_r' : p < r' := by
      have h1 : 1 / r' < 1 / p := by
        have hinv := hconjr.inv_add_inv_eq_one
        simp only [one_div] at hsub ⊢
        linarith
      exact (one_div_lt_one_div hr'0 hp0).mp h1
    have hK_swap : AEMeasurable (Function.uncurry (Function.swap K)) (ν.prod μ) := hK.prod_swap
    have hbil_swap : ∀ (k : β → ℝ≥0∞) (h : α → ℝ≥0∞), AEMeasurable k ν → AEMeasurable h μ →
        ∫⁻ y, ∫⁻ x, Function.swap K y x * k y * h x ∂μ ∂ν ≤
          M * eLpNorm k (ENNReal.ofReal r) ν * eLpNorm h (ENNReal.ofReal p) μ := by
      intro k h hk hh
      have hprod : AEMeasurable (Function.uncurry fun x y => K x y * h x * k y) (μ.prod ν) :=
        (hK.mul hh.comp_fst).mul hk.comp_snd
      have hswap : ∫⁻ y, ∫⁻ x, Function.swap K y x * k y * h x ∂μ ∂ν =
          ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ := by
        calc ∫⁻ y, ∫⁻ x, Function.swap K y x * k y * h x ∂μ ∂ν
            = ∫⁻ y, ∫⁻ x, K x y * h x * k y ∂μ ∂ν := by
              refine lintegral_congr fun y => lintegral_congr fun x => ?_
              dsimp only [Function.swap]; ring
          _ = ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ := (lintegral_lintegral_swap hprod).symm
      rw [hswap]
      exact (hbil h k hh hk).trans_eq (by ring)
    let t : ℝ := 2 / r'
    have ht1 : 1 ≤ t := (one_le_div hr'0).mpr hr'2.le
    let s : ℝ := p * t
    have hs1 : 1 < s := by
      dsimp only [s, t]
      rw [mul_div_assoc', one_lt_div hr'0]
      nlinarith
    have hs2 : s < 2 := by
      dsimp only [s, t]
      rw [mul_div_assoc', div_lt_iff₀ hr'0]
      linarith
    have hr't : r' * t = 2 := by dsimp only [t]; field_simp
    let M₁ : ℝ≥0∞ := M ^ (1 / t)
    have hM₁_top : M₁ ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hM_top).ne
    have hstar : ∀ h : α → ℝ≥0∞, AEMeasurable h μ →
        eLpNorm (fun y => ∫⁻ x, K x y * h x ∂μ) 2 ν ≤ M₁ * eLpNorm h (ENNReal.ofReal s) μ := by
      intro h hh
      have h' := row_jensen_gain hK_swap hcol hp0 hr'0
        (fun g hg => duality_of_bilinear_enorm hK_swap hconjr hp0 hbil_swap hg) ht1 hh
      simpa only [Function.swap, hr't, ENNReal.ofReal_ofNat] using h'
    let s' : ℝ := s / (s - 1)
    have hconjs : Real.HolderConjugate s s' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hs1, ?_⟩
      dsimp only [s']
      have : s - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hs'0 : 0 < s' := hconjs.symm.pos
    have hs'2 : 2 < s' := by
      have h1 : 1 / s' < 1 / 2 := by
        have hinv := hconjs.inv_add_inv_eq_one
        have hs12 : 1 / 2 < 1 / s := one_div_lt_one_div_of_lt (by linarith) hs2
        simp only [one_div] at hs12 ⊢
        linarith
      exact (one_div_lt_one_div hs'0 (by norm_num)).mp h1
    have hbil_s2 : ∀ (h : α → ℝ≥0∞) (k : β → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
        ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ ≤
          M₁ * eLpNorm h (ENNReal.ofReal s) μ * eLpNorm k (ENNReal.ofReal 2) ν := by
      intro h k hh hk
      have hprod : AEMeasurable (fun z : α × β => K z.1 z.2 * h z.1 * k z.2) (μ.prod ν) :=
        (hK.mul hh.comp_fst).mul hk.comp_snd
      have hKy : ∀ᵐ y ∂ν, AEMeasurable (fun x => K x y) μ :=
        hK.prod_swap.aestronglyMeasurable.prodMk_left.mono fun y hy => hy.aemeasurable
      have hK_int : AEMeasurable (fun y => ∫⁻ x, K x y * h x ∂μ) ν :=
        (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hK_swap hh).aemeasurable
      calc ∫⁻ x, ∫⁻ y, K x y * h x * k y ∂ν ∂μ
          = ∫⁻ y, ∫⁻ x, K x y * h x * k y ∂μ ∂ν := lintegral_lintegral_swap hprod
        _ = ∫⁻ y, (∫⁻ x, K x y * h x ∂μ) * k y ∂ν := by
            refine lintegral_congr_ae (hKy.mono fun y hy => ?_)
            exact lintegral_mul_const'' _ (hy.mul hh)
        _ ≤ (∫⁻ y, (∫⁻ x, K x y * h x ∂μ) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
              (∫⁻ y, k y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hK_int hk
        _ = eLpNorm (fun y => ∫⁻ x, K x y * h x ∂μ) 2 ν * eLpNorm k (ENNReal.ofReal 2) ν := by
            rw [ENNReal.ofReal_ofNat,
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                  (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
                  (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
            simp only [enorm_eq_self, ENNReal.toReal_ofNat]
        _ ≤ M₁ * eLpNorm h (ENNReal.ofReal s) μ * eLpNorm k (ENNReal.ofReal 2) ν := by
            gcongr; exact hstar h hh
    refine ⟨s', M₁, hs'2, hM₁_top, fun f hf => ?_⟩
    simpa only [ENNReal.ofReal_ofNat] using
      duality_of_bilinear_enorm hK hconjs (by norm_num : (0 : ℝ) < 2) hbil_s2 hf

/-- **Combined First-Principles Compactness & Representation Theorem (`RadialData.compactC` + `reprC`):**
From `Hardy.Law μ ν K` (`K ≥ 0`, jointly measurable) and ANY sub-diagonal `L^p × L^r` bilinear bound
(`1 < p, 1 < r, 1 < 1/p + 1/r`), the conditional operator `C := condOp hl hm hp` satisfies:
1. `Riesz.Represents C K`,
2. a hypercontractive gain `L²(ν) → L^q(μ)` for some `q > 2`, and
3. `IsCompactOperator C`! -/
theorem condOp_compact_of_bilinear {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : ℝ → ℝ → ℝ}
    (hl : Hardy.Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y)
    {p r : ℝ} (hp1 : 1 < p) (hr1 : 1 < r) (hsub : 1 < 1 / p + 1 / r)
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hbil : ∀ (h : ℝ → ℝ≥0∞) (k : ℝ → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν ∂μ ≤
        M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν) :
    IsCompactOperator (condOp hl hm hp) ∧
    Riesz.Represents (condOp hl hm hp) K ∧
    ∃ (q : ℝ) (M₀ : ℝ≥0∞), 2 < q ∧ M₀ ≠ ∞ ∧
      ∀ f : Riesz.L2 ν,
        eLpNorm (condOp hl hm hp f) (ENNReal.ofReal q) μ ≤ M₀ * eLpNorm f 2 ν := by
  obtain ⟨q, M₀, hq, hM₀_top, hgain_enorm⟩ :=
    gain_of_bilinear_enorm hm.enorm.aemeasurable (law_row_enorm hl hp) (law_col_enorm hl hm hp)
      hp1 hr1 hsub hM_top hbil
  have hgain : ∀ f : Riesz.L2 ν,
      eLpNorm (condOp hl hm hp f) (ENNReal.ofReal q) μ ≤ M₀ * eLpNorm f 2 ν := by
    intro f
    have hrep := condOp_represents hl hm hp f
    calc eLpNorm (condOp hl hm hp f) (ENNReal.ofReal q) μ
        ≤ eLpNorm (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) (ENNReal.ofReal q) μ := by
          refine eLpNorm_mono_enorm_ae (hrep.mono fun x hx => ?_)
          rw [enorm_eq_self, hx.2]
          refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
          simp_rw [enorm_mul]
      _ ≤ M₀ * eLpNorm (fun y => ‖f y‖ₑ) 2 ν :=
          hgain_enorm (fun y => ‖f y‖ₑ) (Lp.aestronglyMeasurable f).aemeasurable.enorm
      _ = M₀ * eLpNorm f 2 ν := by rw [eLpNorm_enorm f]
  exact ⟨condOp_compact_of_hypercontractive hl hm hp hq hM₀_top hgain,
    condOp_represents hl hm hp, ⟨q, M₀, hq, hM₀_top, hgain⟩⟩

end HypercontractiveGain

/-! ## Section 3: General Young Convolution & Cylindrical Riesz Kernel $G_0(w)$ -/

section GeneralYoung

/-- **General Young's convolution inequality in `[0, ∞]` on `ℝ`:**
for `1 < s`, `1 < p`, `1 < q` with `1 / s + 1 / p = 1 + 1 / q`,
`‖G * f‖_q ≤ ‖G‖_s · ‖f‖_p`. Proved directly via 3-factor Hölder + Tonelli + translation invariance. -/
theorem eLpNorm_conv_le_young {s p q : ℝ} (hs : 1 < s) (hp : 1 < p) (hq : 1 < q)
    (hexp : 1 / s + 1 / p = 1 + 1 / q)
    {G f : ℝ → ℝ≥0∞} (hG : AEMeasurable G volume) (hf : AEMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ y, G (x - y) * f y) (ENNReal.ofReal q) volume ≤
      eLpNorm G (ENNReal.ofReal s) volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  -- Strict ordering: s < q and p < q
  have h1sq : 0 < 1 / s - 1 / q := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have h1pq : 0 < 1 / p - 1 / q := by
    have : 1 / s < 1 := (div_lt_one hs0).mpr hs
    linarith
  have hsq : s < q := (one_div_lt_one_div hq0 hs0).mp (by linarith)
  have hqs : 1 < q / s := (one_lt_div hs0).mpr hsq
  -- Conjugate pairs for the two Hölder steps
  let v₁ : ℝ := s / (s - 1)
  have hv₁ : Real.HolderConjugate s v₁ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs, ?_⟩
    dsimp only [v₁]
    have : s - 1 ≠ 0 := by linarith
    field_simp
    ring
  let u₂ : ℝ := q / s
  let v₂ : ℝ := q / (q - s)
  have huv₂ : Real.HolderConjugate u₂ v₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hqs, ?_⟩
    dsimp only [u₂, v₂]
    have : q - s ≠ 0 := by linarith
    field_simp
    ring
  -- Pointwise Hölder estimate for each x
  have hGsub : ∀ x : ℝ, AEMeasurable (fun y => G (x - y)) volume := fun x =>
    hG.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hGsub_int : ∀ x : ℝ, ∫⁻ y, G (x - y) ^ s = ∫⁻ w, G w ^ s := fun x =>
    lintegral_sub_left_eq_self (fun w => G w ^ s) x
  have hpoint : ∀ x : ℝ, (∫⁻ y, G (x - y) * f y) ^ q ≤
      (∫⁻ y, G (x - y) ^ s * f y ^ p) *
        (∫⁻ w, G w ^ s) ^ (q / s - 1) * (∫⁻ y, f y ^ p) ^ (q / p - 1) := by
    intro x
    let F₁ : ℝ → ℝ≥0∞ := fun y => G (x - y) * f y ^ (p / q)
    let F₂ : ℝ → ℝ≥0∞ := fun y => f y ^ (p * (1 / p - 1 / q))
    have hsplit : ∀ y, G (x - y) * f y = F₁ y * F₂ y := fun y => by
      dsimp only [F₁, F₂]
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have he : p / q + p * (1 / p - 1 / q) = 1 := by field_simp; ring
      rw [he, ENNReal.rpow_one]
    have hF₁_meas : AEMeasurable F₁ volume := (hGsub x).mul (hf.pow_const _)
    have hF₂_meas : AEMeasurable F₂ volume := hf.pow_const _
    have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hv₁ hF₁_meas hF₂_meas
    -- Bound ∫⁻ F₁^s via the second Hölder step (u₂ = q/s, v₂ = q/(q-s))
    have hF₁_split : ∀ y, F₁ y ^ s =
        (G (x - y) ^ s * f y ^ p) ^ (s / q) * (G (x - y) ^ s) ^ (1 - s / q) := fun y => by
      dsimp only [F₁]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have h1 : s * (s / q) + s * (1 - s / q) = s := by ring
      have h2 : p * (s / q) = p / q * s := by ring
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
            (mul_nonneg hs0.le (sub_nonneg.mpr ((div_le_one hq0).mpr hsq.le))),
          h1, h2]
    have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume huv₂
      (((hGsub x).pow_const s).mul (hf.pow_const p) |>.pow_const (s / q))
      (((hGsub x).pow_const s).pow_const (1 - s / q))
    have hH2_simp1 : (∫⁻ y, ((G (x - y) ^ s * f y ^ p) ^ (s / q)) ^ u₂) =
        ∫⁻ y, G (x - y) ^ s * f y ^ p := by
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.rpow_mul, show (s / q) * u₂ = 1 by dsimp only [u₂]; field_simp, ENNReal.rpow_one]
    have hH2_simp2 : (∫⁻ y, ((G (x - y) ^ s) ^ (1 - s / q)) ^ v₂) = ∫⁻ w, G w ^ s := by
      rw [← hGsub_int x]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.rpow_mul,
          show (1 - s / q) * v₂ = 1 by
            dsimp only [v₂]
            have : q - s ≠ 0 := by linarith
            field_simp,
          ENNReal.rpow_one]
    simp only [Pi.mul_apply] at hH2
    rw [hH2_simp1, hH2_simp2] at hH2
    have hF₁_bd : ∫⁻ y, F₁ y ^ s ≤
        (∫⁻ y, G (x - y) ^ s * f y ^ p) ^ (s / q) * (∫⁻ w, G w ^ s) ^ (1 - s / q) := by
      calc ∫⁻ y, F₁ y ^ s
          = ∫⁻ y, (G (x - y) ^ s * f y ^ p) ^ (s / q) * (G (x - y) ^ s) ^ (1 - s / q) :=
            lintegral_congr hF₁_split
        _ ≤ _ := by
            have hu2 : 1 / u₂ = s / q := by dsimp only [u₂]; field_simp
            have hv2 : 1 / v₂ = 1 - s / q := by dsimp only [v₂]; field_simp
            simpa only [hu2, hv2] using hH2
    have hF₂_bd : ∫⁻ y, F₂ y ^ v₁ = ∫⁻ y, f y ^ p := by
      refine lintegral_congr fun y => ?_
      dsimp only [F₂]
      rw [← ENNReal.rpow_mul]
      have he : p * (1 / p - 1 / q) * v₁ = p := by
        dsimp only [v₁]
        have h1 : 1 / p - 1 / q = 1 - 1 / s := by linarith
        rw [h1]
        have : s - 1 ≠ 0 := by linarith
        field_simp
      rw [he]
    have h1v1 : 1 / v₁ = 1 / p - 1 / q := by
      dsimp only [v₁]
      have : s - 1 ≠ 0 := by linarith
      have h1 : 1 / (s / (s - 1)) = 1 - 1 / s := by field_simp
      linarith
    calc (∫⁻ y, G (x - y) * f y) ^ q
        = (∫⁻ y, F₁ y * F₂ y) ^ q := by simp_rw [hsplit]
      _ ≤ ((∫⁻ y, F₁ y ^ s) ^ (1 / s) * (∫⁻ y, F₂ y ^ v₁) ^ (1 / v₁)) ^ q :=
          ENNReal.rpow_le_rpow hH1 hq0.le
      _ ≤ (((∫⁻ y, G (x - y) ^ s * f y ^ p) ^ (s / q) * (∫⁻ w, G w ^ s) ^ (1 - s / q)) ^ (1 / s) *
            (∫⁻ y, f y ^ p) ^ (1 / p - 1 / q)) ^ q := by
          rw [hF₂_bd, h1v1]
          gcongr
      _ = (∫⁻ y, G (x - y) ^ s * f y ^ p) ^ ((s / q) * (1 / s) * q) *
            (∫⁻ w, G w ^ s) ^ ((1 - s / q) * (1 / s) * q) *
            (∫⁻ y, f y ^ p) ^ ((1 / p - 1 / q) * q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          simp only [mul_assoc]
      _ = (∫⁻ y, G (x - y) ^ s * f y ^ p) *
            (∫⁻ w, G w ^ s) ^ (q / s - 1) * (∫⁻ y, f y ^ p) ^ (q / p - 1) := by
          have e1 : (s / q) * (1 / s) * q = 1 := by field_simp
          have e2 : (1 - s / q) * (1 / s) * q = q / s - 1 := by field_simp
          have e3 : (1 / p - 1 / q) * q = q / p - 1 := by field_simp
          rw [e1, e2, e3, ENNReal.rpow_one]
  -- Integrate in x using Tonelli + translation invariance
  have hprod : AEMeasurable (Function.uncurry fun x y : ℝ => G (x - y) ^ s * f y ^ p)
      (volume.prod volume) :=
    ((hG.pow_const s).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)).mul (hf.pow_const p).comp_snd
  have hint_prod : ∫⁻ x, ∫⁻ y, G (x - y) ^ s * f y ^ p =
      (∫⁻ w, G w ^ s) * (∫⁻ y, f y ^ p) := by
    calc ∫⁻ x, ∫⁻ y, G (x - y) ^ s * f y ^ p
        = ∫⁻ y, ∫⁻ x, G (x - y) ^ s * f y ^ p := lintegral_lintegral_swap hprod
      _ = ∫⁻ y, (∫⁻ x, G (x - y) ^ s) * f y ^ p := by
          refine lintegral_congr fun y => ?_
          exact lintegral_mul_const'' _
            ((hG.pow_const s).comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume y).quasiMeasurePreserving)
      _ = ∫⁻ y, (∫⁻ w, G w ^ s) * f y ^ p := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_sub_right_eq_self (fun w => G w ^ s) y]
      _ = (∫⁻ w, G w ^ s) * (∫⁻ y, f y ^ p) :=
          lintegral_const_mul'' _ (hf.pow_const p)
  have hmain : ∫⁻ x, (∫⁻ y, G (x - y) * f y) ^ q ≤
      (∫⁻ w, G w ^ s) ^ (q / s) * (∫⁻ y, f y ^ p) ^ (q / p) := by
    calc ∫⁻ x, (∫⁻ y, G (x - y) * f y) ^ q
        ≤ ∫⁻ x, (∫⁻ y, G (x - y) ^ s * f y ^ p) *
            ((∫⁻ w, G w ^ s) ^ (q / s - 1) * (∫⁻ y, f y ^ p) ^ (q / p - 1)) := by
          refine lintegral_mono fun x => ?_
          rw [← mul_assoc]
          exact hpoint x
      _ = (∫⁻ x, ∫⁻ y, G (x - y) ^ s * f y ^ p) *
            ((∫⁻ w, G w ^ s) ^ (q / s - 1) * (∫⁻ y, f y ^ p) ^ (q / p - 1)) :=
          lintegral_mul_const'' _ hprod.lintegral_prod_right'
      _ = ((∫⁻ w, G w ^ s) ^ (1 : ℝ) * (∫⁻ w, G w ^ s) ^ (q / s - 1)) *
            ((∫⁻ y, f y ^ p) ^ (1 : ℝ) * (∫⁻ y, f y ^ p) ^ (q / p - 1)) := by
          rw [hint_prod, ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = (∫⁻ w, G w ^ s) ^ (q / s) * (∫⁻ y, f y ^ p) ^ (q / p) := by
          have h1 : 0 ≤ q / s - 1 := sub_nonneg.mpr hqs.le
          have h2 : 0 ≤ q / p - 1 := by
            have hpq : p < q := (one_div_lt_one_div hq0 hp0).mp (by linarith)
            exact sub_nonneg.mpr ((one_lt_div hp0).mpr hpq).le
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one h1,
              ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one h2,
              add_sub_cancel, add_sub_cancel]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hs0.le,
    ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x, (∫⁻ y, G (x - y) * f y) ^ q) ^ (1 / q)
      ≤ ((∫⁻ w, G w ^ s) ^ (q / s) * (∫⁻ y, f y ^ p) ^ (q / p)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hmain (by positivity)
    _ = (∫⁻ w, G w ^ s) ^ (1 / s) * (∫⁻ y, f y ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have e1 : (q / s) * (1 / q) = 1 / s := by field_simp
        have e2 : (q / p) * (1 / q) = 1 / p := by field_simp
        rw [e1, e2]

/-- **Bilinear Young's convolution inequality on `ℝ`:**
for `1 < p, 1 < r, 1 < s` with `1 / p + 1 / r + 1 / s = 2`,
`∫∫ G(x - y) h(x) k(y) ≤ ‖G‖_s ‖h‖_p ‖k‖_r`. -/
theorem bilinear_conv_le_young {p r s : ℝ} (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hexp : 1 / p + 1 / r + 1 / s = 2)
    {G h k : ℝ → ℝ≥0∞} (hG : AEMeasurable G volume) (hh : AEMeasurable h volume)
    (hk : AEMeasurable k volume) :
    ∫⁻ x, ∫⁻ y, G (x - y) * h x * k y ≤
      eLpNorm G (ENNReal.ofReal s) volume *
        eLpNorm h (ENNReal.ofReal p) volume * eLpNorm k (ENNReal.ofReal r) volume := by
  have hp0 : 0 < p := by linarith
  let p' : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [p']
    have : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hp'1 : 1 < p' := hconj.symm.lt
  have hp'0 : 0 < p' := hconj.symm.pos
  have hexp' : 1 / s + 1 / r = 1 + 1 / p' := by
    have hinv := hconj.inv_add_inv_eq_one
    simp only [one_div] at hexp ⊢
    linarith
  have hGsub : AEMeasurable (Function.uncurry fun x y : ℝ => G (x - y)) (volume.prod volume) :=
    hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have hconv_meas : AEMeasurable (fun x => ∫⁻ y, G (x - y) * k y) volume :=
    (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hGsub hk).aemeasurable
  have hG_row : ∀ x : ℝ, AEMeasurable (fun y => G (x - y)) volume := fun x =>
    hG.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  calc ∫⁻ x, ∫⁻ y, G (x - y) * h x * k y
      = ∫⁻ x, h x * ∫⁻ y, G (x - y) * k y := by
        refine lintegral_congr fun x => ?_
        refine (lintegral_congr fun y => ?_).trans
          (lintegral_const_mul'' (h x) ((hG_row x).mul hk))
        ring
    _ ≤ (∫⁻ x, h x ^ p) ^ (1 / p) * (∫⁻ x, (∫⁻ y, G (x - y) * k y) ^ p') ^ (1 / p') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hh hconv_meas
    _ = eLpNorm h (ENNReal.ofReal p) volume *
          eLpNorm (fun x => ∫⁻ y, G (x - y) * k y) (ENNReal.ofReal p') volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
        simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hp'0.le]
    _ ≤ eLpNorm h (ENNReal.ofReal p) volume *
          (eLpNorm G (ENNReal.ofReal s) volume * eLpNorm k (ENNReal.ofReal r) volume) := by
        gcongr
        exact eLpNorm_conv_le_young hs hr hp'1 hexp' hG hk
    _ = eLpNorm G (ENNReal.ofReal s) volume *
          eLpNorm h (ENNReal.ofReal p) volume * eLpNorm k (ENNReal.ofReal r) volume := by ring

/-- **Cylindrical `L² → L^(2+ε)` convolution gain:** for any `G ∈ L^s(ℝ)` with `1 < s < 2`,
convolution with `G` maps `L²(ℝ) → L^(2s/(2-s))(ℝ)` with `2s/(2-s) > 2`. -/
theorem eLpNorm_conv_L2_gain {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {G f : ℝ → ℝ≥0∞} (hG : AEMeasurable G volume) (hf : AEMeasurable f volume) :
    let q := 2 * s / (2 - s)
    2 < q ∧
    eLpNorm (fun x => ∫⁻ y, G (x - y) * f y) (ENNReal.ofReal q) volume ≤
      eLpNorm G (ENNReal.ofReal s) volume * eLpNorm f 2 volume := by
  intro q
  have h2s : 0 < 2 - s := by linarith
  have hq2 : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ h2s]; linarith
  have hq1 : 1 < q := by linarith
  have hexp : 1 / s + 1 / 2 = 1 + 1 / q := by dsimp only [q]; field_simp; ring
  refine ⟨hq2, ?_⟩
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_conv_le_young hs1 (by norm_num : (1 : ℝ) < 2) hq1 hexp hG hf

end GeneralYoung

section CylindricalKernel

/-- Cylindrical angular factor `j₀(z)` in dimension `n = 1` (corresponding to `Riesz.omegaOne`). -/
def cylJ0_one (l : ℝ) (z : ℝ) : ℝ :=
  ((1 - Real.exp (-z)) ^ (-l) + (1 + Real.exp (-z)) ^ (-l)) / 2

/-- Cylindrical angular factor `j₀(z)` in dimension `n = m + 2 ≥ 2` (corresponding to `Riesz.angular`). -/
def cylJ0_polar (m : ℕ) (α : ℝ) (z : ℝ) : ℝ :=
  Riesz.meanAngle m ((α - ((m : ℝ) + 2)) / 2) (Real.exp (-z)) / Riesz.meanAngle m 0 0

/-- Cylindrical radial convolution kernel `G₀(w) = e^(-B w₊ - A w₋) j₀(|w|)`. -/
def cylG0 (j0 : ℝ → ℝ) (A B : ℝ) (w : ℝ) : ℝ :=
  if w = 0 then 0 else Real.exp (-B * max w 0 - A * max (-w) 0) * j0 |w|

/-- Exact identity relating `cylG0 (cylJ0_one (A + B))` to `Riesz.omegaOne` on `t < s`. -/
theorem cylG0_one_eq_omegaOne_lt {A B t s : ℝ} (h : t < s) :
    cylG0 (cylJ0_one (A + B)) A B (t - s) =
      Real.exp (A * t + B * s) * Riesz.omegaOne (A + B) (Real.exp t) (Real.exp s) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr h.ne
  have hneg : t - s < 0 := sub_neg.mpr h
  have hmax1 : max (t - s) 0 = 0 := max_eq_right hneg.le
  have hmax2 : max (-(t - s)) 0 = s - t := by rw [neg_sub]; exact max_eq_left (sub_pos.mpr h).le
  have habs : |t - s| = s - t := by rw [abs_of_neg hneg, neg_sub]
  have h1 : Real.exp s - Real.exp t = Real.exp s * (1 - Real.exp (-(s - t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp s + Real.exp t = Real.exp s * (1 + Real.exp (-(s - t))) := by
    rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
  have hpos1 : 0 < 1 - Real.exp (-(s - t)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hpos2 : 0 < 1 + Real.exp (-(s - t)) := by positivity
  unfold cylG0 cylJ0_one Riesz.omegaOne
  rw [ite_eq_right hne, hmax1, hmax2, habs, h1, h2,
      Real.mul_rpow (Real.exp_pos s).le hpos1.le,
      Real.mul_rpow (Real.exp_pos s).le hpos2.le,
      ← Real.exp_mul]
  have hexp_eq : Real.exp (A * t + B * s) * Real.exp (s * -(A + B)) =
      Real.exp (-B * 0 - A * (s - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-B * 0 - A * (s - t)) *
        (((1 - Real.exp (-(s - t))) ^ (-(A + B)) + (1 + Real.exp (-(s - t))) ^ (-(A + B))) / 2)
      = Real.exp (A * t + B * s) * Real.exp (s * -(A + B)) *
        (((1 - Real.exp (-(s - t))) ^ (-(A + B)) + (1 + Real.exp (-(s - t))) ^ (-(A + B))) / 2) := by
        rw [hexp_eq]
    _ = _ := by ring

/-- Exact identity relating `cylG0 (cylJ0_polar m α)` to `Riesz.angular` on `t < s`. -/
theorem cylG0_polar_eq_angular_lt (m : ℕ) {α A B t s : ℝ} (hAB : A + B = (m : ℝ) + 2 - α)
    (h : t < s) :
    cylG0 (cylJ0_polar m α) A B (t - s) =
      Real.exp (A * t + B * s) * Riesz.angular m α (Real.exp t) (Real.exp s) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr h.ne
  have hneg : t - s < 0 := sub_neg.mpr h
  have hmax1 : max (t - s) 0 = 0 := max_eq_right hneg.le
  have hmax2 : max (-(t - s)) 0 = s - t := by rw [neg_sub]; exact max_eq_left (sub_pos.mpr h).le
  have habs : |t - s| = s - t := by rw [abs_of_neg hneg, neg_sub]
  unfold cylG0 cylJ0_polar Riesz.angular
  rw [ite_eq_right hne, hmax1, hmax2, habs, ← Real.exp_sub, show t - s = -(s - t) by ring,
      ← Real.exp_mul]
  have hexp_eq : Real.exp (A * t + B * s) * Real.exp (s * (α - ((m : ℝ) + 2))) =
      Real.exp (-B * 0 - A * (s - t)) := by
    rw [← Real.exp_add]; congr 1; linear_combination s * hAB
  calc Real.exp (-B * 0 - A * (s - t)) *
        (Riesz.meanAngle m ((α - ((m : ℝ) + 2)) / 2) (Real.exp (-(s - t))) / Riesz.meanAngle m 0 0)
      = Real.exp (A * t + B * s) * Real.exp (s * (α - ((m : ℝ) + 2))) *
        (Riesz.meanAngle m ((α - ((m : ℝ) + 2)) / 2) (Real.exp (-(s - t))) / Riesz.meanAngle m 0 0) := by
        rw [hexp_eq]
    _ = _ := by ring

/-- Convexity lower bound: `(1 - e⁻¹) z ≤ 1 - e^(-z)` for `z ∈ [0, 1]`. -/
theorem one_sub_exp_neg_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - Real.exp (-1)) * z ≤ 1 - Real.exp (-z) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hz1) hz0 (by ring : (1 - z) + z = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero, mul_one] at hconv
  linarith

/-- Exact algebraic chord lower bounds: `(1 - t)² ≤ chord t θ` and `t sin² θ ≤ chord t θ`. -/
theorem chord_ge_sq {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : (1 - t) ^ 2 ≤ Riesz.chord t θ := by
  unfold Riesz.chord
  nlinarith [Real.cos_le_one θ]

theorem chord_ge_sin_sq {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    t * Real.sin θ ^ 2 ≤ Riesz.chord t θ := by
  have h : Riesz.chord t θ - t * Real.sin θ ^ 2 = (1 - t) ^ 2 + t * (1 - Real.cos θ) ^ 2 := by
    unfold Riesz.chord
    linear_combination -t * Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (1 - t), sq_nonneg (1 - Real.cos θ)]

/-- Positivity and polar-cap upper bound for `cylJ0_one (1 - α)` (`n = 1, 0 < α < 1`). -/
theorem cylJ0_one_pos_and_le {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    (∀ z > 0, 0 < cylJ0_one (1 - α) z) ∧
    ∃ C > 0, ∀ z > 0, cylJ0_one (1 - α) z ≤ C * max 1 (z ^ (α - 1)) := by
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  constructor
  · intro z hz
    unfold cylJ0_one
    have hpos1 : 0 < 1 - Real.exp (-z) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hpos2 : 0 < 1 + Real.exp (-z) := by positivity
    positivity
  · refine ⟨(1 - Real.exp (-1)) ^ (α - 1) + 1, by positivity, fun z hz => ?_⟩
    unfold cylJ0_one
    have hpos1 : 0 < 1 - Real.exp (-z) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hpos2 : 1 ≤ 1 + Real.exp (-z) := le_add_of_nonneg_right (Real.exp_pos _).le
    have hterm2 : (1 + Real.exp (-z)) ^ (-(1 - α)) ≤ 1 := by
      rw [show -(1 - α) = α - 1 by ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hpos2 (by linarith)
    by_cases hz1 : z ≤ 1
    · have hge := one_sub_exp_neg_ge hz.le hz1
      have hterm1 : (1 - Real.exp (-z)) ^ (-(1 - α)) ≤
          (1 - Real.exp (-1)) ^ (α - 1) * z ^ (α - 1) := by
        rw [show -(1 - α) = α - 1 by ring, ← Real.mul_rpow h1e.le hz.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos h1e hz) hge (by linarith)
      have hz_ge : 1 ≤ z ^ (α - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz1 (by linarith)
      have hmax : max 1 (z ^ (α - 1)) = z ^ (α - 1) := max_eq_right hz_ge
      rw [hmax]
      have hC1 : (1 - Real.exp (-1)) ^ (α - 1) * z ^ (α - 1) + 1 ≤
          ((1 - Real.exp (-1)) ^ (α - 1) + 1) * z ^ (α - 1) := by nlinarith
      have hsum : (1 - Real.exp (-z)) ^ (-(1 - α)) + (1 + Real.exp (-z)) ^ (-(1 - α)) ≤
          ((1 - Real.exp (-1)) ^ (α - 1) + 1) * z ^ (α - 1) := by linarith
      have hnn : 0 ≤ ((1 - Real.exp (-1)) ^ (α - 1) + 1) * z ^ (α - 1) := by positivity
      linarith
    · push Not at hz1
      have hge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-z) := by
        have : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hterm1 : (1 - Real.exp (-z)) ^ (-(1 - α)) ≤ (1 - Real.exp (-1)) ^ (α - 1) := by
        rw [show -(1 - α) = α - 1 by ring]
        exact Real.rpow_le_rpow_of_nonpos h1e hge (by linarith)
      have h1le : 1 ≤ max 1 (z ^ (α - 1)) := le_max_left _ _
      have hCpos : 0 ≤ (1 - Real.exp (-1)) ^ (α - 1) + 1 := by positivity
      calc ((1 - Real.exp (-z)) ^ (-(1 - α)) + (1 + Real.exp (-z)) ^ (-(1 - α))) / 2
          ≤ ((1 - Real.exp (-1)) ^ (α - 1) + 1) / 2 := by linarith
        _ ≤ ((1 - Real.exp (-1)) ^ (α - 1) + 1) * 1 := by linarith
        _ ≤ ((1 - Real.exp (-1)) ^ (α - 1) + 1) * max 1 (z ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left h1le hCpos

/-- Integrability of `(sin θ)^r` on `[0, π]` for every `r > -1`. -/
theorem integrableOn_sin_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun θ => Real.sin θ ^ r) (Icc 0 Real.pi) volume := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < Real.pi / 2 := by positivity
  by_cases hr0 : 0 ≤ r
  · have hcont : ContinuousOn (fun θ => Real.sin θ ^ r) (Icc 0 Real.pi) :=
      fun θ _ => (Real.continuous_sin.continuousAt.rpow_const (Or.inr hr0)).continuousWithinAt
    exact hcont.integrableOn_Icc
  · push Not at hr0
    have hsplit : Icc (0 : ℝ) Real.pi = Icc 0 (Real.pi / 2) ∪ Icc (Real.pi / 2) Real.pi := by
      ext x; simp only [mem_Icc, mem_union]; constructor <;> intro h
      · rcases le_total x (Real.pi / 2) with hx | hx
        · exact Or.inl ⟨h.1, hx⟩
        · exact Or.inr ⟨hx, h.2⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hsplit]
    have hmeas : AEStronglyMeasurable (fun θ => Real.sin θ ^ r) (volume.restrict (Icc 0 Real.pi)) :=
      (Real.continuous_sin.measurable.pow_const r).aestronglyMeasurable
    -- Left half [0, π/2]: sin θ ≥ (2/π) θ
    have hleft : IntegrableOn (fun θ => Real.sin θ ^ r) (Icc 0 (Real.pi / 2)) volume := by
      refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Icc.symm
      have hdom : IntegrableOn (fun θ => (2 / Real.pi) ^ r * θ ^ r) (Ioo 0 (Real.pi / 2)) volume :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hpi2).2 hr).const_mul _
      refine hdom.mono' (Real.continuous_sin.measurable.pow_const r).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
      have hsin_ge : (2 / Real.pi) * θ ≤ Real.sin θ := by
        simpa [mul_comm] using Real.mul_le_sin hθ.1.le hθ.2.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le r),
          ← Real.mul_rpow (by positivity) hθ.1.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hθ.1) hsin_ge hr0.le
    -- Right half [π/2, π]: reflect u = π - θ
    have hright : IntegrableOn (fun θ => Real.sin θ ^ r) (Icc (Real.pi / 2) Real.pi) volume := by
      have hmp := Measure.measurePreserving_sub_left volume Real.pi
      have himg : (fun θ => Real.pi - θ) ⁻¹' Icc 0 (Real.pi / 2) = Icc (Real.pi / 2) Real.pi := by
        ext θ; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft Real.pi).measurableEmbedding).2 hleft
      rw [himg] at hcomp
      refine hcomp.congr_fun (fun θ _ => ?_) measurableSet_Icc
      simp [Real.sin_pi_sub]
    exact hleft.union hright

/-- **Polar-cap positivity and sharp upper bound for `cylJ0_polar m α` (`n = m + 2 ≥ 2, 0 < α < n`):**
for every `0 < σ < min 1 α`, `0 < cylJ0_polar m α z ≤ C * max 1 (z ^ (σ - 1))` for all `z > 0`. -/
theorem cylJ0_polar_pos_and_le (m : ℕ) {α σ : ℝ} (_hα0 : 0 < α) (hαn : α < (m : ℝ) + 2)
    (hσ0 : 0 < σ) (hσ1 : σ < min 1 α) :
    (∀ z > 0, 0 < cylJ0_polar m α z) ∧
    ∃ C > 0, ∀ z > 0, cylJ0_polar m α z ≤ C * max 1 (z ^ (σ - 1)) := by
  have hσ_lt1 : σ < 1 := lt_of_lt_of_le hσ1 (min_le_left _ _)
  have hσ_ltα : σ < α := lt_of_lt_of_le hσ1 (min_le_right _ _)
  have hden : 0 < Riesz.meanAngle m 0 0 := Riesz.meanAngle_pos m 0 ⟨by norm_num, by norm_num⟩
  constructor
  · intro z hz
    unfold cylJ0_polar
    have ht : Real.exp (-z) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.exp_pos (-z)], Real.exp_lt_one_iff.mpr (by linarith)⟩
    exact div_pos (Riesz.meanAngle_pos m _ ht) hden
  · -- Split z ∈ (0, 1] vs z > 1
    let a : ℝ := 1 - σ
    let lam : ℝ := (m : ℝ) + 2 - α
    have ha0 : 0 < a := by dsimp only [a]; linarith
    have ha1 : a < 1 := by dsimp only [a]; linarith
    have hlam0 : 0 < lam := by dsimp only [lam]; linarith
    have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    -- Integral bound on [0, π] for sin θ ^ (α - 1 - σ)
    have hsin_int : IntegrableOn (fun θ => Real.sin θ ^ (α - 1 - σ)) (Icc 0 Real.pi) volume :=
      integrableOn_sin_rpow (by linarith)
    let I_sin : ℝ := ∫ θ in Icc 0 Real.pi, Real.sin θ ^ (α - 1 - σ)
    have hI_sin_nn : 0 ≤ I_sin := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun θ hθ => Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _)
    -- Uniform constant covering both z ≤ 1 and z > 1
    let C_far : ℝ := Real.pi * ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2) / Riesz.meanAngle m 0 0
    let C_near1 : ℝ := Real.exp (lam / 2) * (1 - Real.exp (-1)) ^ (σ - 1) * I_sin / Riesz.meanAngle m 0 0
    let C_near2 : ℝ := Real.pi * (1 - Real.exp (-1)) ^ (σ - 1) / Riesz.meanAngle m 0 0
    let C : ℝ := max (max C_far C_near1) C_near2 + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ C_far := by dsimp only [C_far]; positivity
      have h2 : 0 ≤ max (max C_far C_near1) C_near2 := le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    refine ⟨C, hC_pos, fun z hz => ?_⟩
    set t := Real.exp (-z)
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have hq_eq : (α - ((m : ℝ) + 2)) / 2 = -lam / 2 := by dsimp only [lam]; ring
    have hshell_int : IntegrableOn (Riesz.shell m (-lam / 2) t) (Icc 0 Real.pi) volume := by
      have hcont : Continuous (Riesz.shell m (-lam / 2) t) := by
        unfold Riesz.shell
        refine (Real.continuous_sin.pow m).mul ?_
        exact Continuous.rpow_const (by unfold Riesz.chord; fun_prop)
          fun θ => Or.inl (Riesz.chord_pos ht_mem θ).ne'
      exact hcont.continuousOn.integrableOn_Icc
    by_cases hz1 : z ≤ 1
    · have hte : Real.exp (-1) ≤ t := Real.exp_le_exp.mpr (by linarith)
      have h1t_ge : (1 - Real.exp (-1)) * z ≤ 1 - t := one_sub_exp_neg_ge hz.le hz1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have h1t_le1 : 1 - t ≤ 1 := by linarith
      have hz_ge : 1 ≤ z ^ (σ - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz1 (by linarith)
      have hmax : max 1 (z ^ (σ - 1)) = z ^ (σ - 1) := max_eq_right hz_ge
      rw [hmax]
      unfold cylJ0_polar Riesz.meanAngle
      rw [hq_eq]
      by_cases hlam_gt : a < lam
      · -- Case lam > a: split chord^(lam/2) = chord^(a/2) * chord^((lam-a)/2)
        have hma : 0 < lam - a := sub_pos.mpr hlam_gt
        have hbound_pt : ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi),
            Riesz.shell m (-lam / 2) t θ ≤
              (Real.exp (lam / 2) * (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) *
                Real.sin θ ^ (α - 1 - σ) := by
          have hIoo : Ioo (0 : ℝ) Real.pi =ᵐ[volume] Icc (0 : ℝ) Real.pi := Ioo_ae_eq_Icc
          have hmem : ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), θ ∈ Ioo 0 Real.pi := by
            rw [← Measure.restrict_congr_set hIoo]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [hmem] with θ hθ
          have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
          have hch_pos : 0 < Riesz.chord t θ := Riesz.chord_pos ht_mem θ
          have hc1 : (1 - t) ^ 2 ≤ Riesz.chord t θ := chord_ge_sq ht0.le θ
          have hc2 : t * Real.sin θ ^ 2 ≤ Riesz.chord t θ := chord_ge_sin_sq ht0.le θ
          have hch_pow : (1 - t) ^ a * (t ^ ((lam - a) / 2) * Real.sin θ ^ (lam - a)) ≤
              Riesz.chord t θ ^ (lam / 2) := by
            have h1 : (1 - t) ^ a ≤ Riesz.chord t θ ^ (a / 2) := by
              calc (1 - t) ^ a = ((1 - t) ^ (2 : ℝ)) ^ (a / 2) := by
                    rw [← Real.rpow_mul h1t_pos.le]; congr 1; ring
                _ = ((1 - t) ^ 2) ^ (a / 2) := by norm_cast
                _ ≤ Riesz.chord t θ ^ (a / 2) := Real.rpow_le_rpow (sq_nonneg _) hc1 (by positivity)
            have h2 : t ^ ((lam - a) / 2) * Real.sin θ ^ (lam - a) ≤
                Riesz.chord t θ ^ ((lam - a) / 2) := by
              calc t ^ ((lam - a) / 2) * Real.sin θ ^ (lam - a)
                  = t ^ ((lam - a) / 2) * (Real.sin θ ^ (2 : ℝ)) ^ ((lam - a) / 2) := by
                    congr 1; rw [← Real.rpow_mul hsin0.le]; congr 1; ring
                _ = (t * Real.sin θ ^ 2) ^ ((lam - a) / 2) := by
                    rw [← Real.mul_rpow ht0.le (by positivity)]; norm_cast
                _ ≤ Riesz.chord t θ ^ ((lam - a) / 2) :=
                    Real.rpow_le_rpow (by positivity) hc2 (by positivity)
            calc (1 - t) ^ a * (t ^ ((lam - a) / 2) * Real.sin θ ^ (lam - a))
                ≤ Riesz.chord t θ ^ (a / 2) * Riesz.chord t θ ^ ((lam - a) / 2) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = Riesz.chord t θ ^ (lam / 2) := by
                  rw [← Real.rpow_add hch_pos]; congr 1; ring
          have hch_inv : Riesz.chord t θ ^ (-lam / 2) ≤
              t ^ (-(lam - a) / 2) * (1 - t) ^ (-a) * Real.sin θ ^ (-(lam - a)) := by
            have hneg : Riesz.chord t θ ^ (-lam / 2) = (Riesz.chord t θ ^ (lam / 2))⁻¹ := by
              rw [show -lam / 2 = -(lam / 2) by ring, Real.rpow_neg hch_pos.le]
            rw [hneg]
            calc (Riesz.chord t θ ^ (lam / 2))⁻¹
                ≤ ((1 - t) ^ a * (t ^ ((lam - a) / 2) * Real.sin θ ^ (lam - a)))⁻¹ :=
                  inv_anti₀ (by positivity) hch_pow
              _ = t ^ (-(lam - a) / 2) * (1 - t) ^ (-a) * Real.sin θ ^ (-(lam - a)) := by
                  rw [mul_inv, mul_inv,
                      show -(lam - a) / 2 = -((lam - a) / 2) by ring,
                      Real.rpow_neg ht0.le, Real.rpow_neg h1t_pos.le, Real.rpow_neg hsin0.le]
                  ring
          have ht_bd : t ^ (-(lam - a) / 2) ≤ Real.exp (lam / 2) := by
            have h1 : t ^ (-(lam - a) / 2) ≤ Real.exp (-1) ^ (-(lam - a) / 2) :=
              Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hte (by linarith)
            refine h1.trans ?_
            rw [← Real.exp_mul]
            exact Real.exp_le_exp.mpr (by linarith)
          have h1t_bd : (1 - t) ^ (-a) ≤ (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1) := by
            rw [show -a = σ - 1 by dsimp only [a]; ring, ← Real.mul_rpow h1e.le hz.le]
            exact Real.rpow_le_rpow_of_nonpos (mul_pos h1e hz) h1t_ge (by linarith)
          unfold Riesz.shell
          calc Real.sin θ ^ m * Riesz.chord t θ ^ (-lam / 2)
              ≤ Real.sin θ ^ m * (t ^ (-(lam - a) / 2) * (1 - t) ^ (-a) * Real.sin θ ^ (-(lam - a))) :=
                mul_le_mul_of_nonneg_left hch_inv (pow_nonneg hsin0.le _)
            _ = (t ^ (-(lam - a) / 2) * (1 - t) ^ (-a)) *
                  (Real.sin θ ^ (m : ℝ) * Real.sin θ ^ (-(lam - a))) := by
                rw [Real.rpow_natCast]; ring
            _ = (t ^ (-(lam - a) / 2) * (1 - t) ^ (-a)) * Real.sin θ ^ (α - 1 - σ) := by
                rw [← Real.rpow_add hsin0]
                congr 2; dsimp only [lam, a]; ring
            _ ≤ (Real.exp (lam / 2) * ((1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1))) *
                  Real.sin θ ^ (α - 1 - σ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsin0.le _)
                exact mul_le_mul ht_bd h1t_bd (by positivity) (by positivity)
            _ = _ := by ring
        have hint_le : (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) ≤
            (Real.exp (lam / 2) * (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) * I_sin := by
          rw [← integral_const_mul]
          exact integral_mono_ae hshell_int (hsin_int.const_mul _) hbound_pt
        have hC_ge : C_near1 ≤ C :=
          (le_trans (le_max_right C_far C_near1) (le_max_left _ _)).trans (by linarith)
        calc (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) / Riesz.meanAngle m 0 0
            ≤ ((Real.exp (lam / 2) * (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) * I_sin) /
                Riesz.meanAngle m 0 0 := div_le_div_of_nonneg_right hint_le hden.le
          _ = C_near1 * z ^ (σ - 1) := by dsimp only [C_near1]; ring
          _ ≤ C * z ^ (σ - 1) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      · -- Case lam ≤ a: chord^(-lam/2) ≤ (1 - t)^(-lam) ≤ (1 - t)^(-a) directly!
        push Not at hlam_gt
        have hbound_pt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
            Riesz.shell m (-lam / 2) t θ ≤ (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1) := by
          intro θ hθ
          have hsin_le : Real.sin θ ^ m ≤ 1 := pow_le_one₀ (Real.sin_nonneg_of_mem_Icc hθ) (Real.sin_le_one θ)
          have hch_pos : 0 < Riesz.chord t θ := Riesz.chord_pos ht_mem θ
          have h1 : Riesz.chord t θ ^ (-lam / 2) ≤ (1 - t) ^ (-lam) := by
            calc Riesz.chord t θ ^ (-lam / 2)
                ≤ ((1 - t) ^ 2) ^ (-lam / 2) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h1t_pos) (chord_ge_sq ht0.le θ) (by linarith)
              _ = (1 - t) ^ (-lam) := by
                  rw [show ((1 - t) ^ 2 : ℝ) = (1 - t) ^ (2 : ℝ) by norm_cast,
                      ← Real.rpow_mul h1t_pos.le]; congr 1; ring
          have h2 : (1 - t) ^ (-lam) ≤ (1 - t) ^ (-a) :=
            Real.rpow_le_rpow_of_exponent_ge h1t_pos h1t_le1 (by linarith)
          have h3 : (1 - t) ^ (-a) ≤ (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1) := by
            rw [show -a = σ - 1 by dsimp only [a]; ring, ← Real.mul_rpow h1e.le hz.le]
            exact Real.rpow_le_rpow_of_nonpos (mul_pos h1e hz) h1t_ge (by linarith)
          unfold Riesz.shell
          calc Real.sin θ ^ m * Riesz.chord t θ ^ (-lam / 2)
              ≤ 1 * Riesz.chord t θ ^ (-lam / 2) :=
                mul_le_mul_of_nonneg_right hsin_le (Real.rpow_nonneg hch_pos.le _)
            _ = Riesz.chord t θ ^ (-lam / 2) := one_mul _
            _ ≤ _ := (h1.trans h2).trans h3
        have hint_le : (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) ≤
            Real.pi * ((1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) := by
          have hconst : (∫ _θ in Icc (0 : ℝ) Real.pi, (1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) =
              Real.pi * ((1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1)) := by
            simp [Measure.real, Real.volume_Icc, Real.pi_pos.le]
          rw [← hconst]
          exact integral_mono_ae hshell_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (ae_restrict_of_forall_mem measurableSet_Icc hbound_pt)
        have hC_ge : C_near2 ≤ C := (le_max_right _ _).trans (by linarith)
        calc (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) / Riesz.meanAngle m 0 0
            ≤ (Real.pi * ((1 - Real.exp (-1)) ^ (σ - 1) * z ^ (σ - 1))) / Riesz.meanAngle m 0 0 :=
              div_le_div_of_nonneg_right hint_le hden.le
          _ = C_near2 * z ^ (σ - 1) := by dsimp only [C_near2]; ring
          _ ≤ C * z ^ (σ - 1) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    · -- Case z > 1: t = exp(-z) < exp(-1), so chord(t, θ) ≥ (1 - exp(-1))^2
      push Not at hz1
      have hte : t ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h1t_ge : 1 - Real.exp (-1) ≤ 1 - t := by linarith
      have hbound_pt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
          Riesz.shell m (-lam / 2) t θ ≤ ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2) := by
        intro θ hθ
        have hsin_le : Real.sin θ ^ m ≤ 1 := pow_le_one₀ (Real.sin_nonneg_of_mem_Icc hθ) (Real.sin_le_one θ)
        have hch_pos : 0 < Riesz.chord t θ := Riesz.chord_pos ht_mem θ
        have hch_ge : (1 - Real.exp (-1)) ^ 2 ≤ Riesz.chord t θ :=
          (pow_le_pow_left₀ h1e.le h1t_ge 2).trans (chord_ge_sq ht0.le θ)
        unfold Riesz.shell
        calc Real.sin θ ^ m * Riesz.chord t θ ^ (-lam / 2)
            ≤ 1 * Riesz.chord t θ ^ (-lam / 2) :=
              mul_le_mul_of_nonneg_right hsin_le (Real.rpow_nonneg hch_pos.le _)
          _ = Riesz.chord t θ ^ (-lam / 2) := one_mul _
          _ ≤ ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h1e) hch_ge (by linarith)
      unfold cylJ0_polar Riesz.meanAngle
      rw [hq_eq]
      have hint_le : (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) ≤
          Real.pi * ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2) := by
        have hconst : (∫ _θ in Icc (0 : ℝ) Real.pi, ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2)) =
            Real.pi * ((1 - Real.exp (-1)) ^ 2) ^ (-lam / 2) := by
          simp [Measure.real, Real.volume_Icc, Real.pi_pos.le]
        rw [← hconst]
        exact integral_mono_ae hshell_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (ae_restrict_of_forall_mem measurableSet_Icc hbound_pt)
      have hC_ge : C_far ≤ C :=
        (le_trans (le_max_left C_far C_near1) (le_max_left _ _)).trans (by linarith)
      calc (∫ θ in Icc 0 Real.pi, Riesz.shell m (-lam / 2) t θ) / Riesz.meanAngle m 0 0
          ≤ C_far := div_le_div_of_nonneg_right hint_le hden.le
        _ ≤ C := hC_ge
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * max 1 (z ^ (σ - 1)) := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le

/-- **`L^s(ℝ)` integrability of the cylindrical majorant** `e^(-B w₊ - A w₋) max(1, |w|^(σ - 1))`
for all `A > 0`, `B > 0`, `0 < σ ≤ 1`, and `1 ≤ s` with `s * (1 - σ) < 1`. -/
theorem memLp_cylMajorant {A B σ s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (_hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hs1 : 1 ≤ s) (hsσ : s * (1 - σ) < 1) :
    MemLp (fun w : ℝ => Real.exp (-B * max w 0 - A * max (-w) 0) * max 1 (|w| ^ (σ - 1)))
      (ENNReal.ofReal s) volume := by
  have hs0 : 0 < s := by linarith
  let Φ : ℝ → ℝ := fun w => Real.exp (-B * max w 0 - A * max (-w) 0) * max 1 (|w| ^ (σ - 1))
  have hΦ_nn : ∀ w, 0 ≤ Φ w := fun w =>
    mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
  have hΦ_meas : AEStronglyMeasurable Φ volume := by
    have hm : Measurable Φ := by
      unfold Φ
      fun_prop
    exact hm.aestronglyMeasurable
  -- Show ∫ |Φ w|^s < ∞ by splitting ℝ into (-∞, -1], (-1, 0), {0}, (0, 1), [1, ∞)
  have hint_pow : Integrable (fun w => Φ w ^ s) volume := by
    have hsplit_union : (univ : Set ℝ) = (Iic (-1) ∪ Icc (-1) 1) ∪ Ici 1 := by
      ext w; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
      rcases le_total w (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_total w 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    rw [← integrableOn_univ, hsplit_union]
    -- Piece 1: Iic (-1)
    have h1 : IntegrableOn (fun w => Φ w ^ s) (Iic (-1)) volume := by
      have hdom : IntegrableOn (fun w : ℝ => Real.exp ((s * A) * w)) (Iic (-1)) volume :=
        integrableOn_exp_mul_Iic (mul_pos hs0 hA) (-1)
      refine hdom.mono' (hΦ_meas.aemeasurable.pow_const s).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
      have hw_le : w ≤ -1 := mem_Iic.mp hw
      have hw_neg : w < 0 := lt_of_le_of_lt hw_le (by norm_num)
      have habs : 1 ≤ |w| := by rw [abs_of_neg hw_neg]; linarith
      have hrp : |w| ^ (σ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos habs (by linarith)
      have hΦw : Φ w = Real.exp (A * w) := by
        dsimp only [Φ]
        rw [max_eq_right hw_neg.le, max_eq_left (by linarith : 0 ≤ -w), max_eq_left hrp, mul_one]
        congr 1; ring
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ_nn w) s), hΦw, ← Real.exp_mul]
      exact le_of_eq (by congr 1; ring)
    -- Piece 2: Ici 1
    have h3 : IntegrableOn (fun w => Φ w ^ s) (Ici 1) volume := by
      have hdom : IntegrableOn (fun w : ℝ => Real.exp (-(s * B) * w)) (Ioi 1) volume :=
        integrableOn_exp_mul_Ioi (by nlinarith : -(s * B) < 0) 1
      refine IntegrableOn.congr_set_ae ?_ Ioi_ae_eq_Ici.symm
      refine hdom.mono' (hΦ_meas.aemeasurable.pow_const s).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw_gt : 1 < w := mem_Ioi.mp hw
      have hw_pos : 0 < w := lt_trans zero_lt_one hw_gt
      have habs : 1 ≤ |w| := by rw [abs_of_pos hw_pos]; exact hw_gt.le
      have hrp : |w| ^ (σ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos habs (by linarith)
      have hΦw : Φ w = Real.exp (-B * w) := by
        dsimp only [Φ]
        rw [max_eq_left hw_pos.le, max_eq_right (by linarith : -w ≤ 0), max_eq_left hrp, mul_one]
        congr 1; ring
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ_nn w) s), hΦw, ← Real.exp_mul]
      exact le_of_eq (by congr 1; ring)
    -- Piece 3: Icc (-1) 1 = Icc (-1) 0 ∪ Icc 0 1
    have h2 : IntegrableOn (fun w => Φ w ^ s) (Icc (-1) 1) volume := by
      have hun : Icc (-1 : ℝ) 1 = Icc (-1) 0 ∪ Icc 0 1 := by
        ext w; simp only [mem_Icc, mem_union]; constructor <;> intro h
        · rcases le_total w 0 with hw | hw
          · exact Or.inl ⟨h.1, hw⟩
          · exact Or.inr ⟨hw, h.2⟩
        · rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
      rw [hun]
      have hpos_half : IntegrableOn (fun w => Φ w ^ s) (Icc 0 1) volume := by
        refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Icc.symm
        have hdom : IntegrableOn (fun w : ℝ => w ^ (s * (σ - 1))) (Ioo 0 1) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
        refine hdom.mono' (hΦ_meas.aemeasurable.pow_const s).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hexp_le : Real.exp (-B * max w 0 - A * max (-w) 0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have h1 : 0 ≤ max w 0 := le_max_right _ _
            have h2 : 0 ≤ max (-w) 0 := le_max_right _ _
            nlinarith)
        have hrp : 1 ≤ |w| ^ (σ - 1) := by
          rw [abs_of_pos hw.1]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw.1 hw.2.le (by linarith)
        have hΦle : Φ w ≤ w ^ (σ - 1) := by
          dsimp only [Φ]
          rw [max_eq_right hrp, abs_of_pos hw.1]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hw.1.le _) hexp_le
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ_nn w) s)]
        calc Φ w ^ s ≤ (w ^ (σ - 1)) ^ s := Real.rpow_le_rpow (hΦ_nn w) hΦle hs0.le
          _ = w ^ (s * (σ - 1)) := by rw [← Real.rpow_mul hw.1.le, mul_comm]
      have hneg_half : IntegrableOn (fun w => Φ w ^ s) (Icc (-1) 0) volume := by
        refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Icc.symm
        have hdom : IntegrableOn (fun w : ℝ => (-w) ^ (s * (σ - 1))) (Ioo (-1) 0) volume := by
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have h0 : IntegrableOn (fun w : ℝ => w ^ (s * (σ - 1))) (Ioo 0 1) volume :=
            (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
          have himg : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by
            ext w; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
          have hc := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2 h0
          rwa [himg] at hc
        refine hdom.mono' (hΦ_meas.aemeasurable.pow_const s).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hexp_le : Real.exp (-B * max w 0 - A * max (-w) 0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have h1 : 0 ≤ max w 0 := le_max_right _ _
            have h2 : 0 ≤ max (-w) 0 := le_max_right _ _
            nlinarith)
        have hnw : 0 < -w := neg_pos.mpr hw.2
        have hnw1 : -w ≤ 1 := by linarith [hw.1]
        have hrp : 1 ≤ |w| ^ (σ - 1) := by
          rw [abs_of_neg hw.2]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hnw hnw1 (by linarith)
        have hΦle : Φ w ≤ (-w) ^ (σ - 1) := by
          dsimp only [Φ]
          rw [max_eq_right hrp, abs_of_neg hw.2]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hnw.le _) hexp_le
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ_nn w) s)]
        calc Φ w ^ s ≤ ((-w) ^ (σ - 1)) ^ s := Real.rpow_le_rpow (hΦ_nn w) hΦle hs0.le
          _ = (-w) ^ (s * (σ - 1)) := by rw [← Real.rpow_mul hnw.le, mul_comm]
      exact hneg_half.union hpos_half
    exact (h1.union h2).union h3
  refine ⟨hΦ_meas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hs0.le]
  have hfin : (∫⁻ w, ‖Φ w‖ₑ ^ s) < ∞ := by
    have heq : (∫⁻ w, ‖Φ w‖ₑ ^ s) = ∫⁻ w, ‖Φ w ^ s‖ₑ := by
      refine lintegral_congr fun w => ?_
      rw [Real.enorm_eq_ofReal (hΦ_nn w), Real.enorm_eq_ofReal (Real.rpow_nonneg (hΦ_nn w) s),
          ENNReal.ofReal_rpow_of_nonneg (hΦ_nn w) hs0.le]
    rw [heq]
    exact hint_pow.2
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Any measurable kernel dominated by `C * cylMajorant` lies in `L^s(ℝ)`. -/
theorem memLp_of_cylMajorant {G : ℝ → ℝ} (hG_meas : AEStronglyMeasurable G volume)
    {A B σ s C : ℝ} (hA : 0 < A) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hs1 : 1 ≤ s) (hsσ : s * (1 - σ) < 1)
    (hdom : ∀ᵐ w ∂volume, ‖G w‖ ≤ C * (Real.exp (-B * max w 0 - A * max (-w) 0) * max 1 (|w| ^ (σ - 1)))) :
    MemLp G (ENNReal.ofReal s) volume :=
  ((memLp_cylMajorant hA hB hσ0 hσ1 hs1 hsσ).const_mul C).mono' hG_meas hdom

/-- **`L^s(ℝ)` integrability of the actual 1D cylindrical kernel `cylG0 (cylJ0_one (1 - α)) A B`**
for all `0 < α < 1`, `A > 0`, `B > 0`, and `1 ≤ s < 1 / (1 - α)`. -/
theorem cylG0_one_memLp {α A B s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hB : 0 < B) (hs1 : 1 ≤ s) (hsα : s * (1 - α) < 1) :
    MemLp (cylG0 (cylJ0_one (1 - α)) A B) (ENNReal.ofReal s) volume := by
  obtain ⟨hpos, C, hC, hle⟩ := cylJ0_one_pos_and_le hα0 hα1
  have hmeas : Measurable (cylG0 (cylJ0_one (1 - α)) A B) := by
    unfold cylG0 cylJ0_one
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    fun_prop
  refine memLp_of_cylMajorant (C := C) hmeas.aestronglyMeasurable hA hB hα0 hα1.le hs1 hsα ?_
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with w hw
  have habs : 0 < |w| := abs_pos.mpr hw
  unfold cylG0
  rw [ite_eq_right hw, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos _ habs).le)]
  calc Real.exp (-B * max w 0 - A * max (-w) 0) * cylJ0_one (1 - α) |w|
      ≤ Real.exp (-B * max w 0 - A * max (-w) 0) * (C * max 1 (|w| ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left (hle _ habs) (Real.exp_pos _).le
    _ = C * (Real.exp (-B * max w 0 - A * max (-w) 0) * max 1 (|w| ^ (α - 1))) := by ring

/-- **`L^s(ℝ)` integrability of the actual higher-dimensional cylindrical kernel
`cylG0 (cylJ0_polar m α) A B`** (`n = m + 2 ≥ 2`) for all `0 < α < n`, `A > 0`, `B > 0`,
and `1 ≤ s` with `s * (1 - min 1 α) < 1`. -/
theorem cylG0_polar_memLp (m : ℕ) {α A B s : ℝ} (hα0 : 0 < α) (hαn : α < (m : ℝ) + 2)
    (hA : 0 < A) (hB : 0 < B) (hs1 : 1 ≤ s) (hsα : s * (1 - min 1 α) < 1) :
    MemLp (cylG0 (cylJ0_polar m α) A B) (ENNReal.ofReal s) volume := by
  have hs0 : 0 < s := by linarith
  -- Pick σ ∈ (max(0, 1 - 1/s), min 1 α)
  have h1s_lt : 1 - 1 / s < min 1 α := by
    have : 1 - min 1 α < 1 / s := (lt_div_iff₀ hs0).mpr (by linarith)
    linarith
  have hlo_lt : max 0 (1 - 1 / s) < min 1 α := max_lt (lt_min zero_lt_one hα0) h1s_lt
  obtain ⟨σ, hσ_lo, hσ_hi⟩ := exists_between hlo_lt
  have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_left _ _) hσ_lo
  have hσ1 : σ ≤ 1 := (lt_of_lt_of_le hσ_hi (min_le_left _ _)).le
  have hsσ : s * (1 - σ) < 1 := by
    have h1 : 1 - 1 / s < σ := lt_of_le_of_lt (le_max_right _ _) hσ_lo
    have h2 : 1 - σ < 1 / s := by linarith
    have h3 : (1 - σ) * s < 1 := (lt_div_iff₀ hs0).mp h2
    rwa [mul_comm] at h3
  obtain ⟨hpos, C, hC, hle⟩ := cylJ0_polar_pos_and_le m hα0 hαn hσ0 hσ_hi
  have hmeas_j0 : Measurable (cylJ0_polar m α) := by
    unfold cylJ0_polar Riesz.meanAngle Riesz.shell Riesz.chord
    refine Measurable.div_const ?_ _
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        Real.sin p.2 ^ m * (1 - 2 * Real.exp (-p.1) * Real.cos p.2 + Real.exp (-p.1) ^ 2) ^
          ((α - ((m : ℝ) + 2)) / 2)) := by fun_prop
    exact (hm2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 Real.pi))).measurable
  have hmeas : Measurable (cylG0 (cylJ0_polar m α) A B) := by
    unfold cylG0
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (by fun_prop : Measurable fun w : ℝ => Real.exp (-B * max w 0 - A * max (-w) 0)).mul
      (hmeas_j0.comp continuous_abs.measurable)
  refine memLp_of_cylMajorant (C := C) hmeas.aestronglyMeasurable hA hB hσ0 hσ1 hs1 hsσ ?_
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with w hw
  have habs : 0 < |w| := abs_pos.mpr hw
  unfold cylG0
  rw [ite_eq_right hw, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos _ habs).le)]
  calc Real.exp (-B * max w 0 - A * max (-w) 0) * cylJ0_polar m α |w|
      ≤ Real.exp (-B * max w 0 - A * max (-w) 0) * (C * max 1 (|w| ^ (σ - 1))) :=
        mul_le_mul_of_nonneg_left (hle _ habs) (Real.exp_pos _).le
    _ = C * (Real.exp (-B * max w 0 - A * max (-w) 0) * max 1 (|w| ^ (σ - 1))) := by ring

/-- **Exponentially tilted `L¹(ℝ)` integrability** of `G₀` (used in Pillar 5 for `(2.5)`):
for any `0 ≤ θ < 1`, `G₀(w) * exp(θ * (B w₊ + A w₋))` is integrable on `ℝ`. -/
theorem cylG0_tilted_integrable {j0 : ℝ → ℝ} (hj_meas : Measurable j0)
    {A B σ C θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hj_pos : ∀ z > 0, 0 ≤ j0 z) (hj_le : ∀ z > 0, j0 z ≤ C * max 1 (z ^ (σ - 1))) :
    Integrable (fun w : ℝ =>
      cylG0 j0 A B w * Real.exp (θ * (B * max w 0 + A * max (-w) 0))) volume := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmem := memLp_of_cylMajorant
    (G := fun w => cylG0 j0 A B w * Real.exp (θ * (B * max w 0 + A * max (-w) 0)))
    (A := (1 - θ) * A) (B := (1 - θ) * B) (σ := σ) (s := 1) (C := C)
    (by
      have hm1 : Measurable (cylG0 j0 A B) := by
        unfold cylG0
        refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
        exact (by fun_prop : Measurable fun w : ℝ => Real.exp (-B * max w 0 - A * max (-w) 0)).mul
          (hj_meas.comp continuous_abs.measurable)
      exact (hm1.mul (by fun_prop)).aestronglyMeasurable)
    (mul_pos h1θ hA) (mul_pos h1θ hB) hσ0 hσ1 le_rfl (by linarith) ?_
  · rw [ENNReal.ofReal_one] at hmem
    exact (memLp_one_iff_integrable).mp hmem
  · filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with w hw
    have habs : 0 < |w| := abs_pos.mpr hw
    unfold cylG0
    rw [ite_eq_right hw, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hj_pos _ habs)) (Real.exp_pos _).le)]
    have hexp : Real.exp (-B * max w 0 - A * max (-w) 0) *
        Real.exp (θ * (B * max w 0 + A * max (-w) 0)) =
        Real.exp (-((1 - θ) * B) * max w 0 - ((1 - θ) * A) * max (-w) 0) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-B * max w 0 - A * max (-w) 0) * j0 |w| *
          Real.exp (θ * (B * max w 0 + A * max (-w) 0))
        = Real.exp (-((1 - θ) * B) * max w 0 - ((1 - θ) * A) * max (-w) 0) * j0 |w| := by
          rw [mul_right_comm, hexp]
      _ ≤ Real.exp (-((1 - θ) * B) * max w 0 - ((1 - θ) * A) * max (-w) 0) *
            (C * max 1 (|w| ^ (σ - 1))) :=
          mul_le_mul_of_nonneg_left (hj_le _ habs) (Real.exp_pos _).le
      _ = _ := by ring

/-- Pointwise 1D Riesz domination `cylG0 (cylJ0_one (1 - α)) A B w ≤ C * |w|^(α - 1)` (`w ≠ 0`),
used for the boundary case `n = 1, β = γ = 0` via `Scout1.Track1Ready` 1D HLS. -/
theorem cylG0_one_le_riesz {α A B : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C > 0, ∀ w : ℝ, w ≠ 0 →
      cylG0 (cylJ0_one (1 - α)) A B w ≤ C * |w| ^ (α - 1) := by
  obtain ⟨hpos, C₀, hC₀, hle⟩ := cylJ0_one_pos_and_le hα0 hα1
  let c := min A B
  have hc : 0 < c := lt_min hA hB
  -- For x ≥ 1, exp(-c x) ≤ (c x)⁻¹ ≤ c⁻¹ * x^(α - 1) (since x^α ≥ 1!)
  refine ⟨C₀ * max 1 c⁻¹, by positivity, fun w hw => ?_⟩
  have habs : 0 < |w| := abs_pos.mpr hw
  have hexp_le : Real.exp (-B * max w 0 - A * max (-w) 0) ≤ Real.exp (-c * |w|) := by
    apply Real.exp_le_exp.mpr
    rcases le_total 0 w with hw0 | hw0
    · rw [max_eq_left hw0, max_eq_right (by linarith), abs_of_nonneg hw0]
      nlinarith [min_le_right A B]
    · rw [max_eq_right hw0, max_eq_left (by linarith), abs_of_nonpos hw0]
      nlinarith [min_le_left A B]
  unfold cylG0
  rw [ite_eq_right hw]
  calc Real.exp (-B * max w 0 - A * max (-w) 0) * cylJ0_one (1 - α) |w|
      ≤ Real.exp (-c * |w|) * (C₀ * max 1 (|w| ^ (α - 1))) :=
        mul_le_mul hexp_le (hle _ habs) (hpos _ habs).le (Real.exp_pos _).le
    _ ≤ (C₀ * max 1 c⁻¹) * |w| ^ (α - 1) := by
        by_cases h1 : |w| ≤ 1
        · have hge : 1 ≤ |w| ^ (α - 1) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos habs h1 (by linarith)
          rw [max_eq_right hge]
          have he1 : Real.exp (-c * |w|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hm1 : 1 ≤ max 1 c⁻¹ := le_max_left _ _
          have hr_nn : 0 ≤ |w| ^ (α - 1) := Real.rpow_nonneg habs.le (α - 1)
          calc Real.exp (-c * |w|) * (C₀ * |w| ^ (α - 1))
              ≤ 1 * (C₀ * |w| ^ (α - 1)) :=
                mul_le_mul_of_nonneg_right he1 (mul_nonneg hC₀.le hr_nn)
            _ = C₀ * 1 * |w| ^ (α - 1) := by ring
            _ ≤ C₀ * max 1 c⁻¹ * |w| ^ (α - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hC₀.le) hr_nn
        · push Not at h1
          have hle1 : |w| ^ (α - 1) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)
          rw [max_eq_left hle1]
          have hexp_inv : Real.exp (-c * |w|) ≤ (c * |w|)⁻¹ := by
            have hlin : c * |w| ≤ Real.exp (c * |w|) := by
              linarith [Real.add_one_le_exp (c * |w|)]
            rw [show -c * |w| = -(c * |w|) by ring, Real.exp_neg]
            exact inv_anti₀ (mul_pos hc habs) hlin
          have hpow : |w|⁻¹ ≤ |w| ^ (α - 1) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
          have hbd : Real.exp (-c * |w|) ≤ c⁻¹ * |w| ^ (α - 1) := by
            refine hexp_inv.trans ?_
            rw [mul_inv]
            exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc.le)
          have hm2 : c⁻¹ ≤ max 1 c⁻¹ := le_max_right _ _
          have hr_nn : 0 ≤ |w| ^ (α - 1) := Real.rpow_nonneg habs.le _
          calc Real.exp (-c * |w|) * (C₀ * 1)
              = Real.exp (-c * |w|) * C₀ := by rw [mul_one]
            _ ≤ (c⁻¹ * |w| ^ (α - 1)) * C₀ := mul_le_mul_of_nonneg_right hbd hC₀.le
            _ = C₀ * c⁻¹ * |w| ^ (α - 1) := by ring
            _ ≤ C₀ * max 1 c⁻¹ * |w| ^ (α - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hC₀.le) hr_nn

/-- If a measurable density `w : α → ℝ≥0∞` is strictly positive a.e. (with respect to `base`),
then `base ≪ base.withDensity w`. -/
theorem ac_withDensity_of_pos {α : Type*} [MeasurableSpace α] {base : Measure α}
    {w : α → ℝ≥0∞} (hw : Measurable w) (hpos : ∀ᵐ x ∂base, 0 < w x) :
    base ≪ base.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_
  rw [withDensity_apply w hSm, lintegral_eq_zero_iff hw] at hS
  have hzero : ∀ᵐ x ∂base.restrict S, False := by
    filter_upwards [hS, ae_restrict_of_ae hpos] with x hx hpx
    exact hpx.ne' (show w x = 0 from hx)
  have hmem : (base.restrict S) univ = 0 := by
    rw [ae_iff] at hzero
    simpa using hzero
  simpa [Measure.restrict_apply_univ] using hmem

/-- **Cylindrical conditional operator compactness & `L² → L^(2+ε)` gain (general Young route):**
covers ALL `n ≥ 2` (for all `β, γ ≥ 0`) AND `n = 1` with `β + γ > 0`!
Given a radial solution `(u, v)` with energy `E > 0`, cylindrical densities
`dμ = E⁻¹ u^(P+1) dt`, `dν = E⁻¹ v^(Q+1) ds`, kernel `K(t, s) = E * G(t - s) / (u(t) v(s))`
satisfying `Hardy.Law μ ν K`, and `G ∈ L^s(ℝ)` where `1 / p + 1 / r + 1 / s = 2`,
the conditional operator `condOp` is **compact**, **represented by `K`**, and has a
**hypercontractive `L²(ν) → L^q(μ)` gain** (`q > 2`). -/
theorem cyl_condOp_compact_of_memLp
    {p r s P Q E : ℝ} (hp1 : 1 < p) (hr1 : 1 < r) (hs1 : 1 < s)
    (hP : P = 1 / (p - 1)) (hQ : Q = 1 / (r - 1))
    (hexp : 1 / p + 1 / r + 1 / s = 2) (hE : 0 < E)
    {G u v : ℝ → ℝ} (hG_meas : Measurable G) (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hG_nn : ∀ w, 0 ≤ G w) (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ t, 0 < v t)
    (hG_lp : MemLp G (ENNReal.ofReal s) volume)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))))
    (hν_prob : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))))
    (hlaw : Hardy.Law
      (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)))
      (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1)))
      (fun t s => E * G (t - s) / (u t * v s))) :
    let μ := volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))
    let ν := volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))
    let K := fun t s => E * G (t - s) / (u t * v s)
    have hm : Measurable (Function.uncurry K) := by
      have : Function.uncurry K = fun z => E * G (z.1 - z.2) / (u z.1 * v z.2) := rfl
      rw [this]
      exact (measurable_const.mul (hG_meas.comp (measurable_fst.sub measurable_snd))).div
        ((hu_meas.comp measurable_fst).mul (hv_meas.comp measurable_snd))
    have hpos : ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 ≤ K t s :=
      ae_of_all _ fun t => ae_of_all _ fun s =>
        div_nonneg (mul_nonneg hE.le (hG_nn _)) (mul_pos (hu_pos t) (hv_pos s)).le
    IsCompactOperator (condOp hlaw hm hpos) ∧
    Riesz.Represents (condOp hlaw hm hpos) K ∧
    ∃ (q : ℝ) (M₀ : ℝ≥0∞), 2 < q ∧ M₀ ≠ ∞ ∧
      ∀ f : Riesz.L2 ν,
        eLpNorm (condOp hlaw hm hpos f) (ENNReal.ofReal q) μ ≤ M₀ * eLpNorm f 2 ν := by
  intro μ ν K hm hpos
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hpP : p * P = P + 1 := by
    rw [hP]
    have : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hrQ : r * Q = Q + 1 := by
    rw [hQ]
    have : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hsub : 1 < 1 / p + 1 / r := by
    have : 1 / s < 1 := (div_lt_one hs0).mpr hs1
    linarith
  let wμ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))
  let wν : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))
  have hwμ_meas : Measurable wμ := by
    unfold wμ; exact (measurable_const.mul (hu_meas.pow_const _)).ennreal_ofReal
  have hwν_meas : Measurable wν := by
    unfold wν; exact (measurable_const.mul (hv_meas.pow_const _)).ennreal_ofReal
  have hwμ_pos : ∀ t, 0 < wμ t := fun t =>
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hE) (Real.rpow_pos_of_pos (hu_pos t) _))
  have hwν_pos : ∀ t, 0 < wν t := fun t =>
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hE) (Real.rpow_pos_of_pos (hv_pos t) _))
  have hac_μ : volume ≪ μ := ac_withDensity_of_pos hwμ_meas (ae_of_all _ hwμ_pos)
  have hac_ν : volume ≪ ν := ac_withDensity_of_pos hwν_meas (ae_of_all _ hwν_pos)
  -- Change of measure for weighted L^p norm
  have hnorm_u : ∀ (h : ℝ → ℝ≥0∞), AEMeasurable h μ →
      AEMeasurable (fun t => ENNReal.ofReal (u t ^ P) * h t) volume ∧
      eLpNorm (fun t => ENNReal.ofReal (u t ^ P) * h t) (ENNReal.ofReal p) volume =
        ENNReal.ofReal E ^ (1 / p) * eLpNorm h (ENNReal.ofReal p) μ := by
    intro h hh
    have hh_vol : AEMeasurable h volume := hh.mono_ac hac_μ
    refine ⟨((hu_meas.pow_const P).ennreal_ofReal.aemeasurable).mul hh_vol, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
    have hmu : ∫⁻ t, h t ^ p ∂μ = ∫⁻ t, wμ t * h t ^ p :=
      lintegral_withDensity_eq_lintegral_mul₀ hwμ_meas.aemeasurable (hh_vol.pow_const p)
    rw [hmu, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    refine Eq.trans ?_ (lintegral_const_mul'' (ENNReal.ofReal E) (hwμ_meas.aemeasurable.mul (hh_vol.pow_const p)))
    refine lintegral_congr fun t => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hu_pos t) P),
        ← Real.rpow_mul (hu_pos t).le, mul_comm P p, hpP]
    dsimp only [wμ]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hE.le, mul_inv_cancel_left₀ hE.ne']
  have hnorm_v : ∀ (k : ℝ → ℝ≥0∞), AEMeasurable k ν →
      AEMeasurable (fun s => ENNReal.ofReal (v s ^ Q) * k s) volume ∧
      eLpNorm (fun s => ENNReal.ofReal (v s ^ Q) * k s) (ENNReal.ofReal r) volume =
        ENNReal.ofReal E ^ (1 / r) * eLpNorm k (ENNReal.ofReal r) ν := by
    intro k hk
    have hk_vol : AEMeasurable k volume := hk.mono_ac hac_ν
    refine ⟨((hv_meas.pow_const Q).ennreal_ofReal.aemeasurable).mul hk_vol, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hr0.le]
    have hnu : ∫⁻ t, k t ^ r ∂ν = ∫⁻ t, wν t * k t ^ r :=
      lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hk_vol.pow_const r)
    rw [hnu, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    refine Eq.trans ?_ (lintegral_const_mul'' (ENNReal.ofReal E) (hwν_meas.aemeasurable.mul (hk_vol.pow_const r)))
    refine lintegral_congr fun t => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hv_pos t) Q),
        ← Real.rpow_mul (hv_pos t).le, mul_comm Q r, hrQ]
    dsimp only [wν]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hE.le, mul_inv_cancel_left₀ hE.ne']
  -- Bilinear bound eq:C-gain via Young's convolution inequality
  let M : ℝ≥0∞ := ENNReal.ofReal E⁻¹ * eLpNorm G (ENNReal.ofReal s) volume *
    ENNReal.ofReal E ^ (1 / p) * ENNReal.ofReal E ^ (1 / r)
  have hM_top : M ≠ ∞ := by
    dsimp only [M]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hG_lp.eLpNorm_lt_top.ne) (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have hbil : ∀ (h : ℝ → ℝ≥0∞) (k : ℝ → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν ∂μ ≤
        M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν := by
    intro h k hh hk
    have hh_vol : AEMeasurable h volume := hh.mono_ac hac_μ
    have hk_vol : AEMeasurable k volume := hk.mono_ac hac_ν
    have hu_n := hnorm_u h hh
    have hv_n := hnorm_v k hk
    have hK_dens : ∀ t s : ℝ, wμ t * (wν s * (‖K t s‖ₑ * h t * k s)) =
        ENNReal.ofReal E⁻¹ * (‖G (t - s)‖ₑ * (ENNReal.ofReal (u t ^ P) * h t) *
          (ENNReal.ofReal (v s ^ Q) * k s)) := fun t s => by
      have hK_nn : 0 ≤ K t s :=
        div_nonneg (mul_nonneg hE.le (hG_nn _)) (mul_pos (hu_pos t) (hv_pos s)).le
      rw [Real.enorm_eq_ofReal hK_nn, Real.enorm_eq_ofReal (hG_nn _)]
      dsimp only [wμ, wν, K]
      have hu1 : u t ^ (P + 1) = u t ^ P * u t := by
        rw [Real.rpow_add (hu_pos t), Real.rpow_one]
      have hv1 : v s ^ (Q + 1) = v s ^ Q * v s := by
        rw [Real.rpow_add (hv_pos s), Real.rpow_one]
      have hprod_eq : (E⁻¹ * u t ^ (P + 1)) * (E⁻¹ * v s ^ (Q + 1)) * (E * G (t - s) / (u t * v s)) =
          E⁻¹ * G (t - s) * u t ^ P * v s ^ Q := by
        rw [hu1, hv1]
        have hu0 : u t ≠ 0 := (hu_pos t).ne'
        have hv0 : v s ≠ 0 := (hv_pos s).ne'
        have hE0 : E ≠ 0 := hE.ne'
        field_simp
      have hnn1 : 0 ≤ E⁻¹ * u t ^ (P + 1) :=
        mul_nonneg (inv_nonneg.mpr hE.le) (Real.rpow_nonneg (hu_pos t).le _)
      have hnn2 : 0 ≤ E⁻¹ * v s ^ (Q + 1) :=
        mul_nonneg (inv_nonneg.mpr hE.le) (Real.rpow_nonneg (hv_pos s).le _)
      calc ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)) *
            (ENNReal.ofReal (E⁻¹ * v s ^ (Q + 1)) *
              (ENNReal.ofReal (E * G (t - s) / (u t * v s)) * h t * k s))
          = (ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)) * ENNReal.ofReal (E⁻¹ * v s ^ (Q + 1)) *
              ENNReal.ofReal (E * G (t - s) / (u t * v s))) * h t * k s := by ring
        _ = ENNReal.ofReal ((E⁻¹ * u t ^ (P + 1)) * (E⁻¹ * v s ^ (Q + 1)) *
              (E * G (t - s) / (u t * v s))) * h t * k s := by
            rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
        _ = ENNReal.ofReal (E⁻¹ * G (t - s) * u t ^ P * v s ^ Q) * h t * k s := by rw [hprod_eq]
        _ = ENNReal.ofReal E⁻¹ * (ENNReal.ofReal (G (t - s)) *
              (ENNReal.ofReal (u t ^ P) * h t) * (ENNReal.ofReal (v s ^ Q) * k s)) := by
            have hnn_g : 0 ≤ E⁻¹ * G (t - s) := mul_nonneg (inv_nonneg.mpr hE.le) (hG_nn _)
            have hnn_u : 0 ≤ u t ^ P := Real.rpow_nonneg (hu_pos t).le P
            rw [ENNReal.ofReal_mul (mul_nonneg hnn_g hnn_u), ENNReal.ofReal_mul hnn_g,
                ENNReal.ofReal_mul (inv_nonneg.mpr hE.le)]
            ring
    have hinner_meas : ∀ x : ℝ, AEMeasurable (fun y => ‖K x y‖ₑ * h x * k y) volume := fun x =>
      (((hm.comp measurable_prodMk_left).enorm.aemeasurable.mul aemeasurable_const).mul hk_vol)
    have houter_meas : AEMeasurable (fun x => ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν) volume := by
      have hm1 : AEMeasurable (Function.uncurry fun x y => wν y * (‖K x y‖ₑ * h x * k y))
          (volume.prod volume) :=
        hwν_meas.aemeasurable.comp_snd.mul ((hm.enorm.aemeasurable.mul hh_vol.comp_fst).mul hk_vol.comp_snd)
      have heq : (fun x => ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν) =
          fun x => ∫⁻ y, wν y * (‖K x y‖ₑ * h x * k y) := by
        funext x
        exact lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hinner_meas x)
      rw [heq]
      exact hm1.lintegral_prod_right'
    have hG_enorm_meas : AEMeasurable (fun w => ‖G w‖ₑ) volume := hG_meas.enorm.aemeasurable
    have hG_sub : AEMeasurable (Function.uncurry fun t s : ℝ =>
        ‖G (t - s)‖ₑ * (ENNReal.ofReal (u t ^ P) * h t) * (ENNReal.ofReal (v s ^ Q) * k s))
        (volume.prod volume) :=
      ((hG_enorm_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).mul hu_n.1.comp_fst).mul
        hv_n.1.comp_snd
    calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν ∂μ
        = ∫⁻ x, wμ x * ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν :=
          lintegral_withDensity_eq_lintegral_mul₀ hwμ_meas.aemeasurable houter_meas
      _ = ∫⁻ x, wμ x * ∫⁻ y, wν y * (‖K x y‖ₑ * h x * k y) := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hinner_meas x)]
          simp only [Pi.mul_apply]
      _ = ∫⁻ x, ∫⁻ y, wμ x * (wν y * (‖K x y‖ₑ * h x * k y)) := by
          refine lintegral_congr fun x => ?_
          exact (lintegral_const_mul'' (wμ x) (hwν_meas.aemeasurable.mul (hinner_meas x))).symm.trans
            (lintegral_congr fun y => by simp only [Pi.mul_apply])
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal E⁻¹ * (‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
            (ENNReal.ofReal (v y ^ Q) * k y)) := by
          refine lintegral_congr fun x => lintegral_congr fun y => hK_dens x y
      _ = ENNReal.ofReal E⁻¹ * ∫⁻ x, ∫⁻ y, ‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
            (ENNReal.ofReal (v y ^ Q) * k y) := by
          have hpull : ∀ x, (∫⁻ y, ENNReal.ofReal E⁻¹ *
              (‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
                (ENNReal.ofReal (v y ^ Q) * k y))) =
              ENNReal.ofReal E⁻¹ * ∫⁻ y, ‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
                (ENNReal.ofReal (v y ^ Q) * k y) := fun x => by
            have hrow_m : AEMeasurable (fun y => ‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
                (ENNReal.ofReal (v y ^ Q) * k y)) volume :=
              (((hG_enorm_meas.comp_quasiMeasurePreserving
                (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
                aemeasurable_const).mul hv_n.1)
            exact lintegral_const_mul'' (ENNReal.ofReal E⁻¹) hrow_m
          simp_rw [hpull]
          have hmeas_out : AEMeasurable (fun x => ∫⁻ y, ‖G (x - y)‖ₑ * (ENNReal.ofReal (u x ^ P) * h x) *
              (ENNReal.ofReal (v y ^ Q) * k y)) volume := hG_sub.lintegral_prod_right'
          exact lintegral_const_mul'' (ENNReal.ofReal E⁻¹) hmeas_out
      _ ≤ ENNReal.ofReal E⁻¹ * (eLpNorm (fun w => ‖G w‖ₑ) (ENNReal.ofReal s) volume *
            eLpNorm (fun x => ENNReal.ofReal (u x ^ P) * h x) (ENNReal.ofReal p) volume *
            eLpNorm (fun y => ENNReal.ofReal (v y ^ Q) * k y) (ENNReal.ofReal r) volume) := by
          gcongr
          exact bilinear_conv_le_young hp1 hr1 hs1 hexp hG_enorm_meas hu_n.1 hv_n.1
      _ = M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν := by
          rw [eLpNorm_enorm G, hu_n.2, hv_n.2]
          dsimp only [M]; ring
  exact condOp_compact_of_bilinear hlaw hm hpos hp1 hr1 hsub hM_top hbil

/-- **Cylindrical conditional operator compactness & `L² → L^(2+ε)` gain for the 1D unweighted
boundary case `n = 1, β = γ = 0` (`0 < α < 1`)**, via `cylG0_one_le_riesz` and `Scout1.Track1Ready`'s
1D HLS inequality `PDEResLib.lintegral_lintegral_mul_rpow_mul_le`. Together with
`cyl_condOp_compact_of_memLp` (and `cylG0_polar_memLp`, `cylG0_one_memLp`), this covers
100% of all dimensions `n ≥ 1` and all admissible exponents `A_{n,α}`! -/
theorem cyl_condOp_compact_one_unweighted
    {α p r A B P Q E : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp1 : 1 < p) (hr1 : 1 < r) (hA : 0 < A) (hB : 0 < B)
    (hP : P = 1 / (p - 1)) (hQ : Q = 1 / (r - 1))
    (hpr : 1 / p + 1 / r + (1 - α) = 2) (hE : 0 < E)
    {u v : ℝ → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ t, 0 < v t)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))))
    (hν_prob : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))))
    (hlaw : Hardy.Law
      (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)))
      (volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1)))
      (fun t s => E * cylG0 (cylJ0_one (1 - α)) A B (t - s) / (u t * v s))) :
    let μ := volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))
    let ν := volume.withDensity fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))
    let G := cylG0 (cylJ0_one (1 - α)) A B
    let K := fun t s => E * G (t - s) / (u t * v s)
    have hG_meas : Measurable G := by
      unfold G cylG0 cylJ0_one
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      fun_prop
    have hm : Measurable (Function.uncurry K) := by
      have : Function.uncurry K = fun z => E * G (z.1 - z.2) / (u z.1 * v z.2) := rfl
      rw [this]
      exact (measurable_const.mul (hG_meas.comp (measurable_fst.sub measurable_snd))).div
        ((hu_meas.comp measurable_fst).mul (hv_meas.comp measurable_snd))
    have hpos : ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 ≤ K t s := by
      obtain ⟨hG_pos, _⟩ := cylJ0_one_pos_and_le hα0 hα1
      refine ae_of_all _ fun t => ae_of_all _ fun s => ?_
      have hGnn : 0 ≤ G (t - s) := by
        unfold G cylG0
        split_ifs with hz
        · exact le_rfl
        · exact mul_nonneg (Real.exp_pos _).le (hG_pos _ (abs_pos.mpr hz)).le
      exact div_nonneg (mul_nonneg hE.le hGnn) (mul_pos (hu_pos t) (hv_pos s)).le
    IsCompactOperator (condOp hlaw hm hpos) ∧
    Riesz.Represents (condOp hlaw hm hpos) K ∧
    ∃ (q : ℝ) (M₀ : ℝ≥0∞), 2 < q ∧ M₀ ≠ ∞ ∧
      ∀ f : Riesz.L2 ν,
        eLpNorm (condOp hlaw hm hpos f) (ENNReal.ofReal q) μ ≤ M₀ * eLpNorm f 2 ν := by
  intro μ ν G K hG_meas hm hpos
  obtain ⟨hG_pos_j, _⟩ := cylJ0_one_pos_and_le hα0 hα1
  obtain ⟨C_G, hCG_pos, hCG_le⟩ := cylG0_one_le_riesz hα0 hα1 hA hB
  have hG_nn : ∀ w, 0 ≤ G w := fun w => by
    unfold G cylG0
    split_ifs with hz
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (hG_pos_j _ (abs_pos.mpr hz)).le
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hpP : p * P = P + 1 := by
    rw [hP]
    have : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hrQ : r * Q = Q + 1 := by
    rw [hQ]
    have : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hsub : 1 < 1 / p + 1 / r := by linarith
  let wμ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E⁻¹ * u t ^ (P + 1))
  let wν : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E⁻¹ * v t ^ (Q + 1))
  have hwμ_meas : Measurable wμ := by
    unfold wμ; exact (measurable_const.mul (hu_meas.pow_const _)).ennreal_ofReal
  have hwν_meas : Measurable wν := by
    unfold wν; exact (measurable_const.mul (hv_meas.pow_const _)).ennreal_ofReal
  have hac_μ : volume ≪ μ := ac_withDensity_of_pos hwμ_meas
    (ae_of_all _ fun t => ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hE) (Real.rpow_pos_of_pos (hu_pos t) _)))
  have hac_ν : volume ≪ ν := ac_withDensity_of_pos hwν_meas
    (ae_of_all _ fun t => ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hE) (Real.rpow_pos_of_pos (hv_pos t) _)))
  have hfin_r : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hpr_hls : r⁻¹ + p⁻¹ + ((Module.finrank ℝ ℝ : ℝ) - α) / (Module.finrank ℝ ℝ : ℝ) = 2 := by
    rw [hfin_r, div_one]; simp only [one_div] at hpr; linarith
  have hconst_lt : PDEResLib.rieszPotentialConst (volume : Measure ℝ) α r < ∞ :=
    PDEResLib.rieszPotentialConst_lt_top (μ := (volume : Measure ℝ)) hα0 hr1
      (by
        have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp1
        have h2 : α < 1 / r := by linarith
        rw [hfin_r]
        exact (lt_div_iff₀ hr0).mp h2)
  let M : ℝ≥0∞ := ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G *
    PDEResLib.rieszPotentialConst (volume : Measure ℝ) α r *
    ENNReal.ofReal E ^ (1 / p) * ENNReal.ofReal E ^ (1 / r)
  have hM_top : M ≠ ∞ := by
    dsimp only [M]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hconst_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have hbil : ∀ (h : ℝ → ℝ≥0∞) (k : ℝ → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν ∂μ ≤
        M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν := by
    intro h k hh hk
    have hh_vol : AEMeasurable h volume := hh.mono_ac hac_μ
    have hk_vol : AEMeasurable k volume := hk.mono_ac hac_ν
    let H : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (u t ^ P) * h t
    let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (v s ^ Q) * k s
    have hH_meas : AEMeasurable H volume := ((hu_meas.pow_const P).ennreal_ofReal.aemeasurable).mul hh_vol
    have hF_meas : AEMeasurable F volume := ((hv_meas.pow_const Q).ennreal_ofReal.aemeasurable).mul hk_vol
    have hH_norm : (∫⁻ t, H t ^ p) ^ (1 / p) =
        ENNReal.ofReal E ^ (1 / p) * eLpNorm h (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
      simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hwμ_meas.aemeasurable (hh_vol.pow_const p),
          ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      refine Eq.trans ?_ (lintegral_const_mul'' (ENNReal.ofReal E) (hwμ_meas.aemeasurable.mul (hh_vol.pow_const p)))
      refine lintegral_congr fun t => ?_
      dsimp only [H, wμ]
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hu_pos t) P),
          ← Real.rpow_mul (hu_pos t).le, mul_comm P p, hpP,
          ← mul_assoc, ← ENNReal.ofReal_mul hE.le, mul_inv_cancel_left₀ hE.ne']
    have hF_norm : (∫⁻ s, F s ^ r) ^ (1 / r) =
        ENNReal.ofReal E ^ (1 / r) * eLpNorm k (ENNReal.ofReal r) ν := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
      simp only [enorm_eq_self, ENNReal.toReal_ofReal hr0.le]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hk_vol.pow_const r),
          ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      refine Eq.trans ?_ (lintegral_const_mul'' (ENNReal.ofReal E) (hwν_meas.aemeasurable.mul (hk_vol.pow_const r)))
      refine lintegral_congr fun s => ?_
      dsimp only [F, wν]
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hv_pos s) Q),
          ← Real.rpow_mul (hv_pos s).le, mul_comm Q r, hrQ,
          ← mul_assoc, ← ENNReal.ofReal_mul hE.le, mul_inv_cancel_left₀ hE.ne']
    have hG_dom : ∀ w : ℝ, ‖G w‖ₑ ≤ ENNReal.ofReal C_G * ‖w‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) := by
      intro w
      rw [hfin_r]
      by_cases hw : w = 0
      · simp [hw, G, cylG0]
      · rw [Real.enorm_eq_ofReal (hG_nn w), ← ofReal_norm, Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hw), ← ENNReal.ofReal_mul hCG_pos.le]
        exact ENNReal.ofReal_le_ofReal (hCG_le w hw)
    have hK_dens : ∀ t s : ℝ, wμ t * (wν s * (‖K t s‖ₑ * h t * k s)) ≤
        (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
          (H t * ‖t - s‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F s) := fun t s => by
      have hK_nn : 0 ≤ K t s :=
        div_nonneg (mul_nonneg hE.le (hG_nn _)) (mul_pos (hu_pos t) (hv_pos s)).le
      have heq : wμ t * (wν s * (‖K t s‖ₑ * h t * k s)) =
          ENNReal.ofReal E⁻¹ * (‖G (t - s)‖ₑ * H t * F s) := by
        rw [Real.enorm_eq_ofReal hK_nn, Real.enorm_eq_ofReal (hG_nn _)]
        dsimp only [wμ, wν, K, H, F]
        have hu1 : u t ^ (P + 1) = u t ^ P * u t := by rw [Real.rpow_add (hu_pos t), Real.rpow_one]
        have hv1 : v s ^ (Q + 1) = v s ^ Q * v s := by rw [Real.rpow_add (hv_pos s), Real.rpow_one]
        have hprod_eq : (E⁻¹ * u t ^ (P + 1)) * (E⁻¹ * v s ^ (Q + 1)) * (E * G (t - s) / (u t * v s)) =
            E⁻¹ * G (t - s) * u t ^ P * v s ^ Q := by
          rw [hu1, hv1]; have := (hu_pos t).ne'; have := (hv_pos s).ne'; have := hE.ne'; field_simp
        have hnn1 : 0 ≤ E⁻¹ * u t ^ (P + 1) :=
          mul_nonneg (inv_nonneg.mpr hE.le) (Real.rpow_nonneg (hu_pos t).le _)
        have hnn2 : 0 ≤ E⁻¹ * v s ^ (Q + 1) :=
          mul_nonneg (inv_nonneg.mpr hE.le) (Real.rpow_nonneg (hv_pos s).le _)
        calc ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)) *
              (ENNReal.ofReal (E⁻¹ * v s ^ (Q + 1)) *
                (ENNReal.ofReal (E * G (t - s) / (u t * v s)) * h t * k s))
            = (ENNReal.ofReal (E⁻¹ * u t ^ (P + 1)) * ENNReal.ofReal (E⁻¹ * v s ^ (Q + 1)) *
                ENNReal.ofReal (E * G (t - s) / (u t * v s))) * h t * k s := by ring
          _ = ENNReal.ofReal ((E⁻¹ * u t ^ (P + 1)) * (E⁻¹ * v s ^ (Q + 1)) *
                (E * G (t - s) / (u t * v s))) * h t * k s := by
              rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
          _ = ENNReal.ofReal (E⁻¹ * G (t - s) * u t ^ P * v s ^ Q) * h t * k s := by rw [hprod_eq]
          _ = ENNReal.ofReal E⁻¹ * (ENNReal.ofReal (G (t - s)) *
                (ENNReal.ofReal (u t ^ P) * h t) * (ENNReal.ofReal (v s ^ Q) * k s)) := by
              have hnn_g : 0 ≤ E⁻¹ * G (t - s) := mul_nonneg (inv_nonneg.mpr hE.le) (hG_nn _)
              have hnn_u : 0 ≤ u t ^ P := Real.rpow_nonneg (hu_pos t).le P
              rw [ENNReal.ofReal_mul (mul_nonneg hnn_g hnn_u), ENNReal.ofReal_mul hnn_g,
                  ENNReal.ofReal_mul (inv_nonneg.mpr hE.le)]; ring
      rw [heq]
      calc ENNReal.ofReal E⁻¹ * (‖G (t - s)‖ₑ * H t * F s)
          ≤ ENNReal.ofReal E⁻¹ * ((ENNReal.ofReal C_G * ‖t - s‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ))) * H t * F s) := by
            gcongr; exact hG_dom (t - s)
        _ = _ := by ring
    have hinner_meas : ∀ x : ℝ, AEMeasurable (fun y => ‖K x y‖ₑ * h x * k y) volume := fun x =>
      (((hm.comp measurable_prodMk_left).enorm.aemeasurable.mul aemeasurable_const).mul hk_vol)
    have houter_meas : AEMeasurable (fun x => ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν) volume := by
      have hm1 : AEMeasurable (Function.uncurry fun x y => wν y * (‖K x y‖ₑ * h x * k y))
          (volume.prod volume) :=
        hwν_meas.aemeasurable.comp_snd.mul ((hm.enorm.aemeasurable.mul hh_vol.comp_fst).mul hk_vol.comp_snd)
      have heq : (fun x => ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν) =
          fun x => ∫⁻ y, wν y * (‖K x y‖ₑ * h x * k y) := by
        funext x; exact lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hinner_meas x)
      rw [heq]; exact hm1.lintegral_prod_right'
    have hhls_prod : AEMeasurable (Function.uncurry fun x y : ℝ =>
        H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y) (volume.prod volume) :=
      (hH_meas.comp_fst.mul ((measurable_fst.sub measurable_snd).enorm.pow_const _).aemeasurable).mul
        hF_meas.comp_snd
    calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * h x * k y ∂ν ∂μ
        = ∫⁻ x, wμ x * ∫⁻ y, wν y * (‖K x y‖ₑ * h x * k y) := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hwμ_meas.aemeasurable houter_meas]
          refine lintegral_congr fun x => ?_
          simp only [Pi.mul_apply]
          rw [lintegral_withDensity_eq_lintegral_mul₀ hwν_meas.aemeasurable (hinner_meas x)]
          simp only [Pi.mul_apply]
      _ = ∫⁻ x, ∫⁻ y, wμ x * (wν y * (‖K x y‖ₑ * h x * k y)) := by
          refine lintegral_congr fun x => ?_
          exact (lintegral_const_mul'' (wμ x) (hwν_meas.aemeasurable.mul (hinner_meas x))).symm.trans
            (lintegral_congr fun y => by simp only [Pi.mul_apply])
      _ ≤ ∫⁻ x, ∫⁻ y, (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
            (H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y) :=
          lintegral_mono fun x => lintegral_mono fun y => hK_dens x y
      _ = (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
            ∫⁻ x, ∫⁻ y, H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y := by
          have hpull : ∀ x, (∫⁻ y, (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
              (H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y)) =
              (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
                ∫⁻ y, H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y := fun x => by
            have hrow_m : AEMeasurable (fun y => H x * ‖x - y‖ₑ ^ (α - (Module.finrank ℝ ℝ : ℝ)) * F y) volume :=
              (aemeasurable_const.mul ((measurable_const.sub measurable_id).enorm.pow_const _).aemeasurable).mul hF_meas
            exact lintegral_const_mul'' _ hrow_m
          simp_rw [hpull]
          exact lintegral_const_mul'' _ hhls_prod.lintegral_prod_right'
      _ ≤ (ENNReal.ofReal E⁻¹ * ENNReal.ofReal C_G) *
            (PDEResLib.rieszPotentialConst (volume : Measure ℝ) α r *
              (∫⁻ y, F y ^ r) ^ (1 / r) * (∫⁻ x, H x ^ p) ^ (1 / p)) := by
          gcongr
          exact PDEResLib.lintegral_lintegral_mul_rpow_mul_le hα0 (by simpa using hα1) hr1 hp1 hpr_hls
            hF_meas hH_meas
      _ = M * eLpNorm h (ENNReal.ofReal p) μ * eLpNorm k (ENNReal.ofReal r) ν := by
          rw [hH_norm, hF_norm]; dsimp only [M]; ring
  exact condOp_compact_of_bilinear hlaw hm hpos hp1 hr1 hsub hM_top hbil

end CylindricalKernel

/-! ## Section 4: Singular-Value Identification, Unitary Invariance, and Weighted Isometries -/

section SingularValueIdentification

/-- Coerce a real linear isometric equivalence to a continuous linear map. -/
def isoCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) : E →L[ℝ] F :=
  U.toLinearIsometry.toContinuousLinearMap

@[simp] theorem isoCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (x : E) :
    isoCLM U x = U x := rfl

theorem norm_isoCLM_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) :
    ‖isoCLM U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

/-- **Unitary invariance of approximation numbers (`ContinuousLinearMap.singularValue`):**
if `U : E₁ ≃ₗᵢ[ℝ] E₂` and `V : F₁ ≃ₗᵢ[ℝ] F₂` are linear isometric equivalences, then
`aₙ(V ∘ T ∘ U⁻¹) = aₙ(T)` for all `n`. -/
theorem singularValue_unitary_conj
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) (V : F₁ ≃ₗᵢ[ℝ] F₂) (T : E₁ →L[ℝ] F₁) (n : ℕ) :
    ((isoCLM V).comp (T.comp (isoCLM U.symm))).singularValue n =
      T.singularValue n := by
  refine le_antisymm
    (ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
      (norm_isoCLM_le_one V) (norm_isoCLM_le_one U.symm) T n) ?_
  have hT : T = (isoCLM V.symm).comp
      (((isoCLM V).comp (T.comp (isoCLM U.symm))).comp (isoCLM U)) := by
    ext x; simp
  conv_lhs => rw [hT]
  exact ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    (norm_isoCLM_le_one V.symm) (norm_isoCLM_le_one U) _ n

/-- Adjoint of a unitarily conjugated bounded operator between Hilbert spaces. -/
theorem adjoint_iso_conj
    {E₁ E₂ H₁ H₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (U : E₁ ≃ₗᵢ[ℝ] H₁) (V : E₂ ≃ₗᵢ[ℝ] H₂) (T : E₂ →L[ℝ] E₁) :
    ((isoCLM U).comp (T.comp (isoCLM V.symm)))† =
      (isoCLM V).comp ((T†).comp (isoCLM U.symm)) := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, isoCLM_apply]
  calc ⟪x, U (T (V.symm y))⟫
      = ⟪U (U.symm x), U (T (V.symm y))⟫ := by rw [U.apply_symm_apply]
    _ = ⟪U.symm x, T (V.symm y)⟫ := U.inner_map_map _ _
    _ = ⟪(T†) (U.symm x), V.symm y⟫ := (ContinuousLinearMap.adjoint_inner_left T _ _).symm
    _ = ⟪V ((T†) (U.symm x)), V (V.symm y)⟫ := (V.inner_map_map _ _).symm
    _ = ⟪V ((T†) (U.symm x)), y⟫ := by rw [V.apply_symm_apply]

/-- Coercive lower bound on the span of a finite orthonormal family whose images under `T`
are pairwise orthogonal with norms at least `c ≥ 0`. -/
theorem coercive_on_span_orthonormal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℝ v)
    (T : E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (horth : ∀ i j : Fin m, i ≠ j → ⟪T (v i), T (v j)⟫ = 0)
    (hnorm : ∀ i : Fin m, c ≤ ‖T (v i)‖) :
    ∀ x ∈ Submodule.span ℝ (Set.range v), c * ‖x‖ ≤ ‖T x‖ := by
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a, rfl⟩ := hx
  have hsq_x : ‖∑ i : Fin m, a i • v i‖ ^ 2 = ∑ i : Fin m, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hv.2 hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq_Tx : ‖T (∑ i : Fin m, a i • v i)‖ ^ 2 = ∑ i : Fin m, a i ^ 2 * ‖T (v i)‖ ^ 2 := by
    rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · intro j _ hji
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
          horth i j hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hle_sq : (c * ‖∑ i : Fin m, a i • v i‖) ^ 2 ≤ ‖T (∑ i : Fin m, a i • v i)‖ ^ 2 := by
    rw [mul_pow, hsq_x, hsq_Tx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hci : c ^ 2 ≤ ‖T (v i)‖ ^ 2 := pow_le_pow_left₀ hc (hnorm i) 2
    nlinarith [sq_nonneg (a i)]
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp hle_sq

/-- Abstract 3-vector min-max lower bound for `singularValue 2`. -/
private theorem le_singularValue_two_of_three {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (u₀ u₁ u₂ : E)
    (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (h01 : ⟪u₀, u₁⟫ = 0) (h02 : ⟪u₀, u₂⟫ = 0) (h12 : ⟪u₁, u₂⟫ = 0)
    (hT01 : ⟪T u₀, T u₁⟫ = 0) (hT02 : ⟪T u₀, T u₂⟫ = 0) (hT12 : ⟪T u₁, T u₂⟫ = 0)
    (hN0 : c ≤ ‖T u₀‖) (hN1 : c ≤ ‖T u₁‖) (hN2 : c ≤ ‖T u₂‖) :
    c ≤ (T.singularValue 2 : ℝ) := by
  let v : Fin 3 → E := ![u₀, u₁, u₂]
  have hv_orth : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [v, h0, h1, h2]
    · fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact h01
      · exact h02
      · rw [real_inner_comm]; exact h01
      · exact h12
      · rw [real_inner_comm]; exact h02
      · rw [real_inner_comm]; exact h12
  have hcoer := coercive_on_span_orthonormal hv_orth T hc
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact hT01
      · exact hT02
      · rw [real_inner_comm]; exact hT01
      · exact hT12
      · rw [real_inner_comm]; exact hT02
      · rw [real_inner_comm]; exact hT12)
    (fun i => by fin_cases i <;> simp [v, hN0, hN1, hN2])
  exact T.le_singularValue_of_linearIndependent hv_orth.linearIndependent hcoer

/-- Helper: `Dop` preserves inner products on centered vectors. -/
theorem dop_inner_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {f g : Riesz.L2 μ} (hg : Riesz.Centered g) :
    ⟪Riesz.Dop μ f, Riesz.Dop μ g⟫ = ⟪f, g⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Riesz.Dop_inverse hg]

/-- Helper: for any `D : RadialData` and centered `f`, `D.C† f` is centered and
`(D.T†) (Dop μ f) = Dop ν ((D.C†) f)`. -/
theorem radialData_adjoint_centered (D : Global.RadialData) {f : Riesz.L2 D.μ}
    (hf : Riesz.Centered f) :
    Riesz.Centered ((D.C†) f) ∧
    (D.T†) (@Riesz.Dop D.μ D.probμ D.atomμ f) =
      @Riesz.Dop D.ν D.probν D.atomν ((D.C†) f) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hcen : Riesz.Centered ((D.C†) f) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
        Riesz.row_unit D.law D.reprC, Riesz.unit_inner]
    exact hf
  refine ⟨hcen, ?_⟩
  change (((Riesz.Dop D.μ ∘L D.C) ∘L (Riesz.Dop D.ν)†)†) (Riesz.Dop D.μ f) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Riesz.Dop_inverse hf]

/-- **Shared Singular-Value Identification Lemma (0th value):**
`((D.C†).singularValue 0 : ℝ) = 1` for every `D : Global.RadialData`. -/
theorem radialData_singularValue_zero (D : Global.RadialData) :
    ((D.C†).singularValue 0 : ℝ) = 1 := by
  rw [ContinuousLinearMap.singularValue_zero, coe_nnnorm, ContinuousLinearMap.adjoint.norm_map,
      D.normalized]

/-- **Shared Singular-Value Identification Lemma (1st value, for Tracks 05 & 08):**
`((D.C†).singularValue 1 : ℝ) = ‖D.T‖` and `((D.C†).singularValue 1 : ℝ) ^ 2 = D.second`. -/
theorem radialData_singularValue_one (D : Global.RadialData) :
    ((D.C†).singularValue 1 : ℝ) = ‖D.T‖ := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  let u₀ : Riesz.L2 D.μ := Riesz.unitFn D.μ
  let v₀ : Riesz.L2 D.ν := Riesz.unitFn D.ν
  let u₁ : Riesz.L2 D.μ := ((Riesz.Dop D.μ)†) D.principal
  have hpos_le : ∀ᵐ x ∂D.μ, ∀ᵐ y ∂D.ν, 0 ≤ D.K x y :=
    D.positive.mono fun _ h => h.mono fun _ h' => h'.le
  have hrow : D.C v₀ = u₀ := Riesz.row_unit D.law D.reprC
  have hcol : (D.C†) u₀ = v₀ := Riesz.col_unit D.law D.measurable hpos_le D.reprC
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have hae : (fun x => u₀ x ^ 2) =ᵐ[D.μ] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.μ)).mono fun x hx => by dsimp only; rw [hx]; norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg u₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have hae : (fun y => v₀ y ^ 2) =ᵐ[D.ν] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.ν)).mono fun y hy => by dsimp only; rw [hy]; norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg v₀]
  have hp_spec := D.principal_exists.choose_spec
  have hu₁_cen : Riesz.Centered u₁ := (Riesz.lift_centered D.principal).1
  have hu₁_norm : ‖u₁‖ = 1 := (Riesz.lift_centered D.principal).2.trans hp_spec.1
  have hu₁_dop : Riesz.Dop D.μ u₁ = D.principal := Riesz.Dop_coisometry D.principal
  have hu₀₁_orth : ⟪u₀, u₁⟫ = 0 := by rw [real_inner_comm, Riesz.unit_inner]; exact hu₁_cen
  have hCu₁_norm : ‖(D.C†) u₁‖ = ‖D.T‖ := by
    rw [← Riesz.transfer_norm D.law D.reprC hu₁_cen, hu₁_dop]
    exact hp_spec.2.2.1
  refine le_antisymm ?_ ?_
  · -- Upper bound: compress onto (ℝ ∙ u₀)ᗮ
    set V₁ : Submodule ℝ (Riesz.L2 D.μ) := Submodule.span ℝ ({u₀} : Set (Riesz.L2 D.μ))
    have hrank : Module.rank ℝ V₁ ≤ 1 := by
      simpa using rank_span_le ({u₀} : Set (Riesz.L2 D.μ))
    have hle := (D.C†).singularValue_le_nnnorm_comp_orthogonal hrank
    refine (NNReal.coe_le_coe.mpr hle).trans ?_
    rw [coe_nnnorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D.T) fun z => ?_
    have hz_cen : Riesz.Centered (z : Riesz.L2 D.μ) := by
      unfold Riesz.Centered
      rw [← Riesz.unit_inner, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp z.property u₀ (Submodule.subset_span (Set.mem_singleton u₀))
    have hz_norm : ‖Riesz.Dop D.μ (z : Riesz.L2 D.μ)‖ = ‖(z : Riesz.L2 D.μ)‖ := by
      have hsq := (Riesz.lift_centered (Riesz.Dop D.μ (z : Riesz.L2 D.μ))).2
      rw [Riesz.Dop_inverse hz_cen] at hsq
      exact hsq.symm
    change ‖(D.C†) (z : Riesz.L2 D.μ)‖ ≤ ‖D.T‖ * ‖z‖
    rw [← Riesz.transfer_norm D.law D.reprC hz_cen]
    calc ‖(D.T†) (Riesz.Dop D.μ (z : Riesz.L2 D.μ))‖
        ≤ ‖D.T†‖ * ‖Riesz.Dop D.μ (z : Riesz.L2 D.μ)‖ := (D.T†).le_opNorm _
      _ = ‖D.T‖ * ‖z‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hz_norm]; rfl
  · -- Lower bound: coercive on span {u₀, u₁}
    let v : Fin 2 → Riesz.L2 D.μ := fun i => match i with | 0 => u₀ | 1 => u₁
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        dsimp only [v] <;>
        simp [hu₀_norm, hu₁_norm, hu₀₁_orth, real_inner_comm]
    have hT_lt1 : ‖D.T‖ ≤ 1 := by
      have h2 : ‖D.T‖ ^ 2 < 1 := D.second_lt
      nlinarith [norm_nonneg D.T]
    have hCu₀₁ : ⟪(D.C†) u₀, (D.C†) u₁⟫ = 0 := by
      rw [hcol, ContinuousLinearMap.adjoint_inner_right, hrow, hu₀₁_orth]
    have hcoer := coercive_on_span_orthonormal hv_orth (D.C†) (norm_nonneg D.T)
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hCu₀₁
        · rw [real_inner_comm]; exact hCu₀₁
        · exact absurd rfl hij)
      (fun i => by
        fin_cases i
        · dsimp only [v]; rw [hcol, hv₀_norm]; exact hT_lt1
        · dsimp only [v]; rw [hCu₁_norm])
    exact (D.C†).le_singularValue_of_linearIndependent hv_orth.linearIndependent hcoer

theorem radialData_singularValue_one_sq (D : Global.RadialData) :
    ((D.C†).singularValue 1 : ℝ) ^ 2 = D.second := by
  rw [radialData_singularValue_one D]; rfl

/-- **Shared Singular-Value Identification Lemma (2nd value, for Tracks 05 & 08):**
`((D.C†).singularValue 2 : ℝ) = D.nextNorm` and `((D.C†).singularValue 2 : ℝ) ^ 2 = D.third`. -/
theorem radialData_singularValue_two (D : Global.RadialData) :
    ((D.C†).singularValue 2 : ℝ) = D.nextNorm := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  let B : Riesz.L2 D.ν →L[ℝ] D.complement := D.complement.orthogonalProjectionOnto ∘L D.T
  change ((D.C†).singularValue 2 : ℝ) = ‖B‖
  let u₀ : Riesz.L2 D.μ := Riesz.unitFn D.μ
  let v₀ : Riesz.L2 D.ν := Riesz.unitFn D.ν
  let u₁ : Riesz.L2 D.μ := ((Riesz.Dop D.μ)†) D.principal
  have hpos_le : ∀ᵐ x ∂D.μ, ∀ᵐ y ∂D.ν, 0 ≤ D.K x y :=
    D.positive.mono fun _ h => h.mono fun _ h' => h'.le
  have hrow : D.C v₀ = u₀ := Riesz.row_unit D.law D.reprC
  have hcol : (D.C†) u₀ = v₀ := Riesz.col_unit D.law D.measurable hpos_le D.reprC
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have hae : (fun x => u₀ x ^ 2) =ᵐ[D.μ] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.μ)).mono fun x hx => by dsimp only; rw [hx]; norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg u₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [Riesz.sq_norm]
      have hae : (fun y => v₀ y ^ 2) =ᵐ[D.ν] fun _ => (1 : ℝ) :=
        (Riesz.unit_ae (μ := D.ν)).mono fun y hy => by dsimp only; rw [hy]; norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg v₀]
  have hp_spec := D.principal_exists.choose_spec
  have hu₁_cen : Riesz.Centered u₁ := (Riesz.lift_centered D.principal).1
  have hu₁_norm : ‖u₁‖ = 1 := (Riesz.lift_centered D.principal).2.trans hp_spec.1
  have hu₁_dop : Riesz.Dop D.μ u₁ = D.principal := Riesz.Dop_coisometry D.principal
  have hu₀₁_orth : ⟪u₀, u₁⟫ = 0 := by rw [real_inner_comm, Riesz.unit_inner]; exact hu₁_cen
  have hCu₁_norm : ‖(D.C†) u₁‖ = ‖D.T‖ := by
    rw [← Riesz.transfer_norm D.law D.reprC hu₁_cen, hu₁_dop]
    exact hp_spec.2.2.1
  refine le_antisymm ?_ ?_
  · -- Upper bound: compress onto (span {u₀, u₁})ᗮ
    let pair : Fin 2 → Riesz.L2 D.μ := fun i => match i with | 0 => u₀ | 1 => u₁
    set V₂ : Submodule ℝ (Riesz.L2 D.μ) := Submodule.span ℝ (Set.range pair)
    have hrank : Module.rank ℝ V₂ ≤ 2 := by
      calc Module.rank ℝ V₂ ≤ Cardinal.mk (Set.range pair) := rank_span_le _
        _ ≤ Cardinal.mk (Fin 2) := Cardinal.mk_range_le
        _ = 2 := by simp
    have hle := (D.C†).singularValue_le_nnnorm_comp_orthogonal hrank
    refine (NNReal.coe_le_coe.mpr hle).trans ?_
    rw [coe_nnnorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun z => ?_
    have hz_u₀ : ⟪(z : Riesz.L2 D.μ), u₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp z.property u₀ (Submodule.subset_span ⟨0, rfl⟩)
    have hz_u₁ : ⟪(z : Riesz.L2 D.μ), u₁⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp z.property u₁ (Submodule.subset_span ⟨1, rfl⟩)
    have hz_cen : Riesz.Centered (z : Riesz.L2 D.μ) := by
      unfold Riesz.Centered; rw [← Riesz.unit_inner]; exact hz_u₀
    have hz_norm : ‖Riesz.Dop D.μ (z : Riesz.L2 D.μ)‖ = ‖(z : Riesz.L2 D.μ)‖ := by
      have hsq := (Riesz.lift_centered (Riesz.Dop D.μ (z : Riesz.L2 D.μ))).2
      rw [Riesz.Dop_inverse hz_cen] at hsq
      exact hsq.symm
    have hw_mem : Riesz.Dop D.μ (z : Riesz.L2 D.μ) ∈ D.complement := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪Riesz.Dop D.μ (z : Riesz.L2 D.μ), D.principal⟫ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact hz_u₁
    let w : D.complement := ⟨Riesz.Dop D.μ (z : Riesz.L2 D.μ), hw_mem⟩
    change ‖(D.C†) (z : Riesz.L2 D.μ)‖ ≤ ‖B‖ * ‖z‖
    rw [← Riesz.transfer_norm D.law D.reprC hz_cen]
    have hBw : (B†) w = (D.T†) (Riesz.Dop D.μ (z : Riesz.L2 D.μ)) := by
      dsimp only [B]
      rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
      rfl
    calc ‖(D.T†) (Riesz.Dop D.μ (z : Riesz.L2 D.μ))‖
        = ‖(B†) w‖ := by rw [hBw]
      _ ≤ ‖B†‖ * ‖w‖ := (B†).le_opNorm w
      _ = ‖B‖ * ‖z‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          change ‖B‖ * ‖Riesz.Dop D.μ (z : Riesz.L2 D.μ)‖ = ‖B‖ * ‖(z : Riesz.L2 D.μ)‖
          rw [hz_norm]
  · -- Lower bound: if ‖B‖ = 0 trivial; if 0 < ‖B‖ lift maximizer w₂ ∈ D.complement
    by_cases hB : 0 < ‖B‖
    · obtain ⟨w₂, hw₂_norm, hw₂_max⟩ := Riesz.compact_max
        (D.compactT.clm_comp D.complement.orthogonalProjectionOnto) hB
      let u₂ : Riesz.L2 D.μ := ((Riesz.Dop D.μ)†) (w₂ : Riesz.L2 D.μ)
      have hu₂_cen : Riesz.Centered u₂ := (Riesz.lift_centered (w₂ : Riesz.L2 D.μ)).1
      have hu₂_norm : ‖u₂‖ = 1 := (Riesz.lift_centered (w₂ : Riesz.L2 D.μ)).2.trans hw₂_norm
      have hu₂_dop : Riesz.Dop D.μ u₂ = (w₂ : Riesz.L2 D.μ) := Riesz.Dop_coisometry _
      have hu₀₂_orth : ⟪u₀, u₂⟫ = 0 := by rw [real_inner_comm, Riesz.unit_inner]; exact hu₂_cen
      have hw₂_orth : ⟪(w₂ : Riesz.L2 D.μ), D.principal⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp w₂.property _ (Submodule.mem_span_singleton_self _)
      have hu₁₂_orth : ⟪u₁, u₂⟫ = 0 := by
        rw [← dop_inner_eq hu₂_cen, hu₁_dop, hu₂_dop, real_inner_comm, hw₂_orth]
      have hBw₂ : (B†) w₂ = (D.T†) (w₂ : Riesz.L2 D.μ) := by
        dsimp only [B]
        rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
        rfl
      have hCu₂_norm : ‖(D.C†) u₂‖ = ‖B‖ := by
        rw [← Riesz.transfer_norm D.law D.reprC hu₂_cen, hu₂_dop]
        change ‖(D.T†) (w₂ : Riesz.L2 D.μ)‖ = ‖B‖
        rw [← hBw₂, hw₂_max]
      have hht : 0 < ‖D.T‖ := Riesz.norm_positive D.reprT D.hardy_positive
      have hgram : D.T ((D.T†) D.principal) = ‖D.T‖ ^ 2 • D.principal :=
        Riesz.gram_top hht hp_spec.1 hp_spec.2.2.1
      have hCu₀₁ : ⟪(D.C†) u₀, (D.C†) u₁⟫ = 0 := by
        rw [hcol, ContinuousLinearMap.adjoint_inner_right, hrow, hu₀₁_orth]
      have hCu₀₂ : ⟪(D.C†) u₀, (D.C†) u₂⟫ = 0 := by
        rw [hcol, ContinuousLinearMap.adjoint_inner_right, hrow, hu₀₂_orth]
      have hCu₁₂_orth : ⟪(D.C†) u₁, (D.C†) u₂⟫ = 0 := by
        have h1 := radialData_adjoint_centered D hu₁_cen
        have h2 := radialData_adjoint_centered D hu₂_cen
        rw [← dop_inner_eq h2.1, ← h1.2, ← h2.2, hu₁_dop, hu₂_dop,
            ContinuousLinearMap.adjoint_inner_right, hgram, real_inner_smul_left,
            real_inner_comm, hw₂_orth, mul_zero]
      have hsq_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun ha hb h => by nlinarith
      have hB_le_T : ‖B‖ ≤ ‖D.T‖ :=
        hsq_le (norm_nonneg B) (norm_nonneg D.T) (le_of_lt D.third_lt)
      have hT_le_1 : ‖D.T‖ ≤ 1 :=
        hsq_le (norm_nonneg D.T) zero_le_one (by rw [one_pow]; exact le_of_lt D.second_lt)
      have hB_le_1 : ‖B‖ ≤ 1 := hB_le_T.trans hT_le_1
      exact le_singularValue_two_of_three (D.C†) (norm_nonneg B) u₀ u₁ u₂
        hu₀_norm hu₁_norm hu₂_norm hu₀₁_orth hu₀₂_orth hu₁₂_orth
        hCu₀₁ hCu₀₂ hCu₁₂_orth
        (by rw [hcol, hv₀_norm]; exact hB_le_1)
        (by rw [hCu₁_norm]; exact hB_le_T)
        (by rw [hCu₂_norm])
    · have hB0 : ‖B‖ = 0 := le_antisymm (not_lt.mp hB) (norm_nonneg B)
      rw [hB0]
      exact NNReal.coe_nonneg _

theorem radialData_singularValue_two_sq (D : Global.RadialData) :
    ((D.C†).singularValue 2 : ℝ) ^ 2 = D.third := by
  rw [radialData_singularValue_two D]; rfl

/-- **Lipschitz spectral perturbation bound for `RadialData.second` and `RadialData.third`**
on ANY fixed Hilbert space realization `H` via unitary equivalences `U_i, V_i`! -/
theorem abs_radialData_nextNorm_sub_le
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D₁ D₂ : Global.RadialData)
    (U₁ : Riesz.L2 D₁.μ ≃ₗᵢ[ℝ] H₁) (V₁ : Riesz.L2 D₁.ν ≃ₗᵢ[ℝ] H₂)
    (U₂ : Riesz.L2 D₂.μ ≃ₗᵢ[ℝ] H₁) (V₂ : Riesz.L2 D₂.ν ≃ₗᵢ[ℝ] H₂) :
    |‖D₁.T‖ - ‖D₂.T‖| ≤
      ‖(isoCLM U₁).comp (D₁.C.comp (isoCLM V₁.symm)) -
       (isoCLM U₂).comp (D₂.C.comp (isoCLM V₂.symm))‖ ∧
    |D₁.nextNorm - D₂.nextNorm| ≤
      ‖(isoCLM U₁).comp (D₁.C.comp (isoCLM V₁.symm)) -
       (isoCLM U₂).comp (D₂.C.comp (isoCLM V₂.symm))‖ := by
  let S₁ : H₂ →L[ℝ] H₁ := (isoCLM U₁).comp (D₁.C.comp (isoCLM V₁.symm))
  let S₂ : H₂ →L[ℝ] H₁ := (isoCLM U₂).comp (D₂.C.comp (isoCLM V₂.symm))
  have h1 : (S₁†).singularValue 1 = (D₁.C†).singularValue 1 := by
    dsimp only [S₁]; rw [adjoint_iso_conj]; exact singularValue_unitary_conj U₁ V₁ (D₁.C†) 1
  have h2 : (S₂†).singularValue 1 = (D₂.C†).singularValue 1 := by
    dsimp only [S₂]; rw [adjoint_iso_conj]; exact singularValue_unitary_conj U₂ V₂ (D₂.C†) 1
  have h3 : (S₁†).singularValue 2 = (D₁.C†).singularValue 2 := by
    dsimp only [S₁]; rw [adjoint_iso_conj]; exact singularValue_unitary_conj U₁ V₁ (D₁.C†) 2
  have h4 : (S₂†).singularValue 2 = (D₂.C†).singularValue 2 := by
    dsimp only [S₂]; rw [adjoint_iso_conj]; exact singularValue_unitary_conj U₂ V₂ (D₂.C†) 2
  have hnorm_adj : ‖S₁† - S₂†‖ = ‖S₁ - S₂‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  constructor
  · rw [← radialData_singularValue_one D₁, ← radialData_singularValue_one D₂, ← h1, ← h2, ← hnorm_adj]
    exact ContinuousLinearMap.abs_singularValue_sub_singularValue_le (S₁†) (S₂†) 1
  · rw [← radialData_singularValue_two D₁, ← radialData_singularValue_two D₂, ← h3, ← h4, ← hnorm_adj]
    exact ContinuousLinearMap.abs_singularValue_sub_singularValue_le (S₁†) (S₂†) 2

/-- **Direct Discharge of `HlsLean.Global.Path.continuity`** from operator-norm continuity
of fixed-space unitary realizations! -/
theorem path_continuity_of_unitary_realization
    {Z H₁ H₂ : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {sol : Global.Segment → Set Z} {pq : Global.Segment → ℝ}
    {radial : Global.Segment → Z → Global.RadialData}
    (hpq : Continuous pq)
    (U : ∀ p : Global.Segment × Z, Riesz.L2 (radial p.1 p.2).μ ≃ₗᵢ[ℝ] H₁)
    (V : ∀ p : Global.Segment × Z, Riesz.L2 (radial p.1 p.2).ν ≃ₗᵢ[ℝ] H₂)
    {s : Global.Segment} {x : Z}
    (hcont : ContinuousWithinAt
      (fun p : Global.Segment × Z =>
        (isoCLM (U p)).comp ((radial p.1 p.2).C.comp (isoCLM (V p).symm)))
      (Secant.familyGraph sol) (s, x)) :
    ContinuousWithinAt (fun p : Global.Segment × Z => pq p.1 * (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s, x) := by
  have hnext : ContinuousWithinAt (fun p : Global.Segment × Z => (radial p.1 p.2).nextNorm)
      (Secant.familyGraph sol) (s, x) := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hev := (Metric.tendsto_nhds.mp hcont.tendsto) ε hε
    filter_upwards [hev] with p hp
    rw [Real.dist_eq]
    have hlip := (abs_radialData_nextNorm_sub_le (radial p.1 p.2) (radial s x)
      (U p) (V p) (U (s, x)) (V (s, x))).2
    exact hlip.trans_lt (by simpa only [dist_eq_norm] using hp)
  have hthird : ContinuousWithinAt (fun p : Global.Segment × Z => (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s, x) := by
    have heq : (fun p : Global.Segment × Z => (radial p.1 p.2).third) =
        fun p => (radial p.1 p.2).nextNorm ^ 2 := by funext p; rfl
    rw [heq]
    exact hnext.pow 2
  exact (hpq.comp continuous_fst).continuousWithinAt.mul hthird

/-- **Direct Discharge of `SecantOperators.c₁, c₂, c₃` (reusable by Track 08!)** from
operator-norm continuity of scaled fixed-space unitary realizations `J h = s h • (U h ∘ C_h ∘ V_h⁻¹)`. -/
theorem secantOperators_continuity_of_unitary
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : ℝ → Global.RadialData) (s : ℝ → ℝ) (hs : ∀ h, 0 < s h)
    (U : ∀ h, Riesz.L2 (D h).μ ≃ₗᵢ[ℝ] H₁) (V : ∀ h, Riesz.L2 (D h).ν ≃ₗᵢ[ℝ] H₂)
    (hJ : Continuous fun h : ℝ =>
      s h • ((isoCLM (U h)).comp ((D h).C.comp (isoCLM (V h).symm)))) :
    Continuous s ∧
    Continuous (fun h => s h * ‖(D h).T‖) ∧
    Continuous (fun h => s h * (D h).nextNorm) := by
  let J : ℝ → H₂ →L[ℝ] H₁ := fun h =>
    s h • ((isoCLM (U h)).comp ((D h).C.comp (isoCLM (V h).symm)))
  have hJ_adj : Continuous fun h : ℝ => (J h)† :=
    ContinuousLinearMap.adjoint.continuous.comp hJ
  have hJ_sv : ∀ (h : ℝ) (n : ℕ), (((J h)†).singularValue n : ℝ) =
      s h * (((D h).C†).singularValue n : ℝ) := by
    intro h n
    have hconj : (J h)† = s h •
        ((isoCLM (V h)).comp (((D h).C†).comp (isoCLM (U h).symm))) := by
      dsimp only [J]
      rw [map_smul, adjoint_iso_conj]
    rw [hconj, ContinuousLinearMap.singularValue_smul, singularValue_unitary_conj]
    simp [Real.norm_of_nonneg (hs h).le]
  have hc : ∀ n : ℕ, Continuous fun h : ℝ => (((J h)†).singularValue n : ℝ) := fun n =>
    NNReal.continuous_coe.comp ((ContinuousLinearMap.continuous_singularValue n).comp hJ_adj)
  refine ⟨?_, ?_, ?_⟩
  · have heq : s = fun h => (((J h)†).singularValue 0 : ℝ) := by
      funext h; rw [hJ_sv h 0, radialData_singularValue_zero, mul_one]
    rw [heq]; exact hc 0
  · have heq : (fun h => s h * ‖(D h).T‖) = fun h => (((J h)†).singularValue 1 : ℝ) := by
      funext h; rw [hJ_sv h 1, radialData_singularValue_one]
    rw [heq]; exact hc 1
  · have heq : (fun h => s h * (D h).nextNorm) = fun h => (((J h)†).singularValue 2 : ℝ) := by
      funext h; rw [hJ_sv h 2, radialData_singularValue_two]
    rw [heq]; exact hc 2

end SingularValueIdentification

section WeightedIsometry

variable {α : Type*} [MeasurableSpace α] {base : Measure α}

private theorem lpWeightFwd_memLp {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : Lp ℝ 2 (base.withDensity fun x => ENNReal.ofReal (w x))) :
    MemLp (fun x => Real.sqrt (w x) * f x) 2 base ∧
    eLpNorm (fun x => Real.sqrt (w x) * f x) 2 base =
      eLpNorm f 2 (base.withDensity fun x => ENNReal.ofReal (w x)) := by
  have hw_e : Measurable fun x => ENNReal.ofReal (w x) := hw_meas.ennreal_ofReal
  have hac_to : base ≪ base.withDensity fun x => ENNReal.ofReal (w x) :=
    ac_withDensity_of_pos hw_e (ae_of_all _ fun x => ENNReal.ofReal_pos.mpr (hw_pos x))
  have hf_m : AEStronglyMeasurable f base := (Lp.aestronglyMeasurable f).mono_ac hac_to
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (w x) * f x) base :=
    hw_meas.sqrt.aestronglyMeasurable.mul hf_m
  have heq : eLpNorm (fun x => Real.sqrt (w x) * f x) 2 base =
      eLpNorm f 2 (base.withDensity fun x => ENNReal.ofReal (w x)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_e.aemeasurable (hf_m.aemeasurable.enorm.pow_const (2 : ℝ))]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, enorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        Real.enorm_eq_ofReal (Real.sqrt_nonneg (w x)),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg (w x)) (by norm_num),
        show Real.sqrt (w x) ^ (2 : ℝ) = w x by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              Real.sq_sqrt (hw_pos x).le]]
  exact ⟨⟨hm, heq ▸ (Lp.memLp f).eLpNorm_lt_top⟩, heq⟩

private theorem lpWeightBwd_memLp {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (g : Lp ℝ 2 base) :
    MemLp (fun x => (Real.sqrt (w x))⁻¹ * g x) 2 (base.withDensity fun x => ENNReal.ofReal (w x)) ∧
    eLpNorm (fun x => (Real.sqrt (w x))⁻¹ * g x) 2 (base.withDensity fun x => ENNReal.ofReal (w x)) =
      eLpNorm g 2 base := by
  have hw_e : Measurable fun x => ENNReal.ofReal (w x) := hw_meas.ennreal_ofReal
  have hac_from : base.withDensity (fun x => ENNReal.ofReal (w x)) ≪ base :=
    withDensity_absolutelyContinuous base _
  have hg_m : AEStronglyMeasurable g base := Lp.aestronglyMeasurable g
  have hm_base : AEStronglyMeasurable (fun x => (Real.sqrt (w x))⁻¹ * g x) base :=
    hw_meas.sqrt.inv.aestronglyMeasurable.mul hg_m
  have hm : AEStronglyMeasurable (fun x => (Real.sqrt (w x))⁻¹ * g x)
      (base.withDensity fun x => ENNReal.ofReal (w x)) := hm_base.mono_ac hac_from
  have heq : eLpNorm (fun x => (Real.sqrt (w x))⁻¹ * g x) 2
      (base.withDensity fun x => ENNReal.ofReal (w x)) = eLpNorm g 2 base := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_e.aemeasurable (hm_base.aemeasurable.enorm.pow_const (2 : ℝ))]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, enorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        Real.enorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg (w x))),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (w x))) (by norm_num),
        ← mul_assoc, ← ENNReal.ofReal_mul (hw_pos x).le]
    have hsq : w x * (Real.sqrt (w x))⁻¹ ^ (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow,
          Real.sq_sqrt (hw_pos x).le, mul_inv_cancel₀ (hw_pos x).ne']
    rw [hsq, ENNReal.ofReal_one, one_mul]
  exact ⟨⟨hm, heq ▸ (Lp.memLp g).eLpNorm_lt_top⟩, heq⟩

/-- Multiplication by `√w` gives a linear isometric equivalence
`Lp ℝ 2 (base.withDensity (ofReal ∘ w)) ≃ₗᵢ[ℝ] Lp ℝ 2 base` for any strictly positive
measurable density `w : α → ℝ`. -/
def lpWeightEquiv {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    Lp ℝ 2 (base.withDensity fun x => ENNReal.ofReal (w x)) ≃ₗᵢ[ℝ] Lp ℝ 2 base := by
  have hac_to : base ≪ base.withDensity fun x => ENNReal.ofReal (w x) :=
    ac_withDensity_of_pos hw_meas.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_pos.mpr (hw_pos x))
  have hac_from : base.withDensity (fun x => ENNReal.ofReal (w x)) ≪ base :=
    withDensity_absolutelyContinuous base _
  refine
    { toFun := fun f => (lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.toLp _
      invFun := fun g => (lpWeightBwd_memLp (base := base) hw_meas hw_pos g).1.toLp _
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        refine (lpWeightFwd_memLp (base := base) hw_meas hw_pos (f₁ + f₂)).1.coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [(lpWeightFwd_memLp (base := base) hw_meas hw_pos f₁).1.coeFn_toLp,
          (lpWeightFwd_memLp (base := base) hw_meas hw_pos f₂).1.coeFn_toLp,
          hac_to (Lp.coeFn_add f₁ f₂)] with x h1 h2 hadd
        rw [Pi.add_apply, h1, h2, hadd, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        refine (lpWeightFwd_memLp (base := base) hw_meas hw_pos (c • f)).1.coeFn_toLp.trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [(lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.coeFn_toLp,
          hac_to (Lp.coeFn_smul c f)] with x h1 hsm
        simp only [Pi.smul_apply, smul_eq_mul, h1, hsm]
        ring
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [(lpWeightBwd_memLp (base := base) hw_meas hw_pos _).1.coeFn_toLp,
          hac_from (lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.coeFn_toLp] with x h1 h2
        rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw_pos x)).ne', one_mul]
      right_inv := fun g => by
        apply Lp.ext
        filter_upwards [(lpWeightFwd_memLp (base := base) hw_meas hw_pos _).1.coeFn_toLp,
          hac_to (lpWeightBwd_memLp (base := base) hw_meas hw_pos g).1.coeFn_toLp] with x h1 h2
        rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw_pos x)).ne', one_mul]
      norm_map' := fun f => by
        change ‖(lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.toLp _‖ = ‖f‖
        rw [Lp.norm_def, Lp.norm_def,
            eLpNorm_congr_ae (lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.coeFn_toLp,
            (lpWeightFwd_memLp (base := base) hw_meas hw_pos f).2] }

/-- Pointwise a.e. formula for `lpWeightEquiv`. -/
theorem lpWeightEquiv_ae {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f : Lp ℝ 2 (base.withDensity fun x => ENNReal.ofReal (w x))) :
    (lpWeightEquiv hw_meas hw_pos f : α → ℝ) =ᵐ[base] fun x => Real.sqrt (w x) * f x :=
  (lpWeightFwd_memLp (base := base) hw_meas hw_pos f).1.coeFn_toLp

/-- Pointwise a.e. formula for `(lpWeightEquiv).symm`. -/
theorem lpWeightEquiv_symm_ae {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (g : Lp ℝ 2 base) :
    ((lpWeightEquiv hw_meas hw_pos).symm g : α → ℝ) =ᵐ[base.withDensity fun x => ENNReal.ofReal (w x)]
      fun x => (Real.sqrt (w x))⁻¹ * g x :=
  (lpWeightBwd_memLp (base := base) hw_meas hw_pos g).1.coeFn_toLp

/-- **Kernel conjugation theorem:** conjugating a represented operator `C : L²(ν) →L L²(μ)`
by `lpWeightEquiv` yields an operator on fixed `L²(base₂) →L L²(base₁)` representing the
weighted kernel `√(w₁ x) * K x y * √(w₂ y)`. -/
theorem representsGen_lpWeightEquiv_conj {β : Type*} [MeasurableSpace β]
    {base₁ : Measure α} {base₂ : Measure β}
    {w₁ : α → ℝ} (hw₁_meas : Measurable w₁) (hw₁_pos : ∀ x, 0 < w₁ x)
    {w₂ : β → ℝ} (hw₂_meas : Measurable w₂) (hw₂_pos : ∀ y, 0 < w₂ y)
    {C : Lp ℝ 2 (base₂.withDensity fun y => ENNReal.ofReal (w₂ y)) →L[ℝ]
         Lp ℝ 2 (base₁.withDensity fun x => ENNReal.ofReal (w₁ x))}
    {K : α → β → ℝ} (hC : RepresentsGen C K) :
    RepresentsGen
      ((isoCLM (lpWeightEquiv (base := base₁) hw₁_meas hw₁_pos)).comp
        (C.comp (isoCLM (lpWeightEquiv (base := base₂) hw₂_meas hw₂_pos).symm)))
      (fun x y => Real.sqrt (w₁ x) * K x y * Real.sqrt (w₂ y)) := by
  let U₁ := lpWeightEquiv (base := base₁) hw₁_meas hw₁_pos
  let U₂ := lpWeightEquiv (base := base₂) hw₂_meas hw₂_pos
  have hac₁ : base₁ ≪ base₁.withDensity (fun x => ENNReal.ofReal (w₁ x)) :=
    ac_withDensity_of_pos hw₁_meas.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_pos.mpr (hw₁_pos x))
  intro g
  have hrep := hac₁ (hC (U₂.symm g))
  have hU₁ := lpWeightEquiv_ae (base := base₁) hw₁_meas hw₁_pos (C (U₂.symm g))
  have hU₂ := lpWeightEquiv_symm_ae (base := base₂) hw₂_meas hw₂_pos g
  filter_upwards [hrep, hU₁] with x ⟨hint, heq⟩ hU₁x
  have hint_eq : Integrable (fun y => K x y * ((Real.sqrt (w₂ y))⁻¹ * g y))
      (base₂.withDensity fun y => ENNReal.ofReal (w₂ y)) :=
    hint.congr (hU₂.mono fun y hy => by dsimp only; rw [hy])
  have hint_base : Integrable (fun y => w₂ y * (K x y * ((Real.sqrt (w₂ y))⁻¹ * g y))) base₂ := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hw₂_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hint_eq
    refine h.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (hw₂_pos y).le, smul_eq_mul]
  have hmul_eq : ∀ y, Real.sqrt (w₁ x) * (w₂ y * (K x y * ((Real.sqrt (w₂ y))⁻¹ * g y))) =
      (Real.sqrt (w₁ x) * K x y * Real.sqrt (w₂ y)) * g y := fun y => by
    have hs : w₂ y * (Real.sqrt (w₂ y))⁻¹ = Real.sqrt (w₂ y) :=
      calc w₂ y * (Real.sqrt (w₂ y))⁻¹
          = (Real.sqrt (w₂ y) * Real.sqrt (w₂ y)) * (Real.sqrt (w₂ y))⁻¹ := by
            rw [Real.mul_self_sqrt (hw₂_pos y).le]
        _ = Real.sqrt (w₂ y) := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw₂_pos y)).ne', mul_one]
    calc Real.sqrt (w₁ x) * (w₂ y * (K x y * ((Real.sqrt (w₂ y))⁻¹ * g y)))
        = Real.sqrt (w₁ x) * K x y * (w₂ y * (Real.sqrt (w₂ y))⁻¹) * g y := by ring
      _ = (Real.sqrt (w₁ x) * K x y * Real.sqrt (w₂ y)) * g y := by rw [hs]
  refine ⟨?_, ?_⟩
  · have h := hint_base.const_mul (Real.sqrt (w₁ x))
    exact h.congr (ae_of_all _ hmul_eq)
  · simp only [ContinuousLinearMap.comp_apply, isoCLM_apply]
    rw [hU₁x, heq]
    have h1 : ∫ y, K x y * (U₂.symm g) y ∂(base₂.withDensity fun y => ENNReal.ofReal (w₂ y)) =
        ∫ y, K x y * ((Real.sqrt (w₂ y))⁻¹ * g y) ∂(base₂.withDensity fun y => ENNReal.ofReal (w₂ y)) :=
      integral_congr_ae (hU₂.mono fun y hy => by dsimp only; rw [hy])
    rw [h1, integral_withDensity_eq_integral_toReal_smul hw₂_meas.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hw₂_pos y).le, smul_eq_mul]
    exact hmul_eq y

/-- Canonical unitary identification `Lp ℝ 2 μ₁ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₂` from `μ₁ = μ₂`. -/
noncomputable def lpMeasureCast {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℝ 2 μ₁ ≃ₗᵢ[ℝ] Lp ℝ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ₁)

/-- Unitary equivalence `Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 base` given `μ = base.withDensity (ofReal ∘ w)`. -/
noncomputable def lpWeightEquivOfEq {base μ : Measure α} {w : α → ℝ}
    (hμ : μ = base.withDensity (fun x => ENNReal.ofReal (w x)))
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 base :=
  (lpMeasureCast hμ).trans (lpWeightEquiv (base := base) hw_meas hw_pos)

/-- Kernel conjugation theorem transporting along measure equalities `hμ`, `hν`. -/
theorem representsGen_lpWeightEquivOfEq_conj {β : Type*} [MeasurableSpace β]
    {base₁ μ : Measure α} {base₂ ν : Measure β} {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hμ : μ = base₁.withDensity fun x => ENNReal.ofReal (w₁ x))
    (hν : ν = base₂.withDensity fun y => ENNReal.ofReal (w₂ y))
    (hw₁_meas : Measurable w₁) (hw₁_pos : ∀ x, 0 < w₁ x)
    (hw₂_meas : Measurable w₂) (hw₂_pos : ∀ y, 0 < w₂ y)
    {C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : α → β → ℝ} (hC : RepresentsGen C K) :
    RepresentsGen
      ((isoCLM (lpWeightEquivOfEq hμ hw₁_meas hw₁_pos)).comp
        (C.comp (isoCLM (lpWeightEquivOfEq hν hw₂_meas hw₂_pos).symm)))
      (fun x y => Real.sqrt (w₁ x) * K x y * Real.sqrt (w₂ y)) := by
  subst hμ; subst hν
  simpa [lpWeightEquivOfEq, lpMeasureCast] using
    representsGen_lpWeightEquiv_conj (base₁ := base₁) (base₂ := base₂)
      hw₁_meas hw₁_pos hw₂_meas hw₂_pos hC

end WeightedIsometry

/-! ## Section 5: Majorant `(2.5)`, Schur Cuts, and Operator-Norm Continuity (`Path.continuity`) -/

section MajorantAndCuts

/-- Divided difference `d_m(z, w) = (z^m - w^m) / (z - w)` (`d_m(z, z) = m z^(m - 1)`). -/
def divDiff (m z w : ℝ) : ℝ :=
  if z = w then m * z ^ (m - 1) else (z ^ m - w ^ m) / (z - w)

theorem divDiff_symm (m z w : ℝ) : divDiff m z w = divDiff m w z := by
  unfold divDiff
  by_cases h : z = w
  · simp [h]
  · have h' : w ≠ z := Ne.symm h
    rw [ite_eq_right h, ite_eq_right h']
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr h
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr h'
    field_simp
    ring

/-- **Sharp divided-difference bounds (`eq:secant-max`):**
for `m > 0`, `z > 0`, `w > 0`, `min(1, m) max(z, w)^(m - 1) ≤ d_m(z, w) ≤ max(1, m) max(z, w)^(m - 1)`. -/
theorem divDiff_bounds {m z w : ℝ} (hm : 0 < m) (hz : 0 < z) (hw : 0 < w) :
    min 1 m * max z w ^ (m - 1) ≤ divDiff m z w ∧
    divDiff m z w ≤ max 1 m * max z w ^ (m - 1) := by
  -- Reduce to w ≤ z by symmetry
  suffices hle : ∀ {a b : ℝ}, 0 < b → b ≤ a →
      min 1 m * a ^ (m - 1) ≤ divDiff m a b ∧ divDiff m a b ≤ max 1 m * a ^ (m - 1) by
    rcases le_total w z with h | h
    · simpa [max_eq_left h] using hle hw h
    · rw [divDiff_symm, max_eq_right h]
      exact hle hz h
  intro a b hb hba
  have ha : 0 < a := lt_of_lt_of_le hb hba
  rcases eq_or_lt_of_le hba with rfl | hlt
  · unfold divDiff
    simp only [↓reduceIte]
    exact ⟨mul_le_mul_of_nonneg_right (min_le_right 1 m) (Real.rpow_nonneg hb.le _),
      mul_le_mul_of_nonneg_right (le_max_right 1 m) (Real.rpow_nonneg hb.le _)⟩
  · unfold divDiff
    rw [ite_eq_right hlt.ne']
    set r : ℝ := b / a
    have hr0 : 0 < r := div_pos hb ha
    have hr1 : r < 1 := (div_lt_one ha).mpr hlt
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hratio : (a ^ m - b ^ m) / (a - b) = a ^ (m - 1) * ((1 - r ^ m) / (1 - r)) := by
      have hb_eq : b = a * r := by dsimp only [r]; field_simp
      have hab : a - b = a * (1 - r) := by rw [hb_eq]; ring
      have hpow : a ^ m - b ^ m = a ^ m * (1 - r ^ m) := by
        rw [hb_eq, Real.mul_rpow ha.le hr0.le]; ring
      have ham : a ^ m / a = a ^ (m - 1) := by
        rw [Real.rpow_sub ha, Real.rpow_one]
      rw [hpow, hab, mul_div_mul_comm, ham]
    rw [hratio]
    -- Apply MVT to t ↦ t ^ m on [r, 1]
    have hcont : ContinuousOn (fun t : ℝ => t ^ m) (Icc r 1) :=
      fun t ht => (Real.continuousAt_rpow_const t m (Or.inl (lt_of_lt_of_le hr0 ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo r 1, HasDerivAt (fun x : ℝ => x ^ m) (m * t ^ (m - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hr0.trans ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ m)
      (fun t => m * t ^ (m - 1)) hr1 hcont hderiv
    have hc0 : 0 < c := hr0.trans hc.1
    have hc1 : c ≤ 1 := hc.2.le
    have hslope_eq : (1 - r ^ m) / (1 - r) = m * c ^ (m - 1) := by
      simpa [Real.one_rpow] using hslope.symm
    have ha_nn : 0 ≤ a ^ (m - 1) := Real.rpow_nonneg ha.le _
    rcases le_total 1 m with hm1 | hm1
    · -- m ≥ 1: min 1 m = 1, max 1 m = m
      rw [min_eq_left hm1, max_eq_right hm1, one_mul]
      constructor
      · have hrm : r ^ m ≤ r := by
          calc r ^ m ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hm1
            _ = r := Real.rpow_one r
        have hge1 : 1 ≤ (1 - r ^ m) / (1 - r) := (one_le_div h1r).mpr (by linarith)
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hge1 ha_nn)
      · rw [hslope_eq]
        have hcm : c ^ (m - 1) ≤ 1 := Real.rpow_le_one hc0.le hc1 (by linarith)
        have hle_m : m * c ^ (m - 1) ≤ m := by nlinarith
        calc a ^ (m - 1) * (m * c ^ (m - 1)) ≤ a ^ (m - 1) * m :=
              mul_le_mul_of_nonneg_left hle_m ha_nn
          _ = m * a ^ (m - 1) := mul_comm _ _
    · -- 0 < m ≤ 1: min 1 m = m, max 1 m = 1
      rw [min_eq_right hm1, max_eq_left hm1, one_mul]
      constructor
      · rw [hslope_eq]
        have hcm : 1 ≤ c ^ (m - 1) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc0 hc1 (by linarith)
        have hge_m : m ≤ m * c ^ (m - 1) := by nlinarith
        calc m * a ^ (m - 1) = a ^ (m - 1) * m := mul_comm _ _
          _ ≤ a ^ (m - 1) * (m * c ^ (m - 1)) := mul_le_mul_of_nonneg_left hge_m ha_nn
      · have hrm : r ≤ r ^ m := by
          calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
            _ ≤ r ^ m := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hm1
        have hle1 : (1 - r ^ m) / (1 - r) ≤ 1 := (div_le_one h1r).mpr (by linarith)
        exact (mul_le_mul_of_nonneg_left hle1 ha_nn).trans (mul_one _).le

/-- **Two-profile and single-profile uniform kernel majorant (`eq:two-prof-maj`, `(2.5)`):**
for `P > 1`, `Q > 0`, `P * Q > 1`, setting `θ = (1 - Q)₊ / 2 < 1/2` and
`κ = (P - 1)/2 - P θ > 0`, any profiles satisfying the radial comparison bounds `(2.2)`
satisfy `√(d_P(u₁, u₂)(t)) * G(t - s) * √(d_Q(v₁, v₂)(s)) ≤ C_maj * U_max(t)^κ * G(t - s) * exp(θ L(t - s))`. -/
theorem two_profile_majorant
    {P Q A B C₀ c₁ C₂ : ℝ} (hP : 1 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    (hC₀ : 0 < C₀) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    {G u₁ u₂ v₁ v₂ : ℝ → ℝ} (hG_nn : ∀ w, 0 ≤ G w)
    (hu₁ : ∀ t, 0 < u₁ t) (hu₂ : ∀ t, 0 < u₂ t) (hv₁ : ∀ t, 0 < v₁ t) (hv₂ : ∀ t, 0 < v₂ t)
    (hV_bdd : ∀ s, max (v₁ s) (v₂ s) ≤ C₀)
    (hVU : ∀ t, c₁ * max (u₁ t) (u₂ t) ^ P ≤ max (v₁ t) (v₂ t))
    (hV_ratio : ∀ t s, max (v₁ t) (v₂ t) / max (v₁ s) (v₂ s) ≤
      C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0)) :
    let θ := max (1 - Q) 0 / 2
    let κ := (P - 1) / 2 - P * θ
    0 ≤ θ ∧ θ < 1 / 2 ∧ 0 < κ ∧
    ∃ C_maj > 0, ∀ t s : ℝ,
      Real.sqrt (divDiff P (u₁ t) (u₂ t)) * G (t - s) * Real.sqrt (divDiff Q (v₁ s) (v₂ s)) ≤
        C_maj * max (u₁ t) (u₂ t) ^ κ *
          (G (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by
  intro θ κ
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ12 : θ < 1 / 2 := by
    dsimp only [θ]
    have : max (1 - Q) 0 < 1 := max_lt (by linarith) zero_lt_one
    linarith
  have hκ0 : 0 < κ := by
    dsimp only [κ, θ]
    rcases le_total 1 Q with hQ1 | hQ1
    · rw [max_eq_right (by linarith : 1 - Q ≤ 0)]; linarith
    · rw [max_eq_left (by linarith : 0 ≤ 1 - Q)]; nlinarith
  refine ⟨hθ0, hθ12, hκ0, ?_⟩
  let cP : ℝ := Real.sqrt (max 1 P)
  let cQ : ℝ := Real.sqrt (max 1 Q)
  have hcP : 0 < cP := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 P))
  have hcQ : 0 < cQ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 Q))
  rcases le_total 1 Q with hQ1 | hQ1
  · -- Case Q ≥ 1: θ = 0, κ = (P - 1) / 2, bound V_max(s)^((Q - 1)/2) by C₀^((Q - 1)/2)
    have hθ_zero : θ = 0 := by dsimp only [θ]; rw [max_eq_right (by linarith)]; norm_num
    have hκ_eq : κ = (P - 1) / 2 := by dsimp only [κ]; rw [hθ_zero]; ring
    refine ⟨cP * cQ * C₀ ^ ((Q - 1) / 2), by positivity, fun t s => ?_⟩
    set U := max (u₁ t) (u₂ t)
    set V := max (v₁ s) (v₂ s)
    have hU0 : 0 < U := lt_of_lt_of_le (hu₁ t) (le_max_left _ _)
    have hV0 : 0 < V := lt_of_lt_of_le (hv₁ s) (le_max_left _ _)
    have hdP := (divDiff_bounds (by linarith : 0 < P) (hu₁ t) (hu₂ t)).2
    have hdQ := (divDiff_bounds hQ (hv₁ s) (hv₂ s)).2
    have hsqP : Real.sqrt (divDiff P (u₁ t) (u₂ t)) ≤ cP * U ^ ((P - 1) / 2) := by
      calc Real.sqrt (divDiff P (u₁ t) (u₂ t))
          ≤ Real.sqrt (max 1 P * U ^ (P - 1)) := Real.sqrt_le_sqrt hdP
        _ = cP * Real.sqrt (U ^ (P - 1)) := Real.sqrt_mul (le_trans zero_le_one (le_max_left 1 P)) _
        _ = cP * U ^ ((P - 1) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 2; ring
    have hsqQ : Real.sqrt (divDiff Q (v₁ s) (v₂ s)) ≤ cQ * C₀ ^ ((Q - 1) / 2) := by
      calc Real.sqrt (divDiff Q (v₁ s) (v₂ s))
          ≤ Real.sqrt (max 1 Q * V ^ (Q - 1)) := Real.sqrt_le_sqrt hdQ
        _ = cQ * Real.sqrt (V ^ (Q - 1)) := Real.sqrt_mul (le_trans zero_le_one (le_max_left 1 Q)) _
        _ = cQ * V ^ ((Q - 1) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; congr 2; ring
        _ ≤ cQ * C₀ ^ ((Q - 1) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV0.le (hV_bdd s) (by linarith)) hcQ.le
    rw [hθ_zero, zero_mul, Real.exp_zero, mul_one, hκ_eq]
    calc Real.sqrt (divDiff P (u₁ t) (u₂ t)) * G (t - s) * Real.sqrt (divDiff Q (v₁ s) (v₂ s))
        ≤ (cP * U ^ ((P - 1) / 2)) * G (t - s) * (cQ * C₀ ^ ((Q - 1) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsqP (hG_nn _)) hsqQ
            (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hcP.le (Real.rpow_nonneg hU0.le _)) (hG_nn _))
      _ = (cP * cQ * C₀ ^ ((Q - 1) / 2)) * U ^ ((P - 1) / 2) * G (t - s) := by ring
  · -- Case Q < 1: θ = (1 - Q)/2 > 0, use V(s)^(-θ) ≤ (C₂ exp L(t-s))^θ V(t)^(-θ) ≤ ... U(t)^(-P θ)
    have hθ_eq : θ = (1 - Q) / 2 := by dsimp only [θ]; rw [max_eq_left (by linarith)]
    refine ⟨cP * cQ * C₂ ^ θ * c₁ ^ (-θ), by positivity, fun t s => ?_⟩
    set Ut := max (u₁ t) (u₂ t)
    set Vt := max (v₁ t) (v₂ t)
    set Vs := max (v₁ s) (v₂ s)
    have hUt0 : 0 < Ut := lt_of_lt_of_le (hu₁ t) (le_max_left _ _)
    have hVt0 : 0 < Vt := lt_of_lt_of_le (hv₁ t) (le_max_left _ _)
    have hVs0 : 0 < Vs := lt_of_lt_of_le (hv₁ s) (le_max_left _ _)
    have hdP := (divDiff_bounds (by linarith : 0 < P) (hu₁ t) (hu₂ t)).2
    have hdQ := (divDiff_bounds hQ (hv₁ s) (hv₂ s)).2
    have hsqP : Real.sqrt (divDiff P (u₁ t) (u₂ t)) ≤ cP * Ut ^ ((P - 1) / 2) := by
      calc Real.sqrt (divDiff P (u₁ t) (u₂ t))
          ≤ Real.sqrt (max 1 P * Ut ^ (P - 1)) := Real.sqrt_le_sqrt hdP
        _ = cP * Real.sqrt (Ut ^ (P - 1)) := Real.sqrt_mul (le_trans zero_le_one (le_max_left 1 P)) _
        _ = cP * Ut ^ ((P - 1) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hUt0.le]; congr 2; ring
    have hV_inv : Vs ^ (-θ) ≤ C₂ ^ θ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) *
        (c₁ ^ (-θ) * Ut ^ (-(P * θ))) := by
      have h1 : Vs ^ (-θ) = (Vt / Vs) ^ θ * Vt ^ (-θ) := by
        rw [Real.div_rpow hVt0.le hVs0.le, div_eq_mul_inv, mul_right_comm,
            ← Real.rpow_add hVt0, add_neg_cancel, Real.rpow_zero, one_mul,
            Real.rpow_neg hVs0.le]
      have h2 : (Vt / Vs) ^ θ ≤ C₂ ^ θ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) := by
        calc (Vt / Vs) ^ θ
            ≤ (C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0)) ^ θ :=
              Real.rpow_le_rpow (div_nonneg hVt0.le hVs0.le) (hV_ratio t s) hθ0
          _ = C₂ ^ θ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) := by
              rw [Real.mul_rpow hC₂.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm _ θ]
      have h3 : Vt ^ (-θ) ≤ c₁ ^ (-θ) * Ut ^ (-(P * θ)) := by
        calc Vt ^ (-θ) ≤ (c₁ * Ut ^ P) ^ (-θ) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (Real.rpow_pos_of_pos hUt0 P)) (hVU t) (by linarith)
          _ = c₁ ^ (-θ) * Ut ^ (-(P * θ)) := by
              rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hUt0.le P), ← Real.rpow_mul hUt0.le]
              congr 2; ring
      rw [h1]
      exact mul_le_mul h2 h3 (Real.rpow_nonneg hVt0.le _) (by positivity)
    have hsqQ : Real.sqrt (divDiff Q (v₁ s) (v₂ s)) ≤
        cQ * C₂ ^ θ * c₁ ^ (-θ) * Ut ^ (-(P * θ)) *
          Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) := by
      calc Real.sqrt (divDiff Q (v₁ s) (v₂ s))
          ≤ Real.sqrt (max 1 Q * Vs ^ (Q - 1)) := Real.sqrt_le_sqrt hdQ
        _ = cQ * Real.sqrt (Vs ^ (Q - 1)) := Real.sqrt_mul (le_trans zero_le_one (le_max_left 1 Q)) _
        _ = cQ * Vs ^ (-θ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hVs0.le, hθ_eq]; congr 2; ring
        _ ≤ cQ * (C₂ ^ θ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) *
              (c₁ ^ (-θ) * Ut ^ (-(P * θ)))) := mul_le_mul_of_nonneg_left hV_inv hcQ.le
        _ = _ := by ring
    have hU_mul : Ut ^ ((P - 1) / 2) * Ut ^ (-(P * θ)) = Ut ^ κ := by
      rw [← Real.rpow_add hUt0, ← sub_eq_add_neg]
    calc Real.sqrt (divDiff P (u₁ t) (u₂ t)) * G (t - s) * Real.sqrt (divDiff Q (v₁ s) (v₂ s))
        ≤ (cP * Ut ^ ((P - 1) / 2)) * G (t - s) *
            (cQ * C₂ ^ θ * c₁ ^ (-θ) * Ut ^ (-(P * θ)) *
              Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsqP (hG_nn _)) hsqQ
            (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hcP.le (Real.rpow_nonneg hUt0.le _)) (hG_nn _))
      _ = (cP * cQ * C₂ ^ θ * c₁ ^ (-θ)) * (Ut ^ ((P - 1) / 2) * Ut ^ (-(P * θ))) *
            (G (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by ring
      _ = (cP * cQ * C₂ ^ θ * c₁ ^ (-θ)) * Ut ^ κ *
            (G (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by rw [hU_mul]

/-- **Single-profile specialization of `two_profile_majorant` (`(2.5)` for `u₁ = u₂ = u`, `v₁ = v₂ = v`):** -/
theorem single_profile_majorant
    {P Q A B C₀ c₁ C₂ : ℝ} (hP : 1 < P) (hQ : 0 < Q) (hPQ : 1 < P * Q)
    (hC₀ : 0 < C₀) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    {G u v : ℝ → ℝ} (hG_nn : ∀ w, 0 ≤ G w) (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t)
    (hv_bdd : ∀ s, v s ≤ C₀) (hvu : ∀ t, c₁ * u t ^ P ≤ v t)
    (hv_ratio : ∀ t s, v t / v s ≤ C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0)) :
    let θ := max (1 - Q) 0 / 2
    let κ := (P - 1) / 2 - P * θ
    0 ≤ θ ∧ θ < 1 / 2 ∧ 0 < κ ∧
    ∃ C_maj > 0, ∀ t s : ℝ,
      Real.sqrt (P * u t ^ (P - 1)) * G (t - s) * Real.sqrt (Q * v s ^ (Q - 1)) ≤
        C_maj * u t ^ κ *
          (G (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by
  have h := two_profile_majorant hP hQ hPQ hC₀ hc₁ hC₂ hG_nn hu hu hv hv
    (fun s => by simpa using hv_bdd s)
    (fun t => by simpa using hvu t)
    (fun t s => by simpa using hv_ratio t s)
  simpa [divDiff] using h

/-- Bounded separated region `{(t, s) : |t| ≤ M ∧ h ≤ |t - s| ≤ H}` on `ℝ × ℝ`. -/
def sepRegion (h H M : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| ≤ M ∧ h ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ H}

theorem measurableSet_sepRegion (h H M : ℝ) : MeasurableSet (sepRegion h H M) := by
  unfold sepRegion
  have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ M} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const
  have h2 : MeasurableSet {p : ℝ × ℝ | h ≤ |p.1 - p.2|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have h3 : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ H} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const
  exact h1.inter (h2.inter h3)

theorem volume_sepRegion_le {h H M : ℝ} (hM : 0 ≤ M) :
    (volume.prod volume) (sepRegion h H M) ≤ ENNReal.ofReal (4 * M * (M + H)) := by
  have hsub : sepRegion h H M ⊆ Icc (-M) M ×ˢ Icc (-(M + H)) (M + H) := by
    rintro ⟨t, s⟩ ⟨ht, _, hts⟩
    refine ⟨abs_le.mp ht, abs_le.mp ?_⟩
    calc |s| = |t - (t - s)| := by ring_nf
      _ ≤ |t| + |t - s| := abs_sub t (t - s)
      _ ≤ M + H := add_le_add ht hts
  calc (volume.prod volume) (sepRegion h H M)
      ≤ (volume.prod volume) (Icc (-M) M ×ˢ Icc (-(M + H)) (M + H)) := measure_mono hsub
    _ = volume (Icc (-M) M) * volume (Icc (-(M + H)) (M + H)) := Measure.prod_prod _ _
    _ = ENNReal.ofReal (M - -M) * ENNReal.ofReal ((M + H) - -(M + H)) := by
        rw [Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal (4 * M * (M + H)) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-- Schur residual norm bound outside `sepRegion h H M` for any kernel dominated by `U t * Φ (t - s)`. -/
theorem schur_residual_bound {L : ℝ → ℝ → ℝ}
    {U Φ : ℝ → ℝ} (hΦ_nn : ∀ w, 0 ≤ Φ w) (hΦ_int : Integrable Φ volume)
    {C_U δ η h H M : ℝ} (hCU : 0 ≤ C_U) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hdom : ∀ t s, |L t s| ≤ U t * Φ (t - s))
    (hU_le : ∀ t, U t ≤ C_U)
    (hU_tail : ∀ t, M < |t| → U t ≤ δ)
    (hΦ_cut : ∫ w in {w : ℝ | |w| < h ∨ H < |w|}, Φ w ≤ η) :
    let L_out : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M)ᶜ.indicator (Function.uncurry L) (t, s)
    let B_bound : ℝ := C_U * η + δ * ∫ w, Φ w
    0 ≤ B_bound ∧
    (∀ t, ∫⁻ s, ‖L_out t s‖ₑ ≤ ENNReal.ofReal B_bound) ∧
    (∀ s, ∫⁻ t, ‖L_out t s‖ₑ ≤ ENNReal.ofReal B_bound) := by
  intro L_out B_bound
  set A_lag : Set ℝ := {w : ℝ | |w| < h ∨ H < |w|}
  have hA_meas : MeasurableSet A_lag :=
    (measurableSet_lt continuous_abs.measurable measurable_const).union
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hΦ_int_nn : 0 ≤ ∫ w, Φ w := integral_nonneg hΦ_nn
  have hB_nn : 0 ≤ B_bound := add_nonneg (mul_nonneg hCU hη) (mul_nonneg hδ hΦ_int_nn)
  -- Pointwise majorant for |L_out t s|: split into lag cut A_lag and row tail |t| > M
  have hpw : ∀ t s : ℝ, ‖L_out t s‖ₑ ≤
      ENNReal.ofReal (C_U * A_lag.indicator Φ (t - s) + δ * Φ (t - s)) := fun t s => by
    have hnn_rhs : 0 ≤ C_U * A_lag.indicator Φ (t - s) + δ * Φ (t - s) :=
      add_nonneg (mul_nonneg hCU (Set.indicator_nonneg (fun w _ => hΦ_nn w) _))
        (mul_nonneg hδ (hΦ_nn _))
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [L_out]
    by_cases hmem : (t, s) ∈ sepRegion h H M
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), abs_zero]; exact hnn_rhs
    · rw [Set.indicator_of_mem (Set.mem_compl hmem)]
      change |L t s| ≤ _
      -- Outside sepRegion h H M: either |t| > M or (t - s) ∈ A_lag
      by_cases htM : M < |t|
      · have h1 : |L t s| ≤ δ * Φ (t - s) :=
          (hdom t s).trans (mul_le_mul_of_nonneg_right (hU_tail t htM) (hΦ_nn _))
        have h2 : 0 ≤ C_U * A_lag.indicator Φ (t - s) :=
          mul_nonneg hCU (Set.indicator_nonneg (fun w _ => hΦ_nn w) _)
        linarith
      · push Not at htM
        have hlag : t - s ∈ A_lag := by
          by_contra hnot
          apply hmem
          simp only [A_lag, Set.mem_ofPred_eq, not_or, not_lt] at hnot
          exact ⟨htM, hnot.1, hnot.2⟩
        have h1 : |L t s| ≤ C_U * Φ (t - s) :=
          (hdom t s).trans (mul_le_mul_of_nonneg_right (hU_le t) (hΦ_nn _))
        have h2 : 0 ≤ δ * Φ (t - s) := mul_nonneg hδ (hΦ_nn _)
        rw [Set.indicator_of_mem hlag]
        linarith
  have hsum_int : Integrable (fun w : ℝ => C_U * A_lag.indicator Φ w + δ * Φ w) volume :=
    ((hΦ_int.indicator hA_meas).const_mul C_U).add (hΦ_int.const_mul δ)
  have hsum_nn : ∀ w, 0 ≤ C_U * A_lag.indicator Φ w + δ * Φ w := fun w =>
    add_nonneg (mul_nonneg hCU (Set.indicator_nonneg (fun _ _ => hΦ_nn _) _))
      (mul_nonneg hδ (hΦ_nn _))
  have hsum_val : ∫ w, (C_U * A_lag.indicator Φ w + δ * Φ w) ≤ B_bound := by
    rw [integral_add ((hΦ_int.indicator hA_meas).const_mul C_U) (hΦ_int.const_mul δ),
        integral_const_mul, integral_const_mul, integral_indicator hA_meas]
    dsimp only [B_bound]
    gcongr
  have hlin_val : ∫⁻ w, ENNReal.ofReal (C_U * A_lag.indicator Φ w + δ * Φ w) ≤
      ENNReal.ofReal B_bound := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ hsum_nn)]
    exact ENNReal.ofReal_le_ofReal hsum_val
  refine ⟨hB_nn, fun t => ?_, fun s => ?_⟩
  · calc ∫⁻ s, ‖L_out t s‖ₑ
        ≤ ∫⁻ s, ENNReal.ofReal (C_U * A_lag.indicator Φ (t - s) + δ * Φ (t - s)) :=
          lintegral_mono (hpw t)
      _ = ∫⁻ w, ENNReal.ofReal (C_U * A_lag.indicator Φ w + δ * Φ w) :=
          lintegral_sub_left_eq_self (fun w => ENNReal.ofReal (C_U * A_lag.indicator Φ w + δ * Φ w)) t
      _ ≤ ENNReal.ofReal B_bound := hlin_val
  · calc ∫⁻ t, ‖L_out t s‖ₑ
        ≤ ∫⁻ t, ENNReal.ofReal (C_U * A_lag.indicator Φ (t - s) + δ * Φ (t - s)) :=
          lintegral_mono (fun t => hpw t s)
      _ = ∫⁻ w, ENNReal.ofReal (C_U * A_lag.indicator Φ w + δ * Φ w) :=
          lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (C_U * A_lag.indicator Φ w + δ * Φ w)) s
      _ ≤ ENNReal.ofReal B_bound := hlin_val

/-- Dominated-convergence lag-tail smallness: for any `Φ ∈ L¹(ℝ)` and `ε > 0`,
there exist `0 < h < H` such that `∫_{|w| < h ∨ |w| > H} Φ(w) dw ≤ ε`. -/
theorem exists_lag_cut {Φ : ℝ → ℝ} (hΦ_int : Integrable Φ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h H : ℝ, 0 < h ∧ h < H ∧ ∫ w in {w : ℝ | |w| < h ∨ H < |w|}, Φ w ≤ ε := by
  let S : ℕ → Set ℝ := fun n => {w : ℝ | |w| < (1 : ℝ) / (n + 1 : ℕ) ∨ (n + 1 : ℕ) < |w|}
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    (measurableSet_lt continuous_abs.measurable measurable_const).union
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hlim : Tendsto (fun n => ∫ w, (S n).indicator Φ w) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _w : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖Φ w‖)
      (fun n => hΦ_int.aestronglyMeasurable.indicator (hSm n)) hΦ_int.norm ?_ ?_
    · intro n
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ S n <;> simp [Set.indicator, hw]
    · filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with w hw
      have habs : 0 < |w| := abs_pos.mpr hw
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt habs
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge |w|
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn => ?_
      have h1 : (1 : ℝ) / (n + 1 : ℕ) < |w| := by
        calc (1 : ℝ) / (n + 1 : ℕ) ≤ (1 : ℝ) / (N₁ + 1 : ℕ) := by
              gcongr; exact le_trans (le_max_left _ _) hn
          _ < |w| := by push_cast; exact hN₁
      have h2 : |w| ≤ (n + 1 : ℕ) := by
        calc |w| ≤ (N₂ : ℝ) := hN₂
          _ ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
          _ ≤ (n + 1 : ℕ) := by push_cast; linarith
      have hnot : w ∉ S n := by simp only [S, Set.mem_ofPred_eq, not_or, not_lt]; exact ⟨h1.le, h2⟩
      simp [Set.indicator, hnot]
  obtain ⟨N, hN⟩ := (tendsto_order.mp hlim).2 ε hε |>.exists_forall_of_atTop
  -- Pick n = max N 1 so 1 / (n + 1) < n + 1
  let n := max N 1
  have hn_ge : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  refine ⟨1 / (n + 1 : ℕ), (n + 1 : ℕ), by positivity, ?_, ?_⟩
  · have hge2 : (2 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hn1
    have hlt1 : (1 : ℝ) / (n + 1 : ℕ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · rw [← integral_indicator (hSm n)]
    exact (hN n hn_ge).le

/-- **General Schur-Cut + Compact-Square Hilbert–Schmidt Operator-Norm Convergence Theorem:**
if a family of kernel operators `T i` (representing `L i`) and limit `T₀` (representing `L₀`) on
fixed `Lp ℝ 2 volume` share a uniform majorant `|L i t s| ≤ U i t * Φ (t - s)` with `Φ ∈ L¹(ℝ)`,
uniform vanishing of `U i` at infinity, and uniform convergence `L i → L₀` on every bounded
separated region `sepRegion h H M`, then **`T i → T₀` in operator norm**! -/
theorem opNorm_tendsto_of_majorant_cuts
    {ι : Type*} {l : Filter ι}
    {T : ι → Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {T₀ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {L : ι → ℝ → ℝ → ℝ} {L₀ : ℝ → ℝ → ℝ}
    (hrep : ∀ i, RepresentsGen (T i) (L i)) (hrep₀ : RepresentsGen T₀ L₀)
    (hLm : ∀ i, Measurable (Function.uncurry (L i))) (hL₀m : Measurable (Function.uncurry L₀))
    {U : ι → ℝ → ℝ} {U₀ Φ : ℝ → ℝ}
    (hΦ_nn : ∀ w, 0 ≤ Φ w) (hΦ_int : Integrable Φ volume)
    {C_U : ℝ} (hCU : 0 < C_U)
    (hdom₀ : ∀ t s, |L₀ t s| ≤ U₀ t * Φ (t - s))
    (hU₀_le : ∀ t, U₀ t ≤ C_U)
    (hdom : ∀ᶠ i in l, (∀ t s, |L i t s| ≤ U i t * Φ (t - s)) ∧ (∀ t, U i t ≤ C_U))
    (hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U₀ t ≤ δ) ∧ (∀ᶠ i in l, ∀ t, M < |t| → U i t ≤ δ))
    (hunif : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ i in l, ∀ p ∈ sepRegion h H M, |L i p.1 p.2 - L₀ p.1 p.2| ≤ η) :
    Tendsto T l (𝓝 T₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hΦ_int_nn : 0 ≤ ∫ w, Φ w := integral_nonneg hΦ_nn
  -- Choose h, H so C_U * η_lag ≤ ε / 8
  obtain ⟨h, H, hh0, hhH, hΦ_cut⟩ := exists_lag_cut hΦ_int (ε := ε / (8 * C_U)) (by positivity)
  have hH0 : 0 < H := hh0.trans hhH
  -- Choose M > 0 so δ * ∫ Φ ≤ ε / 8
  let δ : ℝ := ε / (8 * ((∫ w, Φ w) + 1))
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨M, hM0, hU₀_tail, hU_tail⟩ := hvanish δ hδ0
  -- Choose η_sq > 0 so η_sq * √(4 M (M + H)) ≤ ε / 4
  let area : ℝ := 4 * M * (M + H)
  have harea0 : 0 ≤ area := by dsimp only [area]; positivity
  let η_sq : ℝ := ε / (4 * (Real.sqrt area + 1))
  have hη_sq0 : 0 < η_sq := by dsimp only [η_sq]; positivity
  have hS_meas : MeasurableSet (sepRegion h H M) := measurableSet_sepRegion h H M
  -- Eventual norm bound: ‖T i - T₀‖ < ε
  filter_upwards [hdom, hU_tail, hunif h H M hh0 hhH hM0 η_sq hη_sq0] with i ⟨hdom_i, hUi_le⟩ hUi_tail hsq_i
  -- Split K_diff = L i - L₀ = K_in + (L_i_out - L_0_out) on sepRegion h H M
  let K_diff : ℝ → ℝ → ℝ := fun t s => L i t s - L₀ t s
  let K_in : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M).indicator (Function.uncurry K_diff) (t, s)
  let L_i_out : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M)ᶜ.indicator (Function.uncurry (L i)) (t, s)
  let L_0_out : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M)ᶜ.indicator (Function.uncurry L₀) (t, s)
  have hK_diff_m : Measurable (Function.uncurry K_diff) := (hLm i).sub hL₀m
  have hK_in_eq : Function.uncurry K_in = (sepRegion h H M).indicator (Function.uncurry K_diff) := rfl
  have hK_in_m : Measurable (Function.uncurry K_in) := hK_diff_m.indicator hS_meas
  have hLi_out_m : Measurable (Function.uncurry L_i_out) := (hLm i).indicator hS_meas.compl
  have hL0_out_m : Measurable (Function.uncurry L_0_out) := hL₀m.indicator hS_meas.compl
  -- Piece 1: Hilbert–Schmidt bound on K_in
  have hK_in_lint : ∫⁻ p, ‖Function.uncurry K_in p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
      ENNReal.ofReal (η_sq ^ 2) * ENNReal.ofReal area := by
    calc ∫⁻ p, ‖Function.uncurry K_in p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)
        ≤ ∫⁻ p, (sepRegion h H M).indicator (fun _ => ENNReal.ofReal (η_sq ^ 2)) p ∂(volume.prod volume) := by
          refine lintegral_mono fun p => ?_
          rw [hK_in_eq]
          by_cases hp : p ∈ sepRegion h H M
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
            change ‖L i p.1 p.2 - L₀ p.1 p.2‖ₑ ^ (2 : ℝ) ≤ _
            rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hsq_i p hp) 2)
          · simp [Set.indicator_of_notMem hp]
      _ = ENNReal.ofReal (η_sq ^ 2) * (volume.prod volume) (sepRegion h H M) := by
          rw [lintegral_indicator hS_meas, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (η_sq ^ 2) * ENNReal.ofReal area := by
          gcongr; exact volume_sepRegion_le hM0.le
  have hK_in_lp : MemLp (Function.uncurry K_in) 2 (volume.prod volume) := by
    refine ⟨hK_in_m.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hK_in_lint)
  let T_in := Scout3HS.L2KernelOp hK_in_lp
  have hT_in_norm : ‖T_in‖ ≤ ε / 4 := by
    have hhs := Scout3HS.norm_L2KernelOp_le hK_in_lp
    have hnorm_lp : ‖hK_in_lp.toLp (Function.uncurry K_in)‖ ≤ η_sq * Real.sqrt area := by
      rw [Lp.norm_def, eLpNorm_congr_ae hK_in_lp.coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      simp only [ENNReal.toReal_ofNat]
      have hle : ∫⁻ p, ‖Function.uncurry K_in p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
          ENNReal.ofReal (η_sq ^ 2 * area) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _)]; exact hK_in_lint
      have hpow_le := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have htr := ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne hpow_le
      refine htr.trans_eq ?_
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) harea0),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη_sq0.le]
    have hη_bd : η_sq * Real.sqrt area ≤ ε / 4 := by
      dsimp only [η_sq]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg area]
    exact (hhs.trans hnorm_lp).trans hη_bd
  -- Piece 2 & 3: Schur residual bounds on L_i_out and L_0_out
  let B_res : ℝ := C_U * (ε / (8 * C_U)) + δ * ∫ w, Φ w
  have hB_res_le : B_res ≤ ε / 4 := by
    dsimp only [B_res, δ]
    have h1 : C_U * (ε / (8 * C_U)) = ε / 8 := by field_simp
    have h2 : ε / (8 * ((∫ w, Φ w) + 1)) * ∫ w, Φ w ≤ ε / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hres_i := schur_residual_bound hΦ_nn hΦ_int hCU.le hδ0.le (by positivity)
    hdom_i hUi_le hUi_tail hΦ_cut
  have hres_0 := schur_residual_bound hΦ_nn hΦ_int hCU.le hδ0.le (by positivity)
    hdom₀ hU₀_le hU₀_tail hΦ_cut
  let T_i_out := schurOp hLi_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (ae_of_all _ hres_i.2.1) (ae_of_all _ hres_i.2.2)
  let T_0_out := schurOp hL0_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (ae_of_all _ hres_0.2.1) (ae_of_all _ hres_0.2.2)
  have hTi_norm : ‖T_i_out‖ ≤ ε / 4 := by
    have h1 := norm_schurOp_le hLi_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ae_of_all _ hres_i.2.1) (ae_of_all _ hres_i.2.2)
    rw [ENNReal.toReal_ofReal hres_i.1, Real.sqrt_mul_self hres_i.1] at h1
    exact h1.trans hB_res_le
  have hT0_norm : ‖T_0_out‖ ≤ ε / 4 := by
    have h1 := norm_schurOp_le hL0_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ae_of_all _ hres_0.2.1) (ae_of_all _ hres_0.2.2)
    rw [ENNReal.toReal_ofReal hres_0.1, Real.sqrt_mul_self hres_0.1] at h1
    exact h1.trans hB_res_le
  -- Identify T i - T₀ = T_in + (T_i_out - T_0_out) via RepresentsGen uniqueness!
  have hdecomp : T i - T₀ = T_in + (T_i_out - T_0_out) := by
    have hrepL : RepresentsGen (T i - T₀) K_diff := representsGen_sub (hrep i) hrep₀
    have hrepR : RepresentsGen (T_in + (T_i_out - T_0_out)) K_diff := by
      have h1 := (Scout3HS.compact_represents hK_in_lp).2
      have h2 := representsGen_sub
        (schurOp_representsGen hLi_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top (ae_of_all _ hres_i.2.1) (ae_of_all _ hres_i.2.2))
        (schurOp_representsGen hL0_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top (ae_of_all _ hres_0.2.1) (ae_of_all _ hres_0.2.2))
      refine representsGen_congr_ae (representsGen_add h1 h2)
        (ae_of_all _ fun t => ae_of_all _ fun s => ?_)
      change K_in t s + (L_i_out t s - L_0_out t s) = K_diff t s
      dsimp only [K_in, L_i_out, L_0_out]
      by_cases hp : (t, s) ∈ sepRegion h H M
      · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp),
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
        change K_diff t s + (0 - 0) = K_diff t s; ring
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp),
            Set.indicator_of_mem (Set.mem_compl hp)]
        change 0 + (L i t s - L₀ t s) = L i t s - L₀ t s; ring
    exact representsGen_eq hrepL hrepR
  rw [dist_eq_norm, hdecomp]
  calc ‖T_in + (T_i_out - T_0_out)‖
      ≤ ‖T_in‖ + ‖T_i_out - T_0_out‖ := norm_add_le _ _
    _ ≤ ‖T_in‖ + (‖T_i_out‖ + ‖T_0_out‖) := add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ε / 4 + (ε / 4 + ε / 4) := by linarith
    _ < ε := by linarith

/-- **Compactness via Schur cuts + Hilbert–Schmidt approximation** (handles single-profile and
two-profile secant operators on `L²(ℝ)` directly from `(2.5)`!). -/
theorem isCompactOperator_of_majorant_cuts
    {T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {L : ℝ → ℝ → ℝ} (hrep : RepresentsGen T L) (hLm : Measurable (Function.uncurry L))
    {U Φ : ℝ → ℝ} (hΦ_nn : ∀ w, 0 ≤ Φ w) (hΦ_int : Integrable Φ volume)
    {C_U : ℝ} (hCU : 0 < C_U)
    (hdom : ∀ t s, |L t s| ≤ U t * Φ (t - s))
    (hU_le : ∀ t, U t ≤ C_U)
    (hvanish : ∀ δ > 0, ∃ M > 0, ∀ t, M < |t| → U t ≤ δ)
    (hbdd_sep : ∀ h H M : ℝ, 0 < h → h < H → 0 < M →
      ∃ C_S ≥ 0, ∀ p ∈ sepRegion h H M, |L p.1 p.2| ≤ C_S) :
    IsCompactOperator T := by
  -- Construct a sequence of compact Hilbert–Schmidt truncations T_n → T in operator norm
  have hexists : ∀ n : ℕ, ∃ A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      IsCompactOperator A ∧ ‖T - A‖ ≤ 1 / (n + 1 : ℝ) := by
    intro n
    set ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hΦ_int_nn : 0 ≤ ∫ w, Φ w := integral_nonneg hΦ_nn
    obtain ⟨h, H, hh0, hhH, hΦ_cut⟩ := exists_lag_cut hΦ_int (ε := ε / (2 * C_U)) (by positivity)
    let δ : ℝ := ε / (2 * ((∫ w, Φ w) + 1))
    have hδ0 : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨M, hM0, hU_tail⟩ := hvanish δ hδ0
    obtain ⟨C_S, hCS0, hCS_le⟩ := hbdd_sep h H M hh0 hhH hM0
    have hS_meas : MeasurableSet (sepRegion h H M) := measurableSet_sepRegion h H M
    let L_in : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M).indicator (Function.uncurry L) (t, s)
    let L_out : ℝ → ℝ → ℝ := fun t s => (sepRegion h H M)ᶜ.indicator (Function.uncurry L) (t, s)
    have hL_in_eq : Function.uncurry L_in = (sepRegion h H M).indicator (Function.uncurry L) := rfl
    have hL_in_m : Measurable (Function.uncurry L_in) := hLm.indicator hS_meas
    have hL_out_m : Measurable (Function.uncurry L_out) := hLm.indicator hS_meas.compl
    have hL_in_lp : MemLp (Function.uncurry L_in) 2 (volume.prod volume) := by
      refine ⟨hL_in_m.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      simp only [ENNReal.toReal_ofNat]
      have hle : ∫⁻ p, ‖Function.uncurry L_in p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
          ENNReal.ofReal (C_S ^ 2) * ENNReal.ofReal (4 * M * (M + H)) := by
        calc ∫⁻ p, ‖Function.uncurry L_in p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)
            ≤ ∫⁻ p, (sepRegion h H M).indicator (fun _ => ENNReal.ofReal (C_S ^ 2)) p ∂(volume.prod volume) := by
              refine lintegral_mono fun p => ?_
              rw [hL_in_eq]
              by_cases hp : p ∈ sepRegion h H M
              · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
                change ‖L p.1 p.2‖ₑ ^ (2 : ℝ) ≤ _
                rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hCS_le p hp) 2)
              · simp [Set.indicator_of_notMem hp]
          _ = ENNReal.ofReal (C_S ^ 2) * (volume.prod volume) (sepRegion h H M) := by
              rw [lintegral_indicator hS_meas, lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal (C_S ^ 2) * ENNReal.ofReal (4 * M * (M + H)) := by
              gcongr; exact volume_sepRegion_le hM0.le
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle)
    let A := Scout3HS.L2KernelOp hL_in_lp
    have hres := schur_residual_bound hΦ_nn hΦ_int hCU.le hδ0.le (by positivity)
      hdom hU_le hU_tail hΦ_cut
    let T_out := schurOp hL_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (ae_of_all _ hres.2.1) (ae_of_all _ hres.2.2)
    have hsub_eq : T - A = T_out := by
      have h1 := representsGen_sub hrep (Scout3HS.compact_represents hL_in_lp).2
      have h2 := schurOp_representsGen hL_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top (ae_of_all _ hres.2.1) (ae_of_all _ hres.2.2)
      refine representsGen_eq (representsGen_congr_ae h1 (ae_of_all _ fun t => ae_of_all _ fun s => ?_)) h2
      change L t s - L_in t s = L_out t s
      dsimp only [L_in, L_out]
      by_cases hp : (t, s) ∈ sepRegion h H M
      · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
        change L t s - L t s = 0; ring
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp)]
        change L t s - 0 = L t s; ring
    refine ⟨A, (Scout3HS.compact_represents hL_in_lp).1, ?_⟩
    rw [hsub_eq]
    have hnorm := norm_schurOp_le hL_out_m.aestronglyMeasurable ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top (ae_of_all _ hres.2.1) (ae_of_all _ hres.2.2)
    rw [ENNReal.toReal_ofReal hres.1, Real.sqrt_mul_self hres.1] at hnorm
    refine hnorm.trans ?_
    have h1 : C_U * (ε / (2 * C_U)) = ε / 2 := by field_simp
    have h2 : δ * ∫ w, Φ w ≤ ε / 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  choose A hA_comp hA_norm using hexists
  have htend : Tendsto A atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ n : ℕ, ‖A n - T‖ ≤ 1 / (n + 1 : ℝ) := fun n => by
      rw [norm_sub_rev]; exact hA_norm n
    exact squeeze_zero (fun _ => norm_nonneg _) hle
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hA_comp)

/-- **End-to-End Profile-Level Discharge of `HlsLean.Global.Path.continuity`:**
if each `(s, x)` on the solution family has strictly positive cylindrical densities `w₁, w₂`
and the fixed-space conjugated kernels `√(w₁ t) * K t s * √(w₂ s)` satisfy the uniform `(2.5)`
majorant, uniform vanishing at infinity, and uniform convergence on bounded separated regions
`sepRegion h H M`, then `pq * third` is `ContinuousWithinAt` on `Secant.familyGraph sol`! -/
theorem path_continuity_of_majorant_cuts
    {Z : Type*} [TopologicalSpace Z]
    {sol : Global.Segment → Set Z} {pq : Global.Segment → ℝ}
    {radial : Global.Segment → Z → Global.RadialData}
    (hpq : Continuous pq)
    (w₁ w₂ : Global.Segment × Z → ℝ → ℝ)
    (hw₁_m : ∀ p, Measurable (w₁ p)) (hw₁_pos : ∀ p t, 0 < w₁ p t)
    (hw₂_m : ∀ p, Measurable (w₂ p)) (hw₂_pos : ∀ p s, 0 < w₂ p s)
    (hμ_eq : ∀ p, (radial p.1 p.2).μ = volume.withDensity fun t => ENNReal.ofReal (w₁ p t))
    (hν_eq : ∀ p, (radial p.1 p.2).ν = volume.withDensity fun s => ENNReal.ofReal (w₂ p s))
    {s : Global.Segment} {x : Z}
    {U : Global.Segment × Z → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hΦ_nn : ∀ w, 0 ≤ Φ w) (hΦ_int : Integrable Φ volume)
    {C_U : ℝ} (hCU : 0 < C_U)
    (hdom : ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s, x),
      (∀ t y, |Real.sqrt (w₁ p t) * (radial p.1 p.2).K t y * Real.sqrt (w₂ p y)| ≤
        U p t * Φ (t - y)) ∧ (∀ t, U p t ≤ C_U))
    (hdom₀ : ∀ t y, |Real.sqrt (w₁ (s, x) t) * (radial s x).K t y * Real.sqrt (w₂ (s, x) y)| ≤
      U (s, x) t * Φ (t - y))
    (hU₀_le : ∀ t, U (s, x) t ≤ C_U)
    (hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U (s, x) t ≤ δ) ∧
      (∀ᶠ p in 𝓝[Secant.familyGraph sol] (s, x), ∀ t, M < |t| → U p t ≤ δ))
    (hunif : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s, x), ∀ q ∈ sepRegion h H M,
        |Real.sqrt (w₁ p q.1) * (radial p.1 p.2).K q.1 q.2 * Real.sqrt (w₂ p q.2) -
         Real.sqrt (w₁ (s, x) q.1) * (radial s x).K q.1 q.2 * Real.sqrt (w₂ (s, x) q.2)| ≤ η) :
    ContinuousWithinAt (fun p : Global.Segment × Z => pq p.1 * (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s, x) := by
  let U_iso : ∀ p : Global.Segment × Z,
      Riesz.L2 (radial p.1 p.2).μ ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    fun p => lpWeightEquivOfEq (hμ_eq p) (hw₁_m p) (hw₁_pos p)
  let V_iso : ∀ p : Global.Segment × Z,
      Riesz.L2 (radial p.1 p.2).ν ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    fun p => lpWeightEquivOfEq (hν_eq p) (hw₂_m p) (hw₂_pos p)
  let L_conj : Global.Segment × Z → ℝ → ℝ → ℝ := fun p t y =>
    Real.sqrt (w₁ p t) * (radial p.1 p.2).K t y * Real.sqrt (w₂ p y)
  have hrep_conj : ∀ p : Global.Segment × Z,
      RepresentsGen
        ((isoCLM (U_iso p)).comp ((radial p.1 p.2).C.comp (isoCLM (V_iso p).symm)))
        (L_conj p) := fun p =>
    representsGen_lpWeightEquivOfEq_conj (hμ_eq p) (hν_eq p)
      (hw₁_m p) (hw₁_pos p) (hw₂_m p) (hw₂_pos p)
      (representsGen_iff_riesz.mpr (radial p.1 p.2).reprC)
  have hLm : ∀ p, Measurable (Function.uncurry (L_conj p)) := fun p => by
    have : Function.uncurry (L_conj p) =
        fun q => Real.sqrt (w₁ p q.1) * Function.uncurry (radial p.1 p.2).K q * Real.sqrt (w₂ p q.2) := rfl
    rw [this]
    exact (((hw₁_m p).sqrt.comp measurable_fst).mul (radial p.1 p.2).measurable).mul
      ((hw₂_m p).sqrt.comp measurable_snd)
  have hcont : ContinuousWithinAt
      (fun p : Global.Segment × Z =>
        (isoCLM (U_iso p)).comp ((radial p.1 p.2).C.comp (isoCLM (V_iso p).symm)))
      (Secant.familyGraph sol) (s, x) :=
    opNorm_tendsto_of_majorant_cuts hrep_conj (hrep_conj (s, x)) hLm (hLm (s, x))
      hΦ_nn hΦ_int hCU hdom₀ hU₀_le hdom hvanish hunif
  exact path_continuity_of_unitary_realization hpq U_iso V_iso hcont

end MajorantAndCuts

end HlsLean.Compactness
