import HlsLean.Foundations.MainUpgrades
import HlsLean.Foundations.StabilityFull
import HlsLean.Foundations.TwoSlotStability
import HlsLean.Foundations.HighOrderGlobalUniqueness
import Lean.Util.CollectAxioms

/-!
# The local Bianchi–Egnell coefficient

Theorem 4 and (exact-loc) in paper/main.tex. We work on the unit
spheres for every admissible exponent pair. The scalar concentration
costs enter even for nonnegative perturbations. For complex pairs the
phase block gives an additional candidate.

The public statements include the limit of the infima, a local
lower estimate, a recovering sequence and the spectral formula on
the full energy measures. The real eigenvector tests specify the two
strong limits in relative Mazur coordinates. The phase test is an
explicit exponential curve. No radial restriction is placed on the
input pairs. The normal singular value is strictly positive by a
finite rank contradiction using the diagonal singularity.
-/

noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct
open HlsLean.Bare HlsLean.Global HlsLean.ComplexExt HlsLean.UnweightedCentering
open HlsLean.Stability HlsLean.Foundations.StabilityFull

namespace HlsLean.LocalBE

open Papers.arxiv_2607_05922

/-! ## Full-space second variation

The truncation argument in `MorseCompactness` is formulated on the radial line.
Here it is needed on the physical probability spaces.
-/

section FullSpace

open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X]

private abbrev Ltwo (μ : Measure X) := Lp ℝ 2 μ
private def meanZero {μ : Measure X} (h : Ltwo μ) : Prop := (∫ x, h x ∂μ) = 0

private lemma inner_const_one {μ : Measure X} [IsProbabilityMeasure μ] (f : Ltwo μ) :
    ⟪f, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun x _ => by
    simp [RCLike.inner_apply])

private lemma ltwo_norm_sq {μ : Measure X} (f : Ltwo μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

private theorem exists_bounded_centered_approx {μ : Measure X} [IsProbabilityMeasure μ]
    (f : Ltwo μ) (hf : meanZero f) :
    ∃ (seq : ℕ → Ltwo μ) (B : ℕ → ℝ),
      (∀ n, 0 ≤ B n ∧ meanZero (seq n) ∧ ∀ᵐ x ∂μ, |seq n x| ≤ B n) ∧
      Tendsto seq atTop (𝓝 f) := by
  let t : ℕ → X → ℝ := fun n x => max (-(n : ℝ)) (min (f x) (n : ℝ))
  let m : ℕ → ℝ := fun n => ∫ x, t n x ∂μ
  let g : ℕ → X → ℝ := fun n x => t n x - m n
  have htm : ∀ n, AEStronglyMeasurable (t n) μ := fun n =>
    aestronglyMeasurable_const.sup ((Lp.memLp f).aestronglyMeasurable.inf aestronglyMeasurable_const)
  have htb : ∀ n x, |t n x| ≤ (n : ℝ) := fun n x => by
    dsimp only [t]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩
  have htle : ∀ n x, |t n x| ≤ |f x| := fun n x => by
    dsimp only [t]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        rcases le_total (-(n : ℝ)) (f x) with h1 | h1
        · exact Or.inr (le_min (neg_abs_le _) (by linarith [abs_nonneg (f x)]))
        · exact Or.inl (by linarith [neg_abs_le (f x)]))
    · exact max_le (by linarith [abs_nonneg (f x)]) ((min_le_left _ _).trans (le_abs_self _))
  have hmem_t : ∀ n, MemLp (t n) 2 μ := fun n =>
    MemLp.of_bound (htm n) (n : ℝ) (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htb n x)
  have hmem_g : ∀ n, MemLp (g n) 2 μ := fun n => (hmem_t n).sub (memLp_const (m n))
  let seq : ℕ → Ltwo μ := fun n => (hmem_g n).toLp (g n)
  let B : ℕ → ℝ := fun n => (n : ℝ) + |m n|
  refine ⟨seq, B, ?_, ?_⟩
  · intro n
    refine ⟨by positivity, ?_, ?_⟩
    · unfold meanZero
      rw [integral_congr_ae (hmem_g n).coeFn_toLp]
      dsimp only [g, m]
      rw [integral_sub ((hmem_t n).integrable (by norm_num)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    · filter_upwards [(hmem_g n).coeFn_toLp] with x hx
      rw [hx]
      dsimp only [g, B]
      exact (abs_sub _ _).trans (add_le_add (htb n x) le_rfl)
  · have hpt : ∀ x, Tendsto (fun n : ℕ => t n x) atTop (𝓝 (f x)) := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt |f x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hfx : |f x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
      dsimp only [t]
      rw [min_eq_left (le_trans (le_abs_self _) hfx), max_eq_right (by linarith [(abs_le.mp hfx).1])]
    have hm_lim : Tendsto m atTop (𝓝 0) := by
      rw [← hf]
      refine tendsto_integral_of_dominated_convergence (fun x => |f x|) htm
        ((Lp.memLp f).integrable (by norm_num)).norm ?_ (ae_of_all _ hpt)
      intro n
      exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htle n x
    have hsq_lim : Tendsto (fun n : ℕ => ∫ x, (g n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hm_le : ∀ n, |m n| ≤ ∫ x, |f x| ∂μ := fun n => by
        dsimp only [m]
        calc
          |∫ x, t n x ∂μ| ≤ ∫ x, |t n x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (t n)
          _ ≤ ∫ x, |f x| ∂μ :=
            integral_mono_ae ((hmem_t n).integrable (by norm_num)).abs
              ((Lp.memLp f).integrable (by norm_num)).abs (ae_of_all _ (htle n))
      let Mf := ∫ x, |f x| ∂μ
      have hdom_int : Integrable (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2) μ :=
        ((Lp.memLp f).integrable_sq.const_mul 8).add (integrable_const _)
      have hlim0 : (∫ x : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← hlim0]
      refine tendsto_integral_of_dominated_convergence (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2)
        (fun n => ((hmem_g n).sub (Lp.memLp f)).aestronglyMeasurable.pow 2) hdom_int ?_ ?_
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [g]
        have h1 : (t n x - m n - f x) ^ 2 ≤ 2 * (t n x - f x) ^ 2 + 2 * (m n) ^ 2 := by
          nlinarith [sq_nonneg ((t n x - f x) + m n)]
        have h2 : (t n x - f x) ^ 2 ≤ 4 * f x ^ 2 := by
          have h3 : |t n x - f x| ≤ 2 * |f x| := by
            calc
              |t n x - f x| ≤ |t n x| + |f x| := abs_sub _ _
              _ ≤ |f x| + |f x| := add_le_add (htle n x) le_rfl
              _ = 2 * |f x| := by ring
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs, mul_pow, sq_abs] at h4
          linarith
        have h3 : (m n) ^ 2 ≤ Mf ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm_le n) 2
        linarith
      · refine ae_of_all _ fun x => ?_
        have hsub : Tendsto (fun n : ℕ => g n x - f x) atTop (𝓝 (f x - 0 - f x)) :=
          ((hpt x).sub hm_lim).sub tendsto_const_nhds
        simpa using hsub.pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n, ‖seq n - f‖ ^ 2 = ∫ x, (g n x - f x) ^ 2 ∂μ := fun n => by
      rw [ltwo_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (seq n) f, (hmem_g n).coeFn_toLp] with x hsub hgn
      rw [hsub, Pi.sub_apply, hgn]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

/-- Density extension of the second-variation quadratic bound to all centered `L²` vectors,
yielding `P * Q * ‖(C†) h‖^2 ≤ ‖h‖^2` for every centered `h : L2 μ`. -/
private theorem second_variation_centered_bound {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : Ltwo ν →L[ℝ] Ltwo μ}
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hrow : C (Lp.const 2 ν (1 : ℝ)) = Lp.const 2 μ (1 : ℝ))
    (hquad : ∀ (h : Ltwo μ) (k : Ltwo ν) (B : ℝ), 0 ≤ B →
      meanZero h → meanZero k →
      (∀ᵐ x ∂μ, |h x| ≤ B) → (∀ᵐ y ∂ν, |k y| ≤ B) →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2) :
    let P := 1 / (p - 1)
    let Q := 1 / (r - 1)
    ∀ h : Ltwo μ, meanZero h → P * Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  intro P Q
  have hP : 0 < P := div_pos zero_lt_one (sub_pos.mpr hp)
  have hQ : 0 < Q := div_pos zero_lt_one (sub_pos.mpr hr)
  -- First extend the bilinear inequality to all centered `(h, k)` by density
  have hfull : ∀ (h : Ltwo μ) (k : Ltwo ν),
      meanZero h → meanZero k →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2 := by
    intro h k hh hk
    obtain ⟨sh, Bh, hsh, hth⟩ := exists_bounded_centered_approx h hh
    obtain ⟨sk, Bk, hsk, htk⟩ := exists_bounded_centered_approx k hk
    have hlhs : Tendsto (fun n => ⟪sh n, C (sk n)⟫) atTop (𝓝 ⟪h, C k⟫) :=
      hth.inner (C.continuous.tendsto k |>.comp htk)
    have hrhs : Tendsto (fun n => ((p - 1) / 2) * ‖sh n‖ ^ 2 + ((r - 1) / 2) * ‖sk n‖ ^ 2)
        atTop (𝓝 (((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2)) :=
      (((hth.norm.pow 2).const_mul _).add ((htk.norm.pow 2).const_mul _))
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
    let B := max (Bh n) (Bk n)
    exact hquad (sh n) (sk n) B (le_trans (hsh n).1 (le_max_left _ _))
      (hsh n).2.1 (hsk n).2.1
      ((hsh n).2.2.mono fun _ hx => hx.trans (le_max_left _ _))
      ((hsk n).2.2.mono fun _ hy => hy.trans (le_max_right _ _))
  -- Now plug in `k = Q • (C†) h`
  intro h hh
  have hCh_cen : meanZero ((C†) h) := by
    unfold meanZero
    rw [← inner_const_one, ContinuousLinearMap.adjoint_inner_left, hrow, inner_const_one]
    exact hh
  have hk_cen : meanZero (Q • (C†) h) := by
    unfold meanZero
    rw [← inner_const_one, real_inner_smul_left, inner_const_one, hCh_cen, mul_zero]
  have hineq := hfull h (Q • (C†) h) hh hk_cen
  rw [map_smul, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hQ.le, mul_pow] at hineq
  have hp1 : p - 1 = P⁻¹ := by dsimp only [P]; simp
  have hr1 : r - 1 = Q⁻¹ := by dsimp only [Q]; simp
  rw [hp1, hr1] at hineq
  have hQeq : Q⁻¹ / 2 * (Q ^ 2 * ‖(C†) h‖ ^ 2) = (Q / 2) * ‖(C†) h‖ ^ 2 := by
    field_simp [hQ.ne']
  rw [hQeq] at hineq
  have hstep : (Q / 2) * ‖(C†) h‖ ^ 2 ≤ (P⁻¹ / 2) * ‖h‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * P by positivity)
  have hL : 2 * P * (Q / 2 * ‖(C†) h‖ ^ 2) = P * Q * ‖(C†) h‖ ^ 2 := by ring
  have hR : 2 * P * (P⁻¹ / 2 * ‖h‖ ^ 2) = ‖h‖ ^ 2 := by field_simp [hP.ne']
  linarith

end FullSpace

/-! ## Compactness on the physical space

Use the cut estimate from `MovingPlanes` before radial restriction, with
the probability normalization used for `CenteredSolution.fullOp`.
-/

section FullCompact

open CenteredSolution

variable {n : ℕ} {E : Exponents n} (S : CenteredSolution E)

/-- `LinearIsometry` version of `Lp.compMeasurePreserving` on `L²`. -/
private def lpCompLI {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (f : α → β) (hf : MeasurePreserving f μ ν) :
    Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := Lp.compMeasurePreserving f hf
  map_add' g₁ g₂ := map_add (Lp.compMeasurePreserving f hf) g₁ g₂
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (Lp.compMeasurePreserving f hf g),
      Lp.coeFn_compMeasurePreserving g hf] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving f hf (c • g)) x = (c • Lp.compMeasurePreserving f hf g) x
    have hx1' : (Lp.compMeasurePreserving f hf (c • g)) x = (c • g) (f x) := hx1
    have hx2' : (c • g) (f x) = c * g (f x) := hx2
    have hx3' : (c • Lp.compMeasurePreserving f hf g) x = c * (Lp.compMeasurePreserving f hf g) x := hx3
    have hx4' : (Lp.compMeasurePreserving f hf g) x = g (f x) := hx4
    rw [hx1', hx2', hx3', hx4']
  norm_map' g := by
    change ‖Lp.compMeasurePreserving f hf g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving g hf),
      eLpNorm_comp_measurePreserving (Lp.memLp g).1 hf]

private lemma fullCompactRight (hr : E.r ≤ 2) : IsCompactOperator S.fullOp := by
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have := S.finite_engU
  have := S.finite_engV
  obtain ⟨hq2, M, hM_ne, hgain⟩ := MovingPlanes.gain_for_cuts E hr S.regU S.regV S.rowU S.memU S.memV
  let q : ℝ := (E.P + 1) * (2 / E.r)
  have hq0 : 0 < q := by linarith
  -- Construct the rescaled full-space operator on `(S.engU, S.engV)` representing `cutKernel univ univ`
  have hKcut_eq : ∀ x y : Space n,
      MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y = S.mass⁻¹ * S.fullKernel x y := by
    intro x y
    unfold MovingPlanes.cutKernel fullKernel
    simp only [univ_prod_univ, indicator_univ, Function.uncurry_apply_pair]
    field_simp [S.mass_pos.ne']
  have hT_meas : AEStronglyMeasurable
      (Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ))
      (S.engU.prod S.engV) := by
    have h1 : Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) =
        fun p => S.mass⁻¹ * Function.uncurry S.fullKernel p := by
      funext p; exact hKcut_eq p.1 p.2
    rw [h1]
    exact (S.fullKernel_meas.const_mul _).aestronglyMeasurable
  have hengU_eq : S.engU = ENNReal.ofReal S.mass • S.probU := by
    rw [probU, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hengV_eq : S.engV = ENNReal.ofReal S.mass • S.probV := by
    rw [probV, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hm_ne0 : ENNReal.ofReal S.mass ≠ 0 := (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
  have hacU_le : S.engU ≪ S.probU := by rw [hengU_eq]; exact Measure.smul_absolutelyContinuous
  have hacU_ge : S.probU ≪ S.engU := by rw [hengU_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hacV_le : S.engV ≪ S.probV := by rw [hengV_eq]; exact Measure.smul_absolutelyContinuous
  have hacV_ge : S.probV ≪ S.engV := by rw [hengV_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hrow_eng : ∀ᵐ x ∂S.engU,
      ∫⁻ y, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engV ≤ 1 := by
    refine hacU_le.ae_le (S.fullKernel_row_enorm.mono fun x hx => ?_)
    rw [hengV_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hx
  have hcol_eng : ∀ᵐ y ∂S.engV,
      ∫⁻ x, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engU ≤ 1 := by
    refine hacV_le.ae_le (S.fullKernel_col_enorm.mono fun y hy => ?_)
    rw [hengU_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hy
  let Teng : Lp ℝ 2 S.engV →L[ℝ] Lp ℝ 2 S.engU :=
    Compactness.schurOp hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  have hTeng_repr : Compactness.RepresentsGen Teng
      (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) :=
    Compactness.schurOp_representsGen hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  let M' : ℝ≥0∞ :=
    (ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ) - 1 / q) * M
  have hM'_ne : M' ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ hM_ne
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq2.le)) ENNReal.ofReal_ne_top
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  have hnn : ∀ᵐ z ∂S.probU.prod S.probV, 0 ≤ Function.uncurry S.fullKernel z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.probU.ae_ne 0),
      Measure.quasiMeasurePreserving_snd.ae (S.probV.ae_ne 0)] with z hx hy
    exact S.fullKernel_nonneg_of_ne hx hy
  have hi : Integrable (Function.uncurry S.fullKernel) (S.probU.prod S.probV) := by
    refine ⟨S.fullKernel_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm,
      lintegral_prod _ S.fullKernel_meas.enorm.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono_ae S.fullKernel_row_enorm) (by simp)
  refine Compactness.isCompactOperator_of_hypercontractive S.fullKernel_meas hnn hi
    S.fullKernel_col_enorm S.fullOp_represents hq2 hM'_ne (fun f => ?_)
  have hpullV_mem : MemLp (f : Space n → ℝ) 2 S.engV := by
    rw [hengV_eq]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  let g_eng : Lp ℝ 2 S.engV := hpullV_mem.toLp f
  let g_fn : Space n → ℝ := g_eng
  let t_fn : Space n → ℝ := Teng g_eng
  have hg_ae : g_fn =ᵐ[S.probV] (f : Space n → ℝ) :=
    hacV_ge.ae_eq hpullV_mem.coeFn_toLp
  have hTeng_eq_full : t_fn =ᵐ[S.probU] (S.fullOp f : Space n → ℝ) := by
    have h1 := hacU_ge.ae_le (hTeng_repr g_eng)
    filter_upwards [h1, S.fullOp_represents f] with x hx1 hx2
    have hx1' : t_fn x = ∫ y, MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y * g_fn y ∂S.engV := hx1.2
    rw [hx1', hx2.2, hengV_eq, integral_smul_measure, ENNReal.toReal_ofReal S.mass_pos.le,
      ← integral_smul]
    refine integral_congr_ae (hg_ae.mono fun y hy => ?_)
    dsimp only
    rw [hy, hKcut_eq, smul_eq_mul]
    field_simp [S.mass_pos.ne']
  have hgain_g : eLpNorm t_fn (ENNReal.ofReal q) S.engU ≤ M * eLpNorm g_fn 2 S.engV :=
    hgain univ univ MeasurableSet.univ MeasurableSet.univ Teng hTeng_repr g_eng
  rw [hengU_eq, hengV_eq,
    eLpNorm_smul_measure_of_ne_zero hm_ne0,
    eLpNorm_smul_measure_of_ne_zero hm_ne0] at hgain_g
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofNat] at hgain_g
  rw [← eLpNorm_congr_ae hTeng_eq_full, ← eLpNorm_congr_ae hg_ae]
  calc eLpNorm t_fn (ENNReal.ofReal q) S.probU
      = (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          ((ENNReal.ofReal S.mass) ^ (1 / q) * eLpNorm t_fn (ENNReal.ofReal q) S.probU) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top,
          neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          (M * ((ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ)) * eLpNorm g_fn 2 S.probV)) :=
        mul_le_mul_right hgain_g _
    _ = M' * eLpNorm g_fn 2 S.probV := by
        dsimp only [M']
        rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top]
        ring

private lemma fullCompact : IsCompactOperator S.fullOp := by
  rcases min_lt_iff.mp S.ids.below_two with hp | hr
  · have hswap_cpt : IsCompactOperator S.swap.fullOp := fullCompactRight S.swap hp.le
    have hmpU' : MeasurePreserving (id : Space n → Space n) S.swap.probV S.probU :=
      ⟨measurable_id, by simp [S.swap_probV]⟩
    have hmpV' : MeasurePreserving (id : Space n → Space n) S.probV S.swap.probU :=
      ⟨measurable_id, by simp [S.swap_probU]⟩
    let iU' : Ltwo S.probU →L[ℝ] Ltwo S.swap.probV :=
      (lpCompLI id hmpU').toContinuousLinearMap
    let iV' : Ltwo S.swap.probU →L[ℝ] Ltwo S.probV :=
      (lpCompLI id hmpV').toContinuousLinearMap
    have hadj_eq : (S.fullOp†) = iV'.comp (S.swap.fullOp.comp iU') := by
      ext f : 1
      apply Lp.ext
      have h1 := S.fullOp_adj_represents f
      have h2 := Lp.coeFn_compMeasurePreserving (S.swap.fullOp (iU' f)) hmpV'
      have h3 := hmpV'.quasiMeasurePreserving.ae_eq_comp
        ((S.swap.fullOp_represents (iU' f)).mono fun s hs => hs.2)
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      change ((S.fullOp†) f) s = (iV' (S.swap.fullOp (iU' f))) s
      have hs2' : (iV' (S.swap.fullOp (iU' f))) s = (S.swap.fullOp (iU' f)) s := hs2
      have hs3' : (S.swap.fullOp (iU' f)) s =
          ∫ r, S.swap.fullKernel s r * (iU' f) r ∂S.swap.probV := hs3
      rw [hs1.2, hs2', hs3']
      let f_fn : Space n → ℝ := (iU' f : Space n → ℝ)
      change (∫ y, Function.swap S.fullKernel s y * f y ∂S.probU) =
        ∫ r, S.swap.fullKernel s r * f_fn r ∂S.swap.probV
      rw [S.swap_probV]
      refine integral_congr_ae ?_
      have h4 : f_fn =ᵐ[S.probU] (f : Space n → ℝ) := by
        have h : f_fn =ᵐ[S.swap.probV] (f : Space n → ℝ) := Lp.coeFn_compMeasurePreserving f hmpU'
        rwa [S.swap_probV] at h
      filter_upwards [h4] with r hr
      dsimp only [Function.swap]
      rw [S.fullKernel_swap, hr]
    have hcpt_adj : IsCompactOperator (S.fullOp†) := by
      rw [hadj_eq]
      exact (hswap_cpt.comp_clm iU').clm_comp iV'
    have := Scout3HS.isCompactOperator_adjoint (S.fullOp†) hcpt_adj
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  · exact fullCompactRight S hr.le

end FullCompact

/-! ## Passing between Lebesgue and energy measures

These local change-of-measure lemmas follow the corresponding private
calculations of `MainUpgrades`. They also apply to nonradial scores.
-/

/-- Lebesgue measure is absolutely continuous with respect to `S.probU`. -/
private lemma volume_ac_probU {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    (volume : Measure (Space n)) ≪ S.probU := by
  have := S.neZero
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  have hd_meas : Measurable (fun x : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (e.toGlobal.P + 1)) :=
    measurable_const.mul (S.regU.meas.enorm.pow_const _)
  rw [S.probU_eq_withDensity, withDensity_apply _ htm, lintegral_eq_zero_iff hd_meas] at ht0
  have hpos : ∀ᵐ x ∂volume, (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (e.toGlobal.P + 1) ≠ 0 := by
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hUx : 0 < S.U x := S.regU.pos x hx
    rw [Real.enorm_eq_ofReal hUx.le]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hUx) ENNReal.ofReal_ne_top).ne'
  have hfalse : ∀ᵐ x ∂volume.restrict t, False := by
    filter_upwards [ht0, ae_restrict_of_ae hpos] with x hx0 hxne
    exact hxne hx0
  have hcompl : ∀ᵐ x ∂volume, x ∉ t := by
    filter_upwards [(ae_restrict_iff' htm).mp hfalse] with x hx hxt
    exact hx hxt
  exact measure_mono_null (fun x hx => hx) (by simpa [ae_iff] using hcompl)
/-- Helper: `S.mass` equals the bare energy integral `∫ x, S.U x ^ (e.P + 1)`. -/
private lemma mass_eq_integral {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    S.mass = ∫ x : EuclideanSpace ℝ (Fin n), S.U x ^ (e.P + 1) :=
  S.engU_real_univ

/-- Lebesgue measure is absolutely continuous with respect to `S.probV`. -/
private lemma volume_ac_probV {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    (volume : Measure (Space n)) ≪ S.probV := by
  have := S.neZero
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  have hd_meas : Measurable (fun y : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (e.toGlobal.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  rw [S.probV_eq_withDensity, withDensity_apply _ htm, lintegral_eq_zero_iff hd_meas] at ht0
  have hpos : ∀ᵐ y ∂volume, (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (e.toGlobal.Q + 1) ≠ 0 := by
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hVy : 0 < S.V y := S.regV.pos y hy
    rw [Real.enorm_eq_ofReal hVy.le]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hVy) ENNReal.ofReal_ne_top).ne'
  have hfalse : ∀ᵐ y ∂volume.restrict t, False := by
    filter_upwards [ht0, ae_restrict_of_ae hpos] with y hy0 hyne
    exact hyne hy0
  have hcompl : ∀ᵐ y ∂volume, y ∉ t := by
    filter_upwards [(ae_restrict_iff' htm).mp hfalse] with y hy hyt
    exact hy hyt
  exact measure_mono_null (fun y hy => hy) (by simpa [ae_iff] using hcompl)
/-- Pointwise a.e. bare formula for `S.fullOp k`:
`(S.fullOp k) x = (∫ y, swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) / S.U x`. -/
private lemma fullOp_bare_ae {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (k : Lp ℝ 2 S.probV) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      (S.fullOp k) x =
        (∫ y : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) / S.U x := by
  have := S.neZero
  have hrep := (volume_ac_probU S).ae_le (S.fullOp_represents k)
  filter_upwards [hrep, (volume : Measure (Space n)).ae_ne 0] with x hx hx0
  rw [hx.2, S.fullKernel_integral_row hx0 (k : Space n → ℝ)]
  have hUpos : 0 < S.U x := S.regU.pos x hx0
  have hrowU : S.U x = ‖x‖ ^ (-e.toGlobal.β) * MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x :=
    S.rowU x hx0
  have hnx : 0 < ‖x‖ ^ (-e.toGlobal.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx0) _
  have hXpos : 0 < MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnx.le hle).not_gt (hrowU ▸ hUpos)
  have hinv : (MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x)⁻¹ = ‖x‖ ^ (-e.toGlobal.β) / S.U x := by
    rw [hrowU]; field_simp [hXpos.ne', hnx.ne']
  rw [hinv, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  unfold swKernel MovingPlanes.source OddReflection.riesz CenteredSolution.l
  simp only [BareExponents.toGlobal_α, BareExponents.toGlobal_β, BareExponents.toGlobal_γ,
    BareExponents.toGlobal_Q]
  have hexp : -((n : ℝ) - e.α) = -(n : ℝ) + e.α := by ring
  rw [hexp]
  ring

private lemma integral_probU_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (f : Space n → ℝ) :
    (∫ y, f y ∂S.probU) = S.mass⁻¹ * ∫ y, f y * S.U y ^ (e.P + 1) := by
  have := S.neZero
  have hd_meas : Measurable (fun y : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.U y‖ₑ ^ (e.toGlobal.P + 1)) :=
    measurable_const.mul (S.regU.meas.enorm.pow_const _)
  rw [S.probU_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hd_meas
    (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.P_pos]) enorm_ne_top))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
  have hUy : 0 < S.U y := S.regU.pos y hy
  have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.U y‖ₑ ^ (e.toGlobal.P + 1)).toReal =
      S.mass⁻¹ * S.U y ^ (e.P + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
      ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hUy.le, ENNReal.toReal_ofReal hUy.le]
    rfl
  rw [smul_eq_mul, hden]; ring

/-- Exact `S.probV`-integral conversion for any function `g : Space n → ℝ`:
`∫ w, g w ∂S.probV = S.mass⁻¹ * ∫ w, g w * S.V w ^ (e.Q + 1)`. -/
private lemma integral_probV_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (g : Space n → ℝ) :
    (∫ w, g w ∂S.probV) = S.mass⁻¹ * ∫ w, g w * S.V w ^ (e.Q + 1) := by
  have := S.neZero
  have hd_meas : Measurable (fun w : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.V w‖ₑ ^ (e.toGlobal.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  rw [S.probV_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hd_meas
    (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.Q_pos]) enorm_ne_top))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with w hw
  have hVw : 0 < S.V w := S.regV.pos w hw
  have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V w‖ₑ ^ (e.toGlobal.Q + 1)).toReal =
      S.mass⁻¹ * S.V w ^ (e.Q + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
      ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVw.le, ENNReal.toReal_ofReal hVw.le]
    rfl
  rw [smul_eq_mul, hden]; ring

private lemma full_row {n : ℕ} {E : Exponents n} (S : CenteredSolution E)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    S.fullOp (Lp.const 2 S.probV (1 : ℝ)) = Lp.const 2 S.probU (1 : ℝ) := by
  have := S.probU_nullSingleton
  apply Lp.ext
  filter_upwards [S.fullOp_represents (Lp.const 2 S.probV (1 : ℝ)),
    Lp.coeFn_const 2 S.probU (1 : ℝ), S.probU.ae_ne 0] with x hx he h0
  rw [hx.2, he, Function.const_apply]
  refine Eq.trans ?_ (S.fullKernel_row h0).2.1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 S.probV (1 : ℝ)] with y hy
  simp only [hy, Function.const_apply, mul_one]

private lemma full_col {n : ℕ} {E : Exponents n} (S : CenteredSolution E)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    (S.fullOp†) (Lp.const 2 S.probU (1 : ℝ)) = Lp.const 2 S.probV (1 : ℝ) := by
  have := S.probV_nullSingleton
  apply Lp.ext
  filter_upwards [S.fullOp_adj_represents (Lp.const 2 S.probU (1 : ℝ)),
    Lp.coeFn_const 2 S.probV (1 : ℝ), S.probV.ae_ne 0] with y hy he h0
  have h := (S.swap.fullKernel_row h0).2.1
  rw [S.swap_probV] at h
  simp_rw [S.fullKernel_swap] at h
  rw [hy.2, he, Function.const_apply]
  refine Eq.trans ?_ h
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 S.probU (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply, mul_one, Function.swap]

/-- In physical coordinates these identities specify both marginals and
the action of the conditional operator, even for unbounded scores. -/
private def Law {n : ℕ} (e : BareExponents n) (S : CenteredSolution e.toGlobal)
    (F G : Space n → ℝ) : Prop :=
  (∀ w : Space n → ℝ, (∫ x, w x ∂S.probU) = ∫ x, w x * F x ^ e.p) ∧
  (∀ w : Space n → ℝ, (∫ y, w y ∂S.probV) = ∫ y, w y * G y ^ e.q) ∧
  ∀ (h : Lp ℝ 2 S.probU) (k : Lp ℝ 2 S.probV), ⟪h,S.fullOp k⟫_ℝ =
    swFunctional n e.α e.β e.γ (fun x => F x * h x) (fun y => G y * k y) /
      (sharpSWConstant e).toReal

/- Multiplicative variations on the full space, including all angular modes.
We first test bounded scores, then use density and optimize in the second score. -/
set_option maxHeartbeats 1200000 in
private lemma lawVariation {n : ℕ} (e : BareExponents n)
    (S : CenteredSolution e.toGlobal) {F₀ G₀ : Space n → ℝ}
    (hFG₀ : IsBareExtremal e F₀ G₀)
    (hext₀ : e.toGlobal.extremal (F₀, G₀))
    {C_val E_val : ℝ} (hC_pos : 0 < C_val) (hE_pos : 0 < E_val)
    (hE_def : E_val = C_val ^ (-(n : ℝ) / (e.α - e.β - e.γ)))
    (hmass_eq : S.mass = E_val)
    (hpair_eq : e.toGlobal.pairing (F₀, G₀) = C_val)
    (hF₀_inv : ∀ᵐ x : Space n, F₀ x = E_val ^ (-(1 / e.p)) * S.U x ^ e.P)
    (hG₀_inv : ∀ᵐ y : Space n, G₀ y = E_val ^ (-(1 / e.q)) * S.V y ^ e.Q)
    (hU_pow : ∀ᵐ x : Space n, S.U x ^ (e.P + 1) = E_val * F₀ x ^ e.p)
    (hV_pow : ∀ᵐ y : Space n, S.V y ^ (e.Q + 1) = E_val * G₀ y ^ e.q) :
    (∀ h : Lp ℝ 2 S.probU, meanZero h →
      e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧ Law e S F₀ G₀ := by
  have := S.probU_prob
  have := S.probV_prob
  have hp1 : 1 < e.p := e.hp
  have hq1 : 1 < e.q := e.hq
  have hEC : E_val⁻¹ * E_val ^ (1 / e.p) * E_val ^ (1 / e.q) = C_val⁻¹ := by
    have hn := e.dim_pos
    have hα_pos : 0 < e.α - e.β - e.γ := e.δ_pos
    have hexp_sum : -(1 : ℝ) + 1 / e.p + 1 / e.q = (e.α - e.β - e.γ) / n := by
      change _ = e.δ / n
      linarith [e.inv_p_add_inv_q_eq]
    rw [← rpow_neg_one E_val, ← rpow_add hE_pos, ← rpow_add hE_pos, hexp_sum, hE_def,
      ← rpow_mul hC_pos.le]
    have hprod : -(n : ℝ) / (e.α - e.β - e.γ) * ((e.α - e.β - e.γ) / n) = -1 := by
      field_simp [hn.ne', hα_pos.ne']
    rw [hprod, rpow_neg_one]
  have hF_scale : ∀ᵐ x : Space n, S.U x ^ e.P = E_val ^ (1 / e.p) * F₀ x := by
    filter_upwards [hF₀_inv] with x hx
    rw [hx, ← mul_assoc, ← rpow_add hE_pos, add_neg_cancel, rpow_zero, one_mul]
  have hG_scale : ∀ᵐ y : Space n, S.V y ^ e.Q = E_val ^ (1 / e.q) * G₀ y := by
    filter_upwards [hG₀_inv] with y hy
    rw [hy, ← mul_assoc, ← rpow_add hE_pos, add_neg_cancel, rpow_zero, one_mul]
  have hEL_pair : e.toGlobal.potential e.β e.γ G₀ =ᵐ[volume]
        (fun x => C_val * F₀ x ^ (e.p - 1)) ∧
      e.toGlobal.potential e.γ e.β F₀ =ᵐ[volume]
        (fun y => C_val * G₀ y ^ (e.q - 1)) := by
    obtain ⟨_, hEL1, hEL2⟩ := bareExtremal_euler_equations e hFG₀
    have hC_sharp : (sharpSWConstant e).toReal = C_val := by
      rw [BareBridge.sharpSWConstant_eq_global_sharp, ← hpair_eq]
      exact (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext₀).1.symm
    rw [hC_sharp] at hEL1 hEL2
    exact ⟨hEL1, hEL2⟩
  have hbilin : ∀ (a b : Space n → ℝ),
      MemLp a (ENNReal.ofReal e.p) volume → MemLp b (ENNReal.ofReal e.q) volume →
      e.toGlobal.pairing (fun x => F₀ x + a x, fun y => G₀ y + b y) =
        e.toGlobal.pairing (F₀, G₀) + e.toGlobal.pairing (a, G₀) +
          e.toGlobal.pairing (F₀, b) + e.toGlobal.pairing (a, b) :=
    fun a b ha hb => Unconditional.pairing_bilin_of_memLp e.toGlobal hext₀.1.1 hext₀.1.2.1 a b ha hb
  have hadj : ∀ b : Space n → ℝ, MemLp b (ENNReal.ofReal e.q) volume →
      e.toGlobal.pairing (F₀, b) = ∫ y, b y * e.toGlobal.potential e.γ e.β F₀ y :=
    fun b hb => Unconditional.pairing_adjoint e.toGlobal hext₀.1.1 hb
  have hμ : ∀ w : Space n → ℝ, (∫ x, w x ∂S.probU) = ∫ x, w x * F₀ x ^ e.p := by
    intro w
    rw [integral_probU_eq S, hmass_eq, ← integral_const_mul]
    exact integral_congr_ae (hU_pow.mono fun x hx => by
      dsimp only; rw [hx]; field_simp [hE_pos.ne'])
  have hν : ∀ w : Space n → ℝ, (∫ y, w y ∂S.probV) = ∫ y, w y * G₀ y ^ e.q := by
    intro w
    rw [integral_probV_eq S, hmass_eq, ← integral_const_mul]
    exact integral_congr_ae (hV_pow.mono fun y hy => by
      dsimp only; rw [hy]; field_simp [hE_pos.ne'])
  have hJ_eq (h : Lp ℝ 2 S.probU) (k : Lp ℝ 2 S.probV) : ⟪h, S.fullOp k⟫_ℝ =
      e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) /
        e.toGlobal.pairing (F₀, G₀) := by
    have h1 : ⟪h, S.fullOp k⟫_ℝ = ∫ x, h x * (S.fullOp k) x ∂S.probU := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [h1, integral_probU_eq S, hmass_eq, hpair_eq]
    have hint_eq : (∫ x : Space n,
          h x * (S.fullOp k) x * S.U x ^ (e.P + 1)) =
        E_val ^ (1 / e.p) * E_val ^ (1 / e.q) *
          e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) := by
      unfold Exponents.pairing
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have := S.neZero
      filter_upwards [fullOp_bare_ae S k, hF_scale,
        (volume : Measure (Space n)).ae_ne 0] with x hfx hFs hx0
      have hUpos : 0 < S.U x := S.regU.pos x hx0
      rw [hfx, rpow_add_one hUpos.ne']
      have hinner : (∫ y : Space n,
            swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) =
          E_val ^ (1 / e.q) * e.toGlobal.potential e.β e.γ (fun y => G₀ y * k y) x := by
        rw [← integral_swKernel_mul_eq_potential, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hG_scale] with y hGs
        rw [hGs]; ring
      rw [hinner, hFs]
      simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ]
      field_simp [hUpos.ne']
    rw [hint_eq, ← mul_assoc, ← mul_assoc, hEC, div_eq_inv_mul]
  refine And.intro ?_ ⟨hμ,hν,?_⟩
  swap
  · intro h k
    rw [hJ_eq,swFunctional_eq_global_pairing,BareBridge.sharpSWConstant_eq_global_sharp,
      (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext₀).1]
    rfl
  refine second_variation_centered_bound (C := S.fullOp) hp1 hq1 (full_row S) ?_
  intro h k B hB hh_cen hk_cen hbh hbk
  have hh'_m := (Lp.memLp h).aestronglyMeasurable
  have hk'_m := (Lp.memLp k).aestronglyMeasurable
  have hch := (hμ h).symm.trans hh_cen
  have hck := (hν k).symm.trans hk_cen
  rw [ltwo_norm_sq h, ltwo_norm_sq k]
  refine MorseCompactness.second_variation_bounded (μ := S.probU) (ν := S.probV)
    hp1 hq1 hB hh'_m hk'_m hbh hbk hh_cen hk_cen ?_
  intro ε hε hεB
  rw [hJ_eq, hμ, hν]
  exact MorseCompactness.extremal_multiplicative_variation e.toGlobal hext₀
    (hpair_eq.symm ▸ hC_pos) (hpair_eq.symm ▸ hEL_pair.1) (hpair_eq.symm ▸ hEL_pair.2)
    hbilin hadj hB (hh'_m.mono_ac (volume_ac_probU S)) (hk'_m.mono_ac (volume_ac_probV S))
    ((volume_ac_probU S).ae_le hbh) ((volume_ac_probV S).ae_le hbk) hch hck ε hε hεB

/-- Helper: unweighted translation preserves `IsBareExtremal`. -/
private lemma isBareExtremal_translate_unweighted {n : ℕ} (e : BareExponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) {F G : Space n → ℝ} (hFG : IsBareExtremal e F G)
    (x₁ : Space n) :
    IsBareExtremal e (fun x => F (x + x₁)) (fun y => G (y + x₁)) := by
  obtain ⟨hFm, hGm, hFnn, hGnn, hFnorm, hGnorm, hatt⟩ := hFG
  have hmp := measurePreserving_add_right (volume : Measure (Space n)) x₁
  refine ⟨hFm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
    hGm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
    hmp.quasiMeasurePreserving.ae hFnn,
    hmp.quasiMeasurePreserving.ae hGnn, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal e.p) hFm.aestronglyMeasurable hmp).trans hFnorm
  · simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal e.q) hGm.aestronglyMeasurable hmp).trans hGnorm
  · rw [← hatt]
    unfold swFunctionalENNReal
    have hker : ∀ x y : EuclideanSpace ℝ (Fin n),
        swKernelENNReal n e.α e.β e.γ (x + x₁) (y + x₁) = swKernelENNReal n e.α e.β e.γ x y :=
      fun x y => by
        unfold swKernelENNReal; rw [hβ, hγ]
        simp only [neg_zero, ENNReal.rpow_zero, one_mul, mul_one, add_sub_add_right_eq_sub]
    have houter : ∀ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G (y + x₁)) *
            swKernelENNReal n e.α e.β e.γ x y) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G y) *
            swKernelENNReal n e.α e.β e.γ (x + x₁) y :=
      fun x => by
        rw [← lintegral_add_right_eq_self
          (fun y => ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G y) *
            swKernelENNReal n e.α e.β e.γ (x + x₁) y) x₁]
        exact lintegral_congr fun y => by rw [hker]
    simp_rw [houter]
    exact lintegral_add_right_eq_self
      (fun x => ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (F x) * ENNReal.ofReal (G y) * swKernelENNReal n e.α e.β e.γ x y) x₁

set_option maxHeartbeats 1200000 in
private lemma existsLaw {n : ℕ} (e : BareExponents n) :
    ∃ (S : CenteredSolution e.toGlobal) (F₀ G₀ : Space n → ℝ),
      IsBarePotentialSystem e S.U S.V ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e S.U S.V F₀ G₀ ∧
      (∀ h : Lp ℝ 2 S.probU, meanZero h →
        e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧ Law e S F₀ G₀ := by
  obtain ⟨F_raw, G_raw, hFG_raw, _, _⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  have hext_raw : e.toGlobal.extremal (F_raw, G_raw) :=
    (BareBridge.isBareExtremal_iff_global_extremal e F_raw G_raw).mp hFG_raw
  set C_val := e.toGlobal.pairing (F_raw, G_raw)
  set E_val := C_val ^ (-(n : ℝ) / (e.α - e.β - e.γ))
  obtain ⟨hsol_raw, hEU_raw, _⟩ :=
    Unconditional.extremal_to_solves_unconditional e.toGlobal hext_raw
  have hC_pos : 0 < C_val := (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext_raw).2
  have hE_pos : 0 < E_val := rpow_pos_of_pos hC_pos _
  have hcenter : ∃ (x₁ : Space n) (S : CenteredSolution e.toGlobal),
      (0 < e.β + e.γ → x₁ = 0) ∧
      (fun x => E_val ^ (1 / (e.P + 1)) * F_raw (x + x₁) ^ (e.p - 1)) =ᵐ[volume] S.U ∧
      (fun y => E_val ^ (1 / (e.Q + 1)) * G_raw (y + x₁) ^ (e.q - 1)) =ᵐ[volume] S.V ∧
      IsBareExtremal e (fun x => F_raw (x + x₁)) (fun y => G_raw (y + x₁)) := by
    by_cases hw : 0 < e.β + e.γ
    · obtain ⟨S, hU, hV⟩ := CenteredSolution.ofWeighted e.toGlobal hw hsol_raw
      exact ⟨0, S, fun _ => rfl, by simpa using hU, by simpa using hV, by simpa using hFG_raw⟩
    · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
      have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
      obtain ⟨x₁, S, hU, hV, _, _, _, _, _, _⟩ :=
        CenteredSolution.ofUnweighted e.toGlobal hβ hγ hsol_raw
      exact ⟨x₁, S, fun h => (hw h).elim, hU, hV,
        isBareExtremal_translate_unweighted e hβ hγ hFG_raw x₁⟩
  obtain ⟨x₁, S, hx₁w, hU_ae, hV_ae, hFG₀⟩ := hcenter
  let F₀ : Space n → ℝ := fun x => F_raw (x + x₁)
  let G₀ : Space n → ℝ := fun y => G_raw (y + x₁)
  have hext₀ : e.toGlobal.extremal (F₀, G₀) :=
    (BareBridge.isBareExtremal_iff_global_extremal e F₀ G₀).mp hFG₀
  have hmass_eq : S.mass = E_val := by
    rw [mass_eq_integral S]
    have h1 : (∫ x : Space n, S.U x ^ (e.P + 1)) =
        ∫ x : Space n, (E_val ^ (1 / (e.P + 1)) * F_raw (x + x₁) ^ (e.p - 1)) ^ (e.P + 1) :=
      integral_congr_ae (hU_ae.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [h1, integral_add_right_eq_self
      (fun x => (E_val ^ (1 / (e.P + 1)) * F_raw x ^ (e.p - 1)) ^ (e.P + 1)) x₁]
    exact hEU_raw
  have hpair_eq : e.toGlobal.pairing (F₀, G₀) = C_val := by
    change e.toGlobal.pairing (F₀, G₀) = e.toGlobal.pairing (F_raw, G_raw)
    rw [(Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext₀).1,
      (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext_raw).1]
  have hp0 : 0 < e.p := e.p_pos
  have hq0 : 0 < e.q := e.q_pos
  have hpm : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hqm : 0 < e.q - 1 := sub_pos.mpr e.hq
  have hP0 : 0 < e.P := e.P_pos
  have hQ0 : 0 < e.Q := e.Q_pos
  have hPp : e.P * e.p = e.P + 1 := by unfold BareExponents.P; field_simp [hpm.ne']; ring
  have hQq : e.Q * e.q = e.Q + 1 := by unfold BareExponents.Q; field_simp [hqm.ne']; ring
  have hP_div : e.P / (e.P + 1) = 1 / e.p := by
    rw [← hPp]; field_simp [hP0.ne', hp0.ne']
  have hQ_div : e.Q / (e.Q + 1) = 1 / e.q := by
    rw [← hQq]; field_simp [hQ0.ne', hq0.ne']
  have hPm : (e.p - 1) * e.P = 1 := by unfold BareExponents.P; exact mul_one_div_cancel hpm.ne'
  have hQm : (e.q - 1) * e.Q = 1 := by unfold BareExponents.Q; exact mul_one_div_cancel hqm.ne'
  have hPm1 : (e.p - 1) * (e.P + 1) = e.p := by rw [mul_add, mul_one, hPm]; ring
  have hQm1 : (e.q - 1) * (e.Q + 1) = e.q := by rw [mul_add, mul_one, hQm]; ring
  have hF₀_nn : ∀ᵐ x : Space n, 0 ≤ F₀ x := hFG₀.2.2.1
  have hG₀_nn : ∀ᵐ y : Space n, 0 ≤ G₀ y := hFG₀.2.2.2.1
  have hF₀_inv : ∀ᵐ x : Space n, F₀ x = E_val ^ (-(1 / e.p)) * S.U x ^ e.P := by
    filter_upwards [hU_ae, hF₀_nn] with x hx hnn
    dsimp only [F₀] at hx hnn ⊢
    rw [← hx, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, hPm, rpow_one, one_div_mul_eq_div, hP_div,
      ← mul_assoc, ← rpow_add hE_pos, neg_add_cancel, rpow_zero, one_mul]
  have hG₀_inv : ∀ᵐ y : Space n, G₀ y = E_val ^ (-(1 / e.q)) * S.V y ^ e.Q := by
    filter_upwards [hV_ae, hG₀_nn] with y hy hnn
    dsimp only [G₀] at hy hnn ⊢
    rw [← hy, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, hQm, rpow_one, one_div_mul_eq_div, hQ_div,
      ← mul_assoc, ← rpow_add hE_pos, neg_add_cancel, rpow_zero, one_mul]
  have hU_pow : ∀ᵐ x : Space n, S.U x ^ (e.P + 1) = E_val * F₀ x ^ e.p := by
    filter_upwards [hU_ae, hF₀_nn] with x hx hnn
    dsimp only [F₀] at hx hnn ⊢
    rw [← hx, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, one_div_mul_cancel (by linarith : e.P + 1 ≠ 0),
      rpow_one, hPm1]
  have hV_pow : ∀ᵐ y : Space n, S.V y ^ (e.Q + 1) = E_val * G₀ y ^ e.q := by
    filter_upwards [hV_ae, hG₀_nn] with y hy hnn
    dsimp only [G₀] at hy hnn ⊢
    rw [← hy, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, one_div_mul_cancel (by linarith : e.Q + 1 ≠ 0),
      rpow_one, hQm1]
  have hsys_S : IsBarePotentialSystem e S.U S.V := by
    rw [isBarePotentialSystem_iff_global_solves]
    have hsol_tr : e.toGlobal.solves (fun x => E_val ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1),
        fun y => E_val ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1)) := by
      have hsol_raw' : e.toGlobal.solves (fun x => E_val ^ (1 / (e.P + 1)) * F_raw x ^ (e.p - 1),
          fun y => E_val ^ (1 / (e.Q + 1)) * G_raw y ^ (e.q - 1)) := hsol_raw
      by_cases hw : 0 < e.β + e.γ
      · have hx : x₁ = 0 := hx₁w hw
        subst hx; simpa only [F₀, G₀, add_zero] using hsol_raw'
      · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
        have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
        exact BareBridge.solves_translate_unweighted e.toGlobal hβ hγ hsol_raw' x₁
    exact BareBridge.solves_congr_ae e.toGlobal hsol_tr hU_ae hV_ae
  have hnorm_S : IsCenteredNormalization e S.U S.V F₀ G₀ := by
    refine ⟨fun x y hxy => ⟨S.physU.2.1.1 hxy, S.physV.2.1.1 hxy⟩, ?_⟩
    have hm : (∫ x : Space n, S.U x ^ (e.P + 1)) = E_val := by
      rw [← mass_eq_integral S]; exact hmass_eq
    filter_upwards [hF₀_inv, hG₀_inv] with x hx1 hx2
    rw [hm]
    exact ⟨hx1, hx2⟩
  exact ⟨S, F₀, G₀, hsys_S, hFG₀, hnorm_S,
    lawVariation e S hFG₀ hext₀ hC_pos hE_pos rfl hmass_eq hpair_eq
      hF₀_inv hG₀_inv hU_pow hV_pow⟩

/-! ## Radial saturation and the entire geometric eigenspace -/

private lemma expIsoU_integral {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    (∫ t, (S.expIsoU u) t ∂S.cylMu) = ∫ r, u r ∂S.radMu := by
  have hemb : MeasurableEmbedding Real.exp :=
    Real.continuous_exp.measurable.measurableEmbedding Real.exp_injective
  have hae : (S.expIsoU u : ℝ → ℝ) =ᵐ[S.cylMu] fun t => u (Real.exp t) :=
    Lp.coeFn_compMeasurePreserving u S.mp_expU
  rw [integral_congr_ae hae, S.mp_expU.integral_comp hemb (u : ℝ → ℝ)]

/-- `S.expIsoU` preserves `Riesz.Centered`. -/
private lemma expIsoU_centered_iff {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    Riesz.Centered (S.expIsoU u) ↔ Riesz.Centered u := by
  unfold Riesz.Centered
  rw [expIsoU_integral S u]

/-- Adjoint intertwining `‖(S.cylOp†) (S.expIsoU u)‖ = ‖(S.radOp†) u‖`. -/
private lemma cylOp_adj_expIsoU_norm {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    ‖(S.cylOp†) (S.expIsoU u)‖ = ‖(S.radOp†) u‖ := by
  have hadj : (S.cylOp†) = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]
    exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  rw [hadj]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map]

private lemma fullKernelData {n : ℕ} {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Lp ℝ 2 S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    (Module.finrank ℝ S.linKer = if 0 < e.β + e.γ then 1 else n + 1) ∧
    (0 < e.β + e.γ → S.linKer = ℝ ∙ S.dilationMode) ∧
    (∀ (hb : e.toGlobal.β = 0) (hg : e.toGlobal.γ = 0),
      S.linKer = LinearMap.range (OddReflection.modes (S.unweightedSystem hb hg) S.dilationMode)) := by
  have hbd : ∀ u : Riesz.L2 S.radMu, Riesz.Centered u →
      e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u hu
    have hc : meanZero (S.pullU u) := by
      unfold meanZero
      rw [integral_congr_ae (S.pullU_ae u),
        ← MeasureTheory.integral_map measurable_norm.aemeasurable (Lp.aestronglyMeasurable u)]
      exact hu
    have h := hv (S.pullU u) hc
    rw [← S.pullV_radOp_adj, S.pullV.norm_map, S.pullU.norm_map] at h
    exact h
  have hPQ_pos := mul_pos S.ids.P_pos S.ids.Q_pos
  rcases le_total e.α 2 with ha | ha
  · have hvar := MorseCompactness.radialData_second_variation (S.radialData ha)
      S.ids.P_pos S.ids.Q_pos hbd
    have hm := (MorseCompactness.extremizer_morse_exact (S.radialData ha) S.ids.P_pos
      S.ids.Q_pos e.PQ_gt_one hvar ⟨S.radDilation, S.radDilation_ne_zero,
        S.radDilation_eigen⟩).1
    have hw := fun h => weighted_nondegeneracy_concrete e.toGlobal h ha S hm
    have hz := fun hb hg => hls_nondegeneracy_concrete e.toGlobal hb hg ha S hm
    refine ⟨?_,fun h => (hw h).2.1,fun hb hg => (hz hb hg).2.1⟩
    split
    · exact (hw (by assumption)).2.2
    · exact (hz (by simp; linarith [e.hβ,e.hγ]) (by simp; linarith [e.hβ,e.hγ])).2.2
  · have := S.cylMu_prob
    have := S.cylNu_prob
    have := S.cylMu_nullSingleton
    have := S.cylNu_nullSingleton
    have hle : e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1 := by
      have hnorm_le : ‖S.cylT†‖ ≤ (e.toGlobal.P * e.toGlobal.Q)⁻¹.sqrt := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
        let u_cyl := ((Riesz.Dop S.cylMu)†) v
        obtain ⟨hc_cyl, hn_cyl⟩ := Riesz.lift_centered v
        let u := S.expIsoU.symm u_cyl
        have huc : Riesz.Centered u :=
          (expIsoU_centered_iff S u).mp (by simpa [u] using hc_cyl)
        have htr := Riesz.transfer_norm S.cylLaw S.cylOp_represents hc_cyl
        rw [Riesz.Dop_coisometry] at htr
        have hnorm_eq : ‖(S.cylT†) v‖ = ‖(S.radOp†) u‖ := by
          change ‖((Riesz.conjugate S.cylMu S.cylNu S.cylOp)†) v‖ = ‖(S.radOp†) u‖
          rw [htr, ← cylOp_adj_expIsoU_norm S u]
          simp only [u, LinearIsometryEquiv.apply_symm_apply]
          rfl
        have hu_norm : ‖u‖ = ‖v‖ := by
          dsimp only [u]; rw [S.expIsoU.symm.norm_map, hn_cyl]
        have hsq : ‖(S.cylT†) v‖ ^ 2 ≤ ((e.toGlobal.P * e.toGlobal.Q)⁻¹.sqrt * ‖v‖) ^ 2 := by
          rw [hnorm_eq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hPQ_pos.le), ← hu_norm]
          have hstep := hbd u huc
          rw [inv_mul_eq_div, le_div_iff₀' hPQ_pos]
          exact hstep
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [LinearIsometryEquiv.norm_map] at hnorm_le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [Real.sq_sqrt (inv_nonneg.mpr hPQ_pos.le)] at hsq
      change e.toGlobal.P * e.toGlobal.Q * ‖S.cylT‖ ^ 2 ≤ 1
      exact (mul_le_mul_of_nonneg_left hsq hPQ_pos.le).trans_eq (mul_inv_cancel₀ hPQ_pos.ne')
    have hlt := mul_lt_mul_of_pos_left (S.cyl_gap ha).2.1 hPQ_pos
    have hm := (S.cyl_occurrence ha).resolve_right (not_le.mpr (hlt.trans_le hle))
    have hw := fun h => weighted_nondegeneracy_high_order e.toGlobal h ha S hm
    have hz := fun hb hg => hls_nondegeneracy_high_order e.toGlobal hb hg ha S hm
    refine ⟨?_,fun h => (hw h).2.1,fun hb hg => (hz hb hg).2.1⟩
    split
    · exact (hw (by assumption)).2.2
    · exact (hz (by simp; linarith [e.hβ,e.hγ]) (by simp; linarith [e.hβ,e.hγ])).2.2

private lemma fullKernelRank {n : ℕ} {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Lp ℝ 2 S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    Module.finrank ℝ S.linKer = if 0 < e.β + e.γ then 1 else n + 1 := by
  exact (fullKernelData S hv).1

/-! ## Sharp normal norm

The normal space here is the **left** complement of the constants and all
critical singular vectors. The paired tangent and its orthogonal line
are treated separately in the quadratic form.
-/

section Hilbert

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]

private lemma compact_norm_vector {T : H →L[ℝ] J} (hc : IsCompactOperator T)
    (hp : 0 < ‖T‖) : ∃ v : H, ‖v‖ = 1 ∧ ‖T v‖ = ‖T‖ := by
  have ht : 0 < ‖T†‖ := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨v,hv,h⟩ := Riesz.compact_max (Scout3HS.isCompactOperator_adjoint T hc) ht
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at h
  exact ⟨v,hv,h⟩

private lemma normalGram {C : J →L[ℝ] H} {N : Submodule ℝ H} {σ : ℝ}
    (hl : ∀ x ∈ N, ‖(C†) x‖ ≤ σ * ‖x‖)
    {x : H} (hx : ‖x‖ = 1) (hσ : ‖(C†) x‖ = σ)
    (hg : C ((C†) x) ∈ N) : C ((C†) x) = σ ^ 2 • x := by
  let g := C ((C†) x)
  have h0 : 0 ≤ σ := hσ ▸ norm_nonneg _
  have hi : ⟪g, x⟫_ℝ = σ ^ 2 := by
    dsimp only [g]
    rw [← ContinuousLinearMap.adjoint_inner_right C, real_inner_self_eq_norm_sq, hσ]
  have hg' : ‖g‖ ≤ σ ^ 2 := by
    have h1 : ‖g‖ ^ 2 ≤ ‖(C†) x‖ * ‖(C†) g‖ := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪C ((C†) x), g⟫_ℝ ≤ _
      rw [← ContinuousLinearMap.adjoint_inner_right C]
      exact real_inner_le_norm _ _
    rw [hσ] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hl g hg) h0)
    by_cases h : ‖g‖ = 0
    · rw [h]; exact sq_nonneg _
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg g) (Ne.symm h))
    nlinarith only [h2]
  change g = _
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, real_inner_smul_right, hi, norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), hx, mul_one]
  have hge := (real_inner_le_norm g x)
  rw [hi, hx, mul_one] at hge
  rw [le_antisymm hg' hge]
  ring

end Hilbert

section Spectral

variable {n : ℕ} {e : BareExponents n}

/-- The norm bound from the second variation is saturated only in the
critical eigenspace. The norm below the critical eigenspace is attained
whenever it is positive. -/
private lemma normal_spectrum (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Lp ℝ 2 S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1 : ℝ)) ⊔ S.linKer)ᗮ
    let σ : ℝ := ‖(S.fullOp†).comp N.subtypeL‖
    σ ^ 2 < (e.p - 1) * (e.q - 1) ∧
      (0 < σ → ∃ x ∈ N, ‖x‖ = 1 ∧ ‖(S.fullOp†) x‖ = σ ∧
        S.fullOp ((S.fullOp†) x) = σ ^ 2 • x) := by
  intro N σ
  have hpos : 0 < (e.p - 1) * (e.q - 1) :=
    mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have hnn : 0 ≤ σ := norm_nonneg ((S.fullOp†).comp N.subtypeL)
  rcases hnn.eq_or_lt with h | h
  · exact ⟨by rw [← h]; simpa using hpos, fun hp => (hp.ne h).elim⟩
  have hc : IsCompactOperator ((S.fullOp†).comp N.subtypeL) :=
    (Scout3HS.isCompactOperator_adjoint S.fullOp (fullCompact S)).comp_clm N.subtypeL
  obtain ⟨v, hv₁, hvσ⟩ := compact_norm_vector hc h
  let x := (v : Lp ℝ 2 S.probU)
  have hx : x ∈ N := v.property
  have hnorm : ‖x‖ = 1 := hv₁
  have hσ : ‖(S.fullOp†) x‖ = σ := hvσ
  have ho : ∀ z ∈ (ℝ ∙ Lp.const 2 S.probU (1 : ℝ)) ⊔ S.linKer, ⟪x,z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx
  have hm : ⟪x, Lp.const 2 S.probU (1 : ℝ)⟫_ℝ = 0 :=
    ho _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hz : meanZero x := (inner_const_one x).symm.trans hm
  have hg : S.fullOp ((S.fullOp†) x) ∈ N := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro z hz'
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz'
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [inner_add_right, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
      full_col, ContinuousLinearMap.adjoint_inner_left, full_row, hm, mul_zero, zero_add,
      ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    have hb' := ho _ (Submodule.mem_sup_right hb)
    have he := congrArg (fun w => ⟪x,w⟫_ℝ) (S.mem_linKer_iff.mp hb)
    rw [real_inner_smul_right, hb'] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_pos S.ids.P_pos S.ids.Q_pos).ne'
  have heig := normalGram (C := S.fullOp)
    (N := N) (σ := σ) (fun w hw => ((S.fullOp†).comp N.subtypeL).le_opNorm ⟨w,hw⟩)
    hnorm hσ hg
  refine ⟨?_, fun _ => ⟨x, hx, hnorm, hσ, heig⟩⟩
  have hbound := hv x hz
  rw [hσ, hnorm, one_pow] at hbound
  have hstrict : e.P * e.Q * σ ^ 2 < 1 := by
    refine lt_of_le_of_ne hbound fun heq => ?_
    have hker : x ∈ S.linKer := by
      rw [S.mem_linKer_iff, heig, smul_smul]
      change x = (e.P * e.Q * σ ^ 2) • x
      rw [heq, one_smul]
    have hz' := ho x (Submodule.mem_sup_right hker)
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow] at hz'
    exact one_ne_zero hz'
  unfold BareExponents.P BareExponents.Q at hstrict
  rw [one_div_mul_one_div, one_div, inv_mul_eq_div, div_lt_one hpos] at hstrict
  exact hstrict

private lemma critical_lt_one (e : BareExponents n) :
    √((e.p - 1) * (e.q - 1)) < 1 := by
  have h := e.PQ_gt_one
  unfold BareExponents.P BareExponents.Q at h
  rw [one_div_mul_one_div, one_lt_div (mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq))] at h
  exact (Real.sqrt_lt' zero_lt_one).mpr (by rwa [one_pow])

/-- The degree-two entry on the conformal diagonal need not give the
minimum. This compares the explicit scalar and Funk–Hecke expressions. -/
theorem concentration_strict_example :
    let e := liebDiagonalExponents 4 (by decide) 3 (by norm_num) (by norm_num)
    let σ := (ascPochhammer ℝ 2).eval ((4 - e.α) / 2) /
      (ascPochhammer ℝ 2).eval ((4 + e.α) / 2)
    let d := 2 * (e.p - 1) / e.p ^ 2
    let κ := min 1 (e.p - 1) / e.p
    σ = 1 / 21 ∧ κ = 1 / 8 ∧ d - 2 * σ / e.p ^ 2 = 7 / 48 ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
        κ < d * x ^ 2 + d * y ^ 2 - 4 * σ / e.p ^ 2 * x * y := by
  norm_num [liebDiagonalExponents, ascPochhammer_succ_eval, min_def]
  intro x y hxy
  nlinarith [sq_nonneg (x - y)]

end Spectral

/-! ## A localized estimate for competing extremizers

On a small set A, duality against the Euler equations controls the
change of the square roots by the product of a restricted and a full
Lp norm. The exponent gain in this estimate is strict for p < 2,
including when the other exponent exceeds two.
-/

section Concentration

variable {n : ℕ} {e : BareExponents n}

private theorem half_square {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a ^ (p/2)) ^ 2 = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha, div_mul_cancel₀ _ two_ne_zero]

private theorem scalar_gap {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    kappa p * (a^(p/2)-1)^2 ≤ a^p / p + (1-1/p) - a ∧
    a^p / p + (1-1/p) - a ≤ (a^(p/2)-1)^2 := by
  have hp' := zero_lt_one.trans hp
  have h := positive_cost hp (Real.rpow_nonneg ha (p/2))
  unfold cost Stability.displacement at h
  rw [half_square ha, ← Real.rpow_mul ha, show p/2*(2/p) = 1 by field_simp,
    Real.rpow_one, one_mul, mul_one] at h
  have he : (a^(p/2)-1)^2 = 1 + a^p - 2*a^(p/2) := by
    rw [← half_square ha p]; ring
  rw [he]
  exact ⟨h.1, h.2.trans (mul_le_of_le_one_left (he ▸ sq_nonneg (a^(p/2)-1))
    (sub_le_self _ (kappa_pos hp).le))⟩
private def distanceTerm (p : ℝ) (a A : ℝ) := ‖mazur p a - mazur p A‖^2
private theorem distanceTerm_ratio {a A p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hA : 0 < A) :
    distanceTerm p a A = A^p * ((a/A)^(p/2)-1)^2 := by
  unfold distanceTerm
  rw [mazur_nonnegative ha hp, mazur_nonnegative hA.le hp, Real.norm_eq_abs, sq_abs,
    Real.div_rpow ha hA.le, ← half_square hA.le p]
  have h := Real.rpow_pos_of_pos hA (p/2)
  field_simp
private theorem distanceTerm_int {p : ℝ} (hp : 0 < p) {f g : Space n → ℝ}
    (hf : UnitLp volume p f) (hg : UnitLp volume p g) :
    Integrable (fun x => distanceTerm p (f x) (g x)) := by
  have hm := (radial_mem hp two_pos hf.1).sub (radial_mem hp two_pos hg.1)
  simpa only [Pi.sub_apply, Real.rpow_two, distanceTerm, mazur] using moment_int two_pos hm
private theorem slot_pointwise {p a A : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hA : 0 < A) :
    kappa p * distanceTerm p a A ≤ |a|^p / p + (1-1/p) * |A|^p - a * A^(p-1) ∧
    |a|^p / p + (1-1/p) * |A|^p - a * A^(p-1) ≤ distanceTerm p a A := by
  have hA' := Real.rpow_pos_of_pos hA p
  have hs := scalar_gap hp (div_nonneg ha hA.le)
  rw [distanceTerm_ratio (zero_lt_one.trans hp) ha hA, abs_of_nonneg ha, abs_of_pos hA,
    Real.rpow_sub_one hA.ne']
  have he : a^p / p + (1-1/p) * A^p - a * (A^p/A) =
      A^p * ((a/A)^p / p + (1-1/p) - a/A) := by
    rw [Real.div_rpow ha hA.le p]
    have hp' := zero_lt_one.trans hp
    field_simp
  rw [he, mul_left_comm (kappa p)]
  exact ⟨mul_le_mul_of_nonneg_left hs.1 hA'.le, mul_le_mul_of_nonneg_left hs.2 hA'.le⟩

private lemma monotone_gap {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    kappa p * distanceTerm p a b ≤ (a-b)*(a^(p-1) - b^(p-1)) := by
  have h1 := (slot_pointwise hp ha.le hb).1
  have h2 := (slot_pointwise hp hb.le ha).1
  have he : distanceTerm p b a = distanceTerm p a b := by
    unfold distanceTerm
    rw [norm_sub_rev]
  rw [he, abs_of_pos ha, abs_of_pos hb] at h2
  rw [abs_of_pos ha, abs_of_pos hb] at h1
  have hx : a^(p-1)*a = a^p := by rw [← rpow_add_one ha.ne', sub_add_cancel]
  have hy : b^(p-1)*b = b^p := by rw [← rpow_add_one hb.ne', sub_add_cancel]
  have hz : 0 ≤ kappa p * distanceTerm p a b :=
    mul_nonneg (kappa_pos hp).le (sq_nonneg _)
  simp only [div_eq_mul_inv] at h1 h2
  linarith only [h1,h2,hx,hy,hz]

private lemma extSlots {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    UnitLp volume e.p F ∧ UnitLp volume e.q G :=
  SmoothDependence.unit_slots ((isBareExtremal_iff_global_extremal e F G).mp h).1

private lemma restricted_change {F G H K : Space n → ℝ} (hf : IsBareExtremal e F G)
    (hh : IsBareExtremal e H K) {A : Set (Space n)} (hA : MeasurableSet A) :
    kappa e.p * (∫ x in A, distanceTerm e.p (H x) (F x)) ≤
      powerNorm volume e.p (A.indicator (H - F)) * powerNorm volume e.q (K - G) := by
  let w := A.indicator (H - F)
  obtain ⟨hf₁,hg₁⟩ := extSlots hf
  obtain ⟨hh₁,hk₁⟩ := extSlots hh
  have hm : MemLp w (ENNReal.ofReal e.p) volume := (hh₁.1.sub hf₁.1).indicator hA
  have hd := hk₁.1.sub hg₁.1
  have hi := e.toGlobal.pairing_integrable hm hd
  have hc := sharpSWConstant_toReal_pos e
  apply le_of_mul_le_mul_left _ hc
  calc
    _ ≤ swFunctional n e.α e.β e.γ w (K-G) := by
      rw [swFunctional_eq_global_pairing, ← integral_indicator hA, ← integral_const_mul,
        ← integral_const_mul]
      apply integral_mono_ae ((((distanceTerm_int e.p_pos hh₁ hf₁).indicator hA).const_mul
        (kappa e.p)).const_mul _) hi
      obtain ⟨_, _, hsw⟩ := e.toGlobal.steinWeiss
      obtain ⟨hfpos, hEL, _⟩ := bareExtremal_euler_equations e hf
      obtain ⟨hhpos, hEL', _⟩ := bareExtremal_euler_equations e hh
      filter_upwards [hfpos, hhpos, hEL, hEL', (hsw hk₁.1).1, (hsw hg₁.1).1]
        with x hxf hxh hfx hhx hkx hgx
      dsimp only [w, BareExponents.toGlobal_β, BareExponents.toGlobal_γ]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.sub_apply]
        have he : e.toGlobal.potential e.β e.γ (K-G) x =
            e.toGlobal.potential e.β e.γ K x - e.toGlobal.potential e.β e.γ G x := by
          unfold Exponents.potential
          simp_rw [Pi.sub_apply, mul_sub]
          simp only [BareExponents.toGlobal_γ] at hkx hgx
          rw [integral_sub hkx hgx, mul_sub]
        rw [he, hhx, hfx, ← mul_sub, mul_left_comm (H x - F x)]
        exact mul_le_mul_of_nonneg_left (monotone_gap e.hp hxh.1 hxf.1) hc.le
      · simp [hx]
    _ ≤ (sharpSWConstant e).toReal *
        (powerNorm volume e.p w * powerNorm volume e.q (K-G)) := by
      have hs := ((BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.1 w (K-G) hm hd).2
      have hh' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (sharpSWConstant_lt_top e).ne hm.2.ne)
          hd.2.ne) hs
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), mul_assoc] at hh'
      refine (le_abs_self _).trans (hh'.trans_eq ?_)
      rw [hm.eLpNorm_eq_integral_rpow_norm (by exact (ENNReal.ofReal_pos.mpr e.p_pos).ne')
        ENNReal.ofReal_ne_top, hd.eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_pos.mpr e.q_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal e.p_pos.le, ENNReal.toReal_ofReal e.q_pos.le,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      simp only [powerNorm, moment, one_div]

private lemma change_pt {a b p : ℝ} (hp : 0 < p) (hx : 0 ≤ b) (hy : 0 ≤ a) :
    ‖a-b‖ ^ p ≤ 2 * distanceTerm p a b + 3 * ‖b‖ ^ p := by
  rw [Real.norm_of_nonneg hx, Real.norm_eq_abs,
    distanceTerm, mazur_nonnegative hy hp, mazur_nonnegative hx hp, Real.norm_eq_abs, sq_abs]
  have hb : |a - b| ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow (by linarith)
        (by linarith) hp.le)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_add_of_le_of_nonneg (Real.rpow_le_rpow (by linarith)
        (by linarith) hp.le) (by positivity)
  apply hb.trans
  linarith only [half_square hx p, half_square hy p,
    sq_nonneg (a ^ (p / 2) - 2 * b ^ (p / 2))]

private lemma change_moment {F G H K : Space n → ℝ} (hf : IsBareExtremal e F G)
    (hh : IsBareExtremal e H K) {A : Set (Space n)} (hA : MeasurableSet A) :
    moment volume e.p (A.indicator (H - F)) ≤
      2 * mazurDistSq volume e.p H F + 3 * ∫ x in A, ‖F x‖ ^ e.p := by
  obtain ⟨hf₁,_⟩ := extSlots hf
  obtain ⟨hh₁,_⟩ := extSlots hh
  have he : moment volume e.p (A.indicator (H - F)) = ∫ x in A, ‖H x - F x‖ ^ e.p := by
    rw [← integral_indicator hA, moment]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only
      by_cases ha : x ∈ A
      · rw [indicator_of_mem ha, indicator_of_mem ha, Pi.sub_apply]
      · simp [ha, Real.zero_rpow e.p_pos.ne'])
  rw [he]
  have hD := distanceTerm_int e.p_pos hh₁ hf₁
  have hF := moment_int e.p_pos hf₁.1
  have ht := setIntegral_le_integral (s := A) hD (ae_of_all _ fun _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ht zero_le_two)
    (le_refl (3 * ∫ x in A, ‖F x‖ ^ e.p)))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hD.integrableOn.const_mul 2) (hF.integrableOn.const_mul 3)]
  have hsub : Integrable (fun x => ‖H x - F x‖ ^ e.p) volume :=
    moment_int e.p_pos (hh₁.1.sub hf₁.1)
  exact integral_mono_ae hsub.integrableOn
    ((hD.integrableOn.const_mul 2).add (hF.integrableOn.const_mul 3))
    (ae_restrict_of_ae ((hf.2.2.1.and hh.2.2.1).mono fun _ hx =>
      change_pt e.p_pos hx.1 hx.2))

private lemma change_small (hp : e.p < 2) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {F G H K : Space n → ℝ} (_ : IsBareExtremal e F G)
      (_ : IsBareExtremal e H K) {A : Set (Space n)}, MeasurableSet A →
      (∫ x in A, ‖F x‖ ^ e.p) = t →
      mazurDistSq volume e.p H F ≤ B * t → mazurDistSq volume e.q K G ≤ B * t →
      (∫ x in A, distanceTerm e.p (H x) (F x)) ≤ η * t := by
  let r := max 2 e.q
  have hr : 0 < r := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hp0 := e.p_pos
  have hgain : 0 < 1 / e.p + 1 / r - 1 := by
    unfold r
    rcases le_total 2 e.q with h|h
    · rw [max_eq_right h]; exact sub_pos.mpr e.inv_p_add_inv_q_gt_one
    · rw [max_eq_left h]
      linarith [one_div_lt_one_div_of_lt hp0 hp]
  let C := comparison 2 e.q
  have hc : 0 < C := comparison_pos two_pos e.q_pos
  let M := (2 * B + 3) ^ (1 / e.p) * (C * B) ^ (1 / r)
  have hlim : Tendsto (fun t : ℝ => M * t ^ (1 / e.p + 1 / r - 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h₀.rpow_const_nhds_zero hgain).const_mul M
  filter_upwards [self_mem_nhdsWithin, hlim.eventually
    (gt_mem_nhds (mul_pos (kappa_pos e.hp) hη))] with t ht h
  change 0 < t at ht
  intro F G H K hf hh A hA ha hb hd
  have hm := change_moment hf hh hA
  rw [ha] at hm
  have hw : powerNorm volume e.p (A.indicator (H - F)) ≤
      ((2 * B + 3) * t) ^ (1 / e.p) :=
    Real.rpow_le_rpow (moment_nonneg ..) (by linarith) (by positivity)
  have hk := (extSlots hh).2
  have hg := (extSlots hf).2
  have hq := (Stability.mazur_two_sided e.hq hk.1 hg.1 hk.2 hg.2).1
  have hq' : powerNorm volume e.q (K-G) ^ r ≤ C * B * t := by
    rw [mul_assoc]
    exact hq.trans (mul_le_mul_of_nonneg_left hd hc.le)
  have hv : powerNorm volume e.q (K-G) ≤ (C * B * t) ^ (1 / r) := by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Real.rpow_nonneg (moment_nonneg ..) _) _) hq' (inv_pos.mpr hr).le
    rwa [Real.rpow_rpow_inv (Real.rpow_nonneg (moment_nonneg ..) _) hr.ne', ← one_div] at h1
  apply le_of_mul_le_mul_left _ (kappa_pos e.hp)
  refine (restricted_change hf hh hA).trans ((mul_le_mul hw hv
    (Real.rpow_nonneg (moment_nonneg ..) _) (by positivity)).trans ?_)
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2 * B + 3) ht.le,
    Real.mul_rpow (mul_pos hc hB).le ht.le, mul_mul_mul_comm, ← Real.rpow_add ht]
  have ht' : M * t ^ (1 / e.p + 1 / r - 1) < kappa e.p * η := h
  have hfin := mul_le_mul_of_nonneg_right ht'.le ht.le
  rw [mul_assoc M, ← Real.rpow_add_one ht.ne', sub_add_cancel, mul_assoc (kappa e.p)] at hfin
  exact hfin

/-- The factor on the complement. The step is exactly u on A. -/
private def outside (p u t : ℝ) : ℝ :=
  ((1 - t * |u| ^ p) / (1 - t)) ^ (1 / p)

private def spikeCost (p u : ℝ) := |u| ^ p / p + (1 - 1 / p) - u
private def spikeSq (p u : ℝ) := (mazur p u - 1) ^ 2

private lemma outside_limits {p : ℝ} (u : ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < outside p u t ∧ t < 1 ∧
      0 < 1 - t * |u| ^ p) ∧
    Tendsto (fun t => (1 - (u * t + outside p u t * (1-t))) / t)
      (𝓝[>] 0) (𝓝 (spikeCost p u)) ∧
    Tendsto (fun t => (outside p u t ^ (p / 2) - 1) ^ 2 * (1 - t) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have hn : HasDerivAt (fun t => 1 - t * |u| ^ p) (-(|u| ^ p)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (|u| ^ p)).const_sub 1
  have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hq : HasDerivAt (fun t => (1 - t * |u| ^ p) / (1-t)) (1 - |u| ^ p) 0 := by
    refine (hn.div hd (by norm_num)).congr_deriv ?_
    norm_num
    ring
  have hv : HasDerivAt (outside p u) ((1 - |u| ^ p) * (1 / p)) 0 := by
    refine (hq.rpow_const (p := 1/p) (Or.inl (by norm_num))).congr_deriv ?_
    simp
  have hzero : outside p u 0 = 1 := by simp [outside]
  have hlin : HasDerivAt (fun t => u * t) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul u
  have hcost : HasDerivAt (fun t => 1 - (u * t + outside p u t * (1-t)))
      (spikeCost p u) 0 := by
    refine ((hlin.add (hv.mul hd)).const_sub 1).congr_deriv ?_
    rw [hzero]
    unfold spikeCost
    ring
  have hm := (hv.rpow_const (p := p / 2) (Or.inl (by rw [hzero]; norm_num))).sub_const 1
  have hz : HasDerivAt (fun t => (outside p u t ^ (p / 2) - 1) ^ 2 * (1 - t)) 0 0 := by
    refine ((hm.pow 2).mul hd).congr_deriv ?_
    simp [hzero]
  have hi : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ h => ne_of_gt h
  refine ⟨?_,?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hn.continuousAt.eventually (lt_mem_nhds (show 0 < 1 - 0 * |u| ^ p by simp))),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with t ht h1
    exact ⟨Real.rpow_pos_of_pos (div_pos ht (sub_pos.mpr h1)) _,h1,ht⟩
  · refine ((hasDerivAt_iff_tendsto_slope.mp hcost).mono_left hi).congr fun t => ?_
    simp [slope_def_field, hzero]
  · refine ((hasDerivAt_iff_tendsto_slope.mp hz).mono_left hi).congr fun t => ?_
    simp [slope_def_field, hzero]

private lemma small_mass {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∃ (A : Set (Space n)) (t : ℝ), MeasurableSet A ∧ 0 < t ∧
      (∫ x in A, ‖F x‖ ^ e.p) = t ∧ P t := by
  have : NeZero n := ⟨e.nat_dim_pos.ne'⟩
  let A (j : ℕ) : Set (Space n) := {x | (j:ℝ) < ‖x‖}
  have ha : ∀ j, IsOpen (A j) := fun _ => isOpen_lt continuous_const continuous_norm
  let w := fun x => ‖F x‖ ^ e.p
  have hw : Integrable w := moment_int e.p_pos (extSlots hf).1.1
  have hw0 : ∀ x, 0 ≤ w x := fun _ => by unfold w; positivity
  have ht : Tendsto (fun j => ∫ x in A j, w x) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simp_rw [← integral_indicator (ha _).measurableSet]
      have he : Tendsto (fun j => ∫ x, (A j).indicator w x)
          atTop (𝓝 (∫ _ : Space n, (0 : ℝ))) := by
        apply tendsto_integral_of_dominated_convergence w
          (fun j => (hw.indicator (ha j).measurableSet).1) hw
        · intro j
          exact .of_forall fun x => by
            by_cases hx : x ∈ A j <;> simp [hx, hw0, Real.norm_of_nonneg (hw0 x)]
        · refine .of_forall fun x => tendsto_atTop_of_eventually_const
            (i₀ := ⌈‖x‖⌉₊) (fun j hj => ?_)
          exact indicator_of_notMem
            (show x ∉ A j from not_lt.mpr (Nat.ceil_le.mp hj)) _
      simpa using he
    · refine .of_forall fun j => ?_
      obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ (Space n) (j : ℝ)
      have hpos := (ha j).measure_pos (volume : Measure (Space n)) ⟨x,hx⟩
      have hp : ∀ᵐ y ∂volume.restrict (A j), 0 < w y := ae_restrict_of_ae
        ((bareExtremal_euler_equations e hf).1.mono fun y hy =>
          Real.rpow_pos_of_pos (norm_pos_iff.mpr hy.1.ne') _)
      change 0 < ∫ x in A j, w x
      refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hw.integrableOn).mpr ?_
      have he : Function.support w =ᵐ[volume.restrict (A j)] univ :=
        hp.mono fun y hy => propext ⟨fun _ => mem_univ y, fun _ => hy.ne'⟩
      rw [measure_congr he, Measure.restrict_apply_univ]
      exact hpos
  obtain ⟨j,hj,hj'⟩ := (ht.eventually ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and h)).exists
  exact ⟨A j, _, (ha j).measurableSet, hj, rfl, hj'⟩

private def step (A : Set (Space n)) (F : Space n → ℝ) (u v : ℝ) : Space n → ℝ :=
  A.indicator (fun x => u * F x) + Aᶜ.indicator (fun x => v * F x)

private lemma step_eq {A : Set (Space n)} {x : Space n} (F : Space n → ℝ) (u v : ℝ)
    (h : x ∈ A) : step A F u v x = u * F x := by simp [step, h]

private lemma step_eq' {A : Set (Space n)} {x : Space n} (F : Space n → ℝ) (u v : ℝ)
    (h : x ∉ A) : step A F u v x = v * F x := by simp [step, h]

private lemma step_integral {p t u v : ℝ} (hp : 0 < p)
    {A : Set (Space n)} (hA : MeasurableSet A)
    {F : Space n → ℝ} (hf : UnitLp volume p F) (hpF : ∀ᵐ x, 0 < F x)
    (ha : (∫ x in A, ‖F x‖ ^ p) = t)
    {w : Space n → ℝ} (he : ∀ᵐ x, 0 < F x →
      (x ∈ A → w x = u * ‖F x‖ ^ p) ∧ (x ∉ A → w x = v * ‖F x‖ ^ p)) :
    (∫ x, w x) = u * t + v * (1 - t) := by
  classical
  have hw := moment_int hp hf.1
  have hwe : w =ᵐ[volume] A.piecewise (fun x => u * ‖F x‖ ^ p) (fun x => v * ‖F x‖ ^ p) := by
    filter_upwards [hpF, he] with x hx hex
    by_cases hm : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hm]; exact (hex hx).1 hm
    · rw [piecewise_eq_of_notMem _ _ _ hm]; exact (hex hx).2 hm
  have h1 : (∫ x, ‖F x‖ ^ p) = 1 := hf.2
  rw [integral_congr_ae hwe, integral_piecewise hA (hw.const_mul u).integrableOn
    (hw.const_mul v).integrableOn, integral_const_mul, integral_const_mul,
    setIntegral_compl hA hw, h1, ha]

private lemma step_point {p : ℝ} (hp : 0 < p) (u : ℝ) {a : ℝ} (ha : 0 < a) :
    distanceTerm p (u * a) a = spikeSq p u * ‖a‖ ^ p := by
  have hmu : mazur p (u * a) = mazur p u * mazur p a := by
    simp only [mazur, radial, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      smul_eq_mul]
    ring
  rw [distanceTerm, hmu, ← sub_one_mul, norm_mul, mul_pow, mazur_nonnegative ha.le hp,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), half_square ha.le,
    Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg ha.le]
  rfl

set_option maxHeartbeats 490000 in
private lemma step_unit {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    {A : Set (Space n)} (hA : MeasurableSet A) {t u : ℝ}
    (ha : (∫ x in A, ‖F x‖ ^ e.p) = t)
    (hs : 0 < outside e.p u t ∧ t < 1 ∧ 0 < 1 - t * |u| ^ e.p) :
    let v := outside e.p u t
    let f := step A F u v
    UnitLp volume e.p f ∧
    bianchiEgnellDeficit e f G ≤ 1 - (u * t + v * (1-t)) ∧
    mazurDistSq volume e.p f F =
      spikeSq e.p u * t + (v ^ (e.p / 2) - 1) ^ 2 * (1 - t) ∧
    (∫ x in A, distanceTerm e.p (f x) (F x)) = spikeSq e.p u * t ∧
    (∫ x in Aᶜ, ‖f x‖ ^ e.p) = 1 - t * |u| ^ e.p := by
  intro v f
  obtain ⟨hF,hG⟩ := extSlots hf
  obtain ⟨hpos,hel,_⟩ := bareExtremal_euler_equations e hf
  have hpF : ∀ᵐ x, 0 < F x := hpos.mono fun _ hx => hx.1
  have hv : 0 < v := hs.1
  have hvp : ‖v‖ ^ e.p * (1 - t) = 1 - t * |u| ^ e.p := by
    rw [Real.norm_of_nonneg hv.le]
    unfold v outside
    rw [one_div, Real.rpow_inv_rpow (div_pos hs.2.2 (sub_pos.mpr hs.2.1)).le e.p_pos.ne',
      div_mul_cancel₀ _ (sub_pos.mpr hs.2.1).ne']
  have hm : MemLp f (ENNReal.ofReal e.p) volume :=
    ((hF.1.const_mul u).indicator hA).add ((hF.1.const_mul v).indicator hA.compl)
  have hnorm : moment volume e.p f = 1 := by
    unfold moment
    rw [step_integral e.p_pos hA hF hpF ha (u := ‖u‖ ^ e.p) (v := ‖v‖ ^ e.p) ?_,
      hvp, Real.norm_eq_abs]
    · ring
    · refine .of_forall fun x _ => ⟨fun hx => ?_,fun hx => ?_⟩
      · rw [show f x = _ from step_eq F u v hx, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      · rw [show f x = _ from step_eq' F u v hx, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine ⟨⟨hm, hnorm⟩, ?_, ?_, ?_, ?_⟩
  · let C := (sharpSWConstant e).toReal
    have hc : 0 < C := sharpSWConstant_toReal_pos e
    have he : swFunctional n e.α e.β e.γ f G = C * (u * t + v * (1-t)) := by
      rw [swFunctional_eq_global_pairing, Exponents.pairing, mul_add, ← mul_assoc,
        ← mul_assoc C v]
      refine step_integral e.p_pos hA hF hpF ha ?_
      filter_upwards [hel] with x hx
      intro hFpos
      dsimp only [BareExponents.toGlobal_β,BareExponents.toGlobal_γ]
      have hx' : F x ^ (e.p - 1) * F x = F x ^ e.p := by
        rw [← rpow_add_one hFpos.ne', sub_add_cancel]
      rw [hx, Real.norm_of_nonneg hFpos.le, ← hx']
      constructor <;> intro h
      · rw [show f x = _ from step_eq F u v h]
        unfold C; ring
      · rw [show f x = _ from step_eq' F u v h]
        unfold C; ring
    rw [bianchiEgnellDeficit, he]
    exact sub_le_sub_left ((le_div_iff₀' hc).mpr (le_abs_self _)) _
  · have he : spikeSq e.p v = (v ^ (e.p / 2) - 1) ^ 2 := by
      rw [spikeSq, mazur_nonnegative hv.le e.p_pos]
    rw [← he]
    change (∫ x, distanceTerm e.p (f x) (F x)) = _
    refine step_integral e.p_pos hA hF hpF ha ?_
    refine .of_forall fun x hx => ⟨fun h => ?_,fun h => ?_⟩
    · rw [show f x = _ from step_eq F u v h, step_point e.p_pos _ hx]
    · rw [show f x = _ from step_eq' F u v h, step_point e.p_pos _ hx]
  · rw [← ha, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hpF, ae_restrict_mem hA] with x hx hm'
    rw [show f x = _ from step_eq F u v hm', step_point e.p_pos _ hx]
  · have h1 : (∫ x, ‖F x‖ ^ e.p) = 1 := hF.2
    rw [← hvp, ← h1, ← ha, ← setIntegral_compl hA (moment_int e.p_pos hF.1),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hA.compl] with x hx
    rw [show f x = _ from step_eq' F u v (show x ∉ A from hx), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

private lemma sq_split {r : ℝ} (hr : 1 < r) (x y z : ℝ) :
    ‖x-z‖ ^ 2 ≤ r * ‖x-y‖ ^ 2 + (1 + 1/(r-1)) * ‖y-z‖ ^ 2 := by
  simp only [Real.norm_eq_abs,sq_abs]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  have h : (r-1) * (1 + 1/(r-1)) = r := by field_simp [(sub_pos.mpr hr).ne']; ring
  rw [mul_add (r-1), ← mul_assoc (r-1) (1 + _), h]
  linarith only [sq_nonneg ((r-1)*(x-y) - (y-z))]

private lemma mazur_triangle {p r : ℝ} (hp : 0 < p) (hr : 1 < r)
    {f g h : Space n → ℝ} (hf : UnitLp volume p f) (hg : UnitLp volume p g)
    (hh : UnitLp volume p h) (A : Set (Space n)) :
    (∫ x in A, distanceTerm p (f x) (h x)) ≤
      r * mazurDistSq volume p f g +
      (1 + 1/(r-1)) * ∫ x in A, distanceTerm p (g x) (h x) := by
  have hii := distanceTerm_int hp hf hg
  have hij := distanceTerm_int hp hg hh
  have hl := setIntegral_le_integral (s := A) hii (ae_of_all _ fun _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hl
    (zero_lt_one.trans hr).le) (le_refl ((1 + 1/(r-1)) * ∫ x in A, distanceTerm p (g x) (h x))))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hii.integrableOn.const_mul _) (hij.integrableOn.const_mul _)]
  apply integral_mono_ae (distanceTerm_int hp hf hh).integrableOn
    ((hii.integrableOn.const_mul _).add (hij.integrableOn.const_mul _))
  exact .of_forall fun x => sq_split hr _ _ _

private lemma mazur_comm (p : ℝ) (f g : Space n → ℝ) :
    mazurDistSq volume p f g = mazurDistSq volume p g f := by
  unfold mazurDistSq
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [norm_sub_rev])

private lemma mazur_triangle_global {p : ℝ} (hp : 0 < p)
    {f g h : Space n → ℝ} (hf : UnitLp volume p f) (hg : UnitLp volume p g)
    (hh : UnitLp volume p h) :
    mazurDistSq volume p f h ≤ 2 * mazurDistSq volume p f g + 2 * mazurDistSq volume p g h := by
  have h₁ := mazur_triangle hp (r := 2) (by norm_num) hf hg hh univ
  rw [setIntegral_univ, setIntegral_univ, show (1:ℝ) + 1/(2-1) = 2 by norm_num] at h₁
  exact h₁

private lemma far_sign {p : ℝ} (hp : 0 < p)
    {f H : Space n → ℝ} (hf : UnitLp volume p f) (hh : UnitLp volume p H)
    (hH : ∀ᵐ x, 0 ≤ H x) {A : Set (Space n)}
    (hf0 : ∀ᵐ x ∂volume.restrict A, 0 ≤ f x) :
    (∫ x in A, ‖f x‖ ^ p) ≤ mazurDistSq volume p f (fun x => -H x) := by
  have hmem : MemLp (fun x => -H x) (ENNReal.ofReal p) volume := hh.1.neg
  have hu : UnitLp volume p (fun x => -H x) :=
    ⟨hmem, by simpa [moment] using hh.2⟩
  have hi := distanceTerm_int hp hf hu
  refine le_trans ?_ (setIntegral_le_integral (s := A) hi (ae_of_all _ fun _ => sq_nonneg _))
  apply integral_mono_ae (moment_int hp hf.1).integrableOn hi.integrableOn
  filter_upwards [hf0, ae_restrict_of_ae hH] with x hx hy
  have hneg : mazur p (-H x) = -mazur p (H x) := by simp [mazur, radial]
  rw [distanceTerm, hneg, mazur_nonnegative hx hp, mazur_nonnegative hy hp,
    Real.norm_of_nonneg hx, Real.norm_eq_abs, sq_abs, ← half_square hx p]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx _) (by
    linarith [Real.rpow_nonneg hy (p/2)]) 2

private lemma nonempty_signed (e : BareExponents n) (f g : Space n → ℝ) :
    {d : ℝ | ∃ (F G : Space n → ℝ) (a b : ℝ), IsBareExtremal e F G ∧
      a ∈ ({-1,1} : Set ℝ) ∧ b ∈ ({-1,1} : Set ℝ) ∧
      d = mazurDistSq volume e.p f (fun x => a * F x) +
          mazurDistSq volume e.q g (fun y => b * G y)}.Nonempty := by
  obtain ⟨F,G,h,_,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  exact ⟨_, F,G,1,1,h,by simp,by simp,rfl⟩

private lemma signed_le {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    (f g : Space n → ℝ) {a b : ℝ} (ha : a ∈ ({-1,1} : Set ℝ)) (hb : b ∈ ({-1,1} : Set ℝ)) :
    signedRealMazurDistSq e f g ≤ mazurDistSq volume e.p f (fun x => a * F x) +
      mazurDistSq volume e.q g (fun y => b * G y) := by
  unfold signedRealMazurDistSq
  refine csInf_le ?_ ⟨F,G,a,b,hf,ha,hb,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
  exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)

private lemma signed_le_bare (e : BareExponents n) (f g : Space n → ℝ) :
    signedRealMazurDistSq e f g ≤ bareMazurDistSq e f g := by
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  apply (SmoothDependence.mazur_glb _ _).2
  rintro _ ⟨⟨F,G⟩,h,rfl⟩
  have he := (isBareExtremal_iff_global_extremal e F G).mpr h
  have h' := signed_le he f g (a := 1) (b := 1) (by simp) (by simp)
  simp only [one_mul] at h'
  exact h'

private lemma bare_le {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    (f g : Space n → ℝ) :
    bareMazurDistSq e f g ≤ mazurDistSq volume e.p f F + mazurDistSq volume e.q g G := by
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  exact (SmoothDependence.mazur_glb e.toGlobal (f,g)).1
    ⟨(F,G),(isBareExtremal_iff_global_extremal e F G).mp hf,rfl⟩

/- A scalar test measured against the entire signed optimizer set.
The lower estimate uses the full-space Euler identity, with no assertion
that the original optimizer is a nearest point. -/
set_option maxHeartbeats 600000 in
private lemma spike_distance {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    (hp : e.p < 2) {u L : ℝ} (hL : 0 < L) (hLu : L < spikeSq e.p u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ A : Set (Space n), MeasurableSet A →
      (∫ x in A, ‖F x‖ ^ e.p) = t →
      let v := outside e.p u t
      let f := step A F u v
      0 < v ∧ UnitLp volume e.p f ∧
      bianchiEgnellDeficit e f G ≤ 1 - (u * t + v * (1-t)) ∧
      L * t ≤ signedRealMazurDistSq e f G ∧
      bareMazurDistSq e f G ≤ (spikeSq e.p u + 1) * t := by
  let D := spikeSq e.p u
  have hD : 0 < D := hL.trans hLu
  obtain ⟨r,hr,hr'⟩ := exists_between ((one_lt_div hL).mpr hLu)
  have hgap : r * L < D := (lt_div_iff₀ hL).mp hr'
  let b := 1 + 1/(r-1)
  have hb : 0 < b := by unfold b; have := sub_pos.mpr hr; positivity
  let η := (D - r * L) / b
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) hb
  let B := 4 * (D+1)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨hgood,_,hout⟩ := outside_limits (p := e.p) u
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), L*t < 1 - t * |u| ^ e.p ∧ L*t < 1 := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ((h0.const_mul L).eventually_lt
      ((tendsto_const_nhds (x := (1:ℝ))).sub (h0.mul_const (|u| ^ e.p))) (by simp)).and
      ((h0.const_mul L).eventually_lt tendsto_const_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, hgood, hout.eventually (gt_mem_nhds zero_lt_one),
    hne, change_small hp hB hη] with t ht hv hsm hne' hsmall
  change 0 < t at ht
  intro A hA ha v f
  obtain ⟨hfu,hdef,hdf,hin,hout'⟩ := step_unit hf hA ha hv
  have hcost : mazurDistSq volume e.p f F ≤ (D+1)*t := by
    rw [show f = _ from (rfl : f = step A F u (outside e.p u t)),hdf]
    exact (by unfold D; linarith only [(div_lt_iff₀ ht).mp hsm])
  have hup := bare_le hf f G
  rw [show mazurDistSq volume e.q G G = 0 by simp [mazurDistSq], add_zero] at hup
  refine ⟨hv.1,hfu,hdef,?_,hup.trans hcost⟩
  apply le_csInf (nonempty_signed e f G)
  rintro _ ⟨H,K,a,c,hh,ha',hc',rfl⟩
  obtain ⟨hH,hK⟩ := extSlots hh
  obtain ⟨hF,hG⟩ := extSlots hf
  have hnn₁ : 0 ≤ mazurDistSq volume e.p f (fun x => a * H x) := mazurDistSq_nonneg ..
  have hnn₂ : 0 ≤ mazurDistSq volume e.q G (fun y => c * K y) := mazurDistSq_nonneg ..
  simp only [mem_insert_iff,mem_singleton_iff] at ha' hc'
  rcases ha' with rfl | rfl
  · have hnonneg : ∀ᵐ x ∂volume.restrict Aᶜ, 0 ≤ f x := by
      filter_upwards [ae_restrict_mem hA.compl, ae_restrict_of_ae hf.2.2.1] with x hx hFx
      rw [show f x = _ from step_eq' F u v (show x ∉ A from hx)]
      exact mul_nonneg hv.1.le hFx
    simp only [neg_one_mul]
    exact le_add_of_le_of_nonneg
      (hne'.1.le.trans (hout'.symm.le.trans (far_sign e.p_pos hfu hH hh.2.2.1 hnonneg))) hnn₂
  rcases hc' with rfl | rfl
  · have h := far_sign e.q_pos hG hK hh.2.2.2.1
      (A := univ) (ae_restrict_of_ae hf.2.2.2.1)
    rw [setIntegral_univ, show (∫ x, ‖G x‖ ^ e.q) = 1 from hG.2] at h
    simp only [neg_one_mul]
    exact le_add_of_nonneg_of_le hnn₁ (hne'.2.le.trans h)
  simp only [one_mul] at hnn₁ hnn₂ ⊢
  by_contra! hlt
  have h₁ := mazur_triangle_global e.p_pos hH hfu hF
  rw [mazur_comm e.p H f] at h₁
  have h₂ : mazurDistSq volume e.q K G ≤ B * t := by
    rw [mazur_comm]
    unfold B
    linarith only [hlt, hnn₁, mul_lt_mul_of_pos_right hLu ht, ht, mul_pos hD ht]
  have h₃ : mazurDistSq volume e.p H F ≤ B * t := by
    unfold B
    linarith only [h₁,hlt,hnn₂,hcost,mul_lt_mul_of_pos_right hLu ht,ht]
  have h₄ := hsmall hf hh hA ha h₃ h₂
  have h₅ := mazur_triangle e.p_pos hr hfu hH hF A
  have h₆ : (∫ x in A, distanceTerm e.p (f x) (F x)) = D * t := hin
  rw [h₆] at h₅
  have he : b * η = D - r*L := by unfold η; field_simp
  have h₇ := mul_le_mul_of_nonneg_left h₄ hb.le
  rw [← mul_assoc, he] at h₇
  have h₈ := mul_lt_mul_of_pos_left (lt_of_le_of_lt
    (le_add_of_nonneg_right hnn₂) hlt) (zero_lt_one.trans hr)
  change D * t ≤ r * _ + b * _ at h₅
  linarith only [h₅,h₇,h₈]

/-! ## Transposition of the two inputs -/

private lemma swKernel_swap {n : ℕ} (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    swKernel n α γ β x y = swKernel n α β γ y x := by
  unfold swKernel
  rw [norm_sub_rev]
  ring

private lemma swKernelENNReal_swap {n : ℕ} (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    swKernelENNReal n α γ β x y = swKernelENNReal n α β γ y x := by
  unfold swKernelENNReal
  rw [← enorm_neg (x - y), neg_sub]
  ring

private lemma swFunctionalENNReal_swap {n : ℕ} (α β γ : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    swFunctionalENNReal n α γ β g f = swFunctionalENNReal n α β γ f g := by
  unfold swFunctionalENNReal
  have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g p.1 * f p.2 * swKernelENNReal n α γ β p.1 p.2) (volume.prod volume) := by
    have hk : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        swKernelENNReal n α γ β p.1 p.2) := by
      unfold swKernelENNReal
      exact (((measurable_fst.enorm.pow_const _).mul
        ((measurable_fst.sub measurable_snd).enorm.pow_const _)).mul
        (measurable_snd.enorm.pow_const _))
    exact ((hg.comp_fst.mul hf.comp_snd).mul hk.aemeasurable)
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [swKernelENNReal_swap]
  ring

private lemma sharpSWConstant_swap {n : ℕ} (e : BareExponents n) :
    sharpSWConstant (BareExponents.swap e) = sharpSWConstant e := by
  have hle : ∀ E : BareExponents n, sharpSWConstant (BareExponents.swap E) ≤ sharpSWConstant E := by
    intro E
    unfold sharpSWConstant
    refine iSup_le fun g => iSup_le fun f => iSup_le fun hgm => iSup_le fun hfm =>
      iSup_le fun hgn => iSup_le fun hfn => iSup_le fun hgnorm => iSup_le fun hfnorm => ?_
    dsimp only [BareExponents.swap] at hgnorm hfnorm ⊢
    rw [swFunctionalENNReal_swap E.α E.β E.γ
      (hfm.ennreal_ofReal.aemeasurable) (hgm.ennreal_ofReal.aemeasurable)]
    exact le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hfm (le_iSup_of_le hgm
      (le_iSup_of_le hfn (le_iSup_of_le hgn (le_iSup_of_le hfnorm (le_iSup_of_le hgnorm le_rfl)))))))
  exact le_antisymm (hle e) (by
    have hinv : BareExponents.swap (BareExponents.swap e) = e := by ext <;> rfl
    simpa only [hinv] using hle (BareExponents.swap e))

private lemma isBareExtremal_swap {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBareExtremal (BareExponents.swap e) g f ↔ IsBareExtremal e f g := by
  unfold IsBareExtremal
  constructor
  · rintro ⟨hgm, hfm, hgn, hfn, hgnorm, hfnorm, hatt⟩
    refine ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, ?_⟩
    rw [← swFunctionalENNReal_swap e.α e.β e.γ
      (hfm.ennreal_ofReal) (hgm.ennreal_ofReal), ← sharpSWConstant_swap e]
    exact hatt
  · rintro ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, hatt⟩
    refine ⟨hgm, hfm, hgn, hfn, hgnorm, hfnorm, ?_⟩
    rw [sharpSWConstant_swap e]
    dsimp only [BareExponents.swap]
    rw [swFunctionalENNReal_swap e.α e.β e.γ
      (hfm.ennreal_ofReal) (hgm.ennreal_ofReal)]
    exact hatt

private lemma bianchiEgnellDeficit_swap {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    bianchiEgnellDeficit (BareExponents.swap e) g f = bianchiEgnellDeficit e f g := by
  unfold bianchiEgnellDeficit
  rw [sharpSWConstant_swap e]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g z.1 * f z.2 * swKernel n e.α e.γ e.β z.1 z.2) (volume.prod volume) :=
    ((BareBridge.bare_stein_weiss_bound_and_lieb_existence (BareExponents.swap e)).2.1 g f hg hf).1
  have hfunc : swFunctional n e.α e.γ e.β g f = swFunctional n e.α e.β e.γ f g := by
    unfold swFunctional
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only
    rw [swKernel_swap]
    ring
  change 1 - |swFunctional n e.α e.γ e.β g f| / (sharpSWConstant e).toReal =
    1 - |swFunctional n e.α e.β e.γ f g| / (sharpSWConstant e).toReal
  rw [hfunc]

private lemma bare_swap (e : BareExponents n) (f g : Space n → ℝ) :
    bareMazurDistSq e.swap g f = bareMazurDistSq e f g := by
  unfold bareMazurDistSq
  congr 1
  ext d
  constructor
  · rintro ⟨G,F,h,rfl⟩
    exact ⟨F,G,(isBareExtremal_swap e F G).mp h, add_comm _ _⟩
  · rintro ⟨F,G,h,rfl⟩
    exact ⟨G,F,(isBareExtremal_swap e F G).mpr h, add_comm _ _⟩

private lemma signed_swap (e : BareExponents n) (f g : Space n → ℝ) :
    signedRealMazurDistSq e.swap g f = signedRealMazurDistSq e f g := by
  unfold signedRealMazurDistSq
  congr 1
  ext d
  constructor
  · rintro ⟨G,F,b,a,h,hb,ha,rfl⟩
    exact ⟨F,G,a,b,(isBareExtremal_swap e F G).mp h,ha,hb,add_comm _ _⟩
  · rintro ⟨F,G,a,b,h,ha,hb,rfl⟩
    exact ⟨G,F,b,a,(isBareExtremal_swap e F G).mpr h,hb,ha,add_comm _ _⟩

private def scalar (signed : Bool) (p : ℝ) :=
  if signed then kappaSigned p else kappa p

private lemma scalar_pos (signed : Bool) {p : ℝ} (hp : 1 < p) :
    0 < scalar signed p := by
  cases signed
  · exact kappa_pos hp
  · exact kappaSigned_pos hp

private lemma scalar_test (signed : Bool) {p l : ℝ} (hp : 1 < p) (hl : scalar signed p < l) :
    ∃ u : ℝ, (signed = false → 0 ≤ u) ∧ 0 < spikeSq p u ∧
      spikeCost p u < l * spikeSq p u := by
  have hp0 := zero_lt_one.trans hp
  have h1 (s : ℝ) (hs : 0 ≤ s) :
      mazur p (s ^ (2/p)) = s := by
    rw [mazur_nonnegative (rpow_nonneg hs _) hp0, ← rpow_mul hs,
      show 2 / p * (p/2) = 1 by field_simp, rpow_one]
  have h2 (s : ℝ) (hs : 0 ≤ s) :
      (s ^ (2/p)) ^ p = s ^ 2 := by
    rw [← rpow_mul hs, div_mul_cancel₀ _ hp0.ne', rpow_two]
  cases signed
  · have h : ¬ ∀ s : ℝ, 0 ≤ s → l * displacement s 1 ≤ cost p s 1 :=
      fun h => hl.not_ge ((kappa_exact hp).2 h)
    push Not at h
    obtain ⟨s,hs,h⟩ := h
    have hne : s ≠ 1 := by
      rintro rfl
      unfold cost displacement at h
      rw [one_rpow] at h
      linarith
    refine ⟨s ^ (2/p), fun _ => rpow_nonneg hs _, ?_, ?_⟩
    · rw [spikeSq, h1 s hs]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    · rw [spikeSq, h1 s hs, spikeCost, abs_of_nonneg (rpow_nonneg hs _), h2 s hs]
      unfold cost displacement at h
      linarith only [h]
  · obtain ⟨_,⟨s,hs,rfl⟩,h⟩ := exists_lt_of_csInf_lt
      (Set.nonempty_Ici.image (fun s : ℝ => cost p s (-1) / (1+s)^2)) hl
    have hs' : 0 ≤ s := hs
    rw [div_lt_iff₀ (by positivity : 0 < (1+s)^2)] at h
    have hm : mazur p (-(s ^ (2/p))) = -s := by
      calc
        _ = -mazur p (s ^ (2/p)) := by simp [mazur,radial]
        _ = -s := by rw [h1 s hs']
    refine ⟨-(s ^ (2/p)), by simp, ?_, ?_⟩
    · rw [spikeSq, hm]; exact sq_pos_of_ne_zero (by linarith)
    · rw [spikeSq, hm, spikeCost, abs_neg, abs_of_nonneg (rpow_nonneg hs' _), h2 s hs']
      unfold cost at h
      linarith only [h]

private def RealUnit (e : BareExponents n) (signed : Bool) (f g : Space n → ℝ) :=
  e.toGlobal.unitPair (f,g) ∧ (signed = false → (∀ᵐ x, 0 ≤ f x) ∧ ∀ᵐ x, 0 ≤ g x)

private lemma spike_test_left (e : BareExponents n) (signed : Bool)
    (hp : e.p < 2) {δ l : ℝ} (hδ : 0 < δ) (hl : scalar signed e.p < l) :
    ∃ f g : Space n → ℝ, RealUnit e signed f g ∧
      (∃ F G, IsBareExtremal e F G ∧ g = G) ∧
      0 < signedRealMazurDistSq e f g ∧ bareMazurDistSq e f g < δ ∧
      bianchiEgnellDeficit e f g < l * signedRealMazurDistSq e f g := by
  obtain ⟨S,F,G,_,hf,_,_⟩ := existsLaw e
  obtain ⟨u,hu,hd,hc⟩ := scalar_test signed e.hp hl
  have hl0 := (scalar_pos signed e.hp).trans hl
  obtain ⟨L,hL,hLu⟩ := exists_between (max_lt hd ((div_lt_iff₀' hl0).mpr hc))
  obtain ⟨hL0,hLc⟩ := max_lt_iff.mp hL
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd' := ((outside_limits (p := e.p) u).2.1).eventually
    (gt_mem_nhds ((div_lt_iff₀' hl0).mp hLc))
  have hδ' := (h₀.const_mul (spikeSq e.p u + 1)).eventually
    (gt_mem_nhds (show (spikeSq e.p u + 1) * 0 < δ by simpa))
  obtain ⟨A,t,hA,ht,ha,hsp,hcost,hsmall⟩ :=
    small_mass hf ((spike_distance hf hp hL0 hLu).and (hd'.and hδ'))
  obtain ⟨hv,hm,hdef,hlo,hup⟩ := hsp A hA ha
  let f := step A F u (outside e.p u t)
  have hg := (extSlots hf).2
  have hunit : e.toGlobal.unitPair (f,G) :=
    ⟨hm.1,hg.1,by simpa only [moment, Real.norm_eq_abs, f, BareExponents.toGlobal_p] using hm.2,
      by simpa only [moment, Real.norm_eq_abs, BareExponents.toGlobal_r] using hg.2⟩
  refine ⟨f,G,⟨hunit,fun h => ⟨?_,hf.2.2.2.1⟩⟩,⟨F,G,hf,rfl⟩,
    (mul_pos hL0 ht).trans_le hlo,hup.trans_lt hsmall,?_⟩
  · filter_upwards [hf.2.2.1] with x hx
    by_cases hxa : x ∈ A
    · rw [show f x = _ from step_eq F u _ hxa]; exact mul_nonneg (hu h) hx
    · rw [show f x = _ from step_eq' F u _ hxa]; exact mul_nonneg hv.le hx
  · have h := (div_lt_iff₀ ht).mp hcost
    rw [mul_assoc] at h
    exact (hdef.trans_lt h).trans_le (mul_le_mul_of_nonneg_left hlo hl0.le)

private lemma signed_cost_le {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    kappaSigned p * (1+s)^2 ≤ cost p s (-1) := by
  have hbdd : BddBelow ((fun s : ℝ => cost p s (-1) / (1+s)^2) '' Ici 0) := by
    refine ⟨kappa p / 2, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hx' : 0 ≤ x := hx
    rw [le_div_iff₀ (by positivity : 0 < (1+x)^2)]
    have h := (Stability.phase_cost hp hx' (by norm_num : (-1:ℝ) ∈ Icc (-1) 1)).1
    rwa [show displacement x (-1) = (1+x)^2 by unfold displacement; ring] at h
  rw [← le_div_iff₀ (by positivity : 0 < (1+s)^2)]
  exact csInf_le hbdd (mem_image_of_mem _ (show s ∈ Ici 0 from hs))

/-- Under the critical relation the smaller exponent gives the cheaper
concentration, even after optimizing over signs. -/
private lemma scalar_min (e : BareExponents n) (signed : Bool) (h : e.p ≤ e.q) :
    scalar signed e.p ≤ scalar signed e.q := by
  have h1 := one_div_le_one_div_of_le e.p_pos h
  have h2 := e.inv_p_add_inv_q_gt_one
  have hp : e.p < 2 := (min_eq_left h) ▸ e.min_pq_lt_two
  have hp0 := e.p_pos
  have hq0 := e.q_pos
  cases signed
  · change kappa e.p ≤ kappa e.q
    unfold kappa
    rw [min_eq_right (by linarith : e.p - 1 ≤ 1)]
    rw [show (e.p - 1) / e.p = 1 - 1 / e.p by field_simp]
    rcases le_total 1 (e.q - 1) with hh|hh
    · rw [min_eq_left hh]; linarith
    · rw [min_eq_right hh, show (e.q - 1) / e.q = 1 - 1 / e.q by field_simp]
      linarith
  · change kappaSigned e.p ≤ kappaSigned e.q
    refine le_csInf ⟨_, mem_image_of_mem _ (self_mem_Ici : (0:ℝ) ∈ Ici 0)⟩ ?_
    rintro _ ⟨s,hs,rfl⟩
    have hs0 : 0 ≤ s := hs
    rw [le_div_iff₀ (by positivity : 0 < (1+s)^2)]
    rcases le_total s 1 with hle | hle
    · refine (signed_cost_le e.hp hs0).trans ?_
      have he : s ^ (2 / e.p) ≤ s ^ (2 / e.q) := by
        rcases hs0.eq_or_lt with rfl|hs'
        · simp [Real.zero_rpow (div_pos two_pos hp0).ne', Real.zero_rpow (div_pos two_pos hq0).ne']
        exact Real.rpow_le_rpow_of_exponent_ge hs' hle
          (div_le_div_of_nonneg_left (by norm_num) hp0 h)
      have hm := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-s^2 by nlinarith)
      unfold cost
      simp only [div_eq_mul_inv] at hm he ⊢
      linarith only [hm,he]
    · have hs1 : 0 < s := zero_lt_one.trans_le hle
      have hle' := signed_cost_le e.hp (inv_pos.mpr hs1).le
      have hx := mul_le_mul_of_nonneg_right hle' (sq_nonneg s)
      rw [mul_assoc, ← mul_pow, add_mul, one_mul, inv_mul_cancel₀ hs1.ne', add_comm s 1] at hx
      refine hx.trans ?_
      have he : (s⁻¹)^(2/e.p) * s^2 ≤ s^(2/e.q) := by
        rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_two s, ← Real.rpow_add hs1]
        exact Real.rpow_le_rpow_of_exponent_le hle (by
          simp only [div_eq_mul_inv] at h2 ⊢; linarith only [h2])
      have hm := mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ s^2-1 by nlinarith)
      unfold cost
      rw [sub_mul, add_mul, div_mul_eq_mul_div, ← mul_pow, inv_mul_cancel₀ hs1.ne']
      simp only [div_eq_mul_inv] at hm he ⊢
      linarith only [hm,he]

private lemma spike_test (e : BareExponents n) (signed : Bool)
    {δ l : ℝ} (hδ : 0 < δ) (hl : min (scalar signed e.p) (scalar signed e.q) < l) :
    ∃ f g : Space n → ℝ, RealUnit e signed f g ∧
      (∃ F G, IsBareExtremal e F G ∧ (f = F ∨ g = G)) ∧
      0 < signedRealMazurDistSq e f g ∧ bareMazurDistSq e f g < δ ∧
      bianchiEgnellDeficit e f g < l * signedRealMazurDistSq e f g := by
  rcases le_total e.p e.q with h|h
  · rw [min_eq_left (scalar_min e signed h)] at hl
    obtain ⟨f,g,hu,⟨F,G,hF,hg⟩,hd⟩ := spike_test_left e signed
      (by simpa only [min_eq_left h] using e.min_pq_lt_two) hδ hl
    exact ⟨f,g,hu,⟨F,G,hF,Or.inr hg⟩,hd⟩
  · have hmin : scalar signed e.q ≤ scalar signed e.p := scalar_min e.swap signed h
    rw [min_eq_right hmin] at hl
    have hq : e.q < 2 := by simpa only [min_eq_right h] using e.min_pq_lt_two
    obtain ⟨g,f,⟨hu,hpos⟩,⟨G,F,hF,hf⟩,hd⟩ := spike_test_left e.swap signed hq hδ hl
    have hu' : e.toGlobal.unitPair (f,g) := ⟨hu.2.1,hu.1,hu.2.2.2,hu.2.2.1⟩
    rw [signed_swap, bare_swap, bianchiEgnellDeficit_swap e hu'.1 hu'.2.1] at hd
    exact ⟨f,g,⟨hu', fun h => (hpos h).symm⟩,
      ⟨F,G,(isBareExtremal_swap e F G).mp hF,Or.inl hf⟩,hd⟩

end Concentration

/-! ## Real test pairs in the complex problem -/

section Phases
variable {n : ℕ} {e : BareExponents n}

private def embed (f : Space n → ℝ) (x : Space n) : ℂ := f x

private lemma embed_mem {f : Space n → ℝ} {p : ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (embed f) (ENNReal.ofReal p) volume :=
  Complex.ofRealCLM.comp_memLp' hf

private lemma embed_norm {f : Space n → ℝ} {p : ℝ} :
    eLpNorm (embed f) (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
  eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real (f x))

private lemma embed_deficit {f g : Space n → ℝ} (hu : e.toGlobal.unitPair (f,g)) :
    complexDeficit e (embed f) (embed g) = bianchiEgnellDeficit e f g := by
  unfold complexDeficit bianchiEgnellDeficit embed
  rw [norm_swFunctionalComplex_ofReal e (swProd_real_integrable_of_memLp e hu.1 hu.2.1)]

private lemma mazur_phase (p x : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    mazur p (z * (x:ℂ)) = z * (mazur p x : ℝ) := by
  simp only [mazur, radial, norm_mul, hz, one_mul, Complex.norm_real, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma mazur_real (p x : ℝ) : mazur p (x : ℂ) = (mazur p x : ℝ) := by
  simpa using mazur_phase p x (z := 1) norm_one

private lemma rotation_average (p f F : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖mazur p (f:ℂ) - mazur p (u * (F : ℂ))‖ ^ 2 =
      (1+u.re)/2 * distanceTerm p f F + (1-u.re)/2 * distanceTerm p f (-F) := by
  have hneg : mazur p (-F) = -mazur p F := by simp [mazur,radial]
  rw [mazur_real, mazur_phase _ _ hu, complex_norm_sub_sq, norm_mul, hu, one_mul]
  simp only [Complex.norm_real, distanceTerm, hneg, Real.norm_eq_abs, sq_abs, Complex.star_def,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  ring

private lemma sign_round {p : ℝ} (hp : 0 < p)
    {f F : Space n → ℝ} (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ a ∈ ({-1,1} : Set ℝ), mazurDistSq volume p f (fun x => a * F x) ≤
      mazurDistSq volume p (embed f) (fun x => u * (F x : ℂ)) := by
  have hn : UnitLp volume p (fun x => -F x) :=
    ⟨hF.1.neg, by simpa [moment] using hF.2⟩
  let a := (1+u.re)/2
  let b := (1-u.re)/2
  have ha : 0 ≤ a := by unfold a; linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
  have hb : 0 ≤ b := by unfold b; linarith [Complex.re_le_norm u]
  have hab : a + b = 1 := by unfold a b; ring
  have he : mazurDistSq volume p (embed f) (fun x => u * (F x : ℂ)) =
      a * mazurDistSq volume p f F + b * mazurDistSq volume p f (fun x => -F x) := by
    unfold mazurDistSq embed
    simp_rw [rotation_average p _ _ hu]
    rw [integral_add ((distanceTerm_int hp hf hF).const_mul a)
      ((distanceTerm_int hp hf hn).const_mul b), integral_const_mul, integral_const_mul]
    rfl
  rw [he]
  rcases le_total (mazurDistSq volume p f F)
      (mazurDistSq volume p f (fun x => -F x)) with h|h
  · refine ⟨1, by simp, ?_⟩
    simp only [one_mul]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb))
    rw [← add_mul,hab,one_mul]
  · refine ⟨-1, by simp, ?_⟩
    simp only [neg_one_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h ha) le_rfl)
    rw [← add_mul,hab,one_mul]

private lemma complex_le {F G : Space n → ℝ} (hf : IsBareExtremal e F G)
    (f g : Space n → ℂ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    complexMazurDistSq e f g ≤ mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
      mazurDistSq volume e.q g (fun y => v * (G y : ℂ)) := by
  unfold complexMazurDistSq
  refine csInf_le ?_ ⟨F,G,u,v,hf,hu,hv,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
  exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)

private lemma complex_nonempty (e : BareExponents n) (f g : Space n → ℂ) :
    {d : ℝ | ∃ (F G : Space n → ℝ) (u v : ℂ), IsBareExtremal e F G ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      d = mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
          mazurDistSq volume e.q g (fun y => v * (G y : ℂ))}.Nonempty := by
  obtain ⟨F,G,h,_,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  exact ⟨_, F,G,1,1,h,norm_one,norm_one,rfl⟩

private lemma complex_eq_signed {f g : Space n → ℝ} (hu : e.toGlobal.unitPair (f,g)) :
    complexMazurDistSq e (embed f) (embed g) = signedRealMazurDistSq e f g := by
  have he (p : ℝ) (a : ℝ) (f F : Space n → ℝ) :
      mazurDistSq volume p (embed f) (fun x => (a:ℂ) * (F x:ℂ)) =
        mazurDistSq volume p f (fun x => a * F x) := by
    unfold mazurDistSq embed
    simp_rw [← Complex.ofReal_mul, mazur_real, ← Complex.ofReal_sub, Complex.norm_real]
  have hn {s : ℝ} (h : s ∈ ({-1,1} : Set ℝ)) : ‖(s : ℂ)‖ = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl <;> simp
  apply le_antisymm
  · apply le_csInf (nonempty_signed e f g)
    rintro _ ⟨F,G,a,b,h,ha,hb,rfl⟩
    have h' := complex_le h (embed f) (embed g) (hn ha) (hn hb)
    rwa [he,he] at h'
  · apply le_csInf (complex_nonempty e (embed f) (embed g))
    rintro _ ⟨F,G,u,v,h,h₁,h₂,rfl⟩
    obtain ⟨hf,hg⟩ := SmoothDependence.unit_slots hu
    obtain ⟨hF,hG⟩ := extSlots h
    obtain ⟨a,ha,hx⟩ := sign_round e.p_pos hf hF h₁
    obtain ⟨b,hb,hy⟩ := sign_round e.q_pos hg hG h₂
    exact (signed_le h f g ha hb).trans (add_le_add hx hy)

end Phases

/-! ## Local variational characterization on arbitrary unit pairs

The argument uses a supremum of admissible lower bounds. In particular it
does not take an infimum of an empty punctured neighborhood.
-/

section LocalLimit
variable {X : Type*}

private def LocalLower (U : X → Prop) (D d : X → ℝ) (c : ℝ) :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x, U x → 0 < d x → d x < δ →
    (c - ε) * d x ≤ D x

private def UpperTests (U : X → Prop) (D d : X → ℝ) (c : ℝ) :=
  ∀ δ > (0:ℝ), ∀ l > c, ∃ x, U x ∧ 0 < d x ∧ d x < δ ∧ D x < l * d x

private def SequenceAt (U : X → Prop) (D d : X → ℝ) (c : ℝ) :=
  ∃ u : ℕ → X, (∀ j, U (u j) ∧ 0 < d (u j)) ∧
    Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
    Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c)

private lemma sequence_of_bounds {U : X → Prop} {D d : X → ℝ} {c : ℝ}
    (hL : LocalLower U D d c) (hU : UpperTests U D d c) :
    SequenceAt U D d c := by
  obtain ⟨t,_,ht,hzero⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose δ hδ hlo using fun j => hL (t j) (ht j)
  choose u hu hd hd' hx using fun j => hU (min (δ j) (t j)) (lt_min (hδ j) (ht j))
    (c + t j) (lt_add_of_pos_right _ (ht j))
  refine ⟨u,fun j => ⟨hu j,hd j⟩,?_,?_⟩
  · exact squeeze_zero (fun j => (hd j).le) (fun j => (lt_min_iff.mp (hd' j)).2.le) hzero
  · have h₁ : Tendsto (fun j => c - t j) atTop (𝓝 c) := by
      simpa using hzero.const_sub c
    have h₂ : Tendsto (fun j => c + t j) atTop (𝓝 c) := by
      simpa using hzero.const_add c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
      (fun j => (le_div_iff₀ (hd j)).mpr
        (hlo j _ (hu j) (hd j) (lt_min_iff.mp (hd' j)).1))
      (fun j => (div_le_iff₀ (hd j)).mpr (hx j).le)

end LocalLimit

/-! ## Sharp lower bound with the complementary input fixed -/

section Fixed
variable {n : ℕ} {e : BareExponents n}

private lemma mazur_mul (p : ℝ) (z w : ℂ) :
    mazur p (z*w) = mazur p z * mazur p w := by
  simp only [mazur, radial, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma pointwise_phase_gap {p A : ℝ} (hp : 1 < p) (hA : 0 < A)
    {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    kappaSigned p * ‖mazur p z - mazur p (u * (A:ℂ))‖ ^ 2 ≤
      (‖z‖ ^ p - ‖A‖ ^ p) / p + ‖A‖ ^ p - (z * (A ^ (p-1) : ℝ) * star u).re := by
  let w : ℂ := u * (A:ℂ)
  let t := z / w
  have hw : ‖w‖ = A := by simp [w, hu, Real.norm_of_nonneg hA.le]
  have hz : z = w * t := (mul_div_cancel₀ _ (norm_pos_iff.mp (hw.symm ▸ hA : 0 < ‖w‖))).symm
  have hu' : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have he : w * t * (A ^ (p-1) : ℝ) * star u = t * ((A ^ p : ℝ):ℂ) := by
    calc
      _ = t * ((A ^ (p-1) : ℝ) * (A:ℂ)) * (u * star u) := by dsimp [w]; ring
      _ = _ := by rw [hu',mul_one, ← Complex.ofReal_mul, ← Real.rpow_add_one hA.ne',
        sub_add_cancel]
  have hm : ‖mazur p w‖ ^ 2 = A ^ p := by
    rw [mazur, norm_radial (div_pos (zero_lt_one.trans hp) two_pos),
      hw, half_square hA.le]
  change kappaSigned p * ‖mazur p z - mazur p w‖ ^ 2 ≤ _
  rw [hz, mazur_mul, ← mul_sub_one, norm_mul, mul_pow, hm, norm_mul, hw,
    Real.mul_rpow hA.le (norm_nonneg _), Real.norm_of_nonneg hA.le, he,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h := mul_le_mul_of_nonneg_left (kappaSigned_mul_le_mazurCostC hp t)
    (Real.rpow_nonneg hA.le p)
  unfold mazurCostC at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private lemma one_slot_phase {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} {F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F) (hpos : ∀ᵐ x, 0 < F x)
    (hi : Integrable (fun x => f x * (F x ^ (p-1) : ℝ))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      kappaSigned p * mazurDistSq volume p f (fun x => u * (F x:ℂ)) ≤
        1 - ‖∫ x, f x * (F x ^ (p-1) : ℝ)‖ := by
  let j := fun x => f x * (F x ^ (p-1) : ℝ)
  let u := unitPhase (∫ x, j x)
  have hu : ‖u‖ = 1 := unitPhase_norm _
  have ha : (∫ x, (j x * star u).re) = ‖∫ x, j x‖ := by
    have h := Complex.reCLM.integral_comp_comm (hi.mul_const (star u))
    rw [integral_mul_const] at h
    refine h.trans ?_
    change ((∫ x, j x) * star u).re = _
    have hu' : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    have h0 : (∫ x, j x) * star u = (‖∫ x, j x‖:ℂ) := by
      calc
        _ = (u * (‖∫ x, j x‖:ℂ)) * star u := by rw [show u * _ = _ from unitPhase_mul_norm _]
        _ = (u * star u) * (‖∫ x, j x‖:ℂ) := by ring
        _ = _ := by rw [hu',one_mul]
    rw [h0,Complex.ofReal_re]
  have hp0 := zero_lt_one.trans hp
  have hm : MemLp (fun x => u * (F x:ℂ)) (ENNReal.ofReal p) volume := (embed_mem hF.1).const_mul _
  have hM := (radial_mem hp0 two_pos hf.1).sub (radial_mem hp0 two_pos hm)
  have hD : Integrable (fun x => ‖mazur p (f x) - mazur p (u * (F x:ℂ))‖ ^ 2) := by
    simpa only [Pi.sub_apply, Real.rpow_two, mazur] using moment_int two_pos hM
  have hi₁ := moment_int hp0 hf.1
  have hi₂ := moment_int hp0 hF.1
  have hi₃ : Integrable (fun x => (j x * star u).re) :=
    Complex.reCLM.integrable_comp (hi.mul_const _)
  have hi₄ := ((hi₁.sub hi₂).div_const p).add hi₂
  have h := integral_mono_ae (hD.const_mul (kappaSigned p)) (hi₄.sub hi₃)
    (hpos.mono fun x hx => pointwise_phase_gap hp hx hu (f x))
  rw [integral_const_mul, integral_sub' hi₄ hi₃, integral_add' ((hi₁.sub hi₂).div_const p) hi₂,
    integral_div, integral_sub' hi₁ hi₂, ha] at h
  have h1 : (∫ x, ‖f x‖ ^ p) = 1 := hf.2
  have h2 : (∫ x, ‖F x‖ ^ p) = 1 := hF.2
  rw [h1,h2,sub_self,zero_div,zero_add] at h
  exact ⟨u,hu,h⟩

private lemma complex_fixed_right {f : Space n → ℂ} {F G : Space n → ℝ}
    (hf : UnitLp volume e.p f) (h : IsBareExtremal e F G) :
    kappaSigned e.p * complexMazurDistSq e f (embed G) ≤ complexDeficit e f (embed G) := by
  obtain ⟨hF,hG⟩ := extSlots h
  let j := fun x => f x * (F x ^ (e.p-1) : ℝ)
  let C := (sharpSWConstant e).toReal
  have hC : 0 < C := sharpSWConstant_toReal_pos e
  let k := fun z : Space n × Space n => f z.1 *
    (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * (G z.2 : ℂ)
  have hk : Integrable k (volume.prod volume) :=
    swProd_complex_integrable_of_memLp e hf.1 (embed_mem hG.1)
  obtain ⟨hpos,hel,_⟩ := bareExtremal_euler_equations e h
  have he : (fun x => ∫ y, k (x,y)) =ᵐ[volume] fun x => (C:ℂ) * j x := by
    filter_upwards [hel] with x hx
    have hh : ∀ y, k (x,y) = f x * ((swKernel n e.α e.β e.γ x y * G y : ℝ):ℂ) := by
      intro y; simp [k,mul_assoc]
    simp_rw [hh]
    rw [integral_const_mul,integral_complex_ofReal,integral_swKernel_mul_eq_potential,hx]
    simp only [j,C,Complex.ofReal_mul]
    ring
  have hj : Integrable j := by
    have h1 := (hk.integral_prod_left.congr he).const_mul (C:ℂ)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'), one_mul] using h1
  have hJ : complexDeficit e f (embed G) = 1 - ‖∫ x, j x‖ := by
    change 1 - ‖∫ z, k z ∂volume.prod volume‖ / C = _
    rw [integral_prod k hk, integral_congr_ae he, integral_const_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC.le, mul_div_cancel_left₀ _ hC.ne']
  obtain ⟨u,hu,hgap⟩ := one_slot_phase e.hp hf hF (hpos.mono fun _ hx => hx.1) hj
  have hcost := complex_le h f (embed G) hu (norm_one (α := ℂ))
  simp only [one_mul] at hcost
  have ht : mazurDistSq volume e.q (embed G) (fun x => (G x:ℂ)) = 0 := by
    simp [embed,mazurDistSq]
  rw [ht,add_zero] at hcost
  rw [hJ]
  exact (mul_le_mul_of_nonneg_left hcost (kappaSigned_pos e.hp).le).trans hgap

private lemma complex_swap (e : BareExponents n) (f g : Space n → ℂ) :
    complexMazurDistSq e.swap g f = complexMazurDistSq e f g ∧
    complexDeficit e.swap g f = complexDeficit e f g := by
  constructor
  · unfold complexMazurDistSq
    congr 1
    ext d
    constructor
    · rintro ⟨G,F,v,u,h,hv,hu,rfl⟩
      exact ⟨F,G,u,v,(isBareExtremal_swap e F G).mp h,hu,hv,add_comm _ _⟩
    · rintro ⟨F,G,u,v,h,hu,hv,rfl⟩
      exact ⟨G,F,v,u,(isBareExtremal_swap e F G).mpr h,hv,hu,add_comm _ _⟩
  · unfold complexDeficit
    rw [sharpSWConstant_swap]
    have hj : swFunctionalComplex e.swap g f = swFunctionalComplex e f g := by
      unfold swFunctionalComplex
      rw [← integral_prod_swap (fun z : Space n × Space n =>
        f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)]
      apply integral_congr_ae
      filter_upwards with z
      change g z.1 * (swKernel n e.α e.γ e.β z.1 z.2 : ℂ) * f z.2 =
        f z.2 * (swKernel n e.α e.β e.γ z.2 z.1 : ℂ) * g z.1
      rw [swKernel_swap]
      ring
    rw [hj]

private lemma complex_fixed {f g : Space n → ℂ}
    (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    (hr : ∃ F G, IsBareExtremal e F G ∧ (f = embed F ∨ g = embed G)) :
    min (kappaSigned e.p) (kappaSigned e.q) * complexMazurDistSq e f g ≤
      complexDeficit e f g := by
  have hd : 0 ≤ complexMazurDistSq e f g := by
    apply le_csInf (complex_nonempty e f g)
    rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
    exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)
  obtain ⟨F,G,h,hfg⟩ := hr
  rcases hfg with rfl|rfl
  · have h' := complex_fixed_right (e := e.swap) (f := g) hg
      ((isBareExtremal_swap e F G).mpr h)
    rw [(complex_swap e _ _).1, (complex_swap e _ _).2] at h'
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hd).trans h'
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd).trans (complex_fixed_right hf h)

private lemma complex_unit {p : ℝ} (hp : 0 < p) {f : Space n → ℂ}
    (hm : AEMeasurable f volume) (hn : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    UnitLp volume p f := by
  have h : MemLp f (ENNReal.ofReal p) volume :=
    ⟨hm.aestronglyMeasurable, hn.trans_lt ENNReal.one_lt_top⟩
  have hn' : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal p) volume = 1 := by
    simpa [eLpNorm_norm] using hn
  have ht := ((eLpNorm_eq_one_iff_memLp_integral hp hm.norm).mp hn').2
  exact ⟨h, by simpa [moment] using ht⟩

private lemma embedded_fixed {f g : Space n → ℝ} (hu : e.toGlobal.unitPair (f,g))
    (hr : ∃ F G, IsBareExtremal e F G ∧ (f = F ∨ g = G)) :
    min (kappaSigned e.p) (kappaSigned e.q) * signedRealMazurDistSq e f g ≤
      bianchiEgnellDeficit e f g := by
  rw [← complex_eq_signed hu, ← embed_deficit hu]
  obtain ⟨hf,hg⟩ := SmoothDependence.unit_slots hu
  apply complex_fixed
  · exact ⟨embed_mem hf.1, by simpa [moment,embed] using hf.2⟩
  · exact ⟨embed_mem hg.1, by simpa [moment,embed] using hg.2⟩
  · obtain ⟨F,G,h,hfg⟩ := hr
    exact ⟨F,G,h,hfg.imp (congrArg embed) (congrArg embed)⟩

end Fixed

section Waves
open scoped RealInnerProductSpace

/-! ## Exact distances for variable phases

The generators can be unbounded. For the lower estimate we project
onto the imaginary line orthogonal to an arbitrary constant phase.
This works simultaneously for all competing extremal amplitudes.
-/

section PhaseRecovery

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def turn (s : ℝ) := Complex.exp (Complex.I * (s:ℂ))

private lemma norm_turn (s : ℝ) : ‖turn s‖ = 1 := by simp [turn,Complex.norm_exp]
private lemma re_turn (s : ℝ) : (turn s).re = Real.cos s := by simp [turn, Complex.exp_re]
private lemma im_turn (s : ℝ) : (turn s).im = Real.sin s := by simp [turn, Complex.exp_im]

private lemma norm_part (s : ℝ) : |Real.cos s - 1| ≤ |s| := by
  have h : ‖turn s - 1‖ ≤ ‖s‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  have hc := (Complex.abs_re_le_norm _).trans h
  rwa [Complex.sub_re,Complex.one_re,re_turn,Real.norm_eq_abs] at hc

private lemma path_lift (x : Ltwo μ) (r : ℝ → ℝ)
    (hm : Continuous r) (hb : ∀ s, |r s| ≤ |s|) (hr : r 0 = 0)
    {a : ℝ} (ha : HasDerivAt r a 0) :
    ∃ u : ℝ → Ltwo μ,
      (∀ t : ℝ, ∀ᵐ w ∂μ, u t w = r (t*x w)/t) ∧
      Tendsto u (𝓝[>] 0) (𝓝 (a • x)) := by
  let f := fun t w => r (t*x w)/t
  have hf (t : ℝ) : AEStronglyMeasurable (f t) μ :=
    ((hm.measurable.comp_aemeasurable ((Lp.memLp x).aemeasurable.const_mul t)).div_const t).aestronglyMeasurable
  have hbound (t : ℝ) (w : X) : |f t w| ≤ |x w| := by
    by_cases ht : t = 0
    · simp [f,ht]
    dsimp only [f]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht)]
    exact (hb _).trans_eq (by rw [abs_mul,mul_comm])
  have hmem (t : ℝ) : MemLp (f t) 2 μ :=
    (Lp.memLp x).mono (hf t) (.of_forall fun w => hbound t w)
  let u := fun t => (hmem t).toLp (f t)
  have hu (t : ℝ) : ∀ᵐ w ∂μ, u t w = f t w := (hmem t).coeFn_toLp
  refine ⟨u,hu,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t => ∫ w, (f t w - a * x w)^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Integrable (fun w => x w ^ 2) μ := (Lp.memLp x).integrable_sq
    have hpt (w : X) : Tendsto (fun t => f t w) (𝓝[>] 0) (𝓝 (a * x w)) := by
      have ht : HasDerivAt (fun t : ℝ => r (t*x w)) (a*x w) 0 := by
        simpa [Function.comp_def] using (show HasDerivAt r a (0*x w) by simpa using ha).comp (0:ℝ)
          ((hasDerivAt_id (0:ℝ)).mul_const (x w))
      have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono _ fun _ h => ne_of_gt h
      have hh := (hasDerivAt_iff_tendsto_slope.mp ht).mono_left hn
      refine hh.congr fun t => ?_
      simp [slope_def_field,hr,f]
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[>] (0:ℝ))
      (F := fun t w => (f t w - a * x w)^2) (f := fun _ => (0:ℝ))
      (fun w => (1 + |a|)^2 * x w ^ 2)
      (.of_forall fun t => ((hf t).sub ((Lp.memLp x).1.const_mul a)).pow 2)
      (.of_forall fun t => .of_forall fun w => by
        have h : |f t w - a * x w| ≤ (1+|a|)*|x w| := by
          rw [add_mul,one_mul,← abs_mul]
          exact (abs_sub _ _).trans (add_le_add (hbound t w) le_rfl)
        have he := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs,mul_pow,sq_abs] at he
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact he)
      (hi.const_mul _)
      (.of_forall fun w => by simpa using ((hpt w).sub_const (a*x w)).pow 2)
    simpa using hlim
  have hs := (Real.continuous_sqrt.tendsto _).comp hsq
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun t => ?_
  have he : ‖u t - a • x‖ ^ 2 = ∫ w, (f t w - a * x w)^2 ∂μ := by
    rw [ltwo_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u t) (a • x),Lp.coeFn_smul a x,hu t] with w h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]; rfl
  dsimp only [Function.comp]
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

private structure Arc [IsProbabilityMeasure μ] (x : Ltwo μ) where
  u : ℝ → Ltwo μ
  v : ℝ → Ltwo μ
  hu : Tendsto u (𝓝[>] 0) (𝓝 0)
  hv : Tendsto v (𝓝[>] 0) (𝓝 x)
  re : ∀ t : ℝ, 0 < t → ∀ᵐ w ∂μ, (Lp.const 2 μ (1:ℝ) + t • u t) w = Real.cos (t*x w)
  im : ∀ t : ℝ, 0 < t → ∀ᵐ w ∂μ, (t • v t) w = Real.sin (t*x w)

private lemma lift_arc [IsProbabilityMeasure μ] (x : Ltwo μ) : Nonempty (Arc x) := by
  obtain ⟨u,hu,hu'⟩ := path_lift x (fun r => Real.cos r - 1)
    (by fun_prop) norm_part (by simp)
    (a := 0) (by simpa using (Real.hasDerivAt_cos 0).sub_const 1)
  obtain ⟨v,hv,hv'⟩ := path_lift x Real.sin Real.continuous_sin
    (fun _ => Real.abs_sin_le_abs) Real.sin_zero
    (a := 1) (by simpa using Real.hasDerivAt_sin 0)
  rw [zero_smul] at hu'
  rw [one_smul] at hv'
  refine ⟨⟨u,v,hu',hv',?_,?_⟩⟩
  · intro t ht
    filter_upwards [Lp.coeFn_add (Lp.const 2 μ (1:ℝ)) (t • u t), Lp.coeFn_const 2 μ (1:ℝ),
      Lp.coeFn_smul t (u t),hu t] with w h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,h₄,smul_eq_mul,mul_div_cancel₀ _ ht.ne']
    simp
  · intro t ht
    filter_upwards [Lp.coeFn_smul t (v t),hv t] with w h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,mul_div_cancel₀ _ ht.ne']

variable {n : ℕ}

private def wave (F x : Space n → ℝ) (t : ℝ) (z : Space n) :=
  (F z : ℂ) * turn (t * x z)

private lemma wave_unit {F x : Space n → ℝ} {p : ℝ}
    (hF : AEMeasurable F volume) (hx : AEMeasurable x volume)
    (hf : eLpNorm F (ENNReal.ofReal p) volume = 1) (t : ℝ) :
    AEMeasurable (wave F x t) volume ∧ eLpNorm (wave F x t) (ENNReal.ofReal p) volume = 1 := by
  constructor
  · have hc : Continuous (fun r : ℝ => turn (t*r)) := by unfold turn; fun_prop
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable hF).mul (hc.measurable.comp_aemeasurable hx)
  · refine (eLpNorm_congr_norm_ae ?_).trans hf
    exact .of_forall fun z => by simp [wave,norm_turn]

private def traced (μ : Measure (Space n)) (F : Space n → ℝ) (p : ℝ) :=
  ∀ w : Space n → ℝ, (∫ x, w x ∂μ) = ∫ x, w x * F x ^ p

private lemma norm_trace {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ}
    (hl : traced μ F p) (f : Ltwo μ) {u : Space n → ℝ} (hu : ⇑f =ᵐ[μ] u) :
    ‖f‖ ^ 2 = ∫ x, u x ^ 2 * F x ^ p := by
  rw [ltwo_norm_sq,← hl]
  exact integral_congr_ae (hu.mono fun _ h => congrArg (· ^ 2) h)

private lemma orbit_estimate {μ : Measure (Space n)}
    {F H : Space n → ℝ} {p t : ℝ} (hp : 0 < p) (hF : ∀ᵐ z, 0 < F z)
    (hH : ∀ᵐ z, 0 < H z) (hM : MemLp H (ENNReal.ofReal p) volume)
    (hac : (volume : Measure (Space n)) ≪ μ) (hl : traced μ F p)
    (x A B : Ltwo μ) (hA : ∀ᵐ z ∂μ, A z = Real.cos (t*x z))
    (hB : ∀ᵐ z ∂μ, B z = Real.sin (t*x z))
    (hw : MemLp (wave F x t) (ENNReal.ofReal p) volume) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u.re • B - u.im • A‖ ^ 2 ≤
      mazurDistSq volume p (wave F x t) (fun z => u * (H z:ℂ)) := by
  have hcmp : MemLp (fun z => u * (H z:ℂ)) (ENNReal.ofReal p) volume :=
    (embed_mem hM).const_mul _
  have hi := moment_int two_pos ((radial_mem hp two_pos hw).sub (radial_mem hp two_pos hcmp))
  let T := fun z => u.re * B z - u.im * A z
  have ht : ⇑(u.re • B - u.im • A) =ᵐ[μ] T := by
    filter_upwards [Lp.coeFn_sub (u.re • B) (u.im • A),
      Lp.coeFn_smul u.re B,Lp.coeFn_smul u.im A] with z hz h₁ h₂
    rw [hz,Pi.sub_apply,h₁,h₂]; rfl
  rw [norm_trace hl _ ht]
  have hi' : Integrable (fun z =>
      ‖mazur p (wave F x t z) - mazur p (u * (H z:ℂ))‖ ^ 2) := by
    simpa only [mazur,Pi.sub_apply,Real.rpow_two] using hi
  unfold mazurDistSq
  by_cases h : Integrable (fun z => T z ^ 2 * F z ^ p)
  · refine integral_mono_ae h hi' ?_
    filter_upwards [hac.ae_le hA,hac.ae_le hB,hF,hH] with z ha hb hf hh
    let d := mazur p (wave F x t z) - mazur p (u * (H z:ℂ))
    have hm : ∀ w : ℂ, ‖w‖ = 1 → ∀ r : ℝ, 0 < r →
        mazur p (w * (r:ℂ)) = w * (r ^ (p/2) : ℝ) := by
      intro w h r hr
      simp only [mazur,radial,norm_mul,h,one_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
        Complex.real_smul]
      rw [mul_left_comm,← Complex.ofReal_mul,← Real.rpow_add_one hr.ne',sub_add_cancel]
    have he : (star u * d).im = T z * (F z)^(p/2) := by
      dsimp only [d,wave,T]
      rw [mul_comm (F z:ℂ),hm _ (norm_turn _) _ hf,hm u hu _ hh,ha,hb]
      simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.conj_re,im_turn,re_turn]
      ring
    have hi₁ := Complex.abs_im_le_norm (star u * d)
    rw [he,norm_mul,norm_star,hu,one_mul] at hi₁
    have hi₂ := pow_le_pow_left₀ (abs_nonneg _) hi₁ 2
    rw [sq_abs,mul_pow,half_square hf.le] at hi₂
    exact hi₂
  · rw [integral_undef h]
    exact integral_nonneg fun _ => sq_nonneg _

private lemma wave_fixed_distance {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {F : Space n → ℝ} {p t : ℝ} (hp : 0 < p) (hF : ∀ᵐ z, 0 < F z)
    (hl : traced μ F p) (x A : Ltwo μ)
    (hA : ∀ᵐ z ∂μ, A z = Real.cos (t*x z)) :
    mazurDistSq volume p (wave F x t) (embed F) = 2 * (1 - ⟪A,Lp.const 2 μ (1:ℝ)⟫_ℝ) := by
  rw [inner_const_one]
  have he : (2 * (1 - ∫ z, A z ∂μ)) = ∫ z, 2 * (1 - Real.cos (t*x z)) ∂μ := by
    rw [integral_const_mul,integral_sub (integrable_const _)
      ((Lp.memLp A).integrable (by norm_num) |>.congr hA),integral_const,
      probReal_univ,one_smul,← integral_congr_ae hA]
  rw [he,hl]
  unfold mazurDistSq
  refine integral_congr_ae (hF.mono fun z hz => ?_)
  have hn : ‖mazur p (F z:ℂ)‖ ^ 2 = F z ^ p := by
    rw [mazur, norm_radial (half_pos hp), Complex.norm_real, Real.norm_of_nonneg hz.le,
      half_square hz.le]
  have hu : mazur p (turn (t*x z)) = turn (t*x z) := by simp [mazur,radial,norm_turn]
  change ‖mazur p ((F z:ℂ) * turn (t*x z)) - mazur p (F z:ℂ)‖ ^ 2 = _
  rw [mazur_mul,hu,← mul_sub_one,norm_mul,mul_pow,hn,mul_comm]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re,Complex.one_im,re_turn,im_turn]
  nlinarith [Real.sin_sq_add_cos_sq (t*x z)]

private lemma phase_squares [IsProbabilityMeasure μ] (A B : Ltwo μ) (x : X → ℝ)
    (ha : ∀ᵐ z ∂μ, A z = Real.cos (x z)) (hb : ∀ᵐ z ∂μ, B z = Real.sin (x z)) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1 := by
  rw [ltwo_norm_sq,ltwo_norm_sq,← integral_add (Lp.memLp A).integrable_sq
    (Lp.memLp B).integrable_sq]
  have he : (fun z => A z ^ 2 + B z ^ 2) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [ha,hb] with z h₁ h₂
    rw [h₁,h₂, add_comm, Real.sin_sq_add_cos_sq]
  rw [integral_congr_ae he, integral_const,probReal_univ,one_smul]

private lemma imaginary_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : H} (h : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) (hs : ‖B‖ ^ 2 ≤ 1/4)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖B‖^2 - 2 * ⟪B,A⟫_ℝ^2 ≤ ‖u.re • B - u.im • A‖^2 := by
  have he : u.re^2 + u.im^2 = 1 := by
    simpa [Complex.normSq_apply, sq, hu] using (Complex.normSq_eq_norm_sq u)
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  have h₁ := mul_nonneg (sq_nonneg u.im) (show 0 ≤ ‖A‖^2 - ‖B‖^2 - 1/2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 1-u.re^2 by nlinarith) (sq_nonneg ⟪B,A⟫_ℝ)
  linarith only [h₁,h₂,congrArg (· * ‖B‖^2) he, sq_nonneg (u.im-2*u.re*⟪B,A⟫_ℝ)]

private lemma arc_norm_identity [IsProbabilityMeasure μ] {x : Ltwo μ} (R : Arc x)
    {t : ℝ} (ht : 0 < t) :
    2 * (1 - ⟪Lp.const 2 μ (1:ℝ) + t • R.u t,Lp.const 2 μ (1:ℝ)⟫_ℝ) =
      t^2 * (‖R.u t‖^2 + ‖R.v t‖^2) := by
  let a := Lp.const 2 μ (1:ℝ)
  have ha : ‖a‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,inner_const_one,integral_congr_ae (Lp.coeFn_const 2 μ (1:ℝ))]
    simp [Function.const]
  have h := phase_squares _ _ (fun z => t*x z) (R.re t ht) (R.im t ht)
  have he := norm_sub_sq_real (a + t • R.u t) a
  rw [show a + t • R.u t - a = t • R.u t by abel,norm_smul, Real.norm_of_nonneg ht.le,mul_pow,ha] at he
  rw [norm_smul, Real.norm_of_nonneg ht.le,mul_pow] at h
  change 2 * (1 - ⟪a + t • R.u t,a⟫_ℝ) = _
  linarith only [he,h]

private def Arc.cosine [IsProbabilityMeasure μ] {x : Ltwo μ} (R : Arc x) (t : ℝ) :=
  Lp.const 2 μ (1:ℝ) + t • R.u t

private def Arc.high [IsProbabilityMeasure μ] {x : Ltwo μ} (R : Arc x) (t : ℝ) :=
  ‖R.u t‖^2 + ‖R.v t‖^2

private def Arc.low [IsProbabilityMeasure μ] {x : Ltwo μ} (R : Arc x) (t : ℝ) :=
  ‖R.v t‖^2 - 2 * ⟪R.v t,R.cosine t⟫_ℝ^2

private lemma arc_limits [IsProbabilityMeasure μ] {x : Ltwo μ} (R : Arc x) (hx : meanZero x) :
    Tendsto R.high (𝓝[>] 0) (𝓝 (‖x‖^2)) ∧
    Tendsto R.low (𝓝[>] 0) (𝓝 (‖x‖^2)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖t • R.v t‖^2 ≤ 1/4 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto R.cosine (𝓝[>] 0) (𝓝 (Lp.const 2 μ (1:ℝ))) := by
    unfold Arc.cosine
    simpa using (ht.smul R.hu).const_add (Lp.const 2 μ (1:ℝ))
  have hi : Tendsto (fun t => ⟪R.v t,R.cosine t⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [inner_const_one,show (∫ z, x z ∂μ) = 0 from hx] using R.hv.inner ha (𝕜 := ℝ)
  refine ⟨?_,?_,?_⟩
  · unfold Arc.high
    simpa using (R.hu.norm.pow 2).add (R.hv.norm.pow 2)
  · unfold Arc.low
    simpa using (R.hv.norm.pow 2).sub ((hi.pow 2).const_mul 2)
  · exact ((ht.smul R.hv).norm.pow 2).eventually
      (ge_mem_nhds (by norm_num))

private lemma wave_distance {e : BareExponents n} {μ ν : Measure (Space n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F G : Space n → ℝ} (h : IsBareExtremal e F G)
    (hac : (volume : Measure (Space n)) ≪ μ) (hbc : (volume : Measure (Space n)) ≪ ν)
    (hμ : traced μ F e.p) (hν : traced ν G e.q)
    {x : Ltwo μ} {y : Ltwo ν} (R : Arc x) (S : Arc y)
    (hx : meanZero x) (hy : meanZero y) :
    Tendsto (fun t => complexMazurDistSq e (wave F x t) (wave G y t) / t^2)
      (𝓝[>] 0) (𝓝 (‖x‖^2 + ‖y‖^2)) := by
  obtain ⟨hr,hr',hr₀⟩ := arc_limits R hx
  obtain ⟨hs,hs',hs₀⟩ := arc_limits S hy
  obtain ⟨hpos,_,_⟩ := bareExtremal_euler_equations e h
  have hf := hpos.mono fun _ hp => hp.1
  have hg := hpos.mono fun _ hp => hp.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr'.add hs') (hr.add hs) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hr₀,hs₀] with t ht h₁ h₂
    have ht' : 0 < t := ht
    rw [le_div_iff₀ (sq_pos_of_pos ht'),add_mul]
    have hw := wave_unit h.1 ((Lp.memLp x).aemeasurable.mono_ac hac) h.2.2.2.2.1 t
    have hz := wave_unit h.2.1 ((Lp.memLp y).aemeasurable.mono_ac hbc) h.2.2.2.2.2.1 t
    apply le_csInf (complex_nonempty e _ _)
    rintro _ ⟨H,K,u,v,hHK,hu,hv,rfl⟩
    obtain ⟨hH,hK⟩ := extSlots hHK
    obtain ⟨hpos',_,_⟩ := bareExtremal_euler_equations e hHK
    apply add_le_add
    · refine le_trans ?_ (orbit_estimate e.p_pos hf (hpos'.mono fun _ hp => hp.1) hH.1
        hac hμ x (R.cosine t) _ (R.re t ht') (R.im t ht') (complex_unit e.p_pos hw.1 hw.2).1 hu)
      refine le_trans ?_ (imaginary_bound
        (phase_squares _ _ _ (R.re t ht') (R.im t ht')) h₁ hu)
      rw [norm_smul,Real.norm_of_nonneg ht'.le,real_inner_smul_left]
      exact le_of_eq (by unfold Arc.low Arc.cosine; ring)
    · refine le_trans ?_ (orbit_estimate e.q_pos hg (hpos'.mono fun _ hp => hp.2) hK.1
        hbc hν y (S.cosine t) _ (S.re t ht') (S.im t ht') (complex_unit e.q_pos hz.1 hz.2).1 hv)
      refine le_trans ?_ (imaginary_bound
        (phase_squares _ _ _ (S.re t ht') (S.im t ht')) h₂ hv)
      rw [norm_smul,Real.norm_of_nonneg ht'.le,real_inner_smul_left]
      exact le_of_eq (by unfold Arc.low Arc.cosine; ring)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [div_le_iff₀ (sq_pos_of_pos ht')]
    have hb := complex_le h (wave F x t) (wave G y t) (norm_one (α := ℂ)) (norm_one (α := ℂ))
    simp only [one_mul] at hb
    refine hb.trans_eq ?_
    change mazurDistSq volume _ _ (embed F) + mazurDistSq volume _ _ (embed G) = _
    rw [wave_fixed_distance e.p_pos hf hμ x _ (R.re t ht'),
      wave_fixed_distance e.q_pos hg hν y _ (S.re t ht'),arc_norm_identity R ht',
      arc_norm_identity S ht']
    unfold Arc.high
    ring

end PhaseRecovery

section Rotated

variable {n : ℕ} {e : BareExponents n}

private lemma wave_components {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    (hac : (volume : Measure (Space n)) ≪ μ)
    (F : Space n → ℝ) {x : Ltwo μ} (R : Arc x) {t : ℝ} (ht : 0 < t) :
    (∀ᵐ z, (wave F x t z).re = F z * R.cosine t z) ∧
    (∀ᵐ z, (wave F x t z).im = F z * (t • R.v t) z) := by
  constructor
  · filter_upwards [hac.ae_le (R.re t ht)] with z h
    change R.cosine t z = _ at h
    rw [h]
    simp [wave,re_turn]
  · filter_upwards [hac.ae_le (R.im t ht)] with z h
    simp [wave,h,im_turn]

private lemma split_value {S : CenteredSolution e.toGlobal} {F G : Space n → ℝ}
    (hl : Law e S F G) {f g : Space n → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume)
    {A B : Ltwo S.probU} {D E : Ltwo S.probV}
    (hF : (∀ᵐ z, (f z).re = F z * A z) ∧ (∀ᵐ z, (f z).im = F z * B z))
    (hG : (∀ᵐ z, (g z).re = G z * D z) ∧ (∀ᵐ z, (g z).im = G z * E z)) :
    let c := (sharpSWConstant e).toReal
    let j := swFunctionalComplex e f g
    j.re/c = ⟪A,S.fullOp D⟫_ℝ - ⟪B,S.fullOp E⟫_ℝ ∧
    j.im/c = ⟪A,S.fullOp E⟫_ℝ + ⟪B,S.fullOp D⟫_ℝ := by
  intro c j
  have ha : MemLp (fun z => F z * A z) (ENNReal.ofReal e.p) volume :=
    (Complex.reCLM.comp_memLp' hf).ae_eq hF.1
  have hb : MemLp (fun z => F z * B z) (ENNReal.ofReal e.p) volume :=
    (Complex.imCLM.comp_memLp' hf).ae_eq hF.2
  have hd : MemLp (fun z => G z * D z) (ENNReal.ofReal e.q) volume :=
    (Complex.reCLM.comp_memLp' hg).ae_eq hG.1
  have he : MemLp (fun z => G z * E z) (ENNReal.ofReal e.q) volume :=
    (Complex.imCLM.comp_memLp' hg).ae_eq hG.2
  have hi := swProd_complex_integrable_of_memLp e hf hg
  have h₁ := swProd_real_integrable_of_memLp e ha hd
  have h₂ := swProd_real_integrable_of_memLp e hb he
  have h₃ := swProd_real_integrable_of_memLp e ha he
  have h₄ := swProd_real_integrable_of_memLp e hb hd
  have hc := hl.2.2
  dsimp only [j,c,swFunctionalComplex]
  constructor
  · rw [hc A D,hc B E,← sub_div,swFunctional_eq_integral_prod e h₁,
      swFunctional_eq_integral_prod e h₂,← integral_sub h₁ h₂]
    congr 1
    refine (Complex.reCLM.integral_comp_comm hi).symm.trans (integral_congr_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hF.1.and hF.2),
      Measure.quasiMeasurePreserving_snd.ae (hG.1.and hG.2)] with z hz₁ hz₂
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,hz₁.1,hz₁.2,hz₂.1,hz₂.2]
    ring
  · rw [hc A E,hc B D,← add_div,swFunctional_eq_integral_prod e h₃,
      swFunctional_eq_integral_prod e h₄,← integral_add h₃ h₄]
    congr 1
    refine (Complex.imCLM.integral_comp_comm hi).symm.trans (integral_congr_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hF.1.and hF.2),
      Measure.quasiMeasurePreserving_snd.ae (hG.1.and hG.2)] with z hz₁ hz₂
    simp only [Complex.imCLM_apply,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,hz₁.1,hz₁.2,hz₂.1,hz₂.2]
    ring

private lemma phase_vectors (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Ltwo S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    let c₀ := √((e.p-1)*(e.q-1))
    ∃ (x : Ltwo S.probU) (y : Ltwo S.probV), meanZero x ∧ meanZero y ∧
      0 < ‖x‖ ∧ ‖y‖^2 = ‖x‖^2 ∧ S.fullOp y = (-c₀) • x ∧ (S.fullOp†) x = (-c₀) • y := by
  intro c₀
  have := S.probU_prob
  have := S.probV_prob
  have hd : 0 < Module.finrank ℝ S.linKer := by rw [fullKernelRank S hv]; split <;> omega
  have : Nontrivial S.linKer := Module.nontrivial_of_finrank_pos hd
  obtain ⟨z,hz⟩ := exists_ne (0:S.linKer)
  let x : Ltwo S.probU := z
  let y := (-c₀⁻¹) • (S.fullOp†) x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
  have he : x = (e.P * e.Q) • S.fullOp ((S.fullOp†) x) := S.mem_linKer_iff.mp z.property
  have hpq : 0 < (e.p - 1) * (e.q - 1) := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have hp : 0 < c₀ := Real.sqrt_pos.mpr hpq
  have hq : e.P * e.Q * c₀^2 = 1 := by
    unfold BareExponents.P BareExponents.Q
    dsimp only [c₀]
    rw [Real.sq_sqrt hpq.le,one_div_mul_one_div,one_div,inv_mul_cancel₀ hpq.ne']
  have he' : S.fullOp ((S.fullOp†) x) = c₀^2 • x := by
    calc
      _ = (c₀^2 * (e.P * e.Q)) • S.fullOp ((S.fullOp†) x) := by rw [mul_comm,hq,one_smul]
      _ = _ := by rw [← smul_smul,← he]
  have hx : meanZero x := by
    unfold meanZero
    rw [← inner_const_one]
    have hm := congrArg (fun h => ⟪h,Lp.const 2 S.probU (1:ℝ)⟫_ℝ) he
    rw [real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_right,full_col,
      ContinuousLinearMap.adjoint_inner_left,full_row] at hm
    exact (mul_eq_zero.mp (show (e.P*e.Q-1) * ⟪x,Lp.const 2 S.probU (1:ℝ)⟫_ℝ = 0 by
      linarith only [hm])).resolve_left (sub_pos.mpr e.PQ_gt_one).ne'
  refine ⟨x,y,hx,?_,hn,?_,?_,?_⟩
  · unfold meanZero
    dsimp only [y]
    rw [← inner_const_one,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
      full_row,inner_const_one,show (∫ w, x w ∂S.probU) = 0 from hx,mul_zero]
  · dsimp only [y]
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mul_pow,
      ← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left,he',
      real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc,← mul_pow,
      inv_mul_cancel₀ hp.ne',one_pow,one_mul]
  · dsimp only [y]
    rw [map_smul,he',smul_smul,neg_mul,sq,inv_mul_cancel_left₀ hp.ne']
  · dsimp only [y]
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hp.ne',one_smul]

end Rotated

/-! ## Physical second variation along arbitrary variable phases -/

section PhaseLimit

private lemma modulus_expansion {j : ℝ → ℂ} {c L : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun t => (1 - (j t).re / c) / t^2) (𝓝[>] 0) (𝓝 L))
    (hi : Tendsto (fun t => ((j t).im / c) / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => (1 - ‖j t‖ / c) / t^2) (𝓝[>] 0) (𝓝 L) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := hr.sub ((((ht.pow 2).mul (hr.pow 2)).add (hi.pow 2)).div_const 2)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul,zero_add,zero_div,sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hr ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht'
    have hp : 0 < t := ht'
    have h : (‖j t‖ / c) ^ 2 = ((j t).re / c)^2 + ((j t).im / c)^2 := by
      rw [div_pow,← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_pow,div_pow]
      ring
    have hn := sq_nonneg (1-‖j t‖/c)
    rw [sub_sq,h] at hn
    have he : t^2 * ((1 - (j t).re / c) / t^2)^2 + ((j t).im / c / t)^2 =
        ((1 - (j t).re / c)^2 + ((j t).im / c)^2)/t^2 := by
      field_simp
    rw [he,div_right_comm _ (t^2), ← sub_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [hn]
  · exact .of_forall fun t => div_le_div_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right (Complex.re_le_norm _) hc.le) _)
      (sq_nonneg _)

variable {n : ℕ} {e : BareExponents n}

private lemma cosine_pair {μ ν : Measure (Space n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Ltwo ν →L[ℝ] Ltwo μ)
    (h₁ : C (Lp.const 2 ν (1:ℝ)) = Lp.const 2 μ (1:ℝ))
    (h₂ : (C†) (Lp.const 2 μ (1:ℝ)) = Lp.const 2 ν (1:ℝ))
    {x : Ltwo μ} {y : Ltwo ν} (R : Arc x) (S : Arc y) {t : ℝ} (ht : 0 < t) :
    1 - ⟪R.cosine t,C (S.cosine t)⟫_ℝ =
      t^2 * ((R.high t + S.high t)/2 - ⟪R.u t,C (S.u t)⟫_ℝ) := by
  let a := Lp.const 2 μ (1:ℝ)
  let b := Lp.const 2 ν (1:ℝ)
  have ha : ⟪a,a⟫_ℝ = 1 := by
    rw [inner_const_one,integral_congr_ae (Lp.coeFn_const 2 μ (1:ℝ))]
    simp [Function.const]
  have he : ⟪R.cosine t - a,C (S.cosine t - b)⟫_ℝ =
      t^2 * ⟪R.u t,C (S.u t)⟫_ℝ := by
    have h₃ : R.cosine t - a = t • R.u t := by change a + _ - a = _; abel
    have h₄ : S.cosine t - b = t • S.u t := by change b + _ - b = _; abel
    rw [h₃,h₄,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  change C b = a at h₁
  change (C†) a = b at h₂
  rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left,h₁,ha,
    ← ContinuousLinearMap.adjoint_inner_left C (S.cosine t) a, h₂,
    real_inner_comm (S.cosine t) b] at he
  have hr : 2 * (1 - ⟪R.cosine t,a⟫_ℝ) = t^2 * R.high t := arc_norm_identity R ht
  have hs : 2 * (1 - ⟪S.cosine t,b⟫_ℝ) = t^2 * S.high t := arc_norm_identity S ht
  linarith only [he,hr,hs]

private lemma wave_deficit {S : CenteredSolution e.toGlobal} {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) (hl : Law e S F G)
    {x : Ltwo S.probU} {y : Ltwo S.probV}
    (hx : meanZero x) (hy : meanZero y) :
    Tendsto (fun t => complexDeficit e (wave F x t) (wave G y t) / t^2) (𝓝[>] 0)
      (𝓝 ((‖x‖^2 + ‖y‖^2)/2 + ⟪x,S.fullOp y⟫_ℝ)) := by
  have := S.probU_prob
  have := S.probV_prob
  obtain ⟨R⟩ := lift_arc x
  obtain ⟨T⟩ := lift_arc y
  let j := fun t => swFunctionalComplex e (wave F x t) (wave G y t)
  let c := (sharpSWConstant e).toReal
  let C := S.fullOp
  have hf := (Lp.memLp x).aemeasurable.mono_ac (volume_ac_probU S)
  have hg := (Lp.memLp y).aemeasurable.mono_ac (volume_ac_probV S)
  have he (t : ℝ) (ht : 0 < t) :
      (j t).re/c = ⟪R.cosine t,C (T.cosine t)⟫_ℝ - ⟪t • R.v t,C (t • T.v t)⟫_ℝ ∧
      (j t).im/c = ⟪R.cosine t,C (t • T.v t)⟫_ℝ + ⟪t • R.v t,C (T.cosine t)⟫_ℝ := by
    have hw := wave_unit h.1 hf h.2.2.2.2.1 t
    have hz := wave_unit h.2.1 hg h.2.2.2.2.2.1 t
    exact split_value hl (complex_unit e.p_pos hw.1 hw.2).1 (complex_unit e.q_pos hz.1 hz.2).1
      (wave_components (volume_ac_probU S) F R ht) (wave_components (volume_ac_probV S) G T ht)
  apply modulus_expansion (j := j) (sharpSWConstant_toReal_pos e)
  · have h₁ := (arc_limits R hx).1
    have h₂ := (arc_limits T hy).1
    have hu := R.hu.inner (𝕜 := ℝ) ((C.continuous.tendsto _).comp T.hu)
    have hv := R.hv.inner (𝕜 := ℝ) ((C.continuous.tendsto _).comp T.hv)
    have hlim := ((((h₁.add h₂).div_const 2).sub hu).add hv)
    rw [map_zero,inner_zero_left,sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    dsimp only [Function.comp]
    rw [(he t ht').1,show ∀ a b : ℝ, 1-(a-b) = 1-a+b by intros; ring,
      cosine_pair C (full_row S) (full_col S) R T ht',
      map_smul,real_inner_smul_left,real_inner_smul_right]
    apply (eq_div_iff (sq_pos_of_pos ht').ne').mpr
    ring
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hr : Tendsto R.cosine (𝓝[>] 0) (𝓝 (Lp.const 2 S.probU (1:ℝ))) := by
      unfold Arc.cosine
      simpa using (ht.smul R.hu).const_add (Lp.const 2 S.probU (1:ℝ))
    have hs : Tendsto T.cosine (𝓝[>] 0) (𝓝 (Lp.const 2 S.probV (1:ℝ))) := by
      unfold Arc.cosine
      simpa using (ht.smul T.hu).const_add (Lp.const 2 S.probV (1:ℝ))
    have h₁ := hr.inner (𝕜 := ℝ) ((C.continuous.tendsto _).comp T.hv)
    have h₂ := R.hv.inner (𝕜 := ℝ) ((C.continuous.tendsto _).comp hs)
    have hlim := h₁.add h₂
    have hrow : C (Lp.const 2 S.probV (1:ℝ)) = Lp.const 2 S.probU (1:ℝ) := full_row S
    have hcol : (C†) (Lp.const 2 S.probU (1:ℝ)) = Lp.const 2 S.probV (1:ℝ) := full_col S
    rw [hrow,← ContinuousLinearMap.adjoint_inner_left, hcol, real_inner_comm y,
      inner_const_one,inner_const_one, show (∫ w, x w ∂S.probU) = 0 from hx,
      show (∫ w, y w ∂S.probV) = 0 from hy,add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hpos
    have ht' : 0 < t := hpos
    dsimp only [Function.comp]
    rw [(he t ht').2,map_smul,real_inner_smul_left,real_inner_smul_right]
    apply (eq_div_iff ht'.ne').mpr
    ring

private lemma directional_limits {S : CenteredSolution e.toGlobal} {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) (hl : Law e S F G)
    {x : Ltwo S.probU} {y : Ltwo S.probV} (hx : meanZero x) (hy : meanZero y)
    (hn : 0 < ‖x‖^2 + ‖y‖^2) :
    let z := fun t => (wave F x t,wave G y t)
    let d := fun t => complexMazurDistSq e (z t).1 (z t).2
    let D := fun t => complexDeficit e (z t).1 (z t).2
    (∀ t, AEMeasurable (z t).1 volume ∧ AEMeasurable (z t).2 volume ∧
      eLpNorm (z t).1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm (z t).2 (ENNReal.ofReal e.q) volume = 1) ∧
    (∀ᶠ t in 𝓝[>] 0, 0 < d t) ∧ Tendsto d (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => d t / t^2) (𝓝[>] 0) (𝓝 (‖x‖^2 + ‖y‖^2)) ∧
    Tendsto (fun t => D t / d t) (𝓝[>] 0)
      (𝓝 (((‖x‖^2 + ‖y‖^2)/2 + ⟪x,S.fullOp y⟫_ℝ) / (‖x‖^2 + ‖y‖^2))) := by
  intro z d D
  have := S.probU_prob
  have := S.probV_prob
  obtain ⟨R⟩ := lift_arc x
  obtain ⟨T⟩ := lift_arc y
  have hd : Tendsto (fun t => d t / t^2) (𝓝[>] 0) (𝓝 (‖x‖^2 + ‖y‖^2)) :=
    wave_distance h (volume_ac_probU S) (volume_ac_probV S) hl.1 hl.2.1 R T hx hy
  refine ⟨?_,?_,?_,hd,?_⟩
  · intro t
    have hf := wave_unit h.1 ((Lp.memLp x).aemeasurable.mono_ac (volume_ac_probU S))
      h.2.2.2.2.1 t
    have hg := wave_unit h.2.1 ((Lp.memLp y).aemeasurable.mono_ac (volume_ac_probV S))
      h.2.2.2.2.2.1 t
    exact ⟨hf.1,hg.1,hf.2,hg.2⟩
  · filter_upwards [self_mem_nhdsWithin,hd.eventually (lt_mem_nhds hn)] with t ht hp
    have he := (lt_div_iff₀ (sq_pos_of_pos (show 0 < t from ht))).mp hp
    rwa [zero_mul] at he
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := hd.mul (ht.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (sq_pos_of_pos (show 0 < t from ht)).ne'
  · refine ((wave_deficit h hl hx hy).div hd hn.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_div_div_cancel_right₀ (sq_pos_of_pos (show 0 < t from ht)).ne' _ _

/-- A positive-parameter family bounds every local lower coefficient. -/
private lemma compare_arc {X : Type*} {U : X → Prop} {d D : X → ℝ} {c l : ℝ}
    {z : ℝ → X} (hl : LocalLower U D d c) (hu : ∀ t, U (z t))
    (hp : ∀ᶠ t in 𝓝[>] 0, 0 < d (z t)) (hz : Tendsto (fun t => d (z t)) (𝓝[>] 0) (𝓝 0))
    (he : Tendsto (fun t => D (z t) / d (z t)) (𝓝[>] 0) (𝓝 l)) : c ≤ l := by
  by_contra! h
  obtain ⟨δ,hδ,hb⟩ := hl ((c-l)/2) (half_pos (sub_pos.mpr h))
  have hs : l < c - (c-l)/2 := by linarith
  obtain ⟨t,ht,hd,h₁⟩ := (hp.and ((hz.eventually (gt_mem_nhds hδ)).and
    (he.eventually (gt_mem_nhds hs)))).exists
  exact h₁.not_ge ((le_div_iff₀ ht).mpr (hb (z t) (hu t) ht hd))

end PhaseLimit

/-- Exact physical recovery in the imaginary block. The distance is to
all pairs of rotated optimizers. The two generators lie in the first
centered singular pair, with opposite signs. The limit holds along the
entire positive parameter, so any positive null sequence suffices after
discarding finitely many terms. -/
theorem bare_local_bianchi_egnell_phase {n : ℕ} (e : BareExponents n) :
    let c₀ := √((e.p - 1)*(e.q - 1))
    let U := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      1 - ‖∫ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        z.1 w.1 * (swKernel n e.α e.β e.γ w.1 w.2 : ℂ) * z.2 w.2 ∂volume.prod volume‖ /
          (sharpSWConstant e).toReal
    let M := fun (p : ℝ) (a : ℂ) => ‖a‖ ^ (p/2-1) • a
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      sInf {r : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
        IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        r = (∫ x, ‖M e.p (z.1 x) - M e.p (u * F x)‖ ^ 2) +
          (∫ y, ‖M e.q (z.2 y) - M e.q (v * G y)‖ ^ 2)}
    0 < (1-c₀)/2 ∧
    ∃ V W F G, IsBarePotentialSystem e V W ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e V W F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (∀ w : EuclideanSpace ℝ (Fin n) → ℝ, (∫ i, w i ∂μ) = ∫ i, w i * F i ^ e.p) ∧
        (∀ w : EuclideanSpace ℝ (Fin n) → ℝ, (∫ i, w i ∂ν) = ∫ i, w i * G i ^ e.q) ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ i ∂volume, C k i =
            (∫ j, swKernel n e.α e.β e.γ i j * (W j ^ e.Q * k j)) / V i) ∧
          (∫ i, x i ∂μ) = 0 ∧ (∫ j, y j ∂ν) = 0 ∧
          0 < ‖x‖ ∧ ‖y‖^2 = ‖x‖^2 ∧ C y = (-c₀) • x ∧ (C†) x = (-c₀) • y ∧
          let z := fun t : ℝ =>
            ((fun i => (F i:ℂ) * Complex.exp (Complex.I * ((t * x i : ℝ):ℂ))),
             (fun j => (G j:ℂ) * Complex.exp (Complex.I * ((t * y j : ℝ):ℂ))))
          (∀ t, U (z t)) ∧ (∀ᶠ t in 𝓝[>] 0, 0 < d (z t)) ∧
          Tendsto (fun t => d (z t)) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun t => d (z t)/t^2) (𝓝[>] 0) (𝓝 (‖x‖^2 + ‖y‖^2)) ∧
          Tendsto (fun t => D (z t) / d (z t)) (𝓝[>] 0) (𝓝 ((1-c₀)/2)) := by
  intro c₀ U D M d
  obtain ⟨S,F,G,h₀,h,hN,hv,hl⟩ := existsLaw e
  obtain ⟨x,y,hx,hy,hp,hn,hx',hy'⟩ := phase_vectors S hv
  refine ⟨div_pos (sub_pos.mpr (critical_lt_one e)) two_pos,S.U,S.V,F,G,h₀,h,hN,
    S.probU,S.probV,S.probU_prob,S.probV_prob,hl.1,hl.2.1,S.fullOp,x,y,fullOp_bare_ae S,
    hx,hy,hp,hn,hx',hy',?_⟩
  intro z
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg ‖y‖)
  obtain ⟨hu,hpos,hd0,hd₂,hlim⟩ := directional_limits h hl hx hy hd
  refine ⟨hu,hpos,hd0,hd₂,?_⟩
  have he : ((‖x‖^2 + ‖y‖^2)/2 + ⟪x,S.fullOp y⟫_ℝ) / (‖x‖^2 + ‖y‖^2) = (1-c₀)/2 := by
    apply (div_eq_iff hd.ne').mpr
    change S.fullOp y = (-c₀) • x at hx'
    rw [hx',real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  rw [he] at hlim
  exact hlim

private lemma phase_bound {n : ℕ} {e : BareExponents n} {c : ℝ}
    (hc : LocalLower (fun z : (Space n → ℂ) × (Space n → ℂ) =>
        AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
        eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
        eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1)
      (fun z => complexDeficit e z.1 z.2) (fun z => complexMazurDistSq e z.1 z.2) c) :
    c ≤ (1 - √((e.p-1)*(e.q-1)))/2 := by
  obtain ⟨_,V,W,F,G,_,_,_,μ,ν,_,_,_,_,C,x,y,_,_,_,_,_,_,_,h⟩ :=
    bare_local_bianchi_egnell_phase e
  exact compare_arc (z := fun t => (wave F x t,wave G y t)) hc h.1 h.2.1 h.2.2.1 h.2.2.2.2

end Waves

/-! ## Positivity for unrestricted pairs at every order

The all-order kernel calculation also identifies the modes needed by
the physical compactness argument of TwoSlotStability. We give its
normalization and contradiction argument with all-order uniqueness.
-/

section AllOrders

open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {e : BareExponents n}

private lemma identify_modes (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Lp ℝ 2 S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2)
    (W : Lp ℝ 2 S.probU) (hW : W ∈ S.linKer) :
    ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d := by
  obtain ⟨_,hwt,hun⟩ := fullKernelData S hv
  by_cases hw : 0 < e.β + e.γ
  · rw [hwt hw] at hW
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hW
    refine ⟨a, 0, fun _ => rfl, ?_⟩
    rw [← ha]
    filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode),
      dilation_ae S] with x hx hx'
    simp [mode, hx, hx', OddReflection.score]
  have hb : e.toGlobal.β = 0 := by change e.β = 0; linarith [e.hβ, e.hγ]
  have hg : e.toGlobal.γ = 0 := by change e.γ = 0; linarith [e.hβ, e.hγ]
  rw [hun hb hg] at hW
  obtain ⟨⟨d,a⟩, ha⟩ := hW
  change S.transMode hb hg d + a • S.dilationMode = W at ha
  refine ⟨a, d, fun h => (hw h).elim, ?_⟩
  rw [← ha]
  filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_add (S.transMode hb hg d) (a • S.dilationMode)),
    S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode), dilation_ae S,
    S.volume_ac_probU.ae_eq (S.transMode_ae hb hg d)] with x hx h₁ h₂ h₃
  simp only [mode, hx, Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]

section Transfer

open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

private lemma model_apply {n : ℕ} {e : BareExponents n} {S : CenteredSolution e.toGlobal}
    {f g : Space n → ℝ} (h : IsBareExtremal e f g) (hN : IsCenteredNormalization e S.U S.V f g)
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hL : Law e S f g)
    (P : ∀ μ ν : Measure (Space n), (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) → Prop)
    (hP : ∀ D : DisplacementLaw e.toGlobal (Space n), Regular D → D.μ ≪ volume →
      D.ν ≪ volume → D.F = TwoSlot.Physical.profile S →
      (∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
        ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d) →
      P D.μ D.ν D.C) :
    P S.probU S.probV S.fullOp := by
  obtain ⟨hμ,hν,hj⟩ := hL
  have hfg := (BareBridge.isBareExtremal_iff_global_extremal e f g).mp h
  have hn := hN.2
  rw [← mass_eq_integral S] at hn
  have hf := hn.mono fun _ h => h.1
  have hg := hn.mono fun _ h => h.2
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have h₁ : f =ᵐ[volume] (profile S).1 := by
    filter_upwards [hf, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [TwoSlot.Physical.profile, abs_of_pos (S.regU.pos x hx')]; rfl)
  have h₂ : g =ᵐ[volume] (profile S).2 := by
    filter_upwards [hg, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [TwoSlot.Physical.profile, abs_of_pos (S.regV.pos x hx')]; rfl)
  have he := congr_extremal (g := profile S) hfg h₁ h₂
  obtain ⟨_, hu, hw⟩ := bareExtremal_euler_equations e
    ((BareBridge.isBareExtremal_iff_global_extremal e _ _).mpr he)
  rw [BareBridge.sharpSWConstant_eq_global_sharp] at hu hw
  let D : DisplacementLaw e.toGlobal (Space n) := {
    ρ := id
    meas := measurable_id
    F := profile S
    ext := he
    measF := measurable_const.mul ((continuous_abs.measurable.comp S.regU.meas).pow_const _)
    measG := measurable_const.mul ((continuous_abs.measurable.comp S.regV.meas).pow_const _)
    nn := fun x => ⟨mul_nonneg (Real.rpow_nonneg S.mass_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _),
      mul_nonneg (Real.rpow_nonneg S.mass_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)⟩
    pos := fun x hx => ⟨mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regU.pos x hx).ne') _),
      mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regV.pos x hx).ne') _)⟩
    eul1 := hu
    eul2 := hw
    μ := S.probU
    ν := S.probV
    probμ := S.probU_prob
    probν := S.probV_prob
    C := S.fullOp
    compactC := fullCompact S
    left := fun w _ => by
      rw [hμ]
      exact integral_congr_ae (h₁.mono fun x hx => by dsimp only; rw [hx]; rfl)
    right := fun w _ => by
      rw [hν]
      exact integral_congr_ae (h₂.mono fun y hy => by dsimp only; rw [hy]; rfl)
    joint := by
      intro h k _ _ u v uh vk _ _
      rw [hj,swFunctional_eq_global_pairing,BareBridge.sharpSWConstant_eq_global_sharp]
      change _ = sharpConst e.toGlobal * (_ / sharpConst e.toGlobal)
      rw [mul_div_cancel₀ _ (sharpConst_pos _).ne']
      apply congr_pairing
      · filter_upwards [h₁, S.volume_ac_probU.ae_eq uh] with x hx hx'
        dsimp only [id_eq]; rw [hx, hx']
      · filter_upwards [h₂, S.volume_ac_probV.ae_eq vk] with y hy hy'
        dsimp only [id_eq]; rw [hy, hy']
  }
  apply hP D ⟨rfl, S.volume_ac_probU, S.volume_ac_probV, hv, ?_⟩ S.probU_ac S.probV_ac
    rfl (fun W hW => identify_modes S hv W (S.mem_linKer_iff.mpr hW))
  intro W hW
  change (∫ x, S.fullOp ((S.fullOp†) W) x ∂S.probU) = 0
  rw [← inner_const_one, ← ContinuousLinearMap.adjoint_inner_right, full_col S,
    ContinuousLinearMap.adjoint_inner_left, full_row S, inner_const_one]
  exact hW

end Transfer

private lemma physical_model (e : BareExponents n) :
    ∃ (S : CenteredSolution e.toGlobal) (D : DisplacementLaw e.toGlobal (Space n)),
      Regular D ∧ D.μ ≪ volume ∧ D.F = TwoSlot.Physical.profile S ∧
      ∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
        ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d := by
  obtain ⟨S,f,g,_,h,hN,hv,hL⟩ := existsLaw e
  refine model_apply h hN hv hL (fun _ _ _ =>
    ∃ (S : CenteredSolution e.toGlobal) (D : DisplacementLaw e.toGlobal (Space n)),
      Regular D ∧ D.μ ≪ volume ∧ D.F = TwoSlot.Physical.profile S ∧
      ∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
        ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d) ?_
  exact fun D R hac _ hF hm => ⟨S,D,R,hac,hF,hm⟩

private lemma all_orbit (E : Exponents n) {F G : Pair n} (hF : E.extremal F)
    (hG : E.extremal G) : E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) F G := by
  rcases le_total E.α 2 with h|h
  · exact orbit_of_extremal h hF hG
  · exact HighOrderGlobal.extremal_unique E h hF hG

variable {E : Exponents n} {D : DisplacementLaw E (Space n)}

private lemma normalize_near {F : Pair n} (hF : E.extremal F)
    {z : Pair n} (hz : PositiveUnit E z) (hd : 0 < distanceSq E z)
    {a : ℝ} (ha : 1 < a) :
    ∃ w : Pair n, PositiveUnit E w ∧ deficit E w = deficit E z ∧
      distanceSq E z ≤ distanceSq E w ∧ TwoSlot.Physical.cost E w F ≤ a * distanceSq E z := by
  have hb : distanceSq E z < a * distanceSq E z := lt_mul_of_one_lt_left hd ha
  obtain ⟨_, ⟨G, hG, rfl⟩, hg⟩ := exists_lt_of_csInf_lt ((optimizers_ne E).image _) hb
  obtain ⟨ρ, hρ, b, hb, h₁, h₂⟩ := all_orbit E hG hF
  let w := shift b (dilatePair E ρ z)
  let H := shift b (dilatePair E ρ G)
  refine ⟨w, positive_shift _ (positive_dilate hρ hz), by
    unfold deficit w
    rw [pairing_shift E hb, pairing_dilate E hρ],
    (distanceSq_dilate E hρ z).symm.le.trans (lower_shift hb _), ?_⟩
  have he : TwoSlot.Physical.cost E w F = TwoSlot.Physical.cost E w H := by
    apply congrArg₂ (· + ·)
    · exact integral_congr_ae (h₁.mono fun x hx => by dsimp [H, shift, dilatePair]; rw [hx])
    · exact integral_congr_ae (h₂.mono fun x hx => by dsimp [H, shift, dilatePair]; rw [hx])
  rw [he, cost_shift, cost_dilate E hρ]
  exact hg.le

private lemma local_from_tangent (R : Regular D)
    (hac : D.μ ≪ volume) (htan : Tangent D) : SmoothDependence.LocalLower E {z | PositiveUnit E z} := by
  by_contra hn
  unfold SmoothDependence.LocalLower at hn
  push Not at hn
  let δ : ℕ → ℝ := fun i => 1 / ((i:ℝ) + 1)
  have hp : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ i, ∃ z : Pair n, PositiveUnit E z ∧ 0 < TwoSlot.Physical.cost E z D.F ∧
      TwoSlot.Physical.cost E z D.F ≤ 2 * δ i ∧ TwoSlot.Physical.cost E z D.F ≤ 2 * distanceSq E z ∧
      deficit E z ≤ δ i * TwoSlot.Physical.cost E z D.F := by
    intro i
    obtain ⟨w, hw, hw₁, hw₂⟩ := hn (δ i) (hp i) (δ i) (hp i)
    change PositiveUnit E w at hw
    have hd : 0 < distanceSq E w :=
      pos_of_mul_pos_right (((physical_bounds hw.1).1.1).trans_lt hw₂) (hp i).le
    obtain ⟨z, hz, hdef, hdw, hc⟩ := normalize_near D.ext hw hd (by norm_num : (1:ℝ) < 2)
    have hle := hdw.trans (cost_lower D.ext z)
    exact ⟨z, hz, hd.trans_le hle, hc.trans (by gcongr), hc.trans (by gcongr),
      hdef.le.trans (hw₂.le.trans (mul_le_mul_of_nonneg_left hle (hp i).le))⟩
  choose z hz hc hδc hd hf using hex
  let ε : ℕ → ℝ := fun i => Real.sqrt (TwoSlot.Physical.cost E (z i) D.F)
  have he : ∀ i, 0 < ε i := fun i => Real.sqrt_pos.mpr (hc i)
  have heq : ∀ i, ε i ^ 2 = TwoSlot.Physical.cost E (z i) D.F := fun i => Real.sq_sqrt (hc i).le
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hb : Tendsto (fun i => 2 * δ i) atTop (𝓝 0) := by simpa using hδ.const_mul 2
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun i => (hc i).le) hδc
    simpa only [Real.sqrt_zero] using ht.sqrt
  have hm : Tendsto (fun i => TwoSlot.Physical.cost E (z i) D.F / ε i ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun i => by rw [heq, div_self (hc i).ne']
  have hdef : Tendsto (fun i => deficit E (z i) / ε i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun i =>
      div_nonneg (physical_bounds (hz i).1).1.1 (sq_nonneg _)) (fun i => ?_)
    rw [heq]; exact (div_le_iff₀ (hc i)).mpr (hf i)
  obtain ⟨φ, W, Z, u, v, hφ, huv, hu, hv, _, hW, hZ⟩ :=
    flat R hz he hε (fun i => (heq i).ge) hm hdef
  exact no_escape R hac htan (z := z ∘ φ) (ε := ε ∘ φ)
    (fun i => hz _) (fun i => he _) (hε.comp hφ.tendsto_atTop)
    (fun i => (heq (φ i)).le.trans (hd _)) huv hu hv hW hZ

private lemma positive_local (e : BareExponents n) :
    SmoothDependence.LocalLower e.toGlobal {z | PositiveUnit e.toGlobal z} := by
  obtain ⟨S, D, R, hac, hF, hm⟩ := physical_model e
  exact local_from_tangent R hac (tangent_of_modes S hF hm R)

private lemma nonneg_global (e : BareExponents n) :
    ∃ c > (0:ℝ), ∀ f g, e.toGlobal.unitPair (f,g) →
      (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨c,hc,_,hglob⟩ := global_of_local (positive_local e)
  refine ⟨c,hc,?_⟩
  intro f g hu hf hg
  rw [BareBridge.bareMazurDistSq_eq_smooth,BareBridge.bianchiEgnellDeficit_eq_smooth]
  exact (hglob (f,g) ⟨hu,hf.and hg⟩).1

private lemma unique_all (e : BareExponents n)
    (F G H K : Space n → ℝ) (ha : IsBareExtremal e F G)
    (hb : IsBareExtremal e H K) : SameNormalizedOrbit e F G H K :=
  (sameNormalizedOrbit_iff_global_orbit e F G H K).mpr
    (all_orbit e.toGlobal
      ((BareBridge.isBareExtremal_iff_global_extremal e F G).mp ha)
      ((BareBridge.isBareExtremal_iff_global_extremal e H K).mp hb))

private lemma signed_global (e : BareExponents n) :
    ∃ c > (0:ℝ), ∀ f g, e.toGlobal.unitPair (f,g) →
      c * signedRealMazurDistSq e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨F,G,hFG,_,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨_,hc,h⟩ := nonneg_global e
  obtain ⟨a, ha, _, _, hfg⟩ := ComplexExt.real_bianchi_egnell_of_nonneg e
    ⟨F, G, hFG⟩ (unique_all e) hc
    (fun f g hf hg h₁ h₂ h₃ h₄ =>
      h f g ((unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hf,hg,h₃,h₄⟩) h₁ h₂)
  refine ⟨a,ha,?_⟩
  intro f g hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mp hu
  exact (hfg f g h₁ h₂ h₃ h₄).1

private lemma complex_global (e : BareExponents n) :
    ∃ c > (0:ℝ), ∀ f g, AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      c * complexMazurDistSq e f g ≤ complexDeficit e f g := by
  obtain ⟨F,G,hFG,_,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨_,hc,h⟩ := nonneg_global e
  obtain ⟨a, ha, _, _, hfg⟩ := ComplexExt.complex_bianchi_egnell_of_nonneg e
    ⟨F, G, hFG⟩ (unique_all e) hc
    (fun f g hf hg h₁ h₂ h₃ h₄ =>
      h f g ((unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hf,hg,h₃,h₄⟩) h₁ h₂)
  exact ⟨a,ha,fun f g h₁ h₂ h₃ h₄ => (hfg f g h₁ h₂ h₃ h₄).1⟩

end AllOrders
/-! ## Exact local coefficients on the physical unit spheres -/

section Variational
variable {X : Type*}

private lemma physical_limit {U : X → Prop} {D d : X → ℝ} {k : ℝ}
    (hD : ∃ a > (0:ℝ), ∀ x, U x → a * d x ≤ D x) (htest : UpperTests U D d k) :
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ x, U x → 0 < d x → d x < δ → a * d x ≤ D x}
    0 < c ∧ c ≤ k ∧ LocalLower U D d c ∧ SequenceAt U D d c := by
  let A := {a : ℝ | ∃ δ > (0:ℝ), ∀ x, U x → 0 < d x → d x < δ → a * d x ≤ D x}
  obtain ⟨b,hb₀,hbD⟩ := hD
  have hz : b ∈ A := ⟨1,zero_lt_one,fun x hx _ _ => hbD x hx⟩
  have hle : ∀ a ∈ A, a ≤ k := by
    rintro a ⟨δ,hδ,hl⟩
    by_contra! h
    obtain ⟨x,hx,hd,hd',hu⟩ := htest δ hδ a h
    exact hu.not_ge (hl x hx hd hd')
  have hb : BddAbove A := ⟨k,fun _ => hle _⟩
  let c := sSup A
  have hc : 0 < c := hb₀.trans_le (le_csSup hb hz)
  have hck : c ≤ k := csSup_le ⟨b,hz⟩ (fun _ => hle _)
  have hl : LocalLower U D d c := by
    intro ε hε
    obtain ⟨a,⟨δ,hδ,ha⟩,he⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨b,hz⟩)
      (show c - ε < sSup A from sub_lt_self _ hε)
    exact ⟨δ,hδ, fun x hx hd hd' =>
      (mul_le_mul_of_nonneg_right he.le hd.le).trans (ha x hx hd hd')⟩
  refine ⟨hc,hck,hl,sequence_of_bounds hl ?_⟩
  intro δ hδ l hlc
  by_contra! hn
  exact hlc.not_ge (le_csSup hb (show l ∈ A from ⟨δ,hδ,hn⟩))

end Variational

private lemma exact_package {X : Type*} (U R : X → Prop) (D d : X → ℝ) (k : ℝ)
    (hk : 0 < k) (hD : ∃ a > (0:ℝ), ∀ x, U x → a * d x ≤ D x)
    (hK : ∀ x, U x → R x → k * d x ≤ D x)
    (htest : UpperTests (fun x => U x ∧ R x) D d k) :
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ x, U x → 0 < d x → d x < δ → a * d x ≤ D x}
    (0 < k ∧ (∀ x, U x → R x → k * d x ≤ D x) ∧
      SequenceAt (fun x => U x ∧ R x) D d k) ∧
    0 < c ∧ c ≤ k ∧ LocalLower U D d c ∧ SequenceAt U D d c := by
  refine ⟨⟨hk,hK,sequence_of_bounds ?_ htest⟩,physical_limit hD ?_⟩
  · intro ε hε
    refine ⟨1,zero_lt_one,?_⟩
    rintro x ⟨hu,hr⟩ hd _
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hd.le).trans (hK x hu hr)
  · intro δ hδ l hl
    obtain ⟨x,hx,ht⟩ := htest δ hδ l hl
    exact ⟨x,hx.1,ht⟩

/-- Nonnegative pairs. Here d denotes the *squared* orbit distance.
The scalar threshold k is sharp on the union of the one-component
slices R. On the full unit sphere c is the positive supremum of local
lower bounds. Each coefficient has a matching sequence. The spectral
identification of c is separate from this variational characterization. -/
private theorem positive_local_exact_nonneg {n : ℕ} (e : BareExponents n) :
    let B := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let U := fun z => B z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = F ∨ z.2 = G)
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bianchiEgnellDeficit e z.1 z.2
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bareMazurDistSq e z.1 z.2
    let κ := fun p : ℝ => min 1 (p-1) / p
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c) := by
  intro B U R D d κ k c
  have hk : 0 < k := lt_min (kappa_pos e.hp) (kappa_pos e.hq)
  apply exact_package U R D d k hk
  · obtain ⟨a,ha,hD⟩ := nonneg_global e
    refine ⟨a,ha,?_⟩
    rintro ⟨f,g⟩ ⟨hu,hf,hg⟩
    exact hD f g ((unitPair_iff_eLpNorm_eq_one e f g).mpr hu) hf hg
  · rintro ⟨f,g⟩ ⟨hu,hf,hg⟩ ⟨F,G,h,hfg⟩
    have hz : SmoothDependence.PositiveUnit e.toGlobal (f,g) :=
      ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr hu, hf.and hg⟩
    change k * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g
    rw [BareBridge.bareMazurDistSq_eq_smooth, BareBridge.bianchiEgnellDeficit_eq_smooth]
    exact (SmoothDependence.stability_one_slot hz
      ((BareBridge.isBareExtremal_iff_global_extremal e F G).mp h) hfg).2.1
  · intro δ hδ l hl
    obtain ⟨f,g,hu,hr,hd,hd',h⟩ := spike_test e false hδ hl
    have hle := signed_le_bare e f g
    exact ⟨(f,g),⟨⟨(unitPair_iff_eLpNorm_eq_one e f g).mp hu.1,hu.2 rfl⟩,hr⟩,
      hd.trans_le hle,hd',h.trans_le (mul_le_mul_of_nonneg_left hle (hk.trans hl).le)⟩

/-- Signed real pairs. Here d denotes the *squared* orbit distance.
The scalar threshold k is sharp on the union of the one-component
slices R. On the full unit sphere c is the positive supremum of local
lower bounds. Each coefficient has a matching sequence. The spectral
identification of c is separate from this variational characterization. -/
private theorem positive_local_exact_real {n : ℕ} (e : BareExponents n) :
    let U := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = F ∨ z.2 = G)
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bianchiEgnellDeficit e z.1 z.2
    let M := fun (p : ℝ) (a : ℝ) => ‖a‖ ^ (p/2-1) • a
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      sInf {r : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
        IsBareExtremal e F G ∧ u ∈ ({-1,1} : Set ℝ) ∧ v ∈ ({-1,1} : Set ℝ) ∧
        r = (∫ x, ‖M e.p (z.1 x) - M e.p (u * F x)‖ ^ 2) +
          (∫ y, ‖M e.q (z.2 y) - M e.q (v * G y)‖ ^ 2)}
    let κ := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2/p + (1 - 1/p) - (-1)*s^(2/p)) / (1+s)^2) '' Ici 0)
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c) := by
  intro U R D M d κ k c
  have hk : 0 < k := lt_min (kappaSigned_pos e.hp) (kappaSigned_pos e.hq)
  apply exact_package U R D d k hk
  · obtain ⟨a,ha,hD⟩ := signed_global e
    refine ⟨a,ha,?_⟩
    rintro ⟨f,g⟩ hu
    exact hD f g ((unitPair_iff_eLpNorm_eq_one e f g).mpr hu)
  · rintro ⟨f,g⟩ hu hr
    exact embedded_fixed ((unitPair_iff_eLpNorm_eq_one e f g).mpr hu) hr
  · intro δ hδ l hl
    obtain ⟨f,g,hu,hr,hd,hd',h⟩ := spike_test e true hδ hl
    exact ⟨(f,g),⟨(unitPair_iff_eLpNorm_eq_one e f g).mp hu.1,hr⟩,hd,
      (signed_le_bare e f g).trans_lt hd',h⟩

/-- Complex pairs. Here d denotes the *squared* orbit distance.
The scalar threshold k is sharp on the union of the one-component
slices R. On the full unit sphere c is the positive supremum of local
lower bounds. Each coefficient has a matching sequence. The spectral
identification of c is separate from this variational characterization. -/
private theorem positive_local_exact_complex {n : ℕ} (e : BareExponents n) :
    let U := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = (fun x => (F x : ℂ)) ∨ z.2 = (fun x => (G x : ℂ)))
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      1 - ‖∫ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        z.1 w.1 * (swKernel n e.α e.β e.γ w.1 w.2 : ℂ) * z.2 w.2 ∂volume.prod volume‖ /
          (sharpSWConstant e).toReal
    let M := fun (p : ℝ) (a : ℂ) => ‖a‖ ^ (p/2-1) • a
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      sInf {r : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
        IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        r = (∫ x, ‖M e.p (z.1 x) - M e.p (u * F x)‖ ^ 2) +
          (∫ y, ‖M e.q (z.2 y) - M e.q (v * G y)‖ ^ 2)}
    let κ := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2/p + (1 - 1/p) - (-1)*s^(2/p)) / (1+s)^2) '' Ici 0)
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧ c ≤ (1 - √((e.p-1)*(e.q-1)))/2 ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c) := by
  intro U R D M d κ k c
  have hk : 0 < k := lt_min (kappaSigned_pos e.hp) (kappaSigned_pos e.hq)
  have hp : ∃ a > (0:ℝ), ∀ z, U z → a * d z ≤ D z := by
    obtain ⟨a,ha,hD⟩ := complex_global e
    exact ⟨a,ha,fun z h => hD z.1 z.2 h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  suffices (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      SequenceAt (fun z => U z ∧ R z) D d k) ∧
      0 < c ∧ c ≤ k ∧ LocalLower U D d c ∧ SequenceAt U D d c from
    ⟨this.1,this.2.1,this.2.2.1,phase_bound (e := e) this.2.2.2.1,this.2.2.2⟩
  apply exact_package U R D d k hk hp
  · rintro ⟨f,g⟩ ⟨hm,hn,hf,hg⟩ hr
    exact complex_fixed (e := e) (complex_unit e.p_pos (f := f) hm hf)
      (complex_unit e.q_pos (f := g) hn hg) hr
  · intro δ hδ l hl
    obtain ⟨f,g,hu,⟨F,G,hFG,hfg⟩,hd,hd',h⟩ := spike_test e true hδ hl
    obtain ⟨_,_,hf,hg⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mp hu.1
    have he := complex_eq_signed hu.1
    rw [← he] at hd h
    rw [← embed_deficit hu.1] at h
    exact ⟨(embed f,embed g),
      ⟨⟨(embed_mem hu.1.1).1.aemeasurable,(embed_mem hu.1.2.1).1.aemeasurable,
        embed_norm.trans hf,embed_norm.trans hg⟩,
        F,G,hFG,hfg.imp (congrArg embed) (congrArg embed)⟩,
      hd,he.trans_lt ((signed_le_bare e f g).trans_lt hd'),h⟩

/-- On the four-dimensional conformal diagonal the physical nonnegative
test ratios are smaller than *every* degree l ≥ 2 real block in the
Pochhammer formula. The comparison makes no completeness assumption
about a spherical harmonic expansion. -/
theorem bare_concentration_below_harmonic_blocks :
    let e := liebDiagonalExponents 4 (by decide) 3 (by norm_num) (by norm_num)
    let σ := fun l => (ascPochhammer ℝ l).eval ((4 - e.α)/2) /
      (ascPochhammer ℝ l).eval ((4 + e.α)/2)
    let d := 2*(e.p-1)/e.p^2
    (∀ l : ℕ, 2 ≤ l → ∀ x y : ℝ, x^2 + y^2 = 1 →
      7/48 ≤ d * x^2 + d * y^2 - 4 * σ l / e.p^2 * x * y) ∧
    ∀ δ > (0:ℝ), ∃ f g : EuclideanSpace ℝ (Fin 4) → ℝ,
      AEMeasurable f volume ∧ AEMeasurable g volume ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
      (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      0 < bareMazurDistSq e f g ∧ bareMazurDistSq e f g < δ ∧
      bianchiEgnellDeficit e f g / bareMazurDistSq e f g < 7/48 := by
  intro e σ d
  constructor
  · intro l hl x y hxy
    have hα : 0 < e.α := by norm_num [e,liebDiagonalExponents]
    have hn : e.α < ((4 : ℕ) : ℝ) := by norm_num [e,liebDiagonalExponents]
    have hf (m : ℕ) : σ m = conformalEig 4 e.α m := by norm_num [σ,conformalEig]
    have hlim := (conformalEig_strictAnti hα hn).antitone hl
    have hs : σ l ≤ 1/21 := (hf l).trans_le (hlim.trans_eq
      ((hf 2).symm.trans concentration_strict_example.1))
    have hs' := (conformalEig_pos hα hn l).trans_eq (hf l).symm
    have hd : d = 7/32 := by norm_num [d,e,liebDiagonalExponents]
    have hp : e.p = 8/7 := by norm_num [e,liebDiagonalExponents]
    rw [hd,hp]
    have hx : x*y ≤ 1/2 := by nlinarith [sq_nonneg (x-y)]
    have hle := (mul_le_mul_of_nonneg_left hx hs'.le).trans
      (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1/2))
    linear_combination 49/16 * hle - 7/32 * hxy
  · intro δ hδ
    have h : min (scalar false e.p) (scalar false e.q) < 7/48 := by
      norm_num [scalar,kappa,e,liebDiagonalExponents,min_def]
    obtain ⟨f,g,hu,_,hd,hδ',hD⟩ := spike_test e false hδ h
    obtain ⟨hm,hk,hf,hg⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mp hu.1
    have he := signed_le_bare e f g
    exact ⟨f,g,hm,hk,hf,hg,(hu.2 rfl).1,(hu.2 rfl).2,hd.trans_le he,hδ',
      (div_lt_iff₀ (hd.trans_le he)).mpr (hD.trans_le
        (mul_le_mul_of_nonneg_left he (by norm_num)))⟩

open scoped RealInnerProductSpace

/-! ## The relaxed scalar estimate on the range of the perturbations

The argument of StabilityFull.slot_relaxed_liminf only uses the scalar
inequality on the range of each perturbation. Keeping this quantifier
is essential for the nonnegative coefficient.
-/

section Slot
set_option maxHeartbeats 1900000

private lemma restricted_slot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q κ α : ℝ} (hq : 1 < q)
    (hκ_dq : κ ≤ HlsLean.Stability.dq q) (hκ_half : κ ≤ 1 / 2)
    {h : ℕ → X → ℂ} {ε : ℕ → ℝ} {W_re W_im : X → ℝ}
    (hκ_pt : ∀ j x, κ * ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ≤
      mazurCostC q (1 + h j x))
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hw_mem : ∀ j, MemLp (fun x => HlsLean.Stability.mazur q (1 + h j x) - 1) 2 μ)
    (hcost_int : ∀ j, Integrable (fun x => mazurCostC q (1 + h j x)) μ)
    (hmass : Tendsto (fun j => (∫ x, ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ∂μ) / (ε j) ^ 2)
      atTop (𝓝 α))
    (hW_re : MemLp W_re 2 μ) (hW_im : MemLp W_im 2 μ)
    (hweak_re : Tendsto (fun j =>
      ∫ x, (Set.indicator {y | ‖HlsLean.Stability.mazur q (1 + h j y) - 1‖ ≤ Real.sqrt (ε j)}
        (fun y => (HlsLean.Stability.mazur q (1 + h j y) - 1).re / ε j) x) * W_re x ∂μ)
      atTop (𝓝 (∫ x, W_re x ^ 2 ∂μ)))
    (hweak_im : Tendsto (fun j =>
      ∫ x, (Set.indicator {y | ‖HlsLean.Stability.mazur q (1 + h j y) - 1‖ ≤ Real.sqrt (ε j)}
        (fun y => (HlsLean.Stability.mazur q (1 + h j y) - 1).im / ε j) x) * W_im x ∂μ)
      atTop (𝓝 (∫ x, W_im x ^ 2 ∂μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      κ * (α - ((∫ x, W_re x ^ 2 ∂μ) + (∫ x, W_im x ^ 2 ∂μ))) +
        HlsLean.Stability.dq q * (∫ x, W_re x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, W_im x ^ 2 ∂μ) - δ ≤
      (∫ x, mazurCostC q (1 + h j x) ∂μ) / (ε j) ^ 2 := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hTay⟩ := mazurCostC_inv_taylor hq
  let w := fun j x => HlsLean.Stability.mazur q (1 + h j x) - 1
  let G := fun j => {y : X | ‖w j y‖ ≤ Real.sqrt (ε j)}
  let u_re := fun j x => Set.indicator (G j) (fun y => (w j y).re / ε j) x
  let u_im := fun j x => Set.indicator (G j) (fun y => (w j y).im / ε j) x
  let wm : ℕ → X → ℝ := fun j => (hw_mem j).aestronglyMeasurable.norm.aemeasurable.mk (fun x => ‖w j x‖)
  let Gm : ℕ → Set X := fun j => {y : X | wm j y ≤ Real.sqrt (ε j)}
  have hGm : ∀ j, MeasurableSet (Gm j) := fun j =>
    measurableSet_le (hw_mem j).aestronglyMeasurable.norm.aemeasurable.measurable_mk measurable_const
  have hG_ae : ∀ j, G j =ᵐ[μ] Gm j := fun j => by
    filter_upwards [(hw_mem j).aemeasurable.norm.ae_eq_mk] with x hx
    change (‖w j x‖ ≤ Real.sqrt (ε j)) = (wm j x ≤ Real.sqrt (ε j))
    rw [hx]
  have hG_ind : ∀ j (f : X → ℝ), (Gm j).indicator f =ᵐ[μ] (G j).indicator f := fun j f => by
    filter_upwards [hG_ae j] with x hx
    have hiff : x ∈ Gm j ↔ x ∈ G j := by
      change (x ∈ G j) = (x ∈ Gm j) at hx
      exact eq_iff_iff.mp hx.symm
    by_cases hmem : x ∈ G j
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  have hu_re_mem : ∀ j, MemLp (u_re j) 2 μ := fun j => by
    have h1 : MemLp (fun y => (w j y).re) 2 μ := Complex.reCLM.comp_memLp' (hw_mem j)
    have hbase : MemLp (fun y => (w j y).re / ε j) 2 μ := by
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹
    exact (hbase.indicator (hGm j)).ae_eq (hG_ind j _)
  have hu_im_mem : ∀ j, MemLp (u_im j) 2 μ := fun j => by
    have h1 : MemLp (fun y => (w j y).im) 2 μ := Complex.imCLM.comp_memLp' (hw_mem j)
    have hbase : MemLp (fun y => (w j y).im / ε j) 2 μ := by
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹
    exact (hbase.indicator (hGm j)).ae_eq (hG_ind j _)
  have hδ1 : 0 < δ / 4 := by linarith
  -- Weak LSC on the good set G_j for both Re and Im parts
  have hlsc_re := weak_sq_lsc hu_re_mem hW_re hweak_re (δ := δ / (4 * (HlsLean.Stability.dq q - κ + 1)))
    (div_pos hδ (by linarith))
  have hlsc_im := weak_sq_lsc hu_im_mem hW_im hweak_im (δ := δ / (4 * ((1 / 2 : ℝ) - κ + 1)))
    (div_pos hδ (by linarith))
  -- Eventually √(ε j) ≤ 1/2 and C * √(ε j) * (mass_j) ≤ δ/4 and |κ * (mass_j - α)| ≤ δ/4
  have hsqrt_small : ∀ᶠ j in atTop, Real.sqrt (ε j) ≤ 1 / 2 := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hε_zero
    rw [Real.sqrt_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj using hj.le
  have herr_small : ∀ᶠ j in atTop,
      C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) ≤ δ / 4 := by
    have hsq0 : Tendsto (fun j => Real.sqrt (ε j)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hε_zero
      rwa [Real.sqrt_zero] at h0
    have h1 : Tendsto (fun j => C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2))
        atTop (𝓝 (C * 0 * α)) := (hsq0.const_mul C).mul hmass
    simp only [mul_zero, zero_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hδ1)] with j hj using hj.le
  have hmass_close : ∀ᶠ j in atTop,
      κ * α - δ / 4 ≤ κ * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) := by
    have h1 := hmass.const_mul κ
    filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self (κ * α) hδ1))] with j hj using hj.le
  filter_upwards [hlsc_re, hlsc_im, hsqrt_small, herr_small, hmass_close] with
    j hj_re hj_im hj_sq hj_err hj_mass
  have hε2 : 0 < (ε j) ^ 2 := sq_pos_of_pos (hε_pos j)
  -- Pointwise lower bound:
  -- b_q(1 + h_j) ≥ κ ‖w_j‖² + 1_{G_j} * ((dq - κ) (Re w_j)² + (1/2 - κ) (Im w_j)² - C √ε_j ‖w_j‖²)
  have hpt : ∀ x,
      κ * ‖w j x‖ ^ 2 +
        ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
         ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2 -
         C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) ≤
      mazurCostC q (1 + h j x) := by
    intro x
    by_cases hx : x ∈ G j
    · have hle_half : ‖w j x‖ ≤ 1 / 2 := le_trans hx hj_sq
      have hinv : HlsLean.Stability.radial (2 / q) (1 + w j x) = 1 + h j x := by
        have hw1 : 1 + w j x = HlsLean.Stability.mazur q (1 + h j x) := by dsimp [w]; ring
        rw [hw1, HlsLean.Stability.mazur, show (2 / q : ℝ) = (q / 2)⁻¹ by rw [inv_div]]
        exact HlsLean.Stability.radial_inverse (half_pos hq0) (1 + h j x)
      have htay := hTay (w j x) hle_half
      rw [hinv] at htay
      have hlow := (abs_le.mp htay).1
      have hcube : ‖w j x‖ ^ 3 ≤ Real.sqrt (ε j) * ‖w j x‖ ^ 2 := by
        have hwx : ‖w j x‖ ≤ Real.sqrt (ε j) := hx
        have h2 : 0 ≤ ‖w j x‖ ^ 2 := sq_nonneg _
        calc ‖w j x‖ ^ 3 = ‖w j x‖ * ‖w j x‖ ^ 2 := by ring
          _ ≤ Real.sqrt (ε j) * ‖w j x‖ ^ 2 := mul_le_mul_of_nonneg_right hwx h2
      have hnorm_sq : (w j x).re ^ 2 + (w j x).im ^ 2 = ‖w j x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hure : (ε j) ^ 2 * u_re j x ^ 2 = (w j x).re ^ 2 := by
        dsimp [u_re]; rw [Set.indicator_of_mem hx, div_pow, mul_div_cancel₀ _ hε2.ne']
      have huim : (ε j) ^ 2 * u_im j x ^ 2 = (w j x).im ^ 2 := by
        dsimp [u_im]; rw [Set.indicator_of_mem hx, div_pow, mul_div_cancel₀ _ hε2.ne']
      rw [mul_assoc, hure, mul_assoc, huim]
      nlinarith
    · have hure : u_re j x = 0 := Set.indicator_of_notMem hx _
      have huim : u_im j x = 0 := Set.indicator_of_notMem hx _
      rw [hure, huim]
      have hbase := hκ_pt j x
      have hC_nn : 0 ≤ C * Real.sqrt (ε j) * ‖w j x‖ ^ 2 := by positivity
      dsimp [w] at hC_nn ⊢
      linarith
  -- Integrate the pointwise lower bound and divide by (ε j)^2
  have hw_sq_int : Integrable (fun x => ‖w j x‖ ^ 2) μ := (hw_mem j).norm.integrable_sq
  have hure_sq_int : Integrable (fun x => u_re j x ^ 2) μ := (hu_re_mem j).integrable_sq
  have huim_sq_int : Integrable (fun x => u_im j x ^ 2) μ := (hu_im_mem j).integrable_sq
  have hA : Integrable (fun x => κ * ‖w j x‖ ^ 2) μ := hw_sq_int.const_mul _
  have hB1 : Integrable (fun x => (HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2) μ :=
    hure_sq_int.const_mul _
  have hB2 : Integrable (fun x => ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) μ :=
    huim_sq_int.const_mul _
  have hB12 : Integrable (fun x =>
      (HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
      ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) μ := hB1.add hB2
  have hC1 : Integrable (fun x => C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) μ := hw_sq_int.const_mul _
  have hB : Integrable (fun x =>
      ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
       ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) -
      C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) μ := hB12.sub hC1
  have hLHS_int : Integrable (fun x =>
      κ * ‖w j x‖ ^ 2 +
        (((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
          ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) -
         C * Real.sqrt (ε j) * ‖w j x‖ ^ 2)) μ := hA.add hB
  have hint := integral_mono hLHS_int (hcost_int j) hpt
  rw [integral_add hA hB, integral_sub hB12 hC1, integral_add hB1 hB2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hdiv := div_le_div_of_nonneg_right hint hε2.le
  have hdiv_lhs :
      (κ * (∫ x, ‖w j x‖ ^ 2 ∂μ) +
        ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * (∫ x, u_re j x ^ 2 ∂μ) +
         ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * (∫ x, u_im j x ^ 2 ∂μ) -
         C * Real.sqrt (ε j) * (∫ x, ‖w j x‖ ^ 2 ∂μ))) / (ε j) ^ 2 =
      κ * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) +
        (HlsLean.Stability.dq q - κ) * (∫ x, u_re j x ^ 2 ∂μ) +
        ((1 / 2 : ℝ) - κ) * (∫ x, u_im j x ^ 2 ∂μ) -
        C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) := by
    have hε_ne : ε j ≠ 0 := (hε_pos j).ne'
    field_simp [hε_ne]
    ring
  rw [hdiv_lhs] at hdiv
  have hre_bd : (HlsLean.Stability.dq q - κ) * (∫ x, W_re x ^ 2 ∂μ) - δ / 4 ≤
      (HlsLean.Stability.dq q - κ) * (∫ x, u_re j x ^ 2 ∂μ) := by
    have hnn : 0 ≤ HlsLean.Stability.dq q - κ := sub_nonneg.mpr hκ_dq
    have hmul := mul_le_mul_of_nonneg_left hj_re hnn
    have hfrac : (HlsLean.Stability.dq q - κ) * (δ / (4 * (HlsLean.Stability.dq q - κ + 1))) ≤ δ / 4 := by
      have hden : 0 < HlsLean.Stability.dq q - κ + 1 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) four_pos]
      nlinarith
    linarith
  have him_bd : ((1 / 2 : ℝ) - κ) * (∫ x, W_im x ^ 2 ∂μ) - δ / 4 ≤
      ((1 / 2 : ℝ) - κ) * (∫ x, u_im j x ^ 2 ∂μ) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) - κ := sub_nonneg.mpr hκ_half
    have hmul := mul_le_mul_of_nonneg_left hj_im hnn
    have hfrac : ((1 / 2 : ℝ) - κ) * (δ / (4 * ((1 / 2 : ℝ) - κ + 1))) ≤ δ / 4 := by
      have hden : 0 < (1 / 2 : ℝ) - κ + 1 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) four_pos]
      nlinarith
    linarith
  linarith

private lemma restricted_slot_of_weak {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q κ α : ℝ} (hq : 1 < q)
    (hκ_dq : κ ≤ HlsLean.Stability.dq q) (hκ_half : κ ≤ 1 / 2)
    {h : ℕ → X → ℂ} {ε : ℕ → ℝ} {W_re W_im : X → ℝ}
    (hκ_pt : ∀ j x, κ * ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ≤
      mazurCostC q (1 + h j x))
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hw_mem : ∀ j, MemLp (fun x => HlsLean.Stability.mazur q (1 + h j x) - 1) 2 μ)
    (hcost_int : ∀ j, Integrable (fun x => mazurCostC q (1 + h j x)) μ)
    (hmass : Tendsto (fun j => (∫ x, ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ∂μ) / (ε j) ^ 2)
      atTop (𝓝 α))
    (hW_re : MemLp W_re 2 μ) (hW_im : MemLp W_im 2 μ)
    (hweak_re : Tendsto (fun j =>
      ∫ x, ((HlsLean.Stability.mazur q (1 + h j x) - 1).re / ε j) * W_re x ∂μ)
      atTop (𝓝 (∫ x, W_re x ^ 2 ∂μ)))
    (hweak_im : Tendsto (fun j =>
      ∫ x, ((HlsLean.Stability.mazur q (1 + h j x) - 1).im / ε j) * W_im x ∂μ)
      atTop (𝓝 (∫ x, W_im x ^ 2 ∂μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      κ * (α - ((∫ x, W_re x ^ 2 ∂μ) + (∫ x, W_im x ^ 2 ∂μ))) +
        HlsLean.Stability.dq q * (∫ x, W_re x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, W_im x ^ 2 ∂μ) - δ ≤
      (∫ x, mazurCostC q (1 + h j x) ∂μ) / (ε j) ^ 2 := by
  have hcut_re := weak_cutoff_tendsto hε_pos hε_zero
    (fun j => by
      have h1 : MemLp (fun x => (HlsLean.Stability.mazur q (1 + h j x) - 1).re) 2 μ :=
        Complex.reCLM.comp_memLp' (hw_mem j)
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹)
    hw_mem
    (fun j x => by
      rw [abs_div, abs_of_pos (hε_pos j)]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (hε_pos j).le)
    hW_re hmass hweak_re
  have hcut_im := weak_cutoff_tendsto hε_pos hε_zero
    (fun j => by
      have h1 : MemLp (fun x => (HlsLean.Stability.mazur q (1 + h j x) - 1).im) 2 μ :=
        Complex.imCLM.comp_memLp' (hw_mem j)
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹)
    hw_mem
    (fun j x => by
      rw [abs_div, abs_of_pos (hε_pos j)]
      exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (hε_pos j).le)
    hW_im hmass hweak_im
  exact restricted_slot hq hκ_dq hκ_half hκ_pt hε_pos hε_zero hw_mem hcost_int
    hmass hW_re hW_im hcut_re hcut_im hδ

end Slot

section Recovery

open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

/-- An optimizer curve for the complete graph of the tangent operator.
The normalization of the speed uses the two-slot compactness theorem. -/
private lemma tangent_recovery (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    {W : Lp ℝ 2 D.μ} (hW : W = (e.P * e.Q) • D.C ((D.C†) W)) :
    ∃ (τ : ℕ → ℕ) (f : ℕ → Pair n) (u : ℕ → Lp ℝ 2 D.μ) (v : ℕ → Lp ℝ 2 D.ν),
      StrictMono τ ∧ (∀ j, e.extremal (f j)) ∧
      (∀ j, Represents D (f j) (u j) (v j)) ∧
      Tendsto (fun j => (ε (τ j))⁻¹ • u j) atTop (𝓝 W) ∧
      Tendsto (fun j => (ε (τ j))⁻¹ • v j) atTop (𝓝 ((e.r * e.Q / e.p) • (D.C†) W)) := by
  let Z := (e.r * e.Q / e.p) • (D.C†) W
  have hZ : Z = (e.r * e.Q / e.p) • (D.C†) W := rfl
  obtain ⟨y, hy, hsmall, hpt⟩ := htan W hW ε he hε
  let η := fun i => ε i + Real.sqrt (TwoSlot.Physical.cost e (y i) D.F)
  have hη : ∀ i, 0 < η i := fun i => add_pos_of_pos_of_nonneg (he i) (Real.sqrt_nonneg _)
  have hη₀ : Tendsto η atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero] using hε.add hsmall.sqrt
  have hratio : ∀ i, ε i / η i ∈ Icc (0:ℝ) 1 := fun i =>
    ⟨(div_pos (he i) (hη i)).le, (div_le_one (hη i)).mpr
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩
  obtain ⟨r, _, φ, hφ, hr⟩ := isCompact_Icc.tendsto_subseq hratio
  have hcost : ∀ i, TwoSlot.Physical.cost e (y i) D.F ≤ η i ^ 2 := fun i => by
    have hle : Real.sqrt (TwoSlot.Physical.cost e (y i) D.F) ≤ η i := le_add_of_nonneg_left (he i).le
    exact (Real.sq_sqrt (cost_nonneg e (y i) D.F)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle _)
  have hmass : Tendsto (fun i => TwoSlot.Physical.cost e (y (φ i)) D.F / η (φ i) ^ 2) atTop
      (𝓝 ((1-r)^2)) := by
    refine ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hr).pow 2).congr fun i => ?_
    change (1 - ε (φ i) / η (φ i)) ^ 2 = _
    rw [← div_self (hη (φ i)).ne', ← sub_div, div_pow]
    simp only [η, add_sub_cancel_left, Real.sq_sqrt (cost_nonneg _ _ _)]
  have hdef : Tendsto (fun i => deficit e (y (φ i)) / η (φ i) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [deficit, optimizer_value (hy (φ i)), abs_of_pos (sharpConst_pos _),
      div_self (sharpConst_pos e).ne', sub_self, zero_div]
  obtain ⟨ψ, W', Z', u', v', hψ, hrep, hu', hv', hmass', _, hZ'⟩ :=
    flat R (z := fun i => y (φ i)) (fun i => ⟨(hy _).1, (hy _).2.1⟩)
      (ε := fun i => η (φ i)) (fun i => hη _) (hη₀.comp hφ.tendsto_atTop)
      (fun i => hcost _) hmass hdef
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hψ
  have hrs : Tendsto (fun i => ε (τ i) / η (τ i)) atTop (𝓝 r) := hr.comp hψ.tendsto_atTop
  have hW' : W' = r • W := by
    refine recover hac (ε := fun i => ε (τ i)) (η := fun i => η (τ i))
      (u := u') (fun i => he _) ?_ hu' hrs
    filter_upwards [hpt, ae_all_iff.mpr (fun i => (hrep i).1)] with x hx hx'
    refine (hx.comp hτ.tendsto_atTop).congr fun i => ?_
    rw [hx' i]; rfl
  have hZr : Z' = r • Z := by
    rw [hZ', hW', hZ, map_smul, smul_comm]
  have hr0 : r ≠ 0 := by
    intro h
    simp [hW', hZr, h] at hmass'

  have unscale {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : H}
      {w : ℕ → H} (hw : Tendsto (fun i => (η (τ i))⁻¹ • w i) atTop (𝓝 (r • A))) :
      Tendsto (fun i => (ε (τ i))⁻¹ • w i) atTop (𝓝 A) := by
    have h := (hrs.inv₀ hr0).smul hw
    rw [inv_smul_smul₀ hr0] at h
    refine h.congr fun j => ?_
    simp only [smul_smul, inv_div]
    rw [show η (τ j) / ε (τ j) * (η (τ j))⁻¹ = (ε (τ j))⁻¹ by
      field_simp [(he (τ j)).ne', (hη (τ j)).ne']]
  rw [hW'] at hu'
  rw [hZr] at hv'
  exact ⟨τ, y ∘ τ, u', v', hτ, fun j => hy _, hrep, unscale hu', unscale hv'⟩

end Recovery

/-! ## Physical weak limits and loss of mass

Apply the truncation and interaction arguments from TwoSlot.Physical.flat
with a general limiting quotient and the nonnegative scalar bounds. -/

section Relaxation
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

private lemma shifted_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {w : X → ℝ} (hm : Measurable w)
    (hu : (∫ x, (1 + w x) ^ 2 ∂μ) = 1) : MemLp w 2 μ := by
  have hi : MemLp (fun x => 1 + w x) 2 μ := by
    apply (memLp_two_iff_integrable_sq (measurable_const.add hm).aestronglyMeasurable).mpr
    by_contra h
    exact one_ne_zero (hu.symm.trans (integral_undef h))
  simpa only [Pi.sub_def, add_sub_cancel_left] using hi.sub (memLp_const (1 : ℝ))

private lemma weak_center {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : ℕ → Lp ℝ 2 μ} {W : Lp ℝ 2 μ}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ j, (∫ x, (1 + u j x) ^ 2 ∂μ) = 1)
    (hb : ∀ j, ‖(ε j)⁻¹ • u j‖ ≤ 1)
    (hw : ∀ v : Lp ℝ 2 μ, Tendsto (fun j => ⟪(ε j)⁻¹ • u j, v⟫) atTop (𝓝 ⟪W,v⟫)) :
    (∫ x, W x ∂μ) = 0 := by
  let a := Lp.const 2 μ (1 : ℝ)
  have hh := hw a
  rw [← inner_const_one]
  apply tendsto_nhds_unique hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun i => ‖ε i‖ / 2) atTop (𝓝 0) := by simpa using hε.norm.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun i => norm_nonneg _) fun j => ?_
  have hi := (Lp.memLp (u j)).integrable one_le_two
  have hsum : Integrable (fun x => 1 + 2*u j x) μ := (integrable_const 1).add (hi.const_mul 2)
  have he := hu j
  rw [show (fun x => (1 + u j x) ^ 2) = fun x => (1 + 2*u j x) + u j x ^ 2 from by
      funext x; ring,
    integral_add hsum (Lp.memLp (u j)).integrable_sq,
    integral_add (integrable_const 1) (hi.const_mul 2), integral_const, probReal_univ, one_smul,
    integral_const_mul, ← ltwo_norm_sq] at he
  have he' : (∫ x, u j x ∂μ) = -(‖u j‖ ^ 2 / 2) := by linarith only [he]
  dsimp only [a]
  rw [real_inner_smul_left, inner_const_one, he', norm_mul, norm_neg, norm_div,
    norm_pow, norm_norm, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := hb j
  rw [norm_smul,norm_inv] at h
  rw [norm_inv]
  rcases eq_or_ne (ε j) 0 with h0|h0
  · simp [h0]
  have hle := (inv_mul_le_one₀ (norm_pos_iff.mpr h0)).mp h
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (norm_pos_iff.mpr h0), ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma weak_mass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {X : H} {a : ℝ}
    (hw : Tendsto (fun j => ⟪x j,X⟫) atTop (𝓝 ⟪X,X⟫))
    (hm : Tendsto (fun j => ‖x j‖^2) atTop (𝓝 a)) : ‖X‖^2 ≤ a := by
  rw [real_inner_self_eq_norm_sq] at hw
  have hl := le_of_tendsto_of_tendsto (hw.const_mul 2) (hm.add_const (‖X‖^2))
    (Eventually.of_forall fun j => by
      have hn := sq_nonneg ‖x j - X‖
      rw [norm_sub_sq_real] at hn
      linarith only [hn])
  linarith only [hl]

set_option maxHeartbeats 5600000 in
private lemma physical_relaxed (R : Regular D) {z : ℕ → Pair n} (hz : ∀ j, PositiveUnit e (z j))
    {ε : ℕ → ℝ} (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hcost : ∀ j, TwoSlot.Physical.cost e (z j) D.F ≤ ε j ^ 2)
    {m : ℝ} (hmass : Tendsto (fun j => TwoSlot.Physical.cost e (z j) D.F / ε j ^ 2) atTop (𝓝 m))
    {L : ℝ} (hdef : Tendsto (fun j => deficit e (z j) / ε j ^ 2) atTop (𝓝 L)) :
    ∃ (φ : ℕ → ℕ) (W : Lp ℝ 2 D.μ) (Z : Lp ℝ 2 D.ν)
      (u : ℕ → Lp ℝ 2 D.μ) (v : ℕ → Lp ℝ 2 D.ν),
      StrictMono φ ∧ (∀ j, Represents D (z (φ j)) (u j) (v j)) ∧
      (∀ j, ‖(ε (φ j))⁻¹ • u j‖ ≤ 1) ∧ (∀ j, ‖(ε (φ j))⁻¹ • v j‖ ≤ 1) ∧
      (∀ x, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • u j,x⟫) atTop (𝓝 ⟪W,x⟫)) ∧
      (∀ y, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • v j,y⟫) atTop (𝓝 ⟪Z,y⟫)) ∧
      (∫ x, W x ∂D.μ) = 0 ∧ (∫ x, Z x ∂D.ν) = 0 ∧
      ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s + ‖W‖ ^ 2 + ‖Z‖ ^ 2 = m ∧
        kappa e.p * r + dq e.p * ‖W‖ ^ 2 + (kappa e.r * s + dq e.r * ‖Z‖ ^ 2) -
          4 / (e.p * e.r) * ⟪W, D.C Z⟫ ≤ L := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := D.probμ
  let _ := D.probν
  let F₀ := D.F
  have hp_gt := p_gt_one e
  have hr_gt := r_gt_one e
  have hp0 := p_pos e
  have hr0 := r_pos e
  have hF₀_unit := D.ext.1
  have hF₁_pos : ∀ x, x ≠ 0 → 0 < F₀.1 x := fun x hx => (D.pos x hx).1
  have hF₂_pos : ∀ x, x ≠ 0 → 0 < F₀.2 x := fun x hx => (D.pos x hx).2
  have hlift1 := D.left
  have hlift2 := D.right
  simp only [R.base, id_eq] at hlift1 hlift2
  have hz1_nn : ∀ j, ∀ᵐ x, 0 ≤ (z j).1 x := fun j => (hz j).2.mono fun _ h => h.1
  have hz2_nn : ∀ j, ∀ᵐ x, 0 ≤ (z j).2 x := fun j => (hz j).2.mono fun _ h => h.2
  choose h₁ hh_m hh_nn hz1_eq hrat1 using fun j =>
    relative (hz j).1.1.aemeasurable (hz1_nn j) D.measF (fun x => (D.nn x).1) hF₁_pos
  choose h₂ hk_m hk_nn hz2_eq hrat2 using fun j =>
    relative (hz j).1.2.1.aemeasurable (hz2_nn j) D.measG (fun x => (D.nn x).2) hF₂_pos
  let wf : ℕ → Space n → ℝ := fun j r => (1 + h₁ j r) ^ (e.p / 2) - 1
  let zf : ℕ → Space n → ℝ := fun j s => (1 + h₂ j s) ^ (e.r / 2) - 1
  have hwf_m : ∀ j, Measurable (wf j) := fun j => ((measurable_const.add (hh_m j)).pow_const _).sub measurable_const
  have hzf_m : ∀ j, Measurable (zf j) := fun j => ((measurable_const.add (hk_m j)).pow_const _).sub measurable_const
  have hwf_sq_eq : ∀ j, (∫ r, (wf j r) ^ 2 ∂D.μ) = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← hlift1 (fun r => (wf j r) ^ 2) ((hwf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j, hz1_nn j] with y hy hy1 hnz
    have hF := hF₁_pos y hy
    rw [mazur_nonnegative hnz hp0, mazur_nonnegative hF.le hp0,
      Real.norm_eq_abs, sq_abs, hy1, Real.mul_rpow hF.le (hh_nn j y),
      show F₀.1 y ^ (e.p / 2) * (1 + h₁ j y) ^ (e.p / 2) - F₀.1 y ^ (e.p / 2) =
        wf j y * F₀.1 y ^ (e.p / 2) by dsimp [wf]; ring,
      mul_pow, ← Real.rpow_two (F₀.1 y ^ (e.p / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  have hzf_sq_eq : ∀ j, (∫ s, (zf j s) ^ 2 ∂D.ν) = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← hlift2 (fun s => (zf j s) ^ 2) ((hzf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j, hz2_nn j] with y hy hy2 hnz
    have hF := hF₂_pos y hy
    rw [mazur_nonnegative hnz hr0, mazur_nonnegative hF.le hr0,
      Real.norm_eq_abs, sq_abs, hy2, Real.mul_rpow hF.le (hk_nn j y),
      show F₀.2 y ^ (e.r / 2) * (1 + h₂ j y) ^ (e.r / 2) - F₀.2 y ^ (e.r / 2) =
        zf j y * F₀.2 y ^ (e.r / 2) by dsimp [zf]; ring,
      mul_pow, ← Real.rpow_two (F₀.2 y ^ (e.r / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  have hunit1 : ∀ j, (∫ r, (1 + wf j r) ^ 2 ∂D.μ) = 1 := fun j => by
    rw [← hlift1 (fun r => (1 + wf j r) ^ 2) ((measurable_const.add (hwf_m j)).pow_const 2)]
    have hae : (fun y : Space n => (1 + wf j y) ^ 2 * F₀.1 y ^ e.p) =ᵐ[volume] fun y => |(z j).1 y| ^ e.p := by
      filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j] with y hy hy1
      dsimp only [wf]; rw [add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul (hh_nn j y),
        div_mul_cancel₀ _ two_ne_zero, hy1, abs_mul, abs_of_nonneg (hF₁_pos y hy).le,
        abs_of_nonneg (hh_nn j y), Real.mul_rpow (hF₁_pos y hy).le (hh_nn j y), mul_comm]
    rw [integral_congr_ae hae]; exact (hz j).1.2.2.1
  have hunit2 : ∀ j, (∫ r, (1 + zf j r) ^ 2 ∂D.ν) = 1 := fun j => by
    rw [← hlift2 (fun r => (1 + zf j r) ^ 2) ((measurable_const.add (hzf_m j)).pow_const 2)]
    have hae : (fun y : Space n => (1 + zf j y) ^ 2 * F₀.2 y ^ e.r) =ᵐ[volume] fun y => |(z j).2 y| ^ e.r := by
      filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j] with y hy hy1
      dsimp only [zf]; rw [add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul (hk_nn j y),
        div_mul_cancel₀ _ two_ne_zero, hy1, abs_mul, abs_of_nonneg (hF₂_pos y hy).le,
        abs_of_nonneg (hk_nn j y), Real.mul_rpow (hF₂_pos y hy).le (hk_nn j y), mul_comm]
    rw [integral_congr_ae hae]; exact (hz j).1.2.2.2
  have hwf_mem2 := fun j => shifted_L2 (hwf_m j) (hunit1 j)
  have hzf_mem2 := fun j => shifted_L2 (hzf_m j) (hunit2 j)
  let wL2 : ℕ → Lp ℝ 2 D.μ := fun j => (hwf_mem2 j).toLp (wf j)
  let zL2 : ℕ → Lp ℝ 2 D.ν := fun j => (hzf_mem2 j).toLp (zf j)
  have hw_ae : ∀ j, (wL2 j : Space n → ℝ) =ᵐ[D.μ] wf j := fun j => (hwf_mem2 j).coeFn_toLp
  have hz_ae : ∀ j, (zL2 j : Space n → ℝ) =ᵐ[D.ν] zf j := fun j => (hzf_mem2 j).coeFn_toLp
  have hw_norm_sq : ∀ j, ‖wL2 j‖ ^ 2 = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hwf_sq_eq j]
    refine integral_congr_ae ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, sq])
  have hz_norm_sq : ∀ j, ‖zL2 j‖ ^ 2 = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hzf_sq_eq j]
    refine integral_congr_ae ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, hs, sq])
  have hnorm_sum : ∀ j, ‖wL2 j‖ ^ 2 + ‖zL2 j‖ ^ 2 ≤ ε j ^ 2 := fun j => by
    rw [hw_norm_sq j, hz_norm_sq j]; exact hcost j
  -- Extract weakly convergent subsequence for `(ε_j⁻¹ • wL2_j, ε_j⁻¹ • zL2_j)` AND mass split `(α₁, α₂)`!
  have hW_bd : ∀ j, ‖(ε j)⁻¹ • wL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖wL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖zL2 j‖, norm_nonneg (wL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  have hZ_bd : ∀ j, ‖(ε j)⁻¹ • zL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖zL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖wL2 j‖, norm_nonneg (zL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  obtain ⟨φ₁, W, hφ₁, _, hweakW₁⟩ := hilbert_weak_subseq zero_le_one hW_bd
  obtain ⟨φ₂, Z, hφ₂, _, hweakZ₂⟩ := hilbert_weak_subseq zero_le_one (fun j => hZ_bd (φ₁ j))
  have hmass_mem : ∀ j, ‖(ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j))‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨sq_nonneg _, by nlinarith [hW_bd (φ₁ (φ₂ j)), norm_nonneg ((ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j)))]⟩
  obtain ⟨α₁, _, φ₃, hφ₃, hα₁_lim⟩ := isCompact_Icc.tendsto_subseq hmass_mem
  let φ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ j))
  have hφ_mono : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hweakW : ∀ u : Lp ℝ 2 D.μ, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • wL2 (φ j), u⟫) atTop (𝓝 ⟪W, u⟫) :=
    fun u => (hweakW₁ u).comp (hφ₂.comp hφ₃).tendsto_atTop
  have hweakZ : ∀ v : Lp ℝ 2 D.ν, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • zL2 (φ j), v⟫) atTop (𝓝 ⟪Z, v⟫) :=
    fun v => (hweakZ₂ v).comp hφ₃.tendsto_atTop
  let α₂ : ℝ := m - α₁
  have hmass1 : Tendsto (fun j => (∫ r, (wf (φ j) r) ^ 2 ∂D.μ) / (ε (φ j)) ^ 2) atTop (𝓝 α₁) := by
    refine hα₁_lim.congr fun j => ?_
    change ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
      hw_norm_sq (φ j), ← hwf_sq_eq (φ j), inv_mul_eq_div]
  have hmass2 : Tendsto (fun j => (∫ s, (zf (φ j) s) ^ 2 ∂D.ν) / (ε (φ j)) ^ 2) atTop (𝓝 α₂) := by
    refine ((hmass.comp hφ_mono.tendsto_atTop).sub hmass1).congr fun j => ?_
    simp only [Function.comp_apply, TwoSlot.Physical.cost, mazurCost, hwf_sq_eq, hzf_sq_eq, F₀]
    ring
  have hW_cen := weak_center (u := fun j => wL2 (φ j)) (ε := ε ∘ φ)
    (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => (integral_congr_ae ((hw_ae (φ j)).mono fun x hx => by
      rw [hx])).trans (hunit1 (φ j))) (fun j => hW_bd _) hweakW
  have hZ_cen := weak_center (u := fun j => zL2 (φ j)) (ε := ε ∘ φ)
    (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => (integral_congr_ae ((hz_ae (φ j)).mono fun x hx => by
      rw [hx])).trans (hunit2 (φ j))) (fun j => hZ_bd _) hweakZ
  have hfh_mem : ∀ j, MemLp (fun y : Space n => F₀.1 y * h₁ j y) (ENNReal.ofReal e.p) volume := fun j =>
    ((hz j).1.1.sub hF₀_unit.1).ae_eq ((hz1_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hgk_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * h₂ j y) (ENNReal.ofReal e.r) volume := fun j =>
    ((hz j).1.2.1.sub hF₀_unit.2.1).ae_eq ((hz2_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hdef_id := fun j => D.deficit_id (hz (φ j)) (hh_m (φ j)) (hk_m (φ j))
    (by simpa only [R.base, id_eq] using hz1_eq (φ j))
    (by simpa only [R.base, id_eq] using hz2_eq (φ j))
  have hcross_lim := D.cross
    (fun j => hh_m (φ j)) (fun j => hk_m (φ j)) (fun j => hh_nn (φ j)) (fun j => hk_nn (φ j))
    (fun j => by simpa only [R.base, id_eq] using hfh_mem (φ j))
    (fun j => by simpa only [R.base, id_eq] using hgk_mem (φ j))
    (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => hw_ae (φ j)) (fun j => hz_ae (φ j)) (fun j => hnorm_sum (φ j))
    hweakW hweakZ
  simp only [R.base, id_eq] at hdef_id hcross_lim
  have hw_C_eq : ∀ j r, HlsLean.Stability.mazur e.p (1 + ((h₁ (φ j) r : ℝ) : ℂ)) - 1 = ((wf (φ j) r : ℝ) : ℂ) := fun j r => by
    have h1 : (1 : ℂ) + ((h₁ (φ j) r : ℝ) : ℂ) = (((1 + h₁ (φ j) r : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hh_nn (φ j) r), Complex.real_smul]
    push_cast
    have ha := hh_nn (φ j) r
    have hpow : (1 + h₁ (φ j) r) ^ (e.p / 2 - 1) * (1 + h₁ (φ j) r) = (1 + h₁ (φ j) r) ^ (e.p / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hp0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [wf]; rw [← hpow]; push_cast; rfl
  have hz_C_eq : ∀ j s, HlsLean.Stability.mazur e.r (1 + ((h₂ (φ j) s : ℝ) : ℂ)) - 1 = ((zf (φ j) s : ℝ) : ℂ) := fun j s => by
    have h1 : (1 : ℂ) + ((h₂ (φ j) s : ℝ) : ℂ) = (((1 + h₂ (φ j) s : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hk_nn (φ j) s), Complex.real_smul]
    push_cast
    have ha := hk_nn (φ j) s
    have hpow : (1 + h₂ (φ j) s) ^ (e.r / 2 - 1) * (1 + h₂ (φ j) s) = (1 + h₂ (φ j) s) ^ (e.r / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hr0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [zf]; rw [← hpow]; push_cast; rfl
  -- Weak lower semicontinuity: `‖W‖² ≤ α₁` and `‖Z‖² ≤ α₂`
  have hW_sq_eq : (∫ r, (W r) ^ 2 ∂D.μ) = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hZ_sq_eq : (∫ s, (Z s) ^ 2 ∂D.ν) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hW_le_α1 := weak_mass (hweakW W) hα₁_lim
  have hsq_Z : Tendsto (fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ ^ 2) atTop (𝓝 α₂) := by
    refine hmass2.congr fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
      hz_norm_sq (φ j), ← hzf_sq_eq (φ j), inv_mul_eq_div]
  have hZ_le_α2 := weak_mass (hweakZ Z) hsq_Z
  have hgap : kappa e.p * (α₁ - ‖W‖ ^ 2) + dq e.p * ‖W‖ ^ 2 +
        (kappa e.r * (α₂ - ‖Z‖ ^ 2) + dq e.r * ‖Z‖ ^ 2) -
        4 / (e.p * e.r) * ⟪W, D.C Z⟫ ≤ L := by
    by_contra! hgap
    obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr hgap)
    have hslot1 := restricted_slot_of_weak (μ := D.μ) (q := e.p) (κ := kappa e.p) (α := α₁)
      hp_gt (kappa_le_dq hp_gt) (kappa_le_half hp_gt)
      (fun j x => by simpa only [Complex.ofReal_add, Complex.ofReal_one] using
        kappa_mul_le_mazurCostC_of_nonneg hp_gt (hh_nn (φ j) x))
      (h := fun j r => ((h₁ (φ j) r : ℝ) : ℂ)) (ε := fun j => ε (φ j))
      (W_re := (W : Space n → ℝ)) (W_im := fun _ => (0 : ℝ))
      (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
      (fun j => by
        simp_rw [hw_C_eq j]
        exact Complex.ofRealCLM.comp_memLp' (hwf_mem2 (φ j)))
      (fun j => by
        have h := (hdef_id j).1
        simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
      (by
        refine hmass1.congr fun j => ?_
        congr 1; refine integral_congr_ae (ae_of_all _ fun r => ?_)
        dsimp only; rw [hw_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      (Lp.memLp W) (memLp_const 0)
      (by
        have h := hweakW W
        rw [real_inner_self_eq_norm_sq] at h
        have hW_sq : ‖W‖ ^ 2 = ∫ r, (W r) ^ 2 ∂D.μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
        rw [hW_sq] at h
        refine h.congr fun j => ?_
        rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
        refine integral_congr_ae ((hw_ae (φ j)).mono fun r hr => ?_)
        dsimp only at hr ⊢
        rw [hw_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hr, div_eq_inv_mul, mul_comm (W r), mul_assoc])
      (by
        refine tendsto_const_nhds.congr fun j => ?_
        simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
      (show 0 < δ / 3 by positivity)
    have hslot2 := restricted_slot_of_weak (μ := D.ν) (q := e.r) (κ := kappa e.r) (α := α₂)
      hr_gt (kappa_le_dq hr_gt) (kappa_le_half hr_gt)
      (fun j x => by simpa only [Complex.ofReal_add, Complex.ofReal_one] using
        kappa_mul_le_mazurCostC_of_nonneg hr_gt (hk_nn (φ j) x))
      (h := fun j s => ((h₂ (φ j) s : ℝ) : ℂ)) (ε := fun j => ε (φ j))
      (W_re := (Z : Space n → ℝ)) (W_im := fun _ => (0 : ℝ))
      (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
      (fun j => by
        simp_rw [hz_C_eq j]
        exact Complex.ofRealCLM.comp_memLp' (hzf_mem2 (φ j)))
      (fun j => by
        have h := (hdef_id j).2.1
        simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
      (by
        refine hmass2.congr fun j => ?_
        congr 1; refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hz_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      (Lp.memLp Z) (memLp_const 0)
      (by
        have h := hweakZ Z
        rw [real_inner_self_eq_norm_sq] at h
        have hZ_sq : ‖Z‖ ^ 2 = ∫ s, (Z s) ^ 2 ∂D.ν := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
        rw [hZ_sq] at h
        refine h.congr fun j => ?_
        rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
        refine integral_congr_ae ((hz_ae (φ j)).mono fun s hs => ?_)
        dsimp only at hs ⊢
        rw [hz_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hs, div_eq_inv_mul, mul_comm (Z s), mul_assoc])
      (by
        refine tendsto_const_nhds.congr fun j => ?_
        simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
      (show 0 < δ / 3 by positivity)
    have hcross_ev : ∀ᶠ j in atTop,
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h₁ (φ j) y, fun y => F₀.2 y * h₂ (φ j) y)) /
          (ε (φ j)) ^ 2 ≤ (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 := by
      have h := hcross_lim.eventually (gt_mem_nhds (show (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ <
        (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 by linarith))
      exact h.mono fun _ hj => hj.le
    have hev := (hdef.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (lt_sub_comm.mp hd))
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (hslot1.and (hslot2.and (hcross_ev.and hev))).exists
    simp only [zero_pow two_ne_zero, integral_zero, add_zero, mul_zero, hW_sq_eq, hZ_sq_eq] at hj1 hj2
    have hdef_j : deficit e (z (φ j)) / (ε (φ j)) ^ 2 =
        (∫ r, mazurCostC e.p (1 + ((h₁ (φ j) r : ℝ) : ℂ)) ∂D.μ) / (ε (φ j)) ^ 2 +
        (∫ s, mazurCostC e.r (1 + ((h₂ (φ j) s : ℝ) : ℂ)) ∂D.ν) / (ε (φ j)) ^ 2 -
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h₁ (φ j) y, fun y => F₀.2 y * h₂ (φ j) y)) / (ε (φ j)) ^ 2 := by
      have h := (hdef_id j).2.2
      simp only [Complex.ofReal_add, Complex.ofReal_one] at h
      rw [h]; ring
    simp only [Function.comp_apply] at hj4
    linarith only [hj1, hj2, hj3, hj4, hdef_j]
  refine ⟨φ, W, Z, fun j => wL2 (φ j), fun j => zL2 (φ j), hφ_mono,
    fun j => ⟨?_, ?_⟩, fun j => hW_bd _, fun j => hZ_bd _, hweakW, hweakZ, hW_cen, hZ_cen,
    α₁ - ‖W‖ ^ 2, α₂ - ‖Z‖ ^ 2, sub_nonneg.mpr hW_le_α1, sub_nonneg.mpr hZ_le_α2,
    by dsimp only [α₂]; ring, hgap⟩
  · filter_upwards [R.acU.ae_eq (hw_ae (φ j)), hrat1 (φ j)] with x hx hx'
    rw [hx]; dsimp only [wf]; rw [hx']
  · filter_upwards [R.acV.ae_eq (hz_ae (φ j)), hrat2 (φ j)] with x hx hx'
    rw [hx]; dsimp only [zf]; rw [hx']

end Relaxation

/-! ## Normalization by asymptotically nearest optimizers -/

section Modulation
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

variable {E : Exponents n}

private lemma normalize_limit (D : DisplacementLaw e (Space n)) {L : ℝ}
    (h : SequenceAt (PositiveUnit e) (deficit e) (distanceSq e) L) :
    ∃ (z : ℕ → Pair n) (ε : ℕ → ℝ), (∀ i, PositiveUnit e (z i)) ∧
      (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ i, TwoSlot.Physical.cost e (z i) D.F = ε i ^ 2) ∧
      Tendsto (fun i => distanceSq e (z i) / ε i ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun i => deficit e (z i) / ε i ^ 2) atTop (𝓝 L) := by
  obtain ⟨w,hw,hd,hq⟩ := h
  let a : ℕ → ℝ := fun i => 1 + 1 / ((i:ℝ) + 1)
  have ha : ∀ i, 1 < a i := fun i => lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto a atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  choose z hz hdef hwz hc using fun i => normalize_near D.ext (hw i).1 (hw i).2 (ha i)
  let ε := fun i => Real.sqrt (TwoSlot.Physical.cost e (z i) D.F)
  have hd' := fun i => (hwz i).trans (cost_lower D.ext (z i))
  have hp := fun i => (hw i).2.trans_le (hd' i)
  have he : ∀ i, 0 < ε i := fun i => Real.sqrt_pos.mpr (hp i)
  have heq : ∀ i, TwoSlot.Physical.cost e (z i) D.F = ε i ^ 2 :=
    fun i => (Real.sq_sqrt (hp i).le).symm
  have hε : Tendsto ε atTop (𝓝 0) := by
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le hd
      (show Tendsto (fun i => a i * distanceSq e (w i)) atTop (𝓝 0) by simpa using hl.mul hd)
      hd' hc
    simpa only [Real.sqrt_zero] using ht.sqrt
  have hrat : Tendsto (fun i => distanceSq e (w i) / ε i ^ 2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun i => (a i)⁻¹) atTop (𝓝 1) by simpa using hl.inv₀ one_ne_zero)
      tendsto_const_nhds (fun i => ?_) (fun i => ?_)
    · rw [← heq, le_div_iff₀ (hp i), inv_mul_le_iff₀ (zero_lt_one.trans (ha i))]
      exact hc i
    · rw [← heq, div_le_one (hp i)]
      exact hd' i
  refine ⟨z,ε,hz,he,hε,heq,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hrat tendsto_const_nhds
      (fun i => div_le_div_of_nonneg_right (hwz i) (sq_nonneg _)) (fun i => ?_)
    rw [← heq, div_le_one (hp i)]
    exact cost_lower D.ext _
  · have ht := hq.mul hrat
    rw [mul_one] at ht
    exact ht.congr fun i => by rw [hdef, div_mul_div_cancel₀ (hw i).2.ne']

private lemma mixed_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : ℕ → H} {U V : H} (hb : ∀ j, ‖u j‖ ≤ 1)
    (hu : ∀ w : H, Tendsto (fun j => ⟪u j,w⟫) atTop (𝓝 ⟪U,w⟫))
    (hv : Tendsto v atTop (𝓝 V)) : Tendsto (fun j => ⟪u j,v j⟫) atTop (𝓝 ⟪U,V⟫) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv
  have hh : Tendsto (fun j => ⟪u j,v j - V⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => norm_nonneg _) fun j => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)).trans_eq (one_mul _))
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using hh.add (hu V)

private lemma represents_zero (R : Regular D) : Represents D D.F 0 0 := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · filter_upwards [R.acU.ae_eq (Lp.coeFn_zero ℝ 2 D.μ),volume.ae_ne (0 : Space n)] with x hx hx'
    rw [hx, div_self (D.pos x hx').1.ne', Real.one_rpow, sub_self]; rfl
  · filter_upwards [R.acV.ae_eq (Lp.coeFn_zero ℝ 2 D.ν),volume.ae_ne (0 : Space n)] with x hx hx'
    rw [hx, div_self (D.pos x hx').2.ne', Real.one_rpow, sub_self]; rfl

private lemma linear_term_zero (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b) : a = 0 := by
  have hp : 0 < b + 1 := by linarith
  have hh := h (a / (b+1))
  field_simp at hh
  nlinarith only [hh,sq_nonneg a,mul_nonneg (sq_nonneg a) hb]

set_option maxHeartbeats 1100000 in
private lemma weak_normal (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {z : ℕ → Pair n} (hz : ∀ j, PositiveUnit e (z j))
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ i, TwoSlot.Physical.cost e (z i) D.F = ε i ^ 2)
    (hd : Tendsto (fun i => distanceSq e (z i) / ε i ^ 2) atTop (𝓝 1))
    {u : ℕ → Lp ℝ 2 D.μ} {v : ℕ → Lp ℝ 2 D.ν}
    (huv : ∀ j, Represents D (z j) (u j) (v j))
    (hu : ∀ j, ‖(ε j)⁻¹ • u j‖ ≤ 1) (hv : ∀ j, ‖(ε j)⁻¹ • v j‖ ≤ 1)
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    (hw : ∀ x, Tendsto (fun j => ⟪(ε j)⁻¹ • u j,x⟫) atTop (𝓝 ⟪W,x⟫))
    (hk : ∀ y, Tendsto (fun j => ⟪(ε j)⁻¹ • v j,y⟫) atTop (𝓝 ⟪Z,y⟫))
    (A : Lp ℝ 2 D.μ) (hA : A = (e.P * e.Q) • D.C ((D.C†) A)) :
    ⟪W,A⟫ + (e.r * e.Q / e.p) * ⟪Z,(D.C†) A⟫ = 0 := by
  let B := (e.r * e.Q / e.p) • (D.C†) A
  suffices ⟪W,A⟫ + ⟪Z,B⟫ = 0 by simpa only [B,real_inner_smul_right] using this
  apply linear_term_zero _ (‖A‖ ^ 2 + ‖B‖ ^ 2) (by positivity)
  intro t
  have htA : t • A = (e.P * e.Q) • D.C ((D.C†) (t • A)) := by
    rw [map_smul,map_smul,smul_comm (e.P * e.Q),← hA]
  obtain ⟨τ,f,a,b,hτ,hf,hr,ha,hb⟩ := tangent_recovery R hac htan he hε htA
  rw [map_smul,smul_comm (e.r * e.Q / e.p)] at hb
  have hb' : Tendsto (fun i => (ε (τ i))⁻¹ • b i) atTop (𝓝 (t • B)) := hb
  have h₁ := mixed_inner (u := fun i => (ε (τ i))⁻¹ • u (τ i))
    (fun i => hu _) (fun x => (hw x).comp hτ.tendsto_atTop) ha
  have h₂ := mixed_inner (u := fun i => (ε (τ i))⁻¹ • v (τ i))
    (fun i => hv _) (fun y => (hk y).comp hτ.tendsto_atTop) hb'
  have hlim := ((hd.comp hτ.tendsto_atTop).add ((h₁.add h₂).const_mul 2))
  have hright := ((ha.norm.pow 2).add (hb'.norm.pow 2)).const_add (1:ℝ)
  have hle := le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall fun j => by
    have h₃ := div_le_div_of_nonneg_right (cost_lower (hf j) (z (τ j))) (sq_nonneg (ε (τ j)))
    rw [scaled_distance R (hz _) ⟨(hf _).1,(hf _).2.1⟩ (huv _) (hr j),
      norm_sub_sq_real,norm_sub_sq_real] at h₃
    have h₄ := scaled_distance R (hz (τ j)) ⟨D.ext.1,D.ext.2.1⟩ (huv _) (represents_zero R) (ε (τ j))
    rw [hc,div_self (sq_pos_of_pos (he _)).ne',smul_zero,smul_zero,sub_zero,sub_zero] at h₄
    simp only [Function.comp_apply]
    linarith only [h₃,h₄])
  rw [real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs] at hle
  linarith only [hle]

/-- Any limiting quotient dominates a relaxed normal variation with unit total mass. -/
private lemma normalized_variation (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {L : ℝ} (h : SequenceAt (PositiveUnit e) (deficit e) (distanceSq e) L) :
    ∃ (W : Lp ℝ 2 D.μ) (Z : Lp ℝ 2 D.ν),
      (∫ x, W x ∂D.μ) = 0 ∧ (∫ x, Z x ∂D.ν) = 0 ∧
      (∀ A, A = (e.P * e.Q) • D.C ((D.C†) A) →
        ⟪W,A⟫ + (e.r * e.Q / e.p) * ⟪Z,(D.C†) A⟫ = 0) ∧
      ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s + ‖W‖ ^ 2 + ‖Z‖ ^ 2 = 1 ∧
        kappa e.p * r + dq e.p * ‖W‖ ^ 2 + (kappa e.r * s + dq e.r * ‖Z‖ ^ 2) -
          4 / (e.p * e.r) * ⟪W, D.C Z⟫ ≤ L := by
  obtain ⟨z,ε,hz,he,hε,hc,hd,hq⟩ := normalize_limit D h
  have hm : Tendsto (fun i => TwoSlot.Physical.cost e (z i) D.F / ε i ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun i => by rw [hc,div_self (sq_pos_of_pos (he i)).ne']
  obtain ⟨φ,W,Z,u,v,hφ,hrep,hu,hv,hw,hk,hW,hZ,hrest⟩ :=
    physical_relaxed R hz he hε (fun i => (hc i).le) hm hq
  exact ⟨W,Z,hW,hZ,weak_normal R hac htan (z := z ∘ φ) (ε := ε ∘ φ)
    (fun i => hz _) (fun i => he _) (hε.comp hφ.tendsto_atTop)
    (fun i => hc _) (hd.comp hφ.tendsto_atTop) hrep hu hv hw hk, hrest⟩

private lemma bare_positive_seq {b : BareExponents n} {L : ℝ}
    (h : SequenceAt (fun z : Pair n =>
        (AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
          eLpNorm z.1 (ENNReal.ofReal b.p) volume = 1 ∧
          eLpNorm z.2 (ENNReal.ofReal b.q) volume = 1) ∧
        (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x)
      (fun z => bianchiEgnellDeficit b z.1 z.2)
      (fun z => bareMazurDistSq b z.1 z.2) L) :
    SequenceAt (PositiveUnit b.toGlobal) (deficit b.toGlobal) (distanceSq b.toGlobal) L := by
  obtain ⟨z,hz,hd,hq⟩ := h
  simp only [bareMazurDistSq_eq_smooth,bianchiEgnellDeficit_eq_smooth] at hz hd hq
  refine ⟨z,fun j => ?_,hd,hq⟩
  obtain ⟨⟨hu,hf,hg⟩,hj⟩ := hz j
  exact ⟨⟨(unitPair_iff_eLpNorm_eq_one b _ _).mpr hu,hf.and hg⟩,hj⟩

end Modulation

/-! ## Minimization on the full normal space

The real tangent space is a graph. Orthogonality to it only imposes
one equation per critical singular pair. The surviving part in each
such pair has nonpositive interaction. This lets us retain the entire
normal space, without projecting away both singular coordinates.
-/

section Normal

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
  {n : ℕ} {e : BareExponents n} {a : H} {b : J}
  {C : J →L[ℝ] H} {K : Submodule ℝ H}

private def NormalPair (e : BareExponents n) (C : J →L[ℝ] H) (a : H) (b : J)
    (K : Submodule ℝ H) (x : H) (y : J) : Prop :=
  ⟪x,a⟫_ℝ = 0 ∧ ⟪y,b⟫_ℝ = 0 ∧
    ∀ z ∈ K, (e.P + 1) * ⟪x,z⟫_ℝ + (e.Q + 1) * e.P * ⟪y,(C†) z⟫_ℝ = 0

private lemma crit_center (hr : C b = a) (hc : (C†) a = b)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) {z : H} (hz : z ∈ K) :
    ⟪z,a⟫_ℝ = 0 := by
  have he := congrArg (fun t => ⟪t,a⟫_ℝ) ((hK z).mp hz)
  rw [real_inner_smul_left, ← adjoint_inner_right, hc, adjoint_inner_left,hr] at he
  exact (mul_eq_zero.mp (show (e.P * e.Q - 1) * ⟪z,a⟫_ℝ = 0 by linarith only [he])).resolve_left
    (sub_pos.mpr e.PQ_gt_one).ne'

private lemma normal_cross [FiniteDimensional ℝ K] (hr : C b = a) (hc : (C†) a = b)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h))
    {x : H} {y : J} (h : NormalPair e C a b K x y) :
    let N := ((ℝ ∙ a) ⊔ K)ᗮ
    ⟪x,C y⟫_ℝ ≤ ‖(C†).comp N.subtypeL‖ * ‖x‖ * ‖y‖ := by
  intro N
  let z := K.starProjection x
  have hz : z ∈ K := (K.orthogonalProjectionOnto x).property
  have horth : ∀ w ∈ K, ⟪x-z,w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal (K := K) x)
  have hx : x - z ∈ N := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_add_right,horth v hv,real_inner_smul_right,inner_sub_left,h.1,
      crit_center hr hc hK hz,sub_zero,mul_zero,zero_add]
  have hnorm : ‖x - z‖ ≤ ‖x‖ := by
    rw [show x - z = Kᗮ.starProjection x from (Submodule.starProjection_orthogonal_val (K := K) x).symm]
    exact Kᗮ.norm_starProjection_apply_le x
  have hi : 0 ≤ ⟪x,z⟫_ℝ := by
    have he := horth z hz
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at he
    rw [sub_eq_zero.mp he]
    exact sq_nonneg _
  have hc' : ⟪z,C y⟫_ℝ ≤ 0 := by
    have he := h.2.2 z hz
    rw [real_inner_comm ((C†) z) y, adjoint_inner_left] at he
    have hp := e.P_pos
    have hq := e.Q_pos
    apply nonpos_of_mul_nonpos_right _ (show 0 < (e.Q+1)*e.P by positivity)
    linarith only [he, mul_nonneg (show 0 ≤ e.P+1 by positivity) hi]
  have ho : ‖(C†) (x-z)‖ ≤ ‖(C†).comp N.subtypeL‖ * ‖x-z‖ :=
    ((C†).comp N.subtypeL).le_opNorm ⟨x-z,hx⟩
  calc
    _ ≤ ⟪x-z,C y⟫_ℝ := by rw [inner_sub_left]; linarith only [hc']
    _ = ⟪(C†) (x-z),y⟫_ℝ := (adjoint_inner_left ..).symm
    _ ≤ ‖(C†) (x-z)‖ * ‖y‖ := real_inner_le_norm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (ho.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg ((C†).comp N.subtypeL)))) (norm_nonneg _)

private lemma normal_vectors (e : BareExponents n) (hr : C b = a)
    {σ : ℝ} (hs : 0 < σ)
    {x : H} (hx : x ∈ ((ℝ ∙ a) ⊔ K)ᗮ) (hey : ‖(C†) x‖ = σ)
    (he : C ((C†) x) = σ ^ 2 • x) :
    ∃ y : J, ‖y‖ = 1 ∧ C y = σ • x ∧ (C†) x = σ • y ∧
      ∀ s t : ℝ, NormalPair e C a b K (s • x) (t • y) := by
  let y := σ⁻¹ • (C†) x
  have ho := (Submodule.mem_orthogonal' _ _).mp hx
  have ha := ho _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a))
  have h₁ : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hey,
      inv_mul_cancel₀ hs.ne']
  have h₂ : C y = σ • x := by
    dsimp only [y]
    rw [map_smul,he,smul_smul,sq,inv_mul_cancel_left₀ hs.ne']
  have h₃ : (C†) x = σ • y := by
    simp only [y,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  refine ⟨y,h₁,h₂,h₃,?_⟩
  intro s t
  refine ⟨by rw [real_inner_smul_left,ha,mul_zero],?_,?_⟩
  · dsimp only [y]
    rw [real_inner_smul_left,real_inner_smul_left,adjoint_inner_left,hr,ha,mul_zero,mul_zero]
  · intro z hz
    have hzx := ho _ (Submodule.mem_sup_right hz)
    rw [real_inner_smul_left,real_inner_smul_left,adjoint_inner_right,h₂,
      real_inner_smul_left,hzx]
    simp

private def realNormalBounds (e : BareExponents n) (C : J →L[ℝ] H) (a : H) (b : J)
    (K : Submodule ℝ H) (kp kq : ℝ) : Set ℝ :=
  {l | ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y, NormalPair e C a b K x y →
    l * (r + s + ‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ kp*r + kq*s +
      (dq e.p * ‖x‖ ^ 2 + dq e.q * ‖y‖ ^ 2 - 4 / (e.p*e.q) * ⟪x,C y⟫_ℝ)}

private lemma real_normal_best [FiniteDimensional ℝ K] (hr : C b = a) (hc : (C†) a = b)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h))
    {kp kq : ℝ} (hp : kp ≤ dq e.p) (hq : kq ≤ dq e.q) :
    let N := ((ℝ ∙ a) ⊔ K)ᗮ
    let σ := ‖(C†).comp N.subtypeL‖
    (0 < σ → ∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧ C ((C†) x) = σ ^ 2 • x) →
    IsGreatest (realNormalBounds e C a b K kp kq)
      (min (min kp kq) (lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q)))) := by
  intro N σ hatt
  let d := 2*σ/(e.p*e.q)
  have hb := local_constant_real kp kq (dq e.p) (dq e.q) d
  constructor
  · intro r s hr' hs' x y h
    have hi : ⟪x,C y⟫_ℝ ≤ σ * ‖x‖ * ‖y‖ := normal_cross hr hc hK h
    have hm := mul_le_mul_of_nonneg_left hi
      (div_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_pos e.p_pos e.q_pos).le)
    refine (hb.1 r s ‖x‖ ‖y‖ hr' hs').trans ?_
    unfold block
    dsimp only [d]
    simp only [div_eq_mul_inv] at hm ⊢
    linarith only [hm]
  · intro l hl
    have hz : NormalPair e C a b K 0 0 := by simp [NormalPair]
    have hk : l ≤ min kp kq := le_min (by simpa using hl 1 0 zero_le_one le_rfl 0 0 hz)
      (by simpa using hl 0 1 le_rfl zero_le_one 0 0 hz)
    apply le_min hk
    apply block_best
    intro s t
    rcases (norm_nonneg ((C†).comp N.subtypeL)).eq_or_lt with h|h
    · have he : 0 = σ := h
      rw [← he]
      unfold block
      simp only [mul_zero,zero_div,zero_mul,sub_zero,mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right ((le_min_iff.mp hk).1.trans hp) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ((le_min_iff.mp hk).2.trans hq) (sq_nonneg _))
    · obtain ⟨x,hx,hn,hey,he⟩ := hatt h
      obtain ⟨y,hy,hy',_,hnor⟩ := normal_vectors e hr (σ := σ) h hx hey he
      have h' := hl 0 0 le_rfl le_rfl _ _ (hnor s t)
      rw [map_smul,hy',real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,norm_smul,norm_smul,hn,hy,Real.norm_eq_abs,Real.norm_eq_abs,
        mul_one,mul_one,sq_abs,sq_abs] at h'
      unfold block
      simp only [div_eq_mul_inv] at h' ⊢
      linarith only [h']

private lemma phase_best (hr : C b = a) (hc : (C†) a = b)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h))
    (hpos : 0 < Module.finrank ℝ K)
    (hb : ∀ x, ⟪x,a⟫_ℝ = 0 → e.P * e.Q * ‖(C†) x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    let c₀ := √((e.p - 1) * (e.q - 1))
    IsGreatest {l : ℝ | ∀ u v, ⟪u,a⟫_ℝ = 0 → ⟪v,b⟫_ℝ = 0 →
      l * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ⟪u,C v⟫_ℝ}
      ((1-c₀)/2) := by
  intro c₀
  have hpq : 0 < (e.p - 1) * (e.q - 1) := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have hp : 0 < c₀ := Real.sqrt_pos.mpr hpq
  have he : e.P * e.Q * c₀^2 = 1 := by
    unfold BareExponents.P BareExponents.Q
    dsimp only [c₀]
    rw [Real.sq_sqrt hpq.le, one_div_mul_one_div, one_div, inv_mul_cancel₀ hpq.ne']
  have hm : 0 < e.P * e.Q := zero_lt_one.trans e.PQ_gt_one
  constructor
  · intro u v hu _
    have h : ‖(C†) u‖ ≤ c₀ * ‖u‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_of_mul_le_mul_left _ hm
      rw [mul_pow, ← mul_assoc, he,one_mul]
      exact hb u hu
    have hj : - ⟪u,C v⟫_ℝ ≤ c₀ * ‖u‖ * ‖v‖ := by
      rw [← adjoint_inner_left, ← inner_neg_left]
      refine (real_inner_le_norm ..).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    linarith only [hj, mul_nonneg hp.le (sq_nonneg (‖u‖ - ‖v‖))]
  · intro l hl
    have : Nontrivial K := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨z,hz⟩ := exists_ne (0:K)
    let u : H := z
    let v := (-c₀⁻¹) • (C†) u
    have hu : u ∈ K := z.property
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => hz (Subtype.ext h))
    have ha := crit_center hr hc hK hu
    have ha' : ⟪v,b⟫_ℝ = 0 := by
      dsimp only [v]
      rw [real_inner_smul_left, adjoint_inner_left,hr, ha, mul_zero]
    have hnorm : ‖(C†) u‖^2 = c₀^2 * ‖u‖^2 := by
      apply mul_left_cancel₀ hm.ne'
      rw [← mul_assoc, he,one_mul, ← real_inner_self_eq_norm_sq,adjoint_inner_left,
        ← real_inner_smul_right, ← (hK u).mp hu,real_inner_self_eq_norm_sq]
    have hv : ‖v‖^2 = ‖u‖^2 := by
      dsimp only [v]
      rw [norm_smul, norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mul_pow,
        hnorm, ← mul_assoc, ← mul_pow,inv_mul_cancel₀ hp.ne', one_pow,one_mul]
    have hx : ⟪u,C v⟫_ℝ = -c₀ * ‖u‖^2 := by
      dsimp only [v]
      rw [← adjoint_inner_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hnorm, ← mul_assoc, neg_mul, sq c₀, inv_mul_cancel_left₀ hp.ne']
    have ht := hl u v ha ha'
    rw [hv,hx] at ht
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
    linarith only [ht]

private def complexNormalBounds (e : BareExponents n) (C : J →L[ℝ] H) (a : H) (b : J)
    (K : Submodule ℝ H) (kp kq : ℝ) : Set ℝ :=
  {l | ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y, NormalPair e C a b K x y →
    ∀ u v, ⟪u,a⟫_ℝ = 0 → ⟪v,b⟫_ℝ = 0 →
    l * (r + s + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ kp*r + kq*s +
      (dq e.p * ‖x‖ ^ 2 + dq e.q * ‖y‖ ^ 2 - 4 / (e.p*e.q) * ⟪x,C y⟫_ℝ) +
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ⟪u,C v⟫_ℝ}

private lemma combined_best {kp kq R I : ℝ}
    (h₁ : IsGreatest (realNormalBounds e C a b K kp kq) R)
    (h₂ : IsGreatest {l : ℝ | ∀ u v, ⟪u,a⟫_ℝ = 0 → ⟪v,b⟫_ℝ = 0 →
      l * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ⟪u,C v⟫_ℝ} I) :
    IsGreatest (complexNormalBounds e C a b K kp kq) (min R I) := by
  constructor
  · intro r s hr hs x y h u v hu hv
    have hR := (mul_le_mul_of_nonneg_right (min_le_left R I)
      (show 0 ≤ r+s+‖x‖^2+‖y‖^2 by positivity)).trans (h₁.1 r s hr hs x y h)
    have hI := (mul_le_mul_of_nonneg_right (min_le_right R I)
      (show 0 ≤ ‖u‖^2+‖v‖^2 by positivity)).trans (h₂.1 u v hu hv)
    linarith only [hR,hI]
  · intro l hl
    apply le_min
    · apply h₁.2
      intro r s hr hs x y h
      simpa using hl r s hr hs x y h 0 0 (by simp) (by simp)
    · apply h₂.2
      intro u v hu hv
      simpa using hl 0 0 le_rfl le_rfl 0 0 (by simp [NormalPair]) u v hu hv

end Normal

section PhysicalNormal
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
open scoped RealInnerProductSpace
variable {n : ℕ} {e : BareExponents n}

private lemma graph_id (e : BareExponents n) : (e.P+1) * (e.q*e.Q/e.p) = (e.Q+1)*e.P := by
  have hp := e.p_pos
  have hq := sub_pos.mpr e.hq
  have hp' := sub_pos.mpr e.hp
  unfold BareExponents.P BareExponents.Q
  field_simp
  ring

private def observedLower (e : BareExponents n) (μ ν : Measure (Space n))
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ L : ℝ, SequenceAt (PositiveUnit e.toGlobal) (deficit e.toGlobal)
    (distanceSq e.toGlobal) L →
    ∃ (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν),
      (∫ x, W x ∂μ) = 0 ∧ (∫ x, Z x ∂ν) = 0 ∧
      (∀ A, A = (e.P * e.Q) • C ((C†) A) →
        ⟪W,A⟫ + (e.q * e.Q / e.p) * ⟪Z,(C†) A⟫ = 0) ∧
      ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s + ‖W‖ ^ 2 + ‖Z‖ ^ 2 = 1 ∧
        kappa e.p * r + dq e.p * ‖W‖ ^ 2 + (kappa e.q * s + dq e.q * ‖Z‖ ^ 2) -
          4 / (e.p * e.q) * ⟪W,C Z⟫ ≤ L

private lemma nonnegative_lower {S : CenteredSolution e.toGlobal} {f g : Space n → ℝ}
    (h : IsBareExtremal e f g) (hN : IsCenteredNormalization e S.U S.V f g)
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hL : Law e S f g)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    {L c : ℝ} (hseq : SequenceAt (PositiveUnit e.toGlobal) (deficit e.toGlobal)
      (distanceSq e.toGlobal) L)
    (hn : c ∈ realNormalBounds e S.fullOp (Lp.const 2 S.probU (1:ℝ))
      (Lp.const 2 S.probV (1:ℝ)) S.linKer (kappa e.p) (kappa e.q)) :
    c ≤ L := by
  have hobs := model_apply h hN hv hL (observedLower e) (by
    intro D R hac _ hF hm L hseq
    exact normalized_variation R hac (tangent_of_modes S hF hm R) hseq)
  obtain ⟨W,Z,hW,hZ,ho,r,s,hr,hs,hunit,hq⟩ := hobs L hseq
  have hn' := hn r s hr hs W Z ⟨(inner_const_one W).trans hW, (inner_const_one Z).trans hZ,by
    intro A hA
    rw [← graph_id, mul_assoc, ← mul_add, ho A (S.mem_linKer_iff.mp hA),mul_zero]⟩
  rw [hunit,mul_one] at hn'
  exact hn'.trans (le_trans (by ring_nf; exact le_rfl) hq)

private lemma spectral_lower {S : CenteredSolution e.toGlobal} {f g : Space n → ℝ}
    (h : IsBareExtremal e f g) (hN : IsCenteredNormalization e S.U S.V f g)
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hL : Law e S f g)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    {L : ℝ} (hseq : SequenceAt (PositiveUnit e.toGlobal) (deficit e.toGlobal)
      (distanceSq e.toGlobal) L) :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
    let σ := ‖(S.fullOp†).comp N.subtypeL‖
    min (min (kappa e.p) (kappa e.q)) (lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q))) ≤ L := by
  intro N σ
  have hdim : 0 < Module.finrank ℝ S.linKer := by
    rw [(fullKernelData S hv).1]; split <;> omega
  have : FiniteDimensional ℝ S.linKer := Module.finite_of_finrank_pos hdim
  apply nonnegative_lower h hN hv hL hseq
  exact (real_normal_best (e := e) (K := S.linKer) (full_row S) (full_col S)
    (fun _ => S.mem_linKer_iff) (kappa_le_dq e.hp) (kappa_le_dq e.hq)
    (normal_spectrum S hv).2).1

end PhysicalNormal

/-! ## Recovery of prescribed real velocities on the Mazur spheres

After truncation and centering, add a constant correction to each
slot to keep its squared norm exactly one. A common choice of step
makes the displacements uniformly small, even for unbounded limiting
velocities. -/

section RealArc

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma small_approx [IsProbabilityMeasure μ] (W : Ltwo μ) (hW : meanZero W) (hn : ‖W‖ < 1/2) :
    ∃ (x : ℕ → Ltwo μ) (B : ℕ → ℝ), Tendsto x atTop (𝓝 W) ∧
      ∀ j, 0 ≤ B j ∧ meanZero (x j) ∧ ‖x j‖ ≤ 1/2 ∧ ∀ᵐ y ∂μ, |x j y| ≤ B j := by
  obtain ⟨x,B,hx,hl⟩ := exists_bounded_centered_approx W hW
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.norm.eventually (gt_mem_nhds hn))
  exact ⟨fun i => x (i+N),fun i => B (i+N),hl.comp (tendsto_add_atTop_nat N),fun i =>
    ⟨(hx _).1,(hx _).2.1,(hN _ (Nat.le_add_left N i)).le,(hx _).2.2⟩⟩

private lemma sphere_shift {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) :
    let b := √(1-t^2*a^2) - 1
    b^2 + 2*b + t^2*a^2 = 0 ∧ |b| ≤ t^2/4 ∧ b^2 + t^2*a^2 ≤ t^2/2 := by
  intro b
  have hn : t^2 * a^2 ≤ t^2 / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 2) (sq_nonneg t)]
  have hle : 0 ≤ 1-t^2*a^2 := by nlinarith only [hn, sq_le_sq' (by linarith : -1 ≤ t) ht']
  have he : b^2 + 2*b + t^2*a^2 = 0 := by
    dsimp only [b]; nlinarith only [Real.sq_sqrt hle]
  have hb : -1 ≤ b := by dsimp only [b]; linarith only [Real.sqrt_nonneg (1-t^2*a^2)]
  have hb' : b ≤ 0 := by nlinarith only [he,sq_nonneg b,mul_nonneg (sq_nonneg t) (sq_nonneg a)]
  have hb'' : |b| ≤ t^2/4 := by rw [abs_of_nonpos hb']; nlinarith only [hb,hb',hn,he]
  exact ⟨he,hb'',by linarith only [he,hb'',neg_le_abs b]⟩

private lemma small_steps (B C : ℕ → ℝ) (hb : ∀ j, 0 ≤ B j) (hc : ∀ j, 0 ≤ C j) :
    ∃ ε δ : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j, 0 < ε j ∧ ε j ≤ δ j ∧ δ j ≤ 1/4 ∧ ε j * B j ≤ δ j ∧ ε j * C j ≤ δ j := by
  let δ := fun j : ℕ => (1 / ((j:ℝ)+1))/4
  let ε := fun j : ℕ => δ j / (1 + B j + C j)
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)
  have h : ∀ j, 0 < ε j ∧ ε j ≤ δ j ∧ δ j ≤ 1/4 ∧
      ε j * B j ≤ δ j ∧ ε j * C j ≤ δ j := by
    intro j
    have hb' := hb j
    have hc' := hc j
    have hp : 0 < δ j := by dsimp only [δ]; positivity
    have hε : 0 < ε j := div_pos hp (by positivity)
    have he : ε j * (1 + B j + C j) = δ j := div_mul_cancel₀ _ (by positivity)
    have hm := mul_nonneg hε.le hb'
    have hn := mul_nonneg hε.le hc'
    refine ⟨hε,by linarith only [he,hm,hn],?_,by linarith only [he,hn,hε],
      by linarith only [he,hm,hε]⟩
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4)
    exact (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)
  exact ⟨ε,δ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun j => (h j).1.le) (fun j => (h j).2.1),hd,h⟩

private lemma sphere_arc [IsProbabilityMeasure μ] {W : Ltwo μ} {x : ℕ → Ltwo μ} {B : ℕ → ℝ}
    (hl : Tendsto x atTop (𝓝 W))
    (hx : ∀ j, 0 ≤ B j ∧ meanZero (x j) ∧ ‖x j‖ ≤ 1/2 ∧ ∀ᵐ y ∂μ, |x j y| ≤ B j)
    {ε δ : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (ht : ∀ j, 0 < ε j ∧ ε j ≤ δ j ∧ δ j ≤ 1/4 ∧ ε j * B j ≤ δ j) :
    ∃ u : ℕ → Ltwo μ, Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W) ∧
      ∀ j, ‖u j‖^2 ≤ (ε j)^2/2 ∧ (∫ y, (1 + u j y)^2 ∂μ) = 1 ∧
        ∀ᵐ y ∂μ, |u j y| ≤ 2 * δ j := by
  let a := Lp.const 2 μ (1:ℝ)
  let b := fun j => √(1 - ε j ^ 2 * ‖x j‖ ^ 2) - 1
  let u := fun j => b j • a + ε j • x j
  have ha : ‖a‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,inner_const_one,integral_congr_ae (Lp.coeFn_const 2 μ (1:ℝ))]
    simp [Function.const]
  have hc (j : ℕ) : ⟪a,x j⟫ = 0 := by
    rw [real_inner_comm,inner_const_one]; exact (hx j).2.1
  have h (j : ℕ) := sphere_shift (norm_nonneg _) (hx j).2.2.1 (ht j).1
    (by linarith only [(ht j).2.1,(ht j).2.2.1])
  have hb : Tendsto (fun j => (ε j)⁻¹ * b j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hf : Tendsto (fun j => ε j / 4) atTop (𝓝 0) := by simpa using hε.div_const 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun _ => norm_nonneg _) fun j => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (ht j).1),inv_mul_le_iff₀ (ht j).1]
    exact (h j).2.1.trans_eq (by ring)
  refine ⟨u,?_,?_⟩
  · have hlim := (hb.smul (tendsto_const_nhds (x := a))).add hl
    rw [zero_smul,zero_add] at hlim
    refine hlim.congr fun j => ?_
    dsimp only [u]
    rw [smul_add,smul_smul,inv_smul_smul₀ (ht j).1.ne']
  intro j
  have hnorm : ‖u j‖^2 = b j^2 + ε j^2 * ‖x j‖^2 := by
    dsimp only [u]
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hc,norm_smul,
      norm_smul,mul_pow,mul_pow,ha,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  refine ⟨hnorm.trans_le (h j).2.2,?_,?_⟩
  · have he : ‖a + u j‖ ^ 2 = 1 := by
      have hi : ⟪a,u j⟫ = b j := by
        dsimp only [u]
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
          real_inner_self_eq_norm_sq,ha,hc]; ring
      rw [norm_add_sq_real,ha,hi,hnorm]
      have he : b j^2 + 2*b j + ε j^2*‖x j‖^2 = 0 := (h j).1
      linarith only [he]
    rw [ltwo_norm_sq] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [Lp.coeFn_add a (u j), Lp.coeFn_const 2 μ (1:ℝ)] with y hy hy'
    rw [hy,Pi.add_apply,show a y = 1 from hy']
  · filter_upwards [Lp.coeFn_add (b j • a) (ε j • x j),Lp.coeFn_smul (b j) a,
      Lp.coeFn_const 2 μ (1:ℝ),Lp.coeFn_smul (ε j) (x j),(hx j).2.2.2] with y h₁ h₂ h₃ h₄ h₅
    dsimp only [u]
    rw [h₁, Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,show a y = 1 from h₃,mul_one,
      h₄,Pi.smul_apply,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (ht j).1]
    have ht' := (ht j).2.1.trans (ht j).2.2.1
    have hb' : |b j| ≤ ε j^2/4 := (h j).2.1
    nlinarith only [hb',(ht j).1,ht',(ht j).2.1,
      (mul_le_mul_of_nonneg_left h₅ (ht j).1.le).trans (ht j).2.2.2]

private def inv_step (p : ℝ) (u : Ltwo μ) (x : X) : ℝ :=
  (max 0 (1 + u x)) ^ (2/p) - 1

private lemma step_meas (p : ℝ) (u : Ltwo μ) : Measurable (inv_step p u) :=
  ((measurable_const.max (measurable_const.add (Lp.stronglyMeasurable u).measurable)).pow_const
    _).sub measurable_const

private lemma step_nn (p : ℝ) (u : Ltwo μ) (x : X) : 0 ≤ 1 + inv_step p u x := by
  rw [inv_step,add_sub_cancel]
  exact Real.rpow_nonneg (le_max_left _ _) _

private lemma step_inverse {p : ℝ} (hp : 0 < p) (u : Ltwo μ) {x : X} (hx : |u x| ≤ 1/2) :
    u x = (1 + inv_step p u x) ^ (p/2) - 1 := by
  rw [inv_step,add_sub_cancel,← Real.rpow_mul (le_max_left _ _),
    show 2/p * (p/2) = 1 by field_simp,Real.rpow_one,
    max_eq_right (by linarith [(abs_le.mp hx).1] : 0 ≤ 1 + u x),add_sub_cancel_left]

private lemma step_taylor {p : ℝ} (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ (u : Ltwo μ) (x : X), |u x| ≤ 1/2 →
      |mazurCostC p ((1 + inv_step p u x : ℝ) : ℂ) - dq p * u x ^ 2| ≤ C * |u x| ^ 3 := by
  obtain ⟨C,hC,h⟩ := mazurCostC_inv_taylor hp
  refine ⟨C,hC,?_⟩
  intro u x hx
  have hpos : 0 < 1 + u x := by linarith [(abs_le.mp hx).1]
  have hr : radial (2/p) (1 + (u x : ℂ)) = ((1 + inv_step p u x : ℝ) : ℂ) := by
    rw [inv_step,add_sub_cancel,max_eq_right hpos.le, ← Complex.ofReal_one,
      ← Complex.ofReal_add,radial,Complex.norm_real,Real.norm_of_nonneg hpos.le,
      Complex.real_smul,← Complex.ofReal_mul,← Real.rpow_add_one hpos.ne',sub_add_cancel]
  have hh := h (u x : ℂ) (by simpa [Real.norm_eq_abs] using hx)
  simpa only [hr,Complex.ofReal_re,Complex.ofReal_im,zero_pow two_ne_zero,mul_zero,
    add_zero,Complex.norm_real,Real.norm_eq_abs] using hh

private lemma step_cost {p : ℝ} (hp : 1 < p) {ε δ : ℕ → ℝ} (he : ∀ j, 0 < ε j)
    (hd : Tendsto δ atTop (𝓝 0)) (hd' : ∀ j, δ j ≤ 1/4)
    {u : ℕ → Ltwo μ} {W : Ltwo μ} (hl : Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W))
    (hb : ∀ j, ∀ᵐ x ∂μ, |u j x| ≤ 2 * δ j)
    (hi : ∀ j, Integrable (fun x => mazurCostC p ((1 + inv_step p (u j) x : ℝ) : ℂ)) μ) :
    Tendsto (fun j => (∫ x, mazurCostC p ((1 + inv_step p (u j) x : ℝ) : ℂ) ∂μ) / ε j ^ 2)
      atTop (𝓝 (dq p * ‖W‖ ^ 2)) := by
  obtain ⟨C,hC,h⟩ := step_taylor (μ := μ) hp
  have ht : Tendsto (fun j => ‖u j‖^2 / ε j^2) atTop (𝓝 (‖W‖^2)) := by
    refine (hl.norm.pow 2).congr fun j => ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (he j).le),mul_pow,inv_pow,inv_mul_eq_div]
  have hzero : Tendsto (fun j => C * (2 * δ j) * (‖u j‖^2 / ε j^2)) atTop (𝓝 0) := by
    simpa using ((hd.const_mul 2).const_mul C).mul ht
  have heq (j : ℕ) :
      |(∫ x, mazurCostC p ((1 + inv_step p (u j) x : ℝ) : ℂ) ∂μ) / ε j ^ 2 -
        dq p * (‖u j‖^2 / ε j^2)| ≤ C * (2 * δ j) * (‖u j‖^2 / ε j^2) := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos (he j)),← mul_div_assoc,
      div_le_div_iff_of_pos_right (sq_pos_of_pos (he j)),ltwo_norm_sq,
      ← integral_const_mul,← integral_const_mul,
      ← integral_sub (hi j) ((Lp.memLp (u j)).integrable_sq.const_mul _),← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((Lp.memLp (u j)).integrable_sq.const_mul _)
    filter_upwards [hb j] with x hx
    rw [Real.norm_eq_abs]
    refine (h (u j) x (by linarith only [hx,hd' j])).trans ?_
    rw [pow_succ, sq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hC.le).trans_eq
      (by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (ht.const_mul (dq p)).sub hzero)
    (by simpa only [add_zero] using (ht.const_mul (dq p)).add hzero)
    (fun j => by linarith only [(abs_le.mp (heq j)).1])
    (fun j => by linarith only [(abs_le.mp (heq j)).2])

end RealArc

section RealStep

variable {n : ℕ} {μ : Measure (Space n)}

/-- Realization in one physical slot, including the change of measure. -/
private lemma physical_step [Nonempty (Fin n)] {F : Space n → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : Measurable F) (hm : MemLp F (ENNReal.ofReal p) volume)
    (hpF : ∀ x, x ≠ 0 → 0 < F x)
    (hac : (volume : Measure (Space n)) ≪ μ)
    (hl : ∀ g : Space n → ℝ, Measurable g → (∫ x, g x * F x ^ p) = ∫ x, g x ∂μ)
    {u : Ltwo μ} (hu : (∫ x, (1 + u x)^2 ∂μ) = 1)
    (hb : ∀ᵐ x ∂μ, |u x| ≤ 1/2) :
    let h := inv_step p u
    let f := fun x => F x * (1 + h x)
    MemLp f (ENNReal.ofReal p) volume ∧ (∫ x, |f x| ^ p) = 1 ∧
      (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, u x = (f x / F x) ^ (p/2) - 1) ∧
      (∀ᵐ x ∂μ, u x = (1 + h x)^(p/2) - 1) ∧
      MemLp (fun x => F x * h x) (ENNReal.ofReal p) volume := by
  intro h f
  have h₀ := step_nn p u
  have hF := (volume.ae_ne (0 : Space n)).mono fun x hx => hpF x hx
  have hf' : MemLp f (ENNReal.ofReal p) volume := by
    refine hm.of_le_mul (c := 2 ^ (2/p))
      (hf.mul (measurable_const.add (step_meas p u))).aestronglyMeasurable ?_
    filter_upwards [hac.ae_le hb] with x hx
    dsimp only [f,h]
    rw [norm_mul, Real.norm_of_nonneg (h₀ x),inv_step,add_sub_cancel,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_max_left _ _)
      (max_le (by norm_num) (by linarith [(abs_le.mp hx).2])) (by positivity)) (norm_nonneg _)
  have hu' : ∀ᵐ x ∂μ, u x = (1 + h x)^(p/2) - 1 := hb.mono fun _ hx => step_inverse hp u hx
  refine ⟨hf',?_,(hF.mono fun x hx => mul_nonneg hx.le (h₀ x)),?_,hu',?_⟩
  · rw [← hu,← hl (fun x => (1 + u x)^2) ((measurable_const.add (Lp.stronglyMeasurable u).measurable).pow_const 2)]
    apply integral_congr_ae
    filter_upwards [hF,hac.ae_le hu'] with x hx hx'
    dsimp only [f]
    rw [abs_of_nonneg (mul_nonneg hx.le (h₀ x)), Real.mul_rpow hx.le (h₀ x),
      hx',add_sub_cancel,half_square (h₀ x), mul_comm]
  · filter_upwards [hF,hac.ae_le hu'] with x hx hx'
    dsimp only [f]
    rw [mul_div_cancel_left₀ _ hx.ne']
    exact hx'
  · refine (hf'.sub hm).ae_eq (.of_forall fun x => ?_)
    dsimp only [f,Pi.sub_apply]; ring

open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

private lemma cost_triangle {e : Exponents n} {x y z : Pair n}
    (hx : PositiveUnit e x) (hy : PositiveUnit e y) (hz : PositiveUnit e z) :
    TwoSlot.Physical.cost e y z ≤
      2 * TwoSlot.Physical.cost e x y + 2 * TwoSlot.Physical.cost e x z := by
  have h₁ := mazur_triangle_global (p_pos e)
    (unit_slots hy.1).1 (unit_slots hx.1).1 (unit_slots hz.1).1
  have h₂ := mazur_triangle_global (r_pos e)
    (unit_slots hy.1).2 (unit_slots hx.1).2 (unit_slots hz.1).2
  have symm (f g : Space n → ℝ) (p : ℝ) :
      mazurDistSq volume p f g = mazurDistSq volume p g f :=
    integral_congr_ae (.of_forall fun _ => by dsimp only; rw [norm_sub_rev])
  rw [symm y.1 x.1] at h₁
  rw [symm y.2 x.2] at h₂
  unfold TwoSlot.Physical.cost mazurCost
  linarith only [h₁,h₂]

end RealStep

/-! ## Real second variation and exact quotient along normal directions -/

section RealRecovery
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

set_option maxHeartbeats 1400000

private lemma recover_velocity (R : Regular D) (W : Lp ℝ 2 D.μ) (Z : Lp ℝ 2 D.ν)
    (hW : meanZero W) (hZ : meanZero Z) (hnW : ‖W‖ < 1/2) (hnZ : ‖Z‖ < 1/2) :
    ∃ (z : ℕ → Pair n) (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 D.μ) (v : ℕ → Lp ℝ 2 D.ν),
      (∀ j, PositiveUnit e (z j)) ∧ (∀ j, 0 < ε j) ∧ (∀ j, ε j ≤ 1) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ j, Represents D (z j) (u j) (v j)) ∧
      Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W) ∧
      Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 Z) ∧
      (∀ j, TwoSlot.Physical.cost e (z j) D.F ≤ ε j ^ 2) ∧
      Tendsto (fun j => deficit e (z j) / ε j ^ 2) atTop
        (𝓝 (dq e.p * ‖W‖ ^ 2 + dq e.r * ‖Z‖ ^ 2 - 4 / (e.p * e.r) * ⟪W,D.C Z⟫)) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := D.probμ
  have := D.probν
  obtain ⟨x,B,hx,hB⟩ := small_approx W hW hnW
  obtain ⟨y,C,hy,hC⟩ := small_approx Z hZ hnZ
  obtain ⟨ε,δ,hε,hδ,ht⟩ := small_steps B C (fun j => (hB j).1) (fun j => (hC j).1)
  have he := fun j => (ht j).1
  have hd := fun j => (ht j).2.2.1
  obtain ⟨u,hu,hs⟩ := sphere_arc hx hB hε (δ := δ)
    (fun j => ⟨he j,(ht j).2.1,hd j,(ht j).2.2.2.1⟩)
  obtain ⟨v,hv,hr⟩ := sphere_arc hy hC hε (δ := δ)
    (fun j => ⟨he j,(ht j).2.1,hd j,(ht j).2.2.2.2⟩)
  have h₁ := D.left
  have h₂ := D.right
  simp only [R.base,id_eq] at h₁ h₂
  have hu' := fun j => physical_step (p_pos e) D.measF D.ext.1.1 (fun x hx => (D.pos x hx).1)
    R.acU h₁ (hs j).2.1 ((hs j).2.2.mono fun _ h => h.trans (by linarith only [hd j]))
  have hv' := fun j => physical_step (r_pos e) D.measG D.ext.1.2.1 (fun x hx => (D.pos x hx).2)
    R.acV h₂ (hr j).2.1 ((hr j).2.2.mono fun _ h => h.trans (by linarith only [hd j]))
  let z := fun j => ((fun x => D.F.1 x * (1 + inv_step e.p (u j) x)),
    fun y => D.F.2 y * (1 + inv_step e.r (v j) y))
  have hz : ∀ j, PositiveUnit e (z j) := fun j =>
    ⟨⟨(hu' j).1,(hv' j).1,(hu' j).2.1,(hv' j).2.1⟩,(hu' j).2.2.1.and (hv' j).2.2.1⟩
  have huv : ∀ j, Represents D (z j) (u j) (v j) :=
    fun j => ⟨(hu' j).2.2.2.1,(hv' j).2.2.2.1⟩
  have hbd : ∀ j, ‖u j‖^2 + ‖v j‖^2 ≤ ε j^2 :=
    fun j => by linarith only [(hs j).1,(hr j).1]
  refine ⟨z,ε,u,v,hz,he,fun j => by linarith only [(ht j).2.1,hd j],hε,huv,hu,hv,?_,?_⟩
  · intro j
    have hh := scaled_distance R (hz j) ⟨D.ext.1,D.ext.2.1⟩ (huv j) (represents_zero R) 1
    simp only [one_pow,div_one,inv_one,one_smul,sub_zero] at hh
    exact hh.trans_le (hbd j)
  have hdef := fun j => D.deficit_id (hz j) (step_meas e.p (u j)) (step_meas e.r (v j))
    (by rw [R.base]; exact .of_forall fun _ => rfl) (by rw [R.base]; exact .of_forall fun _ => rfl)
  have hleft := step_cost (p_gt_one e) he hδ hd hu (fun j => (hs j).2.2) (fun j => (hdef j).1)
  have hright := step_cost (r_gt_one e) he hδ hd hv (fun j => (hr j).2.2) (fun j => (hdef j).2.1)
  have hcross := D.cross (fun j => step_meas e.p (u j)) (fun j => step_meas e.r (v j))
    (fun j => step_nn _ _) (fun j => step_nn _ _)
    (fun j => by rw [R.base]; exact (hu' j).2.2.2.2.2)
    (fun j => by rw [R.base]; exact (hv' j).2.2.2.2.2)
    he hε (fun j => (hu' j).2.2.2.2.1) (fun j => (hv' j).2.2.2.2.1) hbd
    (fun w => hu.inner tendsto_const_nhds) (fun w => hv.inner tendsto_const_nhds)
  refine ((hleft.add hright).sub hcross).congr fun j => ?_
  rw [(hdef j).2.2,sub_div,add_div]

private lemma competing_optimizers (R : Regular D) {z : ℕ → Pair n}
    (hz : ∀ j, PositiveUnit e (z j)) {ε : ℕ → ℝ}
    (he : ∀ j, 0 < ε j) (he' : ∀ j, ε j ≤ 1) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ j, TwoSlot.Physical.cost e (z j) D.F ≤ ε j ^ 2) :
    ∃ (φ : ℕ → ℕ) (f : ℕ → Pair n) (A : Lp ℝ 2 D.μ) (B : Lp ℝ 2 D.ν)
      (a : ℕ → Lp ℝ 2 D.μ) (b : ℕ → Lp ℝ 2 D.ν),
      StrictMono φ ∧ (∀ j, e.extremal (f j)) ∧
      (∀ j, TwoSlot.Physical.cost e (z (φ j)) (f j) ≤
        distanceSq e (z (φ j)) + ε (φ j) ^ 3) ∧
      (∀ j, Represents D (f j) (a j) (b j)) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • a j) atTop (𝓝 A) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • b j) atTop (𝓝 B) ∧
      A = (e.P*e.Q) • D.C ((D.C†) A) ∧ B = (e.r * e.Q / e.p) • (D.C†) A := by
  have hex : ∀ j, ∃ f, e.extremal f ∧
      TwoSlot.Physical.cost e (z j) f ≤ distanceSq e (z j) + ε j ^ 3 := by
    intro j
    have h := lt_add_of_pos_right (distanceSq e (z j)) (pow_pos (he j) 3)
    obtain ⟨_,⟨f,hf,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt ((optimizers_ne e).image _) h
    exact ⟨f,hf,hlt.le⟩
  choose f hf hd using hex
  let η := fun i => 3 * ε i
  have hp : ∀ i, 0 < η i := fun i => mul_pos (by norm_num) (he i)
  have hη : Tendsto η atTop (𝓝 0) := by simpa using hε.const_mul 3
  have hm : ∀ i, TwoSlot.Physical.cost e (f i) D.F ≤ η i ^ 2 := by
    intro i
    refine (cost_triangle (hz i) ⟨(hf i).1,(hf i).2.1⟩ ⟨D.ext.1,D.ext.2.1⟩).trans ?_
    dsimp only [η]
    nlinarith only [hd i, (cost_lower D.ext (z i)).trans (hc i),hc i,
      mul_le_mul_of_nonneg_left (he' i) (sq_nonneg (ε i)), sq_nonneg (ε i)]
  have hi : ∀ i, TwoSlot.Physical.cost e (f i) D.F / η i^2 ∈ Icc (0:ℝ) 1 :=
    fun i => ⟨div_nonneg (TwoSlot.Physical.cost_nonneg ..) (sq_nonneg _),
      (div_le_one (sq_pos_of_pos (hp i))).mpr (hm i)⟩
  obtain ⟨m,_,φ,hφ,hm'⟩ := isCompact_Icc.tendsto_subseq hi
  have hdef : Tendsto (fun i => deficit e (f (φ i)) / η (φ i)^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [deficit, optimizer_value (hf (φ i)), abs_of_pos (sharpConst_pos _),
      div_self (sharpConst_pos e).ne', sub_self, zero_div]
  obtain ⟨ψ,A,B,a,b,hψ,hrep,ha,hb,_,hA,hB⟩ :=
    flat R (z := fun i => f (φ i)) (fun i => ⟨(hf _).1,(hf _).2.1⟩)
      (ε := fun i => η (φ i)) (fun i => hp _) (hη.comp hφ.tendsto_atTop)
      (fun i => hm _) hm' hdef
  let τ := φ ∘ ψ
  have aux {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {X : H} {v : ℕ → H}
      (h : Tendsto (fun j => (η (τ j))⁻¹ • v j) atTop (𝓝 X)) :
      Tendsto (fun j => (ε (τ j))⁻¹ • v j) atTop (𝓝 ((3:ℝ) • X)) := by
    refine (h.const_smul (3:ℝ)).congr fun j => ?_
    dsimp only [η]
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (3:ℝ) ≠ 0),one_mul]
  refine ⟨τ, f ∘ τ, (3:ℝ) • A, (3:ℝ) • B, a,b,hφ.comp hψ,fun j => hf _,fun j => hd _,
    hrep,aux ha,aux hb,?_,?_⟩
  · rw [map_smul,map_smul,smul_comm (e.P*e.Q),← hA]
  · rw [map_smul,smul_comm (e.r * e.Q / e.p),← hB]

private lemma normal_distance (R : Regular D)
    {z : ℕ → Pair n} (hz : ∀ j, PositiveUnit e (z j))
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (he' : ∀ j, ε j ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → Lp ℝ 2 D.μ} {v : ℕ → Lp ℝ 2 D.ν}
    (huv : ∀ j, Represents D (z j) (u j) (v j))
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    (hu : Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W))
    (hv : Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 Z))
    (hc : ∀ j, TwoSlot.Physical.cost e (z j) D.F ≤ ε j ^ 2)
    (ho : ∀ A, A = (e.P * e.Q) • D.C ((D.C†) A) →
      ⟪W,A⟫ + (e.r * e.Q / e.p) * ⟪Z,(D.C†) A⟫ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => distanceSq e (z (φ j)) / ε (φ j)^2) atTop (𝓝 (‖W‖^2 + ‖Z‖^2)) := by
  obtain ⟨φ,f,A,B,a,b,hφ,hf,hd,hrep,ha,hb,hA,hB⟩ := competing_optimizers R hz he he' hε hc
  have ht := hφ.tendsto_atTop
  have hup := ((hu.comp ht).norm.pow 2).add ((hv.comp ht).norm.pow 2)
  have hlo := ((((hu.comp ht).sub ha).norm.pow 2).add (((hv.comp ht).sub hb).norm.pow 2)).sub (hε.comp ht)
  have hlim : ‖W‖^2 + ‖Z‖^2 ≤ ‖W-A‖^2 + ‖Z-B‖^2 - 0 := by
    have hh : ⟪W,A⟫ + ⟪Z,B⟫ = 0 := by rw [hB,real_inner_smul_right]; exact ho _ hA
    rw [norm_sub_sq_real,norm_sub_sq_real]
    linarith only [hh,sq_nonneg ‖A‖,sq_nonneg ‖B‖]
  have h₁ : Tendsto (fun j =>
      TwoSlot.Physical.cost e (z (φ j)) (f j) / ε (φ j)^2 - ε (φ j)) atTop
      (𝓝 (‖W-A‖^2 + ‖Z-B‖^2 - 0)) := by
    refine hlo.congr fun j => ?_
    rw [scaled_distance R (hz _) ⟨(hf _).1,(hf _).2.1⟩ (huv _) (hrep j)]; rfl
  have h₂ : Tendsto (fun j => TwoSlot.Physical.cost e (z (φ j)) D.F / ε (φ j)^2)
      atTop (𝓝 (‖W‖^2 + ‖Z‖^2)) := by
    refine hup.congr fun j => ?_
    rw [scaled_distance R (hz _) ⟨D.ext.1,D.ext.2.1⟩ (huv _) (represents_zero R),
      smul_zero,smul_zero,sub_zero,sub_zero]; rfl
  have hl (j : ℕ) : TwoSlot.Physical.cost e (z (φ j)) (f j) / ε (φ j)^2 - ε (φ j) ≤
      distanceSq e (z (φ j)) / ε (φ j)^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (sq_pos_of_pos (he _)),add_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos (he _)).ne']
    exact (hd j).trans_eq (by ring)
  have hh := fun j => div_le_div_of_nonneg_right (cost_lower D.ext (z (φ j))) (sq_nonneg (ε (φ j)))
  have heq := le_antisymm (le_of_tendsto_of_tendsto h₁ h₂
    (Eventually.of_forall fun j => (hl j).trans (hh j))) hlim
  rw [heq] at h₁
  exact ⟨φ,hφ,tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ hl hh⟩

end RealRecovery

/-- Coefficients of a minimizing eigenvector of the real two-by-two block. -/
private lemma block_vector (a b c : ℝ) (hc : 0 < c) :
    ∃ s t : ℝ, |s| < 1/2 ∧ |t| < 1/2 ∧ 0 < s^2+t^2 ∧
      block a b c s t = lowerRoot a b c * (s^2+t^2) := by
  let d := lowerRoot a b c
  obtain ⟨ha,_,he⟩ := root_control a b c
  change (a-d)*(b-d) = c^2 at he
  have hu : 0 ≤ a-d := sub_nonneg.mpr ha
  let k := 4*(1+c+(a-d))
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨c/k,(a-d)/k,?_,?_,add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (div_pos hc hk)) (sq_nonneg _),?_⟩
  · rw [abs_of_pos (div_pos hc hk), div_lt_iff₀ hk]; dsimp only [k]; linarith
  · rw [abs_of_nonneg (div_nonneg hu hk.le), div_lt_iff₀ hk]; dsimp only [k]; linarith
  · change a * (c/k)^2 + b * ((a-d)/k)^2 - 2*c*(c/k)*((a-d)/k) =
      d * ((c/k)^2 + ((a-d)/k)^2)
    field_simp
    linear_combination (a-d)*he

/-! ## Comparison of the three physical local coefficients -/

section Coefficients
open HlsLean.SmoothDependence
variable {n : ℕ} {e : BareExponents n}

private lemma sign_min {p : ℝ} (hp : 0 < p) {f g : Space n → ℝ}
    (hf : UnitLp volume p f) (hg : UnitLp volume p g)
    (hf' : ∀ᵐ x, 0 ≤ f x) (hg' : ∀ᵐ x, 0 ≤ g x)
    {s : ℝ} (hs : s ∈ ({-1,1} : Set ℝ)) :
    mazurDistSq volume p f g ≤ mazurDistSq volume p f (fun x => s * g x) := by
  simp only [mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl|rfl
  · simp only [neg_one_mul]
    have hn : UnitLp volume p (fun x => -g x) := ⟨hg.1.neg, by simpa [moment] using hg.2⟩
    apply integral_mono_ae (distanceTerm_int hp hf hg) (distanceTerm_int hp hf hn)
    filter_upwards [hf',hg'] with x hx hy
    have hneg : mazur p (-g x) = -mazur p (g x) := by simp [mazur, radial]
    rw [distanceTerm,distanceTerm,hneg,mazur_nonnegative hx hp, mazur_nonnegative hy hp,
      Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs]
    nlinarith only [mul_nonneg (Real.rpow_nonneg hx (p/2)) (Real.rpow_nonneg hy (p/2))]
  · simp

private lemma signed_nonneg {z : Pair n} (hz : PositiveUnit e.toGlobal z) :
    signedRealMazurDistSq e z.1 z.2 = distanceSq e.toGlobal z := by
  rw [← BareBridge.bareMazurDistSq_eq_smooth]
  refine le_antisymm (signed_le_bare e z.1 z.2) (le_csInf (nonempty_signed e z.1 z.2) ?_)
  rintro _ ⟨F,G,a,b,h,ha,hb,rfl⟩
  obtain ⟨hf,hg⟩ := unit_slots hz.1
  obtain ⟨hF,hG⟩ := extSlots h
  exact (bare_le h z.1 z.2).trans (add_le_add
    (sign_min e.p_pos hf hF (hz.2.mono fun _ h => h.1) h.2.2.1 ha)
    (sign_min e.q_pos hg hG (hz.2.mono fun _ h => h.2) h.2.2.2.1 hb))

private lemma compare_sequence {X : Type*} {U : X → Prop} {d D : X → ℝ} {c L : ℝ}
    (hl : LocalBE.LocalLower U D d c) (h : SequenceAt U D d L) : c ≤ L := by
  obtain ⟨u,hu,hd,hq⟩ := h
  by_contra! h
  obtain ⟨δ,hδ,hb⟩ := hl ((c-L)/2) (half_pos (sub_pos.mpr h))
  have hs : L < c - (c-L)/2 := by linarith
  obtain ⟨j,hj,hr⟩ := ((hd.eventually (gt_mem_nhds hδ)).and
    (hq.eventually (gt_mem_nhds hs))).exists
  exact hr.not_ge ((le_div_iff₀ (hu j).2).mpr (hb _ (hu j).1 (hu j).2 hj))

private def realSphere (e : BareExponents n) (z : Pair n) :=
  AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
    eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1

private def complexSphere (e : BareExponents n) (z : (Space n → ℂ) × (Space n → ℂ)) :=
  AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
    eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1

private lemma pass_nonneg {L : ℝ}
    (h : SequenceAt (PositiveUnit e.toGlobal) (deficit e.toGlobal) (distanceSq e.toGlobal) L) :
    SequenceAt (fun z => realSphere e z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x)
      (fun z => bianchiEgnellDeficit e z.1 z.2) (fun z => bareMazurDistSq e z.1 z.2) L ∧
    SequenceAt (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
      (fun z => signedRealMazurDistSq e z.1 z.2) L := by
  obtain ⟨z,hz,hd,hq⟩ := h
  have hu : ∀ j, realSphere e (z j) := fun j => (unitPair_iff_eLpNorm_eq_one e _ _).mp (hz j).1.1
  have hf := fun j => (hz j).1.2.mono fun _ h => h.1
  have hg := fun j => (hz j).1.2.mono fun _ h => h.2
  simp only [BareBridge.bareMazurDistSq_eq_smooth,BareBridge.bianchiEgnellDeficit_eq_smooth]
  refine ⟨⟨z,fun j => ⟨⟨hu j,hf j,hg j⟩,(hz j).2⟩,hd,hq⟩,z,fun j => ⟨hu j,?_⟩,?_,?_⟩
  · exact (hz j).2.trans_eq (signed_nonneg (hz j).1).symm
  · exact hd.congr fun j => (signed_nonneg (hz j).1).symm
  · exact hq.congr fun j => by dsimp only; rw [signed_nonneg (hz j).1]

private lemma pass_real {L : ℝ}
    (h : SequenceAt (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
      (fun z => signedRealMazurDistSq e z.1 z.2) L) :
    SequenceAt (complexSphere e) (fun z => complexDeficit e z.1 z.2)
      (fun z => complexMazurDistSq e z.1 z.2) L := by
  obtain ⟨z,hz,hd,hq⟩ := h
  have hu := fun j => (unitPair_iff_eLpNorm_eq_one e _ _).mpr (hz j).1
  refine ⟨fun i => (embed (z i).1,embed (z i).2),fun j => ⟨?_,?_⟩,?_,?_⟩
  · exact ⟨(embed_mem (hu j).1).1.aemeasurable,(embed_mem (hu j).2.1).1.aemeasurable,
      embed_norm.trans (hz j).1.2.2.1,embed_norm.trans (hz j).1.2.2.2⟩
  · exact (hz j).2.trans_eq (complex_eq_signed (hu j)).symm
  · exact hd.congr fun j => (complex_eq_signed (hu j)).symm
  · exact hq.congr fun j => by dsimp only; rw [complex_eq_signed (hu j),embed_deficit (hu j)]

end Coefficients

private def edge {X : Type*} (U : X → Prop) (D d : X → ℝ) :=
  sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}

private def cn {n : ℕ} (e : BareExponents n) :=
  edge (fun z => realSphere e z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x)
    (fun z => bianchiEgnellDeficit e z.1 z.2) (fun z => bareMazurDistSq e z.1 z.2)

private def cr {n : ℕ} (e : BareExponents n) :=
  edge (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
    (fun z => signedRealMazurDistSq e z.1 z.2)

private def cc {n : ℕ} (e : BareExponents n) :=
  edge (complexSphere e) (fun z => complexDeficit e z.1 z.2)
    (fun z => complexMazurDistSq e z.1 z.2)

/-! ## Real and imaginary coordinates of a general perturbation

To apply the two-slot interaction limit, split a real increment into
its two nonnegative parts. Each part, added to the constant one, has
a controlled Mazur displacement. The difference of the two Mazur
displacements recovers the linearized coordinate weakly. -/

section Split
open HlsLean.TwoSlot

private def coord (i : Bool) (z : ℂ) : ℝ := if i then z.im else z.re

private def slope (i : Bool) (p : ℝ) : ℝ := if i then 1 else 2/p

private lemma coord_sub (i : Bool) (z w : ℂ) : coord i (z-w) = coord i z - coord i w := by
  cases i <;> simp [coord]

private lemma coord_bound (i : Bool) (z : ℂ) : |coord i z| ≤ ‖z‖ := by
  cases i
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private lemma inverse_error {p : ℝ} (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ∀ i : Bool,
      |coord i (z-1) - slope i p * coord i (mazur p z - 1)| ≤ C * ‖mazur p z - 1‖^2 := by
  obtain ⟨C,hC,h⟩ := invMazurRem_global_bounds hp
  refine ⟨C,hC,fun z i => ?_⟩
  have ht := (coord_bound i _).trans (h (mazur p z - 1)).1
  rw [invMazurRem, add_sub_cancel,mazur, show 2/p = (p/2)⁻¹ by rw [inv_div],
    radial_inverse (half_pos (zero_lt_one.trans hp)), coord_sub] at ht
  change |coord i (z-1) - coord i (linInvMazur p (mazur p z - 1))| ≤ _ at ht
  have hs (w : ℂ) : coord i (linInvMazur p w) = slope i p * coord i w := by
    cases i <;> simp [slope,coord,linInvMazur]
  rwa [hs] at ht

private lemma up_power {a : ℝ} (ha : 0 < a) (L : ℝ) (hL : 0 < L) :
    ∃ K > (0:ℝ), ∀ t r : ℝ, 0 ≤ t → 0 ≤ r → r ≤ 1 → t ≤ L*r →
      (1+t)^a - 1 ≤ K*r := by
  rcases le_or_gt a 1 with h|h
  · refine ⟨L,hL,fun t r ht _ _ htr => ?_⟩
    have h₁ := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht : 1 ≤ 1+t) h
    rw [Real.rpow_one] at h₁
    linarith
  refine ⟨(1+a)*L*(1+L)^(a-1),by positivity,?_⟩
  intro t r ht hr hr1 htr
  have h₁ : 0 ≤ 1+t := by positivity
  have hx := radial_lipschitz h (1+t) (1:ℝ)
  have h₂ := (norm_sub_norm_le (radial a (1+t)) (radial a (1:ℝ))).trans hx
  rw [norm_radial ha,norm_radial ha,Real.norm_of_nonneg h₁,norm_one,Real.one_rpow,
    add_sub_cancel_left,Real.norm_of_nonneg ht,max_eq_left (by linarith)] at h₂
  refine h₂.trans ?_
  rw [show (1+a)*L*(1+L)^(a-1)*r = (1+a)*(L*r)*(1+L)^(a-1) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left htr (by positivity))
    (Real.rpow_le_rpow h₁ (by nlinarith) (sub_nonneg.mpr h.le))
    (Real.rpow_nonneg h₁ _) (by positivity)

private def plusMaz (p t : ℝ) := (1 + max 0 t)^(p/2) - 1

private lemma plus_control {p : ℝ} (hp : 1 < p) :
    ∃ K > (0:ℝ), ∀ (z : ℂ) (t : ℝ), |t| ≤ ‖z-1‖ →
      |plusMaz p t| ≤ K * ‖mazur p z - 1‖ := by
  have hp' := zero_lt_one.trans hp
  have ha := half_pos hp'
  obtain ⟨C,hC,hrem⟩ := invMazurRem_global_bounds hp
  let L := C + (2/p+1)
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨K,hK,hsmall⟩ := up_power ha L hL
  let B : ℝ := (3:ℝ)^(p/2)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨max K (2*B),by positivity,?_⟩
  intro z t ht
  let w := mazur p z - 1
  have ht' : max 0 t ≤ ‖z-1‖ := max_le (norm_nonneg _) ((le_abs_self _).trans ht)
  have ht0 : 0 ≤ max 0 t := le_max_left _ _
  have hn : 0 ≤ plusMaz p t := sub_nonneg.mpr
    (Real.one_le_rpow (le_add_of_nonneg_right ht0) ha.le)
  rw [abs_of_nonneg hn]
  rcases le_total ‖w‖ 1 with h|h
  · have hlin : ‖linInvMazur p w‖ ≤ (2/p+1)*‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos two_pos hp'),add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
        (Complex.abs_im_le_norm _)
    have hv : invMazurRem p w + linInvMazur p w = z - 1 := by
      rw [invMazurRem,sub_add_cancel,show 1+w = mazur p z by dsimp only [w]; ring,
        mazur,show 2/p = (p/2)⁻¹ by rw [inv_div], radial_inverse ha]
    have hh : ‖z-1‖ ≤ L * ‖w‖ := by
      rw [← hv]
      refine (norm_add_le _ _).trans ((add_le_add (hrem w).1 hlin).trans ?_)
      dsimp only [L]
      rw [add_mul C]
      exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) hC.le) le_rfl
    exact (hsmall _ _ ht0 (norm_nonneg w) h (ht'.trans hh)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hh : 1 + max 0 t ≤ 3 * max 1 ‖z‖ := by
      have he := ht'.trans (norm_sub_le z 1)
      rw [norm_one] at he
      linarith only [he,le_max_left (1:ℝ) ‖z‖,le_max_right (1:ℝ) ‖z‖]
    have hz : (max 1 ‖z‖) ^ (p/2) ≤ 2 * ‖w‖ := by
      rcases le_total 1 ‖z‖ with h'|h'
      · rw [max_eq_right h',← norm_radial ha]
        have hx := norm_sub_norm_le (mazur p z) 1
        rw [norm_one] at hx
        change ‖mazur p z‖ ≤ 2*‖w‖
        change ‖mazur p z‖ - 1 ≤ ‖w‖ at hx
        linarith
      · rw [max_eq_left h',Real.one_rpow]; linarith
    have hh' := Real.rpow_le_rpow (by positivity : 0 ≤ 1+max 0 t) hh ha.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at hh'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    change (1+max 0 t)^(p/2)-1 ≤ 2*B*‖w‖
    exact (sub_le_self _ zero_le_one).trans (hh'.trans
      ((mul_le_mul_of_nonneg_left hz hB.le).trans_eq (by ring)))

private lemma split_estimate {p : ℝ} (hp : 1 < p) :
    ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∀ z : ℂ, ∀ i : Bool,
      let t := coord i (z-1)
      let w := mazur p z - 1
      |plusMaz p t| ≤ K * ‖w‖ ∧ |plusMaz p (-t)| ≤ K * ‖w‖ ∧
        |2/p * (plusMaz p t - plusMaz p (-t)) - slope i p * coord i w| ≤ C * ‖w‖^2 := by
  obtain ⟨K,hK,h⟩ := plus_control hp
  obtain ⟨C,hC,h'⟩ := inverse_error hp
  refine ⟨K,hK,C + 2*C*K^2,by positivity,?_⟩
  intro z i t w
  have ht : |t| ≤ ‖z-1‖ := coord_bound i _
  have h₁ := h z t ht
  have h₂ := h z (-t) (by rwa [abs_neg])
  refine ⟨h₁,h₂,?_⟩
  have aux (a : ℝ) (ha : |plusMaz p a| ≤ K * ‖w‖) :
      |max 0 a - 2/p * plusMaz p a| ≤ C*K^2*‖w‖^2 := by
    let u := 1 + max 0 a
    have hu : 0 < u := by dsimp only [u]; positivity
    have he : mazur p (u:ℂ) - 1 = (plusMaz p a : ℂ) := by
      rw [mazur_real,mazur_nonnegative hu.le (zero_lt_one.trans hp)]
      simp [plusMaz,u]
    have hx := h' u false
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hx
    simp only [coord,slope,Bool.false_eq_true,ite_false,Complex.sub_re,Complex.ofReal_re,
      Complex.one_re] at hx
    rw [show u - 1 = max 0 a by dsimp only [u]; ring] at hx
    exact hx.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hC.le).trans_eq (by ring))
  have h₃ : |t - slope i p * coord i w| ≤ C*‖w‖^2 := h' z i
  have hm : max 0 t - max 0 (-t) = t := by
    rcases le_total 0 t with h|h
    · rw [max_eq_right h,max_eq_left (by linarith),sub_zero]
    · rw [max_eq_left h,max_eq_right (by linarith),zero_sub,neg_neg]
  obtain ⟨ha,hb⟩ := abs_le.mp (aux _ h₁)
  obtain ⟨hc,hd⟩ := abs_le.mp (aux _ h₂)
  obtain ⟨he,hf⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith only [hm,hb,hc,he],by linarith only [hm,ha,hd,hf]⟩

end Split

section Interaction
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

private lemma cross_error (D : DisplacementLaw e (Space n))
    {h k : ℕ → Space n → ℝ} {ε : ℕ → ℝ}
    (hh : ∀ j, Measurable (h j)) (hk : ∀ j, Measurable (k j))
    (hn : ∀ j x, 0 ≤ 1 + h j x) (hm : ∀ j y, 0 ≤ 1 + k j y)
    (hf : ∀ j, MemLp (fun x => D.F.1 x * h j (D.ρ x)) (ENNReal.ofReal e.p) volume)
    (hg : ∀ j, MemLp (fun y => D.F.2 y * k j (D.ρ y)) (ENNReal.ofReal e.r) volume)
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    {u : ℕ → Lp ℝ 2 D.μ} {v : ℕ → Lp ℝ 2 D.ν}
    (hu : ∀ j, ⇑(u j) =ᵐ[D.μ] fun x => (1 + h j x)^(e.p/2)-1)
    (hv : ∀ j, ⇑(v j) =ᵐ[D.ν] fun y => (1 + k j y)^(e.r/2)-1)
    {M : ℝ} (hM : 0 < M)
    (hb : ∀ j, ‖u j‖^2 + ‖v j‖^2 ≤ (M * ε j)^2) :
    Tendsto (fun j =>
      ((sharpConst e)⁻¹ * e.pairing (fun x => D.F.1 x * h j (D.ρ x),
        fun y => D.F.2 y * k j (D.ρ y))) / ε j^2 -
      (4/(e.p*e.r))*⟪(ε j)⁻¹ • u j,D.C ((ε j)⁻¹ • v j)⟫) atTop (𝓝 0) := by
  let η := fun j => M * ε j
  have hp := fun j => mul_pos hM (he j)
  have ht : Tendsto η atTop (𝓝 0) := by simpa using hε.const_mul M
  have h₁ (j : ℕ) : ‖(η j)⁻¹ • u j‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le),inv_mul_le_one₀ (hp j)]
    exact le_of_sq_le_sq (by nlinarith only [hb j,sq_nonneg ‖v j‖]) (hp j).le
  have h₂ (j : ℕ) : ‖(η j)⁻¹ • v j‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp j).le),inv_mul_le_one₀ (hp j)]
    exact le_of_sq_le_sq (by nlinarith only [hb j,sq_nonneg ‖u j‖]) (hp j).le
  apply Filter.tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,W,hφ,_,hw⟩ := hilbert_weak_subseq zero_le_one (fun i => h₁ (ψ i))
  obtain ⟨τ,Z,hτ,_,hz⟩ := hilbert_weak_subseq zero_le_one (fun i => h₂ (ψ (φ i)))
  let l := ψ ∘ φ ∘ τ
  have hl := hψ.comp (hφ.comp hτ).tendsto_atTop
  have hW := fun w => (hw w).comp hτ.tendsto_atTop
  have hcross := D.cross (h := h ∘ l) (k := k ∘ l) (ε := η ∘ l)
    (fun j => hh _) (fun j => hk _) (fun j => hn _) (fun j => hm _) (fun j => hf _)
    (fun j => hg _) (fun j => hp _) (ht.comp hl) (fun j => hu (l j)) (fun j => hv (l j))
    (fun j => hb _) hW hz
  have hmain := (compact_op_inner_tendsto D.C D.compactC zero_le_one
    (fun j => h₁ (l j)) (fun j => h₂ (l j)) hW hz).const_mul (4/(e.p*e.r))
  have hlim := (hcross.sub hmain).const_mul (M^2)
  rw [sub_self,mul_zero] at hlim
  refine ⟨φ ∘ τ,hlim.congr fun i => ?_⟩
  dsimp only [l, Function.comp_apply,η]
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,mul_inv,mul_pow]
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  field_simp

private lemma pairing_sub (e : Exponents n) {f f' g g' : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume) (hf' : MemLp f' (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) (hg' : MemLp g' (ENNReal.ofReal e.r) volume) :
    e.pairing (fun x => f x - f' x, fun y => g y - g' y) =
      e.pairing (f,g) - e.pairing (f',g) - e.pairing (f,g') + e.pairing (f',g') := by
  have hl (u v : Space n → ℝ) : e.pairing (fun x => -u x,v) = -e.pairing (u,v) := by
    simp [Exponents.pairing, integral_neg]
  have hr (u v : Space n → ℝ) : e.pairing (u,fun y => -v y) = -e.pairing (u,v) := by
    simp [Exponents.pairing,Exponents.potential,integral_neg]
  have h := pairing_bilin_of_memLp e (f := (f,g)) hf hg (fun x => -f' x)
    (fun y => -g' y) hf'.neg hg'.neg
  rw [hl,hr,hl,hr,neg_neg] at h
  simp only [sub_eq_add_neg]
  exact h

private structure PositivePiece (μ : Measure (Space n)) (p : ℝ) (F : Space n → ℝ) (ε : ℕ → ℝ) where
  h : ℕ → Space n → ℝ
  u : ℕ → Lp ℝ 2 μ
  meas : ∀ j, Measurable (h j)
  nn : ∀ j x, 0 ≤ 1 + h j x
  mem : ∀ j, MemLp (fun x => F x * h j x) (ENNReal.ofReal p) volume
  rep : ∀ j, ⇑(u j) =ᵐ[μ] fun x => (1 + h j x)^(p/2) - 1
  bd : ∃ K > (0:ℝ), ∀ j, ‖u j‖ ≤ K * ε j

private lemma piece_error (R : Regular D) {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (A : PositivePiece D.μ e.p D.F.1 ε) (B : PositivePiece D.ν e.r D.F.2 ε) :
    Tendsto (fun j => (sharpConst e)⁻¹ *
        e.pairing (fun x => D.F.1 x * A.h j x, fun y => D.F.2 y * B.h j y) / ε j^2 -
      (4/(e.p*e.r)) * ⟪(ε j)⁻¹ • A.u j,D.C ((ε j)⁻¹ • B.u j)⟫) atTop (𝓝 0) := by
  obtain ⟨K,hK,hA⟩ := A.bd
  obtain ⟨L,hL,hB⟩ := B.bd
  have hb : ∀ j, ‖A.u j‖^2 + ‖B.u j‖^2 ≤ ((K+L) * ε j)^2 := by
    intro j
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA j) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hB j) 2)).trans ?_
    nlinarith only [mul_nonneg (mul_pos hK hL).le (sq_nonneg (ε j))]
  have h := cross_error D A.meas B.meas A.nn B.nn
    (by rw [R.base]; exact A.mem) (by rw [R.base]; exact B.mem)
    he hε A.rep B.rep (add_pos hK hL) hb
  rwa [R.base] at h

end Interaction

/-! ## Transfer of the interaction limit to arbitrary complex data -/

section Traces
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge

variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

variable {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

private def displacementC (p : ℝ) (z : ℂ) := mazur p z - 1

private structure SlotData (μ : Measure (Space n)) (p : ℝ) (F : Space n → ℝ) (ε : ℕ → ℝ) where
  z : ℕ → Space n → ℂ
  a : Bool → ℕ → Lp ℝ 2 μ
  meas : ∀ j, Measurable (z j)
  mem : ∀ j, MemLp (fun x => (F x:ℂ) * (z j x - 1)) (ENNReal.ofReal p) volume
  disp : ∀ j, MemLp (fun x => displacementC p (z j x)) 2 μ
  rep : ∀ i j, ∀ᵐ x ∂μ, a i j x = coord i (displacementC p (z j x))
  bd : ∀ j, (∫ x, ‖displacementC p (z j x)‖^2 ∂μ) ≤ ε j^2
  unit : ∀ j, (∫ x, ‖z j x‖ ^ p ∂μ) = 1

private def Weak (ε : ℕ → ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (U : H) :=
  ∀ x : H, Tendsto (fun j => ⟪(ε j)⁻¹ • u j,x⟫) atTop (𝓝 ⟪U,x⟫)

private lemma coord_meas (i : Bool) : Measurable (coord i) := by
  cases i
  · exact Complex.continuous_re.measurable
  · exact Complex.continuous_im.measurable

private lemma trace_bd (T : SlotData μ p F ε) (he : ∀ j, 0 < ε j)
    {u : ℕ → Lp ℝ 2 μ} {K : ℝ} (hK : 0 < K)
    (hr : ∀ j, ∀ᵐ x ∂μ, |u j x| ≤ K * ‖displacementC p (T.z j x)‖) :
    ∀ j, ‖u j‖ ≤ K * ε j := by
  intro j
  apply le_of_sq_le_sq _ (mul_pos hK (he j)).le
  rw [mul_pow,ltwo_norm_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.bd j) (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (u j)).integrable_sq
    ((T.disp j).norm.integrable_sq.const_mul _) ?_
  filter_upwards [hr j] with x hx
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

private lemma trace_coord_bd (T : SlotData μ p F ε) (he : ∀ j, 0 < ε j) (i : Bool) :
    ∀ j, ‖(ε j)⁻¹ • T.a i j‖ ≤ 1 := by
  have hh := trace_bd T he (u := T.a i) zero_lt_one (by
    intro j
    filter_upwards [T.rep i j] with x hx
    rw [hx,one_mul]; exact coord_bound i _)
  intro j
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (he j).le), inv_mul_le_one₀ (he j)]
  simpa using hh j

private lemma make_piece (T : SlotData μ p F ε) (he : ∀ j, 0 < ε j) (hf : Measurable F)
    {v : ℕ → Space n → ℝ} (hv : ∀ j, Measurable (v j))
    (hb : ∀ j x, |v j x| ≤ ‖T.z j x - 1‖)
    {K : ℝ} (hK : 0 < K)
    (h : ∀ j x, |plusMaz p (v j x)| ≤ K * ‖displacementC p (T.z j x)‖) :
    ∃ A : PositivePiece μ p F ε, A.h = fun j x => max 0 (v j x) := by
  let l := fun j x => plusMaz p (v j x)
  have hm (j : ℕ) : MemLp (l j) 2 μ := by
    refine (T.disp j).of_le_mul (c := K)
      (((measurable_const.add (measurable_const.max (hv j))).pow_const _).sub
        measurable_const).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h j x
  let u := fun j => (hm j).toLp (l j)
  have hr := fun j => (hm j).coeFn_toLp
  refine ⟨⟨fun j x => max 0 (v j x),u,fun j => measurable_const.max (hv j),
    fun _ _ => by positivity,?_,hr,K,hK,trace_bd T he hK ?_⟩,rfl⟩
  · intro j
    refine (T.mem j).of_le (hf.mul (measurable_const.max (hv j))).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_max_left (0:ℝ) _)]
    exact mul_le_mul_of_nonneg_left
      (max_le (norm_nonneg _) ((le_abs_self _).trans (hb j x))) (norm_nonneg _)
  · intro j
    filter_upwards [hr j] with x hx
    change |(hm j).toLp (l j) x| ≤ _
    rw [hx]; exact h j x

private def linPiece (p : ℝ) (ε : ℕ → ℝ) (A B : PositivePiece μ p F ε) :=
  fun j => (ε j)⁻¹ • ((2/p) • (A.u j - B.u j))

private lemma linPiece_bd (he : ∀ j, 0 < ε j) (A B : PositivePiece μ p F ε) :
    ∃ M ≥ (0:ℝ), ∀ j, ‖linPiece p ε A B j‖ ≤ M := by
  obtain ⟨K,hK,hA⟩ := A.bd
  obtain ⟨L,hL,hB⟩ := B.bd
  refine ⟨‖2/p‖*(K+L),by positivity,fun j => ?_⟩
  rw [linPiece,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (he j).le),
    inv_mul_le_iff₀ (he j)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hA j) (hB j))) (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
private lemma split_weak [IsProbabilityMeasure μ] (T : SlotData μ p F ε) (hp : 1 < p)
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0)) (hf : Measurable F)
    (i : Bool) {W : Lp ℝ 2 μ} (hw : Weak ε (T.a i) W) :
    ∃ A B : PositivePiece μ p F ε,
      (∀ j x, coord i (T.z j x-1) = A.h j x - B.h j x) ∧
      ∀ v, Tendsto (fun j => ⟪linPiece p ε A B j,v⟫) atTop (𝓝 ⟪slope i p • W,v⟫) := by
  obtain ⟨K,hK,C,hC,h⟩ := split_estimate hp
  let l := fun j x => coord i (T.z j x-1)
  have hl : ∀ j, Measurable (l j) := fun j => (coord_meas i).comp ((T.meas j).sub measurable_const)
  obtain ⟨A,hA⟩ := make_piece T he hf hl (fun j x => coord_bound i _) hK (fun j x => (h _ i).1)
  obtain ⟨B,hB⟩ := make_piece T he hf (v := fun j x => -l j x)
    (fun j => (hl j).neg) (fun j x => by rw [abs_neg]; exact coord_bound i _) hK
    (fun j x => (h _ i).2.1)
  refine ⟨A,B,?_,?_⟩
  · intro j x
    rw [hA,hB]
    change l j x = max 0 (l j x) - max 0 (-l j x)
    rcases le_total 0 (l j x) with h'|h'
    · rw [max_eq_right h',max_eq_left (by linarith),sub_zero]
    · rw [max_eq_left h',max_eq_right (by linarith),zero_sub,neg_neg]
  let r := fun j => linPiece p ε A B j - slope i p • ((ε j)⁻¹ • T.a i j)
  obtain ⟨L,hL,hb⟩ := linPiece_bd he A B
  have hr (j : ℕ) : ‖r j‖ ≤ L + ‖slope i p‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (hb _) ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (trace_coord_bd T he i j)
  have hr' : Tendsto (fun j => ∫ x, |r j x| ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => C * ε j) atTop (𝓝 0) := by simpa using hε.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_)
    have hu := (T.disp j).norm.integrable_sq
    calc
      _ ≤ ∫ x, (ε j)⁻¹ * (C * ‖displacementC p (T.z j x)‖^2) ∂μ := by
        refine integral_mono_ae ((Lp.memLp (r j)).integrable one_le_two).abs
          ((hu.const_mul _).const_mul _) ?_
        filter_upwards [Lp.coeFn_sub (linPiece p ε A B j) (slope i p • ((ε j)⁻¹ • T.a i j)),
          Lp.coeFn_smul (ε j)⁻¹ ((2/p) • (A.u j - B.u j)),
          Lp.coeFn_smul (2/p) (A.u j - B.u j),Lp.coeFn_sub (A.u j) (B.u j),
          Lp.coeFn_smul (slope i p) ((ε j)⁻¹ • T.a i j),Lp.coeFn_smul (ε j)⁻¹ (T.a i j),
          A.rep j,B.rep j,T.rep i j] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
        dsimp only [r]
        rw [h₁,Pi.sub_apply,linPiece,h₂,Pi.smul_apply,h₃,Pi.smul_apply,h₄,Pi.sub_apply,
          h₅,Pi.smul_apply,h₆,Pi.smul_apply,h₇,h₈,h₉,hA,hB]
        simp only [smul_eq_mul]
        rw [mul_left_comm (slope i p),← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (he j))]
        exact mul_le_mul_of_nonneg_left (h _ i).2.2 (inv_nonneg.mpr (he j).le)
      _ ≤ C * ε j := by
        rw [integral_const_mul, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T.bd j) hC.le)
          (inv_nonneg.mpr (he j).le)).trans_eq (by field_simp [(he j).ne'])
  have hh := weak_null_of_L1_tendsto_zero (add_nonneg hL (norm_nonneg _)) hr hr'
  intro v
  have ht := (hh v).add ((hw v).const_mul (slope i p))
  rw [zero_add,← real_inner_smul_left] at ht
  refine ht.congr fun j => ?_
  dsimp only [r]
  rw [inner_sub_left,real_inner_smul_left,sub_add_cancel]

private def projected (F : Space n → ℝ) (z : Space n → ℂ) (i : Bool) :=
  fun x => F x * coord i (z x-1)

private lemma coord_cross (R : Regular D) (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (T : SlotData D.μ e.p D.F.1 ε) (U : SlotData D.ν e.r D.F.2 ε)
    (i k : Bool) {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    (hw : Weak ε (T.a i) W) (hz : Weak ε (U.a k) Z) :
    Tendsto (fun j => (sharpConst e)⁻¹ *
      e.pairing (projected D.F.1 (T.z j) i, projected D.F.2 (U.z j) k) / ε j^2) atTop
      (𝓝 (slope i e.p * slope k e.r * ⟪W,D.C Z⟫)) := by
  have := D.probμ
  have := D.probν
  obtain ⟨A,B,h₁,h₂⟩ := split_weak T (p_gt_one e) he hε D.measF i hw
  obtain ⟨G,H,h₃,h₄⟩ := split_weak U (r_gt_one e) he hε D.measG k hz
  obtain ⟨K,hK,hA⟩ := linPiece_bd he A B
  obtain ⟨L,hL,hG⟩ := linPiece_bd he G H
  have hm := compact_op_inner_tendsto D.C D.compactC (le_max_of_le_left hK : 0 ≤ max K L)
    (fun j => (hA j).trans (le_max_left _ _)) (fun j => (hG j).trans (le_max_right _ _)) h₂ h₄
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc] at hm
  have herr := ((((piece_error R he hε A G).sub (piece_error R he hε B G)).sub
    (piece_error R he hε A H)).add (piece_error R he hε B H)).add hm
  rw [sub_zero,sub_zero,add_zero,zero_add] at herr
  refine herr.congr fun j => ?_
  have hl : projected D.F.1 (T.z j) i = fun x => D.F.1 x*A.h j x - D.F.1 x*B.h j x := by
    funext x; rw [projected,h₁,mul_sub]
  have hr : projected D.F.2 (U.z j) k = fun x => D.F.2 x*G.h j x - D.F.2 x*H.h j x := by
    funext x; rw [projected,h₃,mul_sub]
  rw [hl,hr,pairing_sub e (A.mem j) (B.mem j) (G.mem j) (H.mem j)]
  simp only [linPiece,map_smul,map_sub,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right]
  ring

end Traces

/-! ## Weak limits in a complex slot -/

section ComplexSlot
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

private def massC (T : SlotData μ p F ε) (j : ℕ) :=
  ∫ x, ‖displacementC p (T.z j x)‖^2 ∂μ

private def costC (T : SlotData μ p F ε) (j : ℕ) :=
  ∫ x, mazurCostC p (T.z j x) ∂μ

private def subslot (T : SlotData μ p F ε) (φ : ℕ → ℕ) : SlotData μ p F (ε ∘ φ) where
  z j := T.z (φ j)
  a i j := T.a i (φ j)
  meas j := T.meas (φ j)
  mem j := T.mem (φ j)
  disp j := T.disp (φ j)
  rep i j := T.rep i (φ j)
  bd j := T.bd (φ j)
  unit j := T.unit (φ j)

private lemma mass_coordinates (T : SlotData μ p F ε) (j : ℕ) :
    massC T j = ‖T.a false j‖^2 + ‖T.a true j‖^2 := by
  rw [massC,ltwo_norm_sq,ltwo_norm_sq,← integral_add (Lp.memLp _).integrable_sq
    (Lp.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [T.rep false j,T.rep true j] with x hx hy
  rw [hx,hy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [coord,sq]

private lemma extract_slot (T : SlotData μ p F ε) (he : ∀ j, 0 < ε j) :
    ∃ (φ : ℕ → ℕ) (X Y : Lp ℝ 2 μ) (α : ℝ), StrictMono φ ∧
      Weak (ε ∘ φ) ((subslot T φ).a false) X ∧ Weak (ε ∘ φ) ((subslot T φ).a true) Y ∧
      Tendsto (fun j => massC T (φ j) / ε (φ j)^2) atTop (𝓝 α) := by
  obtain ⟨ψ,X,hψ,_,hx⟩ := hilbert_weak_subseq zero_le_one (trace_coord_bd T he false)
  obtain ⟨τ,Y,hτ,_,hy⟩ := hilbert_weak_subseq zero_le_one (fun i => trace_coord_bd T he true (ψ i))
  have hi : ∀ i, massC T (ψ (τ i)) / ε (ψ (τ i))^2 ∈ Icc (0:ℝ) 1 := fun i =>
    ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _),
    (div_le_one (sq_pos_of_pos (he _))).mpr (T.bd _)⟩
  obtain ⟨α,_,σ,hσ,hm⟩ := isCompact_Icc.tendsto_subseq hi
  exact ⟨ψ ∘ τ ∘ σ,X,Y,α,hψ.comp (hτ.comp hσ),fun u =>
    (hx u).comp (hτ.comp hσ).tendsto_atTop,fun v => (hy v).comp hσ.tendsto_atTop,hm⟩

private lemma weak_comp {u : ℕ → Lp ℝ 2 μ} {X : Lp ℝ 2 μ} (h : Weak ε u X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Weak (ε ∘ φ) (u ∘ φ) X :=
  fun v => (h v).comp hφ.tendsto_atTop

private lemma weak_lost (T : SlotData μ p F ε) (he : ∀ j, 0 < ε j)
    {X Y : Lp ℝ 2 μ} {α : ℝ}
    (hx : Weak ε (T.a false) X) (hy : Weak ε (T.a true) Y)
    (hm : Tendsto (fun j => massC T j / ε j^2) atTop (𝓝 α)) :
    ‖X‖^2 + ‖Y‖^2 ≤ α := by
  have hl := le_of_tendsto_of_tendsto (((hx X).add (hy Y)).const_mul 2)
    (hm.add_const (‖X‖^2 + ‖Y‖^2)) (Eventually.of_forall fun j => by
      have h₁ := sq_nonneg ‖(ε j)⁻¹ • T.a false j - X‖
      have h₂ := sq_nonneg ‖(ε j)⁻¹ • T.a true j - Y‖
      rw [norm_sub_sq_real] at h₁ h₂
      dsimp only
      rw [mass_coordinates,add_div,div_eq_inv_mul,div_eq_inv_mul]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (he j).le),mul_pow,inv_pow] at h₁ h₂
      linarith only [h₁,h₂])
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hl
  linarith only [hl]

private lemma real_slot_zero (T : SlotData μ p F ε)
    (h : ∀ j x, (T.z j x).im = 0) {Y : Lp ℝ 2 μ} (hy : Weak ε (T.a true) Y) : Y = 0 := by
  have hz (j : ℕ) : T.a true j = 0 := by
    apply Lp.ext
    filter_upwards [T.rep true j,Lp.coeFn_zero ℝ 2 μ] with x hx hx'
    rw [hx,hx']
    simp [coord,displacementC,mazur,radial,Complex.real_smul,h j x]
  have heq : ⟪Y,Y⟫ = 0 := tendsto_nhds_unique (hy Y)
    (tendsto_const_nhds.congr fun j => by rw [hz,smul_zero,inner_zero_left])
  exact inner_self_eq_zero.mp heq

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma slot_norm_int (T : SlotData μ p F ε) (j : ℕ) :
    Integrable (fun x => ‖T.z j x‖ ^ p) μ := by
  by_contra h
  exact one_ne_zero ((T.unit j).symm.trans (integral_undef h))

omit [IsProbabilityMeasure μ] in
private lemma slot_mem (T : SlotData μ p F ε) (hp : 1 < p) (j : ℕ) :
    MemLp (T.z j) (ENNReal.ofReal p) μ := by
  have hp' := zero_lt_one.trans hp
  rw [← integrable_norm_rpow_iff (T.meas j).aestronglyMeasurable (by positivity) (by simp),
    ENNReal.toReal_ofReal hp'.le]
  exact slot_norm_int T j

private lemma coord_int (T : SlotData μ p F ε) (hp : 1 < p) (i : Bool) (j : ℕ) :
    Integrable (fun x => coord i (T.z j x-1)) μ := by
  have hm := (slot_mem T hp j).integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le)
  exact (hm.sub (integrable_const 1)).norm.mono'
    ((coord_meas i).comp ((T.meas j).sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact coord_bound i _)

private lemma costC_identity (T : SlotData μ p F ε) (hp : 1 < p) (j : ℕ) :
    Integrable (fun x => mazurCostC p (T.z j x)) μ ∧
    costC T j = -(∫ x, coord false (T.z j x - 1) ∂μ) ∧
    0 ≤ costC T j ∧ costC T j ≤ 2 * ε j^2 := by
  have hi := coord_int T hp false j
  have h₀ := slot_norm_int T j
  have h₁ : Integrable (fun x => (‖T.z j x‖ ^ p - 1)/p) μ := (h₀.sub (integrable_const 1)).div_const p
  change Integrable (fun x => (T.z j x).re - 1) μ at hi
  have hc : Integrable (fun x => mazurCostC p (T.z j x)) μ := h₁.sub hi
  refine ⟨hc,?_,integral_nonneg (fun x => ?_),?_⟩
  · unfold costC mazurCostC
    rw [integral_sub h₁ hi,integral_div,integral_sub h₀ (integrable_const 1),T.unit,
      integral_const,probReal_univ,one_smul,sub_self,zero_div,zero_sub]
    rfl
  · exact (mul_nonneg (kappaSigned_pos hp).le (sq_nonneg _)).trans (kappaSigned_mul_le_mazurCostC hp _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.bd j) (by norm_num : (0:ℝ) ≤ 2))
    rw [← integral_const_mul]
    exact integral_mono hc ((T.disp j).norm.integrable_sq.const_mul _)
      (fun x => mazurCostC_le_two_mul hp _)

private lemma coordinate_mean (T : SlotData μ p F ε) (hp : 1 < p) (i : Bool)
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    {X : Lp ℝ 2 μ} (hx : Weak ε (T.a i) X) :
    Tendsto (fun j => (∫ x, coord i (T.z j x - 1) ∂μ) / ε j) atTop
      (𝓝 (slope i p * (∫ x, X x ∂μ))) := by
  obtain ⟨C,hC,h⟩ := inverse_error hp
  have h₁ := (hx (Lp.const 2 μ (1:ℝ))).const_mul (slope i p)
  rw [inner_const_one] at h₁
  have ht : Tendsto (fun j => C * ε j) atTop (𝓝 0) := by simpa using hε.const_mul C
  have h₂ : Tendsto (fun j => (∫ x, coord i (T.z j x-1) ∂μ) / ε j -
      slope i p * ⟪(ε j)⁻¹ • T.a i j,Lp.const 2 μ (1:ℝ)⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) fun j => ?_
    have hi := ((Lp.memLp (T.a i j)).integrable one_le_two).const_mul (slope i p)
    rw [real_inner_smul_left,inner_const_one,inv_mul_eq_div,← mul_div_assoc,← sub_div,
      norm_div,Real.norm_of_nonneg (he j).le,div_le_iff₀ (he j),← integral_const_mul,
      ← integral_sub (coord_int T hp i j) hi, mul_assoc,← sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.bd j) hC.le)
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((T.disp j).norm.integrable_sq.const_mul _)
    filter_upwards [T.rep i j] with x hx'
    rw [hx',Real.norm_eq_abs]
    exact h _ i
  simpa only [sub_add_cancel,zero_add] using h₂.add h₁

private lemma cost_div (T : SlotData μ p F ε) (hp : 1 < p) (he : ∀ j, 0 < ε j)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => costC T j / ε j) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => 2 * ε j) atTop (𝓝 0) := by simpa using hε.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun j =>
    div_nonneg (costC_identity T hp j).2.2.1 (he j).le) fun j => ?_
  rw [div_le_iff₀ (he j),mul_assoc,← sq]
  exact (costC_identity T hp j).2.2.2

private lemma re_center (T : SlotData μ p F ε) (hp : 1 < p) (he : ∀ j, 0 < ε j)
    (hε : Tendsto ε atTop (𝓝 0)) {X : Lp ℝ 2 μ} (hx : Weak ε (T.a false) X) :
    meanZero X := by
  have hh := (coordinate_mean T hp false he hε hx).neg
  have ht := cost_div T hp he hε
  have heq := tendsto_nhds_unique hh (ht.congr fun j => by
    rw [(costC_identity T hp j).2.1,neg_div])
  have hn : 0 < slope false p := div_pos two_pos (zero_lt_one.trans hp)
  exact (mul_eq_zero.mp (neg_eq_zero.mp heq)).resolve_left hn.ne'

omit [IsProbabilityMeasure μ] in
private lemma slot_test (T : SlotData μ p F ε) (i : Bool)
    {X : Lp ℝ 2 μ} (hx : Weak ε (T.a i) X) :
    Tendsto (fun j => ∫ x, coord i (displacementC p (T.z j x)) / ε j * X x ∂μ)
      atTop (𝓝 (∫ x, X x ^ 2 ∂μ)) := by
  have ht := hx X
  rw [real_inner_self_eq_norm_sq,ltwo_norm_sq] at ht
  refine ht.congr fun j => ?_
  rw [real_inner_smul_left,L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ((T.rep i j).mono fun x hx' => ?_)
  dsimp only
  rw [RCLike.inner_apply,conj_trivial,hx',div_eq_inv_mul]; ring

private def relaxedC (p α a b : ℝ) := kappaSigned p * (α - (a^2+b^2)) + dq p*a^2 + 1/2*b^2

private lemma slot_lower (T : SlotData μ p F ε) (hp : 1 < p)
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    {X Y : Lp ℝ 2 μ} {α : ℝ}
    (hx : Weak ε (T.a false) X) (hy : Weak ε (T.a true) Y)
    (hm : Tendsto (fun j => massC T j / ε j^2) atTop (𝓝 α))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, relaxedC p α ‖X‖ ‖Y‖ - δ ≤ costC T j / ε j^2 := by
  have h := slot_relaxed_liminf_of_weak (μ := μ) (h := fun j x => T.z j x-1)
    hp ((kappaSigned_le_kappa hp).trans (kappa_le_dq hp))
    ((kappaSigned_le_kappa hp).trans (kappa_le_half hp))
    (kappaSigned_mul_le_mazurCostC hp) he hε
    (by simp only [add_sub_cancel]; exact T.disp)
    (by simpa only [add_sub_cancel] using fun j => (costC_identity T hp j).1)
    (α := α) (by simp only [add_sub_cancel]; exact hm)
    (Lp.memLp X) (Lp.memLp Y)
    (by simp only [add_sub_cancel]; exact slot_test T false hx)
    (by simp only [add_sub_cancel]; exact slot_test T true hy) hδ
  simp only [add_sub_cancel,← ltwo_norm_sq] at h
  exact h

end ComplexSlot

section Modulus

private lemma remove_modulus {J : ℕ → ℂ} {c L : ℝ} {ε : ℕ → ℝ}
    (hc : 0 < c)
    (hr : Tendsto (fun j => (1 - (J j).re / c) / ε j) atTop (𝓝 0))
    (hi : Tendsto (fun j => ((J j).im / c) / ε j) atTop (𝓝 0))
    (h : Tendsto (fun j => (1 - ‖J j‖ / c) / ε j^2) atTop (𝓝 L)) :
    Tendsto (fun j => (1 - (J j).re / c) / ε j^2) atTop (𝓝 L) := by
  have ht := h.add (((hr.pow 2).add (hi.pow 2)).div_const 2)
  rw [zero_pow two_ne_zero,zero_add,zero_div,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h ht (fun j =>
    div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right (Complex.re_le_norm _) hc.le) _) (sq_nonneg _)) fun j => ?_
  have hsq : (‖J j‖/c)^2 = ((J j).re/c)^2 + ((J j).im/c)^2 := by
    rw [div_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,div_pow,div_pow]
    ring
  have hn := sq_nonneg (1-‖J j‖/c)
  rw [sub_sq,hsq] at hn
  dsimp only
  rw [div_pow,div_pow,← add_div, div_right_comm _ (ε j^2),← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hn]

private lemma sum_relaxed {A B I J : ℕ → ℝ} {L a b i k : ℝ}
    (hA : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, a - δ ≤ A j)
    (hB : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, b - δ ≤ B j)
    (hI : Tendsto I atTop (𝓝 i)) (hJ : Tendsto J atTop (𝓝 k))
    (h : Tendsto (fun j => A j + B j - I j + J j) atTop (𝓝 L)) :
    a + b - i + k ≤ L := by
  by_contra! hh
  let δ := (a + b - i + k - L)/6
  have hd : 0 < δ := div_pos (sub_pos.mpr hh) (by norm_num)
  obtain ⟨j,h₁,h₂,h₃,h₄,h₅⟩ := ((hA δ hd).and ((hB δ hd).and
    ((hI.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))).and
     ((hJ.eventually (lt_mem_nhds (sub_lt_self _ hd))).and
       (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))))))).exists
  dsimp only [δ] at h₁ h₂ h₃ h₄ h₅
  linarith

end Modulus

/-! ## Physical complex deficit in relative coordinates -/

section ComplexIdentity
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

variable {e : BareExponents n} {E : Exponents n} {D : DisplacementLaw E (Space n)}

private abbrev CP (n : ℕ) := (Space n → ℂ) × (Space n → ℂ)
private def component (i : Bool) (f : Space n → ℂ) := fun x => coord i (f x)

private lemma split_j (e : BareExponents n) {f g : Space n → ℂ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume) (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    let J := swFunctionalComplex e f g
    let R := fun i k => e.toGlobal.pairing (component i f,component k g)
    J.re = R false false - R true true ∧ J.im = R false true + R true false := by
  intro J R
  have hi := swProd_complex_integrable_of_memLp e hf hg
  have hr (i : Bool) : MemLp (component i f) (ENNReal.ofReal e.p) volume := by
    cases i
    · exact Complex.reCLM.comp_memLp' hf
    · exact Complex.imCLM.comp_memLp' hf
  have hs (i : Bool) : MemLp (component i g) (ENNReal.ofReal e.q) volume := by
    cases i
    · exact Complex.reCLM.comp_memLp' hg
    · exact Complex.imCLM.comp_memLp' hg
  have h := fun i k => swProd_real_integrable_of_memLp e (hr i) (hs k)
  have he (i k : Bool) : R i k =
      ∫ z : Space n × Space n, component i f z.1 * component k g z.2 *
          swKernel n e.α e.β e.γ z.1 z.2 ∂volume.prod volume := by
    rw [← swFunctional_eq_integral_prod e (h i k),swFunctional_eq_global_pairing]
  dsimp only [J,swFunctionalComplex]
  constructor
  · rw [he,he,← integral_sub (h _ _) (h _ _)]
    refine (Complex.reCLM.integral_comp_comm hi).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
    simp [component,coord]; ring
  · rw [he,he,← integral_add (h _ _) (h _ _)]
    refine (Complex.imCLM.integral_comp_comm hi).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
    simp [component,coord]; ring

private lemma pair_plus (E : Exponents n) {f g x y : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal E.p) volume) (hg : MemLp g (ENNReal.ofReal E.r) volume)
    (hx : MemLp x (ENNReal.ofReal E.p) volume) (hy : MemLp y (ENNReal.ofReal E.r) volume) :
    E.pairing (fun a => f a+x a,y) = E.pairing (f,y) + E.pairing (x,y) ∧
    E.pairing (x,fun a => g a+y a) = E.pairing (x,g) + E.pairing (x,y) := by
  constructor
  · unfold Exponents.pairing
    simp only [add_mul]
    exact integral_add (E.pairing_integrable hf hy) (E.pairing_integrable hx hy)
  · have hh := pairing_bilin_of_memLp E (f := (x,g)) hx hg (fun _ => 0) y MemLp.zero hy
    have hz (v : Space n → ℝ) : E.pairing (fun _ => 0,v) = 0 := by simp [Exponents.pairing]
    simpa only [hz,add_zero] using hh

private lemma projected_mem (T : SlotData μ p F ε) (j : ℕ) (i : Bool) :
    MemLp (projected F (T.z j) i) (ENNReal.ofReal p) volume := by
  cases i
  · apply (Complex.reCLM.comp_memLp' (T.mem j)).ae_eq
    exact .of_forall fun x => by simp [projected,coord]
  · apply (Complex.imCLM.comp_memLp' (T.mem j)).ae_eq
    exact .of_forall fun x => by simp [projected,coord]

private def Rel (T : SlotData μ p F ε) (f : ℕ → Space n → ℂ) :=
  ∀ j, ∀ᵐ x, f j x = (F x:ℂ) * T.z j x

private lemma component_eq (T : SlotData μ p F ε) {f : ℕ → Space n → ℂ}
    (hf : Rel T f) (j : ℕ) :
    component false (f j) =ᵐ[volume] (fun x => F x + projected F (T.z j) false x) ∧
    component true (f j) =ᵐ[volume] projected F (T.z j) true := by
  constructor
  · filter_upwards [hf j] with x hx
    simp [component,coord,projected,hx]; ring
  · filter_upwards [hf j] with x hx
    simp [component,coord,projected,hx]

private def firstC (T : SlotData μ p F ε) (j : ℕ) (i : Bool) :=
  ∫ x, coord i (T.z j x-1) ∂μ

private lemma lin_left (R : Regular D) (T : SlotData D.μ E.p D.F.1 ε) (j : ℕ) (i : Bool) :
    E.pairing (projected D.F.1 (T.z j) i,D.F.2) = sharpConst E * firstC T j i := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hl := D.left
  simp only [R.base,id_eq] at hl
  unfold Exponents.pairing firstC
  rw [← hl (fun x => coord i (T.z j x-1)) ((coord_meas i).comp ((T.meas j).sub measurable_const)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.eul1,volume.ae_ne (0 : Space n)] with x hx hx'
  dsimp only [projected]
  rw [hx,Real.rpow_sub_one (D.pos x hx').1.ne']
  field_simp [(D.pos x hx').1.ne']

private lemma lin_right (R : Regular D) (T : SlotData D.ν E.r D.F.2 ε) (j : ℕ) (i : Bool) :
    E.pairing (D.F.1,projected D.F.2 (T.z j) i) = sharpConst E * firstC T j i := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hl := D.right
  simp only [R.base,id_eq] at hl
  unfold firstC
  rw [LiebExistence.pairing_adjoint E D.ext.1.1 (projected_mem T j i),
    ← hl (fun x => coord i (T.z j x-1)) ((coord_meas i).comp ((T.meas j).sub measurable_const)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.eul2,volume.ae_ne (0 : Space n)] with x hx hx'
  dsimp only [projected]
  rw [hx,Real.rpow_sub_one (D.pos x hx').2.ne']
  field_simp [(D.pos x hx').2.ne']

private def secondC (D : DisplacementLaw E (Space n))
    (T : SlotData D.μ E.p D.F.1 ε) (U : SlotData D.ν E.r D.F.2 ε)
    (j : ℕ) (i k : Bool) :=
  (sharpConst E)⁻¹ * E.pairing (projected D.F.1 (T.z j) i,projected D.F.2 (U.z j) k)

variable {A : DisplacementLaw e.toGlobal (Space n)}

set_option maxHeartbeats 1300000 in
private lemma complex_identity (R : Regular A)
    (T : SlotData A.μ e.p A.F.1 ε) (U : SlotData A.ν e.q A.F.2 ε)
    {z : ℕ → CP n} (hz : ∀ j, complexSphere e (z j))
    (hf : Rel T (fun j => (z j).1)) (hg : Rel U (fun j => (z j).2)) (j : ℕ) :
    let J := swFunctionalComplex e (z j).1 (z j).2
    let c := (sharpSWConstant e).toReal
    1 - J.re / c = costC T j + costC U j - secondC A T U j false false + secondC A T U j true true ∧
    J.im / c = firstC T j true + firstC U j true + secondC A T U j false true +
      secondC A T U j true false := by
  have := A.probμ
  have := A.probν
  intro J c
  obtain ⟨hm,hn,hp,hq⟩ := hz j
  obtain ⟨hr,hi⟩ := split_j e (complex_unit e.p_pos hm hp).1 (complex_unit e.q_pos hn hq).1
  obtain ⟨h₁,h₂⟩ := component_eq T hf j
  obtain ⟨h₃,h₄⟩ := component_eq U hg j
  let u := fun i => projected A.F.1 (T.z j) i
  let v := fun i => projected A.F.2 (U.z j) i
  have hb := pairing_bilin_of_memLp e.toGlobal (f := A.F) A.ext.1.1 A.ext.1.2.1 (u false)
    (v false) (projected_mem T j false) (projected_mem U j false)
  have h₅ := (pair_plus e.toGlobal A.ext.1.1 A.ext.1.2.1
    (projected_mem T j false) (projected_mem U j true)).1
  have h₆ := (pair_plus e.toGlobal A.ext.1.1 A.ext.1.2.1
    (projected_mem T j true) (projected_mem U j false)).2
  change J.re = e.toGlobal.pairing (component false (z j).1,component false (z j).2) -
    e.toGlobal.pairing (component true (z j).1,component true (z j).2) at hr
  change J.im = e.toGlobal.pairing (component false (z j).1,component true (z j).2) +
    e.toGlobal.pairing (component true (z j).1,component false (z j).2) at hi
  have hc : c = sharpConst e.toGlobal := congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp e)
  have hs := (sharpConst_pos e.toGlobal).ne'
  rw [congr_pairing e.toGlobal (f := (component false (z j).1,component false (z j).2))
    (g := (fun x => A.F.1 x + u false x,
    fun x => A.F.2 x + v false x)) h₁ h₃,congr_pairing e.toGlobal (f := (component true (z j).1,component true (z j).2))
    (g := (u true,v true)) h₂ h₄,
    hb,optimizer_value A.ext] at hr
  rw [congr_pairing e.toGlobal (f := (component false (z j).1,component true (z j).2))
    (g := (fun x => A.F.1 x + u false x,v true)) h₁ h₄,
    congr_pairing e.toGlobal (f := (component true (z j).1,component false (z j).2))
    (g := (u true,fun x => A.F.2 x + v false x)) h₂ h₃] at hi
  dsimp only [u,v] at hr hi
  rw [lin_left R T,lin_right R U] at hr
  rw [h₅,h₆,lin_left R T,lin_right R U] at hi
  have ha : costC T j = -firstC T j false := (costC_identity T e.hp j).2.1
  have hb' : costC U j = -firstC U j false := (costC_identity U e.hq j).2.1
  rw [hc,hr,hi,ha,hb']
  unfold secondC
  constructor <;> field_simp <;> ring!

set_option maxHeartbeats 1500000 in
private lemma complex_relaxed (R : Regular A) (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (T : SlotData A.μ e.p A.F.1 ε) (U : SlotData A.ν e.q A.F.2 ε)
    {z : ℕ → CP n} (hz : ∀ j, complexSphere e (z j))
    (hf : Rel T (fun j => (z j).1)) (hg : Rel U (fun j => (z j).2))
    {X Y : Lp ℝ 2 A.μ} {Z W : Lp ℝ 2 A.ν} {α β L : ℝ}
    (hx : Weak ε (T.a false) X) (hy : Weak ε (T.a true) Y)
    (hk : Weak ε (U.a false) Z) (hw : Weak ε (U.a true) W)
    (hy0 : meanZero Y) (hw0 : meanZero W)
    (ha : Tendsto (fun j => massC T j / ε j^2) atTop (𝓝 α))
    (hb : Tendsto (fun j => massC U j / ε j^2) atTop (𝓝 β))
    (hl : Tendsto (fun j => complexDeficit e (z j).1 (z j).2 / ε j^2) atTop (𝓝 L)) :
    relaxedC e.p α ‖X‖ ‖Y‖ + relaxedC e.q β ‖Z‖ ‖W‖ -
      4 / (e.p * e.q) * ⟪X,A.C Z⟫ + ⟪Y,A.C W⟫ ≤ L := by
  have := A.probμ
  have := A.probν
  have ht := complex_identity R T U hz hf hg
  have h₁ := coord_cross R he hε T U false false hx hk
  have h₂ := coord_cross R he hε T U true true hy hw
  have h₃ := coord_cross R he hε T U false true hx hw
  have h₄ := coord_cross R he hε T U true false hy hk
  have hrr : Tendsto (fun j => secondC A T U j false false / ε j^2)
      atTop (𝓝 (4/(e.p*e.q) * ⟪X,A.C Z⟫)) := by
    rw [show 4/(e.p*e.q) = slope false e.toGlobal.p * slope false e.toGlobal.r by
      change 4/(e.p*e.q) = 2/e.p * (2/e.q); ring]
    exact h₁
  have hii : Tendsto (fun j => secondC A T U j true true / ε j^2)
      atTop (𝓝 ⟪Y,A.C W⟫) := by
    simp only [slope,ite_true,one_mul] at h₂
    exact h₂
  have aux {s : ℕ → ℝ} {l : ℝ} (h : Tendsto (fun j => s j / ε j^2) atTop (𝓝 l)) :
      Tendsto (fun j => s j / ε j) atTop (𝓝 0) := by
    have h' := h.mul hε
    rw [mul_zero] at h'
    exact h'.congr fun j => by field_simp [(he j).ne']
  let J := fun j => swFunctionalComplex e (z j).1 (z j).2
  let c := (sharpSWConstant e).toReal
  have hr : Tendsto (fun j => (1 - (J j).re/c) / ε j) atTop (𝓝 0) := by
    have h := (((cost_div T e.hp he hε).add (cost_div U e.hq he hε)).sub
      (aux hrr)).add (aux hii)
    rw [zero_add,sub_zero,add_zero] at h
    exact h.congr fun j => by rw [(ht j).1,add_div,sub_div,add_div]
  have hi : Tendsto (fun j => (J j).im/c / ε j) atTop (𝓝 0) := by
    have hs := coordinate_mean T e.hp true he hε hy
    have hu := coordinate_mean U e.hq true he hε hw
    rw [hy0,mul_zero] at hs
    rw [hw0,mul_zero] at hu
    have h := (((hs.add hu).add (aux (s := fun j => secondC A T U j false true) h₃)).add
      (aux (s := fun j => secondC A T U j true false) h₄))
    rw [zero_add,zero_add,zero_add] at h
    exact h.congr fun j => by rw [(ht j).2,add_div,add_div,add_div]; rfl
  have h := remove_modulus (J := J) (sharpSWConstant_toReal_pos e) hr hi hl
  apply sum_relaxed (A := fun j => costC T j / ε j^2) (B := fun j => costC U j / ε j^2)
    (fun _ => slot_lower T e.hp he hε hx hy ha)
    (fun _ => slot_lower U e.hq he hε hk hw hb) hrr hii
  exact h.congr fun j => by rw [(ht j).1,add_div,sub_div,add_div]

end ComplexIdentity

section ComplexMass
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

private lemma disp_meas {z : Space n → ℂ} (h : Measurable z) :
    Measurable (fun x => displacementC p (z x)) :=
  ((h.norm.pow_const (p/2-1)).smul h).sub measurable_const

private lemma weighted_norm {z : Space n → ℂ} (hp : 0 < p)
    (hF : ∀ᵐ x, 0 < F x) {f : Space n → ℂ}
    (he : ∀ᵐ x, f x = (F x:ℂ) * z x) :
    mazurDistSq volume p f (embed F) =
      ∫ x, ‖displacementC p (z x)‖^2 * F x ^ p := by
  refine integral_congr_ae ?_
  filter_upwards [he,hF] with x hx hx'
  dsimp only [embed,displacementC]
  have hn : ‖mazur p (F x : ℂ)‖^2 = F x ^ p := by
    rw [mazur,norm_radial (half_pos hp),Complex.norm_real,Real.norm_of_nonneg hx'.le,
      half_square hx'.le]
  rw [hx,mazur_mul,← mul_sub_one,norm_mul,mul_pow,hn,mul_comm]

end ComplexMass

/-! ## Relative coordinates and the phase and geometric distance tests -/

section ComplexDistance
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

private def marginal (μ : Measure (Space n)) (F : Space n → ℝ) (p : ℝ) :=
  ∀ g : Space n → ℝ, Measurable g → (∫ x, g x * F x ^ p) = ∫ x, g x ∂μ

private def isReal (b : Bool) (f : Space n → ℂ) := b = true → ∀ x, (f x).im = 0

private lemma relativeC {b : Bool} {f : Space n → ℂ} (hm : AEMeasurable f volume)
    (hr : isReal b f) (hf : Measurable F) (hF : ∀ᵐ x, 0 < F x) :
    ∃ z : Space n → ℂ, Measurable z ∧ (∀ᵐ x, f x = (F x:ℂ) * z x) ∧ isReal b z := by
  let v := fun x => hm.mk f x / (F x:ℂ)
  have hv : Measurable v := hm.measurable_mk.div (Complex.continuous_ofReal.measurable.comp hf)
  have he : ∀ᵐ x, f x = (F x:ℂ) * v x := by
    filter_upwards [hm.ae_eq_mk,hF] with x hx hx'
    rw [hx]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx'.ne')).symm
  cases b
  · exact ⟨v,hv,he,by simp [isReal]⟩
  refine ⟨fun x => ((v x).re:ℂ),
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hv),
    ?_,fun _ _ => Complex.ofReal_im _⟩
  filter_upwards [he] with x hx
  apply Complex.ext
  · simpa using congrArg Complex.re hx
  · simp [hr rfl x]

set_option maxHeartbeats 1300000 in
private lemma build_slot [IsProbabilityMeasure μ] (hp : 1 < p)
    (hf : Measurable F) (hF : ∀ᵐ x, 0 < F x) (hmem : MemLp F (ENNReal.ofReal p) volume)
    (hl : marginal μ F p) {f : ℕ → Space n → ℂ} (hu : ∀ j, UnitLp volume p (f j))
    {b : Bool} (hr : ∀ j, isReal b (f j))
    (hd : ∀ j, mazurDistSq volume p (f j) (embed F) ≤ ε j^2) :
    ∃ T : SlotData μ p F ε, Rel T f ∧ (∀ j, isReal b (T.z j)) ∧
      ∀ j, massC T j = mazurDistSq volume p (f j) (embed F) := by
  have hp' := zero_lt_one.trans hp
  choose z hz he hb using fun j => relativeC (hu j).1.aemeasurable (hr j) hf hF
  have hunit (j : ℕ) : (∫ x, ‖z j x‖ ^ p ∂μ) = 1 := by
    rw [← hl (fun x => ‖z j x‖ ^ p) ((hz j).norm.pow_const _), ← (hu j).2]
    refine integral_congr_ae ?_
    filter_upwards [he j,hF] with x hx hx'
    rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx'.le,
      Real.mul_rpow hx'.le (norm_nonneg _),mul_comm]
  have hzM (j : ℕ) : MemLp (z j) (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff (hz j).aestronglyMeasurable (by positivity) (by simp),
      ENNReal.toReal_ofReal hp'.le]
    by_contra h
    exact one_ne_zero ((hunit j).symm.trans (integral_undef h))
  have hm (j : ℕ) : MemLp (fun x => displacementC p (z j x)) 2 μ := by
    have h := radial_mem hp' two_pos (hzM j)
    rw [ENNReal.ofReal_ofNat] at h
    exact h.sub (memLp_const (1:ℂ))
  have hcoord (i : Bool) (j : ℕ) : MemLp (fun x => coord i (displacementC p (z j x))) 2 μ := by
    cases i
    · exact Complex.reCLM.comp_memLp' (hm j)
    · exact Complex.imCLM.comp_memLp' (hm j)
  have hmass (j : ℕ) : (∫ x, ‖displacementC p (z j x)‖^2 ∂μ) =
      mazurDistSq volume p (f j) (embed F) := by
    rw [weighted_norm hp' hF (he j),hl _ ((disp_meas (hz j)).norm.pow_const 2)]
  refine ⟨⟨z,fun i j => (hcoord i j).toLp _,hz,?_,hm,fun i j => (hcoord i j).coeFn_toLp,
    fun j => (hmass j).trans_le (hd j),hunit⟩,he,hb,hmass⟩
  intro j
  refine ((hu j).1.sub (embed_mem hmem)).ae_eq ?_
  filter_upwards [he j] with x hx
  rw [Pi.sub_apply,hx,embed,mul_sub,mul_one]

private lemma relative_dist (hp : 0 < p) (hF : ∀ᵐ x, 0 < F x)
    {f g z w : Space n → ℂ} (hf : ∀ᵐ x, f x = (F x:ℂ) * z x)
    (hg : ∀ᵐ x, g x = (F x:ℂ) * w x) :
    mazurDistSq volume p f g = ∫ x, ‖mazur p (z x) - mazur p (w x)‖^2 * F x ^ p := by
  refine integral_congr_ae ?_
  filter_upwards [hf,hg,hF] with x hx hy hx'
  have hn : ‖mazur p (F x : ℂ)‖^2 = F x ^ p := by
    rw [mazur,norm_radial (half_pos hp),Complex.norm_real,Real.norm_of_nonneg hx'.le,
      half_square hx'.le]
  rw [hx,hy,mazur_mul,mazur_mul,← mul_sub,norm_mul,mul_pow,hn,mul_comm]

private lemma unphased_dist (hp : 0 < p) (hF : ∀ᵐ x, 0 < F x)
    (hl : marginal μ F p) (hac : (volume : Measure (Space n)) ≪ μ)
    (T : SlotData μ p F ε) {f : ℕ → Space n → ℂ} (hf : Rel T f) (j : ℕ)
    {g : Space n → ℝ} (hg : ∀ᵐ x, 0 ≤ g x)
    {u : Lp ℝ 2 μ} (hu : ∀ᵐ x, u x = (g x / F x)^(p/2)-1) :
    mazurDistSq volume p (f j) (embed g) = ‖T.a false j-u‖^2 + ‖T.a true j‖^2 := by
  have he : ∀ᵐ x, embed g x = (F x:ℂ) * ((g x / F x : ℝ):ℂ) := by
    filter_upwards [hF] with x hx
    rw [embed,← Complex.ofReal_mul,mul_div_cancel₀ _ hx.ne']
  let a := T.a false j-u
  let b := T.a true j
  have hmeas : Measurable (fun x => a x^2+b x^2) :=
    ((Lp.stronglyMeasurable a).measurable.pow_const 2).add
      ((Lp.stronglyMeasurable b).measurable.pow_const 2)
  rw [relative_dist hp hF (hf j) he,ltwo_norm_sq,ltwo_norm_sq,
    ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq,
    ← hl (fun x => a x^2+b x^2) hmeas]
  apply integral_congr_ae
  filter_upwards [hg,hF,hu,hac.ae_eq (T.rep false j),hac.ae_eq (T.rep true j),
    hac.ae_eq (Lp.coeFn_sub (T.a false j) u)] with x hx hx' hv ha hb hs
  dsimp only [a,b]
  rw [hs,Pi.sub_apply,ha,hb,hv,mazur_real,mazur_nonnegative (div_nonneg hx hx'.le) hp,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [coord,displacementC,sq]

variable [IsProbabilityMeasure μ]

private def traceC (T : SlotData μ p F ε) (j : ℕ) : ℂ :=
  ((1 + ∫ x, T.a false j x ∂μ : ℝ) : ℂ) +
    ((∫ x, T.a true j x ∂μ : ℝ) : ℂ) * Complex.I

private lemma phase_dist (hp : 0 < p) (hF : ∀ᵐ x, 0 < F x)
    (hl : marginal μ F p) (hac : (volume : Measure (Space n)) ≪ μ)
    (T : SlotData μ p F ε) {f : ℕ → Space n → ℂ} (hf : Rel T f) (j : ℕ)
    (u : ℂ) (hu : ‖u‖ = 1) :
    mazurDistSq volume p (f j) (fun x => u * (F x:ℂ)) =
      2 - 2 * (u.re * (traceC T j).re + u.im * (traceC T j).im) := by
  have hg : ∀ᵐ x, u * (F x : ℂ) = (F x : ℂ) * u := .of_forall fun _ => mul_comm _ _
  have h₁ := (Lp.memLp (T.a false j)).integrable one_le_two
  have h₂ := (Lp.memLp (T.a true j)).integrable one_le_two
  have h₃ : Integrable (fun x => 1 + T.a false j x) μ := (integrable_const 1).add h₁
  let q := fun x => u.re * (1 + T.a false j x) + u.im * T.a true j x
  have hi : Integrable q μ := (h₃.const_mul _).add (h₂.const_mul _)
  have hm : Measurable q :=
    (measurable_const.mul (measurable_const.add
      (Lp.stronglyMeasurable (T.a false j)).measurable)).add
        (measurable_const.mul (Lp.stronglyMeasurable (T.a true j)).measurable)
  have hn : Integrable (fun x => ‖T.z j x‖ ^ p) μ := slot_norm_int T j
  rw [relative_dist hp hF (hf j) (w := fun _ => u) hg]
  calc
    _ = ∫ x, (‖T.z j x‖^p + 1 - 2*q x) * F x ^ p := by
      apply integral_congr_ae
      filter_upwards [hac.ae_eq (T.rep false j),hac.ae_eq (T.rep true j)] with x ha hb
      dsimp only [q]
      rw [ha,hb,show mazur p u = u by simp [mazur,radial,hu],
        complex_norm_sub_sq,hu]
      have hzz : ‖mazur p (T.z j x)‖^2 = ‖T.z j x‖^p := by
        rw [mazur,norm_radial (half_pos hp),half_square (norm_nonneg _)]
      rw [hzz]
      congr 1
      simp [coord,displacementC]; ring
    _ = _ := by
      rw [hl (fun x => ‖T.z j x‖^p + 1 - 2*q x)
        ((((T.meas j).norm.pow_const _).add measurable_const).sub (measurable_const.mul hm))]
      have h₄ : Integrable (fun x => ‖T.z j x‖^p + 1) μ := hn.add (integrable_const _)
      rw [integral_sub h₄ (hi.const_mul 2),integral_add hn (integrable_const 1),T.unit,
        integral_const,probReal_univ,one_smul,integral_const_mul]
      dsimp only [q]
      rw [integral_add (h₃.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
        integral_add (integrable_const 1) h₁,integral_const,probReal_univ,one_smul]
      simp [traceC]; ring

private lemma phase_gain (hp : 0 < p) (hF : ∀ᵐ x, 0 < F x)
    (hl : marginal μ F p) (hac : (volume : Measure (Space n)) ≪ μ)
    (T : SlotData μ p F ε) {f : ℕ → Space n → ℂ} (hf : Rel T f) (j : ℕ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (∫ x, T.a true j x ∂μ)^2 + mazurDistSq volume p (f j) (fun x => u * (F x:ℂ)) ≤
        mazurDistSq volume p (f j) (embed F) := by
  let a := traceC T j
  let u := unitPhase a
  have hu : ‖u‖ = 1 := unitPhase_norm _
  have ha : u.re * a.re + u.im * a.im = ‖a‖ := by
    have hh : u * (‖a‖:ℂ) = a := unitPhase_mul_norm _
    have ha' := congrArg Complex.re hh
    have hb' := congrArg Complex.im hh
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,sub_zero] at ha' hb'
    rw [← ha',← hb']
    have h₀ := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply,hu,one_pow] at h₀
    linear_combination ‖a‖*h₀
  have h := phase_dist hp hF hl hac T hf j u hu
  change _ = 2 - 2 * (u.re * a.re + u.im * a.im) at h
  rw [ha] at h
  have hle : ‖a‖ ≤ 1 := by
    have hn := mazurDistSq_nonneg (μ := volume) (p := p) (f j) (fun x => u * (F x:ℂ))
    linarith only [h,hn]
  have h₁ := phase_dist hp hF hl hac T hf j 1 norm_one
  simp only [one_mul,Complex.one_re,Complex.one_im,zero_mul,add_zero] at h₁
  have h₂ : (∫ x, T.a true j x ∂μ) = a.im := by simp [a,traceC]
  refine ⟨u,hu,?_⟩
  change mazurDistSq volume p (f j) (embed F) = 2 - 2*a.re at h₁
  rw [h₂,h,h₁]
  have he := Complex.normSq_eq_norm_sq a
  rw [Complex.normSq_apply] at he
  change a.im^2 + _ ≤ 2 - 2*a.re
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm a))
    (show 0 ≤ 2 - ‖a‖ - a.re by linarith [Complex.re_le_norm a])]

private lemma im_center (T : SlotData μ p F ε) {Y : Lp ℝ 2 μ}
    (hy : Weak ε (T.a true) Y)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ j, (∫ x, T.a true j x ∂μ)^2 / ε j^2 ≤ b j) : meanZero Y := by
  have ht := (hy (Lp.const 2 μ (1:ℝ))).pow 2
  rw [inner_const_one] at ht
  have hs := le_of_tendsto_of_tendsto ht hb (Eventually.of_forall fun j => by
    dsimp only
    rw [real_inner_smul_left,inner_const_one,inv_mul_eq_div,div_pow]; exact h j)
  unfold meanZero
  nlinarith only [hs]

private lemma im_orthogonal (hp : 0 < p) (hF : ∀ᵐ x, 0 < F x)
    (hl : marginal μ F p) (hac : (volume : Measure (Space n)) ≪ μ)
    (T : SlotData μ p F ε) {f : ℕ → Space n → ℂ} (hf : Rel T f)
    {Y : Lp ℝ 2 μ} (hy : Weak ε (T.a true) Y)
    {d : ℕ → ℝ} (hd : Tendsto (fun j => d j / ε j^2) atTop (𝓝 1))
    (he : ∀ j, 0 < ε j)
    (hg : ∀ j u, ‖u‖ = 1 →
      d j + mazurDistSq volume p (f j) (embed F) ≤
        ε j ^ 2 + mazurDistSq volume p (f j) (fun x => u * (F x:ℂ))) :
    meanZero Y := by
  have ht := hd.const_sub 1
  rw [sub_self] at ht
  apply im_center T hy ht
  intro j
  obtain ⟨u,hu,h⟩ := phase_gain hp hF hl hac T hf j
  rw [le_sub_iff_add_le,← add_div,div_le_one (sq_pos_of_pos (he _))]
  linarith only [hg j u hu,h]

end ComplexDistance

section PhaseGeometry

variable {n : ℕ} {e : BareExponents n}

private def complexCost (e : BareExponents n) (z : CP n) (w : Pair n) :=
  mazurDistSq volume e.p z.1 (embed w.1) + mazurDistSq volume e.q z.2 (embed w.2)

private def distC (e : BareExponents n) (z : CP n) := complexMazurDistSq e z.1 z.2

private lemma complex_glb {w : Pair n} (hw : e.toGlobal.extremal w) (z : CP n) :
    distC e z ≤ complexCost e z w := by
  have h := complex_le ((isBareExtremal_iff_global_extremal e w.1 w.2).mpr hw) z.1 z.2 norm_one norm_one
  simp only [one_mul] at h
  exact h

private lemma unit_both {z : CP n} (hz : complexSphere e z) :
    UnitLp volume e.p z.1 ∧ UnitLp volume e.q z.2 :=
  ⟨complex_unit e.p_pos hz.1 hz.2.2.1,complex_unit e.q_pos hz.2.1 hz.2.2.2⟩

end PhaseGeometry

/-! ## Complex normality and the full relaxed lower bound -/

section ComplexNormal
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional

variable {n : ℕ} {μ : Measure (Space n)} {p : ℝ} {F : Space n → ℝ} {ε : ℕ → ℝ}

variable {e : BareExponents n} {D : DisplacementLaw e.toGlobal (Space n)}

private lemma marginals (R : Regular D) :
    marginal D.μ D.F.1 e.p ∧ marginal D.ν D.F.2 e.q ∧
    (∀ᵐ x, 0 < D.F.1 x) ∧ (∀ᵐ x, 0 < D.F.2 x) := by
  have hn : 1 ≤ n := by exact_mod_cast e.toGlobal.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h₁ := D.left
  have h₂ := D.right
  simp only [R.base,id_eq] at h₁ h₂
  have hp := (volume.ae_ne (0 : Space n)).mono fun x hx => D.pos x hx
  exact ⟨h₁,h₂,hp.mono fun _ h => h.1,hp.mono fun _ h => h.2⟩

private lemma cost_scale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (t : ℝ) :
    ‖t⁻¹ • x - t⁻¹ • y‖^2 = ‖x-y‖^2 / t^2 := by
  rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,inv_mul_eq_div]

private lemma compare_competitor (R : Regular D)
    {z : ℕ → CP n} (T : SlotData D.μ e.p D.F.1 ε) (U : SlotData D.ν e.q D.F.2 ε)
    (h₁ : Rel T (fun j => (z j).1)) (h₂ : Rel U (fun j => (z j).2))
    (j : ℕ) (he : 0 < ε j) (h : massC T j + massC U j = ε j^2)
    {f : Pair n} (hf : e.toGlobal.extremal f)
    {a : Lp ℝ 2 D.μ} {b : Lp ℝ 2 D.ν} (hr : Represents D f a b) :
    distC e (z j) / ε j^2 +
        2 * (⟪(ε j)⁻¹ • T.a false j,(ε j)⁻¹ • a⟫ + ⟪(ε j)⁻¹ • U.a false j,(ε j)⁻¹ • b⟫) ≤
      1 + (‖(ε j)⁻¹ • a‖^2 + ‖(ε j)⁻¹ • b‖^2) := by
  obtain ⟨hl,hk,hF,hG⟩ := marginals R
  have hh := div_le_div_of_nonneg_right (complex_glb hf (z j)) (sq_nonneg (ε j))
  rw [complexCost,unphased_dist e.p_pos hF hl R.acU T h₁ j (hf.2.1.mono fun _ h => h.1) hr.1,
    unphased_dist e.q_pos hG hk R.acV U h₂ j (hf.2.1.mono fun _ h => h.2) hr.2,
    add_div,add_div,add_div,← cost_scale,← cost_scale,norm_sub_sq_real,norm_sub_sq_real] at hh
  have ht := congrArg (fun r => r / ε j^2) h
  rw [mass_coordinates,mass_coordinates,div_self (sq_pos_of_pos he).ne',add_div,add_div,add_div] at ht
  have hs {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) :
      ‖(ε j)⁻¹ • x‖^2 = ‖x‖^2 / ε j^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,inv_mul_eq_div]
  rw [hs (T.a false j),hs (U.a false j)] at hh
  linarith only [hh,ht]

set_option maxHeartbeats 1200000 in
private lemma complex_normal (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {z : ℕ → CP n} (T : SlotData D.μ e.p D.F.1 ε) (U : SlotData D.ν e.q D.F.2 ε)
    (hT : Rel T (fun j => (z j).1)) (hU : Rel U (fun j => (z j).2))
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ j, massC T j + massC U j = ε j^2)
    (hd : Tendsto (fun j => distC e (z j) / ε j^2) atTop (𝓝 1))
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    (hw : Weak ε (T.a false) W) (hk : Weak ε (U.a false) Z)
    (A : Lp ℝ 2 D.μ) (hA : A = (e.P * e.Q) • D.C ((D.C†) A)) :
    ⟪W,A⟫ + (e.q * e.Q / e.p) * ⟪Z,(D.C†) A⟫ = 0 := by
  let B := (e.q * e.Q / e.p) • (D.C†) A
  suffices ⟪W,A⟫ + ⟪Z,B⟫ = 0 by simpa only [B,real_inner_smul_right] using this
  apply linear_term_zero _ (‖A‖ ^ 2 + ‖B‖ ^ 2) (by positivity)
  intro t
  have htA : t • A = (e.P * e.Q) • D.C ((D.C†) (t • A)) := by
    rw [map_smul,map_smul,smul_comm (e.P * e.Q),← hA]
  obtain ⟨τ,f,a,b,hτ,hf,hr,ha,hb⟩ := tangent_recovery R hac htan he hε htA
  rw [map_smul,smul_comm (e.toGlobal.r * e.toGlobal.Q / e.toGlobal.p)] at hb
  have hb' : Tendsto (fun i => (ε (τ i))⁻¹ • b i) atTop (𝓝 (t • B)) := hb
  have h₁ := mixed_inner (u := fun i => (ε (τ i))⁻¹ • T.a false (τ i))
    (fun i => trace_coord_bd T he false _) (fun x => (hw x).comp hτ.tendsto_atTop) ha
  have h₂ := mixed_inner (u := fun i => (ε (τ i))⁻¹ • U.a false (τ i))
    (fun i => trace_coord_bd U he false _) (fun y => (hk y).comp hτ.tendsto_atTop) hb'
  have hlim := ((hd.comp hτ.tendsto_atTop).add ((h₁.add h₂).const_mul 2))
  have hright := ((ha.norm.pow 2).add (hb'.norm.pow 2)).const_add (1:ℝ)
  have hle := le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall fun j =>
    compare_competitor R (z := z) T U hT hU (τ j) (he _) (hc _) (hf j) (hr j))
  rw [real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs] at hle
  linarith only [hle]

private def relaxedModel (e : BareExponents n) (b : Bool) (L : ℝ) (μ ν : Measure (Space n))
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∃ (X Y : Lp ℝ 2 μ) (Z W : Lp ℝ 2 ν) (α β : ℝ),
    meanZero X ∧ meanZero Y ∧ meanZero Z ∧ meanZero W ∧
    (b = true → Y = 0 ∧ W = 0) ∧
    (∀ A, A = (e.P*e.Q) • C ((C†) A) →
      ⟪X,A⟫ + (e.q*e.Q/e.p) * ⟪Z,(C†) A⟫ = 0) ∧
    α + β = 1 ∧ ‖X‖^2 + ‖Y‖^2 ≤ α ∧ ‖Z‖^2 + ‖W‖^2 ≤ β ∧
    relaxedC e.p α ‖X‖ ‖Y‖ + relaxedC e.q β ‖Z‖ ‖W‖ -
      4 / (e.p * e.q) * ⟪X,C Z⟫ + ⟪Y,C W⟫ ≤ L

set_option maxHeartbeats 1500000 in
private lemma take_limits (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {z : ℕ → CP n} {b : Bool} {L : ℝ} (hz : ∀ j, complexSphere e (z j))
    (T : SlotData D.μ e.p D.F.1 ε) (U : SlotData D.ν e.q D.F.2 ε)
    (hT : Rel T (fun j => (z j).1)) (hU : Rel U (fun j => (z j).2))
    (hr : ∀ j, isReal b (T.z j)) (hr' : ∀ j, isReal b (U.z j))
    (hu : ∀ j, massC T j = mazurDistSq volume e.p (z j).1 (embed D.F.1))
    (hv : ∀ j, massC U j = mazurDistSq volume e.q (z j).2 (embed D.F.2))
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ j, complexCost e (z j) D.F = ε j^2)
    (hd : Tendsto (fun j => distC e (z j) / ε j^2) atTop (𝓝 1))
    (hdef : Tendsto (fun j => complexDeficit e (z j).1 (z j).2 / ε j^2) atTop (𝓝 L))
    {X Y : Lp ℝ 2 D.μ} {Z W : Lp ℝ 2 D.ν} {α β : ℝ}
    (hx : Weak ε (T.a false) X) (hy : Weak ε (T.a true) Y)
    (hk : Weak ε (U.a false) Z) (hw : Weak ε (U.a true) W)
    (ha : Tendsto (fun j => massC T j / ε j^2) atTop (𝓝 α))
    (hb : Tendsto (fun j => massC U j / ε j^2) atTop (𝓝 β)) :
    relaxedModel e b L D.μ D.ν D.C := by
  have := D.probμ
  have := D.probν
  have hm (j : ℕ) : massC T j + massC U j = ε j^2 := by rw [hu,hv]; exact hc j
  have hs : α + β = 1 := tendsto_nhds_unique (ha.add hb)
    (tendsto_const_nhds.congr fun j => by rw [← add_div,hm,div_self (sq_pos_of_pos (he _)).ne'])
  have hf := (isBareExtremal_iff_global_extremal e _ _).mpr D.ext
  obtain ⟨h₁,h₂,hF,hG⟩ := marginals R
  have hy0 := im_orthogonal e.p_pos hF h₁ R.acU T hT hy
    (d := fun j => distC e (z j)) hd he (by
      intro j u h
      have h₃ := complex_le hf (z j).1 (z j).2 h norm_one
      simp only [one_mul] at h₃
      rw [← hc,complexCost,distC]
      unfold embed
      linarith only [h₃])
  have hw0 := im_orthogonal e.q_pos hG h₂ R.acV U hU hw
    (d := fun j => distC e (z j)) hd he (by
      intro j u h
      have h₃ := complex_le hf (z j).1 (z j).2 norm_one h
      simp only [one_mul] at h₃
      rw [← hc,complexCost,distC]
      unfold embed
      linarith only [h₃])
  exact ⟨X,Y,Z,W,α,β,re_center T e.hp he hε hx,hy0,re_center U e.hq he hε hk,hw0,
    fun h => ⟨real_slot_zero T (fun j => hr j h) hy,real_slot_zero U (fun j => hr' j h) hw⟩,
    complex_normal R hac htan (z := z) T U hT hU he hε hm hd hx hk,hs,
    weak_lost T he hx hy ha,weak_lost U he hk hw hb,
    complex_relaxed R he hε T U hz hT hU hx hy hk hw hy0 hw0 ha hb hdef⟩

private def admissibleC (e : BareExponents n) (b : Bool) (z : CP n) :=
  complexSphere e z ∧ isReal b z.1 ∧ isReal b z.2

set_option maxHeartbeats 1600000 in
private lemma extract_model (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {z : ℕ → CP n} {b : Bool} {L : ℝ} (hz : ∀ j, admissibleC e b (z j))
    (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ j, complexCost e (z j) D.F = ε j^2)
    (hd : Tendsto (fun j => distC e (z j) / ε j^2) atTop (𝓝 1))
    (hdef : Tendsto (fun j => complexDeficit e (z j).1 (z j).2 / ε j^2) atTop (𝓝 L)) :
    relaxedModel e b L D.μ D.ν D.C := by
  have := D.probμ
  have := D.probν
  obtain ⟨hl,hk,hF,hG⟩ := marginals R
  obtain ⟨T,hT,hr,hu⟩ := build_slot e.hp D.measF hF D.ext.1.1 hl (f := fun j => (z j).1)
    (fun j => (unit_both (hz j).1).1) (b := b) (fun j => (hz j).2.1)
    (ε := ε) (fun j => (le_add_of_nonneg_right (mazurDistSq_nonneg ..)).trans_eq (hc j))
  obtain ⟨U,hU,hr',hv⟩ := build_slot e.hq D.measG hG D.ext.1.2.1 hk (f := fun j => (z j).2)
    (fun j => (unit_both (hz j).1).2) (b := b) (fun j => (hz j).2.2)
    (ε := ε) (fun j => (le_add_of_nonneg_left (mazurDistSq_nonneg ..)).trans_eq (hc j))
  obtain ⟨φ,X,Y,α,hφ,hx,hy,ha⟩ := extract_slot T he
  obtain ⟨ψ,Z,W,β,hψ,hs,hw,hb⟩ := extract_slot (subslot U φ) (fun j => he _)
  let τ := φ ∘ ψ
  have ht := (hφ.comp hψ).tendsto_atTop
  exact take_limits R hac htan (z := z ∘ τ) (b := b) (fun j => (hz _).1)
    (subslot T τ) (subslot U τ) (fun j => hT _) (fun j => hU _)
    (fun j => hr _) (fun j => hr' _) (fun j => hu _) (fun j => hv _)
    (fun j => he _) (hε.comp ht) (fun j => hc _) (hd.comp ht) (hdef.comp ht)
    (weak_comp hx hψ) (weak_comp hy hψ) hs hw (ha.comp hψ.tendsto_atTop) hb

end ComplexNormal

section ModelComparison
variable {n : ℕ} {e : BareExponents n} {S : CenteredSolution e.toGlobal}

private lemma model_bound [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    {b : Bool} {L R I : ℝ} (hm : relaxedModel e b L S.probU S.probV S.fullOp)
    (hR : R ∈ realNormalBounds e S.fullOp (Lp.const 2 S.probU (1:ℝ))
      (Lp.const 2 S.probV (1:ℝ)) S.linKer (kappaSigned e.p) (kappaSigned e.q))
    (hI : I ∈ complexNormalBounds e S.fullOp (Lp.const 2 S.probU (1:ℝ))
      (Lp.const 2 S.probV (1:ℝ)) S.linKer (kappaSigned e.p) (kappaSigned e.q)) :
    (if b then R else I) ≤ L := by
  obtain ⟨X,Y,Z,W,α,β,hx,hy,hz,hw,hr,ho,hab,h₁,h₂,hl⟩ := hm
  have hN : NormalPair e S.fullOp (Lp.const 2 S.probU (1:ℝ)) (Lp.const 2 S.probV (1:ℝ))
      S.linKer X Z := by
    refine ⟨(inner_const_one X).trans hx,(inner_const_one Z).trans hz,?_⟩
    intro A hA
    rw [← graph_id,mul_assoc,← mul_add,ho A (S.mem_linKer_iff.mp hA),mul_zero]
  let r := α - (‖X‖^2 + ‖Y‖^2)
  let s := β - (‖Z‖^2 + ‖W‖^2)
  have hsum : r+s+‖X‖^2+‖Z‖^2+‖Y‖^2+‖W‖^2 = 1 := by
    dsimp only [r,s]; linarith only [hab]
  have hbound := hI r s (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) X Z hN Y W
    ((inner_const_one Y).trans hy) ((inner_const_one W).trans hw)
  rw [hsum,mul_one] at hbound
  have hreal := hR r s (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) X Z hN
  unfold relaxedC at hl
  cases b
  · change I ≤ L
    dsimp only [r,s] at hbound
    linarith only [hl,hbound]
  · change R ≤ L
    obtain ⟨hy0,hw0⟩ := hr rfl
    have ht : r+s+‖X‖^2+‖Z‖^2 = 1 := by simpa only [hy0,hw0,norm_zero,zero_pow two_ne_zero,
      add_zero] using hsum
    rw [ht,mul_one] at hreal
    dsimp only [r,s] at hreal
    simp only [hy0,hw0,norm_zero,zero_pow two_ne_zero,inner_zero_left] at hl hreal
    linarith only [hl,hreal]

private lemma model_spectral [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    {b : Bool} {L : ℝ} (hm : relaxedModel e b L S.probU S.probV S.fullOp) :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
    let σ := ‖(S.fullOp†).comp N.subtypeL‖
    let l := lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q))
    let k := min (kappaSigned e.p) (kappaSigned e.q)
    let c := (1 - √((e.p-1)*(e.q-1))) / 2
    (if b then min k l else min (min k l) c) ≤ L := by
  intro N σ l k c
  have hdim : 0 < Module.finrank ℝ S.linKer := by
    rw [(fullKernelData S hv).1]
    split <;> omega
  have : FiniteDimensional ℝ S.linKer := Module.finite_of_finrank_pos hdim
  have hR := real_normal_best (e := e) (K := S.linKer) (full_row S) (full_col S)
    (fun _ => S.mem_linKer_iff)
    ((kappaSigned_le_kappa e.hp).trans (kappa_le_dq e.hp))
    ((kappaSigned_le_kappa e.hq).trans (kappa_le_dq e.hq))
    (normal_spectrum S hv).2
  have hI := phase_best (e := e) (K := S.linKer) (full_row S) (full_col S)
    (fun _ => S.mem_linKer_iff) hdim (by
      intro x hx
      apply hv
      exact (inner_const_one x).symm.trans hx)
  exact model_bound (S := S) hm hR.1 (combined_best hR hI).1

private def quotientC (e : BareExponents n) (z : CP n) :=
  complexDeficit e z.1 z.2

private lemma seq_real (e : BareExponents n) :
    SequenceAt (admissibleC e true) (quotientC e) (distC e) (cr e) := by
  obtain ⟨u,hu,hd,hq⟩ := (positive_local_exact_real e).2.2.2.2
  have hs (j : ℕ) := (unitPair_iff_eLpNorm_eq_one e _ _).mpr (hu j).1
  refine ⟨fun j => (embed (u j).1,embed (u j).2),fun j => ⟨?_,?_⟩,?_,?_⟩
  · exact ⟨⟨(embed_mem (hs j).1).1.aemeasurable,(embed_mem (hs j).2.1).1.aemeasurable,
      embed_norm.trans (hu j).1.2.2.1,embed_norm.trans (hu j).1.2.2.2⟩,
      fun _ _ => Complex.ofReal_im _,fun _ _ => Complex.ofReal_im _⟩
  · exact (hu j).2.trans_eq (complex_eq_signed (hs j)).symm
  · exact hd.congr fun j => (complex_eq_signed (hs j)).symm
  · exact hq.congr fun j => congrArg₂ (· / ·) (embed_deficit (hs j)).symm
      (complex_eq_signed (hs j)).symm

private lemma seq_complex (e : BareExponents n) :
    SequenceAt (admissibleC e false) (quotientC e) (distC e) (cc e) := by
  obtain ⟨u,hu,hd,hq⟩ := (positive_local_exact_complex e).2.2.2.2.2
  exact ⟨u,fun j => ⟨⟨(hu j).1,by simp [isReal],by simp [isReal]⟩,(hu j).2⟩,hd,hq⟩

end ModelComparison

/-! ## Common translations and dilations, and independent rotations -/

section Affine
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional
variable {n : ℕ} {e : BareExponents n} {ρ : ℝ} {b : Space n} {u v : ℂ} {r : Bool}

private def rescale (p ρ : ℝ) (b : Space n) (f : Space n → ℂ) :=
  fun x => (ρ ^ ((n:ℝ)/p) : ℝ) * f (ρ • (x-b))

private def rotate (u : ℂ) (f : Space n → ℂ) := fun x => u * f x

private def actionC (e : BareExponents n) (ρ : ℝ) (b : Space n) (u v : ℂ) (z : CP n) : CP n :=
  (rotate u (rescale e.p ρ b z.1),rotate v (rescale e.q ρ b z.2))

private lemma rescale_unit {p : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (b : Space n)
    {f : Space n → ℂ} (hf : UnitLp volume p f) :
    UnitLp volume p (rescale p ρ b f) := by
  have hm := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) hρ.ne').comp
    (measurePreserving_sub_right (volume : Measure (Space n)) b).quasiMeasurePreserving
  have hmeas : AEStronglyMeasurable (rescale p ρ b f) volume :=
    (hf.1.1.comp_quasiMeasurePreserving hm).const_mul _
  have hh : (∫ x, ‖rescale p ρ b f x‖^p) = 1 := by
    have he := integral_abs_rpow_dilate hp hρ (fun y => ‖f y‖)
    rw [← show (∫ y, ‖f y‖^p) = 1 from hf.2]
    simp only [abs_of_nonneg (norm_nonneg _)] at he
    refine Eq.trans ?_ he
    rw [← integral_sub_right_eq_self (fun x : Space n =>
      |ρ ^ ((n:ℝ)/p) * ‖f (ρ • x)‖| ^ p) b]
    simp [rescale,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine ⟨?_,hh⟩
  rw [← integrable_norm_rpow_iff hmeas (by positivity) (by simp),ENNReal.toReal_ofReal hp.le]
  by_contra h
  exact one_ne_zero (hh.symm.trans (integral_undef h))

private lemma rotate_sphere {p : ℝ} (hp : 0 < p)
    {f : Space n → ℂ} (hf : UnitLp volume p f) (hu : ‖u‖ = 1) :
    AEMeasurable (rotate u f) volume ∧ eLpNorm (rotate u f) (ENNReal.ofReal p) volume = 1 := by
  have hm : MemLp (rotate u f) (ENNReal.ofReal p) volume := hf.1.const_mul _
  refine ⟨hm.aemeasurable,?_⟩
  have hh : eLpNorm f (ENNReal.ofReal p) volume = 1 := by
    rw [← eLpNorm_norm]
    exact (eLpNorm_eq_one_iff_memLp_integral hp hf.1.norm.aemeasurable).mpr
      ⟨hf.1.norm,by simpa [moment] using hf.2⟩
  refine (eLpNorm_congr_norm_ae ?_).trans hh
  exact .of_forall fun x => by rw [rotate,norm_mul,hu,one_mul]

private lemma rescale_dist {p : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (b : Space n) (f g : Space n → ℂ) :
    mazurDistSq volume p (rescale p ρ b f) (rescale p ρ b g) = mazurDistSq volume p f g := by
  let H := fun x => ‖mazur p (f x) - mazur p (g x)‖^2
  have hn : ‖mazur p ((ρ ^ ((n:ℝ)/p) : ℝ) : ℂ)‖^2 = ρ ^ n := by
    rw [mazur,norm_radial (half_pos hp),Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _),
      half_square (Real.rpow_nonneg hρ.le _),← Real.rpow_mul hρ.le,
      div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]
  calc
    _ = ∫ x, ρ ^ n * H (ρ • (x-b)) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [rescale,H]
      rw [mazur_mul,mazur_mul,← mul_sub,norm_mul,mul_pow,hn]
    _ = _ := by
      rw [integral_const_mul,integral_sub_right_eq_self (fun x => H (ρ • x)) b,
        Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume H ρ,
        show Module.finrank ℝ (Space n) = n by simp [Space],smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_pos hρ n).ne',one_mul]
      rfl

private lemma rotate_dist (hu : ‖u‖ = 1) (p : ℝ) (f g : Space n → ℂ) :
    mazurDistSq volume p (rotate u f) (rotate u g) = mazurDistSq volume p f g := by
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only [rotate]
  rw [mazur_mul,mazur_mul,← mul_sub,norm_mul,show mazur p u = u by simp [mazur,radial,hu],
    hu,one_mul]

private lemma action_unit {z : CP n} (hz : complexSphere e z) (hρ : 0 < ρ) (b : Space n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : complexSphere e (actionC e ρ b u v z) := by
  obtain ⟨hf,hg⟩ := unit_both hz
  have hf' := rotate_sphere e.p_pos (rescale_unit e.p_pos hρ b hf) hu
  have hg' := rotate_sphere e.q_pos (rescale_unit e.q_pos hρ b hg) hv
  exact ⟨hf'.1,hg'.1,hf'.2,hg'.2⟩

private lemma rescale_pairing {z : CP n} (hz : complexSphere e z)
    (hρ : 0 < ρ) (hb : 0 < e.β+e.γ → b = 0) :
    swFunctionalComplex e (rescale e.p ρ b z.1) (rescale e.q ρ b z.2) =
      swFunctionalComplex e z.1 z.2 := by
  obtain ⟨hf,hg⟩ := unit_both hz
  have h := split_j e hf.1 hg.1
  have h' := split_j e (rescale_unit e.p_pos hρ b hf).1 (rescale_unit e.q_pos hρ b hg).1
  have he (i j : Bool) : e.toGlobal.pairing
      (component i (rescale e.p ρ b z.1),component j (rescale e.q ρ b z.2)) =
      e.toGlobal.pairing (component i z.1,component j z.2) := by
    rw [← pairing_dilate e.toGlobal hρ (component i z.1,component j z.2),
      ← pairing_shift e.toGlobal (b := b) hb (dilatePair e.toGlobal ρ (component i z.1,component j z.2))]
    congr 1
    ext x <;> cases i <;> cases j <;> simp [shift,component,dilatePair,coord,rescale]
  apply Complex.ext
  · exact h'.1.trans ((congrArg₂ (· - ·) (he false false) (he true true)).trans h.1.symm)
  · exact h'.2.trans ((congrArg₂ (· + ·) (he false true) (he true false)).trans h.2.symm)

private lemma action_deficit {z : CP n} (hz : complexSphere e z)
    (hρ : 0 < ρ) (hb : 0 < e.β+e.γ → b = 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    quotientC e (actionC e ρ b u v z) = quotientC e z := by
  have h (f g : Space n → ℂ) :
      swFunctionalComplex e (rotate u f) (rotate v g) = u*v * swFunctionalComplex e f g := by
    unfold swFunctionalComplex
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [rotate]; ring
  dsimp only [quotientC,complexDeficit,actionC]
  rw [h,rescale_pairing hz hρ hb,norm_mul,norm_mul,hu,hv,one_mul,one_mul]

private def spinCost (e : BareExponents n) (z : CP n) (w : Pair n) (a c : ℂ) :=
  mazurDistSq volume e.p z.1 (fun x => a * (w.1 x : ℂ)) +
  mazurDistSq volume e.q z.2 (fun y => c * (w.2 y : ℂ))

private def move (e : BareExponents n) (ρ : ℝ) (b : Space n) (w : Pair n) :=
  shift b (dilatePair e.toGlobal ρ w)

private lemma change_test {p : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (b : Space n)
    (hu : ‖u‖ = 1) (a : ℂ) (F : Space n → ℝ) (f : Space n → ℂ) :
    mazurDistSq volume p (rotate u (rescale p ρ b f))
      (fun x => u*a*((ρ^((n:ℝ)/p) * F (ρ • (x-b)) : ℝ):ℂ)) =
    mazurDistSq volume p f (fun x => a * (F x : ℂ)) := by
  have he : (fun x => u*a*((ρ^((n:ℝ)/p) * F (ρ • (x-b)) : ℝ):ℂ)) =
      rotate u (rescale p ρ b (fun x => a * (F x : ℂ))) := by
    funext x
    simp only [rotate,rescale,Complex.ofReal_mul]
    ring
  rw [he,rotate_dist hu,rescale_dist hp hρ]

private lemma spin_move (hρ : 0 < ρ) (b : Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (e : BareExponents n) (z : CP n) (w : Pair n) (a c : ℂ) :
    spinCost e (actionC e ρ b u v z) (move e ρ b w) (u*a) (v*c) = spinCost e z w a c :=
  congrArg₂ (· + ·) (change_test e.p_pos hρ b hu a w.1 z.1)
    (change_test e.q_pos hρ b hv c w.2 z.2)

private lemma spin_lower (hρ : 0 < ρ) (hb : 0 < e.β+e.γ → b = 0) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (z : CP n) : distC e z ≤ distC e (actionC e ρ b u v z) := by
  apply le_csInf (complex_nonempty e _ _)
  rintro _ ⟨F,G,a,c,h,ha,hc,rfl⟩
  let H := dilatePair e.toGlobal ρ⁻¹ (shift (-b) (F,G))
  have he : e.toGlobal.extremal H :=
    extremal_dilate (inv_pos.mpr hρ) (extremal_shift (b := -b)
      (fun h' => by rw [hb h',neg_zero]) ((isBareExtremal_iff_global_extremal e F G).mp h))
  have hinv : move e ρ b H = (F,G) := by
    ext x <;> simp [move,H,shift,dilatePair,inv_smul_smul₀ hρ.ne',← mul_assoc,
      Real.inv_rpow hρ.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne']
  have h₁ : ‖u⁻¹*a‖ = 1 := by simp [hu,ha]
  have h₂ : ‖v⁻¹*c‖ = 1 := by simp [hv,hc]
  have h₃ : distC e z ≤ spinCost e z H (u⁻¹*a) (v⁻¹*c) :=
    complex_le ((isBareExtremal_iff_global_extremal e H.1 H.2).mpr he) z.1 z.2 h₁ h₂
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  rw [← spin_move hρ b hu hv,hinv,mul_inv_cancel_left₀ hu',mul_inv_cancel_left₀ hv'] at h₃
  exact h₃

private lemma near_spin {z : CP n} (hz : admissibleC e r z) (hd : 0 < distC e z)
    {a : ℝ} (ha : 1 < a) :
    ∃ (w : Pair n) (u v : ℂ), e.toGlobal.extremal w ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (r = true → u.im = 0 ∧ v.im = 0) ∧ spinCost e z w u v ≤ a * distC e z := by
  have hh := lt_mul_of_one_lt_left hd ha
  cases r
  · obtain ⟨_,⟨F,G,u,v,h,hu,hv,rfl⟩,hl⟩ :=
      exists_lt_of_csInf_lt (complex_nonempty e z.1 z.2) hh
    exact ⟨(F,G),u,v,(isBareExtremal_iff_global_extremal e F G).mp h,hu,hv,by simp,hl.le⟩
  · let f := fun x => (z.1 x).re
    let g := fun x => (z.2 x).re
    have hf : z.1 = embed f := by
      funext x
      exact Complex.ext rfl (hz.2.1 rfl x)
    have hg : z.2 = embed g := by
      funext x
      exact Complex.ext rfl (hz.2.2 rfl x)
    have hu : e.toGlobal.unitPair (f,g) := by
      refine (unitPair_iff_eLpNorm_eq_one e _ _).mpr ⟨?_,?_,?_,?_⟩
      · exact Complex.continuous_re.measurable.comp_aemeasurable hz.1.1
      · exact Complex.continuous_re.measurable.comp_aemeasurable hz.1.2.1
      · rw [← embed_norm,← hf]; exact hz.1.2.2.1
      · rw [← embed_norm,← hg]; exact hz.1.2.2.2
    have he : distC e z = signedRealMazurDistSq e f g := by
      rw [distC,hf,hg,complex_eq_signed hu]
    rw [he] at hh
    obtain ⟨_,⟨F,G,u,v,h,hu,hv,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (nonempty_signed e f g) hh
    have hn {s : ℝ} (hs : s ∈ ({-1,1} : Set ℝ)) : ‖(s : ℂ)‖ = 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hs
      rcases hs with rfl|rfl <;> simp
    refine ⟨(F,G),u,v,(isBareExtremal_iff_global_extremal e F G).mp h,hn hu,hn hv,
      fun _ => ⟨rfl,rfl⟩,?_⟩
    rw [he,spinCost,hf,hg]
    unfold mazurDistSq embed
    simp_rw [← Complex.ofReal_mul,mazur_real,← Complex.ofReal_sub,Complex.norm_real]
    exact hl.le

private lemma normalize_C_near {F : Pair n} (hF : e.toGlobal.extremal F)
    {z : CP n} (hz : admissibleC e r z) (hd : 0 < distC e z) {a : ℝ} (ha : 1 < a) :
    ∃ w : CP n, admissibleC e r w ∧ quotientC e w = quotientC e z ∧
      distC e z ≤ distC e w ∧ complexCost e w F ≤ a * distC e z := by
  obtain ⟨G,u,v,hG,hu,hv,hr,hl⟩ := near_spin hz hd ha
  obtain ⟨ρ,hρ,b,hb,h₁,h₂⟩ := all_orbit e.toGlobal hG hF
  let w := actionC e ρ b u⁻¹ v⁻¹ z
  have hu' : ‖u⁻¹‖ = 1 := by simp [hu]
  have hv' : ‖v⁻¹‖ = 1 := by simp [hv]
  refine ⟨w,⟨action_unit hz.1 hρ b hu' hv',?_,?_⟩,action_deficit hz.1 hρ hb hu' hv',
    spin_lower hρ hb hu' hv' z,?_⟩
  · intro h x
    simp [w,actionC,rotate,rescale,Complex.inv_im,(hr h).1,hz.2.1 h]
  · intro h x
    simp [w,actionC,rotate,rescale,Complex.inv_im,(hr h).2,hz.2.2 h]
  · have he : complexCost e w F = complexCost e w (move e ρ b G) := by
      apply congrArg₂ (· + ·)
      · exact integral_congr_ae (h₁.mono fun x hx => by
          simp [embed,move,shift,dilatePair,hx])
      · exact integral_congr_ae (h₂.mono fun x hx => by
          simp [embed,move,shift,dilatePair,hx])
    have hs := spin_move hρ b hu' hv' e z G u v
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))] at hs
    simp only [spinCost,one_mul] at hs
    exact (he.trans hs).trans_le hl

private lemma normalize_C_limit {k : Bool} (D : DisplacementLaw e.toGlobal (Space n)) {L : ℝ}
    (h : SequenceAt (admissibleC e k) (quotientC e) (distC e) L) :
    ∃ (z : ℕ → CP n) (ε : ℕ → ℝ), (∀ i, admissibleC e k (z i)) ∧
      (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ i, complexCost e (z i) D.F = ε i ^ 2) ∧
      Tendsto (fun i => distC e (z i) / ε i ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun i => quotientC e (z i) / ε i ^ 2) atTop (𝓝 L) := by
  obtain ⟨w,hw,hd,hq⟩ := h
  let a : ℕ → ℝ := fun i => 1 + 1 / ((i:ℝ) + 1)
  have ha : ∀ i, 1 < a i := fun i => lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto a atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
  choose z hz hdef hwz hc using fun i => normalize_C_near D.ext (hw i).1 (hw i).2 (ha i)
  let ε := fun i => Real.sqrt (complexCost e (z i) D.F)
  have hd' := fun i => (hwz i).trans (complex_glb D.ext (z i))
  have hp := fun i => (hw i).2.trans_le (hd' i)
  have he : ∀ i, 0 < ε i := fun i => Real.sqrt_pos.mpr (hp i)
  have heq : ∀ i, complexCost e (z i) D.F = ε i ^ 2 :=
    fun i => (Real.sq_sqrt (hp i).le).symm
  have hε : Tendsto ε atTop (𝓝 0) := by
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le hd
      (show Tendsto (fun i => a i * distC e (w i)) atTop (𝓝 0) by simpa using hl.mul hd)
      hd' hc
    simpa only [Real.sqrt_zero] using ht.sqrt
  have hrat : Tendsto (fun i => distC e (w i) / ε i ^ 2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun i => (a i)⁻¹) atTop (𝓝 1) by simpa using hl.inv₀ one_ne_zero)
      tendsto_const_nhds (fun i => ?_) (fun i => ?_)
    · rw [← heq, le_div_iff₀ (hp i), inv_mul_le_iff₀ (zero_lt_one.trans (ha i))]
      exact hc i
    · rw [← heq, div_le_one (hp i)]
      exact hd' i
  refine ⟨z,ε,hz,he,hε,heq,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hrat tendsto_const_nhds
      (fun i => div_le_div_of_nonneg_right (hwz i) (sq_nonneg _)) (fun i => ?_)
    rw [← heq, div_le_one (hp i)]
    exact complex_glb D.ext _
  · have ht := hq.mul hrat
    rw [mul_one] at ht
    exact ht.congr fun i => by rw [hdef, div_mul_div_cancel₀ (hw i).2.ne']

private lemma spectral_complex_lower {S : CenteredSolution e.toGlobal} {f g : Space n → ℝ}
    (h : IsBareExtremal e f g) (hN : IsCenteredNormalization e S.U S.V f g)
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hL : Law e S f g)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    {L : ℝ} {k : Bool} (hseq : SequenceAt (admissibleC e k) (quotientC e) (distC e) L) :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
    let σ := ‖(S.fullOp†).comp N.subtypeL‖
    let l := lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q))
    let d := min (kappaSigned e.p) (kappaSigned e.q)
    let c := (1 - √((e.p-1)*(e.q-1))) / 2
    (if k then min d l else min (min d l) c) ≤ L := by
  have hm := model_apply h hN hv hL (relaxedModel e k L) (by
    intro D R hac _ hF hm
    obtain ⟨z,ε,hz,he,hε,hc,hd,hq⟩ := normalize_C_limit D hseq
    exact extract_model R hac (tangent_of_modes S hF hm R) hz he hε hc hd hq)
  exact model_spectral (S := S) hv hm

end Affine

/-! ## The normal singular value is nonzero

The physical kernel is unbounded near the diagonal of every positive
measure set on which the profiles and the radii are bounded. Test both
slots on a small common set. A finite rank representation bounds the
mean interaction there, while the kernel makes it arbitrarily large.
-/

section InfiniteRank
open ContinuousLinearMap TopologicalSpace

variable {n : ℕ} {e : BareExponents n} {μ ν : Measure (Space n)}

/-- Vanishing after deletion would force a finite sum of products. -/
private lemma finite_interaction (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (K : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ K]
    (h : ‖(C†).comp Kᗮ.subtypeL‖ = 0) :
    ∃ (d : ℕ) (u : Fin d → Lp ℝ 2 μ) (v : Fin d → Lp ℝ 2 ν),
      ∀ f g, ⟪f,C g⟫ = ∑ i, ⟪f,u i⟫ * ⟪g,v i⟫ := by
  have hm (g : Lp ℝ 2 ν) : C g ∈ K := by
    rw [← K.orthogonal_orthogonal]
    refine (Submodule.mem_orthogonal _ _).mpr ?_
    intro x hx
    have hx' : (C†) x = 0 := by
      have hh := ((C†).comp Kᗮ.subtypeL).le_opNorm (⟨x,hx⟩ : Kᗮ)
      rw [h,zero_mul] at hh
      exact norm_le_zero_iff.mp (show ‖(C†) x‖ ≤ 0 from hh)
    rw [← adjoint_inner_left,hx',inner_zero_left]
  let b := stdOrthonormalBasis ℝ K
  let u := fun i => (b i : Lp ℝ 2 μ)
  refine ⟨Module.finrank ℝ K,u,fun i => (C†) (u i),?_⟩
  intro f g
  have he : ∑ i, ⟪u i,C g⟫ • u i = C g := by
    have hb := congrArg K.subtype (b.sum_repr' ⟨C g,hm g⟩)
    rw [map_sum] at hb
    simp only [map_smul] at hb
    exact hb
  calc
    _ = ⟪f,∑ i, ⟪u i,C g⟫ • u i⟫ := congrArg (fun z => ⟪f,z⟫) he.symm
    _ = _ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right,adjoint_inner_right,real_inner_comm (C g),mul_comm]

private def mark (μ : Measure (Space n)) [IsFiniteMeasure μ] {A : Set (Space n)} (hA : MeasurableSet A) :=
  indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ)

private lemma mark_test [IsFiniteMeasure μ] {A : Set (Space n)} (hA : MeasurableSet A)
    {M : ℝ} (f : Lp ℝ 2 μ) (hf : ∀ x ∈ A, ‖f x‖ ≤ M) :
    |⟪mark μ hA,f⟫| ≤ M * μ.real A := by
  rw [mark,L2.inner_indicatorConstLp_one,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A) hf

private lemma finite_test [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) {d : ℕ}
    (u : Fin d → Lp ℝ 2 μ) (v : Fin d → Lp ℝ 2 ν)
    (h : ∀ f g, ⟪f,C g⟫ = ∑ i, ⟪f,u i⟫ * ⟪g,v i⟫)
    {A : Set (Space n)} (hA : MeasurableSet A) {M : ℝ}
    (hu : ∀ i, ∀ x ∈ A, ‖u i x‖ ≤ M) (hv : ∀ i, ∀ x ∈ A, ‖v i x‖ ≤ M) :
    ⟪mark μ hA,C (mark ν hA)⟫ ≤ μ.real A * (ν.real A * (d * M^2)) := by
  rw [h]
  calc
    _ ≤ ∑ _i : Fin d, (M * μ.real A) * (M * ν.real A) := by
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      have h₁ := mark_test hA (u i) (hu i)
      have h₂ := mark_test hA (v i) (hv i)
      exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

variable (S : CenteredSolution e.toGlobal)

private lemma diagonal_test [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    {A : Set (Space n)} (hA : MeasurableSet A) {R : ℝ}
    (h : ∀ x ∈ A, x ≠ 0 → ∀ y ∈ A, y ≠ 0 → x ≠ y → R ≤ S.fullKernel x y) :
    S.probU.real A * (S.probV.real A * R) ≤
      ⟪mark S.probU hA,S.fullOp (mark S.probV hA)⟫ := by
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  let g := mark S.probV hA
  have hg : ⇑g =ᵐ[S.probV] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [mark,L2.inner_indicatorConstLp_one,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on_ae (integrable_const _)
    (integrableOn_Lp_of_measure_ne_top (S.fullOp g) (by norm_num) (measure_ne_top _ _)) hA ?_
  filter_upwards [S.fullOp_represents g,S.probU.ae_ne 0] with x hx hx'
  intro hxA
  have he : (fun y => S.fullKernel x y * g y) =ᵐ[S.probV] A.indicator (S.fullKernel x) := by
    filter_upwards [hg] with y hy
    by_cases hyA : y ∈ A <;> simp [hy,hyA]
  have hi := (integrable_indicator_iff hA).mp (hx.1.congr he)
  rw [hx.2,integral_congr_ae he,integral_indicator hA,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on_ae (integrable_const _) hi hA ?_
  filter_upwards [S.probV.ae_ne 0,S.probV.ae_ne x] with y hy hy'
  exact fun hyA => h x hxA hx' y hyA hy (Ne.symm hy')

private lemma bounded_patch [IsProbabilityMeasure S.probV] {d : ℕ}
    (u : Fin d → Lp ℝ 2 S.probU) (v : Fin d → Lp ℝ 2 S.probV) :
    ∃ (M : ℝ) (A : Set (Space n)), 0 < M ∧ MeasurableSet A ∧ 0 < S.probV A ∧
      ∀ x ∈ A, ‖x‖ ≤ M ∧ S.U x ≤ M ∧ S.V x ≤ M ∧
        ∀ i, ‖u i x‖ ≤ M ∧ ‖v i x‖ ≤ M := by
  let B := fun k : ℕ => {x : Space n | ‖x‖ ≤ k+1} ∩ {x | S.U x ≤ k+1} ∩
    {x | S.V x ≤ k+1} ∩ ⋂ i, {x | ‖u i x‖ ≤ k+1} ∩ {x | ‖v i x‖ ≤ k+1}
  have hB : ⋃ k, B k = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨b,hb⟩ := (Set.finite_range (fun i => max ‖u i x‖ ‖v i x‖)).bddAbove
    obtain ⟨k,hk⟩ := exists_nat_gt (max (max ‖x‖ (S.U x)) (max (S.V x) b))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
    obtain ⟨hx,hu⟩ := max_lt_iff.mp h₁
    obtain ⟨hv,hb'⟩ := max_lt_iff.mp h₂
    refine mem_iUnion.mpr ⟨k,⟨⟨?_,?_⟩,?_⟩,mem_iInter.mpr fun i => ?_⟩
    · exact hx.le.trans (le_add_of_nonneg_right zero_le_one)
    · exact hu.le.trans (le_add_of_nonneg_right zero_le_one)
    · exact hv.le.trans (le_add_of_nonneg_right zero_le_one)
    · exact max_le_iff.mp ((hb (mem_range_self i)).trans
        (hb'.le.trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨k,hk⟩ := exists_pos_measure_of_cover hB (show S.probV ≠ 0 from NeZero.ne _)
  refine ⟨(k:ℝ)+1,B k,by positivity,?_,hk,fun x hx =>
    ⟨hx.1.1.1,hx.1.1.2,hx.1.2,mem_iInter.mp hx.2⟩⟩
  exact (((measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le S.regU.meas measurable_const)).inter
    (measurableSet_le S.regV.meas measurable_const)).inter (MeasurableSet.iInter fun i =>
      (measurableSet_le (Lp.stronglyMeasurable (u i)).measurable.norm measurable_const).inter
        (measurableSet_le (Lp.stronglyMeasurable (v i)).measurable.norm measurable_const))

private lemma small_patch {A : Set (Space n)} (hA : MeasurableSet A) (ha : 0 < ν A)
    {r : ℝ} (hr : 0 < r) :
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < ν B ∧ ∀ x ∈ B, ∀ y ∈ B, ‖x-y‖ < r := by
  let B := fun k => A ∩ ball (denseSeq (Space n) k) (r/2)
  have hcov : A ⊆ ⋃ k, B k := by
    intro x hx
    obtain ⟨k,hk⟩ := (denseRange_denseSeq (Space n)).exists_dist_lt x (half_pos hr)
    exact mem_iUnion.mpr ⟨k,hx,hk⟩
  have hp : ∃ k, 0 < ν (B k) := by
    by_contra! h
    exact ha.not_ge ((measure_mono hcov).trans_eq
      (measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h k)))
  obtain ⟨k,hk⟩ := hp
  refine ⟨B k,inter_subset_left,hA.inter measurableSet_ball,hk,?_⟩
  intro x hx y hy
  rw [← dist_eq_norm,← add_halves r]
  exact (dist_triangle_right x y _).trans_lt (add_lt_add (mem_ball.mp hx.2) (mem_ball.mp hy.2))

private lemma kernel_growth {M R : ℝ} (hm : 0 < M) (hr : 0 < R) :
    ∃ r > (0:ℝ), ∀ x y : Space n, x ≠ 0 → y ≠ 0 → x ≠ y →
      ‖x‖ ≤ M → ‖y‖ ≤ M → S.U x ≤ M → S.V y ≤ M → ‖x-y‖ < r → R ≤ S.fullKernel x y := by
  let c := M ^ (-e.β) * M ^ (-e.γ)
  have hc : 0 < c := by dsimp [c]; positivity
  let t := R * (M*M) / (S.mass*c)
  have ht : 0 < t := div_pos (mul_pos hr (mul_pos hm hm)) (mul_pos S.mass_pos hc)
  let r := t ^ (-S.l)⁻¹
  have hr' : r ^ (-S.l) = t := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le,inv_mul_cancel₀ (neg_ne_zero.mpr S.l_pos.ne'),Real.rpow_one]
  refine ⟨r,Real.rpow_pos_of_pos ht _,?_⟩
  intro x y hx hy hxy h₁ h₂ hu hv h
  have ha := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) h₁ (neg_nonpos.mpr e.hβ)
  have hb := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) h₂ (neg_nonpos.mpr e.hγ)
  have hd := Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy) h.le (neg_nonpos.mpr S.l_pos.le)
  rw [hr'] at hd
  have hl : c*t ≤ ‖x‖^(-e.β) * ‖x-y‖^(-S.l) * ‖y‖^(-e.γ) := by
    rw [mul_right_comm _ _ (‖y‖^(-e.γ))]
    exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hd ht.le (by positivity)
  unfold CenteredSolution.fullKernel MovingPlanes.conditionalKernel OddReflection.riesz
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (S.regU.pos x hx) (S.regV.pos y hy))]
  calc
    _ ≤ R * (M*M) := mul_le_mul_of_nonneg_left
      (mul_le_mul hu hv (S.regV.pos y hy).le hm.le) hr.le
    _ = S.mass * (c*t) := by
      dsimp only [t]
      rw [← mul_assoc S.mass c,mul_comm (S.mass*c),div_mul_cancel₀ _ (mul_pos S.mass_pos hc).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hl S.mass_pos.le

private lemma normal_pos [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV]
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u →
      e.P * e.Q * ‖(S.fullOp†) u‖^2 ≤ ‖u‖^2) :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
    0 < ‖(S.fullOp†).comp N.subtypeL‖ := by
  intro N
  have hdim : 0 < Module.finrank ℝ S.linKer := by
    rw [fullKernelRank S hv]; split <;> omega
  have : FiniteDimensional ℝ S.linKer := Module.finite_of_finrank_pos hdim
  by_contra! h
  obtain ⟨d,u,v,he⟩ := finite_interaction S.fullOp
    ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)
    (le_antisymm h (norm_nonneg ((S.fullOp†).comp N.subtypeL)))
  obtain ⟨M,A,hm,hA,ha,hg⟩ := bounded_patch S u v
  obtain ⟨r,hr,hR⟩ := kernel_growth S hm (show 0 < (d:ℝ)*M^2+1 by positivity)
  obtain ⟨B,hb,hB,hp,hd⟩ := small_patch hA ha hr
  have hu := finite_test S.fullOp u v he hB
    (fun i x hx => ((hg x (hb hx)).2.2.2 i).1) (fun i x hx => ((hg x (hb hx)).2.2.2 i).2)
  have hl := diagonal_test S hB (R := (d:ℝ)*M^2+1) (by
    intro x hx hx' y hy hy' hxy
    exact hR x y hx' hy' hxy (hg x (hb hx)).1 (hg y (hb hy)).1
      (hg x (hb hx)).2.1 (hg y (hb hy)).2.2.1 (hd x hx y hy))
  have hν : 0 < S.probV.real B := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hμ : 0 < S.probU.real B := ENNReal.toReal_pos
    (fun h => hp.ne' (S.probV_ac (S.volume_ac_probU h))) (measure_ne_top _ _)
  exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_one _) hν) hμ).not_ge (hl.trans hu)

end InfiniteRank

/-! ## Bare spectral theorem -/

/-- The operator and the gap are constructed on physical energy measures.
No symmetry or boundedness restriction is placed on the L² test functions.
The critical left space parametrizes the coupled kernel by the graph
`h ↦ (h, P C† h)`. The norm defining σ deletes this entire space. -/
private lemma strict_spectrum {n : ℕ} (e : BareExponents n) :
    ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) := by
  obtain ⟨S, F, G, hsys, hext, hnorm, hv, _⟩ := existsLaw e
  have := S.probU_prob
  have := S.probV_prob
  obtain ⟨hgap, hatt⟩ := normal_spectrum S hv
  refine ⟨S.U, S.V, F, G, hsys, hext, hnorm, S.probU, S.probV, ?_, S.probU_prob,
    S.probV_prob, S.fullOp, Lp.const 2 S.probU (1 : ℝ), Lp.const 2 S.probV (1 : ℝ),
    S.linKer, fullOp_bare_ae S, fullCompact S, Lp.coeFn_const 2 S.probU (1 : ℝ),
    Lp.coeFn_const 2 S.probV (1 : ℝ), full_row S, full_col S, hv,
    fun _ => S.mem_linKer_iff, fullKernelRank S hv, ?_⟩
  · dsimp only
    rw [← mass_eq_integral S]
    exact ⟨S.probU_eq_withDensity, S.probV_eq_withDensity⟩
  · intro N σ c₀
    have hs := normal_pos S hv
    exact ⟨hs,
      Real.lt_sqrt_of_sq_lt hgap, critical_lt_one e, hatt hs⟩

/-! ## Recovery with prescribed first-order behaviour in both slots -/

section RecoverDirections
open HlsLean.TwoSlot HlsLean.TwoSlot.Physical HlsLean.SmoothDependence
  HlsLean.LiebExistence HlsLean.Unconditional HlsLean.BareBridge
variable {n : ℕ} {e : BareExponents n} {D : DisplacementLaw e.toGlobal (Space n)}

private def pathTest (e : BareExponents n) (T : Pair n → Prop) (D d : Pair n → ℝ) (F G : Space n → ℝ)
    {μ ν : Measure (Space n)} (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν) (l : ℝ) : Prop :=
  ∃ (z : ℕ → Pair n) (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (v : ℕ → Lp ℝ 2 ν),
    (∀ j, T (z j) ∧ (∀ᵐ x, 0 ≤ (z j).1 x) ∧ (∀ᵐ x, 0 ≤ (z j).2 x)) ∧
    (∀ j, 0 < d (z j)) ∧
    Tendsto (fun j => d (z j)) atTop (𝓝 0) ∧
    Tendsto (fun j => D (z j) / d (z j)) atTop (𝓝 l) ∧
    (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ j, (∀ᵐ i, u j i = ((z j).1 i / F i) ^ (e.p / 2) - 1) ∧
      (∀ᵐ i, v j i = ((z j).2 i / G i) ^ (e.q / 2) - 1)) ∧
    Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W) ∧
    Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 Z) ∧
    Tendsto (fun j => d (z j) / ε j^2) atTop (𝓝 (‖W‖^2 + ‖Z‖^2))

private def pathAt (e : BareExponents n) (F G : Space n → ℝ)
    {μ ν : Measure (Space n)} (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν) (l : ℝ) :=
  pathTest e (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
    (fun z => bareMazurDistSq e z.1 z.2) F G W Z l

private lemma velocity_path (R : Regular D) {F G : Space n → ℝ}
    (hf : F =ᵐ[volume] D.F.1) (hg : G =ᵐ[volume] D.F.2)
    (W : Lp ℝ 2 D.μ) (Z : Lp ℝ 2 D.ν)
    (hW : meanZero W) (hZ : meanZero Z) (hnW : ‖W‖ < 1/2) (hnZ : ‖Z‖ < 1/2)
    (ho : ∀ A, A = (e.P * e.Q) • D.C ((D.C†) A) →
      ⟪W,A⟫ + (e.q * e.Q / e.p) * ⟪Z,(D.C†) A⟫ = 0)
    (hm : 0 < ‖W‖^2 + ‖Z‖^2) :
    pathAt e F G W Z
      ((dq e.p * ‖W‖ ^ 2 + dq e.q * ‖Z‖ ^ 2 - 4 / (e.p * e.q) * ⟪W,D.C Z⟫) /
        (‖W‖^2 + ‖Z‖^2)) := by
  obtain ⟨z, ε, u,v,hz,he,he',hε,huv,hu,hv,hc,hq⟩ := recover_velocity R W Z hW hZ hnW hnZ
  obtain ⟨φ,hφ,hd⟩ := normal_distance R hz he he' hε huv hu hv hc ho
  have ht := hφ.tendsto_atTop
  have hd' : Tendsto (fun j => distanceSq e.toGlobal (z (φ j))) atTop (𝓝 0) := by
    have h := hd.mul ((hε.comp ht).pow 2)
    rw [zero_pow two_ne_zero,mul_zero] at h
    exact h.congr fun j => div_mul_cancel₀ _ (sq_pos_of_pos (he _)).ne'
  have hq' := (hq.comp ht).div hd hm.ne'
  have hrat : Tendsto (fun j => deficit e.toGlobal (z (φ j)) / distanceSq e.toGlobal (z (φ j))) atTop
      (𝓝 ((dq e.p * ‖W‖ ^ 2 + dq e.q * ‖Z‖ ^ 2 - 4 / (e.p * e.q) * ⟪W,D.C Z⟫) /
        (‖W‖^2 + ‖Z‖^2))) := by
    refine hq'.congr fun j => ?_
    exact div_div_div_cancel_right₀ (sq_pos_of_pos (he (φ j))).ne' _ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (lt_mem_nhds hm))
  let ψ := fun j => φ (j+N)
  have ht' : Tendsto ψ atTop atTop := ht.comp (tendsto_add_atTop_nat N)
  unfold pathAt pathTest
  simp only [bareMazurDistSq_eq_smooth,bianchiEgnellDeficit_eq_smooth]
  refine ⟨z ∘ ψ,ε ∘ ψ,u ∘ ψ,v ∘ ψ,?_,?_,hd'.comp (tendsto_add_atTop_nat N),
    hrat.comp (tendsto_add_atTop_nat N),fun j => he _,hε.comp ht',?_,hu.comp ht',hv.comp ht',
    hd.comp (tendsto_add_atTop_nat N)⟩
  · intro j
    exact ⟨(unitPair_iff_eLpNorm_eq_one e _ _).mp (hz _).1,
      (hz _).2.mono fun _ h => h.1,(hz _).2.mono fun _ h => h.2⟩
  · intro j
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (he _))).mp (hN _ (Nat.le_add_left N j))
  · intro j
    constructor
    · filter_upwards [hf,(huv (ψ j)).1] with i h₁ h₂
      rw [h₁]; exact h₂
    · filter_upwards [hg,(huv (ψ j)).2] with i h₁ h₂
      rw [h₁]; exact h₂

private def observedPath (e : BareExponents n) (f g : Space n → ℝ) (μ ν : Measure (Space n))
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν), meanZero W → meanZero Z → ‖W‖ < 1/2 → ‖Z‖ < 1/2 →
    (∀ A, A = (e.P * e.Q) • C ((C†) A) →
      ⟪W,A⟫ + (e.q * e.Q / e.p) * ⟪Z,(C†) A⟫ = 0) →
    0 < ‖W‖^2 + ‖Z‖^2 →
    pathAt e f g W Z
      ((dq e.p * ‖W‖ ^ 2 + dq e.q * ‖Z‖ ^ 2 - 4 / (e.p * e.q) * ⟪W,C Z⟫) /
        (‖W‖^2 + ‖Z‖^2))

private def eigenTest (e : BareExponents n) (T : Pair n → Prop) (D d : Pair n → ℝ) (F G : Space n → ℝ)
    {μ ν : Measure (Space n)} (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (N : Submodule ℝ (Lp ℝ 2 μ)) (σ lam : ℝ) : Prop :=
  ∃ (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) (s t : ℝ),
    x ∈ N ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ C y = σ • x ∧ (C†) x = σ • y ∧
    0 < s^2+t^2 ∧ block (dq e.p) (dq e.q) (2*σ/(e.p*e.q)) s t = lam*(s^2+t^2) ∧
    pathTest e T D d F G (s • x) (t • y) lam

private def eigenPath (e : BareExponents n) (F G : Space n → ℝ)
    {μ ν : Measure (Space n)} (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (N : Submodule ℝ (Lp ℝ 2 μ)) (σ lam : ℝ) :=
  eigenTest e (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
    (fun z => bareMazurDistSq e z.1 z.2) F G C N σ lam

private lemma spectral_path {S : CenteredSolution e.toGlobal} {f g : Space n → ℝ}
    (h : IsBareExtremal e f g) (hN : IsCenteredNormalization e S.U S.V f g)
    (hv : ∀ u : Lp ℝ 2 S.probU, meanZero u → e.P * e.Q * ‖(S.fullOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hL : Law e S f g)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
    let σ := ‖(S.fullOp†).comp N.subtypeL‖
    0 < σ → eigenPath e f g S.fullOp N σ
      (lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q))) := by
  intro N σ hσ
  have hobs := model_apply h hN hv hL (observedPath e f g) (by
    intro D R _ _ hF _
    have := S.neZero
    have hn := hN.2
    rw [← mass_eq_integral S] at hn
    refine velocity_path R ?_ ?_
    · rw [hF]
      filter_upwards [hn, volume.ae_ne (0 : Space n)] with x hx hx'
      exact hx.1.trans (by simp only [TwoSlot.Physical.profile, abs_of_pos (S.regU.pos x hx')]; rfl)
    · rw [hF]
      filter_upwards [hn, volume.ae_ne (0 : Space n)] with x hx hx'
      exact hx.2.trans (by simp only [TwoSlot.Physical.profile, abs_of_pos (S.regV.pos x hx')]; rfl))
  obtain ⟨x,hx,hn,hn',he⟩ := (normal_spectrum S hv).2 hσ
  obtain ⟨y,hy,hy',hadj,ho⟩ := normal_vectors e (full_row S) (K := S.linKer) (σ := σ) hσ hx hn' he
  obtain ⟨s,t,hs,ht,hm,hb⟩ := block_vector (dq e.p) (dq e.q) (2*σ/(e.p*e.q))
    (div_pos (mul_pos two_pos hσ) (mul_pos e.p_pos e.q_pos))
  have hs' : ‖s • x‖ = |s| := by rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
  have ht' : ‖t • y‖ = |t| := by rw [norm_smul,hy,mul_one,Real.norm_eq_abs]
  have hu := ho s t
  have hseq := hobs (s • x) (t • y)
    ((inner_const_one _).symm.trans hu.1) ((inner_const_one _).symm.trans hu.2.1)
    (hs'.trans_lt hs) (ht'.trans_lt ht) (by
      intro A ha
      have heq := hu.2.2 A (S.mem_linKer_iff.mpr ha)
      rw [← graph_id, mul_assoc, ← mul_add] at heq
      exact (mul_eq_zero.mp heq).resolve_left (add_pos e.P_pos zero_lt_one).ne')
    (by rwa [hs',ht',sq_abs,sq_abs])
  rw [map_smul,hy',real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,hs',ht',sq_abs,sq_abs] at hseq
  have hid : dq e.p * s ^ 2 + dq e.q * t ^ 2 - 4 / (e.p * e.q) * (s * (t * (σ * 1 ^ 2))) =
      block (dq e.p) (dq e.q) (2*σ/(e.p*e.q)) s t := by unfold block; ring
  rw [hid,hb,mul_div_cancel_right₀ _ hm.ne'] at hseq
  exact ⟨x,y,s,t,hx,hn,hy,hy',hadj,hm,hb,hseq⟩

private lemma path_upper {F G : Space n → ℝ} {μ ν : Measure (Space n)}
    {C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {N : Submodule ℝ (Lp ℝ 2 μ)} {σ l : ℝ}
    (h : eigenPath e F G C N σ l) : cn e ≤ l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,z,_,_,_,hz,hd,hlim,hq,_⟩ := h
  exact compare_sequence (U := fun z => realSphere e z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x)
    (D := fun z => bianchiEgnellDeficit e z.1 z.2) (d := fun z => bareMazurDistSq e z.1 z.2)
    (positive_local_exact_nonneg e).2.2.2.1 ⟨z,fun j => ⟨hz j,hd j⟩,hlim,hq⟩

end RecoverDirections

private def withPath {n : ℕ} (e : BareExponents n) (T : Pair n → Prop) (D d : Pair n → ℝ)
    (P : ℝ → Prop) : Prop :=
    ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2*(e.p-1)/e.p^2
          let dr := 2*(e.q-1)/e.q^2
          let lam := (dp + dr - √((dp-dr)^2 + 16*σ^2/(e.p^2*e.q^2)))/2
          0 < lam ∧ eigenTest e T D d F G C N σ lam ∧ P lam

private lemma all_identified {n : ℕ} (e : BareExponents n) :
    withPath e (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
      (fun z => bareMazurDistSq e z.1 z.2) (fun l =>
      cn e = min (min (kappa e.p) (kappa e.q)) l ∧
      cr e = min (min (kappaSigned e.p) (kappaSigned e.q)) l ∧
      cc e = min (min (min (kappaSigned e.p) (kappaSigned e.q)) l) ((1-√((e.p-1)*(e.q-1)))/2)) := by
  have hp₁ := (positive_local_exact_nonneg e).2
  have hr := (positive_local_exact_real e).2
  have hx := (positive_local_exact_complex e).2
  have hn := bare_positive_seq (b := e) (L := cn e) hp₁.2.2.2
  have h₁ : cc e ≤ cr e := compare_sequence (U := complexSphere e)
    (D := fun z => complexDeficit e z.1 z.2) (d := fun z => complexMazurDistSq e z.1 z.2)
    hx.2.2.2.1 (pass_real (e := e) hr.2.2.2)
  have h₂ : cr e ≤ cn e := compare_sequence (U := realSphere e)
    (D := fun z => bianchiEgnellDeficit e z.1 z.2)
    (d := fun z => signedRealMazurDistSq e z.1 z.2) hr.2.2.1 (pass_nonneg hn).2
  obtain ⟨S, F, G, hsys, hext, hnorm, hv, hL⟩ := existsLaw e
  have := S.probU_prob
  have := S.probV_prob
  obtain ⟨hgap, hatt⟩ := normal_spectrum S hv
  refine ⟨S.U, S.V, F, G, hsys, hext, hnorm, S.probU, S.probV, ?_, S.probU_prob,
    S.probV_prob, S.fullOp, Lp.const 2 S.probU (1 : ℝ), Lp.const 2 S.probV (1 : ℝ),
    S.linKer, fullOp_bare_ae S, fullCompact S, Lp.coeFn_const 2 S.probU (1 : ℝ),
    Lp.coeFn_const 2 S.probV (1 : ℝ), full_row S, full_col S, hv,
    fun _ => S.mem_linKer_iff, (fullKernelData S hv).1, ?_⟩
  · dsimp only
    rw [← mass_eq_integral S]
    exact ⟨S.probU_eq_withDensity, S.probV_eq_withDensity⟩
  · intro N σ c₀
    have hσ : 0 < σ := normal_pos S hv
    refine ⟨hσ,Real.lt_sqrt_of_sq_lt hgap,critical_lt_one e,hatt hσ,?_⟩
    intro dp dr l
    obtain ⟨hp,hformula⟩ := Stability.normal_spectral e.hp e.hq hgap
    change lowerRoot (dq e.p) (dq e.q) (2*σ/(e.p*e.q)) = l at hformula
    have hpath : eigenPath e F G S.fullOp N σ l := by
      rw [← hformula]
      exact spectral_path hext hnorm hv hL hσ
    have hcl := path_upper hpath
    have hlr := spectral_complex_lower hext hnorm hv hL (seq_real e)
    have hlc := spectral_complex_lower hext hnorm hv hL (seq_complex e)
    have hln := spectral_lower hext hnorm hv hL hn
    refine ⟨hp.trans_eq hformula,hpath,le_antisymm (le_min hp₁.2.1 hcl) ?_,
      le_antisymm (le_min hr.2.1 (h₂.trans hcl)) ?_,
      le_antisymm (le_min (le_min hx.2.1 (h₁.trans (h₂.trans hcl))) hx.2.2.1) ?_⟩
    · rw [← hformula]; exact hln
    · rw [← hformula]; exact hlr
    · rw [← hformula]; exact hlc

private def respects_nonneg {n : ℕ} (e : BareExponents n) (T : Pair n → Prop) (D d : Pair n → ℝ) :=
  ∀ z, realSphere e z → (∀ᵐ x, 0 ≤ z.1 x) → (∀ᵐ y, 0 ≤ z.2 y) →
    T z ∧ D z = bianchiEgnellDeficit e z.1 z.2 ∧ d z = bareMazurDistSq e z.1 z.2

private lemma respects_signed {n : ℕ} (e : BareExponents n) :
    respects_nonneg e (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
      (fun z => signedRealMazurDistSq e z.1 z.2) := by
  intro z hu hf hg
  refine ⟨hu,rfl,?_⟩
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  exact signed_nonneg (e := e) ⟨(unitPair_iff_eLpNorm_eq_one e _ _).mpr hu,hf.and hg⟩

private lemma respects_complex {n : ℕ} (e : BareExponents n) :
    respects_nonneg e (fun z => complexSphere e (embed z.1,embed z.2))
      (fun z => complexDeficit e (embed z.1) (embed z.2))
      (fun z => complexMazurDistSq e (embed z.1) (embed z.2)) := by
  intro z hu hf hg
  have h := (unitPair_iff_eLpNorm_eq_one e z.1 z.2).mpr hu
  exact ⟨⟨(embed_mem h.1).1.aemeasurable,(embed_mem h.2.1).1.aemeasurable,
    embed_norm.trans hu.2.2.1,embed_norm.trans hu.2.2.2⟩,embed_deficit h,
    (complex_eq_signed h).trans (respects_signed e z hu hf hg).2.2⟩

private lemma withPath_imp {n : ℕ} {e : BareExponents n} {P Q : ℝ → Prop}
    {T : Pair n → Prop} {D d : Pair n → ℝ} (heq : respects_nonneg e T D d)
    (h : withPath e (realSphere e) (fun z => bianchiEgnellDeficit e z.1 z.2)
      (fun z => bareMazurDistSq e z.1 z.2) P)
    (h' : ∀ l, P l → Q l) : withPath e T D d Q := by
  obtain ⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hc,hk,ha,hb,hr,hd,hv,hK,hf,hrest⟩ := h
  refine ⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hc,hk,ha,hb,hr,hd,hv,hK,hf,?_⟩
  intro N σ c₀
  refine ⟨hrest.1,hrest.2.1,hrest.2.2.1,hrest.2.2.2.1,hrest.2.2.2.2.1,
    ?_,h' _ hrest.2.2.2.2.2.2⟩
  obtain ⟨x,y,s,t,hx,hy,hu,hw,hz,hm,hh,z,ε,u,v,hs,hd,hl,hq,hε,hε',huv,h₁,h₂,h₃⟩ :=
    hrest.2.2.2.2.2.1
  have ha := fun j => heq (z j) (hs j).1 (hs j).2.1 (hs j).2.2
  exact ⟨x,y,s,t,hx,hy,hu,hw,hz,hm,hh,z,ε,u,v,fun j => ⟨(ha j).1,(hs j).2⟩,
    fun j => (hd j).trans_eq (ha j).2.2.symm,hl.congr (fun j => (ha j).2.2.symm),
    hq.congr (fun j => congrArg₂ (· / ·) (ha j).2.1.symm (ha j).2.2.symm),
    hε,hε',huv,h₁,h₂,h₃.congr (fun j => congrArg (· / ε j^2) (ha j).2.2.symm)⟩

/-! ## Exact local Bianchi–Egnell bounds and sharpness

Throughout the three statements d is the squared orbit distance. The
radius τ is in the original distance. The eigenvector test is recorded
separately because a scalar concentration or a phase variation can cost
less than the real normal mode.
-/

private lemma shrinking_inf {X : Type*} {U : X → Prop} {D d : X → ℝ} {c : ℝ}
    (hl : LocalLower U D d c) (hs : SequenceAt U D d c) :
    Tendsto (fun τ : ℝ => sInf {r : ℝ | ∃ z, U z ∧ 0 < d z ∧ d z ≤ τ^2 ∧
      r = D z / d z}) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨u,hu,hd,hq⟩ := hs
  have ht : Tendsto (fun τ : ℝ => τ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := hl (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with τ hτ hτ'
  have hpos : 0 < τ := hτ
  obtain ⟨j,hj,hj'⟩ := ((hd.eventually (gt_mem_nhds (sq_pos_of_pos hpos))).and
    (hq.eventually (gt_mem_nhds (lt_add_of_pos_right c (half_pos hε))))).exists
  let A := {r : ℝ | ∃ z, U z ∧ 0 < d z ∧ d z ≤ τ^2 ∧ r = D z / d z}
  have hm : D (u j) / d (u j) ∈ A := ⟨u j,(hu j).1,(hu j).2,hj.le,rfl⟩
  have ha : ∀ r ∈ A, c - ε/2 ≤ r := by
    rintro _ ⟨z,hz,hp,hq,rfl⟩
    exact (le_div_iff₀ hp).mpr (hb _ hz hp (hq.trans_lt hτ'))
  have h₁ := le_csInf (show A.Nonempty from ⟨_,hm⟩) ha
  have h₂ := (csInf_le (show BddBelow A from ⟨_,ha⟩) hm).trans_lt hj'
  change dist (sInf A) c < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,hε]

set_option maxHeartbeats 1200000 in
/-- Nonnegative pairs. The two scalar costs and the first real normal
block give the exact local coefficient in the full energy spaces. -/
theorem bare_local_bianchi_egnell_exact_nonneg {n : ℕ} (e : BareExponents n) :
    let B := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let U := fun z => B z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = F ∨ z.2 = G)
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bianchiEgnellDeficit e z.1 z.2
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bareMazurDistSq e z.1 z.2
    let κ := fun p : ℝ => min 1 (p-1) / p
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      (∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c)) ∧
      Tendsto (fun τ : ℝ => sInf {r : ℝ | ∃ z, U z ∧ 0 < d z ∧ d z ≤ τ^2 ∧
        r = D z / d z}) (𝓝[>] 0) (𝓝 c) ∧
    ∃ (U₀ V₀ F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U₀ V₀ F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U₀ x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * k y)) / U₀ x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2*(e.p-1)/e.p^2
          let dr := 2*(e.q-1)/e.q^2
          let lam := (dp + dr - √((dp-dr)^2 + 16*σ^2/(e.p^2*e.q^2)))/2
          0 < lam ∧
            (∃ (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) (s t : ℝ),
              x ∈ N ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ C y = σ • x ∧ (C†) x = σ • y ∧
              0 < s^2 + t^2 ∧
              dp*s^2 + dr*t^2 - 2*(2*σ/(e.p*e.q))*s*t = lam*(s^2+t^2) ∧
              ∃ (z : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ))
                (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (v : ℕ → Lp ℝ 2 ν),
                (∀ j, B (z j) ∧ (∀ᵐ i, 0 ≤ (z j).1 i) ∧ (∀ᵐ i, 0 ≤ (z j).2 i)) ∧
                (∀ j, 0 < d (z j)) ∧
                Tendsto (fun j => d (z j)) atTop (𝓝 0) ∧
                Tendsto (fun j => D (z j) / d (z j)) atTop (𝓝 lam) ∧
                (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
                (∀ j, (∀ᵐ i, u j i = ((z j).1 i / F i) ^ (e.p / 2) - 1) ∧
                  (∀ᵐ i, v j i = ((z j).2 i / G i) ^ (e.q / 2) - 1)) ∧
                Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 (s • x)) ∧
                Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 (t • y)) ∧
                Tendsto (fun j => d (z j) / ε j^2) atTop
                  (𝓝 (‖s • x‖^2 + ‖t • y‖^2))) ∧
          c = min k lam := by
  intro B U R D d κ k c
  have h := positive_local_exact_nonneg e
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    shrinking_inf (U := U) (D := D) (d := d) (c := c) h.2.2.2.1 h.2.2.2.2,?_⟩
  exact withPath_imp (Q := fun l => c = min k l)
    (T := B) (D := D) (d := d)
    (show respects_nonneg e B D d from fun _ hz _ _ => ⟨hz,rfl,rfl⟩) (all_identified e) (fun _ h => h.1)

set_option maxHeartbeats 1200000 in
/-- Real pairs with independent signs. The scalar coefficient uses the
entire negative ray. The real spectral block is unchanged. -/
theorem bare_local_bianchi_egnell_exact_real {n : ℕ} (e : BareExponents n) :
    let U := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = F ∨ z.2 = G)
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) => bianchiEgnellDeficit e z.1 z.2
    let M := fun (p : ℝ) (a : ℝ) => ‖a‖ ^ (p/2-1) • a
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) =>
      sInf {r : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
        IsBareExtremal e F G ∧ u ∈ ({-1,1} : Set ℝ) ∧ v ∈ ({-1,1} : Set ℝ) ∧
        r = (∫ x, ‖M e.p (z.1 x) - M e.p (u * F x)‖ ^ 2) +
          (∫ y, ‖M e.q (z.2 y) - M e.q (v * G y)‖ ^ 2)}
    let κ := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2/p + (1 - 1/p) - (-1)*s^(2/p)) / (1+s)^2) '' Ici 0)
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      (∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c)) ∧
      Tendsto (fun τ : ℝ => sInf {r : ℝ | ∃ z, U z ∧ 0 < d z ∧ d z ≤ τ^2 ∧
        r = D z / d z}) (𝓝[>] 0) (𝓝 c) ∧
    ∃ (U₀ V₀ F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U₀ V₀ F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U₀ x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * k y)) / U₀ x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2*(e.p-1)/e.p^2
          let dr := 2*(e.q-1)/e.q^2
          let lam := (dp + dr - √((dp-dr)^2 + 16*σ^2/(e.p^2*e.q^2)))/2
          0 < lam ∧
            (∃ (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) (s t : ℝ),
              x ∈ N ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ C y = σ • x ∧ (C†) x = σ • y ∧
              0 < s^2 + t^2 ∧
              dp*s^2 + dr*t^2 - 2*(2*σ/(e.p*e.q))*s*t = lam*(s^2+t^2) ∧
              ∃ (z : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ))
                (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (v : ℕ → Lp ℝ 2 ν),
                (∀ j, U (z j) ∧ (∀ᵐ i, 0 ≤ (z j).1 i) ∧ (∀ᵐ i, 0 ≤ (z j).2 i)) ∧
                (∀ j, 0 < d (z j)) ∧
                Tendsto (fun j => d (z j)) atTop (𝓝 0) ∧
                Tendsto (fun j => D (z j) / d (z j)) atTop (𝓝 lam) ∧
                (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
                (∀ j, (∀ᵐ i, u j i = ((z j).1 i / F i) ^ (e.p / 2) - 1) ∧
                  (∀ᵐ i, v j i = ((z j).2 i / G i) ^ (e.q / 2) - 1)) ∧
                Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 (s • x)) ∧
                Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 (t • y)) ∧
                Tendsto (fun j => d (z j) / ε j^2) atTop
                  (𝓝 (‖s • x‖^2 + ‖t • y‖^2))) ∧
          c = min k lam := by
  intro U R D M d κ k c
  have h := positive_local_exact_real e
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    shrinking_inf (U := U) (D := D) (d := d) (c := c) h.2.2.2.1 h.2.2.2.2,?_⟩
  exact withPath_imp (Q := fun l => c = min k l)
    (respects_signed e) (all_identified e) (fun _ h => h.2.1)

set_option maxHeartbeats 1200000 in
/-- Complex pairs with independent unit phases. After the two constant
phase directions are removed, the imaginary block contributes (1-c₀)/2. -/
theorem bare_local_bianchi_egnell_exact_complex {n : ℕ} (e : BareExponents n) :
    let U := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
      eLpNorm z.1 (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm z.2 (ENNReal.ofReal e.q) volume = 1
    let R := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      ∃ F G, IsBareExtremal e F G ∧ (z.1 = (fun x => (F x : ℂ)) ∨ z.2 = (fun x => (G x : ℂ)))
    let D := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      1 - ‖∫ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        z.1 w.1 * (swKernel n e.α e.β e.γ w.1 w.2 : ℂ) * z.2 w.2 ∂volume.prod volume‖ /
          (sharpSWConstant e).toReal
    let M := fun (p : ℝ) (a : ℂ) => ‖a‖ ^ (p/2-1) • a
    let d := fun z : (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ) =>
      sInf {r : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
        IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        r = (∫ x, ‖M e.p (z.1 x) - M e.p (u * F x)‖ ^ 2) +
          (∫ y, ‖M e.q (z.2 y) - M e.q (v * G y)‖ ^ 2)}
    let κ := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2/p + (1 - 1/p) - (-1)*s^(2/p)) / (1+s)^2) '' Ici 0)
    let k := min (κ e.p) (κ e.q)
    let c := sSup {a : ℝ | ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ → a * d z ≤ D z}
    (0 < k ∧ (∀ z, U z → R z → k * d z ≤ D z) ∧
      ∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j, (U (u j) ∧ R (u j)) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 k)) ∧
    0 < c ∧ c ≤ k ∧ c ≤ (1 - √((e.p-1)*(e.q-1)))/2 ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, U z → 0 < d z → d z < δ →
        (c - ε) * d z ≤ D z) ∧
      (∃ u : ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) × (EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j, U (u j) ∧ 0 < d (u j)) ∧
        Tendsto (fun j => d (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => D (u j) / d (u j)) atTop (𝓝 c)) ∧
      Tendsto (fun τ : ℝ => sInf {r : ℝ | ∃ z, U z ∧ 0 < d z ∧ d z ≤ τ^2 ∧
        r = D z / d z}) (𝓝[>] 0) (𝓝 c) ∧
    ∃ (U₀ V₀ F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U₀ V₀ F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U₀ x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * k y)) / U₀ x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2*(e.p-1)/e.p^2
          let dr := 2*(e.q-1)/e.q^2
          let lam := (dp + dr - √((dp-dr)^2 + 16*σ^2/(e.p^2*e.q^2)))/2
          0 < lam ∧
            (∃ (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) (s t : ℝ),
              x ∈ N ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ C y = σ • x ∧ (C†) x = σ • y ∧
              0 < s^2 + t^2 ∧
              dp*s^2 + dr*t^2 - 2*(2*σ/(e.p*e.q))*s*t = lam*(s^2+t^2) ∧
              ∃ (z : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ))
                (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (v : ℕ → Lp ℝ 2 ν),
                let ι := fun w : (EuclideanSpace ℝ (Fin n) → ℝ) ×
                    (EuclideanSpace ℝ (Fin n) → ℝ) =>
                  ((fun i => (w.1 i : ℂ)),(fun i => (w.2 i : ℂ)))
                (∀ j, U (ι (z j)) ∧ (∀ᵐ i, 0 ≤ (z j).1 i) ∧ (∀ᵐ i, 0 ≤ (z j).2 i)) ∧
                (∀ j, 0 < d (ι (z j))) ∧
                Tendsto (fun j => d (ι (z j))) atTop (𝓝 0) ∧
                Tendsto (fun j => D (ι (z j)) / d (ι (z j))) atTop (𝓝 lam) ∧
                (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
                (∀ j, (∀ᵐ i, u j i = ((z j).1 i / F i) ^ (e.p / 2) - 1) ∧
                  (∀ᵐ i, v j i = ((z j).2 i / G i) ^ (e.q / 2) - 1)) ∧
                Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 (s • x)) ∧
                Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 (t • y)) ∧
                Tendsto (fun j => d (ι (z j)) / ε j^2) atTop
                  (𝓝 (‖s • x‖^2 + ‖t • y‖^2))) ∧
          c = min (min k lam) ((1-c₀)/2) := by
  intro U R D M d κ k c
  have h := positive_local_exact_complex e
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,
    shrinking_inf (U := U) (D := D) (d := d) (c := c) h.2.2.2.2.1 h.2.2.2.2.2,?_⟩
  exact withPath_imp (Q := fun l => c = min (min k l) ((1-√((e.p-1)*(e.q-1)))/2))

    (respects_complex e) (all_identified e) (fun _ h => h.2.2)

/-! ## The complete zero space of the quadratic form

The first two arguments are real perturbations tangent to the unit
spheres. The last two are arbitrary imaginary perturbations. The term
involving the two means comes from taking the modulus of the pairing.
-/

section NullDirections
open ContinuousLinearMap
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
  {n : ℕ} {e : BareExponents n} {a : H} {b : J}
  {C : J →L[ℝ] H} {K : Submodule ℝ H}

private lemma norm_balance (hr : C b = a) (hc : (C†) a = b)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h))
    (hv : ∀ h : H, ⟪h,a⟫ = 0 → e.P * e.Q * ‖(C†) h‖^2 ≤ ‖h‖^2)
    {x : H} (hx : ⟪x,a⟫ = 0) :
    ‖x‖^2 = e.P * e.Q * ‖(C†) x‖^2 ↔ x ∈ K := by
  let L := e.P * e.Q
  let g := L • C ((C†) x)
  have hl : 0 < L := mul_pos e.P_pos e.Q_pos
  have hg : ⟪g,a⟫ = 0 := by
    dsimp only [g]
    rw [real_inner_smul_left,← adjoint_inner_right,hc,adjoint_inner_left,hr,hx,mul_zero]
  have he (z : H) : ⟪g,z⟫ = L * ⟪(C†) x,(C†) z⟫ := by
    dsimp only [g]
    rw [real_inner_smul_left,adjoint_inner_right]
  have ht : ⟪g,x⟫ = L * ‖(C†) x‖^2 := by rw [he,real_inner_self_eq_norm_sq]
  rw [hK]
  change ‖x‖^2 = L * ‖(C†) x‖^2 ↔ x = g
  constructor
  · intro h
    have hh := mul_nonneg hl.le (sq_nonneg ‖(C†) x - (C†) g‖)
    rw [norm_sub_sq_real] at hh
    have hb := he g
    rw [real_inner_self_eq_norm_sq] at hb
    have hg' : L * ‖(C†) g‖^2 ≤ ‖g‖^2 := hv _ hg
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    have hd := norm_sub_sq_real g x
    linarith only [h,hg',hh,ht,hb,hd,sq_nonneg ‖g-x‖]
  · intro h
    rw [← h] at ht
    rwa [real_inner_self_eq_norm_sq] at ht

private lemma split_real_form (e : BareExponents n) (C : J →L[ℝ] H) (x : H) (y : J) :
    dq e.p * ‖x‖^2 + dq e.q * ‖y‖^2 - 4/(e.p*e.q) * ⟪x,C y⟫ =
      dq e.p * (‖x‖^2 - e.P * e.Q * ‖(C†) x‖^2) +
      dq e.q * ‖y - (e.q*e.Q/e.p) • (C†) x‖^2 := by
  have hp := e.p_pos
  have hq := e.q_pos
  have hp' := sub_pos.mpr e.hp
  have hq' := sub_pos.mpr e.hq
  have he : 0 < e.q*e.Q/e.p := div_pos (mul_pos hq e.Q_pos) hp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg he.le,
    real_inner_comm ((C†) x) y,adjoint_inner_left]
  unfold dq BareExponents.P BareExponents.Q
  field_simp
  ring

private lemma split_phase_form (hr : C b = a) (hc : (C†) a = b)
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (u : H) (v : J) :
    let u' := u - ⟪u,a⟫ • a
    let v' := v - ⟪v,b⟫ • b
    (‖u‖^2 + ‖v‖^2)/2 + ⟪u,C v⟫ - (⟪u,a⟫ + ⟪v,b⟫)^2/2 =
      (‖u'‖^2 + ‖v'‖^2)/2 + ⟪u',C v'⟫ := by
  have h : ⟪a,C v⟫ = ⟪v,b⟫ := by rw [← adjoint_inner_left,hc,real_inner_comm]
  rw [real_inner_self_eq_norm_sq] at ha hb
  dsimp only
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,ha,hb,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    map_sub,map_smul,hr,inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,h]
  ring

omit [CompleteSpace H] in
private lemma constant_iff {x a : H} (ha : ⟪a,a⟫ = 1) :
    x - ⟪x,a⟫ • a = 0 ↔ x ∈ ℝ ∙ a := by
  rw [sub_eq_zero,Submodule.mem_span_singleton]
  constructor
  · exact fun h => ⟨_,h.symm⟩
  · rintro ⟨t,rfl⟩
    rw [real_inner_smul_left,ha,mul_one]

private lemma real_phase_kernel (hr : C b = a) (hc : (C†) a = b)
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hK : ∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h))
    (hv : ∀ h : H, ⟪h,a⟫ = 0 → e.P * e.Q * ‖(C†) h‖^2 ≤ ‖h‖^2)
    {l : ℝ} (hl : 0 < l)
    (hi : ∀ u v, ⟪u,a⟫ = 0 → ⟪v,b⟫ = 0 →
      l * (‖u‖^2 + ‖v‖^2) ≤ (‖u‖^2 + ‖v‖^2)/2 + ⟪u,C v⟫)
    (x : H) (y : J) (u : H) (v : J) (hx : ⟪x,a⟫ = 0) :
    dq e.p * ‖x‖^2 + dq e.q * ‖y‖^2 - 4/(e.p*e.q) * ⟪x,C y⟫ +
      ((‖u‖^2 + ‖v‖^2)/2 + ⟪u,C v⟫ - (⟪u,a⟫ + ⟪v,b⟫)^2/2) = 0 ↔
      x ∈ K ∧ y = (e.q*e.Q/e.p) • (C†) x ∧ u ∈ ℝ ∙ a ∧ v ∈ ℝ ∙ b := by
  let u' := u - ⟪u,a⟫ • a
  let v' := v - ⟪v,b⟫ • b
  have hu : ⟪u',a⟫ = 0 := by
    dsimp only [u']; rw [inner_sub_left,real_inner_smul_left,ha,mul_one,sub_self]
  have hw : ⟪v',b⟫ = 0 := by
    dsimp only [v']; rw [inner_sub_left,real_inner_smul_left,hb,mul_one,sub_self]
  have hv' := hi u' v' hu hw
  have hp : 0 < dq e.p := div_pos (mul_pos two_pos (sub_pos.mpr e.hp)) (sq_pos_of_pos e.p_pos)
  have hq : 0 < dq e.q := div_pos (mul_pos two_pos (sub_pos.mpr e.hq)) (sq_pos_of_pos e.q_pos)
  have hx' := sub_nonneg.mpr (hv _ hx)
  rw [split_real_form,split_phase_form hr hc ha hb,← norm_balance hr hc hK hv hx,
    ← constant_iff ha,← constant_iff hb]
  change _ + ((‖u'‖^2 + ‖v'‖^2)/2 + ⟪u',C v'⟫) = 0 ↔ _ ∧ _ ∧ u' = 0 ∧ v' = 0
  constructor
  · intro h
    have h₁ := mul_nonneg hp.le hx'
    have h₂ := mul_nonneg hq.le (sq_nonneg ‖y - (e.q*e.Q/e.p) • (C†) x‖)
    have h₃ := mul_nonneg hl.le (add_nonneg (sq_nonneg ‖u'‖) (sq_nonneg ‖v'‖))
    have h₄ := (mul_eq_zero.mp (le_antisymm (by linarith only [h,h₂,h₃,hv']) h₁)).resolve_left hp.ne'
    have h₅ := (mul_eq_zero.mp (le_antisymm (by linarith only [h,h₁,h₃,hv']) h₂)).resolve_left hq.ne'
    have h₆ := (mul_eq_zero.mp (le_antisymm (by linarith only [h,h₁,h₂,hv']) h₃)).resolve_left hl.ne'
    refine ⟨sub_eq_zero.mp h₄,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₅)),?_,?_⟩
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u'‖,sq_nonneg ‖v'‖] : ‖u'‖^2 = 0))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u'‖,sq_nonneg ‖v'‖] : ‖v'‖^2 = 0))
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    rw [h₁,h₂,h₃,h₄]
    simp

end NullDirections

set_option maxHeartbeats 1800000 in
/-- The operator and the gap are constructed on physical energy measures.
No symmetry or boundedness restriction is placed on the L² test functions.
The critical left space parametrizes the coupled kernel by the graph
`h ↦ (h, P C† h)`. The norm defining σ deletes this entire space.
In the final three minimizations r and s are the two nonnegative lost
masses, x and y are retained real vectors, and u and v are retained
imaginary vectors. These are sharp constants of the relaxed quadratic
problem. The displayed kernel identity uses the Mazur velocity graph
and identifies both independent phase directions. -/
theorem bare_local_bianchi_egnell_spectrum {n : ℕ} (e : BareExponents n) :
    ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          Module.finrank ℝ (K × ℝ × ℝ) = (if 0 < e.β + e.γ then 3 else n + 3) ∧
          let dp := 2 * (e.p - 1) / e.p^2
          let dq := 2 * (e.q - 1) / e.q^2
          let lamReal := (dp + dq - √((dp-dq)^2 + 16*σ^2/(e.p^2*e.q^2)))/2
          let lamPhase := (1 - c₀) / 2
          let κ := fun p : ℝ => min 1 (p-1) / p
          let κs := fun p : ℝ =>
            sInf ((fun s : ℝ => (s^2/p + (1 - 1/p) - (-1)*s^(2/p)) / (1+s)^2) '' Ici 0)
          let T := fun (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) =>
            ⟪x,a⟫_ℝ = 0 ∧ ⟪y,b⟫_ℝ = 0 ∧
              ∀ z ∈ K, (e.P+1) * ⟪x,z⟫_ℝ + (e.Q+1)*e.P * ⟪y,(C†) z⟫_ℝ = 0
          let B := fun (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) =>
            dp * ‖x‖ ^ 2 + dq * ‖y‖ ^ 2 - 4 / (e.p*e.q) * ⟪x,C y⟫_ℝ
          let A := fun (kp kq : ℝ) =>
            {l : ℝ | ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y, T x y →
              l * (r + s + ‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ kp*r + kq*s + B x y}
          let c₁ := min (min (κ e.p) (κ e.q)) lamReal
          let c₂ := min (min (κs e.p) (κs e.q)) lamReal
          let c₃ := min (min (κs e.p) (κs e.q)) (min lamReal lamPhase)
          0 < lamReal ∧ 0 < lamPhase ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          (∀ (x : Lp ℝ 2 μ) (y : Lp ℝ 2 ν) (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν),
            ⟪x,a⟫_ℝ = 0 → ⟪y,b⟫_ℝ = 0 →
            (B x y + ((‖u‖^2 + ‖v‖^2)/2 + ⟪u,C v⟫_ℝ -
              (⟪u,a⟫_ℝ + ⟪v,b⟫_ℝ)^2/2) = 0 ↔
              x ∈ K ∧ y = (e.q*e.Q/e.p) • (C†) x ∧ u ∈ ℝ ∙ a ∧ v ∈ ℝ ∙ b)) ∧
          IsGreatest (A (κ e.p) (κ e.q)) c₁ ∧
          IsGreatest (A (κs e.p) (κs e.q)) c₂ ∧
          IsGreatest {l : ℝ | ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y, T x y →
            ∀ u v, ⟪u,a⟫_ℝ = 0 → ⟪v,b⟫_ℝ = 0 →
            l * (r + s + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
              κs e.p*r + κs e.q*s + B x y + (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ⟪u,C v⟫_ℝ} c₃ := by
  obtain ⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hC,hcmp,ha,hb,hr,hc,hv,hK,hd,hgap⟩ :=
    strict_spectrum e
  refine ⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hC,hcmp,ha,hb,hr,hc,hv,hK,hd,?_⟩
  intro N σ c₀
  obtain ⟨hσ,hσc,hc₀,hatt⟩ := hgap
  have hdim : 0 < Module.finrank ℝ K := by rw [hd]; split <;> omega
  have : FiniteDimensional ℝ K := Module.finite_of_finrank_pos hdim
  refine ⟨hσ,hσc,hc₀,hatt,?_,?_⟩
  · rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,hd]
    split <;> omega
  intro dp dq lamReal lamPhase κ κs T B A c₁ c₂ c₃
  have hσ' : σ^2 < (e.p - 1)*(e.q - 1) := (Real.lt_sqrt hσ.le).mp hσc
  obtain ⟨hl,hformula⟩ := Stability.normal_spectral e.hp e.hq hσ'
  have hplus : 0 < lamReal := hl.trans_eq hformula
  have hminus : 0 < lamPhase := div_pos (sub_pos.mpr hc₀) two_pos
  have h₁ : 0 < c₁ := lt_min (lt_min (kappa_pos e.hp) (kappa_pos e.hq)) hplus
  have h₂ : 0 < c₂ := lt_min (lt_min (kappaSigned_pos e.hp) (kappaSigned_pos e.hq)) hplus
  have h₃ : 0 < c₃ := lt_min (lt_min (kappaSigned_pos e.hp) (kappaSigned_pos e.hq))
    (lt_min hplus hminus)
  have hR := real_normal_best hr hc hK (kappa_le_dq e.hp) (kappa_le_dq e.hq) (fun _ => hatt)
  have hS := real_normal_best hr hc hK ((kappaSigned_le_kappa e.hp).trans (kappa_le_dq e.hp))
    ((kappaSigned_le_kappa e.hq).trans (kappa_le_dq e.hq)) (fun _ => hatt)
  change IsGreatest _ (min (min (κ e.p) (κ e.q)) (lowerRoot dp dq (2*σ/(e.p*e.q)))) at hR
  change IsGreatest _ (min (min (κs e.p) (κs e.q)) (lowerRoot dp dq (2*σ/(e.p*e.q)))) at hS
  change lowerRoot dp dq (2*σ/(e.p*e.q)) = lamReal at hformula
  rw [hformula] at hR hS
  have ha' : a = Lp.const 2 μ (1:ℝ) := by
    apply Lp.ext
    filter_upwards [ha, Lp.coeFn_const 2 μ (1:ℝ)] with z hz hz'
    exact hz.trans hz'.symm
  have hmean : ∀ x, ⟪x,a⟫_ℝ = 0 → e.P * e.Q * ‖(C†) x‖^2 ≤ ‖x‖^2 := by
    intro x hx
    apply hv
    rwa [← inner_const_one, ← ha']
  have hI := phase_best hr hc hK hdim hmean
  have haa : ⟪a,a⟫_ℝ = 1 := by
    rw [ha',inner_const_one,integral_congr_ae (Lp.coeFn_const 2 μ (1:ℝ))]
    simp
  have hbb : ⟪b,b⟫_ℝ = 1 := by
    calc
      _ = ⟪(C†) a,b⟫_ℝ := by rw [hc]
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left,hr,haa]
  have hz := real_phase_kernel hr hc haa hbb hK hmean hminus hI.1
  have hX := combined_best hS hI
  rw [min_assoc (min _ _)] at hX
  exact ⟨hplus,hminus,h₁,h₂,h₃,fun x y u v hx _ => hz x y u v hx,hR,hS,hX⟩

end HlsLean.LocalBE
end

/-! ## Public interface audit -/

#print axioms HlsLean.LocalBE.bare_local_bianchi_egnell_phase
#print axioms HlsLean.LocalBE.bare_concentration_below_harmonic_blocks
#print axioms HlsLean.LocalBE.concentration_strict_example
#print axioms HlsLean.LocalBE.bare_local_bianchi_egnell_spectrum
#print axioms HlsLean.LocalBE.bare_local_bianchi_egnell_exact_nonneg
#print axioms HlsLean.LocalBE.bare_local_bianchi_egnell_exact_real
#print axioms HlsLean.LocalBE.bare_local_bianchi_egnell_exact_complex

open Lean Elab Command in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.LocalBE.bare_local_bianchi_egnell_phase,
    `HlsLean.LocalBE.bare_concentration_below_harmonic_blocks,
    `HlsLean.LocalBE.concentration_strict_example,
    `HlsLean.LocalBE.bare_local_bianchi_egnell_spectrum,
    `HlsLean.LocalBE.bare_local_bianchi_egnell_exact_nonneg,
    `HlsLean.LocalBE.bare_local_bianchi_egnell_exact_real,
    `HlsLean.LocalBE.bare_local_bianchi_egnell_exact_complex]
  for name in targets do
    let some info := env.find? name | throwError "Missing theorem {name}"
    let .thmInfo _ := info | throwError "Expected a theorem {name}"
    for c in info.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Unknown origin for {c}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Type of {name} references {m} / {c}"
    let deps ← collectAxioms name
    unless deps.size == allowed.size && allowed.all deps.contains do
      throwError "Unexpected assumptions for {name} {deps}"
    logInfo m!"{name} passes the public type and assumption checks ({info.type.getUsedConstants.size} constants)"
