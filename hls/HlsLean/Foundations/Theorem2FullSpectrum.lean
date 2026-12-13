import Batteries.Tactic.OpenPrivate
import HlsLean.Foundations.BareSurfaceExtras
import Lean.Util.CollectAxioms

/-!
# The physical spectrum, geometric nullspace and limits of admissibility

The internal arguments use the already constructed regular representatives and
the conditional operators. The public statements spell out the measures, the
operator action, the derivatives and the variational levels.
-/

noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct
open HlsLean.Bare HlsLean.Global HlsLean.BareBridge
open HlsLean.UnweightedCentering
open Papers.arxiv_2607_05922

namespace HlsLean.Thm2Spec

-- These are proof lemmas of the original bridges. No new aliases are exported.
open private fullOp_bare_ae fullOp_adj_bare_ae cylSecond_eq_radialData_second
  one_le_PQ_cylSecond centeredSolution_of_radialMorse radialMorse_of_cylSecond_le_one
  centeredExtremizer_cylSecond_le_one isBareExtremal_translate_unweighted
  linKer_finrank_unweighted_all linKer_finrank_weighted_all
  from HlsLean.Foundations.MainUpgrades
open private morse_of_orbit from HlsLean.Foundations.BareSurfaceExtras

variable {n : ℕ}

set_option maxHeartbeats 800000

/-- Coefficient-one potentials attached to the actual input optimizer. -/
theorem bare_optimizer_potentials (e : BareExponents n)
    (F G : EuclideanSpace ℝ (Fin n) → ℝ) (h : IsBareExtremal e F G) :
    let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
    let U := fun x => E ^ (1 / (e.P + 1)) * F x ^ (e.p - 1)
    let V := fun x => E ^ (1 / (e.Q + 1)) * G x ^ (e.q - 1)
    0 < E ∧ IsBarePotentialSystem e U V ∧
    (∫ x, U x ^ (e.P + 1)) = E ∧ (∫ y, V y ^ (e.Q + 1)) = E := by
  have hx := (isBareExtremal_iff_global_extremal e F G).mp h
  have he := Unconditional.extremal_to_solves_unconditional e.toGlobal hx
  have hp := Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hx
  have hc : (sharpSWConstant e).toReal = e.toGlobal.pairing (F,G) := by
    rw [sharpSWConstant_eq_global_sharp]
    exact hp.1.symm
  rw [hc]
  exact ⟨rpow_pos_of_pos hp.2 _, (isBarePotentialSystem_iff_global_solves e _ _).mpr he.1, he.2⟩

section Compactness
open CenteredSolution
variable {E : Exponents n} (S : CenteredSolution E)

/-- Apply the physical cut estimate directly to the whole space. The rescaling
of the energy measures follows the radial argument in UnweightedCentering. -/
private lemma compactRight (hr : E.r ≤ 2) : IsCompactOperator S.fullOp := by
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
  have hp : ∀ᵐ z ∂(S.probU.prod S.probV), 0 ≤ Function.uncurry S.fullKernel z := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const S.fullKernel_meas)).mpr ?_
    filter_upwards [S.probU.ae_ne 0] with x hx
    exact (S.probV.ae_ne 0).mono fun _ hy => S.fullKernel_nonneg_of_ne hx hy
  have hi : Integrable (Function.uncurry S.fullKernel) (S.probU.prod S.probV) := by
    refine ⟨S.fullKernel_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ S.fullKernel_meas.enorm.aemeasurable]
    exact (lintegral_mono_ae S.fullKernel_row_enorm).trans_lt (by simp)
  refine Compactness.isCompactOperator_of_hypercontractive S.fullKernel_meas hp hi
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

  change eLpNorm (S.fullOp f) (ENNReal.ofReal q) S.probU ≤ M' * eLpNorm f 2 S.probV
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

private lemma compactFull : IsCompactOperator S.fullOp := by
  rcases min_lt_iff.mp S.ids.below_two with hp | hr
  · have hswap_cpt : IsCompactOperator S.swap.fullOp := compactRight S.swap hp.le
    have hmpU' : MeasurePreserving (id : Space n → Space n) S.swap.probV S.probU :=
      ⟨measurable_id, by simp [S.swap_probV]⟩
    have hmpV' : MeasurePreserving (id : Space n → Space n) S.probV S.swap.probU :=
      ⟨measurable_id, by simp [S.swap_probU]⟩
    let iU' : Lp ℝ 2 S.probU →L[ℝ] Lp ℝ 2 S.swap.probV :=
      (Lp.compMeasurePreservingₗᵢ ℝ id hmpU').toContinuousLinearMap
    let iV' : Lp ℝ 2 S.swap.probU →L[ℝ] Lp ℝ 2 S.probV :=
      (Lp.compMeasurePreservingₗᵢ ℝ id hmpV').toContinuousLinearMap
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
  · exact compactRight S hr.le

end Compactness

section Angular
open OddReflection CenteredSolution
open private integral_half_of_even integral_odd_fold from HlsLean.Foundations.UnweightedCentering
variable {E : Exponents n} (S : CenteredSolution E)

/-- The chamber estimate works on every odd input. We retain the scaling
of the proof of weightedSystem, with separate input and output energies.
The two scores need only be locally integrable in the reflected rows. -/
private lemma oddChamber (hw : 0 < E.β + E.γ) (e : Space n) (he : e ≠ 0)
    (w : Lp ℝ 2 S.probV) (hw_odd : S.reflectIsoV e w = -w) :
    Nonempty (OddTest E.P E.Q E.β E.γ (E.P * E.Q * ‖w‖ ^ 2 / 2)
      (‖(E.P * E.Q) • S.fullOp w‖ ^ 2 / 2)) := by
    refine ⟨?_⟩
    have := S.neZero
    have := S.probU_prob
    have := S.probV_prob
    have := S.probU_nullSingleton
    have := S.probV_nullSingleton
    have hP : 0 < E.P := S.ids.P_pos
    have hQ : 0 < E.Q := S.ids.Q_pos
    have hPQ : 0 < E.P * E.Q := mul_pos hP hQ
    have hsqPQ : 0 < Real.sqrt (E.P * E.Q) := Real.sqrt_pos.mpr hPQ
    let μh : Measure (Space n) := S.probU.restrict (half e)
    let νh : Measure (Space n) := S.probV.restrict (half e)
    let K := conditional S.l E.β E.γ S.mass S.U S.V e
    let X := score S.U e
    let Y := score S.V e
    let b := bVec e

    let v := (E.P * E.Q) • S.fullOp w
    let k : Space n → ℝ := fun y => Real.sqrt (E.P * E.Q) * w y
    have hv_eq : v = (E.P * E.Q) • S.fullOp w := rfl
    have hodd : S.reflectIso e v = -v := by
      rw [hv_eq, map_smul, S.reflectIso_fullOp, hw_odd, map_neg, smul_neg]
    have hv_odd_ae : ∀ᵐ x ∂S.probU, v (σ e x) = -v x := by
      filter_upwards [S.reflectIso_ae e v, Lp.coeFn_neg v] with x hx1 hx2
      rw [hodd] at hx1; exact hx1.symm.trans hx2
    have hw_odd_ae : ∀ᵐ y ∂S.probV, w (σ e y) = -w y := by
      filter_upwards [S.reflectIsoV_ae e w, Lp.coeFn_neg w] with y hy1 hy2
      rw [hw_odd] at hy1; exact hy1.symm.trans hy2
    have hk_odd_ae : ∀ᵐ y ∂S.probV, k (σ e y) = -k y :=
      hw_odd_ae.mono fun y hy => by dsimp only [k]; rw [hy]; ring
    have hv_sq_int : Integrable (fun x => v x ^ 2) S.probU := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).integrable_sq
    have hw_sq_int : Integrable (fun y => w y ^ 2) S.probV := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
    have hk_sq_int_full : Integrable (fun y => k y ^ 2) S.probV := by
      have : (fun y => k y ^ 2) = fun y => (E.P * E.Q) * w y ^ 2 := by
        funext y; dsimp only [k]; rw [mul_pow, Real.sq_sqrt hPQ.le]
      rw [this]; exact hw_sq_int.const_mul (E.P * E.Q)
    have hmass : (∫ y, k y ^ 2 ∂νh) = E.P * E.Q * ‖w‖ ^ 2 / 2 := by
      have heven : ∀ᵐ y ∂S.probV, k (σ e y) ^ 2 = k y ^ 2 :=
        hk_odd_ae.mono fun y hy => by rw [hy, neg_sq]
      rw [integral_half_of_even (S.mp_reflectV e) (S.probV_hyperplane_zero he) hk_sq_int_full heven]
      have hfull : (∫ y, k y ^ 2 ∂S.probV) = E.P * E.Q * ‖w‖ ^ 2 := by
        have hrew : (fun y => k y ^ 2) = fun y => (E.P * E.Q) * w y ^ 2 := by
          funext y; dsimp only [k]; rw [mul_pow, Real.sq_sqrt hPQ.le]
        rw [hrew, integral_const_mul]
        congr 1
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq]
      rw [hfull]
    -- On the half-space, the folded integral represents the rescaled left component.
    have hrow_k : ∀ᵐ x ∂μh, Integrable (fun y => K x y * k y) νh ∧
        applyK νh K k x = (Real.sqrt (E.P * E.Q))⁻¹ * v x := by
      have hv_ae : ∀ᵐ x ∂S.probU, v x = (E.P * E.Q) * (S.fullOp w) x := by
        have hsm := Lp.coeFn_smul (E.P * E.Q) (S.fullOp w)
        filter_upwards [hsm] with x hx
        conv_lhs => rw [hv_eq]
        simpa [smul_eq_mul] using hx
      filter_upwards [ae_restrict_mem (half_measurable e),
        ae_restrict_of_ae (S.fullOp_represents w),
        ae_restrict_of_ae hv_ae] with x hx hrep hvx
      have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
      have hi_k : Integrable (fun y => S.fullKernel x y * k y) S.probV := by
        have : (fun y => S.fullKernel x y * k y) = fun y => Real.sqrt (E.P * E.Q) * (S.fullKernel x y * w y) := by
          funext y; dsimp only [k]; ring
        rw [this]; exact hrep.1.const_mul _
      have hi_kσ : Integrable (fun y => S.fullKernel x (σ e y) * k y) S.probV := by
        have h1 := (S.mp_reflectV e).integrable_comp_of_integrable hi_k
        refine h1.neg.congr ?_
        filter_upwards [hk_odd_ae] with y hy
        dsimp only [Function.comp_def, Pi.neg_apply]
        rw [hy]; ring
      have hi_K : Integrable (fun y => K x y * k y) νh := by
        refine (hi_k.integrableOn.sub hi_kσ.integrableOn).congr ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        dsimp only [Pi.sub_apply, K]; rw [S.conditional_eq_sub_fullKernel hx0 hy0]; ring
      have hfold : applyK νh K k x = (Real.sqrt (E.P * E.Q))⁻¹ * v x := by
        have h1 := integral_odd_fold (S.mp_reflectV e) (S.probV_hyperplane_zero he) hi_k hk_odd_ae
        have h2 : (∫ y, S.fullKernel x y * k y ∂S.probV) = Real.sqrt (E.P * E.Q) * (S.fullOp w) x := by
          have : (fun y => S.fullKernel x y * k y) = fun y => Real.sqrt (E.P * E.Q) * (S.fullKernel x y * w y) := by
            funext y; dsimp only [k]; ring
          rw [this, integral_const_mul, hrep.2]
        have h3 : (∫ y in half e, (S.fullKernel x y - S.fullKernel x (σ e y)) * k y ∂S.probV) =
            applyK νh K k x := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
          have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
          dsimp only [K]; rw [S.conditional_eq_sub_fullKernel hx0 hy0]
        rw [← h3, ← h1, h2, hvx]
        field_simp [hsqPQ.ne']
        rw [Real.sq_sqrt hPQ.le]
      exact ⟨hi_K, hfold⟩
    have himage_int : Integrable (fun x => applyK νh K k x ^ 2) μh := by
      refine (hv_sq_int.integrableOn.const_mul (E.P * E.Q)⁻¹).congr ?_
      filter_upwards [hrow_k] with x hx
      rw [hx.2, mul_pow, inv_pow, Real.sq_sqrt hPQ.le]
    have himage_eq : E.P * E.Q * (∫ x, applyK νh K k x ^ 2 ∂μh) = ‖v‖ ^ 2 / 2 := by
      have heq_int : (∫ x, applyK νh K k x ^ 2 ∂μh) = (E.P * E.Q)⁻¹ * ∫ x in half e, v x ^ 2 ∂S.probU := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hrow_k.mono fun x hx => ?_)
        dsimp only
        rw [hx.2, mul_pow, inv_pow, Real.sq_sqrt hPQ.le]
      rw [heq_int, ← mul_assoc, mul_inv_cancel₀ hPQ.ne', one_mul]
      have heven : ∀ᵐ x ∂S.probU, v (σ e x) ^ 2 = v x ^ 2 :=
        hv_odd_ae.mono fun x hx => by rw [hx, neg_sq]
      rw [integral_half_of_even (S.mp_reflectU e) (S.probU_hyperplane_zero he) hv_sq_int heven]
      congr 1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    -- Measurable versions of `X`, `Y`, `k` on `half e` for Tonelli (`lintegral_lintegral_swap`)
    have hX_meas : Measurable ((half e).indicator X) :=
      ((S.score_continuousOn e).measurable_of_countable_compl (by simp)).indicator (half_measurable e)
    have hY_meas : Measurable ((half e).indicator Y) :=
      ((S.swap.score_continuousOn e).measurable_of_countable_compl (by simp)).indicator (half_measurable e)
    let wm : Space n → ℝ := (Lp.aestronglyMeasurable w).mk w
    have hwm_meas : Measurable wm := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
    have hwm_ae : (w : Space n → ℝ) =ᵐ[S.probV] wm := (Lp.aestronglyMeasurable w).ae_eq_mk
    let km : Space n → ℝ := fun y => Real.sqrt (E.P * E.Q) * wm y
    have hkm_meas : Measurable km := measurable_const.mul hwm_meas
    have hkm_ae : k =ᵐ[νh] km :=
      (ae_restrict_of_ae hwm_ae).mono fun y hy => by dsimp only [k, km]; rw [hy]
    -- The right score bounds the integrand by `E.P⁻¹ * k y ^ 2`.
    have hflipK_meas : Measurable (Function.uncurry (flip K)) :=
      (S.conditional_measurable e).comp measurable_swap
    have hflipX_meas : StronglyMeasurable (fun y => applyK μh (flip K) X y) := by
      have hrew : (fun y => applyK μh (flip K) X y) =
          fun y => ∫ x, flip K y x * ((half e).indicator X x) ∂μh := by
        funext y
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
        rw [indicator_of_mem hx]
      rw [hrew]
      exact (hflipK_meas.mul (hX_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    have hrhs_int : Integrable (fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y)) νh := by
      have hquot_aem : AEStronglyMeasurable (fun y => k y ^ 2 / Y y) νh :=
        ((hkm_meas.pow_const 2).div hY_meas).aestronglyMeasurable.congr
          ((hkm_ae.symm.and (ae_restrict_mem (half_measurable e))).mono fun y hy => by
            dsimp only [Pi.div_apply]; rw [hy.1, indicator_of_mem hy.2])
      have hmeas : AEStronglyMeasurable (fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y)) νh :=
        hflipX_meas.aestronglyMeasurable.mul hquot_aem
      refine (hk_sq_int_full.integrableOn.const_mul E.P⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
      have hr := S.score_identity_right hy
      have hYp : 0 < Y y := hr.1
      have hK_nn : 0 ≤ applyK μh (flip K) X y := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
        exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
      have hlt := OddReflection.score_strict E.admissible.right E.admissible.left
        (add_comm E.β E.γ ▸ hw) hr.2.1 hr.2.2.1 hr.2.2.2.2.2
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (div_nonneg (sq_nonneg _) hYp.le))]
      have hle : applyK μh (flip K) X y ≤ E.P⁻¹ * Y y := by
        rw [← div_eq_inv_mul, le_div_iff₀' hP]
        exact hlt.le
      calc applyK μh (flip K) X y * (k y ^ 2 / Y y)
          ≤ (E.P⁻¹ * Y y) * (k y ^ 2 / Y y) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hYp.le)
        _ = E.P⁻¹ * k y ^ 2 := by field_simp [hYp.ne']
    -- Apply Tonelli once to obtain the row bound and the transfer identity.
    let F : Space n × Space n → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ((half e).indicator X p.1 * K p.1 p.2 * (km p.2 ^ 2 / (half e).indicator Y p.2))
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (((hX_meas.comp measurable_fst).mul (S.conditional_measurable e)).mul
          ((hkm_meas.comp measurable_snd |>.pow_const 2).div (hY_meas.comp measurable_snd)))
    have htonelli : (∫⁻ x, ∫⁻ y, F (x, y) ∂νh ∂μh) = ∫⁻ y, ∫⁻ x, F (x, y) ∂μh ∂νh :=
      lintegral_lintegral_swap hF_meas.aemeasurable
    have hrhs_lint : (∫⁻ y, ∫⁻ x, F (x, y) ∂μh ∂νh) =
        ENNReal.ofReal (∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh) := by
      have hinner : ∀ᵐ y ∂νh, (∫⁻ x, F (x, y) ∂μh) =
          ENNReal.ofReal (applyK μh (flip K) X y * (k y ^ 2 / Y y)) := by
        filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
        have hr := S.score_identity_right hy
        have hYp : 0 < Y y := hr.1
        have hc_nn : 0 ≤ k y ^ 2 / Y y := div_nonneg (sq_nonneg _) hYp.le
        have hcongr : (∫⁻ x, F (x, y) ∂μh) =
            ∫⁻ x, ENNReal.ofReal (flip K y x * X x) * ENNReal.ofReal (k y ^ 2 / Y y) ∂μh := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
          dsimp only [F, flip]
          rw [indicator_of_mem hx, indicator_of_mem hy, ← hky, ← ENNReal.ofReal_mul' hc_nn]
          congr 1; ring
        have hmeas_x : AEMeasurable (fun x => ENNReal.ofReal (flip K y x * X x)) μh :=
          (ENNReal.measurable_ofReal.comp
            ((hflipK_meas.comp ((measurable_const (a := y)).prodMk measurable_id)).mul hX_meas)).aemeasurable.congr
            ((ae_restrict_mem (half_measurable e)).mono fun x hx => by
              dsimp only [Pi.mul_apply, Function.comp_def, Function.uncurry, id_eq]; rw [indicator_of_mem hx])
        rw [hcongr, lintegral_mul_const'' _ hmeas_x]
        have hnn_x : 0 ≤ᵐ[μh] fun x => flip K y x * X x := by
          filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
          exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
            (S.regU.pos x (by intro h0; simp [half, h0] at hx))
            (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hr.2.2.2.1 hnn_x, ← ENNReal.ofReal_mul' hc_nn]
        rfl
      rw [lintegral_congr_ae hinner]
      have hrhs_nn : 0 ≤ᵐ[νh] fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hK_nn : 0 ≤ applyK μh (flip K) X y := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
          exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
            (S.regU.pos x (by intro h0; simp [half, h0] at hx))
            (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
        exact mul_nonneg hK_nn (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
      exact (ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn).symm
    have hlhs_fin : (∫⁻ x, ∫⁻ y, F (x, y) ∂νh ∂μh) < ∞ := by
      rw [htonelli, hrhs_lint]; exact ENNReal.ofReal_lt_top
    have hrow_sq : ∀ᵐ x ∂μh, Integrable (fun y => K x y * (k y ^ 2 / Y y)) νh := by
      have hmeas_int : Measurable (fun x => ∫⁻ y, F (x, y) ∂νh) := hF_meas.lintegral_prod_right'
      filter_upwards [ae_restrict_mem (half_measurable e), ae_lt_top hmeas_int hlhs_fin.ne] with x hx hfin
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have hK_meas : Measurable (K x) := (S.conditional_measurable e).comp (measurable_const.prodMk measurable_id)
      have hquot_aem : AEStronglyMeasurable (fun y => k y ^ 2 / Y y) νh :=
        ((hkm_meas.pow_const 2).div hY_meas).aestronglyMeasurable.congr
          ((hkm_ae.symm.and (ae_restrict_mem (half_measurable e))).mono fun y hy => by
            dsimp only [Pi.div_apply]; rw [hy.1, indicator_of_mem hy.2])
      have haesm : AEStronglyMeasurable (fun y => K x y * (k y ^ 2 / Y y)) νh :=
        hK_meas.aestronglyMeasurable.mul hquot_aem
      refine ⟨haesm, ?_⟩
      rw [HasFiniteIntegral]
      have hfac : ENNReal.ofReal (X x) * (∫⁻ y, ‖K x y * (k y ^ 2 / Y y)‖ₑ ∂νh) =
          ∫⁻ y, F (x, y) ∂νh := by
        rw [← lintegral_const_mul'' _ haesm.enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, hkm_ae] with y hy hyx hky
        have hKp : 0 < K x y := conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))
        have hYp : 0 < Y y := (S.score_identity_right hy).1
        dsimp only [F]
        rw [indicator_of_mem hx, indicator_of_mem hy, ← hky,
          Real.enorm_eq_ofReal (mul_nonneg hKp.le (div_nonneg (sq_nonneg _) hYp.le)),
          ← ENNReal.ofReal_mul hXp.le]
        congr 1; ring
      have hXp_ne : ENNReal.ofReal (X x) ≠ 0 := (ENNReal.ofReal_pos.mpr hXp).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hXp_ne] at hfac
      exact hfin.ne hfac.symm
    have hlhs_lint : (∫⁻ x, ENNReal.ofReal (X x * applyK νh K (fun y => k y ^ 2 / Y y) x) ∂μh) =
        ENNReal.ofReal (∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh) := by
      rw [← hrhs_lint, ← htonelli]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), hrow_sq] with x hx hri
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have hnn_y : 0 ≤ᵐ[νh] fun y => K x y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
        exact mul_nonneg (conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le
          (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
      dsimp only [applyK]
      have hmeas_of : AEMeasurable (fun y => ENNReal.ofReal (K x y * (k y ^ 2 / Y y))) νh :=
        ENNReal.measurable_ofReal.comp_aemeasurable hri.1.aemeasurable
      rw [ENNReal.ofReal_mul hXp.le, ofReal_integral_eq_lintegral_ofReal hri hnn_y,
        ← lintegral_const_mul'' _ hmeas_of]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
      dsimp only [F]
      rw [indicator_of_mem hx, indicator_of_mem hy, ← hky, ← ENNReal.ofReal_mul hXp.le]
      congr 1; ring
    have hlhs_aesm : AEStronglyMeasurable (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) μh := by
      have h1 : StronglyMeasurable (fun x => ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh) :=
        ((S.conditional_measurable e).mul
          ((hkm_meas.comp measurable_snd |>.pow_const 2).div (hY_meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right'
      have h2 : (fun x => applyK νh K (fun y => k y ^ 2 / Y y) x) =
          fun x => ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh := by
        funext x
        dsimp only [applyK]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
        rw [indicator_of_mem hy, hky]
      have h2' : (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) =
          fun x => X x * ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh := by
        funext x; rw [congrFun h2 x]
      rw [h2']
      exact (hX_meas.aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem (half_measurable e)).mono fun x hx => indicator_of_mem hx X)).mul
        h1.aestronglyMeasurable
    have hlhs_nn : 0 ≤ᵐ[μh] fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x := by
      filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
      refine mul_nonneg (S.score_identity_left hx).1.le (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
      exact mul_nonneg (conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
        (S.regU.pos x (by intro h0; simp [half, h0] at hx))
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le
        (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
    have hlhs_int : Integrable (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) μh := by
      refine ⟨hlhs_aesm, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ x, ‖X x * applyK νh K (fun y => k y ^ 2 / Y y) x‖ₑ ∂μh) =
          ∫⁻ x, ENNReal.ofReal (X x * applyK νh K (fun y => k y ^ 2 / Y y) x) ∂μh :=
        lintegral_congr_ae (hlhs_nn.mono fun x hx => Real.enorm_eq_ofReal hx)
      rw [hcongr, hlhs_lint]
      exact ENNReal.ofReal_lt_top
    have htransfer : (∫ x, X x * applyK νh K (fun y => k y ^ 2 / Y y) x ∂μh) =
        ∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh := by
      have hof := ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn
      rw [hlhs_lint] at hof
      have hrhs_nn : 0 ≤ᵐ[νh] fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        refine mul_nonneg (integral_nonneg_of_ae ?_) (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
        filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
        exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hlhs_nn)
        (integral_nonneg_of_ae hrhs_nn)).mp hof
    refine ⟨Space n, inferInstance, μh, νh, K, X, Y, b, k, ?_, hmass, himage_eq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk_sq_int_full.integrableOn, himage_int, hlhs_int, hrhs_int, htransfer⟩
    · filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
      filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
      exact conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
        (S.regU.pos x (by intro h0; simp [half, h0] at hx))
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))
    · exact (ae_restrict_mem (half_measurable e)).mono fun x hx => (S.score_identity_left hx).1
    · exact (ae_restrict_mem (half_measurable e)).mono fun y hy => (S.score_identity_right hy).1
    · exact (ae_restrict_mem (half_measurable e)).mono fun x hx =>
        let h := S.score_identity_left hx; ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    · exact (ae_restrict_mem (half_measurable e)).mono fun y hy =>
        let h := S.score_identity_right hy; ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    · filter_upwards [ae_restrict_mem (half_measurable e), hrow_k, hrow_sq] with x hx hrk hrsq
      exact ⟨hrk.1, (S.score_identity_left hx).2.2.2.1, hrsq⟩

private lemma angularBound (hw : 0 < E.β + E.γ) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ v : Lp ℝ 2 S.probU, NonradialPart S.reflectIso v →
      E.P * E.Q * ‖(S.fullOp†) v‖ ^ 2 ≤ θ * ‖v‖ ^ 2 := by
  let M := (LinearMap.range S.pullU.toLinearMap)ᗮ
  let B := M.orthogonalProjectionOnto ∘L S.fullOp
  have hb : IsCompactOperator B := (compactFull S).clm_comp M.orthogonalProjectionOnto
  have adj (v : M) : (B†) v = (S.fullOp†) v := by
    unfold B
    rw [ContinuousLinearMap.adjoint_comp,
      Submodule.adjoint_orthogonalProjectionOnto]
    rfl
  have hPQ := mul_pos S.ids.P_pos S.ids.Q_pos
  refine ⟨E.P * E.Q * ‖B‖ ^ 2, ?_, ?_⟩
  · by_cases hB : 0 < ‖B‖
    · obtain ⟨v, hn, hmax⟩ := Riesz.compact_max hb hB
      have hv := Riesz.gram_top hB hn hmax
      rw [adj] at hv
      have hm : S.fullOp ((S.fullOp†) v) ∈ M := by
        refine (Submodule.mem_orthogonal _ _).mpr ?_
        rintro _ ⟨r, rfl⟩
        change ⟪S.pullU r, _⟫_ℝ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left, ← S.pullV_radOp_adj,
          ContinuousLinearMap.adjoint_inner_right, ← S.pullU_radOp]
        exact (Submodule.mem_orthogonal _ _).mp v.property _ ⟨_, rfl⟩
      have heig : S.fullOp ((S.fullOp†) v) = ‖B‖ ^ 2 • (v : Lp ℝ 2 S.probU) := by
        let z : M := ⟨_, hm⟩
        have he : z = ‖B‖ ^ 2 • v :=
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z).symm.trans hv
        exact congrArg Subtype.val he
      have hnr : ¬ Radial S.reflectIso v := by
        intro h
        obtain ⟨r, hr⟩ := S.ae_radial_of_radial h
        have hz := (Submodule.mem_orthogonal _ _).mp v.property v ⟨r, hr⟩
        rw [real_inner_self_eq_norm_sq, show ‖(v : Lp ℝ 2 S.probU)‖ = 1 from hn] at hz
        norm_num at hz
      unfold Radial at hnr
      push Not at hnr
      obtain ⟨e, he, hne⟩ := hnr
      let u := (v : Lp ℝ 2 S.probU) - S.reflectIso e v
      have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have ho : S.reflectIso e u = -u := by
        simp only [u, map_sub, S.reflectIso_twice, neg_sub]
      let w := (S.fullOp†) u
      have hwo : S.reflectIsoV e w = -w := by
        unfold w
        rw [S.reflectIsoV_fullOp_adj, ho, map_neg]
      have hwv : S.fullOp w = ‖B‖ ^ 2 • u := by
        unfold w u
        rw [map_sub, map_sub, ← S.reflectIsoV_fullOp_adj, ← S.reflectIso_fullOp,
          heig, map_smul, smul_sub]
      have hwn : ‖w‖ ^ 2 = ‖B‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪(S.fullOp†) u, w⟫_ℝ = _
        rw [ContinuousLinearMap.adjoint_inner_left, hwv, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      have hp : 0 < E.P * E.Q * ‖w‖ ^ 2 / 2 := by
        rw [hwn]
        have := norm_pos_iff.mpr hu
        positivity
      obtain ⟨d⟩ := oddChamber S hw e he w hwo
      have ht := d.strict S.ids.P_pos S.ids.Q_pos E.admissible.left E.admissible.right hw hp
      rw [hwv, smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hPQ.le (sq_nonneg _)), mul_pow, hwn] at ht
      rw [hwn] at hp
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [one_mul]
      linarith only [ht]
    · rw [le_antisymm (le_of_not_gt hB) (norm_nonneg B)]
      norm_num
  · intro v hv
    have hm : v ∈ M := by
      refine (Submodule.mem_orthogonal _ _).mpr ?_
      rintro _ ⟨r, rfl⟩
      rw [real_inner_comm]
      exact hv _ (S.pullU_radial r)
    have hl := (B†).le_opNorm (⟨v, hm⟩ : M)
    rw [adj, LinearIsometryEquiv.norm_map] at hl
    rw [mul_assoc (E.P * E.Q) (‖B‖ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ hPQ.le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hl 2

end Angular

private lemma unshift {U W : Space n → ℝ} {c : Space n}
    (h : (fun x => U (x + c)) =ᵐ[volume] W) :
    U =ᵐ[volume] fun x => W (x - c) := by
  have hm := (measurePreserving_sub_right (volume : Measure (Space n)) c).quasiMeasurePreserving
  filter_upwards [hm.ae_eq_comp h] with x hx
  simpa only [Function.comp_def, sub_add_cancel] using hx

private lemma moveMorse {e : BareExponents n} {U V : Space n → ℝ}
    (S : CenteredSolution e.toGlobal) {c : Space n} (hw : 0 < e.β + e.γ → c = 0)
    (hu : (fun x => U (x + c)) =ᵐ[volume] S.U)
    (hv : (fun x => V (x + c)) =ᵐ[volume] S.V)
    (hs : e.P * e.Q * S.cylSecond ≤ 1) : RadialMorseTest e U V := by
  refine morse_of_orbit e ((isBarePotentialSystem_iff_global_solves e _ _).mpr S.toSolves)
    (radialMorse_of_cylSecond_le_one S hs) ⟨1, c, one_pos, hw, ?_, ?_⟩
  · simp only [one_smul, Real.one_rpow, one_mul]
    exact unshift hu
  · simp only [one_smul, Real.one_rpow, one_mul]
    exact unshift hv

/-- In the second variation use the supplied pair throughout, including when
choosing the translated representative. -/
theorem bare_optimizer_morse (e : BareExponents n)
    (F_raw G_raw : EuclideanSpace ℝ (Fin n) → ℝ) (hFG_raw : IsBareExtremal e F_raw G_raw) :
    let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
    RadialMorseTest e (fun x => E ^ (1 / (e.P + 1)) * F_raw x ^ (e.p - 1))
      (fun y => E ^ (1 / (e.Q + 1)) * G_raw y ^ (e.q - 1)) := by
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
    rw [show S.mass = ∫ x, S.U x ^ (e.P + 1) from S.engU_real_univ]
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
  have hsec_le : e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1 :=
    centeredExtremizer_cylSecond_le_one e S hFG₀ hext₀ hC_pos hE_pos rfl hmass_eq hpair_eq
      hF₀_inv hG₀_inv hU_pow hV_pow

  have hc : (sharpSWConstant e).toReal = C_val := by
    rw [sharpSWConstant_eq_global_sharp]
    exact (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext_raw).1.symm
  rw [hc]
  exact moveMorse S hx₁w hU_ae hV_ae hsec_le

/-! ## Isometries for the original physical laws -/

private abbrev law (d : ℝ) (W : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => (ENNReal.ofReal (∫ z, W z ^ (d + 1)))⁻¹ * ‖W x‖ₑ ^ (d + 1))

private structure Frame (e : BareExponents n) (U V : Space n → ℝ) where
  S : CenteredSolution e.toGlobal
  c : Space n
  w : 0 < e.β + e.γ → c = 0
  hu : (fun x => U (x + c)) =ᵐ[volume] S.U
  hv : (fun x => V (x + c)) =ᵐ[volume] S.V
  test : RadialMorseTest e U V → e.P * e.Q * S.cylSecond = 1

private lemma chooseFrame (e : BareExponents n) {U V : Space n → ℝ}
    (hs : IsBarePotentialSystem e U V) : Nonempty (Frame e U V) := by
  by_cases hm : RadialMorseTest e U V
  · obtain ⟨c, S, hw, hu, hv, ht⟩ := centeredSolution_of_radialMorse e hs hm
    exact ⟨S, c, hw, hu, hv, fun _ => ht⟩
  have h := (isBarePotentialSystem_iff_global_solves e U V).mp hs
  by_cases hw : 0 < e.β + e.γ
  · obtain ⟨S, hu, hv⟩ := CenteredSolution.ofWeighted e.toGlobal hw h
    exact ⟨S, 0, fun _ => rfl, by simpa using hu, by simpa using hv, fun ht => (hm ht).elim⟩
  · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
    have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
    obtain ⟨c, S, hu, hv, _⟩ := CenteredSolution.ofUnweighted e.toGlobal hβ hγ h
    exact ⟨S, c, fun hh => (hw hh).elim, hu, hv, fun ht => (hm ht).elim⟩

private lemma shiftLaw (d : ℝ) {W Z : Space n → ℝ} {c : Space n}
    (h : (fun x => W (x + c)) =ᵐ[volume] Z) :
    MeasurePreserving (fun x => x + c) (law d Z) (law d W) := by
  have hm : (∫ x, W x ^ (d + 1)) = ∫ x, Z x ^ (d + 1) := by
    rw [← integral_add_right_eq_self (fun x => W x ^ (d + 1)) c]
    exact integral_congr_ae (h.mono fun _ hx => congrArg (· ^ (d + 1)) hx)
  refine ⟨measurable_add_const c, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_add_const c) hs, law, law,
    withDensity_apply _ ((measurable_add_const c) hs), withDensity_apply _ hs, hm]
  rw [← (measurePreserving_add_right (volume : Measure (Space n)) c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) _ s]
  exact lintegral_congr_ae ((ae_restrict_of_ae h).mono fun x hx => by
    dsimp only at hx ⊢
    rw [hx])

private def shiftIso {c : Space n} {μ ν : Measure (Space n)}
    (h : MeasurePreserving (fun x => x + c) μ ν) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ _ h) ?_
  have hg : MeasurePreserving (fun y => y - c) ν μ := by
    refine ⟨measurable_sub_const c, ?_⟩
    rw [← h.map_eq, Measure.map_map (measurable_sub_const c) (measurable_add_const c)]
    simp [Function.comp_def]
  intro g
  refine ⟨Lp.compMeasurePreserving _ hg g, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hg g) h,
    h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hg)] with x h1 h2
  exact h1.trans (by simpa only [Function.comp_def, add_sub_cancel_right] using h2)

namespace Frame
variable {e : BareExponents n} {U V : Space n → ℝ} (A : Frame e U V)

private lemma mpU : MeasurePreserving (fun x => x + A.c) A.S.probU (law e.P U) := by
  have h := shiftLaw e.P A.hu
  have h0 : law e.P A.S.U = A.S.probU := by
    rw [A.S.probU_eq_withDensity, show A.S.mass = ∫ x, A.S.U x ^ (e.P + 1) from A.S.engU_real_univ]
    rfl
  rwa [h0] at h

private lemma mpV : MeasurePreserving (fun x => x + A.c) A.S.probV (law e.Q V) := by
  have h := shiftLaw e.Q A.hv
  have h0 : law e.Q A.S.V = A.S.probV := by
    rw [← A.S.swap_probU, A.S.swap.probU_eq_withDensity,
      show A.S.swap.mass = ∫ x, A.S.V x ^ (e.Q + 1) from A.S.swap.engU_real_univ]
    rfl
  rwa [h0] at h

private def L := shiftIso A.mpU
private def R := shiftIso A.mpV

private lemma lae (u : Lp ℝ 2 (law e.P U)) :
    ∀ᵐ x ∂volume, A.L u x = u (x + A.c) :=
  A.S.volume_ac_probU.ae_le (Lp.coeFn_compMeasurePreserving u A.mpU)

private lemma rae (v : Lp ℝ 2 (law e.Q V)) :
    ∀ᵐ x ∂volume, A.R v x = v (x + A.c) :=
  A.S.volume_ac_probV.ae_le (Lp.coeFn_compMeasurePreserving v A.mpV)

private def C : Lp ℝ 2 (law e.Q V) →L[ℝ] Lp ℝ 2 (law e.P U) :=
  A.L.symm.toLinearIsometry.toContinuousLinearMap.comp
    (A.S.fullOp.comp A.R.toLinearIsometry.toContinuousLinearMap)

private def D : Lp ℝ 2 (law e.P U) →L[ℝ] Lp ℝ 2 (law e.Q V) :=
  A.R.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A.S.fullOp†).comp A.L.toLinearIsometry.toContinuousLinearMap)

private lemma lc (v : Lp ℝ 2 (law e.Q V)) : A.L (A.C v) = A.S.fullOp (A.R v) :=
  A.L.apply_symm_apply _

private lemma rd (u : Lp ℝ 2 (law e.P U)) : A.R (A.D u) = (A.S.fullOp†) (A.L u) :=
  A.R.apply_symm_apply _

private lemma adj : A.D = (A.C†) := by
  ext u : 1
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, ← A.R.inner_map_map (A.D u), A.rd,
    ← A.L.inner_map_map u (A.C v), A.lc, ContinuousLinearMap.adjoint_inner_left]

private lemma cpt : IsCompactOperator A.C :=
  ((compactFull A.S).comp_clm A.R.toLinearIsometry.toContinuousLinearMap).clm_comp
    A.L.symm.toLinearIsometry.toContinuousLinearMap

private lemma aeShift {p : Space n → Prop} (c : Space n)
    (h : ∀ᵐ x ∂volume, p (x + c)) : ∀ᵐ x ∂volume, p x := by
  filter_upwards [(measurePreserving_sub_right volume c).quasiMeasurePreserving.ae h] with x hx
  simpa only [sub_add_cancel] using hx

private lemma row (v : Lp ℝ 2 (law e.Q V)) :
    ∀ᵐ x ∂volume, A.C v x =
      (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * v y)) / U x := by
  refine aeShift A.c ?_
  filter_upwards [A.lae (A.C v), A.hu, fullOp_bare_ae A.S (A.R v)] with x hx hz h
  rw [← hx, A.lc, h, hz]
  congr 1
  rw [← integral_add_right_eq_self
    (fun y => swKernel n e.α e.β e.γ (x + A.c) y * (V y ^ e.Q * v y)) A.c]
  refine integral_congr_ae ?_
  filter_upwards [A.hv, A.rae v] with y hy ha
  rw [hy, ha]
  by_cases hw : 0 < e.β + e.γ
  · simp [A.w hw]
  · have hb : e.β = 0 := by linarith [e.hβ, e.hγ]
    have hg : e.γ = 0 := by linarith [e.hβ, e.hγ]
    simp [swKernel, hb, hg, add_sub_add_right_eq_sub]

private lemma col (u : Lp ℝ 2 (law e.P U)) :
    ∀ᵐ x ∂volume, A.D u x =
      (∫ y, swKernel n e.α e.γ e.β x y * (U y ^ e.P * u y)) / V x := by
  refine aeShift A.c ?_
  filter_upwards [A.rae (A.D u), A.hv, fullOp_adj_bare_ae A.S (A.L u)] with x hx hz h
  rw [← hx, A.rd, h, hz]
  congr 1
  rw [← integral_add_right_eq_self
    (fun y => swKernel n e.α e.γ e.β (x + A.c) y * (U y ^ e.P * u y)) A.c]
  refine integral_congr_ae ?_
  filter_upwards [A.hu, A.lae u] with y hy ha
  rw [hy, ha]
  by_cases hw : 0 < e.β + e.γ
  · simp [A.w hw]
  · have hb : e.β = 0 := by linarith [e.hβ, e.hγ]
    have hg : e.γ = 0 := by linarith [e.hβ, e.hγ]
    simp [swKernel, hb, hg, add_sub_add_right_eq_sub]

include A in
private lemma probs : IsProbabilityMeasure (law e.P U) ∧ IsProbabilityMeasure (law e.Q V) := by
  have := A.S.probU_prob
  have := A.S.probV_prob
  rw [← A.mpU.map_eq, ← A.mpV.map_eq]
  exact ⟨Measure.isProbabilityMeasure_map A.mpU.measurable.aemeasurable,
    Measure.isProbabilityMeasure_map A.mpV.measurable.aemeasurable⟩

private def liftU := A.L.symm.toLinearIsometry.comp A.S.pullU

private def liftV := A.R.symm.toLinearIsometry.comp A.S.pullV

private lemma liftU_ae (g : Riesz.L2 A.S.radMu) :
    ∀ᵐ z ∂volume, A.liftU g z = g ‖z - A.c‖ := by
  refine aeShift A.c ?_
  have hl : A.L (A.liftU g) = A.S.pullU g := A.L.apply_symm_apply _
  filter_upwards [A.lae (A.liftU g), A.S.volume_ac_probU.ae_le (A.S.pullU_ae g)] with z hz hg
  rw [← hz, hl, hg, add_sub_cancel_right]

private lemma radialU (u : Lp ℝ 2 (law e.P U)) :
    (∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, u z = g ‖z - A.c‖) ↔
      ∃ g : Riesz.L2 A.S.radMu, A.liftU g = u := by
  constructor
  · rintro ⟨g, hg, hu⟩
    have he : (A.L u : Space n → ℝ) =ᵐ[A.S.probU] g ∘ norm := by
      apply A.S.probU_ac.ae_eq
      filter_upwards [A.lae u, (measurePreserving_add_right volume A.c).quasiMeasurePreserving.ae hu]
        with z hz hz'
      rw [hz, hz', add_sub_cancel_right, Function.comp_apply]
    have hm : MemLp g 2 A.S.radMu := by
      rw [CenteredSolution.radMu, memLp_map_measure_iff hg.aestronglyMeasurable measurable_norm.aemeasurable]
      exact (Lp.memLp _).ae_eq he
    refine ⟨hm.toLp g, A.L.injective ?_⟩
    have hj : A.L (A.liftU (hm.toLp g)) = A.S.pullU (hm.toLp g) := A.L.apply_symm_apply _
    rw [hj]
    have mp : MeasurePreserving norm A.S.probU A.S.radMu := ⟨measurable_norm, rfl⟩
    apply Lp.ext
    filter_upwards [A.S.pullU_ae (hm.toLp g),
      mp.quasiMeasurePreserving.ae hm.coeFn_toLp, he] with z hz h1 h2
    exact hz.trans (h1.trans h2.symm)
  · rintro ⟨g, rfl⟩
    exact ⟨g, (Lp.stronglyMeasurable g).measurable, A.liftU_ae g⟩

private lemma liftV_ae (g : Riesz.L2 A.S.radNu) :
    ∀ᵐ z ∂volume, A.liftV g z = g ‖z - A.c‖ := by
  refine aeShift A.c ?_
  have hl : A.R (A.liftV g) = A.S.pullV g := A.R.apply_symm_apply _
  filter_upwards [A.rae (A.liftV g), A.S.volume_ac_probV.ae_le (A.S.pullV_ae g)] with z hz hg
  rw [← hz, hl, hg, add_sub_cancel_right]

private lemma radialV (u : Lp ℝ 2 (law e.Q V)) :
    (∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, u z = g ‖z - A.c‖) ↔
      ∃ g : Riesz.L2 A.S.radNu, A.liftV g = u := by
  constructor
  · rintro ⟨g, hg, hu⟩
    have he : (A.R u : Space n → ℝ) =ᵐ[A.S.probV] g ∘ norm := by
      apply A.S.probV_ac.ae_eq
      filter_upwards [A.rae u, (measurePreserving_add_right volume A.c).quasiMeasurePreserving.ae hu]
        with z hz hz'
      rw [hz, hz', add_sub_cancel_right, Function.comp_apply]
    have hm : MemLp g 2 A.S.radNu := by
      rw [CenteredSolution.radNu, memLp_map_measure_iff hg.aestronglyMeasurable measurable_norm.aemeasurable]
      exact (Lp.memLp _).ae_eq he
    refine ⟨hm.toLp g, A.R.injective ?_⟩
    have hj : A.R (A.liftV (hm.toLp g)) = A.S.pullV (hm.toLp g) := A.R.apply_symm_apply _
    rw [hj]
    have mp : MeasurePreserving norm A.S.probV A.S.radNu := ⟨measurable_norm, rfl⟩
    apply Lp.ext
    filter_upwards [A.S.pullV_ae (hm.toLp g),
      mp.quasiMeasurePreserving.ae hm.coeFn_toLp, he] with z hz h1 h2
    exact hz.trans (h1.trans h2.symm)
  · rintro ⟨g, rfl⟩
    exact ⟨g, (Lp.stronglyMeasurable g).measurable, A.liftV_ae g⟩

private lemma cLift (v : Riesz.L2 A.S.radNu) :
    A.C (A.liftV v) = A.liftU (A.S.radOp v) := by
  apply A.L.injective
  rw [A.lc, show A.R (A.liftV v) = A.S.pullV v from A.R.apply_symm_apply _,
    ← A.S.pullU_radOp]
  exact (A.L.apply_symm_apply _).symm

private lemma dLift (u : Riesz.L2 A.S.radMu) :
    A.D (A.liftU u) = A.liftV ((A.S.radOp†) u) := by
  apply A.R.injective
  rw [A.rd, show A.L (A.liftU u) = A.S.pullU u from A.L.apply_symm_apply _,
    ← A.S.pullV_radOp_adj]
  exact (A.R.apply_symm_apply _).symm

private lemma nonrad (u : Lp ℝ 2 (law e.P U)) :
    (∀ k : Lp ℝ 2 (law e.P U), (∃ g : ℝ → ℝ, Measurable g ∧
      ∀ᵐ z ∂volume, k z = g ‖z - A.c‖) → ⟪u, k⟫_ℝ = 0) ↔
      OddReflection.NonradialPart A.S.reflectIso (A.L u) := by
  constructor
  · intro h v hv
    obtain ⟨f, rfl⟩ := A.S.ae_radial_of_radial hv
    have hr := h (A.liftU f) ((A.radialU _).mpr ⟨_, rfl⟩)
    rw [← A.L.inner_map_map, show A.L (A.liftU f) = A.S.pullU f from A.L.apply_symm_apply _] at hr
    exact hr
  · intro h k hk
    obtain ⟨f, rfl⟩ := (A.radialU k).mp hk
    rw [← A.L.inner_map_map, show A.L (A.liftU f) = A.S.pullU f from A.L.apply_symm_apply _]
    exact h _ (A.S.pullU_radial f)

private def graph : Lp ℝ 2 A.S.probU →ₗ[ℝ] Lp ℝ 2 (law e.P U) × Lp ℝ 2 (law e.Q V) :=
  A.L.symm.toLinearEquiv.toLinearMap.prod
    (e.P • (A.R.symm.toLinearEquiv.toLinearMap.comp (A.S.fullOp†).toLinearMap))

private lemma graph_inj : Function.Injective A.graph :=
  fun _ _ h => A.L.symm.injective (congrArg Prod.fst h)

private def K := A.S.linKer.map A.graph

private lemma memK (z : Lp ℝ 2 (law e.P U) × Lp ℝ 2 (law e.Q V)) :
    z ∈ A.K ↔ z.1 = e.Q • A.C z.2 ∧ z.2 = e.P • A.D z.1 := by
  have eq (x : Lp ℝ 2 A.S.probU) :
      (A.graph x).2 = e.P • A.D (A.graph x).1 := by
    change e.P • A.R.symm ((A.S.fullOp†) x) =
      e.P • A.R.symm ((A.S.fullOp†) (A.L (A.L.symm x)))
    rw [A.L.apply_symm_apply]
  have iff (w : Lp ℝ 2 (law e.P U) × Lp ℝ 2 (law e.Q V))
      (hw : w.2 = e.P • A.D w.1) :
      w.1 = e.Q • A.C w.2 ↔ A.L w.1 ∈ A.S.linKer := by
    rw [A.S.mem_linKer_iff, ← A.L.injective.eq_iff, map_smul, A.lc, hw, map_smul, A.rd,
      map_smul, smul_smul, mul_comm e.Q, BareExponents.toGlobal_P, BareExponents.toGlobal_Q]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(iff _ (eq x)).mpr ?_, eq x⟩
    change A.L (A.L.symm x) ∈ _
    rwa [A.L.apply_symm_apply]
  · rintro ⟨h1,h2⟩
    refine ⟨A.L z.1, (iff _ h2).mp h1, Prod.ext (A.L.symm_apply_apply _) ?_⟩
    exact h2.symm

end Frame

/-! ## Eigenvectors at successive variational levels -/

section Gram

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]

private lemma gramSwap (T : J →L[ℝ] H) (x y : H) :
    ⟪T ((T†) x),y⟫_ℝ = ⟪x,T ((T†) y)⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

private lemma gramOrtho {T : J →L[ℝ] H} {a x : H} {s : ℝ}
    (ha : T ((T†) a) = s • a) (hx : ⟪x,a⟫_ℝ = 0) :
    ⟪T ((T†) x),a⟫_ℝ = 0 := by
  rw [gramSwap, ha, real_inner_smul_right, hx, mul_zero]

private lemma gramValue {T : J →L[ℝ] H} {x : H} {s : ℝ}
    (hx : ‖x‖ = 1) (he : T ((T†) x) = s • x) : ‖(T†) x‖ ^ 2 = s := by
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, he,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]

/-- The Rayleigh maximum on a closed invariant subspace is an eigenvalue
of the ambient Gram operator, including for a zero restriction. -/
private lemma gramMaximum (T : J →L[ℝ] H) (M : Submodule ℝ H) [CompleteSpace M]
    {x : H} {s : ℝ} (hx : x ∈ M) (hn : ‖x‖ = 1) (he : ‖(T†) x‖ ^ 2 = s)
    (hi : T ((T†) x) ∈ M) (hb : ∀ y ∈ M, ‖y‖ = 1 → ‖(T†) y‖ ^ 2 ≤ s) :
    T ((T†) x) = s • x := by
  let B := M.orthogonalProjectionOnto ∘L T
  have adj (u : M) : (B†) u = (T†) (u : H) := by
    unfold B
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
    rfl
  let u : M := ⟨x,hx⟩
  have hu : ‖u‖ = 1 := hn
  have hau : (B†) u = (T†) x := adj u
  have hmax : ‖(B†) u‖ = ‖B‖ := by
    apply le_antisymm
    · simpa only [hu, mul_one, LinearIsometryEquiv.norm_map] using (B†).le_opNorm u
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B, hau]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro y hy
    rw [adj]
    have hs := (hb y y.property hy).trans_eq he.symm
    nlinarith [norm_nonneg ((T†) x)]
  by_cases hp : 0 < ‖B‖
  · have hg := Riesz.gram_top hp hu hmax
    have hs : ‖B‖ ^ 2 = s := by rw [← hmax, hau, he]
    rw [hau, hs] at hg
    let v : M := ⟨T ((T†) x),hi⟩
    have hv : v = s • u :=
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v).symm.trans hg
    exact congrArg Subtype.val hv
  have hz : (T†) x = 0 := norm_eq_zero.mp
    (by rw [← hau, hmax]; exact le_antisymm (le_of_not_gt hp) (norm_nonneg B))
  rw [hz, norm_zero, zero_pow (by decide)] at he
  rw [hz, map_zero, ← he, zero_smul]

private lemma gramLine {T : J →L[ℝ] H} {a : H} {s : ℝ} (hn : ‖a‖ = 1)
    (ha : T ((T†) a) = s • a)
    (hb : ∀ u, ‖u‖ = 1 → ⟪u,a⟫_ℝ = 0 → T ((T†) u) = s • u → False) (x : H) :
    T ((T†) x) = s • x ↔ x ∈ ℝ ∙ a := by
  constructor
  · intro he
    let r := ⟪x,a⟫_ℝ
    let w := x - r • a
    have ho : ⟪w,a⟫_ℝ = 0 := by
      unfold w r
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
        one_pow, mul_one, sub_self]
    have hw : T ((T†) w) = s • w := by
      unfold w
      rw [map_sub, map_sub, map_smul, map_smul, he, ha, smul_sub, smul_comm r]
    by_cases hw0 : w = 0
    · exact Submodule.mem_span_singleton.mpr ⟨r, (sub_eq_zero.mp hw0).symm⟩
    exfalso
    apply hb (‖w‖⁻¹ • w)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    · rw [real_inner_smul_left, ho, mul_zero]
    rw [map_smul, map_smul, hw, smul_comm]
  intro hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, map_smul, ha, smul_comm]

private lemma firstTwoLines (T : J →L[ℝ] H) (a f : H) (s : ℝ)
    (ha : ‖a‖ = 1) (h1 : T ((T†) a) = a)
    (hf : ‖f‖ = 1) (ho : ⟪f,a⟫_ℝ = 0) (he : ‖(T†) f‖ ^ 2 = s) (hs : s < 1)
    (hb : ∀ u, ⟪u,a⟫_ℝ = 0 → ‖u‖ = 1 →
      ‖(T†) u‖ ^ 2 ≤ s ∧ (⟪u,f⟫_ℝ = 0 → ‖(T†) u‖ ^ 2 < s)) :
    T ((T†) f) = s • f ∧
    ∀ x, (T ((T†) x) = x ↔ x ∈ ℝ ∙ a) ∧ (T ((T†) x) = s • x ↔ x ∈ ℝ ∙ f) := by
  have h1' : T ((T†) a) = (1:ℝ) • a := by rw [one_smul, h1]
  have h2 : T ((T†) f) = s • f := by
    apply gramMaximum T (ℝ ∙ a)ᗮ (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho) hf he
    · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (gramOrtho h1' ho)
    intro y hy hn
    exact (hb y (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy) hn).1
  refine ⟨h2, fun x => ⟨?_, ?_⟩⟩
  · have h := gramLine ha h1' (fun u hu hv hw =>
      (gramValue hu hw).not_lt ((hb u hv hu).1.trans_lt hs)) x
    rwa [one_smul] at h
  apply gramLine hf h2 _ x
  intro u hu hv hw
  have hu' : ⟪u,a⟫_ℝ = 0 := by
    have e := gramSwap T u a
    rw [hw, h1, real_inner_smul_left] at e
    exact (mul_eq_zero.mp (show (s - 1) * ⟪u,a⟫_ℝ = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hs.ne)
  exact (gramValue hu hw).not_lt ((hb u hu' hu).2 hv)

private lemma thirdEigen {T : J →L[ℝ] H} {a f g : H} {s t : ℝ}
    (h1 : T ((T†) a) = a) (h2 : T ((T†) f) = s • f)
    (ht : ∀ y, ‖y‖ = 1 → ⟪y,a⟫_ℝ = 0 → ⟪y,f⟫_ℝ = 0 → ‖(T†) y‖ ^ 2 ≤ t)
    (hg : ‖g‖ = 1) (ha : ⟪g,a⟫_ℝ = 0) (hf : ⟪g,f⟫_ℝ = 0) (he : ‖(T†) g‖ ^ 2 = t) :
    T ((T†) g) = t • g := by
  let M := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ f)ᗮ
  have closed : IsClosed (M : Set H) :=
    (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
  let : CompleteSpace M := closed.completeSpace_coe
  have h1' : T ((T†) a) = (1:ℝ) • a := by rw [one_smul, h1]
  apply gramMaximum T M _ hg he
  · exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (gramOrtho h1' ha),
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (gramOrtho h2 hf)⟩
  · intro y hy hn
    exact ht y hn (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy.1)
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy.2)
  exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ha,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hf⟩

end Gram

/-- Three disjoint intervals of positive mass prevent a two-dimensional
space from containing every radial function. -/
private lemma radialThirdUnit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfull : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b))
    (a f : Riesz.L2 μ) (ha : ‖a‖ = 1) (hf : ‖f‖ = 1)
    (ho : ⟪f,a⟫_ℝ = 0) (hu : ∀ᵐ r ∂μ, a r = 1) :
    ∃ g : Riesz.L2 μ, ‖g‖ = 1 ∧ ⟪g,a⟫_ℝ = 0 ∧ ⟪g,f⟫_ℝ = 0 := by
  by_contra hn
  have decomp (u : Riesz.L2 μ) :
      u = ⟪u,a⟫_ℝ • a + ⟪u,f⟫_ℝ • f := by
    by_contra he
    let w := u - (⟪u,a⟫_ℝ • a + ⟪u,f⟫_ℝ • f)
    have hw : w ≠ 0 := sub_ne_zero.mpr he
    have ho' : ⟪a,f⟫_ℝ = 0 := (real_inner_comm _ _).trans ho
    refine hn ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · unfold w
      rw [real_inner_smul_left, inner_sub_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, ha, ho]
      ring
    unfold w
    rw [real_inner_smul_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hf, ho']
    ring
  have repr (s : Set ℝ) (hs : MeasurableSet s) :
      ∃ c d : ℝ, ∀ᵐ r ∂μ, s.indicator (fun _ => (1:ℝ)) r = c + d * f r := by
    let u := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)
    let c := ⟪u,a⟫_ℝ
    let d := ⟪u,f⟫_ℝ
    have he : u = c • a + d • f := decomp u
    have hi : (u : ℝ → ℝ) =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    refine ⟨c,d,?_⟩
    filter_upwards [hi, hu, Lp.coeFn_add (c • a) (d • f), Lp.coeFn_smul c a,
      Lp.coeFn_smul d f] with r hr hr' h1 h2 h3
    rw [← hr, he, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, hr',
      smul_eq_mul, smul_eq_mul, mul_one]
  obtain ⟨c,d,h1⟩ := repr (Ioo 0 1) measurableSet_Ioo
  obtain ⟨b,e,h2⟩ := repr (Ioo 1 2) measurableSet_Ioo
  have pick (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (hfull x y hx hxy).ne'
      (ae_restrict_of_ae (h1.and h2))
  obtain ⟨r,hr,hr₁,hr₂⟩ := pick 0 1 le_rfl one_pos
  obtain ⟨s,hs,hs₁,hs₂⟩ := pick 1 2 zero_le_one (by norm_num)
  obtain ⟨t,ht,ht₁,ht₂⟩ := pick 2 3 (by norm_num) (by norm_num)
  have hr' : r ∉ Ioo (1:ℝ) 2 := fun h => hr.2.not_gt h.1
  have hs' : s ∉ Ioo (0:ℝ) 1 := fun h => h.2.not_gt hs.1
  have ht' : t ∉ Ioo (0:ℝ) 1 := fun h => by linarith [h.2,ht.1]
  have ht'' : t ∉ Ioo (1:ℝ) 2 := fun h => h.2.not_gt ht.1
  rw [indicator_of_mem hr] at hr₁
  rw [indicator_of_notMem hr'] at hr₂
  rw [indicator_of_mem hs] at hs₂
  rw [indicator_of_notMem hs'] at hs₁
  rw [indicator_of_notMem ht'] at ht₁
  rw [indicator_of_notMem ht''] at ht₂
  have hd : d ≠ 0 := by intro hz; rw [hz, zero_mul] at hr₁ ht₁; linarith
  have hst : f s = f t := mul_left_cancel₀ hd (by linarith [hs₁, ht₁] : d * f s = d * f t)
  rw [hst] at hs₂
  linarith

private lemma thirdLevel {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (T : J →L[ℝ] H) (hT : IsCompactOperator T) (a b : H) (s : ℝ) (hp : 0 < s)
    (h : ∀ u, ‖u‖ = 1 → ⟪u, a⟫_ℝ = 0 → ⟪u, b⟫_ℝ = 0 → ‖(T†) u‖ ^ 2 < s) :
    ∃ t : ℝ, 0 ≤ t ∧ t < s ∧
      (∀ u, ‖u‖ = 1 → ⟪u, a⟫_ℝ = 0 → ⟪u, b⟫_ℝ = 0 → ‖(T†) u‖ ^ 2 ≤ t) ∧
      (0 < t → ∃ u, ‖u‖ = 1 ∧ ⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 ∧ ‖(T†) u‖ ^ 2 = t) := by
  let M := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ
  have closed : IsClosed (M : Set H) :=
    (Submodule.isClosed_orthogonal _).inter (Submodule.isClosed_orthogonal _)
  let : CompleteSpace M := closed.completeSpace_coe
  let B := M.orthogonalProjectionOnto ∘L T
  have adj (u : M) : (B†) u = (T†) u := by
    unfold B
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
    rfl
  have hit (hB : 0 < ‖B‖ ^ 2) :
      ∃ u, ‖u‖ = 1 ∧ ⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 ∧ ‖(T†) u‖ ^ 2 = ‖B‖ ^ 2 := by
    have hb : 0 < ‖B‖ := (norm_nonneg B).lt_of_ne (by intro hz; rw [← hz] at hB; norm_num at hB)
    obtain ⟨u, hn, he⟩ := Riesz.compact_max (hT.clm_comp M.orthogonalProjectionOnto) hb
    rw [adj] at he
    exact ⟨u, hn, Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property.1,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property.2, congrArg (· ^ 2) he⟩
  refine ⟨‖B‖ ^ 2, sq_nonneg _, ?_, ?_, hit⟩
  · by_cases hb : 0 < ‖B‖ ^ 2
    · obtain ⟨u, hn, ha, hc, he⟩ := hit hb
      exact he.symm.trans_lt (h u hn ha hc)
    exact (le_of_not_gt hb).trans_lt hp
  intro u hn ha hb
  have hm : u ∈ M := ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ha,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hb⟩
  have hl := (B†).le_opNorm (⟨u, hm⟩ : M)
  rw [adj, LinearIsometryEquiv.norm_map, show ‖(⟨u, hm⟩ : M)‖ = 1 from hn, mul_one] at hl
  exact pow_le_pow_left₀ (norm_nonneg _) hl 2

/-! ## The three radial levels, counted with multiplicity -/
open private expIsoU_centered_iff cylOp_adj_expIsoU_norm from HlsLean.Foundations.MainUpgrades

private lemma radialPeak {e : BareExponents n} (S : CenteredSolution e.toGlobal) :
    ∃ f : Riesz.L2 S.radMu, Riesz.Centered f ∧ ‖f‖ = 1 ∧
      ‖(S.radOp†) f‖ ^ 2 = S.cylSecond ∧ S.cylSecond < 1 ∧
      ∀ u : Riesz.L2 S.radMu, Riesz.Centered u → ‖u‖ = 1 →
        ‖(S.radOp†) u‖ ^ 2 ≤ S.cylSecond ∧
        (⟪u, f⟫_ℝ = 0 → ‖(S.radOp†) u‖ ^ 2 < S.cylSecond) := by
  have := S.radMu_prob
  have := S.radNu_prob
  have := S.radMu_nullSingleton
  have := S.radNu_nullSingleton
  rcases le_total e.α 2 with ha | ha
  · let D := S.radialData ha
    obtain ⟨_, _, _, f, hf, hn, _, he, hb⟩ := Riesz.second_radial S.radLaw S.radKernel_meas
      D.positive S.radOp_represents S.radOp_compact D.hardy_positive
    rw [cylSecond_eq_radialData_second ha S]
    refine ⟨f, hf, hn, congrArg (· ^ 2) he, D.second_lt, ?_⟩
    intro u hu hm
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hb _ hu hm).1 2, (hb _ hu hm).2⟩
  · have := S.cylMu_prob
    have := S.cylNu_prob
    have := S.cylMu_nullSingleton
    have := S.cylNu_nullSingleton
    have hp : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < S.cylKernel t s :=
      .of_forall fun t => .of_forall ((S.cylKernel_tp2 ha).2.2 t)
    obtain ⟨_, _, _, f, hf, hn, _, he, hb⟩ := Riesz.second_radial S.cylLaw S.cylKernel_meas
      hp S.cylOp_represents S.cylOp_compact (S.cylHardy_positive ha)
    refine ⟨S.expIsoU.symm f, (expIsoU_centered_iff S _).mp (by simpa using hf),
      (S.expIsoU.symm.norm_map _).trans hn, ?_, (S.cyl_gap ha).2.2, ?_⟩
    · rw [← cylOp_adj_expIsoU_norm S, S.expIsoU.apply_symm_apply]
      exact congrArg (· ^ 2) he
    intro u hu hm
    rw [← cylOp_adj_expIsoU_norm S]
    have h := hb (S.expIsoU u) ((expIsoU_centered_iff S _).mpr hu) ((S.expIsoU.norm_map u).trans hm)
    refine ⟨pow_le_pow_left₀ (norm_nonneg _) h.1 2, fun ho => h.2 ?_⟩
    rwa [← S.expIsoU.symm.inner_map_map, S.expIsoU.symm_apply_apply]

/-- The Bochner formula and the unit row together rule out any
use of the nonintegrable default value on a general input. -/
private lemma honestRows {μ ν : Measure (Space n)} (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (K : Space n → Space n → ℝ) (Z W : Space n → ℝ)
    (hc : volume ≪ μ)
    [IsProbabilityMeasure ν] (hZ : ∀ᵐ x ∂volume, 0 < Z x)
    (hrow : ∀ᵐ x ∂volume, Z x = ∫ y, K x y * W y)
    (hT : ∀ v : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
      T v x = (∫ y, K x y * (W y * v y)) / Z x)
    (v : Lp ℝ 2 ν) (ha : volume ≪ ν) :
    ∀ᵐ x ∂volume, Integrable (fun y => K x y * (W y * v y)) volume := by
  let w : Lp ℝ 2 ν := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp _
  have hw : ∀ᵐ y ∂volume, w y = 1 := ha.ae_le (MemLp.coeFn_toLp (memLp_const _))
  filter_upwards [hT v, hT w, hT (v+w), hc.ae_le (Lp.coeFn_add (T v) (T w)), hZ, hrow]
    with x hv hw' hp ha' hz hr
  have hi : Integrable (fun y => K x y * W y) volume :=
    Classical.byContradiction fun h => hz.ne' (hr.trans (integral_undef h))
  have he : T w x = 1 := by
    rw [hw', show (∫ y, K x y * (W y * w y)) = Z x from ?_, div_self hz.ne']
    rw [hr]
    exact integral_congr_ae (hw.mono fun y hy => by simp only [hy, mul_one])
  by_contra h
  rw [integral_undef h, zero_div] at hv
  rw [map_add, ha', Pi.add_apply, hv, he, zero_add] at hp
  have hi' : Integrable (fun y => K x y * (W y * (v+w) y)) volume := by
    by_contra h'
    rw [integral_undef h', zero_div] at hp
    exact one_ne_zero hp
  apply h
  refine (hi'.sub hi).congr ?_
  filter_upwards [ha.ae_le (Lp.coeFn_add v w), hw] with y hy hy'
  simp only [Pi.sub_apply, hy, Pi.add_apply, hy']
  ring

namespace Frame
variable {e : BareExponents n} {U V : Space n → ℝ} (A : Frame e U V)

private lemma ac {μ ν : Measure (Space n)} {c : Space n}
    (h : MeasurePreserving (fun x => x + c) μ ν) (hac : volume ≪ μ) :
    (volume : Measure (Space n)) ≪ ν := by
  intro s hs
  obtain ⟨t, hst, ht, hz⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  rw [← (measurePreserving_add_right (volume : Measure (Space n)) c).measure_preimage ht.nullMeasurableSet]
  exact hac (h.quasiMeasurePreserving.preimage_null hz)

private lemma facts (hs : IsBarePotentialSystem e U V) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    physical A.c A.C := by
  intro μ ν rad physical
  have hp := A.probs
  have := hp.1
  have := hp.2
  have u := ac A.mpU A.S.volume_ac_probU
  have v := ac A.mpV A.S.volume_ac_probV
  refine ⟨A.w, ?_, ?_, hp.1, hp.2, A.cpt, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨A.S.uRad, A.S.regU.meas.comp (measurable_id.smul measurable_const), ?_⟩
    filter_upwards [unshift A.hu] with z hz
    exact hz.trans (A.S.physU.2.1.1 (by simp [norm_smul, A.S.pole_norm]))
  · refine ⟨A.S.swap.uRad, A.S.regV.meas.comp (measurable_id.smul measurable_const), ?_⟩
    filter_upwards [unshift A.hv] with z hz
    exact hz.trans (A.S.physV.2.1.1 (by simp [norm_smul, A.S.swap.pole_norm]))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k => ?_
    rw [← A.L.norm_map, A.lc, one_mul]
    exact (A.S.fullOp.le_opNorm _).trans (by
      rw [A.R.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) A.S.norm_fullOp_le_one)
  · intro k
    exact (honestRows A.C (swKernel n e.α e.β e.γ) U (fun y => V y ^ e.Q)
      u (hs.1.mono fun _ h => h.1) hs.2.2.2.1 A.row k v).and (A.row k)
  · intro h
    rw [← A.adj]
    exact (honestRows A.D (swKernel n e.α e.γ e.β) V (fun x => U x ^ e.P)
      v (hs.1.mono fun _ h => h.2) hs.2.2.2.2 A.col h u).and (A.col h)
  · intro k hk
    obtain ⟨g, rfl⟩ := (A.radialV k).mp hk
    exact (A.radialU _).mpr ⟨_, (A.cLift g).symm⟩
  · intro h hh
    obtain ⟨g, rfl⟩ := (A.radialU h).mp hh
    rw [← A.adj]
    exact (A.radialV _).mpr ⟨_, (A.dLift g).symm⟩

end Frame

set_option maxHeartbeats 2400000 in
/-- Squared radial singular values by successive maximization on the actual
left probability space. The first two radial eigenspaces are exactly the
indicated lines. The third maximum is attained even if its value is zero. -/
theorem bare_radial_spectrum (e : BareExponents n)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (hs : IsBarePotentialSystem e U V) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
      (one f : Lp ℝ 2 μ) (s t : ℝ),
      physical c C ∧ ‖C‖ = 1 ∧
      (∀ᵐ x ∂volume, one x = 1) ∧ (∀ᵐ y ∂volume, (C†) one y = 1) ∧
      C ((C†) one) = one ∧ ‖one‖ = 1 ∧
      rad c one ∧ rad c f ∧ ‖f‖ = 1 ∧ ⟪f, one⟫_ℝ = 0 ∧
      ‖(C†) f‖ ^ 2 = s ∧ 0 ≤ t ∧ t < s ∧ s < 1 ∧ 1 ≤ e.P * e.Q * s ∧
      (RadialMorseTest e U V ↔ e.P * e.Q * s ≤ 1) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → ‖h‖ = 1 → ⟪h, one⟫_ℝ = 0 →
        ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h, f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
      C ((C†) f) = s • f ∧
      (∀ h : Lp ℝ 2 μ, rad c h →
        (C ((C†) h) = h ↔ h ∈ Submodule.span ℝ {one}) ∧
        (C ((C†) h) = s • h ↔ h ∈ Submodule.span ℝ {f})) ∧
      (∃ h : Lp ℝ 2 μ, rad c h ∧ ‖h‖ = 1 ∧ ⟪h, one⟫_ℝ = 0 ∧
        ⟪h, f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t ∧ C ((C†) h) = t • h) := by
  intro μ ν rad physical
  obtain ⟨A⟩ := chooseFrame e hs
  have := A.S.radMu_prob
  have := A.S.radNu_prob
  let a := Riesz.unitFn A.S.radMu
  let b := Riesz.unitFn A.S.radNu
  have ha : ‖a‖ = 1 := by
    have h := Riesz.unit_inner a
    change ⟪a, a⟫_ℝ = _ at h
    rw [real_inner_self_eq_norm_sq, integral_congr_ae (Riesz.unit_ae (μ := A.S.radMu))] at h
    have he : ‖a‖ ^ 2 = 1 := by simpa using h
    nlinarith [norm_nonneg a]
  have hba : A.S.radOp b = a := Riesz.row_unit A.S.radLaw A.S.radOp_represents
  have hab : (A.S.radOp†) a = b := Riesz.col_unit A.S.radLaw A.S.radKernel_meas
    (.of_forall fun r => .of_forall (A.S.radKernel_nonneg r)) A.S.radOp_represents
  obtain ⟨f,hf,hn,hsz,hlt,hb⟩ := radialPeak A.S
  have hm : 1 ≤ e.P * e.Q * A.S.cylSecond := one_le_PQ_cylSecond A.S
  have hp : 0 < A.S.cylSecond := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos e.P_pos e.Q_pos).le h]
  have cen (g : Riesz.L2 A.S.radMu) : ⟪g,a⟫_ℝ = 0 ↔ Riesz.Centered g := by
    unfold a Riesz.Centered
    rw [Riesz.unit_inner]
  obtain ⟨t, ht, hts, htb, hth⟩ := thirdLevel A.S.radOp A.S.radOp_compact a f
    A.S.cylSecond hp (fun u hu ho => (hb u ((cen _).mp ho) hu).2)
  have hGa : A.S.radOp ((A.S.radOp†) a) = a := by rw [hab,hba]
  obtain ⟨hGf, lines⟩ := firstTwoLines A.S.radOp a f A.S.cylSecond ha hGa hn
    ((cen f).mpr hf) hsz hlt (fun u hu => hb u ((cen _).mp hu))
  have hd : A.D (A.liftU a) = A.liftV b := by rw [A.dLift,hab]
  have hc : A.C (A.D (A.liftU a)) = A.liftU a := by rw [hd, A.cLift, hba]
  have h1 : ‖A.liftU a‖ = 1 := (A.liftU.norm_map a).trans ha
  have hnorm : ‖A.C‖ = 1 := by
    have hl := A.C.le_opNorm (A.D (A.liftU a))
    rw [hc, h1, hd, A.liftV.norm_map] at hl
    have hb1 : ‖b‖ = 1 := by
      have h := Riesz.unit_inner b
      change ⟪b,b⟫_ℝ = _ at h
      rw [real_inner_self_eq_norm_sq, integral_congr_ae (Riesz.unit_ae (μ := A.S.radNu))] at h
      have he : ‖b‖ ^ 2 = 1 := by simpa using h
      nlinarith [norm_nonneg b]
    rw [hb1,mul_one] at hl
    exact le_antisymm (A.facts hs).2.2.2.2.2.2.1 hl
  refine ⟨A.c, A.C, A.liftU a, A.liftU f, A.S.cylSecond, t, A.facts hs, hnorm, ?_⟩
  rw [← A.adj]
  refine ⟨?_, ?_, hc, h1, (A.radialU _).mpr ⟨_,rfl⟩, (A.radialU _).mpr ⟨_,rfl⟩,
    (A.liftU.norm_map f).trans hn, by rw [A.liftU.inner_map_map]; exact (cen f).mpr hf,
    by rw [A.dLift, A.liftV.norm_map, hsz], ht, hts, hlt, hm,
    ⟨fun h => (A.test h).le, moveMorse A.S A.w A.hu A.hv⟩, ?_, ?_, ?_, ?_⟩
  · refine Frame.aeShift A.c ?_
    have hmp : MeasurePreserving norm A.S.probU A.S.radMu := ⟨measurable_norm,rfl⟩
    filter_upwards [(measurePreserving_add_right volume A.c).quasiMeasurePreserving.ae (A.liftU_ae a),
      A.S.volume_ac_probU.ae_le (hmp.quasiMeasurePreserving.ae Riesz.unit_ae)] with x hx hh
    rw [hx, add_sub_cancel_right]
    exact hh
  · rw [hd]
    refine Frame.aeShift A.c ?_
    have hmp : MeasurePreserving norm A.S.probV A.S.radNu := ⟨measurable_norm,rfl⟩
    filter_upwards [(measurePreserving_add_right volume A.c).quasiMeasurePreserving.ae (A.liftV_ae b),
      A.S.volume_ac_probV.ae_le (hmp.quasiMeasurePreserving.ae Riesz.unit_ae)] with x hx hh
    rw [hx, add_sub_cancel_right]
    exact hh
  · intro h hr hu ho
    obtain ⟨g,rfl⟩ := (A.radialU _).mp hr
    rw [A.liftU.norm_map] at hu
    rw [A.liftU.inner_map_map] at ho
    rw [A.dLift, A.liftV.norm_map, A.liftU.inner_map_map]
    exact ⟨(hb g ((cen g).mp ho) hu).1, htb g hu ho⟩
  · rw [A.dLift, A.cLift, hGf, map_smul]
  · intro h hr
    obtain ⟨g,rfl⟩ := (A.radialU _).mp hr
    have inLine (x : Riesz.L2 A.S.radMu) :
        A.liftU g ∈ Submodule.span ℝ {A.liftU x} ↔ g ∈ Submodule.span ℝ {x} := by
      simp only [Submodule.mem_span_singleton, ← map_smul, A.liftU.injective.eq_iff]
    rw [A.dLift, A.cLift, ← map_smul, A.liftU.injective.eq_iff, A.liftU.injective.eq_iff,
      inLine, inLine]
    exact lines g
  · have hit : ∃ g : Riesz.L2 A.S.radMu, ‖g‖ = 1 ∧ ⟪g,a⟫_ℝ = 0 ∧ ⟪g,f⟫_ℝ = 0 ∧
        ‖(A.S.radOp†) g‖ ^ 2 = t := by
      rcases ht.eq_or_lt with hz | ht'
      · obtain ⟨g,hg,ho,hh⟩ := radialThirdUnit A.S.radMu_full a f ha hn ((cen _).mpr hf) Riesz.unit_ae
        exact ⟨g,hg,ho,hh,le_antisymm (htb g hg ho hh) (hz.ge.trans (sq_nonneg _))⟩
      exact hth ht'
    obtain ⟨g,hg,ho,hh,he⟩ := hit
    have hg' := thirdEigen hGa hGf htb hg ho hh he
    refine ⟨A.liftU g, (A.radialU _).mpr ⟨_,rfl⟩, (A.liftU.norm_map g).trans hg, ?_, ?_, ?_, ?_⟩
    · rwa [A.liftU.inner_map_map]
    · rwa [A.liftU.inner_map_map]
    · rwa [A.dLift, A.liftV.norm_map]
    · rw [A.dLift, A.cLift, hg', map_smul]

/-! ## Derivatives on regular representatives -/
section Modes
open OddReflection CenteredSolution
open private integral_half_of_even integral_odd_fold from HlsLean.Foundations.UnweightedCentering

/-- Retain the right score as well as the left one in the reflection proof
of transLinear_mem_linKer. -/
private lemma rightTranslation {E : Exponents n} (S : CenteredSolution E)
    (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) (he : e ≠ 0) :
    ∀ᵐ x ∂S.probV, (E.P • (S.fullOp†) (S.transLinear hβ hγ e)) x = score S.V e x := by
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  -- Define the right translation mode `τV ∈ Lp ℝ 2 S.probV`
  have hτV_mem : MemLp (score S.V e) 2 S.probV := by
    have h := S.swap.score_memLp hγ hβ e
    rwa [S.swap_probU] at h
  let τV : Lp ℝ 2 S.probV := hτV_mem.toLp (score S.V e)
  have hτV_ae : (τV : Space n → ℝ) =ᵐ[S.probV] score S.V e := hτV_mem.coeFn_toLp
  have hτV_odd : S.reflectIsoV e τV = -τV := by
    apply Lp.ext
    have h1 := S.reflectIsoV_ae e τV
    have h2 := (S.mp_reflectV e).quasiMeasurePreserving.ae hτV_ae
    filter_upwards [h1, h2, Lp.coeFn_neg τV, hτV_ae, S.probV.ae_ne 0] with y hy1 hy2 hneg hy3 hy0
    rw [hy1, hy2, hneg, Pi.neg_apply, hy3]
    exact S.swap.score_odd hy0
  -- Identify the right score with the adjoint applied to the left score.
  have hright : τV = E.P • (S.fullOp†) (S.transLinear hβ hγ e) := by
    have hdiff_odd : S.reflectIsoV e (τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) =
        -(τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) := by
      rw [map_sub, map_smul, hτV_odd, S.reflectIsoV_fullOp_adj, S.transLinear_odd hβ hγ e, map_neg, smul_neg]
      abel
    have hae_zero_V : ∀ {u : Lp ℝ 2 S.probV}, S.reflectIsoV e u = -u →
        (u : Space n → ℝ) =ᵐ[S.probV.restrict (half e)] 0 → u = 0 := fun {u} hu_odd hu_half => by
      have hu_odd_ae : ∀ᵐ y ∂S.probV, u (σ e y) = -u y := by
        filter_upwards [S.reflectIsoV_ae e u, Lp.coeFn_neg u] with y hy1 hy2
        rw [hu_odd] at hy1; exact hy1.symm.trans hy2
      have hsq_even : ∀ᵐ y ∂S.probV, u (σ e y) ^ 2 = u y ^ 2 :=
        hu_odd_ae.mono fun y hy => by rw [hy, neg_sq]
      have hsq_int : Integrable (fun y => u y ^ 2) S.probV := by
        have := (Lp.memLp u).integrable_sq
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hhalf := integral_half_of_even (S.mp_reflectV e) (S.probV_hyperplane_zero he) hsq_int hsq_even
      have hhalf0 : (∫ y in half e, u y ^ 2 ∂S.probV) = 0 := by
        refine integral_eq_zero_of_ae (hu_half.mono fun y hy => ?_)
        have hy' : u y = 0 := hy; simp [hy']
      have hfull0 : (∫ y, u y ^ 2 ∂S.probV) = 0 := by linarith
      have hnorm0 : ‖u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine (integral_congr_ae (.of_forall fun y => ?_)).trans hfull0
        rw [RCLike.inner_apply, conj_trivial, sq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    apply sub_eq_zero.mp
    refine hae_zero_V hdiff_odd ?_
    filter_upwards [ae_restrict_mem (half_measurable e),
      ae_restrict_of_ae (Lp.coeFn_sub τV (E.P • (S.fullOp†) (S.transLinear hβ hγ e))),
      ae_restrict_of_ae hτV_ae,
      ae_restrict_of_ae (Lp.coeFn_smul E.P ((S.fullOp†) (S.transLinear hβ hγ e))),
      ae_restrict_of_ae (S.fullOp_adj_represents (S.transLinear hβ hγ e))] with y hy hsub hτVy hsm hrep
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    change (τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) y = 0
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hτVy, hrep.2]
    have hodd_U : ∀ᵐ x ∂S.probU, (S.transLinear hβ hγ e) (σ e x) = -(S.transLinear hβ hγ e) x := by
      filter_upwards [S.reflectIso_ae e (S.transLinear hβ hγ e), Lp.coeFn_neg (S.transLinear hβ hγ e)] with x hx1 hx2
      rw [S.transLinear_odd hβ hγ e] at hx1; exact hx1.symm.trans hx2
    have hfold := integral_odd_fold (S.mp_reflectU e) (S.probU_hyperplane_zero he) hrep.1 hodd_U
    rw [hfold]
    have hker : (∫ x in half e, (Function.swap S.fullKernel y x - Function.swap S.fullKernel y (σ e x)) *
          (S.transLinear hβ hγ e) x ∂S.probU) =
        applyK (S.probU.restrict (half e)) (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (score S.U e) y := by
      dsimp only [applyK]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae (S.transMode_ae hβ hγ e)] with x hx hxU
      have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
      dsimp only [Function.swap, flip]
      rw [show (S.transLinear hβ hγ) e = S.transMode hβ hγ e from rfl,
        S.conditional_eq_sub_fullKernel hx0 hy0, hxU]
      congr 1
      -- `S.fullKernel x (σ e y) = S.fullKernel (σ e x) y` by reflection symmetry.
      have hsym : S.fullKernel (σ e x) y = S.fullKernel x (σ e y) := by
        unfold fullKernel MovingPlanes.conditionalKernel riesz
        have hdist : ‖σ e x - y‖ = ‖x - σ e y‖ := by
          calc ‖σ e x - y‖ = ‖σ e (σ e x - y)‖ := ((σ e).norm_map _).symm
            _ = ‖x - σ e y‖ := by rw [map_sub, OddReflection.reflect_twice]
        rw [S.physU.2.1.1 ((σ e).norm_map x), S.physV.2.1.1 ((σ e).norm_map y),
          (σ e).norm_map x, (σ e).norm_map y, hdist]
      rw [hsym]
    rw [hker]
    have hid := (S.score_identity_right hy).2.2.2.2.2
    have hg0 : E.γ * bVec e y = 0 := by rw [hγ, zero_mul]
    have hb0 : E.β * applyK (S.probU.restrict (half e))
        (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (bVec e) y = 0 := by rw [hβ, zero_mul]
    linarith

  rw [← hright]
  exact hτV_ae

namespace Frame
variable {e : BareExponents n} {U V : Space n → ℝ} (A : Frame e U V)

private def dil := A.graph A.S.dilationMode

private lemma dilNe : A.dil ≠ 0 := fun h =>
  A.S.dilationMode_ne_zero (A.graph_inj (h.trans A.graph.map_zero.symm))

private lemma dilMem : A.dil ∈ A.K := ⟨_, A.S.dilationMode_mem_linKer, rfl⟩

private lemma rightDil :
    ∃ k : Riesz.L2 A.S.cylNu, (∀ᵐ s ∂A.S.cylNu, k s = deriv A.S.vLog s / A.S.vLog s) ∧
      A.dil.2 = A.liftV (A.S.expIsoV.symm k) := by
  obtain ⟨k, _, _, _, hk, _, he, _⟩ := A.S.cylDilation_exists.choose_spec
  refine ⟨k, hk, ?_⟩
  have hadj : (A.S.cylOp†) = A.S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((A.S.radOp†).comp A.S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [A.S.cylOp_eq]
    exact Compactness.adjoint_iso_conj A.S.expIsoU A.S.expIsoV A.S.radOp
  change (A.S.cylOp†) A.S.cylDilation = e.P⁻¹ • k at he
  rw [hadj] at he
  have hr : e.P • (A.S.radOp†) A.S.radDilation = A.S.expIsoV.symm k := by
    apply A.S.expIsoV.injective
    rw [map_smul, A.S.expIsoV.apply_symm_apply]
    change A.S.expIsoV ((A.S.radOp†) A.S.radDilation) = _ at he
    rw [he, smul_inv_smul₀ e.P_pos.ne']
  have h := ((A.memK A.dil).mp A.dilMem).2
  change A.dil.2 = e.P • A.D (A.liftU A.S.radDilation) at h
  rw [h, A.dLift, ← map_smul, hr]

private lemma dilFormula :
    ∀ᵐ x ∂volume, A.dil.1 x = deriv A.S.uLog (log ‖x - A.c‖) / A.S.uLog (log ‖x - A.c‖) ∧
      A.dil.2 x = deriv A.S.vLog (log ‖x - A.c‖) / A.S.vLog (log ‖x - A.c‖) := by
  obtain ⟨k,hk,he⟩ := A.rightDil
  have hu : ∀ᵐ r ∂A.S.radMu, A.S.radDilation r = deriv A.S.uLog (log r) / A.S.uLog (log r) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving A.S.cylDilation A.S.mp_logU,
      A.S.mp_logU.quasiMeasurePreserving.ae A.S.cylDilation_spec.2.1] with r hr hr'
    exact hr.trans hr'
  have hv : ∀ᵐ r ∂A.S.radNu, A.S.expIsoV.symm k r = deriv A.S.vLog (log r) / A.S.vLog (log r) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving k A.S.mp_logV,
      A.S.mp_logV.quasiMeasurePreserving.ae hk] with r hr hr'
    exact hr.trans hr'
  have mu : MeasurePreserving norm A.S.probU A.S.radMu := ⟨measurable_norm,rfl⟩
  have mv : MeasurePreserving norm A.S.probV A.S.radNu := ⟨measurable_norm,rfl⟩
  have ms := (measurePreserving_sub_right (volume : Measure (Space n)) A.c).quasiMeasurePreserving
  have hl : A.dil.1 = A.liftU A.S.radDilation := rfl
  filter_upwards [A.liftU_ae A.S.radDilation, A.liftV_ae (A.S.expIsoV.symm k),
    ms.ae (A.S.volume_ac_probU.ae_le (mu.quasiMeasurePreserving.ae hu)),
    ms.ae (A.S.volume_ac_probV.ae_le (mv.quasiMeasurePreserving.ae hv))] with x hx hy hu' hv'
  rw [hl,he,hx,hy]
  exact ⟨hu',hv'⟩

private def trans (hb : e.β = 0) (hg : e.γ = 0) :=
  A.graph.comp (A.S.transLinear hb hg)

private def tau (hb : e.β = 0) (hg : e.γ = 0) (j : Fin n) :=
  A.trans hb hg (EuclideanSpace.single j 1)

private lemma tauFormula (hb : e.β = 0) (hg : e.γ = 0) (j : Fin n) :
    ∀ᵐ x ∂volume, (A.tau hb hg j).1 x = score A.S.U (EuclideanSpace.single j 1) (x - A.c) ∧
      (A.tau hb hg j).2 x = score A.S.V (EuclideanSpace.single j 1) (x - A.c) := by
  let a : Space n := EuclideanSpace.single j 1
  have ha : a ≠ 0 := by simp [a]
  let u := A.S.transLinear hb hg a
  have hl : A.L (A.tau hb hg j).1 = u := A.L.apply_symm_apply _
  have hr : A.R (A.tau hb hg j).2 = e.P • (A.S.fullOp†) u := by
    change A.R (e.P • A.R.symm ((A.S.fullOp†) u)) = _
    rw [map_smul, A.R.apply_symm_apply]
  refine aeShift A.c ?_
  filter_upwards [A.lae (A.tau hb hg j).1, A.rae (A.tau hb hg j).2,
    A.S.volume_ac_probU.ae_le (A.S.transMode_ae hb hg a),
    A.S.volume_ac_probV.ae_le (rightTranslation A.S hb hg a ha)] with x h1 h2 h3 h4
  rw [← h1, ← h2, hl, hr, add_sub_cancel_right]
  exact ⟨h3,h4⟩

private lemma tauLI (hb : e.β = 0) (hg : e.γ = 0) :
    LinearIndependent ℝ (A.tau hb hg) := by
  have hi : Function.Injective (A.trans hb hg) :=
    A.graph_inj.comp (translation_injective (A.S.unweightedSystem hb hg))
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' (A.trans hb hg)
    (LinearMap.ker_eq_bot.mpr hi)
  simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact h

private lemma spanTau (hb : e.β = 0) (hg : e.γ = 0) :
    Submodule.span ℝ (Set.range (A.tau hb hg)) = LinearMap.range (A.trans hb hg) := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
  have he := congrArg (Submodule.map (A.trans hb hg)) h
  rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp] at he
  simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at he
  exact he

private lemma transOff (hb : e.β = 0) (hg : e.γ = 0) (a : Space n) :
    NonradialPart A.S.reflectIso (A.S.transLinear hb hg a) := by
  intro u hu
  by_cases ha : a = 0
  · simp [ha]
  have he := (A.S.reflectIso a).inner_map_map (A.S.transLinear hb hg a) u
  rw [A.S.transLinear_odd hb hg a, hu a ha, inner_neg_left] at he
  linarith

private lemma angularKer (hb : e.β = 0) (hg : e.γ = 0)
    (z : Lp ℝ 2 (law e.P U) × Lp ℝ 2 (law e.Q V)) :
    z ∈ Submodule.span ℝ (Set.range (A.tau hb hg)) ↔
      z ∈ A.K ∧
      (∀ k : Lp ℝ 2 (law e.P U), (∃ g : ℝ → ℝ, Measurable g ∧
        ∀ᵐ x ∂volume, k x = g ‖x - A.c‖) → ⟪z.1,k⟫_ℝ = 0) ∧
      (∀ k : Lp ℝ 2 (law e.Q V), (∃ g : ℝ → ℝ, Measurable g ∧
        ∀ᵐ x ∂volume, k x = g ‖x - A.c‖) → ⟪z.2,k⟫_ℝ = 0) := by
  rw [A.spanTau, A.nonrad]
  constructor
  · rintro ⟨a,rfl⟩
    have h : A.trans hb hg a ∈ A.K := ⟨_, A.S.transLinear_mem_linKer hb hg a, rfl⟩
    have h1 : A.L (A.trans hb hg a).1 = A.S.transLinear hb hg a := A.L.apply_symm_apply _
    have ho : NonradialPart A.S.reflectIso (A.L (A.trans hb hg a).1) := by
      rw [h1]
      exact A.transOff hb hg a
    refine ⟨h,ho,?_⟩
    intro k hk
    obtain ⟨g, rfl⟩ := (A.radialV k).mp hk
    rw [((A.memK _).mp h).2, real_inner_smul_left, A.adj, ContinuousLinearMap.adjoint_inner_left,
      A.cLift, (A.nonrad _).mpr ho _ ((A.radialU _).mpr ⟨_,rfl⟩), mul_zero]
  · rintro ⟨⟨x,hx,rfl⟩,ho,_⟩
    rw [show A.L (A.graph x).1 = x from A.L.apply_symm_apply _] at ho
    obtain ⟨a,ha⟩ := nonradial_kernel (A.S.unweightedSystem hb hg) hx ho
    exact ⟨a, congrArg A.graph ha.symm⟩

private lemma dimK : Module.finrank ℝ A.K = Module.finrank ℝ A.S.linKer :=
  (Submodule.equivMapOfInjective A.graph A.graph_inj A.S.linKer).finrank_eq.symm

private lemma weightedSpan (hw : 0 < e.β + e.γ) (hm : RadialMorseTest e U V) :
    A.K = Submodule.span ℝ {A.dil} ∧ Module.finrank ℝ A.K = 1 := by
  have ht := A.test hm
  have h : A.S.linKer = ℝ ∙ A.S.dilationMode := by
    rcases le_total e.α 2 with ha|ha
    · rw [cylSecond_eq_radialData_second ha A.S] at ht
      exact (weighted_nondegeneracy_concrete e.toGlobal hw ha A.S ht).2.1
    exact (weighted_nondegeneracy_high_order e.toGlobal hw ha A.S ht).2.1
  refine ⟨?_, A.dimK.trans (linKer_finrank_weighted_all hw A.S ht)⟩
  rw [K, h, Submodule.map_span, Set.image_singleton]
  rfl

private lemma unweightedSpan (hb : e.β = 0) (hg : e.γ = 0) (hm : RadialMorseTest e U V) :
    A.K = Submodule.span ℝ (insert A.dil (Set.range (A.tau hb hg))) ∧
      Module.finrank ℝ A.K = n + 1 := by
  have ht := A.test hm
  have h : A.S.linKer = LinearMap.range
      (modes (A.S.unweightedSystem hb hg) A.S.dilationMode) := by
    rcases le_total e.α 2 with ha|ha
    · rw [cylSecond_eq_radialData_second ha A.S] at ht
      exact (hls_nondegeneracy_concrete e.toGlobal hb hg ha A.S ht).2.1
    exact (hls_nondegeneracy_high_order e.toGlobal hb hg ha A.S ht).2.1
  refine ⟨?_, A.dimK.trans (linKer_finrank_unweighted_all hb hg A.S ht)⟩
  rw [Submodule.span_insert, A.spanTau]
  apply le_antisymm
  · rintro z ⟨x,hx,rfl⟩
    rw [h] at hx
    obtain ⟨⟨a,b⟩,rfl⟩ := hx
    change A.graph (A.S.transLinear hb hg a + b • A.S.dilationMode) ∈ _
    rw [map_add, map_smul]
    rw [add_comm]
    exact Submodule.mem_sup.mpr ⟨b • A.dil, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      A.trans hb hg a, ⟨a,rfl⟩, rfl⟩
  · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr A.dilMem)) ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_, A.S.transLinear_mem_linKer hb hg a,rfl⟩

end Frame
end Modes

/-! ## The angular restriction as a bounded operator -/

private lemma removeAngular {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (C : J →L[ℝ] H) (hc : IsCompactOperator C) (P : Submodule ℝ H)
    {r θ : ℝ} (hr : 0 < r) (ht : θ < 1)
    (hb : ∀ x ∈ Pᗮ, r * ‖(C†) x‖ ^ 2 ≤ θ * ‖x‖ ^ 2) :
    ∃ R : J →L[ℝ] H, IsCompactOperator R ∧
      (∀ y, C y ∈ P → R y = C y) ∧ (∀ y, C y ∈ Pᗮ → R y = 0) ∧
      Real.sqrt r * ‖C - R‖ < 1 := by
  let M := Pᗮ
  let B := M.orthogonalProjectionOnto ∘L C
  have hB : IsCompactOperator B := hc.clm_comp M.orthogonalProjectionOnto
  let D := M.subtypeL ∘L B
  have hD : IsCompactOperator D := hB.clm_comp M.subtypeL
  refine ⟨C-D, hc.sub hD, ?_, ?_, ?_⟩
  · intro y hy
    have hm : C y ∈ Mᗮ := P.le_orthogonal_orthogonal hy
    change C y - M.subtypeL (M.orthogonalProjectionOnto (C y)) = C y
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hm, map_zero, sub_zero]
  · intro y hy
    let v : M := ⟨C y,hy⟩
    have he : M.orthogonalProjectionOnto (C y) = v :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
    change C y - M.subtypeL (M.orthogonalProjectionOnto (C y)) = 0
    rw [he]
    exact sub_self _
  rw [sub_sub_cancel]
  have hd : ‖D‖ ≤ ‖B‖ :=
    ContinuousLinearMap.opNorm_le_bound D (norm_nonneg B) (fun y => B.le_opNorm y)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg r)) ?_
  by_cases hp : 0 < ‖B‖
  · obtain ⟨v,hv,he⟩ := Riesz.compact_max hB hp
    have hA : (B†) v = (C†) (v : H) := by
      unfold B
      rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
      rfl
    have h := hb v v.property
    rw [← hA, he, show ‖(v : H)‖ = 1 from hv, one_pow, mul_one] at h
    have hs : (Real.sqrt r * ‖B‖)^2 < 1 := by
      rw [mul_pow, Real.sq_sqrt hr.le]
      exact h.trans_lt ht
    nlinarith
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg r)
    (le_of_not_gt hp)) one_pos

private lemma angularZero {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (C : J →L[ℝ] H) (x : H) (y : J) {p q θ : ℝ} (ht : θ < 1)
    (hb : p * q * ‖(C†) x‖ ^ 2 ≤ θ * ‖x‖ ^ 2)
    (hx : x = q • C y) (hy : y = p • (C†) x) : x = 0 ∧ y = 0 := by
  have he := congrArg (fun v => ⟪v,x⟫_ℝ) hx
  rw [real_inner_self_eq_norm_sq, real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
    hy, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  have hz : x = 0 := by
    by_contra hn
    have hpos := pow_pos (norm_pos_iff.mpr hn) 2
    have hlt := hb.trans_lt (mul_lt_of_lt_one_left hpos ht)
    linarith
  exact ⟨hz, by rw [hy,hz,map_zero,smul_zero]⟩

/-- A uniform norm gap on the entire orthogonal complement of the radial
functions, for every solution at positive total weight. The compact map
`R` is the radial restriction extended by zero on its orthogonal complement. -/
theorem bare_weighted_nonradial_gap (e : BareExponents n) (hw : 0 < e.β + e.γ)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (hs : IsBarePotentialSystem e U V) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    ∃ (C R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (θ : ℝ), physical 0 C ∧
      IsCompactOperator R ∧
      (∀ k : Lp ℝ 2 ν, rad 0 k → R k = C k) ∧
      (∀ k : Lp ℝ 2 ν, (∀ v : Lp ℝ 2 ν, rad 0 v → ⟪k,v⟫_ℝ = 0) → R k = 0) ∧
      Real.sqrt (e.P * e.Q) * ‖C - R‖ < 1 ∧ θ < 1 ∧
      (∀ h : Lp ℝ 2 μ, (∀ k : Lp ℝ 2 μ, rad 0 k → ⟪h,k⟫_ℝ = 0) →
        e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
      (∀ h : Lp ℝ 2 μ, ∀ k : Lp ℝ 2 ν, (∀ v : Lp ℝ 2 μ, rad 0 v → ⟪h,v⟫_ℝ = 0) →
        h = e.Q • C k → k = e.P • (C†) h → h = 0 ∧ k = 0) := by
  intro μ ν rad physical
  obtain ⟨A⟩ := chooseFrame e hs
  obtain ⟨θ,hθ,hb⟩ := angularBound A.S hw
  let P := LinearMap.range A.liftU.toLinearMap
  have hrad (u : Lp ℝ 2 μ) : rad A.c u ↔ u ∈ P := A.radialU u
  have hgap (h : Lp ℝ 2 μ) (hh : h ∈ Pᗮ) :
      e.P * e.Q * ‖(A.C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2 := by
    rw [← A.adj, ← A.R.norm_map, A.rd, ← A.L.norm_map h]
    exact hb (A.L h) ((A.nonrad h).mp (fun k hk =>
      (P.mem_orthogonal' _).mp hh k ((hrad k).mp hk)))
  obtain ⟨R,hR,hr,ho,hn⟩ := removeAngular A.C A.cpt P (mul_pos e.P_pos e.Q_pos) hθ hgap
  rw [← A.w hw]
  have hall (h : Lp ℝ 2 μ) (hh : ∀ k : Lp ℝ 2 μ, rad A.c k → ⟪h,k⟫_ℝ = 0) :
      e.P * e.Q * ‖(A.C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2 :=
    hgap h ((P.mem_orthogonal' _).mpr (fun k hk => hh k ((hrad k).mpr hk)))
  refine ⟨A.C,R,θ,A.facts hs,hR,?_,?_,hn,hθ,hall,?_⟩
  · intro k hk
    obtain ⟨g,rfl⟩ := (A.radialV k).mp hk
    exact hr _ ⟨_, (A.cLift g).symm⟩
  · intro k hk
    apply ho
    refine (P.mem_orthogonal' _).mpr ?_
    intro h hh
    obtain ⟨g,rfl⟩ := (A.radialU h).mp ((hrad h).mpr hh)
    rw [← ContinuousLinearMap.adjoint_inner_right, ← A.adj, A.dLift]
    exact hk _ ((A.radialV _).mpr ⟨_,rfl⟩)
  intro h k hh hu hv
  exact angularZero A.C h k hθ (hall h hh) hu hv

/-- Translation scores span the full angular kernel at every unweighted solution.
The regular representatives use coordinates relative to the common center.
The minus signs correspond to translating a profile by `x ↦ x - t • eⱼ`. -/
theorem bare_unweighted_translation_span (e : BareExponents n)
    (hb : e.β = 0) (hg : e.γ = 0)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (hs : IsBarePotentialSystem e U V) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
      (U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Submodule ℝ (Lp ℝ 2 μ × Lp ℝ 2 ν))
      (τ : Fin n → Lp ℝ 2 μ × Lp ℝ 2 ν),
      physical c C ∧ (∀ᵐ x ∂volume, U x = U₀ (x-c)) ∧
      (∀ᵐ x ∂volume, V x = V₀ (x-c)) ∧
      ContDiffOn ℝ 1 U₀ {0}ᶜ ∧ ContDiffOn ℝ 1 V₀ {0}ᶜ ∧
      (∀ x y, ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
      (∀ z : Lp ℝ 2 μ × Lp ℝ 2 ν, z ∈ K ↔ z.1 = e.Q • C z.2 ∧ z.2 = e.P • (C†) z.1) ∧
      LinearIndependent ℝ τ ∧
      (∀ j, ∀ᵐ x ∂volume,
        (τ j).1 x = -deriv (fun t : ℝ => U₀ (x-c + t • EuclideanSpace.single j 1)) 0 / U₀ (x-c) ∧
        (τ j).2 x = -deriv (fun t : ℝ => V₀ (x-c + t • EuclideanSpace.single j 1)) 0 / V₀ (x-c)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range τ)) = n ∧
      (∀ z : Lp ℝ 2 μ × Lp ℝ 2 ν, z ∈ Submodule.span ℝ (Set.range τ) ↔ z ∈ K ∧
        (∀ k : Lp ℝ 2 μ, rad c k → ⟪z.1,k⟫_ℝ = 0) ∧
        (∀ k : Lp ℝ 2 ν, rad c k → ⟪z.2,k⟫_ℝ = 0)) := by
  intro μ ν rad physical
  obtain ⟨A⟩ := chooseFrame e hs
  refine ⟨A.c, A.C, A.S.U, A.S.V, A.K, A.tau hb hg,
    A.facts hs, unshift A.hu, unshift A.hv, A.S.physU.2.2.2.1, A.S.physV.2.2.2.1,
    fun _ _ h => ⟨A.S.physU.2.1.1 h, A.S.physV.2.1.1 h⟩, ?_,
    A.tauLI hb hg, A.tauFormula hb hg, by rw [finrank_span_eq_card (A.tauLI hb hg), Fintype.card_fin],
    A.angularKer hb hg⟩
  rw [← A.adj]
  exact A.memK

/-- Complete geometric kernel of the canonical potentials of any weighted extremizer.
The representatives are expressed in coordinates relative to the common center. -/
theorem bare_optimizer_weighted_kernel (e : BareExponents n)
    (hw : 0 < e.β + e.γ)
    (F G : EuclideanSpace ℝ (Fin n) → ℝ) (ho : IsBareExtremal e F G) :
    let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
    let U := fun x => E ^ (1 / (e.P + 1)) * F x ^ (e.p - 1)
    let V := fun x => E ^ (1 / (e.Q + 1)) * G x ^ (e.q - 1)
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
      (U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Submodule ℝ (Lp ℝ 2 μ × Lp ℝ 2 ν))
      (d : Lp ℝ 2 μ × Lp ℝ 2 ν) (p : EuclideanSpace ℝ (Fin n)),
      IsBarePotentialSystem e U V ∧ (∫ x, U x ^ (e.P + 1)) = E ∧
      (∫ y, V y ^ (e.Q + 1)) = E ∧
      physical c C ∧ (∀ᵐ x ∂volume, U x = U₀ (x-c)) ∧
      (∀ᵐ x ∂volume, V x = V₀ (x-c)) ∧
      ContDiffOn ℝ 1 U₀ {0}ᶜ ∧ ContDiffOn ℝ 1 V₀ {0}ᶜ ∧
      (∀ x y, ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
      (∀ z : Lp ℝ 2 μ × Lp ℝ 2 ν, z ∈ K ↔ z.1 = e.Q • C z.2 ∧ z.2 = e.P • (C†) z.1) ∧
      ‖p‖ = 1 ∧ d ≠ 0 ∧ d ∈ K ∧
      (let u := fun t : ℝ => Real.exp (e.a * t) * U₀ (Real.exp t • p)
       let v := fun t : ℝ => Real.exp (e.b * t) * V₀ (Real.exp t • p)
       ∀ᵐ x ∂volume, d.1 x = deriv u (Real.log ‖x-c‖) / u (Real.log ‖x-c‖) ∧
         d.2 x = deriv v (Real.log ‖x-c‖) / v (Real.log ‖x-c‖)) ∧
      K = Submodule.span ℝ {d} ∧ Module.finrank ℝ K = 1 := by
  intro E U V μ ν rad physical
  obtain ⟨_,hs,hu,hv⟩ := bare_optimizer_potentials e F G ho
  have hm := bare_optimizer_morse e F G ho
  obtain ⟨A⟩ := chooseFrame e hs
  refine ⟨A.c, A.C, A.S.U, A.S.V, A.K, A.dil, A.S.pole, hs, hu, hv,
    A.facts hs, unshift A.hu, unshift A.hv, A.S.physU.2.2.2.1, A.S.physV.2.2.2.1,
    fun _ _ h => ⟨A.S.physU.2.1.1 h, A.S.physV.2.1.1 h⟩, ?_,
    A.S.pole_norm, A.dilNe, A.dilMem, A.dilFormula, A.weightedSpan hw hm⟩
  rw [← A.adj]
  exact A.memK

/-- Complete geometric kernel of the canonical potentials of any unweighted extremizer.
The representatives are expressed in coordinates relative to the common center. -/
theorem bare_optimizer_unweighted_kernel (e : BareExponents n)
    (hb : e.β = 0) (hg : e.γ = 0)
    (F G : EuclideanSpace ℝ (Fin n) → ℝ) (ho : IsBareExtremal e F G) :
    let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
    let U := fun x => E ^ (1 / (e.P + 1)) * F x ^ (e.p - 1)
    let V := fun x => E ^ (1 / (e.Q + 1)) * G x ^ (e.q - 1)
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, U z ^ (e.P + 1)))⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => (ENNReal.ofReal (∫ z, V z ^ (e.Q + 1)))⁻¹ * ‖V x‖ₑ ^ (e.Q + 1))
    let rad := fun (c : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ z ∂volume, h z = g ‖z - c‖
    let physical := fun (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
      (0 < e.β + e.γ → c = 0) ∧ rad c U ∧ rad c V ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
      (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume,
        Integrable (fun y => swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) volume ∧
        C k x = (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
      (∀ h : Lp ℝ 2 μ, ∀ᵐ y ∂volume,
        Integrable (fun x => swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) volume ∧
        (C†) h y = (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)) / V y) ∧
      (∀ k : Lp ℝ 2 ν, rad c k → rad c (C k)) ∧
      (∀ h : Lp ℝ 2 μ, rad c h → rad c ((C†) h))
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
      (U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Submodule ℝ (Lp ℝ 2 μ × Lp ℝ 2 ν))
      (d : Lp ℝ 2 μ × Lp ℝ 2 ν) (p : EuclideanSpace ℝ (Fin n))
      (τ : Fin n → Lp ℝ 2 μ × Lp ℝ 2 ν),
      IsBarePotentialSystem e U V ∧ (∫ x, U x ^ (e.P + 1)) = E ∧
      (∫ y, V y ^ (e.Q + 1)) = E ∧
      physical c C ∧ (∀ᵐ x ∂volume, U x = U₀ (x-c)) ∧
      (∀ᵐ x ∂volume, V x = V₀ (x-c)) ∧
      ContDiffOn ℝ 1 U₀ {0}ᶜ ∧ ContDiffOn ℝ 1 V₀ {0}ᶜ ∧
      (∀ x y, ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
      (∀ z : Lp ℝ 2 μ × Lp ℝ 2 ν, z ∈ K ↔ z.1 = e.Q • C z.2 ∧ z.2 = e.P • (C†) z.1) ∧
      ‖p‖ = 1 ∧ d ≠ 0 ∧ d ∈ K ∧
      (let u := fun t : ℝ => Real.exp (e.a * t) * U₀ (Real.exp t • p)
       let v := fun t : ℝ => Real.exp (e.b * t) * V₀ (Real.exp t • p)
       ∀ᵐ x ∂volume, d.1 x = deriv u (Real.log ‖x-c‖) / u (Real.log ‖x-c‖) ∧
         d.2 x = deriv v (Real.log ‖x-c‖) / v (Real.log ‖x-c‖)) ∧
      LinearIndependent ℝ τ ∧
      (∀ j, ∀ᵐ x ∂volume,
        (τ j).1 x = -deriv (fun t : ℝ => U₀ (x-c + t • EuclideanSpace.single j 1)) 0 / U₀ (x-c) ∧
        (τ j).2 x = -deriv (fun t : ℝ => V₀ (x-c + t • EuclideanSpace.single j 1)) 0 / V₀ (x-c)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range τ)) = n ∧
      (∀ z : Lp ℝ 2 μ × Lp ℝ 2 ν, z ∈ Submodule.span ℝ (Set.range τ) ↔ z ∈ K ∧
        (∀ k : Lp ℝ 2 μ, rad c k → ⟪z.1,k⟫_ℝ = 0) ∧
        (∀ k : Lp ℝ 2 ν, rad c k → ⟪z.2,k⟫_ℝ = 0)) ∧
      K = Submodule.span ℝ (insert d (Set.range τ)) ∧ Module.finrank ℝ K = n + 1 := by
  intro E U V μ ν rad physical
  obtain ⟨_,hs,hu,hv⟩ := bare_optimizer_potentials e F G ho
  have hm := bare_optimizer_morse e F G ho
  obtain ⟨A⟩ := chooseFrame e hs
  refine ⟨A.c, A.C, A.S.U, A.S.V, A.K, A.dil, A.S.pole, A.tau hb hg, hs, hu, hv,
    A.facts hs, unshift A.hu, unshift A.hv, A.S.physU.2.2.2.1, A.S.physV.2.2.2.1,
    fun _ _ h => ⟨A.S.physU.2.1.1 h, A.S.physV.2.1.1 h⟩, ?_,
    A.S.pole_norm, A.dilNe, A.dilMem, A.dilFormula,
    A.tauLI hb hg, A.tauFormula hb hg, by rw [finrank_span_eq_card (A.tauLI hb hg), Fintype.card_fin],
    A.angularKer hb hg, A.unweightedSpan hb hg hm⟩
  rw [← A.adj]
  exact A.memK

/-! ## Necessity of admissibility

We work in physical coordinates. Removing the two critical powers gives
a jointly homogeneous density of degree `-2n`. Its row masses on relative
logarithmic windows can be tested by nested annuli. This avoids any
integrability assumption when deriving lower bounds.
-/

section Boundary
open EdgeExtraction.SegmentProof
open private lintegral_comp_smul_sub from HlsLean.Foundations.PowerSharpnessHLS
open private integral_ball_rpow compl_ball_kernel_memLp from HlsLean.Foundations.UnweightedCentering

private def raw (n : ℕ) (α β γ p q : ℝ) : ℝ≥0∞ :=
    ⨆ (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
      (_ : Measurable f) (_ : Measurable g) (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
      (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
      (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
      swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))

private def rho (x : Space n) := ‖x‖ₑ ^ (-(n : ℝ))

private def band (n : ℕ) (T : ℝ) :=
  {x : Space n | |log ‖x‖| ≤ T}

private lemma measurableBand (T : ℝ) : MeasurableSet (band n T) :=
  measurableSet_le (continuous_abs.measurable.comp measurable_norm.log) measurable_const

private def density (l A B : ℝ) (x y : Space n) :=
  ‖x‖ₑ ^ (A - (n : ℝ)) * ‖y‖ₑ ^ (B - (n : ℝ)) * ‖x-y‖ₑ ^ (-l)

private lemma densMeas (l A B : ℝ) :
    Measurable (fun z : Space n × Space n => density l A B z.1 z.2) := by
  unfold density
  fun_prop

private lemma densFlip (l A B : ℝ) (x y : Space n) :
    density l B A y x = density l A B x y := by
  unfold density
  rw [enorm_sub_rev, mul_comm (‖y‖ₑ ^ _)]

private lemma densPos [NeZero n] (l A B : ℝ) :
    ∀ᵐ x : Space n ∂volume, ∀ᵐ y : Space n ∂volume,
      0 < density l A B x y ∧ density l A B x y ≠ ∞ := by
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  filter_upwards [volume.ae_ne (0 : Space n), volume.ae_ne x] with y hy he
  have hxy := sub_ne_zero.mpr he.symm
  unfold density
  exact ⟨ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.rpow_pos (enorm_pos.mpr hx) enorm_ne_top).ne'
    (ENNReal.rpow_pos (enorm_pos.mpr hy) enorm_ne_top).ne').ne'
    (ENNReal.rpow_pos (enorm_pos.mpr hxy) enorm_ne_top).ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.mpr hx) enorm_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.mpr hy) enorm_ne_top))
      (ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.mpr hxy) enorm_ne_top)⟩

private def area (n : ℕ) := (volume : Measure (Space n)).toSphere.real univ

private lemma areaPos [NeZero n] : 0 < area n := surface_real_univ_pos (NeZero.pos n)

private lemma windowMass [NeZero n] {a b : ℝ} (_hab : a ≤ b) :
    (∫⁻ x : Space n in {x | log ‖x‖ ∈ Icc a b}, rho x) =
      ENNReal.ofReal (area n * (b - a)) := by
  let f := fun r : ℝ => (Icc a b).indicator (fun _ => (ENNReal.ofReal r) ^ (-(n : ℝ))) (log r)
  have hf : Measurable f := by
    have he : f = (log ⁻¹' Icc a b).indicator (fun r => (ENNReal.ofReal r) ^ (-(n : ℝ))) := by
      funext r
      by_cases h : log r ∈ Icc a b <;> simp [f, h]
    rw [he]
    exact (ENNReal.measurable_ofReal.pow_const _).indicator (measurable_log measurableSet_Icc)
  have he : (∫⁻ x : Space n in {x | log ‖x‖ ∈ Icc a b}, rho x) =
      ∫⁻ x : Space n, f ‖x‖ := by
    rw [← lintegral_indicator (show MeasurableSet {x : Space n | log ‖x‖ ∈ Icc a b} from measurable_norm.log measurableSet_Icc)]
    refine lintegral_congr fun x => ?_
    simp only [f, indicator, mem_ofPred_eq, rho, ofReal_norm]
    split_ifs <;> rfl
  rw [he, lintegral_radial_log hf]
  have hi : (fun t : ℝ => ENNReal.ofReal (exp ((n : ℝ) * t)) * f (exp t)) =
      (Icc a b).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    by_cases h : t ∈ Icc a b
    · simp only [f, log_exp, indicator_of_mem h]
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.ofReal_mul (exp_pos _).le,
        ← exp_mul, ← exp_add, show (n : ℝ) * t + t * -(n : ℝ) = 0 by ring, exp_zero, ENNReal.ofReal_one]
    simp [f,h]
  have hfin : (volume : Measure (Space n)).toSphere univ ≠ ∞ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne
  rw [hi, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc,
    ENNReal.ofReal_mul (areaPos (n := n)).le, area, Measure.real, ENNReal.ofReal_toReal hfin]

private lemma bandMass [NeZero n] {T : ℝ} (ht : 0 < T) :
    (∫⁻ x : Space n in band n T, rho x) = ENNReal.ofReal (2 * area n * T) := by
  have he : band n T = {x : Space n | log ‖x‖ ∈ Icc (-T) T} := by
    ext x
    change |log ‖x‖| ≤ T ↔ -T ≤ log ‖x‖ ∧ log ‖x‖ ≤ T
    exact abs_le
  rw [he, windowMass (by linarith : -T ≤ T)]
  congr 1
  ring

private lemma densScale {l A B : ℝ} (h : A + B = l) {r : ℝ} (hr : 0 < r)
    (x y : Space n) (hx : x ≠ 0) (hy : y ≠ 0) (he : x ≠ y) :
    ENNReal.ofReal (r ^ (n : ℝ)) * density l A B (r • x) (r • y) =
      (ENNReal.ofReal r) ^ (-(n : ℝ)) * density l A B x y := by
  have hs (z : Space n) : ‖r • z‖ₑ = ENNReal.ofReal r * ‖z‖ₑ := by
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le, ofReal_norm]
  have hr0 := (ENNReal.ofReal_pos.mpr hr).ne'
  unfold density
  rw [← smul_sub, hs, hs, hs, ← ENNReal.ofReal_rpow_of_pos hr,
    ENNReal.mul_rpow_of_ne_zero hr0 (enorm_ne_zero.mpr hx),
    ENNReal.mul_rpow_of_ne_zero hr0 (enorm_ne_zero.mpr hy),
    ENNReal.mul_rpow_of_ne_zero hr0 (enorm_ne_zero.mpr (sub_ne_zero.mpr he))]
  have ht : (ENNReal.ofReal r) ^ (n : ℝ) * (ENNReal.ofReal r) ^ (A - (n : ℝ)) *
      (ENNReal.ofReal r) ^ (B - (n : ℝ)) * (ENNReal.ofReal r) ^ (-l) =
      (ENNReal.ofReal r) ^ (-(n : ℝ)) := by
    rw [← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top, ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top]
    congr 1
    linarith
  rw [← ht]
  ring

private def slice (l A B : ℝ) (z : Space n) (T : ℝ) :=
  ∫⁻ y in band n T, density l A B z y

private def whole (l A B : ℝ) (z : Space n) := ∫⁻ y, density l A B z y

private lemma rowChange [NeZero n] {l A B : ℝ} (h : A + B = l)
    {z : Space n} (hz : ‖z‖ = 1) {x : Space n} (hx : x ≠ 0)
    (f : Space n → ℝ≥0∞) :
    let L := OddReflection.σ (z - ‖x‖⁻¹ • x)
    (∫⁻ y, density l A B x y * f y) =
      rho x * ∫⁻ y, density l A B z y * f (‖x‖ • L y) := by
  intro L
  have hr := norm_pos_iff.mpr hx
  have he : L z = ‖x‖⁻¹ • x := Submodule.reflection_sub (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', hz])
  have hex : ‖x‖ • L z = x := by rw [he, smul_inv_smul₀ hr.ne']
  have hc := lintegral_comp_smul_sub (fun y => density l A B x y * f y) hr 0
  simp only [sub_zero] at hc
  rw [rho, ← hc, ← L.measurePreserving.lintegral_comp_emb L.toHomeomorph.measurableEmbedding,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.mpr hx) enorm_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : Space n), volume.ae_ne z] with y hy hyz
  have hL : density l A B (L z) (L y) = density l A B z y := by
    unfold density
    rw [← map_sub, ← ofReal_norm, L.norm_map, ← ofReal_norm (L y), L.norm_map,
      ← ofReal_norm (L (z-y)), L.norm_map, ofReal_norm, ofReal_norm, ofReal_norm]
  have hd := densScale h hr (L z) (L y)
    (by rw [he]; exact smul_ne_zero (inv_ne_zero hr.ne') hx)
    (L.map_ne_zero_iff.mpr hy) (L.injective.ne hyz.symm)
  rw [hex,hL,ofReal_norm] at hd
  rw [← mul_assoc, hd, mul_assoc]

private def slab (p T : ℝ) (x : Space n) : ℝ≥0∞ :=
  (band n T).indicator (fun z => ‖z‖ₑ ^ (-(n : ℝ) / p)) x

private lemma slabMeas (p T : ℝ) : Measurable (slab (n := n) p T) :=
  (measurable_id.enorm.pow_const _).indicator (measurableBand T)

private lemma slabMass [NeZero n] {p T : ℝ} (hp : 0 < p) (ht : 0 < T) :
    (∫⁻ x : Space n, slab p T x ^ p) = ENNReal.ofReal (2 * area n * T) := by
  rw [← bandMass ht, ← lintegral_indicator (measurableBand T)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ band n T
  · rw [slab, indicator_of_mem h, indicator_of_mem h, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp.ne']
    rfl
  simp only [slab, indicator_of_notMem h, ENNReal.zero_rpow_of_pos hp]

private lemma rescaleUnit {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {F : Space n → ℝ≥0∞}
    (hf : Measurable F) (hi : (∫⁻ x, F x ^ p) = ENNReal.ofReal b) :
    ∃ f : Space n → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal p) volume = 1 ∧
      ∀ᵐ x ∂volume, F x = ENNReal.ofReal (b ^ (1/p)) * ENNReal.ofReal (f x) := by
  let a := ENNReal.ofReal (b ^ (1/p))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hb _)).ne'
  have ha' : a ≠ ∞ := ENNReal.ofReal_ne_top
  let f := fun x => (a⁻¹ * F x).toReal
  have hn : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have he : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) = a⁻¹ * F x := by
    filter_upwards [ae_lt_top (hf.pow_const p) (hi.trans_ne ENNReal.ofReal_ne_top)] with x hx
    have hx' : F x ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos hp] at hx
      exact lt_irrefl _ hx
    exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) hx')
  refine ⟨f, (measurable_const.mul hf).ennreal_toReal, hn, ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
    have ht : (∫⁻ x, ‖f x‖ₑ ^ p) = (a ^ p)⁻¹ * ∫⁻ x, F x ^ p := by
      rw [← lintegral_const_mul _ (hf.pow_const p)]
      refine lintegral_congr_ae (he.mono fun x hx => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal (hn x), hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow]
    have hap : a ^ p = ENNReal.ofReal b := by
      unfold a
      rw [← ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    rw [ht, hi, hap, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top, ENNReal.one_rpow]
  · filter_upwards [he] with x hx
    change F x = a * ENNReal.ofReal (f x)
    rw [hx, ← mul_assoc, ENNReal.mul_inv_cancel ha ha', one_mul]

private lemma belowRaw {α β γ p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) {F G : Space n → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    (hi : (∫⁻ x, F x ^ p) = ENNReal.ofReal a) (hj : (∫⁻ x, G x ^ q) = ENNReal.ofReal b) :
    swFunctionalENNReal n α β γ F G ≤
      ENNReal.ofReal (a ^ (1/p) * b ^ (1/q)) * raw n α β γ p q := by
  obtain ⟨f,mf,nf,uf,ef⟩ := rescaleUnit hp ha hf hi
  obtain ⟨g,mg,ng,ug,eg⟩ := rescaleUnit hq hb hg hj
  have hu : swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) ≤
      raw n α β γ p q :=
    le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le mf (le_iSup_of_le mg (le_iSup_of_le nf
      (le_iSup_of_le ng (le_iSup_of_le uf (le_iSup_of_le ug le_rfl)))))))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hu _)
  unfold swFunctionalENNReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ef.mono fun x hx => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (eg.mono fun y hy => ?_)
  dsimp only
  rw [hx,hy,ENNReal.ofReal_mul (rpow_pos_of_pos ha _).le]
  ring

private lemma balanceId [NeZero n] {α β γ p q : ℝ}
    (h : 1/p + 1/q = 1 + (α-β-γ)/(n : ℝ)) :
    ((n : ℝ) * (1 - 1/p) - β) + ((n : ℝ) * (1 - 1/q) - γ) = n - α := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he := congrArg (fun z => (n : ℝ) * z) h
  rw [mul_add, mul_add, mul_div_cancel₀ _ hn] at he
  linarith

private lemma densEq {α β γ p q : ℝ} {x y : Space n} (hx : x ≠ 0) (hy : y ≠ 0) :
    density (n - α) ((n : ℝ) * (1 - 1/p) - β) ((n : ℝ) * (1 - 1/q) - γ) x y =
    ‖x‖ₑ ^ (-(n : ℝ)/p) * ‖y‖ₑ ^ (-(n : ℝ)/q) * swKernelENNReal n α β γ x y := by
  unfold density swKernelENNReal
  rw [show (n : ℝ) * (1 - 1/p) - β - n = -(n : ℝ)/p + -β by ring,
    show (n : ℝ) * (1 - 1/q) - γ - n = -(n : ℝ)/q + -γ by ring,
    ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hx) enorm_ne_top,
    ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hy) enorm_ne_top, show -((n : ℝ) - α) = -(n : ℝ) + α by ring]
  ring

private def boxes (n : ℕ) (l A B p q : ℝ) (S : ℝ≥0∞) :=
  ∀ R T : ℝ, 0 < R → 0 < T →
    (∫⁻ x in band n R, ∫⁻ y in band n T, density l A B x y) ≤
      ENNReal.ofReal ((2*area n*R) ^ (1/p) * (2*area n*T) ^ (1/q)) * S

private lemma rawBoxes [NeZero n] {α β γ p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    boxes n (n - α) ((n : ℝ)*(1-1/p)-β) ((n : ℝ)*(1-1/q)-γ) p q (raw n α β γ p q) := by
  intro R T hR hT
  refine le_trans (le_of_eq ?_) (belowRaw hp hq (by have := areaPos (n := n); positivity)
    (by have := areaPos (n := n); positivity) (slabMeas p R) (slabMeas q T)
    (slabMass hp hR) (slabMass hq hT))
  unfold swFunctionalENNReal
  rw [← lintegral_indicator (measurableBand R)]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  by_cases hr : x ∈ band n R
  · rw [indicator_of_mem hr, ← lintegral_indicator (measurableBand T)]
    refine lintegral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    by_cases ht : y ∈ band n T
    · rw [indicator_of_mem ht, densEq hx hy, slab, slab, indicator_of_mem hr, indicator_of_mem ht]
    simp [slab, ht]
  simp [slab,hr]

private lemma boxesFlip {l A B p q : ℝ} {S : ℝ≥0∞} (h : boxes n l A B p q S) :
    boxes n l B A q p S := by
  intro R T hr ht
  simp_rw [densFlip l A B]
  rw [lintegral_lintegral_swap (f := fun y x => density l A B x y)
    ((densMeas l A B).comp measurable_swap).aemeasurable, mul_comm ((2*area n*R) ^ (1/q))]
  exact h T R ht hr

private lemma slabEstimate [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) {z : Space n} (hz : ‖z‖ = 1)
    {R T : ℝ} (hr : 0 < R) (ht : 0 < T) :
    ENNReal.ofReal (2 * area n * R) * slice l A B z T ≤
      ENNReal.ofReal ((2*area n*R) ^ (1/p) * (2*area n*(R+T)) ^ (1/q)) * S := by
  refine le_trans ?_ (hc R (R+T) hr (add_pos hr ht))
  rw [← bandMass hr, ← lintegral_mul_const _ (show Measurable (@rho n) from measurable_id.enorm.pow_const _)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableBand R), ae_restrict_of_ae (volume.ae_ne (0 : Space n))]
    with x hx hx0
  let f := (band n (R+T)).indicator (fun _ => (1 : ℝ≥0∞))
  have he : (∫⁻ y in band n (R+T), density l A B x y) =
      ∫⁻ y, density l A B x y * f y := by
    rw [← lintegral_indicator (measurableBand _)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ band n (R+T) <;> simp [f,hy]
  rw [he, rowChange h hz hx0 f]
  refine mul_le_mul_right ?_ _
  rw [slice, ← lintegral_indicator (measurableBand _)]
  refine lintegral_mono_ae ?_
  filter_upwards [volume.ae_ne (0 : Space n)] with y hy
  by_cases hyt : y ∈ band n T
  · let L := OddReflection.σ (z - ‖x‖⁻¹ • x)
    have hmem : ‖x‖ • L y ∈ band n (R+T) := by
      change |log ‖‖x‖ • L y‖| ≤ R+T
      rw [norm_smul, norm_norm, L.norm_map, log_mul (norm_ne_zero_iff.mpr hx0) (norm_ne_zero_iff.mpr hy)]
      exact (abs_add_le _ _).trans (add_le_add hx hyt)
    rw [indicator_of_mem hyt, show f (‖x‖ • L y) = 1 from indicator_of_mem hmem _, mul_one]
  rw [indicator_of_notMem hyt]
  exact bot_le

private lemma boxReal [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) (hs : S ≠ ∞) {z : Space n} (hz : ‖z‖ = 1)
    {R T : ℝ} (hr : 0 < R) (ht : 0 < T) :
    slice l A B z T ≠ ∞ ∧
    2 * area n * R * (slice l A B z T).toReal ≤
      ((2*area n*R) ^ (1/p) * (2*area n*(R+T)) ^ (1/q)) * S.toReal := by
  have hω := areaPos (n := n)
  have hv := slabEstimate h hc hz hr ht
  have hf : ENNReal.ofReal ((2*area n*R) ^ (1/p) * (2*area n*(R+T)) ^ (1/q)) * S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have ha : 0 < 2 * area n * R := by positivity
  have hfin : slice l A B z T ≠ ∞ := by
    intro he
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hv
    exact hf (top_unique hv)
  have ht' := ENNReal.toReal_mono hf hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (by positivity)] at ht'
  exact ⟨hfin,ht'⟩

private lemma throughWindows [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) (hs : S ≠ ∞) (_hq : 0 < q) {z : Space n} (hz : ‖z‖ = 1)
    {T : ℝ} (ht : 0 < T) :
    ∀ᶠ R : ℝ in atTop, (slice l A B z T).toReal ≤
      (2*area n*R) ^ (1/p+1/q-1) * (1+T/R) ^ (1/q) * S.toReal := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  have ha := areaPos (n := n)
  have hv := (boxReal h hc hs hz hr ht).2
  have hpos : 0 < 2*area n*R := by positivity
  apply le_of_mul_le_mul_left _ hpos
  refine hv.trans_eq ?_
  rw [show 2*area n*(R+T) = (2*area n*R) * (1+T/R) by field_simp,
    mul_rpow hpos.le (by positivity), rpow_sub_one hpos.ne', rpow_add hpos]
  field_simp

/-! ### Lower bounds from growing annuli -/

private lemma wholePos [NeZero n] (l A B : ℝ) {z : Space n} (hz : ‖z‖ = 1) :
    0 < whole l A B z := by
  have h0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact one_pos)
  refine pos_iff_ne_zero.mpr fun h => ?_
  have hm : Measurable (density l A B z) := by unfold density; fun_prop
  unfold whole at h
  have he := (lintegral_eq_zero_iff hm).mp h
  obtain ⟨y,hy,hyz,he'⟩ := ((volume.ae_ne (0 : Space n)).and ((volume.ae_ne z).and he)).exists
  have hp : 0 < density l A B z y := by
    unfold density
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.rpow_pos (enorm_pos.mpr h0) enorm_ne_top).ne'
      (ENNReal.rpow_pos (enorm_pos.mpr hy) enorm_ne_top).ne').ne'
      (ENNReal.rpow_pos (enorm_pos.mpr (sub_ne_zero.mpr hyz.symm)) enorm_ne_top).ne'
  exact hp.ne' he'

private lemma wholeBound {l A B : ℝ} {z : Space n} {S : ℝ≥0∞}
    (h : ∀ T, 0 < T → slice l A B z T ≤ S) : whole l A B z ≤ S := by
  let s := fun i : ℕ => band n ((i : ℝ) + 1)
  have hd : Monotone s := by
    intro i j hij x hx
    change |log ‖x‖| ≤ (i : ℝ) + 1 at hx
    change |log ‖x‖| ≤ (j : ℝ) + 1
    exact hx.trans (by gcongr)
  have hu : (⋃ i, s i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi⟩ := exists_nat_gt |log ‖x‖|
    exact mem_iUnion.mpr ⟨i, show |log ‖x‖| ≤ (i : ℝ) + 1 by linarith⟩
  have he := setLIntegral_iUnion_of_directed (μ := volume) (density l A B z) hd.directed_le
  rw [hu, Measure.restrict_univ] at he
  exact he.le.trans (iSup_le fun i => h ((i : ℝ) + 1) (by positivity))

private lemma windowLimit (T q : ℝ) :
    Tendsto (fun R : ℝ => (1 + T/R) ^ (1/q)) atTop (𝓝 1) := by
  have ht : Tendsto (fun R : ℝ => T / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun R : ℝ => 1 + T/R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
  simpa using hu.rpow_const (p := 1/q) (.inl one_ne_zero)

private lemma lowerEndpoint [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) (hq : 0 < q) (he : 1/p + 1/q = 1)
    {z : Space n} (hz : ‖z‖ = 1) : whole l A B z ≤ S := by
  by_cases hs : S = ∞
  · exact hs.symm ▸ le_top
  apply wholeBound
  intro T ht
  have hv := throughWindows h hc hs hq hz ht
  simp only [he, sub_self, Real.rpow_zero, one_mul] at hv
  rw [← ENNReal.toReal_le_toReal (boxReal h hc hs hz one_pos ht).1 hs]
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds ((windowLimit T q).mul_const S.toReal) hv

private lemma subcriticalBlowup [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) (hq : 0 < q) (he : 1/p + 1/q < 1)
    {z : Space n} (hz : ‖z‖ = 1) : S = ∞ := by
  by_contra hs
  apply (wholePos l A B hz).not_ge
  apply wholeBound
  intro T ht
  have hv := throughWindows h hc hs hq hz ht
  have hω := areaPos (n := n)
  have hr : Tendsto (fun R : ℝ => (2 * area n * R) ^ (1/p + 1/q - 1)) atTop (𝓝 0) := by
    rw [show 1/p + 1/q - 1 = -(1 - (1/p + 1/q)) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * area n))
  rw [← ENNReal.toReal_le_toReal (boxReal h hc hs hz one_pos ht).1 ENNReal.zero_ne_top]
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hr.mul (windowLimit T q)).mul_const S.toReal) hv

private lemma badSlice [NeZero n] {l A B T : ℝ} (hl : 0 < l) (hb : B ≤ 0)
    (ht : 0 < T) {z : Space n} (hz : ‖z‖ = 1) :
    ENNReal.ofReal (2 ^ (-l) * (area n * T)) ≤ slice l A B z T := by
  let s := {y : Space n | log ‖y‖ ∈ Icc (-T) 0}
  have hsub : s ⊆ band n T := fun y hy => abs_le.mpr ⟨hy.1,hy.2.trans ht.le⟩
  have hw := windowMass (n := n) (neg_nonpos.mpr ht.le)
  rw [zero_sub, neg_neg] at hw
  rw [ENNReal.ofReal_mul (by positivity), ← hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (f := density l A B z) hsub)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet s from measurable_norm.log measurableSet_Icc),
    ae_restrict_of_ae (volume.ae_ne (0 : Space n)), ae_restrict_of_ae (volume.ae_ne z)] with y hy hy0 hyz
  have hyp := norm_pos_iff.mpr hy0
  have hy1 : ‖y‖ ≤ 1 := (log_nonpos_iff hyp.le).mp hy.2
  have hzy := norm_pos_iff.mpr (sub_ne_zero.mpr hyz.symm)
  have hle : ‖z-y‖ ≤ 2 := (norm_sub_le z y).trans (by linarith)
  have hB : 1 ≤ ‖y‖ ^ B := by simpa using Real.rpow_le_rpow_of_nonpos hyp hy1 hb
  have hK := Real.rpow_le_rpow_of_nonpos hzy hle (neg_nonpos.mpr hl.le)
  have hY := mul_le_mul_of_nonneg_right hB (rpow_pos_of_pos hyp (-(n:ℝ))).le
  rw [one_mul, ← Real.rpow_add hyp, ← sub_eq_add_neg] at hY
  unfold rho density
  rw [← ofReal_norm z, hz, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
    ← ofReal_norm y, ← ofReal_norm (z-y), ENNReal.ofReal_rpow_of_pos hyp,
    ENNReal.ofReal_rpow_of_pos hyp, ENNReal.ofReal_rpow_of_pos hzy, mul_comm]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal hY) (ENNReal.ofReal_le_ofReal hK) (by positivity) (by positivity)

private lemma badEnd [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hc : boxes n l A B p q S) (hl : 0 < l) (hq : 1 < q) (hb : B ≤ 0)
    {z : Space n} (hz : ‖z‖ = 1) : S = ∞ := by
  by_contra hs
  have hω := areaPos (n := n)
  have hq0 : 0 < q := by linarith
  let c := 2 * area n * 2 ^ (-l) * area n
  let d := (2 * area n) ^ (1/p) * (4 * area n) ^ (1/q) * S.toReal
  have hc0 : 0 < c := by unfold c; positivity
  have hq1 : 0 < 1 - 1/q := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt one_pos hq)
  obtain ⟨T, ht, hd⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hq1).eventually (eventually_gt_atTop (d / c)))).exists
  have ht0 : 0 < T := by linarith
  have hreal := boxReal h hc hs hz one_pos ht0
  have hlow := ENNReal.toReal_mono hreal.1 (badSlice hl hb ht0 hz)
  rw [ENNReal.toReal_ofReal (by positivity)] at hlow
  have hhigh : c * T ≤ d * T ^ (1/q) := by
    calc
      c * T = 2 * area n * 1 * (2 ^ (-l) * (area n * T)) := by unfold c; ring
      _ ≤ 2 * area n * 1 * (slice l A B z T).toReal := by gcongr
      _ ≤ _ := hreal.2
      _ ≤ (2*area n) ^ (1/p) * (4*area n*T) ^ (1/q) * S.toReal := by
        rw [mul_one]
        have hk : 2*area n*(1+T) ≤ 4*area n*T := by nlinarith
        gcongr
      _ = d * T ^ (1/q) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 4*area n) ht0.le]
        unfold d
        ring
  have hd' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc0).mp hd) (rpow_pos_of_pos ht0 (1/q))
  change d * T ^ (1/q) < T ^ (1 - 1/q) * c * T ^ (1/q) at hd'
  rw [mul_comm _ c, mul_assoc c, ← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one] at hd'
  exact hhigh.not_gt hd'

/-- A nonpositive endpoint exponent makes the unit-pair supremum infinite,
including equality at the logarithmic threshold. -/
theorem bare_boundary_divergence_A_or_B_nonpos (n : ℕ) (α β γ p q : ℝ)
    (hn : 1 ≤ n) (_ha : 0 < α) (han : α < n) (hp : 1 < p) (hq : 1 < q)
    (_hb : 0 ≤ β) (_hg : 0 ≤ γ) (bal : 1/p + 1/q = 1 + (α-β-γ)/(n : ℝ))
    (hbad : (n : ℝ)*(1-1/p)-β ≤ 0 ∨ (n : ℝ)*(1-1/q)-γ ≤ 0) :
    let sharpSWConstant_raw :=
      ⨆ (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
        (_ : Measurable f) (_ : Measurable g) (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
        (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
        (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
    sharpSWConstant_raw = ⊤ := by
  let : NeZero n := ⟨by omega⟩
  let z : Space n := EuclideanSpace.single ⟨0,hn⟩ 1
  have hz : ‖z‖ = 1 := by simp [z]
  have h := balanceId bal
  have hc := rawBoxes (n := n) (α := α) (β := β) (γ := γ) (zero_lt_one.trans hp) (zero_lt_one.trans hq)
  rcases hbad with hA | hB
  · exact badEnd ((add_comm _ _).trans h) (boxesFlip hc) (sub_pos.mpr han) hp hA hz
  exact badEnd h hc (sub_pos.mpr han) hq hB hz

/-- Below zero effective order even fixed relative windows force divergence. -/
theorem bare_boundary_divergence_delta_neg (n : ℕ) (α β γ p q : ℝ)
    (hn : 1 ≤ n) (_ha : 0 < α) (_han : α < n) (hp : 1 < p) (hq : 1 < q)
    (_hb : 0 ≤ β) (_hg : 0 ≤ γ) (bal : 1/p + 1/q = 1 + (α-β-γ)/(n : ℝ))
    (_hA : 0 < (n : ℝ)*(1-1/p)-β) (_hB : 0 < (n : ℝ)*(1-1/q)-γ) (hd : α-β-γ < 0) :
    let sharpSWConstant_raw :=
      ⨆ (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
        (_ : Measurable f) (_ : Measurable g) (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
        (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
        (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
    sharpSWConstant_raw = ⊤ := by
  let : NeZero n := ⟨by omega⟩
  let z : Space n := EuclideanSpace.single ⟨0,hn⟩ 1
  have hz : ‖z‖ = 1 := by simp [z]
  have h := balanceId bal
  have hc := rawBoxes (n := n) (α := α) (β := β) (γ := γ) (zero_lt_one.trans hp) (zero_lt_one.trans hq)
  have hdim : (0 : ℝ) < n := by exact_mod_cast hn
  exact subcriticalBlowup h hc (zero_lt_one.trans hq)
    (bal.trans_lt (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hd hdim))) hz

/-! ### Integrability at the two poles and at infinity -/

private lemma wholeFinite [NeZero n] {l A B : ℝ} (h : A+B=l) (hl : l < n)
    (ha : 0 < A) (hb : 0 < B) {z : Space n} (hz : ‖z‖ = 1) :
    whole l A B z < ∞ := by
  let u := (ball (0 : Space n) (1/2)).indicator (fun y => ‖y‖ ^ (B - (n : ℝ)))
  let v := (ball (0 : Space n) 3).indicator (fun y => ‖y‖ ^ (-l))
  let w := (ball (0 : Space n) 1)ᶜ.indicator (fun y => ‖y‖ ^ (-((n : ℝ) + A)))
  let c := (1/2 : ℝ) ^ (-l)
  let d := (1/2 : ℝ) ^ (B - (n:ℝ))
  have hi : Integrable u volume :=
    (integral_ball_rpow (n := n) (p := B - (n : ℝ)) (by linarith)
      (by norm_num : (0 : ℝ) < 1/2)).1.integrable_indicator measurableSet_ball
  have hj : Integrable v volume :=
    (integral_ball_rpow (n := n) (p := -l) (by linarith)
      (by norm_num : (0 : ℝ) < 3)).1.integrable_indicator measurableSet_ball
  have hk : Integrable w volume := by
    have he := compl_ball_kernel_memLp (n := n) (l := n + A) (q := 1) one_pos (by linarith)
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at he
    exact he
  have hv : Integrable (fun y => v (z-y)) volume :=
    (Measure.measurePreserving_sub_left volume z).integrable_comp_of_integrable hj
  have hm : Integrable (fun y => c * u y + d * v (z-y) + c * w y) volume :=
    ((hi.const_mul c).add (hv.const_mul d)).add (hk.const_mul c)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hm.lintegral_lt_top
  filter_upwards [volume.ae_ne (0 : Space n), volume.ae_ne z] with y hy hyz
  have h1 := norm_pos_iff.mpr hy
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr hyz.symm)
  have hu' : 0 ≤ u y := indicator_nonneg (fun _ _ => by positivity) y
  have hv' : 0 ≤ v (z-y) := indicator_nonneg (fun _ _ => by positivity) _
  have hw' : 0 ≤ w y := indicator_nonneg (fun _ _ => by positivity) y
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hcy := mul_nonneg hc.le hu'
  have hdy := mul_nonneg hd.le hv'
  have hwy := mul_nonneg hc.le hw'
  have hneg : -l ≤ 0 := by linarith
  have hz' : 1 ≤ ‖z-y‖ + ‖y‖ := by linarith [norm_sub_norm_le z y]
  have hy' : ‖y‖ ≤ ‖z-y‖ + 1 := by linarith [norm_sub_norm_le y z, norm_sub_rev y z]
  unfold density
  rw [← ofReal_norm z, hz, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
    ← ofReal_norm y, ← ofReal_norm (z-y), ENNReal.ofReal_rpow_of_pos h1,
    ENNReal.ofReal_rpow_of_pos h2, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hy₀ : ‖y‖ < 1/2
  · refine le_trans ?_ ((le_add_of_nonneg_right hdy).trans (le_add_of_nonneg_right hwy))
    have hs : y ∈ ball (0 : Space n) (1/2) := by simpa using hy₀
    unfold u
    rw [indicator_of_mem hs, mul_comm c]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) (by linarith) hneg) (by positivity)
  by_cases hy₁ : ‖y‖ < 2
  · refine le_trans ?_ ((le_add_of_nonneg_left hcy).trans (le_add_of_nonneg_right hwy))
    have hs : z-y ∈ ball (0 : Space n) 3 := by
      rw [mem_ball, dist_zero_right]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    unfold v
    rw [indicator_of_mem hs]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) (le_of_not_gt hy₀) (by linarith))
      (by positivity)
  have hs : y ∈ (ball (0 : Space n) 1)ᶜ := by
    rw [mem_compl_iff, mem_ball, dist_zero_right]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hcy hdy))
  unfold w
  rw [indicator_of_mem hs]
  have hzt : 1/2 * ‖y‖ ≤ ‖z-y‖ := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) hzt hneg) (by positivity)) ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) h1.le, mul_left_comm,
    ← Real.rpow_add h1, show B - (n:ℝ) + -l = -((n:ℝ) + A) by linarith]

private lemma rhoInfinite [NeZero n] : (∫⁻ x : Space n, rho x) = ∞ := by
  let S := ∫⁻ x : Space n, rho x
  by_contra hs
  have hω := areaPos (n := n)
  let T := (S.toReal + 1) / (2 * area n)
  have ht : 0 < T := by unfold T; positivity
  have h : (∫⁻ x in band n T, rho x) ≤ S := setLIntegral_le_lintegral _ _
  rw [bandMass ht, show 2 * area n * T = S.toReal + 1 by
    exact mul_div_cancel₀ _ (by positivity)] at h
  have hv := ENNReal.toReal_mono hs h
  rw [ENNReal.toReal_ofReal (by positivity)] at hv
  change S.toReal + 1 ≤ S.toReal at hv
  linarith

private lemma noConstant [NeZero n] {F : Space n → ℝ≥0∞}
    (hf : (∫⁻ x, rho x * F x) = 1) {c : ℝ≥0∞} (he : ∀ᵐ x ∂volume, F x = c) : False := by
  have h : (∫⁻ x, rho x * F x) = ∞ * c := by
    rw [← rhoInfinite (n := n), ← lintegral_mul_const _
      (show Measurable (@rho n) from measurable_id.enorm.pow_const _)]
    exact lintegral_congr_ae (he.mono fun _ hx => congrArg _ hx)
  rw [hf] at h
  by_cases hc : c = 0
  · simp [hc] at h
  exact ENNReal.one_ne_top (h.trans (ENNReal.top_mul hc))

/-! ### Strict Young inequality for the homogeneous density -/

private def renorm (p : ℝ) (f : Space n → ℝ) (x : Space n) :=
  ‖x‖ₑ ^ ((n:ℝ)/p) * ENNReal.ofReal (f x)

private lemma renormMeas (p : ℝ) {f : Space n → ℝ} (hm : AEMeasurable f volume) :
    AEMeasurable (renorm p f) volume :=
  ((measurable_id.enorm.pow_const _).aemeasurable).mul hm.ennreal_ofReal

private lemma renormFinite [NeZero n] (p : ℝ) (f : Space n → ℝ) :
    ∀ᵐ x ∂volume, renorm p f x ≠ ∞ := by
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (enorm_ne_zero.mpr hx) enorm_ne_top) ENNReal.ofReal_ne_top

private lemma renormMass [NeZero n] {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hn : ∀ᵐ x ∂volume, 0 ≤ f x) (hu : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    (∫⁻ x, rho x * renorm p f x ^ p) = 1 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le] at hu
  have he : (∫⁻ x, ‖f x‖ₑ ^ p) = 1 := by
    apply ENNReal.rpow_left_injective (one_div_ne_zero hp.ne')
    simpa only [ENNReal.one_rpow] using hu
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [hn, volume.ae_ne (0 : Space n)] with x hx hx0
  rw [rho, renorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    div_mul_cancel₀ _ hp.ne', ← mul_assoc, ← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hx0) enorm_ne_top,
    neg_add_cancel, ENNReal.rpow_zero, one_mul, Real.enorm_eq_ofReal hx]

private lemma renormCancel {x : Space n} (hx : x ≠ 0) (p : ℝ) (f : Space n → ℝ) :
    ‖x‖ₑ ^ (-(n:ℝ)/p) * renorm p f x = ENNReal.ofReal (f x) := by
  rw [renorm, ← mul_assoc, ← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hx) enorm_ne_top,
    neg_div, neg_add_cancel, ENNReal.rpow_zero, one_mul]

private lemma renormPair [NeZero n] {α β γ p q : ℝ} {f g : Space n → ℝ}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
      ∫⁻ w : Space n × Space n,
        density (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) w.1 w.2 *
          (renorm p f w.1 * renorm q g w.2) ∂volume.prod volume := by
  unfold swFunctionalENNReal
  have hm : AEMeasurable (fun w : Space n × Space n =>
        density (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) w.1 w.2 *
          (renorm p f w.1 * renorm q g w.2)) (volume.prod volume) :=
    (densMeas _ _ _).aemeasurable.mul
      ((renormMeas p hf).comp_fst.mul (renormMeas q hg).comp_snd)
  rw [lintegral_prod _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : Space n)] with y hy
  rw [densEq hx hy, ← renormCancel hx p f, ← renormCancel hy q g]
  ring

private lemma marginal [NeZero n] {l A B : ℝ} (h : A+B=l)
    {z : Space n} (hz : ‖z‖ = 1) {F : Space n → ℝ≥0∞}
    (hm : AEMeasurable F volume) (hu : (∫⁻ x, rho x * F x) = 1) :
    (∫⁻ x, ∫⁻ y, density l A B x y * F x) = whole l A B z := by
  have hr : Measurable (@rho n) := measurable_id.enorm.pow_const _
  have he : (∫⁻ x, ∫⁻ y, density l A B x y * F x) =
      ∫⁻ x, rho x * F x * whole l A B z := by
    refine lintegral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with x hx
    have hd : Measurable (density l A B x) := by unfold density; fun_prop
    have hx' : (∫⁻ y, density l A B x y) = rho x * whole l A B z := by
      simpa only [mul_one,whole] using rowChange h hz hx (fun _ => 1)
    rw [lintegral_mul_const _ hd, hx', mul_right_comm]
  have hF : AEMeasurable (fun x => rho x * F x) volume := hr.aemeasurable.mul hm
  rw [he, lintegral_mul_const'' _ hF, hu, one_mul]

private def youngCost (l A B p q : ℝ) (z : Space n) :=
  whole l A B z / ENNReal.ofReal p + whole l B A z / ENNReal.ofReal q

private lemma youngCostFinite {l A B p q : ℝ} (h : Real.HolderConjugate p q)
    {z : Space n} (hu : whole l A B z < ∞) (hv : whole l B A z < ∞) :
    youngCost l A B p q z < ∞ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top hu.ne (ENNReal.ofReal_pos.mpr h.pos).ne',
    ENNReal.div_lt_top hv.ne (ENNReal.ofReal_pos.mpr h.symm.pos).ne'⟩

private lemma costMean [NeZero n] {l A B p q : ℝ} (h : A+B=l)
    {z : Space n} (hz : ‖z‖ = 1) {F G : Space n → ℝ≥0∞}
    (hf : AEMeasurable F volume) (hg : AEMeasurable G volume)
    (hu : (∫⁻ x, rho x * F x ^ p) = 1) (hv : (∫⁻ y, rho y * G y ^ q) = 1) :
    (∫⁻ w : Space n × Space n, density l A B w.1 w.2 *
        (F w.1 ^ p / ENNReal.ofReal p + G w.2 ^ q / ENNReal.ofReal q) ∂volume.prod volume) =
      youngCost l A B p q z := by
  let D := fun w : Space n × Space n => density l A B w.1 w.2
  let X := fun w : Space n × Space n => D w * F w.1 ^ p
  let Y := fun w : Space n × Space n => D w * G w.2 ^ q
  have hm : AEMeasurable X (volume.prod volume) :=
    (densMeas _ _ _).aemeasurable.mul ((hf.pow_const _).comp_fst)
  have hn : AEMeasurable Y (volume.prod volume) :=
    (densMeas _ _ _).aemeasurable.mul ((hg.pow_const _).comp_snd)
  have hx : (∫⁻ w, X w ∂volume.prod volume) = whole l A B z := by
    rw [lintegral_prod _ hm]
    exact marginal h hz (hf.pow_const p) hu
  have hy : (∫⁻ w, Y w ∂volume.prod volume) = whole l B A z := by
    rw [lintegral_prod_symm _ hn]
    simp only [Y,D,← densFlip l A B]
    exact marginal ((add_comm _ _).trans h) hz (hg.pow_const q) hv
  simp only [mul_add, div_eq_mul_inv, ← mul_assoc]
  change (∫⁻ w, X w * (ENNReal.ofReal p)⁻¹ + Y w * (ENNReal.ofReal q)⁻¹
    ∂volume.prod volume) = _
  have hX : AEMeasurable (fun w => X w * (ENNReal.ofReal p)⁻¹) (volume.prod volume) :=
    hm.mul aemeasurable_const
  rw [lintegral_add_left' hX, lintegral_mul_const'' _ hm,
    lintegral_mul_const'' _ hn, hx, hy]
  rfl

private lemma strictMean [NeZero n] {l A B p q : ℝ} (h : A+B=l)
    (hpq : Real.HolderConjugate p q) {z : Space n} (hz : ‖z‖ = 1)
    (hfin : youngCost l A B p q z < ∞) {F G : Space n → ℝ≥0∞}
    (hf : AEMeasurable F volume) (hg : AEMeasurable G volume)
    (ht : ∀ᵐ x ∂volume, F x ≠ ∞) (ht' : ∀ᵐ y ∂volume, G y ≠ ∞)
    (hu : (∫⁻ x, rho x * F x ^ p) = 1) (hv : (∫⁻ y, rho y * G y ^ q) = 1) :
    (∫⁻ w : Space n × Space n, density l A B w.1 w.2 * (F w.1 * G w.2) ∂volume.prod volume) <
      youngCost l A B p q z := by
  let J := fun w : Space n × Space n => density l A B w.1 w.2 * (F w.1 * G w.2)
  let L := fun w : Space n × Space n => density l A B w.1 w.2 *
    (F w.1 ^ p / ENNReal.ofReal p + G w.2 ^ q / ENNReal.ofReal q)
  have hm : AEMeasurable L (volume.prod volume) :=
    (densMeas _ _ _).aemeasurable.mul
      (((hf.pow_const p).comp_fst.div aemeasurable_const).add
        ((hg.pow_const q).comp_snd.div aemeasurable_const))
  have hle : J ≤ᵐ[volume.prod volume] L :=
    .of_forall fun w => mul_le_mul_right (ENNReal.young_inequality (F w.1) (G w.2) hpq) _
  have he : (∫⁻ w, L w ∂volume.prod volume) = youngCost l A B p q z :=
    costMean h hz hf hg hu hv
  have hj := (lintegral_mono_ae hle).trans_eq he
  refine lt_of_le_of_ne hj fun heq => ?_
  have ha := ae_eq_of_ae_le_of_lintegral_le hle (hj.trans_lt hfin).ne hm (he.trans heq.symm).le
  obtain ⟨x,hx,hxy,hxy'⟩ := (ht.and ((densPos l A B).and (Measure.ae_ae_of_ae_prod ha))).exists
  apply noConstant hv (c := F x ^ p)
  filter_upwards [ht',hxy,hxy'] with y hy hd he'
  change density l A B x y * (F x * G y) =
    density l A B x y * (F x ^ p / ENNReal.ofReal p + G y ^ q / ENNReal.ofReal q) at he'
  have he'' := (ENNReal.young_inequality_eq_iff _ _ hpq).mp
    ((ENNReal.mul_right_inj hd.1.ne' hd.2).mp he')
  rcases he'' with h1 | h2 | h3
  · exact (hx h1.1).elim
  · exact (hy h2.2).elim
  exact h3.symm

private lemma costLower [NeZero n] {l A B p q : ℝ} (h : A+B=l)
    (hpq : Real.HolderConjugate p q) {S : ℝ≥0∞} (hc : boxes n l A B p q S)
    {z : Space n} (hz : ‖z‖ = 1) : youngCost l A B p q z ≤ S := by
  have he : 1/p + 1/q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hx := lowerEndpoint h hc hpq.symm.pos he hz
  have hy := lowerEndpoint ((add_comm _ _).trans h) (boxesFlip hc) hpq.pos
    ((add_comm _ _).trans he) hz
  refine (add_le_add (ENNReal.div_le_div_right hx _) (ENNReal.div_le_div_right hy _)).trans_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hpq.inv_add_inv_ennreal, mul_one]

private lemma strictEndpoint [NeZero n] {α β γ p q : ℝ}
    (h : ((n:ℝ)*(1-1/p)-β) + ((n:ℝ)*(1-1/q)-γ) = n-α)
    (hpq : Real.HolderConjugate p q) {z : Space n} (hz : ‖z‖ = 1)
    (hfin : youngCost (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) p q z < ∞)
    (f g : Space n → ℝ) (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hf₀ : ∀ᵐ x ∂volume, 0 ≤ f x) (hg₀ : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hu : eLpNorm f (ENNReal.ofReal p) volume = 1)
    (hv : eLpNorm g (ENNReal.ofReal q) volume = 1) :
    swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) <
      youngCost (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) p q z := by
  rw [renormPair (p := p) (q := q) hf hg]
  exact strictMean h hpq hz hfin (renormMeas p hf) (renormMeas q hg)
    (renormFinite p f) (renormFinite q g) (renormMass hpq.pos hf₀ hu)
    (renormMass hpq.symm.pos hg₀ hv)

/-- Equality in the estimate on the two marginal masses forces each
of them to equal the supremum. -/
private lemma exactEndpoint [NeZero n] {l A B p q : ℝ} {S : ℝ≥0∞} (h : A+B=l)
    (hpq : Real.HolderConjugate p q) (hc : boxes n l A B p q S)
    {z : Space n} (hz : ‖z‖ = 1) (hfin : whole l B A z < ∞)
    (hu : S ≤ youngCost l A B p q z) : S = whole l A B z := by
  have he : 1/p + 1/q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hx := lowerEndpoint h hc hpq.symm.pos he hz
  have hy := lowerEndpoint ((add_comm _ _).trans h) (boxesFlip hc) hpq.pos
    ((add_comm _ _).trans he) hz
  refine (eq_of_le_of_not_lt hx ?_).symm
  intro hlt
  have hx' := ENNReal.div_lt_div_right (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    ENNReal.ofReal_ne_top hlt
  have hy' := ENNReal.div_le_div_right hy (ENNReal.ofReal q)
  have ht := ENNReal.add_lt_add_of_lt_of_le
    (ENNReal.div_ne_top hfin.ne (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne') hx' hy'
  have hs : S / ENNReal.ofReal p + S / ENNReal.ofReal q = S := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hpq.inv_add_inv_ennreal, mul_one]
  exact hu.not_gt (ht.trans_eq hs)

/-- At effective order zero the positive sharp constant is finite. Every
nonnegative unit pair has strictly smaller pairing. This includes inputs
specified only up to null sets. -/
theorem bare_boundary_unattained_delta_zero (n : ℕ) (α β γ p q : ℝ)
    (hn : 1 ≤ n) (ha : 0 < α) (_han : α < n) (hp : 1 < p) (hq : 1 < q)
    (_hb : 0 ≤ β) (_hg : 0 ≤ γ) (bal : 1/p + 1/q = 1 + (α-β-γ)/(n : ℝ))
    (hA : 0 < (n : ℝ)*(1-1/p)-β) (hB : 0 < (n : ℝ)*(1-1/q)-γ) (hd : α-β-γ = 0) :
    let sharpSWConstant_raw :=
      ⨆ (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
        (_ : Measurable f) (_ : Measurable g) (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
        (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
        (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
    0 < sharpSWConstant_raw ∧ sharpSWConstant_raw < ⊤ ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 → sharpSWConstant_raw =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ‖y‖ₑ ^ ((n : ℝ)*(1-1/q)-γ-n) * ‖z-y‖ₑ ^ (-(n-α))) ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        (∀ᵐ x ∂volume, 0 ≤ f x) → (∀ᵐ y ∂volume, 0 ≤ g y) →
        eLpNorm f (ENNReal.ofReal p) volume = 1 →
        eLpNorm g (ENNReal.ofReal q) volume = 1 →
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) <
          sharpSWConstant_raw := by
  intro S
  let : NeZero n := ⟨by omega⟩
  let z : Space n := EuclideanSpace.single ⟨0,hn⟩ 1
  have hz : ‖z‖ = 1 := by simp [z]
  have h := balanceId bal
  have hc := rawBoxes (n := n) (α := α) (β := β) (γ := γ) (zero_lt_one.trans hp) (zero_lt_one.trans hq)
  have he : 1/p + 1/q = 1 := by simpa [hd] using bal
  have hpq : Real.HolderConjugate p q :=
    ⟨by simpa [one_div] using he, zero_lt_one.trans hp, zero_lt_one.trans hq⟩
  have hl : (n:ℝ)-α < (n:ℝ) := by linarith
  have hu := wholeFinite h hl hA hB hz
  have hv := wholeFinite ((add_comm _ _).trans h) hl hB hA hz
  have hfin := youngCostFinite hpq hu hv
  have hlo := costLower h hpq hc hz
  have hstrict := strictEndpoint h hpq hz hfin
  have htop : S ≤ youngCost (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) p q z := by
    refine iSup_le fun f => iSup_le fun g => iSup_le fun hf => iSup_le fun hg =>
      iSup_le fun hf₀ => iSup_le fun hg₀ => iSup_le fun hf₁ => iSup_le fun hg₁ => ?_
    exact (hstrict f g hf.aemeasurable hg.aemeasurable (.of_forall hf₀) (.of_forall hg₀) hf₁ hg₁).le
  refine ⟨(wholePos _ _ _ hz).trans_le (lowerEndpoint h hc hpq.symm.pos he hz),
    htop.trans_lt hfin, ?_, ?_⟩
  · intro w hw
    have hw₁ := wholeFinite h hl hA hB hw
    have hw₂ := wholeFinite ((add_comm _ _).trans h) hl hB hA hw
    have hw₃ := strictEndpoint h hpq hw (youngCostFinite hpq hw₁ hw₂)
    have hw₄ : S ≤ youngCost (n-α) ((n:ℝ)*(1-1/p)-β) ((n:ℝ)*(1-1/q)-γ) p q w := by
      refine iSup_le fun f => iSup_le fun g => iSup_le fun hf => iSup_le fun hg =>
        iSup_le fun hf₀ => iSup_le fun hg₀ => iSup_le fun hf₁ => iSup_le fun hg₁ => ?_
      exact (hw₃ f g hf.aemeasurable hg.aemeasurable (.of_forall hf₀) (.of_forall hg₀) hf₁ hg₁).le
    refine (exactEndpoint h hpq hc hw hw₂ hw₄).trans ?_
    unfold whole
    refine lintegral_congr fun y => ?_
    rw [density, ← ofReal_norm w, hw, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
  intro f g hf hg hf₀ hg₀ hf₁ hg₁
  exact (hstrict f g hf hg hf₀ hg₀ hf₁ hg₁).trans_le hlo

end Boundary

end HlsLean.Thm2Spec

/-! ## Public types and proof dependencies

Check each local declaration for unapproved dependencies. For every exported
theorem also check the exact set of dependencies and the declaring modules of
all constants in its type. A missing or unexpected public theorem fails the build.
-/

open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.Thm2Spec.bare_optimizer_potentials,
    `HlsLean.Thm2Spec.bare_optimizer_morse,
    `HlsLean.Thm2Spec.bare_radial_spectrum,
    `HlsLean.Thm2Spec.bare_weighted_nonradial_gap,
    `HlsLean.Thm2Spec.bare_unweighted_translation_span,
    `HlsLean.Thm2Spec.bare_optimizer_weighted_kernel,
    `HlsLean.Thm2Spec.bare_optimizer_unweighted_kernel,
    `HlsLean.Thm2Spec.bare_boundary_divergence_A_or_B_nonpos,
    `HlsLean.Thm2Spec.bare_boundary_divergence_delta_neg,
    `HlsLean.Thm2Spec.bare_boundary_unattained_delta_zero
  ]
  unless targets.toList.Nodup do throwError "Duplicate theorem in audit"
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := info then throwError "Forbidden local postulate {name}"
    let deps ← collectAxioms name
    for a in deps do
      unless allowed.contains a do throwError "Forbidden dependency {a} in {name}"
    if let .thmInfo _ := info then
      if (`HlsLean.Thm2Spec).isPrefixOf name && !name.isInternal && !targets.contains name then
        throwError "Unlisted public theorem {name}"
  for name in targets do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Expected a local theorem {name}"
    for c in decl.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Unknown or local type constant {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Forbidden type dependency {m} / {c} in {name}"
    let deps ← collectAxioms name
    unless allowed.all deps.contains && deps.all allowed.contains do
      throwError "Unexpected dependencies for {name} {deps}"
  logInfo m!"Theorem2FullSpectrum checked {targets.size} public types and {count} local declarations. Each public theorem depends on exactly {allowed}."
