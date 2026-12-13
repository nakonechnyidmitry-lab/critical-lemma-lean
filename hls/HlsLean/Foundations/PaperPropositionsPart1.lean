import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.Theorem2FullSpectrum
import HlsLean.Foundations.HighOrderGlobalUniqueness
import HlsLean.Foundations.Theorem6IFTCompletion
import HlsLean.Foundations.Theorem3iiStripCompletion
import Lean.Util.CollectAxioms

/-!
# Physical, radial and spectral statements from §§2–4

The public vocabulary is that of PureBareDefinitions. In particular the
cylinder equations, the averaging operators and the variational levels are
spelled out using integrals. All local notation expands in the statements.
The second Lebesgue exponent in this dictionary is called `q`.
-/

noncomputable section
open MeasureTheory Set Filter Topology HlsLean.PureBare
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff
open Real (exp exp_pos)
namespace HlsLean.PaperProps1
open PureBareCoreEquiv (toBare ofBare bare_superlinear_radial_morse
  bare_theorem_2_weighted_full_kernel_dim_one bare_theorem_2_unweighted_full_kernel_dim_n_plus_one)
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-! ## §2. Physical representatives and cylindrical profiles -/
set_option quotPrecheck false in local notation "ActsOn" => (fun (e : BareExponents _) (U V : RF _) (c : X _)
    (C : Forward e U V) =>
  (IsWeighted e → c = 0) ∧ RadAt c U ∧ RadAt c V ∧
  IsProbabilityMeasure (law e.P U) ∧ IsProbabilityMeasure (law e.Q V) ∧
  IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
  (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
    C k x = (∫ y, rowL e V k x y) / U x) ∧
  (∀ h : LU e U, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
    (C†) h y = (∫ x, rowR e U h y x) / V y) ∧
  (∀ k : LV e V, RadAt c k → RadAt c (C k)) ∧
  (∀ h : LU e U, RadAt c h → RadAt c ((C†) h)))

section Gain
open UnweightedCentering
open private cut_strong from HlsLean.Foundations.MovingPlanesReg
open private Frame Frame.S Frame.c Frame.mpU Frame.mpV Frame.L Frame.R Frame.C Frame.lc
  Frame.row chooseFrame from HlsLean.Foundations.Theorem2FullSpectrum
private lemma gain_from_strong (e : BareExponents n) {μ ν : Measure (X n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (J : X n → X n → ℝ)
    (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (rep : Compactness.RepresentsGen T J)
    (hmK : Measurable (Function.uncurry (fun x y => ‖J x y‖ₑ)))
    (hr : ∀ᵐ x ∂μ, ∫⁻ y, ‖J x y‖ₑ ∂ν ≤ 1) (hcol : ∀ᵐ y ∂ν, ∫⁻ x, ‖J x y‖ₑ ∂μ ≤ 1)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (strong : ∀ g : X n → ℝ≥0∞, AEMeasurable g ν →
      eLpNorm (fun x => ∫⁻ y, ‖J x y‖ₑ * g y ∂ν) (ENNReal.ofReal (e.P+1)) μ ≤
        M * eLpNorm g (ENNReal.ofReal e.q) ν) :
    ∃ (q : ℝ) (L : ℝ≥0∞), 2 < q ∧ L ≠ ⊤ ∧ ∀ f : Lp ℝ 2 ν,
      eLpNorm (T f) (ENNReal.ofReal q) μ ≤ L * eLpNorm f 2 ν := by
  let K := fun x y => ‖J x y‖ₑ
  let a := ENNReal.ofReal (e.P+1)
  have hc : Real.HolderConjugate e.p (e.P+1) := by
    rw [Real.holderConjugate_iff,e.p_conj_eq]
    refine ⟨e.hp,?_⟩
    have hn := e.p_pos.ne'
    have h₁ := (sub_pos.mpr e.hp).ne'
    field_simp
    ring
  have bil (f g : X n → ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
      (∫⁻ x, ∫⁻ y, K x y * f x * g y ∂ν ∂μ) ≤ M * eLpNorm f (ENNReal.ofReal e.p) μ *
        eLpNorm g (ENNReal.ofReal e.q) ν := by
      let F := fun x => ∫⁻ y, K x y * g y ∂ν
      have hF : AEMeasurable F μ :=
        (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hmK.aemeasurable hg).aemeasurable
      have hp := e.p_pos
      have hP := add_pos e.P_pos one_pos
      calc
        _ = ∫⁻ x, f x * F x ∂μ := by
          apply lintegral_congr
          intro x
          have hK : Measurable (K x) := hmK.comp (measurable_const.prodMk measurable_id)
          unfold F
          refine (lintegral_congr fun y => ?_).trans
            (lintegral_const_mul'' (f x) (hK.aemeasurable.mul hg))
          rw [mul_comm (K x y) (f x),mul_assoc]
        _ ≤ eLpNorm f (ENNReal.ofReal e.p) μ * eLpNorm F a μ := by
          unfold a
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
          simp only [enorm_eq_self,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hP.le]
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hc hf hF
        _ ≤ _ := (mul_le_mul_right (strong g hg) (eLpNorm f (ENNReal.ofReal e.p) μ)).trans_eq
          (by rw [← mul_assoc,mul_comm _ M])
  obtain ⟨q,L,hq,hL,hg⟩ := Compactness.gain_of_bilinear_enorm (μ := μ)
    (ν := ν) (K := K) hmK.aemeasurable hr hcol e.hp e.hq e.inv_p_add_inv_q_gt_one hM bil
  refine ⟨q,L,hq,hL,fun f => ?_⟩
  have hb := hg (fun y => ‖f y‖ₑ) (Lp.aestronglyMeasurable f).aemeasurable.enorm
  rw [eLpNorm_enorm] at hb
  refine le_trans (eLpNorm_mono_enorm_ae ?_) hb
  filter_upwards [rep f] with x hx
  rw [enorm_eq_self,hx.2]
  exact (enorm_integral_le_lintegral_enorm _).trans_eq (by simp only [enorm_mul,K])

/-- Rescale the whole-space strong estimate to probability measures. The
bilinear interpolation lemma handles both orientations of the powers. -/
private lemma gain_centered (e : BareExponents n) (S : CenteredSolution (toBare e).toGlobal) :
    ∃ (q : ℝ) (M : ℝ≥0∞), 2 < q ∧ M ≠ ⊤ ∧ ∀ f : Lp ℝ 2 S.probV,
      eLpNorm (S.fullOp f) (ENNReal.ofReal q) S.probU ≤ M * eLpNorm f 2 S.probV := by
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have : IsFiniteMeasure (MovingPlanes.energyMeasure S.U ((toBare e).toGlobal.P+1)) := S.finite_engU
  have : IsFiniteMeasure (MovingPlanes.energyMeasure S.V ((toBare e).toGlobal.Q+1)) := S.finite_engV
  obtain ⟨C,hC,h⟩ := cut_strong (toBare e).toGlobal S.regU S.regV
  let K := fun x y => ‖S.fullKernel x y‖ₑ
  let m := ENNReal.ofReal S.mass
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
  have ht : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have ev : S.engV = m • S.probV := by
    rw [CenteredSolution.probV,smul_smul,ENNReal.mul_inv_cancel hm ht,one_smul]
  let a := ENNReal.ofReal (e.P+1)
  let b := ENNReal.ofReal e.q
  let M := m⁻¹ ^ (1 / a).toReal * (C * m ^ (1 / b).toReal)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hm))
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ht))
  have hmK : Measurable (Function.uncurry K) := S.fullKernel_meas.enorm
  have strong (g : X n → ℝ≥0∞) (hg : AEMeasurable g S.probV) :
      eLpNorm (fun x => ∫⁻ y, K x y * g y ∂S.probV) a S.probU ≤ M * eLpNorm g b S.probV := by
    have ha : S.engV ≪ S.probV := by rw [ev]; exact Measure.smul_absolutelyContinuous
    let J := MovingPlanes.cutKernel S.l (toBare e).toGlobal.β (toBare e).toGlobal.γ S.U S.V univ univ
    have hc : eLpNorm (fun x => ∫⁻ y, ‖J x y‖ₑ * g y ∂S.engV) a S.engU ≤
        C * eLpNorm g b S.engV := h univ univ .univ .univ g (hg.mono_ac ha)
    have eq (x) : (∫⁻ y, ‖J x y‖ₑ * g y ∂S.engV) = ∫⁻ y, K x y * g y ∂S.probV := by
      rw [ev,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul' _ _ ht]
      apply lintegral_congr
      intro y
      simp only [K,J,MovingPlanes.cutKernel,CenteredSolution.fullKernel,univ_prod_univ,
        indicator_univ,Function.uncurry_apply_pair,enorm_mul,Real.enorm_of_nonneg S.mass_pos.le,
        m,mul_assoc]
    simp_rw [eq] at hc
    rw [ev,eLpNorm_smul_measure_of_ne_zero hm,smul_eq_mul] at hc
    rw [CenteredSolution.probU,eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr ht),
      smul_eq_mul]
    exact (mul_le_mul_right hc (m⁻¹ ^ (1 / a).toReal)).trans_eq (by simp only [M,mul_assoc])
  exact gain_from_strong e S.fullKernel S.fullOp S.fullOp_represents hmK
    S.fullKernel_row_enorm S.fullKernel_col_enorm hM strong

private lemma gain_original (e : BareExponents n) {U V : RF n} (hs : IsBarePotentialSystem e U V)
    (C : Forward e U V) (c : X n) (ac : ActsOn e U V c C) :
    ∃ (q : ℝ) (M : ℝ≥0∞), 2 < q ∧ M ≠ ⊤ ∧ ∀ f : LV e V,
      eLpNorm (C f) (ENNReal.ofReal q) (law e.P U) ≤ M * eLpNorm f 2 (law e.Q V) := by
  obtain ⟨A⟩ := chooseFrame (toBare e) (U := U) (V := V) hs
  obtain ⟨q,M,hq,hM,h⟩ := gain_centered e (Frame.S A)
  refine ⟨q,M,hq,hM,fun f => ?_⟩
  have ha : law e.P U ≪ volume := withDensity_absolutelyContinuous _ _
  have eq : C f = Frame.C A f := by
    apply Lp.ext
    apply ha.ae_le
    filter_upwards [ac.2.2.2.2.2.2.2.1 f,Frame.row A f] with x hx hx' using hx.2.trans hx'.symm
  have eqL (g : LU e U) (r : ℝ≥0∞) : eLpNorm (Frame.L A g) r (Frame.S A).probU = eLpNorm g r (law e.P U) :=
    (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving g (Frame.mpU A))).trans
      (eLpNorm_comp_measurePreserving (Lp.memLp g).1 (Frame.mpU A))
  have eqR : eLpNorm (Frame.R A f) 2 (Frame.S A).probV = eLpNorm f 2 (law e.Q V) :=
    (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f (Frame.mpV A))).trans
      (eLpNorm_comp_measurePreserving (Lp.memLp f).1 (Frame.mpV A))
  have u := eqL (Frame.C A f) (ENNReal.ofReal q)
  have v := congrArg (fun y : Lp ℝ 2 (Frame.S A).probU =>
    eLpNorm y (ENNReal.ofReal q) (Frame.S A).probU) (Frame.lc A f)
  rw [eq]
  exact (u.symm.trans v).trans_le ((h (Frame.R A f)).trans_eq (congrArg (M * ·) eqR))
end Gain

/-- Proposition 1 (sym). Representatives are chosen after a common translation.
The radial inequalities hold at every positive radius. The regularity here is
the off-center C¹ and integrable source derivative statement. -/
theorem pure_prop_1_sym (e : BareExponents n) (U V : RF n) (hs : IsBarePotentialSystem e U V) :
    let regular (a β p : ℝ) (u X₀ : RF n) :=
      (∀ x, x ≠ 0 → 0 < u x) ∧ Measurable u ∧
      (∀ x, x ≠ 0 → u x = ‖x‖ ^ (-β) * X₀ x) ∧
      IsStrictlyRadialDecreasing u ∧ IsStrictlyRadialDecreasing X₀ ∧
      ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 X₀ {0}ᶜ ∧
      ∀ d : X n, ‖d‖ = 1 →
        let f := fun t : ℝ => exp (a*t) * u (exp t • d)
        (∀ t, 0 < f t) ∧ (∃ w : C₀(ℝ, ℝ), ⇑w = f) ∧ ContDiff ℝ 1 f ∧
        (∀ r : ℝ, 0 < r → Integrable (fun t => f t ^ r)) ∧
        ContDiff ℝ 1 (fun t => f t ^ p) ∧ Integrable (deriv (fun t => f t ^ p))
    let potential (γ q : ℝ) (v : RF n) := fun x : X n =>
      ∫ y, ‖x-y‖ ^ (-e.lam) * (‖y‖ ^ (-γ) * v y ^ q)
    (∃ (c : X n) (u v : RF n), (IsWeighted e → c = 0) ∧
      (∀ᵐ x, U (x+c) = u x) ∧ (∀ᵐ x, V (x+c) = v x) ∧
      regular e.a e.β e.P u (potential e.γ e.Q v) ∧
      regular e.b e.γ e.Q v (potential e.β e.P u) ∧
      (IsUnweightedSymmetric e → Continuous u ∧ Continuous v ∧
        (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧ MemLp u ∞ volume ∧ MemLp v ∞ volume)) ∧
    (∃ (c : X n) (C : Forward e U V), ActsOn e U V c C ∧ ‖C‖ = 1 ∧
      ∃ (q : ℝ) (M : ℝ≥0∞), 2 < q ∧ M ≠ ⊤ ∧ ∀ f : LV e V,
        eLpNorm (C f) (ENNReal.ofReal q) (law e.P U) ≤ M * eLpNorm f 2 (law e.Q V)) := by
  intro regular potential
  have reg {a β γ p q : ℝ} {u v : RF n}
      (row : MovingPlanes.Row e.lam β γ q u v)
      (h : MovingPlanes.PhysicalFacts a β p u (MovingPlanes.X e.lam γ q v)) :
      regular a β p u (potential γ q v) := by
    obtain ⟨hu,ru,rx,du,dx,hf⟩ := h
    refine ⟨hu.pos,hu.meas,row,⟨fun _ _ h => ru.1 h,ru.2⟩,
      ⟨fun _ _ h => rx.1 h,rx.2⟩,du,dx,fun d hd => ?_⟩
    obtain ⟨hp,_,_,hw,_,_,hd',hi,hc,_,hj⟩ := (hf d hd).2.2.2
    exact ⟨hp,hw,hd',hi,hc,hj⟩
  have sol := (Bare.isBarePotentialSystem_iff_global_solves (toBare e) U V).mp hs
  constructor
  · by_cases hw : 0 < e.β + e.γ
    · obtain ⟨S,hU,hV⟩ := UnweightedCentering.CenteredSolution.ofWeighted _ hw sol
      refine ⟨0,S.U,S.V,fun _ => rfl,?_,?_,reg S.rowU S.physU,reg S.rowV S.physV,?_⟩
      · simpa only [add_zero] using! hU
      · simpa only [add_zero] using! hV
      · rintro ⟨hb,hg⟩
        linarith
    · have hb : e.β = 0 := by linarith [e.hβ,e.hγ]
      have hg : e.γ = 0 := by linarith [e.hβ,e.hγ]
      obtain ⟨c,S,hU,hV,h⟩ := UnweightedCentering.CenteredSolution.ofUnweighted _ hb hg sol
      exact ⟨c,S.U,S.V,fun h => (hw h).elim,hU,hV,reg S.rowU S.physU,
        reg S.rowV S.physV,fun _ => h⟩
  · obtain ⟨c,C,_,_,_,_,ac,hC,_⟩ := Thm2Spec.bare_radial_spectrum (toBare e) U V hs
    exact ⟨c,C,ac,hC,gain_original e hs C c ac⟩

section Comparison
open SecantSpectrum OddReflection
open MovingPlanes (angularMass)
open Real (rpow_le_rpow_of_nonpos)
/-- For the subharmonic orders the smaller-radius monotonicity and the
zero-radius limit give the exact constant, including the two-ray case. -/
private lemma angular_floor [NeZero n] {l r : ℝ} (hl : 0 < l) (hn : l < n)
    (ho : (n:ℝ)-l ≤ 2) (hr : r ∈ Ioo (0:ℝ) 1) :
    MovingPlanes.surface n ≤ angularMass l (standardPole n) r := by
  let E := (toBare (liebDiagonalExponents n NeZero.one_le ((n:ℝ)-l) (sub_pos.mpr hn)
    (sub_lt_self _ hl))).toGlobal
  obtain ⟨hp,hq⟩ := Unconditional.pathExponents_zero_ge_one E
  let d := (standardData (Unconditional.pathExponents E 0) hp hq ho).radialBase
  let a := standardPole n
  have ha : ‖a‖ = 1 := standardPole_unit NeZero.one_le
  have eq (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      angularMass l a s = d.mass * d.mean.value s 1 := by
    have ht : (haarKernel a ((n:ℝ)-((n:ℝ)-l))).K 1 s = _ := d.right s 1 hs.1 hs.2
    rw [sub_sub_cancel] at ht
    simpa only [haarKernel,one_smul,riesz,angularMass] using! ht
  have he : (surface n).real univ = MovingPlanes.surface n := by
    simp [surface,Measure.toSphere_real_apply_univ,MovingPlanes.surface,Global.Space]
  have lim : Tendsto (fun s : ℝ => (1+s)^(-l)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun s : ℝ => (1+s)^(-l)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa only [add_zero,Real.one_rpow] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := lim.const_mul (MovingPlanes.surface n)
  rw [mul_one] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr.1)] with s hs hsr
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs,lt_trans hsr hr.2⟩
  have pos : 0 < angularMass l a s := (mul_pos d.pos (d.mean.pos hs')).trans_eq (eq s hs').symm
  have mono : angularMass l a s ≤ angularMass l a r := by
    rw [eq _ hs',eq _ hr]
    exact mul_le_mul_of_nonneg_left (d.mean.mono _ hs' hr hsr.le) d.pos.le
  refine le_trans ?_ mono
  rw [← he,← smul_eq_mul,← integral_const]
  refine integral_mono (integrable_const _) (Integrable.of_integral_ne_zero pos.ne') ?_
  intro θ
  have hx : ‖s • (θ : X n)‖ = s := by simp [norm_smul,abs_of_pos hs'.1]
  refine rpow_le_rpow_of_nonpos ?_ ?_ (neg_nonpos.mpr hl.le)
  · have hy := norm_sub_norm_le a (s • (θ : X n))
    rw [ha,hx] at hy
    exact (sub_pos.mpr hs'.2).trans_le hy
  · simpa only [ha,hx] using norm_sub_le a (s • (θ : X n))

private lemma sharp_comparison [NeZero n] {l : ℝ} (hl : 0 < l) (hn : l < n)
    (F : ℝ → ℝ) (hf : ∀ r, 0 < r → 0 ≤ F r) (d : X n) (he : ‖d‖ = 1)
    (t : ℝ) (hi : Integrable (fun s => MovingPlanes.weight l t s *
      MovingPlanes.R (MovingPlanes.surface n) n F s))
    (hw : MovingPlanes.D l (MovingPlanes.R (MovingPlanes.surface n) n F) t ≤
      (2:ℝ)^l * MovingPlanes.B l F d t) (ho : (n:ℝ)-l ≤ 2) :
    MovingPlanes.D l (MovingPlanes.R (MovingPlanes.surface n) n F) t ≤
      MovingPlanes.B l F d t := by
  by_cases hz : MovingPlanes.B l F d t = 0
  · simpa only [hz,mul_zero] using hw
  let a := standardPole n
  have ha : ‖a‖ = 1 := standardPole_unit NeZero.one_le
  have eq : MovingPlanes.B l F d t = MovingPlanes.B l F a t := by
    refine invariant_radial (fun x => MovingPlanes.B l F x t) ?_ (he.trans ha.symm)
    intro e _ x
    unfold MovingPlanes.B
    congr 1
    have hm : MeasurePreserving (σ e) (volume : Measure (X n)) volume := (σ e).measurePreserving
    rw [← hm.integral_comp (σ e).toHomeomorph.measurableEmbedding
      (fun y => riesz l (exp t • σ e x) y * F ‖y‖)]
    simp only [riesz,← map_smul,← map_sub,LinearIsometryEquiv.norm_map]
  rw [eq] at hz ⊢
  have hnz := right_ne_zero_of_mul (show exp (l*t) *
    (∫ y, riesz l (exp t • a) y * F ‖y‖) ≠ 0 from hz)
  let f := fun s : ℝ => exp (n*s) * F (exp s)
  have h := MovingPlanes.B_eq_lag (a := 0) (f := f) ha (fun s => by
    dsimp only [f]; rw [zero_sub,neg_mul,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul])
    t (Integrable.of_integral_ne_zero hnz)
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero] at h
  rw [h] at hz ⊢
  refine integral_mono_ae hi (Integrable.of_integral_ne_zero hz) ?_
  filter_upwards [volume.ae_ne t] with s hs
  have hr : exp (-|t-s|) ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (abs_pos.mpr (sub_ne_zero.mpr hs.symm)))⟩
  have hp := angular_floor (n := n) hl hn ho hr
  simp only [MovingPlanes.weight,MovingPlanes.R,MovingPlanes.sphericalLag,f,neg_sub,
    neg_zero,zero_mul,zero_sub,neg_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (exp_pos _).le (hf _ (exp_pos _)))) (exp_pos _).le
end Comparison

/-- Lemma 1 (rad-comp). The dimension and the order enter the comparison
constants explicitly. The last two bounds hold for any exponential tilt. -/
theorem pure_lem_1_rad_comp [NeZero n] (l : ℝ) (hl : 0 < l) (hn : l < n)
    (F : ℝ → ℝ) (hf : ∀ r, 0 < r → 0 ≤ F r) (hd : AntitoneOn F (Ioi 0))
    (hm : Measurable F) (d : X n) (he : ‖d‖ = 1)
    (hi : ∀ t : ℝ, Integrable (fun y => ‖exp t • d - y‖ ^ (-l) * F ‖y‖)) :
    let surf := (n : ℝ) * volume.real (Metric.ball (0 : X n) 1)
    let R := fun s => surf * exp (n*s) * F (exp s)
    let M := fun t => ∫ s in Iic t, R s
    let D := fun t => ∫ s, exp (-l * max (s-t) 0) * R s
    let B := fun t => exp (l*t) * ∫ y, ‖exp t • d - y‖ ^ (-l) * F ‖y‖
    let K := (2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l
    ∀ t, R t ≤ n * M t ∧ HasDerivAt D (l * (D t - M t)) t ∧
      M t ≤ D t ∧ D t ≤ (2:ℝ)^l * B t ∧ B t ≤ K * D t ∧
      ((n:ℝ)-l ≤ 2 → D t ≤ B t) ∧
      (∀ b, t ≤ b → D t ≤ D b ∧ D b ≤ exp (l*(b-t)) * D t) ∧
      ∀ A s : ℝ, let v := fun x => exp (-A*x) * B x
        exp (-A*t) * R t ≤ n * (2:ℝ)^l * v t ∧
        v t ≤ (K * 2^l) * exp ((l-A)*max (t-s) 0 + A*max (s-t) 0) * v s := by
  intro surf R M D B K t
  have cmp := fun x => MovingPlanes.potential_comparison hl hn hf hd hm he x (hi x)
  have hsurf : 0 ≤ surf := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have pos (s) : 0 ≤ R s :=
    mul_nonneg (mul_nonneg hsurf (exp_pos _).le) (hf _ (exp_pos _))
  have intg := fun x => (cmp x).1
  exact ⟨MovingPlanes.R_le_nM hsurf (hl.trans hn) hd t (MovingPlanes.integrable_past (intg t)),
    MovingPlanes.hasDerivAt_D hl.le pos intg t, MovingPlanes.M_le_D pos (intg t),
    (cmp t).2.1,(cmp t).2.2,sharp_comparison hl hn F hf d he t (intg t) (cmp t).2.1,
    fun _ hb => MovingPlanes.D_shift hl.le pos intg hb,
    fun A s => MovingPlanes.cylinder_comparison (A := A) hl hn hf hd hm he hi _ (fun _ => rfl) t s⟩

set_option quotPrecheck false in local notation "LagAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : ℝ) =>
  exp (-(e.b-e.γ) * max z 0 - (e.a-e.β) * max (-z) 0) *
    ∫ y : Metric.sphere (0 : X m) 1, ‖d - exp (-|z|) • (y : X m)‖ ^ (-e.lam)
      ∂(volume : Measure (X m)).toSphere)
set_option quotPrecheck false in local notation "SolvesAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  (∀ t, 0 < z.1 t) ∧ (∀ t, 0 < z.2 t) ∧
  (∀ t, z.1 t = ∫ w, LagAt m d e w * z.2 (t-w) ^ e.Q) ∧
  (∀ t, z.2 t = ∫ w, LagAt m d e w * z.1 (t+w) ^ e.P))
private lemma raw_solution (d : X n) (e : BareExponents n) (z : Cyl)
    (h : SolvesAt n d e z) :
    let p : TailsAndChart.Cylinder := ⟨e.a-e.β,e.b-e.γ,e.P,e.Q,LagAt n d e⟩
    TailsAndChart.fields z = TailsAndChart.T p 0 (TailsAndChart.fields z) ∧
    TailsAndChart.Profile z.1 ∧ TailsAndChart.Profile z.2 ∧
    Tendsto z.1 atBot (𝓝 0) ∧ Tendsto z.2 atBot (𝓝 0) := by
  intro p
  have ends (f : C₀(ℝ,ℝ)) : Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
    rw [← tendsto_sup,← cocompact_eq_atBot_atTop]
    exact f.zero_at_infty'
  refine ⟨Prod.ext ?_ (funext h.2.2.2),
    TailsAndChart.profile_of_limits h.1 z.1.continuous (ends _).1 (ends _).2,
    TailsAndChart.profile_of_limits h.2.1 z.2.continuous (ends _).1 (ends _).2,
    (ends _).1,(ends _).1⟩
  funext t
  simpa only [TailsAndChart.T,zero_mul,Real.exp_zero,one_mul] using! h.2.2.1 t
open private uniform_direction tail_pos shape_sphericalLag from HlsLean.Foundations.TailsAndChart
open TailsAndChart in
/-- The moving-row estimates do not require the median equation. -/
private lemma unpinned_tails {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    [CompactSpace I] {p : I → Cylinder} {z : I → Fields}
    (k : ∀ i, PathKernels p i) (hz : Continuous z)
    (h : ∀ i, fields (z i) = T (p i) 0 (fields (z i)) ∧
      Profile (z i).1 ∧ Profile (z i).2 ∧
      Tendsto (z i).1 atBot (𝓝 0) ∧ Tendsto (z i).2 atBot (𝓝 0)) :
    ∃ a > 0, ∃ B > 0, ∀ i, TailBounds a B (p i) (fields (z i)) := by
  let R := fun S : Set I => ∃ a > 0, ∃ B > 0, ∀ i ∈ S, TailBounds a B (p i) (fields (z i))
  suffices hr : R univ by simpa [R] using hr
  apply isCompact_univ.induction_on (p := R)
  · exact ⟨1,one_pos,1,one_pos,fun _ hi => hi.elim⟩
  · rintro S T hst ⟨a,ha,B,hB,hb⟩
    exact ⟨a,ha,B,hB,fun i hi => hb i (hst hi)⟩
  · rintro S T ⟨a,ha,B,hB,hs⟩ ⟨b,hb,C,hC,ht⟩
    refine ⟨min a b,lt_min ha hb,max B C,hB.trans_le (le_max_left _ _),fun i hi => ?_⟩
    rcases hi with hi|hi
    · exact (hs i hi).relax (min_le_left _ _) (le_max_left _ _)
    · exact (ht i hi).relax (min_le_right _ _) (le_max_right _ _)
  · intro s _
    obtain ⟨hu,hv⟩ := fields_space.approx (hz.continuousAt (x := s))
    obtain ⟨surf,kg,kh⟩ := (k s).common
    have row : MovingRow s (fun i => (p i).B) (fun i => (p i).A)
        (fun i => (p i).Q) (fun i => (p i).P) (fun i => (p i).G)
        (fun i => rev (p i).G) (fun i => (z i).1) (fun i => (z i).2) surf := by
      refine ⟨kg,kh,fun i => (h i).2.1,fun i => (h i).2.2.1,hu,hv,(k s).Q,(k s).P,
        fun i => ⟨((k s).rates i).2.1,((k s).rates i).1,?_⟩,?_,?_⟩
      · rw [mul_comm]
        exact ((k s).rates i).2.2
      · intro i
        simpa only [T,zero_mul,Real.exp_zero,one_mul,power] using! congrArg Prod.fst (h i).1
      · intro i
        exact (show ⇑(z i).2 = convRev (p i).G (power (p i).P (z i).1) from
          congrArg Prod.snd (h i).1).trans (convRev_eq _ _)
    obtain ⟨a,ha,B,hB,hb⟩ := uniform_direction row
    obtain ⟨a',ha',B',hB',hb'⟩ := uniform_direction
      (row.reverse rfl (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2))
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (hb.and hb'),min a a',lt_min ha ha',
      max B B',hB.trans_le (le_max_left _ _),?_⟩
    rintro i ⟨f,g⟩ t
    by_cases ht : 0 ≤ t
    · simp only [sharp,ite_eq_left ht]
      exact ⟨(f t ht).1.relax (tail_pos _ _ _ ht).le (min_le_left _ _) (le_max_left _ _),
        (f t ht).2.relax (tail_pos _ _ _ ht).le (min_le_left _ _) (le_max_left _ _)⟩
    · have hn := neg_nonneg.mpr (le_of_not_ge ht)
      have b := g (-t) hn
      simp only [Function.comp_apply,rev,neg_neg] at b
      simp only [sharp,ite_eq_right ht]
      exact ⟨b.1.relax (tail_pos _ _ _ hn).le (min_le_right _ _) (le_max_right _ _),
        b.2.relax (tail_pos _ _ _ hn).le (min_le_right _ _) (le_max_right _ _)⟩

/-- Proposition 2 (tails). One pair of constants works on a compact continuous
family of positive C₀ profiles, without a phase constraint. The integral in
the comparison factor retains the full transition through resonance. -/
theorem pure_prop_2_tails {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    [CompactSpace I] (d : X n) (hd : ‖d‖ = 1) (e : I → BareExponents n) (z : I → Cyl)
    (ha : Continuous (fun i => (e i).a - (e i).β))
    (hb : Continuous (fun i => (e i).b - (e i).γ))
    (hp : Continuous (fun i => (e i).P)) (hq : Continuous (fun i => (e i).Q))
    (hl : Continuous (fun i => (e i).lam)) (hz : Continuous z)
    (hs : ∀ i, SolvesAt n d (e i) (z i)) :
    let tail := fun c b x : ℝ => exp (-c*x) * (1 + ∫ y in (0:ℝ)..x, exp ((c-b)*y))
    let both := fun a B r u : ℝ => a*r ≤ u ∧ u ≤ B*r
    let tilt := fun (c : ℝ) (f : ℝ → ℝ) (x : ℝ) => exp (c*x) * f x
    let exactEnd (c b q p : ℝ) (u v H : ℝ → ℝ) :=
      let L := area n * ∫ y, exp (c*y) * v y ^ q
      0 < L ∧ Tendsto (tilt c u) atTop (𝓝 L) ∧
      (b < p*c → Tendsto (tilt b v) atTop (𝓝 (area n * ∫ y, exp (b*y) * u y ^ p))) ∧
      (b = p*c → Tendsto (fun x => tilt b v x / x) atTop (𝓝 (area n * L^p))) ∧
      (p*c < b → Tendsto (tilt (p*c) v) atTop (𝓝 ((∫ y, tilt (p*c) H y) * L^p)))
    let oriented (c b q p : ℝ) (G H u v : ℝ → ℝ) :=
      (c < q*b → exactEnd c b q p u v H) ∧ (q*b ≤ c → exactEnd b c p q v u G)
    let rev := fun (f : ℝ → ℝ) (t : ℝ) => f (-t)
    (∀ i, let A := (e i).a - (e i).β
          let B := (e i).b - (e i).γ
          let G := LagAt n d (e i)
          oriented A B (e i).Q (e i).P (rev G) G (rev (z i).1) (rev (z i).2) ∧
          oriented B A (e i).Q (e i).P G (rev G) (z i).1 (z i).2) ∧
    (∃ a > 0, ∃ C > 0, ∀ i t, let A := (e i).a - (e i).β
                              let B := (e i).b - (e i).γ
                              both a C (if 0 ≤ t then tail B ((e i).Q*A) t
                                else tail A ((e i).Q*B) (-t)) ((z i).1 t) ∧
                              both a C (if 0 ≤ t then tail A ((e i).P*B) t
                                else tail B ((e i).P*A) (-t)) ((z i).2 t)) ∧
    ∀ c b x K : ℝ, 1 ≤ K → c-b ≤ K → 0 ≤ x →
      exp (-(min c b)*x) ≤ K * tail c b x ∧ tail c b x ≤ (1+x) * exp (-(min c b)*x) := by
  intro tail both tilt exactEnd oriented rev
  let p : I → TailsAndChart.Cylinder := fun i =>
    ⟨(e i).a-(e i).β,(e i).b-(e i).γ,(e i).P,(e i).Q,LagAt n d (e i)⟩
  have h := fun i => raw_solution d (e i) (z i) (hs i)
  have k := fun s => TailsAndChart.subcritical_path (p := p) (l := fun i => (e i).lam) s
    (fun i => (e i).A_pos) (fun i => (e i).B_pos)
    (fun i => ⟨(e i).P_pos,(e i).Q_pos,(e i).PQ_gt_one⟩) ha.continuousAt hb.continuousAt
    hp.continuousAt hq.continuousAt (fun i => (e i).lam_pos)
    (fun i => sub_lt_self _ (e i).hα_pos) hl hd (fun _ _ _ => rfl)
  refine ⟨?_,unpinned_tails k hz h,fun _ _ _ _ => TailsAndChart.tail_sandwich⟩
  have out {c b q m : ℝ} {u v H : ℝ → ℝ}
      (a : TailsAndChart.EndResult c b q m (area n) u v H) : exactEnd c b q m u v H :=
    ⟨a.positive,a.fast,a.faster,a.resonant,a.slower⟩
  intro i
  have : Nontrivial (X n) := ⟨d,0,norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)⟩
  let σ := (volume : Measure (X n)).toSphere
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have hi : Integrable (p i).G := TailsAndChart.spherical_subcritical hd (e i).lam_pos
    (sub_lt_self _ (e i).hα_pos) (e i).A_pos (e i).B_pos
  have ker := TailsAndChart.spherical_kernel (σ := σ) (y := fun v => (v : X n))
    (e i).A_pos (e i).B_pos (e i).lam_pos hd (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop)) measureReal_univ_pos hi
    (fun t _ => shape_sphericalLag d (e i).lam (p i).A (p i).B t)
  obtain ⟨f,g⟩ := TailsAndChart.both_ends (p := p i) (Z := TailsAndChart.fields (z i))
    ker.1 ker.2 (h i).2.1 (h i).2.2.1 (h i).2.2.2.1 (h i).2.2.2.2
    (e i).P_pos (e i).Q_pos (e i).PQ_gt_one (h i).1
  exact ⟨⟨fun a => out (f.1 a),fun a => out (f.2 a)⟩,
    ⟨fun a => out (g.1 a),fun a => out (g.2 a)⟩⟩

set_option quotPrecheck false in local notation "CylMorse" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  ∀ f : ℝ → ℝ, Measurable f → Integrable (fun t => z.1 t ^ (e.P+1) * f t ^ 2) →
    (∫ t, z.1 t ^ (e.P+1) * f t) = 0 →
    e.P * e.Q * (∫ y, z.2 y ^ (e.Q+1) *
      ((∫ w, LagAt m d e (-w) * (z.1 (y-w) ^ e.P * f (y-w))) / z.2 y) ^ 2) ≤
    ∫ t, z.1 t ^ (e.P+1) * f t ^ 2)

section Slopes
open TailsAndChart HighOrderGlobal
/-- The value of the spherical integral at a singular lag is immaterial.
Choose a positive version before applying the pointwise asymptotic theorem. -/
private lemma slope_limit {c d p q S : ℝ} {u v G H : ℝ → ℝ}
    (s : HighOrderGlobal.System c d q p S G H u v) (hg : ∀ᵐ t, 0 < G t) :
    Tendsto (fun t => deriv u t / u t) atTop (𝓝 (-min c (q*d))) := by
  let J := fun t => if 0 < G t then G t else 1
  have eq : G =ᵐ[volume] J := hg.mono fun _ ht => (ite_eq_left ht).symm
  have kj : Kernel c S J := by
    obtain ⟨b,hb,hl⟩ := s.k.lower
    refine ⟨s.k.rate,s.k.area,?_,⟨b,hb,?_⟩,fun r hr hrc => ?_,?_⟩
    · filter_upwards [eq,s.k.nonneg] with t ht hn using hn.trans_eq ht
    · filter_upwards [hl,eq] with t h₁ h₂
      simpa only [TailsAndChart.tilt,h₂] using h₁
    · exact (s.k.moments r hr hrc).congr (eq.mono fun t ht => by simp only [lag,ht])
    · exact s.k.error.congr (eq.mono fun t ht => by simp only [remainder,TailsAndChart.tilt,ht])
  have sj : HighOrderGlobal.System c d q p S J H u v := by
    refine ⟨s.fst,s.snd,kj,s.j,s.hq,s.hp,s.prod,s.row.trans ?_,s.col⟩
    exact funext fun t => integral_congr_ae (eq.mono fun x hx => by simp only [hx])
  obtain ⟨hA,hu,hd⟩ := sj.asymptotic (fun t => by unfold J; split <;> positivity)
  have h := hd.div hu hA.ne'
  rw [mul_div_cancel_right₀ _ hA.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_div_mul_left _ _ (factor_pos _ _ ht).ne'

private lemma source_sq {u : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (w : Wave u) (r : Regular p u) :
    MemLp (deriv (power p u)) 2 volume := by
  obtain ⟨L,hL,h⟩ := w.power_bound hp
  obtain ⟨B,hB⟩ := r.source_bdd hp
  have b (t) : ‖deriv (power p u) t‖ ≤ L * B :=
    (h t).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB t)) hL)
  apply (memLp_two_iff_integrable_sq r.deriv.aestronglyMeasurable).mpr
  simpa only [sq,Pi.mul_apply] using!
    r.deriv.mul_bdd r.deriv.aestronglyMeasurable (ae_of_all _ b)

private lemma other_end {u : ℝ → ℝ} {r : ℝ} (w : Wave u)
    (h : Tendsto (fun t => deriv (rev u) t / rev u t) atTop (𝓝 (-r))) :
    Tendsto (fun t => deriv u t / u t) atBot (𝓝 r) := by
  have a := (h.comp tendsto_neg_atBot_atTop).neg
  simp only [Function.comp_def,deriv_rev w] at a
  simpa only [rev,neg_neg,neg_div] using a
end Slopes

/-- Proposition 3 (reg-op). Regularity and exact logarithmic derivative limits
on the cylinder. In physical variables C maps between two different Hilbert
spaces. Its positive self-adjoint square on the left is C C*. The last
clause is the compactness and norm convergence criterion for radial kernels. -/
theorem pure_prop_3_reg_op (e : BareExponents n) :
    (∃ d : X n, ‖d‖ = 1 ∧ ∀ z : Cyl, SolvesAt n d e z →
      let A := e.a - e.β
      let B := e.b - e.γ
      let reg (p q a b : ℝ) (u : ℝ → ℝ) :=
        ContDiff ℝ 1 u ∧ Integrable (fun t => u t ^ p) ∧
        Integrable (deriv (fun t => u t ^ p)) ∧ MemLp (deriv (fun t => u t ^ p)) 2 volume ∧
        (∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv u t| ≤ L * u t) ∧
        Tendsto (fun t => deriv u t / u t) atBot (𝓝 (min a (q*b))) ∧
        Tendsto (fun t => deriv u t / u t) atTop (𝓝 (-min b (q*a)))
      reg e.P e.Q A B z.1 ∧ reg e.Q e.P B A z.2 ∧
      Integrable (fun t => z.1 t ^ (e.P+1)) ∧ Integrable (fun t => z.2 t ^ (e.Q+1)) ∧
      0 < (∫ t, z.1 t ^ (e.P+1)) ∧ (∫ t, z.1 t ^ (e.P+1)) = ∫ t, z.2 t ^ (e.Q+1)) ∧
    (∀ U V, IsBarePotentialSystem e U V →
      ∃ (c : X n) (C : Forward e U V), ActsOn e U V c C ∧ ‖C‖ = 1 ∧
        (∀ k : LV e V, (∀ᵐ y, 0 ≤ k y) → ∀ᵐ x, 0 ≤ C k x) ∧
        (∀ k : LV e V, k ≠ 0 → (∀ᵐ y, 0 ≤ k y) → ∀ᵐ x, 0 < C k x) ∧
        let T := C ∘L (C†)
        IsCompactOperator T ∧ (T†) = T ∧ (∀ h : LU e U, ⟪T h,h⟫_ℝ = ‖(C†) h‖ ^ 2)) ∧
    (let represents (T : LogOp) (L : ℝ → ℝ → ℝ) :=
       ∀ f : LogL2, ∀ᵐ t, Integrable (fun s => L t s * f s) ∧ T f t = ∫ s, L t s * f s
     let box (h H M : ℝ) := {p : ℝ × ℝ | |p.1| ≤ M ∧ h ≤ |p.1-p.2| ∧ |p.1-p.2| ≤ H}
     ∀ (T : ℕ → LogOp) (T₀ : LogOp) (L : ℕ → ℝ → ℝ → ℝ) (L₀ : ℝ → ℝ → ℝ)
       (u : ℕ → ℝ → ℝ) (u₀ Φ : ℝ → ℝ) (B : ℝ),
       (∀ i, represents (T i) (L i)) → represents T₀ L₀ →
       (∀ i, Measurable (Function.uncurry (L i))) → Measurable (Function.uncurry L₀) →
       (∀ w, 0 ≤ Φ w) → Integrable Φ → 0 < B →
       (∀ t s, |L₀ t s| ≤ u₀ t * Φ (t-s)) → (∀ t, u₀ t ≤ B) →
       (∀ i t s, |L i t s| ≤ u i t * Φ (t-s)) → (∀ i t, u i t ≤ B) →
       (∀ δ > 0, ∃ M > 0, ∀ t, M < |t| → u₀ t ≤ δ ∧ ∀ i, u i t ≤ δ) →
       (∀ h H M : ℝ, 0 < h → h < H → 0 < M →
         ∃ b ≥ 0, ∀ p ∈ box h H M, |L₀ p.1 p.2| ≤ b ∧ ∀ i, |L i p.1 p.2| ≤ b) →
       (∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
         ∀ᶠ i in atTop, ∀ p ∈ box h H M, |L i p.1 p.2 - L₀ p.1 p.2| ≤ η) →
       (∀ i, IsCompactOperator (T i)) ∧ IsCompactOperator T₀ ∧ Tendsto T atTop (𝓝 T₀)) := by
  refine ⟨⟨_,SecantSpectrum.standardPole_unit e.hn,?_⟩,?_,?_⟩
  · intro z h A B reg
    let E := (toBare e).toGlobal
    let p := Unconditional.cylOfExponents E
    have hx := raw_solution _ e z h
    obtain ⟨u,v,du,dv,en⟩ := SublinearChart.Physical.regular_and_energy E (x := z) hx
    obtain ⟨k,j⟩ := Unconditional.cylOfExponents_kernels E
    have hd := SublinearChart.dilation_mem (p := p) (Z := TailsAndChart.fields z)
      e.P_pos e.Q_pos k.integrable j.integrable u v du dv hx.1
    have s : HighOrderGlobal.CylSystem E z.1 z.2 := by
      refine ⟨⟨hx.2.1,hx.2.2.2.1,HighOrderGlobal.smooth_of_slope u hd.fst.1,du⟩,
        ⟨hx.2.2.1,hx.2.2.2.2,HighOrderGlobal.smooth_of_slope v hd.snd.1,dv⟩,
        k,j,e.Q_pos,e.P_pos,by rw [mul_comm]; exact e.PQ_gt_one,funext h.2.2.1,?_⟩
      rw [← TailsAndChart.convRev_eq]
      exact funext h.2.2.2
    have hg := k.pos_ae j
    have hj := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hg
    exact ⟨⟨s.fst.smooth,u.source,u.deriv,source_sq e.P_pos s.fst u,du,
      other_end s.fst (slope_limit s.reverse hj),slope_limit s hg⟩,
      ⟨s.snd.smooth,v.source,v.deriv,source_sq e.Q_pos s.snd v,dv,
      other_end s.snd (slope_limit s.reverse.swap hg),slope_limit s.swap hj⟩,en⟩
  · intro U V hs
    obtain ⟨c,C,ac,hC,_⟩ := (pure_prop_1_sym e U V hs).2
    have hc := ac.2.2.2.2.2.1
    have act := ac.2.2.2.2.2.2.2.1
    have : NeZero n := ⟨Nat.ne_of_gt e.hn⟩
    have nn (k : LV e V) (hk : ∀ᵐ y, 0 ≤ k y) (x : X n) :
        ∀ᵐ y, 0 ≤ rowL e V k x y := by
      filter_upwards [hs.1,hk] with y hy hy'
      unfold rowL swKernel
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hy.2.le _) hy')
    refine ⟨c,C,ac,hC,?_,?_,hc.comp_clm (C†),?_,?_⟩
    · intro k hk
      filter_upwards [hs.1,act k] with x hx hck
      rw [hck.2]
      exact div_nonneg (integral_nonneg_of_ae (nn k hk x)) hx.1.le
    · intro k hk h
      filter_upwards [hs.1,act k,volume.ae_ne 0] with x hx hck h₀
      rw [hck.2]
      refine div_pos ((integral_nonneg_of_ae (nn k h x)).lt_of_ne fun he => hk ?_) hx.1
      have hz := (integral_eq_zero_iff_of_nonneg_ae (nn k h x) hck.1).mp he.symm
      have ha : law e.Q V ≪ volume := withDensity_absolutelyContinuous _ _
      apply Lp.ext
      filter_upwards [ha.ae_le hz,ha.ae_le hs.1,ha.ae_le (volume.ae_ne x),
        ha.ae_le (volume.ae_ne 0),Lp.coeFn_zero ℝ 2 (law e.Q V)] with y hy hp hyx hy₀ hzero
      have pos : 0 < swKernel n e.α e.β e.γ x y := by
        unfold swKernel
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr h₀) _)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) _))
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy₀) _)
      have hw := (mul_eq_zero.mp hy).resolve_left pos.ne'
      exact ((mul_eq_zero.mp hw).resolve_left (Real.rpow_pos_of_pos hp.2 _).ne').trans hzero.symm
    · simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
    · intro h
      rw [ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
  · intro rep box T T₀ L L₀ u u₀ Φ B hr hr₀ hm hm₀ hn hi hB hd₀ hb₀ hd hb hv hs hu
    refine ⟨fun i => Compactness.isCompactOperator_of_majorant_cuts (hr i) (hm i) hn hi hB
      (hd i) (hb i) ?_ ?_,Compactness.isCompactOperator_of_majorant_cuts hr₀ hm₀ hn hi hB
      hd₀ hb₀ ?_ ?_,Compactness.opNorm_tendsto_of_majorant_cuts (U := u) hr hr₀ hm hm₀ hn hi
      hB hd₀ hb₀ (.of_forall fun i => ⟨hd i,hb i⟩) ?_ hu⟩
    · intro δ hδ
      obtain ⟨M,hM,h⟩ := hv δ hδ
      exact ⟨M,hM,fun t ht => (h t ht).2 i⟩
    · intro h H M a b c
      obtain ⟨r,hr',f⟩ := hs h H M a b c
      exact ⟨r,hr',fun p hp => (f p hp).2 i⟩
    · intro δ hδ
      obtain ⟨M,hM,h⟩ := hv δ hδ
      exact ⟨M,hM,fun t ht => (h t ht).1⟩
    · intro h H M a b c
      obtain ⟨r,hr',f⟩ := hs h H M a b c
      exact ⟨r,hr',fun p hp => (f p hp).1⟩
    · intro δ hδ
      obtain ⟨M,hM,h⟩ := hv δ hδ
      exact ⟨M,hM,fun t ht => (h t ht).1,.of_forall fun i t ht => (h t ht).2 i⟩

/-! ## §3. Differences of initial averages and the angular sector -/
set_option quotPrecheck false in local notation "InitialAvg" => (fun (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) =>
  (μ.real (Iio r))⁻¹ * ∫ x in Iio r, f x ∂μ)
set_option quotPrecheck false in local notation "DifferenceAt" => (fun (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) =>
  f r - InitialAvg μ f r)

section Initial
open Hardy
private lemma centered_projection {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (f : Lp ℝ 2 μ) :
    ((Riesz.Dop μ)†) (Riesz.Dop μ f) =ᵐ[μ] fun x => f x - ∫ t, f t ∂μ := by
  let c := ∫ t, f t ∂μ
  let a := Riesz.unitFn μ
  have ha : (a : ℝ → ℝ) =ᵐ[μ] fun _ => 1 := Riesz.unit_ae
  have h : Riesz.Dop μ a = 0 := Lp.ext ((Riesz.Dop_apply a).trans
    ((Riesz.D_congr ha).trans (D_one.trans (Lp.coeFn_zero ℝ 2 μ).symm)))
  have hi : ⟪a,a⟫_ℝ = 1 := (Riesz.unit_inner a).trans ((integral_congr_ae ha).trans (by simp))
  have hc : Riesz.Centered (f - c • a) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner,inner_sub_left,real_inner_smul_left,Riesz.unit_inner,hi,mul_one]
    exact sub_self _
  have he := Riesz.Dop_inverse hc
  rw [map_sub,map_smul,h,smul_zero,sub_zero] at he
  rw [he]
  filter_upwards [Lp.coeFn_sub f (c • a),Lp.coeFn_smul c a,ha] with t ht hs h₁
  simp only [ht,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,h₁,mul_one,c]

/-- Cancellation only uses monotonicity on almost every slice. -/
private lemma lower_triangle {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ → ℝ → ℝ}
    (h : Law μ ν K) (hx : ∀ᵐ x ∂μ, 0 < x)
    (hm : ∀ᵐ y ∂ν, StrictMonoOn (fun x => K x y) (Ioo 0 y))
    {t s : ℝ} (ht : Marginal ν (K t)) (hs : Marginal μ (Function.swap K s))
    (hp : 0 < M μ t) (ht₀ : 0 < t) (hms : StrictMonoOn (fun x => K x s) (Ioo 0 s))
    (hts : t < s) : 0 < L μ ν K t s := by
  have hi : Integrable (fun x => D ν (K x) s) μ := hs.1.sub (h.avg_int s)
  change 0 < D ν (K t) s - H μ (fun x => D ν (K x) s) t
  rw [sub_pos,← H_const hp (D ν (K t) s)]
  have e : ∀ᵐ x ∂μ.restrict (Iio t), D ν (K x) s < D ν (K t) s := by
    filter_upwards [ae_restrict_of_ae h.row,ae_restrict_of_ae hx,
      ae_restrict_mem measurableSet_Iio] with x hr hx₀ hxt
    rw [← sub_pos,Riesz.cancel_row ht hr]
    refine add_pos_of_pos_of_nonneg
      (sub_pos.mpr (hms ⟨hx₀,lt_trans hxt hts⟩ ⟨ht₀,hts⟩ hxt))
      (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg_of_ae ?_))
    filter_upwards [ae_restrict_of_ae hm,ae_restrict_mem measurableSet_Ici] with y hy' le
    exact sub_nonneg.mpr (hy' ⟨hx₀,lt_trans hxt (hts.trans_le le)⟩
      ⟨ht₀,hts.trans_le le⟩ hxt).le
  exact avg_strict hp le_rfl hi (integrable_const _) (e.mono fun _ hh => hh.le) e
end Initial

/-- Lemma 2 and Proposition 4. On atomless probability laws the difference
is a coisometry. Strict increase in the smaller radius suffices for positivity.
The compact case includes a variational second vector and the strict gap. -/
theorem pure_lem_2_and_prop_4_hardy (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    let tail (g : ℝ → ℝ) (r : ℝ) := ∫ y in Ici r, (μ.real (Iio y))⁻¹ * g y ∂μ
    let represented (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (K : ℝ → ℝ → ℝ) :=
      ∀ f : Lp ℝ 2 ν, ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν ∧
        C f x = ∫ y, K x y * f y ∂ν
    ∃ (D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (E : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν),
      (∀ f, D f =ᵐ[μ] DifferenceAt μ f) ∧ (∀ g, E g =ᵐ[ν] DifferenceAt ν g) ∧
      ‖ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - D‖ ≤ 2 ∧
      (∀ g, (D†) g =ᵐ[μ] fun x => g x - tail g x) ∧
      (∀ f, (D†) (D f) =ᵐ[μ] fun x => f x - ∫ t, f t ∂μ) ∧
      (∀ g, D ((D†) g) = g ∧ (∫ x, (D†) g x ∂μ) = 0 ∧ ‖(D†) g‖ = ‖g‖) ∧
      (∀ f : Lp ℝ 2 μ, (∫ x, f x ∂μ) = 0 → (D†) (D f) = f ∧
        ∀ r, 0 < μ.real (Iio r) → InitialAvg μ f r = -tail (DifferenceAt μ f) r) ∧
      (∀ f : ℝ → ℝ, MemLp f 2 μ → (∫ x, f x ∂μ) = 0 →
        (∀ᵐ t ∂μ, 0 < DifferenceAt μ f t) →
        (∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)) →
        (∀ x ∈ Ioi (0 : ℝ), InitialAvg μ f x < 0) ∧
        StrictMonoOn (InitialAvg μ f) (Ioi 0) ∧ Tendsto (InitialAvg μ f) atTop (𝓝 0)) ∧
      ∀ K : ℝ → ℝ → ℝ, Integrable (Function.uncurry K) (μ.prod ν) →
        (∀ᵐ x ∂μ, Integrable (K x) ν ∧ (∫ y, K x y ∂ν) = 1) →
        (∀ᵐ y ∂ν, Integrable (fun x => K x y) μ ∧ (∫ x, K x y ∂μ) = 1) →
        let L := fun t s => DifferenceAt μ (fun x => DifferenceAt ν (K x) s) t
        (∀ᵐ t ∂μ, ∀ᵐ s ∂ν, L t s = K t s - InitialAvg μ (fun x => K x s) t -
          InitialAvg ν (K t) s + InitialAvg μ (fun x => InitialAvg ν (K x) s) t) ∧
        ((∀ᵐ x ∂μ, 0 < x) → (∀ᵐ y ∂ν, 0 < y) →
          (∀ᵐ y ∂ν, StrictMonoOn (fun x => K x y) (Ioo 0 y)) →
          (∀ᵐ x ∂μ, StrictMonoOn (K x) (Ioo 0 x)) →
          ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 < L t s) ∧
        ((∀ x t y s, x < t → y < s → K x s * K t y ≤ K x y * K t s) →
          (∀ x t y s, x < min t s → y < min t s → K x s * K t y < K x y * K t s) →
          (∀ x y, 0 < K x y) → (∀ t, 0 < μ.real (Iio t)) → (∀ s, 0 < ν.real (Iio s)) →
          ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 < L t s) ∧
        ∀ C, represented C K → Measurable (Function.uncurry K) →
          (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) →
          represented (D ∘L C ∘L (E†)) L ∧
          (IsCompactOperator C → (∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 < L t s) →
            let s := ‖D ∘L C ∘L (E†)‖
            ‖C‖ = 1 ∧ 0 < s ∧ s < 1 ∧ ∃ f : Lp ℝ 2 μ, (∫ x, f x ∂μ) = 0 ∧ ‖f‖ = 1 ∧
              (∀ᵐ x ∂μ, 0 < DifferenceAt μ f x) ∧ ‖(C†) f‖ = s ∧
              ∀ g : Lp ℝ 2 μ, (∫ x, g x ∂μ) = 0 → ‖g‖ = 1 →
                ‖(C†) g‖ ≤ s ∧ (⟪g,f⟫_ℝ = 0 → ‖(C†) g‖ ^ 2 < s ^ 2)) := by
  intro tail represented
  refine ⟨Riesz.Dop μ,Riesz.Dop ν,Riesz.Dop_apply,Riesz.Dop_apply,?_,Riesz.Dop_adjoint,
    centered_projection,fun g => ⟨Riesz.Dop_coisometry g,Riesz.lift_centered g⟩,
    fun f h => ⟨Riesz.Dop_inverse h,fun _ ha =>
      Hardy.primitive_identity ((Lp.memLp f).integrable (by norm_num)) h ha⟩,fun _ => Hardy.primitive,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    have he : ‖Riesz.Dop μ f‖ ^ 2 = ‖f‖ ^ 2 - (∫ x, f x ∂μ)^2 := Riesz.D_energy f
    have h : ‖Riesz.Dop μ f‖ ≤ ‖f‖ := by nlinarith [sq_nonneg (∫ x, f x ∂μ),norm_nonneg f]
    exact (norm_sub_le f (Riesz.Dop μ f)).trans (by linarith)
  · intro K hi hr hc L
    have lawK : Hardy.Law μ ν K := ⟨hi,hr,hc⟩
    refine ⟨.of_forall fun t => hc.mono fun _ hs => Hardy.L_expand lawK hs t,
      ?_,
      fun h hs => Hardy.tp2_transfer_ae h hs lawK,
      fun _ rep hm hp =>
        ⟨Riesz.represents_conjugate lawK hm (hp.mono fun _ q => q.mono fun _ r => r.le) rep,
          Riesz.second_radial lawK hm hp rep⟩⟩
    intro hx hy hm hn
    filter_upwards [lawK.row,hx,hn,Hardy.positive_ae (μ := μ)] with t ht h₁ hxt hp
    filter_upwards [lawK.col,hy,hm,Hardy.positive_ae (μ := ν),ν.ae_ne t] with s hs h₂ hys hq hst
    rcases lt_or_gt_of_ne hst with h|h
    · change 0 < Hardy.L μ ν K t s
      rw [Hardy.L_flip lawK ht hs]
      exact lower_triangle lawK.flip hy hn hs ht hq h₂ hxt h
    · exact lower_triangle lawK hx hm ht hs hp h₁ hys h

open private morse_of_orbit from HlsLean.Foundations.BareSurfaceExtras
/-- Corollary 1. The levels are the successive maxima of the squared adjoint
norm. The last assertion identifies the two-component dilation line for
the relative radial equations, with no phase constraint. -/
theorem pure_cor_1_rad_simp (e : BareExponents n) (ho : e.α ≤ 2) :
    (∀ U V, IsBarePotentialSystem e U V →
      ∃ (c : X n) (C : Forward e U V) (one f : LU e U) (s t : ℝ),
        ActsOn e U V c C ∧ ‖C‖ = 1 ∧ (∀ᵐ x, one x = 1) ∧
        C ((C†) one) = one ∧ ‖one‖ = 1 ∧ RadAt c one ∧ RadAt c f ∧
        ‖f‖ = 1 ∧ ⟪f,one⟫_ℝ = 0 ∧ ‖(C†) f‖ ^ 2 = s ∧
        0 ≤ t ∧ t < s ∧ s < 1 ∧ 1 ≤ e.P * e.Q * s ∧
        (RadialMorseTest e U V ↔ e.P * e.Q * s = 1) ∧
        (FromOpt e U V → e.P * e.Q * s = 1 ∧ e.P * e.Q * t < 1) ∧
        (∀ h : LU e U, RadAt c h → ‖h‖ = 1 → ⟪h,one⟫_ℝ = 0 →
          ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h,f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
        C ((C†) f) = s • f ∧
        (∀ h : LU e U, RadAt c h →
          (C ((C†) h) = h ↔ h ∈ Submodule.span ℝ {one}) ∧
          (C ((C†) h) = s • h ↔ h ∈ Submodule.span ℝ {f})) ∧
        (∃ h : LU e U, RadAt c h ∧ ‖h‖ = 1 ∧ ⟪h,one⟫_ℝ = 0 ∧
          ⟪h,f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t ∧ C ((C†) h) = t • h)) ∧
    (∃ d : X n, ‖d‖ = 1 ∧ ∀ z : Cyl, SolvesAt n d e z → CylMorse n d e z →
      let G := LagAt n d e
      let bdd (f : ℝ → ℝ) := Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B
      ∃ K : Submodule ℝ ((ℝ → ℝ) × (ℝ → ℝ)),
        (∀ v, v ∈ K ↔ bdd v.1 ∧ bdd v.2 ∧
          (∀ t, z.1 t * v.1 t = e.Q * ∫ w, G w * (z.2 (t-w) ^ e.Q * v.2 (t-w))) ∧
          (∀ t, z.2 t * v.2 t = e.P * ∫ w, G (-w) * (z.1 (t-w) ^ e.P * v.1 (t-w)))) ∧
        K = ℝ ∙ ((fun t => deriv z.1 t / z.1 t),fun t => deriv z.2 t / z.2 t) ∧
        Module.finrank ℝ K = 1) := by
  refine ⟨?_,⟨_,SecantSpectrum.standardPole_unit e.hn,?_⟩⟩
  · intro U V hs
    obtain ⟨c,C,a,f,s,t,ac,nc,ha,_,ca,na,ra,rf,nf,hf,hsf,ht,hts,h1,ge,iff,rest⟩ :=
      Thm2Spec.bare_radial_spectrum (toBare e) U V hs
    have eq : RadialMorseTest e U V ↔ e.P * e.Q * s = 1 :=
      ⟨fun h => le_antisymm (iff.mp h) ge,fun h => iff.mpr h.le⟩
    refine ⟨c,C,a,f,s,t,ac,nc,ha,ca,na,ra,rf,nf,hf,hsf,ht,hts,h1,ge,eq,?_,rest⟩
    rintro ⟨F,G,h,hU,hV⟩
    have sol := (Thm2Spec.bare_optimizer_potentials (toBare e) F G h).2.1
    have hm := Thm2Spec.bare_optimizer_morse (toBare e) F G h
    have ent : e.P * e.Q * s = 1 := by
      refine eq.mp (morse_of_orbit (toBare e) sol hm ⟨1,0,one_pos,fun _ => rfl,?_,?_⟩)
      · simp only [Real.one_rpow,one_mul,sub_zero,one_smul]
        exact hU
      · simp only [Real.one_rpow,one_mul,sub_zero,one_smul]
        exact hV
    exact ⟨ent,(mul_lt_mul_of_pos_left hts (mul_pos e.P_pos e.Q_pos)).trans_eq ent⟩
  · intro z h hm G bdd
    let D := SublinearChart.diagonal (toBare e).toGlobal ho (x := z) (raw_solution _ e z h)
    obtain ⟨K,hK,rest⟩ := D.kernel (D.morse.mp hm)
    refine ⟨K,fun v => (hK v).trans ?_,rest⟩
    exact ⟨fun r => ⟨r.fst,r.snd,r.left,r.right⟩,fun r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩⟩

/-- Proposition 5. The weighted bound is strict in operator norm. In the
unweighted case the signed translation scores give an explicit basis of
the whole nonradial nullspace. -/
theorem pure_prop_5_angular (e : BareExponents n) (U V : RF n) (hs : IsBarePotentialSystem e U V) :
    (IsWeighted e → ∃ (C R : Forward e U V) (θ : ℝ), ActsOn e U V 0 C ∧
      IsCompactOperator R ∧ (∀ k : LV e V, RadAt 0 k → R k = C k) ∧
      (∀ k : LV e V, OffRad 0 k → R k = 0) ∧
      Real.sqrt (e.P * e.Q) * ‖C - R‖ < 1 ∧ θ < 1 ∧
      (∀ h : LU e U, OffRad 0 h → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
      (∀ h : LU e U, ∀ k : LV e V, OffRad 0 h →
        h = e.Q • C k → k = e.P • (C†) h → h = 0 ∧ k = 0)) ∧
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Forward e U V) (u v : RF n)
        (K : Submodule ℝ (Coupled e U V)) (τ : Fin n → Coupled e U V),
        ActsOn e U V c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ x y, ‖x‖ = ‖y‖ → u x = u y ∧ v x = v y) ∧
        (∀ z, z ∈ K ↔ IsMode e C (C†) z) ∧ LinearIndependent ℝ τ ∧
        (∀ j, ∀ᵐ x,
          (τ j).1 x = -deriv (fun t : ℝ => u (x-c + t • EuclideanSpace.single j 1)) 0 / u (x-c) ∧
          (τ j).2 x = -deriv (fun t : ℝ => v (x-c + t • EuclideanSpace.single j 1)) 0 / v (x-c)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range τ)) = n ∧
        (∀ z, z ∈ Submodule.span ℝ (Set.range τ) ↔ z ∈ K ∧ OffRad c z.1 ∧ OffRad c z.2)) ∧
    (RadialMorseTest e U V → HasCoupledKernelDim e U V (if 0 < e.β + e.γ then 1 else n+1)) := by
  refine ⟨fun hw => Thm2Spec.bare_weighted_nonradial_gap (toBare e) hw U V hs,
    fun hw => Thm2Spec.bare_unweighted_translation_span (toBare e) hw.1 hw.2 U V hs,?_⟩
  split
  · rename_i h
    exact (bare_theorem_2_weighted_full_kernel_dim_one e h).2 U V hs
  · rename_i h
    have hu : IsUnweightedSymmetric e :=
      ⟨by linarith [e.hβ,e.hγ],by linarith [e.hβ,e.hγ]⟩
    exact (bare_theorem_2_unweighted_full_kernel_dim_n_plus_one e hu).2 U V hs

/-! ## §4. Weighted operators, compactness and the median chart -/
open Unconditional (cylOfExponents fiber_regular_and_energy)
open private unconditionalPath_radial_one from HlsLean.Foundations.UnconditionalPath
set_option quotPrecheck false in local notation "RadiusMeasure" => (fun m : ℕ =>
  ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (r^((m:ℝ)-1)))).restrict (Ioi 0))
set_option quotPrecheck false in local notation "Levels" => (fun (μ : Measure ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (j : ℕ) =>
  (⨅ R : {R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ // R.rank ≤ j}, ‖J - R.val‖₊ : ℝ≥0))
section Weighted
open private unit_norm coord from HlsLean.Foundations.SecantSpectrum
set_option quotPrecheck false in local notation "SecondAverage" => (fun (μ : Measure ℝ) (W X₀ : ℝ → ℝ) (f : Lp ℝ 2 μ)
    (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) =>
  let ν := μ.withDensity (fun r => ENNReal.ofReal ((Real.sqrt (W r) * X₀ r)^2))
  ∀ w : Lp ℝ 2 μ, ‖w‖ = 1 → ⟪w,f⟫_ℝ = 0 → ‖(J†) w‖ = (Levels μ J 1 : ℝ) →
    ∀ d : ℝ → ℝ, (∀ᵐ r ∂μ, w r = Real.sqrt (W r) * d r) →
    ∃ v : ℝ → ℝ, ((∀ᵐ x ∂ν, d x = X₀ x * v x) ∨ (∀ᵐ x ∂ν, d x = X₀ x * (-v x))) ∧
      StrictMonoOn (InitialAvg ν v) (Ioi 0) ∧ Tendsto (InitialAvg ν v) atTop (𝓝 0) ∧
      ¬ Tendsto d (𝓝[>] 0) (𝓝 0))

open SecantSpectrum in
private lemma ground_one {T : Secant.RadialKernel} {W : ℝ → ℝ}
    (g : Ground T W) (hw : Secant.Decreasing W) (cw : ContinuousOn W (Ioi 0)) :
    g.U g.one =ᵐ[base T] root W g.X := by
  have := g.prob
  have ha : base T ≪ g.μ := by
    refine withDensity_absolutelyContinuous'
      (((cw.aestronglyMeasurable measurableSet_Ioi).aemeasurable.sqrt.mul
        g.measurable.aemeasurable |>.pow_const 2).ennreal_ofReal) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos
      (mul_pos (Real.sqrt_pos.mpr (hw.1 x hx)) (g.pos x hx)))).ne'
  filter_upwards [g.mul g.one,ha.ae_le (Riesz.unit_ae (μ := g.μ))] with t ht hu
  change g.one t = 1 at hu
  exact ht.trans (by rw [hu,mul_one])

open SecantSpectrum in
private lemma weighted_levels {T : Secant.RadialKernel} (b : RadialBase T) (r : Rays T)
    {W V : ℝ → ℝ} (hw : Secant.Decreasing W) (hv : Secant.Decreasing V)
    (cw : ContinuousOn W (Ioi 0)) (cv : ContinuousOn V (Ioi 0))
    {J : Map T} (hc : IsCompactOperator J) (hj : Riesz.Represents J (wk T W V))
    (ht : Riesz.Represents (J†) (wk T V W))
    (seed : ∃ x : Space T, Ordered x ∧ x ≠ 0) :
    (J.singularValue 2 : ℝ) < J.singularValue 1 ∧ (J.singularValue 1 : ℝ) < J.singularValue 0 ∧
    ∃ (X Y : ℝ → ℝ) (f g : Space T), StrictAntiOn X (Ioi 0) ∧ StrictAntiOn Y (Ioi 0) ∧
      (∀ t, 0 < t → 0 < X t ∧ 0 < Y t) ∧ f =ᵐ[base T] root W X ∧ g =ᵐ[base T] root V Y ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ J g = ‖J‖ • f ∧ (J†) f = ‖J‖ • g ∧
      SecondAverage (base T) W X f J := by
  let p := principal (weightChange _) b hw hv cw cv hc
    (improves_riesz b r hw hv hj) (improves_riesz b r hv hw ht) seed
  let D := radial b p hw hv cw cv hc hj ht
  have vals (j : ℕ) : (J.singularValue j : ℝ) = p.s * ((D.C†).singularValue j : ℝ) := by
    have hu := isometric_values (A := p.s • D.C) (B := J) p.k.U p.g.U
      (intertwine p.g p.k p.positive J) j
    rw [adjoint_values,hu,ContinuousLinearMap.singularValue_smul,NNReal.coe_mul,
      coe_nnnorm,Real.norm_of_nonneg p.positive.le]
  have hn : ‖J‖ = p.s := by
    have h := vals 0
    rwa [Compactness.radialData_singularValue_zero,mul_one,
      ContinuousLinearMap.singularValue_zero,coe_nnnorm] at h
  have gap := D.gap
  rw [← Compactness.radialData_singularValue_two_sq,
    ← Compactness.radialData_singularValue_one_sq] at gap
  have h₁ := NNReal.coe_nonneg ((D.C†).singularValue 1)
  have h₂ := NNReal.coe_nonneg ((D.C†).singularValue 2)
  rw [vals 2,vals 1,vals 0,Compactness.radialData_singularValue_zero,hn]
  refine ⟨mul_lt_mul_of_pos_left (by nlinarith [gap.1]) p.positive,
    mul_lt_mul_of_pos_left (by nlinarith [gap.2]) p.positive,
    p.g.X,p.k.X,p.g.U p.g.one,p.k.U p.k.one,p.g.strict,p.k.strict,
    fun t h => ⟨p.g.pos t h,p.k.pos t h⟩,?_,?_,?_,?_,p.left,p.right,?_⟩
  · exact ground_one p.g hw cw
  · exact ground_one p.k hv cv
  · have := p.g.prob; exact (p.g.U.norm_map _).trans (unit_norm _)
  · have := p.k.prob; exact (p.k.U.norm_map _).trans (unit_norm _)
  · intro w nw ow sw d hd
    have := D.probμ; have := D.probν; have := D.atomμ; have := D.atomν
    let u : Riesz.L2 D.μ := p.g.U.symm w
    have ne : ‖u‖ = 1 := (p.g.U.symm.norm_map w).trans nw
    have ce : Riesz.Centered u := by
      change (∫ t, u t ∂D.μ) = 0
      rw [← Riesz.unit_inner]
      exact (p.g.U.inner_map_map (p.g.U.symm w) p.g.one).symm.trans
        (by rw [p.g.U.apply_symm_apply]; exact ow)
    have top : ‖(D.C†) u‖ = ‖D.T‖ := by
      have he : (J†) w = p.k.U (p.s • (D.C†) u) := by
        change _ = p.k.U (p.s • ((conjugated p.g p.k p.s J)†) (p.g.U.symm w))
        rw [conjugated_adjoint,← intertwine _ _ p.positive,p.g.U.apply_symm_apply]
      change ‖(J†) w‖ = (J.singularValue 1 : ℝ) at sw
      have hm : ‖p.s • (D.C†) u‖ = (J.singularValue 1 : ℝ) :=
        (p.k.U.norm_map (p.s • (D.C†) u)).symm.trans ((congrArg norm he.symm).trans sw)
      rw [norm_smul,Real.norm_of_nonneg p.positive.le,vals 1,(radial_values D).1] at hm
      exact mul_left_cancel₀ p.positive.ne' hm
    have one : ‖Riesz.Dop D.μ u‖ = 1 :=
      (Riesz.lift_centered (Riesz.Dop D.μ u)).2.symm.trans (by rw [Riesz.Dop_inverse ce,ne])
    have hu : ∀ᵐ t ∂D.μ, d t = p.g.X t * u t := coord (g := p.g) hw hd
    have sign := Riesz.left_sign D.reprT D.hardy_positive one
      ((Riesz.transfer_norm D.law D.reprC ce).trans top)
    obtain ⟨v,cv,sv,hv⟩ : ∃ v : Riesz.L2 D.μ, Riesz.Centered v ∧
        (∀ᵐ t ∂D.μ, 0 < Riesz.Dop D.μ v t) ∧ ((∀ᵐ t ∂D.μ, d t = p.g.X t * v t) ∨
          (∀ᵐ t ∂D.μ, d t = p.g.X t * (-v t))) := by
      rcases sign with h|h
      · exact ⟨u,ce,h,.inl hu⟩
      refine ⟨-u,?_,by rw [map_neg]; exact h,.inr ?_⟩
      · unfold Riesz.Centered
        rw [integral_congr_ae (Lp.coeFn_neg u)]
        simp only [Pi.neg_apply,integral_neg,show (∫ t, u t ∂D.μ) = 0 from ce,neg_zero]
      · filter_upwards [hu,Lp.coeFn_neg u] with t ht hn
        rw [hn,Pi.neg_apply,neg_neg,ht]
    have pos : ∀ᵐ t ∂D.μ, 0 < Hardy.D D.μ v t :=
      (sv.and (Riesz.Dop_apply v)).mono fun _ h => h.1.trans_eq h.2
    have av := Hardy.primitive (Lp.memLp v) cv pos D.fullμ
    refine ⟨v,hv,av.2.1,av.2.2,Secant.second_cannot_match Global.hardy_primitive
      ⟨D.μ,inferInstance,D.atomμ,D.suppμ,D.fullμ,v,Lp.memLp v,cv,pos,_,inv_pos.mpr
        (p.g.pos 1 one_pos),?_⟩⟩
    have hh : ∀ᵐ t ∂D.μ, |d t| = |p.g.X t| * |v t| := by
      rcases hv with h|h <;> filter_upwards [h] with t ht <;> simp [ht]
    filter_upwards [hh,D.suppμ] with t ht hp hle
    rw [ht,abs_of_pos (p.g.pos t hp),← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((one_le_inv_mul₀ (p.g.pos 1 one_pos)).mpr (p.g.strict.antitoneOn hp (show (0:ℝ) < 1 from one_pos) hle))

/-- Lemma 3 and Proposition 6. The weighted comparison is stated for
continuous decreasing weights and both integral realizations. For each unit
second vector the sign, the monotone average against W X² dm and the obstruction
at zero follow from its singular value. The geometric classification and the
two sharp radial bounds only use the alternative on the order and powers. -/
theorem pure_lem_3_and_prop_6_pq_ge_1 (e : BareExponents n) :
    (e.α ≤ 2 → ∃ d : X n, ‖d‖ = 1 ∧
      let μ := RadiusMeasure n
      let K (r s : ℝ) := ∫ y : Metric.sphere (0 : X n) 1,
        ‖r • d - s • (y : X n)‖ ^ (-e.lam) ∂(volume : Measure (X n)).toSphere
      let rep (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (W V : ℝ → ℝ) :=
        ∀ f : Lp ℝ 2 μ, ∀ᵐ r ∂μ,
          let L := fun s => Real.sqrt (W r) * (K r s * Real.sqrt (V s)) * f s
          Integrable L μ ∧ J f r = ∫ s, L s ∂μ
      let wt (W : ℝ → ℝ) :=
        ((∀ r, 0 < r → 0 < W r) ∧ AntitoneOn W (Ioi 0)) ∧ ContinuousOn W (Ioi 0)
      ∀ (W V : ℝ → ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        wt W → wt V → IsCompactOperator J → rep J W V → rep (J†) V W →
        (Levels μ J 2 : ℝ) < Levels μ J 1 ∧ (Levels μ J 1 : ℝ) < Levels μ J 0 ∧
        ∃ (X₀ Y₀ : ℝ → ℝ) (f g : Lp ℝ 2 μ),
          StrictAntiOn X₀ (Ioi 0) ∧ StrictAntiOn Y₀ (Ioi 0) ∧
          (∀ t, 0 < t → 0 < X₀ t ∧ 0 < Y₀ t) ∧
          (∀ᵐ t ∂μ, f t = Real.sqrt (W t) * X₀ t) ∧
          (∀ᵐ t ∂μ, g t = Real.sqrt (V t) * Y₀ t) ∧
          ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ J g = ‖J‖ • f ∧ (J†) f = ‖J‖ • g ∧
          SecondAverage μ W X₀ f J) ∧
    ((1 ≤ e.P ∧ 1 ≤ e.Q) ∨ 2 ≤ e.α → Classified e ∧
      ∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V ∧
        ∃ (c : X n) (C : Forward e U V) (one f : LU e U) (s t : ℝ),
          ActsOn e U V c C ∧ (∀ᵐ x, one x = 1) ∧ RadAt c f ∧ ‖f‖ = 1 ∧
          ⟪f,one⟫_ℝ = 0 ∧ ‖(C†) f‖ ^ 2 = s ∧ e.P * e.Q * s = 1 ∧ e.P * e.Q * t < 1 ∧
          (∀ h : LU e U, RadAt c h → ‖h‖ = 1 → ⟪h,one⟫_ℝ = 0 →
            ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h,f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
          ∃ h : LU e U, RadAt c h ∧ ‖h‖ = 1 ∧ ⟪h,one⟫_ℝ = 0 ∧
            ⟪h,f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t ∧ C ((C†) h) = t • h) := by
  constructor
  · intro ho
    let E := Unconditional.pathExponents (toBare e).toGlobal 0
    obtain ⟨hp,hq⟩ := Unconditional.pathExponents_zero_ge_one (toBare e).toGlobal
    let R := SecantSpectrum.standardData E hp hq ho
    obtain ⟨x,hx,_⟩ := Unconditional.exists_extremal_fiber E
    rw [Unconditional.fiber_cylOfExponents_eq_standardData E hp hq ho,
      ChartEstimates.standard_fiber E hp hq ho] at hx
    obtain ⟨z,_⟩ := hx
    refine ⟨_,SecantSpectrum.standardPole_unit e.hn,?_⟩
    intro μ K rep wt W V J hw hv hc hj ht
    exact weighted_levels R.radialBase (R.physicalData z).rays hw.1 hv.1 hw.2 hv.2
      hc hj ht (SecantSpectrum.ordered_seed R.radialBase (R.regular z))
  · intro regime
    obtain ⟨U,V,F,G,_,opt,sol,all,el,orb⟩ :=
      HighOrderGlobal.bare_theorem_3_classification (toBare e) regime
    refine ⟨⟨F,G,opt,sol,?_,el,orb⟩,?_⟩
    · intro u v h
      have a := (Bare.samePotentialOrbit_iff_global_orbit (toBare e) U V
        (potL e F) (potR e G)).mp (all _ _ sol)
      have b := (Bare.samePotentialOrbit_iff_global_orbit (toBare e) U V u v).mp (all u v h)
      exact (Bare.samePotentialOrbit_iff_global_orbit (toBare e) _ _ u v).mpr
        (BareBridge.orbit_trans _ (BareBridge.orbit_symm _ a) b)
    intro u v h
    have hm : RadialMorseTest e u v := by
      rcases le_or_gt 2 e.α with hi|lo
      · exact HighOrderGlobal.bare_solution_morse (toBare e) hi h
      · exact bare_superlinear_radial_morse e lo.le (regime.resolve_right lo.not_ge) h
    obtain ⟨c,C,a,f,s,t,ac,_,ha,_,_,_,_,rf,nf,hf,val,_,hts,_,ge,iff,b,_,_,att⟩ :=
      Thm2Spec.bare_radial_spectrum (toBare e) u v h
    have ent : e.P * e.Q * s = 1 := le_antisymm (iff.mp hm) ge
    exact ⟨hm,c,C,a,f,s,t,ac,ha,rf,nf,hf,val,ent,
      (mul_lt_mul_of_pos_left hts (mul_pos e.P_pos e.Q_pos)).trans_eq ent,b,att⟩

end Weighted
set_option quotPrecheck false in local notation "PinnedAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  SolvesAt m d e x ∧ (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0)
-- At high order the whole pinned fiber is a singleton, even without the test.
set_option quotPrecheck false in local notation "StableAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  PinnedAt m d e x ∧ (e.α ≤ 2 → CylMorse m d e x))
private lemma pinned_iff (e : BareExponents n) (x : Cyl) :
    PinnedAt n (SecantSpectrum.standardPole n) e x ↔
      x ∈ TailsAndChart.fiber (cylOfExponents (toBare e).toGlobal) := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨eq,r⟩ := raw_solution _ e x h
    exact ⟨⟨eq,m⟩,r⟩
  · rintro ⟨⟨eq,m⟩,u,v,_⟩
    refine ⟨⟨u.pos,v.pos,?_,congrFun (congrArg Prod.snd eq)⟩,m⟩
    intro t
    simpa only [TailsAndChart.T,zero_mul,Real.exp_zero,one_mul] using!
      congrFun (congrArg Prod.fst eq) t

private lemma stable_iff (e : BareExponents n) (x : Cyl) :
    StableAt n (SecantSpectrum.standardPole n) e x ↔ x = Thm6IFT.profile (toBare e) := by
  let E := (toBare e).toGlobal
  constructor
  · rintro ⟨h,m⟩
    have hx := (pinned_iff e x).mp h
    rcases le_total e.α 2 with ho|ho
    · let B := Unconditional.unconditionalPath E ho
      have hs : x ∈ B.sol 1 := by
        change x ∈ TailsAndChart.fiber (Unconditional.pathCylinder E (1 : Global.Segment).1)
        rwa [← Unconditional.cylOfExponents_pathExponents,Unconditional.pathExponents_one]
      obtain ⟨L,hL⟩ := unconditionalPath_radial_one E ho hs
      obtain ⟨u,v,_⟩ := fiber_regular_and_energy E hx
      have ht := (SublinearChart.morse_iff_variation L e.P_pos e.Q_pos e.PQ_gt_one u v).mp (m ho)
      have eq := (MorseCompactness.extremizer_morse_exact _ e.P_pos e.Q_pos e.PQ_gt_one ht
        (Unconditional.fiber_dilation_eigen E hx _ L hL)).1
      have hm : x ∈ B.morse 1 := by
        refine ⟨hs,?_⟩
        change (Unconditional.pathExponents E 1).P * (Unconditional.pathExponents E 1).Q *
          (B.radial 1 x).second = 1
        rw [Unconditional.pathExponents_one]
        exact eq
      obtain ⟨_,hm',ho',_⟩ := (Unconditional.unconditional_global_hls_uniqueness E ho 1).2
      have opt : x ∈ B.opt 1 := (ho'.trans hm'.symm).symm ▸ hm
      apply Thm6IFT.profile_unique
      refine ⟨hx,?_⟩
      have he : (Unconditional.pathExponents E 1).extremal
          (Unconditional.optimizerOfFields (Unconditional.pathExponents E 1) x) := opt.2
      rwa [Unconditional.pathExponents_one] at he
    · exact (HighOrderGlobal.fiber_unique E ho).unique hx (Thm6IFT.optimal (toBare e)).1
  · rintro rfl
    obtain ⟨hx,he⟩ := Thm6IFT.optimal (toBare e)
    refine ⟨(pinned_iff e _).mpr hx,fun ho => ?_⟩
    let D := SublinearChart.sublinear_radialData E ho hx
    let L := SublinearChart.sublinear_radialLaw E ho hx
    exact (SublinearChart.sublinear_morse_iff E ho hx).mpr
      (MorseCompactness.extremizer_morse_exact D e.P_pos e.Q_pos e.PQ_gt_one
        (Unconditional.extremal_fiber_second_variation E hx he D L rfl)
        (Unconditional.fiber_dilation_eigen E hx D L rfl)).1

-- The additional bounded-index assertion uses the radial approximation
-- numbers in logarithmic coordinates, counting multiplicities above 1/√(PQ).
set_option quotPrecheck false in local notation "ArcCompact(" n ")" => (
    let lag (α a b z : ℝ) : ℝ :=
      if z = 0 then 0 else
        Real.exp (-a * max z 0 - b * max (-z) 0) *
        ((1 : ℝ) ^ (-((n:ℝ)-α)) *
          ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-α)/2) *
            (ascPochhammer ℝ j).eval (1-α/2)) /
            ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial : ℝ)) *
            (Real.exp (-|z|)/1)^(2*j))
    let G (e : BareExponents n) (t : ℝ) := area n * lag e.α e.b e.a t
    let radial (d : ℝ) (u : C₀(ℝ, ℝ)) (y : X n) :=
      Real.exp (-(d * Real.log ‖y‖)) * u (Real.log ‖y‖)
    let energy (e : BareExponents n) (U : RF n) := mass e.P U
    let normalized (e : BareExponents n) (x : Cyl) :=
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, G e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, G e z * x.1 (t+z) ^ e.P)
    let kernel (e : BareExponents n) (x : Cyl) (s t : ℝ) :=
      x.1 t ^ ((e.P-1)/2) * G e (t-s) * x.2 s ^ ((e.Q-1)/2)
    let hasKernel (T : LogOp) (L : ℝ → ℝ → ℝ) :=
      ∀ f : LogL2, ∀ᵐ s, Integrable (fun t => L s t * f t) ∧ T f s = ∫ t, L s t * f t
    let threshold (e : BareExponents n) := (Real.sqrt (e.P * e.Q))⁻¹
    let σ (T : LogOp) (j : ℕ) : ℝ≥0 :=
      ⨅ R : {R : LogOp // R.rank ≤ j}, ‖T - R.val‖₊
    let radialIndex (e : BareExponents n) (x : Cyl) (m : ℕ) :=
      ∃ T : LogOp, hasKernel T (kernel e x) ∧
        (∀ k < m, threshold e < (σ T k : ℝ)) ∧ (σ T m : ℝ) ≤ threshold e
    let orient (e : BareExponents n) := if e.Q ≤ 1 then e else e.swap
    let centered (e : BareExponents n) (x : Cyl) (U V : RF n) :=
      let d := orient e
      normalized d x ∧ SamePotentialOrbit d (radial d.a x.1) (radial d.b x.2)
        (if e.Q ≤ 1 then U else V) (if e.Q ≤ 1 then V else U)
    let indexAtMost (e : BareExponents n) (F G : RF n) (m : ℕ) :=
      ∃ x : Cyl, centered e x F G ∧ ∃ k ≤ m, radialIndex (orient e) x k
    (∀ α ∈ StripOrder n, ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∃ c > 0, ∃ C > 0, ∀ e : BareExponents n, OnArc α K e → min e.P e.Q ≤ 1 →
        ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
          ∀ x, centered e x U V → ∃ m, radialIndex (orient e) x m ∧ 1 ≤ m ∧
            c * (m : ℝ) ≤ energy e U ∧ energy e U ≤ C * (m : ℝ) ∧
            energy e U = mass e.Q V) ∧
      (∀ (E : ℕ → BareExponents n) (U V : ℕ → RF n) (M : ℕ),
        (∀ i, OnArc α K (E i)) → (∀ i, min (E i).P (E i).Q ≤ 1) →
        (∀ i, IsBarePotentialSystem (E i) (U i) (V i)) →
        (∀ i, indexAtMost (E i) (U i) (V i) M) →
        ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Cyl) (z : Cyl)
            (T : ℕ → LogOp) (A : LogOp) (ρ : ℕ → ℝ) (y : ℕ → X n),
          StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
          Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
          Tendsto (fun i => ((E (φ i)).p,(E (φ i)).q)) atTop (𝓝 (e.p,e.q)) ∧
          (∀ i, 0 < ρ i ∧
            (∀ᵐ w, U (φ i) w = ρ i ^ (E (φ i)).a *
              radial (E (φ i)).a (x i).1 (ρ i • (w-y i))) ∧
            (∀ᵐ w, V (φ i) w = ρ i ^ (E (φ i)).b *
              radial (E (φ i)).b (x i).2 (ρ i • (w-y i)))) ∧
          (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
          Tendsto x atTop (𝓝 z) ∧
          IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
          indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
          Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
          Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
            (𝓝 (∫ w, radial e.b z.2 w ^ (e.Q+1))) ∧
          (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
          hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
          Tendsto T atTop (𝓝 A) ∧
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A)))))
private lemma arc_compact (n : ℕ) : ArcCompact(n) := by
  intro lag G radial energy normalized kernel hasKernel threshold σ radialIndex orient
  -- Transport the orientation once, before forming the centered profiles.
  have orientation : orient = fun e =>
      ofBare (if e.Q ≤ 1 then toBare e else (toBare e).swap) := by
    funext e; dsimp only [orient]; split <;> rfl
  rw [orientation]
  intro centered indexAtMost α hα K hc; constructor
  · obtain ⟨c, h, C, hC, bounds⟩ :=
      Thm3iiStrip.bare_theorem_3ii_energy_index (n := n) hα.1 hα.2 hc
    exact ⟨c, h, C, hC, fun e he => bounds (toBare e) he.1.1 he.1.2 he.2⟩
  · intro E U V M he hs sol idx
    obtain ⟨φ, e, data⟩ := Thm3iiStrip.bare_theorem_3ii_varying_compactness
      hα.1 hα.2 hc (fun i => toBare (E i)) U V M
      (fun i => (he i).1.1) (fun i => (he i).1.2) (fun i => (he i).2) hs sol idx
    exact ⟨φ, ofBare e, data⟩

/-- Proposition 7 (Morse index one). The entire normalized sequence converges,
in both C₀ norms and both energies, for varying order and weights. The graph
over any compact continuously parametrized set is compact. For the unweighted
sublinear arc at fixed order the index may have any uniform bound. -/
theorem pure_prop_7_morse_comp (n : ℕ) (hn : 1 ≤ n) :
    ArcCompact(n) ∧
    ∃ d : X n, ‖d‖ = 1 ∧
      (∀ (I : Type) [TopologicalSpace I] [FirstCountableTopology I] [CompactSpace I]
          (e : I → BareExponents n), Continuous (coordinates ∘ e) →
        IsCompact {p : I × Cyl | StableAt n d (e p.1) p.2}) ∧
      ∀ (e : BareExponents n) (a : ℕ → BareExponents n) (x : ℕ → Cyl),
        Tendsto (coordinates ∘ a) atTop (𝓝 (coordinates e)) →
        (∀ i, StableAt n d (a i) (x i)) →
        ∃ z : Cyl, StableAt n d e z ∧ Tendsto x atTop (𝓝 z) ∧
          0 < (∫ t, z.1 t ^ (e.P+1)) ∧ (∫ t, z.1 t ^ (e.P+1)) = ∫ t, z.2 t ^ (e.Q+1) ∧
          Tendsto (fun i => ∫ t, (x i).1 t ^ ((a i).P+1)) atTop (𝓝 (∫ t, z.1 t ^ (e.P+1))) ∧
          Tendsto (fun i => ∫ t, (x i).2 t ^ ((a i).Q+1)) atTop (𝓝 (∫ t, z.2 t ^ (e.Q+1))) := by
  refine ⟨arc_compact n,?_⟩
  let f := fun e : BareExponents n => Thm6IFT.profile (toBare e)
  refine ⟨_,SecantSpectrum.standardPole_unit hn,?_,?_⟩
  · intro I _ _ _ e he
    have hc : Continuous (f ∘ e) := by
      rw [continuous_iff_continuousAt]
      intro i
      rw [ContinuousAt,tendsto_iff_seq_tendsto]
      exact fun y hy => Thm6IFT.profile_limit (e := toBare (e i)) (d := toBare ∘ e ∘ y)
        ((he.tendsto i).comp hy)
    have h := isCompact_range (continuous_id.prodMk hc)
    convert h using 1
    ext p
    change StableAt n (SecantSpectrum.standardPole n) (e p.1) p.2 ↔ ∃ i : I, (i,f (e i)) = p
    rw [stable_iff]
    exact ⟨fun h => ⟨p.1,Prod.ext rfl h.symm⟩,by rintro ⟨i,rfl⟩; rfl⟩
  · intro e a x ha hx
    have eq : x = f ∘ a := funext fun i => (stable_iff _ _).mp (hx i)
    subst x
    have en (b : BareExponents n) := (fiber_regular_and_energy (toBare b).toGlobal
      (Thm6IFT.optimal (toBare b)).1).2.2.2.2.2.2
    have ht := (Thm6IFT.total_limit (e := toBare e) (d := toBare ∘ a) ha).div_const (area n)
    have he (b : BareExponents n) : Thm6IFT.total (toBare b) / area n =
        ∫ t, (f b).1 t ^ (b.P+1) :=
      mul_div_cancel_left₀ _ (Unconditional.surface_real_univ_pos hn).ne'
    have h₁ := ht.congr (fun i => he (a i))
    rw [he] at h₁
    refine ⟨f e,(stable_iff _ _).mpr rfl,Thm6IFT.profile_limit (e := toBare e)
      (d := toBare ∘ a) ha,(en e).1,(en e).2,h₁,?_⟩
    have hz : (∫ t, (f e).1 t ^ (e.P+1)) = ∫ t, (f e).2 t ^ (e.Q+1) := (en e).2
    rw [← hz]
    exact h₁.congr (fun i => (en (a i)).2)

section Chart
open Thm6IFT SmoothAnalytic
open TailsAndChart (fields fiber inverseCoord PathKernels)
/-- Transfer a convergent sequence of *arbitrary* pinned solutions into the
implicit-function coordinates. The compact index set remembers the profile
as well as the parameters, so distinct solutions at one parameter are allowed. -/
private lemma lift_sequence (e : Bare.BareExponents n) (a : ℕ → Bare.BareExponents n)
    (x : ℕ → Cyl) (hx : ∀ i, x i ∈ fiber (cylOfExponents (a i).toGlobal))
    (ha : Tendsto (coord ∘ a) atTop (𝓝 (coord e)))
    (hz : Tendsto x atTop (𝓝 (profile e))) :
    Tendsto (fun i => inverseCoord (marks e) (cylOfExponents (a i).toGlobal) (fields (x i)))
      atTop (𝓝 (point e)) := by
  let f := fun i => (coord (a i),x i)
  let z := (coord e,profile e)
  have hf : Tendsto f atTop (𝓝 z) := ha.prodMk_nhds hz
  let K := insert z (range f)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hf.isCompact_insert_range
  let s : K := ⟨z,mem_insert _ _⟩
  let j : ℕ → K := fun i => ⟨f i,mem_insert_of_mem _ (mem_range_self i)⟩
  have hj : Tendsto j atTop (𝓝 s) := tendsto_subtype_rng.mpr hf
  have hex (y : K) : ∃ b : Bare.BareExponents n, coord b = y.val.1 ∧
      y.val.2 ∈ fiber (cylOfExponents b.toGlobal) := by
    rcases y with ⟨w,hw⟩
    rcases hw with rfl | ⟨i,rfl⟩
    · exact ⟨e,rfl,(optimal e).1⟩
    · exact ⟨a i,rfl,hx i⟩
  choose D hD hsol using hex
  have hs : D s = e := coord_injective n (hD s)
  have hj' (i) : D (j i) = a i := coord_injective n (hD _)
  let p := fun i => cylOfExponents (D i).toGlobal
  let l := fun i => (n:ℝ) - (D i).α
  have pc : p = fun i : K => system n i.val.1 := by
    funext i; exact (system_coord (D i)).symm.trans (congrArg (system n) (hD i))
  have hl : Continuous l := by
    have he : l = fun i : K => (n:ℝ) - order n i.val.1 := by
      funext i
      rw [← hD i,order_coord]
    rw [he]
    unfold order
    fun_prop
  obtain ⟨hA,hB,hP,hQ,_⟩ := rates_analytic e
  have ht : Tendsto (fun i : K => i.val.1) (𝓝 s) (𝓝 (coord e)) :=
    (continuous_subtype_val.fst.tendsto s)
  have hk : PathKernels p s := by
    refine TailsAndChart.subcritical_path (l := l) s (fun i => (D i).A_pos)
      (fun i => (D i).B_pos) (fun i => ⟨(D i).P_pos,(D i).Q_pos,(D i).PQ_gt_one⟩)
      ?_ ?_ ?_ ?_ (fun i => (D i).lam_pos) (fun i => sub_lt_self _ (D i).hα_pos)
      hl (SecantSpectrum.standardPole_unit e.hn) (fun _ _ _ => rfl)
    all_goals rw [pc]
    · exact hA.continuousAt.tendsto.comp ht
    · exact hB.continuousAt.tendsto.comp ht
    · exact hP.continuousAt.tendsto.comp ht
    · exact hQ.continuousAt.tendsto.comp ht
  have hc : ContinuousAt (fun i : K => i.val.2) s := continuous_subtype_val.snd.continuousAt
  obtain ⟨hu,hv⟩ := TailsAndChart.fields_space.approx hc
  have h := TailsAndChart.inverse_continuous (U := fun i : K => fields i.val.2)
    (a := marks e) hk (by unfold p; rw [hs]; rfl) hsol hu hv
  have h' := h.tendsto.comp hj
  simp only [Function.comp_def,p,hj',hs] at h'
  exact h'

private lemma isolated_graph (e : Bare.BareExponents n) :
    ∀ᶠ y : Coordinates × Cyl in 𝓝 (coord e,profile e), ∀ b : Bare.BareExponents n,
      coord b = y.1 → y.2 ∈ fiber (cylOfExponents b.toGlobal) → y.2 = profile b := by
  by_contra h
  obtain ⟨y,hy,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  simp only [not_forall] at hbad
  choose a ha hx hne using hbad
  have ht : Tendsto (coord ∘ a) atTop (𝓝 (coord e)) := hy.fst_nhds.congr fun i => (ha i).symm
  let x := fun i => (y i).2
  let p := fun i => cylOfExponents (a i).toGlobal
  let X := fun i => inverseCoord (marks e) (p i) (fields (x i))
  have hX : Tendsto (fun i => (coord (a i),X i)) atTop (𝓝 (center e)) :=
    ht.prodMk_nhds (lift_sequence e a x hx ht hy.snd_nhds)
  have hY : Tendsto (fun i => (coord (a i),lifted e (a i))) atTop (𝓝 (center e)) :=
    ht.prodMk_nhds (lifted_limit ht)
  obtain ⟨g,_,_,_,hu⟩ := implicit_chart e (k := ∞) (by simp) (regular e).1
  obtain ⟨l,r,u,v,_⟩ := rates_analytic e
  have hm := TailsAndChart.compatible_near (p := system n)
    (show TailsAndChart.Compatible (marks e) (system n (coord e)) by
      rw [system_coord]; exact compatible e) l.continuousAt r.continuousAt
    u.continuousAt v.continuousAt
  obtain ⟨i,⟨hi,hj⟩,hc⟩ := (((hX.eventually hu).and (hY.eventually hu)).and
    (ht.eventually hm)).exists
  change TailsAndChart.Compatible (marks e) (system n (coord (a i))) at hc
  rw [system_coord] at hc
  obtain ⟨hr,hf⟩ := lift_at (a i) hc
  obtain ⟨k,j⟩ := Unconditional.cylOfExponents_kernels (a i).toGlobal
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := hx i
  obtain ⟨w,hw,_⟩ := TailsAndChart.physical_lift k j h₁ h₂ h₃ h₄ (a i).P_pos
    (a i).Q_pos (a i).PQ_gt_one hc he.1
  obtain ⟨hr',hf'⟩ := TailsAndChart.centered_lift (C := fun _ : ℝ => p i)
    (r := 0) (a := marks e) he ⟨w,hw⟩
  have h₅ : g (coord (a i)) = X i := by
    apply hi.mp
    simp only [equation,TailsAndChart.residual,TailsAndChart.normalized,
      TailsAndChart.phaseIntegrand,system_coord]
    exact hr'
  have h₆ : g (coord (a i)) = lifted e (a i) := by
    apply hj.mp
    simp only [equation,TailsAndChart.residual,TailsAndChart.normalized,
      TailsAndChart.phaseIntegrand,system_coord]
    exact hr
  apply hne i
  apply TailsAndChart.fields_space.inj
  exact hf'.symm.trans ((congrArg (TailsAndChart.forward (marks e) (p i))
    (h₅.symm.trans h₆)).trans hf)

private lemma smooth_profile (e : Bare.BareExponents n) {k : ℕ∞ω} (hk : k ≠ 0)
    (h : ContDiffAt ℝ k (equation e) (center e)) :
    ∃ H : Coordinates → Cyl, ContDiffAt ℝ k H (coord e) ∧
      ∀ᶠ y in 𝓝 (coord e), ∀ b : Bare.BareExponents n, coord b = y → H y = profile b := by
  obtain ⟨g,hg,hd,he⟩ := identified_chart e hk h
  obtain ⟨_,hr,h₁⟩ := raw_analytic (data e).1
  obtain ⟨_,hs,h₂⟩ := raw_analytic (data e).2
  obtain ⟨F,hF,hf⟩ := Family.weaken h₁ hr
  obtain ⟨G,hG,hg'⟩ := Family.weaken h₂ hs
  let z : Param → Z := fun y => (y,g y)
  have hbase : z (coord e) = center e := by unfold z; rw [hg]; rfl
  have hz : ContDiffAt ℝ k z (coord e) := contDiffAt_id.prodMk hd
  rw [← hbase] at hF hG hf hg'
  refine ⟨(fun y => (F (z y),G (z y))),((hF.prodMk hG).of_le le_top).comp _ hz,?_⟩
  filter_upwards [he,hz.continuousAt.eventually hf,hz.continuousAt.eventually hg']
    with y hy hu hv b hb
  have eq := (hy b hb).2.2.1
  rw [recon_eq] at eq
  apply TailsAndChart.fields_space.inj
  refine Eq.trans (b := (U e (z y),Vv e (z y))) ?_ eq
  exact Prod.ext (funext fun t => by simpa only [zero_mul,Real.exp_zero,one_mul] using! hu t)
    (funext fun t => by simpa only [zero_mul,Real.exp_zero,one_mul] using! hv t)
end Chart

/-- Proposition 8. Local uniqueness is among all nearby median-fixed
solutions in C₀², even when the weights approach zero. The profile itself
has a smooth extension, analytic off the four tail resonances. The last
clauses compute the phase derivative and exclude all pinned null directions. -/
theorem pure_prop_8_chart (e : BareExponents n) :
    ∃ d : X n, ‖d‖ = 1 ∧ ∀ x : Cyl, StableAt n d e x →
      let chart (k : ℕ∞ω) := ∃ H : Coordinates → Cyl,
        H (coordinates e) = x ∧ ContDiffAt ℝ k H (coordinates e) ∧
        (∀ᶠ y in 𝓝 (coordinates e), ∀ b : BareExponents n, coordinates b = y →
          StableAt n d b (H y)) ∧
        ∀ᶠ y : Coordinates × Cyl in 𝓝 (coordinates e,x), ∀ b : BareExponents n,
          coordinates b = y.1 → (PinnedAt n d b y.2 ↔ y.2 = H y.1)
      let A := e.a - e.β
      let B := e.b - e.γ
      let G := LagAt n d e
      chart ∞ ∧ (e.Q*B ≠ A → e.Q*A ≠ B → e.P*A ≠ B → e.P*B ≠ A → chart ω) ∧
      (e.P+1) * (∫ t, x.1 t ^ (e.P+1) * (Real.sign t * (deriv x.1 t / x.1 t))) =
        -2 * x.1 0 ^ (e.P+1) ∧
      ∀ f g : ℝ → ℝ, (Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) →
        (Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B) →
        (∀ t, x.1 t * f t = e.Q * ∫ w, G w * (x.2 (t-w) ^ e.Q * g (t-w))) →
        (∀ t, x.2 t * g t = e.P * ∫ w, G (-w) * (x.1 (t-w) ^ e.P * f (t-w))) →
        (∃ c : ℝ, ∀ t, f t = c * (deriv x.1 t / x.1 t)) ∧
        ((∫ t, x.1 t ^ (e.P+1) * (Real.sign t * f t)) = 0 → f = 0 ∧ g = 0) := by
  refine ⟨_,SecantSpectrum.standardPole_unit e.hn,?_⟩
  intro x hx; obtain rfl := (stable_iff e x).mp hx; intro chart A B G
  let E := toBare e
  have graph (k : ℕ∞ω) (hk : k ≠ 0)
      (h : ContDiffAt ℝ k (Thm6IFT.equation E) (Thm6IFT.center E)) : chart k := by
    obtain ⟨H,hH,he⟩ := smooth_profile E hk h
    refine ⟨H,he.self_of_nhds E rfl,hH,?_,?_⟩
    · filter_upwards [he] with y hy b hb
      exact (stable_iff _ _).mpr (hy (toBare b) hb)
    · have ht : Tendsto Prod.fst (𝓝 (coordinates e,Thm6IFT.profile E)) (𝓝 (coordinates e)) :=
        continuousAt_fst
      filter_upwards [isolated_graph E,ht.eventually he] with y hy hu b hb
      rw [hu (toBare b) hb]
      apply (pinned_iff b y.2).trans
      exact ⟨hy (toBare b) hb,fun h' => h' ▸ (Thm6IFT.optimal (toBare b)).1⟩
  let z := Thm6IFT.profile E
  obtain ⟨u,v,_⟩ := fiber_regular_and_energy E.toGlobal (Thm6IFT.optimal E).1
  have hd : (e.P+1) * (∫ t, z.1 t ^ (e.P+1) * (Real.sign t * (deriv z.1 t / z.1 t))) =
      -2 * z.1 0 ^ (e.P+1) := TailsAndChart.median_score u e.P_pos
  refine ⟨graph ∞ (by simp) (Thm6IFT.regular E).1,fun a b c d => graph ω (by simp)
    (Thm6IFT.regular_at E (.inl rfl) (fun _ => ⟨⟨a,b⟩,c,d⟩)).1,hd,?_⟩
  intro f g hf hg h₁ h₂
  have line := Thm6IFT.profile_simple E f g hf hg h₁ h₂
  refine ⟨line,fun h => ?_⟩
  obtain ⟨c,hc⟩ := line
  have hc' (t) : f t = c * (deriv z.1 t / z.1 t) := hc t
  have he : c * (-2 * z.1 0 ^ (e.P+1)) = 0 := by
    rw [← hd,mul_left_comm,← integral_const_mul]
    have hh : (∫ t, c * (z.1 t ^ (e.P+1) * (Real.sign t * (deriv z.1 t / z.1 t)))) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards with t
      rw [hc' t]
      rw [mul_left_comm c (z.1 t ^ (e.P+1)),mul_left_comm c (Real.sign t)]
    rw [hh,mul_zero]
  have h0 := (mul_eq_zero.mp he).resolve_right
    (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (u.pos 0) _).ne')
  have eq : f = 0 := funext fun t => (hc t).trans (by rw [h0,zero_mul]; rfl)
  refine ⟨eq,funext fun t => ?_⟩
  specialize h₂ t
  simp only [eq,Pi.zero_apply,mul_zero,integral_zero] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (v.pos t).ne'

/-! ## Kernel postulates and recursive audit of the ten public types -/
open Lean Meta in
set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let names := #[``pure_prop_1_sym, ``pure_lem_1_rad_comp, ``pure_prop_2_tails,
    ``pure_prop_3_reg_op, ``pure_lem_2_and_prop_4_hardy, ``pure_cor_1_rad_simp,
    ``pure_prop_5_angular, ``pure_lem_3_and_prop_6_pq_ge_1, ``pure_prop_7_morse_comp,
    ``pure_prop_8_chart]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.map₂ do
    if let .axiomInfo _ := ci then throwError "Local axiom {n}"
    if (`HlsLean.PaperProps1).isPrefixOf n && ci.isTheorem && !names.contains n then
      throwError "Unregistered public theorem {n}"
  let mut pending := #[]
  for n in names do
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless allowed.contains a do throwError "Forbidden axiom {a} in {n}"
    logInfo m!"{n}  {axs}"
    pending := pending ++ thm.type.getUsedConstants
  let mut visited : Std.HashSet Name := {}
  let mut dict : Nat := 0
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some i := env.getModuleIdxFor? n | throwError "Local or unresolved type reference {n}"
    let m := env.header.modules[i.toNat]!.module
    let some ci := env.find? n | throwError "Missing declaration {n}"
    pending := pending ++ ci.type.getUsedConstants
    if m == `HlsLean.PureBareDefinitions then
      dict := dict + 1
      if let some v := ci.value? (allowOpaque := true) then
        pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo ind =>
        pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
        for field in getStructureFields env n do
          let some proj := getProjFnForField? env n field | throwError "Missing field {field}"
          pending := pending.push proj
      | .ctorInfo ctor => pending := pending.push ctor.induct
      | .recInfo recInfo =>
        pending := pending ++ recInfo.all.toArray
        for rule in recInfo.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
    else unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m do
      throwError "Forbidden type dependency {n} from {m}"
  logInfo m!"PASS {names.size} theorems, {visited.size} symbols, {dict} dictionary symbols, 0 leaks, 0 local axioms"

end HlsLean.PaperProps1
