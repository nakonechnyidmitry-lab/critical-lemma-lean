import HlsLean.Foundations.PaperPropositionsPart1
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Lean.Util.CollectAxioms

/-! # Additional conclusions of §§2–4 on the physical and cylindrical spaces -/

noncomputable section
open MeasureTheory Set Filter Topology HlsLean.PureBare
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff
open Real (exp exp_pos)
namespace HlsLean.FinalPolishB
open PureBareCoreEquiv (toBare)
variable {n : ℕ}
set_option maxHeartbeats 1800000

/-! ## Lemma 3. Monotone weights on the open ray -/
set_option quotPrecheck false in local notation "InitialAvg" => (fun (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) =>
  (μ.real (Iio r))⁻¹ * ∫ x in Iio r, f x ∂μ)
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


open SecantSpectrum Secant
open Global (RadialData)
open private meas_anti kernel_pos_ae row_law normalized_swap normalized_triangles ground_pos
  from HlsLean.Foundations.SecantSpectrum

private lemma measured {T : RadialKernel} {W : Profile} (h : AntitoneOn W (Ioi 0)) :
    AEMeasurable W (base T) := by
  refine (meas_anti h).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact indicator_of_mem ht _

/-- Testing on every finite-measure set avoids any global Schur bound. -/
private lemma transpose_rows {T : RadialKernel} [SigmaFinite (base T)] (b : RadialBase T)
    {W V : Profile} (hw : AntitoneOn W (Ioi 0)) (hv : AntitoneOn V (Ioi 0))
    {J : Map T} (h : Riesz.Represents J (wk T W V)) :
    Riesz.Represents (J†) (wk T V W) := by
  intro g
  let μ := base T
  let F := fun p : ℝ × ℝ => wk T V W p.2 p.1 * g p.1
  have eq (x y : ℝ) : F (x,y) = wk T W V x y * g x := by
    unfold F wk
    rw [b.symm y x]
    ring
  have aux (s : Set ℝ) (hs : MeasurableSet s) (hf : μ s < ⊤) :
      Integrable F (μ.prod (μ.restrict s)) ∧
      (∫ y in s, (J†) g y ∂μ) = ∫ x, ∫ y in s, F (x,y) ∂μ ∂μ := by
    let f := indicatorConstLp 2 hs hf.ne (1:ℝ)
    have ef : ⇑f =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have row : ∀ᵐ x ∂μ, IntegrableOn (wk T W V x) s μ ∧
        J f x = ∫ y in s, wk T W V x y ∂μ := by
      filter_upwards [h f] with x hx
      have e : (fun y => wk T W V x y * f y) =ᵐ[μ] s.indicator (wk T W V x) := by
        filter_upwards [ef] with y hy
        by_cases hy' : y ∈ s <;> simp [hy,hy']
      exact ⟨(integrable_indicator_iff hs).mp (hx.1.congr e),
        hx.2.trans ((integral_congr_ae e).trans (integral_indicator hs))⟩
    constructor
    · have hm : AEMeasurable F (μ.prod (μ.restrict s)) :=
        (((measured (T := T) hv).restrict.comp_snd.sqrt.mul
          ((b.measurable.comp measurable_swap).aemeasurable.mul
            (measured (T := T) hw).comp_fst.sqrt)).mul
          ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).aemeasurable)
      apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
      constructor
      · filter_upwards [row] with x hx
        simp_rw [eq]
        exact hx.1.integrable.mul_const _
      · refine ((Lp.memLp (J f)).integrable_mul (Lp.memLp |g|)).congr ?_
        filter_upwards [row,Lp.coeFn_abs g,ae_restrict_mem measurableSet_Ioi] with x hx hg hpos
        change J f x * (|g| : Space T) x = _
        rw [hg,hx.2,← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (kernel_pos_ae b hpos)] with y hy
        rw [eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ wk T W V x y from
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hy.le (Real.sqrt_nonneg _)))]
    · rw [← L2.inner_indicatorConstLp_one hs hf.ne,ContinuousLinearMap.adjoint_inner_right,
        L2.inner_def]
      apply integral_congr_ae
      filter_upwards [row] with x hx
      rw [Real.inner_apply,hx.2,← integral_mul_const]
      simp_rw [eq]
  have hi : ∀ᵐ y ∂μ, Integrable (fun x => F (x,y)) μ :=
    ae_of_forall_measure_lt_top_ae_restrict _ fun s hs hf => (aux s hs hf).1.prod_left_ae
  have he : ⇑((J†) g) =ᵐ[μ] fun y => ∫ x, F (x,y) ∂μ :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ hf => integrableOn_Lp_of_measure_ne_top _ (by norm_num) hf.ne)
      (fun s hs hf => (aux s hs hf).1.integral_prod_right)
      (fun s hs hf => (aux s hs hf).2.trans (integral_integral_swap (aux s hs hf).1))
  exact hi.and he

/- The change of measure needs measurability only. All density identities
are on the restricted measure, including at jump discontinuities. -/
section Transport
variable {T : RadialKernel} {W V : Profile} {J : Map T}

private theorem groundFull (g : Ground T W) (r : RadialBase T)
    (hw : Decreasing W) (hc : AEMeasurable W (base T)) :
    ∀ a b : ℝ, 0 ≤ a → a < b → 0 < g.μ (Ioo a b) := by
  have hd : AEMeasurable (density W g.X) (base T) :=
    ((hc.sqrt.mul
      g.measurable.aemeasurable).pow_const 2).ennreal_ofReal
  have e : base T ≪ g.μ := by
    refine withDensity_absolutelyContinuous' hd ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos
      (mul_pos (Real.sqrt_pos.mpr (hw.1 x hx)) (g.pos x hx)))).ne'
  intro a b ha hb
  exact pos_iff_ne_zero.mpr fun h => (r.full a b ha hb).ne' (e h)

private theorem conjugated_repr (g : Ground T W) (k : Ground T V)
    (hw : Decreasing W) (hv : AEMeasurable V (base T))
    {s : ℝ} (hs : 0 < s) {J : Map T} (hj : Riesz.Represents J (wk T W V)) :
    Riesz.Represents (conjugated g k s J) (normalizedKernel g k s) := by
  have hd : AEMeasurable (density V k.X) (base T) :=
    ((hv.sqrt.mul
      k.measurable.aemeasurable).pow_const 2).ennreal_ofReal
  have ht : ∀ᵐ r ∂base T, density V k.X r < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  intro f
  apply Filter.Eventually.filter_mono g.ac.ae_le
  let F := conjugated g k s J f
  filter_upwards [hj (k.U f), g.mul F,
    Lp.coeFn_smul s (g.U F),
    ae_restrict_mem measurableSet_Ioi] with x hx hu hF hp
  have hX := g.pos x hp
  have hD := Real.sqrt_pos.mpr (hw.1 x hp)
  let a := s * root W g.X x
  have ha : 0 < a := mul_pos hs (mul_pos hD hX)
  let b (y : ℝ) := wk T W V x y * k.U f y
  let c (y : ℝ) := normalizedKernel g k s x y * f y
  have eq : (fun y => (density V k.X y).toReal • c y) =ᵐ[base T] fun y => a⁻¹ * b y := by
    filter_upwards [k.mul f, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hY := k.pos y hy'
    simp only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,c,b,a,
      wk,normalizedKernel,root,hy]
    field_simp
  constructor
  · exact (integrable_withDensity_iff_integrable_smul₀' hd ht).mpr
      ((hx.1.const_mul _).congr eq.symm)
  · change F x = ∫ y, c y ∂(base T).withDensity (density V k.X)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd ht,integral_congr_ae eq,
      integral_const_mul]
    change F x = a⁻¹ * ∫ y, wk T W V x y * k.U f y ∂base T
    rw [← hx.2, intertwine g k hs, map_smul]
    change F x = a⁻¹ * (s • g.U F : Space T) x
    rw [hF,Pi.smul_apply,smul_eq_mul,hu]
    unfold a root
    field_simp

private theorem top_row (p : PrincipalPair J W V) (hw : Decreasing W)
    (hv : AEMeasurable V (base T)) (hj : Riesz.Represents J (wk T W V)) :
    ∀ᵐ x ∂p.g.μ, Hardy.Marginal p.k.μ (normalizedKernel p.g p.k p.s x) := by
  let _ := p.g.prob
  let _ := p.k.prob
  apply row_law (conjugated_repr p.g p.k hw hv p.positive hj)
  change p.s⁻¹ • p.g.U.symm (J (p.k.U p.k.one)) = p.g.one
  rw [p.left,map_smul,p.g.U.symm_apply_apply,inv_smul_smul₀ p.positive.ne']

private def radial (d : RadialBase T) (p : PrincipalPair J W V)
    (hw : Decreasing W) (hv : Decreasing V)
    (cw : AEMeasurable W (base T)) (cv : AEMeasurable V (base T))
    (hc : IsCompactOperator J)
    (hj : Riesz.Represents J (wk T W V))
    (ht : Riesz.Represents (J†) (wk T V W)) : RadialData := by
  let _ := d.atom
  let _ := p.g.prob
  let _ := p.k.prob
  have hm : Measurable (Function.uncurry (normalizedKernel p.g p.k p.s)) :=
    d.measurable.div ((measurable_const.mul (p.g.measurable.comp measurable_fst)).mul
      (p.k.measurable.comp measurable_snd))
  have row := top_row p hw cv hj
  have col := top_row p.flip hv cw ht
  change ∀ᵐ y ∂p.k.μ, Hardy.Marginal p.g.μ (normalizedKernel p.k p.g p.s y) at col
  rw [normalized_swap d p] at col
  refine ⟨p.g.μ,p.k.μ,p.g.prob,p.k.prob,?_,?_,?_,?_,groundFull p.g d hw cw,groundFull p.k d hv cv,
    normalizedKernel p.g p.k p.s,⟨?_,row,col⟩,Or.inl (normalized_triangles d p),
    conjugated p.g p.k p.s J,hm,?_,conjugated_repr p.g p.k hw cv p.positive hj⟩
  · exact inferInstanceAs (NullSingletonClass ((base T).withDensity _))
  · exact inferInstanceAs (NullSingletonClass ((base T).withDensity _))
  · exact (ae_restrict_mem measurableSet_Ioi).filter_mono p.g.ac.ae_le
  · exact (ae_restrict_mem measurableSet_Ioi).filter_mono p.k.ac.ae_le
  · refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨row.mono fun _ h => h.1, (integrable_const (1:ℝ)).congr ?_⟩
    filter_upwards [row,ground_pos d p] with x hx hp
    refine hx.2.symm.trans (integral_congr_ae ?_)
    filter_upwards [hp] with y hy
    exact (Real.norm_of_nonneg hy.le).symm
  · exact ((hc.comp_clm (p.k.U : Riesz.L2 p.k.μ →L[ℝ] Space T)).clm_comp
      (p.g.U.symm : Space T →L[ℝ] Riesz.L2 p.g.μ)).smul p.s⁻¹

private theorem root_isometry (wc : WeightChange (base T)) {X : Profile}
    (hw : Decreasing W)
    (hm : Measurable X) (hp : Decreasing X) :
    ∃ U : Riesz.L2 (tilted T W X) ≃ₗᵢ[ℝ] Space T,
      ∀ f, ∀ᵐ t ∂base T, U f t = root W X t * f t := by
  let q (t : ℝ) := if 0 < t then root W X t ^ 2 else 1
  have hq : Measurable q := by
    rw [show q = (Ioi (0:ℝ)).piecewise (fun t => (Real.sqrt ((Ioi (0:ℝ)).indicator W t) * X t)^2)
        (fun _ => 1) by
      ext t
      by_cases h : 0 < t <;> simp [q,root,h]]
    exact Measurable.piecewise measurableSet_Ioi (((meas_anti hw.2).sqrt.mul hm).pow_const 2)
      measurable_const
  have pos (t : ℝ) : 0 < q t := by
    by_cases ht : 0 < t
    · simp only [q,ht,↓reduceIte]
      exact pow_pos (mul_pos (Real.sqrt_pos.mpr (hw.1 _ ht)) (hp.1 _ ht)) 2
    · simp [q,ht]
  have eq : tilted T W X = (base T).withDensity (fun t => ENNReal.ofReal (q t)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [density,q,show 0 < t from ht,↓reduceIte]
  rw [eq]
  obtain ⟨U,hU⟩ := wc q hq pos
  refine ⟨U,fun f => ?_⟩
  filter_upwards [hU f,ae_restrict_mem measurableSet_Ioi] with t he ht
  have hr : 0 < root W X t := mul_pos (Real.sqrt_pos.mpr (hw.1 _ ht)) (hp.1 _ ht)
  simp only [he,q,show 0 < t from ht,↓reduceIte,Real.sqrt_sq hr.le]

private theorem getGround {x : Space T} (hx : StrictPotential W x)
    (wc : WeightChange (base T)) (hw : Decreasing W) (cw : AEMeasurable W (base T))
    (hn : ‖x‖ = 1) : ∃ g : Ground T W, g.U g.one = x := by
  obtain ⟨X,hm,hp,hs,he⟩ := hx
  have hprob : IsProbabilityMeasure (tilted T W X) := by
    constructor
    rw [tilted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    have e : density W X =ᵐ[base T] fun r => ENNReal.ofReal (x r ^ 2) := by
      filter_upwards [he] with r hr
      rw [hr,density]
    rw [lintegral_congr_ae e,← ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp x).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),← Riesz.sq_norm,hn]
    simp
  obtain ⟨U,hU⟩ := root_isometry wc hw hm hp
  let g : Ground T W := ⟨X,hm,hp.1,hs,hprob,U,hU⟩
  have hac : base T ≪ tilted T W X := by
    refine withDensity_absolutelyContinuous'
      ((cw.sqrt.mul hm.aemeasurable
        |>.pow_const 2).ennreal_ofReal) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (pow_pos (mul_pos (Real.sqrt_pos.mpr (hw.1 _ hr)) (hp.1 _ hr)) 2)
  refine ⟨g,?_⟩
  apply Lp.ext
  filter_upwards [hU g.one,hac.ae_le (Riesz.unit_ae (μ := tilted T W X)),he] with t ht hu hx
  change g.one t = 1 at hu
  exact ht.trans (by rw [hu,mul_one,hx])

private def principal (wc : WeightChange (base T)) (d : RadialBase T)
    (hw : Decreasing W) (hv : Decreasing V)
    (cw : AEMeasurable W (base T)) (cv : AEMeasurable V (base T))
    (hc : IsCompactOperator J) (hj : Improves J W) (ht : Improves (J†) V)
    (seed : ∃ x : Space T, Ordered x ∧ x ≠ 0) : PrincipalPair J W V := by
  apply Classical.choice
  obtain ⟨s,x,y,hs,hx,hy,hx',hy',e,f⟩ := cone_pair d hw hv hc hj ht seed
  obtain ⟨g,hg⟩ := getGround hx' wc hw cw hx
  obtain ⟨k,hk⟩ := getGround hy' wc hv cv hy
  exact ⟨⟨g,k,s,hs,by rw [hk,hg,e],by rw [hk,hg,f]⟩⟩

private lemma ground_one {T : Secant.RadialKernel} {W : ℝ → ℝ}
    (g : Ground T W) (hw : Secant.Decreasing W) (cw : AEMeasurable W (base T)) :
    g.U g.one =ᵐ[base T] root W g.X := by
  have := g.prob
  have ha : base T ≪ g.μ := by
    refine withDensity_absolutelyContinuous'
      ((cw.sqrt.mul
        g.measurable.aemeasurable |>.pow_const 2).ennreal_ofReal) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos
      (mul_pos (Real.sqrt_pos.mpr (hw.1 x hx)) (g.pos x hx)))).ne'
  filter_upwards [g.mul g.one,ha.ae_le (Riesz.unit_ae (μ := g.μ))] with t ht hu
  change g.one t = 1 at hu
  exact ht.trans (by rw [hu,mul_one])

private lemma weighted_levels {T : Secant.RadialKernel} (b : RadialBase T)
    {W V : ℝ → ℝ} (hw : Secant.Decreasing W) (hv : Secant.Decreasing V)
    (cw : AEMeasurable W (base T)) (cv : AEMeasurable V (base T))
    {J : Map T} (hc : IsCompactOperator J) (hj : Riesz.Represents J (wk T W V))
    (ht : Riesz.Represents (J†) (wk T V W))
    (p : PrincipalPair J W V) :
    (J.singularValue 2 : ℝ) < J.singularValue 1 ∧ (J.singularValue 1 : ℝ) < J.singularValue 0 ∧
    ‖J‖ = p.s ∧ SecondAverage (base T) W p.g.X (p.g.U p.g.one) J := by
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
    rfl,?_⟩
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

end Transport

/-- Positivity is on the open ray. Antitonicity supplies both local bounds
and measurability. The transpose formula needs no positivity assumption.
The zero operator shows why a strict gap cannot hold for arbitrary
nonnegative weights. Only the forward representation is assumed. -/
theorem pure_lem_3_general_monotone_weights (e : BareExponents n) :
    e.α ≤ 2 → ∃ d : X n, ‖d‖ = 1 ∧
      let μ := RadiusMeasure n
      let K (r s : ℝ) := ∫ y : Metric.sphere (0 : X n) 1,
        ‖r • d - s • (y : X n)‖ ^ (-e.lam) ∂(volume : Measure (X n)).toSphere
      let rep (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (W V : ℝ → ℝ) :=
        ∀ f : Lp ℝ 2 μ, ∀ᵐ r ∂μ,
          let L := fun s => Real.sqrt (W r) * (K r s * Real.sqrt (V s)) * f s
          Integrable L μ ∧ J f r = ∫ s, L s ∂μ
      let wt (W : ℝ → ℝ) :=
        ((∀ r, 0 < r → 0 < W r) ∧ AntitoneOn W (Ioi 0))
      let Z : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := 0
      (IsCompactOperator Z ∧ rep Z 0 0 ∧ ¬ (Levels μ Z 1 : ℝ) < Levels μ Z 0) ∧
      (∀ (W V : ℝ → ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        AntitoneOn W (Ioi 0) → AntitoneOn V (Ioi 0) → rep J W V → rep (J†) V W) ∧
      ∀ (W V : ℝ → ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        wt W → wt V → IsCompactOperator J → rep J W V → rep (J†) V W ∧
        (Levels μ J 2 : ℝ) < Levels μ J 1 ∧ (Levels μ J 1 : ℝ) < Levels μ J 0 ∧
        ∃ (X₀ Y₀ : ℝ → ℝ) (f g : Lp ℝ 2 μ),
          StrictAntiOn X₀ (Ioi 0) ∧ StrictAntiOn Y₀ (Ioi 0) ∧
          (∀ t, 0 < t → 0 < X₀ t ∧ 0 < Y₀ t) ∧
          (∀ᵐ t ∂μ, f t = Real.sqrt (W t) * X₀ t) ∧
          (∀ᵐ t ∂μ, g t = Real.sqrt (V t) * Y₀ t) ∧
          ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ J g = ‖J‖ • f ∧ (J†) f = ‖J‖ • g ∧
          SecondAverage μ W X₀ f J ∧ SecondAverage μ V Y₀ g (J†) := by
  intro ho
  let E := Unconditional.pathExponents (toBare e).toGlobal 0
  obtain ⟨hp,hq⟩ := Unconditional.pathExponents_zero_ge_one (toBare e).toGlobal
  let R := SecantSpectrum.standardData E hp hq ho
  obtain ⟨x,hx,_⟩ := Unconditional.exists_extremal_fiber E
  rw [Unconditional.fiber_cylOfExponents_eq_standardData E hp hq ho,
    ChartEstimates.standard_fiber E hp hq ho] at hx
  obtain ⟨z,_⟩ := hx
  refine ⟨_,SecantSpectrum.standardPole_unit e.hn,?_⟩
  intro μ K rep wt Z
  let b := R.radialBase
  let r := (R.physicalData z).rays
  let : SigmaFinite (base (standardParameters E hp hq).T) := inferInstanceAs (SigmaFinite (RadiusMeasure n))
  refine ⟨⟨isCompactOperator_zero,?_,?_⟩,?_,?_⟩
  · intro f
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp only [Pi.zero_apply,Real.sqrt_zero,zero_mul,integral_zero]
    exact ⟨integrable_zero ℝ ℝ μ,hx⟩
  · change ¬ (Z.singularValue 1 : ℝ) < Z.singularValue 0
    rw [ContinuousLinearMap.singularValue_zero,coe_nnnorm,show ‖Z‖ = 0 from norm_zero]
    exact not_lt.mpr (NNReal.coe_nonneg _)
  · intro W V J hw hv hj
    exact transpose_rows b hw hv (J := J) hj
  intro W V J hw hv hc hj
  have ht := transpose_rows b hw.2 hv.2 (J := J) hj
  have cw := measured (T := (standardKernel E)) hw.2
  have cv := measured (T := (standardKernel E)) hv.2
  let p := principal (weightChange _) b hw hv cw cv hc
    (improves_riesz b r hw hv hj) (improves_riesz b r hv hw ht)
    (ordered_seed b (R.regular z))
  obtain ⟨h₂,h₁,hn,hl⟩ := weighted_levels b hw hv cw cv hc hj ht p
  have hr := (weighted_levels b hv hw cv cw (Scout3HS.isCompactOperator_adjoint J hc)
    ht (by change rep ((J†)†) W V; rw [ContinuousLinearMap.adjoint_adjoint]; exact hj) p.flip).2.2.2
  refine ⟨ht,h₂,h₁,p.g.X,p.k.X,p.g.U p.g.one,p.k.U p.k.one,p.g.strict,p.k.strict,
    fun t h => ⟨p.g.pos t h,p.k.pos t h⟩,ground_one p.g hw cw,ground_one p.k hv cv,
    ?_,?_,hn.symm ▸ p.left,hn.symm ▸ p.right,hl,hr⟩
  · have := p.g.prob; exact (p.g.U.norm_map _).trans (unit_norm _)
  · have := p.k.prob; exact (p.k.U.norm_map _).trans (unit_norm _)

end Weighted

/-! ## Proposition 2. Compactness of the closure follows from the two rows. -/
set_option quotPrecheck false in local notation "LagAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : ℝ) =>
  exp (-(e.b-e.γ) * max z 0 - (e.a-e.β) * max (-z) 0) *
    ∫ y : Metric.sphere (0 : X m) 1, ‖d - exp (-|z|) • (y : X m)‖ ^ (-e.lam)
      ∂(volume : Measure (X m)).toSphere)
set_option quotPrecheck false in local notation "SolvesAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  (∀ t, 0 < z.1 t) ∧ (∀ t, 0 < z.2 t) ∧
  (∀ t, z.1 t = ∫ w, LagAt m d e w * z.2 (t-w) ^ e.Q) ∧
  (∀ t, z.2 t = ∫ w, LagAt m d e w * z.1 (t+w) ^ e.P))

private theorem rates {I : Type*} [TopologicalSpace I] (e : I → BareExponents n)
    (h : Continuous (coordinates ∘ e)) :
    Continuous (fun i => (e i).a - (e i).β) ∧ Continuous (fun i => (e i).b - (e i).γ) ∧
    Continuous (fun i => (e i).P) ∧ Continuous (fun i => (e i).Q) ∧
    Continuous (fun i => (e i).lam) := by
  let p := fun i => Unconditional.cylOfExponents (toBare (e i)).toGlobal
  have pc : p = Thm6IFT.system n ∘ coordinates ∘ e :=
    funext fun i => (Thm6IFT.system_coord (toBare (e i))).symm
  have aux (i : I) := Thm6IFT.rates_analytic (toBare (e i))
  change Continuous (fun i => (p i).A) ∧ Continuous (fun i => (p i).B) ∧
    Continuous (fun i => (p i).P) ∧ Continuous (fun i => (p i).Q) ∧ _
  rw [pc]
  refine ⟨continuous_iff_continuousAt.mpr fun i => (aux i).1.continuousAt.tendsto.comp (h.tendsto i),
    continuous_iff_continuousAt.mpr fun i => (aux i).2.1.continuousAt.tendsto.comp (h.tendsto i),
    continuous_iff_continuousAt.mpr fun i => (aux i).2.2.1.continuousAt.tendsto.comp (h.tendsto i),
    continuous_iff_continuousAt.mpr fun i => (aux i).2.2.2.1.continuousAt.tendsto.comp (h.tendsto i),?_⟩
  simp_rw [BareExponents.lam,← orderAt_coordinates]
  exact continuous_const.sub ((show Continuous (orderAt n) by unfold orderAt; fun_prop).comp h)

section Tails
open TailsAndChart (conv convRev convRev_eq rev LagLimit power PathKernels Cylinder)
open private moving_lag from HlsLean.Foundations.TailsAndChart
open private shift_estimate from HlsLean.Foundations.Theorem3iiStripCompletion

variable {I : Type*} [TopologicalSpace I] {G : I → ℝ → ℝ} {m : I → ℝ}

private lemma lagModulus [CompactSpace I] (ig : ∀ i, Integrable (G i))
    (hg : ∀ i, Tendsto (fun j => ∫ t, ‖G i t - G j t‖) (𝓝 i) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ i t, |t| < δ → (∫ z, ‖G i (z+t) - G i z‖) < ε := by
  let R := fun S : Set I => ∃ δ > 0, ∀ i ∈ S, ∀ t, |t| < δ → (∫ z, ‖G i (z+t) - G i z‖) < ε
  suffices R univ by simpa [R] using this
  apply isCompact_univ.induction_on (p := R)
  · exact ⟨1,one_pos,fun _ h => h.elim⟩
  · rintro s t h ⟨d,p,b⟩
    exact ⟨d,p,fun i hi => b i (h hi)⟩
  · rintro s t ⟨d,p,b⟩ ⟨d',p',b'⟩
    refine ⟨min d d',lt_min p p',fun i hi t ht => ?_⟩
    exact hi.elim (fun h => b i h t (lt_min_iff.mp ht).1) (fun h => b' i h t (lt_min_iff.mp ht).2)
  · intro i _
    have hp : 0 < ε / 3 := by positivity
    obtain ⟨d,p,b⟩ := Metric.eventually_nhds_iff.mp
      ((MovingPlanes.translate_kernel (ig i)).eventually (gt_mem_nhds hp))
    refine ⟨_,mem_nhdsWithin_of_mem_nhds ((hg i).eventually (gt_mem_nhds hp)),d,p,?_⟩
    intro j hj t ht
    change (∫ z, ‖G i z - G j z‖) < ε/3 at hj
    have hb : (∫ z, ‖G i (z+t) - G i z‖) < ε/3 :=
      b (y := t) (by simpa [Real.dist_eq] using ht)
    have h := shift_estimate (ig j) (ig i) t
    simp_rw [norm_sub_rev (G j _) (G i _)] at h
    linarith

private lemma rowRegular [CompactSpace I] (ig : ∀ i, Integrable (G i))
    (hg : ∀ i, Tendsto (fun j => ∫ t, ‖G i t - G j t‖) (𝓝 i) (𝓝 0))
    (cm : Continuous m) (pm : ∀ i, 0 < m i) {M : ℝ} (hm : 1 ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ i (u v : C₀(ℝ,ℝ)), (∀ t, 0 < v t) → ‖v‖ ≤ M →
      (∀ t, u t = conv (G i) (power (m i) v) t) →
      ∀ x y, |x-y| < δ → |u x - u y| < ε := by
  have pM := zero_lt_one.trans_le hm
  obtain ⟨A,hA⟩ := (isCompact_range cm).bddAbove
  have pa := Real.rpow_pos_of_pos pM A
  obtain ⟨δ,p,h⟩ := lagModulus ig hg (div_pos he pa)
  refine ⟨δ,p,fun i u v pv b eq x y xy => ?_⟩
  have bound (t : ℝ) : |v t ^ m i| ≤ M ^ A := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (pv t) _)]
    exact (Real.rpow_le_rpow (pv t).le ((le_abs_self _).trans
      ((v.toBCF.norm_coe_le_norm t).trans b)) (pm i).le).trans
        (Real.rpow_le_rpow_of_exponent_le hm (hA (mem_range_self i)))
  have r (t : ℝ) : u t = ∫ s, G i (t-s) * v s ^ m i := by
    rw [eq,conv,← integral_sub_left_eq_self (fun s => G i (t-s) * v s ^ m i) volume t]
    simp only [sub_sub_cancel,power]
  refine (MorseCompactness.convolution_diff_le pa.le (ig i)
    (v.continuous.measurable.pow_const _).aestronglyMeasurable bound r x y).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ pa).mp (h i _ xy)

private lemma closedRow {i : I} {a : ℕ → I} (ha : Tendsto a atTop (𝓝 i))
    (ig : ∀ j, Integrable (G j)) (pg : ∀ᵐ t, 0 < G i t)
    (hg : Tendsto (fun j => ∫ t, ‖G i t - G j t‖) (𝓝 i) (𝓝 0))
    (cm : Continuous m) (pm : ∀ j, 0 < m j) {M : ℝ} (hm : 1 ≤ M)
    {u v : ℕ → C₀(ℝ,ℝ)} {U V : C₀(ℝ,ℝ)} (hu : Tendsto u atTop (𝓝 U))
    (hv : Tendsto v atTop (𝓝 V)) (pv : ∀ k t, 0 < v k t) (bv : ∀ k, ‖v k‖ ≤ M)
    {r : ℝ} (pr : 0 < r) (lv : ∀ k, r ≤ v k 0)
    (eq : ∀ k t, u k t = conv (G (a k)) (power (m (a k)) (v k)) t) :
    (∀ t, 0 < U t) ∧ ∀ t, U t = conv (G i) (power (m i) V) t := by
  have l := ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hv
  have nn (t) : 0 ≤ V t := ge_of_tendsto (l.tendsto_at t) (Eventually.of_forall fun k => (pv k t).le)
  have p : 0 < V 0 := pr.trans_le (ge_of_tendsto (l.tendsto_at _) (Eventually.of_forall lv))
  have e (t) : U t = conv (G i) (power (m i) V) t := by
    have h := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at t
    simp_rw [eq] at h
    refine tendsto_nhds_unique h (moving_lag (K' := G ∘ a)
      (f := fun k y => v k (t-y) ^ m (a k)) (g := fun y => V (t-y) ^ m i) (B := M ^ (m i + 1))
      (ig i) (fun k => ig (a k)) (hg.comp ha) ?_ ?_ ?_)
    · intro k
      exact ((v k).continuous.comp (continuous_const.sub continuous_id)).rpow_const
        (fun y => Or.inl (pv k _).ne')
    · filter_upwards [((cm.tendsto _).comp ha).eventually (gt_mem_nhds (lt_add_one _))] with k hk y
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (pv k _) _).le]
      exact (Real.rpow_le_rpow (pv k _).le ((le_abs_self _).trans
        (((v k).toBCF.norm_coe_le_norm _).trans (bv k))) (pm _).le).trans
          (Real.rpow_le_rpow_of_exponent_le hm hk.le)
    · intro y
      exact (l.tendsto_at _).rpow ((cm.tendsto _).comp ha) (Or.inr (pm _))
  refine ⟨fun t => ?_,e⟩
  rw [e,conv]
  have hcont : Continuous (fun y => V (t-y) ^ m i) :=
    (V.continuous.comp (continuous_const.sub continuous_id)).rpow_const (fun _ => Or.inr (pm i).le)
  have hint : Integrable (fun y => G i y * V (t-y) ^ m i) :=
    (ig i).mul_bdd hcont.aestronglyMeasurable (c := ‖V‖ ^ m i) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (nn _) _)]
      exact Real.rpow_le_rpow (nn _) ((le_abs_self _).trans (V.toBCF.norm_coe_le_norm _)) (pm i).le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae
    (pg.mono fun y h => mul_nonneg h.le (Real.rpow_nonneg (nn _) _))) ?_
  intro hz
  have z := (integral_eq_zero_iff_of_nonneg_ae
    (pg.mono fun y h => mul_nonneg h.le (Real.rpow_nonneg (nn (t-y)) (m i))) hint).mp hz.symm
  have he : (fun y => V (t-y) ^ m i) =ᵐ[volume] 0 := by
    filter_upwards [pg,z] with y hy hy'
    exact (mul_eq_zero.mp hy').resolve_left hy.ne'
  have h0 := congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).mp he) t
  exact (Real.rpow_pos_of_pos p (m i)).ne' (by simpa only [sub_self] using! h0)

private theorem compactFamily {I : Type*} [MetricSpace I] [CompactSpace I]
    (d : X n) (hd : ‖d‖ = 1) (e : I → BareExponents n)
    (h : Continuous (coordinates ∘ e)) (F : Set (I × Cyl))
    (sol : ∀ x ∈ F, SolvesAt n d (e x.1) x.2)
    {M r : ℝ} (hm : 1 ≤ M) (pr : 0 < r)
    (bd : ∀ x ∈ F, ‖x.2.1‖ ≤ M ∧ ‖x.2.2‖ ≤ M)
    (lo : ∀ x ∈ F, r ≤ x.2.1 0 ∧ r ≤ x.2.2 0)
    (van : ∀ ε > 0, ∃ R > 0, ∀ x ∈ F, ∀ t : ℝ, R ≤ |t| → |x.2.1 t| ≤ ε ∧ |x.2.2 t| ≤ ε) :
    IsCompact (closure F) ∧ ∀ x ∈ closure F, SolvesAt n d (e x.1) x.2 := by
  obtain ⟨ha,hb,hp,hq,hl⟩ := rates e h
  let p : I → Cylinder := fun i =>
    ⟨(e i).a-(e i).β,(e i).b-(e i).γ,(e i).P,(e i).Q,LagAt n d (e i)⟩
  have path := fun s => TailsAndChart.subcritical_path (p := p) (l := fun i => (e i).lam) s
    (fun i => (e i).A_pos) (fun i => (e i).B_pos)
    (fun i => ⟨(e i).P_pos,(e i).Q_pos,(e i).PQ_gt_one⟩) ha.continuousAt hb.continuousAt
    hp.continuousAt hq.continuousAt (fun i => (e i).lam_pos)
    (fun i => sub_lt_self _ (e i).hα_pos) hl hd (fun _ _ _ => rfl)
  let G i := (p i).G
  let H i := rev (G i)
  have ig (i) : Integrable (G i) := by
    obtain ⟨_,g,_⟩ := (path i).kernels i
    exact g.integrable
  have l (i) : Tendsto (fun j => ∫ t, ‖G i t - G j t‖) (𝓝 i) (𝓝 0) ∧
      Tendsto (fun j => ∫ t, ‖H i t - H j t‖) (𝓝 i) (𝓝 0) := by
    obtain ⟨_,g,k⟩ := (path i).common
    exact ⟨g.ordinary,k.ordinary⟩
  have right (x) (hx : x ∈ F) (t) :
      x.2.2 t = conv (H x.1) (power (e x.1).P x.2.1) t := by
    rw [show H x.1 = rev (G x.1) from rfl,← convRev_eq]
    exact (sol x hx).2.2.2 t
  constructor
  · have hc : IsCompact (closure (Prod.snd '' F)) := by
      apply MorseCompactness.isCompact_closure_zeroAtInfty_prod
      · exact ⟨M,by rintro _ ⟨x,hx,rfl⟩; exact bd x hx⟩
      · intro ε he
        obtain ⟨a,pa,aa⟩ := rowRegular ig (fun i => (l i).1) hq (fun i => (e i).Q_pos) hm he
        obtain ⟨b,pb,bb⟩ := rowRegular (G := H) (fun i => (ig i).comp_neg) (fun i => (l i).2)
          hp (fun i => (e i).P_pos) hm he
        refine ⟨min a b,lt_min pa pb,?_⟩
        rintro _ ⟨x,hx,rfl⟩ t s hts
        exact ⟨aa x.1 x.2.1 x.2.2 (sol x hx).2.1 (bd x hx).2 (sol x hx).2.2.1 t s
          (lt_min_iff.mp hts).1,bb x.1 x.2.2 x.2.1 (sol x hx).1 (bd x hx).1 (right x hx)
          t s (lt_min_iff.mp hts).2⟩
      · intro ε he
        obtain ⟨R,hR,b⟩ := van ε he
        exact ⟨R,hR,by rintro _ ⟨x,hx,rfl⟩; exact b x hx⟩
    exact (isCompact_univ.prod hc).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => ⟨mem_univ _,subset_closure ⟨x,hx,rfl⟩⟩)
        (isClosed_univ.prod isClosed_closure))
  · intro y hy
    obtain ⟨a,mem,lim⟩ := mem_closure_iff_seq_limit.mp hy
    obtain ⟨mass,g,k⟩ := (path y.1).kernels y.1
    have u := closedRow (a := Prod.fst ∘ a) (i := y.1) lim.fst_nhds ig (g.pos_ae k)
      (l _).1 hq (fun i => (e i).Q_pos) hm (u := fun j => (a j).2.1)
      (v := fun j => (a j).2.2) lim.snd_nhds.fst_nhds lim.snd_nhds.snd_nhds
      (fun j => (sol _ (mem j)).2.1) (fun j => (bd _ (mem j)).2) pr (fun j => (lo _ (mem j)).2)
      (fun j => (sol _ (mem j)).2.2.1)
    have gr : TailsAndChart.Kernel (p y.1).B mass (rev (H y.1)) := by
      rw [show rev (H y.1) = (p y.1).G by ext; simp [H,G,rev]]; exact g
    have v := closedRow (G := H) (a := Prod.fst ∘ a) (i := y.1) lim.fst_nhds
      (fun i => (ig i).comp_neg) (k.pos_ae gr) (l _).2 hp (fun i => (e i).P_pos) hm
      (u := fun j => (a j).2.2) (v := fun j => (a j).2.1)
      lim.snd_nhds.snd_nhds lim.snd_nhds.fst_nhds (fun j => (sol _ (mem j)).1)
      (fun j => (bd _ (mem j)).1) pr (fun j => (lo _ (mem j)).1) (fun j => right _ (mem j))
    refine ⟨u.1,v.1,u.2,fun t => ?_⟩
    exact (v.2 t).trans (congrFun (convRev_eq _ _).symm t)

end Tails

/-- The compact set parametrizes exponents alone. The family may have
arbitrary fibers and need not be closed. A lower bound at zero suffices. -/
theorem pure_prop_2_tails_uniform (d : X n) (hd : ‖d‖ = 1)
    (K : Set (coordinateDomain n)) (hk : IsCompact K)
    (F : Set (K × Cyl)) (M r : ℝ) (pr : 0 < r) :
    let e := fun i : F => (coordinateEquiv n).symm i.val.1.val
    let z := fun i : F => i.val.2
    (∀ i, SolvesAt n d (e i) (z i)) →
    (∀ i, ‖(z i).1‖ ≤ M ∧ ‖(z i).2‖ ≤ M) →
    (∀ i, r ≤ (z i).1 0 ∧ r ≤ (z i).2 0) →
    (∀ ε > 0, ∃ R > 0, ∀ i t, R ≤ |t| → |(z i).1 t| ≤ ε ∧ |(z i).2 t| ≤ ε) →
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
  intro e z hs b h0 v tail both tilt exactEnd oriented rev
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let E := fun i : K => (coordinateEquiv n).symm i.val
  have hE : Continuous (coordinates ∘ E) := by
    have eq : coordinates ∘ E = fun i : K => i.val.val :=
      funext fun i => congrArg Subtype.val ((coordinateEquiv n).apply_symm_apply i.val)
    rw [eq]
    exact continuous_subtype_val.subtype_val
  obtain ⟨hc,sol⟩ := compactFamily d hd E hE F (fun x hx => hs ⟨x,hx⟩)
    (le_max_left 1 M) pr (fun x hx => ⟨(b ⟨x,hx⟩).1.trans (le_max_right _ _),
      (b ⟨x,hx⟩).2.trans (le_max_right _ _)⟩) (fun x hx => h0 ⟨x,hx⟩) (by
      intro ε he
      obtain ⟨R,p,h⟩ := v ε he
      exact ⟨R,p,fun x hx => h ⟨x,hx⟩⟩)
  have : CompactSpace (closure F) := isCompact_iff_compactSpace.mp hc
  let a := fun i : closure F => E i.val.1
  obtain ⟨ha,hb,hp,hq,hl⟩ := rates a (hE.comp continuous_subtype_val.fst)
  obtain ⟨ex,⟨c,pc,C,pC,h⟩,sand⟩ := PaperProps1.pure_prop_2_tails d hd a
    (fun i => i.val.2) ha hb hp hq hl continuous_subtype_val.snd (fun i => sol _ i.property)
  let j := fun i : F => (⟨i.val,subset_closure i.property⟩ : closure F)
  exact ⟨fun i => ex (j i),⟨c,pc,C,pC,fun i => h (j i)⟩,sand⟩


/-! ## Proposition 5. Comparison on the odd spaces and the higher modes -/
section Angular
open OddReflection UnweightedCentering
open private integral_half_of_even integral_odd_fold from HlsLean.Foundations.UnweightedCentering
open private compactFull rightTranslation from HlsLean.Foundations.Theorem2FullSpectrum
variable {E : Global.Exponents n} (S : CenteredSolution E)

private lemma foldOrder {μ ν : Measure (X n)} [NullSingletonClass ν] {d : X n}
    (mp : MeasurePreserving (σ d) ν ν) (nul : ν {x | ⟪d,x⟫_ℝ = 0} = 0)
    {C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {K : X n → X n → ℝ}
    (r : Compactness.RepresentsGen C K)
    (pos : ∀ x ∈ half d, ∀ y ∈ half d, x ≠ y → K x (σ d y) ≤ K x y)
    {u v : Lp ℝ 2 ν} (hu : ∀ᵐ y ∂ν, u (σ d y) = -u y)
    (hv : ∀ᵐ y ∂ν, v (σ d y) = -v y)
    (le : ∀ᵐ y ∂ν.restrict (half d), |u y| ≤ v y) :
    ∀ᵐ x ∂μ.restrict (half d), |C u x| ≤ C v x := by
  filter_upwards [ae_restrict_mem (half_measurable d),ae_restrict_of_ae (r u),
    ae_restrict_of_ae (r v)] with x hx a b
  let k := fun y => K x y - K x (σ d y)
  have int (f : Lp ℝ 2 ν) (o : ∀ᵐ y ∂ν, f (σ d y) = -f y)
      (i : Integrable (fun y => K x y * f y) ν) :
      Integrable (fun y => k y * f y) (ν.restrict (half d)) := by
    apply Integrable.integrableOn
    refine (i.add (mp.integrable_comp_of_integrable i)).congr ?_
    filter_upwards [o] with y hy
    simp only [Pi.add_apply,Function.comp_apply,hy,k,add_mul,mul_neg,neg_mul,sub_eq_add_neg]
  rw [a.2,b.2,integral_odd_fold mp nul a.1 hu,integral_odd_fold mp nul b.1 hv]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (int u hu a.1).abs (int v hv b.1) ?_)
  filter_upwards [le,ae_restrict_mem (half_measurable d),ae_restrict_of_ae (ν.ae_ne x)]
    with y hy h hyx
  have p : 0 ≤ k y := sub_nonneg.mpr (pos x hx y h hyx.symm)
  rw [abs_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left hy p

private lemma chamberMono (d x : X n) (hx : x ∈ half d) (y : X n) (hy : y ∈ half d)
    (hne : x ≠ y) : S.fullKernel x (σ d y) ≤ S.fullKernel x y := by
  have a : x ≠ 0 := by intro h; simp [half,h] at hx
  have b : y ≠ 0 := by intro h; simp [half,h] at hy
  rw [← sub_nonneg,← S.conditional_eq_sub_fullKernel a b]
  exact (conditional_pos hx hy hne S.l_pos S.mass_pos (S.regU.pos x a) (S.regV.pos y b)).le

private lemma oddU {d : X n} {v : Lp ℝ 2 S.probU} (h : S.reflectIso d v = -v) :
    ∀ᵐ x ∂S.probU, v (σ d x) = -v x := by
  filter_upwards [S.reflectIso_ae d v,Lp.coeFn_neg v] with x a b
  rw [h] at a
  exact a.symm.trans b

private lemma oddD {d : X n} {v : Lp ℝ 2 S.probU} (h : S.reflectIso d v = -v) :
    ∀ᵐ x ∂S.probV, (S.fullOp†) v (σ d x) = -((S.fullOp†) v x) := by
  filter_upwards [S.reflectIsoV_ae d ((S.fullOp†) v),Lp.coeFn_neg ((S.fullOp†) v)] with x a b
  rw [S.reflectIsoV_fullOp_adj,h,map_neg] at a
  exact a.symm.trans b

/-- Compare an odd eigenvector to the odd extension of its absolute
value on the chamber, and test against the positive translation mode. -/
private lemma oddEigen (hb : E.β = 0) (hg : E.γ = 0) {d : X n} (hd : d ≠ 0)
    {v : Lp ℝ 2 S.probU} (hv : S.reflectIso d v = -v) (nv : v ≠ 0)
    {s : ℝ} (he : S.fullOp ((S.fullOp†) v) = s • v) : E.P * E.Q * s ≤ 1 := by
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  let f := fun x => Real.sign ⟪d,x⟫_ℝ * |v x|
  have mf : MemLp f 2 S.probU := by
    refine (Lp.memLp v).mono ?_ (ae_of_all _ fun x => ?_)
    · have ms : Measurable Real.sign := by
        unfold Real.sign
        exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
      exact ((ms.comp (show Continuous (fun x => ⟪d,x⟫_ℝ) by fun_prop).measurable).mul
        (Lp.stronglyMeasurable v).measurable.norm).aestronglyMeasurable
    · simp only [f,Real.norm_eq_abs,abs_mul,abs_abs]
      apply mul_le_of_le_one_left (abs_nonneg _)
      rcases Real.sign_apply_eq ⟪d,x⟫_ℝ with h|h|h <;> simp [h]
  let w := mf.toLp f
  have hw : S.reflectIso d w = -w := by
    apply Lp.ext
    filter_upwards [S.reflectIso_ae d w,Lp.coeFn_neg w,mf.coeFn_toLp,
      (S.mp_reflectU d).quasiMeasurePreserving.ae mf.coeFn_toLp,oddU S hv] with x a b c j k
    change w x = f x at c
    change w (σ d x) = f (σ d x) at j
    rw [a,b,Pi.neg_apply,c,j]
    simp only [f,reflect_coord,Real.sign_neg,k,abs_neg,neg_mul]
  let μ := S.probU.restrict (half d)
  have fw : ∀ᵐ x ∂μ, w x = |v x| := by
    filter_upwards [ae_restrict_mem (half_measurable d),ae_restrict_of_ae mf.coeFn_toLp] with x hx h
    exact h.trans (by simp [f,Real.sign_of_pos (show 0 < ⟪d,x⟫_ℝ from hx)])
  have b := foldOrder (S.mp_reflectU d) (S.probU_hyperplane_zero hd)
    S.fullOp_adj_represents (by
      intro x hx y hy hne
      simp only [Function.swap,← S.fullKernel_swap]
      exact chamberMono S.swap d x hx y hy hne)
    (oddU S hv) (oddU S hw) (fw.mono fun _ h => h.ge)
  have a := foldOrder (S.mp_reflectV d) (S.probV_hyperplane_zero hd)
    S.fullOp_represents (chamberMono S d) (oddD S hv) (oddD S hw) b
  let t := S.transLinear hb hg d
  let z := S.fullOp ((S.fullOp†) w)
  have tp : ∀ᵐ x ∂μ, 0 < t x := by
    filter_upwards [ae_restrict_mem (half_measurable d),
      ae_restrict_of_ae (S.transMode_ae hb hg d)] with x hx h
    exact (S.score_identity_left hx).1.trans_eq h.symm
  have pair (u : Lp ℝ 2 S.probU) (o : S.reflectIso d u = -u) :
      (∫ x, t x * u x ∂μ) = ⟪u,t⟫_ℝ / 2 := by
    rw [real_inner_comm t u,L2.inner_def]
    simp only [Real.inner_apply]
    apply integral_half_of_even (S.mp_reflectU d) (S.probU_hyperplane_zero hd)
      ((Lp.memLp t).integrable_mul (Lp.memLp u))
    filter_upwards [oddU S (S.transLinear_odd hb hg d),oddU S o] with x a b
    exact congrArg₂ (· * ·) a b |>.trans (neg_mul_neg _ _)
  have pw : 0 < ⟪w,t⟫_ℝ / 2 := by
    rw [← pair w hw]
    refine integral_positive tp (fw.mono fun _ h => (abs_nonneg _).trans_eq h.symm)
      (fun h => nv (S.ae_zero_of_odd_half_zero hd hv ?_))
      ((Lp.memLp t).integrable_mul (Lp.memLp w)).integrableOn
    filter_upwards [fw,h] with x hx hz
    exact abs_eq_zero.mp (hx.symm.trans hz)
  have oz : S.reflectIso d z = -z := by
    unfold z
    rw [S.reflectIso_fullOp,S.reflectIsoV_fullOp_adj,hw,map_neg,map_neg]
  have cmp : s * (∫ x, t x * w x ∂μ) ≤ ∫ x, t x * z x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (((Lp.memLp t).integrable_mul (Lp.memLp w)).const_mul s).integrableOn
      ((Lp.memLp t).integrable_mul (Lp.memLp z)).integrableOn ?_
    rw [he] at a
    filter_upwards [a,tp,fw,ae_restrict_of_ae (Lp.coeFn_smul s v)] with x hx ht h h'
    rw [h',Pi.smul_apply,smul_eq_mul,abs_mul] at hx
    rw [h,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_abs_self s)
      (abs_nonneg _)).trans hx) ht.le
  have ht := S.mem_linKer_iff.mp (S.transLinear_mem_linKer hb hg d)
  have bal : E.P * E.Q * ⟪z,t⟫_ℝ = ⟪w,t⟫_ℝ := by
    conv_rhs => rw [show t = _ from ht,real_inner_smul_right]
    unfold z
    rw [← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  rw [pair w hw,pair z oz] at cmp
  have hp := mul_pos S.ids.P_pos S.ids.Q_pos
  apply le_of_mul_le_mul_right _ pw
  rw [mul_assoc,one_mul]
  exact (mul_le_mul_of_nonneg_left cmp hp.le).trans_eq (by rw [← mul_div_assoc,bal])

private lemma aboveRadial (hb : E.β = 0) (hg : E.γ = 0) {s : ℝ}
    (hs : 1 < E.P * E.Q * s) {v : Lp ℝ 2 S.probU}
    (he : S.fullOp ((S.fullOp†) v) = s • v) : Radial S.reflectIso v := by
  intro d hd
  by_contra h
  refine hs.not_ge (oddEigen S hb hg hd (v := v - S.reflectIso d v)
    (by rw [map_sub,S.reflectIso_twice,neg_sub]) (sub_ne_zero.mpr (Ne.symm h)) ?_)
  rw [map_sub,map_sub,← S.reflectIsoV_fullOp_adj,← S.reflectIso_fullOp,he,map_smul,smul_sub]

/-- The maximum on an invariant orthogonal complement is attained if
positive. Equality at a unit vector gives the full eigen-equation. -/
private lemma peak {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (C : J →L[ℝ] H) (hc : IsCompactOperator C) (P : Submodule ℝ H)
    (inv : ∀ v ∈ Pᗮ, C ((C†) v) ∈ Pᗮ) :
    ∃ s : ℝ, (∀ v ∈ Pᗮ, ‖(C†) v‖ ^ 2 ≤ s * ‖v‖ ^ 2) ∧
      (∀ v ∈ Pᗮ, ‖v‖ = 1 → ‖(C†) v‖ ^ 2 = s → 0 < s → C ((C†) v) = s • v) ∧
      (0 < s → ∃ v ∈ Pᗮ, ‖v‖ = 1 ∧ C ((C†) v) = s • v) := by
  let M := Pᗮ
  let B := M.orthogonalProjectionOnto ∘L C
  have adj (v : M) : (B†) v = (C†) v := by
    unfold B
    rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto]
    rfl
  have eig (v : M) (p : 0 < ‖B‖) (h : ‖v‖ = 1) (e : ‖(B†) v‖ = ‖B‖) :
      C ((C†) v) = ‖B‖ ^ 2 • (v : H) := by
    have g := Riesz.gram_top p h e
    rw [adj] at g
    let z : M := ⟨_,inv v v.property⟩
    have hz : z = ‖B‖ ^ 2 • v := (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z).symm.trans g
    exact congrArg Subtype.val hz
  refine ⟨‖B‖ ^ 2,?_,?_,?_⟩
  · intro v hv
    have h := (B†).le_opNorm (⟨v,hv⟩ : M)
    rw [adj,LinearIsometryEquiv.norm_map] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)
  · intro v hv hn h p
    apply eig ⟨v,hv⟩ (by nlinarith [norm_nonneg B]) hn
    rw [adj]
    change ‖(C†) v‖ = _
    nlinarith [norm_nonneg B,norm_nonneg ((C†) v)]
  · intro h
    have p : 0 < ‖B‖ := by nlinarith [norm_nonneg B]
    obtain ⟨v,hv,e⟩ := Riesz.compact_max (hc.clm_comp M.orthogonalProjectionOnto) p
    exact ⟨v,v.property,hv,eig v p hv e⟩

private lemma sharpAngular (hb : E.β = 0) (hg : E.γ = 0) :
    let τ := S.transLinear hb hg
    let r := E.P * E.Q
    (∀ v : Lp ℝ 2 S.probU, NonradialPart S.reflectIso v →
      r * ‖(S.fullOp†) v‖ ^ 2 ≤ ‖v‖ ^ 2 ∧
      (‖v‖ = 1 → r * ‖(S.fullOp†) v‖ ^ 2 = 1 → v ∈ S.linKer)) ∧
    ∃ θ < 1, ∀ v : Lp ℝ 2 S.probU, NonradialPart S.reflectIso v →
      (∀ d, ⟪v,τ d⟫_ℝ = 0) → r * ‖(S.fullOp†) v‖ ^ 2 ≤ θ * ‖v‖ ^ 2 := by
  intro τ r
  let P := LinearMap.range S.pullU.toLinearMap
  let D := LinearMap.range τ
  let C := S.fullOp
  have hr : 0 < r := mul_pos S.ids.P_pos S.ids.Q_pos
  have rad (v) : v ∈ Pᗮ ↔ NonradialPart S.reflectIso v := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h u hu
      obtain ⟨g,rfl⟩ := S.ae_radial_of_radial hu
      exact h _ ⟨g,rfl⟩
    · rintro h _ ⟨g,rfl⟩
      exact h _ (S.pullU_radial g)
  have inv (v) (h : v ∈ Pᗮ) : C ((C†) v) ∈ Pᗮ := by
    apply (P.mem_orthogonal _).mpr
    rintro _ ⟨g,rfl⟩
    change ⟪S.pullU g,S.fullOp ((S.fullOp†) v)⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left,← S.pullV_radOp_adj,
      ContinuousLinearMap.adjoint_inner_right,← S.pullU_radOp]
    exact (P.mem_orthogonal _).mp h _ ⟨_,rfl⟩
  have upper {s : ℝ} {v} (h : v ∈ Pᗮ) (hn : ‖v‖ = 1)
      (e : C ((C†) v) = s • v) : r * s ≤ 1 := by
    by_contra! l
    have w := (rad v).mp h v (aboveRadial S hb hg l e)
    rw [real_inner_self_eq_norm_sq,hn] at w
    norm_num at w
  have both (v) : v ∈ (P ⊔ D)ᗮ ↔ v ∈ Pᗮ ∧ ∀ d, ⟪v,τ d⟫_ℝ = 0 := by
    simp only [Submodule.mem_orthogonal']
    constructor
    · intro h
      exact ⟨fun u hu => h u (Submodule.mem_sup_left hu),
        fun d => h _ (Submodule.mem_sup_right ⟨d,rfl⟩)⟩
    · rintro ⟨h,k⟩ u hu
      obtain ⟨x,hx,_,⟨d,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
      rw [inner_add_right,h _ hx,zero_add]
      exact k d
  constructor
  · obtain ⟨s,b,e,m⟩ := peak C (compactFull S) P inv
    have le : r*s ≤ 1 := by
      by_cases p : 0 < s
      · obtain ⟨v,h,n,a⟩ := m p
        exact upper h n a
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt p)).trans zero_le_one
    intro v h
    have hv := (rad v).mpr h
    have t := mul_le_mul_of_nonneg_left (b v hv) hr.le
    rw [← mul_assoc] at t
    refine ⟨t.trans (mul_le_of_le_one_left (sq_nonneg _) le),fun hn he => ?_⟩
    rw [hn,one_pow,mul_one,he] at t
    have eq := le_antisymm le t
    have ev := e v hv hn (mul_left_cancel₀ hr.ne' (he.trans eq.symm)) (pos_of_mul_pos_right
      (eq.symm ▸ one_pos) hr.le)
    exact S.mem_linKer_iff.mpr (by change v = r • C ((C†) v); rw [ev,smul_smul,eq,one_smul])
  · have iv (v) (h : v ∈ (P ⊔ D)ᗮ) : C ((C†) v) ∈ (P ⊔ D)ᗮ := by
      obtain ⟨a,b⟩ := (both _).mp h
      refine (both _).mpr ⟨inv v a,fun d => ?_⟩
      have ht : τ d = r • C ((C†) (τ d)) := S.mem_linKer_iff.mp (S.transLinear_mem_linKer hb hg d)
      calc
        _ = ⟪v,C ((C†) (τ d))⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
        _ = 0 := by
          apply mul_left_cancel₀ hr.ne'
          rw [← real_inner_smul_right,← ht,b,mul_zero]
    obtain ⟨s,b,_,m⟩ := peak C (compactFull S) (P ⊔ D) iv
    refine ⟨r*s,?_,fun v h k => ?_⟩
    · by_cases p : 0 < s
      · obtain ⟨v,h,n,a⟩ := m p
        obtain ⟨hv,hk⟩ := (both _).mp h
        refine (upper hv n a).lt_of_ne fun eq => ?_
        have vk : v ∈ S.linKer := S.mem_linKer_iff.mpr (by
          change v = r • C ((C†) v); rw [a,smul_smul,eq,one_smul])
        obtain ⟨d,hd⟩ := nonradial_kernel (S.unweightedSystem hb hg) vk ((rad _).mp hv)
        change v = τ d at hd
        have z := hk d
        rw [← hd,real_inner_self_eq_norm_sq,n] at z
        norm_num at z
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt p)) one_pos
    · rw [mul_assoc r s]
      exact mul_le_mul_of_nonneg_left (b _ ((both _).mpr ⟨(rad _).mpr h,k⟩)) hr.le


private lemma restrictionBound {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {r θ : ℝ}
    (C : H →L[ℝ] J) (M : Submodule ℝ H) (hr : 0 < r) (ht : 0 ≤ θ)
    (b : ∀ v ∈ M, r * ‖C v‖ ^ 2 ≤ θ * ‖v‖ ^ 2) :
    Real.sqrt r * ‖C.comp M.subtypeL‖ ≤ Real.sqrt θ := by
  rw [mul_comm,← le_div_iff₀ (Real.sqrt_pos.mpr hr)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr hr)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt hr.le,mul_pow,Real.sq_sqrt ht,mul_comm]
  exact b _ v.property

private lemma modeNorm {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace H] [CompleteSpace J]
    (C : J →L[ℝ] H) (x : H) {r : ℝ} (h : x = r • C ((C†) x)) :
    r * ‖(C†) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left,
    ← real_inner_smul_right,← h,real_inner_self_eq_norm_sq]

end Angular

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


open private Frame Frame.S Frame.c Frame.L Frame.R Frame.C Frame.D Frame.facts
  Frame.lae Frame.rae Frame.lc Frame.rd Frame.adj Frame.nonrad Frame.radialU Frame.liftU
  Frame.hu Frame.hv chooseFrame unshift rightTranslation from HlsLean.Foundations.Theorem2FullSpectrum

set_option quotPrecheck false in local notation "OddAbout" => (fun (m : ℕ) (c d : X m) (h : RF m) =>
  ∀ᵐ x, h (Submodule.reflection (ℝ ∙ d)ᗮ x + c) = -h (x+c))


set_option quotPrecheck false in local notation "ActsFor" => (fun (e : BareExponents _) (U V : RF _) (μ ν : Measure (X _)) (c : X _)
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
  (IsWeighted e → c = 0) ∧ RadAt c U ∧ RadAt c V ∧
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
  (∀ k : Lp ℝ 2 ν, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
    C k x = (∫ y, rowL e V k x y) / U x) ∧
  (∀ h : Lp ℝ 2 μ, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
    (C†) h y = (∫ x, rowR e U h y x) / V y) ∧
  (∀ k : Lp ℝ 2 ν, RadAt c k → RadAt c (C k)) ∧
  (∀ h : Lp ℝ 2 μ, RadAt c h → RadAt c ((C†) h)))


private theorem onFrame (e : BareExponents n) (U V : RF n) (μ ν : Measure (X n))
    (S : UnweightedCentering.CenteredSolution (toBare e).toGlobal)
    (c₀ : X n) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (L : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 S.probU) (R : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 S.probV)
    (lc : ∀ k, L (C k) = S.fullOp (R k))
    (right : ∀ h, R ((C†) h) = (S.fullOp†) (L h))
    (lae : ∀ h, ∀ᵐ x, L h x = h (x+c₀)) (rae : ∀ k, ∀ᵐ x, R k x = k (x+c₀))
    (nonrad : ∀ h, OffRad c₀ h ↔ OddReflection.NonradialPart S.reflectIso (L h))
    (radial : ∀ h g, S.pullU g = L h → RadAt c₀ h)
    (facts : ActsFor e U V μ ν c₀ C)
    (uu : ∀ᵐ x, U x = S.U (x-c₀)) (vv : ∀ᵐ x, V x = S.V (x-c₀)) :
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (u v : RF n) (T : X n →ₗ[ℝ] Lp ℝ 2 μ),
        ActsFor e U V μ ν c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ s : ℝ, 1 < e.P * e.Q * s → ∀ h : Lp ℝ 2 μ,
          C ((C†) h) = s • h → RadAt c h) ∧
        (∀ d : X n, d ≠ 0 →
          let f := T d
          let g := e.P • (C†) f
          f ≠ 0 ∧ f = e.Q • C g ∧
          (∀ᵐ x, f (x+c) = -deriv (fun a : ℝ => u (x + a • d)) 0 / u x ∧
            g (x+c) = -deriv (fun a : ℝ => v (x + a • d)) 0 / v x) ∧
          ∃ M : Submodule ℝ (Lp ℝ 2 μ), (∀ h, h ∈ M ↔ OddAbout n c d h) ∧ f ∈ M ∧
            Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ = 1 ∧
            (∀ h ∈ M, ‖h‖ = 1 → e.P * e.Q * ‖(C†) h‖ ^ 2 = 1 → h ∈ ℝ ∙ f)) ∧
        (∃ θ < 1, ∀ h : Lp ℝ 2 μ, OffRad c h → (∀ d, ⟪h,T d⟫_ℝ = 0) →
          e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
        (∀ M : Submodule ℝ (Lp ℝ 2 μ), (∀ h ∈ M, OffRad c h) →
          (∀ h ∈ M, ∀ k : Lp ℝ 2 μ, ∀ (d : X n) (w : ℝ → ℝ),
            (∀ᵐ x, k (x+c) = w ‖x‖ * ⟪d,x⟫_ℝ) → ⟪h,k⟫_ℝ = 0) →
          Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ < 1)) := by
  rintro ⟨hb,hg⟩
  let T : X n →ₗ[ℝ] Lp ℝ 2 μ := L.symm.toLinearEquiv.toLinearMap.comp (S.transLinear hb hg)
  have lt (d) : L (T d) = S.transLinear hb hg d := L.apply_symm_apply _
  have nr (h) : ‖(C†) h‖ = ‖(S.fullOp†) (L h)‖ := by rw [← right,R.norm_map]
  have eig (h) : L (C ((C†) h)) = S.fullOp ((S.fullOp†) (L h)) := by rw [lc,right]
  have mode (d) : T d = (e.P * e.Q) • C ((C†) (T d)) := by
    apply L.injective
    rw [map_smul,eig,lt]
    exact S.mem_linKer_iff.mp (S.transLinear_mem_linKer hb hg d)
  obtain ⟨bd,θ,pθ,gap⟩ := sharpAngular S hb hg
  have high (h : Lp ℝ 2 μ) (ho : OffRad c₀ h) (k : ∀ d, ⟪h,T d⟫_ℝ = 0) :
      e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2 := by
    rw [nr,← L.norm_map h]
    exact gap _ ((nonrad h).mp ho) (fun d => by rw [← lt,L.inner_map_map,k])
  have hr := mul_pos e.P_pos e.Q_pos
  have formula (d) : ∀ᵐ x, T d (x+c₀) = OddReflection.score S.U d x := by
    filter_upwards [lae (T d),S.volume_ac_probU.ae_le (S.transMode_ae hb hg d)] with x hx hy
    rw [← hx,lt]
    exact hy
  refine ⟨c₀,C,S.U,S.V,T,facts,uu,vv,S.physU.2.2.2.1,
    S.physV.2.2.2.1,?_,?_,⟨θ,pθ,high⟩,?_⟩
  · intro s p h he
    have r := aboveRadial S hb hg p (v := L h) (by rw [← eig,he,map_smul])
    obtain ⟨g,hg⟩ := S.ae_radial_of_radial r
    exact radial h g hg
  · intro d hd f g
    have nf : f ≠ 0 := by
      intro eq
      apply hd
      apply OddReflection.translation_injective (S.unweightedSystem hb hg)
      rw [map_zero]
      exact (lt d).symm.trans (by change L f = 0; rw [eq,map_zero])
    refine ⟨nf,?_,?_,?_⟩
    · unfold g
      rw [map_smul,smul_smul,mul_comm e.Q]
      exact mode d
    · have rg : R g = e.P • (S.fullOp†) (S.transLinear hb hg d) := by
        unfold g f
        rw [map_smul,right,lt]
      filter_upwards [formula d,rae g,
        S.volume_ac_probV.ae_le (rightTranslation S hb hg d hd)] with x hx hy hz
      rw [← hy,rg]
      exact ⟨hx,hz⟩
    let M : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.ker
      (((S.reflectIso d).toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap) +
        L.toLinearEquiv.toLinearMap)
    have mem (h) : h ∈ M ↔ S.reflectIso d (L h) = -L h := by
      change S.reflectIso d (L h) + L h = 0 ↔ _
      exact eq_neg_iff_add_eq_zero.symm
    have mf : f ∈ M := (mem f).mpr (by unfold f; rw [lt]; exact S.transLinear_odd hb hg d)
    have bo (h) (hh : h ∈ M) : OddReflection.NonradialPart S.reflectIso (L h) := by
      intro v hv
      have q := (S.reflectIso d).inner_map_map (L h) v
      rw [(mem _).mp hh,hv d hd,inner_neg_left] at q
      linarith
    refine ⟨M,?_,mf,le_antisymm ?_ ?_,?_⟩
    · intro h
      rw [mem]
      have he := (OddReflection.σ d).measurePreserving.quasiMeasurePreserving.ae (lae h)
      constructor
      · intro ho
        filter_upwards [he,lae h,S.volume_ac_probU.ae_le (oddU S ho)] with x a b c
        exact a.symm.trans (c.trans (congrArg Neg.neg b))
      · intro ho
        apply Lp.ext
        filter_upwards [S.reflectIso_ae d (L h),Lp.coeFn_neg (L h),
          S.probU_ac.ae_le he,S.probU_ac.ae_le (lae h),S.probU_ac.ae_le ho] with x a b c j k
        exact a.trans (c.trans (k.trans ((congrArg Neg.neg j.symm).trans b.symm)))
    · conv_rhs => rw [← Real.sqrt_one]
      apply restrictionBound (C†) M hr zero_le_one
      intro h hh
      rw [one_mul,nr,← L.norm_map h]
      exact (bd _ (bo h hh)).1
    · have h := ((C†).comp M.subtypeL).le_opNorm (⟨f,mf⟩ : M)
      change ‖(C†) f‖ ≤ ‖(C†).comp M.subtypeL‖ * ‖f‖ at h
      have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hr.le
      rw [show e.P * e.Q * ‖(C†) f‖ ^ 2 = ‖f‖ ^ 2 from modeNorm C f (mode d),
        mul_pow,← mul_assoc (e.P * e.Q)] at b
      apply le_of_sq_le_sq _ (by positivity)
      rw [one_pow,mul_pow,Real.sq_sqrt hr.le]
      exact le_of_mul_le_mul_right (by rw [one_mul]; exact b) (sq_pos_of_pos (norm_pos_iff.mpr nf))
    · intro h hh hn eq
      rw [nr] at eq
      have hk := (bd _ (bo h hh)).2 ((L.norm_map h).trans hn) eq
      obtain ⟨c,hc⟩ := OddReflection.odd_unique (S.unweightedSystem hb hg) hd hk ((mem h).mp hh)
      exact Submodule.mem_span_singleton.mpr ⟨c,L.injective (by unfold f; rw [map_smul,lt]; exact hc.symm)⟩
  · intro M hm hk
    refine lt_of_le_of_lt (restrictionBound _ _ hr (le_max_right θ 0) ?_)
      (by simpa using Real.sqrt_lt_sqrt (le_max_right θ 0) (max_lt pθ zero_lt_one))
    intro h hh
    refine (high h (hm h hh) (fun d => ?_)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    apply hk h hh _ d (fun r => (-deriv S.uRad r / r) / S.uRad r)
    have := S.neZero
    filter_upwards [formula d,volume.ae_ne 0] with x hx hx0
    rw [hx,S.score_eq_radial hx0,S.uRad_eq hx0,OddReflection.translation]
    ring


private abbrev shiftLawB (p : ℝ) (W : RF n) : Measure (X n) :=
  volume.withDensity (fun x => (ENNReal.ofReal (∫ z, W z ^ (p+1)))⁻¹ * ‖W x‖ₑ ^ (p+1))

section Shifted
variable {e : BareExponents n} {U V : RF n} (A : Frame (toBare e) U V)

private lemma frame_radial (h : Lp ℝ 2 (shiftLawB (toBare e).P U)) (g : Riesz.L2 (Frame.S A).radMu)
    (he : (Frame.S A).pullU g = Frame.L A h) : RadAt (Frame.c A) h := by
  have hr : Frame.liftU A g = h := by
    change (Frame.L A).symm ((Frame.S A).pullU g) = h
    rw [he]
    exact (Frame.L A).symm_apply_apply h
  exact (Frame.radialU A h).mpr ⟨g,hr⟩

private lemma frame_adj (h : Lp ℝ 2 (shiftLawB (toBare e).P U)) :
    (Frame.R A) (((Frame.C A)†) h) = ((Frame.S A).fullOp†) ((Frame.L A) h) := by
  rw [← Frame.adj A]; exact Frame.rd A h

private lemma frame_facts (hs : IsBarePotentialSystem e U V) :
    ActsFor e U V (shiftLawB (toBare e).P U) (shiftLawB (toBare e).Q V) (Frame.c A) (Frame.C A) := Frame.facts A hs

private lemma frame_nonrad (h : Lp ℝ 2 (shiftLawB (toBare e).P U)) :
    OffRad (Frame.c A) h ↔ OddReflection.NonradialPart (Frame.S A).reflectIso (Frame.L A h) :=
  Frame.nonrad A h

end Shifted


private theorem transported (e : BareExponents n) (U V : RF n)
    (hs : IsBarePotentialSystem e U V) (μ ν : Measure (X n))
    (hm : μ = (shiftLawB (toBare e).P U)) (hn : ν = (shiftLawB (toBare e).Q V)) :
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (u v : RF n) (T : X n →ₗ[ℝ] Lp ℝ 2 μ),
        ActsFor e U V μ ν c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ s : ℝ, 1 < e.P * e.Q * s → ∀ h : Lp ℝ 2 μ,
          C ((C†) h) = s • h → RadAt c h) ∧
        (∀ d : X n, d ≠ 0 →
          let f := T d
          let g := e.P • (C†) f
          f ≠ 0 ∧ f = e.Q • C g ∧
          (∀ᵐ x, f (x+c) = -deriv (fun a : ℝ => u (x + a • d)) 0 / u x ∧
            g (x+c) = -deriv (fun a : ℝ => v (x + a • d)) 0 / v x) ∧
          ∃ M : Submodule ℝ (Lp ℝ 2 μ), (∀ h, h ∈ M ↔ OddAbout n c d h) ∧ f ∈ M ∧
            Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ = 1 ∧
            (∀ h ∈ M, ‖h‖ = 1 → e.P * e.Q * ‖(C†) h‖ ^ 2 = 1 → h ∈ ℝ ∙ f)) ∧
        (∃ θ < 1, ∀ h : Lp ℝ 2 μ, OffRad c h → (∀ d, ⟪h,T d⟫_ℝ = 0) →
          e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
        (∀ M : Submodule ℝ (Lp ℝ 2 μ), (∀ h ∈ M, OffRad c h) →
          (∀ h ∈ M, ∀ k : Lp ℝ 2 μ, ∀ (d : X n) (w : ℝ → ℝ),
            (∀ᵐ x, k (x+c) = w ‖x‖ * ⟪d,x⟫_ℝ) → ⟪h,k⟫_ℝ = 0) →
          Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ < 1)) := by
  subst μ ν
  rintro ⟨hb,hg⟩
  obtain ⟨A⟩ := chooseFrame (toBare e) hs
  exact onFrame e U V (shiftLawB (toBare e).P U) (shiftLawB (toBare e).Q V) (Frame.S A) (Frame.c A) (Frame.C A) (Frame.L A) (Frame.R A)
    (Frame.lc A) (frame_adj A) (Frame.lae A) (Frame.rae A) (frame_nonrad A) (frame_radial A)
    (frame_facts A hs) (unshift (Frame.hu A)) (unshift (Frame.hv A)) ⟨hb,hg⟩

/-- The odd restriction is written on the left, hence uses the adjoint.
Its sharp norm is attained precisely on the translation line. The common
strict bound holds on every subspace orthogonal to angular degrees zero
and one, including their entire higher-degree complement. -/
theorem pure_prop_5_full_angular_spectrum (e : BareExponents n) (U V : RF n)
    (hs : IsBarePotentialSystem e U V) :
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
    (RadialMorseTest e U V → HasCoupledKernelDim e U V (if 0 < e.β + e.γ then 1 else n+1)) ∧
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Forward e U V) (u v : RF n) (T : X n →ₗ[ℝ] LU e U),
        ActsOn e U V c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ s : ℝ, 1 < e.P * e.Q * s → ∀ h : LU e U,
          C ((C†) h) = s • h → RadAt c h) ∧
        (∀ d : X n, d ≠ 0 →
          let f := T d
          let g := e.P • (C†) f
          f ≠ 0 ∧ f = e.Q • C g ∧
          (∀ᵐ x, f (x+c) = -deriv (fun a : ℝ => u (x + a • d)) 0 / u x ∧
            g (x+c) = -deriv (fun a : ℝ => v (x + a • d)) 0 / v x) ∧
          ∃ M : Submodule ℝ (LU e U), (∀ h, h ∈ M ↔ OddAbout n c d h) ∧ f ∈ M ∧
            Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ = 1 ∧
            (∀ h ∈ M, ‖h‖ = 1 → e.P * e.Q * ‖(C†) h‖ ^ 2 = 1 → h ∈ ℝ ∙ f)) ∧
        (∃ θ < 1, ∀ h : LU e U, OffRad c h → (∀ d, ⟪h,T d⟫_ℝ = 0) →
          e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
        (∀ M : Submodule ℝ (LU e U), (∀ h ∈ M, OffRad c h) →
          (∀ h ∈ M, ∀ k : LU e U, ∀ (d : X n) (w : ℝ → ℝ),
            (∀ᵐ x, k (x+c) = w ‖x‖ * ⟪d,x⟫_ℝ) → ⟪h,k⟫_ℝ = 0) →
          Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ < 1)) := by
  obtain ⟨a,b,m⟩ := PaperProps1.pure_prop_5_angular e U V hs
  refine ⟨a,b,m,?_⟩
  exact transported e U V hs (law e.P U) (law e.Q V) rfl rfl

set_option quotPrecheck false in local notation "CylMorse" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  ∀ f : ℝ → ℝ, Measurable f → Integrable (fun t => z.1 t ^ (e.P+1) * f t ^ 2) →
    (∫ t, z.1 t ^ (e.P+1) * f t) = 0 →
    e.P * e.Q * (∫ y, z.2 y ^ (e.Q+1) *
      ((∫ w, LagAt m d e (-w) * (z.1 (y-w) ^ e.P * f (y-w))) / z.2 y) ^ 2) ≤
    ∫ t, z.1 t ^ (e.P+1) * f t ^ 2)
set_option quotPrecheck false in local notation "PinnedAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  SolvesAt m d e x ∧ (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0)
-- At high order the whole pinned fiber is a singleton, even without the test.
set_option quotPrecheck false in local notation "StableAt" => (fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  PinnedAt m d e x ∧ (e.α ≤ 2 → CylMorse m d e x))

/-! ## Proposition 7. Full cylinder, including the sublinear regimes -/
section Cylinder

open Unconditional (cylOfExponents fiber_regular_and_energy)
open private stable_iff from HlsLean.Foundations.PaperPropositionsPart1

private abbrev sol (e : BareExponents n) := Thm6IFT.profile (toBare e)
private abbrev eqn (e : BareExponents n) := Unconditional.cylOfExponents (toBare e).toGlobal
private lemma solution (e : BareExponents n) : sol e ∈ TailsAndChart.fiber (eqn e) :=
  (Thm6IFT.optimal (toBare e)).1
private lemma positive (e : BareExponents n) (t : ℝ) : 0 < (sol e).1 t ∧ 0 < (sol e).2 t :=
  ⟨(solution e).2.1.pos t,(solution e).2.2.1.pos t⟩

private def slack (P Q : ℝ) := 1 - 1 / (Q + 1) - 1 / (P + 1)
private lemma slack_pos (e : BareExponents n) : 0 < slack e.P e.Q := by
  have p := e.P_pos
  have q := e.Q_pos
  unfold slack
  field_simp
  nlinarith [e.PQ_gt_one]

private def weight (e : BareExponents n) (z : ℝ) :=
  exp (-(e.b-e.γ) * max z 0 - (e.a-e.β) * max (-z) 0)

private def amp (e : BareExponents n) (z t : ℝ) :=
  (sol e).1 t ^ ((e.P-1)/2) * weight e z * (sol e).2 (t-z) ^ ((e.Q-1)/2)

/-- Interpolate the two one-sided ratios simultaneously. The leftover
power is positive even when either individual multiplication is unbounded. -/
private lemma factor {u v w p q : ℝ} (a : 0 < u) (b : 0 < v) (c : 0 < w)
    (hp : 0 < p) (hq : 0 < q) :
    u ^ ((p-1)/2) * w * v ^ ((q-1)/2) =
    (w * u^p / v) ^ (1/(2*(q+1))) * (w * v^q / u) ^ (1/(2*(p+1))) *
      v ^ (q * slack p q / 2) * u ^ (p * slack p q / 2) * w ^ ((1 + slack p q)/2) := by
  have m := Real.rpow_pos_of_pos a p
  have l := Real.rpow_pos_of_pos b q
  refine Real.log_injOn_pos ?_ ?_ ?_
  · rw [mem_Ioi]; positivity
  · rw [mem_Ioi]; positivity
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_rpow]
  unfold slack
  field_simp
  ring

private def low (n : ℕ) (l p a : ℝ) := area n * (2:ℝ)^(-l) * exp (-(p+1)*a)
private def ratio (n : ℕ) (l : ℝ) := ((2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l) * (2:ℝ)^l

private lemma low_pos (hn : 1 ≤ n) (l p a : ℝ) : 0 < low n l p a :=
  mul_pos (mul_pos (Unconditional.surface_real_univ_pos hn) (Real.rpow_pos_of_pos two_pos _)) (exp_pos _)

private def major (e : BareExponents n) :=
  (ratio n e.lam / low n e.lam e.P (e.a-e.β)) ^ (1/(2*(e.Q+1))) *
  (ratio n e.lam / low n e.lam e.Q (e.b-e.γ)) ^ (1/(2*(e.P+1))) *
  (1+‖(sol e).2‖) ^ (e.Q * slack e.P e.Q / 2)

private lemma comparison (e : BareExponents n) :
    1 ≤ ratio n e.lam ∧ ∀ z t, 0 < amp e z t ∧
      amp e z t ≤ major e * (sol e).1 t ^ (e.P * slack e.P e.Q / 2) * weight e z ^ (1/2:ℝ) := by
  let E := (toBare e).toGlobal
  obtain ⟨p,q,h,uv,vu,r,s⟩ := Unconditional.fiber_comparison_bounds E (solution e)
    (Unconditional.fiberDecreasing_unconditional E _ (solution e))
  refine ⟨h,fun z t => ?_⟩
  let x := (sol e).1 t
  let y := (sol e).2 (t-z)
  have a : 0 < x := (positive _ _).1
  have b : 0 < y := (positive _ _).2
  have c : 0 < weight e z := exp_pos _
  have m : 1 ≤ ratio n e.lam := h
  have est {X Y Z r L : ℝ} (py : 0 < Y) (pl : 0 < L) (lo : L * X^r ≤ Z)
      (hi : Z / Y ≤ ratio n e.lam * exp ((e.b-e.γ) * max z 0 + (e.a-e.β) * max (-z) 0)) :
      weight e z * X^r / Y ≤ ratio n e.lam / L := by
    rw [le_div_iff₀ pl]
    calc
      _ = weight e z * ((L * X^r) / Y) := by ring
      _ ≤ weight e z * (ratio n e.lam * exp ((e.b-e.γ) * max z 0 + (e.a-e.β) * max (-z) 0)) :=
        mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right lo py.le).trans hi) c.le
      _ = _ := by
        rw [weight,mul_left_comm,← Real.exp_add,show -(e.b-e.γ) * max z 0 - (e.a-e.β) * max (-z) 0 +
          ((e.b-e.γ) * max z 0 + (e.a-e.β) * max (-z) 0) = 0 by ring,Real.exp_zero,mul_one]
  have ex : weight e z * x^e.P / y ≤ ratio n e.lam / low n e.lam e.P (e.a-e.β) := by
    apply est b q (vu t)
    have hs := s t (t-z)
    rw [sub_sub_cancel t z,show t-z-t = -z by ring] at hs
    exact hs
  have ey : weight e z * y^e.Q / x ≤ ratio n e.lam / low n e.lam e.Q (e.b-e.γ) := by
    apply est a p (uv (t-z))
    have hr := r (t-z) t
    rw [sub_sub_cancel t z,show t-z-t = -z by ring,add_comm ((E.a-E.β)*max (-z) 0)] at hr
    exact hr
  have ep := e.P_pos
  have eq := e.Q_pos
  have ed := slack_pos e
  change 0 < x ^ ((e.P-1)/2) * weight e z * y ^ ((e.Q-1)/2) ∧ _
  refine ⟨by positivity,?_⟩
  unfold amp major
  rw [factor a b c ep eq]
  have yl : y ≤ 1+‖(sol e).2‖ := (le_abs_self _).trans
    (((sol e).2.toBCF.norm_coe_le_norm _).trans (le_add_of_nonneg_left zero_le_one))
  have wp : weight e z ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e.B_pos.le) (le_max_right _ _)).trans
      (mul_nonneg e.A_pos.le (le_max_right _ _))))
  have wx := Real.rpow_le_rpow_of_exponent_ge c wp
    (show (1/2:ℝ) ≤ (1+slack e.P e.Q)/2 by linarith)
  have mx := Real.rpow_le_rpow (by positivity) ex (show 0 ≤ 1/(2*(e.Q+1)) by positivity)
  have my := Real.rpow_le_rpow (by positivity) ey (show 0 ≤ 1/(2*(e.P+1)) by positivity)
  have ly := Real.rpow_le_rpow b.le yl (show 0 ≤ e.Q * slack e.P e.Q / 2 by positivity)
  have px := low_pos e.hn e.lam e.P (e.a-e.β)
  have py := low_pos e.hn e.lam e.Q (e.b-e.γ)
  have pr := zero_lt_one.trans_le m
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul mx my (by positivity) (by positivity)) ly (by positivity) (by positivity))
    (Real.rpow_nonneg a.le _)) wx (by positivity) (by positivity)

variable {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {e : I → BareExponents n}

private lemma cont_sol (h : Continuous (coordinates ∘ e)) : Continuous (sol ∘ e) := by
  rw [continuous_iff_continuousAt]
  intro i
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  exact fun y hy => Thm6IFT.profile_limit (e := toBare (e i)) (d := toBare ∘ e ∘ y)
    ((h.tendsto i).comp hy)

private lemma cont_major (h : Continuous (coordinates ∘ e)) :
    Continuous (major ∘ e) ∧ Continuous (fun i => (e i).P * slack (e i).P (e i).Q / 2) := by
  obtain ⟨a,b,p,q,l⟩ := rates e h
  have u : Continuous (fun i => ‖(sol (e i)).2‖) := (cont_sol h).snd.norm
  have hp (i) := (e i).P_pos
  have hq (i) := (e i).Q_pos
  have den (i) : (n:ℝ) - (e i).lam ≠ 0 := by
    rw [BareExponents.lam,sub_sub_cancel]; exact (e i).hα_pos.ne'
  have r : Continuous (fun i => ratio n (e i).lam) := by
    unfold ratio
    fun_prop (disch := first | exact den _ | positivity)
  have t : Continuous (fun i => slack (e i).P (e i).Q) := by
    unfold slack
    fun_prop (disch := intro i; have := hp i; have := hq i; positivity)
  have hlow {v w : I → ℝ} (hv : Continuous v) (hw : Continuous w) :
      Continuous (fun i => low n (e i).lam (v i) (w i)) := by
    unfold low
    fun_prop (disch := intros; positivity)
  have divlow {v w : I → ℝ} (hv : Continuous v) (hw : Continuous w) :
      Continuous (fun i => ratio n (e i).lam / low n (e i).lam (v i) (w i)) :=
    r.div (hlow hv hw) (fun i => (low_pos (e i).hn _ _ _).ne')
  constructor
  · have c (i) (v w : ℝ) : ratio n (e i).lam / low n (e i).lam v w ≠ 0 :=
      (div_pos (zero_lt_one.trans_le (comparison (e i)).1) (low_pos (e i).hn _ _ _)).ne'
    exact ((((divlow p a).rpow ((continuous_const (y := (1:ℝ))).div
      ((continuous_const (y := (2:ℝ))).mul (q.add (continuous_const (y := 1)))) (fun i => by have := hq i; dsimp; positivity))
      (fun i => Or.inl (c i _ _))).mul
      ((divlow q b).rpow ((continuous_const (y := (1:ℝ))).div
      ((continuous_const (y := (2:ℝ))).mul (p.add (continuous_const (y := 1)))) (fun i => by have := hp i; dsimp; positivity))
      (fun i => Or.inl (c i _ _)))).mul (((continuous_const (y := (1:ℝ))).add u).rpow
        ((q.mul t).div_const 2) (fun i => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne')))
  · exact (p.mul t).div_const _

omit [FirstCountableTopology I] in
private lemma cont_w (h : Continuous (coordinates ∘ e)) (z : ℝ) :
    Continuous (fun i => weight (e i) z) := by
  obtain ⟨a,b,_⟩ := rates e h
  exact ((b.neg.mul continuous_const).sub (a.mul continuous_const)).rexp

private lemma amp_decay [CompactSpace I] [Nonempty I] (h : Continuous (coordinates ∘ e)) :
    ∃ M > 0, ∃ k > 0, ∀ i z t, amp (e i) z t ≤ M * exp (-k*|z|) := by
  obtain ⟨a,b,_⟩ := rates e h
  obtain ⟨m,p⟩ := cont_major h
  have u : Continuous (fun i => ‖(sol (e i)).1‖) := (cont_sol h).fst.norm
  have f := m.mul ((continuous_const (y := (1:ℝ)) |>.add u).rpow p (fun i => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'))
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuousOn
  obtain ⟨j,_,hj⟩ := isCompact_univ.exists_isMinOn univ_nonempty (a.min b).continuousOn
  let k := min ((e j).a-(e j).β) ((e j).b-(e j).γ) / 2
  have hk : 0 < k := half_pos (lt_min (e j).A_pos (e j).B_pos)
  let F := fun i => major (e i) * (1+‖(sol (e i)).1‖)^((e i).P * slack (e i).P (e i).Q / 2)
  refine ⟨max 1 (F i),lt_max_of_lt_left zero_lt_one,k,hk,fun r z t => ?_⟩
  have h₁ : 2*k ≤ (e r).a - (e r).β := by
    unfold k; rw [mul_div_cancel₀ _ two_ne_zero]; exact (hj (mem_univ r)).trans (min_le_left _ _)
  have h₂ : 2*k ≤ (e r).b - (e r).γ := by
    unfold k; rw [mul_div_cancel₀ _ two_ne_zero]; exact (hj (mem_univ r)).trans (min_le_right _ _)
  have hw : weight (e r) z ^ (1/2:ℝ) ≤ exp (-k*|z|) := by
    rw [weight,← Real.exp_mul,Real.exp_le_exp]
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz)]
      nlinarith [mul_le_mul_of_nonneg_right h₂ hz]
    · rw [abs_of_nonpos hz,max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (neg_nonneg.mpr hz)]
  refine ((comparison (e r)).2 z t).2.trans (mul_le_mul ?_ hw (by unfold weight; positivity)
    (zero_lt_one.trans_le (le_max_left _ _)).le)
  have hp := (e r).P_pos
  have hd := slack_pos (e r)
  have hx : (sol (e r)).1 t ≤ 1+‖(sol (e r)).1‖ := (le_abs_self _).trans
    (((sol (e r)).1.toBCF.norm_coe_le_norm _).trans (le_add_of_nonneg_left zero_le_one))
  have hm : 0 ≤ major (e r) := by
    have v := zero_lt_one.trans_le (comparison (e r)).1
    have p := low_pos (e r).hn (e r).lam (e r).P ((e r).a-(e r).β)
    have q := low_pos (e r).hn (e r).lam (e r).Q ((e r).b-(e r).γ)
    unfold major
    positivity
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (positive _ _).1.le hx (by positivity)) hm).trans
    ((show F r ≤ F i from hi (mem_univ r)).trans (le_max_right _ _))

private lemma amp_inf (h : Continuous (coordinates ∘ e)) {i : I} {a : ℕ → I}
    (ha : Tendsto a atTop (𝓝 i)) {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ))
    (z : ℝ) : Tendsto (fun j => amp (e (a j)) z (t j)) atTop (𝓝 0) := by
  have l := ((cont_sol h).fst.tendsto i).comp ha
  have x : Tendsto (fun j => (sol (e (a j))).1 (t j)) atTop (𝓝 0) := by
    have v := ((sol (e i)).1.zero_at_infty'.comp ht).add (l.sub_const (sol (e i)).1).norm
    simp only [Function.comp_apply,sub_self,norm_zero,add_zero] at v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
      (fun j => (positive _ _).1.le) (fun j => ?_)
    rw [add_comm,← sub_le_iff_le_add]
    exact (le_abs_self _).trans
      (((sol (e (a j))).1-(sol (e i)).1).toBCF.norm_coe_le_norm (t j))
  have p : 0 < (e i).P * slack (e i).P (e i).Q / 2 :=
    half_pos (mul_pos (e i).P_pos (slack_pos _))
  have y := x.rpow (((cont_major h).2.tendsto i).comp ha) (Or.inr p)
  have v := ((((cont_major h).1.tendsto i).comp ha).mul y).mul
    ((((cont_w h z).tendsto i).comp ha).rpow_const (p := (1/2:ℝ)) (Or.inl (exp_pos _).ne'))
  rw [Real.zero_rpow p.ne',mul_zero,zero_mul] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun j => ((comparison _).2 _ _).1.le) (fun j => ((comparison _).2 _ _).2)

private lemma amp_at (h : Continuous (coordinates ∘ e)) {i : I} {a : ℕ → I}
    (ha : Tendsto a atTop (𝓝 i)) {t : ℕ → ℝ} {r : ℝ} (ht : Tendsto t atTop (𝓝 r))
    (z : ℝ) : Tendsto (fun j => amp (e (a j)) z (t j)) atTop (𝓝 (amp (e i) z r)) := by
  obtain ⟨_,_,p,q,_⟩ := rates e h
  have x := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp (((cont_sol h).fst.tendsto i).comp ha)).tendsto_comp
    (sol (e i)).1.continuous.continuousAt ht
  have y := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp (((cont_sol h).snd.tendsto i).comp ha)).tendsto_comp
    (sol (e i)).2.continuous.continuousAt (ht.sub_const z)
  exact ((x.rpow ((((p.tendsto i).comp ha).sub_const 1).div_const 2)
    (Or.inl (positive _ _).1.ne')).mul (((cont_w h z).tendsto i).comp ha)).mul
      (y.rpow ((((q.tendsto i).comp ha).sub_const 1).div_const 2) (Or.inl (positive _ _).2.ne'))

private def blockK (e : BareExponents n) (z t r : ℝ) := amp e z t * r ^ (-e.lam)

private lemma block_lim (h : Continuous (coordinates ∘ e)) {i : I} {a : ℕ → I}
    (ha : Tendsto a atTop (𝓝 i)) (t : ℕ → ℝ) (z : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => blockK (e (a j)) z (t j) r - blockK (e i) z (t j) r) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨q,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq (fun j => (t (f j) : EReal))
  have l := ha.comp (hf.comp hφ.tendsto_atTop)
  have y := (tendsto_const_nhds (x := r)).rpow
    ((((rates e h).2.2.2.2.tendsto i).comp l).neg) (Or.inl hr.ne')
  have c : Tendsto (fun _ : ℕ => i) atTop (𝓝 i) := tendsto_const_nhds
  refine ⟨φ,?_⟩
  have infi (v : Tendsto (t ∘ f ∘ φ) atTop (cocompact ℝ)) :
      Tendsto (fun j => blockK (e (a (f (φ j)))) z (t (f (φ j))) r -
        blockK (e i) z (t (f (φ j))) r) atTop (𝓝 0) := by
    simpa only [zero_mul,sub_self,blockK,Function.comp_def] using ((amp_inf h l v z).mul y).sub
      ((amp_inf h c v z).mul_const (r ^ (-(e i).lam)))
  induction q using EReal.rec with
  | bot => exact infi ((EReal.tendsto_coe_nhds_bot_iff.mp hx).mono_right
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left))
  | top => exact infi ((EReal.tendsto_coe_nhds_top_iff.mp hx).mono_right
      (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right))
  | coe u =>
    have v : Tendsto (t ∘ f ∘ φ) atTop (𝓝 u) := by
      simpa [Function.comp_def] using (EReal.tendsto_toReal (EReal.coe_ne_top u)
        (EReal.coe_ne_bot u)).comp hx
    simpa only [sub_self,blockK,Function.comp_def] using ((amp_at h l v z).mul y).sub
      ((amp_at h c v z).mul_const (r ^ (-(e i).lam)))

open private measurePreserving_reflect_surface from HlsLean.Foundations.UnweightedCentering
open OddReflection (σ reflect_twice)

private abbrev Dir (n : ℕ) := Metric.sphere (0 : X n) 1
private abbrev Surf (n : ℕ) := (volume : Measure (X n)).toSphere
private abbrev Dom (n : ℕ) := ℝ × Dir n
private abbrev cylVol (n : ℕ) := (volume : Measure ℝ).prod (Surf n)
private abbrev Op (n : ℕ) := Lp ℝ 2 (cylVol n) →L[ℝ] Lp ℝ 2 (cylVol n)
private def chord (z : ℝ) (x y : Dir n) := ‖(x : X n) - exp (-|z|) • (y : X n)‖

private lemma unit_dir (d : Dir n) : ‖(d : X n)‖ = 1 := by
  simp

private lemma chord_symm (z : ℝ) (x y : Dir n) : chord z x y = chord z y x := by
  unfold chord
  apply Eq.symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,unit_dir,unit_dir,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm]

private lemma chord_pos {z : ℝ} (hz : z ≠ 0) (x y : Dir n) : 0 < chord z x y := by
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_smul,unit_dir,unit_dir,mul_one,Real.norm_of_nonneg (exp_pos _).le]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz)))

private lemma pole_free (z : ℝ) (x d : Dir n) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y, g (chord z x y) ∂Surf n) = ∫⁻ y, g (chord z d y) ∂Surf n := by
  let v := (x : X n) - (d : X n)
  have hv : σ v x = d := Submodule.reflection_sub ((unit_dir x).trans (unit_dir d).symm)
  let R : Dir n → Dir n := fun θ => ⟨σ v (θ : X n), by simp⟩
  have mp := measurePreserving_reflect_surface v
  have emb : MeasurableEmbedding R := by
    refine mp.measurable.measurableEmbedding (fun θ₁ θ₂ h => Subtype.ext ?_)
    have := congrArg (fun θ : Dir n => σ v (θ : X n)) h
    simpa [R,reflect_twice] using this
  have he : (∫⁻ y, g (chord z d (R y)) ∂Surf n) = ∫⁻ y, g (chord z d y) ∂Surf n :=
    mp.lintegral_comp_emb emb (fun y => g (chord z d y))
  rw [← he]
  refine lintegral_congr fun y => congrArg g ?_
  unfold chord
  rw [← (σ v).norm_map ((x : X n) - _),map_sub,map_smul,hv]

private def cylinderK (F : ℝ → ℝ → ℝ → ℝ) (x y : Dom n) :=
  F (x.1-y.1) x.1 (chord (x.1-y.1) x.2 y.2)

private def sliceK (F : ℝ → ℝ → ℝ → ℝ) (d : Dir n) (a : ℝ → ℝ) (p : Dom n) :=
  F p.1 (a p.1) (chord p.1 d p.2)

private def measurableK (F : ℝ → ℝ → ℝ → ℝ) :=
  Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)

private lemma meas_block (b : BareExponents n) : measurableK (blockK b) := by
  have u := (sol b).1.continuous.measurable
  have v := (sol b).2.continuous.measurable
  unfold measurableK blockK amp weight
  fun_prop

private lemma meas_slice {F : ℝ → ℝ → ℝ → ℝ} (m : measurableK F) (d : Dir n)
    {a : ℝ → ℝ} (ha : Continuous a) : Measurable (sliceK F d a) := by
  unfold measurableK at m
  exact m.comp (show Measurable (fun p : Dom n => (p.1,a p.1,chord p.1 d p.2)) by
    unfold chord; fun_prop)

/-- Both Schur integrals reduce to the same pole, with different time arguments. -/
private lemma transfer {F : ℝ → ℝ → ℝ → ℝ} (m : measurableK F) (d : Dir n) (B : ℝ)
    (bound : ∀ a : ℝ → ℝ, Continuous a →
      (∫⁻ p, ‖sliceK F d a p‖ₑ ∂cylVol n) ≤ ENNReal.ofReal B) :
    AEStronglyMeasurable (Function.uncurry (cylinderK F)) ((cylVol n).prod (cylVol n)) ∧
    (∀ᵐ x ∂cylVol n, ∫⁻ y, ‖cylinderK F x y‖ₑ ∂cylVol n ≤ ENNReal.ofReal B) ∧
    (∀ᵐ y ∂cylVol n, ∫⁻ x, ‖cylinderK F x y‖ₑ ∂cylVol n ≤ ENNReal.ofReal B) := by
  have hm : Measurable (Function.uncurry (cylinderK (n := n) F)) := by
    unfold measurableK at m
    exact m.comp (show Measurable (fun p : Dom n × Dom n =>
      (p.1.1-p.2.1,p.1.1,chord (p.1.1-p.2.1) p.1.2 p.2.2)) by unfold chord; fun_prop)
  refine ⟨hm.aestronglyMeasurable,ae_of_all _ fun x => ?_,ae_of_all _ fun y => ?_⟩
  · refine le_trans ?_ (bound (fun _ => x.1) continuous_const)
    have mx : Measurable (cylinderK F x) := hm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ mx.enorm.aemeasurable,
      lintegral_prod _ (meas_slice m d (continuous_const (y := x.1))).enorm.aemeasurable,
      ← lintegral_sub_left_eq_self (fun z => ∫⁻ y, ‖sliceK F d (fun _ => x.1) (z,y)‖ₑ ∂Surf n) x.1]
    exact le_of_eq (lintegral_congr fun s => pole_free (x.1-s) x.2 d (fun r => ‖F (x.1-s) x.1 r‖ₑ))
  · have ca : Continuous (fun z => z+y.1) := continuous_id.add continuous_const
    refine le_trans ?_ (bound _ ca)
    have my : Measurable (fun x => cylinderK F x y) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ my.enorm.aemeasurable,lintegral_prod _ (meas_slice m d ca).enorm.aemeasurable,
      ← lintegral_sub_right_eq_self (fun z => ∫⁻ x, ‖sliceK F d (fun z => z+y.1) (z,x)‖ₑ ∂Surf n) y.1]
    refine le_of_eq (lintegral_congr fun s => ?_)
    simp only [cylinderK,sliceK,sub_add_cancel]
    simp_rw [chord_symm (s-y.1) _ y.2]
    exact pole_free (s-y.1) y.2 d (fun r => ‖F (s-y.1) s r‖ₑ)

private def model (d : Dir n) (k l : ℝ) (p : Dom n) :=
  exp (-k*|p.1|) * chord p.1 d p.2 ^ (-l)

private lemma model_int (d : Dir n) {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (hn : l < n) :
    Integrable (model d k l) (cylVol n) := by
  have hn' : 1 ≤ n := by exact_mod_cast hl.trans hn
  have hm : Measurable (model d k l) := by unfold model chord; fun_prop
  have val (z : ℝ) : (∫ y, model d k l (z,y) ∂Surf n) =
      MovingPlanes.sphericalLag l k k (d : X n) z := by
    simp only [model,integral_const_mul,MovingPlanes.sphericalLag]
    have e : -k * |z| = -k * max z 0 - k * max (-z) 0 := by
      rcases le_total 0 z with h|h
      · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    rw [e]; rfl
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [volume.ae_ne 0] with z hz
    by_contra bad
    have pos := Unconditional.sphericalLag_pos_of_ne hn' (unit_dir d) (A := k) (B := k) hl hz
    rw [← val,integral_undef bad] at pos
    exact lt_irrefl _ pos
  · refine (TailsAndChart.spherical_subcritical (unit_dir d) hl hn hk hk).congr
      (ae_of_all _ fun z => ?_)
    rw [← val]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))).symm

private lemma upper [CompactSpace I] [Nonempty I] (h : Continuous (coordinates ∘ e))
    (d : Dir n) : ∃ D : Dom n → ℝ, Integrable D (cylVol n) ∧
      ∀ i (a : ℝ → ℝ), ∀ᵐ p ∂cylVol n, ‖sliceK (blockK (e i)) d a p‖ ≤ D p := by
  obtain ⟨M,hM,k,hk,b⟩ := amp_decay h
  have l := (rates e h).2.2.2.2
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty l.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty l.continuousOn
  have mi (j : I) := model_int d hk (e j).lam_pos
    (show (e j).lam < n from sub_lt_self _ (e j).hα_pos)
  refine ⟨_,((mi v).add (mi u)).const_mul M,fun i a => ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne 0)] with p hp
  have hr := chord_pos (z := p.1) hp d p.2
  let r := chord p.1 d p.2
  have hl : r ^ (-(e i).lam) ≤ r ^ (-(e v).lam) + r ^ (-(e u).lam) := by
    rcases le_total r 1 with a|a
    · exact (Real.rpow_le_rpow_of_exponent_ge hr a (neg_le_neg (hv (mem_univ i)))).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le a (neg_le_neg (hu (mem_univ i)))).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))
  simp only [sliceK,blockK,model,Pi.add_apply,← mul_add,← mul_assoc]
  rw [Real.norm_of_nonneg (mul_nonneg (((comparison _).2 _ _).1.le) (Real.rpow_nonneg hr.le _))]
  exact mul_le_mul (b _ _ _) hl (Real.rpow_nonneg hr.le _) (mul_pos hM (exp_pos _)).le

private theorem full_family [CompactSpace I] [Nonempty I] (h : Continuous (coordinates ∘ e))
    (d : Dir n) : ∃ C : I → Op n, Continuous C ∧
      ∀ i, Compactness.RepresentsGen (C i) (cylinderK (blockK (e i))) := by
  classical
  obtain ⟨D,hd,hb⟩ := upper h d
  have hi (i : I) (a : ℝ → ℝ) (ha : Continuous a) :=
    hd.mono' (meas_slice (meas_block (e i)) d ha).aestronglyMeasurable (hb i a)
  have existsC (i : I) : ∃ C : Op n, Compactness.RepresentsGen C (cylinderK (blockK (e i))) := by
    have b (a : ℝ → ℝ) (ha : Continuous a) :
        (∫⁻ p, ‖sliceK (blockK (e i)) d a p‖ₑ ∂cylVol n) ≤ ENNReal.ofReal (∫ p, D p ∂cylVol n) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hi i a ha)]
      exact ENNReal.ofReal_le_ofReal (integral_mono_ae (hi i a ha).norm hd (hb i a))
    obtain ⟨m,s,t⟩ := transfer (meas_block (e i)) d _ b
    exact ⟨_,Compactness.schurOp_representsGen m ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top s t⟩
  choose C hc using existsC
  refine ⟨C,?_,hc⟩
  rw [continuous_iff_continuousAt]
  intro i
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro u hu
  let F (j : ℕ) := fun z t r => blockK (e (u j)) z t r - blockK (e i) z t r
  have mf (j : ℕ) : measurableK (F j) := Measurable.sub (meas_block _) (meas_block _)
  have it (j : ℕ) (a : ℝ → ℝ) (ha : Continuous a) :
      Integrable (sliceK (F j) d a) (cylVol n) := (hi (u j) a ha).sub (hi i a ha)
  rw [tendsto_iff_norm_sub_tendsto_zero,Metric.tendsto_nhds]
  intro ε hε
  have ev : ∀ᶠ j in atTop, ∀ a : ℝ → ℝ, Continuous a →
      (∫ p, ‖sliceK (F j) d a p‖ ∂cylVol n) ≤ ε / 2 := by
    by_contra! bad
    obtain ⟨φ,hφ,badφ⟩ := exists_seq_forall_of_frequently bad
    choose a ca ha using badφ
    have hlim : Tendsto (fun j => ∫ p, ‖sliceK (F (φ j)) d (a j) p‖ ∂cylVol n)
        atTop (𝓝 (∫ _ : Dom n, (0:ℝ) ∂cylVol n)) := by
      apply tendsto_integral_of_dominated_convergence (fun p => D p + D p)
        (fun j => (it (φ j) _ (ca j)).norm.aestronglyMeasurable) (hd.add hd)
      · intro j
        filter_upwards [hb (u (φ j)) (a j),hb i (a j)] with p hp hq
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add hp hq)
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne 0)] with p hp
        have v := (block_lim h (hu.comp hφ) (fun j => a j p.1) p.1
          (chord_pos hp d p.2)).norm
        rw [norm_zero] at v
        exact v
    rw [integral_zero] at hlim
    obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
    exact (ha j).not_ge hj.le
  filter_upwards [ev] with j hj
  have b (a : ℝ → ℝ) (ha : Continuous a) :
      (∫⁻ p, ‖sliceK (F j) d a p‖ₑ ∂cylVol n) ≤ ENNReal.ofReal (ε/2) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (it j a ha)]
    exact ENNReal.ofReal_le_ofReal (hj a ha)
  obtain ⟨m,s,t⟩ := transfer (mf j) d _ b
  have sub : Compactness.RepresentsGen (C (u j) - C i) (cylinderK (F j)) :=
    Compactness.representsGen_sub (hc _) (hc _)
  have le := Compactness.norm_le_of_representsGen_schur sub m
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top s t
  rw [ENNReal.toReal_ofReal (half_pos hε).le,Real.sqrt_mul_self (half_pos hε).le] at le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact le.trans_lt (half_lt_self hε)

open private exp_row from HlsLean.Foundations.EdgeExtraction

private lemma envelope_int {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => t^2 * ((1+|t|) * exp (-k*|t|))) := by
  refine ((exp_row (half_pos hk) 1 2 (by norm_num)).add
    (exp_row (half_pos hk) 1 3 (by norm_num))).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply,one_mul,← Real.exp_nat_mul,Nat.cast_ofNat,Real.rpow_two,
    show |t| ^ (3:ℝ) = |t| ^ (3:ℕ) by simp,
    show 2 * (-(k/2)*|t|) = -k*|t| by ring]
  rw [show |t|^3 = |t|^2*|t| by ring,sq_abs]
  ring

private def slow (A B P Q : ℝ) :=
  min (min (min B (Q*A)) (min A (Q*B))) (min (min A (P*B)) (min B (P*A)))

private lemma decay [CompactSpace I] [Nonempty I] (hn : 1 ≤ n)
    (h : Continuous (coordinates ∘ e)) :
    ∃ k > 0, ∃ B > 0, ∀ i t,
      (sol (e i)).1 t ≤ B * ((1+|t|) * exp (-k*|t|)) ∧
      (sol (e i)).2 t ≤ B * ((1+|t|) * exp (-k*|t|)) := by
  obtain ⟨a,b,p,q,l⟩ := rates e h
  have T := TailsAndChart.spherical_tails (p := eqn ∘ e) (Z := sol ∘ e)
    (l := fun i => (e i).lam) (SecantSpectrum.standardPole_unit hn)
    (fun i => (e i).A_pos) (fun i => (e i).B_pos)
    (fun i => ⟨(e i).P_pos,(e i).Q_pos,(e i).PQ_gt_one⟩) a b p q
    (fun i => (e i).lam_pos) (fun i => sub_lt_self _ (e i).hα_pos) l
    (fun _ _ _ => rfl) (cont_sol h) (fun i => solution (e i))
  obtain ⟨_,_,B,hB,bound⟩ := T.2
  let k := fun i => slow ((e i).a-(e i).β) ((e i).b-(e i).γ) (e i).P (e i).Q
  have hc : Continuous k := by unfold k slow; fun_prop
  obtain ⟨j,_,hj⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hk : 0 < k j := by
    have A := (e j).A_pos
    have B := (e j).B_pos
    have P := (e j).P_pos
    have Q := (e j).Q_pos
    unfold k slow
    positivity
  refine ⟨k j,hk,B,hB,fun i t => ?_⟩
  have hmin : k j ≤ k i := hj (mem_univ i)
  simp only [k,slow,le_min_iff] at hmin
  have aux {d b : ℝ} (hl : k j ≤ d ∧ k j ≤ b) :
      TailsAndChart.tail d b |t| ≤ (1+|t|) * exp (-k j*|t|) :=
    (TailsAndChart.tail_sandwich (le_max_left 1 (d-b)) (le_max_right _ _) (abs_nonneg t)).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_min hl.1 hl.2)) (abs_nonneg _))) (by positivity))
  have x := (bound i t).1.2
  have y := (bound i t).2.2
  refine ⟨x.trans (mul_le_mul_of_nonneg_left ?_ hB.le),y.trans (mul_le_mul_of_nonneg_left ?_ hB.le)⟩
  · simp only [TailsAndChart.sharp]
    split
    · next ht => simpa only [abs_of_nonneg ht] using! aux hmin.1.1
    · next ht => simpa only [abs_of_neg (lt_of_not_ge ht)] using! aux hmin.1.2
  · simp only [TailsAndChart.sharp]
    split
    · next ht => simpa only [abs_of_nonneg ht] using! aux hmin.2.1
    · next ht => simpa only [abs_of_neg (lt_of_not_ge ht)] using! aux hmin.2.2

omit [FirstCountableTopology I] in
private lemma scalar_moments [CompactSpace I] [Nonempty I] {k B : ℝ} (hk : 0 < k)
    {u : I → C₀(ℝ, ℝ)} {P : I → ℝ}
    (hu : Continuous u) (hp : Continuous P) (pu : ∀ i t, 0 < u i t) (pp : ∀ i, 0 < P i)
    (b : ∀ i t, u i t ≤ B * ((1+|t|) * exp (-k*|t|))) :
    ∃ M : ℝ, ∀ i, Integrable (fun t : ℝ => t^2 * u i t ^ (P i+1)) ∧
      (∫ t : ℝ, t^2 * u i t ^ (P i+1)) ≤ M := by
  have f := ((continuous_const (y := (1:ℝ))).add hu.norm).rpow hp
    (fun i => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne')
  obtain ⟨j,_,hj⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuousOn
  let D := (1+‖u j‖) ^ P j
  let g := fun t : ℝ => (D*B) * (t^2 * ((1+|t|) * exp (-k*|t|)))
  have gi : Integrable g := (envelope_int hk).const_mul _
  refine ⟨∫ t, g t,fun i => ?_⟩
  let F := fun t : ℝ => t^2 * u i t ^ (P i+1)
  have pos (t) : 0 ≤ F t := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (pu i t).le _)
  have dom (t) : F t ≤ g t := by
    have x : u i t ≤ 1+‖u i‖ := (le_abs_self _).trans
      (((u i).toBCF.norm_coe_le_norm _).trans (le_add_of_nonneg_left zero_le_one))
    have d : u i t ^ P i ≤ D :=
      (Real.rpow_le_rpow (pu i t).le x (pp i).le).trans (hj (mem_univ i))
    unfold F g
    rw [Real.rpow_add_one (pu i t).ne']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul d (b i t) (pu i t).le
      (by unfold D; positivity)) (sq_nonneg _)).trans_eq ?_
    ring
  have hi : Integrable F := by
    have := (u i).continuous.measurable
    exact gi.mono' (show Measurable F by unfold F; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (pos t)]; exact dom t)
  exact ⟨hi,integral_mono hi gi dom⟩

private def energy (b : BareExponents n) := ∫ t, (sol b).1 t ^ (b.P+1)
private lemma energy_spec (b : BareExponents n) :
    0 < energy b ∧ energy b = ∫ t, (sol b).2 t ^ (b.Q+1) :=
  (fiber_regular_and_energy (toBare b).toGlobal (solution b)).2.2.2.2.2.2

private lemma cont_energy (h : Continuous (coordinates ∘ e)) : Continuous (energy ∘ e) := by
  rw [continuous_iff_continuousAt]
  intro i
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro a ha
  have ht := (Thm6IFT.total_limit (e := toBare (e i)) (d := toBare ∘ e ∘ a)
    ((h.tendsto i).comp ha)).div_const (area n)
  have he (b : BareExponents n) : Thm6IFT.total (toBare b) / area n = energy b :=
    mul_div_cancel_left₀ _ (Unconditional.surface_real_univ_pos b.hn).ne'
  rw [he] at ht
  exact ht.congr (fun j => he _)

set_option quotPrecheck false in local notation "Moments" => (fun (e : BareExponents _) (u : Cyl)
    (a B : ℝ) =>
  let S := ∫ t, u.1 t ^ (e.P+1)
  ‖u.1‖ ≤ B ∧ ‖u.2‖ ≤ B ∧ a ≤ S ∧ S ≤ B ∧ S = (∫ t, u.2 t ^ (e.Q+1)) ∧
    Integrable (fun t : ℝ => t^2 * u.1 t ^ (e.P+1)) ∧
    Integrable (fun t : ℝ => t^2 * u.2 t ^ (e.Q+1)) ∧
    ((∫ t : ℝ, t^2 * u.1 t ^ (e.P+1)) + (∫ t : ℝ, t^2 * u.2 t ^ (e.Q+1))) / S ≤ B)

private theorem uniform [CompactSpace I] [Nonempty I] (hn : 1 ≤ n)
    (h : Continuous (coordinates ∘ e)) :
    ∃ a > 0, ∃ C ≥ a, ∀ i, Moments (e i) (sol (e i)) a C := by
  obtain ⟨k,hk,B,_,b⟩ := decay hn h
  obtain ⟨_,_,p,q,_⟩ := rates e h
  have u := (cont_sol h).fst
  have v := (cont_sol h).snd
  obtain ⟨M,m⟩ := scalar_moments hk u p (fun i t => (positive _ _).1) (fun i => (e i).P_pos)
    (B := B) (fun i t => (b i t).1)
  obtain ⟨N,l⟩ := scalar_moments hk v q (fun i t => (positive _ _).2) (fun i => (e i).Q_pos)
    (B := B) (fun i t => (b i t).2)
  have w := cont_energy h
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMinOn univ_nonempty w.continuousOn
  let a := energy (e r)
  have ha : 0 < a := (energy_spec _).1
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((u.norm.max v.norm).max w).continuousOn
  let D := max (max ‖(sol (e s)).1‖ ‖(sol (e s)).2‖) (energy (e s))
  let C := max a (max D ((M+N)/a))
  have ac : a ≤ C := le_max_left _ _
  refine ⟨a,ha,C,ac,fun i => ?_⟩
  have lo : a ≤ energy (e i) := hr (mem_univ i)
  have hi : max (max ‖(sol (e i)).1‖ ‖(sol (e i)).2‖) (energy (e i)) ≤ C :=
    (show _ ≤ D from hs (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [max_le_iff,max_le_iff] at hi
  refine ⟨hi.1.1,hi.1.2,lo,hi.2,(energy_spec _).2,(m i).1,(l i).1,?_⟩
  apply (div_le_iff₀ (energy_spec (e i)).1).mpr
  have le : (M+N)/a ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact (add_le_add (m i).2 (l i).2).trans (((div_le_iff₀ ha).mp le).trans
    (mul_le_mul_of_nonneg_left lo (ha.le.trans ac)))

/-- The compact set contains only exponent coordinates. The operator acts
on the full product of the line with the unit sphere, with no restriction
on the angular dependence of the input. The two second moments are
normalized by the common one-dimensional mass. -/
theorem pure_prop_7_morse_comp_full (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : X n, ‖d‖ = 1 ∧ ∀ K : Set (coordinateDomain n), IsCompact K →
      let e := fun i : K => (coordinateEquiv n).symm i.val
      let μ := (volume : Measure ℝ).prod (volume : Measure (X n)).toSphere
      let kernel (b : BareExponents n) (u : Cyl)
          (x y : ℝ × Metric.sphere (0 : X n) 1) :=
        let z := x.1 - y.1
        u.1 x.1 ^ ((b.P-1)/2) *
          exp (-(b.b-b.γ) * max z 0 - (b.a-b.β) * max (-z) 0) *
          u.2 y.1 ^ ((b.Q-1)/2) *
          ‖(x.2 : X n) - exp (-|z|) • (y.2 : X n)‖ ^ (-b.lam)
      IsCompact {p : K × Cyl | StableAt n d (e p.1) p.2} ∧
      (∃ a > 0, ∃ B ≥ a, ∀ i u, StableAt n d (e i) u → Moments (e i) u a B) ∧
      ∃ C : K → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ), Continuous C ∧
        (∀ i u, StableAt n d (e i) u → ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
          Integrable (fun y => kernel (e i) u x y * f y) μ ∧
          C i f x = ∫ y, kernel (e i) u x y * f y ∂μ) ∧
        ∀ (i : K) (a : ℕ → K) (x : ℕ → Cyl), Tendsto a atTop (𝓝 i) →
          (∀ j, StableAt n d (e (a j)) (x j)) →
          ∃ u : Cyl, StableAt n d (e i) u ∧ Tendsto x atTop (𝓝 u) ∧
            0 < (∫ t, u.1 t ^ ((e i).P+1)) ∧
            (∫ t, u.1 t ^ ((e i).P+1)) = ∫ t, u.2 t ^ ((e i).Q+1) ∧
            Tendsto (fun j => ∫ t, (x j).1 t ^ ((e (a j)).P+1))
              atTop (𝓝 (∫ t, u.1 t ^ ((e i).P+1))) ∧
            Tendsto (fun j => ∫ t, (x j).2 t ^ ((e (a j)).Q+1))
              atTop (𝓝 (∫ t, u.2 t ^ ((e i).Q+1))) ∧
            Tendsto (fun j => ‖C (a j) - C i‖) atTop (𝓝 0) := by
  refine ⟨_,SecantSpectrum.standardPole_unit hn,?_⟩
  intro K hk e μ kernel
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have he : Continuous (coordinates ∘ e) := by
    have eq : coordinates ∘ e = fun i : K => i.val.val :=
      funext fun i => congrArg Subtype.val ((coordinateEquiv n).apply_symm_apply i.val)
    rw [eq]
    exact continuous_subtype_val.subtype_val
  have pc := cont_sol he
  constructor
  · have h := isCompact_range (continuous_id.prodMk pc)
    convert h using 1
    ext p
    change StableAt n (SecantSpectrum.standardPole n) (e p.1) p.2 ↔ ∃ i : K, (i,sol (e i)) = p
    rw [stable_iff]
    exact ⟨fun h => ⟨p.1,Prod.ext rfl h.symm⟩,by rintro ⟨i,rfl⟩; rfl⟩
  cases isEmpty_or_nonempty K with
  | inl empty =>
    exact ⟨⟨1,one_pos,1,le_rfl,fun i => isEmptyElim i⟩,
      fun _ => 0,continuous_const,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr inst =>
    obtain ⟨a,ha,B,hB,bd⟩ := uniform hn he
    let d : Dir n := ⟨SecantSpectrum.standardPole n,by
      simpa [Metric.mem_sphere] using SecantSpectrum.standardPole_unit hn⟩
    obtain ⟨C,hC,rep⟩ := full_family he d
    refine ⟨⟨a,ha,B,hB,?_⟩,C,hC,?_,?_⟩
    · intro i u hu
      rw [(stable_iff _ _).mp hu]
      exact bd i
    · intro i u hu f
      rw [(stable_iff _ _).mp hu]
      have eq : kernel (e i) (sol (e i)) = cylinderK (n := n) (blockK (e i)) := by
        funext x y
        unfold cylinderK blockK amp
        rw [sub_sub_cancel]
        rfl
      rw [show Thm6IFT.profile (toBare (e i)) = sol (e i) from rfl,eq]
      exact rep i f
    · intro i s x hs hx
      have eq : x = sol ∘ e ∘ s := funext fun j => (stable_iff _ _).mp (hx j)
      subst x
      have ht := ((cont_energy he).tendsto i).comp hs
      refine ⟨sol (e i),(stable_iff _ _).mpr rfl,(pc.tendsto i).comp hs,
        (energy_spec _).1,(energy_spec _).2,ht,?_,
        tendsto_iff_norm_sub_tendsto_zero.mp ((hC.tendsto i).comp hs)⟩
      rw [← (energy_spec (e i)).2]
      exact ht.congr (fun j => (energy_spec _).2)

end Cylinder

/-! ## Kernel postulates and recursive audit of the four public types -/
open Lean Meta in
set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let names := #[``pure_lem_3_general_monotone_weights, ``pure_prop_2_tails_uniform,
    ``pure_prop_5_full_angular_spectrum, ``pure_prop_7_morse_comp_full]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.map₂ do
    if let .axiomInfo _ := ci then throwError "Local axiom {n}"
    if (`HlsLean.FinalPolishB).isPrefixOf n && ci.isTheorem && !names.contains n then
      -- Lean may factor a subproof out of the proof term of an export.
      unless n.isInternal && names.any (fun t => t.isPrefixOf n) do
        throwError "Unregistered public theorem {n}"
      for a in (← Lean.collectAxioms n) do
        unless allowed.contains a do throwError "Forbidden axiom {a} in {n}"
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

end HlsLean.FinalPolishB
