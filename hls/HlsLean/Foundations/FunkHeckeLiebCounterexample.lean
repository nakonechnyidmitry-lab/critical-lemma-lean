import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.LocalBianchiEgnell
import HlsLean.Foundations.Theorem6IFTCompletion
import HlsLean.Foundations.ConformalAndEndpointLimit
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Analytic.IsolatedZeros
import Lean.Util.CollectAxioms

/-!
# The Lieb diagonal and the first three spherical degrees

The order is α = 3 and the singularity is λ = 1. Thus p = 8/7,
P = 7. The conditional operator fixes constants. We compute its action
on the stereographic image of the physical probability, retaining the
singular kernel in both integral formulas.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ContDiff ZeroAtInfty RealInnerProductSpace InnerProduct

namespace HlsLean.FunkHeckeEx
open PureBare PureBareCoreEquiv

/-! ## One germ for the regularity and curvature assertions -/

private theorem curvature {n : ℕ} (e : BareExponents n) (L : Coordinates → ℝ)
    (hd : ContDiffAt ℝ ∞ L (coordinates e))
    (he : ∀ᶠ y in 𝓝 (coordinates e), ∀ d : BareExponents n, coordinates d = y →
      L y = log (sharpSWConstant d).toReal) :
    HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (coordinates e)) (coordinates e) ∧
    ∀ v : Coordinates, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) (coordinates e) v v := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ L) (coordinates e) := hd.fderiv_right (by decide)
  refine ⟨h₁.differentiableAt_one.hasFDerivAt,
    SmoothAnalytic.hessian_of_extension (toBare e) L (hd.of_le (by decide)) ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with y hy hmem
  obtain ⟨d,rfl⟩ := hmem
  exact (hy (ofBare d) rfl).trans (SmoothAnalytic.logValue_coord d).symm

set_option maxHeartbeats 1800000 in
/-- Joint regularity, including the normal derivatives at a face. At
nonresonant points the same witnesses are analytic. Physical norms on
the unweighted face use fixed exponents at the base point. On the entire
open Lieb diagonal we give the value and two formulas for the curvature. -/
theorem pure_theorem_6_unified_with_lieb_diagonal {n : ℕ} (e : BareExponents n) :
    let y₀ := coordinates e
    let A := e.a - e.β
    let B := e.b - e.γ
    let regular := e.Q * B ≠ A ∧ e.Q * A ≠ B ∧ e.P * A ≠ B ∧ e.P * B ≠ A
    (∃ ε > 0, ∃ (C L : Coordinates → ℝ) (H : Coordinates → Cyl),
      ContDiffAt ℝ ∞ C y₀ ∧ ContDiffAt ℝ ∞ L y₀ ∧ ContDiffAt ℝ ∞ H y₀ ∧
      (regular → AnalyticAt ℝ C y₀ ∧ AnalyticAt ℝ L y₀ ∧ AnalyticAt ℝ H y₀) ∧
      L = log ∘ C ∧
      (HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y₀) y₀ ∧
        ∀ v : Coordinates, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y₀ v v) ∧
      ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n, coordinates d = y →
        C y = (sharpSWConstant d).toReal ∧ L y = log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ, ℝ)) (U V F G : RF n),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧ MedianOne d F ∧
          (∫ t in Iio (0 : ℝ), u t ^ (d.P + 1)) = (∫ t in Ioi (0 : ℝ), u t ^ (d.P + 1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = exp (ε * |t|) * u t ∧
            (H y).2 t = exp (ε * |t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = exp t →
            u t = exp (d.a * t) * U x ∧ v t = exp (d.b * t) * V x) ∧
    (IsUnweightedSymmetric e →
      letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
      ∃ (U V F G : Coordinates → C₀(X n,ℝ))
        (U₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.P+1)) (volume : Measure (X n)))
        (V₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.Q+1)) (volume : Measure (X n)))
        (F₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.p) (volume : Measure (X n)))
        (G₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.q) (volume : Measure (X n))),
        ContDiffAt ℝ ∞ U y₀ ∧ ContDiffAt ℝ ∞ V y₀ ∧
        ContDiffAt ℝ ∞ F y₀ ∧ ContDiffAt ℝ ∞ G y₀ ∧
        ContDiffAt ℝ ∞ U₀ y₀ ∧ ContDiffAt ℝ ∞ V₀ y₀ ∧
        ContDiffAt ℝ ∞ F₀ y₀ ∧ ContDiffAt ℝ ∞ G₀ y₀ ∧
        ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n, coordinates d = y → IsUnweightedSymmetric d →
          IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
          IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧ MedianOne d (F y) ∧
          (U₀ y : RF n) =ᵐ[volume] U y ∧ (V₀ y : RF n) =ᵐ[volume] V y ∧
          (F₀ y : RF n) =ᵐ[volume] F y ∧ (G₀ y : RF n) =ᵐ[volume] G y) ∧
    (let J := Ioo (0:ℝ) (n:ℝ)
     let C := fun a => if ha : a ∈ J then
        (sharpSWConstant (liebDiagonalExponents n e.hn a ha.1 ha.2)).toReal else 0
     let L := fun a => log (C a)
     AnalyticOnNhd ℝ C J ∧ AnalyticOnNhd ℝ L J ∧
     ContDiffOn ℝ ∞ C J ∧ ContDiffOn ℝ ∞ L J ∧
     ∀ a ∈ J,
       let p := a/2
       let q := (n:ℝ)/2
       let μ := volume.withDensity fun x =>
         ENNReal.ofReal ((Gamma p * Gamma q / Gamma (p+q))⁻¹ *
           (Ioo (0:ℝ) 1).indicator (fun t => t^(p-1) * (1-t)^(q-1)) x)
       let R := fun k : ℕ => 1 / (p+k)^2 - 1 / (p+q+k)^2
       C a = π ^ (((n:ℝ)-a)/2) * Gamma p / Gamma (((n:ℝ)+a)/2) *
         (Gamma n / Gamma q) ^ (a/n) ∧
       Summable R ∧ (∀ k, 0 < R k) ∧
       deriv (deriv L) a = (1/4:ℝ) * ∑' k, R k ∧
       deriv (deriv L) a = (1/4:ℝ) * ∫ x, (log x - ∫ t, log t ∂μ)^2 ∂μ ∧
       0 < deriv (deriv L) a) := by
  intro y₀ A B regular
  obtain ⟨smooth,physical⟩ := Thm6IFT.bare_theorem_6_joint_smooth_Cinfty (toBare e)
  refine ⟨?_,?_,ConformalEndpoint.bare_diagonal_hessian_exact e.hn⟩
  · by_cases h : regular
    · obtain ⟨ε,pos,C,L,H,hc,hl,hh,eq,near⟩ :=
        Thm6IFT.bare_theorem_6_off_resonance_analytic (toBare e) h
      exact ⟨ε,pos,C,L,H,hc.contDiffAt,hl.contDiffAt,hh.contDiffAt,fun _ => ⟨hc,hl,hh⟩,
        eq,curvature e L hl.contDiffAt (near.mono fun _ k d hd => (k (toBare d) hd).2.1),
        near.mono fun _ k d => k (toBare d)⟩
    · obtain ⟨ε,pos,C,L,H,hc,hl,hh,eq,near⟩ := smooth
      exact ⟨ε,pos,C,L,H,hc,hl,hh,fun r => (h r).elim,eq,
        curvature e L hl (near.mono fun _ k d hd => (k (toBare d) hd).2.1),
        near.mono fun _ k d => k (toBare d)⟩
  · intro hw
    obtain ⟨U,V,F,G,U₀,V₀,F₀,G₀,hu,hv,hf,hg,hu₀,hv₀,hf₀,hg₀,near⟩ := physical hw.1 hw.2
    exact ⟨U,V,F,G,U₀,V₀,F₀,G₀,hu,hv,hf,hg,hu₀,hv₀,hf₀,hg₀,
      near.mono fun _ h d hd w => h (toBare d) hd w.1 w.2⟩

/-! ## The physical concentration bound, including the limit of the ratios -/

open private cn from HlsLean.Foundations.LocalBianchiEgnell

private theorem concentration {n : ℕ} (e : BareExponents n) :
    let κ := fun p : ℝ => min 1 (p-1) / p
    let k := min (κ e.p) (κ e.q)
    let D := bianchiEgnellDeficit e
    let d := bareMazurDistSq e
    ((cn (toBare e) : EReal) ≤ c_loc e ∧ c_loc e ≤ (k : EReal)) ∧
      ∃ z : ℕ → RF n × RF n,
        (∀ j, UnitNonneg e (z j).1 (z j).2 ∧
          (∃ F G, IsBareExtremal e F G ∧ ((z j).1 = F ∨ (z j).2 = G)) ∧
          0 < d (z j).1 (z j).2) ∧
        Tendsto (fun j => d (z j).1 (z j).2) atTop (𝓝 0) ∧
        Tendsto (fun j => D (z j).1 (z j).2 / d (z j).1 (z j).2) atTop (𝓝 k) := by
  intro κ k D d
  have paper := LocalBE.bare_local_bianchi_egnell_exact_nonneg (toBare e)
  obtain ⟨z,hz,hd,hq⟩ := paper.1.2.2
  have hu (j) : UnitNonneg e (z j).1 (z j).2 := by
    obtain ⟨⟨⟨a,b,c,f⟩,g,h⟩,_⟩ := (hz j).1
    exact ⟨a,b,g,h,c,f⟩
  refine ⟨⟨?_,?_⟩,z,fun j => ⟨hu j,(hz j).1.2,(hz j).2⟩,hd,hq⟩
  · by_contra! bad
    obtain ⟨u,hu,hu'⟩ := EReal.exists_between_coe_real bad
    obtain ⟨δ,p,b⟩ := paper.2.2.2.1 (cn (toBare e)-u) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hu'))
    change ∀ z, _ → _ → _ → (cn (toBare e) - (cn (toBare e) - u)) * _ ≤ _ at b
    rw [sub_sub_cancel] at b
    apply hu.not_ge
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (Real.sqrt_pos.mpr p))] with τ hτ
    apply le_sInf
    rintro _ ⟨f,g,⟨hm,hn,hf,hg,hp,hq'⟩,hp',ht,rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hp').mpr
      (b (f,g) ⟨⟨hm,hn,hp,hq'⟩,hf,hg⟩ hp'
        ((Real.sqrt_lt_sqrt_iff hp'.le).mp (lt_of_le_of_lt (mem_Iic.mp ht) hτ))))
  · apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    apply ge_of_tendsto (EReal.tendsto_coe.mpr hq)
    filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos (mem_Ioi.mp hτ)))] with j hj
    exact sInf_le ⟨_,_,hu j,(hz j).2,(Real.sqrt_le_left (mem_Ioi.mp hτ).le).mpr hj.le,rfl⟩

/-! ## Stereographic projection and inversion -/

private abbrev E := WithLp 2 (X 4 × ℝ)
private def b (x : X 4) : ℝ := 1 + ‖x‖^2
private theorem bp (x : X 4) : 0 < b x := by unfold b; positivity
private def S (x : X 4) : E := WithLp.toLp 2 ((2 / b x) • x, 1 - 2 / b x)
private def N : E := WithLp.toLp 2 (0,1)

private theorem contS : Continuous S := by
  refine (WithLp.prod_continuous_toLp 2 (X 4) ℝ).comp ?_
  exact ((continuous_const.div (show Continuous b by unfold b; fun_prop)
    (fun x => (bp x).ne')).smul continuous_id).prodMk
      (continuous_const.sub (continuous_const.div (show Continuous b by unfold b; fun_prop)
        (fun x => (bp x).ne')))

private theorem unitS (x : X 4) : ‖S x‖ = 1 := by
  have p := bp x
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,WithLp.prod_norm_sq_eq_of_L2]
  simp only [S,WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  unfold b
  ring

private theorem unitN : ‖N‖ = 1 := by simp [N]

private theorem chord (x y : X 4) :
    ‖S x - S y‖ = 2 * ‖x-y‖ / (√(b x) * √(b y)) := by
  have p := bp x
  have q := bp y
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,unitS,unitS,
    div_pow,mul_pow,mul_pow,Real.sq_sqrt p.le,Real.sq_sqrt q.le,norm_sub_sq_real]
  simp only [S,WithLp.prod_inner_apply,real_inner_smul_left,
    real_inner_smul_right,Real.inner_apply]
  field_simp
  unfold b
  ring

private theorem chordN (y : X 4) : ‖N - S y‖ = 2 / √(b y) := by
  have p := bp y
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,unitN,unitS,
    div_pow,Real.sq_sqrt p.le]
  simp only [N,S,WithLp.prod_inner_apply,inner_zero_left,Real.inner_apply]
  ring

open SmallWeightAndStrip
open private reflect radius radius_sq inversion_weight reflect_invariant
  from HlsLean.Foundations.SmallWeightAndStrip

private def R (c : X 4) := (ℝ ∙ (WithLp.toLp 2 (c,(-1:ℝ)) : E))ᗮ.reflection

private theorem flip (c : X 4) (z : E) :
    R c z = z - (2 * ((⟪c,z.fst⟫ - z.snd) / b c)) • (WithLp.toLp 2 (c,(-1:ℝ)) : E) := by
  rw [R,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    neg_sub,two_smul,← two_smul ℝ,smul_smul,RCLike.ofReal_real_eq_id,id_eq,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [WithLp.prod_inner_apply,b,sub_eq_add_neg,add_comm]

private theorem pole (c : X 4) : R c N = S c := by
  rw [flip]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [S,N,div_eq_mul_inv,sub_eq_add_neg]

private theorem inversion {c y : X 4} (h : y ≠ c) : S (reflect c y) = R c (S y) := by
  let k := (radius c / dist y c)^2
  have dk : k * ‖y-c‖^2 = b c := by
    rw [← dist_eq_norm,show k = _ from div_pow _ _ 2,
      div_mul_cancel₀ _ (pow_ne_zero 2 (dist_pos.mpr h).ne'),radius_sq]
    rfl
  have pk : 0 < k := by
    have : 0 < radius c := by unfold radius; positivity
    exact pow_pos (div_pos this (dist_pos.mpr h)) _
  have eq : b (reflect c y) = k * b y := inversion_weight h
  have pc := bp c
  have py := bp y
  have coeff : 2 * ((⟪c,(S y).fst⟫ - (S y).snd) / b c) =
      2 / b y - 2 / (k * b y) := by
    simp only [S,WithLp.toLp_fst,WithLp.toLp_snd,real_inner_smul_right]
    rw [norm_sub_sq_real,real_inner_comm c y] at dk
    field_simp
    unfold b at dk ⊢
    linear_combination -dk
  rw [flip,coeff]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (2 / b (reflect c y)) • (k • (y-c) + c) =
      (2 / b y) • y - (2 / b y - 2 / (k * b y)) • c
    rw [eq,smul_add,smul_smul,show 2 / (k * b y) * k = 2 / b y by field_simp,
      smul_sub,sub_smul]
    abel
  · change 1 - 2 / b (reflect c y) = 1 - 2 / b y - (2 / b y - 2 / (k * b y)) * (-1)
    rw [eq]
    ring

private def avg (g : E → ℝ) := ∫ y, conformal y * g (S y)

private theorem horizontal (v : E) (hv : v.snd = 0) (y : X 4) :
    (ℝ ∙ v)ᗮ.reflection (S y) = S ((ℝ ∙ v.fst)ᗮ.reflection y) := by
  have h : b ((ℝ ∙ v.fst)ᗮ.reflection y) = b y := by simp [b]
  unfold S
  rw [h,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    neg_sub,neg_sub,two_smul,two_smul]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [WithLp.ofLp_fst,WithLp.sub_fst,WithLp.add_fst,WithLp.smul_fst,
      WithLp.toLp_fst,WithLp.prod_inner_apply,WithLp.ofLp_snd,hv,
      RCLike.ofReal_real_eq_id,id_eq,WithLp.prod_norm_sq_eq_of_L2,norm_zero,zero_pow (by decide : 2 ≠ 0),
      inner_zero_left,add_zero,real_inner_smul_right,smul_sub,smul_add,smul_smul,mul_div_assoc]
  · simp [hv]

private theorem invariantReflection (v : E) (g : E → ℝ) :
    avg g = avg (fun z => g ((ℝ ∙ v)ᗮ.reflection z)) := by
  by_cases hv : v.snd = 0
  · let T := (ℝ ∙ v.fst)ᗮ.reflection
    unfold avg
    rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y => conformal y * g (S y))]
    simp only [horizontal v hv,conformal,bubble,T.norm_map,T]
  · let c := (-v.snd)⁻¹ • v.fst
    have hv' : (ℝ ∙ v) = ℝ ∙ (WithLp.toLp 2 (c,(-1:ℝ)) : E) := by
      have h : (-v.snd)⁻¹ • v = (WithLp.toLp 2 (c,(-1:ℝ)) : E) := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · change (-v.snd)⁻¹ * v.snd = -1
          field_simp
      rw [← h,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by simp [hv]))]
    have swap (U V : Submodule ℝ E) (he : U = V) : Uᗮ.reflection = Vᗮ.reflection := by
      subst V
      rfl
    rw [swap _ _ hv']
    refine (reflect_invariant (n := 4) (by decide) c (fun y => g (S y))).trans
      (integral_congr_ae ?_)
    filter_upwards [volume.ae_ne c] with y hy
    rw [inversion hy]
    rfl

/-- Orthogonal invariance of the actual pushforward. No choice of a
rotation-invariant measure is made in the calculation of the moments. -/
private theorem invariant (T : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) :
    avg g = avg (fun z => g (T z)) := by
  obtain ⟨l,hl,rfl⟩ := T.reflections_generate_dim
  clear hl
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (invariantReflection a g).trans (ih _)

/-! ## North pole row and its first two moments -/

open ConformalEndpoint
open private mass_eval from HlsLean.Foundations.ConformalAndEndpointLimit

private def w (s : ℝ) (y : X 4) := b y ^ (-s)
private def M (s : ℝ) := ∫ y, w s y
private abbrev r : ℝ := 7/2
private abbrev W := w r
private abbrev Z := bubbleMass 4

private theorem massFormula {s : ℝ} (h : 2 < s) : M s = π^2 * Gamma (s-2) / Gamma s := by
  have h₄ : ((4 : ℕ) : ℝ)/2 < s := by norm_num; exact h
  simpa only [M,w,b,show ((4:ℕ):ℝ)/2 = 2 by norm_num,Real.rpow_two] using
    (mass_eval (n := 4) h₄)

private theorem massStep {s : ℝ} (h : 2 < s) :
    M (s+1) = (s-2)/s * M s := by
  rw [massFormula (show 2 < s+1 by linarith),massFormula h,
    show s+1-2=s-2+1 by ring,Real.Gamma_add_one (by linarith : s-2 ≠ 0),
    Real.Gamma_add_one (by linarith : s ≠ 0)]
  rw [div_mul_div_comm]
  congr 1
  ring

private theorem posM : 0 < M r := by
  rw [massFormula (by norm_num [r] : 2 < r)]
  have h := Gamma_pos_of_pos (show 0 < r-2 by norm_num [r])
  have k := Gamma_pos_of_pos (show 0 < r by norm_num [r])
  positivity

private theorem iw {s : ℝ} (h : 2 < s) : Integrable (w s) := by
  unfold w b
  simpa only [show -(2*s)/2 = -s by ring] using
    (integrable_rpow_neg_one_add_norm_sq (E := X 4) (μ := volume) (r := 2*s)
      (by rw [finrank_euclideanSpace_fin]; push_cast; linarith))

private theorem wstep (s : ℝ) (y : X 4) : w (s+1) y = w s y / b y := by
  rw [w,w,neg_add,Real.rpow_add (bp y),Real.rpow_neg_one,div_eq_mul_inv]

private theorem boundS {g : E → ℝ} (h : Continuous g) :
    Integrable (fun y => W y * g (S y)) := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn h.continuousOn
  exact (iw (s := r) (by norm_num [r])).mul_bdd (h.comp contS).aestronglyMeasurable
    (ae_of_all _ fun y => hB (S y) (by simp [unitS]))

private theorem latMoments :
    (∫ y, W y * (S y).snd) = M r / 7 ∧
    (∫ y, W y * (S y).snd ^ 2) = 5/21 * M r := by
  have a : M (r+1) = 3/7 * M r := by rw [massStep (by norm_num [r])]; norm_num [r]
  have d : M (r+1+1) = 5/9 * M (r+1) := by rw [massStep (by norm_num [r])]; norm_num [r]
  have i := iw (s := r) (by norm_num [r])
  have j := iw (s := r+1) (by norm_num [r])
  have k := iw (s := r+1+1) (by norm_num [r])
  unfold M at *
  constructor
  · have h (y) : W y * (S y).snd = w r y - 2 * w (r+1) y := by
      rw [wstep]
      change w r y * (1 - 2 / b y) = _
      ring
    simp_rw [h]
    rw [integral_sub i (j.const_mul _),integral_const_mul,a]
    ring
  · have h (y) : W y * (S y).snd ^ 2 =
        w r y - 4 * w (r+1) y + 4 * w (r+1+1) y := by
      rw [wstep (r+1),wstep]
      change w r y * (1 - 2 / b y)^2 = _
      ring
    simp_rw [h]
    rw [integral_add (i.sub' (j.const_mul _)) (k.const_mul _),
      integral_sub i (j.const_mul _),integral_const_mul,integral_const_mul,d,a]
    ring

private theorem transverse (v : X 4) :
    (∫ y, W y * ⟪v,(S y).fst⟫^2) = 4/21 * M r * ‖v‖^2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h (i : Fin 4) : (∫ y, W y * ⟪v,(S y).fst⟫^2) =
      ∫ y, W y * ⟪‖v‖ • e i,(S y).fst⟫^2 := by
    let T := (ℝ ∙ (v - ‖v‖ • e i))ᗮ.reflection
    have hv : T v = ‖v‖ • e i := Submodule.reflection_sub
      (by rw [norm_smul,e.norm_eq_one,Real.norm_of_nonneg (norm_nonneg _),mul_one])
    rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y => W y * ⟪‖v‖ • e i,(S y).fst⟫^2)]
    simp only [W,w,S,b,WithLp.toLp_fst,← hv,T.norm_map,← map_smul,T.inner_map_map]
  have ii (i : Fin 4) (_ : i ∈ Finset.univ) :
      Integrable (fun y => W y * ⟪‖v‖ • e i,(S y).fst⟫^2) :=
    boundS (g := fun z => ⟪‖v‖ • e i,z.fst⟫^2) (by fun_prop)
  have sm := congrArg (fun g : Fin 4 → ℝ => ∑ i, g i) (funext h)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← integral_finsetSum _ ii] at sm
  have red (y) : (∑ i : Fin 4, W y * ⟪‖v‖ • e i,(S y).fst⟫^2) =
      ‖v‖^2 * (W y - W y * (S y).snd^2) := by
    simp only [real_inner_smul_left,mul_pow,← Finset.mul_sum,e.sum_sq_inner_right]
    have u := congrArg (· ^ 2) (unitS y)
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,one_pow] at u
    linear_combination W y * ‖v‖^2 * u
  simp_rw [red] at sm
  rw [integral_const_mul,integral_sub (iw (s := r) (by norm_num [r]))
    (boundS (g := fun z => z.snd^2) (by fun_prop)),latMoments.2] at sm
  change (∫ y, W y * ⟪v,(S y).fst⟫^2) = 4/21 * (∫ y, W y) * ‖v‖^2
  unfold M at sm
  push_cast at sm
  linarith only [sm]

private theorem parity (g : E → ℝ) (hg : Continuous g) :
    2 * (∫ y, W y * g (S y)) = ∫ y, W y * (g (S y) + g (S (-y))) := by
  have i := boundS hg
  rw [two_mul]
  conv_lhs => rhs; rw [← integral_neg_eq_self]
  rw [← integral_add i i.comp_neg]
  apply integral_congr_ae
  filter_upwards with y
  simp only [W,w,b,norm_neg,mul_add]

private theorem dot (v z : E) : ⟪v,z⟫ = ⟪v.fst,z.fst⟫ + v.snd * z.snd := by
  simp [WithLp.prod_inner_apply,mul_comm]

private theorem antipair (v : E) (y : X 4) :
    ⟪v,S (-y)⟫ = -⟪v.fst,(S y).fst⟫ + v.snd * (S y).snd := by
  rw [dot]
  simp [S,b]

private theorem moments (v : E) :
    (∫ y, W y * ⟪v,S y⟫) = M r / 7 * v.snd ∧
    (∫ y, W y * ⟪v,S y⟫^2) = M r / 21 * (4 * ‖v‖^2 + v.snd^2) := by
  constructor
  · have eq := parity (fun z => ⟪v,z⟫) (by fun_prop)
    have h (y) : W y * (⟪v,S y⟫ + ⟪v,S (-y)⟫) = 2 * v.snd * (W y * (S y).snd) := by
      rw [antipair,dot]
      ring
    simp_rw [h] at eq
    rw [integral_const_mul,latMoments.1] at eq
    linarith
  · have eq := parity (fun z => ⟪v,z⟫^2) (by fun_prop)
    have h (y) : W y * (⟪v,S y⟫^2 + ⟪v,S (-y)⟫^2) =
        2 * (W y * ⟪v.fst,(S y).fst⟫^2) + 2 * v.snd^2 * (W y * (S y).snd^2) := by
      rw [antipair,dot]
      ring
    simp_rw [h] at eq
    rw [integral_add ((boundS (g := fun z => ⟪v.fst,z.fst⟫^2) (by fun_prop)).const_mul _)
        ((boundS (g := fun z => z.snd^2) (by fun_prop)).const_mul _),
      integral_const_mul,integral_const_mul,transverse,latMoments.2] at eq
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    linarith

private def C (z : E) (h : E → ℝ) := 2 * Z / M r * avg (fun t => ‖z-t‖⁻¹ * h t)

private theorem w_eq (y : X 4) : W y = (b y ^ 4)⁻¹ * √(b y) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_neg (bp y).le,
    ← Real.rpow_add (bp y)]
  unfold W r w
  norm_num

private theorem rowN (h : E → ℝ) : C N h = (∫ y, W y * h (S y)) / M r := by
  have z : 0 < Z := bubbleMass_pos (by decide)
  have a (y : X 4) : conformal y * (‖N - S y‖⁻¹ * h (S y)) =
      (2 * Z)⁻¹ * (W y * h (S y)) := by
    rw [chordN,w_eq,inv_div]
    change Z⁻¹ * (b y ^ 4)⁻¹ * _ = _
    ring
  unfold C avg
  simp_rw [a]
  rw [integral_const_mul]
  field_simp

private theorem spherical (z : E) (hz : ‖z‖ = 1) :
    C z (fun _ => 1) = 1 ∧ ∀ v : E,
      C z (fun t => ⟪v,t⟫) = 1/7 * ⟪v,z⟫ ∧
      C z (fun t => ⟪v,t⟫^2 - ‖v‖^2/5) = 1/21 * (⟪v,z⟫^2 - ‖v‖^2/5) := by
  let T := (ℝ ∙ (N-z))ᗮ.reflection
  have ht : T N = z := Submodule.reflection_sub (unitN.trans hz.symm)
  have move (g : E → ℝ) : C z g = (∫ y, W y * g (T (S y))) / M r := by
    rw [← rowN (fun t => g (T t)),C,C,invariant T (fun t => ‖z-t‖⁻¹ * g t)]
    simp only [← ht,← map_sub,T.norm_map]
  have m := posM
  constructor
  · rw [move]
    simp only [mul_one]
    exact div_self m.ne'
  intro v
  have tv (t : E) : ⟪v,T t⟫ = ⟪T.symm v,t⟫ := by
    rw [T.symm.inner_map_eq_flip,T.symm_symm]
  have ht' : (T.symm v).snd = ⟪v,z⟫ := by
    rw [← ht,tv N,dot]
    simp [N]
  constructor
  · rw [move]
    simp_rw [tv]
    rw [(moments _).1,ht']
    field_simp
  · rw [move]
    simp_rw [tv,mul_sub]
    rw [integral_sub (boundS (g := fun z => ⟪T.symm v,z⟫^2) (by fun_prop))
      ((iw (s := r) (by norm_num [r])).mul_const _),integral_mul_const,(moments _).2,
      ht',T.symm.norm_map]
    change (M r / 21 * _ - M r * _) / M r = _
    field_simp
    ring

/-! ## Conjugation of the two integral operators -/

private abbrev Ω := Metric.sphere (0:E) 1
private def stereo (x : X 4) : Ω := ⟨S x, by simp [unitS]⟩
private def μ : Measure (X 4) := volume.withDensity fun x => ENNReal.ofReal (conformal x)
private def σ : Measure Ω := μ.map stereo
private theorem measurableStereo : Measurable stereo :=
  (contS.subtype_mk _).measurable

private instance : IsProbabilityMeasure μ := by
  constructor
  rw [μ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (conformal_integrable (by decide : 1 ≤ 4))
      (ae_of_all _ fun x => (conformal_pos (by decide) x).le),
    conformal_integral (by decide),ENNReal.ofReal_one]

private instance : IsProbabilityMeasure σ :=
  Measure.isProbabilityMeasure_map measurableStereo.aemeasurable

private instance : NullSingletonClass μ := by unfold μ; infer_instance

private theorem weighted (g : X 4 → ℝ) : (∫ x, g x ∂μ) = ∫ x, conformal x * g x := by
  have m : Measurable (fun x : X 4 => ENNReal.ofReal (conformal x)) := by
    unfold conformal bubble
    fun_prop
  rw [μ,integral_withDensity_eq_integral_toReal_smul m
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (conformal_pos (by decide) x).le,smul_eq_mul])

private theorem sphereAvg {g : E → ℝ} (hg : Measurable g) :
    (∫ z : Ω, g z ∂σ) = avg g := by
  have hm : Measurable (fun z : Ω => g z) := hg.comp measurable_subtype_coe
  rw [σ,integral_map measurableStereo.aemeasurable hm.aestronglyMeasurable,weighted]
  rfl

private def K (x y : X 4) := (2 * Z / M r) * ‖S x - S y‖⁻¹
private def T (f : RF 4) (x : X 4) := ∫ y, K x y * f y ∂μ

private theorem pull (h : E → ℝ) (x : X 4) :
    T (fun y => h (S y)) x = C (S x) h := by
  rw [T,weighted,C,avg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold K
  ring

private theorem physical (f : RF 4) (x : X 4) :
    T f x = √(b x) / M r * ∫ y, ‖x-y‖⁻¹ * (W y * f y) := by
  rw [T,weighted,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hz : 0 < Z := bubbleMass_pos (by decide)
  rw [K,chord,w_eq,inv_div,div_eq_mul_inv (√(b x)*√(b y)),mul_inv (2:ℝ)]
  change Z⁻¹ * (b y ^ 4)⁻¹ * _ = _
  field_simp

private theorem kernel_one (x : X 4) : (∫ y, K x y ∂μ) = 1 := by
  simpa only [T,mul_one] using (pull (fun _ => 1) x).trans (spherical _ (unitS x)).1

private theorem kernel_symm (x y : X 4) : K x y = K y x := by rw [K,K,norm_sub_rev]
private theorem kernel_nonneg (x y : X 4) : 0 ≤ K x y := by
  have z : 0 < Z := bubbleMass_pos (by decide)
  have p := posM
  unfold K
  positivity

private theorem kernel_int (x : X 4) : Integrable (K x) μ := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (kernel_one x))

private def ex := liebDiagonalExponents 4 (by decide) 3 (by norm_num) (by norm_num)
private def F (x : X 4) := Z ^ (-(1/ex.p)) * liebBubble 4 3 x
private theorem diag : IsDiagonalLieb ex := liebDiagonalExponents_isDiagonalLieb ..
private theorem pval : ex.p = 8/7 := by norm_num [ex,liebDiagonalExponents]
private theorem bubbleEq (y : X 4) : liebBubble 4 3 y = W y := by
  norm_num [liebBubble,W,w,b,r]

private theorem scale : (sharpSWConstant ex).toReal = M r * Z ^ (-(3:ℝ)/4) := by
  have a := SmoothAnalytic.Diagonal.sharp_formula
    (show Bare.IsDiagonalLieb (toBare ex) from diag)
  have b₀ : SmoothAnalytic.Diagonal.mass₀ 4 = Z := by
    unfold SmoothAnalytic.Diagonal.mass₀ Z bubbleMass
    apply integral_congr_ae
    filter_upwards with x
    rw [SmoothAnalytic.Diagonal.bracket,Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  change _ = SmoothAnalytic.Diagonal.rowMass 4 3 * SmoothAnalytic.Diagonal.mass₀ 4 ^
    (-(3:ℝ)/((4:ℕ):ℝ)) at a
  rw [b₀,show SmoothAnalytic.Diagonal.rowMass 4 3 = M r from
    integral_congr_ae (ae_of_all _ bubbleEq)] at a
  push_cast at a
  exact a

private theorem conditional (x : X 4) (g : RF 4) :
    opL ex (fun y => F y * g y) x /
      ((sharpSWConstant ex).toReal * F x ^ (ex.p-1)) = T g x := by
  have p := bp x
  have m := posM
  have z : 0 < Z := bubbleMass_pos (by decide)
  have denom : (sharpSWConstant ex).toReal * F x ^ (ex.p-1) =
      Z ^ (-(1/ex.p)) * M r / √(b x) := by
    rw [scale,F,bubbleEq,W,w,Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos p _).le,
      ← Real.rpow_mul z.le,← Real.rpow_mul p.le,Real.sqrt_eq_rpow]
    rw [mul_assoc,← mul_assoc (Z ^ (-(3:ℝ)/4)),← Real.rpow_add z]
    rw [show -(3:ℝ)/4 + -(1/ex.p)*(ex.p-1) = -(1/ex.p) by rw [pval]; norm_num,
      show -r*(ex.p-1) = -(1/2:ℝ) by rw [pval]; norm_num [r],Real.rpow_neg p.le]
    ring
  have eq (y : X 4) : swKernel 4 ex.α ex.β ex.γ x y * (F y * g y) =
      Z ^ (-(1/ex.p)) * (‖x-y‖⁻¹ * (W y * g y)) := by
    rw [F,bubbleEq]
    have ke : swKernel 4 ex.α ex.β ex.γ x y = ‖x-y‖⁻¹ := by
      norm_num [swKernel,ex,liebDiagonalExponents,Real.rpow_neg_one]
    rw [ke]
    ring
  rw [denom,physical,opL]
  simp_rw [eq]
  rw [integral_const_mul]
  have c := Real.rpow_pos_of_pos z (-(1/ex.p))
  field_simp

/-! ## Conformal test functions

We use the true convolution of a rescaled Lieb bubble. The resulting
generating identity will exclude any eigenvalue between degrees one
and two, without assuming a spectral expansion. -/

private def u (z w : E) := (1 + ⟪z,w⟫) / 2
private def test (a t : ℝ) (z w : E) := (1 - t * u z w) ^ (-a)

private theorem u_range (x y : X 4) : u (S x) (S y) ∈ Icc (0:ℝ) 1 := by
  have p := abs_real_inner_le_norm (S x) (S y)
  rw [unitS,unitS,mul_one,abs_le] at p
  unfold u
  constructor <;> linarith

private theorem u_chord (x y : X 4) :
    1 - u (S x) (S y) = (‖S x - S y‖/2)^2 := by
  rw [div_pow,norm_sub_sq_real,unitS,unitS,u]
  ring

private theorem u_lt {x y : X 4} (h : y ≠ x) : u (S x) (S y) < 1 := by
  apply sub_pos.mp
  rw [u_chord,chord]
  have := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have := bp x
  have := bp y
  positivity

private theorem rescale {t : ℝ} (ht : t < 1) (x : X 4) :
    1 - t * u N (S x) = b (√(1-t) • x) / b x := by
  have p := bp x
  rw [u,dot]
  simp only [S,N,WithLp.toLp_fst,WithLp.toLp_snd,inner_zero_left,zero_add,one_mul]
  unfold b at *
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr ht.le)]
  field_simp
  ring

private theorem dilationRow (x : X 4) :
    (∫ y, ‖x-y‖⁻¹ * W y) = M r / √(b x) := by
  have p := bp x
  have m := posM
  have h := physical (fun _ => 1) x
  simp only [T,mul_one,kernel_one] at h
  field_simp at h ⊢
  linarith

private theorem generatingN {t : ℝ} (ht : t < 1) (x : X 4) :
    C (S x) (test r t N) = (√(1-t)^3)⁻¹ * test (1/2) t N (S x) := by
  let ρ := √(1-t)
  have p : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have m := posM
  have px := bp x
  have px' := bp (ρ • x)
  have h (y : X 4) : W y * test r t N (S y) = W (ρ • y) := by
    unfold W w
    rw [test,rescale ht,← Real.mul_rpow (bp y).le
      (div_nonneg (bp _).le (bp _).le),mul_div_cancel₀ _ (bp y).ne']
  have changeVar : (∫ y, ‖x-y‖⁻¹ * W (ρ • y)) = ρ * ((ρ^4)⁻¹ * (M r / √(b (ρ • x)))) := by
    have sc := Measure.integral_comp_smul_of_nonneg volume
      (fun y => ‖ρ • x-y‖⁻¹ * W y) ρ (hR := p.le)
    rw [finrank_euclideanSpace_fin,smul_eq_mul,dilationRow] at sc
    rw [← sc,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg p.le,mul_inv]
    field_simp
  rw [← pull,physical]
  simp_rw [h]
  rw [changeVar,test,rescale ht,Real.rpow_neg (div_nonneg (bp _).le (bp _).le),
    ← Real.sqrt_eq_rpow,Real.sqrt_div (bp _).le]
  change √(b x) / M r * (ρ * _) = (ρ^3)⁻¹ * (√(b (ρ • x))/√(b x))⁻¹
  field_simp

private theorem generating {t : ℝ} (ht : t < 1) (a : X 4) :
    ∀ᵐ x ∂μ, T (fun y => test r t (S a) (S y)) x =
      (√(1-t)^3)⁻¹ * test (1/2) t (S a) (S x) := by
  filter_upwards [μ.ae_ne a] with x hx
  have z : R a (S (reflect a x)) = S x := by rw [inversion hx,R,Submodule.reflection_reflection]
  have rotate (g : E → ℝ) (y : E) : C (R a y) g = C y (fun w => g (R a w)) := by
    rw [C,C,invariant (R a) (fun w => ‖R a y - w‖⁻¹ * g w)]
    simp only [← map_sub,(R a).norm_map]
  rw [pull,← z,← pole a,rotate]
  have tr : (fun w => test r t (R a N) (R a w)) = test r t N := by
    funext w
    simp only [test,u,(R a).inner_map_map]
  rw [tr]
  simpa only [test,u,(R a).inner_map_map] using generatingN ht (reflect a x)

private theorem kernelProd {f : RF 4} (hf : Integrable f μ) :
    Integrable (fun z : X 4 × X 4 => K z.1 z.2 * f z.2) (μ.prod μ) := by
  have hm : Measurable (fun z : X 4 × X 4 => K z.1 z.2) :=
    measurable_const.mul ((contS.measurable.comp measurable_fst).sub
      (contS.measurable.comp measurable_snd)).norm.inv
  have i : Integrable (fun z : X 4 × X 4 => K z.1 z.2 * f z.2) (μ.prod μ) := by
    rw [integrable_prod_iff' (show AEStronglyMeasurable (fun z : X 4 × X 4 =>
      K z.1 z.2 * f z.2) (μ.prod μ) from hm.aestronglyMeasurable.mul hf.1.comp_snd)]
    constructor
    · filter_upwards with y
      exact ((kernel_int y).mul_const (f y)).congr (ae_of_all _ fun x => by dsimp only; rw [kernel_symm])
    · refine hf.norm.congr (ae_of_all _ fun y => ?_)
      change ‖f y‖ = ∫ x, ‖K x y * f y‖ ∂μ
      simp only [norm_mul,Real.norm_of_nonneg (kernel_nonneg _ _),integral_mul_const]
      simp_rw [kernel_symm _ y,kernel_one,one_mul]
  exact i

private theorem duality {f g : RF 4} (hf : Integrable f μ) (hg : Measurable g)
    {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    (∫ x, T f x * g x ∂μ) = ∫ x, f x * T g x ∂μ := by
  have i := kernelProd hf
  have j : Integrable (Function.uncurry (fun x y => K x y * f y * g x)) (μ.prod μ) :=
    i.mul_bdd (hg.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => hb z.1)
  simp only [T,← integral_mul_const,← integral_const_mul]
  rw [integral_integral_swap j]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_symm]
  ring

private theorem test_bound {t a : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (ha : 0 < a) (x y : X 4) :
    ‖test a t (S x) (S y)‖ ≤ (1-t)^(-a) := by
  have h : 1-t ≤ 1-t*u (S x) (S y) := sub_le_sub_left
    (mul_le_of_le_one_right ht.1 (u_range x y).2) _
  have p := sub_pos.mpr ht.2
  rw [test,Real.norm_of_nonneg (Real.rpow_pos_of_pos (p.trans_le h) _).le]
  exact Real.rpow_le_rpow_of_nonpos p h (neg_nonpos.mpr ha.le)

/-! ## The first nonzero moment determines the eigenvalue -/

open Foundations.StabilityFull

private theorem chooseEq (a : ℝ) (l : ℕ) :
    Ring.multichoose a l = (ascPochhammer ℝ l).eval a / l.factorial := by
  rw [eq_div_iff (by positivity : (l.factorial:ℝ) ≠ 0),mul_comm,← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,Polynomial.ascPochhammer_smeval_eq_eval]

private theorem binom (a : ℝ) {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => Ring.multichoose a j * v^j) ((1-v)^(-a)) := by
  have h : v ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_of_nonneg hv.1,
      ENNReal.ofReal_lt_one]
    exact hv.2
  simpa only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,
    ← Ring.multichoose_eq,one_div,Real.rpow_neg (sub_nonneg.mpr hv.2.le)] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub h

private def moment (x : X 4) (f : RF 4) (j : ℕ) :=
  ∫ y, f y * u (S x) (S y) ^ j ∂μ
private def transform (x : X 4) (f : RF 4) (a t : ℝ) :=
  ∫ y, f y * test a t (S x) (S y) ∂μ

private theorem testMeas (x : X 4) (a t : ℝ) : Measurable (fun y => test a t (S x) (S y)) := by
  have := contS
  unfold test u
  fun_prop

/-- Absolute domination also covers the endpoint t = 1 whenever the
row integral is nonzero. This is used to detect a nonzero moment. -/
private theorem expand {x : X 4} {f : RF 4} (hf : Integrable f μ)
    {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun y => f y * test a t (S x) (S y)) μ) :
    HasSum (fun j => t^j • (Ring.multichoose a j * moment x f j)) (transform x f a t) := by
  let L := fun j y => Ring.multichoose a j * (t * u (S x) (S y))^j
  have series : ∀ᵐ y ∂μ, HasSum (fun j => L j y) (test a t (S x) (S y)) := by
    filter_upwards [μ.ae_ne x] with y hy
    have p := (u_range x y).1
    exact binom a ⟨mul_nonneg ht.1 p,
      (mul_le_of_le_one_left p ht.2).trans_lt (u_lt hy)⟩
  have nn (j : ℕ) (y : X 4) : 0 ≤ L j y := by
    have p := (u_range x y).1
    have q := ht.1
    have h := ascPochhammer_eval_pos ha j
    unfold L
    rw [chooseEq]
    positivity
  have meas (j : ℕ) : Measurable (L j) := by
    have := contS
    unfold L u
    fun_prop
  have bnd : Integrable (fun y => ∑' j, ‖f y‖ * L j y) μ := by
    refine hi.norm.congr ?_
    filter_upwards [series] with y hy
    have hn : 0 ≤ test a t (S x) (S y) := by
      rw [← hy.tsum_eq]
      exact tsum_nonneg fun j => nn j y
    rw [norm_mul,(hy.mul_left ‖f y‖).tsum_eq,Real.norm_of_nonneg hn]
  have h := hasSum_integral_of_dominated_convergence
    (F := fun j y => f y * L j y) (f := fun y => f y * test a t (S x) (S y))
    (fun j y => ‖f y‖ * L j y) (fun j => hf.1.mul (meas j).aestronglyMeasurable)
    (fun j => ae_of_all _ fun y => by rw [norm_mul,Real.norm_of_nonneg (nn j y)])
    (series.mono fun y hy => (hy.mul_left ‖f y‖).summable) bnd
    (series.mono fun y hy => hy.mul_left (f y))
  refine h.congr_fun fun j => ?_
  rw [smul_eq_mul,moment,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold L
  rw [mul_pow]
  ring

private theorem leading (c : ℕ → ℝ) (G : ℝ → ℝ)
    (hs : ∀ t ∈ Ico (0:ℝ) 1, HasSum (fun j => t^j • c j) (G t))
    {l : ℕ} (hl : ∀ j < l, c j = 0) :
    Tendsto (fun t => G t / t^l) (𝓝[>] 0) (𝓝 (c l)) := by
  let tail := fun t : ℝ => fun j : ℕ => t^j • c (j+l)
  have eq (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ∃ v, t^l • v = G t ∧ HasSum (tail t) v :=
    (hs t ht).exists_hasSum_smul_of_apply_eq_zero hl
  obtain ⟨_,_,b⟩ := eq (1/2) (by norm_num)
  have h : Tendsto (fun t => ∑' j, tail t j) (𝓝[>] 0) (𝓝 (∑' j, tail 0 j)) := by
    refine tendsto_tsum_of_dominated_convergence b.summable.norm (fun j => ?_) ?_
    · exact (show Continuous (fun t => tail t j) by unfold tail; fun_prop).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht' j
      simp only [tail,norm_smul,Real.norm_of_nonneg (pow_nonneg (mem_Ioi.mp ht).le j),
        Real.norm_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^j)]
      gcongr
      exact (mem_Ioi.mp ht).le
  have vz : (∑' j, tail 0 j) = c l := by
    rw [tsum_eq_single 0]
    · simp [tail]
    · intro j hj
      simp [tail,zero_pow hj]
  rw [vz] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with t ht ht'
  obtain ⟨v,hv,hsum⟩ := eq t ⟨(mem_Ioi.mp ht).le,ht'⟩
  rw [hsum.tsum_eq,← hv,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero l (mem_Ioi.mp ht).ne')]

private theorem transformLead {x : X 4} {f : RF 4} (hf : Integrable f μ)
    {l : ℕ} (hl : ∀ j < l, moment x f j = 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => transform x f a t / t^l) (𝓝[>] 0)
      (𝓝 (Ring.multichoose a l * moment x f l)) := by
  refine leading (fun j => Ring.multichoose a j * moment x f j) (transform x f a)
    (fun t ht => ?_) (fun j hj => by rw [hl j hj,mul_zero])
  exact expand hf ha ⟨ht.1,ht.2.le⟩
    (hf.mul_bdd (testMeas x a t).aestronglyMeasurable (ae_of_all _ (test_bound ht ha x)))

private theorem detect {x : X 4} {f : RF 4} (hf : Integrable f μ) (h : T f x ≠ 0) :
    ∃ j, moment x f j ≠ 0 := by
  have id (y : X 4) : K x y * f y = Z / M r * (f y * test (1/2) 1 (S x) (S y)) := by
    rw [test,one_mul,u_chord,Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity),K,inv_div]
    ring
  have ne : transform x f (1/2) 1 ≠ 0 := by
    intro he
    apply h
    unfold T
    simp_rw [id]
    unfold transform at he
    rw [integral_const_mul,he,mul_zero]
  have hi : Integrable (fun y => f y * test (1/2) 1 (S x) (S y)) μ :=
    Classical.byContradiction fun hn => ne (integral_undef hn)
  have hs := expand hf (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) hi
  by_contra! hm
  apply ne
  apply hs.unique
  simp only [hm,mul_zero,smul_zero]
  exact hasSum_zero

/-- For every nonzero eigenfunction, some row detects it. Its first
nonzero moment in that row gives the exact Pochhammer ratio. -/
private theorem spectrum {f : RF 4} {s : ℝ} (hf : MemLp f 2 μ) (ne : ¬ f =ᵐ[μ] 0)
    (hs : s ≠ 0) (he : ∀ᵐ x ∂μ, T f x = s * f x) :
    ∃ l : ℕ, s = conformalEig 4 3 l := by
  classical
  have i := hf.integrable (by norm_num)
  obtain ⟨x,hx⟩ : ∃ x, T f x ≠ 0 := by
    by_contra! hn
    apply ne
    filter_upwards [he] with y hy
    exact (mul_eq_zero.mp (hy.symm.trans (hn y))).resolve_left hs
  have det := detect i hx
  let l := Nat.find det
  have nz : moment x f l ≠ 0 := Nat.find_spec det
  have low : ∀ j < l, moment x f j = 0 := fun _ hj => not_ne_iff.mp (Nat.find_min det hj)
  have hr : 0 < r := by norm_num [r]
  have rel (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      s * transform x f r t = (√(1-t)^3)⁻¹ * transform x f (1/2) t := by
    unfold transform
    rw [← integral_const_mul,← integral_const_mul]
    refine Eq.trans ?_ ((duality i (testMeas x r t) (test_bound ht hr x)).trans ?_)
    · apply integral_congr_ae
      filter_upwards [he] with y hy
      rw [hy,mul_assoc]
    · apply integral_congr_ae
      filter_upwards [generating ht.2 x] with y hy
      rw [hy,mul_left_comm]
  have h₁ := (transformLead i low hr).const_mul s
  have root : Tendsto (fun t : ℝ => (√(1-t)^3)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => (√(1-t)^3)⁻¹) 0 := by fun_prop (disch := norm_num)
    simpa using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have h₂ := root.mul (transformLead i low (show (0:ℝ) < 1/2 by norm_num))
  have eq := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with t ht ht'
    rw [← mul_div_assoc,← mul_div_assoc,rel t ⟨(mem_Ioi.mp ht).le,ht'⟩])
  rw [one_mul,← mul_assoc] at eq
  have h := mul_right_cancel₀ nz eq
  rw [chooseEq,chooseEq,← mul_div_assoc] at h
  have last := (div_left_inj' (by positivity : (l.factorial:ℝ) ≠ 0)).mp h
  refine ⟨l,?_⟩
  have ratio := (eq_div_iff (ascPochhammer_eval_pos hr l).ne').mpr last
  norm_num [conformalEig,r] at ratio ⊢
  exact ratio

/-! ## Genuine square-integrable modes and the real quadratic block -/

private theorem mode {h : E → ℝ} (hc : Continuous h) {s : ℝ} (hs : s ≠ 0)
    (he : ∀ z, ‖z‖ = 1 → C z h = s * h z)
    (nz : ∃ z, ‖z‖ = 1 ∧ h z ≠ 0) :
    MemLp (fun z : Ω => h z) 2 σ ∧ (¬ (fun z : Ω => h z) =ᵐ[σ] 0) ∧
    MemLp (fun x => h (S x)) 2 μ ∧ (¬ (fun x => h (S x)) =ᵐ[μ] 0) ∧
    (∀ z : Ω, (2 * Z / M r) * (∫ w : Ω, ‖(z:E) - w‖⁻¹ * h w ∂σ) = s * h z) ∧
    (∀ x, T (fun y => h (S y)) x = s * h (S x)) := by
  have action (z : Ω) : (2 * Z / M r) * (∫ w : Ω, ‖(z:E) - w‖⁻¹ * h w ∂σ) = s * h z := by
    rw [sphereAvg (g := fun w => ‖(z:E) - w‖⁻¹ * h w) (by fun_prop)]
    exact he z (by simp)
  have nh : ¬ (fun x => h (S x)) =ᵐ[μ] 0 := by
    obtain ⟨z,hz,n⟩ := nz
    intro hn
    have zero : avg (fun t => ‖z - t‖⁻¹ * h t) = 0 := by
      unfold avg
      rw [← weighted]
      apply integral_eq_zero_of_ae
      filter_upwards [hn] with y hy
      exact mul_eq_zero_of_right _ hy
    exact (mul_ne_zero hs n) ((he z hz).symm.trans (by rw [C,zero,mul_zero]))
  obtain ⟨B,hb⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨MemLp.of_bound (hc.comp continuous_subtype_val).aestronglyMeasurable B
      (ae_of_all _ fun z => hb _ z.property),?_,
    MemLp.of_bound (hc.comp contS).aestronglyMeasurable B
      (ae_of_all _ fun x => hb _ (stereo x).property),nh,action,fun x =>
      (pull h x).trans (he _ (unitS x))⟩
  intro hzero
  apply nh
  exact ae_of_ae_map measurableStereo.aemeasurable hzero

private theorem block {s : ℝ} (hs : 0 < s) (h : s < 1/7)
    {f : RF 4} (hf : MemLp f 2 μ) (ne : ¬ f =ᵐ[μ] 0)
    (he : ∀ᵐ x ∂μ, T f x = s * f x) :
    s ≤ 1/21 ∧ ∀ x y : ℝ, x^2 + y^2 = 1 →
      7/48 ≤ 2*(ex.p-1)/ex.p^2 * x^2 + 2*(ex.q-1)/ex.q^2 * y^2 -
        4*s/(ex.p*ex.q)*x*y := by
  obtain ⟨l,rfl⟩ := spectrum hf ne hs.ne' he
  have hl : 2 ≤ l := by
    by_contra! hlt
    interval_cases l <;> norm_num [conformalEig] at h
  have bnd := (conformalEig_strictAnti (n := 4) (α := 3) (by norm_num) (by norm_num)).antitone hl
  refine ⟨bnd.trans_eq ?_,?_⟩
  · norm_num [conformalEig,ascPochhammer_succ_eval]
  · simpa only [conformalEig,ex,liebDiagonalExponents,Bare.liebDiagonalExponents,sq,Nat.cast_ofNat] using
      LocalBE.bare_concentration_below_harmonic_blocks.1 l hl

/-! ## Identification of the normal block in the local theorem -/

private theorem optimizer : IsBareExtremal ex F F ∧ ∀ x, F x ^ ex.p = conformal x := by
  obtain ⟨_,_,_,_,_,o,d,_⟩ := bare_conformal_optimizer (toBare ex) diag
  exact ⟨o,fun x => (d x).1⟩

private theorem posF (x) : 0 < F x := by
  have z : 0 < Z := bubbleMass_pos (by decide)
  exact mul_pos (rpow_pos_of_pos z _) (rpow_pos_of_pos (bp x) _)

private theorem contF : Continuous F := by
  unfold F liebBubble
  exact continuous_const.mul ((show Continuous b by unfold b; fun_prop).rpow_const
    (fun x => Or.inl (bp x).ne'))

private theorem sameLaw (ν : Measure (X 4)) [IsFiniteMeasure ν]
    (h : ∀ g : RF 4, (∫ x, g x ∂ν) = ∫ x, g x * F x ^ ex.p) : ν = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [h,weighted]
  simp_rw [optimizer.2,mul_comm (g _)]

private def realized : Prop :=
  ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator B ∧ B† = B ∧
    ∀ f : Lp ℝ 2 μ, (B f : RF 4) =ᵐ[μ] T f

private theorem opBound {ν ξ : Measure (X 4)} (u : ν = μ) (v : ξ = μ)
    (A : Lp ℝ 2 ξ →L[ℝ] Lp ℝ 2 ν) (cp : IsCompactOperator A)
    (a : ∀ f : Lp ℝ 2 ξ, (A f : RF 4) =ᵐ[μ] T f)
    (b : ∀ f : Lp ℝ 2 ν, ((A†) f : RF 4) =ᵐ[μ] T f)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1/7)
    (x : Lp ℝ 2 ν) (hx : ‖x‖ = 1) (h : A ((A†) x) = s^2 • x) :
    s ≤ 1/21 ∧ realized := by
  subst ν
  subst ξ
  have sa : A† = A := by
    ext1 f
    exact Lp.ext ((b f).trans (a f).symm)
  refine ⟨?_,A,cp,sa,a⟩
  rw [sa] at h
  have eig (z : Lp ℝ 2 μ) (hz : z ≠ 0) (k : ℝ) (hk : k ≠ 0) (e : A z = k • z) :
      ∃ j, k = conformalEig 4 3 j := by
    have ne : ¬ (z : RF 4) =ᵐ[μ] 0 := fun q => hz (Lp.ext (q.trans (Lp.coeFn_zero ..).symm))
    exact spectrum (Lp.memLp z) ne hk ((a z).symm.trans (by rw [e]; exact Lp.coeFn_smul k z))
  by_cases hz : A x + s • x = 0
  · have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    obtain ⟨j,hj⟩ := eig x ne (-s) (neg_ne_zero.mpr hs.ne') (by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz)
    have p := conformalEig_pos (n := 4) (α := 3) (by norm_num) (by norm_num) j
    linarith
  obtain ⟨j,hj⟩ := eig _ hz s hs.ne' (by
    rw [map_add,map_smul,h,sq,smul_add,smul_smul,add_comm])
  have jl : 2 ≤ j := by
    by_contra! hj'
    interval_cases j <;> norm_num [conformalEig] at hj <;> linarith
  rw [hj]
  exact ((conformalEig_strictAnti (n := 4) (α := 3) (by norm_num) (by norm_num)).antitone jl).trans_eq
    (by norm_num [conformalEig,ascPochhammer_succ_eval])

open UnweightedCentering (CenteredSolution)
open private fullCompact mass_eq_integral lawVariation fullOp_bare_ae spectral_lower
  bare_positive_seq normal_spectrum normal_pos positive_local_exact_nonneg
  from HlsLean.Foundations.LocalBianchiEgnell

private abbrev e₄ := toBare ex
private def pot (D : ℝ) (x : X 4) := D ^ (1/(ex.P+1)) * F x ^ (ex.p-1)

private theorem centered {D : ℝ} (pd : 0 < D)
    (h : e₄.toGlobal.solves (pot D,pot D)) :
    ∃ L : CenteredSolution e₄.toGlobal, L.U = pot D ∧ L.V = pot D := by
  obtain ⟨z,L,u,v,cu,cv,_⟩ := CenteredSolution.ofUnweighted _ rfl rfl h
  have c : Continuous (fun x => pot D (x+z)) :=
    continuous_const.mul ((contF.comp (continuous_id.add continuous_const)).rpow_const
      (fun x => Or.inl (posF _).ne'))
  have hu := Measure.eq_of_ae_eq u c cu
  have hv := Measure.eq_of_ae_eq v c cv
  have k := L.physU.2.1.1 (norm_neg z)
  rw [← hu] at k
  change pot D (-z+z) = pot D (z+z) at k
  rw [neg_add_cancel,pot,pot] at k
  have q := (Real.rpow_left_inj (posF _).le (posF _).le (sub_pos.mpr ex.hp).ne').mp
    (mul_left_cancel₀ (rpow_pos_of_pos pd _).ne' k)
  rw [F,F,bubbleEq,bubbleEq] at q
  have z₀ : 0 < Z := bubbleMass_pos (by decide)
  have e := (Real.rpow_left_inj (bp 0).le (bp (z+z)).le (by norm_num [r] : -r ≠ 0)).mp
    (mul_left_cancel₀ (rpow_pos_of_pos z₀ _).ne' q)
  rw [b,b,norm_zero,← two_smul ℝ,norm_smul] at e
  have hz : z = 0 := by norm_num at e; exact e
  exact ⟨L,by simpa only [hz,add_zero] using hu.symm,by simpa only [hz,add_zero] using hv.symm⟩

private theorem potRow {c D : ℝ} (pc : 0 < c)
    (hc : (sharpSWConstant ex).toReal = c) (hd : D = c ^ (-(4:ℝ)/3)) (x : X 4) (g : RF 4) :
    (∫ y, swKernel 4 3 0 0 x y * (pot D y ^ ex.P * g y)) / pot D x = T g x := by
  have pd : 0 < D := hd.symm ▸ Real.rpow_pos_of_pos pc (-(4:ℝ)/3)
  have P : ex.P = 7 := by rw [BareExponents.P,pval]; norm_num
  have fact (y) : pot D y ^ ex.P = D ^ (1/ex.p) * F y := by
    rw [pot,mul_rpow (by positivity) (rpow_pos_of_pos (posF y) _).le,
      ← rpow_mul pd.le,← rpow_mul (posF y).le,P,pval]
    norm_num
  have aux (y) : swKernel 4 3 0 0 x y * (pot D y ^ ex.P * g y) =
      D ^ (1/ex.p) * (swKernel 4 3 0 0 x y * (F y * g y)) := by rw [fact]; ring
  simp_rw [aux]
  rw [integral_const_mul,← conditional,hc,pot]
  change _ = (∫ y, swKernel 4 3 0 0 x y * (F y * g y)) / _
  have e : D ^ (1/ex.p) * c = D ^ (1/(ex.P+1)) := by
    rw [hd,← rpow_mul pc.le,← rpow_mul pc.le,← rpow_add_one pc.ne',P,pval]
    norm_num
  rw [← e]
  have := rpow_pos_of_pos pd (1/ex.p)
  field_simp

set_option maxHeartbeats 2500000 in
private theorem exactLower : 1/8 ≤ cn e₄ ∧ realized := by
  have hF : Bare.IsBareExtremal e₄ F F := optimizer.1
  have hg := (BareBridge.isBareExtremal_iff_global_extremal e₄ F F).mp hF
  let c := e₄.toGlobal.pairing (F,F)
  let D := c ^ (-((4:ℕ):ℝ)/(e₄.α-e₄.β-e₄.γ))
  have pc : 0 < c := (Unconditional.extremal_pairing_eq_sharpConst _ hg).2
  have pd : 0 < D := rpow_pos_of_pos pc _
  have hc : (sharpSWConstant ex).toReal = c := by
    rw [sharpSWConstant_eq,BareBridge.sharpSWConstant_eq_global_sharp]
    exact (Unconditional.extremal_pairing_eq_sharpConst _ hg).1.symm
  have hd : D = c ^ (-(4:ℝ)/3) := by
    change c ^ (-((4:ℕ):ℝ)/((3:ℝ)-0-0)) = _
    norm_num
  obtain ⟨sol,mass,_⟩ := Unconditional.extremal_to_solves_unconditional _ hg
  obtain ⟨L,u,v⟩ := centered pd sol
  have m : L.mass = D := by rw [mass_eq_integral L,u]; exact mass
  have P : ex.P = 7 := by rw [BareExponents.P,pval]; norm_num
  have inv : ∀ᵐ x, F x = D ^ (-(1/ex.p)) * pot D x ^ ex.P := by
    filter_upwards with x
    rw [pot,mul_rpow (by positivity) (rpow_pos_of_pos (posF x) _).le,
      ← rpow_mul pd.le,← rpow_mul (posF x).le,← mul_assoc,← rpow_add pd,P,pval]
    norm_num
  have en : ∀ᵐ x, pot D x ^ (ex.P+1) = D * F x ^ ex.p := by
    filter_upwards with x
    rw [pot,mul_rpow (by positivity) (rpow_pos_of_pos (posF x) _).le,
      ← rpow_mul pd.le,← rpow_mul (posF x).le,P,pval]
    norm_num
  have hh := lawVariation e₄ L hF hg pc pd rfl m rfl
    (by rw [u]; exact inv) (by rw [v]; exact inv) (by rw [u]; exact en) (by rw [v]; exact en)
  have hN : Bare.IsCenteredNormalization e₄ L.U L.V F F := by
    refine ⟨fun x y h => ⟨L.physU.2.1.1 h,L.physV.2.1.1 h⟩,?_⟩
    rw [← mass_eq_integral L,m,u,v]
    exact inv.and inv
  have := L.probU_prob
  have := L.probV_prob
  have low := spectral_lower hF hN hh.1 hh.2 (bare_positive_seq (b := e₄) (L := cn e₄)
    (positive_local_exact_nonneg e₄).2.2.2.2)
  let V := ((ℝ ∙ Lp.const 2 L.probU (1:ℝ)) ⊔ L.linKer)ᗮ
  let s := ‖(L.fullOp†).comp V.subtypeL‖
  have ps : 0 < s := normal_pos L hh.1
  obtain ⟨gap,att⟩ := normal_spectrum L hh.1
  have small : s < 1/7 := by
    change s^2 < (ex.p-1)*(ex.p-1) at gap
    rw [pval] at gap
    nlinarith
  obtain ⟨x,_,nx,_,exx⟩ := att ps
  have ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have pair : s ≤ 1/21 ∧ realized := by
    refine opBound (sameLaw _ hh.2.1) (sameLaw _ hh.2.2.1) L.fullOp (fullCompact L) ?_ ?_ ps small x nx exx
    · intro f
      apply ac.ae_le
      filter_upwards [fullOp_bare_ae L f] with y hy
      rw [hy,u,v]
      exact potRow pc hc hd y f
    · intro f
      apply ac.ae_le
      filter_upwards [HighOrderGlobal.fullOp_adj_bare_ae L f] with y hy
      rw [hy,u,v]
      exact potRow pc hc hd y f
  obtain ⟨le,oper⟩ := pair
  refine ⟨le_trans ?_ low,oper⟩
  change 1/8 ≤ min (min (Stability.kappa ex.p) (Stability.kappa ex.p))
    (Stability.lowerRoot (Stability.dq ex.p) (Stability.dq ex.p) (2*s/(ex.p*ex.p)))
  rw [pval,Stability.lowerRoot,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]
  norm_num [Stability.dq,Stability.kappa,min_def]
  split_ifs <;> linarith

/-! ## Harmonic polynomials in the ambient five-dimensional space -/

open Laplacian

private theorem dimE : Module.finrank ℝ E = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (X 4 × ℝ)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin,Module.finrank_self]

private theorem harmonics (v : E) :
    Δ (fun z : E => ⟪v,z⟫) = 0 ∧
    Δ ((fun z : E => ⟪v,z⟫^2 - ‖v‖^2/5 * ‖z‖^2) : E → ℝ) = 0 := by
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  have dl : fderiv ℝ (fun z : E => ⟪v,z⟫) = fun _ => L :=
    funext fun _ => L.hasFDerivAt.fderiv
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let A : E →L[ℝ] E →L[ℝ] ℝ := (2:ℝ) • L.smulRight L - (‖v‖^2/5) • (2:ℝ) • J
  have dq : fderiv ℝ (fun z : E => ⟪v,z⟫^2 - ‖v‖^2/5 * ‖z‖^2) = fun x => A x := by
    funext x
    have h := ((L.hasFDerivAt (x := x)).pow 2).sub
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (‖v‖^2/5))
    refine h.fderiv.trans ?_
    ext y
    simp only [A,sub_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,two_smul,smul_eq_mul,Nat.reduceSub,pow_one]
    change (L x + L x)*L y - ‖v‖^2/5 * (J x y + J x y) =
      L x * L y + L x * L y - ‖v‖^2/5 * (J x y + J x y)
    ring
  let B := stdOrthonormalBasis ℝ E
  constructor
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
    funext x
    simp only [iteratedFDeriv_two_apply,dl]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  funext x
  have trace (i) : A (B i) (B i) = 2 * ⟪v,B i⟫^2 - (‖v‖^2/5)*2 := by
    simp only [A,sub_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    change 2 * (⟪v,B i⟫ * ⟪v,B i⟫) - ‖v‖^2/5*(2*⟪B i,B i⟫) = _
    rw [real_inner_self_eq_norm_sq,B.norm_eq_one]
    ring
  simp only [iteratedFDeriv_two_apply,dq,A.hasFDerivAt.fderiv,Matrix.cons_val_zero,
    Matrix.cons_val_one,trace,Finset.sum_sub_distrib,← Finset.mul_sum,B.sum_sq_inner_left,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,dimE,Pi.zero_apply]
  ring

private theorem normalization : 2 * Z / M r = 5/4 := by
  have z : Z = M 4 := by
    apply integral_congr_ae
    filter_upwards with x
    rw [w,Real.rpow_neg (bp x).le,Real.rpow_ofNat]
    rfl
  have h (s : ℝ) (hs : 2 < s) : M s = π^2 / ((s-1)*(s-2)) := by
    have p := Gamma_pos_of_pos (sub_pos.mpr hs)
    have g : Gamma s = (s-1)*((s-2)*Gamma (s-2)) := by
      conv_lhs => rw [show s = s-1+1 by ring, Gamma_add_one (by linarith : s-1 ≠ 0)]
      rw [show s-1 = s-2+1 by ring, Gamma_add_one (by linarith : s-2 ≠ 0)]
    rw [massFormula hs,g]
    field_simp
  rw [z,h 4 (by norm_num),h r (by norm_num [r])]
  unfold r
  field_simp
  ring

/-- Logarithmic scale and displacement together recover the five
coordinate modes of the projected bubble. -/
private theorem tangent (v : X 4) (s : ℝ) (x : X 4) :
    HasDerivAt (fun t : ℝ => exp (-s*t) ^ (4/ex.p) * F (exp (-s*t) • (x - t • v)))
      (7/2 * F x * ⟪(WithLp.toLp 2 (v,s) : E),S x⟫) 0 := by
  let a := fun t : ℝ => exp (-s*t)
  let y := fun t : ℝ => a t • (x - t • v)
  have da : HasDerivAt a (-s) 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul,mul_one] using
      (((hasDerivAt_id' (0:ℝ)).const_mul (-s)).exp)
  have a₀ : a 0 = 1 := by simp [a]
  have y₀ : y 0 = x := by simp [y,a₀]
  have dy : HasDerivAt y (-v + (-s) • x) 0 := by
    simpa only [a₀,one_smul,zero_smul,sub_zero] using!
      da.smul (((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub x)
  have db : HasDerivAt (fun t => b (y t)) (2 * ⟪y 0,-v + (-s) • x⟫) 0 :=
    dy.norm_sq.const_add 1
  have h := (da.rpow_const (p := 4/ex.p) (Or.inl (exp_pos _).ne')).mul
    ((db.rpow_const (p := -r) (Or.inl (bp _).ne')).const_mul (Z ^ (-(1/ex.p))))
  simp_rw [F,bubbleEq]
  refine h.congr_deriv ?_
  simp only [a₀,y₀,one_rpow,Real.rpow_sub_one (bp x).ne',inner_add_right,inner_neg_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm x v,WithLp.prod_inner_apply,
    S,Real.inner_apply,pval,W,w,r]
  have p := bp x
  field_simp
  unfold b
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- Physical Funk–Hecke example for the nonnegative local coefficient.
The probability on the sphere is the rotation-invariant pushforward of
the normalized fourth-power density. Both eigen-equations hold pointwise.
The last sequence keeps one extremal component and attains the smaller
coefficient in the limit. -/
theorem pure_lieb_diagonal_n4_alpha3_funk_hecke :
    let e := liebDiagonalExponents 4 (by decide) 3 (by norm_num) (by norm_num)
    let V := WithLp 2 (X 4 × ℝ)
    let D := Metric.sphere (0 : V) 1
    let b := fun x : X 4 => 1 + ‖x‖^2
    let Z := ∫ x, (b x ^ 4)⁻¹
    let m := fun x => Z⁻¹ * (b x ^ 4)⁻¹
    let μ := volume.withDensity fun x => ENNReal.ofReal (m x)
    let F := fun x => Z ^ (-(1/e.p)) * liebBubble 4 3 x
    let S := fun x => (WithLp.toLp 2 ((2 / b x) • x, 1 - 2 / b x) : V)
    let M := ∫ y, b y ^ (-(7/2:ℝ))
    let K := fun x y => (2 * Z / M) * ‖S x - S y‖⁻¹
    let T := fun (f : RF 4) x => ∫ y, K x y * f y ∂μ
    let Eig := fun s : ℝ => ∃ f : RF 4, MemLp f 2 μ ∧ (¬ f =ᵐ[μ] 0) ∧
      ∀ᵐ x ∂μ, T f x = s * f x
    let Q := fun (s x y : ℝ) => 2*(e.p-1)/e.p^2 * x^2 +
      2*(e.q-1)/e.q^2 * y^2 - 4*s/(e.p*e.q)*x*y
    let d := bareMazurDistSq e
    let δ := bianchiEgnellDeficit e
    (e.p = 8/7 ∧ e.q = 8/7 ∧ e.P = 7 ∧ e.Q = 7 ∧ e.lam = 1 ∧ e.P*(1/7) = 1) ∧
    (0 < Z ∧ 0 < M ∧ 2*Z/M = 5/4 ∧ IsProbabilityMeasure μ) ∧
    (IsBareExtremal e F F ∧ ∀ x, F x ^ e.p = m x) ∧
    (∀ x y, ‖S x - S y‖ = 2 * ‖x-y‖ / (√(b x) * √(b y))) ∧
    (∀ (v : X 4) (s : ℝ) (x : X 4),
      HasDerivAt (fun t : ℝ => exp (-s*t) ^ (4/e.p) * F (exp (-s*t) • (x - t • v)))
        (7/2 * F x * ⟪(WithLp.toLp 2 (v,s) : V),S x⟫) 0) ∧
    (∀ x y, swKernel 4 e.α e.β e.γ x y = ‖x-y‖⁻¹) ∧
    (∀ x g, opL e (fun y => F y * g y) x /
      ((sharpSWConstant e).toReal * F x ^ (e.p-1)) = T g x) ∧
    (∀ g : RF 4, MemLp g 2 μ → ∀ᵐ x ∂μ, Integrable (fun y => K x y * g y) μ) ∧
    (∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator A ∧ A† = A ∧
      ∀ f : Lp ℝ 2 μ, (A f : RF 4) =ᵐ[μ] T f) ∧
    (∃ st : X 4 → D, Measurable st ∧ (∀ x, (st x : V) = S x) ∧
      let σ := μ.map st
      let isMode := fun (h : V → ℝ) (s : ℝ) =>
        MemLp (fun z : D => h z) 2 σ ∧ (¬ (fun z : D => h z) =ᵐ[σ] 0) ∧
        MemLp (fun x => h (S x)) 2 μ ∧ (¬ (fun x => h (S x)) =ᵐ[μ] 0) ∧
        (∀ z : D, (2*Z/M) * (∫ w : D, ‖(z:V) - w‖⁻¹ * h w ∂σ) = s * h z) ∧
        (∀ x, T (fun y => h (S y)) x = s * h (S x))
      IsProbabilityMeasure σ ∧
      (∀ (O : V ≃ₗᵢ[ℝ] V) (g : V → ℝ), Measurable g →
        (∫ z : D, g z ∂σ) = ∫ z : D, g (O z) ∂σ) ∧
      (∀ z : D, Integrable (fun w : D => ‖(z:V) - w‖⁻¹) σ) ∧
      isMode (fun _ => 1) 1 ∧
      ∀ v : V, ‖v‖ = 1 →
        (Δ (fun z : V => ⟪v,z⟫) = 0 ∧
         Δ ((fun z : V => ⟪v,z⟫^2 - ‖v‖^2/5 * ‖z‖^2) : V → ℝ) = 0) ∧
        isMode (fun z => ⟪v,z⟫) (1/7) ∧
        isMode (fun z => ⟪v,z⟫^2 - ‖v‖^2/5) (1/21)) ∧
    (∀ s, s ≠ 0 → Eig s → ∃ l : ℕ,
      s = (ascPochhammer ℝ l).eval (1/2) / (ascPochhammer ℝ l).eval (7/2)) ∧
    IsGreatest {s | 0 < s ∧ s < 1/7 ∧ Eig s} (1/21) ∧
    (∀ s, 0 < s → s < 1/7 → Eig s → ∀ x y, x^2+y^2 = 1 → 7/48 ≤ Q s x y) ∧
    (∃ x y, x^2+y^2 = 1 ∧ Q (1/21) x y = 7/48) ∧
    (min 1 (e.p-1)/e.p = 1/8 ∧ 2*(e.p-1)/e.p^2 - 2*(1/21)/e.p^2 = 7/48) ∧
    c_loc e = ((1/8 : ℝ) : EReal) ∧ (1/8 : ℝ) < 7/48 ∧
    ∃ z : ℕ → RF 4 × RF 4,
      (∀ j, UnitNonneg e (z j).1 (z j).2 ∧
        (∃ f g, IsBareExtremal e f g ∧ ((z j).1 = f ∨ (z j).2 = g)) ∧
        0 < d (z j).1 (z j).2) ∧
      Tendsto (fun j => d (z j).1 (z j).2) atTop (𝓝 0) ∧
      Tendsto (fun j => δ (z j).1 (z j).2 / d (z j).1 (z j).2) atTop (𝓝 (1/8)) := by
  intro e V D b₀ Z₀ m μ₀ F₀ S₀ M₀ K₀ T₀ Eig Q d δ
  have quad (v : E) (hv : ‖v‖ = 1) := mode
    (h := fun z => ⟪v,z⟫^2 - ‖v‖^2/5) (by fun_prop) (s := 1/21) (by norm_num)
    (fun z hz => ((spherical z hz).2 v).2)
    ⟨v,hv,by rw [real_inner_self_eq_norm_sq,hv]; norm_num⟩
  have cs := concentration ex
  have k : min (min 1 (ex.p-1)/ex.p) (min 1 (ex.q-1)/ex.q) = 1/8 := by
    norm_num [ex,liebDiagonalExponents,min_def]
  dsimp only at cs
  rw [k] at cs
  refine ⟨?_,⟨bubbleMass_pos (by decide : 1 ≤ 4),posM,normalization,
    inferInstanceAs (IsProbabilityMeasure μ)⟩,optimizer,chord,tangent,?_,conditional,?_,
    exactLower.2,?_,?_,?_,?_,?_,?_,le_antisymm cs.1.2
      ((EReal.coe_le_coe_iff.mpr exactLower.1).trans cs.1.1),by norm_num,cs.2⟩
  · norm_num [e,liebDiagonalExponents,BareExponents.P,BareExponents.Q,BareExponents.lam]
  · intro x y
    norm_num [swKernel,e,liebDiagonalExponents,Real.rpow_neg_one]
  · intro g hg
    change MemLp g 2 μ at hg
    exact (kernelProd (hg.integrable (by norm_num))).prod_right_ae
  · refine ⟨stereo,measurableStereo,fun _ => rfl,inferInstanceAs (IsProbabilityMeasure σ),
      ?_,?_,?_,?_⟩
    · intro O g hg
      exact (sphereAvg hg).trans ((invariant O g).trans
        (sphereAvg (g := fun z => g (O z)) (hg.comp O.continuous.measurable)).symm)
    · intro z
      have h := (spherical z (by simp)).1
      rw [C,← sphereAvg (g := fun w => ‖(z:E) - w‖⁻¹ * 1) (by fun_prop)] at h
      simp only [mul_one] at h
      by_contra hn
      change ¬ Integrable (fun w : Ω => ‖(z:E) - w‖⁻¹) σ at hn
      rw [integral_undef hn,mul_zero] at h
      exact zero_ne_one h
    · exact mode continuous_const one_ne_zero
        (fun z hz => by simpa using (spherical z hz).1) ⟨N,unitN,one_ne_zero⟩
    · intro v hv
      exact ⟨harmonics v,mode (h := fun z => ⟪v,z⟫) (by fun_prop) (by norm_num)
        (fun z hz => ((spherical z hz).2 v).1)
        ⟨v,hv,by rw [real_inner_self_eq_norm_sq,hv]; norm_num⟩,quad v hv⟩
  · rintro s hs ⟨f,hf,ne,he⟩
    obtain ⟨l,hl⟩ := spectrum hf ne hs he
    exact ⟨l,by norm_num [conformalEig] at hl; exact hl⟩
  · obtain ⟨_,_,hf,ne,_,he⟩ := quad N unitN
    refine ⟨⟨by norm_num,by norm_num,_,hf,ne,ae_of_all _ he⟩,?_⟩
    rintro s ⟨hp,hs,f,hf,ne,he⟩
    exact (block hp hs hf ne he).1
  · rintro s hp hs ⟨f,hf,ne,he⟩
    exact (block hp hs hf ne he).2
  · refine ⟨√(1/2),√(1/2),?_,?_⟩
    · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num
    · unfold Q
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),mul_assoc _ (√(1/2)),
        Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num [e,liebDiagonalExponents]
  · have h := LocalBE.concentration_strict_example
    exact ⟨h.2.1,by rw [← h.1]; exact h.2.2.1⟩

end HlsLean.FunkHeckeEx

/-! ## Recursive type closure and kernel dependencies

Check the dependencies of every local declaration, including auxiliary
proofs. For each exported type follow all references through imported
types, and also open the definitions and inductives of the dictionary.
-/

open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let exports := #[`HlsLean.FunkHeckeEx.pure_lieb_diagonal_n4_alpha3_funk_hecke,
    `HlsLean.FunkHeckeEx.pure_theorem_6_unified_with_lieb_diagonal]
  let mut count : Nat := 0
  for (n,ci) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := ci then throwError "Local postulate {n}"
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
  for n in exports do
    let some (.thmInfo th) := env.constants.map₂.find? n | throwError "Missing theorem {n}"
    let mut pending := th.type.getUsedConstants
    let mut seen : Std.HashSet Name := {}
    let mut dict : Nat := 0
    while let some c := pending.back? do
      pending := pending.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some i := env.getModuleIdxFor? c | throwError "Local symbol {c} in type closure of {n}"
      let m := env.header.moduleNames[i.toNat]!
      let some info := env.find? c | throwError "Unresolved constant {c}"
      pending := pending ++ info.type.getUsedConstants
      if m == `HlsLean.PureBareDefinitions then
        unless (`HlsLean.PureBare).isPrefixOf c do throwError "Unexpected dictionary name {c}"
        dict := dict + 1
        if let some v := info.value? (allowOpaque := true) then
          pending := pending ++ v.getUsedConstants
        match info with
        | .inductInfo ind =>
          pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
          if isStructure env c then
            for field in getStructureFields env c do
              let some p := getProjFnForField? env c field | throwError "Missing {c}.{field}"
              pending := pending.push p
        | .ctorInfo ctor => pending := pending.push ctor.induct
        | .recInfo ri =>
          pending := pending ++ ri.all.toArray
          for r in ri.rules do pending := (pending.push r.ctor) ++ r.rhs.getUsedConstants
        | _ => pure ()
      else
        unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m do
          throwError "Forbidden type dependency {m} / {c} of {n}"
    let deps ← Lean.collectAxioms n
    logInfo m!"{n}  Lean.collectAxioms = {deps}  closure = {seen.size}  PureBare = {dict}"
  logInfo m!"Checked {count} local declarations. No local axioms or type leaks."
