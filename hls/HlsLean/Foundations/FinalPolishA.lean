import HlsLean.Foundations.ParityStrengthenings
import HlsLean.Foundations.ConformalHessianFourSquares
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Lean.Util.CollectAxioms

/-! # Regularity, conformal variance and real sign alignment -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace HlsLean.FinalPolishA
open PureBare
open PureBareCoreEquiv (toBare)
variable {n : ℕ}
set_option maxHeartbeats 1800000

section Signs
open Stability
open private unit_of_norm anchor_slots unit_sign cast_unit sign_norm lp_slot sInf_bound
  inf_le_power exists_anchor from HlsLean.Foundations.PowerSharpnessAllOrders
open private realMazur phase_error change_phase quadratic_inf local_transfer
  from HlsLean.Foundations.ParityStrengthenings

private lemma cast_cost (p : ℝ) (f F : RF n) (a : ℝ) :
    mazurDistSq volume p (fun x => (f x : ℂ)) (fun x => (a : ℂ) * (F x : ℂ)) =
      mazurDistSq volume p f (fun x => a * F x) := by
  have h (x : ℝ) : mazur p (x : ℂ) = (mazur p x : ℝ) := by
    simp [mazur, radial, Complex.real_smul]
  unfold mazurDistSq
  simp_rw [← Complex.ofReal_mul,h,← Complex.ofReal_sub,Complex.norm_real]

/-- A wrong product of real signs has phase error exactly two. Consequently
a free comparison of cost below one quarter already has the right product. -/
private lemma sign_repair (e : BareExponents n) {f g : RF n} (h : UnitR e f g)
    {σ : ℝ} (hs : σ ∈ ({-1,1} : Set ℝ))
    (he : σ * |swFunctional n e.α e.β e.γ f g| = swFunctional n e.α e.β e.γ f g)
    {F G : RF n} (H : IsBareExtremal e F G) {u v : ℝ}
    (hu : u ∈ ({-1,1} : Set ℝ)) (hv : v ∈ ({-1,1} : Set ℝ)) :
    let cost := fun a => mazurDistSq volume e.p f (fun x => a * F x) +
      mazurDistSq volume e.q g (fun x => v * G x)
    ∃ w ∈ ({-1,1} : Set ℝ), w*v = σ ∧ cost w ≤ 34*cost u ∧
      cost w ≤ cost u + 132*(cost u)^2 := by
  intro cost
  have ha := cast_unit (unit_of_norm e.p_pos h.1.aemeasurable h.2.2.1)
  have hb := cast_unit (unit_of_norm e.q_pos h.2.1.aemeasurable h.2.2.2)
  have hh := ComplexExt.swFunctionalComplex_ofReal (toBare e)
    (ComplexExt.swProd_real_integrable_of_memLp (toBare e) h.1 h.2.1)
  have ht := ComplexExt.norm_swFunctionalComplex_le_sharp_of_unit (toBare e)
    (Complex.ofRealCLM.comp_memLp' h.1) (Complex.ofRealCLM.comp_memLp' h.2.1)
    ((eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real (f x))).trans h.2.2.1)
    ((eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real (g x))).trans h.2.2.2)
  have herr := phase_error (toBare e) ha hb (F := F) (G := G) H
    (sign_norm hu) (sign_norm hv) (sign_norm hs) (by
      rw [hh,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_mul]
      exact congrArg Complex.ofReal he) ht
  rw [cast_cost,cast_cost,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at herr
  change (σ-u*v)^2 ≤ 16 * cost u at herr
  have hn : 0 ≤ cost u := by linarith [sq_nonneg (σ-u*v)]
  by_cases hp : u*v = σ
  · exact ⟨u,hu,hp,by linarith,by nlinarith⟩
  have hd : (σ-u*v)^2 = 4 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu hv hs
    grind
  let w := σ*v
  have hw : w ∈ ({-1,1} : Set ℝ) := by
    unfold w
    rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
  have hwv : w*v = σ := by unfold w; rcases hv with rfl | rfl <;> ring
  have hc := change_phase e.p_pos ha (anchor_slots (toBare e) H).1 (sign_norm hu) (sign_norm hw)
  have hw' : ‖(w : ℂ) - u‖ = ‖(σ : ℂ) - (u:ℂ)*v‖ := by
    rw [← hwv,Complex.ofReal_mul w v,← sub_mul,norm_mul,sign_norm hv,mul_one]
  rw [cast_cost,cast_cost,hw',← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at hc
  have hq : 0 ≤ mazurDistSq volume e.q g (fun x => v * G x) :=
    integral_nonneg fun _ => sq_nonneg _
  have hl : cost w ≤ 34 * cost u := by
    unfold cost at herr ⊢
    linarith! only [hc,herr,hq]
  exact ⟨w,hw,hwv,hl,by nlinarith [mul_le_mul_of_nonneg_right herr hn]⟩

/-- Real form of §6. The sign at a vanishing pairing is arbitrary.
The same constrained orbit is used in the two global stability bounds. -/
theorem pure_section6_fixed_sign_product (e : BareExponents n) :
    let D := bianchiEgnellDeficitReal e
    let J := swFunctional n e.α e.β e.γ
    let signs := ({-1,1} : Set ℝ)
    let fixed (σ : ℝ) (f g : RF n) :=
      ∃ (F G : RF n) (u v : ℝ), IsBareExtremal e F G ∧ u ∈ signs ∧ v ∈ signs ∧
        u*v = σ ∧ f = (fun x => u * F x) ∧ g = (fun y => v * G y)
    let d (σ : ℝ) (f g : RF n) := sInf {r : ℝ | ∃ F G, fixed σ F G ∧
      r = (∫ x, ‖bareMazurMap e.p (f x) - bareMazurMap e.p (F x)‖^2) +
          (∫ y, ‖bareMazurMap e.q (g y) - bareMazurMap e.q (G y)‖^2)}
    let L (σ : ℝ) := powerDistAt e (fixed σ) (max 2 e.p) (max 2 e.q)
    let δ := bareMazurDistSqReal e
    ∃ c c' K : ℝ, 0 < c ∧ 0 < c' ∧ 0 < K ∧ K = 132 ∧
      (∀ f g, UnitR e f g → ∀ σ ∈ signs, σ * |J f g| = J f g →
        δ f g ≤ d σ f g ∧ d σ f g ≤ 34 * δ f g ∧
        d σ f g ≤ δ f g + K * (δ f g)^2 ∧
        c * d σ f g ≤ D f g ∧ D f g ≤ 4 * d σ f g ∧ c' * L σ f g ≤ D f g) ∧
      ∀ σ : RF n → RF n → ℝ,
        (∀ f g, UnitR e f g → σ f g ∈ signs ∧ σ f g * |J f g| = J f g) →
        localCoefficient (UnitR e) D (fun f g => d (σ f g) f g) = c_locReal e := by
  intro D J signs fixed d L δ
  obtain ⟨c,_,hc,_,stab⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real (toBare e)
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor (toBare e)
  let B := max (comparison 2 e.p) (comparison 2 e.q)
  have hB : 0 < B := (comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  have hc' : 0 < c/34 := by positivity
  have free (f g) (h : UnitR e f g) : c * δ f g ≤ D f g ∧ D f g ≤ 4 * δ f g := by
    unfold δ
    rw [realMazur]
    have t := stab f g h.1.aemeasurable h.2.1.aemeasurable h.2.2.1 h.2.2.2
    exact ⟨t.1,t.2.1⟩
  have bounds (f g) (h : UnitR e f g) (σ) (hs : σ ∈ signs) (he : σ * |J f g| = J f g) :
      δ f g ≤ d σ f g ∧ d σ f g ≤ 34 * δ f g ∧ d σ f g ≤ δ f g + 132 * (δ f g)^2 := by
    unfold δ
    rw [realMazur]
    have hfix : fixed σ (fun x => 1 * F₀ x) (fun y => σ * G₀ y) :=
      ⟨F₀,G₀,1,σ,h₀,by simp [signs],hs,one_mul _,rfl,rfl⟩
    have fit (F G : RF n) (u v : ℝ) (H : IsBareExtremal e F G)
        (hu : u ∈ signs) (hv : v ∈ signs) (hp : u*v = σ) :
        d σ f g ≤ mazurDistSq volume e.p f (fun x => u * F x) +
          mazurDistSq volume e.q g (fun x => v * G x) := by
      unfold d
      refine inf_le_power ⟨_,_,⟨F,G,u,v,H,hu,hv,hp,rfl,rfl⟩,rfl⟩ ?_
      rintro _ ⟨_,_,_,rfl⟩
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    refine ⟨le_csInf ⟨_,_,_,hfix,rfl⟩ ?_,
      sInf_bound (by norm_num) ⟨_,F₀,G₀,1,1,h₀,by simp,by simp,rfl⟩ ?_,
      ?_⟩
    · rintro _ ⟨_,_,⟨F,G,u,v,H,hu,hv,_,rfl,rfl⟩,rfl⟩
      refine inf_le_power ⟨F,G,u,v,H,hu,hv,rfl⟩ ?_
      rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · rintro _ ⟨F,G,u,v,H,hu,hv,rfl⟩
      obtain ⟨w,hw,hp,hl,_⟩ := sign_repair e h hs he H hu hv
      exact (fit F G w v H hw hv hp).trans hl
    apply quadratic_inf
    · exact ⟨_,F₀,G₀,1,1,h₀,by simp,by simp,rfl⟩
    · rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · rintro _ ⟨F,G,u,v,H,hu,hv,rfl⟩
      obtain ⟨w,hw,hp,_,hl⟩ := sign_repair e h hs he H hu hv
      exact (fit F G w v H hw hv hp).trans hl
  refine ⟨c/34,c/34/B,132,hc',div_pos hc' hB,by norm_num,rfl,?_,?_⟩
  · intro f g h σ hs he
    obtain ⟨a,b,k⟩ := bounds f g h σ hs he
    have low : c/34 * d σ f g ≤ D f g := by
      linarith only [mul_le_mul_of_nonneg_left b hc.le,(free f g h).1]
    refine ⟨a,b,k,low,(free f g h).2.trans (by gcongr),?_⟩
    have hfix : fixed σ (fun x => 1 * F₀ x) (fun y => σ * G₀ y) :=
      ⟨F₀,G₀,1,σ,h₀,by simp [signs],hs,one_mul _,rfl,rfl⟩
    have hL : L σ f g ≤ B * d σ f g := by
      refine sInf_bound hB ⟨_,_,_,hfix,rfl⟩ ?_
      rintro _ ⟨_,_,⟨F,G,u,v,H,hu,hv,he',rfl,rfl⟩,rfl⟩
      obtain ⟨hF,hG⟩ := anchor_slots (toBare e) H
      have hp := lp_slot e.hp (unit_of_norm e.p_pos h.1.aemeasurable h.2.2.1)
        (unit_sign hF hu) (le_max_left _ (comparison 2 e.q))
      have hq := lp_slot e.hq (unit_of_norm e.q_pos h.2.1.aemeasurable h.2.2.2)
        (unit_sign hG hv) (le_max_right (comparison 2 e.p) _)
      rw [mul_add]
      refine le_trans ?_ (add_le_add hp hq)
      refine inf_le_power ⟨_,_,⟨F,G,u,v,H,hu,hv,he',rfl,rfl⟩,rfl⟩ ?_
      rintro _ ⟨_,_,_,rfl⟩
      exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    calc
      _ ≤ c/34/B * (B * d σ f g) := mul_le_mul_of_nonneg_left hL (div_pos hc' hB).le
      _ = c/34 * d σ f g := by field_simp
      _ ≤ _ := low
  · intro σ hs
    apply local_transfer (UnitR e) D δ _ (show (0:ℝ) < 132 by norm_num)
    intro f g h
    obtain ⟨a,b,k⟩ := bounds f g h _ (hs f g h).1 (hs f g h).2
    have hn : 0 ≤ δ f g := by linarith only [a,b]
    exact ⟨hn,a,b,k,(mul_nonneg hc.le hn).trans (free f g h).1,(free f g h).2⟩

end Signs

section Chord
open ProbabilityTheory SmoothDependence SmoothAnalytic SmoothAnalytic.Diagonal
open LiebExistence Real
open private Diagonal.affine Diagonal.attains from HlsLean.Foundations.SmoothAnalyticHessian
open private trigamma_diff from HlsLean.Foundations.ConformalHessianFourSquares

private def law (hn : 1 ≤ n) (a : ℝ) :=
  joint (family hn a).toGlobal (rho hn) (rho hn)

private def score (hn : 1 ≤ n) :=
  observable (rho hn) (rho hn) (velocity n)

private lemma optimal (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) n) :
    (family hn t).toGlobal.pairing (inputs (family hn t).toGlobal (rho hn) (rho hn)) =
      sharpConst (family hn t).toGlobal := Diagonal.attains (family_spec hn ht).1

/- For every nearby order the same probability density is optimal. Thus
the logarithmic moment generating function gives equality in the envelope
bound, including its second derivative. -/
private lemma score_variance (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) n) :
    MemLp (score hn) 2 (law hn a) ∧ Stability.variance (law hn a) (score hn) =
      (1/4:ℝ) * (deriv (deriv (log ∘ Gamma)) (a/2) -
        deriv (deriv (log ∘ Gamma)) (((n:ℝ)+a)/2)) := by
  let μ := law hn a
  let Z := score hn
  let G := cgf Z μ
  let C := fun t : ℝ => if ht : t ∈ Ioo (0:ℝ) (n:ℝ)
    then (Bare.sharpSWConstant (Bare.liebDiagonalExponents n hn t ht.1 ht.2)).toReal else 0
  let L := fun t => log (C t)
  have : IsProbabilityMeasure μ := joint_prob (optimal hn ha)
  have hi : 0 ∈ interior (integrableExpSet Z μ) :=
    interior_exp (Diagonal.affine hn) (by rwa [isOpen_Ioo.interior_eq] :
      a ∈ interior (Ioo (0:ℝ) n)) (rho hn) (rho hn)
  refine ⟨by simpa using memLp_of_mem_interior_integrableExpSet hi 2,?_⟩
  have hg : AnalyticAt ℝ G 0 := analyticAt_cgf hi
  have hc : deriv (deriv G) 0 = Stability.variance μ Z := by
    have hh := iteratedDeriv_two_cgf_eq_integral hi
    rw [iteratedDeriv_succ,iteratedDeriv_one,mgf_zero,div_one,deriv_cgf_zero hi,
      probReal_univ,div_one] at hh
    simpa only [zero_mul,exp_zero,mul_one,Stability.variance,Stability.centered] using hh
  have eqC (t : ℝ) (ht : t ∈ Ioo (0:ℝ) n) :
      C t = sharpConst (family hn t).toGlobal := by
    simp only [C,family,dite_eq_left ht,BareBridge.sharpSWConstant_eq_global_sharp]
    rfl
  have eq : L =ᶠ[𝓝 a] fun t => G (t-a) + L a := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    change log (C t) = log (mgf Z μ (t-a)) + log (C a)
    have mg : mgf Z μ (t-a) = sharpConst (family hn t).toGlobal / sharpConst (family hn a).toGlobal :=
      (frozen_mgf (Diagonal.affine hn a ha t ht) (rho hn) (rho hn)).2.trans
        (congrArg (· / sharpConst (family hn a).toGlobal) (optimal hn ht))
    rw [eqC t ht,eqC a ha,mg,log_div (sharpConst_pos _).ne' (sharpConst_pos _).ne',sub_add_cancel]
  have lim : Tendsto (fun t : ℝ => t-a) (𝓝 a) (𝓝 0) := by
    simpa using ((hasDerivAt_id' a).sub_const a).continuousAt.tendsto
  have first : deriv L =ᶠ[𝓝 a] fun t => deriv G (t-a) := by
    filter_upwards [eq.eventuallyEq_nhds,lim.eventually hg.eventually_analyticAt] with t he hd
    have d := (hd.differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const a)).add_const (L a)
    rw [mul_one] at d
    exact (d.congr_of_eventuallyEq he).deriv
  have second := hg.deriv.differentiableAt.hasDerivAt.comp_of_eq a
    ((hasDerivAt_id' a).sub_const a) (sub_self a).symm
  rw [mul_one] at second
  have dd : deriv (deriv L) a = Stability.variance μ Z :=
    (second.congr_of_eventuallyEq first).deriv.trans hc
  have key := (ConformalEndpoint.bare_diagonal_hessian_exact hn).2.2.2.2 a ha
  rw [← dd, show ((n:ℝ)+a)/2 = a/2 + n/2 by ring]
  exact key.2.2.2.1.trans (congrArg ((1/4:ℝ) * ·)
    (trigamma_diff (half_pos ha.1) (half_pos (ha.1.trans ha.2))).symm)

private def chord (z : X n × X n) :=
  log (2 * ‖z.1-z.2‖ / (√(bracket z.1) * √(bracket z.2)))

private lemma chord_eq (hn : 1 ≤ n) {a : ℝ} :
    chord =ᵐ[law hn a] fun z => score hn z + (log 2 + log (mass₀ n) / n) := by
  refine Filter.EventuallyEq.filter_mono ?_ (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_prod_ne (family hn a).toGlobal] with z hz
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx := bracket_pos z.1
  have hy := bracket_pos z.2
  have hp := mass₀_pos hn
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hv : alphaDot n (velocity n) = 1 := by
    simp only [alphaDot,velocity,add_zero]
    field_simp
    ring
  unfold chord score observable
  rw [hv,log_div (by positivity) (by positivity),log_mul (by norm_num) hd.ne',
    log_mul (sqrt_pos_of_pos hx).ne' (sqrt_pos_of_pos hy).ne',log_sqrt hx.le,log_sqrt hy.le]
  simp only [rho,velocity,log_mul (inv_pos.mpr hp).ne' (rpow_pos_of_pos hx _).ne',
    log_mul (inv_pos.mpr hp).ne' (rpow_pos_of_pos hy _).ne',log_inv,
    log_rpow hx,log_rpow hy,zero_mul,sub_zero,one_mul]
  field_simp
  ring

private lemma variance_shift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} {b : ℝ} (h : MemLp Z 2 μ)
    (e : Y =ᵐ[μ] fun z => Z z + b) :
    MemLp Y 2 μ ∧ Stability.variance μ Y = Stability.variance μ Z := by
  refine ⟨MemLp.ae_eq e.symm (h.add (memLp_const b)),?_⟩
  unfold Stability.variance Stability.centered
  rw [integral_congr_ae e,integral_add (h.integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx,add_sub_add_right_eq_sub]

/-- The normalized Euclidean Lieb law, written in logarithmic density
coordinates. Its observable is the logarithm of the stereographic chord.
The Hessian uses the physical centered second moment itself. -/
theorem pure_prop_16_chord_variance_eq_trigamma {α : ℝ} (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) :
    let e := liebDiagonalExponents n hn α ha han
    let b (x : X n) := 1 + ‖x‖^2
    let M := ∫ x : X n, b x ^ (-(n:ℝ))
    let m (x : X n) := M⁻¹ * b x ^ (-(n:ℝ))
    let μ := (volume.prod volume).withDensity fun z : X n × X n => ENNReal.ofReal
      (exp (1/e.p * log (m z.1) + 1/e.q * log (m z.2) +
        (α-(n:ℝ)) * log ‖z.1-z.2‖) / (sharpSWConstant e).toReal)
    let Z := fun z : X n × X n => log (2 * ‖z.1-z.2‖ / (√(b z.1) * √(b z.2)))
    let V := ∫ z, (Z z - ∫ t, Z t ∂μ)^2 ∂μ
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
    IsProbabilityMeasure μ ∧ MemLp Z 2 μ ∧ V = A ∧
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < V ∧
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
          dα^2 * V + 1/2 * (∑' l, evenPart l) + c^2/2 * ∑' l, oddPart l := by
  intro e b M m μ Z V y D k a θ Rp Rm ψ₁ A
  have ha' : α ∈ Ioo (0:ℝ) n := ⟨ha,han⟩
  have eq : μ = law hn α := by
    have ch : (sharpSWConstant e).toReal = sharpConst (family hn α).toGlobal := by
      rw [family,dite_eq_left ha']
      exact congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp (toBare e))
    unfold μ
    rw [ch]
    unfold law joint logKernel
    simp only [family,dite_eq_left ha',Bare.BareExponents.toGlobal,Bare.liebDiagonalExponents,
      zero_mul,sub_zero]
    rfl
  have : IsProbabilityMeasure (law hn α) := joint_prob (optimal hn ha')
  obtain ⟨hi,hv⟩ := score_variance hn ha'
  obtain ⟨hz,hd⟩ := variance_shift hi (chord_eq hn)
  have hV : V = A := by
    change Stability.variance μ Z = A
    rw [eq]
    exact hd.trans hv
  refine ⟨eq.symm ▸ (inferInstance : IsProbabilityMeasure (law hn α)),?_,hV,?_⟩
  · rw [eq]
    exact hz
  · rw [hV]
    exact ConformalHessian.pure_prop_conformal_hessian_four_squares hn ha han

end Chord

/-! ## A local inverse for the translated integral equations

We work in the uniform norm on a compact ball. The derivative of the
pointwise power is bounded there, even for exponents below one, since
the continuous representatives have a positive minimum. Only the small
singular part of the kernel is retained in the linearization. -/

section Calculus

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private def act (A : C(K,E →L[ℝ] F)) (u : C(K,E)) : C(K,F) :=
  ⟨fun z => A z (u z), A.continuous.clm_apply u.continuous⟩

private def action : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let L : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) := by
    refine LinearMap.mk₂ ℝ act ?_ ?_ ?_ ?_
    · intro a b u; ext z; rfl
    · intro c a u; ext z; rfl
    · intro a u v; ext z; exact (a z).map_add _ _
    · intro c a u; ext z; exact (a z).map_smul c _
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) L 1 fun a u => ?_
  rw [one_mul]
  refine ((L a u).norm_le (by positivity)).mpr fun z => ?_
  exact ((a z).le_of_opNorm_le (a.norm_coe_le_norm z) (u z)).trans
    (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm z) (norm_nonneg _))

/-- Smooth superposition in the uniform norm. -/
private lemma smooth_comp (g : C(E,F)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun u : C(K,E) => g.comp u) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero => simpa using (ContinuousMap.continuous_postcomp g (X := K))
  | succ k ih =>
    obtain ⟨hd,hs⟩ := contDiff_infty_iff_fderiv.mp hg
    let A : C(E,E →L[ℝ] F) := ⟨fderiv ℝ g,hs.continuous⟩
    let D := fun u : C(K,E) => action (A.comp u)
    have hA : ContDiff ℝ k (action (K := K) (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff _
    have hD : ContDiff ℝ k D := hA.comp (ih A hs)
    have he (u : C(K,E)) : HasFDerivAt (fun v => g.comp v) (D u) u := by
      rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
        (hD.continuous.continuousAt (Metric.ball_mem_nhds (D u) hε))
      filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
      refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun z => ?_
      let ev : C(K,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ z
      exact (convex_ball u δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun w => g (w z)) (f' := fun w => (A (w z)).comp ev) (φ := (A (u z)).comp ev)
        (fun w _ => ((hd (w z)).hasFDerivAt.comp w ev.hasFDerivAt).hasFDerivWithinAt)
        (fun w hw => by
          have h : dist (D w) (D u) < ε := hball hw
          rw [dist_eq_norm] at h
          apply ContinuousLinearMap.opNorm_le_bound _ hε.le
          intro j
          exact (((D w-D u) j).norm_coe_le_norm z).trans
            ((D w-D u).le_of_opNorm_le h.le j))
        (Metric.mem_ball_self hδ) hv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨fun u => (he u).differentiableAt,by simp,
      (funext fun u => (he u).fderiv).symm ▸ hD⟩

/-- Smoothness of a continuous solution of W - T N(W) = R when T is small. -/
private lemma inverse_step [CompleteSpace E] (N : E → E) (hN : ContDiff ℝ ∞ N)
    (W : F → E) (hW : ContinuousAt W 0) (T : E →L[ℝ] E)
    (ht : ‖T‖ * ‖fderiv ℝ N (W 0)‖ < 1)
    (hr : ContDiffAt ℝ ∞ (fun t => W t - T (N (W t))) 0) :
    ContDiffAt ℝ ∞ W 0 := by
  let f : E → E := fun u => u - T (N u)
  have hs : ContDiffAt ℝ ∞ f (W 0) :=
    (contDiff_id.sub (T.contDiff.comp hN)).contDiffAt
  let D := T.comp (fderiv ℝ N (W 0))
  have hD : ‖D‖ < 1 := (T.opNorm_comp_le _).trans_lt ht
  let L := ContinuousLinearEquiv.ofUnit (Units.oneSub D hD)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hd : HasFDerivAt f (L : E →L[ℝ] E) (W 0) :=
    (hasFDerivAt_id (𝕜 := ℝ) (W 0)).sub
      (T.hasFDerivAt.comp _ ((hN.differentiable hn) _).hasFDerivAt)
  have hi : ContDiffAt ℝ ∞ (fun t => hs.localInverse hd hn (f (W t))) 0 :=
    (hs.to_localInverse hd hn).comp 0 hr
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [hW.eventually (hs.hasStrictFDerivAt' hd hn).eventually_left_inverse] with t ht
  exact ht.symm

private lemma away [HasContDiffBump E] (g : E → ℝ) (φ : ContDiffBump (0 : E))
    (hg : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x) :
    ContDiff ℝ ∞ (fun x => (1 - φ x) * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [φ.eventuallyEq_one] with y hy
    simp [show φ y = 1 from hy]
  exact (contDiffAt_const.sub φ.contDiffAt).mul (hg x h)

private lemma clippedPower (q r : ℝ) (hr : 0 < r) :
    ∃ g : C(ℝ,ℝ), ContDiff ℝ ∞ g ∧ ∀ x ≥ r, g x = x ^ q := by
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have h := away (fun x : ℝ => x ^ q) φ (fun _ hx => Real.contDiffAt_rpow_const_of_ne hx)
  refine ⟨⟨_,h.continuous⟩,h,fun x hx => ?_⟩
  have he : φ x = 0 := φ.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_of_nonneg (hr.le.trans hx)]; exact hx)
  change (1-φ x) * x ^ q = _
  rw [he,sub_zero,one_mul]

end Calculus

section Integration

variable {K B : Type} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
  [TopologicalSpace B] [CompactSpace B]
  {w : X n → ℝ} {P : K → X n → B}

omit [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K] in
private lemma avg_int (hw : Integrable w) (hP : ∀ x, Continuous (P x))
    (u : C(B,ℝ)) (x : K) : Integrable (fun z => w z * u (P x z)) := by
  refine (hw.norm.mul_const ‖u‖).mono'
    (hw.aestronglyMeasurable.mul (u.continuous.comp (hP x)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)

private def avg (hw : Integrable w) (hP : ∀ x, Continuous (P x))
    (hQ : ∀ z, Continuous (fun x => P x z)) (u : C(B,ℝ)) : C(K,ℝ) where
  toFun x := ∫ z, w z * u (P x z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖w z‖ * ‖u‖)
      (Eventually.of_forall fun y => (avg_int hw hP u y).aestronglyMeasurable)
      (Eventually.of_forall fun y => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))
      (hw.norm.mul_const _) ?_
    exact ae_of_all _ fun z => ((u.continuous.comp (hQ z)).continuousAt.tendsto).const_mul _

private lemma avg_bound (hw : Integrable w) (hP : ∀ x, Continuous (P x))
    (hQ : ∀ z, Continuous (fun x => P x z)) (u : C(B,ℝ)) :
    ‖avg hw hP hQ u‖ ≤ (∫ z, ‖w z‖) * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hw.norm.mul_const _) (ae_of_all _ fun z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))

private def average (hw : Integrable w) (hP : ∀ x, Continuous (P x))
    (hQ : ∀ z, Continuous (fun x => P x z)) : C(B,ℝ) →L[ℝ] C(K,ℝ) := by
  let L : C(B,ℝ) →ₗ[ℝ] C(K,ℝ) :=
    { toFun := avg hw hP hQ
      map_add' := by
        intro u v
        ext x
        change (∫ z, w z * (u (P x z) + v (P x z))) = _
        simp_rw [mul_add]
        exact integral_add (avg_int hw hP u x) (avg_int hw hP v x)
      map_smul' := by
        intro c u
        ext x
        change (∫ z, w z * (c * u (P x z))) = c * ∫ z, w z * u (P x z)
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _) }
  exact L.mkContinuous _ (avg_bound hw hP hQ)

private def singular (l : ℝ) (φ : ContDiffBump (0 : X n)) (z : X n) :=
  φ z * ‖z‖ ^ (-l)

/-- Shrinking the cutoff makes the operator norm arbitrarily small. -/
private lemma small_kernel [NeZero n] {l ε : ℝ} (hl : l < n) (hε : 0 < ε) :
    ∃ φ : ContDiffBump (0 : X n), φ.rOut ≤ 1/4 ∧
      Integrable (singular l φ) ∧ (∫ z, ‖singular l φ z‖) < ε := by
  let g := fun z : X n => ‖z‖ ^ (-l)
  have hi : IntegrableOn g (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := l)
      (by simp [X,NeZero.one_le]) (by simpa [X] using hl) _
      (show Measurable g by unfold g; fun_prop).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
  let G := fun r : ℝ => (Metric.ball (0 : X n) r).indicator g
  have hint (r : ℝ) (hr : r ≤ 1) : Integrable (G r) :=
    (hi.mono_set (Metric.ball_subset_ball hr)).integrable_indicator measurableSet_ball
  have ht : Tendsto (fun r => ∫ z, ‖G r z‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun r => ∫ z, ‖G r z‖) (𝓝 (0 : ℝ)) (𝓝 (∫ _ : X n, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G 1 z‖) ?_ ?_
        (hint 1 le_rfl).norm ?_
      · filter_upwards [gt_mem_nhds zero_lt_one] with r hr
        exact (hint r hr.le).norm.aestronglyMeasurable
      · filter_upwards [gt_mem_nhds zero_lt_one] with r hr
        filter_upwards with z
        rw [norm_norm]
        by_cases hz : z ∈ Metric.ball (0:X n) r
        · rw [show G r z = g z from indicator_of_mem hz _,
            show G 1 z = g z from indicator_of_mem (Metric.ball_subset_ball hr.le hz) _]
        simp [G,hz]
      · filter_upwards [volume.ae_ne (0:X n)] with z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [gt_mem_nhds (norm_pos_iff.mpr hz)] with r hr
        simp [G,Metric.mem_ball,dist_zero_right,not_lt.mpr hr.le]
    simpa using hlim
  obtain ⟨r,hr,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/4)).and (ht.eventually (gt_mem_nhds hε)))) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0 ∧ r < 1/4 ∧ (∫ z, ‖G r z‖) < ε).exists
  have hp := mem_Ioi.mp hr
  let φ : ContDiffBump (0:X n) := ⟨r/2,r,half_pos hp,half_lt_self hp⟩
  have hb (z : X n) : ‖singular l φ z‖ ≤ ‖G r z‖ := by
    unfold singular G
    by_cases h : z ∈ Metric.ball (0:X n) r
    · rw [indicator_of_mem h,norm_mul,Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
    rw [φ.zero_of_le_dist (le_of_not_gt h),zero_mul,norm_zero]
    exact norm_nonneg _
  have hi' := hint r (by linarith)
  have hs : Integrable (singular l φ) := hi'.mono
    (φ.continuous.measurable.mul (show Measurable g by unfold g; fun_prop)).aestronglyMeasurable
    (ae_of_all _ hb)
  exact ⟨φ,h₁.le,hs,(integral_mono hs.norm hi'.norm hb).trans_lt h₂⟩

end Integration

section Disk
open Metric Real

private abbrev Disk (n : ℕ) := ↥(closedBall (0:X n) 1)
private abbrev Fields (n : ℕ) := C(Disk n,ℝ)

private def scale (y : X n) := max 1 ‖y‖

private lemma scale_pos (y : X n) : 0 < scale y :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma scale_cont : Continuous (scale (n := n)) := by unfold scale; fun_prop

private def project (y : X n) : Disk n :=
  ⟨(scale y)⁻¹ • y, by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos y)).le,
      inv_mul_le_iff₀ (scale_pos y),mul_one]
    exact le_max_right _ _⟩

private lemma project_cont : Continuous (project (n := n)) :=
  (Continuous.smul (scale_cont.inv₀ fun y => (scale_pos y).ne') continuous_id).subtype_mk _

private lemma project_eq {y : X n} (hy : ‖y‖ ≤ 1) : (project y : X n) = y := by
  simp [project,scale,max_eq_left hy]

/-- Clamp the evaluation point at radius one half, leaving the inner
ball unchanged. A further displacement of length one quarter is harmless. -/
private def center : C(Disk n,X n) :=
  ⟨fun x => (max 1 (2*‖(x:X n)‖))⁻¹ • (x:X n),by
    have h : Continuous (fun x : Disk n => max (1:ℝ) (2*‖(x:X n)‖)) := by fun_prop
    exact (h.inv₀ fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul
      continuous_subtype_val⟩

private lemma center_norm (x : Disk n) : ‖center x‖ ≤ 1/2 := by
  change ‖(max 1 (2*‖(x:X n)‖))⁻¹ • (x:X n)‖ ≤ 1/2
  have h : 0 < max 1 (2*‖(x:X n)‖) := zero_lt_one.trans_le (le_max_left _ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_le_iff₀ h]
  linarith [le_max_right (1:ℝ) (2*‖(x:X n)‖)]

private lemma center_cases (x : Disk n) :
    center x = (x:X n) ∨ (1/2 : ℝ) ≤ ‖(x:X n)‖ ∧ 1/2 ≤ ‖center x‖ := by
  rcases le_total (2*‖(x:X n)‖) 1 with h|h
  · left
    change (max 1 (2*‖(x:X n)‖))⁻¹ • (x:X n) = _
    rw [max_eq_left h,inv_one,one_smul]
  · right
    refine ⟨by linarith,?_⟩
    change 1/2 ≤ ‖(max 1 (2*‖(x:X n)‖))⁻¹ • (x:X n)‖
    have hp : 0 < 2*‖(x:X n)‖ := zero_lt_one.trans_le h
    rw [max_eq_right h,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,le_inv_mul_iff₀ hp]
    linarith

private def points : C(Disk n,X n) := ⟨Subtype.val,continuous_subtype_val⟩

private def shift (c : C(Disk n,X n)) (t : X n) : C(Disk n,X n) :=
  c + ContinuousMap.const _ t

private lemma shift_smooth (c : C(Disk n,X n)) : ContDiff ℝ ∞ (shift c) :=
  contDiff_const.add (ContinuousLinearMap.const ℝ (Disk n) (M := X n)).contDiff

private def translates (U : C(X n,ℝ)) (t : X n) : Fields n := U.comp (shift points t)

private lemma translates_cont (U : C(X n,ℝ)) : Continuous (translates U) :=
  (ContinuousMap.continuous_postcomp U).comp (shift_smooth points).continuous

private lemma outer_error (U : C(X n,ℝ)) (hU : ContDiffOn ℝ ∞ U {0}ᶜ) :
    ContDiffAt ℝ ∞ (fun t => translates U t - U.comp (shift center t)) 0 := by
  let φ : ContDiffBump (0 : X n) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hs := away U φ (fun x hx =>
    hU.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
  let g : C(X n,ℝ) := ⟨_,hs.continuous⟩
  have he (x t : X n) (hx : 1/2 ≤ ‖x‖) (ht : ‖t‖ < 1/4) : g (x+t) = U (x+t) := by
    have hh : φ (x+t) = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right]
      change 1/4 ≤ _
      linarith [norm_le_norm_sub_add x (x+t),show ‖x-(x+t)‖ = ‖t‖ by simp])
    change (1-φ (x+t)) * U (x+t) = _
    rw [hh,sub_zero,one_mul]
  have hg := smooth_comp (K := Disk n) g hs
  refine ((hg.comp (shift_smooth points)).sub (hg.comp (shift_smooth center))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0:X n) (by norm_num : (0:ℝ) < 1/4)] with t ht
  rw [mem_ball,dist_zero_right] at ht
  ext x
  change U ((x:X n)+t) - U (center x+t) = g ((x:X n)+t) - g (center x+t)
  rcases center_cases x with h|⟨a,b⟩
  · rw [h,sub_self,sub_self]
  rw [he _ t a ht,he _ t b ht]

private def nearOp {l : ℝ} {φ : ContDiffBump (0 : X n)}
    (hi : Integrable (singular l φ)) : Fields n →L[ℝ] Fields n :=
  average (P := fun x z => project (center x-z)) hi
    (fun _ => project_cont.comp (continuous_const.sub continuous_id))
    (fun _ => project_cont.comp (center.continuous.sub continuous_const))

private lemma near_bound {l : ℝ} {φ : ContDiffBump (0 : X n)}
    (hi : Integrable (singular l φ)) :
    ‖nearOp hi‖ ≤ ∫ z, ‖singular l φ z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) fun u =>
    avg_bound (P := fun x z => project (center x-z)) hi
      (fun _ => project_cont.comp (continuous_const.sub continuous_id))
      (fun _ => project_cont.comp (center.continuous.sub continuous_const)) u

/- Normalize the distant source point by max(1, |y|). If |y| > 1 and
|a| ≤ 3/4, both |a-y| and its normalized version lie outside the cutoff.
The remaining integral is a bounded linear map on a compact space. -/
private abbrev Params (n : ℕ) := Disk n × Icc (0:ℝ) 1 × Disk n

private def parameter (x : Disk n) (y : X n) : Params n :=
  (x,⟨(scale y)⁻¹,(inv_pos.mpr (scale_pos y)).le,
    inv_le_one_of_one_le₀ (le_max_left _ _)⟩,project y)

private lemma parameter_cont (x : Disk n) : Continuous (parameter x) :=
  continuous_const.prodMk (((scale_cont.inv₀ fun y => (scale_pos y).ne').subtype_mk _).prodMk
    project_cont)

private lemma parameter_cont' (y : X n) : Continuous (fun x => parameter x y) :=
  continuous_id.prodMk continuous_const

private def displacement : X n →L[ℝ] C(Params n,X n) := by
  let L : X n →ₗ[ℝ] C(Params n,X n) :=
    { toFun := fun t => ⟨fun z => (z.2.1:ℝ) • t,by fun_prop⟩
      map_add' := by intro t u; apply ContinuousMap.ext; intro z; exact smul_add _ _ _
      map_smul' := by intro c t; apply ContinuousMap.ext; intro z; exact smul_comm _ _ _ }
  exact L.mkContinuous 1 fun t => (ContinuousMap.norm_le _ (by positivity)).mpr fun z => by
    change ‖(z.2.1:ℝ) • t‖ ≤ 1 * ‖t‖
    rw [norm_smul,Real.norm_of_nonneg z.2.1.property.1]
    exact mul_le_mul_of_nonneg_right z.2.1.property.2 (norm_nonneg _)

private def argument (t : X n) : C(Params n,X n) :=
  ⟨fun z => (z.2.1:ℝ) • center z.1 - (z.2.2:X n),by fun_prop⟩ + displacement t

private lemma argument_smooth : ContDiff ℝ ∞ (argument (n := n)) :=
  contDiff_const.add displacement.contDiff

private lemma argument_eq (t : X n) (x : Disk n) (y : X n) :
    argument t (parameter x y) = (scale y)⁻¹ • (center x + t - y) := by
  change (scale y)⁻¹ • center x - (scale y)⁻¹ • y + (scale y)⁻¹ • t = _
  rw [smul_sub,smul_add]
  abel

private def weight (l : ℝ) (f : X n → ℝ) (y : X n) := scale y ^ (-l) * f y

private lemma weight_int [NeZero n] {l : ℝ} (hl : 0 < l) {f : X n → ℝ}
    (hf : Continuous f) (hi : Integrable (fun y => ‖(0:X n)-y‖ ^ (-l) * f y)) :
    Integrable (weight l f) := by
  refine hi.mono ((scale_cont.rpow_const (fun y => Or.inl (scale_pos y).ne')).mul hf).aestronglyMeasurable ?_
  filter_upwards [volume.ae_ne (0:X n)] with y hy
  unfold weight
  rw [zero_sub,norm_neg,norm_mul,norm_mul,Real.norm_of_nonneg (rpow_nonneg (scale_pos y).le _),
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy)
    (le_max_right _ _) (neg_nonpos.mpr hl.le)) (norm_nonneg _)

private def regularPart (l : ℝ) (φ : ContDiffBump (0:X n)) (z : X n) :=
  (1-φ z) * ‖z‖ ^ (-l)

private lemma normalized_cut {φ : ContDiffBump (0:X n)} (hr : φ.rOut ≤ 1/4)
    {a : X n} (ha : ‖a‖ ≤ 3/4) (y : X n) :
    φ ((scale y)⁻¹ • (a-y)) = φ (a-y) := by
  rcases le_total ‖y‖ 1 with h|h
  · simp [scale,max_eq_left h]
  have hp := zero_lt_one.trans_le h
  have ht : ‖y‖ ≤ ‖a‖ + ‖a-y‖ := by
    linarith [norm_le_norm_sub_add y a,norm_sub_rev y a]
  have h₁ : φ (a-y) = 0 := φ.zero_of_le_dist (by rw [dist_zero_right]; linarith)
  rw [h₁]
  apply φ.zero_of_le_dist
  rw [dist_zero_right,norm_smul,scale,max_eq_right h,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    le_inv_mul_iff₀ hp]
  nlinarith

private lemma normalized_row {φ : ContDiffBump (0:X n)} (hr : φ.rOut ≤ 1/4)
    (l : ℝ) (f : X n → ℝ) {t : X n} (ht : ‖t‖ < 1/4) (x : Disk n) (y : X n) :
    weight l f y * regularPart l φ (argument t (parameter x y)) =
      regularPart l φ (center x + t - y) * f y := by
  have ha : ‖center x + t‖ ≤ 3/4 := by linarith [norm_add_le (center x) t,center_norm x]
  have hp := scale_pos y
  unfold weight regularPart
  rw [argument_eq,normalized_cut hr ha,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    Real.mul_rpow (inv_pos.mpr hp).le (norm_nonneg _),Real.inv_rpow hp.le]
  have hn := (rpow_pos_of_pos hp (-l)).ne'
  field_simp

private lemma near_eq {l : ℝ} {φ : ContDiffBump (0 : X n)}
    (hi : Integrable (singular l φ)) (hr : φ.rOut ≤ 1/4)
    (f : X n → ℝ) (u : Fields n) (t : X n)
    (hu : ∀ y : Disk n, u y = f ((y:X n)+t)) (x : Disk n) :
    nearOp hi u x = ∫ y, singular l φ (center x+t-y) * f y := by
  rw [← integral_sub_left_eq_self (fun y => singular l φ (center x+t-y) * f y)
    volume (center x+t)]
  change (∫ z, singular l φ z * u (project (center x-z))) = _
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_sub_cancel]
  by_cases hz : ‖z‖ ≤ 1/4
  · have h : ‖center x-z‖ ≤ 1 := by linarith [norm_sub_le (center x) z,center_norm x]
    rw [hu,project_eq h,show center x-z+t = center x+t-z by abel]
  · have h := φ.zero_of_le_dist (x := z) (by
      rw [dist_zero_right]; exact hr.trans (le_of_not_ge hz))
    simp [singular,h]

private lemma split_row {l : ℝ} {φ : ContDiffBump (0:X n)} {f : X n → ℝ} {a : X n}
    (h : Integrable (fun y => ‖a-y‖ ^ (-l) * f y)) :
    (∫ y, ‖a-y‖ ^ (-l) * f y) - (∫ y, singular l φ (a-y) * f y) =
      ∫ y, regularPart l φ (a-y) * f y := by
  have hi : Integrable (fun y => singular l φ (a-y) * f y) := by
    have hm : AEStronglyMeasurable (fun y => φ (a-y)) volume := (φ.continuous.comp (continuous_const.sub continuous_id :
      Continuous (fun y : X n => a-y))).aestronglyMeasurable
    simp only [singular,mul_assoc]
    refine h.mono (hm.mul h.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul,Real.norm_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
  rw [← integral_sub h hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [singular,regularPart]
  ring

/-- Translation invariance moves the singular part entirely onto the
translated source. The other two terms are smooth in the translation. -/
private lemma remainder [NeZero n] {l : ℝ} (hl : 0 < l) {φ : ContDiffBump (0:X n)}
    (hi : Integrable (singular l φ)) (hr : φ.rOut ≤ 1/4)
    (U : C(X n,ℝ)) (hU : ContDiffOn ℝ ∞ U {0}ᶜ)
    {f : X n → ℝ} (hf : Continuous f)
    (hint : ∀ a, Integrable (fun y => ‖a-y‖ ^ (-l) * f y))
    (row : ∀ a, U a = ∫ y, ‖a-y‖ ^ (-l) * f y)
    (u : X n → Fields n)
    (hu : ∀ᶠ t in 𝓝 0, ∀ y : Disk n, u t y = f ((y:X n)+t)) :
    ContDiffAt ℝ ∞ (fun t => translates U t - nearOp hi (u t)) 0 := by
  have hw := weight_int hl hf (hint 0)
  let T := average hw parameter_cont parameter_cont'
  have hs : ContDiff ℝ ∞ (regularPart l φ) :=
    away _ φ (fun _ hx => Scout3.contDiffAt_norm_rpow_of_ne (-l) hx)
  let g : C(X n,ℝ) := ⟨regularPart l φ,hs.continuous⟩
  have hT : ContDiff ℝ ∞ (fun t => T (g.comp (argument t))) :=
    T.contDiff.comp ((smooth_comp g hs).comp argument_smooth)
  refine ((outer_error U hU).add hT.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hu,ball_mem_nhds (0:X n) (by norm_num : (0:ℝ) < 1/4)] with t ht ht'
  rw [mem_ball,dist_zero_right] at ht'
  have eq (x : Disk n) : T (g.comp (argument t)) x =
      ∫ y, regularPart l φ (center x+t-y) * f y :=
    integral_congr_ae (ae_of_all _ (normalized_row hr l f ht' x))
  ext x
  change U ((x:X n)+t) - nearOp hi (u t) x =
    U ((x:X n)+t) - U (center x+t) + T (g.comp (argument t)) x
  rw [near_eq hi hr f _ t ht,eq,← split_row (hint _),row (center x+t)]
  ring

private lemma pow_map (V : C(X n,ℝ)) (hp : ∀ x, 0 < V x) (q : ℝ) :
    ∃ N : Fields n → Fields n, ContDiff ℝ ∞ N ∧
      ∀ᶠ t in 𝓝 (0:X n), ∀ x : Disk n, N (translates V t) x = V ((x:X n)+t) ^ q := by
  obtain ⟨r,hr,h⟩ := (isCompact_closedBall (0:X n) 2).exists_forall_le'
    V.continuous.continuousOn (fun x _ => hp x)
  obtain ⟨g,hg,he⟩ := clippedPower q r hr
  refine ⟨_,smooth_comp (K := Disk n) g hg,?_⟩
  filter_upwards [ball_mem_nhds (0:X n) zero_lt_one] with t ht x
  apply he
  apply h
  have hx := x.property
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  rw [mem_ball,dist_zero_right] at ht
  change ‖(x:X n)+t‖ ≤ 2
  linarith [norm_add_le (x:X n) t]

private lemma read_origin (U : C(X n,ℝ)) (hu : ContDiffOn ℝ ∞ U {0}ᶜ)
    (ht : ContDiffAt ℝ ∞ (translates U) 0) : ContDiff ℝ ∞ U := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    let z : Disk n := ⟨0,mem_closedBall_self zero_le_one⟩
    have he : ContDiffAt ℝ ∞ (fun t => translates U t z) 0 :=
      (ContinuousMap.evalCLM ℝ z (M := ℝ)).contDiff.contDiffAt.comp 0 ht
    change ContDiffAt ℝ ∞ (fun t => U (0+t)) 0 at he
    simpa using he
  exact hu.contDiffAt (isOpen_compl_singleton.mem_nhds hx)

private theorem smooth_system [NeZero n] {l : ℝ} (hl : 0 < l) (hn : l < n)
    (U V : C(X n,ℝ)) (p q : ℝ)
    (a : ∀ x, 0 < U x) (b : ∀ x, 0 < V x)
    (hu : ContDiffOn ℝ ∞ U {0}ᶜ) (hv : ContDiffOn ℝ ∞ V {0}ᶜ)
    (iu : ∀ x, Integrable (fun y => ‖x-y‖ ^ (-l) * V y ^ q))
    (iv : ∀ x, Integrable (fun y => ‖x-y‖ ^ (-l) * U y ^ p))
    (ru : ∀ x, U x = ∫ y, ‖x-y‖ ^ (-l) * V y ^ q)
    (rv : ∀ x, V x = ∫ y, ‖x-y‖ ^ (-l) * U y ^ p) :
    ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V := by
  obtain ⟨P,hP,eP⟩ := pow_map U a p
  obtain ⟨Q,hQ,eQ⟩ := pow_map V b q
  let W := fun t => (translates U t,translates V t)
  let N := fun w : Fields n × Fields n => (Q w.2,P w.1)
  have hW : Continuous W := (translates_cont U).prodMk (translates_cont V)
  have hN : ContDiff ℝ ∞ N := (hQ.comp contDiff_snd).prodMk (hP.comp contDiff_fst)
  let M := ‖fderiv ℝ N (W 0)‖
  have hM : 0 ≤ M := norm_nonneg (fderiv ℝ N (W 0))
  obtain ⟨φ,hr,hi,hb⟩ := small_kernel (n := n) hn
    (show 0 < 1 / (M+1) by positivity)
  let A := nearOp hi
  let T := A.prodMap A
  have hT : ‖T‖ ≤ ‖A‖ := by
    refine T.opNorm_le_bound (norm_nonneg A) ?_
    intro w
    exact max_le (A.le_of_opNorm_le_of_le le_rfl (norm_fst_le w))
      (A.le_of_opNorm_le_of_le le_rfl (norm_snd_le w))
  have ht : ‖T‖ * M < 1 := by
    have HH := (lt_div_iff₀ (by positivity : 0 < M+1)).mp
      (hT.trans_lt ((near_bound hi).trans_lt hb))
    linarith [norm_nonneg T]
  have hu' := remainder hl hi hr U hu
    (V.continuous.rpow_const fun x => Or.inl (b x).ne') iu ru
    (fun t => Q (translates V t)) eQ
  have hv' := remainder hl hi hr V hv
    (U.continuous.rpow_const fun x => Or.inl (a x).ne') iv rv
    (fun t => P (translates U t)) eP
  have H := inverse_step N hN W hW.continuousAt T ht (hu'.prodMk hv')
  exact ⟨read_origin U hu H.fst,read_origin V hv H.snd⟩

end Disk

open private centered_smooth from HlsLean.Foundations.ParityStrengthenings

private lemma row_eq {α p : ℝ} {f g : RF n} {c : X n}
    (h : (fun y => f (y+c)) =ᵐ[volume] g) (x : X n) :
    (∫ y, swKernel n α 0 0 x y * f y ^ p) =
    ∫ y, ‖x-c-y‖ ^ (-((n:ℝ)-α)) * g y ^ p := by
  rw [← integral_add_right_eq_self (fun y => swKernel n α 0 0 x y * f y ^ p) c]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  change f (y+c) = g y at hy
  simp only [swKernel,neg_zero,Real.rpow_zero,one_mul,mul_one,hy,
    show -((n:ℝ)-α) = -(n:ℝ)+α by ring,show x-(y+c) = x-c-y by abel]

/-- In the unweighted case the two integral representatives are everywhere
positive and smooth, including the common center. For pointwise solutions
this gives smoothness of the original functions themselves. -/
theorem pure_prop_1_unweighted_smooth_at_zero (e : BareExponents n) (U V : RF n)
    (hβ : e.β = 0) (hγ : e.γ = 0) (h : IsBarePotentialSystem e U V) :
    let A : RF n := fun x => ∫ y, swKernel n e.α e.β e.γ x y * V y ^ e.Q
    let B : RF n := fun x => ∫ y, swKernel n e.α e.γ e.β x y * U y ^ e.P
    U =ᵐ[volume] A ∧ V =ᵐ[volume] B ∧
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ (∀ x, 0 < A x ∧ 0 < B x) ∧
    ((∀ x, U x = A x ∧ V x = B x) → ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V) := by
  intro A B
  have : NeZero n := ⟨Nat.ne_of_gt e.hn⟩
  have hz := (Bare.isBarePotentialSystem_iff_global_solves (toBare e) U V).mp h
  let E := (toBare e).toGlobal
  have eb : E.β = 0 := hβ
  have eg : E.γ = 0 := hγ
  obtain ⟨c,u,v,he,hf,cu,cv,a,b,_,_,iu,iv,ru,rv,r₁,r₂,p₁,p₂⟩ :=
    UnweightedCentering.unweighted_solutions E eb eg hz
  have mu : MemLp u (ENNReal.ofReal (E.P + 1)) volume :=
    (hz.2.1.comp_measurePreserving (measurePreserving_add_right volume c)).ae_eq he
  have mv : MemLp v (ENNReal.ofReal (E.Q + 1)) volume :=
    (hz.2.2.1.comp_measurePreserving (measurePreserving_add_right volume c)).ae_eq hf
  let S : UnweightedCentering.CenteredSolution E :=
    ⟨u,v,p₁.1,p₂.1,mu,mv,eb ▸ eg ▸ r₁,eb ▸ eg ▸ r₂,eb ▸ eg ▸ p₁,eb ▸ eg ▸ p₂⟩
  obtain ⟨s₁,s₂⟩ := centered_smooth E S
  obtain ⟨su,sv⟩ := smooth_system (sub_pos.mpr e.hα_lt) (sub_lt_self (n:ℝ) e.hα_pos)
    ⟨u,cu⟩ ⟨v,cv⟩ e.P e.Q a b s₁ s₂ iu iv ru rv
  have hu : A = fun x => u (x-c) := by
    funext x
    unfold A
    rw [hβ,hγ,row_eq (f := V) (g := v) (c := c) hf]
    exact (ru (x-c)).symm
  have hv : B = fun x => v (x-c) := by
    funext x
    unfold B
    rw [hγ,hβ,row_eq (f := U) (g := u) (c := c) he]
    exact (rv (x-c)).symm
  have da : ContDiff ℝ ∞ A := by
    rw [hu]
    exact su.comp (contDiff_id.sub contDiff_const)
  have db : ContDiff ℝ ∞ B := by
    rw [hv]
    exact sv.comp (contDiff_id.sub contDiff_const)
  refine ⟨h.2.2.2.1,h.2.2.2.2,da,db,fun x => ?_,fun hp => ?_⟩
  · rw [hu,hv]
    exact ⟨a _,b _⟩
  · rw [show U = A from funext fun x => (hp x).1,show V = B from funext fun x => (hp x).2]
    exact ⟨da,db⟩

end HlsLean.FinalPolishA
end

/-! ## Check the axiom dependencies of all local declarations and recursively
inspect public types, including the definitions and fields in the dictionary. -/

open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `HlsLean.FinalPolishA
  let dictionary := `HlsLean.PureBareDefinitions
  let expected : Array Name := #[
    `HlsLean.FinalPolishA.pure_prop_1_unweighted_smooth_at_zero,
    `HlsLean.FinalPolishA.pure_prop_16_chord_variance_eq_trigamma,
    `HlsLean.FinalPolishA.pure_section6_fixed_sign_product
  ]
  let mut localCount : Nat := 0
  let mut roots : Array Name := #[]
  let mut publicCount : Nat := 0
  for (name, ci) in env.constants.map₂ do
    localCount := localCount + 1
    if let .axiomInfo _ := ci then throwError "Local postulate {name}"
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    if ns.isPrefixOf name && !name.isInternal then
      unless expected.contains name do throwError "Unexpected export {name}"
      let .thmInfo thm := ci | throwError "Non-theorem export {name}"
      roots := roots ++ thm.type.getUsedConstants
      publicCount := publicCount + 1
      logInfo m!"{name}    Lean.collectAxioms = {deps}"
  unless publicCount == expected.size do throwError "Missing public theorems"
  let mut seen : Std.HashSet Name := {}
  let mut pureCount : Nat := 0
  let mut pending := roots
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | throwError "Local reference {name}"
    let m := env.header.moduleNames[i.toNat]!
    let some ci := env.find? name | throwError "Unknown constant {name}"
    pending := pending ++ ci.type.getUsedConstants
    if m == dictionary then
      pureCount := pureCount + 1
      if let some v := ci.value? (allowOpaque := true) then
        pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo ind =>
        pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
        if isStructure env ind.name then
          for field in getStructureFields env ind.name do
            let some proj := getProjFnForField? env ind.name field
              | throwError "Missing projection {ind.name}.{field}"
            pending := pending.push proj
      | .ctorInfo c => pending := pending.push c.induct
      | .recInfo r =>
        pending := pending ++ r.all.toArray
        for rule in r.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
    else
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m do
        throwError "Unexpected statement origin {m} / {name}"
  logInfo m!"FinalPolishA checked {publicCount} public results and {localCount} local declarations. Recursive type closure {seen.size} constants, including {pureCount} pure symbols. No local postulates or foreign references."
