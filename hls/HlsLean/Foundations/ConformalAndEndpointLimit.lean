import Batteries.Tactic.OpenPrivate
import HlsLean.Foundations.SmallWeightAndStrip
import HlsLean.Foundations.SmoothAnalyticHessian
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
import Lean.Util.CollectAxioms

/-!
# Physical conformal reduction, diagonal curvature and endpoint limits

We use length for the dilation in the paper. In the reciprocal convention
the optimum is the inverse length. Singular values are indexed from zero.

At the endpoint the physical equation forces unit mass. A secant
identity and a rank-one approximation isolate each normalized stable
solution in the uniform distance between logarithms. Compactifying the
logarithmic radius proves countability. The continuous interior branch
and joint compactness then force the same profile along both edges.
The limiting free energy has a strict local maximum on a section
transverse to translations at every stable profile. At positive tilt
the constrained maximum is attained. Its optimizers converge in the
weighted quadratic norm and in L¹ to the profile defining the section.
A normalized Euler update returns to the section by a translation.
Equality in the supporting line estimate forces the finite equation.
After projection, norm convergence implies the finite Morse bound.
Uniqueness of the finite Morse orbit then proves uniqueness in the
entire stable class, including profiles initially given only by the
subtracted equation and the norm bound.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ZeroAtInfty RealInnerProductSpace InnerProduct NNReal

namespace HlsLean.ConformalEndpoint

open Bare
variable {n : ℕ}

/-! ## The physical quotient with a frequency parameter -/

open Real SmallWeightAndStrip Foundations.StabilityFull

private theorem root_scale {r : ℝ} (pr : 0 < r) (x : Space n) :
    r ^ ((n:ℝ)/2) * √(conformal (r • x)) = √(dilation conformal r⁻¹ x) := by
  rw [dilation,inv_inv,inv_pow,inv_inv,Real.sqrt_mul (pow_nonneg pr.le n),
    Real.sqrt_eq_rpow (r^n),← Real.rpow_natCast_mul pr.le]
  ring_nf

private theorem inverse_cost (hn : 1 ≤ n) {v : Space n} (hv : ‖v‖ = 1)
    {h : ℝ} (ph : 0 < h) :
    let I := fun r : ℝ => ∫ x, (√(conformal (x + h • v)) -
      r ^ ((n:ℝ)/2) * √(conformal (r • x))) ^ 2
    let R := √(1+h^2)
    I R⁻¹ = 2*(1-overlapH n (arsinh h)) ∧
      (∀ r > 0, r ≠ R⁻¹ → I R⁻¹ < I r) ∧
      sInf (I '' Ioi 0) = I R⁻¹ := by
  intro I R
  have pr : 0 < R := by unfold R; positivity
  have eq (r : ℝ) (p : 0 < r) : I r = transAt conformal (-v) h r⁻¹ := by
    simp only [I,root_scale p,transAt,smul_neg,sub_neg_eq_add]
  obtain ⟨a,b⟩ := conformal_optimal_length hn ph (v := -v) (by rwa [norm_neg])
  have u : I R⁻¹ = transAt conformal (-v) h R := by rw [eq _ (inv_pos.mpr pr),inv_inv]
  have s (r : ℝ) (p : 0 < r) (ne : r ≠ R⁻¹) : I R⁻¹ < I r := by
    rw [u,eq r p]
    exact b r⁻¹ (inv_pos.mpr p) (fun e => ne (by rw [← show r⁻¹ = R from e,inv_inv]))
  refine ⟨u.trans a,s,IsLeast.csInf_eq ⟨⟨R⁻¹,inv_pos.mpr pr,rfl⟩,?_⟩⟩
  rintro _ ⟨r,p,rfl⟩
  exact (eq_or_ne r R⁻¹).elim (fun e => e ▸ le_rfl) (fun ne => (s r p ne).le)

/-- For any unit translation axis, the common optimal length is
`√(1+h²)`. In the convention `r^(n/2) √m(r x)`, the parameter is its reciprocal.
Both infima, the normalized latitude integral and the dimensional transition
are evaluated on the original Euclidean functions. -/
theorem bare_conformal_reduction_exact (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    let b := fun x : EuclideanSpace ℝ (Fin n) => ((1+‖x‖^2)^n)⁻¹
    let Z := ∫ x, b x
    let m := fun x => Z⁻¹ * b x
    let L := fun h : ℝ => ∫ x, m x * log (‖x + h • v‖ / ‖x‖)
    let I := fun h r : ℝ => ∫ x, (√(m (x + h • v)) -
      r ^ ((n:ℝ)/2) * √(m (r • x))) ^ 2
    let D₂ := fun h => 2 * sInf (I h '' Ioi 0)
    let Q := fun h => L h / D₂ h
    let H := fun u => (∫ t in (0:ℝ)..π, sin t ^ (n-1))⁻¹ *
      ∫ t in (0:ℝ)..π, sin t ^ (n-1) * (cosh u + sinh u * cos t) ^ (-(n:ℝ)/2)
    let a := ((n:ℝ)+1)/(n:ℝ)^2
    0 < Z ∧ Integrable m ∧ (∫ x, m x) = 1 ∧ (∀ x, 0 < m x) ∧
    (∀ h > 0, L h = log (1+h^2)/2 ∧
      let R := √(1+h^2)
      (∀ r > 0, r ≠ R⁻¹ → I h R⁻¹ < I h r) ∧
      (∀ ρ > 0, ρ ≠ R → I h R⁻¹ < I h ρ⁻¹) ∧
      D₂ h = 2 * I h R⁻¹) ∧
    (∀ u > 0, L (sinh u) = log (cosh u) ∧ D₂ (sinh u) = 4*(1-H u) ∧
      Q (sinh u) = log (cosh u) / (4*(1-H u))) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 a) ∧ 0 < sInf (Q '' Ioi 0) ∧
      ((3 ≤ n ∧ sInf (Q '' Ioi 0) = a ∧ ∀ h > 0, a < Q h) ∨
       ((n = 1 ∨ n = 2) ∧ sInf (Q '' Ioi 0) < a ∧
         ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t)) := by
  intro b Z m L I D₂ Q H a
  have l (h : ℝ) (ph : 0 < h) : L h = log (1+h^2)/2 := pin_conformal hn hv ph
  have d (h : ℝ) (ph : 0 < h) : D₂ h = 4*(1-H (arsinh h)) := by
    obtain ⟨i,_,j⟩ := inverse_cost hn hv ph
    change 2 * sInf (I h '' Ioi 0) = 4*(1-overlapH n (arsinh h))
    rw [show sInf (I h '' Ioi 0) = I h (√(1+h^2))⁻¹ from j,
      show I h (√(1+h^2))⁻¹ = _ from i]
    ring
  refine ⟨bubbleMass_pos hn,conformal_integrable hn,conformal_integral hn,
    conformal_pos hn,?_,?_,?_⟩
  · intro h ph
    obtain ⟨_,s,j⟩ := inverse_cost hn hv ph
    exact ⟨l h ph,s,fun ρ p ne => s ρ⁻¹ (inv_pos.mpr p) (mt inv_inj.mp ne),
      congrArg (2 * ·) j⟩
  · intro u pu
    have p := sinh_pos_iff.mpr pu
    have w := d _ p
    rw [arsinh_sinh] at w
    have y : L (sinh u) = log (cosh u) := by
      rw [l _ p,← arsinh_sinh u] -- use the inverse hyperbolic coordinate
      simp only [sinh_arsinh,cosh_arsinh,log_sqrt (by positivity : 0 ≤ 1 + sinh u ^ 2)]
    exact ⟨y,w,by rw [show Q (sinh u) = L (sinh u) / D₂ (sinh u) from rfl,y,w]⟩
  · let J := q_w (conformal (n := n)) conformal v 1
    have eq (h : ℝ) (p : 0 < h) : Q h = J h := by
      change L h / D₂ h = q_w conformal conformal v 1 h
      rw [d h p,q_w,transCost_conformal hn p hv,one_mul,sub_self,zero_mul,add_zero]
      rfl
    have im : Q '' Ioi 0 = J '' Ioi 0 := Set.EqOn.image_eq (fun h p => eq h p)
    obtain ⟨t,p,c⟩ := conformal_dichotomy hn hv 1
    rw [im]
    refine ⟨t.congr' (by filter_upwards [self_mem_nhdsWithin] with h ph; exact (eq h ph).symm),p,?_⟩
    rcases c with ⟨k,e,g⟩ | ⟨k,e,r,⟨pr,g⟩,_⟩
    · exact Or.inl ⟨k,e,fun h ph => (g h ph).trans_eq (eq h ph).symm⟩
    · have w (t : ℝ) (pt : 0 < t) (ne : t ≠ r) : Q r < Q t := by
        rw [eq r pr,eq t pt]
        exact g t pt ne
      refine Or.inr ⟨by omega,e,r,⟨pr,w⟩,?_⟩
      rintro t ⟨pt,ht⟩
      exact by_contra fun ne => (w t pt ne).asymm (ht r pr (Ne.symm ne))

/-! ## Normalization by Gaussian integration -/

/-- The Mellin integral of the Gaussian gives both masses needed in the
diagonal case. Positivity of the computed integrals also certifies that
the sections in Fubini's theorem are integrable. -/
private theorem mass_eval {s : ℝ} (hs : (n:ℝ)/2 < s) :
    (∫ x : Space n, (1+‖x‖^2) ^ (-s)) = π ^ ((n:ℝ)/2) * Gamma (s-n/2) / Gamma s := by
  have ps : 0 < s := lt_of_le_of_lt (by positivity) hs
  have pg := Gamma_pos_of_pos ps
  let F := fun (x : Space n) (t : ℝ) => t^(s-1) * exp (-((1+‖x‖^2)*t))
  have row (x : Space n) :
      (∫ t in Ioi (0:ℝ), F x t) = (1+‖x‖^2)^(-s) * Gamma s := by
    unfold F
    rw [integral_rpow_mul_exp_neg_mul_Ioi ps (by positivity),
      one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  have i : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff (by unfold Function.uncurry F; fun_prop)).2
    constructor
    · refine ae_of_all _ fun x => ?_
      by_contra h
      exact (mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1+‖x‖^2) (-s)) pg).ne'
        ((row x).symm.trans (integral_undef h))
    · have j : Integrable (fun x : Space n => (1+‖x‖^2) ^ (-s)) := by
        simpa only [show -(2*s)/2 = -s by ring] using
          (integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume) (r := 2*s)
            (by rw [finrank_euclideanSpace_fin]; linarith))
      refine (j.mul_const (Gamma s)).congr (ae_of_all _ fun x => ?_)
      dsimp only [Function.uncurry]
      rw [← row]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      have pt : 0 < t := ht
      exact (Real.norm_of_nonneg (show 0 ≤ F x t by unfold F; positivity)).symm
  have col (t : ℝ) (p : 0 < t) :
      (∫ x, F x t) = π ^ ((n:ℝ)/2) * (exp (-t) * t ^ (s-n/2-1)) := by
    have e (x : Space n) : F x t = (t^(s-1) * exp (-t)) * exp (-t * ‖x‖^2) := by
      unfold F
      rw [mul_assoc,← Real.exp_add,show -( (1+‖x‖^2)*t) = -t + -t*‖x‖^2 by ring]
    simp_rw [e]
    rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm p,
      finrank_euclideanSpace_fin,Real.div_rpow pi_pos.le p.le,
      show s-(n:ℝ)/2-1 = (s-1)-(n:ℝ)/2 by ring,Real.rpow_sub p (s-1) ((n:ℝ)/2)]
    ring
  have h := integral_integral_swap i
  simp only [row,integral_mul_const] at h
  rw [eq_div_iff pg.ne',h,Real.Gamma_eq_integral (sub_pos.mpr hs),← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi col

/-! ## The difference of two trigamma values

Subtract the two Euler approximants before differentiating. Their
logarithmically divergent linear terms then have zero derivative in x.
Both derivative series have summable majorants on x > c > 0.
-/

private def logRatio (b x : ℝ) := log (Gamma x) - log (Gamma (x+b))
private def psiTerm (b : ℝ) (k : ℕ) (x : ℝ) :=
  1 / (x+b+k) - 1 / (x+k)
private def triTerm (b : ℝ) (k : ℕ) (x : ℝ) :=
  1 / (x+k)^2 - 1 / (x+b+k)^2
private def psiDiff (b x : ℝ) := ∑' k : ℕ, psiTerm b k x

private theorem sum_bound (c : ℝ) : Summable (fun k : ℕ => 1 / ((k:ℝ)+c)^2) := by
  simpa only [Real.rpow_two,sq_abs] using
    (Real.summable_one_div_nat_add_rpow c 2).mpr (by norm_num)

private theorem diff_estimates {b c x : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hx : c < x) (k : ℕ) :
    ‖psiTerm b k x‖ ≤ b * (1 / ((k:ℝ)+c)^2) ∧
    ‖triTerm b k x‖ ≤ 1 / ((k:ℝ)+c)^2 ∧ 0 < triTerm b k x := by
  have p : 0 < x := hc.trans hx
  have a : 0 < (k:ℝ)+c := by positivity
  have d : (k:ℝ)+c < x+k := by linarith
  have e : x+k < x+b+k := by linarith
  have j : 0 < triTerm b k x :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
      (sq_lt_sq' (by linarith) e))
  refine ⟨?_,?_,j⟩
  · have w : psiTerm b k x = -(b / ((x+b+k)*(x+k))) := by
      unfold psiTerm
      field_simp
      ring
    rw [w,norm_neg,Real.norm_of_nonneg (by positivity),mul_one_div]
    exact div_le_div_of_nonneg_left hb.le (by positivity)
      (by rw [sq]; exact mul_le_mul (d.trans e).le d.le a.le (by positivity))
  · rw [Real.norm_of_nonneg j.le]
    exact (sub_le_self _ (by positivity : 0 ≤ 1/(x+b+k)^2)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ a.le d.le 2))

private theorem ratio_first {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (logRatio b) (psiDiff b x) x := by
  let c := x/2
  have hc : 0 < c := half_pos hx
  let F (N : ℕ) (y : ℝ) := -b * log N +
    ∑ k ∈ Finset.range (N+1), (log (y+b+k) - log (y+k))
  have u := tendstoUniformlyOn_tsum_nat (f := psiTerm b) (s := Ioi c)
    ((sum_bound c).mul_left b) (fun k y h => (diff_estimates hb hc h k).1)
  have v : TendstoUniformlyOn (fun N y => ∑ k ∈ Finset.range (N+1), psiTerm b k y)
      (psiDiff b) atTop (Ioi c) := fun s hs => (tendsto_add_atTop_nat 1).eventually (u s hs)
  refine hasDerivAt_of_tendstoUniformlyOn (f := F) isOpen_Ioi v
    (Eventually.of_forall fun N y hy => ?_) (fun y hy => ?_) (half_lt_self hx)
  · have py := hc.trans (show c < y from hy)
    refine HasDerivAt.const_add _ (HasDerivAt.fun_sum (A' := fun k : ℕ => psiTerm b k y)
      (A := fun (k : ℕ) (t : ℝ) => log (t+b+k) - log (t+k)) ?_)
    intro k _
    exact ((((hasDerivAt_id' y).add_const b).add_const (k:ℝ)).log (by positivity)).sub
      (((hasDerivAt_id' y).add_const (k:ℝ)).log (by positivity))
  · have py := hc.trans (show c < y from hy)
    refine ((BohrMollerup.tendsto_log_gamma py).sub
      (BohrMollerup.tendsto_log_gamma (add_pos py hb))).congr fun N => ?_
    unfold F BohrMollerup.logGammaSeq
    rw [Finset.sum_sub_distrib]
    ring

private theorem ratio_second {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (psiDiff b) (∑' k : ℕ, triTerm b k x) x ∧
    Summable (fun k => triTerm b k x) ∧ 0 < ∑' k : ℕ, triTerm b k x := by
  let c := x/2
  have hc : 0 < c := half_pos hx
  have h : x ∈ Ioi c := half_lt_self hx
  have i : Summable (fun k => psiTerm b k x) :=
    .of_norm_bounded ((sum_bound c).mul_left b) (fun k => (diff_estimates hb hc h k).1)
  have j : Summable (fun k => triTerm b k x) :=
    .of_norm_bounded (sum_bound c) (fun k => (diff_estimates hb hc h k).2.1)
  refine ⟨hasDerivAt_tsum_of_isPreconnected (g := psiTerm b) (g' := triTerm b)
    (sum_bound c) isOpen_Ioi isPreconnected_Ioi ?_
    (fun k y hy => (diff_estimates hb hc hy k).2.1) h i h,j,
    j.tsum_pos (fun k => (diff_estimates hb hc h k).2.2.le) 0 (diff_estimates hb hc h 0).2.2⟩
  intro k y hy
  have py := hc.trans (show c < y from hy)
  have a := (((hasDerivAt_id' y).add_const b).add_const (k:ℝ)).inv (by positivity)
  have d := ((hasDerivAt_id' y).add_const (k:ℝ)).inv (by positivity)
  have eq : triTerm b k y = -1 / (y+b+k)^2 - -1 / (y+k)^2 := by unfold triTerm; ring
  rw [eq]
  unfold psiTerm
  exact (show (fun t => 1 / (t+b+k) - 1 / (t+k)) =
    (fun t : ℝ => t+b+k)⁻¹ - (fun t : ℝ => t+k)⁻¹ by funext t; simp [one_div]).symm ▸ a.sub d

/-! ## Identification of the variance term in the four squares -/

open ProbabilityTheory

private def betaMass (a b : ℝ) := Gamma a * Gamma b / Gamma (a+b)

private theorem beta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < betaMass a b :=
  div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
    (Gamma_pos_of_pos (add_pos ha hb))

private theorem beta_mgf {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) :
    mgf log (betaProbMeasure a b) t = (betaMass a b)⁻¹ * betaMass (a+t) b := by
  let w (s x : ℝ) := (Ioo (0:ℝ) 1).indicator (fun y => y ^ (s-1) * (1-y) ^ (b-1)) x
  let d (x : ℝ) := ENNReal.ofReal ((betaMass a b)⁻¹ * w a x)
  have m : Measurable d :=
    (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).indicator
      measurableSet_Ioo |>.const_mul _ |>.ennreal_ofReal)
  have e (x : ℝ) : (d x).toReal • exp (t * log x) = (betaMass a b)⁻¹ * w (a+t) x := by
    by_cases p : x ∈ Ioo (0:ℝ) 1
    · have px := p.1
      have q := sub_pos.mpr p.2
      have j := beta_pos ha hb
      simp only [d,w,indicator_of_mem p,ENNReal.toReal_ofReal (by positivity :
        0 ≤ (betaMass a b)⁻¹ * (x ^ (a-1) * (1-x) ^ (b-1))),smul_eq_mul]
      rw [show a+t-1 = a-1+t by ring,Real.rpow_add px,Real.rpow_def_of_pos px t,mul_comm t]
      ring
    · simp [d,w,indicator_of_notMem p]
  change (∫ x, exp (t * log x) ∂volume.withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [e]
  rw [integral_const_mul]
  unfold w
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,Scout4.Beta.integral_rpow_mul_one_sub_rpow ht hb]
  rfl

private theorem beta_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Stability.variance (betaProbMeasure a b) log = ∑' k : ℕ, triTerm b k a := by
  let μ := betaProbMeasure a b
  let : IsProbabilityMeasure μ := isProbabilityMeasure_betaProbMeasure ha hb
  have near : ∀ᶠ t in 𝓝 (0:ℝ), 0 < a+t :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using ha)
  have hi : 0 ∈ interior (integrableExpSet log μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near] with t ht
    change Integrable (fun x => exp (t*log x)) μ
    by_contra bad
    have p : 0 < mgf log μ t := (beta_mgf ha hb ht).symm ▸
      mul_pos (inv_pos.mpr (beta_pos ha hb)) (beta_pos ht hb)
    exact p.ne' (integral_undef bad)
  have v : deriv (deriv (cgf log μ)) 0 = Stability.variance μ log := by
    have j := iteratedDeriv_two_cgf_eq_integral hi
    rw [iteratedDeriv_succ, iteratedDeriv_one, mgf_zero, div_one, deriv_cgf_zero hi,
      probReal_univ, div_one] at j
    simpa only [zero_mul,Real.exp_zero,mul_one,Stability.variance,Stability.centered] using j
  have l : cgf log μ =ᶠ[𝓝 (0:ℝ)] fun t =>
      logRatio b (a+t) + (log (Gamma b) - log (betaMass a b)) := by
    filter_upwards [near] with t ht
    change log (mgf log (betaProbMeasure a b) t) = _
    rw [beta_mgf ha hb ht,log_mul (inv_pos.mpr (beta_pos ha hb)).ne' (beta_pos ht hb).ne',
      log_inv]
    unfold logRatio betaMass
    rw [log_div (mul_pos (Gamma_pos_of_pos ht) (Gamma_pos_of_pos hb)).ne'
        (Gamma_pos_of_pos (add_pos ht hb)).ne',
      log_mul (Gamma_pos_of_pos ht).ne' (Gamma_pos_of_pos hb).ne']
    ring
  have j : deriv (cgf log μ) =ᶠ[𝓝 (0:ℝ)] fun t => psiDiff b (a+t) := by
    filter_upwards [near,l.eventuallyEq_nhds] with t ht he
    have d := ((ratio_first hb ht).comp t ((hasDerivAt_id' t).const_add a)).add_const
      (log (Gamma b) - log (betaMass a b))
    rw [mul_one] at d
    exact (d.congr_of_eventuallyEq he).deriv
  rw [← v,j.deriv_eq]
  have f : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id' _).const_add a
  have d := (ratio_second hb (show 0 < a+0 by simpa using ha)).1.comp 0 f
  simpa only [Function.comp_def,add_zero,mul_one] using d.deriv

/-! ## Diagonal sharp constant -/

private def explicitValue (n : ℕ) (a : ℝ) :=
  π ^ (((n:ℝ)-a)/2) * Gamma (a/2) / Gamma (((n:ℝ)+a)/2) *
    (Gamma n / Gamma ((n:ℝ)/2)) ^ (a/n)

private theorem gamma_product {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (n:ℝ)) :
    π ^ ((n:ℝ)/2) * Gamma (a/2) / Gamma (((n:ℝ)+a)/2) *
      (π ^ ((n:ℝ)/2) * Gamma ((n:ℝ)/2) / Gamma n) ^ (-a/(n:ℝ)) =
      explicitValue n a := by
  have pn := ha.1.trans ha.2
  have p := Gamma_pos_of_pos pn
  have q := Gamma_pos_of_pos (half_pos pn)
  have w : ((n:ℝ)/2)*(-a/(n:ℝ)) = -a/2 := by field_simp
  unfold explicitValue
  rw [mul_div_assoc (π ^ ((n:ℝ)/2)) (Gamma ((n:ℝ)/2)),Real.mul_rpow (by positivity)
    (div_pos q p).le,← Real.rpow_mul pi_pos.le,w,
    show -a / (n:ℝ) = -(a/n) by ring,Real.rpow_neg (div_pos q p).le,← Real.inv_rpow (div_pos q p).le,
    inv_div,show ((n:ℝ)-a)/2 = n/2 + -a/2 by ring,Real.rpow_add pi_pos]
  ring

private def affineSlope (n : ℕ) :=
  log (Gamma n / Gamma ((n:ℝ)/2)) / n - log π / 2

private theorem log_value {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (n:ℝ)) :
    log (explicitValue n a) =
      logRatio (n/2) (a/2) + (n/2 * log π + a * affineSlope n) := by
  have pn := ha.1.trans ha.2
  have pa := ha.1
  have p := Gamma_pos_of_pos pn
  have q := Gamma_pos_of_pos (half_pos pn)
  have x := Gamma_pos_of_pos (half_pos pa)
  have y := Gamma_pos_of_pos (half_pos (add_pos pn pa))
  unfold explicitValue logRatio affineSlope
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) y.ne',
    log_mul (by positivity) x.ne',log_rpow pi_pos,log_rpow (div_pos p q),
    show a/2+(n:ℝ)/2 = (n+a)/2 by ring]
  ring

private theorem diagonal_derivatives (n : ℕ) (C : ℝ → ℝ)
    (h : ∀ a ∈ Ioo (0:ℝ) (n:ℝ), C a = explicitValue n a)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (n:ℝ)) :
    deriv (deriv (fun t => log (C t))) a =
      (1/4:ℝ) * ∑' k, triTerm (n/2) k (a/2) := by
  have pb := half_pos (ha.1.trans ha.2)
  have mul (t : ℝ) : HasDerivAt (fun x : ℝ => x/2) (1/2) t :=
    (hasDerivAt_id' t).div_const 2
  have d : deriv (fun t => log (C t)) =ᶠ[𝓝 a]
      fun x => psiDiff (n/2) (x/2) * (1/2) + affineSlope n := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    have j := ((ratio_first pb (half_pos hx.1)).comp x (mul x)).add
      (((hasDerivAt_id' x).mul_const (affineSlope n)).const_add ((n:ℝ)/2 * log π))
    rw [one_mul] at j
    apply HasDerivAt.deriv
    refine j.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [h t ht,log_value ht]
    rfl
  have j := (((ratio_second pb (half_pos ha.1)).1.comp a (mul a)).mul_const (1/2:ℝ)).add_const
    (affineSlope n)
  simp only [Function.comp_apply] at j
  rw [d.deriv_eq,j.deriv]
  ring

/-- The derivative of the optimized value in the order direction is the
variance term of the four-square form. The tangent in reciprocal exponent
coordinates is (1/(2n), 1/(2n), 0, 0). -/
private theorem order_direction_identity (n : ℕ) (C : ℝ → ℝ)
    (h : ∀ a ∈ Ioo (0:ℝ) (n:ℝ), C a = explicitValue n a)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (n:ℝ)) :
    deriv (deriv (fun t => log (C t))) a =
      conformalHessian n a (1/(2*(n:ℝ)),1/(2*(n:ℝ)),0,0) := by
  have pn := ha.1.trans ha.2
  have e : (n:ℝ) * (1/(2*(n:ℝ)) + 1/(2*(n:ℝ))) = 1 := by field_simp; ring
  rw [diagonal_derivatives n C h ha]
  simp only [conformalHessian,sub_self,e,beta_variance (half_pos ha.1) (half_pos pn)]
  ring

private theorem gamma_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Gamma x := by
  have h : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    rintro k rfl
    simp at hz
    exact (Nat.cast_nonneg (α := ℝ) k).not_gt hz
  exact (h.analyticAt (z := (x:ℂ)) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 0 < (x:ℂ).re from hx))).re_ofReal

private theorem analytic_explicit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (n:ℝ)) :
    AnalyticAt ℝ (explicitValue n) x := by
  have pn := hx.1.trans hx.2
  have h : AnalyticAt ℝ (fun y : ℝ => y/2) x :=
    analyticAt_id.div analyticAt_const (by norm_num)
  have g : AnalyticAt ℝ (log ∘ explicitValue n) x := by
    have a := half_pos hx.1
    have b := add_pos a (half_pos pn)
    have d := ((gamma_analytic a).comp_of_eq h rfl).log (Gamma_pos_of_pos a)
    have e := ((gamma_analytic b).comp_of_eq (h.add (analyticAt_const (v := (n:ℝ)/2))) rfl).log
      (Gamma_pos_of_pos b)
    refine ((d.sub e).add ((analyticAt_const (v := (n:ℝ)/2 * log π)).add
      (analyticAt_id.mul (analyticAt_const (v := affineSlope n))))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (log_value ht).symm
  refine g.rexp.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have p := ht.1
  exact exp_log (show 0 < explicitValue n t by unfold explicitValue; positivity)

/-! ## The optimizer and order curvature in bare coordinates -/

open SmoothAnalytic.Diagonal

private theorem norm_constant (hn : 1 ≤ n) :
    mass₀ n = π ^ ((n:ℝ)/2) * Gamma ((n:ℝ)/2) / Gamma n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simpa only [mass₀,bracket,show (n:ℝ)-n/2 = n/2 by ring] using
    (mass_eval (n := n) (half_lt_self p))

private theorem gamma_sharp {e : BareExponents n} (h : IsDiagonalLieb e) :
    (sharpSWConstant e).toReal = explicitValue n e.α := by
  have g : rowMass n e.α = π ^ ((n:ℝ)/2) * Gamma (e.α/2) / Gamma (((n:ℝ)+e.α)/2) := by
    simpa only [rowMass,liebBubble,bracket,neg_div,
      show ((n:ℝ)+e.α)/2-n/2 = e.α/2 by ring] using
      (mass_eval (n := n) (s := ((n:ℝ)+e.α)/2) (by linarith [e.hα_pos]))
  rw [sharp_formula h,g,norm_constant e.hn]
  exact gamma_product ⟨e.hα_pos,e.hα_lt⟩

/-- The optimizer densities coincide pointwise with stereographic
probability. All normalizations refer to Lebesgue measure on Euclidean space. -/
theorem bare_conformal_optimizer (e : BareExponents n) (h : IsDiagonalLieb e) :
    let Z := ∫ x : EuclideanSpace ℝ (Fin n), ((1+‖x‖^2)^n)⁻¹
    let m := fun x : EuclideanSpace ℝ (Fin n) => Z⁻¹ * ((1+‖x‖^2)^n)⁻¹
    let f := fun x => Z ^ (-(1/e.p)) * liebBubble n e.α x
    e.a - e.β = e.lam/2 ∧ e.b - e.γ = e.lam/2 ∧
    e.p = 2*n/((n:ℝ)+e.α) ∧ e.q = e.p ∧
    Z = π ^ ((n:ℝ)/2) * Gamma ((n:ℝ)/2) / Gamma n ∧
    IsBareExtremal e f f ∧ (∀ x, f x ^ e.p = m x ∧ f x ^ e.q = m x) ∧
    (sharpSWConstant e).toReal =
      π ^ (((n:ℝ)-e.α)/2) * Gamma (e.α/2) / Gamma (((n:ℝ)+e.α)/2) *
        (Gamma n / Gamma ((n:ℝ)/2)) ^ (e.α/n) := by
  intro Z m f
  have pn := e.dim_pos
  have pa := e.hα_pos
  have ep : e.p = 2*n/((n:ℝ)+e.α) := h.eq_two_n_div.1
  have ev : 1/e.p = ((n:ℝ)+e.α)/2/n := by rw [ep]; field_simp
  have ea : e.a = e.lam/2 := by
    rw [e.a_eq,ev,BareExponents.lam]
    field_simp
    ring
  have eb : e.b = e.a := by rw [e.b_eq,e.a_eq,h.2.2]
  have z : Z = mass₀ n := by
    unfold Z mass₀
    apply integral_congr_ae
    filter_upwards with x
    exact (by rw [bracket,Real.rpow_neg (by positivity),Real.rpow_natCast] :
      ((1+‖x‖^2)^n)⁻¹ = bracket x ^ (-(n:ℝ)))
  have eq : f = F n e.α := by unfold f F SmoothAnalytic.Diagonal.right; rw [z,ev]
  refine ⟨by rw [h.1,sub_zero,ea],by rw [h.2.1,sub_zero,eb,ea],ep,h.2.2.symm,
    z.trans (norm_constant e.hn),by rw [eq]; exact extremal h,?_,gamma_sharp h⟩
  intro x
  have pz : 0 < Z := z.symm ▸ mass₀_pos e.hn
  have px : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have pp := e.p_pos
  have d : -((n:ℝ)+e.α)/2 * e.p = -(n:ℝ) := by rw [ep]; field_simp
  rw [← h.2.2,and_self]
  unfold f m liebBubble
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul pz.le,
    ← Real.rpow_mul px.le,d,show -(1/e.p)*e.p = -1 by field_simp,
    Real.rpow_neg_one,Real.rpow_neg px.le,Real.rpow_natCast]

/-- The sharp constant and its logarithm are analytic and smooth on
the open diagonal. The second derivative is both the trigamma difference
and one quarter of the beta log variance. -/
theorem bare_diagonal_hessian_exact (hn : 1 ≤ n) :
    let C := fun a : ℝ => if h : a ∈ Ioo (0:ℝ) (n:ℝ)
      then (sharpSWConstant (liebDiagonalExponents n hn a h.1 h.2)).toReal
      else 0
    let L := fun a => log (C a)
    let U := Ioo (0:ℝ) (n:ℝ)
    AnalyticOnNhd ℝ C U ∧ AnalyticOnNhd ℝ L U ∧
    ContDiffOn ℝ ∞ C U ∧ ContDiffOn ℝ ∞ L U ∧
    ∀ a ∈ U,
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
      0 < deriv (deriv L) a := by
  intro C L U
  have eq (a : ℝ) (ha : a ∈ U) : C a = explicitValue n a := by
    unfold C
    rw [dite_eq_left ha]
    exact gamma_sharp (liebDiagonalExponents_isDiagonalLieb n hn a ha.1 ha.2)
  have ac : AnalyticOnNhd ℝ C U := by
    intro a ha
    refine (analytic_explicit ha).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    exact (eq t ht).symm
  have al : AnalyticOnNhd ℝ L U := by
    intro a ha
    refine (ac a ha).log ?_
    rw [eq a ha]
    have p := ha.1.trans ha.2
    have q := ha.1
    unfold explicitValue
    positivity
  refine ⟨ac,al,ac.contDiffOn (uniqueDiffOn_Ioo _ _),al.contDiffOn (uniqueDiffOn_Ioo _ _),?_⟩
  intro a ha p q μ R
  have hp : 0 < p := half_pos ha.1
  have hq : 0 < q := half_pos (ha.1.trans ha.2)
  obtain ⟨_,s,j⟩ := ratio_second hq hp
  have d : deriv (deriv L) a = (1/4:ℝ) * ∑' k, R k := diagonal_derivatives n C eq ha
  refine ⟨eq a ha,s,fun k => (diff_estimates hq (half_pos hp) (half_lt_self hp) k).2.2,
    d,d.trans (congrArg ((1/4:ℝ) * ·) (beta_variance hp hq).symm),?_⟩
  rw [d]
  exact mul_pos (by norm_num) j

/-- Equality with the four-square form evaluated on the diagonal tangent. -/
theorem diagonal_order_hessian (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (n:ℝ)) :
    let C := fun t : ℝ => if h : t ∈ Ioo (0:ℝ) (n:ℝ)
      then (sharpSWConstant (liebDiagonalExponents n hn t h.1 h.2)).toReal else 0
    deriv (deriv (fun t => log (C t))) a =
      conformalHessian n a (1/(2*(n:ℝ)),1/(2*(n:ℝ)),0,0) := by
  intro C
  apply order_direction_identity n C _ ha
  intro t ht
  unfold C
  rw [dite_eq_left ht]
  exact gamma_sharp (liebDiagonalExponents_isDiagonalLieb n hn t ht.1 ht.2)

/-! ## The subtracted potential in Euclidean coordinates -/

section ReturnToSpace

open EdgeExtraction SecantSpectrum OddReflection Metric
open private displaced_polar scaled_chord from HlsLean.Foundations.MovingPlanesReg

variable {α : ℝ}

/-- There is a full extra power of decay after subtraction. -/
private theorem radial_error {l x y R : ℝ} (hl : 0 < l) (hR : 0 < R)
    (hx : R ≤ x) (hy : R ≤ y) :
    ‖x ^ (-l) - y ^ (-l)‖ ≤ l * R ^ (-l-1) * ‖x-y‖ := by
  apply (convex_Ici R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => r ^ (-l)) (f' := fun r => -l * r ^ (-l-1)) _ _ hy hx
  · exact fun r h => (Real.hasDerivAt_rpow_const (.inl (hR.trans_le h).ne')).hasDerivWithinAt
  · intro r h
    rw [norm_mul,norm_neg,Real.norm_of_nonneg hl.le,
      Real.norm_of_nonneg (rpow_nonneg (hR.trans_le h).le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR h (by linarith)) hl.le

private theorem local_riesz (hn : 1 ≤ n) {l : ℝ} (hl : l < n) (x : Space n)
    {K : Set (Space n)} (hK : IsCompact K) : IntegrableOn (riesz l x) K := by
  have j : LocallyIntegrable (fun z : Space n => ‖z‖ ^ (-l)) :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := l)
      (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])
      (ae_of_all _ fun y => by dsimp; rw [one_mul,abs_of_nonneg (by positivity)])
      ((measurable_norm.pow_const _).aestronglyMeasurable)
  have h := hK.image (continuous_const.sub continuous_id : Continuous (fun y => x-y))
  have i := (locallyIntegrable_iff.mp j _ h).integrable_indicator h.measurableSet
  apply ((i.comp_sub_left x).integrableOn (s := K)).congr_fun _ hK.measurableSet
  intro y hy
  exact Set.indicator_of_mem (show x-y ∈ (fun z => x-z) '' K from ⟨y,hy,rfl⟩)
    (fun z => ‖z‖ ^ (-l))

private theorem potential_int (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l) (hu : l < n)
    {f : Space n → ℝ} (i : Integrable f) (p : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Space n) :
    Integrable (fun y => riesz l x y * f y) := by
  have h := local_riesz hn hu x (isCompact_closedBall x 1)
  have m : AEStronglyMeasurable (riesz l x) volume :=
    (show Measurable (riesz l x) by unfold riesz; fun_prop).aestronglyMeasurable
  rw [← integrableOn_univ,← union_compl_self (closedBall x 1),integrableOn_union]
  constructor
  · exact h.mul_bdd (c := 1) i.aestronglyMeasurable.restrict (ae_of_all _ fun y =>
      by rw [Real.norm_of_nonneg (p y).1]; exact (p y).2)
  · refine i.integrableOn.mono' (m.mul i.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := x) (ε := 1)).compl] with y hy
    have a : 1 < ‖x-y‖ := by
      simpa only [mem_compl_iff,mem_closedBall,not_le,dist_eq_norm,norm_sub_rev y x] using hy
    unfold riesz
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (p y).1)]
    exact mul_le_of_le_one_left (p y).1 (Real.rpow_le_one_of_one_le_of_nonpos a.le (by linarith))

private theorem difference_int (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l) (ha : 0 < α)
    (e : l + α = n) {g : ℝ → ℝ} (mg : Measurable g) {C : ℝ} (pc : 0 ≤ C)
    (localBound : ∀ r > 0, ‖g r‖ ≤ C) (decay : ∀ r > 0, ‖g r‖ ≤ C * r ^ (-α))
    (x : Space n) :
    Integrable (fun y => (riesz l x y - ‖y‖^(-l)) * g ‖y‖) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let K := closedBall (0 : Space n) (2*‖x‖+1)
  have c : IsCompact K := isCompact_closedBall _ _
  have hu : l < n := by linarith
  have m : Measurable (fun y : Space n => g ‖y‖) := mg.comp measurable_norm
  rw [← integrableOn_univ,← union_compl_self K,integrableOn_union]
  constructor
  · have i : IntegrableOn (fun y : Space n => ‖y‖ ^ (-l)) K := by
      have e : riesz l (0 : Space n) = fun y => ‖y‖ ^ (-l) := by funext y; simp [riesz]
      exact e ▸ local_riesz hn hu 0 c
    refine ((local_riesz hn hu x c).sub i).mul_bdd (c := C) m.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space n))] with y hy
    exact localBound _ (norm_pos_iff.mpr hy)
  · let D := l * ‖x‖ * C / (2:ℝ) ^ (-((n:ℝ)+1))
    have j := (integrable_one_add_norm (E := Space n) (μ := volume) (r := (n:ℝ)+1)
      (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul D
    refine j.integrableOn.mono' (by unfold riesz; fun_prop) ?_
    filter_upwards [ae_restrict_mem c.measurableSet.compl] with y hy
    have p : 2 * ‖x‖ + 1 < ‖y‖ := by
      simpa only [K,mem_compl_iff,mem_closedBall_zero_iff,not_le] using hy
    let R := (1+‖y‖)/2
    have pr : 0 < R := by unfold R; positivity
    have r : R ≤ ‖y‖ := by unfold R; linarith [norm_nonneg x]
    have v : ‖‖x-y‖ - ‖y‖‖ ≤ ‖x‖ := by
      rw [Real.norm_eq_abs,norm_sub_rev x y]
      simpa only [sub_sub_cancel_left,norm_neg] using abs_norm_sub_norm_le (y-x) y
    have t : R ≤ ‖x-y‖ := by
      rw [Real.norm_eq_abs] at v
      unfold R
      linarith [(abs_le.mp v).1]
    have a := radial_error hl pr t r
    rw [norm_mul]
    calc
      _ ≤ (l * R^(-l-1) * ‖x‖) * (C * R^(-α)) := by
        exact mul_le_mul (a.trans (mul_le_mul_of_nonneg_left v (by positivity)))
          ((decay _ (pr.trans_le r)).trans (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos pr r (by linarith)) pc)) (norm_nonneg _) (by positivity)
      _ = l * ‖x‖ * C * (R^(-l-1) * R^(-α)) := by ring_nf
      _ = D * (1+‖y‖)^(-((n:ℝ)+1)) := by
        rw [← rpow_add pr,show -l-1 + -α = -((n:ℝ)+1) by linarith]
        unfold R D
        rw [Real.div_rpow (by positivity) (by positivity)]
        ring_nf

private theorem rotate_row (x z : Space n) (h : ‖x‖ = ‖z‖) (F : ℝ → ℝ → ℝ) :
    (∫ y, F ‖x-y‖ ‖y‖) = ∫ y, F ‖z-y‖ ‖y‖ := by
  let T := (ℝ ∙ (x - z))ᗮ.reflection
  have tx : T x = z := Submodule.reflection_sub h
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun y => F ‖z-y‖ ‖y‖)]
  simp only [← tx,← map_sub,T.norm_map]

private theorem source_potential (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    {f : ℝ → ℝ} (i : Integrable (source n f)) (p : ∀ y, source n f y ∈ Icc (0:ℝ) 1)
    (x : Space n) (hx : x ≠ 0) :
    (∫ y, riesz ((n:ℝ)-α) x y * source n f y) = edgePotential n α f ‖x‖ := by
  let _ : NeZero n := ⟨by omega⟩
  let t := log ‖x‖
  let e := standardPole n
  let l := (n:ℝ)-α
  have he := standardPole_unit hn
  have hr : ‖x‖ = ‖exp t • e‖ := by
    rw [norm_smul,he,Real.norm_of_nonneg (exp_pos _).le,mul_one,exp_log (norm_pos_iff.mpr hx)]
  have int := potential_int hn (sub_pos.mpr (lt_min_iff.mp ho).2) (sub_lt_self _ ha) i p (exp t • e)
  let h := fun s => exp ((n:ℝ)*s) * f s
  have j (s : ℝ) : atRadius f (exp s) = exp ((0-(n:ℝ))*s) * h s := by
    rw [atRadius,ite_eq_right (exp_pos s).ne',log_exp,zero_sub,neg_mul,exp_neg]
    exact (inv_mul_cancel_left₀ (exp_pos _).ne' _).symm
  have b := MovingPlanes.B_eq_lag (l := l) (standardPole_unit hn) j t int
  rw [neg_zero,zero_mul,exp_zero,one_mul,sub_zero] at b
  have w : MovingPlanes.B l (atRadius f) e t = edgeB n α f t := by
    rw [show MovingPlanes.B l (atRadius f) e t = MovingPlanes.lag (MovingPlanes.sphericalLag l l 0 e) h t from b,MovingPlanes.lag,edgeB,← integral_add_left_eq_self
      (fun s => MovingPlanes.sphericalLag l l 0 e (t-s) * h s) t]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    rw [show t-(t+z) = -z by ring_nf]
    have j' : MovingPlanes.sphericalLag l l 0 e (-z) = area n * LeftEdge.seriesLag n α 0 l (-z) :=
      spherical_series ha ho l 0 (neg_ne_zero.mpr hz)
    rw [j']
    change area n * LeftEdge.seriesLag n α 0 l (-z) * h (t+z) =
      LeftEdge.seriesLag n α l 0 z * edgeRho n f (t+z)
    simp only [LeftEdge.seriesLag,Compactness.cylG0,ite_eq_right (neg_ne_zero.mpr hz),
      ite_eq_right hz,neg_neg,abs_neg,neg_zero,zero_mul,zero_sub,sub_zero,edgeRho,h]
    ring_nf
  have a := rotate_row x (exp t • e) hr (fun r s => r ^ (-l) * atRadius f s)
  refine a.trans ?_
  change _ = exp (-l*t) * edgeB n α f t
  rw [← w,MovingPlanes.B,neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
  rfl

/-- Angular integration after extracting the radial scale of the
potential. Off the exceptional sphere the angular integrand is continuous. -/
private theorem sphere_difference (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (t s : ℝ) (hne : s ≠ t) :
    let l := (n:ℝ)-α
    let e := standardPole n
    (∫ θ : Directions n,
      (riesz l (exp t • e) (exp s • (θ : Space n)) - exp (-l*s)) ∂surface n) =
        exp (-l*s) * area n * (edgeLag n α (t-s)-1) := by
  intro l e
  have he : ‖e‖ = 1 := standardPole_unit hn
  have p : t-s ≠ 0 := sub_ne_zero.mpr hne.symm
  let r := exp (-|t-s|)
  have pr : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr p))
  let u (θ : Directions n) := ‖e - r • (θ : Space n)‖ ^ (-l)
  have i : Integrable u (surface n) := by
    have c : Continuous u := by
      apply Continuous.rpow_const (by fun_prop)
      intro θ
      left
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro h
      have j := congrArg norm h
      have hθ : ‖(θ : Space n)‖ = 1 := by simp
      rw [he,norm_smul,hθ,mul_one,Real.norm_of_nonneg (exp_pos _).le] at j
      exact pr.ne' j
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (θ : Directions n) : riesz l (exp t • e) (exp s • (θ : Space n)) =
      exp (max t s * (-l)) * u θ := by
    rw [riesz,scaled_chord he,mul_rpow (exp_pos _).le (norm_nonneg _),← exp_mul]
  simp_rw [eq]
  rw [integral_sub (i.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul]
  have a : exp (-l * max (t-s) 0) * (∫ θ, u θ ∂surface n) = area n * edgeLag n α (t-s) := by
    have w := spherical_series ha ho 0 l p
    rw [MovingPlanes.sphericalLag,zero_mul,sub_zero] at w
    exact w
  have m : exp (max t s * (-l)) = exp (-l*s) * exp (-l*max (t-s) 0) := by
    rw [← exp_add]
    congr 1
    rcases le_total t s with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring_nf
    · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring_nf
  rw [m,mul_assoc,a]
  unfold area surface
  ring_nf

private theorem subtracted_line {k S : ℝ → ℝ} {C : ℝ} (hg : Integrable (LeftEdge.residual k))
    (ms : Measurable S) (bs : ∀ x, ‖S x‖ ≤ C) (t : ℝ) (j : IntegrableOn S (Iio t)) :
    (∫ s, (k (t-s)-1) * S s) = -LeftEdge.prim S t + LeftEdge.conv (LeftEdge.residual k) S t := by
  have i := j.integrable_indicator measurableSet_Iio
  have b : Integrable (fun z => LeftEdge.residual k z * S (t-z)) :=
    hg.mul_bdd (ms.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => bs _)
  have eq : (fun s => (k (t-s)-1) * S s) =ᵐ[volume]
      fun s => -((Iio t).indicator S s) + (LeftEdge.residual k (t-s) * S (t-(t-s))) := by
    filter_upwards [volume.ae_ne t] with s ne
    rcases lt_or_gt_of_ne ne with h|h
    · rw [indicator_of_mem (mem_Iio.mpr h),LeftEdge.residual,
        ite_eq_right (not_lt.mpr (sub_nonneg.mpr h.le)),sub_sub_cancel]
      ring_nf
    · rw [indicator_of_notMem (notMem_Iio.mpr h.le),LeftEdge.residual,
        ite_eq_left (sub_neg.mpr h),sub_sub_cancel]
      ring_nf
  have ni : Integrable (fun s => -((Iio t).indicator S s)) := i.neg
  rw [integral_congr_ae eq,integral_add ni (b.comp_sub_left t),integral_neg,
    integral_indicator measurableSet_Iio,integral_sub_left_eq_self
      (fun z => LeftEdge.residual k z * S (t-z)) volume t]
  rfl

private theorem physical_difference (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    {q : ℝ} (pq : 0 < q) (hq : ((n:ℝ)-α)*q = α)
    {B : ℝ → ℝ} (mb : Measurable B) (pb : ∀ s, 0 < B s)
    {C : ℝ} (pc : 0 < C) (b : ∀ s, B s ≤ C)
    (v : ∀ s, exp (-((n:ℝ)-α)*s) * B s ≤ C) (x : Space n) (hx : x ≠ 0) :
    let l := (n:ℝ)-α
    let t := log ‖x‖
    let V := fun r => exp (-l*log r) * B (log r)
    let g := fun y : Space n => (riesz l x y - ‖y‖ ^ (-l)) * (V ‖y‖)^q
    Integrable g ∧
    (∫ y, g y) = area n * ∫ s, (edgeLag n α (t-s)-1) * B s ^ q := by
  intro l t V g
  let _ : NeZero n := ⟨by omega⟩
  have pl : 0 < l := sub_pos.mpr (lt_min_iff.mp ho).2
  have mv : Measurable V :=
    (measurable_exp.comp (measurable_const.mul measurable_log)).mul (mb.comp measurable_log)
  have pos (r : ℝ) : 0 < V r := mul_pos (exp_pos _) (pb _)
  have power (s) : V (exp s) ^ q = exp (-α*s) * B s ^ q := by
    unfold V
    rw [log_exp,mul_rpow (exp_pos _).le (pb _).le,← exp_mul,
      show -l*s*q = -α*s by change -((n:ℝ)-α)*s*q = _; linear_combination -s*hq]
  have i (z : Space n) :
      Integrable (fun y => (riesz l z y - ‖y‖ ^ (-l)) * (V ‖y‖)^q) := by
    refine difference_int (g := fun r => V r ^ q) hn pl ha (by unfold l; ring_nf) (mv.pow_const q)
      (C := C ^ q) (by positivity) ?_ ?_ z
    · intro r _
      rw [Real.norm_of_nonneg (rpow_pos_of_pos (pos r) _).le]
      exact rpow_le_rpow (pos _).le (v _) pq.le
    · intro r hr
      rw [Real.norm_of_nonneg (rpow_pos_of_pos (pos r) _).le,← exp_log hr,power,
        ← exp_mul,mul_comm (log r),mul_comm (C^q)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (pb _).le (b _) pq.le) (exp_pos _).le
  refine ⟨i x,?_⟩
  let z := exp t • standardPole n
  have h : ‖x‖ = ‖z‖ := by
    unfold z t
    rw [norm_smul,standardPole_unit hn,mul_one,
      Real.norm_of_nonneg (exp_pos _).le,exp_log (norm_pos_iff.mpr hx)]
  refine (rotate_row x z h (fun u r => (u ^ (-l) - r ^ (-l)) * (V r)^q)).trans ?_
  change (∫ y, (riesz l z y - ‖y‖ ^ (-l)) * V ‖y‖ ^ q) = _
  rw [displaced_polar _ (i z),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne t] with s ne
  have r (θ : Directions n) : ‖exp s • (θ : Space n)‖ = exp s := by
    simp [norm_smul,abs_of_pos (exp_pos _)]
  have a := sphere_difference hn ha ho t s ne
  change (∫ θ : Directions n, (riesz l z (exp s • (θ : Space n)) - exp (-l*s)) ∂surface n) =
    exp (-l*s)*area n*(edgeLag n α (t-s)-1) at a
  simp_rw [r,show (exp s)^(-l) = exp (-l*s) by rw [← exp_mul,mul_comm],power]
  rw [integral_mul_const,a]
  have exp_eq : exp ((n:ℝ)*s) * exp (-l*s) * exp (-α*s) = 1 := by
    rw [← exp_add,← exp_add,show (n:ℝ)*s + -l*s + -α*s = 0 by unfold l; ring_nf,exp_zero]
  linear_combination area n * (edgeLag n α (t-s)-1) * B s ^ q * exp_eq

private def PhysicalLog (n : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  let l := (n:ℝ)-α
  let q := α/l
  let F := source n f
  let V := fun y => ∫ z, ‖y-z‖ ^ (-l) * F z
  ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
       Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/area n) * ∫ y, g y

open private selected_source from HlsLean.Foundations.SmallWeightAndStrip

private theorem selected_physical {C δ : ℝ} {d : Shells n α (Cylinder.endpoint n α) (area n)}
    (s : d.Selection C δ) : PhysicalLog n α s.f := by
  obtain ⟨_,z,p,b,i,_,_,_,_⟩ := selected_source s
  have hn : 1 ≤ n := by exact_mod_cast d.pn
  let _ : NeZero n := ⟨by omega⟩
  have range (y) : source n s.f y ∈ Icc (0:ℝ) 1 :=
    ⟨(p y).le,(b 0 y (by simp)).trans_eq z⟩
  unfold PhysicalLog
  intro l q F V x g
  by_cases hx : x = 0
  · subst x
    simp [g,F,z]
  have eq : ((n:ℝ)-α)*q = α := mul_div_cancel₀ _ d.pl.ne'
  obtain ⟨_,_,M,hm,hZ⟩ := s.core
  have cap (t) : s.B t ≤ M := by
    have w : s.B t / exp (((n:ℝ)-α)*min t 0) ≤ M :=
      le_of_tendsto ((s.limB t).div_const _) (Eventually.of_forall fun j => (hZ j t).2)
    exact ((div_le_iff₀ (exp_pos _)).mp w).trans (mul_le_of_le_one_right (zero_le_one.trans hm)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.pl.le (min_le_right _ _))))
  obtain ⟨N,v⟩ := s.Vbound
  have pk := (zero_lt_one.trans_le hm).trans_le (le_max_left M N)
  have vg (t) : exp (-((n:ℝ)-α)*t)*s.B t ≤ max M N := by
    rw [← s.Vlog]
    exact (v t).trans (le_max_right _ _)
  have row := physical_difference hn d.hp d.ho d.hq eq s.contB.measurable s.posB pk
    (fun t => (cap t).trans (le_max_left _ _)) vg x hx
  have he : g =ᵐ[volume] (fun y => (riesz l x y - ‖y‖ ^ (-l)) * s.V ‖y‖ ^ q) := by
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    have e : V y = s.V ‖y‖ := source_potential hn d.hp d.ho i range y hy
    unfold g
    rw [e]
    rfl
  refine ⟨row.1.congr he.symm,?_⟩
  obtain ⟨L,hL,ub⟩ := s.tail.scaled s.pc s.pd
  have bound (t) : ‖s.B t ^ q‖ ≤ L * exp (α * min t 0) :=
    le_of_tendsto (s.limS t).norm (Eventually.of_forall fun j =>
      (ub _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg (d.pe _).le (le_max_right _ _)))) hL.le))
  have ms : Measurable (fun t => s.B t ^ q) := s.contB.measurable.pow_const q
  have j := (prim_cost d.hp hL.le ms bound (log ‖x‖)).1
  have hrest : Integrable (LeftEdge.residual (edgeLag n α)) := d.err
  have sub := subtracted_line hrest ms (fun t => (bound t).trans (mul_le_of_le_one_right hL.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.hp.le (min_le_right _ _))))) (log ‖x‖) j
  have hx' : F x = s.f (log ‖x‖) := ite_eq_right (norm_pos_iff.mpr hx).ne'
  have eqLog : edgeEquation n α s.f :=
    fun t => (congrArg log (s.identify t).2).trans (log_exp _)
  rw [hx',integral_congr_ae he]
  have a : (∫ y, (riesz l x y - ‖y‖ ^ (-l)) * s.V ‖y‖ ^ q) =
      area n * ∫ t, (edgeLag n α (log ‖x‖-t)-1) * s.B t ^ q := row.2
  rw [a,sub,← mul_assoc,div_mul_cancel₀ _ d.hω.ne']
  exact eqLog _

end ReturnToSpace

/-! ## The two endpoint problems -/

section Edge

open EdgeExtraction EdgeExtraction.SegmentProof

open private source_log_integral from HlsLean.Foundations.SmallWeightAndStrip

variable {α : ℝ}

private theorem action_unique {f : ℝ → ℝ} [IsProbabilityMeasure (outMeasure n f)]
    {M N : EdgeOperator n α f} (hM : edgeAction n α f M) (hN : edgeAction n α f N) :
    M = N := by
  have hη : ∀ᵐ y ∂inMeasure n α f, 0 < y := by
    exact (ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ioi).mpr
      (ae_of_all _ exp_pos)
  have eq (u : Lp ℝ 2 (inMeasure n α f)) (h : LeftEdge.Annular u) : M u = N u := by
    obtain ⟨a,b,C,_,k⟩ := h
    have hu : ∃ b C : ℝ, ∀ᵐ y ∂inMeasure n α f, ‖u y‖ ≤ C ∧ (y ∉ Iio b → u y = 0) :=
      ⟨b,C,k.mono fun y hy => ⟨hy.1,fun ne => hy.2 (fun p => ne p.2)⟩⟩
    obtain ⟨c,hc⟩ := hM.2 u hu
    obtain ⟨d,hd⟩ := hN.2 u hu
    have diff : (fun r => M u r - N u r) =ᵐ[outMeasure n f] fun _ => d-c := by
      filter_upwards [hc,hd] with r h₁ h₂
      rw [h₁,h₂]
      ring
    have e := integral_congr_ae diff
    rw [integral_sub ((Lp.memLp _).integrable (by norm_num))
      ((Lp.memLp _).integrable (by norm_num)),hM.1 u,hN.1 u,integral_const,
      probReal_univ,one_smul,sub_self] at e
    exact Lp.ext (diff.mono fun _ h => sub_eq_zero.mp (h.trans e.symm))
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w,k,t,_⟩ := LeftEdge.annular_dense hη u
  exact tendsto_nhds_unique ((M.continuous.continuousAt.tendsto.comp t).congr
    fun i => eq _ (k i)) (N.continuous.continuousAt.tendsto.comp t)

private theorem exponent_at_edge (E : ℕ → BareExponents n)
    (l : Tendsto (fun i => (E i).a) atTop (𝓝 0)) :
    Tendsto (fun i => (E i).p) atTop (𝓝 1) := by
  have p := (E 0).dim_pos
  have d : Tendsto (fun i => (n:ℝ) - (E i).a) atTop (𝓝 (n:ℝ)) := by
    simpa only [sub_zero] using l.const_sub (n:ℝ)
  refine (show Tendsto (fun i => (n:ℝ) / (n - (E i).a)) atTop (𝓝 1) by
    simpa only [div_self p.ne'] using! (tendsto_const_nhds (x := (n:ℝ))).div d p.ne').congr ?_
  intro i
  have pp := (E i).p_pos
  rw [(E i).a_eq,show (n:ℝ) - n * (1 - 1/(E i).p) = n / (E i).p by ring]
  field_simp

private def dataAt (e : BareExponents n) (F G : Space n → ℝ) (x : Pair)
    (u : ℝ) (T : Operator) :=
  optimizerProfile e x F G ∧ 0 < u ∧
    Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧
    hasKernel T (Function.swap (kernel e x)) ∧
    e.P*e.Q*(T.singularValue 1 : ℝ)^2 = 1 ∧ scaledThird e T < 1

private def Stable (n : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  source n f 0 = 1 ∧ (∀ y, 0 < source n f y) ∧
  (∀ x y, ‖x‖ ≤ ‖y‖ → source n f y ≤ source n f x) ∧
  Integrable (source n f) ∧ PhysicalLog n α f ∧
  ∃ M : EdgeOperator n α f, edgeAction n α f M ∧ ‖M‖ ≤ 1

private def Identifies (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (M : EdgeOperator n α f) : Prop :=
  Stable n α f ∧ (∫ y, source n f y) = 1 ∧ ContDiff ℝ 1 f ∧
  IsProbabilityMeasure (outMeasure n f) ∧ edgeAction n α f M ∧ ‖M‖ = 1 ∧
  IsCompactOperator M ∧ (M.singularValue 1 : ℝ)^2 < 1 ∧ edgeEquation n α f ∧
  Continuous (source n f)

private def Converges (n : ℕ) (α : ℝ) (X : ℕ → Space n → ℝ) (g : ℕ → ℝ)
    (f : ℝ → ℝ) (M : EdgeOperator n α f) : Prop :=
  TendstoLocallyUniformly X (source n f) atTop ∧
  Tendsto (fun j => eLpNorm (X j - source n f) 1 volume) atTop (𝓝 0) ∧
  Tendsto g atTop (𝓝 ((M.singularValue 1 : ℝ)^2))

private theorem from_extraction (hn : 1 ≤ n) {X : ℕ → Space n → ℝ} {g : ℕ → ℝ} {f : ℝ → ℝ}
    (h : edgeConvergence n α X g f) (realEq : PhysicalLog n α f) :
    ∃ M : EdgeOperator n α f, Identifies n α f M ∧ Converges n α X g f M := by
  obtain ⟨sm,_,_,eq,_,c,z,p,d,i,u,_,l,w,M,_,act,unit,j,_,_,r,b⟩ := h
  have prob : IsProbabilityMeasure (outMeasure n f) := by
    have a : (∫ t, edgeRho n f t) = 1 := (source_log_integral hn f).symm.trans u
    have v : Integrable (edgeRho n f) := by
      by_contra bad
      exact zero_ne_one ((integral_undef bad).symm.trans a)
    have pos (t) : 0 < f t := by
      have e := p (exp t • SecantSpectrum.standardPole n)
      simpa only [source,atRadius,norm_smul,SecantSpectrum.standardPole_unit hn,
        Real.norm_of_nonneg (exp_pos _).le,mul_one,ite_eq_right (exp_pos _).ne',log_exp] using e
    constructor
    unfold outMeasure
    rw [Measure.map_apply measurable_exp MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal v (ae_of_all _ fun t =>
        (mul_pos (exp_pos _) (mul_pos (area_pos hn) (pos t))).le),a,ENNReal.ofReal_one]
  exact ⟨M,⟨⟨z,p,d,i,realEq,M,act,unit.le⟩,u,sm,prob,act,unit,j,b,eq,c⟩,l,w,r⟩

/-- A convergence criterion for the three topologies simultaneously. -/
private theorem all_terms {X : ℕ → Space n → ℝ} {g : ℕ → ℝ} {f : ℝ → ℝ}
    {M : EdgeOperator n α f}
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∃ φ : ℕ → ℕ,
      Converges n α (X ∘ σ ∘ φ) (g ∘ σ ∘ φ) f M) :
    Converges n α X g f M := by
  refine ⟨tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_,
    tendsto_of_subseq_tendsto ?_,tendsto_of_subseq_tendsto ?_⟩
  · intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε p
    by_contra bad
    have b : ∃ᶠ j in atTop, ¬∀ x ∈ K, dist (source n f x) (X j x) < ε := by
      exact not_eventually.mp bad
    obtain ⟨σ,s,w⟩ := exists_seq_forall_of_frequently b
    obtain ⟨φ,y⟩ := h σ s
    have l := tendstoLocallyUniformly_iff_forall_isCompact.mp y.1 K hK
    obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp l ε p).exists
    exact w (φ k) hk
  · intro σ hs
    obtain ⟨φ,y⟩ := h σ hs
    exact ⟨φ,y.2.1⟩
  · intro σ hs
    obtain ⟨φ,y⟩ := h σ hs
    exact ⟨φ,y.2.2⟩

/-- A concrete admissible family with effective exponent tending to zero. -/
private theorem approach (ha : 0 < α) (u : α < (n:ℝ)) :
    ∃ E : ℕ → BareExponents n, (∀ i, (E i).α = α) ∧
      (∀ i, IsUnweightedSymmetric (E i)) ∧ Tendsto (fun i => (E i).a) atTop (𝓝 0) := by
  have pn := ha.trans u
  have hn : 1 ≤ n := by exact_mod_cast pn
  let d := fun i : ℕ => (((n:ℝ)-α)/2) * (1/((i:ℝ)+1))
  have pos (i) : 0 < d i :=
    mul_pos (half_pos (sub_pos.mpr u)) (by positivity)
  have bd (i) : d i < (n:ℝ)-α := by
    apply lt_of_le_of_lt _ (half_lt_self (sub_pos.mpr u))
    exact mul_le_of_le_one_right (half_pos (sub_pos.mpr u)).le
      ((div_le_one (by positivity)).mpr (by simp))
  have p (i) : 0 < (n:ℝ)-d i := sub_pos.mpr ((bd i).trans (sub_lt_self _ ha))
  have q (i) : 0 < α + d i := add_pos ha (pos i)
  have w (i) : (n:ℝ) * (1 - 1/(n/(n-d i))) = d i := by
    rw [one_div,inv_div]
    field_simp
    ring
  let E : ℕ → BareExponents n := fun i =>
    { hn := hn, α := α, p := n/(n-d i), q := n/(α+d i), β := 0, γ := 0
      hα_pos := ha, hα_lt := u
      hp := (one_lt_div (p i)).mpr (sub_lt_self _ (pos i))
      hq := (one_lt_div (q i)).mpr (by linarith [bd i])
      hβ := le_rfl, hγ := le_rfl, hβγ_lt := by simpa using ha
      hβ_lt := (pos i).trans_eq (w i).symm
      hγ_lt := mul_pos pn (sub_pos.mpr (by
        rw [one_div,inv_div,div_lt_one pn]; linarith [bd i]))
      hcrit := by
        simp only [one_div,inv_div,add_zero]
        field_simp
        ring }
  refine ⟨E,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,?_⟩
  have h : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (((n:ℝ)-α)/2)
  exact h.congr fun i => (w i).symm.trans (E i).a_eq.symm

end Edge

/-! ## Mass balance for any positive decreasing solution -/

section Balance
open EdgeExtraction SecantSpectrum OddReflection Metric
open private source_log_integral from HlsLean.Foundations.SmallWeightAndStrip
open private lag_nonneg from HlsLean.Foundations.EdgeExtraction
open private mode_lower past_le from HlsLean.Foundations.LeftEdgeGap

variable {α : ℝ}

private theorem potential_bound (hn : 1 ≤ n) {l : ℝ} (pl : 0 < l) (hu : l < n)
    {F : Space n → ℝ} (i : Integrable F) (r : ∀ y, F y ∈ Icc (0:ℝ) 1) (p : ∀ y, 0 < F y) :
    ∃ C, ∀ x, (∫ y, riesz l x y * F y) ∈ Ioc (0:ℝ) C := by
  let _ : NeZero n := ⟨by omega⟩
  let K := closedBall (0 : Space n) 1
  let b := K.indicator (fun z => ‖z‖ ^ (-l))
  have j : Integrable b := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    have e : riesz l (0 : Space n) = fun y => ‖y‖ ^ (-l) := by funext y; simp [riesz]
    exact e ▸ local_riesz hn hu 0 (isCompact_closedBall 0 1)
  refine ⟨(∫ z, b z) + ∫ z, F z,fun x => ?_⟩
  have a := potential_int hn pl hu i r x
  constructor
  · have hp : ∀ᵐ y, 0 < riesz l x y * F y := by
      filter_upwards [volume.ae_ne x] with y hy
      exact mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) _) (p y)
    exact (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) a).mpr
      ((measure_ball_pos volume x zero_lt_one).trans_le
        (measure_mono_ae (hp.mono fun _ h _ => h.ne')))
  · rw [← integral_sub_left_eq_self b volume x,← integral_add (j.comp_sub_left x) i]
    apply integral_mono a ((j.comp_sub_left x).add i)
    intro y
    change ‖x-y‖ ^ (-l) * F y ≤ b (x-y) + F y
    by_cases h : x-y ∈ K
    · rw [show b (x-y) = _ from indicator_of_mem h _]
      exact (mul_le_of_le_one_right (by positivity) (r y).2).trans
        (le_add_of_nonneg_right (p y).le)
    · have e : 1 < ‖x-y‖ := lt_of_not_ge (fun k => h (mem_closedBall_zero_iff.mpr k))
      rw [show b (x-y) = 0 from indicator_of_notMem h _,zero_add]
      exact mul_le_of_le_one_left (p y).le (rpow_le_one_of_one_le_of_nonpos e.le (neg_nonpos.mpr pl.le))

private theorem bounded_line (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    {f : ℝ → ℝ} (p : ∀ t, 0 < f t) (a : Antitone f) (i : Integrable (edgeRho n f)) :
    let B := edgeB n α f
    Continuous B ∧ ∃ C, ∀ t, B t ≤ C := by
  intro B
  let ρ := edgeRho n f
  let g := LeftEdge.residual (edgeLag n α)
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have w := area_pos hn
  have pr (t) : 0 < ρ t := mul_pos (exp_pos _) (mul_pos w (p t))
  have nn (t) := (pr t).le
  let C := (∫ t, ρ t) * (1+(n:ℝ))
  have h (x y : ℝ) (l : y < x) : exp ((n:ℝ)*(y-x)) * ρ x ≤ ρ y := by
    unfold ρ edgeRho
    rw [← mul_assoc,← exp_add,show (n:ℝ)*(y-x)+n*x = n*y by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a l.le) w.le) (exp_pos _).le
  have b (t) : ‖ρ t‖ ≤ C := by
    rw [Real.norm_of_nonneg (nn t)]
    have m := (div_le_iff₀ (by positivity : 0 < 1+(n:ℝ))).mp
      (mode_lower zero_lt_one pn i (h t))
    exact m.trans (mul_le_mul_of_nonneg_right
      ((past_le zero_lt_one i nn t).trans (setIntegral_le_integral i (ae_of_all _ nn))) (by positivity))
  have j : Integrable g := (LeftEdge.series_error ha ho (sub_pos.mpr (lt_min_iff.mp ho).2)).1
  have m : Measurable ρ := (measurable_exp.comp
    (measurable_const.mul measurable_id)).mul (measurable_const.mul a.measurable)
  have e : B = fun t => LeftEdge.prim ρ t + LeftEdge.revConv g ρ t :=
    funext fun t => (reverse_split (edgeLag n α) j i m b t).2
  rw [e]
  constructor
  · refine (continuous_prim (fun t => i.integrableOn)).add (continuous_iff_continuousAt.mpr ?_)
    intro t
    have ca : ∀ᵐ x, ContinuousAt ρ x := by
      filter_upwards [(show ∀ᵐ x, ContinuousAt f x from
        ae_iff.mpr (a.countable_not_continuousAt.measure_zero _))] with x hx
      exact (show ContinuousAt (fun z => exp ((n:ℝ)*z)) x by fun_prop).mul (continuousAt_const.mul hx)
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖ * C)
      (Eventually.of_forall fun x => j.aestronglyMeasurable.mul
        (m.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
      (j.norm.mul_const _) ?_
    filter_upwards [(measurePreserving_add_left volume t).quasiMeasurePreserving.ae ca] with z hz
    exact (hz.tendsto.comp (tendsto_id.add_const z)).const_mul _
  · refine ⟨(∫ t, ρ t) + ∫ z, ‖g z‖ * C,fun t =>
      add_le_add (setIntegral_le_integral i (ae_of_all _ nn)) ?_⟩
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (j.norm.mul_const _) (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))

private theorem profile_mass (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    {f : ℝ → ℝ} (p : ∀ t, 0 < f t) (a : Antitone f) (b : ∀ t, f t ≤ 1)
    (i : Integrable (edgeRho n f)) (hm : 0 < ∫ t, edgeRho n f t)
    (pb : ∀ t, 0 < edgeB n α f t) (cb : Continuous (edgeB n α f))
    {M : ℝ} (pm : 0 < M) (bound : ∀ t, ‖edgeB n α f t ^ (α/(n-α))‖ ≤ M)
    (hi : ∀ t, IntegrableOn (fun s => edgeB n α f s ^ (α/(n-α))) (Iio t))
    (eq : edgeEquation n α f) :
    ContDiff ℝ 1 f ∧ (∫ t, edgeRho n f t) = 1 := by
  let q := α/((n:ℝ)-α)
  let Φ := fun t => log (f t)
  let ρ := edgeRho n f
  let B := edgeB n α f
  have w := area_pos hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pl := sub_pos.mpr (lt_min_iff.mp ho).2
  have pq : 0 < q := div_pos ha pl
  have cw : Continuous (fun t => B t ^ q) := (Real.continuous_rpow_const pq.le).comp cb
  have h : ContDiff ℝ 1 Φ := EdgeRegularity.regular (B := B) (ρ := ρ) pn pq w
    (mul_pos pn (add_pos pq zero_lt_one)) (lag_nonneg ha ho _ _)
    (EdgeRegularity.residual_sides ha ho pl) pm
    (fun t => by rw [show Φ t = log (f t) from rfl,exp_log (p t)]; rfl)
    rfl pb bound cw hi eq
  have cf : ContDiff ℝ 1 f := by
    rw [show f = fun t => exp (Φ t) from funext fun t => (exp_log (p t)).symm]
    exact Real.contDiff_exp.comp h
  refine ⟨cf,?_⟩
  have df := cf.differentiable one_ne_zero
  have cr : ContDiff ℝ 1 ρ :=
    (show ContDiff ℝ 1 (fun t => exp ((n:ℝ)*t)) by fun_prop).mul (contDiff_const.mul cf)
  have nn (t) : 0 ≤ ρ t := (mul_pos (exp_pos _) (mul_pos w (p t))).le
  have hz : Tendsto ρ atBot (𝓝 0) := by
    have z := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot pn)
    exact squeeze_zero nn (fun t =>
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right w.le (b t)) (exp_pos _).le)
      (by simpa using! z.mul_const (area n))
  have dd (t) : deriv ρ t = (n:ℝ)*ρ t + exp ((n:ℝ)*t) * (area n * deriv f t) := by
    have e := (((hasDerivAt_id' t).const_mul (n:ℝ)).exp).fun_mul
      ((df t).hasDerivAt.const_mul (area n))
    unfold ρ edgeRho
    rw [e.deriv]
    ring
  have le (t) : deriv ρ t ≤ (n:ℝ)*ρ t := by
    rw [dd]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos w.le a.deriv_nonpos))
  have l (t) : ρ t * deriv Φ t = deriv ρ t - (n:ℝ)*ρ t := by
    unfold Φ
    rw [((df t).hasDerivAt.log (p t).ne').deriv,dd,add_sub_cancel_left]
    unfold ρ edgeRho
    have := p t
    field_simp
  obtain ⟨j,m⟩ := LeftEdge.series_error ha ho pl
  exact LeftEdge.edge_mass (edgeLag n α) pn pq j m nn i hm (cr.differentiable one_ne_zero)
    (cr.continuous_deriv le_rfl).locallyIntegrable hz le (h.differentiable one_ne_zero)
    l (show B = _ from rfl) (fun t => (pb t).le) hi eq

private structure ProfileFacts (n : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop where
  dim : 1 ≤ n
  order : 0 < α
  subcrit : α < min 2 (n:ℝ)
  pos : ∀ t, 0 < f t
  anti : Antitone f
  upper : ∀ t, f t ≤ 1
  smooth : ContDiff ℝ 1 f
  mass : (∫ t, edgeRho n f t) = 1
  logEq : edgeEquation n α f
  posB : ∀ t, 0 < edgeB n α f t
  contB : Continuous (edgeB n α f)
  prim : ∀ t, IntegrableOn (fun s => edgeB n α f s ^ (α/(n-α))) (Iio t)
  bounds : ∃ A > 0, (∀ t, edgeB n α f t ≤ A) ∧
    (∀ t, exp (-((n:ℝ)-α)*t) * edgeB n α f t ≤ A)

private theorem profile_facts (hn : 1 ≤ n) (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    {f : ℝ → ℝ} (p : ∀ t, 0 < f t) (a : Antitone f) (b : ∀ t, f t ≤ 1)
    (i : Integrable (source n f)) (eq : PhysicalLog n α f) :
    ProfileFacts n α f := by
  let _ : NeZero n := ⟨by omega⟩
  let l := (n:ℝ)-α
  let q := α/l
  let V := fun y => ∫ z, riesz l y z * source n f z
  let B := edgeB n α f
  let v := edgePotential n α f
  let e := standardPole n
  have w := area_pos hn
  have pl : 0 < l := sub_pos.mpr (lt_min_iff.mp ho).2
  have pq : 0 < q := div_pos ha pl
  have rel : l*q = α := mul_div_cancel₀ _ pl.ne'
  have r (y) : source n f y ∈ Ioc (0:ℝ) 1 := by
    unfold source atRadius
    split
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact ⟨p _,b _⟩
  have pos (y) := (r y).1
  have range (y) : source n f y ∈ Icc (0:ℝ) 1 := ⟨(pos y).le,(r y).2⟩
  have hm : 0 < ∫ t, edgeRho n f t := by
    rw [← show (∫ y, source n f y) = ∫ t, edgeRho n f t from source_log_integral hn f]
    exact (integral_pos_iff_support_of_nonneg (fun y => (pos y).le) i).mpr
      ((measure_ball_pos volume 0 zero_lt_one).trans_le (measure_mono (fun y _ => (pos y).ne')))
  have ir : Integrable (edgeRho n f) := by
    by_contra bad
    exact hm.ne' (integral_undef bad)
  obtain ⟨cb,C,bc⟩ := bounded_line hn ha ho p a ir
  obtain ⟨D,bd⟩ := potential_bound hn pl (sub_lt_self _ ha) i range pos
  have ne (t) : ‖exp t • e‖ = exp t := by
    rw [norm_smul,standardPole_unit hn,mul_one,Real.norm_of_nonneg (exp_pos _).le]
  have nz (t) : exp t • e ≠ 0 := norm_pos_iff.mp ((exp_pos t).trans_eq (ne t).symm)
  have ve (y) (hy : y ≠ 0) : V y = v ‖y‖ := source_potential hn ha ho i range y hy
  have u (t) : exp (-l*t) * B t ∈ Ioc (0:ℝ) D := by
    have j := bd (exp t • e)
    rw [show (∫ z, riesz l (exp t • e) z * source n f z) = v ‖exp t • e‖ from
      ve _ (nz t),ne] at j
    unfold v edgePotential at j
    rw [log_exp] at j
    exact j
  have pb (t) : 0 < B t := pos_of_mul_pos_right (u t).1 (exp_pos _).le
  let A := max C D
  have pa : 0 < A := ((pb 0).trans_le (bc 0)).trans_le (le_max_left _ _)
  have left (t) : B t ≤ A := (bc t).trans (le_max_left _ _)
  have right (t) : exp (-l*t) * B t ≤ A := (u t).2.trans (le_max_right _ _)
  have bound (t) : ‖B t ^ q‖ ≤ A ^ q * exp (α * min t 0) := by
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (pb t) _).le]
    rcases le_total t 0 with h|h
    · rw [min_eq_left h]
      have bt := right t
      rw [neg_mul,exp_neg,← div_eq_inv_mul] at bt
      have k := rpow_le_rpow (pb t).le ((div_le_iff₀ (exp_pos _)).mp bt) pq.le
      rwa [mul_rpow pa.le (exp_pos _).le,← exp_mul,mul_right_comm l t q,rel] at k
    · rw [min_eq_right h,mul_zero,exp_zero,mul_one]
      exact rpow_le_rpow (pb t).le (left t) pq.le
  have cap (t) : ‖B t ^ q‖ ≤ A ^ q := (bound t).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (min_le_right _ _))))
  have ms : Measurable (fun t => B t ^ q) := cb.measurable.pow_const q
  have hi (t) := (prim_cost ha (by positivity) ms bound t).1
  have err : Integrable (LeftEdge.residual (edgeLag n α)) := (LeftEdge.series_error ha ho pl).1
  have el : edgeEquation n α f := by
    intro t
    let x := exp t • e
    have row := physical_difference hn ha ho pq rel cb.measurable pb pa left right x (nz t)
    have he : (fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * V y ^ q) =ᵐ[volume]
        fun y => (riesz l x y - ‖y‖ ^ (-l)) * v ‖y‖ ^ q := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [ve y hy]
      rfl
    have j : log (source n f x) = (n:ℝ)*(q+1)/area n *
        ∫ y, (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * V y ^ q := (eq x).2
    have g : (∫ y, (riesz l x y - ‖y‖ ^ (-l)) * v ‖y‖ ^ q) =
        area n * ∫ s, (edgeLag n α (log ‖x‖-s)-1) * B s ^ q := row.2
    rw [integral_congr_ae he,g,source,atRadius,show ‖x‖ = exp t from ne t,
      ite_eq_right (exp_pos _).ne',log_exp,subtracted_line err ms cap t (hi t),
      ← mul_assoc,div_mul_cancel₀ _ w.ne'] at j
    exact j
  obtain ⟨cf,h⟩ := profile_mass hn ha ho p a b ir hm pb cb (rpow_pos_of_pos pa q) cap hi el
  exact ⟨hn,ha,ho,p,a,b,cf,h,el,pb,cb,hi,⟨A,pa,left,right⟩⟩

end Balance

/-! ## Bounds before any choice of a finite approximating family -/

namespace ProfileFacts

open EdgeExtraction SecantSpectrum
open private density_tail from HlsLean.Foundations.LeftEdgeGap

variable {α : ℝ} {f : ℝ → ℝ} (d : ProfileFacts n α f)

private theorem of_stable (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (a : Stable n α f) : ProfileFacts n α f := by
  obtain ⟨z,p,r,i,eq,_⟩ := a
  have hn : 1 ≤ n := by exact_mod_cast ha.trans (lt_min_iff.mp ho).2
  let y := fun t : ℝ => exp t • standardPole n
  have h (t) : ‖y t‖ = exp t := by
    unfold y
    rw [norm_smul,standardPole_unit hn,mul_one,
      Real.norm_of_nonneg (exp_pos _).le]
  have e (t) : source n f (y t) = f t := by rw [source,atRadius,h,ite_eq_right (exp_pos _).ne',log_exp]
  apply profile_facts hn ha ho _ _ _ i eq
  · intro t
    rw [← e]
    exact p _
  · intro t s u
    rw [← e t,← e s]
    exact r _ _ (by rw [h,h]; exact exp_le_exp.mpr u)
  · intro t
    rw [← e]
    exact (r 0 _ (by simp)).trans_eq z

include d

private theorem pn : 0 < (n:ℝ) := d.order.trans (lt_min_iff.mp d.subcrit).2

private theorem pl : 0 < (n:ℝ)-α := sub_pos.mpr (lt_min_iff.mp d.subcrit).2

private theorem pq : 0 < α/((n:ℝ)-α) := div_pos d.order d.pl

private theorem pr (t) : 0 < edgeRho n f t :=
  mul_pos (exp_pos _) (mul_pos (area_pos d.dim) (d.pos _))

private theorem ir : Integrable (edgeRho n f) :=
  Integrable.of_integral_ne_zero (d.mass.trans_ne one_ne_zero)

private theorem cr : Continuous (edgeRho n f) :=
  (show Continuous (fun t : ℝ => exp ((n:ℝ)*t)) by fun_prop).mul (continuous_const.mul d.smooth.continuous)

private theorem err : Integrable (LeftEdge.residual (edgeLag n α)) :=
  (LeftEdge.series_error d.order d.subcrit d.pl).1

private theorem far : Tendsto (edgeB n α f) atTop (𝓝 1) := by
  let ρ := edgeRho n f
  have h (x y : ℝ) (l : y < x) : exp ((n:ℝ)*(y-x)) * ρ x ≤ ρ y := by
    unfold ρ edgeRho
    rw [← mul_assoc,← exp_add,show (n:ℝ)*(y-x)+n*x = n*y by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d.anti l.le)
      (area_pos d.dim).le) (exp_pos _).le
  obtain ⟨b,r⟩ := density_tail d.pn d.cr d.ir (fun t => (d.pr t).le) d.mass h
  have c : Control (fun _ => ρ) ρ ρ (1+(n:ℝ)) :=
    ⟨fun _ => d.cr.measurable,fun _ => tendsto_const_nhds,
      fun _ t => (Real.norm_of_nonneg (d.pr t).le).le,d.ir,
      fun t => (le_abs_self _).trans (b t),r⟩
  rw [← d.mass]
  exact tendsto_iff_seq_tendsto.mpr fun _ hx => c.far d.err hx

private theorem right_decay :
    ∃ δ > 0, ∃ C > 0, ∀ t, edgeRho n f t ≤ C * shape n δ t := by
  let q := α/((n:ℝ)-α)
  let S := fun t => edgeB n α f t ^ q
  let g := LeftEdge.residual (edgeLag n α)
  let p := (n:ℝ)*(q+1)
  have pn := d.pn
  have pq : 0 < q := d.pq
  have big : (n:ℝ) < p := lt_mul_of_one_lt_right pn (lt_add_of_pos_left _ pq)
  have pp := pn.trans big
  obtain ⟨a,ha,hb⟩ := exists_between ((div_lt_one pp).mpr big)
  have pa := (div_pos pn pp).trans ha
  let δ := a*p-n
  have pd : 0 < δ := sub_pos.mpr ((div_lt_iff₀ pp).mp ha)
  have s : Tendsto S atTop (𝓝 1) := by
    simpa only [S,one_rpow] using! d.far.rpow_const (p := q) (.inr pq.le)
  obtain ⟨R,r⟩ := eventually_atTop.mp (s.eventually (lt_mem_nhds hb))
  let T := max R 0
  have pt : 0 ≤ T := le_max_right _ _
  have cs : Continuous S := (Real.continuous_rpow_const pq.le).comp d.contB
  obtain ⟨A,pA,v,_⟩ := d.bounds
  have cap (t) : ‖S t‖ ≤ A ^ q := by
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (d.posB t) _).le]
    exact rpow_le_rpow (d.posB t).le (v t) pq.le
  let J := ∫ z, ‖g z‖ * A ^ q
  have pj : 0 ≤ J := integral_nonneg fun _ => by positivity
  have gc (t) : LeftEdge.conv g S t ≤ J := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (d.err.norm.mul_const _) (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (cap _) (norm_nonneg _))
  let C := exp (p * (a*T + J))
  have one : 1 ≤ C := one_le_exp_iff.mpr (mul_nonneg pp.le (add_nonneg (mul_nonneg pa.le pt) pj))
  have lower (t : ℝ) : a*(t-T) ≤ LeftEdge.prim S t := by
    have nn (z) : 0 ≤ LeftEdge.prim S z :=
      integral_nonneg (fun x => (rpow_pos_of_pos (d.posB x) q).le)
    rcases le_total t T with l|l
    · exact (mul_nonpos_of_nonneg_of_nonpos pa.le (sub_nonpos.mpr l)).trans (nn _)
    · have m := intervalIntegral.integral_mono_on (μ := volume) l
        (intervalIntegrable_const (c := a)) (cs.intervalIntegrable _ _) (fun x hx =>
          (r x ((le_max_left _ _).trans hx.1)).le)
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,
        ← intervalIntegral.integral_Iio_sub_Iio' (d.prim _) (d.prim _)] at m
      exact m.trans (sub_le_self _ (nn _))
  have pw := area_pos d.dim
  refine ⟨δ,pd,C*area n,mul_pos (exp_pos _) pw,fun t => ?_⟩
  rcases le_total t 0 with u|u
  · rw [edgeRho,shape,min_eq_left u,max_eq_right u,mul_zero,sub_zero,mul_comm (C*area n)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((d.upper t).trans one) pw.le) (exp_pos _).le
  · have b : log (f t) ≤ p * (a*T+J) - p*a*t := by
      rw [d.logEq t]
      exact (mul_le_mul_of_nonneg_left (add_le_add (neg_le_neg (lower t)) (gc t))
        pp.le).trans_eq (by ring)
    rw [edgeRho,shape,min_eq_right u,max_eq_left u,mul_zero,← exp_log (d.pos t),
      mul_left_comm _ (area n),mul_comm C,mul_assoc (area n)]
    apply mul_le_mul_of_nonneg_left _ pw.le
    unfold C
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold δ
    linarith

end ProfileFacts

/-! ## Compactness and simplicity for a candidate independent of extraction -/

namespace ProfileFacts

open EdgeExtraction LeftEdge Compactness
open private sphere_series exp_measure_law measurable_series_kernel
  from HlsLean.Foundations.LeftEdgeGap

variable {α : ℝ} {f : ℝ → ℝ} (d : ProfileFacts n α f)
include d

private theorem prob : IsProbabilityMeasure (outMeasure n f) := by
  constructor
  unfold outMeasure
  rw [Measure.map_apply measurable_exp MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal d.ir (ae_of_all _ fun t => (d.pr t).le),
    d.mass,ENNReal.ofReal_one]

private theorem sizes :
    let q := α/((n:ℝ)-α)
    let B := edgeB n α f
    ∃ σ > 0, ∃ C ≥ 0,
      (∀ t, ‖√(edgeRho n f t)‖ ≤ C * exp (-((n:ℝ)/2)*max (-t) 0 - σ*max t 0)) ∧
      ∀ t, ‖B t ^ ((q-1)/2)‖ ≤ C * exp (max ((n:ℝ)/2-α) 0 * max (-t) 0) := by
  intro q B
  obtain ⟨δ,pδ,L,pL,b⟩ := d.right_decay
  let l := (n:ℝ)-α
  let Z (t) := B t / exp (l*min t 0)
  let a := LeftEdge.prim (edgeRho n f) 0
  have pa : 0 < a := Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp)
    d.ir.integrableOn (ae_of_all _ d.pr)
  let g := LeftEdge.residual (edgeLag n α)
  let U := (∫ x, L * shape α δ x) + (∫ z, L * ‖g z‖) + (∫ z, L * ‖g (-z)‖)
  have z (t) : Z t ∈ Icc a U := potential_bounds d.order d.subcrit pL pδ d.cr.measurable
    (fun y => (d.pr y).le) b t
  have m : ContinuousOn (fun x : ℝ => x ^ ((q-1)/2)) (Icc a U) := fun x hx =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (pa.trans_le hx.1).ne')).continuousWithinAt
  obtain ⟨v,hv,k⟩ := isCompact_Icc.exists_isMaxOn ⟨Z 0,z 0⟩ m
  let C := max (√L) (v ^ ((q-1)/2))
  refine ⟨δ/2,half_pos pδ,C,(sqrt_nonneg _).trans (le_max_left _ _),?_,?_⟩
  · intro t
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt (b t)).trans ?_
    rw [Real.sqrt_mul pL.le,shape,← Real.exp_half,show min t 0 = -max (-t) 0 by grind]
    have e : ((n:ℝ) * -max (-t) 0 - δ * max t 0)/2 =
        -((n:ℝ)/2)*max (-t) 0 - δ/2*max t 0 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · intro t
    have h : 0 < Z t := pa.trans_le (z t).1
    have e : edgeB n α f t = Z t * exp (l*min t 0) := (div_mul_cancel₀ _ (exp_pos _).ne').symm
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (d.posB t) _).le,e,
      Real.mul_rpow h.le (exp_pos _).le,← exp_mul]
    refine mul_le_mul ((k (z t)).trans (le_max_right _ _))
      (exp_le_exp.mpr ?_) (exp_pos _).le ((sqrt_nonneg _).trans (le_max_left _ _))
    have w : l*q = α := mul_div_cancel₀ _ d.pl.ne'
    rw [show min t 0 = -max (-t) 0 by grind,
      show l * -max (-t) 0 * ((q-1)/2) = ((n:ℝ)/2-α) * max (-t) 0 by
        unfold l at *
        linear_combination -(max (-t) 0)/2 * w]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)

private theorem vpos (t) : 0 < edgePotential n α f t := mul_pos (exp_pos _) (d.posB _)

omit d in
private theorem vscale (t : ℝ) : edgeB n α f t =
    exp (((n:ℝ)-α)*t) * edgePotential n α f (exp t) := by
  rw [edgePotential,log_exp,neg_mul,exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']

private theorem vpotential (r : ℝ) (pr : 0 < r) :
    let Ω := Global.SphericalMean.series n α d.order d.subcrit.le
    Integrable (fun y => sphere Ω y r) (outMeasure n f) ∧
    (∫ y, sphere Ω y r ∂outMeasure n f) = edgePotential n α f r := by
  intro Ω
  obtain ⟨x,rfl⟩ : ∃ x, exp x = r := ⟨log r,exp_log pr⟩
  suffices h : (∫ y, sphere Ω y (exp x) ∂outMeasure n f) = edgePotential n α f (exp x) from
    ⟨Integrable.of_integral_ne_zero (h.trans_ne (d.vpos _).ne'),h⟩
  unfold outMeasure Ω
  rw [(measurable_exp.measurableEmbedding exp_injective).integral_map]
  erw [integral_withDensity_eq_integral_toReal_smul d.cr.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),edgePotential,log_exp,edgeB,← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ (-x)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne x] with y hy
  rw [sphere_series hy,show x + (-x+y) = y by ring,← sub_eq_neg_add,smul_eq_mul,
    ENNReal.toReal_ofReal (d.pr y).le]
  change edgeRho n f y * (_ * edgeLag n α (y-x)) = _
  ring

set_option maxHeartbeats 1600000 in
/-- Use exponential cutoffs on the input side to construct the compact
operator directly. These approximants are independent of the finite
optimizer problem. -/
private theorem realization :
    ∃ M : EdgeOperator n α f, edgeAction n α f M ∧ IsCompactOperator M ∧
      let q := α/((n:ℝ)-α)
      ∃ (T : Op) (U : Line),
        Riesz.Represents T (projected (edgeLag n α) (fun t => √(edgeRho n f t))
          (fun t => edgeB n α f t ^ ((q-1)/2))) ∧
        U =ᵐ[volume] (fun t => √(edgeRho n f t)) ∧
        ∀ j : ℕ, (projectedOp (√((n:ℝ)*(q+1)*q)) U T).singularValue j = M.singularValue j := by
  let q := α/((n:ℝ)-α)
  let B := edgeB n α f
  let μ := outMeasure n f
  let η := inMeasure n α f
  let A := fun t => √(edgeRho n f t)
  let D := fun t => B t ^ ((q+1)/2)
  have a : μ = EdgeExtraction.radial A := by
    have e : (fun t => ENNReal.ofReal (A t ^ 2)) =
        fun t => ENNReal.ofReal (edgeRho n f t) := by
      funext t
      rw [show A t = √(edgeRho n f t) from rfl,Real.sq_sqrt (d.pr t).le]
    rw [EdgeExtraction.radial,e]
    rfl
  have b : η = EdgeExtraction.radial D := by
    have e : (fun t => ENNReal.ofReal (D t ^ 2)) =
        fun t => ENNReal.ofReal (B t ^ (q+1)) := by
      funext t
      unfold D
      rw [← rpow_mul_natCast (d.posB t).le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]
    rw [EdgeExtraction.radial,e]
    rfl
  let X : LogChart μ A := logChart d.cr.measurable.sqrt (fun t => sqrt_pos.mpr (d.pr t)) a
  let Y : LogChart η D := logChart (d.contB.measurable.pow_const _)
    (fun t => rpow_pos_of_pos (d.posB t) _) b
  let _ : IsProbabilityMeasure μ := ProfileFacts.prob d
  let u := X.U (Riesz.unitFn μ)
  have root : u =ᵐ[volume] A := X.unit d.cr.measurable.sqrt (fun t => sqrt_pos.mpr (d.pr t)) a
  have nz : u ≠ 0 := by
    have e : ‖u‖^2 = 1 := by
      rw [Riesz.sq_norm,← d.mass]
      exact integral_congr_ae (root.mono fun t h => by
        dsimp only
        rw [h]
        exact Real.sq_sqrt (d.pr t).le)
    intro h
    simp [h] at e
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have p (i) : 0 < ε i := by unfold ε; positivity
  have l : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c := √((n:ℝ)*(q+1)*q)
  let F : ProjectedFamily μ η n α :=
    { toLine := isoCLM Y.U
      fromLine := isoCLM X.U.symm
      hp := d.order
      ho := d.subcrit
      A := fun _ => A
      b := fun i t => B t ^ ((q-1)/2) * exp (-(ε i/2)*max t 0)
      w := fun _ _ => 1
      A₀ := A
      b₀ := fun t => B t ^ ((q-1)/2)
      v := fun _ => u
      u := u
      nz := nz
      root := fun _ => root.mono fun t h => by rw [h,mul_one]
      root₀ := root
      ma := fun _ => d.cr.measurable.sqrt
      mb := fun _ => (d.contB.measurable.pow_const _).mul (by fun_prop)
      rows := fun _ => tendsto_const_nhds
      cols := fun t => by
        simpa only [zero_div,neg_zero,zero_mul,exp_zero,mul_one] using!
          (((l.div_const 2).neg.mul_const (max t 0)).rexp).const_mul (B t ^ ((q-1)/2))
      ε := ε
      eps := p
      zero := l
      decay := by
        obtain ⟨σ,s,C,h,j,k⟩ := ProfileFacts.sizes d
        refine ⟨σ,s,C,h,fun _ => j,fun i t => ?_,fun i t => ?_⟩
        · rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,
            sub_eq_add_neg (_ * max (-t) 0) _,← neg_mul (ε i/2),exp_add,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (k t) (exp_pos _).le
        · rw [sub_self,norm_zero]
          exact mul_nonneg (mul_nonneg h (p i).le) (by positivity)
      a := fun _ => c
      c := c
      cpos := sqrt_pos.mpr (mul_pos (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq)
      scale := tendsto_const_nhds }
  let W := fun t => area n * f t
  have cw : Continuous W := continuous_const.mul d.smooth.continuous
  have out : OutputChart F W := by
    refine ⟨ae_of_all _ fun t => Real.sq_sqrt (d.pr t).le,fun z => ?_⟩
    filter_upwards [X.apply (X.U.symm z)] with t h
    intro _
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (mul_comm _ (A t)).trans h.symm
  have inp : InputChart F B q := ⟨ae_of_all _ fun _ => rfl,Y.apply⟩
  have rows := F.centered_rows cw rfl out rfl d.contB d.posB d.pq
    (fun t _ => ProfileFacts.vpos d t) ProfileFacts.vscale inp
  have z := F.centered (LeftEdge.chart_constant F cw rfl out)
  refine ⟨F.limitOp,⟨z,rows⟩,F.convergence.2,F.paired,u,F.kernels.2.1,root,fun j => ?_⟩
  exact (singularValue_unitary_conj Y.U.symm X.U.symm (projectedOp c u F.paired) j).symm

private theorem construct :
    ∃ M : EdgeOperator n α f, edgeAction n α f M ∧ IsCompactOperator M := by
  obtain ⟨M,a,b,_⟩ := d.realization
  exact ⟨M,a,b⟩

open Hardy

set_option maxHeartbeats 1600000 in
private theorem simple {M : EdgeOperator n α f} (ac : edgeAction n α f M) (comp : IsCompactOperator M)
    (p : 0 < ‖M‖) : M.singularValue 1 < M.singularValue 0 := by
  let μ := outMeasure n f
  let η := inMeasure n α f
  let _ : IsProbabilityMeasure μ := d.prob
  let Ω := Global.SphericalMean.series n α d.order d.subcrit.le
  let W := fun t => area n * f t
  let V := edgePotential n α f
  let B := edgeB n α f
  let q := α/((n:ℝ)-α)
  let c := √((n:ℝ)*(q+1)*q)
  have pc : 0 < c := sqrt_pos.mpr (mul_pos (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq)
  have cw : Continuous W := continuous_const.mul d.smooth.continuous
  have w := area_pos d.dim
  have nn (t) : 0 ≤ W t := (mul_pos w (d.pos t)).le
  have dec : Antitone W := fun _ _ h => mul_le_mul_of_nonneg_left (d.anti h) w.le
  have cap (t) : W t ≤ area n := mul_le_of_le_one_right w.le (d.upper _)
  have pv (s) (_ : 0 < s) : 0 < V s := d.vpos _
  have mv : Measurable V :=
    (measurable_exp.comp (measurable_const.mul measurable_log)).mul
      (d.contB.measurable.comp measurable_log)
  have pot : ∀ s, 0 < s →
      Integrable (fun r => sphere Ω r s) (radialMeasure n W) ∧
      (∫ r, sphere Ω r s ∂radialMeasure n W) = V s := d.vpotential
  have anti := radial_potential_antitone d.order d.subcrit cw nn dec cap pot
  obtain ⟨A,_,_,v⟩ := d.bounds
  have e (t) : V (exp t) = exp (-((n:ℝ)-α)*t) * B t := by
    unfold V edgePotential
    rw [log_exp]
  have cv : Continuous (fun t => V (exp t)) := by
    simp_rw [e]
    exact (show Continuous (fun t : ℝ => exp (-((n:ℝ)-α)*t)) by fun_prop).mul d.contB
  have bv (t) : V (exp t) ≤ A := (e t).trans_le (v t)
  have crit : ((n:ℝ)-α)*(q+1) = n := by
    rw [mul_add,show ((n:ℝ)-α)*q = α from mul_div_cancel₀ _ d.pl.ne']
    ring
  have li := prefix_integrable d.pq crit d.pn pv cv bv (vscale (n := n) (f := f) (α := α))
  have u : NullSingletonClass μ ∧ ∀ᵐ y ∂μ, 0 < y := exp_measure_law _
  obtain ⟨atom,supp⟩ := u
  have a : NullSingletonClass η ∧ (∀ s, η (Iio s) ≠ ⊤) ∧ η univ = ⊤ ∧
      (∀ᵐ s ∂η, 0 < s) ∧ (∀ s, 0 < s → 0 < Hardy.M η s) :=
    log_marginal_law d.far d.posB li
  obtain ⟨inst,finite,infinite,supp',initial⟩ := a
  have decreasing (s) (hs : 0 < s) :
      AntitoneOn (fun r => H η (endpointKernel Ω V r) s) (Ioo 0 s) :=
    prefix_antitone d.order d.subcrit d.pq crit pv cv anti bv (vscale (n := n) (f := f) (α := α)) hs
  have col (s) (hs : 0 < s) : Marginal μ (Function.swap (endpointKernel Ω V) s) :=
    normalized_column (pot s hs).1 (pot s hs).2 (pv s hs)
  obtain ⟨left,right⟩ := normalized_smaller (show subcritical Ω from d.subcrit) pv anti
  obtain ⟨joint,rows⟩ := prefix_columns finite supp supp' pv
    (measurable_series_kernel d.order d.subcrit.le mv) col
  have hp : ∀ᵐ r ∂μ, ∀ᵐ s ∂η, 0 < c * L μ η (endpointKernel Ω V) r s := by
    filter_upwards [supp,rows,Hardy.positive_ae (μ := μ)] with r hr i pr
    filter_upwards [supp',η.ae_ne r] with s hs hne
    exact mul_pos pc (edge_positive finite supp supp' col (joint s)
      (i s) left right (decreasing s hs) pr (initial s hs) hr hs hne.symm)
  have rep : CenteredRows M (endpointKernel Ω V) c := ac.2
  exact endpoint_simple finite infinite ac.1 comp
    (represents_of_annular supp' hp (conjugate_on_annuli finite infinite supp'
      initial col joint rows rep)) hp p

private theorem gap {M : EdgeOperator n α f} (a : edgeAction n α f M) (u : ‖M‖ ≤ 1) :
    IsCompactOperator M ∧ (M.singularValue 1 : ℝ)^2 < 1 ∧
      ∀ N : EdgeOperator n α f, edgeAction n α f N → N = M := by
  let _ := d.prob
  obtain ⟨N,b,c⟩ := d.construct
  obtain rfl := action_unique b a
  refine ⟨c,?_,fun _ h => action_unique h a⟩
  have j : (N.singularValue 1 : ℝ) < 1 := by
    rcases u.lt_or_eq with r|r
    · have l := N.antitone_singularValue (Nat.zero_le 1)
      rw [ContinuousLinearMap.singularValue_zero] at l
      exact (NNReal.coe_le_coe.mpr l).trans_lt r
    · have l := d.simple a c (by rw [r]; exact zero_lt_one)
      rw [ContinuousLinearMap.singularValue_zero] at l
      exact (NNReal.coe_lt_coe.mpr l).trans_eq r
  nlinarith [NNReal.coe_nonneg (N.singularValue 1)]

end ProfileFacts

/-! ## Exact asymptotics in log radius -/

namespace ProfileFacts

open EdgeExtraction LeftEdge
open private rev_prod from HlsLean.Foundations.LeftEdgeGap
open private radial_uniform source_log_integral from HlsLean.Foundations.SmallWeightAndStrip

variable {α : ℝ} {f : ℝ → ℝ} (d : ProfileFacts n α f)
include d

private theorem potential_remainder :
    IntegrableOn (fun t => edgeB n α f t - 1) (Ioi 0) := by
  let ρ := edgeRho n f
  let g := LeftEdge.residual (edgeLag n α)
  obtain ⟨δ,pδ,C,pC,h⟩ := d.right_decay
  have m : Measurable g := (series_error d.order d.subcrit d.pl).2
  have v : Integrable (revConv g ρ) :=
    (rev_prod d.err m d.ir d.cr.measurable).integral_prod_left
  have cap (t) : ‖ρ t‖ ≤ C := by
    rw [Real.norm_of_nonneg (d.pr _).le]
    exact (h t).trans (mul_le_of_le_one_right pC.le (shape_le d.pn.le pδ.le _))
  have e : (fun t => edgeB n α f t - 1) =
      fun t => (LeftEdge.prim ρ t - 1) + revConv g ρ t := by
    funext t
    change revConv (edgeLag n α) ρ t - 1 = _
    rw [(reverse_split _ d.err d.ir d.cr.measurable cap t).2]
    unfold g
    ring
  rw [e]
  refine Integrable.add ?_ v.integrableOn
  have r := neg_lt_zero.mpr pδ
  refine ((integrableOn_exp_mul_Ioi r 0).const_mul (C/δ)).mono'
    (((continuous_prim (f := ρ) fun t => d.ir.integrableOn).sub
      continuous_const).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have j : LeftEdge.prim ρ t + (∫ x in Ioi t, ρ x) = 1 := by
    rw [LeftEdge.prim,← integral_Iic_eq_integral_Iio,
      intervalIntegral.integral_Iic_add_Ioi d.ir.integrableOn d.ir.integrableOn]
    exact d.mass
  rw [show LeftEdge.prim ρ t - 1 = -(∫ x in Ioi t, ρ x) by linarith,norm_neg]
  apply le_trans (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi r t).const_mul C) ?_)
  · rw [integral_const_mul,integral_exp_mul_Ioi r]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have px := (mem_Ioi.mp ht).trans (mem_Ioi.mp hx)
  rw [Real.norm_of_nonneg (d.pr _).le]
  exact (h x).trans_eq (by rw [shape,min_eq_right px.le,max_eq_left px.le,
    mul_zero,zero_sub,neg_mul])

private theorem power_tail (r : ℝ) :
    IntegrableOn (fun t => edgeB n α f t ^ r - 1) (Ioi 0) := by
  have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl one_ne_zero)).isBigO_sub
  rw [one_rpow] at h
  have v : Continuous (fun t => edgeB n α f t ^ r - 1) :=
    (d.contB.rpow_const fun t => Or.inl (d.posB t).ne').sub continuous_const
  exact ((v.locallyIntegrable.locallyIntegrableOn (Ici 0)).integrableOn_of_isBigO_atTop
    (h.comp_tendsto d.far) ⟨Ioi 0,Ioi_mem_atTop _,d.potential_remainder⟩).mono_set Ioi_subset_Ici_self

private theorem conv_limits :
    let q := α/((n:ℝ)-α)
    let S := fun t => edgeB n α f t ^ q
    let g := LeftEdge.residual (edgeLag n α)
    Tendsto (conv g S) atBot (𝓝 0) ∧ Tendsto (conv g S) atTop (𝓝 (∫ z, g z)) := by
  intro q S g
  obtain ⟨A,pA,b,k⟩ := d.bounds
  have m : Measurable S := d.contB.measurable.pow_const _
  have cap (t) : ‖S t‖ ≤ A ^ q := by
    unfold S
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (d.posB t) _).le]
    exact rpow_le_rpow (d.posB _).le (b t) d.pq.le
  have low : Tendsto S atBot (𝓝 0) := by
    have z : Tendsto (edgeB n α f) atBot (𝓝 0) := by
      refine squeeze_zero (fun t => (d.posB t).le) (fun t => ?_)
        (show Tendsto (fun t : ℝ => A * exp (((n:ℝ)-α)*t)) atBot (𝓝 0) by
          simpa using! (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot d.pl)).const_mul A)
      have v := k t
      rw [neg_mul,exp_neg,← div_eq_inv_mul] at v
      exact (div_le_iff₀ (exp_pos _)).mp v
    have pq : 0 < q := d.pq
    simpa only [Real.zero_rpow pq.ne'] using! z.rpow_const (p := q) (.inr pq.le)
  have high : Tendsto S atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using! d.far.rpow_const (p := q) (.inr d.pq.le)
  have go (l : Filter ℝ) [l.IsCountablyGenerated] (v : ℝ)
      (a : ∀ z, Tendsto (fun t => S (t-z)) l (𝓝 v)) :
      Tendsto (conv g S) l (𝓝 (∫ z, g z * v)) := by
    exact tendsto_integral_filter_of_dominated_convergence
      (F := fun t z => g z * S (t-z)) (fun z => ‖g z‖ * A ^ q)
      (Eventually.of_forall fun t => d.err.aestronglyMeasurable.mul
        (m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (cap _) (norm_nonneg _))
      (d.err.norm.mul_const _) (ae_of_all _ fun z => (a z).const_mul (g z))
  constructor
  · simpa only [mul_zero,integral_zero] using go atBot 0 (fun z => by
      simpa only [sub_eq_add_neg] using! low.comp (tendsto_atBot_add_const_right _ (-z) tendsto_id))
  · simpa only [mul_one] using go atTop 1 (fun z => by
      simpa only [sub_eq_add_neg] using! high.comp (tendsto_atTop_add_const_right _ (-z) tendsto_id))

private theorem asymptotic :
    let p := (n:ℝ)*(α/((n:ℝ)-α)+1)
    Tendsto f atBot (𝓝 1) ∧ ∃ c > 0, Tendsto (fun t => exp (p*t) * f t) atTop (𝓝 c) := by
  intro p
  let q := α/((n:ℝ)-α)
  let S := fun t => edgeB n α f t ^ q
  let g := LeftEdge.residual (edgeLag n α)
  obtain ⟨u,v⟩ := d.conv_limits
  have e (t) : f t = exp (p * (-LeftEdge.prim S t + conv g S t)) :=
    (exp_log (d.pos t)).symm.trans (congrArg exp (d.logEq t))
  constructor
  · have l : Tendsto (LeftEdge.prim S) atBot (𝓝 0) := tendsto_integral_Iio_zero tendsto_id
    have h := ((l.neg.add u).const_mul p).rexp
    simpa only [neg_zero,zero_add,mul_zero,exp_zero] using! h.congr (fun t => (e t).symm)
  · let R := fun t => S t - 1
    let C := (∫ x in Ioi (0:ℝ), R x) + LeftEdge.prim S 0
    have r : Tendsto (fun t => LeftEdge.prim S t - t) atTop (𝓝 C) := by
      have j : Tendsto (fun t => ∫ x in (0:ℝ)..t, R x) atTop
          (𝓝 (∫ x in Ioi (0:ℝ), R x)) :=
        intervalIntegral_tendsto_integral_Ioi 0 (d.power_tail q) tendsto_id
      refine (j.add_const (LeftEdge.prim S 0)).congr ?_
      intro t
      have c : Continuous S := (Real.continuous_rpow_const d.pq.le).comp d.contB
      unfold R LeftEdge.prim
      rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,
        ← intervalIntegral.integral_Iio_sub_Iio' (d.prim _) (d.prim _)]
      ring
    refine ⟨_,exp_pos _,((r.neg.add v).const_mul p).rexp.congr ?_⟩
    intro t
    rw [e,← exp_add]
    congr 1
    ring

private theorem continuous_source : Continuous (source n f) :=
  (radial_uniform (F := fun _ => f) (fun _ => d.anti) (fun _ => d.upper)
    d.smooth.continuous d.asymptotic.1 (fun _ => tendsto_const_nhds)).1

end ProfileFacts

section Solution
open SecantSpectrum
open private source_log_integral from HlsLean.Foundations.SmallWeightAndStrip
variable {α : ℝ}

private theorem solution_facts (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (F : Space n → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
          ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
               Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/area n) * ∫ y, g y)
    (v : Space n) (hv : ‖v‖ = 1) :
    let f := fun t : ℝ => F (exp t • v)
    source n f = F ∧ ProfileFacts n α f := by
    have hn : 1 ≤ n := by exact_mod_cast (ha.trans (lt_min_iff.mp ho).2)
    intro f
    have r (t) : ‖exp t • v‖ = exp t := by
      rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (exp_pos _).le]
    have e : source n f = F := by
      funext y
      unfold source atRadius
      split
      · rename_i hy
        rw [norm_eq_zero.mp hy,z]
      · rename_i hy
        have k := (r (log ‖y‖)).trans (exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)))
        exact le_antisymm (a _ _ k.ge) (a _ _ k.le)
    have d : Antitone f := fun _ _ l => a _ _ (by rw [r,r]; exact exp_le_exp.mpr l)
    have b (t) : f t ≤ 1 := (a 0 _ (by simp)).trans_eq z
    have m : PhysicalLog n α f := by unfold PhysicalLog; rw [e]; exact eq
    exact ⟨e,profile_facts hn ha ho (fun _ => p _) d b (by rwa [e]) m⟩

private theorem all_profiles (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (F : Space n → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
          ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
               Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/area n) * ∫ y, g y)
    : (∫ y, F y) = 1 ∧ Continuous F ∧ ∀ v : Space n, ‖v‖ = 1 →
      let f := fun t : ℝ => F (exp t • v)
      ContDiff ℝ 1 f ∧ Tendsto f atBot (𝓝 1) ∧
      (∃ C > 0, Tendsto (fun t => exp ((n:ℝ)*(α/((n:ℝ)-α)+1)*t) * f t) atTop (𝓝 C)) ∧
      Tendsto (edgeB n α f) atTop (𝓝 1) ∧ IsProbabilityMeasure (outMeasure n f) ∧
      ∃ M : EdgeOperator n α f, edgeAction n α f M ∧ IsCompactOperator M ∧
        (∀ N : EdgeOperator n α f, edgeAction n α f N → N = M) ∧
        (0 < ‖M‖ → (M.singularValue 1 : ℝ) < ‖M‖) ∧
        (‖M‖ ≤ 1 → (M.singularValue 1 : ℝ)^2 < 1) := by
  have hn : 1 ≤ n := by exact_mod_cast (ha.trans (lt_min_iff.mp ho).2)
  have sol := solution_facts ha ho F z p a i eq
  obtain ⟨e,d⟩ := sol _ (standardPole_unit hn)
  have mass := (source_log_integral hn _).trans d.mass
  have c := d.continuous_source
  rw [e] at c mass
  refine ⟨mass,c,?_⟩
  intro v hv f
  have l : ProfileFacts n α f := (sol v hv).2
  obtain ⟨M,h,j⟩ := ProfileFacts.construct l
  let _ := ProfileFacts.prob l
  refine ⟨l.smooth,l.asymptotic.1,l.asymptotic.2,l.far,ProfileFacts.prob l,
    M,h,j,fun N r => action_unique r h,?_,fun u => (ProfileFacts.gap l h u).2.1⟩
  intro u
  have r := ProfileFacts.simple l h j u
  rw [ContinuousLinearMap.singularValue_zero] at r
  exact NNReal.coe_lt_coe.mpr r

set_option maxHeartbeats 2500000 in
/-- The subtracted equation forces unit mass and a positive leading
coefficient at infinity. The projected operator is uniquely determined
and compact. Only the last implication assumes radial stability. -/
theorem bare_endpoint_mass_identity (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
          let areaN := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
          ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
               Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, g y) :
    let areaN := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
    let lam := (n:ℝ)-α
    let q := α/lam
    let Ω := fun (a r s : ℝ) => s ^ (-((n:ℝ)-a)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-a)/2) *
        (ascPochhammer ℝ j).eval (1-a/2)) /
        ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial:ℝ)) * (r/s)^(2*j)
    let lag := fun (a b c z : ℝ) => if z = 0 then 0 else
      exp (-b * max z 0 - c * max (-z) 0) * Ω a (exp (-|z|)) 1
    let k := lag α lam 0
    let ρ := fun (f : ℝ → ℝ) t => exp ((n:ℝ)*t) * (areaN * f t)
    let B := fun (f : ℝ → ℝ) (t : ℝ) => ∫ z, k z * ρ f (t+z)
    let μ := fun f => (volume.withDensity (fun t => ENNReal.ofReal (ρ f t))).map Real.exp
    let η := fun f => (volume.withDensity (fun t => ENNReal.ofReal (B f t ^ (q+1)))).map Real.exp
    let Op := fun (f : ℝ → ℝ) => Lp ℝ 2 (η f) →L[ℝ] Lp ℝ 2 (μ f)
    let second := fun f (M : Op f) =>
      ⨅ R : {R : Op f // R.rank ≤ (↑(1:ℕ) : Cardinal)}, ‖M - R.val‖₊
    let A := fun f (r s : ℝ) => (if r < s then Ω α r s else Ω α s r) /
      (exp (-lam * log s) * B f (log s))
    let acts := fun f (M : Op f) =>
      (∀ w, (∫ r, M w r ∂μ f) = 0) ∧
      ∀ w : Lp ℝ 2 (η f), (∃ b C : ℝ, ∀ᵐ y ∂η f, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
        ∃ c : ℝ, M w =ᵐ[μ f] fun r =>
          √((n:ℝ)*(q+1)*q) * (∫ y, A f r y * w y ∂η f) - c
    let result := fun (f : ℝ → ℝ) =>
      ContDiff ℝ 1 f ∧ Tendsto f atBot (𝓝 1) ∧
      (∃ C > 0, Tendsto (fun t => exp ((n:ℝ)*(q+1)*t) * f t) atTop (𝓝 C)) ∧
      Tendsto (B f) atTop (𝓝 1) ∧ IsProbabilityMeasure (μ f) ∧
      ∃ M : Op f, acts f M ∧ IsCompactOperator M ∧
        (∀ N : Op f, acts f N → N = M) ∧
        (0 < ‖M‖ → (second f M : ℝ) < ‖M‖) ∧
        (‖M‖ ≤ 1 → (second f M : ℝ)^2 < 1)
    (∫ y, F y) = 1 ∧ Continuous F ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      result (fun t : ℝ => F (exp t • v)) := by
  exact all_profiles ha ho F z p a i eq

end Solution

/-! ## Finite Morse solutions and approximation of endpoint profiles -/

section Finite
open EdgeExtraction EdgeExtraction.SegmentProof
open private normalized_iff spectrum physical_of_extremal physical_spectrum
  from HlsLean.Foundations.SmallWeightAndStrip
open private unconditionalPath_radial_one from HlsLean.Foundations.UnconditionalPath

variable {α : ℝ}

private def RegularData (e : BareExponents n) (x : Pair) (u : ℝ) (T : Operator) :=
  normalized e x ∧ 0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧
    hasKernel T (Function.swap (kernel e x)) ∧ scaledThird e T < 1

private theorem regular_of_data {e : BareExponents n} {F G : Space n → ℝ}
    {x : Pair} {u : ℝ} {T : Operator} (h : dataAt e F G x u T) : RegularData e x u T :=
  ⟨h.1.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

private theorem same_kernel {K : ℝ → ℝ → ℝ} {T S : Operator}
    (h : hasKernel T K) (j : hasKernel S K) : T = S := by
  ext1 w
  apply Lp.ext
  filter_upwards [h w,j w] with t a b
  exact a.2.trans b.2.symm

/-- The open condition on the third singular value suffices to identify
the finite solution. Dilation supplies the second spectral value. -/
private theorem finite_morse {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {x : Pair} {T : Operator} (a : normalized e x)
    (k : hasKernel T (Function.swap (kernel e x))) (g : scaledThird e T < 1) :
    x ∈ (Unconditional.unconditionalPath e.toGlobal ho.le).morse 1 := by
  let P := Unconditional.unconditionalPath e.toGlobal ho.le
  have r := (normalized_iff h ho).mp a
  have sol : x ∈ P.sol 1 := by
    change x ∈ TailsAndChart.fiber (Unconditional.pathCylinder e.toGlobal (1 : Global.Segment).1)
    rw [← Unconditional.cylOfExponents_pathExponents,Unconditional.pathExponents_one]
    exact r
  obtain ⟨J,_⟩ := unconditionalPath_radial_one e.toGlobal ho.le sol
  have l := radialLaw_of_fiber e.toGlobal ho.le r (decreasing e.toGlobal h.1 h.2 x r)
  obtain ⟨S,s,_,_,t⟩ := spectrum h ho r
  have w : (T.singularValue 2 : ℝ)^2 = (P.radial 1 x).third := by
    rw [same_kernel k s]
    exact t.trans (same_spectrum (fiber_regular_and_energy e.toGlobal r).1 l J).2
  have v : P.pq 1 = e.P * e.Q := by
    change (Unconditional.pathExponents e.toGlobal 1).P *
      (Unconditional.pathExponents e.toGlobal 1).Q = _
    rw [Unconditional.pathExponents_one]
    rfl
  refine ⟨sol,(P.dilation 1 x sol).resolve_right (not_le.mpr ?_)⟩
  rw [v,← w]
  exact g

private theorem regular_unique {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {x y : Pair} {u v : ℝ} {T S : Operator}
    (a : RegularData e x u T) (b : RegularData e y v S) :
    x = y ∧ u = v ∧ T = S := by
  have r := finite_morse h ho a.1 a.2.2.2.1 a.2.2.2.2
  have s := finite_morse h ho b.1 b.2.2.2.1 b.2.2.2.2
  obtain ⟨z,m,_⟩ := (Unconditional.unconditional_global_hls_uniqueness e.toGlobal ho.le 1).2
  rw [m,mem_singleton_iff] at r s
  subst x y
  exact ⟨rfl,tendsto_nhds_unique a.2.2.1 b.2.2.1,same_kernel a.2.2.2.1 b.2.2.2.1⟩

private theorem regular_exists (ho : α < 2) {e : BareExponents n} (a : e.α = α)
    (h : IsUnweightedSymmetric e) {F G : Space n → ℝ} (o : IsBareExtremal e F G) :
    ∃ (x : Pair) (u : ℝ) (T : Operator), dataAt e F G x u T ∧
      scaledThird e T ≤ sSup (Set.range (Extremizer.value (n := n) (α := α))) := by
  obtain ⟨y,c,r⟩ := physical_of_extremal a h ho o
  obtain ⟨T,t,b,m,g⟩ := physical_spectrum ho y c h
  let p := (y.extremizer ho).point ho
  let z := p.params.cylinder p.rows
  have eq : z.a = e.a := by
    change y.E.a - y.E.β = _
    rw [c,BareExponents.toGlobal_β,h.1,sub_zero]
    rfl
  refine ⟨y.x,z.U,T,⟨r,z.pU,?_,t,m,g⟩,?_⟩
  · have d := z.origin
    rw [eq] at d
    exact d
  · rw [b]
    apply le_csSup _ (mem_range_self (y.extremizer ho))
    exact ⟨1,by rintro _ ⟨d,rfl⟩; exact (d.point ho).gap.le⟩

private theorem all_finite (ho : α < 2) :
    ∃ b < (1:ℝ), ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      ∀ F G : Space n → ℝ, IsBareExtremal e F G →
      ∃ (x : Pair) (u : ℝ) (T : Operator), dataAt e F G x u T ∧ scaledThird e T ≤ b ∧
        ∀ (y : Pair) v S, RegularData e y v S → x = y ∧ u = v ∧ T = S := by
  refine ⟨_,uniform_extremizer_gap n α ho,?_⟩
  intro e a h F G o
  obtain ⟨x,u,T,d,c⟩ := regular_exists ho a h o
  exact ⟨x,u,T,d,c,fun _ _ _ l => regular_unique h (a.trans_lt ho) (regular_of_data d) l⟩

/-- Persistence only tests one point at a time. The finite pair may
depend on the point and the tolerance. No spectral limit is prescribed. -/
private def Persists (E : ℕ → BareExponents n) (f : ℝ → ℝ) : Prop :=
  ∀ y : Space n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∃ (x : Pair) (u : ℝ) (T : Operator), RegularData (E i) x u T ∧
      dist (rescaledSource (E i) x u y) (source n f y) < ε

private theorem persistence_iff {E : ℕ → BareExponents n}
    (h : ∀ i, IsUnweightedSymmetric (E i)) (ho : ∀ i, (E i).α < 2)
    {x : ℕ → Pair} {u : ℕ → ℝ} {T : ℕ → Operator}
    (d : ∀ i, RegularData (E i) (x i) (u i) (T i)) (f : ℝ → ℝ) :
    Persists E f ↔ ∀ y : Space n,
      Tendsto (fun i => rescaledSource (E i) (x i) (u i) y) atTop (𝓝 (source n f y)) := by
  constructor
  · intro r y
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [r y ε p] with i b
    obtain ⟨z,v,S,m,k⟩ := b
    obtain ⟨e,w,_⟩ := regular_unique (h i) (ho i) (d i) m
    rw [e,w]
    exact k
  · intro r y ε p
    filter_upwards [Metric.tendsto_nhds.mp (r y) ε p] with i b
    exact ⟨x i,u i,T i,d i,b⟩

private theorem source_inj (hn : 1 ≤ n) {f k : ℝ → ℝ} (e : source n f = source n k) :
    f = k := by
  funext t
  have a := congrFun e (exp t • SecantSpectrum.standardPole n)
  simpa only [source,atRadius,norm_smul,SecantSpectrum.standardPole_unit hn,
    Real.norm_of_nonneg (exp_pos _).le,mul_one,ite_eq_right (exp_pos _).ne',log_exp] using a

end Finite

/-! ## Comparison of two solutions of the limiting equation -/

namespace Comparison
open EdgeExtraction

open LeftEdge
open private rev_prod from HlsLean.Foundations.LeftEdgeGap

variable {q p : ℝ} {k : ℝ → ℝ} {r s : ℝ → ℝ}

private def potential (k r : ℝ → ℝ) := revConv k r
private def power (q : ℝ) (k r : ℝ → ℝ) := fun t => potential k r t ^ q
private def response (k u : ℝ → ℝ) := fun t => -prim u t + conv (LeftEdge.residual k) u t

/-- Logarithmic source density. The additive constant in the equation
allows arbitrary translations on the line. -/
private structure State (n : ℕ) (q p : ℝ) (k r : ℝ → ℝ) : Prop where
  error : Integrable (LeftEdge.residual k)
  measurable : Measurable (LeftEdge.residual k)
  nn : ∀ z, 0 ≤ k z
  positive : ∀ t, 0 < r t
  continuous : Continuous r
  mass : (∫ t, r t) = 1
  bound : ∃ A, ∀ t, ‖r t‖ ≤ A
  posB : ∀ t, 0 < potential k r t
  contB : Continuous (potential k r)
  cap : ∃ A, ∀ t, ‖power q k r t‖ ≤ A
  low : ∀ t, IntegrableOn (power q k r) (Iio t)
  high : ∀ t, IntegrableOn (fun t => power q k r t - 1) (Ici t)
  equation : ∃ b, ∀ t, log (r t) = b + (n:ℝ)*t + p * response k (power q k r) t

variable {α : ℝ} {f : ℝ → ℝ}

open private lag_nonneg from HlsLean.Foundations.EdgeExtraction

private theorem state (d : ProfileFacts n α f) :
    let q := α/((n:ℝ)-α)
    State n q ((n:ℝ)*(q+1)) (edgeLag n α) (edgeRho n f) := by
  intro q
  obtain ⟨δ,u,C,c,b⟩ := d.right_decay
  obtain ⟨A,_,v,_⟩ := d.bounds
  refine ⟨d.err,(series_error d.order d.subcrit d.pl).2,lag_nonneg d.order d.subcrit _ _,
    d.pr,d.cr,d.mass,⟨C,fun t => ?_⟩,d.posB,d.contB,⟨A^q,fun t => ?_⟩,d.prim,?_,
    ⟨log (area n),fun t => ?_⟩⟩
  · rw [Real.norm_of_nonneg (d.pr t).le]
    exact (b t).trans (mul_le_of_le_one_right c.le (EdgeExtraction.shape_le d.pn.le u.le _))
  · change ‖edgeB n α f t ^ q‖ ≤ _
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (d.posB t) _).le]
    exact rpow_le_rpow (d.posB t).le (v t) d.pq.le
  · intro t
    have h : Continuous (fun t => edgeB n α f t ^ q - 1) :=
      ((Real.continuous_rpow_const d.pq.le).comp d.contB).sub continuous_const
    exact (h.locallyIntegrable.locallyIntegrableOn (Ici t)).integrableOn_of_isBigO_atTop
      (Asymptotics.isBigO_refl _ _) ⟨Ioi 0,Ioi_mem_atTop _,ProfileFacts.power_tail d q⟩
  · have w := area_pos d.dim
    rw [edgeRho,log_mul (exp_pos _).ne' (mul_pos w (d.pos t)).ne',log_exp,
      log_mul w.ne' (d.pos t).ne',d.logEq t]
    change _ = log (area n) + (n:ℝ)*t + (n:ℝ)*(q+1)*response (edgeLag n α)
      (power q (edgeLag n α) (edgeRho n f)) t
    rw [← add_assoc,add_comm ((n:ℝ)*t)]
    rfl

private def slide (r : ℝ → ℝ) (h : ℝ) := fun t => r (h+t)

private theorem potential_slide (k r : ℝ → ℝ) (h t : ℝ) :
    potential k (slide r h) t = potential k r (h+t) := by
  simp only [potential,revConv,slide,add_assoc]

private theorem power_slide (k r : ℝ → ℝ) (q h t : ℝ) :
    power q k (slide r h) t = power q k r (h+t) := by rw [power,potential_slide]; rfl

private theorem prim_slide (u : ℝ → ℝ) (h t : ℝ) :
    prim (slide u h) t = prim u (h+t) := by
  rw [prim,prim,← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Iio,
    ← integral_add_left_eq_self ((Iio (h+t)).indicator u) h]
  simp only [slide,Set.indicator,mem_Iio,add_lt_add_iff_left]

private theorem State.slide (a : State n q p k r) (h : ℝ) :
    State n q p k (Comparison.slide r h) := by
  obtain ⟨A,b⟩ := a.bound
  obtain ⟨D,w⟩ := a.cap
  obtain ⟨L,e⟩ := a.equation
  have eq : power q k (Comparison.slide r h) = Comparison.slide (power q k r) h :=
    funext (power_slide _ _ _ _)
  refine ⟨a.error,a.measurable,a.nn,fun t => a.positive _,a.continuous.comp
    (continuous_const.add continuous_id), (integral_add_left_eq_self r h).trans a.mass,
    ⟨A,fun t => b _⟩,fun t => by rw [potential_slide]; exact a.posB _,?_,
    ⟨D,fun t => by rw [power_slide];exact w _⟩,?_,?_,⟨L+n*h,?_⟩⟩
  · simp_rw [show potential k (Comparison.slide r h) = _ from funext (potential_slide k r h)]
    exact a.contB.comp (continuous_const.add continuous_id)
  · intro t
    rw [eq,← integrable_indicator_iff measurableSet_Iio]
    have j := ((a.low (h+t)).integrable_indicator measurableSet_Iio).comp_add_left h
    simpa only [Comparison.slide,Set.indicator,mem_Iio,add_lt_add_iff_left] using! j
  · intro t
    rw [eq,← integrable_indicator_iff measurableSet_Ici]
    have j := ((a.high (h+t)).integrable_indicator measurableSet_Ici).comp_add_left h
    simpa only [Comparison.slide,Set.indicator,mem_Ici,add_le_add_iff_left] using! j
  · intro t
    rw [eq,show Comparison.slide r h t = r (h+t) from rfl,e,response,response,prim_slide]
    simp only [conv,Comparison.slide,add_sub_assoc]
    ring

private theorem State.int (a : State n q p k r) : Integrable r :=
  Integrable.of_integral_ne_zero (a.mass.trans_ne one_ne_zero)

private theorem State.column (a : State n q p k r) (t) : Integrable (fun z => k z * r (t+z)) :=
  Integrable.of_integral_ne_zero (a.posB t).ne'

private theorem State.pow_cont (a : State n q p k r) : Continuous (power q k r) :=
  a.contB.rpow_const fun t => .inl (a.posB t).ne'

private theorem State.diff (a : State n q p k r) (b : State n q p k s) :
    Integrable (power q k r - power q k s) := by
  have j := (a.high 0).sub (b.high 0)
  rw [show ((fun t => power q k r t - 1) - (fun t => power q k s t - 1)) =
    (power q k r - power q k s) from funext fun t => sub_sub_sub_cancel_right _ _ _] at j
  simpa only [Iio_union_Ici,integrableOn_univ] using ((a.low 0).sub (b.low 0)).union j

private theorem State.action (a : State n q p k r) (t) :
    Integrable (fun z => LeftEdge.residual k z * power q k r (t-z)) := by
  obtain ⟨C,c⟩ := a.cap
  exact a.error.mul_bdd (a.pow_cont.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => c _)

private theorem State.secant (a : State n q p k r) (b : State n q p k s) :
    ∃ A, ∀ t, log (r t) - log (s t) =
      A + p * response k (power q k r - power q k s) t := by
  obtain ⟨A,e⟩ := a.equation
  obtain ⟨D,g⟩ := b.equation
  refine ⟨A-D,fun t => ?_⟩
  rw [e,g]
  simp only [response,prim,conv,Pi.sub_apply,mul_sub,
    integral_sub (a.low _) (b.low _),integral_sub (a.action _) (b.action _)]
  ring

open private prim_bound prim_cont from HlsLean.Foundations.LeftEdgeGap

variable {u v : ℝ → ℝ}

private theorem prim_parts (iu : Integrable u) (iv : Integrable v) (z : (∫ t, u t) = 0) :
    (∫ t, u t * prim v t) = -(∫ t, prim u t * v t) := by
  let A : Set (ℝ × ℝ) := {w | w.2 < w.1}
  have m : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have h : Integrable (Function.uncurry fun t s => if s < t then u t * v s else 0)
      (volume.prod volume) := (iu.mul_prod iv).indicator m
  have l (t : ℝ) : u t * prim v t = ∫ s, if s < t then u t * v s else 0 := by
    rw [prim,← integral_const_mul,← integral_indicator measurableSet_Iio]
    rfl
  have a (s : ℝ) : (∫ t in Ioi s, u t) = - prim u s := by
    have e : prim u s + (∫ t in Ioi s, u t) = 0 := by
      rw [prim,← integral_Iic_eq_integral_Iio,← setIntegral_union (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi iu.integrableOn iu.integrableOn,Iic_union_Ioi,setIntegral_univ,z]
    linarith
  simp_rw [l]
  rw [integral_integral_swap h,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change (∫ t, (Ioi s).indicator (fun t => u t * v s) t) = -(prim u s * v s)
  rw [integral_indicator measurableSet_Ioi,integral_mul_const,a,neg_mul]

private theorem pairing {L M : ℝ} (err : Integrable (LeftEdge.residual k))
    (mg : Measurable (LeftEdge.residual k))
    (iu : Integrable u) (mu : Measurable u) (bu : ∀ t, ‖u t‖ ≤ L)
    (iv : Integrable v) (mv : Measurable v) (bv : ∀ t, ‖v t‖ ≤ M)
    (z : (∫ t, u t) = 0) :
    Integrable (fun t => potential k u t * v t) ∧
    Integrable (fun t => u t * response k v t) ∧
    (∫ t, u t * response k v t) = ∫ t, potential k u t * v t := by
  let g := LeftEdge.residual k
  have e (t) : potential k u t = prim u t + revConv g u t :=
    (EdgeExtraction.reverse_split k err iu mu bu t).2
  have j : Integrable (revConv g u) := (rev_prod err mg iu mu).integral_prod_left
  have ip : Integrable (fun t => prim u t * v t) :=
    (iv.mul_bdd (prim_cont iu).measurable.aestronglyMeasurable
      (ae_of_all _ (prim_bound iu))).congr (ae_of_all _ fun _ => mul_comm _ _)
  have ic : Integrable (fun t => revConv g u t * v t) :=
    j.mul_bdd mv.aestronglyMeasurable (ae_of_all _ bv)
  have iq : Integrable (fun t => u t * prim v t) :=
    iu.mul_bdd (prim_cont iv).measurable.aestronglyMeasurable (ae_of_all _ (prim_bound iv))
  have id : Integrable (fun t => u t * conv g v t) := by
    have h := (iu.mul_prod err).mul_bdd
      (mv.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun w => bv (w.1-w.2))
    refine h.integral_prod_left.congr (ae_of_all _ fun t => ?_)
    dsimp only [conv]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
  simp only [e,add_mul,response,mul_add,mul_neg]
  refine ⟨ip.add ic,iq.neg.add id,?_⟩
  erw [integral_add iq.neg id,integral_add ip ic]
  simp only [Pi.neg_apply,integral_neg,prim_parts iu iv z,neg_neg]
  exact congrArg (_ + ·) (reverse_pairing err mg iu mu mv bv).symm

private def energy (q : ℝ) (k r s : ℝ → ℝ) :=
  ∫ t, (potential k r t - potential k s t) * (power q k r t - power q k s t)

private theorem State.zero (a : State n q p k r) (b : State n q p k s) :
    (∫ t, (r t - s t)) = 0 := by rw [integral_sub a.int b.int,a.mass,b.mass,sub_self]

private theorem sub_bound {u v : ℝ → ℝ} (a : ∃ L, ∀ t, ‖u t‖ ≤ L) (b : ∃ M, ∀ t, ‖v t‖ ≤ M) :
    ∃ C, ∀ t, ‖(u-v) t‖ ≤ C := by
  obtain ⟨L,l⟩ := a
  obtain ⟨M,m⟩ := b
  exact ⟨L+M,fun t => (norm_sub_le _ _).trans (add_le_add (l t) (m t))⟩

private theorem State.compare (a : State n q p k r) (b : State n q p k s) :
    Integrable (fun t => (potential k r t - potential k s t) * (power q k r t - power q k s t)) ∧
    Integrable (fun t => (r t - s t) * (log (r t) - log (s t))) ∧
    (∫ t, (r t - s t) * (log (r t) - log (s t))) = p * energy q k r s ∧
    (∫ t, (r t - s t) * response k (power q k r - power q k s) t) = energy q k r s ∧
    Integrable (fun t => (r t - s t) * response k (power q k r - power q k s) t) := by
  obtain ⟨L,l⟩ := sub_bound a.bound b.bound
  obtain ⟨M,m⟩ := sub_bound a.cap b.cap
  obtain ⟨e,i,j⟩ := pairing a.error a.measurable (a.int.sub b.int)
    (a.continuous.sub b.continuous).measurable l (a.diff b)
    (a.pow_cont.sub b.pow_cont).measurable m (a.zero b)
  have d (t) : potential k (r-s) t = potential k r t - potential k s t := by
    simp only [potential,revConv,Pi.sub_apply,mul_sub,integral_sub (a.column _) (b.column _)]
  simp only [d,Pi.sub_apply] at e j
  refine ⟨e,?_,?_,j,i⟩
  all_goals
    obtain ⟨A,h⟩ := a.secant b
    have w (t) : (r t - s t) * (log (r t) - log (s t)) =
        (r t-s t)*A + ((r t-s t)*response k (power q k r - power q k s) t)*p := by
      rw [h];ring
    simp_rw [w]
  · exact ((a.int.sub b.int).mul_const A).add (i.mul_const p)
  · erw [integral_add ((a.int.sub b.int).mul_const A) (i.mul_const p)]
    simp only [Pi.sub_apply,integral_mul_const,a.zero b,zero_mul,zero_add,j,energy,mul_comm p]

end Comparison

namespace Comparison
open LeftEdge
variable {p q : ℝ} {k r s R : ℝ → ℝ}

/-- Pointwise comparison in the probability and potential coordinates. -/
private structure Window (q K l h : ℝ) : Prop where
  pos : 0 < l
  left : l < 1
  right : 1 < h
  cap : h ≤ K
  slope : ∀ z ∈ Icc l h, z ^ (q-1) ≤ K

variable {K l h : ℝ}

private theorem window_exists (q : ℝ) (hk : 1 < K) : ∃ l h, Window q K l h := by
  have c : ContinuousAt (fun x : ℝ => x ^ (q-1)) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).continuousAt
  have e : ∀ᶠ x : ℝ in 𝓝 1, x ^ (q-1) < K :=
    c.eventually (gt_mem_nhds (by simpa using hk))
  obtain ⟨u,v,⟨i,j⟩,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds zero_lt_one hk) e)
  obtain ⟨l,c,a⟩ := exists_between i
  obtain ⟨h,b,d⟩ := exists_between j
  have w := (Icc_subset_Ioo c d).trans r
  have x := (w (left_mem_Icc.mpr (a.trans b).le)).1.1
  have y := (w (right_mem_Icc.mpr (a.trans b).le)).1.2
  exact ⟨l,h,x,a,b,y.le,fun z hz => ((w hz).2 : z ^ (q-1) < K).le⟩

private def Close (l h : ℝ) (R r : ℝ → ℝ) := ∀ t, l * R t ≤ r t ∧ r t ≤ h * R t

private theorem State.close_B (a : State n q p k r) (d : State n q p k R) (e : Close l h R r) :
    Close l h (potential k R) (potential k r) := by
  intro t
  unfold potential revConv
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono ((d.column t).const_mul l) (a.column t)
    intro z
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e _).1 (a.nn _)
  · apply integral_mono (a.column t) ((d.column t).const_mul h)
    intro z
    dsimp only
    rw [mul_left_comm h]
    exact mul_le_mul_of_nonneg_left (e _).2 (a.nn _)

private theorem entropy_bound {x y z : ℝ} (a : 0 < x) (b : 0 < y) (c : 0 < z)
    (hx : x ≤ K*z) (hy : y ≤ K*z) :
    ((x-y) / √z)^2 ≤ K * ((x-y)*(log x - log y)) := by
  wlog u : y ≤ x generalizing x y
  · have i := this b a hy hx (le_of_not_ge u)
    rw [← neg_sub y x,← neg_sub (log y) (log x),neg_div,neg_sq,neg_mul_neg]
    exact i
  have v := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at v
  have e : x-y ≤ x*(log x - log y) := by
    have j := (le_div_iff₀ a).mp (show log y - log x + 1 ≤ y/x by linarith)
    linarith
  have j := e.trans (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (log_le_log b u)))
  rw [div_pow,Real.sq_sqrt c.le,div_le_iff₀ c]
  nlinarith only [mul_le_mul_of_nonneg_left j (sub_nonneg.mpr u)]

private theorem Window.power_bound (w : Window q K l h) (qp : 0 < q)
    {x y z : ℝ} (c : 0 < z) (hx : l*z ≤ x ∧ x ≤ h*z) (hy : l*z ≤ y ∧ y ≤ h*z) :
    ((x^q - y^q) / z ^ ((q-1)/2))^2 ≤ K*q * ((x-y)*(x^q-y^q)) := by
  wlog u : y < x generalizing x y
  · rcases (le_of_not_gt u).eq_or_lt with rfl|g
    · simp
    have i := this hy hx g
    rw [← neg_sub y x,← neg_sub (y^q) (x^q),neg_div,neg_sq,neg_mul_neg]
    exact i
  have b := (mul_pos w.pos c).trans_le hy.1
  have cc := (Real.continuous_rpow_const qp.le).continuousOn (s := Icc y x)
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
    (fun x => q * x ^ (q-1)) u cc
    (fun t ht => hasDerivAt_rpow_const (Or.inl (b.trans ht.1).ne'))
  have lim := w.slope (a/z) ⟨(le_div_iff₀ c).mpr (hy.1.trans ha.1.le),
    (div_le_iff₀ c).mpr (ha.2.le.trans hx.2)⟩
  rw [Real.div_rpow (b.trans ha.1).le c.le,div_le_iff₀ (rpow_pos_of_pos c _)] at lim
  have f := (div_le_iff₀ (sub_pos.mpr u)).mp
    (ea.symm.trans_le (mul_le_mul_of_nonneg_left lim qp.le))
  have g := mul_le_mul_of_nonneg_right f
    (sub_nonneg.mpr (Real.rpow_le_rpow b.le u.le qp.le))
  rw [div_pow,← rpow_mul_natCast c.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
    div_le_iff₀ (rpow_pos_of_pos c _)]
  nlinarith only [g]

private def testX (R r s : ℝ → ℝ) := fun t => (r t - s t) / √(R t)
private def weight (q : ℝ) (k R : ℝ → ℝ) := fun t => potential k R t ^ ((q-1)/2)
private def testY (q : ℝ) (k R r s : ℝ → ℝ) :=
  fun t => (power q k r t - power q k s t) / weight q k R t

open private line_bound from HlsLean.Foundations.LeftEdgeGap

private theorem tests (a : State n q p k r) (b : State n q p k s) (d : State n q p k R)
    (qp : 0 < q) (w : Window q K l h) (e : Close l h R r) (g : Close l h R s) :
    ∃ X Y : Line, X =ᵐ[volume] testX R r s ∧ Y =ᵐ[volume] testY q k R r s ∧
      ‖X‖^2 ≤ K * (p * energy q k r s) ∧ ‖Y‖^2 ≤ (K*q) * energy q k r s := by
  obtain ⟨i,j,m,_⟩ := a.compare b
  have mx : Continuous (testX R r s) := (a.continuous.sub b.continuous).div d.continuous.sqrt
    (fun t => (sqrt_pos.mpr (d.positive t)).ne')
  have my : Continuous (testY q k R r s) := (a.pow_cont.sub b.pow_cont).div
    (d.contB.rpow_const (fun t => Or.inl (d.posB t).ne')) (fun t => (rpow_pos_of_pos (d.posB t) _).ne')
  obtain ⟨X,hx,xx⟩ := line_bound mx.aestronglyMeasurable (j.const_mul K)
    (ae_of_all _ fun t => entropy_bound (a.positive t) (b.positive t) (d.positive t)
      ((e t).2.trans (mul_le_mul_of_nonneg_right w.cap (d.positive t).le))
      ((g t).2.trans (mul_le_mul_of_nonneg_right w.cap (d.positive t).le)))
  obtain ⟨Y,hy,yy⟩ := line_bound my.aestronglyMeasurable (i.const_mul (K*q))
    (ae_of_all _ fun t => w.power_bound qp (d.posB t) (a.close_B d e t) (b.close_B d g t))
  rw [integral_const_mul,m] at xx
  rw [integral_const_mul] at yy
  exact ⟨X,Y,hx,hy,xx,yy⟩

private def Bdd (r : ℝ → ℝ) := ∃ A : ℝ, ∀ t, ‖r t‖ ≤ A

variable {T : Op} {U X Y : Line}

private def kernel (q : ℝ) (k R : ℝ → ℝ) :=
  projected k (fun t => √(R t)) (weight q k R)

/-- Removing the step at the input changes the result by a multiple
of the square root of the density. -/
private theorem test_row {v : ℝ → ℝ} (d : State n q p k R)
    (act : Riesz.Represents T (kernel q k R)) (iv : Integrable v) (mv : Measurable v) (bv : Bdd v)
    (hy : Y =ᵐ[volume] fun t => v t / weight q k R t) :
    ∃ C, ∀ᵐ t, T Y t = √(R t) * (response k v t + C) := by
  obtain ⟨L,l⟩ := bv
  refine ⟨∫ z, (Iic (0:ℝ)).indicator v z,?_⟩
  filter_upwards [act Y] with t ht
  rw [mul_add,← sub_eq_iff_eq_add,ht.2,← integral_const_mul]
  rw [← integral_sub ht.1 ((iv.indicator measurableSet_Iic).const_mul (√(R t)))]
  rw [show response k v t = _ from
    (subtracted_line d.error mv l t iv.integrableOn).symm,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hy] with z hz
  have nz : weight q k R z ≠ 0 := (rpow_pos_of_pos (d.posB z) _).ne'
  dsimp only [kernel,projected]
  rw [hz]
  by_cases h : 0 < z
  · rw [ite_eq_left h,indicator_of_notMem (notMem_Iic.mpr h)]
    field_simp
    ring
  · rw [ite_eq_right h,indicator_of_mem (mem_Iic.mpr (le_of_not_gt h))]
    field_simp
    ring

private theorem tested (a : State n q p k r) (b : State n q p k s) (d : State n q p k R)
    (act : Riesz.Represents T (kernel q k R)) (root : U =ᵐ[volume] fun t => √(R t))
    (hx : X =ᵐ[volume] testX R r s) (hy : Y =ᵐ[volume] testY q k R r s) (c : ℝ) :
    ⟪X,projectedOp c U T Y⟫ = c * energy q k r s := by
  have e : ⟪X,U⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def,← a.zero b]
    refine integral_congr_ae ?_
    filter_upwards [hx,root] with t ht hu
    rw [Real.inner_apply,ht,hu,testX]
    exact div_mul_cancel₀ _ (sqrt_pos.mpr (d.positive t)).ne'
  obtain ⟨C,h⟩ := test_row d act (a.diff b) (a.pow_cont.sub b.pow_cont).measurable
    (sub_bound a.cap b.cap) hy
  have w : ⟪X,T Y⟫ = energy q k r s := by
    obtain ⟨_,_,_,j,i⟩ := a.compare b
    have l : Integrable (fun t => (r t-s t)*C) := (a.int.sub b.int).mul_const C
    rw [MeasureTheory.L2.inner_def,← j]
    have e' : (∫ t, (r t-s t)*C) = 0 := by rw [integral_mul_const,a.zero b,zero_mul]
    conv_rhs =>
      rw [← add_zero (∫ t, _),← e',← integral_add i l]
    · refine integral_congr_ae ?_
      filter_upwards [hx,h] with t ht hu
      rw [Real.inner_apply,ht,hu,testX,← mul_assoc,div_mul_cancel₀ _
        (sqrt_pos.mpr (d.positive t)).ne',mul_add]

  change ⟪X,c • (T Y - (‖U‖^2)⁻¹ • (⟪U,T Y⟫ • U))⟫ = _
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    e,mul_zero,mul_zero,sub_zero,w]

/-- A single direction suffices for an upper estimate on the orthogonal complement.
This only uses the approximation-number definition. -/
private theorem gap_vector (L : Op) (sv : (L.singularValue 1 : ℝ) < 1) :
    ∃ (W : Line) (d K : ℝ), 0 ≤ d ∧ 1 < K ∧ d*K < 1 ∧
      ∀ X Y : Line, ⟪X,W⟫ = 0 → ⟪X,L Y⟫ ≤ d * (‖X‖*‖Y‖) := by
  have e : ∃ D : Op, D.rank ≤ 1 ∧ ‖L-D‖ < 1 := by
    by_contra! bad
    have h : (1 : ℝ≥0) ≤ L.singularValue 1 := by
      apply le_ciInf
      rintro ⟨D,m⟩
      change (1 : ℝ≥0) ≤ ‖L-D‖₊
      exact NNReal.coe_le_coe.mp (bad D (by simpa using m))
    exact sv.not_ge (NNReal.coe_le_coe.mpr h)
  obtain ⟨D,m,h⟩ := e
  change Module.rank ℝ (LinearMap.range D.toLinearMap) ≤ 1 at m
  obtain ⟨W,w⟩ := rank_le_one_iff.mp m
  have t : ∀ᶠ x : ℝ in 𝓝[>] 1, ‖L-D‖*x < 1 :=
    ((continuous_const.mul continuous_id).continuousWithinAt (x := (1:ℝ)) (s := Ioi 1)).eventually
      (gt_mem_nhds (by simpa using h))
  obtain ⟨K,k,l⟩ := (t.and self_mem_nhdsWithin).exists
  refine ⟨W,‖L-D‖,K,norm_nonneg _,l,k,fun X Y j => ?_⟩
  obtain ⟨r,hr⟩ := w ⟨D Y,Y,rfl⟩
  have z : r • (W : Line) = D Y := congrArg Subtype.val hr
  have f : ⟪X,(L-D) Y⟫ = ⟪X,L Y⟫ := by
    rw [sub_apply,inner_sub_right,← z,real_inner_smul_right,j,mul_zero,sub_zero]
  rw [← f,mul_left_comm]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((L-D).le_opNorm Y) (norm_nonneg _)))

private theorem force_zero {x y d E : ℝ} (a : 0 < p) (b : 0 < q) (c : 1 < K) (g : 0 ≤ d)
    (l : d*K < 1) (x2 : x^2 ≤ K * (p * E)) (y2 : y^2 ≤ K*q * E)
    (u : √(p*q) * E ≤ d * (x*y)) : x = 0 := by
  have k : 0 < K := zero_lt_one.trans c
  have nn : 0 ≤ E := by
    by_contra! h
    exact (sq_nonneg _).not_gt (x2.trans_lt (mul_neg_of_pos_of_neg k (mul_neg_of_pos_of_neg a h)))
  rcases nn.eq_or_lt with e|e
  · rw [← e,mul_zero,mul_zero] at x2
    nlinarith
  have m : x*y ≤ K*(√(p*q)*E) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (mul_pos a b).le]
    exact (mul_le_mul x2 y2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact False.elim ((u.trans (mul_le_mul_of_nonneg_left m g)).not_gt
    (by rw [← mul_assoc];exact mul_lt_of_lt_one_left (by positivity) l))

private def probe (R : ℝ → ℝ) (W : Line) (r : ℝ → ℝ) :=
  ∫ t, (√(R t) * W t) * (r t / R t)

private theorem majorant (d : State n q p k R) (W : Line) :
    Integrable (fun t => √(R t) * W t) := by
  have m := (memLp_two_iff_integrable_sq d.continuous.sqrt.aestronglyMeasurable).mpr
    (show Integrable (fun t => √(R t) ^ 2) from
      d.int.congr (ae_of_all _ fun t => (Real.sq_sqrt (d.positive t).le).symm))
  exact m.integrable_mul (Lp.memLp W)

private theorem probe_int (a : State n q p k r) (d : State n q p k R)
    (e : Close l h R r) (W : Line) :
    Integrable (fun t => (√(R t) * W t) * (r t / R t)) := by
  apply (majorant d W).mul_bdd (a.continuous.measurable.div
    d.continuous.measurable).aestronglyMeasurable (c := h)
  filter_upwards with t
  rw [Pi.div_apply,Real.norm_of_nonneg (div_pos (a.positive t) (d.positive t)).le,div_le_iff₀ (d.positive t)]
  exact (e t).2

private theorem probe_sub (a : State n q p k r) (b : State n q p k s) (d : State n q p k R)
    (e : Close l h R r) (g : Close l h R s) (W : Line) (hx : X =ᵐ[volume] testX R r s) :
    ⟪X,W⟫ = probe R W r - probe R W s := by
  rw [MeasureTheory.L2.inner_def,probe,probe,← integral_sub (probe_int a d e _) (probe_int b d g _)]
  refine integral_congr_ae ?_
  filter_upwards [hx] with t i
  rw [Real.inner_apply,i,testX]
  have v := d.positive t
  have z := sqrt_pos.mpr v
  field_simp
  rw [Real.sq_sqrt v.le]
  ring

private theorem injective_nearby (d : State n q p k R) (pp : 0 < p) (qp : 0 < q)
    (act : Riesz.Represents T (kernel q k R)) (root : U =ᵐ[volume] fun t => √(R t))
    (sv : ((projectedOp (√(p*q)) U T).singularValue 1 : ℝ) < 1) :
    ∃ (l h : ℝ) (W : Line), l < 1 ∧ 1 < h ∧
      ∀ r s, State n q p k r → State n q p k s → Close l h R r → Close l h R s →
        probe R W r = probe R W s → r = s := by
  obtain ⟨W,m,K,nn,hk,ll,gap⟩ := gap_vector _ sv
  obtain ⟨l,h,w⟩ := window_exists q hk
  refine ⟨l,h,W,w.left,w.right,fun r s a b e g j => ?_⟩
  obtain ⟨X,Y,x,y,u,v⟩ := tests a b d qp w e g
  have z := gap X Y ((probe_sub a b d e g W x).trans (sub_eq_zero.mpr j))
  rw [tested a b d act root x y] at z
  have hX : X = 0 := norm_eq_zero.mp (force_zero pp qp hk nn ll u v z)
  apply (Continuous.ae_eq_iff_eq volume a.continuous b.continuous).mp
  rw [hX] at x
  filter_upwards [x,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht hi
  rw [hi,testX] at ht
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right
    (sqrt_pos.mpr (d.positive t)).ne')

end Comparison

namespace ProfileFacts
open EdgeExtraction LeftEdge Compactness
variable {α : ℝ} {f : ℝ → ℝ} (d : ProfileFacts n α f)
include d

/-- Uniform control of small translations follows from the two affine asymptotes. -/
private theorem uniform_log : UniformContinuous (fun t => log (edgeRho n f t)) := by
  let p := (n:ℝ)*(α/((n:ℝ)-α)+1)
  obtain ⟨v,c,pc,w⟩ := ProfileFacts.asymptotic d
  let ramp := fun t : ℝ => min (max t 0) 1
  let g := fun t : ℝ => (log (f t) + p * max t 0) - log c * ramp t
  have conv : Tendsto g (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    constructor
    · have b := v.log one_ne_zero
      rw [log_one] at b
      refine b.congr' ?_
      filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
      simp [g,ramp,max_eq_right ht]
    · have b := (w.log pc.ne').sub_const (log c)
      rw [sub_self] at b
      refine b.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      dsimp only [g,ramp]
      rw [max_eq_left (zero_le_one.trans ht),min_eq_right ht,mul_one,
        log_mul (exp_pos _).ne' (d.pos _).ne',log_exp,add_comm]
  have cg : Continuous g := by
    have cf := d.smooth.continuous.log (fun t => (d.pos t).ne')
    unfold g ramp
    fun_prop
  have ug := cg.uniformContinuous_of_tendsto_cocompact conv
  have um : UniformContinuous (fun t : ℝ => max t 0) := by
    refine Metric.uniformContinuous_iff.mpr (fun ε he => ⟨ε,he,fun x y xy => ?_⟩)
    simp only [Real.dist_eq] at *
    exact (abs_max_sub_max_le_abs _ _ _).trans_lt xy
  have ur : UniformContinuous ramp := by
    refine Metric.uniformContinuous_iff.mpr (fun ε he => ⟨ε,he,fun x y xy => ?_⟩)
    rw [Real.dist_eq] at xy ⊢
    refine (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt ?_ ?_)
    · exact (abs_max_sub_max_le_abs _ _ _).trans_lt xy
    · simpa
  have eq : (fun t => log (edgeRho n f t)) =
      fun t => ((g t + log c * ramp t) - p * max t 0) + ((n:ℝ)*t + log (area n)) := by
    funext t
    rw [edgeRho,log_mul (exp_pos _).ne' (mul_pos (area_pos d.dim) (d.pos t)).ne',log_exp,
      log_mul (area_pos d.dim).ne' (d.pos t).ne']
    unfold g
    ring
  rw [eq]
  exact ((ug.add (ur.const_mul' _)).sub (um.const_mul' _)).add
    ((uniformContinuous_id.const_mul' _).add uniformContinuous_const)

omit d in
private theorem translate_limit {g : ℝ → ℝ} (a : ProfileFacts n α g) (x : ℝ) :
    Tendsto (fun t => Comparison.slide (edgeRho n g) x t /
      (exp ((n:ℝ)*t) * area n)) atBot (𝓝 (exp ((n:ℝ)*x))) := by
  have b := ((ProfileFacts.asymptotic a).1.comp
    (tendsto_atBot_add_const_left _ x tendsto_id)).const_mul (exp ((n:ℝ)*x))
  rw [mul_one] at b
  refine b.congr (fun t => ?_)
  dsimp only [Function.comp,Comparison.slide,edgeRho,id]
  rw [mul_add,exp_add]
  have u := area_pos a.dim
  field_simp

private theorem translates_distinct {g : ℝ → ℝ} (a : ProfileFacts n α g) {x y : ℝ}
    (e : Comparison.slide (edgeRho n f) x = Comparison.slide (edgeRho n g) y) : x = y := by
  have z := translate_limit d x
  rw [e] at z
  exact mul_left_cancel₀ d.pn.ne' (exp_injective (tendsto_nhds_unique z (translate_limit a y)))

end ProfileFacts

namespace Comparison
open LeftEdge
variable {p q : ℝ} {k r s R : ℝ → ℝ} {l h : ℝ}

private theorem slide_near (d : State n q p k R) (u : UniformContinuous (fun t => log (R t)))
    (a : l < 1) (b : 1 < h) :
    ∀ᶠ z in 𝓝 (0:ℝ), Close l h R (slide R z) := by
  obtain ⟨ε,pe,w⟩ := Metric.mem_nhds_iff.mp
    (continuous_exp.continuousAt (x := 0) (Ioo_mem_nhds
      (show l < exp 0 by simpa) (show exp 0 < h by simpa)))
  obtain ⟨δ,pδ,j⟩ := Metric.uniformContinuous_iff.mp u ε pe
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) pδ] with z hz
  intro t
  have i := j (show dist (z+t) t < δ by simpa [Real.dist_eq,Metric.mem_ball] using hz)
  rw [Real.dist_eq] at i
  have e : exp (log (R (z+t)) - log (R t)) ∈ Ioo l h :=
    w (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using i)
  rw [exp_sub,exp_log (d.positive _),exp_log (d.positive _)] at e
  exact ⟨((lt_div_iff₀ (d.positive _)).mp e.1).le,((div_lt_iff₀ (d.positive _)).mp e.2).le⟩

private theorem probe_limit {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {r : ι → ℝ → ℝ}
    (d : State n q p k R) (W : Line) {s : ℝ → ℝ}
    (a : ∀ i, State n q p k (r i)) (b : ∀ᶠ i in L, Close l h R (r i))
    (w : ∀ t, Tendsto (fun i => r i t) L (𝓝 (s t))) :
    Tendsto (fun i => probe R W (r i)) L (𝓝 (probe R W s)) := by
  unfold probe
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖√(R t) * W t‖ * h) ?_ ?_ ((majorant d W).norm.mul_const h) ?_
  · exact b.mono (fun i hi => (probe_int (a i) d hi W).aestronglyMeasurable)
  · filter_upwards [b] with i hi
    filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (div_pos ((a i).positive t) (d.positive t)).le]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (d.positive t)).mpr (hi t).2) (norm_nonneg _)
  · exact ae_of_all _ fun t => ((w t).div_const (R t)).const_mul _

private theorem slide_open (d : State n q p k R) (W : Line)
    (b : ∀ᶠ z in 𝓝 (0:ℝ), Close l h R (slide R z))
    (i : ∀ z w, Close l h R (slide R z) → Close l h R (slide R w) →
      probe R W (slide R z) = probe R W (slide R w) → z = w) :
    {y | ∃ z, Close l h R (slide R z) ∧ probe R W (slide R z) = y} ∈ 𝓝 (probe R W R) := by
  obtain ⟨x,y,⟨hx,hy⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp b
  obtain ⟨u,u1,u2⟩ := exists_between hx
  obtain ⟨v,v1,v2⟩ := exists_between hy
  let F := fun z => probe R W (slide R z)
  have cl : ∀ z ∈ Icc u v, Close l h R (slide R z) := fun _ hz => e (Icc_subset_Ioo u1 v2 hz)
  have c : ContinuousOn F (Icc u v) := by
    intro z _
    exact probe_limit d W d.slide (eventually_mem_nhdsWithin.mono (fun w hw => cl w hw))
      (fun t => ((d.continuous.comp (continuous_id.add continuous_const)).continuousWithinAt))
  have inj : InjOn F (Icc u v) := fun z hz w hw => i z w (cl z hz) (cl w hw)
  have m : F '' Icc u v ⊆ {y | ∃ z, Close l h R (slide R z) ∧ F z = y} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,cl z hz,rfl⟩
  have l' := (u2.trans v1).le
  have a := left_mem_Icc.mpr l'
  have g := right_mem_Icc.mpr l'
  have z : (0:ℝ) ∈ Icc u v := ⟨u2.le,v1.le⟩
  rw [show probe R W R = F 0 by
    have e0 : slide R 0 = R := funext fun _ => by simp [slide]
    simp [F,e0]]
  rcases c.strictMonoOn_of_injOn_Icc' l' inj with o|o
  · exact mem_of_superset (Icc_mem_nhds (o a z u2) (o z g v1)) ((intermediate_value_Icc l' c).trans m)
  · exact mem_of_superset (Icc_mem_nhds (o z g v1) (o a z u2))
      ((intermediate_value_Icc' l' c).trans m)

variable {α : ℝ} {f : ℝ → ℝ}

/-- Every normalized solution close to a stable one in relative error agrees with it.
Stability is used at the reference solution only. -/
private theorem isolated_seq (d : ProfileFacts n α f) (a : Stable n α f)
    {g : ℕ → ℝ → ℝ} (b : ∀ i, ProfileFacts n α (g i))
    (close : ∀ l h : ℝ, l < 1 → 1 < h → ∀ᶠ i in atTop, Close l h (edgeRho n f) (edgeRho n (g i))) :
    ∀ᶠ i in atTop, g i = f := by
  let q := α/((n:ℝ)-α)
  let R := edgeRho n f
  obtain ⟨M,ac,_,T,U,act,root,val⟩ := d.realization
  obtain ⟨N,na,w⟩ := a.2.2.2.2.2
  let _ := ProfileFacts.prob d
  obtain rfl := action_unique ac na
  have sv : ((projectedOp (√((n:ℝ)*(q+1)*q)) U T).singularValue 1 : ℝ) < 1 := by
    rw [val]
    nlinarith [(ProfileFacts.gap d ac w).2.1]
  obtain ⟨l,h,W,pl,ph,inj⟩ := injective_nearby (state d)
    (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq act root sv
  have sh := slide_near (state d) d.uniform_log pl ph
  have u := slide_open (state d) W sh (fun z w e j t =>
    d.translates_distinct d (inj _ _ ((state d).slide z) ((state d).slide w) e j t))
  have lt (t) : Tendsto (fun i => edgeRho n (g i) t) atTop (𝓝 (R t)) := by
    have y := d.pr t
    refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨z,zx,z1⟩ := exists_between (show x / R t < 1 from
        (div_lt_one y).mpr hx)
      exact (close z h z1 ph).mono fun _ j => ((div_lt_iff₀ y).mp zx).trans_le (j t).1
    · obtain ⟨z,z1,zx⟩ := exists_between (show 1 < x / R t from
        (one_lt_div y).mpr hx)
      exact (close l z pl z1).mono fun _ j => (j t).2.trans_lt ((lt_div_iff₀ y).mp zx)
  have t := probe_limit (state d) W (fun i => state (b i)) (close l h pl ph) lt
  filter_upwards [close l h pl ph,t.eventually u] with i hi j
  obtain ⟨z,hz,e⟩ := j
  have w := inj _ _ ((state d).slide z) (state (b i)) hz hi e
  have w' : slide R z = slide (edgeRho n (g i)) 0 := by
    rw [w,show slide (edgeRho n (g i)) 0 = edgeRho n (g i) from
      funext fun _ => by simp [slide]]
  obtain rfl := d.translates_distinct (b i) w'
  funext t
  have y := congrFun w t
  rw [slide,zero_add,edgeRho,edgeRho] at y
  exact (mul_left_cancel₀ (area_pos d.dim).ne' (mul_left_cancel₀ (exp_pos _).ne' y)).symm

/-- The dilation orbit gives the norm lower bound without assuming
a spectral approximation by finite problems or differentiating a dilation. -/
private theorem unit_lower (d : ProfileFacts n α f) {M : EdgeOperator n α f}
    (ac : edgeAction n α f M) : 1 ≤ ‖M‖ := by
  let q := α/((n:ℝ)-α)
  let p := (n:ℝ)*(q+1)
  let R := edgeRho n f
  let _ := ProfileFacts.prob d
  obtain ⟨N,a,_,T,U,act,root,val⟩ := d.realization
  obtain rfl := action_unique ac a
  let L := projectedOp (√(p*q)) U T
  have v : ‖L‖ = ‖M‖ := by
    have j := val 0
    rw [ContinuousLinearMap.singularValue_zero,ContinuousLinearMap.singularValue_zero] at j
    exact congrArg (fun a : ℝ≥0 => (a : ℝ)) j
  by_contra! bad
  have t : ∀ᶠ x : ℝ in 𝓝[>] 1, ‖L‖*x < 1 :=
    ((continuous_const.mul continuous_id).continuousWithinAt (x := (1:ℝ)) (s := Ioi 1)).eventually
      (gt_mem_nhds (by simpa [v] using bad))
  obtain ⟨K,e,h⟩ := (t.and self_mem_nhdsWithin).exists
  obtain ⟨l,b,w⟩ := window_exists q h
  have j := state d
  have c := slide_near j d.uniform_log w.left w.right
  obtain ⟨x,cx,hx⟩ := (c.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and
    self_mem_nhdsWithin).exists
  have r : Close l b R R := fun t => by
    simpa only [slide,zero_add] using (show Close l b R (slide R 0) from c.self_of_nhds) t
  obtain ⟨X,Y,xx,yy,i,k⟩ := tests (j.slide x) j j d.pq w cx r
  have bnd : ⟪X,L Y⟫ ≤ ‖L‖ * (‖X‖*‖Y‖) := by
    rw [mul_left_comm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm Y) (norm_nonneg _)))
  unfold L at bnd
  rw [tested (j.slide x) j j act root xx yy] at bnd
  have hX : X = 0 := norm_eq_zero.mp (force_zero (mul_pos d.pn (add_pos d.pq zero_lt_one))
    d.pq h (norm_nonneg L) e i k bnd)
  have eq : slide R x = R := by
    apply (Continuous.ae_eq_iff_eq volume (j.slide x).continuous j.continuous).mp
    rw [hX] at xx
    filter_upwards [xx,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht hi
    rw [hi,testX] at ht
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right
      (sqrt_pos.mpr (j.positive t)).ne')
  have eq' : slide R x = slide R 0 := eq.trans (funext (fun t => by simp [slide]))
  exact (show 0 < x from hx).ne' (d.translates_distinct d eq')

end Comparison

/-! ## Countability of the stable set and separation of orbits -/

namespace Comparison
open LeftEdge
variable {α : ℝ} {f : ℝ → ℝ}

private theorem extend_log (d : ProfileFacts n α f) :
    ∃ F : C(EReal,ℝ), ∀ t : ℝ, F t = log (f t) + ((n:ℝ)*(α/((n:ℝ)-α)+1)) * max t 0 := by
  let p := (n:ℝ)*(α/((n:ℝ)-α)+1)
  let w := fun t => log (f t) + p * max t 0
  obtain ⟨v,c,pc,u⟩ := ProfileFacts.asymptotic d
  let F := EReal.rec (motive := fun _ => ℝ) 0 w (log c)
  refine ⟨⟨F,continuous_iff_continuousAt.mpr ?_⟩,fun _ => rfl⟩
  intro x
  induction x using EReal.rec with
  | bot =>
    rw [continuousAt_iff_punctured_nhds,EReal.nhdsWithin_bot,tendsto_map'_iff]
    have j := v.log one_ne_zero
    rw [log_one] at j
    change Tendsto w atBot (𝓝 0)
    refine j.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    simp [w,max_eq_right ht]
  | coe t =>
    rw [ContinuousAt,EReal.nhds_coe,tendsto_map'_iff]
    have h : Continuous w := (d.smooth.continuous.log (fun t => (d.pos t).ne')).add
      (continuous_const.mul (continuous_id.max continuous_const))
    exact h.tendsto t
  | top =>
    rw [continuousAt_iff_punctured_nhds,EReal.nhdsWithin_top,tendsto_map'_iff]
    change Tendsto w atTop (𝓝 (log c))
    refine (u.log pc.ne').congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [log_mul (exp_pos _).ne' (d.pos t).ne',log_exp,add_comm]
    simp only [w,max_eq_left ht,p]

private theorem close_of_log {g : ℕ → ℝ → ℝ} (d : ProfileFacts n α f)
    (b : ∀ i, ProfileFacts n α (g i))
    (w : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ t, dist (log (g i t)) (log (f t)) < ε) :
    ∀ l h : ℝ, l < 1 → 1 < h → ∀ᶠ i in atTop, Close l h (edgeRho n f) (edgeRho n (g i)) := by
  intro l h a c
  obtain ⟨ε,pe,u⟩ := Metric.mem_nhds_iff.mp
    (continuous_exp.continuousAt (x := 0) (Ioo_mem_nhds
      (show l < exp 0 by simpa) (show exp 0 < h by simpa)))
  filter_upwards [w ε pe] with i hi
  intro t
  have e : exp (log (g i t) - log (f t)) ∈ Ioo l h :=
    u (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hi t)
  rw [exp_sub,exp_log ((b i).pos _),exp_log (d.pos _)] at e
  have y := (area_pos d.dim).le
  rw [edgeRho,edgeRho,mul_left_comm l,mul_left_comm l,mul_left_comm h,mul_left_comm h]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((lt_div_iff₀ (d.pos _)).mp e.1).le y) (exp_pos _).le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ (d.pos _)).mp e.2).le y) (exp_pos _).le⟩

private theorem isolated (d : ProfileFacts n α f) (a : Stable n α f) :
    ∃ ε > (0:ℝ), ∀ g, ProfileFacts n α g → (∀ t, dist (log (g t)) (log (f t)) < ε) → g = f := by
  by_contra! h
  choose g b w j using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  have e := isolated_seq d a b (close_of_log d b (fun ε he =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
      (fun i hi t => (w i t).trans hi)))
  exact e.exists.elim (fun i u => j i u)

private theorem stable_countable (ha : 0 < α) (ho : α < min 2 (n:ℝ)) :
    {f | Stable n α f}.Countable := by
  let S := {f | Stable n α f}
  have b (f : S) := ProfileFacts.of_stable ha ho f.property
  choose F w using fun f => extend_log (b f)
  have err (g f : S) (t : ℝ) : dist (log (g.val t)) (log (f.val t)) ≤ dist (F g) (F f) := by
    simpa only [w,dist_add_right] using (ContinuousMap.dist_apply_le_dist
      (f := F g) (g := F f) (t : EReal))
  have i : Function.Injective F := by
    intro g f h
    obtain ⟨ε,pe,v⟩ := isolated (b f) f.property
    exact Subtype.ext (v g.val (b g) (fun t => (err g f t).trans_lt (by rwa [h,dist_self])))
  have j : IsDiscrete (Set.range F) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨f,rfl⟩
    obtain ⟨ε,pe,v⟩ := isolated (b f) f.property
    refine ⟨Metric.ball (F f) ε,Metric.isOpen_ball,eq_singleton_iff_unique_mem.mpr
      ⟨⟨Metric.mem_ball_self pe,mem_range_self f⟩,?_⟩⟩
    rintro _ ⟨e,⟨g,rfl⟩⟩
    exact congrArg F (Subtype.ext (v _ (b g) (fun t => (err g f t).trans_lt e)))
  have c := (HereditarilyLindelofSpace.isLindelof (Set.range F)).countable_of_isDiscrete j
  let _ := c.to_subtype
  exact countable_coe_iff.mp (Function.Injective.countable
    (f := fun f : S => (⟨F f,mem_range_self f⟩ : Set.range F)) (fun _ _ h => i (congrArg Subtype.val h)))

/-- The supremum distance from a translation orbit. Its argument can be
given in any gauge. -/
private def costs (R r : ℝ → ℝ) := {a : ℝ | ∃ z, ∀ t, dist (R t) (r (z+t)) ≤ a}
private def orbitDist (R r : ℝ → ℝ) := sInf (costs R r)

variable {R r s : ℝ → ℝ}

private theorem cost_ne (d : Bdd R) (a : Bdd r) : (costs R r).Nonempty := by
  obtain ⟨C,c⟩ := d
  obtain ⟨D,e⟩ := a
  exact ⟨C+D,0,fun t => (dist_le_norm_add_norm _ _).trans (add_le_add (c t) (e _))⟩

private theorem cost_below (R r : ℝ → ℝ) : BddBelow (costs R r) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,h⟩
  exact dist_nonneg.trans (h 0)

private theorem dist_self_orbit (d : Bdd R) : orbitDist R R = 0 := by
  apply le_antisymm
  · exact csInf_le (cost_below _ _) ⟨0,fun t => by simp⟩
  · apply le_csInf (cost_ne d d)
    rintro _ ⟨z,h⟩
    exact dist_nonneg.trans (h 0)

private theorem cost_slide (R r : ℝ → ℝ) (u : ℝ) : orbitDist R (slide r u) = orbitDist R r := by
  unfold orbitDist
  congr 1
  ext x
  constructor
  · rintro ⟨z,h⟩
    exact ⟨u+z,fun t => by rw [add_assoc]; exact h t⟩
  · rintro ⟨z,h⟩
    exact ⟨z-u,fun t => by rw [slide,← add_assoc,add_sub_cancel]; exact h t⟩

private theorem dist_le_cost (d : Bdd R) (a : Bdd r) {δ : ℝ} (e : ∀ t, dist (r t) (s t) ≤ δ) :
    orbitDist R s ≤ orbitDist R r + δ := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (cost_ne d a)
  rintro x ⟨z,h⟩
  rw [sub_le_iff_le_add]
  exact csInf_le (cost_below _ _)
    ⟨z,fun t => (dist_triangle _ _ _).trans (add_le_add (h t) (e _))⟩

private theorem dist_orbit_le (d : Bdd R) (a : Bdd r) (b : Bdd s)
    {δ : ℝ} (e : ∀ t, dist (r t) (s t) ≤ δ) :
    dist (orbitDist R r) (orbitDist R s) ≤ δ := by
  have u := dist_le_cost d a e
  have v := dist_le_cost d b (fun t => (dist_comm _ _).trans_le (e t))
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

private theorem rho_vanish (d : ProfileFacts n α f) : Tendsto (edgeRho n f) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨δ,v,C,_,w⟩ := d.right_decay
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  constructor
  · have j := (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot d.pn)).mul_const (area n)
    rw [zero_mul] at j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j
      (fun t => (d.pr t).le) (fun t => ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (area_pos d.dim).le (d.upper _))
      (exp_pos _).le
  · have j := (EdgeExtraction.shape_tail n v).const_mul C
    rw [mul_zero] at j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds j (fun t => (d.pr t).le) w

private theorem zero_cost {g : ℝ → ℝ} (d : ProfileFacts n α f) (b : ProfileFacts n α g)
    (e : orbitDist (edgeRho n f) (edgeRho n g) = 0) : f = g := by
  let R := edgeRho n f
  let r := edgeRho n g
  let ε := fun i : ℕ => R 0/2 * (1/((i:ℝ)+1))
  have half : 0 < R 0 / 2 := half_pos (d.pr 0)
  have pe (i) : 0 < ε i := mul_pos half (by positivity)
  have m (i) : ∃ z, ∀ t, dist (R t) (r (z+t)) < ε i := by
    obtain ⟨x,⟨z,h⟩,l⟩ := exists_lt_of_csInf_lt (cost_ne (state d).bound (state b).bound)
      (e.trans_lt (pe i))
    exact ⟨z,fun t => (h t).trans_lt l⟩
  choose z h using m
  obtain ⟨K,c,k⟩ := mem_cocompact.mp ((rho_vanish b).eventually (gt_mem_nhds half))
  have hz (i) : z i ∈ K := by
    by_contra bad
    have j : r (z i) < R 0/2 := k bad
    have v := h i 0
    have le : ε i ≤ R 0/2 := mul_le_of_le_one_right half.le
      ((div_le_one (by positivity)).mpr (by simp))
    rw [Real.dist_eq,add_zero] at v
    linarith [le_abs_self (R 0-r (z i))]
  obtain ⟨a,_,φ,hφ,l⟩ := c.tendsto_subseq hz
  have w : slide R 0 = slide r a := by
    funext t
    rw [slide,zero_add]
    have v : Tendsto (fun i => r (z (φ i)+t)) atTop (𝓝 (r (a+t))) :=
      (b.cr.tendsto _).comp (l.add_const _)
    have u : Tendsto ε atTop (𝓝 0) := by
      simpa only [mul_zero] using! tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R 0/2)
    have j := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist v) (u.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun i => (h (φ i) t).le)
    exact dist_le_zero.mp j
  obtain rfl := d.translates_distinct b w
  funext t
  have i := congrFun w t
  simp only [slide,zero_add,R,r,edgeRho] at i
  exact mul_left_cancel₀ (area_pos d.dim).ne' (mul_left_cancel₀ (exp_pos _).ne' i)

private theorem dist_uniform {u : ℕ → ℝ → ℝ} {z : ℕ → ℝ}
    (d : Bdd R) (a : Bdd r) (b : ∀ i, Bdd (slide (u i) (z i)))
    (t : TendstoUniformly (fun i => slide (u i) (z i)) r atTop) :
    Tendsto (fun i => orbitDist R (u i)) atTop (𝓝 (orbitDist R r)) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp t (ε/2) (half_pos pe)] with i hi
  rw [dist_comm,← cost_slide R (u i) (z i)]
  exact (dist_orbit_le d a (b i) (fun t => (hi t).le)).trans_lt (half_lt_self pe)

private theorem forbidden_value (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (R : ℝ → ℝ) {x : ℝ} (p : 0 < x) :
    ∃ y ∈ Ioo 0 x, ∀ f, Stable n α f → orbitDist R (edgeRho n f) ≠ y := by
  let v := fun f => orbitDist R (edgeRho n f)
  have w := ((stable_countable ha ho).image v).measure_zero (volume : Measure ℝ)
  by_contra! h
  have e : Ioo 0 x ⊆ v '' {f | Stable n α f} := by
    intro y hy
    obtain ⟨g,b,j⟩ := h y hy
    exact ⟨g,b,j⟩
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr p)).ne' (measure_mono_null e w)

end Comparison

/-! ## Uniform convergence of the translated cylindrical densities -/

namespace Comparison
open EdgeExtraction EdgeExtraction.SegmentProof
open private selected_edge physical_of_extremal physical_spectrum from HlsLean.Foundations.SmallWeightAndStrip
variable {α : ℝ}

/-- A common vanishing bound upgrades local uniform convergence. -/
private theorem uniform_tail {F : ℕ → ℝ → ℝ} {f G : ℝ → ℝ}
    (l : TendstoLocallyUniformly F f atTop) (h : ∀ j t, ‖F j t‖ ≤ G t)
    (w : Tendsto G (cocompact ℝ) (𝓝 0)) :
    TendstoUniformly F f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε pe
  obtain ⟨K,c,u⟩ := mem_cocompact.mp (w.eventually (gt_mem_nhds (half_pos pe)))
  have a := tendstoLocallyUniformly_iff_forall_isCompact.mp l K c
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a ε pe] with i hi
  intro t
  by_cases b : t ∈ K
  · exact hi t b
  have g := (tendstoLocallyUniformlyOn_univ.mpr l).tendsto_at (mem_univ t)
  have k := le_of_tendsto g.norm (Eventually.of_forall fun j => h j t)
  have m : G t < ε/2 := u b
  exact (dist_le_norm_add_norm _ _).trans_lt (by linarith [h i t])

private theorem local_density {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (a : ∀ j, Antitone (u j)) (c : Continuous f)
    (l : ∀ t, Tendsto (fun j => u j t) atTop (𝓝 (f t))) (n : ℕ) :
    TendstoLocallyUniformly (fun j => edgeRho n (u j)) (edgeRho n f) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
  let p := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have h : Tendsto (fun y : ℕ × ℝ => u y.1 y.2) p (𝓝 (f x)) := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      have v : Tendsto f (𝓝[>] x) (𝓝 (f x)) := c.continuousAt.continuousWithinAt
      obtain ⟨r,lt,hr⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] x, x < r from self_mem_nhdsWithin)
        (v.eventually (lt_mem_nhds hz))).exists
      filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually (gt_mem_nhds lt),
        ((l r).comp (tendsto_fst (g := 𝓝 x))).eventually (lt_mem_nhds hr)] with y hy hu
      exact lt_of_lt_of_le hu (a y.1 (le_of_lt hy))
    · intro z hz
      have v : Tendsto f (𝓝[<] x) (𝓝 (f x)) := c.continuousAt.continuousWithinAt
      obtain ⟨r,lt,hr⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[<] x, r < x from self_mem_nhdsWithin)
        (v.eventually (gt_mem_nhds hz))).exists
      filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually (lt_mem_nhds lt),
        ((l r).comp (tendsto_fst (g := 𝓝 x))).eventually (gt_mem_nhds hr)] with y hy hu
      exact lt_of_le_of_lt (a y.1 (le_of_lt hy)) hu
  have r : Continuous (edgeRho n f) := by unfold edgeRho; fun_prop
  have y : Tendsto (fun z : ℕ × ℝ => edgeRho n (u z.1) z.2) p (𝓝 (edgeRho n f x)) :=
    (tendsto_snd.const_mul (n:ℝ)).rexp.mul (h.const_mul (area n))
  exact (((r.tendsto x).comp (tendsto_snd (f := atTop))).prodMk_nhds y).mono_right
    (nhds_le_uniformity _)

variable {g : ℕ → ℝ} {d : Shells n α (Cylinder.endpoint n α) (area n)}

private theorem selected_uniform {C δ : ℝ} (s : d.Selection C δ) :
    TendstoUniformly (fun j t => d.R (s.φ j) t * d.w (s.φ j) t)
      (edgeRho n s.f) atTop := by
  let u := fun j t => d.w (s.φ j) t ^ d.P (s.φ j) * d.w (s.φ j) t
  have a (j) : Antitone (u j) := by
    intro x y e
    exact mul_le_mul (Real.rpow_le_rpow (d.pw _ _).le (d.anti _ e) (d.pp _).le)
      (d.anti _ e) (d.pw _ _).le (Real.rpow_pos_of_pos (d.pw _ _) _).le
  have l (t) : Tendsto (fun j => u j t) atTop (𝓝 (s.f t)) := by
    simpa only [mul_one] using! (s.lim t).mul (s.identify t).1
  have eq : (fun j t => d.R (s.φ j) t * d.w (s.φ j) t) = fun j => edgeRho n (u j) := by
    funext j t
    simp only [edgeRho,u,Shells.R,mul_assoc]
  refine uniform_tail (G := fun t => C * shape n δ t) (eq.symm ▸ local_density a s.cont l n) ?_ ?_
  · intro j t
    rw [norm_mul,Real.norm_of_nonneg (d.pw _ _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (d.upper _ _)).trans (s.ctrl.major j t)
  · rw [cocompact_eq_atBot_atTop,tendsto_sup]
    refine ⟨?_,s.ctrl.tail⟩
    have k := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot d.pn)).const_mul C
    rw [mul_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    simp [shape,min_eq_left ht,max_eq_right ht]

private def energyLine (e : BareExponents n) (x : Pair) (t : ℝ) :=
  area n * (x.1 t / edgeScale e) ^ (e.P+1)

private theorem cylinder_line (z : Cylinder n α (area n)) (t : ℝ) :
    exp ((n:ℝ)*t) * (area n * z.w t ^ z.P) * z.w t =
      area n * (z.u (z.shift+t) / z.c) ^ (z.P+1) := by
  have e : z.u (z.shift+t) / z.c = z.x t := by rw [add_comm]; rfl
  rw [e,mul_assoc,mul_assoc,← Real.rpow_add_one (z.pw _).ne',Cylinder.w,
    Real.mul_rpow (exp_pos _).le (z.hx.pos _).le,← exp_mul,
    mul_left_comm (area n),← mul_assoc,← exp_add,
    show (n:ℝ)*t + -z.a*t*(z.P+1) = 0 by linear_combination -t*z.hP,
    exp_zero,one_mul]

/-- Retain the selected representation until both forms of the equation
have been proved for the very same subsequence. -/
private theorem physical_shells (L : d.Laws g) (r : d.Regular) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      edgeConvergence n α (fun j => source n (fun t => d.w (φ j) t ^ d.P (φ j)))
        (g ∘ φ) f ∧ PhysicalLog n α f ∧
      TendstoUniformly (fun j t => d.R (φ j) t * d.w (φ j) t) (edgeRho n f) atTop := by
  obtain ⟨c,pc,b,pb,e⟩ := r.cut.envelope
  obtain ⟨N,h⟩ := eventually_atTop.mp e
  let ψ := fun j => j + N
  have m : StrictMono ψ := fun _ _ a => Nat.add_lt_add_right a _
  let l : (d.subseq ψ m).Laws (g ∘ ψ) :=
    ⟨L.D ∘ ψ,L.m ∘ ψ,L.coord ∘ ψ,fun j => L.left (ψ j),fun j => L.right (ψ j),
      fun j => L.mass (ψ j),fun j => L.kernel (ψ j),fun j => L.morse (ψ j),
      fun j => L.value (ψ j)⟩
  have a : (d.subseq ψ m).Tail c b := fun j => h (ψ j) (Nat.le_add_left _ _)
  obtain ⟨s⟩ := Shells.select a pc pb
  exact ⟨ψ ∘ s.φ,m.comp s.strict,s.f,selected_edge s l,selected_physical s,selected_uniform s⟩

private theorem physical_points (x : ℕ → Point n α)
    (l : Tendsto (fun i => (x i).p.P) atTop atTop) :
    let z := fun i => (x i).params.cylinder (x i).rows
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      edgeConvergence n α (fun j => source n (fun t => (z (φ j)).w t ^ (z (φ j)).P))
        (fun j => (x (φ j)).value) f ∧ PhysicalLog n α f ∧
      TendstoUniformly (fun j t => exp ((n:ℝ)*t)*(area n * (z (φ j)).w t ^ (z (φ j)).P) *
        (z (φ j)).w t) (edgeRho n f) atTop := by
  intro z
  let L := Cylinder.laws z l (fun i => (x i).D)
    (fun i => (x i).params.law (x i).rows (x i).law)
    (fun i => ((x i).params.morse (x i).rows (x i).law (x i).variation).1)
  exact physical_shells L (Cylinder.regular z l)

/-- Choose the finite representatives once. Every later extraction is
made from these same representatives, even after a change of indices. -/
private theorem augmented_data (ho : α < 2) {E : ℕ → BareExponents n}
    {F G : ℕ → Space n → ℝ} (o : ∀ i, IsBareExtremal (E i) (F i) (G i))
    (a : ∀ i, (E i).α = α) (h : ∀ i, IsUnweightedSymmetric (E i))
    (l : Tendsto (fun i => (E i).a) atTop (𝓝 0)) :
    ∃ (x : ℕ → Pair) (u : ℕ → ℝ) (T : ℕ → Operator),
      (∀ i, dataAt (E i) (F i) (G i) (x i) (u i) (T i)) ∧
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
        edgeConvergence n α
          (fun j => rescaledSource (E (σ (φ j))) (x (σ (φ j))) (u (σ (φ j))))
          (fun j => scaledThird (E (σ (φ j))) (T (σ (φ j)))) f ∧ PhysicalLog n α f ∧
        TendstoUniformly (fun j => slide (energyLine (E (σ (φ j))) (x (σ (φ j))))
          (edgeShift (E (σ (φ j))) (u (σ (φ j))))) (edgeRho n f) atTop := by
  choose y hy hyx using fun i => physical_of_extremal (a i) (h i) ho (o i)
  choose T r t m g using fun i => physical_spectrum ho (y i) (hy i) (h i)
  let p := fun i => ((y i).extremizer ho).point ho
  let z := fun i => (p i).params.cylinder (p i).rows
  have ep (i) : (z i).P = (E i).P := by
    change (y i).E.P = _
    rw [hy]; rfl
  have ea (i) : (z i).a = (E i).a := by
    change (y i).E.a - (y i).E.β = _
    rw [hy,BareExponents.toGlobal_β,(h i).1,sub_zero]
    rfl
  have eq (i) : (z i).Q = (E i).Q := by
    change (y i).E.Q = _
    rw [hy]; rfl
  have c (i) : (z i).c = edgeScale (E i) := by
    rw [Cylinder.c,Cylinder.ε,ea,eq,ep]; rfl
  have u (i) : (z i).shift = edgeShift (E i) (z i).U := by
    rw [Cylinder.shift,c,ea]; rfl
  have w (i) : source n (fun t => (z i).w t ^ (z i).P) =
      rescaledSource (E i) (y i).x (z i).U := by
    simp only [Cylinder.w,Cylinder.x,rescale,ea,c,u,ep]
    rfl
  have q : Tendsto (fun i => (p i).p.P) atTop atTop := by
    have v : Tendsto (fun i => (E i).p - 1) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (exponent_at_edge E l).sub_const 1,
        Eventually.of_forall fun i => sub_pos.mpr (E i).hp⟩
    change Tendsto (fun i => (z i).P) atTop atTop
    simp_rw [ep,BareExponents.P,one_div]
    exact tendsto_inv_nhdsGT_zero.comp v
  refine ⟨fun i => (y i).x,fun i => (z i).U,T,fun i =>
    ⟨hyx i,(z i).pU,?_,r i,m i,g i⟩,?_⟩
  · have j := (z i).origin
    rw [ea] at j
    exact j
  · intro σ hs
    obtain ⟨φ,sm,f,b,rp,v⟩ := physical_points (fun i => p (σ i)) (q.comp hs)
    refine ⟨φ,sm,f,?_,rp,?_⟩
    · change edgeConvergence n α
        (fun j => source n (fun t => (z (σ (φ j))).w t ^ (z (σ (φ j))).P))
        (fun j => (y (σ (φ j))).scaled ho) f at b
      simp_rw [w,← t] at b
      exact b
    · have cast (i t) : exp ((n:ℝ)*t)*(area n * (z i).w t ^ (z i).P)*(z i).w t =
          slide (energyLine (E i) (y i).x) (edgeShift (E i) (z i).U) t := by
        refine (cylinder_line (z i) t).trans ?_
        change area n * ((z i).u ((z i).shift+t) / (z i).c) ^ ((z i).P+1) = _
        rw [u,c,ep]
        rfl
      change TendstoUniformly (fun j t => exp ((n:ℝ)*t)*(area n * (z (σ (φ j))).w t ^
        (z (σ (φ j))).P)*(z (σ (φ j))).w t) _ _ at v
      simp_rw [cast] at v
      exact v

end Comparison

namespace Comparison
open Unconditional
open private normalized_iff optimizer_eq from HlsLean.Foundations.SmallWeightAndStrip

variable {α : ℝ} {R : ℝ → ℝ}

/-! ### The continuous interior branch -/

private def pick (e : BareExponents n) : Pair := (exists_extremal_fiber e.toGlobal).choose

private def mark (R : ℝ → ℝ) (e : BareExponents n) := orbitDist R (energyLine e (pick e))
private def curve (e : BareExponents n) (s : Global.Segment) :=
  (pathExponents e.toGlobal s).toBare

private theorem choice_eq {e : BareExponents n} (ho : e.α < 2) (h : IsUnweightedSymmetric e)
    {x : Pair} {F G : Space n → ℝ} {u : ℝ} {T : Operator} (a : dataAt e F G x u T) :
    x = pick e := by
  let B := unconditionalPath e.toGlobal ho.le
  have onPath (y : Pair) (i : y ∈ TailsAndChart.fiber (cylOfExponents e.toGlobal))
      (j : e.toGlobal.extremal (Unconditional.optimizerOfFields e.toGlobal y)) : y ∈ B.opt 1 := by
    change y ∈ TailsAndChart.fiber (pathCylinder e.toGlobal (1:Global.Segment).1) ∧
      (pathExponents e.toGlobal 1).extremal (Unconditional.optimizerOfFields (pathExponents e.toGlobal 1) y)
    rw [← cylOfExponents_pathExponents,pathExponents_one]
    exact ⟨i,j⟩
  have k := onPath x ((normalized_iff h ho).mp a.1.1) (by
    change e.toGlobal.extremal (EdgeExtraction.SegmentProof.optimizerOfFields e.toGlobal x)
    rw [optimizer_eq h]
    exact (BareBridge.isBareExtremal_iff_global_extremal e _ _).mp a.1.2.1)
  have p := (exists_extremal_fiber e.toGlobal).choose_spec
  have r := onPath (pick e) p.1 p.2
  obtain ⟨y,_,v,_⟩ := (unconditional_global_hls_uniqueness e.toGlobal ho.le 1).2
  change B.opt 1 = {y} at v
  rw [v,mem_singleton_iff] at k r
  exact k.trans r.symm

private theorem choice_cont (e : BareExponents n) (ho : e.α < 2) :
    Continuous (fun s => pick (curve e s)) := by
  let B := unconditionalPath e.toGlobal ho.le
  have singleton (s : Global.Segment) : B.morse s = {pick (curve e s)} := by
    have p : pick (curve e s) ∈ B.opt s := by
      change pick (curve e s) ∈ TailsAndChart.fiber (pathCylinder e.toGlobal s.1) ∧
        (pathExponents e.toGlobal s).extremal
          (Unconditional.optimizerOfFields (pathExponents e.toGlobal s) (pick (curve e s)))
      rw [← cylOfExponents_pathExponents]
      exact (exists_extremal_fiber (pathExponents e.toGlobal s)).choose_spec
    obtain ⟨x,j,k,_⟩ := (unconditional_global_hls_uniqueness e.toGlobal ho.le s).2
    change B.opt s = {x} at k
    rw [k,mem_singleton_iff] at p
    exact j.trans (congrArg singleton p.symm)
  apply continuous_iff_continuousAt.mpr
  intro s
  have m : pick (curve e s) ∈ B.morse s := by rw [singleton]; exact mem_singleton _
  let a := Global.morse_chart B s ⟨_,m⟩
  have t := a.cont.tendsto
  rw [a.base] at t
  refine t.congr' ?_
  filter_upwards [a.solves] with y hy
  rw [singleton,mem_singleton_iff] at hy
  exact hy

private theorem scale_pos (e : BareExponents n) : 0 < edgeScale e :=
  rpow_pos_of_pos (div_pos (mul_pos (div_pos e.dim_pos (add_pos e.P_pos zero_lt_one))
    (add_pos e.Q_pos zero_lt_one)) (area_pos e.hn)) _

private theorem line_bdd (e : BareExponents n) (x : Pair) : Bdd (energyLine e x) := by
  refine ⟨‖area n‖ * (‖x.1‖ / edgeScale e) ^ (e.P+1),fun t => ?_⟩
  rw [energyLine,norm_mul,Real.norm_eq_abs (_ ^ _)]
  refine mul_le_mul_of_nonneg_left ((abs_rpow_le_abs_rpow _ _).trans
    (rpow_le_rpow (abs_nonneg _) ?_ (add_pos e.P_pos zero_lt_one).le)) (norm_nonneg _)
  rw [abs_div,abs_of_pos (scale_pos e),← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (x.1.toBCF.norm_coe_le_norm _) (scale_pos e).le

private theorem scale_cont (e : BareExponents n) :
    Continuous (fun s => edgeScale (curve e s)) ∧ Continuous (fun s => (curve e s).P) := by
  have w := pathCylinder_continuous_params e.toGlobal
  have u : Continuous (fun s => (curve e s).P) :=
    w.2.2.1.congr fun s => (pathExponents_P e.toGlobal s).symm
  have v : Continuous (fun s => (curve e s).Q) :=
    w.2.2.2.congr fun s => (pathExponents_Q e.toGlobal s).symm
  have a : Continuous (fun s => (curve e s).a) :=
    continuous_const.div (u.add continuous_const) (fun s =>
      (add_pos (curve e s).P_pos zero_lt_one).ne')
  exact ⟨((a.mul (v.add continuous_const)).div_const _).rpow
    (continuous_const.div ((u.mul v).sub continuous_const) (fun s =>
      (sub_pos.mpr (curve e s).toGlobal.product).ne')) (fun s =>
        Or.inl (div_pos (mul_pos (div_pos (curve e s).dim_pos
          (add_pos (curve e s).P_pos zero_lt_one)) (add_pos (curve e s).Q_pos zero_lt_one))
          (area_pos e.hn)).ne'),u⟩

private theorem varying_points {X : ℕ → C₀(ℝ,ℝ)} {x : C₀(ℝ,ℝ)} (h : Tendsto X atTop (𝓝 x))
    {t : ℕ → ℝ} {a : ℝ} (l : Tendsto (fun i => x (t i)) atTop (𝓝 a)) :
    Tendsto (fun i => X i (t i)) atTop (𝓝 a) := by
  refine l.congr_dist ?_
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun i => show dist (x (t i)) (X i (t i)) ≤ dist x (X i) from ?_)
  · simpa only [dist_self] using (tendsto_const_nhds (x := x)).dist h
  · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := x.toBCF) (g := (X i).toBCF) _

private theorem line_uniform {E : ℕ → BareExponents n} {e : BareExponents n}
    (l : Tendsto (fun i => (E i).P) atTop (𝓝 e.P))
    (s : Tendsto (fun i => edgeScale (E i)) atTop (𝓝 (edgeScale e)))
    (h : Tendsto (fun i => pick (E i)) atTop (𝓝 (pick e))) :
    TendstoUniformly (fun i => energyLine (E i) (pick (E i))) (energyLine e (pick e)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε pe
  by_contra bad
  obtain ⟨σ,m,w⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  push Not at w
  choose t ht using w
  let x := (pick e).1
  obtain ⟨a,_,φ,v,y⟩ := (isCompact_Icc (a := -‖x‖) (b := ‖x‖)).tendsto_subseq
    (x := fun i => x (t i)) (fun i => abs_le.mp (by
      rw [← Real.norm_eq_abs];exact x.toBCF.norm_coe_le_norm _))
  let ψ := σ ∘ φ
  have p : Tendsto ψ atTop atTop := m.comp v.tendsto_atTop
  have i : Tendsto (fun j => x (t (φ j))) atTop (𝓝 a) := y
  have ph : Tendsto (fun i => (pick (E i)).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp h
  have j := varying_points (X := fun k => (pick (E (ψ k))).1) (ph.comp p) i
  have z := (((i.div_const (edgeScale e)).rpow_const
    (Or.inr (add_pos e.P_pos zero_lt_one).le)).const_mul (area n)).dist
      (((j.div (s.comp p) (scale_pos e).ne').rpow ((l.comp p).add_const 1)
        (Or.inr (add_pos e.P_pos zero_lt_one))).const_mul (area n))
  rw [dist_self] at z
  obtain ⟨k,hk⟩ := (z.eventually (gt_mem_nhds pe)).exists
  exact (ht (φ k)).not_gt hk

private theorem continuous_mark (d : Bdd R) (e : BareExponents n) (ho : e.α < 2) :
    Continuous (fun s => mark R (curve e s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt,tendsto_nhds_iff_seq_tendsto]
  intro u l
  obtain ⟨a,b⟩ := scale_cont e
  have h := line_uniform ((b.tendsto _).comp l) ((a.tendsto _).comp l)
    (((choice_cont e ho).tendsto _).comp l)
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos pe)] with i hi
  rw [dist_comm]
  exact (dist_orbit_le d (line_bdd _ _) (line_bdd _ _) (fun t => (hi t).le)).trans_lt
    (half_lt_self pe)

private theorem exponent_eq {e w : BareExponents n} (h : IsUnweightedSymmetric e)
    (k : IsUnweightedSymmetric w) (a : e.α = w.α) (b : e.a = w.a) : e = w := by
  rw [e.a_eq,w.a_eq] at b
  have m := sub_right_injective (mul_left_cancel₀ e.dim_pos.ne' b)
  have p : e.p = w.p := inv_injective (by simpa only [one_div] using m)
  have l : e.δ = w.δ := by rw [BareExponents.δ,BareExponents.δ,a,h.1,h.2,k.1,k.2]
  have q : 1/e.q = 1/w.q := by
    have y := e.inv_p_add_inv_q_eq
    rw [p,l] at y
    exact add_left_cancel (y.trans w.inv_p_add_inv_q_eq.symm)
  exact BareExponents.ext a p (inv_injective (by simpa only [one_div] using q))
    (h.1.trans k.1.symm) (h.2.trans k.2.symm)

private theorem curve_a {e : BareExponents n} (h : IsUnweightedSymmetric e) (s : Global.Segment) :
    (curve e s).a = (1-s.1)*(((n:ℝ)-e.α)/2) + s.1*e.a := by
  have l := pathExponents_A e.toGlobal s
  rw [(pathExponents_unweighted e.toGlobal h.1 h.2 s).1,sub_zero,pathA,
    BareExponents.toGlobal_a,BareExponents.toGlobal_α,BareExponents.toGlobal_β,h.1,sub_zero] at l
  exact l

private theorem segment_between (d : Bdd R) {e w : BareExponents n} (ho : e.α < 2)
    (h : IsUnweightedSymmetric e) (k : IsUnweightedSymmetric w)
    (a : e.α = w.α) (l : e.a ≤ w.a) (b : w.a ≤ ((n:ℝ)-e.α)/2)
    {y : ℝ} (j : y ∈ uIcc (mark R w) (mark R e)) :
    ∃ z : BareExponents n, z.α = e.α ∧ IsUnweightedSymmetric z ∧
      z.a ≤ w.a ∧ mark R z = y := by
  let A := fun s => (curve e s).a
  have ca : Continuous A := ((pathCylinder_continuous_params e.toGlobal).1).congr (fun s => by
    change pathA e.toGlobal s.1 = (curve e s).a
    rw [curve_a h,pathA,BareExponents.toGlobal_a,BareExponents.toGlobal_α,
      BareExponents.toGlobal_β,h.1,sub_zero])
  have one : curve e 1 = e := by rw [curve,pathExponents_one,e.toBare_toGlobal]
  have z : A 0 = ((n:ℝ)-e.α)/2 := by simp [A,curve_a h]
  obtain ⟨s,r⟩ := intermediate_value_univ (1:Global.Segment) 0 ca
    (show w.a ∈ Icc (A 1) (A 0) by rw [z,show A 1 = e.a by simp [A,one]];exact ⟨l,b⟩)
  have u (t) : IsUnweightedSymmetric (curve e t) := pathExponents_unweighted _ h.1 h.2 _
  have es : curve e s = w := exponent_eq (u _) k a r
  have v := continuous_mark d e ho
  have p : s ≤ (1:Global.Segment) := s.property.2
  have q := intermediate_value_uIcc (a := s) (b := 1) v.continuousOn
    (show y ∈ uIcc (mark R (curve e s)) (mark R (curve e 1)) by rwa [es,one])
  obtain ⟨t,m,f⟩ := q
  rw [uIcc_of_le p] at m
  refine ⟨curve e t,rfl,u _,?_,f⟩
  rw [← r]
  dsimp only [A]
  rw [curve_a h,curve_a h]
  have st : s.1 ≤ t.1 := m.1
  nlinarith only [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (l.trans b))]

private theorem cross (d : Bdd R) {e w : BareExponents n} (ho : α < 2)
    (h : IsUnweightedSymmetric e) (k : IsUnweightedSymmetric w)
    (a : e.α = α) (b : w.α = α)
    (le : e.a ≤ ((n:ℝ)-α)/2) (lw : w.a ≤ ((n:ℝ)-α)/2)
    {y : ℝ} (j : mark R e < y) (m : y < mark R w) :
    ∃ z : BareExponents n, z.α = α ∧ IsUnweightedSymmetric z ∧ z.a ≤ max e.a w.a ∧ mark R z = y := by
  have e' : y ∈ uIcc (mark R e) (mark R w) := Icc_subset_uIcc ⟨j.le,m.le⟩
  rcases le_total e.a w.a with l|l
  · obtain ⟨z,p,q,r,v⟩ := segment_between d (a.trans_lt ho) h k (a.trans b.symm) l
      (by rwa [a]) (by rw [uIcc_comm]; exact e')
    exact ⟨z,p.trans a,q,r.trans (le_max_right _ _),v⟩
  · obtain ⟨z,p,q,r,v⟩ := segment_between d (b.trans_lt ho) k h (b.trans a.symm) l
      (by rwa [b]) e'
    exact ⟨z,p.trans b,q,r.trans (le_max_left _ _),v⟩

end Comparison

open private source_log_integral from HlsLean.Foundations.SmallWeightAndStrip
namespace Comparison
variable {α : ℝ} {R : ℝ → ℝ} {E : ℕ → BareExponents n}

/-! ### All subsequences have the same limit -/

private def Approaches (α : ℝ) (E : ℕ → BareExponents n) :=
  (∀ i, (E i).α = α) ∧ (∀ i, IsUnweightedSymmetric (E i)) ∧
    Tendsto (fun i => (E i).a) atTop (𝓝 0)

private theorem Approaches.reindex (v : Approaches α E) {σ : ℕ → ℕ} (s : Tendsto σ atTop atTop) :
    Approaches α (E ∘ σ) := ⟨fun _ => v.1 _,fun _ => v.2.1 _,v.2.2.comp s⟩

private theorem marked_limit (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (v : Approaches α E)
    {F G : ℕ → Space n → ℝ} (o : ∀ i, IsBareExtremal (E i) (F i) (G i)) :
    ∃ (x : ℕ → Pair) (u : ℕ → ℝ) (T : ℕ → Operator),
      (∀ i, dataAt (E i) (F i) (G i) (x i) (u i) (T i)) ∧
      let X := fun i => rescaledSource (E i) (x i) (u i)
      let g := fun i => scaledThird (E i) (T i)
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (f : ℝ → ℝ) (M : EdgeOperator n α f), Identifies n α f M ∧
          Converges n α (X ∘ σ ∘ φ) (g ∘ σ ∘ φ) f M ∧
          ∀ R, Bdd R → Tendsto (fun j => mark R (E (σ (φ j)))) atTop
            (𝓝 (orbitDist R (edgeRho n f))) := by
  have b := (lt_min_iff.mp ho).1
  obtain ⟨x,u,T,d,r⟩ := augmented_data b o v.1 v.2.1 v.2.2
  refine ⟨x,u,T,d,?_⟩
  intro X g σ s
  obtain ⟨φ,t,f,k,p,c⟩ := r σ s
  obtain ⟨M,i,y⟩ := from_extraction (E 0).hn k p
  have facts := ProfileFacts.of_stable ha ho i.1
  refine ⟨φ,t,f,M,i,y,fun R h => ?_⟩
  have eq (j) := choice_eq ((v.1 j).trans_lt b) (v.2.1 j) (d j)
  simp_rw [eq] at c
  apply dist_uniform h (state facts).bound _ c
  intro j
  obtain ⟨C,u⟩ := line_bdd (E (σ (φ j))) (pick (E (σ (φ j))))
  exact ⟨C,fun _ => u _⟩

private theorem attainment (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (v : Approaches α E) (b : Bdd R)
    {y : ℝ} (r : Tendsto (fun i => mark R (E i)) atTop (𝓝 y)) :
    ∃ f, Stable n α f ∧ orbitDist R (edgeRho n f) = y := by
  choose F G o _ using fun i => (BareBridge.bare_stein_weiss_bound_and_lieb_existence (E i)).2.2
  obtain ⟨_,_,_,_,j⟩ := marked_limit ha ho v o
  obtain ⟨φ,t,f,_,i,_,l⟩ := j id tendsto_id
  exact ⟨f,i.1,tendsto_nhds_unique (l R b) (r.comp t.tendsto_atTop)⟩

/-- A gap in the range of the orbit distance at the endpoint also separates
the interior branch sufficiently close to that endpoint. -/
private theorem cross_sequence {D : ℕ → BareExponents n}
    (ho : α < min 2 (n:ℝ)) (v : Approaches α E) (u : Approaches α D) (b : Bdd R)
    {y z : ℝ} (py : 0 < y) (ly : y < z)
    (r : Tendsto (fun i => mark R (E i)) atTop (𝓝 0))
    (s : Tendsto (fun i => mark R (D i)) atTop (𝓝 z)) :
    ∃ A : ℕ → BareExponents n, Approaches α A ∧ ∀ i, mark R (A i) = y := by
  obtain ⟨lt,ln⟩ := lt_min_iff.mp ho
  have p := half_pos (sub_pos.mpr ln)
  obtain ⟨m,w⟩ := eventually_atTop.mp ((r.eventually (gt_mem_nhds py)).and
    ((s.eventually (lt_mem_nhds ly)).and
      ((v.2.2.eventually (gt_mem_nhds p)).and (u.2.2.eventually (gt_mem_nhds p)))))
  let σ := fun i => i+m
  have t : Tendsto σ atTop atTop := tendsto_add_atTop_nat m
  have e (i) : ∃ a : BareExponents n, a.α = α ∧ IsUnweightedSymmetric a ∧
      a.a ≤ max (E (σ i)).a (D (σ i)).a ∧ mark R a = y := by
    obtain ⟨j,k,l,r⟩ := w (σ i) (Nat.le_add_left _ _)
    exact cross b lt (v.2.1 _) (u.2.1 _) (v.1 _) (u.1 _) l.le r.le j k
  choose A a h g q using e
  have upper := (v.2.2.comp t).max (u.2.2.comp t)
  rw [max_self] at upper
  exact ⟨A,⟨a,h,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun i => (A i).hβ.trans (sub_pos.mp (A i).A_pos).le) g⟩,q⟩

private theorem unique_limit {D : ℕ → BareExponents n} {f g : ℝ → ℝ}
    (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (v : Approaches α E) (u : Approaches α D)
    (a : Stable n α f) (j : Stable n α g)
    (r : Tendsto (fun i => mark (edgeRho n f) (E i)) atTop (𝓝 0))
    (s : Tendsto (fun i => mark (edgeRho n f) (D i)) atTop
      (𝓝 (orbitDist (edgeRho n f) (edgeRho n g)))) : f = g := by
  have d := ProfileFacts.of_stable ha ho a
  have c := ProfileFacts.of_stable ha ho j
  have b := (state d).bound
  apply zero_cost d c
  apply le_antisymm
  · by_contra! h
    obtain ⟨y,⟨py,ly⟩,miss⟩ := forbidden_value ha ho (edgeRho n f) h
    obtain ⟨A,l,w⟩ := cross_sequence ho v u b py ly r s
    obtain ⟨k,i,e⟩ := attainment ha ho l b (tendsto_const_nhds.congr (fun i => (w i).symm))
    exact miss k i e
  · apply le_csInf (cost_ne b (state c).bound)
    rintro _ ⟨z,h⟩
    exact dist_nonneg.trans (h 0)

private def Full (E : ℕ → BareExponents n) (α : ℝ) (F G : ℕ → Space n → ℝ)
    (f : ℝ → ℝ) (M : EdgeOperator n α f) :=
  ∃ (x : ℕ → Pair) (u : ℕ → ℝ) (T : ℕ → Operator),
    (∀ i, dataAt (E i) (F i) (G i) (x i) (u i) (T i)) ∧
    Converges n α (fun i => rescaledSource (E i) (x i) (u i))
      (fun i => scaledThird (E i) (T i)) f M ∧
    ∀ k, Persists E k ↔ k = f

private theorem full_left (ha : 0 < α) (ho : α < min 2 (n:ℝ)) :
    ∃ (f : ℝ → ℝ) (M : EdgeOperator n α f), Identifies n α f M ∧
      (∀ N : EdgeOperator n α f, edgeAction n α f N → N = M) ∧
      ∀ D : ℕ → BareExponents n, Approaches α D → ∀ F G : ℕ → Space n → ℝ,
      (∀ i, IsBareExtremal (D i) (F i) (G i)) → Full D α F G f M := by
  obtain ⟨D,a,h,l⟩ := approach ha (lt_min_iff.mp ho).2
  have v : Approaches α D := ⟨a,h,l⟩
  choose F G o _ using fun i => (BareBridge.bare_stein_weiss_bound_and_lieb_existence (D i)).2.2
  obtain ⟨_,_,_,_,j⟩ := marked_limit ha ho v o
  obtain ⟨φ,b,f,M,i,_,w⟩ := j id tendsto_id
  let _ := i.2.2.2.1
  have eq (N : EdgeOperator n α f) (e : edgeAction n α f N) : N = M :=
    action_unique e i.2.2.2.2.1
  have d := ProfileFacts.of_stable ha ho i.1
  have r := w (edgeRho n f) (state d).bound
  rw [dist_self_orbit (state d).bound] at r
  refine ⟨f,M,i,eq,?_⟩
  intro E k L P e
  obtain ⟨x,u,T,m,z⟩ := marked_limit ha ho k e
  let X := fun j => rescaledSource (E j) (x j) (u j)
  let g := fun j => scaledThird (E j) (T j)
  have cv : Converges n α X g f M := by
    apply all_terms
    intro σ s
    obtain ⟨ψ,t,y,N,c,con,w⟩ := z σ s
    have e : f = y := unique_limit ha ho (v.reindex b.tendsto_atTop)
      (k.reindex (s.comp t.tendsto_atTop)) i.1 c.1 r (w _ (state d).bound)
    subst y
    obtain rfl := eq N c.2.2.2.2.1
    exact ⟨ψ,con⟩
  refine ⟨x,u,T,m,cv,fun g => ?_⟩
  rw [persistence_iff k.2.1 (fun i => (k.1 i).trans_lt (lt_min_iff.mp ho).1)
    (fun i => regular_of_data (m i))]
  have p (y) := (tendstoLocallyUniformlyOn_univ.mpr cv.1).tendsto_at (mem_univ y)
  exact ⟨fun b => source_inj d.dim (funext fun y => tendsto_nhds_unique (b y) (p y)),
    fun b => b.symm ▸ p⟩

private theorem stable_limit (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (k : ℝ → ℝ)
    (h : Stable n α k) :
    (∃ M : EdgeOperator n α k, Identifies n α k M) ∧
    ∃ ε > (0:ℝ), ∀ g, Stable n α g → (∀ t, dist (log (g t)) (log (k t)) < ε) → g = k := by
  have d := ProfileFacts.of_stable ha ho h
  obtain ⟨M,a,u⟩ := h.2.2.2.2.2
  obtain ⟨c,b,_⟩ := ProfileFacts.gap d a u
  have m := (source_log_integral d.dim k).trans d.mass
  obtain ⟨ε,p,i⟩ := isolated d h
  exact ⟨⟨M,h,m,d.smooth,ProfileFacts.prob d,a,le_antisymm u (unit_lower d a),c,b,
    d.logEq,ProfileFacts.continuous_source d⟩,ε,p,
    fun g j => i g (ProfileFacts.of_stable ha ho j)⟩

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Perturbations under a one-sided density bound -/
open private rev_prod prim_cont from HlsLean.Foundations.LeftEdgeGap

private structure Perturb (R u : ℝ → ℝ) : Prop where
  meas : Measurable u
  cap : ∀ t, ‖u t‖ ≤ R t
  mass : (∫ t, u t) = 0

private structure Trial (R r : ℝ → ℝ) : Prop where
  meas : Measurable r
  pos : ∀ t, 0 ≤ r t
  cap : ∀ t, r t ≤ 2*R t
  mass : (∫ t, r t) = 1

private theorem Trial.int (a : Trial R r) : Integrable r :=
  Integrable.of_integral_ne_zero (a.mass.trans_ne one_ne_zero)

private theorem Trial.diff (a : Trial R r) (d : State n q p k R) : Perturb R (r-R) := by
  refine ⟨a.meas.sub d.continuous.measurable,fun t => ?_,?_⟩
  · rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
    constructor <;> linarith [a.pos t,a.cap t]
  · rw [integral_sub' a.int d.int,a.mass,d.mass,sub_self]

private theorem Perturb.int (a : Perturb R u) (d : State n q p k R) : Integrable u :=
  d.int.mono' a.meas.aestronglyMeasurable (ae_of_all _ a.cap)

private theorem Perturb.bound (a : Perturb R u) (d : State n q p k R) : Bdd u := by
  obtain ⟨C,h⟩ := d.bound
  exact ⟨C,fun t => (a.cap t).trans ((le_abs_self _).trans (h t))⟩

private theorem Perturb.col (a : Perturb R u) (d : State n q p k R) (t : ℝ) :
    Integrable (fun z => k z * u (t+z)) := by
  obtain ⟨_,b⟩ := a.bound d
  exact (reverse_split k d.error (a.int d) a.meas b t).1

private theorem Perturb.dom (a : Perturb R u) (d : State n q p k R) (t) :
    ‖potential k u t‖ ≤ potential k R t := by
  apply norm_integral_le_of_norm_le (d.column t)
  filter_upwards with z
  rw [norm_mul,Real.norm_of_nonneg (d.nn _)]
  exact mul_le_mul_of_nonneg_left (a.cap _) (d.nn _)

private theorem Perturb.split (a : Perturb R u) (d : State n q p k R) (t) :
    potential k u t = prim u t + revConv (LeftEdge.residual k) u t := by
  obtain ⟨_,b⟩ := a.bound d
  exact (reverse_split k d.error (a.int d) a.meas b t).2

private theorem Perturb.mv (a : Perturb R u) (d : State n q p k R) : Measurable (potential k u) := by
  rw [show potential k u = _ from funext (a.split d)]
  refine (prim_cont (a.int d)).measurable.add ?_
  have m : Measurable (Function.uncurry fun t z => LeftEdge.residual k z * u (t+z)) :=
    (d.measurable.comp measurable_snd).mul (a.meas.comp (measurable_fst.add measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

private theorem Trial.col (a : Trial R r) (d : State n q p k R) (t) :
    Integrable (fun z => k z * r (t+z)) := by
  refine (((a.diff d).col d t).add (d.column t)).congr (ae_of_all _ fun z => ?_)
  simp [mul_sub]

private theorem Trial.delta (a : Trial R r) (d : State n q p k R) (t) :
    potential k (r-R) t = potential k r t - potential k R t := by
  simp only [potential,revConv,Pi.sub_apply,mul_sub,integral_sub (a.col d t) (d.column t)]

private theorem Trial.mv (a : Trial R r) (d : State n q p k R) : Measurable (potential k r) := by
  have e : potential k r = potential k (r-R) + potential k R :=
    funext fun t => by rw [Pi.add_apply,a.delta d,sub_add_cancel]
  rw [e]
  exact ((a.diff d).mv d).add d.contB.measurable

private theorem shape_half {a b : ℝ} (t : ℝ) :
    (min (a/2) (b/2)) * (shape a b t * |t|) ≤ shape (a/2) (b/2) t := by
  let y := b/2 * max t 0 - a/2 * min t 0
  have q : min (a/2) (b/2) * |t| ≤ exp y := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp y))
    rcases le_total t 0 with l|l
    · rw [abs_of_nonpos l]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (neg_nonneg.mpr l)).trans_eq
        (by unfold y;rw [max_eq_right l,min_eq_left l];ring)
    · rw [abs_of_nonneg l]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) l).trans_eq
        (by unfold y;rw [max_eq_left l,min_eq_right l];ring)
  calc
    _ = shape a b t * (min (a/2) (b/2) * |t|) := by ring
    _ ≤ shape a b t * exp y := mul_le_mul_of_nonneg_left q (exp_pos _).le
    _ = _ := by unfold shape y; rw [← exp_add]; congr 1; ring

private theorem moment_of_shape {a b C : ℝ} (pa : 0 < a) (pb : 0 < b)
    (m : Measurable u) (h : ∀ t, ‖u t‖ ≤ C * shape a b t) :
    Integrable (fun t => u t * |t|) := by
  let c := min (a/2) (b/2)
  have cp : 0 < c := lt_min (half_pos pa) (half_pos pb)
  have pc : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (exp_pos _)
  apply ((shape_integrable (half_pos pa) (half_pos pb)).const_mul (C/c)).mono'
    (m.mul (show Measurable (abs : ℝ → ℝ) from continuous_abs.measurable)).aestronglyMeasurable
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (abs_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (h t) (abs_nonneg _)).trans ?_
  rw [mul_assoc,div_mul_eq_mul_div]
  exact (le_div_iff₀ cp).mpr (by
    convert! mul_le_mul_of_nonneg_left (shape_half (a := a) (b := b) t) pc using 1
    ring)

private theorem rho_moment (d : ProfileFacts n α f) :
    Integrable (fun t => edgeRho n f t * |t|) := by
  obtain ⟨_,p,_,_,h⟩ := d.right_decay
  exact moment_of_shape d.pn p d.cr.measurable (fun t => (Real.norm_of_nonneg (d.pr t).le).trans_le (h t))

private def tailCost (R : ℝ → ℝ) (t : ℝ) :=
  if t ≤ 0 then prim R t else ∫ x in Ioi t, R x

private theorem tailCost_integrable (d : ProfileFacts n α f) : Integrable (tailCost (edgeRho n f)) := by
  let R := edgeRho n f
  have c : Continuous (prim R) := prim_cont d.ir
  have e (t) : (∫ x in Ioi t, R x) = 1-prim R t := by
    rw [eq_sub_iff_add_eq,add_comm,prim,← integral_Iic_eq_integral_Iio,
      intervalIntegral.integral_Iic_add_Ioi d.ir.integrableOn d.ir.integrableOn]
    exact d.mass
  have m : Measurable (tailCost R) := by
    unfold tailCost
    simp_rw [e]
    exact Measurable.ite measurableSet_Iic c.measurable (measurable_const.sub c.measurable)
  obtain ⟨δ,pδ,C,pC,h⟩ := d.right_decay
  let A := max (C/(n:ℝ)) (C/δ)
  refine ((shape_integrable d.pn pδ).const_mul A).mono' m.aestronglyMeasurable ?_
  filter_upwards with t
  rcases le_or_gt t 0 with l|l
  · rw [tailCost,ite_eq_left l,shape,min_eq_left l,max_eq_right l,mul_zero,sub_zero,prim,← integral_Iic_eq_integral_Iio]
    apply le_trans (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic d.pn t).const_mul C) ?_)
    · rw [integral_const_mul,integral_exp_mul_Iic d.pn]
      exact (show C * (exp ((n:ℝ)*t)/n) = C/n * exp ((n:ℝ)*t) by ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      have px := (mem_Iic.mp hx).trans l
      rw [Real.norm_of_nonneg (d.pr _).le]
      exact (h x).trans_eq (by rw [shape,min_eq_left px,max_eq_right px,mul_zero,sub_zero])
  · rw [tailCost,ite_eq_right (not_le.mpr l),shape,min_eq_right l.le,max_eq_left l.le,mul_zero]
    have r := neg_lt_zero.mpr pδ
    apply le_trans (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi r t).const_mul C) ?_)
    · rw [integral_const_mul,integral_exp_mul_Ioi r,zero_sub]
      exact (show C * (-exp (-δ*t)/ -δ) = C/δ * exp (-(δ*t)) by rw [neg_mul];ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have px := (l.trans (mem_Ioi.mp hx)).le
      rw [Real.norm_of_nonneg (d.pr _).le]
      exact (h x).trans_eq (by rw [shape,min_eq_right px,max_eq_left px,mul_zero,zero_sub,neg_mul])

private theorem Perturb.prim_dom (a : Perturb R u) (d : State n q p k R) (t) :
    ‖prim u t‖ ≤ tailCost R t := by
  have i := a.int d
  rw [tailCost]
  split
  · exact norm_integral_le_of_norm_le d.int.integrableOn (ae_of_all _ a.cap)
  · have e : prim u t = -(∫ x in Ioi t, u x) := by
      rw [eq_neg_iff_add_eq_zero,prim,← integral_Iic_eq_integral_Iio,
        intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn,a.mass]
    rw [e,norm_neg]
    exact norm_integral_le_of_norm_le d.int.integrableOn (ae_of_all _ a.cap)

private def major (k R : ℝ → ℝ) (t : ℝ) :=
  tailCost R t + revConv (fun z => ‖LeftEdge.residual k z‖) R t

private theorem major_int (d : ProfileFacts n α f) :
    Integrable (major (edgeLag n α) (edgeRho n f)) :=
  (tailCost_integrable d).add
    (rev_prod d.err.norm (state d).measurable.norm d.ir d.cr.measurable).integral_prod_left

private theorem Perturb.major (a : Perturb R u) (d : State n q p k R) (t) :
    ‖potential k u t‖ ≤ Comparison.major k R t := by
  obtain ⟨C,c⟩ := d.bound
  rw [a.split d]
  refine (norm_add_le _ _).trans (add_le_add (a.prim_dom d _) ?_)
  exact norm_integral_le_of_norm_le
    (d.error.norm.mul_bdd (d.continuous.measurable.comp
      (measurable_const.add measurable_id)).aestronglyMeasurable (ae_of_all _ fun _ => c _))
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (a.cap _) (norm_nonneg _))

private theorem Perturb.iv (d : ProfileFacts n α f) (a : Perturb (edgeRho n f) u) :
    Integrable (potential (edgeLag n α) u) :=
  (major_int d).mono' (a.mv (state d)).aestronglyMeasurable (ae_of_all _ (a.major (state d)))

private def variance (R u : ℝ → ℝ) := ∫ t, u t ^ 2 / R t

private theorem Perturb.test (a : Perturb R u) (d : State n q p k R) :
    Integrable (fun t => u t ^ 2 / R t) ∧
    ∃ X : Line, X =ᵐ[volume] (fun t => u t / √(R t)) ∧ ‖X‖ ^ 2 = variance R u := by
  have i : Integrable (fun t => u t ^ 2 / R t) := by
    apply d.int.mono' (show Measurable (fun t => u t ^ 2 / R t) from
      (a.meas.pow_const _).div d.continuous.measurable).aestronglyMeasurable
    filter_upwards with t
    have p := d.positive t
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ p,← sq,← sq_abs (u t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (a.cap t) _
  have j (t) : (u t / √(R t)) ^ 2 = u t ^ 2 / R t := by
    rw [div_pow,Real.sq_sqrt (d.positive t).le]
  have m := (memLp_two_iff_integrable_sq (f := fun t => u t / √(R t))
    (a.meas.div d.continuous.measurable.sqrt).aestronglyMeasurable).mpr
    (i.congr (ae_of_all _ fun t => (j t).symm))
  refine ⟨i,m.toLp _,m.coeFn_toLp,?_⟩
  rw [Riesz.sq_norm,variance]
  exact integral_congr_ae (m.coeFn_toLp.mono (fun t h => by dsimp only; rw [h,j]))

variable {T : Op} {U X Y : Line}

private theorem Perturb.small (a : Perturb R u) (d : State n q p k R) :
    0 ≤ variance R u ∧ variance R u ≤ 1 := by
  obtain ⟨i,X,_,e⟩ := a.test d
  refine ⟨e ▸ sq_nonneg _,?_⟩
  unfold variance
  rw [← d.mass]
  apply integral_mono i d.int
  intro t
  dsimp only
  rw [div_le_iff₀ (d.positive t),← sq,← sq_abs (u t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (a.cap t) _

private theorem test_identity (d : State n q p k R) (act : Riesz.Represents T (kernel q k R))
    (root : U =ᵐ[volume] fun t => √(R t)) (a : Perturb R u)
    (iv : Integrable v) (mv : Measurable v) (bv : Bdd v)
    (hx : X =ᵐ[volume] fun t => u t / √(R t))
    (hy : Y =ᵐ[volume] fun t => v t / weight q k R t) (c : ℝ) :
    ⟪X,projectedOp c U T Y⟫ = c * ∫ t, potential k u t * v t := by
  have e : ⟪X,U⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def,← a.mass]
    refine integral_congr_ae ?_
    filter_upwards [hx,root] with t ht hu
    rw [Real.inner_apply,ht,hu]
    exact div_mul_cancel₀ _ (sqrt_pos.mpr (d.positive t)).ne'
  obtain ⟨C,h⟩ := test_row d act iv mv bv hy
  have w : ⟪X,T Y⟫ = ∫ t, potential k u t * v t := by
    obtain ⟨_,l⟩ := a.bound d
    obtain ⟨_,b⟩ := bv
    obtain ⟨_,i,j⟩ := pairing d.error d.measurable (a.int d) a.meas l iv mv b a.mass
    rw [MeasureTheory.L2.inner_def,← j]
    have e' : (∫ t, u t*C) = 0 := by rw [integral_mul_const,a.mass,zero_mul]
    conv_rhs => rw [← add_zero (∫ t, _),← e',← integral_add i ((a.int d).mul_const C)]
    refine integral_congr_ae ?_
    filter_upwards [hx,h] with t ht hu
    rw [Real.inner_apply,ht,hu,← mul_assoc,div_mul_cancel₀ _
      (sqrt_pos.mpr (d.positive t)).ne',mul_add]
  change ⟪X,c • (T Y - (‖U‖^2)⁻¹ • (⟪U,T Y⟫ • U))⟫ = _
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    e,mul_zero,mul_zero,sub_zero,w]

private def dual (q : ℝ) (k R u : ℝ → ℝ) (t : ℝ) :=
  potential k R t ^ (q-1) * potential k u t

private theorem dual_dom (a : Perturb R u) (d : State n q p k R) (t : ℝ) :
    ‖dual q k R u t‖ ≤ power q k R t := by
  rw [dual,norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos (d.posB t) _).le]
  apply (mul_le_mul_of_nonneg_left (a.dom d t) (rpow_pos_of_pos (d.posB t) _).le).trans_eq
  rw [rpow_sub_one (d.posB t).ne',div_mul_cancel₀ _ (d.posB t).ne']
  rfl

private theorem dual_bdd (d : State n q p k R) (a : Perturb R u) : Bdd (dual q k R u) := by
  obtain ⟨C,c⟩ := d.cap
  exact ⟨C,fun t => (dual_dom a d t).trans ((le_abs_self _).trans (c t))⟩

private theorem dual_meas (d : State n q p k R) (a : Perturb R u) :
    Measurable (dual q k R u) :=
  (d.contB.measurable.pow_const _).mul (a.mv d)

private theorem dual_int (d : ProfileFacts n α f) (a : Perturb (edgeRho n f) u) :
    Integrable (dual (α/((n:ℝ)-α)) (edgeLag n α) (edgeRho n f) u) := by
  let q := α/((n:ℝ)-α)
  let R := edgeRho n f
  let k := edgeLag n α
  have s := state d
  have m : AEStronglyMeasurable (dual q k R u) volume := (dual_meas s a).aestronglyMeasurable
  have b : Tendsto (fun t => potential k R t ^ (q-1)) atTop (𝓝 1) := by
    simpa only [one_rpow] using! d.far.rpow_const (p := q-1) (Or.inl one_ne_zero)
  obtain ⟨A,w⟩ := eventually_atTop.mp (b.eventually (gt_mem_nhds one_lt_two))
  have l : IntegrableOn (dual q k R u) (Iio A) :=
    (s.low A).mono' (m.mono_measure Measure.restrict_le_self) (ae_of_all _ (dual_dom a s))
  have h : IntegrableOn (dual q k R u) (Ici A) := by
    apply (((a.iv d).norm.const_mul 2).integrableOn).mono' (m.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [dual,norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos (s.posB t) _).le]
    exact mul_le_mul_of_nonneg_right (w t ht).le (norm_nonneg _)
  simpa only [Iio_union_Ici,integrableOn_univ] using l.union h

private def quadratic (q : ℝ) (k R u : ℝ → ℝ) :=
  ∫ t, potential k u t * dual q k R u t

private theorem dual_test (d : State n q p k R) (a : Perturb R u)
    (i : Integrable (potential k u)) :
    Integrable (fun t => potential k u t * dual q k R u t) ∧
    ∃ Y : Line, Y =ᵐ[volume] (fun t => dual q k R u t / weight q k R t) ∧
      ‖Y‖ ^ 2 = quadratic q k R u := by
  obtain ⟨_,b⟩ := dual_bdd d a
  have j : Integrable (fun t => potential k u t * dual q k R u t) :=
    i.mul_bdd (dual_meas d a).aestronglyMeasurable (ae_of_all _ b)
  have e (t) : (dual q k R u t / weight q k R t) ^ 2 = potential k u t * dual q k R u t := by
    have z := d.posB t
    rw [weight,div_pow,← rpow_mul_natCast z.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,dual]
    have w := rpow_pos_of_pos z (q-1)
    field_simp
  have m := (memLp_two_iff_integrable_sq (f := fun t => dual q k R u t / weight q k R t)
    ((dual_meas d a).div (d.contB.measurable.pow_const _)).aestronglyMeasurable).mpr
    (j.congr (ae_of_all _ fun t => (e t).symm))
  refine ⟨j,m.toLp _,m.coeFn_toLp,?_⟩
  rw [Riesz.sq_norm,quadratic]
  exact integral_congr_ae (m.coeFn_toLp.mono (fun t h => by dsimp only;rw [h,e]))

private def phase (R : ℝ → ℝ) (W : Line) (u : ℝ → ℝ) := ∫ t, (u t/√(R t))*W t

private structure Transverse (n : ℕ) (q p : ℝ) (k R : ℝ → ℝ) (W : Line) (D K : ℝ) : Prop where
  base : State n q p k R
  nn : 0 ≤ D
  gt : 1 < K
  lt : D*K < 1
  off : ∀ u, Perturb R u → phase R W u = 0 →
    p*q * quadratic q k R u ≤ D^2 * variance R u
  motion : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (probe R W (slide R (-ε)) < probe R W R ∧ probe R W R < probe R W (slide R ε)) ∨
    (probe R W (slide R ε) < probe R W R ∧ probe R W R < probe R W (slide R (-ε)))

private theorem direction_bound (d : ProfileFacts n α f)
    {D : ℝ} {W : Line} :
    let q := α/((n:ℝ)-α)
    let p := (n:ℝ)*(q+1)
    let R := edgeRho n f
    let k := edgeLag n α
    Riesz.Represents T (kernel q k R) → (U =ᵐ[volume] fun t => √(R t)) →
    (∀ X Y : Line, ⟪X,W⟫ = 0 → ⟪X,projectedOp (√(p*q)) U T Y⟫ ≤ D * (‖X‖*‖Y‖)) →
    ∀ u, Perturb R u → phase R W u = 0 →
      p*q * quadratic q k R u ≤ D^2 * variance R u := by
  intro q p R k act root gap u a b
  have s := state d
  obtain ⟨_,X,hx,j⟩ := a.test s
  obtain ⟨_,Y,hy,m⟩ := dual_test s a (a.iv d)
  have t : ⟪X,W⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def,← b,phase]
    refine integral_congr_ae ?_
    filter_upwards [hx] with z hz
    rw [Real.inner_apply,hz]
  have v := gap X Y t
  rw [test_identity s act root a (dual_int d a) (dual_meas s a) (dual_bdd s a) hx hy] at v
  change √(p*q) * quadratic q k R u ≤ _ at v
  rw [← m,← j]
  rw [← m] at v
  have pq : 0 < p*q := mul_pos (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq
  rcases (norm_nonneg Y).eq_or_lt with y|y
  · rw [← y,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity
  have g : √(p*q)*‖Y‖ ≤ D*‖X‖ :=
    le_of_mul_le_mul_right (by rw [mul_assoc (√(p*q)),← sq,mul_assoc D]; exact v) y
  have v := pow_le_pow_left₀ (by positivity) g 2
  rwa [mul_pow,mul_pow,sq_sqrt pq.le] at v

private theorem transverse (d : ProfileFacts n α f) (a : Stable n α f) :
    let q := α/((n:ℝ)-α)
    ∃ W D K, Transverse n q ((n:ℝ)*(q+1)) (edgeLag n α) (edgeRho n f) W D K := by
  intro q
  let p := (n:ℝ)*(q+1)
  let R := edgeRho n f
  let k := edgeLag n α
  obtain ⟨M,ac,_,T,U,act,root,val⟩ := d.realization
  obtain ⟨N,na,w⟩ := a.2.2.2.2.2
  let _ := ProfileFacts.prob d
  obtain rfl := action_unique ac na
  have sv : ((projectedOp (√(p*q)) U T).singularValue 1 : ℝ) < 1 := by
    rw [val]
    nlinarith [(ProfileFacts.gap d ac w).2.1]
  obtain ⟨W,D,K,nn,hk,ll,gap⟩ := gap_vector _ sv
  refine ⟨W,D,K,state d,nn,hk,ll,direction_bound d act root gap,?_⟩
  have j := state d
  obtain ⟨l,h,win⟩ := window_exists q hk
  have sh := slide_near j d.uniform_log win.left win.right
  let F := fun z => probe R W (slide R z)
  have inj (z w : ℝ) (e : Close l h R (slide R z)) (g : Close l h R (slide R w))
      (m : F z = F w) : z = w := by
    apply d.translates_distinct d
    obtain ⟨X,Y,x,y,u,v⟩ := tests (j.slide z) (j.slide w) j d.pq win e g
    have r := gap X Y ((probe_sub (j.slide z) (j.slide w) j e g W x).trans (sub_eq_zero.mpr m))
    rw [tested (j.slide z) (j.slide w) j act root x y] at r
    have hX : X = 0 := norm_eq_zero.mp (force_zero
      (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq hk nn ll u v r)
    apply (Continuous.ae_eq_iff_eq volume (j.slide z).continuous (j.slide w).continuous).mp
    rw [hX] at x
    filter_upwards [x,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht hi
    rw [hi,testX] at ht
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right
      (sqrt_pos.mpr (j.positive t)).ne')
  obtain ⟨x,y,⟨hx,hy⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp sh
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hx))] with ε pe hi lo
  have u : 0 < ε := pe
  have z := neg_lt_zero.mpr u
  have t := (z.trans u).le
  have cl : ∀ s ∈ Icc (-ε) ε, Close l h R (slide R s) :=
    fun _ hs => e (Icc_subset_Ioo (by linarith : x < -ε) hi hs)
  have c : ContinuousOn F (Icc (-ε) ε) := fun _ _ => probe_limit j W j.slide
    (eventually_mem_nhdsWithin.mono (fun w hw => cl w hw))
    (fun t => (j.continuous.comp (continuous_id.add continuous_const)).continuousWithinAt)
  have i : InjOn F (Icc (-ε) ε) := fun x hx y hy => inj x y (cl x hx) (cl y hy)
  have a := left_mem_Icc.mpr t
  have b := right_mem_Icc.mpr t
  have m : (0:ℝ) ∈ Icc (-ε) ε := ⟨z.le,u.le⟩
  rw [show probe (edgeRho n f) W (edgeRho n f) = F 0 by
    have e0 : slide R 0 = R := funext fun _ => by simp [slide]
    unfold F;rw [e0] ]
  exact (c.strictMonoOn_of_injOn_Icc' t i).imp (fun o => ⟨o a m z,o m b u⟩)
    (fun o => ⟨o m b u,o a m z⟩)

private theorem bounded_primitive (d : State n q p k R) :
    ∃ C, ∀ t, ‖prim (power q k R) t‖ ≤ prim (power q k R) 0 + C*|t| := by
  obtain ⟨C,c⟩ := d.cap
  let S := power q k R
  have pr (t) : 0 ≤ S t := (rpow_pos_of_pos (d.posB t) _).le
  refine ⟨C,fun t => ?_⟩
  have w := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := t) (f := S) (fun x _ => c x)
  rw [← intervalIntegral.integral_Iio_sub_Iio' (d.low _) (d.low _)] at w
  rw [Real.norm_eq_abs] at w
  have e := le_trans (le_abs_self _) w
  rw [Real.norm_of_nonneg (show 0 ≤ prim S t from integral_nonneg (fun x => pr x))]
  change prim S t ≤ prim S 0 + _
  change prim S t - prim S 0 ≤ _ at e
  rw [sub_zero] at e
  linarith

private theorem prim_int (d : ProfileFacts n α f) :
    let S := power (α/((n:ℝ)-α)) (edgeLag n α) (edgeRho n f)
    Integrable (fun t => edgeRho n f t * prim S t) := by
  intro S
  obtain ⟨C,c⟩ := bounded_primitive (state d)
  have m := (d.cr.mul (continuous_prim (state d).low)).aestronglyMeasurable (μ := volume)
  refine ((d.ir.mul_const (prim S 0)).add ((rho_moment d).mul_const C)).mono' m ?_
  filter_upwards with t
  rw [norm_mul,Real.norm_of_nonneg (d.pr _).le]
  exact (mul_le_mul_of_nonneg_left (c t) (d.pr t).le).trans_eq (by simp only [Pi.add_apply,S]; ring)

private theorem weighted_primitive (d : State n q p k R) (a : Perturb R u)
    (i : Integrable (fun t => R t * prim (power q k R) t)) :
    let S := power q k R
    Integrable (fun t => u t * prim S t) ∧
    (∫ t, u t * prim S t) = -(∫ t, prim u t * S t) := by
  intro S
  have iu := a.int d
  have pos (t) : 0 ≤ S t := (rpow_pos_of_pos (d.posB t) _).le
  have l : Integrable (fun t => ‖u t‖ * prim S t) := by
    refine i.mono' (a.meas.norm.mul (continuous_prim d.low).measurable).aestronglyMeasurable ?_
    filter_upwards with t
    have nn : 0 ≤ prim S t := integral_nonneg (fun _ => pos _)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) nn)]
    exact mul_le_mul_of_nonneg_right (a.cap _) nn
  let A : Set (ℝ × ℝ) := {w | w.2 < w.1}
  have m : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have h : Integrable (Function.uncurry fun t s => if s < t then u t * S s else 0)
      (volume.prod volume) := by
    refine (integrable_prod_iff (((a.meas.comp measurable_fst).mul
      (d.pow_cont.measurable.comp measurable_snd)).indicator m).aestronglyMeasurable).mpr ?_
    constructor
    · filter_upwards with t
      exact ((d.low t).integrable_indicator measurableSet_Iio).const_mul (u t) |>.congr
        (ae_of_all _ fun s => by simp only [A, Set.indicator, mem_ofPred_eq, mem_Iio]; split <;> simp)
    · refine l.congr (ae_of_all _ fun t => ?_)
      dsimp only [prim]
      rw [← integral_const_mul,← integral_indicator measurableSet_Iio]
      apply integral_congr_ae
      filter_upwards with s
      change (Iio t).indicator _ s = ‖(if s < t then u t * S s else 0)‖
      rw [Set.indicator]
      simp only [mem_Iio]
      split
      · rw [norm_mul,Real.norm_of_nonneg (pos _)]
      · rw [norm_zero]
  have e (t : ℝ) : u t * prim S t = ∫ s, if s < t then u t * S s else 0 := by
    rw [prim,← integral_const_mul,← integral_indicator measurableSet_Iio]
    rfl
  have r (s) : (∫ t in Ioi s, u t) = -prim u s := by
    rw [eq_neg_iff_add_eq_zero,add_comm,prim,← integral_Iic_eq_integral_Iio,
      intervalIntegral.integral_Iic_add_Ioi iu.integrableOn iu.integrableOn,a.mass]
  simp_rw [e]
  refine ⟨h.integral_prod_left,?_⟩
  rw [integral_integral_swap h,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change (∫ t, (Ioi s).indicator (fun t => u t * S s) t) = -(prim u s * S s)
  rw [integral_indicator measurableSet_Ioi,integral_mul_const,r,neg_mul]

private theorem first_order (d : ProfileFacts n α f) (a : Perturb (edgeRho n f) u) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let R := edgeRho n f
    let S := power q k R
    Integrable (fun t => u t * log (f t)) ∧
    Integrable (fun t => potential k u t * S t) ∧
    (∫ t, u t * log (f t)) = (n:ℝ)*(q+1) * ∫ t, potential k u t * S t := by
  intro q k R S
  let g := LeftEdge.residual k
  have s := state d
  have iu := a.int s
  have mv : Measurable S := s.pow_cont.measurable
  obtain ⟨C,b⟩ := s.cap
  obtain ⟨ip,w⟩ := weighted_primitive s a (prim_int d)
  have j : Integrable (revConv g u) :=
    (rev_prod d.err s.measurable iu a.meas).integral_prod_left
  have ic : Integrable (fun t => revConv g u t * S t) :=
    j.mul_bdd mv.aestronglyMeasurable (ae_of_all _ b)
  have iq : Integrable (fun t => prim u t * S t) := by
    have m : Integrable (prim u) := (tailCost_integrable d).mono'
      (prim_cont iu).aestronglyMeasurable (ae_of_all _ (a.prim_dom s))
    exact m.mul_bdd mv.aestronglyMeasurable (ae_of_all _ b)
  have id : Integrable (fun t => u t * conv g S t) := by
    have h := (iu.mul_prod d.err).mul_bdd
      (mv.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun w => b (w.1-w.2))
    refine h.integral_prod_left.congr (ae_of_all _ fun t => ?_)
    dsimp only [conv]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
  let p := (n:ℝ)*(q+1)
  have left (t) : u t * log (f t) = p * (-(u t * prim S t) + u t * conv g S t) := by
    rw [show log (f t) = p * (-prim S t + conv g S t) from d.logEq t]
    ring
  have right (t) : potential k u t * S t = prim u t * S t + revConv g u t * S t := by
    rw [a.split s,add_mul]
  simp_rw [left,right]
  refine ⟨(ip.neg.add id).const_mul p,iq.add ic,?_⟩
  rw [integral_const_mul,integral_add iq ic]
  erw [integral_add ip.neg id]
  simp only [Pi.neg_apply,integral_neg,w,neg_neg]
  rw [reverse_pairing d.err s.measurable iu a.meas mv b]

/-- A Taylor bound valid on either side of the center. -/
private theorem upper_taylor {F G H : ℝ → ℝ} {x y C : ℝ}
    (der : ∀ t ∈ uIcc y x, HasDerivAt F (G t) t ∧ HasDerivAt G (H t) t ∧ H t ≤ C) :
    F x - F y ≤ G y * (x-y) + (C/2) * (x-y)^2 := by
  let J := fun t => F t + (x-t)*G t + C/2 * (x-t)^2
  let L := fun t => (x-t)*(H t-C)
  have e (t) (ht : t ∈ uIcc y x) : HasDerivAt J (L t) t := by
    obtain ⟨f,g,_⟩ := der _ ht
    have k := (hasDerivAt_id' t).const_sub x
    convert (f.add (k.mul g)).add ((k.pow 2).const_mul (C/2)) using 1
    all_goals first | rfl | (unfold L; ring)
  have c : ContinuousOn J (uIcc y x) :=
    fun t ht => (e t ht).continuousAt.continuousWithinAt
  have j : J x ≤ J y := by
    rcases lt_trichotomy x y with h|h|h
    · rw [uIcc_of_ge h.le] at der e c
      obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope J L h c
        (fun t ht => e _ (Ioo_subset_Icc_self ht))
      have m := (der t (Ioo_subset_Icc_self ht)).2.2
      have v : 0 ≤ L t := mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ht.1.le) (sub_nonpos.mpr m)
      rw [eq,le_div_iff₀ (sub_pos.mpr h),zero_mul] at v
      exact sub_nonneg.mp v
    · rw [h]
    · rw [uIcc_of_le h.le] at der e c
      obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope J L h c
        (fun t ht => e _ (Ioo_subset_Icc_self ht))
      have m := (der t (Ioo_subset_Icc_self ht)).2.2
      have v : L t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr ht.2.le) (sub_nonpos.mpr m)
      rw [eq,div_le_iff₀ (sub_pos.mpr h),zero_mul] at v
      exact sub_nonpos.mp v
  dsimp [J] at j
  linarith

private theorem entropy_scalar {x y K : ℝ} (b : 0 < y) (a : 0 ≤ x)
    (h : x ≤ K*y) (hk : 1 < K) :
    x * log x - y * log y ≥ (log y + 1) * (x-y) + (1/(2*K)) * ((x-y)^2/y) := by
  have k := zero_lt_one.trans hk
  rcases a.eq_or_lt with rfl|u
  · simp only [zero_mul,zero_sub,neg_sq]
    field_simp
    nlinarith
  have j := upper_taylor (F := fun t => -(t*log t)) (G := fun t => -(log t + 1))
    (H := fun t => -t⁻¹) (x := x) (y := y) (C := -(K*y)⁻¹) (by
      intro t ht
      have p := lt_of_lt_of_le (lt_min b u) ht.1
      have m := ht.2.trans (max_le (le_mul_of_one_le_left b.le hk.le) h)
      exact ⟨(hasDerivAt_mul_log p.ne').neg,((hasDerivAt_log p.ne').add_const 1).neg,
        neg_le_neg (by simpa only [one_div] using one_div_le_one_div_of_le p m)⟩)
  have z : (1/(2*K)) * ((x-y)^2/y) = -(-(K*y)⁻¹ / 2 * (x-y)^2) := by
    field_simp
  rw [z]
  linarith

variable {K l h : ℝ}

private theorem Window.energy_scalar (w : Window q K l h) (qp : 0 < q)
    {x y : ℝ} (b : 0 < y) (a : l*y ≤ x ∧ x ≤ h*y) :
    x^(q+1) - y^(q+1) ≤ (q+1) * (x-y) * y^q +
      (q+1)*q*K/2 * ((x-y)*(y^(q-1)*(x-y))) := by
  have j := upper_taylor (F := fun t => t^(q+1)) (G := fun t => (q+1)*t^q)
    (H := fun t => (q+1)*(q*t^(q-1))) (x := x) (y := y) (C := (q+1)*q*K*y^(q-1)) (by
      intro t ht
      have m := (le_min (mul_le_of_le_one_left b.le w.left.le) a.1).trans ht.1
      have g := ht.2.trans (max_le (le_mul_of_one_le_left b.le w.right.le) a.2)
      have pt := (mul_pos w.pos b).trans_le m
      have z := w.slope (t/y) ⟨(le_div_iff₀ b).mpr m,(div_le_iff₀ b).mpr g⟩
      rw [Real.div_rpow pt.le b.le,div_le_iff₀ (rpow_pos_of_pos b _)] at z
      refine ⟨?_,(hasDerivAt_rpow_const (Or.inl pt.ne')).const_mul (q+1),?_⟩
      · simpa using (hasDerivAt_rpow_const (p := q+1) (Or.inl pt.ne'))
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left z
          (mul_nonneg (by positivity : 0 ≤ q+1) qp.le))
  convert j using 1
  ring

/-- Relative energy and relative entropy are nonnegative pointwise. -/
private def surplus (q : ℝ) (x y : ℝ) :=
  x^(q+1) - y^(q+1) - (q+1) * (x-y) * y^q

private def loss (x y : ℝ) := x * log x - y * log y - (log y + 1) * (x-y)

private theorem loss_nonneg {x y : ℝ} (px : 0 ≤ x) (py : 0 < y) :
    0 ≤ loss x y ∧ loss x y ≤ (x-y)^2/y := by
  rcases px.eq_or_lt with rfl | x1
  · unfold loss
    simp only [zero_mul,zero_sub,neg_sq]
    constructor <;> field_simp <;> nlinarith
  have e := (le_div_iff₀ x1).mp (show log (y/x) + 1 ≤ y/x from
    by linarith [log_le_sub_one_of_pos (div_pos py x1)])
  have h := (le_div_iff₀ py).mp (show log (x/y) + 1 ≤ x/y from
    by linarith [log_le_sub_one_of_pos (div_pos x1 py)])
  rw [log_div py.ne' x1.ne'] at e
  rw [log_div x1.ne' py.ne'] at h
  unfold loss
  constructor
  · linarith
  · rw [le_div_iff₀ py]
    nlinarith only [mul_le_mul_of_nonneg_left h x1.le]

private theorem surplus_pos {x y : ℝ} (px : 0 < x) (py : 0 < y) (pq : 0 < q) :
    0 ≤ surplus q x y := by
  have j := upper_taylor (F := fun t => -t^(q+1)) (G := fun t => -((q+1)*t^q))
    (H := fun t => -((q+1)*(q*t^(q-1)))) (x := x) (y := y) (C := 0) (by
      intro t ht
      have pt := lt_of_lt_of_le (lt_min py px) ht.1
      refine ⟨?_,((hasDerivAt_rpow_const (Or.inl pt.ne')).const_mul (q+1)).neg,by
        exact neg_nonpos.mpr (by positivity)⟩
      simpa using! (hasDerivAt_rpow_const (p := q+1) (Or.inl pt.ne')).neg)
  unfold surplus
  linarith

private theorem strictly_gapped {D : ℝ} (hk : 1 < K) (hd : 0 ≤ D) (lt : D*K < 1) :
    0 < 1/(2*K) - (K/2)*D^2 := by
  have : 0 < K := zero_lt_one.trans hk
  rw [sub_pos,lt_div_iff₀ (by positivity)]
  nlinarith [sq_lt_sq' (show -1 < D*K by nlinarith) lt]

/-! ### Strict local optimality for the endpoint entropy functional -/

variable {D : ℝ} {W : Line}

/-- No lower bound on the density at large radius is needed. -/
private structure Admissible (l h : ℝ) (k R : ℝ → ℝ) (W : Line) (r : ℝ → ℝ) : Prop where
  trial : Trial R r
  cap : ∀ t, r t ≤ h * R t
  floor : ∀ t, l * potential k R t ≤ potential k r t
  section_eq : phase R W (r-R) = 0

private theorem base_admissible (d : State n q p k R) (w : Window q K l h) (W : Line) :
    Admissible l h k R W R := by
  refine ⟨⟨d.continuous.measurable,fun t => (d.positive t).le,
    fun t => le_mul_of_one_le_left (d.positive t).le one_le_two,d.mass⟩,
    fun t => le_mul_of_one_le_left (d.positive t).le w.right.le,
    fun t => mul_le_of_le_one_left (d.posB t).le w.left.le,?_⟩
  simp [phase]

private theorem Admissible.window (a : Admissible l h k R W r) (d : State n q p k R) :
    Close l h (potential k R) (potential k r) := by
  intro t
  refine ⟨a.floor _,?_⟩
  unfold potential revConv
  rw [← integral_const_mul]
  apply integral_mono (a.trial.col d t) ((d.column t).const_mul h)
  intro z
  dsimp only
  rw [mul_left_comm h]
  exact mul_le_mul_of_nonneg_left (a.cap _) (d.nn _)

private theorem loss_meas (mr : Measurable r) (mR : Measurable R) :
    Measurable (fun t => loss (r t) (R t)) := by
  exact ((mr.mul mr.log).sub (mR.mul mR.log)).sub
    ((mR.log.add measurable_const).mul (mr.sub mR))

private theorem surplus_meas (mr : Measurable r) (mR : Measurable R) :
    Measurable (fun t => surplus q (r t) (R t)) := by
  exact ((mr.pow_const _).sub (mR.pow_const _)).sub
    ((measurable_const.mul (mr.sub mR)).mul (mR.pow_const _))

private theorem Trial.entropy (a : Trial R r) (d : State n q p k R) (hk : 1 < K)
    (b : ∀ t, r t ≤ K * R t) :
    Integrable (fun t => loss (r t) (R t)) ∧
      1/(2*K) * variance R (r-R) ≤ ∫ t, loss (r t) (R t) := by
  have i := ((a.diff d).test d).1
  have j : Integrable (fun t => loss (r t) (R t)) := by
    apply i.mono' (loss_meas a.meas d.continuous.measurable).aestronglyMeasurable
    filter_upwards with t
    obtain ⟨u,v⟩ := loss_nonneg (a.pos t) (d.positive t)
    exact (Real.norm_of_nonneg u).trans_le v
  refine ⟨j,?_⟩
  rw [variance,← integral_const_mul]
  apply integral_mono (i.const_mul _) j
  intro t
  simp only [Pi.sub_apply,loss]
  linarith only [entropy_scalar (d.positive t) (a.pos t) (b t) hk]

private theorem surplus_bound (d : State n q p k R) (a : Admissible l h k R W r)
    (i : Integrable (potential k (r-R))) (qp : 0 < q) (w : Window q K l h) :
    Integrable (fun t => surplus q (potential k r t) (potential k R t)) ∧
      (∫ t, surplus q (potential k r t) (potential k R t)) ≤
      (q+1)*q*K/2 * quadratic q k R (r-R) := by
  have j := (dual_test d (a.trial.diff d) i).1
  have m := j.const_mul ((q+1)*q*K/2)
  have h (t) : surplus q (potential k r t) (potential k R t) ≤
      (q+1)*q*K/2 * (potential k (r-R) t * dual q k R (r-R) t) := by
    rw [dual,a.trial.delta d,surplus,sub_le_iff_le_add',mul_assoc (q+1) _ (potential k R t ^ q)]
    simpa only [mul_assoc] using w.energy_scalar qp (d.posB t) (a.window d t)
  have u : Integrable (fun t => surplus q (potential k r t) (potential k R t)) := by
    apply m.mono' (surplus_meas (a.trial.mv d) d.contB.measurable).aestronglyMeasurable
    filter_upwards with t
    have b := (mul_pos w.pos (d.posB t)).trans_le (a.floor t)
    exact (Real.norm_of_nonneg (surplus_pos b (d.posB t) qp)).trans_le (h t)
  refine ⟨u,?_⟩
  rw [quadratic,← integral_const_mul]
  exact integral_mono u m h

private def densityChange (n : ℕ) (R r : ℝ → ℝ) (t : ℝ) :=
  r t * log (r t) - R t * log (R t) - (n:ℝ)*t*(r t - R t)

private def potentialChange (q : ℝ) (k R r : ℝ → ℝ) (t : ℝ) :=
  potential k r t ^ (q+1) - potential k R t ^ (q+1)

private def cost (n : ℕ) (q : ℝ) (k R r : ℝ → ℝ) :=
  (∫ t, densityChange n R r t) - (n:ℝ) * ∫ t, potentialChange q k R r t

private theorem density_split (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r)
    (i : Integrable (fun t => loss (r t) (edgeRho n f t))) :
    let R := edgeRho n f
    Integrable (densityChange n R r) ∧
    (∫ t, densityChange n R r t) =
      (∫ t, loss (r t) (R t)) + ∫ t, (r-R) t * log (f t) := by
  intro R
  have u := a.diff (state d)
  have h := (first_order d u).1
  have b := (u.int (state d)).mul_const (log (area n)+1)
  have e (t) : densityChange n R r t = loss (r t) (R t) + (r-R) t * log (f t)
      + (r-R) t * (log (area n)+1) := by
    have v : log (R t) = (n:ℝ)*t + (log (area n) + log (f t)) := by
      unfold R edgeRho
      rw [log_mul (exp_pos _).ne' (mul_pos (area_pos d.dim) (d.pos t)).ne',log_exp,
        log_mul (area_pos d.dim).ne' (d.pos t).ne']
    simp only [densityChange,Pi.sub_apply,loss,v]
    ring
  refine ⟨((i.add h).add b).congr (ae_of_all _ fun t => (e t).symm),?_⟩
  simp_rw [e]
  erw [integral_add (i.add h) b]
  simp only [Pi.add_apply]
  rw [integral_add i h,integral_mul_const,u.mass,zero_mul,add_zero]

private theorem potential_split (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r)
    (i : Integrable (fun t => surplus (α/((n:ℝ)-α))
      (potential (edgeLag n α) r t) (potential (edgeLag n α) (edgeRho n f) t))) :
    let R := edgeRho n f
    let k := edgeLag n α
    let q := α/((n:ℝ)-α)
    Integrable (potentialChange q k R r) ∧
    (∫ t, potentialChange q k R r t) =
      (∫ t, surplus q (potential k r t) (potential k R t)) +
      (q+1) * ∫ t, potential k (r-R) t * power q k R t := by
  intro R k q
  have u := a.diff (state d)
  have h := (first_order d u).2.1
  have e (t) : potentialChange q k R r t = surplus q (potential k r t) (potential k R t)
      + (q+1) * (potential k (r-R) t * power q k R t) := by
    unfold potentialChange surplus power
    rw [a.delta (state d)]
    ring
  refine ⟨(i.add (h.const_mul _)).congr (ae_of_all _ fun t => (e t).symm),?_⟩
  simp_rw [e]
  rw [integral_add i (h.const_mul _),integral_const_mul]

private theorem coercive_scalar {A B V L s y : ℝ} (n : ℝ) (pn : 0 < n) (hk : 1 < K)
    (off : n*(q+1)*q*L ≤ D^2*V) (lo : 1/(2*K)*V ≤ A) (hi : B ≤ (q+1)*q*K/2 * L)
    (first : s = n*(q+1)*y) :
    (1/(2*K) - K/2*D^2)*V ≤ A+s-n*(B+(q+1)*y) := by
  have g := mul_le_mul_of_nonneg_left off (by linarith : 0 ≤ K/2)
  linarith only [lo,first,g,mul_le_mul_of_nonneg_left hi pn.le]

set_option maxHeartbeats 1000000 in
private theorem coercive (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (a : Admissible l h (edgeLag n α) (edgeRho n f) W r) :
    let R := edgeRho n f
    let k := edgeLag n α
    let q := α/((n:ℝ)-α)
    Integrable (densityChange n R r) ∧ Integrable (potentialChange q k R r) ∧
      (1/(2*K) - K/2*D^2)*variance R (r-R) ≤ cost n q k R r := by
  intro R k q
  have u := a.trial.diff (state d)
  obtain ⟨e,b⟩ := a.trial.entropy (state d) g.gt
    (fun t => (a.cap t).trans (mul_le_mul_of_nonneg_right w.cap (d.pr _).le))
  obtain ⟨i,j⟩ := surplus_bound (state d) a (Perturb.iv d u) d.pq w
  obtain ⟨x,v⟩ := density_split d a.trial e
  obtain ⟨y,z⟩ := potential_split d a.trial i
  refine ⟨x,y,?_⟩
  rw [cost,v,z]
  exact coercive_scalar _ d.pn g.gt (g.off _ u a.section_eq) b j (first_order d u).2.2

private theorem eq_of_variance_zero (a : Trial R r) (d : State n q p k R)
    (h : variance R (r-R) ≤ 0) : r =ᵐ[volume] R := by
  obtain ⟨_,X,e,b⟩ := (a.diff d).test d
  have z : X = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg X])
  rw [z] at e
  filter_upwards [e,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht hi
  rw [hi,Pi.sub_apply] at ht
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sqrt_pos.mpr (d.positive t)).ne')

private theorem trial_strict (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (a : Admissible l h (edgeLag n α) (edgeRho n f) W r) :
    let R := edgeRho n f
    let k := edgeLag n α
    let q := α/((n:ℝ)-α)
    cost n q k R r ≤ 0 → r =ᵐ[volume] R := by
  intro R k q b
  have t := (coercive d w g a).2.2.trans b
  exact eq_of_variance_zero a.trial g.base (nonpos_of_mul_nonpos_right t
    (strictly_gapped g.gt g.nn g.lt))

private theorem Trial.phase_eq (a : Trial R r) (d : State n q p k R) (W : Line) :
    phase R W (r-R) = probe R W r - probe R W R := by
  have bound (a : Trial R r) : Integrable (fun t => (√(R t) * W t) * (r t / R t)) := by
    apply (majorant d W).mul_bdd (a.meas.div d.continuous.measurable).aestronglyMeasurable (c := 2)
    filter_upwards with t
    rw [Pi.div_apply,Real.norm_of_nonneg (div_nonneg (a.pos _) (d.positive _).le),
      div_le_iff₀ (d.positive t)]
    exact a.cap _
  have j : Integrable (fun t => (√(R t) * W t) * (R t / R t)) :=
    (majorant d W).congr (ae_of_all _ fun t => by
      simp only [div_self (d.positive t).ne',mul_one])
  rw [phase,probe,probe,← integral_sub (bound a) j]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Pi.sub_apply]
  have v := d.positive t
  have z := sqrt_pos.mpr v
  field_simp
  rw [Real.sq_sqrt v.le]
  ring

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Finite-exponent functional on the line -/

variable {e : BareExponents n} {E : ℕ → BareExponents n}

/-- Physical radial density multiplied by the area of the unit sphere. -/
private def unpack (n : ℕ) (r : ℝ → ℝ) (t : ℝ) := exp (-(n:ℝ)*t) * r t

private def entropyLine (n : ℕ) (r : ℝ → ℝ) (t : ℝ) := r t * log (unpack n r t)
private def powerLine (n : ℕ) (s : ℝ) (r : ℝ → ℝ) (t : ℝ) := r t * unpack n r t ^ s
private def normal (n : ℕ) (s : ℝ) (r : ℝ → ℝ) := ∫ t, powerLine n s r t

private theorem unpack_meas (n : ℕ) (m : Measurable r) : Measurable (unpack n r) :=
  (measurable_const.mul measurable_id).exp.mul m

private theorem unpack_base (t : ℝ) :
    unpack n (edgeRho n f) t = area n * f t := by
  rw [unpack,edgeRho,neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']

private theorem entropyLine_base (d : ProfileFacts n α f) :
    Integrable (entropyLine n (edgeRho n f)) := by
  let q := α/((n:ℝ)-α)
  let k := edgeLag n α
  let g := LeftEdge.residual k
  let R := edgeRho n f
  let S := power q k R
  let p := (n:ℝ)*(q+1)
  have s := state d
  obtain ⟨C,b⟩ := s.cap
  have j : Integrable (fun t => R t * conv g S t) := by
    have h := (d.ir.mul_prod d.err).mul_bdd
      (s.pow_cont.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun w => b (w.1-w.2))
    refine h.integral_prod_left.congr (ae_of_all _ fun t => ?_)
    dsimp only [conv]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
  apply ((d.ir.mul_const (log (area n))).add (((prim_int d).neg.add j).const_mul p)).congr
  filter_upwards with t
  have w : log (f t) = p * (-prim S t + conv g S t) := d.logEq t
  rw [entropyLine,unpack_base,log_mul (area_pos d.dim).ne' (d.pos t).ne',w]
  simp only [Pi.add_apply,Pi.neg_apply]
  unfold S R
  ring

private theorem entropy_change_eq (n : ℕ) (R r : ℝ → ℝ) :
    densityChange n R r = entropyLine n r - entropyLine n R := by
  have e (x t : ℝ) : x * log (exp (-(n:ℝ)*t)*x) = x*log x - (n:ℝ)*t*x := by
    by_cases z : x = 0
    · simp [z]
    rw [log_mul (exp_pos _).ne' z,log_exp]
    ring
  ext t
  rw [densityChange,Pi.sub_apply,entropyLine,entropyLine,unpack,unpack,e,e]
  ring

private theorem Trial.packed (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r) (t) :
    0 ≤ unpack n r t ∧ unpack n r t ≤ 2 * area n := by
  refine ⟨mul_nonneg (exp_pos _).le (a.pos t),?_⟩
  calc
    _ ≤ 2 * unpack n (edgeRho n f) t := by
      rw [unpack,unpack,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (a.cap _) (exp_pos _).le
    _ ≤ 2 * area n := by
      rw [unpack_base]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (area_pos d.dim).le (d.upper _)) (by norm_num)

variable {s : ℝ}

private theorem finite_normal (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r) (ps : 0 < s) :
    Integrable (powerLine n s r) ∧ 0 < normal n s r := by
  have m := (a.meas.mul ((unpack_meas n a.meas).pow_const s)).aestronglyMeasurable (μ := volume)
  have j : Integrable (powerLine n s r) := by
    apply (a.int.mul_const ((2 * area n)^s)).mono' m
    filter_upwards with t
    obtain ⟨lo,hi⟩ := Trial.packed d a t
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (a.pos _),
      Real.norm_of_nonneg (rpow_nonneg lo _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow lo hi ps.le) (a.pos t)
  refine ⟨j,?_⟩
  have nn (t) : 0 ≤ powerLine n s r t :=
    mul_nonneg (a.pos t) (rpow_nonneg (Trial.packed d a _).1 _)
  apply lt_of_le_of_ne (integral_nonneg nn)
  intro e
  have z := (integral_eq_zero_iff_of_nonneg nn j).mp e.symm
  have h : r =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [z] with t ht
    by_contra bad
    have p := lt_of_le_of_ne (a.pos t) (Ne.symm bad)
    exact (mul_pos p (rpow_pos_of_pos (mul_pos (exp_pos (-(n:ℝ)*t)) p) s)).ne' ht
  exact one_ne_zero (a.mass.symm.trans ((integral_congr_ae h).trans (by simp)))

private theorem base_trial (d : ProfileFacts n α f) : Trial (edgeRho n f) (edgeRho n f) :=
  ⟨d.cr.measurable,fun t => (d.pr t).le,fun t => le_mul_of_one_le_left
    (d.pr t).le one_le_two,d.mass⟩

/-- The exponential norm dominates the entropy exactly, including
measurable test densities vanishing on sets of positive measure. -/
private theorem normal_lower (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r)
    (ps : 0 < s) (i : Integrable (entropyLine n r)) :
    (∫ t, entropyLine n r t) ≤ log (normal n s r) / s := by
  obtain ⟨j,h⟩ := finite_normal d a ps
  let c := normal n s r
  have b : (∫ t, entropyLine n r t * s - r t * log c) ≤
      ∫ t, powerLine n s r t / c - r t := by
    apply integral_mono ((i.mul_const s).sub (a.int.mul_const _)) ((j.div_const c).sub a.int)
    intro t
    rcases (a.pos t).eq_or_lt with z|z
    · simp [powerLine,entropyLine,← z]
    have q : 0 < unpack n r t := mul_pos (exp_pos _) z
    have l := log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos q s) h)
    rw [log_div (rpow_pos_of_pos q _).ne' h.ne',log_rpow q] at l
    simp only [Pi.sub_apply,powerLine,entropyLine]
    unfold c
    simp only [div_eq_mul_inv] at l ⊢
    linarith only [mul_le_mul_of_nonneg_left l z.le]
  rw [integral_sub (i.mul_const _) (a.int.mul_const _),
    integral_sub (j.div_const _) a.int,integral_mul_const,integral_mul_const,
    integral_div,a.mass,show (∫ t, powerLine n s r t) = c from rfl,
    div_self h.ne',one_mul] at b
  rw [le_div_iff₀ ps]
  exact sub_nonpos.mp (b.trans_eq (sub_self _))

private theorem derivative_bound (d : ProfileFacts n α f) (ps : 0 ≤ s) (hs : s ≤ 1) :
    let R := edgeRho n f
    ∀ t, ‖entropyLine n R t * unpack n R t ^ s‖ ≤
      ‖entropyLine n R t‖ * max 1 (2 * area n) := by
  intro R t
  obtain ⟨lo,hi⟩ := Trial.packed d (base_trial d) t
  rw [norm_mul,Real.norm_of_nonneg (rpow_nonneg lo _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (rpow_le_rpow lo (hi.trans (le_max_right (1:ℝ) _)) ps).trans ?_
  simpa using rpow_le_rpow_of_exponent_le (le_max_left (1:ℝ) (2 * area n)) hs

private theorem normal_upper (d : ProfileFacts n α f) (ps : 0 < s) (hs : s ≤ 1) :
    let R := edgeRho n f
    log (normal n s R) / s ≤ ∫ t, entropyLine n R t * unpack n R t ^ s := by
  intro R
  obtain ⟨i,b⟩ := finite_normal d (base_trial d) ps
  have j : Integrable (fun t => entropyLine n R t * unpack n R t ^ s) :=
    ((entropyLine_base d).norm.mul_const _).mono'
      ((entropyLine_base d).aestronglyMeasurable.mul
        ((unpack_meas n d.cr.measurable).pow_const s).aestronglyMeasurable)
      (ae_of_all _ (derivative_bound d ps.le hs))
  rw [div_le_iff₀ ps]
  refine (log_le_sub_one_of_pos b).trans ?_
  change (∫ t, powerLine n s R t) - 1 ≤ _
  rw [← d.mass,← integral_sub i d.ir,← integral_mul_const]
  apply integral_mono (i.sub d.ir) (j.mul_const _)
  intro t
  have x : 0 < unpack n R t := mul_pos (exp_pos _) (d.pr t)
  have y := rpow_pos_of_pos x s
  have l := log_le_sub_one_of_pos (inv_pos.mpr y)
  rw [log_inv,log_rpow x] at l
  have z := mul_le_mul_of_nonneg_left l y.le
  rw [mul_sub,mul_inv_cancel₀ y.ne',mul_one] at z
  simp only [Pi.sub_apply,powerLine,entropyLine]
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ R t from (d.pr t).le)]

private theorem normal_limit (d : ProfileFacts n α f) {s : ℕ → ℝ}
    (pos : ∀ i, 0 < s i) (zero : Tendsto s atTop (𝓝 0)) :
    let R := edgeRho n f
    Tendsto (fun i => log (normal n (s i) R) / s i) atTop
      (𝓝 (∫ t, entropyLine n R t)) := by
  intro R
  have gt : ∀ᶠ i in atTop, s i ≤ 1 := (zero.eventually (gt_mem_nhds zero_lt_one)).mono
    (fun _ h => h.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun i => ∫ t, entropyLine n R t * unpack n R t ^ s i)
  · refine tendsto_integral_filter_of_dominated_convergence
      (F := fun i t => entropyLine n R t * unpack n R t ^ s i)
      (f := entropyLine n R)
      (fun t => ‖entropyLine n R t‖ * max 1 (2*area n))
      (Eventually.of_forall fun i => (entropyLine_base d).aestronglyMeasurable.mul
        ((unpack_meas n d.cr.measurable).pow_const (s i)).aestronglyMeasurable)
      (gt.mono fun i h => ae_of_all _ (derivative_bound d (pos i).le h))
      ((entropyLine_base d).norm.mul_const _) (ae_of_all _ fun t => ?_)
    have x : 0 < unpack n R t := mul_pos (exp_pos _) (d.pr t)
    simpa only [rpow_zero,mul_one] using!
      ((tendsto_const_nhds (x := unpack n R t)).rpow zero (Or.inl x.ne')).const_mul
        (entropyLine n R t)
  · exact Eventually.of_forall fun i => normal_lower d (base_trial d) (pos i) (entropyLine_base d)
  · exact gt.mono fun i h => normal_upper d (pos i) h

private theorem comparison_lower (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r)
    (ps : 0 < s) (i : Integrable (densityChange n (edgeRho n f) r)) :
    let R := edgeRho n f
    (∫ t, densityChange n R r t) ≤ log (normal n s r) / s - ∫ t, entropyLine n R t := by
  intro R
  rw [entropy_change_eq] at i ⊢
  have j := entropyLine_base d
  have b : Integrable (entropyLine n r) := (i.add j).congr
    (ae_of_all _ fun t => by simp)
  rw [integral_sub' b j]
  exact sub_le_sub (normal_lower d a ps b) le_rfl

/-- The small decay parameter of the potential on the right. -/
private def tilt (e : BareExponents n) := e.a * (e.Q + 1)

private structure Slice (α : ℝ) (e : BareExponents n) : Prop where
  order : e.α = α
  unweighted : IsUnweightedSymmetric e

private theorem pos_a (e : BareExponents n) : 0 < e.a := div_pos e.dim_pos (add_pos e.P_pos zero_lt_one)
private theorem pos_b (e : BareExponents n) : 0 < e.b := div_pos e.dim_pos (add_pos e.Q_pos zero_lt_one)
private theorem pos_tilt (e : BareExponents n) : 0 < tilt e := mul_pos (pos_a e) (add_pos e.Q_pos zero_lt_one)

private theorem Slice.sum (m : Slice α e) : e.a + e.b = (n:ℝ)-α := by
  have h := e.inv_p_add_inv_q_eq
  rw [BareExponents.δ,m.order,m.unweighted.1,m.unweighted.2,sub_zero,sub_zero] at h
  rw [e.a_eq,e.b_eq]
  linarith only [congrArg ((n:ℝ) * ·) h, mul_div_cancel₀ α e.dim_pos.ne']

private theorem Slice.balance (m : Slice α e) : ((n:ℝ)-α)*e.Q = α + tilt e := by
  have t : e.b * (e.Q + 1) = (n:ℝ) := div_mul_cancel₀ _ (add_pos e.Q_pos zero_lt_one).ne'
  unfold tilt
  linarith only [m.sum,congrArg (· * e.Q) m.sum,t]

private theorem Slice.scale (m : Slice α e) :
    e.P * tilt e = (n:ℝ)*(α/((n:ℝ)-α)+1) + (α/((n:ℝ)-α))*tilt e := by
  have t : e.a * (e.P + 1) = (n:ℝ) := div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne'
  have l := sub_pos.mpr (m.order ▸ e.hα_lt : α < (n:ℝ))
  have g : e.P * tilt e = (n:ℝ)*(e.Q+1) - tilt e := by
    unfold tilt
    linarith only [congrArg (· * (e.Q+1)) t]
  rw [g]
  field_simp
  linarith only [congrArg ((n:ℝ)*·) m.balance]

private structure ToEdge (α : ℝ) (E : ℕ → BareExponents n) : Prop where
  slice : ∀ i, Slice α (E i)
  left : Tendsto (fun i => (E i).a) atTop (𝓝 0)

private theorem ToEdge.pl (m : ToEdge α E) : 0 < (n:ℝ)-α :=
  sub_pos.mpr ((m.slice 0).order.symm.trans_lt (E 0).hα_lt)

private theorem ToEdge.small (m : ToEdge α E) :
    Tendsto (fun i => (E i).p-1) atTop (𝓝 0) := by
  simpa using (exponent_at_edge E m.left).sub_const 1

private theorem ToEdge.limit_q (m : ToEdge α E) :
    Tendsto (fun i => (E i).Q) atTop (𝓝 (α/((n:ℝ)-α))) := by
  have b : Tendsto (fun i => (E i).b) atTop (𝓝 ((n:ℝ)-α)) := by
    refine (show Tendsto (fun i => ((n:ℝ)-α) - (E i).a) atTop _ by
      simpa only [sub_zero] using! m.left.const_sub ((n:ℝ)-α)).congr ?_
    intro i
    linarith [(m.slice i).sum]
  refine (show Tendsto (fun i => (α + (E i).a) / (E i).b) atTop _ by
    simpa only [add_zero] using! (m.left.const_add α).div b m.pl.ne').congr ?_
  intro i
  rw [div_eq_iff (pos_b (E i)).ne']
  have v : (E i).b * ((E i).Q + 1) = (n:ℝ) :=
    div_mul_cancel₀ _ (add_pos (E i).Q_pos zero_lt_one).ne'
  linarith only [v,(m.slice i).sum]

private theorem ToEdge.zero (m : ToEdge α E) :
    Tendsto (fun i => tilt (E i)) atTop (𝓝 0) := by
  simpa only [zero_mul] using! m.left.mul (m.limit_q.add_const 1)

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Uniform majorants for both finite powers -/

variable {l h lam₀ β Q M c C : ℝ} {W : Line}

private def adjusted (lam₀ : ℝ) (k r : ℝ → ℝ) (t : ℝ) :=
  potential k r t / exp (lam₀ * min t 0)

private structure Band (l : ℝ) (k R r : ℝ → ℝ) : Prop where
  trial : Trial R r
  floor : ∀ t, l * potential k R t ≤ potential k r t

private theorem Admissible.band (a : Admissible l h k R W r) : Band l k R r := ⟨a.trial,a.floor⟩

private theorem band_self (d : ProfileFacts n α f) (hl : l ≤ 1) :
    Band l (edgeLag n α) (edgeRho n f) (edgeRho n f) :=
  ⟨base_trial d,fun t => mul_le_of_le_one_left (d.posB t).le hl⟩

private theorem Band.meas (b : Band l k R r) (d : State n q p k R) (lam₀ : ℝ) :
    Measurable (adjusted lam₀ k r) :=
  (b.trial.mv d).div (measurable_const.mul (measurable_id.min measurable_const)).exp

private theorem Band.pos (b : Band l k R r) (d : State n q p k R) (pl : 0 < l) (t : ℝ) :
    0 < potential k r t := (mul_pos pl (d.posB _)).trans_le (b.floor t)

private theorem Band.upper (b : Band l k R r) (d : State n q p k R) (t : ℝ) :
    potential k r t ≤ 2 * potential k R t := by
  have h := (b.trial.diff d).dom d t
  rw [b.trial.delta d,Real.norm_eq_abs,abs_le] at h
  linarith

private theorem base_adjusted (d : ProfileFacts n α f) :
    let l := (n:ℝ)-α
    let k := edgeLag n α
    let R := edgeRho n f
    ∃ c > 0, ∃ C ≥ 1, ∀ t, adjusted l k R t ∈ Icc c C := by
  intro lam k R
  obtain ⟨δ,pδ,M,pM,h⟩ := d.right_decay
  have b (t) := potential_bounds d.order d.subcrit pM pδ d.cr.measurable
    (fun t => (d.pr t).le) h t
  let g := LeftEdge.residual k
  let A := (∫ t, M * shape α δ t) + (∫ z, M * ‖g z‖) + (∫ z, M * ‖g (-z)‖)
  have pc : 0 < prim R 0 := Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp)
    d.ir.integrableOn (ae_of_all _ d.pr)
  exact ⟨_,pc,max 1 A,le_max_left _ _,fun t => ⟨(b t).1,(b t).2.trans (le_max_right _ _)⟩⟩

private theorem uniform_adjusted (d : ProfileFacts n α f) (pl : 0 < l) :
    let lam := (n:ℝ)-α
    let k := edgeLag n α
    let R := edgeRho n f
    ∃ c > 0, ∃ C ≥ 1, ∀ r : ℝ → ℝ, Band l k R r → ∀ t, adjusted lam k r t ∈ Icc c C := by
  intro lam k R
  obtain ⟨c,pc,C,hC,m⟩ := base_adjusted d
  refine ⟨l*c,mul_pos pl pc,2*C,by linarith,fun r a t => ?_⟩
  constructor
  · refine (mul_le_mul_of_nonneg_left (m t).1 pl.le).trans ?_
    rw [adjusted,adjusted,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (a.floor t) (exp_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (m t).2 (by norm_num : (0:ℝ) ≤ 2))
    rw [adjusted,adjusted,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (a.upper (state d) t) (exp_pos _).le

private theorem power_dist {x y : ℝ} (px : 0 < x) (py : 0 < y) (cx : x ≤ C) (cy : y ≤ C)
    (pq : 1 ≤ Q) : |x^Q-y^Q| ≤ Q*C^(Q-1)*|x-y| := by
  wlog j : y < x generalizing x y
  · rcases (le_of_not_gt j).eq_or_lt with rfl|g
    · simp
    rw [abs_sub_comm,abs_sub_comm x]
    exact this py px cy cx g
  have g := zero_lt_one.trans_le pq
  obtain ⟨t,ht,a⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^Q)
    (fun t => Q*t^(Q-1)) j (Real.continuous_rpow_const g.le).continuousOn
    (fun t ht => hasDerivAt_rpow_const (Or.inl (py.trans ht.1).ne'))
  rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow py.le j.le g.le)),
    abs_of_pos (sub_pos.mpr j),← div_le_iff₀ (sub_pos.mpr j),← a]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (py.trans ht.1).le (ht.2.le.trans cx) (sub_nonneg.mpr pq)) g.le

private theorem power_step {x : ℝ} (hc : 1 ≤ C) (px : 0 < x) (cx : x ≤ C)
    (hm : 1 ≤ M) (pq : 0 ≤ Q) (mq : Q ≤ M) :
    |x^Q-1| ≤ M*C^(M-1)*|x-1| := by
  have g := power_dist px zero_lt_one cx hc hm
  rw [one_rpow] at g
  refine le_trans ?_ g
  rcases le_total x 1 with b|b
  · rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_one px.le b pq)),
      abs_of_nonpos (sub_nonpos.mpr (rpow_le_one px.le b (zero_le_one.trans hm)))]
    exact neg_le_neg (sub_le_sub (rpow_le_rpow_of_exponent_ge px b mq) le_rfl)
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_rpow b pq)),
      abs_of_nonneg (sub_nonneg.mpr (one_le_rpow b (zero_le_one.trans hm)))]
    exact sub_le_sub (rpow_le_rpow_of_exponent_le b mq) le_rfl

private def step (t : ℝ) := if 0 < t then (1:ℝ) else 0

private def tailPower (β Q : ℝ) (v : ℝ → ℝ) (t : ℝ) := exp (β * min t 0) * v t ^ Q - step t

private def correction (β Q ε : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  exp (-ε * max t 0) * tailPower β Q v t

private theorem step_meas : Measurable step :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem tailPower_meas (mv : Measurable v) (β Q : ℝ) : Measurable (tailPower β Q v) :=
  (((measurable_const.mul (measurable_id.min measurable_const)).exp).mul
    (mv.pow_const _)).sub step_meas

private theorem correction_meas (mv : Measurable v) (β Q ε : ℝ) : Measurable (correction β Q ε v) :=
  (measurable_const.mul (measurable_id.max measurable_const)).exp.mul (tailPower_meas mv _ _)

private theorem correction_le {ε : ℝ} (pe : 0 ≤ ε) (β Q : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    ‖correction β Q ε v t‖ ≤ ‖tailPower β Q v t‖ := by
  rw [correction,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pe) (le_max_right _ _)))

private def remainder (k R : ℝ → ℝ) (t : ℝ) :=
  major k R t + |potential k R t-1|

private theorem Band.remainder_le (a : Band l k R r) (d : State n q p k R) {t : ℝ} (p : 0 < t) :
    |adjusted lam₀ k r t-1| ≤ remainder k R t := by
  rw [adjusted,min_eq_right p.le,mul_zero,exp_zero,div_one]
  have v := (a.trial.diff d).major d t
  rw [a.trial.delta d,Real.norm_eq_abs] at v
  exact (abs_sub_le _ (potential k R t) _).trans (add_le_add v le_rfl)

private theorem tail_power_bound (d : ProfileFacts n α f) (pl : 0 < l)
    (pb : 0 < β) (hm : 1 ≤ M) :
    let lam := (n:ℝ)-α
    let k := edgeLag n α
    let R := edgeRho n f
    ∃ F : ℝ → ℝ, Integrable F ∧
      ∀ r, Band l k R r → ∀ Q ∈ Icc (0:ℝ) M, ∀ t,
        ‖tailPower β Q (adjusted lam k r) t‖ ≤ F t := by
  intro lam k R
  obtain ⟨c,pc,C,hC,b⟩ := uniform_adjusted d pl
  let F := fun t => if 0 < t then M*C^(M-1) * remainder k R t else C^M * exp (β*t)
  have i : Integrable F := by
    have j : IntegrableOn (remainder k R) (Ioi 0) :=
      (major_int d).integrableOn.add (ProfileFacts.potential_remainder d).abs
    have x : IntegrableOn F (Ioi 0) := by
      apply (j.const_mul (M*C^(M-1))).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [F,ite_eq_left (mem_Ioi.mp ht)]
    have y : IntegrableOn F (Iic 0) := by
      apply ((integrableOn_exp_mul_Iic pb 0).const_mul (C^M)).congr
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [F,ite_eq_right (not_lt.mpr (mem_Iic.mp ht))]
    simpa only [Iic_union_Ioi,integrableOn_univ] using y.union x
  refine ⟨F,i,fun r a Q hq t => ?_⟩
  have x := b r a t
  have p := pc.trans_le x.1
  have pc' := zero_lt_one.trans_le hC
  rcases lt_or_ge 0 t with ht|ht
  · simp only [F,ite_eq_left ht,tailPower,min_eq_right ht.le,mul_zero,exp_zero,one_mul,
      step,Real.norm_eq_abs]
    exact (power_step hC p x.2 hm hq.1 hq.2).trans
      (mul_le_mul_of_nonneg_left (a.remainder_le (lam₀ := lam) (state d) ht)
        (mul_nonneg (zero_le_one.trans hm) (rpow_pos_of_pos pc' _).le))
  · simp only [F,ite_eq_right (not_lt.mpr ht),tailPower,min_eq_left ht,step,sub_zero]
    rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (rpow_pos_of_pos p _)).le,mul_comm]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow p.le x.2 hq.1).trans
      (rpow_le_rpow_of_exponent_le hC hq.2)) (exp_pos _).le

private theorem adjusted_factor {t ε : ℝ} (balance : lam₀*Q = β+ε)
    (z : 0 < potential k r t) :
    exp (-ε*t) * potential k r t ^ Q =
      shape β ε t * adjusted lam₀ k r t ^ Q := by
  rw [adjusted,Real.div_rpow z.le (exp_pos _).le,← exp_mul,shape]
  rw [← mul_div_assoc,← div_mul_eq_mul_div,← exp_sub]
  have x : min t 0 + max t 0 = t := by simp
  rw [show β * min t 0 - ε * max t 0 - lam₀ * min t 0 * Q = -ε*t by
    linarith only [congrArg (· * min t 0) balance,congrArg (ε*·) x]]

private def leading (ε t : ℝ) := (Ioi (0:ℝ)).indicator (fun x => exp (-ε*x)) t

private theorem leading_int {ε : ℝ} (p : 0 < ε) :
    Integrable (leading ε) ∧ (∫ t, leading ε t) = 1/ε := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) 0).integrable_indicator
    measurableSet_Ioi,?_⟩
  unfold leading
  rw [integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr p),
    mul_zero,exp_zero,neg_div_neg_eq]

private theorem correction_split (β Q ε : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    shape β ε t * v t ^ Q = leading ε t + correction β Q ε v t := by
  rw [shape,sub_eq_add_neg,exp_add,correction,tailPower,step,leading,Set.indicator]
  simp only [mem_Ioi,neg_mul]
  split
  · rename_i ht
    rw [max_eq_left ht.le]
    ring
  · ring

private theorem Band.finite_correction (d : ProfileFacts n α f) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (pb : 0 < β) (pq : 0 < Q)
    {ε : ℝ} (pe : 0 ≤ ε) :
    Integrable (correction β Q ε (adjusted ((n:ℝ)-α) (edgeLag n α) r)) := by
  obtain ⟨F,i,b⟩ := tail_power_bound d pl pb (le_max_left 1 Q)
  have h := b r a Q ⟨pq.le,le_max_right _ _⟩
  exact i.mono' (correction_meas (a.meas (state d) _) _ _ _).aestronglyMeasurable
    (ae_of_all _ fun t => (correction_le pe _ _ _ _).trans (h t))

private def finitePower (ε Q : ℝ) (k r : ℝ → ℝ) (t : ℝ) :=
  exp (-ε*t) * potential k r t ^ Q

private theorem finite_formula (d : ProfileFacts n α f) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (pb : 0 < β) (pq : 0 < Q)
    {ε : ℝ} (pe : 0 < ε) (balance : ((n:ℝ)-α)*Q = β+ε) :
    let k := edgeLag n α
    let v := adjusted ((n:ℝ)-α) k r
    Integrable (finitePower ε Q k r) ∧ 0 < (∫ t, finitePower ε Q k r t) ∧
      (∫ t, finitePower ε Q k r t) = 1/ε + ∫ t, correction β Q ε v t := by
  intro k v
  have e (t) : finitePower ε Q k r t = leading ε t + correction β Q ε v t := by
    rw [finitePower,adjusted_factor balance (a.pos (state d) pl t),correction_split]
  have i := Band.finite_correction d pl a pb pq pe.le
  have j : Integrable (finitePower ε Q k r) :=
    ((leading_int pe).1.add i).congr (ae_of_all _ fun t => (e t).symm)
  have z (t) : 0 < finitePower ε Q k r t :=
    mul_pos (exp_pos _) (rpow_pos_of_pos (a.pos (state d) pl t) _)
  refine ⟨j,(integral_pos_iff_support_of_nonneg (fun t => (z t).le) j).mpr
    ((Metric.measure_ball_pos volume (0:ℝ) zero_lt_one).trans_le (measure_mono (fun y _ => (z y).ne'))),?_⟩
  simp_rw [e]
  rw [integral_add (leading_int pe).1 i,(leading_int pe).2]

private theorem Slice.high_balance {e : BareExponents n} (m : Slice α e) :
    ((n:ℝ)-α)*(e.Q+1) = (n:ℝ)+tilt e := by linarith [m.balance]

private theorem base_formula (d : ProfileFacts n α f) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) :
    let k := edgeLag n α
    let q := α/((n:ℝ)-α)
    let v := adjusted ((n:ℝ)-α) k r
    ∀ t, correction n (q+1) 0 v t = potential k r t ^ (q+1) - step t := by
  intro k q v t
  have e : ((n:ℝ)-α)*(q+1) = (n:ℝ)+0 := by
    rw [mul_add,show ((n:ℝ)-α)*q = α from mul_div_cancel₀ _ d.pl.ne']
    ring
  have w := adjusted_factor e (a.pos (state d) pl t)
  simp only [shape,neg_zero,zero_mul,exp_zero,one_mul,sub_zero] at w
  rw [correction,tailPower,neg_zero,zero_mul,exp_zero,one_mul,w]

/-- Moving bases in a fixed compact subinterval of the positive axis
do not require a limit for the sequence of bases. -/
private theorem power_difference_limit {x s : ℕ → ℝ} (pc : 0 < c) (b : ∀ i, x i ∈ Icc c C)
    (l : Tendsto s atTop (𝓝 q)) :
    Tendsto (fun i => x i ^ s i - x i ^ q) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro σ v
  obtain ⟨a,m,φ,w,u⟩ := isCompact_Icc.tendsto_subseq (fun i => b (σ i))
  have z := (pc.trans_le m.1).ne'
  have g := (u.rpow (l.comp (v.comp w.tendsto_atTop)) (Or.inl z)).sub
    (u.rpow_const (Or.inl z) (p := q))
  rw [sub_self] at g
  exact ⟨φ,g⟩

private theorem correction_point {x : ℕ → ℝ → ℝ} {s ε : ℕ → ℝ}
    (pc : 0 < c) (b : ∀ i t, x i t ∈ Icc c C)
    (hs : Tendsto s atTop (𝓝 q)) (he : Tendsto ε atTop (𝓝 0)) (β t : ℝ) :
    Tendsto (fun i => correction β (s i) (ε i) (x i) t -
      correction β q 0 (x i) t) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro σ v
  obtain ⟨a,m,φ,w,u⟩ := isCompact_Icc.tendsto_subseq (fun i => b (σ i) t)
  have z := (pc.trans_le m.1).ne'
  have y := v.comp w.tendsto_atTop
  have p := (Real.continuous_exp.tendsto _).comp ((he.comp y).neg.mul_const (max t 0))
  have g := (p.mul (((u.rpow (hs.comp y) (Or.inl z)).const_mul
    (exp (β * min t 0))).sub_const (step t))).sub
    ((((u.rpow_const (p := q) (Or.inl z)).const_mul
      (exp (β * min t 0))).sub_const (step t)).const_mul (exp (-0 * max t 0)))
  rw [sub_self] at g
  exact ⟨φ,g⟩

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Uniform control of the finite-exponent objective near the endpoint -/

variable {E : ℕ → BareExponents n} {l h K D : ℝ} {W : Line}
variable {y : ℕ → ℝ → ℝ}

private theorem tilted_log_limit {ε u : ℕ → ℝ} {C : ℝ} (p : ∀ i, 0 < ε i)
    (v : Tendsto ε atTop (𝓝 0)) (b : ∀ᶠ i in atTop, ‖u i‖ ≤ C) :
    Tendsto (fun i => log (1+ε i*u i)/ε i - u i) atTop (𝓝 0) := by
  have x : Tendsto (fun i => ε i*u i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => ε i * C) atTop (𝓝 0) by simpa using v.mul_const C)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [b] with i hi
    rw [norm_mul,Real.norm_of_nonneg (p i).le]
    exact mul_le_mul_of_nonneg_left hi (p i).le
  have a : Tendsto (fun i => 1+ε i*u i) atTop (𝓝 1) := by simpa using x.const_add 1
  have t : Tendsto (fun i => -(ε i*C^2)/(1+ε i*u i)) atTop (𝓝 0) := by
    simpa using! ((v.mul_const (C^2)).neg.div a one_ne_zero)
  have m := a.eventually (lt_mem_nhds zero_lt_one)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
  · filter_upwards [m,b] with i hi bi
    have z : 0 < 1 + ε i*u i := hi
    have g := log_le_sub_one_of_pos (inv_pos.mpr z)
    rw [log_inv,← one_div] at g
    have f := pow_le_pow_left₀ (abs_nonneg (u i)) bi 2
    rw [sq_abs] at f
    rw [le_sub_iff_add_le,le_div_iff₀ (p i)]
    field_simp at g ⊢
    linarith only [g,mul_le_mul_of_nonneg_left f (sq_nonneg (ε i))]
  · filter_upwards [m] with i hi
    rw [sub_nonpos,div_le_iff₀ (p i)]
    linarith only [log_le_sub_one_of_pos (show 0 < 1 + ε i*u i from hi)]

private def outputTerm (e : BareExponents n) (k r : ℝ → ℝ) :=
  ∫ t, finitePower (tilt e) (e.Q+1) k r t

private def numerator (e : BareExponents n) (k r : ℝ → ℝ) :=
  log (tilt e * outputTerm e k r) / tilt e

private def objective (e : BareExponents n) (k r : ℝ → ℝ) :=
  (n:ℝ) * numerator e k r - log (normal n (e.p-1) r) / (e.p-1)

private def edgeTerm (n : ℕ) (α : ℝ) (r : ℝ → ℝ) :=
  ∫ t, correction n (α/((n:ℝ)-α)+1) 0 (adjusted ((n:ℝ)-α) (edgeLag n α) r) t

private theorem numerator_limit (d : ProfileFacts n α f) (pl : 0 < l) (m : ToEdge α E)
    (b : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i)) :
    Tendsto (fun i => numerator (E i) (edgeLag n α) (y i) - edgeTerm n α (y i))
      atTop (𝓝 0) := by
  let k := edgeLag n α
  let lam := (n:ℝ)-α
  let q := α/lam
  let H := fun i => adjusted lam k (y i)
  let A := fun i => correction n ((E i).Q+1) (tilt (E i)) (H i)
  let B := fun i => correction n (q+1) 0 (H i)
  let M := q+2
  have pq : 0 < q := d.pq
  obtain ⟨F,v,w⟩ := tail_power_bound d pl d.pn (show 1 ≤ M by unfold M;linarith)
  have pp (i) := add_pos (E i).Q_pos zero_lt_one
  have ia (i) : Integrable (A i) :=
    Band.finite_correction d pl (b i) d.pn (pp i) (pos_tilt _).le
  have ib (i) : Integrable (B i) :=
    Band.finite_correction d pl (b i) d.pn (add_pos d.pq zero_lt_one) le_rfl
  have bound : ∀ᶠ i in atTop, ∀ t, ‖A i t‖ ≤ F t := by
    filter_upwards [(m.limit_q.add_const 1).eventually
      (gt_mem_nhds (show q+1 < M by unfold M;linarith))] with i hi t
    exact (correction_le (pos_tilt _).le _ _ _ _).trans
      (w _ (b i) _ ⟨(pp i).le,hi.le⟩ t)
  have bound' (i t) : ‖B i t‖ ≤ F t :=
    (correction_le le_rfl _ _ _ _).trans (w _ (b i) _
      ⟨(add_pos pq zero_lt_one).le,by unfold M;linarith⟩ t)
  have z : Tendsto (fun i => (∫ t, A i t) - ∫ t, B i t) atTop (𝓝 0) := by
    obtain ⟨c,pc,C,_,u⟩ := uniform_adjusted d pl
    have l : Tendsto (fun i => ∫ t, A i t - B i t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => F t+F t)
        (Eventually.of_forall fun i => ((ia i).sub (ib i)).aestronglyMeasurable)
        ?_ (v.add v) (ae_of_all _ fun t => correction_point (x := H) pc
          (fun j => u _ (b j)) (m.limit_q.add_const 1) m.zero n t)
      filter_upwards [bound] with i hi
      exact ae_of_all _ fun t => (norm_sub_le _ _).trans (add_le_add (hi t) (bound' i t))
    rw [integral_zero] at l
    exact l.congr (fun i => integral_sub (ia i) (ib i))
  have lc := tilted_log_limit (u := fun i => ∫ t, A i t) (C := ∫ t, F t)
    (fun i => pos_tilt (E i)) m.zero
    (bound.mono fun i h => norm_integral_le_of_norm_le v (ae_of_all _ h))
  have eq (i) : tilt (E i)*outputTerm (E i) k (y i) = 1 + tilt (E i)*(∫ t, A i t) := by
    obtain ⟨_,_,e⟩ := finite_formula d pl (b i) d.pn (pp i) (pos_tilt (E i))
      (m.slice i).high_balance
    rw [outputTerm,e,mul_add,mul_one_div_cancel (pos_tilt (E i)).ne']
  have t := lc.add z
  rw [add_zero] at t
  refine t.congr fun i => ?_
  change _ = numerator (E i) k (y i) - ∫ t, B i t
  rw [numerator,eq,sub_add_sub_cancel]

private theorem edgeTerm_diff (d : ProfileFacts n α f) (pl : 0 < l) (hl : l < 1)
    (a : Band l (edgeLag n α) (edgeRho n f) r) :
    let k := edgeLag n α
    let R := edgeRho n f
    let q := α/((n:ℝ)-α)
    edgeTerm n α r - edgeTerm n α R = ∫ t, potentialChange q k R r t := by
  intro k R q
  have z := band_self d hl.le
  have j := add_pos d.pq zero_lt_one
  rw [edgeTerm,edgeTerm,← integral_sub (Band.finite_correction d pl a d.pn j le_rfl)
    (Band.finite_correction d pl z d.pn j le_rfl)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [base_formula d pl a,base_formula d pl z,sub_sub_sub_cancel_right]
  rfl

/-- Uniform upper comparison, with a residual tending to zero along every
admissible sequence, even in the absence of compactness of the densities. -/
private theorem objective_control (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (m : ToEdge α E)
    (a : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i)) :
    let R := edgeRho n f
    let k := edgeLag n α
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ i,
      objective (E i) k (y i) - objective (E i) k R +
        (1/(2*K) - K/2*D^2)*variance R (y i-R) ≤ t i := by
  intro R k
  let B := fun i => numerator (E i) k (y i) - edgeTerm n α (y i)
  let C := fun i => numerator (E i) k R - edgeTerm n α R
  let H := ∫ t, entropyLine n R t
  let N := fun i => log (normal n ((E i).p-1) R) / ((E i).p-1)
  have hB : Tendsto B atTop (𝓝 0) := numerator_limit d w.pos m (fun i => (a i).band)
  have hC : Tendsto C atTop (𝓝 0) :=
    numerator_limit d w.pos m (y := fun _ => R) (fun _ => band_self d w.left.le)
  have hN : Tendsto N atTop (𝓝 H) := normal_limit d (fun i => sub_pos.mpr (E i).hp) m.small
  refine ⟨fun i => (n:ℝ)*(B i-C i)+(N i-H),?_,fun i => ?_⟩
  · simpa only [sub_self,mul_zero,add_zero] using!
      ((hB.sub hC).const_mul (n:ℝ)).add (hN.sub_const H)
  obtain ⟨j,_,z⟩ := coercive d w g (a i)
  have v := comparison_lower d (a i).trial (sub_pos.mpr (E i).hp) j
  rw [cost,← edgeTerm_diff d w.pos w.left (a i).band] at z
  unfold B C N H objective
  linarith only [v,z]

private theorem competitive (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (m : ToEdge α E)
    (a : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i))
    {b : ℕ → ℝ} (z : Tendsto b atTop (𝓝 0))
    (o : ∀ i, objective (E i) (edgeLag n α) (edgeRho n f) ≤
      objective (E i) (edgeLag n α) (y i) + b i) :
    Tendsto (fun i => variance (edgeRho n f) (y i - edgeRho n f)) atTop (𝓝 0) := by
  obtain ⟨t,u,k⟩ := objective_control d w g m a
  have p := strictly_gapped g.gt g.nn g.lt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => (t i + b i) / (1/(2*K) - K/2*D^2)) atTop (𝓝 0) by
      simpa only [add_zero,zero_div] using! (u.add z).div_const (1/(2*K) - K/2*D^2))
  · intro i
    exact ((a i).trial.diff g.base).small g.base |>.1
  · intro i
    rw [le_div_iff₀ p]
    linarith only [o i,k i]

private theorem Perturb.l1_small (a : Perturb R u) (d : State n q p k R) :
    (∫ t, ‖u t‖)^2 ≤ variance R u := by

  let m := ∫ t, ‖u t‖
  have j := (a.test d).1
  have i := (a.int d).norm
  have g : (∫ t, 2*m * ‖u t‖) ≤ ∫ t, u t ^ 2 / R t + m^2 * R t := by
    apply integral_mono (i.const_mul _) (j.add (d.int.const_mul _))
    intro t
    simp only [Pi.add_apply,Real.norm_eq_abs]
    rw [← sub_le_iff_le_add,le_div_iff₀ (d.positive t),← sq_abs (u t)]
    nlinarith only [sq_nonneg (|u t| - m*R t)]
  rw [integral_const_mul,integral_add j (d.int.const_mul _),integral_const_mul,d.mass] at g
  unfold variance
  unfold m at g
  linarith

private theorem competitive_l1 (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (m : ToEdge α E)
    (a : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i))
    {b : ℕ → ℝ} (z : Tendsto b atTop (𝓝 0))
    (o : ∀ i, objective (E i) (edgeLag n α) (edgeRho n f) ≤
      objective (E i) (edgeLag n α) (y i) + b i) :
    Tendsto (fun i => ∫ t, ‖y i t - edgeRho n f t‖) atTop (𝓝 0) := by
  have b := (competitive d w g m a z o).sqrt
  rw [sqrt_zero] at b
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i =>
    Real.le_sqrt_of_sq_le (((a i).trial.diff g.base).l1_small g.base)) b

private theorem objective_at_base (d : ProfileFacts n α f) (m : ToEdge α E) :
    let k := edgeLag n α
    let R := edgeRho n f
    Tendsto (fun i => objective (E i) k R) atTop
      (𝓝 ((n:ℝ) * edgeTerm n α R - ∫ t, entropyLine n R t)) := by
  intro k R
  have z := numerator_limit d zero_lt_one m (y := fun _ => R) (fun _ => band_self d le_rfl)
  have g : Tendsto (fun i => numerator (E i) k R) atTop (𝓝 (edgeTerm n α R)) := by
    simpa only [sub_add_cancel,zero_add] using! z.add_const (edgeTerm n α R)
  exact (g.const_mul (n:ℝ)).sub (normal_limit d (fun i => sub_pos.mpr (E i).hp) m.small)

private theorem ToEdge.reindex (m : ToEdge α E) {σ : ℕ → ℕ} (h : Tendsto σ atTop atTop) :
    ToEdge α (E ∘ σ) := ⟨fun _ => m.slice _,m.left.comp h⟩

private theorem competitor_base (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h) (W : Line) :
    Admissible l h (edgeLag n α) (edgeRho n f) W (edgeRho n f) :=
  base_admissible (state d) w W

/-- In particular the loss along the constrained maximizing branch
vanishes compared with the value at the fixed limiting density. -/
private theorem value_limit (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (m : ToEdge α E)
    (a : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i))
    {b : ℕ → ℝ} (z : Tendsto b atTop (𝓝 0))
    (o : ∀ i, objective (E i) (edgeLag n α) (edgeRho n f) ≤
      objective (E i) (edgeLag n α) (y i) + b i) :
    let R := edgeRho n f
    Tendsto (fun i => objective (E i) (edgeLag n α) (y i)) atTop
      (𝓝 ((n:ℝ) * edgeTerm n α R - ∫ t, entropyLine n R t)) := by
  intro R
  obtain ⟨t,u,k⟩ := objective_control d w g m a
  have v := objective_at_base d m
  have y₁ := v.sub z
  have y₂ := v.add u
  rw [sub_zero] at y₁
  rw [add_zero] at y₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le y₁ y₂ (fun i => by linarith [o i])
    (fun i => by
      have n := ((a i).trial.diff g.base).small g.base |>.1
      linarith only [k i,mul_nonneg (strictly_gapped g.gt g.nn g.lt).le n])

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Compactness on the fixed section -/

variable {l h : ℝ} {W X : Line} {y : ℕ → ℝ → ℝ}

private def WeakTests (y : ℕ → ℝ → ℝ) (r : ℝ → ℝ) :=
  ∀ g : ℝ → ℝ, Measurable g → Bdd g →
    Tendsto (fun i => ∫ t, y i t * g t) atTop (𝓝 (∫ t, r t * g t))

private theorem WeakTests.sets (v : WeakTests y r) (S : Set ℝ) (m : MeasurableSet S) :
    Tendsto (fun i => ∫ t in S, y i t) atTop (𝓝 (∫ t in S, r t)) := by
  let g := S.indicator (fun _ : ℝ => (1:ℝ))
  have b : Bdd g := ⟨1,fun t => (norm_indicator_le_norm_self _ _).trans_eq (norm_one)⟩
  have e (u : ℝ → ℝ) : (∫ t, u t * g t) = ∫ t in S, u t := by
    rw [← integral_indicator m]
    exact integral_congr_ae (ae_of_all _ fun t => by
      simp only [g,Set.indicator]
      split <;> simp)
  simpa only [e] using v g (measurable_const.indicator m) b

private theorem WeakTests.mass (v : WeakTests y r) (a : ∀ i, Trial R (y i)) :
    (∫ t, r t) = 1 := by
  have w := v.sets univ MeasurableSet.univ
  simp only [setIntegral_univ,fun i => (a i).mass] at w
  exact tendsto_nhds_unique w tendsto_const_nhds

private theorem WeakTests.change (v : WeakTests y r) (e : u =ᵐ[volume] r) : WeakTests y u := by
  intro g m b
  rw [show (∫ t, u t * g t) = ∫ t, r t * g t from integral_congr_ae
    (e.mono fun _ h => congrArg (· * _) h)]
  exact v g m b

private theorem WeakTests.enclose (v : WeakTests y r) (d : State n q p k R)
    (a : ∀ i, Admissible l h k R W (y i)) (m : Measurable r) (i : Integrable r) :
    ∃ u, Trial R u ∧ (∀ t, u t ≤ h * R t) ∧ u =ᵐ[volume] r := by
  have cap (i t) : y i t ≤ min (h*R t) (2*R t) :=
    le_min ((a i).cap _) ((a i).trial.cap _)
  have nn (t) := ((a 0).trial.pos t).trans (cap 0 t)
  have k : (0 : ℝ → ℝ) ≤ᵐ[volume] r := by
    apply ae_le_of_forall_setIntegral_le (integrable_zero _ _ _) i
    intro S hm _
    exact ge_of_tendsto (v.sets S hm) (Eventually.of_forall fun j =>
      integral_mono (integrable_zero _ _ _) (a j).trial.int.integrableOn
        (fun t => (a j).trial.pos t))
  have u : r ≤ᵐ[volume] (fun t => min (h*R t) (2*R t)) := by
    have j := (d.int.const_mul h).inf (d.int.const_mul 2)
    apply ae_le_of_forall_setIntegral_le i j
    intro S hm _
    exact le_of_tendsto (v.sets S hm) (Eventually.of_forall fun j' =>
      integral_mono (a j').trial.int.integrableOn j.integrableOn (cap j'))
  let U := fun t => min (h*R t) (2*R t)
  let w := fun t => max 0 (min (r t) (U t))
  have e : w =ᵐ[volume] r := by
    filter_upwards [k,u] with t ht hi
    exact (congrArg (max 0) (min_eq_left hi)).trans (max_eq_right ht)
  have wle (t) : w t ≤ U t := max_le (nn t) (min_le_right _ _)
  have mw : Measurable w := measurable_const.max (m.min
    ((measurable_const.mul d.continuous.measurable).min
      (measurable_const.mul d.continuous.measurable)))
  refine ⟨w,⟨mw,fun _ => le_max_left _ _,fun t => (wle t).trans (min_le_right _ _),
    (integral_congr_ae e).trans (v.mass fun j => (a j).trial)⟩,?_,e⟩
  exact fun t => (wle t).trans (min_le_left _ _)

private theorem test_root (d : State n q p k R) :
    MemLp (fun t => √(R t)) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq d.continuous.sqrt.aestronglyMeasurable).mpr
    (d.int.congr (ae_of_all _ fun t => (Real.sq_sqrt (d.positive t).le).symm))

private def recover (R : ℝ → ℝ) (X : Line) (t : ℝ) := R t + X t * √(R t)

private theorem recover_eq (d : State n q p k R) (j : X =ᵐ[volume] fun t => (r-R) t / √(R t)) :
    recover R X =ᵐ[volume] r := by
  filter_upwards [j] with t ht
  rw [recover,ht,Pi.sub_apply,div_mul_cancel₀ _ (sqrt_pos.mpr (d.positive _)).ne',
    add_sub_cancel]

private theorem recover_int (d : State n q p k R) (X : Line) :
    Integrable (recover R X) := d.int.add ((Lp.memLp X).integrable_mul (test_root d))

private theorem recover_meas (d : State n q p k R) (X : Line) :
    Measurable (recover R X) :=
  d.continuous.measurable.add ((Lp.stronglyMeasurable X).measurable.mul d.continuous.measurable.sqrt)

private theorem recover_phase (d : State n q p k R) (a : r =ᵐ[volume] recover R X) (W : Line) :
    phase R W (r-R) = ⟪X,W⟫ := by
  rw [phase,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a] with t ht
  rw [Real.inner_apply,Pi.sub_apply,ht,recover,add_sub_cancel_left,
    mul_div_cancel_right₀ _ (sqrt_pos.mpr (d.positive t)).ne']

private theorem weak_recover {U : ℕ → Line} (d : State n q p k R)
    (a : ∀ i, y i =ᵐ[volume] recover R (U i))
    (v : ∀ Y : Line, Tendsto (fun i => ⟪U i,Y⟫) atTop (𝓝 ⟪X,Y⟫)) :
    WeakTests y (recover R X) := by
  intro g m b
  obtain ⟨C,c⟩ := b
  have j : MemLp (fun t => √(R t)*g t) 2 (volume : Measure ℝ) := by
    apply memLp_two_iff_integrable_sq
      (d.continuous.measurable.sqrt.mul m).aestronglyMeasurable |>.mpr
    refine (d.int.mul_const (C^2)).mono'
      ((d.continuous.measurable.sqrt.mul m).pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with t
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt (d.positive _).le,← sq_abs (g t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (c t) _) (d.positive _).le
  let Y := j.toLp _
  have e (x : Line) : (∫ t, recover R x t * g t) = (∫ t, R t*g t) + ⟪x,Y⟫ := by
    have l : Integrable (fun t => x t * (√(R t)*g t)) := (Lp.memLp x).integrable_mul j
    have h := d.int.mul_bdd m.aestronglyMeasurable (ae_of_all _ c)
    have u : ⟪x,Y⟫ = ∫ t, x t * (√(R t)*g t) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [j.coeFn_toLp] with t ht
      rw [Real.inner_apply,ht]
    simp only [recover,add_mul,mul_assoc,integral_add h l,u]
  rw [e]
  refine ((v Y).const_add (∫ t, R t*g t)).congr fun i => ?_
  rw [← e]
  exact integral_congr_ae ((a i).symm.mono fun t ht => congrArg (· * g t) ht)

private theorem weak_select (d : State n q p k R)
    (a : ∀ i, Admissible l h k R W (y i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r, Trial R r ∧ (∀ t, r t ≤ h * R t) ∧
      phase R W (r-R) = 0 ∧ WeakTests (y ∘ φ) r := by
  have b (i) := (a i).trial.diff d
  choose Z hx u using fun i => ((b i).test d).2
  have bound (i) : ‖Z i‖ ≤ 1 := by nlinarith [u i,((b i).small d).2]
  obtain ⟨φ,X,w,_,e⟩ := TwoSlot.hilbert_weak_subseq zero_le_one bound
  have c (i) := (recover_eq d (hx (φ i))).symm
  have t := weak_recover (y := y ∘ φ) d c e
  obtain ⟨r,j,g,l⟩ := t.enclose d (fun i => a (φ i)) (recover_meas d X) (recover_int d X)
  refine ⟨φ,w,r,j,g,?_,t.change l⟩
  rw [recover_phase d l W]
  exact tendsto_nhds_unique (e W) (tendsto_const_nhds.congr fun i =>
    (a (φ i)).section_eq.symm.trans (recover_phase d (c i) W))

/-- Truncating the test, with the same integrable error for the whole
sequence, permits singular Riesz columns. -/
private theorem WeakTests.extend (v : WeakTests y r) (d : State n q p k R)
    (j : Trial R r) (a : ∀ i, Trial R (y i)) {g : ℝ → ℝ} (m : Measurable g)
    (i : Integrable (fun t => R t * g t)) :
    Tendsto (fun l => ∫ t, y l t * g t) atTop (𝓝 (∫ t, r t * g t)) := by
  let F := fun (n : ℕ) t => if ‖g t‖ ≤ (n:ℝ) then g t else 0
  have mf (n) : Measurable (F n) :=
    Measurable.ite (measurableSet_le m.norm measurable_const) m measurable_const
  have bf (n) : ∀ t, ‖F n t‖ ≤ (n:ℝ) := by
    intro t
    unfold F
    split
    · assumption
    · simp
  let H := fun (n : ℕ) t => 2 * ‖R t * g t‖ * (if ‖g t‖ ≤ (n:ℝ) then (0:ℝ) else 1)
  have hi (n) : Integrable (H n) := by
    refine (i.norm.const_mul 2).mul_bdd
      (Measurable.ite (measurableSet_le m.norm measurable_const)
        measurable_const measurable_const).aestronglyMeasurable (c := 1) ?_
    filter_upwards with t
    split <;> simp
  have small : Tendsto (fun n => ∫ t, H n t) atTop (𝓝 0) := by
    have z := tendsto_integral_of_dominated_convergence (F := H) (f := fun _ => (0:ℝ))
      (fun t => 2*‖R t*g t‖) (fun n => (hi n).aestronglyMeasurable)
      (i.norm.const_mul _) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · simpa using z
    · dsimp only [H]
      split <;> simp [mul_nonneg]
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖g t‖)] with n hn
      simp only [H,ite_eq_left hn,mul_zero]
  have distBound {u : ℝ → ℝ} (w : Trial R u) (n : ℕ) :
      dist (∫ t, u t*g t) (∫ t, u t*F n t) ≤ ∫ t, H n t := by
    have l : Integrable (fun t => u t*g t) := by
      apply (i.norm.const_mul 2).mono' (w.meas.mul m).aestronglyMeasurable
      filter_upwards with t
      rw [Pi.mul_apply,norm_mul,norm_mul,Real.norm_of_nonneg (d.positive t).le,Real.norm_of_nonneg (w.pos t),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (w.cap _) (norm_nonneg _)
    rw [dist_eq_norm,← integral_sub l (w.int.mul_bdd (mf n).aestronglyMeasurable
      (ae_of_all _ (bf n)))]
    apply norm_integral_le_of_norm_le (hi n)
    filter_upwards with t
    dsimp only [F,H]
    split
    · simp
    · simp only [mul_zero,sub_zero,mul_one,norm_mul,Real.norm_of_nonneg (d.positive t).le,
        Real.norm_of_nonneg (w.pos t),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (w.cap _) (norm_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨n,b⟩ := (small.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (v (F n) (mf n) ⟨_,bf n⟩) (ε/3)
    (by positivity)] with l hl
  have u := dist_triangle4 (∫ t, y l t*g t) (∫ t, y l t * F n t)
    (∫ t, r t * F n t) (∫ t, r t * g t)
  have z := distBound j n
  rw [dist_comm] at z
  exact u.trans_lt (by linarith [distBound (a l) n])

private theorem weak_potential (d : State n q p k R) (m : Measurable k)
    (b : WeakTests y r) (j : Trial R r) (a : ∀ i, Trial R (y i)) (t : ℝ) :
    Tendsto (fun l => potential k (y l) t) atTop (𝓝 (potential k r t)) := by
  let g := fun z => k (z-t)
  have i : Integrable (fun z => R z * g z) := by
    apply ((d.column t).comp_sub_right t).congr
    filter_upwards with z
    simp only [g,add_sub_cancel]
    ring
  have e (u : ℝ → ℝ) : potential k u t = ∫ z, u z * g z := by
    rw [← integral_add_left_eq_self (fun z => u z*g z) t]
    unfold potential revConv
    apply integral_congr_ae
    filter_upwards with z
    simp only [g,add_sub_cancel_left,mul_comm]
  simp_rw [e]
  exact b.extend d j a (m.comp (measurable_id.sub measurable_const)) i

private theorem weak_section (d : ProfileFacts n α f)
    (a : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i)) :
    let k := edgeLag n α
    let R := edgeRho n f
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r, Admissible l h k R W r ∧ WeakTests (y ∘ φ) r ∧
      ∀ t, Tendsto (fun i => potential k (y (φ i)) t) atTop (𝓝 (potential k r t)) := by
  intro k R
  obtain ⟨φ,w,r,j,b,c,e⟩ := weak_select (state d) a
  have m : Measurable k := seriesLag_measurable _ _ _ _
  have v := weak_potential (state d) m e j (fun i => (a (φ i)).trial)
  exact ⟨φ,w,r,⟨j,b,fun t => ge_of_tendsto (v t)
    (Eventually.of_forall fun i => (a (φ i)).floor t),c⟩,e,v⟩

private theorem output_limit (d : ProfileFacts n α f) {e : BareExponents n} (m : Slice α e)
    (pl : 0 < l) (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (v : ∀ t, Tendsto (fun i => potential (edgeLag n α) (y i) t) atTop
      (𝓝 (potential (edgeLag n α) r t))) :
    Tendsto (fun i => outputTerm e (edgeLag n α) (y i)) atTop
      (𝓝 (outputTerm e (edgeLag n α) r)) := by
  let k := edgeLag n α
  let R := edgeRho n f
  let Q := e.Q+1
  have pq := add_pos e.Q_pos zero_lt_one
  have g := finite_formula d zero_lt_one (band_self d le_rfl) d.pn pq (pos_tilt e) m.high_balance
  apply tendsto_integral_of_dominated_convergence
    (fun t => 2^Q * finitePower (tilt e) Q k R t)
    (fun i => (finite_formula d pl (a i) d.pn pq (pos_tilt e) m.high_balance).1.aestronglyMeasurable)
    (g.1.const_mul _) (fun i => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · have b := (a i).pos (state d) pl t
    rw [finitePower,Real.norm_of_nonneg (mul_pos (exp_pos _) (rpow_pos_of_pos b _)).le,
      finitePower,mul_left_comm,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ potential k R t from (d.posB t).le)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow b.le ((a i).upper (state d) t) pq.le)
      (exp_pos _).le
  · exact ((v t).rpow_const (Or.inr pq.le)).const_mul _

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Attainment at a fixed positive tilt -/

variable {l h K D : ℝ} {W : Line} {e : BareExponents n}
variable {y : ℕ → ℝ → ℝ} {s : ℝ}

private theorem strict_power_support {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (ps : 0 < s) (ne : y ≠ x) :
    x*(b*x)^s + (s+1)*((y-x)*(b*x)^s) < y*(b*y)^s := by
  rcases hx.eq_or_lt with rfl|px
  · have v := lt_of_le_of_ne hy (Ne.symm ne)
    simp only [mul_zero,zero_rpow ps.ne',add_zero]
    exact mul_pos v (rpow_pos_of_pos (mul_pos hb v) _)
  have w : -1 ≤ y/x-1 := by linarith [div_nonneg hy px.le]
  have m : y/x-1 ≠ 0 := sub_ne_zero.mpr ((div_eq_one_iff_eq px.ne').not.mpr ne)
  have g := one_add_mul_self_lt_rpow_one_add w m (show 1 < s+1 by linarith)
  rw [add_sub_cancel,Real.rpow_add_one' (div_nonneg hy px.le) (add_pos ps zero_lt_one).ne',Real.div_rpow hy px.le] at g
  have pb := rpow_pos_of_pos hb s
  have pc := rpow_pos_of_pos px s
  rw [Real.mul_rpow hb.le px.le,Real.mul_rpow hb.le hy]
  field_simp at g
  linarith only [mul_lt_mul_of_pos_left g pb]

private theorem power_support {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < b) (ps : 0 < s) :
    x*(b*x)^s + (s+1)*((y-x)*(b*x)^s) ≤ y*(b*y)^s := by
  by_cases m : y = x
  · simp [m]
  exact (strict_power_support hx hy hb ps m).le

private theorem power_tangent (d : ProfileFacts n α f)
    (a : Trial (edgeRho n f) r) (b : Trial (edgeRho n f) u) (ps : 0 < s) :
    let g := fun t => unpack n r t ^ s
    normal n s r + (s+1)*((∫ t, u t*g t) - normal n s r) ≤ normal n s u := by
  intro g
  have j := (finite_normal d a ps).1
  have v := (finite_normal d b ps).1
  have c (t) : ‖g t‖ ≤ (2 * area n)^s := by
    obtain ⟨p,m⟩ := Trial.packed d a t
    rw [Real.norm_of_nonneg (rpow_nonneg p _)]
    exact rpow_le_rpow p m ps.le
  have i : Integrable (fun t => u t*g t) :=
    b.int.mul_bdd ((unpack_meas n a.meas).pow_const s).aestronglyMeasurable (ae_of_all _ c)
  rw [normal,normal,← integral_sub i j,← integral_const_mul]
  erw [← integral_add j ((i.sub j).const_mul (s+1))]
  apply integral_mono (j.add ((i.sub j).const_mul _)) v
  intro t
  simp only [Pi.add_apply,Pi.sub_apply,powerLine,g,← sub_mul]
  exact power_support (a.pos t) (b.pos t) (exp_pos _) ps

private theorem tangent_sequence (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r)
    (b : ∀ i, Trial (edgeRho n f) (y i)) (ps : 0 < s) (w : WeakTests y r) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (normal n s r)) ∧ ∀ i, z i ≤ normal n s (y i) := by
  let g := fun t => unpack n r t ^ s
  have c : Bdd g := by
    refine ⟨(2 * area n)^s,fun t => ?_⟩
    obtain ⟨p,m⟩ := Trial.packed d a t
    rw [Real.norm_of_nonneg (rpow_nonneg p _)]
    exact rpow_le_rpow p m ps.le
  have l : Tendsto (fun i => ∫ t, y i t * g t) atTop (𝓝 (normal n s r)) :=
    w g ((unpack_meas n a.meas).pow_const _) c
  refine ⟨_,?_,fun i => power_tangent d a (b i) ps⟩
  simpa only [sub_self,mul_zero,add_zero] using!
    ((l.sub_const (normal n s r)).const_mul (s+1)).const_add (normal n s r)

private theorem upper_comparison (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Admissible l h (edgeLag n α) (edgeRho n f) W r)
    (b : ∀ i, Admissible l h (edgeLag n α) (edgeRho n f) W (y i)) (w : WeakTests y r)
    (v : ∀ t, Tendsto (fun i => potential (edgeLag n α) (y i) t) atTop
      (𝓝 (potential (edgeLag n α) r t))) :
    let k := edgeLag n α
    ∀ B > objective e k r, ∀ᶠ i in atTop, objective e k (y i) < B := by
  intro k B hb
  have s := sub_pos.mpr e.hp
  obtain ⟨z,hz,hi⟩ := tangent_sequence d a.trial (fun i => (b i).trial) s w
  have pn := (finite_normal d a.trial s).2
  have p : 0 < outputTerm e k r :=
    (finite_formula d pl a.band d.pn (add_pos e.Q_pos zero_lt_one) (pos_tilt e)
      m.high_balance).2.1
  have u : Tendsto (fun i => numerator e k (y i)) atTop (𝓝 (numerator e k r)) :=
    (((output_limit d m pl (fun i => (b i).band) v).const_mul (tilt e)).log
      (mul_pos (pos_tilt e) p).ne').div_const (tilt e)
  have l := (u.const_mul (n:ℝ)).sub ((hz.log pn.ne').div_const (e.p-1))
  filter_upwards [l.eventually (gt_mem_nhds hb),hz.eventually (lt_mem_nhds pn)] with i h pos
  exact lt_of_le_of_lt (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (log_le_log pos (hi i)) s.le)) h

private theorem maximizing_sequence {X : Type} {F : X → ℝ} {P : X → Prop}
    (ex : ∃ x, P x) :
    ∃ u : ℕ → X, (∀ i, P (u i)) ∧ ∀ x, P x → ∀ b < F x, ∀ᶠ i in atTop, b < F (u i) := by
  let S := F '' {x | P x}
  have ne : S.Nonempty := (show {x | P x}.Nonempty from ex).image _
  by_cases m : BddAbove S
  · have h (i : ℕ) : ∃ x, P x ∧ sSup S - 1/((i:ℝ)+1) < F x := by
      obtain ⟨_,⟨x,hx,rfl⟩,v⟩ := exists_lt_of_lt_csSup ne
        (sub_lt_self (sSup S) (by positivity : (0:ℝ) < 1/((i:ℝ)+1)))
      exact ⟨x,hx,v⟩
    choose u hu hv using h
    refine ⟨u,hu,fun x p b t => ?_⟩
    have a := t.trans_le (le_csSup m (mem_image_of_mem F (show x ∈ {x | P x} from p)))
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr a))] with i hi
    exact lt_trans (by linarith) (hv i)
  · have h (i : ℕ) : ∃ x, P x ∧ (i:ℝ) < F x := by
      by_contra! bad
      exact m ⟨i,by rintro _ ⟨x,hx,rfl⟩; exact bad _ hx⟩
    choose u hu hv using h
    refine ⟨u,hu,fun _ _ b _ => ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with i hi
    exact hi.trans (hv i)

private def Maximizes (e : BareExponents n) (l h : ℝ) (k R : ℝ → ℝ) (W : Line) (r : ℝ → ℝ) :=
  Admissible l h k R W r ∧
    ∀ u, Admissible l h k R W u → objective e k u ≤ objective e k r

private theorem attainment_section (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h) (W : Line) (m : Slice α e) :
    ∃ r, Maximizes e l h (edgeLag n α) (edgeRho n f) W r := by
  let k := edgeLag n α
  let R := edgeRho n f
  obtain ⟨y,b,v⟩ := maximizing_sequence (P := Admissible l h k R W)
    (F := objective e k) ⟨R,competitor_base d w W⟩
  obtain ⟨φ,st,r,a,j,c⟩ := weak_section d b
  refine ⟨r,a,fun u x => le_of_not_gt fun bad => ?_⟩
  obtain ⟨B,hB,kB⟩ := exists_between bad
  have z := upper_comparison d m w.pos a (fun i => b (φ i)) (y := y ∘ φ) j c B hB
  obtain ⟨i,h₁,h₂⟩ := (z.and (st.tendsto_atTop.eventually (v u x B kB))).exists
  exact h₁.asymm h₂

private theorem optimal_sequence (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    {E : ℕ → BareExponents n} (m : ToEdge α E) :
    let R := edgeRho n f
    let k := edgeLag n α
    ∃ y : ℕ → ℝ → ℝ, (∀ i, Maximizes (E i) l h k R W (y i)) ∧
      Tendsto (fun i => variance R (y i-R)) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ t, ‖y i t - R t‖) atTop (𝓝 0) ∧
      Tendsto (fun i => objective (E i) k (y i)) atTop
        (𝓝 ((n:ℝ) * edgeTerm n α R - ∫ t, entropyLine n R t)) := by
  intro R k
  choose u a using fun i => attainment_section d w W (m.slice i)
  have o (i) : objective (E i) k R ≤ objective (E i) k (u i) + 0 := by
    rw [add_zero]
    exact (a i).2 _ (competitor_base d w W)
  have b (i) := (a i).1
  exact ⟨u,a,competitive d w g m b tendsto_const_nhds o,
    competitive_l1 d w g m b tendsto_const_nhds o,value_limit d w g m b tendsto_const_nhds o⟩

private def SelectionNear (n : ℕ) (α : ℝ) (k R : ℝ → ℝ) (W : Line) (l h : ℝ) :=
  let tests := fun r : ℝ → ℝ =>
    Measurable r ∧ (∫ t, r t) = 1 ∧ (∀ t, 0 ≤ r t ∧ r t ≤ h*R t) ∧
    (∀ t, l * potential k R t ≤ potential k r t) ∧ probe R W r = probe R W R
  ∀ E : ℕ → BareExponents n, (∀ i, (E i).α = α) → (∀ i, IsUnweightedSymmetric (E i)) →
    Tendsto (fun i => (E i).a) atTop (𝓝 0) →
    ∃ y : ℕ → ℝ → ℝ, (∀ i, tests (y i) ∧
      ∀ r, tests r → objective (E i) k r ≤ objective (E i) k (y i)) ∧
      Tendsto (fun i => variance R (y i - R)) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ t, ‖y i t - R t‖) atTop (𝓝 0) ∧
      Tendsto (fun i => objective (E i) k (y i)) atTop
        (𝓝 ((n:ℝ) * (∫ t, potential k R t ^ (α/((n:ℝ)-α)+1) - step t) -
          ∫ t, entropyLine n R t))

private theorem Window.cut (w : Window q K l h) :
    Window q K l (min h 2) :=
  ⟨w.pos,w.left,lt_min w.right one_lt_two,(min_le_left _ _).trans w.cap,
    fun t ht => w.slope t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩⟩

private theorem test_iff (d : State n q p k R) (w : h ≤ 2) :
    Admissible l h k R W r ↔
      Measurable r ∧ (∫ t, r t) = 1 ∧ (∀ t, 0 ≤ r t ∧ r t ≤ h*R t) ∧
      (∀ t, l * potential k R t ≤ potential k r t) ∧ probe R W r = probe R W R := by
  constructor
  · exact fun a => ⟨a.trial.meas,a.trial.mass,fun t => ⟨a.trial.pos t,a.cap t⟩,a.floor,
      sub_eq_zero.mp ((a.trial.phase_eq d _).symm.trans a.section_eq)⟩
  · rintro ⟨m,b,y,p,c⟩
    have t : Trial R r := ⟨m,fun t => (y t).1,fun t => (y t).2.trans
      (mul_le_mul_of_nonneg_right w (d.positive _).le),b⟩
    exact ⟨t,fun t => (y t).2,p,(t.phase_eq d _).trans (sub_eq_zero.mpr c)⟩

private theorem selection_near (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K) :
    SelectionNear n α (edgeLag n α) (edgeRho n f) W l (min h 2) := by
  intro E s a z
  obtain ⟨y,j,b,c,v⟩ := optimal_sequence d w.cut g (E := E) ⟨fun i => ⟨s i,a i⟩,z⟩
  have u : edgeTerm n α (edgeRho n f) =
      ∫ t, potential (edgeLag n α) (edgeRho n f) t ^ (α/((n:ℝ)-α)+1) - step t :=
    integral_congr_ae (ae_of_all _ (base_formula d zero_lt_one (band_self d le_rfl)))
  rw [u] at v
  refine ⟨y,fun i => ⟨(test_iff g.base (min_le_right h 2)).mp (j i).1,?_⟩,b,c,v⟩
  exact fun r t => (j i).2 _ ((test_iff g.base (min_le_right h 2)).mpr t)

private def StrongLocal (n : ℕ) (α q : ℝ) (k R : ℝ → ℝ) : Prop :=
  ∃ (W : Line) (l h δ : ℝ), 0 < l ∧ l < 1 ∧ 1 < h ∧ h ≤ 2 ∧ 0 < δ ∧
    (∀ᶠ ε in 𝓝[>] (0:ℝ),
      (probe R W (slide R (-ε)) < probe R W R ∧ probe R W R < probe R W (slide R ε)) ∨
      (probe R W (slide R ε) < probe R W R ∧ probe R W R < probe R W (slide R (-ε)))) ∧
    SelectionNear n α k R W l h ∧
    ∀ r : ℝ → ℝ, Measurable r → (∫ t, r t) = 1 →
      (∀ t, 0 ≤ r t ∧ r t ≤ h * R t) →
      (∀ t, l * potential k R t ≤ potential k r t) → probe R W r = probe R W R →
      Integrable (densityChange n R r) ∧ Integrable (potentialChange q k R r) ∧
      Integrable (fun t => (r t - R t)^2 / R t) ∧
      δ * variance R (r-R) ≤ cost n q k R r ∧ (cost n q k R r ≤ 0 → r =ᵐ[volume] R)

private theorem strong_local (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (f : ℝ → ℝ)
    (a : Stable n α f) :
    StrongLocal n α (α/((n:ℝ)-α)) (edgeLag n α) (edgeRho n f) := by
  have d := ProfileFacts.of_stable ha ho a
  obtain ⟨W,D,K,g⟩ := transverse d a
  obtain ⟨l,h,w⟩ := window_exists (α/((n:ℝ)-α)) g.gt
  refine ⟨W,l,min h 2,_,w.pos,w.left,lt_min w.right one_lt_two,min_le_right _ _,
    strictly_gapped g.gt g.nn g.lt,g.motion,selection_near d w g,?_⟩
  intro r m b y p c
  have t : Trial (edgeRho n f) r := ⟨m,fun t => (y t).1,fun t => (y t).2.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (d.pr _).le),b⟩
  have z : Admissible l h (edgeLag n α) (edgeRho n f) W r :=
    ⟨t,fun t => (y t).2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (d.pr _).le),p,
      (t.phase_eq g.base W).trans (sub_eq_zero.mpr c)⟩
  obtain ⟨i,j,v⟩ := coercive d w g z
  exact ⟨i,j,((t.diff g.base).test g.base).1,v,trial_strict d w g z⟩

private theorem tilt_scale_limit {E : ℕ → BareExponents n} (m : ToEdge α E) :
    Tendsto (fun i => (E i).P * tilt (E i)) atTop (𝓝 ((n:ℝ)*(α/((n:ℝ)-α)+1))) := by
  let q := α/((n:ℝ)-α)
  have z := (m.zero.const_mul q).const_add ((n:ℝ)*(q+1))
  rw [mul_zero,add_zero] at z
  exact z.congr fun i => (m.slice i).scale.symm

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Uniform estimates for the Euler update -/

variable {y : ℕ → ℝ → ℝ} {G F : ℝ → ℝ}

/-- Truncate a nonnegative multiplier against a common integrable majorant. -/
private theorem trunc_mul (m : Measurable G) (b : ∀ i t, 0 ≤ y i t)
    (hi : ∀ i, Integrable (y i)) (ht : ∀ i, Integrable (fun t => G t * y i t))
    (gn : ∀ t, 0 ≤ G t) (h : ∀ i t, G t * y i t ≤ F t) (jf : Integrable F)
    (v : Tendsto (fun i => ∫ t, y i t) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t, G t * y i t) atTop (𝓝 0) := by
  let J := fun (n : ℕ) => {t | (n:ℝ) < G t}
  have mj (n) : MeasurableSet (J n) := measurableSet_lt measurable_const m
  have pf (t) := (mul_nonneg (gn t) (b 0 t)).trans (h 0 t)
  have z : Tendsto (fun n => ∫ t, (J n).indicator F t) atTop (𝓝 0) := by
    have j := tendsto_integral_of_dominated_convergence (F := fun n => (J n).indicator F)
      (f := fun _ => (0:ℝ)) F
      (fun n => (jf.indicator (mj n)).aestronglyMeasurable) jf
      (fun _ => ae_of_all _ fun t => (norm_indicator_le_norm_self _ _).trans_eq
        (Real.norm_of_nonneg (pf t))) (ae_of_all _ fun t => ?_)
    · simpa using j
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (G t))] with n hn
      exact (indicator_of_notMem (show t ∉ J n from not_lt.mpr hn) _).symm
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun i =>
    hx.trans_le (integral_nonneg fun t => mul_nonneg (gn t) (b _ _)),fun x hx => ?_⟩
  obtain ⟨n,u⟩ := (z.eventually (gt_mem_nhds (half_pos hx))).exists
  have c : Tendsto (fun i => (n:ℝ) * ∫ t, y i t) atTop (𝓝 0) := by
    simpa using v.const_mul (n:ℝ)
  filter_upwards [c.eventually (gt_mem_nhds (half_pos hx))] with i e
  have j : (∫ t, G t*y i t) ≤ (n:ℝ)*(∫ t, y i t) + ∫ t, (J n).indicator F t := by
    rw [← integral_const_mul,← integral_add ((hi i).const_mul _) (jf.indicator (mj n))]
    apply integral_mono (ht i) (((hi i).const_mul _).add (jf.indicator (mj n)))
    intro t
    simp only [Pi.add_apply]
    by_cases a : (n:ℝ) < G t
    · rw [indicator_of_mem (show t ∈ J n from a)]
      exact (h _ _).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (b i t)))
    rw [indicator_of_notMem (show t ∉ J n from a),add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt a) (b i t)
  exact lt_of_le_of_lt j (by linarith)

private theorem translated_mul {C : ℝ} (mg : Measurable G) (ig : Integrable G)
    (pg : ∀ t, 0 ≤ G t) (b : ∀ i t, y i t ∈ Icc (0:ℝ) C)
    (hi : ∀ i, Integrable (y i))
    (v : Tendsto (fun i => ∫ t, y i t) atTop (𝓝 0)) (x : ℕ → ℝ) :
    (∀ i, Integrable (fun z => G z * y i (x i+z))) ∧
    Tendsto (fun i => ∫ z, G z * y i (x i+z)) atTop (𝓝 0) := by
  have h (i) := (hi i).comp_add_left (x i)
  have a (i) : Integrable (fun z => G z * y i (x i+z)) :=
    ig.mul_bdd (h i).aestronglyMeasurable (ae_of_all _ fun z =>
      (Real.norm_of_nonneg (b i _).1).trans_le (b i _).2)
  refine ⟨a,trunc_mul (y := fun i z => y i (x i+z)) mg (fun i _ => (b i _).1)
    h a pg (fun i t => mul_le_mul_of_nonneg_left (b i _).2 (pg t)) (ig.mul_const C) ?_⟩
  exact v.congr fun i => (integral_add_left_eq_self _ _).symm

private def boost (lam : ℝ) (t : ℝ) := (exp (lam * min t 0))⁻¹

private theorem boost_meas (lam : ℝ) : Measurable (boost lam) :=
  (measurable_const.mul (measurable_id.min measurable_const)).exp.inv

private theorem boost_pos (lam t : ℝ) : 0 < boost lam t := inv_pos.mpr (exp_pos _)

private theorem boosted_base (d : ProfileFacts n α f) :
    let lam := (n:ℝ)-α
    let R := edgeRho n f
    Integrable (fun t => boost lam t * R t) ∧ ∃ C, ∀ t, boost lam t * R t ≤ C := by
  intro lam R
  obtain ⟨δ,pδ,C,pc,h⟩ := d.right_decay
  have b (t) : boost lam t * R t ≤ C * shape α δ t := by
    refine (mul_le_mul_of_nonneg_left (h t) (boost_pos lam _).le).trans_eq ?_
    rw [boost,mul_left_comm,← Real.exp_neg,shape,shape,← exp_add]
    unfold lam
    congr 2
    ring
  refine ⟨((shape_integrable d.order pδ).const_mul C).mono'
    ((boost_meas lam).mul d.cr.measurable).aestronglyMeasurable ?_,C,fun t =>
      (b t).trans (mul_le_of_le_one_right pc.le (shape_le d.order.le pδ.le _))⟩
  filter_upwards with t
  exact (Real.norm_of_nonneg (mul_pos (boost_pos _ t) (d.pr t)).le).trans_le (b t)

private structure Nearby (R : ℝ → ℝ) (y : ℕ → ℝ → ℝ) : Prop where
  trials : ∀ i, Trial R (y i)
  small : Tendsto (fun i => ∫ t, ‖y i t - R t‖) atTop (𝓝 0)

private def boostedDiff (lam : ℝ) (R r : ℝ → ℝ) (t : ℝ) := boost lam t * ‖r t - R t‖

private theorem Nearby.boosted (d : ProfileFacts n α f) (a : Nearby (edgeRho n f) y) :
    let lam := (n:ℝ)-α
    let R := edgeRho n f
    let F := fun i => boostedDiff lam R (y i)
    (∃ C, ∀ i t, F i t ∈ Icc (0:ℝ) C) ∧ (∀ i, Integrable (F i)) ∧
    Tendsto (fun i => ∫ t, F i t) atTop (𝓝 0) := by
  intro lam R F
  obtain ⟨j,C,b⟩ := boosted_base d
  have h (i) := (a.trials i).diff (state d)
  have hi (i) := ((h i).int (state d)).norm
  have nn (i t) : 0 ≤ F i t := mul_nonneg (boost_pos _ _).le (norm_nonneg _)
  have cap (i t) : F i t ≤ boost lam t * R t :=
    mul_le_mul_of_nonneg_left ((h i).cap _) (boost_pos _ _).le
  have v (i) : Integrable (F i) :=
    j.mono' ((boost_meas _).mul (h i).meas.norm).aestronglyMeasurable
      (ae_of_all _ fun t => (Real.norm_of_nonneg (nn i t)).trans_le (cap i t))
  exact ⟨⟨C,fun i t => ⟨nn i t,(cap i t).trans (b t)⟩⟩,v,
    trunc_mul (y := fun i t => ‖y i t - R t‖) (boost_meas lam)
      (fun _ _ => norm_nonneg _) hi v (fun _ => (boost_pos _ _).le) cap j a.small⟩

private theorem shifted_boost {lam : ℝ} (pl : 0 < lam) (t z : ℝ) :
    exp (-lam * max z 0) * boost lam t ≤ boost lam (t+z) := by
  rw [boost,boost,← Real.exp_neg,← Real.exp_neg,← exp_add,exp_le_exp]
  have w : min (t+z) 0 - max z 0 ≤ min t 0 := by grind
  linarith only [mul_le_mul_of_nonneg_left w pl.le]

private theorem boosted_column (d : ProfileFacts n α f) (_a : Trial (edgeRho n f) r)
    (t : ℝ) :
    let k := edgeLag n α
    let R := edgeRho n f
    let lam := (n:ℝ)-α
    let g := LeftEdge.residual k
    let F := boostedDiff lam R r
    ∀ᵐ z, ‖k z * (r-R) (t+z) * boost lam t‖ ≤
      F (t+z) + ‖g z‖ * F (t+z) + ‖g (-z)‖ * F (t+z) := by
  intro k R lam g F
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  obtain ⟨lo,hi⟩ := kernel_bounds (l := lam) d.order d.subcrit hz
  have nn : 0 ≤ k z := (exp_pos _).le.trans lo
  rw [norm_mul,norm_mul,Real.norm_of_nonneg nn,Real.norm_of_nonneg (boost_pos _ _).le]
  have w : k z * boost lam t ≤ boost lam (t+z) * (1+‖g z‖+‖g (-z)‖) := by
    refine (mul_le_mul_of_nonneg_right hi (boost_pos _ _).le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (shifted_boost d.pl _ _) (by positivity)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans_eq ?_
  unfold F boostedDiff
  simp only [Pi.sub_apply]
  ring

private theorem Nearby.fields (d : ProfileFacts n α f) (a : Nearby (edgeRho n f) y)
    (x : ℕ → ℝ) :
    let k := edgeLag n α
    let R := edgeRho n f
    let lam := (n:ℝ)-α
    Tendsto (fun i => adjusted lam k (y i) (x i) - adjusted lam k R (x i)) atTop (𝓝 0) := by
  intro k R lam
  let g := LeftEdge.residual k
  let F := fun i => boostedDiff lam R (y i)
  obtain ⟨⟨C,b⟩,m,v⟩ := Nearby.boosted d a
  obtain ⟨u,l⟩ := translated_mul (state d).measurable.norm d.err.norm
    (fun _ => norm_nonneg _) b m v x
  obtain ⟨u',l'⟩ := translated_mul ((state d).measurable.comp measurable_neg).norm d.err.comp_neg.norm
    (fun _ => norm_nonneg _) b m v x
  have t := (v.add l).add l'
  rw [add_zero,add_zero] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) t
  let z := x i
  let r := y i
  have c := ((m i).comp_add_left z).add (u i)
  rw [adjusted,adjusted,← sub_div,← (a.trials i).delta (state d),div_eq_mul_inv,
    potential,revConv,← integral_mul_const]
  have e := norm_integral_le_of_norm_le (c.add (u' i)) (boosted_column d (a.trials i) z)
  apply e.trans_eq
  erw [integral_add c (u' i),integral_add ((m i).comp_add_left z) (u i)]
  rw [integral_add_left_eq_self]

private theorem Nearby.relative (d : ProfileFacts n α f) (a : Nearby (edgeRho n f) y)
    (x : ℕ → ℝ) :
    let k := edgeLag n α
    let R := edgeRho n f
    Tendsto (fun i => potential k (y i) (x i) / potential k R (x i)) atTop (𝓝 1) := by
  intro k R
  let lam := (n:ℝ)-α
  obtain ⟨c,pc,C,_,h⟩ := base_adjusted d
  have v := (Nearby.fields d a x).norm.div_const c
  rw [norm_zero,zero_div] at v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) v
  have j : 0 < potential k R (x i) := d.posB _
  have p := exp_pos (lam * min (x i) 0)
  have b : c ≤ adjusted lam k R (x i) := (h _).1
  change ‖_ - 1‖ ≤ ‖adjusted lam k (y i) (x i) - adjusted lam k R (x i)‖/c
  rw [show potential k (y i) (x i) / potential k R (x i) - 1 =
      (adjusted lam k (y i) (x i) - adjusted lam k R (x i)) / adjusted lam k R (x i) by
        unfold adjusted; field_simp,
    norm_div,Real.norm_of_nonneg (pc.trans_le b).le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) pc b

private theorem Nearby.lower (d : ProfileFacts n α f) (a : Nearby (edgeRho n f) y)
    {l : ℝ} (hl : l < 1) :
    let k := edgeLag n α
    let R := edgeRho n f
    ∀ᶠ i in atTop, ∀ t, l * potential k R t ≤ potential k (y i) t := by
  intro k R
  by_contra! bad
  have ex (i) : ∃ t, (∃ w, potential k (y i) w < l*potential k R w) →
      potential k (y i) t < l*potential k R t := by
    by_cases e : ∃ w, potential k (y i) w < l*potential k R w
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun h => False.elim (e h)⟩
  choose x b using ex
  obtain ⟨i,h,j⟩ := (bad.and_eventually ((Nearby.relative d a x).eventually
    (lt_mem_nhds hl))).exists
  exact (b i h).not_ge ((lt_div_iff₀ (d.posB _)).mp j).le

variable {E : ℕ → BareExponents n}

private def columnPower (n : ℕ) (α Q : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  exp (α * min t 0) * adjusted ((n:ℝ)-α) (edgeLag n α) r t ^ Q

private def colRemainder (n : ℕ) (α Q : ℝ) (r : ℝ → ℝ) :=
  tailPower α Q (adjusted ((n:ℝ)-α) (edgeLag n α) r)

private theorem Nearby.power (d : ProfileFacts n α f) (a : Nearby (edgeRho n f) y)
    (m : ToEdge α E) (x : ℕ → ℝ) :
    let q := α/((n:ℝ)-α)
    let R := edgeRho n f
    Tendsto (fun i => columnPower n α (E i).Q (y i) (x i) -
      columnPower n α q R (x i)) atTop (𝓝 0) := by
  intro q R
  let lam := (n:ℝ)-α
  let k := edgeLag n α
  obtain ⟨c,pc,C,_,b⟩ := base_adjusted d
  have v := Nearby.fields d a x
  have z : Tendsto (fun i => adjusted lam k (y i) (x i) ^ (E i).Q -
      adjusted lam k R (x i) ^ q) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ w
    obtain ⟨u,h,φ,j,g⟩ := isCompact_Icc.tendsto_subseq (fun i => b (x (σ i)))
    have e := w.comp j.tendsto_atTop
    have z := (pc.trans_le h.1).ne'
    have t : Tendsto (fun i => adjusted lam k (y (σ (φ i))) (x (σ (φ i)))) atTop (𝓝 u) := by
      simpa only [Function.comp_def,sub_add_cancel,zero_add] using! (v.comp e).add g
    have l := (t.rpow (m.limit_q.comp e) (Or.inl z)).sub (g.rpow_const (p := q) (Or.inl z))
    rw [sub_self] at l
    exact ⟨φ,l⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have g := z.norm
  rw [norm_zero] at g
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) g
  rw [columnPower,columnPower,← mul_sub,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos d.order.le (min_le_right _ _)))

private theorem power_base (d : ProfileFacts n α f) (t : ℝ) :
    let q := α/((n:ℝ)-α)
    columnPower n α q (edgeRho n f) t = power q (edgeLag n α) (edgeRho n f) t := by
  intro q
  have e : ((n:ℝ)-α)*q = α+0 := by rw [add_zero];exact mul_div_cancel₀ _ d.pl.ne'
  have j := adjusted_factor e ((state d).posB t)
  simp only [shape,neg_zero,zero_mul,exp_zero,one_mul,sub_zero] at j
  exact j.symm

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Removing the leading exponential before taking the large power -/

variable {l ε : ℝ} {e : BareExponents n} {E : ℕ → BareExponents n}
variable {y : ℕ → ℝ → ℝ}

private def bridge (ε t s : ℝ) := exp (ε * (max t 0 - max s 0))

private def futurePart (ε : ℝ) (U : ℝ → ℝ) (t s : ℝ) :=
  if t < s then bridge ε t s * (U s - step s) else 0

private def errorPart (ε : ℝ) (k U : ℝ → ℝ) (t z : ℝ) :=
  LeftEdge.residual k z * bridge ε t (t-z) * U (t-z)

private def height (ε : ℝ) (k U : ℝ → ℝ) (t : ℝ) :=
  (∫ s, futurePart ε U t s) + ∫ z, errorPart ε k U t z

private def row (e : BareExponents n) (k r : ℝ → ℝ) :=
  conv k (finitePower (tilt e) e.Q k r)

private theorem bridge_meas (ε t : ℝ) : Measurable (bridge ε t) :=
  (measurable_const.mul (measurable_const.sub (measurable_id.max measurable_const))).exp

private theorem bridge_le (pe : 0 ≤ ε) {t s : ℝ} (h : t < s) : bridge ε t s ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pe (sub_nonpos.mpr
    (max_le_max h.le le_rfl)))

private theorem column_factor (m : Slice α e) (d : ProfileFacts n α f) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (s : ℝ) :
    let k := edgeLag n α
    finitePower (tilt e) e.Q k r s =
      exp (-(tilt e)*max s 0) * columnPower n α e.Q r s := by
  intro k
  rw [finitePower,adjusted_factor m.balance (a.pos (state d) pl s),shape,columnPower,
    sub_eq_neg_add,exp_add,neg_mul,mul_assoc]

private theorem Band.column_meas (d : ProfileFacts n α f) (a : Band l (edgeLag n α) (edgeRho n f) r)
    (Q : ℝ) : Measurable (columnPower n α Q r) :=
  (measurable_const.mul (measurable_id.min measurable_const)).exp.mul
    ((a.meas (state d) _).pow_const Q)

private theorem Band.column_bounds (d : ProfileFacts n α f) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) {Q : ℝ} (pq : 0 < Q) :
    (∀ t, 0 < columnPower n α Q r t) ∧ Bdd (columnPower n α Q r) ∧
      Integrable (fun t => columnPower n α Q r t - step t) := by
  obtain ⟨c,pc,C,_,b⟩ := uniform_adjusted d pl
  have pos (t) : 0 < columnPower n α Q r t :=
    mul_pos (exp_pos _) (rpow_pos_of_pos (pc.trans_le (b _ a t).1) _)
  refine ⟨pos,⟨C^Q,fun t => ?_⟩,?_⟩
  · rw [Real.norm_of_nonneg (pos t).le,columnPower]
    exact (mul_le_of_le_one_left (rpow_pos_of_pos (pc.trans_le (b _ a t).1) Q).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.order.le
        (min_le_right _ _)))).trans (rpow_le_rpow
          (pc.trans_le (b _ a t).1).le (b _ a t).2 pq.le)
  · refine (Band.finite_correction d pl a d.order pq (le_refl 0)).congr ?_
    filter_upwards with t
    simp only [correction,tailPower,columnPower,neg_zero,zero_mul,exp_zero,one_mul]

private theorem row_parts (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (t : ℝ) :
    let k := edgeLag n α
    let S := finitePower (tilt e) e.Q k r
    Integrable (fun z => k z * S (t-z)) ∧
    row e k r t = (∫ s in Ioi t, S s) + conv (LeftEdge.residual k) S t := by
  intro k S
  let g := LeftEdge.residual k
  obtain ⟨_,⟨C,b⟩,_⟩ := Band.column_bounds d pl a e.Q_pos
  have i := (finite_formula d pl a d.order e.Q_pos (pos_tilt e) m.balance).1
  have ms : Measurable S :=
    (measurable_const.mul measurable_id).exp.mul ((a.trial.mv (state d)).pow_const e.Q)
  have bs (s) : ‖S s‖ ≤ C := by
    rw [show S s = _ from column_factor m d pl a s,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos_tilt e).le)
        (le_max_right _ _)))).trans (b _)
  have j : Integrable (fun z => g z * S (t-z)) := d.err.mul_bdd
    (ms.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => bs _)
  have l := (i.indicator measurableSet_Ioi (s := Ioi t)).comp_sub_left t
  have h (z) : k z * S (t-z) = (Ioi t).indicator S (t-z) + g z * S (t-z) := by
    simp only [g,LeftEdge.residual,Set.indicator,mem_Ioi,
      show t < t-z ↔ z < 0 by constructor <;> intro u <;> linarith]
    split <;> ring
  refine ⟨(l.add j).congr (ae_of_all _ fun z => (h z).symm),?_⟩
  change (∫ z, k z*S (t-z)) = _
  simp_rw [h]
  rw [integral_add l j,integral_sub_left_eq_self,integral_indicator measurableSet_Ioi]
  rfl

private theorem leading_tail (pe : 0 < ε) (t : ℝ) :
    exp (ε*max t 0) * (∫ s in Ioi t, leading ε s) = 1/ε := by
  unfold leading
  rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr pe),neg_mul,exp_neg,neg_div_neg_eq]
  field_simp

private theorem height_exact (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (t : ℝ) :
    let k := edgeLag n α
    let U := columnPower n α e.Q r
    exp (tilt e * max t 0) * row e k r t = 1/tilt e + height (tilt e) k U t := by
  intro k U
  let ε := tilt e
  let S := finitePower ε e.Q k r
  let D := correction α e.Q ε (adjusted ((n:ℝ)-α) k r)
  let g := LeftEdge.residual k
  have dis : S = leading ε + D := by
    funext s
    rw [Pi.add_apply]
    exact (adjusted_factor m.balance (a.pos (state d) pl _)).trans (correction_split _ _ _ _ _)
  have w (s) : exp (ε*max t 0) * exp (-ε*max s 0) = bridge ε t s := by
    rw [bridge,← exp_add]
    congr 1
    ring
  have j : (∫ s, futurePart ε U t s) = exp (ε*max t 0) * ∫ s in Ioi t, D s := by
    rw [← integral_const_mul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with s
    simp only [futurePart,Set.indicator,mem_Ioi]
    split
    · rw [← w,mul_assoc];rfl
    · rfl
  have b : (∫ z, errorPart ε k U t z) = exp (ε * max t 0) * conv g S t := by
    rw [conv,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [errorPart,← w,show S (t-z) = _ from column_factor m d pl a (t-z)]
    unfold ε g U
    ring
  have i : Integrable D := Band.finite_correction d pl a d.order e.Q_pos (pos_tilt e).le
  rw [(row_parts d m pl a t).2,height]
  change exp (ε * max t 0) * ((∫ s in Ioi t, S s) + conv g S t) = 1/ε +
    ((∫ s, futurePart ε U t s) + ∫ z, errorPart ε k U t z)
  rw [j,b,mul_add,← add_assoc]
  congr 1
  rw [dis,integral_add' (leading_int (pos_tilt e)).1.integrableOn i.integrableOn,mul_add,
    leading_tail (pos_tilt e)]

private theorem prim_step (t : ℝ) :
    IntegrableOn step (Iio t) ∧ prim step t = max t 0 := by
  have e : step = (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) := rfl
  rw [prim,e,integrableOn_indicator_iff measurableSet_Ioi,
    setIntegral_indicator measurableSet_Ioi,Iio_inter_Ioi]
  constructor
  · exact integrableOn_const (by rw [Ioi_inter_Iio]; simp)
  · rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo]
    simp

private theorem height_zero (d : ProfileFacts n α f) (t : ℝ) :
    let Q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let R := edgeRho n f
    let S := power Q k R
    let p := (n:ℝ)*(Q+1)
    let c := ∫ t, S t - step t
    log (f t) = p*(height 0 k S t - c - max t 0) := by
  intro Q k R S p c
  have i : Integrable (fun t => S t - step t) := by
    have b := (Band.column_bounds d zero_lt_one (band_self d le_rfl) d.pq).2.2
    exact b.congr (ae_of_all _ fun t => by simp only [power_base d]; rfl)
  have m : (∫ s in Ioi t, S s-step s) = c - (prim S t - max t 0) := by
    have e : (∫ s in Iio t, S s-step s) + (∫ s in Ioi t, S s-step s) = c := by
      rw [← integral_Iic_eq_integral_Iio,intervalIntegral.integral_Iic_add_Ioi
        i.integrableOn i.integrableOn]
    rw [integral_sub ((state d).low t) (prim_step t).1] at e
    rw [← (prim_step t).2]
    unfold prim
    linarith
  have b : (∫ s, futurePart 0 S t s) = c - (prim S t - max t 0) := by
    rw [← m,← integral_indicator measurableSet_Ioi]
    simp only [futurePart,bridge,zero_mul,exp_zero,one_mul,Set.indicator,mem_Ioi]
  rw [show log (f t) = p * (-prim S t + conv (LeftEdge.residual k) S t) from d.logEq t,
    height,b]
  simp only [errorPart,bridge,zero_mul,exp_zero,mul_one,conv]
  ring

private theorem height_base_bounded (d : ProfileFacts n α f) :
    let Q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let R := edgeRho n f
    Bdd (height 0 k (power Q k R)) := by
  intro Q k R
  let S := power Q k R
  let g := LeftEdge.residual k
  have a := state d
  obtain ⟨C,b⟩ := a.cap
  have i : Integrable (fun t => S t-step t) := by
    have u := (Band.column_bounds d zero_lt_one (band_self d le_rfl) d.pq).2.2
    exact u.congr (ae_of_all _ fun t => by simp only [power_base d]; rfl)
  refine ⟨(∫ s, ‖S s-step s‖) + (∫ z, ‖g z‖*C),fun t => ?_⟩
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply norm_integral_le_of_norm_le i.norm
    filter_upwards with s
    simp only [futurePart,bridge,zero_mul,exp_zero,one_mul]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · apply norm_integral_le_of_norm_le (d.err.norm.mul_const C)
    filter_upwards with z
    simp only [errorPart,bridge,zero_mul,exp_zero,mul_one,norm_mul]
    exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)

private theorem bridge_error (pe : 0 ≤ ε) (t z : ℝ) :
    bridge ε t (t-z) ≤ exp (ε*max z 0) := by
  rw [bridge,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by grind) pe

private theorem moving_bridge {ε : ℕ → ℝ} (v : Tendsto ε atTop (𝓝 0)) (p : ∀ i, 0 ≤ ε i)
    (x : ℕ → ℝ) (z : ℝ) :
    Tendsto (fun i => bridge (ε i) (x i) (x i-z)) atTop (𝓝 1) := by
  have h : Tendsto (fun i => ε i * (max (x i) 0 - max (x i-z) 0)) atTop (𝓝 0) := by
    have lo := v.mul_const (-|z|)
    have hi := v.mul_const |z|
    rw [zero_mul] at lo hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
      (fun i => mul_le_mul_of_nonneg_left (by grind) (p i))
      (fun i => mul_le_mul_of_nonneg_left (by grind) (p i))
  simpa only [exp_zero] using! (Real.continuous_exp.tendsto _).comp h

private theorem row_meas (d : ProfileFacts n α f) (e : BareExponents n)
    (a : Trial (edgeRho n f) r) : Measurable (row e (edgeLag n α) r) := by
  let k := edgeLag n α
  have ms : Measurable (finitePower (tilt e) e.Q k r) :=
    (measurable_const.mul measurable_id).exp.mul ((a.mv (state d)).pow_const e.Q)
  have m : Measurable k := seriesLag_measurable _ _ _ _
  have g : Measurable (Function.uncurry fun t z => k z * finitePower (tilt e) e.Q k r (t-z)) :=
    (m.comp measurable_snd).mul (ms.comp (measurable_fst.sub measurable_snd))
  exact g.stronglyMeasurable.integral_prod_right'.measurable

private theorem row_pos (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (t : ℝ) :
    0 < row e (edgeLag n α) r t := by
  let k := edgeLag n α
  let S := finitePower (tilt e) e.Q k r
  have h : ∀ᵐ z, 0 < k z * S (t-z) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    have u := kernel_bounds (l := (n:ℝ)-α) d.order d.subcrit hz
    exact mul_pos ((exp_pos _).trans_le u.1)
      (mul_pos (exp_pos _) (rpow_pos_of_pos (a.pos (state d) pl _) _))
  apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ j => j.le)
    (row_parts d m pl a t).1).mpr
  rw [measure_congr (show Function.support (fun z => k z * S (t-z)) =ᵐ[volume] Set.univ from
    h.mono fun _ j => propext (iff_true_intro j.ne'))]
  simp

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

variable {l ε : ℝ} {e : BareExponents n} {E : ℕ → BareExponents n}
variable {y : ℕ → ℝ → ℝ}

private theorem future_bound {U : ℝ → ℝ} (pe : 0 ≤ ε) (t s : ℝ) :
    ‖futurePart ε U t s‖ ≤ ‖U s - step s‖ := by
  rw [futurePart]
  split
  · rename_i h
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ bridge ε t s from (exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (bridge_le pe h)
  · rw [norm_zero];exact norm_nonneg _

private theorem future_meas {U : ℝ → ℝ} (m : Measurable U) (ε t : ℝ) :
    Measurable (futurePart ε U t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((bridge_meas _ _).mul (m.sub step_meas)) measurable_const

private theorem future_integrable {U : ℝ → ℝ} (m : Measurable U)
    (j : Integrable (fun t => U t - step t)) (pe : 0 ≤ ε) (t : ℝ) :
    Integrable (futurePart ε U t) :=
  j.norm.mono' (future_meas m _ t).aestronglyMeasurable
    (ae_of_all _ fun s => future_bound pe t s)

private theorem integral_difference {A B : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (i : Integrable F)
    (a : ∀ᶠ j in atTop, Integrable (A j) ∧ Integrable (B j))
    (b : ∀ᶠ j in atTop, ∀ t, ‖A j t‖ ≤ F t ∧ ‖B j t‖ ≤ F t)
    (v : ∀ t, Tendsto (fun j => A j t - B j t) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ t, A j t) - ∫ t, B j t) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (F := fun j t => A j t - B j t)
    (f := fun _ => (0:ℝ)) (fun t => F t + F t)
    (a.mono fun _ h => (h.1.sub h.2).aestronglyMeasurable)
    (b.mono fun _ h => ae_of_all _ fun t =>
      (norm_sub_le _ _).trans (add_le_add (h t).1 (h t).2)) (i.add i) (ae_of_all _ v)
  rw [integral_zero] at h
  exact h.congr' (a.mono (fun _ j => integral_sub j.1 j.2))

private theorem future_point {U : ℕ → ℝ → ℝ} {S : ℝ → ℝ}
    {ε : ℕ → ℝ} (p : ∀ i, 0 < ε i) (l : Tendsto ε atTop (𝓝 0))
    (x : ℕ → ℝ) (s : ℝ) (v : Tendsto (fun i => U i s) atTop (𝓝 (S s))) :
    Tendsto (fun i => futurePart (ε i) (U i) (x i) s - futurePart 0 S (x i) s)
      atTop (𝓝 0) := by
  have j : Tendsto (fun i => bridge (ε i) (min (x i) s) s) atTop (𝓝 1) := by
    have b := l.mul_const (-max s 0)
    rw [zero_mul] at b
    have a : Tendsto (fun i => ε i * (max (min (x i) s) 0 - max s 0)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le b tendsto_const_nhds
        (fun i => mul_le_mul_of_nonneg_left (by grind) (p i).le)
        (fun i => mul_nonpos_of_nonneg_of_nonpos (p i).le (by grind))
    simpa only [exp_zero] using! (Real.continuous_exp.tendsto _).comp a
  have z := ((j.mul (v.sub_const (step s))).sub_const (S s - step s)).norm
  rw [one_mul,sub_self,norm_zero] at z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) z
  by_cases h : x i < s
  · simp [futurePart,h,min_eq_left h.le,bridge]
  · simp only [futurePart,ite_eq_right h,sub_self,norm_zero]
    exact norm_nonneg _

private theorem future_limit (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) (x : ℕ → ℝ) :
    let q := α/((n:ℝ)-α)
    let U := fun i => columnPower n α (E i).Q (y i)
    let S := power q (edgeLag n α) (edgeRho n f)
    Tendsto (fun i => (∫ s, futurePart (tilt (E i)) (U i) (x i) s) -
      ∫ s, futurePart 0 S (x i) s) atTop (𝓝 0) := by
  intro q U S
  let M := q+1
  have pq : 0 < q := d.pq
  obtain ⟨F,i,b⟩ := tail_power_bound d pl d.order (show 1 ≤ M by unfold M; linarith)
  have eq : S = columnPower n α q (edgeRho n f) := funext fun t => (power_base d t).symm
  have c (j) := Band.column_bounds d pl (a j) (E j).Q_pos
  have h := Band.column_bounds d pl (band_self d hl) d.pq
  apply integral_difference i
  · refine Eventually.of_forall fun j => ⟨future_integrable
      (Band.column_meas d (a j) _) (c j).2.2 (pos_tilt _).le _,?_⟩
    rw [eq]
    exact future_integrable (Band.column_meas d (band_self d hl) _) h.2.2 le_rfl _
  · filter_upwards [m.limit_q.eventually (gt_mem_nhds
      (show q < M by unfold M; linarith))] with j hj t
    rw [eq]
    exact ⟨(future_bound (pos_tilt _).le _ _).trans (b _ (a j) _ ⟨(E j).Q_pos.le,hj.le⟩ _),
      (future_bound le_rfl _ _).trans (b _ (band_self d hl) _
        ⟨pq.le,show q ≤ M by unfold M;linarith⟩ _)⟩
  · intro t
    apply future_point (fun i => pos_tilt (E i)) m.zero x t
    rw [eq]
    have j := (Nearby.power d u m (fun _ => t)).add_const (columnPower n α q (edgeRho n f) t)
    simpa only [q,zero_add,sub_add_cancel] using! j

private theorem error_estimate {U : ℝ → ℝ} {C B : ℝ} (pe : 0 ≤ ε) (he : ε ≤ B)
    (b : ∀ t, ‖U t‖ ≤ C) (k : ℝ → ℝ) (t z : ℝ) :
    ‖errorPart ε k U t z‖ ≤ ‖exp (B*max z 0) * LeftEdge.residual k z‖ * C := by
  rw [errorPart,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (show 0 ≤ bridge ε t (t-z) from (exp_pos _).le),mul_comm ‖LeftEdge.residual k z‖]
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (b _) (norm_nonneg _)
    (by positivity)
  exact (bridge_error pe _ _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he (le_max_right _ _)))

private theorem error_meas {U : ℝ → ℝ} (mg : Measurable (LeftEdge.residual k)) (m : Measurable U)
    (ε t : ℝ) : Measurable (errorPart ε k U t) :=
  (mg.mul ((bridge_meas _ _).comp (measurable_const.sub measurable_id))).mul
    (m.comp (measurable_const.sub measurable_id))

private theorem prod_small {x z : ℕ → ℝ} {C : ℝ} (a : Tendsto x atTop (𝓝 0))
    (b : ∀ i, ‖z i‖ ≤ C) : Tendsto (fun i => x i * z i) atTop (𝓝 0) := by
  have t := a.norm.mul_const C
  rw [norm_zero,zero_mul] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun i => norm_nonneg _) (fun i => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (b i) (norm_nonneg _))) t

private theorem error_point (d : ProfileFacts n α f) (m : ToEdge α E)
    (a : Nearby (edgeRho n f) y) (x : ℕ → ℝ) (z : ℝ) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let U := fun i => columnPower n α (E i).Q (y i)
    let S := power q k (edgeRho n f)
    Tendsto (fun i => errorPart (tilt (E i)) k (U i) (x i) z - errorPart 0 k S (x i) z)
      atTop (𝓝 0) := by
  intro q k U S
  let g := LeftEdge.residual k
  let r := fun i => x i-z
  have l := moving_bridge m.zero (fun i => (pos_tilt _).le) x z
  obtain ⟨C,c⟩ := (state d).cap
  have j : Tendsto (fun i => U i (r i) - S (r i)) atTop (𝓝 0) := by
    simp_rw [show S = columnPower n α q (edgeRho n f) from
      funext (fun t => (power_base d t).symm)]
    exact Nearby.power d a m r
  have w := l.sub_const 1
  rw [sub_self] at w
  have v := prod_small (z := fun i => S (r i)) w (fun i => c _)
  have h := ((l.mul j).add v).const_mul (g z)
  rw [mul_zero,add_zero,mul_zero] at h
  refine h.congr fun i => ?_
  simp only [g,r,errorPart,bridge,zero_mul,exp_zero]
  ring

private theorem error_limit (d : ProfileFacts n α f) (m : ToEdge α E) (pl : 0 < l)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) (x : ℕ → ℝ) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let U := fun i => columnPower n α (E i).Q (y i)
    let S := power q k (edgeRho n f)
    Tendsto (fun i => (∫ z, errorPart (tilt (E i)) k (U i) (x i) z) -
      ∫ z, errorPart 0 k S (x i) z) atTop (𝓝 0) := by
  intro q k U S
  let B := ((n:ℝ)-α)/2
  have p := half_pos d.pl
  let g := LeftEdge.residual k
  have i : Integrable (fun z => exp (B * max z 0) * g z) :=
    residual_series_L1 d.order d.subcrit (half_lt_self d.pl)
  obtain ⟨c,pc,C,hC,b⟩ := uniform_adjusted d pl
  obtain ⟨L,w⟩ := (state d).cap
  let M := max L (C^(q+1))
  let F := fun z => ‖exp (B*max z 0) * g z‖ * M
  have h (t) : ‖S t‖ ≤ M := (w t).trans (le_max_left _ _)
  have r : ∀ᶠ j in atTop, ∀ t, ‖U j t‖ ≤ M := by
    filter_upwards [m.limit_q.eventually (gt_mem_nhds (show q < q+1 by linarith))] with j hj t
    have z := b _ (a j) t
    rw [Real.norm_of_nonneg ((Band.column_bounds d pl (a j) (E j).Q_pos).1 t).le,columnPower]
    refine le_trans ?_ (le_max_right _ _)
    exact (mul_le_of_le_one_left (rpow_pos_of_pos (pc.trans_le z.1) _).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.order.le
        (min_le_right _ _)))).trans ((rpow_le_rpow (pc.trans_le z.1).le z.2
          (E j).Q_pos.le).trans (rpow_le_rpow_of_exponent_le hC hj.le))
  have bounds : ∀ᶠ j in atTop, ∀ z, ‖errorPart (tilt (E j)) k (U j) (x j) z‖ ≤ F z ∧
      ‖errorPart 0 k S (x j) z‖ ≤ F z := by
    filter_upwards [r,m.zero.eventually (gt_mem_nhds p)] with j hj he z
    exact ⟨error_estimate (pos_tilt _).le he.le hj _ _ _,error_estimate le_rfl p.le h _ _ _⟩
  apply integral_difference (i.norm.mul_const M) _ bounds (error_point d m u x)
  filter_upwards [bounds] with j hj
  exact ⟨(i.norm.mul_const M).mono'
    (error_meas (state d).measurable (Band.column_meas d (a j) _) _ _).aestronglyMeasurable
    (ae_of_all _ fun z => (hj z).1),
    (i.norm.mul_const M).mono'
    (error_meas (state d).measurable (state d).pow_cont.measurable _ _).aestronglyMeasurable
    (ae_of_all _ fun z => (hj z).2)⟩

private theorem height_limit (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) (x : ℕ → ℝ) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let U := fun i => columnPower n α (E i).Q (y i)
    let S := power q k (edgeRho n f)
    Tendsto (fun i => height (tilt (E i)) k (U i) (x i) - height 0 k S (x i))
      atTop (𝓝 0) := by
  intro q k U S
  have v := (future_limit d m pl hl a u x).add (error_limit d m pl a u x)
  rw [add_zero] at v
  exact v.congr fun i => by unfold height;ring

/-- The logarithm of the nondivergent factor after raising to the power P. -/
private def logAmplitude (e : BareExponents n) (k r : ℝ → ℝ) (t : ℝ) :=
  e.P * log (exp (tilt e * max t 0) * (tilt e * row e k r t))

private def offsetLog (n : ℕ) (α : ℝ) (f : ℝ → ℝ) :=
  let q := α/((n:ℝ)-α)
  let S := power q (edgeLag n α) (edgeRho n f)
  (n:ℝ)*(q+1) * ∫ t, S t - step t

private theorem amplitude_limit (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) (x : ℕ → ℝ) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let S := power q k (edgeRho n f)
    let p := (n:ℝ)*(q+1)
    Tendsto (fun i => logAmplitude (E i) k (y i) (x i) - p*height 0 k S (x i))
      atTop (𝓝 0) := by
  intro q k S p
  let U := fun i => columnPower n α (E i).Q (y i)
  let H := fun i => height (tilt (E i)) k (U i) (x i)
  let B := fun i => height 0 k S (x i)
  obtain ⟨C,c⟩ := height_base_bounded d
  have v : Tendsto (fun i => H i - B i) atTop (𝓝 0) := height_limit d m pl hl a u x
  have b : ∀ᶠ i in atTop, ‖H i‖ ≤ 1 + C := by
    filter_upwards [Metric.tendsto_nhds.mp v 1 zero_lt_one] with i hi
    rw [dist_zero_right] at hi
    exact (norm_le_norm_sub_add (H i) (B i)).trans (add_le_add hi.le (c _))
  have j := tilted_log_limit (fun i => pos_tilt (E i)) m.zero b
  have z := (tilt_scale_limit m).sub_const p
  change Tendsto _ _ (𝓝 (p - p)) at z
  rw [sub_self] at z
  have w := ((tilt_scale_limit m).mul (j.add v)).add (prod_small (z := B) z (fun i => c _))
  simp only [add_zero,mul_zero] at w
  refine w.congr fun i => ?_
  have e : exp (tilt (E i)*max (x i) 0) * (tilt (E i)*row (E i) k (y i) (x i)) =
      1 + tilt (E i)*H i := by
    rw [mul_left_comm, (height_exact d (m.slice i) pl (a i) _),mul_add,
      mul_one_div_cancel (pos_tilt _).ne']
  rw [logAmplitude,e]
  have t := pos_tilt (E i)
  unfold B
  field_simp
  ring

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}

/-! ### Restoring unit mass -/

variable {l : ℝ} {e : BareExponents n} {E : ℕ → BareExponents n}
variable {y : ℕ → ℝ → ℝ}

private def prefactor (n : ℕ) (α : ℝ) (f : ℝ → ℝ) := area n * exp (-offsetLog n α f)

private def raw (e : BareExponents n) (α : ℝ) (f r : ℝ → ℝ) (t : ℝ) :=
  exp ((n:ℝ)*t) * (prefactor n α f * (tilt e * row e (edgeLag n α) r t)^e.P)

private def unitMass (u : ℝ → ℝ) (t : ℝ) := u t / ∫ s, u s

private def updated (e : BareExponents n) (α : ℝ) (f r : ℝ → ℝ) := unitMass (raw e α f r)

private def fluctuation (e : BareExponents n) (α : ℝ) (f r : ℝ → ℝ) (t : ℝ) :=
  let q := α/((n:ℝ)-α)
  let k := edgeLag n α
  logAmplitude e k r t - (n:ℝ)*(q+1)*height 0 k (power q k (edgeRho n f)) t

private theorem prefactor_pos (d : ProfileFacts n α f) : 0 < prefactor n α f :=
  mul_pos (area_pos d.dim) (exp_pos _)

private theorem raw_meas (d : ProfileFacts n α f) (a : Trial (edgeRho n f) r) :
    Measurable (raw e α f r) :=
  (measurable_const.mul measurable_id).exp.mul
    (measurable_const.mul ((measurable_const.mul (row_meas d _ a)).pow_const _))

private theorem raw_pos (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (t : ℝ) :
    0 < raw e α f r t :=
  mul_pos (exp_pos _) (mul_pos (prefactor_pos d)
    (rpow_pos_of_pos (mul_pos (pos_tilt e) (row_pos d m pl a _)) _))

private theorem raw_exact (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) (t : ℝ) :
    let q := α/((n:ℝ)-α)
    raw e α f r t = edgeRho n f t * exp (fluctuation e α f r t - q*tilt e * max t 0) := by
  intro q
  let k := edgeLag n α
  let R := edgeRho n f
  let S := power q k R
  let p := (n:ℝ)*(q+1)
  let H := height 0 k S t
  let x := tilt e * row e k r t
  have z : 0 < x := mul_pos (pos_tilt e) (row_pos d m pl a _)
  have b : e.P * tilt e = p + q * tilt e := m.scale
  have v : log (f t) = p * (H - (∫ s, S s-step s) - max t 0) := height_zero d t
  have j : -offsetLog n α f + log (x^e.P) =
      log (f t) + (fluctuation e α f r t - q*tilt e * max t 0) := by
    change -(p * ∫ s, S s-step s) + log (x^e.P) =
      log (f t) + (e.P * log (exp (tilt e * max t 0) * x) - p * H - q*tilt e * max t 0)
    rw [log_rpow z,log_mul (exp_pos _).ne' z.ne',log_exp,v]
    linarith only [congrArg (· * max t 0) b]
  change exp ((n:ℝ)*t) * ((area n * exp (-offsetLog n α f)) * x^e.P) = _
  rw [edgeRho,← exp_log (rpow_pos_of_pos z e.P),mul_assoc (area n),← exp_add,j,exp_add,
    exp_log (d.pos t)]
  ring

private theorem all_points {P : ℕ → ℝ → Prop}
    (v : ∀ x : ℕ → ℝ, ∀ᶠ i in atTop, P i (x i)) :
    ∀ᶠ i in atTop, ∀ t, P i t := by
  have ex (i) : ∃ t, P i t → ∀ s, P i s := by
    by_cases a : ∀ s, P i s
    · exact ⟨0,fun _ => a⟩
    obtain ⟨s,h⟩ := not_forall.mp a
    exact ⟨s,fun e => (h e).elim⟩
  choose x e using ex
  exact (v x).mono e

private theorem raw_upper (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ i in atTop, ∀ t, raw (E i) α f (y i) t ≤ K * edgeRho n f t := by
  apply all_points
  intro x
  have j : Tendsto (fun i => exp (fluctuation (E i) α f (y i) (x i))) atTop (𝓝 1) := by
    simpa only [exp_zero] using!
      (Real.continuous_exp.tendsto _).comp (amplitude_limit d m pl hl a u x)
  filter_upwards [j.eventually (gt_mem_nhds hK)] with i hi
  rw [raw_exact d (m.slice i) pl (a i),mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans (exp_le_exp.mpr (sub_le_self _ ?_)) hi.le)
    (d.pr _).le
  exact mul_nonneg (mul_pos d.pq (pos_tilt _)).le (le_max_right _ _)

private theorem raw_local (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) {x : ℕ → ℝ} {t : ℝ}
    (v : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i => raw (E i) α f (y i) (x i)) atTop (𝓝 (edgeRho n f t)) := by
  let q := α/((n:ℝ)-α)
  have w := (amplitude_limit d m pl hl a u x).sub
    ((m.zero.const_mul q).mul (v.max (tendsto_const_nhds (x := (0:ℝ)))))
  rw [mul_zero,zero_mul,sub_zero] at w
  have g := ((d.cr.tendsto t).comp v).mul ((Real.continuous_exp.tendsto _).comp w)
  rw [exp_zero,mul_one] at g
  exact g.congr fun i => (raw_exact d (m.slice i) pl (a i) _).symm

private theorem raw_mass (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) :
    Tendsto (fun i => ∫ t, raw (E i) α f (y i) t) atTop (𝓝 1) := by
  rw [← d.mass]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => 2*edgeRho n f t)
    (Eventually.of_forall fun i => (raw_meas d (a i).trial).aestronglyMeasurable)
    ?_ (d.ir.const_mul _) (ae_of_all _ fun t => raw_local d m pl hl a u tendsto_const_nhds)
  filter_upwards [raw_upper d m pl hl a u one_lt_two] with i hi
  exact ae_of_all _ fun t => (Real.norm_of_nonneg (raw_pos d (m.slice i) pl (a i) t).le).trans_le (hi t)

private structure AdjustedSequence (R : ℝ → ℝ) (z : ℕ → ℝ → ℝ) : Prop where
  meas : ∀ i, Measurable (z i)
  trials : ∀ᶠ i in atTop, Trial R (z i)
  upper : ∀ K > (1:ℝ), ∀ᶠ i in atTop, ∀ t, z i t ≤ K * R t
  local_limit : ∀ t, Tendsto (fun i => z i t) atTop (𝓝 (R t))

private theorem update_sequence (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) :
    AdjustedSequence (edgeRho n f) (fun i => updated (E i) α f (y i)) := by
  let z := fun i => raw (E i) α f (y i)
  let M := fun i => ∫ t, z i t
  have v : Tendsto M atTop (𝓝 1) := raw_mass d m pl hl a u
  have mz (i) : Measurable (unitMass (z i)) :=
    (raw_meas d (a i).trial).div measurable_const
  have pos := v.eventually (lt_mem_nhds zero_lt_one)
  have cap (K : ℝ) (p : 1 < K) :
      ∀ᶠ i in atTop, ∀ t, unitMass (z i) t ≤ K * edgeRho n f t := by
    obtain ⟨b,j,h⟩ := exists_between p
    have w := v.const_mul K
    rw [mul_one] at w
    filter_upwards [pos,raw_upper d m pl hl a u j,w.eventually (lt_mem_nhds h)] with i pi hi e t
    rw [unitMass,div_le_iff₀ pi,mul_right_comm]
    exact (hi t).trans (mul_le_mul_of_nonneg_right e.le (d.pr _).le)
  refine ⟨mz,?_,cap,fun t => ?_⟩
  · filter_upwards [pos,cap 2 one_lt_two] with i pi hi
    refine ⟨mz i,fun t => (div_pos (raw_pos d (m.slice i) pl (a i) t) pi).le,hi,?_⟩
    change (∫ t, z i t / M i) = 1
    rw [integral_div,div_self pi.ne']
  · simpa only [div_one] using!
      (raw_local d m pl hl a u (tendsto_const_nhds (x := t))).div v one_ne_zero

private theorem AdjustedSequence.small (d : ProfileFacts n α f)
    (a : AdjustedSequence (edgeRho n f) y) :
    Tendsto (fun i => ∫ t, ‖y i t - edgeRho n f t‖) atTop (𝓝 0) := by
  have v := tendsto_integral_filter_of_dominated_convergence
    (F := fun i t => ‖y i t - edgeRho n f t‖) (f := fun _ => (0:ℝ))
    (edgeRho n f) (Eventually.of_forall fun i =>
      ((a.meas i).sub d.cr.measurable).norm.aestronglyMeasurable)
    (a.trials.mono fun i hi => ae_of_all _ fun t => by
      rw [norm_norm];exact (hi.diff (state d)).cap t) d.ir
    (ae_of_all _ fun t => by simpa only [sub_self,norm_zero] using!
      ((a.local_limit t).sub_const (edgeRho n f t)).norm)
  simpa only [integral_zero] using v

private theorem AdjustedSequence.lower (d : ProfileFacts n α f)
    (a : AdjustedSequence (edgeRho n f) y) (hl : l < 1) :
    let k := edgeLag n α
    let R := edgeRho n f
    ∀ᶠ i in atTop, ∀ t, l * potential k R t ≤ potential k (y i) t := by
  classical
  intro k R
  let z := fun i => if Trial R (y i) then y i else R
  have e : z =ᶠ[atTop] y := a.trials.mono (fun _ h => ite_eq_left h)
  have u : Nearby R z := by
    constructor
    · intro i
      dsimp only [z]
      split
      · assumption
      · exact base_trial d
    · exact (AdjustedSequence.small d a).congr' (e.mono fun _ h => by simp only [h];rfl)
  filter_upwards [Nearby.lower d u hl,e] with i hi he
  rwa [← he]

private theorem row_continuous (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) :
    Continuous (row e (edgeLag n α) r) := by
  let k := edgeLag n α
  let g := LeftEdge.residual k
  let S := finitePower (tilt e) e.Q k r
  have i := (finite_formula d pl a d.order e.Q_pos (pos_tilt e) m.balance).1
  have ms : Measurable S :=
    (measurable_const.mul measurable_id).exp.mul ((a.trial.mv (state d)).pow_const e.Q)
  obtain ⟨_,⟨C,b⟩,_⟩ := Band.column_bounds d pl a e.Q_pos
  have bs : MemLp S ∞ volume := by
    apply memLp_top_of_bound ms.aestronglyMeasurable C
    filter_upwards with s
    rw [show S s = _ from column_factor m d pl a s,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos_tilt e).le)
        (le_max_right _ _)))).trans (b _)
  have h : Continuous (conv g S) := by
    apply (MovingPlanes.uniform_lag d.err bs).continuous.congr
    intro t
    rw [MovingPlanes.lag,conv,← integral_sub_left_eq_self (fun z => g z*S (t-z)) volume t]
    simp only [sub_sub_cancel]
    rfl
  have c : Continuous (prim S) := continuous_prim (fun t => i.integrableOn)
  apply ((continuous_const (y := ∫ t, S t) |>.sub c).add h).congr
  intro t
  have w : (∫ s, S s) - prim S t = ∫ s in Ioi t, S s := by
    rw [sub_eq_iff_eq_add,add_comm,prim,← integral_Iic_eq_integral_Iio,
      intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn]
  rw [(row_parts d m pl a t).2]
  change (∫ s, S s) - prim S t + conv g S t = _
  rw [w]

private theorem updated_continuous (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) :
    Continuous (updated e α f r) := by
  have c : Continuous (raw e α f r) :=
    (continuous_exp.comp ((continuous_const (y := (n:ℝ))).mul (continuous_id (X := ℝ)))).mul (continuous_const.mul
      ((Real.continuous_rpow_const e.P_pos.le).comp
        (continuous_const.mul (row_continuous d m pl a))))
  exact c.div_const _

private theorem update_mass_pos (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) :
    ∀ᶠ i in atTop, 0 < ∫ t, raw (E i) α f (y i) t :=
  (raw_mass d m pl hl a u).eventually (lt_mem_nhds zero_lt_one)

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Translation of the normalized update into the constraint set -/

variable {l h D K : ℝ} {W : Line} {e : BareExponents n}
variable {y : ℕ → ℝ → ℝ}

private theorem probe_trial_limit {ι : Type} {L : Filter ι} [L.IsCountablyGenerated]
    {z : ι → ℝ → ℝ} (d : State n q p k R) (W : Line) {s : ℝ → ℝ}
    (b : ∀ᶠ i in L, Trial R (z i))
    (w : ∀ t, Tendsto (fun i => z i t) L (𝓝 (s t))) :
    Tendsto (fun i => probe R W (z i)) L (𝓝 (probe R W s)) := by
  unfold probe
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖√(R t) * W t‖ * 2) ?_ ?_ ((majorant d W).norm.mul_const 2) ?_
  · exact b.mono fun i hi => (majorant d W).aestronglyMeasurable.mul
      (hi.meas.div d.continuous.measurable).aestronglyMeasurable
  · filter_upwards [b] with i hi
    filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (div_nonneg (hi.pos t) (d.positive t).le)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (d.positive t)).mpr (hi.cap _)) (norm_nonneg _)
  · exact ae_of_all _ fun t => ((w t).div_const (R t)).const_mul _

private structure Feasible (l h : ℝ) (k R r : ℝ → ℝ) : Prop where
  trial : Trial R r
  cap : ∀ t, r t ≤ h * R t
  floor : ∀ t, l * potential k R t ≤ potential k r t

private theorem feasible_translates (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h) (ch : h ≤ 2)
    (a : AdjustedSequence (edgeRho n f) y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ Icc (-ε) ε,
      Feasible l h (edgeLag n α) (edgeRho n f) (slide (y i) z) := by
  let k := edgeLag n α
  let R := edgeRho n f
  obtain ⟨u,ul,u1⟩ := exists_between w.left
  obtain ⟨v,v1,vh⟩ := exists_between w.right
  have pu := w.pos.trans ul
  have pv := zero_lt_one.trans v1
  have close := slide_near (state d) d.uniform_log u1 v1
  obtain ⟨x,b,⟨hx,hb⟩,seg⟩ := mem_nhds_iff_exists_Ioo_subset.mp close
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hx))] with ε he he'
  filter_upwards [a.trials,a.upper (h/v) ((one_lt_div pv).mpr vh),
    AdjustedSequence.lower d a ((div_lt_one pu).mpr ul)] with i hi cap low z hz
  have c : Close u v R (slide R z) :=
    seg (Icc_subset_Ioo (by linarith : x < -ε) he hz)
  have m (t) : slide (y i) z t ≤ h * R t := by
    have ev := mul_le_mul_of_nonneg_left (c t).2 (div_pos (zero_lt_one.trans w.right) pv).le
    rw [← mul_assoc,div_mul_cancel₀ _ pv.ne'] at ev
    exact (cap (z+t)).trans ev
  refine ⟨⟨hi.meas.comp (measurable_const.add measurable_id),fun t => hi.pos _,
    fun t => (m t).trans (mul_le_mul_of_nonneg_right ch (d.pr t).le),?_⟩,m,?_⟩
  · exact (integral_add_left_eq_self (y i) z).trans hi.mass
  · intro t
    have ev := mul_le_mul_of_nonneg_left ((((state d).slide z).close_B (state d) c t).1)
      (div_pos w.pos pu).le
    rw [← mul_assoc,div_mul_cancel₀ _ pu.ne',potential_slide] at ev
    rw [potential_slide]
    exact ev.trans (low (z+t))

private theorem recenter (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h) (ch : h ≤ 2)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (a : AdjustedSequence (edgeRho n f) y) (cy : ∀ i, Continuous (y i)) :
    ∀ᶠ i in atTop, ∃ z : ℝ, Admissible l h (edgeLag n α) (edgeRho n f) W (slide (y i) z) := by
  let R := edgeRho n f
  let F := fun i z => probe R W (slide (y i) z)
  let G := fun z => probe R W (slide R z)
  let b := probe R W R
  obtain ⟨ε,o,fe,pe⟩ := (g.motion.and
    ((feasible_translates d w ch a).and self_mem_nhdsWithin)).exists
  have t : -ε ≤ ε := neg_le_self (show 0 < ε from pe).le
  have j (z) (hz : z ∈ Icc (-ε) ε) :
      Tendsto (fun i => F i z) atTop (𝓝 (G z)) :=
    probe_trial_limit g.base W (fe.mono (fun _ h => (h z hz).trial))
      (fun s => a.local_limit (z+s))
  have x := j _ (left_mem_Icc.mpr t)
  have u := j _ (right_mem_Icc.mpr t)
  have bt : ∀ᶠ i in atTop, (F i (-ε) ≤ b ∧ b ≤ F i ε) ∨ (F i ε ≤ b ∧ b ≤ F i (-ε)) := by
    rcases o with ⟨o1,o2⟩|⟨o1,o2⟩
    · filter_upwards [x.eventually (gt_mem_nhds o1),u.eventually (lt_mem_nhds o2)] with i hi hu
      exact Or.inl ⟨hi.le,hu.le⟩
    · filter_upwards [u.eventually (gt_mem_nhds o1),x.eventually (lt_mem_nhds o2)] with i hi hu
      exact Or.inr ⟨hi.le,hu.le⟩
  filter_upwards [fe,bt] with i hi hbt
  have c : ContinuousOn (F i) (Icc (-ε) ε) := fun _ _ => probe_trial_limit g.base W
    (eventually_mem_nhdsWithin.mono (fun z hz => (hi z hz).trial))
    (fun _ => ((cy i).comp (continuous_id.add continuous_const)).continuousWithinAt)
  have v : b ∈ F i '' Icc (-ε) ε := hbt.elim
    (fun o => intermediate_value_Icc t c o) (fun o => intermediate_value_Icc' t c o)
  obtain ⟨z,hz,eq⟩ := v
  have e := hi z hz
  exact ⟨z,e.trial,e.cap,e.floor,(e.trial.phase_eq g.base W).trans (sub_eq_zero.mpr eq)⟩

private theorem normal_slide (n : ℕ) (s z : ℝ) (a : ∀ t, 0 ≤ r t) :
    normal n s (slide r z) = exp ((n:ℝ)*z*s) * normal n s r := by
  rw [normal,normal,← integral_add_left_eq_self (powerLine n s r) z,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have eq : unpack n (slide r z) t = exp ((n:ℝ)*z) * unpack n r (z+t) := by
    rw [unpack,unpack,slide,← mul_assoc,← exp_add]
    ring_nf
  simp only [powerLine,eq]
  rw [Real.mul_rpow (exp_pos _).le (show 0 ≤ unpack n r (z+t) from
    mul_nonneg (exp_pos _).le (a _)),Real.exp_mul ((n:ℝ)*z) s,slide]
  ring

private theorem output_slide (e : BareExponents n) (k r : ℝ → ℝ) (z : ℝ) :
    outputTerm e k (slide r z) = exp (tilt e*z) * outputTerm e k r := by
  rw [outputTerm,outputTerm,← integral_add_left_eq_self (finitePower _ _ k r) z,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [finitePower,potential_slide]
  rw [← mul_assoc,← exp_add]
  ring_nf

private theorem objective_slide (e : BareExponents n) (k : ℝ → ℝ) (z : ℝ)
    (a : ∀ t, 0 ≤ r t) (nr : 0 < normal n (e.p-1) r) (dr : 0 < outputTerm e k r) :
    objective e k (slide r z) = objective e k r := by
  rw [objective,objective,numerator,numerator,normal_slide _ _ _ a,output_slide,mul_left_comm,
    log_mul (exp_pos _).ne' (mul_pos (pos_tilt e) dr).ne', log_exp,
    log_mul (exp_pos _).ne' nr.ne',log_exp]
  have s := sub_pos.mpr e.hp
  have t := pos_tilt e
  field_simp
  ring

private theorem finite_output (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r) :
    Integrable (finitePower (tilt e) (e.Q+1) (edgeLag n α) r) ∧
    0 < outputTerm e (edgeLag n α) r := by
  have v := finite_formula d pl a d.pn (add_pos e.Q_pos zero_lt_one) (pos_tilt e) m.high_balance
  exact ⟨v.1,v.2.1⟩

private theorem objective_max (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Maximizes e l h (edgeLag n α) (edgeRho n f) W r)
    (b : Band l (edgeLag n α) (edgeRho n f) u)
    (c : ∃ z, Admissible l h (edgeLag n α) (edgeRho n f) W (slide u z)) :
    objective e (edgeLag n α) u ≤ objective e (edgeLag n α) r := by
  obtain ⟨z,hz⟩ := c
  rw [← objective_slide e _ z b.trial.pos (finite_normal d b.trial (sub_pos.mpr e.hp)).2
    (finite_output d m pl b).2]
  exact a.2 _ hz

private theorem reweight (e : BareExponents n) :
    (n:ℝ) * (e.Q+1) / tilt e = e.p / (e.p-1) := by
  rw [← e.p_conj_eq,div_eq_iff (pos_tilt e).ne',tilt,← mul_assoc,mul_comm (e.P+1)]
  rw [show e.a * (e.P+1) = (n:ℝ) from div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne']

private theorem output_max (e : BareExponents n) {c : ℝ} (pc : 0 < c)
    (nr : 0 < normal n (e.p-1) r) (dr : 0 < outputTerm e k r)
    (du : 0 < outputTerm e k u)
    (eq : c^e.p * normal n (e.p-1) r = normal n (e.p-1) u)
    (z : objective e k u ≤ objective e k r) :
    outputTerm e k u ≤ c^(e.Q+1) * outputTerm e k r := by
  have pe := pos_tilt e
  have s := sub_pos.mpr e.hp
  apply (Real.log_le_log_iff du (mul_pos (rpow_pos_of_pos pc _) dr)).mp
  rw [log_mul (rpow_pos_of_pos pc _).ne' dr.ne',log_rpow pc]
  rw [objective,objective,numerator,numerator,log_mul pe.ne' du.ne',log_mul pe.ne' dr.ne',
    ← eq,log_mul (rpow_pos_of_pos pc _).ne' nr.ne',log_rpow pc] at z
  have i := reweight e
  have j := e.dim_pos
  field_simp at z i
  apply le_of_mul_le_mul_left _ (mul_pos j s)
  linarith only [z,congrArg (· * log c) i]

private theorem normalizer (e : BareExponents n) (nr : 0 < normal n (e.p-1) r)
    (nu : 0 < normal n (e.p-1) u) :
    ∃ c : ℝ, 0 < c ∧ c^e.p * normal n (e.p-1) r = normal n (e.p-1) u := by
  have j := zero_lt_one.trans e.hp
  let b := normal n (e.p-1) u / normal n (e.p-1) r
  have hb := div_pos nu nr
  exact ⟨b^(e.p⁻¹),rpow_pos_of_pos hb _,by rw [Real.rpow_inv_rpow hb.le j.ne',
    div_mul_cancel₀ _ nr.ne']⟩

private theorem scale_power {c s x b : ℝ} (pc : 0 < c) (hx : 0 ≤ x) (hb : 0 < b) :
    c*x * (b*(c*x))^s = c^(s+1) * (x*(b*x)^s) := by
  rw [mul_left_comm b,Real.mul_rpow pc.le (mul_nonneg hb.le hx),Real.rpow_add_one pc.ne']
  ring

private theorem unpack_update (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (pm : 0 < ∫ t, raw e α f r t) :
    let G := prefactor n α f / ∫ t, raw e α f r t
    ∀ t, unpack n (updated e α f r) t ^ (e.p-1) =
      (G^(e.p-1) * tilt e) * row e (edgeLag n α) r t := by
  intro G t
  have h := mul_pos (pos_tilt e) (row_pos d m pl a t)
  have eq : unpack n (updated e α f r) t =
      G * (tilt e * row e (edgeLag n α) r t)^e.P := by
    change exp (-(n:ℝ)*t) * (raw e α f r t / _) = _
    rw [raw,neg_mul,exp_neg]
    unfold G
    field_simp
  rw [eq,Real.mul_rpow (div_pos (prefactor_pos d) pm).le (rpow_pos_of_pos h _).le,
    ← Real.rpow_mul h.le,show e.P * (e.p-1) = 1 from div_mul_cancel₀ _
      (sub_pos.mpr e.hp).ne',Real.rpow_one,mul_assoc]

private theorem root_factor (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (pm : 0 < ∫ t, raw e α f r t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, unpack n (updated e α f r) t ^ (e.p-1) =
      c * row e (edgeLag n α) r t :=
  ⟨_,mul_pos (rpow_pos_of_pos (div_pos (prefactor_pos d) pm) _) (pos_tilt e),
    unpack_update d m pl a pm⟩

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Euler equation at a constrained maximum

Normalize the updated density to unit mass and translate it to satisfy
the section constraint. After matching the input norms, the supporting
line inequality applied to the output gives one bound for the mixed
integral. Applied to the input it gives the opposite bound. Strict
convexity then forces equality of the densities almost everywhere. -/

variable {l h D K c : ℝ} {W : Line} {e : BareExponents n} {E : ℕ → BareExponents n}

private theorem row_duality (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (b : Band l (edgeLag n α) (edgeRho n f) u) :
    let k := edgeLag n α
    let S := finitePower (tilt e) e.Q k r
    Integrable (fun s => potential k u s * S s) ∧
    (∫ s, potential k u s * S s) = ∫ t, u t * row e k r t := by
  intro k S
  have j := state d
  have i := (finite_formula d pl a d.order e.Q_pos (pos_tilt e) m.balance).1
  have ms : Measurable S :=
    (measurable_const.mul measurable_id).exp.mul ((a.trial.mv j).pow_const e.Q)
  have mk : Measurable k := seriesLag_measurable _ _ _ _
  obtain ⟨A,_,ub,_⟩ := d.bounds
  have v : Integrable (fun s => potential k u s * S s) := by
    refine (i.const_mul (2*A)).mono' ((b.trial.mv j).mul ms).aestronglyMeasurable ?_
    filter_upwards with s
    have hs : 0 ≤ S s := (mul_pos (exp_pos _) (rpow_pos_of_pos (a.pos j pl _) _)).le
    rw [norm_mul,Real.norm_of_nonneg (b.pos j pl s).le,Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right ((b.upper j s).trans
      (mul_le_mul_of_nonneg_left (ub s) (by norm_num))) hs
  refine ⟨v,?_⟩
  let F := fun s t => k (t-s) * u t * S s
  have nn (s t) : 0 ≤ F s t :=
    mul_nonneg (mul_nonneg (j.nn _) (b.trial.pos _))
      (mul_pos (exp_pos _) (rpow_pos_of_pos (a.pos j pl _) _)).le
  have val (s) : potential k u s * S s = ∫ t, F s t := by
    rw [potential,revConv,← integral_mul_const,← integral_add_left_eq_self (F s) s]
    simp only [F,add_sub_cancel_left]
  have im : Measurable (Function.uncurry F) :=
    ((mk.comp (measurable_snd.sub measurable_fst)).mul
      (b.trial.meas.comp measurable_snd)).mul (ms.comp measurable_fst)
  have h : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff im.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      refine (((b.trial.col j s).comp_add_left (-s)).mul_const (S s)).congr
        (ae_of_all _ fun t => ?_)
      simp [Function.uncurry,F,k,sub_eq_neg_add]
    · refine v.congr (ae_of_all _ fun s => ?_)
      change potential k u s * S s = ∫ t, ‖F s t‖
      rw [val]
      exact integral_congr_ae (ae_of_all _ fun t => (Real.norm_of_nonneg (nn s t)).symm)
  simp_rw [val]
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (∫ s, F s t) = u t * (∫ z, k z * S (t-z))
  rw [← integral_const_mul,← integral_sub_left_eq_self (fun z => F z t) volume t]
  simp only [F,sub_sub_cancel]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

private theorem output_pair (e : BareExponents n) (k r : ℝ → ℝ)
    (b : ∀ t, 0 < potential k r t) :
    (fun t => potential k r t * finitePower (tilt e) e.Q k r t) =
      finitePower (tilt e) (e.Q+1) k r := by
  funext t
  simp only [finitePower,Real.rpow_add_one (b t).ne']
  ring

private theorem support_scaled {x y Q : ℝ} (hx : 0 < x) (hy : 0 < y) (pc : 0 < c) (pq : 0 < Q) :
    c^(Q+1)*x^(Q+1) + ((Q+1)*c^Q) * (y*x^Q - c*x^(Q+1)) ≤ y^(Q+1) := by
  have g := power_support (mul_pos pc hx).le hy.le zero_lt_one pq
  rw [one_mul,one_mul,Real.mul_rpow pc.le hx.le] at g
  rw [Real.rpow_add_one pc.ne',Real.rpow_add_one hx.ne',Real.rpow_add_one hy.ne']
  linarith only [g]

private theorem output_comparison (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (b : Band l (edgeLag n α) (edgeRho n f) u) (pc : 0 < c)
    (w : outputTerm e (edgeLag n α) u ≤ c^(e.Q+1) * outputTerm e (edgeLag n α) r) :
    let k := edgeLag n α
    (∫ t, u t * row e k r t) ≤ c * ∫ t, r t * row e k r t := by
  intro k
  let S := finitePower (tilt e) e.Q k r
  let X := finitePower (tilt e) (e.Q+1) k r
  let Y := finitePower (tilt e) (e.Q+1) k u
  let L := (e.Q+1)*c^e.Q
  have j := state d
  have i := (finite_output d m pl a).1
  have v := (finite_output d m pl b).1
  obtain ⟨g,t⟩ := row_duality d m pl a b
  have rr := (row_duality d m pl a a).2
  rw [output_pair e _ r (a.pos j pl)] at rr
  have z (s) : c^(e.Q+1) * X s + L * (potential k u s * S s - c*X s) ≤ Y s := by
    have w := support_scaled (a.pos j pl s) (b.pos j pl s) pc e.Q_pos
    simp only [X,Y,L,S,finitePower,k]
    linarith only [mul_le_mul_of_nonneg_left w (exp_pos (-(tilt e)*s)).le]
  have le := integral_mono (i.const_mul (c^(e.Q+1)) |>.add
    ((g.sub (i.const_mul c)).const_mul L)) v z
  rw [integral_add' (i.const_mul _) ((g.sub (i.const_mul _)).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub' g (i.const_mul _),integral_const_mul] at le
  rw [← t,← rr]
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (show 0 < L from
    mul_pos (add_pos e.Q_pos zero_lt_one) (rpow_pos_of_pos pc _))
  unfold outputTerm at w
  linarith only [le,w]

private theorem equal_integrands {x y : ℝ → ℝ} (ix : Integrable x) (iy : Integrable y)
    (h : ∀ t, x t ≤ y t) (w : (∫ t, y t) ≤ ∫ t, x t) : x =ᵐ[volume] y := by
  have nn : 0 ≤ y-x := fun t => sub_nonneg.mpr (h t)
  have g := (integral_eq_zero_iff_of_nonneg nn (iy.sub ix)).mp
    (by rw [integral_sub' iy ix,(integral_mono ix iy h).antisymm w,sub_self])
  exact g.mono fun t ht => (sub_eq_zero.mp ht).symm

private theorem equality_case (d : ProfileFacts n α f) (e : BareExponents n)
    (a : Trial (edgeRho n f) r) (b : Trial (edgeRho n f) u) (pc : 0 < c)
    (eq : c^e.p * normal n (e.p-1) r = normal n (e.p-1) u)
    (z : (∫ t, u t * unpack n u t ^ (e.p-1)) ≤ c * ∫ t, r t * unpack n u t ^ (e.p-1)) :
    r =ᵐ[volume] u := by
  let s := e.p-1
  let X := powerLine n s u
  let Y := powerLine n s r
  let H := fun t => r t * unpack n u t ^ s
  have ps : 0 < s := sub_pos.mpr e.hp
  have j : Integrable X := (finite_normal d b ps).1
  have v : Integrable Y := (finite_normal d a ps).1
  have i : Integrable H := by
    apply a.int.mul_bdd ((unpack_meas n b.meas).pow_const s).aestronglyMeasurable
      (c := (2*area n)^s)
    filter_upwards with t
    obtain ⟨p,m⟩ := Trial.packed d b t
    rw [Real.norm_of_nonneg (rpow_nonneg p _)]
    exact rpow_le_rpow p m ps.le
  let G := fun t => X t + (s+1)*(c*H t-X t)
  have ig : Integrable G := j.add (((i.const_mul c).sub j).const_mul (s+1))
  have id (t) :
      G t = u t * (exp (-(n:ℝ)*t)*u t)^s +
        (s+1)*((c*r t-u t) * (exp (-(n:ℝ)*t)*u t)^s) ∧
      c^e.p * Y t = c*r t * (exp (-(n:ℝ)*t)*(c*r t))^s := by
    constructor
    · simp only [G,X,H,powerLine,unpack]
      ring
    · rw [scale_power pc (a.pos t) (exp_pos _),show s+1 = e.p from sub_add_cancel _ _]
      rfl
  have le (t) : G t ≤ c^e.p * Y t := by
    rw [(id t).1,(id t).2]
    exact power_support (b.pos t) (mul_nonneg pc.le (a.pos t)) (exp_pos _) ps
  have g : (∫ t, c^e.p * Y t) ≤ ∫ t, G t := by
    unfold G
    erw [integral_const_mul,integral_add j (((i.const_mul c).sub j).const_mul (s+1)),
      integral_const_mul,integral_sub (i.const_mul c) j,integral_const_mul]
    change c^e.p * (∫ t, Y t) = ∫ t, X t at eq
    change (∫ t, X t) ≤ c * ∫ t, H t at z
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (add_pos ps zero_lt_one).le (sub_nonneg.mpr z))
  have w := equal_integrands ig (v.const_mul _) le g
  have m : (fun t => c*r t) =ᵐ[volume] u := by
    filter_upwards [w] with t ht
    rw [(id t).1,(id t).2] at ht
    by_contra bad
    exact (strict_power_support (b.pos t) (mul_nonneg pc.le (a.pos t))
      (exp_pos _) ps bad).ne ht
  have q := integral_congr_ae m
  rw [integral_const_mul,a.mass,b.mass,mul_one] at q
  simpa only [q,one_mul] using m

private theorem fixed_point (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (b : Band l (edgeLag n α) (edgeRho n f) (updated e α f r))
    (pm : 0 < ∫ t, raw e α f r t)
    (w : objective e (edgeLag n α) (updated e α f r) ≤ objective e (edgeLag n α) r) :
    r =ᵐ[volume] updated e α f r := by
  have j := (finite_normal d a.trial (sub_pos.mpr e.hp)).2
  have v := (finite_normal d b.trial (sub_pos.mpr e.hp)).2
  obtain ⟨c,pc,t⟩ := normalizer e j v
  have le := output_max e pc j (finite_output d m pl a).2 (finite_output d m pl b).2 t w
  have q := output_comparison d m pl a b pc le
  obtain ⟨A,hA,fA⟩ := root_factor d m pl a pm
  apply equality_case d e a.trial b.trial pc t
  simp_rw [fA,← mul_assoc,mul_comm _ A,mul_assoc A,integral_const_mul]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left q hA.le

private theorem make_solutions (d : ProfileFacts n α f)
    (w : Window (α/((n:ℝ)-α)) K l h) (ch : h ≤ 2)
    (g : Transverse n (α/((n:ℝ)-α)) ((n:ℝ)*(α/((n:ℝ)-α)+1))
      (edgeLag n α) (edgeRho n f) W D K)
    (m : ToEdge α E) :
    let R := edgeRho n f
    let k := edgeLag n α
    ∃ y : ℕ → ℝ → ℝ, Nearby R y ∧ (∀ i, Band l k R (y i)) ∧
      ∀ᶠ i in atTop, 0 < (∫ t, raw (E i) α f (y i) t) ∧
        Band l k R (updated (E i) α f (y i)) ∧ y i =ᵐ[volume] updated (E i) α f (y i) := by
  intro R k
  obtain ⟨y,a,_,sm,_⟩ := optimal_sequence d w g m
  have ny : Nearby R y := ⟨fun i => (a i).1.trial,sm⟩
  have b (i) : Band l k R (y i) := (a i).1.band
  have u := update_sequence d m w.pos w.left.le b ny
  refine ⟨y,ny,b,?_⟩
  have fz := recenter d w ch g u (fun i => updated_continuous d (m.slice i) w.pos (b i))
  filter_upwards [update_mass_pos d m w.pos w.left.le b ny,u.trials,
    AdjustedSequence.lower d u w.left,fz] with i pi ti lo zi
  have hi : Band l k R (updated (E i) α f (y i)) := ⟨ti,lo⟩
  exact ⟨pi,hi,fixed_point d (m.slice i) w.pos (b i) hi pi
    (objective_max d (m.slice i) w.pos (a i) hi zi)⟩

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Continuous positive solutions for small positive tilt -/

variable {l τ : ℝ} {e : BareExponents n} {E : ℕ → BareExponents n} {y : ℕ → ℝ → ℝ}

private theorem potential_congr (k : ℝ → ℝ) (eq : r =ᵐ[volume] u) :
    potential k r = potential k u := by
  funext t
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_add_left volume t).quasiMeasurePreserving.ae eq] with z hz
  exact congrArg (k z * ·) hz

private theorem Trial.bound (d : State n q p k R) (a : Trial R r) : Bdd r := by
  obtain ⟨C,h⟩ := d.bound
  refine ⟨2*C,fun t => ?_⟩
  rw [Real.norm_of_nonneg (a.pos t)]
  exact (a.cap _).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h t)) (by norm_num))

private theorem Trial.continuous (d : State n q p k R) (a : Trial R r) (c : Continuous r) :
    Continuous (potential k r) := by
  let g := LeftEdge.residual k
  obtain ⟨C,h⟩ := a.bound d
  have eq : potential k r = fun t => prim r t + revConv g r t :=
    funext (fun t => (reverse_split k d.error a.int a.meas h t).2)
  have b : Continuous (revConv g r) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    unfold ContinuousAt revConv
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖*C)
      (Eventually.of_forall (fun x => (d.measurable.mul (a.meas.comp
        (measurable_const.add measurable_id))).aestronglyMeasurable))
      (Eventually.of_forall fun x => ae_of_all _ fun z => ?_) (d.error.norm.mul_const C)
      (ae_of_all _ fun z => ((c.tendsto (t+z)).comp
        (tendsto_id.add_const z)).const_mul _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  rw [eq]
  exact (continuous_prim (fun _ => a.int.integrableOn)).add b

private def rootField (e : BareExponents n) (r : ℝ → ℝ) := fun t => unpack n r t ^ (e.p-1)

private structure Stationary (e : BareExponents n) (α : ℝ) (r : ℝ → ℝ) (τ : ℝ) : Prop where
  slice : Slice α e
  pos : ∀ t, 0 < r t
  cont : Continuous r
  rate : 0 < τ
  equation : ∀ t, rootField e r t = τ * row e (edgeLag n α) r t

private theorem Stationary.posW (a : Stationary e α r τ) (t : ℝ) : 0 < rootField e r t :=
  rpow_pos_of_pos (mul_pos (exp_pos _) (a.pos t)) _

private theorem Stationary.recover (a : Stationary e α r τ) (t : ℝ) :
    rootField e r t ^ e.P = unpack n r t := by
  have z : 0 < unpack n r t := mul_pos (exp_pos _) (a.pos _)
  rw [rootField,← Real.rpow_mul z.le,BareExponents.P,mul_one_div_cancel (sub_pos.mpr e.hp).ne',
    Real.rpow_one]

private theorem Stationary.contW (a : Stationary e α r τ) : Continuous (rootField e r) :=
  (Real.continuous_rpow_const (sub_pos.mpr e.hp).le).comp
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul a.cont)

private def updateRate (e : BareExponents n) (α : ℝ) (f r : ℝ → ℝ) :=
  (prefactor n α f / ∫ t, raw e α f r t) ^ (e.p-1) * tilt e

private theorem stationary_of_fixed (d : ProfileFacts n α f) (m : Slice α e) (pl : 0 < l)
    (a : Band l (edgeLag n α) (edgeRho n f) r)
    (pm : 0 < ∫ t, raw e α f r t) (eq : r =ᵐ[volume] updated e α f r) :
    Stationary e α (updated e α f r) (updateRate e α f r) := by
  refine ⟨m,fun t => div_pos (raw_pos d m pl a t) pm,updated_continuous d m pl a,
    mul_pos (rpow_pos_of_pos (div_pos (prefactor_pos d) pm) _) (pos_tilt e),fun t => ?_⟩
  have j : row e (edgeLag n α) r = row e (edgeLag n α) (updated e α f r) := by
    unfold row finitePower
    rw [potential_congr _ eq]
  rw [← j]
  exact unpack_update d m pl a pm t

private theorem rate_limit (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) :
    let q := α/((n:ℝ)-α)
    Tendsto (fun i => (E i).P * (E i).Q * updateRate (E i) α f (y i))
      atTop (𝓝 ((n:ℝ)*(q+1)*q)) := by
  intro q
  have j := (tendsto_const_nhds (x := prefactor n α f)).div
    (raw_mass d m pl hl a u) one_ne_zero
  rw [div_one] at j
  have b := j.rpow m.small (Or.inl (prefactor_pos d).ne')
  rw [Real.rpow_zero] at b
  have v := ((tilt_scale_limit m).mul m.limit_q).mul b
  rw [mul_one] at v
  exact v.congr fun i => by dsimp only [updateRate,Pi.div_apply];ring

private theorem update_local (d : ProfileFacts n α f) (m : ToEdge α E)
    (pl : 0 < l) (hl : l ≤ 1)
    (a : ∀ i, Band l (edgeLag n α) (edgeRho n f) (y i))
    (u : Nearby (edgeRho n f) y) :
    TendstoLocallyUniformly (fun i => updated (E i) α f (y i)) (edgeRho n f) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t => ?_
  apply tendsto_iff_seq_tendsto.mpr
  intro x v
  let φ := fun i => (x i).1
  have j : Tendsto φ atTop atTop := tendsto_fst.comp v
  have g : ToEdge α (E ∘ φ) := ⟨fun _ => m.slice _,m.left.comp j⟩
  have b : Nearby (edgeRho n f) (y ∘ φ) := ⟨fun _ => u.trials _,u.small.comp j⟩
  have h := (raw_local d g pl hl (fun i => a (φ i)) b (tendsto_snd.comp v)).div
    ((raw_mass d m pl hl a u).comp j) one_ne_zero
  rw [div_one] at h
  exact (((d.cr.tendsto t).comp (tendsto_snd.comp v)).prodMk_nhds h).mono_right
    (nhds_le_uniformity _)

private structure Lift (α l : ℝ) (E : ℕ → BareExponents n) (f : ℝ → ℝ)
    (z : ℕ → ℝ → ℝ) (rate : ℕ → ℝ) : Prop where
  pos : 0 < l
  edge : ToEdge α E
  band : ∀ i, Band l (edgeLag n α) (edgeRho n f) (z i)
  near : Nearby (edgeRho n f) z
  convergence : TendstoUniformly z (edgeRho n f) atTop
  scale : Tendsto (fun i => (E i).P * (E i).Q * rate i) atTop
    (𝓝 ((n:ℝ)*(α/((n:ℝ)-α)+1)*(α/((n:ℝ)-α))))
  solutions : ∀ᶠ i in atTop, Stationary (E i) α (z i) (rate i)

private theorem lift_stable (d : ProfileFacts n α f) (s : Stable n α f) (m : ToEdge α E) :
    ∃ l z rate, Lift α l E f z rate := by
  classical
  let k := edgeLag n α
  let R := edgeRho n f
  obtain ⟨W,D,K,g⟩ := transverse d s
  obtain ⟨l,h,w⟩ := window_exists (α/((n:ℝ)-α)) g.gt
  obtain ⟨y,u,a,eq⟩ := make_solutions d w.cut (min_le_right _ _) g m
  let r := fun i => updated (E i) α f (y i)
  let z := fun i => if Band l k R (r i) then r i else R
  have ez : z =ᶠ[atTop] r := eq.mono fun _ h => ite_eq_left h.2.1
  have b (i) : Band l k R (z i) := by
    dsimp only [z]
    split
    · assumption
    · exact band_self d w.left.le
  have sm := AdjustedSequence.small d (update_sequence d m w.pos w.left.le a u)
  have ny : Nearby R z :=
    ⟨fun i => (b i).trial,sm.congr' (ez.mono fun i h => by simp only [h];rfl)⟩
  have cv : TendstoLocallyUniformly z R atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t => ?_
    have j := tendstoLocallyUniformly_iff_forall_tendsto.mp (update_local d m w.pos w.left.le a u) t
    exact j.congr' ((tendsto_fst.eventually ez).mono
      (fun x hx => congrArg (fun y => (R x.2,y x.2)) hx.symm))
  have vanish := (rho_vanish d).const_mul 2
  rw [mul_zero] at vanish
  have hit : TendstoUniformly z R atTop := Comparison.uniform_tail cv (fun i t =>
    (Real.norm_of_nonneg ((b i).trial.pos t)).trans_le ((b i).trial.cap t)) vanish
  refine ⟨l,z,fun i => updateRate (E i) α f (y i),w.pos,m,b,ny,hit,
    rate_limit d m w.pos w.left.le a u,?_⟩
  filter_upwards [eq,ez] with i hi e
  rw [e]
  exact stationary_of_fixed d (m.slice i) w.pos (a i) hi.1 hi.2.2

variable {z : ℕ → ℝ → ℝ} {rate : ℕ → ℝ}

private theorem Lift.point (b : Lift α l E f z rate) (t : ℝ) :
    Tendsto (fun i => z i t) atTop (𝓝 (edgeRho n f t)) :=
  b.convergence.tendsto_at t

private theorem Lift.column (d : ProfileFacts n α f) (b : Lift α l E f z rate) (t : ℝ) :
    Tendsto (fun i => potential (edgeLag n α) (z i) t) atTop
      (𝓝 (potential (edgeLag n α) (edgeRho n f) t)) := by
  have j := (Nearby.relative d b.near (fun _ => t)).mul_const (potential (edgeLag n α) (edgeRho n f) t)
  rw [one_mul] at j
  exact j.congr fun _ => div_mul_cancel₀ _ (d.posB t).ne'

private def rowRoot (e : BareExponents n) (r : ℝ → ℝ) (t : ℝ) :=
  exp ((n:ℝ)*t/2) * unpack n r t ^ ((1-(e.p-1))/2)

private def colRoot (e : BareExponents n) (k r : ℝ → ℝ) (t : ℝ) :=
  exp (-tilt e*t/2) * potential k r t ^ ((e.Q-1)/2)

private theorem Lift.rows (d : ProfileFacts n α f) (b : Lift α l E f z rate) (t : ℝ) :
    Tendsto (fun i => rowRoot (E i) (z i) t) atTop (𝓝 (√(edgeRho n f t))) := by
  let R := edgeRho n f
  have c : 0 < unpack n R t := mul_pos (exp_pos _) (d.pr _)
  have j : Tendsto (fun i => unpack n (z i) t) atTop (𝓝 (unpack n R t)) :=
    (b.point t).const_mul _
  have v := (j.rpow ((b.edge.small.const_sub 1).div_const 2) (Or.inl c.ne')).const_mul
    (exp ((n:ℝ)*t/2))
  rw [sub_zero,unpack,Real.mul_rpow (exp_pos _).le (d.pr _).le,← exp_mul,← mul_assoc,
    ← exp_add,show (n:ℝ)*t/2 + -(n:ℝ)*t*(1/2) = 0 by ring,exp_zero,one_mul,
    ← Real.sqrt_eq_rpow] at v
  exact v

private theorem Lift.cols (d : ProfileFacts n α f) (b : Lift α l E f z rate) (t : ℝ) :
    Tendsto (fun i => colRoot (E i) (edgeLag n α) (z i) t) atTop
      (𝓝 (weight (α/((n:ℝ)-α)) (edgeLag n α) (edgeRho n f) t)) := by
  have j := ((b.edge.zero.neg.mul_const t).div_const 2).rexp.mul
    ((Lift.column d b t).rpow ((b.edge.limit_q.sub_const 1).div_const 2)
      (Or.inl (d.posB t).ne'))
  rw [neg_zero,zero_mul,zero_div,exp_zero,one_mul] at j
  exact j

private theorem packed_decay {C δ : ℝ} (a : Trial R r)
    (w : ∀ t, R t ≤ C * shape n δ t) (t : ℝ) :
    unpack n r t ≤ (2*C) * exp (-((n:ℝ)+δ)*max t 0) := by
  have j := (a.cap t).trans (mul_le_mul_of_nonneg_left (w t) (by norm_num))
  refine (mul_le_mul_of_nonneg_left j (exp_pos (-(n:ℝ)*t)).le).trans_eq ?_
  rw [shape,← mul_assoc 2,mul_left_comm,← exp_add]
  congr 2
  rcases le_total t 0 with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  rw [min_eq_right h,max_eq_left h]
  ring

private theorem Lift.row_decay (d : ProfileFacts n α f) (b : Lift α l E f z rate) :
    ∃ σ > 0, ∃ C ≥ 0, ∀ᶠ i in atTop, ∀ t,
      ‖rowRoot (E i) (z i) t‖ ≤ C * exp (-((n:ℝ)/2)*max (-t) 0 - σ*max t 0) := by
  obtain ⟨δ,pδ,C,pc,h⟩ := d.right_decay
  let M := max (2*C) 1
  have pm : 1 ≤ M := le_max_right _ _
  have j := b.edge.small.const_mul ((n:ℝ)+δ)
  rw [mul_zero] at j
  refine ⟨δ/4,by positivity,M,zero_le_one.trans pm,?_⟩
  filter_upwards [b.edge.small.eventually (gt_mem_nhds zero_lt_one),
    j.eventually (gt_mem_nhds (half_pos pδ))] with i hi lo t
  let s := (1-((E i).p-1))/2
  have ps : 0 < s := half_pos (sub_pos.mpr hi)
  have us : s ≤ 1 := by unfold s; linarith [(E i).hp]
  have a := (b.band i).trial
  have v := (packed_decay a h t).trans
    (mul_le_mul_of_nonneg_right (le_max_left (2*C) 1) (exp_pos _).le)
  have pu := (Trial.packed d a t).1
  have cap := rpow_le_rpow pu v ps.le
  rw [Real.mul_rpow (zero_le_one.trans pm) (exp_pos _).le,← exp_mul] at cap
  have u : M ^ s ≤ M := (rpow_le_rpow_of_exponent_le pm us).trans_eq (Real.rpow_one _)
  rw [rowRoot,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (rpow_nonneg pu _)]
  apply (mul_le_mul_of_nonneg_left (cap.trans (mul_le_mul_of_nonneg_right u (exp_pos _).le))
    (exp_pos ((n:ℝ)*t/2)).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (zero_le_one.trans pm)
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,max_eq_left (neg_nonneg.mpr ht)]
    exact le_of_eq (by ring)
  rw [max_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
  unfold s
  linarith only [mul_le_mul_of_nonneg_right lo.le ht]

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Removing one range direction at finite tilt

For the upper bound on the third singular number it suffices to remove
any one-dimensional range direction. Projecting off the row factor itself
annihilates the entire step contribution. Thus the auxiliary multiplier
in the projection theorem can be taken identically equal to one. -/

open private line_bound one_dim_image from HlsLean.Foundations.LeftEdgeGap

variable {l τ : ℝ} {e : BareExponents n} {E : ℕ → BareExponents n}
variable {z : ℕ → ℝ → ℝ} {rate : ℕ → ℝ}

private theorem col_split (m : Slice α e) (t : ℝ) :
    -tilt e*t/2 + ((n:ℝ)-α)*min t 0*((e.Q-1)/2) =
      ((n:ℝ)/2-α) * max (-t) 0 - tilt e/2 * max t 0 := by
  rcases le_total t 0 with h|h
  · rw [min_eq_left h,max_eq_left (neg_nonneg.mpr h),max_eq_right h]
    linear_combination t/2 * m.balance
  rw [min_eq_right h,max_eq_right (neg_nonpos.mpr h),max_eq_left h]
  ring

private theorem col_factor (m : Slice α e) (k r : ℝ → ℝ)
    (t : ℝ) (p : 0 < potential k r t) :
    colRoot e k r t = adjusted ((n:ℝ)-α) k r t ^ ((e.Q-1)/2) *
      exp (((n:ℝ)/2-α)*max (-t) 0 - tilt e/2 * max t 0) := by
  rw [colRoot,← col_split m,exp_add,exp_mul (((n:ℝ)-α)*min t 0),adjusted,
    Real.div_rpow p.le (exp_pos _).le]
  have h := rpow_pos_of_pos (exp_pos (((n:ℝ)-α)*min t 0)) ((e.Q-1)/2)
  field_simp

private theorem Lift.column_decay (d : ProfileFacts n α f) (b : Lift α l E f z rate) :
    ∃ C ≥ 0, ∀ᶠ i in atTop, ∀ t,
      ‖colRoot (E i) (edgeLag n α) (z i) t‖ ≤
        C * exp (max ((n:ℝ)/2-α) 0 * max (-t) 0 - tilt (E i)/2 * max t 0) := by
  let q := α/((n:ℝ)-α)
  let k := edgeLag n α
  obtain ⟨c,pc,C,hc,w⟩ := uniform_adjusted d b.pos
  have hh : 0 < C := zero_lt_one.trans_le hc
  have hq : 0 < q := d.pq
  let M := max (c^(-1:ℝ)) (C^(q+1))
  have pm : 0 ≤ M := le_trans (rpow_pos_of_pos pc _).le (le_max_left _ _)
  refine ⟨M,pm,?_⟩
  filter_upwards [b.edge.limit_q.eventually (gt_mem_nhds (lt_add_one q))] with i hi t
  let s := ((E i).Q-1)/2
  let x := adjusted ((n:ℝ)-α) k (z i) t
  have a : x ∈ Icc c C := w _ (b.band i) t
  have px := pc.trans_le a.1
  have j : x^s ≤ M := by
    rcases le_total x 1 with h|h
    · have u : -1 ≤ s := by unfold s;linarith [(E i).Q_pos]
      have v := rpow_le_rpow_of_exponent_ge px h u
      apply v.trans
      refine le_trans ?_ (le_max_left _ _)
      rw [Real.rpow_neg_one,Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le pc a.1
    · have u : s ≤ q+1 := by unfold s;linarith
      exact ((rpow_le_rpow_of_exponent_le h u).trans (rpow_le_rpow px.le a.2
        (add_pos hq zero_lt_one).le)).trans (le_max_right _ _)
  rw [col_factor (b.edge.slice i) _ _ _ ((b.band i).pos (state d) b.pos t),norm_mul,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (rpow_pos_of_pos px _).le]
  exact mul_le_mul j (exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)) _)) (exp_pos _).le pm

private theorem row_in_line {σ C : ℝ} (pn : 0 < (n:ℝ)) (ps : 0 < σ)
    (m : Measurable r)
    (a : ∀ t, ‖r t‖ ≤ C * exp (-((n:ℝ)/2) * max (-t) 0 - σ*max t 0)) :
    ∃ v : Line, v =ᵐ[volume] r := by
  obtain ⟨v,h,_⟩ := line_bound m.aestronglyMeasurable
    ((shape_integrable pn (mul_pos (by norm_num : (0:ℝ) < 2) ps)).const_mul (C^2))
    (ae_of_all _ fun t => by
      have j := pow_le_pow_left₀ (norm_nonneg _) (a t) 2
      rw [Real.norm_eq_abs,sq_abs,mul_pow,← exp_nat_mul] at j
      apply j.trans_eq
      rw [shape,show min t 0 = -max (-t) 0 by grind]
      push_cast
      ring_nf)
  exact ⟨v,h⟩

private theorem rowRoot_meas (e : BareExponents n) (m : Measurable r) :
    Measurable (rowRoot e r) :=
  (((measurable_const.mul measurable_id).div_const (2:ℝ)).exp).mul
    ((unpack_meas n m).pow_const _)

private theorem colRoot_meas (e : BareExponents n) (d : State n q p k R) (a : Trial R r) :
    Measurable (colRoot e k r) :=
  (((measurable_const.mul measurable_id).div_const (2:ℝ)).exp).mul
    ((a.mv d).pow_const _)

private theorem projected_third (A : Op) (a : ℝ) (v : Line) :
    (a • A).singularValue 2 ≤ (projectedOp a v A).singularValue 1 := by
  let J := a • A - projectedOp a v A
  have h : J.singularValue 1 = 0 := by
    apply one_dim_image J v
    intro u
    have e : J u = a • ((‖v‖^2)⁻¹ • (⟪v,A u⟫ • v)) := by
      change a • A u - a • (A u - (‖v‖^2)⁻¹ • (⟪v,A u⟫ • v)) = _
      rw [smul_sub,sub_sub_cancel]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)))
  have eq : projectedOp a v A + J = a • A := add_sub_cancel _ _
  have b := (projectedOp a v A).singularValue_add_index_le J 1 1
  rw [eq,h,add_zero] at b
  exact b

private def rootKernel (e : BareExponents n) (k r : ℝ → ℝ) (t s : ℝ) :=
  rowRoot e r t * colRoot e k r s * k (t-s)

private def LowIndex (e : BareExponents n) (α : ℝ) (r : ℝ → ℝ) (τ : ℝ) :=
  ∃ T : Op, Riesz.Represents T (rootKernel e (edgeLag n α) r) ∧
    (((√(e.P*e.Q*τ)) • T).singularValue 2 : ℝ) < 1

private theorem root_ne_zero (d : ProfileFacts n α f) {U : Line}
    (h : U =ᵐ[volume] fun t => √(edgeRho n f t)) : U ≠ 0 := by
  have e : ‖U‖^2 = 1 := by
    rw [Riesz.sq_norm,← d.mass]
    exact integral_congr_ae (h.mono fun t ht => by
      dsimp only
      rw [ht]
      exact Real.sq_sqrt (d.pr t).le)
  intro u
  simp [u] at e

private theorem spectral_start (d : ProfileFacts n α f) (s : Stable n α f) :
    let q := α/((n:ℝ)-α)
    let k := edgeLag n α
    let R := edgeRho n f
    ∃ (T : Op) (U : Line), Riesz.Represents T (kernel q k R) ∧
      (U =ᵐ[volume] fun t => √(R t)) ∧ U ≠ 0 ∧
      ((projectedOp (√((n:ℝ)*(q+1)*q)) U T).singularValue 1 : ℝ) < 1 := by
  intro q k R
  obtain ⟨M,ac,_,T,U,act,root,val⟩ := d.realization
  obtain ⟨N,na,w⟩ := s.2.2.2.2.2
  let _ := ProfileFacts.prob d
  obtain rfl := action_unique ac na
  refine ⟨T,U,act,root,root_ne_zero d root,?_⟩
  rw [val]
  nlinarith [(ProfileFacts.gap d ac w).2.1]

set_option maxHeartbeats 1600000 in
private theorem Lift.low_index (d : ProfileFacts n α f) (s : Stable n α f)
    (b : Lift α l E f z rate) :
    ∀ᶠ i in atTop, LowIndex (E i) α (z i) (rate i) := by
  let k := edgeLag n α
  let R := edgeRho n f
  let q := α/((n:ℝ)-α)
  obtain ⟨T,U,act,root,nz,gap⟩ := spectral_start d s
  obtain ⟨σ,ps,C,pc,h⟩ := Lift.row_decay d b
  obtain ⟨D,pd,w⟩ := Lift.column_decay d b
  obtain ⟨N,j⟩ := eventually_atTop.mp (h.and w)
  let φ := fun i : ℕ => i + N
  have t : Tendsto φ atTop atTop := tendsto_add_atTop_nat N
  let A := fun i => rowRoot (E (φ i)) (z (φ i))
  let Y := fun i => colRoot (E (φ i)) k (z (φ i))
  let ε := fun i => tilt (E (φ i))
  let c := fun i => √((E (φ i)).P * (E (φ i)).Q * rate (φ i))
  have ma (i) : Measurable (A i) := rowRoot_meas _ (b.band _).trial.meas
  have mb (i) : Measurable (Y i) := colRoot_meas _ (state d) (b.band _).trial
  have pa (i) := (j (φ i) (Nat.le_add_left _ _)).1
  have pb (i) := (j (φ i) (Nat.le_add_left _ _)).2
  choose v hv using fun i => row_in_line d.pn ps (ma i) (pa i)
  let F : ProjectedFamily volume volume n α :=
    { toLine := ContinuousLinearMap.id ℝ Line
      fromLine := ContinuousLinearMap.id ℝ Line
      hp := d.order
      ho := d.subcrit
      A := A
      b := Y
      w := fun _ _ => 1
      A₀ := fun t => √(R t)
      b₀ := weight q k R
      v := v
      u := U
      nz := nz
      root := fun i => (hv i).mono fun t ht => ht.trans (mul_one _).symm
      root₀ := root
      ma := ma
      mb := mb
      rows := fun x => (Lift.rows d b x).comp t
      cols := fun x => (Lift.cols d b x).comp t
      ε := ε
      eps := fun i => pos_tilt _
      zero := b.edge.zero.comp t
      decay := by
        refine ⟨σ,ps,max C D,le_max_of_le_left pc,fun i x => ?_,fun i x => ?_,fun i x => ?_⟩
        · exact (pa i x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
        · exact (pb i x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
        · rw [sub_self,norm_zero]
          exact mul_nonneg (mul_nonneg (le_max_of_le_left pc) (pos_tilt _).le) (by positivity)
      a := c
      c := √((n:ℝ)*(q+1)*q)
      cpos := sqrt_pos.mpr (mul_pos (mul_pos d.pn (add_pos d.pq zero_lt_one)) d.pq)
      scale := b.scale.sqrt.comp t }
  obtain ⟨L,S,jL,sS,_,cv,_⟩ := F.available
  have eq : T = S := same_kernel act sS
  subst S
  have vlim := (NNReal.continuous_coe.comp (ContinuousLinearMap.continuous_singularValue 1))
    |>.continuousAt.tendsto.comp cv
  have sm : ∀ᶠ i in atTop, LowIndex (E (φ i)) α (z (φ i)) (rate (φ i)) := by
    filter_upwards [vlim.eventually (gt_mem_nhds gap)] with i hi
    exact ⟨L i,jL i,lt_of_le_of_lt
      (NNReal.coe_le_coe.mpr (projected_third (L i) (c i) (v i))) hi⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp sm
  refine eventually_atTop.mpr ⟨m+N,fun i hi => ?_⟩
  have h := hm (i-N) (by omega)
  rwa [show φ (i-N) = i by unfold φ;omega] at h

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Reconstructing the finite cylindrical system -/

open private Shells.tilt from HlsLean.Foundations.EdgeExtraction

variable {l τ c b : ℝ} {e : BareExponents n}

private structure Factors (e : BareExponents n) (τ c b : ℝ) : Prop where
  pc : 0 < c
  pb : 0 < b
  left : area n * b^e.Q = c * τ
  right : area n * c^e.P = b

private theorem choose_factors (e : BareExponents n) (pt : 0 < τ) :
    ∃ c b, Factors e τ c b := by
  let A := area n
  let x := τ / A^(e.Q+1)
  let c := x ^ ((e.P*e.Q-1)⁻¹)
  have pa : 0 < A := area_pos e.hn
  have px : 0 < x := div_pos pt (rpow_pos_of_pos pa _)
  have pc : 0 < c := rpow_pos_of_pos px _
  have h : c ^ (e.P*e.Q-1) = x :=
    Real.rpow_inv_rpow px.le (sub_pos.mpr e.PQ_gt_one).ne'
  refine ⟨c,A*c^e.P,pc,mul_pos pa (rpow_pos_of_pos pc _),?_,rfl⟩
  change A * (A*c^e.P)^e.Q = _
  rw [Real.mul_rpow pa.le (rpow_pos_of_pos pc _).le,← Real.rpow_mul pc.le]
  have eq : c^(e.P*e.Q) = x*c := by
    rw [← h,← Real.rpow_add_one pc.ne',sub_add_cancel]
  rw [eq]
  have u : x*(A^e.Q*A) = τ := by
    rw [← Real.rpow_add_one pa.ne']
    exact div_mul_cancel₀ _ (rpow_pos_of_pos pa _).ne'
  linear_combination c*u

private def firstField (e : BareExponents n) (r : ℝ → ℝ) (c t : ℝ) :=
  c * (exp (e.a*t) * rootField e r t)

private def secondField (e : BareExponents n) (k r : ℝ → ℝ) (b t : ℝ) :=
  b * (exp (-e.a*t) * potential k r t)

private theorem radial_tilt (m : Slice α e) (z : ℝ) :
    radialKernel e z = area n * (exp (e.a*z)*edgeLag n α z) := by
  rw [radialKernel,m.order]
  exact congrArg (area n * ·) (Shells.tilt m.sum z).1

private theorem a_eq_dim (e : BareExponents n) : e.a*(e.P+1) = (n:ℝ) :=
  div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne'

private theorem Stationary.posX (a : Stationary e α r τ) (g : Factors e τ c b) (t : ℝ) :
    0 < firstField e r c t :=
  mul_pos g.pc (mul_pos (exp_pos _) (a.posW _))

private theorem Stationary.powerX (a : Stationary e α r τ) (g : Factors e τ c b) (t : ℝ) :
    firstField e r c t ^ e.P = c^e.P * (exp (-e.a*t) * r t) := by
  rw [firstField,Real.mul_rpow g.pc.le (mul_pos (exp_pos _) (a.posW _)).le,
    Real.mul_rpow (exp_pos _).le (a.posW _).le,← exp_mul,a.recover,unpack,
    ← mul_assoc (exp _),← exp_add,
    show e.a*t*e.P + -(n:ℝ)*t = -e.a*t by linear_combination t*a_eq_dim e]

private theorem Stationary.energyX (a : Stationary e α r τ) (g : Factors e τ c b) (t : ℝ) :
    firstField e r c t ^ (e.P+1) = c^(e.P+1) * powerLine n (e.p-1) r t := by
  rw [Real.rpow_add_one (a.posX g t).ne',a.powerX g,Real.rpow_add_one g.pc.ne',
    firstField,powerLine,rootField,neg_mul,exp_neg]
  have := exp_pos (e.a*t)
  field_simp

private theorem Stationary.energy_int (d : ProfileFacts n α f)
    (a : Stationary e α r τ) (w : Trial (edgeRho n f) r) (g : Factors e τ c b) :
    Integrable (fun t => firstField e r c t ^ (e.P+1)) := by
  simp_rw [a.energyX g]
  exact (finite_normal d w (sub_pos.mpr e.hp)).1.const_mul _

private theorem Stationary.right (a : Stationary e α r τ) (g : Factors e τ c b) (t : ℝ) :
    secondField e (edgeLag n α) r b t =
      ∫ z, radialKernel e z * firstField e r c (t+z)^e.P := by
  rw [secondField,potential,revConv,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [radial_tilt a.slice,a.powerX g,← g.right,
    show -e.a*(t+z) = -e.a*t + -(e.a*z) by ring,exp_add,exp_neg]
  have := exp_pos (e.a*z)
  field_simp

private theorem Stationary.left (a : Stationary e α r τ) (g : Factors e τ c b)
    (p : ∀ t, 0 < potential (edgeLag n α) r t) (t : ℝ) :
    firstField e r c t =
      ∫ z, radialKernel e z * secondField e (edgeLag n α) r b (t-z)^e.Q := by
  rw [firstField,a.equation]
  change c * (exp (e.a*t) * (τ * ∫ z, edgeLag n α z *
    finitePower (tilt e) e.Q (edgeLag n α) r (t-z))) = _
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [finitePower,radial_tilt a.slice,secondField,
    Real.mul_rpow g.pb.le (mul_pos (exp_pos _) (p _)).le,
    Real.mul_rpow (exp_pos _).le (p _).le,← exp_mul]
  have h : exp (e.a*t) * exp (-tilt e*(t-z)) =
      exp (e.a*z) * exp (-e.a*(t-z)*e.Q) := by
    rw [← exp_add,← exp_add,tilt]
    ring_nf
  linear_combination
    (c * τ * edgeLag n α z * potential (edgeLag n α) r (t-z)^e.Q)*h -
    (exp (e.a*z) * exp (-e.a*(t-z)*e.Q) * edgeLag n α z *
      potential (edgeLag n α) r (t-z)^e.Q)*g.left

private theorem shape_vanish {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Tendsto (shape a d) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  refine ⟨?_,shape_tail a hd⟩
  refine (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).congr' ?_
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  simp [shape,min_eq_left ht,max_eq_right ht]

private theorem shape_squeeze {a d C : ℝ} (ha : 0 < a) (hd : 0 < d)
    (p : ∀ t, 0 < r t) (w : ∀ t, r t ≤ C * shape a d t) :
    Tendsto r (cocompact ℝ) (𝓝 0) := by
  have h := (shape_vanish ha hd).const_mul C
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun t => (p t).le) w

private theorem Stationary.first_vanish (d : ProfileFacts n α f) (a : Stationary e α r τ)
    (w : Trial (edgeRho n f) r) (g : Factors e τ c b) :
    Tendsto (firstField e r c) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨δ,pδ,C,_,h⟩ := d.right_decay
  have h₁ : 0 < (n:ℝ)-e.a := by linarith [a_eq_dim e,mul_pos (pos_a e) e.P_pos]
  have j : Tendsto (fun t => exp (-e.a*t)*r t) (cocompact ℝ) (𝓝 0) := by
    apply shape_squeeze (C := 2*C) h₁ (add_pos pδ (pos_a e))
      (fun t => mul_pos (exp_pos _) (a.pos _))
    intro t
    have m := (w.cap t).trans (mul_le_mul_of_nonneg_left (h t) (by norm_num))
    refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans_eq ?_
    rw [shape,shape,← mul_assoc 2,mul_left_comm,← exp_add]
    congr 2
    rcases le_total t 0 with ht|ht
    · rw [min_eq_left ht,max_eq_right ht]
      ring
    rw [min_eq_right ht,max_eq_left ht]
    ring
  have v := j.const_mul (c^e.P)
  rw [mul_zero] at v
  have i := v.rpow_const (p := e.P⁻¹) (Or.inr (inv_pos.mpr e.P_pos).le)
  rw [Real.zero_rpow (inv_pos.mpr e.P_pos).ne'] at i
  exact i.congr (fun t => by
    rw [← a.powerX g,Real.rpow_rpow_inv (a.posX g t).le e.P_pos.ne'])

private theorem Stationary.second_vanish (d : ProfileFacts n α f) (a : Stationary e α r τ)
    (pl : 0 < l) (w : Band l (edgeLag n α) (edgeRho n f) r) (g : Factors e τ c b) :
    Tendsto (secondField e (edgeLag n α) r b) (cocompact ℝ) (𝓝 0) := by
  let k := edgeLag n α
  obtain ⟨_,_,C,_,h⟩ := uniform_adjusted d pl
  apply shape_squeeze (r := secondField e k r b) (C := b*C) (pos_b e) (pos_a e)
    (fun t => mul_pos g.pb (mul_pos (exp_pos _) (w.pos (state d) pl _)))
  intro t
  have v := (div_le_iff₀ (exp_pos _)).mp (h _ w t).2
  rw [secondField,shape]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (exp_pos _).le)
    g.pb.le).trans_eq ?_
  rw [mul_left_comm (exp _),← exp_add,← mul_assoc b C]
  congr 2
  rw [← a.slice.sum]
  rcases le_total t 0 with ht|ht
  · rw [min_eq_left ht,max_eq_right ht]
    ring
  rw [min_eq_right ht,max_eq_left ht]
  ring

private def translateFields (x : Pair) (h : ℝ) :=
  (Unconditional.shiftC0 h x.1, Unconditional.shiftC0 h x.2)

private theorem Stationary.fields (d : ProfileFacts n α f) (a : Stationary e α r τ)
    (pl : 0 < l) (w : Band l (edgeLag n α) (edgeRho n f) r) (g : Factors e τ c b) :
    ∃ (x : Pair) (h : ℝ), (∀ t, x.1 t = firstField e r c t) ∧
      (∀ t, x.2 t = secondField e (edgeLag n α) r b t) ∧ normalized e (translateFields x h) := by
  let k := edgeLag n α
  have cx : Continuous (firstField e r c) :=
    continuous_const.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).mul a.contW)
  have cy : Continuous (secondField e k r b) :=
    continuous_const.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (w.trial.continuous (state d) a.cont))
  let x : Pair := (⟨⟨_,cx⟩,a.first_vanish d w.trial g⟩,⟨⟨_,cy⟩,a.second_vanish d pl w g⟩)
  obtain ⟨h,med,_⟩ := MorseCompactness.existsUnique_shift_median_zero
    (ae_of_all _ (a.posX g)) (a.energy_int d w.trial g)
  have p := w.pos (state d) pl
  refine ⟨x,h,fun _ => rfl,fun _ => rfl,fun t => a.posX g _,
    fun t => mul_pos g.pb (mul_pos (exp_pos _) (p _)),?_,fun t => ?_,fun t => ?_⟩
  · simpa only [MorseCompactness.medianIntegral,sub_zero] using! med
  · change firstField e r c (t+h) =
      ∫ z, radialKernel e z * secondField e k r b (t-z+h)^e.Q
    simp_rw [show ∀ z : ℝ, t-z+h = t+h-z from fun _ => by ring]
    exact a.left g p _
  · change secondField e k r b (t+h) = ∫ z, radialKernel e z * firstField e r c (t+z+h)^e.P
    simp_rw [show ∀ z : ℝ, t+z+h = t+h+z from fun _ => by ring]
    exact a.right g _

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Identification of all stable endpoint profiles -/

open Compactness
variable {l τ c b : ℝ} {e : BareExponents n} {x : Pair}

private theorem Factors.log_balance (g : Factors e τ c b) (pt : 0 < τ) :
    log c * (e.P-1)/2 + log (area n) + log b * (e.Q-1)/2 = log τ / 2 := by
  have pa := area_pos e.hn
  have j := congrArg Real.log g.left
  have k := congrArg Real.log g.right
  rw [log_mul pa.ne' (rpow_pos_of_pos g.pb _).ne',log_rpow g.pb,
    log_mul g.pc.ne' pt.ne'] at j
  rw [log_mul pa.ne' (rpow_pos_of_pos g.pc _).ne',log_rpow g.pc] at k
  linarith only [j,k]

private theorem first_log (a : Stationary e α r τ) (g : Factors e τ c b) (t : ℝ) :
    log (firstField e r c t ^ ((e.P-1)/2)) + e.a*t =
      log c * (e.P-1)/2 + log (rowRoot e r t) := by
  have pu : 0 < unpack n r t := mul_pos (exp_pos _) (a.pos _)
  rw [log_rpow (a.posX g t),firstField,log_mul g.pc.ne' (mul_pos (exp_pos _) (a.posW _)).ne',
    log_mul (exp_pos _).ne' (a.posW _).ne',log_exp,rootField,log_rpow pu,
    rowRoot,log_mul (exp_pos _).ne' (rpow_pos_of_pos pu _).ne',log_exp,log_rpow pu]
  have j : e.P * (e.p-1) = 1 := div_mul_cancel₀ _ (sub_pos.mpr e.hp).ne'
  linear_combination t/2 * a_eq_dim e + log (unpack n r t)/2 * j

private theorem second_log (g : Factors e τ c b) (s : ℝ) (p : 0 < potential k r s) :
    log (secondField e k r b s ^ ((e.Q-1)/2)) - e.a*s =
      log b * (e.Q-1)/2 + log (colRoot e k r s) := by
  have v : 0 < secondField e k r b s := mul_pos g.pb (mul_pos (exp_pos _) p)
  rw [log_rpow v,secondField,log_mul g.pb.ne' (mul_pos (exp_pos _) p).ne',
    log_mul (exp_pos _).ne' p.ne',log_exp,
    colRoot,log_mul (exp_pos _).ne' (rpow_pos_of_pos p _).ne',log_exp,log_rpow p,tilt]
  ring

private theorem system_kernel (a : Stationary e α r τ) (g : Factors e τ c b)
    (p : ∀ t, 0 < potential (edgeLag n α) r t)
    (h₁ : ∀ t, x.1 t = firstField e r c t)
    (h₂ : ∀ t, x.2 t = secondField e (edgeLag n α) r b t) :
    Function.swap (SmallWeightAndStrip.kernel e x) =
      fun t s => √τ * rootKernel e (edgeLag n α) r t s := by
  let k := edgeLag n α
  funext t s
  let X := firstField e r c t ^ ((e.P-1)/2)
  let Y := secondField e k r b s ^ ((e.Q-1)/2)
  let A := rowRoot e r t
  let B := colRoot e k r s
  have px : 0 < X := rpow_pos_of_pos (a.posX g t) _
  have py : 0 < Y := rpow_pos_of_pos (mul_pos g.pb (mul_pos (exp_pos _) (p s))) _
  have pa : 0 < A := mul_pos (exp_pos _)
    (rpow_pos_of_pos (mul_pos (exp_pos _) (a.pos _)) _)
  have pb : 0 < B := mul_pos (exp_pos _) (rpow_pos_of_pos (p s) _)
  have pt := Real.sqrt_pos.mpr a.rate
  have po := area_pos e.hn
  have eq : X * (area n * exp (e.a*(t-s))) * Y = √τ * (A*B) := by
    apply Real.log_injOn_pos (mul_pos (mul_pos px (mul_pos po (exp_pos _))) py)
      (mul_pos pt (mul_pos pa pb))
    rw [log_mul (mul_pos px (mul_pos po (exp_pos _))).ne' py.ne',
      log_mul px.ne' (mul_pos po (exp_pos _)).ne',log_mul po.ne' (exp_pos _).ne',log_exp,
      log_mul pt.ne' (mul_pos pa pb).ne',log_mul pa.ne' pb.ne',log_sqrt a.rate.le]
    have u : log X + e.a*t = log c*(e.P-1)/2 + log A := first_log a g t
    have v : log Y - e.a*s = log b*(e.Q-1)/2 + log B := second_log g s (p s)
    linarith only [u,v,g.log_balance a.rate]
  simp only [Function.swap,SmallWeightAndStrip.kernel,h₁,h₂,radial_tilt a.slice]
  change X * (area n * (exp (e.a*(t-s)) * k (t-s))) * Y =
    √τ * (A*B*k (t-s))
  linear_combination k (t-s)*eq

private theorem scale_rep {T : Op} {K : ℝ → ℝ → ℝ} (h : Riesz.Represents T K) (c : ℝ) :
    Riesz.Represents (c • T) (fun t s => c * K t s) := by
  intro w
  filter_upwards [h w,Lp.coeFn_smul c (T w)] with t ht j
  simp only [mul_assoc]
  refine ⟨ht.1.const_mul c,?_⟩
  rw [integral_const_mul,smul_apply,j,Pi.smul_apply,smul_eq_mul,ht.2]

private theorem third_rescale {T : Op} (pt : 0 < τ)
    (v : (((√(e.P*e.Q*τ)) • T).singularValue 2 : ℝ) < 1) :
    scaledThird e (√τ • T) < 1 := by
  have h := mul_pos e.P_pos e.Q_pos
  rw [ContinuousLinearMap.singularValue_smul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_of_nonneg (sqrt_nonneg _)] at v
  change e.P*e.Q*(((√τ • T).singularValue 2 : ℝ))^2 < 1
  rw [ContinuousLinearMap.singularValue_smul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,Real.sq_sqrt pt.le,← mul_assoc]
  have f := pow_lt_one₀ (mul_nonneg (sqrt_nonneg _) (NNReal.coe_nonneg _)) v
    (show (2:ℕ) ≠ 0 by decide)
  rwa [mul_pow,Real.sq_sqrt (mul_pos h pt).le] at f

private theorem translate_index (h : ℝ) {T : Op}
    (r : Riesz.Represents T (Function.swap (SmallWeightAndStrip.kernel e x)))
    (v : scaledThird e T < 1) :
    ∃ S : Op, hasKernel S (Function.swap (SmallWeightAndStrip.kernel e (translateFields x h))) ∧
      scaledThird e S < 1 := by
  let I := shiftIso h
  let S := (isoCLM I).comp (T.comp (isoCLM I.symm))
  refine ⟨S,?_,?_⟩
  · have eq : Function.swap (SmallWeightAndStrip.kernel e (translateFields x h)) =
        fun t s => SmallWeightAndStrip.kernel e x (s+h) (t+h) := by
      funext t s
      simp only [Function.swap,SmallWeightAndStrip.kernel,translateFields,
        Unconditional.shiftC0_apply,add_sub_add_right_eq_sub]
    rw [eq]
    exact translated_rep h r
  · change e.P*e.Q*(S.singularValue 2 : ℝ)^2 < 1
    rw [show S.singularValue 2 = T.singularValue 2 from singularValue_unitary_conj I I T 2]
    exact v

/-- The probability gauge is recovered from the first cylindrical field by
multiplying its P-th power by the exponential tilt and normalizing. -/
private def densityOf (e : BareExponents n) (x : Pair) (t : ℝ) := exp (e.a*t) * x.1 t ^ e.P

private theorem translated_density (a : Stationary e α r τ) (g : Factors e τ c b)
    (h₁ : ∀ t, x.1 t = firstField e r c t) (h : ℝ)
    (m : (∫ t, r t) = 1) :
    unitMass (densityOf e (translateFields x h)) = slide r h := by
  let C := c^e.P * exp (-e.a*h)
  have p : 0 < C := mul_pos (rpow_pos_of_pos g.pc _) (exp_pos _)
  have j : densityOf e (translateFields x h) = fun t => C * r (h+t) := by
    funext t
    rw [densityOf,translateFields,Unconditional.shiftC0_apply,h₁,a.powerX g]
    rw [add_comm t h,show -e.a*(h+t) = -e.a*h + -(e.a*t) by ring,exp_add,exp_neg (e.a*t)]
    have := exp_pos (e.a*t)
    unfold C
    field_simp
  rw [j]
  funext t
  simp only [unitMass,integral_const_mul,integral_add_left_eq_self,m,mul_one,slide]
  field_simp

private theorem low_index_member (d : ProfileFacts n α f) (pl : 0 < l)
    (w : Band l (edgeLag n α) (edgeRho n f) r) (a : Stationary e α r τ)
    (i : LowIndex e α r τ) (ho : e.α < 2) :
    ∃ (x : Pair) (h : ℝ), x ∈ (Unconditional.unconditionalPath e.toGlobal ho.le).morse 1 ∧
      unitMass (densityOf e x) = slide r h := by
  obtain ⟨c,b,g⟩ := choose_factors e a.rate
  obtain ⟨x,h,h₁,h₂,j⟩ := a.fields d pl w g
  obtain ⟨T,t,v⟩ := i
  have r' : Riesz.Represents (√τ • T) (Function.swap (SmallWeightAndStrip.kernel e x)) := by
    rw [system_kernel a g (w.pos (state d) pl) h₁ h₂]
    exact scale_rep t _
  obtain ⟨S,s,hS⟩ := translate_index h r' (third_rescale a.rate v)
  exact ⟨_,h,finite_morse a.slice.unweighted ho j s hS,
    translated_density a g h₁ h w.trial.mass⟩

variable {E : ℕ → BareExponents n} {z y : ℕ → ℝ → ℝ} {rate vel : ℕ → ℝ}
variable {g : ℝ → ℝ} {l' : ℝ}

private theorem compare_lifts (d : ProfileFacts n α f) (s : Stable n α f)
    (b : ProfileFacts n α g) (a : Stable n α g)
    (x : Lift α l E f z rate) (u : Lift α l' E g y vel) :
    ∀ᶠ i in atTop, ∃ h j, slide (z i) h = slide (y i) j := by
  filter_upwards [x.solutions,u.solutions,Lift.low_index d s x,Lift.low_index b a u]
    with i xi ui v w
  have ho : (E i).α < 2 := xi.slice.order.trans_lt (lt_min_iff.mp d.subcrit).1
  obtain ⟨X,h,p,e⟩ := low_index_member d x.pos (x.band i) xi v ho
  obtain ⟨Y,j,q,t⟩ := low_index_member b u.pos (u.band i) ui w ho
  obtain ⟨_,uniq,_⟩ := (Unconditional.unconditional_global_hls_uniqueness
    (E i).toGlobal ho.le 1).2
  rw [uniq,mem_singleton_iff] at p q
  exact ⟨h,j,e.symm.trans ((congrArg (fun r => unitMass (densityOf (E i) r))
    (p.trans q.symm)).trans t)⟩

private theorem Lift.orbit_limit (d : ProfileFacts n α f) (x : Lift α l E f z rate) (p : Bdd R) :
    Tendsto (fun i => orbitDist R (z i)) atTop (𝓝 (orbitDist R (edgeRho n f))) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp x.convergence (ε/2) (half_pos pe)] with i hi
  rw [dist_comm]
  exact (dist_orbit_le p (state d).bound ((x.band i).trial.bound (state d))
    (fun t => (hi t).le)).trans_lt (half_lt_self pe)

/-- Every stable solution continues to finite Morse solutions at small
positive tilt. Comparing two such continuations eliminates translations
by unit mass on the line and then the normalization at the origin. -/
private theorem stable_unique (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (s : Stable n α f) (a : Stable n α g) : f = g := by
  have d := ProfileFacts.of_stable ha ho s
  have b := ProfileFacts.of_stable ha ho a
  obtain ⟨E,h₁,h₂,tl⟩ := approach ha (lt_min_iff.mp ho).2
  have m : ToEdge α E := ⟨fun i => ⟨h₁ i,h₂ i⟩,tl⟩
  obtain ⟨l,z,rate,x⟩ := lift_stable d s m
  obtain ⟨u,y,vel,w⟩ := lift_stable b a m
  have j := Lift.orbit_limit d x (state d).bound
  have v := Lift.orbit_limit b w (state d).bound
  rw [dist_self_orbit (state d).bound] at j
  apply zero_cost d b
  apply tendsto_nhds_unique v
  refine j.congr' ?_
  filter_upwards [compare_lifts d s b a x w] with i hi
  obtain ⟨h,k,e⟩ := hi
  rw [← cost_slide _ (z i) h,← cost_slide _ (y i) k,e]

/-- An arbitrary physical profile is determined by its restriction to any
ray. The stability test uses that same restriction for the radial operator. -/
private theorem physical_unique (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (s : Stable n α f) (F : Space n → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
          ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
               Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/area n) * ∫ y, g y)
    (v : Space n) (hv : ‖v‖ = 1)
    (test : let r := fun t : ℝ => F (exp t • v)
            ∃ M : EdgeOperator n α r, edgeAction n α r M ∧ ‖M‖ ≤ 1) :
    F = source n f := by
  let r := fun t : ℝ => F (exp t • v)
  have e : source n r = F := (solution_facts ha ho F z p a i eq v hv).1
  have g : Stable n α r := by
    refine ⟨by rw [e,z],by rw [e];exact p,by rw [e];exact a,by rw [e];exact i,?_,test⟩
    unfold PhysicalLog
    rw [e]
    exact eq
  exact e.symm.trans (congrArg (source n) (stable_unique ha ho g s))

private theorem stable_profile (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (s : Stable n α f) :
    (∀ g, Stable n α g → g = f) ∧
    ∀ F : Space n → ℝ, F 0 = 1 → (∀ x, 0 < F x) →
      (∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) → Integrable F →
      (let l := (n:ℝ)-α
       let q := α/l
       let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
       ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
            Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/area n) * ∫ y, g y) →
      ∀ v : Space n, ‖v‖ = 1 →
        (let r := fun t : ℝ => F (exp t • v)
         ∃ M : EdgeOperator n α r, edgeAction n α r M ∧ ‖M‖ ≤ 1) → F = source n f :=
  ⟨fun _ t => stable_unique ha ho t s,physical_unique ha ho s⟩

end Comparison

namespace Comparison
open LeftEdge EdgeExtraction
variable {α p q : ℝ} {f k u R r v : ℝ → ℝ}
/-! ### Strict radial decrease of the limiting profile -/

open OddReflection

variable {a b l : ℝ} {e : Space n}

private theorem norm_axis (he : ‖e‖ = 1) (a : ℝ) (ha : 0 ≤ a) : ‖a • e‖ = a := by
  rw [norm_smul,he,Real.norm_of_nonneg ha,mul_one]

private theorem axial_square (he : ‖e‖ = 1) (a : ℝ) (z : Space n) :
    ‖a • e - z‖^2 = a^2 - 2*a*⟪e,z⟫ + ‖z‖^2 := by
  rw [norm_sub_sq_real,norm_smul,he,mul_one,real_inner_smul_left,Real.norm_eq_abs,sq_abs]
  ring

private theorem compare_axis (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a < b) (z : Space n) :
    ‖a • e - z‖ ≤ ‖b • e - z‖ ↔ ‖z‖ ≤ ‖(a+b) • e - z‖ := by
  have h : 0 < a+b := add_pos_of_nonneg_of_pos ha (ha.trans_lt hab)
  have j : (a+b) * (‖a • e - z‖^2 - ‖b • e - z‖^2) =
      (b-a) * (‖z‖^2 - ‖(a+b) • e - z‖^2) := by
    simp only [axial_square he]
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg z) (norm_nonneg _),← sub_nonpos,← sub_nonpos (a := ‖z‖^2)]
  constructor
  · intro v
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hab)
    rw [← j]
    exact mul_nonpos_of_nonneg_of_nonpos h.le v
  · intro v
    apply nonpos_of_mul_nonpos_right _ h
    rw [j]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hab).le v

private theorem drop_somewhere {G : ℝ → ℝ} (p : 0 < G 1)
    (v : Tendsto G atTop (𝓝 0)) {D : ℝ} (pd : 0 < D) :
    ∃ t > (0:ℝ), G (D+t) < G t := by
  by_contra! h
  have j (m : ℕ) : G 1 ≤ G (1 + D*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,show (1:ℝ) + D*(m+1) = D+(1+D*m) by ring]
      exact ih.trans (h _ (by positivity))
  have w : Tendsto (fun m : ℕ => 1+D*m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop pd)
  exact p.not_ge (ge_of_tendsto (v.comp w) (Eventually.of_forall j))

private def shellDiff (l : ℝ) (x y z : Space n) := ‖x-z‖^(-l) - ‖y-z‖^(-l)

private theorem axial_sign [NeZero n] (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a < b) (pl : 0 < l)
    {G : ℝ → ℝ} (anti : AntitoneOn G (Ioi 0)) :
    let x := a • e
    let y := b • e
    ∀ᵐ z, 0 ≤ shellDiff l x y z * (G ‖z‖ - G ‖x+y-z‖) := by
  intro x y
  filter_upwards [volume.ae_ne x,volume.ae_ne y,volume.ae_ne (0:Space n),
    volume.ae_ne (x+y)] with z hx hy hz hd
  have px := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
  have py := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have pz : ‖z‖ ∈ Ioi (0:ℝ) := norm_pos_iff.mpr hz
  have ps : ‖x+y-z‖ ∈ Ioi (0:ℝ) := norm_pos_iff.mpr (sub_ne_zero.mpr hd.symm)
  have eq : ‖x-z‖ ≤ ‖y-z‖ ↔ ‖z‖ ≤ ‖x+y-z‖ := by
    simpa only [x,y,add_smul] using compare_axis he ha hab z
  unfold shellDiff
  by_cases h : ‖x-z‖ ≤ ‖y-z‖
  · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos px h (neg_nonpos.mpr pl.le)))
      (sub_nonneg.mpr (anti pz ps (eq.mp h)))
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos py (not_le.mp h).le (neg_nonpos.mpr pl.le)))
    (sub_nonpos.mpr (anti ps pz (not_le.mp (mt eq.mpr h)).le))

private theorem axial_witness (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a < b) (pl : 0 < l)
    {G : ℝ → ℝ} (p : 0 < G 1) (c : ∀ t > 0, ContinuousAt G t)
    (v : Tendsto G atTop (𝓝 0)) :
    let x := a • e
    let y := b • e
    let H := fun z => shellDiff l x y z * (G ‖z‖ - G ‖x+y-z‖)
    0 < volume (Function.support H) := by
  intro x y H
  have pd : 0 < a+b := add_pos_of_nonneg_of_pos ha (ha.trans_lt hab)
  obtain ⟨t,pt,j⟩ := drop_somewhere p v pd
  let z := -(t • e)
  have r : ‖z‖ = t := by rw [show z = _ from rfl,norm_neg,norm_axis he _ pt.le]
  have m (s : ℝ) (ps : 0 ≤ s) : ‖s • e - z‖ = s+t := by
    unfold z
    rw [sub_neg_eq_add,← add_smul,norm_axis he _ (add_nonneg ps pt.le)]
  have h₁ : ‖x-z‖ = a+t := m a ha
  have h₂ : ‖y-z‖ = b+t := m b (ha.trans hab.le)
  have h₃ : ‖x+y-z‖ = a+b+t := by rw [show x+y = (a+b) • e from (add_smul _ _ _).symm,m _ pd.le]
  have px : 0 < ‖x-z‖ := by rw [h₁];linarith
  have py : 0 < ‖y-z‖ := by rw [h₂];linarith
  have hx : ContinuousAt H z := by
    have ck (u : Space n) (hu : 0 < ‖u-z‖) :
        ContinuousAt (fun w => ‖u-w‖ ^ (-l)) z :=
      (continuous_const.sub continuous_id).norm.continuousAt.rpow_const (Or.inl hu.ne')
    exact ((ck _ px).sub (ck _ py)).mul
      (((c _ (r.symm ▸ pt)).comp continuous_norm.continuousAt).sub
        ((c _ (h₃.symm ▸ add_pos pd pt)).comp (continuous_const.sub continuous_id).norm.continuousAt))
  have ph : 0 < H z := by
    unfold H shellDiff
    rw [h₁,h₂,h₃,r]
    exact mul_pos (sub_pos.mpr (rpow_lt_rpow_of_neg (by linarith) (by linarith)
      (neg_lt_zero.mpr pl))) (sub_pos.mpr j)
  exact Measure.measure_pos_of_mem_nhds volume
    ((hx.eventually (lt_mem_nhds ph)).mono fun _ h => (ne_of_gt h))

private theorem strict_potential_drop [NeZero n] (he : ‖e‖ = 1) (ha : 0 ≤ a) (hab : a < b)
    (pl : 0 < l) {G : ℝ → ℝ} (anti : AntitoneOn G (Ioi 0)) (p : 0 < G 1)
    (c : ∀ t > 0, ContinuousAt G t) (v : Tendsto G atTop (𝓝 0))
    (i : Integrable (fun z => shellDiff l (a • e) (b • e) z * G ‖z‖)) :
    0 < ∫ z, shellDiff l (a • e) (b • e) z * G ‖z‖ := by
  let x := a • e
  let y := b • e
  let F := fun z => shellDiff l x y z * G ‖z‖
  let H := fun z => shellDiff l x y z * (G ‖z‖ - G ‖x+y-z‖)
  have j : H = fun z => F z + F (x+y-z) := by
    funext z
    simp only [F,H,shellDiff,show x - (x+y-z) = z-y by abel,show y - (x+y-z) = z-x by abel,
      norm_sub_rev z x,norm_sub_rev z y]
    ring
  have ih : Integrable H := by rw [j];exact i.add (i.comp_sub_left (x+y))
  have h : 0 < ∫ z, H z :=
    (integral_pos_iff_support_of_nonneg_ae (axial_sign he ha hab pl anti) ih).mpr
      (axial_witness he ha hab pl p c v)
  have fi : Integrable F := i
  rw [j,integral_add fi (fi.comp_sub_left (x+y)),integral_sub_left_eq_self F] at h
  change 0 < ∫ z, F z
  change 0 < (∫ z, F z) + ∫ z, F z at h
  linarith

private def sourceWeight (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  edgePotential n α f r ^ (α/((n:ℝ)-α))

private theorem weight_properties (d : ProfileFacts n α f) :
    let G := sourceWeight n α f
    AntitoneOn G (Ioi 0) ∧ 0 < G 1 ∧
      (∀ t > 0, ContinuousAt G t) ∧ Tendsto G atTop (𝓝 0) := by
  intro G
  let W := fun t => area n * f t
  let V := edgePotential n α f
  have p := ProfileFacts.vpos d
  have w := area_pos d.dim
  have u : AntitoneOn V (Ioi 0) :=
    radial_potential_antitone d.order d.subcrit
      (show Continuous W from continuous_const.mul d.smooth.continuous)
      (fun t => (mul_pos w (d.pos t)).le)
      (fun _ _ h => mul_le_mul_of_nonneg_left (d.anti h) w.le)
      (fun t => mul_le_of_le_one_right w.le (d.upper t)) (ProfileFacts.vpotential d)
  refine ⟨fun x hx y hy h => rpow_le_rpow (p y).le (u hx hy h) d.pq.le,
    rpow_pos_of_pos (p _) _,fun t pt => ?_,?_⟩
  · have a := continuousAt_log pt.ne'
    have c : ContinuousAt V t :=
      (continuous_exp.continuousAt.comp (continuousAt_const.mul a)).mul
        (d.contB.continuousAt.comp a)
    exact c.rpow_const (Or.inl (p t).ne')
  · have j := tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr d.pl))
    have m := j.mul (d.far.comp tendsto_log_atTop)
    rw [zero_mul] at m
    have h : Tendsto V atTop (𝓝 0) := m
    have r := h.rpow_const (p := α/((n:ℝ)-α)) (Or.inr d.pq.le)
    rw [Real.zero_rpow d.pq.ne'] at r
    exact r

private theorem stable_row (d : ProfileFacts n α f) (s : Stable n α f) (x : Space n) :
    let l := (n:ℝ)-α
    let G := sourceWeight n α f
    let J := fun y => (‖x-y‖^(-l) - ‖y‖^(-l))*G ‖y‖
    Integrable J ∧ log (source n f x) = ((n:ℝ)*(α/l+1)/area n) * ∫ y, J y := by
  intro l G J
  let _ : NeZero n := ⟨by have := d.dim;omega⟩
  let V := fun y => ∫ z, ‖y-z‖^(-l) * source n f z
  let F := fun y => (‖x-y‖^(-l) - ‖y‖^(-l)) * (V y)^(α/l)
  have w (y) : source n f y ∈ Icc (0:ℝ) 1 :=
    ⟨(s.2.1 y).le,(s.2.2.1 0 y (by simp)).trans_eq s.1⟩
  have h : F =ᵐ[volume] J := by
    filter_upwards [volume.ae_ne (0:Space n)] with y hy
    have u : V y = edgePotential n α f ‖y‖ :=
      source_potential d.dim d.order d.subcrit s.2.2.2.1 w y hy
    simp only [F,u,J,G,sourceWeight,l]
  obtain ⟨i,j⟩ := s.2.2.2.2.1 x
  exact ⟨i.congr h,j.trans (congrArg (_ * ·) (integral_congr_ae h))⟩

private theorem stable_decreasing (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (s : Stable n α f)
    (x y : Space n) (h : ‖x‖ < ‖y‖) : source n f y < source n f x := by
  have d := ProfileFacts.of_stable ha ho s
  let _ : NeZero n := ⟨by have := d.dim;omega⟩
  let e := SecantSpectrum.standardPole n
  have he : ‖e‖ = 1 := SecantSpectrum.standardPole_unit d.dim
  let X := ‖x‖ • e
  let Y := ‖y‖ • e
  let l := (n:ℝ)-α
  let G := sourceWeight n α f
  let F := fun (u z : Space n) => (‖u-z‖^(-l) - ‖z‖^(-l))*G ‖z‖
  have ex : source n f X = source n f x := by
    rw [source,source,show ‖X‖ = ‖x‖ from norm_axis he _ (norm_nonneg _)]
  have ey : source n f Y = source n f y := by
    rw [source,source,show ‖Y‖ = ‖y‖ from norm_axis he _ (norm_nonneg _)]
  obtain ⟨ix,jx⟩ := stable_row d s X
  obtain ⟨iy,jy⟩ := stable_row d s Y
  have w : (fun z => shellDiff l X Y z * G ‖z‖) = fun z => F X z - F Y z := by
    funext z
    simp only [shellDiff,F]
    ring
  have i : Integrable (fun z => shellDiff l X Y z * G ‖z‖) := by
    rw [w];exact ix.sub iy
  obtain ⟨a,b,c,v⟩ := weight_properties d
  have j := strict_potential_drop he (norm_nonneg x) h d.pl a b c v i
  change 0 < ∫ z, shellDiff l X Y z * G ‖z‖ at j
  rw [w] at j
  erw [integral_sub ix iy] at j
  rw [← ex,← ey,← Real.log_lt_log_iff (s.2.1 Y) (s.2.1 X),jx,jy]
  exact mul_lt_mul_of_pos_left (sub_pos.mp j)
    (div_pos (mul_pos d.pn (add_pos d.pq zero_lt_one)) (area_pos d.dim))

end Comparison

set_option maxHeartbeats 4400000 in
/-- Both edges have the same normalized limiting profile, for all extremal
sequences at fixed dimension and order. The physical and spectral limits
hold for the entire sequence. The unique radially stable solution of
the subtracted equation is strictly decreasing in radius. Uniqueness
holds for all positive radially nonincreasing integrable candidates
normalized at the origin. The solution is a strict local maximizer
after fixing translation, with a positive quadratic remainder.
Approximation numbers are indexed from zero. -/
theorem bare_endpoint_both_edges {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ)) :
    let V : Type := EuclideanSpace ℝ (Fin n)
    let H : Type := Lp ℝ 2 (volume : Measure ℝ)
    let Y : Type := C₀(ℝ,ℝ) × C₀(ℝ,ℝ)
    let areaN := (volume : Measure V).toSphere.real univ
    let lam := (n:ℝ)-α
    let q := α/lam
    let Ω := fun (a r s : ℝ) => s ^ (-((n:ℝ)-a)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-a)/2) *
        (ascPochhammer ℝ j).eval (1-a/2)) /
        ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial:ℝ)) * (r/s)^(2*j)
    let lag := fun (a b c z : ℝ) => if z = 0 then 0 else
      exp (-b * max z 0 - c * max (-z) 0) * Ω a (exp (-|z|)) 1
    let K := fun (e : BareExponents n) z => areaN * lag e.α e.b e.a z
    let U := fun (b : ℝ) (w : C₀(ℝ,ℝ)) (y : V) => exp (-(b * log ‖y‖)) * w (log ‖y‖)
    let pair := fun (e : BareExponents n) (x : Y) =>
      let J := ∫ y, U e.a x.1 y ^ (e.P+1)
      (fun y => J ^ (-(1/e.p)) * U e.a x.1 y ^ e.P,
       fun y => J ^ (-(1/e.q)) * U e.b x.2 y ^ e.Q)
    let sv := fun (T : H →L[ℝ] H) (j : ℕ) =>
      ⨅ R : {R : H →L[ℝ] H // R.rank ≤ j}, ‖T - R.val‖₊
    let rows := fun (e : BareExponents n) (x : Y) =>
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, K e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, K e z * x.1 (t+z) ^ e.P)
    let action := fun (e : BareExponents n) (x : Y) (T : H →L[ℝ] H) =>
      ∀ w : H, ∀ᵐ t, Integrable (fun s => x.1 t ^ ((e.P-1)/2) *
        K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s) ∧
        T w t = ∫ s, x.1 t ^ ((e.P-1)/2) * K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s
    let regular := fun (e : BareExponents n) (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      rows e x ∧ 0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧
        action e x T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let finiteData := fun (e : BareExponents n) (L R : V → ℝ)
        (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      (rows e x ∧ IsBareExtremal e (pair e x).1 (pair e x).2 ∧
        SameNormalizedOrbit e (pair e x).1 (pair e x).2 L R) ∧
      0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧ action e x T ∧
      e.P*e.Q*(sv T 1 : ℝ)^2 = 1 ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let src := fun (f : ℝ → ℝ) (x : V) => if ‖x‖ = 0 then 1 else f (log ‖x‖)
    let W := fun (e : BareExponents n) (x : Y) (u : ℝ) =>
      let c := (e.a*(e.Q+1)/areaN) ^ (1 / (e.P*e.Q-1))
      src (fun t => (exp (-e.a*t) * (x.1 (t + log (c / u) / e.a) / c)) ^ e.P)
    let persists := fun (E : ℕ → BareExponents n) (f : ℝ → ℝ) =>
      ∀ y : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), regular (E i) x u T ∧
          dist (W (E i) x u y) (src f y) < ε
    let k := lag α lam 0
    let ρ := fun (f : ℝ → ℝ) t => exp ((n:ℝ)*t) * (areaN * f t)
    let B := fun (f : ℝ → ℝ) (t : ℝ) => ∫ z, k z * ρ f (t+z)
    let μ := fun f => (volume.withDensity (fun t => ENNReal.ofReal (ρ f t))).map Real.exp
    let η := fun f => (volume.withDensity (fun t => ENNReal.ofReal (B f t ^ (q+1)))).map Real.exp
    let Op := fun (f : ℝ → ℝ) => Lp ℝ 2 (η f) →L[ℝ] Lp ℝ 2 (μ f)
    let second := fun f (M : Op f) =>
      ⨅ R : {R : Op f // R.rank ≤ (↑(1:ℕ) : Cardinal)}, ‖M - R.val‖₊
    let A := fun f (r s : ℝ) => (if r < s then Ω α r s else Ω α s r) /
      (exp (-lam * log s) * B f (log s))
    let acts := fun f (M : Op f) =>
      (∀ w, (∫ r, M w r ∂μ f) = 0) ∧
      ∀ w : Lp ℝ 2 (η f), (∃ b C : ℝ, ∀ᵐ y ∂η f, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
        ∃ c : ℝ, M w =ᵐ[μ f] fun r =>
          √((n:ℝ)*(q+1)*q) * (∫ y, A f r y * w y ∂η f) - c
    let stable := fun f =>
      src f 0 = 1 ∧ (∀ y, 0 < src f y) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → src f y ≤ src f x) ∧ Integrable (src f) ∧
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * src f z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (src f x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y) ∧
      ∃ M : Op f, acts f M ∧ ‖M‖ ≤ 1
    let limit := fun f (M : Op f) => stable f ∧ (∫ y, src f y) = 1 ∧ ContDiff ℝ 1 f ∧
      IsProbabilityMeasure (μ f) ∧ acts f M ∧ ‖M‖ = 1 ∧ IsCompactOperator M ∧
      (second f M : ℝ)^2 < 1 ∧
      (∀ t, log (f t) = (n:ℝ)*(q+1) *
        (-(∫ s in Iio t, B f s ^ q) + ∫ z, (k z - (if z < 0 then 1 else 0)) * B f (t-z) ^ q)) ∧
      Continuous (src f)
    let strictLocal := fun f =>
      let R := ρ f
      let V := fun (r : ℝ → ℝ) (t : ℝ) => ∫ z, k z * r (t+z)
      let probe := fun (W : H) (r : ℝ → ℝ) => ∫ t, (√(R t) * W t) * (r t / R t)
      let den := fun (r : ℝ → ℝ) t =>
        r t * log (r t) - R t * log (R t) - (n:ℝ)*t*(r t - R t)
      let pot := fun (r : ℝ → ℝ) t => V r t ^ (q+1) - V R t ^ (q+1)
      let gap := fun (r : ℝ → ℝ) => (∫ t, den r t) - (n:ℝ) * ∫ t, pot r t
      let functional := fun (e : BareExponents n) (r : ℝ → ℝ) =>
        let ε := e.a * (e.Q+1)
        let D := ∫ t, exp (-ε*t) * V r t ^ (e.Q+1)
        let N := ∫ t, r t * (exp (-(n:ℝ)*t) * r t) ^ (e.p-1)
        (n:ℝ) * (log (ε * D) / ε) - log N / (e.p-1)
      let value := (n:ℝ) * (∫ t, V R t ^ (q+1) - (if 0 < t then 1 else 0)) -
        ∫ t, R t * log (exp (-(n:ℝ)*t) * R t)
      ∃ (W : H) (l h δ : ℝ), 0 < l ∧ l < 1 ∧ 1 < h ∧ h ≤ 2 ∧ 0 < δ ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ),
          let m := fun z => probe W (fun t => R (z+t))
          (m (-ε) < probe W R ∧ probe W R < m ε) ∨
          (m ε < probe W R ∧ probe W R < m (-ε))) ∧
        (let tests := fun r : ℝ → ℝ =>
           Measurable r ∧ (∫ t, r t) = 1 ∧ (∀ t, 0 ≤ r t ∧ r t ≤ h * R t) ∧
           (∀ t, l * V R t ≤ V r t) ∧ probe W r = probe W R
         ∀ E : ℕ → BareExponents n, (∀ i, (E i).α = α) →
           (∀ i, IsUnweightedSymmetric (E i)) → Tendsto (fun i => (E i).a) atTop (𝓝 0) →
           ∃ y : ℕ → ℝ → ℝ, (∀ i, tests (y i) ∧
             ∀ r, tests r → functional (E i) r ≤ functional (E i) (y i)) ∧
             Tendsto (fun i => ∫ t, (y i t - R t)^2 / R t) atTop (𝓝 0) ∧
             Tendsto (fun i => ∫ t, ‖y i t - R t‖) atTop (𝓝 0) ∧
             Tendsto (fun i => functional (E i) (y i)) atTop (𝓝 value)) ∧
        ∀ r : ℝ → ℝ, Measurable r → (∫ t, r t) = 1 →
          (∀ t, 0 ≤ r t ∧ r t ≤ h * R t) → (∀ t, l * V R t ≤ V r t) →
          probe W r = probe W R →
          Integrable (den r) ∧ Integrable (pot r) ∧
          Integrable (fun t => (r t - R t)^2 / R t) ∧
          δ * (∫ t, (r t - R t)^2 / R t) ≤ gap r ∧ (gap r ≤ 0 → r =ᵐ[volume] R)
    let conv := fun (X : ℕ → V → ℝ) (g : ℕ → ℝ) (f : ℝ → ℝ) (M : Op f) =>
      TendstoLocallyUniformly X (src f) atTop ∧
      Tendsto (fun j => eLpNorm (X j - src f) 1 volume) atTop (𝓝 0) ∧
      Tendsto g atTop (𝓝 ((second f M : ℝ)^2))
    let result := fun f (M : Op f) (D : ℕ → BareExponents n) (L R : ℕ → V → ℝ) =>
      ∃ (x : ℕ → Y) (u : ℕ → ℝ) (T : ℕ → H →L[ℝ] H),
        (∀ i, finiteData (D i) (L i) (R i) (x i) (u i) (T i)) ∧
        let X := fun i => W (D i) (x i) (u i)
        let g := fun i => (D i).P*(D i).Q*(sv (T i) 2 : ℝ)^2
        conv X g f M ∧ ∀ k, persists D k ↔ k = f
    (∃ b < (1:ℝ), ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      ∀ F G : V → ℝ, IsBareExtremal e F G →
      ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), finiteData e F G x u T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 ≤ b ∧
        ∀ (y : Y) v S, regular e y v S → x = y ∧ u = v ∧ T = S) ∧
    {k | stable k}.Countable ∧
    (∀ k, stable k → strictLocal k) ∧
    (∀ k, stable k → (∃ M : Op k, limit k M) ∧
      ∃ ε > (0:ℝ), ∀ g, stable g → (∀ t, dist (log (g t)) (log (k t)) < ε) → g = k) ∧
    ∃ (f : ℝ → ℝ) (M : Op f), limit f M ∧
    (∀ N : Op f, acts f N → N = M) ∧
    (∀ x y : V, ‖x‖ < ‖y‖ → src f y < src f x) ∧
    (∀ k, stable k → k = f) ∧
    (∀ F : V → ℝ, F 0 = 1 → (∀ x, 0 < F x) →
      (∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) → Integrable F →
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * F z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y) →
      ∀ v : V, ‖v‖ = 1 →
        (let r := fun t : ℝ => F (exp t • v)
         ∃ N : Op r, acts r N ∧ ‖N‖ ≤ 1) → F = src f) ∧
    ∀ (E : ℕ → BareExponents n) (F G : ℕ → V → ℝ),
    (∀ i, IsBareExtremal (E i) (F i) (G i)) → (∀ i, (E i).α = α) →
    (∀ i, IsUnweightedSymmetric (E i)) →
    (Tendsto (fun i => (E i).a - (E i).β) atTop (𝓝 0) → result f M E F G) ∧
    (Tendsto (fun i => (E i).b - (E i).γ) atTop (𝓝 0) →
      result f M (fun i => (E i).swap) G F) := by
  intro V H Y areaN lam q Ω lag K U pair sv rows action regular finiteData src W persists
    k ρ B μ η Op second A acts stable limit strictLocal conv result
  have lt := (lt_min_iff.mp ho).1
  obtain ⟨f,M,a,e,w⟩ := Comparison.full_left ha ho
  obtain ⟨unique,physical⟩ := Comparison.stable_profile ha ho a.1
  refine ⟨all_finite lt,Comparison.stable_countable ha ho,Comparison.strong_local ha ho,
    Comparison.stable_limit ha ho,f,M,a,e,Comparison.stable_decreasing ha ho a.1,
    unique,physical,?_⟩
  intro E F G o b h
  constructor
  · intro l
    have z (i) := (h i).1
    simp only [z,sub_zero] at l
    exact w E ⟨b,h,l⟩ F G o
  · intro l
    have z (i) := (h i).2
    simp only [z,sub_zero] at l
    exact w (fun i => (E i).swap) ⟨b,fun i => ⟨(h i).2,(h i).1⟩,l⟩ G F
      (fun i => swap_extremal (o i))

end HlsLean.ConformalEndpoint

#print axioms HlsLean.ConformalEndpoint.bare_conformal_reduction_exact
#print axioms HlsLean.ConformalEndpoint.bare_conformal_optimizer
#print axioms HlsLean.ConformalEndpoint.bare_diagonal_hessian_exact
#print axioms HlsLean.ConformalEndpoint.diagonal_order_hessian
#print axioms HlsLean.ConformalEndpoint.bare_endpoint_mass_identity
#print axioms HlsLean.ConformalEndpoint.bare_endpoint_both_edges

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name,info) in env.constants.map₂ do
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    unless name.getPrefix == `HlsLean.ConformalEndpoint do continue
    unless name.getString!.startsWith "bare_" do continue
    let .thmInfo decl := info | throwError "Not a theorem {name}"
    for c in decl.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Local constant {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected dependency {m} / {c} in the type of {name}"
    let deps ← collectAxioms name
    unless allowed.all deps.contains && deps.all allowed.contains do
      throwError "Unexpected foundations for {name} {deps}"
    count := count + 1
  unless count == 5 do throwError "Wrong number of public results {count}"
  logInfo m!"Checked type origins and exact sets of axioms for {count} public results."
