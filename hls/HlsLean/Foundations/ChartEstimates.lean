import HlsLean.Foundations.SecantSpectrum
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Charts for a fixed angular exponent

The affine family `line` uses the left cylinder rate as its parameter.
Taking both weights zero gives HLS. For prescribed critical exponents,
`through` selects an admissible segment with that point at its midpoint.

* `of_solution`, `of_regular` and `of_path` supply the two scalar rows and
  the phase on an open neighborhood. Positive powers with product greater
  than one suffice. The sign in the phase is that of `phaseIntegrand`.
* `halfLine_of_models` and `unconditional_halfLine` use the standard
  diagonal of SecantSpectrum and the chart of TailsAndChart. In this range
  (P and Q at least one and α at most two) the spectrum follows from
  classification. `unconditional_at` only needs these bounds at the base.
* `chart_of_simple_dilation` also allows a sublinear base point, under
  simplicity of the physical dilation mode. The corresponding midpoint
  statements are `at_exponents` and `at_simple_exponents`.

Both marks and the angular factor are frozen. The common exponential tilt
of the two lag rates cancels in the normalized kernel. We differentiate
only in the open chart variables.
-/

noncomputable section
open Filter Set Topology MeasureTheory
open Real (exp log)
namespace HlsLean.ChartEstimates
open TailsAndChart

/-- At fixed weights the critical relation is affine in A and B. -/
def line {n : ℕ} (e : Global.Space n) (l β γ t : ℝ) : Cylinder :=
  ⟨t, l-t, n / (t+β) - 1, n / (l-t+γ) - 1, MovingPlanes.sphericalLag l t (l-t) e⟩

abbrev Ambient := ℝ × Tangent

private abbrev Fam := Ambient → ℝ → ℝ
private abbrev Dual := Ambient →L[ℝ] ℝ
private def D (f : Fam) (y : Ambient) (t : ℝ) : Dual := fderiv ℝ (fun z => f z t) y

private def jet (f : Fam) (y : Ambient) (t : ℝ) := |f y t| + ‖D f y t‖

private structure Smooth (f : Fam) (y : Ambient) : Prop where
  space : Continuous (f y)
  param : ∀ t, ContDiffAt ℝ 1 (fun z => f z t) y

private theorem Smooth.diff {f : Fam} {y : Ambient} (h : Smooth f y) (t : ℝ) :
    HasFDerivAt (fun z => f z t) (D f y t) y :=
  ((h.param t).differentiableAt one_ne_zero).hasFDerivAt

private theorem Smooth.mul {f g : Fam} {y : Ambient} (h : Smooth f y) (k : Smooth g y) :
    Smooth (fun z t => f z t * g z t) y :=
  ⟨h.space.mul k.space,fun t => (h.param t).mul (k.param t)⟩

private theorem dsmul (r : ℝ) (u : Dual) : ‖r • u‖ ≤ |r| * ‖u‖ :=
  (r • u).opNorm_le_bound (by positivity) fun v => by
    change ‖r * u v‖ ≤ _
    rw [norm_mul,mul_assoc,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (u.le_opNorm _) (abs_nonneg _)

private theorem dadd (u v : Dual) : ‖u+v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v

private theorem jet_mul {f g : Fam} {y : Ambient} (h : Smooth f y) (k : Smooth g y) (t : ℝ) :
    jet (fun z s => f z s * g z s) y t ≤ jet f y t * jet g y t := by
  have e : D (fun z s => f z s * g z s) y t =
      f y t • D g y t + g y t • D f y t := ((h.diff t).mul (k.diff t)).fderiv
  rw [jet,e,abs_mul]
  refine (add_le_add le_rfl ((dadd _ _).trans (add_le_add (dsmul _ _) (dsmul _ _)))).trans ?_
  rw [jet,jet]
  nlinarith [mul_nonneg (norm_nonneg (D f y t)) (norm_nonneg (D g y t))]

private theorem jet_pos (f : Fam) (y : Ambient) (t : ℝ) : 0 ≤ jet f y t :=
  add_nonneg (abs_nonneg _) (norm_nonneg (D f y t))

private def slope (a b t : ℝ) := -a * max (-t) 0 - b * max t 0

private theorem slope_cases (a b t : ℝ) :
    slope a b t = -(if t < 0 then a else b) * |t| := by
  rcases lt_or_ge t 0 with h|h
  · simp [slope,h,max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le),abs_of_neg h]
  · simp [slope,not_lt.mpr h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]

private theorem slope_add (a b c d t : ℝ) :
    slope (a+c) (b+d) t = slope a b t + slope c d t := by unfold slope; ring

private theorem slope_bound {a b r : ℝ} (ha : r ≤ a) (hb : r ≤ b) (t : ℝ) :
    slope a b t ≤ -r * |t| := by
  rw [slope_cases]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by split <;> assumption)) (abs_nonneg _)

private theorem slope_abs (a b t : ℝ) : |slope a b t| ≤ (|a|+|b|)*|t| := by
  rw [slope_cases,abs_mul,abs_neg,abs_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem slope_tri {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t z : ℝ) :
    slope a b z + slope a b (t-z) ≤ slope a b t := by
  have p : ∀ u v : ℝ, max u 0 ≤ max v 0 + max (u-v) 0 := by
    intro u v
    exact max_le (by linarith [le_max_left v 0,le_max_left (u-v) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h := p (-t) (-z)
  rw [show -t - -z = -(t-z) by ring] at h
  unfold slope
  linarith [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left (p t z) hb]

/- The lower bound controls negative powers in the chain rule. The upper
bound includes the norm of the full ambient derivative. An arbitrarily
small loss in the exponent absorbs the logarithms from varying powers. -/
private structure Rate (x : Ambient) (f : Fam) (a b : ℝ) : Prop where
  near : ∀ᶠ y in 𝓝 x, Smooth f y ∧ ∀ t, 0 < f y t
  bounds : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ t,
    exp (slope a b t - ε*|t|) ≤ K * f y t ∧ jet f y t ≤ K * exp (slope a b t + ε*|t|)

private structure LogRate (x : Ambient) (f : Fam) (a b : ℝ) : Prop where
  near : ∀ᶠ y in 𝓝 x, Smooth f y
  bounds : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ t,
    |f y t - slope a b t| ≤ K + ε*|t| ∧ ‖D f y t‖ ≤ K * exp (ε*|t|)

variable {x : Ambient} {a b c d : ℝ} {f g : Fam}

private theorem Rate.mul (hf : Rate x f a b) (hg : Rate x g c d) :
    Rate x (fun y t => f y t * g y t) (a+c) (b+d) := by
  constructor
  · filter_upwards [hf.near,hg.near] with y hy hz
    exact ⟨hy.1.mul hz.1,fun t => mul_pos (hy.2 t) (hz.2 t)⟩
  intro ε hε
  obtain ⟨K,hK,h⟩ := hf.bounds _ (half_pos hε)
  obtain ⟨L,hL,k⟩ := hg.bounds _ (half_pos hε)
  refine ⟨K*L,one_le_mul_of_one_le_of_one_le hK hL,?_⟩
  filter_upwards [hf.near,hg.near,h,k] with y hy hz hu hv t
  rw [slope_add]
  constructor
  · have m := mul_le_mul (hu t).1 (hv t).1 (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (hu t).1)
    rw [← Real.exp_add,show slope a b t - ε/2*|t| + (slope c d t - ε/2*|t|) =
      slope a b t + slope c d t - ε*|t| by ring] at m
    exact m.trans_eq (by ring)
  · refine (jet_mul hy.1 hz.1 t).trans ((mul_le_mul (hu t).2 (hv t).2
      (jet_pos _ _ _) ((jet_pos _ _ _).trans (hu t).2)).trans_eq ?_)
    rw [mul_mul_mul_comm,← Real.exp_add]
    congr 2
    ring

private theorem Rate.log (hf : Rate x f a b) :
    LogRate x (fun y t => Real.log (f y t)) a b := by
  constructor
  · filter_upwards [hf.near] with y h
    exact ⟨h.1.space.log (fun t => (h.2 t).ne'),fun t => (h.1.param t).log (h.2 t).ne'⟩
  intro ε hε
  obtain ⟨K,hK,h⟩ := hf.bounds _ (half_pos hε)
  have kp := zero_lt_one.trans_le hK
  refine ⟨max (Real.log K) (K*K),le_trans (mul_nonneg kp.le kp.le) (le_max_right _ _),?_⟩
  filter_upwards [hf.near,h] with y hy hu t
  obtain ⟨l,u⟩ := hu t
  have low := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp, Real.log_mul kp.ne' (hy.2 t).ne'] at low
  have up := Real.log_le_log (hy.2 t) (((le_abs_self _).trans
    (le_add_of_nonneg_right (norm_nonneg (D f y t)))).trans u)
  rw [Real.log_mul kp.ne' (Real.exp_pos _).ne',Real.log_exp] at up
  constructor
  · rw [abs_le]
    constructor <;> linarith [le_max_left (Real.log K) (K*K),mul_nonneg hε.le (abs_nonneg t)]
  · have e : D (fun y t => Real.log (f y t)) y t =
        (f y t)⁻¹ • D f y t := ((hy.1.diff t).log (hy.2 t).ne').fderiv
    rw [e]
    refine (dsmul _ _).trans ?_
    rw [abs_of_nonneg (inv_nonneg.mpr (hy.2 t).le)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [inv_mul_le_iff₀ (hy.2 t)]
    calc
      _ ≤ K * exp (slope a b t + ε/2*|t|) := (le_add_of_nonneg_left (abs_nonneg _)).trans u
      _ = exp (slope a b t - ε/2*|t|) * (K * exp (ε*|t|)) := by
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ K * exp (ε*|t|))).trans_eq
        (by ring)

private theorem LogRate.exponential (hf : LogRate x f a b) :
    Rate x (fun y t => Real.exp (f y t)) a b := by
  constructor
  · filter_upwards [hf.near] with y h
    exact ⟨⟨h.space.rexp,fun t => (h.param t).exp⟩,fun _ => Real.exp_pos _⟩
  intro ε hε
  obtain ⟨K,hK,h⟩ := hf.bounds _ (half_pos hε)
  have h1 := Real.one_le_exp hK
  have h2 : Real.exp K ≤ Real.exp K * (1+K) :=
    le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  refine ⟨_,h1.trans h2,?_⟩
  filter_upwards [hf.near,h] with y hy hu t
  obtain ⟨l,u⟩ := hu t
  rw [abs_le] at l
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_nonneg hε.le (abs_nonneg t)]
  · have e : D (fun y t => Real.exp (f y t)) y t =
        Real.exp (f y t) • D f y t := (hy.diff t).exp.fderiv
    rw [jet,e,abs_of_pos (Real.exp_pos _)]
    refine (add_le_add le_rfl (dsmul _ _)).trans ?_
    rw [abs_of_nonneg (Real.exp_pos _).le,
      ← mul_one_add]
    have hu' : Real.exp (f y t) ≤ Real.exp K * Real.exp (slope a b t + ε/2*|t|) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    have hv : 1 + ‖D f y t‖ ≤ (1+K)*Real.exp (ε/2*|t|) := by
      rw [add_mul,one_mul]
      exact add_le_add (Real.one_le_exp (by positivity)) u
    refine (mul_le_mul hu' hv (by positivity) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.exp_add]
    congr 2
    ring

private theorem Rate.congr (hf : Rate x f a b) (he : f =ᶠ[𝓝 x] g) : Rate x g a b := by
  have aux : ∀ᶠ y in 𝓝 x, (Smooth g y ∧ ∀ t, 0 < g y t) ∧ ∀ t, jet g y t = jet f y t := by
    filter_upwards [hf.near,he.eventuallyEq_nhds] with y h e
    have et (t : ℝ) : (fun z => g z t) =ᶠ[𝓝 y] fun z => f z t :=
      e.mono fun _ h' => congrFun h'.symm t
    refine ⟨⟨⟨by rw [← e.eq_of_nhds]; exact h.1.space,
      fun t => (h.1.param t).congr_of_eventuallyEq (et t)⟩,
      by rw [← e.eq_of_nhds]; exact h.2⟩,fun t => ?_⟩
    unfold jet D
    rw [(et t).fderiv_eq,← e.eq_of_nhds]
  refine ⟨aux.mono fun _ h => h.1,fun ε hε => ?_⟩
  obtain ⟨K,hK,h⟩ := hf.bounds ε hε
  refine ⟨K,hK,?_⟩
  filter_upwards [aux,he,h] with y hy e hu t
  rw [hy.2,← e]
  exact hu t

private theorem small_linear {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t| ≤ ε⁻¹ * exp (ε*|t|) := by
  rw [← div_eq_inv_mul,le_div_iff₀ hε,mul_comm]
  linarith [Real.add_one_le_exp (ε * |t|)]

private theorem param_bound {m : Ambient → ℝ} (hm : ContDiffAt ℝ 1 m x) :
    ∃ M > 0, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 m y ∧ |m y| ≤ M ∧ ‖fderiv ℝ m y‖ ≤ M := by
  let M := |m x| + ‖fderiv ℝ m x‖ + 1
  have h1 : |m x| < M := by unfold M; linarith [norm_nonneg (fderiv ℝ m x)]
  have h2 : ‖fderiv ℝ m x‖ < M := by unfold M; linarith [abs_nonneg (m x)]
  refine ⟨M, (abs_nonneg _).trans_lt h1,?_⟩
  filter_upwards [hm.eventually (by simp),hm.continuousAt.abs.eventually
    (gt_mem_nhds h1),(hm.continuousAt_fderiv one_ne_zero).norm.eventually
    (gt_mem_nhds h2)] with y h u v
  exact ⟨h,le_of_lt u,le_of_lt v⟩

private theorem LogRate.scale (hf : LogRate x f a b) {m : Ambient → ℝ}
    (hm : ContDiffAt ℝ 1 m x) :
    LogRate x (fun y t => m y * f y t) (m x*a) (m x*b) := by
  obtain ⟨M,hM,h⟩ := param_bound hm
  constructor
  · filter_upwards [hf.near,h] with y hy hu
    exact ⟨continuous_const.mul hy.space,fun t => hu.1.mul (hy.param t)⟩
  intro ε hε
  let L := |a|+|b|
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < ε/(M+L+1) by positivity)
  have he := (lt_div_iff₀ (by positivity : 0 < M+L+1)).mp hδ'
  have hd : δ ≤ ε := by nlinarith
  obtain ⟨K,hK,k⟩ := hf.bounds _ hδ
  let B := M*K+(K+(δ+L)*ε⁻¹)*M
  have hk : M*K ≤ B := le_add_of_nonneg_right (by positivity)
  have h' : ∀ᶠ y in 𝓝 x, |m y - m x| < δ := by
    simpa only [Real.dist_eq] using hm.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ)
  refine ⟨B,(mul_nonneg hM.le hK).trans hk,?_⟩
  filter_upwards [hf.near,h,h',k] with y hy hu hv hw t
  have hs : |slope a b t| ≤ L*|t| := slope_abs _ _ _
  have hq := hw t
  constructor
  · rw [show m y*f y t - slope (m x*a) (m x*b) t =
        m y*(f y t - slope a b t) + (m y - m x)*slope a b t by unfold slope; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hu.2.1 hq.1 (abs_nonneg _) hM.le)
      (mul_le_mul hv.le hs (abs_nonneg _) hδ.le)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg t),mul_nonneg hδ.le (abs_nonneg t)]
  · have e : D (fun y t => m y * f y t) y t =
        m y • D f y t + f y t • fderiv ℝ m y :=
      ((hu.1.differentiableAt one_ne_zero).hasFDerivAt.mul (hy.diff t)).fderiv
    rw [e]
    have hl' : |f y t| ≤ (K+(δ+L)*ε⁻¹)*Real.exp (ε*|t|) := by
      have ht := abs_sub_abs_le_abs_sub (f y t) (slope a b t)
      nlinarith [mul_le_mul_of_nonneg_left (small_linear hε t) (add_nonneg hδ.le hl),
        mul_le_mul_of_nonneg_left (Real.one_le_exp (show 0 ≤ ε*|t| by positivity)) hK]
    have hh := hq.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (abs_nonneg t))) hK)
    exact ((dadd _ _).trans (add_le_add (dsmul _ _) (dsmul _ _))).trans
      ((add_le_add (mul_le_mul hu.2.1 hh (norm_nonneg (D f y t)) hM.le)
      (mul_le_mul hl' hu.2.2 (norm_nonneg (fderiv ℝ m y)) ((abs_nonneg _).trans hl'))).trans_eq
      (by unfold B; ring))

private theorem Rate.pow (hf : Rate x f a b) {m : Ambient → ℝ} (hm : ContDiffAt ℝ 1 m x) :
    Rate x (fun y t => f y t ^ m y) (m x*a) (m x*b) := by
  apply (hf.log.scale hm).exponential.congr
  filter_upwards [hf.near] with y hy
  funext t
  rw [mul_comm,Real.exp_mul,Real.exp_log (hy.2 t)]

private theorem fixedLog (x : Ambient) {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ}
    (hb : ∀ t, |u t - slope a b t| ≤ B) : LogRate x (fun _ => u) a b := by
  refine ⟨Eventually.of_forall fun _ => ⟨hu,fun _ => contDiffAt_const⟩,fun ε hε =>
    ⟨B,(abs_nonneg _).trans (hb 0),Eventually.of_forall fun y t => ⟨(hb _).trans
      (le_add_of_nonneg_right (by positivity)),?_⟩⟩⟩
  have hb' := (abs_nonneg _).trans (hb 0)
  simp only [D,fderiv_const_apply]
  exact (norm_zero (E := Dual)).le.trans (mul_nonneg hb' (Real.exp_pos _).le)

private theorem rate_weight {A B : Ambient → ℝ} (ha : ContDiffAt ℝ 1 A x)
    (hb : ContDiffAt ℝ 1 B x) : Rate x (fun y => weight (A y) (B y)) (A x) (B x) := by
  have part (a b : ℝ) : LogRate x (fun _ => slope a b) a b :=
    fixedLog x (B := 0) (by unfold slope; fun_prop) (by simp)
  have h := ((part 1 0).scale ha).exponential.mul ((part 0 1).scale hb).exponential
  simp only [mul_one,mul_zero,add_zero,zero_add] at h
  apply h.congr
  refine Eventually.of_forall fun y => funext fun t => ?_
  dsimp only
  rw [← Real.exp_add,weight]
  congr 1
  unfold slope
  ring

private theorem rate_factor {m : Ambient → ℝ} (hm : ContDiffAt ℝ 1 m x) :
    Rate x (fun y t => exp (m y * ψ t)) 0 0 := by
  have h : LogRate x (fun _ => ψ) 0 0 :=
    fixedLog x (B := 1) (by unfold ψ; fun_prop (disch := intro t; positivity))
      (fun t => by simpa [slope,abs_of_pos (ψ_bounds t).1] using (ψ_bounds t).2.1)
  simpa only [mul_zero] using (h.scale hm).exponential

private theorem rate_coord (z : Ambient →L[ℝ] C(EReal,ℝ)) (hp : ∀ t, 0 < z x t) :
    Rate x (fun y t => z y t) 0 0 := by
  obtain ⟨δ,hδ,hu⟩ := positive_ball (z := (z x,z x)) (fun t => ⟨hp t,hp t⟩)
  have hs : ∀ᶠ y in 𝓝 x, ∀ t, δ < z y t := by
    filter_upwards [(z.continuous.prodMk z.continuous).continuousAt.eventually
      (Metric.ball_mem_nhds _ hδ)] with y hy t
    exact (hu _ hy t).1
  have hc (y : Ambient) : Smooth (fun y t => z y t) y :=
    ⟨(z y).continuous.comp continuous_coe_real_ereal,fun t =>
      ((ContinuousMap.evalCLM ℝ (t : EReal)).comp z).contDiff.contDiffAt⟩
  refine ⟨hs.mono fun y hy => ⟨hc y,fun t => hδ.trans (hy t)⟩,fun ε hε => ?_⟩
  let K := max (‖z x‖+1+‖z‖) δ⁻¹
  have hk : 1 ≤ K := le_trans (by linarith [norm_nonneg (z x),norm_nonneg z]) (le_max_left _ _)
  refine ⟨K,hk,?_⟩
  filter_upwards [hs,z.continuous.norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z x‖ < ‖z x‖+1 by linarith))] with y hy hu' t
  have h0 : slope 0 0 t = 0 := by simp [slope]
  rw [h0,zero_add,zero_sub]
  constructor
  · refine (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))).trans ?_
    calc
      1 = δ⁻¹*δ := (inv_mul_cancel₀ hδ.ne').symm
      _ ≤ K * z y t := mul_le_mul (le_max_right _ _) (hy _).le hδ.le (zero_le_one.trans hk)
  · let l := (ContinuousMap.evalCLM ℝ (t : EReal)).comp z
    have hd : D (fun y t => z y t) y t = l := l.hasFDerivAt.fderiv
    have hl : ‖l‖ ≤ ‖z‖ := l.opNorm_le_bound (norm_nonneg z) fun v =>
      ((z v).norm_coe_le_norm _).trans (z.le_opNorm v)
    rw [jet,hd]
    refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hk)
      (Real.one_le_exp (by positivity)))
    exact (add_le_add (((z y).norm_coe_le_norm _).trans (le_of_lt hu')) hl).trans
      (le_max_left _ _)

private theorem decay_int {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => exp (-r * |t|)) := by
  have hl : IntegrableOn (fun t : ℝ => exp (-r * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hr 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    simp [abs_of_nonpos (show t ≤ 0 from ht)]
  have hu : IntegrableOn (fun t : ℝ => exp (-r * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    simp [abs_of_pos (show 0 < t from ht)]
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hu

private theorem Rate.decay (hf : Rate x f a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ r > 0, ∃ K > 0, ∀ᶠ y in 𝓝 x, ∀ t, jet f y t ≤ K * exp (-r*|t|) := by
  have hr := half_pos (lt_min ha hb)
  obtain ⟨K,hK,h⟩ := hf.bounds _ hr
  refine ⟨_,hr,K,zero_lt_one.trans_le hK,?_⟩
  filter_upwards [h] with y hy t
  refine (hy t).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (zero_le_one.trans hK))
  linarith [slope_bound (min_le_left a b) (min_le_right a b) t]

private theorem jet_val (f : Fam) (y : Ambient) (t : ℝ) : ‖f y t‖ ≤ jet f y t :=
  le_add_of_nonneg_right (norm_nonneg (D f y t))

private theorem jet_der (f : Fam) (y : Ambient) (t : ℝ) : ‖D f y t‖ ≤ jet f y t :=
  le_add_of_nonneg_left (abs_nonneg _)

/-! ## Differentiating a scalar integral -/

private theorem dir_meas {U : Set Ambient} {y : Ambient} (ho : IsOpen U) (hy : y ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) (v : Ambient) :
    AEStronglyMeasurable (fun t => D f y t v) volume := by
  classical
  let g (r : ℝ) (t : ℝ) := if y+r • v ∈ U then r⁻¹ * (f (y+r • v) t - f y t) else 0
  have hh : ∀ᶠ r in 𝓝[≠] (0:ℝ), y+r • v ∈ U := by
    have hc : Continuous (fun r : ℝ => y+r • v) := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).eventually (ho.eventually_mem (by simpa using hy))
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f := g) ?_
    (ae_of_all _ fun t => (((hs y hy).diff t).hasLineDerivAt v).tendsto_slope_zero.congr' ?_)
  · intro r
    by_cases h : y+r • v ∈ U
    · simp only [g,ite_eq_left h]
      exact (continuous_const.mul ((hs _ h).space.sub (hs _ hy).space)).aestronglyMeasurable
    · simp only [g,ite_eq_right h]
      exact aestronglyMeasurable_const
  · filter_upwards [hh] with r hr
    simp only [g,ite_eq_left hr,smul_eq_mul]

private def dominated {U : Set Ambient} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) {k b : ℝ → ℝ} (hk : AEStronglyMeasurable k volume)
    (hi : Integrable b) (hb : ∀ t, ∀ y ∈ U, |k t| * jet f y t ≤ b t) :
    DominatedPhase (fun y t => k t * f y t) x where
  U := U
  op := ho
  mem := hx
  d y t := k t • D f y t
  b := b
  integrable y hy := hi.mono' (hk.mul (hs _ hy).space.aestronglyMeasurable)
    (ae_of_all _ fun t => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (jet_val f y t) (abs_nonneg (k t))).trans (hb t y hy))
  measurable y hy v := hk.mul (dir_meas ho hy hs v)
  bound := hi
  dom := ae_of_all _ fun t y hy => (dsmul _ _).trans
    ((mul_le_mul_of_nonneg_left (jet_der f y t) (abs_nonneg _)).trans (hb t y hy))
  cont := ae_of_all _ fun t y hy =>
    ((show ContinuousAt (fun _ : Ambient => k t) y from continuousAt_const).smul (((hs y hy).param t).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  diff := ae_of_all _ fun t y hy => ((hs y hy).diff t).const_mul _

private theorem integral_jet {U : Set Ambient} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) {k b : ℝ → ℝ} (hk : AEStronglyMeasurable k volume)
    (hi : Integrable b) (hb : ∀ t, ∀ y ∈ U, |k t| * jet f y t ≤ b t) :
    let F := fun y => ∫ t, k t * f y t
    ContDiffAt ℝ 1 F x ∧ |F x| + ‖fderiv ℝ F x‖ ≤ 2 * ∫ t, b t := by
  let h := dominated ho hx hs hk hi hb
  refine ⟨h.smooth,?_⟩
  dsimp only
  rw [(h.hasFDeriv h.mem).fderiv,two_mul]
  apply add_le_add
  · refine norm_integral_le_of_norm_le (f := fun t => k t * f x t) hi (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (jet_val f x t) (abs_nonneg _)).trans (hb t x hx)
  · refine (h.weak x).opNorm_le_bound (integral_nonneg fun t =>
      (mul_nonneg (abs_nonneg _) (jet_pos _ _ _)).trans (hb t x hx)) fun v => ?_
    rw [h.weak_apply h.mem,← integral_mul_const]
    exact norm_integral_le_of_norm_le (hi.mul_const _) (h.dom.mono fun t ht =>
      ((h.d x t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ht x h.mem) (norm_nonneg v)))

private def phaseData (hf : Rate x f a b) (ha : 0 < a) (hb : 0 < b) :
    DominatedPhase (fun y t => Real.sign t * f y t) x := by
  apply Classical.choice
  obtain ⟨r,hr,K,_,h⟩ := hf.decay ha hb
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (hf.near.and h)
  have hk : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine ⟨dominated ho hx (fun y hy => (hu hy).1.1) hk.aestronglyMeasurable
    ((decay_int hr).const_mul K) (fun t y hy => ?_)⟩
  have hs : |Real.sign t| ≤ 1 := by unfold Real.sign; split_ifs <;> norm_num
  exact (mul_le_of_le_one_left (jet_pos _ _ _) hs).trans ((hu hy).2 t)

/-! ## The part of a row put back by the frozen marks -/

private structure Angular (H : ℝ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ H z
  lower : ∃ m > 0, ∀ᵐ z, m ≤ H z
  err : ∃ ω : ℝ, Integrable (fun z => H z - ω)

variable {H : ℝ → ℝ} {i : Bool} {p : Marks}

private theorem Angular.meas (h : Angular H) : AEStronglyMeasurable H volume := by
  obtain ⟨w,hw⟩ := h.err
  exact (hw.1.add (aestronglyMeasurable_const (b := w))).congr
    (ae_of_all _ fun z => sub_add_cancel _ _)

private theorem Angular.int (h : Angular H) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => H z * exp (-r*|z|)) := by
  obtain ⟨w,hw⟩ := h.err
  have h' : Integrable (fun z => (H z - w)*exp (-r*|z|)) := by
    refine hw.norm.mono' (hw.1.mul (decay_int hr).1) (ae_of_all _ fun z => ?_)
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _)))
  exact (h'.add ((decay_int hr).const_mul w)).congr (ae_of_all _ fun z => by
    simp only [Pi.add_apply]; ring)

private def cut (p : Marks) (i : Bool) (t s : ℝ) :=
  χ p i true t * χ p i true s + χ p i false t * χ p i false s

private theorem cut_cont (p : Marks) (i : Bool) : Continuous (Function.uncurry (cut p i)) :=
  (((χ_cont _ _ _).comp continuous_fst).mul ((χ_cont _ _ _).comp continuous_snd)).add
    (((χ_cont _ _ _).comp continuous_fst).mul ((χ_cont _ _ _).comp continuous_snd))

private theorem cut_bds (p : Marks) (i : Bool) (t s : ℝ) : 0 ≤ cut p i t s ∧ cut p i t s ≤ 2 := by
  have aux (e : Bool) : 0 ≤ χ p i e t * χ p i e s ∧ χ p i e t * χ p i e s ≤ 1 :=
    ⟨mul_nonneg (χ_bounds _ _ _ _).1 (χ_bounds _ _ _ _).1,
      mul_le_one₀ (χ_bounds _ _ _ _).2 (χ_bounds _ _ _ _).1 (χ_bounds _ _ _ _).2⟩
  exact ⟨add_nonneg (aux true).1 (aux false).1,
    (add_le_add (aux true).2 (aux false).2).trans_eq (by norm_num)⟩

private theorem cut_left (ht : t ≤ (-1:ℝ)) (p : Marks) (i : Bool) (s : ℝ) :
    cut p i t s = χ p i true s := by
  unfold cut χ
  simp only [ite_true,Bool.false_eq_true,ite_false,
    Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
    Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith)]
  split_ifs <;> ring

private theorem cut_right (ht : (1:ℝ) ≤ t) (p : Marks) (i : Bool) (s : ℝ) :
    cut p i t s = χ p i false s := by
  unfold cut χ
  simp only [ite_true,Bool.false_eq_true,ite_false,
    Real.smoothTransition.one_of_one_le ht,
    Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]
  split_ifs <;> ring

private def part (p : Marks) (i : Bool) (H : ℝ → ℝ) (k f : Fam) : Fam :=
  fun y t => ∫ z, (H z * cut p i t (t-z)) * (k y z * f y (t-z))

private theorem shift_smooth {y : Ambient} (hf : Smooth f y) (t : ℝ) :
    Smooth (fun y z => f y (t-z)) y :=
  ⟨hf.space.comp (continuous_const.sub continuous_id),fun z => hf.param (t-z)⟩

private theorem slope_mono (ha : a ≤ c) (hb : b ≤ d) (t : ℝ) :
    slope c d t ≤ slope a b t := by
  rw [slope_cases,slope_cases]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by split <;> assumption)) (abs_nonneg _)

private theorem conv_exp {ε δ : ℝ} (hδ : 0 < δ) (hε : 3*δ ≤ ε)
    (h₁ : 3*δ < min a c) (h₂ : 3*δ < min b d) (t z : ℝ) :
    slope a b z + δ*|z| + (slope c d (t-z) + δ*|t-z|) ≤
      slope (min a c) (min b d) t + ε*|t| + -δ*|z| := by
  let A := min a c
  let B := min b d
  have e (u : ℝ) : slope (A-3*δ) (B-3*δ) u = slope A B u + 3*δ*|u| := by
    rw [slope_cases,slope_cases]
    split <;> ring
  have h := slope_tri (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le) t z
  rw [e,e,e] at h
  have hz : slope a b z ≤ slope A B z := slope_mono (min_le_left _ _) (min_le_left _ _) _
  have hu : slope c d (t-z) ≤ slope A B (t-z) := slope_mono (min_le_right _ _) (min_le_right _ _) _
  change _ ≤ slope A B t + _ + _
  linarith [mul_le_mul_of_nonneg_right hε (abs_nonneg t),mul_nonneg hδ.le (abs_nonneg z),
    mul_nonneg hδ.le (abs_nonneg (t-z))]

variable {k : Fam}

private theorem part_upper (p : Marks) (i : Bool) (hH : Angular H)
    (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < min a c) (hb : 0 < min b d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ t, ContDiffAt ℝ 1 (fun u => part p i H k f u t) y ∧
      jet (part p i H k f) y t ≤ B * exp (slope (min a c) (min b d) t + ε*|t|) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min (min a c) (min (min b d) ε) / 3 by
    exact div_pos (lt_min ha (lt_min hb hε)) (by norm_num))
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm,lt_min_iff] at hδ'
  have hp := lt_min_iff.mp hδ'.2
  obtain ⟨K,hK,u⟩ := hk.bounds _ hδ
  obtain ⟨L,hL,v⟩ := hf.bounds _ hδ
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hk.near.and (hf.near.and (u.and v)))
  let b₀ := fun z : ℝ => H z * exp (-δ * |z|)
  refine ⟨2 * (∫ z, b₀ z) * (2*K*L),?_⟩
  filter_upwards [ho.eventually_mem hx] with y hy t
  let w := fun z => H z * cut p i t (t-z)
  let F := fun y z => k y z * f y (t-z)
  let E := exp (slope (min a c) (min b d) t + ε*|t|)
  have hc : Continuous fun z => cut p i t (t-z) :=
    (cut_cont p i).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hw : AEStronglyMeasurable w volume := hH.meas.mul hc.aestronglyMeasurable
  have hs (z) (hz : z ∈ U) : Smooth F z :=
    (hU hz).1.1.mul (shift_smooth (hU hz).2.1.1 t)
  have hm (z : ℝ) (r) (hr : r ∈ U) : |w z| * jet F r z ≤ b₀ z * (2*K*L*E) := by
    obtain ⟨⟨ur,_⟩,⟨vr,_⟩,hrk,hrf⟩ := hU hr
    have hv : jet F r z ≤ jet k r z * jet f r (t-z) := jet_mul ur (shift_smooth vr t) z
    have hpos := hH.nonneg z
    have hh : |w z| ≤ H z * 2 := by
      rw [abs_of_nonneg (mul_nonneg hpos (cut_bds p i t (t-z)).1)]
      exact mul_le_mul_of_nonneg_left (cut_bds _ _ _ _).2 hpos
    refine (mul_le_mul hh (hv.trans (mul_le_mul (hrk z).2 (hrf (t-z)).2 (jet_pos _ _ _)
      ((jet_pos _ _ _).trans (hrk z).2))) (jet_pos _ _ _) (by positivity)).trans ?_
    let R := slope a b z + δ*|z|
    let S := slope c d (t-z) + δ*|t-z|
    calc
      _ = H z * (2*K*L) * exp (R+S) := by rw [Real.exp_add R S]; unfold R S; ring
      _ ≤ H z * (2*K*L) * exp (slope (min a c) (min b d) t + ε*|t| + -δ*|z|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (conv_exp hδ hp.2.le hδ'.1 hp.1 t z)) (by positivity)
      _ = _ := by rw [Real.exp_add]; unfold b₀ E; ring
  obtain ⟨hs',hd⟩ := integral_jet ho hy hs hw ((hH.int hδ).mul_const (2*K*L*E)) hm
  refine ⟨hs',hd.trans_eq ?_⟩
  rw [integral_mul_const]
  unfold E b₀
  ring

private theorem Rate.bdd (hf : Rate x f a b) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ y in 𝓝 x, ∃ B, ∀ t, ‖f y t‖ ≤ B := by
  obtain ⟨r,hr,K,hK,h⟩ := hf.decay ha hb
  filter_upwards [h] with y hy
  refine ⟨K,fun t => ((jet_val f y t).trans (hy t)).trans ?_⟩
  exact mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _)))

private theorem Rate.int (hf : Rate x f a b) (ha : 0 < a) (hb : 0 < b) (h : Angular H) :
    ∀ᶠ y in 𝓝 x, Integrable (fun z => H z * f y z) := by
  obtain ⟨r,hr,K,hK,u⟩ := hf.decay ha hb
  filter_upwards [u,hf.near] with y hy hs
  refine ((h.int hr).const_mul K).mono' (h.meas.mul hs.1.space.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (h.nonneg z),mul_left_comm K]
  exact mul_le_mul_of_nonneg_left ((jet_val _ _ _).trans (hy z)) (h.nonneg z)

private theorem part_int (p : Marks) (i : Bool) (hH : Angular H)
    (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < min a c) (hb : 0 < min b d) :
    ∀ᶠ y in 𝓝 x, Continuous (part p i H k f y) ∧ ∀ t,
      Integrable fun z => H z * cut p i t (t-z) * (k y z * f y (t-z)) := by
  filter_upwards [hk.int (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1 hH,
    hf.bdd (lt_min_iff.mp ha).2 (lt_min_iff.mp hb).2,hf.near,hk.near] with y hi h hy hk'
  obtain ⟨K,hK⟩ := h
  let F := fun t z => H z * cut p i t (t-z) * (k y z * f y (t-z))
  have hm (t) : AEStronglyMeasurable (F t) volume :=
    (hH.meas.mul ((cut_cont p i).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        (hk'.1.space.aestronglyMeasurable.mul (shift_smooth hy.1 t).space.aestronglyMeasurable)
  have hu (t) : ∀ᵐ z, ‖F t z‖ ≤ ‖H z * k y z‖ * (2*K) := by
    filter_upwards with z
    unfold F
    rw [mul_mul_mul_comm,norm_mul,norm_mul (cut _ _ _ _),
      Real.norm_of_nonneg (cut_bds _ _ _ _).1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (cut_bds _ _ _ _).2 (hK _) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  have hi' := hi.norm.mul_const (2*K)
  refine ⟨continuous_of_dominated hm hu hi' (ae_of_all _ fun z => ?_),
    fun t => hi'.mono' (hm t) (hu t)⟩
  exact (continuous_const.mul ((cut_cont p i).comp
    (continuous_id.prodMk (continuous_id.sub continuous_const)))).mul
      (continuous_const.mul (hy.1.space.comp (continuous_id.sub continuous_const)))

private theorem part_nn {y : Ambient} (p : Marks) (i : Bool) (hH : Angular H)
    (hk : ∀ t, 0 < k y t) (hf : ∀ t, 0 < f y t) (t : ℝ) :
    0 ≤ part p i H k f y t :=
  integral_nonneg fun z => mul_nonneg (mul_nonneg (hH.nonneg z) (cut_bds _ _ _ _).1)
    (mul_nonneg (hk _).le (hf _).le)

private theorem part_lower (p : Marks) (i : Bool) (hH : Angular H)
    (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < min a c) (hb : 0 < min b d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ᶠ y in 𝓝 x, ∀ t, (∀ z ∈ Icc (0:ℝ) 1, cut p i t (t-z) = 1) →
      exp (slope c d t - ε*|t|) ≤ B * part p i H k f y t := by
  obtain ⟨m,hm,h⟩ := hH.lower
  obtain ⟨K,hK,u⟩ := hk.bounds _ hε
  obtain ⟨L,hL,v⟩ := hf.bounds _ hε
  let R := |a|+|b|+|c|+|d|+2*ε
  let B := exp R * (K*L) / m
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [hk.near,hf.near,u,v,part_int p i hH hk hf ha hb] with y hky hfy ku fv hi t ht
  let F := fun z => H z * cut p i t (t-z) * (k y z * f y (t-z))
  have hnn : ∀ z, 0 ≤ F z := fun z =>
    mul_nonneg (mul_nonneg (hH.nonneg _) (cut_bds _ _ _ _).1)
      (mul_nonneg (hky.2 _).le (hfy.2 _).le)
  let T := exp (slope c d t - ε*|t|)
  have e : T = ∫ _ in Icc (0:ℝ) 1, T := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]
  change T ≤ B * ∫ z, F z
  rw [← integral_const_mul]
  have hi' : Integrable (fun z => B * F z) := (hi.2 t).const_mul B
  refine e.le.trans ((setIntegral_mono_on_ae (integrableOn_const (by simp)) hi'.integrableOn
    measurableSet_Icc ?_).trans (setIntegral_le_integral hi'
      (ae_of_all _ fun z => mul_nonneg hB.le (hnn z))))
  filter_upwards [h] with z hz hzz
  have hz' : |z| ≤ 1 := (abs_of_nonneg hzz.1).le.trans hzz.2
  have hl : slope c d t ≤ slope c d (t-z) + (|c|+|d|) := by
    have he := slope_tri (lt_min_iff.mp ha).2.le (lt_min_iff.mp hb).2.le (t-z) t
    rw [sub_right_comm,sub_self,zero_sub] at he
    have h0 := (slope_abs c d (-z)).trans (mul_le_of_le_one_right (by positivity)
      ((abs_neg z).le.trans hz'))
    linarith [(abs_le.mp h0).1]
  have he : slope c d t - ε*|t| ≤ R + (slope a b z - ε*|z| + (slope c d (t-z) - ε*|t-z|)) := by
    have h0 := (slope_abs a b z).trans (mul_le_of_le_one_right (by positivity) hz')
    unfold R
    linarith [(abs_le.mp h0).1,mul_le_mul_of_nonneg_left (abs_sub t z) hε.le,
      mul_le_of_le_one_right hε.le hz']
  have hh := mul_le_mul (ku z).1 (fv (t-z)).1 (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans (ku z).1)
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add R,Real.exp_add (slope a b z - _)]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  unfold F
  rw [ht z hzz,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
    (mul_nonneg (hky.2 _).le (hfy.2 _).le)) hB.le)
  unfold B
  exact le_of_eq (by field_simp)

private theorem cover (hl : p true ≠ some i → a < c) (hr : p false ≠ some i → b < d)
    (ha : 0 < min a c) (hb : 0 < min b d) (t : ℝ) :
    slope (min a c) (min b d) t ≤ (|a|+|b|)*2 + slope a b t ∨
    (slope (min a c) (min b d) t = slope c d t ∧
      ∀ z ∈ Icc (0:ℝ) 1, cut p i t (t-z) = 1) := by
  have h0 : 0 ≤ (|a|+|b|)*2 := by positivity
  by_cases ht : |t| ≤ 2
  · have h := (slope_abs a b t).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have e := slope_bound ha.le hb.le t
    left
    rw [neg_zero,zero_mul] at e
    linarith [(abs_le.mp h).1]
  rcases lt_or_ge t 0 with h|h
  · rw [abs_of_neg h] at ht
    simp only [slope_cases,ite_eq_left h]
    rcases le_or_gt a c with he|he
    · left; rw [min_eq_left he]; linarith
    right
    refine ⟨by rw [min_eq_right he.le],fun z hz => ?_⟩
    have hp : p true = some i := Classical.byContradiction fun hn => (hl hn).not_ge he.le
    rw [cut_left (by linarith)]
    simpa [χ,hp] using Real.smoothTransition.one_of_one_le
      (show 1 ≤ -(t-z) by linarith [hz.1])
  · rw [abs_of_nonneg h] at ht
    simp only [slope_cases,ite_eq_right (not_lt.mpr h)]
    rcases le_or_gt b d with he|he
    · left; rw [min_eq_left he]; linarith
    right
    refine ⟨by rw [min_eq_right he.le],fun z hz => ?_⟩
    have hp : p false = some i := Classical.byContradiction fun hn => (hr hn).not_ge he.le
    rw [cut_right (by linarith)]
    simpa [χ,hp] using Real.smoothTransition.one_of_one_le
      (show 1 ≤ t-z by linarith [hz.2])

private theorem jet_add {y : Ambient} {t : ℝ} (h : ContDiffAt ℝ 1 (fun z => f z t) y)
    (h' : ContDiffAt ℝ 1 (fun z => g z t) y) :
    jet (fun z t => f z t + g z t) y t ≤ jet f y t + jet g y t := by
  have e : D (fun z t => f z t + g z t) y t = D f y t + D g y t :=
    ((h.differentiableAt one_ne_zero).hasFDerivAt.add
      (h'.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [jet,e,jet,jet]
  exact (add_le_add (abs_add_le _ _) (dadd _ _)).trans_eq (by ring)

private theorem put_back (hH : Angular H)
    (hg : Rate x g a b) (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < min a c) (hb : 0 < min b d)
    (hl : p true ≠ some i → a < c) (hr : p false ≠ some i → b < d) :
    Rate x (fun y t => g y t + part p i H k f y t) (min a c) (min b d) := by
  constructor
  · obtain ⟨_,u⟩ := part_upper p i hH hk hf ha hb zero_lt_one
    filter_upwards [hg.near,hk.near,hf.near,part_int p i hH hk hf ha hb,u] with y v w z h hy
    exact ⟨⟨v.1.space.add h.1,fun t => (v.1.param t).add (hy t).1⟩,fun t =>
      add_pos_of_pos_of_nonneg (v.2 t) (part_nn p i hH w.2 z.2 t)⟩
  intro ε hε
  obtain ⟨K,hK,h⟩ := hg.bounds ε hε
  obtain ⟨L,u⟩ := part_upper p i hH hk hf ha hb hε
  obtain ⟨M,_,v⟩ := part_lower p i hH hk hf ha hb hε
  let E := exp ((|a|+|b|)*2)
  let B := max (max (E*K) M) (max (K+L) 1)
  have hB : 1 ≤ B := le_max_of_le_right (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hg.near,hk.near,hf.near,h,u,v] with y gy ky fy h₁ h₂ h₃ t
  have hn := part_nn p i hH ky.2 fy.2 t
  constructor
  · rcases cover hl hr ha hb t with he|⟨he,ht⟩
    · have hc : E*K ≤ B := le_max_of_le_left (le_max_left _ _)
      calc
        _ ≤ exp ((|a|+|b|)*2 + (slope a b t - ε*|t|)) := Real.exp_le_exp.mpr (by linarith)
        _ = E * exp (slope a b t - ε*|t|) := Real.exp_add _ _
        _ ≤ E * (K * g y t) := mul_le_mul_of_nonneg_left (h₁ t).1 (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul hc (le_add_of_nonneg_right hn) (gy.2 _).le (zero_le_one.trans hB)
    · rw [he]
      exact (h₃ t ht).trans (mul_le_mul (le_max_of_le_left (le_max_right _ _))
        (le_add_of_nonneg_left (gy.2 t).le) hn (zero_le_one.trans hB))
  · refine (jet_add (f := g) (g := part p i H k f) (gy.1.param t) (h₂ t).1).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show K+L ≤ B from le_max_of_le_right (le_max_left _ _)) (Real.exp_pos _).le)
    rw [add_mul]
    exact add_le_add ((h₁ t).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (slope_mono (min_le_left _ _) (min_le_left _ _) t) le_rfl))
      (zero_le_one.trans hK))) (h₂ t).2

private theorem rate_reconstruct {m : Ambient → ℝ}
    (hH : Angular H) (hg : Rate x g a b) (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < min a c) (hb : 0 < min b d)
    (hl : p true ≠ some i → a < c) (hr : p false ≠ some i → b < d)
    (hm : ContDiffAt ℝ 1 m x) :
    Rate x (fun y t => g y t + exp (m y*ψ t) * part p i H k f y t) (min a c) (min b d) := by
  have h := (rate_factor hm.neg).mul hg
  simp only [zero_add] at h
  have h' := (rate_factor hm).mul (put_back hH h hk hf ha hb hl hr)
  simp only [zero_add] at h'
  apply h'.congr
  refine Eventually.of_forall fun y => funext fun t => ?_
  dsimp only
  rw [mul_add,← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

/-! ## Norm continuity of the integral rows

Translations are continuous in L¹. At either end the angular error is
translated away from the exponentially localized source.
-/

private structure Matrix (K : EReal → ℝ → ℝ) : Prop where
  int : ∀ t, Integrable (K t)
  cont : ∀ t, Tendsto (fun u => ∫ s, ‖K u s - K t s‖) (𝓝 t) (𝓝 0)

private theorem translate_L1 {R : ℝ → ℝ} (h : Integrable R) (t : ℝ) :
    Tendsto (fun u => ∫ s, ‖R (u-s) - R (t-s)‖) (𝓝 t) (𝓝 0) := by
  let g : ℝ → C(ℝ,ℝ) := fun u => ⟨fun s => u-s,continuous_const.sub continuous_id⟩
  have hc : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.sub continuous_snd)
  have hp (u : ℝ) : MeasurePreserving (g u) volume volume :=
    Measure.measurePreserving_sub_left volume u
  let F := fun u => Lp.compMeasurePreserving (g u) (hp u) (h.toL1 R)
  have he (u : ℝ) : ⇑(F u) =ᵐ[volume] fun s => R (u-s) :=
    (Lp.coeFn_compMeasurePreserving (h.toL1 R) (hp u)).trans
      ((hp u).quasiMeasurePreserving.ae_eq_comp h.coeFn_toL1)
  have ht : Tendsto F (𝓝 t) (𝓝 (F t)) :=
    tendsto_const_nhds.compMeasurePreservingLp (hc.tendsto t) hp (hp t) (by simp)
  refine (tendsto_iff_norm_sub_tendsto_zero.mp ht).congr fun u => ?_
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (F u) (F t),he u,he t] with s hs hu hv
  rw [hs,Pi.sub_apply,hu,hv]

private def atEnds (l : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  EReal.rec (motive := fun _ => ℝ) l g r

private theorem ends_cont {l r : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hl : Tendsto g atBot (𝓝 l)) (hr : Tendsto g atTop (𝓝 r)) :
    Continuous (atEnds l g r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  induction t using EReal.rec with
  | bot =>
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,EReal.nhdsWithin_bot,tendsto_map'_iff]
    exact hl
  | coe t =>
    rw [ContinuousAt,EReal.nhds_coe,tendsto_map'_iff]
    exact hg.tendsto _
  | top =>
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,EReal.nhdsWithin_top,tendsto_map'_iff]
    exact hr

private def extH (H : ℝ → ℝ) (w : ℝ) (t : EReal) (s : ℝ) :=
  atEnds w (fun u => H (u-s)) w t

private theorem angular_matrix {r w : ℝ} (hr : 0 < r)
    (h : Integrable (fun z => H z - w)) :
    Matrix (fun t s => extH H w t s * exp (-r*|s|)) := by
  let q := fun s : ℝ => exp (-r*|s|)
  have hq : Continuous q := by unfold q; fun_prop
  have hb (s) : ‖q s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  have hlim (l : Filter ℝ) [l.IsCountablyGenerated] (ht : Tendsto abs l atTop) :
      Tendsto (fun u => ∫ s, ‖H (u-s)*q s - w*q s‖) l (𝓝 0) := by
    have ht' : Tendsto (fun u => ∫ z, ‖H z - w‖ * q (u-z)) l (𝓝 0) := by
      rw [← integral_zero ℝ ℝ (μ := volume)]
      apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => ‖H z-w‖)
      · exact Eventually.of_forall fun _ => h.norm.1.mul
          (hq.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun u => ae_of_all _ fun z => ?_
        rw [norm_mul,norm_norm]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
      · exact h.norm
      · filter_upwards with z
        have hv : Tendsto (fun u => |u-z|) l atTop :=
          tendsto_atTop_mono (fun u => show |u|-|z| ≤ |u-z| from abs_sub_abs_le_abs_sub _ _)
            (tendsto_atTop_add_const_right _ (-|z|) ht)
        have hu : Tendsto (fun u => q (u-z)) l (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (hv.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
        simpa using hu.const_mul ‖H z-w‖
    refine ht'.congr fun u => ?_
    rw [← integral_sub_left_eq_self (fun z => ‖H z - w‖ * q (u-z)) volume u]
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_sub_cancel,← sub_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ q z from (Real.exp_pos _).le)]
  constructor
  · intro t
    induction t using EReal.rec with
    | bot => exact (decay_int hr).const_mul w
    | top => exact (decay_int hr).const_mul w
    | coe t =>
      exact (((h.comp_sub_left t).mul_bdd hq.aestronglyMeasurable (ae_of_all _ hb)).add
        ((decay_int hr).const_mul w)).congr (ae_of_all _ fun s => by
          change (H (t-s)-w)*q s + w*q s = H (t-s)*q s
          ring)
  · intro t
    have aux (g : EReal → ℝ) (hg : g t = 0) (ht : Tendsto g (𝓝[≠] t) (𝓝 0)) :
        Tendsto g (𝓝 t) (𝓝 0) := by
      rw [← hg] at ht ⊢
      exact continuousWithinAt_compl_self.mp ht
    induction t using EReal.rec with
    | bot =>
      apply aux _ (by simp)
      rw [EReal.nhdsWithin_bot,tendsto_map'_iff]
      exact hlim _ (tendsto_atTop_mono (fun z => neg_le_abs z) tendsto_neg_atBot_atTop)
    | top =>
      apply aux _ (by simp)
      rw [EReal.nhdsWithin_top,tendsto_map'_iff]
      exact hlim _ (tendsto_atTop_mono (fun z => le_abs_self z) tendsto_id)
    | coe t =>
      rw [EReal.nhds_coe,tendsto_map'_iff]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (translate_L1 h t) (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      intro u
      let G := fun s => (H (u-s)-w) - (H (t-s)-w)
      have hi : Integrable G := (h.comp_sub_left u).sub (h.comp_sub_left t)
      have he : (fun s => H (u-s)*q s - H (t-s)*q s) = fun s => G s * q s := by
        funext s; unfold G; ring
      change (∫ s, ‖H (u-s)*q s - H (t-s)*q s‖) ≤ ∫ s, ‖G s‖
      simp_rw [show ∀ s, H (u-s)*q s - H (t-s)*q s = G s*q s from fun s => congrFun he s]
      exact integral_mono (hi.mul_bdd hq.aestronglyMeasurable (ae_of_all _ hb)).norm hi.norm
        fun s => (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb s))

private theorem Matrix.mul {K M : EReal → ℝ → ℝ} (h : Matrix K)
    (hc : ∀ s, Continuous fun t => M t s) (hm : ∀ t, Continuous (M t))
    {B : ℝ} (_hb : 0 < B) (hu : ∀ t s, ‖M t s‖ ≤ B) : Matrix (fun t s => K t s * M t s) := by
  have hi (t u) : Integrable (fun s => K t s * M u s) :=
    (h.int t).mul_bdd (hm u).aestronglyMeasurable (ae_of_all _ (hu u))
  refine ⟨fun t => hi t t,fun t => ?_⟩
  have hlim : Tendsto (fun u => ∫ s, ‖K t s * M u s - K t s * M t s‖) (𝓝 t) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖K t s‖ * (B+B))
      (Eventually.of_forall fun u => ((hi t u).sub (hi t t)).norm.1)
      (Eventually.of_forall fun u => ae_of_all _ fun s => ?_)
      ((h.int t).norm.mul_const _) (ae_of_all _ fun s => ?_)
    · rw [norm_norm,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hu u s) (hu t s))) (norm_nonneg _)
    · simpa using (((hc s).tendsto t).const_mul (K t s) |>.sub_const (K t s * M t s)).norm
  have hl := ((h.cont t).mul_const B).add hlim
  rw [zero_mul,zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro u
  have h₁ := ((h.int u).sub (h.int t)).norm.mul_const B
  have h₂ := ((hi t u).sub (hi t t)).norm
  dsimp only
  simp only [Pi.sub_apply] at h₁ h₂
  rw [← integral_mul_const,← integral_add h₁ h₂]
  refine integral_mono ((hi u u).sub (hi t t)).norm (h₁.add h₂) fun s => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K t s*M u s) _).trans (add_le_add ?_ le_rfl)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hu u s) (norm_nonneg _)

private def pen (p : Marks) (i e : Bool) (l : ℝ) : ℝ := if p e = some i then l else 0

private def exponent (p : Marks) (i : Bool) (l t s : ℝ) :=
  l * (max t 0 - max (t-s) 0 - max s 0) - slope (pen p i true l) (pen p i false l) s

private def mask (p : Marks) (i : Bool) (l t s : ℝ) :=
  (1 - cut p i t s) * exp (exponent p i l t s)

private theorem mask_bound (p : Marks) (i : Bool) {l : ℝ} (hl : 0 < l) (t s : ℝ) :
    ‖mask p i l t s‖ ≤ exp l := by
  have e : max t 0 - max (t-s) 0 - max s 0 ≤ 0 := by
    have h : max t 0 ≤ max (t-s) 0 + max s 0 := max_le
      (by linarith [le_max_left (t-s) 0,le_max_left s 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith
  by_cases he : cut p i t s = 1
  · simp only [mask,he,sub_self,zero_mul,norm_zero]
    exact (Real.exp_pos _).le
  rw [mask,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖1 - cut p i t s‖ ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [(cut_bds p i t s).1,(cut_bds p i t s).2])
  refine (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (Real.exp_le_exp.mpr ?_)
  unfold exponent
  rw [slope_cases]
  rcases lt_or_ge s 0 with hs|hs
  · rw [ite_eq_left hs,abs_of_neg hs]
    by_cases hp : p true = some i
    · rw [pen,ite_eq_left hp]
      have hh : max t 0 - max (t-s) 0 - max s 0 - s ≤ 1 := by
        rcases le_or_gt (-1) s with h|h
        · linarith
        have ht : -1 ≤ t := by
          by_contra! ht
          apply he
          rw [cut_left ht.le]
          simp [χ,hp,Real.smoothTransition.one_of_one_le (show 1 ≤ -s by linarith)]
        rw [max_eq_right hs.le]
        rcases le_total t 0 with u|u
        · rw [max_eq_right u]; linarith [le_max_left (t-s) 0]
        · rw [max_eq_left u]; linarith [le_max_left (t-s) 0]
      linarith [mul_le_mul_of_nonneg_left hh hl.le]
    · rw [pen,ite_eq_right hp]; linarith [mul_nonpos_of_nonneg_of_nonpos hl.le e]
  · rw [ite_eq_right (not_lt.mpr hs),abs_of_nonneg hs]
    by_cases hp : p false = some i
    · rw [pen,ite_eq_left hp]
      have hh : max t 0 - max (t-s) 0 - max s 0 + s ≤ 1 := by
        rcases le_or_gt s 1 with h|h
        · linarith
        have ht : t ≤ 1 := by
          by_contra! ht
          apply he
          rw [cut_right ht.le]
          simp [χ,hp,Real.smoothTransition.one_of_one_le h.le]
        rw [max_eq_left hs]
        linarith [max_le ht zero_le_one,le_max_right (t-s) 0]
      linarith [mul_le_mul_of_nonneg_left hh hl.le]
    · rw [pen,ite_eq_right hp]; linarith [mul_nonpos_of_nonneg_of_nonpos hl.le e]

private def fullMask (p : Marks) (i : Bool) (l : ℝ) (t : EReal) (s : ℝ) :=
  atEnds (mask p i l (min (-1) s) s) (fun u => mask p i l u s)
    (mask p i l (max 1 s) s) t

private theorem mask_cont (p : Marks) (i : Bool) (l : ℝ) :
    Continuous (Function.uncurry (mask p i l)) := by
  have h := cut_cont p i
  unfold Function.uncurry at h ⊢
  unfold mask exponent slope
  fun_prop

private theorem mask_ext (p : Marks) (i : Bool) (l s : ℝ) :
    Continuous (fun t => fullMask p i l t s) := by
  apply ends_cont (g := fun u => mask p i l u s) ((mask_cont p i l).comp (continuous_id.prodMk continuous_const))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (min (-1) s)] with t ht
    have e := min_le_left (-1:ℝ) s
    have u := min_le_right (-1:ℝ) s
    simp only [mask,exponent,cut_left e,cut_left (ht.trans e),
      max_eq_right (show min (-1:ℝ) s ≤ 0 by linarith),
      max_eq_right (show t ≤ 0 by linarith),max_eq_right (sub_nonpos.mpr u),
      max_eq_right (sub_nonpos.mpr (ht.trans u))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 s)] with t ht
    have e := le_max_left (1:ℝ) s
    have u := le_max_right (1:ℝ) s
    simp only [mask,exponent,cut_right e,cut_right (e.trans ht),
      max_eq_left (show 0 ≤ max (1:ℝ) s by linarith),
      max_eq_left (show 0 ≤ t by linarith),max_eq_left (sub_nonneg.mpr u),
      max_eq_left (sub_nonneg.mpr (u.trans ht)),sub_sub_cancel]

private def rowK (p : Marks) (i : Bool) (H : ℝ → ℝ) (w l r : ℝ) (t : EReal) (s : ℝ) :=
  extH H w t s * exp (-r*|s|) * fullMask p i l t s

private theorem row_matrix (p : Marks) (i : Bool) {l r w : ℝ} (hl : 0 < l) (hr : 0 < r)
    (h : Integrable (fun z => H z - w)) : Matrix (rowK p i H w l r) := by
  refine (angular_matrix hr h).mul (mask_ext p i l) ?_ (Real.exp_pos l) ?_
  · intro t
    induction t using EReal.rec with
    | bot => exact (mask_cont p i l).comp ((continuous_const.min continuous_id).prodMk continuous_id)
    | top => exact (mask_cont p i l).comp ((continuous_const.max continuous_id).prodMk continuous_id)
    | coe t => exact (mask_cont p i l).comp (continuous_const.prodMk continuous_id)
  · intro t s
    induction t using EReal.rec <;> exact mask_bound p i hl _ s

/-! ## From L¹ kernels to scalar rows on the closed line -/

private abbrev Extended := Ambient → EReal → ℝ
private def differential (F : Extended) (y : Ambient) (t : EReal) : Dual :=
  fderiv ℝ (fun z => F z t) y

private structure Good (F : Extended) (x : Ambient) : Prop where
  diff : ∀ t, DifferentiableAt ℝ (fun y => F y t) x
  value : ∀ t, ContinuousAt (Function.uncurry F) (x,t)
  deriv : ∀ t, ContinuousAt (Function.uncurry (differential F)) (x,t)

private def op (K : EReal → ℝ → ℝ) (f : Fam) : Extended :=
  fun y t => ∫ s, K t s * f y s

private theorem int_smooth {U : Set Ambient} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) {B : ℝ} (hb : ∀ y ∈ U, ∀ s, jet f y s ≤ B)
    {g : ℝ → ℝ} (hi : Integrable g) :
    let F := fun y => ∫ s, g s * f y s
    ContDiffAt ℝ 1 F x ∧ |F x| + ‖fderiv ℝ F x‖ ≤ 2 * ((∫ s, ‖g s‖) * B) := by
  rw [← integral_mul_const]
  exact integral_jet ho hx hs hi.1 (hi.norm.mul_const B) fun s y hy =>
    mul_le_mul_of_nonneg_left (hb _ hy s) (abs_nonneg _)

private theorem op_diff_bound {U : Set Ambient} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) {B : ℝ} (hb : ∀ y ∈ U, ∀ s, jet f y s ≤ B)
    {K : EReal → ℝ → ℝ} (h : Matrix K) (t u : EReal) :
    |op K f x t - op K f x u| + ‖differential (op K f) x t - differential (op K f) x u‖ ≤
      2 * ((∫ s, ‖K t s - K u s‖) * B) := by
  let G := fun y => ∫ s, (K t s - K u s) * f y s
  have he : G =ᶠ[𝓝 x] fun y => op K f y t - op K f y u := by
    filter_upwards [ho.eventually_mem hx] with y hy
    have hi (v) := (h.int v).mul_bdd (hs y hy).space.aestronglyMeasurable
      (ae_of_all _ fun s => (jet_val f y s).trans (hb _ hy s))
    unfold G op
    simp_rw [sub_mul]
    rw [integral_sub (hi t) (hi u)]
  have hd (v) := ((int_smooth ho hx hs hb (h.int v)).1.differentiableAt one_ne_zero).hasFDerivAt
  have hd' : fderiv ℝ G x = differential (op K f) x t - differential (op K f) x u :=
    he.fderiv_eq.trans ((hd t).sub (hd u)).fderiv
  rw [← hd',← show G x = op K f x t - op K f x u from he.eq_of_nhds]
  exact (int_smooth ho hx hs hb ((h.int t).sub (h.int u))).2

private theorem joint {V : Type*} [NormedAddCommGroup V] {F : Ambient → EReal → V}
    {t : EReal} {U : Set Ambient} (hx : U ∈ 𝓝 x) {m : EReal → ℝ}
    (hm : Tendsto m (𝓝 t) (𝓝 0)) (hc : ContinuousAt (fun y => F y t) x)
    (hu : ∀ y ∈ U, ∀ s, ‖F y s - F y t‖ ≤ m s) :
    ContinuousAt (Function.uncurry F) (x,t) := by
  have h₁ : Tendsto (fun q : Ambient × EReal => F q.1 q.2 - F q.1 t) (𝓝 (x,t)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hm.comp continuous_snd.continuousAt) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hx] with q hq
    exact hu _ hq _
  have h₂ := h₁.add (hc.tendsto.comp continuous_fst.continuousAt)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using! h₂

private theorem op_good {U : Set Ambient} (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, Smooth f y) {B : ℝ} (hb : ∀ y ∈ U, ∀ s, jet f y s ≤ B)
    {K : EReal → ℝ → ℝ} (h : Matrix K) : Good (op K f) x := by
  have hc (t : EReal) : ContDiffAt ℝ 1 (fun y => op K f y t) x :=
    (int_smooth ho hx hs hb (h.int t)).1
  have lim (t : EReal) :
      Tendsto (fun u => 2 * ((∫ s, ‖K u s - K t s‖) * B)) (𝓝 t) (𝓝 0) := by
    simpa using ((h.cont t).mul_const B).const_mul 2
  refine ⟨fun t => (hc t).differentiableAt one_ne_zero,fun t =>
    joint (F := op K f) (ho.mem_nhds hx) (lim t) (hc t).continuousAt ?_,fun t =>
    joint (F := differential (op K f)) (ho.mem_nhds hx) (lim t) ((hc t).continuousAt_fderiv one_ne_zero) ?_⟩
  · intro y hy u
    exact (le_add_of_nonneg_right (norm_nonneg
      (differential (op K f) y u - differential (op K f) y t))).trans
        (op_diff_bound ho hy hs hb h u t)
  · intro y hy u
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (op_diff_bound ho hy hs hb h u t)

private theorem Good.mul {F G : Extended} (h : ∀ᶠ y in 𝓝 x, Good F y)
    (k : ∀ᶠ y in 𝓝 x, Good G y) : Good (fun y t => F y t * G y t) x := by
  have hf := h.self_of_nhds
  have hg := k.self_of_nhds
  refine ⟨fun t => (hf.diff t).mul (hg.diff t),fun t => (hf.value t).mul (hg.value t),fun t => ?_⟩
  have hc := ((hf.value t).smul (hg.deriv t)).add ((hg.value t).smul (hf.deriv t))
  apply hc.congr
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually h,
    (continuous_fst.tendsto (x,t)).eventually k] with q hq kq
  exact ((hq.diff q.2).hasFDerivAt.mul (kq.diff q.2).hasFDerivAt).fderiv.symm

private def logistic := atEnds 0 ψ 1

private theorem logistic_cont : Continuous logistic := by
  apply ends_cont (g := ψ) (by unfold ψ; fun_prop (disch := intro t; positivity))
  · have ht : Tendsto (fun t : ℝ => exp (2*t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
    simpa only [zero_div] using! ht.div (ht.const_add 1) (by norm_num)
  · have ht : Tendsto (fun t : ℝ => exp (-(2*t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
    have h : Tendsto (fun t : ℝ => 1 / (exp (-(2*t))+1)) atTop (𝓝 1) := by
      simpa only [zero_add,div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div (ht.add_const 1) (by norm_num : (0:ℝ)+1 ≠ 0)
    refine h.congr fun t => ?_
    rw [ψ,Real.exp_neg]
    field_simp

private theorem factor_good {m : Ambient → ℝ} (hm : ContDiffAt ℝ 1 m x) :
    Good (fun y t => exp (m y * logistic t)) x := by
  have hc (t) : ContinuousAt (fun q : Ambient × EReal => exp (m q.1 * logistic q.2)) (x,t) :=
    ((hm.continuousAt.comp continuous_fst.continuousAt).mul
      (logistic_cont.continuousAt.comp continuous_snd.continuousAt)).rexp
  refine ⟨fun t => (((hm.differentiableAt one_ne_zero).hasFDerivAt.mul_const
    (logistic t)).exp).differentiableAt,hc,fun t => ?_⟩
  have h := (hc t).smul ((logistic_cont.continuousAt.comp
    continuous_snd.continuousAt).smul ((hm.continuousAt_fderiv one_ne_zero).comp
      continuous_fst.continuousAt))
  apply h.congr
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually (hm.eventually (by simp))] with q hq
  exact (((hq.differentiableAt one_ne_zero).hasFDerivAt.mul_const (logistic q.2)).exp).fderiv.symm

private theorem Good.space {F : Extended} (hf : Good F x) : Continuous (F x) :=
  continuous_iff_continuousAt.mpr fun t => (hf.value t).comp
    (show ContinuousAt (fun s => (x,s)) t by fun_prop)

private theorem closed_rows {F : Extended} {g : Ambient → C(EReal,ℝ)}
    (h : ∀ᶠ y in 𝓝 x, Good F y ∧ ∀ t : ℝ, g y t = F y t) :
    Nonempty (Rows g x) := by
  classical
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  have hc (y) (hy : y ∈ U) : Continuous (differential F y) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hu hy).1.deriv t).comp (show ContinuousAt (fun s => (y,s)) t by fun_prop)
  let k : Ambient → C(EReal,Dual) :=
    fun y => if h : y ∈ U then ⟨differential F y,hc y h⟩ else 0
  have hk (y) (hy : y ∈ U) (t : EReal) : k y t = differential F y t := by
    simp [k,hy]
  refine ⟨⟨k,U,ho,hx,?_,?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_iff_continuousAt.mpr
    rintro ⟨⟨y,hy⟩,t⟩
    have h' := ((hu hy).1.deriv t).comp (x := ((⟨y,hy⟩ : U),t))
      (f := fun q : U × EReal => (q.1.val,q.2)) (by fun_prop)
    exact h'.congr (Eventually.of_forall fun q => (hk _ q.1.property q.2).symm)
  · intro y hy t
    rw [hk _ hy]
    exact ((hu hy).1.diff t).hasFDerivAt.congr_of_eventuallyEq
      ((ho.eventually_mem hy).mono fun z hz => (hu hz).2 t)

/-- Finite normalized rows, with a simultaneous extension of values and derivatives. -/
private def Lift (x : Ambient) (A B : Ambient → ℝ) (f : Fam) :=
  ∃ F : Extended, ∀ᶠ y in 𝓝 x, Good F y ∧ ∀ t : ℝ, weight (A y) (B y) t * F y t = f y t

private theorem Lift.congr {A B : Ambient → ℝ} (h : Lift x A B f)
    (he : f =ᶠ[𝓝 x] g) : Lift x A B g := by
  obtain ⟨F,h⟩ := h
  exact ⟨F,(h.and he).mono fun _ h => ⟨h.1.1,by rw [← h.2]; exact h.1.2⟩⟩

private theorem Lift.factor {A B m : Ambient → ℝ} (h : Lift x A B f)
    (hm : ContDiffAt ℝ 1 m x) : Lift x A B (fun y t => exp (m y * ψ t) * f y t) := by
  obtain ⟨F,h⟩ := h
  have hh := (hm.eventually (by simp)).mono fun _ hu => factor_good hu
  refine ⟨fun y t => exp (m y * logistic t) * F y t,?_⟩
  filter_upwards [h,h.eventually_nhds,hh.eventually_nhds] with y hy hu hv
  refine ⟨Good.mul hv (hu.mono fun _ e => e.1),fun t => ?_⟩
  rw [mul_left_comm,hy.2]
  rfl

private def remain (p : Marks) (i : Bool) (H : ℝ → ℝ) (k f : Fam) : Fam :=
  fun y t => ∫ z, H z * (1-cut p i t (t-z)) * (k y z * f y (t-z))

private theorem tilt_eq {A B l : ℝ} (h : A+B = l) (t : ℝ) :
    slope A B t = A*t - l*max t 0 := by
  rw [← h,slope]
  rcases le_total 0 t with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

private theorem exp_cancel (p : Marks) (i : Bool) {A B l : ℝ} (h : A+B = l) (t s r : ℝ) :
    slope A B t + -r*|s| + exponent p i l t s +
      slope (pen p i true l-A-r) (pen p i false l-B-r) s = slope A B (t-s) := by
  have e : slope (pen p i true l-A-r) (pen p i false l-B-r) s =
      slope (pen p i true l) (pen p i false l) s - slope A B s + r*|s| := by
    simp only [slope_cases]
    split <;> ring
  rw [e,exponent,tilt_eq h t,tilt_eq h s,tilt_eq h (t-s)]
  ring

private theorem kernel_cancel (p : Marks) (i : Bool) (w r : ℝ)
    {A B l : ℝ} (h : A+B = l) (t s v : ℝ) :
    weight A B t * (rowK p i H w l r t s *
      (weight (pen p i true l-A-r) (pen p i false l-B-r) s * v)) =
    H (t-s) * (1-cut p i t s) * (weight A B (t-s) * v) := by
  have e := congrArg Real.exp (exp_cancel p i h t s r)
  rw [Real.exp_add,Real.exp_add,Real.exp_add] at e
  change exp (slope A B t) * (H (t-s) * exp (-r*|s|) *
    ((1-cut p i t s)*exp (exponent p i l t s)) *
    (exp (slope (pen p i true l-A-r) (pen p i false l-B-r) s) * v)) =
    H (t-s) * (1-cut p i t s) * (exp (slope A B (t-s)) * v)
  rw [← e]
  ring

private theorem lift_remain {A B : Ambient → ℝ} {l : ℝ}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x)
    (hs : ∀ᶠ y in 𝓝 x, A y + B y = l) (hu : 0 < A x) (hv : 0 < B x)
    (hH : Angular H) (hf : Rate x f c d) (hc : 0 < c) (hd : 0 < d)
    (hl : p true ≠ some i → A x < c) (hr : p false ≠ some i → B x < d) :
    Lift x A B (remain p i H (fun y => weight (A y) (B y)) f) := by
  have he := hs.self_of_nhds
  have hl' : 0 < pen p i true l - A x + c := by
    unfold pen
    split
    · linarith
    · rename_i h; linarith [hl h]
  have hr' : 0 < pen p i false l - B x + d := by
    unfold pen
    split
    · linarith
    · rename_i h; linarith [hr h]
  obtain ⟨r,h₁,h₂⟩ := exists_between (lt_min hl' hr')
  obtain ⟨w,hw⟩ := hH.err
  let K := rowK p i H w l r
  have hm : Matrix K := row_matrix p i (by linarith) h₁ hw
  let P := fun y => pen p i true l - A y - r
  let Q := fun y => pen p i false l - B y - r
  let g := fun y s => weight (P y) (Q y) s * f y s
  have hg : Rate x g (P x+c) (Q x+d) := (rate_weight
    (A := P) (B := Q) (by unfold P; fun_prop) (by unfold Q; fun_prop)).mul hf
  obtain ⟨δ,hδ,L,hL,h⟩ := hg.decay (by unfold P; linarith [(lt_min_iff.mp h₂).1])
    (by unfold Q; linarith [(lt_min_iff.mp h₂).2])
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hg.near.and h)
  refine ⟨op K g,?_⟩
  filter_upwards [ho.eventually_mem hx,hs] with y hy ey
  refine ⟨op_good ho hy (fun _ hz => (hU hz).1.1) (B := L)
    (fun z hz s => ((hU hz).2 s).trans (mul_le_of_le_one_right hL.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hδ.le) (abs_nonneg _))))) hm,fun t => ?_⟩
  unfold op remain
  rw [← integral_const_mul,← integral_sub_left_eq_self
    (fun z => H z * (1-cut p i t (t-z)) * (weight (A y) (B y) z * f y (t-z))) volume t]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [sub_sub_cancel]
  exact kernel_cancel p i w r ey t s (f y s)

/-! ## Identification with the two nonlinear rows -/

private def marked (p : Marks) (i : Bool) (G f : ℝ → ℝ) (t : ℝ) :=
  χ p i true t * conv G (fun s => χ p i true s * f s) t +
  χ p i false t * conv G (fun s => χ p i false s * f s) t

private theorem marked_false (p : Marks) (G F : ℝ → ℝ) (m : ℝ) :
    marked p false (rev G) (power m F) = cutRow p false G m F := by
  funext t
  simp only [marked,← convRev_eq]
  rfl

private theorem split_conv (p : Marks) (i : Bool) (hH : Angular H)
    (hk : Rate x k a b) (hf : Rate x f c d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {G : Fam}
    (hg : ∀ᶠ y in 𝓝 x, ∀ᵐ z, G y z = H z * k y z) :
    ∀ᶠ y in 𝓝 x, marked p i (G y) (f y) = part p i H k f y ∧
      reduced p i (G y) (f y) = remain p i H k f y := by
  filter_upwards [hg,hk.int ha hb hH,hf.near,hf.bdd hc hd] with y hy hk' hf' hv
  obtain ⟨L,hL⟩ := hv
  have hi : Integrable (G y) := hk'.congr (EventuallyEq.symm hy)
  have hi' (t : ℝ) : Integrable (fun z => G y z * f y (t-z)) :=
    hi.mul_bdd (shift_smooth hf'.1 t).space.aestronglyMeasurable
      (ae_of_all _ fun z => hL _)
  let J := fun (e : Bool) (t z : ℝ) => χ p i e t * (G y z * (χ p i e (t-z) * f y (t-z)))
  have hj (e : Bool) (t : ℝ) : Integrable (J e t) := by
    have h : Continuous (fun z => χ p i e (t-z)) :=
      (χ_cont _ _ _).comp (continuous_const.sub continuous_id)
    refine (hi.mul_bdd (h.mul (shift_smooth hf'.1 t).space).aestronglyMeasurable
      (c := L) (ae_of_all _ fun z => ?_)).const_mul _
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bounds _ _ _ _).2).trans (hL _)
  have hm (t : ℝ) : marked p i (G y) (f y) t = ∫ z, J true t z + J false t z := by
    rw [integral_add (hj true t) (hj false t)]
    unfold marked J conv
    rw [integral_const_mul, integral_const_mul]
  constructor
  · funext t
    rw [hm,part]
    apply integral_congr_ae
    filter_upwards [hy] with z hz
    unfold J cut
    rw [hz]
    ring
  · funext t
    change conv (G y) (f y) t - marked p i (G y) (f y) t = _
    have hsum : Integrable (fun z => J true t z + J false t z) := (hj true t).add (hj false t)
    rw [hm,conv,← integral_sub (hi' t) hsum,remain]
    apply integral_congr_ae
    filter_upwards [hy] with z hz
    simp only [J,cut,hz]
    ring

private theorem reconstruct_marked {A B m : Ambient → ℝ} {G : Fam}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x)
    (hu : 0 < A x) (hv : 0 < B x) (hH : Angular H)
    (hg : ∀ᶠ y in 𝓝 x, ∀ᵐ z, G y z = H z * weight (A y) (B y) z)
    (h : Rate x g (A x) (B x)) (hf : Rate x f c d) (hc : 0 < c) (hd : 0 < d)
    (hl : p true ≠ some i → A x < c) (hr : p false ≠ some i → B x < d)
    (hm : ContDiffAt ℝ 1 m x) :
    Rate x (fun y t => g y t + exp (m y*ψ t) * marked p i (G y) (f y) t)
      (min (A x) c) (min (B x) d) := by
  have hk := rate_weight hA hB
  apply (rate_reconstruct hH h hk hf (lt_min hu hc) (lt_min hv hd) hl hr hm).congr
  filter_upwards [split_conv p i hH hk hf hu hv hc hd hg] with y hy
  rw [hy.1]

private theorem lift_reduced {A B : Ambient → ℝ} {l : ℝ} {G : Fam}
    (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x)
    (hs : ∀ᶠ y in 𝓝 x, A y + B y = l) (hu : 0 < A x) (hv : 0 < B x)
    (hH : Angular H) (hg : ∀ᶠ y in 𝓝 x, ∀ᵐ z, G y z = H z * weight (A y) (B y) z)
    (hf : Rate x f c d) (hc : 0 < c) (hd : 0 < d)
    (hl : p true ≠ some i → A x < c) (hr : p false ≠ some i → B x < d) :
    Lift x A B (fun y => reduced p i (G y) (f y)) := by
  apply (lift_remain hA hB hs hu hv hH hf hc hd hl hr).congr
  filter_upwards [split_conv p i hH (rate_weight hA hB) hf hu hv hc hd hg] with y hy
  exact hy.2.symm

private theorem return_rate {P Q : ℝ} (ha : 0 < a) (hq : 0 < Q)
    (hpq : 1 < P*Q) (h : a < Q*b) : a < Q*min b (P*a) := by
  rw [mul_min_of_nonneg _ _ hq.le]
  refine lt_min h ?_
  rw [← mul_assoc,mul_comm Q P]
  simpa using mul_lt_mul_of_pos_right hpq ha

private def proj₁ : Ambient →L[ℝ] C(EReal,ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))

private def proj₂ : Ambient →L[ℝ] C(EReal,ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))

private theorem two_rows {C : ℝ → Cylinder} {p : Marks}
    (h₁ : Lift x (fun y => (C y.1).A) (fun y => (C y.1).B) (fun y =>
      (S p (C y.1) y.2.2 (forward p (C y.1) y.2)).1))
    (h₂ : Lift x (fun y => (C y.1).B) (fun y => (C y.1).A) (fun y =>
      (S p (C y.1) y.2.2 (forward p (C y.1) y.2)).2)) :
    Nonempty (Rows (fun y => (normalized p C y).1) x) ∧
    Nonempty (Rows (fun y => (normalized p C y).2) x) := by
  obtain ⟨F,hF⟩ := h₁
  obtain ⟨G,hG⟩ := h₂
  have he : ∀ᶠ y in 𝓝 x, ∀ t : ℝ, (normalized p C y).1 t = F y t ∧
      (normalized p C y).2 t = G y t := by
    filter_upwards [hF,hG] with y hf hg t
    let z : X := (⟨F y,hf.1.space⟩,⟨G y,hg.1.space⟩)
    have hz : W (C y.1) z = S p (C y.1) y.2.2 (forward p (C y.1) y.2) :=
      Prod.ext (funext hf.2) (funext hg.2)
    have eq : normalized p C y = z := W_injective _ ((W_coordinates _
      (U := S p (C y.1) y.2.2 (forward p (C y.1) y.2)) ⟨z,hz⟩).trans hz.symm)
    rw [eq]
    exact ⟨rfl,rfl⟩
  exact ⟨closed_rows (F := F) ((hF.and he).mono fun _ e => ⟨e.1.1,fun t => (e.2 t).1⟩),
    closed_rows (F := G) ((hG.and he).mono fun _ e => ⟨e.1.1,fun t => (e.2 t).2⟩)⟩

private def ang {n : ℕ} (l : ℝ) (e : Global.Space n) (z : ℝ) :=
  MovingPlanes.angularMass l e (exp (-|z|))

private theorem ang_good {n : ℕ} {l : ℝ} {e : Global.Space n}
    (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n) : Angular (ang l e) := by
  let σ := (volume : Measure (Global.Space n)).toSphere
  have : Nontrivial (Global.Space n) := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have heq : shape 1 1 (MovingPlanes.sphericalLag l 1 1 e) = ang l e := by
    funext z
    rw [shape,MovingPlanes.sphericalLag,← mul_assoc,← Real.exp_add,
      show 1 * max z 0 + 1 * max (-z) 0 + (-1 * max z 0 - 1 * max (-z) 0) = 0 by ring,
      Real.exp_zero,one_mul]
    rfl
  have h := spherical_shape (σ := σ) (y := fun v => (v : Global.Space n))
    zero_lt_one zero_lt_one hl he (fun v => by simp)
    (fun _ => Continuous.measurable (by fun_prop))
    (spherical_subcritical he hl hn zero_lt_one zero_lt_one) (fun z _ => congrFun heq z)
  rw [heq] at h
  have hp : 0 < σ.real univ := measureReal_univ_pos
  exact ⟨fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _,
    ⟨_,mul_pos hp (Real.rpow_pos_of_pos zero_lt_two (-l)),(volume.ae_ne 0).mono h.1⟩,
    ⟨_,h.2⟩⟩

private theorem input_rates {C : ℝ → Cylinder} {p : Marks}
    (ha : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).A) x)
    (hb : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).B) x)
    (hp : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).P) x)
    (hq : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).Q) x)
    (hA : 0 < (C x.1).A) (hB : 0 < (C x.1).B)
    (hP : 0 < (C x.1).P) (hQ : 0 < (C x.1).Q)
    (hH : Angular H) (hc : Compatible p (C x.1))
    (h₁ : ∀ᶠ y in 𝓝 x, ∀ᵐ z, (C y.1).G z = H z * weight (C y.1).A (C y.1).B z)
    (h₂ : ∀ᶠ y in 𝓝 x, ∀ᵐ z, rev (C y.1).G z = H z * weight (C y.1).B (C y.1).A z)
    (hz : ∀ t, 0 < x.2.1.1 t ∧ 0 < x.2.1.2 t) :
    let u := C x.1
    Rate x (fun y => (forward p (C y.1) y.2).1) (min u.A (u.Q*u.B)) (min u.B (u.Q*u.A)) ∧
    Rate x (fun y => (forward p (C y.1) y.2).2) (min u.B (u.P*u.A)) (min u.A (u.P*u.B)) := by
  have hu : Rate x (fun y => (W (C y.1) y.2.1).1) (C x.1).A (C x.1).B := by
    simpa only [add_zero] using! (rate_weight ha hb).mul (rate_coord proj₁ (fun t => (hz t).1))
  have hv : Rate x (fun y => (W (C y.1) y.2.1).2) (C x.1).B (C x.1).A := by
    simpa only [add_zero] using! (rate_weight hb ha).mul (rate_coord proj₂ (fun t => (hz t).2))
  constructor
  · exact reconstruct_marked (p := p) (i := true) (G := fun y => (C y.1).G)
      ha hb hA hB hH h₁ hu (hv.pow hq) (mul_pos hQ hB) (mul_pos hQ hA)
      hc.1 hc.2.1 (show ContDiffAt ℝ 1 (fun y : Ambient => y.2.2) x by fun_prop)
  · have h := reconstruct_marked (p := p) (i := false) (G := fun y => rev (C y.1).G)
      hb ha hB hA hH h₂ hv (hu.pow hp) (mul_pos hP hA) (mul_pos hP hB)
      hc.2.2.1 hc.2.2.2 (m := fun _ => 0) contDiffAt_const
    apply h.congr
    refine Eventually.of_forall fun y => funext fun t => ?_
    change _ + exp (0*ψ t) * marked p false (rev (C y.1).G)
      (power (C y.1).P (W (C y.1) y.2.1).1) t = _
    rw [zero_mul,Real.exp_zero,one_mul,marked_false]
    rfl

private theorem ambient {C : ℝ → Cylinder} {p : Marks} {l : ℝ}
    (ha : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).A) x)
    (hb : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).B) x)
    (hp : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).P) x)
    (hq : ContDiffAt ℝ 1 (fun y : Ambient => (C y.1).Q) x)
    (hA : 0 < (C x.1).A) (hB : 0 < (C x.1).B)
    (hP : 0 < (C x.1).P) (hQ : 0 < (C x.1).Q)
    (hPQ : 1 < (C x.1).P * (C x.1).Q)
    (hs : ∀ᶠ y in 𝓝 x, (C y.1).A + (C y.1).B = l)
    (hH : Angular H) (hc : Compatible p (C x.1))
    (h₁ : ∀ᶠ y in 𝓝 x, ∀ᵐ z, (C y.1).G z = H z * weight (C y.1).A (C y.1).B z)
    (h₂ : ∀ᶠ y in 𝓝 x, ∀ᵐ z, rev (C y.1).G z = H z * weight (C y.1).B (C y.1).A z)
    (hz : ∀ t, 0 < x.2.1.1 t ∧ 0 < x.2.1.2 t) :
    (Nonempty (Rows (fun y => (normalized p C y).1) x) ∧
     Nonempty (Rows (fun y => (normalized p C y).2) x)) ∧
    Nonempty (DominatedPhase (phaseIntegrand p C) x) := by
  obtain ⟨hu,hv⟩ := input_rates (C := C) ha hb hp hq hA hB hP hQ hH hc h₁ h₂ hz
  have u₁ := lt_min hA (mul_pos hQ hB)
  have u₂ := lt_min hB (mul_pos hQ hA)
  have v₁ := lt_min hB (mul_pos hP hA)
  have v₂ := lt_min hA (mul_pos hP hB)
  constructor
  · apply two_rows
    · have h := lift_reduced (p := p) (i := true) (G := fun y => (C y.1).G)
        ha hb hs hA hB hH h₁ (hv.pow hq) (mul_pos hQ v₁) (mul_pos hQ v₂)
        (fun h => return_rate hA hQ hPQ (hc.1 h)) (fun h => return_rate hB hQ hPQ (hc.2.1 h))
      apply (h.factor (show ContDiffAt ℝ 1 (fun y : Ambient => y.2.2) x by fun_prop)).congr
      refine Eventually.of_forall fun y => funext fun t => ?_
      change exp (y.2.2 * ψ t) * (_ - _) = _
      rw [mul_sub]
      rfl
    · have hqp : 1 < (C x.1).Q * (C x.1).P := by rw [mul_comm]; exact hPQ
      have h := lift_reduced (p := p) (i := false) (G := fun y => rev (C y.1).G)
        hb ha (hs.mono fun y hy => (add_comm _ _).trans hy) hB hA hH h₂
        (hu.pow hp) (mul_pos hP u₁) (mul_pos hP u₂)
        (fun h => return_rate hB hP hqp (hc.2.2.1 h))
        (fun h => return_rate hA hP hqp (hc.2.2.2 h))
      apply h.congr
      refine Eventually.of_forall fun y => funext fun t => ?_
      let u := (forward p (C y.1) y.2).1
      change conv (rev (C y.1).G) (power (C y.1).P u) t -
        marked p false (rev (C y.1).G) (power (C y.1).P u) t = _
      rw [← convRev_eq,marked_false]
      rfl
  · have h := hu.pow (hp.add (contDiffAt_const (c := (1:ℝ))))
    exact ⟨phaseData h (mul_pos (add_pos hP one_pos) u₁) (mul_pos (add_pos hP one_pos) u₂)⟩

section Paths

variable {n : ℕ} {e : Global.Space n} {l β γ r : ℝ} {C : ℝ → Cylinder}

private theorem angles {A B : ℝ} (t : ℝ) :
    MovingPlanes.sphericalLag l A B e t = ang l e t * weight A B t ∧
    MovingPlanes.sphericalLag l A B e (-t) = ang l e t * weight B A t := by
  unfold MovingPlanes.sphericalLag ang weight
  rw [neg_neg,abs_neg,show -B * max t 0 - A * max (-t) 0 = -A * max (-t) 0 - B * max t 0 by ring]
  exact ⟨mul_comm _ _,mul_comm _ _⟩

/-- The analytic input, on a full ambient neighborhood. No median assumption
is needed for the estimates. Only the angular exponent is fixed. -/
def of_solution {U : Raw} (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (ha : ContDiffAt ℝ 1 (fun t => (C t).A) r) (hb : ContDiffAt ℝ 1 (fun t => (C t).B) r)
    (hp : ContDiffAt ℝ 1 (fun t => (C t).P) r) (hq : ContDiffAt ℝ 1 (fun t => (C t).Q) r)
    (hA : 0 < (C r).A) (hB : 0 < (C r).B) (hP : 0 < (C r).P) (hQ : 0 < (C r).Q)
    (hPQ : 1 < (C r).P * (C r).Q)
    (hs : ∀ᶠ t in 𝓝 r, (C t).A + (C t).B = l)
    (hg : ∀ᶠ t in 𝓝 r, ∀ z, z ≠ 0 →
      (C t).G z = MovingPlanes.sphericalLag l (C t).A (C t).B e z)
    (hu : Profile U.1) (hv : Profile U.2)
    (hu' : Tendsto U.1 atBot (𝓝 0)) (hv' : Tendsto U.2 atBot (𝓝 0))
    (hU : U = T (C r) 0 U) : TailsAndChart.ChartEstimates C r U := by
  apply Classical.choice
  let p := frozen (C r)
  let y : Ambient := (r,inverseCoord p (C r) U)
  have hc : Compatible p (C r) := compatible_frozen hA hB hP hPQ
  have hj := subcritical_path (p := fun _ : Unit => C r) (l := fun _ => l) ()
    (fun _ => hA) (fun _ => hB) (fun _ => ⟨hP,hQ,hPQ⟩)
    continuousAt_const continuousAt_const continuousAt_const continuousAt_const
    (fun _ => hl) (fun _ => hn) continuous_const he (fun _ => hg.self_of_nhds)
  obtain ⟨_,k,j⟩ := hj.kernels ()
  obtain ⟨δ,hδ,hz⟩ := positive_coordinates (p := C r) k j hu hv hu' hv' hP hQ hPQ hc hU
  have hxy : ∀ t, 0 < y.2.1.1 t ∧ 0 < y.2.1.2 t := by
    intro t
    obtain ⟨u,v⟩ := hz _ (Metric.mem_ball_self hδ) t
    exact ⟨hδ.trans u,hδ.trans v⟩
  have ht : Tendsto Prod.fst (𝓝 y) (𝓝 r) := continuous_fst.tendsto _
  have h₁ : ∀ᶠ q in 𝓝 y, ∀ᵐ z, (C q.1).G z = ang l e z * weight (C q.1).A (C q.1).B z := by
    filter_upwards [ht.eventually hg] with q hq'
    exact (volume.ae_ne 0).mono fun z hz => (hq' z hz).trans (angles z).1
  have h₂ : ∀ᶠ q in 𝓝 y, ∀ᵐ z, rev (C q.1).G z = ang l e z * weight (C q.1).B (C q.1).A z := by
    filter_upwards [ht.eventually hg] with q hq'
    exact (volume.ae_ne 0).mono fun z hz => (hq' (-z) (neg_ne_zero.mpr hz)).trans (angles z).2
  obtain ⟨⟨⟨u⟩,⟨v⟩⟩,⟨φ⟩⟩ := ambient (x := y) (C := C) (p := p)
    (ha.comp (f := Prod.fst) y contDiffAt_fst) (hb.comp (f := Prod.fst) y contDiffAt_fst)
    (hp.comp (f := Prod.fst) y contDiffAt_fst) (hq.comp (f := Prod.fst) y contDiffAt_fst)
    hA hB hP hQ hPQ (ht.eventually hs) (ang_good he hl hn) hc h₁ h₂ hxy
  exact ⟨⟨u,v,φ⟩⟩

/-- Ambient derivative estimates for any positive regular fixed point. -/
def of_regular {U : Raw} (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (ha : ContDiffAt ℝ 1 (fun t => (C t).A) r) (hb : ContDiffAt ℝ 1 (fun t => (C t).B) r)
    (hp : ContDiffAt ℝ 1 (fun t => (C t).P) r) (hq : ContDiffAt ℝ 1 (fun t => (C t).Q) r)
    (hA : 0 < (C r).A) (hB : 0 < (C r).B) (hP : 0 < (C r).P) (hQ : 0 < (C r).Q)
    (hPQ : 1 < (C r).P * (C r).Q)
    (hs : ∀ᶠ t in 𝓝 r, (C t).A + (C t).B = l)
    (hg : ∀ᶠ t in 𝓝 r, ∀ z, z ≠ 0 →
      (C t).G z = MovingPlanes.sphericalLag l (C t).A (C t).B e z)
    (hu : Regular (C r).P U.1) (hv : Regular (C r).Q U.2)
    (hU : U = T (C r) 0 U) : TailsAndChart.ChartEstimates C r U := by
  obtain ⟨ul,ur⟩ := hu.ends hP
  obtain ⟨vl,vr⟩ := hv.ends hQ
  exact of_solution he hl hn ha hb hp hq hA hB hP hQ hPQ hs hg
    (profile_of_limits hu.pos hu.diff.continuous ul ur)
    (profile_of_limits hv.pos hv.diff.continuous vl vr) ul vl hU

/-- The constructor for a path in physical coordinates. -/
def of_path {x : Fields} (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (ha : ContDiffAt ℝ 1 (fun t => (C t).A) r) (hb : ContDiffAt ℝ 1 (fun t => (C t).B) r)
    (hp : ContDiffAt ℝ 1 (fun t => (C t).P) r) (hq : ContDiffAt ℝ 1 (fun t => (C t).Q) r)
    (hA : 0 < (C r).A) (hB : 0 < (C r).B) (hP : 0 < (C r).P) (hQ : 0 < (C r).Q)
    (hPQ : 1 < (C r).P * (C r).Q)
    (hs : ∀ᶠ t in 𝓝 r, (C t).A + (C t).B = l)
    (hg : ∀ᶠ t in 𝓝 r, ∀ z, z ≠ 0 →
      (C t).G z = MovingPlanes.sphericalLag l (C t).A (C t).B e z)
    (hx : x ∈ fiber (C r)) : TailsAndChart.ChartEstimates C r (fields x) :=
  of_solution he hl hn ha hb hp hq hA hB hP hQ hPQ hs hg hx.2.1 hx.2.2.1 hx.2.2.2.1
    hx.2.2.2.2 hx.1.1

end Paths
end HlsLean.ChartEstimates

/-! ## The unweighted diagonal

The standard secant operator uses decreasing radial profiles. The weighted
case is already in SecantSpectrum. For an unweighted radial solution a second
plane of symmetry would give a period on the positive ray. This supplies the
strict step in the small-set argument without a weight. The defect calculation
below follows the private small-set calculation of MovingPlanesReg.
-/
namespace HlsLean.ChartEstimates
section RadialReflection
open Global MovingPlanes OddReflection Real Papers.arxiv_2607_05922
open scoped InnerProductSpace ENNReal

variable {n : ℕ} {l m P Q : ℝ} {e x : Space n} {U V : Space n → ℝ}

private lemma valid_ne (hm : m < 0) (hx : Valid e m x) : x ≠ 0 := by
  intro h
  have := hx.1.trans hm
  simp [h] at this

private lemma ae_valid (he : ‖e‖ = 1) (m : ℝ) :
    ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), Valid e m x := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  have hplane : ∀ᵐ x ∂volume, x ∉ movingPlane e m := by
    rw [ae_iff]
    simpa [movingPlane] using volume_movingPlane_eq_zero he m
  filter_upwards [ae_restrict_mem (measurableSet_movingHalfSpace e m),
    ae_restrict_of_ae hplane, ae_restrict_of_ae (volume.ae_ne (reflectMovingPlane e m 0))]
    with x hx hxp h0
  refine ⟨lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx) hxp, ?_⟩
  intro h
  exact h0 (by rw [← h, reflectMovingPlane_reflectMovingPlane he])

private lemma bad_measurable (hU : Regular U) (e : Space n) (m : ℝ) :
    MeasurableSet (bad e m U) := by
  have hr : Measurable (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  have hi : Measurable fun x => inner ℝ x e := (continuous_id.inner continuous_const).measurable
  exact ((measurableSet_lt hi measurable_const).inter
    (measurableSet_eq_fun hr measurable_const).compl).inter
      (measurableSet_lt (hU.meas.comp hr) hU.meas)

private lemma defect_measurable (hU : Regular U) (e : Space n) (m : ℝ) :
    Measurable (defect e m U) := by
  have hr : Measurable (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  exact (measurable_const.sub ((hU.meas.comp hr).div hU.meas)).indicator (bad_measurable hU e m)

private lemma defect_eq (hU : Regular U) (hm : m < 0) (hx : Valid e m x) :
    defect e m U x = max (1 - U (reflectMovingPlane e m x) / U x) 0 := by
  have hp := hU.pos _ (valid_ne hm hx)
  unfold defect
  by_cases h : U (reflectMovingPlane e m x) < U x
  · rw [indicator_of_mem (show x ∈ bad e m U from ⟨hx,h⟩),
      max_eq_left (sub_nonneg.mpr ((div_lt_one hp).mpr h).le)]
  · rw [indicator_of_notMem (show x ∉ bad e m U from fun b => h b.2),
      max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (le_of_not_gt h)))]

private lemma defect_range (hU : Regular U) (hm : m < 0) (e x : Space n) :
    0 ≤ defect e m U x ∧ defect e m U x ≤ 1 := by
  by_cases hx : Valid e m x
  · rw [defect_eq hU hm hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg
      (hU.pos _ hx.2).le (hU.pos _ (valid_ne hm hx)).le)) zero_le_one⟩
  · simp [defect, indicator_of_notMem (show x ∉ bad e m U from fun b => hx b.1)]

private def RadialDecay (U : Space n → ℝ) :=
  ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ x, U x = f ‖x‖

private theorem no_second_plane (he : ‖e‖ = 1) (hm : m < 0)
    (hu : Regular U) (hd : RadialDecay U)
    (h : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m), U y = U (reflectMovingPlane e m y)) :
    False := by
  let D := {y | Valid e m y}
  have hr : Continuous (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  have ho' : IsOpen {y : Space n | inner ℝ y e < m} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have ho : IsOpen D := ho'.inter (isOpen_ne_fun hr (continuous_const (y := (0 : Space n))))
  have hs : D ⊆ movingHalfSpace e m := fun _ hy => hy.1.le
  have heq : EqOn U (U ∘ reflectMovingPlane e m) D :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hs h) ho
      (fun y hy => (hu.cont _ (valid_ne hm hy)).continuousWithinAt)
      (fun y hy => ((hu.cont _ hy.2).comp hr.continuousAt).continuousWithinAt)
  obtain ⟨f,hf,hU⟩ := hd
  have hnorm (r : ℝ) : ‖r • e‖ = |r| := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have step (r : ℝ) (hpos : 0 < r) : f (r-2*m) = f r := by
    let v := (2*m-r) • e
    have hv : inner ℝ v e = 2*m-r := by
      unfold v
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    have hrv : reflectMovingPlane e m v = r • e := by
      rw [reflectMovingPlane,hv]
      unfold v
      rw [← sub_smul]
      congr 1; ring
    have hn : reflectMovingPlane e m v ≠ 0 :=
      norm_pos_iff.mp (by rw [hrv,hnorm,abs_of_pos hpos]; exact hpos)
    have h' := heq (show v ∈ D from ⟨by rw [hv]; linarith,hn⟩)
    rw [Function.comp_apply,hrv,hU,hU,show v = (2*m-r) • e from rfl,hnorm,hnorm,
      abs_of_neg (by linarith : 2*m-r < 0),abs_of_pos hpos,neg_sub] at h'
    exact h'
  let a := fun j : ℕ => 1 + (j:ℝ) * (-(2*m))
  have hs' (j) : f (a j) = f 1 := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [show a (j+1) = a j - 2*m by unfold a; push_cast; ring,step _ ?_,ih]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith))
  have hv : 0 < f 1 := by
    have h' := hu.pos e (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
    rwa [hU,he] at h'
  exact hv.ne (tendsto_nhds_unique (hf.comp ht)
    (tendsto_const_nhds.congr fun j => (hs' j).symm))

private theorem strict_unweighted (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l) (hq : 0 < Q)
    (hu : Regular U) (hv : Regular V) (hd : RadialDecay V)
    (hrow : Row l 0 0 Q U V)
    (hin : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m), V y ≤ V (reflectMovingPlane e m y)) :
    Strict e m U := by
  have heq (y : Space n) (hy : y ≠ 0) : U y = X l 0 Q V y := by
    simpa using hrow _ hy
  have hi (y : Space n) (hy : y ≠ 0) : Integrable (fun z => riesz l y z * source 0 Q V z) :=
    Integrable.of_integral_ne_zero ((heq y hy).symm.trans_ne (hu.pos _ hy).ne')
  intro x hx
  have : Nontrivial (Space n) := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  obtain ⟨hint,hr⟩ := reflection_identity he (hi _ (valid_ne hm hx)) (hi _ hx.2)
  have hs : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m),
      0 ≤ -reflectedIntegrand l e m (source 0 Q V) x y ∧
      (-reflectedIntegrand l e m (source 0 Q V) x y = 0 → V y = V (reflectMovingPlane e m y)) := by
    filter_upwards [hin,ae_valid he m,ae_restrict_of_ae (volume.ae_ne x)] with y h hy hne
    rcases h.eq_or_lt with h|h
    · simp [reflectedIntegrand,source,h]
    have hp : source 0 Q V y < source 0 Q V (reflectMovingPlane e m y) := by
      simpa [source] using rpow_lt_rpow (hv.pos y (valid_ne hm hy)).le h hq
    have hh : 0 < -reflectedIntegrand l e m (source 0 Q V) x y :=
      neg_pos.mpr (mul_neg_of_pos_of_neg
        (rieszDifference_pos (neg_neg_of_pos hl) he hx.1 hy.1 hne.symm) (sub_neg.mpr hp))
    exact ⟨hh.le,fun h0 => (hh.ne' h0).elim⟩
  rw [heq x (valid_ne hm hx),heq _ hx.2]
  apply sub_neg.mp
  unfold X
  rw [hr,← neg_pos,← integral_neg]
  have hnn := hs.mono fun _ h => h.1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun hz => ?_)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp hz.symm
  exact no_second_plane he hm hv hd ((hs.and hzero).mono fun _ h => h.1.2 h.2)

variable {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma defect_mem (hU : Regular U) (hm : m < 0) (e : Space n) :
    MemLp (defect e m U) 2 μ := by
  apply MemLp.of_bound (defect_measurable hU e m).aestronglyMeasurable 1
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (defect_range hU hm e x).1]
    exact (defect_range hU hm e x).2

private lemma weak_of_zero (he : ‖e‖ = 1) (hm : m < 0) (hU : Regular U)
    (hac : volume ≪ μ) (hz : (defect_mem (μ := μ) hU hm e).toLp _ = 0) :
    ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), U x ≤ U (reflectMovingPlane e m x) := by
  have h0 := (defect_mem (μ := μ) hU hm e).coeFn_toLp
  rw [hz] at h0
  have h : defect e m U =ᵐ[volume] 0 := hac.ae_le (h0.symm.trans (Lp.coeFn_zero _ _ _))
  filter_upwards [ae_restrict_of_ae h, ae_valid he m] with x heq hx
  change defect e m U x = 0 at heq
  rw [defect_eq hU hm hx] at heq
  exact (one_le_div (hU.pos x (valid_ne hm hx))).mp
    (sub_nonpos.mp ((le_max_left _ _).trans heq.le))

private lemma small_unweighted (hl : 0 < l) (du : RadialDecay U) (dv : RadialDecay V)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l 0 0 Q U V) (hv : Row l 0 0 P V U)
    (hC : RestrictionGain l 0 0 P Q U V μ ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, μ.real (bad e m U) < δ →
      Strict e m U ∧ Strict e m V := by
  let c := max 1 P * max 1 Q
  have hc : 0 < c := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ,hδ,ht⟩ := hC.small (√c)⁻¹ (by positivity)
  refine ⟨δ,hδ,fun e he m hm hs => ?_⟩
  obtain ⟨T,hn,hT,hT'⟩ := ht _ _ (bad_measurable hU e m) (bad_measurable hV e m) hs
  let dh := defect_mem (μ := μ) hU hm e
  let dk := defect_mem (μ := ν) hV hm e
  have hzero : dh.toLp _ = 0 ∧ dk.toLp _ = 0 := by
    by_contra! hf
    have hne : dh.toLp _ ≠ 0 ∨ dk.toLp _ ≠ 0 := or_iff_not_imp_left.mpr (by simpa using hf)
    have hbarr : 1 ≤ c * ‖T‖^2 := by
      refine defect_barrier (P := P) (Q := Q) T _ _ ?_ ?_ hne
      · filter_upwards [dh.coeFn_toLp, hT _ dk (fun y hy => indicator_of_notMem hy _)]
          with x hx htx
        rw [hx, htx]
        exact pointwise_defect he hm hl le_rfl le_rfl hq hU hV hu x
      · filter_upwards [dk.coeFn_toLp, hT' _ dh (fun y hy => indicator_of_notMem hy _)]
          with x hx htx
        rw [hx, htx]
        exact pointwise_defect he hm hl le_rfl le_rfl hp hV hU hv x
    have hs := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn (norm_nonneg T) (by decide : 2 ≠ 0)) hc
    rw [inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne'] at hs
    exact hs.not_ge hbarr
  exact ⟨strict_unweighted he hm hl hq hU hV dv hu (weak_of_zero he hm hV hC.right hzero.2),
    strict_unweighted he hm hl hp hV hU du hv (weak_of_zero he hm hU hC.left hzero.1)⟩

private theorem negative_planes (hl : 0 < l) (du : RadialDecay U) (dv : RadialDecay V)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l 0 0 Q U V) (hv : Row l 0 0 P V U)
    (hC : RestrictionGain l 0 0 P Q U V μ ν) (he : ‖e‖ = 1) (hm : m < 0) :
    Strict e m U ∧ Strict e m V := by
  obtain ⟨δ,hδ,h⟩ := small_unweighted hl du dv hp hq hU hV hu hv hC
  exact h e he m hm (continuation hU he hC.ac hδ (fun z hz hs => (h e he z hz hs).1) m hm)

private theorem finite_energyMeasure {t : ℝ} (ht : 0 < t)
    (hu : MemLp U (ENNReal.ofReal t) volume) : IsFiniteMeasure (energyMeasure U t) := by
  constructor
  rw [energyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [ENNReal.toReal_ofReal ht.le] using
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp hu.2

private theorem radial_order [NeZero n] (E : Exponents n)
    (hb : E.β = 0) (hg : E.γ = 0) (du : RadialDecay U) (dv : RadialDecay V)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) : RadialStrict V := by
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss E.admissible
  have hp := h.P_pos
  have hq := h.Q_pos
  have hl := sub_pos.mpr E.admissible.subdim
  have : IsFiniteMeasure (energyMeasure U (E.P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (E.Q+1)) := finite_energyMeasure (by positivity) hj
  have ht := restriction_or_swap E hU hV hu hv hi hj
  rw [hb,hg] at ht hu hv
  apply strict_off_origin (NeZero.pos n) hV.pos hV.cont
  intro e he m hm
  rcases ht with h|h
  · exact (negative_planes hl du dv hp hq hU hV hu hv h he hm).2
  · exact (negative_planes hl dv du hq hp hV hU hv hu h he hm).1

end RadialReflection

section DiagonalOrder
open Secant SecantSpectrum
open scoped ZeroAtInfty
private theorem physical_cylinder (a β : ℝ) (Z : Profile) (t : ℝ) :
    cylinder a Z t = exp ((a+β)*t) * physical β Z (exp t) := by
  unfold cylinder physical factor
  rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  ring_nf

variable {π : Parameters}

/- Use the same polar change of variables as in SecantSpectrum.reverse_row
and physical_rows, here retaining both equations before imposing order. -/
private theorem reverse_row (d : RieszData π) {a b γ q : ℝ} {X Y G : Profile}
    (changeVar : ∀ f : Profile, (∫ r, f r ∂base π.T) =
      d.ω * ∫ t, exp (d.m*t) * f (exp t))
    (hn : (d.m:ℝ) = (b+γ)*(q+1))
    (hk : ∀ t s, t ≠ s → d.ω * exp (a*t) * exp (b*s) * π.T.K (exp t) (exp s) = G (t-s))
    (hx : ∀ r, 0 < r → 0 < X r) (hy : ∀ r, 0 < r → 0 < Y r)
    (h : ∀ t, cylinder a X t = ∫ r, G r * cylinder b Y (t-r)^q) :
    Equation π.T (source γ q Y) X := by
  intro r hr
  have eq (t : ℝ) : X (exp t) =
      ∫ s, π.T.K (exp t) s * source γ q Y s ∂base π.T := by
    apply mul_left_cancel₀ (Real.exp_pos (a*t)).ne'
    rw [← cylinder,h,changeVar,← integral_const_mul,← integral_const_mul,
      ← integral_sub_left_eq_self (fun u => G u * cylinder b Y (t-u)^q) volume t]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hs
    have hs' := Real.exp_pos s
    have hp : 0 ≤ physical γ Y (exp s) :=
      (mul_pos (Real.rpow_pos_of_pos hs' _) (hy _ hs')).le
    have e := MovingPlanes.cylinder_source (ω := d.ω) (n := d.m) (A := b) (β := γ)
      (a := b+γ) (p := q) (physical γ Y) s hp (by rw [hn]; ring)
    change exp (-b*s) * (d.ω * exp (d.m*s) * source γ q Y (exp s)) =
      d.ω * (exp ((b+γ)*s) * physical γ Y (exp s)) ^ q at e
    rw [← physical_cylinder,neg_mul,Real.exp_neg,inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at e
    rw [sub_sub_cancel,← hk t s (Ne.symm hs)]
    linear_combination -(exp (a*t)*π.T.K (exp t) (exp s)) * e
  have hv := eq (Real.log r)
  rw [Real.exp_log hr] at hv
  exact ⟨Integrable.of_integral_ne_zero (hv.symm.trans_ne (hx r hr).ne'),hv⟩

private theorem physical_rows (d : RieszData π) {u : Fields} (h : u ∈ TailsAndChart.fiber d.system) :
    let X := unroll π.A u.1
    let Y := unroll π.B u.2
    Equation π.T (source π.γ π.Q Y) X ∧ Equation π.T (source π.β π.P X) Y := by
  change TailsAndChart.physicalSolution d.system (TailsAndChart.fields u) at h
  have cv (f : Profile) : (∫ r, f r ∂base π.T) =
      d.ω * ∫ t, exp (d.m*t) * f (exp t) := by
    rw [d.polar]
    exact TailsAndChart.log_radius (n := d.m) d.mass f
  have hx (r : ℝ) (_ : 0 < r) : 0 < unroll π.A u.1 r :=
    mul_pos (Real.exp_pos _) (h.2.1.pos _)
  have hy (r : ℝ) (_ : 0 < r) : 0 < unroll π.B u.2 r :=
    mul_pos (Real.exp_pos _) (h.2.2.1.pos _)
  have eq := h.1.1
  constructor
  · apply reverse_row d cv d.b d.geometry.kernel hx hy
    intro t
    rw [roll_unroll,roll_unroll]
    simpa only [TailsAndChart.T,zero_mul,Real.exp_zero,one_mul] using!
      congrFun (congrArg Prod.fst eq) t
  · refine reverse_row d (a := π.B) (G := fun t => d.G (-t)) cv d.a ?_ hy hx ?_
    · intro t s hne
      rw [neg_sub,← d.geometry.kernel s t hne.symm,d.symmetric (exp t) (exp s),
        show d.geometry.ω = d.ω from rfl,mul_right_comm d.ω]
    · intro t
      rw [roll_unroll,roll_unroll]
      simpa only [TailsAndChart.T,TailsAndChart.convRev_eq] using!
        congrFun (congrArg Prod.snd eq) t

variable {n : ℕ}

private theorem row_on_space (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) {β γ m : ℝ} {X Y : Profile}
    (hy : ∀ r, 0 < r → 0 < Y r) (hm : Measurable (physical γ Y))
    (eq : Equation (standardKernel E) (source γ m Y) X) :
    MovingPlanes.Row (n := n) ((n:ℝ)-E.α) β γ m (fun x => physical β X ‖x‖) (fun x => physical γ Y ‖x‖) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he := standardPole_unit hn
  have ha : SecantSpectrum.Angular (standardKernel E) 1 ((n:ℝ)-E.α) (standardPole n) := by
    intro r s _ _ _
    rw [one_mul]
    rfl
  have hbase : base (standardKernel E) = (ENNReal.ofReal 1 • (volume : Measure ℝ).withDensity
      (fun r => ENNReal.ofReal (r ^ ((n : ℝ)-1)))).restrict (Ioi 0) := by
    rw [ENNReal.ofReal_one,one_smul]
    rfl
  let d := haar_rays (standardData E hp hq ho).radialBase one_pos hbase he
    (sub_pos.mpr E.admissible.subdim) (sub_lt_self _ E.admissible.order) ha
  have hd (s : ℝ) (hs : 0 < s) : 0 ≤ source γ m Y s :=
    (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hs _) (hy _ hs)) m)).le
  have hf : Measurable (source γ m Y) :=
    (measurable_id.pow_const (-γ)).mul (hm.pow_const m)
  intro x hx
  have h := norm_pos_iff.mpr hx
  have ht : X ‖x‖ = Rearrangement.radialRiesz (standardPole n) ((n:ℝ)-E.α) (source γ m Y) ‖x‖ :=
    (eq _ h).2.trans (d.transfer _ hf hd _ h (eq _ h).1)
  rw [← Rearrangement.riesz_radial he] at ht
  dsimp only [physical]
  rw [ht]
  rfl

private theorem unrolled {a β : ℝ} {u : C₀(ℝ,ℝ)} (hp : 0 < a)
    (hb : β = 0) (h : ∀ t, 0 < u t) (hz : Tendsto u atTop (𝓝 0)) :
    let U := fun x : Global.Space n => physical β (unroll a u) ‖x‖
    MovingPlanes.Regular U ∧ RadialDecay U := by
  subst β
  have e (r : ℝ) : physical 0 (unroll a u) r = unroll a u r := by
    simp [physical,Secant.factor]
  dsimp only
  simp_rw [e]
  refine ⟨⟨fun x _ => mul_pos (Real.exp_pos _) (h _),
    (unroll_measurable _ _).comp measurable_id.norm,?_⟩,unroll a u,?_,fun _ => rfl⟩
  · intro x hx
    have hc := (continuousAt_id.norm (a := x)).log (norm_ne_zero_iff.mpr hx)
    exact ((continuousAt_const (y := a)).mul hc).neg.rexp.mul (u.continuous.continuousAt.comp hc)
  · have ht : Tendsto (fun r => exp (-(a * log r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hp)
    simpa only [mul_zero] using! ht.mul (hz.comp Real.tendsto_log_atTop)

/-- An already radial unweighted solution is centered. No assertion about
the choice of center of an arbitrary Euclidean solution is needed here. -/
theorem unweighted_chart_fiber (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) (hb : E.β = 0) (hg : E.γ = 0) :
    TailsAndChart.fiber (standardData E hp hq ho).system =
      normalizedFiber (standardParameters E hp hq) := by
  let d := standardData E hp hq ho
  refine Subset.antisymm ?_ d.normalized_chart
  intro u h
  apply d.chart_fiber h
  obtain ⟨ix,iy⟩ := d.chart_energy h
  obtain ⟨ex,ey⟩ := physical_rows d h
  change TailsAndChart.physicalSolution d.system (TailsAndChart.fields u) at h
  let X := unroll (standardParameters E hp hq).A u.1
  let Y := unroll (standardParameters E hp hq).B u.2
  have hx (r : ℝ) (_ : 0 < r) : 0 < X r := mul_pos (Real.exp_pos _) (h.2.1.pos _)
  have hy (r : ℝ) (_ : 0 < r) : 0 < Y r := mul_pos (Real.exp_pos _) (h.2.2.1.pos _)
  have ux := cylinder_to_energy d d.a hx (unroll_measurable _ _)
    (by unfold X; rw [roll_unroll]; exact ix)
  have uy := cylinder_to_energy d d.b hy (unroll_measurable _ _)
    (by unfold Y; rw [roll_unroll]; exact iy)
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  obtain ⟨ru,du⟩ := unrolled (n := n) (u := u.1) (standardParameters E hp hq).a hb
    h.2.1.pos h.2.1.vanishes
  obtain ⟨rv,dv⟩ := unrolled (n := n) (u := u.2) (standardParameters E hp hq).b hg
    h.2.2.1.pos h.2.2.1.vanishes
  have hv := radial_order E hb hg du dv ru rv
    (row_on_space E hp hq ho hy uy.1 ex) (row_on_space E hp hq ho hx ux.1 ey)
    ((physical_memLp_iff E hp hx ux.1).mpr ux) ((physical_memLp_iff E hq hy uy.1).mpr uy)
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with h|h
  · rw [h]
  let e := standardPole n
  have hnorm (t : ℝ) (ht : 0 < t) : ‖t • e‖ = t := by
    rw [norm_smul,show ‖e‖ = 1 from standardPole_unit hn,mul_one,Real.norm_of_nonneg ht.le]
  have hdec := hv.2 (r • e) (s • e) (norm_pos_iff.mp ((hnorm r hr).symm ▸ (show 0 < r from hr)))
    (by rw [hnorm r hr,hnorm s hs]; exact h)
  change physical E.γ Y ‖s • e‖ < physical E.γ Y ‖r • e‖ at hdec
  rw [hnorm s hs,hnorm r hr,physical,physical,Secant.factor,Secant.factor,hg,
    neg_zero,Real.rpow_zero,Real.rpow_zero,one_mul,one_mul] at hdec
  exact hdec.le

/-- Identification for all weights in the standard spectral range. -/
theorem standard_fiber (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) :
    TailsAndChart.fiber (standardData E hp hq ho).system =
      normalizedFiber (standardParameters E hp hq) := by
  rcases lt_or_ge 0 (E.β + E.γ) with h|h
  · exact weighted_chart_fiber E hp hq ho h
  exact unweighted_chart_fiber E hp hq ho
    (by linarith [E.admissible.left, E.admissible.right])
    (by linarith [E.admissible.left, E.admissible.right])

end DiagonalOrder

section Diagonal
open TailsAndChart
open SecantSpectrum (standardPole standardPole_unit standardData standardParameters
  RieszData standard_classification canonical atOrigin weighted_chart_fiber)
variable {n : ℕ}

/-- Spherical lag representative, with no choice of value required at lag zero. -/
def model (E : Global.Exponents n) : Cylinder :=
  ⟨E.a-E.β, E.b-E.γ, E.P, E.Q,
    MovingPlanes.sphericalLag ((n:ℝ)-E.α) (E.a-E.β) (E.b-E.γ) (standardPole n)⟩

private theorem lag_eq (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) (z : ℝ) (hz : z ≠ 0) :
    (standardData E hp hq ho).system.G z = (model E).G z := by
  change _ = MovingPlanes.sphericalLag ((n:ℝ)-E.α) (E.a-E.β) (E.b-E.γ) (standardPole n) z
  have hs : E.a-E.β+(E.b-E.γ) = (n:ℝ)-E.α := (Riesz.steinWeiss E.admissible).sumAB
  rw [← hs]
  cases n with
  | zero => have h := E.admissible.dim; norm_num at h
  | succ n =>
    cases n <;>
      exact (standardData E hp hq ho).sphericalLag (standardData E hp hq ho).geometry
        (standardData E hp hq ho).angular z hz

private theorem transfer_fiber (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) {x : Fields} (hx : x ∈ fiber (model E)) :
    x ∈ fiber (standardData E hp hq ho).system := by
  let d := standardData E hp hq ho
  have t : T (model E) 0 (fields x) = T d.system 0 (fields x) := by
    apply Prod.ext
    · funext y
      apply congrArg (exp (0 * ψ y) * ·)
      apply integral_congr_ae
      filter_upwards [volume.ae_ne 0] with z hz
      exact congrArg (· * (fields x).2 (y-z) ^ E.Q) (lag_eq E hp hq ho z hz).symm
    · funext y
      apply integral_congr_ae
      filter_upwards [volume.ae_ne 0] with z hz
      exact congrArg (· * (fields x).1 (y+z) ^ E.P) (lag_eq E hp hq ho z hz).symm
  exact ⟨⟨hx.1.1.trans t, hx.1.2⟩, hx.2⟩

/-- The diagonal is constructed from the point of the fiber. The spectrum is
computed on the canonical representative, which has identical log profiles. -/
theorem diagonal (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) {x : Fields} (hx : x ∈ fiber (model E)) :
    ∃ D : Global.RadialData, Nonempty (RadialLaw D (model E) (fields x)) ∧
      E.P * E.Q * D.second = 1 ∧ E.P * E.Q * D.third < 1 := by
  let d := standardData E hp hq ho
  have hu := transfer_fiber E hp hq ho hx
  rw [standard_fiber] at hu
  obtain ⟨z, h₁, h₂, _⟩ := hu
  have he : fields x = RieszData.state (canonical z) := by
    apply Prod.ext
    · refine h₁.trans ?_
      funext t
      simp [Secant.cylinder,canonical,atOrigin]
    · refine h₂.trans ?_
      funext t
      simp [Secant.cylinder,canonical,atOrigin]
  refine ⟨(d.operators (canonical z) (canonical z)).left 0, ?_,
    (standard_classification E hp hq ho z z).2⟩
  rw [he]
  let g := d.radialLaw (canonical z)
  refine ⟨⟨g.M, g.pos, g.left, g.right, ?_⟩⟩
  intro t s hts
  rw [← lag_eq E hp hq ho (t-s) (sub_ne_zero.mpr hts)]
  exact g.kernel t s hts

/-- Arbitrary continuous reparametrizations and C¹ rates at fixed angular
exponent. Neither spectral values nor a choice of radial operator are inputs. -/
def halfLine_of_models (C : ℝ → Cylinder) (path : Global.Segment → ℝ)
    (E : Global.Segment → Global.Exponents n) (l : ℝ) (hc : Continuous path)
    (hmodel : ∀ j, C (path j) = model (E j))
    (hp : ∀ j, 1 ≤ (E j).P) (hq : ∀ j, 1 ≤ (E j).Q) (ho : ∀ j, (E j).α ≤ 2)
    (ha : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).A) (path j))
    (hb : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).B) (path j))
    (hu : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).P) (path j))
    (hv : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).Q) (path j))
    (hs : ∀ j, ∀ᶠ t in 𝓝 (path j), (C t).A + (C t).B = l)
    (hg : ∀ j, ∀ᶠ t in 𝓝 (path j), ∀ z, z ≠ 0 → (C t).G z =
      MovingPlanes.sphericalLag l (C t).A (C t).B (standardPole n) z) :
    ∀ i, ∀ x ∈ fiber (C (path i)), Secant.Chart (fun j => fiber (C (path j))) i x := by
  classical
  intro i x hx
  have he := standardPole_unit (n := n) (by exact_mod_cast (E i).admissible.dim)
  have hl : l = (n:ℝ)-(E i).α := by
    rw [← (hs i).self_of_nhds, hmodel]
    exact (Riesz.steinWeiss (E i).admissible).sumAB
  have h₀ : 0 < l := by rw [hl]; exact sub_pos.mpr (E i).admissible.subdim
  have h₁ : l < n := by rw [hl]; exact sub_lt_self _ (E i).admissible.order
  have hA (j) : 0 < (C (path j)).A := by
    rw [hmodel]; exact (Riesz.steinWeiss (E j).admissible).A_pos
  have hB (j) : 0 < (C (path j)).B := by
    rw [hmodel]; exact (Riesz.steinWeiss (E j).admissible).B_pos
  have hr (j) : 0 < (C (path j)).P ∧ 0 < (C (path j)).Q ∧
      1 < (C (path j)).P * (C (path j)).Q := by
    rw [hmodel]
    exact ⟨zero_lt_one.trans_le (hp j),zero_lt_one.trans_le (hq j),
      (standardParameters (E j) (hp j) (hq j)).pq⟩
  have cont {f : ℝ → ℝ} (h : ∀ j, ContDiffAt ℝ 1 f (path j)) :
      Continuous (fun i => f (path i)) :=
    continuous_iff_continuousAt.mpr fun j => (h j).continuousAt.comp (f := path) hc.continuousAt
  have hD : ∀ j, ∀ u ∈ fiber (C (path j)), ∃ D : Global.RadialData,
      Nonempty (RadialLaw D (C (path j)) (fields u)) ∧
      (C (path j)).P * (C (path j)).Q * D.second = 1 ∧
      (C (path j)).P * (C (path j)).Q * D.third < 1 := by
    intro j u hu'
    rw [hmodel] at hu' ⊢
    exact diagonal (E j) (hp j) (hq j) (ho j) hu'
  choose R hR using hD
  let D := fun j u => if h : u ∈ fiber (C (path j)) then R j u h else R i x hx
  have eq (j u) (h : u ∈ fiber (C (path j))) : D j u = R j u h := by simp [D,h]
  refine subcritical_halfLine C path (fun _ => l) D he hc hA hB hr
    (cont ha) (cont hb) (cont hu) (cont hv) (fun _ => h₀) continuous_const
    (fun j => (hg j).self_of_nhds) (fun _ => h₁) ?_ ?_ i x hx ?_ ?_
  · intro j u h _ _
    rw [eq j u h]
    exact (hR j u h).1
  · intro j u h _ _
    exact of_path he h₀ h₁ (ha j) (hb j) (hu j) (hv j) (hA j) (hB j)
      (hr j).1 (hr j).2.1 (hr j).2.2 (hs j) (hg j) h
  · rw [eq i x hx]; exact (hR i x hx).2.1
  · rw [eq i x hx]; exact (hR i x hx).2.2

end Diagonal

/-! ## Linear critical paths -/

section Line
open TailsAndChart
open SecantSpectrum (standardPole standardPole_unit)
open scoped ContDiff
variable {n : ℕ} {l β γ r : ℝ}

private theorem conjugate_rate {N a : ℝ} (ha : 0 < a) (hn : a < N) :
    N / ((N / (N-a)) / ((N / (N-a))-1)) = a ∧ 1 / (N / (N-a) - 1) = N / a - 1 := by
  have hN := ha.trans hn
  have ht := sub_pos.mpr hn
  rw [show N / (N-a) - 1 = a / (N-a) by field_simp; ring]
  constructor
  · rw [div_div_div_cancel_right₀ ht.ne',div_div_cancel₀ hN.ne']
  · rw [one_div,inv_div,sub_div,div_self ha.ne']

/-- The same affine parametrization covers HLS (β = γ = 0) and Stein–Weiss.
It is realized by genuine critical exponents even when one power is below one. -/
theorem line_critical (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hn : l + β + γ < (n:ℝ))
    (hr : 0 < r) (hl : r < l) :
    ∃ E : Global.Exponents n, E.α = n - l ∧ E.β = β ∧ E.γ = γ ∧
      E.p = n / (n - (r+β)) ∧ E.r = n / (n - (l-r+γ)) ∧
      model E = line (standardPole n) l β γ r := by
  have hn' : (0:ℝ) < n := by linarith
  have hdim : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn'.ne')
  obtain ⟨ha,hp⟩ := conjugate_rate (a := r+β) (N := n) (by linarith) (by linarith)
  obtain ⟨hb,hq⟩ := conjugate_rate (a := l-r+γ) (N := n) (by linarith) (by linarith)
  have h : Riesz.Critical n (n-l) β γ (n / (n - (r+β))) (n / (n - (l-r+γ))) := by
    refine ⟨by exact_mod_cast hdim, by linarith, by linarith, hβ, hγ, by linarith, ?_, ?_, ?_⟩
    · rw [one_div, one_div, inv_div, inv_div]
      field_simp
      ring
    · rw [ha]; linarith
    · rw [hb]; linarith
  let E : Global.Exponents n := ⟨_,_,_,_,_,h⟩
  refine ⟨E,rfl,rfl,rfl,rfl,rfl,?_⟩
  have hP : E.P = (n:ℝ) / (r+β) - 1 := hp
  have hQ : E.Q = (n:ℝ) / (l-r+γ) - 1 := hq
  have hA : E.a - E.β = r := by
    rw [Global.Exponents.a,hP,sub_add_cancel,div_div_cancel₀ hn'.ne']
    exact add_sub_cancel_right _ _
  have hB : E.b - E.γ = l-r := by
    rw [Global.Exponents.b,hQ,sub_add_cancel,div_div_cancel₀ hn'.ne']
    exact add_sub_cancel_right _ _
  unfold model
  rw [hA,hB,hP,hQ,show (n:ℝ)-E.α = l from sub_sub_cancel _ _]
  rfl

/-- The four rates extend smoothly across any base point in the open interval. -/
theorem line_smooth (e : Global.Space n) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hr : 0 < r) (hl : r < l) :
    ContDiffAt ℝ ∞ (fun t => (line e l β γ t).A) r ∧
    ContDiffAt ℝ ∞ (fun t => (line e l β γ t).B) r ∧
    ContDiffAt ℝ ∞ (fun t => (line e l β γ t).P) r ∧
    ContDiffAt ℝ ∞ (fun t => (line e l β γ t).Q) r := by
  have ha : r+β ≠ 0 := by linarith
  have hb : l-r+γ ≠ 0 := by linarith
  dsimp only [line]
  exact ⟨contDiffAt_id, contDiffAt_const.sub contDiffAt_id,
    (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) ha).sub contDiffAt_const,
    (contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).add contDiffAt_const) hb).sub
      contDiffAt_const⟩

private theorem line_rates (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hn : l + β + γ < (n:ℝ))
    (hr : 0 < r) (hl : r < l) :
    let p := line (standardPole n) l β γ r
    0 < p.P ∧ 0 < p.Q ∧ 1 < p.P * p.Q := by
  obtain ⟨E,_,_,_,_,_,he⟩ := line_critical hβ hγ hn hr hl
  dsimp only
  rw [← he]
  have h := Riesz.steinWeiss E.admissible
  exact ⟨h.P_pos,h.Q_pos,sub_pos.mp h.product_pos⟩

/-- Scalar chart estimates on the full open critical interval. -/
def line_estimates {x : Fields} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hn : l + β + γ < (n:ℝ))
    (hr : 0 < r) (hl : r < l) (hx : x ∈ fiber (line (standardPole n) l β γ r)) :
    TailsAndChart.ChartEstimates (line (standardPole n) l β γ) r (fields x) := by
  have hdim : (0:ℝ) < n := by linarith
  have he := standardPole_unit (n := n) (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hdim.ne'))
  obtain ⟨ha,hb,hp,hq⟩ := line_smooth (standardPole n) hβ hγ hr hl
  obtain ⟨hP,hQ,hPQ⟩ := line_rates hβ hγ hn hr hl
  exact of_path he (hr.trans hl) (by linarith) (ha.of_le (by simp)) (hb.of_le (by simp))
    (hp.of_le (by simp)) (hq.of_le (by simp)) hr (sub_pos.mpr hl) hP hQ hPQ
    (Eventually.of_forall fun t => add_sub_cancel _ _) (Eventually.of_forall fun _ _ _ => rfl) hx

/-- Local continuation along the critical line. The hypotheses on the two
half-dimension cutoffs are exactly the standard secant range P ≥ 1, Q ≥ 1.
Taking β = γ = 0 gives the unweighted chart. -/
def unconditional_halfLine (n : ℕ) (l β γ : ℝ) (path : Global.Segment → ℝ)
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n:ℝ)) (ho : (n:ℝ) - l ≤ 2)
    (ht : ∀ j, 0 < path j ∧ path j < l)
    (hp : ∀ j, path j + β ≤ (n:ℝ)/2)
    (hq : ∀ j, l - path j + γ ≤ (n:ℝ)/2) :
    ∀ i, ∀ x ∈ fiber (line (standardPole n) l β γ (path i)),
      Secant.Chart (fun j => fiber (line (standardPole n) l β γ (path j))) i x := by
  choose E hE using fun j => line_critical hβ hγ hn (ht j).1 (ht j).2
  have hm (j) := (hE j).2.2.2.2.2.symm
  have smooth (j) := line_smooth (standardPole n) hβ hγ (ht j).1 (ht j).2
  refine halfLine_of_models _ _ E l hc hm ?_ ?_ (fun j => (hE j).1.symm ▸ ho)
    (fun j => (smooth j).1.of_le (by simp)) (fun j => (smooth j).2.1.of_le (by simp))
    (fun j => (smooth j).2.2.1.of_le (by simp)) (fun j => (smooth j).2.2.2.of_le (by simp))
    (fun _ => Eventually.of_forall fun t => add_sub_cancel _ _)
    (fun _ => Eventually.of_forall fun _ _ _ => rfl)
  · intro j
    change 1 ≤ (model (E j)).P
    rw [← hm]
    change 1 ≤ (n:ℝ) / (path j + β) - 1
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [(ht j).1] : 0 < path j + β)]
    linarith [hp j]
  · intro j
    change 1 ≤ (model (E j)).Q
    rw [← hm]
    change 1 ≤ (n:ℝ) / (l-path j + γ) - 1
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [(ht j).2] : 0 < l-path j + γ)]
    linarith [hq j]

end Line

section Base
open TailsAndChart
open SecantSpectrum (standardPole standardPole_unit)
variable {n : ℕ} {l β γ : ℝ}

private theorem path_kernels {path : Global.Segment → ℝ}
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n:ℝ)) (ht : ∀ j, 0 < path j ∧ path j < l) (i : Global.Segment) :
    PathKernels (line (standardPole n) l β γ ∘ path) i ∧
    ∀ j, MovingPlanes.Separated (line (standardPole n) l β γ (path j)).G ∧
      MovingPlanes.Separated (rev (line (standardPole n) l β γ (path j)).G) := by
  have hl := (ht i).1.trans (ht i).2
  have hdim : (0:ℝ) < n := by linarith
  have he := standardPole_unit (n := n) (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hdim.ne'))
  obtain ⟨ha,hb,hp,hq⟩ := line_smooth (standardPole n) hβ hγ (ht i).1 (ht i).2
  constructor
  · exact subcritical_path (l := fun _ => l) i (fun j => (ht j).1) (fun j => sub_pos.mpr (ht j).2)
      (fun j => line_rates hβ hγ hn (ht j).1 (ht j).2)
      (ha.continuousAt.comp (f := path) hc.continuousAt)
      (hb.continuousAt.comp (f := path) hc.continuousAt)
      (hp.continuousAt.comp (f := path) hc.continuousAt)
      (hq.continuousAt.comp (f := path) hc.continuousAt)
      (fun _ => hl) (fun _ => by linarith) continuous_const he (fun _ _ _ => rfl)
  · exact fun j => spherical_separated (p := line (standardPole n) l β γ (path j))
      he hl (ht j).1 (sub_pos.mpr (ht j).2) (fun _ _ => rfl)

/-- Only the base point must lie in the standard classification range.
In particular, this applies at a transition P = 1 or Q = 1 with sublinear
powers arbitrarily close to the point on the path. -/
def unconditional_at {path : Global.Segment → ℝ}
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n:ℝ)) (ho : (n:ℝ) - l ≤ 2)
    (ht : ∀ j, 0 < path j ∧ path j < l) (i : Global.Segment)
    (hp : path i + β ≤ (n:ℝ)/2) (hq : l - path i + γ ≤ (n:ℝ)/2)
    (x : Fields) (hx : x ∈ fiber (line (standardPole n) l β γ (path i))) :
    Secant.Chart (fun j => fiber (line (standardPole n) l β γ (path j))) i x := by
  apply Classical.choice
  let C := line (standardPole n) l β γ
  obtain ⟨E,hα,_,_,_,_,he⟩ := line_critical hβ hγ hn (ht i).1 (ht i).2
  have hP : 1 ≤ E.P := by
    change 1 ≤ (model E).P
    rw [he]
    change 1 ≤ (n:ℝ) / (path i + β) - 1
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [(ht i).1] : 0 < path i + β)]
    linarith
  have hQ : 1 ≤ E.Q := by
    change 1 ≤ (model E).Q
    rw [he]
    change 1 ≤ (n:ℝ) / (l-path i + γ) - 1
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith [(ht i).2] : 0 < l-path i + γ)]
    linarith
  have ht' : ∃ D : Global.RadialData, Nonempty (RadialLaw D (C (path i)) (fields x)) ∧
      (C (path i)).P * (C (path i)).Q * D.second = 1 := by
    change model E = C (path i) at he
    rw [← he]
    obtain ⟨D,hD,hσ,_⟩ := diagonal E hP hQ (hα.symm ▸ ho) (x := x) (by rw [he]; exact hx)
    exact ⟨D,hD,hσ⟩
  obtain ⟨D,⟨d⟩,hσ⟩ := ht'
  obtain ⟨hk,hs⟩ := path_kernels hc hβ hγ hn ht i
  let est := line_estimates hβ hγ hn (ht i).1 (ht i).2 hx
  let data : LocalData (fun j => fiber (C (path j))) i x D C path fields (frozen (C (path i))) :=
    ⟨fields_space,fun _ _ => Iff.rfl,hc.continuousAt,hk,hs,est.first,est.second,est.phase,d⟩
  exact ⟨chart data hx rfl (hk.rates i).2.2 hσ⟩

end Base

/-! ## The spectral locus in cylinder coordinates

The standard classification above is not used here. Simplicity of the dilation
mode can instead be stated directly in terms of the two *unbordered* integral
equations. This version works at a sublinear base point. In particular the
hypothesis contains neither the phase nor the artificial multiplier.
-/

section Simple
open TailsAndChart

/-- Geometric simplicity on the space of bounded relative variations. -/
def SimpleDilation (p : Cylinder) (Z : Raw) : Prop :=
  ∀ f g : ℝ → ℝ, (Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) →
    (Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B) →
    (∀ t, Z.1 t * f t = p.Q * conv p.G (fun y => Z.2 y ^ p.Q * g y) t) →
    (∀ t, Z.2 t * g t = p.P * conv (rev p.G) (fun y => Z.1 y ^ p.P * f y) t) →
    ∃ c : ℝ, ∀ t, f t = c * (deriv Z.1 t / Z.1 t)

/- Logarithmic differentiation of the physical row as in TailsAndChart.scale_row. -/
private theorem logScore {P : ℝ} {u : ℝ → ℝ} (h : Regular P u) (hb : LogBound u) :
    Measurable (fun t => deriv u t / u t) ∧ ∃ B, ∀ t, ‖deriv u t / u t‖ ≤ B := by
  obtain ⟨L,_,hl⟩ := hb
  refine ⟨(measurable_deriv u).div h.diff.continuous.measurable,L,fun t => ?_⟩
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (h.pos t)]
  exact (div_le_iff₀ (h.pos t)).mpr (hl t)

/-- Apply the cylindrical differentiation formula of Track 07 to an
everywhere nonnegative measurable representative of the lag. -/
private theorem scale_row {P Q : ℝ} {u w G : ℝ → ℝ}
    (hu : Regular P u) (hw : Regular Q w) (hb : LogBound w)
    (hq : 0 < Q) (hg : Integrable G) (hn : ∀ᵐ z, 0 ≤ G z)
    (he : u = conv G (power Q w)) (t : ℝ) :
    deriv u t = Q * conv G (fun y => w y ^ Q * (deriv w y / w y)) t := by
  let K := fun z => max (hg.1.mk G z) 0
  have hm : Measurable K := hg.1.measurable_mk.max measurable_const
  have hK : K =ᵐ[volume] G := by
    filter_upwards [hg.1.ae_eq_mk,hn] with z hz hn'
    exact (max_eq_left (hn'.trans_eq hz)).trans hz.symm
  have hlag (t : ℝ) (f : ℝ → ℝ) :
      (∫ y, K (t-y) * f y) = conv G f t := by
    rw [conv,← integral_sub_left_eq_self (fun y => K (t-y) * f y) volume t]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (hK.mono fun z hz => congrArg (fun a => a * f (t-z)) hz)
  have hrow (t : ℝ) : Integrable (fun s => K (t-s) * w s ^ Q) ∧
      u t = ∫ s, K (t-s) * w s ^ Q := by
    have heq := (congrFun he t).trans (hlag t (power Q w)).symm
    refine ⟨?_,heq⟩
    by_contra h
    exact (hu.pos t).ne' (heq.trans (integral_undef h))
  obtain ⟨L,hL,hb⟩ := hb
  have hd := MorseCompactness.hasDerivAt_cylindrical_left hq hL hm
    (fun _ => le_max_right _ _) hw.pos (fun s => (hw.diff s).hasDerivAt) hb
    (fun s => (hu.diff s).hasDerivAt) hrow t
  rw [hd.2,← hlag]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [Real.rpow_sub_one (hw.pos s).ne']
  ring

private theorem dual_conv {G f g : ℝ → ℝ} {B C : ℝ} (hG : Integrable G)
    (hf : Integrable f) (hg : Integrable g) (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ t, ‖f t‖ ≤ B) (bg : ∀ t, ‖g t‖ ≤ C) :
    (∫ t, f t * conv G g t) = ∫ t, g t * conv (rev G) f t := by
  let L := fun t z => f t * G z * g (t-z)
  let R := fun t z => g t * G z * f (t+z)
  have iL : Integrable (Function.uncurry L) (volume.prod volume) :=
    (hf.mul_prod hG).mul_bdd (mg.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => bg (p.1-p.2))
  have iR : Integrable (Function.uncurry R) (volume.prod volume) :=
    (hg.mul_prod hG).mul_bdd (mf.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => bf (p.1+p.2))
  have hL (t : ℝ) : f t * conv G g t = ∫ z, L t z := by
    simp only [conv,L,mul_assoc,integral_const_mul]
  have hR (t : ℝ) : g t * conv (rev G) f t = ∫ z, R t z := by
    rw [← convRev_eq]
    simp only [convRev,R,mul_assoc,integral_const_mul]
  simp_rw [hL,hR]
  rw [integral_integral_swap iL,integral_integral_swap iR]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_sub_right_eq_self (fun t => R t z) z]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [L,R]
  rw [sub_add_cancel]
  ring

private theorem weighted_score {p : ℝ} {u f : ℝ → ℝ} (hu : Regular p u) (hp : 0 < p)
    (hf : Measurable f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) :
    let g := fun t => u t ^ p * f t
    Integrable g ∧ Measurable g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B := by
  obtain ⟨B,hB⟩ := hu.source_bdd hp
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨hu.source.mul_bdd hf.1.aestronglyMeasurable (ae_of_all _ hC),
    (hu.diff.continuous.measurable.pow_const p).mul hf.1,B*C,fun t => ?_⟩
  exact (norm_mul_le _ _).trans (mul_le_mul (hB t) (hC t) (norm_nonneg _)
    ((norm_nonneg _).trans (hB t)))

private def moment (p : ℝ) (u f : ℝ → ℝ) :=
  ∫ t, power (p+1) u t * (f t * (deriv u t / u t))

private theorem paired_row {G u w f g : ℝ → ℝ} {P Q ξ : ℝ}
    (hu : Regular P u) (hw : Regular Q w) (bu : LogBound u)
    (hp : 0 < P) (hq : 0 < Q) (hg : Integrable G)
    (hf : Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B)
    (h : Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B)
    (hl : ∀ t, u t * f t = Q * conv G (fun y => w y ^ Q * g y) t + ξ * ψ t * u t)
    (hr : ∀ t, deriv w t = P * conv (rev G) (fun y => u y ^ P * (deriv u y / u y)) t) :
    P * moment P u f = Q * moment Q w g + P * ξ * moment P u ψ := by
  let a := fun t => u t ^ P * (deriv u t / u t)
  let b := fun t => w t ^ Q * g t
  obtain ⟨ia,ma,_,ba⟩ := weighted_score hu hp (logScore hu bu)
  obtain ⟨ib,mb,_,bb⟩ := weighted_score hw hq (f := g) ⟨h.1.measurable,h.2⟩
  have e := dual_conv hg ia ib ma mb ba bb
  have hm : moment Q w g = P * ∫ t, a t * conv G b t := by
    rw [e,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [power, Real.rpow_add_one (hw.pos t).ne',hr t]
    have hpos := hw.pos t
    field_simp
  have eq (z : ℝ → ℝ) : moment P u z = ∫ t, a t * (u t * z t) := by
    apply integral_congr_ae
    filter_upwards with t
    rw [power, Real.rpow_add_one (hu.pos t).ne']
    dsimp only [a]
    ring
  have hi (z : ℝ → ℝ) (hz : Continuous z ∧ ∃ B, ∀ t, ‖z t‖ ≤ B) :
      Integrable (fun t => a t * (u t * z t)) := by
    obtain ⟨B,hB⟩ := hu.bdd
    obtain ⟨C,hC⟩ := hz.2
    exact ia.mul_bdd (hu.diff.continuous.mul hz.1).aestronglyMeasurable
      (c := B*C) (ae_of_all _ fun t => (norm_mul_le _ _).trans
        (mul_le_mul (hB t) (hC t) (norm_nonneg _) ((norm_nonneg _).trans (hB t))))
  have hψ : Continuous ψ ∧ ∃ B, ∀ t, ‖ψ t‖ ≤ B := by
    refine ⟨by unfold ψ; fun_prop (disch := intros; positivity),1,fun t => ?_⟩
    rw [Real.norm_of_nonneg (ψ_bounds t).1.le]
    exact (ψ_bounds t).2.1
  rw [hm,eq f,eq ψ,← sub_eq_iff_eq_add,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hi f hf).const_mul P) ((hi ψ hψ).const_mul (P*ξ)),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [hl]
  dsimp only [b]
  ring

private theorem kill_forcing {p : Cylinder} {Z : Raw} {ω ξ : ℝ} {f g : ℝ → ℝ}
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G)) (hp : 0 < p.P) (hq : 0 < p.Q)
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z)
    (hf : Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B)
    (hg : Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B)
    (hl : ∀ t, Z.1 t * f t = p.Q * conv p.G (fun y => Z.2 y ^ p.Q * g y) t +
      ξ * ψ t * Z.1 t)
    (hr : ∀ t, Z.2 t * g t = p.P * conv (rev p.G) (fun y => Z.1 y ^ p.P * f y) t) :
    ξ = 0 := by
  have h₁ : Z.1 = conv p.G (power p.Q Z.2) := by
    simpa only [T,zero_mul,Real.exp_zero,one_mul] using! congrArg Prod.fst he
  have h₂ : Z.2 = conv (rev p.G) (power p.P Z.1) := by
    rw [← convRev_eq]
    exact congrArg Prod.snd he
  have e := paired_row hu hw bu hp hq k.integrable hf hg hl
    (scale_row hw hu bu hp j.integrable j.nonneg h₂)
  have es : rev (rev p.G) = p.G := by funext t; simp [rev]
  have e' := paired_row (G := rev p.G) (ξ := 0) hw hu bw hq hp j.integrable hg hf
    (by simpa only [zero_mul,add_zero] using hr)
    (by rw [es]; exact scale_row hu hw bw hq k.integrable k.nonneg h₁)
  rw [mul_zero,zero_mul,add_zero] at e'
  rw [e',eq_comm,add_eq_left] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (forcing_score hu hp).ne)).resolve_left hp.ne'

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : Marks} {C : H → Cylinder} {q : H × Tangent} {u : ℝ → ℝ}

/- Scalar phase identity and compact perturbation, using the integral formulas
of TailsAndChart.phase_action and linearization_invertible before passing to L². -/
private theorem phase_pairing {v : Tangent} {f : ℝ → ℝ}
    (hm : DominatedPhase (phaseIntegrand a C) q)
    (hu : Regular (C q.1).P u)
    (ho : ∀ᵐ t, HasDerivAt (fun h : ℝ =>
      (reconstruct a (C q.1) (q.2 + h • v).2 (q.2 + h • v).1).1 t) (u t * f t) 0)
    (hrec : (reconstruct a (C q.1) q.2.2 q.2.1).1 = u)
    (hd : DifferentiableAt ℝ (residual a C) q) :
    (linearization a C q v).2 =
      ((C q.1).P+1) * ∫ t, power ((C q.1).P+1) u t * (Real.sign t * f t) := by
  have h₀ := hd.hasFDerivAt.snd.unique (hm.hasFDeriv hm.mem)
  have he : (linearization a C q v).2 = hm.weak q (0,v) :=
    congrArg (fun L : H × Tangent →L[ℝ] ℝ => L (0,v)) h₀
  rw [he,hm.weak_apply hm.mem,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ho,hm.diff] with t ht hd'
  let e : ℝ → H × Tangent := fun h => (q.1,q.2 + h • v)
  have he₀ : e 0 = q := by simp [e]
  have he' : HasDerivAt e (0,v) 0 := by
    have hv' : HasDerivAt (fun h : ℝ => q.2 + h • v) v 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q.2)
    exact (hasDerivAt_const (0 : ℝ) q.1).prodMk hv'
  have h₁ : HasFDerivAt (fun y => phaseIntegrand a C y t) (hm.d q t) (e 0) := by
    rw [he₀]
    exact hd' q hm.mem
  have h₂ := h₁.comp_hasDerivAt (0 : ℝ) he'
  have hbase : (reconstruct a (C q.1) (q.2 + (0:ℝ) • v).2
      (q.2 + (0:ℝ) • v).1).1 t = u t := by
    simp only [zero_smul,add_zero,hrec]
  have h₃ := (ht.rpow_const (p := (C q.1).P+1)
    (Or.inl (by rw [hbase]; exact (hu.pos t).ne'))).const_mul (Real.sign t)
  have heq := h₂.unique h₃
  rw [heq,hbase,add_sub_cancel_right,power,Real.rpow_add_one (hu.pos t).ne']
  ring

private theorem compact_inverse
    (r₁ : Rows (fun y => (normalized a C y).1) q)
    (r₂ : Rows (fun y => (normalized a C y).2) q)
    (hm : DominatedPhase (phaseIntegrand a C) q)
    (hi : Function.Injective (linearization a C q)) :
    (linearization a C q).IsInvertible := by
  let L := rowMap (r₁.k q)
  let R := rowMap (r₂.k q)
  let B := ContinuousLinearMap.inr ℝ H Tangent
  let K := L.prod R
  have hc : IsCompactOperator K := by
    let E := C(EReal,ℝ)
    have h₁ := (compact_row (r₁.k q)).clm_comp (ContinuousLinearMap.inl ℝ E E)
    have h₂ := (compact_row (r₂.k q)).clm_comp (ContinuousLinearMap.inr ℝ E E)
    have e : ⇑K = (ContinuousLinearMap.inl ℝ E E ∘ L) +
        (ContinuousLinearMap.inr ℝ E E ∘ R) := by
      funext v
      simp [K,E]
    rw [e]
    exact h₁.add h₂
  refine Scout3.bordered_invertible _ (K.comp B) (hc.comp_clm B) ?_ hi
  have hf := (residual_smooth r₁ r₂ hm).differentiableAt_one.hasFDerivAt.fst
  have hg := ((ContinuousLinearMap.snd ℝ H Tangent).hasFDerivAt (x := q)).fst.sub
    ((r₁.hasFDeriv r₁.mem).prodMk (r₂.hasFDeriv r₂.mem))
  have hA := hf.unique hg
  intro v
  exact congrArg (fun F : H × Tangent →L[ℝ] X => F (B v)) hA

private theorem simple_inverse {r : H} {z : X} {Z : Raw} {ω δ : ℝ}
    (k : Kernel (C r).B ω (C r).G) (j : Kernel (C r).A ω (rev (C r).G))
    (hp : 0 < (C r).P) (hq : 0 < (C r).Q)
    (hδ : 0 < δ) (hb : ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t)
    (h₀ : residual a C (r,(z,0)) = 0) (hZ : forward a (C r) (z,0) = Z)
    (hu : Regular (C r).P Z.1) (hw : Regular (C r).Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T (C r) 0 Z)
    (r₁ : Rows (fun y => (normalized a C y).1) (r,(z,0)))
    (r₂ : Rows (fun y => (normalized a C y).2) (r,(z,0)))
    (hm : DominatedPhase (phaseIntegrand a C) (r,(z,0)))
    (hs : SimpleDilation (C r) Z) :
    (linearization a C (r,(z,0))).IsInvertible := by
  refine compact_inverse r₁ r₂ hm ?_
  have hd := (residual_smooth r₁ r₂ hm).differentiableAt_one
  have ker (v : Tangent) (hv : linearization a C (r,(z,0)) v = 0) : v = 0 := by
    have hh : (linearization a C (r,(z,0)) v).1 = 0 := congrArg Prod.fst hv
    obtain ⟨f,g,hf,hg,h⟩ := null_equations k j hp hq hδ hb hd h₀ hh
    simp only [zero_smul,add_zero,hZ] at h
    have hξ := kill_forcing k j hp hq hu hw bu bw he hf hg
      (fun t => (h t).2.2.1) (fun t => (h t).2.2.2)
    obtain ⟨c,hc⟩ := hs f g hf hg (fun t => by
      simpa only [hξ,zero_mul,add_zero] using (h t).2.2.1) (fun t => (h t).2.2.2)
    have hmed : (linearization a C (r,(z,0)) v).2 = c * (-2 * power ((C r).P+1) Z.1 0) := by
      rw [phase_pairing (v := v) (f := f) hm hu (ae_of_all _ fun t => (h t).1)
        (congrArg Prod.fst hZ) hd,← median_score hu hp,mul_left_comm c ((C r).P+1),
        ← integral_const_mul c]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [hc]
      ring
    have hcz : c = 0 := by
      have hz := hmed.symm.trans (congrArg Prod.snd hv)
      exact (mul_eq_zero.mp hz).resolve_right
        (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (hu.pos 0) _).ne')
    have hleft (t) : f t = 0 := by rw [hc,hcz,zero_mul]
    refine reconstruction_faithful (p := C r) (a := a) (q := (z,0)) hξ
      (ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · simpa only [hleft,mul_zero] using! (h t).1
    · have ez : Z.2 t * g t = 0 := by
        rw [(h t).2.2.2]
        simp [hleft,conv]
      simpa only [ez] using! (h t).2.1
  exact fun x y h => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))

end Simple

section Transport
open TailsAndChart
variable {I Z H : Type*} [TopologicalSpace I] [TopologicalSpace Z] [Nonempty Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {sol : I → Set Z} {s : I} {x : Z}

/- The coordinate transport in TailsAndChart.LocalData is independent of its
operator field. We repeat it without that field, so a physical eigenspace
condition can be used without constructing an auxiliary radial measure. -/
private structure Coordinates (sol : I → Set Z) (s : I) (x : Z)
    (C : H → Cylinder) (path : I → H) (raw : Z → Raw) (a : Marks) where
  space : PhysicalSpace raw
  physical : ∀ i z, z ∈ sol i ↔ physicalSolution (C (path i)) (raw z)
  path_cont : ContinuousAt path s
  param : PathKernels (C ∘ path) s
  separated : ∀ i, MovingPlanes.Separated (C (path i)).G ∧
    MovingPlanes.Separated (rev (C (path i)).G)
  row₁ : Rows (fun y => (normalized a C y).1) (path s,encode a (C ∘ path) raw (s,x))
  row₂ : Rows (fun y => (normalized a C y).2) (path s,encode a (C ∘ path) raw (s,x))
  phase : DominatedPhase (phaseIntegrand a C) (path s,encode a (C ∘ path) raw (s,x))

omit [Nonempty Z] in
private theorem Coordinates.pull [FirstCountableTopology I] [FirstCountableTopology Z]
    {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks}
    (h : Coordinates sol s x C path raw a) (hx : x ∈ sol s) (ha : a = frozen (C (path s))) :
    ContinuousWithinAt (encode a (C ∘ path) raw) (Secant.familyGraph sol) (s,x) := by
  let J := ↥(Secant.familyGraph sol)
  let b : J := ⟨(s,x),hx⟩
  let f : J → I := fun q => q.1.1
  let g : J → Z := fun q => q.1.2
  have hf : ContinuousAt f b := continuous_subtype_val.fst.continuousAt
  have hg : ContinuousAt g b := continuous_subtype_val.snd.continuousAt
  have hk : PathKernels ((C ∘ path) ∘ f) b := by
    obtain ⟨ω,h₁,h₂⟩ := h.param.common
    have ht : Tendsto f (𝓝 b) (𝓝 s) := hf.tendsto
    have hp := h.param.P.tendsto.comp ht
    have hq := h.param.Q.tendsto.comp ht
    refine ⟨fun q => h.param.rates (f q),⟨ω,?_,?_⟩,hp,hq⟩
    · exact LagLimit.comp (u := f) (j := b) h₁ hf
    · exact LagLimit.comp (u := f) (j := b) h₂ hf
  obtain ⟨h₁,h₂⟩ := h.space.approx hg
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show (s,x) ∈ Secant.familyGraph sol from hx)).mpr
  exact inverse_continuous (U := raw ∘ g) hk ha
    (fun j => (h.physical _ _).mp j.2) h₁ h₂

omit [Nonempty Z] in
private theorem Coordinates.tails {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks}
    (h : Coordinates sol s x C path raw a)
    (hx : x ∈ sol s) (ha : Compatible a (C (path s))) :
    ∀ᶠ q in 𝓝[Secant.familyGraph (roots a C path)] (s, encode a (C ∘ path) raw (s,x)),
      let d := C (path q.1)
      let F := forward a d q.2
      F ∈ range raw ∧ q.2.2 = 0 ∧ physicalSolution d F ∧
        Regular d.P F.1 ∧ Regular d.Q F.2 ∧ LogBound F.1 ∧ LogBound F.2 := by
  obtain ⟨hc,hf,hv,hl,hr⟩ := (h.physical s x).mp hx
  obtain ⟨_,kg,kh⟩ := h.param.kernels s
  obtain ⟨hp,hq,hprod⟩ := h.param.rates s
  obtain ⟨δ,hδ,hball⟩ := positive_coordinates kg kh hf hv hl hr hp hq hprod ha hc.1
  let y := encode a (C ∘ path) raw (s,x)
  have ht : Tendsto (fun q : I × Tangent => q.2.1)
      (𝓝[Secant.familyGraph (roots a C path)] (s,y)) (𝓝 y.1) :=
    (continuous_snd.fst.continuousAt.continuousWithinAt).tendsto
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hδ),self_mem_nhdsWithin]
    with q hq' hqroot
  obtain ⟨_,kg',kh'⟩ := h.param.kernels q.1
  obtain ⟨hp',hq'',_⟩ := h.param.rates q.1
  have he : residual a C (path q.1,q.2) = 0 := hqroot
  obtain ⟨sg,sj⟩ := h.separated q.1
  obtain ⟨hξ,hphys,hu₀,hv₀,iu,iv⟩ := positive_root kg' kh' hp' hq'' sg sj hδ
    (hball _ hq') he
  exact ⟨h.space.realizes _ hu₀.diff.continuous hv₀.diff.continuous (hu₀.cocompact hp')
    (hv₀.cocompact hq''),hξ,hphys,hu₀,hv₀,iu,iv⟩

/-- Continuity of the physical branch in the sup norm follows from
the scalar rate limits, L¹ kernel convergence and the exact multiplier kill. -/
private theorem Coordinates.push [FirstCountableTopology I] {C : H → Cylinder} {path : I → H}
    {raw : Z → Raw} {a : Marks}
    (h : Coordinates sol s x C path raw a) (hx : x ∈ sol s) (ha : Compatible a (C (path s)))
    (hb : forward a (C (path s)) (encode a (C ∘ path) raw (s,x)) = raw x) :
    Tendsto (decode a (C ∘ path) raw)
      (𝓝[Secant.familyGraph (roots a C path)] (s, encode a (C ∘ path) raw (s,x))) (𝓝 x) := by
  let d := C ∘ path
  let y := encode a d raw (s,x)
  let l := 𝓝[Secant.familyGraph (roots a C path)] (s,y)
  let f := decode a d raw
  have ht : Tendsto Prod.fst l (𝓝 s) := continuousAt_fst.continuousWithinAt.tendsto
  have hz : Tendsto (fun q : I × Tangent => q.2.1) l (𝓝 y.1) :=
    continuous_snd.fst.continuousAt.continuousWithinAt.tendsto
  have hi (q : I × Tangent) : Integrable (d q.1).G := by
    obtain ⟨_,kg,_⟩ := h.param.kernels q.1
    exact kg.integrable
  obtain ⟨_,kg,kh⟩ := h.param.kernels s
  obtain ⟨hp,hq,_⟩ := h.param.rates s
  obtain ⟨_,g₁,g₂⟩ := h.param.common
  obtain ⟨hl,hr⟩ := forward_uniform (l := l) (p := fun q : I × Tangent => d q.1)
    (d := d s) a (g₂.rate.tendsto.comp ht) (g₁.rate.tendsto.comp ht)
    (h.param.P.tendsto.comp ht) (h.param.Q.tendsto.comp ht) hz kh.rate kg.rate hp hq
    kg.integrable hi (g₁.ordinary.comp ht)
  have hbase : reconstruct a (d s) 0 y.1 = raw x := hb
  rw [hbase] at hl hr
  have he : ∀ᶠ q in l, raw (f q) = reconstruct a (d q.1) 0 q.2.1 := by
    filter_upwards [h.tails hx ha] with q hq
    obtain ⟨hrange,hξ,_⟩ := hq
    have he' : raw (f q) = forward a (d q.1) q.2 :=
      Function.invFun_eq (show ∃ z, raw z = _ from hrange)
    rw [he',forward,hξ]
  refine h.space.uniform x (Filter.map f l) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [eventually_map]
    filter_upwards [he,Metric.tendstoUniformly_iff.mp hl ε hε] with q hq hlim
    rw [hq]
    exact hlim
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [eventually_map]
    filter_upwards [he,Metric.tendstoUniformly_iff.mp hr ε hε] with q hq hlim
    rw [hq]
    exact hlim

variable [CompleteSpace H]

/-- A physical chart, including parameter endpoints, with no IFT, derivative injectivity,
Fredholm, multiplier or local uniqueness premise. -/
private def chart_of_simple [FirstCountableTopology I] [FirstCountableTopology Z] {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks}
    (h : Coordinates sol s x C path raw a)
    (hx : x ∈ sol s) (ha : a = frozen (C (path s))) (hpq : 1 < (C (path s)).P * (C (path s)).Q)
    (hs : SimpleDilation (C (path s)) (raw x)) :
    Secant.Chart sol s x := by
  let y := encode a (C ∘ path) raw (s,x)
  have compat : ∀ᶠ i in 𝓝 s, Compatible a (C (path i)) := by
    rw [ha]
    exact h.param.compatible
  have lift (i : I) (w : Z) (hw : w ∈ sol i) (hcomp : Compatible a (C (path i))) :
      residual a C (path i,encode a (C ∘ path) raw (i,w)) = 0 ∧
      forward a (C (path i)) (encode a (C ∘ path) raw (i,w)) = raw w := by
    obtain ⟨hc,hf,hv,hl,hr⟩ := (h.physical i w).mp hw
    obtain ⟨_,kg,kh⟩ := h.param.kernels i
    obtain ⟨hp,hq,hprod⟩ := h.param.rates i
    obtain ⟨z,hz,_⟩ := physical_lift kg kh hf hv hl hr hp hq hprod hcomp hc.1
    exact centered_lift hc ⟨z,hz⟩
  have ht₀ := h.tails hx compat.self_of_nhds
  have base := lift s x hx compat.self_of_nhds
  have hroot : residual a C (path s,y) = 0 := base.1
  have hi : (linearization a C (path s,y)).IsInvertible := by
    have huvw : Regular (C (path s)).P (raw x).1 ∧ Regular (C (path s)).Q (raw x).2 ∧
        LogBound (raw x).1 ∧ LogBound (raw x).2 := by
      rw [← base.2]
      exact ((eventually_nhdsWithin_iff.mp ht₀).self_of_nhds hroot).2.2.2
    obtain ⟨hu,hw,bu,bw⟩ := huvw
    obtain ⟨hc,hf,hv,hl,hr⟩ := (h.physical s x).mp hx
    obtain ⟨_,kg,kh⟩ := h.param.kernels s
    obtain ⟨hp,hq,_⟩ := h.param.rates s
    obtain ⟨δ,hδ,hb⟩ := positive_coordinates kg kh hf hv hl hr hp hq hpq
      compat.self_of_nhds hc.1
    exact simple_inverse (a := a) (C := C) (r := path s) kg kh hp hq hδ hb
      hroot base.2 hu hw bu bw hc.1 h.row₁ h.row₂ h.phase hs
  let c : Secant.Chart (roots a C path) s y :=
    Scout3.chartOfImplicit h.path_cont (residual_smooth h.row₁ h.row₂ h.phase)
      one_ne_zero hi (Eventually.of_forall fun q => by rw [hroot]; rfl)
  have hleft : Function.LeftInverse (Function.invFun raw) raw := Function.leftInverse_invFun h.space.inj
  refine transportChart c (decode a (C ∘ path) raw) (encode a (C ∘ path) raw)
    ?_ (h.push hx compat.self_of_nhds base.2) (h.pull hx ha).tendsto ?_ ?_
  · exact (congrArg (Function.invFun raw) base.2).trans (hleft x)
  · filter_upwards [ht₀] with q ht
    obtain ⟨hf,_,hphys,_⟩ := ht
    apply (h.physical _ _).mpr
    have he : raw (decode a (C ∘ path) raw q) = forward a (C (path q.1)) q.2 :=
      Function.invFun_eq (show ∃ z, raw z = _ from hf)
    rw [he]
    exact hphys
  · have ht : Tendsto Prod.fst (𝓝[Secant.familyGraph sol] (s,x)) (𝓝 s) :=
      continuousAt_fst.continuousWithinAt.tendsto
    filter_upwards [ht.eventually compat,self_mem_nhdsWithin] with q ht' hq
    have hq' := lift q.1 q.2 hq ht'
    exact ⟨hq'.1, (congrArg (Function.invFun raw) hq'.2).trans (hleft q.2)⟩

end Transport

section SpectralChart
open TailsAndChart
open SecantSpectrum (standardPole)
variable {n : ℕ} {e : Global.Space n} {l β γ : ℝ}

/-- Continuation at a simple physical eigenmode, also for P < 1 or Q < 1.
The only spectral test is on the two homogeneous convolution equations at i. -/
def chart_of_simple_dilation {C : ℝ → Cylinder} {path : Global.Segment → ℝ}
    (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n) (hc : Continuous path)
    (hA : ∀ j, 0 < (C (path j)).A) (hB : ∀ j, 0 < (C (path j)).B)
    (hr : ∀ j, 0 < (C (path j)).P ∧ 0 < (C (path j)).Q ∧
      1 < (C (path j)).P * (C (path j)).Q)
    (hG : ∀ j z, z ≠ 0 → (C (path j)).G z =
      MovingPlanes.sphericalLag l (C (path j)).A (C (path j)).B e z)
    (i : Global.Segment)
    (ha : ContDiffAt ℝ 1 (fun t => (C t).A) (path i))
    (hb : ContDiffAt ℝ 1 (fun t => (C t).B) (path i))
    (hp : ContDiffAt ℝ 1 (fun t => (C t).P) (path i))
    (hq : ContDiffAt ℝ 1 (fun t => (C t).Q) (path i))
    (hs : ∀ᶠ t in 𝓝 (path i), (C t).A + (C t).B = l)
    (hg : ∀ᶠ t in 𝓝 (path i), ∀ z, z ≠ 0 → (C t).G z =
      MovingPlanes.sphericalLag l (C t).A (C t).B e z)
    (x : Fields) (hx : x ∈ fiber (C (path i))) (hd : SimpleDilation (C (path i)) (fields x)) :
    Secant.Chart (fun j => fiber (C (path j))) i x := by
  have hk : PathKernels (C ∘ path) i :=
    subcritical_path (l := fun _ => l) i hA hB hr
      (ha.continuousAt.comp (f := path) hc.continuousAt)
      (hb.continuousAt.comp (f := path) hc.continuousAt)
      (hp.continuousAt.comp (f := path) hc.continuousAt)
      (hq.continuousAt.comp (f := path) hc.continuousAt)
      (fun _ => hl) (fun _ => hn) continuous_const he hG
  let est := of_path he hl hn ha hb hp hq (hA i) (hB i)
    (hr i).1 (hr i).2.1 (hr i).2.2 hs hg hx
  let d : Coordinates (fun j => fiber (C (path j))) i x C path fields (frozen (C (path i))) :=
    ⟨fields_space,fun _ _ => Iff.rfl,hc.continuousAt,hk,
      fun j => spherical_separated he hl (hA j) (hB j) (hG j),est.first,est.second,est.phase⟩
  exact chart_of_simple d hx rfl (hr i).2.2 hd

/-- Intrinsic spectral-locus chart on the full open line of exponents. -/
def line_at_simple_dilation {path : Global.Segment → ℝ}
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n:ℝ)) (ht : ∀ j, 0 < path j ∧ path j < l)
    (i : Global.Segment) (x : Fields) (hx : x ∈ fiber (line (standardPole n) l β γ (path i)))
    (hd : SimpleDilation (line (standardPole n) l β γ (path i)) (fields x)) :
    Secant.Chart (fun j => fiber (line (standardPole n) l β γ (path j))) i x := by
  let C := line (standardPole n) l β γ
  obtain ⟨hk,hsep⟩ := path_kernels hc hβ hγ hn ht i
  let est := line_estimates hβ hγ hn (ht i).1 (ht i).2 hx
  let d : Coordinates (fun j => fiber (C (path j))) i x C path fields (frozen (C (path i))) :=
    ⟨fields_space,fun _ _ => Iff.rfl,hc.continuousAt,hk,hsep,est.first,est.second,est.phase⟩
  exact chart_of_simple d hx rfl (hk.rates i).2.2 hd

end SpectralChart

/-! ## A two-sided segment through prescribed critical exponents -/

section Through
open TailsAndChart
open SecantSpectrum (standardPole)
variable {n : ℕ}

/-- The distinguished interior point on the continuation segment. -/
def middle : Global.Segment := ⟨1/2,by constructor <;> norm_num⟩

/-- Affine in the two cylinder rates, with slope min(A,B) > 0. -/
def through (E : Global.Exponents n) (s : Global.Segment) : ℝ :=
  E.a-E.β + (s.val-1/2) * min (E.a-E.β) (E.b-E.γ)

theorem through_interval (E : Global.Exponents n) :
    Continuous (through E) ∧ StrictMono (through E) ∧
    ∀ s, 0 < through E s ∧ through E s < (n:ℝ)-E.α := by
  have ha : 0 < E.a-E.β := (Riesz.steinWeiss E.admissible).A_pos
  have hb : 0 < E.b-E.γ := (Riesz.steinWeiss E.admissible).B_pos
  have he : E.a-E.β+(E.b-E.γ) = (n:ℝ)-E.α := (Riesz.steinWeiss E.admissible).sumAB
  have hp := lt_min ha hb
  refine ⟨by unfold through; fun_prop,fun i j h => ?_,fun s => ?_⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right
      (show i.val < j.val from h) _) hp) _
  · unfold through
    have lo := mul_le_mul_of_nonneg_right s.property.1 hp.le
    have hi := mul_le_mul_of_nonneg_right s.property.2 hp.le
    constructor
    · linarith [min_le_left (E.a-E.β) (E.b-E.γ)]
    · linarith [min_le_right (E.a-E.β) (E.b-E.γ)]

/-- Physical solution set along the two-sided segment, including its endpoints. -/
def family (E : Global.Exponents n) (s : Global.Segment) : Set Fields :=
  fiber (line (standardPole n) ((n:ℝ)-E.α) E.β E.γ (through E s))

theorem middle_model (E : Global.Exponents n) :
    line (standardPole n) ((n:ℝ)-E.α) E.β E.γ (through E middle) = model E := by
  have he : E.a-E.β+(E.b-E.γ) = (n:ℝ)-E.α := (Riesz.steinWeiss E.admissible).sumAB
  have h : through E middle = E.a-E.β := by simp [middle,through]
  have hn : (n:ℝ) ≠ 0 := (E.admissible.order.trans E.admissible.subdim).ne'
  unfold line
  rw [h,show (n:ℝ)-E.α-(E.a-E.β) = E.b-E.γ by linarith,sub_add_cancel,sub_add_cancel]
  have hp : (n:ℝ) / E.a - 1 = E.P := by
    rw [Global.Exponents.a,div_div_cancel₀ hn,add_sub_cancel_right]
  have hq : (n:ℝ) / E.b - 1 = E.Q := by
    rw [Global.Exponents.b,div_div_cancel₀ hn,add_sub_cancel_right]
  rw [hp,hq]
  rfl

/-- Ambient estimates along the critical line through E, for any regular
positive fixed point. No choice of median is needed. -/
def regular_at_exponents (E : Global.Exponents n) {Z : Raw}
    (hu : Regular E.P Z.1) (hv : Regular E.Q Z.2) (hz : Z = T (model E) 0 Z) :
    TailsAndChart.ChartEstimates (line (standardPole n) ((n:ℝ)-E.α) E.β E.γ)
      (through E middle) Z := by
  have ht := (through_interval E).2.2 middle
  have he := SecantSpectrum.standardPole_unit (n := n) (by exact_mod_cast E.admissible.dim)
  have hβ := E.admissible.left
  have hγ := E.admissible.right
  obtain ⟨ha,hb,hp,hq⟩ := line_smooth (standardPole n) hβ hγ ht.1 ht.2
  obtain ⟨hP,hQ,hPQ⟩ := line_rates hβ hγ (n := n)
    (by linarith [E.admissible.strict]) ht.1 ht.2
  refine of_regular he (sub_pos.mpr E.admissible.subdim) (sub_lt_self _ E.admissible.order)
    (ha.of_le (by simp)) (hb.of_le (by simp)) (hp.of_le (by simp)) (hq.of_le (by simp))
    ht.1 (sub_pos.mpr ht.2) hP hQ hPQ
    (Eventually.of_forall fun _ => add_sub_cancel _ _) (Eventually.of_forall fun _ _ _ => rfl)
    ?_ ?_ ?_
  · rw [middle_model]; exact hu
  · rw [middle_model]; exact hv
  · rw [middle_model]; exact hz

/-- The caller supplies a critical point and a physical solution. The segment
and its admissibility, the two scalar rows, the phase, the diagonal and both
spectral values are constructed internally. -/
def at_exponents (E : Global.Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) (x : Fields) (hx : x ∈ fiber (model E)) :
    Secant.Chart (family E) middle x := by
  obtain ⟨hc,_,ht⟩ := through_interval E
  have he := middle_model E
  have ht' := ht middle
  refine unconditional_at hc E.admissible.left E.admissible.right
    (by linarith [E.admissible.strict]) (by linarith) ht middle ?_ ?_ x (by rw [he]; exact hx)
  · change 1 ≤ (model E).P at hp
    rw [← he] at hp
    change 1 ≤ (n:ℝ) / (through E middle + E.β) - 1 at hp
    rw [le_sub_iff_add_le, le_div_iff₀ (add_pos_of_pos_of_nonneg ht'.1 E.admissible.left)] at hp
    linarith
  · change 1 ≤ (model E).Q at hq
    rw [← he] at hq
    change 1 ≤ (n:ℝ) / ((n:ℝ)-E.α-through E middle + E.γ) - 1 at hq
    rw [le_sub_iff_add_le, le_div_iff₀ (add_pos_of_pos_of_nonneg
      (sub_pos.mpr ht'.2) E.admissible.right)] at hq
    linarith

/-- At all positive powers the same construction applies at a simple mode. -/
def at_simple_exponents (E : Global.Exponents n) (x : Fields) (hx : x ∈ fiber (model E))
    (hd : SimpleDilation (model E) (fields x)) : Secant.Chart (family E) middle x := by
  obtain ⟨hc,_,ht⟩ := through_interval E
  exact line_at_simple_dilation hc E.admissible.left E.admissible.right
    (by linarith [E.admissible.strict]) ht middle x
    (by rw [middle_model]; exact hx) (by rw [middle_model]; exact hd)

end Through

end HlsLean.ChartEstimates

/-! ## Dependency audit -/

#print axioms HlsLean.ChartEstimates.line
#print axioms HlsLean.ChartEstimates.Ambient
#print axioms HlsLean.ChartEstimates.Fam
#print axioms HlsLean.ChartEstimates.Dual
#print axioms HlsLean.ChartEstimates.D
#print axioms HlsLean.ChartEstimates.jet
#print axioms HlsLean.ChartEstimates.Smooth
#print axioms HlsLean.ChartEstimates.Smooth.diff
#print axioms HlsLean.ChartEstimates.Smooth.mul
#print axioms HlsLean.ChartEstimates.dsmul
#print axioms HlsLean.ChartEstimates.dadd
#print axioms HlsLean.ChartEstimates.jet_mul
#print axioms HlsLean.ChartEstimates.jet_pos
#print axioms HlsLean.ChartEstimates.slope
#print axioms HlsLean.ChartEstimates.slope_cases
#print axioms HlsLean.ChartEstimates.slope_add
#print axioms HlsLean.ChartEstimates.slope_bound
#print axioms HlsLean.ChartEstimates.slope_abs
#print axioms HlsLean.ChartEstimates.slope_tri
#print axioms HlsLean.ChartEstimates.Rate
#print axioms HlsLean.ChartEstimates.LogRate
#print axioms HlsLean.ChartEstimates.Rate.mul
#print axioms HlsLean.ChartEstimates.Rate.log
#print axioms HlsLean.ChartEstimates.LogRate.exponential
#print axioms HlsLean.ChartEstimates.Rate.congr
#print axioms HlsLean.ChartEstimates.small_linear
#print axioms HlsLean.ChartEstimates.param_bound
#print axioms HlsLean.ChartEstimates.LogRate.scale
#print axioms HlsLean.ChartEstimates.Rate.pow
#print axioms HlsLean.ChartEstimates.fixedLog
#print axioms HlsLean.ChartEstimates.rate_weight
#print axioms HlsLean.ChartEstimates.rate_factor
#print axioms HlsLean.ChartEstimates.rate_coord
#print axioms HlsLean.ChartEstimates.decay_int
#print axioms HlsLean.ChartEstimates.Rate.decay
#print axioms HlsLean.ChartEstimates.jet_val
#print axioms HlsLean.ChartEstimates.jet_der
#print axioms HlsLean.ChartEstimates.dir_meas
#print axioms HlsLean.ChartEstimates.dominated
#print axioms HlsLean.ChartEstimates.integral_jet
#print axioms HlsLean.ChartEstimates.phaseData
#print axioms HlsLean.ChartEstimates.Angular
#print axioms HlsLean.ChartEstimates.Angular.meas
#print axioms HlsLean.ChartEstimates.Angular.int
#print axioms HlsLean.ChartEstimates.cut
#print axioms HlsLean.ChartEstimates.cut_cont
#print axioms HlsLean.ChartEstimates.cut_bds
#print axioms HlsLean.ChartEstimates.cut_left
#print axioms HlsLean.ChartEstimates.cut_right
#print axioms HlsLean.ChartEstimates.part
#print axioms HlsLean.ChartEstimates.shift_smooth
#print axioms HlsLean.ChartEstimates.slope_mono
#print axioms HlsLean.ChartEstimates.conv_exp
#print axioms HlsLean.ChartEstimates.part_upper
#print axioms HlsLean.ChartEstimates.Rate.bdd
#print axioms HlsLean.ChartEstimates.Rate.int
#print axioms HlsLean.ChartEstimates.part_int
#print axioms HlsLean.ChartEstimates.part_nn
#print axioms HlsLean.ChartEstimates.part_lower
#print axioms HlsLean.ChartEstimates.cover
#print axioms HlsLean.ChartEstimates.jet_add
#print axioms HlsLean.ChartEstimates.put_back
#print axioms HlsLean.ChartEstimates.rate_reconstruct
#print axioms HlsLean.ChartEstimates.Matrix
#print axioms HlsLean.ChartEstimates.translate_L1
#print axioms HlsLean.ChartEstimates.atEnds
#print axioms HlsLean.ChartEstimates.ends_cont
#print axioms HlsLean.ChartEstimates.extH
#print axioms HlsLean.ChartEstimates.angular_matrix
#print axioms HlsLean.ChartEstimates.Matrix.mul
#print axioms HlsLean.ChartEstimates.pen
#print axioms HlsLean.ChartEstimates.exponent
#print axioms HlsLean.ChartEstimates.mask
#print axioms HlsLean.ChartEstimates.mask_bound
#print axioms HlsLean.ChartEstimates.fullMask
#print axioms HlsLean.ChartEstimates.mask_cont
#print axioms HlsLean.ChartEstimates.mask_ext
#print axioms HlsLean.ChartEstimates.rowK
#print axioms HlsLean.ChartEstimates.row_matrix
#print axioms HlsLean.ChartEstimates.Extended
#print axioms HlsLean.ChartEstimates.differential
#print axioms HlsLean.ChartEstimates.Good
#print axioms HlsLean.ChartEstimates.op
#print axioms HlsLean.ChartEstimates.int_smooth
#print axioms HlsLean.ChartEstimates.op_diff_bound
#print axioms HlsLean.ChartEstimates.joint
#print axioms HlsLean.ChartEstimates.op_good
#print axioms HlsLean.ChartEstimates.Good.mul
#print axioms HlsLean.ChartEstimates.logistic
#print axioms HlsLean.ChartEstimates.logistic_cont
#print axioms HlsLean.ChartEstimates.factor_good
#print axioms HlsLean.ChartEstimates.Good.space
#print axioms HlsLean.ChartEstimates.closed_rows
#print axioms HlsLean.ChartEstimates.Lift
#print axioms HlsLean.ChartEstimates.Lift.congr
#print axioms HlsLean.ChartEstimates.Lift.factor
#print axioms HlsLean.ChartEstimates.remain
#print axioms HlsLean.ChartEstimates.tilt_eq
#print axioms HlsLean.ChartEstimates.exp_cancel
#print axioms HlsLean.ChartEstimates.kernel_cancel
#print axioms HlsLean.ChartEstimates.lift_remain
#print axioms HlsLean.ChartEstimates.marked
#print axioms HlsLean.ChartEstimates.marked_false
#print axioms HlsLean.ChartEstimates.split_conv
#print axioms HlsLean.ChartEstimates.reconstruct_marked
#print axioms HlsLean.ChartEstimates.lift_reduced
#print axioms HlsLean.ChartEstimates.return_rate
#print axioms HlsLean.ChartEstimates.proj₁
#print axioms HlsLean.ChartEstimates.proj₂
#print axioms HlsLean.ChartEstimates.two_rows
#print axioms HlsLean.ChartEstimates.ang
#print axioms HlsLean.ChartEstimates.ang_good
#print axioms HlsLean.ChartEstimates.input_rates
#print axioms HlsLean.ChartEstimates.ambient
#print axioms HlsLean.ChartEstimates.angles
#print axioms HlsLean.ChartEstimates.of_solution
#print axioms HlsLean.ChartEstimates.of_regular
#print axioms HlsLean.ChartEstimates.of_path
#print axioms HlsLean.ChartEstimates.valid_ne
#print axioms HlsLean.ChartEstimates.ae_valid
#print axioms HlsLean.ChartEstimates.bad_measurable
#print axioms HlsLean.ChartEstimates.defect_measurable
#print axioms HlsLean.ChartEstimates.defect_eq
#print axioms HlsLean.ChartEstimates.defect_range
#print axioms HlsLean.ChartEstimates.RadialDecay
#print axioms HlsLean.ChartEstimates.no_second_plane
#print axioms HlsLean.ChartEstimates.strict_unweighted
#print axioms HlsLean.ChartEstimates.defect_mem
#print axioms HlsLean.ChartEstimates.weak_of_zero
#print axioms HlsLean.ChartEstimates.small_unweighted
#print axioms HlsLean.ChartEstimates.negative_planes
#print axioms HlsLean.ChartEstimates.finite_energyMeasure
#print axioms HlsLean.ChartEstimates.radial_order
#print axioms HlsLean.ChartEstimates.physical_cylinder
#print axioms HlsLean.ChartEstimates.reverse_row
#print axioms HlsLean.ChartEstimates.physical_rows
#print axioms HlsLean.ChartEstimates.row_on_space
#print axioms HlsLean.ChartEstimates.unrolled
#print axioms HlsLean.ChartEstimates.unweighted_chart_fiber
#print axioms HlsLean.ChartEstimates.standard_fiber
#print axioms HlsLean.ChartEstimates.model
#print axioms HlsLean.ChartEstimates.lag_eq
#print axioms HlsLean.ChartEstimates.transfer_fiber
#print axioms HlsLean.ChartEstimates.diagonal
#print axioms HlsLean.ChartEstimates.halfLine_of_models
#print axioms HlsLean.ChartEstimates.conjugate_rate
#print axioms HlsLean.ChartEstimates.line_critical
#print axioms HlsLean.ChartEstimates.line_smooth
#print axioms HlsLean.ChartEstimates.line_rates
#print axioms HlsLean.ChartEstimates.line_estimates
#print axioms HlsLean.ChartEstimates.unconditional_halfLine
#print axioms HlsLean.ChartEstimates.path_kernels
#print axioms HlsLean.ChartEstimates.unconditional_at
#print axioms HlsLean.ChartEstimates.SimpleDilation
#print axioms HlsLean.ChartEstimates.logScore
#print axioms HlsLean.ChartEstimates.scale_row
#print axioms HlsLean.ChartEstimates.dual_conv
#print axioms HlsLean.ChartEstimates.weighted_score
#print axioms HlsLean.ChartEstimates.moment
#print axioms HlsLean.ChartEstimates.paired_row
#print axioms HlsLean.ChartEstimates.kill_forcing
#print axioms HlsLean.ChartEstimates.phase_pairing
#print axioms HlsLean.ChartEstimates.compact_inverse
#print axioms HlsLean.ChartEstimates.simple_inverse
#print axioms HlsLean.ChartEstimates.Coordinates
#print axioms HlsLean.ChartEstimates.Coordinates.pull
#print axioms HlsLean.ChartEstimates.Coordinates.tails
#print axioms HlsLean.ChartEstimates.Coordinates.push
#print axioms HlsLean.ChartEstimates.chart_of_simple
#print axioms HlsLean.ChartEstimates.chart_of_simple_dilation
#print axioms HlsLean.ChartEstimates.line_at_simple_dilation
#print axioms HlsLean.ChartEstimates.middle
#print axioms HlsLean.ChartEstimates.through
#print axioms HlsLean.ChartEstimates.through_interval
#print axioms HlsLean.ChartEstimates.family
#print axioms HlsLean.ChartEstimates.middle_model
#print axioms HlsLean.ChartEstimates.regular_at_exponents
#print axioms HlsLean.ChartEstimates.at_exponents
#print axioms HlsLean.ChartEstimates.at_simple_exponents

