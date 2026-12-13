import HlsLean.Foundations.SmoothAnalyticHessian
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Batteries.Tactic.OpenPrivate
import Lean.Util.CollectAxioms

/-!
# The median chart in the four Stein–Weiss coordinates

We work at a normalized optimizer. In particular no hypothesis on the
Morse index of other positive solutions is needed for the vertical inverse.
The auxiliary cylinder is defined on the entire ambient vector space.
Admissibility is required only where an optimizer is being identified.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ZeroAtInfty BoundedContinuousFunction

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart
open private simple_inverse from HlsLean.Foundations.ChartEstimates

variable {n : ℕ}

def left (n : ℕ) (y : Param) : ℝ := n * (1 - y.1) - y.2.2.1

def right (n : ℕ) (y : Param) : ℝ := n * (1 - y.2.1) - y.2.2.2

def dual (t : ℝ) := t / (1-t)

/-- All four parameters move, including the angular exponent. -/
def system (n : ℕ) (y : Param) : Cylinder where
  A := left n y
  B := right n y
  P := dual y.1
  Q := dual y.2.1
  G := MovingPlanes.sphericalLag ((n:ℝ) - order n y) (left n y) (right n y)
    (SecantSpectrum.standardPole n)

theorem left_add_right (n : ℕ) (y : Param) :
    left n y + right n y = (n:ℝ) - order n y := by
  unfold left right order
  ring

theorem dual_inv {p : ℝ} (hp : 1 < p) : dual (1/p) = 1/(p-1) := by
  have hp' := zero_lt_one.trans hp
  have ht := sub_pos.mpr ((div_lt_one hp').mpr hp)
  unfold dual
  rw [div_eq_div_iff ht.ne' (sub_pos.mpr hp).ne']
  field_simp

theorem system_coord (e : BareExponents n) :
    system n (coord e) = cylOfExponents e.toGlobal := by
  have hl : left n (coord e) = e.a-e.β := by rw [e.a_eq]; rfl
  have hr : right n (coord e) = e.b-e.γ := by rw [e.b_eq]; rfl
  have hp : dual (coord e).1 = e.P := dual_inv e.hp
  have hq : dual (coord e).2.1 = e.Q := dual_inv e.hq
  rw [system,hl,hr,hp,hq,order_coord]
  rfl

theorem rates_analytic (e : BareExponents n) :
    AnalyticAt ℝ (left n) (coord e) ∧ AnalyticAt ℝ (right n) (coord e) ∧
    AnalyticAt ℝ (fun y => (system n y).P) (coord e) ∧
    AnalyticAt ℝ (fun y => (system n y).Q) (coord e) ∧
    AnalyticAt ℝ (order n) (coord e) := by
  let z := coord e
  have a := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).analyticAt z
  have b := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).analyticAt z
  have c := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt _).comp b
  have d := ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).analyticAt _).comp b
  have u := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp d
  have v := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp d
  refine ⟨(analyticAt_const.mul (analyticAt_const.sub a)).sub u,
    (analyticAt_const.mul (analyticAt_const.sub c)).sub v, ?_, ?_,
    ((analyticAt_const.mul ((a.add c).sub analyticAt_const)).add u).add v⟩
  · exact a.div (analyticAt_const.sub a) (sub_pos.mpr ((div_lt_one e.p_pos).mpr e.hp)).ne'
  · exact c.div (analyticAt_const.sub c) (sub_pos.mpr ((div_lt_one e.q_pos).mpr e.hq)).ne'

/-! ## The actual centered optimizer -/

def Optimal (e : BareExponents n) (x : Fields) : Prop :=
  x ∈ fiber (cylOfExponents e.toGlobal) ∧
  e.toGlobal.extremal (optimizerOfFields e.toGlobal x)

theorem optimal_unique (e : BareExponents n) : ∃! x, Optimal e x := by
  obtain ⟨x,hx,he⟩ := exists_extremal_fiber e.toGlobal
  refine ⟨x,⟨hx,he⟩,fun y hy => ?_⟩
  rcases le_total e.α 2 with ho|ho
  · let E := e.toGlobal
    obtain ⟨z,_,hz,_⟩ := (unconditional_global_hls_uniqueness E ho 1).2
    change {u ∈ fiber (pathCylinder E (1 : Segment).1) |
      (pathExponents E 1).extremal (optimizerOfFields (pathExponents E 1) u)} = {z} at hz
    rw [← cylOfExponents_pathExponents, pathExponents_one] at hz
    have h (u : Fields) (hu : Optimal e u) : u = z := mem_singleton_iff.mp (hz ▸
      (show u ∈ {w ∈ fiber (cylOfExponents E) | E.extremal (optimizerOfFields E w)} from hu))
    exact (h y hy).trans (h x ⟨hx,he⟩).symm
  · exact (HighOrderGlobal.fiber_unique e.toGlobal ho).unique hy.1 hx

def profile (e : BareExponents n) : Fields := (optimal_unique e).choose

theorem optimal (e : BareExponents n) : Optimal e (profile e) :=
  (optimal_unique e).choose_spec.1

theorem profile_unique (e : BareExponents n) {x : Fields} (h : Optimal e x) :
    x = profile e := (optimal_unique e).choose_spec.2 x h

theorem median_balance (e : BareExponents n) :
    (∫ t in Iio (0:ℝ), (profile e).1 t ^ (e.P + 1)) =
      ∫ t in Ioi (0:ℝ), (profile e).1 t ^ (e.P + 1) := by
  have hi : Integrable (fun t => (profile e).1 t ^ (e.P + 1)) :=
    (fiber_regular_and_energy e.toGlobal (optimal e).1).2.2.2.2.1
  have h : MorseCompactness.medianIntegral
      (fun t => (profile e).1 t ^ (e.P + 1)) 0 = 0 := by
    simpa only [MorseCompactness.medianIntegral,sub_zero,median,power] using!
      (optimal e).1.1.2
  rw [MorseCompactness.medianIntegral_eq hi] at h
  exact (sub_eq_zero.mp h).symm

def area (n : ℕ) := (volume : Measure (Space n)).toSphere.real univ

def energy (n : ℕ) (p : Cylinder) (u : Raw) :=
  area n * (∫ t, u.1 t ^ (p.P+1))

theorem profile_energy (e : BareExponents n) :
    let M := energy n (cylOfExponents e.toGlobal) (fields (profile e))
    0 < M ∧ (sharpSWConstant e).toReal = M ^ (1 - 1/e.p - 1/e.q) := by
  intro M
  obtain ⟨hM,hpos,_,_,_,hpair,_⟩ := optimizerOfFields_props e.toGlobal (optimal e).1
  rw [BareBridge.sharpSWConstant_eq_global_sharp]
  change 0 < M ∧ LiebExistence.sharpConst e.toGlobal = _
  rw [← SmoothDependence.optimizer_value (optimal e).2, hpair, hM]
  exact ⟨hpos.trans_eq hM,rfl⟩

theorem profile_physical (e : BareExponents n) :
    let U := physicalPairOfFields e.toGlobal (profile e)
    let F := optimizerOfFields e.toGlobal (profile e)
    IsBarePotentialSystem e U.1 U.2 ∧ IsBareExtremal e F.1 F.2 ∧
      IsCenteredNormalization e U.1 U.2 F.1 F.2 := by
  intro U F
  refine ⟨(isBarePotentialSystem_iff_global_solves e _ _).mpr
    (solves_of_fiber _ (optimal e).1).1,
    (BareBridge.isBareExtremal_iff_global_extremal e _ _).mpr (optimal e).2,?_⟩
  have h := BareBridge.fields_normalized e.toGlobal (profile e)
  simpa only [BareExponents.toBare_toGlobal] using h

/-! ## Vertical derivative

The low-order argument only uses the second variation at an optimizer.
In particular the low-order classification for arbitrary positive solutions
with both powers above one is unnecessary.
-/

theorem profile_simple (e : BareExponents n) :
    ChartEstimates.SimpleDilation (cylOfExponents e.toGlobal) (fields (profile e)) := by
  rcases le_total e.α 2 with ho|ho
  · let E := e.toGlobal
    have hx := (optimal e).1
    let D := SublinearChart.sublinear_radialData E ho hx
    let hD := SublinearChart.sublinear_radialLaw E ho hx
    have hv := extremal_fiber_second_variation E hx (optimal e).2 D hD rfl
    have hs := fiber_dilation_eigen E hx D hD rfl
    have hm := MorseCompactness.extremizer_morse_exact D e.P_pos e.Q_pos e.PQ_gt_one hv hs
    exact SublinearChart.sublinear_dilation_simple E ho hx hm.1
  · exact HighOrderGlobal.fiber_simple e ho (optimal e).1

def marks (e : BareExponents n) := frozen (cylOfExponents e.toGlobal)

def point (e : BareExponents n) := inverseCoord (marks e)
  (cylOfExponents e.toGlobal) (fields (profile e))

def equation (e : BareExponents n) := residual (marks e) (system n)

def center (e : BareExponents n) : Param × Tangent := (coord e,point e)

theorem lift_at (e : BareExponents n) {a : Marks}
    (hc : Compatible a (cylOfExponents e.toGlobal)) :
    let p := cylOfExponents e.toGlobal
    let q := inverseCoord a p (fields (profile e))
    residual a (fun _ : ℝ => p) (0,q) = 0 ∧ forward a p q = fields (profile e) := by
  intro p q
  obtain ⟨k,j⟩ := cylOfExponents_kernels e.toGlobal
  obtain ⟨h,hf,hv,hl,hr⟩ := (optimal e).1
  obtain ⟨z,hz,_⟩ := physical_lift k j hf hv hl hr e.P_pos e.Q_pos e.PQ_gt_one hc h.1
  exact centered_lift (C := fun _ : ℝ => p) (r := 0) (a := a) h ⟨z,hz⟩

theorem compatible (e : BareExponents n) :
    Compatible (marks e) (cylOfExponents e.toGlobal) :=
  compatible_frozen e.A_pos e.B_pos e.P_pos e.PQ_gt_one

theorem base_positive (e : BareExponents n) :
    ∃ δ > 0, ∀ w ∈ Metric.ball (point e).1 δ, ∀ t, δ < w.1 t ∧ δ < w.2 t := by
  obtain ⟨k,j⟩ := cylOfExponents_kernels e.toGlobal
  obtain ⟨h,hf,hv,hl,hr⟩ := (optimal e).1
  exact positive_coordinates k j hf hv hl hr e.P_pos e.Q_pos e.PQ_gt_one (compatible e) h.1

def vertical (e : BareExponents n) (z : Tangent) :=
  residual (marks e) (fun _ : ℝ => cylOfExponents e.toGlobal) (0,z)

theorem vertical_eq (e : BareExponents n) (z : Tangent) :
    equation e (coord e,z) = vertical e z := by
  unfold equation vertical TailsAndChart.residual normalized phaseIntegrand
  simp only [system_coord]

theorem equation_zero (e : BareExponents n) : equation e (center e) = 0 :=
  (vertical_eq e (point e)).trans (lift_at e (compatible e)).1

theorem vertical_inverse (e : BareExponents n) :
    ContDiffAt ℝ 1 (vertical e) (point e) ∧
    (fderiv ℝ (vertical e) (point e)).IsInvertible := by
  let p := cylOfExponents e.toGlobal
  let C : ℝ → Cylinder := fun _ => p
  let est : TailsAndChart.ChartEstimates C 0 (fields (profile e)) :=
    ChartEstimates.of_path (C := C) (r := 0) (SecantSpectrum.standardPole_unit e.hn)
      e.lam_pos (sub_lt_self _ e.hα_pos) contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_const e.A_pos e.B_pos e.P_pos e.Q_pos e.PQ_gt_one
      (.of_forall fun _ => (Riesz.steinWeiss e.toGlobal.admissible).sumAB)
      (.of_forall fun _ _ _ => rfl) (optimal e).1
  have hd : ContDiffAt ℝ 1 (residual (marks e) C) (0,point e) :=
    residual_smooth est.first est.second est.phase
  obtain ⟨k,j⟩ := cylOfExponents_kernels e.toGlobal
  obtain ⟨hu,hv,bu,bv,_⟩ := fiber_regular_and_energy _ (optimal e).1
  obtain ⟨δ,hδ,hb⟩ := base_positive e
  obtain ⟨hz,hrec⟩ := lift_at e (compatible e)
  have hi : (linearization (marks e) C (0,point e)).IsInvertible :=
    simple_inverse (C := C) (a := marks e) (r := 0) (Z := fields (profile e))
      k j e.P_pos e.Q_pos hδ hb hz hrec hu hv bu bv (optimal e).1.1.1
      est.first est.second est.phase (profile_simple e)
  have hvd : HasFDerivAt (vertical e) (linearization (marks e) C (0,point e)) (point e) :=
    hd.differentiableAt_one.hasFDerivAt.comp (point e) (hasFDerivAt_prodMk_right 0 (point e))
  exact ⟨hd.comp (f := fun z => (0,z)) (point e) (contDiffAt_const.prodMk contDiffAt_id),
    hvd.fderiv.symm ▸ hi⟩

theorem partial_inverse (e : BareExponents n)
    (h : DifferentiableAt ℝ (equation e) (center e)) :
    (fderiv ℝ (equation e) (center e) ∘L .inr ℝ Param Tangent).IsInvertible := by
  have hv := h.hasFDerivAt.comp (point e) (hasFDerivAt_prodMk_right (coord e) (point e))
  have he : equation e ∘ (fun z => (coord e,z)) = vertical e := funext (vertical_eq e)
  rw [he] at hv
  rw [← hv.fderiv]
  exact (vertical_inverse e).2

/-- One IFT works for both smoothness and real analyticity (k = ω). -/
theorem implicit_chart (e : BareExponents n) {k : ℕ∞ω} (hk : k ≠ 0)
    (h : ContDiffAt ℝ k (equation e) (center e)) :
    ∃ g : Param → Tangent, g (coord e) = point e ∧ ContDiffAt ℝ k g (coord e) ∧
      (∀ᶠ y in 𝓝 (coord e), equation e (y,g y) = 0) ∧
      ∀ᶠ z in 𝓝 (center e), equation e z = 0 ↔ g z.1 = z.2 := by
  have hi := partial_inverse e (h.differentiableAt hk)
  refine ⟨h.implicitFunction hk hi, h.implicitFunction_apply_self hk hi,
    h.contDiffAt_implicitFunction hk hi, ?_, ?_⟩
  · exact (h.eventually_apply_implicitFunction hk hi).mono fun _ he => he.trans (equation_zero e)
  · simpa only [equation_zero] using h.eventually_apply_eq_iff_implicitFunction hk hi


/-! ## Compactness with moving powers and moving order

Densities have a common exponent one even when the underlying physical
inputs have different exponents. The median removes the dilation ambiguity
in their compactness theorem.
-/

open SmoothDependence LiebExistence
open private medianPair value same_orbit density_exists positive_inputs power_input
  extremal_of_value radial_input compact_densities l1_of_logs
  from HlsLean.Foundations.SmoothAnalyticHessian

def total (e : BareExponents n) := energy n (cylOfExponents e.toGlobal) (fields (profile e))

theorem total_pos (e : BareExponents n) : 0 < total e := (profile_energy e).1

def inputRad (M p a b : ℝ) (u : C₀(ℝ,ℝ)) (r : ℝ) :=
  M ^ (-(1/p)) * Secant.physical b (SecantSpectrum.unroll (a-b) u) r ^ (1/(p-1))

def fRad (e : BareExponents n) := inputRad (total e) e.p e.a e.β (profile e).1

def gRad (e : BareExponents n) := inputRad (total e) e.q e.b e.γ (profile e).2

theorem inputRad_strict {M p a b : ℝ} {u : C₀(ℝ,ℝ)}
    (hM : 0 < M) (hp : 1 < p) (hb : 0 ≤ b) (hu : ∀ t, 0 < u t)
    (hd : StrictAntiOn (SecantSpectrum.unroll (a-b) u) (Ioi 0)) :
    (∀ r, 0 ≤ r → 0 ≤ inputRad M p a b u r) ∧ StrictAntiOn (inputRad M p a b u) (Ioi 0) := by
  have hpos (r) : 0 < SecantSpectrum.unroll (a-b) u r := mul_pos (Real.exp_pos _) (hu _)
  have hn (r) (hr : 0 ≤ r) : 0 ≤ Secant.physical b (SecantSpectrum.unroll (a-b) u) r :=
    mul_nonneg (Real.rpow_nonneg hr _) (hpos r).le
  refine ⟨fun r hr => mul_nonneg (Real.rpow_pos_of_pos hM _).le (Real.rpow_nonneg (hn r hr) _),?_⟩
  intro r hr s hs h
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hn s (le_of_lt hs)) ?_
    (one_div_pos.mpr (sub_pos.mpr hp))) (Real.rpow_pos_of_pos hM _)
  exact (mul_lt_mul_of_pos_left (hd hr hs h) (Real.rpow_pos_of_pos hs (-b))).trans_le
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr h.le (neg_nonpos.mpr hb))
      (hpos _).le)

theorem strict_radial (e : BareExponents n) :
    (RadialAntitonePos (fun x : Space n => fRad e ‖x‖) ∧ StrictAntiOn (fRad e) (Ioi 0)) ∧
    (RadialAntitonePos (fun x : Space n => gRad e ‖x‖) ∧ StrictAntiOn (gRad e) (Ioi 0)) := by
  have aux {f : ℝ → ℝ} (h : (∀ r, 0 ≤ r → 0 ≤ f r) ∧ StrictAntiOn f (Ioi 0)) :
      RadialAntitonePos (fun x : Space n => f ‖x‖) ∧ StrictAntiOn f (Ioi 0) :=
    ⟨⟨fun _ => h.1 _ (norm_nonneg _),fun x y hx hxy =>
      h.2.antitoneOn (norm_pos_iff.mpr hx) ((norm_pos_iff.mpr hx).trans_le hxy) hxy⟩,h.2⟩
  have hx := (optimal e).1
  obtain ⟨hf,hg⟩ := fiberDecreasing_unconditional e.toGlobal _ hx
  exact ⟨aux (inputRad_strict (total_pos e) e.hp e.hβ hx.2.1.pos hf),
    aux (inputRad_strict (total_pos e) e.hq e.hγ hx.2.2.1.pos hg)⟩

theorem radial_inputs (e : BareExponents n) :
    optimizerOfFields e.toGlobal (profile e) =
      (fun x => fRad e ‖x‖,fun x => gRad e ‖x‖) := by
  unfold optimizerOfFields
  dsimp only
  rw [(optimizerOfFields_props e.toGlobal (optimal e).1).1]
  rfl

theorem inputRad_log {M p a b : ℝ} {u : C₀(ℝ,ℝ)}
    (hM : 0 < M) (hp : 1 < p) (hu : ∀ t, 0 < u t) (ha : a * (1/(p-1)+1) = n) (t : ℝ) :
    Real.exp (n*t) * |inputRad M p a b u (Real.exp t)| ^ p = (u t ^ (1/(p-1)+1)) / M := by
  have hp' := zero_lt_one.trans hp
  have hm : 1/(p-1) * p = 1/(p-1) + 1 := by field_simp [(sub_pos.mpr hp).ne']; ring
  have he : Secant.physical b (SecantSpectrum.unroll (a-b) u) (Real.exp t) =
      Real.exp (-a*t) * u t := by
    simp only [Secant.physical, Secant.factor, SecantSpectrum.unroll, Real.log_exp,
      Real.rpow_def_of_pos (Real.exp_pos t), ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hz := mul_pos (Real.exp_pos (-a*t)) (hu t)
  rw [inputRad,he,abs_of_pos (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hz _)),
    Real.mul_rpow (Real.rpow_pos_of_pos hM _).le (Real.rpow_pos_of_pos hz _).le,
    ← Real.rpow_mul hM.le, ← Real.rpow_mul hz.le, hm, neg_mul, one_div_mul_cancel hp'.ne',
    Real.rpow_neg_one,Real.mul_rpow (Real.exp_pos _).le (hu _).le,← Real.exp_mul,
    show -a*t*(1/(p-1)+1) = -((n:ℝ)*t) by linear_combination -t * ha,Real.exp_neg]
  field_simp

theorem first_log (e : BareExponents n) (t : ℝ) :
    Real.exp (n*t) * |fRad e (Real.exp t)| ^ e.p = (profile e).1 t ^ (e.P+1) / total e :=
  inputRad_log (total_pos e) e.hp (optimal e).1.2.1.pos
    (div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne') t

theorem second_log (e : BareExponents n) (t : ℝ) :
    Real.exp (n*t) * |gRad e (Real.exp t)| ^ e.q = (profile e).2 t ^ (e.Q+1) / total e :=
  inputRad_log (total_pos e) e.hq (optimal e).1.2.2.1.pos
    (div_mul_cancel₀ _ (add_pos e.Q_pos zero_lt_one).ne') t

theorem median_radius (e : BareExponents n) {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.closedBall (0 : Space n) r, |fRad e ‖x‖| ^ e.p) = 1/2 ↔ r = 1 := by
  let := finNonempty e.toGlobal
  let w := fun t => (profile e).1 t ^ (e.P+1)
  have hi : Integrable w := (fiber_regular_and_energy _ (optimal e).1).2.2.2.2.1
  have ht : 0 < total e := total_pos e
  have hω : 0 < area n := surface_real_univ_pos e.hn
  have he : (∫ x in Metric.closedBall (0 : Space n) r, |fRad e ‖x‖| ^ e.p) =
      area n * ((∫ t in Iic (Real.log r), w t) / total e) := by
    let G := (Iic r).indicator (fun s => |fRad e s| ^ e.p)
    have he' : (Metric.closedBall (0 : Space n) r).indicator (fun x => |fRad e ‖x‖| ^ e.p) =
        fun x => G ‖x‖ := by
      ext x
      simp only [G,indicator,Metric.mem_closedBall,dist_zero_right,mem_Iic]
    rw [← integral_indicator (measurableSet_closedBall), he', integral_radial_log G,
      ← integral_div, ← integral_indicator measurableSet_Iic]
    refine congrArg (area n * ·) (integral_congr_ae (.of_forall fun t => ?_))
    dsimp only
    by_cases h : t ≤ Real.log r
    · rw [indicator_of_mem (mem_Iic.mpr h)]
      unfold G
      rw [indicator_of_mem (mem_Iic.mpr ((Real.le_log_iff_exp_le hr).mp h))]
      exact first_log e t
    · unfold G
      rw [indicator_of_notMem (mt mem_Iic.mp h),indicator_of_notMem
        (mt (fun ht => (Real.le_log_iff_exp_le hr).mpr (mem_Iic.mp ht)) h),mul_zero]
  have h0 : MorseCompactness.medianIntegral w 0 = 0 := by
    rw [MorseCompactness.medianIntegral_eq hi, show (∫ t in Iio (0:ℝ), w t) =
      ∫ t in Ioi (0:ℝ), w t from median_balance e,sub_self]
  have hm := (MorseCompactness.medianIntegral_strictAnti_continuous_existsUnique hi
    (.of_forall fun t => Real.rpow_pos_of_pos ((optimal e).1.2.1.pos t) _)).1
  have hiff : MorseCompactness.medianIntegral w (Real.log r) = 0 ↔ r = 1 := by
    rw [← h0, hm.injective.eq_iff]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero hr, fun h => by rw [h,Real.log_one]⟩
  rw [he,← hiff, MorseCompactness.medianIntegral_eq hi,← integral_Iic_eq_integral_Iio,
    ← mul_div_assoc,div_eq_div_iff ht.ne' (by norm_num : (2:ℝ) ≠ 0)]
  change area n * _ * 2 = 1 * (area n * (∫ t, w t)) ↔ _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := Real.log r) hi.integrableOn hi.integrableOn,
    one_mul,mul_assoc,mul_right_inj' hω.ne']
  constructor <;> intro h <;> linarith

private theorem densities (e : BareExponents n) :
    ∃ a b : Density n, medianPair a b ∧ value e a b = sharpConst e.toGlobal ∧
      (∀ x, a.val x = |fRad e ‖x‖| ^ e.p) ∧ (∀ x, b.val x = |gRad e ‖x‖| ^ e.q) ∧
      a.input e.p = (fun x => fRad e ‖x‖) ∧ b.input e.q = (fun x => gRad e ‖x‖) := by
  have he := (optimal e).2
  rw [radial_inputs] at he
  have hp := positive_inputs he
  obtain ⟨a,ha,ea,ia⟩ := density_exists e.p_pos he.1.1 (hp.mono fun _ h => h.1)
    he.1.2.2.1 (strict_radial e).1.1
  obtain ⟨b,hb,eb,ib⟩ := density_exists e.q_pos he.1.2.1 (hp.mono fun _ h => h.2)
    he.1.2.2.2 (strict_radial e).2.1
  refine ⟨a,b,⟨ha,hb,?_⟩,?_,ea,eb,ia,ib⟩
  · simp_rw [ea]
    exact (median_radius e zero_lt_one).mpr rfl
  · change e.toGlobal.pairing (a.input e.p,b.input e.q) = _
    rw [ia,ib]
    exact optimizer_value he

private theorem pin_center [NeZero n] {ρ : ℝ} {f : ℝ → ℝ} {g : Space n → ℝ} {y : Space n}
    (hρ : 0 < ρ) (hf : StrictAntiOn f (Ioi 0)) (hg : RadialAntitonePos g)
    (he : ∀ᵐ x, g x = ρ * f ‖x - y‖) : y = 0 := by
  have h : (fun x : Space n => ‖x-y‖) =ᵐ[volume] fun x => ‖-x-y‖ := by
    filter_upwards [he,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he,
      volume.ae_ne y,volume.ae_ne (-y),volume.ae_ne (0 : Space n)] with x hx hx' h₁ h₂ h₃
    have hq : g x = g (-x) := le_antisymm
      (hg.2 _ _ (neg_ne_zero.mpr h₃) (norm_neg _).le) (hg.2 _ _ h₃ (norm_neg _).symm.le)
    rw [hx] at hq
    change g (-x) = ρ * f ‖-x-y‖ at hx'
    rw [hx'] at hq
    exact hf.injOn (norm_pos_iff.mpr (sub_ne_zero.mpr h₁))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (mt neg_eq_iff_eq_neg.mp h₂)))
      (mul_left_cancel₀ hρ.ne' hq)
  have heq := Measure.eq_of_ae_eq h (by fun_prop) (by fun_prop)
  have ha := congrFun heq y
  rw [sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at ha
  have hz : (2:ℝ) • y = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp ha
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem identify_density (e : BareExponents n) {a b : Density n}
    (hr : medianPair a b) (hv : value e a b = sharpConst e.toGlobal) :
    (a.val =ᵐ[volume] fun x => |fRad e ‖x‖| ^ e.p) ∧
    (b.val =ᵐ[volume] fun x => |gRad e ‖x‖| ^ e.q) := by
  have he := (optimal e).2
  have : NeZero n := ⟨e.nat_dim_pos.ne'⟩
  rw [radial_inputs] at he
  obtain ⟨ρ,hρ,y,_,h₁,h₂⟩ := same_orbit (e := e) he (extremal_of_value hv)
  change ∀ᵐ x, a.input e.p x = ρ ^ ((n:ℝ)/e.p) * fRad e ‖ρ • (x-y)‖ at h₁
  change ∀ᵐ x, b.input e.q x = ρ ^ ((n:ℝ)/e.q) * gRad e ‖ρ • (x-y)‖ at h₂
  have hy : y = 0 := by
    apply pin_center (f := fun r => fRad e (ρ*r)) (Real.rpow_pos_of_pos hρ ((n:ℝ)/e.p))
      _ (radial_input hr.1 e.p_pos)
    · simpa only [norm_smul,Real.norm_of_nonneg hρ.le] using h₁
    · intro r hr s hs h
      exact (strict_radial e).1.2 (mul_pos hρ hr) (mul_pos hρ hs) (mul_lt_mul_of_pos_left h hρ)
  subst y
  simp only [sub_zero] at h₁ h₂
  have hρ₁ : ρ = 1 := by
    apply (median_radius e hρ).mp
    rw [← setIntegral_closedBall_dilate e.p_pos hρ (fun x => fRad e ‖x‖)]
    refine Eq.trans (integral_congr_ae ?_) hr.2.2
    filter_upwards [ae_restrict_of_ae h₁] with x hx
    rw [← hx,power_input hr.1 e.p_pos]
  subst ρ
  simp only [Real.one_rpow,one_mul,one_smul] at h₁ h₂
  exact ⟨h₁.mono fun x hx => by dsimp only; rw [← hx,power_input hr.1 e.p_pos],
    h₂.mono fun x hx => by dsimp only; rw [← hx,power_input hr.2.1 e.q_pos]⟩

theorem density_subsequence (e : BareExponents n) {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => ∫ x : Space n, abs (|fRad (d (φ i)) ‖x‖| ^ (d (φ i)).p -
        |fRad e ‖x‖| ^ e.p)) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x : Space n, abs (|gRad (d (φ i)) ‖x‖| ^ (d (φ i)).q -
        |gRad e ‖x‖| ^ e.q)) atTop (𝓝 0) := by
  choose a b hr hv h₁ h₂ ia ib using fun i => densities (d i)
  obtain ⟨φ,m,w,hφ,hm,hv',hu,hw⟩ := compact_densities hd hr hv
  obtain ⟨em,ew⟩ := identify_density e hm hv'
  refine ⟨φ,hφ,?_,?_⟩
  · refine (l1_of_logs (a := a ∘ φ) (fun i => (hr _).1) hm.1 hu).congr fun i => ?_
    exact integral_congr_ae (em.mono fun x hx => by dsimp only [Function.comp_apply]; rw [hx,h₁])
  · refine (l1_of_logs (a := b ∘ φ) (fun i => (hr _).2.1) hm.2.1 hw).congr fun i => ?_
    exact integral_congr_ae (ew.mono fun x hx => by dsimp only [Function.comp_apply]; rw [hx,h₂])


/-! ## From probability densities to the uniform topology of the cylinder -/

private theorem sample {a b ε : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hi : Integrable f) (hp : ∀ t, 0 ≤ f t) (h : (∫ t, f t) < (b-a)*ε) :
    ∃ t ∈ Icc a b, f t < ε := by
  by_contra! hn
  have he : (∫ _ : ℝ in Icc a b, ε) ≤ ∫ t, f t :=
    (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hi.integrableOn
      measurableSet_Icc hn).trans (setIntegral_le_integral hi (.of_forall hp))
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at he
  exact h.not_ge he

/-- A density may be large at the origin. On the cylinder its monotonicity
in physical space replaces a uniform modulus of continuity of the sequence.
The two samples can be taken on opposite sides of each evaluation point. -/
private theorem uniform_of_density {u : ℕ → C₀(ℝ,ℝ)} {v : C₀(ℝ,ℝ)}
    {D : ℕ → ℝ → ℝ} {d : ℝ → ℝ} {q M : ℕ → ℝ} {p m : ℝ} (n : ℕ)
    (hu : ∀ i t, 0 < u i t) (hv : ∀ t, 0 < v t)
    (hm : 0 < m) (hM : ∀ i, 0 < M i) (hp : 0 < p) (hq : ∀ i, 0 < q i)
    (hM' : Tendsto M atTop (𝓝 m)) (hq' : Tendsto q atTop (𝓝 p))
    (hD : ∀ i t, Real.exp (n*t) * D i t = u i t ^ q i / M i)
    (hd : ∀ t, Real.exp (n*t) * d t = v t ^ p / m)
    (ha : ∀ i, Antitone (D i))
    (hi : ∀ i, Integrable (fun t => u i t ^ q i))
    (hj : Integrable (fun t => v t ^ p))
    (ht : Tendsto (fun i => ∫ t, Real.exp (n*t) * |D i t - d t|) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  let W := fun i t => u i t ^ q i / M i
  let w := fun t => v t ^ p / m
  have hw (t) : 0 < w t := div_pos (Real.rpow_pos_of_pos (hv _) _) hm
  have hW (i t) : 0 < W i t := div_pos (Real.rpow_pos_of_pos (hu _ _) _) (hM _)
  have hi' (i) : Integrable (fun t => |W i t - w t|) :=
    (((hi i).div_const (M i)).sub (hj.div_const m)).abs
  have hlim : Tendsto (fun i => ∫ t, |W i t - w t|) atTop (𝓝 0) := by
    refine ht.congr fun i => integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [W,w]
    rw [← hD,← hd,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  let F := fun z : Param => (Real.exp (n*z.1) * z.2.1 * z.2.2.1) ^ z.2.2.2
  let K : Set Param := {0} ×ˢ Icc 0 (‖v‖^p/m) ×ˢ ({m} ×ˢ {p⁻¹})
  have hK : IsCompact K := isCompact_singleton.prod
    (isCompact_Icc.prod (isCompact_singleton.prod isCompact_singleton))
  have hc : ∀ z ∈ K, ContinuousAt F z := by
    intro z hz
    refine ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inr ?_)
    exact (show z.2.2.2 = p⁻¹ from hz.2.2.2).symm ▸ inv_pos.mpr hp
  have hk (s) : ((0,w s,m,p⁻¹) : Param) ∈ K := by
    have hb : v s ≤ ‖v‖ := (le_abs_self _).trans (v.toBCF.norm_coe_le_norm s)
    exact ⟨rfl,⟨(hw _).le,div_le_div_of_nonneg_right (Real.rpow_le_rpow (hv s).le hb hp.le)
      hm.le⟩,rfl,rfl⟩
  have hf (s) : F (0,w s,m,p⁻¹) = v s := by
    simp only [F,w,mul_zero,Real.exp_zero,one_mul,div_mul_cancel₀ _ hm.ne',
      Real.rpow_rpow_inv (hv _).le hp.ne']
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt F hc (Metric.dist_mem_uniformity (half_pos hε)))
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous v) (ε/2) (half_pos hε)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ hη)
  filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos hr hδ)),
    Metric.tendsto_nhds.mp hM' δ hδ,
    Metric.tendsto_nhds.mp (hq'.inv₀ hp.ne') δ hδ] with i h₁ h₂ h₃ t
  let A := fun s => F (t-s,W i s,M i,(q i)⁻¹)
  have hA (s) : A s = (Real.exp (n*t) * D i s * M i) ^ (q i)⁻¹ := by
    dsimp only [A,F,W]
    rw [← hD i s,← mul_assoc,← Real.exp_add,show (n:ℝ)*(t-s)+n*s = n*t by ring]
  have hAt : A t = u i t := by
    rw [hA,hD,div_mul_cancel₀ _ (hM _).ne',Real.rpow_rpow_inv (hu _ _).le (hq _).ne']
  have hDpos (s) : 0 < D i s :=
    pos_of_mul_pos_right ((hW i s).trans_eq (hD i s).symm)
      (Real.exp_pos _).le
  have hanti : Antitone A := by
    intro s s' hs
    rw [hA,hA]
    exact Real.rpow_le_rpow (by have := hDpos s'; have := hM i; positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha i hs) (Real.exp_pos _).le)
        (hM i).le) (inv_pos.mpr (hq i)).le
  have aux (s : ℝ) (hs : |t-s| ≤ r) (hs' : |W i s - w s| < δ) :
      |v t - A s| < ε := by
    have hdist : dist ((0,w s,m,p⁻¹) : Param) (t-s,W i s,M i,(q i)⁻¹) < δ := by
      simp only [Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa only [Real.dist_eq,zero_sub,abs_neg] using hs.trans_lt (lt_min_iff.mp hr').1,
        by rw [dist_comm,Real.dist_eq]; exact hs',by rwa [dist_comm],by rwa [dist_comm]⟩
    have ht' : dist (v s) (A s) < ε/2 := by
      rw [← hf s]
      exact hclose hdist (hk s)
    rw [← Real.dist_eq]
    exact (dist_triangle _ (v s) _).trans_lt ((add_lt_add (he
      (show dist t s < η by rw [Real.dist_eq]; exact hs.trans_lt (lt_min_iff.mp hr').2)) ht').trans_eq
        (add_halves _))
  obtain ⟨a,ha',ha''⟩ := sample (show t-r < t by linarith) (hi' i)
    (fun t => abs_nonneg _) (by rw [sub_sub_cancel]; exact h₁)
  obtain ⟨b,hb',hb''⟩ := sample (show t < t+r by linarith) (hi' i)
    (fun t => abs_nonneg _) (by rw [add_sub_cancel_left]; exact h₁)
  have hL := abs_lt.mp (aux a (abs_le.mpr (by constructor <;> linarith [ha'.1,ha'.2])) ha'')
  have hR := abs_lt.mp (aux b (abs_le.mpr (by constructor <;> linarith [hb'.1,hb'.2])) hb'')
  rw [Real.dist_eq,← hAt,abs_lt]
  constructor
  · linarith [hanti ha'.2]
  · linarith [hanti hb'.1]

theorem total_formula (e : BareExponents n) :
    total e = (sharpSWConstant e).toReal ^ (1 - 1/e.p - 1/e.q)⁻¹ := by
  have h : 1 - 1/e.p - 1/e.q ≠ 0 := by linarith [e.inv_p_add_inv_q_gt_one]
  rw [(profile_energy e).2]
  exact (Real.rpow_rpow_inv (total_pos e).le h).symm

theorem total_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    Tendsto (total ∘ d) atTop (𝓝 (total e)) := by
  have h : 1 - (coord e).1 - (coord e).2.1 ≠ 0 := by
    dsimp only [coord]; linarith [e.inv_p_add_inv_q_gt_one]
  have hp : 0 < (sharpSWConstant e).toReal := by
    rw [BareBridge.sharpSWConstant_eq_global_sharp]
    exact sharpConst_pos _
  simp only [Function.comp_def,total_formula]
  exact (sharp_limit hd).rpow
    (((tendsto_const_nhds.sub hd.fst_nhds).sub hd.snd_nhds.fst_nhds).inv₀ h) (Or.inl hp.ne')

private theorem radial_mono {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (h : RadialAntitonePos (fun x : Space n => f ‖x‖)) {q : ℝ} (hq : 0 < q) :
    Antitone (fun s => |f (Real.exp s)| ^ q) := by
  let z := fun s => Real.exp s • SecantSpectrum.standardPole n
  have hz (s) : ‖z s‖ = Real.exp s := by
    unfold z
    rw [norm_smul,SecantSpectrum.standardPole_unit hn,
      Real.norm_of_nonneg (Real.exp_pos s).le,mul_one]
  have hp (s) : 0 ≤ f (Real.exp s) := by simpa only [hz] using h.1 (z s)
  intro s t hst
  dsimp only
  rw [abs_of_nonneg (hp s),abs_of_nonneg (hp t)]
  apply Real.rpow_le_rpow (hp _) _ hq.le
  simpa only [hz] using h.2 (z s) (z t) (norm_ne_zero_iff.mp ((hz _).trans_ne (Real.exp_pos _).ne'))
    (by rw [hz,hz]; exact Real.exp_le_exp.mpr hst)

private theorem polar_limit (hn : 1 ≤ n) {F : ℕ → ℝ → ℝ}
    (h : Tendsto (fun i => ∫ x : Space n, F i ‖x‖) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t, Real.exp ((n:ℝ)*t) * F i (Real.exp t)) atTop (𝓝 0) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hω := (surface_real_univ_pos hn).ne'
  have hh := h.div_const (area n)
  rw [zero_div] at hh
  exact hh.congr fun i => by
    rw [integral_radial_log,area,mul_div_cancel_left₀ _ hω]

/-- Compactness of the optimizing fields for arbitrary converging sequences
in the four affine coordinates, including at a change of weight face. -/
theorem profile_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    Tendsto (profile ∘ d) atTop (𝓝 (profile e)) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨φ,hφ,hf,hg⟩ := density_subsequence e (d := d ∘ k) (hd.comp hk)
  let a := d ∘ k ∘ φ
  have ha : Tendsto (coord ∘ a) atTop (𝓝 (coord e)) := (hd.comp hk).comp hφ.tendsto_atTop
  obtain ⟨_,_,hp,hq,_⟩ := rates_analytic e
  have hP : Tendsto (fun i => (a i).P) atTop (𝓝 e.P) := by
    have h := hp.continuousAt.tendsto.comp ha
    simp only [Function.comp_def,system_coord] at h
    exact h
  have hQ : Tendsto (fun i => (a i).Q) atTop (𝓝 e.Q) := by
    have h := hq.continuousAt.tendsto.comp ha
    simp only [Function.comp_def,system_coord] at h
    exact h
  refine ⟨φ,Tendsto.prodMk_nhds ?_ ?_⟩
  · exact uniform_of_density (u := fun i => (profile (a i)).1) (v := (profile e).1)
      (D := fun i t => |fRad (a i) (Real.exp t)| ^ (a i).p) (d := fun t => |fRad e (Real.exp t)| ^ e.p)
      n (fun i => (optimal (a i)).1.2.1.pos) (optimal e).1.2.1.pos (total_pos e)
      (fun i => total_pos (a i)) (add_pos e.P_pos zero_lt_one)
      (fun i => add_pos (a i).P_pos zero_lt_one) (total_limit ha) (hP.add_const 1)
      (fun i => first_log (a i)) (first_log e)
      (fun i => radial_mono e.hn (strict_radial (a i)).1.1 (a i).p_pos)
      (fun i => (fiber_regular_and_energy _ (optimal (a i)).1).2.2.2.2.1)
      (fiber_regular_and_energy _ (optimal e).1).2.2.2.2.1 (polar_limit (F := fun i r =>
        abs (|fRad (a i) r| ^ (a i).p - |fRad e r| ^ e.p)) e.hn hf)
  · exact uniform_of_density (u := fun i => (profile (a i)).2) (v := (profile e).2)
      (D := fun i t => |gRad (a i) (Real.exp t)| ^ (a i).q) (d := fun t => |gRad e (Real.exp t)| ^ e.q)
      n (fun i => (optimal (a i)).1.2.2.1.pos) (optimal e).1.2.2.1.pos (total_pos e)
      (fun i => total_pos (a i)) (add_pos e.Q_pos zero_lt_one)
      (fun i => add_pos (a i).Q_pos zero_lt_one) (total_limit ha) (hQ.add_const 1)
      (fun i => second_log (a i)) (second_log e)
      (fun i => radial_mono e.hn (strict_radial (a i)).2.1 (a i).q_pos)
      (fun i => (fiber_regular_and_energy _ (optimal (a i)).1).2.2.2.2.2.1)
      (fiber_regular_and_energy _ (optimal e).1).2.2.2.2.2.1 (polar_limit (F := fun i r =>
        abs (|gRad (a i) r| ^ (a i).q - |gRad e r| ^ e.q)) e.hn hg)


/-! ## Identifying the implicit solution, including at boundary points -/

def lifted (e d : BareExponents n) :=
  inverseCoord (marks e) (cylOfExponents d.toGlobal) (fields (profile d))

theorem lifted_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    Tendsto (lifted e ∘ d) atTop (𝓝 (point e)) := by
  let K := insert (coord e) (range (coord ∘ d))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hd.isCompact_insert_range
  let s : K := ⟨coord e, mem_insert _ _⟩
  let a : ℕ → K := fun i => ⟨coord (d i),mem_insert_of_mem _ (mem_range_self (f := coord ∘ d) i)⟩
  have ha : Tendsto a atTop (𝓝 s) := tendsto_subtype_rng.mpr hd
  have hex : ∀ y : K, ∃ E : BareExponents n, coord E = y.1 := by
    rintro ⟨y,hy⟩
    rcases hy with h|⟨i,h⟩
    · exact ⟨e,h.symm⟩
    · exact ⟨d i,h⟩
  choose D hD using hex
  have hs : D s = e := coord_injective n (hD s)
  have hai (i) : D (a i) = d i := coord_injective n (hD _)
  let p := fun i => cylOfExponents (D i).toGlobal
  let l := fun i => (n:ℝ) - (D i).α
  have pc : p = system n ∘ Subtype.val := by
    funext i
    exact (system_coord (D i)).symm.trans (congrArg (system n) (hD i))
  have hl : Continuous l := by
    have he : l = fun i : K => (n:ℝ) - order n i.val := by
      funext i
      rw [← hD i,order_coord]
    rw [he]
    unfold order
    fun_prop
  obtain ⟨hA,hB,hP,hQ,_⟩ := rates_analytic e
  have hk : PathKernels p s := by
    refine subcritical_path (l := l) s (fun i => (D i).A_pos) (fun i => (D i).B_pos)
      (fun i => ⟨(D i).P_pos,(D i).Q_pos,(D i).PQ_gt_one⟩) ?_ ?_ ?_ ?_
      (fun i => (D i).lam_pos) (fun i => sub_lt_self _ (D i).hα_pos)
      hl (SecantSpectrum.standardPole_unit e.hn) (fun _ _ _ => rfl)
    all_goals rw [pc]
    · exact hA.continuousAt.tendsto.comp (continuousAt_subtype_val (x := s)).tendsto
    · exact hB.continuousAt.tendsto.comp (continuousAt_subtype_val (x := s)).tendsto
    · exact hP.continuousAt.tendsto.comp (continuousAt_subtype_val (x := s)).tendsto
    · exact hQ.continuousAt.tendsto.comp (continuousAt_subtype_val (x := s)).tendsto
  have hc : ContinuousAt (profile ∘ D) s := by
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro f hf
    exact profile_limit (d := D ∘ f) (e := D s) (by
      simp only [Function.comp_def,hD]
      exact tendsto_subtype_rng.mp hf)
  obtain ⟨hu,hv⟩ := fields_space.approx hc
  have h := inverse_continuous (U := fun j => fields (profile (D j))) (a := marks e) hk
    (by unfold p; rw [hs]; rfl) (fun i => (optimal (D i)).1) hu hv
  have h' : Tendsto (fun i => lifted e (D (a i))) atTop (𝓝 (lifted e (D s))) :=
    h.tendsto.comp ha
  simp only [hs,hai] at h'
  exact h'

theorem eventually_admissible (e : BareExponents n) {R : BareExponents n → Prop}
    (h : ∀ d : ℕ → BareExponents n, Tendsto (coord ∘ d) atTop (𝓝 (coord e)) →
      ∀ᶠ i in atTop, R (d i)) :
    ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y → R d := by
  rw [eventually_iff_seq_eventually]
  intro y hy
  classical
  let d : ℕ → BareExponents n := fun i => chooseExp e (y i)
  have he (i) (b : BareExponents n) (hb : coord b = y i) : d i = b := by
    have hx : ∃ c : BareExponents n, coord c = y i := ⟨b,hb⟩
    dsimp only [d,chooseExp]
    rw [dite_eq_left hx]
    exact coord_injective n (hx.choose_spec.trans hb.symm)
  have hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with i hi
    by_cases hp : ∃ c : BareExponents n, coord c = y i
    · rw [Function.comp_apply,he i _ hp.choose_spec,hp.choose_spec]
      exact hi
    · simp [d,chooseExp,hp,hε]
  filter_upwards [h d hd] with i hi b hb
  rwa [← he i b hb]

def reconstructAt (e : BareExponents n) (z : Param × Tangent) :=
  forward (marks e) (system n z.1) z.2

def massAt (e : BareExponents n) (z : Param × Tangent) :=
  energy n (system n z.1) (reconstructAt e z)

theorem base_reconstruct (e : BareExponents n) :
    reconstructAt e (center e) = fields (profile e) := by
  simp only [reconstructAt,center,system_coord]
  exact (lift_at e (compatible e)).2

theorem base_mass (e : BareExponents n) : massAt e (center e) = total e := by
  rw [massAt,base_reconstruct]
  simp only [center,system_coord]
  rfl

/-- No uniqueness of arbitrary positive solutions is invoked. Optimizers
enter the implicit uniqueness neighborhood in the strong chart topology. -/
theorem identified_chart (e : BareExponents n) {k : ℕ∞ω} (hk : k ≠ 0)
    (h : ContDiffAt ℝ k (equation e) (center e)) :
    ∃ g : Param → Tangent, g (coord e) = point e ∧ ContDiffAt ℝ k g (coord e) ∧
      ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
        g y = lifted e d ∧ (g y).2 = 0 ∧
        reconstructAt e (y,g y) = fields (profile d) ∧ massAt e (y,g y) = total d := by
  obtain ⟨g,hg,hd,_,hu⟩ := implicit_chart e hk h
  have hm : ∀ᶠ y in 𝓝 (coord e), Compatible (marks e) (system n y) := by
    obtain ⟨a,b,c,d,_⟩ := rates_analytic e
    exact compatible_near (p := system n) (by rw [system_coord]; exact compatible e)
      a.continuousAt b.continuousAt c.continuousAt d.continuousAt
  have hnear : ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
      g (coord d) = lifted e d ∧ (g (coord d)).2 = 0 ∧
      reconstructAt e (coord d,g (coord d)) = fields (profile d) ∧
      massAt e (coord d,g (coord d)) = total d := by
    apply eventually_admissible
    intro d ht
    have hl : Tendsto (fun i => (coord (d i),lifted e (d i))) atTop (𝓝 (center e)) :=
      ht.prodMk_nhds (lifted_limit ht)
    filter_upwards [hl.eventually hu,ht.eventually hm] with i hi hc
    change Compatible (marks e) (system n (coord (d i))) at hc
    rw [system_coord] at hc
    obtain ⟨hr,hf⟩ := lift_at (d i) hc
    have heq : g (coord (d i)) = lifted e (d i) := by
      apply hi.mp
      simp only [equation,TailsAndChart.residual,normalized,phaseIntegrand,system_coord]
      exact hr
    rw [heq]
    simp only [massAt,reconstructAt,system_coord]
    exact ⟨trivial,rfl,hf,congrArg (energy n (cylOfExponents (d i).toGlobal)) hf⟩
  refine ⟨g,hg,hd,?_⟩
  filter_upwards [hnear] with y hy d he
  subst y
  exact hy d rfl

theorem value_chart (e : BareExponents n) {k : ℕ∞ω} (hk : k ≠ 0)
    (h : ContDiffAt ℝ k (equation e) (center e))
    (hm : ContDiffAt ℝ k (massAt e) (center e)) :
    ∃ C L : Param → ℝ, ContDiffAt ℝ k C (coord e) ∧ ContDiffAt ℝ k L (coord e) ∧
      L = Real.log ∘ C ∧ ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
      C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal := by
  obtain ⟨g,hg,hd,hu⟩ := identified_chart e hk h
  let M := fun y => massAt e (y,g y)
  let C := fun y : Param => M y ^ (1-y.1-y.2.1)
  have hbase : (coord e,g (coord e)) = center e := by rw [hg]; rfl
  have hp : 0 < M (coord e) := by
    unfold M
    rw [hbase,base_mass]
    exact total_pos e
  have hd' : ContDiffAt ℝ k M (coord e) := by
    rw [← hbase] at hm
    exact hm.comp (f := fun y => (y,g y)) _ (contDiffAt_id.prodMk hd)
  have hC : ContDiffAt ℝ k C (coord e) := hd'.rpow (by fun_prop) hp.ne'
  refine ⟨C,Real.log ∘ C,hC,hC.log (Real.rpow_pos_of_pos hp _).ne',rfl,?_⟩
  filter_upwards [hu] with y hy d he
  subst y
  have hval : C (coord d) = (sharpSWConstant d).toReal := by
    dsimp only [C,M]
    rw [(hy d rfl).2.2.2]
    exact (profile_energy d).2.symm
  exact ⟨hval,congrArg Real.log hval⟩

/-- Positivity in every ambient direction follows from two derivatives of
the residual and mass at this single point. No line through a corner has
to remain inside the admissible domain. -/
theorem hessian_of_chart (e : BareExponents n)
    (h : ContDiffAt ℝ 2 (equation e) (center e))
    (hm : ContDiffAt ℝ 2 (massAt e) (center e)) :
    ∃ L : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ 2 L (1/e.p,1/e.q,e.β,e.γ) ∧
      (∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y → L y = Real.log (sharpSWConstant d).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (1/e.p,1/e.q,e.β,e.γ))
        (1/e.p,1/e.q,e.β,e.γ) ∧
      ∀ v : ℝ × ℝ × ℝ × ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ L) (1/e.p,1/e.q,e.β,e.γ) v v := by
  obtain ⟨_,L,_,hL,_,he⟩ := value_chart e (by decide : (2 : ℕ∞ω) ≠ 0) h hm
  have hd : ContDiffAt ℝ 1 (fderiv ℝ L) (coord e) := hL.fderiv_right (by decide)
  refine ⟨L,hL,he.mono fun y hy d hc => (hy d hc).2,hd.differentiableAt_one.hasFDerivAt,
    hessian_of_extension e L hL ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with y hy hmem
  obtain ⟨d,rfl⟩ := hmem
  exact (hy d rfl).2.trans (logValue_coord d).symm

/-! ## Analytic operations in the uniform norm -/

open private Lag.pull Lag.radialProfile from HlsLean.Foundations.SmoothAnalyticHessian
open private conv_cont bounded_remainder from HlsLean.Foundations.TailsAndChart
open private ChartEstimates.logistic ChartEstimates.logistic_cont
  from HlsLean.Foundations.ChartEstimates

abbrev Bnd := ℝ →ᵇ ℝ
abbrev LagSpace := Lp ℝ 1 (volume : Measure ℝ)
abbrev Z := Param × Tangent

def restrictLine : C(EReal,ℝ) →L[ℝ] Bnd :=
  LinearMap.mkContinuous
    ({ toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ => u t) (u.continuous.comp continuous_coe_real_ereal) ‖u‖
        (fun t => u.norm_coe_le_norm t)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C(EReal,ℝ) →ₗ[ℝ] Bnd)
    1 (by
      intro u
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr
        fun t => u.norm_coe_le_norm (t : EReal))

theorem eval_exp (f : Bnd) (t : ℝ) :
    (NormedSpace.exp f : Bnd) t = Real.exp (f t) := by
  let ev : Bnd →+* ℝ :=
    { toFun := fun g => g t
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp ev (BoundedContinuousFunction.evalCLM ℝ t).continuous f

theorem local_log :
    ∃ L : Bnd → Bnd, ContDiffAt ℝ ω L 1 ∧
      ∀ᶠ g in 𝓝 (1 : Bnd), NormedSpace.exp (L g) = g := by
  have he : ContDiffAt ℝ ω (NormedSpace.exp : Bnd → Bnd) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) 0).contDiffAt
  have hd : HasFDerivAt NormedSpace.exp
      (ContinuousLinearEquiv.refl ℝ Bnd : Bnd →L[ℝ] Bnd) 0 := hasFDerivAt_exp_zero
  have h : (ω : ℕ∞ω) ≠ 0 := by decide
  have hc := he.to_localInverse hd h
  have hr := (he.hasStrictFDerivAt' hd h).eventually_right_inverse
  rw [NormedSpace.exp_zero] at hc hr
  exact ⟨_,hc,hr⟩

def Family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ∞ω) (x : V) (f : V → ℝ → ℝ) : Prop :=
  ∃ F : V → Bnd, ContDiffAt ℝ k F x ∧ ∀ᶠ y in 𝓝 x, ∀ t, F y t = f y t

namespace Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k : ℕ∞ω} {x : V} {f g : V → ℝ → ℝ}

theorem congr (h : Family k x f) (he : ∀ᶠ y in 𝓝 x, ∀ t, f y t = g y t) : Family k x g := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F,hF,(hf.and he).mono fun _ hy t => (hy.1 t).trans (hy.2 t)⟩

theorem of_const (b : Bnd) : Family k x (fun _ t => b t) :=
  ⟨fun _ => b,contDiffAt_const,.of_forall fun _ _ => rfl⟩

theorem one : Family k x (fun _ _ => 1) := of_const 1

theorem zero : Family k x (fun _ _ => 0) := of_const 0

theorem add (h : Family k x f) (j : Family k x g) :
    Family k x (fun y t => f y t + g y t) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := j
  refine ⟨fun y => F y + G y,hF.add hG,?_⟩
  filter_upwards [hf,hg] with y hy hz t
  exact congrArg₂ (· + ·) (hy t) (hz t)

theorem mul (h : Family k x f) (j : Family k x g) :
    Family k x (fun y t => f y t * g y t) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := j
  refine ⟨fun y => F y * G y,hF.mul hG,?_⟩
  filter_upwards [hf,hg] with y hy hz t
  exact congrArg₂ (· * ·) (hy t) (hz t)

theorem scale {a : V → ℝ} (ha : ContDiffAt ℝ k a x) (h : Family k x f) :
    Family k x (fun y t => a y * f y t) := by
  obtain ⟨F,hF,hf⟩ := h
  refine ⟨fun y => a y • F y,ha.smul hF,?_⟩
  filter_upwards [hf] with y hy t
  exact congrArg (a y * ·) (hy t)

theorem exp (h : Family k x f) : Family k x (fun y t => Real.exp (f y t)) := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨_,(NormedSpace.exp_analytic (𝕂 := ℝ) (F x)).contDiffAt.comp x hF,
    hf.mono fun y hy t => (eval_exp (F y) t).trans (congrArg Real.exp (hy t))⟩

theorem log (h : Family k x f) {δ : ℝ} (hd : 0 < δ) (hp : ∀ t, δ ≤ f x t) :
    Family k x (fun y t => Real.log (f y t)) := by
  obtain ⟨F,hF,hf⟩ := h
  have he (t) : δ ≤ F x t := (hf.self_of_nhds t).symm ▸ hp t
  have hpos (t) := hd.trans_le (he t)
  let I : Bnd := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (F x t)⁻¹) ((F x).continuous.inv₀ fun t => (hpos t).ne') δ⁻¹
    fun t => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos t).le)]
      exact inv_anti₀ hd (he t)
  let L₀ : Bnd := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.log (F x t)) ((F x).continuous.log fun t => (hpos t).ne')
    (|Real.log δ| + |Real.log ‖F x‖|) fun t => by
      rw [Real.norm_eq_abs,abs_le]
      have hu : F x t ≤ ‖F x‖ := (le_abs_self _).trans ((F x).norm_coe_le_norm t)
      constructor
      · linarith [Real.log_le_log hd (he t),neg_le_abs (Real.log δ),abs_nonneg (Real.log ‖F x‖)]
      · linarith [Real.log_le_log (hpos t) hu,le_abs_self (Real.log ‖F x‖),abs_nonneg (Real.log δ)]
  have hI : F x * I = 1 := by
    ext t
    exact mul_inv_cancel₀ (hpos t).ne'
  obtain ⟨L,hL,hr⟩ := local_log
  rw [← hI] at hL hr
  have hu : ContDiffAt ℝ k (fun y => F y * I) x := hF.mul contDiffAt_const
  refine ⟨fun y => L₀ + L (F y * I),contDiffAt_const.add ((hL.of_le le_top).comp x hu),?_⟩
  filter_upwards [hf,hu.continuousAt.eventually hr] with y hy heq t
  have hj : Real.exp (L₀ t + L (F y * I) t) = f y t := by
    rw [Real.exp_add,← eval_exp (L (F y * I)),heq,← hy]
    change Real.exp (Real.log (F x t)) * (F y t * (F x t)⁻¹) = F y t
    rw [Real.exp_log (hpos t),mul_left_comm,mul_inv_cancel₀ (hpos t).ne',mul_one]
  rw [← hj,Real.log_exp]
  rfl

theorem pow (h : Family k x f) {δ : ℝ} (hd : 0 < δ) (hp : ∀ t, δ ≤ f x t)
    {m : V → ℝ} (hm : ContDiffAt ℝ k m x) :
    Family k x (fun y t => f y t ^ m y) := by
  obtain ⟨F,hF,hf⟩ := h
  apply (scale hm (log ⟨F,hF,hf⟩ hd hp)).exp.congr
  filter_upwards [hf,hF.continuousAt.eventually (Metric.ball_mem_nhds (F x) hd)] with y hy hδ t
  have hl := (F y - F x).norm_coe_le_norm t
  rw [dist_eq_norm] at hδ
  have hh : |F y t - F x t| < δ := hl.trans_lt hδ
  have hpos : 0 < f y t := by
    rw [hy,hf.self_of_nhds] at hh
    linarith [(abs_lt.mp hh).1,hp t]
  rw [Real.rpow_def_of_pos hpos,mul_comm]

theorem chart {u : V → C(EReal,ℝ)} (hu : ContDiffAt ℝ k u x) :
    Family k x (fun y t => u y t) :=
  ⟨_,restrictLine.contDiff.contDiffAt.comp x hu,.of_forall fun _ _ => rfl⟩

theorem factor {a : V → ℝ} (ha : ContDiffAt ℝ k a x) :
    Family k x (fun y t => Real.exp (a y * ψ t)) :=
  (scale ha (of_const (restrictLine ⟨ChartEstimates.logistic,ChartEstimates.logistic_cont⟩))).exp

theorem cutoff (a : Marks) (i e : Bool) : Family k x (fun _ t => χ a i e t) :=
  of_const (BoundedContinuousFunction.ofNormedAddCommGroup _ (χ_cont a i e) 1
    fun t => by rw [Real.norm_of_nonneg (χ_bounds ..).1]; exact (χ_bounds ..).2)

theorem half {a : V → ℝ} (ha : AnalyticAt ℝ a x) (hp : 0 < a x) (b : Bool) :
    Family k x (fun y t => Real.exp (-a y * max (if b then -t else t) 0)) := by
  let u : C(ℝ,ℝ) := ⟨fun t => max (if b then -t else t) 0,by cases b <;> simp <;> fun_prop⟩
  refine ⟨_,(((Lag.pull u).analyticAt _).comp ((Lag.radialProfile.analytic hp).comp ha)).contDiffAt,?_⟩
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp)] with y hy t
  change Lag.radialProfile.curve (a y) (u t) = _
  rw [Decay.Profile.curve_apply _ hy]
  simp only [Lag.radialProfile,u,ContinuousMap.coe_mk,abs_of_nonneg (le_max_right _ (0:ℝ))]

theorem decay {a b : V → ℝ} (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hp : 0 < a x) (hq : 0 < b x) :
    Family k x (fun y t => weight (a y) (b y) t) := by
  apply ((half ha hp true).mul (half hb hq false)).congr
  refine .of_forall fun y t => ?_
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,← Real.exp_add,sub_eq_add_neg,neg_mul]

end Family

theorem lag_int (K : LagSpace) (f : Bnd) (t : ℝ) :
    Integrable (fun z => K z * f (t-z)) :=
  bounded_remainder (L1.integrable_coeFn K) f.continuous f.norm_coe_le_norm t

theorem lag_bound (K : LagSpace) (f : Bnd) (t : ℝ) :
    ‖conv K f t‖ ≤ ‖K‖ * ‖f‖ := by
  rw [L1.norm_eq_integral_norm,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (lag_int K f t).norm
    ((L1.integrable_coeFn K).norm.mul_const _) fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

def convB (K : LagSpace) (f : Bnd) : Bnd := BoundedContinuousFunction.ofNormedAddCommGroup
  (conv K f) (conv_cont (L1.integrable_coeFn K) f.continuous f.norm_coe_le_norm)
  _ (lag_bound K f)

def convolver : LagSpace →L[ℝ] Bnd →L[ℝ] Bnd := by
  let L : LagSpace →ₗ[ℝ] Bnd →ₗ[ℝ] Bnd := by
    refine LinearMap.mk₂ ℝ convB ?_ ?_ ?_ ?_
    · intro a b f
      ext t
      change conv (a+b : LagSpace) f t = conv a f t + conv b f t
      rw [conv,conv,conv,← integral_add (lag_int a f t) (lag_int b f t)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a b] with z hz
      rw [hz,Pi.add_apply,add_mul]
    · intro c a f
      ext t
      change conv (c • a : LagSpace) f t = c * conv a f t
      rw [conv,conv,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c a] with z hz
      rw [hz,Pi.smul_apply,smul_eq_mul,mul_assoc]
    · intro a f g
      ext t
      change conv a (f+g : Bnd) t = conv a f t + conv a g t
      rw [conv,conv,conv,← integral_add (lag_int a f t) (lag_int a g t)]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_add _ _ _)
    · intro c a f
      ext t
      change conv a (c • f : Bnd) t = c * conv a f t
      rw [conv,conv,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  refine L.mkContinuous₂ 1 fun K f => ?_
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (lag_bound K f)

theorem Family.lag {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞ω} {x : V} {f : V → ℝ → ℝ} (hf : Family k x f)
    {l a b : V → ℝ} {u : Space n} (hu : ‖u‖ = 1) (hl : AnalyticAt ℝ l x)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hp : 0 < l x) (hn : l x < n)
    (he : 0 < a x) (hj : 0 < b x) :
    Family k x (fun y => conv (MovingPlanes.sphericalLag (l y) (a y) (b y) u) (f y)) := by
  obtain ⟨F,hF,hf⟩ := hf
  have hK := Lag.analytic hu hl ha hb hp hn he hj
  refine ⟨_,(convolver.analyticAt_bilinear _).contDiffAt.comp x (hK.contDiffAt.prodMk hF),?_⟩
  filter_upwards [hf,hl.continuousAt.eventually (lt_mem_nhds hp),
    hl.continuousAt.eventually (gt_mem_nhds hn),ha.continuousAt.eventually (lt_mem_nhds he),
    hb.continuousAt.eventually (lt_mem_nhds hj)] with y hy hy₁ hy₂ hy₃ hy₄ t
  change conv (Lag.kernelLp u (l y) (a y) (b y)) (F y) t = _
  apply integral_congr_ae
  filter_upwards [Lag.kernelLp_ae hu hy₁ hy₂ hy₃ hy₄] with z hz
  rw [hz,hy]

/-! ## A fixed bounded operator for the normalized angular kernel

The convergence of the absolute majorant is in L¹. Pointwise continuity
of the integrand is used only away from the moving diagonal.
-/

namespace Bridge

open ChartEstimates
open Real (exp)
open private atEnds ends_cont extH angular_matrix Matrix Matrix.int Matrix.cont
  fullMask mask mask_ext mask_cont mask_bound cut cut_left cut_right cut_bds
  exponent pen HlsLean.ChartEstimates.slope slope_cases rowK row_matrix ang kernel_cancel
  from HlsLean.Foundations.ChartEstimates

theorem integral_cont {K F : EReal → ℝ → ℝ} (h : Matrix K)
    (hi : ∀ t, Integrable (F t)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t, ∀ᵐ s, ‖F t s‖ ≤ M * ‖K t s‖)
    (hc : ∀ t, ∀ᵐ s, ContinuousAt (fun u => F u s) t) :
    Continuous (fun t => ∫ s, F t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let b := fun s => 2*M*‖K t s‖
  have bi : Integrable b := (Matrix.int h t).norm.const_mul _
  have bp (s) : 0 ≤ b s := by unfold b; positivity
  let g := fun u s => min ‖F u s - F t s‖ (b s)
  have gi (u) : Integrable (g u) := ((hi u).sub (hi t)).norm.inf bi
  have hg : Tendsto (fun u => ∫ s, g u s) (𝓝 t) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence b
      (.of_forall fun u => (gi u).1) (.of_forall fun u => ae_of_all _ fun s => ?_) bi ?_
    · rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (bp s))]
      exact min_le_right ..
    · filter_upwards [hc t] with s hs
      simpa only [sub_self,norm_zero,min_eq_left (bp s)] using
        ((hs.tendsto.sub_const (F t s)).norm.min (tendsto_const_nhds (x := b s)))
  have hu := hg.add ((Matrix.cont h t).const_mul M)
  rw [mul_zero,add_zero] at hu
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => dist_nonneg) ?_
  intro u
  dsimp only
  have hbnd : Integrable (fun a => M * ‖K u a - K t a‖) :=
    ((Matrix.int h u).sub (Matrix.int h t)).norm.const_mul M
  rw [dist_eq_norm,← integral_sub (hi u) (hi t),← integral_const_mul,
    ← integral_add (gi u) hbnd]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((hi u).sub (hi t)).norm
      ((gi u).add (((Matrix.int h u).sub (Matrix.int h t)).norm.const_mul M)) ?_)
  filter_upwards [hb u,hb t] with s ha hd
  change ‖F u s - F t s‖ ≤ min _ (2*M*‖K t s‖) + M*‖K u s - K t s‖
  rw [← min_add_add_right]
  refine le_min (le_add_of_nonneg_right (by positivity)) ?_
  have hk := mul_le_mul_of_nonneg_left (norm_sub_norm_le (K u s) (K t s)) hM
  linarith [norm_sub_le (F u s) (F t s)]

theorem matrix_bound {K : EReal → ℝ → ℝ} (h : Matrix K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, (∫ s, ‖K t s‖) ≤ B := by
  let f : EReal → ℝ := fun t => ∫ s, ‖K t s‖
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Matrix.cont h t)
      (fun _ => dist_nonneg) fun u => ?_
    rw [dist_eq_norm,show f u - f t = _ from (integral_sub (Matrix.int h u).norm (Matrix.int h t).norm).symm]
    apply norm_integral_le_of_norm_le ((Matrix.int h u).sub (Matrix.int h t)).norm
    exact ae_of_all _ fun s => abs_norm_sub_norm_le (K u s) (K t s)
  let g : C(EReal,ℝ) := ⟨f,hc⟩
  exact ⟨‖g‖,norm_nonneg _,fun t => (le_abs_self (g t)).trans (g.norm_coe_le_norm t)⟩

abbrev D (n : ℕ) := Metric.sphere (0 : Space n) 1
abbrev surf (n : ℕ) : Measure (D n) := (volume : Measure (Space n)).toSphere
abbrev Symbols := (ℝ × ℝ × ℝ) →ᵇ ℝ

def ratio (t : EReal) (s : ℝ) := atEnds 0 (fun u => exp (-|u-s|)) 0 t

theorem ratio_cont (s : ℝ) : Continuous (fun t => ratio t s) := by
  refine ends_cont (g := fun u => exp (-|u-s|)) (by fun_prop) ?_ ?_
  · refine Real.tendsto_exp_atBot.comp (tendsto_atBot.2 ?_)
    intro b
    filter_upwards [eventually_le_atBot (b+s)] with u hu
    linarith [neg_le_abs (u-s)]
  · refine Real.tendsto_exp_atBot.comp (tendsto_atBot.2 ?_)
    intro b
    filter_upwards [eventually_ge_atTop (s-b)] with u hu
    linarith [le_abs_self (u-s)]

theorem ratio_ok (t : EReal) : ∀ᵐ s, |ratio t s| < 1 := by
  induction t using EReal.rec with
  | bot | top => exact ae_of_all _ fun _ => (abs_zero (α := ℝ)).trans_lt zero_lt_one
  | coe t =>
    filter_upwards [volume.ae_ne t] with s hs
    change |exp (-|t-s|)| < 1
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hs)))

def phase (p : Marks) (i : Bool) (t : EReal) (s : ℝ) :=
  atEnds (exponent p i 1 (min (-1) s) s) (fun u => exponent p i 1 u s)
    (exponent p i 1 (max 1 s) s) t

theorem phase_cont (p : Marks) (i : Bool) (s : ℝ) : Continuous (fun t => phase p i t s) := by
  apply ends_cont (g := fun u => exponent p i 1 u s) (by unfold exponent; fun_prop)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (min (-1) s)] with t ht
    have h : min (-1:ℝ) s ≤ 0 := (min_le_left _ _).trans (by norm_num)
    have u := min_le_right (-1:ℝ) s
    simp only [exponent,max_eq_right h,max_eq_right (ht.trans h),
      max_eq_right (sub_nonpos.mpr u),max_eq_right (sub_nonpos.mpr (ht.trans u))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 s)] with t ht
    have h : 0 ≤ max (1:ℝ) s := zero_le_one.trans (le_max_left _ _)
    have u := le_max_right (1:ℝ) s
    simp only [exponent,max_eq_left h,max_eq_left (h.trans ht),
      max_eq_left (sub_nonneg.mpr u),max_eq_left (sub_nonneg.mpr (u.trans ht)),sub_sub_cancel]

def rad (e : Space n) (ρ : ℝ) (y : D n) := ‖e - ρ • (y : Space n)‖

theorem rad_ge {e : Space n} (he : ‖e‖ = 1) (ρ : ℝ) (y : D n) :
    1 - |ρ| ≤ rad e ρ y := by
  have h := norm_sub_norm_le e (ρ • (y : Space n))
  rwa [he,norm_smul,mem_sphere_zero_iff_norm.mp y.2,mul_one] at h

def integrand (e : Space n) (L : ℝ) (q : Symbols) (r a s : ℝ) (y : D n) :=
  q (a,Real.log (2 / rad e r y),s) * rad e r y ^ (-L)

variable {e : Space n} {L m r : ℝ} {p : Marks} {i : Bool}

theorem inner_int (he : ‖e‖ = 1) {v : ℝ} (hv : |v| < 1) (q : Symbols) (L a s : ℝ) :
    Integrable (integrand e L q v a s) (surf n) := by
  have h (y : D n) : 0 < rad e v y := (sub_pos.mpr hv).trans_le (rad_ge he _ _)
  have hc : Continuous (integrand e L q v a s) := by
    have hr : Continuous (rad e v) := by unfold rad; fun_prop
    exact (q.continuous.comp (continuous_const.prodMk
      (((continuous_const.div hr fun y => (h y).ne').log fun y =>
        (div_pos zero_lt_two (h y)).ne').prodMk continuous_const))).mul
      (hr.rpow_const fun y => Or.inl (h y).ne')
  unfold surf
  exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem inner_bound (he : ‖e‖ = 1) {v : ℝ} (hv : |v| < 1) (q : Symbols) (L a s : ℝ) :
    ‖∫ y, integrand e L q v a s y ∂surf n‖ ≤ ‖q‖ * MovingPlanes.angularMass L e v := by
  have hc : Continuous (rad e v) := by unfold rad; fun_prop
  have hi : Integrable (fun y => rad e v y ^ (-L)) (surf n) := by
    unfold surf
    exact (hc.rpow_const fun y => Or.inl ((sub_pos.mpr hv).trans_le (rad_ge he v y)).ne'
      ).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [MovingPlanes.angularMass,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  refine ae_of_all _ fun y => ?_
  have hx : 0 ≤ rad e v y ^ (-L) := Real.rpow_nonneg (norm_nonneg _) _
  rw [integrand,norm_mul,Real.norm_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (q.norm_coe_le_norm _) hx

theorem inner_cont (he : ‖e‖ = 1) (hL : 0 < L) (q : Symbols)
    (p : Marks) (i : Bool) {t : EReal} {s : ℝ} (ht : |ratio t s| < 1) :
    ContinuousAt (fun u => ∫ y, integrand e L q (ratio u s) (phase p i u s) s y ∂surf n) t := by
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have hnear := (ratio_cont s).continuousAt.abs.eventually (gt_mem_nhds hv)
  have h (y) : 0 < rad e (ratio t s) y := (sub_pos.mpr ht).trans_le (rad_ge he _ _)
  refine continuousAt_of_dominated (bound := fun _ => ‖q‖ * (1-v)^(-L))
    (hnear.mono fun _ hu => (inner_int he (hu.trans hv') q L _ _).1) ?_
    (by unfold surf; exact integrable_const _) (ae_of_all _ fun y => ?_)
  · filter_upwards [hnear] with u hu
    refine ae_of_all _ fun y => ?_
    have hr : 1-v ≤ rad e (ratio u s) y := (sub_le_sub_left hu.le 1).trans (rad_ge he _ _)
    rw [integrand,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ rad e (ratio u s) y from norm_nonneg _) _)]
    exact mul_le_mul (q.norm_coe_le_norm _)
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hv') hr (neg_nonpos.mpr hL.le))
      (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  · have hr : ContinuousAt (fun u => rad e (ratio u s) y) t :=
      (continuousAt_const.sub ((ratio_cont s).continuousAt.smul continuousAt_const)).norm
    exact (q.continuous.continuousAt.comp ((phase_cont p i s).continuousAt.prodMk_nhds
      (((continuousAt_const.div hr (h y).ne').log (div_pos zero_lt_two (h y)).ne'
        ).prodMk_nhds continuousAt_const))).mul (hr.rpow_const (Or.inl (h y).ne'))

def entry (e : Space n) (L m r : ℝ) (p : Marks) (i : Bool) (q : Symbols) (t : EReal) (s : ℝ) :=
  (∫ y, integrand e L q (ratio t s) (phase p i t s) s y ∂surf n) *
    exp (-r*|s|) * fullMask p i m t s

theorem entry_meas (e : Space n) (L m r : ℝ) (p : Marks) (i : Bool) (q : Symbols) (t : EReal) :
    Measurable (entry e L m r p i q t) := by
  have hv : Continuous (ratio t) := by
    induction t using EReal.rec with
    | bot | top => exact continuous_const
    | coe t => exact (continuous_const.sub continuous_id).abs.neg.rexp
  have ha : Continuous (phase p i t) := by
    induction t using EReal.rec <;> unfold phase atEnds <;> simp only [EReal.rec] <;>
      unfold exponent HlsLean.ChartEstimates.slope <;> fun_prop
  have hb : Continuous (fullMask p i m t) := by
    induction t using EReal.rec with
    | bot => exact (mask_cont p i m).comp ((continuous_const.min continuous_id).prodMk continuous_id)
    | top => exact (mask_cont p i m).comp ((continuous_const.max continuous_id).prodMk continuous_id)
    | coe t => exact (mask_cont p i m).comp (continuous_const.prodMk continuous_id)
  have hd : Measurable (fun u : ℝ × D n => rad e (ratio t u.1) u.2) := by
    unfold rad
    fun_prop
  have hh : Measurable (fun u : ℝ × D n =>
      integrand e L q (ratio t u.1) (phase p i t u.1) u.1 u.2) :=
    (q.continuous.measurable.comp ((ha.measurable.comp measurable_fst).prodMk
      (((show Measurable (fun _ : ℝ × D n => (2:ℝ)) from measurable_const).div hd).log.prodMk
        measurable_fst))).mul (hd.pow_const (-L))
  have hc : Measurable (fun s : ℝ => exp (-r*|s|)) := by fun_prop
  exact (hh.stronglyMeasurable.integral_prod_right'.measurable.mul hc).mul hb.measurable

def major (e : Space n) (L m r : ℝ) (p : Marks) (i : Bool) :=
  rowK p i (ang L e) ((surf n).real univ) m r

theorem major_ok (he : ‖e‖ = 1) (hL : 0 < L) (hn : L < n) (hm : 0 < m) (hr : 0 < r)
    (p : Marks) (i : Bool) : Matrix (major e L m r p i) := by
  have heq : shape 1 1 (MovingPlanes.sphericalLag L 1 1 e) = ang L e := by
    funext z
    rw [shape,MovingPlanes.sphericalLag,← mul_assoc,← Real.exp_add,
      show 1 * max z 0 + 1 * max (-z) 0 + (-1 * max z 0 - 1 * max (-z) 0) = 0 by ring,
      Real.exp_zero,one_mul]
    rfl
  have h := spherical_shape (σ := surf n) (y := fun v => (v : Space n))
    zero_lt_one zero_lt_one hL he (fun v => by simp) (fun _ => Continuous.measurable (by fun_prop))
    (spherical_subcritical he hL hn zero_lt_one zero_lt_one) (fun z _ => congrFun heq z)
  rw [heq] at h
  exact row_matrix p i hm hr h.2

theorem entry_bound (he : ‖e‖ = 1) (L m r : ℝ) (p : Marks) (i : Bool)
    (q : Symbols) (t : EReal) :
    ∀ᵐ s, ‖entry e L m r p i q t s‖ ≤ ‖q‖ * ‖major e L m r p i t s‖ := by
  filter_upwards [ratio_ok t] with s hs
  have heq : extH (ang L e) ((surf n).real univ) t s = MovingPlanes.angularMass L e (ratio t s) := by
    have hz : MovingPlanes.angularMass L e 0 = (surf n).real univ := by
      simp [MovingPlanes.angularMass,he,surf]
    induction t using EReal.rec with
    | bot | top => exact hz.symm
    | coe t => rfl
  rw [entry,major,rowK,heq,norm_mul,norm_mul,norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  exact (inner_bound he hs q L _ _).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))

end Bridge

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

namespace Bridge

open ChartEstimates
open Real (exp)
open private atEnds extH Matrix Matrix.int fullMask mask mask_ext cut cut_left cut_right
  exponent pen HlsLean.ChartEstimates.slope slope_cases rowK ang kernel_cancel
  from HlsLean.Foundations.ChartEstimates
open private Lag.pull Lag.radialProfile Lag.angular Lag.angular_apply Lag.angular_analytic
  Lag.radius_bounds from HlsLean.Foundations.SmoothAnalyticHessian

variable {e : Space n} {L l m r : ℝ} {p : Marks} {i : Bool}

theorem entry_int (he : ‖e‖ = 1) (hL : 0 < L) (hn : L < n) (hm : 0 < m) (hr : 0 < r)
    (p : Marks) (i : Bool) (q : Symbols) (t : EReal) :
    Integrable (entry e L m r p i q t) :=
  ((Matrix.int (major_ok he hL hn hm hr p i) t).norm.const_mul ‖q‖).mono'
    (entry_meas ..).aestronglyMeasurable (entry_bound he L m r p i q t)

def output (he : ‖e‖ = 1) (hL : 0 < L) (hn : L < n) (hm : 0 < m) (hr : 0 < r)
    (p : Marks) (i : Bool) (q : Symbols) : C(EReal,ℝ) where
  toFun t := ∫ s, entry e L m r p i q t s
  continuous_toFun := by
    refine integral_cont (major_ok he hL hn hm hr p i)
      (entry_int he hL hn hm hr p i q) (norm_nonneg q) (entry_bound he L m r p i q) ?_
    intro t
    filter_upwards [ratio_ok t] with s hs
    exact ((inner_cont he hL q p i hs).mul continuousAt_const).mul
      (mask_ext p i m s).continuousAt

def operator (he : ‖e‖ = 1) (hL : 0 < L) (hn : L < n) (hm : 0 < m) (hr : 0 < r)
    (p : Marks) (i : Bool) : Symbols →L[ℝ] C(EReal,ℝ) := by
  let F := output he hL hn hm hr p i
  have hi := entry_int he hL hn hm hr p i
  let T : Symbols →ₗ[ℝ] C(EReal,ℝ) := by
    refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
    · intro a b
      ext t
      change (∫ s, entry e L m r p i (a+b) t s) =
        (∫ s, entry e L m r p i a t s) + ∫ s, entry e L m r p i b t s
      rw [← integral_add (hi a t) (hi b t)]
      apply integral_congr_ae
      filter_upwards [ratio_ok t] with s hs
      have h (y) : integrand e L (a+b) (ratio t s) (phase p i t s) s y =
          integrand e L a (ratio t s) (phase p i t s) s y +
          integrand e L b (ratio t s) (phase p i t s) s y := add_mul _ _ _
      simp only [entry,h,integral_add (inner_int he hs a _ _ _) (inner_int he hs b _ _ _),add_mul]
    · intro c a
      ext t
      change (∫ s, entry e L m r p i (c • a) t s) = c * ∫ s, entry e L m r p i a t s
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun s => ?_
      have h (y) : integrand e L (c • a) (ratio t s) (phase p i t s) s y =
          c * integrand e L a (ratio t s) (phase p i t s) s y := mul_assoc _ _ _
      simp only [entry,h,integral_const_mul,mul_assoc]
  let b := matrix_bound (major_ok he hL hn hm hr p i)
  let B := b.choose
  have hB : 0 ≤ B := b.choose_spec.1
  have hb := b.choose_spec.2
  refine T.mkContinuous B fun q => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have h := norm_integral_le_of_norm_le
    ((Matrix.int (major_ok he hL hn hm hr p i) t).norm.const_mul ‖q‖)
    (entry_bound he L m r p i q t)
  rw [integral_const_mul,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

theorem exponent_le (p : Marks) (i : Bool) {l : ℝ} (hl : 0 < l)
    (t s : ℝ) (he : cut p i t s ≠ 1) : exponent p i l t s ≤ l := by
  have e : max t 0 - max (t-s) 0 - max s 0 ≤ 0 := by
    have h : max t 0 ≤ max (t-s) 0 + max s 0 := max_le
      (by linarith [le_max_left (t-s) 0,le_max_left s 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith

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

theorem exponent_hom (p : Marks) (i : Bool) (l t s : ℝ) :
    exponent p i l t s = l * exponent p i 1 t s := by
  unfold exponent pen HlsLean.ChartEstimates.slope
  split_ifs <;> ring

def pre (f : C(ℝ × ℝ × ℝ,ℝ)) : Bnd →L[ℝ] Symbols :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ f

def shift (d : ℝ) := exp d • Lag.radialProfile.curve d

def symbol (m L l : ℝ) (f : Bnd) : Symbols :=
  pre ⟨fun u => 1-u.1,by fun_prop⟩ ((Lag.pull ⟨id,continuous_id⟩) (shift (l-m))) *
    pre ⟨fun u => u.2.1,by fun_prop⟩ ((Lag.pull ⟨id,continuous_id⟩) (Lag.angular (L-l))) *
    pre ⟨fun u => u.2.2,by fun_prop⟩ f

theorem symbol_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    {k : ℕ∞ω} {a : V → ℝ} {f : V → Bnd} (ha : AnalyticAt ℝ a x)
    (hm : m < a x) (hL : a x < L) (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => symbol m L (a y) (f y)) x := by
  have hd : AnalyticAt ℝ (fun y => a y - m) x := ha.sub analyticAt_const
  have hb : AnalyticAt ℝ (fun y => shift (a y - m)) x :=
    hd.rexp.smul ((Lag.radialProfile.analytic (sub_pos.mpr hm)).comp (f := fun y => a y - m) hd)
  have hc := Lag.angular_analytic (r := fun y => L-a y)
    (analyticAt_const.sub ha) (sub_pos.mpr hL)
  unfold symbol
  exact (((pre _).contDiff.contDiffAt.comp x
    ((Lag.pull _).contDiff.contDiffAt.comp x hb.contDiffAt)).mul
    ((pre _).contDiff.contDiffAt.comp x ((Lag.pull _).contDiff.contDiffAt.comp x
      hc.contDiffAt))).mul ((pre _).contDiff.contDiffAt.comp x hf)

theorem shift_cancel (p : Marks) (i : Bool) (hm : m < l) (t s : ℝ) :
    shift (l-m) (1 - exponent p i 1 t s) * mask p i m t s = mask p i l t s := by
  by_cases h : cut p i t s = 1
  · simp [mask,h]
  change exp (l-m) * Lag.radialProfile.curve (l-m) (1 - exponent p i 1 t s) * _ = _
  rw [Decay.Profile.curve_apply _ (sub_pos.mpr hm)]
  simp only [Lag.radialProfile,abs_of_nonneg (sub_nonneg.mpr (exponent_le p i zero_lt_one t s h)),
    mask,exponent_hom p i m,exponent_hom p i l,← Real.exp_add]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem entry_eq (he : ‖e‖ = 1) (hL : l < L) (hm : m < l) (p : Marks) (i : Bool)
    (r : ℝ) (f : Bnd) (t s : ℝ) (hs : s ≠ t) :
    entry e L m r p i (symbol m L l f) t s = rowK p i (ang l e) 0 l r t s * f s := by
  let d := shift (l-m) (1-exponent p i 1 t s)
  have h (y : D n) : integrand e L (symbol m L l f) (ratio t s) (phase p i t s) s y =
      (d * f s) * rad e (ratio t s) y ^ (-l) := by
    obtain ⟨hp,hb⟩ := Lag.radius_bounds he (sub_ne_zero.mpr (Ne.symm hs)) y
    change 0 < rad e (ratio t s) y at hp
    change rad e (ratio t s) y ≤ 2 at hb
    change d * Lag.angular (L-l) (Real.log (2/rad e (ratio t s) y)) * f s *
      rad e (ratio t s) y ^ (-L) = _
    rw [Lag.angular_apply (sub_pos.mpr hL) hp hb,
      show rad e (ratio t s) y ^ (-l) =
        rad e (ratio t s) y ^ (L-l) * rad e (ratio t s) y ^ (-L) by
          rw [← Real.rpow_add hp,show L-l + -L = -l by ring]]
    ring
  simp only [entry,h,integral_const_mul]
  change d * f s * ang l e (t-s) * exp (-r*|s|) * mask p i m t s =
    ang l e (t-s) * exp (-r*|s|) * mask p i l t s * f s
  rw [← shift_cancel p i hm]
  unfold d
  ring

open private bounded_remainder from HlsLean.Foundations.TailsAndChart
open private angles from HlsLean.Foundations.ChartEstimates

theorem reduced_eq (p : Marks) (i : Bool) {G : ℝ → ℝ} (hi : Integrable G)
    (f : Bnd) (t : ℝ) :
    reduced p i G f t = ∫ z, G z * (1-cut p i t (t-z)) * f (t-z) := by
  let J := fun (b : Bool) (z : ℝ) => χ p i b t * (G z * (χ p i b (t-z) * f (t-z)))
  have hj (b : Bool) : Integrable (J b) := by
    have h : Continuous (fun z => χ p i b (t-z)) :=
      (χ_cont _ _ _).comp (continuous_const.sub continuous_id)
    refine (hi.mul_bdd (h.mul (f.continuous.comp (continuous_const.sub continuous_id))
      ).aestronglyMeasurable (c := ‖f‖) (ae_of_all _ fun z => ?_)).const_mul _
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bounds _ _ _ _).2).trans
      (f.norm_coe_le_norm _)
  have ha : Integrable (fun z => J true z + J false z) := (hj true).add (hj false)
  have he : reduced p i G f t = (∫ z, G z * f (t-z)) - ∫ z, J true z + J false z := by
    rw [integral_add (hj true) (hj false)]
    unfold reduced J conv
    rw [integral_const_mul,integral_const_mul]
  rw [he,← integral_sub (bounded_remainder hi f.continuous f.norm_coe_le_norm t) ha]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [J,cut]
  ring

theorem transfer (he : ‖e‖ = 1) (hL : 0 < L) (hn : L < n) (hm : 0 < m)
    (hr : 0 < r) (hl : l < L) (hj : m < l) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b=l) (p : Marks) (i : Bool) (F f : Bnd)
    (hf : ∀ s, F s = weight (pen p i true l-a-r) (pen p i false l-b-r) s * f s) (t : ℝ) :
    weight a b t * operator he hL hn hm hr p i (symbol m L l F) t =
      reduced p i (MovingPlanes.sphericalLag l a b e) f t := by
  change weight a b t * (∫ s, entry e L m r p i (symbol m L l F) t s) = _
  rw [reduced_eq p i (spherical_subcritical he (hm.trans hj) (hl.trans hn) ha hb),
    ← integral_const_mul,← integral_sub_left_eq_self
      (fun z => MovingPlanes.sphericalLag l a b e z * (1-cut p i t (t-z)) * f (t-z)) volume t]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne t] with s hst
  rw [entry_eq he hl hj _ _ _ _ _ _ hst,hf,sub_sub_cancel,kernel_cancel p i 0 r hs,
    (angles (l := l) (A := a) (B := b) (e := e) (t-s)).1]
  ring

/-- Both endpoint values are produced by the operator. In particular this
does not differentiate the totalized inverse coordinates outside their range. -/
theorem normalized_row {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞ω} {x : V} {a b l : V → ℝ} {f : V → ℝ → ℝ} (he : ‖e‖ = 1)
    (p : Marks) (i : Bool) (hl : AnalyticAt ℝ l x) (hp : 0 < l x) (hn : l x < n)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h₁ : 0 < a x) (h₂ : 0 < b x)
    (hs : ∀ y, a y + b y = l y) (hr : 0 < r) (hf : Family k x f)
    (hF : Family k x (fun y s =>
      weight (pen p i true (l y)-a y-r) (pen p i false (l y)-b y-r) s * f y s)) :
    ∃ g : V → C(EReal,ℝ), ContDiffAt ℝ k g x ∧
      ∀ᶠ y in 𝓝 x, ∀ t : ℝ, weight (a y) (b y) t * g y t =
        reduced p i (MovingPlanes.sphericalLag (l y) (a y) (b y) e) (f y) t := by
  obtain ⟨F,hF,hF'⟩ := hF
  obtain ⟨f',_,hf'⟩ := hf
  obtain ⟨m,hm,hd⟩ := exists_between hp
  obtain ⟨L,hL,hj⟩ := exists_between hn
  let T := operator he (hp.trans hL) hj hm hr p i
  refine ⟨_,T.contDiff.contDiffAt.comp x (symbol_smooth hl hd hL hF),?_⟩
  filter_upwards [hF',hf',hl.continuousAt.eventually (lt_mem_nhds hd),
    hl.continuousAt.eventually (gt_mem_nhds hL),ha.eventually (lt_mem_nhds h₁),
    hb.eventually (lt_mem_nhds h₂)] with y hy hu hv hw hy₁ hy₂ t
  rw [← show (f' y : ℝ → ℝ) = f y from funext hu]
  exact transfer he (hp.trans hL) hj hm hr hw hv hy₁ hy₂ (hs y) p i (F y) (f' y)
    (by intro s; rw [hu,hy]) t

end Bridge

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## Splitting off the moving exponential rates -/

namespace Scale

open Real (exp)
open MovingPlanes (sphericalLag)

def gap (a b m ε : ℝ) := if m*b = a then ε else 0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def rate (x : V) (ε : ℝ) (a b m : V → ℝ) (y : V) :=
  if m x * b x ≤ a x then m y * b y - gap (a x) (b x) (m x) ε else a y

def Clear (a b m : ℝ) := m*b ≠ a ∧ m*a ≠ b

def Allowed (a b m ε : ℝ) := 0 ≤ ε ∧ (ε = 0 → Clear a b m)

theorem Allowed.swap {a b m ε : ℝ} (h : Allowed a b m ε) : Allowed b a m ε :=
  ⟨h.1,fun hz => (h.2 hz).symm⟩

theorem gap_nn {a b m ε : ℝ} (h : 0 ≤ ε) : 0 ≤ gap a b m ε := by
  unfold gap
  split <;> first | assumption | exact le_rfl

theorem gap_pos {a b m ε : ℝ} (h : Allowed a b m ε) (hb : m*b ≤ a) :
    0 < a - (m*b-gap a b m ε) := by
  rcases hb.eq_or_lt with he|he
  · have hx : ε ≠ 0 := fun h₀ => (h.2 h₀).1 he
    simp only [gap,he,ite_true,sub_sub_cancel]
    exact lt_of_le_of_ne h.1 (Ne.symm hx)
  · exact sub_pos.mpr ((sub_le_self _ (gap_nn h.1)).trans_lt he)

variable {x : V} {ε : ℝ} {a b m l ξ : V → ℝ} {w z : V → C(EReal,ℝ)}
  {p : Marks} {i : Bool} {u : Space n}

theorem rate_analytic (ε : ℝ) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hm : AnalyticAt ℝ m x) : AnalyticAt ℝ (rate x ε a b m) x := by
  unfold rate
  by_cases h : m x*b x ≤ a x
  · simp only [h,ite_true]
    exact (hm.mul hb).sub analyticAt_const
  · simp only [ite_eq_right h]
    exact ha

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem rate_zero (x : V) (a b m : V → ℝ) :
    rate x 0 a b m x = min (a x) (m x * b x) := by
  unfold rate gap
  by_cases h : m x * b x ≤ a x
  · simp [h]
  · simp [h,min_eq_left (not_le.mp h).le]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem rate_tendsto (x : V) (a b m : V → ℝ) :
    Tendsto (fun ε => rate x ε a b m x) (𝓝 0) (𝓝 (min (a x) (m x*b x))) := by
  rw [← rate_zero]
  change ContinuousAt (fun ε => rate x ε a b m x) 0
  unfold rate gap
  split_ifs <;> fun_prop

theorem ratio_half (j : Bool) (he : Allowed (a x) (b x) (m x) ε)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hm : AnalyticAt ℝ m x) :
    Family ω x (fun y t =>
      exp (-(a y-rate x ε a b m y) * max (if j then -t else t) 0)) := by
  by_cases h : m x * b x ≤ a x
  · exact Family.half (ha.sub (rate_analytic ε ha hb hm))
      (by simpa only [Pi.sub_apply,rate,ite_eq_left h] using gap_pos he h) j
  · simp only [rate,ite_eq_right h,sub_self,neg_zero,zero_mul,Real.exp_zero]
    exact Family.one

theorem ratio (he : Allowed (a x) (b x) (m x) ε)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hm : AnalyticAt ℝ m x) :
    Family ω x (fun y t => weight (a y - rate x ε a b m y)
      (b y - rate x ε b a m y) t) := by
  apply ((ratio_half true he ha hb hm).mul (ratio_half false he.swap hb ha hm)).congr
  refine .of_forall fun y t => ?_
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,← Real.exp_add,sub_eq_add_neg,neg_mul]

theorem tilt_lag (u : Space n) (l a b d : ℝ) :
    tilt d (sphericalLag l a b u) = sphericalLag l (a+d) (b-d) u := by
  funext t
  rw [tilt,sphericalLag,sphericalLag,← mul_assoc,← Real.exp_add]
  congr 2
  rcases le_total 0 t with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring

def raised (p : Marks) (i j : Bool) (a b m : ℝ) (z : C(EReal,ℝ)) (t : ℝ) :=
  χ p i j t * (weight b a t * z t)^m

theorem support {j : Bool} {t : ℝ} (ht : χ p i j t ≠ 0) : 0 < (if j then -t else t) := by
  unfold χ at ht
  split at ht
  · exact lt_of_not_ge (mt Real.smoothTransition.zero_of_nonpos ht)
  · contradiction

theorem tilted_input (p : Marks) (i j : Bool) (a b m d : ℝ) (z : C(EReal,ℝ))
    (hz : ∀ t : ℝ, 0 ≤ z t) (t : ℝ) :
    tilt (if j then -(m*b-d) else m*a-d) (raised p i j a b m z) t =
      χ p i j t * (exp (-d * max (if j then -t else t) 0) * (z t)^m) := by
  by_cases ht : χ p i j t = 0
  · simp [tilt,raised,ht]
  have hs := support ht
  rw [tilt,raised,Real.mul_rpow (show 0 ≤ weight b a t from (Real.exp_pos _).le) (hz t),
    weight,← Real.exp_mul,mul_left_comm _ (χ p i j t),← mul_assoc _ _ ((z t)^m),
    ← Real.exp_add,max_eq_left hs.le]
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢
  · rw [max_eq_left hs.le,max_eq_right (neg_nonpos.mpr hs.le)]
    congr 3
    ring
  · rw [max_eq_left hs.le,max_eq_right (neg_pos.mp hs).le]
    congr 3
    ring

theorem tilted_out (p : Marks) (i j : Bool) (a b : ℝ) (G f : ℝ → ℝ) (t : ℝ) :
    weight (-a) (-b) t * (χ p i j t * conv G f t) =
    χ p i j t * conv (tilt (if j then -a else b) G) (tilt (if j then -a else b) f) t := by
  by_cases ht : χ p i j t = 0
  · simp [ht]
  have hs := support ht
  rw [← tilt_conv,tilt,weight,mul_left_comm]
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢
  · rw [max_eq_left hs.le,max_eq_right (neg_nonpos.mpr hs.le)]
    simp
  · rw [max_eq_left hs.le,max_eq_right (neg_pos.mp hs).le]
    simp

theorem raised_analytic {j : Bool} {δ : ℝ} (hd : 0 < δ)
    (hz : AnalyticAt ℝ z x) (hz' : ∀ᶠ y in 𝓝 x, ∀ t : ℝ, δ ≤ z y t)
    (hm : AnalyticAt ℝ m x) (hd' : 0 ≤ ε) (p : Marks) (i : Bool) :
    Family ω x (fun y => tilt (if j then -(m y*b y-ε) else m y*a y-ε)
      (raised p i j (a y) (b y) (m y) (z y))) := by
  have h : Family ω x (fun _ t => exp (-ε * max (if j then -t else t) 0)) := by
    rcases hd'.eq_or_lt with h|h
    · simp only [← h,neg_zero,zero_mul,Real.exp_zero]
      exact Family.one
    · exact Family.half analyticAt_const h j
  apply ((Family.cutoff p i j).mul (h.mul
    ((Family.chart hz.contDiffAt).pow hd hz'.self_of_nhds hm.contDiffAt))).congr
  filter_upwards [hz'] with y hy t
  exact (tilted_input _ _ _ _ _ _ _ _ (fun s => hd.le.trans (hy s)) t).symm

structure Data (x : V) (u : Space n) (p : Marks) (i : Bool)
    (l a b m ξ : V → ℝ) (w z : V → C(EReal,ℝ)) : Prop where
  unit : ‖u‖ = 1
  angular : AnalyticAt ℝ l x
  left : AnalyticAt ℝ a x
  right : AnalyticAt ℝ b x
  degree : AnalyticAt ℝ m x
  extra : AnalyticAt ℝ ξ x
  out : AnalyticAt ℝ w x
  src : AnalyticAt ℝ z x
  lower : ∃ δ > 0, ∀ᶠ y in 𝓝 x, ∀ t : ℝ, δ ≤ w y t ∧ δ ≤ z y t
  pos : 0 < a x ∧ 0 < b x ∧ 0 < m x ∧ 0 < l x ∧ l x < n
  markL : p true = some i ↔ m x*b x ≤ a x
  markR : p false = some i ↔ m x*a x ≤ b x
  sum : ∀ y, a y + b y = l y

def raw (u : Space n) (p : Marks) (i : Bool) (l a b m ξ : V → ℝ)
    (w z : V → C(EReal,ℝ)) (y : V) :=
  rowRecon p i (b y) (a y) (m y) (sphericalLag (l y) (a y) (b y) u)
    (fun t => exp (ξ y * ψ t)) (w y) (z y)

def scaled (x : V) (ε : ℝ) (u : Space n) (p : Marks) (i : Bool) (l a b m ξ : V → ℝ)
    (w z : V → C(EReal,ℝ)) (y : V) (t : ℝ) :=
  weight (-(rate x ε a b m y)) (-(rate x ε b a m y)) t * raw u p i l a b m ξ w z y t

def Safe (x : V) (a b m : V → ℝ) (ε : ℝ) :=
  Allowed (a x) (b x) (m x) ε ∧ 0 < rate x ε a b m x ∧ 0 < rate x ε b a m x

variable (D : Data x u p i l a b m ξ w z)

include D in
theorem term (he : Safe x a b m ε) (j : Bool) :
    Family ω x (fun y t => weight (-rate x ε a b m y) (-rate x ε b a m y) t *
      (χ p i j t * conv (sphericalLag (l y) (a y) (b y) u)
        (raised p i j (a y) (b y) (m y) (z y)) t)) := by
  by_cases h : p j = some i
  · let A := rate x ε a b m
    let B := rate x ε b a m
    have hA := rate_analytic ε D.left D.right D.degree
    have hB := rate_analytic ε D.right D.left D.degree
    obtain ⟨ha,hb,_,hl,hn⟩ := D.pos
    obtain ⟨δ,hd,hz⟩ := D.lower
    have hv := hz.mono fun y hy (t : ℝ) => (hy t).2
    simp_rw [tilted_out,tilt_lag]
    apply (Family.cutoff p i j).mul
    cases j
    · have h' := D.markR.mp h
      have hs : 0 < b x - B x := by
        simpa only [B,rate,ite_eq_left h'] using gap_pos he.1.swap h'
      have ht := raised_analytic (a := a) (b := b) (j := false)
        hd D.src hv D.degree (gap_nn (a := b x) (b := a x) (m := m x) he.1.1) p i
      have hr := ht.lag D.unit D.angular (D.left.add hB) (D.right.sub hB)
        hl hn (add_pos ha he.2.2) hs
      simpa only [Pi.add_apply,Pi.sub_apply,rate,h',ite_true,Bool.false_eq_true,ite_false] using hr
    · have h' := D.markL.mp h
      have hs : 0 < a x + -A x := by
        simpa only [A,rate,ite_eq_left h',sub_eq_add_neg] using gap_pos he.1 h'
      have ht := raised_analytic (a := a) (b := b) (j := true)
        hd D.src hv D.degree (gap_nn (a := a x) (b := b x) (m := m x) he.1.1) p i
      have hr := ht.lag D.unit D.angular (D.left.add hA.neg) (D.right.sub hA.neg)
        hl hn hs (by change 0 < b x - -A x; rw [sub_neg_eq_add]; exact add_pos hb he.2.1)
      simpa only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,rate,h',ite_true] using hr
  · simp only [χ,ite_eq_right h,zero_mul,mul_zero]
    exact Family.zero

theorem weight_mul (a b c d t : ℝ) : weight a b t * weight c d t = weight (a+c) (b+d) t := by
  unfold weight
  rw [← Real.exp_add]
  congr 1
  ring

include D in
theorem reconstruct (he : Safe x a b m ε) :
    Family ω x (scaled x ε u p i l a b m ξ w z) := by
  have hb := (ratio he.1 D.left D.right D.degree).mul (Family.chart D.out.contDiffAt)
  apply (hb.add ((Family.factor D.extra.contDiffAt).mul
    ((term D he true).add (term D he false)))).congr
  refine .of_forall fun y t => ?_
  unfold scaled raw rowRecon raised
  dsimp only
  rw [mul_add (weight _ _ t),mul_left_comm _ (exp _),mul_add (weight _ _ t),
    ← mul_assoc _ (weight (a y) (b y) t),weight_mul,neg_add_eq_sub,neg_add_eq_sub]

end Scale

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## Finite order estimates with a loss in the exponential rate

A lower bound depending on the cylinder variable is enough. Each
differentiation at most doubles the exponent needed in this estimate.
-/

namespace Loss

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    {f : V → ℝ → ℝ} {F : V → Bnd} {a : V → ℝ} {w : C₀(ℝ,ℝ)} {j : ℕ}

def ev (t : ℝ) : Bnd →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ t

theorem derive {D : V → V →L[ℝ] Bnd} (hc : ContinuousAt D x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ t, HasFDerivAt (fun z => F z t) ((ev t).comp (D y)) y) :
    HasFDerivAt F (D x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hd (hc (Metric.ball_mem_nhds (D x) hε)))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z => F z t) (f' := fun z => (ev t).comp (D z)) (φ := (ev t).comp (D x))
    (fun z hz => ((hball hz).1 t).hasFDerivWithinAt)
    (fun z hz => by
      have h : dist (D z) (D x) < ε := (hball hz).2
      rw [dist_eq_norm (D z) (D x)] at h
      apply ContinuousLinearMap.opNorm_le_bound _ hε.le
      intro v
      exact (((D z-D x) v).norm_coe_le_norm t).trans
        ((D z-D x).le_of_opNorm_le h.le v))
    (Metric.mem_ball_self hδ) hy

theorem step {D : V → V →L[ℝ] Bnd} (h : Family 0 x f) (hc : ContDiffAt ℝ j D x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ t, HasFDerivAt (fun z => f z t) ((ev t).comp (D y)) y) :
    Family (↑(j+1 : ℕ)) x f := by
  obtain ⟨G,_,hG⟩ := h
  refine ⟨G,?_,hG⟩
  rw [Nat.cast_add,Nat.cast_one,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨D,?_,hc⟩
  have hh : ∀ᶠ y in 𝓝 x, ∀ t, HasFDerivAt (fun z => G z t) ((ev t).comp (D y)) y := by
    filter_upwards [hd,eventually_eventually_nhds.mpr hG] with y hy he t
    exact (hy t).congr_of_eventuallyEq (he.mono fun _ h' => h' t)
  exact ⟨_,(hc.eventually (by simp)).and (eventually_eventually_nhds.mpr hh),
    fun _ hy => derive hy.1.continuousAt hy.2⟩

theorem small_tail (w : C₀(ℝ,ℝ)) {M : ℝ} (hm : 0 < M)
    (h : ∀ᶠ y in 𝓝 x, ∀ t, ContinuousAt (Function.uncurry f) (y,t) ∧ ‖w t * f y t‖ ≤ M) :
    Family 0 x (fun y t => w t ^ 2 * f y t) := by
  classical
  let g := fun y t => w t ^ 2 * f y t
  let P := fun y => ∀ t, ContinuousAt (Function.uncurry f) (y,t) ∧ ‖w t * f y t‖ ≤ M
  have hc (y) (hy : P y) (t) : ContinuousAt (Function.uncurry g) (y,t) :=
    ((w.continuous.continuousAt.comp continuousAt_snd).pow 2).mul (hy t).1
  have hb (y) (hy : P y) (t) : ‖g y t‖ ≤ ‖w t‖ * M := by
    rw [show g y t = w t * (w t * f y t) by unfold g; ring,norm_mul]
    exact mul_le_mul_of_nonneg_left (hy t).2 (norm_nonneg _)
  let G : V → Bnd := fun y => if hy : P y then
    BoundedContinuousFunction.ofNormedAddCommGroup (g y)
      (continuous_iff_continuousAt.mpr fun t => (hc y hy t).comp
        (f := fun t => (y,t)) (continuousAt_const.prodMk_nhds continuousAt_id))
      (‖w‖ * M) (fun t => (hb y hy t).trans
        (mul_le_mul_of_nonneg_right (w.toBCF.norm_coe_le_norm _) hm.le))
    else 0
  have he (y) (hy : P y) (t) : G y t = g y t := by simp [G,hy]
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (show {y | P y} ∈ 𝓝 x from h)
  refine ⟨G,contDiffAt_zero.mpr ⟨U,ho.mem_nhds hx,?_⟩,h.mono fun y hy => he y hy⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  have ht := ((zero_at_infty w).norm.mul_const (2*M))
  rw [norm_zero,zero_mul] at ht
  obtain ⟨K,hK,hb'⟩ := Filter.mem_cocompact.mp (ht (gt_mem_nhds (half_pos hε)))
  have hu : ∀ᶠ z in 𝓝 y, ∀ t ∈ K, ‖g z t - g y t‖ < ε/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro t _
    have hh := ((hc y (hU hy) t).sub ((hc y (hU hy) t).comp
      (f := fun z : V × ℝ => (y,z.2)) (continuousAt_const.prodMk_nhds continuousAt_snd))).norm
    exact hh.eventually (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hy) hu)
  refine ⟨δ,hδ,fun {z} hz => ?_⟩
  have hz' := hd (show z ∈ Metric.ball y δ from hz)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro t
  change ‖G z t - G y t‖ ≤ _
  rw [he z (hU hz'.1),he y (hU hy)]
  by_cases hk : t ∈ K
  · exact (hz'.2 t hk).le
  have ht' : ‖w t‖ * (2*M) < ε/2 := hb' hk
  linarith [norm_sub_le (g z t) (g y t),hb z (hU hz'.1) t,hb y (hU hy) t]

def allowance (j : ℕ) := 2^(j+1)

def damp (w : C₀(ℝ,ℝ)) (j : ℕ) (f : V → ℝ → ℝ) (y : V) (t : ℝ) :=
  w t ^ allowance j * f y t

theorem double (w : C₀(ℝ,ℝ)) (j : ℕ) (t : ℝ) :
    w t ^ allowance (j+1) = w t ^ allowance j * w t ^ allowance j := by
  rw [show allowance (j+1) = allowance j + allowance j by unfold allowance; ring,pow_add]

theorem increase (h : Family j x (damp w j f)) : Family 0 x (damp w (j+1) f) := by
  obtain ⟨F,hF,hf⟩ := h
  refine ⟨fun y => w.toBCF ^ allowance j * F y,
    contDiffAt_const.mul (hF.of_le bot_le),?_⟩
  filter_upwards [hf] with y hy t
  rw [BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.pow_apply,hy,damp,damp,
    double,mul_assoc]
  rfl

theorem base (hF : ContDiffAt ℝ ω F x) (ha : ContDiffAt ℝ ω a x)
    (hp : 0 < a x) (hw : ∀ t, 0 < w t) (h : ∀ᶠ y in 𝓝 x, ∀ t, w t ≤ F y t) :
    Family 0 x (damp w 0 (fun y t => (F y t)⁻¹)) ∧
    Family 0 x (damp w 0 (fun y t => Real.log (F y t))) ∧
    Family 0 x (damp w 0 (fun y t => F y t ^ a y)) := by
  let C := ‖F x‖ + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  have hCp := zero_lt_one.trans_le hC
  have hn : ∀ᶠ y in 𝓝 x, ‖F y‖ < C :=
    hF.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hu := ha.continuousAt.eventually (gt_mem_nhds (lt_add_one (a x)))
  have H : ∀ᶠ y in 𝓝 x, ∀ t, ContinuousAt (fun p : V × ℝ => F p.1 p.2) (y,t) ∧
      ContinuousAt (fun p : V × ℝ => a p.1) (y,t) ∧
      w t ≤ F y t ∧ F y t ≤ C ∧ 0 < a y ∧ a y ≤ a x + 1 := by
    filter_upwards [h,hF.eventually (by decide),ha.eventually (by decide),hn,hu,
      ha.continuousAt.eventually (lt_mem_nhds hp)] with y hy hf hg h₁ h₂ h₃ t
    exact ⟨(hf.continuousAt.comp continuousAt_fst).eval continuousAt_snd,
      hg.continuousAt.comp continuousAt_fst,hy t,
      (le_abs_self _).trans (((F y).norm_coe_le_norm t).trans h₁.le),h₃,h₂.le⟩
  refine ⟨small_tail w one_pos ?_,small_tail w (show 0 < C*C+1 by positivity) ?_,
    small_tail w (show 0 < C*C^(a x+1) by positivity) ?_⟩
  · filter_upwards [H] with y hy t
    obtain ⟨hc,_,hl,_⟩ := hy t
    have hp' := (hw t).trans_le hl
    refine ⟨hc.inv₀ hp'.ne',?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (hw t).le (inv_nonneg.mpr hp'.le)),← div_eq_mul_inv]
    exact (div_le_one hp').mpr hl
  · filter_upwards [H] with y hy t
    obtain ⟨hc,_,hl,hr,_⟩ := hy t
    have hp' := (hw t).trans_le hl
    refine ⟨hc.log hp'.ne',?_⟩
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp')
      rw [Real.log_inv] at hlog
      have hi := (div_le_one hp').mpr hl
      rw [div_eq_mul_inv] at hi
      nlinarith [mul_le_mul_of_nonneg_left hlog (hw t).le,hw t,sq_nonneg C]
    · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp') (hw t).le,
        mul_le_mul (hl.trans hr) hr hp'.le hCp.le,hw t]
  · filter_upwards [H] with y hy t
    obtain ⟨hc,hg,hl,hr,h₁,h₂⟩ := hy t
    have hp' := (hw t).trans_le hl
    have hx := Real.rpow_nonneg hp'.le (a y)
    refine ⟨hc.rpow hg (Or.inl hp'.ne'),?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (hw t).le hx)]
    exact mul_le_mul (hl.trans hr) ((Real.rpow_le_rpow hp'.le hr h₁.le).trans
      (Real.rpow_le_rpow_of_exponent_le hC h₂)) hx hCp.le

def linear (A : V → Bnd) (F : V → Bnd) (y : V) : V →L[ℝ] Bnd :=
  (ContinuousLinearMap.mul ℝ Bnd (A y)).comp (fderiv ℝ F y)

theorem linear_smooth {A : V → Bnd} (hA : ContDiffAt ℝ j A x)
    (hF : ContDiffAt ℝ ω F x) : ContDiffAt ℝ j (linear A F) x := by
  let T : Bnd →L[ℝ] (Bnd →L[ℝ] Bnd) := ContinuousLinearMap.mul ℝ Bnd
  have hc : ContDiff ℝ j T := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Bnd) (F := Bnd →L[ℝ] Bnd) T
  have h := hc.contDiffAt.comp x hA
  exact h.clm_comp (hF.fderiv_right le_top)

theorem all_orders (hF : ContDiffAt ℝ ω F x) (ha : ContDiffAt ℝ ω a x)
    (hp : 0 < a x) (hw : ∀ t, 0 < w t) (h : ∀ᶠ y in 𝓝 x, ∀ t, w t ≤ F y t) (j : ℕ) :
    Family j x (damp w j (fun y t => (F y t)⁻¹)) ∧
    Family j x (damp w j (fun y t => Real.log (F y t))) ∧
    Family j x (damp w j (fun y t => F y t ^ a y)) := by
  induction j with
  | zero => exact base hF ha hp hw h
  | succ j ih =>
    have h₁ := increase ih.1
    have h₂ := increase ih.2.1
    have h₃ := increase ih.2.2
    obtain ⟨⟨I,hI,hI'⟩,⟨L,hL,hL'⟩,⟨P,hP,hP'⟩⟩ := ih
    have hd : ∀ᶠ y in 𝓝 x, ∀ t, 0 < F y t ∧
        HasFDerivAt (fun z => F z t) ((ev t).comp (fderiv ℝ F y)) y ∧
        HasFDerivAt a (fderiv ℝ a y) y := by
      filter_upwards [h,hF.eventually (by decide),ha.eventually (by decide)] with y hy hf hg t
      exact ⟨(hw t).trans_le (hy t),(ev t).hasFDerivAt.comp y
        (hf.differentiableAt (by decide)).hasFDerivAt,
        (hg.differentiableAt (by decide)).hasFDerivAt⟩
    refine ⟨step h₁ (linear_smooth ((hI.mul hI).neg) hF) ?_,
      step h₂ (linear_smooth (contDiffAt_const (c := w.toBCF ^ allowance j) |>.mul hI) hF) ?_,
      step h₃ ((linear_smooth ((ha.of_le le_top).smul (hP.mul hI)) hF).add
        ((ha.fderiv_right le_top).smulRight (hP.mul hL))) ?_⟩
    · filter_upwards [hd,hI'] with y hy hI₀ t
      obtain ⟨hu,hf,_⟩ := hy t
      apply (((hasDerivAt_inv hu.ne').comp_hasFDerivAt y hf).const_mul
        (w t ^ allowance (j+1))).congr_fderiv
      ext v
      change w t ^ allowance (j+1) * (-((F y t)^2)⁻¹ * (fderiv ℝ F y v t)) =
        -(I y t * I y t) * (fderiv ℝ F y v t)
      rw [hI₀,damp,double,← inv_pow]
      ring
    · filter_upwards [hd,hI'] with y hy hI₀ t
      obtain ⟨hu,hf,_⟩ := hy t
      apply ((hf.log hu.ne').const_mul (w t ^ allowance (j+1))).congr_fderiv
      ext v
      change w t ^ allowance (j+1) * ((F y t)⁻¹ * fderiv ℝ F y v t) =
        (w.toBCF ^ allowance j) t * I y t * fderiv ℝ F y v t
      rw [hI₀,damp,double,BoundedContinuousFunction.pow_apply]
      change _ = w t ^ allowance j * _ * _
      ring
    · filter_upwards [hd,hI',hL',hP'] with y hy hI₀ hL₀ hP₀ t
      obtain ⟨hu,hf,hg⟩ := hy t
      apply ((hf.rpow hg hu).const_mul (w t ^ allowance (j+1))).congr_fderiv
      ext v
      change w t ^ allowance (j+1) * ((a y * F y t ^ (a y - 1)) * fderiv ℝ F y v t +
          (F y t ^ a y * Real.log (F y t)) * fderiv ℝ a y v) =
        (a y * (P y t * I y t)) * fderiv ℝ F y v t + fderiv ℝ a y v * (P y t * L y t)
      rw [hI₀,hL₀,hP₀,Real.rpow_sub_one hu.ne',div_eq_mul_inv,double]
      unfold damp
      ring

end Loss

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## Matching the lower bound at a threshold -/

namespace Scale

open Real (exp)
open private Lag.radialProfile from HlsLean.Foundations.SmoothAnalyticHessian
open private weighted_sandwich from HlsLean.Foundations.TailsAndChart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V} {ε : ℝ}
    {a b m l ξ : V → ℝ} {w z : V → C(EReal,ℝ)} {p : Marks} {i : Bool} {u : Space n}

theorem near_rate (he : 0 ≤ ε) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hm : AnalyticAt ℝ m x) :
    ∀ᶠ y in 𝓝 x, rate x ε a b m x = min (a x) (m x*b x) ∨
      a y - rate x ε a b m y ≤ 2*ε := by
  by_cases h : rate x ε a b m x = min (a x) (m x*b x)
  · exact .of_forall fun _ => .inl h
  have hp : 0 < ε := he.lt_of_ne fun hz => h (hz ▸ rate_zero x a b m)
  have heq : m x*b x = a x := by
    by_contra hn
    apply h
    rw [← rate_zero]
    simp only [rate,gap,ite_eq_right hn]
  have hu : a x - rate x ε a b m x < 2*ε := by
    simp [rate,heq,gap]
    linarith
  exact ((ha.continuousAt.sub (rate_analytic ε ha hb hm).continuousAt).eventually
    (gt_mem_nhds hu)).mono fun _ hy => Or.inr hy.le

def Floor (x : V) (a b m : V → ℝ) (f : V → ℝ → ℝ) :=
  ∃ c > 0, ∀ t, c * weight (min (a x) (m x*b x)) (min (b x) (m x*a x)) t ≤ f x t

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem floor_of_tail {f : V → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ t, c * (if 0 ≤ t then tail (b x) (m x*a x) t
      else tail (a x) (m x*b x) (-t)) ≤ f x t) : Floor x a b m f := by
  let K := max 1 (max (a x-m x*b x) (b x-m x*a x))
  have hK : 1 ≤ K := le_max_left _ _
  have hx := zero_lt_one.trans_le hK
  refine ⟨c/K,div_pos hc hx,fun t => le_trans ?_ (h t)⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hx,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  split
  · rename_i ht
    rw [weight,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht),mul_zero,zero_sub,← neg_mul,
      mul_comm _ K]
    exact (tail_sandwich hK ((le_max_right _ _).trans (le_max_right _ _)) ht).1
  · rename_i ht
    have h' := (not_le.mp ht).le
    rw [weight,max_eq_right h',max_eq_left (neg_nonneg.mpr h'),mul_zero,sub_zero,mul_comm _ K]
    exact (tail_sandwich hK ((le_max_left _ _).trans (le_max_right _ _)) (neg_nonneg.mpr h')).1

variable (D : Data x u p i l a b m ξ w z)

include D in
theorem baseline (ε : ℝ) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 x, ∀ t, δ *
      weight (a y-rate x ε a b m y) (b y-rate x ε b a m y) t ≤
        scaled x ε u p i l a b m ξ w z y t := by
  obtain ⟨δ,hd,hz⟩ := D.lower
  obtain ⟨ha,hb,hm,hl,hn⟩ := D.pos
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [hz,D.left.continuousAt.eventually (lt_mem_nhds ha),
    D.right.continuousAt.eventually (lt_mem_nhds hb),D.degree.continuousAt.eventually
      (lt_mem_nhds hm),D.angular.continuousAt.eventually (lt_mem_nhds hl),
    D.angular.continuousAt.eventually (gt_mem_nhds hn)] with y hy hy₁ hy₂ hy₃ hy₄ hy₅ t
  have hlo (s : EReal) : δ/2 < z y s := by
    apply (half_lt_self hd).trans_le
    induction s using EReal.rec with
    | coe t => exact (hy t).2
    | bot => exact ge_of_tendsto ((z y).continuous.tendsto _ |>.comp EReal.tendsto_coe_atBot)
                (.of_forall fun s => (hy s).2)
    | top => exact ge_of_tendsto ((z y).continuous.tendsto _ |>.comp EReal.tendsto_coe_atTop)
                (.of_forall fun s => (hy s).2)
  have h0 : weight (a y) (b y) t * w y t ≤ raw u p i l a b m ξ w z y t :=
    (weighted_sandwich (a := p) (i := i) hy₂ hy₁ hy₃
      (spherical_subcritical D.unit hy₄ hy₅ hy₁ hy₂)
      (ae_of_all _ (MovingPlanes.sphericalLag_nonneg _ _ _ _)) (half_pos hd) hlo
      (fun s => Real.exp_pos (ξ y * ψ s)) t).1
  unfold scaled
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
  rw [← mul_assoc,weight_mul,neg_add_eq_sub,neg_add_eq_sub,mul_comm (δ/2)]
  exact mul_le_mul_of_nonneg_left ((half_lt_self hd).le.trans (hy t).1) (Real.exp_pos _).le

include D in
theorem scaled_lower (he : Safe x a b m ε) (h : Floor x a b m (raw u p i l a b m ξ w z)) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ∀ t, κ * exp (-(2*ε)*|t|) ≤ scaled x ε u p i l a b m ξ w z y t := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨δ,hd,hb⟩ := baseline D ε
  obtain ⟨F,hF,hF'⟩ := reconstruct D he
  let κ := min δ (c/2)
  have hk : 0 < κ := lt_min hd (half_pos hc)
  refine ⟨κ,hk,?_⟩
  filter_upwards [hb,near_rate he.1.1 D.left D.right D.degree,
    near_rate he.1.1 D.right D.left D.degree,hF',
    hF.continuousAt.eventually (Metric.ball_mem_nhds (F x) (half_pos hc))]
    with y hy hL hR heq hr t
  have hsmall : κ * exp (-(2*ε)*|t|) ≤ κ := mul_le_of_le_one_right hk.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg zero_le_two he.1.1)) (abs_nonneg _)))
  have hbig (h : weight (-rate x ε a b m x) (-rate x ε b a m x) t *
      weight (min (a x) (m x*b x)) (min (b x) (m x*a x)) t = 1) :
      κ ≤ scaled x ε u p i l a b m ξ w z y t := by
    have h₀ : c ≤ F x t := by
      rw [hF'.self_of_nhds,scaled]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos _).le)
      rw [mul_left_comm,h,mul_one]
    rw [← heq]
    rw [dist_eq_norm] at hr
    have hu : |F y t - F x t| < c / 2 := ((F y - F x).norm_coe_le_norm t).trans_lt hr
    exact (min_le_right _ _).trans (by linarith [(abs_lt.mp hu).1])
  have hbase (h : -(2*ε)*|t| ≤
      -(a y-rate x ε a b m y)*max (-t) 0 - (b y-rate x ε b a m y)*max t 0) :=
    (mul_le_mul (show κ ≤ δ from min_le_left _ _) (Real.exp_le_exp.mpr h)
      (Real.exp_pos _).le hd.le).trans (hy t)
  rcases le_total t 0 with ht|ht
  · rcases hL with he|he
    · apply hsmall.trans
      apply hbig
      rw [weight_mul,he,neg_add_cancel,weight,max_eq_right ht]
      simp
    · apply hbase
      rw [abs_of_nonpos ht,max_eq_left (neg_nonneg.mpr ht),max_eq_right ht,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (neg_le_neg he) (neg_nonneg.mpr ht)
  · rcases hR with he|he
    · apply hsmall.trans
      apply hbig
      rw [weight_mul,he,neg_add_cancel,weight,max_eq_right (neg_nonpos.mpr ht)]
      simp
    · apply hbase
      rw [abs_of_nonneg ht,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht),mul_zero,zero_sub,
        ← neg_mul (b y - rate x ε b a m y)]
      exact mul_le_mul_of_nonneg_right (neg_le_neg he) ht

def cost (k : ℕ∞ω) : ℝ := by
  classical
  exact
    if h : ∃ j : ℕ, (j : ℕ∞ω) = k then Loss.allowance h.choose else 0

theorem cost_nat (j : ℕ) : cost j = Loss.allowance j := by
  have h : ∃ i : ℕ, (i : ℕ∞ω) = (j : ℕ∞ω) := ⟨j,rfl⟩
  rw [cost,dite_eq_left h,show h.choose = j by exact_mod_cast h.choose_spec]

def Orders (k : ℕ∞ω) := k = ω ∨ ∃ j : ℕ, (j : ℕ∞ω) = k

theorem damped {k : ℕ∞ω} (hk : Orders k) {f : V → ℝ → ℝ}
    (hf : Family ω x f) {q : V → ℝ} (hq : AnalyticAt ℝ q x) (hp : 0 < q x)
    (he : 0 ≤ ε) (hω : k = ω → ε = 0) (hpos : ε = 0 → k = ω)
    {κ : ℝ} (hc : 0 < κ) (h : ∀ᶠ y in 𝓝 x, ∀ t, κ * exp (-(2*ε)*|t|) ≤ f y t) :
    Family k x (fun y t => exp (-(cost k*(2*ε))*|t|) * f y t ^ q y) := by
  rcases hk with rfl|⟨j,rfl⟩
  · rw [hω rfl] at h ⊢
    simp only [mul_zero,neg_zero,zero_mul,Real.exp_zero,mul_one,one_mul] at h ⊢
    exact hf.pow hc h.self_of_nhds hq.contDiffAt
  · have hε : 0 < 2*ε := mul_pos zero_lt_two (he.lt_of_ne fun hz => by
      have := hpos hz.symm
      simp at this)
    let W := κ • Lag.radialProfile.curve (2*ε)
    have hw (t) : W t = κ * exp (-(2*ε)*|t|) := by
      change κ * Lag.radialProfile.curve (2*ε) t = _
      rw [Decay.Profile.curve_apply _ hε]
      rfl
    obtain ⟨F,hF,hF'⟩ := hf
    have hlim : ∀ᶠ y in 𝓝 x, ∀ t, W t ≤ F y t := by
      filter_upwards [h,hF'] with y hy he t
      rw [hw,he]
      exact hy t
    have hu := (Loss.all_orders hF hq.contDiffAt hp
      (fun t => by rw [hw]; exact mul_pos hc (Real.exp_pos _)) hlim j).2.2
    apply (Family.scale (contDiffAt_const (c := (κ ^ Loss.allowance j)⁻¹)) hu).congr
    filter_upwards [hF'] with y hy t
    rw [Loss.damp,hw,mul_pow,hy,cost_nat,← Real.exp_nat_mul,← mul_assoc,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_mul]
    congr 2
    ring

theorem weight_power (a b t v q : ℝ) (hv : 0 < v) :
    (weight a b t * v)^q = weight (q*a) (q*b) t * v^q := by
  rw [Real.mul_rpow (show 0 ≤ weight a b t from (Real.exp_pos _).le) hv.le,
    weight,weight,← Real.exp_mul]
  congr 2
  ring

theorem weight_same (a t : ℝ) : weight a a t = exp (-a*|t|) := by
  unfold weight
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,mul_zero,sub_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,mul_zero,zero_sub,neg_mul]

include D in
theorem powered {k : ℕ∞ω} (hk : Orders k) (hω : k = ω → Clear (a x) (b x) (m x))
    (h : Floor x a b m (raw u p i l a b m ξ w z)) {q c d : V → ℝ}
    (hq : AnalyticAt ℝ q x) (hc : AnalyticAt ℝ c x) (hd : AnalyticAt ℝ d x) (hp : 0 < q x)
    (h₁ : 0 < c x + q x * min (a x) (m x*b x))
    (h₂ : 0 < d x + q x * min (b x) (m x*a x)) :
    Family k x (fun y t => weight (c y) (d y) t * raw u p i l a b m ξ w z y t ^ q y) := by
  have hnear : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < rate x ε a b m x ∧ 0 < rate x ε b a m x ∧
      0 < c x + q x * rate x ε a b m x - cost k*(2*ε) ∧
      0 < d x + q x * rate x ε b a m x - cost k*(2*ε) := by
    obtain ⟨ha,hb,hm,_⟩ := D.pos
    have hl := rate_tendsto x a b m
    have hr := rate_tendsto x b a m
    have H := ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul 2).const_mul (cost k)
    simp only [mul_zero] at H
    exact (hl.eventually (lt_mem_nhds (lt_min ha (mul_pos hm hb)))).and
      ((hr.eventually (lt_mem_nhds (lt_min hb (mul_pos hm ha)))).and
        ((((hl.const_mul (q x)).const_add (c x)).sub H).eventually
          (lt_mem_nhds (by simpa using h₁)) |>.and
         ((((hr.const_mul (q x)).const_add (d x)).sub H).eventually
          (lt_mem_nhds (by simpa using h₂)))))
  obtain ⟨ε,he,h₀,hε,ha,hb,hl,hr⟩ : ∃ ε, 0 ≤ ε ∧ (ε = 0 ↔ k = ω) ∧
      Allowed (a x) (b x) (m x) ε ∧ 0 < rate x ε a b m x ∧ 0 < rate x ε b a m x ∧
      0 < c x + q x * rate x ε a b m x - cost k*(2*ε) ∧
      0 < d x + q x * rate x ε b a m x - cost k*(2*ε) := by
    by_cases hw : k = ω
    · exact ⟨0,le_rfl,iff_of_true rfl hw,⟨le_rfl,fun _ => hω hw⟩,hnear.self_of_nhds⟩
    · obtain ⟨ε,he,hε⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
        (hnear.filter_mono nhdsWithin_le_nhds)).exists
      have hpε : 0 < ε := he
      exact ⟨ε,hpε.le,iff_of_false hpε.ne' hw,⟨hpε.le,fun hz => (hpε.ne' hz).elim⟩,hε⟩
  have hs : Safe x a b m ε := ⟨hε,ha,hb⟩
  obtain ⟨κ,hκ,hf⟩ := scaled_lower D hs h
  let r := cost k * (2*ε)
  have hu := damped hk (reconstruct D hs) hq hp he h₀.mpr h₀.mp hκ hf
  have hA : AnalyticAt ℝ (fun y => c y + q y * rate x ε a b m y - r) x :=
    (hc.add (hq.mul (rate_analytic ε D.left D.right D.degree))).sub analyticAt_const
  have hB : AnalyticAt ℝ (fun y => d y + q y * rate x ε b a m y - r) x :=
    (hd.add (hq.mul (rate_analytic ε D.right D.left D.degree))).sub analyticAt_const
  apply ((Family.decay hA hB hl hr).mul hu).congr
  filter_upwards [hf] with y hy t
  have ht := (mul_pos hκ (Real.exp_pos _)).trans_le (hy t)
  have hv : 0 < raw u p i l a b m ξ w z y t := pos_of_mul_pos_right ht (Real.exp_pos _).le
  rw [scaled,weight_power _ _ _ _ _ hv,← weight_same r t,← mul_assoc,weight_mul,
    ← mul_assoc,weight_mul]
  congr 2 <;> ring

end Scale

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## Variable-order residual and mass -/

namespace Scale

open private pen return_rate decay_int from HlsLean.Foundations.ChartEstimates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    {a b m l ξ q ζ : V → ℝ} {w z : V → C(EReal,ℝ)} {p : Marks} {i : Bool} {u : Space n}
    {k : ℕ∞ω}

theorem margin {a b m q l : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hq : 0 < q) (hp : 1 < q*m) (hs : a+b=l) (p : Marks) (i j : Bool)
    (he : p j = some i ↔ m*b ≤ a) :
    0 < pen p i j l - a + m * min b (q*a) := by
  by_cases h : p j = some i
  · rw [pen,ite_eq_left h,← hs,add_sub_cancel_left]
    exact add_pos hb (mul_pos hm (lt_min hb (mul_pos hq ha)))
  · rw [pen,ite_eq_right h]
    linarith [return_rate ha hm hp (not_le.mp (mt he.mpr h))]

theorem pen_analytic (p : Marks) (i j : Bool) (hl : AnalyticAt ℝ l x) :
    AnalyticAt ℝ (fun y => pen p i j (l y)) x := by
  unfold pen
  by_cases h : p j = some i
  · simp only [h,ite_true]
    exact hl
  · simp only [ite_eq_right h]
    exact analyticAt_const

theorem row (D : Data x u p i l a b m ξ w z) (J : Data x u p (!i) l b a q ζ z w)
    (hk : Orders k) (hω : k = ω → Clear (b x) (a x) (q x)) (hp : 1 < q x*m x)
    (h : Floor x b a q (raw u p (!i) l b a q ζ z w)) :
    ∃ g : V → C(EReal,ℝ), ContDiffAt ℝ k g x ∧
      ∀ᶠ y in 𝓝 x, ∀ t : ℝ, weight (a y) (b y) t * g y t =
        reduced p i (MovingPlanes.sphericalLag (l y) (a y) (b y) u)
          (power (m y) (raw u p (!i) l b a q ζ z w y)) t := by
  obtain ⟨ha,hb,hm,hl,hn⟩ := D.pos
  have hq := J.pos.2.2.1
  have hs := margin ha hb hm hq hp (D.sum x) p i true D.markL
  have ht := margin hb ha hm hq hp (J.sum x) p i false D.markR
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs ht)
  have hu := powered J hk hω h (c := fun _ => 0) (d := fun _ => 0) D.degree
    analyticAt_const analyticAt_const hm
    (by simpa using mul_pos hm (lt_min hb (mul_pos hq ha)))
    (by simpa using mul_pos hm (lt_min ha (mul_pos hq hb)))
  have hf : Family k x (fun y => power (m y) (raw u p (!i) l b a q ζ z w y)) := by
    apply hu.congr
    exact .of_forall fun y t => by simp [weight,power]
  refine Bridge.normalized_row D.unit p i D.angular hl hn D.left.continuousAt
    D.right.continuousAt ha hb D.sum hr hf ?_
  apply powered J hk hω h D.degree
    (((pen_analytic p i true D.angular).sub D.left).sub analyticAt_const)
    (((pen_analytic p i false D.angular).sub D.right).sub analyticAt_const) hm
  · simp only [Pi.sub_apply]; linarith [(lt_min_iff.mp hr').1]
  · simp only [Pi.sub_apply]; linarith [(lt_min_iff.mp hr').2]

def average {b : ℝ → ℝ} (hb : Integrable b) : Bnd →L[ℝ] ℝ := by
  have hi (f : Bnd) : Integrable (fun t => b t * f t) :=
    hb.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  let L : Bnd →ₗ[ℝ] ℝ := by
    refine { toFun := fun f => ∫ t, b t * f t, map_add' := ?_, map_smul' := ?_ }
    · intro f g
      simp only [BoundedContinuousFunction.add_apply,mul_add,integral_add (hi f) (hi g)]
    · intro c f
      simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_left_comm _ c,integral_const_mul]
  refine L.mkContinuous (∫ t, ‖b t‖) fun f => ?_
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hb.norm.mul_const _) (ae_of_all _ fun t =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg _)))

theorem average_smooth {b : ℝ → ℝ} (hb : Integrable b) {f : V → ℝ → ℝ}
    (hf : Family k x f) :
    ContDiffAt ℝ k (fun y => ∫ t, b t * f y t) x := by
  obtain ⟨F,hF,he⟩ := hf
  apply ((average hb).contDiff.contDiffAt.comp x hF).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact integral_congr_ae (ae_of_all _ fun t => congrArg (b t * ·) (hy t).symm)

theorem moment (D : Data x u p i l a b m ξ w z) (hk : Orders k)
    (hω : k = ω → Clear (a x) (b x) (m x)) (hq : AnalyticAt ℝ q x) (hp : 0 < q x)
    (h : Floor x a b m (raw u p i l a b m ξ w z)) :
    ContDiffAt ℝ k (fun y => ∫ t, raw u p i l a b m ξ w z y t ^ q y) x ∧
    ContDiffAt ℝ k (fun y => ∫ t, Real.sign t * raw u p i l a b m ξ w z y t ^ q y) x := by
  obtain ⟨ha,hb,hm,_⟩ := D.pos
  obtain ⟨r,hr,hu⟩ := exists_between (lt_min (mul_pos hp (lt_min ha (mul_pos hm hb)))
    (mul_pos hp (lt_min hb (mul_pos hm ha))))
  let g := fun y t => weight (-r) (-r) t * raw u p i l a b m ξ w z y t ^ q y
  have hg : Family k x g := powered D hk hω h hq analyticAt_const analyticAt_const hp
    (by linarith [(lt_min_iff.mp hu).1]) (by linarith [(lt_min_iff.mp hu).2])
  have eq (y t) : Real.exp (-r*|t|) * g y t = raw u p i l a b m ξ w z y t ^ q y := by
    rw [← weight_same]
    unfold g
    rw [← mul_assoc,weight_mul]
    simp [weight]
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hi := (decay_int hr).mul_bdd hs.aestronglyMeasurable
    (c := 1) (ae_of_all _ fun t => by unfold Real.sign; split_ifs <;> norm_num)
  constructor
  · simpa only [eq] using average_smooth (decay_int hr) hg
  · have hh := average_smooth hi hg
    apply hh.congr_of_eventuallyEq
    refine .of_forall fun y => integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [mul_comm (Real.exp _),mul_assoc,eq]

end Scale

open Scale
open private ChartEstimates.logistic ChartEstimates.logistic_cont
  from HlsLean.Foundations.ChartEstimates

def expLine (d : ℝ) := NormedSpace.exp (d • (⟨ChartEstimates.logistic,
  ChartEstimates.logistic_cont⟩ : C(EReal,ℝ)))

theorem expLine_apply (d t : ℝ) : expLine d t = Real.exp (d*ψ t) := by
  let ev : C(EReal,ℝ) →+* ℝ :=
    { toFun := fun g => g t
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp ev (ContinuousMap.evalCLM ℝ (t:EReal)).continuous
    (d • (⟨ChartEstimates.logistic,ChartEstimates.logistic_cont⟩ : C(EReal,ℝ)))

theorem expLine_smooth {k : ℕ∞ω} (x : Z) : ContDiffAt ℝ k (fun y : Z => expLine y.2.2) x :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp x
    (contDiffAt_snd.snd.smul contDiffAt_const)

def lagOrder (n : ℕ) (y : Z) := (n:ℝ) - order n y.1
def A (n : ℕ) (y : Z) := left n y.1
def B (n : ℕ) (y : Z) := right n y.1
def P (n : ℕ) (y : Z) := (system n y.1).P
def Q (n : ℕ) (y : Z) := (system n y.1).Q
def pole (n : ℕ) := SecantSpectrum.standardPole n
def φ (y : Z) := y.2.2
def ρ₁ (y : Z) := y.2.1.1
def ρ₂ (y : Z) := y.2.1.2

def U (e : BareExponents n) := raw (pole n) (marks e) true (lagOrder n) (A n) (B n) (Q n) φ ρ₁ ρ₂
def Vv (e : BareExponents n) := raw (pole n) (marks e) false (lagOrder n) (B n) (A n) (P n)
  (fun _ => 0) ρ₂ ρ₁

theorem reverse_lag (n : ℕ) (y : Z) : rev (system n y.1).G =
    MovingPlanes.sphericalLag (lagOrder n y) (B n y) (A n y) (pole n) :=
  funext (sphericalLag_rev _ _ _ _)

theorem recon_eq (e : BareExponents n) (y : Z) : reconstructAt e y = (U e y,Vv e y) := by
  apply Prod.ext
  · rfl
  · funext t
    change weight (B n y) (A n y) t * ρ₂ y t +
      cutRow (marks e) false (system n y.1).G (P n y) (fun t => weight (A n y) (B n y) t * ρ₁ y t) t =
        Vv e y t
    unfold Vv Scale.raw rowRecon
    dsimp only
    rw [← reverse_lag,zero_mul,Real.exp_zero,one_mul]
    simp only [cutRow,Bool.false_eq_true,ite_false,← convRev_eq]
    rfl

@[simp] theorem A₀ (e : BareExponents n) : A n (center e) = e.a - e.β := by rw [e.a_eq]; rfl
@[simp] theorem B₀ (e : BareExponents n) : B n (center e) = e.b - e.γ := by rw [e.b_eq]; rfl
@[simp] theorem P₀ (e : BareExponents n) : P n (center e) = e.P := dual_inv e.hp
@[simp] theorem Q₀ (e : BareExponents n) : Q n (center e) = e.Q := dual_inv e.hq
@[simp] theorem l₀ (e : BareExponents n) : lagOrder n (center e) = (n:ℝ) - e.α := by
  unfold lagOrder center
  exact congrArg ((n:ℝ) - ·) (order_coord e)

theorem data (e : BareExponents n) :
    Data (center e) (pole n) (marks e) true (lagOrder n) (A n) (B n) (Q n) φ ρ₁ ρ₂ ∧
    Data (center e) (pole n) (marks e) false (lagOrder n) (B n) (A n) (P n) (fun _ => 0) ρ₂ ρ₁ := by
  obtain ⟨ha,hb,hp,hq,hl⟩ := rates_analytic e
  have hπ : AnalyticAt ℝ (Prod.fst : Z → Param) (center e) := contDiffAt_fst.analyticAt
  have hA : AnalyticAt ℝ (A n) (center e) := ha.comp (f := (Prod.fst : Z → Param)) (x := center e) hπ
  have hB : AnalyticAt ℝ (B n) (center e) := hb.comp (f := (Prod.fst : Z → Param)) (x := center e) hπ
  have hP : AnalyticAt ℝ (P n) (center e) := hp.comp (f := (Prod.fst : Z → Param)) (x := center e) hπ
  have hQ : AnalyticAt ℝ (Q n) (center e) := hq.comp (f := (Prod.fst : Z → Param)) (x := center e) hπ
  have hL : AnalyticAt ℝ (lagOrder n) (center e) := analyticAt_const.sub (hl.comp (f := (Prod.fst : Z → Param)) (x := center e) hπ)
  have h₁ : AnalyticAt ℝ ρ₁ (center e) := contDiffAt_snd.fst.fst.analyticAt
  have h₂ : AnalyticAt ℝ ρ₂ (center e) := contDiffAt_snd.fst.snd.analyticAt
  have h₃ : AnalyticAt ℝ φ (center e) := contDiffAt_snd.snd.analyticAt
  obtain ⟨δ,hd,hδ⟩ := base_positive e
  have hu : ∀ᶠ y in 𝓝 (center e), ∀ t : ℝ, δ ≤ ρ₁ y t ∧ δ ≤ ρ₂ y t := by
    have h : ContinuousAt (fun y : Z => y.2.1) (center e) := continuousAt_snd.fst
    filter_upwards [h.eventually (Metric.ball_mem_nhds (point e).1 hd)] with y hy t
    exact ⟨(hδ _ hy t).1.le,(hδ _ hy t).2.le⟩
  have h := SecantSpectrum.standardPole_unit e.hn
  obtain ⟨hll,hrl⟩ := mark_iff e.P_pos e.B_pos e.PQ_gt_one
  obtain ⟨hlr,hrr⟩ := mark_iff e.P_pos e.A_pos e.PQ_gt_one
  constructor
  · refine ⟨h,hL,hA,hB,hQ,h₃,h₁,h₂,⟨δ,hd,hu⟩,?_,?_,?_,fun y => left_add_right _ _⟩
    · simp only [A₀,B₀,Q₀,l₀]
      exact ⟨e.A_pos,e.B_pos,e.Q_pos,e.lam_pos,sub_lt_self _ e.hα_pos⟩
    · simp only [A₀,B₀,Q₀]; exact hll
    · simp only [A₀,B₀,Q₀]; exact hlr
  · refine ⟨h,hL,hB,hA,hP,analyticAt_const,h₂,h₁,
      ⟨δ,hd,hu.mono fun _ hy t => (hy t).symm⟩,?_,?_,?_,
      fun y => (add_comm ..).trans (left_add_right _ _)⟩
    · simp only [A₀,B₀,P₀,l₀]
      exact ⟨e.B_pos,e.A_pos,e.P_pos,e.lam_pos,sub_lt_self _ e.hα_pos⟩
    · simp only [A₀,B₀,P₀]; exact hrl
    · simp only [A₀,B₀,P₀]; exact hrr

theorem floors (e : BareExponents n) :
    Floor (center e) (A n) (B n) (Q n) (U e) ∧ Floor (center e) (B n) (A n) (P n) (Vv e) := by
  have h := spherical_tails (p := fun _ : Unit => cylOfExponents e.toGlobal)
    (l := fun _ => (n:ℝ) - e.α) (Z := fun _ => profile e)
    (SecantSpectrum.standardPole_unit e.hn) (fun _ => e.A_pos) (fun _ => e.B_pos)
    (fun _ => ⟨e.P_pos,e.Q_pos,e.PQ_gt_one⟩) continuous_const continuous_const
    continuous_const continuous_const (fun _ => e.lam_pos) (fun _ => sub_lt_self _ e.hα_pos)
    continuous_const (fun _ _ _ => rfl) continuous_const (fun _ => (optimal e).1)
  obtain ⟨c,hc,_,_,ht⟩ := h.2
  have he := (recon_eq e (center e)).symm.trans (base_reconstruct e)
  constructor
  · apply floor_of_tail hc
    intro t
    rw [A₀,B₀,Q₀,show U e (center e) = (fields (profile e)).1 from congrArg Prod.fst he]
    exact (ht () t).1.1
  · apply floor_of_tail hc
    intro t
    rw [A₀,B₀,P₀,show Vv e (center e) = (fields (profile e)).2 from congrArg Prod.snd he]
    exact (ht () t).2.1

def Nonresonant (e : BareExponents n) :=
  Clear (e.a-e.β) (e.b-e.γ) e.Q ∧ Clear (e.b-e.γ) (e.a-e.β) e.P

theorem regular_at (e : BareExponents n) {k : ℕ∞ω} (hk : Orders k) (hω : k = ω → Nonresonant e) :
    ContDiffAt ℝ k (equation e) (center e) ∧ ContDiffAt ℝ k (massAt e) (center e) := by
  obtain ⟨D,J⟩ := data e
  obtain ⟨f,g⟩ := floors e
  have cu : k = ω → Clear (A n (center e)) (B n (center e)) (Q n (center e)) :=
    fun h => by simpa only [A₀,B₀,Q₀] using (hω h).1
  have cv : k = ω → Clear (B n (center e)) (A n (center e)) (P n (center e)) :=
    fun h => by simpa only [A₀,B₀,P₀] using (hω h).2
  have hp : 1 < P n (center e) * Q n (center e) := by rw [P₀,Q₀]; exact e.PQ_gt_one
  obtain ⟨u,hu,hu'⟩ := row D J hk cv hp g
  obtain ⟨v,hv,hv'⟩ := row J D hk cu (hp.trans_eq (mul_comm ..)) f
  have hn : ContDiffAt ℝ k (normalized (marks e) (system n)) (center e) := by
    apply (((expLine_smooth (center e)).mul hu).prodMk hv).congr_of_eventuallyEq
    filter_upwards [hu',hv'] with y hy hz
    let X₀ := (expLine y.2.2 * u y,v y)
    let d := system n y.1
    have he : W d X₀ = S (marks e) d y.2.2 (reconstructAt e y) := by
      rw [recon_eq]
      apply Prod.ext
      · funext t
        change weight (A n y) (B n y) t * (expLine y.2.2 t * u y t) =
          Real.exp (y.2.2*ψ t) * conv d.G (power d.Q (Vv e y)) t -
          Real.exp (y.2.2*ψ t) * cutRow (marks e) true d.G d.Q (Vv e y) t
        rw [expLine_apply,mul_left_comm,hy,← mul_sub]
        rfl
      · funext t
        change weight (B n y) (A n y) t * v y t =
          convRev d.G (power d.P (U e y)) t - cutRow (marks e) false d.G d.P (U e y) t
        rw [hz,← reverse_lag]
        simp only [reduced,cutRow,Bool.false_eq_true,ite_false,← convRev_eq]
        rfl
    exact W_injective d ((W_coordinates d ⟨X₀,he⟩).trans he.symm)
  obtain ⟨hm,hs⟩ := moment D hk cu (q := fun y => P n y+1)
    (J.degree.add analyticAt_const) (add_pos J.pos.2.2.1 one_pos) f
  exact ⟨(contDiffAt_snd.fst.sub hn).prodMk hs,contDiffAt_const.mul hm⟩

theorem regular (e : BareExponents n) :
    ContDiffAt ℝ ∞ (equation e) (center e) ∧ ContDiffAt ℝ ∞ (massAt e) (center e) := by
  have h (j : ℕ) := regular_at e (k := j) (.inr ⟨j,rfl⟩) (by simp)
  exact ⟨contDiffAt_infty.mpr fun j => (h j).1,contDiffAt_infty.mpr fun j => (h j).2⟩

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## The sharp value, weighted fields and curvature -/

open Scale
open private Lag.radialProfile from HlsLean.Foundations.SmoothAnalyticHessian

def vanish {X : Type} [TopologicalSpace X] (g : C₀(X,ℝ)) : (X →ᵇ ℝ) →L[ℝ] C₀(X,ℝ) := by
  let L : (X →ᵇ ℝ) →ₗ[ℝ] C₀(X,ℝ) :=
    { toFun := fun f =>
        { toFun := fun x => g x * f x
          continuous_toFun := g.continuous.mul f.continuous
          zero_at_infty' := (zero_at_infty g).zero_mul_isBoundedUnder_le
            ⟨‖f‖,eventually_map.mpr (.of_forall f.norm_coe_le_norm)⟩ }
      map_add' := fun f h => by ext x; exact mul_add (g x) (f x) (h x)
      map_smul' := fun c f => by ext x; exact mul_left_comm (g x) c (f x) }
  refine L.mkContinuous ‖g‖ fun f => ?_
  change ‖g.toBCF * f‖ ≤ _
  exact norm_mul_le _ _

theorem Family.infty {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → ℝ → ℝ} (h : ∀ j : ℕ, Family j x f) : Family ∞ x f := by
  obtain ⟨G,_,hg⟩ := h 0
  refine ⟨G,contDiffAt_infty.mpr fun j => ?_,hg⟩
  obtain ⟨F,hF,hf⟩ := h j
  apply hF.congr_of_eventuallyEq
  filter_upwards [hg,hf] with y hy hz
  exact BoundedContinuousFunction.ext (fun t => (hy t).trans (hz t).symm)

theorem Family.weaken {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {k : ℕ∞ω} {f : X → ℝ → ℝ} {b d : ℝ}
    (h : Family k x (fun y t => Real.exp (b*|t|) * f y t)) (hd : d < b) :
    ∃ H : X → C₀(ℝ,ℝ), ContDiffAt ℝ k H x ∧
      ∀ᶠ y in 𝓝 x, ∀ t, H y t = Real.exp (d*|t|) * f y t := by
  obtain ⟨F,hF,hf⟩ := h
  let g := Lag.radialProfile.curve (b-d)
  refine ⟨_,(vanish g).contDiff.contDiffAt.comp x hF,?_⟩
  filter_upwards [hf] with y hy t
  change Lag.radialProfile.curve (b-d) t * F y t = _
  rw [Decay.Profile.curve_apply _ (sub_pos.mpr hd),hy,← mul_assoc,← Real.exp_add]
  simp only [Lag.radialProfile]
  congr 2
  ring

theorem raw_analytic {x : Z} {a b m l ξ : Z → ℝ} {w z : Z → C(EReal,ℝ)}
    {p : Marks} {i : Bool} {u : Space n} (D : Data x u p i l a b m ξ w z) :
    ∃ b₀ > 0, Family ω x (fun y t => Real.exp (b₀*|t|) * raw u p i l a b m ξ w z y t) := by
  obtain ⟨ha,hb,hm,_⟩ := D.pos
  have h₁ := (rate_tendsto x a b m).eventually (lt_mem_nhds (lt_min ha (mul_pos hm hb)))
  have h₂ := (rate_tendsto x b a m).eventually (lt_mem_nhds (lt_min hb (mul_pos hm ha)))
  obtain ⟨ε,hε,hL,hR⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < ε := hε
  have hs : Safe x a b m ε := ⟨⟨hp.le,fun h => (hp.ne' h).elim⟩,hL,hR⟩
  obtain ⟨b₀,hb₀,hb'⟩ := exists_between (lt_min hL hR)
  have hu := rate_analytic ε D.left D.right D.degree
  have hv := rate_analytic ε D.right D.left D.degree
  have H := Family.decay (k := ω) (a := fun y => rate x ε a b m y - b₀)
    (b := fun y => rate x ε b a m y - b₀)
    (hu.sub analyticAt_const) (hv.sub analyticAt_const)
    (sub_pos.mpr (lt_min_iff.mp hb').1) (sub_pos.mpr (lt_min_iff.mp hb').2)
  refine ⟨b₀,hb₀,(H.mul (Scale.reconstruct D hs)).congr (.of_forall fun y t => ?_)⟩
  rw [scaled,← mul_assoc,weight_mul,
    show rate x ε a b m y - b₀ + -rate x ε a b m y = -b₀ by ring,
    show rate x ε b a m y - b₀ + -rate x ε b a m y = -b₀ by ring,weight_same,neg_neg]

theorem weighted_fields (e : BareExponents n) :
    ∃ ε > 0, ∃ H : Z → Fields, ContDiffAt ℝ ω H (center e) ∧
      (∀ᶠ y in 𝓝 (center e), ∀ t, (H y).1 t = Real.exp (ε*|t|) * (reconstructAt e y).1 t ∧
        (H y).2 t = Real.exp (ε*|t|) * (reconstructAt e y).2 t) ∧
      ∃ η > ε, ∀ᶠ y in 𝓝 (coord e), AnalyticAt ℝ (Lag.weightedKernel n η) y ∧
        ∀ d : BareExponents n, coord d = y →
          (Lag.weightedKernel n η y : ℝ → ℝ) =ᵐ[volume] fun t =>
            Real.exp (η*|t|) * (cylOfExponents d.toGlobal).G t := by
  obtain ⟨η,hη,W,hW,hw,hK,_,heq⟩ := Lag.local_analytic_kernel e
  obtain ⟨r,hr,h₁⟩ := raw_analytic (data e).1
  obtain ⟨s,hs,h₂⟩ := raw_analytic (data e).2
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min (lt_min hr hs) hη)
  obtain ⟨h,h'⟩ := lt_min_iff.mp he
  obtain ⟨F,hF,hf⟩ := Family.weaken h₁ (lt_min_iff.mp h).1
  obtain ⟨G,hG,hg⟩ := Family.weaken h₂ (lt_min_iff.mp h).2
  have ht := hW.eventually_mem hw
  refine ⟨ε,hε,_,hF.prodMk hG,?_,η,h',ht.mono fun y hy => ⟨hK y hy,?_⟩⟩
  · filter_upwards [hf,hg] with y hy hz t
    rw [recon_eq]
    exact ⟨hy t,hz t⟩
  · intro d hd
    subst y
    exact heq d hy

theorem physical_log (a b : ℝ) (u : C₀(ℝ,ℝ)) (t : ℝ) :
    u t = Real.exp (a*t) * Secant.physical b
      (SecantSpectrum.unroll (a-b) u) (Real.exp t) := by
  simp only [Secant.physical,Secant.factor,SecantSpectrum.unroll,Real.log_exp,
    Real.rpow_def_of_pos (Real.exp_pos t),← mul_assoc,← Real.exp_add]
  rw [show a*t + (t * -b + -((a-b)*t)) = 0 by ring,Real.exp_zero,one_mul]

theorem joint (e : BareExponents n) {k : ℕ∞ω} (hk : k ≠ 0)
    (h : ContDiffAt ℝ k (equation e) (center e)) (hm : ContDiffAt ℝ k (massAt e) (center e)) :
    ∃ ε > 0, ∃ (C L : ℝ × ℝ × ℝ × ℝ → ℝ)
        (H : ℝ × ℝ × ℝ × ℝ → C₀(ℝ,ℝ) × C₀(ℝ,ℝ)),
      ContDiffAt ℝ k C (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ k L (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ k H (1/e.p,1/e.q,e.β,e.γ) ∧ L = Real.log ∘ C ∧
      ∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ,ℝ)) (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧
          (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F x| ^ d.p) = 1/2 ∧
          (∫ t in Iio (0:ℝ), u t ^ (d.P+1)) = (∫ t in Ioi (0:ℝ), u t ^ (d.P+1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε*|t|) * u t ∧
            (H y).2 t = Real.exp (ε*|t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a*t) * U x ∧ v t = Real.exp (d.b*t) * V x := by
  obtain ⟨g,hg,hd,he⟩ := identified_chart e hk h
  obtain ⟨C,L,hC,hL,hl,hc⟩ := value_chart e hk h hm
  obtain ⟨ε,hε,H,hH,hh,_⟩ := weighted_fields e
  let z : Param → Z := fun y => (y,g y)
  have hbase : z (coord e) = center e := by unfold z; rw [hg]; rfl
  have hz : ContDiffAt ℝ k z (coord e) := contDiffAt_id.prodMk hd
  rw [← hbase] at hH hh
  refine ⟨ε,hε,C,L,H ∘ z,hC,hL,(hH.of_le le_top).comp _ hz,hl,?_⟩
  filter_upwards [he,hc,hz.continuousAt.eventually hh] with y hy hu hv d hd'
  subst y
  have hw : reconstructAt e (z (coord d)) = fields (profile d) := (hy d rfl).2.2.1
  obtain ⟨hsol,hext,hcen⟩ := profile_physical d
  refine ⟨(hu d rfl).1,(hu d rfl).2,(profile d).1,(profile d).2,
    (physicalPairOfFields d.toGlobal (profile d)).1,(physicalPairOfFields d.toGlobal (profile d)).2,
    (optimizerOfFields d.toGlobal (profile d)).1,(optimizerOfFields d.toGlobal (profile d)).2,
    hsol,hext,hcen,?_,median_balance d,?_,?_⟩
  · rw [radial_inputs]
    exact (median_radius d zero_lt_one).mpr rfl
  · intro t
    have hh' := hv t
    unfold coord at hw
    rw [hw] at hh'
    exact ⟨(optimal d).1.2.1.pos t,(optimal d).1.2.2.1.pos t,hh'⟩
  · intro t x hx
    simp only [physicalPairOfFields,hx]
    exact ⟨physical_log d.a d.β _ t,physical_log d.b d.γ _ t⟩

/-- Off resonance the extensions are real analytic in all four coordinates.
The weighted pair takes its values in the smaller space of functions
vanishing at both ends. -/
theorem bare_theorem_6_off_resonance_analytic (e : BareExponents n)
    (h : e.Q * (e.b-e.γ) ≠ e.a-e.β ∧ e.Q * (e.a-e.β) ≠ e.b-e.γ ∧
         e.P * (e.a-e.β) ≠ e.b-e.γ ∧ e.P * (e.b-e.γ) ≠ e.a-e.β) :
    ∃ ε > 0, ∃ (C L : ℝ × ℝ × ℝ × ℝ → ℝ)
        (H : ℝ × ℝ × ℝ × ℝ → C₀(ℝ,ℝ) × C₀(ℝ,ℝ)),
      AnalyticAt ℝ C (1/e.p,1/e.q,e.β,e.γ) ∧
      AnalyticAt ℝ L (1/e.p,1/e.q,e.β,e.γ) ∧
      AnalyticAt ℝ H (1/e.p,1/e.q,e.β,e.γ) ∧ L = Real.log ∘ C ∧
      ∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ,ℝ)) (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧
          (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F x| ^ d.p) = 1/2 ∧
          (∫ t in Iio (0:ℝ), u t ^ (d.P+1)) = (∫ t in Ioi (0:ℝ), u t ^ (d.P+1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε*|t|) * u t ∧
            (H y).2 t = Real.exp (ε*|t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a*t) * U x ∧ v t = Real.exp (d.b*t) * V x := by
  have hne : Nonresonant e := ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  obtain ⟨hf,hm⟩ := regular_at e (k := ω) (.inl rfl) (fun _ => hne)
  obtain ⟨ε,hε,C,L,H,hC,hL,hH,he⟩ := joint e (by decide : (ω : ℕ∞ω) ≠ 0) hf hm
  exact ⟨ε,hε,C,L,H,hC.analyticAt,hL.analyticAt,hH.analyticAt,he⟩

/-- The second derivative exists at the base, and its quadratic form is
positive on the whole ambient space, including at a corner. -/
theorem bare_theorem_6_everywhere_hessian_pos_def (e : BareExponents n) :
    ∃ L : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ L (1/e.p,1/e.q,e.β,e.γ) ∧
      (∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y → L y = Real.log (sharpSWConstant d).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (1/e.p,1/e.q,e.β,e.γ))
        (1/e.p,1/e.q,e.β,e.γ) ∧
      ∀ v : ℝ × ℝ × ℝ × ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ L) (1/e.p,1/e.q,e.β,e.γ) v v := by
  obtain ⟨h,hm⟩ := regular e
  obtain ⟨_,L,_,hL,_,he⟩ := value_chart e (by decide : (∞ : ℕ∞ω) ≠ 0) h hm
  have hd : ContDiffAt ℝ 1 (fderiv ℝ L) (coord e) := hL.fderiv_right (by decide)
  refine ⟨L,hL,he.mono fun y hy d hc => (hy d hc).2,hd.differentiableAt_one.hasFDerivAt,
    hessian_of_extension e L (hL.of_le (by decide)) ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he] with y hy hmem
  obtain ⟨d,rfl⟩ := hmem
  exact (hy d rfl).2.trans (logValue_coord d).symm

/-! ## Smooth physical representatives on the unweighted face -/

namespace Physical

open private Lag.radialProfile from HlsLean.Foundations.SmoothAnalyticHessian

variable {a b m l ξ q : Z → ℝ} {w z : Z → C(EReal,ℝ)} {p : Marks} {i : Bool}
    {u : Space n} {x : Z}

theorem outer (D : Data x u p i l a b m ξ w z)
    (h : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) :
    ∃ d > 0, Family ∞ x (fun y t =>
      Real.exp (d*|t|) * raw u p i l a b m ξ w z y t ^ q y) := by
  obtain ⟨ha,hb,hm,_⟩ := D.pos
  obtain ⟨d,hd,he⟩ := exists_between (lt_min (mul_pos hp (lt_min ha (mul_pos hm hb)))
    (mul_pos hp (lt_min hb (mul_pos hm ha))))
  refine ⟨d,hd,Family.infty fun j => ?_⟩
  have H := powered D (k := j) (c := fun _ => -d) (d := fun _ => -d)
    (.inr ⟨j,rfl⟩) (by simp) h hq analyticAt_const analyticAt_const hp
    (by linarith [(lt_min_iff.mp he).1]) (by linarith [(lt_min_iff.mp he).2])
  simpa only [weight_same,neg_neg] using H

theorem inner (D : Data x u p i l a b m ξ w z) (h : a x < m x*b x)
    (y : Z) {t : ℝ} (ht : t ≤ 0) :
    raw u p i l a b m ξ w z y t = Real.exp (a y * t) * w y t := by
  have hl : χ p i true t = 0 := by
    have hn : p true ≠ some i := mt D.markL.mp (not_le.mpr h)
    simp [χ,hn]
  have hr : χ p i false t = 0 := by simp [χ,Real.smoothTransition.zero_of_nonpos ht]
  simp only [raw,rowRecon,hl,hr,zero_mul,add_zero,mul_zero,weight,max_eq_right ht,
    max_eq_left (neg_nonneg.mpr ht),mul_zero,sub_zero,neg_mul_neg]

end Physical

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! At radius one the inner and outer expressions agree. Both are pulled
back to bounded functions of the radius. Subtracting the boundary value
makes the gluing map linear on its entire domain. -/

open Scale

namespace Physical

open private Diagonal.multiplier Diagonal.multiplier_ae
  from HlsLean.Foundations.SmoothAnalyticHessian

def inside : C(ℝ,EReal) := ⟨fun r => ENNReal.log (ENNReal.ofReal (min r 1)),
  ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp (continuous_id.min continuous_const))⟩

def outside : C(ℝ,ℝ) := ⟨fun r => Real.log (max r 1),
  (continuous_id.max continuous_const).log (fun r => (zero_lt_one.trans_le (le_max_right r 1)).ne')⟩

def innerMap : C(EReal,ℝ) →L[ℝ] Bnd :=
  LinearMap.mkContinuous
    ({ toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => u (inside t)) (u.continuous.comp inside.continuous) ‖u‖
        (fun t => u.norm_coe_le_norm (inside t))
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C(EReal,ℝ) →ₗ[ℝ] Bnd)
    1 (by
      intro u
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr
        fun t => u.norm_coe_le_norm (inside t))

def radialMap (n : ℕ) : Bnd →L[ℝ] (Space n →ᵇ ℝ) :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨norm,continuous_norm⟩

theorem pull {x : Z} {f : Z → ℝ → ℝ} (h : Family ∞ x f) (c : C(ℝ,ℝ)) :
    Family ∞ x (fun y t => f y (c t)) := by
  obtain ⟨F,hF,hf⟩ := h
  let T : Bnd →L[ℝ] Bnd := BoundedContinuousFunction.compContinuousCLM ℝ ℝ c
  refine ⟨T ∘ F,T.contDiff.contDiffAt.comp x hF,?_⟩
  exact hf.mono fun y hy t => hy (c t)

variable {a b m l ξ q : Z → ℝ} {w z : Z → C(EReal,ℝ)} {p : Marks} {i : Bool}
    {u : Space n} {x : Z}

theorem inner_power (D : Data x u p i l a b m ξ w z) (hq : AnalyticAt ℝ q x) :
    Family ∞ x (fun y r => w y (inside r) ^ q y) := by
  obtain ⟨δ,hd,hδ⟩ := D.lower
  have hu (t : EReal) : δ ≤ w x t := by
    induction t using EReal.rec with
    | bot =>
      exact ge_of_tendsto (((w x).continuous.tendsto _).comp EReal.tendsto_coe_atBot)
        (.of_forall fun s => (hδ.self_of_nhds s).1)
    | coe t => exact (hδ.self_of_nhds t).1
    | top =>
      exact ge_of_tendsto (((w x).continuous.tendsto _).comp EReal.tendsto_coe_atTop)
        (.of_forall fun s => (hδ.self_of_nhds s).1)
  have hw : Family ∞ x (fun y r => w y (inside r)) :=
    ⟨_,innerMap.contDiff.contDiffAt.comp x D.out.contDiffAt,.of_forall fun _ _ => rfl⟩
  exact hw.pow hd (fun r => hu (inside r)) hq.contDiffAt

def value (a q : Z → ℝ) (f : Z → ℝ → ℝ) (y : Z) (t : ℝ) :=
  (Real.exp (-(a y * t)) * f y t) ^ q y

theorem glue (D : Data x u p i l a b m ξ w z) (h : a x < m x*b x)
    (hf : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) :
    ∃ k > a x * q x, ∃ F : Z → Bnd, ContDiffAt ℝ ∞ F x ∧
      ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → (max r 1) ^ (-k) * F y r =
        value a q (raw u p i l a b m ξ w z) y (Real.log r) := by
  obtain ⟨d,hd,hg⟩ := outer D hf hq hp
  obtain ⟨k,hk,hk'⟩ := exists_between (lt_add_of_pos_right (a x * q x) hd)
  have ht : AnalyticAt ℝ (fun y => a y*q y+d-k) x :=
    ((D.left.mul hq).add analyticAt_const).sub analyticAt_const
  have hJ := Family.half (k := ∞) ht (sub_pos.mpr hk') false
  let v := value a q (raw u p i l a b m ξ w z)
  have hout : Family ∞ x (fun y r => (max r 1)^k * v y (outside r)) := by
    apply (pull (hJ.mul hg) outside).congr
    obtain ⟨κ,hκ,hb⟩ := baseline D 0
    filter_upwards [hb] with y hy r
    let t := outside r
    have hr := zero_lt_one.trans_le (le_max_right r (1:ℝ))
    have hv : 0 ≤ t := Real.log_nonneg (le_max_right _ _)
    have hu := (mul_pos hκ (Real.exp_pos _)).trans_le (hy t)
    have hpos : 0 < raw u p i l a b m ξ w z y t := pos_of_mul_pos_right hu (Real.exp_pos _).le
    change Real.exp (-(a y*q y+d-k) * max (if false then -t else t) 0) *
      (Real.exp (d * |t|) * raw u p i l a b m ξ w z y t ^ q y) = (max r 1)^k * v y t
    simp only [Bool.false_eq_true,ite_false,max_eq_left hv,abs_of_nonneg hv,v,value]
    rw [Real.mul_rpow (Real.exp_pos _).le hpos.le,← Real.exp_mul,Real.rpow_def_of_pos hr,
      ← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    change Real.exp _ * _ = Real.exp (t*k + -(a y*t)*q y) * _
    congr 2
    ring
  obtain ⟨I,hI,hI'⟩ := inner_power D hq
  obtain ⟨O,hO,hO'⟩ := hout
  let T : Bnd →L[ℝ] Bnd := BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun _ => 1,continuous_const⟩
  refine ⟨k,hk,fun y => I y + O y - T (I y),
    (hI.add hO).sub (T.contDiff.contDiffAt.comp x hI),?_⟩
  filter_upwards [hI',hO'] with y hi ho r hr
  have H (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) : I y s = v y (Real.log s) := by
    rw [hi]
    have he : inside s = (Real.log s : EReal) := by
      change ENNReal.log (ENNReal.ofReal (min s 1)) = _
      rw [min_eq_left hs',ENNReal.log_ofReal_of_pos hs]
    unfold v value
    rw [he,inner D h y (Real.log_nonpos hs.le hs'),← mul_assoc,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,one_mul]
  change (max r 1)^(-k) * (I y r + O y r - I y 1) = v y (Real.log r)
  rw [ho]
  rcases le_total r 1 with hr'|hr'
  · have he : outside r = Real.log 1 := congrArg Real.log (max_eq_right hr')
    rw [H r hr hr',H 1 one_pos le_rfl,he,max_eq_right hr',Real.one_rpow,Real.one_rpow,
      one_mul,one_mul,add_sub_cancel_right]
  · have he : outside r = Real.log r := congrArg Real.log (max_eq_left hr')
    have hi' : I y r = I y 1 := by
      rw [hi,hi]
      have hh : inside r = inside 1 := by simp only [inside,ContinuousMap.coe_mk,min_eq_right hr',min_self]
      rw [hh]
    rw [hi',add_sub_cancel_left,he,max_eq_left hr',← mul_assoc,← Real.rpow_add hr,
      neg_add_cancel,Real.rpow_zero,one_mul]

def envelope (n : ℕ) {k : ℝ} (hk : 0 < k) : C₀(Space n,ℝ) where
  toFun x := max ‖x‖ 1 ^ (-k)
  continuous_toFun := (continuous_norm.max continuous_const).rpow_const
    (fun x => Or.inl (zero_lt_one.trans_le (le_max_right ‖x‖ 1)).ne')
  zero_at_infty' := (tendsto_rpow_neg_atTop hk).comp
    (tendsto_atTop_mono (fun x : Space n => le_max_left ‖x‖ 1) tendsto_norm_cocompact_atTop)

theorem envelope_mem {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (hn : (n:ℝ) < k*s) :
    MemLp (envelope n hk) (ENNReal.ofReal s) volume := by
  apply (integrable_norm_rpow_iff (envelope n hk).continuous.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp
  have H := integrable_one_add_norm (E := Space n) (μ := volume) (r := k*s)
    (by simpa only [finrank_euclideanSpace_fin] using hn)
  refine (H.const_mul ((2:ℝ) ^ (k*s))).mono' (by have := ENNReal.toReal_nonneg (a := ENNReal.ofReal s); fun_prop) (ae_of_all _ fun x => ?_)
  have hx := zero_lt_one.trans_le (le_max_right ‖x‖ (1:ℝ))
  change ‖‖max ‖x‖ 1 ^ (-k)‖ ^ (ENNReal.ofReal s).toReal‖ ≤ _
  rw [ENNReal.toReal_ofReal hs.le,Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx _) _).le,
    ← Real.rpow_mul hx.le,neg_mul]
  have hu : (2:ℝ)⁻¹ * (1 + ‖x‖) ≤ max ‖x‖ 1 := by
    linarith [le_max_left ‖x‖ (1:ℝ),le_max_right ‖x‖ (1:ℝ)]
  have ht := Real.rpow_le_rpow_of_nonpos (by positivity) hu (neg_nonpos.mpr (mul_pos hk hs).le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2⁻¹) (by positivity),Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv] at ht
  exact ht

abbrev Fixed (n : ℕ) (s : ℝ) := Lp ℝ (ENNReal.ofReal s) (volume : Measure (Space n))

theorem lift {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)] (hs : 0 < s)
    (D : Data x u p i l a b m ξ w z) (h : a x < m x*b x)
    (hf : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) (hb : a x * q x * s = n)
    {c : Z → ℝ} (hc : ContDiffAt ℝ ∞ c x) :
    ∃ (R : Z → C₀(Space n,ℝ)) (Y : Z → Fixed n s),
      ContDiffAt ℝ ∞ R x ∧ ContDiffAt ℝ ∞ Y x ∧ ∀ᶠ y in 𝓝 x,
        (Y y : Space n → ℝ) =ᵐ[volume] R y ∧
        ∀ v : Space n, v ≠ 0 → R y v =
          c y * value a q (raw u p i l a b m ξ w z) y (Real.log ‖v‖) := by
  obtain ⟨k,hk,F,hF,he⟩ := glue D h hf hq hp
  obtain ⟨j,hj,hj'⟩ := exists_between hk
  have h0 := mul_pos D.pos.1 hp
  have hj₀ := h0.trans hj
  have hk₀ := h0.trans hk
  have hg := envelope_mem (n := n) hj₀ hs (hb ▸ mul_lt_mul_of_pos_right hj hs)
  let L := (vanish (envelope n hk₀)).comp (radialMap n)
  let K := (vanish (envelope n (sub_pos.mpr hj'))).comp (radialMap n)
  let T := Diagonal.multiplier hg
  let G := fun y => c y • F y
  have hG : ContDiffAt ℝ ∞ G x := hc.smul hF
  refine ⟨L ∘ G,T ∘ K ∘ G,L.contDiff.contDiffAt.comp x hG,
    T.contDiff.contDiffAt.comp x (K.contDiff.contDiffAt.comp x hG),?_⟩
  filter_upwards [he] with y hy
  constructor
  · refine (Diagonal.multiplier_ae hg (K (G y))).trans (ae_of_all _ fun v => ?_)
    change (max ‖v‖ 1)^(-(k-j)) * G y ‖v‖ * (max ‖v‖ 1)^(-j) =
      (max ‖v‖ 1)^(-k) * G y ‖v‖
    rw [mul_right_comm,← Real.rpow_add (zero_lt_one.trans_le (le_max_right _ _))]
    congr 2
    ring
  · intro v hv
    change (max ‖v‖ 1)^(-k) * (c y * F y ‖v‖) = _
    rw [mul_left_comm,hy _ (norm_pos_iff.mpr hv)]

end Physical

open Physical

theorem first_exponent (e : BareExponents n) :
    e.a*(e.P+1) = n ∧ e.a*e.P*e.p = n := by
  have he : e.a*(e.P+1) = n := div_mul_cancel₀ _ (add_pos e.P_pos one_pos).ne'
  refine ⟨he,?_⟩
  have hh : e.P*e.p = e.P+1 := by rw [e.p_conj_eq,BareExponents.P,one_div,div_eq_mul_inv,mul_comm]
  rw [mul_assoc,hh,he]

theorem second_exponent (e : BareExponents n) :
    e.b*(e.Q+1) = n ∧ e.b*e.Q*e.q = n := first_exponent e.swap

theorem unweighted_gaps (e : BareExponents n) (hb : e.β = 0) (hg : e.γ = 0) :
    A n (center e) < Q n (center e)*B n (center e) ∧
      B n (center e) < P n (center e)*A n (center e) := by
  rw [A₀,B₀,Q₀,P₀,hb,hg,sub_zero,sub_zero]
  have hs := left_add_right n (coord e)
  change A n (center e) + B n (center e) = (n:ℝ) - order n (coord e) at hs
  rw [A₀,B₀,hb,hg,sub_zero,sub_zero,order_coord] at hs
  constructor <;> linarith [(first_exponent e).1,(second_exponent e).1,e.hα_pos]

theorem phys_cyl (e : BareExponents n) (x : Space n) (hx : x ≠ 0) :
    (physicalPairOfFields e.toGlobal (profile e)).1 x =
      Real.exp (-(e.a * Real.log ‖x‖)) * (profile e).1 (Real.log ‖x‖) ∧
    (physicalPairOfFields e.toGlobal (profile e)).2 x =
      Real.exp (-(e.b * Real.log ‖x‖)) * (profile e).2 (Real.log ‖x‖) := by
  have aux (a b : ℝ) (u : C₀(ℝ,ℝ)) :
      Secant.physical b (SecantSpectrum.unroll (a-b) u) ‖x‖ =
        Real.exp (-(a * Real.log ‖x‖)) * u (Real.log ‖x‖) := by
    rw [physical_log a b u (Real.log ‖x‖),Real.exp_log (norm_pos_iff.mpr hx),← mul_assoc,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  exact ⟨aux e.a e.β _,aux e.b e.γ _⟩

end HlsLean.Thm6IFT

namespace HlsLean.Thm6IFT

open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## The four fixed physical spaces -/

open Physical Scale

theorem extremal_congr (e : BareExponents n) {F G f g : Space n → ℝ}
    (h : IsBareExtremal e f g) (hf : f =ᵐ[volume] F) (hg : g =ᵐ[volume] G) :
    IsBareExtremal e F G := by
  obtain ⟨ha,hb,hc,hd,h₁,h₂,he⟩ := h
  refine ⟨ha.congr hf,hb.congr hg,(hc.and hf).mono fun _ h => h.2 ▸ h.1,
    (hd.and hg).mono fun _ h => h.2 ▸ h.1,(eLpNorm_congr_ae hf).symm.trans h₁,
    (eLpNorm_congr_ae hg).symm.trans h₂,Eq.trans ?_ he⟩
  apply lintegral_congr_ae
  filter_upwards [hf] with x hx
  apply lintegral_congr_ae
  filter_upwards [hg] with y hy
  rw [hx,hy]

theorem continuous_representatives (e : BareExponents n) (W V F G : C₀(Space n,ℝ))
    (hu : ∀ x : Space n, x ≠ 0 → W x = (physicalPairOfFields e.toGlobal (profile e)).1 x)
    (hv : ∀ x : Space n, x ≠ 0 → V x = (physicalPairOfFields e.toGlobal (profile e)).2 x)
    (hf : ∀ x : Space n, x ≠ 0 → F x = fRad e ‖x‖)
    (hg : ∀ x : Space n, x ≠ 0 → G x = gRad e ‖x‖) :
    IsBarePotentialSystem e W V ∧ IsBareExtremal e F G ∧
    IsCenteredNormalization e W V F G ∧
    (∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p) = 1/2 := by
  have : NeZero n := ⟨e.nat_dim_pos.ne'⟩
  obtain ⟨hs,he,hc⟩ := profile_physical e
  rw [radial_inputs] at he hc
  have hu' : (physicalPairOfFields e.toGlobal (profile e)).1 =ᵐ[volume] W :=
    (volume.ae_ne _).mono fun x hx => (hu x hx).symm
  have hv' : (physicalPairOfFields e.toGlobal (profile e)).2 =ᵐ[volume] V :=
    (volume.ae_ne _).mono fun x hx => (hv x hx).symm
  have hf' : (fun x : Space n => fRad e ‖x‖) =ᵐ[volume] F :=
    (volume.ae_ne _).mono fun x hx => (hf x hx).symm
  have hg' : (fun x : Space n => gRad e ‖x‖) =ᵐ[volume] G :=
    (volume.ae_ne _).mono fun x hx => (hg x hx).symm
  refine ⟨(isBarePotentialSystem_iff_global_solves e _ _).mpr ?_,
    extremal_congr e he hf' hg',⟨?_,?_⟩,?_⟩
  · exact BareBridge.solves_congr_ae e.toGlobal (u := physicalPairOfFields e.toGlobal (profile e))
      (v := (W,V)) ((isBarePotentialSystem_iff_global_solves e _ _).mp hs) hu' hv'
  · intro x y hxy
    by_cases hx : x = 0
    · have hy : y = 0 := norm_eq_zero.mp (hxy.symm.trans (by simp [hx]))
      simp [hx,hy]
    have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_eq hxy)
    rw [hu x hx,hu y hy,hv x hx,hv y hy]
    exact hc.1 x y hxy
  · have hm : (∫ x, W x ^ (e.P+1)) =
        ∫ x, (physicalPairOfFields e.toGlobal (profile e)).1 x ^ (e.P+1) :=
      integral_congr_ae (hu'.mono fun _ hx => congrArg (· ^ (e.P+1)) hx.symm)
    filter_upwards [hc.2,hf',hg',hu',hv'] with x h₀ h₁ h₂ h₃ h₄
    rw [hm,← h₁,← h₂,← h₃,← h₄]
    exact h₀
  · refine Eq.trans ?_ ((median_radius e zero_lt_one).mpr rfl)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf'] with x hx
    exact congrArg (fun v : ℝ => |v| ^ e.p) hx.symm

theorem base_identification (e d : BareExponents n) {y : Z} (hy : y.1 = coord d)
    (h : reconstructAt e y = fields (profile d)) (hβ : d.β = 0) (hγ : d.γ = 0) :
    A n y = d.a ∧ B n y = d.b ∧ P n y = d.P ∧ Q n y = d.Q ∧
      U e y = (profile d).1 ∧ Vv e y = (profile d).2 := by
  rw [recon_eq] at h
  refine ⟨?_,?_,?_,?_,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rw [A,hy]
    exact (A₀ d).trans (by rw [hβ,sub_zero])
  · rw [B,hy]
    exact (B₀ d).trans (by rw [hγ,sub_zero])
  · rw [P,hy]
    exact P₀ d
  · rw [Q,hy]
    exact Q₀ d

set_option maxHeartbeats 1200000 in
/-- Smooth extensions of the physical functions are evaluated on the
unweighted face. The value at zero is the limit in the inner chart. -/
theorem bare_theorem_6_unweighted_physical (e : BareExponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) :
    letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
    ∃ (U V F G : ℝ × ℝ × ℝ × ℝ → C₀(EuclideanSpace ℝ (Fin n),ℝ))
      (U₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.P+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (V₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.Q+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (F₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.p)
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (G₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.q)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ContDiffAt ℝ ∞ U (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ V (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ F (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ G (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ U₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ V₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ F₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ G₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y → d.β = 0 → d.γ = 0 →
        IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
        IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2 ∧
        (U₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] U y ∧
        (V₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] V y ∧
        (F₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] F y ∧
        (G₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] G y := by
  let : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
    ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
  let : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
    ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
  let : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
  obtain ⟨D,J⟩ := data e
  obtain ⟨ha,hb⟩ := unweighted_gaps e hβ hγ
  obtain ⟨ha',hb'⟩ := floors e
  obtain ⟨hr,hm⟩ := regular e
  have hpos : 0 < massAt e (center e) := (base_mass e).symm ▸ total_pos e
  have hf : ContDiffAt ℝ ∞ (fun y : Z => massAt e y ^ (-y.1.1)) (center e) :=
    hm.rpow (by fun_prop) hpos.ne'
  have hg : ContDiffAt ℝ ∞ (fun y : Z => massAt e y ^ (-y.1.2.1)) (center e) :=
    hm.rpow (by fun_prop) hpos.ne'
  obtain ⟨R,R₀,hR,hR₀,er⟩ := Physical.lift (s := e.P+1) (q := fun _ => 1)
    (c := fun _ => 1) (add_pos e.P_pos one_pos) D ha ha' analyticAt_const one_pos
    (by rw [A₀,hβ,sub_zero,mul_one]; exact (first_exponent e).1) contDiffAt_const
  obtain ⟨S,S₀,hS,hS₀,es⟩ := Physical.lift (s := e.Q+1) (q := fun _ => 1)
    (c := fun _ => 1) (add_pos e.Q_pos one_pos) J hb hb' analyticAt_const one_pos
    (by rw [B₀,hγ,sub_zero,mul_one]; exact (second_exponent e).1) contDiffAt_const
  obtain ⟨F,F₀,hF,hF₀,ef⟩ := Physical.lift e.p_pos D ha ha' J.degree J.pos.2.2.1
    (by rw [A₀,P₀,hβ,sub_zero]; exact (first_exponent e).2) hf
  obtain ⟨G,G₀,hG,hG₀,eg⟩ := Physical.lift e.q_pos J hb hb' D.degree D.pos.2.2.1
    (by rw [B₀,Q₀,hγ,sub_zero]; exact (second_exponent e).2) hg
  obtain ⟨g,hg₀,hd,he⟩ := identified_chart e (by decide : (∞ : ℕ∞ω) ≠ 0) hr
  let z : Param → Z := fun y => (y,g y)
  have hz : ContDiffAt ℝ ∞ z (coord e) := contDiffAt_id.prodMk hd
  have ht : z (coord e) = center e := by unfold z; rw [hg₀]; rfl
  rw [← ht] at hR hS hF hG hR₀ hS₀ hF₀ hG₀ er es ef eg
  refine ⟨R ∘ z,S ∘ z,F ∘ z,G ∘ z,R₀ ∘ z,S₀ ∘ z,F₀ ∘ z,G₀ ∘ z,
    hR.comp _ hz,hS.comp _ hz,hF.comp _ hz,hG.comp _ hz,hR₀.comp _ hz,
    hS₀.comp _ hz,hF₀.comp _ hz,hG₀.comp _ hz,?_⟩
  filter_upwards [he,hz.continuousAt.eventually er,hz.continuousAt.eventually es,
    hz.continuousAt.eventually ef,hz.continuousAt.eventually eg] with y hy hu hv hf' hg' d hdy hdβ hdγ
  obtain ⟨_,_,hw,hm'⟩ := hy d hdy
  have hid : (z y).1 = coord d := hdy.symm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := base_identification e d hid hw hdβ hdγ
  change massAt e (z y) = total d at hm'
  have hU (v : Space n) (hne : v ≠ 0) :
      R (z y) v = (physicalPairOfFields d.toGlobal (profile d)).1 v := by
    have hh := hu.2 v hne
    change R (z y) v = 1 * Physical.value (A n) (fun _ => 1) (U e) (z y) _ at hh
    rw [hh,one_mul,Physical.value,Real.rpow_one,h₁,h₅]
    exact (phys_cyl d v hne).1.symm
  have hV (v : Space n) (hne : v ≠ 0) :
      S (z y) v = (physicalPairOfFields d.toGlobal (profile d)).2 v := by
    have hh := hv.2 v hne
    change S (z y) v = 1 * Physical.value (B n) (fun _ => 1) (Vv e) (z y) _ at hh
    rw [hh,one_mul,Physical.value,Real.rpow_one,h₂,h₆]
    exact (phys_cyl d v hne).2.symm
  have hinput (v : Space n) (hne : v ≠ 0) : F (z y) v = fRad d ‖v‖ := by
    have hh := hf'.2 v hne
    change F (z y) v = massAt e (z y) ^ (-(z y).1.1) *
      Physical.value (A n) (P n) (U e) (z y) _ at hh
    rw [hh,Physical.value,hm',hid,h₁,h₃,h₅,← (phys_cyl d v hne).1]
    rfl
  have hother (v : Space n) (hne : v ≠ 0) : G (z y) v = gRad d ‖v‖ := by
    have hh := hg'.2 v hne
    change G (z y) v = massAt e (z y) ^ (-(z y).1.2.1) *
      Physical.value (B n) (Q n) (Vv e) (z y) _ at hh
    rw [hh,Physical.value,hm',hid,h₂,h₄,h₆,← (phys_cyl d v hne).2]
    rfl
  obtain ⟨hsol,hext,hcen,hmed⟩ := continuous_representatives d _ _ _ _ hU hV hinput hother
  exact ⟨hsol,hext,hcen,hmed,hu.1,hv.1,hf'.1,hg'.1⟩

/-- The four-dimensional smooth germ includes both normal directions.
The second conjunct gives continuous representatives and fixed-exponent
Lebesgue classes for all four physical functions along the unweighted face. -/
theorem bare_theorem_6_joint_smooth_Cinfty (e : BareExponents n) :
    (∃ ε > 0, ∃ (C L : ℝ × ℝ × ℝ × ℝ → ℝ)
        (H : ℝ × ℝ × ℝ × ℝ → C₀(ℝ,ℝ) × C₀(ℝ,ℝ)),
      ContDiffAt ℝ ∞ C (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ L (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ H (1/e.p,1/e.q,e.β,e.γ) ∧ L = Real.log ∘ C ∧
      ∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ,ℝ)) (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧
          (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F x| ^ d.p) = 1/2 ∧
          (∫ t in Iio (0:ℝ), u t ^ (d.P+1)) = (∫ t in Ioi (0:ℝ), u t ^ (d.P+1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε*|t|) * u t ∧
            (H y).2 t = Real.exp (ε*|t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a*t) * U x ∧ v t = Real.exp (d.b*t) * V x) ∧
    (e.β = 0 → e.γ = 0 →
    letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
    ∃ (U V F G : ℝ × ℝ × ℝ × ℝ → C₀(EuclideanSpace ℝ (Fin n),ℝ))
      (U₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.P+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (V₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.Q+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (F₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.p)
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (G₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.q)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ContDiffAt ℝ ∞ U (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ V (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ F (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ G (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ U₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ V₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ F₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ContDiffAt ℝ ∞ G₀ (1/e.p,1/e.q,e.β,e.γ) ∧
      ∀ᶠ y in 𝓝 (1/e.p,1/e.q,e.β,e.γ), ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y → d.β = 0 → d.γ = 0 →
        IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
        IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2 ∧
        (U₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] U y ∧
        (V₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] V y ∧
        (F₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] F y ∧
        (G₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] G y) := by
  exact ⟨joint e (by decide : (∞ : ℕ∞ω) ≠ 0) (regular e).1 (regular e).2,
    bare_theorem_6_unweighted_physical e⟩

/-! ## Kernel dependency and public interface checks -/

open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let bare : Array Name := #[
    `HlsLean.Thm6IFT.bare_theorem_6_joint_smooth_Cinfty,
    `HlsLean.Thm6IFT.bare_theorem_6_off_resonance_analytic,
    `HlsLean.Thm6IFT.bare_theorem_6_everywhere_hessian_pos_def,
    `HlsLean.Thm6IFT.bare_theorem_6_unweighted_physical
  ]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    for dep in (← Lean.collectAxioms name) do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
  for name in bare do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Missing theorem {name}"
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    for c in decl.type.getUsedConstants do
      let some idx := env.getModuleIdxFor? c | throwError "Local type constant {c} in {name}"
      let m := env.header.moduleNames[idx.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected type dependency {m} / {c} in {name}"
    logInfo m!"{name} uses {deps}"
  logInfo m!"Thm6IFT checked {count} declarations and {bare.size} public theorem types."

end HlsLean.Thm6IFT
