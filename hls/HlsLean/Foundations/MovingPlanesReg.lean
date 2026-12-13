import Scout3.Plane
import Scout3.NormPower
import Scout3.PhysParam
import Scout3.RieszKolmogorov
import Scout1.Track1Ready
import HlsLean.Foundations.HLSBound
import HlsLean.Foundations.OperatorCompactness
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Moving planes and radial estimates, §2

The entry point is `weighted_solutions`. For the original a.e. solution it
produces representatives satisfying `PhysicalFacts`, with the log profiles
described by `ProfileFacts`. The proof goes through `regular_of_solves`,
`symmetry_of_energy` and `profiles_of_radial`. In particular, all auxiliary
analytic conditions in this route follow from the equations and energies.

`physical_barrier` gives the operator certificate for the actual two restricted
energy measures. The alternative lemmas `moving_planes` and `weighted_C0`
isolate the abstract operator and exponent arguments for reuse.

The plane parameter is negative in Scout3's convention. The potential here is the
unnormalized one, with exponent `-l`. The origin and the point reflected to it
are excluded from pointwise comparisons.
-/

noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace
open Papers.arxiv_2607_05922
open HlsLean.OddReflection HlsLean.Global

namespace HlsLean.MovingPlanes

/-! ## The reciprocal exponents -/

def step (P Q d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (max (Q * z.2 - d) 0, max (P * z.1 - d) 0)

/-- On the whole rectangle below the initial pair, one application decreases the
common scale by a fixed amount, truncated at zero. This also handles a zero component. -/
private theorem step_bound {a b Q d δ c ε s : ℝ}
    (ha : 0 ≤ a) (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hc : c ≤ 1)
    (hscale : Q * b = a + δ) (he : ε * a ≤ d - δ) (hs : s ≤ c * b) :
    max (Q * s - d) 0 ≤ max (c - ε) 0 * a := by
  apply max_le _ (mul_nonneg (le_max_right _ _) ha)
  calc
    _ ≤ Q * (c * b) - d := by gcongr
    _ = c * (a + δ) - d := by rw [← hscale]; ring
    _ ≤ (c - ε) * a := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ha

/-- Finite termination for the critical initial pair `(a,b) = (a₀/n,b₀/n)`
with `δ = δ₀/n`. No rounding of the final exponent is necessary. -/
theorem bootstrap_terminates {P Q a b δ d : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hd : δ < d) (hs : Q * b = a + δ) (ht : P * a = b + δ) :
    ∃ j : ℕ, (step P Q d)^[j] (a,b) = (0,0) := by
  let ε := (d - δ) / (a + b)
  have he : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
  have heq : ε * (a + b) = d - δ := div_mul_cancel₀ _ (by positivity)
  have hea : ε * a ≤ d - δ := by nlinarith
  have heb : ε * b ≤ d - δ := by nlinarith
  let c (j : ℕ) := max (1 - (j : ℝ) * ε) 0
  have hc (j : ℕ) : c j ≤ 1 := max_le (sub_le_self _ (by positivity)) zero_le_one
  have next (j : ℕ) : max (c j - ε) 0 = c (j+1) := by
    unfold c
    push_cast
    simp only [max_def]
    split_ifs <;> linarith
  have bound (j : ℕ) : (0,0) ≤ (step P Q d)^[j] (a,b) ∧
      (step P Q d)^[j] (a,b) ≤ (c j * a, c j * b) := by
    induction j with
    | zero => simp [c, Prod.le_def, ha.le, hb.le]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← next]
      exact ⟨⟨le_max_right _ _, le_max_right _ _⟩,
        step_bound ha.le hq hδ (hc j) hs hea ih.2.2,
        step_bound hb.le hp hδ (hc j) ht heb ih.2.1⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / ε)
  have hcj : c j = 0 := max_eq_right (sub_nonpos.mpr ((div_lt_iff₀ he).mp hj).le)
  exact ⟨j, le_antisymm (by simpa [hcj] using (bound j).2) (bound j).1⟩

/-- Propagate the two integrability assertions, including the bounded endpoints. -/
theorem bootstrap {P Q a b δ d : ℝ} (U V : ℝ → Prop)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hd : δ < d) (hs : Q * b = a + δ) (ht : P * a = b + δ)
    (init : U a ∧ V b)
    (gain : ∀ r s, 0 ≤ r → r ≤ a → 0 ≤ s → s ≤ b → U r → V s →
      U (max (Q*s-d) 0) ∧ V (max (P*r-d) 0)) : U 0 ∧ V 0 := by
  let Good (z : ℝ × ℝ) := (0,0) ≤ z ∧ z ≤ (a,b) ∧ U z.1 ∧ V z.2
  obtain ⟨j,hj⟩ := bootstrap_terminates hp hq ha hb hδ hd hs ht
  have h (k : ℕ) : Good ((step P Q d)^[k] (a,b)) := by
    induction k with
    | zero => exact ⟨⟨ha.le,hb.le⟩,le_rfl,init⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨⟨le_max_right _ _,le_max_right _ _⟩,
        ⟨max_le (by linarith [mul_le_mul_of_nonneg_left ih.2.1.2 hq]) ha.le,
         max_le (by linarith [mul_le_mul_of_nonneg_left ih.2.1.1 hp]) hb.le⟩,
        gain _ _ ih.1.1 ih.2.1.1 ih.1.2 ih.2.1.2 ih.2.2.1 ih.2.2.2⟩
  have h0 := h j
  rw [hj] at h0
  exact h0.2.2

/-- Bounded relative cost of a real power, including the sublinear range. -/
theorem relative_power {z q : ℝ} (hz : 0 ≤ z) (hq : 0 < q) :
    max (1 - z ^ q) 0 ≤ max 1 q * max (1 - z) 0 := by
  have hp : 0 ≤ max 1 q := le_trans zero_le_one (le_max_left _ _)
  apply max_le _ (mul_nonneg hp (le_max_right _ _))
  rcases le_total 1 z with h | h
  · exact (sub_nonpos.mpr (Real.one_le_rpow h hq.le)).trans
      (mul_nonneg hp (le_max_right _ _))
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total q 1 with he | he
  · rw [max_eq_left he, one_mul]
    exact sub_le_sub_left (by simpa using Real.rpow_le_rpow_of_exponent_ge_of_imp hz h he (by simp)) _
  · rw [max_eq_right he]
    have h' := one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith) he
    rw [show 1 + (z - 1) = z by ring] at h'
    linarith

/-! ## Comparison density and its truncated exponential average -/

def R (ω n : ℝ) (F : ℝ → ℝ) (s : ℝ) := ω * exp (n*s) * F (exp s)
def M (ρ : ℝ → ℝ) (t : ℝ) := ∫ s in Iic t, ρ s
def weight (l t s : ℝ) := exp (-l * max (s-t) 0)
def D (l : ℝ) (ρ : ℝ → ℝ) (t : ℝ) := ∫ s, weight l t s * ρ s

theorem R_le_nM {ω n : ℝ} {F : ℝ → ℝ} (hω : 0 ≤ ω) (hn : 0 < n)
    (hf : AntitoneOn F (Ioi 0)) (t : ℝ) (hi : IntegrableOn (R ω n F) (Iic t)) :
    R ω n F t ≤ n * M (R ω n F) t := by
  have h := setIntegral_mono_on
    (((integrableOn_exp_mul_Iic hn t).const_mul ω).mul_const (F (exp t))) hi
    measurableSet_Iic (fun s hs => mul_le_mul_of_nonneg_left
      (hf (exp_pos _) (exp_pos _) (exp_le_exp.mpr hs)) (mul_nonneg hω (exp_pos _).le))
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Iic hn] at h
  unfold M
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hn.le)
  unfold R
  field_simp

section Density
variable {ρ : ℝ → ℝ} {l t : ℝ}

private lemma weight_past {s : ℝ} (h : s ≤ t) : weight l t s = 1 := by
  simp [weight, max_eq_right (sub_nonpos.mpr h)]

private lemma weight_mono (hl : 0 ≤ l) {a b : ℝ} (h : a ≤ b) (s : ℝ) :
    weight l a s ≤ weight l b s := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub_left h _) le_rfl) (neg_nonpos.mpr hl)

private lemma weight_shift (hl : 0 ≤ l) {a b : ℝ} (h : a ≤ b) (s : ℝ) :
    weight l b s ≤ exp (l * (b-a)) * weight l a s := by
  unfold weight
  rw [← exp_add, exp_le_exp]
  have aux : max (s-a) 0 ≤ b-a + max (s-b) 0 :=
    max_le (by linarith [le_max_left (s-b) 0]) (by linarith [le_max_right (s-b) 0])
  linarith [mul_le_mul_of_nonneg_left aux hl]

theorem integrable_past (hi : Integrable (fun s => weight l t s * ρ s)) :
    IntegrableOn ρ (Iic t) := by
  apply hi.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  simp [weight_past (show s ≤ t from hs)]

theorem M_le_D (hρ : ∀ s, 0 ≤ ρ s) (hi : Integrable (fun s => weight l t s * ρ s)) :
    M ρ t ≤ D l ρ t := by
  unfold M D
  rw [← integral_indicator measurableSet_Iic]
  refine integral_mono ((integrable_past hi).integrable_indicator measurableSet_Iic) hi ?_
  intro s
  by_cases h : s ≤ t
  · simp [h, weight_past h]
  · simpa [h, weight] using mul_nonneg (exp_pos (-l * max (s-t) 0)).le (hρ s)

theorem D_shift (hl : 0 ≤ l) (hρ : ∀ s, 0 ≤ ρ s)
    (hi : ∀ a, Integrable (fun s => weight l a s * ρ s)) {a b : ℝ} (h : a ≤ b) :
    D l ρ a ≤ D l ρ b ∧ D l ρ b ≤ exp (l * (b-a)) * D l ρ a := by
  constructor
  · exact integral_mono (hi a) (hi b) fun s =>
      mul_le_mul_of_nonneg_right (weight_mono hl h s) (hρ s)
  · unfold D
    rw [← integral_const_mul]
    apply integral_mono (hi b) ((hi a).const_mul _)
    intro s
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_shift hl h s) (hρ s)

private lemma weight_diff (hl : 0 ≤ l) {a b : ℝ} (h : a ≤ b) (hb : b ≤ t) (s : ℝ) :
    weight l b s - weight l a s ≤ l * weight l t s * (b-a) := by
  have aux := weight_shift hl h s
  have aux' : exp (-(l * (b-a))) * weight l b s ≤ weight l a s := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact aux
  have low := (mul_le_mul_of_nonneg_right (add_one_le_exp (-(l * (b-a))))
    (show 0 ≤ weight l b s from (exp_pos _).le)).trans aux'
  linarith [mul_le_mul_of_nonneg_left (weight_mono hl hb s)
    (mul_nonneg hl (sub_nonneg.mpr h))]

/-- The derivative exists even at a jump of the density. At the single moving
corner the integrand need not be differentiable. -/
theorem hasDerivAt_D (hl : 0 ≤ l) (hρ : ∀ s, 0 ≤ ρ s)
    (hi : ∀ a, Integrable (fun s => weight l a s * ρ s)) (t : ℝ) :
    HasDerivAt (D l ρ) (l * (D l ρ t - M ρ t)) t := by
  let bound := fun s => l * (weight l (t+1) s * ρ s)
  let G := fun s => l * (weight l t s * ρ s - (Iic t).indicator ρ s)
  have hind := (integrable_past (hi t)).integrable_indicator measurableSet_Iic
  have hG : Integrable G := ((hi t).sub hind).const_mul l
  have val : (∫ s, G s) = l * (D l ρ t - M ρ t) := by
    unfold G D M
    rw [integral_const_mul, integral_sub (hi t) hind, integral_indicator measurableSet_Iic]
  rw [← val]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun a s => weight l a s * ρ s) (bound := bound)
    (Iio_mem_nhds (show t < t+1 by linarith))
    (.of_forall fun a => (hi a).aestronglyMeasurable) (hi t)
    hG.aestronglyMeasurable ?_ ((hi _).const_mul l) ?_).2
  · refine .of_forall fun s => lipschitzOnWith_iff_dist_le_mul.mpr ?_
    have haux (a b : ℝ) (hab : a ≤ b) (hb : b < t+1) :
        dist (weight l b s * ρ s) (weight l a s * ρ s) ≤
          (Real.nnabs (bound s) : ℝ) * dist b a := by
      have hn : 0 ≤ bound s := mul_nonneg hl (mul_nonneg (exp_pos _).le (hρ s))
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (weight_mono hl hab s) (hρ s))),
        Real.coe_nnabs, abs_of_nonneg hn, ← sub_mul]
      exact (mul_le_mul_of_nonneg_right (weight_diff hl hab hb.le s) (hρ s)).trans
        (le_of_eq (by unfold bound; ring))
    intro a ha b hb
    rcases le_total a b with h|h
    · rw [dist_comm, dist_comm a]
      exact haux a b h hb
    · exact haux b a h ha
  · filter_upwards [volume.ae_ne t] with s hs
    rcases lt_or_gt_of_ne hs with h|h
    · have hz : G s = 0 := by simp [G, weight_past h.le, h.le]
      rw [hz]
      apply (hasDerivAt_const t (ρ s)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with a ha
      simp [weight_past (show s ≤ a from le_of_lt ha)]
    · have hd := ((((hasDerivAt_id' t).const_sub s).const_mul (-l)).exp).mul_const (ρ s)
      have hd' : HasDerivAt (fun a => exp (-l * (s-a)) * ρ s) (G s) t := by
        rw [show G s = exp (-l * (s - t)) * (-l * -1) * ρ s by
          simp [G, weight, max_eq_left (sub_nonneg.mpr h.le), not_le.mpr h]
          ring]
        exact hd
      apply hd'.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with a ha
      simp [weight, max_eq_left (sub_nonneg.mpr (show a ≤ s from le_of_lt ha))]

end Density

/-! ## Reflection and the Hilbert-space obstruction -/

variable {n : ℕ}

/-- The same difference integrand will be used both in the strict comparison and
in the estimate for the positive part. -/
def reflectedIntegrand (l : ℝ) (e : Space n) (m : ℝ) (f : Space n → ℝ)
    (x y : Space n) :=
  (riesz l x y - riesz l (reflectMovingPlane e m x) y) *
    (f y - f (reflectMovingPlane e m y))

theorem reflection_identity {l m : ℝ} {e : Space n} (he : ‖e‖ = 1)
    {f : Space n → ℝ} {x : Space n}
    (hx : Integrable (fun y => riesz l x y * f y))
    (hx' : Integrable (fun y => riesz l (reflectMovingPlane e m x) y * f y)) :
    IntegrableOn (reflectedIntegrand l e m f x) (movingHalfSpace e m) ∧
    (∫ y, riesz l x y * f y) - (∫ y, riesz l (reflectMovingPlane e m x) y * f y) =
      ∫ y in movingHalfSpace e m, reflectedIntegrand l e m f x y := by
  let g := fun y => riesz l x y * f y - riesz l (reflectMovingPlane e m x) y * f y
  have hg : Integrable g := hx.sub hx'
  have hg' := (integrable_comp_reflectMovingPlane he m).mpr hg
  have hfun : reflectedIntegrand l e m f x = fun y => g y + g (reflectMovingPlane e m y) := by
    funext y
    unfold reflectedIntegrand g riesz
    rw [norm_reflectMovingPlane_sub_reflectMovingPlane he, ← norm_reflectMovingPlane_sub he]
    ring
  rw [hfun, ← integral_sub hx hx', integral_eq_add_setIntegral_movingHalfSpace he m hg,
    integral_add hg.integrableOn hg'.integrableOn]
  exact ⟨(hg.add hg').integrableOn, rfl⟩

/-- `T` is the restriction from E to D. The second inequality needs only its actual
Hilbert adjoint. No normalization of either measure is required. -/
theorem defect_barrier {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {P Q : ℝ}
    (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (h : Lp ℝ 2 μ) (k : Lp ℝ 2 ν)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ max 1 Q * ‖(T k) x‖)
    (hk : ∀ᵐ y ∂ν, ‖k y‖ ≤ max 1 P * ‖(ContinuousLinearMap.adjoint T h) y‖)
    (hne : h ≠ 0 ∨ k ≠ 0) :
    1 ≤ max 1 P * max 1 Q * ‖T‖ ^ 2 := by
  have hp := zero_le_one.trans (le_max_left (1 : ℝ) P)
  have hq := zero_le_one.trans (le_max_left (1 : ℝ) Q)
  have h1 : ‖h‖ ≤ max 1 Q * (‖T‖ * ‖k‖) :=
    (Lp.norm_le_mul_norm_of_ae_le_mul (g := T k) hh).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm k) hq)
  have h2 : ‖k‖ ≤ max 1 P * (‖T‖ * ‖h‖) := by
    have ht := (ContinuousLinearMap.adjoint T).le_opNorm h
    rw [ContinuousLinearMap.adjoint.norm_map] at ht
    exact (Lp.norm_le_mul_norm_of_ae_le_mul (g := ContinuousLinearMap.adjoint T h) hk).trans
      (mul_le_mul_of_nonneg_left ht hp)
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr (by
    intro hz
    rw [hz, norm_zero, mul_zero, mul_zero] at h2
    exact (hne.resolve_left (not_not.mpr hz)) (norm_le_zero_iff.mp h2))
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul]
  exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
    (norm_nonneg _)) hq).trans (le_of_eq (by ring)))

/-! ## Euclidean comparison. Only the ball about the pole of radius r/2 is singular. -/

section Radial

variable [NeZero n]

def surface (n : ℕ) := (n : ℝ) * volume.real (ball (0 : Space n) 1)
def model (l r : ℝ) (F : ℝ → ℝ) (y : Space n) := max r ‖y‖ ^ (-l) * F ‖y‖
def B (l : ℝ) (F : ℝ → ℝ) (e : Space n) (t : ℝ) :=
  exp (l*t) * ∫ y, riesz l (exp t • e) y * F ‖y‖

/-- Logarithmic polar substitution with the full area factor, including n = 1. -/
theorem polar_log (F : ℝ → ℝ) (hi : Integrable (fun y : Space n => F ‖y‖)) :
    Integrable (R (surface n) n F) ∧
    (∫ y : Space n, F ‖y‖) = ∫ s, R (surface n) n F s := by
  let g := fun r : ℝ => r ^ (n-1) * F r
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, hn, smul_eq_mul] using (integrable_fun_norm_addHaar volume (f := F)).mp hi
  have hs : Integrable (fun s => exp s * g (exp s)) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
    simpa [abs_of_pos, exp_pos] using (h.mp (by simpa [range_exp] using hg))
  have eq : (∫ r in Ioi (0 : ℝ), g r) = ∫ s, exp s * g (exp s) := by
    simpa [range_exp, abs_of_pos, exp_pos] using
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
  have hfun : R (surface n) n F = fun s => surface n * (exp s * g (exp s)) := by
    funext s
    unfold R g
    rw [exp_nat_mul, ← mul_assoc (exp s), ← pow_succ', Nat.sub_add_cancel (NeZero.one_le)]
    ring
  rw [hfun, integral_const_mul, ← eq, integral_fun_norm_addHaar volume F]
  refine ⟨hs.const_mul _, ?_⟩
  simp only [g, hn, nsmul_eq_mul, smul_eq_mul, surface, mul_assoc]

private lemma cancel_scale {u v c l : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c)
    (hl : 0 ≤ l) (h : u ≤ c * v) : v ^ (-l) ≤ c ^ l * u ^ (-l) := by
  have h' := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hu h (neg_nonpos.mpr hl))
    (rpow_pos_of_pos hc l).le
  rwa [mul_rpow hc.le hv.le, ← mul_assoc, ← rpow_add hc, add_neg_cancel, rpow_zero,
    one_mul] at h'

variable {l r : ℝ} {F : ℝ → ℝ} {x : Space n}

private lemma lower_model (hl : 0 ≤ l) (hr : 0 < r) (hx : ‖x‖ = r)
    (hf : ∀ a, 0 < a → 0 ≤ F a) :
    ∀ᵐ y, model l r F y ≤ (2:ℝ)^l * (riesz l x y * F ‖y‖) := by
  filter_upwards [volume.ae_ne x, volume.ae_ne 0] with y hy hy0
  unfold model riesz
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (cancel_scale
    (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) (hr.trans_le (le_max_left _ _))
    (by norm_num) hl ?_) (hf _ (norm_pos_iff.mpr hy0))
  linarith [norm_sub_le x y, le_max_left r ‖y‖, le_max_right r ‖y‖]

private lemma model_nonneg (hf : ∀ a, 0 < a → 0 ≤ F a) :
    0 ≤ᵐ[volume] (model l r F : Space n → ℝ) := by
  filter_upwards [volume.ae_ne (0 : Space n)] with y hy
  exact mul_nonneg (rpow_nonneg (le_trans (norm_nonneg _) (le_max_right _ _)) _)
    (hf _ (norm_pos_iff.mpr hy))

/-- Evaluate a Riesz pole on a ball using the audited Scout1 radial integral. -/
private lemma pole_integral (hl : l < n) (hr : 0 < r) (x : Space n) :
    IntegrableOn (riesz l x) (ball x r) ∧
    (∫ y in ball x r, riesz l x y) =
      (n : ℝ) * r ^ ((n:ℝ)-l) / ((n:ℝ)-l) * volume.real (ball (0 : Space n) 1) := by
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  have h := PDEResLib.setLIntegral_ball_enorm_sub_rpow (μ := volume)
    (sub_pos.mpr hl) hr x
  rw [hn, sub_right_comm, sub_self, zero_sub] at h
  have hm : Measurable (riesz l x) := by unfold riesz; fun_prop
  have he : (∫⁻ y in ball x r, ‖riesz l x y‖ₑ) =
      ENNReal.ofReal ((n:ℝ) * r ^ ((n:ℝ)-l) / ((n:ℝ)-l)) * volume (ball (0 : Space n) 1) := by
    rw [← h]
    apply lintegral_congr_ae
    filter_upwards [(volume.restrict (ball x r)).ae_ne x] with y hy
    unfold riesz
    rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_rpow_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)), ofReal_norm]
  have hpos : 0 < (n:ℝ)-l := sub_pos.mpr hl
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    rw [he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (f := riesz l x)
        (.of_forall fun y => rpow_nonneg (norm_nonneg _) _) hm.aestronglyMeasurable]
    have hp (y : Space n) : 0 ≤ riesz l x y := rpow_nonneg (norm_nonneg _) _
    simp_rw [Real.enorm_eq_ofReal (hp _)] at he
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl

/-- The mass of the inner ball pays for the singular part with explicit constant. -/
private lemma pay_pole (hl : l < n) (hr : 0 < r) (hx : ‖x‖ = r)
    (hf : ∀ a, 0 < a → 0 ≤ F a) (hdec : AntitoneOn F (Ioi 0))
    (hi : Integrable (fun y => riesz l x y * F ‖y‖))
    (hm : Integrable (model l r F : Space n → ℝ)) :
    (∫ y in ball x (r/2), riesz l x y * F ‖y‖) ≤
      (2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) * ∫ y : Space n, model l r F y := by
  have hhalf : 0 < r/2 := half_pos hr
  have hn : 0 < (n:ℝ)-l := sub_pos.mpr hl
  have hsmall : volume.real (ball (0 : Space n) (r/2)) * (r^(-l) * F (r/2)) ≤
      ∫ y : Space n, model l r F y := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans ?_ (setIntegral_le_integral (s := ball 0 (r/2)) hm (model_nonneg hf))
    refine integral_mono_ae (integrableOn_const (C := r^(-l) * F (r/2))
      (μ := volume) (s := ball (0 : Space n) (r/2)) measure_ball_lt_top.ne) hm.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      (volume.restrict (ball (0 : Space n) (r/2))).ae_ne 0] with y hy hy0
    have hy' : ‖y‖ < r/2 := by simpa using hy
    dsimp only [model]
    rw [max_eq_left (show ‖y‖ ≤ r by linarith)]
    exact mul_le_mul_of_nonneg_left (hdec (norm_pos_iff.mpr hy0) hhalf hy'.le) (by positivity)
  obtain ⟨hp, hval⟩ := pole_integral hl hhalf x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsmall (by positivity :
    0 ≤ (2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l))))
  calc
    _ ≤ ∫ y in ball x (r/2), riesz l x y * F (r/2) := by
      apply setIntegral_mono_on hi.integrableOn (hp.mul_const _) measurableSet_ball
      intro y hy
      have hy' : r/2 ≤ ‖y‖ := by
        rw [mem_ball, dist_comm, dist_eq_norm] at hy
        linarith [norm_le_norm_sub_add x y]
      exact mul_le_mul_of_nonneg_left (hdec hhalf (hhalf.trans_le hy') hy')
        (rpow_nonneg (norm_nonneg _) _)
    _ = _ := by
      rw [integral_mul_const, hval, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : Space n) (r/2),
        Measure.addHaar_real_closedBall volume _ hhalf.le, show Module.finrank ℝ (Space n) = n
          by simp [Space], sub_eq_add_neg (n : ℝ) l, rpow_add hhalf, rpow_natCast,
        Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
      ring

private lemma upper_model (hl : 0 < l) (hn : l < n) (hr : 0 < r) (hx : ‖x‖ = r)
    (hf : ∀ a, 0 < a → 0 ≤ F a) (hdec : AntitoneOn F (Ioi 0))
    (hi : Integrable (fun y => riesz l x y * F ‖y‖))
    (hm : Integrable (model l r F : Space n → ℝ)) :
    (∫ y, riesz l x y * F ‖y‖) ≤
      ((2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l) * ∫ y : Space n, model l r F y := by
  rw [← integral_add_compl (measurableSet_ball (x := x) (ε := r/2)) hi, add_mul]
  refine add_le_add (pay_pole hn hr hx hf hdec hi hm) ?_
  have ht := setIntegral_le_integral (s := (ball x (r/2))ᶜ) hm (model_nonneg hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (3:ℝ)^l))
  rw [← integral_const_mul]
  apply integral_mono_ae hi.integrableOn (hm.integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl,
    (volume.restrict (ball x (r/2))ᶜ).ae_ne 0] with y hy hy0
  have hd : r/2 ≤ ‖x-y‖ := by
    simpa [mem_ball, dist_comm y x, dist_eq_norm] using hy
  dsimp only [model, riesz]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (cancel_scale (hr.trans_le (le_max_left _ _))
    ((half_pos hr).trans_le hd) (by norm_num) hl.le ?_) (hf _ (norm_pos_iff.mpr hy0))
  apply max_le
  · linarith
  · linarith [norm_le_norm_sub_add y x, norm_sub_rev y x]

private lemma model_log (t : ℝ) (hm : Integrable (model l (exp t) F : Space n → ℝ)) :
    Integrable (fun s => weight l t s * R (surface n) n F s) ∧
    D l (R (surface n) n F) t =
      exp (l*t) * ∫ y : Space n, model l (exp t) F y := by
  let f := fun r : ℝ => max (exp t) r ^ (-l) * F r
  have h := polar_log (n := n) f hm
  have eq : (fun s => weight l t s * R (surface n) n F s) =
      fun s => exp (l*t) * R (surface n) n f s := by
    funext s
    have hmax : max (exp t) (exp s) = exp (max t s) := exp_monotone.map_max.symm
    have hw : weight l t s = exp (l*t) * max (exp t) (exp s) ^ (-l) := by
      rw [hmax, ← exp_mul, ← exp_add]
      unfold weight
      congr 1
      rcases le_total s t with hst|hst
      · rw [max_eq_right (sub_nonpos.mpr hst), max_eq_left hst]; ring
      · rw [max_eq_left (sub_nonneg.mpr hst), max_eq_right hst]; ring
    unfold R f
    rw [hw]
    ring
  unfold D
  rw [eq, integral_const_mul, ← h.2]
  exact ⟨h.1.const_mul _, rfl⟩

/-- Two-sided estimate with explicit locally uniform constants. Finiteness of the
original potential suffices for absolute convergence of the comparison integral. -/
theorem potential_comparison (hl : 0 < l) (hn : l < n)
    (hf : ∀ a, 0 < a → 0 ≤ F a) (hdec : AntitoneOn F (Ioi 0)) (hfm : Measurable F)
    {e : Space n} (he : ‖e‖ = 1) (t : ℝ)
    (hi : Integrable (fun y => riesz l (exp t • e) y * F ‖y‖)) :
    Integrable (fun s => weight l t s * R (surface n) n F s) ∧
    D l (R (surface n) n F) t ≤ (2:ℝ)^l * B l F e t ∧
    B l F e t ≤ ((2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l) * D l (R (surface n) n F) t := by
  have hx : ‖exp t • e‖ = exp t := by simp [norm_smul, he, abs_of_pos (exp_pos _)]
  have hlo := lower_model hl.le (exp_pos t) hx hf
  have hm : Integrable (model l (exp t) F : Space n → ℝ) :=
    (hi.const_mul _).mono_nonneg (by unfold model; fun_prop) (model_nonneg hf) hlo
  obtain ⟨hint, hv⟩ := model_log t hm
  refine ⟨hint, ?_, ?_⟩
  · unfold B
    rw [hv, mul_left_comm ((2:ℝ)^l), ← integral_const_mul ((2:ℝ)^l)]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hm (hi.const_mul _) hlo) (exp_pos _).le
  · unfold B
    rw [hv, mul_left_comm (_ + _)]
    exact mul_le_mul_of_nonneg_left (upper_model hl hn (exp_pos t) hx hf hdec hi hm) (exp_pos _).le

end Radial

/-- Consequences (2.2) before substitution of the source. For the second estimate
take `l = A+B`, `v t = exp (-A*t) * B l F e t`. -/
theorem cylinder_comparison [NeZero n] {l A : ℝ} {F : ℝ → ℝ}
    (hl : 0 < l) (hn : l < n)
    (hf : ∀ a, 0 < a → 0 ≤ F a) (hdec : AntitoneOn F (Ioi 0)) (hfm : Measurable F)
    {e : Space n} (he : ‖e‖ = 1)
    (hi : ∀ t : ℝ, Integrable (fun y => riesz l (exp t • e) y * F ‖y‖))
    (v : ℝ → ℝ) (hv : ∀ t, v t = exp (-A*t) * B l F e t) (t s : ℝ) :
    exp (-A*t) * R (surface n) n F t ≤ (n : ℝ) * (2:ℝ)^l * v t ∧
    v t ≤ (((2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l) * 2^l) *
      exp ((l-A)*max (t-s) 0 + A*max (s-t) 0) * v s := by
  let ρ := R (surface n) n F
  have hω : 0 ≤ surface n := by unfold surface; positivity
  have hρ (a : ℝ) : 0 ≤ ρ a :=
    mul_nonneg (mul_nonneg hω (exp_pos _).le) (hf _ (exp_pos a))
  have c (a : ℝ) := potential_comparison hl hn hf hdec hfm he a (hi a)
  have hint (a : ℝ) := (c a).1
  have hc : 0 ≤ (2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l := by
    have := sub_pos.mpr hn
    positivity
  constructor
  · have ht := (M_le_D hρ (hint t)).trans (c t).2.1
    have h := (R_le_nM hω (hl.trans hn) hdec t (integrable_past (hint t))).trans
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    rw [hv]
    exact (mul_le_mul_of_nonneg_left h (exp_pos (-A*t)).le).trans (le_of_eq (by ring))
  · have hst : D l ρ t ≤ exp (l * max (t-s) 0) * D l ρ s := by
      rcases le_total t s with h|h
      · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, exp_zero, one_mul]
        exact (D_shift hl.le hρ hint h).1
      · rw [max_eq_left (sub_nonneg.mpr h)]
        exact (D_shift hl.le hρ hint h).2
    have hlag : (l-A)*max (t-s) 0 + A*max (s-t) 0 =
        -A*t + l * max (t-s) 0 - (-A*s) := by
      rcases le_total t s with h|h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    have h := (c t).2.2.trans (mul_le_mul_of_nonneg_left
      (hst.trans (mul_le_mul_of_nonneg_left (c s).2.1 (exp_pos _).le)) hc)
    rw [hv, hv, hlag, exp_sub, exp_add]
    refine (mul_le_mul_of_nonneg_left h (exp_pos (-A*t)).le).trans (le_of_eq ?_)
    field_simp

/-- Exact substitution in the lower bound, with the power on the cylindrical profile. -/
theorem cylinder_source {ω n A β a p : ℝ} (u : ℝ → ℝ) (t : ℝ) (hu : 0 ≤ u (exp t))
    (hs : n - A - β = a*p) :
    exp (-A*t) * R ω n (fun r => r^(-β) * u r ^ p) t =
      ω * Secant.cylinder a u t ^ p := by
  unfold R Secant.cylinder
  dsimp only
  rw [mul_rpow (exp_pos _).le hu, ← exp_mul, ← exp_mul]
  have h : exp (a*t*p) = exp (-A*t) * exp (n*t) * exp (t * -β) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination -t * hs
  rw [h]
  ring

/-- The scaling inputs for the finite bootstrap come from the actual core exponents. -/
theorem critical_bootstrap (E : Exponents n) (hw : 0 < E.β + E.γ) :
    ∃ d : ℝ, (E.α-E.β-E.γ) / n < d ∧ d < E.α / n ∧
      ∃ j : ℕ, (step E.P E.Q d)^[j] (E.a / n, E.b / n) = (0,0) := by
  have h := E.admissible
  have hi : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b :=
    Riesz.steinWeiss h
  have hn : 0 < (n:ℝ) := by linarith [h.dim]
  have hd : 0 < E.α - E.β - E.γ := by linarith [h.strict]
  obtain ⟨d, h1, h2⟩ := exists_between
    (div_lt_div_of_pos_right (show E.α-E.β-E.γ < E.α by linarith) hn)
  refine ⟨d,h1,h2,bootstrap_terminates hi.P_pos.le hi.Q_pos.le
    (div_pos (by linarith [hi.A_pos,h.left]) hn)
    (div_pos (by linarith [hi.B_pos,h.right]) hn) (div_pos hd hn).le h1 ?_ ?_⟩
  · rw [← mul_div_assoc, ← add_div, mul_comm E.Q, hi.bQ]
    ring
  · rw [← mul_div_assoc, ← add_div, mul_comm E.P, hi.aP]
    ring

/-! ## From the integral equations to the relative defects -/

section Planes

variable {l m β γ P Q : ℝ} {U V : Space n → ℝ} {e x : Space n}

/-- Positive representative, continuous away from the origin. -/
structure Regular (U : Space n → ℝ) : Prop where
  pos : ∀ x, x ≠ 0 → 0 < U x
  meas : Measurable U
  cont : ∀ x, x ≠ 0 → ContinuousAt U x

def source (γ Q : ℝ) (V : Space n → ℝ) (y : Space n) := ‖y‖ ^ (-γ) * V y ^ Q

def X (l γ Q : ℝ) (V : Space n → ℝ) (x : Space n) :=
  ∫ y, riesz l x y * source γ Q V y

/-- One coefficient-one Stein–Weiss equation. -/
def Row (l β γ Q : ℝ) (U V : Space n → ℝ) : Prop :=
  ∀ x, x ≠ 0 → U x = ‖x‖ ^ (-β) * X l γ Q V x

def Valid (e : Space n) (m : ℝ) (x : Space n) : Prop :=
  inner ℝ x e < m ∧ reflectMovingPlane e m x ≠ 0

def bad (e : Space n) (m : ℝ) (U : Space n → ℝ) : Set (Space n) :=
  {x | Valid e m x ∧ U (reflectMovingPlane e m x) < U x}

def defect (e : Space n) (m : ℝ) (U : Space n → ℝ) :=
  (bad e m U).indicator fun x => 1 - U (reflectMovingPlane e m x) / U x

def averageRow (l γ Q : ℝ) (V k : Space n → ℝ) (x : Space n) :=
  (∫ y, riesz l x y * source γ Q V y * k y) / X l γ Q V x

def Strict (e : Space n) (m : ℝ) (U : Space n → ℝ) : Prop :=
  ∀ x, Valid e m x → U x < U (reflectMovingPlane e m x)

private lemma valid_ne (hm : m < 0) (hx : Valid e m x) : x ≠ 0 := by
  intro h
  have := hx.1.trans hm
  simp [h] at this

private lemma refl_cont (e x : Space n) : Continuous fun m => reflectMovingPlane e m x := by
  unfold reflectMovingPlane
  fun_prop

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

private lemma X_pos (hU : Regular U) (hrow : Row l β γ Q U V) (hx : x ≠ 0) :
    0 < X l γ Q V x := by
  have hu := hU.pos x hx
  rw [hrow x hx] at hu
  exact pos_of_mul_pos_right hu (rpow_nonneg (norm_nonneg _) _)

private lemma row_int (hU : Regular U) (hrow : Row l β γ Q U V) (hx : x ≠ 0) :
    Integrable (fun y => riesz l x y * source γ Q V y) := by
  by_contra hi
  have := X_pos hU hrow hx
  rw [X, integral_undef hi] at this
  exact lt_irrefl _ this

private lemma power_cost {a b c d q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : c ≤ d) (hq : 0 < q) :
    c * a^q - d * b^q ≤ max 1 q * (c * a^q * max (1 - b/a) 0) := by
  have h := (le_max_left _ _).trans (relative_power (div_pos hb ha).le hq)
  rw [div_rpow hb.le ha.le] at h
  have hap := rpow_pos_of_pos ha q
  calc
    _ ≤ c * a^q - c * b^q := sub_le_sub_left
      (mul_le_mul_of_nonneg_right hd (rpow_pos_of_pos hb _).le) _
    _ = c * a^q * (1 - b^q / a^q) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg hc hap.le)).trans (le_of_eq (by ring))

private lemma weight_le (he : ‖e‖ = 1) (hm : m < 0) (hx : Valid e m x) (hb : 0 ≤ β) :
    ‖x‖ ^ (-β) ≤ ‖reflectMovingPlane e m x‖ ^ (-β) :=
  rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx.2)
    (norm_reflectMovingPlane_lt he hm hx.1).le (neg_nonpos.mpr hb)

private lemma source_pos (hV : Regular V) (hx : x ≠ 0) :
    0 < source γ Q V x :=
  mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hx) _) (rpow_pos_of_pos (hV.pos _ hx) _)

private lemma row_diff (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l)
    (hγ : 0 ≤ γ) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hrow : Row l β γ Q U V) (hx : Valid e m x) :
    X l γ Q V x - X l γ Q V (reflectMovingPlane e m x) ≤
      max 1 Q * ∫ y, riesz l x y * source γ Q V y * defect e m V y := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  have hi := row_int hU hrow (valid_ne hm hx)
  obtain ⟨hd, hval⟩ := reflection_identity he hi (row_int hU hrow hx.2)
  let G := fun y => riesz l x y * source γ Q V y * defect e m V y
  have hk (y : Space n) : 0 ≤ riesz l x y := rpow_nonneg (norm_nonneg _) _
  have hnn : 0 ≤ᵐ[volume] G := by
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    exact mul_nonneg (mul_nonneg (hk y) (source_pos hV hy).le) (defect_range hV hm e y).1
  have hiG : Integrable G := by
    refine hi.mono_nonneg (hi.aestronglyMeasurable.mul
      (defect_measurable hV e m).aestronglyMeasurable) hnn ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    exact mul_le_of_le_one_right (mul_nonneg (hk y) (source_pos hV hy).le)
      (defect_range hV hm e y).2
  have hq' : 0 ≤ max 1 Q := zero_le_one.trans (le_max_left _ _)
  unfold X
  rw [hval]
  have hsub := setIntegral_le_integral (s := movingHalfSpace e m) hiG hnn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub hq')
  rw [← integral_const_mul]
  apply integral_mono_ae hd (hiG.integrableOn.const_mul _)
  filter_upwards [ae_valid he m, ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
  have hk' : 0 ≤ riesz l x y - riesz l (reflectMovingPlane e m x) y :=
    (rieszDifference_pos (neg_neg_of_pos hl) he hx.1 hy.1 hyx.symm).le
  have hsrc : source γ Q V y - source γ Q V (reflectMovingPlane e m y) ≤
      max 1 Q * (source γ Q V y * defect e m V y) := by
    rw [defect_eq hV hm hy]
    exact power_cost (hV.pos _ (valid_ne hm hy)) (hV.pos _ hy.2)
      (rpow_nonneg (norm_nonneg _) _) (weight_le he hm hy hγ) hq
  have hb : riesz l x y - riesz l (reflectMovingPlane e m x) y ≤ riesz l x y :=
    sub_le_self _ (rpow_nonneg (norm_nonneg _) _)
  exact (mul_le_mul_of_nonneg_left hsrc hk').trans
    ((mul_le_mul_of_nonneg_right hb (mul_nonneg hq' (mul_nonneg
      (source_pos hV (valid_ne hm hy)).le (defect_range hV hm e y).1))).trans
      (le_of_eq (by dsimp only [G]; ring)))

theorem pointwise_defect (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l)
    (hb : 0 ≤ β) (hγ : 0 ≤ γ) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hrow : Row l β γ Q U V) (x : Space n) :
    ‖defect e m U x‖ ≤ max 1 Q *
      ‖(bad e m U).indicator (averageRow l γ Q V (defect e m V)) x‖ := by
  by_cases h : x ∈ bad e m U
  · have hx := h.1
    have hx0 := valid_ne hm hx
    have hp := X_pos hU hrow hx0
    have hpr := X_pos hU hrow hx.2
    have hratio : X l γ Q V (reflectMovingPlane e m x) / X l γ Q V x ≤
        U (reflectMovingPlane e m x) / U x := by
      rw [hrow _ hx.2, hrow _ hx0, div_le_div_iff₀ hp
        (mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hx0) _) hp)]
      calc
        _ = ‖x‖^(-β) * X l γ Q V (reflectMovingPlane e m x) * X l γ Q V x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (weight_le he hm hx hb) hpr.le) hp.le
    rw [Real.norm_of_nonneg (defect_range hU hm e x).1, defect, indicator_of_mem h,
      indicator_of_mem h]
    refine le_trans (sub_le_sub_left hratio _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _)
      (zero_le_one.trans (le_max_left (1:ℝ) Q)))
    unfold averageRow
    rw [← mul_div_assoc, ← div_self hp.ne', ← sub_div, div_self hp.ne']
    exact div_le_div_of_nonneg_right (row_diff he hm hl hγ hq hU hV hrow hx) hp.le
  · simp [defect, h]

private lemma half_nonempty (he : ‖e‖ = 1) (m : ℝ) :
    volume (movingHalfSpace e m) ≠ 0 := by
  have ho : IsOpen {x : Space n | inner ℝ x e < m} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hp : ({x : Space n | inner ℝ x e < m} : Set (Space n)).Nonempty := by
    refine ⟨(m-1) • e, ?_⟩
    simp only [mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  exact ne_of_gt ((ho.measure_pos volume hp).trans_le
    (measure_mono (fun _ h => (mem_movingHalfSpace_iff.mpr (le_of_lt h)))))

/-- Strict input comparison or a single strict source weight propagates to the
unweighted potential, and then to its physical representative. -/
private lemma strict_row (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l)
    (hb : 0 ≤ β) (hγ : 0 ≤ γ) (hq : 0 < Q) (hU : Regular U)
    (hV : Regular V) (hrow : Row l β γ Q U V)
    (hin : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m),
      V y ≤ V (reflectMovingPlane e m y) ∧ (0 < γ ∨ V y < V (reflectMovingPlane e m y))) :
    Strict e m (X l γ Q V) ∧ Strict e m U := by
  have hX : Strict e m (X l γ Q V) := by
    intro x hx
    have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
    have : (ae (volume.restrict (movingHalfSpace e m))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (half_nonempty he m))
    obtain ⟨hint,heq⟩ := reflection_identity he
      (row_int hU hrow (valid_ne hm hx)) (row_int hU hrow hx.2)
    apply sub_neg.mp
    unfold X
    rw [heq, ← neg_pos, ← integral_neg]
    have hp : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m),
        0 < -reflectedIntegrand l e m (source γ Q V) x y := by
      filter_upwards [ae_valid he m, hin, ae_restrict_of_ae (volume.ae_ne x)] with y hy hi hyx
      have h0 := valid_ne hm hy
      have hv := hV.pos y h0
      have hpow := rpow_le_rpow hv.le hi.1 hq.le
      have hsrc : source γ Q V y < source γ Q V (reflectMovingPlane e m y) := by
        unfold source
        rcases hi.2 with h|h
        · exact (mul_lt_mul_of_pos_right
            (rpow_lt_rpow_of_neg (norm_pos_iff.mpr hy.2)
              (norm_reflectMovingPlane_lt he hm hy.1) (neg_neg_of_pos h))
            (rpow_pos_of_pos hv Q)).trans_le
              (mul_le_mul_of_nonneg_left hpow (rpow_nonneg (norm_nonneg _) _))
        · exact (mul_lt_mul_of_pos_left (rpow_lt_rpow hv.le h hq)
            (rpow_pos_of_pos (norm_pos_iff.mpr h0) (-γ))).trans_le
            (mul_le_mul_of_nonneg_right (weight_le he hm hy hγ) (rpow_pos_of_pos (hV.pos _ hy.2) _).le)
      exact neg_pos.mpr (mul_neg_of_pos_of_neg
        (rieszDifference_pos (neg_neg_of_pos hl) he hx.1 hy.1 hyx.symm) (sub_neg.mpr hsrc))
    have hnn := hp.mono fun _ h => h.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun hz => ?_)
    obtain ⟨y, hpy, hy⟩ := (hp.and
      ((integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp hz.symm)).exists
    exact hpy.ne' hy
  refine ⟨hX, fun x hx => ?_⟩
  have hx0 := valid_ne hm hx
  rw [hrow _ hx0, hrow _ hx.2]
  exact (mul_lt_mul_of_pos_left (hX x hx) (rpow_pos_of_pos (norm_pos_iff.mpr hx0) _)).trans_le
    (mul_le_mul_of_nonneg_right (weight_le he hm hx hb) (X_pos hU hrow hx.2).le)

private lemma strict_pair (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (hw : 0 < β + γ) (hp : 0 < P) (hq : 0 < Q)
    (hU : Regular U) (hV : Regular V) (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (h1 : ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), U x ≤ U (reflectMovingPlane e m x))
    (h2 : ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), V x ≤ V (reflectMovingPlane e m x)) :
    (Strict e m (X l γ Q V) ∧ Strict e m U) ∧
    (Strict e m (X l β P U) ∧ Strict e m V) := by
  have hx := strict_row he hm hl hb hg hq hU hV hu
  have hy := strict_row he hm hl hg hb hp hV hU hv
  rcases lt_or_ge 0 γ with h|h
  · have a := hx (h2.mono fun _ hr => ⟨hr, Or.inl h⟩)
    exact ⟨a, hy ((h1.and (ae_valid he m)).mono fun y hr =>
      ⟨hr.1, Or.inr (a.2 y hr.2)⟩)⟩
  · have h' : 0 < β := by linarith
    have b := hy (h1.mono fun _ hr => ⟨hr, Or.inl h'⟩)
    exact ⟨hx ((h2.and (ae_valid he m)).mono fun y hr =>
      ⟨hr.1, Or.inr (b.2 y hr.2)⟩), b⟩

variable {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Analytic input from the full-space conditional operator. The two formulas
specify the restriction on functions supported in the input sets. The small-set
estimate is uniform in the input set. No symmetry or plane comparison occurs here. -/
structure RestrictionGain (l β γ P Q : ℝ) (U V : Space n → ℝ)
    (μ ν : Measure (Space n)) : Prop where
  ac : μ ≪ volume
  left : volume ≪ μ
  right : volume ≪ ν
  small : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ D E : Set (Space n), MeasurableSet D → MeasurableSet E → μ.real D < δ →
    ∃ T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, ‖T‖ < η ∧
      (∀ (k : Space n → ℝ) (hk : MemLp k 2 ν), (∀ y ∉ E, k y = 0) →
        ⇑(T (hk.toLp k)) =ᵐ[μ] D.indicator (averageRow l γ Q V k)) ∧
      (∀ (h : Space n → ℝ) (hh : MemLp h 2 μ), (∀ x ∉ D, h x = 0) →
        ⇑(ContinuousLinearMap.adjoint T (hh.toLp h)) =ᵐ[ν] E.indicator (averageRow l β P U h))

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

private lemma small_strict (hl : 0 < l) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hw : 0 < β + γ)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (hC : RestrictionGain l β γ P Q U V μ ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, μ.real (bad e m U) < δ →
      (Strict e m (X l γ Q V) ∧ Strict e m U) ∧
      (Strict e m (X l β P U) ∧ Strict e m V) := by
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
        exact pointwise_defect he hm hl hb hg hq hU hV hu x
      · filter_upwards [dk.coeFn_toLp, hT' _ dh (fun y hy => indicator_of_notMem hy _)]
          with x hx htx
        rw [hx, htx]
        exact pointwise_defect he hm hl hg hb hp hV hU hv x
    have hs := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn (norm_nonneg T) (by decide : 2 ≠ 0)) hc
    rw [inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne'] at hs
    exact hs.not_ge hbarr
  exact strict_pair he hm hl hb hg hw hp hq hU hV hu hv
    (weak_of_zero he hm hU hC.left hzero.1) (weak_of_zero he hm hV hC.right hzero.2)


/-- Dominated convergence of the mass of the actual bad sets, used both at
infinity and at an interior plane. -/
private lemma bad_tendsto (hU : Regular U) {L : Filter ℝ} [L.IsCountablyGenerated]
    (h : ∀ᵐ x ∂μ, ∀ᶠ s in L, x ∉ bad e s U) :
    Tendsto (fun s => μ.real (bad e s U)) L (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := L)
    (F := fun s => (bad e s U).indicator (1 : Space n → ℝ)) (f := fun _ => (0:ℝ))
    (fun _ => 1) (.of_forall fun s =>
      (measurable_one.indicator (bad_measurable hU e s)).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun x => by
      by_cases hx : x ∈ bad e s U <;> simp [hx])
    (integrable_const _) (h.mono fun x hx =>
      tendsto_const_nhds.congr' (hx.mono fun s hs => (indicator_of_notMem hs _).symm))
  simpa only [integral_indicator_one (bad_measurable hU e _), integral_zero] using ht

theorem bad_tendsto_atBot (hU : Regular U) (e : Space n) :
    Tendsto (fun s => μ.real (bad e s U)) atBot (𝓝 0) := by
  apply bad_tendsto hU
  exact .of_forall fun x => (eventually_le_atBot (inner ℝ x e)).mono
    fun _ hs hx => hx.1.1.not_ge hs

theorem bad_tendsto_at_strict (hU : Regular U) (hac : μ ≪ volume) (he : ‖e‖ = 1)
    (hs : Strict e m U) :
    Tendsto (fun s => μ.real (bad e s U)) (𝓝 m) (𝓝 0) := by
  apply bad_tendsto hU
  apply hac.ae_le
  filter_upwards [(ae_restrict_iff' (measurableSet_movingHalfSpace e m)).mp (ae_valid he m)]
    with x hx
  by_cases h : x ∈ movingHalfSpace e m
  · have hv := hx h
    have hc : ContinuousAt (fun s => U (reflectMovingPlane e s x)) m :=
      (hU.cont _ hv.2).comp (f := fun s => reflectMovingPlane e s x) (refl_cont e x).continuousAt
    filter_upwards [hc.eventually (Ioi_mem_nhds (hs x hv))] with s hlt
    exact fun hb => (not_lt_of_ge (le_of_lt hlt)) hb.2
  · have hx' : m < inner ℝ x e := lt_of_not_ge (fun hh => h hh)
    filter_upwards [Iio_mem_nhds hx'] with s hlt
    exact fun hb => hb.1.1.not_ge (le_of_lt hlt)

private lemma bad_persists (hU : Regular U) (hx : x ∈ bad e m U) :
    ∀ᶠ s in 𝓝 m, x ∈ bad e s U := by
  have hc := (refl_cont e x).continuousAt (x := m)
  have ht : ContinuousAt (fun s => U (reflectMovingPlane e s x)) m :=
    (hU.cont _ hx.1.2).comp (f := fun s => reflectMovingPlane e s x) hc
  filter_upwards [Ioi_mem_nhds hx.1.1, hc.eventually_ne hx.1.2,
    ht.eventually (Iio_mem_nhds hx.2)] with s h1 h2 h3
  exact ⟨⟨h1,h2⟩,h3⟩

/-- The set of good negative planes is closed by continuity, open by strict
comparison and the same small-set bound, and inhabited by the tail estimate.
This avoids choosing a sequence of stopping planes. -/
theorem continuation (hU : Regular U) (he : ‖e‖ = 1) (hac : μ ≪ volume)
    {δ : ℝ} (hd : 0 < δ)
    (hsmall : ∀ m < 0, μ.real (bad e m U) < δ → Strict e m U) :
    ∀ m < 0, μ.real (bad e m U) < δ := by
  let S : Set (Iio (0:ℝ)) := {s | bad e s U = ∅}
  have toMass (s : Iio (0:ℝ)) (hs : s ∈ S) : μ.real (bad e s U) < δ := by
    rw [show bad e s U = ∅ from hs, measureReal_empty]
    exact hd
  have toS (s : Iio (0:ℝ)) (hs : μ.real (bad e s U) < δ) : s ∈ S := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => (hsmall s s.2 hs x hx.1).not_ge hx.2.le
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show bad e s U ≠ ∅ from hs)
    filter_upwards [continuous_subtype_val.continuousAt (x := s) |>.eventually
      (bad_persists hU hx)] with a ha
    exact fun h => (Set.nonempty_iff_ne_empty.mp ⟨x,ha⟩) h
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have ht := bad_tendsto_at_strict hU hac he (hsmall _ s.2 (toMass s hs))
    filter_upwards [(ht.comp (continuous_subtype_val.continuousAt (x := s))).eventually
      (Iio_mem_nhds hd)] with a ha
    exact toS a ha
  obtain ⟨s,hs,hδ⟩ := ((eventually_lt_atBot (0:ℝ)).and
    ((bad_tendsto_atBot (μ := μ) hU e).eventually (Iio_mem_nhds hd))).exists
  have : PreconnectedSpace (Iio (0:ℝ)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iio
  have hall := IsClopen.eq_univ (show IsClopen S from ⟨hclosed,hopen⟩)
    ⟨⟨s,hs⟩, toS ⟨s,hs⟩ hδ⟩
  exact fun m hm => toMass ⟨m,hm⟩ (by rw [hall]; exact mem_univ _)

/-- Full negative-threshold strict comparison for the physical functions
and their unweighted potentials. -/
theorem all_planes (hl : 0 < l) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hw : 0 < β + γ)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (hC : RestrictionGain l β γ P Q U V μ ν) (he : ‖e‖ = 1) (hm : m < 0) :
    (Strict e m (X l γ Q V) ∧ Strict e m U) ∧
    (Strict e m (X l β P U) ∧ Strict e m V) := by
  obtain ⟨δ,hd,hsmall⟩ := small_strict hl hb hg hw hp hq hU hV hu hv hC
  exact hsmall e he m hm (continuation hU he hC.ac hd
    (fun s hs h => (hsmall e he s hs h).1.2) m hm)

/-- Comparison up to the limiting plane. No continuity at the origin is used. -/
private lemma at_zero_plane (hc : ∀ x, x ≠ 0 → ContinuousAt U x)
    (h : ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, Strict e m U)
    (he : ‖e‖ = 1) (hx : inner ℝ x e < 0) :
    U x ≤ U (reflectMovingPlane e 0 x) := by
  have hr : reflectMovingPlane e 0 x ≠ 0 := by
    intro hz
    have hi := inner_reflectMovingPlane he 0 x
    rw [hz, inner_zero_left] at hi
    linarith
  have ht := (hc _ hr).tendsto.comp ((refl_cont e x).continuousAt (x := 0)).tendsto
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio 0) ht) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds ((refl_cont e x).continuousAt.eventually_ne hr)] with s hs hx' hr'
  exact (h e he s hs x ⟨hx',hr'⟩).le

theorem symmetry (hc : ∀ x, x ≠ 0 → ContinuousAt U x)
    (h : ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, Strict e m U) :
    ∀ ⦃x y⦄, ‖x‖ = ‖y‖ → U x = U y := by
  have cmp (e : Space n) (he : ‖e‖ = 1) (x : Space n) :
      U x ≤ U (reflectMovingPlane e 0 x) := by
    rcases lt_trichotomy (inner ℝ x e) 0 with hx|hx|hx
    · exact at_zero_plane hc h he hx
    · rw [reflectMovingPlane_of_mem_movingPlane (mem_movingPlane_iff.mpr hx)]
    · have a := at_zero_plane hc h (show ‖-e‖ = 1 by rw [norm_neg, he]) (x := x)
        (by rw [inner_neg_right]; exact neg_lt_zero.mpr hx)
      rw [show reflectMovingPlane (-e) 0 x = reflectMovingPlane e 0 x by
        simpa only [neg_zero] using reflectMovingPlane_neg e 0 x] at a
      exact a
  apply isRadial_of_forall_reflectMovingPlane_zero_eq
  intro e he x
  refine le_antisymm ?_ (cmp e he x)
  simpa only [reflectMovingPlane_reflectMovingPlane he] using cmp e he (reflectMovingPlane e 0 x)

/-- A positive profile with the strict reflection property away from zero. -/
def RadialStrict (U : Space n → ℝ) : Prop :=
  (∀ ⦃x y⦄, ‖x‖ = ‖y‖ → U x = U y) ∧
  ∀ x y, x ≠ 0 → ‖x‖ < ‖y‖ → U y < U x

/-- Extend the bounded-above transform `-1/U` by zero at the origin, so that
Scout3's strict theorem applies even when U itself has a pole there. -/
theorem strict_off_origin (hn : 1 ≤ n)
    (hp : ∀ x, x ≠ 0 → 0 < U x) (hc : ∀ x, x ≠ 0 → ContinuousAt U x)
    (h : ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, Strict e m U) :
    RadialStrict U := by
  have hs := symmetry hc h
  let W (x : Space n) := if x = 0 then 0 else -(U x)⁻¹
  have hr : ∀ ⦃x y⦄, ‖x‖ = ‖y‖ → W x = W y := by
    intro x y hxy
    have h0 : x = 0 ↔ y = 0 := by rw [← norm_eq_zero, hxy, norm_eq_zero]
    simp only [W, h0, hs hxy]
  have hW : ∀ m < 0, ∀ x : Space n, inner ℝ x (stdUnitVec hn) < m →
      W x < W (reflectMovingPlane (stdUnitVec hn) m x) := by
    intro m hm x hx
    have hx0 : x ≠ 0 := by
      intro hz
      rw [hz, inner_zero_left] at hx
      exact hm.not_ge hx.le
    by_cases hy : reflectMovingPlane (stdUnitVec hn) m x = 0
    · simp [W, hx0, hy, hp x hx0]
    · simp only [W, ite_eq_right hx0, ite_eq_right hy, neg_lt_neg_iff]
      exact (inv_lt_inv₀ (hp _ hy) (hp _ hx0)).mpr
        (h _ (norm_stdUnitVec hn) _ hm x ⟨hx,hy⟩)
  refine ⟨hs, fun x y hx hxy => ?_⟩
  have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans hxy)
  have a := strictRadialDecrease_of_reflect_lt hn hr hW x y hxy
  simp only [W, ite_eq_right hx, ite_eq_right hy, neg_lt_neg_iff] at a
  exact (inv_lt_inv₀ (hp _ hx) (hp _ hy)).mp a

private lemma continuous_X (hU : Regular U) (hrow : Row l β γ Q U V)
    (x : Space n) (hx : x ≠ 0) : ContinuousAt (X l γ Q V) x := by
  have hc : ContinuousAt (fun y : Space n => ‖y‖ ^ (-β)) x :=
    (Scout3.contDiffAt_norm_rpow_of_ne (n := 1) (-β) hx).continuousAt
  apply ((hU.cont x hx).div hc (rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne').congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id x ≠ (0 : Space n) from hx)] with y hy
  change y ≠ 0 at hy
  change _ = U y / ‖y‖^(-β)
  rw [hrow y hy, mul_div_cancel_left₀ _ (rpow_pos_of_pos (norm_pos_iff.mpr hy) _).ne']

/-- Weighted symmetry and strict decrease for all four physical-space functions. -/
theorem moving_planes (hn : 1 ≤ n) (hl : 0 < l) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (hw : 0 < β + γ) (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (hC : RestrictionGain l β γ P Q U V μ ν) :
    RadialStrict U ∧ RadialStrict V ∧ RadialStrict (X l γ Q V) ∧ RadialStrict (X l β P U) := by
  have h (e : Space n) (he : ‖e‖ = 1) (m : ℝ) (hm : m < 0) :=
    all_planes hl hb hg hw hp hq hU hV hu hv hC he hm
  exact ⟨strict_off_origin hn hU.pos hU.cont (fun e he m hm => (h e he m hm).1.2),
    strict_off_origin hn hV.pos hV.cont (fun e he m hm => (h e he m hm).2.2),
    strict_off_origin hn (fun _ hx => X_pos hU hu hx) (continuous_X hU hu)
      (fun e he m hm => (h e he m hm).1.1),
    strict_off_origin hn (fun _ hx => X_pos hV hv hx) (continuous_X hV hv)
      (fun e he m hm => (h e he m hm).2.1)⟩

def ray (e : Space n) (f : Space n → ℝ) (r : ℝ) := f (r • e)

/-- The `Triangles.xdec/ydec` and `Secant.Solution.x/y` field types. -/
theorem radial_fields (he : ‖e‖ = 1) (hp : ∀ x, x ≠ 0 → 0 < U x) (hu : RadialStrict U) :
    StrictAntiOn (ray e U) (Ioi 0) ∧ Secant.Decreasing (ray e U) := by
  have hr (r : ℝ) (h : 0 < r) : ‖r • e‖ = r := by simp [norm_smul, he, abs_of_pos h]
  have hn (r : ℝ) (h : 0 < r) : r • e ≠ 0 := norm_pos_iff.mp ((hr r h).symm ▸ h)
  have hd : StrictAntiOn (ray e U) (Ioi 0) := by
    intro r h s k hrs
    exact hu.2 _ _ (hn r h) (by rwa [hr r h, hr s k])
  exact ⟨hd, fun r h => hp _ (hn r h), hd.antitoneOn⟩

end Planes


/-! ## Strong endpoint and continuous representatives on the log line -/

section Endpoint

variable {K f u v : ℝ → ℝ}

/-- Translation continuity in the integral norm, even for a singular kernel. -/
theorem translate_kernel (hi : Integrable K) :
    Tendsto (fun h => ∫ z, ‖K (z+h) - K z‖) (𝓝 0) (𝓝 0) := by
  let T (h : ℝ) : C(ℝ, ℝ) := ⟨fun z => z+h, by fun_prop⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun p : ℝ × ℝ => p.2 + p.1)
    fun_prop)
  have hm (h : ℝ) : MeasurePreserving (T h) volume volume := measurePreserving_add_right _ _
  let k := (memLp_one_iff_integrable.mpr hi).toLp K
  let k' (h : ℝ) := Lp.compMeasurePreserving (T h) (hm h) k
  have hc : Continuous k' := (continuous_const (y := k)).compMeasurePreservingLp ht hm (by simp)
  have hv (h : ℝ) : ⇑(k' h) =ᵐ[volume] fun z => K (z+h) :=
    (Lp.coeFn_compMeasurePreserving k (hm h)).trans
      ((hm h).quasiMeasurePreserving.ae_eq_comp (memLp_one_iff_integrable.mpr hi).coeFn_toLp)
  have hlim : Tendsto (fun h => dist (k' h) (k' 0)) (𝓝 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).dist (tendsto_const_nhds (x := k' 0))
  apply hlim.congr'
  refine .of_forall fun h => ?_
  dsimp only
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hv h, hv 0] with z hz hz'
  simp [hz, hz', dist_eq_norm]

/-- Integral operator in the lag convention of §2. -/
def lag (K f : ℝ → ℝ) (t : ℝ) := ∫ s, K (t-s) * f s

private lemma bound_top (hf : MemLp f ∞ volume) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ y, ‖f y‖ ≤ c := by
  have h := hf.2
  rw [eLpNorm_exponent_top] at h
  obtain ⟨c,hc⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp h
  exact ⟨c, c.property, hc.mono fun _ hy => hy⟩

private lemma lag_int (hi : Integrable K) (hf : MemLp f ∞ volume) (t : ℝ) :
    Integrable (fun s => K (t-s) * f s) := by
  obtain ⟨c,_,hb⟩ := bound_top hf
  refine ((hi.comp_sub_left t).norm.mul_const c).mono'
    ((hi.comp_sub_left t).1.mul hf.1) ?_
  filter_upwards [hb] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem uniform_lag (hi : Integrable K) (hf : MemLp f ∞ volume) :
    UniformContinuous (lag K f) := by
  obtain ⟨c,hc,hb⟩ := bound_top hf
  have ht : Tendsto (fun h => (∫ z, ‖K (z+h) - K z‖) * c) (𝓝 0) (𝓝 0) := by
    simpa using (translate_kernel hi).mul_const c
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  have h : (∫ z, ‖K (z+(x-y)) - K z‖) * c < ε :=
    hball (show x-y ∈ ball 0 δ by simpa [mem_ball, dist_eq_norm] using hxy)
  refine lt_of_le_of_lt ?_ h
  rw [dist_eq_norm, lag, lag, ← integral_sub (lag_int hi hf x) (lag_int hi hf y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_sub_left_eq_self (fun z => ‖K (z+(x-y)) - K z‖) volume y,
    ← integral_mul_const]
  simp_rw [show ∀ s : ℝ, y - s + (x-y) = x-s from fun s => by ring]
  refine integral_mono_ae ((lag_int hi hf x).sub (lag_int hi hf y)).norm
    (((hi.comp_sub_left x).sub (hi.comp_sub_left y)).norm.mul_const c) ?_
  filter_upwards [hb] with s hs
  simp only [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- For any uniformly continuous profile, finite positive-power energy rules out
a sequence of fixed-height peaks escaping every compact set. -/
theorem vanishing_of_uniform_energy {p : ℝ} (hp : 0 < p) (hc : UniformContinuous u)
    (hi : Integrable (fun t => ‖u t‖ ^ p)) :
    Tendsto u (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuous_iff.mp hc (ε/2) (half_pos hε)
  let g := fun y => ‖u y‖ ^ p
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have ht : Tendsto (fun x => ∫ y in ball x r, g y) (cocompact ℝ) (𝓝 0) := by
    have lim := tendsto_integral_filter_of_dominated_convergence
      (l := cocompact ℝ) (μ := volume) (F := fun x => (ball x r).indicator g)
      (f := fun _ => (0:ℝ)) (fun y => ‖g y‖)
      (.of_forall fun x => hi.1.indicator measurableSet_ball)
      (.of_forall fun x => .of_forall fun y => norm_indicator_le_norm_self _ _)
      hi.norm (.of_forall fun y => tendsto_const_nhds.congr' (by
        filter_upwards [(isCompact_closedBall y r).compl_mem_cocompact] with x hx
        have hy : y ∉ ball x r := fun h =>
          hx (mem_closedBall.mpr ((dist_comm x y).trans_le (mem_ball.mp h).le))
        exact (indicator_of_notMem hy _).symm))
    simpa only [integral_indicator measurableSet_ball, integral_zero] using lim
  have hpos : 0 < (2*r) * (ε/2)^p := by positivity
  filter_upwards [ht.eventually (Iio_mem_nhds hpos)] with x hx
  rw [dist_zero_right]
  by_contra! h
  have hb : (∫ _ : ℝ in ball x r, (ε/2)^p) ≤ ∫ y in ball x r, g y := by
    apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
      measurableSet_ball
    intro y hy
    have hdist := hd (mem_ball.mp hy)
    have hnorm := norm_sub_norm_le (u x) (u y)
    rw [dist_comm, dist_eq_norm] at hdist
    exact rpow_le_rpow (half_pos hε).le (show ε/2 ≤ ‖u y‖ by linarith) hp.le
  rw [setIntegral_const, measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal
    (by positivity), smul_eq_mul] at hb
  exact (not_lt_of_ge hb) hx


/-- Input to the bootstrap from the kernel estimate of track 05. The endpoint
`r=0` means infinity, not exponent zero. -/
def recip (r : ℝ) := (ENNReal.ofReal r)⁻¹

def YoungRange {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (T : (ι → ℝ) → ι → ℝ) (d : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ g, MemLp g (recip r) μ →
    MemLp (T g) (recip (max (r-d) 0)) μ

private lemma power_mem {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {u : ι → ℝ}
    {p r : ℝ} (hp : 0 ≤ p) (hu : ∀ x, 0 ≤ u x) (h : MemLp u (recip r) μ) :
    MemLp (fun x => u x ^ p) (recip (p*r)) μ := by
  have hv := h.norm_rpow_div (ENNReal.ofReal p)
  simp_rw [Real.norm_of_nonneg (hu _), ENNReal.toReal_ofReal hp] at hv
  rw [recip, ENNReal.ofReal_mul hp, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top)]
  simpa only [recip, div_eq_mul_inv, mul_comm] using hv

private lemma recip_init {p : ℝ} (hp : 0 < p) :
    recip (1/(p+1)) = ENNReal.ofReal (p+1) := by
  unfold recip
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]

/-- Applies on the full cylinder before taking a radial representative. The only
operator assumptions are the two Young bounds, independent of the solution. -/
theorem weighted_bounded {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {K L : (ι → ℝ) → ι → ℝ} {u v : ι → ℝ}
    {P Q δ d : ℝ} (hp : 0 < P) (hq : 0 < Q) (hδ : 0 ≤ δ) (hd : δ < d)
    (hs : Q * (1/(Q+1)) = 1/(P+1) + δ) (ht : P * (1/(P+1)) = 1/(Q+1) + δ)
    (hk : YoungRange μ K d) (hl : YoungRange μ L d)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (eu : MemLp u (ENNReal.ofReal (P+1)) μ) (ev : MemLp v (ENNReal.ofReal (Q+1)) μ)
    (h1 : u =ᵐ[μ] K (fun x => v x ^ Q)) (h2 : v =ᵐ[μ] L (fun x => u x ^ P)) :
    MemLp u ∞ μ ∧ MemLp v ∞ μ := by
  have bound {p r : ℝ} (hp : 0 < p) (hr : r ≤ 1/(p+1)) : p*r < 1 := by
    refine (mul_le_mul_of_nonneg_left hr hp.le).trans_lt ?_
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have out := bootstrap (fun r => MemLp u (recip r) μ) (fun s => MemLp v (recip s) μ)
    hp.le hq.le (by positivity) (by positivity) hδ hd hs ht
    ⟨by rwa [recip_init hp], by rwa [recip_init hq]⟩
    (fun r s hr hra hss hsb hru hsv =>
      ⟨(hk _ (mul_nonneg hq.le hss) (bound hq hsb) _ (power_mem hq.le hv hsv)).ae_eq h1.symm,
       (hl _ (mul_nonneg hp.le hr) (bound hp hra) _ (power_mem hp.le hu hru)).ae_eq h2.symm⟩)
  simpa [recip] using out

private lemma profile_C0 {p : ℝ} (hp : 0 < p) (hc : UniformContinuous u)
    (he : MemLp u (ENNReal.ofReal (p+1)) volume) :
    ∃ w : ZeroAtInftyContinuousMap ℝ ℝ, ⇑w = u := by
  have hpos : 0 < p+1 := by positivity
  have hi := he.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hpos.le] at hi
  exact ⟨⟨⟨u,hc.continuous⟩, vanishing_of_uniform_energy hpos hc hi⟩,rfl⟩

theorem weighted_C0 {P Q δ d : ℝ} {L : ℝ → ℝ}
    (hp : 0 < P) (hq : 0 < Q) (hδ : 0 ≤ δ) (hd : δ < d)
    (hs : Q * (1/(Q+1)) = 1/(P+1) + δ) (ht : P * (1/(P+1)) = 1/(Q+1) + δ)
    (ik : Integrable K) (il : Integrable L)
    (hk : YoungRange volume (lag K) d) (hl : YoungRange volume (lag L) d)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (eu : MemLp u (ENNReal.ofReal (P+1)) volume) (ev : MemLp v (ENNReal.ofReal (Q+1)) volume)
    (h1 : u = lag K (fun x => v x ^ Q)) (h2 : v = lag L (fun x => u x ^ P)) :
    (MemLp u ∞ volume ∧ MemLp v ∞ volume) ∧ UniformContinuous u ∧ UniformContinuous v ∧
      ∃ w z : ZeroAtInftyContinuousMap ℝ ℝ, ⇑w = u ∧ ⇑z = v := by
  have hb := weighted_bounded hp hq hδ hd hs ht hk hl hu hv eu ev
    (EventuallyEq.of_eq h1) (EventuallyEq.of_eq h2)
  have hc : UniformContinuous u := by
    rw [h1]
    apply uniform_lag ik
    simpa [recip] using power_mem (r := 0) hq.le hv (by simpa [recip] using hb.2)
  have hc' : UniformContinuous v := by
    rw [h2]
    apply uniform_lag il
    simpa [recip] using power_mem (r := 0) hp.le hu (by simpa [recip] using hb.1)
  obtain ⟨w,hw⟩ := profile_C0 hp hc eu
  obtain ⟨z,hz⟩ := profile_C0 hq hc' ev
  exact ⟨hb,hc,hc',w,z,hw,hz⟩

end Endpoint



/-! ## Differentiating through an integrable pole

We use a small/large lag decomposition. On the small part one can absorb the
relative increments directly. For a Lipschitz source the exceptional set of its
derivative translates to a null set at *each* evaluation point. This allows
differentiation through the singular part with an L¹ majorant, even for α ≤ 1.
-/

section Smooth
variable {K J G f u v : ℝ → ℝ} {p q A B c : ℝ}

private lemma lag_swap (K f : ℝ → ℝ) (t : ℝ) :
    lag K f t = ∫ z, K z * f (t-z) := by
  unfold lag
  rw [← integral_sub_left_eq_self (fun z => K z * f (t-z)) volume t]
  simp only [sub_sub_cancel]

private lemma lag_swap_int (hi : Integrable K) (hf : MemLp f ∞ volume) (t : ℝ) :
    Integrable (fun z => K z * f (t-z)) := by
  simpa only [sub_sub_cancel] using (lag_int hi hf t).comp_sub_left t

/-- The kernel may have an arbitrary L¹ singularity. The derivative of the
convolution is a continuous representative defined by the integral at every t. -/
theorem lag_C1 {L : ℝ≥0} (hi : Integrable K) (hf : MemLp f ∞ volume)
    (hl : LipschitzWith L f) :
    ContDiff ℝ 1 (lag K f) ∧ deriv (lag K f) = lag K (deriv f) := by
  have hd : MemLp (deriv f) ∞ volume := memLp_top_of_bound
    (measurable_deriv f).aestronglyMeasurable L
    (.of_forall fun _ => norm_deriv_le_of_lipschitz hl)
  have diff (t : ℝ) : HasDerivAt (lag K f) (lag K (deriv f) t) t := by
    rw [show lag K f = fun x => ∫ z, K z * f (x-z) from funext (lag_swap K f),
      lag_swap K (deriv f)]
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun x z => K z * f (x-z))
      (bound := fun z => ‖K z‖ * L) (F' := fun z => K z * deriv f (t-z))
      (s := univ) univ_mem (.of_forall fun x => (lag_swap_int hi hf x).1)
      (lag_swap_int hi hf t) (lag_swap_int hi hd t).1 ?_ (hi.norm.mul_const _) ?_).2
    · refine .of_forall fun z => lipschitzOnWith_iff_dist_le_mul.mpr ?_
      intro a _ b _
      have h := hl.dist_le_mul (a-z) (b-z)
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Real.coe_nnabs,
        abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    · filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
        hl.ae_differentiableAt_real] with z hz
      change DifferentiableAt ℝ f (t-z) at hz
      simpa using (hz.hasDerivAt.comp t ((hasDerivAt_id' t).sub_const z)).const_mul (K z)
  have eq := funext fun t => (diff t).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (diff t).differentiableAt, ?_⟩, eq⟩
  rw [eq]
  exact (uniform_lag hi hd).continuous

/-- A one-sided relative modulus controls both signs since the pair is ordered. -/
def Modulus (u : ℝ → ℝ) (r d : ℝ) : Prop :=
  ∀ x y : ℝ, dist x y ≤ r → u x - u y ≤ d * u x

private lemma modulus_power (h : ∀ x, 0 < u x) (hp : 0 < p)
    {r d : ℝ} (hd : 0 ≤ d) (hu : Modulus u r d) :
    Modulus (fun t => u t ^ p) r (max 1 p * d) := by
  intro x y hxy
  have hx := h x
  have hv : max (1-u y/u x) 0 ≤ d := by
    refine max_le ?_ hd
    rw [sub_le_comm, le_div_iff₀ hx]
    linarith [hu x y hxy]
  have hh := power_cost hx (h y) zero_le_one (le_refl (1:ℝ)) hp
  simp only [one_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (rpow_pos_of_pos hx p).le)
    (zero_le_one.trans (le_max_left (1:ℝ) p))).trans (le_of_eq (by ring)))

private lemma modulus_lag (hi : Integrable K) (hk : ∀ z, 0 ≤ K z)
    (hf : MemLp f ∞ volume) {r d : ℝ} (hm : Modulus f r d) :
    Modulus (lag K f) r d := by
  intro x y h
  rw [lag_swap, lag_swap, ← integral_sub (lag_swap_int hi hf x) (lag_swap_int hi hf y),
    ← integral_const_mul]
  apply integral_mono ((lag_swap_int hi hf x).sub (lag_swap_int hi hf y))
    ((lag_swap_int hi hf x).const_mul _)
  intro z
  simp only [Pi.sub_apply, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left (hm (x-z) (y-z) (by simpa using h))
    (hk z)).trans (le_of_eq (by ring))


/-- A row of the two equations improves a bounded relative increment by a
factor of two up to the Lipschitz cost of its separated part. -/
def Improves (u v : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ r, 0 ≤ r → r ≤ 1 → ∀ d, 0 ≤ d → Modulus v r d → Modulus u r (A*r + d/2)

def RelativeLip (u : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ x y : ℝ, u x - u y ≤ c * dist x y * u x

private lemma rel_of_improves (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (huv : Improves u v A) (hvu : Improves v u B) :
    RelativeLip u (2 * (A+B) + 1) := by
  intro x y
  let r := dist x y
  have hr : 0 ≤ r := dist_nonneg
  rcases le_total r 1 with h|h
  · let d (j : ℕ) := 2*(A+B)*r + (1/2:ℝ)^j
    have hd (j : ℕ) : 0 ≤ d j := by unfold d; positivity
    have hi (j : ℕ) : Modulus u r (d j) ∧ Modulus v r (d j) := by
      induction j with
      | zero =>
        have h1 : 1 ≤ d 0 := by simpa [d] using (show 0 ≤ 2*(A+B)*r by positivity)
        exact ⟨fun a b _ => (sub_le_self _ (hu b).le).trans (le_mul_of_one_le_left (hu a).le h1),
          fun a b _ => (sub_le_self _ (hv b).le).trans (le_mul_of_one_le_left (hv a).le h1)⟩
      | succ j ih =>
        constructor
        · intro a b hab
          refine (huv r hr h _ (hd j) ih.2 a b hab).trans (mul_le_mul_of_nonneg_right ?_ (hu a).le)
          unfold d
          rw [pow_succ]
          linarith [mul_nonneg hb hr]
        · intro a b hab
          refine (hvu r hr h _ (hd j) ih.1 a b hab).trans (mul_le_mul_of_nonneg_right ?_ (hv a).le)
          unfold d
          rw [pow_succ]
          linarith [mul_nonneg ha hr]
    have ht : Tendsto d atTop (𝓝 (2*(A+B)*r)) := by
      simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_add (2*(A+B)*r)
    refine (ge_of_tendsto (ht.mul_const (u x)) (.of_forall fun j => (hi j).1 x y le_rfl)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr) (hu x).le
  · exact (sub_le_self _ (hu y).le).trans (le_mul_of_one_le_left (hu x).le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h))

private lemma rel_power (hu : ∀ x, 0 < u x) (hp : 0 < p) (hc : 0 ≤ c)
    (hr : RelativeLip u c) : RelativeLip (fun x => u x ^ p) (max 1 p * c) := by
  intro x y
  have hm : Modulus u (dist x y) (c * dist x y) := fun a b h =>
    (hr a b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) (hu a).le)
  rw [mul_assoc (max 1 p) c]
  exact modulus_power hu hp (by positivity) hm x y le_rfl

private lemma rel_lipschitz (hc : 0 ≤ c) (hl : RelativeLip f c)
    (hbound : ∀ x, f x ≤ B) : LipschitzWith (c * B).toNNReal f := by
  refine LipschitzWith.of_le_add_mul' _ fun x y => ?_
  have h := (hl x y).trans (mul_le_mul_of_nonneg_left (hbound x) (by positivity))
  linarith

/-- A relative increment bound gives an integrable derivative, even at an
outward end where a fractional power itself is not Lipschitz near zero. -/
theorem integrable_source_deriv (hf : ∀ x, 0 < f x) (hi : Integrable f)
    (ht : Continuous f) (hc : 0 ≤ c) (hl : RelativeLip f c) :
    Integrable (deriv f) := by
  refine (hi.const_mul (2*c)).mono' (measurable_deriv f).aestronglyMeasurable ?_
  refine .of_forall fun x => norm_deriv_le_of_lip' (by have := hf x; positivity) ?_
  filter_upwards [(ht.tendsto x).eventually (Iio_mem_nhds (show f x < 2*f x by
    linarith [hf x]))] with y hy
  rw [Real.norm_eq_abs, abs_le, ← dist_eq_norm]
  have h1 := hl x y
  rw [dist_comm] at h1
  have h2 := (hl y x).trans (mul_le_mul_of_nonneg_left
    (show f y ≤ 2*f x from le_of_lt hy) (by positivity))
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hc (dist_nonneg (x := y) (y := x))) (hf x).le]
  · linarith


/-- Kernel hypotheses only concern its mass and values at nonzero lags. -/
def Separated (G : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ z, a ≤ |z| →
    DifferentiableAt ℝ G z ∧ G z ≤ C ∧ ‖deriv G z‖ ≤ C * G z

/-- Cut away the singularity. The derivative of the large-lag kernel is paid
for by the original positive kernel, including on the transition annulus. -/
private lemma cut_kernel (hn : ∀ z, 0 ≤ G z) (hs : Separated G)
    (φ : ContDiffBump (0 : ℝ)) :
    let J := fun z => (1-φ z) * G z
    ∃ C : ℝ, 0 ≤ C ∧ MemLp J ∞ volume ∧ (∃ L, LipschitzWith L J) ∧
      ∀ z, ‖deriv J z‖ ≤ C * G z := by
  intro J
  obtain ⟨C,hC,he⟩ := hs _ φ.rIn_pos
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport hφ one_ne_zero
  have claim (z : ℝ) : DifferentiableAt ℝ J z ∧ ‖J z‖ ≤ C ∧
      ‖deriv J z‖ ≤ (D+C) * G z ∧ ‖deriv J z‖ ≤ (D+C) * C := by
    rcases lt_or_ge |z| φ.rIn with h|h
    · have hz : J =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [φ.eventuallyEq_one_of_mem_ball
          (show z ∈ ball 0 φ.rIn by simpa using h)] with x hx
        simp [J, show φ x = 1 from hx]
      have hd := (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hz
      exact ⟨hd.differentiableAt, by rw [hz.eq_of_nhds, norm_zero]; exact hC,
        by rw [hd.deriv, norm_zero]; exact mul_nonneg (by positivity) (hn z),
        by rw [hd.deriv, norm_zero]; positivity⟩
    · obtain ⟨hd,hg,hg'⟩ := he z h
      have hm := (hφ.differentiable one_ne_zero z).hasDerivAt
      have hj := (hm.const_sub 1).mul hd.hasDerivAt
      have h1 : 0 ≤ 1 - φ z := sub_nonneg.mpr φ.le_one
      have h2 : 1 - φ z ≤ 1 := sub_le_self _ φ.nonneg
      have bound : ‖deriv J z‖ ≤ (D+C) * G z := by
        change ‖deriv ((fun w => 1-φ w) * G) z‖ ≤ _
        rw [hj.deriv]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (hn z),
          Real.norm_of_nonneg h1, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hD) (hn z))
          ((mul_le_of_le_one_left (norm_nonneg _) h2).trans hg')
      refine ⟨hj.differentiableAt, ?_, bound,
        bound.trans (mul_le_mul_of_nonneg_left hg (by positivity))⟩
      rw [Real.norm_of_nonneg (show 0 ≤ J z from mul_nonneg h1 (hn z))]
      exact (mul_le_of_le_one_left (hn z) h2).trans hg
  have hd : Differentiable ℝ J := fun z => (claim z).1
  refine ⟨D+C, by positivity, memLp_top_of_bound hd.continuous.aestronglyMeasurable C
    (.of_forall fun z => (claim z).2.1), ⟨⟨(D+C)*C,by positivity⟩, ?_⟩,
    fun z => (claim z).2.2.1⟩
  exact lipschitzWith_of_nnnorm_deriv_le hd fun z =>
    NNReal.coe_le_coe.mp (claim z).2.2.2

private lemma lag_comm (G f : ℝ → ℝ) : lag G f = lag f G := by
  funext t
  rw [lag_swap]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

private lemma far_increment (hG : Integrable G)
    (hf : Integrable f) (hf' : MemLp f ∞ volume) (hfp : ∀ t, 0 ≤ f t)
    (hj : MemLp J ∞ volume) {L : ℝ≥0} (hl : LipschitzWith L J)
    (hc : 0 ≤ c) (hd : ∀ z, ‖deriv J z‖ ≤ c * G z)
    (hu : u = lag G f) (hwin : ∀ x y, dist x y ≤ 1 → u y ≤ A*u x)
    (x y : ℝ) (hxy : dist x y ≤ 1) :
    lag J f x - lag J f y ≤ (c*A) * dist x y * u x := by
  obtain ⟨h1,h2⟩ := lag_C1 hf hj hl
  have h3 : ∀ z, ‖deriv (lag f J) z‖ ≤ c * u z := by
    intro z
    rw [h2, lag_comm f, hu, lag, lag, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmem : MemLp (deriv J) ∞ volume := memLp_top_of_bound
      (measurable_deriv J).aestronglyMeasurable L
      (.of_forall fun _ => norm_deriv_le_of_lipschitz hl)
    refine integral_mono ?_ ((lag_int hG hf' z).const_mul _) ?_
    · have hdi := lag_swap_int hf hmem z
      simp_rw [mul_comm (f _)] at hdi
      exact hdi.norm
    · intro w
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (hfp w), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd _) (hfp w)
  have hy : y ∈ closedBall x 1 := mem_closedBall.mpr ((dist_comm _ _).trans_le hxy)
  have hdiff := (convex_closedBall x (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h1.differentiable one_ne_zero z)
    (fun z hz => (h3 z).trans (mul_le_mul_of_nonneg_left
      (hwin x z ((dist_comm _ _).trans_le (mem_closedBall.mp hz))) hc))
    (mem_closedBall_self zero_le_one) hy
  rw [norm_sub_rev, ← dist_eq_norm y x, dist_comm y x] at hdiff
  rw [lag_comm J f]
  exact (le_abs_self _).trans (hdiff.trans (le_of_eq (by ring)))

private lemma small_radius (hG : Integrable G) (c : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∫ z in ball (0:ℝ) r, G z) * c ≤ 1/2 := by
  have ht : Tendsto (volume ∘ fun r => ball (0:ℝ) r) (𝓝[>] 0) (𝓝 0) := by
    simp only [Function.comp_def, Real.volume_ball]
    have h : Continuous (fun x : ℝ => ENNReal.ofReal (2*x)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hv : Tendsto (fun r => (∫ z in ball (0:ℝ) r, G z) * c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hG.tendsto_setIntegral_nhds_zero ht).mul_const c
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ 1 ∧ (∫ z in ball (0:ℝ) r, G z) * c ≤ 1/2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one),
      hv.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with r h h1 h2
    exact ⟨h,h1,h2⟩
  exact hh.exists


/-- Uniform unit-window comparison and the coefficient bound from (2.2), in
the orientation of one row of the system. -/
def Window (u f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ (∀ x y, dist x y ≤ 1 → u y ≤ A*u x) ∧ ∀ x, f x ≤ A*u x

private lemma near_small (hG : Integrable G) (hn : ∀ z, 0 ≤ G z) (hf : MemLp f ∞ volume)
    (hu : ∀ x, 0 < u x) (hA : 0 ≤ A) (hwin : ∀ x y, dist x y ≤ 1 → u y ≤ A*u x)
    (hcoef : ∀ x, f x ≤ A*u x) (φ : ContDiffBump (0:ℝ)) (hr : φ.rOut ≤ 1)
    (hsmall : (∫ z in ball (0:ℝ) φ.rOut, G z) * (max 1 q * A^2) ≤ 1/2)
    (hi : Integrable (fun z => φ z * G z)) (x : ℝ) :
    max 1 q * lag (fun z => φ z * G z) f x ≤ (1/2) * u x := by
  have hq := zero_le_one.trans (le_max_left (1:ℝ) q)
  rw [lag_swap, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0:ℝ) φ.rOut)
    (fun z hz => by rw [φ.zero_of_le_dist (le_of_not_gt (fun h => hz (mem_ball.mpr h))),
      zero_mul, zero_mul])]
  have h : (∫ z in ball (0:ℝ) φ.rOut, φ z * G z * f (x-z)) ≤
      (∫ z in ball (0:ℝ) φ.rOut, G z) * (A^2 * u x) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (lag_swap_int hi hf x).integrableOn
      (hG.integrableOn.mul_const _) measurableSet_ball ?_
    intro z hz
    have hs : dist x (x-z) ≤ 1 := by
      rw [dist_eq_norm, sub_sub_cancel]
      simpa using (mem_ball.mp hz).le.trans hr
    have h1 : f (x-z) ≤ A^2 * u x :=
      (hcoef _).trans ((mul_le_mul_of_nonneg_left (hwin _ _ hs) hA).trans (le_of_eq (by ring)))
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg φ.nonneg (hn z)) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hn z) φ.le_one)
        (mul_nonneg (sq_nonneg _) (hu x).le))
  refine (mul_le_mul_of_nonneg_left h hq).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hsmall (hu x).le)

private lemma improve_row (hG : Integrable G) (hn : ∀ z, 0 ≤ G z) (hs : Separated G)
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x) (hq : 0 < q)
    (hf : Integrable (fun t => v t ^ q)) (hb : MemLp (fun t => v t ^ q) ∞ volume)
    (hwin : Window u (fun t => v t ^ q)) (heq : u = lag G (fun t => v t ^ q)) :
    ∃ A : ℝ, 0 ≤ A ∧ Improves u v A := by
  let f := fun t => v t ^ q
  obtain ⟨A,hA,hw,ha⟩ := hwin
  obtain ⟨r,hr,h1,hsmall⟩ := small_radius hG (max 1 q * A^2)
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let K := fun z => φ z * G z
  let J := fun z => (1-φ z) * G z
  have hi : Integrable K := hG.bdd_mul φ.continuous.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one)
  have hj : Integrable J := hG.bdd_mul
    (continuous_const.sub φ.continuous).aestronglyMeasurable
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr φ.le_one)]
      exact sub_le_self _ φ.nonneg)
  obtain ⟨c,hc,hj',⟨L,hL⟩,hd⟩ := cut_kernel hn hs φ
  have eq (x : ℝ) : u x = lag K f x + lag J f x := by
    rw [heq, lag, lag, lag, ← integral_add (lag_int hi hb x) (lag_int hj hb x)]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only [J,K,f]
    ring
  refine ⟨c*A,mul_nonneg hc hA,?_⟩
  intro a ha0 ha1 d hd0 hm x y hxy
  have hnear := modulus_lag hi (fun z => mul_nonneg φ.nonneg (hn z)) hb
    (modulus_power hv hq hd0 hm) x y hxy
  have hpay := mul_le_mul_of_nonneg_left (near_small hG hn hb hu hA hw ha φ h1 hsmall hi x) hd0
  have hfar := far_increment hG hf hb (fun t => (rpow_pos_of_pos (hv t) q).le)
    hj' hL hc hd heq hw x y (hxy.trans ha1)
  have hdist := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hA)) (hu x).le
  change lag K f x - lag K f y ≤ max 1 q * d * lag K f x at hnear
  change d * (max 1 q * lag K f x) ≤ d * (1/2 * u x) at hpay
  change lag J f x - lag J f y ≤ c*A*dist x y*u x at hfar
  linarith only [hnear,hpay,hfar,hdist,eq x,eq y]


/-- Absolute bounds from the two coefficient inequalities, with no assumed
boundedness or auxiliary C⁰ estimates. -/
theorem coupled_bound (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hq : 0 < q) (hpq : 1 < p*q)
    (hw : Window u (fun t => v t ^ q)) (hw' : Window v (fun t => u t ^ p)) :
    ∃ C : ℝ, ∀ x, u x ≤ C := by
  obtain ⟨a,ha,_,h1⟩ := hw
  obtain ⟨b,hb,_,h2⟩ := hw'
  refine ⟨(b^q*a)^((p*q-1)⁻¹), fun x => ?_⟩
  have hx := hu x
  have hy := hv x
  rw [le_rpow_inv_iff_of_pos hx.le (by positivity) (sub_pos.mpr hpq),
    rpow_sub_one hx.ne', div_le_iff₀ hx, rpow_mul hx.le]
  refine (rpow_le_rpow (rpow_pos_of_pos hx p).le (h2 x) hq.le).trans ?_
  rw [mul_rpow hb hy.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 x) (rpow_nonneg hb _)

private lemma bounded_source (hu : ∀ x, 0 < u x) (hp : 0 < p)
    (hi : Integrable (fun t => u t ^ p)) (hb : ∃ C : ℝ, ∀ t, u t ≤ C) :
    MemLp (fun t => u t ^ p) ∞ volume ∧ ∃ C : ℝ, ∀ t, u t ^ p ≤ C := by
  obtain ⟨c,hc⟩ := hb
  have h (t : ℝ) := rpow_le_rpow (hu t).le (hc t) hp.le
  exact ⟨memLp_top_of_bound hi.1 _ (.of_forall fun t => by
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (hu t) p).le]; exact h t), c^p, h⟩

/-- Regularity at all orders of the pole. Only the two undifferentiated source
integrals (from the tails), unit-window comparisons and separated kernel bounds
are used. In particular no Hölder or derivative assumptions are placed on u,v. -/
theorem regularity (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p*q)
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (hK : Integrable K) (hKp : ∀ z, 0 ≤ K z) (hKs : Separated K)
    (hG : Integrable G) (hGp : ∀ z, 0 ≤ G z) (hGs : Separated G)
    (hi : Integrable (fun t => u t ^ p)) (hj : Integrable (fun t => v t ^ q))
    (hw : Window u (fun t => v t ^ q)) (hw' : Window v (fun t => u t ^ p))
    (he : u = lag K (fun t => v t ^ q)) (he' : v = lag G (fun t => u t ^ p)) :
    ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v ∧
      Integrable (deriv (fun t => u t ^ p)) ∧ Integrable (deriv (fun t => v t ^ q)) := by
  obtain ⟨iu,cu,bu⟩ := bounded_source hu hp hi (coupled_bound hu hv hq hpq hw hw')
  obtain ⟨iv,cv,bv⟩ := bounded_source hv hq hj
    (coupled_bound hv hu hp (by rwa [mul_comm]) hw' hw)
  obtain ⟨a,ha,hab⟩ := improve_row hK hKp hKs hu hv hq hj iv hw he
  obtain ⟨b,hb,hba⟩ := improve_row hG hGp hGs hv hu hp hi iu hw' he'
  have ru := rel_power hu hp (by positivity) (rel_of_improves hu hv ha hb hab hba)
  have rv := rel_power hv hq (by positivity) (rel_of_improves hv hu hb ha hba hab)
  have lu := rel_lipschitz (by positivity) ru bu
  have lv := rel_lipschitz (by positivity) rv bv
  refine ⟨he.symm ▸ (lag_C1 hK iv lv).1, he'.symm ▸ (lag_C1 hG iu lu).1, ?_, ?_⟩
  · exact integrable_source_deriv (fun t => rpow_pos_of_pos (hu t) _) hi lu.continuous
      (by positivity) ru
  · exact integrable_source_deriv (fun t => rpow_pos_of_pos (hv t) _) hj lv.continuous
      (by positivity) rv

/-- Transport back from the log line to Euclidean space away from zero, with
the physical exponential weight removed. -/
theorem off_origin_C1 {a : ℝ} {U : Space n → ℝ} (hu : ContDiff ℝ 1 u)
    (he : ∀ x, x ≠ 0 → U x = ‖x‖ ^ (-a) * u (log ‖x‖)) :
    ContDiffOn ℝ 1 U {0}ᶜ := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hh : ContDiffAt ℝ 1 (fun y : Space n => log ‖y‖) x :=
    (contDiffAt_norm ℝ hx').log (norm_ne_zero_iff.mpr hx')
  have hc : ContDiffAt ℝ 1 (fun y => ‖y‖ ^ (-a) * u (log ‖y‖)) x :=
    (Scout3.contDiffAt_norm_rpow_of_ne (-a) hx').mul (hu.contDiffAt.comp x hh)
  refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [continuousAt_id.eventually_ne (show id x ≠ (0 : Space n) from hx')] with y hy
  exact he y hy

end Smooth



/-! ## Verifying the separated estimate for the actual spherical average -/

section Sphere
variable {l A B : ℝ} {e : Space n}

private abbrev UnitDirections (n : ℕ) := sphere (0 : Space n) 1

/-- Unnormalized angular average at a radius ratio. At ratio one its totalized
value is immaterial for integration on the log line. -/
def angularMass (l : ℝ) (e : Space n) (r : ℝ) :=
  ∫ y : sphere (0 : Space n) 1, ‖e - r • (y : Space n)‖ ^ (-l)
    ∂(volume : Measure (Space n)).toSphere

private lemma direction_norm (y : UnitDirections n) : ‖(y : Space n)‖ = 1 := by
  simp [UnitDirections]

private lemma direction_gap (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (y : UnitDirections n) :
    1-r ≤ ‖e-r • (y : Space n)‖ := by
  simpa [he, norm_smul, direction_norm, abs_of_pos hr] using
    norm_sub_norm_le e (r • (y : Space n))

private lemma angular_bound (he : ‖e‖ = 1) (hl : 0 < l) {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ b → DifferentiableAt ℝ (angularMass l e) r ∧
      angularMass l e r ≤ C ∧ ‖deriv (angularMass l e) r‖ ≤ C * angularMass l e r := by
  obtain ⟨d,hd,h1⟩ := exists_between hb
  let σ := (volume : Measure (Space n)).toSphere
  let F (t : ℝ) (y : UnitDirections n) := ‖e - t • (y : Space n)‖ ^ (-l)
  let F' (t : ℝ) (y : UnitDirections n) :=
    fderiv ℝ (fun v : Space n => ‖v‖ ^ (-l)) (e-t • (y : Space n)) (-(y : Space n))
  let a := 1-d
  have ha : 0 < a := sub_pos.mpr h1
  let C := a ^ (-l)
  have hC : 0 ≤ C := (rpow_pos_of_pos ha _).le
  have hc : 0 ≤ l/a := by positivity
  have hm (t : ℝ) : Measurable (F t) := by unfold F; fun_prop
  have haux (t : ℝ) (ht : t ∈ Ioo 0 d) (y : UnitDirections n) :
      HasDerivAt (fun s => F s y) (F' t y) t ∧ F t y ≤ C ∧
        ‖F' t y‖ ≤ l/a * F t y := by
    have hg : a ≤ ‖e-t • (y : Space n)‖ :=
      (sub_le_sub_left ht.2.le _).trans (direction_gap he ht.1 y)
    have hn := ha.trans_le hg
    have hne := norm_pos_iff.mp hn
    have hi := (Scout3.hasFDerivAt_norm_rpow_of_ne (-l) hne).differentiableAt.hasFDerivAt
    refine ⟨?_,rpow_le_rpow_of_nonpos ha hg (neg_nonpos.mpr hl.le),?_⟩
    · have hy := ((hasDerivAt_id' t).smul_const (y : Space n)).const_sub e
      rw [one_smul] at hy
      exact hi.comp_hasDerivAt_of_eq t hy rfl
    · unfold F' F
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Scout3.norm_fderiv_norm_rpow_of_ne (-l) hne, norm_neg, direction_norm, mul_one,
        abs_neg, abs_of_pos hl, rpow_sub_one hn.ne']
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hl.le (rpow_pos_of_pos hn _).le) ha hg
  let mass := σ.real univ * C
  refine ⟨max mass (l/a),hc.trans (le_max_right _ _),fun r hr hrb => ?_⟩
  have hr' : r ∈ Ioo 0 d := ⟨hr,hrb.trans_lt hd⟩
  have hf (y : UnitDirections n) : 0 ≤ F r y := rpow_nonneg (norm_nonneg _) _
  have hi : Integrable (F r) σ := (integrable_const C).mono_nonneg
    (hm r).aestronglyMeasurable (.of_forall hf) (.of_forall fun y => (haux r hr' y).2.1)
  have hm' : Measurable (F' r) := by
    have h : Measurable (fun y : UnitDirections n =>
        fderiv ℝ (fun v : Space n => ‖v‖ ^ (-l)) (e-r • (y : Space n))) :=
      (measurable_fderiv ℝ _).comp (by fun_prop)
    have hc : Continuous (fun p : (Space n →L[ℝ] ℝ) × Space n => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (h.prodMk measurable_subtype_coe.neg)
  obtain ⟨hi',hd'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := σ) (F := F) (F' := F') (bound := fun _ => l/a*C) (isOpen_Ioo.mem_nhds hr')
    (.of_forall fun t => (hm t).aestronglyMeasurable) hi hm'.aestronglyMeasurable
    (.of_forall fun y t ht => (haux t ht y).2.2.trans
      (mul_le_mul_of_nonneg_left (haux t ht y).2.1 hc))
    (integrable_const _) (.of_forall fun y t ht => (haux t ht y).1)
  have hder : HasDerivAt (angularMass l e) (∫ y, F' r y ∂σ) r := hd'
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    have hle := integral_mono hi (integrable_const C) (fun y => (haux r hr' y).2.1)
    rw [integral_const, smul_eq_mul] at hle
    exact hle
  · rw [hder.deriv]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (show 0 ≤ angularMass l e r from integral_nonneg hf))
    change _ ≤ l/a * ∫ y, F r y ∂σ
    rw [← integral_const_mul]
    exact integral_mono hi'.norm (hi.const_mul _) (fun y => (haux r hr' y).2.2)


/-- The profile from §2 with the two exponential tilts. -/
def sphericalLag (l A B : ℝ) (e : Space n) (z : ℝ) :=
  exp (-B * max z 0 - A * max (-z) 0) * angularMass l e (exp (-|z|))

theorem sphericalLag_nonneg (l A B : ℝ) (e : Space n) (z : ℝ) :
    0 ≤ sphericalLag l A B e z :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)

private lemma tilted_bound {C a t b : ℝ} (_hc : 0 ≤ C) (ha : 0 < a) (ht : a ≤ t)
    (hb : 0 ≤ b)
    (h : ∀ r, 0 < r → r ≤ exp (-a) → DifferentiableAt ℝ (angularMass l e) r ∧
      angularMass l e r ≤ C ∧ ‖deriv (angularMass l e) r‖ ≤ C * angularMass l e r) :
    let F := fun s => exp (-b*s) * angularMass l e (exp (-s))
    DifferentiableAt ℝ F t ∧ F t ≤ C ∧ ‖deriv F t‖ ≤ (b+C) * F t := by
  intro F
  have hr := exp_pos (-t)
  have ht0 := ha.trans_le ht
  have hr1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hw : exp (-b*t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb) ht0.le)
  have hp : 0 ≤ angularMass l e (exp (-t)) :=
    integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  obtain ⟨hd,hg,hg'⟩ := h _ hr (exp_le_exp.mpr (neg_le_neg ht))
  have hd' := (((hasDerivAt_id' t).const_mul (-b)).exp).mul
    (hd.hasDerivAt.comp t (hasDerivAt_id' t).neg.exp)
  simp only [Pi.neg_apply] at hd'
  refine ⟨hd'.differentiableAt, (mul_le_of_le_one_left hp hw).trans hg, ?_⟩
  unfold F
  change ‖deriv ((fun s : ℝ => exp (-b*s)) * (angularMass l e ∘ fun s => exp (-s))) t‖ ≤ _
  rw [hd'.deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [Function.comp_apply, norm_mul, norm_neg, norm_one, mul_one, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg hb, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (exp_pos (-b*t)).le]
  have hs := (mul_le_of_le_one_right (norm_nonneg _) hr1).trans hg'
  linarith [mul_le_mul_of_nonneg_left hs (exp_pos (-b*t)).le]

/-- Absolute and relative derivative bounds at every positive distance from
the pole. The sphere measure is Mathlib's Haar disintegration in all dimensions. -/
theorem sphericalLag_separated (he : ‖e‖ = 1) (hl : 0 < l) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Separated (sphericalLag l A B e) := by
  intro a ha'
  obtain ⟨C,hc,h⟩ := angular_bound he hl (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha'))
  refine ⟨A+B+C,by positivity,fun t ht => ?_⟩
  have hp := sphericalLag_nonneg l A B e t
  rcases le_total 0 t with h0|h0
  · rw [abs_of_nonneg h0] at ht
    obtain ⟨hd,hg,hg'⟩ := tilted_bound hc ha' ht hb h
    have heq : sphericalLag l A B e =ᶠ[𝓝 t] fun s =>
        exp (-B*s) * angularMass l e (exp (-s)) := by
      filter_upwards [Ioi_mem_nhds (ha'.trans_le ht)] with s hs
      have hs' : 0 ≤ s := le_of_lt hs
      simp [sphericalLag, max_eq_left hs', max_eq_right (neg_nonpos.mpr hs'), abs_of_nonneg hs']
    refine ⟨hd.congr_of_eventuallyEq heq, heq.eq_of_nhds.trans_le
      (hg.trans (by linarith)), ?_⟩
    rw [heq.deriv_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show B+C ≤ A+B+C by linarith) hp)
    rw [heq.eq_of_nhds]
    exact hg'
  · rw [abs_of_nonpos h0] at ht
    obtain ⟨hd,hg,hg'⟩ := tilted_bound hc ha' ht ha h
    let F := fun s => exp (-A*s) * angularMass l e (exp (-s))
    have heq : sphericalLag l A B e =ᶠ[𝓝 t] F ∘ (fun s => -s) := by
      filter_upwards [Iio_mem_nhds (show t < 0 by linarith)] with s hs
      have hs' : s ≤ 0 := le_of_lt hs
      simp [sphericalLag, F, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs'), abs_of_nonpos hs']
    have hd' := hd.hasDerivAt.comp t (hasDerivAt_id' t).neg
    refine ⟨hd'.differentiableAt.congr_of_eventuallyEq heq, heq.eq_of_nhds.trans_le
      (hg.trans (by linarith)), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show A+C ≤ A+B+C by linarith) hp)
    rw [heq.deriv_eq, heq.eq_of_nhds]
    change ‖deriv (F ∘ fun s => -s) t‖ ≤ (A+C) * F (-t)
    have hder : HasDerivAt (F ∘ fun s => -s) (deriv F (-t) * -1) t := hd'
    rwa [hder.deriv, norm_mul, norm_neg, norm_one, mul_one]

end Sphere


section WindowBounds
variable {l a : ℝ} {u f F : ℝ → ℝ} {e : Space n}

/-- Direct interface between the common radial comparison and the small-lag
argument. The normalization of the source is exactly `cylinder_source`. -/
theorem window_of_comparison [NeZero n] (ha : 0 ≤ a) (hb : 0 ≤ l-a)
    (hl : 0 < l) (hn : l < n)
    (hf : ∀ r, 0 < r → 0 ≤ F r) (hdec : AntitoneOn F (Ioi 0)) (hfm : Measurable F)
    (he : ‖e‖ = 1) (hi : ∀ t : ℝ, Integrable (fun y => riesz l (exp t • e) y * F ‖y‖))
    (hu : ∀ x, 0 < u x) (hv : ∀ t, u t = exp (-a*t) * B l F e t)
    (hsrc : ∀ t, exp (-a*t) * R (surface n) n F t = surface n * f t) :
    Window u f := by
  have hc := cylinder_comparison hl hn hf hdec hfm he hi u hv
  have hω : 0 < surface n := by
    unfold surface
    exact mul_pos (hl.trans hn) (ENNReal.toReal_pos
      (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
  let C := ((2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l) * 2^l
  have hC : 0 ≤ C := by
    have := sub_pos.mpr hn
    unfold C
    positivity
  refine ⟨max (C*exp l) ((n:ℝ)*2^l/surface n),
    le_trans (mul_nonneg hC (exp_pos _).le) (le_max_left _ _), ?_, ?_⟩
  · intro x y h
    rw [Real.dist_eq] at h
    obtain ⟨hxy,hyx⟩ := abs_le.mp h
    have h1 : max (y-x) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have h2 : max (x-y) 0 ≤ 1 := max_le hyx zero_le_one
    have hh : (l-a)*max (y-x) 0 + a * max (x-y) 0 ≤ l := by
      linarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 ha]
    exact (hc y x).2.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) hC).trans (le_max_left _ _)) (hu _).le)
  · intro x
    have h := (hc x x).1
    rw [hsrc, mul_comm (surface n)] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hu _).le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    exact h

end WindowBounds


section EuclideanToLag
variable [NeZero n] {l a : ℝ} {F f : ℝ → ℝ} {e : Space n}

/-- Real-valued log-polar disintegration in the angular-first order, for a
nonradial integrand such as a pole displaced from the origin. -/
private lemma displaced_polar (H : Space n → ℝ) (hi : Integrable H) :
    (∫ y, H y) = ∫ s, exp ((n:ℝ)*s) *
      ∫ θ : sphere (0 : Space n) 1, H (exp s • (θ : Space n))
        ∂(volume : Measure (Space n)).toSphere := by
  let μ := (volume : Measure (Space n))
  let g := fun p : sphere (0 : Space n) 1 × Ioi (0:ℝ) =>
    H ((p.2 : ℝ) • (p.1 : Space n))
  let σ := μ.toSphere
  let ν := Measure.volumeIoiPow (n-1)
  let h (r : ℝ) := ∫ θ : sphere (0 : Space n) 1, H (r • (θ : Space n)) ∂σ
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hn] at hm
  have gcomp : g ∘ homeomorphUnitSphereProd (Space n) =
      fun x : ({(0 : Space n)}ᶜ : Set (Space n)) => H (x : Space n) := by
    funext x
    have hx : (x : Space n) ≠ 0 := x.2
    simp [g, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hg : Integrable g (σ.prod ν) := by
    rw [← hm.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hi' := hi.integrableOn (s := ({(0 : Space n)}ᶜ))
    rw [integrableOn_iff_comap_subtypeVal (by measurability)] at hi'
    rw [gcomp]
    exact hi'
  have heq : (∫ y, H y) = ∫ r : Ioi (0:ℝ), h r ∂ν := by
    calc
      _ = ∫ y : ({(0 : Space n)}ᶜ : Set (Space n)), H y ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
      _ = ∫ p, g p ∂σ.prod ν := by
        have eq := hm.integral_comp (Homeomorph.measurableEmbedding _) g
        exact (integral_congr_ae (EventuallyEq.of_eq gcomp.symm)).trans eq
      _ = _ := integral_prod_symm g hg
  have hd : (∫ y, H y) = ∫ r in Ioi (0:ℝ), r^(n-1)*h r := by
    rw [heq]
    simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^(n-1)) • h r)]
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (fun r => r^(n-1)*h r)
  rw [image_univ, range_exp, setIntegral_univ] at hh
  rw [hd, hh]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change |exp x| • (exp x^(n-1)*h (exp x)) = exp ((n:ℝ)*x) * h (exp x)
  rw [abs_of_pos (exp_pos x), smul_eq_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel
    NeZero.one_le, exp_nat_mul]

omit [NeZero n] in
private lemma scaled_chord (he : ‖e‖ = 1) (θ : UnitDirections n) (t s : ℝ) :
    ‖exp t • e - exp s • (θ : Space n)‖ =
      exp (max t s) * ‖e - exp (-|t-s|) • (θ : Space n)‖ := by
  rcases le_total s t with h|h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      show exp t * ‖e - exp (-(t-s)) • (θ : Space n)‖ =
        ‖exp t • (e - exp (-(t-s)) • (θ : Space n))‖ by rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le], smul_sub, smul_smul, ← exp_add,
      show t + -(t-s) = s by ring]
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_neg]
    have hc (r : ℝ) : ‖e - r • (θ : Space n)‖ = ‖r • e - (θ : Space n)‖ := by
      have hs : ‖e - r • (θ : Space n)‖^2 = ‖r • e - (θ : Space n)‖^2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
          norm_smul, norm_smul, direction_norm, he]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
    rw [hc, show exp s * ‖exp (t-s) • e - (θ : Space n)‖ =
        ‖exp s • (exp (t-s) • e - (θ : Space n))‖ by rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le], smul_sub, smul_smul, ← exp_add,
      show s + (t-s) = t by ring]

/-- The equation on the line, with no spherical-area factor missing. -/
theorem B_eq_lag (he : ‖e‖ = 1)
    (hsrc : ∀ s, F (exp s) = exp ((a-(n:ℝ))*s) * f s) (t : ℝ)
    (hi : Integrable (fun y => riesz l (exp t • e) y * F ‖y‖)) :
    exp (-a*t) * B l F e t = lag (sphericalLag l (l-a) a e) f t := by
  unfold B lag
  rw [displaced_polar _ hi, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  have h (θ : UnitDirections n) :
      riesz l (exp t • e) (exp s • (θ : Space n)) * F ‖exp s • (θ : Space n)‖ =
        (exp (max t s * (-l)) * (exp ((a-(n:ℝ))*s)*f s)) *
          ‖e - exp (-|t-s|) • (θ : Space n)‖ ^ (-l) := by
    rw [riesz, scaled_chord he, mul_rpow (exp_pos _).le (norm_nonneg _),
      ← exp_mul, norm_smul, direction_norm, Real.norm_of_nonneg (exp_pos _).le, mul_one, hsrc]
    ring
  dsimp only
  simp_rw [h]
  rw [integral_const_mul]
  unfold sphericalLag angularMass
  have hc : exp (-a*max (t-s) 0 - (l-a)*max (-(t-s)) 0) =
      exp (-a*t) * exp (l*t) * exp ((n:ℝ)*s) * exp (max t s * (-l)) *
        exp ((a-(n:ℝ))*s) := by
    simp only [← exp_add]
    congr 1
    rcases le_total s t with h|h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h),
        max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h))]; ring
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h),
        max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]; ring
  rw [hc]
  ring

end EuclideanToLag


/-! ## Combining the radial and physical-space arguments -/

section Assemble
variable [NeZero n] {a b l β γ Q : ℝ} {U V : Space n → ℝ} {e : Space n}

def logRay (a : ℝ) (e : Space n) (U : Space n → ℝ) :=
  Secant.cylinder a (ray e U)

omit [NeZero n] in
private lemma unit_ray_norm (he : ‖e‖ = 1) (t : ℝ) : ‖exp t • e‖ = exp t := by
  simp [norm_smul, he, abs_of_pos (exp_pos _)]

omit [NeZero n] in
private lemma logRay_pos (he : ‖e‖ = 1) (hU : Regular U) (a t : ℝ) :
    0 < logRay a e U t :=
  mul_pos (exp_pos _) (hU.pos _ (norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _)))

/-- Transfer of a physical equation to a log convolution and both window bounds.
This also proves the exact normalization at the two-point sphere. -/
theorem radial_row (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (ha : 0 < a-β) (hb : 0 < b-γ) (hg : 0 ≤ γ) (hq : 0 < Q)
    (hs : (a-β) + (b-γ) = l) (hsq : (n:ℝ) - b = b*Q)
    (hU : Regular U) (hV : Regular V) (hvr : RadialStrict V) (hrow : Row l β γ Q U V) :
    Window (logRay a e U) (fun t => logRay b e V t ^ Q) ∧
      logRay a e U = lag (sphericalLag l (a-β) (b-γ) e) (fun t => logRay b e V t ^ Q) := by
  let F (r : ℝ) := r ^ (-γ) * ray e V r ^ Q
  have hm : Measurable F := by
    have hmv : Measurable (ray e V) := hV.meas.comp (by fun_prop : Measurable (fun r : ℝ => r • e))
    unfold F
    fun_prop
  have hv := (radial_fields he hV.pos hvr).2
  have hp (r : ℝ) (hr : 0 < r) : 0 ≤ F r := mul_nonneg (rpow_nonneg hr.le _)
    (rpow_pos_of_pos (hv.1 r hr) Q).le
  have hdec : AntitoneOn F (Ioi 0) := by
    intro r hr s hs hrs
    exact mul_le_mul (rpow_le_rpow_of_nonpos hr hrs (neg_nonpos.mpr hg))
      (rpow_le_rpow (hv.1 _ hs).le (hv.2 hr hs hrs) hq.le)
      (rpow_pos_of_pos (hv.1 _ hs) _).le (rpow_pos_of_pos hr _).le
  have hf (y : Space n) : source γ Q V y = F ‖y‖ := by
    have h : V y = V (‖y‖ • e) := hvr.1 (by simp [norm_smul,he])
    unfold source F ray
    rw [h]
  have hi (t : ℝ) : Integrable (fun y => riesz l (exp t • e) y * F ‖y‖) := by
    simp_rw [← hf]
    exact row_int hU hrow (norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _))
  have hv' (t : ℝ) : logRay a e U t = exp (-(b-γ)*t) * B l F e t := by
    unfold logRay Secant.cylinder ray B
    rw [hrow _ (norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _)),
      unit_ray_norm he, ← exp_mul, X]
    simp_rw [hf]
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2
    linear_combination t * hs
  have hsrc (t : ℝ) : exp (-(b-γ)*t) * R (surface n) n F t =
      surface n * logRay b e V t ^ Q :=
    cylinder_source (ray e V) t (hv.1 _ (exp_pos _)).le (by linarith)
  refine ⟨window_of_comparison hb.le (by linarith) hl hn hp hdec hm he hi
    (logRay_pos he hU a) hv' hsrc, ?_⟩
  have hsrc' (s : ℝ) : F (exp s) = exp ((b-γ-(n:ℝ))*s) * logRay b e V s ^ Q := by
    unfold F logRay Secant.cylinder
    rw [mul_rpow (exp_pos _).le (hv.1 _ (exp_pos s)).le, ← exp_mul, ← exp_mul,
      ← mul_assoc, ← exp_add]
    congr 2
    linear_combination s * hsq
  funext t
  rw [hv', B_eq_lag he hsrc' t (hi t), show l-(b-γ) = a-β by linarith]


omit [NeZero n] in
private lemma logRay_cont (he : ‖e‖ = 1) (hU : Regular U) (a : ℝ) :
    Continuous (logRay a e U) := by
  have h : Continuous (fun t => U (exp t • e)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hx : exp t • e ≠ 0 := norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _)
    exact (hU.cont _ hx).comp (f := fun s => exp s • e) (by fun_prop)
  exact (show Continuous (fun t => exp (a*t)) by fun_prop).mul h

omit [NeZero n] in
/-- For a positive continuous source the equation itself controls the singular
mass on a fixed compact interval. The separated estimate controls the tails.
This needs no angular cap asymptotic or assumption on pole integrability. -/
theorem kernel_of_row {A B : ℝ} {f : ℝ → ℝ}
    (he : ‖e‖ = 1) (hl : 0 < l) (hA : 0 < A) (hB : 0 < B)
    (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hrow : 0 < lag (sphericalLag l A B e) f 0) :
    Integrable (sphericalLag l A B e) := by
  let K := sphericalLag l A B e
  have hi : Integrable (fun z => K z * f (0-z)) := by
    by_contra h
    rw [lag_swap, integral_undef h] at hrow
    exact lt_irrefl _ hrow
  have hm : AEStronglyMeasurable K volume := by
    have hc : Continuous (fun z => f (0-z)) := hf.comp (by fun_prop)
    refine (hi.1.div₀ hc.aestronglyMeasurable).congr (.of_forall fun z => ?_)
    exact mul_div_cancel_right₀ _ (hp _).ne'
  obtain ⟨C,hC,hb⟩ := angular_bound he hl
    (exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num))
  have hbound (z : ℝ) (hz : 1 ≤ |z|) : angularMass l e (exp (-|z|)) ≤ C :=
    (hb _ (exp_pos _) (exp_le_exp.mpr (neg_le_neg hz))).2.1
  have hlo : IntegrableOn K (Iic (-1)) := by
    apply ((integrableOn_exp_mul_Iic hA (-1)).mul_const C).mono_nonneg hm.restrict
      (.of_forall (sphericalLag_nonneg l A B e))
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    have h : z ≤ -1 := hz
    have hz' : z ≤ 0 := by linarith
    dsimp only [K,sphericalLag]
    rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'),
      show -B*0 - A*(-z) = A*z by ring]
    exact mul_le_mul_of_nonneg_left (hbound _ (by rw [abs_of_nonpos hz']; linarith)) (exp_pos _).le
  have hhi : IntegrableOn K (Ioi 1) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hB) 1).mul_const C).mono_nonneg
      hm.restrict (.of_forall (sphericalLag_nonneg l A B e))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h : 1 < z := hz
    have hz' : 0 ≤ z := by linarith
    dsimp only [K,sphericalLag]
    rw [max_eq_left hz', max_eq_right (neg_nonpos.mpr hz'), mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hbound _ (by rw [abs_of_nonneg hz']; exact h.le)) (exp_pos _).le
  have hmid : IntegrableOn K (Icc (-1) 1) := by
    obtain ⟨z,hz,hzmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) hf.continuousOn
    refine (hi.integrableOn.div_const (f z)).mono_nonneg hm.restrict
      (.of_forall (sphericalLag_nonneg l A B e)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
    rw [le_div_iff₀ (hp z)]
    exact mul_le_mul_of_nonneg_left (hzmin (show 0-x ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith,by linarith⟩)) (sphericalLag_nonneg _ _ _ _ _)
  rw [← integrableOn_univ]
  exact ((hlo.union hmid).union hhi).mono_set fun x _ => by
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi]
    grind

omit [NeZero n] in
private lemma unscale (he : ‖e‖ = 1) (hr : RadialStrict U)
    (hd : ContDiff ℝ 1 (logRay a e U)) : ContDiffOn ℝ 1 U {0}ᶜ := by
  refine off_origin_C1 (a := a) hd (fun x hx => ?_)
  have hp := norm_pos_iff.mpr hx
  have h : U (‖x‖ • e) = U x := hr.1 (by simp [norm_smul, he])
  unfold logRay Secant.cylinder ray
  rw [exp_log hp, h, mul_comm a, exp_mul, exp_log hp, ← mul_assoc, ← rpow_add hp,
    neg_add_cancel, rpow_zero, one_mul]


/-- The only tail input here is integrability of the two log-line sources.
There is no smoothness, pointwise derivative or angular estimate among the hypotheses. -/
private lemma radial_with_modulus (E : Exponents n) (he : ‖e‖ = 1)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hur : RadialStrict U) (hvr : RadialStrict V)
    (hi : Integrable (fun t => logRay E.a e U t ^ E.P))
    (hj : Integrable (fun t => logRay E.b e V t ^ E.Q)) :
    ContDiffOn ℝ 1 U {0}ᶜ ∧ ContDiffOn ℝ 1 V {0}ᶜ ∧
    ContDiff ℝ 1 (logRay E.a e U) ∧ ContDiff ℝ 1 (logRay E.b e V) ∧
    Integrable (deriv (fun t => logRay E.a e U t ^ E.P)) ∧
    Integrable (deriv (fun t => logRay E.b e V t ^ E.Q)) ∧
    UniformContinuous (logRay E.a e U) ∧ UniformContinuous (logRay E.b e V) ∧
    (∃ c, ∀ t, logRay E.a e U t ≤ c) ∧ (∃ c, ∀ t, logRay E.b e V t ≤ c) := by
  have ha := E.admissible
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss ha
  have hl := sub_pos.mpr ha.subdim
  have hn := sub_lt_self (n:ℝ) ha.order
  have hsq : (n:ℝ)-E.b = E.b*E.Q := by linarith [h.bQ,h.sum]
  have hsp : (n:ℝ)-E.a = E.a*E.P := by linarith [h.aP,h.sum]
  obtain ⟨w,eq⟩ := radial_row he hl hn h.A_pos h.B_pos ha.right h.Q_pos h.sumAB hsq hU hV hvr hu
  obtain ⟨w',eq'⟩ := radial_row he hl hn h.B_pos h.A_pos ha.left h.P_pos
    (by linarith [h.sumAB]) hsp hV hU hur hv
  have up := logRay_pos he hU E.a
  have vp := logRay_pos he hV E.b
  have kc := kernel_of_row he hl h.A_pos h.B_pos
    ((logRay_cont he hV E.b).rpow_const (fun t => Or.inl (vp t).ne') :
      Continuous (fun t => logRay E.b e V t ^ E.Q))
    (fun t => rpow_pos_of_pos (vp t) _) (by rw [← eq]; exact up 0)
  have kc' := kernel_of_row he hl h.B_pos h.A_pos
    ((logRay_cont he hU E.a).rpow_const (fun t => Or.inl (up t).ne') :
      Continuous (fun t => logRay E.a e U t ^ E.P))
    (fun t => rpow_pos_of_pos (up t) _) (by rw [← eq']; exact vp 0)
  obtain ⟨du,dv,iu,iv⟩ := regularity h.P_pos h.Q_pos (by linarith [h.product_pos]) up vp
    kc (sphericalLag_nonneg _ _ _ _) (sphericalLag_separated he hl h.A_pos.le h.B_pos.le)
    kc' (sphericalLag_nonneg _ _ _ _) (sphericalLag_separated he hl h.B_pos.le h.A_pos.le)
    hi hj w w' eq eq'
  have bu := coupled_bound up vp h.Q_pos (by linarith [h.product_pos]) w w'
  have bv := coupled_bound vp up h.P_pos (by linarith [h.product_pos]) w' w
  refine ⟨unscale he hur du,unscale he hvr dv,du,dv,iu,iv,?_,?_,bu,bv⟩
  · rw [eq]
    exact uniform_lag kc (bounded_source vp h.Q_pos hj bv).1
  · rw [eq']
    exact uniform_lag kc' (bounded_source up h.P_pos hi bu).1

theorem radial_regularity (E : Exponents n) (he : ‖e‖ = 1)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hur : RadialStrict U) (hvr : RadialStrict V)
    (hi : Integrable (fun t => logRay E.a e U t ^ E.P))
    (hj : Integrable (fun t => logRay E.b e V t ^ E.Q)) :
    ContDiffOn ℝ 1 U {0}ᶜ ∧ ContDiffOn ℝ 1 V {0}ᶜ ∧
    ContDiff ℝ 1 (logRay E.a e U) ∧ ContDiff ℝ 1 (logRay E.b e V) ∧
    Integrable (deriv (fun t => logRay E.a e U t ^ E.P)) ∧
    Integrable (deriv (fun t => logRay E.b e V t ^ E.Q)) := by
  obtain ⟨du,dv,cu,cv,iu,iv,_⟩ := radial_with_modulus E he hU hV hu hv hur hvr hi hj
  exact ⟨du,dv,cu,cv,iu,iv⟩

end Assemble


/-! ## Below the Banach range

A local comparison turns a weighted supremum into a bounded multiple of an
ordinary integral. Applying this to a *power* avoids any use of a false L^r
convolution inequality when r < 1. No tail asymptotics are needed. -/

section Powers
variable {K f u v : ℝ → ℝ} {p q r d : ℝ}

private lemma exponential_majorant (hd : 0 < d) (hf : Integrable f) (hp : ∀ t, 0 ≤ f t)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ x y, dist x y ≤ 1 → f y ≤ c*f x) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ t y, exp (-d * |t-y|) * f y ≤ g t := by
  let J (z : ℝ) := exp (-d * |z|)
  have hJ : Integrable J := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
    apply IntegrableOn.union
    · apply (integrableOn_exp_mul_Iic hd 0).congr_fun _ measurableSet_Iic
      intro z hz
      simp [J,abs_of_nonpos (mem_Iic.mp hz)]
    · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun _ measurableSet_Ioi
      intro z hz
      simp [J,abs_of_pos (mem_Ioi.mp hz)]
  have ij : Integrable (lag J f) := by
    refine (hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hJ).congr
      (.of_forall fun t => integral_congr_ae (.of_forall fun y => ?_))
    exact mul_comm (f y) (J (t-y))
  have nn (x y : ℝ) : 0 ≤ J (x-y) * f y := mul_nonneg (exp_pos _).le (hp y)
  have hg (t : ℝ) : 0 ≤ lag J f t := integral_nonneg (nn t)
  refine ⟨_,ij.const_mul (exp d * c),fun t => mul_nonneg (by positivity) (hg t),fun t y => ?_⟩
  have it : Integrable (fun z => J (t-z) * f z) := by
    have ht : Continuous (fun z => J (t-z)) := by unfold J; fun_prop
    refine hf.mono_nonneg (ht.aestronglyMeasurable.mul hf.1) (.of_forall (nn t))
      (.of_forall fun z => ?_)
    exact mul_le_of_le_one_left (hp z) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
  let a := J (t-y) * f y
  have ha : 0 ≤ a := nn t y
  have h : (∫ _ : ℝ in ball y 1, a) ≤ ∫ z in ball y 1, exp d * c * (J (t-z)*f z) := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (it.const_mul _).integrableOn measurableSet_ball ?_
    intro z hz
    have hz' := (mem_ball.mp hz).le
    have ht : |t-z| ≤ |t-y|+1 := by
      simpa only [Real.dist_eq] using
        (dist_triangle t y z).trans (add_le_add_right ((dist_comm y z).trans_le hz') _)
    have hJ' : J (t-y) ≤ exp d * J (t-z) := by
      unfold J
      rw [← exp_add, exp_le_exp]
      nlinarith
    have hle := mul_le_mul hJ' (hw z y hz') (hp y) (mul_nonneg (exp_pos _).le (exp_pos _).le)
    dsimp only [a]
    exact hle.trans_eq (by ring)
  rw [setIntegral_const,measureReal_def,Real.volume_ball,ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul,integral_const_mul] at h
  exact (show a ≤ 2 * 1 * a by linarith).trans (h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral it (.of_forall (nn t))) (by positivity)))

/-- A single transfer, valid for every r > 0. -/
theorem window_power_transfer (hr : 0 < r) (hd : 0 < d)
    (hK : ∀ z, 0 ≤ K z) (hM : Integrable (fun z => K z * exp (d*|z|)))
    (hu : ∀ t, 0 < u t) (hc : Continuous u)
    (hf : ∀ t, 0 < f t) {c : ℝ} (hC : 0 ≤ c) (hw : ∀ x y, dist x y ≤ 1 → f y ≤ c*f x)
    (eq : u = lag K f) (hi : Integrable (fun t => f t ^ r)) :
    Integrable (fun t => u t ^ r) := by
  obtain ⟨g,ig,hg,h⟩ := exponential_majorant (mul_pos hd hr) hi
    (fun t => (rpow_pos_of_pos (hf t) r).le) (rpow_nonneg hC r) (fun x y hxy => by
      simpa only [mul_rpow hC (hf x).le] using rpow_le_rpow (hf y).le (hw x y hxy) hr.le)
  let M := ∫ z, K z * exp (d*|z|)
  have hm : 0 ≤ M := integral_nonneg fun z => mul_nonneg (hK z) (exp_pos _).le
  have hc' : Continuous (fun t => u t ^ r) := hc.rpow_const fun t => Or.inl (hu t).ne'
  refine (ig.const_mul (M^r)).mono_nonneg hc'.aestronglyMeasurable
    (.of_forall fun t => (rpow_pos_of_pos (hu t) _).le) (.of_forall fun t => ?_)
  have hi' : Integrable (fun z => K z * f (t-z)) := by
    by_contra hn
    have hh := hu t
    rw [eq,lag_swap,integral_undef hn] at hh
    exact lt_irrefl _ hh
  have ub : u t ≤ M * (g t)^r⁻¹ := by
    rw [congrFun eq t,lag_swap]
    unfold M
    rw [← integral_mul_const]
    refine integral_mono hi' (hM.mul_const _) fun z => ?_
    have hy : exp (-(d*|z|)) * f (t-z) ≤ (g t)^r⁻¹ := by
      rw [le_rpow_inv_iff_of_pos (mul_nonneg (exp_pos _).le (hf _).le) (hg t) hr,
        mul_rpow (exp_pos _).le (hf _).le, ← exp_mul]
      have hy := h t (t-z)
      rw [sub_sub_cancel,show -(d*r) * |z| = -(d*|z|)*r by ring] at hy
      exact hy
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (hK z)
  refine (rpow_le_rpow (hu t).le ub hr.le).trans_eq ?_
  rw [mul_rpow hm (rpow_nonneg (hg t) _),rpow_inv_rpow (hg t) hr.ne']



/-- The exponential weight is arbitrarily small but strictly positive. -/
def HasMoment (K : ℝ → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Integrable (fun z => K z * exp (d*|z|))

private lemma transfer_row (hr : 0 < r) (hq : 0 < q)
    (hK : ∀ z, 0 ≤ K z) (hm : HasMoment K) (hu : ∀ t, 0 < u t) (hc : Continuous u)
    (hv : ∀ t, 0 < v t) (hw : Window v f) (eq : u = lag K (fun t => v t ^ q))
    (hi : Integrable (fun t => v t ^ (q*r))) : Integrable (fun t => u t ^ r) := by
  obtain ⟨d,hd,im⟩ := hm
  obtain ⟨c,hc',hw',_⟩ := hw
  refine window_power_transfer hr hd hK im hu hc (fun t => rpow_pos_of_pos (hv t) q)
    (rpow_nonneg hc' q) (fun x y hxy => ?_) eq ?_
  · rw [← mul_rpow hc' (hv x).le]
    exact rpow_le_rpow (hv y).le (hw' x y hxy) hq.le
  · simpa only [fun t => rpow_mul (hv t).le q r] using hi

/-- Any positive power is integrable. Downward iteration uses the multiplier
PQ > 1 in reverse, and stops at the given energy. -/
theorem source_integrable_of_energy {G : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p*q)
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (cu : Continuous u) (cv : Continuous v)
    (hK : ∀ z, 0 ≤ K z) (hM : HasMoment K)
    (hG : ∀ z, 0 ≤ G z) (hN : HasMoment G)
    (wu : Window u (fun t => v t ^ q)) (wv : Window v (fun t => u t ^ p))
    (eu : u = lag K (fun t => v t ^ q)) (ev : v = lag G (fun t => u t ^ p))
    (hi : Integrable (fun t => u t ^ (p+1))) (hr : 0 < r) :
    Integrable (fun t => u t ^ r) := by
  obtain ⟨B,hB⟩ := coupled_bound hu hv hq hpq wu wv
  have hB' := (hu 0).trans_le (hB 0)
  have aux (k : ℕ) (s : ℝ) (hs : 0 < s) (hb : p+1 ≤ (p*q)^k * s) :
      Integrable (fun t => u t ^ s) := by
    induction k generalizing s with
    | zero =>
      simp only [pow_zero,one_mul] at hb
      have hc : Continuous (fun t => u t ^ s) := cu.rpow_const (fun t => Or.inl (hu t).ne')
      refine (hi.mul_const (B^(s-(p+1)))).mono_nonneg hc.aestronglyMeasurable
        (.of_forall fun t => (rpow_pos_of_pos (hu t) _).le) (.of_forall fun t => ?_)
      calc
        u t ^ s = u t ^ (p+1) * u t ^ (s-(p+1)) := by rw [← rpow_add (hu t)]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (hu t).le (hB t) (sub_nonneg.mpr hb))
          (rpow_pos_of_pos (hu t) _).le
    | succ k ih =>
      refine transfer_row hs hq hK hM hu cu hv wv eu
        (transfer_row (mul_pos hq hs) hp hG hN hv cv hu wu ev (ih _ (by positivity) ?_))
      rw [pow_succ,mul_assoc,mul_assoc] at hb
      exact hb
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((p+1)/r) hpq
  exact aux k r hr ((div_lt_iff₀ hr).mp hk).le

theorem moment_of_row {l A B : ℝ} {e : Space n}
    (he : ‖e‖ = 1) (hl : 0 < l) (hA : 0 < A) (hB : 0 < B)
    (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hrow : 0 < lag (sphericalLag l A B e) f 0) :
    HasMoment (sphericalLag l A B e) := by
  let d := min A B / 2
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < A-d := by unfold d; linarith [min_le_left A B]
  have hb : 0 < B-d := by unfold d; linarith [min_le_right A B]
  have h (z : ℝ) : sphericalLag l (A-d) (B-d) e z = sphericalLag l A B e z * exp (d*|z|) := by
    unfold sphericalLag
    rw [mul_right_comm, ← exp_add]
    congr 2
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz]; ring
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz]; ring
  refine ⟨d,hd,?_⟩
  simp_rw [← h]
  let g (t : ℝ) := f t / exp (d*|t|)
  refine kernel_of_row he hl ha hb (f := g) (hf.div (by fun_prop) fun t => (exp_pos _).ne')
    (fun t => div_pos (hp t) (exp_pos _)) ?_
  have eq : lag (sphericalLag l (A-d) (B-d) e) g 0 = lag (sphericalLag l A B e) f 0 := by
    unfold lag
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [h,zero_sub,abs_neg]
    unfold g
    field_simp
  rwa [eq]

end Powers

section PhysicalEnergy
variable [NeZero n] {U V : Space n → ℝ} {e : Space n} {p a : ℝ}

/-- Euclidean energy on any unit ray of a radial function. The value at the
origin is irrelevant, and the full Haar surface factor is retained. -/
theorem physical_energy (he : ‖e‖ = 1) (hp : 0 < p) (ha : a*(p+1) = n)
    (hU : Regular U) (hr : RadialStrict U) (hi : MemLp U (ENNReal.ofReal (p+1)) volume) :
    Integrable (fun t => logRay a e U t ^ (p+1)) := by
  have hp' : 0 < p+1 := by linarith
  have hu := hi.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp'.le] at hu
  let F (r : ℝ) := ‖U (r • e)‖ ^ (p+1)
  have hh : Integrable (fun y : Space n => F ‖y‖) := by
    refine hu.congr (.of_forall fun y => ?_)
    dsimp only [F]
    rw [show U (‖y‖ • e) = U y from hr.1 (by simp [norm_smul,he])]
  have hs : 0 < surface n := mul_pos (show 0 < (n : ℝ) by exact_mod_cast NeZero.pos n) (ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)
  refine ((polar_log F hh).1.div_const (surface n)).congr (.of_forall fun t => ?_)
  have ht : 0 < U (exp t • e) :=
    hU.pos _ (norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _))
  dsimp only [R,F,logRay,Secant.cylinder,ray]
  rw [Real.norm_of_nonneg ht.le,mul_rpow (exp_pos _).le ht.le, ← exp_mul,
    show a*t*(p+1) = (n:ℝ)*t by linear_combination t * ha]
  field_simp

/-- A radial physical pair needs only its defining finite energy. -/
theorem radial_all_powers (E : Exponents n) (he : ‖e‖ = 1)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hur : RadialStrict U) (hvr : RadialStrict V)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) :
    ∀ r : ℝ, 0 < r → Integrable (fun t => logRay E.a e U t ^ r) ∧
      Integrable (fun t => logRay E.b e V t ^ r) := by
  have ha := E.admissible
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss ha
  have hl := sub_pos.mpr ha.subdim
  have hn := sub_lt_self (n:ℝ) ha.order
  have hsq : (n:ℝ)-E.b = E.b*E.Q := by linarith [h.bQ,h.sum]
  have hsp : (n:ℝ)-E.a = E.a*E.P := by linarith [h.aP,h.sum]
  obtain ⟨w,eq⟩ := radial_row he hl hn h.A_pos h.B_pos ha.right h.Q_pos h.sumAB hsq hU hV hvr hu
  obtain ⟨w',eq'⟩ := radial_row he hl hn h.B_pos h.A_pos ha.left h.P_pos
    (by linarith [h.sumAB]) hsp hV hU hur hv
  have up := logRay_pos he hU E.a
  have vp := logRay_pos he hV E.b
  have kc := moment_of_row he hl h.A_pos h.B_pos
    ((logRay_cont he hV E.b).rpow_const (fun t => Or.inl (vp t).ne') :
      Continuous (fun t => logRay E.b e V t ^ E.Q))
    (fun t => rpow_pos_of_pos (vp t) _) (by rw [← eq]; exact up 0)
  have kc' := moment_of_row he hl h.B_pos h.A_pos
    ((logRay_cont he hU E.a).rpow_const (fun t => Or.inl (up t).ne') :
      Continuous (fun t => logRay E.a e U t ^ E.P))
    (fun t => rpow_pos_of_pos (up t) _) (by rw [← eq']; exact vp 0)
  have iu := physical_energy he h.P_pos (a := E.a) (by linarith [h.aP,h.sum]) hU hur hi
  have iv := physical_energy he h.Q_pos (a := E.b) (by linarith [h.bQ,h.sum]) hV hvr hj
  have cu := logRay_cont he hU E.a
  have cv := logRay_cont he hV E.b
  intro r hr
  exact ⟨source_integrable_of_energy h.P_pos h.Q_pos (by linarith [h.product_pos])
      up vp cu cv (sphericalLag_nonneg _ _ _ _) kc (sphericalLag_nonneg _ _ _ _) kc'
      w w' eq eq' iu hr,
    source_integrable_of_energy h.Q_pos h.P_pos (by linarith [h.product_pos])
      vp up cv cu (sphericalLag_nonneg _ _ _ _) kc' (sphericalLag_nonneg _ _ _ _) kc
      w' w eq' eq iv hr⟩

end PhysicalEnergy


/-! ## A direct certificate on the physical energy spaces

One can also close the plane argument using track 01 alone. Raise the left
defect to Qr and the right one to r, where r = 1 + 1/Q. The first HLS bound
then costs precisely the Q-th power of the right norm. In the other direction
Hölder leaves the strictly positive power P − 1/Q of the local U energy. -/

section Matched
variable {l β γ Q m s : ℝ} {U V : Space n → ℝ} {e x : Space n}

private lemma scalar_split {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hs : 1 ≤ s) :
    2*c*b*a^(s-1) ≤ a^s + (2*c)^s * b^s := by
  have h2 : 0 ≤ 2*c := by positivity
  rcases le_total (2*c*b) a with h|h
  · refine (mul_le_mul_of_nonneg_right h (rpow_nonneg ha _)).trans ?_
    rw [mul_comm a, ← rpow_add_one' ha (by linarith : s-1+1 ≠ 0), sub_add_cancel]
    exact le_add_of_nonneg_right (by positivity)
  · refine (mul_le_mul_of_nonneg_left
      (rpow_le_rpow ha h (sub_nonneg.mpr hs)) (mul_nonneg h2 hb)).trans ?_
    rw [← mul_rpow h2 hb]
    rw [mul_comm (2*c*b), ← rpow_add_one' (mul_nonneg h2 hb) (by linarith : s-1+1 ≠ 0),
      sub_add_cancel]
    exact le_add_of_nonneg_left (rpow_nonneg ha _)

private lemma split_integral {g k : Space n → ℝ} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hs : 1 ≤ s)
    (hg : 0 ≤ᵐ[volume] g) (hi : Integrable g)
    (hk : Measurable k) (hr : ∀ y, k y ∈ Icc (0:ℝ) 1)
    (h : a * (∫ y, g y) ≤ c * ∫ y, g y * k y) :
    a ^ s * (∫ y, g y) ≤ (2*c)^s * ∫ y, g y * k y ^ s := by
  have h0 : 0 < s := by linarith
  have ik : Integrable (fun y => g y * k y) := by
    apply hi.mono_nonneg (hi.1.mul hk.aestronglyMeasurable)
    · exact hg.mono fun y hy => mul_nonneg hy (hr y).1
    · exact hg.mono fun y hy => mul_le_of_le_one_right hy (hr y).2
  have ik' : Integrable (fun y => g y * k y ^ s) := by
    apply hi.mono_nonneg (hi.1.mul (hk.pow_const s).aestronglyMeasurable)
    · exact hg.mono fun y hy => mul_nonneg hy (rpow_nonneg (hr y).1 _)
    · exact hg.mono fun y hy => mul_le_of_le_one_right hy
        (rpow_le_one (hr y).1 (hr y).2 h0.le)
  have he := integral_mono_ae (ik.const_mul (2*c*a^(s-1)))
    ((hi.const_mul (a^s)).add (ik'.const_mul ((2*c)^s))) (by
      filter_upwards [hg] with y hy
      dsimp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left (scalar_split ha (hr y).1 hc hs) hy])
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.const_mul _) (ik'.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at he
  have hlin := mul_le_mul_of_nonneg_left h (rpow_nonneg ha (s-1))
  have hpow : a^(s-1)*a = a^s := by
    rw [← rpow_add_one' ha (by linarith : s-1+1 ≠ 0), sub_add_cancel]
  rw [← mul_assoc,hpow] at hlin
  linarith only [he,hlin]

def loss (U : Space n → ℝ) (e : Space n) (m s : ℝ) (x : Space n) :=
  ‖U x‖ * defect e m U x ^ s

private lemma loss_nonneg (hU : Regular U) (e : Space n) (hm : m < 0) (s : ℝ)
    (x : Space n) : 0 ≤ loss U e m s x :=
  mul_nonneg (norm_nonneg _) (rpow_nonneg (defect_range hU hm e x).1 _)

private lemma loss_mem {p : ℝ≥0∞} (hU : Regular U) (e : Space n) (hm : m < 0)
    (hs : 0 < s) (hi : MemLp U p volume) : MemLp (loss U e m s) p volume := by
  refine hi.norm.mono' (hU.meas.norm.mul ((defect_measurable hU e m).pow_const s)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg hU e hm s x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (rpow_le_one
    (defect_range hU hm e x).1 (defect_range hU hm e x).2 hs.le)


/-- Raise the true relative defect to any power ≥ 1 before applying HLS.
The constant here is deliberately loose. The L² barrier above is sharp in
the two power factors and does not use this estimate. -/
theorem physical_power_defect (E : Exponents n) (he : ‖e‖ = 1) (hm : m < 0)
    (hl : 0 < (n:ℝ)-E.α) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hq : 0 < Q) (hs : 1 ≤ s)
    (hU : Regular U) (hV : Regular V) (hrow : Row ((n:ℝ)-E.α) β γ Q U V) :
    ∀ᵐ x, loss U e m s x ≤ (2 * max 1 Q)^s *
      E.potential β γ (fun y => V y ^ Q * defect e m V y ^ s) x := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  let g (y : Space n) := riesz ((n:ℝ)-E.α) x y * source γ Q V y
  have hg' : 0 ≤ᵐ[volume] g := by
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    exact mul_nonneg (rpow_nonneg (norm_nonneg _) _) (source_pos hV hy).le
  have hI := X_pos hU hrow hx
  have hq' : 0 < max 1 Q := zero_lt_one.trans_le (le_max_left _ _)
  have hj : 0 ≤ ∫ y, g y * defect e m V y :=
    integral_nonneg_of_ae (hg'.mono fun y hy => mul_nonneg hy (defect_range hV hm e y).1)
  have hd : defect e m U x * (∫ y, g y) ≤ max 1 Q * ∫ y, g y * defect e m V y := by
    by_cases h : x ∈ bad e m U
    · have h' := pointwise_defect he hm hl hb hg hq hU hV hrow x
      rw [indicator_of_mem h,Real.norm_of_nonneg (defect_range hU hm e x).1,
        Real.norm_of_nonneg (show 0 ≤ averageRow ((n:ℝ)-E.α) γ Q V (defect e m V) x from
          div_nonneg hj hI.le),averageRow, ← mul_div_assoc] at h'
      exact (le_div_iff₀ hI).mp h'
    · rw [defect,indicator_of_notMem h,zero_mul]
      exact mul_nonneg hq'.le hj
  have ht := split_integral (defect_range hU hm e x).1 hq' hs hg' (row_int hU hrow hx)
    (defect_measurable hV e m) (defect_range hV hm e) hd
  have ht' := mul_le_mul_of_nonneg_left ht (rpow_nonneg (norm_nonneg x) (-β))
  unfold loss Exponents.potential
  rw [Real.norm_of_nonneg (hU.pos x hx).le,hrow x hx]
  simpa only [X,g,source,mul_assoc,mul_comm,mul_left_comm] using ht'



private def cost (p : ℝ) (f : Space n → ℝ) := (eLpNorm f (ENNReal.ofReal p) volume).toReal

private lemma cost_nn (p : ℝ) (f : Space n → ℝ) : 0 ≤ cost p f := ENNReal.toReal_nonneg

private lemma power_cost_eq {f g : Space n → ℝ} {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hf : MemLp f (ENNReal.ofReal (p*t)) volume)
    (hg : g =ᵐ[volume] (fun x => ‖f x‖ ^ t)) :
    MemLp g (ENNReal.ofReal p) volume ∧ cost p g = cost (p*t) f ^ t := by
  have h : eLpNorm g (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal (p*t)) volume ^ t := by
    rw [eLpNorm_congr_ae hg,eLpNorm_norm_rpow f ht, ENNReal.ofReal_mul hp.le]
  refine ⟨⟨((hf.1.norm.aemeasurable.pow_const t).aestronglyMeasurable.congr hg.symm),?_⟩,?_⟩
  · rw [h]; exact ENNReal.rpow_lt_top_of_nonneg ht.le hf.2.ne
  · unfold cost; rw [h,ENNReal.toReal_rpow]

private lemma product_estimate {a b f : Space n → ℝ} {p q r : ℝ}
    [ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r)]
    (ia : MemLp a (ENNReal.ofReal p) volume) (ib : MemLp b (ENNReal.ofReal q) volume)
    (hf : f =ᵐ[volume] a • b) :
    MemLp f (ENNReal.ofReal r) volume ∧ cost r f ≤ cost p a * cost q b := by
  refine ⟨(memLp_congr_ae hf).mpr (ib.smul ia),?_⟩
  unfold cost
  rw [eLpNorm_congr_ae hf,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ia.2.ne ib.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm ib.1 ia.1)

private lemma mixed_cost {a b f : Space n → ℝ} {p t u v : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (heq : p*(u+v) = t)
    (ha : MemLp a (ENNReal.ofReal t) volume) (hb : MemLp b (ENNReal.ofReal t) volume)
    (hf : f =ᵐ[volume] fun x => ‖a x‖ ^ u * ‖b x‖ ^ v) :
    MemLp f (ENNReal.ofReal p) volume ∧ cost p f ≤ cost t a ^ u * cost t b ^ v := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (t/u)) (ENNReal.ofReal (t/v))
      (ENNReal.ofReal p) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < t/u),
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < t/v),
      ← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    linarith
  have eu : t/u*u = t := div_mul_cancel₀ _ hu.ne'
  have ev : t/v*v = t := div_mul_cancel₀ _ hv.ne'
  obtain ⟨ia,ca⟩ := power_cost_eq (div_pos ht hu) hu (f := a) (by rwa [eu]) (EventuallyEq.refl _ _)
  obtain ⟨ib,cb⟩ := power_cost_eq (div_pos ht hv) hv (f := b) (by rwa [ev]) (EventuallyEq.refl _ _)
  rw [eu] at ca
  rw [ev] at cb
  rw [← ca,← cb]
  apply product_estimate ia ib
  filter_upwards [hf] with x hx
  exact hx

private lemma cost_majorize {a b : Space n → ℝ} {p : ℝ} {C : ℝ} {M : ℝ≥0∞} (hC : 0 ≤ C)
    (hb : MemLp b (ENNReal.ofReal p) volume)
    (ha : ∀ x, 0 ≤ a x) (h : ∀ᵐ x, a x ≤ C * b x)
    (hM : M ≠ ∞) {R : ℝ≥0∞} (hR : R ≠ ∞) (hc : eLpNorm b (ENNReal.ofReal p) volume ≤ M*R) :
    cost p a ≤ (C * M.toReal) * R.toReal := by
  have hh : ∀ᵐ x, ‖a x‖ ≤ ‖(C • b) x‖ := by
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (ha x)]
    exact hx.trans (le_abs_self _)
  have he := ENNReal.toReal_mono (hb.const_smul C).2.ne (eLpNorm_mono_ae hh)
  rw [eLpNorm_const_smul,ENNReal.toReal_mul, ← ofReal_norm,Real.norm_of_nonneg hC,
    ENNReal.toReal_ofReal hC] at he
  rw [mul_assoc, ← ENNReal.toReal_mul]
  exact he.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (ENNReal.mul_ne_top hM hR) hc) hC)



private lemma absorb_powers {C D q θ a b t : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (h1 : a ≤ C*b^q) (h2 : b ≤ D*(a^(1/q)*t^θ))
    (hsm : D*C^(1/q)*t^θ < 1) : a = 0 ∧ b = 0 := by
  have he := rpow_le_rpow ha h1 (by positivity : 0 ≤ 1/q)
  rw [mul_rpow hC (rpow_nonneg hb _),one_div,rpow_rpow_inv hb hq.ne'] at he
  rw [one_div] at h2
  have hz := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (rpow_nonneg ht _)) hD)
  have bz : b = 0 := by
    by_contra h
    rw [one_div] at hsm
    linarith only [hz,mul_lt_mul_of_pos_right hsm (lt_of_le_of_ne hb (Ne.symm h))]
  rw [bz,zero_rpow hq.ne',mul_zero] at h1
  exact ⟨le_antisymm h1 ha,bz⟩

private lemma weak_of_cost (he : ‖e‖ = 1) (hm : m < 0) (hU : Regular U)
    {p : ℝ} (hp : 0 < p) (hs : 0 < s) (hi : MemLp U (ENNReal.ofReal p) volume)
    (hz : cost p (loss U e m s) = 0) :
    ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), U x ≤ U (reflectMovingPlane e m x) := by
  have hf := loss_mem hU e hm hs hi
  have h0 := (eLpNorm_eq_zero_iff hf.1 (ENNReal.ofReal_pos.mpr hp).ne').mp
    (((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hf.2.ne)
  filter_upwards [ae_restrict_of_ae h0,ae_valid he m] with x hz' hx
  have hu := hU.pos x (valid_ne hm hx)
  by_contra! h
  have hd : 0 < defect e m U x := by
    rw [defect,indicator_of_mem (show x ∈ bad e m U from ⟨hx,h⟩)]
    exact sub_pos.mpr ((div_lt_one hu).mpr h)
  exact (mul_pos (norm_pos_iff.mpr hu.ne') (rpow_pos_of_pos hd s)).ne' hz'

/-- The unnormalized marginal of the solution coupling. -/
def energyMeasure (U : Space n → ℝ) (t : ℝ) : Measure (Space n) :=
  volume.withDensity fun x => ‖U x‖ₑ ^ t

private lemma finite_energyMeasure {t : ℝ} (ht : 0 < t)
    (hu : MemLp U (ENNReal.ofReal t) volume) : IsFiniteMeasure (energyMeasure U t) := by
  constructor
  rw [energyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [ENNReal.toReal_ofReal ht.le] using
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp hu.2

private lemma cost_indicator {t : ℝ} (ht : 0 < t) {D : Set (Space n)} (hD : MeasurableSet D) :
    cost t (D.indicator U) = (energyMeasure U t).real D ^ (1/t) := by
  rw [cost,eLpNorm_indicator_eq_eLpNorm_restrict hD,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le,
    measureReal_def,energyMeasure,withDensity_apply _ hD,ENNReal.toReal_rpow]

private lemma left_input (hV : Regular V) (hm : m < 0) (hq : 0 < Q) (hs : 0 < s)
    (e : Space n) {r : ℝ} (hr : 0 < r) (heq : r*Q = Q+1)
    (hi : MemLp V (ENNReal.ofReal (Q+1)) volume) [NeZero n] :
    let g := fun y => V y ^ Q * defect e m V y ^ (s*Q)
    MemLp g (ENNReal.ofReal r) volume ∧ cost r g = cost (Q+1) (loss V e m s) ^ Q := by
  intro g
  have h := loss_mem hV e hm hs hi
  rw [← heq] at h
  rw [← heq]
  apply power_cost_eq hr hq h
  filter_upwards [volume.ae_ne (0 : Space n)] with y hy
  rw [Real.norm_of_nonneg (loss_nonneg hV e hm s y),loss,Real.norm_of_nonneg (hV.pos _ hy).le]
  dsimp only [g]
  rw [mul_rpow (hV.pos _ hy).le (rpow_nonneg (defect_range hV hm e y).1 _),
    rpow_mul (defect_range hV hm e y).1]

private lemma right_input [NeZero n] (hU : Regular U) (e : Space n) (hm : m < 0)
    (hq : 0 < Q) (hs : 0 < s) {p P : ℝ} (hp : 0 < p) (hp' : 0 < P)
    (hd : 0 < P-1/Q) (heq : p*P = P+1)
    (hi : MemLp U (ENNReal.ofReal (P+1)) volume) :
    let f := fun x => U x ^ P * defect e m U x ^ s
    MemLp f (ENNReal.ofReal p) volume ∧ cost p f ≤
      cost (P+1) (loss U e m (s*Q)) ^ (1/Q) *
        cost (P+1) ((bad e m U).indicator U) ^ (P-1/Q) := by
  intro f
  apply mixed_cost hp (by positivity) (by positivity) hd (by linarith)
    (loss_mem hU e hm (mul_pos hs hq) hi) (hi.indicator (bad_measurable hU e m))
  filter_upwards [volume.ae_ne (0 : Space n)] with x hx
  rw [Real.norm_of_nonneg (loss_nonneg hU e hm _ x),loss, Real.norm_of_nonneg (hU.pos _ hx).le]
  dsimp only [f]
  by_cases h : x ∈ bad e m U
  · rw [indicator_of_mem h,Real.norm_of_nonneg (hU.pos _ hx).le,
      mul_rpow (hU.pos _ hx).le (rpow_nonneg (defect_range hU hm e x).1 _),
      ← rpow_mul (defect_range hU hm e x).1,show s*Q*(1/Q) = s by field_simp,
      mul_right_comm (U x ^ (1/Q)), ← rpow_add (hU.pos _ hx), show 1/Q+(P-1/Q) = P by ring]
  · rw [indicator_of_notMem h,defect,indicator_of_notMem h,zero_rpow hs.ne',
      norm_zero,zero_rpow hd.ne',mul_zero,mul_zero]


private lemma threshold (C D : ℝ) {p θ : ℝ} (hp : 0 < p) (hd : 0 < θ) (q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → D*C^(1/q)*(t^(1/p))^θ < 1 := by
  have h : Continuous (fun t : ℝ => D*C^(1/q)*(t^(1/p))^θ) :=
    continuous_const.mul ((continuous_id.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 1/p))).rpow_const (fun _ => Or.inr hd.le))
  have h0 : D*C^(1/q)*((0:ℝ)^(1/p))^θ < 1 := by
    rw [zero_rpow (by positivity : (1:ℝ)/p ≠ 0),zero_rpow hd.ne',mul_zero]
    exact zero_lt_one
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (h.continuousAt.eventually (Iio_mem_nhds h0))
  exact ⟨δ,hδ,fun t ht hlt => hb (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg ht])⟩

private lemma planes_energy [NeZero n] (E : Exponents n) (hw : 0 < E.β + E.γ)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) (he : ‖e‖ = 1) (hm : m < 0) :
    (Strict e m (X ((n:ℝ)-E.α) E.γ E.Q V) ∧ Strict e m U) ∧
    (Strict e m (X ((n:ℝ)-E.α) E.β E.P U) ∧ Strict e m V) := by
  have ha := E.admissible
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss ha
  have hl := sub_pos.mpr ha.subdim
  have hp := h.P_pos
  have hq := h.Q_pos
  have hp' := zero_lt_one.trans h.p_gt
  have hr := zero_lt_one.trans h.r_gt
  have hpr : E.p*E.P = E.P+1 := by
    have : 0 < E.p-1 := sub_pos.mpr h.p_gt
    unfold Exponents.P
    field_simp
    ring
  have hqr : E.r*E.Q = E.Q+1 := by
    have : 0 < E.r-1 := sub_pos.mpr h.r_gt
    unfold Exponents.Q
    field_simp
    ring
  have hd : 0 < E.P-1/E.Q := sub_pos.mpr ((div_lt_iff₀ hq).mpr (by linarith [h.product_pos]))
  have hs : 1 ≤ E.r*E.Q := by linarith
  have hP : 0 < E.P+1 := by positivity
  have hQ : 0 < E.Q+1 := by positivity
  obtain ⟨M,hM,bu⟩ := E.steinWeiss
  obtain ⟨N,hN,bv⟩ := E.steinWeiss_swap
  let C := (2*max 1 E.Q)^(E.r*E.Q) * M.toReal
  let D := (2*max 1 E.P)^E.r * N.toReal
  have hc : 0 ≤ C := by unfold C; positivity
  have hd' : 0 ≤ D := by unfold D; positivity
  let μ := energyMeasure U (E.P+1)
  have : IsFiniteMeasure μ := finite_energyMeasure hP hi
  obtain ⟨δ,hδ,small⟩ := threshold C D hP hd E.Q
  have clause (z : ℝ) (hz : z < 0) (hsmall : μ.real (bad e z U) < δ) :
      (Strict e z (X ((n:ℝ)-E.α) E.γ E.Q V) ∧ Strict e z U) ∧
      (Strict e z (X ((n:ℝ)-E.α) E.β E.P U) ∧ Strict e z V) := by
    obtain ⟨ig,cg⟩ := left_input hV hz hq hr e hr hqr hj
    obtain ⟨if',cf⟩ := right_input hU e hz hq hr hp' hp hd hpr hi
    have c1 := cost_majorize (C := (2*max 1 E.Q)^(E.r*E.Q)) (by positivity) (bu ig).2.1 (loss_nonneg hU e hz _)
      (physical_power_defect E he hz hl ha.left ha.right hq hs hU hV hu)
      hM.ne ig.2.ne (bu ig).2.2
    have c2 := cost_majorize (C := (2*max 1 E.P)^E.r) (by positivity) (bv if').2.1 (loss_nonneg hV e hz _)
      (physical_power_defect E he hz hl ha.right ha.left hp h.r_gt.le hV hU hv)
      hN.ne if'.2.ne (bv if').2.2
    change _ ≤ C * cost E.r _ at c1
    change _ ≤ D * cost E.p _ at c2
    rw [cg] at c1
    have cs := small _ measureReal_nonneg hsmall
    rw [cost_indicator hP (bad_measurable hU e z)] at cf
    obtain ⟨z1,z2⟩ := absorb_powers hc hd' hq (cost_nn _ _) (cost_nn _ _) (by positivity)
      c1 (c2.trans (mul_le_mul_of_nonneg_left cf hd')) cs
    exact strict_pair he hz hl ha.left ha.right hw hp hq hU hV hu hv
      (weak_of_cost he hz hU hP (mul_pos hr hq) hi z1) (weak_of_cost he hz hV hQ hr hj z2)
  exact clause m hm (continuation (μ := μ) hU he (withDensity_absolutelyContinuous _ _) hδ
    (fun z hz hsmall => (clause z hz hsmall).1.2) m hm)

/-- No operator or restriction hypothesis is required for the physical system. -/
theorem symmetry_of_energy [NeZero n] (E : Exponents n) (hw : 0 < E.β + E.γ)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) :
    RadialStrict U ∧ RadialStrict V ∧ RadialStrict (X ((n:ℝ)-E.α) E.γ E.Q V) ∧
    RadialStrict (X ((n:ℝ)-E.α) E.β E.P U) := by
  have hn : 1 ≤ n := NeZero.pos n
  have h (e : Space n) (he : ‖e‖ = 1) (m : ℝ) (hm : m < 0) :=
    planes_energy E hw hU hV hu hv hi hj he hm
  exact ⟨strict_off_origin hn hU.pos hU.cont (fun e he m hm => (h e he m hm).1.2),
    strict_off_origin hn hV.pos hV.cont (fun e he m hm => (h e he m hm).2.2),
    strict_off_origin hn (fun _ hx => X_pos hU hu hx) (continuous_X hU hu)
      (fun e he m hm => (h e he m hm).1.1),
    strict_off_origin hn (fun _ hx => X_pos hV hv hx) (continuous_X hV hv)
      (fun e he m hm => (h e he m hm).2.1)⟩

end Matched

/-! ## Local lifting of almost-everywhere physical equations

We run the same reciprocal iteration on shrinking balls away from zero.
On each ball the weights are bounded. The gain for the near part follows
from ordinary HLS with the smaller order nd. The far part is continuous by
domination at a single nearby point where the potential is finite. -/

section Local
variable [NeZero n] {f g U V : Space n → ℝ} {x : Space n} {l d r s β γ Q : ℝ}

private def pot (l : ℝ) (f : Space n → ℝ) (x : Space n) :=
  ∫ y, riesz l x y * f y

private def FiniteRow (l : ℝ) (f : Space n → ℝ) :=
  ∀ᵐ x, Integrable (fun y => riesz l x y * f y)

private def LocalLp (U : Space n → ℝ) (s : ℝ) :=
  ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ MemLp U (recip s) (volume.restrict (ball x r))

private lemma far_part (hl : 0 < l) (hf : AEStronglyMeasurable f volume)
    (hi : FiniteRow l f) (x : Space n) (hr : 0 < r) :
    let g := (ball x r)ᶜ.indicator f
    ContinuousAt (pot l g) x ∧ ∀ᶠ z in 𝓝 x, Integrable (fun y => riesz l z y * g y) := by
  intro g
  have hr' := half_pos hr
  have : NeZero (volume.restrict (ball x (r/2))) := ⟨mt Measure.restrict_eq_zero.mp
    (measure_ball_pos volume x hr').ne'⟩
  have he : ∀ᵐ a ∂volume.restrict (ball x (r/2)), a ∈ ball x (r/2) :=
    ae_restrict_mem measurableSet_ball
  obtain ⟨a,ha,hia⟩ := (he.and (ae_restrict_of_ae hi)).exists
  let b (y : Space n) := (3:ℝ)^l * ‖riesz l a y * f y‖
  have ib : Integrable b := hia.norm.const_mul _
  have hm (z : Space n) : AEStronglyMeasurable (fun y => riesz l z y * g y) volume := by
    have hk : Measurable (riesz l z) := by unfold riesz; fun_prop
    exact hk.aestronglyMeasurable.mul (hf.indicator measurableSet_ball.compl)
  have hb : ∀ᶠ z in 𝓝 x, ∀ᵐ y, ‖riesz l z y * g y‖ ≤ b y := by
    filter_upwards [ball_mem_nhds x hr'] with z hz
    filter_upwards [volume.ae_ne a, volume.ae_ne z] with y hay hzy
    by_cases hy : y ∈ ball x r
    · simp only [g,indicator_of_notMem (notMem_compl_iff.mpr hy),mul_zero,norm_zero]
      unfold b
      positivity
    have hxy : r ≤ dist x y := by rwa [dist_comm, ← not_lt, ← mem_ball]
    have hax := mem_ball.mp ha
    have hzx := mem_ball.mp hz
    have ha' := dist_triangle a x y
    have ht : ‖a-y‖ ≤ 3 * ‖z-y‖ := by
      rw [← dist_eq_norm,← dist_eq_norm]
      linarith [dist_triangle x z y,dist_comm z x]
    have hle := cancel_scale (norm_pos_iff.mpr (sub_ne_zero.mpr hay.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hzy.symm)) (by norm_num : (0:ℝ) < 3) hl.le ht
    rw [show g y = f y from indicator_of_mem (show y ∈ (ball x r)ᶜ from hy) _, norm_mul, Real.norm_of_nonneg
      (show 0 ≤ riesz l z y by unfold riesz; positivity)]
    unfold b
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ riesz l a y by unfold riesz; positivity),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  refine ⟨?_,hb.mono fun z hz => ib.mono' (hm z) hz⟩
  unfold pot
  refine tendsto_integral_filter_of_dominated_convergence b (.of_forall hm) hb ib ?_
  filter_upwards [volume.ae_ne x] with y hy
  have h : ContinuousAt (fun z => riesz l z y * g y) x := by
    exact (((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)))).mul continuousAt_const)
  exact h


omit [NeZero n] in
private lemma pair_translate {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 1] (hp : p ≠ ∞)
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    Continuous (fun x => ∫ y, f (x-y) * g y) ∧
      ∀ x, Integrable (fun y => f (x-y) * g y) := by
  let S (x : Space n) : C(Space n, Space n) := ⟨fun y => x-y, by fun_prop⟩
  have hs : Continuous S := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : Space n × Space n => z.1 - z.2)
    fun_prop)
  have hm (x : Space n) : MeasurePreserving (S x) volume volume := Measure.measurePreserving_sub_left _ _
  let a := hf.toLp f
  let b := hg.toLp g
  let A (x : Space n) := Lp.compMeasurePreserving (S x) (hm x) a
  have hc : Continuous A := (continuous_const (y := a)).compMeasurePreservingLp hs hm hp
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing (volume : Measure (Space n)) p q
  have ht : Continuous (fun x => L (A x) b) := (L.continuous.comp hc).clm_apply continuous_const
  refine ⟨ht.congr fun x => ?_,fun x => (hf.comp_measurePreserving (hm x)).integrable_mul hg⟩
  have ha : ⇑(A x) =ᵐ[volume] fun y => f (x-y) :=
    (Lp.coeFn_compMeasurePreserving a (hm x)).trans
      ((hm x).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  unfold L
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ha,hg.coeFn_toLp] with y hy hy'
  dsimp only [b]
  rw [hy,hy']
  rfl

private lemma ball_pole_mem {q : ℝ} (hq : 0 < q) (hr : 0 < r) (hl : l*q < n) :
    MemLp ((ball (0 : Space n) r).indicator (fun y => ‖y‖ ^ (-l))) (ENNReal.ofReal q) volume := by
  rw [memLp_indicator_iff_restrict measurableSet_ball]
  have hm : Measurable (fun y : Space n => ‖y‖ ^ (-l)) := by fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top).mp
  refine (pole_integral hl hr (0 : Space n)).1.congr (.of_forall fun y => ?_)
  dsimp only [riesz]
  rw [ENNReal.toReal_ofReal hq.le,zero_sub,norm_neg,
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),← rpow_mul (norm_nonneg _),neg_mul]

omit [NeZero n] in
private lemma recip_fact (hs : s ≤ 1) : Fact (1 ≤ recip s) := by
  constructor
  rw [recip,ENNReal.one_le_inv]
  exact ENNReal.ofReal_le_one.mpr hs

private lemma near_cont (hd : 0 < d) (h1 : d < 1) (hl : l < (n : ℝ)*(1-d))
    (hr : 0 < r) (hf : MemLp f (recip d) (volume.restrict (ball x r))) :
    let g := (ball x r).indicator f
    ContinuousAt (pot l g) x ∧ ∀ᶠ z in 𝓝 x, Integrable (fun y => riesz l z y * g y) := by
  intro g
  have hq := sub_pos.mpr h1
  have : Fact (1 ≤ recip d) := recip_fact h1.le
  have : Fact (1 ≤ recip (1-d)) := recip_fact (by linarith)
  have : ENNReal.HolderTriple (recip (1-d)) (recip d) 1 := by
    constructor
    simp only [recip,inv_inv,inv_one,← ENNReal.ofReal_add hq.le hd.le,sub_add_cancel,
      ENNReal.ofReal_one]
  let k := (ball (0 : Space n) (2*r)).indicator (fun y => ‖y‖ ^ (-l))
  have hk : MemLp k (recip (1-d)) volume := by
    rw [recip,← ENNReal.ofReal_inv_of_pos hq]
    apply ball_pole_mem (by positivity) (by positivity)
    rw [← div_eq_mul_inv,div_lt_iff₀ hq]
    exact hl
  have hg : MemLp g (recip d) volume := (memLp_indicator_iff_restrict measurableSet_ball).mpr hf
  obtain ⟨hc,hi⟩ := pair_translate (by simp [recip, h1]) hk hg
  have he : ∀ᶠ z in 𝓝 x, (fun y => k (z-y) * g y) = (fun y => riesz l z y * g y) := by
    filter_upwards [ball_mem_nhds x hr] with z hz
    funext y
    by_cases hy : y ∈ ball x r
    · have hzy : z-y ∈ ball (0:Space n) (2*r) := by
        rw [mem_ball,dist_zero_right,← dist_eq_norm]
        linarith [dist_triangle z x y,dist_comm x y,mem_ball.mp hz,mem_ball.mp hy]
      exact congrArg (fun a => a * g y) (indicator_of_mem hzy _)
    · simp [g,indicator_of_notMem hy]
  refine ⟨hc.continuousAt.congr (he.mono fun z hz => congrArg (fun a => ∫ y, a y) hz),
    he.mono fun z hz => ?_⟩
  rw [← hz]
  exact hi z

omit [NeZero n] in
private lemma pot_split {S : Set (Space n)} {z : Space n}
    (ha : Integrable (fun y => riesz l z y * S.indicator f y))
    (hb : Integrable (fun y => riesz l z y * Sᶜ.indicator f y)) :
    pot l f z = pot l (S.indicator f) z + pot l (Sᶜ.indicator f) z ∧
      Integrable (fun y => riesz l z y * f y) := by
  have h (y : Space n) : riesz l z y * f y =
      riesz l z y * S.indicator f y + riesz l z y * Sᶜ.indicator f y := by
    by_cases hy : y ∈ S <;> simp [hy]
  exact ⟨by unfold pot; rw [← integral_add ha hb]; exact integral_congr_ae (.of_forall h),
    (ha.add hb).congr (.of_forall fun y => (h y).symm)⟩

private lemma regular_pot (hd : 0 < d) (h1 : d < 1) (hl : l < (n : ℝ)*(1-d))
    (hl' : 0 < l) (hf : AEStronglyMeasurable f volume) (hi : FiniteRow l f)
    (hr : 0 < r) (hg : MemLp f (recip d) (volume.restrict (ball x r))) :
    ContinuousAt (pot l f) x ∧ Integrable (fun y => riesz l x y * f y) := by
  obtain ⟨ca,ia⟩ := near_cont hd h1 hl hr hg
  obtain ⟨cb,ib⟩ := far_part hl' hf hi x hr
  exact ⟨(ca.add cb).congr ((ia.and ib).mono fun _ h => (pot_split h.1 h.2).1.symm),
    (pot_split ia.self_of_nhds ib.self_of_nhds).2⟩

private lemma unweighted_gain (hd : 0 < d) (hs : d < s) (h1 : s < 1)
    (hf : MemLp f (recip s) volume) :
    MemLp (pot ((n:ℝ)-n*d) f) (recip (s-d)) volume ∧ FiniteRow ((n:ℝ)-n*d) f := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hs' : 0 < s := hd.trans hs
  have ht : 0 < 1-s+d := by linarith
  have ht' : 0 < s-d := by linarith
  let p := 1/(1-s+d)
  have hp : 1 < p := (one_lt_div ht).mpr (by linarith)
  have hr : 1 < 1/s := (one_lt_div hs').mpr h1
  have e : Riesz.Critical (Module.finrank ℝ (Space n)) (n*d) 0 0 p (1/s) := by
    rw [show Module.finrank ℝ (Space n) = n by simp [Space]]
    refine ⟨by exact_mod_cast NeZero.pos n,by positivity,by nlinarith,le_rfl,le_rfl,by linarith [mul_pos hn hd],?_,?_,?_⟩
    · unfold p
      rw [one_div_one_div,one_div_one_div]
      field_simp
      ring
    · exact div_pos hn (div_pos (by linarith) (by linarith))
    · exact div_pos hn (div_pos (by positivity) (by linarith))
  have he : 1/(p-1)+1 = (s-d)⁻¹ := by
    unfold p
    have h : 1/(1-s+d)-1 = (s-d)/(1-s+d) := by field_simp; ring
    rw [h]
    field_simp
    ring
  obtain ⟨_,_,b⟩ := SteinWeiss.real (volume : Measure (Space n)) e
  have hf' : MemLp f (ENNReal.ofReal (1/s)) volume := by
    rwa [one_div,ENNReal.ofReal_inv_of_pos hs']
  obtain ⟨hi,hb,_⟩ := b hf'
  rw [he,ENNReal.ofReal_inv_of_pos ht'] at hb
  unfold SteinWeiss.weighted at hb
  unfold pot FiniteRow
  simpa only [finrank_euclideanSpace_fin,Space,neg_zero,rpow_zero,
    one_mul,mul_one,recip,riesz,neg_sub] using And.intro hb hi

omit [NeZero n] in
private lemma pot_meas (l : ℝ) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (pot l f) volume := by
  have hm : Measurable (fun z : Space n × Space n => riesz l z.1 z.2) := by
    unfold riesz; fun_prop
  have h : AEStronglyMeasurable (fun z : Space n × Space n => riesz l z.1 z.2 * f z.2)
      (volume.prod volume) := hm.aestronglyMeasurable.mul hf.comp_snd
  exact h.integral_prod_right'

private lemma local_gain (hd : 0 < d) (hs : d < s) (h1 : s < 1)
    (hl : l < (n:ℝ)*(1-d)) (hl' : 0 < l)
    (hf : AEStronglyMeasurable f volume) (hi : FiniteRow l f)
    (hr : 0 < r) (hb : r ≤ 1/2) (hg : MemLp f (recip s) (volume.restrict (ball x r))) :
    ∃ R : ℝ, 0 < R ∧ MemLp (pot l f) (recip (s-d)) (volume.restrict (ball x R)) := by
  let S := ball x r
  let g := S.indicator f
  let u := pot l (Sᶜ.indicator f)
  let v := pot ((n:ℝ)-n*d) (fun y => ‖g y‖)
  have hm : MemLp g (recip s) volume := (memLp_indicator_iff_restrict measurableSet_ball).mpr hg
  obtain ⟨hv,iv⟩ := unweighted_gain hd hs h1 hm.norm
  obtain ⟨hu,iu⟩ := far_part hl' hf hi x hr
  let C := ‖u x‖ + 1
  have he : ∀ᶠ z in 𝓝 x, ‖u z‖ < C :=
    hu.norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp
    ((he.and iu).and (ball_mem_nhds x hr))
  refine ⟨R,hR,?_⟩
  have : IsFiniteMeasure (volume.restrict (ball x R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hC : MemLp (fun _ : Space n => C) (recip (s-d)) (volume.restrict (ball x R)) :=
    memLp_const _
  refine ((hv.norm.restrict _).add hC).mono' (pot_meas l hf).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hi, ae_restrict_of_ae iv]
    with z hz hz' hiv
  obtain ⟨⟨huz,iuz⟩,hzx⟩ := hball (mem_ball.mp hz)
  have ig : Integrable (fun y => riesz l z y * g y) := by
    refine (hz'.indicator (show MeasurableSet S from measurableSet_ball)).congr
      (.of_forall fun y => ?_)
    by_cases hy : y ∈ S <;> simp [g,hy]
  have hn : ‖pot l g z‖ ≤ v z := by
    refine norm_integral_le_of_norm_le hiv (.of_forall fun y => ?_)
    dsimp only
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ riesz l z y by unfold riesz; positivity)]
    by_cases hy : y ∈ S
    · have hzy : ‖z-y‖ ≤ 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle z x y,mem_ball.mp hzx,dist_comm x y,mem_ball.mp hy]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold riesz
      exact rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) hzy (by linarith) (by
        intro _ h; linarith)
    · simp [g,hy]
  rw [(pot_split ig iuz).1]
  exact (norm_add_le _ _).trans (add_le_add (hn.trans (le_abs_self _)) huz.le)


omit [NeZero n] in
private lemma local_weight (h : LocalLp U s) (β : ℝ) :
    LocalLp (fun x => ‖x‖ ^ (-β) * U x) s := by
  intro x hx
  obtain ⟨r,hr,hi⟩ := h x hx
  let w (y : Space n) := ‖y‖ ^ (-β)
  have hc : ContinuousAt w x :=
    continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hc.norm.eventually (Iio_mem_nhds (lt_add_one _))).and (ball_mem_nhds x hr))
  have hsub : ball x R ⊆ ball x r := fun y hy => (hb (mem_ball.mp hy)).2
  have hi' := hi.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hm : Measurable w := by unfold w; fun_prop
  refine ⟨R,hR,(hi'.norm.const_mul (‖w x‖ + 1)).mono'
    (hm.aestronglyMeasurable.mul hi'.1) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb (mem_ball.mp hy)).1.le (norm_nonneg _)

omit [NeZero n] in
private lemma local_source (h : LocalLp V s) (hV : ∀ᵐ x, 0 < V x) (hq : 0 < Q) (γ : ℝ) :
    LocalLp (source γ Q V) (Q*s) := by
  apply local_weight (U := fun x => V x ^ Q)
  intro x hx
  obtain ⟨r,hr,hi⟩ := h x hx
  refine ⟨r,hr,?_⟩
  have hg := power_mem hq.le (fun y => norm_nonneg (V y)) hi.norm
  refine (memLp_congr_ae ?_).mp hg
  filter_upwards [ae_restrict_of_ae hV] with y hy
  rw [Real.norm_of_nonneg hy.le]

omit [NeZero n] in
private lemma local_cont (hc : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hm : AEStronglyMeasurable f volume) : LocalLp f 0 := by
  intro x hx
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hc x hx).norm.eventually (Iio_mem_nhds (lt_add_one _)))
  refine ⟨r,hr,?_⟩
  rw [show recip 0 = ∞ by simp [recip]]
  exact memLp_top_of_bound hm.restrict (‖f x‖+1)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => (hb (mem_ball.mp hy)).le)

private lemma finish_local (hd : 0 < d) (h1 : d < 1) (hl : l < (n:ℝ)*(1-d))
    (hl' : 0 < l) (hf : AEStronglyMeasurable f volume) (hi : FiniteRow l f)
    (hg : LocalLp f s) (hs : s ≤ d) (hx : x ≠ 0) :
    ContinuousAt (pot l f) x ∧ Integrable (fun y => riesz l x y * f y) := by
  obtain ⟨r,hr,hg'⟩ := hg x hx
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact regular_pot hd h1 hl hl' hf hi hr (hg'.mono_exponent
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs)))

private lemma local_row (hd : 0 < d) (h1 : d < 1) (hl : l < (n:ℝ)*(1-d))
    (hl' : 0 < l) (hf : AEStronglyMeasurable f volume) (hi : FiniteRow l f)
    (hg : LocalLp f s) (hs : s < 1)
    (heq : U =ᵐ[volume] fun x => ‖x‖ ^ (-β) * pot l f x) :
    LocalLp U (max (s-d) 0) := by
  have hv : LocalLp (pot l f) (max (s-d) 0) := by
    rcases le_or_gt s d with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      exact local_cont (fun _ hx => (finish_local hd h1 hl hl' hf hi hg h hx).1) (pot_meas l hf)
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    intro x hx
    obtain ⟨r,hr,hr'⟩ := hg x hx
    exact local_gain hd h hs hl hl' hf hi (lt_min hr (by norm_num : (0:ℝ) < 1/2))
      (min_le_right _ _) (hr'.mono_measure
        (Measure.restrict_mono (ball_subset_ball (min_le_left _ _)) le_rfl))
  intro x hx
  obtain ⟨r,hr,hr'⟩ := local_weight hv β x hx
  exact ⟨r,hr,(memLp_congr_ae (ae_restrict_of_ae heq)).mpr hr'⟩


omit [NeZero n] in
private lemma raw_row (E : Exponents n)
    (h : U =ᵐ[volume] E.potential β γ (fun x => V x ^ Q)) :
    U =ᵐ[volume] fun x => ‖x‖ ^ (-β) * pot ((n:ℝ)-E.α) (source γ Q V) x := by
  filter_upwards [h] with x hx
  simpa only [Exponents.potential,pot,source,mul_assoc] using hx

omit [NeZero n] in
private lemma finite_of_eq (hp : ∀ᵐ x, 0 < U x)
    (he : U =ᵐ[volume] fun x => ‖x‖ ^ (-β) * pot l f x) : FiniteRow l f := by
  filter_upwards [hp,he] with x hx he'
  by_contra hi
  rw [he',pot,integral_undef hi,mul_zero] at hx
  exact lt_irrefl _ hx

omit [NeZero n] in
private lemma source_meas (hm : AEStronglyMeasurable V volume) (γ Q : ℝ) :
    AEStronglyMeasurable (source γ Q V) volume :=
  (show Measurable (fun y : Space n => ‖y‖ ^ (-γ)) by fun_prop).aestronglyMeasurable.mul
    (hm.aemeasurable.pow_const Q).aestronglyMeasurable

private lemma representative (hd : 0 < d) (h1 : d < 1) (hl : l < (n:ℝ)*(1-d))
    (hl' : 0 < l) (hq : 0 < Q) (hm : AEStronglyMeasurable V volume)
    (hV : ∀ᵐ x, 0 < V x) (hi : FiniteRow l (source γ Q V)) (hg : LocalLp V 0) (β : ℝ) :
    Regular (fun x => ‖x‖ ^ (-β) * pot l (source γ Q V) x) := by
  have h (x : Space n) (hx : x ≠ 0) :=
    finish_local hd h1 hl hl' (source_meas hm γ Q) hi (local_source hg hV hq γ)
      (by simpa using hd.le) hx
  have hc (x : Space n) (hx : x ≠ 0) :
      ContinuousAt (fun y => ‖y‖ ^ (-β) * pot l (source γ Q V) y) x :=
    (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))).mul (h x hx).1
  refine ⟨fun x hx => ?_,measurable_of_continuousOn_compl_singleton 0
    (fun x hx => (hc x hx).continuousWithinAt),hc⟩
  have hp : ∀ᵐ y, 0 < riesz l x y * source γ Q V y := by
    filter_upwards [hV,volume.ae_ne (0 : Space n),volume.ae_ne x] with y hy hy0 hyx
    exact mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) _)
      (mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hy0) _) (rpow_pos_of_pos hy _))
  refine mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr hx) _) ?_
  exact (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) (h x hx).2).mpr
    ((measure_ball_pos volume x zero_lt_one).trans_le
      (measure_mono_ae (hp.mono fun _ h _ => h.ne')))

omit [NeZero n] in
private lemma change_source {V' : Space n → ℝ} (hV : V =ᵐ[volume] V') (l β γ Q : ℝ) :
    Row l β γ Q (fun x => ‖x‖ ^ (-β) * pot l (source γ Q V) x) V' := by
  intro x _
  refine congrArg (fun t : ℝ => ‖x‖ ^ (-β) * t) (show pot l (source γ Q V) x = X l γ Q V' x from ?_)
  unfold pot X
  apply integral_congr_ae
  filter_upwards [hV] with y hy
  simp only [source,hy]

/-- Continuous strictly positive pointwise representatives off the origin.
Starting data are exactly the core's a.e. equations and energy conditions. -/
theorem regular_of_solves (E : Exponents n) (hw : 0 < E.β+E.γ)
    {z : Pair n} (hz : E.solves z) :
    ∃ U V, z.1 =ᵐ[volume] U ∧ z.2 =ᵐ[volume] V ∧ Regular U ∧ Regular V ∧
      Row ((n:ℝ)-E.α) E.β E.γ E.Q U V ∧ Row ((n:ℝ)-E.α) E.γ E.β E.P V U := by
  obtain ⟨hp,eu,ev,eq,eq'⟩ := hz
  have u := hp.mono fun _ h => h.1
  have v := hp.mono fun _ h => h.2
  have hu := raw_row E eq
  have hv := raw_row E eq'
  have iu := finite_of_eq u hu
  have iv := finite_of_eq v hv
  have ha := E.admissible
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss ha
  have hn : 0 < (n:ℝ) := by linarith [ha.dim]
  have hP := h.P_pos
  have hQ := h.Q_pos
  have hl := sub_pos.mpr ha.subdim
  obtain ⟨d,hd,hd',_⟩ := critical_bootstrap E hw
  have hδ : 0 < (E.α-E.β-E.γ) / n := div_pos (by linarith [ha.strict]) hn
  have hd0 := hδ.trans hd
  have hd1 : d < 1 := hd'.trans ((div_lt_one hn).mpr ha.subdim)
  have hl' : (n:ℝ)-E.α < n*(1-d) := by linarith [(lt_div_iff₀ hn).mp hd']
  have he : E.a/n = 1/(E.P+1) := by unfold Exponents.a; field_simp
  have he' : E.b/n = 1/(E.Q+1) := by unfold Exponents.b; field_simp
  have hs : E.Q * (E.b/n) = E.a/n + (E.α-E.β-E.γ)/n := by
    rw [← mul_div_assoc, ← add_div, mul_comm E.Q,h.bQ]; ring
  have ht : E.P * (E.a/n) = E.b/n + (E.α-E.β-E.γ)/n := by
    rw [← mul_div_assoc, ← add_div, mul_comm E.P,h.aP]; ring
  have ini : LocalLp z.1 (E.a/n) ∧ LocalLp z.2 (E.b/n) := by
    rw [he,he']
    constructor
    · exact fun x _ => ⟨1,one_pos,by rw [recip_init hP]; exact eu.restrict _⟩
    · exact fun x _ => ⟨1,one_pos,by rw [recip_init hQ]; exact ev.restrict _⟩
  have b (p s : ℝ) (hp : 0 < p) (hs : s ≤ 1/(p+1)) : p*s < 1 := by
    refine (mul_le_mul_of_nonneg_left hs hp.le).trans_lt ?_
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨lu,lv⟩ := bootstrap (LocalLp z.1) (LocalLp z.2) hP.le hQ.le
    (by rw [he]; positivity) (by rw [he']; positivity) hδ.le hd hs ht ini
    (fun r s _ hr _ hs ur vs =>
      ⟨local_row hd0 hd1 hl' hl (source_meas ev.1 _ _) iu (local_source vs v hQ _)
        (b _ _ hQ (hs.trans_eq he')) hu,
       local_row hd0 hd1 hl' hl (source_meas eu.1 _ _) iv (local_source ur u hP _)
        (b _ _ hP (hr.trans_eq he)) hv⟩)
  exact ⟨_,_,hu,hv,representative hd0 hd1 hl' hl hQ ev.1 v iu lv _,
    representative hd0 hd1 hl' hl hP eu.1 u iv lu _,change_source hv _ _ _ _,
    change_source hu _ _ _ _⟩

end Local


/-! ## The weighted system in the core's variables -/

section Finish

variable {U V : Space n → ℝ} {e : Space n} {l β γ Q a : ℝ}

/-- The core uses the unweighted positive potentials X,Y in the cylinder. -/
theorem logRay_X (he : ‖e‖ = 1) (hu : Row l β γ Q U V) (a : ℝ) :
    logRay a e U = Secant.cylinder (a-β) (ray e (X l γ Q V)) := by
  funext t
  have hn : exp t • e ≠ 0 := norm_pos_iff.mp (by rw [unit_ray_norm he]; exact exp_pos _)
  unfold logRay Secant.cylinder ray
  rw [hu _ hn,unit_ray_norm he,← exp_mul,← mul_assoc,← exp_add]
  ring_nf

/-- Properties of a single logarithmic profile. Both parts of the W¹,¹
assertion are recorded explicitly, as is a classical C¹ representative. -/
def ProfileFacts (p : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t, 0 < u t) ∧ (∃ C, ∀ t, ‖u t‖ ≤ C) ∧ UniformContinuous u ∧
  (∃ w : ZeroAtInftyContinuousMap ℝ ℝ, ⇑w = u) ∧
  Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧ ContDiff ℝ 1 u ∧
  (∀ r : ℝ, 0 < r → Integrable (fun t => u t ^ r)) ∧
  ContDiff ℝ 1 (fun t => u t ^ p) ∧ Integrable (fun t => u t ^ p) ∧
  Integrable (deriv (fun t => u t ^ p))

private lemma profile_facts {u : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hu : ∀ t, 0 < u t)
    (hb : ∃ C, ∀ t, u t ≤ C) (hc : UniformContinuous u) (hd : ContDiff ℝ 1 u)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun t => u t ^ r))
    (hj : Integrable (deriv (fun t => u t ^ p))) : ProfileFacts p u := by
  obtain ⟨C,hC⟩ := hb
  have hf : Integrable u := by simpa only [rpow_one] using hi 1 one_pos
  have h0 := vanishing_of_uniform_energy one_pos hc (by simpa only [rpow_one] using hf.norm)
  exact ⟨hu,⟨C,fun t => by rw [Real.norm_of_nonneg (hu t).le]; exact hC t⟩,hc,
    ⟨⟨⟨u,hc.continuous⟩,h0⟩,rfl⟩,h0.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left),
    h0.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right),hd,hi,
    hd.rpow_const_of_ne (fun t => (hu t).ne'),hi _ hp,hj⟩

/-- The regularity conclusion also applies when radiality is obtained by
another argument, including at the unweighted endpoint. -/
theorem profiles_of_radial [NeZero n] (E : Exponents n) (he : ‖e‖ = 1)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hur : RadialStrict U) (hvr : RadialStrict V)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) :
    ProfileFacts E.P (logRay E.a e U) ∧ ProfileFacts E.Q (logRay E.b e V) := by
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss E.admissible
  have hall := radial_all_powers E he hU hV hu hv hur hvr hi hj
  obtain ⟨_,_,du,dv,iu,iv,cu,cv,bu,bv⟩ := radial_with_modulus E he hU hV hu hv hur hvr
    (hall _ h.P_pos).1 (hall _ h.Q_pos).2
  exact ⟨profile_facts h.P_pos (logRay_pos he hU _) bu cu du (fun r hr => (hall r hr).1) iu,
    profile_facts h.Q_pos (logRay_pos he hV _) bv cv dv (fun r hr => (hall r hr).2) iv⟩

/-- Field types of Triangles and Secant.Solution, with the exact cylinder. -/
def PhysicalFacts (a β p : ℝ) (U X₀ : Space n → ℝ) : Prop :=
  Regular U ∧ RadialStrict U ∧ RadialStrict X₀ ∧
  ContDiffOn ℝ 1 U {0}ᶜ ∧ ContDiffOn ℝ 1 X₀ {0}ᶜ ∧
  ∀ e : Space n, ‖e‖ = 1 →
    StrictAntiOn (ray e X₀) (Ioi 0) ∧ Secant.Decreasing (ray e X₀) ∧
    logRay a e U = Secant.cylinder (a-β) (ray e X₀) ∧ ProfileFacts p (logRay a e U)

private lemma physical_facts [NeZero n] {p : ℝ} (hU : Regular U) (hu : Row l β γ Q U V)
    (hr : RadialStrict U) (hr' : RadialStrict (X l γ Q V))
    (hp : ∀ e : Space n, ‖e‖ = 1 → ProfileFacts p (logRay a e U)) :
    PhysicalFacts a β p U (X l γ Q V) := by
  let e₀ : Space n := EuclideanSpace.single (⟨0,NeZero.pos n⟩ : Fin n) (1:ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := hp e₀ he₀
  have hx : ContDiff ℝ 1 (logRay (a-β) e₀ (X l γ Q V)) := by
    rw [logRay_X he₀ hu] at hd
    exact hd
  refine ⟨hU,hr,hr',unscale he₀ hr hd,unscale he₀ hr' hx,fun e he => ?_⟩
  have hf := radial_fields he (fun _ hx => X_pos hU hu hx) hr'
  exact ⟨hf.1,hf.2,logRay_X he hu a,hp e he⟩

/-- Main theorem of track 04. No hypothesis other than the core's critical
exponents, a positive total weight and its a.e. solution predicate. The
quantification over all unit rays is *after* choosing the representatives.
This route needs neither YoungRange nor RestrictionGain. -/
theorem weighted_solutions (E : Exponents n) (hw : 0 < E.β + E.γ)
    {z : Pair n} (hz : E.solves z) :
    ∃ U V, z.1 =ᵐ[volume] U ∧ z.2 =ᵐ[volume] V ∧
      Row ((n:ℝ)-E.α) E.β E.γ E.Q U V ∧ Row ((n:ℝ)-E.α) E.γ E.β E.P V U ∧
      PhysicalFacts E.a E.β E.P U (X ((n:ℝ)-E.α) E.γ E.Q V) ∧
      PhysicalFacts E.b E.γ E.Q V (X ((n:ℝ)-E.α) E.β E.P U) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨U,V,eu,ev,hU,hV,hu,hv⟩ := regular_of_solves E hw hz
  have hi := hz.2.1.ae_eq eu
  have hj := hz.2.2.1.ae_eq ev
  obtain ⟨hr,hs,hx,hy⟩ := symmetry_of_energy E hw hU hV hu hv hi hj
  have h (e : Space n) (he : ‖e‖ = 1) := profiles_of_radial E he hU hV hu hv hr hs hi hj
  exact ⟨U,V,eu,ev,hu,hv,physical_facts hU hu hr hx (fun e he => (h e he).1),
    physical_facts hV hv hs hy (fun e he => (h e he).2)⟩

end Finish



/-! ## The doubly restricted operator on the physical energy measures

The preceding symmetry proof uses the matched powers directly. To also obtain
the Hilbert-space certificate in §2, construct the actual kernel on the two
marginals with track 05's Schur operator. This applies even without assuming
a positive total weight, and in particular before any plane has moved. -/

section EnergyOperator
open HlsLean.Compactness
variable {l β γ P Q m : ℝ} {U V : Space n → ℝ} {e x : Space n} {D E : Set (Space n)}

def conditionalKernel (l β γ : ℝ) (U V : Space n → ℝ) (x y : Space n) :=
  ‖x‖ ^ (-β) * riesz l x y * ‖y‖ ^ (-γ) / (U x * V y)

def cutKernel (l β γ : ℝ) (U V : Space n → ℝ) (D E : Set (Space n)) (x y : Space n) :=
  (D ×ˢ E).indicator (Function.uncurry (conditionalKernel l β γ U V)) (x,y)

private lemma cut_meas (hU : Regular U) (hV : Regular V)
    (hD : MeasurableSet D) (hE : MeasurableSet E) (l β γ : ℝ) :
    Measurable (Function.uncurry (cutKernel l β γ U V D E)) := by
  have hu := hU.meas
  have hv := hV.meas
  change Measurable ((D ×ˢ E).indicator (Function.uncurry (conditionalKernel l β γ U V)))
  apply Measurable.indicator _ (hD.prod hE)
  unfold Function.uncurry conditionalKernel riesz
  fun_prop

private lemma cut_swap (l β γ : ℝ) (U V : Space n → ℝ) (D E : Set (Space n)) (x y : Space n) :
    cutKernel l γ β V U E D y x = cutKernel l β γ U V D E x y := by
  by_cases h : x ∈ D ∧ y ∈ E
  · unfold cutKernel
    rw [indicator_of_mem (show (y,x) ∈ E ×ˢ D from h.symm),
      indicator_of_mem (show (x,y) ∈ D ×ˢ E from h)]
    simp only [Function.uncurry, conditionalKernel,riesz,norm_sub_rev y x]
    ring
  · unfold cutKernel
    rw [indicator_of_notMem (show (y,x) ∉ E ×ˢ D from fun hy => h hy.symm),
      indicator_of_notMem (show (x,y) ∉ D ×ˢ E from h)]

private lemma energy_ac (U : Space n → ℝ) (p : ℝ) : energyMeasure U p ≪ volume :=
  withDensity_absolutelyContinuous _ _

private lemma energy_meas (hV : Regular V) (p : ℝ) :
    Measurable (fun x => ‖V x‖ₑ ^ p) := hV.meas.enorm.pow_const _

private lemma energy_pos [NeZero n] (hV : Regular V) (p : ℝ) : volume ≪ energyMeasure V p := by
  apply ac_withDensity_of_pos (energy_meas hV p)
  filter_upwards [volume.ae_ne (0:Space n)] with y hy
  exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr (enorm_ne_zero.mpr (hV.pos _ hy).ne')) enorm_ne_top

private lemma energy_fin (V : Space n → ℝ) (hQ : 0 < Q) :
    ∀ᵐ y ∂volume, ‖V y‖ₑ ^ (Q+1) < ∞ :=
  .of_forall fun _ => ENNReal.rpow_lt_top_of_nonneg (by positivity) enorm_ne_top

private lemma density_cancel (hU : Regular U) (hV : Regular V) (hu : Row l β γ Q U V)
    (hx : x ≠ 0) {y : Space n} (hy : y ≠ 0) :
    (‖V y‖ₑ ^ (Q+1)).toReal * conditionalKernel l β γ U V x y =
      (riesz l x y * source γ Q V y) / X l γ Q V x := by
  have hp := X_pos hU hu hx
  have hw := rpow_pos_of_pos (norm_pos_iff.mpr hx) (-β)
  have hv := hV.pos _ hy
  unfold conditionalKernel source
  rw [← ENNReal.toReal_rpow,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),
    Real.norm_of_nonneg hv.le, rpow_add_one hv.ne',hu _ hx]
  field_simp

private lemma conditional_integral [NeZero n] (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hQ : 0 < Q) (hx : x ≠ 0) (k : Space n → ℝ) :
    (∫ y, conditionalKernel l β γ U V x y * k y ∂energyMeasure V (Q+1)) =
      averageRow l γ Q V k x := by
  rw [energyMeasure, integral_withDensity_eq_integral_toReal_smul (energy_meas hV _)
    (energy_fin V hQ),averageRow, ← integral_div]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : Space n)] with y hy
  rw [smul_eq_mul,← mul_assoc,density_cancel hU hV hu hx hy,div_mul_eq_mul_div]

private lemma conditional_mass [NeZero n] (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hQ : 0 < Q) (hx : x ≠ 0) :
    (∫⁻ y, ‖conditionalKernel l β γ U V x y‖ₑ ∂energyMeasure V (Q+1)) = 1 := by
  have hi : Integrable (conditionalKernel l β γ U V x) (energyMeasure V (Q+1)) := by
    apply (integrable_withDensity_iff_integrable_smul₀' (energy_meas hV _).aemeasurable
      (energy_fin V hQ)).mpr
    refine ((row_int hU hu hx).div_const (X l γ Q V x)).congr ?_
    filter_upwards [volume.ae_ne (0:Space n)] with y hy
    exact (density_cancel hU hV hu hx hy).symm
  have he := conditional_integral hU hV hu hQ hx (fun _ => 1)
  simp only [mul_one,averageRow] at he
  have hn : ∀ᵐ y ∂energyMeasure V (Q+1),
      ‖conditionalKernel l β γ U V x y‖ = conditionalKernel l β γ U V x y := by
    apply (energy_ac _ _).ae_le
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    have hux := hU.pos _ hx
    have hvy := hV.pos _ hy
    unfold conditionalKernel riesz
    exact Real.norm_of_nonneg (by positivity)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi,integral_congr_ae hn,he]
  change ENNReal.ofReal (X l γ Q V x / X l γ Q V x) = 1
  rw [div_self (X_pos hU hu hx).ne', ENNReal.ofReal_one]

private lemma cut_mass [NeZero n] (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hQ : 0 < Q) (P : ℝ) (D E : Set (Space n)) :
    ∀ᵐ x ∂energyMeasure U (P+1),
      ∫⁻ y, ‖cutKernel l β γ U V D E x y‖ₑ ∂energyMeasure V (Q+1) ≤ 1 := by
  apply (energy_ac _ _).ae_le
  filter_upwards [volume.ae_ne (0:Space n)] with x hx
  rw [← conditional_mass hU hV hu hQ hx]
  refine lintegral_mono fun y => ?_
  by_cases h : (x,y) ∈ D ×ˢ E
  · rw [cutKernel,indicator_of_mem h]; exact le_rfl
  · rw [cutKernel,indicator_of_notMem h]; simp


private lemma transpose_cut {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Space n → Space n → ℝ} {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ}
    {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν} (hK : Measurable (Function.uncurry K))
    (hT : RepresentsGen T K) (hS : RepresentsGen S (fun y x => K x y))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ 1)
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ 1)
    (h : Lp ℝ 2 μ) :
    ContinuousLinearMap.adjoint T h = S h := by
  apply ext_inner_right ℝ
  intro g
  let F (z : Space n × Space n) := K z.1 z.2 * h z.1 * g z.2
  have hm : AEStronglyMeasurable F (μ.prod ν) :=
    (hK.aestronglyMeasurable.mul (Lp.memLp h).1.comp_fst).mul (Lp.memLp g).1.comp_snd
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hm).mpr
    refine ⟨(hS h).mono fun y hy => hy.1.mul_const (g y),?_⟩
    have hn : AEStronglyMeasurable (Function.uncurry (fun y x => ‖K x y‖)) (ν.prod μ) :=
      hK.aestronglyMeasurable.prod_swap.norm
    have hh := (Lp.memLp h).norm
    have ih := (schur_memLp hn ENNReal.one_ne_top ENNReal.one_ne_top
      (by simpa only [enorm_norm] using hcol)
      (by simpa only [enorm_norm] using hrow) (hh.toLp _)).1
    refine (ih.integrable_mul (Lp.memLp g).norm).congr (.of_forall fun y => ?_)
    change (∫ x, ‖K x y‖ * hh.toLp _ x ∂μ) * ‖g y‖ = _
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    simp only [F,norm_mul,hx]
  rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, ∫ y, F (x,y) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hT g] with x hx
      rw [Real.inner_apply,hx.2, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by dsimp only [F]; ring)
    _ = ∫ y, ∫ x, F (x,y) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hS h] with y hy
      rw [Real.inner_apply,hy.2, ← integral_mul_const]

private lemma cut_action [NeZero n] (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hQ : 0 < Q)
    {T : Lp ℝ 2 (energyMeasure V (Q+1)) →L[ℝ] Lp ℝ 2 (energyMeasure U (P+1))}
    (hT : RepresentsGen T (cutKernel l β γ U V D E))
    {k : Space n → ℝ} (hk : MemLp k 2 (energyMeasure V (Q+1)))
    (hs : ∀ y ∉ E, k y = 0) :
    ⇑(T (hk.toLp k)) =ᵐ[energyMeasure U (P+1)] D.indicator (averageRow l γ Q V k) := by
  filter_upwards [hT (hk.toLp k), (energy_ac U (P+1)).ae_le (volume.ae_ne (0:Space n))]
    with x htx hx
  rw [htx.2]
  by_cases h : x ∈ D
  · rw [indicator_of_mem h, ← conditional_integral hU hV hu hQ hx]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with y hy
    rw [hy]
    by_cases h' : y ∈ E
    · rw [cutKernel,indicator_of_mem (show (x,y) ∈ D ×ˢ E from ⟨h,h'⟩)]
      rfl
    · rw [hs y h', mul_zero,mul_zero]
  · rw [indicator_of_notMem h]
    have z (y : Space n) : cutKernel l β γ U V D E x y = 0 :=
      indicator_of_notMem (show (x,y) ∉ D ×ˢ E from fun a => h a.1) _
    simp [z]

/-- Simultaneous realization of both orientations, for arbitrary measurable cuts. -/
theorem physical_cuts [NeZero n] (hp : 0 < P) (hq : 0 < Q)
    (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (hi : MemLp U (ENNReal.ofReal (P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (Q+1)) volume)
    (hd : MeasurableSet D) (he' : MeasurableSet E) :
    ∃ T : Lp ℝ 2 (energyMeasure V (Q+1)) →L[ℝ] Lp ℝ 2 (energyMeasure U (P+1)),
      RepresentsGen T (cutKernel l β γ U V D E) ∧
      RepresentsGen (ContinuousLinearMap.adjoint T) (cutKernel l γ β V U E D) ∧ ‖T‖ ≤ 1 := by
  have : IsFiniteMeasure (energyMeasure U (P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (Q+1)) := finite_energyMeasure (by positivity) hj
  have hK := cut_meas hU hV hd he' l β γ
  have hL := cut_meas hV hU he' hd l γ β
  have hr := cut_mass hU hV hu hq P D E
  have hr' := cut_mass hV hU hv hp Q E D
  have hc : ∀ᵐ y ∂energyMeasure V (Q+1),
      ∫⁻ x, ‖cutKernel l β γ U V D E x y‖ₑ ∂energyMeasure U (P+1) ≤ 1 := by
    simp_rw [← cut_swap l β γ U V D E]
    exact hr'
  have hc' : ∀ᵐ x ∂energyMeasure U (P+1),
      ∫⁻ y, ‖cutKernel l γ β V U E D y x‖ₑ ∂energyMeasure V (Q+1) ≤ 1 := by
    simp_rw [cut_swap l β γ U V D E]
    exact hr
  let T := schurOp hK.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top hr hc
  let S := schurOp hL.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top hr' hc'
  have hT : RepresentsGen T (cutKernel l β γ U V D E) :=
    schurOp_representsGen hK.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top hr hc
  have hS : RepresentsGen S (cutKernel l γ β V U E D) :=
    schurOp_representsGen hL.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top hr' hc'
  have hS' : RepresentsGen S (fun y x => cutKernel l β γ U V D E x y) := by
    simp_rw [← cut_swap l β γ U V D E]
    exact hS
  have ht : ContinuousLinearMap.adjoint T = S :=
    ContinuousLinearMap.ext (transpose_cut hK hT hS' hr hc)
  refine ⟨T,hT,by rwa [ht],?_⟩
  simpa using norm_schurOp_le hK.aestronglyMeasurable ENNReal.one_ne_top ENNReal.one_ne_top hr hc


/-- The operator in the barrier is given by the actual two-sided restriction
of the solution coupling. The two energy measures are unnormalized, so the
common total mass cancels. If either weak plane inequality fails on a set
of positive measure, the lower bound on the squared norm is compulsory. -/
theorem physical_barrier [NeZero n] (he : ‖e‖ = 1) (hm : m < 0)
    (hl : 0 < l) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hp : 0 < P) (hq : 0 < Q)
    (hU : Regular U) (hV : Regular V)
    (hu : Row l β γ Q U V) (hv : Row l γ β P V U)
    (hi : MemLp U (ENNReal.ofReal (P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (Q+1)) volume) :
    ∃ T : Lp ℝ 2 (energyMeasure V (Q+1)) →L[ℝ] Lp ℝ 2 (energyMeasure U (P+1)),
      RepresentsGen T (cutKernel l β γ U V (bad e m U) (bad e m V)) ∧ ‖T‖ ≤ 1 ∧
      (¬ ((∀ᵐ x ∂volume.restrict (movingHalfSpace e m), U x ≤ U (reflectMovingPlane e m x)) ∧
          (∀ᵐ y ∂volume.restrict (movingHalfSpace e m), V y ≤ V (reflectMovingPlane e m y))) →
        1 ≤ max 1 P * max 1 Q * ‖T‖^2) := by
  have : IsFiniteMeasure (energyMeasure U (P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (Q+1)) := finite_energyMeasure (by positivity) hj
  obtain ⟨T,hT,hS,ht⟩ := physical_cuts hp hq hU hV hu hv hi hj
    (bad_measurable hU e m) (bad_measurable hV e m)
  refine ⟨T,hT,ht,fun hfail => ?_⟩
  let dh := defect_mem (μ := energyMeasure U (P+1)) hU hm e
  let dk := defect_mem (μ := energyMeasure V (Q+1)) hV hm e
  refine defect_barrier T (dh.toLp _) (dk.toLp _) ?_ ?_ ?_
  · filter_upwards [dh.coeFn_toLp,cut_action hU hV hu hq hT dk
      (fun y hy => indicator_of_notMem hy _)] with x hx hx'
    rw [hx,hx']
    exact pointwise_defect he hm hl hb hg hq hU hV hu x
  · filter_upwards [dk.coeFn_toLp,cut_action hV hU hv hp hS dh
      (fun x hx => indicator_of_notMem hx _)] with y hy hy'
    rw [hy,hy']
    exact pointwise_defect he hm hl hg hb hp hV hU hv y
  · by_contra! h
    exact hfail ⟨weak_of_zero he hm hU (energy_pos hU _) h.1,
      weak_of_zero he hm hV (energy_pos hV _) h.2⟩



/-! ## Smallness of the physical cut from the Stein–Weiss bound

Use the orientation with r ≤ 2. Multiplication by the correct power of the
solution identifies the marginal L^r norm with a Lebesgue norm. Then the
power lift of track 05 gives the gain q = 2(P+1)/r > 2. -/

private lemma energy_norm {t r s : ℝ} (hr : 0 < r) (ht : s*r = t)
    (hU : Regular U) {f : Space n → ℝ≥0∞} (hf : AEMeasurable f (energyMeasure U t)) :
    eLpNorm f (ENNReal.ofReal r) (energyMeasure U t) =
      eLpNorm (fun x => ‖U x‖ₑ ^ s * f x) (ENNReal.ofReal r) volume := by
  have h0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  simp only [enorm_eq_self]
  rw [energyMeasure,lintegral_withDensity_eq_lintegral_mul₀'
    (energy_meas hU t).aemeasurable (hf.pow_const r)]
  congr 1
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,ENNReal.mul_rpow_of_nonneg _ _ hr.le,← ENNReal.rpow_mul,ht]

private lemma cut_lift {α : ℝ} (hU : Regular U) (hV : Regular V)
    (D E : Set (Space n)) (β γ Q : ℝ) {x y : Space n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    ‖U x‖ₑ * (‖V y‖ₑ ^ (Q+1) * ‖cutKernel ((n:ℝ)-α) β γ U V D E x y‖ₑ) ≤
      SteinWeiss.kernel n α β γ x y * ‖V y‖ₑ ^ Q := by
  by_cases h : (x,y) ∈ D ×ˢ E
  · have hux := hU.pos _ hx
    have hvy := hV.pos _ hy
    rw [cutKernel,indicator_of_mem h]
    change _ * (_ * ‖conditionalKernel ((n:ℝ)-α) β γ U V x y‖ₑ) ≤ _
    unfold conditionalKernel riesz SteinWeiss.kernel
    rw [Real.enorm_eq_ofReal (by positivity : 0 ≤
        ‖x‖ ^ (-β) * ‖x-y‖ ^ (-((n:ℝ)-α)) * ‖y‖ ^ (-γ) / (U x * V y)),
      Real.enorm_eq_ofReal hux.le,Real.enorm_eq_ofReal hvy.le,neg_sub,
      ← ofReal_norm,← ofReal_norm,← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx), ENNReal.ofReal_rpow_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)), ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hy),
      ENNReal.ofReal_rpow_of_pos hvy,ENNReal.ofReal_rpow_of_pos hvy]
    simp only [← ENNReal.ofReal_mul (show 0 ≤ U x from hux.le),
      ← ENNReal.ofReal_mul (rpow_pos_of_pos hvy (Q+1)).le,
      ← ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg (norm_nonneg _) _)
        (rpow_nonneg (norm_nonneg _) _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _)
        (rpow_nonneg (norm_nonneg _) _)) (rpow_nonneg (norm_nonneg _) _))]
    apply ENNReal.ofReal_le_ofReal
    rw [rpow_add_one hvy.ne']
    exact le_of_eq (by field_simp)
  · rw [cutKernel,indicator_of_notMem h]
    simp

private lemma cut_strong [NeZero n] (A : Exponents n) (hU : Regular U) (hV : Regular V)
    [IsFiniteMeasure (energyMeasure U (A.P+1))] [IsFiniteMeasure (energyMeasure V (A.Q+1))] :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ D E : Set (Space n), MeasurableSet D → MeasurableSet E →
      ∀ f : Space n → ℝ≥0∞, AEMeasurable f (energyMeasure V (A.Q+1)) →
      eLpNorm (fun x => ∫⁻ y, ‖cutKernel ((n:ℝ)-A.α) A.β A.γ U V D E x y‖ₑ * f y
        ∂energyMeasure V (A.Q+1)) (ENNReal.ofReal (A.P+1)) (energyMeasure U (A.P+1)) ≤
        M * eLpNorm f (ENNReal.ofReal A.r) (energyMeasure V (A.Q+1)) := by
  have ha : Riesz.Critical (Module.finrank ℝ (Space n)) A.α A.β A.γ A.p A.r := by
    simpa only [Space,finrank_euclideanSpace_fin] using A.admissible
  obtain ⟨M,hM,hb⟩ := SteinWeiss.strong (volume : Measure (Space n)) ha
  have h : Riesz.Identities n A.α A.β A.γ A.p A.r A.P A.Q A.a A.b :=
    Riesz.steinWeiss A.admissible
  have hq := h.Q_pos
  have hp := h.P_pos
  have hqr : A.Q * A.r = A.Q+1 := by
    have : 0 < A.r-1 := sub_pos.mpr h.r_gt
    unfold Exponents.Q
    field_simp
    ring
  refine ⟨M,hM.ne,fun D E hd he f hf => ?_⟩
  let K (x y : Space n) := ‖cutKernel ((n:ℝ)-A.α) A.β A.γ U V D E x y‖ₑ
  have hk : Measurable (Function.uncurry K) := (cut_meas hU hV hd he _ _ _).enorm
  have hm := hf.mono_ac (energy_pos hV _)
  have hmf : AEMeasurable (fun x => ∫⁻ y, K x y * f y ∂energyMeasure V (A.Q+1))
      (energyMeasure U (A.P+1)) :=
    (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hk.aemeasurable hf).aemeasurable
  rw [energy_norm (by positivity : 0 < A.P+1) (one_mul _) hU hmf,
    energy_norm (zero_lt_one.trans h.r_gt) hqr hV hf]
  have hh := hb ((energy_meas hV A.Q).aemeasurable.mul hm)
  rw [show Module.finrank ℝ (Space n) = n by simp [Space]] at hh
  refine le_trans (eLpNorm_mono_enorm_ae ?_) hh
  filter_upwards [volume.ae_ne (0:Space n)] with x hx
  have hmx : Measurable (K x) := hk.comp (measurable_const.prodMk measurable_id)
  simp only [enorm_eq_self,ENNReal.rpow_one]
  have hmf' : AEMeasurable (fun y => K x y * f y) volume := hmx.aemeasurable.mul hm
  rw [energyMeasure,lintegral_withDensity_eq_lintegral_mul₀ (energy_meas hV (A.Q+1)).aemeasurable
    hmf',← lintegral_const_mul'' _ ((energy_meas hV (A.Q+1)).aemeasurable.mul hmf')]
  refine lintegral_mono_ae ?_
  filter_upwards [volume.ae_ne (0:Space n),volume.ae_ne x] with y hy hyx
  simp only [Pi.mul_apply]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (cut_lift (α := A.α) hU hV D E A.β A.γ A.Q hx hy hyx.symm) (bot_le : (0:ℝ≥0∞) ≤ f y)


/-- Simultaneous gain for every restricted energy operator. The exponent is
explicit, and the constant is independent of both measurable sets. -/
theorem gain_for_cuts [NeZero n] (A : Exponents n) (hr : A.r ≤ 2)
    (hU : Regular U) (hV : Regular V) (hu : Row ((n:ℝ)-A.α) A.β A.γ A.Q U V)
    (hi : MemLp U (ENNReal.ofReal (A.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (A.Q+1)) volume) :
    let μ := energyMeasure U (A.P+1)
    let ν := energyMeasure V (A.Q+1)
    let q := (A.P+1)*(2/A.r)
    2 < q ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ D E : Set (Space n), MeasurableSet D → MeasurableSet E →
      ∀ T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ,
        RepresentsGen T (cutKernel ((n:ℝ)-A.α) A.β A.γ U V D E) →
          ∀ f : Lp ℝ 2 ν, eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν := by
  intro μ ν q
  have h : Riesz.Identities n A.α A.β A.γ A.p A.r A.P A.Q A.a A.b := Riesz.steinWeiss A.admissible
  have hp := h.P_pos
  have hq := h.Q_pos
  have hr' := zero_lt_one.trans h.r_gt
  have ht : 1 ≤ 2/A.r := (one_le_div hr').mpr hr
  have : IsFiniteMeasure (energyMeasure U (A.P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (A.Q+1)) := finite_energyMeasure (by positivity) hj
  have hb : A.r < A.P+1 := by
    have he : A.r*A.Q = A.Q+1 := by
      have : 0 < A.r-1 := sub_pos.mpr h.r_gt
      unfold Exponents.Q
      field_simp
      ring
    exact lt_of_mul_lt_mul_right (by linarith [h.product_pos]) hq.le
  have hq2 : 2 < q := by
    unfold q
    rw [← mul_div_assoc, lt_div_iff₀ hr']
    linarith
  obtain ⟨M,hM,hbd⟩ := cut_strong A hU hV
  refine ⟨hq2,M^(1/(2/A.r)),ENNReal.rpow_ne_top_of_nonneg (by positivity) hM,
    fun D E hd he T hT f => ?_⟩
  let K := cutKernel ((n:ℝ)-A.α) A.β A.γ U V D E
  have hk : AEMeasurable (Function.uncurry (fun x y => ‖K x y‖ₑ)) (μ.prod ν) :=
    (cut_meas hU hV hd he _ _ _).enorm.aemeasurable
  have hh := row_jensen_gain hk (cut_mass hU hV hu hq A.P D E) hr'
    (show 0 < A.P+1 by positivity) (hbd D E hd he) ht (Lp.memLp f).1.aemeasurable.enorm
  rw [show A.r*(2/A.r) = 2 by field_simp,ENNReal.ofReal_ofNat,eLpNorm_enorm f] at hh
  refine le_trans (eLpNorm_mono_enorm_ae ?_) hh
  filter_upwards [hT f] with x hx
  rw [enorm_eq_self, hx.2]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  simp only [enorm_mul,K]

private lemma cut_norm {μ ν : Measure (Space n)} [IsFiniteMeasure μ]
    {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hM : M ≠ ∞)
    (hgain : ∀ f : Lp ℝ 2 ν, eLpNorm (T f) (ENNReal.ofReal q) μ ≤ M * eLpNorm f 2 ν)
    (hd : MeasurableSet D) (hT : RepresentsGen T (cutKernel l β γ U V D E)) :
    ‖T‖ ≤ M.toReal * (μ.real D)^(1/2-1/q : ℝ) := by
  have hs : 0 < 1/2-1/q := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hq)
  refine T.opNorm_le_bound (by positivity) fun f => ?_
  have h := eLpNorm_restrict_le_of_gain hq hgain hd f
  have he : D.indicator (⇑(T f)) =ᵐ[μ] ⇑(T f) := by
    filter_upwards [hT f] with x hx
    by_cases h : x ∈ D
    · exact indicator_of_mem h _
    · have z (y : Space n) : cutKernel l β γ U V D E x y = 0 :=
        indicator_of_notMem (show (x,y) ∉ D ×ˢ E from fun a => h a.1) _
      rw [indicator_of_notMem h,hx.2]
      simp only [z,zero_mul,integral_zero]
  rw [eLpNorm_congr_ae he] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg hs.le (measure_ne_top μ D)))
    (Lp.memLp f).2.ne) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow] at ht
  rw [Lp.norm_def,Lp.norm_def]
  exact ht

/-- The small-set hypothesis used in the first proof of moving planes follows
from criticality, the physical equations and the two finite energies, in the
orientation in which the input exponent is at most two. -/
theorem restriction_of_energy [NeZero n] (A : Exponents n) (hr : A.r ≤ 2)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-A.α) A.β A.γ A.Q U V) (hv : Row ((n:ℝ)-A.α) A.γ A.β A.P V U)
    (hi : MemLp U (ENNReal.ofReal (A.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (A.Q+1)) volume) :
    RestrictionGain ((n:ℝ)-A.α) A.β A.γ A.P A.Q U V
      (energyMeasure U (A.P+1)) (energyMeasure V (A.Q+1)) := by
  have h : Riesz.Identities n A.α A.β A.γ A.p A.r A.P A.Q A.a A.b := Riesz.steinWeiss A.admissible
  have hp := h.P_pos
  have hq := h.Q_pos
  have : IsFiniteMeasure (energyMeasure U (A.P+1)) := finite_energyMeasure (by positivity) hi
  obtain ⟨h2,M,hM,hg⟩ := gain_for_cuts A hr hU hV hu hi hj
  let q := (A.P+1)*(2/A.r)
  have hs : 0 < 1/2-1/q := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) h2)
  refine ⟨energy_ac _ _,energy_pos hU _,energy_pos hV _,fun η hη => ?_⟩
  have hc : Continuous (fun t : ℝ => M.toReal * t ^ (1/2-1/q : ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hs.le))
  have h0 : M.toReal * (0:ℝ)^(1/2-1/q : ℝ) < η := by rw [zero_rpow hs.ne',mul_zero]; exact hη
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.eventually (Iio_mem_nhds h0))
  refine ⟨δ,hδ,fun D E hd he hm => ?_⟩
  obtain ⟨T,hT,hS,_⟩ := physical_cuts hp hq hU hV hu hv hi hj hd he
  exact ⟨T,(cut_norm h2 hM (hg D E hd he T hT) hd hT).trans_lt
    (small (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg])),
    fun _ hk => cut_action hU hV hu hq hT hk,fun _ hk => cut_action hV hU hv hp hS hk⟩


/-- The strict critical identities put at least one orientation in the
range of the physical small-set estimate. -/
theorem restriction_or_swap [NeZero n] (A : Exponents n)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-A.α) A.β A.γ A.Q U V) (hv : Row ((n:ℝ)-A.α) A.γ A.β A.P V U)
    (hi : MemLp U (ENNReal.ofReal (A.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (A.Q+1)) volume) :
    RestrictionGain ((n:ℝ)-A.α) A.β A.γ A.P A.Q U V
      (energyMeasure U (A.P+1)) (energyMeasure V (A.Q+1)) ∨
    RestrictionGain ((n:ℝ)-A.α) A.γ A.β A.Q A.P V U
      (energyMeasure V (A.Q+1)) (energyMeasure U (A.P+1)) := by
  rcases min_lt_iff.mp (Riesz.steinWeiss A.admissible).below_two with hp|hr
  · let A' : Exponents n := ⟨A.α,A.γ,A.β,A.r,A.p,A.admissible.swap⟩
    exact Or.inr (restriction_of_energy A' hp.le hV hU hv hu hj hi)
  · exact Or.inl (restriction_of_energy A hr.le hU hV hu hv hi hj)

/-- Plane-by-plane conclusion via the L² barrier. The independent matched-power
proof above gives the same comparison using a single bad-set energy. -/
theorem strict_planes_of_energy [NeZero n] (A : Exponents n) (hw : 0 < A.β+A.γ)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-A.α) A.β A.γ A.Q U V) (hv : Row ((n:ℝ)-A.α) A.γ A.β A.P V U)
    (hi : MemLp U (ENNReal.ofReal (A.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (A.Q+1)) volume) :
    ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0,
      (Strict e m (X ((n:ℝ)-A.α) A.γ A.Q V) ∧ Strict e m U) ∧
      (Strict e m (X ((n:ℝ)-A.α) A.β A.P U) ∧ Strict e m V) := by
  have h : Riesz.Identities n A.α A.β A.γ A.p A.r A.P A.Q A.a A.b := Riesz.steinWeiss A.admissible
  have hp := h.P_pos
  have hq := h.Q_pos
  have : IsFiniteMeasure (energyMeasure U (A.P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (A.Q+1)) := finite_energyMeasure (by positivity) hj
  have hl := sub_pos.mpr A.admissible.subdim
  intro e he m hm
  rcases restriction_or_swap A hU hV hu hv hi hj with hC|hC
  · exact all_planes hl A.admissible.left A.admissible.right hw hp hq hU hV hu hv hC he hm
  · exact (all_planes hl A.admissible.right A.admissible.left (by linarith) hq hp hV hU hv hu
      hC he hm).symm

end EnergyOperator


-- Audit of this module.
#print axioms step
#print axioms bootstrap_terminates
#print axioms bootstrap
#print axioms relative_power
#print axioms R
#print axioms M
#print axioms weight
#print axioms D
#print axioms R_le_nM
#print axioms integrable_past
#print axioms M_le_D
#print axioms D_shift
#print axioms hasDerivAt_D
#print axioms reflectedIntegrand
#print axioms reflection_identity
#print axioms defect_barrier
#print axioms surface
#print axioms model
#print axioms B
#print axioms polar_log
#print axioms potential_comparison
#print axioms cylinder_comparison
#print axioms cylinder_source
#print axioms critical_bootstrap
#print axioms Regular
#print axioms source
#print axioms X
#print axioms Row
#print axioms Valid
#print axioms bad
#print axioms defect
#print axioms averageRow
#print axioms Strict
#print axioms pointwise_defect
#print axioms RestrictionGain
#print axioms bad_tendsto_atBot
#print axioms bad_tendsto_at_strict
#print axioms continuation
#print axioms all_planes
#print axioms symmetry
#print axioms RadialStrict
#print axioms strict_off_origin
#print axioms moving_planes
#print axioms ray
#print axioms radial_fields
#print axioms translate_kernel
#print axioms lag
#print axioms uniform_lag
#print axioms vanishing_of_uniform_energy
#print axioms recip
#print axioms YoungRange
#print axioms weighted_bounded
#print axioms weighted_C0
#print axioms lag_C1
#print axioms Modulus
#print axioms Improves
#print axioms RelativeLip
#print axioms integrable_source_deriv
#print axioms Separated
#print axioms Window
#print axioms coupled_bound
#print axioms regularity
#print axioms off_origin_C1
#print axioms angularMass
#print axioms sphericalLag
#print axioms sphericalLag_nonneg
#print axioms sphericalLag_separated
#print axioms window_of_comparison
#print axioms B_eq_lag
#print axioms logRay
#print axioms radial_row
#print axioms kernel_of_row
#print axioms radial_regularity
#print axioms window_power_transfer
#print axioms HasMoment
#print axioms source_integrable_of_energy
#print axioms moment_of_row
#print axioms physical_energy
#print axioms radial_all_powers
#print axioms loss
#print axioms physical_power_defect
#print axioms energyMeasure
#print axioms symmetry_of_energy
#print axioms regular_of_solves
#print axioms logRay_X
#print axioms ProfileFacts
#print axioms profiles_of_radial
#print axioms PhysicalFacts
#print axioms weighted_solutions
#print axioms conditionalKernel
#print axioms cutKernel
#print axioms physical_cuts
#print axioms physical_barrier
#print axioms gain_for_cuts
#print axioms restriction_of_energy
#print axioms restriction_or_swap
#print axioms strict_planes_of_energy

end HlsLean.MovingPlanes

