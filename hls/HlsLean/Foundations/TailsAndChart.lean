import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.MovingPlanesReg
import Scout3.Bridges
import Scout3.PhysParam
import Scout3.NormPower
import Scout3.Integration
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Two-ended tails and the two-function continuation chart

The orientation is outward on each end. In the physical coordinate t the kernel in
the first row is G(t-s), and in the second row it is G(s-t). The cutoffs are frozen
at the reference parameters. No pointwise derivative at an infinite endpoint is used.

`solutionOfPolarEnergy` supplies the two endpoint fields of `Secant.Solution`.
`compact_tails` gives sharp two-sided bounds on compact solution families.
`positive_root` derives spatial regularity and removes the multiplier.
`subcritical_halfLine` constructs the physical chart along a subcritical Haar
path given the zeroth-order identification `RadialLaw` and `ChartEstimates`
at the spectral locus. The open analytic step is to verify the scalar derivative
estimates for the normalized rows and phase on an ambient open neighborhood.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace InnerProduct
namespace HlsLean.TailsAndChart
open Real (exp)

/-! ## Tilt, resonance and strict return -/

/-- The integral, without a division at the resonant parameter. -/
def J (ζ x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, exp (ζ * y)

theorem continuous_J : Continuous (fun p : ℝ × ℝ => J p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun y => exp (p.1 * y))
    (by unfold Function.uncurry; fun_prop) continuous_snd

theorem J_deriv (ζ x : ℝ) : HasDerivAt (J ζ) (exp (ζ * x)) x := by
  have hc : Continuous fun y : ℝ => exp (ζ * y) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

@[simp] theorem J_resonant (x : ℝ) : J 0 x = x := by simp [J]

theorem J_nonneg (ζ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ J ζ x :=
  intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le

theorem exp_eq_one_add_J (ζ x : ℝ) : exp (ζ*x) = 1 + ζ * J ζ x := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) exp ζ
  rw [smul_eq_mul, mul_zero, integral_exp, Real.exp_zero] at h
  unfold J
  linarith

theorem J_closed {ζ : ℝ} (hz : ζ ≠ 0) (x : ℝ) : J ζ x = (exp (ζ*x) - 1) / ζ := by
  apply (eq_div_iff hz).2
  rw [mul_comm]
  linarith [exp_eq_one_add_J ζ x]

/-- Both constants remain uniform as the exponent crosses zero. -/
theorem J_sandwich {K ζ x : ℝ} (hk : 1 ≤ K) (hz : ζ ≤ K) (hx : 0 ≤ x) :
    exp (max ζ 0 * x) ≤ K * (1 + J ζ x) ∧
    1 + J ζ x ≤ (1+x) * exp (max ζ 0 * x) := by
  have hj := J_nonneg ζ hx
  have hp := Real.one_le_exp (mul_nonneg (le_max_right ζ 0) hx)
  constructor
  · rcases le_total ζ 0 with h|h
    · rw [max_eq_right h, zero_mul, Real.exp_zero, mul_add, mul_one]
      exact hk.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hk) hj))
    · rw [max_eq_left h, exp_eq_one_add_J, mul_add, mul_one]
      exact add_le_add hk (mul_le_mul_of_nonneg_right hz hj)
  · have ha : J ζ x ≤ ∫ _ : ℝ in (0 : ℝ)..x, exp (max ζ 0 * x) := by
      apply intervalIntegral.integral_mono_on hx
        ((show Continuous (fun y : ℝ => exp (ζ*y)) by fun_prop).intervalIntegrable _ _)
        intervalIntegrable_const
      intro y hy
      exact Real.exp_le_exp.mpr (mul_le_mul (le_max_left _ _) hy.2 hy.1 (le_max_right _ _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ha
    rw [add_mul, one_mul]
    exact add_le_add hp ha

/-- The corrected outward model. The other profile has rate b before multiplication. -/
def tail (d b x : ℝ) := exp (-d * x) * (1 + J (d-b) x)

@[simp] theorem tail_resonant (d x : ℝ) : tail d d x = exp (-d*x) * (1+x) := by
  simp [tail]

theorem tail_sandwich {K d b x : ℝ} (hk : 1 ≤ K) (hz : d-b ≤ K) (hx : 0 ≤ x) :
    exp (-(min d b)*x) ≤ K * tail d b x ∧
    tail d b x ≤ (1+x) * exp (-(min d b)*x) := by
  have he : exp (-(min d b)*x) = exp (-d*x) * exp (max (d-b) 0 * x) := by
    rw [← Real.exp_add, ← add_mul]
    congr 2
    rcases le_total d b with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  obtain ⟨hl,hu⟩ := J_sandwich hk hz hx
  unfold tail
  rw [he, mul_left_comm K, mul_left_comm (1+x)]
  exact ⟨mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le⟩

theorem tail_tendsto {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    Tendsto (tail d b) atTop (𝓝 0) := by
  have ht (k : ℝ) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ (lt_min hd hb)
  have h : Tendsto (fun x => (1 + x) * exp (-(min d b)*x)) atTop (𝓝 0) := by
    simpa [add_mul] using (ht 0).add (ht 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (J_nonneg _ hx))
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact (tail_sandwich (le_max_left 1 (d-b)) (le_max_right _ _) hx).2

/-- A marked arrow has strictly faster return, also when m*c = d. -/
theorem strict_return {ℓ m c d : ℝ} (hc : 0 < c)
    (hprod : 1 < ℓ*m) (hmark : m*c ≤ d) : c < ℓ * min d (m*c) := by
  rw [min_eq_right hmark, ← mul_assoc]
  simpa using mul_lt_mul_of_pos_right hprod hc

/-! ## The two limits in Secant.Solution from the physical energy -/

/-- Polar density, up to the constant surface area. -/
def radialMeasure (n : ℝ) : Measure ℝ :=
  volume.withDensity (fun r : ℝ => ENNReal.ofReal (r ^ (n-1)))

theorem cylinder_energy {n β m a : ℝ} {X : Secant.Profile}
    (h : Secant.Energy (radialMeasure n) β m X) (hn : n = (a+β)*(m+1))
    (hx : Secant.Decreasing X) :
    Integrable (fun t => Secant.cylinder a X t ^ (m+1)) := by
  have hi := h.2
  unfold IntegrableOn radialMeasure at hi
  rw [restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := exp) (f' := exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun r => (ENNReal.ofReal (r ^ (n-1))).toReal • Secant.physical β X r ^ (m+1))
  rw [image_univ, Real.range_exp, integrableOn_univ] at hj
  apply (hj.mp hi).congr
  filter_upwards with t
  have ht := Real.exp_pos t
  have hX := hx.1 _ ht
  simp only [Secant.cylinder, Secant.physical, Secant.factor, smul_eq_mul,
    abs_of_pos ht, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.mul_rpow (Real.exp_pos _).le hX.le,
    ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  rw [hn]
  congr 2
  ring

/-- A unit interval immediately to the left controls the point value, even at a jump. -/
theorem cylinder_limits {a p : ℝ} {X : Secant.Profile} (ha : 0 < a) (hp : 0 < p)
    (hx : Secant.Decreasing X) (hi : Integrable (fun t => Secant.cylinder a X t ^ p)) :
    Tendsto (Secant.cylinder a X) atBot (𝓝 0) ∧
    Tendsto (Secant.cylinder a X) atTop (𝓝 0) := by
  let f := fun t => Secant.cylinder a X t ^ p
  have hpos (t : ℝ) : 0 < Secant.cylinder a X t :=
    mul_pos (Real.exp_pos _) (hx.1 _ (Real.exp_pos _))
  have le (t : ℝ) : (exp (-a) * Secant.cylinder a X t) ^ p ≤ ∫ y in t-1..t, f y := by
    have h := intervalIntegral.integral_mono_on (show t-1 ≤ t by linarith)
      (intervalIntegrable_const (c := (exp (-a) * Secant.cylinder a X t)^p))
      hi.intervalIntegrable (μ := volume) (by
        intro y hy
        refine Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (hpos t)).le ?_ hp.le
        unfold Secant.cylinder
        rw [← mul_assoc, ← Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.1]))
          (hx.2 (Real.exp_pos y) (Real.exp_pos t) (Real.exp_le_exp.mpr hy.2))
          (hx.1 _ (Real.exp_pos t)).le (Real.exp_pos _).le)
    simpa [intervalIntegral.integral_const, smul_eq_mul, f] using h
  have aux {l : Filter ℝ} (h : Tendsto (fun t => ∫ y in t-1..t, f y) l (𝓝 0)) :
      Tendsto (Secant.cylinder a X) l (𝓝 0) := by
    have hs : Tendsto (fun t => (exp (-a) * Secant.cylinder a X t) ^ p) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun t => Real.rpow_nonneg (mul_pos (Real.exp_pos _) (hpos t)).le _) le
    have hr := ((Real.continuousAt_rpow_const 0 p⁻¹ (Or.inr (inv_nonneg.mpr hp.le))).tendsto.comp
      hs).const_mul (exp a)
    simpa only [Function.comp_def, Real.rpow_rpow_inv (mul_pos (Real.exp_pos _) (hpos _)).le hp.ne',
      Real.zero_rpow (inv_ne_zero hp.ne'), mul_zero, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul] using hr
  constructor
  · apply aux
    have hs : Tendsto (fun t : ℝ => t-1) atBot atBot :=
      tendsto_atBot_add_const_right _ (-1) tendsto_id
    have H := (tendsto_integral_Iic_zero (f := f) (μ := volume) (tendsto_id (α := ℝ))).sub
      (tendsto_integral_Iic_zero (f := f) (μ := volume) hs)
    rw [sub_zero] at H
    exact H.congr fun t => intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  · apply aux
    have hs : Tendsto (fun t : ℝ => t-1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_id
    have H := (tendsto_integral_Ioi_zero (f := f) (μ := volume) hs).sub
      (tendsto_integral_Ioi_zero (f := f) (μ := volume) tendsto_id)
    rw [sub_zero] at H
    exact H.congr fun t => intervalIntegral.integral_Ioi_sub_Ioi hi.integrableOn (by linarith)

/-- Fills both tail fields without a decay, continuity or regularity hypothesis. -/
def solutionOfEnergy {π : Secant.Parameters} {X Y : Secant.Profile} {n : ℝ}
    (hμ : π.T.μ = radialMeasure n) (hn : n = (π.A + π.β) * (π.P + 1))
    (hx : Secant.Decreasing X) (hy : Secant.Decreasing Y)
    (ex : ∀ h, Secant.Equation π.T (Secant.source π.γ π.Q (Secant.dilate π.B h Y))
      (Secant.dilate π.A h X))
    (ey : ∀ h, Secant.Equation π.T (Secant.source π.β π.P (Secant.dilate π.A h X))
      (Secant.dilate π.B h Y))
    (ux : ∀ h, Secant.Energy π.T.μ π.β π.P (Secant.dilate π.A h X))
    (uy : ∀ h, Secant.Energy π.T.μ π.γ π.Q (Secant.dilate π.B h Y)) : Secant.Solution π := by
  have he := ux 0
  rw [Secant.dilate_zero, hμ] at he
  have ht := cylinder_limits π.a (show 0 < π.P+1 by linarith [π.p]) hx (cylinder_energy he hn hx)
  exact ⟨X,Y,hx,hy,ex,ey,ux,uy,ht.1,ht.2⟩

/-! ## Frozen marks. true denotes the left end or the first output, respectively. -/

abbrev Raw := (ℝ → ℝ) × (ℝ → ℝ)
abbrev X := C(EReal, ℝ) × C(EReal, ℝ)
abbrev Marks := Bool → Option Bool

/-- Entries of the cylinder equation in one ambient parameter chart. -/
structure Cylinder where
  A : ℝ
  B : ℝ
  P : ℝ
  Q : ℝ
  G : ℝ → ℝ

def mark (P Q c d : ℝ) : Option Bool :=
  if Q*d ≤ c then some true else if P*c ≤ d then some false else none

def frozen (p : Cylinder) : Marks :=
  fun e => if e then mark p.P p.Q p.A p.B else mark p.P p.Q p.B p.A

theorem mark_iff {P Q c d : ℝ} (hp : 0 < P) (hd : 0 < d) (hpq : 1 < P*Q) :
    (mark P Q c d = some true ↔ Q*d ≤ c) ∧ (mark P Q c d = some false ↔ P*c ≤ d) := by
  by_cases h : Q*d ≤ c
  · have he := strict_return hd hpq h
    rw [min_eq_right h] at he
    have hn : d < P*c := by
      exact he.trans_le (mul_le_mul_of_nonneg_left h hp.le)
    simp [mark, h, not_le.mpr hn]
  · simp [mark,h]

def χ (a : Marks) (i e : Bool) (t : ℝ) : ℝ :=
  if a e = some i then Real.smoothTransition (if e then -t else t) else 0

theorem χ_cont (a : Marks) (i e : Bool) : Continuous (χ a i e) := by
  unfold χ
  by_cases h : a e = some i
  · cases e <;> simp only [h,ite_true,Bool.false_eq_true,ite_false]
    · exact Real.smoothTransition.continuous
    · exact Real.smoothTransition.continuous.comp continuous_neg
  · simp only [ite_eq_right h]
    exact continuous_const

theorem cutoff_disjoint {a : Marks} {i e : Bool} {t : ℝ} (h : χ a i e t ≠ 0)
    (f : Bool) : χ a (!i) f t = 0 := by
  unfold χ at *
  split at h
  · rename_i he
    split
    · rename_i hf
      have hne : e ≠ f := by
        rintro rfl
        rw [he] at hf
        cases i <;> contradiction
      apply Real.smoothTransition.zero_of_nonpos
      have hp := lt_of_not_ge (mt Real.smoothTransition.zero_of_nonpos h)
      cases e <;> cases f <;> simp_all <;> linarith
    · rfl
  · contradiction

def ψ (t : ℝ) := exp (2*t) / (1 + exp (2*t))
def ψ' (t : ℝ) := 2 * exp (2*t) / (1 + exp (2*t))^2

/-- The two rows use the same lag measure. This convention makes adjointness literal. -/
def conv (G f : ℝ → ℝ) (t : ℝ) := ∫ z, G z * f (t-z)
def convRev (G f : ℝ → ℝ) (t : ℝ) := ∫ z, G z * f (t+z)

def T (p : Cylinder) (ξ : ℝ) (Z : Raw) : Raw :=
  (fun t => exp (ξ * ψ t) * conv p.G (fun y => Z.2 y ^ p.Q) t,
   convRev p.G (fun y => Z.1 y ^ p.P))

/-- Cut off the input and output on the *same* end, then add the two contributions. -/
def cutRow (a : Marks) (i : Bool) (G : ℝ → ℝ) (m : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  let y := fun z => if i then t-z else t+z
  let term := fun e => χ a i e t * ∫ z, G z * (χ a i e (y z) * F (y z) ^ m)
  term true + term false

def N (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) : Raw :=
  (fun t => exp (ξ * ψ t) * cutRow a true p.G p.Q Z.2 t, cutRow a false p.G p.P Z.1)

def S (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) := T p ξ Z - N a p ξ Z

private theorem cutRow_zero {a : Marks} {i e : Bool} {t : ℝ} (h : χ a i e t ≠ 0)
    (G : ℝ → ℝ) (m : ℝ) (F : ℝ → ℝ) : cutRow a (!i) G m F t = 0 := by
  simp only [cutRow, cutoff_disjoint h, zero_mul, add_zero]

private theorem cutRow_congr {a : Marks} {i : Bool} {F H : ℝ → ℝ}
    (h : ∀ e t, χ a i e t ≠ 0 → F t = H t) (G : ℝ → ℝ) (m t : ℝ) :
    cutRow a i G m F t = cutRow a i G m H t := by
  have he (e : Bool) (y : ℝ) : χ a i e y * F y ^ m = χ a i e y * H y ^ m := by
    by_cases hn : χ a i e y = 0
    · simp [hn]
    · rw [h e y hn]
  simp only [cutRow, he]

private theorem N_shift (a : Marks) (p : Cylinder) (ξ r : ℝ) (Z : Raw) :
    N a p ξ (Z + r • N a p ξ Z) = N a p ξ Z := by
  apply Prod.ext
  · funext t
    refine congrArg (exp (ξ * ψ t) * ·) (cutRow_congr ?_ p.G p.Q t)
    intro e y h
    have hz : (N a p ξ Z).2 y = 0 := cutRow_zero h _ _ _
    change Z.2 y + r * (N a p ξ Z).2 y = Z.2 y
    rw [hz,mul_zero,add_zero]
  · funext t
    refine cutRow_congr ?_ p.G p.P t
    intro e y h
    have hz : (N a p ξ Z).1 y = 0 := by
      change exp (ξ*ψ y) * cutRow a (!false) p.G p.Q Z.2 y = 0
      rw [cutRow_zero h,mul_zero]
    change Z.1 y + r * (N a p ξ Z).1 y = Z.1 y
    rw [hz,mul_zero,add_zero]

theorem N_add (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) :
    N a p ξ (Z + N a p ξ Z) = N a p ξ Z := by simpa using N_shift a p ξ 1 Z

theorem N_sub (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) :
    N a p ξ (Z - N a p ξ Z) = N a p ξ Z := by
  simpa [sub_eq_add_neg] using N_shift a p ξ (-1) Z

def weight (a b t : ℝ) := exp (-a * max (-t) 0 - b * max t 0)
def W (p : Cylinder) (z : X) : Raw :=
  (fun t => weight p.A p.B t * z.1 t, fun t => weight p.B p.A t * z.2 t)

private theorem finite_ext {f g : C(EReal,ℝ)} (h : ∀ t : ℝ, f t = g t) : f = g := by
  ext y
  induction y using EReal.rec with
  | bot =>
    exact tendsto_nhds_unique ((f.continuous.tendsto _).comp EReal.tendsto_coe_atBot)
      (((g.continuous.tendsto _).comp EReal.tendsto_coe_atBot).congr (fun t => (h t).symm))
  | coe t => exact h t
  | top =>
    exact tendsto_nhds_unique ((f.continuous.tendsto _).comp EReal.tendsto_coe_atTop)
      (((g.continuous.tendsto _).comp EReal.tendsto_coe_atTop).congr (fun t => (h t).symm))

theorem W_injective (p : Cylinder) : Function.Injective (W p) := by
  intro z w h
  apply Prod.ext <;> apply finite_ext <;> intro t
  · exact mul_left_cancel₀ (show weight p.A p.B t ≠ 0 from (Real.exp_pos _).ne')
      (congrFun (congrArg Prod.fst h) t)
  · exact mul_left_cancel₀ (show weight p.B p.A t ≠ 0 from (Real.exp_pos _).ne')
      (congrFun (congrArg Prod.snd h) t)

def reconstruct (a : Marks) (p : Cylinder) (ξ : ℝ) (z : X) :=
  W p z + N a p ξ (W p z)

/-- The core equivalence, before choosing an extension to the compactification. -/
theorem split_iff (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) (z : X) :
    Z = T p ξ Z ∧ W p z = S a p ξ Z ↔
    Z = reconstruct a p ξ z ∧ W p z = S a p ξ (reconstruct a p ξ z) := by
  have H : Z = T p ξ Z → S a p ξ Z = Z - N a p ξ Z := fun h =>
    congrArg (· - N a p ξ Z) h.symm
  constructor
  · rintro ⟨hz,hw⟩
    have he : Z = reconstruct a p ξ z := by
      rw [reconstruct, hw, H hz, N_sub, sub_add_cancel]
    exact ⟨he, he ▸ hw⟩
  · rintro ⟨rfl,h⟩
    refine ⟨?_,h⟩
    unfold S reconstruct at h
    rw [N_add, eq_sub_iff_add_eq] at h
    exact h

/-- Normalize on the weighted range. The zero extension outside the range
cannot produce a positive reconstructed root, as shown in root_centered. -/
def coordinates (p : Cylinder) (U : Raw) : X := by
  classical
  exact if h : U ∈ range (W p) then h.choose else 0

theorem W_coordinates (p : Cylinder) {U : Raw} (hu : U ∈ range (W p)) :
    W p (coordinates p U) = U := by
  simp only [coordinates,dite_eq_left hu]
  exact hu.choose_spec

def Φ (a : Marks) (p : Cylinder) (ξ : ℝ) (z : X) :=
  coordinates p (S a p ξ (reconstruct a p ξ z))

theorem reconstruction_iff (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw) (z : X)
    (hr : S a p ξ (reconstruct a p ξ z) ∈ range (W p)) :
    Z = T p ξ Z ∧ W p z = S a p ξ Z ↔
    Z = reconstruct a p ξ z ∧ z = Φ a p ξ z := by
  rw [split_iff]
  have hw := W_coordinates p hr
  exact and_congr_right fun _ => ⟨fun h => W_injective p (h.trans hw.symm),
    fun h => (congrArg (W p) h).trans hw⟩

theorem fixed_iff (a : Marks) (p : Cylinder) (ξ : ℝ) (Z : Raw)
    (hr : S a p ξ Z ∈ range (W p)) :
    Z = T p ξ Z ↔ ∃ z : X, Z = reconstruct a p ξ z ∧ z = Φ a p ξ z := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := hr
    obtain ⟨h₁,h₂⟩ := (split_iff a p ξ Z z).mp ⟨h,hz⟩
    refine ⟨z,h₁,?_⟩
    unfold Φ
    rw [← h₂]
    exact W_injective p (W_coordinates p (U := W p z) ⟨z,rfl⟩).symm
  · rintro ⟨z,hz,he⟩
    exact ((reconstruction_iff a p ξ Z z (hz ▸ hr)).mpr ⟨hz,he⟩).1

/-- Pointwise strict positivity on the compactified line gives one positive
margin for a whole ball in the sup norm. -/
theorem positive_ball {z : X} (hz : ∀ t, 0 < z.1 t ∧ 0 < z.2 t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (z.1.continuous.min z.2.continuous).continuousOn
  let δ := min (z.1 t) (z.2 t) / 2
  have hδ : 0 < δ := half_pos (lt_min (hz t).1 (hz t).2)
  refine ⟨δ, hδ, fun w hw s => ?_⟩
  have h : 2*δ ≤ min (z.1 s) (z.2 s) := by
    unfold δ
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ht (mem_univ s)
  have hb : max (dist w.1 z.1) (dist w.2 z.2) < δ := hw
  have h₁ := (ContinuousMap.dist_apply_le_dist (f := w.1) (g := z.1) s).trans_lt (max_lt_iff.mp hb).1
  have h₂ := (ContinuousMap.dist_apply_le_dist (f := w.2) (g := z.2) s).trans_lt (max_lt_iff.mp hb).2
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  exact ⟨by linarith [(le_min_iff.mp h).1], by linarith [(le_min_iff.mp h).2]⟩

/-! ## Translation invariance on the cylinder -/

/-- Integrability in both variables is obtained before interchanging the two integrals. -/
theorem translation_identity {G f g : ℝ → ℝ} {B C : ℝ}
    (hG : Integrable G) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfb : ∀ t, ‖f t‖ ≤ B) (hgb : ∀ t, ‖g t‖ ≤ C)
    (hfi : Integrable f) (hf' : Integrable (deriv f)) (hg' : Integrable (deriv g)) :
    (∫ t, deriv f t * conv G g t) + (∫ t, deriv g t * convRev G f t) = 0 := by
  let L := fun t z => deriv f t * G z * g (t-z)
  let R := fun t z => deriv g t * G z * f (t+z)
  have iL : Integrable (Function.uncurry L) (volume.prod volume) :=
    (hf'.mul_prod hG).mul_bdd
      (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => hgb (p.1-p.2))
  have iR : Integrable (Function.uncurry R) (volume.prod volume) :=
    (hg'.mul_prod hG).mul_bdd
      (hf.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => hfb (p.1+p.2))
  have hL (t : ℝ) : deriv f t * conv G g t = ∫ z, L t z := by
    simp only [conv, L, mul_assoc, integral_const_mul]
  have hR (t : ℝ) : deriv g t * convRev G f t = ∫ z, R t z := by
    simp only [convRev, R, mul_assoc, integral_const_mul]
  simp_rw [hL,hR]
  rw [integral_integral_swap iL, integral_integral_swap iR,
    ← integral_add (f := fun z => ∫ t, L t z) (g := fun z => ∫ t, R t z)
      iL.integral_prod_right iR.integral_prod_right]
  have hzero (z : ℝ) : (∫ t, L t z) + (∫ t, R t z) = 0 := by
    have il : Integrable (fun t => L t z) :=
      (hf'.mul_const (G z)).mul_bdd
        (hg.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun t => hgb (t-z))
    have ir : Integrable (fun t => R (t-z) z) := by
      simpa only [Function.comp_apply, id_eq, R, sub_add_cancel] using
        (((hg'.comp_sub_right z).mul_const (G z)).mul_bdd hf.continuous.aestronglyMeasurable
          (ae_of_all _ hfb))
    rw [← integral_sub_right_eq_self (fun t => R t z) z, ← integral_add il ir]
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun t => f t * G z * g (t-z)) ?_ (il.add ir)
      ((hfi.mul_const (G z)).mul_bdd
        (hg.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun t => hgb (t-z)))
    intro t
    have hd := ((hf t).hasDerivAt.mul_const (G z)).mul
      ((hg (t-z)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const z))
    refine hd.congr_deriv ?_
    simp only [L,R,sub_add_cancel,Function.comp_apply,mul_one]
    ring
  simp_rw [hzero, integral_zero]

theorem ψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
  have he := ((hasDerivAt_id' t).const_mul 2).exp
  have hn : 1 + exp (2*t) ≠ 0 := by positivity
  refine (he.div (he.const_add 1) hn).congr_deriv ?_
  unfold ψ'
  ring

theorem ψ_bounds (t : ℝ) : 0 < ψ t ∧ ψ t ≤ 1 ∧ 0 < ψ' t ∧ ψ' t ≤ 2 := by
  have h := Real.exp_pos (2*t)
  unfold ψ ψ'
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (exp (2*t))]

def power (p : ℝ) (f : ℝ → ℝ) := fun t => f t ^ p

/-- Analytic data used for integration by parts. No equation or spectral assumption. -/
structure Regular (p : ℝ) (u : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < u t
  diff : Differentiable ℝ u
  bdd : ∃ B, ∀ t, ‖u t‖ ≤ B
  source : Integrable (power p u)
  deriv : Integrable (_root_.deriv (power p u))

variable {p : ℝ} {u : ℝ → ℝ}

theorem Regular.power_diff (h : Regular p u) (b : ℝ) : Differentiable ℝ (power b u) :=
  fun t => ((h.diff t).hasDerivAt.rpow_const (p := b) (Or.inl (h.pos t).ne')).differentiableAt

theorem Regular.source_bdd (h : Regular p u) (hp : 0 < p) : ∃ B, ∀ t, ‖power p u t‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.bdd
  refine ⟨B^p, fun t => ?_⟩
  unfold power
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.pos t).le _)]
  exact Real.rpow_le_rpow (h.pos t).le ((le_abs_self _).trans (hB t)) hp.le

theorem Regular.energy (h : Regular p u) : Integrable (power (p+1) u) := by
  obtain ⟨B,hB⟩ := h.bdd
  apply (h.source.mul_bdd h.diff.continuous.aestronglyMeasurable (ae_of_all _ hB)).congr
  filter_upwards with t
  exact (Real.rpow_add_one (h.pos t).ne' p).symm

/-- Weighted source pairing. The same computation with w = ψ handles the
infinitesimal multiplier and with w = exp (-ξ ψ) the nonlinear one. -/
theorem source_pairing (h : Regular p u) (hp : 0 < p)
    {w w' : ℝ → ℝ} {M N₁ : ℝ} (hd : ∀ t, HasDerivAt w (w' t) t)
    (hb : ∀ t, ‖w t‖ ≤ M) (hb' : ∀ t, ‖w' t‖ ≤ N₁) (hc' : Continuous w') :
    (∫ t, deriv (power p u) t * (w t * u t)) =
      -(p/(p+1)) * ∫ t, w' t * power (p+1) u t := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨B,hB⟩ := h.bdd
  have il : Integrable (fun t => deriv (power p u) t * (w t * u t)) := h.deriv.mul_bdd (hw.mul h.diff.continuous).aestronglyMeasurable
    (c := M*B) (ae_of_all _ fun t => (norm_mul_le _ _).trans
      (mul_le_mul (hb t) (hB t) (norm_nonneg _) ((norm_nonneg _).trans (hb t))))
  have ir := h.energy.bdd_mul hc'.aestronglyMeasurable (ae_of_all _ hb')
  rw [neg_mul, eq_neg_iff_add_eq_zero, ← integral_const_mul, ← integral_add il (ir.const_mul _)]
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => p/(p+1) * (w t * power (p+1) u t)) ?_ (il.add (ir.const_mul _))
    ((h.energy.bdd_mul hw.aestronglyMeasurable (ae_of_all _ hb)).const_mul _)
  intro t
  have h₀ := h.pos t
  have hu := (h.diff t).hasDerivAt
  have he : deriv (power p u) t = deriv u t * p * u t ^ (p-1) :=
    (hu.rpow_const (Or.inl h₀.ne')).deriv
  have H := ((hd t).mul (hu.rpow_const (p := p+1) (Or.inl h₀.ne'))).const_mul (p/(p+1))
  refine H.congr_deriv ?_
  rw [he, add_sub_cancel_right, Real.rpow_sub_one h₀.ne']
  unfold power
  field_simp
  ring

def tiltψ (ξ t : ℝ) := exp (-ξ * ψ t)
def density (ξ t : ℝ) := ψ' t * tiltψ ξ t

theorem density_bounds (ξ t : ℝ) : 0 < density ξ t ∧ density ξ t ≤ 2 * exp |ξ| := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ψ_bounds t
  have hw : tiltψ ξ t ≤ exp |ξ| := Real.exp_le_exp.mpr (calc
    -ξ * ψ t ≤ |ξ| * 1 := mul_le_mul (neg_le_abs _) h₂ h₁.le (abs_nonneg _)
    _ = |ξ| := mul_one _)
  exact ⟨mul_pos h₃ (Real.exp_pos _), mul_le_mul h₄ hw (Real.exp_pos _).le (by norm_num)⟩

theorem density_continuous (ξ : ℝ) : Continuous (density ξ) := by
  unfold density tiltψ ψ' ψ
  fun_prop (disch := intro t; positivity)

theorem pairing_positive (h : Regular p u) (ξ : ℝ) :
    0 < ∫ t, density ξ t * power (p+1) u t := by
  have hd := density_continuous ξ
  have hi := h.energy.bdd_mul hd.aestronglyMeasurable (c := 2 * exp |ξ|)
    (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (density_bounds ξ t).1.le]
      exact (density_bounds ξ t).2)
  have hp (t : ℝ) := mul_pos (density_bounds ξ t).1 (Real.rpow_pos_of_pos (h.pos t) (p+1))
  exact integral_pos_of_integrable_nonneg_nonzero (hd.mul (h.power_diff (p+1)).continuous)
    hi (fun t => (hp t).le) (hp 0).ne'

theorem pairing_negative (h : Regular p u) (hp : 0 < p) :
    (∫ t, deriv (power p u) t * (ψ t * u t)) < 0 := by
  have hs : Continuous ψ' := by
    unfold ψ'
    fun_prop (disch := intro t; positivity)
  rw [source_pairing h hp ψ_deriv (M := 1) (N₁ := 2)
    (fun t => by rw [Real.norm_of_nonneg (ψ_bounds t).1.le]; exact (ψ_bounds t).2.1)
    (fun t => by rw [Real.norm_of_nonneg (ψ_bounds t).2.2.1.le]; exact (ψ_bounds t).2.2.2) hs]
  apply mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (by positivity))
  simpa [density, tiltψ] using pairing_positive h 0

private theorem source_unweighted (h : Regular p u) (hp : 0 < p) :
    (∫ t, deriv (power p u) t * u t) = 0 := by
  simpa using source_pairing h hp (fun t => hasDerivAt_const t (1 : ℝ))
    (M := 1) (N₁ := 0) (by simp) (by simp) continuous_const

private theorem source_tilted (h : Regular p u) (hp : 0 < p) (ξ : ℝ) :
    (∫ t, deriv (power p u) t * (tiltψ ξ t * u t)) =
      (ξ*p/(p+1)) * ∫ t, density ξ t * power (p+1) u t := by
  have hd (t : ℝ) : HasDerivAt (tiltψ ξ) (-ξ * density ξ t) t := by
    refine ((ψ_deriv t).const_mul (-ξ)).exp.congr_deriv ?_
    unfold density tiltψ
    ring
  have hb (t : ℝ) : ‖tiltψ ξ t‖ ≤ exp |ξ| := by
    rw [Real.norm_of_nonneg (show 0 ≤ tiltψ ξ t from (Real.exp_pos _).le)]
    exact Real.exp_le_exp.mpr ((mul_le_mul (neg_le_abs _) (ψ_bounds t).2.1 (ψ_bounds t).1.le
      (abs_nonneg _)).trans_eq (mul_one _))
  have hd' (t : ℝ) : ‖-ξ * density ξ t‖ ≤ ‖-ξ‖ * (2 * exp |ξ|) := by
    rw [norm_mul, Real.norm_of_nonneg (density_bounds ξ t).1.le]
    exact mul_le_mul_of_nonneg_left (density_bounds ξ t).2 (norm_nonneg _)
  rw [source_pairing h hp hd hb hd' (continuous_const.mul (density_continuous ξ))]
  simp_rw [mul_assoc (-ξ),integral_const_mul]
  ring

/-- The exact scalar residual, with an arbitrary positive extra normalization c. -/
theorem noether {q c ξ : ℝ} {v G : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hG : Integrable G)
    (hu : Regular p u) (hv : Regular q v)
    (h₁ : ∀ t, u t = c * exp (ξ * ψ t) * conv G (power q v) t)
    (h₂ : v = convRev G (power p u)) :
    0 = ξ * p / (c * (p+1)) * ∫ t, density ξ t * power (p+1) u t := by
  obtain ⟨_,hf⟩ := hu.source_bdd hp
  obtain ⟨_,hg⟩ := hv.source_bdd hq
  have h := translation_identity hG (hu.power_diff p) (hv.power_diff q) hf hg
    hu.source hu.deriv hv.deriv
  rw [← h₂, source_unweighted hv hq, add_zero] at h
  have hs := source_tilted hu hp ξ
  have ht (t : ℝ) : deriv (power p u) t * (tiltψ ξ t * u t) =
      c * (deriv (power p u) t * conv G (power q v) t) := by
    have he : tiltψ ξ t * u t = c * conv G (power q v) t := by
      rw [h₁ t, tiltψ, neg_mul, Real.exp_neg]
      field_simp
    rw [he]
    ring
  simp_rw [ht, integral_const_mul, h, mul_zero] at hs
  rw [div_mul_eq_div_div_swap,div_mul_eq_mul_div,← hs,zero_div]

theorem multiplier_zero {q c ξ : ℝ} {v G : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hG : Integrable G)
    (hu : Regular p u) (hv : Regular q v)
    (h₁ : ∀ t, u t = c * exp (ξ * ψ t) * conv G (power q v) t)
    (h₂ : v = convRev G (power p u)) : ξ = 0 := by
  have he := noether hp hq hc hG hu hv h₁ h₂
  by_contra hn
  exact (mul_ne_zero (div_ne_zero (mul_ne_zero hn hp.ne') (by positivity))
    (pairing_positive hu ξ).ne') he.symm

theorem T_kill {d : Cylinder} {ξ : ℝ} {Z : Raw} (hp : 0 < d.P) (hq : 0 < d.Q)
    (hG : Integrable d.G) (hu : Regular d.P Z.1) (hv : Regular d.Q Z.2)
    (he : Z = T d ξ Z) : ξ = 0 := by
  apply multiplier_zero hp hq zero_lt_one hG hu hv _ (congrArg Prod.snd he)
  intro t
  rw [one_mul]
  exact congrFun (congrArg Prod.fst he) t

/-! ## Median, with the sign for translation u(t+h) -/

def median (f : ℝ → ℝ) : ℝ := ∫ t, Real.sign t * f t

theorem median_translate {f : ℝ → ℝ} (hi : Integrable f) (h : ℝ) :
    median (fun t => f (t+h)) = (∫ y in Ioi h, f y) - ∫ y in Iic h, f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iic,
    ← integral_sub (hi.indicator measurableSet_Ioi) (hi.indicator measurableSet_Iic),
    ← integral_add_right_eq_self (fun t => (Ioi h).indicator f t - (Iic h).indicator f t) h]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with hl|hr
  · simp [Real.sign_of_neg hl, Set.indicator, show t+h ≤ h by linarith, not_lt.mpr hl.le]
  · simp [Real.sign_of_pos hr, Set.indicator, show h < t+h by linarith,
      show ¬t+h ≤ h by linarith]

theorem median_deriv {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f) :
    HasDerivAt (fun h => median (fun t => f (t+h))) (-2*f 0) 0 := by
  have he : (fun h => median (fun t => f (t+h))) =
      (fun h => ((∫ t in Ioi 0, f t) - ∫ t in Iic 0, f t) - 2 * ∫ t in (0 : ℝ)..h, f t) := by
    funext h
    rw [median_translate hi]
    linarith [intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := h)
      hi.integrableOn hi.integrableOn, intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := h)
      hi.integrableOn hi.integrableOn]
  rw [he]
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0) hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [neg_mul] using (hd.const_mul 2).const_sub
    ((∫ t in Ioi 0, f t) - ∫ t in Iic 0, f t)

/-! ## Radial scores and the bordered derivative -/

section Linearization

variable {D : Global.RadialData} {P Q : ℝ}

/-- The first probability marginal in physical radius. The normalization M
is the mass on the cylinder, before normalizing to a probability law. -/
def firstMarginal (u : ℝ → ℝ) (P M : ℝ) : Measure ℝ :=
  Measure.map exp (volume.withDensity fun t => ENNReal.ofReal (power (P+1) u t / M))

theorem score_inner {μ : Measure ℝ} {M : ℝ} (hu : Regular P u) (hM : 0 < M)
    (hμ : μ = firstMarginal u P M) (b d : Riesz.L2 μ) :
    M * ⟪b,d⟫ = ∫ t, power (P+1) u t * (b (exp t) * d (exp t)) := by
  subst μ
  rw [MeasureTheory.L2.inner_def]
  let ρ := fun t => ENNReal.ofReal (power (P+1) u t / M)
  have hm : Measurable ρ := ((hu.power_diff _).continuous.measurable.div_const M).ennreal_ofReal
  have hc : AEStronglyMeasurable (fun r => ⟪b r,d r⟫) (firstMarginal u P M) :=
    (MeasureTheory.L2.integrable_inner b d).aestronglyMeasurable
  unfold firstMarginal at hc ⊢
  rw [integral_map (μ := volume.withDensity ρ) Real.measurable_exp.aemeasurable hc,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have h₀ : 0 ≤ power (P+1) u t := (Real.rpow_pos_of_pos (hu.pos t) _).le
  simp only [smul_eq_mul,Real.inner_apply,ρ,
    ENNReal.toReal_ofReal (div_nonneg h₀ hM.le)]
  field_simp

/-- The sign test of the dilation score, computed directly by the FTC on
the two half-lines. No differentiable lift of translation in chart norm. -/
theorem median_score (hu : Regular P u) (hp : 0 < P) :
    (P+1) * (∫ t, power (P+1) u t * (Real.sign t * (deriv u t / u t))) =
      -2 * power (P+1) u 0 := by
  let f := power (P+1) u
  have hd (t : ℝ) : HasDerivAt f (deriv u t * (P+1) * u t ^ P) t := by
    have he := (hu.diff t).hasDerivAt.rpow_const (p := P+1) (Or.inl (hu.pos t).ne')
    rw [add_sub_cancel_right] at he
    exact he
  have hi : Integrable (deriv f) := by
    obtain ⟨B,hB⟩ := hu.bdd
    refine ((hu.deriv.mul_bdd hu.diff.continuous.aestronglyMeasurable
      (ae_of_all _ hB)).const_mul ((P+1)/P)).congr ?_
    filter_upwards with t
    have he : deriv (power P u) t = deriv u t * P * u t ^ (P-1) :=
      ((hu.diff t).hasDerivAt.rpow_const (Or.inl (hu.pos t).ne')).deriv
    rw [he,(hd t).deriv,Real.rpow_sub_one (hu.pos t).ne']
    have h₀ := (hu.pos t).ne'
    field_simp
  have hdf (t : ℝ) : HasDerivAt f (deriv f t) t := (hu.power_diff _ t).hasDerivAt
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => hdf x) hi.integrableOn hu.energy.integrableOn
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => hdf x) hi.integrableOn hu.energy.integrableOn
  have e : median (deriv f) = -2 * f 0 := by
    have h := median_translate hi 0
    simp only [add_zero] at h
    rw [h,integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hdf t) hi.integrableOn htop,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hdf t) hi.integrableOn hbot]
    ring
  change _ = -2 * f 0
  rw [← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have h₀ := (hu.pos t).ne'
  rw [(hd t).deriv,power,Real.rpow_add_one h₀]
  field_simp

theorem forcing_score (hu : Regular P u) (hp : 0 < P) :
    (∫ t, power (P+1) u t * (ψ t * (deriv u t / u t))) < 0 := by
  apply neg_of_mul_neg_right _ hp.le
  rw [← integral_const_mul]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) (pairing_negative hu hp)
  filter_upwards with t
  have h₀ := (hu.pos t).ne'
  have he : deriv (power P u) t = deriv u t * P * u t ^ (P-1) :=
    ((hu.diff t).hasDerivAt.rpow_const (Or.inl h₀)).deriv
  rw [he,Real.rpow_sub_one h₀,power,Real.rpow_add_one h₀]
  field_simp

/-- Fredholm solvability condition in the two marginal Hilbert spaces.
The forcing is the relative first score, before imposing the median. -/
theorem forced_score {d f b : Riesz.L2 D.μ} {g : Riesz.L2 D.ν} {ξ : ℝ}
    (hd : d = (P*Q) • D.C ((D.C†) d)) (hb : ⟪b,d⟫ ≠ 0)
    (h₁ : f = Q • D.C g + ξ • b) (h₂ : g = P • (D.C†) f) :
    ξ = 0 ∧ f = (P*Q) • D.C ((D.C†) f) := by
  rw [h₂,map_smul,smul_smul,mul_comm Q] at h₁
  have e := congrArg (fun v => ⟪v,d⟫) h₁
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right D.C, ContinuousLinearMap.adjoint_inner_left D.C,
    ← real_inner_smul_right, ← hd] at e
  have hz := (mul_eq_zero.mp (show ξ * ⟪b,d⟫ = 0 by linarith)).resolve_right hb
  exact ⟨hz, by simpa [hz] using h₁⟩

/-- Use the already proved radial sector theorem with trivial reflections.
No completeness or compactness is needed of the space of chart tangents itself. -/
private theorem score_line (hpq : 1 < P*Q) (hm : P*Q * D.second = 1)
    {d f : Riesz.L2 D.μ} (hn : d ≠ 0) (hd : d = (P*Q) • D.C ((D.C†) d))
    (hf : f = (P*Q) • D.C ((D.C†) f)) : ∃ c : ℝ, f = c • d := by
  let M : Submodule ℝ (Riesz.L2 D.μ) :=
    { carrier := {v | v = (P*Q) • D.C ((D.C†) v)}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change v + w = _
        rw [map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hv hw
      smul_mem' := by
        intro r v hv
        change r • v = _
        rw [map_smul,map_smul,smul_comm (P*Q)]
        exact congrArg (r • ·) hv }
  let R : ℝ → Riesz.L2 D.μ ≃ₗᵢ[ℝ] Riesz.L2 D.μ := fun _ => LinearIsometryEquiv.refl _ _
  have hr (v : Riesz.L2 D.μ) : OddReflection.Radial R v := fun _ _ => rfl
  let sec := Global.RadialSector.of_equations (D := D) (M := M) hpq
    (show d ∈ M from hd) (hr d) hn LinearMap.id (fun v => P • (D.C†) v)
    (fun _ _ _ hx _ => hx) (by
      intro v hv _
      rw [map_smul,smul_smul,mul_comm Q]
      exact hv) (fun _ _ _ => rfl)
  exact (Global.dilation_line sec (zero_lt_one.trans hpq) hm).unique f hf (hr f)

abbrev Tangent := X × ℝ

/-- Pull an a.e. identity for the physical marginal back to the entire log line. -/
theorem score_ae {μ : Measure ℝ} {M : ℝ} {R : ℝ → Prop} (hu : Regular P u)
    (hM : 0 < M) (hμ : μ = firstMarginal u P M) (hr : ∀ᵐ x ∂μ, R x) :
    ∀ᵐ t, R (exp t) := by
  subst μ
  let ρ := fun t => ENNReal.ofReal (power (P+1) u t / M)
  have hm : Measurable ρ := ((hu.power_diff _).continuous.measurable.div_const M).ennreal_ofReal
  have h : ∀ᵐ t ∂volume.withDensity ρ, R (exp t) :=
    ae_of_ae_map Real.continuous_exp.measurable.aemeasurable hr
  filter_upwards [(ae_withDensity_iff hm).mp h] with t ht
  exact ht (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (hu.pos t) _) hM)).ne'

/-- Relative scores for the two differentiated equations on the physical
marginals. Only first-row null vectors need to be identified. Dilation is
the ordinary L² eigenvector, with no chart tangent or median condition. -/
structure Scores (D : Global.RadialData) (P Q : ℝ) (u : ℝ → ℝ)
    (A : Tangent →L[ℝ] Tangent) where
  mass : ℝ
  mass_pos : 0 < mass
  marginal : D.μ = firstMarginal u P mass
  left : Tangent → Riesz.L2 D.μ
  right : Tangent → Riesz.L2 D.ν
  forcing : Riesz.L2 D.μ
  scale : Riesz.L2 D.μ
  psi : ∀ᵐ t, forcing (exp t) = ψ t
  dilation : ∀ᵐ t, scale (exp t) = deriv u t / u t
  eigen : scale = (P*Q) • D.C ((D.C†) scale)
  first : ∀ v, (A v).1 = 0 → left v = Q • D.C (right v) + v.2 • forcing
  second : ∀ v, (A v).1 = 0 → right v = P • (D.C†) (left v)

def Scores.Separates {A : Tangent →L[ℝ] Tangent} (s : Scores D P Q u A) : Prop :=
  ∀ v, (A v).1 = 0 → v.2 = 0 → s.left v = 0 → s.right v = 0 → v = 0

def PhaseAction {A : Tangent →L[ℝ] Tangent} (s : Scores D P Q u A) : Prop :=
  ∀ v, (A v).1 = 0 → (A v).2 = (P+1) *
    ∫ t, power (P+1) u t * (Real.sign t * s.left v (exp t))

theorem bordered_injective {A : Tangent →L[ℝ] Tangent} (s : Scores D P Q u A)
    (hp : 0 < P) (hpq : 1 < P*Q) (hm : P*Q * D.second = 1) (hu : Regular P u)
    (hφ : PhaseAction s) (hfaith : s.Separates) : Function.Injective A := by
  have hb : ⟪s.forcing,s.scale⟫ ≠ 0 := by
    have hn : s.mass * ⟪s.forcing,s.scale⟫ < 0 := by
      rw [score_inner hu s.mass_pos s.marginal]
      refine lt_of_eq_of_lt (integral_congr_ae ?_) (forcing_score hu hp)
      filter_upwards [s.psi,s.dilation] with t ht hd
      rw [ht,hd]
    exact fun hz => hn.ne (by rw [hz,mul_zero])
  have hn : s.scale ≠ 0 := fun h => hb (by rw [h,inner_zero_right])
  have ker (v : Tangent) (hv : A v = 0) : v = 0 := by
    have hr : (A v).1 = 0 := congrArg Prod.fst hv
    obtain ⟨hξ,he⟩ := forced_score s.eigen hb (s.first v hr) (s.second v hr)
    obtain ⟨c,hc⟩ := score_line hpq hm hn s.eigen he
    have ha : ∀ᵐ t, s.left v (exp t) = c * (deriv u t / u t) := by
      filter_upwards [s.dilation,score_ae hu s.mass_pos s.marginal (Lp.coeFn_smul c s.scale)]
        with t hd ht
      rw [hc,ht,Pi.smul_apply,smul_eq_mul,hd]
    have hmed : (A v).2 = c * (-2 * power (P+1) u 0) := by
      rw [hφ v hr,← median_score hu hp,mul_left_comm c (P+1),← integral_const_mul c]
      congr 1
      apply integral_congr_ae
      filter_upwards [ha] with t ht
      rw [ht]
      ring
    have hcz : c = 0 := by
      have h₀ : c * (-2 * power (P+1) u 0) = 0 := hmed.symm.trans (congrArg Prod.snd hv)
      exact (mul_eq_zero.mp h₀).resolve_right
        (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (hu.pos 0) _).ne')
    have hl : s.left v = 0 := by rw [hc,hcz,zero_smul]
    exact hfaith v hr hξ hl (by rw [s.second _ hr,hl,map_zero,smul_zero])
  exact fun x y he => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,he,sub_self]))

theorem bordered_inverse {A : Tangent →L[ℝ] Tangent} (s : Scores D P Q u A)
    (hp : 0 < P) (hpq : 1 < P*Q) (hm : P*Q * D.second = 1) (hu : Regular P u)
    (hφ : PhaseAction s) (hfaith : s.Separates)
    {K : Tangent →L[ℝ] X} (hc : IsCompactOperator K) (hr : ∀ v, (A v).1 = v.1 - K v) :
    A.IsInvertible :=
  Scout3.bordered_invertible A K hc hr (bordered_injective s hp hpq hm hu hφ hfaith)

end Linearization

/-! ## From scalar kernel rows to Fréchet derivatives in the compactified norm -/

section Rows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous families of functionals act into the uniform space. -/
def rowMap (k : C(EReal, E →L[ℝ] ℝ)) : E →L[ℝ] C(EReal,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => k t v, k.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun t => map_add (k t) v w
      map_smul' := fun r v => ContinuousMap.ext fun t => map_smul (k t) r v }
    ‖k‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((k t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm t) (norm_nonneg v)))

theorem rowMap_continuous : Continuous (rowMap (E := E)) := by
  refine (show LipschitzWith 1 (rowMap (E := E)) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul ?_
  intro k l
  rw [dist_eq_norm (rowMap k) (rowMap l),dist_eq_norm k l,NNReal.coe_one,one_mul]
  refine (rowMap k - rowMap l).opNorm_le_bound (norm_nonneg (k-l)) ?_
  intro v
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (k-l)) (norm_nonneg v))).mpr ?_
  intro t
  exact ((k t - l t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((k-l).norm_coe_le_norm t) (norm_nonneg v))

/-- Arzelà–Ascoli applies in the target norm, including at ±∞. -/
theorem compact_row (k : C(EReal, E →L[ℝ] ℝ)) : IsCompactOperator (rowMap k) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact EReal ℝ).toHomeomorph
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (rowMap k).toLinearMap zero_lt_one).mpr ?_
  rw [← e.isCompact_image, e.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) ‖k‖)
    (isCompact_closedBall _ _)
  · rintro _ t ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hv ⊢
    exact ((k t).le_opNorm v).trans
      ((mul_le_mul (k.norm_coe_le_norm t) hv (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  · intro t
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(k.continuous.tendsto t).eventually (Metric.ball_mem_nhds _ hε)] with s hs
    rintro ⟨_,_,⟨v,hv,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    rw [dist_comm (k s) (k t),dist_eq_norm (k t) (k s)] at hs
    rw [dist_eq_norm]
    exact ((k t - k s).le_opNorm v).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt hs)

/-- Bounds at all finite evaluation points suffice for the closed line. -/
private theorem finite_bound (f : C(EReal,ℝ)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, ‖f t‖ ≤ b) : ‖f‖ ≤ b := by
  apply (ContinuousMap.norm_le f hb).mpr
  intro y
  induction y using EReal.rec with
  | bot =>
    exact le_of_tendsto ((f.continuous.tendsto _).comp EReal.tendsto_coe_atBot).norm (Eventually.of_forall h)
  | coe t => exact h t
  | top =>
    exact le_of_tendsto ((f.continuous.tendsto _).comp EReal.tendsto_coe_atTop).norm (Eventually.of_forall h)

/-- First derivatives of the finite evaluations, with continuity of their
extensions in the uniform dual norm. No differentiability in sup norm is assumed. -/
structure Rows (f : E → C(EReal,ℝ)) (x : E) where
  k : E → C(EReal, E →L[ℝ] ℝ)
  U : Set E
  op : IsOpen U
  mem : x ∈ U
  cont : ContinuousOn k U
  eval : ∀ y ∈ U, ∀ t : ℝ, HasFDerivAt (fun a => f a t) (k y t) y

variable {f : E → C(EReal,ℝ)} {x : E}

theorem Rows.hasFDeriv (r : Rows f x) {y : E} (hy : y ∈ r.U) :
    HasFDerivAt f (rowMap (r.k y)) y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hv := r.op.mem_nhds hy
  have hc := (r.cont.continuousAt hv).tendsto
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (hc (Metric.ball_mem_nhds (r.k y) hε)))
  filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
  refine finite_bound _ (mul_nonneg hε.le (norm_nonneg _)) fun t => ?_
  exact (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun a => f a t) (f' := fun a => r.k a t) (φ := r.k y t)
    (fun a ha => (r.eval a (hball ha).1 t).hasFDerivWithinAt)
    (fun a ha => by
      have h : dist (r.k a) (r.k y) < ε := (hball ha).2
      rw [dist_eq_norm (r.k a) (r.k y)] at h
      exact ((r.k a - r.k y).norm_coe_le_norm _).trans h.le)
    (Metric.mem_ball_self hδ) hz

theorem Rows.smooth (r : Rows f x) : ContDiffAt ℝ 1 f x := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  refine ⟨fun y => rowMap (r.k y), ⟨r.U,r.op.mem_nhds r.mem,fun y => r.hasFDeriv⟩,?_⟩
  exact contDiffAt_zero.mpr ⟨r.U,r.op.mem_nhds r.mem, rowMap_continuous.comp_continuousOn r.cont⟩

theorem Rows.compact (r : Rows f x) : IsCompactOperator (fderiv ℝ f x) := by
  rw [(r.hasFDeriv r.mem).fderiv]
  exact compact_row _

end Rows

/-! ## Transfer of the isolated branch to the physical solution topology -/

section Transport

variable {I Z Y : Type*} [TopologicalSpace I] [TopologicalSpace Z] [TopologicalSpace Y]
  {sol : I → Set Z} {roots : I → Set Y} {s : I} {x : Z} {y : Y}

/-- Continuity is only needed *along solutions* in either direction.
In particular the inverse need not extend to an open set of physical profiles. -/
def transportChart (c : Secant.Chart roots s y) (decode : I × Y → Z) (encode : I × Z → Y)
    (hbase : decode (s,y) = x)
    (hd : Tendsto decode (𝓝[Secant.familyGraph roots] (s,y)) (𝓝 x))
    (he : Tendsto encode (𝓝[Secant.familyGraph sol] (s,x)) (𝓝 y))
    (hsol : ∀ᶠ q in 𝓝[Secant.familyGraph roots] (s,y), decode q ∈ sol q.1)
    (hinv : ∀ᶠ q in 𝓝[Secant.familyGraph sol] (s,x),
      encode q ∈ roots q.1 ∧ decode (q.1, encode q) = q.2) :
    Secant.Chart sol s x := by
  have hpath : Tendsto (fun t => (t,c.branch t)) (𝓝 s) (𝓝[Secant.familyGraph roots] (s,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,c.solves⟩
    simpa only [c.base,id_eq] using tendsto_id.prodMk_nhds c.cont.tendsto
  have hb : ∀ᶠ q in 𝓝 (s,x), q.2 ∈ sol q.1 →
      (encode q ∈ roots q.1 ∧ decode (q.1, encode q) = q.2) ∧ encode q ∈ c.U :=
    eventually_nhdsWithin_iff.mp (hinv.and (he.eventually (c.op.mem_nhds c.mem)))
  have hrect := mem_nhds_prod_iff.mp hb
  let U := hrect.choose_spec.2.choose
  have hU : U ∈ 𝓝 x := hrect.choose_spec.2.choose_spec.1
  have hV := hrect.choose_spec.1
  have hsub := hrect.choose_spec.2.choose_spec.2
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
    fun t => decode (t,c.branch t), by rw [c.base,hbase], ?_,hpath.eventually hsol,?_⟩
  · change Tendsto (fun t => decode (t,c.branch t)) (𝓝 s) (𝓝 (decode (s,c.branch s)))
    rw [c.base,hbase]
    exact hd.comp hpath
  · filter_upwards [hV,c.isolated] with t ht hi z hz hzu
    obtain ⟨⟨ha,hb'⟩,hc⟩ := hsub (a := (t,z)) ⟨ht,interior_subset hzu⟩ hz
    exact hb'.symm.trans (congrArg (fun v => decode (t,v)) (hi _ ha hc))

end Transport

/-! ## Differentiation of the phase and the normalized residual -/

section Residual

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Local first-order hypotheses suffice even for powers below one. The sign
factor may be discontinuous in the integration variable. -/
structure DominatedPhase (F : H → ℝ → ℝ) (x : H) where
  U : Set H
  op : IsOpen U
  mem : x ∈ U
  d : H → ℝ → H →L[ℝ] ℝ
  b : ℝ → ℝ
  integrable : ∀ y ∈ U, Integrable (F y)
  measurable : ∀ y ∈ U, ∀ v, AEStronglyMeasurable (fun t => d y t v)
  bound : Integrable b
  dom : ∀ᵐ t, ∀ y ∈ U, ‖d y t‖ ≤ b t
  cont : ∀ᵐ t, ContinuousOn (fun y => d y t) U
  diff : ∀ᵐ t, ∀ y ∈ U, HasFDerivAt (fun z => F z t) (d y t) y

variable {F : H → ℝ → ℝ} {x : H}

theorem DominatedPhase.direction (h : DominatedPhase F x) {y : H}
    (hy : y ∈ h.U) (v : H) : Integrable (fun t => h.d y t v) := by
  refine (h.bound.mul_const ‖v‖).mono' (h.measurable y hy v) ?_
  exact h.dom.mono fun t ht => ((h.d y t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (ht y hy) (norm_nonneg _))

/-- Weak integration. The dual-valued integrand can contain a moving
evaluation functional, which need not be strongly measurable in norm. -/
def DominatedPhase.weak (h : DominatedPhase F x) (y : H) : H →L[ℝ] ℝ := by
  classical
  by_cases hy : y ∈ h.U
  · refine LinearMap.mkContinuous
      { toFun := fun v => ∫ t, h.d y t v
        map_add' := ?_
        map_smul' := ?_ } (∫ t, h.b t) ?_
    · intro v w
      simp only [map_add]
      exact integral_add (h.direction hy v) (h.direction hy w)
    · intro r v
      simp only [map_smul,RingHom.id_apply,integral_smul]
    · intro v
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (h.bound.mul_const ‖v‖)
        (h.dom.mono fun t ht => ((h.d y t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (ht y hy) (norm_nonneg _)))
  · exact 0

theorem DominatedPhase.weak_apply (h : DominatedPhase F x) {y : H} (hy : y ∈ h.U)
    (v : H) : h.weak y v = ∫ t, h.d y t v := by
  unfold weak
  rw [dite_eq_left hy]
  rfl

theorem DominatedPhase.hasFDeriv (h : DominatedPhase F x) {y : H} (hy : y ∈ h.U) :
    HasFDerivAt (fun z => ∫ t, F z t) (h.weak y) y := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (h.op.mem_nhds hy)
  let R (z : H) (t : ℝ) := ‖z-y‖⁻¹ * ‖F z t - F y t - h.d y t (z-y)‖
  have lim : Tendsto (fun z => ∫ t, R z t) (𝓝 y) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => h.b t + h.b t)
    · filter_upwards [h.op.mem_nhds hy] with z hz
      exact (((h.integrable z hz).sub (h.integrable _ hy)).sub
        (h.direction hy (z-y))).norm.aestronglyMeasurable.const_mul _
    · filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
      filter_upwards [h.dom,h.diff] with t ht hd
      have hb : 0 ≤ h.b t := (norm_nonneg _).trans (ht _ hy)
      have h₁ := (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun q => F q t) (f' := fun q => h.d q t)
        (fun a ha => (hd a (hsub ha)).hasFDerivWithinAt)
        (fun a ha => ht a (hsub ha)) (Metric.mem_ball_self hδ) hz
      have h₂ := ((h.d y t).le_opNorm (z-y)).trans
        (mul_le_mul_of_nonneg_right (ht _ hy) (norm_nonneg _))
      rw [Real.norm_of_nonneg (show 0 ≤ R z t by unfold R; positivity)]
      unfold R
      rw [← div_eq_inv_mul]
      apply div_le_of_le_mul₀ (norm_nonneg _) (add_nonneg hb hb)
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    · exact h.bound.add h.bound
    · exact h.diff.mono fun t ht => hasFDerivAt_iff_tendsto.mp (ht _ hy)
  rw [hasFDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun z => by positivity) ?_
  filter_upwards [h.op.mem_nhds hy] with z hz
  rw [h.weak_apply hy,← integral_sub (h.integrable _ hz) (h.integrable _ hy),
    ← integral_sub (f := fun a => F z a - F y a) ((h.integrable _ hz).sub (h.integrable _ hy)) (h.direction hy (z-y))]
  unfold R
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

theorem DominatedPhase.weak_cont (h : DominatedPhase F x) : ContinuousOn h.weak h.U := by
  intro y hy
  have approx (z : H) : ∃ v : H, ‖v‖ < 1 ∧ ‖h.weak z - h.weak y‖ ≤
      2 * ‖(h.weak z - h.weak y) v‖ := by
    rcases (norm_nonneg (h.weak z - h.weak y)).eq_or_lt with he|he
    · exact ⟨0,by simp,by rw [← he]; positivity⟩
    obtain ⟨v,hv,hw⟩ := (h.weak z - h.weak y).exists_lt_apply_of_lt_opNorm
      (half_lt_self he)
    exact ⟨v,hv,by linarith⟩
  choose v hv hopt using approx
  let J₁ (z : H) (t : ℝ) := h.d z t (v z) - h.d y t (v z)
  have lim : Tendsto (fun z => ∫ t, J₁ z t) (𝓝[h.U] y) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => h.b t + h.b t)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (h.measurable _ hz _).sub (h.measurable _ hy _)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [h.dom] with t ht
      exact (norm_sub_le _ _).trans (add_le_add
        (((h.d z t).le_opNorm _).trans ((mul_le_of_le_one_right
          (norm_nonneg _) (hv z).le).trans (ht _ hz)))
        (((h.d y t).le_opNorm _).trans ((mul_le_of_le_one_right
          (norm_nonneg _) (hv z).le).trans (ht _ hy))))
    · exact h.bound.add h.bound
    · filter_upwards [h.cont] with t ht
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd := tendsto_iff_norm_sub_tendsto_zero.mp (ht y hy)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun z => norm_nonneg _) (fun z => ((h.d z t - h.d y t).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hv z).le))
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hlim := lim.norm.const_mul 2
  rw [norm_zero,mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun z => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold J₁
  rw [integral_sub (h.direction hz _) (h.direction hy _),
    ← h.weak_apply hz,← h.weak_apply hy]
  exact hopt z

theorem DominatedPhase.smooth (h : DominatedPhase F x) :
    ContDiffAt ℝ 1 (fun y => ∫ t, F y t) x := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  exact ⟨h.weak,⟨h.U,h.op.mem_nhds h.mem,fun _ => h.hasFDeriv⟩,
    contDiffAt_zero.mpr ⟨h.U,h.op.mem_nhds h.mem,h.weak_cont⟩⟩

def normalized (a : Marks) (C : H → Cylinder) (q : H × Tangent) : X :=
  Φ a (C q.1) q.2.2 q.2.1

def phaseIntegrand (a : Marks) (C : H → Cylinder) (q : H × Tangent) (t : ℝ) :=
  Real.sign t * power ((C q.1).P+1) (reconstruct a (C q.1) q.2.2 q.2.1).1 t

def residual (a : Marks) (C : H → Cylinder) (q : H × Tangent) : Tangent :=
  (q.2.1 - normalized a C q, ∫ t, phaseIntegrand a C q t)

def linearization (a : Marks) (C : H → Cylinder) (q : H × Tangent) : Tangent →L[ℝ] Tangent :=
  fderiv ℝ (residual a C) q ∘L ContinuousLinearMap.inr ℝ H Tangent

variable {a : Marks} {C : H → Cylinder} {q : H × Tangent}

theorem residual_smooth
    (r₁ : Rows (fun y => (normalized a C y).1) q)
    (r₂ : Rows (fun y => (normalized a C y).2) q)
    (hm : DominatedPhase (phaseIntegrand a C) q) :
    ContDiffAt ℝ 1 (residual a C) q := by
  have h : ContDiffAt ℝ 1 (fun y : H × Tangent => y.2.1) q := by fun_prop
  exact (h.sub (r₁.smooth.prodMk r₂.smooth)).prodMk hm.smooth

private theorem affine_coordinate {f : ℝ → ℝ} {w C z v : ℝ} (hw : 0 < w)
    (hf : HasDerivAt f 0 0) (he : ∀ h, f h = w * (z + h*v) + C) : v = 0 := by
  have hd : HasDerivAt f (w*v) 0 := by
    rw [funext he]
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const v).const_add z).const_mul w).add_const C
  exact (mul_eq_zero.mp (hd.unique hf)).resolve_left hw.ne'

private theorem support_zero {a : Marks} {i e : Bool} {v : C(EReal,ℝ)}
    (h : ∀ᵐ t : ℝ, χ a i e t ≠ 0 → v t = 0) (t : ℝ)
    (ht : χ a i e t ≠ 0) : v t = 0 := by
  have he : (fun x : ℝ => χ a i e x * v x) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h] with x hx
    by_cases hz : χ a i e x = 0
    · exact mul_eq_zero.mpr (Or.inl hz)
    exact mul_eq_zero.mpr (Or.inr (hx hz))
  have hh := Measure.eq_of_ae_eq he
    ((χ_cont _ _ _).mul (v.continuous.comp continuous_coe_real_ereal)) continuous_const
  exact (mul_eq_zero.mp (congrFun hh t)).resolve_left ht

/-- A zero physical variation cannot be lost in the nonlinear change of
coordinates. On each active input the opposite cutoff vanishes identically.
The active input is therefore constant along the entire affine line. -/
theorem reconstruction_faithful {p : Cylinder} {a : Marks} {q v : Tangent}
    (hξ : v.2 = 0)
    (hu : ∀ᵐ t : ℝ, HasDerivAt (fun h : ℝ =>
      (reconstruct a p (q + h • v).2 (q + h • v).1).1 t) 0 0)
    (hv : ∀ᵐ t : ℝ, HasDerivAt (fun h : ℝ =>
      (reconstruct a p (q + h • v).2 (q + h • v).1).2 t) 0 0) :
    v = 0 := by
  let Z := fun h : ℝ => W p (q + h • v).1
  let K := fun h : ℝ => N a p (q + h • v).2 (Z h)
  have left (t : ℝ) (ht : HasDerivAt (fun h : ℝ =>
      (reconstruct a p (q + h • v).2 (q + h • v).1).1 t) 0 0)
      (hk : ∀ h, (K h).1 t = (K 0).1 t) : v.1.1 t = 0 := by
    refine affine_coordinate (show 0 < weight p.A p.B t from Real.exp_pos _)
      (C := (K 0).1 t) (z := q.1.1 t) ht (fun h => ?_)
    exact congrArg (fun b => (Z h).1 t + b) (hk h)
  have right (t : ℝ) (ht : HasDerivAt (fun h : ℝ =>
      (reconstruct a p (q + h • v).2 (q + h • v).1).2 t) 0 0)
      (hk : ∀ h, (K h).2 t = (K 0).2 t) : v.1.2 t = 0 := by
    refine affine_coordinate (show 0 < weight p.B p.A t from Real.exp_pos _)
      (C := (K 0).2 t) (z := q.1.2 t) ht (fun h => ?_)
    exact congrArg (fun b => (Z h).2 t + b) (hk h)
  have h₁ (e : Bool) : ∀ᵐ t : ℝ, χ a false e t ≠ 0 → v.1.1 t = 0 := by
    filter_upwards [hu] with t ht
    intro he
    apply left t ht
    intro h
    have hh (x : ℝ) : (K x).1 t = 0 := by
      change exp ((q + x • v).2 * ψ t) * cutRow a (!false) p.G p.Q (Z x).2 t = 0
      rw [cutRow_zero he,mul_zero]
    exact (hh h).trans (hh 0).symm
  have h₂ (e : Bool) : ∀ᵐ t : ℝ, χ a true e t ≠ 0 → v.1.2 t = 0 := by
    filter_upwards [hv] with t ht
    intro he
    apply right t ht
    intro h
    have hh (x : ℝ) : (K x).2 t = 0 := cutRow_zero he _ _ _
    exact (hh h).trans (hh 0).symm
  have hk (h : ℝ) : K h = K 0 := by
    have hq (r : ℝ) : (q + r • v).2 = q.2 := by simp [hξ]
    unfold K
    rw [hq,hq]
    refine Prod.ext ?_ ?_
    · funext t
      refine congrArg (exp (q.2 * ψ t) * ·) (cutRow_congr ?_ p.G p.Q t)
      intro e x hx
      simp [Z,W,support_zero (h₂ e) x hx]
    · funext t
      apply cutRow_congr
      intro e x hx
      simp [Z,W,support_zero (h₁ e) x hx]
  have eu : (fun t : ℝ => v.1.1 t) =ᵐ[volume] fun _ => 0 :=
    hu.mono fun t ht => left t ht (fun h => by rw [hk h])
  have ev : (fun t : ℝ => v.1.2 t) =ᵐ[volume] fun _ => 0 :=
    hv.mono fun t ht => right t ht (fun h => by rw [hk h])
  refine Prod.ext (Prod.ext (finite_ext ?_) (finite_ext ?_)) hξ
  · exact congrFun (Measure.eq_of_ae_eq eu
      (v.1.1.continuous.comp continuous_coe_real_ereal) continuous_const)
  · exact congrFun (Measure.eq_of_ae_eq ev
      (v.1.2.continuous.comp continuous_coe_real_ereal) continuous_const)

/-- The first projected score is the logarithmic variation of the
reconstructed field. Only a scalar, finite-point derivative is used. -/
def Observed {D : Global.RadialData}
    (s : Scores D (C q.1).P (C q.1).Q u (linearization a C q)) : Prop :=
  (∀ v, (linearization a C q v).1 = 0 → ∀ᵐ t,
    HasDerivAt (fun h : ℝ =>
      (reconstruct a (C q.1) (q.2 + h • v).2 (q.2 + h • v).1).1 t)
      (u t * s.left v (exp t)) 0) ∧
  ∀ v, (linearization a C q v).1 = 0 → s.right v = 0 → ∀ᵐ t : ℝ,
    HasDerivAt (fun h : ℝ =>
      (reconstruct a (C q.1) (q.2 + h • v).2 (q.2 + h • v).1).2 t) 0 0

theorem Observed.separates {D : Global.RadialData}
    {s : Scores D (C q.1).P (C q.1).Q u (linearization a C q)}
    (ho : Observed s) (hu : Regular (C q.1).P u) : s.Separates := by
  intro v hv hξ hl hr
  refine reconstruction_faithful (p := C q.1) (a := a) (q := q.2) hξ ?_ (ho.2 v hv hr)
  have h₀ : ∀ᵐ t, s.left v (exp t) = 0 := by
    rw [hl]
    exact score_ae (R := fun x => (0 : Riesz.L2 D.μ) x = 0)
      hu s.mass_pos s.marginal (Lp.coeFn_zero ℝ 2 D.μ)
  filter_upwards [ho.1 v hv,h₀] with t ht hz
  rw [hz,mul_zero] at ht
  exact ht

theorem phase_action {D : Global.RadialData}
    (hm : DominatedPhase (phaseIntegrand a C) q)
    (hs : Scores D (C q.1).P (C q.1).Q u (linearization a C q))
    (hu : Regular (C q.1).P u) (ho : Observed hs)
    (hrec : (reconstruct a (C q.1) q.2.2 q.2.1).1 = u)
    (hd : DifferentiableAt ℝ (residual a C) q) : PhaseAction hs := by
  intro v hv
  have h₀ := hd.hasFDerivAt.snd.unique (hm.hasFDeriv hm.mem)
  have he : (linearization a C q v).2 = hm.weak q (0,v) :=
    congrArg (fun L : H × Tangent →L[ℝ] ℝ => L (0,v)) h₀
  rw [he,hm.weak_apply hm.mem,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ho.1 v hv,hm.diff] with t ht hd'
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

/-- The gap identifies the nullspace through the radial equations. The compact
first row follows from the same observation kernels used in differentiation. -/
theorem linearization_invertible {D : Global.RadialData}
    (r₁ : Rows (fun y => (normalized a C y).1) q)
    (r₂ : Rows (fun y => (normalized a C y).2) q)
    (hm : DominatedPhase (phaseIntegrand a C) q)
    (hs : Scores D (C q.1).P (C q.1).Q u (linearization a C q))
    (hp : 0 < (C q.1).P) (hpq : 1 < (C q.1).P * (C q.1).Q)
    (he : (C q.1).P * (C q.1).Q * D.second = 1) (hu : Regular (C q.1).P u)
    (ho : Observed hs) (hrec : (reconstruct a (C q.1) q.2.2 q.2.1).1 = u) :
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
  refine bordered_inverse (K := K.comp B) hs hp hpq he hu
    (phase_action hm hs hu ho hrec (residual_smooth r₁ r₂ hm).differentiableAt_one)
    (ho.separates hu) (hc.comp_clm B) ?_
  have hf := (residual_smooth r₁ r₂ hm).differentiableAt_one.hasFDerivAt.fst
  have hg := ((ContinuousLinearMap.snd ℝ H Tangent).hasFDerivAt (x := q)).fst.sub
    ((r₁.hasFDeriv r₁.mem).prodMk (r₂.hasFDeriv r₂.mem))
  have hA := hf.unique hg
  intro v
  exact congrArg (fun F : H × Tangent →L[ℝ] X => F (B v)) hA

end Residual

/-! ## Equation charts and the physical solution set -/

def centered (d : Cylinder) (U : Raw) : Prop :=
  U = T d 0 U ∧ median (power (d.P+1) U.1) = 0

def inverseCoord (a : Marks) (d : Cylinder) (U : Raw) : Tangent :=
  (coordinates d (S a d 0 U),0)

def forward (a : Marks) (d : Cylinder) (v : Tangent) : Raw :=
  reconstruct a d v.2 v.1

section Roots

variable {H : Type*}
  {a : Marks} {C : H → Cylinder} {r : H} {U : Raw} {v : Tangent}

theorem centered_lift (h : centered (C r) U) (hr : S a (C r) 0 U ∈ range (W (C r))) :
    residual a C (r,inverseCoord a (C r) U) = 0 ∧
    forward a (C r) (inverseCoord a (C r) U) = U := by
  let z := coordinates (C r) (S a (C r) 0 U)
  obtain ⟨hu,hz⟩ := (split_iff a (C r) 0 U z).mp ⟨h.1,W_coordinates _ hr⟩
  refine ⟨Prod.ext ?_ ?_,hu.symm⟩
  · change z - Φ a (C r) 0 z = 0
    apply sub_eq_zero.mpr
    unfold Φ
    rw [← hz]
    exact W_injective _ (W_coordinates (C r) (U := W (C r) z) ⟨z,rfl⟩).symm
  · change median (power ((C r).P+1) (reconstruct a (C r) 0 z).1) = 0
    rw [← hu]
    exact h.2

theorem root_fixed (hr : residual a C (r,v) = 0)
    (h₀ : 0 < (forward a (C r) v).1 0) :
    forward a (C r) v = T (C r) v.2 (forward a (C r) v) := by
  have he : v.1 - Φ a (C r) v.2 v.1 = 0 := congrArg Prod.fst hr
  have hw : S a (C r) v.2 (forward a (C r) v) ∈ range (W (C r)) := by
    by_contra hn
    have hv₀ : v.1 = 0 := by
      rw [sub_eq_zero] at he
      exact he.trans (show coordinates (C r) (S a (C r) v.2 (forward a (C r) v)) = 0 by
        simp only [coordinates,dite_eq_right hn])
    simp [forward,reconstruct,hv₀,W,N,cutRow,χ] at h₀
  exact ((reconstruction_iff a (C r) v.2 (forward a (C r) v) v.1 hw).mpr
    ⟨rfl, sub_eq_zero.mp he⟩).1

theorem root_centered (hr : residual a C (r,v) = 0)
    (hp : 0 < (C r).P) (hq : 0 < (C r).Q) (hg : Integrable (C r).G)
    (hu : Regular (C r).P (forward a (C r) v).1)
    (hv : Regular (C r).Q (forward a (C r) v).2) :
    v.2 = 0 ∧ centered (C r) (forward a (C r) v) := by
  have hz := root_fixed hr (hu.pos 0)
  have hk := T_kill hp hq hg hu hv hz
  exact ⟨hk, hz.trans (congrArg (fun ξ => T (C r) ξ (forward a (C r) v)) hk),
    congrArg Prod.snd hr⟩

end Roots

/-! ## The exact leading constants of the three oriented tails

All convolutions use Lebesgue measure in lag. The kernel hypotheses below
allow a locally integrable singularity at lag zero.
-/

def tilt (d : ℝ) (h : ℝ → ℝ) (x : ℝ) := exp (d*x) * h x

def remainder (d ω : ℝ) (G : ℝ → ℝ) (z : ℝ) :=
  tilt d G z - (if 0 ≤ z then ω else 0)

theorem tilt_conv (d : ℝ) (G h : ℝ → ℝ) (x : ℝ) :
    tilt d (conv G h) x = conv (tilt d G) (tilt d h) x := by
  unfold tilt conv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he : exp (d*x) = exp (d*z) * exp (d*(x-z)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

private theorem step_integral {q : ℝ → ℝ} {x : ℝ} (h : IntegrableOn q (Iic x)) (ω : ℝ) :
    Integrable (fun z => (if 0 ≤ z then ω else 0) * q (x-z)) ∧
    (∫ z, (if 0 ≤ z then ω else 0) * q (x-z)) = ω * ∫ y in Iic x, q y := by
  have he : (fun z => (if 0 ≤ z then ω else 0) * q (x-z)) =
      fun z => ω * (Iic x).indicator q (x-z) := by
    funext z
    simp [Set.indicator,ite_mul,mul_ite]
  rw [he,integral_const_mul,integral_sub_left_eq_self,integral_indicator measurableSet_Iic]
  exact ⟨(((integrable_indicator_iff measurableSet_Iic).mpr h).comp_sub_left x).const_mul ω,rfl⟩

/-- The principal part is an actual past integral. -/
theorem tilted_formula {G h : ℝ → ℝ} {d ω x : ℝ}
    (hi : IntegrableOn (tilt d h) (Iic x))
    (hr : Integrable (fun z => remainder d ω G z * tilt d h (x-z))) :
    tilt d (conv G h) x = ω * (∫ y in Iic x, tilt d h y) +
      conv (remainder d ω G) (tilt d h) x := by
  obtain ⟨hs,he⟩ := step_integral hi ω
  rw [tilt_conv,← he,conv,conv,← integral_add hs hr]
  apply integral_congr_ae
  filter_upwards with z
  unfold remainder
  ring

theorem conv_limit {K q : ℝ → ℝ} {B L : ℝ} (hK : Integrable K) (hc : Continuous q)
    (hb : ∀ x, ‖q x‖ ≤ B) (ht : Tendsto q atTop (𝓝 L)) :
    Tendsto (conv K q) atTop (𝓝 ((∫ z, K z)*L)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun x z => K z * q (x-z)) (fun z => ‖K z‖ * B)
    (Eventually.of_forall fun x => hK.aestronglyMeasurable.mul
      (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun z => ?_) (hK.norm.mul_const B)
    (ae_of_all _ fun z => ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  · exact (ht.comp (tendsto_atTop_add_const_right _ (-z) tendsto_id)).const_mul _

private theorem bounded_remainder {K q : ℝ → ℝ} {B : ℝ} (hK : Integrable K)
    (hc : Continuous q) (hb : ∀ t, ‖q t‖ ≤ B) (x : ℝ) :
    Integrable (fun z => K z * q (x-z)) :=
  hK.mul_bdd (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z => hb (x-z))

/-- Fast case, including its normalization. -/
theorem fast_limit {G h : ℝ → ℝ} {d ω B : ℝ} (hK : Integrable (remainder d ω G))
    (hi : Integrable (tilt d h)) (hc : Continuous (tilt d h)) (hb : ∀ t, ‖tilt d h t‖ ≤ B)
    (ht : Tendsto (tilt d h) atTop (𝓝 0)) :
    Tendsto (tilt d (conv G h)) atTop (𝓝 (ω * ∫ y, tilt d h y)) := by
  have hlim := conv_limit hK hc hb ht
  rw [mul_zero] at hlim
  have hp : Tendsto (fun x => ∫ y in Iic x, tilt d h y) atTop (𝓝 (∫ y, tilt d h y)) := by
    have hh := (tendsto_const_nhds (x := ∫ y, tilt d h y)).sub
      (tendsto_integral_Ioi_zero (f := tilt d h) (μ := volume) tendsto_id)
    rw [sub_zero] at hh
    exact hh.congr fun x => sub_eq_of_eq_add
      (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn).symm
  simpa only [add_zero] using ((hp.const_mul ω).add hlim).congr
    (f₂ := tilt d (conv G h)) (fun x =>
      (tilted_formula hi.integrableOn (bounded_remainder hK hc hb x)).symm)

/-- Cesàro convergence on a half-line by rescaling the interval to [0,1]. -/
theorem primitive_mean {q : ℝ → ℝ} {L B : ℝ} (hi : ∀ x, IntegrableOn q (Iic x))
    (hc : Continuous q) (hb : ∀ t, ‖q t‖ ≤ B) (ht : Tendsto q atTop (𝓝 L)) :
    Tendsto (fun x => (∫ y in Iic x, q y) / x) atTop (𝓝 L) := by
  have hh := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun x y : ℝ => q (x*y)) (f := fun _ => L) (fun _ => B)
    (Eventually.of_forall fun x =>
      (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun y => hb _)
    (integrableOn_const (by simp)) ((ae_restrict_mem measurableSet_Ioc).mono
      fun y hy => ht.comp (tendsto_id.atTop_mul_const hy.1))
  have ha : Tendsto (fun x : ℝ => (∫ y in (0 : ℝ)..x, q y) / x) atTop (𝓝 L) := by
    rw [setIntegral_const,Real.volume_real_Ioc] at hh
    simp only [sub_zero,zero_le_one,max_eq_left,one_smul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left q hx.ne',mul_zero,mul_one,smul_eq_mul,div_eq_inv_mul]
  have hz : Tendsto (fun x : ℝ => (∫ y in Iic 0, q y) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := ha.add hz
  rw [add_zero] at hl
  exact hl.congr fun x => by
    rw [← add_div,← intervalIntegral.integral_Iic_sub_Iic (hi _) (hi _),sub_add_cancel]

theorem resonant_limit {G h : ℝ → ℝ} {d ω B L : ℝ} (hK : Integrable (remainder d ω G))
    (hi : ∀ x, IntegrableOn (tilt d h) (Iic x)) (hc : Continuous (tilt d h))
    (hb : ∀ t, ‖tilt d h t‖ ≤ B) (ht : Tendsto (tilt d h) atTop (𝓝 L)) :
    Tendsto (fun x => tilt d (conv G h) x / x) atTop (𝓝 (ω * L)) := by
  have ha := (primitive_mean hi hc hb ht).const_mul ω
  have hr := (conv_limit hK hc hb ht).div_atTop (tendsto_id (α := ℝ))
  have hl := ha.add hr
  rw [add_zero] at hl
  exact hl.congr fun x => by
    rw [tilted_formula (hi x) (bounded_remainder hK hc hb x),add_div,mul_div_assoc]
    rfl

/-- Slower source. The leading constant uses the whole tilted kernel. -/
theorem slow_limit {G h : ℝ → ℝ} {b B L : ℝ} (hK : Integrable (tilt b G))
    (hc : Continuous (tilt b h)) (hb : ∀ t, ‖tilt b h t‖ ≤ B)
    (ht : Tendsto (tilt b h) atTop (𝓝 L)) :
    Tendsto (tilt b (conv G h)) atTop (𝓝 ((∫ z, tilt b G z)*L)) :=
  (conv_limit hK hc hb ht).congr fun x => (tilt_conv b G h x).symm

/-! ## Quantitative estimates across the resonance -/

/-- A weighted L¹ bound on the error controls the full convolution error even
when q grows exponentially. -/
private theorem conv_envelope {K q : ℝ → ℝ} {σ C : ℝ} (hc : Continuous q)
    (hK : Integrable (tilt (-σ) K)) (hb : ∀ y, ‖q y‖ ≤ C * exp (σ*y)) (x : ℝ) :
    Integrable (fun z => K z * q (x-z)) ∧
    ‖conv K q x‖ ≤ (∫ z, ‖tilt (-σ) K z‖) * (C * exp (σ*x)) := by
  let v := tilt (-σ) q
  have hvc : Continuous v := by unfold v tilt; fun_prop
  have hv (y : ℝ) : ‖v y‖ ≤ C := by
    unfold v tilt
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul,Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hb y)
  have he (z : ℝ) : K z * q (x-z) = (tilt (-σ) K z * v (x-z)) * exp (σ*x) := by
    have h₁ : exp (-σ*z) * exp (-σ*(x-z)) * exp (σ*x) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -σ*z + -σ*(x-z) + σ*x = 0 by ring, Real.exp_zero]
    unfold v tilt
    linear_combination -(K z * q (x-z)) * h₁
  unfold conv
  simp_rw [he]
  refine ⟨(bounded_remainder hK hvc hv x).mul_const _,?_⟩
  rw [integral_mul_const,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (bounded_remainder hK hvc hv x).norm (hK.norm.mul_const C) fun z =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)))

private theorem lower_tilt {G h : ℝ → ℝ} {a d ω x : ℝ}
    (hg : ∀ᵐ z, (if 0 ≤ z then a else 0) ≤ tilt d G z) (hp : ∀ t, 0 ≤ tilt d h t)
    (hi : IntegrableOn (tilt d h) (Iic x))
    (hr : Integrable (fun z => remainder d ω G z * tilt d h (x-z))) :
    a * (∫ y in Iic x, tilt d h y) ≤ tilt d (conv G h) x := by
  have ht := ((step_integral hi ω).1.add hr)
  have hh : Integrable (fun z => tilt d G z * tilt d h (x-z)) := by
    apply ht.congr
    filter_upwards with z
    simp only [Pi.add_apply,remainder]
    ring
  rw [tilt_conv, ← (step_integral hi a).2]
  exact integral_mono_ae (step_integral hi a).1 hh
    (hg.mono fun z hz => mul_le_mul_of_nonneg_right hz (hp (x-z)))

/-- A pointwise version uniform over any parameter family with the indicated
common core, lag and exponent bounds. Neither bound divides by ζ. -/
theorem end_comparison {G h : ℝ → ℝ} {d b ω a A C K M : ℝ}
    (ha : 0 < a) (hω : 0 ≤ ω) (hC : 0 ≤ C) (hK : 1 ≤ K) (hz : d-b ≤ K)
    (hg : ∀ᵐ z, (if 0 ≤ z then a else 0) ≤ tilt d G z)
    (he : Integrable (tilt (-(max (d-b) 0)) (remainder d ω G)))
    (hlag : (∫ z, ‖tilt (-(max (d-b) 0)) (remainder d ω G) z‖) ≤ M)
    (hc : Continuous (tilt d h)) (hp : ∀ t, 0 ≤ tilt d h t)
    (hi : ∀ x, IntegrableOn (tilt d h) (Iic x))
    (hcore : A ≤ (∫ t in Iic 0, tilt d h t) ∧ (∫ t in Iic 0, tilt d h t) ≤ C)
    (hneg : ∀ t ≤ 0, tilt d h t ≤ C * exp (max (d-b) 0 * t))
    (hpos : ∀ t ≥ 0, A * exp ((d-b)*t) ≤ tilt d h t ∧ tilt d h t ≤ C * exp ((d-b)*t))
    {x : ℝ} (hx : 0 ≤ x) :
    a*A * tail d b x ≤ conv G h x ∧
    conv G h x ≤ (ω*C + M*C*K) * tail d b x := by
  have hb (t : ℝ) : ‖tilt d h t‖ ≤ C * exp (max (d-b) 0 * t) := by
    rw [Real.norm_of_nonneg (hp t)]
    rcases le_total t 0 with ht|ht
    · exact hneg t ht
    exact (hpos t ht).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)) hC)
  obtain ⟨hr,hr'⟩ := conv_envelope hc he hb x
  have hm : 0 ≤ M := (integral_nonneg fun z => norm_nonneg _).trans hlag
  have hj := (J_sandwich hK hz hx).1
  have hl : A * J (d-b) x ≤ ∫ y in (0 : ℝ)..x, tilt d h y := by
    rw [J,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx
      ((show Continuous (fun y => A * exp ((d-b)*y)) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun y hy => (hpos y hy.1).1
  have hu : (∫ y in (0 : ℝ)..x, tilt d h y) ≤ C * J (d-b) x := by
    rw [J,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx (hc.intervalIntegrable _ _)
      ((show Continuous (fun y => C * exp ((d-b)*y)) by fun_prop).intervalIntegrable _ _)
      fun y hy => (hpos y hy.1).2
  rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi x)] at hl hu
  have lo := lower_tilt hg hp (hi x) hr
  have up : tilt d (conv G h) x ≤ (ω*C + M*C*K) * (1+J (d-b) x) := by
    rw [tilted_formula (hi x) hr,add_mul,mul_assoc ω,mul_assoc (M*C)]
    apply add_le_add (mul_le_mul_of_nonneg_left (by linarith [hcore.2]) hω)
    apply (le_abs_self _).trans (hr'.trans _)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hlag hC) hj (Real.exp_pos _).le (mul_nonneg hm hC)
  have hlow : a*A * (1+J (d-b) x) ≤ tilt d (conv G h) x := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith [hcore.1]) ha.le).trans lo
  unfold tilt at up hlow
  unfold tail
  rw [neg_mul,Real.exp_neg,mul_left_comm (a*A),mul_left_comm (ω*C + M*C*K)]
  exact ⟨(inv_mul_le_iff₀ (Real.exp_pos _)).mpr hlow,(le_inv_mul_iff₀ (Real.exp_pos _)).mpr up⟩

/-! ## Truncated exponential bootstrap on either oriented end -/

/-- Truncation only above is enough. Negative coordinates make this weight smaller. -/
def cap (r N t : ℝ) := exp (r * min t N)
def height (r N : ℝ) (F : ℝ → ℝ) := ⨆ t : ℝ, cap r N t * F t
def lag (r : ℝ) (G : ℝ → ℝ) (z : ℝ) := exp (r * max z 0) * G z

private theorem cap_le {r B : ℝ} (hr : 0 < r) {F : ℝ → ℝ} (hp : ∀ t, 0 < F t)
    (hb : ∀ t, F t ≤ B) (N t : ℝ) : cap r N t * F t ≤ height r N F := by
  refine le_ciSup (f := fun y => cap r N y * F y) ?_ t
  refine ⟨exp (r*N) * B,?_⟩
  rintro _ ⟨y,rfl⟩
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le))
    (hb y) (hp y).le (Real.exp_pos _).le

private theorem cap_shift {r : ℝ} (hr : 0 < r) (N t z : ℝ) :
    cap r N t ≤ exp (r * max z 0) * cap r N (t-z) := by
  unfold cap
  rw [← Real.exp_add,← mul_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr.le)
  rcases le_total (t-z) N with h|h
  · rw [min_eq_left h]
    linarith [min_le_left t N,le_max_left z 0]
  · rw [min_eq_right h]
    linarith [min_le_right t N,le_max_right z 0]

/-- Estimate a single row including the tail coefficient 1/2. -/
theorem truncated_row {r s θ m B R M : ℝ} {G F : ℝ → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hθ : 0 < θ) (hm : θ < m) (hrs : r = s*θ)
    (hM : 0 < M) (hg : ∀ᵐ z, 0 ≤ G z) (hi : Integrable (lag r G))
    (hgM : (∫ z, lag r G z) ≤ M) (hp : ∀ t, 0 < F t) (hb : ∀ t, F t ≤ B)
    (hsmall : ∀ t, R < t → F t ^ (m-θ) ≤ 1/(2*M)) (N : ℝ) :
    height r N (conv G (power m F)) ≤ M * (exp (r*R) * B^m) + height s N F ^ θ / 2 := by
  have hB := (hp 0).trans_le (hb 0)
  have hY : 0 < height s N F :=
    (mul_pos (Real.exp_pos _) (hp 0)).trans_le (cap_le hs hp hb N 0)
  let b := exp (r*R) * B^m + height s N F ^ θ * (1/(2*M))
  have hb' : 0 ≤ b := by unfold b; positivity
  have src (y : ℝ) : cap r N y * F y ^ m ≤ b := by
    rcases le_or_gt y R with h|h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((min_le_left y N).trans h) hr.le)) (Real.rpow_le_rpow (hp y).le (hb y) (hθ.trans hm).le)
        (Real.rpow_pos_of_pos (hp y) _).le (Real.exp_pos _).le
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have e : cap r N y * F y ^ m = (cap s N y * F y)^θ * F y ^ (m-θ) := by
        rw [Real.mul_rpow (show 0 ≤ cap s N y from (Real.exp_pos _).le) (hp y).le,
          mul_assoc, ← Real.rpow_add (hp y), show θ+(m-θ)=m by ring,cap,cap,← Real.exp_mul,hrs]
        ring_nf
      rw [e]
      exact mul_le_mul (Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (hp y)).le
        (cap_le hs hp hb N y) hθ.le) (hsmall y h) (Real.rpow_pos_of_pos (hp y) _).le
        (Real.rpow_pos_of_pos hY _).le
  apply ciSup_le
  intro t
  unfold conv power
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ z, lag r G z * b := by
      apply integral_mono_of_nonneg _ (hi.mul_const b)
      · filter_upwards [hg] with z hz
        calc
          _ ≤ (exp (r*max z 0) * cap r N (t-z)) * (G z * F (t-z)^m) :=
            mul_le_mul_of_nonneg_right (cap_shift hr N t z)
              (mul_nonneg hz (Real.rpow_pos_of_pos (hp _) _).le)
          _ = lag r G z * (cap r N (t-z) * F (t-z)^m) := by unfold lag; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (src _) (mul_nonneg (Real.exp_pos _).le hz)
      · exact hg.mono fun z hz => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg hz (Real.rpow_pos_of_pos (hp _) _).le)
    _ ≤ M * b := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hgM hb'
    _ = _ := by unfold b; field_simp

private theorem absorb {X₁ Y₁ C D θ : ℝ} (hθ : 0 < θ) (hx : 0 < X₁)
    (hy : 0 < Y₁) (hD : 0 ≤ D) (hf : X₁ ≤ C + Y₁^θ / 2)
    (hg : Y₁ ≤ D + X₁^θ⁻¹ / 2) : X₁ ≤ max (2*C) ((2*D)^θ) := by
  by_contra! h
  have h₁ : X₁ < Y₁^θ := by linarith [(max_lt_iff.mp h).1]
  have h₂ : 2*D < Y₁ := (Real.rpow_lt_rpow_iff (by positivity) hy.le hθ).mp
    ((max_lt_iff.mp h).2.trans h₁)
  have h₃ : Y₁ < X₁^θ⁻¹ := by linarith
  have h₄ := Real.rpow_lt_rpow hy.le h₃ hθ
  rw [Real.rpow_inv_rpow hx.le hθ.ne'] at h₄
  exact h₄.not_ge h₁.le

/-- Explicit constants for a common kernel moment M, core threshold R and
absolute bound B. In particular no constant depends on the truncation N. -/
theorem bootstrap {r s θ m ℓ B R M : ℝ} {G H F V : ℝ → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hθ : 0 < θ) (hℓ : θ < ℓ) (hm : θ⁻¹ < m)
    (hrs : r = s*θ) (hM : 0 < M)
    (hg : ∀ᵐ z, 0 ≤ G z) (hh : ∀ᵐ z, 0 ≤ H z)
    (ig : Integrable (lag r G)) (ih : Integrable (lag s H))
    (mg : (∫ z, lag r G z) ≤ M) (mh : (∫ z, lag s H z) ≤ M)
    (fp : ∀ t, 0 < F t) (vp : ∀ t, 0 < V t) (fb : ∀ t, F t ≤ B) (vb : ∀ t, V t ≤ B)
    (hV : ∀ t, R < t → V t ^ (ℓ-θ) ≤ 1/(2*M))
    (hF : ∀ t, R < t → F t ^ (m-θ⁻¹) ≤ 1/(2*M))
    (ef : F = conv G (power ℓ V)) (ev : V = conv H (power m F)) (x : ℝ) :
    let C := M * (exp (r*R) * B^ℓ)
    let D := M * (exp (s*R) * B^m)
    tilt r F x ≤ max (2*C) ((2*D)^θ) ∧ tilt s V x ≤ max (2*D) ((2*C)^θ⁻¹) := by
  have h₁ := truncated_row hr hs hθ hℓ hrs hM hg ig mg vp vb hV x
  have h₂ := truncated_row hs hr (inv_pos.mpr hθ) hm
    (by rw [hrs,mul_inv_cancel_right₀ hθ.ne']) hM hh ih mh fp fb hF x
  rw [← ef] at h₁
  rw [← ev] at h₂
  have hB := (fp 0).trans_le (fb 0)
  have hf := cap_le hr fp fb x x
  have hv := cap_le hs vp vb x x
  simp only [cap,min_self] at hf hv
  have hf' := (mul_pos (Real.exp_pos _) (fp x)).trans_le hf
  have hv' := (mul_pos (Real.exp_pos _) (vp x)).trans_le hv
  exact ⟨hf.trans (absorb hθ hf' hv' (by positivity) h₁ h₂),
    hv.trans (absorb (inv_pos.mpr hθ) hv' hf' (by positivity) h₂ (by simpa using h₁))⟩

/-- Choose strict interior weights for any strict return, also for sublinear m. -/
theorem interior_rates {c d ℓ m : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hm : 0 < m)
    (he : c < ℓ*d) (hprod : 1 < ℓ*m) :
    ∃ r s θ : ℝ, 0 < r ∧ r < c ∧ 0 < s ∧ s < d ∧ c < ℓ*s ∧ 0 < θ ∧
      θ < ℓ ∧ θ⁻¹ < m ∧ r = s*θ := by
  have h₁ := (div_lt_iff₀ hℓ).mpr (show c < d*ℓ by rwa [mul_comm d])
  have h₂ : c/ℓ < m*c := (div_lt_iff₀ hℓ).mpr (by
    rw [show m*c*ℓ = ℓ*m*c by ring]
    simpa using mul_lt_mul_of_pos_right hprod hc)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min h₁ h₂)
  have sp := (div_pos hc hℓ).trans hs
  have hc' : c < ℓ*s := by rw [mul_comm]; exact (div_lt_iff₀ hℓ).mp hs
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_iff₀ hm).mpr
    (show s < c*m by rw [mul_comm]; exact (lt_min_iff.mp hs').2))
  have rp := (div_pos sp hm).trans hr
  refine ⟨r,s,r/s,rp,hr',sp,(lt_min_iff.mp hs').1,hc',div_pos rp sp,
    (div_lt_iff₀ sp).mpr (hr'.trans hc'),?_,(mul_div_cancel₀ _ sp.ne').symm⟩
  rw [inv_div]
  exact (div_lt_iff₀ rp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hm).mp hr)

/-! ## Oriented solutions

The only kernel inputs in this section concern the lag variable. They require no
regularity at the diagonal. All pointwise equations are on the full oriented line.
-/

structure Kernel (d ω : ℝ) (G : ℝ → ℝ) : Prop where
  rate : 0 < d
  area : 0 < ω
  nonneg : ∀ᵐ z, 0 ≤ G z
  lower : ∃ a > 0, ∀ᵐ z, (if 0 ≤ z then a else 0) ≤ tilt d G z
  moments : ∀ r, 0 ≤ r → r < d → Integrable (lag r G)
  error : Integrable (remainder d ω G)

structure Profile (F : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < F x
  cont : Continuous F
  bounded : ∃ B, ∀ x, F x ≤ B
  vanishes : Tendsto F atTop (𝓝 0)

section Asymptotics

variable {d c b s m ℓ L ω : ℝ} {G H F V : ℝ → ℝ}

theorem Kernel.integrable (k : Kernel d ω G) : Integrable G := by
  have he : lag 0 G = G := by ext z; simp [lag]
  exact he ▸ k.moments 0 le_rfl k.rate

theorem Kernel.tilt_integrable (k : Kernel d ω G) (hb : 0 ≤ b) (hd : b < d) :
    Integrable (tilt b G) := by
  apply (k.moments b hb hd).mono
    ((show Continuous (fun t : ℝ => exp (b*t)) by fun_prop).aestronglyMeasurable.mul
      k.integrable.aestronglyMeasurable)
  filter_upwards with z
  change ‖exp (b*z) * G z‖ ≤ ‖lag b G z‖
  unfold lag
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (norm_nonneg _)

private theorem error_at (k : Kernel d ω G) (hb : 0 < b) (z : ℝ) :
    ‖tilt (-(max (d-b) 0)) (remainder d ω G) z‖ ≤ ‖remainder d ω G z‖ + ‖G z‖ := by
  let σ := max (d-b) 0
  have hl : 0 ≤ σ := le_max_right _ _
  have hu : σ ≤ d := max_le (by linarith) k.rate.le
  change ‖exp (-σ*z) * remainder d ω G z‖ ≤ ‖remainder d ω G z‖ + ‖G z‖
  rcases le_or_gt 0 z with hz|hz
  · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hz))) (norm_nonneg _)
  · apply le_add_of_nonneg_of_le (norm_nonneg _)
    rw [remainder,ite_eq_right hz.not_ge,sub_zero,tilt,← mul_assoc,← Real.exp_add,← add_mul,
      norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hz.le))

theorem Kernel.error_moment (k : Kernel d ω G) (hb : 0 < b) :
    Integrable (tilt (-(max (d-b) 0)) (remainder d ω G)) := by
  let σ := max (d-b) 0
  apply (k.error.norm.add k.integrable.norm).mono'
    ((show Continuous (fun t : ℝ => exp (-σ*t)) by fun_prop).aestronglyMeasurable.mul
      k.error.aestronglyMeasurable)
  exact ae_of_all _ (error_at k hb)

theorem Profile.small (h : Profile F) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ R, ∀ t, R < t → F t ^ a ≤ ε := by
  have ht := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp h.vanishes
  simp only [Real.zero_rpow ha.ne',Function.comp_def] at ht
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨R,fun t ht => (hR t ht.le).le⟩

theorem Profile.power_cont (h : Profile F) (m : ℝ) : Continuous (power m F) :=
  h.cont.rpow_const (fun t => Or.inl (h.pos t).ne')

theorem Profile.tilt_cont (h : Profile F) (m d : ℝ) : Continuous (tilt d (power m F)) :=
  (show Continuous (fun t : ℝ => exp (d*t)) by fun_prop).mul (h.power_cont _)

theorem Profile.past (h : Profile F) (hd : 0 < d) (hm : 0 < m) (x : ℝ) :
    IntegrableOn (tilt d (power m F)) (Iic x) := by
  obtain ⟨B,hB⟩ := h.bounded
  apply (integrableOn_exp_mul_Iic hd x).integrable.mul_bdd (h.power_cont m).aestronglyMeasurable
    (c := B^m)
  exact ae_of_all _ fun t => by
    unfold power
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (h.pos t) _).le]
    exact Real.rpow_le_rpow (h.pos t).le (hB t) hm.le

theorem tilt_power (h : Profile F) (m s d x : ℝ) :
    tilt d (power m F) x = exp ((d-m*s)*x) * (tilt s F x)^m := by
  unfold tilt power
  rw [Real.mul_rpow (Real.exp_pos _).le (h.pos x).le,← Real.exp_mul,
    ← mul_assoc,← Real.exp_add,show (d-m*s)*x + s*x*m = d*x by ring]

/-- Bootstrap a pair without making any initial exponential assumption. -/
theorem preliminary (k : Kernel c ω G) (j : Kernel d ω H) (hf : Profile F) (hv : Profile V)
    (hℓ : 0 < ℓ) (hm : 0 < m) (hp : 1 < ℓ*m) (he : c < ℓ*d)
    (ef : F = conv G (power ℓ V)) (ev : V = conv H (power m F)) :
    ∃ s B : ℝ, 0 < s ∧ c < ℓ*s ∧ ∀ t, tilt s V t ≤ B := by
  obtain ⟨r,s,θ,hr,hrc,hs,hsd,hcs,hθ,hθℓ,hθm,hrs⟩ := interior_rates k.rate hℓ hm he hp
  obtain ⟨B₁,bf⟩ := hf.bounded
  obtain ⟨B₂,bv⟩ := hv.bounded
  let B := max B₁ B₂
  let M := max 1 (max (∫ z, lag r G z) (∫ z, lag s H z))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨R₁,hR₁⟩ := hv.small (sub_pos.mpr hθℓ) (show 0 < 1/(2*M) by positivity)
  obtain ⟨R₂,hR₂⟩ := hf.small (sub_pos.mpr hθm) (show 0 < 1/(2*M) by positivity)
  let R := max R₁ R₂
  refine ⟨s,max (2*(M*(exp (s*R)*B^m))) ((2*(M*(exp (r*R)*B^ℓ)))^θ⁻¹),hs,hcs,fun t => ?_⟩
  exact (bootstrap (B := B) (R := R) hr hs hθ hθℓ hθm hrs hM k.nonneg j.nonneg
    (k.moments r hr.le hrc) (j.moments s hs.le hsd)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hf.pos hv.pos (fun t => (bf t).trans (le_max_left _ _))
    (fun t => (bv t).trans (le_max_right _ _))
    (fun t ht => hR₁ t ((le_max_left _ _).trans_lt ht))
    (fun t ht => hR₂ t ((le_max_right _ _).trans_lt ht)) ef ev t).2

theorem fast_power (k : Kernel d ω G) (hf : Profile F) (hm : 0 < m) (hds : d < m*s)
    {B : ℝ} (hb : ∀ t, tilt s F t ≤ B) :
    0 < ω * (∫ y, tilt d (power m F) y) ∧
    Tendsto (tilt d (conv G (power m F))) atTop (𝓝 (ω * (∫ y, tilt d (power m F) y))) := by
  let q := tilt d (power m F)
  have hq (t : ℝ) : 0 < q t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hf.pos t) _)
  have hc : Continuous q := hf.tilt_cont _ _
  have hB : 0 < B := (mul_pos (Real.exp_pos _) (hf.pos 0)).trans_le (hb 0)
  have bound (t : ℝ) : q t ≤ exp ((d-m*s)*t)*B^m := by
    unfold q
    rw [tilt_power hf m s]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (hf.pos _)).le (hb t) hm.le) (Real.exp_pos _).le
  have hneg := sub_neg.mpr hds
  have hi : Integrable q := by
    have hr : IntegrableOn q (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi hneg 0).integrable.mul_const (B^m)).mono'
        hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (hq t).le]
      exact bound t
    have hl : IntegrableOn q (Iic 0) := hf.past k.rate hm _
    simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hr
  refine ⟨mul_pos k.area (integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun t => (hq t).le) (hq 0).ne'),?_⟩
  obtain ⟨A,ha⟩ := hf.bounded
  have hall (t : ℝ) : ‖q t‖ ≤ max (A^m) (B^m) := by
    rw [Real.norm_of_nonneg (hq t).le]
    rcases le_total t 0 with ht|ht
    · apply le_max_of_le_left
      exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos (hf.pos t) _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos k.rate.le ht))).trans
        (Real.rpow_le_rpow (hf.pos t).le (ha _) hm.le)
    · exact le_max_of_le_right ((bound t).trans (mul_le_of_le_one_left
        (Real.rpow_pos_of_pos hB _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le ht))))
  apply fast_limit k.error hi hc hall
  have hlim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const (B^m)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun t => (hq t).le) bound

private theorem on_ray {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ t, 0 < f t)
    (hl : 0 < L) (ht : Tendsto f atTop (𝓝 L)) :
    ∃ a > 0, ∃ b > 0, ∀ t ≥ 0, a ≤ f t ∧ f t ≤ b := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.eventually
    (Ioo_mem_nhds (half_lt_self hl) (lt_add_one L)))
  let R := max 0 r
  have hn : (Icc 0 R).Nonempty := ⟨0,le_rfl,le_max_left _ _⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  refine ⟨min (f x) (L/2),lt_min (hp _) (half_pos hl), max (f y) (L+1),
    (hp _).trans_le (le_max_left _ _),fun t ht => ?_⟩
  rcases le_total t R with h|h
  · exact ⟨(min_le_left _ _).trans (hx ⟨ht,h⟩), (hy ⟨ht,h⟩).trans (le_max_left _ _)⟩
  have hb := hr t ((le_max_right _ _).trans h)
  exact ⟨(min_le_right _ _).trans hb.1.le, hb.2.le.trans (le_max_right _ _)⟩

theorem Profile.tilt_bounds (hf : Profile F) (hc : 0 < c) (hl : 0 < L)
    (ht : Tendsto (tilt c F) atTop (𝓝 L)) :
    ∃ a > 0, ∃ B > 0, (∀ t ≥ 0, a ≤ tilt c F t) ∧ ∀ t, tilt c F t ≤ B := by
  obtain ⟨a,ha,b,_,hb⟩ := on_ray (f := tilt c F)
    ((show Continuous (fun t : ℝ => exp (c*t)) by fun_prop).mul hf.cont)
    (fun t => mul_pos (Real.exp_pos _) (hf.pos t)) hl ht
  obtain ⟨A,hA⟩ := hf.bounded
  refine ⟨a,ha,max A b,(hf.pos 0).trans_le ((hA _).trans (le_max_left _ _)),
    fun t h => (hb t h).1,fun t => ?_⟩
  rcases le_total t 0 with h|h
  · exact le_max_of_le_left ((mul_le_of_le_one_left (hf.pos t).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le h))).trans (hA _))
  · exact le_max_of_le_right (hb t h).2

/-- Transfer both-sided comparison from the fast component to the other
equation. The negative half contributes its own strictly positive constant. -/
theorem power_comparison (k : Kernel d ω G) (hf : Profile F) (hc : 0 < c) (hm : 0 < m)
    (hl : 0 < L) (ht : Tendsto (tilt c F) atTop (𝓝 L)) :
    ∃ a > 0, ∃ B > 0, ∀ t ≥ 0,
      a * tail d (m*c) t ≤ conv G (power m F) t ∧ conv G (power m F) t ≤ B * tail d (m*c) t := by
  obtain ⟨a,ha,A,hA,h₁,h₂⟩ := hf.tilt_bounds hc hl ht
  obtain ⟨B,hB⟩ := hf.bounded
  obtain ⟨g,hg,hg'⟩ := k.lower
  let q := tilt d (power m F)
  have hq (t : ℝ) : 0 < q t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hf.pos t) _)
  let I := ∫ t in Iic 0, q t
  have hI : 0 < I := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (hq t).le) (hf.past k.rate hm 0)).mpr
    have hsupp : Iic 0 ⊆ Function.support q := fun t _ => (hq t).ne'
    rw [Set.inter_eq_self_of_subset_right hsupp,Real.volume_Iic]
    exact ENNReal.zero_lt_top
  let l := min (a^m) I
  have hpos : 0 < l := lt_min (Real.rpow_pos_of_pos ha _) hI
  let C := max (max (A^m) (B^m)) I
  have hC : 0 < C := hI.trans_le (le_max_right _ _)
  let K := max 1 (d-m*c)
  let M := ∫ z, ‖tilt (-(max (d-m*c) 0)) (remainder d ω G) z‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hω := k.area
  refine ⟨g*l,mul_pos hg hpos,ω*C + M*C*K,by positivity,fun t ht => ?_⟩
  refine end_comparison hg hω.le hC.le (le_max_left _ _) (le_max_right _ _) hg'
    (k.error_moment (mul_pos hm hc)) le_rfl (hf.tilt_cont _ _) (fun y => (hq y).le)
    (hf.past k.rate hm) ⟨min_le_right _ _, le_max_right _ _⟩ ?_ ?_ ht
  · intro y hy
    have hs : max (d-m*c) 0 ≤ d := max_le (sub_le_self _ (mul_pos hm hc).le) k.rate.le
    rw [mul_comm C]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs hy))
      ((Real.rpow_le_rpow (hf.pos y).le (hB y) hm.le).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (Real.rpow_pos_of_pos (hf.pos _) _).le
      (Real.exp_pos _).le
  · intro y hy
    rw [tilt_power hf m c,mul_comm l,mul_comm C]
    exact ⟨mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (Real.rpow_le_rpow ha.le (h₁ y hy) hm.le)) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
        (mul_pos (Real.exp_pos _) (hf.pos y)).le (h₂ y) hm.le).trans
        ((le_max_left _ _).trans (le_max_left _ _))) (Real.exp_pos _).le⟩

/-- Exact asymptotics of the second equation, for all three signs of d-mc. -/
theorem power_limits (k : Kernel d ω G) (hf : Profile F) (hc : 0 < c) (hm : 0 < m)
    (hl : 0 < L) (ht : Tendsto (tilt c F) atTop (𝓝 L)) :
    (d < m*c → Tendsto (tilt d (conv G (power m F))) atTop
      (𝓝 (ω * ∫ y, tilt d (power m F) y))) ∧
    (d = m*c → Tendsto (fun x => tilt d (conv G (power m F)) x / x) atTop (𝓝 (ω * L^m))) ∧
    (m*c < d → Tendsto (tilt (m*c) (conv G (power m F))) atTop
      (𝓝 ((∫ z, tilt (m*c) G z) * L^m))) := by
  obtain ⟨_,_,B,_,_,hb⟩ := hf.tilt_bounds hc hl ht
  have e (x : ℝ) : tilt (m*c) (power m F) x = (tilt c F x)^m := by
    rw [tilt_power hf m c,sub_self,zero_mul,Real.exp_zero,one_mul]
  have hv : Tendsto (tilt (m*c) (power m F)) atTop (𝓝 (L^m)) :=
    ((Real.continuousAt_rpow_const L m (Or.inl hl.ne')).tendsto.comp ht).congr
      (fun t => (e t).symm)
  have hB (x : ℝ) : ‖tilt (m*c) (power m F) x‖ ≤ B^m := by
    have hx : 0 < tilt c F x := mul_pos (Real.exp_pos _) (hf.pos _)
    rw [e,Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le]
    exact Real.rpow_le_rpow hx.le (hb x) hm.le
  refine ⟨fun he => (fast_power k hf hm he hb).2,?_,
    fun he => slow_limit (k.tilt_integrable (mul_pos hm hc).le he) (hf.tilt_cont _ _) hB hv⟩
  intro he
  subst d
  exact resonant_limit k.error (hf.past k.rate hm) (hf.tilt_cont _ _) hB hv

/-- The statement for one fixed oriented pair. The leading constant of the
fast component is written as its tilted mass. -/
structure EndResult (c d ℓ m ω : ℝ) (F V H : ℝ → ℝ) : Prop where
  positive : 0 < ω * ∫ y, tilt c (power ℓ V) y
  fast : Tendsto (tilt c F) atTop (𝓝 (ω * ∫ y, tilt c (power ℓ V) y))
  bounds : ∃ a > 0, ∃ B > 0, ∀ x ≥ 0,
    (a * exp (-c*x) ≤ F x ∧ F x ≤ B * exp (-c*x)) ∧
    (a * tail d (m*c) x ≤ V x ∧ V x ≤ B * tail d (m*c) x)
  faster : d < m*c → Tendsto (tilt d V) atTop (𝓝 (ω * ∫ y, tilt d (power m F) y))
  resonant : d = m*c → Tendsto (fun x => tilt d V x / x) atTop
    (𝓝 (ω * (ω * ∫ y, tilt c (power ℓ V) y)^m))
  slower : m*c < d → Tendsto (tilt (m*c) V) atTop
    (𝓝 ((∫ z, tilt (m*c) H z) * (ω * ∫ y, tilt c (power ℓ V) y)^m))

theorem outward (k : Kernel c ω G) (j : Kernel d ω H) (hf : Profile F) (hv : Profile V)
    (hℓ : 0 < ℓ) (hm : 0 < m) (hp : 1 < ℓ*m) (he : c < ℓ*d)
    (ef : F = conv G (power ℓ V)) (ev : V = conv H (power m F)) :
    EndResult c d ℓ m ω F V H := by
  obtain ⟨s,B,_,hs,hb⟩ := preliminary k j hf hv hℓ hm hp he ef ev
  obtain ⟨hl,ht⟩ := fast_power k hv hℓ hs hb
  rw [← ef] at ht
  obtain ⟨h₁,h₂,h₃⟩ := power_limits j hf k.rate hm hl ht
  rw [← ev] at h₁ h₂ h₃
  refine ⟨hl,ht,?_,h₁,h₂,h₃⟩
  obtain ⟨a,ha,b,hb',hfa,hfb⟩ := hf.tilt_bounds k.rate hl ht
  obtain ⟨a',ha',b',_,hV⟩ := power_comparison j hf k.rate hm hl ht
  rw [← ev] at hV
  refine ⟨min a a',lt_min ha ha',max b b',hb'.trans_le (le_max_left _ _),fun x hx => ?_⟩
  have hq : 0 ≤ tail d (m*c) x :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (J_nonneg _ hx))
  constructor
  · rw [neg_mul,Real.exp_neg,mul_comm (min _ _),mul_comm (max _ _)]
    exact ⟨(inv_mul_le_iff₀ (Real.exp_pos _)).mpr ((min_le_left _ _).trans (hfa x hx)),
      (le_inv_mul_iff₀ (Real.exp_pos _)).mpr ((hfb x).trans (le_max_left _ _))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hq).trans (hV x hx).1,
      (hV x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)⟩

/-- Relabel independently on each end. -/
def Oriented (c d ℓ m ω : ℝ) (G H F V : ℝ → ℝ) : Prop :=
  (c < ℓ*d → EndResult c d ℓ m ω F V H) ∧
  (ℓ*d ≤ c → EndResult d c m ℓ ω V F G)

theorem one_end (k : Kernel c ω G) (j : Kernel d ω H) (hf : Profile F) (hv : Profile V)
    (hℓ : 0 < ℓ) (hm : 0 < m) (hp : 1 < ℓ*m)
    (ef : F = conv G (power ℓ V)) (ev : V = conv H (power m F)) :
    Oriented c d ℓ m ω G H F V := by
  refine ⟨fun he => outward k j hf hv hℓ hm hp he ef ev,fun he => ?_⟩
  have hp' : 1 < m*ℓ := by rwa [mul_comm]
  have hr := strict_return j.rate hp' he
  exact outward j k hv hf hm hℓ hp'
    (hr.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le)) ev ef

end Asymptotics

def rev (f : ℝ → ℝ) := fun t => f (-t)

theorem convRev_eq (G f : ℝ → ℝ) : convRev G f = conv (rev G) f := by
  funext t
  unfold conv convRev rev
  rw [← integral_neg_eq_self (fun z => G z * f (t+z)) volume]
  simp only [sub_eq_add_neg]

theorem Profile.reverse {f : ℝ → ℝ} (h : Profile f) (hl : Tendsto f atBot (𝓝 0)) :
    Profile (rev f) := by
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨fun _ => h.pos _,h.cont.comp continuous_neg,⟨B,fun _ => hB _⟩,
    hl.comp tendsto_neg_atTop_atBot⟩

/-- Two-ended result for the actual unmultiplied cylinder equations. -/
theorem both_ends {p : Cylinder} {Z : Raw} {ω : ℝ}
    (kg : Kernel p.B ω p.G) (kh : Kernel p.A ω (rev p.G))
    (hu : Profile Z.1) (hv : Profile Z.2)
    (hl : Tendsto Z.1 atBot (𝓝 0)) (hl' : Tendsto Z.2 atBot (𝓝 0))
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P*p.Q) (he : Z = T p 0 Z) :
    Oriented p.A p.B p.Q p.P ω (rev p.G) p.G (rev Z.1) (rev Z.2) ∧
    Oriented p.B p.A p.Q p.P ω p.G (rev p.G) Z.1 Z.2 := by
  have h₁ : Z.1 = conv p.G (power p.Q Z.2) := by
    simpa only [T,zero_mul,Real.exp_zero,one_mul,power] using! congrArg Prod.fst he
  have h₂ : Z.2 = convRev p.G (power p.P Z.1) := congrArg Prod.snd he
  have hprod : 1 < p.Q*p.P := by rwa [mul_comm]
  refine ⟨one_end kh kg (hu.reverse hl) (hv.reverse hl') hq hp hprod ?_ ?_,
    one_end kg kh hu hv hq hp hprod h₁ (h₂.trans (convRev_eq _ _))⟩
  · rw [← convRev_eq]
    funext t
    change Z.1 (-t) = _
    rw [congrFun h₁]
    simp only [conv,convRev,power,rev,neg_add,sub_eq_add_neg]
  · funext t
    change Z.2 (-t) = _
    rw [congrFun h₂]
    simp only [conv,convRev,power,rev,neg_sub,show ∀ z : ℝ, z-t = -t+z from fun z => by ring]

/-! ## From the physical radial kernel to the two oriented equations -/

def polarMeasure (n ω : ℝ) := ENNReal.ofReal ω • radialMeasure n

theorem polar_energy {n ω β m a : ℝ} {X₀ : Secant.Profile}
    (hω : 0 < ω) (h : Secant.Energy (polarMeasure n ω) β m X₀)
    (hn : n = (a+β)*(m+1)) (hx : Secant.Decreasing X₀) :
    Integrable (fun t => Secant.cylinder a X₀ t ^ (m+1)) := by
  have hi := h.2
  unfold IntegrableOn polarMeasure at hi
  rw [Measure.restrict_smul,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hω)
    ENNReal.ofReal_ne_top] at hi
  exact cylinder_energy ⟨h.1,hi⟩ hn hx

/-- The mass factor of the sphere is allowed in the radial measure. -/
def solutionOfPolarEnergy {π : Secant.Parameters} {X₀ Y : Secant.Profile} {n ω : ℝ}
    (hω : 0 < ω) (hμ : π.T.μ = polarMeasure n ω) (hn : n = (π.A + π.β) * (π.P + 1))
    (hx : Secant.Decreasing X₀) (hy : Secant.Decreasing Y)
    (ex : ∀ h, Secant.Equation π.T (Secant.source π.γ π.Q (Secant.dilate π.B h Y))
      (Secant.dilate π.A h X₀))
    (ey : ∀ h, Secant.Equation π.T (Secant.source π.β π.P (Secant.dilate π.A h X₀))
      (Secant.dilate π.B h Y))
    (ux : ∀ h, Secant.Energy π.T.μ π.β π.P (Secant.dilate π.A h X₀))
    (uy : ∀ h, Secant.Energy π.T.μ π.γ π.Q (Secant.dilate π.B h Y)) : Secant.Solution π := by
  have he := ux 0
  rw [Secant.dilate_zero, hμ] at he
  have ht := cylinder_limits π.a (show 0 < π.P+1 by linarith [π.p]) hx (polar_energy hω he hn hx)
  exact ⟨X₀,Y,hx,hy,ex,ey,ux,uy,ht.1,ht.2⟩

theorem log_radius {n ω : ℝ} (hω : 0 < ω) (f : ℝ → ℝ) :
    (∫ r in Ioi 0, f r ∂polarMeasure n ω) = ω * ∫ t, exp (n*t) * f (exp t) := by
  unfold polarMeasure radialMeasure
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hω.le,smul_eq_mul,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he := integral_image_eq_integral_abs_deriv_smul (f := exp) (f' := exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => (ENNReal.ofReal (r^(n-1))).toReal • f r)
  rw [image_univ,Real.range_exp,setIntegral_univ] at he
  rw [he]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [abs_of_pos (Real.exp_pos _),ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
    smul_eq_mul,smul_eq_mul,← Real.exp_mul,← mul_assoc,← Real.exp_add]
  rw [show t + t*(n-1) = n*t by ring]

private theorem source_scale {b β m n : ℝ} {Y : Secant.Profile}
    (hn : n = (b+β)*(m+1)) (hy : Secant.Decreasing Y) (s : ℝ) :
    exp (n*s) * Secant.source β m Y (exp s) =
      exp (b*s) * power m (Secant.cylinder b Y) s := by
  have h := Real.exp_pos s
  have hY := hy.1 _ h
  simp only [Secant.source,Secant.physical,Secant.factor,power,Secant.cylinder,
    ← Real.exp_mul,Real.mul_rpow (Real.exp_pos _).le hY.le,← mul_assoc,← Real.exp_add]
  rw [hn]
  congr 2
  ring

/-- Diagonal values of K are immaterial. -/
theorem cylinder_equation {T₀ : Secant.RadialKernel} {n ω a b β m : ℝ} {X₀ Y G : ℝ → ℝ}
    (hω : 0 < ω) (hμ : T₀.μ = polarMeasure n ω) (hn : n = (b+β)*(m+1))
    (hk : ∀ t s, t ≠ s → ω * exp (a*t) * exp (b*s) * T₀.K (exp t) (exp s) = G (t-s))
    (hy : Secant.Decreasing Y) (he : Secant.Equation T₀ (Secant.source β m Y) X₀) :
    Secant.cylinder a X₀ = conv G (power m (Secant.cylinder b Y)) := by
  funext t
  rw [Secant.cylinder,(he _ (Real.exp_pos t)).2,hμ,log_radius hω,conv,
    ← integral_sub_left_eq_self
      (fun z => G z * power m (Secant.cylinder b Y) (t-z)) volume t,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne t] with s hs
  rw [sub_sub_cancel,← hk t s (Ne.symm hs)]
  linear_combination (exp (a*t)*ω*T₀.K (exp t) (exp s)) * source_scale hn hy s

def cylinderKernel (π : Secant.Parameters) (ω : ℝ) (z : ℝ) :=
  ω * exp (π.A*z) * π.T.K (exp z) 1

theorem cylinderKernel_eq {π : Secant.Parameters} {ω : ℝ}
    (hom : ∀ a r s : ℝ, 0 < a → 0 < r → 0 < s → r ≠ s →
      π.T.K (a*r) (a*s) = a ^ (-(π.A + π.B)) * π.T.K r s) (t s : ℝ) (hne : t ≠ s) :
    ω * exp (π.A*t) * exp (π.B*s) * π.T.K (exp t) (exp s) = cylinderKernel π ω (t-s) := by
  have h : exp (t-s) ≠ 1 := by
    rw [Ne,Real.exp_eq_one_iff,sub_eq_zero]
    exact hne
  have hk := hom (exp s) (exp (t-s)) 1 (Real.exp_pos _) (Real.exp_pos _) one_pos h
  rw [← Real.exp_add,show s+(t-s) = t by ring,mul_one,← Real.exp_mul] at hk
  have he : exp (π.A*t) * exp (π.B*s) * exp (s * (-(π.A + π.B))) = exp (π.A*(t-s)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [hk,cylinderKernel,← he]
  ring

/-- Angular factor after removal of the two elementary exponentials. -/
def shape (c d : ℝ) (G : ℝ → ℝ) (z : ℝ) :=
  exp (d * max z 0 + c * max (-z) 0) * G z

private theorem exp_shape_integrable {ω r : ℝ} {j : ℝ → ℝ} {S : Set ℝ}
    (hi : Integrable (fun t => j t - ω))
    (he : IntegrableOn (fun t => exp (r*t)) S)
    (hs : ∀ t ∈ S, r*t ≤ 0) (hm : MeasurableSet S) :
    IntegrableOn (fun t => exp (r*t) * j t) S := by
  have hb : IntegrableOn (fun t => exp (r*t) * (j t - ω)) S := by
    refine (hi.integrableOn (s := S)).integrable.bdd_mul
      (show Continuous (fun t => exp (r*t)) by fun_prop).aestronglyMeasurable (c := 1) ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (hs t ht)
  apply (hb.integrable.add (he.integrable.mul_const ω)).congr
  filter_upwards with t
  simp only [Pi.add_apply]
  ring

/-- Sufficient angular input for *all* moments below the outward rate.
An L¹ angular error covers both a locally integrable singularity at the
diagonal and the integrable error at infinity. -/
theorem kernel_of_shape {c d ω a : ℝ} {G : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 < d) (hω : 0 < ω) (ha : 0 < a)
    (hl : ∀ z, z ≠ 0 → a ≤ shape c d G z)
    (hi : Integrable (fun z => shape c d G z - ω)) : Kernel d ω G := by
  have hg : ∀ᵐ z, 0 ≤ G z := by
    filter_upwards [volume.ae_ne 0] with z hz
    exact (pos_of_mul_pos_right (ha.trans_le (hl z hz)) (Real.exp_pos _).le).le
  have pos (z : ℝ) (hz : 0 ≤ z) : shape c d G z = tilt d G z := by
    simp [shape,tilt,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz)]
  have neg (z : ℝ) (hz : z ≤ 0) : shape c d G z = exp (c * (-z)) * G z := by
    simp [shape,max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
  refine ⟨hd,hω,hg,⟨a,ha,?_⟩,?_,?_⟩
  · filter_upwards [volume.ae_ne 0,hg] with z hz h
    split
    · rename_i hpos
      rw [← pos z hpos]
      exact hl z hz
    · exact mul_nonneg (Real.exp_pos _).le h
  · intro r _ hr
    have left : IntegrableOn (lag r G) (Iic 0) := by
      apply (exp_shape_integrable hi (integrableOn_exp_mul_Iic hc 0)
        (fun t ht => mul_nonpos_of_nonneg_of_nonpos hc.le ht) measurableSet_Iic).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
      rw [neg z hz,← mul_assoc,← Real.exp_add,lag,max_eq_right hz]
      simp
    have right : IntegrableOn (lag r G) (Ioi 0) := by
      apply (exp_shape_integrable hi (integrableOn_exp_mul_Ioi (sub_neg.mpr hr) 0)
        (fun t ht => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) (le_of_lt ht))
        measurableSet_Ioi).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [pos z (le_of_lt hz),tilt,← mul_assoc,← Real.exp_add,lag,max_eq_left (le_of_lt hz),
        show (r-d)*z + d*z = r*z by ring]
    simpa only [Iic_union_Ioi,integrableOn_univ] using left.union right
  · have left : IntegrableOn (remainder d ω G) (Iic 0) := by
      apply (exp_shape_integrable hi (integrableOn_exp_mul_Iic (add_pos hd hc) 0)
        (fun t ht => mul_nonpos_of_nonneg_of_nonpos (add_pos hd hc).le ht)
        measurableSet_Iic).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (volume.ae_ne 0)] with z hz hn
      rw [neg z hz,← mul_assoc,← Real.exp_add,show (d+c)*z + c*(-z) = d*z by ring,
        remainder,ite_eq_right (not_le.mpr (lt_of_le_of_ne hz hn)),sub_zero,tilt]
    have right : IntegrableOn (remainder d ω G) (Ioi 0) := by
      apply (hi.integrableOn (s := Ioi 0)).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [pos z (le_of_lt hz),remainder,ite_eq_left (le_of_lt hz)]
    simpa only [Iic_union_Ioi,integrableOn_univ] using left.union right

theorem shape_rev (c d : ℝ) (G : ℝ → ℝ) (z : ℝ) :
    shape d c (rev G) z = shape c d G (-z) := by
  simp only [shape,rev,neg_neg,add_comm]

theorem profile_of_limits {f : ℝ → ℝ} (hp : ∀ t, 0 < f t) (hc : Continuous f)
    (hl : Tendsto f atBot (𝓝 0)) (hr : Tendsto f atTop (𝓝 0)) : Profile f := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hc.continuousOn
  refine ⟨hp,hc,⟨max 1 M,fun t => ?_⟩,hr⟩
  rcases le_total t a with ht|ht
  · exact (ha t ht).le.trans (le_max_left _ _)
  rcases le_total b t with ht'|ht'
  · exact (hb t ht').le.trans (le_max_left _ _)
  exact (hM (mem_image_of_mem f ⟨ht,ht'⟩)).trans (le_max_right _ _)

def toCylinder (π : Secant.Parameters) (ω : ℝ) : Cylinder :=
  ⟨π.A,π.B,π.P,π.Q,cylinderKernel π ω⟩

theorem radial_system {π : Secant.Parameters} {n ω : ℝ} (z : Secant.Solution π)
    (hω : 0 < ω) (hμ : π.T.μ = polarMeasure n ω)
    (h₁ : n = (π.A+π.β)*(π.P+1)) (h₂ : n = (π.B+π.γ)*(π.Q+1))
    (hs : ∀ r s, 0 < r → 0 < s → π.T.K r s = π.T.K s r)
    (hom : ∀ a r s : ℝ, 0 < a → 0 < r → 0 < s → r ≠ s →
      π.T.K (a*r) (a*s) = a ^ (-(π.A + π.B)) * π.T.K r s) :
    let Z : Raw := (Secant.cylinder π.A z.X,Secant.cylinder π.B z.Y)
    Z = T (toCylinder π ω) 0 Z := by
  have hx := z.eqX 0
  have hy := z.eqY 0
  simp only [Secant.dilate_zero] at hx hy
  have hk (t s : ℝ) (h : t ≠ s) :
      ω * exp (π.B*t) * exp (π.A*s) * π.T.K (exp t) (exp s) =
        rev (cylinderKernel π ω) (t-s) := by
    rw [rev,neg_sub,← cylinderKernel_eq hom s t h.symm,
      hs _ _ (Real.exp_pos t) (Real.exp_pos s)]
    ring
  have he₁ := cylinder_equation hω hμ h₂ (cylinderKernel_eq hom) z.y hx
  have he₂ := cylinder_equation hω hμ h₁ hk z.x hy
  rw [← convRev_eq] at he₂
  refine Prod.ext ?_ he₂
  funext t
  simpa only [T,toCylinder,zero_mul,Real.exp_zero,one_mul,power] using! congrFun he₁ t

/-- The physical corollary needs only a lower bound and integrability of
the angular error in addition to the polar measure and scaling identities.
Neither a tail equivalent nor a bound in an exponential weight is assumed. -/
theorem radial_ends {π : Secant.Parameters} {n ω a : ℝ} (z : Secant.Solution π)
    (hω : 0 < ω) (hμ : π.T.μ = polarMeasure n ω)
    (h₁ : n = (π.A+π.β)*(π.P+1)) (h₂ : n = (π.B+π.γ)*(π.Q+1))
    (hs : ∀ r s, 0 < r → 0 < s → π.T.K r s = π.T.K s r)
    (hom : ∀ a r s : ℝ, 0 < a → 0 < r → 0 < s → r ≠ s →
      π.T.K (a*r) (a*s) = a ^ (-(π.A + π.B)) * π.T.K r s)
    (hx : Continuous (Secant.cylinder π.A z.X)) (hy : Continuous (Secant.cylinder π.B z.Y))
    (ha : 0 < a) (hl : ∀ t, t ≠ 0 → a ≤ shape π.A π.B (cylinderKernel π ω) t)
    (hi : Integrable (fun t => shape π.A π.B (cylinderKernel π ω) t - ω)) :
    let G := cylinderKernel π ω
    let F := Secant.cylinder π.A z.X
    let V := Secant.cylinder π.B z.Y
    Oriented π.A π.B π.Q π.P ω (rev G) G (rev F) (rev V) ∧
    Oriented π.B π.A π.Q π.P ω G (rev G) F V := by
  have k := kernel_of_shape π.a π.b hω ha hl hi
  have j : Kernel π.A ω (rev (cylinderKernel π ω)) := by
    apply kernel_of_shape π.b π.a hω ha
    · intro t ht
      rw [shape_rev]
      exact hl _ (neg_ne_zero.mpr ht)
    · simp_rw [shape_rev]
      exact hi.comp_neg
  have hy₀ := z.energyY 0
  rw [Secant.dilate_zero,hμ] at hy₀
  have hlim := cylinder_limits π.b (show 0 < π.Q+1 by linarith [π.q]) z.y
    (polar_energy hω hy₀ h₂ z.y)
  exact both_ends (p := toCylinder π ω)
    (Z := (Secant.cylinder π.A z.X, Secant.cylinder π.B z.Y)) k j
    (profile_of_limits (fun t => mul_pos (Real.exp_pos _) (z.x.1 _ (Real.exp_pos t))) hx z.bot z.top)
    (profile_of_limits (fun t => mul_pos (Real.exp_pos _) (z.y.1 _ (Real.exp_pos t))) hy hlim.1 hlim.2)
    z.bot hlim.1 (zero_lt_one.trans_le π.p) (zero_lt_one.trans_le π.q) π.pq
    (radial_system z hω hμ h₁ h₂ hs hom)

/-! ## Weighted range of the physical remainder -/

def FiniteEnd (d : ℝ) (F : ℝ → ℝ) :=
  ∃ L > 0, Tendsto (tilt d F) atTop (𝓝 L)

/-- Build a genuine member of the compactified space from its two separate
finite limits. Endpoint values are determined, even though W acts on ℝ. -/
theorem weighted_lift {a b : ℝ} {F : ℝ → ℝ} (hc : Continuous F)
    (hl : FiniteEnd a (rev F)) (hr : FiniteEnd b F) :
    ∃ f : C(EReal,ℝ), 0 < f ⊥ ∧ 0 < f ⊤ ∧ ∀ t : ℝ, weight a b t * f t = F t := by
  obtain ⟨l,hl,ht⟩ := hl
  obtain ⟨r,hr,hu⟩ := hr
  let g := fun t => F t / weight a b t
  have hg : Continuous g := by
    unfold g weight
    exact hc.div (by fun_prop) (fun t => (Real.exp_pos _).ne')
  let f := EReal.rec (motive := fun _ => ℝ) l g r
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    induction t using EReal.rec with
    | bot =>
      rw [← continuousWithinAt_compl_self,ContinuousWithinAt,EReal.nhdsWithin_bot,
        tendsto_map'_iff]
      refine (ht.comp tendsto_neg_atBot_atTop).congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      change tilt a (rev F) (-x) = g x
      simp only [tilt,rev,neg_neg,g,weight,max_eq_right hx,
        max_eq_left (neg_nonneg.mpr hx),mul_zero,sub_zero,neg_mul,Real.exp_neg,div_inv_eq_mul]
      ring
    | coe x =>
      rw [ContinuousAt,EReal.nhds_coe,tendsto_map'_iff]
      exact hg.tendsto x
    | top =>
      rw [← continuousWithinAt_compl_self,ContinuousWithinAt,EReal.nhdsWithin_top,
        tendsto_map'_iff]
      refine hu.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      change tilt b F x = g x
      simp only [tilt,g,weight,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
        mul_zero,zero_sub,Real.exp_neg,div_inv_eq_mul,mul_comm]
  refine ⟨⟨f,hcont⟩,hl,hr,fun t => ?_⟩
  exact mul_div_cancel₀ _ (show weight a b t ≠ 0 from (Real.exp_pos _).ne')

def reduced (a : Marks) (i : Bool) (G f : ℝ → ℝ) (x : ℝ) :=
  conv G f x -
    (χ a i true x * conv G (fun y => χ a i true y * f y) x +
     χ a i false x * conv G (fun y => χ a i false y * f y) x)

theorem S_rows (a : Marks) (p : Cylinder) (Z : Raw) :
    S a p 0 Z = (reduced a true p.G (power p.Q Z.2),
      reduced a false (rev p.G) (power p.P Z.1)) := by
  apply Prod.ext
  · funext t
    simp only [S,T,N,Prod.fst_sub,Pi.sub_apply,zero_mul,Real.exp_zero,one_mul]
    rfl
  · funext t
    change convRev p.G (power p.P Z.1) t - cutRow a false p.G p.P Z.1 t = _
    simp only [reduced,← convRev_eq]
    rfl

private theorem conv_cont {G f : ℝ → ℝ} {B : ℝ} (hi : Integrable G) (hc : Continuous f)
    (hb : ∀ t, ‖f t‖ ≤ B) : Continuous (conv G f) := by
  refine continuous_of_dominated (F := fun t z => G z * f (t-z))
    (bound := fun z => ‖G z‖ * B)
    (fun t => (bounded_remainder hi hc hb t).aestronglyMeasurable)
    (fun t => ae_of_all _ fun z => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
    (hi.norm.mul_const B) (ae_of_all _ fun z => ?_)
  exact continuous_const.mul (hc.comp (continuous_id.sub continuous_const))

theorem χ_bounds (a : Marks) (i e : Bool) (x : ℝ) : 0 ≤ χ a i e x ∧ χ a i e x ≤ 1 := by
  unfold χ
  split
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem reduced_cont (a : Marks) (i : Bool) {G f : ℝ → ℝ} {B : ℝ}
    (hi : Integrable G) (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
    Continuous (reduced a i G f) := by
  have h (e : Bool) : Continuous (fun x => χ a i e x *
      conv G (fun y => χ a i e y * f y) x) := by
    refine (χ_cont _ _ _).mul (conv_cont hi ((χ_cont _ _ _).mul hc) (B := B) ?_)
    intro t
    rw [norm_mul,Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bounds _ _ _ _).2).trans (hb t)
  exact (conv_cont hi hc hb).sub ((h true).add (h false))

def flipEnds (a : Marks) : Marks := fun e => a (!e)

theorem rev_conv (G f : ℝ → ℝ) : rev (conv G f) = conv (rev G) (rev f) := by
  rw [← convRev_eq]
  funext t
  simp only [rev,conv,convRev,neg_add,sub_eq_add_neg]

theorem rev_reduced (a : Marks) (i : Bool) (G f : ℝ → ℝ) :
    rev (reduced a i G f) = reduced (flipEnds a) i (rev G) (rev f) := by
  have h (e : Bool) (t : ℝ) : χ a i e (-t) = χ (flipEnds a) i (!e) t := by
    cases e <;> simp [χ,flipEnds]
  have he (e : Bool) : rev (fun y => χ a i e y * f y) =
      (fun y => χ (flipEnds a) i (!e) y * rev f y) := by funext y; rw [rev,h]; rfl
  funext t
  have h₁ (g : ℝ → ℝ) : conv G g (-t) = conv (rev G) (rev g) t := congrFun (rev_conv G g) t
  change reduced a i G f (-t) = _
  simp only [reduced,h₁,he,h,Bool.not_true,Bool.not_false,add_comm]

section Range

variable {d ω B : ℝ} {G f : ℝ → ℝ}

private theorem cut_limit (k : Kernel d ω G) (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hb : ∀ t, ‖f t‖ ≤ B) :
    FiniteEnd d (conv G (fun y => (1 - Real.smoothTransition y) * f y)) := by
  let g := fun y => (1 - Real.smoothTransition y) * f y
  have hc : Continuous g := (continuous_const.sub Real.smoothTransition.continuous).mul hf
  have hq : Continuous (tilt d g) :=
    (show Continuous (fun x : ℝ => exp (d*x)) by fun_prop).mul hc
  have hz (t : ℝ) (ht : 1 ≤ t) : tilt d g t = 0 := by
    simp only [tilt,g,Real.smoothTransition.one_of_one_le ht,sub_self,zero_mul,mul_zero]
  have hgb (t : ℝ) : ‖g t‖ ≤ B := by
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (Real.smoothTransition.nonneg _))).trans (hb t)
  have hB := (norm_nonneg _).trans (hb 0)
  have htb (t : ℝ) : ‖tilt d g t‖ ≤ exp d * B := by
    rcases le_total 1 t with ht|ht
    · rw [hz _ ht,norm_zero]
      positivity
    · rw [tilt,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right k.rate.le ht))
        (hgb t) (norm_nonneg _) (Real.exp_pos _).le
  have hi : Integrable (tilt d g) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Iic 1) ?_).mp
      ((integrableOn_exp_mul_Iic k.rate 1).integrable.mul_bdd
        hc.aestronglyMeasurable (ae_of_all _ hgb))
    exact fun t ht => le_of_not_gt fun h => ht (hz t h.le)
  have hpos : 0 < ∫ t, tilt d g t := by
    refine integral_pos_of_integrable_nonneg_nonzero hq hi (fun t => ?_) (x := 0) ?_
    · exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (hp _).le)
    · simpa [tilt,g] using (hp 0).ne'
  exact ⟨_,mul_pos k.area hpos,fast_limit k.error hi hq htb
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => (hz t ht).symm))⟩

/-- A frozen mark removes the complete same-end source beyond the cutoff.
For an unmarked row only the ordinary fast limit is used. -/
theorem reduced_limit {a : Marks} {i : Bool} (k : Kernel d ω G)
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (free : a false ≠ some i → FiniteEnd d (conv G f)) :
    FiniteEnd d (reduced a i G f) := by
  have hm (x : ℝ) (hx : 1 ≤ x) : χ a i true x = 0 := by
    unfold χ
    split
    · exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)
    · rfl
  by_cases h : a false = some i
  · obtain ⟨L,hl,ht⟩ := cut_limit k hf hp hb
    refine ⟨L,hl,ht.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have he (t : ℝ) : χ a i false t = Real.smoothTransition t := by simp [χ,h]
    simp only [tilt,reduced,hm x hx,zero_mul,zero_add,he,Real.smoothTransition.one_of_one_le hx,
      one_mul,conv]
    have hb' (y : ℝ) : ‖Real.smoothTransition y * f y‖ ≤ B := by
      rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hb _)
    rw [← integral_sub (bounded_remainder k.integrable hf hb x)
      (bounded_remainder (q := fun y => Real.smoothTransition y * f y)
        k.integrable (Real.smoothTransition.continuous.mul hf) hb' x)]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    ring
  · obtain ⟨L,hl,ht⟩ := free h
    refine ⟨L,hl,ht.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have he : χ a i false x = 0 := by simp [χ,h]
    simp only [tilt,reduced,hm x hx,he,zero_mul,add_zero,sub_zero]

/-- For either row, build both endpoint limits of the normalized remainder. -/
theorem lift_row {a : Marks} {i : Bool} {c : ℝ}
    (k : Kernel d ω G) (j : Kernel c ω (rev G))
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (freeL : a true ≠ some i → FiniteEnd c (rev (conv G f)))
    (freeR : a false ≠ some i → FiniteEnd d (conv G f)) :
    ∃ v : C(EReal,ℝ), 0 < v ⊥ ∧ 0 < v ⊤ ∧ ∀ t : ℝ, weight c d t * v t = reduced a i G f t := by
  apply weighted_lift (reduced_cont a i k.integrable hf hb) _ (reduced_limit k hf hp hb freeR)
  rw [rev_reduced]
  simp_rw [rev_conv] at freeL
  exact reduced_limit j (hf.comp continuous_neg) (fun t => hp (-t)) (fun t => hb (-t)) freeL

theorem Profile.power_bdd {m : ℝ} (h : Profile f) (hm : 0 < m) :
    ∃ B, ∀ t, ‖power m f t‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨B^m,fun t => ?_⟩
  rw [power,Real.norm_of_nonneg (Real.rpow_pos_of_pos (h.pos t) _).le]
  exact Real.rpow_le_rpow (h.pos t).le (hB t) hm.le

end Range

/-- Frozen marks may become unnecessary under perturbations. Every unmarked
direction must retain a strict margin, with the two ends treated separately. -/
def Compatible (a : Marks) (p : Cylinder) : Prop :=
  (a true ≠ some true → p.A < p.Q*p.B) ∧ (a false ≠ some true → p.B < p.Q*p.A) ∧
  (a true ≠ some false → p.B < p.P*p.A) ∧ (a false ≠ some false → p.A < p.P*p.B)

theorem compatible_frozen {p : Cylinder} (ha : 0 < p.A) (hb : 0 < p.B)
    (hp : 0 < p.P) (hpq : 1 < p.P*p.Q) : Compatible (frozen p) p := by
  obtain ⟨h₁,h₂⟩ := mark_iff (P := p.P) (Q := p.Q) (c := p.A) hp hb hpq
  obtain ⟨h₃,h₄⟩ := mark_iff (P := p.P) (Q := p.Q) (c := p.B) hp ha hpq
  exact ⟨fun h => lt_of_not_ge (mt h₁.mpr h),fun h => lt_of_not_ge (mt h₃.mpr h),
    fun h => lt_of_not_ge (mt h₂.mpr h),fun h => lt_of_not_ge (mt h₄.mpr h)⟩

theorem compatible_near {I : Type*} [TopologicalSpace I] {s : I} {p : I → Cylinder}
    {a : Marks} (h : Compatible a (p s))
    (ha : ContinuousAt (fun i => (p i).A) s) (hb : ContinuousAt (fun i => (p i).B) s)
    (hp : ContinuousAt (fun i => (p i).P) s) (hq : ContinuousAt (fun i => (p i).Q) s) :
    ∀ᶠ i in 𝓝 s, Compatible a (p i) := by
  have aux {W : Prop} {f g : I → ℝ} (hf : ContinuousAt f s) (hg : ContinuousAt g s)
      (he : W → f s < g s) : ∀ᶠ i in 𝓝 s, W → f i < g i := by
    by_cases hw : W
    · exact (hf.eventually_lt hg (he hw)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hw' => (hw hw').elim
  exact (aux ha (hq.mul hb) h.1).and ((aux hb (hq.mul ha) h.2.1).and
    ((aux hb (hp.mul ha) h.2.2.1).and (aux ha (hp.mul hb) h.2.2.2)))

private theorem EndResult.finite {c d ℓ m ω : ℝ} {F V H : ℝ → ℝ}
    (h : EndResult c d ℓ m ω F V H) : FiniteEnd c F := ⟨_,h.positive,h.fast⟩

/-- The weighted lift for every physical solution and every compatible frozen
choice. In particular this proves range membership in the forward direction
of the continuation argument. -/
theorem physical_lift {p : Cylinder} {ω : ℝ} {a : Marks} {Z : Raw}
    (hg : Kernel p.B ω p.G) (hh : Kernel p.A ω (rev p.G))
    (hu : Profile Z.1) (hv : Profile Z.2)
    (hl : Tendsto Z.1 atBot (𝓝 0)) (hl' : Tendsto Z.2 atBot (𝓝 0))
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P*p.Q)
    (ha : Compatible a p) (he : Z = T p 0 Z) :
    ∃ z : X, W p z = S a p 0 Z ∧
      0 < z.1 ⊥ ∧ 0 < z.1 ⊤ ∧ 0 < z.2 ⊥ ∧ 0 < z.2 ⊤ := by
  have h₁ : Z.1 = conv p.G (power p.Q Z.2) := by
    simpa only [T,zero_mul,Real.exp_zero,one_mul,power] using! congrArg Prod.fst he
  have h₂ : Z.2 = conv (rev p.G) (power p.P Z.1) :=
    (show Z.2 = convRev p.G (power p.P Z.1) from congrArg Prod.snd he).trans (convRev_eq _ _)
  have hj : rev (rev p.G) = p.G := by funext t; simp [rev]
  have h₃ : rev Z.1 = conv (rev p.G) (power p.Q (rev Z.2)) :=
    (congrArg rev h₁).trans (rev_conv _ _)
  have h₄ : rev Z.2 = conv p.G (power p.P (rev Z.1)) := by
    rw [h₂,rev_conv,hj]
    rfl
  have hqp : 1 < p.Q*p.P := by rwa [mul_comm]
  obtain ⟨_,bf⟩ := hu.power_bdd hp
  obtain ⟨_,bv⟩ := hv.power_bdd hq
  have hgt : Kernel p.B ω (rev (rev p.G)) := by rw [hj]; exact hg
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := lift_row (a := a) (i := true) hg hh (hv.power_cont p.Q)
    (fun t => Real.rpow_pos_of_pos (hv.pos t) p.Q) bv
    (fun h => by
      rw [← h₁]
      exact (outward hh hg (hu.reverse hl) (hv.reverse hl') hq hp hqp (ha.1 h) h₃ h₄).finite)
    (fun h => by
      rw [← h₁]
      exact (outward hg hh hu hv hq hp hqp (ha.2.1 h) h₁ h₂).finite)
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := lift_row (a := a) (i := false) hh hgt (hu.power_cont p.P)
    (fun t => Real.rpow_pos_of_pos (hu.pos t) p.P) bf
    (fun h => by
      rw [← h₂]
      exact (outward hg hh (hv.reverse hl') (hu.reverse hl) hp hq hpq (ha.2.2.1 h) h₄ h₃).finite)
    (fun h => by
      rw [← h₂]
      exact (outward hh hg hv hu hp hq hpq (ha.2.2.2 h) h₂ h₁).finite)
  exact ⟨(u,v),(Prod.ext (funext hu₃) (funext hv₃)).trans (S_rows a p Z).symm,
    hu₁,hu₂,hv₁,hv₂⟩

/-- Joint positivity of the lag measure on both sides of the diagonal. -/
theorem Kernel.pos_ae {c d ω : ℝ} {G : ℝ → ℝ} (k : Kernel d ω G)
    (j : Kernel c ω (rev G)) : ∀ᵐ z, 0 < G z := by
  obtain ⟨a,ha,hl⟩ := k.lower
  obtain ⟨b,hb,hr⟩ := j.lower
  have ht := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hr
  filter_upwards [hl,ht] with z h h'
  rcases le_total 0 z with hz|hz
  · rw [ite_eq_left hz] at h
    exact pos_of_mul_pos_right (ha.trans_le h) (Real.exp_pos _).le
  · simp only [ite_eq_left (neg_nonneg.mpr hz),tilt,rev,neg_neg] at h'
    exact pos_of_mul_pos_right (hb.trans_le h') (Real.exp_pos _).le

/-- The opposite half-line survives intact. This proves strict positivity
in the finite part, including the cutoff transition region. -/
theorem reduced_pos {G f : ℝ → ℝ} {B : ℝ} (a : Marks) (i : Bool)
    (hi : Integrable G) (hg : ∀ᵐ z, 0 < G z) (hc : Continuous f)
    (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B) (x : ℝ) : 0 < reduced a i G f x := by
  have one (e : Bool) (h : χ a i (!e) x = 0) :
      0 < reduced a i G f x := by
    have he : reduced a i G f x =
        conv G f x - χ a i e x * conv G (fun t => χ a i e t * f t) x := by
      cases e <;> simp only [Bool.not_true,Bool.not_false] at h <;>
        simp only [reduced,h,zero_mul,zero_add,add_zero]
    have hb' (t : ℝ) : ‖χ a i e t * f t‖ ≤ B := by
      rw [norm_mul,Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bounds _ _ _ _).2).trans (hb t)
    have hf := bounded_remainder hi hc hb x
    have hv := (bounded_remainder (q := fun t => χ a i e t * f t)
      hi ((χ_cont _ _ _).mul hc) hb' x).const_mul (χ a i e x)
    rw [he,conv,conv,← integral_const_mul,← integral_sub hf hv]
    refine (integral_pos_iff_support_of_nonneg_ae ?_ (hf.sub hv)).mpr ?_
    · filter_upwards [hg] with z hz
      have hl := (mul_le_of_le_one_left (χ_bounds a i e (x-z)).1
        (χ_bounds a i e x).2).trans (χ_bounds a i e (x-z)).2
      change 0 ≤ G z * f (x-z) - χ a i e x * (G z * (χ a i e (x-z) * f (x-z)))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (mul_pos hz (hp (x-z))).le]
    · let A := if e then Iio x else Ioi x
      have ha : 0 < volume A := by cases e <;> simp [A]
      apply ha.trans_le
      apply measure_mono_ae
      filter_upwards [hg] with z hz
      intro hz'
      change z ∈ A at hz'
      have hzero : χ a i e (x-z) = 0 := by
        unfold χ
        split
        · apply Real.smoothTransition.zero_of_nonpos
          cases e <;> simp only [A,Bool.false_eq_true,ite_true,ite_false,mem_Iio,mem_Ioi] at hz' ⊢ <;>
            linarith
        · rfl
      change G z * f (x-z) - χ a i e x * (G z * (χ a i e (x-z) * f (x-z))) ≠ 0
      rw [hzero,zero_mul,mul_zero,mul_zero,sub_zero]
      exact (mul_pos hz (hp _)).ne'
  rcases le_total 0 x with h|h
  · apply one false
    simp [χ,Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr h)]
  · apply one true
    simp [χ,Real.smoothTransition.zero_of_nonpos h]

theorem positive_coordinates {p : Cylinder} {ω : ℝ} {a : Marks} {Z : Raw}
    (hg : Kernel p.B ω p.G) (hh : Kernel p.A ω (rev p.G))
    (hu : Profile Z.1) (hv : Profile Z.2)
    (hl : Tendsto Z.1 atBot (𝓝 0)) (hl' : Tendsto Z.2 atBot (𝓝 0))
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P*p.Q)
    (ha : Compatible a p) (he : Z = T p 0 Z) :
    let z := coordinates p (S a p 0 Z)
    ∃ δ > 0, ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t := by
  obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := physical_lift hg hh hu hv hl hl' hp hq hpq ha he
  have hz' : coordinates p (S a p 0 Z) = z :=
    W_injective p ((W_coordinates p ⟨z,hz⟩).trans hz.symm)
  dsimp only
  rw [hz']
  apply positive_ball
  intro t
  induction t using EReal.rec with
  | bot => exact ⟨h₁,h₃⟩
  | top => exact ⟨h₂,h₄⟩
  | coe t =>
    obtain ⟨_,bf⟩ := hu.power_bdd hp
    obtain ⟨_,bv⟩ := hv.power_bdd hq
    rw [S_rows] at hz
    have hrev : Kernel p.B ω (rev (rev p.G)) := by
      rw [show rev (rev p.G) = p.G by funext r; simp [rev]]
      exact hg
    have hu' := reduced_pos a true hg.integrable (hg.pos_ae hh) (hv.power_cont p.Q)
      (fun x => Real.rpow_pos_of_pos (hv.pos x) p.Q) bv t
    have hv' := reduced_pos a false hh.integrable (hh.pos_ae hrev) (hu.power_cont p.P)
      (fun x => Real.rpow_pos_of_pos (hu.pos x) p.P) bf t
    have hu'' : 0 < weight p.A p.B t * z.1 t := hu'.trans_eq (congrFun (congrArg Prod.fst hz) t).symm
    have hv'' : 0 < weight p.B p.A t * z.2 t := hv'.trans_eq (congrFun (congrArg Prod.snd hz) t).symm
    exact ⟨pos_of_mul_pos_right hu'' (Real.exp_pos _).le,
      pos_of_mul_pos_right hv'' (Real.exp_pos _).le⟩

/-! ## A weaker exponential norm for reconstruction, also off the zero set -/

def moment (r : ℝ) (G : ℝ → ℝ) (z : ℝ) := exp (r * |z|) * G z

theorem Kernel.abs_moment {c d ω r : ℝ} {G : ℝ → ℝ} (k : Kernel d ω G)
    (j : Kernel c ω (rev G)) (hr : 0 ≤ r) (hs : r < min c d) :
    Integrable (moment r G) := by
  have h₁ : IntegrableOn (moment r G) (Iic 0) := by
    refine ((j.moments _ hr (lt_min_iff.mp hs).1).comp_neg.integrableOn).congr_fun
      (fun z hz => ?_) measurableSet_Iic
    have h : z ≤ 0 := hz
    simp [lag,moment,rev,abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
  have h₂ : IntegrableOn (moment r G) (Ioi 0) := by
    refine (k.moments _ hr (lt_min_iff.mp hs).2).integrableOn.congr_fun
      (fun z hz => ?_) measurableSet_Ioi
    have h : 0 < z := hz
    simp [lag,moment,abs_of_pos h,max_eq_left h.le]
  simpa only [Iic_union_Ioi,integrableOn_univ] using h₁.union h₂

private theorem weight_bound {a b r : ℝ} (hr : r ≤ min a b) (t : ℝ) :
    weight a b t ≤ exp (-r * |t|) := by
  rcases le_total t 0 with h|h
  · simp only [weight,abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h),max_eq_right h,
      mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_min_iff.mp hr).1) (neg_nonneg.mpr h))
  · simp only [weight,abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h),max_eq_left h,
      mul_zero,zero_sub,← neg_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_min_iff.mp hr).2) h)

private theorem power_bound {f : ℝ → ℝ} {B r s m : ℝ} (hf : ∀ t, 0 < f t)
    (hb : ∀ t, f t ≤ B * exp (-s * |t|)) (hB : 0 ≤ B) (hm : 0 < m)
    (hr : r ≤ m*s) (t : ℝ) :
    power m f t ≤ B^m * exp (-r * |t|) := by
  refine (Real.rpow_le_rpow (hf t).le (hb t) hm.le).trans ?_
  rw [Real.mul_rpow hB (Real.exp_pos _).le,← Real.exp_mul,
    show -s * |t| * m = -(m*s) * |t| by ring]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg _)))
    (Real.rpow_nonneg hB _)

private theorem mark_conv {G f : ℝ → ℝ} {r B : ℝ}
    (hi : Integrable (moment r G)) (hn : ∀ᵐ z, 0 ≤ G z) (hr : 0 ≤ r)
    (hB : 0 ≤ B) (hp : ∀ y, 0 ≤ f y)
    (hb : ∀ y, f y ≤ B * exp (-r * |y|)) (t : ℝ) :
    0 ≤ conv G f t ∧ conv G f t ≤ (∫ z, moment r G z) * B * exp (-r * |t|) := by
  refine ⟨integral_nonneg_of_ae (hn.mono fun z hz => mul_nonneg hz (hp _)),?_⟩
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_mono_of_nonneg (hn.mono fun z hz => mul_nonneg hz (hp _))
    ((hi.mul_const B).mul_const _) ?_
  filter_upwards [hn] with z hz
  refine (mul_le_mul_of_nonneg_left (hb (t-z)) hz).trans ?_
  have he : -r * |t-z| ≤ r * |z| + -r * |t| := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub t z) hr]
  calc
    _ = G z * B * exp (-r * |t-z|) := by ring
    _ ≤ G z * B * exp (r * |z| + -r * |t|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hz hB)
    _ = _ := by rw [Real.exp_add,moment]; ring

def rowRecon (a : Marks) (i : Bool) (c d m : ℝ) (G α : ℝ → ℝ)
    (w z : C(EReal,ℝ)) (t : ℝ) :=
  let f := fun y : ℝ => (weight c d y * z y)^m
  let part := fun e => χ a i e t * conv G (fun y => χ a i e y * f y) t
  weight d c t * w t + α t * (part true + part false)

/-- A common bound for both reconstructed rows. The width r is any positive
number below both kernel rates and the incoming powered rate. -/
theorem reconstruct_decay {c d m r ω L : ℝ} {G α : ℝ → ℝ}
    {w z : C(EReal,ℝ)} (a : Marks) (i : Bool)
    (k : Kernel c ω G) (j : Kernel d ω (rev G))
    (hm : 0 < m) (hr : 0 < r) (hs : r < min c d) (hq : r ≤ m * min c d)
    (hw : ∀ x, 0 < w x) (hz : ∀ x, 0 < z x) (hα : ∀ t, 0 ≤ α t ∧ α t ≤ L) :
    ∀ t, 0 < rowRecon a i c d m G α w z t ∧
      rowRecon a i c d m G α w z t ≤
        (‖w‖ + L * (2 * ((∫ y, moment r G y) * ‖z‖^m))) * exp (-r * |t|) := by
  let u := fun t : ℝ => weight c d t * z t
  have hp (t : ℝ) : 0 < u t := mul_pos (Real.exp_pos _) (hz _)
  have hb (t : ℝ) : u t ≤ ‖z‖ * exp (-(min c d) * |t|) := by
    rw [mul_comm ‖z‖]
    exact mul_le_mul (weight_bound le_rfl t)
      ((le_abs_self (z t)).trans (z.norm_coe_le_norm t)) (hz _).le (Real.exp_pos _).le
  have hi := k.abs_moment j hr.le (by rwa [min_comm])
  let B := (∫ y, moment r G y) * ‖z‖^m
  intro t
  let part := fun e => χ a i e t * conv G (fun y => χ a i e y * power m u y) t
  have term (e : Bool) : 0 ≤ part e ∧ part e ≤ B * exp (-r * |t|) := by
    have hpow (y : ℝ) : 0 ≤ power m u y := (Real.rpow_pos_of_pos (hp _) _).le
    obtain ⟨hn,hu⟩ := mark_conv (f := fun y => χ a i e y * power m u y) hi k.nonneg
      hr.le (Real.rpow_nonneg (norm_nonneg z) m)
      (fun y => mul_nonneg (χ_bounds _ _ _ _).1 (hpow y))
      (fun y => (mul_le_of_le_one_left (hpow y) (χ_bounds _ _ _ _).2).trans
        (power_bound hp hb (norm_nonneg _) hm hq y)) t
    exact ⟨mul_nonneg (χ_bounds _ _ _ _).1 hn,
      (mul_le_of_le_one_left hn (χ_bounds _ _ _ _).2).trans hu⟩
  have hn := add_nonneg (term true).1 (term false).1
  have h₀ : weight d c t * w t ≤ ‖w‖ * exp (-r * |t|) := by
    rw [mul_comm ‖w‖]
    exact mul_le_mul (weight_bound (by rw [min_comm]; exact hs.le) t)
      ((le_abs_self (w t)).trans (w.norm_coe_le_norm t)) (hw _).le (Real.exp_pos _).le
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (hw _))
    (mul_nonneg (hα t).1 hn),?_⟩
  rw [add_mul, mul_assoc L, mul_assoc (2 : ℝ), two_mul]
  exact add_le_add h₀ (mul_le_mul (hα t).2 (add_le_add (term true).2 (term false).2)
    hn ((hα t).1.trans (hα t).2))

private theorem row_cont {c d m ω : ℝ} {G α : ℝ → ℝ} {w z : C(EReal,ℝ)}
    (a : Marks) (i : Bool) (k : Kernel c ω G) (j : Kernel d ω (rev G))
    (hm : 0 < m) (hz : ∀ x, 0 < z x) (hα : Continuous α) :
    Continuous (rowRecon a i c d m G α w z) := by
  let u := fun t : ℝ => weight c d t * z t
  have hp (t : ℝ) : 0 < u t := mul_pos (Real.exp_pos _) (hz _)
  have hb (t : ℝ) : u t ≤ ‖z‖ := by
    have h₀ : weight c d t ≤ 1 := by
      simpa using weight_bound (le_min k.rate.le j.rate.le) t
    exact (mul_le_of_le_one_left (hz t).le h₀).trans
      ((le_abs_self (z t)).trans (z.norm_coe_le_norm t))
  have hpow : Continuous (power m u) := by
    have hu : Continuous u := (show Continuous (weight c d) by unfold weight; fun_prop).mul
      (z.continuous.comp continuous_coe_real_ereal)
    exact hu.rpow_const (fun t => Or.inl (hp t).ne')
  have term (e : Bool) : Continuous (fun t => χ a i e t *
      conv G (fun y => χ a i e y * power m u y) t) := by
    refine (χ_cont _ _ _).mul
      (conv_cont k.integrable ((χ_cont _ _ _).mul hpow) (B := ‖z‖^m) ?_)
    intro t
    have h : 0 ≤ power m u t := (Real.rpow_pos_of_pos (hp t) _).le
    rw [Real.norm_of_nonneg (mul_nonneg (χ_bounds _ _ _ _).1 h)]
    exact (mul_le_of_le_one_left h (χ_bounds _ _ _ _).2).trans
      (Real.rpow_le_rpow (hp t).le (hb t) hm.le)
  exact ((show Continuous (weight d c) by unfold weight; fun_prop).mul
    (w.continuous.comp continuous_coe_real_ereal)).add (hα.mul ((term true).add (term false)))

private theorem abs_decay {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => exp (-r * |t|)) := by
  have hl : IntegrableOn (fun t : ℝ => exp (-r * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hr 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    simp [abs_of_nonpos (show t ≤ 0 from ht)]
  have hu : IntegrableOn (fun t : ℝ => exp (-r * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    simp [abs_of_pos (show 0 < t from ht)]
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hu

/-- A property of every positive chart input. In particular the integrated
power need not be at least one. -/
def Decay (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 < f t) ∧ Continuous f ∧ (∃ B, ∀ t, ‖f t‖ ≤ B) ∧
    ∀ b : ℝ, 0 < b → Integrable (power b f)

theorem reconstruct_source {c d m ω L : ℝ} {G α : ℝ → ℝ}
    {w z : C(EReal,ℝ)} (a : Marks) (i : Bool)
    (k : Kernel c ω G) (j : Kernel d ω (rev G)) (hm : 0 < m)
    (hw : ∀ x, 0 < w x) (hz : ∀ x, 0 < z x) (hc : Continuous α)
    (hα : ∀ t, 0 ≤ α t ∧ α t ≤ L) :
    Decay (rowRecon a i c d m G α w z) := by
  let f := rowRecon a i c d m G α w z
  have hs := lt_min k.rate j.rate
  let r := min (min c d / 2) (m * min c d)
  have hr : 0 < r := lt_min (half_pos hs) (mul_pos hm hs)
  have h := reconstruct_decay a i k j hm hr
    ((min_le_left _ _).trans_lt (half_lt_self hs)) (min_le_right _ _) hw hz hα
  have hp : ∀ t, 0 < f t := fun t => (h t).1
  have hcont : Continuous f := row_cont a i k j hm hz hc
  let B := ‖w‖ + L * (2 * ((∫ y, moment r G y) * ‖z‖^m))
  have hb : ∀ t, f t ≤ B * exp (-r * |t|) := fun t => (h t).2
  have hB : 0 ≤ B := (pos_of_mul_pos_left ((hp 0).trans_le (hb 0)) (Real.exp_pos _).le).le
  refine ⟨hp,hcont,⟨B,fun t => ?_⟩,fun b hbp => ?_⟩
  · rw [Real.norm_of_nonneg (hp t).le]
    exact (hb t).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg t))))
  · refine ((abs_decay (mul_pos hbp hr)).const_mul (B^b)).mono'
      (hcont.rpow_const (fun t => Or.inl (hp t).ne')).aestronglyMeasurable ?_
    filter_upwards with t
    change ‖power b f t‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ power b f t from (Real.rpow_pos_of_pos (hp t) b).le)]
    exact power_bound hp hb hB hbp le_rfl t

theorem forward_decay {p : Cylinder} {ω : ℝ} {v : Tangent} (a : Marks)
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G))
    (hp : 0 < p.P) (hq : 0 < p.Q) (hv : ∀ x, 0 < v.1.1 x ∧ 0 < v.1.2 x) :
    Decay (forward a p v).1 ∧ Decay (forward a p v).2 := by
  have hu := reconstruct_source (α := fun t => exp (v.2 * ψ t)) (L := exp |v.2|)
    (w := v.1.1) (z := v.1.2) a true k j hq (fun x => (hv x).1) (fun x => (hv x).2)
    (by unfold ψ; fun_prop (disch := intro t; positivity)) (fun t => by
      refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
      exact (mul_le_mul (le_abs_self _) (ψ_bounds t).2.1 (ψ_bounds t).1.le (abs_nonneg _)).trans
        (mul_one _).le)
  have hrev : Kernel p.B ω (rev (rev p.G)) := by
    rw [show rev (rev p.G) = p.G by funext t; simp [rev]]
    exact k
  have hv' := reconstruct_source (α := fun _ => 1) (L := 1)
    (w := v.1.2) (z := v.1.1) a false j hrev hp (fun x => (hv x).2) (fun x => (hv x).1)
    continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  refine ⟨hu,?_⟩
  unfold rowRecon at hv'
  simp only [← convRev_eq,one_mul] at hv'
  exact hv'

theorem Decay.regular {m : ℝ} {f : ℝ → ℝ} (hf : Decay f) (hm : 0 < m)
    (hd : Differentiable ℝ f) (hi : Integrable (deriv (power m f))) :
    Regular m f := ⟨hf.1,hd,hf.2.2.1,hf.2.2.2 m hm,hi⟩

theorem Regular.ends {m : ℝ} {f : ℝ → ℝ} (h : Regular m f) (hm : 0 < m) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  have h₁ := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => ((h.power_diff m) x).hasDerivAt) h.deriv.integrableOn h.source.integrableOn
  have h₂ := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => ((h.power_diff m) x).hasDerivAt) h.deriv.integrableOn h.source.integrableOn
  have aux {l : Filter ℝ} (hl : Tendsto (power m f) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
    have hr := (Real.continuousAt_rpow_const 0 m⁻¹ (Or.inr (inv_nonneg.mpr hm.le))).tendsto.comp hl
    simpa only [Function.comp_def,power,Real.rpow_rpow_inv (h.pos _).le hm.ne',
      Real.zero_rpow (inv_ne_zero hm.ne')] using hr
  exact ⟨aux h₁,aux h₂⟩

/-- Positive centered C₀ solutions, with no choice of coordinates in their definition. -/
def physicalSolution (p : Cylinder) (Z : Raw) : Prop :=
  centered p Z ∧ Profile Z.1 ∧ Profile Z.2 ∧
    Tendsto Z.1 atBot (𝓝 0) ∧ Tendsto Z.2 atBot (𝓝 0)

theorem physical_of_regular {p : Cylinder} {Z : Raw} (hp : 0 < p.P) (hq : 0 < p.Q)
    (hu : Regular p.P Z.1) (hv : Regular p.Q Z.2) (h : centered p Z) :
    physicalSolution p Z := by
  obtain ⟨h₁,h₂⟩ := hu.ends hp
  obtain ⟨h₃,h₄⟩ := hv.ends hq
  exact ⟨h,profile_of_limits hu.pos hu.diff.continuous h₁ h₂,
    profile_of_limits hv.pos hv.diff.continuous h₃ h₄,h₁,h₃⟩

/-! ## Reconstruction in the physical sup norm -/

section Uniform

variable {ι : Type*} {l : Filter ι} {a b m : ι → ℝ} {A B M : ℝ}
    {z : ι → C(EReal,ℝ)} {w : C(EReal,ℝ)}

private theorem weight_moving {t : ι → ℝ} {x : EReal}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hA : 0 < A) (hB : 0 < B) (ht : Tendsto (fun i => (t i : EReal)) l (𝓝 x)) :
    Tendsto (fun i => weight (a i) (b i) (t i)) l
      (𝓝 (if x = ⊥ ∨ x = ⊤ then 0 else weight A B x.toReal)) := by
  induction x using EReal.rec with
  | bot =>
    simp only [true_or,ite_true]
    have ht' := EReal.tendsto_coe_nhds_bot_iff.mp ht
    refine (Real.tendsto_exp_atBot.comp (ha.pos_mul_atBot hA ht')).congr' ?_
    filter_upwards [ht'.eventually (eventually_le_atBot 0)] with i hi
    simp [weight,max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)]
  | coe r =>
    have ht' : Tendsto t l (𝓝 r) := by
      simpa [Function.comp_def] using (EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).comp ht
    simp only [EReal.coe_ne_bot,EReal.coe_ne_top,false_or,ite_false,EReal.toReal_coe]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((ha.neg.mul (ht'.neg.max (tendsto_const_nhds (x := (0:ℝ))))).sub
        (hb.mul (ht'.max (tendsto_const_nhds (x := (0:ℝ))))))
  | top =>
    simp only [or_true,ite_true]
    have ht' := EReal.tendsto_coe_nhds_top_iff.mp ht
    refine (Real.tendsto_exp_atBot.comp (hb.neg.neg_mul_atTop (neg_lt_zero.mpr hB) ht')).congr' ?_
    filter_upwards [ht'.eventually (eventually_ge_atTop 0)] with i hi
    simp [weight,max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]

def weightedPower (a b m : ℝ) (z : C(EReal,ℝ)) (t : ℝ) :=
  (weight a b t * z t)^m

private theorem weighted_moving {t : ι → ℝ} {x : EReal}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hm : Tendsto m l (𝓝 M))
    (hz : Tendsto z l (𝓝 w)) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (ht : Tendsto (fun i => (t i : EReal)) l (𝓝 x)) :
    Tendsto (fun i => weightedPower (a i) (b i) (m i) (z i) (t i)) l
      (𝓝 (((if x = ⊥ ∨ x = ⊤ then 0 else weight A B x.toReal) * w x)^M)) := by
  have he : Tendsto (fun i => z i (t i)) l (𝓝 (w x)) :=
    (continuous_eval.tendsto (w,x)).comp (hz.prodMk_nhds ht)
  exact (Real.continuousAt_rpow_of_pos _ hM).tendsto.comp
    (((weight_moving ha hb hA hB ht).mul he).prodMk_nhds hm)

/-- Compactify the test points, while allowing all three parameters to vary.
In particular there is no lower bound on the unweighted profiles at infinity. -/
theorem weighted_power_uniform [l.IsCountablyGenerated]
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hm : Tendsto m l (𝓝 M))
    (hz : Tendsto z l (𝓝 w)) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) :
    TendstoUniformly (fun i => weightedPower (a i) (b i) (m i) (z i))
      (weightedPower A B M w) l := by
  apply tendstoUniformly_iff_seq_tendstoUniformly.mpr
  intro u hu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose k hk t ht using hn
  obtain ⟨x,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq (fun n => (t n : EReal))
  have hidx := hu.comp ((tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop)
  have ht' : Tendsto (fun n => (t (φ n) : EReal)) atTop (𝓝 x) := hx
  have h₁ := weighted_moving tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds (x := w)) hA hB hM ht'
  have h₂ := weighted_moving (ha.comp hidx) (hb.comp hidx) (hm.comp hidx)
    (hz.comp hidx) hA hB hM ht'
  have hlim := h₁.dist h₂
  rw [dist_self] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact (ht (φ n)).not_gt hn

private theorem weighted_cont {M : ℝ} (A B : ℝ) (hM : 0 < M) (w : C(EReal,ℝ)) :
    Continuous (weightedPower A B M w) :=
  ((show Continuous (weight A B) by unfold weight; fun_prop).mul
    (w.continuous.comp continuous_coe_real_ereal)).rpow_const (fun _ => Or.inr hM.le)

private theorem weighted_norm (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (w : C(EReal,ℝ)) (t : ℝ) : ‖weightedPower A B M w t‖ ≤ ‖w‖^M := by
  have h₀ : weight A B t ≤ 1 := by simpa using weight_bound (le_min hA.le hB.le) t
  refine (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hM.le)
  rw [abs_mul,abs_of_pos (show 0 < weight A B t from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₀).trans (w.norm_coe_le_norm t)

/-- Error of one marked integral, uniformly in the output point. -/
private theorem cutoff_error {G H f g : ℝ → ℝ} {μ δ : ℝ} (a : Marks) (i e : Bool)
    (hG : Integrable G) (hH : Integrable H) (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ y, ‖f y‖ ≤ μ) (hd : ∀ y, dist (f y) (g y) < δ) (x : ℝ) :
    dist (χ a i e x * conv G (fun t => χ a i e t * f t) x)
      (χ a i e x * conv H (fun t => χ a i e t * g t) x) ≤
      (∫ z, ‖G z - H z‖) * (μ + δ) + (∫ z, ‖G z‖) * δ := by
  have hb' (y : ℝ) : ‖g y‖ ≤ μ + δ :=
    by
      have h := dist_triangle (g y) (f y) 0
      rw [dist_zero_right,dist_zero_right,dist_comm (g y),add_comm] at h
      exact h.trans (add_le_add (hb y) (hd y).le)
  have hχ (y : ℝ) : ‖χ a i e y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
    exact (χ_bounds _ _ _ _).2
  have h₁ := bounded_remainder (q := fun t => χ a i e t * f t) hG ((χ_cont a i e).mul hf)
    (fun y => (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans (hb y))) x
  have h₂ := bounded_remainder (q := fun t => χ a i e t * g t) hH ((χ_cont a i e).mul hg)
    (fun y => (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans (hb' y))) x
  rw [dist_eq_norm,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans ?_
  unfold conv
  rw [← integral_sub h₁ h₂,← integral_mul_const,← integral_mul_const,
    ← integral_add (f := fun z => ‖G z - H z‖ * (μ + δ)) ((hG.sub hH).norm.mul_const _) (hG.norm.mul_const _)]
  apply norm_integral_le_of_norm_le (((hG.sub hH).norm.mul_const _).add (hG.norm.mul_const _))
  filter_upwards with y
  let t := x-y
  have h₃ : ‖f t - g t‖ ≤ δ := by rw [← dist_eq_norm]; exact (hd t).le
  change ‖G y * (χ a i e t * f t) - H y * (χ a i e t * g t)‖ ≤ _
  rw [show G y * (χ a i e t * f t) - H y * (χ a i e t * g t) =
    χ a i e t * ((G y - H y) * g t + G y * (f t - g t)) by ring,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans
    ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb' t) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))

private theorem cut_uniform [l.IsCountablyGenerated] {G : ι → ℝ → ℝ} {K : ℝ → ℝ}
    (a₀ : Marks) (i e : Bool)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hm : Tendsto m l (𝓝 M))
    (hz : Tendsto z l (𝓝 w)) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (hK : Integrable K) (hG : ∀ i, Integrable (G i))
    (hl : Tendsto (fun n => ∫ y, ‖K y - G n y‖) l (𝓝 0)) :
    TendstoUniformly (fun n t => χ a₀ i e t * conv (G n)
        (fun x => χ a₀ i e x * weightedPower (a n) (b n) (m n) (z n) x) t)
      (fun t => χ a₀ i e t * conv K (fun x => χ a₀ i e x * weightedPower A B M w x) t) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let N := ∫ y, ‖K y‖
  have hn : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε / (N+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hj : 0 * (‖w‖^M + δ) + N * δ < ε := by
    rw [zero_mul,zero_add]
    exact (mul_lt_mul_of_pos_right (lt_add_one N) hδ).trans_eq
      (mul_div_cancel₀ ε (by positivity : N + 1 ≠ 0))
  have ht := (hl.mul_const (‖w‖^M + δ)).add_const (N * δ)
  filter_upwards [ht.eventually (gt_mem_nhds hj),hm.eventually (lt_mem_nhds hM),
    Metric.tendstoUniformly_iff.mp (weighted_power_uniform ha hb hm hz hA hB hM) δ hδ]
    with n hn' hm' hd
  exact fun t => (cutoff_error a₀ i e hK (hG n) (weighted_cont A B hM w)
    (weighted_cont (a n) (b n) hm' (z n)) (weighted_norm hA hB hM w) hd t).trans_lt hn'

private theorem bare_uniform [l.IsCountablyGenerated]
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hz : Tendsto z l (𝓝 w))
    (hA : 0 < A) (hB : 0 < B) :
    TendstoUniformly (fun n t => weight (a n) (b n) t * z n t)
      (fun t => weight A B t * w t) l := by
  have ht := weighted_power_uniform ha hb tendsto_const_nhds hz hA hB zero_lt_one
  unfold weightedPower at ht
  simpa only [Real.rpow_one] using ht

/-- Uniform convergence of both reconstructed fields after the multiplier
has been eliminated. Only L¹ convergence is used for the singular kernel. -/
theorem forward_uniform [l.IsCountablyGenerated] (a₀ : Marks)
    {p : ι → Cylinder} {d : Cylinder} {Z : ι → X} {z₀ : X}
    (ha : Tendsto (fun n => (p n).A) l (𝓝 d.A)) (hb : Tendsto (fun n => (p n).B) l (𝓝 d.B))
    (hp : Tendsto (fun n => (p n).P) l (𝓝 d.P)) (hq : Tendsto (fun n => (p n).Q) l (𝓝 d.Q))
    (hz : Tendsto Z l (𝓝 z₀)) (hA : 0 < d.A) (hB : 0 < d.B) (hP : 0 < d.P) (hQ : 0 < d.Q)
    (hK : Integrable d.G) (hG : ∀ n, Integrable (p n).G)
    (hl : Tendsto (fun n => ∫ y, ‖d.G y - (p n).G y‖) l (𝓝 0)) :
    TendstoUniformly (fun n => (reconstruct a₀ (p n) 0 (Z n)).1)
      (reconstruct a₀ d 0 z₀).1 l ∧
    TendstoUniformly (fun n => (reconstruct a₀ (p n) 0 (Z n)).2)
      (reconstruct a₀ d 0 z₀).2 l := by
  have hrev : Tendsto (fun n => ∫ y, ‖rev d.G y - rev (p n).G y‖) l (𝓝 0) := by
    apply hl.congr
    exact fun n => (integral_neg_eq_self (fun y => ‖d.G y - (p n).G y‖) volume).symm
  have h₁ := fun e => cut_uniform a₀ true e hb ha hq hz.snd_nhds hB hA hQ hK hG hl
  have h₂ := fun e => cut_uniform (G := fun n => rev (p n).G) (K := rev d.G)
    a₀ false e ha hb hp hz.fst_nhds hA hB hP hK.comp_neg (fun n => (hG n).comp_neg) hrev
  constructor
  · have ht := (bare_uniform ha hb hz.fst_nhds hA hB).add ((h₁ true).add (h₁ false))
    simpa only [reconstruct,N,zero_mul,Real.exp_zero,one_mul] using! ht
  · have ht := (bare_uniform hb ha hz.snd_nhds hB hA).add ((h₂ true).add (h₂ false))
    simp only [← convRev_eq] at ht
    exact ht

end Uniform

open scoped ZeroAtInfty

/-- A presentation of the physical topology, independent of the equation. -/
structure PhysicalSpace {Z : Type*} [TopologicalSpace Z] (raw : Z → Raw) : Prop where
  inj : Function.Injective raw
  realizes : ∀ F : Raw, Continuous F.1 → Continuous F.2 →
    Tendsto F.1 (cocompact ℝ) (𝓝 0) → Tendsto F.2 (cocompact ℝ) (𝓝 0) → F ∈ range raw
  uniform : ∀ (x : Z) (l : Filter Z), TendstoUniformly (fun y => (raw y).1) (raw x).1 l →
    TendstoUniformly (fun y => (raw y).2) (raw x).2 l → l ≤ 𝓝 x

  coe : ∀ x : Z, TendstoUniformly (fun y => (raw y).1) (raw x).1 (𝓝 x) ∧
    TendstoUniformly (fun y => (raw y).2) (raw x).2 (𝓝 x)

theorem PhysicalSpace.approx {Z J : Type*} [TopologicalSpace Z] [TopologicalSpace J]
    {raw : Z → Raw} (h : PhysicalSpace raw) {f : J → Z} {s : J} (hf : ContinuousAt f s) :
    TendstoUniformly (fun j => (raw (f j)).1) (raw (f s)).1 (𝓝 s) ∧
    TendstoUniformly (fun j => (raw (f j)).2) (raw (f s)).2 (𝓝 s) := by
  obtain ⟨h₁,h₂⟩ := h.coe (f s)
  exact ⟨Metric.tendstoUniformly_iff.mpr fun ε he =>
      hf.eventually (Metric.tendstoUniformly_iff.mp h₁ ε he),
    Metric.tendstoUniformly_iff.mpr fun ε he =>
      hf.eventually (Metric.tendstoUniformly_iff.mp h₂ ε he)⟩

abbrev Fields := C₀(ℝ,ℝ) × C₀(ℝ,ℝ)
def fields (z : Fields) : Raw := (z.1,z.2)

theorem fields_space : PhysicalSpace fields := by
  constructor
  · intro x y h
    exact Prod.ext (DFunLike.coe_injective (congrArg Prod.fst h))
      (DFunLike.coe_injective (congrArg Prod.snd h))
  · intro F hc hd ht hu
    exact ⟨(⟨⟨F.1,hc⟩,ht⟩,⟨⟨F.2,hd⟩,hu⟩),rfl⟩
  · intro x l hu hv
    have ht : Tendsto Prod.fst l (𝓝 x.1) :=
      ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr hu
    have ht' : Tendsto Prod.snd l (𝓝 x.2) :=
      ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr hv
    have hi : Tendsto id l (𝓝 x) := ht.prodMk_nhds ht'
    simpa only [Tendsto,map_id] using hi
  · intro x
    exact ⟨ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto (x := x)),
      ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_snd.tendsto (x := x))⟩

theorem Regular.cocompact {m : ℝ} {f : ℝ → ℝ} (h : Regular m f) (hm : 0 < m) :
    Tendsto f (Filter.cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  exact h.ends hm

/-! ## Uniform estimates for the inverse coordinate map -/

section Varying

variable {I : Type*} [TopologicalSpace I] {s : I}

/-- Quantitative lag input for a varying parameter, with the unweighted
and the one-sided renormalized kernels in L¹. -/
structure LagLimit (c : I → ℝ) (ω : ℝ) (G : I → ℝ → ℝ) (s : I) : Prop where
  kernels : ∀ i, Kernel (c i) ω (G i)
  rate : ContinuousAt c s
  ordinary : Tendsto (fun i => ∫ y, ‖G s y - G i y‖) (𝓝 s) (𝓝 0)
  tilted : Tendsto (fun i => ∫ y,
    ‖remainder (c s) ω (G s) y - remainder (c i) ω (G i) y‖) (𝓝 s) (𝓝 0)

private theorem local_mass {F : I → ℝ → ℝ}
    (hi : ∀ i, Integrable (F i))
    (hl : Tendsto (fun i => ∫ y, ‖F s y - F i y‖) (𝓝 s) (𝓝 0)) :
    ∃ B : ℝ, ∀ᶠ i in 𝓝 s, (∫ y, ‖F i y‖) ≤ B := by
  refine ⟨(∫ y, ‖F s y‖) + 1,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with i he
  refine le_trans (integral_mono (hi i).norm
    ((hi s).norm.add ((hi s).sub (hi i)).norm) ?_) ?_
  · intro y
    change ‖F i y‖ ≤ ‖F s y‖ + ‖F s y - F i y‖
    simpa using norm_sub_le (F s y) (F s y - F i y)
  · rw [integral_add' (hi s).norm ((hi s).sub (hi i)).norm]
    exact add_le_add le_rfl he.le

/-- One fixed strict moment remains locally bounded even when a power
crosses the resident kernel rate. -/
theorem LagLimit.local_moment {c : I → ℝ} {ω r : ℝ} {G : I → ℝ → ℝ}
    (h : LagLimit c ω G s) (hr : 0 < r) (hs : r < c s) :
    ∃ M : ℝ, ∀ᶠ i in 𝓝 s, r < c i ∧ (∫ t, lag r (G i) t) ≤ M := by
  let δ := (c s - r) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hs)
  obtain ⟨A,hA⟩ := local_mass (F := G) (fun i => (h.kernels i).integrable) h.ordinary
  let E := fun i => remainder (c i) ω (G i)
  obtain ⟨B,hB⟩ := local_mass (F := E) (fun i => (h.kernels i).error) h.tilted
  have hω := (h.kernels s).area
  refine ⟨A+B+(∫ t : ℝ, exp (-δ * |t|) * ω),?_⟩
  filter_upwards [hA,hB,h.rate.eventually (lt_mem_nhds
    (show r+δ < c s by unfold δ; linarith))] with i ha hb hc
  have hri : r < c i := by linarith
  have hi := (h.kernels i).integrable.norm
  have he : Integrable (fun t => ‖E i t‖) := (h.kernels i).error.norm
  have hf := (abs_decay hd).mul_const ω
  refine ⟨hri,le_trans (integral_mono ((h.kernels i).moments r hr.le hri)
    ((hi.add he).add hf) ?_) ?_⟩
  · intro t
    change lag r (G i) t ≤ ‖G i t‖ + ‖E i t‖ + exp (-δ * |t|) * ω
    rcases le_total t 0 with ht|ht
    · rw [lag,max_eq_right ht,mul_zero,Real.exp_zero,one_mul]
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_abs_self _)
        (norm_nonneg _)) (by positivity)
    have hfac : exp ((r-c i)*t) ≤ exp (-δ * |t|) := by
      rw [abs_of_nonneg ht]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
    have hid : lag r (G i) t = exp ((r-c i)*t) * (E i t + ω) := by
      simp only [lag,max_eq_left ht,E,remainder,tilt,ite_eq_left ht,sub_add_cancel,
        ← mul_assoc,← Real.exp_add,← add_mul,sub_add_cancel]
    have h1 : exp ((r-c i)*t) ≤ 1 := hfac.trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hd.le) (abs_nonneg _)))
    rw [hid,mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self (E i t)) (Real.exp_pos _).le).trans
      ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (le_add_of_nonneg_left (norm_nonneg _))))
      (mul_le_mul_of_nonneg_right hfac hω.le)
  · rw [integral_add' (hi.add he) hf, integral_add' hi he]
    exact add_le_add (add_le_add ha hb) le_rfl

private theorem nearby_bound {F : I → ℝ → ℝ} (hf : Profile (F s))
    (ht : TendstoUniformly F (F s) (𝓝 s)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in 𝓝 s, ∀ x, F i x ≤ B := by
  obtain ⟨B,hB⟩ := hf.bounded
  refine ⟨max 1 (B+1),le_max_left _ _,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht 1 zero_lt_one] with i hi
  intro x
  have h := (abs_lt.mp (show |F s x - F i x| < 1 from hi x)).1
  exact le_max_of_le_right (by linarith [hB x])

private theorem nearby_small {F : I → ℝ → ℝ} {m : I → ℝ} {r ε : ℝ}
    (hf : ∀ i, Profile (F i)) (ht : TendstoUniformly F (F s) (𝓝 s))
    (hm : ContinuousAt m s) (hr : r < m s) (he : 0 < ε) :
    ∃ R, ∀ᶠ i in 𝓝 s, ∀ t, R < t → F i t ^ (m i - r) ≤ ε := by
  have hp : ContinuousAt (fun w : ℝ × ℝ => w.1 ^ w.2) (0,m s-r) :=
    Real.continuousAt_rpow_of_pos _ (sub_pos.mpr hr)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hp ε he
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((hf s).vanishes.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨R,?_⟩
  filter_upwards [hm.eventually (Metric.ball_mem_nhds _ hδ),
    Metric.tendstoUniformly_iff.mp ht _ (half_pos hδ)] with i hi hu
  intro t hrt
  have hh : dist (F i t,m i-r) (0,m s-r) < δ := by
    rw [Prod.dist_eq,dist_zero_right,Real.norm_of_nonneg ((hf i).pos t).le,Real.dist_eq,sub_sub_sub_cancel_right]
    refine max_lt ?_ (show |m i - m s| < δ from hi)
    have h := (abs_lt.mp (show |F s t - F i t| < δ/2 from hu t)).1
    linarith [hR t hrt.le]
  have hb := hd hh
  simp only [Real.zero_rpow (sub_pos.mpr hr).ne',dist_zero_right] at hb
  exact (le_abs_self _).trans hb.le

/-- One orientation of a family of actual two-row equations. -/
structure MovingRow (s : I) (c d ℓ m : I → ℝ)
    (G H F V : I → ℝ → ℝ) (ω : ℝ) : Prop where
  out : LagLimit c ω G s
  back : LagLimit d ω H s
  left : ∀ i, Profile (F i)
  right : ∀ i, Profile (V i)
  left_lim : TendstoUniformly F (F s) (𝓝 s)
  right_lim : TendstoUniformly V (V s) (𝓝 s)
  ell : ContinuousAt ℓ s
  pow : ContinuousAt m s
  rates : ∀ i, 0 < ℓ i ∧ 0 < m i ∧ 1 < ℓ i * m i
  first : ∀ i, F i = conv (G i) (power (ℓ i) (V i))
  second : ∀ i, V i = conv (H i) (power (m i) (F i))

variable {c d ℓ m : I → ℝ} {G H F V : I → ℝ → ℝ} {ω : ℝ}

/-- Choose the same two strict rates and the same absorption constants
for all solutions in a C₀ neighborhood. -/
theorem uniform_preliminary (h : MovingRow s c d ℓ m G H F V ω)
    (he : c s < ℓ s * d s) :
    ∃ b B : ℝ, 0 < b ∧ c s < ℓ s * b ∧ 0 < B ∧
      ∀ᶠ i in 𝓝 s, ∀ t, tilt b (V i) t ≤ B := by
  obtain ⟨hl,hm,hp⟩ := h.rates s
  obtain ⟨r,b,θ,hr,hrc,hb,hbd,hcb,hθ,hθℓ,hθm,hrs⟩ :=
    interior_rates (h.out.kernels s).rate hl hm he hp
  obtain ⟨M₁,hg⟩ := h.out.local_moment hr hrc
  obtain ⟨M₂,hh⟩ := h.back.local_moment hb hbd
  let M := max 1 (max M₁ M₂)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨B₁,h₁,hf⟩ := nearby_bound (h.left s) h.left_lim
  obtain ⟨B₂,_,hv⟩ := nearby_bound (h.right s) h.right_lim
  let B := max B₁ B₂
  have hB : 1 ≤ B := h₁.trans (le_max_left _ _)
  have hpB := zero_lt_one.trans_le hB
  obtain ⟨R₁,hR₁⟩ := nearby_small h.right h.right_lim h.ell hθℓ
    (show 0 < 1/(2*M) by positivity)
  obtain ⟨R₂,hR₂⟩ := nearby_small h.left h.left_lim h.pow hθm
    (show 0 < 1/(2*M) by positivity)
  let R := max R₁ R₂
  let C : I → ℝ := fun i => max (2*(M*(exp (b*R)*B^(m i))))
    ((2*(M*(exp (r*R)*B^(ℓ i))))^θ⁻¹)
  have hcont : ContinuousAt C s := by
    have hm' := h.pow
    have hℓ' := h.ell
    unfold C
    fun_prop (disch := first | positivity | exact Or.inl (by positivity))
  refine ⟨b,C s + 1,hb,hcb,by unfold C; positivity,?_⟩
  filter_upwards [hg,hh,hf,hv,hR₁,hR₂,h.ell.eventually (lt_mem_nhds hθℓ),
    h.pow.eventually (lt_mem_nhds hθm),hcont.eventually (gt_mem_nhds (lt_add_one _))]
    with i hi hj hf' hv' h₁' h₂' hl' hm' hc
  intro t
  have hgi := h.out.kernels i
  have hhi := h.back.kernels i
  exact (bootstrap (B := B) (R := R) hr hb hθ hl' hm' hrs hM hgi.nonneg hhi.nonneg
    (hgi.moments r hr.le hi.1) (hhi.moments b hb.le hj.1)
    (hi.2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (hj.2.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (h.left i).pos (h.right i).pos (fun y => (hf' y).trans (le_max_left _ _))
    (fun y => (hv' y).trans (le_max_right _ _))
    (fun t ht => h₁' t ((le_max_left _ _).trans_lt ht))
    (fun t ht => h₂' t ((le_max_right _ _).trans_lt ht))
    (h.first i) (h.second i) t).2.trans hc.le

/-- Source inside the unmarked remainder beyond the transition strip. -/
def remSource (a : Marks) (i : Bool) (m : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  (1 - χ a i false t) * v t ^ m

private theorem input_bound (h : MovingRow s c d ℓ m G H F V ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in 𝓝 s, ∀ y, V j y ^ ℓ j ≤ B := by
  obtain ⟨B,hB,hv⟩ := nearby_bound (h.right s) h.right_lim
  refine ⟨B ^ (ℓ s + 1),Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _,?_⟩
  filter_upwards [hv,h.ell.eventually (gt_mem_nhds (lt_add_one _))] with j h₁ h₂
  exact fun y => (Real.rpow_le_rpow ((h.right j).pos y).le (h₁ y) (h.rates j).1.le).trans
    (Real.rpow_le_rpow_of_exponent_le hB h₂.le)

private theorem right_margin {a : Marks} {i : Bool} (h : MovingRow s c d ℓ m G H F V ω)
    (he : a false ≠ some i → c s < ℓ s * d s) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ δ < c s ∧ ∀ᶠ j in 𝓝 s, ∀ t ≥ 0,
      tilt (c j) (remSource a i (ℓ j) (V j)) t ≤ B * exp (-δ * t) := by
  have hc := (h.out.kernels s).rate
  obtain ⟨B,hB,hb⟩ := input_bound h
  by_cases hmark : a false = some i
  · let δ := c s / 2
    have hδ : 0 < δ := half_pos hc
    refine ⟨δ,exp (c s+1+δ) * B,hδ,by positivity,half_lt_self hc,?_⟩
    filter_upwards [hb,h.out.rate.eventually (gt_mem_nhds (lt_add_one _))] with j hj hrate
    intro t ht
    by_cases ht' : 1 ≤ t
    · simp only [tilt,remSource,χ,hmark,ite_true,Bool.false_eq_true,ite_false,
        Real.smoothTransition.one_of_one_le ht',sub_self,zero_mul,mul_zero]
      positivity
    have h₁ : remSource a i (ℓ j) (V j) t ≤ B :=
      (mul_le_of_le_one_left (Real.rpow_pos_of_pos ((h.right j).pos t) _).le
        (sub_le_self _ (χ_bounds _ _ _ _).1)).trans (hj t)
    rw [mul_right_comm,← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(h.out.kernels j).rate]))
      h₁ (mul_nonneg (sub_nonneg.mpr (χ_bounds _ _ _ _).2)
        (Real.rpow_pos_of_pos ((h.right j).pos t) _).le) (Real.exp_pos _).le
  obtain ⟨b,L,_,hcs,hL,hb'⟩ := uniform_preliminary h (he hmark)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hc (sub_pos.mpr hcs))
  have he₁ : c s - ℓ s * b < -δ := by linarith [(lt_min_iff.mp hδ').2]
  have he₂ : ContinuousAt (fun j => c j - ℓ j * b) s :=
    h.out.rate.sub (h.ell.mul continuousAt_const)
  have he₃ : ContinuousAt (fun j => L ^ ℓ j) s :=
    continuousAt_const.rpow h.ell (Or.inl hL.ne')
  refine ⟨δ,L^(ℓ s)+1,hδ,by positivity,(lt_min_iff.mp hδ').1,?_⟩
  filter_upwards [hb',he₂.eventually (gt_mem_nhds he₁),
    he₃.eventually (gt_mem_nhds (lt_add_one _))] with j hj h₁ h₂
  intro t ht
  have hsrc : remSource a i (ℓ j) (V j) = power (ℓ j) (V j) := by
    funext y
    simp [remSource,power,χ,hmark]
  rw [hsrc,tilt_power (h.right j) _ b,mul_comm (_+1)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁.le ht))
    ((Real.rpow_le_rpow (mul_pos (Real.exp_pos _) ((h.right j).pos t)).le
      (hj t) (h.rates j).1.le).trans h₂.le)
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) ((h.right j).pos t)) _).le (Real.exp_pos _).le

private theorem moving_lag {K : ℝ → ℝ} {K' f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hi : Integrable K) (hi' : ∀ n, Integrable (K' n))
    (hl : Tendsto (fun n => ∫ t, ‖K t - K' n t‖) atTop (𝓝 0))
    (hc : ∀ n, Continuous (f n))
    (hb : ∀ᶠ n in atTop, ∀ t, ‖f n t‖ ≤ B)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t, K' n t * f n t) atTop (𝓝 (∫ t, K t * g t)) := by
  have hfix : Tendsto (fun n => ∫ t, K t * f n t) atTop (𝓝 (∫ t, K t * g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖K t‖ * B)
      (Eventually.of_forall fun n => hi.aestronglyMeasurable.mul (hc n).aestronglyMeasurable)
      ?_ (hi.norm.mul_const B) (ae_of_all _ fun t => (ht t).const_mul _)
    filter_upwards [hb] with n hn
    exact ae_of_all _ fun t => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _))
  have herr : Tendsto (fun n => (∫ t, K t * f n t) - ∫ t, K' n t * f n t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz := hl.mul_const B
    rw [zero_mul] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hb] with n hn
    rw [← integral_sub (hi.mul_bdd (hc n).aestronglyMeasurable (ae_of_all _ hn))
      ((hi' n).mul_bdd (hc n).aestronglyMeasurable (ae_of_all _ hn)),← integral_mul_const]
    refine norm_integral_le_of_norm_le
      (show Integrable (fun t => ‖K t - K' n t‖ * B) from
        (hi.sub (hi' n)).norm.mul_const _) ?_
    filter_upwards with t
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
  simpa only [sub_zero,sub_sub_cancel] using hfix.sub herr

variable {a : Marks} {i : Bool}

private theorem rem_cont (h : MovingRow s c d ℓ m G H F V ω) (j : I) :
    Continuous (remSource a i (ℓ j) (V j)) :=
  (continuous_const.sub (χ_cont _ _ _)).mul ((h.right j).power_cont _)

private theorem rem_bound (h : MovingRow s c d ℓ m G H F V ω)
    (he : a false ≠ some i → c s < ℓ s * d s) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ j in 𝓝 s, ∀ t,
      ‖tilt (c j) (remSource a i (ℓ j) (V j)) t‖ ≤ B * exp (-δ * |t|) := by
  obtain ⟨δ,B,hδ,hB,hc,hb⟩ := right_margin (a := a) (i := i) h he
  obtain ⟨L,_,hl⟩ := input_bound h
  refine ⟨δ,max B L,hδ,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hb,hl,h.out.rate.eventually (lt_mem_nhds hc)] with j hj hv hc'
  intro t
  have ht : 0 ≤ tilt (c j) (remSource a i (ℓ j) (V j)) t :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (χ_bounds _ _ _ _).2)
      (Real.rpow_pos_of_pos ((h.right j).pos _) _).le)
  rw [Real.norm_of_nonneg ht]
  rcases le_total 0 t with hx|hx
  · rw [abs_of_nonneg hx]
    exact (hj t hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  rw [tilt,abs_of_nonpos hx,neg_mul_neg,mul_comm (max B L)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hc'.le hx))
    ((mul_le_of_le_one_left (Real.rpow_pos_of_pos ((h.right j).pos t) (ℓ j)).le
      (sub_le_self _ (χ_bounds a i false t).1)).trans ((hv t).trans (le_max_right _ _)))
    (mul_nonneg (sub_nonneg.mpr (χ_bounds _ _ _ _).2)
      (Real.rpow_pos_of_pos ((h.right j).pos _) _).le) (Real.exp_pos _).le

private theorem reduced_beyond {K f : ℝ → ℝ} {m B : ℝ} (a : Marks) (i : Bool)
    (hi : Integrable K) (hc : Continuous (power m f)) (hb : ∀ t, ‖power m f t‖ ≤ B)
    {x : ℝ} (hx : 1 ≤ x) :
    reduced a i K (power m f) x = conv K (remSource a i m f) x := by
  have hn : χ a i true x = 0 := by
    unfold χ
    split
    · exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)
    · rfl
  rw [reduced,hn,zero_mul,zero_add]
  by_cases h : a false = some i
  · have hp : χ a i false x = 1 := by simp [χ,h,Real.smoothTransition.one_of_one_le hx]
    have hh (y : ℝ) : ‖χ a i false y * power m f y‖ ≤ B := by
      rw [norm_mul,Real.norm_of_nonneg (χ_bounds _ _ _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ_bounds _ _ _ _).2).trans (hb y)
    rw [hp,one_mul,conv,conv,← integral_sub (bounded_remainder hi hc hb x)
      (bounded_remainder (q := fun y => χ a i false y * power m f y) hi
        ((χ_cont _ _ _).mul hc) hh x)]
    apply integral_congr_ae
    filter_upwards with t
    unfold remSource power
    ring
  · have hh (t : ℝ) : χ a i false t = 0 := by simp [χ,h]
    simp only [conv,hh,zero_mul,sub_zero,remSource,power,one_mul]

/-- Simultaneous motion of the solution, the parameters and the endpoint.
The marked source has been removed on the far half-line. -/
theorem uniform_reduced (h : MovingRow s c d ℓ m G H F V ω)
    (he : a false ≠ some i → c s < ℓ s * d s)
    {u : ℕ → I} {x : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => tilt (c (u n)) (reduced a i (G (u n))
      (power (ℓ (u n)) (V (u n)))) (x n)) atTop
      (𝓝 (ω * ∫ t, tilt (c s) (remSource a i (ℓ s) (V s)) t)) := by
  let q := fun j => tilt (c j) (remSource a i (ℓ j) (V j))
  let E := fun j => remainder (c j) ω (G j)
  obtain ⟨δ,B,hδ,hB,hb⟩ := rem_bound (a := a) (i := i) h he
  have hc (j) : Continuous (q j) := (show Continuous (fun t => exp (c j * t)) by fun_prop).mul
    (rem_cont h j)
  have hq (t : ℝ) : Tendsto (fun n => q (u n) t) atTop (𝓝 (q s t)) := by
    have hp := ((h.right_lim.tendsto_at t).comp hu).rpow (h.ell.tendsto.comp hu)
      (Or.inl ((h.right s).pos t).ne')
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((h.out.rate.tendsto.comp hu).mul_const t)).mul (hp.const_mul _)
  have hv : ∀ᶠ n in atTop, ∀ t, ‖q (u n) t‖ ≤ B := by
    filter_upwards [hu.eventually hb] with n hn
    exact fun t => (hn t).trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hδ.le) (abs_nonneg _))))
  have hstep : Tendsto (fun n => ∫ t in Iic (x n), q (u n) t) atTop (𝓝 (∫ t, q s t)) := by
    simp_rw [← integral_indicator measurableSet_Iic]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => B * exp (-δ * |t|)) (Eventually.of_forall fun n =>
        (hc (u n)).aestronglyMeasurable.indicator measurableSet_Iic) ?_
      ((abs_decay hδ).const_mul B) (ae_of_all _ fun t => ?_)
    · filter_upwards [hu.eventually hb] with n hn
      filter_upwards with t
      exact (norm_indicator_le_norm_self _ _).trans (hn t)
    · refine (hq t).congr' ?_
      filter_upwards [hx.eventually (eventually_ge_atTop t)] with n hn
      exact (indicator_of_mem (mem_Iic.mpr hn) _).symm
  have herr : Tendsto (fun n => conv (E (u n)) (q (u n)) (x n)) atTop (𝓝 0) := by
    have hlim (t : ℝ) : Tendsto (fun n => q (u n) (x n-t)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n => x n-t) atTop atTop :=
        tendsto_atTop_add_const_right _ (-t) hx
      have hh := (Real.tendsto_exp_atBot.comp
        (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))).const_mul B
      rw [mul_zero] at hh
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hu.eventually hb,ht.eventually (eventually_ge_atTop 0)] with n hn ht'
      exact (hn _).trans_eq (by rw [abs_of_nonneg ht']; rfl)
    have hv' : ∀ᶠ n in atTop, ∀ t, ‖q (u n) (x n-t)‖ ≤ B :=
      hv.mono fun n hn t => hn _
    have hh := moving_lag (K := E s) (K' := fun n => E (u n))
      (f := fun n t => q (u n) (x n-t)) (g := fun _ => 0)
      (h.out.kernels s).error (fun n => (h.out.kernels (u n)).error)
      (h.out.tilted.comp hu) (fun n => (hc (u n)).comp (continuous_const.sub continuous_id))
      hv' hlim
    simpa only [mul_zero,integral_zero] using! hh
  have hlim := (hstep.const_mul ω).add herr
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hu.eventually hb,hv,hx.eventually (eventually_ge_atTop 1)] with n hn hv' hx'
  have k := h.out.kernels (u n)
  obtain ⟨_,hh⟩ := (h.right (u n)).power_bdd (h.rates (u n)).1
  have hi : Integrable (q (u n)) :=
    ((abs_decay hδ).const_mul B).mono' (hc _).aestronglyMeasurable (ae_of_all _ hn)
  rw [tilt,reduced_beyond a i k.integrable ((h.right (u n)).power_cont _) hh hx']
  exact (tilted_formula (h := remSource a i (ℓ (u n)) (V (u n))) (d := c (u n))
    hi.integrableOn (bounded_remainder k.error (hc (u n)) hv' (x n))).symm

private theorem finite_reduced [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω)
    {u : ℕ → I} {x : ℕ → ℝ} {r : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hx : Tendsto x atTop (𝓝 r)) (a : Marks) (i : Bool) :
    Tendsto (fun n => reduced a i (G (u n)) (power (ℓ (u n)) (V (u n))) (x n)) atTop
      (𝓝 (reduced a i (G s) (power (ℓ s) (V s)) r)) := by
  have hf := tendstoUniformly_iff_seq_tendstoUniformly.mp h.left_lim u hu
  have hv := tendstoUniformly_iff_seq_tendstoUniformly.mp h.right_lim u hu
  have hl : Tendsto (fun n => conv (G (u n)) (power (ℓ (u n)) (V (u n))) (x n))
      atTop (𝓝 (conv (G s) (power (ℓ s) (V s)) r)) := by
    simp_rw [← h.first]
    exact hf.tendsto_comp (h.left s).cont.continuousAt hx
  obtain ⟨B,_,hb⟩ := input_bound h
  have ht (e : Bool) : Tendsto (fun n => χ a i e (x n) * conv (G (u n))
        (fun t => χ a i e t * power (ℓ (u n)) (V (u n)) t) (x n)) atTop
      (𝓝 (χ a i e r * conv (G s) (fun t => χ a i e t * power (ℓ s) (V s) t) r)) := by
    refine ((χ_cont _ _ _).continuousAt.tendsto.comp hx).mul ?_
    refine moving_lag (K' := fun n => G (u n)) (K := G s)
      (f := fun n y => χ a i e (x n-y) * power (ℓ (u n)) (V (u n)) (x n-y))
      (g := fun y => χ a i e (r-y) * power (ℓ s) (V s) (r-y)) (B := B)
      (h.out.kernels s).integrable (fun n => (h.out.kernels (u n)).integrable)
      (h.out.ordinary.comp hu) ?_ ?_ ?_
    · exact fun n => ((χ_cont a i e).mul ((h.right (u n)).power_cont (ℓ (u n)))).comp
        (continuous_const.sub continuous_id)
    · filter_upwards [hu.eventually hb] with n hn
      intro t
      have hp : 0 ≤ power (ℓ (u n)) (V (u n)) (x n-t) :=
        (Real.rpow_pos_of_pos ((h.right (u n)).pos _) _).le
      rw [Real.norm_of_nonneg (mul_nonneg (χ_bounds _ _ _ _).1 hp)]
      exact (mul_le_of_le_one_left hp (χ_bounds _ _ _ _).2).trans (hn _)
    · intro t
      exact ((χ_cont _ _ _).continuousAt.tendsto.comp (hx.sub_const t)).mul
        ((hv.tendsto_comp (h.right s).cont.continuousAt (hx.sub_const t)).rpow
          (h.ell.tendsto.comp hu) (Or.inl ((h.right s).pos _).ne'))
  exact hl.sub ((ht true).add (ht false))

private theorem coordinate_top (h : MovingRow s c d ℓ m G H F V ω)
    (he : a false ≠ some i → c s < ℓ s * d s)
    {Z : I → ℝ → ℝ}
    (hw : ∀ᶠ j in 𝓝 s, ∀ t : ℝ, weight (d j) (c j) t * Z j t =
      reduced a i (G j) (power (ℓ j) (V j)) t)
    {u : ℕ → I} {x : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => dist (Z (u n) (x n)) (Z s (x n))) atTop (𝓝 0) := by
  have hlim (v : ℕ → I) (hv : Tendsto v atTop (𝓝 s)) :
      Tendsto (fun n => Z (v n) (x n)) atTop
        (𝓝 (ω * ∫ t, tilt (c s) (remSource a i (ℓ s) (V s)) t)) := by
    refine (uniform_reduced (a := a) (i := i) h he hv hx).congr' ?_
    filter_upwards [hv.eventually hw,hx.eventually (eventually_ge_atTop 0)] with n hn ht
    rw [tilt,← hn,weight,max_eq_right (neg_nonpos.mpr ht),max_eq_left ht,
      mul_zero,zero_sub,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  simpa only [dist_self] using (hlim u hu).dist (hlim (fun _ => s) tendsto_const_nhds)

/-- The finite rows and both end limits give sup-norm continuity on the
compactified line. This criterion uses the two original C₀ equations. -/
theorem coordinate_continuous [FirstCountableTopology I] {Z : I → C(EReal,ℝ)}
    (h : MovingRow s c d ℓ m G H F V ω)
    (hr : MovingRow s d c ℓ m (rev ∘ G) (rev ∘ H) (rev ∘ F) (rev ∘ V) ω)
    (hl : a true ≠ some i → d s < ℓ s * c s) (he : a false ≠ some i → c s < ℓ s * d s)
    (hw : ∀ᶠ j in 𝓝 s, ∀ t : ℝ, weight (d j) (c j) t * Z j t =
      reduced a i (G j) (power (ℓ j) (V j)) t) : ContinuousAt Z s := by
  have hdiag {u : ℕ → I} {x : ℕ → ℝ} {q : EReal} (hu : Tendsto u atTop (𝓝 s))
      (hx : Tendsto (fun n => (x n : EReal)) atTop (𝓝 q)) :
      Tendsto (fun n => dist (Z (u n) (x n)) (Z s (x n))) atTop (𝓝 0) := by
    induction q using EReal.rec with
    | top =>
      exact coordinate_top (Z := fun j t => Z j t) h he hw hu (EReal.tendsto_coe_nhds_top_iff.mp hx)
    | bot =>
      have ht := tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp hx)
      have hw' : ∀ᶠ j in 𝓝 s, ∀ t : ℝ, weight (c j) (d j) t * Z j (-t : ℝ) =
          reduced (flipEnds a) i (rev (G j)) (power (ℓ j) (rev (V j))) t := by
        filter_upwards [hw] with j hj
        intro t
        have hh := congrFun (rev_reduced a i (G j) (power (ℓ j) (V j))) t
        change reduced a i (G j) (power (ℓ j) (V j)) (-t) = _ at hh
        rw [← hj] at hh
        rw [show weight (c j) (d j) t = weight (d j) (c j) (-t) by
          unfold weight; rw [neg_neg]; congr 1; ring]
        exact hh
      simpa only [Function.comp_def,neg_neg] using
        coordinate_top (a := flipEnds a) (i := i) (Z := fun j t => Z j (-t : ℝ)) hr hl hw' hu ht
    | coe r =>
      have ht : Tendsto x atTop (𝓝 r) := by
        simpa [Function.comp_def] using (EReal.tendsto_toReal
          (EReal.coe_ne_top r) (EReal.coe_ne_bot r)).comp hx
      have hwt : Tendsto (fun n => weight (d (u n)) (c (u n)) (x n)) atTop
          (𝓝 (weight (d s) (c s) r)) := by
        simpa using weight_moving (h.back.rate.tendsto.comp hu) (h.out.rate.tendsto.comp hu)
          (h.back.kernels s).rate (h.out.kernels s).rate hx
      have hlm : Tendsto (fun n => Z (u n) (x n)) atTop (𝓝 (Z s r)) := by
        have hv := (finite_reduced h hu ht a i).div hwt
          (show weight (d s) (c s) r ≠ 0 from (Real.exp_pos _).ne')
        rw [← hw.self_of_nhds,mul_div_cancel_left₀ _
          (show weight (d s) (c s) r ≠ 0 from (Real.exp_pos _).ne')] at hv
        refine hv.congr' ?_
        filter_upwards [hu.eventually hw] with n hn
        rw [Pi.div_apply,← hn,mul_div_cancel_left₀ _ (show weight (d (u n)) (c (u n)) (x n) ≠ 0 from (Real.exp_pos _).ne')]
      simpa only [dist_self,Function.comp_def] using hlm.dist ((Z s).continuous.continuousAt.tendsto.comp hx)
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro u hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hn
  push Not at hn
  choose k hk hb using hn
  have bad (n : ℕ) : ∃ t : ℝ, ε/2 < dist (Z (u (k n)) t) (Z s t) := by
    by_contra! hbad
    have hnorm := finite_bound (Z (u (k n)) - Z s) (half_pos hε).le
      (fun t => by simpa only [dist_eq_norm] using! hbad t)
    exact (hb n).not_gt ((dist_eq_norm _ _).trans_le hnorm |>.trans_lt (half_lt_self hε))
  choose t ht using bad
  obtain ⟨q,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq (fun n => (t n : EReal))
  have hlim := hdiag (u := u ∘ k ∘ φ) (x := t ∘ φ) (q := q)
    (hu.comp ((tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop)) hx
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  exact (ht (φ n)).not_gt hn

theorem MovingRow.swap (h : MovingRow s c d ℓ m G H F V ω) :
    MovingRow s d c m ℓ H G V F ω :=
  ⟨h.back,h.out,h.right,h.left,h.right_lim,h.left_lim,h.pow,h.ell,
    fun j => ⟨(h.rates j).2.1,(h.rates j).1,by rw [mul_comm]; exact (h.rates j).2.2⟩,
    h.second,h.first⟩

theorem MovingRow.reverse (h : MovingRow s c d ℓ m G H F V ω)
    (he : H = rev ∘ G) (hf : ∀ j, Tendsto (F j) atBot (𝓝 0))
    (hv : ∀ j, Tendsto (V j) atBot (𝓝 0)) :
    MovingRow s d c ℓ m (rev ∘ G) (rev ∘ H) (rev ∘ F) (rev ∘ V) ω := by
  have he' : rev ∘ H = G := by rw [he]; funext j t; simp [rev]
  refine ⟨by rw [← he]; exact h.back,by rw [he']; exact h.out,
    fun j => (h.left j).reverse (hf j),fun j => (h.right j).reverse (hv j),
    h.left_lim.comp (fun t => -t),h.right_lim.comp (fun t => -t),
    h.ell,h.pow,h.rates,?_,?_⟩
  · exact fun j => (congrArg rev (h.first j)).trans (rev_conv _ _)
  · exact fun j => (congrArg rev (h.second j)).trans (rev_conv _ _)

theorem LagLimit.comp {J : Type*} [TopologicalSpace J] {u : J → I} {j : J}
    (h : LagLimit c ω G (u j)) (hu : ContinuousAt u j) :
    LagLimit (c ∘ u) ω (G ∘ u) j :=
  ⟨fun i => h.kernels (u i),h.rate.comp hu,h.ordinary.comp hu.tendsto,h.tilted.comp hu.tendsto⟩

end Varying

/-- A neighborhood of parameters with the frozen marks of the base point. -/
structure PathKernels {I : Type*} [TopologicalSpace I] (p : I → Cylinder) (s : I) : Prop where
  rates : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q
  common : ∃ ω, LagLimit (fun i => (p i).B) ω (fun i => (p i).G) s ∧
    LagLimit (fun i => (p i).A) ω (fun i => rev (p i).G) s
  P : ContinuousAt (fun i => (p i).P) s
  Q : ContinuousAt (fun i => (p i).Q) s

theorem PathKernels.kernels {I : Type*} [TopologicalSpace I] {p : I → Cylinder} {s : I}
    (h : PathKernels p s) (i : I) :
    ∃ ω, Kernel (p i).B ω (p i).G ∧ Kernel (p i).A ω (rev (p i).G) := by
  obtain ⟨ω,g,k⟩ := h.common
  exact ⟨ω,g.kernels i,k.kernels i⟩

theorem PathKernels.compatible {I : Type*} [TopologicalSpace I] {p : I → Cylinder} {s : I}
    (h : PathKernels p s) : ∀ᶠ i in 𝓝 s, Compatible (frozen (p s)) (p i) := by
  obtain ⟨_,hg,hh⟩ := h.common
  exact compatible_near (compatible_frozen (hh.kernels s).rate (hg.kernels s).rate
    (h.rates s).1 (h.rates s).2.2) hh.rate hg.rate h.P h.Q

/-- Orient the two physical rows, retaining the same surface mass. -/
theorem PathKernels.moving {I : Type*} [TopologicalSpace I]
    {p : I → Cylinder} {s : I} {U : I → Raw} {ω : ℝ}
    (k : PathKernels p s) (h : ∀ j, physicalSolution (p j) (U j))
    (hu : TendstoUniformly (fun j => (U j).1) (U s).1 (𝓝 s))
    (hv : TendstoUniformly (fun j => (U j).2) (U s).2 (𝓝 s))
    (kg : LagLimit (fun j => (p j).B) ω (fun j => (p j).G) s)
    (kh : LagLimit (fun j => (p j).A) ω (fun j => rev (p j).G) s) :
    MovingRow s (fun j => (p j).B) (fun j => (p j).A)
      (fun j => (p j).Q) (fun j => (p j).P)
      (fun j => (p j).G) (fun j => rev (p j).G)
      (fun j => (U j).1) (fun j => (U j).2) ω := by
  have h₁ (j) : (U j).1 = conv (p j).G (power (p j).Q (U j).2) := by
    simpa only [T,zero_mul,Real.exp_zero,one_mul,power] using! congrArg Prod.fst (h j).1.1
  have h₂ (j) : (U j).2 = conv (rev (p j).G) (power (p j).P (U j).1) :=
    (show (U j).2 = convRev (p j).G (power (p j).P (U j).1) from
      congrArg Prod.snd (h j).1.1).trans (convRev_eq _ _)
  exact ⟨kg,kh,fun j => (h j).2.1,fun j => (h j).2.2.1,hu,hv,k.Q,k.P,
      fun j => ⟨(k.rates j).2.1,(k.rates j).1,by rw [mul_comm]; exact (k.rates j).2.2⟩,
      h₁,h₂⟩

/-- Continuity in the weighted compactified coordinates, using the actual
equations only on the parameterized physical solution set. -/
theorem inverse_continuous {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    {p : I → Cylinder} {s : I} {U : I → Raw} {a : Marks}
    (k : PathKernels p s) (ha : a = frozen (p s))
    (h : ∀ j, physicalSolution (p j) (U j))
    (hu : TendstoUniformly (fun j => (U j).1) (U s).1 (𝓝 s))
    (hv : TendstoUniformly (fun j => (U j).2) (U s).2 (𝓝 s)) :
    ContinuousAt (fun j => inverseCoord a (p j) (U j)) s := by
  let Z := fun j => coordinates (p j) (S a (p j) 0 (U j))
  obtain ⟨ω,kg,kh⟩ := k.common
  have hrow := k.moving h hu hv kg kh
  have h₃ := hrow.reverse rfl (fun j => (h j).2.2.2.1) (fun j => (h j).2.2.2.2)
  have hcomp : ∀ᶠ j in 𝓝 s, Compatible a (p j) := by rw [ha]; exact k.compatible
  obtain ⟨hL,hR,hL',hR'⟩ := hcomp.self_of_nhds
  have hw : ∀ᶠ j in 𝓝 s, W (p j) (Z j) = (reduced a true (p j).G (power (p j).Q (U j).2),
      reduced a false (rev (p j).G) (power (p j).P (U j).1)) := by
    filter_upwards [hcomp] with j hj
    obtain ⟨he,hu',hv',hl,hr⟩ := h j
    obtain ⟨hp,hq,hpq⟩ := k.rates j
    obtain ⟨z,hz,_⟩ := physical_lift (kg.kernels j) (kh.kernels j) hu' hv' hl hr hp hq hpq hj he.1
    exact (W_coordinates (p j) (U := S a (p j) 0 (U j)) ⟨z,hz⟩).trans (S_rows _ _ _)
  have hz₁ := coordinate_continuous (a := a) (i := true) (Z := fun j => (Z j).1)
    hrow h₃ hL hR (hw.mono fun _ hj t => congrFun (congrArg Prod.fst hj) t)
  have hz₂ := coordinate_continuous (a := a) (i := false) (Z := fun j => (Z j).2)
    hrow.swap h₃.swap hL' hR' (hw.mono fun _ hj t => congrFun (congrArg Prod.snd hj) t)
  exact (hz₁.tendsto.prodMk_nhds hz₂.tendsto).prodMk_nhds tendsto_const_nhds

/-! ## Angular input from the spherical representation

The full local L¹ bound on the cylinder kernel can be obtained from a
nonzero radial row. Here we only use that bound on the diagonal strip.
No differentiation under the angular integral is needed.
-/

private theorem scalar_power_error {l x : ℝ} (hl : 0 < l) (hx : 1/2 ≤ x) :
    ‖x ^ (-l) - 1‖ ≤ (l * (1/2 : ℝ)^(-l-1)) * ‖x - 1‖ := by
  have h₁ : (1 : ℝ) ∈ Ici (1/2 : ℝ) := by norm_num
  have h₂ : x ∈ Ici (1/2 : ℝ) := hx
  have hd (y : ℝ) (hy : y ∈ Ici (1/2 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t^(-l)) (-l * y^(-l-1)) (Ici (1/2)) y :=
    (Real.hasDerivAt_rpow_const (Or.inl (show 0 < y from
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hy).ne')).hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ Ici (1/2 : ℝ)) :
      ‖-l * y^(-l-1)‖ ≤ l * (1/2 : ℝ)^(-l-1) := by
    have hp : 0 < y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hy
    rw [norm_mul,norm_neg,Real.norm_of_nonneg hl.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hy
      (by linarith)) hl.le
  simpa only [Real.one_rpow] using
    (convex_Ici (1/2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h₁ h₂

private theorem angular_estimate {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω)
    [IsFiniteMeasure σ] {l r : ℝ} (hl : 0 < l) (hr : r < 1)
    (D : Ω → ℝ) (hm : Measurable D) (hD : ∀ y, |D y - 1| ≤ r) :
    σ.real univ * (2 : ℝ)^(-l) ≤ (∫ y, D y ^ (-l) ∂σ) ∧
    (r ≤ 1/2 → ‖(∫ y, D y ^ (-l) ∂σ) - σ.real univ‖ ≤
      ((l * (1/2 : ℝ)^(-l-1)) * r) * σ.real univ) := by
  have hd (y : Ω) : 1-r ≤ D y ∧ D y ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hD y)
    constructor <;> linarith
  have hpos (y : Ω) : 0 < D y := (sub_pos.mpr hr).trans_le (hd y).1
  have hi : Integrable (fun y => D y ^ (-l)) σ := by
    apply (integrable_const ((1-r)^(-l))).mono' (hm.pow_const (-l)).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hpos _) _).le]
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr) (hd _).1 (neg_nonpos.mpr hl.le)
  constructor
  · have h := integral_mono (integrable_const ((2 : ℝ)^(-l))) hi
      (fun y => Real.rpow_le_rpow_of_nonpos (hpos y) (hd y).2 (neg_nonpos.mpr hl.le))
    simpa only [integral_const,smul_eq_mul] using h
  · intro hx
    have he : σ.real univ = ∫ _ : Ω, (1 : ℝ) ∂σ := by simp
    nth_rw 1 [he]
    rw [← integral_sub hi (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with y
    refine (scalar_power_error hl (show 1/2 ≤ D y by linarith [(hd y).1])).trans ?_
    exact mul_le_mul_of_nonneg_left (hD y) (by positivity)

private theorem exp_abs_integrable : Integrable (fun z : ℝ => exp (-|z|)) := by
  simpa using abs_decay zero_lt_one

private theorem integrable_shape_error {G : ℝ → ℝ} {c d ω K : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hi : Integrable G)
    (he : ∀ z, 1 ≤ |z| → ‖shape c d G z - ω‖ ≤ K * exp (-|z|)) :
    Integrable (fun z => shape c d G z - ω) := by
  let E := Icc (-1 : ℝ) 1
  have hm : MeasurableSet E := measurableSet_Icc
  have hw : Continuous (fun z : ℝ => exp (d * max z 0 + c * max (-z) 0)) := by fun_prop
  have hcore : IntegrableOn (shape c d G) E := by
    refine (hi.integrableOn (s := E)).integrable.bdd_mul hw.aestronglyMeasurable
      (c := exp (d+c)) ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (add_le_add
      (mul_le_of_le_one_right hd.le (max_le hz.2 zero_le_one))
      (mul_le_of_le_one_right hc.le (max_le (neg_le.mpr hz.1) zero_le_one)))
  have h₁ : IntegrableOn (fun z => shape c d G z - ω) E :=
    hcore.sub (integrableOn_const (show volume E ≠ ⊤ by simp [E]))
  have h₂ : IntegrableOn (fun z => shape c d G z - ω) Eᶜ := by
    have hs : AEStronglyMeasurable (shape c d G) volume :=
      hw.aestronglyMeasurable.mul hi.aestronglyMeasurable
    refine ((exp_abs_integrable.const_mul K).integrableOn (s := Eᶜ)).integrable.mono'
      (hs.sub aestronglyMeasurable_const).restrict ?_
    filter_upwards [ae_restrict_mem hm.compl] with z hz
    exact he z (le_of_not_gt fun hn => hz (abs_le.mp hn.le))
  simpa only [union_compl_self,integrableOn_univ] using h₁.union h₂

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {c d l : ℝ} {e : E} {G : ℝ → ℝ}
    {σ : Measure Ω} [IsFiniteMeasure σ] {y : Ω → E}

/-- For any finite angular measure, including counting measure in dimension
one, there is a common lower bound and the angular error is integrable.
It suffices to know the unweighted lag is integrable. -/
theorem spherical_shape (hc : 0 < c) (hd : 0 < d) (hl : 0 < l)
    (he : ‖e‖ = 1) (hy : ∀ v, ‖y v‖ = 1)
    (hm : ∀ r : ℝ, Measurable fun v => ‖e - r • y v‖) (hi : Integrable G)
    (hs : ∀ z, z ≠ 0 → shape c d G z = ∫ v, ‖e - exp (-|z|) • y v‖ ^ (-l) ∂σ) :
    (∀ z, z ≠ 0 → σ.real univ * (2 : ℝ)^(-l) ≤ shape c d G z) ∧
    Integrable (fun z => shape c d G z - σ.real univ) := by
  have hD (r : ℝ) (hr : 0 < r) (v : Ω) : |‖e - r • y v‖ - 1| ≤ r := by
    have h := abs_norm_sub_norm_le (e - r • y v) e
    rw [he,show e - r • y v - e = -(r • y v) by abel,norm_neg,norm_smul,hy v,
      Real.norm_of_nonneg hr.le,mul_one] at h
    exact h
  have hrow (z : ℝ) (hz : z ≠ 0) := angular_estimate σ hl
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz)))
    _ (hm _) (hD _ (Real.exp_pos _))
  refine ⟨fun z hz => (hrow z hz).1.trans_eq (hs z hz).symm,?_⟩
  apply integrable_shape_error (K := l * (1/2 : ℝ)^(-l-1) * σ.real univ) hc hd hi
  intro z hz
  have hn := abs_pos.mp (zero_lt_one.trans_le hz)
  have h₁ : exp (-|z|) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (show 2 ≤ exp |z| by linarith [Real.add_one_le_exp |z|])
  rw [hs z hn, mul_right_comm _ (σ.real univ)]
  exact (hrow z hn).2 h₁

theorem spherical_kernel (hc : 0 < c) (hd : 0 < d) (hl : 0 < l)
    (he : ‖e‖ = 1) (hy : ∀ v, ‖y v‖ = 1)
    (hm : ∀ r : ℝ, Measurable fun v => ‖e - r • y v‖)
    (hσ : 0 < σ.real univ) (hi : Integrable G)
    (hs : ∀ z, z ≠ 0 → shape c d G z = ∫ v, ‖e - exp (-|z|) • y v‖ ^ (-l) ∂σ) :
    Kernel d (σ.real univ) G ∧ Kernel c (σ.real univ) (rev G) := by
  obtain ⟨hb,hj⟩ := spherical_shape hc hd hl he hy hm hi hs
  have hp := mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two (-l))
  refine ⟨kernel_of_shape hc hd hσ hp hb hj, kernel_of_shape hd hc hσ hp ?_ ?_⟩
  · intro z hz
    rw [shape_rev]
    exact hb _ (neg_ne_zero.mpr hz)
  · simp_rw [shape_rev]
    exact hj.comp_neg

end Sphere

/-! ## Uniform lag control from the angular integrals -/

private theorem scaled_shape_bound {c d ω δ z B : ℝ} {G : ℝ → ℝ}
    (hδ : 0 < δ) (hc : δ ≤ c) (hd : δ ≤ d) (hω : 0 < ω)
    (he : ‖shape c d G z - ω‖ ≤ B) :
    ‖G z‖ ≤ B + exp (-δ * |z|) * ω ∧
      ‖remainder d ω G z‖ ≤ B + exp (-δ * |z|) * ω := by
  have hb := (norm_nonneg _).trans he
  have hu : ‖shape c d G z‖ ≤ B + ω := by
    have h := norm_sub_le (shape c d G z - ω) (-ω)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,Real.norm_of_nonneg hω.le] at h
    exact h.trans (add_le_add he le_rfl)
  have hwt : G z = weight c d z * shape c d G z := by
    rw [weight,shape,← mul_assoc,← Real.exp_add,
      show -c * max (-z) 0 - d * max z 0 + (d * max z 0 + c * max (-z) 0) = 0 by ring,
      Real.exp_zero,one_mul]
  have hG : ‖G z‖ ≤ B + exp (-δ * |z|) * ω := by
    rw [hwt,norm_mul,Real.norm_of_nonneg (show 0 ≤ weight c d z from (Real.exp_pos _).le)]
    refine (mul_le_mul (weight_bound (le_min hc hd) z) hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hb (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (abs_nonneg _)))) le_rfl
  refine ⟨hG,?_⟩
  rcases le_or_gt 0 z with hz|hz
  · have hh : tilt d G z = shape c d G z := by
      simp [shape,tilt,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz)]
    rw [remainder,ite_eq_left hz,hh]
    exact he.trans (le_add_of_nonneg_right (by positivity))
  · rw [remainder,ite_eq_right hz.not_ge,sub_zero,tilt,norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hδ.le.trans hd) hz.le))).trans hG

section AngularPath

variable {I : Type*} [TopologicalSpace I] [FirstCountableTopology I] {s : I}

private theorem lag_dominated {J : I → ℝ → ℝ} {B : ℝ → ℝ} (hi : ∀ i, Integrable (J i))
    (hb : Integrable B) (hd : ∀ᶠ i in 𝓝 s, ∀ z, z ≠ 0 → ‖J i z‖ ≤ B z)
    (hc : ∀ z, z ≠ 0 → ContinuousAt (fun i => J i z) s) :
    Tendsto (fun i => ∫ z, ‖J s z - J i z‖) (𝓝 s) (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => B z + B z)
    (Eventually.of_forall fun i => ((hi s).sub (hi i)).norm.aestronglyMeasurable) ?_
    (hb.add hb) ?_
  · filter_upwards [hd] with i hi'
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hd.self_of_nhds z hz) (hi' z hz))
  · filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    simpa only [sub_self,norm_zero] using ((hc z hz).tendsto.const_sub (J s z)).norm

theorem lag_limit_of_shape {c d : I → ℝ} {G : I → ℝ → ℝ} {ω : ℝ} {B : ℝ → ℝ}
    (hc : ContinuousAt c s) (hd : ContinuousAt d s) (hc₀ : 0 < c s)
    (hk : ∀ i, Kernel (d i) ω (G i)) (hb : Integrable B)
    (herr : ∀ i z, z ≠ 0 → ‖shape (c i) (d i) (G i) z - ω‖ ≤ B z)
    (hw : ∀ z, z ≠ 0 → ContinuousAt (fun i => shape (c i) (d i) (G i) z) s) :
    LagLimit d ω G s := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hc₀ (hk s).rate)
  let L := fun z => B z + exp (-δ * |z|) * ω
  have hi : Integrable L := hb.add ((abs_decay hδ).mul_const ω)
  have hh : ∀ᶠ i in 𝓝 s, ∀ z, z ≠ 0 →
      ‖G i z‖ ≤ L z ∧ ‖remainder (d i) ω (G i) z‖ ≤ L z := by
    filter_upwards [hc.eventually (lt_mem_nhds (lt_min_iff.mp hδ').1),
      hd.eventually (lt_mem_nhds (lt_min_iff.mp hδ').2)] with i h₁ h₂
    exact fun z hz => scaled_shape_bound hδ h₁.le h₂.le (hk i).area (herr i z hz)
  have hG (z : ℝ) (hz : z ≠ 0) : ContinuousAt (fun i => G i z) s := by
    have he : (fun i => G i z) = fun i =>
        weight (c i) (d i) z * shape (c i) (d i) (G i) z := by
      funext i
      rw [weight,shape,← mul_assoc,← Real.exp_add,
        show -c i * max (-z) 0 - d i * max z 0 + (d i * max z 0 + c i * max (-z) 0) = 0
          by ring,Real.exp_zero,one_mul]
    rw [he]
    exact (show ContinuousAt (fun i => weight (c i) (d i) z) s by
      unfold weight; fun_prop).mul (hw z hz)
  refine ⟨hk,hd,lag_dominated (J := G) (fun i => (hk i).integrable) hi
    (hh.mono fun i h z hz => (h z hz).1) hG,
    lag_dominated (J := fun i => remainder (d i) ω (G i)) (fun i => (hk i).error) hi
      (hh.mono fun i h z hz => (h z hz).2) ?_⟩
  intro z hz
  have hg := hG z hz
  unfold remainder tilt
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [IsFiniteMeasure σ]

private theorem angular_dominated {D : Ω → ℝ} {r L : ℝ} {l : I → ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (hm : Measurable D) (hD : ∀ v, |D v - 1| ≤ r)
    (hL : 0 < L) (hl : ∀ i, 0 < l i) (hb : ∀ i, l i ≤ L) (hc : ContinuousAt l s) :
    ContinuousAt (fun i => ∫ v, D v ^ (-l i) ∂σ) s ∧
    ∀ i, ‖(∫ v, D v ^ (-l i) ∂σ) - σ.real univ‖ ≤
      ‖(∫ v, D v ^ (-L) ∂σ) - σ.real univ‖ +
      (max 2 (L * (1/2 : ℝ)^(-L-1)) * σ.real univ) * r := by
  have h₀ (v : Ω) : 1-r ≤ D v := by linarith [(abs_le.mp (hD v)).1]
  have hp (v : Ω) := (sub_pos.mpr hr).trans_le (h₀ v)
  have hi : Integrable (fun v => D v ^ (-L)) σ :=
    (integrable_const ((1-r)^(-L))).mono' (hm.pow_const (-L)).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hp _) _).le]
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr) (h₀ _) (neg_nonpos.mpr hL.le))
  have hd (i : I) (v : Ω) : ‖D v ^ (-l i)‖ ≤ D v ^ (-L) + 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hp _) _).le]
    rcases le_total (D v) 1 with hv|hv
    · exact (Real.rpow_le_rpow_of_exponent_ge (hp v) hv (neg_le_neg (hb i))).trans
        (le_add_of_nonneg_right zero_le_one)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hv (neg_nonpos.mpr (hl i).le)).trans
        (le_add_of_nonneg_left (Real.rpow_pos_of_pos (hp v) _).le)
  constructor
  · exact tendsto_integral_filter_of_dominated_convergence
      (F := fun i v => D v ^ (-l i)) (fun v => D v ^ (-L) + 1)
      (Eventually.of_forall fun i => (hm.pow_const _).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ (hd i)) (hi.add (integrable_const 1))
      (ae_of_all _ fun v => tendsto_const_nhds.rpow hc.tendsto.neg (Or.inl (hp v).ne'))
  intro i
  have hw : 0 ≤ σ.real univ := measureReal_nonneg
  rcases le_or_gt r (1/2) with hsmall|hbig
  · refine ((angular_estimate σ (hl i) hr D hm hD).2 hsmall).trans
      (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
    have hk : l i * (1/2 : ℝ)^(-l i-1) ≤ L * (1/2 : ℝ)^(-L-1) :=
      mul_le_mul (hb i) (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith [hb i])) (by positivity) hL.le
    rw [mul_right_comm _ r]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) hw)
      hr0
  · have hK : σ.real univ ≤ (max 2 (L * (1/2 : ℝ)^(-L-1)) * σ.real univ) * r := by
      have hh : 1 ≤ max 2 (L * (1/2 : ℝ)^(-L-1)) * r :=
        (show 1 ≤ 2*r by linarith).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      rw [mul_right_comm]
      exact le_mul_of_one_le_left hw hh
    have h₁ := norm_integral_le_of_norm_le
      (show Integrable (fun v => D v ^ (-L) + 1) σ from hi.add (integrable_const _))
      (ae_of_all _ (hd i))
    rw [integral_add hi (integrable_const 1),integral_const,smul_eq_mul,mul_one] at h₁
    have h₂ : 0 ≤ ∫ v, D v ^ (-l i) ∂σ :=
      integral_nonneg fun v => (Real.rpow_pos_of_pos (hp v) _).le
    rw [Real.norm_of_nonneg h₂] at h₁
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [norm_nonneg ((∫ v, D v ^ (-L) ∂σ) - σ.real univ)],
      by linarith [le_abs_self ((∫ v, D v ^ (-L) ∂σ) - σ.real univ),
        Real.norm_eq_abs ((∫ v, D v ^ (-L) ∂σ) - σ.real univ)]⟩

/-- On a compact parameter path the single largest singular exponent
supplies the common local angular majorant. The proof includes both signs
of the lag and does not require a uniform pointwise bound on the diagonal. -/
theorem spherical_path [CompactSpace I] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E} {y : Ω → E}
    {p : I → Cylinder} {l : I → ℝ} (s : I)
    (hA : ∀ i, 0 < (p i).A) (hB : ∀ i, 0 < (p i).B)
    (hr : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q)
    (ha : ContinuousAt (fun i => (p i).A) s) (hb : ContinuousAt (fun i => (p i).B) s)
    (hp : ContinuousAt (fun i => (p i).P) s) (hq : ContinuousAt (fun i => (p i).Q) s)
    (hl : ∀ i, 0 < l i) (hc : Continuous l)
    (he : ‖e‖ = 1) (hy : ∀ v, ‖y v‖ = 1)
    (hm : ∀ r : ℝ, Measurable fun v => ‖e - r • y v‖) (hσ : 0 < σ.real univ)
    (hi : ∀ i, Integrable (p i).G)
    (hs : ∀ i z, z ≠ 0 → shape (p i).A (p i).B (p i).G z =
      ∫ v, ‖e - exp (-|z|) • y v‖ ^ (-l i) ∂σ) :
    PathKernels p s := by
  obtain ⟨j,_,hmax⟩ := isCompact_univ.exists_isMaxOn ⟨s,mem_univ _⟩ hc.continuousOn
  let K := max 2 (l j * (1/2 : ℝ)^(-l j-1)) * σ.real univ
  let U (i) := shape (p i).A (p i).B (p i).G
  let B := fun z => ‖U j z - σ.real univ‖ + K * exp (-|z|)
  have hrow (z : ℝ) (hz : z ≠ 0) :
      ContinuousAt (fun i => U i z) s ∧ ∀ i, ‖U i z - σ.real univ‖ ≤ B z := by
    let r := exp (-|z|)
    have hD (v : Ω) : |‖e - r • y v‖ - 1| ≤ r := by
      have hh := abs_norm_sub_norm_le (e - r • y v) e
      rw [he,show e - r • y v - e = -(r • y v) by abel,norm_neg,norm_smul,hy v,
        Real.norm_of_nonneg (show 0 ≤ r from (Real.exp_pos _).le),mul_one] at hh
      exact hh
    have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))
    have hU (i) := hs i z hz
    unfold B U
    simp_rw [hU]
    exact angular_dominated (σ := σ) (Real.exp_pos _).le hr' (hm r) hD (hl j) hl
      (fun i => hmax (mem_univ i)) hc.continuousAt
  have hB' : Integrable B :=
    (spherical_shape (hA j) (hB j) (hl j) he hy hm (hi j) (hs j)).2.norm.add
      (exp_abs_integrable.const_mul K)
  have hk (i) := spherical_kernel (hA i) (hB i) (hl i) he hy hm hσ (hi i) (hs i)
  refine ⟨hr,⟨σ.real univ,?_,?_⟩,hp,hq⟩
  · exact lag_limit_of_shape ha hb (hA s) (fun i => (hk i).1) hB'
      (fun i z hz => (hrow z hz).2 i) (fun z hz => (hrow z hz).1)
  · refine lag_limit_of_shape hb ha (hB s) (fun i => (hk i).2) hB'.comp_neg ?_ ?_
    · intro i z hz
      rw [shape_rev]
      exact (hrow (-z) (neg_ne_zero.mpr hz)).2 i
    · intro z hz
      simp_rw [shape_rev]
      exact (hrow (-z) (neg_ne_zero.mpr hz)).1

private theorem shape_sphericalLag {n : ℕ} (e : Global.Space n) (l a b z : ℝ) :
    shape a b (MovingPlanes.sphericalLag l a b e) z =
      ∫ v, ‖e - exp (-|z|) • (v : Global.Space n)‖ ^ (-l)
        ∂(volume : Measure (Global.Space n)).toSphere := by
  rw [shape,MovingPlanes.sphericalLag,← mul_assoc,← Real.exp_add,
    show b * max z 0 + a * max (-z) 0 + (-b * max z 0 - a * max (-z) 0) = 0 by ring,
    Real.exp_zero,one_mul]
  rfl

/-- The Haar specialization with an arbitrary representative at lag zero. -/
theorem spherical_path_of_integrals [CompactSpace I] {n : ℕ}
    {e : Global.Space n} {p : I → Cylinder} {l : I → ℝ} (s : I)
    (hA : ∀ i, 0 < (p i).A) (hB : ∀ i, 0 < (p i).B)
    (hr : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q)
    (ha : ContinuousAt (fun i => (p i).A) s) (hb : ContinuousAt (fun i => (p i).B) s)
    (hp : ContinuousAt (fun i => (p i).P) s) (hq : ContinuousAt (fun i => (p i).Q) s)
    (hl : ∀ i, 0 < l i) (hc : Continuous l) (he : ‖e‖ = 1)
    (hG : ∀ i z, z ≠ 0 → (p i).G z =
      MovingPlanes.sphericalLag (l i) (p i).A (p i).B e z)
    (hi : ∀ i, Integrable (p i).G) : PathKernels p s := by
  let σ := (volume : Measure (Global.Space n)).toSphere
  have : Nontrivial (Global.Space n) := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  refine spherical_path (σ := σ) (y := fun v => (v : Global.Space n))
    s hA hB hr ha hb hp hq hl hc he (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop)) measureReal_univ_pos hi ?_
  intro i z hz
  rw [shape,hG i z hz]
  exact shape_sphericalLag e (l i) (p i).A (p i).B z

/-- For the actual Haar angular kernel, the positive equation controls
its diagonal singularity via MovingPlanes.kernel_of_row. Thus no separate
integrability estimate, including at the extremal parameter, is needed. -/
theorem spherical_path_of_solutions [CompactSpace I] {n : ℕ}
    {e : Global.Space n} {p : I → Cylinder} {l : I → ℝ} (s : I)
    (hA : ∀ i, 0 < (p i).A) (hB : ∀ i, 0 < (p i).B)
    (hr : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q)
    (ha : ContinuousAt (fun i => (p i).A) s) (hb : ContinuousAt (fun i => (p i).B) s)
    (hp : ContinuousAt (fun i => (p i).P) s) (hq : ContinuousAt (fun i => (p i).Q) s)
    (hl : ∀ i, 0 < l i) (hc : Continuous l) (he : ‖e‖ = 1)
    (hG : ∀ i z, z ≠ 0 → (p i).G z =
      MovingPlanes.sphericalLag (l i) (p i).A (p i).B e z)
    (hsol : ∀ i, ∃ U, physicalSolution (p i) U) : PathKernels p s := by
  refine spherical_path_of_integrals s hA hB hr ha hb hp hq hl hc he hG ?_
  intro i
  obtain ⟨U,hu⟩ := hsol i
  let f := power (p i).Q U.2
  let K := MovingPlanes.sphericalLag (l i) (p i).A (p i).B e
  have hK : K =ᵐ[volume] (p i).G :=
    (volume.ae_ne 0).mono fun z hz => (hG i z hz).symm
  have h₀ : U.1 0 = conv (p i).G f 0 := by
    have h := congrFun (congrArg Prod.fst hu.1.1) 0
    change U.1 0 = conv (p i).G (fun y => U.2 y ^ (p i).Q) 0
    simpa only [T,zero_mul,Real.exp_zero,one_mul] using h
  have hh : MovingPlanes.lag K f 0 = U.1 0 := by
    rw [h₀,MovingPlanes.lag,conv,← integral_sub_left_eq_self
      (fun z => K (0-z) * f z) volume 0]
    simp only [sub_sub_cancel]
    exact integral_congr_ae (hK.mono fun z hz => congrArg (fun a => a * f (0-z)) hz)
  have hrow : 0 < MovingPlanes.lag K f 0 := hh.symm ▸ hu.2.1.pos 0
  exact (MovingPlanes.kernel_of_row he (hl i) (hA i) (hB i)
    (hu.2.2.1.power_cont _) (fun t => Real.rpow_pos_of_pos (hu.2.2.1.pos t) _) hrow).congr hK

end AngularPath

/-! ## Relative derivatives on affine lines in the chart

The exponents are fixed in this section. A bound relative to the field
is preserved even by convolution with the singular positive lag. -/

section Variations

variable {U : Set ℝ} {F V D E : ℝ → ℝ → ℝ} {G : ℝ → ℝ}

/-- A differentiable family of nonnegative profiles with a uniform
pointwise relative derivative estimate. Zero cutoff values are allowed. -/
def Variation (U : Set ℝ) (F D : ℝ → ℝ → ℝ) : Prop :=
  ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ h ∈ U, Continuous (F h) ∧ Continuous (D h) ∧
    ∀ t, 0 ≤ F h t ∧ F h t ≤ B ∧ |D h t| ≤ L * F h t ∧
      HasDerivAt (fun x => F x t) (D h t) h

def Varies (U : Set ℝ) (F : ℝ → ℝ → ℝ) : Prop := ∃ D, Variation U F D

theorem Varies.add (hf : Varies U F) (hv : Varies U V) :
    Varies U (fun h t => F h t + V h t) := by
  obtain ⟨D,B,L,hB,hL,hf⟩ := hf
  obtain ⟨E,C,M,hC,hM,hv⟩ := hv
  refine ⟨fun h t => D h t + E h t,B+C,L+M,by positivity,by positivity,fun h hh => ?_⟩
  obtain ⟨f,d,b⟩ := hf h hh
  obtain ⟨g,e,c⟩ := hv h hh
  refine ⟨f.add g,d.add e,fun t => ?_⟩
  obtain ⟨p,q,r,s⟩ := b t
  obtain ⟨p',q',r',s'⟩ := c t
  exact ⟨add_nonneg p p',add_le_add q q',(abs_add_le _ _).trans
    ((add_le_add r r').trans (by nlinarith)),s.add s'⟩

theorem Varies.mul (hf : Varies U F) (hv : Varies U V) :
    Varies U (fun h t => F h t * V h t) := by
  obtain ⟨D,B,L,hB,hL,hf⟩ := hf
  obtain ⟨E,C,M,hC,hM,hv⟩ := hv
  refine ⟨fun h t => D h t * V h t + F h t * E h t,B*C,L+M,
    by positivity,by positivity,fun h hh => ?_⟩
  obtain ⟨f,d,b⟩ := hf h hh
  obtain ⟨g,e,c⟩ := hv h hh
  refine ⟨f.mul g,(d.mul g).add (f.mul e),fun t => ?_⟩
  obtain ⟨p,q,r,s⟩ := b t
  obtain ⟨p',q',r',s'⟩ := c t
  refine ⟨mul_nonneg p p',mul_le_mul q q' p' hB, (abs_add_le _ _).trans ?_,s.mul s'⟩
  rw [abs_mul,abs_mul,abs_of_nonneg p',abs_of_nonneg p]
  exact (add_le_add (mul_le_mul_of_nonneg_right r p')
    (mul_le_mul_of_nonneg_left r' p)).trans (le_of_eq (by ring))

theorem Variation.power {m : ℝ} (hf : Variation U F D) (hm : 0 < m)
    (hp : ∀ h ∈ U, ∀ t, 0 < F h t) :
    Variation U (fun h t => F h t ^ m) (fun h t => D h t * m * F h t ^ (m-1)) := by
  obtain ⟨B,L,hB,hL,hf⟩ := hf
  refine ⟨B^m,L*m,Real.rpow_nonneg hB _,mul_nonneg hL hm.le,fun h hh => ?_⟩
  obtain ⟨f,d,b⟩ := hf h hh
  have he : ∀ t, F h t ≠ 0 := fun t => (hp h hh t).ne'
  refine ⟨f.rpow_const (fun t => Or.inl (he t)),
    (d.mul continuous_const).mul (f.rpow_const (fun t => Or.inl (he t))),fun t => ?_⟩
  obtain ⟨p,q,r,s⟩ := b t
  refine ⟨Real.rpow_nonneg p _,Real.rpow_le_rpow p q hm.le,?_,
    s.rpow_const (Or.inl (he t))⟩
  rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_nonneg (Real.rpow_nonneg p _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r hm.le)
    (Real.rpow_nonneg p (m-1))).trans_eq ?_
  rw [Real.rpow_sub_one (he t)]
  field_simp [he t]

theorem Variation.convolve (hf : Variation U F D) (ho : IsOpen U)
    (hg : Integrable G) (hn : ∀ᵐ z, 0 ≤ G z) :
    Variation U (fun h => conv G (F h)) (fun h => conv G (D h)) := by
  obtain ⟨B,L,hB,hL,hf⟩ := hf
  have bf (h) (hh : h ∈ U) (t) : ‖F h t‖ ≤ B := by
    obtain ⟨p,q,_⟩ := (hf h hh).2.2 t
    rwa [Real.norm_of_nonneg p]
  have bd (h) (hh : h ∈ U) (t) : ‖D h t‖ ≤ L * B :=
    ((hf h hh).2.2 t).2.2.1.trans
      (mul_le_mul_of_nonneg_left ((hf h hh).2.2 t).2.1 hL)
  refine ⟨(∫ z, G z) * B,L,mul_nonneg (integral_nonneg_of_ae hn) hB,hL,fun h hh => ?_⟩
  obtain ⟨f,d,b⟩ := hf h hh
  refine ⟨conv_cont hg f (bf h hh),conv_cont hg d (bd h hh),fun t => ?_⟩
  have i := bounded_remainder hg f (bf h hh) t
  have j := bounded_remainder hg d (bd h hh) t
  refine ⟨integral_nonneg_of_ae (hn.mono fun z hz => mul_nonneg hz (b (t-z)).1),?_,?_,?_⟩
  · rw [← integral_mul_const]
    exact integral_mono_ae i (hg.mul_const _)
      (hn.mono fun z hz => mul_le_mul_of_nonneg_left (b (t-z)).2.1 hz)
  · unfold conv
    rw [← integral_const_mul,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae j.norm (i.const_mul L) ?_)
    filter_upwards [hn] with z hz
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left (b (t-z)).2.2.1 hz).trans_eq (by ring)
  · apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x z => G z * F x (t-z)) (F' := fun x z => G z * D x (t-z))
      (bound := fun z => ‖G z‖ * (L * B)) (ho.mem_nhds hh) ?_ i j.1 ?_
      (hg.norm.mul_const _) ?_).2
    · filter_upwards [ho.mem_nhds hh] with x hx
      exact (bounded_remainder hg (hf x hx).1 (bf x hx) t).1
    · exact ae_of_all _ fun z x hx => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (bd x hx _) (norm_nonneg _))
    · exact ae_of_all _ fun z x hx => (((hf x hx).2.2 (t-z)).2.2.2).const_mul _

theorem Varies.cut (a : Marks) (i e : Bool) :
    Varies U (fun _ => χ a i e) := by
  refine ⟨fun _ _ => 0,1,0,zero_le_one,le_rfl,fun _ _ =>
    ⟨χ_cont _ _ _,continuous_const,fun t =>
      ⟨(χ_bounds _ _ _ _).1,(χ_bounds _ _ _ _).2,by simp,hasDerivAt_const _ _⟩⟩⟩

theorem Varies.linear {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (w v : C(EReal,ℝ)) (hδ : 0 < δ)
    (hs : ∀ h ∈ U, |h| ≤ 1) (hp : ∀ h ∈ U, ∀ t, δ < (w + h • v) t) :
    Varies U (fun h (t : ℝ) => weight a b t * (w + h • v) t) := by
  have c : Continuous (weight a b) := by unfold weight; fun_prop
  refine ⟨fun _ (t : ℝ) => weight a b t * v t,‖w‖+‖v‖,‖v‖/δ,
    by positivity,by positivity,fun h hh =>
      ⟨c.mul ((w + h • v).continuous.comp continuous_coe_real_ereal),
        c.mul (v.continuous.comp continuous_coe_real_ereal),fun t => ?_⟩⟩
  have pw : 0 < weight a b t := Real.exp_pos _
  have px := hδ.trans (hp h hh t)
  have b₀ : weight a b t ≤ 1 := by simpa using weight_bound (le_min ha.le hb.le) t
  refine ⟨(mul_pos pw px).le,?_,?_,?_⟩
  · refine (mul_le_of_le_one_left px.le b₀).trans (((le_abs_self _).trans
      ((w + h • v).norm_coe_le_norm t)).trans ((norm_add_le _ _).trans ?_))
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (hs h hh))
  · rw [abs_mul,abs_of_pos pw,mul_left_comm (‖v‖/δ)]
    exact mul_le_mul_of_nonneg_left ((v.norm_coe_le_norm t).trans
      ((div_mul_cancel₀ ‖v‖ hδ.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hp h hh t).le (by positivity)))) pw.le
  · simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' h).mul_const (v t)).const_add (w t)).const_mul (weight a b t)

theorem Varies.multiplier (b : ℝ) (hs : ∀ h ∈ U, |h| ≤ 1) :
    Varies U (fun h t => exp (h*b * ψ t)) := by
  have c : Continuous ψ := by unfold ψ; fun_prop (disch := intros; positivity)
  refine ⟨fun h t => exp (h*b*ψ t) * (b * ψ t),exp |b|,|b|,
    (Real.exp_pos _).le,abs_nonneg _,fun h hh => ?_⟩
  have hc : Continuous (fun t => exp (h*b*ψ t)) := by fun_prop
  refine ⟨hc,hc.mul (continuous_const.mul c),fun t => ?_⟩
  have pn := (ψ_bounds t).1
  have bp : |b * ψ t| ≤ |b| := by
    rw [abs_mul,abs_of_pos pn]
    exact mul_le_of_le_one_right (abs_nonneg _) (ψ_bounds t).2.1
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_,?_,?_⟩
  · rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs h hh)).trans bp
  · rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm |b|]
    exact mul_le_mul_of_nonneg_left bp (Real.exp_pos _).le
  · simpa only [one_mul] using (((hasDerivAt_id' h).mul_const b).mul_const (ψ t)).exp

theorem Varies.marked {m : ℝ} (a : Marks) (i : Bool) (hf : Varies U F)
    (ho : IsOpen U) (hg : Integrable G) (hn : ∀ᵐ z, 0 ≤ G z)
    (hm : 0 < m) (hp : ∀ h ∈ U, ∀ t, 0 < F h t) :
    Varies U (fun h t =>
      χ a i true t * conv G (fun y => χ a i true y * F h y ^ m) t +
      χ a i false t * conv G (fun y => χ a i false y * F h y ^ m) t) := by
  obtain ⟨D,hD⟩ := hf
  have hf' : Varies U (fun h t => F h t ^ m) := ⟨_,hD.power hm hp⟩
  have term (e : Bool) :
      Varies U (fun h t => χ a i e t * conv G (fun y => χ a i e y * F h y ^ m) t) := by
    obtain ⟨_,hd⟩ := (Varies.cut a i e).mul hf'
    exact (Varies.cut a i e).mul ⟨_,hd.convolve ho hg hn⟩
  exact (term true).add (term false)

/-- Along every affine line of the field and multiplier, both reconstructed
components have bounded relative first derivatives, including at resonance. -/
theorem forward_variation {p : Cylinder} {ω δ : ℝ} {a : Marks} {z : X}
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G))
    (hp : 0 < p.P) (hq : 0 < p.Q) (hδ : 0 < δ)
    (hb : ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t) (v : Tangent) :
    let Z := fun h : ℝ => forward a p ((z,0) + h • v)
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ Varies U (fun h => (Z h).1) ∧
      Varies U (fun h => (Z h).2) ∧ ∀ h ∈ U, ∀ t, 0 < (Z h).1 t ∧ 0 < (Z h).2 t := by
  let U := {h : ℝ | z + h • v.1 ∈ Metric.ball z δ} ∩ Metric.ball (0:ℝ) 1
  have ho : IsOpen U := (Metric.isOpen_ball.preimage
    (show Continuous (fun h : ℝ => z + h • v.1) by fun_prop)).inter Metric.isOpen_ball
  have hs (h) (hh : h ∈ U) : |h| ≤ 1 := by
    simpa [Real.dist_eq] using (Metric.mem_ball.mp hh.2).le
  have hf (h) (hh : h ∈ U) (t) : δ < (z.1 + h • v.1.1) t := (hb _ hh.1 t).1
  have hu (h) (hh : h ∈ U) (t) : δ < (z.2 + h • v.1.2) t := (hb _ hh.1 t).2
  have h₁ := Varies.linear j.rate k.rate _ _ hδ hs hf
  have h₂ := Varies.linear k.rate j.rate _ _ hδ hs hu
  have h₃ := Varies.marked a true h₂ ho k.integrable k.nonneg hq
    (fun h hh t => mul_pos (Real.exp_pos _) (hδ.trans (hu h hh t)))
  have h₄ := Varies.marked a false h₁ ho j.integrable j.nonneg hp
    (fun h hh t => mul_pos (Real.exp_pos _) (hδ.trans (hf h hh t)))
  refine ⟨U,ho,by simp [U,hδ],?_,?_,fun h hh t => ?_⟩
  · have e : (fun h : ℝ => (forward a p ((z,0) + h • v)).1) =
        (fun h t => weight p.A p.B t * (z.1 + h • v.1.1) t +
          exp (h*v.2 * ψ t) * cutRow a true p.G p.Q (W p (z + h • v.1)).2 t) := by
      funext h t
      change _ + exp ((0 + h*v.2) * ψ t) * _ = _
      rw [zero_add]
      rfl
    rw [e]
    exact h₁.add ((Varies.multiplier v.2 hs).mul h₃)
  · simp only [← convRev_eq] at h₄
    exact h₂.add h₄
  · obtain ⟨d,e⟩ := forward_decay (v := (z,0) + h • v) a k j hp hq
      (fun x => ⟨hδ.trans (hf h hh x),hδ.trans (hu h hh x)⟩)
    exact ⟨d.1 t,e.1 t⟩

end Variations

section NullSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {a : Marks} {C : H → Cylinder} {r : H} {z : X} {v : Tangent}

/-- Off the solution graph the two residuals are still related exactly,
as soon as the normalized output is nonzero. -/
theorem residual_identity {p : Cylinder} {q : Tangent} (h : Φ a p q.2 q.1 ≠ 0) :
    forward a p q - T p q.2 (forward a p q) = W p (q.1 - Φ a p q.2 q.1) := by
  have hr : S a p q.2 (forward a p q) ∈ range (W p) := by
    by_contra hh
    apply h
    change coordinates p (S a p q.2 (forward a p q)) = 0
    simp only [coordinates,dite_eq_right hh]
  have h₀ : W p (q.1 - Φ a p q.2 q.1) = W p q.1 - W p (Φ a p q.2 q.1) := by
    apply Prod.ext <;> funext t <;> exact mul_sub _ _ _
  have h₁ : W p (Φ a p q.2 q.1) = S a p q.2 (forward a p q) := W_coordinates p hr
  rw [h₀,h₁,S,forward,reconstruct,N_add]
  abel

theorem null_lift (hd : DifferentiableAt ℝ (residual a C) (r,(z,0)))
    (h₀ : residual a C (r,(z,0)) = 0) (hz : z ≠ 0)
    (hv : (linearization a C (r,(z,0)) v).1 = 0) :
    let F := fun h : ℝ => forward a (C r) ((z,0) + h • v)
    let L := fun h : ℝ => F h - T (C r) (h*v.2) (F h)
    ∀ t, HasDerivAt (fun h => (L h).1 t) 0 0 ∧ HasDerivAt (fun h => (L h).2 t) 0 0 := by
  let e := fun h : ℝ => (r,(z,0) + h • v)
  have e₀ : (r,(z,0)) = e 0 := by simp [e]
  have he : HasDerivAt e (0,v) 0 :=
    (hasDerivAt_const (0:ℝ) r).prodMk (by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add ((z,0) : Tangent))
  let R := fun h => (residual a C (e h)).1
  have hR : HasDerivAt R 0 0 :=
    (hd.hasFDerivAt.fst.comp_hasDerivAt_of_eq 0 he e₀).congr_deriv hv
  have hc : Tendsto (fun h : ℝ => (e h).2.1 - R h) (𝓝 0) (𝓝 z) := by
    have h := he.continuousAt.snd.fst.tendsto.sub hR.continuousAt.tendsto
    simpa only [R,← e₀,h₀,Prod.fst_zero,sub_zero] using h
  have hΦ : ∀ᶠ h in 𝓝 (0:ℝ), Φ a (C r) (e h).2.2 (e h).2.1 ≠ 0 := by
    filter_upwards [hc.eventually (compl_singleton_mem_nhds hz)] with h hh
    change (e h).2.1 - ((e h).2.1 - Φ a (C r) (e h).2.2 (e h).2.1) ≠ 0 at hh
    rwa [sub_sub_cancel] at hh
  intro F L t
  have hL : L =ᶠ[𝓝 (0:ℝ)] fun h => W (C r) (R h) := by
    filter_upwards [hΦ] with h hh
    have hm : (e h).2.2 = h*v.2 := zero_add _
    have hu := residual_identity hh
    rw [hm] at hu
    exact hu.trans (by change W _ _ = W _ ((e h).2.1 - Φ a (C r) (e h).2.2 (e h).2.1)
                       rw [hm])
  have d (A : X →L[ℝ] ℝ) (w : ℝ) : HasDerivAt (fun h => w * A (R h)) 0 0 := by
    simpa only [Function.comp_def,map_zero,mul_zero] using
      (A.hasFDerivAt.comp_hasDerivAt 0 hR).const_mul w
  let Q : C(EReal,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (t : EReal)
  constructor
  · refine (d (Q.comp (.fst ℝ _ _)) (weight (C r).A (C r).B t)).congr_of_eventuallyEq ?_
    exact hL.mono fun _ h => congrArg (fun w : Raw => w.1 t) h
  · refine (d (Q.comp (.snd ℝ _ _)) (weight (C r).B (C r).A t)).congr_of_eventuallyEq ?_
    exact hL.mono fun _ h => congrArg (fun w : Raw => w.2 t) h

/-- Actual physical scores along a tangent line. This uses the first
component of the residual derivative only, before imposing the median. -/
theorem null_equations {ω δ : ℝ} (k : Kernel (C r).B ω (C r).G)
    (j : Kernel (C r).A ω (rev (C r).G)) (hp : 0 < (C r).P) (hq : 0 < (C r).Q)
    (hδ : 0 < δ) (hb : ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t)
    (hd : DifferentiableAt ℝ (residual a C) (r,(z,0)))
    (h₀ : residual a C (r,(z,0)) = 0) (hv : (linearization a C (r,(z,0)) v).1 = 0) :
    let F := fun h : ℝ => forward a (C r) ((z,0) + h • v)
    let u := (F 0).1
    let w := (F 0).2
    ∃ f g : ℝ → ℝ, (Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) ∧
      (Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B) ∧ ∀ t,
        HasDerivAt (fun h => (F h).1 t) (u t * f t) 0 ∧
        HasDerivAt (fun h => (F h).2 t) (w t * g t) 0 ∧
        u t * f t = (C r).Q * conv (C r).G (fun y => w y ^ (C r).Q * g y) t +
          v.2 * ψ t * u t ∧
        w t * g t = (C r).P * conv (rev (C r).G) (fun y => u y ^ (C r).P * f y) t := by
  intro F u w
  have hz : z ≠ 0 := by
    have hh := (hb z (Metric.mem_ball_self hδ) ⊤).1
    intro he
    rw [he] at hh
    exact hδ.not_gt hh
  obtain ⟨U,ho,hU,⟨D,hD⟩,⟨E,hE⟩,hpos⟩ :=
    forward_variation (a := a) k j hp hq hδ hb v
  have pu (t) : 0 < u t := (hpos 0 hU t).1
  have pw (t) : 0 < w t := (hpos 0 hU t).2
  have left := ((hE.power hq (fun h hh t => (hpos h hh t).2)).convolve ho
    k.integrable k.nonneg)
  have right := ((hD.power hp (fun h hh t => (hpos h hh t).1)).convolve ho
    j.integrable j.nonneg)
  obtain ⟨_,_,_,_,left⟩ := left
  obtain ⟨_,_,_,_,right⟩ := right
  obtain ⟨_,L,_,_,hD⟩ := hD
  obtain ⟨_,M,_,_,hE⟩ := hE
  obtain ⟨cu,cd,hdx⟩ := hD 0 hU
  obtain ⟨cw,ce,hex⟩ := hE 0 hU
  let f := fun t => D 0 t / u t
  let g := fun t => E 0 t / w t
  have eqf (t) : u t * f t = D 0 t := mul_div_cancel₀ _ (pu t).ne'
  have eqg (t) : w t * g t = E 0 t := mul_div_cancel₀ _ (pw t).ne'
  have H : u = conv (C r).G (power (C r).Q w) := by
    have hs : F 0 = T (C r) 0 (F 0) := by
      have hh : F 0 = forward a (C r) (z,0) := by simp [F]
      rw [hh]
      exact root_fixed h₀ (by rw [← hh]; exact pu 0)
    funext t
    have hh := congrFun (congrArg Prod.fst hs) t
    simp only [T,zero_mul,Real.exp_zero,one_mul] at hh
    exact hh
  refine ⟨f,g,⟨cd.div cu (fun t => (pu t).ne'),L,fun t => ?_⟩,
    ⟨ce.div cw (fun t => (pw t).ne'),M,fun t => ?_⟩,fun t => ?_⟩
  · rw [Real.norm_eq_abs,show f t = D 0 t / u t from rfl,abs_div,abs_of_pos (pu t)]
    exact (div_le_iff₀ (pu t)).mpr (hdx t).2.2.1
  · rw [Real.norm_eq_abs,show g t = E 0 t / w t from rfl,abs_div,abs_of_pos (pw t)]
    exact (div_le_iff₀ (pw t)).mpr (hex t).2.2.1
  rw [eqf,eqg]
  have du : HasDerivAt (fun h => (F h).1 t) (D 0 t) 0 := (hdx t).2.2.2
  have dw : HasDerivAt (fun h => (F h).2 t) (E 0 t) 0 := (hex t).2.2.2
  obtain ⟨dl,dr⟩ := null_lift hd h₀ hz hv t
  have hm : HasDerivAt (fun h : ℝ => exp (h*v.2*ψ t)) (v.2*ψ t) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v.2).mul_const (ψ t)).exp
  refine ⟨du,dw,?_,?_⟩
  · have de := (du.sub (hm.mul ((left 0 hU).2.2 t).2.2.2)).unique dl
    have de' : D 0 t = v.2 * ψ t * conv (C r).G (power (C r).Q w) t +
        exp (0*v.2*ψ t) * conv (C r).G (fun y => E 0 y * (C r).Q * w y ^ ((C r).Q-1)) t :=
      sub_eq_zero.mp de
    rw [de',← H,zero_mul,zero_mul,Real.exp_zero,one_mul,add_comm]
    congr 1
    rw [conv,conv,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [← eqg,Real.rpow_sub_one (pw _).ne']
    field_simp [(pw _).ne']
  · change HasDerivAt (fun h => (F h).2 t -
      convRev (C r).G (power (C r).P (F h).1) t) 0 0 at dr
    simp_rw [convRev_eq] at dr
    have de := (dw.sub ((right 0 hU).2.2 t).2.2.2).unique dr
    have de' : E 0 t = conv (rev (C r).G) (fun y => D 0 y * (C r).P * u y ^ ((C r).P-1)) t :=
      sub_eq_zero.mp de
    rw [de',conv,conv,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [← eqf,Real.rpow_sub_one (pu _).ne']
    field_simp [(pu _).ne']

end NullSpace

/-! ## From the two pointwise linearized equations to the marginal L² laws -/

/-- For the two radial probability measures the column operator is the
conditional expectation associated to the flipped joint law. -/
theorem adjoint_probability (D : Global.RadialData) :
    Riesz.Represents (D.C†) (Function.swap D.K) := by
  let _ := D.probμ
  let _ := D.probν
  have hm : Measurable (Function.uncurry (Function.swap D.K)) := D.measurable.comp measurable_swap
  have hp : ∀ᵐ y ∂D.ν, ∀ᵐ x ∂D.μ, 0 ≤ Function.swap D.K y x :=
    (Measure.ae_ae_comm (p := fun x y => 0 ≤ D.K x y)
      (measurableSet_le measurable_const D.measurable)).mp
        (D.positive.mono fun _ h => h.mono fun _ k => k.le)
  let B := Compactness.condOp D.law.flip hm hp
  have hB : Riesz.Represents B (Function.swap D.K) :=
    Compactness.condOp_represents D.law.flip hm hp
  have eq : D.C† = B := by
    ext g : 1
    apply ext_inner_right ℝ
    intro f
    let F := fun p : ℝ × ℝ => D.K p.1 p.2 * f p.2 * g p.1
    have mf : Measurable F :=
      (D.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).mul
        ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
    have i : Integrable F (D.μ.prod D.ν) := by
      apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
      refine ⟨(D.reprC f).mono (fun x hx => hx.1.mul_const (g x)),
        ((Lp.memLp (D.C |f|)).integrable_mul (Lp.memLp |g|)).congr ?_⟩
      filter_upwards [D.reprC |f|,D.positive,Lp.coeFn_abs g] with x hx hl hg
      change D.C |f| x * (|g| : Riesz.L2 D.μ) x = _
      rw [hx.2,hg,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hl,Lp.coeFn_abs f] with y hy hf
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos hy,hf]
    rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def,
      MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x, ∫ y, F (x,y) ∂D.ν ∂D.μ := by
        apply integral_congr_ae
        filter_upwards [D.reprC f] with x hx
        rw [Real.inner_apply,hx.2,mul_comm,← integral_mul_const]
      _ = ∫ y, ∫ x, F (x,y) ∂D.μ ∂D.ν := integral_integral_swap i
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hB g] with y hy
        rw [Real.inner_apply,hy.2,← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        unfold F Function.swap
        ring
  rwa [eq]

section Marginals

variable {μ ν : Measure ℝ} {P Q M : ℝ} {u w : ℝ → ℝ}

theorem score_ext (hμ : μ = firstMarginal u P M) {f g : Riesz.L2 μ}
    (h : ∀ᵐ t, f (exp t) = g (exp t)) : f = g := by
  apply Lp.ext
  have h' (a b : ℝ → ℝ) (hm : MeasurableSet {x | a x = b x})
      (ha : ∀ᵐ t, a (exp t) = b (exp t)) : ∀ᵐ x ∂μ, a x = b x := by
    rw [hμ,firstMarginal,ae_map_iff Real.measurable_exp.aemeasurable hm]
    exact ha.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  exact h' f g (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable) h

theorem realize_score [IsProbabilityMeasure μ] (hu : Regular P u) (hM : 0 < M)
    (hμ : μ = firstMarginal u P M) {f : ℝ → ℝ}
    (hf : Measurable f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) :
    ∃ b : Riesz.L2 μ, ∀ᵐ t, b (exp t) = f t := by
  obtain ⟨hc,B,hb⟩ := hf
  have hm : MemLp (f ∘ Real.log) 2 μ := MemLp.of_bound
    (hc.comp Real.measurable_log).aestronglyMeasurable B
      (ae_of_all _ fun t => hb _)
  refine ⟨hm.toLp _,?_⟩
  filter_upwards [score_ae (R := fun r => hm.toLp _ r = f (Real.log r))
    hu hM hμ hm.coeFn_toLp] with t ht
  rwa [Real.log_exp] at ht

/-- Undo the density on the incoming marginal. The diagonal need never
be evaluated to obtain the conditional form of a tangent equation. -/
theorem score_action {A : Riesz.L2 ν →L[ℝ] Riesz.L2 μ} {K : ℝ → ℝ → ℝ}
    {G : ℝ → ℝ} (hu : Regular P u) (hw : Regular Q w) (hM : 0 < M)
    (hμ : μ = firstMarginal u P M) (hν : ν = firstMarginal w Q M)
    (hA : Riesz.Represents A K)
    (hK : ∀ t y, t ≠ y → K (exp t) (exp y) = M * G (t-y) / (u t * w y))
    {b : Riesz.L2 ν} {g : ℝ → ℝ} (hb : ∀ᵐ y, b (exp y) = g y) :
    ∀ᵐ t, u t * A b (exp t) = conv G (fun y => w y ^ Q * g y) t := by
  have aux (f : ℝ → ℝ) (hi : Integrable f ν) :
      (∫ y, f y ∂ν) = ∫ y, (w y ^ (Q+1) / M) * f (exp y) := by
    let ρ := fun y => ENNReal.ofReal (power (Q+1) w y / M)
    have hm : Measurable ρ := ((hw.power_diff _).continuous.measurable.div_const M).ennreal_ofReal
    rw [hν,firstMarginal] at hi ⊢
    rw [integral_map (μ := volume.withDensity ρ) Real.measurable_exp.aemeasurable hi.1,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [ρ,power,ENNReal.toReal_ofReal (div_nonneg
      (Real.rpow_pos_of_pos (hw.pos y) _).le hM.le),smul_eq_mul]
  have ha := score_ae (R := fun x => Integrable (fun y => K x y * b y) ν ∧
    A b x = ∫ y, K x y * b y ∂ν) hu hM hμ (hA b)
  filter_upwards [ha] with t ht
  rw [ht.2,aux _ ht.1,← integral_const_mul,conv,
    ← integral_sub_left_eq_self (fun z => G z * (w (t-z) ^ Q * g (t-z))) volume t]
  apply integral_congr_ae
  filter_upwards [hb,volume.ae_ne t] with y hy hne
  rw [sub_sub_cancel,hy,hK t y (Ne.symm hne),Real.rpow_add_one (hw.pos y).ne']
  field_simp [hM.ne',(hu.pos t).ne',(hw.pos y).ne']

end Marginals

/-- The physical meaning of the radial probability data at one solution.
All equalities are zeroth order. No spectral equations are included. -/
structure RadialLaw (D : Global.RadialData) (p : Cylinder) (Z : Raw) where
  M : ℝ
  pos : 0 < M
  left : D.μ = firstMarginal Z.1 p.P M
  right : D.ν = firstMarginal Z.2 p.Q M
  kernel : ∀ t y, t ≠ y →
    D.K (exp t) (exp y) = M * p.G (t-y) / (Z.1 t * Z.2 y)

section Identification

variable {D : Global.RadialData} {p : Cylinder} {Z : Raw}

theorem RadialLaw.reverse (l : RadialLaw D p Z) (t y : ℝ) (h : t ≠ y) :
    Function.swap D.K (exp t) (exp y) =
      l.M * rev p.G (t-y) / (Z.2 t * Z.1 y) := by
  rw [Function.swap,l.kernel y t (Ne.symm h),rev,neg_sub,mul_comm (Z.1 y)]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {a : Marks} {C : H → Cylinder} {r : H} {z : X}

/-- Both conditional equations and the actual derivatives observed by the
phase follow from the positive kernel formula and the marginal densities. -/
theorem physical_scores {ω δ : ℝ} (k : Kernel (C r).B ω (C r).G)
    (j : Kernel (C r).A ω (rev (C r).G)) (hp : 0 < (C r).P) (hq : 0 < (C r).Q)
    (hδ : 0 < δ) (hb : ∀ w ∈ Metric.ball z δ, ∀ t, δ < w.1 t ∧ δ < w.2 t)
    (hd : DifferentiableAt ℝ (residual a C) (r,(z,0)))
    (h₀ : residual a C (r,(z,0)) = 0) (hZ : forward a (C r) (z,0) = Z)
    (hu : Regular (C r).P Z.1) (hw : Regular (C r).Q Z.2) (l : RadialLaw D (C r) Z)
    (scale : Riesz.L2 D.μ) (hs : ∀ᵐ t, scale (exp t) = deriv Z.1 t / Z.1 t)
    (he : scale = ((C r).P*(C r).Q) • D.C ((D.C†) scale)) :
    ∃ s : Scores D (C r).P (C r).Q Z.1 (linearization a C (r,(z,0))),
      Observed (a := a) (C := C) (q := (r,(z,0))) s := by
  let _ := D.probμ
  let _ := D.probν
  have hbψ : Continuous ψ ∧ ∃ B, ∀ t, ‖ψ t‖ ≤ B := by
    refine ⟨by unfold ψ; fun_prop (disch := intros; positivity),1,fun t => ?_⟩
    rw [Real.norm_of_nonneg (ψ_bounds t).1.le]
    exact (ψ_bounds t).2.1
  obtain ⟨b,hb'⟩ := realize_score hu l.pos l.left ⟨hbψ.1.measurable,hbψ.2⟩
  let F := fun v : Tangent => fun h : ℝ => forward a (C r) ((z,0) + h • v)
  have aux (v : Tangent) : ∃ (f : Riesz.L2 D.μ) (g : Riesz.L2 D.ν),
      (linearization a C (r,(z,0)) v).1 = 0 →
      f = (C r).Q • D.C g + v.2 • b ∧ g = (C r).P • (D.C†) f ∧
      (∀ᵐ t, HasDerivAt (fun h => (F v h).1 t) (Z.1 t * f (exp t)) 0) ∧
      (∀ᵐ t, HasDerivAt (fun h => (F v h).2 t) (Z.2 t * g (exp t)) 0) := by
    by_cases hv : (linearization a C (r,(z,0)) v).1 = 0
    · obtain ⟨f,g,hf,hg,h⟩ := null_equations k j hp hq hδ hb hd h₀ hv
      simp only [zero_smul,add_zero,hZ] at h
      obtain ⟨u,hu'⟩ := realize_score hu l.pos l.left ⟨hf.1.measurable,hf.2⟩
      obtain ⟨w,hw'⟩ := realize_score hw l.pos l.right ⟨hg.1.measurable,hg.2⟩
      refine ⟨u,w,fun _ => ⟨score_ext l.left ?_,score_ext l.right ?_,?_,?_⟩⟩
      · have ha := score_action hu hw l.pos l.left l.right D.reprC l.kernel hw'
        filter_upwards [hu',hb',ha,
          score_ae (R := fun x => ((C r).Q • D.C w + v.2 • b) x =
            ((C r).Q • D.C w) x + (v.2 • b) x) hu l.pos l.left (Lp.coeFn_add _ _),
          score_ae (R := fun x => ((C r).Q • D.C w) x = (C r).Q * D.C w x)
            hu l.pos l.left (Lp.coeFn_smul _ _),
          score_ae (R := fun x => (v.2 • b) x = v.2 * b x)
            hu l.pos l.left (Lp.coeFn_smul _ _)] with t ht ht' hact hsum h1 h2
        rw [ht,hsum,h1,h2,ht']
        apply mul_left_cancel₀ (hu.pos t).ne'
        rw [(h t).2.2.1,← hact]
        ring
      · have ha := score_action hw hu l.pos l.right l.left (adjoint_probability D) l.reverse hu'
        filter_upwards [hw',ha,score_ae (R := fun x =>
          ((C r).P • (D.C†) u) x = (C r).P * (D.C†) u x)
          hw l.pos l.right (Lp.coeFn_smul _ _)] with t ht hact h1
        rw [ht,h1]
        apply mul_left_cancel₀ (hw.pos t).ne'
        rw [(h t).2.2.2,← hact]
        ring
      · filter_upwards [hu'] with t ht
        rw [ht]
        exact (h t).1
      · filter_upwards [hw'] with t ht
        rw [ht]
        exact (h t).2.1
    · exact ⟨0,0,fun heq => (hv heq).elim⟩
  choose f g h using aux
  refine ⟨⟨l.M,l.pos,l.left,f,g,b,scale,hb',hs,he,
    fun v hv => (h v hv).1,fun v hv => (h v hv).2.1⟩,
    fun v hv => (h v hv).2.2.1,?_⟩
  intro v hv hzero
  have hz : g v = 0 := hzero
  have h₁ := (h v hv).2.2.2
  rw [hz] at h₁
  filter_upwards [h₁,score_ae (R := fun x => (0 : Riesz.L2 D.ν) x = 0)
    hw l.pos l.right (Lp.coeFn_zero ℝ 2 D.ν)] with t ht heq
  rw [heq,mul_zero] at ht
  exact ht

/-- The spatial logarithmic derivative bound, with no spectral content. -/
def LogBound (f : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv f t| ≤ L * f t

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

theorem RadialLaw.scale {ω : ℝ} (l : RadialLaw D p Z)
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G)) (hp : 0 < p.P) (hq : 0 < p.Q)
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z) :
    ∃ d : Riesz.L2 D.μ, (∀ᵐ t, d (exp t) = deriv Z.1 t / Z.1 t) ∧
      d = (p.P * p.Q) • D.C ((D.C†) d) := by
  let _ := D.probμ
  let _ := D.probν
  obtain ⟨d,hd⟩ := realize_score hu l.pos l.left (logScore hu bu)
  obtain ⟨e,he'⟩ := realize_score hw l.pos l.right (logScore hw bw)
  have h₁ : Z.1 = conv p.G (power p.Q Z.2) := by
    have hh := congrArg Prod.fst he
    simp only [T,zero_mul,Real.exp_zero,one_mul] at hh
    exact hh
  have h₂ : Z.2 = conv (rev p.G) (power p.P Z.1) := by
    rw [← convRev_eq]
    exact congrArg Prod.snd he
  have hleft : d = p.Q • D.C e := by
    apply score_ext l.left
    filter_upwards [hd,score_action hu hw l.pos l.left l.right D.reprC l.kernel he',
      score_ae (R := fun x => (p.Q • D.C e) x = p.Q * D.C e x)
        hu l.pos l.left (Lp.coeFn_smul _ _)] with t ht hact hs
    apply mul_left_cancel₀ (hu.pos t).ne'
    rw [ht,hs,mul_div_cancel₀ _ (hu.pos t).ne',
      scale_row hu hw bw hq k.integrable k.nonneg h₁ t,← hact,mul_left_comm]
  have hright : e = p.P • (D.C†) d := by
    apply score_ext l.right
    filter_upwards [he',score_action hw hu l.pos l.right l.left
        (adjoint_probability D) l.reverse hd,
      score_ae (R := fun x => (p.P • (D.C†) d) x = p.P * (D.C†) d x)
        hw l.pos l.right (Lp.coeFn_smul _ _)] with t ht hact hs
    apply mul_left_cancel₀ (hw.pos t).ne'
    rw [ht,hs,mul_div_cancel₀ _ (hw.pos t).ne',
      scale_row hw hu bu hp j.integrable j.nonneg h₂ t,← hact,mul_left_comm]
  rw [hright,map_smul,smul_smul,mul_comm p.Q] at hleft
  exact ⟨d,hd,hleft⟩

end Identification

theorem Decay.regular_of_log {m : ℝ} {f : ℝ → ℝ} (hf : Decay f) (hm : 0 < m)
    (hd : Differentiable ℝ f) (hb : LogBound f) : Regular m f := by
  obtain ⟨L,hL,hb⟩ := hb
  apply hf.regular hm hd
  refine ((hf.2.2.2 m hm).const_mul (L*m)).mono'
    (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h : deriv (power m f) t = deriv f t * m * f t ^ (m-1) :=
    ((hd t).hasDerivAt.rpow_const (Or.inl (hf.1 t).ne')).deriv
  rw [h,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hm,
    abs_of_nonneg (Real.rpow_nonneg (hf.1 t).le _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb t) hm.le)
    (Real.rpow_nonneg (hf.1 t).le (m-1))).trans_eq ?_
  rw [Real.rpow_sub_one (hf.1 t).ne',power]
  field_simp [(hf.1 t).ne']

/-! ## Spatial regularity for the multiplied equation -/

section Windows

/-- Unit translations of one field have a common multiplicative bound. -/
def WindowRatio (u : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ x y : ℝ, dist y x ≤ 1 → u y ≤ A * u x

private theorem weight_window {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    {w : C(EReal,ℝ)} (hw : ∀ t, δ < w t) :
    WindowRatio (fun t : ℝ => weight a b t * w t) := by
  have hn : 0 < ‖w‖ := (hδ.trans (hw 0)).trans_le
    ((le_abs_self _).trans (w.norm_coe_le_norm 0))
  refine ⟨exp (a+b) * (‖w‖ / δ),by positivity,fun x y h => ?_⟩
  have h₁ : weight a b y ≤ exp (a+b) * weight a b x := by
    rw [weight,weight,← Real.exp_add,Real.exp_le_exp]
    rw [Real.dist_eq,abs_le] at h
    have hl : max (-x) 0 ≤ max (-y) 0 + 1 :=
      max_le (by linarith [le_max_left (-y) 0]) (by linarith [le_max_right (-y) 0])
    have hr : max x 0 ≤ max y 0 + 1 :=
      max_le (by linarith [le_max_left y 0]) (by linarith [le_max_right y 0])
    nlinarith
  have h₂ : w y ≤ ‖w‖ / δ * w x :=
    ((le_abs_self _).trans (w.norm_coe_le_norm y)).trans
      ((div_mul_cancel₀ ‖w‖ hδ.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hw x).le (by positivity)))
  exact (mul_le_mul h₁ h₂ (hδ.trans (hw y)).le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)

theorem WindowRatio.power {m : ℝ} {u : ℝ → ℝ} (h : WindowRatio u)
    (hp : ∀ t, 0 < u t) (hm : 0 < m) : WindowRatio (power m u) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A^m,Real.rpow_pos_of_pos hA _,fun x y hy => ?_⟩
  exact (Real.rpow_le_rpow (hp y).le (h x y hy) hm.le).trans_eq
    (Real.mul_rpow hA.le (hp x).le)

private theorem window_marked {G f : ℝ → ℝ} {B : ℝ} (a : Marks) (i : Bool)
    (hg : Integrable G) (hn : ∀ᵐ z, 0 ≤ G z) (hc : Continuous f)
    (hf : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) :
    let term := fun e => χ a i e t * conv G (fun y => χ a i e y * f y) t
    0 ≤ term true + term false ∧ term true + term false ≤ 2 * conv G f t := by
  intro term
  have he (e) : 0 ≤ term e ∧ term e ≤ conv G f t := by
    have hp (y) : 0 ≤ χ a i e y * f y := mul_nonneg (χ_bounds _ _ _ _).1 (hf y).le
    have hu (y) : χ a i e y * f y ≤ f y := mul_le_of_le_one_left (hf y).le (χ_bounds _ _ _ _).2
    have h₀ : 0 ≤ conv G (fun y => χ a i e y * f y) t :=
      integral_nonneg_of_ae (hn.mono fun z hz => mul_nonneg hz (hp _))
    refine ⟨mul_nonneg (χ_bounds _ _ _ _).1 h₀,
      (mul_le_of_le_one_left h₀ (χ_bounds _ _ _ _).2).trans ?_⟩
    exact integral_mono_ae (bounded_remainder hg ((χ_cont _ _ _).mul hc)
      (B := B) (fun y => by rw [Pi.mul_apply,Real.norm_of_nonneg (hp y)]
                            exact (hu y).trans ((le_abs_self _).trans (hb y))) t)
      (bounded_remainder hg hc hb t)
      (hn.mono fun z hz => mul_le_mul_of_nonneg_left (hu _) hz)
  rw [two_mul]
  exact ⟨add_nonneg (he true).1 (he false).1,add_le_add (he true).2 (he false).2⟩

private theorem weighted_sandwich {a : Marks} {i : Bool} {c d m δ : ℝ} {G α : ℝ → ℝ}
    {w z : C(EReal,ℝ)} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (hg : Integrable G) (hn : ∀ᵐ t, 0 ≤ G t) (hδ : 0 < δ) (hz : ∀ t, δ < z t)
    (hα : ∀ t, 0 < α t) (t : ℝ) :
    weight d c t * w t ≤ rowRecon a i c d m G α w z t ∧
    rowRecon a i c d m G α w z t ≤
      weight d c t * w t + α t * (2 * conv G (weightedPower c d m z) t) := by
  obtain ⟨hl,hr⟩ := window_marked a i hg hn (weighted_cont c d hm z)
    (fun x => Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (hδ.trans (hz x))) _)
    (weighted_norm hc hd hm z) t
  exact ⟨le_add_of_nonneg_right (mul_nonneg (hα _).le hl),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (hα _).le)⟩

private theorem reconstruct_window {a : Marks} {i : Bool} {c d m δ L : ℝ} {G α V : ℝ → ℝ}
    {w z : C(EReal,ℝ)} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (hg : Integrable G) (hn : ∀ᵐ t, 0 ≤ G t) (hδ : 0 < δ)
    (hw : ∀ t, δ < w t) (hz : ∀ t, δ < z t) (hα : ∀ t, 0 < α t)
    (hL : 0 < L) (hr : ∀ x y, α y ≤ L * α x)
    (hv : Decay V) (hl : ∀ t, weight c d t * z t ≤ V t)
    (he : ∀ t, rowRecon a i c d m G α w z t = α t * conv G (power m V) t) :
    WindowRatio (rowRecon a i c d m G α w z) := by
  obtain ⟨A,hA,h₁⟩ := weight_window hd hc hδ hw
  obtain ⟨B,hB,h₂⟩ := (weight_window hc hd hδ hz).power
    (fun t => mul_pos (Real.exp_pos _) (hδ.trans (hz _))) hm
  obtain ⟨M,hM⟩ := hv.2.2.1
  have vb (t : ℝ) : ‖power m V t‖ ≤ M^m := by
    rw [Real.norm_of_nonneg (show 0 ≤ power m V t from (Real.rpow_pos_of_pos (hv.1 t) _).le)]
    exact Real.rpow_le_rpow (hv.1 t).le ((le_abs_self _).trans (hM t)) hm.le
  have vc : Continuous (power m V) := hv.2.1.rpow_const (fun t => Or.inl (hv.1 t).ne')
  refine ⟨A + L*(2*B),by positivity,fun x y hy => ?_⟩
  have hconv : conv G (weightedPower c d m z) y ≤ B * conv G (power m V) x := by
    unfold conv
    rw [← integral_const_mul]
    refine integral_mono_ae (bounded_remainder hg (weighted_cont c d hm z)
      (weighted_norm hc hd hm z) y) ((bounded_remainder hg vc vb x).const_mul B) ?_
    filter_upwards [hn] with s hs
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left ((h₂ (x-s) (y-s) (by simpa using hy)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mul_pos (show 0 < weight c d (x-s) from Real.exp_pos _) (hδ.trans (hz _))).le
        (hl _) hm.le) hB.le)) hs
  have cn : 0 ≤ conv G (power m V) x := integral_nonneg_of_ae
    (hn.mono fun s hs => mul_nonneg hs (Real.rpow_pos_of_pos (hv.1 _) _).le)
  have h := weighted_sandwich (w := w) (a := a) (i := i) hc hd hm hg hn hδ hz hα
  refine (h y).2.trans ?_
  rw [add_mul]
  refine add_le_add ((h₁ x y hy).trans (mul_le_mul_of_nonneg_left (h x).1 hA.le)) ?_
  rw [he x]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv (by norm_num : (0:ℝ) ≤ 2))
    (hα y).le).trans ((mul_le_mul_of_nonneg_right (hr x y) (by positivity)).trans_eq (by ring))

/-- The positive full integral controls every translate of a marked integral.
This works for nonzero multipliers and does not use monotonicity. -/
theorem forward_window {p : Cylinder} {ω δ : ℝ} {v : Tangent} {a : Marks}
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G)) (hp : 0 < p.P) (hq : 0 < p.Q)
    (hδ : 0 < δ) (hz : ∀ t, δ < v.1.1 t ∧ δ < v.1.2 t)
    (he : forward a p v = T p v.2 (forward a p v)) :
    WindowRatio (forward a p v).1 ∧ WindowRatio (forward a p v).2 := by
  let α := fun t => exp (v.2 * ψ t)
  have hu (t) := (hz t).1
  have hw (t) := (hz t).2
  have ha (t) : 0 < α t := Real.exp_pos _
  have hr (x y : ℝ) : α y ≤ exp (2*|v.2|) * α x := by
    have hb (t : ℝ) : |v.2 * ψ t| ≤ |v.2| := by
      rw [abs_mul,abs_of_pos (ψ_bounds t).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (ψ_bounds t).2.1
    unfold α
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp (hb x)).1,(abs_le.mp (hb y)).2]
  have h₁ : (forward a p v).1 = rowRecon a true p.B p.A p.Q p.G α v.1.1 v.1.2 := rfl
  have h₂ : (forward a p v).2 =
      rowRecon a false p.A p.B p.P (rev p.G) (fun _ => 1) v.1.2 v.1.1 := by
    funext t
    simp only [rowRecon,← convRev_eq,one_mul]
    rfl
  obtain ⟨du,dw⟩ := forward_decay (v := v) a k j hp hq
    (fun t => ⟨hδ.trans (hu t),hδ.trans (hw t)⟩)
  constructor
  · rw [h₁]
    refine reconstruct_window k.rate j.rate hq k.integrable k.nonneg hδ hu hw ha
      (Real.exp_pos _) hr dw ?_ (fun t => congrFun (congrArg Prod.fst he) t)
    intro t
    rw [h₂]
    exact (weighted_sandwich j.rate k.rate hp j.integrable j.nonneg hδ hu (fun _ => one_pos) t).1
  · rw [h₂]
    refine reconstruct_window j.rate k.rate hp j.integrable j.nonneg hδ hw hu (fun _ => one_pos)
      one_pos (fun _ _ => by norm_num) du ?_ ?_
    · exact fun t => (weighted_sandwich k.rate j.rate hq k.integrable k.nonneg hδ hw ha t).1
    · intro t
      rw [← h₂,← convRev_eq,one_mul]
      exact congrFun (congrArg Prod.snd he) t

end Windows

section Spatial

variable {G f : ℝ → ℝ}

/-- On a short segment the maximum of the lag is controlled by its value at
the center. This yields a relative translation bound, with no differentiation
of a singular kernel at zero. -/
theorem separated_shift (hs : MovingPlanes.Separated G) (φ : ContDiffBump (0 : ℝ)) :
    let J := fun z => (1 - φ z) * G z
    ∃ L ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ z, 0 ≤ G z → ∀ y, dist y z ≤ r →
      |J y - J z| ≤ L * dist y z * G z := by
  intro J
  obtain ⟨C,hC,hg⟩ := hs (φ.rIn / 2) (half_pos φ.rIn_pos)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport
    (φ.contDiff (n := 1)) one_ne_zero
  let r := min (φ.rIn / 4) ((2*C+1)⁻¹)
  have hr : 0 < r := lt_min (by have := φ.rIn_pos; positivity) (by positivity)
  have hs' : C*r ≤ 1/2 := by
    have h : (2*C+1)*r ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 2*C+1)).mp
        (by rw [one_div]; exact min_le_right _ _)
    linarith
  refine ⟨2*C + D,by positivity,r,hr,fun z hz y hy => ?_⟩
  have h₁ : |(1-φ y) * (G y - G z)| ≤ 2*C * dist y z * G z := by
    by_cases h : y ∈ Metric.closedBall (0:ℝ) φ.rIn
    · rw [φ.one_of_mem_closedBall h,sub_self,zero_mul,abs_zero]
      positivity
    have hh : φ.rIn < dist y 0 := lt_of_not_ge (mt Metric.mem_closedBall.mpr h)
    let S := Metric.closedBall z r
    have hd (w : ℝ) (hw : w ∈ S) := hg w (by
      have h1 := dist_triangle y z w
      have h2 := dist_triangle y w 0
      rw [dist_comm z w] at h1
      rw [← Real.norm_eq_abs,← dist_zero_right]
      linarith [Metric.mem_closedBall.mp hw,show r ≤ φ.rIn/4 from min_le_left _ _])
    have h0 : z ∈ S := Metric.mem_closedBall_self hr.le
    obtain ⟨m,hmo,hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn ⟨z,h0⟩
      (show ContinuousOn G S from fun w hw => (hd w hw).1.continuousAt.continuousWithinAt)
    have hmn := hz.trans (hmax h0)
    have hm (w : ℝ) (hw : w ∈ S) : |G w - G z| ≤ C*G m * dist w z := by
      rw [Real.dist_eq,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hd s hs).1) (fun s hs =>
          (hd s hs).2.2.trans (mul_le_mul_of_nonneg_left (hmax hs) hC)) h0 hw
    have hmax' : G m ≤ 2 * G z := by
      have hbound := ((le_abs_self _).trans (hm m hmo)).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hmo) (mul_nonneg hC hmn))
      linarith [mul_le_mul_of_nonneg_right hs' hmn]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr φ.le_one)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ φ.nonneg)).trans
      ((hm y (Metric.mem_closedBall.mpr hy)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax' hC) dist_nonneg).trans_eq (by ring)))
  have h₂ : |(φ z - φ y) * G z| ≤ D * dist y z * G z := by
    rw [abs_mul,abs_of_nonneg hz,← Real.dist_eq,dist_comm (φ z)]
    exact mul_le_mul_of_nonneg_right (hD.dist_le_mul y z) hz
  rw [show J y - J z = (1-φ y)*(G y-G z) + (φ z-φ y)*G z by unfold J; ring,
    add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private theorem near_share {B L : ℝ} (hg : Integrable G) (hn : ∀ᵐ z, 0 < G z)
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (hw : WindowRatio f) (hL : 0 ≤ L) :
    ∃ φ : ContDiffBump (0 : ℝ), ∀ t,
      L * conv (fun z => φ z * G z) f t ≤ (1/2) * conv G f t := by
  obtain ⟨A,hA,hw⟩ := hw
  let b := Metric.ball (0:ℝ) 1
  let m := ∫ z in b, G z
  have nn : 0 ≤ᵐ[volume] G := hn.mono fun _ hz => hz.le
  have hm : 0 < m := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae nn) hg.integrableOn).mpr
    refine (Metric.measure_ball_pos volume (0:ℝ) one_pos).trans_le (measure_mono_ae ?_)
    exact hn.mono fun _ hz h => ⟨hz.ne',h⟩
  have ht : Tendsto (fun r : ℝ => volume (Metric.ball (0:ℝ) r)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.volume_ball]
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (2*r)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hs := (hg.tendsto_setIntegral_nhds_zero ht).mul_const (L*A*A)
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ 1 ∧
      (∫ z in Metric.ball (0:ℝ) r, G z) * (L*A*A) ≤ m/2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one),
      hs.eventually (Iic_mem_nhds (show 0 * (L*A*A) < m/2 by linarith))] with r h h' h''
    exact ⟨h,h',h''⟩
  obtain ⟨r,hr,hr₀,hr₁⟩ := ev.exists
  let φ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hφ : Integrable (fun z => φ z * G z) := hg.bdd_mul φ.continuous.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one)
  refine ⟨φ,fun t => ?_⟩
  have hi := bounded_remainder hg hf hb t
  have base : m * f t ≤ A * conv G f t := by
    have p : 0 ≤ᵐ[volume] (fun z => G z * f (t-z)) :=
      nn.mono fun _ hz => mul_nonneg hz (hp _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := b) hi p) hA.le)
    unfold m
    rw [← integral_mul_const,← integral_const_mul]
    refine integral_mono_ae (hg.integrableOn.mul_const _) (hi.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet b from measurableSet_ball),
      ae_restrict_of_ae nn] with z hz hg'
    have hdist : dist t (t-z) ≤ 1 := by
      rw [dist_eq_norm,sub_sub_cancel]
      simpa using (Metric.mem_ball.mp hz).le
    exact (mul_le_mul_of_nonneg_left (hw _ _ hdist) hg').trans_eq (by ring)
  have part : conv (fun z => φ z * G z) f t ≤
      (∫ z in Metric.ball (0:ℝ) r, G z) * (A * f t) := by
    rw [conv,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0:ℝ) r)
      (fun z hz => by rw [φ.zero_of_le_dist (le_of_not_gt (mt Metric.mem_ball.mpr hz)),
        zero_mul,zero_mul]),← integral_mul_const]
    refine integral_mono_ae (bounded_remainder hφ hf hb t).integrableOn
      (hg.integrableOn.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae nn] with z hz hg'
    have hdist : dist (t-z) t ≤ 1 := by
      rw [dist_comm,dist_eq_norm,sub_sub_cancel]
      simpa using (Metric.mem_ball.mp hz).le.trans hr₀
    exact mul_le_mul (mul_le_of_le_one_left hg' φ.le_one) (hw _ _ hdist) (hp _).le hg'
  apply le_of_mul_le_mul_left _ hA
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part hL) hA.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr₁ (hp t).le,base]

/-- Translation cost of the entire lag. Its small central part costs an
arbitrarily small prescribed fraction of the incoming relative deficit. -/
theorem lag_cost {B L : ℝ} (hg : Integrable G) (hn : ∀ᵐ z, 0 < G z)
    (hs : MovingPlanes.Separated G) (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hb : ∀ t, ‖f t‖ ≤ B) (hw : WindowRatio f) (hL : 0 < L) :
    ∃ C ≥ (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r, 0 ≤ r → r ≤ r₀ → ∀ d, 0 ≤ d →
      MovingPlanes.Modulus f r d →
        MovingPlanes.Modulus (conv G f) r (C*r + d/(2*L)) := by
  obtain ⟨φ,hφ⟩ := near_share hg hn hf hp hb hw hL.le
  let K := fun z => φ z * G z
  let J := fun z => (1-φ z)*G z
  obtain ⟨C,hC,r₀,hr₀,hJ⟩ := separated_shift hs φ
  have ki : Integrable K := hg.bdd_mul φ.continuous.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one)
  have ji : Integrable J := hg.bdd_mul (continuous_const.sub φ.continuous).aestronglyMeasurable
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr φ.le_one)]
      exact sub_le_self _ φ.nonneg)
  have eq (t) : conv G f t = conv K f t + conv J f t := by
    unfold conv
    rw [← integral_add (bounded_remainder ki hf hb t) (bounded_remainder ji hf hb t)]
    exact integral_congr_ae (ae_of_all _ (fun z => by dsimp [K,J]; ring))
  refine ⟨C,hC,r₀,hr₀,fun r _ hr d hd hm x y hxy => ?_⟩
  have hnear : conv K f x - conv K f y ≤ d/(2*L) * conv G f x := by
    have hk : conv K f x ≤ (1/2) * conv G f x / L := by
      rw [le_div_iff₀ hL,mul_comm]
      exact hφ x
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hk hd).trans_eq
      (show d * (1/2 * conv G f x / L) = d/(2*L) * conv G f x by ring))
    have h1 := bounded_remainder ki hf hb x
    have h2 := bounded_remainder ki hf hb y
    unfold conv
    rw [← integral_sub h1 h2,← integral_const_mul]
    refine integral_mono_ae (h1.sub h2) (h1.const_mul _) ?_
    filter_upwards [hn] with z hz
    simp only [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (hm (x-z) (y-z) (by simpa using hxy))
      (show 0 ≤ K z from mul_nonneg φ.nonneg hz.le)).trans_eq (by ring)
  have hfar : conv J f x - conv J f y ≤ C*r * conv G f x := by
    let H := fun z => J (z + (y-x))
    have hi : Integrable H := by
      simpa only [H,Function.comp_def,sub_neg_eq_add,add_comm] using! (ji.comp_sub_left (y-x)).comp_neg
    have hEq : conv J f y = conv H f x := by
      rw [conv,← integral_add_right_eq_self (fun z => J z * f (y-z)) (y-x)]
      exact integral_congr_ae (ae_of_all _ (fun z => by
        dsimp only [H]; rw [show y-(z+(y-x)) = x-z by ring]))
    have h1 := bounded_remainder ji hf hb x
    have h2 := bounded_remainder hi hf hb x
    rw [hEq,conv,conv,conv,← integral_sub h1 h2,← integral_const_mul]
    refine integral_mono_ae (h1.sub h2) ((bounded_remainder hg hf hb x).const_mul _) ?_
    filter_upwards [hn] with z hz
    have hh : dist (z+(y-x)) z ≤ r := by simpa [Real.dist_eq,abs_sub_comm] using hxy
    have hj : J z - H z ≤ C*r*G z := by
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact (hJ z hz.le _ (hh.trans hr)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) hz.le)
    simp only [← sub_mul]
    exact (mul_le_mul_of_nonneg_right hj (hp _).le).trans_eq (by ring)
  linarith only [hnear,hfar,eq x,eq y]

/-- The first-row multiplier costs only an additive multiple of the shift
in relative deficit. Including the outgoing power still allows a factor 1/2. -/
theorem powered_cost {m B ξ : ℝ} {u : ℝ → ℝ}
    (hg : Integrable G) (hn : ∀ᵐ z, 0 < G z) (hs : MovingPlanes.Separated G)
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B) (hw : WindowRatio f)
    (hu : ∀ t, 0 < u t) (hm : 0 < m) (he : ∀ t, u t = exp (ξ * ψ t) * conv G f t) :
    ∃ C ≥ (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r, 0 ≤ r → r ≤ r₀ → ∀ d, 0 ≤ d →
      MovingPlanes.Modulus f r d → MovingPlanes.Modulus (power m u) r (C*r + d/2) := by
  let L := max 1 m
  have hL : 0 < L := lt_max_of_lt_left one_pos
  obtain ⟨C,hC,r₀,hr₀,hl⟩ := lag_cost hg hn hs hf hp hb hw hL
  refine ⟨L * (C+2*|ξ|),by positivity,r₀,hr₀,fun r hr hr' d hd hv x y hxy => ?_⟩
  let a := fun t => exp (ξ * ψ t)
  let b := conv G f
  have ha (t) : 0 < a t := Real.exp_pos _
  have pb (t) : 0 < b t := pos_of_mul_pos_right ((hu t).trans_eq (he t)) (ha t).le
  have hc : a x - a y ≤ 2*|ξ| * r * a x := by
    have h1 : |ψ x - ψ y| ≤ 2*r := by
      have e := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (ψ_deriv z).differentiableAt) (C := 2) (fun z _ => by
          rw [(ψ_deriv z).deriv,Real.norm_of_nonneg (ψ_bounds z).2.2.1.le]
          exact (ψ_bounds z).2.2.2) (mem_univ y) (mem_univ x)
      rw [← dist_eq_norm x y] at e
      exact e.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
    have h2 : ξ*ψ x - ξ*ψ y ≤ 2*|ξ| * r := by
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (ξ*ψ y - ξ*ψ x)) (ha x).le
    rw [show exp (ξ*ψ y - ξ*ψ x) * a x = a y by
      unfold a; rw [← Real.exp_add,sub_add_cancel]] at h3
    linarith only [h3,mul_le_mul_of_nonneg_right h2 (ha x).le]
  let A := C*r + d/(2*L)
  have hA : 0 ≤ A := by unfold A; positivity
  have H : u x - u y ≤ (2*|ξ| * r+A)*u x := by
    have hl' : b x - b y ≤ A*b x := hl r hr hr' d hd hv x y hxy
    have ex : u x = a x*b x := he _
    have ey : u y = a y*b y := he _
    rcases le_total (a x) (a y) with h|h
    · have hh : 0 ≤ 2*|ξ| * r*(a x*b x) :=
        mul_nonneg (by positivity) (mul_pos (ha _) (pb _)).le
      rw [ex,ey]
      linarith only [mul_le_mul_of_nonneg_right h (pb y).le,
        mul_le_mul_of_nonneg_right hl' (ha x).le,hh]
    · rw [ex,ey]
      linarith only [mul_le_mul_of_nonneg_right hc (pb x).le,
        mul_le_mul_of_nonneg_right hl' (ha y).le,
        mul_le_mul_of_nonneg_right h (mul_nonneg hA (pb x).le)]
  have heq : max (1-u y/u x) 0 ≤ 2*|ξ| * r + A := by
    refine max_le ?_ (by positivity)
    rw [sub_le_comm,le_div_iff₀ (hu x)]
    linarith
  have he' := (le_max_left _ _).trans (MovingPlanes.relative_power (div_pos (hu y) (hu x)).le hm)
  rw [Real.div_rpow (hu y).le (hu x).le] at he'
  have hpow : 1 - u y ^ m / u x ^ m ≤ L * (2*|ξ| * r+A) :=
    he'.trans (mul_le_mul_of_nonneg_left heq hL.le)
  have hform : L * (2*|ξ| * r+A) = L*(C+2*|ξ|)*r + d/2 := by
    unfold A
    field_simp
    ring
  rw [hform,sub_le_comm,le_div_iff₀ (Real.rpow_pos_of_pos (hu x) _)] at hpow
  unfold power
  linarith

def SourceBounds (f : ℝ → ℝ) : Prop :=
  (∃ L, LipschitzWith L f) ∧ LogBound f

private theorem source_control {A R B : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hp : ∀ t, 0 < f t) (hb : ∀ t, ‖f t‖ ≤ B)
    (hw : WindowRatio f)
    (h : ∀ r, 0 ≤ r → r ≤ R → MovingPlanes.Modulus f r (A*r)) : SourceBounds f := by
  obtain ⟨M,hM,hw⟩ := hw
  have hB := (hp 0).trans_le ((le_abs_self _).trans (hb _))
  have bd (x y : ℝ) (hy : dist x y ≤ min R 1) :
      |f y - f x| ≤ (A*(1+M)*f x) * dist y x := by
    obtain ⟨hr,h₁⟩ := le_min_iff.mp hy
    have hl := h _ dist_nonneg hr x y le_rfl
    have hu := h _ dist_nonneg hr y x (dist_comm _ _).le
    rw [dist_comm y x]
    have eq := mul_le_mul_of_nonneg_left (hw x y (by rwa [dist_comm]))
      (mul_nonneg hA (dist_nonneg (x := x) (y := y)))
    rw [abs_le]
    constructor
    · linarith only [hl,mul_nonneg (mul_nonneg (mul_nonneg hA hM.le) (hp x).le)
        (dist_nonneg (x := x) (y := y))]
    · linarith only [hu,eq,mul_nonneg (mul_nonneg hA (hp x).le)
        (dist_nonneg (x := x) (y := y))]
  have hr : 0 < min R 1 := lt_min hR one_pos
  refine ⟨⟨(max (A*(1+M)*B) (2*B/min R 1)).toNNReal,?_⟩,
    ⟨A*(1+M),by positivity,fun x => ?_⟩⟩
  · apply LipschitzWith.of_dist_le_mul
    intro y x
    rw [Real.coe_toNNReal _ (by positivity)]
    rcases le_total (dist x y) (min R 1) with hy|hy
    · rw [Real.dist_eq (f y)]
      exact (bd x y hy).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x)) (by positivity)).trans
          (le_max_left _ _)) dist_nonneg)
    · rw [dist_comm x y] at hy
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*B/min R 1))
      rw [div_mul_cancel₀ _ hr.ne',dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb y) (hb x))
  · rw [← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (by have := hp x; positivity)
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    rw [← dist_eq_norm y x]
    exact bd x y ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hy))

private theorem coupled_sources {u w H : ℝ → ℝ} {p q ξ : ℝ}
    (hu : Decay u) (hw : Decay w) (h₁ : WindowRatio u) (h₂ : WindowRatio w)
    (hp : 0 < p) (hq : 0 < q)
    (hg : Integrable G) (hgn : ∀ᵐ z, 0 < G z) (hgs : MovingPlanes.Separated G)
    (hj : Integrable H) (hjn : ∀ᵐ z, 0 < H z) (hjs : MovingPlanes.Separated H)
    (he : ∀ t, u t = exp (ξ*ψ t) * conv G (power q w) t)
    (he' : w = conv H (power p u)) :
    SourceBounds (power p u) ∧ SourceBounds (power q w) := by
  have facts {v : ℝ → ℝ} {m : ℝ} (hv : Decay v) (hm : 0 < m) :
      Continuous (power m v) ∧ (∀ t, 0 < power m v t) ∧ ∃ B, ∀ t, ‖power m v t‖ ≤ B := by
    obtain ⟨B,hB⟩ := hv.2.2.1
    have h (t) : 0 < power m v t := Real.rpow_pos_of_pos (hv.1 _) _
    refine ⟨hv.2.1.rpow_const (fun t => Or.inl (hv.1 t).ne'),h,B^m,fun t => ?_⟩
    rw [Real.norm_of_nonneg (h t).le]
    exact Real.rpow_le_rpow (hv.1 t).le ((le_abs_self _).trans (hB t)) hm.le
  obtain ⟨uc,up,_,ub⟩ := facts hu hp
  obtain ⟨wc,wp,_,wb⟩ := facts hw hq
  have uw := h₁.power hu.1 hp
  have ww := h₂.power hw.1 hq
  obtain ⟨A,hA,a,ha,hl⟩ := powered_cost hg hgn hgs wc wp wb ww hu.1 hp he
  obtain ⟨B,hB,b,hb,hr⟩ := powered_cost (ξ := 0) hj hjn hjs uc up ub uw hw.1 hq
    (fun t => by simp only [zero_mul,Real.exp_zero,one_mul]; exact congrFun he' t)
  let L := A+B
  have hL : 0 ≤ L := add_nonneg hA hB
  have bound (r) (hn : 0 ≤ r) (hs : r ≤ min a b) :
      MovingPlanes.Modulus (power p u) r (2*L*r) ∧
      MovingPlanes.Modulus (power q w) r (2*L*r) := by
    let D := {d : ℝ | 0 ≤ d ∧ MovingPlanes.Modulus (power p u) r d ∧
      MovingPlanes.Modulus (power q w) r d}
    have hD : D.Nonempty := ⟨1,zero_le_one,
      fun x y _ => by simpa using sub_le_self (power p u x) (up y).le,
      fun x y _ => by simpa using sub_le_self (power q w x) (wp y).le⟩
    let d := sInf D
    have hd : 0 ≤ d := le_csInf hD (fun _ h => h.1)
    have hmem : d ∈ D := by
      refine ⟨hd,fun x y hy => ?_,fun x y hy => ?_⟩
      · rw [← div_le_iff₀ (up x)]
        exact le_csInf hD fun _ h => (div_le_iff₀ (up x)).mpr (h.2.1 x y hy)
      · rw [← div_le_iff₀ (wp x)]
        exact le_csInf hD fun _ h => (div_le_iff₀ (wp x)).mpr (h.2.2 x y hy)
    have h' : L*r+d/2 ∈ D := by
      refine ⟨by positivity,fun x y hy => ?_,fun x y hy => ?_⟩
      · exact (hl _ hn (le_min_iff.mp hs).1 d hd hmem.2.2 x y hy).trans
          (mul_le_mul_of_nonneg_right (by unfold L; nlinarith) (up _).le)
      · exact (hr _ hn (le_min_iff.mp hs).2 d hd hmem.2.1 x y hy).trans
          (mul_le_mul_of_nonneg_right (by unfold L; nlinarith) (wp _).le)
    have hle : d ≤ L*r+d/2 := csInf_le (show BddBelow D from ⟨0,fun _ h => h.1⟩) h'
    have hfin : d ≤ 2*L*r := by linarith
    exact ⟨fun x y hy => (hmem.2.1 x y hy).trans (mul_le_mul_of_nonneg_right hfin (up _).le),
      fun x y hy => (hmem.2.2 x y hy).trans (mul_le_mul_of_nonneg_right hfin (wp _).le)⟩
  exact ⟨source_control (A := 2*L) (by positivity) (lt_min ha hb) up ub uw
    (fun r hn hs => (bound r hn hs).1),
    source_control (A := 2*L) (by positivity) (lt_min ha hb) wp wb ww
    (fun r hn hs => (bound r hn hs).2)⟩

private theorem source_differentiation {m : ℝ} (hg : Integrable G)
    (hf : Decay f) (hm : 0 < m) (hb : SourceBounds (power m f)) :
    Differentiable ℝ (conv G (power m f)) := by
  obtain ⟨B,hB⟩ := hf.2.2.1
  have hi : MemLp (power m f) ⊤ volume := by
    refine memLp_top_of_bound (hf.2.2.2 m hm).1 (B^m) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ power m f t from (Real.rpow_pos_of_pos (hf.1 t) _).le)]
    exact Real.rpow_le_rpow (hf.1 t).le ((le_abs_self _).trans (hB t)) hm.le
  obtain ⟨_,hl⟩ := hb.1
  have he : conv G (power m f) = MovingPlanes.lag G (power m f) := by
    funext t
    rw [conv,MovingPlanes.lag,← integral_sub_left_eq_self
      (fun z => G z * power m f (t-z)) volume t]
    simp only [sub_sub_cancel]
  rw [he]
  exact (MovingPlanes.lag_C1 hg hi hl).1.differentiable one_ne_zero

private theorem LogBound.unpower {m : ℝ} (hf : ∀ t, 0 < f t)
    (hm : 0 < m) (hd : Differentiable ℝ f) (hb : LogBound (power m f)) : LogBound f := by
  obtain ⟨L,hL,hb⟩ := hb
  refine ⟨L/m,by positivity,fun t => ?_⟩
  have e : deriv (power m f) t = deriv f t * m * f t ^ (m-1) :=
    ((hd t).hasDerivAt.rpow_const (Or.inl (hf t).ne')).deriv
  have h := hb t
  rw [e,abs_mul,abs_mul,abs_of_pos hm,abs_of_pos (Real.rpow_pos_of_pos (hf t) _),power] at h
  apply le_of_mul_le_mul_right _ (mul_pos hm (Real.rpow_pos_of_pos (hf t) (m-1)))
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [Real.rpow_sub_one (hf t).ne']
  field_simp [(hf t).ne']

/-- Regularity at *multiplied* roots. No bound on the multiplier and no
differentiability of the weighted coordinates as functions of t is required. -/
theorem multiplied_regular {p : Cylinder} {ω δ : ℝ} {v : Tangent} {a : Marks}
    (k : Kernel p.B ω p.G) (j : Kernel p.A ω (rev p.G)) (hp : 0 < p.P) (hq : 0 < p.Q)
    (sg : MovingPlanes.Separated p.G) (sj : MovingPlanes.Separated (rev p.G))
    (hδ : 0 < δ) (hz : ∀ t, δ < v.1.1 t ∧ δ < v.1.2 t)
    (he : forward a p v = T p v.2 (forward a p v)) :
    let F := forward a p v
    Regular p.P F.1 ∧ Regular p.Q F.2 ∧ LogBound F.1 ∧ LogBound F.2 := by
  intro F
  obtain ⟨hu,hw⟩ := forward_window k j hp hq hδ hz he
  obtain ⟨du,dw⟩ := forward_decay (v := v) a k j hp hq
    (fun t => ⟨hδ.trans (hz t).1,hδ.trans (hz t).2⟩)
  have h₁ : F.1 = fun t => exp (v.2*ψ t) * conv p.G (power p.Q F.2) t :=
    congrArg Prod.fst he
  have h₂ : F.2 = conv (rev p.G) (power p.P F.1) := by
    rw [← convRev_eq]
    exact congrArg Prod.snd he
  have hrev : Kernel p.B ω (rev (rev p.G)) := by
    rw [show rev (rev p.G) = p.G by funext z; simp [rev]]
    exact k
  obtain ⟨b₁,b₂⟩ := coupled_sources du dw hu hw hp hq k.integrable (k.pos_ae j) sg
    j.integrable (j.pos_ae hrev) sj (congrFun h₁) h₂
  have dc : Differentiable ℝ F.1 := by
    rw [h₁]
    exact (fun t => (((ψ_deriv t).const_mul v.2).exp.differentiableAt).mul
      (source_differentiation k.integrable dw hq b₂ t))
  have dd : Differentiable ℝ F.2 := by
    rw [h₂]
    exact source_differentiation j.integrable du hp b₁
  have bu := LogBound.unpower du.1 hp dc b₁.2
  have bw := LogBound.unpower dw.1 hq dd b₂.2
  exact ⟨du.regular_of_log hp dc bu,dw.regular_of_log hq dd bw,bu,bw⟩

end Spatial

/-- Off-diagonal agreement is enough for both separated estimates. -/
theorem spherical_separated {n : ℕ} {e : Global.Space n} {l : ℝ} {p : Cylinder}
    (he : ‖e‖ = 1) (hl : 0 < l) (ha : 0 < p.A) (hb : 0 < p.B)
    (hG : ∀ z, z ≠ 0 → p.G z = MovingPlanes.sphericalLag l p.A p.B e z) :
    MovingPlanes.Separated p.G ∧ MovingPlanes.Separated (rev p.G) := by
  have aux {K J : ℝ → ℝ} (h : MovingPlanes.Separated K)
      (heq : ∀ z, z ≠ 0 → J z = K z) : MovingPlanes.Separated J := by
    intro r hr
    obtain ⟨C,hC,h⟩ := h r hr
    refine ⟨C,hC,fun z hz => ?_⟩
    have hne := abs_pos.mp (hr.trans_le hz)
    have he' : J =ᶠ[𝓝 z] K := by
      filter_upwards [compl_singleton_mem_nhds hne] with t ht
      exact heq _ ht
    rw [he'.deriv_eq,heq _ hne]
    exact ⟨(h z hz).1.congr_of_eventuallyEq he',(h z hz).2⟩
  refine ⟨aux (MovingPlanes.sphericalLag_separated he hl ha.le hb.le) hG,
    aux (MovingPlanes.sphericalLag_separated he hl hb.le ha.le) ?_⟩
  intro z hz
  rw [rev,hG _ (neg_ne_zero.mpr hz),MovingPlanes.sphericalLag,MovingPlanes.sphericalLag,
    abs_neg,neg_neg]
  congr 2
  ring

/-- A positive reconstructed zero of the normalized residual solves the
original centered system. In particular, no a priori regularity of a
multiplied solution is needed to eliminate the multiplier. -/
theorem positive_root {H : Type*} {a : Marks} {C : H → Cylinder} {r : H}
    {ω δ : ℝ} {v : Tangent} (k : Kernel (C r).B ω (C r).G)
    (j : Kernel (C r).A ω (rev (C r).G)) (hp : 0 < (C r).P) (hq : 0 < (C r).Q)
    (sg : MovingPlanes.Separated (C r).G) (sj : MovingPlanes.Separated (rev (C r).G))
    (hδ : 0 < δ) (hz : ∀ t, δ < v.1.1 t ∧ δ < v.1.2 t)
    (hr : residual a C (r,v) = 0) :
    let F := forward a (C r) v
    v.2 = 0 ∧ physicalSolution (C r) F ∧ Regular (C r).P F.1 ∧ Regular (C r).Q F.2 ∧
      LogBound F.1 ∧ LogBound F.2 := by
  obtain ⟨du,_⟩ := forward_decay (v := v) a k j hp hq
    (fun t => ⟨hδ.trans (hz t).1,hδ.trans (hz t).2⟩)
  obtain ⟨hu,hv,bu,bv⟩ := multiplied_regular k j hp hq sg sj hδ hz
    (root_fixed hr (du.1 0))
  obtain ⟨hξ,hc⟩ := root_centered hr hp hq k.integrable hu hv
  exact ⟨hξ,physical_of_regular hp hq hu hv hc,hu,hv,bu,bv⟩

section Physical

variable {I Z H : Type*} [TopologicalSpace I] [TopologicalSpace Z] [Nonempty Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {sol : I → Set Z} {s : I} {x : Z}

def roots (a : Marks) (C : H → Cylinder) (path : I → H) (i : I) : Set Tangent :=
  {v | residual a C (path i,v) = 0}

def encode (a : Marks) (d : I → Cylinder) (raw : Z → Raw) (q : I × Z) :=
  inverseCoord a (d q.1) (raw q.2)

def decode (a : Marks) (d : I → Cylinder) (raw : Z → Raw) (q : I × Tangent) :=
  Function.invFun raw (forward a (d q.1) q.2)

/-- The local analytic inputs are stated on the explicit residual, before
solving the bordered system. No continuity of the change of coordinates
is assumed in either direction. Spatial regularity is proved at the zero sets. -/
structure LocalData (sol : I → Set Z) (s : I) (x : Z) (D : Global.RadialData)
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
  law : RadialLaw D (C (path s)) (raw x)

omit [Nonempty Z] in
theorem LocalData.pull [FirstCountableTopology I] [FirstCountableTopology Z]
    {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks} {D : Global.RadialData}
    (h : LocalData sol s x D C path raw a) (hx : x ∈ sol s) (ha : a = frozen (C (path s))) :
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
theorem LocalData.tails {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks}
    {D : Global.RadialData} (h : LocalData sol s x D C path raw a)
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
theorem LocalData.push [FirstCountableTopology I] {C : H → Cylinder} {path : I → H}
    {raw : Z → Raw} {a : Marks} {D : Global.RadialData}
    (h : LocalData sol s x D C path raw a) (hx : x ∈ sol s) (ha : Compatible a (C (path s)))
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
def chart [FirstCountableTopology I] [FirstCountableTopology Z] {C : H → Cylinder} {path : I → H} {raw : Z → Raw} {a : Marks}
    {D : Global.RadialData} (h : LocalData sol s x D C path raw a)
    (hx : x ∈ sol s) (ha : a = frozen (C (path s))) (hpq : 1 < (C (path s)).P * (C (path s)).Q)
    (hm : (C (path s)).P * (C (path s)).Q * D.second = 1) :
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
    obtain ⟨d,hd,he⟩ := h.law.scale kg kh hp hq hu hw bu bw hc.1
    obtain ⟨scores,obs⟩ := physical_scores (a := a) (C := C) (r := path s) kg kh hp hq hδ hb
      (residual_smooth h.row₁ h.row₂ h.phase).differentiableAt_one hroot base.2 hu hw h.law d hd he
    exact linearization_invertible h.row₁ h.row₂ h.phase scores
      hp hpq hm hu obs (congrArg Prod.fst base.2)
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

/-- The type of the actual Path.halfLine field. The strict third gap is
redundant here by RadialData.morse_gap. The input may use it to obtain the
local estimates, and the marks are fixed once at each base point. -/
def halfLine [FirstCountableTopology Z] (sol : Global.Segment → Set Z) (pq : Global.Segment → ℝ)
    (radial : Global.Segment → Z → Global.RadialData)
    (C : H → Cylinder) (path : Global.Segment → H) (raw : Z → Raw)
    (hpq : ∀ s, 1 < pq s) (he : ∀ s, pq s = (C (path s)).P * (C (path s)).Q)
    (data : ∀ s, ∀ x ∈ sol s, pq s * (radial s x).second = 1 →
      pq s * (radial s x).third < 1 →
      LocalData sol s x (radial s x) C path raw (frozen (C (path s)))) :
    ∀ s, ∀ x ∈ sol s, pq s * (radial s x).second = 1 →
      pq s * (radial s x).third < 1 → Secant.Chart sol s x :=
  fun s x hx hm hg => chart (data s x hx hm hg) hx rfl
    (by rw [← he s]; exact hpq s) (by rw [← he s]; exact hm)

end Physical

/-! ## The physical half-line field on the canonical spherical path -/

section SphericalChart

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The remaining local derivative estimates, all for explicitly specified
scalar functions. The first two are required only for finite output points,
with continuous extensions of their derivatives in dual norm. -/
structure ChartEstimates (C : H → Cylinder) (r : H) (U : Raw) where
  first : Rows (fun y => (normalized (frozen (C r)) C y).1)
    (r,inverseCoord (frozen (C r)) (C r) U)
  second : Rows (fun y => (normalized (frozen (C r)) C y).2)
    (r,inverseCoord (frozen (C r)) (C r) U)
  phase : DominatedPhase (phaseIntegrand (frozen (C r)) C)
    (r,inverseCoord (frozen (C r)) (C r) U)

def fiber (p : Cylinder) : Set Fields := {x | physicalSolution p (fields x)}

private def halfLine_of_kernels [CompleteSpace H] {n : ℕ} {e : Global.Space n}
    (C : H → Cylinder) (path : Global.Segment → H) (l : Global.Segment → ℝ)
    (radial : Global.Segment → Fields → Global.RadialData)
    (he : ‖e‖ = 1) (hp : Continuous path)
    (hA : ∀ i, 0 < (C (path i)).A) (hB : ∀ i, 0 < (C (path i)).B)
    (hr : ∀ i, 0 < (C (path i)).P ∧ 0 < (C (path i)).Q ∧
      1 < (C (path i)).P * (C (path i)).Q)
    (hl : ∀ i, 0 < l i)
    (hG : ∀ i z, z ≠ 0 → (C (path i)).G z =
      MovingPlanes.sphericalLag (l i) (C (path i)).A (C (path i)).B e z)
    (hk : ∀ i, PathKernels (C ∘ path) i)
    (hlaw : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Nonempty (RadialLaw (radial i x) (C (path i)) (fields x)))
    (hest : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      ChartEstimates C (path i) (fields x)) :
    ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Secant.Chart (fun j => fiber (C (path j))) i x := by
  refine halfLine _ (fun i => (C (path i)).P * (C (path i)).Q) radial C path fields
    (fun i => (hr i).2.2) (fun _ => rfl) ?_
  intro i x hx h₂ h₃
  let est := hest i x hx h₂ h₃
  exact ⟨fields_space,fun _ _ => Iff.rfl,hp.continuousAt,hk i,
    fun j => spherical_separated he (hl j) (hA j) (hB j) (hG j),
    est.first,est.second,est.phase,Classical.choice (hlaw i x hx h₂ h₃)⟩

/-- Specialization to a segment of Haar kernels. The path requires one
physical solution at each parameter (for instance by attainment and Euler).
The law records the realization of D, with exactly the two probability
densities and off-diagonal formula. The remaining analytic input is
ChartEstimates. -/
def spherical_halfLine [CompleteSpace H] {n : ℕ} {e : Global.Space n}
    (C : H → Cylinder) (path : Global.Segment → H) (l : Global.Segment → ℝ)
    (radial : Global.Segment → Fields → Global.RadialData)
    (he : ‖e‖ = 1) (hp : Continuous path)
    (hA : ∀ i, 0 < (C (path i)).A) (hB : ∀ i, 0 < (C (path i)).B)
    (hr : ∀ i, 0 < (C (path i)).P ∧ 0 < (C (path i)).Q ∧
      1 < (C (path i)).P * (C (path i)).Q)
    (ha : Continuous (fun i => (C (path i)).A)) (hb : Continuous (fun i => (C (path i)).B))
    (hP : Continuous (fun i => (C (path i)).P)) (hQ : Continuous (fun i => (C (path i)).Q))
    (hl : ∀ i, 0 < l i) (hc : Continuous l)
    (hG : ∀ i z, z ≠ 0 → (C (path i)).G z =
      MovingPlanes.sphericalLag (l i) (C (path i)).A (C (path i)).B e z)
    (hsol : ∀ i, (fiber (C (path i))).Nonempty)
    (hlaw : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Nonempty (RadialLaw (radial i x) (C (path i)) (fields x)))
    (hest : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      ChartEstimates C (path i) (fields x)) :
    ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Secant.Chart (fun j => fiber (C (path j))) i x := by
  refine halfLine_of_kernels C path l radial he hp hA hB hr hl hG ?_ hlaw hest
  intro i
  exact spherical_path_of_solutions (p := C ∘ path) i hA hB hr ha.continuousAt
    hb.continuousAt hP.continuousAt hQ.continuousAt hl hc he hG
    (fun j => (hsol j).elim (fun z hz => ⟨fields z,hz⟩))

end SphericalChart

/-! ## Locally uniform sharp comparison, including a moving resonance -/

section UniformEnds

variable {I : Type*} [TopologicalSpace I] {s : I}
  {c d ℓ m : I → ℝ} {G H F V : I → ℝ → ℝ} {ω : ℝ}

private theorem fast_ray [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω)
    (he : c s < ℓ s * d s) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ i in 𝓝 s, ∀ x ≥ 0, a ≤ tilt (c i) (F i) x ∧ tilt (c i) (F i) x ≤ B := by
  obtain ⟨hp,hq,hpq⟩ := h.rates s
  have v := outward (h.out.kernels s) (h.back.kernels s) (h.left s) (h.right s)
    hp hq hpq he (h.first s) (h.second s)
  obtain ⟨a,ha,B,hB,hl,hu⟩ := (h.left s).tilt_bounds (h.out.kernels s).rate v.positive v.fast
  refine ⟨a/2,half_pos ha,B+1,by positivity,?_⟩
  by_contra! hn
  obtain ⟨u,ht,hbad⟩ := exists_seq_forall_of_frequently hn
  choose x hx hb using hbad
  obtain ⟨q,φ,hφ,hxφ⟩ := CompactSpace.tendsto_subseq (fun n => (x n : EReal))
  have hlim : Tendsto (fun n =>
      tilt (c (u (φ n))) (F (u (φ n))) (x (φ n)) - tilt (c s) (F s) (x (φ n))) atTop (𝓝 0) := by
    have h₁ := ht.comp hφ.tendsto_atTop
    induction q using EReal.rec with
    | bot =>
      have hy := EReal.tendsto_coe_nhds_bot_iff.mp hxφ
      obtain ⟨n,hn⟩ := (hy.eventually (eventually_lt_atBot (0:ℝ))).exists
      exact ((hx _).not_gt hn).elim
    | coe t =>
      have hy : Tendsto (x ∘ φ) atTop (𝓝 t) := by
        simpa [Function.comp_def] using (EReal.tendsto_toReal
          (EReal.coe_ne_top t) (EReal.coe_ne_bot t)).comp hxφ
      have hf := (tendstoUniformly_iff_seq_tendstoUniformly.mp h.left_lim _ h₁).tendsto_comp
        (h.left s).cont.continuousAt hy
      have hu' := (Real.continuous_exp.continuousAt.tendsto.comp
        ((h.out.rate.tendsto.comp h₁).mul hy)).mul hf
      have hf' : Continuous (tilt (c s) (F s)) :=
        (show Continuous (fun x => exp (c s*x)) by fun_prop).mul (h.left s).cont
      simpa only [sub_self,Function.comp_def,tilt] using hu'.sub (hf'.continuousAt.tendsto.comp hy)
    | top =>
      have hy : Tendsto (x ∘ φ) atTop atTop := EReal.tendsto_coe_nhds_top_iff.mp hxφ
      have hh := uniform_reduced (a := fun _ => none) (i := true) h (fun _ => he) h₁ hy
      have ht' : Tendsto (fun n => tilt (c (u (φ n))) (F (u (φ n))) (x (φ n))) atTop
          (𝓝 (ω * ∫ t, tilt (c s) (power (ℓ s) (V s)) t)) := by
        have hred (K g : ℝ → ℝ) : reduced (fun _ => none) true K g = conv K g := by
          funext t
          simp [reduced,χ]
        have hrem : remSource (fun _ => none) true (ℓ s) (V s) = power (ℓ s) (V s) := by
          funext t
          simp [remSource,χ,power]
        simpa only [Function.comp_def,h.first,hred,hrem] using hh
      simpa only [sub_self,Function.comp_def] using ht'.sub (v.fast.comp hy)
  obtain ⟨n,hn⟩ := (hlim.eventually
    (Ioo_mem_nhds (show -(a/2) < 0 by linarith) zero_lt_one)).exists
  have h₁ := hb (φ n) (by linarith [hl _ (hx (φ n)),hn.1])
  linarith [hu (x (φ n)),hn.2]

private theorem past_mass [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω) :
    let M := fun i => ∫ t in Iic 0, tilt (d i) (power (m i) (F i)) t
    0 < M s ∧ ContinuousAt M s := by
  intro M
  have hp (i : I) (t : ℝ) : 0 < tilt (d i) (power (m i) (F i)) t :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ((h.left i).pos t) _)
  have hd := (h.back.kernels s).rate
  have hi (i : I) := (h.left i).past (h.back.kernels i).rate (h.rates i).2.1 0
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (hp s t).le) (hi s)).mpr
    rw [Set.inter_eq_self_of_subset_right (show Iic 0 ⊆
      Function.support (tilt (d s) (power (m s) (F s))) from fun t _ => (hp s t).ne'),
      Real.volume_Iic]
    exact ENNReal.zero_lt_top
  obtain ⟨B,hB,hb⟩ := input_bound h.swap
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Iic (0:ℝ)))
    (F := fun i => tilt (d i) (power (m i) (F i))) (bound := fun t => exp (d s/2*t)*B)
    (Eventually.of_forall fun i => (hi i).1) ?_
    ((integrableOn_exp_mul_Iic (half_pos hd) 0).mul_const B) ?_
  · filter_upwards [hb,h.back.rate.eventually (lt_mem_nhds (half_lt_self hd))] with i h₁ h₂
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_of_nonneg (hp i t).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h₂.le ht)) (h₁ t)
      (Real.rpow_pos_of_pos ((h.left i).pos t) _).le (Real.exp_pos _).le
  · exact ae_of_all _ fun t => (Real.continuous_exp.continuousAt.tendsto.comp
      (h.back.rate.tendsto.mul_const t)).mul
        ((h.left_lim.tendsto_at t).rpow h.pow.tendsto (Or.inl ((h.left s).pos t).ne'))

private theorem perturbed_lower {k k₀ f : ℝ → ℝ} {b d d₀ g A C K ε x : ℝ}
    (hk : Kernel d ω k) (hk₀ : Kernel d₀ ω k₀)
    (hg : ∀ᵐ z, (if 0 ≤ z then g else 0) ≤ tilt d₀ k₀ z)
    (hg' : 0 < g) (hb : 0 < b) (hC : 0 < C)
    (hK : 1 ≤ K) (hz : d-b ≤ K) (hx : 0 ≤ x)
    (herr : (∫ z, ‖remainder d₀ ω k₀ z - remainder d ω k z‖) ≤ ε)
    (hc : Continuous (tilt d f)) (hp : ∀ y, 0 ≤ tilt d f y)
    (hi : IntegrableOn (tilt d f) (Iic x))
    (hbase : A ≤ ∫ y in Iic 0, tilt d f y)
    (hlo : ∀ y ≥ 0, A * exp ((d-b)*y) ≤ tilt d f y)
    (hhi : ∀ y, tilt d f y ≤ C * exp (max (d-b) 0 * y)) :
    (g*A - ε*C*K) * tail d b x ≤ conv k f x := by
  let q := tilt d f
  let R := fun z => remainder d₀ ω k₀ z - remainder d ω k z
  let σ := max (d-b) 0
  have pq := hi.mono_set (Iic_subset_Iic.mpr hx)
  have hq : A * (1+J (d-b) x) ≤ ∫ y in Iic x, q y := by
    have h₁ : A * J (d-b) x ≤ ∫ y in (0:ℝ)..x, q y := by
      rw [J,← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hx
        ((show Continuous (fun y => A * exp ((d-b)*y)) by fun_prop).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun y hy => hlo y hy.1)
    unfold q at h₁ ⊢
    rw [← intervalIntegral.integral_Iic_sub_Iic pq hi] at h₁
    linarith
  have hi' : Integrable (fun z => ‖R z‖) := (hk₀.error.sub hk.error).norm
  let U := C * exp (σ*x)
  have hU : 0 ≤ U := mul_nonneg hC.le (Real.exp_pos _).le
  have hm : Integrable (fun z => tilt d k z * q (x-z)) := by
    obtain ⟨h, _⟩ := conv_envelope hc (hk.error_moment hb)
      (fun t => by rw [Real.norm_of_nonneg (hp t)]; exact hhi t) x
    refine (((step_integral hi ω).1.add h)).congr (ae_of_all _ (fun z => ?_))
    simp only [Pi.add_apply,remainder,q]
    ring
  have hcmp : g * (∫ y in Iic x, q y) ≤ tilt d (conv k f) x + (∫ z, ‖R z‖) * U := by
    unfold q at hm
    rw [tilt_conv,← (step_integral hi g).2,← integral_mul_const,conv,← integral_add hm (hi'.mul_const U)]
    refine integral_mono_ae (step_integral hi g).1 (hm.add (hi'.mul_const U)) ?_
    filter_upwards [hg,hk.nonneg] with z h₁ hn
    change (if 0 ≤ z then g else 0) * q (x-z) ≤ tilt d k z * q (x-z) + ‖R z‖ * U
    split_ifs at h₁ ⊢ with hh
    · have h₂ : g ≤ tilt d k z + ‖R z‖ := by
        have hn' := le_abs_self (R z)
        simp only [R,remainder,Real.norm_eq_abs] at hn' ⊢
        linarith
      have h₃ : q (x-z) ≤ U := (hhi _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_self _ hh) (le_max_right _ _))) hC.le)
      refine (mul_le_mul_of_nonneg_right h₂ (hp _)).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
    · rw [zero_mul]
      exact add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hn) (hp _))
        (mul_nonneg (norm_nonneg _) hU)
  have hb' : (∫ z, ‖R z‖) * U ≤ ε*C*K * (1+J (d-b) x) := by
    have hε : 0 ≤ ε := (integral_nonneg (fun _ => norm_nonneg _)).trans herr
    refine (mul_le_mul_of_nonneg_right herr hU).trans ?_
    unfold U σ
    rw [← mul_assoc, mul_assoc (ε*C)]
    exact mul_le_mul_of_nonneg_left (J_sandwich hK hz hx).1 (mul_nonneg hε hC.le)
  rw [tail,neg_mul,Real.exp_neg,mul_left_comm,inv_mul_le_iff₀ (Real.exp_pos _)]
  change _ ≤ tilt d (conv k f) x
  linarith only [mul_le_mul_of_nonneg_left hq hg'.le,hcmp,hb']

/-- Locally common constants for both rows in one orientation. The sign of
d - mc can change arbitrarily inside the neighborhood. The lower bound uses
only the lag lower estimate at the base and L¹ continuity of the remainder. -/
theorem uniform_outward [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω)
    (he : c s < ℓ s * d s) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ i in 𝓝 s, ∀ x ≥ 0,
      (a * exp (-c i*x) ≤ F i x ∧ F i x ≤ B * exp (-c i*x)) ∧
      (a * tail (d i) (m i*c i) x ≤ V i x ∧ V i x ≤ B * tail (d i) (m i*c i) x) := by
  obtain ⟨a,ha,B,hB,hf⟩ := fast_ray h he
  obtain ⟨D,hD,hb⟩ := input_bound h.swap
  let Y := fun i => ∫ y in Iic 0, tilt (d i) (power (m i) (F i)) y
  obtain ⟨hY,hy⟩ := past_mass h
  have hY' : 0 < Y s := hY
  let A := min (a ^ m s / 2) (Y s / 2)
  let C := max (B ^ m s + 1) (max D (Y s + 1))
  let K := d s+1
  have ks := h.back.kernels s
  have hω := ks.area
  have ha' : Tendsto (fun i => a ^ m i) (𝓝 s) (𝓝 (a ^ m s)) :=
    tendsto_const_nhds.rpow h.pow.tendsto (Or.inl ha.ne')
  have hB' : Tendsto (fun i => B ^ m i) (𝓝 s) (𝓝 (B ^ m s)) :=
    tendsto_const_nhds.rpow h.pow.tendsto (Or.inl hB.ne')
  have hA : 0 < A := lt_min (half_pos (Real.rpow_pos_of_pos ha _)) (half_pos hY')
  have hC : 0 < C := hD.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hK : 1 ≤ K := by unfold K; linarith [ks.rate]
  have hk : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨g,hg,hg'⟩ := ks.lower
  let ε := g*A/(2*C*K)
  have hε : 0 < ε := by unfold ε; positivity
  have hl : g*A - ε*C*K = g*A/2 := by unfold ε; field_simp; ring
  obtain ⟨R,hr⟩ := local_mass (fun i => (h.back.kernels i).error) h.back.tilted
  obtain ⟨S,hg₁⟩ := local_mass (fun i => (h.back.kernels i).integrable) h.back.ordinary
  let M := max 1 (R+S)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let U := ω*C+M*C*K
  have hU : 0 < U := by unfold U; positivity
  refine ⟨min a (g*A/2),lt_min ha (by positivity),max B U,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hf,hb,hr,hg₁,h.back.tilted.eventually (gt_mem_nhds hε),
    h.back.rate.eventually (gt_mem_nhds (lt_add_one (d s))),
    ha'.eventually (lt_mem_nhds (half_lt_self (Real.rpow_pos_of_pos ha (m s)))),
    hB'.eventually (gt_mem_nhds (lt_add_one (B^m s))),
    hy.eventually (Ioo_mem_nhds (half_lt_self hY') (lt_add_one (Y s)))]
    with i hfi hbi hri hgi hei hdi hai hBi hyi
  have k := h.back.kernels i
  have hm := (h.rates i).2.1
  have hmc := mul_pos hm (h.out.kernels i).rate
  have hz : d i - m i * c i ≤ K := (sub_le_self _ hmc.le).trans hdi.le
  have hcore : A ≤ Y i ∧ Y i ≤ C := ⟨(min_le_right _ _).trans hyi.1.le,
    hyi.2.le.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have htot : (∫ z, ‖tilt (-(max (d i-m i*c i) 0)) (remainder (d i) ω (H i)) z‖) ≤ M := by
    refine (integral_mono (k.error_moment hmc).norm
      (k.error.norm.add k.integrable.norm) (error_at k hmc)).trans ?_
    rw [integral_add' k.error.norm k.integrable.norm]
    exact (add_le_add hri hgi).trans (le_max_right _ _)
  let q := tilt (d i) (power (m i) (F i))
  have hq (y) : 0 ≤ q y := mul_nonneg (Real.exp_pos _).le
    (Real.rpow_pos_of_pos ((h.left i).pos y) _).le
  have hpos (y : ℝ) (hy : 0 ≤ y) :
      A*exp ((d i-m i*c i)*y) ≤ q y ∧ q y ≤ C*exp ((d i-m i*c i)*y) := by
    unfold q
    rw [tilt_power (h.left i) _ (c i),mul_comm A,mul_comm C]
    exact ⟨mul_le_mul_of_nonneg_left (((min_le_left _ _).trans hai.le).trans
        (Real.rpow_le_rpow ha.le (hfi y hy).1 hm.le)) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
        (mul_pos (Real.exp_pos _) ((h.left i).pos y)).le (hfi y hy).2 hm.le).trans
        (hBi.le.trans (le_max_left _ _))) (Real.exp_pos _).le⟩
  have hhi (y : ℝ) : q y ≤ C * exp (max (d i-m i*c i) 0 * y) := by
    rcases le_total 0 y with hy|hy
    · exact (hpos y hy).2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)) hC.le)
    rw [mul_comm C]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (max_le (sub_le_self _ hmc.le) k.rate.le) hy))
      ((hbi y).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (Real.rpow_pos_of_pos ((h.left i).pos y) _).le (Real.exp_pos _).le
  intro x hx
  have hc := (h.left i).tilt_cont (m i) (d i)
  have hi := (h.left i).past k.rate hm
  have low := perturbed_lower k ks hg' hg hmc hC hK hz hx hei.le hc hq (hi x) hcore.1
    (fun y hy => (hpos y hy).1) hhi
  rw [hl,← h.second] at low
  obtain ⟨_,h₀,h₁⟩ := k.lower
  have up := (end_comparison h₀ hω.le hC.le hK hz h₁ (k.error_moment hmc) htot hc hq
    hi hcore (fun y _ => hhi y) hpos hx).2
  rw [← h.second] at up
  have htail : 0 ≤ tail (d i) (m i*c i) x := mul_nonneg (Real.exp_pos _).le
    (add_nonneg zero_le_one (J_nonneg _ hx))
  refine ⟨?_,(mul_le_mul_of_nonneg_right (min_le_right _ _) htail).trans low,
    up.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) htail)⟩
  rw [neg_mul,Real.exp_neg,mul_comm (min _ _),mul_comm (max _ _)]
  exact ⟨(inv_mul_le_iff₀ (Real.exp_pos _)).mpr ((min_le_left _ _).trans (hfi x hx).1),
    (le_inv_mul_iff₀ (Real.exp_pos _)).mpr ((hfi x hx).2.trans (le_max_left _ _))⟩

/-- The exact comparison profiles on the log line. The two rates are
interchanged on reversing either the row or the end. -/
def sharp (p : Cylinder) : Raw :=
  (fun t => if 0 ≤ t then tail p.B (p.Q*p.A) t else tail p.A (p.Q*p.B) (-t),
   fun t => if 0 ≤ t then tail p.A (p.P*p.B) t else tail p.B (p.P*p.A) (-t))

def Between (a B r u : ℝ) := a*r ≤ u ∧ u ≤ B*r

theorem Between.relax {a b A B r u : ℝ} (h : Between a B r u) (hr : 0 ≤ r)
    (hl : b ≤ a) (hu : B ≤ A) : Between b A r u :=
  ⟨(mul_le_mul_of_nonneg_right hl hr).trans h.1,h.2.trans (mul_le_mul_of_nonneg_right hu hr)⟩

private theorem tail_pos (d b x : ℝ) (hx : 0 ≤ x) : 0 < tail d b x :=
  mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg one_pos (J_nonneg _ hx))

private theorem uniform_oriented [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω)
    (he : c s < ℓ s * d s) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ i in 𝓝 s, ∀ x ≥ 0,
      Between a B (tail (c i) (ℓ i*d i) x) (F i x) ∧
      Between a B (tail (d i) (m i*c i) x) (V i x) := by
  obtain ⟨a,ha,B,hB,hb⟩ := uniform_outward h he
  let δ := (ℓ s*d s - c s)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr he)
  have ht : Tendsto (fun i => ℓ i*d i - c i) (𝓝 s) (𝓝 (ℓ s*d s - c s)) :=
    (h.ell.tendsto.mul h.back.rate.tendsto).sub h.out.rate.tendsto
  let K := 1 + 1/δ
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK : 0 < K := zero_lt_one.trans_le hk
  refine ⟨a/K,div_pos ha hK,B,hB,?_⟩
  filter_upwards [hb,ht.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr he)))] with i hb' hi
  intro x hx
  obtain ⟨⟨hl,hu⟩,hv⟩ := hb' x hx
  have he' : c i - ℓ i*d i < 0 := by change δ < ℓ i*d i - c i at hi; linarith
  have hj : J (c i-ℓ i*d i) x ≤ 1/δ := by
    rw [J_closed he'.ne,← neg_div_neg_eq,neg_sub,neg_sub]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le)
      (sub_nonneg.mpr (sub_neg.mp he').le)).trans (one_div_le_one_div_of_le hδ hi.le)
  have hj' : 1 + J (c i-ℓ i*d i) x ≤ K := add_le_add le_rfl hj
  refine ⟨⟨?_,hu.trans ?_⟩,Between.relax hv (tail_pos _ _ _ hx).le
    (div_le_self ha.le hk) le_rfl⟩
  · refine le_trans ?_ hl
    rw [tail,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hj' (div_pos ha hK).le) (Real.exp_pos _).le).trans_eq
      (by rw [div_mul_cancel₀ _ hK.ne',mul_comm])
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_right (J_nonneg _ hx))) hB.le

private theorem uniform_direction [FirstCountableTopology I] (h : MovingRow s c d ℓ m G H F V ω) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ i in 𝓝 s, ∀ x ≥ 0,
      Between a B (tail (c i) (ℓ i*d i) x) (F i x) ∧
      Between a B (tail (d i) (m i*c i) x) (V i x) := by
  rcases lt_or_ge (c s) (ℓ s*d s) with he|he
  · exact uniform_oriented h he
  have ht := strict_return (h.back.kernels s).rate (h.swap.rates s).2.2 he
  obtain ⟨a,ha,B,hB,hb⟩ := uniform_oriented h.swap
    (ht.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (h.rates s).2.1.le))
  exact ⟨a,ha,B,hB,hb.mono fun _ hu x hx => (hu x hx).symm⟩

def TailBounds (a B : ℝ) (p : Cylinder) (U : Raw) : Prop :=
  ∀ t, Between a B ((sharp p).1 t) (U.1 t) ∧ Between a B ((sharp p).2 t) (U.2 t)

theorem TailBounds.relax {a B a' B' : ℝ} {p : Cylinder} {U : Raw}
    (h : TailBounds a B p U) (hl : a' ≤ a) (hu : B ≤ B') : TailBounds a' B' p U := by
  intro t
  refine ⟨(h t).1.relax ?_ hl hu,(h t).2.relax ?_ hl hu⟩ <;>
    simp only [sharp] <;> split
  all_goals exact (tail_pos _ _ _ (by linarith)).le

theorem uniform_ends [FirstCountableTopology I] {p : I → Cylinder} {U : I → Raw}
    (k : PathKernels p s) (h : ∀ j, physicalSolution (p j) (U j))
    (hu : TendstoUniformly (fun j => (U j).1) (U s).1 (𝓝 s))
    (hv : TendstoUniformly (fun j => (U j).2) (U s).2 (𝓝 s)) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ i in 𝓝 s, TailBounds a B (p i) (U i) := by
  obtain ⟨_,kg,kh⟩ := k.common
  have hrow := k.moving h hu hv kg kh
  have h₃ := hrow.reverse rfl (fun j => (h j).2.2.2.1) (fun j => (h j).2.2.2.2)
  obtain ⟨a,ha,B,hB,hb⟩ := uniform_direction hrow
  obtain ⟨a',ha',B',hB',hb'⟩ := uniform_direction h₃
  refine ⟨min a a',lt_min ha ha',max B B',hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hb,hb'] with i h₁ h₂
  intro t
  by_cases ht : 0 ≤ t
  · simp only [sharp,ite_eq_left ht]
    exact ⟨(h₁ t ht).1.relax (tail_pos _ _ _ ht).le (min_le_left _ _) (le_max_left _ _),
      (h₁ t ht).2.relax (tail_pos _ _ _ ht).le (min_le_left _ _) (le_max_left _ _)⟩
  · have hn := neg_nonneg.mpr (le_of_not_ge ht)
    have e := h₂ (-t) hn
    simp only [Function.comp_apply,rev,neg_neg] at e
    simp only [sharp,ite_eq_right ht]
    exact ⟨e.1.relax (tail_pos _ _ _ hn).le (min_le_right _ _) (le_max_right _ _),
      e.2.relax (tail_pos _ _ _ hn).le (min_le_right _ _) (le_max_right _ _)⟩

/-- One pair of constants on any compact C₀-continuous solution family.
In particular, the index space can be the compact normalized solution graph. -/
theorem compact_tails [FirstCountableTopology I] [CompactSpace I] {p : I → Cylinder}
    {Z : I → Fields} (k : ∀ i, PathKernels p i) (hz : Continuous Z)
    (h : ∀ i, Z i ∈ fiber (p i)) :
    ∃ a > 0, ∃ B > 0, ∀ i, TailBounds a B (p i) (fields (Z i)) := by
  let R := fun S : Set I => ∃ a > 0, ∃ B > 0, ∀ i ∈ S, TailBounds a B (p i) (fields (Z i))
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
  · intro i _
    obtain ⟨hu,hv⟩ := fields_space.approx (hz.continuousAt (x := i))
    obtain ⟨a,ha,B,hB,hb⟩ := uniform_ends (U := fields ∘ Z) (k i) h hu hv
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hb,a,ha,B,hB,fun _ hi => hi⟩

end UniformEnds

/-! ## Subcritical spherical kernels without a solution hypothesis -/

section Subcritical

variable {n : ℕ} {l A B : ℝ} {e : Global.Space n}

private def testSource (n : ℕ) (r : ℝ) := (1+r) ^ (-((n : ℝ)+1))

/-- Integrate against a strictly positive radial test function. After translation,
the unit ball is controlled by the local Riesz power and its complement by the
integrable test function. -/
private theorem test_pole [NeZero n] (hl : 0 < l) (hn : l < n) (e : Global.Space n) :
    Integrable (fun y => OddReflection.riesz l e y * testSource n ‖y‖) ∧
    0 < ∫ y, OddReflection.riesz l e y * testSource n ‖y‖ := by
  let H := fun x : Global.Space n => ‖x‖ ^ (-l) * testSource n ‖e-x‖
  have hd : Module.finrank ℝ (Global.Space n) = n := by simp [Global.Space]
  have hm : Measurable H := by unfold H testSource; fun_prop
  have hp (x : Global.Space n) : 0 < testSource n ‖x‖ :=
    Real.rpow_pos_of_pos (by positivity) _
  have hN (x : Global.Space n) : 0 ≤ H x :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hp _).le
  have hnear : IntegrableOn H (Metric.ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := l)
      (by rw [hd]; exact NeZero.one_le) (by rwa [hd]) _ hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hN x),one_mul]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
        (by exact neg_nonpos.mpr (by positivity)))
  have ht : Integrable (fun y : Global.Space n => testSource n ‖y‖) :=
    integrable_one_add_norm (by rw [hd]; linarith)
  have hfar : IntegrableOn H (Metric.ball 0 1)ᶜ := by
    refine (ht.comp_sub_left e).integrableOn.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have h : 1 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hx)
    rw [Real.norm_of_nonneg (hN x)]
    exact mul_le_of_le_one_left (hp _).le (Real.rpow_le_one_of_one_le_of_nonpos h
      (neg_nonpos.mpr hl.le))
  have hi : Integrable H := by
    rw [← integrableOn_univ,← union_compl_self (Metric.ball (0 : Global.Space n) 1)]
    exact hnear.union hfar
  have hi' : Integrable (fun y => OddReflection.riesz l e y * testSource n ‖y‖) := by
    simpa only [H,OddReflection.riesz,sub_sub_cancel] using hi.comp_sub_left e
  have hz : ∀ᵐ y, 0 < OddReflection.riesz l e y * testSource n ‖y‖ := by
    filter_upwards [volume.ae_ne e] with y hy
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) _) (hp _)
  have h₀ : 0 ≤ᵐ[volume] (fun y => OddReflection.riesz l e y * testSource n ‖y‖) :=
    hz.mono fun _ h => h.le
  refine ⟨hi',lt_of_le_of_ne (integral_nonneg_of_ae h₀) ?_⟩
  intro h
  obtain ⟨_,hp',hze⟩ := (hz.and ((integral_eq_zero_iff_of_nonneg_ae h₀ hi').mp h.symm)).exists
  exact hp'.ne' hze

private theorem test_lag [NeZero n] (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n) :
    Integrable (MovingPlanes.sphericalLag l (l-l/2) (l/2) e) := by
  let f (s : ℝ) := exp (-((l/2-(n:ℝ))*s)) * testSource n (exp s)
  have hs (s) : testSource n (exp s) = exp ((l/2-(n:ℝ))*s) * f s := by
    unfold f
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  obtain ⟨hi,hp⟩ := test_pole hl hn e
  refine MovingPlanes.kernel_of_row (f := f) he hl (by linarith) (half_pos hl) ?_ ?_ ?_
  · unfold f testSource
    fun_prop (disch := intros; positivity)
  · intro t
    unfold f testSource
    positivity
  · rw [← MovingPlanes.B_eq_lag he hs 0 (by simpa using hi)]
    simpa only [MovingPlanes.B,mul_zero,Real.exp_zero,one_mul,one_smul] using hp

/-- The full Haar lag is integrable at every subcritical angular exponent.
The auxiliary balanced rates l/2 are removed before choosing A and B. -/
theorem spherical_subcritical (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (hA : 0 < A) (hB : 0 < B) :
    Integrable (MovingPlanes.sphericalLag l A B e) := by
  have hn' : 0 < n := by exact_mod_cast hl.trans hn
  have : NeZero n := ⟨hn'.ne'⟩
  let σ := (volume : Measure (Global.Space n)).toSphere
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have hσ : 0 < σ.real univ := measureReal_univ_pos
  have hshape (a b z : ℝ) :
      shape a b (MovingPlanes.sphericalLag l a b e) z =
        ∫ v, ‖e - exp (-|z|) • (v : Global.Space n)‖ ^ (-l) ∂σ := by
    exact shape_sphericalLag _ _ _ _ _
  obtain ⟨hb,hi⟩ := spherical_shape (σ := σ) (y := fun v => (v : Global.Space n))
    (show 0 < l-l/2 by linarith) (half_pos hl) hl he (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop)) (test_lag he hl hn)
    (fun z _ => hshape _ _ z)
  simp_rw [hshape] at hb hi
  refine (kernel_of_shape hA hB hσ (mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two (-l)))
    (G := MovingPlanes.sphericalLag l A B e) ?_ ?_).integrable
  · simp_rw [hshape]
    exact hb
  · simp_rw [hshape]
    exact hi

end Subcritical

/-- Subcriticality at each parameter supplies the singular majorant at the
largest angular exponent on the compact family, independently of existence. -/
theorem subcritical_path {I : Type*} [TopologicalSpace I] [FirstCountableTopology I] [CompactSpace I]
    {n : ℕ} {e : Global.Space n} {p : I → Cylinder} {l : I → ℝ} (s : I)
    (hA : ∀ i, 0 < (p i).A) (hB : ∀ i, 0 < (p i).B)
    (hr : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q)
    (ha : ContinuousAt (fun i => (p i).A) s) (hb : ContinuousAt (fun i => (p i).B) s)
    (hp : ContinuousAt (fun i => (p i).P) s) (hq : ContinuousAt (fun i => (p i).Q) s)
    (hl : ∀ i, 0 < l i) (hn : ∀ i, l i < n) (hc : Continuous l) (he : ‖e‖ = 1)
    (hG : ∀ i z, z ≠ 0 → (p i).G z =
      MovingPlanes.sphericalLag (l i) (p i).A (p i).B e z) : PathKernels p s := by
  refine spherical_path_of_integrals s hA hB hr ha hb hp hq hl hc he hG (fun i => ?_)
  exact (spherical_subcritical he (hl i) (hn i) (hA i) (hB i)).congr
    ((volume.ae_ne 0).mono fun z hz => (hG i z hz).symm)

/-- Exact equivalents for each solution (with the actual Haar surface mass)
and one pair of comparison constants across a compact continuous family.
The case split in Oriented includes both directions of slow decay and equality. -/
theorem spherical_tails {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    [CompactSpace I] {n : ℕ} {e : Global.Space n} {p : I → Cylinder} {l : I → ℝ}
    {Z : I → Fields} (he : ‖e‖ = 1)
    (hA : ∀ i, 0 < (p i).A) (hB : ∀ i, 0 < (p i).B)
    (hr : ∀ i, 0 < (p i).P ∧ 0 < (p i).Q ∧ 1 < (p i).P * (p i).Q)
    (ha : Continuous (fun i => (p i).A)) (hb : Continuous (fun i => (p i).B))
    (hp : Continuous (fun i => (p i).P)) (hq : Continuous (fun i => (p i).Q))
    (hl : ∀ i, 0 < l i) (hn : ∀ i, l i < n) (hc : Continuous l)
    (hG : ∀ i z, z ≠ 0 → (p i).G z =
      MovingPlanes.sphericalLag (l i) (p i).A (p i).B e z)
    (hz : Continuous Z) (h : ∀ i, Z i ∈ fiber (p i)) :
    let ω := (volume : Measure (Global.Space n)).toSphere.real univ
    (∀ i, let q := p i
          let U := fields (Z i)
          Oriented q.A q.B q.Q q.P ω (rev q.G) q.G (rev U.1) (rev U.2) ∧
          Oriented q.B q.A q.Q q.P ω q.G (rev q.G) U.1 U.2) ∧
    ∃ a > 0, ∃ B > 0, ∀ i, TailBounds a B (p i) (fields (Z i)) := by
  intro ω
  refine ⟨?_,compact_tails (fun i => subcritical_path i hA hB hr ha.continuousAt
    hb.continuousAt hp.continuousAt hq.continuousAt hl hn hc he hG) hz h⟩
  intro i
  let σ := (volume : Measure (Global.Space n)).toSphere
  have : Nontrivial (Global.Space n) := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have hi : Integrable (p i).G :=
    (spherical_subcritical he (hl i) (hn i) (hA i) (hB i)).congr
      ((volume.ae_ne 0).mono fun z hz => (hG i z hz).symm)
  have hj (z : ℝ) (h₀ : z ≠ 0) :
      shape (p i).A (p i).B (p i).G z =
        ∫ v, ‖e - exp (-|z|) • (v : Global.Space n)‖ ^ (-l i) ∂σ := by
    rw [shape,hG i z h₀]
    exact shape_sphericalLag e (l i) (p i).A (p i).B z
  have k := spherical_kernel (σ := σ) (y := fun v => (v : Global.Space n))
    (hA i) (hB i) (hl i) he (fun v => by simp) (fun r => Continuous.measurable (by fun_prop))
    measureReal_univ_pos hi hj
  have u : physicalSolution (p i) (fields (Z i)) := h i
  exact both_ends (p := p i) (Z := fields (Z i)) k.1 k.2 u.2.1 u.2.2.1 u.2.2.2.1
    u.2.2.2.2 (hr i).1 (hr i).2.1 (hr i).2.2 u.1.1

section FinalChart

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The half-line chart on a subcritical Haar path, with no solution or kernel
integrability required away from the base point. RadialLaw and ChartEstimates
are needed only on the indicated spectral locus. -/
def subcritical_halfLine [CompleteSpace H] {n : ℕ} {e : Global.Space n}
    (C : H → Cylinder) (path : Global.Segment → H) (l : Global.Segment → ℝ)
    (radial : Global.Segment → Fields → Global.RadialData)
    (he : ‖e‖ = 1) (hp : Continuous path)
    (hA : ∀ i, 0 < (C (path i)).A) (hB : ∀ i, 0 < (C (path i)).B)
    (hr : ∀ i, 0 < (C (path i)).P ∧ 0 < (C (path i)).Q ∧
      1 < (C (path i)).P * (C (path i)).Q)
    (ha : Continuous (fun i => (C (path i)).A)) (hb : Continuous (fun i => (C (path i)).B))
    (hP : Continuous (fun i => (C (path i)).P)) (hQ : Continuous (fun i => (C (path i)).Q))
    (hl : ∀ i, 0 < l i) (hc : Continuous l)
    (hG : ∀ i z, z ≠ 0 → (C (path i)).G z =
      MovingPlanes.sphericalLag (l i) (C (path i)).A (C (path i)).B e z)
    (hn : ∀ i, l i < n)
    (hlaw : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Nonempty (RadialLaw (radial i x) (C (path i)) (fields x)))
    (hest : ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      ChartEstimates C (path i) (fields x)) :
    ∀ i, ∀ x ∈ fiber (C (path i)),
      (C (path i)).P * (C (path i)).Q * (radial i x).second = 1 →
      (C (path i)).P * (C (path i)).Q * (radial i x).third < 1 →
      Secant.Chart (fun j => fiber (C (path j))) i x := by
  refine halfLine_of_kernels C path l radial he hp hA hB hr hl hG ?_ hlaw hest
  intro i
  exact subcritical_path (p := C ∘ path) i hA hB hr ha.continuousAt hb.continuousAt
    hP.continuousAt hQ.continuousAt hl hn hc he hG

end FinalChart

/-! ## Dependency audit -/

#print axioms J
#print axioms continuous_J
#print axioms J_deriv
#print axioms J_resonant
#print axioms J_nonneg
#print axioms exp_eq_one_add_J
#print axioms J_closed
#print axioms J_sandwich
#print axioms tail
#print axioms tail_resonant
#print axioms tail_sandwich
#print axioms tail_tendsto
#print axioms strict_return
#print axioms radialMeasure
#print axioms cylinder_energy
#print axioms cylinder_limits
#print axioms solutionOfEnergy
#print axioms Raw
#print axioms X
#print axioms Marks
#print axioms Cylinder
#print axioms mark
#print axioms frozen
#print axioms mark_iff
#print axioms χ
#print axioms χ_cont
#print axioms cutoff_disjoint
#print axioms ψ
#print axioms ψ'
#print axioms conv
#print axioms convRev
#print axioms T
#print axioms cutRow
#print axioms N
#print axioms S
#print axioms cutRow_zero
#print axioms cutRow_congr
#print axioms N_shift
#print axioms N_add
#print axioms N_sub
#print axioms weight
#print axioms W
#print axioms finite_ext
#print axioms W_injective
#print axioms reconstruct
#print axioms split_iff
#print axioms coordinates
#print axioms W_coordinates
#print axioms Φ
#print axioms reconstruction_iff
#print axioms fixed_iff
#print axioms positive_ball
#print axioms translation_identity
#print axioms ψ_deriv
#print axioms ψ_bounds
#print axioms power
#print axioms Regular
#print axioms Regular.power_diff
#print axioms Regular.source_bdd
#print axioms Regular.energy
#print axioms source_pairing
#print axioms tiltψ
#print axioms density
#print axioms density_bounds
#print axioms density_continuous
#print axioms pairing_positive
#print axioms pairing_negative
#print axioms source_unweighted
#print axioms source_tilted
#print axioms noether
#print axioms multiplier_zero
#print axioms T_kill
#print axioms median
#print axioms median_translate
#print axioms median_deriv
#print axioms firstMarginal
#print axioms score_inner
#print axioms median_score
#print axioms forcing_score
#print axioms forced_score
#print axioms score_line
#print axioms Tangent
#print axioms score_ae
#print axioms Scores
#print axioms Scores.Separates
#print axioms PhaseAction
#print axioms bordered_injective
#print axioms bordered_inverse
#print axioms rowMap
#print axioms rowMap_continuous
#print axioms compact_row
#print axioms finite_bound
#print axioms Rows
#print axioms Rows.hasFDeriv
#print axioms Rows.smooth
#print axioms Rows.compact
#print axioms transportChart
#print axioms DominatedPhase
#print axioms DominatedPhase.direction
#print axioms DominatedPhase.weak
#print axioms DominatedPhase.weak_apply
#print axioms DominatedPhase.hasFDeriv
#print axioms DominatedPhase.weak_cont
#print axioms DominatedPhase.smooth
#print axioms normalized
#print axioms phaseIntegrand
#print axioms residual
#print axioms linearization
#print axioms residual_smooth
#print axioms affine_coordinate
#print axioms support_zero
#print axioms reconstruction_faithful
#print axioms Observed
#print axioms Observed.separates
#print axioms phase_action
#print axioms linearization_invertible
#print axioms centered
#print axioms inverseCoord
#print axioms forward
#print axioms centered_lift
#print axioms root_fixed
#print axioms root_centered
#print axioms tilt
#print axioms remainder
#print axioms tilt_conv
#print axioms step_integral
#print axioms tilted_formula
#print axioms conv_limit
#print axioms bounded_remainder
#print axioms fast_limit
#print axioms primitive_mean
#print axioms resonant_limit
#print axioms slow_limit
#print axioms conv_envelope
#print axioms lower_tilt
#print axioms end_comparison
#print axioms cap
#print axioms height
#print axioms lag
#print axioms cap_le
#print axioms cap_shift
#print axioms truncated_row
#print axioms absorb
#print axioms bootstrap
#print axioms interior_rates
#print axioms Kernel
#print axioms Profile
#print axioms Kernel.integrable
#print axioms Kernel.tilt_integrable
#print axioms error_at
#print axioms Kernel.error_moment
#print axioms Profile.small
#print axioms Profile.power_cont
#print axioms Profile.tilt_cont
#print axioms Profile.past
#print axioms tilt_power
#print axioms preliminary
#print axioms fast_power
#print axioms on_ray
#print axioms Profile.tilt_bounds
#print axioms power_comparison
#print axioms power_limits
#print axioms EndResult
#print axioms outward
#print axioms Oriented
#print axioms one_end
#print axioms rev
#print axioms convRev_eq
#print axioms Profile.reverse
#print axioms both_ends
#print axioms polarMeasure
#print axioms polar_energy
#print axioms solutionOfPolarEnergy
#print axioms log_radius
#print axioms source_scale
#print axioms cylinder_equation
#print axioms cylinderKernel
#print axioms cylinderKernel_eq
#print axioms shape
#print axioms exp_shape_integrable
#print axioms kernel_of_shape
#print axioms shape_rev
#print axioms profile_of_limits
#print axioms toCylinder
#print axioms radial_system
#print axioms radial_ends
#print axioms FiniteEnd
#print axioms weighted_lift
#print axioms reduced
#print axioms S_rows
#print axioms conv_cont
#print axioms χ_bounds
#print axioms reduced_cont
#print axioms flipEnds
#print axioms rev_conv
#print axioms rev_reduced
#print axioms cut_limit
#print axioms reduced_limit
#print axioms lift_row
#print axioms Profile.power_bdd
#print axioms Compatible
#print axioms compatible_frozen
#print axioms compatible_near
#print axioms EndResult.finite
#print axioms physical_lift
#print axioms Kernel.pos_ae
#print axioms reduced_pos
#print axioms positive_coordinates
#print axioms moment
#print axioms Kernel.abs_moment
#print axioms weight_bound
#print axioms power_bound
#print axioms mark_conv
#print axioms rowRecon
#print axioms reconstruct_decay
#print axioms row_cont
#print axioms abs_decay
#print axioms Decay
#print axioms reconstruct_source
#print axioms forward_decay
#print axioms Decay.regular
#print axioms Regular.ends
#print axioms physicalSolution
#print axioms physical_of_regular
#print axioms weight_moving
#print axioms weightedPower
#print axioms weighted_moving
#print axioms weighted_power_uniform
#print axioms weighted_cont
#print axioms weighted_norm
#print axioms cutoff_error
#print axioms cut_uniform
#print axioms bare_uniform
#print axioms forward_uniform
#print axioms PhysicalSpace
#print axioms PhysicalSpace.approx
#print axioms Fields
#print axioms fields
#print axioms fields_space
#print axioms Regular.cocompact
#print axioms LagLimit
#print axioms local_mass
#print axioms LagLimit.local_moment
#print axioms nearby_bound
#print axioms nearby_small
#print axioms MovingRow
#print axioms uniform_preliminary
#print axioms remSource
#print axioms input_bound
#print axioms right_margin
#print axioms moving_lag
#print axioms rem_cont
#print axioms rem_bound
#print axioms reduced_beyond
#print axioms uniform_reduced
#print axioms finite_reduced
#print axioms coordinate_top
#print axioms coordinate_continuous
#print axioms MovingRow.swap
#print axioms MovingRow.reverse
#print axioms LagLimit.comp
#print axioms PathKernels
#print axioms PathKernels.kernels
#print axioms PathKernels.compatible
#print axioms PathKernels.moving
#print axioms inverse_continuous
#print axioms scalar_power_error
#print axioms angular_estimate
#print axioms exp_abs_integrable
#print axioms integrable_shape_error
#print axioms spherical_shape
#print axioms spherical_kernel
#print axioms scaled_shape_bound
#print axioms lag_dominated
#print axioms lag_limit_of_shape
#print axioms angular_dominated
#print axioms spherical_path
#print axioms shape_sphericalLag
#print axioms spherical_path_of_integrals
#print axioms spherical_path_of_solutions
#print axioms Variation
#print axioms Varies
#print axioms Varies.add
#print axioms Varies.mul
#print axioms Variation.power
#print axioms Variation.convolve
#print axioms Varies.cut
#print axioms Varies.linear
#print axioms Varies.multiplier
#print axioms Varies.marked
#print axioms forward_variation
#print axioms residual_identity
#print axioms null_lift
#print axioms null_equations
#print axioms adjoint_probability
#print axioms score_ext
#print axioms realize_score
#print axioms score_action
#print axioms RadialLaw
#print axioms RadialLaw.reverse
#print axioms physical_scores
#print axioms LogBound
#print axioms logScore
#print axioms scale_row
#print axioms RadialLaw.scale
#print axioms Decay.regular_of_log
#print axioms WindowRatio
#print axioms weight_window
#print axioms WindowRatio.power
#print axioms window_marked
#print axioms weighted_sandwich
#print axioms reconstruct_window
#print axioms forward_window
#print axioms separated_shift
#print axioms near_share
#print axioms lag_cost
#print axioms powered_cost
#print axioms SourceBounds
#print axioms source_control
#print axioms coupled_sources
#print axioms source_differentiation
#print axioms LogBound.unpower
#print axioms multiplied_regular
#print axioms spherical_separated
#print axioms positive_root
#print axioms roots
#print axioms encode
#print axioms decode
#print axioms LocalData
#print axioms LocalData.pull
#print axioms LocalData.tails
#print axioms LocalData.push
#print axioms chart
#print axioms halfLine
#print axioms ChartEstimates
#print axioms fiber
#print axioms halfLine_of_kernels
#print axioms spherical_halfLine
#print axioms fast_ray
#print axioms past_mass
#print axioms perturbed_lower
#print axioms uniform_outward
#print axioms sharp
#print axioms Between
#print axioms Between.relax
#print axioms tail_pos
#print axioms uniform_oriented
#print axioms uniform_direction
#print axioms TailBounds
#print axioms TailBounds.relax
#print axioms uniform_ends
#print axioms compact_tails
#print axioms testSource
#print axioms test_pole
#print axioms test_lag
#print axioms spherical_subcritical
#print axioms subcritical_path
#print axioms spherical_tails
#print axioms subcritical_halfLine

end HlsLean.TailsAndChart
