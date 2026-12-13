import HlsLean.Foundations.TwoSlotStability
import Lean.Elab.Print
import Lean.Util.CollectAxioms
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Energy, endpoint profiles and loss of translation symmetry

The cylindrical coordinate is log radius. We normalize by the median of
the first potential energy. Surface area is included in Euclidean mass.
Singular values use zero-based indices, with equality at the Morse
threshold excluded from the count.

TwoSlotStability supplies fixed-exponent stability for the low-order
orbit limit and imports BareBridge. The final audit checks all public
statements and definition bodies against the bare vocabulary, then
checks the transitive proof dependencies for each local declaration.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ZeroAtInfty RealInnerProductSpace InnerProduct NNReal

namespace HlsLean.SmallWeightAndStrip
open Bare
open EdgeExtraction EdgeExtraction.SegmentProof

variable {n : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Pair := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)
abbrev Hilbert := Lp ℝ 2 (volume : Measure ℝ)
abbrev Operator := Hilbert →L[ℝ] Hilbert

/-- Surface area, including both rays in dimension one. -/
def area (n : ℕ) := (volume : Measure (Space n)).toSphere.real univ

/-- Spherical average at ratio exp(-|z|), with independent exponential tilts. -/
def lagSeries (n : ℕ) (α a b z : ℝ) : ℝ :=
  if z = 0 then 0 else
    exp (-a * max z 0 - b * max (-z) 0) *
    ((1 : ℝ) ^ (-((n : ℝ)-α)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n : ℝ)-α)/2) *
        (ascPochhammer ℝ j).eval (1-α/2)) /
        ((ascPochhammer ℝ j).eval ((n : ℝ)/2) * (j.factorial : ℝ)) *
        (exp (-|z|) / 1)^(2*j))

def radialKernel (e : BareExponents n) (z : ℝ) :=
  area n * lagSeries n e.α e.b e.a z

/-- The regular radial representative off the origin. -/
def radial (d : ℝ) (u : C₀(ℝ, ℝ)) (y : Space n) :=
  exp (-(d * log ‖y‖)) * u (log ‖y‖)

def mass (e : BareExponents n) (x : Pair) :=
  area n * ∫ t, x.1 t ^ (e.P + 1)

def energy (e : BareExponents n) (U : Space n → ℝ) :=
  ∫ y, U y ^ (e.P + 1)

/-- The two rows, positivity and median in log radius. -/
def normalized (e : BareExponents n) (x : Pair) : Prop :=
  (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
  (∫ t, Real.sign t * x.1 t ^ (e.P + 1)) = 0 ∧
  (∀ t, x.1 t = ∫ z, radialKernel e z * x.2 (t-z) ^ e.Q) ∧
  (∀ t, x.2 t = ∫ z, radialKernel e z * x.1 (t+z) ^ e.P)

def representsPair (e : BareExponents n) (x : Pair) (U V : Space n → ℝ) :=
  normalized e x ∧ SamePotentialOrbit e (radial e.a x.1) (radial e.b x.2) U V

def kernel (e : BareExponents n) (x : Pair) (s t : ℝ) :=
  x.1 t ^ ((e.P-1)/2) * radialKernel e (t-s) * x.2 s ^ ((e.Q-1)/2)

/-- The adjoint linearized operator in unweighted log-radius coordinates. -/
def hasKernel (T : Operator) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : Hilbert, ∀ᵐ s, Integrable (fun t => K s t * f t) ∧
    T f s = ∫ t, K s t * f t

def threshold (e : BareExponents n) := (√(e.P * e.Q))⁻¹

/-- Approximation numbers, with the operator norm in slot zero. -/
def approximationNumber {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (j : ℕ) : ℝ≥0 :=
  ⨅ R : {R : E →L[ℝ] F // R.rank ≤ j}, ‖T - R.val‖₊

private theorem approximation_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (j : ℕ) :
    approximationNumber T j = T.singularValue j := rfl

def radialIndex (e : BareExponents n) (x : Pair) (m : ℕ) : Prop :=
  ∃ T : Operator, hasKernel T (kernel e x) ∧
    (∀ k < m, threshold e < (approximationNumber T k : ℝ)) ∧
    (approximationNumber T m : ℝ) ≤ threshold e

theorem area_pos (hn : 1 ≤ n) : 0 < area n := SecantSpectrum.surface_pos hn

private theorem kernel_eq {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {z : ℝ} (hz : z ≠ 0) :
    (physicalSystem e.toGlobal).G z = radialKernel e z := by
  rw [(physical_params e.toGlobal h.1 h.2 ho).series hz]
  change area n * LeftEdge.seriesLag n e.α (e.b-e.γ) (e.a-e.β) z = _
  rw [h.1,h.2,sub_zero,sub_zero]
  rfl

private theorem profile_of_pos {u : C₀(ℝ, ℝ)} (p : ∀ t, 0 < u t) :
    TailsAndChart.Profile u :=
  ⟨p,u.continuous,⟨‖u‖,fun t => (le_abs_self _).trans
    ((Real.norm_eq_abs _).ge.trans (u.toBCF.norm_coe_le_norm t))⟩,
    u.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩

private theorem normalized_iff {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {x : Pair} :
    normalized e x ↔ x ∈ TailsAndChart.fiber (physicalSystem e.toGlobal) := by
  have rows : TailsAndChart.fields x =
      TailsAndChart.T (physicalSystem e.toGlobal) 0 (TailsAndChart.fields x) ↔
      (∀ t, x.1 t = ∫ z, radialKernel e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, radialKernel e z * x.1 (t+z) ^ e.P) := by
    have eq : TailsAndChart.T (physicalSystem e.toGlobal) 0 (TailsAndChart.fields x) =
        (fun t => ∫ z, radialKernel e z * x.2 (t-z) ^ e.Q,
         fun t => ∫ z, radialKernel e z * x.1 (t+z) ^ e.P) := by
      apply Prod.ext
      · ext t
        simp only [TailsAndChart.T, zero_mul, exp_zero, one_mul, TailsAndChart.conv]
        apply integral_congr_ae
        filter_upwards [volume.ae_ne 0] with z hz
        rw [kernel_eq h ho hz]
        rfl
      · ext t
        simp only [TailsAndChart.T, TailsAndChart.convRev]
        apply integral_congr_ae
        filter_upwards [volume.ae_ne 0] with z hz
        rw [kernel_eq h ho hz]
        rfl
    rw [eq, Prod.ext_iff]
    exact and_congr funext_iff funext_iff
  constructor
  · rintro ⟨p,q,m,r⟩
    exact ⟨⟨rows.mpr r,m⟩,profile_of_pos p,profile_of_pos q,
      x.1.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left),
      x.2.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)⟩
  · intro hx
    exact ⟨hx.2.1.pos,hx.2.2.1.pos,hx.1.2,rows.mp hx.1.1⟩

private theorem pair_eq {e : BareExponents n} (h : IsUnweightedSymmetric e) (x : Pair) :
    physicalPairOfFields e.toGlobal x = (radial e.a x.1,radial e.b x.2) := by
  simp only [physicalPairOfFields, Secant.physical, Secant.factor, BareExponents.toGlobal_β,
    BareExponents.toGlobal_γ, h.1, h.2, neg_zero, sub_zero, Real.rpow_zero, one_mul]
  rfl

/-- No radiality or differentiability is required of the input representatives. -/
theorem normalize_solution (e : BareExponents n) (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {U V : Space n → ℝ} (d : IsBarePotentialSystem e U V) :
    ∃ x : Pair, representsPair e x U V := by
  have sol := (isBarePotentialSystem_iff_global_solves e U V).mp d
  obtain ⟨y,U',V',hu,hv,ru,rv,su,sv,du,dv⟩ :=
    CenterProof.unweighted_centering e.toGlobal h.1 h.2 sol
  obtain ⟨x,hx,r,pr,l,w⟩ := center_solves_to_fiber e.toGlobal sol hu hv ru rv
    (by simpa only [BareExponents.toGlobal_β,BareExponents.toGlobal_γ,h.1,h.2] using su)
    (by simpa only [BareExponents.toGlobal_β,BareExponents.toGlobal_γ,h.1,h.2] using sv) du dv
  rw [pair_eq h x] at l w
  exact ⟨x,(normalized_iff h ho).mpr hx,r,y,pr,
    fun hw => False.elim (by rw [h.1,h.2,add_zero] at hw; exact lt_irrefl _ hw),l,w⟩

theorem normalized_solves {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {x : Pair} (hx : normalized e x) :
    IsBarePotentialSystem e (radial e.a x.1) (radial e.b x.2) := by
  have s := (solves_of_fiber e.toGlobal ((normalized_iff h ho).mp hx)).1
  rw [pair_eq h x] at s
  exact (isBarePotentialSystem_iff_global_solves e _ _).mpr s

private theorem radial_mass {p a : ℝ} (hn : 1 ≤ n) (ha : a*(p+1) = n)
    {u : C₀(ℝ, ℝ)} (hu : ∀ t, 0 < u t) :
    (∫ y : Space n, radial a u y ^ (p+1)) = area n * ∫ t, u t ^ (p+1) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [show (fun y : Space n => radial a u y ^ (p+1)) =
      fun y => (exp (-(a * log ‖y‖)) * u (log ‖y‖)) ^ (p+1) from rfl,
    integral_radial_log (fun r => (exp (-(a * log r)) * u (log r)) ^ (p+1))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [log_exp,Real.mul_rpow (exp_pos _).le (hu _).le,← Real.exp_mul,← mul_assoc,
    ← exp_add,show (n:ℝ)*t + -(a*t)*(p+1) = 0 by linear_combination -t * ha,
    exp_zero,one_mul]

private theorem scale_mass {p a : ℝ} (ha : a*(p+1) = n)
    {U W : Space n → ℝ} (hu : ∀ y, 0 ≤ U y)
    {r : ℝ} (hr : 0 < r) (z : Space n)
    (eq : ∀ᵐ y, W y = r^a * U (r • (y-z))) :
    (∫ y, W y ^ (p+1)) = ∫ y, U y ^ (p+1) := by
  have w : (fun y => W y ^ (p+1)) =ᵐ[volume]
      fun y => r^(n:ℝ) * U (r • (y-z)) ^ (p+1) := by
    filter_upwards [eq] with y hy
    rw [hy,Real.mul_rpow (rpow_pos_of_pos hr _).le (hu _),← rpow_mul hr.le,ha]
  rw [integral_congr_ae w,integral_const_mul,
    integral_sub_right_eq_self (fun y => U (r • y) ^ (p+1)) z,
    Measure.integral_comp_smul_of_nonneg (hR := hr.le) volume (fun y => U y ^ (p+1)) r,
    show Module.finrank ℝ (Space n) = n by simp [Space],smul_eq_mul,Real.rpow_natCast,
    ← mul_assoc,mul_inv_cancel₀ (pow_pos hr n).ne',one_mul]

theorem energy_eq_mass {e : BareExponents n} (h : IsUnweightedSymmetric e)
    (ho : e.α < 2) {U V : Space n → ℝ} {x : Pair} (rep : representsPair e x U V) :
    energy e U = mass e x ∧ (∫ y, V y ^ (e.Q+1)) = mass e x ∧ 0 < mass e x := by
  obtain ⟨hx,r,z,hr,_,l,w⟩ := rep
  have a : e.a*(e.P+1) = n := div_mul_cancel₀ _ (add_pos e.P_pos one_pos).ne'
  have b : e.b*(e.Q+1) = n := div_mul_cancel₀ _ (add_pos e.Q_pos one_pos).ne'
  obtain ⟨_,_,_,_,_,_,p,q⟩ := fiber_regular_and_energy e.toGlobal ((normalized_iff h ho).mp hx)
  refine ⟨(scale_mass a (fun _ => (mul_pos (exp_pos _) (hx.1 _)).le) hr z l).trans
    (radial_mass e.hn a hx.1),?_,mul_pos (area_pos e.hn) p⟩
  exact (scale_mass b (fun _ => (mul_pos (exp_pos _) (hx.2.1 _)).le) hr z w).trans
    ((radial_mass e.hn b hx.2.1).trans (congrArg (area n * ·) q.symm))

theorem radialIndex_unique {e : BareExponents n} {x : Pair} {j k : ℕ}
    (d : radialIndex e x j) (f : radialIndex e x k) : j = k := by
  obtain ⟨T,t,u,v⟩ := d
  obtain ⟨A,a,b,c⟩ := f
  have ht : T = A := by
    ext1 w
    apply Lp.ext
    filter_upwards [t w,a w] with s h₁ h₂
    exact h₁.2.trans h₂.2.symm
  subst A
  exact Index.unique (T := T) (τ := threshold e) ⟨u,v⟩ ⟨b,c⟩

/-! ## The energy and index on the median slice -/

variable {e : BareExponents n}

private theorem radialIndex_iff {x : Pair} {k : ℕ} :
    radialIndex e x k ↔ ∃ T : LeftEdge.Op,
      Riesz.Represents T (adjKernel e.P e.Q x.1 x.2 (lag n e.α e.a e.b (area n))) ∧
      Index T (threshold e) k := by
  constructor
  · rintro ⟨T,r,u,v⟩
    exact ⟨T,r,u,v⟩
  · rintro ⟨T,r,u,v⟩
    exact ⟨T,r,u,v⟩

theorem index_energy (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1) :
    ∃ A > 0, ∃ B > 0, ∀ x : Pair, normalized e x →
      ∃ m : ℕ, radialIndex e x m ∧ 1 ≤ m ∧ mass e x ≤ A*m ∧ (m:ℝ) ≤ B*mass e x := by
  have ω := area_pos e.hn
  obtain ⟨C,_,r⟩ := index_energy_of_fiber e.toGlobal h.1 h.2 ho small
  let a := 8 * Cost n e.α e.a e.b (area n) e.P e.Q / (1 - threshold e ^ 2)
  let b := C / (threshold e / 2)^2
  refine ⟨area n * (|a| + 1),by positivity,(|b| + 1) / area n,by positivity,?_⟩
  intro x hx
  obtain ⟨T,m,rep,i,pm,u,v⟩ := r x ((normalized_iff h ho).mp hx)
  have pos := (fiber_regular_and_energy e.toGlobal ((normalized_iff h ho).mp hx)).2.2.2.2.2.2.1
  refine ⟨m,⟨T,rep,i.high,i.low⟩,pm,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right
      (show a ≤ |a|+1 by linarith [le_abs_self a]) (Nat.cast_nonneg m))) ω.le
  · rw [mass,← mul_assoc,div_mul_cancel₀ _ ω.ne']
    exact v.trans (mul_le_mul_of_nonneg_right
      (show b ≤ |b|+1 by linarith [le_abs_self b]) pos.le)

/-- In Euclidean variables the index and energy have the same two-sided
bounds for all solutions, without specifying a counting function. -/
theorem solution_index_energy (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    (small : e.Q ≤ 1) :
    ∃ A > 0, ∃ B > 0, ∀ U V : Space n → ℝ, IsBarePotentialSystem e U V →
      ∃ x : Pair, ∃ m : ℕ, representsPair e x U V ∧ radialIndex e x m ∧ 1 ≤ m ∧
        energy e U ≤ A*m ∧ (m:ℝ) ≤ B*energy e U := by
  obtain ⟨A,a,B,b,d⟩ := index_energy h ho small
  refine ⟨A,a,B,b,fun _ _ sol => ?_⟩
  obtain ⟨x,hx⟩ := normalize_solution e h ho sol
  obtain ⟨m,i,p,u,v⟩ := d x hx.1
  rw [(energy_eq_mass h ho hx).1]
  exact ⟨x,m,hx,i,p,u,v⟩

theorem compact_energy (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1)
    (R : ℝ) : IsCompact {x : Pair | normalized e x ∧ mass e x ≤ R} := by
  have eq : {x : Pair | normalized e x ∧ mass e x ≤ R} =
      {x ∈ TailsAndChart.fiber (physicalSystem e.toGlobal) |
        Joint.S e.P x.1 ≤ R / area n} := by
    ext x
    simp only [mem_ofPred_eq, normalized_iff h ho, le_div_iff₀ (area_pos e.hn), mass, Joint.S,
      mul_comm (area n)]
  rw [eq]
  exact compact_energy_of_fiber e.toGlobal h.1 h.2 ho small _

/-- The integral kernel obtained by unitarily conjugating the radial conditional
operator. The equality holds at every singular index including multiplicities. -/
private theorem spectrum (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    {x : Pair} (hx : x ∈ TailsAndChart.fiber (physicalSystem e.toGlobal)) :
    let D := radialOfFiber e.toGlobal ho.le hx (decreasing e.toGlobal h.1 h.2 x hx)
    ∃ T : Operator, hasKernel T (Function.swap (kernel e x)) ∧
      (∀ k, T.singularValue k = D.C.singularValue k) ∧
      (T.singularValue 1 : ℝ)^2 = D.second ∧ (T.singularValue 2 : ℝ)^2 = D.third := by
  intro D
  let M := ∫ t, x.1 t ^ (e.P+1)
  have p : 0 < M := (fiber_regular_and_energy e.toGlobal hx).2.2.2.2.2.2.1
  let U := logWeightEquiv (u := x.1) (P := e.P) hx.2.1.pos p
  let V := logWeightEquiv (u := x.2) (P := e.Q) hx.2.2.1.pos p
  let T : Operator := (Compactness.isoCLM U).comp (D.C.comp (Compactness.isoCLM V.symm))
  have eq (k : ℕ) : T.singularValue k = D.C.singularValue k :=
    Compactness.singularValue_unitary_conj V U D.C k
  refine ⟨T,?_,eq,?_,?_⟩
  · intro f
    have r := representsGen_radialOfFiber_logConj e.toGlobal ho.le hx
      (decreasing e.toGlobal h.1 h.2 x hx) f
    filter_upwards [r] with t ht
    have a : (fun y : ℝ => x.1 t ^ ((e.P - 1) / 2) *
        (physicalSystem e.toGlobal).G (t-y) * x.2 y ^ ((e.Q-1)/2) * f y) =ᵐ[volume]
        fun y => Function.swap (kernel e x) t y * f y := by
      filter_upwards [volume.ae_ne t] with y hy
      rw [kernel_eq h ho (sub_ne_zero.mpr (Ne.symm hy))]
      rfl
    exact ⟨ht.1.congr a,ht.2.trans (integral_congr_ae a)⟩
  · rw [eq,← LeftEdge.adjoint_numbers D.C 1]
    exact Compactness.radialData_singularValue_one_sq D
  · rw [eq,← LeftEdge.adjoint_numbers D.C 2]
    exact Compactness.radialData_singularValue_two_sq D

private theorem adjoint_index (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    (small : e.Q ≤ 1) {x : Pair} (hx : normalized e x) {T : Operator}
    (r : hasKernel T (Function.swap (kernel e x))) (k : ℕ) :
    radialIndex e x k ↔ Index T (threshold e) k := by
  obtain ⟨p,d⟩ := sublinear_data e.toGlobal h.1 h.2 ho small
  have s := d x ((normalized_iff h ho).mp hx)
  have j := p.joint s
  have eq {A : Operator} (a : hasKernel A (kernel e x)) :
      ∀ m, T.singularValue m = A.singularValue m := by
    have adj : (ContinuousLinearMap.adjoint A) = T := by
      ext1 f
      exact transpose_ground (K := kernel e x) a j.measK j.pk ((r f).mono fun _ ht => ht.2)
    rw [← adj]
    exact LeftEdge.adjoint_numbers A
  rw [radialIndex_iff]
  constructor
  · rintro ⟨A,a,i⟩
    exact ⟨fun m hm => (eq a m).symm ▸ i.high m hm,by rw [eq a]; exact i.low⟩
  · intro i
    obtain ⟨A,a⟩ := p.operator s
    exact ⟨A,a,fun m hm => by rw [← eq a m]; exact i.high m hm,
      by rw [← eq a k]; exact i.low⟩

/-- Uniform convergence on an energy sublevel entails convergence of energy
and operator norm convergence. -/
theorem strong_on_sublevel (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1)
    {x : ℕ → Pair} {z : Pair} {R : ℝ}
    (mem : ∀ i, normalized e (x i)) (en : ∀ i, mass e (x i) ≤ R)
    (l : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => mass e (x i)) atTop (𝓝 (mass e z)) ∧
    ∃ (T : ℕ → Operator) (A : Operator),
      (∀ i, hasKernel (T i) (Function.swap (kernel e (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ Tendsto T atTop (𝓝 A) ∧ IsCompactOperator A := by
  obtain ⟨p,d⟩ := sublinear_data e.toGlobal h.1 h.2 ho small
  have s (i) := d (x i) ((normalized_iff h ho).mp (mem i))
  obtain ⟨δ,pδ,f⟩ := p.median_hit
  have q (i) : Joint.S e.P (x i).1 ≤ max (R / area n) 1 := by
    refine le_max_of_le_left ((le_div_iff₀ (area_pos e.hn)).mpr ?_)
    rw [mul_comm]
    exact en i
  obtain ⟨_,u,v⟩ := p.strong (x := x) (zero_lt_one.trans_le (le_max_right _ _)) pδ
    s (fun i => f _ _ (s i) (mem i).2.2.1) q l
  exact ⟨u.const_mul (area n),v⟩

/-- Every finite index sublevel is compact, including its boundary where
a singular value can land on the dilation threshold. -/
theorem compact_index (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1)
    (m : ℕ) :
    IsCompact {x : Pair | normalized e x ∧ ∃ k ≤ m, radialIndex e x k} := by
  obtain ⟨A,p,_,_,d⟩ := index_energy h ho small
  apply IsSeqCompact.isCompact
  intro x hx
  have en (i) : mass e (x i) ≤ A*m := by
    obtain ⟨k,b,r⟩ := (hx i).2
    obtain ⟨u,a,_,w,_⟩ := d _ (hx i).1
    rw [radialIndex_unique a r] at w
    exact w.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) p.le)
  obtain ⟨z,hz,φ,sm,l⟩ := (compact_energy h ho small (A*m)).tendsto_subseq
    (x := x) (fun i => ⟨(hx i).1,en i⟩)
  obtain ⟨_,T,B,r,a,t,_⟩ := strong_on_sublevel h ho small
    (x := x ∘ φ) (fun i => (hx (φ i)).1) (fun i => en (φ i)) l
  have b (i : ℕ) : ((T i).singularValue m : ℝ) ≤ threshold e := by
    obtain ⟨k,u,w⟩ := (hx (φ i)).2
    have j := (adjoint_index h ho small (hx (φ i)).1 (r i) k).mp w
    exact (NNReal.coe_le_coe.mpr ((T i).antitone_singularValue u)).trans j.low
  obtain ⟨k,u,w⟩ := index_limit t b
  exact ⟨z,⟨hz.1,k,u,(adjoint_index h ho small hz.1 a k).mpr w⟩,φ,sm,l⟩

/-- A canonical count obtained from the strict singular threshold. It is
only evaluated on normalized solutions in the compactness theorem. -/
def count (e : BareExponents n) (x : Pair) : ℕ :=
  sInf {k | radialIndex e x k}

theorem count_eq {x : Pair} {k : ℕ} (d : radialIndex e x k) : count e x = k := by
  have eq : {j | radialIndex e x j} = {k} :=
    Set.ext fun j => ⟨fun hj => radialIndex_unique hj d,fun hj => (Set.mem_singleton_iff.mp hj).symm ▸ d⟩
  rw [count,eq,csInf_singleton]

theorem count_spec (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1)
    {x : Pair} (hx : normalized e x) :
    radialIndex e x (count e x) ∧ 1 ≤ count e x := by
  obtain ⟨_,_,_,_,d⟩ := index_energy h ho small
  obtain ⟨_,i,p,_⟩ := d _ hx
  rw [count_eq i]
  exact ⟨i,p⟩

theorem bounded_index (h : IsUnweightedSymmetric e) (ho : e.α < 2) (small : e.Q ≤ 1)
    {x : ℕ → Pair} {m : ℕ} (mem : ∀ i, normalized e (x i))
    (b : ∀ i, count e (x i) ≤ m) :
    ∃ z : Pair, normalized e z ∧ count e z ≤ m ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) ∧
      Tendsto (fun j => mass e (x (φ j))) atTop (𝓝 (mass e z)) ∧
      ∃ (T : ℕ → Operator) (A : Operator),
        (∀ i, hasKernel (T i) (Function.swap (kernel e (x (φ i))))) ∧
        hasKernel A (Function.swap (kernel e z)) ∧ Tendsto T atTop (𝓝 A) ∧
        IsCompactOperator A := by
  obtain ⟨z,hz,φ,sm,l⟩ := bounded_index_of_fiber e.toGlobal h.1 h.2 ho small (count e)
    (fun _ hx => radialIndex_iff.mp (count_spec h ho small ((normalized_iff h ho).mpr hx)).1)
    (z := x) (fun i => (normalized_iff h ho).mp (mem i)) b
  have mb (i) : x (φ i) ∈ {u : Pair | normalized e u ∧ ∃ k ≤ m, radialIndex e u k} :=
    ⟨mem _,_,b _,(count_spec h ho small (mem _)).1⟩
  obtain ⟨_,k,u,r⟩ := (compact_index h ho small m).isClosed.mem_of_tendsto l
    (Eventually.of_forall mb)
  refine ⟨z,(normalized_iff h ho).mpr hz,(count_eq r).trans_le u,φ,sm,l,?_⟩
  obtain ⟨A,p,_,_,q⟩ := index_energy h ho small
  apply strong_on_sublevel h ho small (R := A*m) (x := x ∘ φ) (fun i => mem _) _ l
  intro i
  obtain ⟨j,w,_,a,_⟩ := q _ (mem (φ i))
  exact a.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((count_eq w).symm.trans_le (b _))) p.le)

/-- Transposition keeps the smaller exponent on the right whenever needed. -/
def orient (e : BareExponents n) := if e.Q ≤ 1 then e else e.swap

def left (e : BareExponents n) (U V : Space n → ℝ) := if e.Q ≤ 1 then U else V
def right (e : BareExponents n) (U V : Space n → ℝ) := if e.Q ≤ 1 then V else U

private theorem orient_data (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    (s : min e.P e.Q ≤ 1) :
    IsUnweightedSymmetric (orient e) ∧ (orient e).α < 2 ∧ (orient e).Q ≤ 1 := by
  rw [orient]
  split
  · exact ⟨h,ho,‹_›⟩
  · exact ⟨⟨h.2,h.1⟩,ho,(min_le_iff.mp s).resolve_right ‹_›⟩

private theorem orient_sol {U V : Space n → ℝ} (sol : IsBarePotentialSystem e U V) :
    IsBarePotentialSystem (orient e) (left e U V) (right e U V) := by
  unfold orient left right
  split
  · exact sol
  · obtain ⟨p,u,v,r,w⟩ := sol
    exact ⟨p.mono fun _ a => a.symm,v,u,w,r⟩

def centered (e : BareExponents n) (x : Pair) (U V : Space n → ℝ) :=
  representsPair (orient e) x (left e U V) (right e U V)

theorem centered_exists (h : IsUnweightedSymmetric e) (ho : e.α < 2) (s : min e.P e.Q ≤ 1)
    {U V : Space n → ℝ} (sol : IsBarePotentialSystem e U V) :
    ∃ x, centered e x U V := by
  obtain ⟨a,b,_⟩ := orient_data h ho s
  exact normalize_solution _ a b (orient_sol sol)

theorem centered_mass (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    {x : Pair} {U V : Space n → ℝ} (r : centered e x U V) :
    energy e U = mass (orient e) x ∧ (∫ y, V y ^ (e.Q+1)) = mass (orient e) x := by
  unfold centered orient left right at r
  unfold orient
  split
  · rename_i a
    rw [ite_eq_left a,ite_eq_left a,ite_eq_left a] at r
    exact ⟨(energy_eq_mass h ho r).1,(energy_eq_mass h ho r).2.1⟩
  · rename_i a
    rw [ite_eq_right a,ite_eq_right a,ite_eq_right a] at r
    have d := energy_eq_mass (e := e.swap) ⟨h.2,h.1⟩ ho r
    exact ⟨d.2.1,d.1⟩

/-- Both orientations, with constants chosen before the solution or its center. -/
theorem energy_index_equivalence (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    (s : min e.P e.Q ≤ 1) :
    ∃ A > 0, ∃ B > 0, ∀ (U V : Space n → ℝ), IsBarePotentialSystem e U V →
      (∃ x, centered e x U V) ∧
      ∀ x, centered e x U V →
        let m := count (orient e) x
        radialIndex (orient e) x m ∧ 1 ≤ m ∧ energy e U ≤ A*m ∧ (m:ℝ) ≤ B*energy e U := by
  obtain ⟨a,b,c⟩ := orient_data h ho s
  obtain ⟨A,p,B,q,d⟩ := index_energy a b c
  refine ⟨A,p,B,q,fun U V sol => ⟨centered_exists h ho s sol,fun x hx => ?_⟩⟩
  obtain ⟨k,u,t,v,w⟩ := d x hx.1
  dsimp only
  rw [count_eq u,(centered_mass h ho hx).1]
  exact ⟨u,t,v,w⟩

/-- The bounded-index hypothesis in terms of the input potentials alone. -/
def indexAtMost (e : BareExponents n) (U V : Space n → ℝ) (m : ℕ) :=
  ∃ x : Pair, centered e x U V ∧ ∃ k ≤ m, radialIndex (orient e) x k

theorem bounded_index_compactness (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    (s : min e.P e.Q ≤ 1) {U V : ℕ → Space n → ℝ} {m : ℕ}
    (b : ∀ i, indexAtMost e (U i) (V i) m) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → Pair) (z : Pair), StrictMono φ ∧
      (∀ j, centered e (x j) (U (φ j)) (V (φ j))) ∧
      normalized (orient e) z ∧ (∃ k ≤ m, radialIndex (orient e) z k) ∧
      IsBarePotentialSystem (orient e) (radial (orient e).a z.1) (radial (orient e).b z.2) ∧
      Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun j => energy e (U (φ j))) atTop (𝓝 (mass (orient e) z)) ∧
      ∃ (T : ℕ → Operator) (A : Operator),
        (∀ i, hasKernel (T i) (Function.swap (kernel (orient e) (x i)))) ∧
        hasKernel A (Function.swap (kernel (orient e) z)) ∧ Tendsto T atTop (𝓝 A) ∧
        IsCompactOperator A := by
  obtain ⟨a,p,c⟩ := orient_data h ho s
  choose w hw k u r using b
  obtain ⟨z,hz,v,φ,sm,l,t,q⟩ := bounded_index a p c (x := w) (m := m)
    (fun i => (hw i).1) (fun i => (count_eq (r i)).trans_le (u i))
  exact ⟨φ,w ∘ φ,z,sm,fun j => hw _,hz,⟨_,v,(count_spec a p c hz).1⟩,
    normalized_solves a p hz,l,t.congr (fun j => (centered_mass h ho (hw _)).1.symm),q⟩

/-! ## Dilation and classification without a choice of spectral representation -/

theorem third_mode_alternative (h : IsUnweightedSymmetric e) (ho : e.α < 2)
    {x : Pair} (hx : normalized e x) :
    ∃ T : Operator, hasKernel T (Function.swap (kernel e x)) ∧
      ((e.P*e.Q * (approximationNumber T 1 : ℝ)^2 = 1 ∧ e.P*e.Q * (approximationNumber T 2 : ℝ)^2 < 1 ∧
        RadialMorseTest e (radial e.a x.1) (radial e.b x.2)) ∨
        1 ≤ e.P*e.Q * (approximationNumber T 2 : ℝ)^2) := by
  have f := (normalized_iff h ho).mp hx
  have p := physical_params e.toGlobal h.1 h.2 ho
  have dec := decreasing e.toGlobal h.1 h.2 x f
  let D := radialOfFiber e.toGlobal ho.le f dec
  let L := radialLaw_of_fiber e.toGlobal ho.le f dec
  obtain ⟨T,r,_,u,v⟩ := spectrum h ho f
  obtain ⟨g,ng,gd⟩ := p.dilation (rows_of_fiber f dec) L
  refine ⟨T,r,?_⟩
  rw [approximation_eq,approximation_eq,u,v]
  have pq := e.PQ_gt_one
  rcases D.occurrence (zero_lt_one.trans pq) pq.ne' ng gd with m | m
  · refine Or.inl ⟨m,D.morse_gap (zero_lt_one.trans pq) m,?_⟩
    apply (BareBridge.hasRadialMorseOne_iff_bare _ _ _).mp
    rw [← pair_eq h x]
    exact Unconditional.hasRadialMorseOne_of_radialLaw_second e.toGlobal f D L rfl m.le
  · exact Or.inr m

/-- A nonoptimal positive solution has a third radial mode at or above
threshold. All centers and dilation parameters are recovered here. -/
theorem classification_obstruction (h : IsUnweightedSymmetric e) (ho : e.α < 2) :
    ∃ U₀ V₀ F G : Space n → ℝ, IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U₀ V₀ F G ∧
      ∀ U V, IsBarePotentialSystem e U V → ¬ SamePotentialOrbit e U₀ V₀ U V →
        ∃ (x : Pair) (T : Operator), representsPair e x U V ∧
          hasKernel T (Function.swap (kernel e x)) ∧ 1 ≤ e.P*e.Q*(approximationNumber T 2 : ℝ)^2 := by
  obtain ⟨u,v,f,g,a,b,c,_,d,_⟩ := BareBridge.bare_theorem_1_unweighted e ho.le h
  refine ⟨u,v,f,g,a,b,c,fun U V sol ne => ?_⟩
  obtain ⟨x,hx⟩ := normalize_solution e h ho sol
  obtain ⟨T,r,m|m⟩ := third_mode_alternative h ho hx.1
  · have s := d _ _ (normalized_solves h ho hx.1) m.2.2
    exact (ne ((samePotentialOrbit_iff_global_orbit e _ _ _ _).mpr
      (BareBridge.orbit_trans e.toGlobal ((samePotentialOrbit_iff_global_orbit e _ _ _ _).mp s)
        ((samePotentialOrbit_iff_global_orbit e _ _ _ _).mp hx.2)))).elim
  · exact ⟨x,T,hx,r,m⟩

/-! ## The edge source, including the origin -/

/-- Restore the value at the origin separately. In particular taking the log
of the radius never identifies zero radius with unit radius. -/
def atRadius (f : ℝ → ℝ) (r : ℝ) := if r = 0 then 1 else f (log r)
def source (n : ℕ) (f : ℝ → ℝ) (x : Space n) := atRadius f ‖x‖

private theorem atRadius_anti {f : ℝ → ℝ} (a : Antitone f) (u : ∀ t, f t ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : atRadius f y ≤ atRadius f x := by
  rcases hx.eq_or_lt with r | r
  · subst x
    simp only [atRadius,ite_true]
    split
    · exact le_rfl
    · exact u _
  rw [atRadius,atRadius,ite_eq_right r.ne',ite_eq_right (r.trans_le h).ne']
  exact a (log_le_log r h)

private theorem source_log_integral (hn : 1 ≤ n) (f : ℝ → ℝ) :
    (∫ y, source n f y) = ∫ t, exp ((n:ℝ)*t) * (area n * f t) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold source
  rw [integral_radial_log (atRadius f)]
  change area n * _ = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [atRadius,ite_eq_right (exp_pos t).ne',log_exp,mul_left_comm]

private theorem source_log_dist (hn : 1 ≤ n) (f g : ℝ → ℝ) :
    (∫ y, ‖source n f y - source n g y‖) =
    ∫ t, ‖exp ((n:ℝ)*t)*(area n*f t) - exp ((n:ℝ)*t)*(area n*g t)‖ := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold source
  rw [integral_radial_log (fun r => ‖atRadius f r - atRadius g r‖)]
  change area n * _ = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [atRadius,atRadius,ite_eq_right (exp_pos t).ne',ite_eq_right (exp_pos t).ne',
    log_exp,← mul_sub,← mul_sub,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (area_pos hn).le,mul_left_comm]

/-- Monotonicity in radius makes pointwise convergence locally uniform when
the limiting profile is continuous up to the center. -/
private theorem radial_uniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (a : ∀ i, Antitone (F i)) (b : ∀ i t, F i t ≤ 1)
    (c : Continuous f) (o : Tendsto f atBot (𝓝 1))
    (l : ∀ t, Tendsto (fun j => F j t) atTop (𝓝 (f t))) :
    Continuous (source n f) ∧ TendstoLocallyUniformly (fun j => source n (F j))
      (source n f) atTop := by
  have cont (r : ℝ) (pr : 0 < r) : ContinuousAt (atRadius f) r := by
    have t : ContinuousAt (fun s => f (log s)) r := c.continuousAt.comp
      (continuousAt_log pr.ne')
    refine t.congr ?_
    filter_upwards [lt_mem_nhds pr] with x hx
    exact (ite_eq_right (show x ≠ 0 from ne_of_gt hx)).symm
  have unit : Tendsto (atRadius f) (𝓝[>] 0) (𝓝 (atRadius f 0)) := by
    rw [atRadius,ite_eq_left rfl]
    refine (o.comp tendsto_log_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ite_eq_right (show s ≠ 0 from ne_of_gt hs)).symm
  have cf : Continuous (source n f) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    rcases (norm_nonneg y).eq_or_lt with h | h
    · have z : ContinuousWithinAt (atRadius f) (Ici 0) 0 := by
        rw [← Ioi_insert,continuousWithinAt_insert_self]
        exact unit
      have w : Tendsto (fun x : Space n => ‖x‖) (𝓝 y) (𝓝[Ici 0] ‖y‖) := tendsto_nhdsWithin_iff.mpr
        ⟨continuous_norm.continuousAt,Eventually.of_forall fun x => norm_nonneg x⟩
      have h' : ContinuousWithinAt (atRadius f) (Ici 0) ‖y‖ := by rw [← h]; exact z
      exact h'.tendsto.comp w
    · exact (cont _ h).comp continuous_norm.continuousAt
  refine ⟨cf,tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_⟩
  let p := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hx : Tendsto (fun y : ℕ × Space n => ‖y.2‖) p (𝓝 ‖x‖) := tendsto_snd.norm
  have lim : Tendsto (fun y : ℕ × Space n => source n (F y.1) y.2) p (𝓝 (source n f x)) := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      have t : Tendsto (atRadius f) (𝓝[>] ‖x‖) (𝓝 (atRadius f ‖x‖)) := by
        rcases (norm_nonneg x).eq_or_lt with h|h
        · rw [← h]; exact unit
        · exact (cont _ h).continuousWithinAt
      obtain ⟨r,lt,hr⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] ‖x‖, ‖x‖ < r from self_mem_nhdsWithin) (t.eventually (lt_mem_nhds hz))).exists
      have e : ‖x‖ < r := lt
      rw [atRadius,ite_eq_right ((norm_nonneg x).trans_lt e).ne'] at hr
      filter_upwards [hx.eventually (gt_mem_nhds e),
        ((l (log r)).comp (tendsto_fst (g := 𝓝 x))).eventually (lt_mem_nhds hr)] with y hy hu
      have le := atRadius_anti (a y.1) (b y.1) (norm_nonneg y.2) hy.le
      rw [atRadius,ite_eq_right ((norm_nonneg x).trans_lt e).ne'] at le
      exact lt_of_lt_of_le hu le
    · intro z hz
      rcases (norm_nonneg x).eq_or_lt with h|h
      · simp only [source,atRadius,← h,ite_true] at hz
        refine Eventually.of_forall fun y => ?_
        unfold source atRadius
        split
        · exact hz
        · exact (b _ _).trans_lt hz
      have t := (cont _ h).tendsto.mono_left (nhdsWithin_le_nhds
        (s := Iio ‖x‖) (a := ‖x‖))
      obtain ⟨r,lt,pr,hr⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[<] ‖x‖, r < ‖x‖ from self_mem_nhdsWithin)
        (Eventually.and (show ∀ᶠ y in 𝓝[<] ‖x‖, 0 < y from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)) (t.eventually (gt_mem_nhds hz)))).exists
      have e : r < ‖x‖ := lt
      have j : 0 < r := pr
      rw [atRadius,ite_eq_right j.ne'] at hr
      filter_upwards [hx.eventually (lt_mem_nhds e),
        ((l (log r)).comp (tendsto_fst (g := 𝓝 x))).eventually (gt_mem_nhds hr)] with y hy hu
      have le := atRadius_anti (a y.1) (b y.1) j.le hy.le
      rw [atRadius,atRadius,ite_eq_right j.ne',ite_eq_right (j.trans hy).ne'] at le
      rw [source,atRadius,ite_eq_right (j.trans hy).ne']
      exact lt_of_le_of_lt le hu
  exact (((cf.tendsto x).comp (tendsto_snd (f := atTop))).prodMk_nhds lim).mono_right
    (nhds_le_uniformity _)

section Selection
variable {α q C δ : ℝ} {d : Shells n α q (area n)} (s : d.Selection C δ)

private theorem endpoint_unit : Tendsto s.f atBot (𝓝 1) := by
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  let v := fun x => s.B x ^ q
  have c : Continuous v := (Real.continuous_rpow_const d.hq.le).comp s.contB
  have bound (x) : ‖v x‖ ≤ M * exp (α * min x 0) :=
    le_of_tendsto (s.limS x).norm (Eventually.of_forall fun j =>
      (b _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg (d.pe _).le (le_max_right _ _)))) p.le))
  have cap (x) : ‖v x‖ ≤ M := (bound x).trans (mul_le_of_le_one_right p.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.hp.le (min_le_right _ _))))
  have ev : Tendsto (fun x : ℝ => M * exp (α * x)) atBot (𝓝 0) := by
    simpa only [mul_zero] using! (tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos d.hp).mpr (tendsto_id (α := ℝ) (x := atBot)))).const_mul M
  have v0 : Tendsto v atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ev
      (fun _ => norm_nonneg _) (fun t => (bound t).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (min_le_left _ _) d.hp.le)) p.le))
  have u : Tendsto (LeftEdge.prim v) atBot (𝓝 0) := by
    have i := (prim_cost d.hp p.le c.measurable bound 0).1
    have j := (integrable_indicator_iff measurableSet_Iio).mpr i
    have l := tendsto_integral_filter_of_dominated_convergence
      (F := fun t : ℝ => (Iio t).indicator v) (f := fun _ => (0:ℝ)) (l := atBot)
      (fun x => ‖(Iio (0:ℝ)).indicator v x‖)
      (Eventually.of_forall fun t => (c.measurable.indicator measurableSet_Iio).aestronglyMeasurable)
      (by
        filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
        exact ae_of_all _ fun x => by
          by_cases y : x < t
          · rw [indicator_of_mem (mem_Iio.mpr y),indicator_of_mem (mem_Iio.mpr (y.trans_le ht))]
          · rw [indicator_of_notMem (mt mem_Iio.mp y),norm_zero]
            exact norm_nonneg _)
      j.norm (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_le_atBot x] with t ht
        exact (indicator_of_notMem (mt mem_Iio.mp (not_lt.mpr ht)) v).symm))
    simpa only [integral_indicator measurableSet_Iio,integral_zero,LeftEdge.prim] using! l
  let g := LeftEdge.residual (LeftEdge.seriesLag n α ((n:ℝ)-α) 0)
  have w : Tendsto (LeftEdge.conv g v) atBot (𝓝 0) := by
    have l := tendsto_integral_filter_of_dominated_convergence
      (F := fun t z : ℝ => g z * v (t-z)) (f := fun _ => (0:ℝ)) (l := atBot)
      (fun z => ‖g z‖ * M)
      (Eventually.of_forall fun t => d.err.aestronglyMeasurable.mul
        (c.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (cap _) (norm_nonneg _))
      (d.err.norm.mul_const M) (ae_of_all _ fun z => by
        simpa only [mul_zero,Function.comp_apply,id_eq,sub_eq_add_neg] using!
          (v0.comp (tendsto_atBot_add_const_right _ (-z) tendsto_id)).const_mul (g z))
    simpa only [integral_zero,LeftEdge.conv] using! l
  have t : Tendsto s.Φ atBot (𝓝 0) := by
    simpa only [neg_zero,zero_add,mul_zero] using! (u.neg.add w).const_mul ((n:ℝ)*(q+1))
  exact (show Tendsto (fun x => exp (s.Φ x)) atBot (𝓝 1) by simpa using t.rexp).congr
    (fun x => (s.identify x).2.symm)

private theorem selected_source :
    let F := fun j => source n (fun t => d.w (s.φ j) t ^ d.P (s.φ j))
    let f := source n s.f
    Continuous f ∧ f 0 = 1 ∧ (∀ y, 0 < f y) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → f y ≤ f x) ∧ Integrable f ∧ (∫ y, f y) = 1 ∧
      (∀ j, Integrable (F j)) ∧ TendstoLocallyUniformly F f atTop ∧
      Tendsto (fun j => eLpNorm (F j - f) 1 volume) atTop (𝓝 0) := by
  intro F f
  have hn : 1 ≤ n := by exact_mod_cast d.pn
  have a (j) : Antitone (fun t => d.w (s.φ j) t ^ d.P (s.φ j)) :=
    fun _ _ l => rpow_le_rpow (d.pw _ _).le (d.anti _ l) (d.pp _).le
  have b (j t) : d.w (s.φ j) t ^ d.P (s.φ j) ≤ 1 :=
    Real.rpow_le_one (d.pw _ _).le (d.upper _ _) (d.pp _).le
  obtain ⟨c,l⟩ := radial_uniform (n := n) a b s.cont (endpoint_unit s) s.lim
  have mass₀ : (∫ y, f y) = 1 := (source_log_integral hn s.f).trans s.mass
  have i : Integrable f := by
    by_contra v
    exact zero_ne_one ((integral_undef v).symm.trans mass₀)
  have j (k) : Integrable (F k) := by
    by_contra v
    have t : 0 < ∫ z, d.R (s.φ k) z := by
      simpa only [setIntegral_univ] using Hardy.integral_pos_on (s := univ) (by simp)
        (s.tail.int s.pd (s.φ k)).integrableOn (ae_of_all _ (d.pr (s.φ k)))
    exact t.ne' ((source_log_integral hn _).symm.trans (integral_undef v))
  refine ⟨c,by simp [f,source,atRadius],?_,fun x _ l =>
    atRadius_anti s.anti (fun t => (s.range t).2) (norm_nonneg x) l,i,mass₀,j,l,?_⟩
  · intro y
    unfold f source atRadius
    split
    · exact one_pos
    · exact s.pos _
  · have t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp s.ctrl.limit.2.2.2
    rw [ENNReal.ofReal_zero] at t
    refine t.congr fun k => ?_
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm ((j k).sub i)]
    exact congrArg ENNReal.ofReal (source_log_dist hn _ _).symm

end Selection

/-! The endpoint equation in log radius. The residual removes precisely the
constant half-line term of the unweighted angular kernel. -/

def edgeRho (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := exp ((n:ℝ)*t) * (area n * f t)

def edgeLag (n : ℕ) (α : ℝ) := lagSeries n α ((n:ℝ)-α) 0

def edgeRest (n : ℕ) (α z : ℝ) := edgeLag n α z - (if z < 0 then 1 else 0)

def edgeB (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ z, edgeLag n α z * edgeRho n f (t+z)

def edgeEquation (n : ℕ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  let q := α/((n:ℝ)-α)
  let B := edgeB n α f
  ∀ t, log (f t) = (n:ℝ)*(q+1) *
    (-(∫ x in Iio t, B x ^ q) + ∫ z, edgeRest n α z * B (t-z) ^ q)

def outMeasure (n : ℕ) (f : ℝ → ℝ) :=
  (volume.withDensity (fun t => ENNReal.ofReal (edgeRho n f t))).map Real.exp

def inMeasure (n : ℕ) (α : ℝ) (f : ℝ → ℝ) :=
  let q := α/((n:ℝ)-α)
  (volume.withDensity (fun t => ENNReal.ofReal (edgeB n α f t ^ (q+1)))).map Real.exp

def angularMean (n : ℕ) (α r s : ℝ) : ℝ :=
  s ^ (-((n:ℝ)-α)) *
    ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n : ℝ)-α)/2) *
      (ascPochhammer ℝ j).eval (1-α/2)) /
      ((ascPochhammer ℝ j).eval ((n : ℝ)/2) * (j.factorial : ℝ)) * (r/s)^(2*j)

def edgePotential (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  exp (-((n:ℝ)-α) * log r) * edgeB n α f (log r)

def edgeKernel (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (r s : ℝ) :=
  (if r < s then angularMean n α r s else angularMean n α s r) / edgePotential n α f s

abbrev EdgeOperator (n : ℕ) (α : ℝ) (f : ℝ → ℝ) :=
  Lp ℝ 2 (inMeasure n α f) →L[ℝ] Lp ℝ 2 (outMeasure n f)

/-- The action on bounded data supported in a finite radial interval,
with the output constant fixed by its mean. -/
def edgeAction (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (T : EdgeOperator n α f) : Prop :=
  let q := α/((n:ℝ)-α)
  let c := √((n:ℝ)*(q+1)*q)
  (∀ u, (∫ r, T u r ∂outMeasure n f) = 0) ∧
    ∀ u : Lp ℝ 2 (inMeasure n α f),
      (∃ b C : ℝ, ∀ᵐ y ∂inMeasure n α f, ‖u y‖ ≤ C ∧ (y ∉ Iio b → u y = 0)) →
      ∃ a : ℝ, T u =ᵐ[outMeasure n f]
        fun r => c * (∫ y, edgeKernel n α f r y * u y ∂inMeasure n α f) - a

/-- Joint conclusion for the source and the second singular number of the
projected limit. The limit operator acts between the two displayed measures.
The source mass and logarithmic Euler equation are properties of the output. -/
def edgeConvergence (n : ℕ) (α : ℝ) (F : ℕ → Space n → ℝ) (g : ℕ → ℝ)
    (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ Antitone f ∧ Tendsto f atBot (𝓝 1) ∧
  edgeEquation n α f ∧
  (∀ᵐ t, HasDerivAt (edgeB n α f) (edgeRho n f t +
    ∫ z, edgeRest n α z * deriv (edgeRho n f) (t+z)) t) ∧
  Continuous (source n f) ∧ source n f 0 = 1 ∧ (∀ y, 0 < source n f y) ∧
  (∀ x y, ‖x‖ ≤ ‖y‖ → source n f y ≤ source n f x) ∧
  Integrable (source n f) ∧ (∫ y, source n f y) = 1 ∧ (∀ j, Integrable (F j)) ∧
  TendstoLocallyUniformly F (source n f) atTop ∧
  Tendsto (fun j => eLpNorm (F j - source n f) 1 volume) atTop (𝓝 0) ∧
  ∃ (M : EdgeOperator n α f) (A : ℕ → EdgeOperator n α f),
    edgeAction n α f M ∧ ‖M‖ = 1 ∧ IsCompactOperator M ∧
    (∀ j, g j = (approximationNumber (A j) 1 : ℝ)^2) ∧ Tendsto A atTop (𝓝 M) ∧
    Tendsto g atTop (𝓝 ((approximationNumber M 1 : ℝ)^2)) ∧ (approximationNumber M 1 : ℝ)^2 < 1

section Edge
variable {α C δ : ℝ} {g : ℕ → ℝ}
    {d : Shells n α (Cylinder.endpoint n α) (area n)}

private theorem selected_edge (s : d.Selection C δ) (L : d.Laws g) :
    edgeConvergence n α (fun j => source n (fun t => d.w (s.φ j) t ^ d.P (s.φ j)))
      (g ∘ s.φ) s.f := by
  obtain ⟨c,u,p,b,i,m,j,l,w⟩ := selected_source s
  have eq : edgeEquation n α s.f := by
    intro t
    exact (congrArg log (s.identify t).2).trans (log_exp _)
  let J := s.family L
  let M := J.limitOp
  have cv := J.convergence
  have unit : ‖M‖ = 1 := tendsto_nhds_unique cv.1.norm
    (tendsto_const_nhds.congr (fun j => (s.finite L j).values.1.symm))
  have rows := J.centered_rows (W := s.W) (B := s.B) (V := s.V)
    (continuous_const.mul s.cont) rfl (s.output L) rfl s.contB s.posB d.hq
    (fun t _ => s.Vpos t) (fun t => (congrFun s.Vscale t).symm) (s.input L)
  let _ := s.prob
  have z := J.centered (LeftEdge.chart_constant J (W := s.W)
    (continuous_const.mul s.cont) rfl (s.output L))
  exact ⟨s.smooth,s.anti,endpoint_unit s,eq,s.balance.1,c,u,p,b,i,m,j,l,w,M,J.seq,
    ⟨z,rows⟩,unit,cv.2,fun k => (s.finite L k).values.2,cv.1,(s.edge L).gap⟩

/-- Keep the same selection throughout, including the initial tail cutoff. -/
private theorem shells_edge (L : d.Laws g) (r : d.Regular) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      edgeConvergence n α (fun j => source n (fun t => d.w (φ j) t ^ d.P (φ j)))
        (g ∘ φ) f := by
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
  exact ⟨ψ ∘ s.φ,m.comp s.strict,s.f,selected_edge s l⟩

private theorem points_edge (x : ℕ → Point n α)
    (l : Tendsto (fun i => (x i).p.P) atTop atTop) :
    let z := fun i => (x i).params.cylinder (x i).rows
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      edgeConvergence n α (fun j => source n (fun t => (z (φ j)).w t ^ (z (φ j)).P))
        (fun j => (x (φ j)).value) f := by
  intro z
  let L := Cylinder.laws z l (fun i => (x i).D)
    (fun i => (x i).params.law (x i).rows (x i).law)
    (fun i => ((x i).params.morse (x i).rows (x i).law (x i).variation).1)
  exact shells_edge L (Cylinder.regular z l)

end Edge

def edgeScale (e : BareExponents n) :=
  (e.a * (e.Q+1) / area n) ^ (1 / (e.P*e.Q-1))

def edgeShift (e : BareExponents n) (U₀ : ℝ) :=
  log (edgeScale e / U₀) / e.a

/-- The shifted, rescaled physical source W^P, with W(0)=1. -/
def rescaledSource (e : BareExponents n) (x : Pair) (U₀ : ℝ) : Space n → ℝ :=
  source n (fun t => (exp (-e.a*t) *
    (x.1 (t + edgeShift e U₀) / edgeScale e)) ^ e.P)

theorem rescaledSource_zero (e : BareExponents n) (x : Pair) (U₀ : ℝ) :
    rescaledSource e x U₀ 0 = 1 := by
  simp [rescaledSource,source,atRadius]

/-- The unit pair restored from the potential solution. -/
def optimizer (e : BareExponents n) (x : Pair) : (Space n → ℝ) × (Space n → ℝ) :=
  let U := radial (n := n) e.a x.1
  let V := radial (n := n) e.b x.2
  let E := energy e U
  (fun z => E ^ (-(1/e.p)) * U z ^ e.P,fun z => E ^ (-(1/e.q)) * V z ^ e.Q)

private theorem optimizer_eq (h : IsUnweightedSymmetric e) (x : Pair) :
    optimizerOfFields e.toGlobal x = optimizer e x := by
  unfold optimizerOfFields
  rw [pair_eq h x]
  rfl

def optimizerProfile (e : BareExponents n) (x : Pair) (F G : Space n → ℝ) :=
  normalized e x ∧ IsBareExtremal e (optimizer e x).1 (optimizer e x).2 ∧
    SameNormalizedOrbit e (optimizer e x).1 (optimizer e x).2 F G

private theorem physical_of_extremal {α : ℝ} {F G : Space n → ℝ}
    (a : e.α = α) (h : IsUnweightedSymmetric e) (ho : α < 2) (o : IsBareExtremal e F G) :
    ∃ y : Physical n α, y.E = e.toGlobal ∧ optimizerProfile e y.x F G := by
  obtain ⟨z,r,p,b⟩ := normalize_extremal e.toGlobal a h.1 h.2
    ((BareBridge.isBareExtremal_iff_global_extremal e _ _).mp o)
  have sol := z.sol
  rw [r] at sol
  rw [optimizer_eq h] at p b
  exact ⟨z,r,(normalized_iff h (a.trans_lt ho)).mpr sol,
    (BareBridge.isBareExtremal_iff_global_extremal e _ _).mpr p,
    (sameNormalizedOrbit_iff_global_orbit e _ _ F G).mpr b⟩

/-- Finite spectral value in a common, unweighted Hilbert space. -/
def scaledThird (e : BareExponents n) (T : Operator) :=
  e.P*e.Q*(approximationNumber T 2 : ℝ)^2

private theorem physical_spectrum {α : ℝ} (ho : α < 2) (z : Physical n α)
    (a : z.E = e.toGlobal) (h : IsUnweightedSymmetric e) :
    ∃ T : Operator, hasKernel T (Function.swap (kernel e z.x)) ∧
      scaledThird e T = z.scaled ho ∧
      e.P*e.Q*(T.singularValue 1 : ℝ)^2 = 1 ∧ scaledThird e T < 1 := by
  have l : e.α < 2 := (show e.toGlobal.α < 2 by rw [← a]; exact z.order.trans_lt ho)
  have f := z.sol
  rw [a] at f
  obtain ⟨T,r,_,u,v⟩ := spectrum h l f
  let p := (z.extremizer ho).point ho
  have m := p.params.morse p.rows p.law p.variation
  have same : (T.singularValue 1 : ℝ)^2 = p.D.second ∧
      (T.singularValue 2 : ℝ)^2 = p.D.third := by
    have law := radialLaw_of_fiber e.toGlobal l.le f (decreasing e.toGlobal h.1 h.2 z.x f)
    have h' : Nonempty (TailsAndChart.RadialLaw p.D (physicalSystem e.toGlobal)
        (TailsAndChart.fields z.x)) := by
      rw [← a]
      exact ⟨p.law⟩
    obtain ⟨j⟩ := h'
    obtain ⟨b,c⟩ := same_spectrum (fiber_regular_and_energy e.toGlobal f).1 law j
    exact ⟨u.trans b,v.trans c⟩
  have b : e.P*e.Q = p.p.P*p.p.Q := by
    change e.P*e.Q = z.E.P*z.E.Q
    rw [a]; rfl
  refine ⟨T,r,?_,?_,?_⟩
  · rw [scaledThird,approximation_eq,b,same.2]; rfl
  · rw [b,same.1]; exact m.1
  · rw [scaledThird,approximation_eq,b,same.2]; exact m.2

/-- Actual profiles and the physical scale selected from the original unit
pairs. Here k=2 is the third singular value in one-based indexing. -/
def edgeExtraction (E : ℕ → BareExponents n) (α : ℝ) (F G : ℕ → Space n → ℝ) :=
  ∃ (x : ℕ → Pair) (U₀ : ℕ → ℝ) (T : ℕ → Operator),
    (∀ i, optimizerProfile (E i) (x i) (F i) (G i) ∧ 0 < U₀ i ∧
      Tendsto (fun t => exp (-(E i).a*t) * (x i).1 t) atBot (𝓝 (U₀ i)) ∧
      hasKernel (T i) (Function.swap (kernel (E i) (x i))) ∧
      (E i).P*(E i).Q*(approximationNumber (T i) 1 : ℝ)^2 = 1 ∧ scaledThird (E i) (T i) < 1) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
      edgeConvergence n α (fun j => rescaledSource (E (φ j)) (x (φ j)) (U₀ (φ j)))
        (fun j => scaledThird (E (φ j)) (T (φ j))) f

/-- Joint subsequential convergence in physical space, for arbitrary
sequences of Euclidean optimizers at the left edge. -/
theorem left_edge_sources {α : ℝ} (ho : α < 2) {E : ℕ → BareExponents n}
    {F G : ℕ → Space n → ℝ} (o : ∀ i, IsBareExtremal (E i) (F i) (G i))
    (a : ∀ i, (E i).α = α) (h : ∀ i, IsUnweightedSymmetric (E i))
    (l : Tendsto (fun i => (E i).p) atTop (𝓝 1)) : edgeExtraction E α F G := by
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
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using l.sub_const 1,
        Eventually.of_forall fun i => sub_pos.mpr (E i).hp⟩
    change Tendsto (fun i => (z i).P) atTop atTop
    simp_rw [ep,BareExponents.P,one_div]
    exact tendsto_inv_nhdsGT_zero.comp v
  obtain ⟨φ,sm,f,b⟩ := points_edge p q
  refine ⟨fun i => (y i).x,fun i => (z i).U,T,fun i =>
    ⟨hyx i,(z i).pU,?_,r i,m i,g i⟩,φ,sm,f,?_⟩
  · have j := (z i).origin
    rw [ea] at j
    exact j
  · change edgeConvergence n α
      (fun j => source n (fun t => (z (φ j)).w t ^ (z (φ j)).P))
      (fun j => (y (φ j)).scaled ho) f at b
    simp_rw [w,← t] at b
    exact b

theorem swap_extremal {F G : Space n → ℝ} (o : IsBareExtremal e F G) :
    IsBareExtremal e.swap G F := by
  obtain ⟨⟨a,b,c,d⟩,p,q⟩ := (BareBridge.isBareExtremal_iff_global_extremal e F G).mp o
  refine (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
    ⟨⟨b,a,d,c⟩,p.mono fun _ h => h.symm,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,i,j⟩
  have r := q (v,u) ⟨hv,hu,j,i⟩
  unfold Global.Exponents.pairing at r
  rw [Unconditional.pairing_adjoint e.toGlobal hv hu,
    Unconditional.pairing_adjoint e.toGlobal a b] at r
  exact r

theorem right_edge_sources {α : ℝ} (ho : α < 2) {E : ℕ → BareExponents n}
    {F G : ℕ → Space n → ℝ} (o : ∀ i, IsBareExtremal (E i) (F i) (G i))
    (a : ∀ i, (E i).α = α) (h : ∀ i, IsUnweightedSymmetric (E i))
    (l : Tendsto (fun i => (E i).q) atTop (𝓝 1)) :
    edgeExtraction (fun i => (E i).swap) α G F :=
  left_edge_sources ho (fun i => swap_extremal (o i)) a (fun i => ⟨(h i).2,(h i).1⟩) l

/-- Uniform bound over the entire branch in the same coordinates as
the source theorem, including the normalization of the dilation mode. -/
theorem uniform_third_gap (n : ℕ) {α : ℝ} (ho : α < 2) :
    ∃ b < (1 : ℝ), ∀ (E : BareExponents n) (F G : Space n → ℝ),
      E.α = α → IsUnweightedSymmetric E → IsBareExtremal E F G →
      ∃ (x : Pair) (T : Operator), optimizerProfile E x F G ∧
        hasKernel T (Function.swap (kernel E x)) ∧
        E.P*E.Q*(approximationNumber T 1 : ℝ)^2 = 1 ∧ scaledThird E T ≤ b := by
  refine ⟨_,Physical.uniform ho n,?_⟩
  intro E F G a h o
  obtain ⟨y,hy,z⟩ := physical_of_extremal a h ho o
  obtain ⟨T,r,t,u,v⟩ := physical_spectrum ho y hy h
  refine ⟨_,T,z,r,u,?_⟩
  rw [t]
  exact le_csSup ⟨1,by rintro _ ⟨w,rfl⟩; exact (((w.extremizer ho).point ho).gap).le⟩
    (mem_range_self y)

/-! ## The small-weight variational quantities -/

def pin (m : Space n → ℝ) (v : Space n) (h : ℝ) :=
  ∫ x, m x * log (‖x + h • v‖ / ‖x‖)

def dilation (m : Space n → ℝ) (r : ℝ) (x : Space n) :=
  (r^n)⁻¹ * m (r⁻¹ • x)

def transAt (m : Space n → ℝ) (v : Space n) (h r : ℝ) :=
  ∫ x, (√(m (x - h • v)) - √(dilation m r x))^2

/-- Squared two-slot distance to the common dilation orbit. -/
def transCost (m w : Space n → ℝ) (v : Space n) (h : ℝ) :=
  sInf ((fun r => transAt m v h r + transAt w v h r) '' Ioi 0)

def q_w (m w : Space n → ℝ) (v : Space n) (b h : ℝ) :=
  (b * pin m v h + (1-b) * pin w v h) / transCost m w v h

def unitInputs (e : BareExponents n) (f g : Space n → ℝ) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ g x) ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1

def ratios (e : BareExponents n) (S : Set ℝ) : Set ℝ :=
  {a | ∃ f g : Space n → ℝ, unitInputs e f g ∧ 0 < bareMazurDistSq e f g ∧
    bareMazurDistSq e f g ∈ S ∧ a = bianchiEgnellDeficit e f g / bareMazurDistSq e f g}

def c_best (e : BareExponents n) := sInf (ratios e univ)

def c_near (e : BareExponents n) (r : ℝ) := sInf (ratios e (Iic (r^2)))

def c_loc (e : BareExponents n) := sSup (c_near e '' Ioi 0)

theorem transCost_nonneg (m w : Space n → ℝ) (v : Space n) (h : ℝ) :
    0 ≤ transCost m w v h := by
  apply le_csInf ((nonempty_Ioi).image _)
  rintro _ ⟨r,_,rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem pin_nonneg (m : Space n → ℝ) (d : IsRadialDecreasing m)
    (v : Space n) (h : ℝ) : 0 ≤ pin m v h := by
  by_cases hn : n = 0
  · subst n
    simp [pin,Subsingleton.elim v 0]
  have : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  let z := h • v
  let f := fun x : Space n => m x * log (‖x + z‖ / ‖x‖)
  change 0 ≤ ∫ x, f x
  by_cases i : Integrable f
  · have g : 0 ≤ ∫ x, f x + f (-z - x) := by
      apply integral_nonneg_of_ae
      filter_upwards [volume.ae_ne (0 : Space n),volume.ae_ne (-z)] with x hx hy
      have b : x+z ≠ 0 := mt eq_neg_of_add_eq_zero_left hy
      have p := norm_pos_iff.mpr hx
      have q := norm_pos_iff.mpr b
      have m' : m (-z-x) = m (x+z) := d.1 _ _ (by rw [show -z-x = -(x+z) by abel,norm_neg])
      simp only [f,m',show -z-x+z = -x by abel,norm_neg,
        show ‖-z-x‖ = ‖x+z‖ by rw [show -z-x = -(x+z) by abel,norm_neg]]
      rw [← inv_div ‖x+z‖ ‖x‖,Real.log_inv,mul_neg,← sub_eq_add_neg,← sub_mul]
      rcases le_total ‖x‖ ‖x+z‖ with a|a
      · exact mul_nonneg (sub_nonneg.mpr (d.2 _ _ hx a))
          (log_nonneg ((one_le_div p).mpr a))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (d.2 _ _ b a))
          (log_nonpos (div_pos q p).le ((div_le_one p).mpr a))
    rw [integral_add i (i.comp_sub_left (-z)),integral_sub_left_eq_self f] at g
    linarith
  · rw [integral_undef i]

theorem deficit_nonneg {f g : Space n → ℝ} (o : unitInputs e f g) :
    0 ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨u,v,_,_,h,k⟩ := o
  obtain ⟨i,j,_⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨u,v,h,k⟩
  have t := e.toGlobal.pairing_le i j
  rw [BareExponents.toGlobal_p,BareExponents.toGlobal_r,h,k,mul_one,mul_one,
    ← BareBridge.sharpSWConstant_eq_global_sharp] at t
  obtain ⟨a,d⟩ := BareBridge.sharpSWConstant_pos_and_lt_top e
  rw [bianchiEgnellDeficit,swFunctional_eq_global_pairing]
  apply sub_nonneg.mpr
  apply (div_le_one ((ENNReal.toReal_pos a.ne' d.ne))).mpr
  simpa [Real.norm_eq_abs] using ENNReal.toReal_mono d.ne t

theorem ratio_bounds {a : ℝ} {S : Set ℝ} (d : a ∈ ratios e S) : a ∈ Icc (0:ℝ) 4 := by
  obtain ⟨f,g,⟨u,v,b,c,h,k⟩,p,_,rfl⟩ := d
  refine ⟨div_nonneg ?_ p.le,(div_le_iff₀ p).mpr
    ((BareBridge.bare_theorem_4_bianchi_egnell_stability e).1 _ _ u v b c h k)⟩
  exact deficit_nonneg ⟨u,v,b,c,h,k⟩

/-! ## Conformal probability and its exact Euclidean pinning integral -/

open EuclideanGeometry
open Foundations.StabilityFull

def bubble (x : Space n) : ℝ := ((1+‖x‖^2)^n)⁻¹

def bubbleMass (n : ℕ) : ℝ := ∫ x : Space n, bubble x

def conformal (x : Space n) : ℝ := (bubbleMass n)⁻¹ * bubble x

private def radius (x : Space n) := √(1+‖x‖^2)
private def reflect (c : Space n) := inversion c (radius c)

private theorem radius_pos (c : Space n) : 0 < radius c := by unfold radius; positivity

private theorem radius_sq (c : Space n) : radius c ^ 2 = 1 + ‖c‖^2 :=
  Real.sq_sqrt (by positivity)

private theorem inversion_weight {c x : Space n} (h : x ≠ c) :
    1 + ‖reflect c x‖^2 = (radius c / dist x c)^2 * (1+‖x‖^2) := by
  have p := (dist_pos.mpr h).ne'
  change 1 + ‖(radius c / dist x c)^2 • (x-c) + c‖^2 = _
  let k := (radius c / dist x c)^2
  have e : k * ‖x-c‖^2 = 1+‖c‖^2 := by
    rw [← dist_eq_norm,show k = _ from div_pow _ _ 2,div_mul_cancel₀ _ (pow_ne_zero 2 p),radius_sq]
  have a := norm_add_sq_real (x-c) c
  rw [sub_add_cancel] at a
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow,
    real_inner_smul_left]
  change 1 + (k^2 * ‖x-c‖^2 + 2 * (k * ⟪x-c,c⟫) + ‖c‖^2) = k*(1+‖x‖^2)
  linear_combination (k-1)*e - k*a

private theorem reflect_invariant (hn : 1 ≤ n) (c : Space n) (f : Space n → ℝ) :
    (∫ x, conformal x * f x) = ∫ x, conformal x * f (reflect c x) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let k := fun x => (radius c / dist x c)^2
  let D := fun x => k x • ((ℝ ∙ (x-c))ᗮ.reflection : Space n →L[ℝ] Space n)
  have hd (x) (hx : x ∈ ({c}ᶜ : Set (Space n))) :
      HasFDerivWithinAt (reflect c) (D x) {c}ᶜ x :=
    (hasFDerivAt_inversion (R := radius c) (show x ≠ c from hx)).hasFDerivWithinAt
  have det (x) : |(D x).det| = (k x)^n := by
    change |LinearMap.det (k x • (ℝ ∙ (x-c))ᗮ.reflection.toLinearEquiv.toLinearMap)| = _
    rw [LinearMap.det_smul,Submodule.det_reflection,abs_mul,abs_pow (k x),abs_pow (-1:ℝ),abs_neg,abs_one,
      one_pow,mul_one,abs_of_nonneg (show 0 ≤ k x from sq_nonneg _)]
    simp [Space]
  have b : Function.Bijective (reflect c) := inversion_bijective c (radius_pos c).ne'
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton c).compl hd b.1.injOn (fun x => conformal x * f x)
  rw [image_compl_eq b,image_singleton,show reflect c c = c from inversion_self _ _,
    restrict_compl_singleton] at eq
  refine eq.trans (integral_congr_ae ?_)
  filter_upwards [volume.ae_ne c] with x hx
  have pk : 0 < k x := pow_pos (div_pos (radius_pos c) (dist_pos.mpr hx)) _
  have a : 1 + ‖reflect c x‖^2 = k x * (1+‖x‖^2) := inversion_weight hx
  rw [smul_eq_mul,det,conformal,conformal,bubble,bubble,a,mul_pow,mul_inv]
  field_simp

private def latitude (x : Space n) := (1-‖x‖^2)/(1+‖x‖^2)

private theorem angle_integral (hn : 1 ≤ n) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..π, sin t ^ (n-1) * f (cos t)) =
    (2:ℝ)^n * ∫ r in Ioi (0:ℝ), r^(n-1) *
      (((1+r^2)^n)⁻¹ * f ((1-r^2)/(1+r^2))) := by
  let a (r : ℝ) := 2 * arctan r
  have d (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt a (2*(1/(1+r^2))) (Ioi 0) r :=
    ((hasDerivAt_arctan r).const_mul 2).hasDerivWithinAt
  have m : StrictMono a := fun _ _ h => mul_lt_mul_of_pos_left (arctan_strictMono h) two_pos
  have eq : a '' Ioi (0:ℝ) = Ioo 0 π := by
    ext t
    constructor
    · rintro ⟨r,p,rfl⟩
      exact ⟨mul_pos two_pos (arctan_pos.mpr p),by unfold a; linarith [arctan_lt_pi_div_two r]⟩
    · rintro ⟨p,q⟩
      refine ⟨tan (t/2),tan_pos_of_pos_of_lt_pi_div_two (half_pos p) (by linarith),?_⟩
      unfold a
      rw [arctan_tan (by linarith [Real.pi_pos]) (by linarith),mul_div_cancel₀ _ two_ne_zero]
  rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,← eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d m.injective.injOn,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  have p : 0 < 1+r^2 := by positivity
  have i : sin (a r) = 2*r/(1+r^2) := by
    unfold a
    rw [sin_two_mul,sin_arctan,cos_arctan]
    field_simp
    rw [Real.sq_sqrt p.le]
  have j : cos (a r) = (1-r^2)/(1+r^2) := by
    unfold a
    rw [cos_two_mul,cos_arctan,div_pow,Real.sq_sqrt p.le,one_pow]
    field_simp; ring
  rw [smul_eq_mul,abs_of_pos (by positivity),i,j,div_pow,mul_pow]
  cases n with
  | zero => omega
  | succ N =>
    simp only [Nat.succ_sub_one,pow_succ]
    field_simp

def sphereFactor (n : ℕ) :=
  (n:ℝ) * (volume : Measure (Space n)).real (Metric.ball 0 1) / 2^n

private theorem bubble_latitude (hn : 1 ≤ n) (f : ℝ → ℝ) :
    (∫ x : Space n, bubble x * f (latitude x)) =
      sphereFactor n * ∫ t in (0:ℝ)..π, sin t ^ (n-1) * f (cos t) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold bubble latitude sphereFactor
  rw [integral_fun_norm_addHaar volume
    (fun r => ((1+r^2)^n)⁻¹ * f ((1-r^2)/(1+r^2))),angle_integral hn,
    show Module.finrank ℝ (Space n) = n by simp [Space]]
  simp only [nsmul_eq_mul,smul_eq_mul]
  field_simp

theorem bubbleMass_eq (hn : 1 ≤ n) :
    bubbleMass n = sphereFactor n * (∫ t in (0:ℝ)..π, sin t ^ (n-1)) := by
  simpa only [bubbleMass,mul_one] using bubble_latitude hn (fun _ => 1)

theorem bubbleMass_pos (hn : 1 ≤ n) : 0 < bubbleMass n := by
  rw [bubbleMass_eq hn]
  refine mul_pos ?_ (sinPowIntegral_pos n)
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have b : 0 < (volume : Measure (Space n)).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold sphereFactor
  positivity

theorem conformal_pos (hn : 1 ≤ n) (x : Space n) : 0 < conformal x := by
  unfold conformal bubble
  have := bubbleMass_pos hn
  positivity

theorem conformal_integral (hn : 1 ≤ n) : (∫ x : Space n, conformal x) = 1 := by
  unfold conformal
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (bubbleMass_pos hn).ne'

theorem conformal_integrable (hn : 1 ≤ n) : Integrable (conformal (n := n)) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (conformal_integral hn))

private theorem latitude_overlap (hn : 1 ≤ n) (u : ℝ) :
    (∫ x : Space n, conformal x * (cosh u + sinh u * latitude x) ^ (-(n:ℝ)/2)) =
      overlapH n u := by
  let f := fun z : ℝ => (cosh u + sinh u * z) ^ (-(n:ℝ)/2)
  have d : (bubbleMass n)⁻¹ * sphereFactor n = (sinPowIntegral n)⁻¹ := by
    have p := bubbleMass_pos hn
    have q := sinPowIntegral_pos n
    field_simp
    exact (bubbleMass_eq hn).symm
  change (∫ x : Space n, (bubbleMass n)⁻¹ * bubble x * f (latitude x)) = _
  simp_rw [mul_assoc (bubbleMass n)⁻¹]
  rw [integral_const_mul,bubble_latitude hn f,← mul_assoc,d]
  rfl

private theorem pin_upper_int (hn : 1 ≤ n) (z : Space n) :
    Integrable (fun x : Space n => conformal x * max (log (‖x+z‖ / ‖x‖)) 0) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g := fun x : Space n => conformal x * max (log (‖x+z‖ / ‖x‖)) 0
  have m : AEStronglyMeasurable g volume := by
    unfold g conformal bubble
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  let L := 1+‖z‖
  have p : 0 < L := by unfold L; positivity
  have a (x : Space n) : 0 ≤ g x := mul_nonneg (conformal_pos hn _).le (le_max_right _ _)
  have localInt : IntegrableOn g (Metric.ball 0 1) := by
    have f : 1 ≤ Module.finrank ℝ (Space n) := by simpa [Space] using hn
    have d : (1:ℝ)/2 < Module.finrank ℝ (Space n) := by
      have : (1:ℝ) ≤ Module.finrank ℝ (Space n) := by exact_mod_cast f
      linarith
    refine integrableOn_ball_of_norm_le_rpow (C := (bubbleMass n)⁻¹ * (L ^ ((1:ℝ)/2) / (1/2)))
      f d ?_ m
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne (0:Space n))] with x hx px
    have t := norm_pos_iff.mpr px
    have h : ‖x+z‖ / ‖x‖ ≤ L/‖x‖ :=
      div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add_left (mem_ball_zero_iff.mp hx).le _)) t.le
    have u : conformal x ≤ (bubbleMass n)⁻¹ := by
      have v : 1 ≤ (1+‖x‖^2)^n := one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖])
      exact mul_le_of_le_one_right (inv_nonneg.mpr (bubbleMass_pos hn).le)
        (inv_le_one_of_one_le₀ v)
    rw [Real.norm_of_nonneg (a x),mul_assoc,div_mul_eq_mul_div,Real.rpow_neg t.le,
      ← div_eq_mul_inv,← Real.div_rpow p.le t.le]
    refine mul_le_mul u (max_le ?_ (by positivity)) (le_max_right _ _)
      (inv_nonneg.mpr (bubbleMass_pos hn).le)
    exact (Real.log_le_rpow_div (div_nonneg (norm_nonneg _) t.le)
      (by norm_num : (0:ℝ) < 1/2)).trans (div_le_div_of_nonneg_right
        (rpow_le_rpow (div_nonneg (norm_nonneg _) t.le) h (by norm_num)) (by norm_num))
  have far : IntegrableOn g (Metric.ball 0 1)ᶜ := by
    apply ((conformal_integrable hn).mul_const L).integrableOn.mono' m.restrict
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0:Space n)) (ε := 1)).compl]
      with x hx
    have u : 1 ≤ ‖x‖ := le_of_not_gt fun v => hx (mem_ball_zero_iff.mpr v)
    have t := zero_lt_one.trans_le u
    have b : ‖x+z‖ / ‖x‖ ≤ L := (div_le_iff₀ t).mpr ((norm_add_le _ _).trans (by
      unfold L
      nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr u)]))
    rw [Real.norm_of_nonneg (a x)]
    apply mul_le_mul_of_nonneg_left _ (conformal_pos hn x).le
    apply max_le _ p.le
    rcases (div_nonneg (norm_nonneg (x+z)) t.le).eq_or_lt with r|r
    · rw [← r,log_zero]; exact p.le
    · exact (log_le_sub_one_of_pos r).trans (by linarith)
  simpa only [union_compl_self,integrableOn_univ] using localInt.union far

private theorem pin_flip {v : Space n} (hv : ‖v‖ = 1) {h : ℝ} (p : 0 < h)
    {x : Space n} (hx : x ≠ 0) (hy : x ≠ -(h • v)) (hc : x ≠ h⁻¹ • v) :
    let y := reflect (h⁻¹ • v) x
    log (‖y+h • v‖ / ‖y‖) = log (1+h^2) - log (‖x+h • v‖ / ‖x‖) := by
  let c := h⁻¹ • v
  have cn : ‖c‖ = h⁻¹ := by
    unfold c
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (inv_pos.mpr p).le]
  have nc : (0:Space n) ≠ c := Ne.symm (norm_pos_iff.mp (cn.symm ▸ inv_pos.mpr p))
  have i : inversion c (radius c) 0 = -(h • v) := by
    change (radius c / dist 0 c)^2 • ((0:Space n)-c) + c = _
    rw [dist_zero_left,zero_sub,smul_neg,div_pow,radius_sq,cn]
    change -(_ • (h⁻¹ • v)) + h⁻¹ • v = _
    rw [smul_smul,← neg_smul,← add_smul,← neg_smul]
    congr 1
    field_simp
    ring
  have a := dist_inversion_inversion hc nc (radius c)
  have b := dist_inversion_mul_dist_center_eq (R := radius c) hc nc
  change dist (inversion c _ x) (inversion c _ 0) = _ at a
  change dist (inversion c _ x) 0 * dist x c = dist x (inversion c _ 0) * dist 0 c at b
  rw [i,dist_eq_norm,sub_neg_eq_add,dist_zero_left,cn,dist_zero_right,radius_sq,cn] at a
  rw [i,dist_zero_right,dist_zero_left,cn,dist_eq_norm x (-(h • v)),sub_neg_eq_add] at b
  have ph : 0 < ‖x+h • v‖ := norm_pos_iff.mpr (mt eq_neg_of_add_eq_zero_left hy)
  have pd : 0 < dist x c := dist_pos.mpr hc
  have q : ‖inversion c (radius c) x‖ = ‖x+h • v‖ * h⁻¹ / dist x c :=
    (eq_div_iff pd.ne').mpr b
  intro y
  rw [← log_div (by positivity : (1+h^2) ≠ 0) (div_pos ph (norm_pos_iff.mpr hx)).ne']
  congr 1
  change ‖inversion c (radius c) x + h • v‖ / ‖inversion c (radius c) x‖ = _
  rw [a,q]
  change (1 + h⁻¹ ^ 2) / (dist x c * h⁻¹) * ‖x‖ / (‖x + h • v‖ * h⁻¹ / dist x c) = _
  field_simp
  ring

/-- Exact pinning potential on the normalized conformal bubble. The
inversion exchanging 0 and −hv preserves the probability density. -/
theorem pin_conformal (hn : 1 ≤ n) {v : Space n} (hv : ‖v‖ = 1)
    {h : ℝ} (p : 0 < h) : pin conformal v h = log (1+h^2)/2 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let L := log (1+h^2)/2
  let c := h⁻¹ • v
  let X (x : Space n) := log (‖x+h • v‖ / ‖x‖)
  let Y (x : Space n) := max (X x - L) 0 + 1
  have l : 0 ≤ L := div_nonneg (log_nonneg (by nlinarith [sq_nonneg h])) two_pos.le
  have j : Integrable (fun x => conformal x * Y x) := by
    apply ((pin_upper_int hn (h • v)).add (conformal_integrable hn)).mono'
    · unfold Y X conformal bubble
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    filter_upwards with x
    have z : 0 < conformal x := conformal_pos hn x
    rw [Real.norm_of_nonneg (mul_nonneg z.le (add_nonneg (le_max_right _ _) one_pos.le))]
    change conformal x * (max (X x - L) 0 + 1) ≤ conformal x * max (X x) 0 + conformal x
    rw [mul_add,mul_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (max_le_max_right _ (sub_le_self _ l)) z.le) _
  have a : 0 < ∫ x, conformal x * Y x := by
    apply lt_of_lt_of_le (show 0 < ∫ x : Space n, conformal x by rw [conformal_integral hn]; exact one_pos)
    apply integral_mono (conformal_integrable hn) j
    exact fun x => le_mul_of_one_le_right (conformal_pos hn x).le
      (le_add_of_nonneg_left (le_max_right _ _))
  have eq := reflect_invariant hn c Y
  have k : Integrable (fun x => conformal x * Y (reflect c x)) := by
    by_contra ne
    exact a.ne' (eq.trans (integral_undef ne))
  have w : (fun x => conformal x * X x) =ᵐ[volume]
      fun x => (conformal x * Y x - conformal x * Y (reflect c x)) + conformal x * L := by
    filter_upwards [volume.ae_ne (0:Space n),volume.ae_ne (-(h • v)),volume.ae_ne c]
      with x hx hy hc
    have b : X (reflect c x) = 2*L - X x := by
      rw [show 2*L = log (1+h^2) from mul_div_cancel₀ _ two_ne_zero]
      exact pin_flip hv p hx hy hc
    unfold Y
    rw [b,show 2*L-X x-L = -(X x-L) by ring]
    rcases le_total 0 (X x-L) with t|t
    · rw [max_eq_left t,max_eq_right (neg_nonpos.mpr t)]; ring
    · rw [max_eq_right t,max_eq_left (neg_nonneg.mpr t)]; ring
  change (∫ x, conformal x * X x) = L
  rw [integral_congr_ae w,integral_add (j.sub' k) ((conformal_integrable hn).mul_const _),
    integral_sub j k,eq,sub_self,zero_add,integral_mul_const,conformal_integral hn,one_mul]

/-! ## The overlap as an actual optimization over the dilation parameter -/

private theorem latitude_flip {x c : Space n} (h : x ≠ c) :
    latitude (reflect c x) =
      2 * ‖x-c‖^2 / ((1+‖c‖^2) * (1+‖x‖^2)) - 1 := by
  have eq := inversion_weight h
  rw [div_pow,radius_sq,dist_eq_norm] at eq
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [latitude,show 1 - ‖reflect c x‖^2 = 2 - (1 + ‖reflect c x‖^2) by ring,eq]
  field_simp

private theorem ratio_geometry {r h u : ℝ} {v : Space n}
    (p : 0 < r) (q : 0 < h) (a : 0 < u) (hv : ‖v‖ = 1)
    (e : 2*r*cosh u = 1+h^2+r^2) :
    ∃ c : Space n, ∀ x : Space n, x ≠ c →
      (r^2 + ‖x+h • v‖^2) / (r*(1+‖x‖^2)) =
        cosh u + sinh u * latitude (reflect c x) := by
  let D := 1-r*(cosh u-sinh u)
  have s := sinh_pos_iff.mpr a
  have k : (r*sinh u)^2 - (1-r*cosh u)^2 = h^2 := by
    linear_combination e - r^2 * cosh_sq_sub_sinh_sq u
  have t : r*cosh u - 1 < r*sinh u := by
    by_contra! b
    have j := pow_le_pow_left₀ (mul_pos p s).le b 2
    nlinarith [sq_pos_of_pos q]
  have d : 0 < D := by unfold D; linarith
  let C := -h/D
  have cn : ‖C • v‖^2 = C^2 := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  have j : D * (1+C^2) = 2*r*sinh u := by
    unfold C
    field_simp
    unfold D
    linear_combination -k
  have z : D*C = -h := mul_div_cancel₀ _ d.ne'
  refine ⟨C • v,fun x hx => ?_⟩
  rw [latitude_flip hx,cn,norm_sub_sq_real,cn,real_inner_smul_right,norm_add_sq_real,
    real_inner_smul_right,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  have e₁ : r*(1+‖x‖^2) * (cosh u + sinh u *
      (2 * (‖x‖^2-2*(C*⟪x,v⟫)+C^2) / ((1+C^2) * (1+‖x‖^2)) - 1)) =
      r*(cosh u-sinh u)*(1+‖x‖^2) + D*(‖x‖^2-2*(C*⟪x,v⟫)+C^2) := by
    field_simp
    linear_combination -(‖x‖^2-2*(C*⟪x,v⟫)+C^2) * j
  rw [div_eq_iff (by positivity : r*(1+‖x‖^2) ≠ 0),mul_comm _ (r*(1+‖x‖^2)),e₁]
  have eq : r*(cosh u-sinh u) = 1-D := by unfold D; ring
  have f : 2*D = 2-2*r*cosh u+2*r*sinh u := by unfold D; ring
  rw [eq]
  linear_combination -j + 2*⟪x,v⟫ * z - e + f

private theorem dilation_conformal (x : Space n) {r : ℝ} (p : 0 < r) :
    dilation conformal r x = (bubbleMass n)⁻¹ * (r / (r^2+‖x‖^2))^n := by
  unfold dilation conformal bubble
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    show 1 + (r⁻¹*‖x‖)^2 = (r^2+‖x‖^2)/r^2 by field_simp,
    div_pow,div_pow,← pow_mul,mul_comm 2 n,pow_mul]
  field_simp

private theorem cross_identity (hn : 1 ≤ n) {r : ℝ} (p : 0 < r) (x z : Space n) :
    √(conformal x) * √(dilation conformal r (x+z)) =
    conformal x * ((r^2+‖x+z‖^2)/(r*(1+‖x‖^2))) ^ (-(n:ℝ)/2) := by
  let R := (r^2+‖x+z‖^2)/(r*(1+‖x‖^2))
  have t : 0 < R := by unfold R; positivity
  have b := bubbleMass_pos hn
  have a := conformal_pos hn x
  rw [dilation_conformal _ p]
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg a.le (rpow_nonneg t.le _))).mp
  rw [mul_pow,Real.sq_sqrt a.le,Real.sq_sqrt (by positivity),mul_pow,
    ← Real.rpow_mul_natCast t.le, Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_neg t.le,Real.rpow_natCast]
  unfold R
  rw [div_pow,div_pow,mul_pow]
  unfold conformal bubble
  field_simp

private theorem overlap_integral (hn : 1 ≤ n) {r h u : ℝ} {v : Space n}
    (p : 0 < r) (q : 0 < h) (a : 0 < u) (hv : ‖v‖ = 1)
    (e : 2*r*cosh u = 1+h^2+r^2) :
    (∫ x, √(conformal x) * √(dilation conformal r (x+h • v))) = overlapH n u := by
  obtain ⟨c,g⟩ := ratio_geometry p q a hv e
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [← latitude_overlap hn u,
    reflect_invariant hn c (fun x => (cosh u + sinh u * latitude x) ^ (-(n:ℝ)/2))]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne c] with x hx
  rw [cross_identity hn p,g x hx]

private theorem integral_dilation (hn : 1 ≤ n) {r : ℝ} (p : 0 < r) :
    (∫ x : Space n, dilation conformal r x) = 1 := by
  unfold dilation
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
    (hR := (inv_pos.mpr p).le) volume conformal r⁻¹,smul_eq_mul,conformal_integral hn,
    show Module.finrank ℝ (Space n) = n by simp [Space],inv_pow,inv_inv,mul_one,
    inv_mul_cancel₀ (pow_pos p n).ne']

/-- Spherical average in the conformal overlap, in latitude coordinates. -/
def angularOverlap (n : ℕ) (u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n-1))⁻¹ *
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n-1) *
      (Real.cosh u + Real.sinh u * Real.cos t) ^ (-(n:ℝ)/2)

theorem transAt_conformal (hn : 1 ≤ n) {r h u : ℝ} {v : Space n}
    (p : 0 < r) (q : 0 < h) (a : 0 < u) (hv : ‖v‖ = 1)
    (e : 2*r*cosh u = 1+h^2+r^2) : transAt conformal v h r = 2*(1-angularOverlap n u) := by
  let f := conformal (n := n)
  let g := fun x => dilation f r (x+h • v)
  have i : Integrable f := conformal_integrable hn
  have j : Integrable g :=
    (((conformal_integrable hn).comp_smul (inv_pos.mpr p).ne').const_mul
      ((r^n)⁻¹)).comp_add_right (h • v)
  have pg (x) : 0 < g x :=
    mul_pos (inv_pos.mpr (pow_pos p n)) (conformal_pos hn _)
  have k : Integrable (fun x => √(f x) * √(g x)) := by
    apply (i.add j).mono'
    · exact (continuous_sqrt.comp_aestronglyMeasurable i.aestronglyMeasurable).mul
        (continuous_sqrt.comp_aestronglyMeasurable j.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
    nlinarith [Real.sq_sqrt (pg x).le,Real.sq_sqrt (show 0 ≤ f x from (conformal_pos hn _).le),
      sq_nonneg (√(f x) - √(g x)),pg x,show 0 < f x from conformal_pos hn _]
  have eq : transAt f v h r = ∫ x, (f x+g x)-2*(√(f x) * √(g x)) := by
    unfold transAt
    rw [← integral_add_right_eq_self _ (h • v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [add_sub_cancel_right,sub_sq,Real.sq_sqrt (conformal_pos hn x).le,
      Real.sq_sqrt (pg x).le]
    dsimp [f,g]
    ring
  have m : (∫ x, g x) = 1 :=
    (integral_add_right_eq_self (dilation f r) (h • v)).trans (integral_dilation hn p)
  have ot : (∫ x, √(f x) * √(g x)) = overlapH n u := overlap_integral hn p q a hv e
  change transAt f v h r = 2*(1-overlapH n u)
  rw [eq,integral_sub (i.fun_add j) (k.const_mul _),integral_add i j,integral_const_mul,m,ot,
    show (∫ x, f x) = 1 from conformal_integral hn]
  ring

private theorem overlap_strictAnti (hn : 1 ≤ n) : StrictAntiOn (overlapH n) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_overlapH n x).continuousAt)).continuousOn ?_
  intro u hu
  rw [(hasDerivAt_overlapH n u).deriv]
  exact overlapH1_neg n hn (interior_subset hu)

private theorem angular_parameter {r h : ℝ} (p : 0 < r) (q : 0 < h) :
    ∃ u > 0, 2*r*cosh u = 1+h^2+r^2 ∧ arsinh h ≤ u ∧
      (u = arsinh h → r = √(1+h^2)) := by
  let A := (1+h^2+r^2)/(2*r)
  have b : 1 < A := (lt_div_iff₀ (by positivity : 0 < 2*r)).mpr (by nlinarith [sq_nonneg (r-1)])
  let u := arsinh (√(A^2-1))
  have a : 0 < u := arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (by nlinarith))
  have t : cosh u = A := by
    rw [show u = _ from (rfl : u = arsinh (√(A^2-1))),cosh_arsinh,Real.sq_sqrt (by nlinarith),
      add_sub_cancel,Real.sqrt_sq (by linarith)]
  have e : 2*r*cosh u = 1+h^2+r^2 := by rw [t]; exact mul_div_cancel₀ _ (by positivity)
  have k := Real.sq_sqrt (by positivity : 0 ≤ 1+h^2)
  refine ⟨u,a,e,?_,?_⟩
  · apply (cosh_strictMonoOn.le_iff_le (arsinh_pos_iff.mpr q).le a.le).mp
    rw [cosh_arsinh]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
    nlinarith [sq_nonneg (r-√(1+h^2))]
  · intro l
    rw [l,cosh_arsinh] at e
    nlinarith [sq_nonneg (r-√(1+h^2))]

/-- The minimization over lengths is genuine. The common length is unique. -/
theorem conformal_optimal_length (hn : 1 ≤ n) {h : ℝ} (p : 0 < h)
    {v : Space n} (hv : ‖v‖ = 1) :
    let R := √(1+h^2)
    transAt conformal v h R = 2*(1-angularOverlap n (arsinh h)) ∧
      ∀ r > 0, r ≠ R → transAt conformal v h R < transAt conformal v h r := by
  intro R
  have pos : 0 < R := by unfold R; positivity
  have a := arsinh_pos_iff.mpr p
  have d : 2*R*cosh (arsinh h) = 1+h^2+R^2 := by
    rw [cosh_arsinh]
    unfold R
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+h^2)]
  have e := transAt_conformal hn pos p a hv d
  refine ⟨e,fun r hr ne => ?_⟩
  obtain ⟨u,b,j,k,l⟩ := angular_parameter hr p
  rw [e,transAt_conformal hn hr p b hv j]
  have m : angularOverlap n u < angularOverlap n (arsinh h) :=
    overlap_strictAnti hn a b (k.lt_of_ne (fun h => ne (l h.symm)))
  linarith

theorem transCost_conformal (hn : 1 ≤ n) {h : ℝ} (p : 0 < h)
    {v : Space n} (hv : ‖v‖ = 1) :
    transCost conformal conformal v h = 4*(1-angularOverlap n (arsinh h)) := by
  obtain ⟨a,b⟩ := conformal_optimal_length hn p hv
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨√(1+h^2),show 0 < √(1+h^2) by positivity,?_⟩
    dsimp
    linarith
  · rintro _ ⟨r,hr,rfl⟩
    dsimp
    by_cases e : r = √(1+h^2)
    · rw [e]; linarith
    · linarith [b r hr e]

theorem conformal_quotient (hn : 1 ≤ n) {h : ℝ} (p : 0 < h)
    {v : Space n} (hv : ‖v‖ = 1) (b : ℝ) :
    q_w conformal conformal v b h =
      log (cosh (arsinh h)) / (4*(1-angularOverlap n (arsinh h))) := by
  rw [q_w,pin_conformal hn hv p,transCost_conformal hn p hv,
    cosh_arsinh,log_sqrt (by positivity)]
  ring

theorem conformal_quotient_pos (hn : 1 ≤ n) {h : ℝ} (p : 0 < h)
    {v : Space n} (hv : ‖v‖ = 1) (b : ℝ) : 0 < q_w conformal conformal v b h := by
  rw [conformal_quotient hn p hv b]
  refine div_pos ?_ (mul_pos (by norm_num) (sub_pos.mpr
    (overlapH_lt_one n hn (arsinh_pos_iff.mpr p))))
  rw [cosh_arsinh,log_sqrt (by positivity)]
  exact div_pos (log_pos (by nlinarith)) two_pos

/-- The dichotomy in the physical shift variable, for the Euclidean
pinning integral and the squared distance to all common dilations. -/
theorem conformal_dichotomy (hn : 1 ≤ n) {v : Space n} (hv : ‖v‖ = 1) (b : ℝ) :
    let Q := q_w conformal conformal v b
    let L := ((n:ℝ)+1)/(n:ℝ)^2
    Tendsto Q (𝓝[>] 0) (𝓝 L) ∧ 0 < sInf (Q '' Ioi 0) ∧
      ((3 ≤ n ∧ sInf (Q '' Ioi 0) = L ∧ ∀ h > 0, L < Q h) ∨
       (n ≤ 2 ∧ sInf (Q '' Ioi 0) < L ∧
         ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t)) := by
  intro Q L
  let H := Stability.slopeQuotient (overlapH n)
  have a (h : ℝ) (p : 0 < h) : Q h = H (arsinh h) := conformal_quotient hn p hv b
  have i : Q '' Ioi 0 = H '' Ioi 0 := by
    ext x
    constructor
    · rintro ⟨h,p,rfl⟩
      exact ⟨arsinh h,arsinh_pos_iff.mpr p,(a _ p).symm⟩
    · rintro ⟨u,p,rfl⟩
      exact ⟨sinh u,sinh_pos_iff.mpr p,by rw [a _ (sinh_pos_iff.mpr p),arsinh_sinh]⟩
  have c : Tendsto arsinh (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_arsinh.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).mono
        fun _ h => arsinh_pos_iff.mpr h⟩
  obtain ⟨t,u⟩ := BareBridge.unconditional_small_weight_dichotomy_bare n hn
  refine ⟨(t.comp c).congr' (by filter_upwards [self_mem_nhdsWithin] with h p; exact (a h p).symm),?_⟩
  rcases u with ⟨d,g,k⟩ | ⟨d,g,r,⟨p,j⟩,_⟩
  · have eq : sInf (Q '' Ioi 0) = L := i ▸ g.csInf_eq (nonempty_Ioi.image _)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    refine ⟨eq.symm ▸ (show 0 < L by unfold L; positivity),Or.inl ⟨d,eq,?_⟩⟩
    intro h p
    rw [a _ p]
    exact k _ (arsinh_pos_iff.mpr p)
  · let z := sinh r
    have pz : 0 < z := sinh_pos_iff.mpr p
    have k (h : ℝ) (ph : 0 < h) (ne : h ≠ z) : Q z < Q h := by
      have w : arsinh h ≠ r := fun e => ne (by rw [← sinh_arsinh h,e])
      rw [a _ pz,a _ ph,show arsinh z = r from arsinh_sinh r]
      exact j _ (arsinh_pos_iff.mpr ph) w
    have eq : IsLeast (Q '' Ioi 0) (Q z) := by
      refine ⟨⟨z,pz,rfl⟩,?_⟩
      rintro _ ⟨h,ph,rfl⟩
      exact (eq_or_ne h z).elim (fun e => e ▸ le_rfl) (fun e => (k _ ph e).le)
    refine ⟨eq.csInf_eq.symm ▸ conformal_quotient_pos hn pz hv b,
      Or.inr ⟨d,by rw [i]; exact g,z,⟨pz,k⟩,?_⟩⟩
    rintro h ⟨ph,l⟩
    by_contra e
    exact (k h ph e).not_ge (l z pz (Ne.symm e)).le

/-! ## Nonempty local comparison sets and genuine minimizing sequences -/

theorem mazur_power {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    bareMazurMap p t = t ^ (p/2) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [bareMazurMap, zero_rpow (show p/2 ≠ 0 by positivity)]
  rw [bareMazurMap,abs_of_pos h,← rpow_add_one h.ne',sub_add_cancel]

theorem dist_le_comparison {f g F G : Space n → ℝ} (o : IsBareExtremal e F G) :
    bareMazurDistSq e f g ≤
      (∫ x, (bareMazurMap e.p (f x) - bareMazurMap e.p (F x))^2) +
        ∫ x, (bareMazurMap e.q (g x) - bareMazurMap e.q (G x))^2 := by
  unfold bareMazurDistSq
  refine csInf_le ?_ ⟨F,G,o,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem deficit_pos_of_support {f g : Space n → ℝ} (a : unitInputs e f g)
    (z : ¬ ∀ᵐ x, f x ≠ 0) : 0 < bianchiEgnellDeficit e f g := by
  refine (deficit_nonneg a).lt_of_ne fun h => z ?_
  rw [BareBridge.bianchiEgnellDeficit_eq_smooth] at h
  obtain ⟨u,v,b,c,k,l⟩ := a
  have o : SmoothDependence.PositiveUnit e.toGlobal (f,g) :=
    ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨u,v,k,l⟩,b.and c⟩
  have p := (Unconditional.extremal_to_solves_unconditional _
    ((SmoothDependence.deficit_zero o).mp h.symm)).1.1
  filter_upwards [p] with x hx
  intro j
  have s := hx.1
  simp only [BareExponents.toGlobal_p,j,zero_rpow (sub_pos.mpr e.hp).ne',mul_zero,
    lt_self_iff_false] at s

private def renorm (p a : ℝ) := a ^ (-(1/p))
private def cutCost (p a : ℝ) := (renorm p a ^ (p/2) - 1)^2 * a + (1-a)

private theorem cut_unit {F G : Space n → ℝ} (o : IsBareExtremal e F G)
    {S : Set (Space n)} (s : MeasurableSet S) (a : ℝ) (pa : 0 < a)
    (ea : (∫ x in S, |F x| ^ e.p) = a) :
    let f := S.indicator (fun x => renorm e.p a * F x)
    unitInputs e f G ∧ bareMazurDistSq e f G ≤ cutCost e.p a := by
  intro f
  let c := renorm e.p a
  have pc : 0 < c := rpow_pos_of_pos pa _
  have hp := e.p_pos
  have h := ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp o).1
  have hf : MemLp f (ENNReal.ofReal e.p) volume := (h.1.const_mul c).indicator s
  have b : ∀ᵐ x, 0 ≤ F x := o.2.2.1
  have j : ∀ᵐ x, 0 ≤ f x := by
    filter_upwards [b] with x hx
    by_cases u : x ∈ S
    · exact (show f x = c*F x from indicator_of_mem u _).symm ▸ mul_nonneg pc.le hx
    · exact (show f x = 0 from indicator_of_notMem u _).symm ▸ le_rfl
  constructor
  · refine ⟨hf.aemeasurable,o.2.1,j,o.2.2.2.1,
      (eLpNorm_eq_one_iff_memLp_integral hp hf.aemeasurable).mpr ⟨hf,?_⟩,o.2.2.2.2.2.1⟩
    have l : (fun x => |f x| ^ e.p) = S.indicator (fun x => c^e.p * |F x|^e.p) := by
      ext x
      by_cases hx : x ∈ S
      · simp only [f,indicator_of_mem hx,abs_mul,abs_of_pos pc,mul_rpow pc.le (abs_nonneg _),c]
      · simp [f,hx,zero_rpow hp.ne']
    rw [l,integral_indicator s,integral_const_mul,ea]
    change (a ^ (-(1/e.p))) ^ e.p * a = 1
    rw [← rpow_mul pa.le,neg_mul,div_mul_cancel₀ _ hp.ne',rpow_neg_one,inv_mul_cancel₀ pa.ne']
  · apply (dist_le_comparison o).trans
    let D := fun x => |F x| ^ e.p
    have eq : (∫ x, D x) = 1 := h.2.2.1
    have i : Integrable D := by
      by_contra u
      rw [integral_undef u] at eq
      exact zero_ne_one eq
    let k := (c ^ (e.p/2)-1)^2
    have v : (fun x => (bareMazurMap e.p (f x) - bareMazurMap e.p (F x))^2) =ᵐ[volume]
        fun x => D x + (k-1)*S.indicator D x := by
      filter_upwards [b,j] with x hx hy
      rw [mazur_power hp hy,mazur_power hp hx]
      have m : D x = (F x ^ (e.p/2))^2 := by
        unfold D
        rw [abs_of_nonneg hx,← Real.rpow_mul_natCast hx]
        norm_num
      by_cases u : x ∈ S
      · rw [indicator_of_mem u,m,show f x = c * F x from indicator_of_mem u _,
          mul_rpow pc.le hx]
        unfold k
        ring
      · rw [indicator_of_notMem u,m,show f x = 0 from indicator_of_notMem u _,
          zero_rpow (show e.p/2 ≠ 0 by positivity)]
        ring
    rw [integral_congr_ae v,integral_add i ((i.indicator s).const_mul _),
      integral_const_mul,integral_indicator s,eq,show (∫ x in S, D x) = a from ea]
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,add_zero]
    unfold k c cutCost
    exact le_of_eq (by ring)

/-- Cutting one optimizer on larger balls gives strictly positive deficits
and positive distances in every punctured neighborhood of the orbit. -/
theorem comparisons (e : BareExponents n) {r : ℝ} (p : 0 < r) :
    ∃ f g, unitInputs e f g ∧ 0 < bianchiEgnellDeficit e f g ∧
      0 < bareMazurDistSq e f g ∧ bareMazurDistSq e f g < r^2 := by
  obtain ⟨F,G,o,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  let D := fun x => |F x| ^ e.p
  let S := fun j : ℕ => Metric.ball (0 : Space n) j
  let a := fun j => ∫ x in S j, D x
  have eq : (∫ x, D x) = 1 :=
    ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp o).1.2.2.1
  have i : Integrable D := by
    by_contra u
    rw [integral_undef u] at eq
    exact zero_ne_one eq
  have h : Tendsto a atTop (𝓝 1) := by
    have m : Monotone S := fun _ _ w => Metric.ball_subset_ball (Nat.cast_le.mpr w)
    have l := tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball) m i.integrableOn
    rw [show (⋃ j, S j) = univ from Metric.iUnion_ball_nat _,setIntegral_univ,eq] at l
    exact l
  have c : Tendsto (fun j => cutCost e.p (a j)) atTop (𝓝 0) := by
    have t : Tendsto (fun j => renorm e.p (a j)) atTop (𝓝 1) := by
      simpa only [renorm,one_rpow] using h.rpow_const (p := -(1/e.p)) (Or.inl one_ne_zero)
    have w := (((t.rpow_const (p := e.p/2) (Or.inl one_ne_zero)).sub_const 1).pow 2).mul h
    simpa [cutCost] using w.add (h.const_sub 1)
  obtain ⟨j,u,v⟩ := ((h.eventually (lt_mem_nhds zero_lt_one)).and
    (c.eventually (gt_mem_nhds (sq_pos_of_pos p)))).exists
  let f := (S j).indicator (fun x => renorm e.p (a j) * F x)
  obtain ⟨a',b'⟩ := cut_unit o (S := S j) measurableSet_ball (a j) u rfl
  have d : 0 < bianchiEgnellDeficit e f G := by
    apply deficit_pos_of_support a'
    intro l
    have m : volume (S j)ᶜ = 0 := mem_ae_iff.mp (l.mono fun x hx =>
      show x ∈ S j from Classical.byContradiction fun hy => hx (indicator_of_notMem hy _))
    have b : (Metric.closedBall (0 : Space n) (j:ℝ))ᶜ.Nonempty := by
      refine ⟨((j:ℝ)+1) • SecantSpectrum.standardPole n,?_⟩
      rw [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,norm_smul,
        SecantSpectrum.standardPole_unit e.hn,Real.norm_eq_abs,abs_of_pos (by positivity),mul_one]
      linarith
    exact (Metric.isClosed_closedBall.isOpen_compl.measure_pos volume b).not_ge
      ((measure_mono (compl_subset_compl.mpr Metric.ball_subset_closedBall)).trans m.le)
  refine ⟨f,G,a',d,?_,b'.trans_lt v⟩
  have w := (BareBridge.bare_theorem_4_bianchi_egnell_stability e).1 f G
    a'.1 a'.2.1 a'.2.2.1 a'.2.2.2.1 a'.2.2.2.2.1 a'.2.2.2.2.2
  linarith

private theorem bdd_ratios (e : BareExponents n) (S : Set ℝ) : BddBelow (ratios e S) :=
  ⟨0,fun _ h => (ratio_bounds h).1⟩

private theorem near_nonempty (e : BareExponents n) {r : ℝ} (p : 0 < r) :
    (ratios e (Iic (r^2))).Nonempty := by
  obtain ⟨f,g,h,_,d,v⟩ := comparisons e p
  exact ⟨_,f,g,h,d,v.le,rfl⟩

private theorem best_nonempty (e : BareExponents n) : (ratios e univ).Nonempty := by
  obtain ⟨f,g,h,_,d,_⟩ := comparisons e zero_lt_one
  exact ⟨_,f,g,h,d,mem_univ _,rfl⟩

theorem best_le_near (e : BareExponents n) {r : ℝ} (p : 0 < r) :
    c_best e ≤ c_near e r := by
  apply le_csInf (near_nonempty e p)
  rintro _ ⟨f,g,h,d,_,rfl⟩
  exact csInf_le (bdd_ratios e univ) ⟨f,g,h,d,mem_univ _,rfl⟩

theorem near_antitone (e : BareExponents n) : AntitoneOn (c_near e) (Ioi 0) := by
  intro r p s _ l
  apply le_csInf (near_nonempty e p)
  rintro _ ⟨f,g,h,d,v,rfl⟩
  exact csInf_le (bdd_ratios e (Iic (s^2)))
    ⟨f,g,h,d,le_trans v (pow_le_pow_left₀ (le_of_lt p) l 2),rfl⟩

private theorem near_upper (e : BareExponents n) : 4 ∈ upperBounds (c_near e '' Ioi 0) := by
  rintro _ ⟨r,p,rfl⟩
  obtain ⟨y,w⟩ := near_nonempty e p
  exact (csInf_le (bdd_ratios _ _) w).trans (ratio_bounds w).2

theorem near_le_local (e : BareExponents n) {r : ℝ} (p : 0 < r) : c_near e r ≤ c_loc e :=
  le_csSup ⟨4,near_upper e⟩ ⟨r,p,rfl⟩

theorem constants_bounds (e : BareExponents n) :
    0 ≤ c_best e ∧ c_best e ≤ c_loc e ∧ c_loc e ≤ 4 :=
  ⟨le_csInf (best_nonempty _) (fun _ h => (ratio_bounds h).1),
    (best_le_near e zero_lt_one).trans (near_le_local e zero_lt_one),
    csSup_le (nonempty_Ioi.image _) (fun _ h => near_upper e h)⟩

theorem local_limit (e : BareExponents n) : Tendsto (c_near e) (𝓝[>] 0) (𝓝 (c_loc e)) := by
  apply tendsto_order.mpr
  constructor
  · intro a l
    obtain ⟨_,⟨r,p,rfl⟩,h⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image (c_near e)) l
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with s q u
    exact h.trans_le (near_antitone e q p (le_of_lt u))
  · intro b h
    filter_upwards [self_mem_nhdsWithin] with s q
    exact (near_le_local e q).trans_lt h

/-- Simultaneous two-sided approximation, with independent control of
the punctured radius in the local problem. -/
theorem select_local (e : BareExponents n) {r δ : ℝ} (p : 0 < r) (q : 0 < δ) :
    ∃ f g, unitInputs e f g ∧ 0 < bareMazurDistSq e f g ∧
      bareMazurDistSq e f g ≤ r^2 ∧
      |bianchiEgnellDeficit e f g / bareMazurDistSq e f g - c_loc e| < δ := by
  obtain ⟨_,⟨s,u,rfl⟩,l⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image (c_near e))
    (show c_loc e - δ < c_loc e from sub_lt_self _ q)
  have a := lt_min p (show 0 < s from u)
  obtain ⟨w,b,c⟩ := exists_lt_of_csInf_lt (near_nonempty e a)
    ((near_le_local e a).trans_lt (lt_add_of_pos_right (c_loc e) q))
  have j := (near_antitone e a u (min_le_right _ _)).trans (csInf_le (bdd_ratios _ _) b)
  obtain ⟨f,g,h,d,v,rfl⟩ := b
  exact ⟨f,g,h,d,le_trans v (pow_le_pow_left₀ a.le (min_le_left _ _) 2),
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem select_global (e : BareExponents n) {δ : ℝ} (p : 0 < δ) :
    ∃ f g, unitInputs e f g ∧ 0 < bareMazurDistSq e f g ∧
      |bianchiEgnellDeficit e f g / bareMazurDistSq e f g - c_best e| < δ := by
  obtain ⟨y,b,c⟩ := exists_lt_of_csInf_lt (best_nonempty e)
    (show c_best e < c_best e + δ from lt_add_of_pos_right _ p)
  have l : c_best e ≤ y := csInf_le (bdd_ratios _ _) b
  obtain ⟨f,g,h,d,_,rfl⟩ := b
  exact ⟨f,g,h,d,by rw [abs_of_nonneg (sub_nonneg.mpr l)]; linarith⟩

def totalWeight (e : BareExponents n) := e.β + e.γ

theorem scaled_selection (E : ℕ → BareExponents n) (pos : ∀ i, 0 < totalWeight (E i)) :
    ∃ f g u v : ℕ → Space n → ℝ,
      (∀ i, unitInputs (E i) (f i) (g i) ∧ 0 < bareMazurDistSq (E i) (f i) (g i) ∧
         unitInputs (E i) (u i) (v i) ∧ 0 < bareMazurDistSq (E i) (u i) (v i)) ∧
      Tendsto (fun i => bareMazurDistSq (E i) (u i) (v i)) atTop (𝓝 0) ∧
      Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i) /
        bareMazurDistSq (E i) (f i) (g i) / totalWeight (E i) -
        c_best (E i) / totalWeight (E i)) atTop (𝓝 0) ∧
      Tendsto (fun i => bianchiEgnellDeficit (E i) (u i) (v i) /
        bareMazurDistSq (E i) (u i) (v i) / totalWeight (E i) -
        c_loc (E i) / totalWeight (E i)) atTop (𝓝 0) := by
  let r := fun i : ℕ => 1/((i:ℝ)+1)
  have pr (i) : 0 < r i := by unfold r; positivity
  have t : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f g a b d using fun i => select_global (E i) (mul_pos (pr i) (pos i))
  choose u v h k l m using fun i => select_local (E i) (pr i) (mul_pos (pr i) (pos i))
  have z (x y : ℕ → ℝ) (c : ∀ i, |x i - y i| < r i * totalWeight (E i)) :
      Tendsto (fun i => x i / totalWeight (E i) - y i / totalWeight (E i)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ t
    intro i
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (pos i)]
    exact ((div_lt_iff₀ (pos i)).mpr (c i)).le
  refine ⟨f,g,u,v,fun i => ⟨a i,b i,h i,k i⟩,?_,z _ _ d,z _ _ m⟩
  exact squeeze_zero (fun i => (k i).le) l (by simpa using t.pow 2)

/-! ## Constants uniform on compact subarcs of the critical hyperbola -/

section Arc
open LeftEdge
variable {α a b ω P Q R d ρ : ℝ}

private theorem lag_pos (p : 0 < α) (q : α < min 2 (n:ℝ)) (a b z : ℝ) :
    0 ≤ seriesLag n α a b z := by
  by_cases h : z = 0
  · simp [seriesLag,Compactness.cylG0,h]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right h]
  exact mul_nonneg (exp_pos _).le (Riesz.omega_pos p q.le
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr h))⟩).le

private theorem lag_compare (p : 0 < α) (q : α < min 2 (n:ℝ))
    (u : ρ ≤ a) (v : ρ ≤ b) (z : ℝ) :
    seriesLag n α a b z ≤ seriesLag n α ρ ρ z := by
  by_cases h : z = 0
  · simp [seriesLag,Compactness.cylG0,h]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right h]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Riesz.omega_pos p q.le
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr h))⟩).le
  linarith [mul_le_mul_of_nonneg_right u (le_max_right z 0),
    mul_le_mul_of_nonneg_right v (le_max_right (-z) 0)]

/-- The lower product gap is uniform even without cutting away the two
ends of the hyperbola. -/
theorem product_gap (h : IsUnweightedSymmetric e) (ho : e.α < 2) (s : e.Q ≤ 1) :
    e.α / n ≤ e.P * e.Q - 1 := by
  have t := (sublinear_data e.toGlobal h.1 h.2 ho s).1
  have j := (Riesz.steinWeiss e.toGlobal.admissible).sumAB
  rw [show e.toGlobal.β = 0 from h.1,show e.toGlobal.γ = 0 from h.2,sub_zero,sub_zero] at j
  change e.toGlobal.a + e.toGlobal.b = n - e.toGlobal.α at j
  change e.toGlobal.α / n ≤ e.toGlobal.P * e.toGlobal.Q - 1
  rw [div_le_iff₀ (e.hα_pos.trans e.hα_lt)]
  have b : e.toGlobal.α * (e.toGlobal.P+1) * (e.toGlobal.Q+1) =
      (e.toGlobal.P * e.toGlobal.Q - 1) * (n:ℝ) := by
    rw [show e.toGlobal.α = n - (e.toGlobal.a + e.toGlobal.b) by linarith]
    linear_combination -(e.toGlobal.Q+1)*t.hP - (e.toGlobal.P+1)*t.hQ
  rw [← b]
  exact (le_mul_of_one_le_right t.hp.le (le_add_of_nonneg_left t.p.le)).trans
    (le_mul_of_one_le_right (mul_pos t.hp (add_pos t.p zero_lt_one)).le
      (le_add_of_nonneg_left t.q.le))

private def boxCap (n : ℕ) (ω R d : ℝ) :=
  (max 1 (ω/n)⁻¹) ^ ((1+R) * (1/d))

private theorem cap_le_box (w : 0 < ω / n) (q : 0 < Q) (h : Q ≤ R)
    (l : 0 < d) (u : d ≤ P*Q-1) : cap n ω P Q ≤ boxCap n ω R d := by
  let X := ω/(n:ℝ)
  have e : cap n ω P Q = X⁻¹ ^ ((1+Q) * (1/(P*Q-1))) := by
    change (X * X^Q) ^ (-(1/(P*Q-1))) = _
    have x : 0 < X := w
    rw [show X * X ^ Q = X ^ (1+Q) by rw [Real.rpow_add x,Real.rpow_one],
      Real.rpow_neg (Real.rpow_nonneg x.le _),Real.inv_rpow x.le,← Real.rpow_mul x.le]
  have a := l.trans_le u
  rw [e,boxCap]
  apply le_trans (Real.rpow_le_rpow (inv_pos.mpr w).le (le_max_right 1 X⁻¹)
    (show 0 ≤ (1+Q)*(1/(P*Q-1)) by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
    (mul_le_mul (add_le_add_right h 1) (one_div_le_one_div_of_le l u)
      (by positivity) (by linarith))

private def boxFactor (n : ℕ) (α ρ : ℝ) :=
  max 1 (Riesz.omegaSer n α (exp (-1)) 1 +
    exp (2*n) * ((n:ℝ)*exp n) * ∫ z, seriesLag n α ρ ρ z)

private theorem factor_le_box (h : Strip n α a b ω P Q) (p : 0 < ρ) (u : ρ ≤ a)
    (v : ρ ≤ b) : factor n α a b P ≤ boxFactor n α ρ := by
  have c : a + a*P = n := by linarith [h.hP]
  have l : a ≤ n := by linarith [mul_pos h.ha h.p]
  have j : a*P ≤ n := by linarith [h.ha]
  refine max_le_max le_rfl (add_le_add le_rfl ?_)
  have r (z) : 0 ≤ localLag n α a b z :=
    indicator_nonneg (fun z _ => lag_pos h.hp h.ho a b z) z
  apply mul_le_mul _ _ (integral_nonneg r) (by positivity)
  · rw [c]
    exact mul_le_mul (exp_le_exp.mpr (by linarith)) (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr l) (Nat.cast_nonneg _)) (by positivity) (exp_pos _).le
  · apply integral_mono_of_nonneg (ae_of_all _ r) (lag_int h.hp h.ho p p)
    filter_upwards with z
    by_cases i : z ∈ Ioo (-1:ℝ) 1
    · rw [localLag,indicator_of_mem i]
      exact lag_compare h.hp h.ho u v z
    · rw [localLag,indicator_of_notMem i]
      exact lag_pos h.hp h.ho _ _ _

private def boxMult (n : ℕ) (α ρ ω : ℝ) :=
  max 1 (boxFactor n α ρ / (ω/n)) * ω

private theorem major_le_box (h : Strip n α a b ω P Q) (p : 0 < ρ) (u : 2*ρ ≤ a)
    (v : 2*ρ ≤ b) (z : ℝ) :
    major n α a b ω P Q z ≤ boxMult n α ρ ω * seriesLag n α ρ ρ z := by
  have T : 0 ≤ θ Q := by unfold θ; linarith [h.small]
  have U : θ Q ≤ 1/2 := by unfold θ; linarith [h.q]
  have l := factor_le_box h p (by linarith) (by linarith)
  have m := div_le_div_of_nonneg_right l h.coeff.le
  have f := div_pos (factor_pos n α a b P) h.coeff
  have k : 0 ≤ boxMult n α ρ ω :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) h.hw.le
  apply mul_le_mul _ _ (lag_pos h.hp h.ho _ _ _) k
  · apply mul_le_mul_of_nonneg_right _ h.hw.le
    apply le_trans (rpow_le_rpow f.le (m.trans (le_max_right 1 _)) T)
    exact Real.rpow_le_self_of_one_le (le_max_left _ _) (by linarith)
  · exact lag_compare h.hp h.ho (by nlinarith [h.ha]) (by nlinarith [h.hb]) z

private def boxCost (n : ℕ) (α ω R d ρ : ℝ) :=
  (boxCap n ω R d ^ R * boxCap n ω R d ^ R) *
    (ω * ∫ z, |z| * seriesLag n α ρ ρ z)

private theorem box_one (r : 0 < R) (l : 0 < d) (n : ℕ) (ω : ℝ) :
    1 ≤ boxCap n ω R d :=
  Real.one_le_rpow (le_max_left _ _) (by positivity)

private theorem cost_le_box (h : Strip n α a b ω P Q) (r : 1 ≤ R) (l : 0 < d)
    (p : 0 < ρ) (w : P ≤ R) (u : d ≤ P*Q-1) (i : 2*ρ ≤ a) (j : 2*ρ ≤ b) :
    Cost n α a b ω P Q ≤ boxCost n α ω R d ρ := by
  have c := box_one (zero_lt_one.trans_le r) l n ω
  have m := h.small.trans r
  have e := cap_le_box h.coeff h.q m l u
  have f := cap_le_box h.coeff h.p w l (show d ≤ Q*P-1 by rwa [mul_comm])
  have z : 0 < cap n ω Q P :=
    rpow_pos_of_pos (mul_pos h.coeff (rpow_pos_of_pos h.coeff _)) _
  have y : 0 < boxCap n ω R d := zero_lt_one.trans_le c
  have g (t : ℝ) : 0 ≤ |t| * lag n α a b ω t :=
    mul_nonneg (abs_nonneg t) (mul_nonneg h.hw.le (lag_pos h.hp h.ho _ _ _))
  apply mul_le_mul _ _ (integral_nonneg g) (by positivity)
  · exact mul_le_mul ((rpow_le_rpow h.cap_pos.le e h.p.le).trans
      (rpow_le_rpow_of_exponent_le c w))
      ((rpow_le_rpow z.le f h.q.le).trans (rpow_le_rpow_of_exponent_le c m))
      (rpow_nonneg z.le _) (rpow_nonneg y.le _)
  · rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ g) ((lag_moment h.hp h.ho p p).const_mul ω)
    filter_upwards with t
    rw [lag,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (lag_compare h.hp h.ho (by linarith) (by linarith) _) (abs_nonneg _)) h.hw.le

/-- The truncation uses a common exponent for *all* solutions and
parameters. The row function is chosen to have precisely the desired
energy when raised to this exponent. -/
private theorem arc_truncation (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hw : 0 < ω) (r : 1 ≤ R) (l : 0 < d) (p : 0 < ρ) :
    ∃ A ≥ 0, ∀ {a b P Q : ℝ}, Strip n α a b ω P Q → P ≤ R → d ≤ P*Q-1 →
      2*ρ ≤ a → 2*ρ ≤ b → ∀ {u v : ℝ → ℝ}, Sol n α a b ω P Q u v →
      ∀ {T : Op} {m : ℕ}, Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)) →
      Index T (√(P*Q))⁻¹ m → (m:ℝ) * ((√R)⁻¹/2)^2 ≤ A * Joint.S P u := by
  let β := (R+1)/(d/2)
  have pr := zero_lt_one.trans_le r
  have pb : 0 < β := by unfold β; positivity
  let C := boxCap n ω R d
  let M := C ^ R
  have pc : 1 ≤ C := box_one pr l n ω
  have pm : 0 ≤ M := zero_le_one.trans (Real.one_le_rpow pc pr.le)
  let H := M * boxMult n α ρ ω
  have ph : 0 ≤ H := mul_nonneg pm (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hw.le)
  have τ : 0 < (√R)⁻¹ := by positivity
  obtain ⟨A,pa,D⟩ := truncation τ pm pb
    (measurable_const.mul (seriesLag_measurable n α ρ ρ))
    ((lag_int hp ho p p).const_mul H) (fun z => mul_nonneg ph (lag_pos hp ho _ _ z))
  refine ⟨A,pa,?_⟩
  intro a b P Q h w j i k u v s T m rep ind
  have y : P*Q ≤ R := (mul_le_of_le_one_right h.p.le h.small).trans w
  have bnd (t) : u t ≤ C := (h.maxima s t).1.trans
    (cap_le_box h.coeff h.q (h.small.trans r) l j)
  let x := (P+1)/β
  have px : 0 < x := div_pos (add_pos h.p zero_lt_one) pb
  have xk : x ≤ κ P Q := by
    have a1 : (d/2)*β = R+1 := mul_div_cancel₀ _ (half_pos l).ne'
    exact (div_le_iff₀ pb).mpr ((show P+1 ≤ (d/2)*β by linarith).trans
      (mul_le_mul_of_nonneg_right (show d/2 ≤ κ P Q from div_le_div_of_nonneg_right j
        (by norm_num)) pb.le))
  have kr : κ P Q ≤ R := by unfold κ; linarith
  let U := fun t => u t ^ x
  have bU (t) : U t ∈ Icc (0:ℝ) M :=
    ⟨rpow_nonneg (s.hu.pos _).le _,(rpow_le_rpow (s.hu.pos _).le (bnd t) px.le).trans
      (rpow_le_rpow_of_exponent_le pc (xk.trans kr))⟩
  have massU : (fun t => U t ^ β) = fun t => u t ^ (P+1) := by
    ext t
    rw [show U t = u t ^ ((P+1)/β) from rfl,← rpow_mul (s.hu.pos _).le,
      div_mul_cancel₀ _ pb.ne']
  have intU : Integrable (fun t => U t ^ β) := massU.symm ▸ energy_int s.hu
  have dom (q t : ℝ) : ‖adjKernel P Q u v (lag n α a b ω) q t‖ ≤
      U t * (H * seriesLag n α ρ ρ (q-t)) := by
    have a1 : u t ^ κ P Q ≤ U t * M := by
      have d1 : u t ^ (κ P Q - x) ≤ M :=
        (rpow_le_rpow (s.hu.pos _).le (bnd t) (sub_nonneg.mpr xk)).trans
          (rpow_le_rpow_of_exponent_le pc (by linarith))
      simpa only [U,← Real.rpow_add (s.hu.pos t),show x + (κ P Q - x) = κ P Q by ring] using
        mul_le_mul_of_nonneg_left d1 (rpow_nonneg (s.hu.pos t).le x)
    apply (h.bound s q t).trans
    rw [show H = M * boxMult n α ρ ω from rfl, mul_assoc M, ← mul_assoc (U t)]
    exact mul_le_mul a1 (major_le_box h p i k _) (h.majorant.2.2 _)
      (mul_nonneg (bU _).1 pm)
  obtain ⟨_,_,g,b1,b2,b3⟩ := D T _ U rep (h.joint s).measK
    (s.hu.diff.continuous.measurable.pow_const _) bU intU dom
  have lo : (√R)⁻¹ ≤ (√(P*Q))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (mul_pos h.p h.q)) (Real.sqrt_le_sqrt y)
  obtain ⟨X,x1,x2⟩ := directions τ m (T := T) (fun j e => lo.trans_lt (ind.high j e))
  rw [massU] at b3
  exact (truncated_index τ g b1 b2 x1 x2).trans b3

private theorem arc_bounds (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hw : 0 < ω) (r : 1 ≤ R) (l : 0 < d) (p : 0 < ρ) :
    ∃ A > 0, ∃ B > 0, ∀ {a b P Q : ℝ}, Strip n α a b ω P Q → P ≤ R → d ≤ P*Q-1 →
      2*ρ ≤ a → 2*ρ ≤ b → ∀ {u v : ℝ → ℝ}, Sol n α a b ω P Q u v →
      ∀ {T : Op} {m : ℕ}, Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)) →
      Index T (√(P*Q))⁻¹ m → 1 ≤ m →
      ω * Joint.S P u ≤ A*m ∧ (m:ℝ) ≤ B * (ω * Joint.S P u) := by
  obtain ⟨D,_,f⟩ := arc_truncation hp ho hw r l p
  let L := (√(1+d))⁻¹
  have pL : 0 < L := by unfold L; positivity
  have uL : L < 1 := inv_lt_one_of_one_lt₀
    (by simpa using Real.sqrt_lt_sqrt zero_le_one (show 1 < 1+d by linarith))
  let W := boxCost n α ω R d ρ
  let X := 8 * W / (1 - L^2)
  let Y := D / ((√R)⁻¹/2)^2
  refine ⟨ω * (|X|+1),by positivity,(|Y|+1)/ω,by positivity,?_⟩
  intro a b P Q h w u i j x y s T m rep ind m1
  have pr := zero_lt_one.trans_le r
  have ps := (h.joint s).positive
  have cut := h.cut s rep ind
  have lo : (√(P*Q))⁻¹ ≤ L :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have c := cost_le_box h r l p w u i j
  have pn : 0 ≤ W := h.cost_nn.trans c
  have a1 : 1 - 4*((m:ℝ)+1)*W/Joint.S P x ≤ L^2 := by
    refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (by positivity)) ps.le) 1) ?_
    exact cut.trans (pow_le_pow_left₀ (by positivity) lo 2)
  have a2 : (m:ℝ)*(L/2)^2 ≤ ((m:ℝ)*(L/2)^2/Joint.S P x)*Joint.S P x :=
    (div_mul_cancel₀ _ ps.ne').symm.le
  have i1 : Joint.S P x ≤ X*m :=
    (Secant.index_energy m1 ps pn pL uL a1 le_rfl a2).1
  have i2 : (m:ℝ) ≤ Y * Joint.S P x := by
    rw [show Y = D / ((√R)⁻¹/2)^2 from rfl,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    exact f h w u i j s rep ind
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (i1.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self X]) (Nat.cast_nonneg m))) hw.le
  · rw [← mul_assoc,div_mul_cancel₀ _ hw.ne']
    exact i2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Y]) ps.le)

/-- Uniform over every bounded box. No regular parametrization of the
arc, nor continuity of the solution or index, is assumed. -/
theorem uniform_index_box (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (r : 1 ≤ R) :
    ∃ A > 0, ∃ B > 0, ∀ e : BareExponents n, e.α = α →
      IsUnweightedSymmetric e → e.Q ≤ 1 → e.P ≤ R →
      ∀ x : Pair, normalized e x → ∀ m, radialIndex e x m →
        1 ≤ m ∧ mass e x ≤ A*m ∧ (m:ℝ) ≤ B * mass e x := by
  have pn : 0 < (n:ℝ) := hp.trans (lt_min_iff.mp ho).2
  have hn : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast pn)
  have pr := zero_lt_one.trans_le r
  let ρ := (n:ℝ)/(R+1)/2
  obtain ⟨A,a1,B,b1,f⟩ := arc_bounds hp ho (area_pos hn) r (div_pos hp pn)
    (show 0 < ρ by unfold ρ; positivity)
  refine ⟨A,a1,B,b1,?_⟩
  intro e he s q w x hx m hm
  have t : e.α < 2 := he.trans_lt (lt_min_iff.mp ho).1
  obtain ⟨h,k⟩ := sublinear_data e.toGlobal s.1 s.2 t q
  have g := k x ((normalized_iff s t).mp hx)
  change Strip n e.α e.a e.b (area n) e.P e.Q at h
  change Sol n e.α e.a e.b (area n) e.P e.Q x.1 x.2 at g
  obtain ⟨T,rep,ind⟩ := radialIndex_iff.mp hm
  have gap := product_gap s t q
  rw [he] at h g rep gap
  have i : 2 * ρ ≤ e.a := by
    rw [show 2*ρ = n/(R+1) by unfold ρ; ring]
    exact div_le_div_of_nonneg_left pn.le (add_pos h.p zero_lt_one) (by linarith)
  have j : 2 * ρ ≤ e.b := by
    rw [show 2*ρ = n/(R+1) by unfold ρ; ring]
    exact div_le_div_of_nonneg_left pn.le (add_pos h.q zero_lt_one) (by linarith)
  have m1 := (count_eq hm) ▸ (count_spec s t q hx).2
  exact ⟨m1,f h w gap i j g rep ind m1⟩

/-- The two energy-index estimates on an arbitrary compact subarc, for
either orientation of the critical hyperbola and all Euclidean solutions. -/
theorem compact_arc_index_energy (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {K : Set (ℝ × ℝ)} (hc : IsCompact K) :
    ∃ A > 0, ∃ B > 0, ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      (e.P,e.Q) ∈ K → min e.P e.Q ≤ 1 →
      ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
        ∀ x, centered e x U V →
          let m := count (orient e) x
          radialIndex (orient e) x m ∧ 1 ≤ m ∧ energy e U ≤ A*m ∧ (m:ℝ) ≤ B * energy e U := by
  obtain ⟨L,l⟩ := hc.bddAbove_image continuous_fst.continuousOn
  obtain ⟨R,r⟩ := hc.bddAbove_image continuous_snd.continuousOn
  obtain ⟨A,a1,B,b1,f⟩ := uniform_index_box hp ho (le_max_left 1 (max L R))
  refine ⟨A,a1,B,b1,?_⟩
  intro e he s k b U V sol
  have t : e.α < 2 := he.trans_lt (lt_min_iff.mp ho).1
  obtain ⟨j,u,w⟩ := orient_data s t b
  have i : (orient e).α = α := by unfold orient; split <;> exact he
  have z : (orient e).P ≤ max 1 (max L R) := by
    unfold orient
    split
    · exact le_max_of_le_right (le_max_of_le_left (l ⟨_,k,rfl⟩))
    · exact le_max_of_le_right (le_max_of_le_right (r ⟨_,k,rfl⟩))
  refine ⟨centered_exists s t b sol,fun x hx => ?_⟩
  have m := (count_spec j u w hx.1).1
  dsimp only
  rw [(centered_mass s t hx).1]
  exact ⟨m,f _ i j w z x hx.1 _ m⟩

end Arc

/-! ## Quantitative loss of coercivity for the actual variational infimum -/

section Weights

open SmoothDependence (Density inputs logKernel frozen_integral inputs_unit baseMeasure)
open LiebExistence (sharpConst sharpConst_pos abs_pairing_le_sharpConst_unit)

/-- Fix the unweighted effective exponents while introducing both powers
of the spatial weights. -/
def based (e d : BareExponents n) : Prop :=
  d.α = e.α ∧ d.a = e.a+d.β ∧ d.b = e.b+d.γ

private theorem inverse_shift {d : BareExponents n} (h : based e d) :
    1/d.p = 1/e.p - d.β/n ∧ 1/d.q = 1/e.q - d.γ/n := by
  obtain ⟨_,p,q⟩ := h
  rw [d.a_eq,e.a_eq] at p
  rw [d.b_eq,e.b_eq] at q
  constructor
  · apply (mul_left_cancel₀ e.dim_pos.ne')
    rw [mul_sub,mul_div_cancel₀ _ e.dim_pos.ne']
    linarith
  · apply (mul_left_cancel₀ e.dim_pos.ne')
    rw [mul_sub,mul_div_cancel₀ _ e.dim_pos.ne']
    linarith

private theorem vertex (o : IsUnweightedSymmetric e) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (s : u+v < e.α) :
    ∃ d : BareExponents n, based e d ∧ d.β = u ∧ d.γ = v := by
  let x := 1/e.p - u/n
  let y := 1/e.q - v/n
  have n1 := e.dim_pos
  have p : 1/e.p < 1 := (div_lt_one e.p_pos).mpr e.hp
  have q : 1/e.q < 1 := (div_lt_one e.q_pos).mpr e.hq
  have c := e.hcrit
  rw [o.1,o.2,add_zero,add_zero] at c
  have a : x + y + ((n:ℝ) - e.α + u + v)/n = 2 := by
    unfold x y
    rw [add_div,add_div]
    linarith
  have i : ((n:ℝ) - e.α + u + v)/n < 1 := (div_lt_one n1).mpr (by linarith)
  have l : x < 1 := (sub_le_self _ (div_nonneg hu n1.le)).trans_lt p
  have k : y < 1 := (sub_le_self _ (div_nonneg hv n1.le)).trans_lt q
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have ex : (n:ℝ) * (1-1/x⁻¹) = e.a + u := by
    rw [one_div,inv_inv,e.a_eq,show x = 1/e.p-u/n from rfl]
    field_simp
    ring
  have ey : (n:ℝ) * (1-1/y⁻¹) = e.b + v := by
    rw [one_div,inv_inv,e.b_eq,show y = 1/e.q-v/n from rfl]
    field_simp
    ring
  have pe : 0 < e.a := by linarith [e.A_pos,e.hβ]
  have qe : 0 < e.b := by linarith [e.B_pos,e.hγ]
  let d : BareExponents n := ⟨e.hn,e.α,x⁻¹,y⁻¹,u,v,e.hα_pos,e.hα_lt,
    one_lt_inv₀ px |>.mpr l,one_lt_inv₀ py |>.mpr k,hu,hv,s,by linarith,
    by linarith,by simpa only [one_div,inv_inv] using a⟩
  exact ⟨d,⟨rfl,d.a_eq.trans ex,d.b_eq.trans ey⟩,rfl,rfl⟩

private def drift (m : Density n) (x : Space n) :=
  log (m.val x)/n + log ‖x‖

private theorem log_shift {d : BareExponents n} (o : IsUnweightedSymmetric e)
    (h : based e d) (m w : Density n) (z : Space n × Space n) :
    logKernel d.toGlobal m w z = logKernel e.toGlobal m w z -
      d.β * drift m z.1 - d.γ * drift w z.2 := by
  obtain ⟨p,q⟩ := inverse_shift h
  simp only [logKernel,drift,BareExponents.toGlobal_α,BareExponents.toGlobal_p,
    BareExponents.toGlobal_r,BareExponents.toGlobal_β,BareExponents.toGlobal_γ,
    o.1,o.2,h.1,p,q]
  ring

private theorem exp_triangle {x y z s u v : ℝ} (p : 0 < s)
    (a : 0 ≤ u) (b : 0 ≤ v) (c : u+v ≤ s) :
    exp (x-u*y-v*z) ≤ exp x + u/s*exp (x-s*y) + v/s*exp (x-s*z) := by
  let X := x-u*y-v*z
  have j (t : ℝ) : exp X * (t-X+1) ≤ exp t := by
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-X)) (exp_pos X).le
    rwa [← exp_add,add_sub_cancel] at k
  have r := mul_le_mul_of_nonneg_left (j x) (sub_nonneg.mpr c)
  have l := mul_le_mul_of_nonneg_left (j (x-s*y)) a
  have g := mul_le_mul_of_nonneg_left (j (x-s*z)) b
  apply (mul_le_mul_iff_right₀ p).mp
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc s (v/s),
    mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
  unfold X at *
  linear_combination r + l + g + mul_nonneg (add_nonneg a b) (exp_pos x).le

/-- Change the exponent without changing the probability density. -/
def repower (p q : ℝ) (f : Space n → ℝ) (x : Space n) := f x ^ (p/q)

private theorem slot {f : Space n → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a : AEMeasurable f volume) (b : ∀ᵐ x, 0 ≤ f x) (h : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    AEMeasurable (repower p q f) volume ∧ (∀ᵐ x, 0 ≤ repower p q f x) ∧
    eLpNorm (repower p q f) (ENNReal.ofReal q) volume = 1 ∧
    ∀ᵐ x, bareMazurMap q (repower p q f x) = bareMazurMap p (f x) := by
  have m : AEMeasurable (repower p q f) volume := a.pow_const _
  have l : ∀ᵐ x, 0 ≤ repower p q f x := b.mono fun _ t => rpow_nonneg t _
  refine ⟨m,l,(eLpNorm_eq_one_iff_memLp_integral hq m).mpr ?_,?_⟩
  · have d : (∫ x, |repower p q f x| ^ q) = 1 := by
      refine (integral_congr_ae ?_).trans ((eLpNorm_eq_one_iff_memLp_integral hp a).mp h).2
      filter_upwards [b,l] with x i j
      rw [abs_of_nonneg j,abs_of_nonneg i,repower,← rpow_mul i,div_mul_cancel₀ _ hq.ne']
    have i := Integrable.of_integral_ne_zero (ne_of_eq_of_ne d one_ne_zero)
    refine ⟨(integrable_norm_rpow_iff m.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_,d⟩
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq.le] using i
  filter_upwards [b,l] with x i j
  rw [mazur_power hq j,mazur_power hp i,repower,← rpow_mul i,← mul_div_assoc,
    div_mul_cancel₀ _ hq.ne']

theorem repower_unit {d : BareExponents n} {f g : Space n → ℝ} (a : unitInputs d f g)
    (e : BareExponents n) :
    unitInputs e (repower d.p e.p f) (repower d.q e.q g) ∧
    ∀ᵐ x, bareMazurMap e.p (repower d.p e.p f x) = bareMazurMap d.p (f x) ∧
      bareMazurMap e.q (repower d.q e.q g x) = bareMazurMap d.q (g x) := by
  obtain ⟨u,v,r,s,h,k⟩ := a
  obtain ⟨i,j,m,l⟩ := slot d.p_pos e.p_pos u r h
  obtain ⟨I,J,M,L⟩ := slot d.q_pos e.q_pos v s k
  exact ⟨⟨i,I,j,J,m,M⟩,l.and L⟩

private theorem inputs_global {d : BareExponents n} {f g : Space n → ℝ} (a : unitInputs d f g) :
    d.toGlobal.unitPair (f,g) :=
  (unitPair_iff_eLpNorm_eq_one d f g).mpr ⟨a.1,a.2.1,a.2.2.2.2⟩

private theorem pairing_transfer (o : IsUnweightedSymmetric e) :
    ∃ C > 0, ∀ d : BareExponents n, based e d → totalWeight d ≤ e.α/2 →
    ∀ f g, unitInputs d f g →
      d.toGlobal.pairing (f,g) ≤ e.toGlobal.pairing (repower d.p e.p f,repower d.q e.q g)
        + C * totalWeight d := by
  let s := e.α/2
  have p : 0 < s := half_pos e.hα_pos
  obtain ⟨a,i,r,t⟩ := vertex o p.le (le_refl 0) (by unfold s; linarith [e.hα_pos])
  obtain ⟨b,j,l,k⟩ := vertex o (le_refl 0) p.le (by unfold s; linarith [e.hα_pos])
  have pa := sharpConst_pos a.toGlobal
  have pb := sharpConst_pos b.toGlobal
  refine ⟨(sharpConst a.toGlobal + sharpConst b.toGlobal)/s,by positivity,?_⟩
  intro d h q f g u
  let z := fun m : BareExponents n => (repower d.p m.p f,repower d.q m.q g)
  let F := fun m : BareExponents n => SmoothDependence.kernelPair m.toGlobal (z m)
  have hu (m : BareExponents n) : m.toGlobal.unitPair (z m) := inputs_global (repower_unit u m).1
  have fi (m) : Integrable (F m) (baseMeasure n) :=
    LiebExistence.pairing_integrable_prod _ (hu m).1 (hu m).2.1
  have eq (m) : (∫ x, F m x ∂baseMeasure n) = m.toGlobal.pairing (z m) :=
    (LiebExistence.pairing_eq_integral_prod _ (hu m).1 (hu m).2.1).symm
  have le (m) : (∫ x, F m x ∂baseMeasure n) ≤ sharpConst m.toGlobal :=
    (eq m).trans_le ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit _ (hu m)))
  have a1 : (∫ x, F d x ∂baseMeasure n) ≤
      ∫ x, F e x + d.β/s * F a x + d.γ/s * F b x ∂baseMeasure n := by
    apply integral_mono_ae (fi d) (((fi e).add ((fi a).const_mul _)).add ((fi b).const_mul _))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae u.2.2.1,
      Measure.quasiMeasurePreserving_snd.ae u.2.2.2.1,
      Measure.quasiMeasurePreserving_fst.ae (LiebExistence.ae_ne_zero e.toGlobal),
      Measure.quasiMeasurePreserving_snd.ae (LiebExistence.ae_ne_zero e.toGlobal),
      LiebExistence.ae_prod_ne e.toGlobal] with x hf hg hx hy hn
    change F d x ≤ F e x + d.β/s * F a x + d.γ/s * F b x
    rcases hf.eq_or_lt with m|m
    · have zero (c) : F c x = 0 := by
        simp [F,z,SmoothDependence.kernelPair,repower,← m,
          Real.zero_rpow (div_pos d.p_pos c.p_pos).ne']
      simp only [zero,mul_zero,add_zero,le_refl]
    rcases hg.eq_or_lt with w|w
    · have zero (c) : F c x = 0 := by
        simp [F,z,SmoothDependence.kernelPair,repower,← w,
          Real.zero_rpow (div_pos d.q_pos c.q_pos).ne']
      simp only [zero,mul_zero,add_zero,le_refl]
    let X := log (f x.1) * (d.p/e.p) + log (g x.2) * (d.q/e.q) +
      log ‖x.1-x.2‖ * (e.α-n)
    let Y := log (f x.1) * d.p/n + log ‖x.1‖
    let Z := log (g x.2) * d.q/n + log ‖x.2‖
    have logF (c) (hc : based e c) : F c x = exp (X-c.β*Y-c.γ*Z) := by
      obtain ⟨j₁,j₂⟩ := inverse_shift hc
      simp only [F,z,SmoothDependence.kernelPair,OddReflection.riesz,repower,
        BareExponents.toGlobal_β,BareExponents.toGlobal_γ,BareExponents.toGlobal_α,hc.1,
        Real.rpow_def_of_pos m,Real.rpow_def_of_pos w,Real.rpow_def_of_pos (norm_pos_iff.mpr hx),
        Real.rpow_def_of_pos (norm_pos_iff.mpr hy),
        Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),← Real.exp_add]
      congr 1
      unfold X Y Z
      linear_combination log (f x.1) * d.p * j₁ + log (g x.2) * d.q * j₂
    have base : based e e := ⟨rfl,by rw [o.1,add_zero],by rw [o.2,add_zero]⟩
    rw [logF d h,logF e base,logF a i,logF b j,o.1,o.2,r,t,l,k]
    simp only [zero_mul,sub_zero]
    exact exp_triangle p d.hβ d.hγ q
  rw [integral_add ((fi e).fun_add ((fi a).const_mul _)) ((fi b).const_mul _),
    integral_add (fi e) ((fi a).const_mul _),integral_const_mul,integral_const_mul,
    eq d,eq e] at a1
  have a2 := a1.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le a) (div_nonneg d.hβ p.le)))
    (mul_le_mul_of_nonneg_left (le b) (div_nonneg d.hγ p.le)))
  have self : z d = (f,g) := by
    apply Prod.ext <;> funext x
    · simp [z,repower,div_self d.p_pos.ne']
    · simp [z,repower,div_self d.q_pos.ne']
  rw [self] at a2
  apply a2.trans
  unfold totalWeight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,add_assoc]
  apply add_le_add le_rfl
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg d.hβ pb.le,mul_nonneg d.hγ pa.le]) p.le

/-- One-sided estimate for the sharp constant on the closed weight cone. -/
theorem sharp_upper (o : IsUnweightedSymmetric e) :
    ∃ C > 0, ∀ d : BareExponents n, based e d → totalWeight d ≤ e.α/2 →
      (sharpSWConstant d).toReal ≤ (sharpSWConstant e).toReal + C * totalWeight d := by
  obtain ⟨C,p,b⟩ := pairing_transfer o
  refine ⟨C,p,fun d h t => ?_⟩
  obtain ⟨F,hF,m,_⟩ := LiebExistence.exists_extremal d.toGlobal
  obtain ⟨x,y,i,j⟩ := (unitPair_iff_eLpNorm_eq_one d _ _).mp hF.1
  have u : unitInputs d F.1 F.2 :=
    ⟨x,y,hF.2.1.mono fun _ l => l.1,hF.2.1.mono fun _ l => l.2,i,j⟩
  rw [BareBridge.sharpSWConstant_eq_global_sharp,BareBridge.sharpSWConstant_eq_global_sharp]
  change sharpConst d.toGlobal ≤ sharpConst e.toGlobal + _
  rw [← m]
  exact (b d h t _ _ u).trans (add_le_add
    ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit _ (inputs_global (repower_unit u e).1))) le_rfl)

/-- Continuous, strictly decreasing, centered probability representative of
an optimizer component, obtained directly from the Euler potential. -/
private theorem center_density {p c : ℝ} {F U : Space n → ℝ} {z : Space n}
    (hp : 1 < p) (pc : 0 < c) (h : ∀ᵐ x, 0 ≤ F x) (a : (∫ x, |F x|^p) = 1)
    (m : ∀ᵐ x, c * F (x+z) ^ (p-1) = U x) (u : Continuous U)
    (r : MovingPlanes.RadialStrict U) (b : ∀ x, 0 < U x) :
    ∃ d : Density n, Continuous d.val ∧ (∀ x, 0 < d.val x) ∧
      MovingPlanes.RadialStrict d.val ∧ ∀ᵐ x, d.input p x = F (x+z) := by
  let g := fun x => (U x/c) ^ (1/(p-1))
  let f := fun x => g x ^ p
  have q := sub_pos.mpr hp
  have j := zero_lt_one.trans hp
  have k : 0 < 1/(p-1) := by positivity
  have pg (x) : 0 < g x := rpow_pos_of_pos (div_pos (b x) pc) _
  have pf (x) : 0 < f x := rpow_pos_of_pos (pg x) _
  have eq : ∀ᵐ x, g x = F (x+z) := by
    filter_upwards [m,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae h]
      with x hx hy
    unfold g
    rw [← hx,mul_div_cancel_left₀ _ pc.ne',← Real.rpow_mul hy,
      mul_one_div_cancel q.ne',rpow_one]
  have integral : (∫ x, f x) = 1 := by
    rw [← a,← integral_add_right_eq_self (fun x => |F x|^p) z]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [← hx,abs_of_pos (pg x)]
  have i : Integrable f := by
    by_contra t
    rw [integral_undef t] at integral
    exact zero_ne_one integral
  have cf : Continuous f := by
    unfold f g
    fun_prop (disch := positivity)
  refine ⟨⟨f,i,ae_of_all _ pf,integral⟩,cf,pf,⟨?_,?_⟩,?_⟩
  · intro x y l
    change f x = f y
    simp only [f,g,r.1 l]
  · intro x y l v
    exact Real.rpow_lt_rpow (pg y).le (Real.rpow_lt_rpow (div_pos (b y) pc).le
      (div_lt_div_of_pos_right (r.2 x y l v) pc) k) j
  · filter_upwards [eq] with x hx
    change (g x ^ p) ^ (1/p) = _
    rw [← rpow_mul (pg x).le,mul_one_div_cancel j.ne',rpow_one,hx]

private theorem centered_optimizer (o : IsUnweightedSymmetric e) :
    ∃ m w : Density n, Continuous m.val ∧ Continuous w.val ∧
      (∀ x, 0 < m.val x) ∧ (∀ x, 0 < w.val x) ∧
      MovingPlanes.RadialStrict m.val ∧ MovingPlanes.RadialStrict w.val ∧
      e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal := by
  obtain ⟨F,h,p,_⟩ := LiebExistence.exists_extremal e.toGlobal
  have s := (Unconditional.extremal_to_solves_unconditional _ h).1
  obtain ⟨z,U,V,a,b,c,d,i,j,_,_,_,_,_,_,_,_,l,r⟩ :=
    CenterProof.unweighted_solutions e.toGlobal o.1 o.2 s
  have pos : 0 < e.toGlobal.pairing F := p.symm ▸ sharpConst_pos _
  obtain ⟨m,mc,mh,mr,mf⟩ := center_density e.hp (z := z) (F := F.1)
    (by positivity) (h.2.1.mono fun _ g => g.1) h.1.2.2.1 a c l.2.1 i
  obtain ⟨w,wc,wh,wr,wf⟩ := center_density e.hq (z := z) (F := F.2)
    (by positivity) (h.2.1.mono fun _ g => g.2) h.1.2.2.2 b d r.2.1 j
  have l1 : e.toGlobal.β = 0 := o.1
  have l2 : e.toGlobal.γ = 0 := o.2
  refine ⟨m,w,mc,wc,mh,wh,mr,wr,?_⟩
  rw [← p,Global.Exponents.pairing,Global.Exponents.pairing,
    ← integral_add_right_eq_self (fun x => F.1 x * e.toGlobal.potential
      e.toGlobal.β e.toGlobal.γ F.2 x) z]
  apply integral_congr_ae
  filter_upwards [mf] with x hx
  change m.input e.p x * _ = _
  rw [hx]
  congr 1
  simp only [Global.Exponents.potential,OddReflection.riesz,l1,l2,neg_zero,rpow_zero,
    one_mul,mul_one]
  rw [← integral_add_right_eq_self
    (fun y => ‖x+z-y‖ ^ (-((n:ℝ)-e.toGlobal.α)) * F.2 y) z]
  apply integral_congr_ae
  filter_upwards [wf] with y hy
  rw [show x+z-(y+z) = x-y by abel,← hy]
  rfl

private def shifted (m : Density n) (z : Space n) : Density n where
  val x := m.val (x + z)
  int := m.int.comp_add_right z
  pos := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae m.pos
  mass := (integral_add_right_eq_self m.val z).trans m.mass

private theorem translated_optimum (o : IsUnweightedSymmetric e) (m w : Density n)
    (h : e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal) (z : Space n) :
    e.toGlobal.pairing (inputs e.toGlobal (shifted m z) (shifted w z)) =
      sharpConst e.toGlobal := by
  rw [← h,← (frozen_integral _ _ _).2,← (frozen_integral _ m w).2]
  rw [← integral_add_right_eq_self (μ := baseMeasure n)
    (fun p => exp (logKernel e.toGlobal m w p)) (z,z)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [logKernel,shifted,BareExponents.toGlobal_β,BareExponents.toGlobal_γ,
    o.1,o.2,zero_mul,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

private theorem drift_upper (e : BareExponents n) {m : Density n}
    (u : Continuous m.val) (p : ∀ x, 0 < m.val x) (h : MovingPlanes.RadialStrict m.val)
    (z : Space n) : ∃ C > 0, ∀ᵐ x, drift (shifted m z) x ≤ C := by
  let B := volume.real (Metric.ball (0 : Space n) 1)
  have b : 0 < B := LiebExistence.volume_real_ball_one_pos e.toGlobal
  have i : MemLp m.val (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable]
    exact m.int
  have g : LiebExistence.RadialAntitonePos m.val := by
    refine ⟨fun x => (p x).le,fun x y hx l => ?_⟩
    exact l.eq_or_lt.elim (fun r => (h.1 r).symm.le) (fun r => (h.2 x y hx r).le)
  have j : (∫ x, |m.val x| ^ (1:ℝ)) ≤ 1 := by
    simp only [rpow_one,fun x => abs_of_pos (p x),m.mass,le_refl]
  have f (x) (hx : x ≠ 0) : m.val x ≤ 1 / (B * ‖x‖^n) := by
    simpa using LiebExistence.radial_pointwise_decay e.toGlobal zero_lt_one zero_le_one i g j hx
  let R := 2*‖z‖+2
  have pR : 2 ≤ R := by unfold R; linarith [norm_nonneg z]
  obtain ⟨A,H⟩ := (isCompact_closedBall (0 : Space n) R).bddAbove_image
    (u.comp (continuous_id.add (continuous_const (y := z)))).continuousOn
  let C := (|A|+1/B)*R^n
  have n1 := e.dim_pos
  refine ⟨|log C/n|+1,by positivity,?_⟩
  filter_upwards [LiebExistence.ae_ne_zero e.toGlobal] with x hx
  have a := norm_pos_iff.mpr hx
  have l : m.val (x+z) * ‖x‖^n ≤ C := by
    rcases le_or_gt ‖x‖ R with r|r
    · apply mul_le_mul _ (pow_le_pow_left₀ a.le r n) (pow_nonneg a.le _) (by positivity)
      have y : m.val (x+z) ≤ A :=
        H ⟨x,by rw [Metric.mem_closedBall,dist_zero_right]; exact r,rfl⟩
      exact y.trans ((le_abs_self A).trans (le_add_of_nonneg_right (by positivity)))
    · have k : ‖x‖ ≤ 2*‖x+z‖ := by
        have t := norm_sub_le (x+z) z
        rw [add_sub_cancel_right] at t
        unfold R at r
        linarith
      have a' : 0 < ‖x+z‖ := by linarith
      have q := (le_div_iff₀ (mul_pos b (pow_pos a' n))).mp
        (f _ (norm_pos_iff.mp a'))
      have v : m.val (x+z)*‖x+z‖^n ≤ 1/B :=
        (le_div_iff₀ b).mpr (by linarith)
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le k n) (p _).le).trans
      rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc]
      exact mul_le_mul (v.trans (le_add_of_nonneg_left (abs_nonneg _)))
        (pow_le_pow_left₀ (by norm_num) pR n) (by positivity) (by positivity)
  have t := Real.log_le_log (mul_pos (p _) (pow_pos a _)) l
  rw [Real.log_mul (p _).ne' (pow_pos a n).ne',Real.log_pow] at t
  change log (m.val (x+z))/n + log ‖x‖ ≤ _
  apply le_trans _ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have y := div_le_div_of_nonneg_right t n1.le
  rw [add_div,mul_div_cancel_left₀ _ n1.ne'] at y
  exact y

theorem weighted_even (h : IsWeighted e) {F G : Space n → ℝ} (o : IsBareExtremal e F G) :
    ∀ᵐ x, F x = F (-x) := by
  have g := (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp o
  have q := (Unconditional.extremal_pairing_eq_sharpConst _ g).2
  have s := (Unconditional.extremal_to_solves_unconditional _ g).1
  obtain ⟨U,_,a,_,_,_,m,_⟩ := MovingPlanes.weighted_solutions e.toGlobal h s
  have t := a.and o.2.2.1
  filter_upwards [t,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae t]
    with x i j
  apply (Real.rpow_left_inj i.2 j.2 (sub_pos.mpr e.hp).ne').mp
  have l := i.1.trans ((m.2.1.1 (norm_neg x).symm).trans j.1.symm)
  exact mul_left_cancel₀ (by positivity) l

private def oddCost (m : Density n) :=
  (∫ x, (√(m.val x) - √(m.val (-x)))^2) / 4

private theorem odd_integrable (m : Density n) :
    Integrable (fun x => (√(m.val x) - √(m.val (-x)))^2) := by
  have j := m.int.comp_neg
  apply ((m.int.add j).const_mul (2:ℝ)).mono'
  · exact ((continuous_sqrt.comp_aestronglyMeasurable m.int.aestronglyMeasurable).sub
      (continuous_sqrt.comp_aestronglyMeasurable j.aestronglyMeasurable)).pow 2
  filter_upwards [m.pos,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae m.pos]
    with x p q
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ 2*(m.val x + m.val (-x))
  nlinarith [Real.sq_sqrt p.le,Real.sq_sqrt q.le, sq_nonneg (√(m.val x) + √(m.val (-x)))]

private theorem shifted_odd {m : Density n} (u : Continuous m.val) (p : ∀ x, 0 < m.val x)
    (h : MovingPlanes.RadialStrict m.val) {z : Space n} (hz : 0 < ‖z‖) :
    0 < oddCost (shifted m z) := by
  apply div_pos _ (by norm_num)
  apply (integral_nonneg (fun _ => sq_nonneg _)).lt_of_ne
  intro a
  have w := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (odd_integrable (shifted m z))).mp a.symm
  have v : (fun x => m.val (x+z)) =ᵐ[volume] (fun x => m.val (-x+z)) := by
    filter_upwards [w] with x hx
    change (√(m.val (x+z)) - √(m.val (-x+z)))^2 = 0 at hx
    exact (Real.sqrt_inj (p _).le (p _).le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have k := (Continuous.ae_eq_iff_eq volume (u.comp (continuous_id.add continuous_const))
    (u.comp (continuous_neg.add continuous_const))).mp v
  have l : m.val ((z+z)+z) = m.val (-(z+z)+z) := congrFun k (z+z)
  have i : ‖-(z+z)+z‖ = ‖z‖ := by rw [show -(z+z)+z = -z by abel,norm_neg]
  have j : ‖z+z+z‖ = 3*‖z‖ := by
    rw [show z+z+z = (3:ℝ) • z by module,norm_smul,Real.norm_eq_abs]
    norm_num
  exact (h.2 _ _ (norm_pos_iff.mp (show 0 < ‖-(z+z)+z‖ by rw [i]; exact hz))
    (by rw [i,j]; linarith)).ne l


private theorem trans_at_bounds (m : Density n) (p : ∀ x, 0 < m.val x)
    (c : MovingPlanes.RadialStrict m.val) (v : Space n) (h : ℝ) {r : ℝ} (u : 0 < r) :
    oddCost (shifted m (-(h • v))) ≤ transAt m.val v h r ∧ transAt m.val v h r ≤ 2 := by
  let f := fun x => m.val (x - h • v)
  let g := dilation m.val r
  let d := fun x => (√(f x) - √(g x))^2
  have i : Integrable f := by
    simpa only [f,sub_eq_add_neg] using m.int.comp_add_right (-(h • v))
  have j : Integrable g :=
    (m.int.comp_smul (inv_pos.mpr u).ne').const_mul ((r^n)⁻¹)
  have pg (x) : 0 < g x := mul_pos (inv_pos.mpr (pow_pos u n)) (p _)
  have b (x) : d x ≤ f x + g x := by
    have pf : 0 < f x := p _
    unfold d
    nlinarith [Real.sq_sqrt pf.le,Real.sq_sqrt (pg x).le,
      mul_nonneg (sqrt_nonneg (f x)) (sqrt_nonneg (g x))]
  have k : Integrable d := by
    apply (i.add j).mono'
    · exact ((continuous_sqrt.comp_aestronglyMeasurable i.aestronglyMeasurable).sub
        (continuous_sqrt.comp_aestronglyMeasurable j.aestronglyMeasurable)).pow 2
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ d x from sq_nonneg _)]
    exact b x
  constructor
  · let w := shifted m (-(h • v))
    have t : (∫ x, (√(w.val x) - √(w.val (-x)))^2) ≤ ∫ x, 2*(d x+d (-x)) := by
      apply integral_mono (odd_integrable w) ((k.add k.comp_neg).const_mul _)
      intro x
      have a : g (-x) = g x := by
        unfold g dilation
        rw [smul_neg,c.1 (norm_neg _)]
      change (√(m.val (x + -(h • v))) - √(m.val (-x + -(h • v))))^2 ≤ 2*(d x + d (-x))
      rw [← sub_eq_add_neg,← sub_eq_add_neg]
      unfold d
      rw [a]
      change (√(f x) - √(f (-x)))^2 ≤ _
      nlinarith [sq_nonneg (√(f x) + √(f (-x)) - 2*√(g x))]
    rw [integral_const_mul,integral_add k k.comp_neg,integral_neg_eq_self d] at t
    change (∫ x, (√(w.val x) - √(w.val (-x)))^2)/4 ≤ ∫ x, d x
    linarith
  · have a : (∫ x, f x) = 1 := (integral_sub_right_eq_self m.val _).trans m.mass
    have z : (∫ x, g x) = 1 := by
      unfold g dilation
      rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
        (hR := (inv_pos.mpr u).le) volume m.val r⁻¹,smul_eq_mul,m.mass,
        show Module.finrank ℝ (Space n) = n by simp [Space],inv_pow,inv_inv,mul_one,
        inv_mul_cancel₀ (pow_pos u n).ne']
    apply (integral_mono k (i.add j) b).trans
    change (∫ x, f x + g x) ≤ 2
    rw [integral_add i j,a,z]
    norm_num

private theorem cost_bounds {m w : Density n} (u : Continuous m.val) (p : ∀ x, 0 < m.val x)
    (q : ∀ x, 0 < w.val x) (c : MovingPlanes.RadialStrict m.val)
    (d : MovingPlanes.RadialStrict w.val) (v : Space n) (h : ℝ) (l : 0 < ‖h • v‖) :
    transCost m.val w.val v h ∈ Ioc (0:ℝ) 4 := by
  let f := fun r => transAt m.val v h r + transAt w.val v h r
  have x : 0 < oddCost (shifted m (-(h • v))) := shifted_odd u p c (by rw [norm_neg]; exact l)
  have b : oddCost (shifted m (-(h • v))) ∈ lowerBounds (f '' Ioi 0) := by
    rintro _ ⟨r,a,rfl⟩
    exact le_add_of_le_of_nonneg (trans_at_bounds m p c v h a).1
      (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨x.trans_le (le_csInf (nonempty_Ioi.image f) (fun _ i => b i)),?_⟩
  apply (csInf_le (s := f '' Ioi 0) ⟨_,b⟩ (mem_image_of_mem f (mem_Ioi.mpr zero_lt_one))).trans
  exact (add_le_add (trans_at_bounds m p c v h zero_lt_one).2
    (trans_at_bounds w q d v h zero_lt_one).2).trans (by norm_num)

private theorem inputs_bare (e : BareExponents n) (m w : Density n) :
    unitInputs e (m.input e.p) (w.input e.q) := by
  obtain ⟨i,j,u,v⟩ := (unitPair_iff_eLpNorm_eq_one e _ _).mp (inputs_unit e.toGlobal m w)
  exact ⟨i,j,m.pos.mono fun _ h => rpow_nonneg h.le _,
    w.pos.mono fun _ h => rpow_nonneg h.le _,u,v⟩

private theorem odd_le_dist (m w : Density n) (h : IsWeighted e) :
    oddCost m ≤ bareMazurDistSq e (m.input e.p) (w.input e.q) := by
  unfold bareMazurDistSq
  apply le_csInf
  · obtain ⟨F,G,f,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
    exact ⟨_,F,G,f,rfl⟩
  rintro _ ⟨F,G,f,rfl⟩
  let d := fun x => (bareMazurMap e.p (m.input e.p x) - bareMazurMap e.p (F x))^2
  have r := (m.unit e.p_pos).1
  have s := ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp f).1.1
  have t := (Stability.radial_mem e.p_pos two_pos r).sub
    (Stability.radial_mem e.p_pos two_pos s)
  have i : Integrable d := by
    simpa only [d,bareMazurMap_eq_stability_mazur,Stability.mazur,Pi.sub_apply,
      Real.rpow_two,Real.norm_eq_abs,sq_abs] using Stability.moment_int two_pos t
  have j : ∀ᵐ x, bareMazurMap e.p (m.input e.p x) = √(m.val x) := by
    filter_upwards [m.pos] with x hx
    rw [Density.input,mazur_power e.p_pos (rpow_nonneg hx.le _),← Real.rpow_mul hx.le,
      Real.sqrt_eq_rpow,show 1/e.p*(e.p/2) = 1/2 by field_simp [e.p_pos.ne']]
  apply le_add_of_le_of_nonneg _ (integral_nonneg fun _ => sq_nonneg _)
  have b : (∫ x, (√(m.val x) - √(m.val (-x)))^2) ≤
      ∫ x, 2*(d x + d (-x)) := by
    refine integral_mono_ae (odd_integrable m) ((i.add i.comp_neg).const_mul _) ?_
    filter_upwards [weighted_even h f,j,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae j]
      with x a u v
    dsimp only [d]
    rw [u,v,a]
    nlinarith [sq_nonneg (√(m.val x) + √(m.val (-x)) - 2*bareMazurMap e.p (F (-x)))]
  rw [integral_const_mul,integral_add i i.comp_neg,integral_neg_eq_self d] at b
  change (∫ x, (√(m.val x) - √(m.val (-x)))^2) / 4 ≤ ∫ x, d x
  linarith

/-- One single translated pair of probability densities works at every
sufficiently small weight, with the Lebesgue exponents changing as in
the critical hyperbola. Its distance stays bounded away from zero. -/
private theorem shifted_lower (o : IsUnweightedSymmetric e) :
    ∃ m w : Density n, 0 < oddCost m ∧ ∃ L > 0, ∀ d : BareExponents n, based e d →
      sharpConst e.toGlobal - L * totalWeight d ≤ d.toGlobal.pairing (inputs d.toGlobal m w) := by
  obtain ⟨f,g,u,v,i,j,r,s,k⟩ := centered_optimizer o
  have hz := SecantSpectrum.standardPole_unit e.hn
  obtain ⟨A,p,a⟩ := drift_upper e u i r (SecantSpectrum.standardPole n)
  obtain ⟨B,q,b⟩ := drift_upper e v j s (SecantSpectrum.standardPole n)
  let m := shifted f (SecantSpectrum.standardPole n)
  let w := shifted g (SecantSpectrum.standardPole n)
  let M := A+B
  have pc := sharpConst_pos e.toGlobal
  have pm : 0 < M := add_pos p q
  refine ⟨m,w,shifted_odd u i r (z := SecantSpectrum.standardPole n) (by rw [hz]; norm_num), M * sharpConst e.toGlobal, mul_pos pm pc,?_⟩
  intro d h
  let t := totalWeight d
  have l : ∀ᵐ z ∂baseMeasure n,
      (1-M*t) * exp (logKernel e.toGlobal m w z) ≤ exp (logKernel d.toGlobal m w z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
      Measure.quasiMeasurePreserving_snd.ae b] with z hx hy
    have x : drift m z.1 ≤ M := hx.trans (le_add_of_nonneg_right q.le)
    have y : drift w z.2 ≤ M := hy.trans (le_add_of_nonneg_left p.le)
    have c : 1-M*t ≤ exp (-(M*t)) := by linarith [Real.add_one_le_exp (-(M*t))]
    refine (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans ?_
    rw [← exp_add,log_shift o h]
    apply Real.exp_le_exp.mpr
    unfold t totalWeight
    linarith [mul_le_mul_of_nonneg_left x d.hβ,mul_le_mul_of_nonneg_left y d.hγ]
  have a1 := integral_mono_ae ((frozen_integral e.toGlobal m w).1.const_mul _)
    (frozen_integral d.toGlobal m w).1 l
  have a2 : e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal :=
    translated_optimum o f g k _
  rw [integral_const_mul,(frozen_integral _ _ _).2,(frozen_integral _ _ _).2,a2] at a1
  unfold t at a1
  linarith

/-- Lipschitz bound at the corner of the admissible weight cone. -/
theorem sharp_corner (o : IsUnweightedSymmetric e) :
    ∃ C > 0, ∀ d : BareExponents n, based e d → totalWeight d ≤ e.α/2 →
      |(sharpSWConstant d).toReal - (sharpSWConstant e).toReal| ≤ C * totalWeight d := by
  obtain ⟨C,p,a⟩ := sharp_upper o
  obtain ⟨m,w,_,L,q,b⟩ := shifted_lower o
  refine ⟨C+L,add_pos p q,fun d h r => ?_⟩
  have l := (b d h).trans ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit _
    (inputs_unit _ _ _)))
  have i := a d h r
  rw [BareBridge.sharpSWConstant_eq_global_sharp,BareBridge.sharpSWConstant_eq_global_sharp] at i ⊢
  change sharpConst d.toGlobal ≤ sharpConst e.toGlobal + C*totalWeight d at i
  change |sharpConst d.toGlobal - sharpConst e.toGlobal| ≤ _
  have t : 0 ≤ totalWeight d := add_nonneg d.hβ d.hγ
  exact abs_le.mpr ⟨by linarith [mul_nonneg p.le t],by linarith [mul_nonneg q.le t]⟩

/-- Loss of coercivity for the best constant itself, uniformly in the
ratio of the weights. The witnesses are unit inputs, with no energy or
compactness assumption on any weighted optimizer. -/
theorem small_weight_comparisons (o : IsUnweightedSymmetric e) :
    ∃ η > 0, ∃ C > 0, ∀ d : BareExponents n, based e d → IsWeighted d →
      totalWeight d ≤ e.α/2 → ∃ f g, unitInputs d f g ∧ η ≤ bareMazurDistSq d f g ∧
        bianchiEgnellDeficit d f g ≤ C * totalWeight d := by
  obtain ⟨A,p,a⟩ := sharp_upper o
  obtain ⟨m,w,k,L,q,b⟩ := shifted_lower o
  have l := sharpConst_pos e.toGlobal
  refine ⟨oddCost m,k,(A+2*L)/sharpConst e.toGlobal,by positivity,?_⟩
  intro d h hw t
  refine ⟨m.input d.p,w.input d.q,inputs_bare _ _ _,odd_le_dist m w hw,?_⟩
  let P := d.toGlobal.pairing (inputs d.toGlobal m w)
  let S := sharpConst d.toGlobal
  let D := 1 - |P|/S
  have s : 0 < S := sharpConst_pos _
  have y : |P| ≤ S := abs_pairing_le_sharpConst_unit _ (inputs_unit _ _ _)
  have v : 0 ≤ D := sub_nonneg.mpr ((div_le_one s).mpr y)
  have u : D ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg _) s.le)
  have z : D * S = S - |P| := by unfold D; rw [sub_mul,one_mul,div_mul_cancel₀ _ s.ne']
  have x : sharpConst e.toGlobal - L*totalWeight d ≤ |P| := (b d h).trans (le_abs_self _)
  have i := a d h t
  rw [BareBridge.sharpSWConstant_eq_global_sharp,BareBridge.sharpSWConstant_eq_global_sharp] at i
  change S ≤ sharpConst e.toGlobal + A*totalWeight d at i
  have r : 0 ≤ totalWeight d := add_nonneg d.hβ d.hγ
  have m1 := mul_le_mul_of_nonneg_left (show sharpConst e.toGlobal ≤ S+L*totalWeight d
    by linarith) v
  have m2 := mul_le_mul_of_nonneg_right u (mul_nonneg q.le r)
  rw [BareBridge.bianchiEgnellDeficit_eq_smooth,div_mul_eq_mul_div,le_div_iff₀ l]
  change D * sharpConst e.toGlobal ≤ _
  linarith

theorem small_weight_best_upper (o : IsUnweightedSymmetric e) :
    ∃ C > 0, ∀ d : BareExponents n, based e d → IsWeighted d → totalWeight d ≤ e.α/2 →
      0 ≤ c_best d ∧ c_best d ≤ C * totalWeight d := by
  obtain ⟨η,p,C,q,r⟩ := small_weight_comparisons o
  refine ⟨C/η,div_pos q p,fun d h w t => ⟨(constants_bounds d).1,?_⟩⟩
  obtain ⟨f,g,a,l,u⟩ := r d h w t
  have i := p.trans_le l
  apply le_trans (csInf_le (bdd_ratios d univ) ⟨f,g,a,i,mem_univ _,rfl⟩)
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right u i.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg q.le (add_nonneg d.hβ d.hγ)) p l)

theorem small_weight_best_vanishes (o : IsUnweightedSymmetric e)
    {E : ℕ → BareExponents n} (h : ∀ j, based e (E j))
    (w : ∀ j, IsWeighted (E j)) (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    Tendsto (fun j => c_best (E j)) atTop (𝓝 0) := by
  obtain ⟨C,_,d⟩ := small_weight_best_upper o
  apply squeeze_zero' (Eventually.of_forall (fun j => (constants_bounds (E j)).1)) _
    (show Tendsto (fun j => C * totalWeight (E j)) atTop (𝓝 0) by simpa using t.const_mul C)
  filter_upwards [t.eventually (gt_mem_nhds (half_pos e.hα_pos))] with j p
  exact (d (E j) (h j) (w j) p.le).2


/-- Uniform comparison on the entire nonnegative unit sphere, with
the same two Mazur vectors before and after changing the exponents. -/
theorem deficit_transfer (o : IsUnweightedSymmetric e) :
    ∃ C > 0, ∀ d : BareExponents n, based e d → totalWeight d ≤ e.α/2 →
      ∀ f g, unitInputs d f g →
      bianchiEgnellDeficit e (repower d.p e.p f) (repower d.q e.q g) ≤
        bianchiEgnellDeficit d f g + C * totalWeight d := by
  obtain ⟨A,p,b⟩ := pairing_transfer o
  obtain ⟨B,q,k⟩ := sharp_corner o
  have l := sharpConst_pos e.toGlobal
  refine ⟨(A+B)/sharpConst e.toGlobal,by positivity,fun d h t f g u => ?_⟩
  have m := k d h t
  rw [BareBridge.sharpSWConstant_eq_global_sharp,BareBridge.sharpSWConstant_eq_global_sharp] at m
  change |sharpConst d.toGlobal - sharpConst e.toGlobal| ≤ _ at m
  have j := inputs_global u
  have r := LiebExistence.pairing_nonneg _ j.1 j.2.1 u.2.2.1 u.2.2.2.1
  let D := bianchiEgnellDeficit d f g
  have y : d.toGlobal.pairing (f,g) = (1-D) * sharpConst d.toGlobal := by
    unfold D
    rw [BareBridge.bianchiEgnellDeficit_eq_smooth,SmoothDependence.deficit,abs_of_nonneg r,
      sub_sub_cancel,div_mul_cancel₀ _ (sharpConst_pos _).ne']
  have a : 0 ≤ 1-D := by
    rw [show D = _ from BareBridge.bianchiEgnellDeficit_eq_smooth d f g]
    exact sub_nonneg.mpr (SmoothDependence.physical_bounds j).1.2
  have c := mul_le_mul_of_nonneg_left (abs_le.mp m).1 a
  have v := mul_nonneg (deficit_nonneg u) (mul_nonneg q.le (add_nonneg d.hβ d.hγ))
  change 0 ≤ D * (B * totalWeight d) at v
  have z := (b d h t f g u).trans (add_le_add (le_abs_self _) le_rfl)
  change _ ≤ D + _
  rw [BareBridge.bianchiEgnellDeficit_eq_smooth,SmoothDependence.deficit,div_mul_eq_mul_div,
    sub_le_iff_le_add,add_assoc,← add_div,← sub_le_iff_le_add',le_div_iff₀ l]
  linarith

theorem base_maximizing (o : IsUnweightedSymmetric e)
    {E : ℕ → BareExponents n} (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (f i) (g i))
    (d : Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => bianchiEgnellDeficit e
      (repower (E i).p e.p (f i)) (repower (E i).q e.q (g i))) atTop (𝓝 0) := by
  obtain ⟨C,_,a⟩ := deficit_transfer o
  apply squeeze_zero' (Eventually.of_forall fun i =>
    deficit_nonneg (repower_unit (u i) e).1) _
    (show Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i) + C*totalWeight (E i))
      atTop (𝓝 0) by simpa using d.add (t.const_mul C))
  filter_upwards [t.eventually (gt_mem_nhds (half_pos e.hα_pos))] with i l
  exact a _ (h i) l.le _ _ (u i)

theorem base_orbit (o : IsUnweightedSymmetric e) (ho : e.α ≤ 2)
    {E : ℕ → BareExponents n} (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (f i) (g i))
    (d : Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => bareMazurDistSq e
      (repower (E i).p e.p (f i)) (repower (E i).q e.q (g i))) atTop (𝓝 0) := by
  obtain ⟨c,_,p,_,b⟩ := TwoSlot.bare_two_slot_global_stability_nonneg e ho
  have a := (base_maximizing o h t u d).div_const c
  rw [zero_div] at a
  refine squeeze_zero (fun i => ?_) (fun i => ?_) a
  · rw [BareBridge.bareMazurDistSq_eq_smooth]
    exact (SmoothDependence.physical_bounds (inputs_global (repower_unit (u i) e).1)).2.1.1
  · obtain ⟨l,m,v,w,z,k⟩ := (repower_unit (u i) e).1
    rw [le_div_iff₀ p,mul_comm]
    exact (b _ _ l m z k v w).1

/-- The almost-minimizers of both scaled problems can be chosen with their
unchanged Mazur vectors converging in distance to the unweighted orbit. -/
theorem minimizing_sequences (o : IsUnweightedSymmetric e) (ho : e.α ≤ 2)
    {E : ℕ → BareExponents n} (h : ∀ i, based e (E i)) (w : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0)) :
    ∀ c ∈ ({c_best,c_loc} : Set (BareExponents n → ℝ)),
      ∃ f g : ℕ → Space n → ℝ,
      (∀ i, unitInputs (E i) (f i) (g i) ∧ 0 < bareMazurDistSq (E i) (f i) (g i)) ∧
      Tendsto (fun i => (bianchiEgnellDeficit (E i) (f i) (g i) /
        bareMazurDistSq (E i) (f i) (g i) / totalWeight (E i)) -
        c (E i) / totalWeight (E i)) atTop (𝓝 0) ∧
      Tendsto (fun i => bareMazurDistSq e
        (repower (E i).p e.p (f i)) (repower (E i).q e.q (g i))) atTop (𝓝 0) := by
  obtain ⟨f,g,u,v,s,m,r,q⟩ := scaled_selection E w
  rintro c (rfl|lc)
  · refine ⟨f,g,fun i => ⟨(s i).1,(s i).2.1⟩,r,base_orbit o ho h t (fun i => (s i).1) ?_⟩
    have y := (r.mul t).add (small_weight_best_vanishes o h w t)
    rw [zero_mul,zero_add] at y
    have z : Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i) /
        bareMazurDistSq (E i) (f i) (g i)) atTop (𝓝 0) := by
      refine y.congr fun i => ?_
      have a : 0 < totalWeight (E i) := w i
      rw [sub_mul,div_mul_cancel₀ _ a.ne',div_mul_cancel₀ _ a.ne',sub_add_cancel]
    have k := z.mul_const 8
    rw [zero_mul] at k
    refine squeeze_zero (fun i => deficit_nonneg (s i).1) (fun i => ?_) k
    have a := (s i).2.1
    have b := (SmoothDependence.physical_bounds (inputs_global (s i).1)).2.1.2
    rw [← BareBridge.bareMazurDistSq_eq_smooth] at b
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    exact mul_le_mul_of_nonneg_left b (deficit_nonneg (s i).1)
  · rw [Set.mem_singleton_iff] at lc
    subst c
    refine ⟨u,v,fun i => (s i).2.2,q,base_orbit o ho h t (fun i => (s i).2.2.1) ?_⟩
    have k := m.const_mul 4
    rw [mul_zero] at k
    refine squeeze_zero (fun i => deficit_nonneg (s i).2.2.1) (fun i => ?_) k
    obtain ⟨l,j,y,z,a,b⟩ := (s i).2.2.1
    exact (BareBridge.bare_theorem_4_bianchi_egnell_stability _).1 _ _ l j y z a b

theorem constants_pos (e : BareExponents n) (ho : e.α ≤ 2) :
    0 < c_best e ∧ 0 < c_loc e := by
  obtain ⟨c,_,p,_,b⟩ := TwoSlot.bare_two_slot_global_stability_nonneg e ho
  have t : c ≤ c_best e := by
    refine le_csInf (best_nonempty e) ?_
    rintro _ ⟨f,g,⟨l,m,v,w,z,k⟩,i,_,rfl⟩
    exact (le_div_iff₀ i).mpr (b f g l m z k v w).1
  exact ⟨p.trans_le t,(p.trans_le t).trans_le (constants_bounds e).2.1⟩

/-! ### First variation along a translated unweighted optimizer -/

private def J (e : BareExponents n) (m w : Density n) (z : Space n × Space n) :=
  exp (logKernel e.toGlobal m w z)

private theorem j_int (e : BareExponents n) (m w : Density n) :
    Integrable (J e m w) (baseMeasure n) := (frozen_integral _ _ _).1

private theorem j_mass (e : BareExponents n) (m w : Density n) :
    (∫ z, J e m w z ∂baseMeasure n) = e.toGlobal.pairing (inputs e.toGlobal m w) :=
  (frozen_integral _ _ _).2

private theorem marginal (o : IsUnweightedSymmetric e) {m w : Density n}
    (p : ∀ x, 0 < m.val x) (q : ∀ x, 0 < w.val x)
    (h : e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal) :
    ∀ᵐ x, (∫ y, J e m w (x,y)) = sharpConst e.toGlobal * m.val x := by
  let G := e.toGlobal
  let F := inputs G m w
  have s := inputs_unit G m w
  have h1 : 0 < G.pairing F := h.symm ▸ sharpConst_pos _
  have pe (x) : 0 < F.1 x := rpow_pos_of_pos (p x) _
  have qe (y) : 0 < F.2 y := rpow_pos_of_pos (q y) _
  obtain ⟨_,_,b⟩ := G.steinWeiss
  have g := (b s.2.1).2.1
  rw [show G.P + 1 = G.p / (G.p-1) from e.p_conj_eq] at g
  have t : ∀ᵐ x, 0 ≤ G.potential G.β G.γ F.2 x := by
    filter_upwards with x
    apply mul_nonneg (rpow_nonneg (norm_nonneg _) _)
    exact integral_nonneg fun y => mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (qe y).le
  have r := (MorseCompactness.euler_lagrange_of_extremal (show 1 < G.p from e.hp) s.1
    (ae_of_all _ fun x => (pe x).le) s.2.2.1 g t h1 (fun f i u =>
      (abs_pairing_le_sharpConst_unit G (g := (f,F.2)) ⟨i,s.2.1,u,s.2.2.2⟩).trans
        (show sharpConst G ≤ |G.pairing F| by rw [abs_of_pos h1]; exact h.symm.le))).2
  filter_upwards [r] with x hx
  have a1 : (∫ y, J e m w (x,y)) = F.1 x * G.potential G.β G.γ F.2 x := by
    have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
    rw [Global.Exponents.potential,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne x] with y hy
    have i : G.β = 0 := o.1
    have j : G.γ = 0 := o.2
    change exp (logKernel G m w (x,y)) = m.input G.p x * (_ * (_ * w.input G.r y))
    simp only [logKernel,Density.input,i,j,zero_mul,sub_zero,neg_zero,rpow_zero,one_mul,
      mul_one,OddReflection.riesz,neg_sub,Real.rpow_def_of_pos (p x),
      Real.rpow_def_of_pos (q y),Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)),
      ← exp_add]
    congr 1
    ring
  have eq : F.1 x ^ G.p = m.val x := by
    change (m.val x ^ (1/e.p)) ^ e.p = _
    rw [← Real.rpow_mul (p x).le,one_div_mul_cancel e.p_pos.ne',rpow_one]
  change G.potential G.β G.γ F.2 x = G.pairing F * F.1 x ^ (G.p-1) at hx
  rw [a1,hx,show G.pairing F = sharpConst e.toGlobal from h,
    mul_left_comm,mul_comm (F.1 x),← Real.rpow_add_one (pe x).ne',sub_add_cancel,eq]

private theorem j_swap (e : BareExponents n) (m w : Density n) :
    J e.swap w m = fun z => J e m w z.swap := by
  ext z
  unfold J logKernel
  change exp (1/e.q*log (w.val z.1) + 1/e.p*log (m.val z.2) - e.γ*log ‖z.1‖ -
    e.β*log ‖z.2‖ + (e.α-n)*log ‖z.1-z.2‖) =
    exp (1/e.p*log (m.val z.2) + 1/e.q*log (w.val z.1) - e.β*log ‖z.2‖ -
      e.γ*log ‖z.1‖ + (e.α-n)*log ‖z.2-z.1‖)
  rw [norm_sub_rev]
  congr 1
  ring

private theorem mean_drift (o : IsUnweightedSymmetric e) {m w : Density n}
    (p : ∀ x, 0 < m.val x) (q : ∀ x, 0 < w.val x)
    (h : e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal)
    {A : ℝ} (pa : 0 < A) (a : ∀ᵐ x, drift m x ≤ A) :
    let F := fun z : Space n × Space n => J e m w z * drift m z.1
    Integrable F (baseMeasure n) ∧ Integrable (fun x => m.val x * drift m x) ∧
      (∫ z, F z ∂baseMeasure n) = sharpConst e.toGlobal * ∫ x, m.val x * drift m x := by
  intro F
  let s := e.α/2
  have ps : 0 < s := half_pos e.hα_pos
  obtain ⟨d,b,i,j⟩ := vertex o ps.le (le_refl 0) (by unfold s; linarith [e.hα_pos])
  have r := j_int e m w
  have t : Integrable F (baseMeasure n) := by
    have v : AEStronglyMeasurable (drift m) volume :=
      ((m.int.aemeasurable.log.div_const _).add measurable_norm.log.aemeasurable).aestronglyMeasurable
    apply ((r.mul_const A).add ((j_int d m w).div_const s)).mono' (r.1.mul v.comp_fst)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a] with z hx
    have u : 0 < J e m w z := exp_pos _
    have y : J d m w z = J e m w z * exp (-(s*drift m z.1)) := by
      rw [J,J,log_shift o b,i,j,zero_mul,sub_zero,sub_eq_add_neg,exp_add]
    change ‖J e m w z * drift m z.1‖ ≤ J e m w z * A + J d m w z/s
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos u,y,mul_div_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ u.le
    apply abs_le.mpr
    constructor
    · have k := (le_div_iff₀ ps).mpr (show -drift m z.1 * s ≤ exp (-(s * drift m z.1))
        by linarith [Real.add_one_le_exp (-(s*drift m z.1))])
      linarith
    · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have v : (fun x => ∫ y, F (x,y)) =ᵐ[volume]
      fun x => sharpConst e.toGlobal * (m.val x * drift m x) := by
    filter_upwards [marginal o p q h] with x hx
    simp only [F,integral_mul_const,hx,mul_assoc]
  have u := (t.integral_prod_left.congr v).div_const (sharpConst e.toGlobal)
  refine ⟨t,?_,?_⟩
  · exact u.congr (ae_of_all _ fun x => mul_div_cancel_left₀ _ (sharpConst_pos _).ne')
  · rw [integral_prod F t,integral_congr_ae v,integral_const_mul]

private theorem exp_quotient_limit {t b : ℕ → ℝ} {B X Y Z : ℝ}
    (p : ∀ i, 0 < t i) (r : Tendsto t atTop (𝓝 0)) (u : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun i => (exp (X - (t i*b i)*Y - (t i*(1-b i))*Z) - exp X) / t i)
      atTop (𝓝 (exp X * (-(B*Y) - (1-B)*Z))) := by
  let f := fun i => -(b i*Y) - (1-b i)*Z
  have w : Tendsto f atTop (𝓝 (-(B*Y) - (1-B)*Z)) :=
    (u.mul_const _).neg.sub ((u.const_sub _).mul_const _)
  have v : Tendsto (fun i => X + t i*f i) atTop (𝓝 X) := by
    simpa using (r.mul w).const_add X
  have d := (continuousAt_dslope_same.mpr (Real.hasDerivAt_exp X).differentiableAt).tendsto.comp v
  rw [dslope_same,Real.deriv_exp] at d
  refine (d.mul w).congr fun i => ?_
  simp only [Function.comp_apply]
  rw [show X - t i*b i*Y - t i*(1-b i)*Z = X+t i*f i by unfold f; ring]
  by_cases h : f i = 0
  · simp [h]
  rw [dslope_of_ne _ (show X+t i*f i ≠ X by simpa using mul_ne_zero (p i).ne' h),
    slope_def_field,add_sub_cancel_left]
  field_simp [(p i).ne',h]

private theorem j_variation (o : IsUnweightedSymmetric e) {m w : Density n}
    {A B : ℝ} (p : 0 < A) (u : ∀ᵐ x, drift m x ≤ A)
    (q : 0 < B) (v : ∀ᵐ x, drift w x ≤ B)
    {E : ℕ → BareExponents n} (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    {b : ℝ} (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) :
    Tendsto (fun i => ((E i).toGlobal.pairing (inputs (E i).toGlobal m w) -
        e.toGlobal.pairing (inputs e.toGlobal m w)) / totalWeight (E i)) atTop
      (𝓝 (∫ z, J e m w z * (-(b * drift m z.1) - (1-b)*drift w z.2) ∂baseMeasure n)) := by
  let s := e.α/2
  have ps : 0 < s := half_pos e.hα_pos
  obtain ⟨a,ha,ia,ja⟩ := vertex o ps.le (le_refl 0) (by unfold s; linarith [e.hα_pos])
  obtain ⟨d,hd,id,jd⟩ := vertex o (le_refl 0) ps.le (by unfold s; linarith [e.hα_pos])
  let Y := fun i z => (J (E i) m w z - J e m w z) / totalWeight (E i)
  let Z := fun z => J e m w z * (-(b * drift m z.1) - (1-b)*drift w z.2)
  let H := fun z => J e m w z * (A+B) + (J a m w z + J d m w z)/s
  have iH : Integrable H (baseMeasure n) :=
    ((j_int e m w).mul_const _).add (((j_int a m w).add (j_int d m w)).div_const _)
  have r : ∀ᶠ i in atTop, ∀ᵐ z ∂baseMeasure n, ‖Y i z‖ ≤ H z := by
    filter_upwards [t.eventually (gt_mem_nhds ps)] with i ni
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae u,Measure.quasiMeasurePreserving_snd.ae v]
      with z hx hy
    let X := logKernel e.toGlobal m w z
    let P := drift m z.1
    let Q := drift w z.2
    have l1 : P ≤ A := hx
    have l2 : Q ≤ B := hy
    have pt : 0 < totalWeight (E i) := g i
    have j1 : J a m w z = exp (X-s*P) := by rw [J,log_shift o ha,ia,ja,zero_mul,sub_zero]
    have j2 : J d m w z = exp (X-s*Q) := by rw [J,log_shift o hd,id,jd,zero_mul,sub_zero]
    have j3 : J (E i) m w z = exp (X-(E i).β*P-(E i).γ*Q) := by rw [J,log_shift o (h i)]
    have pa := (E i).hβ
    have pd := (E i).hγ
    unfold Y H
    rw [Real.norm_eq_abs,abs_div,abs_of_pos pt,div_le_iff₀ pt,j1,j2,j3]
    change |exp (X-(E i).β*P-(E i).γ*Q) - exp X| ≤
      (exp X*(A+B)+(exp (X-s*P)+exp (X-s*Q))/s)*totalWeight (E i)
    apply abs_le.mpr
    constructor
    · have c := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (-((E i).β*P)-(E i).γ*Q)) (exp_pos X).le
      rw [← exp_add,show X+(-((E i).β*P)-(E i).γ*Q) = X-(E i).β*P-(E i).γ*Q by ring] at c
      have k : (E i).β*P + (E i).γ*Q ≤ totalWeight (E i)*(A+B) := by
        unfold totalWeight
        nlinarith [mul_le_mul_of_nonneg_left l1 pa,mul_le_mul_of_nonneg_left l2 pd]
      linarith [mul_le_mul_of_nonneg_left k (exp_pos X).le,
        mul_nonneg (div_nonneg (add_pos (exp_pos (X-s*P)) (exp_pos (X-s*Q))).le ps.le) pt.le]
    · have c := exp_triangle (x := X) (y := P) (z := Q) ps pa pd ni.le
      have k : (E i).β/s*exp (X-s*P) + (E i).γ/s*exp (X-s*Q) ≤
          (exp (X-s*P)+exp (X-s*Q))/s*totalWeight (E i) := by
        conv_lhs =>
          lhs
          rw [div_mul_eq_mul_div]
        conv_lhs =>
          rhs
          rw [div_mul_eq_mul_div]
        conv_rhs => rw [div_mul_eq_mul_div]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ ps.le
        unfold totalWeight
        nlinarith [mul_nonneg pd (exp_pos (X-s*P)).le,mul_nonneg pa (exp_pos (X-s*Q)).le]
      linarith [mul_nonneg (mul_pos (exp_pos X) (add_pos p q)).le pt.le]
  have r1 : ∀ᵐ z ∂baseMeasure n, Tendsto (fun i => Y i z) atTop (𝓝 (Z z)) := by
    filter_upwards with z
    refine (exp_quotient_limit (X := logKernel e.toGlobal m w z) (Y := drift m z.1)
      (Z := drift w z.2) (fun i => show 0 < totalWeight (E i) from g i) t l).congr fun i => ?_
    have a1 : 0 < totalWeight (E i) := g i
    have v1 := mul_div_cancel₀ (E i).β a1.ne'
    unfold Y J
    rw [log_shift o (h i),v1,mul_sub,mul_one,v1,
      show totalWeight (E i) - (E i).β = (E i).γ by unfold totalWeight; ring]
  refine (tendsto_integral_filter_of_dominated_convergence (F := Y) (f := Z) H
    (Eventually.of_forall fun i => (((j_int (E i) m w).sub (j_int e m w)).div_const _).1)
      r iH r1).congr fun i => ?_
  unfold Y
  rw [integral_div,integral_sub (j_int _ _ _) (j_int _ _ _),j_mass,j_mass]

private def moment (m : Density n) := ∫ x, m.val x * drift m x

private theorem sharp_swap (e : BareExponents n) :
    sharpConst e.swap.toGlobal = sharpConst e.toGlobal := by
  obtain ⟨F,G,g,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  have a := (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp g
  have b := (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp (swap_extremal g)
  rw [← SmoothDependence.optimizer_value a,← SmoothDependence.optimizer_value b]
  exact (Unconditional.pairing_adjoint e.toGlobal a.1.1 a.1.2.1).symm

private theorem optimizer_variation (o : IsUnweightedSymmetric e) {m w : Density n}
    (i : ∀ x, 0 < m.val x) (j : ∀ x, 0 < w.val x)
    (f : e.toGlobal.pairing (inputs e.toGlobal m w) = sharpConst e.toGlobal)
    {A B : ℝ} (p : 0 < A) (u : ∀ᵐ x, drift m x ≤ A)
    (q : 0 < B) (v : ∀ᵐ x, drift w x ≤ B)
    {E : ℕ → BareExponents n} (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    {b : ℝ} (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) :
    Integrable (fun x => m.val x * drift m x) ∧ Integrable (fun x => w.val x * drift w x) ∧
    Tendsto (fun k => ((E k).toGlobal.pairing (inputs (E k).toGlobal m w) -
        sharpConst e.toGlobal) / totalWeight (E k)) atTop
      (𝓝 (-(sharpConst e.toGlobal * (b*moment m+(1-b)*moment w)))) := by
  have z : e.swap.toGlobal.pairing (inputs e.swap.toGlobal w m) =
      sharpConst e.swap.toGlobal := by
    rw [sharp_swap,← f,← j_mass,← j_mass,j_swap,integral_prod_swap]
  obtain ⟨a1,a2,a3⟩ := mean_drift o i j f p u
  obtain ⟨b1,b2,b3⟩ := mean_drift (e := e.swap) ⟨o.2,o.1⟩ j i z q v
  let F := fun z : Space n × Space n => J e m w z * drift m z.1
  let G := fun z : Space n × Space n => J e m w z * drift w z.2
  have a4 : Integrable F (baseMeasure n) := a1
  have b4 : Integrable G (baseMeasure n) := by
    rw [j_swap] at b1
    exact b1.swap
  have a5 : (∫ z, F z ∂baseMeasure n) = sharpConst e.toGlobal * moment m := a3
  have b5 : (∫ z, G z ∂baseMeasure n) = sharpConst e.toGlobal * moment w := by
    rw [j_swap,sharp_swap] at b3
    exact (integral_prod_swap G).symm.trans b3
  have r := j_variation o p u q v h g t l
  have y : (fun z => J e m w z * (-(b * drift m z.1) - (1-b)*drift w z.2)) =
      (fun z => (-b)*F z - (1-b)*G z) := by
    ext z
    unfold F G
    ring
  rw [f,y,integral_sub (a4.const_mul _) (b4.const_mul _),
    integral_const_mul,integral_const_mul,a5,b5] at r
  refine ⟨a2,b2,?_⟩
  convert r using 2
  ring

private theorem difference_pin (e : BareExponents n) (m : Density n) (v : Space n) (r : ℝ)
    (i : Integrable (fun x => m.val x * drift m x))
    (j : Integrable (fun x => (shifted m (-(r • v))).val x * drift (shifted m (-(r • v))) x)) :
    moment (shifted m (-(r • v))) - moment m = pin m.val v r := by
  have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
  unfold moment pin
  rw [← integral_add_right_eq_self
    (fun x => (shifted m (-(r • v))).val x * drift (shifted m (-(r • v))) x) (r • v),
    ← integral_sub (j.comp_add_right _) i]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:Space n),volume.ae_ne (-(r • v))] with x hx hy
  have l : x+r • v ≠ 0 := mt eq_neg_of_add_eq_zero_left hy
  simp only [drift,shifted,add_neg_cancel_right,log_div (norm_ne_zero_iff.mpr l)
    (norm_ne_zero_iff.mpr hx)]
  ring

private theorem sharp_limit (o : IsUnweightedSymmetric e)
    {E : ℕ → BareExponents n} (h : ∀ j, based e (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    Tendsto (fun j => sharpConst (E j).toGlobal) atTop (𝓝 (sharpConst e.toGlobal)) := by
  obtain ⟨C,_,a⟩ := sharp_corner o
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (show Tendsto (fun i => C * totalWeight (E i)) atTop (𝓝 0) by simpa using t.const_mul C)
  filter_upwards [t.eventually (gt_mem_nhds (half_pos e.hα_pos))] with i q
  have k := a _ (h i) q.le
  rw [BareBridge.sharpSWConstant_eq_global_sharp,BareBridge.sharpSWConstant_eq_global_sharp] at k
  rw [Real.norm_eq_abs]
  exact k

def translatedDeficit (e : BareExponents n) (m w : Space n → ℝ) (z : Space n) :=
  bianchiEgnellDeficit e (fun x => m (x-z) ^ (1/e.p)) (fun x => w (x-z) ^ (1/e.q))

private theorem translated_eq (e : BareExponents n) (m w : Density n) (z : Space n) :
    translatedDeficit e m.val w.val z =
      1 - e.toGlobal.pairing (inputs e.toGlobal (shifted m (-z)) (shifted w (-z))) /
        sharpConst e.toGlobal := by
  have i : 0 ≤ e.toGlobal.pairing (inputs e.toGlobal (shifted m (-z)) (shifted w (-z))) := by
    rw [← j_mass]
    exact integral_nonneg fun _ => (exp_pos _).le
  rw [translatedDeficit,BareBridge.bianchiEgnellDeficit_eq_smooth,SmoothDependence.deficit]
  simp only [sub_eq_add_neg]
  rw [← abs_of_nonneg i]
  rfl

/-- Exact first variation of the translation loss on the unweighted
optimizer orbit. Both deficits have the *weighted* sharp constant in
their denominator. The reference deficit is retained explicitly. -/
theorem translation_first_variation (o : IsUnweightedSymmetric e) :
    ∃ m w : Space n → ℝ, IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧ IsRadialDecreasing m ∧ IsRadialDecreasing w ∧
      (∀ (v : Space n) (h : ℝ), 0 < ‖h • v‖ → transCost m w v h ∈ Ioc (0:ℝ) 4) ∧
      ∀ (E : ℕ → BareExponents n), (∀ j, based e (E j)) → (∀ j, IsWeighted (E j)) →
      Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0) →
      ∀ b : ℝ, Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b) →
      ∀ (v : Space n) (r : ℝ),
      Tendsto (fun j => (translatedDeficit (E j) m w (r • v) -
        translatedDeficit (E j) m w 0) / totalWeight (E j)) atTop
        (𝓝 (b * pin m v r + (1-b) * pin w v r)) := by
  obtain ⟨m,w,cm,cw,i,j,u,v,f⟩ := centered_optimizer o
  have k : e.toGlobal.extremal (inputs e.toGlobal m w) := by
    refine ⟨inputs_unit _ _ _,ae_of_all _ fun x =>
      ⟨rpow_nonneg (i x).le _,rpow_nonneg (j x).le _⟩,fun z hz => ?_⟩
    rw [f,abs_of_pos (sharpConst_pos _)]
    exact abs_pairing_le_sharpConst_unit _ hz
  have a {g : Space n → ℝ} (b : MovingPlanes.RadialStrict g) : IsRadialDecreasing g :=
    ⟨fun _ _ p => b.1 p,fun x y hx p =>
      p.eq_or_lt.elim (fun r => (b.1 r).symm.le) (fun r => (b.2 x y hx r).le)⟩
  refine ⟨m.val,w.val,(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr k,
    cm,cw,i,j,m.mass,w.mass,a u,a v,cost_bounds cm i j u v,?_⟩
  intro E h g t b l V r
  let z := r • V
  choose A pA hA using drift_upper e cm i u
  choose B pB hB using drift_upper e cw j v
  have mov (y : Space n) := optimizer_variation o (m := shifted m y) (w := shifted w y)
      (fun x => i (x+y)) (fun x => j (x+y)) (translated_optimum o _ _ f y) (pA y) (hA y) (pB y) (hB y) h g t l
  obtain ⟨i₀,j₀,u₀⟩ := mov 0
  have m₀ (d : Density n) : shifted d 0 = d := by
    cases d
    simp [shifted]
  rw [m₀] at i₀ j₀
  rw [m₀,m₀] at u₀
  obtain ⟨i₁,j₁,u₁⟩ := mov (-z)
  have p := difference_pin e m V r i₀ i₁
  have q := difference_pin e w V r j₀ j₁
  have S := sharpConst_pos e.toGlobal
  have T := (u₀.sub u₁).div (sharp_limit o h t) S.ne'
  rw [← p,← q]
  change moment (shifted m (-z)) - moment m = _ at p
  change moment (shifted w (-z)) - moment w = _ at q
  have d : (-(sharpConst e.toGlobal * (b*moment m + (1-b)*moment w)) -
      -(sharpConst e.toGlobal * (b*moment (shifted m (-z)) + (1-b)*moment (shifted w (-z))))) /
      sharpConst e.toGlobal =
      b*(moment (shifted m (-z)) - moment m) + (1-b)*(moment (shifted w (-z)) - moment w) := by
    field_simp
    ring
  rw [d] at T
  refine T.congr fun j => ?_
  rw [Pi.div_apply,translated_eq,translated_eq,neg_zero,m₀,m₀]
  unfold z
  ring

/-- The normalized loss of translating fixed unweighted optimal densities
has exactly the quotient in the paper as its limit for each positive
shift. No convergence of the weighted optimizer manifold is used. -/
theorem translation_quotient_limit (o : IsUnweightedSymmetric e) :
    ∃ m w : Space n → ℝ, IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsRadialDecreasing m ∧ IsRadialDecreasing w ∧ (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (E : ℕ → BareExponents n), (∀ j, based e (E j)) → (∀ j, IsWeighted (E j)) →
      Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0) →
      ∀ b : ℝ, Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b) →
      ∀ v : Space n, ‖v‖ = 1 → ∀ h > 0, transCost m w v h ∈ Ioc (0:ℝ) 4 ∧
      Tendsto (fun j => (translatedDeficit (E j) m w (h • v) -
        translatedDeficit (E j) m w 0) / totalWeight (E j) / transCost m w v h)
        atTop (𝓝 (q_w m w v b h)) := by
  obtain ⟨m,w,k,_,_,_,_,a,d,i,j,c,f⟩ := translation_first_variation o
  refine ⟨m,w,k,i,j,a,d,fun E p q r b t v hv h ph => ?_⟩
  exact ⟨c v h (by rw [norm_smul,hv,Real.norm_eq_abs,abs_of_pos ph,mul_one]; exact ph),
    (f E p q r b t v h).div_const _⟩

end Weights

/-! ## Separation of nonoptimal solutions from the entire extremal branch -/

private theorem scaled_number (e : BareExponents n) (T : Operator) :
    (((√(e.P*e.Q) • T).singularValue 2 : ℝ))^2 = scaledThird e T := by
  rw [ContinuousLinearMap.singularValue_smul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (mul_pos e.P_pos e.Q_pos).le]
  rfl

private theorem two_modes (h : IsUnweightedSymmetric e) (ho : e.α < 2) (s : e.Q ≤ 1)
    {x : Pair} (hx : normalized e x) {T : Operator}
    (r : hasKernel T (Function.swap (kernel e x))) (b : 1 ≤ scaledThird e T) :
    2 ≤ count e x := by
  have f := (normalized_iff h ho).mp hx
  let D := radialOfFiber e.toGlobal ho.le f (decreasing e.toGlobal h.1 h.2 x f)
  obtain ⟨A,a,_,u,v⟩ := spectrum h ho f
  have eq : T = A := by
    ext1 g
    apply Lp.ext
    filter_upwards [r g,a g] with t i j
    exact i.2.trans j.2.symm
  subst T
  have p := mul_pos e.P_pos e.Q_pos
  have g : 1 < e.P*e.Q*(A.singularValue 1 : ℝ)^2 := by
    rw [u]
    unfold scaledThird at b
    rw [approximation_eq,v] at b
    exact b.trans_lt (mul_lt_mul_of_pos_left D.third_lt p)
  by_contra! m
  have k := (adjoint_index h ho s hx a _).mp (count_spec h ho s hx).1
  have l : (A.singularValue 1 : ℝ) ≤ threshold e :=
    (NNReal.coe_le_coe.mpr (A.antitone_singularValue (show count e x ≤ 1 by omega))).trans k.low
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) l 2) p.le
  rw [threshold,inv_pow,Real.sq_sqrt p.le,mul_inv_cancel₀ p.ne'] at z
  exact g.not_ge z

/-- For each fixed order the normalized operators of the optimizer branch
stay uniformly separated from every nonoptimal solution operator, even
when the latter has a different order. A sublinear counterexample with
the smaller power on the right must have at least two strict modes. -/
theorem uniform_separation (n : ℕ) {α : ℝ} (ho : α < 2) :
    ∃ ε > 0, ∀ d : BareExponents n, d.α = α → IsUnweightedSymmetric d →
      ∀ F G, IsBareExtremal d F G → ∃ (y : Pair) (A : Operator),
      optimizerProfile d y F G ∧ hasKernel A (Function.swap (kernel d y)) ∧
      ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α < 2 →
      ∃ U₀ V₀ F₀ G₀, IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
        ∀ U V, IsBarePotentialSystem e U V → ¬ SamePotentialOrbit e U₀ V₀ U V →
          ∃ (x : Pair) (T : Operator), representsPair e x U V ∧
            hasKernel T (Function.swap (kernel e x)) ∧ (e.Q ≤ 1 → 2 ≤ count e x) ∧
            ε ≤ ‖√(e.P*e.Q) • T - √(d.P*d.Q) • A‖ := by
  obtain ⟨b,h,k⟩ := uniform_third_gap n ho
  have p : √b < 1 := by
    by_cases z : 0 ≤ b
    · simpa using Real.sqrt_lt_sqrt z h
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge z)]
      exact zero_lt_one
  refine ⟨1-√b,sub_pos.mpr p,?_⟩
  intro d i j F G o
  obtain ⟨y,A,a,r,_,g⟩ := k d F G i j o
  refine ⟨y,A,a,r,?_⟩
  intro e u v
  obtain ⟨U₀,V₀,F₀,G₀,s,w,c,f⟩ := classification_obstruction u v
  refine ⟨U₀,V₀,F₀,G₀,s,w,c,?_⟩
  intro U V t l
  obtain ⟨x,T,q,z,m⟩ := f U V t l
  refine ⟨x,T,q,z,fun hq => two_modes u v hq q.1 z m,?_⟩
  have lower := Real.sqrt_le_sqrt (show 1 ≤ scaledThird e T from m)
  have upper := Real.sqrt_le_sqrt g
  rw [← scaled_number,Real.sqrt_sq (NNReal.coe_nonneg _),Real.sqrt_one] at lower
  rw [← scaled_number,Real.sqrt_sq (NNReal.coe_nonneg _)] at upper
  exact ((sub_le_sub lower upper).trans (le_abs_self _)).trans
    (ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ _ 2)

end HlsLean.SmallWeightAndStrip

end

open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `HlsLean.SmallWeightAndStrip
  let mut total : Nat := 0
  let mut checked : Nat := 0
  for (name, info) in env.constants.map₂ do
    total := total + 1
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    let userName := privateToUserName name
    if userName.getPrefix == ns && !userName.isInternal then
      elabCommand (← `(#print axioms $(mkIdent userName):ident))
    if name.getPrefix != ns || name.isInternal then continue
    let mut uses := info.type.getUsedConstants
    if let .defnInfo d := info then uses := uses ++ d.value.getUsedConstants
    for c in uses do
      if ns.isPrefixOf c then continue
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c} in {name}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod ||
          (mod == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected type or definition dependency {mod} / {c} in {name}"
    checked := checked + 1
  logInfo m!"SmallWeightAndStrip checked {total} local declarations and {checked} public interfaces."
