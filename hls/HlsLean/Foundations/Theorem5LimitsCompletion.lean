import HlsLean.Foundations.SmallWeightAndStrip
import HlsLean.Foundations.HighOrderTwoSlotStability
import HlsLean.Foundations.SmoothAnalyticHessian
import HlsLean.Foundations.Theorem2FullSpectrum
import HlsLean.Foundations.LocalBianchiEgnell
import HlsLean.Foundations.Theorem6IFTCompletion
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Small weights and loss of translation symmetry

The joint statement `bare_theorem_5_physical_limits` fixes one median-normalized
unweighted optimizer before choosing a path of weights. Its projections
`bare_theorem_5_global_slope`, `bare_theorem_5_local_slope` and
`bare_theorem_5_angular_rate` give the two stability limits and the linear
angular gap. The diagonal case is `bare_theorem_5_conformal_dichotomy_physical`.

The lower bound separates displacements bounded away from zero from those
tending to zero. In the second case, masses in coordinate half-spaces and a
ball determine the translation and scale. Compactness of the linearized
operator and the description of its kernel control the remaining deviation.
The translation is used to identify the profile. The weighted distance still
uses the centered orbit, with common scale and the allowed constant phases.

The weight parameter and the translation length are independent. We first
differentiate the sharp value at the unweighted corner. A three-point
convexity inequality keeps the coefficient of the base integral. This
allows a fixed pair of one-weight endpoints to be used before passing
to the limit in the optimizing densities.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace

namespace HlsLean.Thm5Limits

open Bare Global LiebExistence
open SmoothDependence (Density inputs inputs_unit logKernel baseMeasure)
open SmallWeightAndStrip (based totalWeight pin transCost transAt dilation q_w
  translatedDeficit unitInputs ratios c_best c_near c_loc)
open private inverse_shift vertex log_shift shifted drift drift_upper moment
  centered_optimizer translated_optimum optimizer_variation difference_pin
  translated_eq sharp_limit inputs_bare cost_bounds inputs_global
  from HlsLean.Foundations.SmallWeightAndStrip
open private value value_le medianPair median_attained fixed_value_limit compact_densities
  change_power same_orbit extremal_of_value radial_input l1_of_logs
  from HlsLean.Foundations.SmoothAnalyticHessian

variable {n : ℕ} {e : BareExponents n} {E : ℕ → BareExponents n}
  {m w : Density n} {b : ℝ}

private structure Center (e : BareExponents n) (m w : Density n) : Prop where
  cm : Continuous m.val
  cw : Continuous w.val
  pm : ∀ x, 0 < m.val x
  pw : ∀ x, 0 < w.val x
  rm : MovingPlanes.RadialStrict m.val
  rw : MovingPlanes.RadialStrict w.val
  opt : value e m w = sharpConst e.toGlobal

private theorem center_exists (o : IsUnweightedSymmetric e) : ∃ m w, Center e m w := by
  obtain ⟨m,w,c,d,i,j,r,s,f⟩ := centered_optimizer o
  exact ⟨m,w,c,d,i,j,r,s,f⟩

private theorem antitone_density {f : Space n → ℝ} (p : ∀ x, 0 < f x)
    (r : MovingPlanes.RadialStrict f) : RadialAntitonePos f :=
  ⟨fun x => (p x).le, fun x y hx h => h.eq_or_lt.elim
    (fun a => (r.1 a).symm.le) (fun a => (r.2 x y hx a).le)⟩

private theorem coord_limit (o : IsUnweightedSymmetric e) (h : ∀ j, based e (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    Tendsto (SmoothAnalytic.coord ∘ E) atTop (𝓝 (SmoothAnalytic.coord e)) := by
  have a := squeeze_zero (fun i => (E i).hβ)
    (fun i => le_add_of_nonneg_right (E i).hγ) t
  have c := squeeze_zero (fun i => (E i).hγ)
    (fun i => le_add_of_nonneg_left (E i).hβ) t
  have u := (a.div_const (n:ℝ)).const_sub (1/e.p)
  have v := (c.div_const (n:ℝ)).const_sub (1/e.q)
  rw [zero_div,sub_zero] at u v
  unfold SmoothAnalytic.coord
  rw [o.1,o.2]
  refine (u.prodMk_nhds (v.prodMk_nhds (a.prodMk_nhds c))).congr fun j => ?_
  simp only [Function.comp_apply,(inverse_shift (h j)).1,(inverse_shift (h j)).2]

/-- An even limit cannot lie in a nontrivial translate of a strictly
radially decreasing profile. The argument works on the line as well. -/
private theorem center_fixed {f g : Space n → ℝ} {ρ a : ℝ} {y : Space n}
    (hn : 1 ≤ n) (hf : MovingPlanes.RadialStrict f) (hg : RadialAntitonePos g)
    (hp : 0 < ρ) (ha : 0 < a) (eq : ∀ᵐ x, g x = a * f (ρ • (x-y))) : y = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : (fun x : Space n => ‖x-y‖) =ᵐ[volume] fun x => ‖-x-y‖ := by
    filter_upwards [eq,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae eq,
      volume.ae_ne y,volume.ae_ne (-y),volume.ae_ne (0 : Space n)] with x hx hx' h₁ h₂ h₃
    have he : g x = g (-x) := le_antisymm
      (hg.2 _ _ (neg_ne_zero.mpr h₃) (norm_neg x).le) (hg.2 _ _ h₃ (norm_neg x).symm.le)
    change g (-x) = _ at hx'
    rw [hx,hx'] at he
    have hh := mul_left_cancel₀ ha.ne' he
    have hl := smul_ne_zero hp.ne' (sub_ne_zero.mpr h₁)
    have hr := smul_ne_zero hp.ne' (sub_ne_zero.mpr (mt neg_eq_iff_eq_neg.mp h₂))
    have he' : ‖ρ • (x-y)‖ = ‖ρ • (-x-y)‖ := by
      rcases lt_trichotomy ‖ρ • (x-y)‖ ‖ρ • (-x-y)‖ with h|h|h
      · exact False.elim ((hf.2 _ _ hl h).ne hh.symm)
      · exact h
      · exact False.elim ((hf.2 _ _ hr h).ne hh)
    rw [norm_smul,norm_smul] at he'
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hp.ne') he'
  have heq := Measure.eq_of_ae_eq h (by fun_prop) (by fun_prop)
  have ha' := congrFun heq y
  rw [sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at ha'
  ext j
  exact neg_eq_self.mp (congrArg (fun x : Space n => x j) ha')

private theorem centered_orbit (C : Center e m w) {a c : Density n}
    (r : medianPair a c) (z : value e a c = sharpConst e.toGlobal) :
    ∃ ρ > 0, ∀ d : BareExponents n,
      (a.input d.p =ᵐ[volume] (dilatePair d.toGlobal ρ (inputs d.toGlobal m w)).1) ∧
      (c.input d.q =ᵐ[volume] (dilatePair d.toGlobal ρ (inputs d.toGlobal m w)).2) := by
  obtain ⟨ρ,hρ,y,_,h₁,h₂⟩ := same_orbit (e := e) (extremal_of_value C.opt) (extremal_of_value z)
  have r₁ := antitone_density C.pm C.rm
  have r₂ := antitone_density C.pw C.rw
  have hy : y = 0 := by
    apply center_fixed e.hn (f := m.input e.p) _ (radial_input r.1 e.p_pos) hρ
      (rpow_pos_of_pos hρ ((n:ℝ)/e.p)) h₁
    exact ⟨fun _ _ h => congrArg (· ^ (1/e.p)) (C.rm.1 h),
      fun x y hx h => rpow_lt_rpow (C.pm y).le (C.rm.2 x y hx h) (one_div_pos.mpr e.p_pos)⟩
  subst y
  simp only [sub_zero] at h₁ h₂
  exact ⟨ρ,hρ,fun d => ⟨h₁.mono fun _ h => change_power r₁ r.1 e.p_pos d.p hρ h,
    h₂.mono fun _ h => change_power r₂ r.2.1 e.q_pos d.q hρ h⟩⟩

private theorem frozen_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    {a c : ℕ → Density n} (r : ∀ j, medianPair (a j) (c j))
    (z : ∀ j, value (E j) (a j) (c j) = sharpConst (E j).toGlobal)
    (d : BareExponents n) :
    Tendsto (fun j => value d (a j) (c j)) atTop (𝓝 (value d m w)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,u,v,_,s,f,l,k⟩ := compact_densities (d := E ∘ φ) (a := a ∘ φ) (b := c ∘ φ)
    ((coord_limit o h t).comp hφ) (fun _ => r _) (fun _ => z _)
  obtain ⟨ρ,hρ,g⟩ := centered_orbit C s f
  have eq : value d u v = value d m w :=
    (TwoSlot.Physical.congr_pairing d.toGlobal (f := inputs d.toGlobal u v)
      (g := dilatePair d.toGlobal ρ (inputs d.toGlobal m w)) (g d).1 (g d).2).trans
        (pairing_dilate _ hρ _)
  rw [← eq]
  exact ⟨ψ,fixed_value_limit d (a := a ∘ φ ∘ ψ) (b := c ∘ φ ∘ ψ)
    (fun _ => r _) s l k⟩

/-! ## Secants at the two weight faces -/

private theorem exp_secant {x y z s u v : ℝ} (_p : 0 < s)
    (a : 0 ≤ u) (b : 0 ≤ v) (c : u+v ≤ s) :
    s * exp (x-u*y-v*z) ≤ (s-(u+v))*exp x + u*exp (x-s*y) + v*exp (x-s*z) := by
  let X := x-u*y-v*z
  have j (t : ℝ) : exp X * (t-X+1) ≤ exp t := by
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-X)) (exp_pos X).le
    rwa [← exp_add,add_sub_cancel] at k
  have r := mul_le_mul_of_nonneg_left (j x) (sub_nonneg.mpr c)
  have l := mul_le_mul_of_nonneg_left (j (x-s*y)) a
  have g := mul_le_mul_of_nonneg_left (j (x-s*z)) b
  unfold X at *
  linear_combination r + l + g

private theorem chord (o : IsUnweightedSymmetric e) {d A B : BareExponents n} {s : ℝ}
    (h : based e d) (a : based e A) (c : based e B)
    (a₁ : A.β = s) (a₂ : A.γ = 0) (c₁ : B.β = 0) (c₂ : B.γ = s)
    (p : 0 < s) (l : totalWeight d ≤ s) (m w : Density n) :
    s * value d m w ≤ (s-totalWeight d) * sharpConst e.toGlobal +
      d.β * value A m w + d.γ * value B m w := by
  let J := fun (u : BareExponents n) z => exp (logKernel u.toGlobal m w z)
  have i (u) : Integrable (J u) (baseMeasure n) := (SmoothDependence.frozen_integral _ _ _).1
  have j (u) : (∫ z, J u z ∂baseMeasure n) = value u m w :=
    (SmoothDependence.frozen_integral _ _ _).2
  have k := integral_mono ((i d).const_mul s)
    ((((i e).const_mul (s-totalWeight d)).add ((i A).const_mul d.β)).add ((i B).const_mul d.γ))
    (fun z => by
      simp only [Pi.add_apply,J,log_shift o h,log_shift o a,log_shift o c,a₁,a₂,c₁,c₂,
        zero_mul,sub_zero]
      exact exp_secant p d.hβ d.hγ l)
  simp only [Pi.add_apply] at k
  rw [integral_add (((i e).const_mul _).fun_add ((i A).const_mul _)) ((i B).const_mul _),
    integral_add ((i e).const_mul _) ((i A).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    j d,j e,j A,j B] at k
  exact k.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (value_le e m w) (sub_nonneg.mpr l)) le_rfl) le_rfl)

private theorem chord_div {d : BareExponents n} {s S x y z : ℝ}
    (p : 0 < s) (q : IsWeighted d)
    (h : s*x ≤ (s-totalWeight d)*S + d.β*y + d.γ*z) :
    (x-S)/totalWeight d ≤
      (d.β/totalWeight d)*((y-S)/s) + (1-d.β/totalWeight d)*((z-S)/s) := by
  have ht : 0 < totalWeight d := q
  field_simp
  unfold totalWeight at *
  linarith

private def slope (e : BareExponents n) (m w : Density n) (b : ℝ) :=
  -(sharpConst e.toGlobal * (b*moment m+(1-b)*moment w))

private theorem variation (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) (z : Space n) :
    Integrable (fun x => (shifted m z).val x * drift (shifted m z) x) ∧
    Integrable (fun x => (shifted w z).val x * drift (shifted w z) x) ∧
    Tendsto (fun j => (value (E j) (shifted m z) (shifted w z) -
      sharpConst e.toGlobal) / totalWeight (E j)) atTop
      (𝓝 (slope e (shifted m z) (shifted w z) b)) := by
  obtain ⟨A,p,u⟩ := drift_upper e C.cm C.pm C.rm z
  obtain ⟨B,q,v⟩ := drift_upper e C.cw C.pw C.rw z
  exact optimizer_variation o (fun x => C.pm (x+z)) (fun x => C.pw (x+z))
    (translated_optimum o m w C.opt z) p u q v h g t l

private theorem shift_zero (a : Density n) : shifted a 0 = a := by
  cases a
  simp [shifted]

private theorem face_secants (C : Center e m w) (o : IsUnweightedSymmetric e)
    (z : Space n) {k : ℝ} (hk : slope e (shifted m z) (shifted w z) b < k) :
    ∃ s > 0, ∃ A B : BareExponents n, based e A ∧ based e B ∧
      A.β = s ∧ A.γ = 0 ∧ B.β = 0 ∧ B.γ = s ∧
      b*((value A (shifted m z) (shifted w z) - sharpConst e.toGlobal)/s) +
      (1-b)*((value B (shifted m z) (shifted w z) - sharpConst e.toGlobal)/s) < k := by
  let s := fun i : ℕ => (1 / ((i:ℝ)+1)) * (e.α/2)
  have ps (i) : 0 < s i := mul_pos (by positivity) (half_pos e.hα_pos)
  have ls (i) : s i < e.α := by
    have h := mul_le_of_le_one_left (half_pos e.hα_pos).le
      (show 1 / ((i:ℝ)+1) ≤ 1 by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i])
    exact h.trans_lt (half_lt_self e.hα_pos)
  have ts : Tendsto s atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (e.α/2)
  choose A a a₁ a₂ using fun i => vertex o (ps i).le (le_refl 0) (by simpa using ls i)
  choose B c c₁ c₂ using fun i => vertex o (le_refl 0) (ps i).le (by simpa using ls i)
  have tA (i) : totalWeight (A i) = s i := by rw [totalWeight,a₁,a₂,add_zero]
  have tB (i) : totalWeight (B i) = s i := by rw [totalWeight,c₁,c₂,zero_add]
  have u := (variation C o a (fun i => show 0 < totalWeight (A i) by rw [tA]; exact ps i)
    (ts.congr fun i => (tA i).symm) (b := 1) (tendsto_const_nhds.congr
      fun i => by rw [a₁,tA,div_self (ps i).ne']) z).2.2
  have v := (variation C o c (fun i => show 0 < totalWeight (B i) by rw [tB]; exact ps i)
    (ts.congr fun i => (tB i).symm) (b := 0) (tendsto_const_nhds.congr
      fun i => by rw [c₁,zero_div]) z).2.2
  simp only [tA] at u
  simp only [tB] at v
  have r := (u.const_mul b).add (v.const_mul (1-b))
  unfold slope at r hk
  obtain ⟨i,hi⟩ := (r.eventually_lt_const (show _ < k by linarith only [hk])).exists
  exact ⟨s i,ps i,A i,B i,a i,c i,a₁ i,a₂ i,c₁ i,c₂ i,hi⟩

private theorem sharp_derivative (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) :
    Tendsto (fun j => (sharpConst (E j).toGlobal - sharpConst e.toGlobal) /
      totalWeight (E j)) atTop (𝓝 (slope e m w b)) := by
  have v := (variation C o h g t l 0).2.2
  rw [shift_zero,shift_zero] at v
  refine tendsto_order.2 ⟨fun k hk => ?_,fun k hk => ?_⟩
  · filter_upwards [v.eventually_const_lt hk] with i hi
    exact hi.trans_le (div_le_div_of_nonneg_right
      (sub_le_sub (value_le (E i) m w) le_rfl) (show 0 ≤ totalWeight (E i) from
        add_nonneg (E i).hβ (E i).hγ))
  choose a c r z using fun i => median_attained (E i)
  have sk : slope e (shifted m 0) (shifted w 0) b < k := by rwa [shift_zero,shift_zero]
  obtain ⟨s,p,A,B,ha,hc,a₁,a₂,c₁,c₂,hs⟩ := face_secants C o 0 sk
  rw [shift_zero,shift_zero] at hs
  have u := frozen_limit C o h t r z
  have vA := ((u A).sub_const (sharpConst e.toGlobal)).div_const s
  have vB := ((u B).sub_const (sharpConst e.toGlobal)).div_const s
  have j := (l.mul vA).add ((l.const_sub 1).mul vB)
  filter_upwards [j.eventually_lt_const hs,t.eventually_lt_const p] with i hi ht
  rw [← z i]
  exact (chord_div p (g i) (chord o (h i) ha hc a₁ a₂ c₁ c₂ p ht.le (a i) (c i))).trans_lt hi

/-- Here the numerator is the actual deficit, including the change in
the sharp constant. No centered reference deficit is subtracted. -/
private theorem deficit_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) (v : Space n) (r : ℝ) :
    Tendsto (fun j => translatedDeficit (E j) m.val w.val (r • v) / totalWeight (E j))
      atTop (𝓝 (b * pin m.val v r + (1-b) * pin w.val v r)) := by
  obtain ⟨a,c,_⟩ := variation C o h g t l 0
  rw [shift_zero] at a c
  obtain ⟨u,x,y⟩ := variation C o h g t l (-(r • v))
  have S := sharpConst_pos e.toGlobal
  have L := ((sharp_derivative C o h g t l).sub y).div (sharp_limit o h t) S.ne'
  rw [← difference_pin e m v r a u,← difference_pin e w v r c x]
  convert L.congr (f₂ := fun j => translatedDeficit (E j) m.val w.val (r • v) /
      totalWeight (E j)) (fun i => by
    have p := sharpConst_pos (E i).toGlobal
    have q : 0 < totalWeight (E i) := g i
    rw [Pi.div_apply,translated_eq]
    unfold value
    field_simp
    ring) using 2
  unfold slope
  field_simp
  ring

/-! ## Continuity of the distance to the centered orbit -/

open Stability (mazur mazurDistSq)
open TwoSlot.Physical (cost cost_dilate cost_nonneg extremal_dilate)
open SmoothDependence (unit_slots distanceSq mazur_glb)
open Foundations.StabilityFull (mazurDistSq_le_four mazurDistSq_nonneg)

private theorem sq_int {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 0 < p) {f g : Space n → X}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume) :
    Integrable (fun x => ‖mazur p (f x) - mazur p (g x)‖ ^ 2) := by
  have h := (Stability.radial_mem hp two_pos hf).sub (Stability.radial_mem hp two_pos hg)
  simpa only [Pi.sub_apply,rpow_two,mazur] using Stability.moment_int two_pos h

private theorem slot_triangle {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ)
    {f g u : Space n → ℝ} (hf : UnitLp volume p f) (hg : UnitLp volume p g)
    (hu : UnitLp volume p u) :
    mazurDistSq volume p f u ≤ mazurDistSq volume p f g + 4*δ +
      (1+1/δ)*mazurDistSq volume p g u := by
  have h := sq_int hp hf.1 hg.1
  have k := sq_int hp hg.1 hu.1
  have q : mazurDistSq volume p f u ≤ (1+δ)*mazurDistSq volume p f g +
      (1+1/δ)*mazurDistSq volume p g u := by
    unfold mazurDistSq
    rw [← integral_const_mul,← integral_const_mul,← integral_add (h.const_mul _) (k.const_mul _)]
    refine integral_mono (sq_int hp hf.1 hu.1) ((h.const_mul _).add (k.const_mul _)) fun x => ?_
    simp only [Real.norm_eq_abs,sq_abs]
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add δ,← mul_assoc δ (1+1/δ),show δ*(1+1/δ) = δ+1 by field_simp]
    linarith only [sq_nonneg (δ*(mazur p (f x)-mazur p (g x))-(mazur p (g x)-mazur p (u x)))]
  linarith only [q,mul_le_mul_of_nonneg_right (mazurDistSq_le_four hp hf hg) hd.le]

private theorem cost_triangle {d : Exponents n} {δ : ℝ} (hd : 0 < δ) {f g u : Pair n}
    (hf : d.unitPair f) (hg : d.unitPair g) (hu : d.unitPair u) :
    cost d f u ≤ cost d f g + (8*δ + (1+1/δ)*cost d g u) := by
  have a := slot_triangle (p_pos d) hd (unit_slots hf).1 (unit_slots hg).1 (unit_slots hu).1
  have b := slot_triangle (r_pos d) hd (unit_slots hf).2 (unit_slots hg).2 (unit_slots hu).2
  unfold cost mazurCost
  linarith only [a,b]

private theorem cost_symm (d : Exponents n) (u v : Pair n) : cost d u v = cost d v u := by
  apply congrArg₂ (· + ·) <;> apply integral_congr_ae <;>
    filter_upwards with x <;> rw [norm_sub_rev]

private theorem cost_congr (d : Exponents n) (f : Pair n) {u v : Pair n}
    (h : u.1 =ᵐ[volume] v.1) (k : u.2 =ᵐ[volume] v.2) : cost d f u = cost d f v := by
  apply congrArg₂ (· + ·)
  · exact integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])
  · exact integral_congr_ae (k.mono fun y hy => by dsimp only; rw [hy])

private theorem mazur_density {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    mazur p (x ^ (1/p)) = √x := by
  rw [Stability.mazur_nonnegative (rpow_nonneg hx _) hp,← rpow_mul hx,
    show 1/p*(p/2) = 1/2 by field_simp,sqrt_eq_rpow]

private theorem slot_density {p : ℝ} (hp : 0 < p) (u v : Density n) :
    mazurDistSq volume p (u.input p) (v.input p) ≤ ∫ x, |u.val x - v.val x| := by
  refine integral_mono_ae (sq_int hp (u.unit hp).1 (v.unit hp).1) (u.int.sub v.int).abs ?_
  filter_upwards [u.pos,v.pos] with x hx hy
  simp only [Density.input,mazur_density hp hx.le,mazur_density hp hy.le,
    Real.norm_eq_abs,sq_abs]
  rcases le_total (u.val x) (v.val x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_sqrt hx.le,sq_sqrt hy.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (u.val x))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_sqrt hx.le,sq_sqrt hy.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (v.val x))]

private theorem optimizer_approximation (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → Pair n), StrictMono φ ∧
      (∀ j, (E (φ j)).toGlobal.extremal (F j)) ∧
      Tendsto (fun j => cost (E (φ j)).toGlobal (F j)
        (inputs (E (φ j)).toGlobal m w)) atTop (𝓝 0) := by
  choose a c r z using fun i => median_attained (E i)
  obtain ⟨φ,u,v,hφ,s,f,l,k⟩ := compact_densities (coord_limit o h t) r z
  obtain ⟨ρ,p,g⟩ := centered_orbit C s f
  have i := l1_of_logs (a := a ∘ φ) (fun j => (r _).1) s.1 l
  have j := l1_of_logs (a := c ∘ φ) (fun j => (r _).2.1) s.2.1 k
  let D := fun i => (E (φ i)).toGlobal
  let H := fun i => inputs (D i) (a (φ i)) (c (φ i))
  let F := fun i => dilatePair (D i) ρ⁻¹ (H i)
  refine ⟨φ,F,hφ,fun i => extremal_dilate (inv_pos.mpr p) (extremal_of_value (z _)),?_⟩
  have y := i.add j
  rw [zero_add] at y
  refine squeeze_zero (fun i => cost_nonneg _ _ _) (fun i => ?_) y
  have eq : dilatePair (D i) ρ (F i) = H i := by
    ext x <;> simp only [F,dilatePair, inv_smul_smul₀ p.ne', ← mul_assoc,
      Real.inv_rpow p.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos p _).ne', one_mul]
  change cost (D i) (F i) (inputs (D i) m w) ≤ _
  rw [← cost_dilate _ p,eq,← cost_congr _ _ (u := inputs (D i) u v) (g (E (φ i))).1 (g (E (φ i))).2]
  exact add_le_add (slot_density (p_pos (D i)) _ _) (slot_density (r_pos (D i)) _ _)

private theorem glb_cost (d : BareExponents n) (wd : IsWeighted d) (f : Pair n)
    {F : Pair n} (hF : d.toGlobal.extremal F) :
    IsGLB ((fun a => cost d.toGlobal f (dilatePair d.toGlobal a F)) '' Ioi 0)
      (distanceSq d.toGlobal f) := by
  have g := mazur_glb d.toGlobal f
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    exact g.1 (mem_image_of_mem _ (extremal_dilate ha hF))
  · intro l hl
    apply g.2
    rintro _ ⟨G,hG,rfl⟩
    obtain ⟨a,ha,y,hy,i,j⟩ := same_orbit (e := d) hF hG
    rw [hy wd] at i j
    simp only [sub_zero] at i j
    change l ≤ cost d.toGlobal f G
    rw [cost_congr _ f (v := dilatePair d.toGlobal a F) i j]
    exact hl (mem_image_of_mem _ ha)

private theorem trans_slot {p : ℝ} (hp : 0 < p) {m : Density n}
    (pm : ∀ x, 0 < m.val x) (v : Space n) (h : ℝ) {a : ℝ} (ha : 0 < a) :
    mazurDistSq volume p ((shifted m (-(h • v))).input p)
      (fun x => a ^ ((n:ℝ)/p) * m.input p (a • x)) = transAt m.val v h a⁻¹ := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have l : a ^ ((n:ℝ)/p) * m.input p (a • x) = (dilation m.val a⁻¹ x) ^ (1/p) := by
    simp only [dilation,inv_inv,inv_pow,Density.input]
    rw [mul_rpow (pow_pos ha n).le (pm _).le,← rpow_natCast,← rpow_mul ha.le,mul_one_div]
  dsimp only
  rw [l]
  have pd : 0 < dilation m.val a⁻¹ x :=
    mul_pos (inv_pos.mpr (pow_pos (inv_pos.mpr ha) n)) (pm _)
  simp only [Density.input,shifted,← sub_eq_add_neg,mazur_density hp (pm _).le,
    mazur_density hp pd.le,Real.norm_eq_abs,sq_abs]

private def test (d : BareExponents n) (m w : Density n) (v : Space n) (r : ℝ) :=
  inputs d.toGlobal (shifted m (-(r • v))) (shifted w (-(r • v)))

private theorem glb_trans (C : Center e m w) (d : BareExponents n) (v : Space n) (r : ℝ) :
    IsGLB ((fun a => cost d.toGlobal (test d m w v r)
      (dilatePair d.toGlobal a (inputs d.toGlobal m w))) '' Ioi 0) (transCost m.val w.val v r) := by
  have eq : ((fun a => cost d.toGlobal (test d m w v r)
      (dilatePair d.toGlobal a (inputs d.toGlobal m w))) '' Ioi 0) =
      ((fun a => transAt m.val v r a + transAt w.val v r a) '' Ioi 0) := by
    have u (a : ℝ) (ha : 0 < a) :
        cost d.toGlobal (test d m w v r) (dilatePair d.toGlobal a (inputs d.toGlobal m w)) =
          transAt m.val v r a⁻¹ + transAt w.val v r a⁻¹ :=
      congrArg₂ (· + ·) (trans_slot d.p_pos C.pm v r ha) (trans_slot d.q_pos C.pw v r ha)
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a⁻¹,show 0 < a⁻¹ from inv_pos.mpr ha,(u a ha).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a⁻¹,show 0 < a⁻¹ from inv_pos.mpr ha,by dsimp only; rw [u _ (inv_pos.mpr ha),inv_inv]⟩
  rw [eq]
  refine isGLB_csInf (nonempty_Ioi.image _) ⟨0,?_⟩
  rintro _ ⟨a,_,rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

private theorem orbit_compare {d : Exponents n} {f F G : Pair n}
    (hf : d.unitPair f) (hF : d.unitPair F) (hG : d.unitPair G)
    {x y : ℝ} (hx : IsGLB ((fun a => cost d f (dilatePair d a F)) '' Ioi 0) x)
    (hy : IsGLB ((fun a => cost d f (dilatePair d a G)) '' Ioi 0) y)
    {δ : ℝ} (p : 0 < δ) : y - x ≤ 8*δ + (1+1/δ)*cost d F G := by
  rw [sub_le_comm]
  apply hx.2
  rintro _ ⟨a,ha,rfl⟩
  have i := cost_triangle p hf (unitPair_dilate _ ha hF) (unitPair_dilate _ ha hG)
  rw [cost_dilate _ ha] at i
  exact sub_le_iff_le_add.mpr ((hy.1 (mem_image_of_mem _ ha)).trans i)

private theorem distance_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) (v : Space n) (r : ℝ) :
    Tendsto (fun i => distanceSq (E i).toGlobal (test (E i) m w v r))
      atTop (𝓝 (transCost m.val w.val v r)) := by
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨φ,F,_,hf,k⟩ := optimizer_approximation C o (E := E ∘ ψ)
    (fun i => h _) (t.comp hψ)
  refine ⟨φ,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  let δ := ε/16
  have p : 0 < δ := by unfold δ; positivity
  have a := (k.const_mul (1+1/δ)).const_add (8*δ)
  rw [mul_zero,add_zero] at a
  filter_upwards [a.eventually_lt_const (show 8*δ < ε by unfold δ; linarith)] with i hi
  let d := E (ψ (φ i))
  have y := glb_cost d (g _) (test d m w v r) (hf i)
  have x := glb_trans C d v r
  have u : d.toGlobal.unitPair (test d m w v r) := inputs_unit _ _ _
  have l := orbit_compare u (hf i).1 (inputs_unit _ _ _) y x p
  have j := orbit_compare u (inputs_unit _ _ _) (hf i).1 x y p
  rw [cost_symm] at j
  rw [Real.dist_eq,abs_lt]
  exact ⟨by rw [neg_lt]; simpa only [neg_sub] using l.trans_lt hi,j.trans_lt hi⟩

private theorem test_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    let F := fun i => test (E i) m w v r
    let D := fun i => bareMazurDistSq (E i) (F i).1 (F i).2
    (∀ i, unitInputs (E i) (F i).1 (F i).2) ∧
    transCost m.val w.val v r ∈ Ioc (0:ℝ) 4 ∧
    Tendsto D atTop (𝓝 (transCost m.val w.val v r)) ∧
    Tendsto (fun i => bianchiEgnellDeficit (E i) (F i).1 (F i).2 / D i / totalWeight (E i))
      atTop (𝓝 (q_w m.val w.val v b r)) := by
  intro F D
  have d := cost_bounds C.cm C.pm C.pw C.rm C.rw v r
    (by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]; exact hr)
  have k : Tendsto D atTop (𝓝 (transCost m.val w.val v r)) := by
    refine (distance_limit C o h g t v r).congr fun i => ?_
    rw [show D i = _ from BareBridge.bareMazurDistSq_eq_smooth (E i) (F i).1 (F i).2]
  refine ⟨fun i => inputs_bare _ _ _,d,k,?_⟩
  refine ((deficit_limit C o h g t l v r).div k d.1.ne').congr fun i => ?_
  rw [Pi.div_apply,div_right_comm]
  rfl

/-- The shift is fixed before the weights tend to zero. The true
punctured quotient and its moving orbit denominator converge jointly. -/
theorem bare_theorem_5_shifted_tests {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      ∀ E : ℕ → BareExponents n,
      (∀ i, (E i).α = e.α ∧ (E i).a = e.a + (E i).β ∧ (E i).b = e.b + (E i).γ) →
      (∀ i, IsWeighted (E i)) →
      let t := fun i => (E i).β + (E i).γ
      Tendsto t atTop (𝓝 0) → ∀ b : ℝ, Tendsto (fun i => (E i).β / t i) atTop (𝓝 b) →
      ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ h > (0:ℝ),
      let L := fun f : EuclideanSpace ℝ (Fin n) → ℝ => ∫ x, f x * log (‖x+h • v‖ / ‖x‖)
      let A := fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) =>
        ∫ x, (√(f (x-h • v)) - √((a^n)⁻¹ * f (a⁻¹ • x)))^2
      let D := sInf ((fun a => A m a + A w a) '' Ioi 0)
      let F := fun i x => m (x-h • v) ^ (1/(E i).p)
      let G := fun i x => w (x-h • v) ^ (1/(E i).q)
      let d := fun i => bareMazurDistSq (E i) (F i) (G i)
      D ∈ Ioc (0:ℝ) 4 ∧ Tendsto d atTop (𝓝 D) ∧
      Tendsto (fun i => bianchiEgnellDeficit (E i) (F i) (G i) / t i)
        atTop (𝓝 (b*L m+(1-b)*L w)) ∧
      Tendsto (fun i => bianchiEgnellDeficit (E i) (F i) (G i) / d i / t i)
        atTop (𝓝 ((b*L m+(1-b)*L w)/D)) := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,C.cm,C.cw,C.pm,C.pw,⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,
    ⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,m.mass,w.mass,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),?_⟩
  intro E h g _ t b l v hv r hr
  obtain ⟨_,p,k,u⟩ := test_limit C o (E := E) h g t l hv hr
  exact ⟨p,k,deficit_limit C o h g t l v r,u⟩

/-! ## Independent phases on a common optimizing pair -/

open ComplexExt (complexDeficit complexMazurDistSq signedRealMazurDistSq)
open private cast_unit unit_cast anchor_slots cast_deficit cast_mazur sign_norm
  from HlsLean.Foundations.PowerSharpnessAllOrders
open private near_nonempty best_nonempty bdd_ratios from HlsLean.Foundations.SmallWeightAndStrip

private def unitSphere {X : Type} [NormedAddCommGroup X] [MeasurableSpace X]
    (e : BareExponents n) (f g : Space n → X) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1

private def prices {X : Type} [NormedAddCommGroup X] [MeasurableSpace X]
    (e : BareExponents n) (δ D : (Space n → X) → (Space n → X) → ℝ)
    (S : Set ℝ) : Set ℝ :=
  {a | ∃ f g, unitSphere e f g ∧ 0 < D f g ∧ D f g ∈ S ∧ a = δ f g / D f g}

private def realPrices (e : BareExponents n) :=
  prices e (bianchiEgnellDeficit e) (signedRealMazurDistSq e)

private def complexPrices (e : BareExponents n) :=
  prices e (complexDeficit e) (complexMazurDistSq e)

private theorem phase_point {p : ℝ} (hp : 0 < p) {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (pf : ∀ᵐ x, 0 ≤ f x) (pF : ∀ᵐ x, 0 ≤ F x) {u : ℂ} (hu : ‖u‖ = 1) :
    mazurDistSq volume p f F ≤ mazurDistSq volume p (fun x => (f x : ℂ))
      (fun x => u * (F x : ℂ)) := by
  refine integral_mono_ae (sq_int hp hf.1 hF.1)
    (sq_int hp (cast_unit hf).1 (unit_cast hF hu).1) ?_
  filter_upwards [pf,pF] with x hx hy
  have h := abs_norm_sub_norm_le (mazur p (f x : ℂ)) (mazur p (u * (F x : ℂ)))
  rw [Stability.mazur_nonnegative hx hp,Stability.mazur_nonnegative hy hp,Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [mazur,Stability.norm_radial (half_pos hp),norm_mul,hu,one_mul,Complex.norm_real,
    Real.norm_of_nonneg hx,Real.norm_of_nonneg hy] using h

private theorem signed_cast (p : ℝ) (f F : Space n → ℝ) (s : ℝ) :
    mazurDistSq volume p (fun x => (f x : ℂ)) (fun x => (s : ℂ) * (F x : ℂ)) =
    mazurDistSq volume p f (fun x => s * F x) := by
  rw [cast_mazur]
  simp only [bareMazurMap,mazurDistSq,mazur,Stability.radial,Real.norm_eq_abs,smul_eq_mul,sq_abs]

private theorem positive_distances {f g : Space n → ℝ} (u : unitInputs e f g) :
    signedRealMazurDistSq e f g = bareMazurDistSq e f g ∧
    complexMazurDistSq e (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) = bareMazurDistSq e f g := by
  obtain ⟨F,G,hF,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨a,c⟩ := unit_slots (inputs_global u)
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  have d := mazur_glb e.toGlobal (f,g)
  have h {H K} (z : IsBareExtremal e H K) {s t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
      distanceSq e.toGlobal (f,g) ≤
        mazurDistSq volume e.p (fun x => (f x : ℂ)) (fun x => s * (H x : ℂ)) +
        mazurDistSq volume e.q (fun x => (g x : ℂ)) (fun x => t * (K x : ℂ)) := by
    have j : (H,K) ∈ SmoothDependence.optimizers e.toGlobal :=
      (BareBridge.isBareExtremal_iff_global_extremal e H K).mp z
    exact (d.1 (mem_image_of_mem _ j)).trans (add_le_add
      (phase_point e.p_pos a (anchor_slots e z).1 u.2.2.1 z.2.2.1 hs)
      (phase_point e.q_pos c (anchor_slots e z).2 u.2.2.2.1 z.2.2.2.1 ht))
  constructor
  · unfold signedRealMazurDistSq
    apply le_antisymm
    · apply d.2
      rintro _ ⟨H,hH,rfl⟩
      have z := (BareBridge.isBareExtremal_iff_global_extremal e H.1 H.2).mpr hH
      refine csInf_le ?_ ⟨H.1,H.2,1,1,z,by simp,by simp,?_⟩
      · refine ⟨0,?_⟩
        rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
        exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)
      · simp only [one_mul]; rfl
    · refine le_csInf ⟨_,F,G,1,1,hF,by simp,by simp,rfl⟩ ?_
      rintro _ ⟨H,K,s,t,z,hs,ht,rfl⟩
      rw [← signed_cast,← signed_cast]
      exact h z (sign_norm hs) (sign_norm ht)
  · unfold complexMazurDistSq
    apply le_antisymm
    · apply d.2
      rintro _ ⟨H,hH,rfl⟩
      have z := (BareBridge.isBareExtremal_iff_global_extremal e H.1 H.2).mpr hH
      refine csInf_le ?_ ⟨H.1,H.2,(↑(1:ℝ):ℂ),(↑(1:ℝ):ℂ),z,by simp,by simp,?_⟩
      · refine ⟨0,?_⟩
        rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
        exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)
      · rw [signed_cast,signed_cast]; simp only [one_mul]; rfl
    · refine le_csInf ⟨_,F,G,1,1,hF,norm_one,norm_one,rfl⟩ ?_
      rintro _ ⟨H,K,s,t,z,hs,ht,rfl⟩
      exact h z hs ht

private theorem include_prices (e : BareExponents n) (S : Set ℝ) :
    ratios e S ⊆ realPrices e S ∧ ratios e S ⊆ complexPrices e S := by
  constructor
  · rintro _ ⟨f,g,u,h,k,rfl⟩
    refine ⟨f,g,⟨u.1,u.2.1,u.2.2.2.2⟩,?_⟩
    rw [(positive_distances u).1]
    exact ⟨h,k,rfl⟩
  · rintro _ ⟨f,g,u,h,k,rfl⟩
    obtain ⟨a,c⟩ := unit_slots (inputs_global u)
    refine ⟨fun x => (f x : ℂ),fun y => (g y : ℂ),
      ⟨(cast_unit a).1.1.aemeasurable,(cast_unit c).1.1.aemeasurable,?_,?_⟩,?_⟩
    · exact (eLpNorm_congr_norm_ae (ae_of_all volume fun x => Complex.norm_real (f x))).trans
        u.2.2.2.2.1
    · exact (eLpNorm_congr_norm_ae (ae_of_all volume fun y => Complex.norm_real (g y))).trans
        u.2.2.2.2.2
    rw [(positive_distances u).2,cast_deficit e a c]
    exact ⟨h,k,rfl⟩

private def families (e : BareExponents n) : Set (Set ℝ → Set ℝ) :=
  {ratios e,realPrices e,complexPrices e}

private theorem price_bounds (e : BareExponents n) {R : Set ℝ → Set ℝ} (r : R ∈ families e) :
    ∃ c > 0, ∀ S : Set ℝ, ratios e S ⊆ R S ∧ R S ⊆ Icc c 4 := by
  rcases r with rfl|rfl|rfl
  · obtain ⟨c,_,p,_,a⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg e
    refine ⟨c,p,fun S => ⟨Subset.rfl,?_⟩⟩
    rintro _ ⟨f,g,⟨u,v,i,j,h,k⟩,d,_,rfl⟩
    have t := a f g u v h k i j
    exact ⟨(le_div_iff₀ d).mpr t.1,(div_le_iff₀ d).mpr t.2.1⟩
  · obtain ⟨c,_,p,_,a⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real e
    refine ⟨c,p,fun S => ⟨(include_prices e S).1,?_⟩⟩
    rintro _ ⟨f,g,⟨u,v,h,k⟩,d,_,rfl⟩
    have t := a f g u v h k
    exact ⟨(le_div_iff₀ d).mpr t.1,(div_le_iff₀ d).mpr t.2.1⟩
  · obtain ⟨c,_,p,_,a⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex e
    refine ⟨c,p,fun S => ⟨(include_prices e S).2,?_⟩⟩
    rintro _ ⟨f,g,⟨u,v,h,k⟩,d,_,rfl⟩
    have t := a f g u v h k
    exact ⟨(le_div_iff₀ d).mpr t.1,(div_le_iff₀ d).mpr t.2.1⟩

private def near (R : Set ℝ → Set ℝ) (r : ℝ) := sInf (R (Iic (r^2)))
private def localPrice (R : Set ℝ → Set ℝ) := sSup (near R '' Ioi 0)

private theorem price_mono {R : Set ℝ → Set ℝ} (r : R ∈ families e) : Monotone R := by
  intro S T st
  rcases r with rfl|rfl|rfl <;> rintro _ ⟨f,g,u,h,k,rfl⟩ <;> exact ⟨f,g,u,h,st k,rfl⟩

private theorem price_limits {R : Set ℝ → Set ℝ} (r : R ∈ families e) :
    0 < sInf (R univ) ∧ sInf (R univ) ≤ c_best e ∧
    sInf (R univ) ≤ localPrice R ∧ localPrice R ≤ c_loc e ∧
    Tendsto (near R) (𝓝[>] 0) (𝓝 (localPrice R)) ∧
    liminf (near R) (𝓝[>] 0) = localPrice R := by
  obtain ⟨c,p,h⟩ := price_bounds e r
  have B (S) : BddBelow (R S) := ⟨c,fun _ u => ((h S).2 u).1⟩
  have g : (R univ).Nonempty := (best_nonempty e).mono (h _).1
  have a {s : ℝ} (hs : 0 < s) : (R (Iic (s^2))).Nonempty :=
    (near_nonempty e hs).mono (h _).1
  have b {s : ℝ} (hs : 0 < s) : near R s ≤ c_near e s :=
    le_csInf (near_nonempty e hs) fun _ u => csInf_le (B _) ((h _).1 u)
  have k : c_loc e ∈ upperBounds (near R '' Ioi 0) := by
    rintro _ ⟨s,hs,rfl⟩
    exact (b hs).trans (SmallWeightAndStrip.near_le_local e hs)
  have j {s : ℝ} (hs : 0 < s) : near R s ≤ localPrice R :=
    le_csSup ⟨_,k⟩ ⟨s,hs,rfl⟩
  have l : Tendsto (near R) (𝓝[>] 0) (𝓝 (localPrice R)) := by
    refine tendsto_order.2 ⟨fun x hx => ?_,fun y hy => ?_⟩
    · obtain ⟨_,⟨s,hs,rfl⟩,u⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image (near R)) hx
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show 0 < s from hs))] with t ht hts
      apply u.trans_le
      exact le_csInf (a ht) fun _ v => csInf_le (B _)
        (price_mono r (Iic_subset_Iic.mpr (pow_le_pow_left₀ (le_of_lt ht) (le_of_lt hts) 2)) v)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (j ht).trans_lt hy
  exact ⟨p.trans_le (le_csInf g fun _ u => ((h _).2 u).1),
    le_csInf (best_nonempty e) fun _ u => csInf_le (B _) ((h _).1 u),
    (le_csInf (a zero_lt_one) fun _ u => csInf_le (B _) (price_mono r (subset_univ _) u)).trans
      (j zero_lt_one),csSup_le (nonempty_Ioi.image _) fun _ u => k u,l,l.liminf_eq⟩

private theorem split_bounds (g : ∀ j, IsWeighted (E j))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b)) : b ∈ Icc (0:ℝ) 1 := by
  exact ⟨ge_of_tendsto l (Eventually.of_forall fun i =>
    div_nonneg (E i).hβ (show 0 < totalWeight (E i) from g i).le),
    le_of_tendsto l (Eventually.of_forall fun i => (div_le_one (show 0 < totalWeight (E i)
      from g i)).mpr (le_add_of_nonneg_right (E i).hγ))⟩

private theorem pin_lower (C : Center e m w) (v : Space n) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (r : ℝ) : 0 ≤ q_w m.val w.val v b r := by
  have k {a : Density n} (p : ∀ x, 0 < a.val x) (h : MovingPlanes.RadialStrict a.val) :
      0 ≤ pin a.val v r := SmallWeightAndStrip.pin_nonneg _
    ⟨fun _ _ d => h.1 d,(antitone_density p h).2⟩ v r
  exact div_nonneg (add_nonneg (mul_nonneg hb.1 (k C.pm C.rm))
    (mul_nonneg (sub_nonneg.mpr hb.2) (k C.pw C.rw))) (SmallWeightAndStrip.transCost_nonneg ..)

private theorem upper (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ j, based e (E j)) (g : ∀ j, IsWeighted (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (l : Tendsto (fun j => (E j).β / totalWeight (E j)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1)
    {k : ℝ} (hk : sInf (q_w m.val w.val v b '' Ioi 0) < k) :
    ∀ᶠ i in atTop, ∀ R ∈ families (E i), 0 < sInf (R univ) / totalWeight (E i) ∧
      sInf (R univ) / totalWeight (E i) < k := by
  obtain ⟨_,⟨r,hr,rfl⟩,a⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image _) hk
  obtain ⟨u,p,d,z⟩ := test_limit C o h g t l hv hr
  filter_upwards [d.eventually_const_lt p.1,z.eventually_lt_const a] with i di qi
  intro R hR
  obtain ⟨px,le,_⟩ := price_limits hR
  have pt : 0 < totalWeight (E i) := g i
  exact ⟨div_pos px pt,(div_le_div_of_nonneg_right (le.trans (csInf_le (bdd_ratios _ _)
    ⟨_,_,u i,di,mem_univ _,rfl⟩)) pt.le).trans_lt qi⟩

/-! All notation below expands to integrals and the bare variational data. -/
set_option quotPrecheck false

local notation "𝑼[" d "," f "," g "]" =>
  (AEMeasurable f volume ∧ AEMeasurable g volume ∧
    eLpNorm f (ENNReal.ofReal (BareExponents.p d)) volume = 1 ∧
    eLpNorm g (ENNReal.ofReal (BareExponents.q d)) volume = 1)
local notation "𝑴[" p "," z "]" => (‖z‖ ^ (p/2-1) • z)
local notation "𝑫[" d "," f "," g "," K "," P "]" =>
  (sInf {a : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : K),
    IsBareExtremal d F G ∧ P u ∧ P v ∧ a =
      (∫ x, ‖𝑴[BareExponents.p d, f x] - 𝑴[BareExponents.p d, u * (F x : K)]‖^2) +
      (∫ y, ‖𝑴[BareExponents.q d, g y] - 𝑴[BareExponents.q d, v * (G y : K)]‖^2)})
local notation "𝑹[" d "]" =>
  (fun S : Set ℝ => {a : ℝ | ∃ f g : EuclideanSpace ℝ (Fin _) → ℝ,
    (AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ g x) ∧
      eLpNorm f (ENNReal.ofReal (BareExponents.p d)) volume = 1 ∧
      eLpNorm g (ENNReal.ofReal (BareExponents.q d)) volume = 1) ∧
      0 < bareMazurDistSq d f g ∧ bareMazurDistSq d f g ∈ S ∧
      a = bianchiEgnellDeficit d f g / bareMazurDistSq d f g})
local notation "𝑺[" d "]" =>
  (fun S : Set ℝ => {a : ℝ | ∃ f g : EuclideanSpace ℝ (Fin _) → ℝ, 𝑼[d,f,g] ∧
    let D := 𝑫[d,f,g,ℝ,(fun s => s ∈ ({-1,1} : Set ℝ))]
    0 < D ∧ D ∈ S ∧ a = bianchiEgnellDeficit d f g / D})
local notation "𝑪[" d "]" =>
  (fun S : Set ℝ => {a : ℝ | ∃ f g : EuclideanSpace ℝ (Fin _) → ℂ, 𝑼[d,f,g] ∧
    let D := 𝑫[d,f,g,ℂ,(fun s => ‖s‖ = 1)]
    let L := 1 - ‖∫ z : EuclideanSpace ℝ (Fin _) × EuclideanSpace ℝ (Fin _),
      f z.1 * (swKernel _ (BareExponents.α d) (BareExponents.β d) (BareExponents.γ d)
        z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ / (sharpSWConstant d).toReal
    0 < D ∧ D ∈ S ∧ a = L / D})
local notation "𝑲[" d "]" => ({𝑹[d],𝑺[d],𝑪[d]} : Set (Set ℝ → Set ℝ))

/-- Punctured neighborhoods are nonempty in every class. Both infima
are finite and the local liminf is an ordinary right limit. -/
theorem bare_theorem_5_constants {n : ℕ} (e : BareExponents n) :
    ∀ R ∈ 𝑲[e],
    let c := fun r : ℝ => sInf (R (Iic (r^2)))
    let L := liminf c (𝓝[>] 0)
    (∀ r > 0, (R (Iic (r^2))).Nonempty) ∧
    0 < sInf (R univ) ∧ sInf (R univ) ≤ L ∧ L ≤ 4 ∧ Tendsto c (𝓝[>] 0) (𝓝 L) := by
  intro R h c L
  change _ ∧ _ ∧ _ ≤ liminf (near R) (𝓝[>] 0) ∧ liminf (near R) (𝓝[>] 0) ≤ _ ∧
    Tendsto (near R) _ (𝓝 (liminf (near R) (𝓝[>] 0)))
  obtain ⟨_,_,a⟩ := price_bounds e h
  obtain ⟨p,_,l,u,t,q⟩ := price_limits (e := e) h
  rw [q]
  exact ⟨fun r hr => (near_nonempty e hr).mono (a _).1,p,l,
    u.trans (SmallWeightAndStrip.constants_bounds e).2.2,t⟩

/-! ## Strict positivity of the infimum, uniformly over the splitting ratio

Reflect the logarithm as well as the density. Its product with the
density difference dominates the squared difference of square roots
by the spatial log derivative bound. A pair with just one slot
translated controls the translation costs in both slots.
-/

open UnweightedCentering (CenteredSolution)
open private mean_drift from HlsLean.Foundations.SmallWeightAndStrip

private theorem density_potential (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ (S : CenteredSolution e.toGlobal) (a : ℝ), 0 < a ∧
      ∀ x, S.U x = a * (m.val x ^ (1/e.p)) ^ (e.p-1) := by
  have hg := extremal_of_value C.opt
  have hz := (Unconditional.extremal_to_solves_unconditional _ hg).1
  obtain ⟨z,S,h,_,c,_⟩ := CenteredSolution.ofUnweighted e.toGlobal o.1 o.2 hz
  let a := (value e m w ^ (-(n:ℝ)/(e.α-e.β-e.γ))) ^ (1/(e.P+1))
  have pa : 0 < a := rpow_pos_of_pos
    (rpow_pos_of_pos (C.opt.symm ▸ sharpConst_pos _) _) _
  let f := fun x => (m.val x ^ (1/e.p)) ^ (e.p-1)
  have d : MovingPlanes.RadialStrict f := by
    refine ⟨fun x y h => by unfold f; rw [C.rm.1 h],fun x y hx hy => ?_⟩
    exact rpow_lt_rpow (rpow_nonneg (C.pm _).le _) (rpow_lt_rpow (C.pm y).le
      (C.rm.2 x y hx hy) (one_div_pos.mpr e.p_pos)) (sub_pos.mpr e.hp)
  change (fun x => a * f (x+z)) =ᵐ[volume] S.U at h
  have eq : (fun x => a * f (x+z)) = S.U := by
    apply Measure.eq_of_ae_eq h _ c
    have cm := C.cm
    have hp := sub_pos.mpr e.hp
    have hp₀ := e.p_pos
    unfold f
    fun_prop (disch := positivity)
  have i : RadialAntitonePos S.U := antitone_density
    (fun x => by rw [← eq]; exact mul_pos pa (rpow_pos_of_pos (rpow_pos_of_pos (C.pm _) _) _))
    S.physU.2.1
  have l : -z = 0 := by
    apply center_fixed e.hn d i zero_lt_one pa
    simp only [one_smul,sub_neg_eq_add]
    exact h.symm
  rw [neg_eq_zero] at l
  subst z
  exact ⟨S,a,pa,fun x => by simpa only [add_zero] using (congrFun eq x).symm⟩

private theorem logarithmic_bound (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ K > 0, ∀ x y, x ≠ 0 → y ≠ 0 →
      |log (m.val x) - log (m.val y)| ≤ K * |log ‖y‖ - log ‖x‖| := by
  obtain ⟨S,a,pa,f⟩ := density_potential C o
  obtain ⟨L,p,h⟩ := S.logBound.1
  let F := fun t => log (S.uLog t)
  have d (t : ℝ) : HasDerivAt F (deriv S.uLog t / S.uLog t) t :=
    ((S.uLog_contDiff.differentiable one_ne_zero t).hasDerivAt).log (S.uLog_pos t).ne'
  have bound (x y : ℝ) : |F x - F y| ≤ L * |x-y| := by
    have b (t) : ‖deriv F t‖ ≤ L := by
      rw [(d t).deriv,Real.norm_eq_abs,abs_div,abs_of_pos (S.uLog_pos t),
        div_le_iff₀ (S.uLog_pos t)]
      exact h t
    exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (d t).differentiableAt) (fun t _ => b t) (mem_univ y) (mem_univ x)
  let c := (e.p-1)*(1/e.p)
  have pc : 0 < c := mul_pos (sub_pos.mpr e.hp) (one_div_pos.mpr e.p_pos)
  have eq (x : Space n) (hx : x ≠ 0) :
      F (log ‖x‖) = e.a * log ‖x‖ + (log a + c * log (m.val x)) := by
    have pos := norm_pos_iff.mpr hx
    have u : S.U (‖x‖ • S.pole) = S.U x :=
      S.physU.2.1.1 (by simp [norm_smul,S.pole_norm])
    unfold F CenteredSolution.uLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [exp_log pos,u,log_mul (exp_pos _).ne' (S.regU.pos _ hx).ne',log_exp,f,
      log_mul pa.ne' (rpow_pos_of_pos (rpow_pos_of_pos (C.pm _) _) _).ne',
      log_rpow (rpow_pos_of_pos (C.pm _) _),log_rpow (C.pm _),BareExponents.toGlobal_a]
    unfold c
    ring
  have pa' : 0 < e.a := by linarith [e.A_pos,e.hβ]
  refine ⟨(L+e.a)/c,by positivity,fun x y hx hy => ?_⟩
  have j := bound (log ‖x‖) (log ‖y‖)
  rw [eq x hx,eq y hy] at j
  rw [div_mul_eq_mul_div,le_div_iff₀ pc,mul_comm,← abs_of_pos pc,← abs_mul,
    abs_sub_comm (log ‖y‖)]
  have i := abs_le.mp j
  have r := mul_le_mul_of_nonneg_left (le_abs_self (log ‖x‖-log ‖y‖)) pa'.le
  have s := mul_le_mul_of_nonneg_left (neg_le_abs (log ‖x‖-log ‖y‖)) pa'.le
  apply abs_le.mpr
  constructor <;> linarith only [i.1,i.2,r,s]

private theorem entropy_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b)^2 ≤ (a-b)*(log a-log b) := by
  have one {x y : ℝ} (p : 0 < x) (q : 0 < y) :
      2*(x-√x*√y) ≤ x*(log x-log y) := by
    have i := sqrt_pos.mpr p
    have j := sqrt_pos.mpr q
    have u := log_le_sub_one_of_pos (div_pos j i)
    rw [log_div j.ne' i.ne',log_sqrt p.le,log_sqrt q.le] at u
    have t := mul_le_mul_of_nonneg_left u p.le
    rw [mul_sub x _ 1,show x*(√y/√x) = √x*√y by
      rw [← mul_div_assoc,div_eq_iff i.ne']; nlinarith [congrArg (· * √y) (sq_sqrt p.le)]] at t
    linarith
  nlinarith [one ha hb,one hb ha,sq_sqrt ha.le,sq_sqrt hb.le,sq_nonneg (√a-√b)]

private theorem pin_int (C : Center e m w) (o : IsUnweightedSymmetric e) (z : Space n) :
    Integrable (fun x => m.val x * log (‖x+z‖ / ‖x‖)) := by
  have q (y : Space n) : Integrable (fun x => (shifted m y).val x * drift (shifted m y) x) := by
    obtain ⟨A,p,h⟩ := drift_upper e C.cm C.pm C.rm y
    exact (mean_drift o (fun x => C.pm (x+y)) (fun x => C.pw (x+y))
      (translated_optimum o m w C.opt y) p h).2.1
  have i := q 0
  rw [shift_zero] at i
  have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
  apply (((q (-z)).comp_add_right z).sub i).congr
  filter_upwards [volume.ae_ne (0 : Space n),volume.ae_ne (-z)] with x hx hy
  have l : x+z ≠ 0 := mt eq_neg_of_add_eq_zero_left hy
  simp only [Pi.sub_apply,drift,shifted,add_neg_cancel_right,
    log_div (norm_ne_zero_iff.mpr l) (norm_ne_zero_iff.mpr hx)]
  ring

private theorem reflection_estimate (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ K > 0, ∀ (v : Space n) (h : ℝ),
      transAt m.val v h 1 ≤ K * pin m.val v h := by
  obtain ⟨K,p,b⟩ := logarithmic_bound C o
  have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
  refine ⟨2*K,by positivity,fun v h => ?_⟩
  let z := h • v
  let f := fun x => m.val x * log (‖x+z‖ / ‖x‖)
  have i : Integrable f := pin_int C o z
  let d := fun x => (√(m.val x) - √(m.val (x+z)))^2
  have hd : Integrable d := by
    have u := m.int.comp_add_right z
    apply (m.int.add u).mono'
    · exact ((continuous_sqrt.comp_aestronglyMeasurable m.int.aestronglyMeasurable).sub
        (continuous_sqrt.comp_aestronglyMeasurable u.aestronglyMeasurable)).pow 2
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ d x from sq_nonneg _)]
    change d x ≤ m.val x + m.val (x+z)
    unfold d
    nlinarith [sq_sqrt (C.pm x).le,sq_sqrt (C.pm (x+z)).le,
      mul_nonneg (sqrt_nonneg (m.val x)) (sqrt_nonneg (m.val (x+z)))]
  have j : (∫ x, d x) ≤ ∫ x, K*(f x+f (-z-x)) := by
    apply integral_mono_ae hd ((i.add (i.comp_sub_left (-z))).const_mul K)
    filter_upwards [volume.ae_ne (0 : Space n),volume.ae_ne (-z)] with x hx hy
    have u : x+z ≠ 0 := mt eq_neg_of_add_eq_zero_left hy
    have a := b x (x+z) hx u
    have k : m.val (-z-x) = m.val (x+z) :=
      C.rm.1 (by rw [show -z-x = -(x+z) by abel,norm_neg])
    change d x ≤ K*(f x+f (-z-x))
    simp only [f,k,show -z-x+z = -x by abel,norm_neg,
      show ‖-z-x‖ = ‖x+z‖ by rw [show -z-x = -(x+z) by abel,norm_neg]]
    rw [← inv_div ‖x+z‖ ‖x‖,Real.log_inv,mul_neg,← sub_eq_add_neg,← sub_mul,
      log_div (norm_ne_zero_iff.mpr u) (norm_ne_zero_iff.mpr hx)]
    apply (entropy_sqrt (C.pm x) (C.pm (x+z))).trans
    have q := le_abs_self ((m.val x-m.val (x+z))*(log (m.val x)-log (m.val (x+z))))
    rw [abs_mul] at q
    replace q := q.trans (mul_le_mul_of_nonneg_left a (abs_nonneg _))
    rw [mul_left_comm,← abs_mul] at q
    have nn : 0 ≤ (m.val x-m.val (x+z))*(log ‖x+z‖-log ‖x‖) := by
      rcases le_total ‖x‖ ‖x+z‖ with l|l
      · exact mul_nonneg (sub_nonneg.mpr ((antitone_density C.pm C.rm).2 _ _ hx l))
          (sub_nonneg.mpr (log_le_log (norm_pos_iff.mpr hx) l))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ((antitone_density C.pm C.rm).2 _ _ u l))
          (sub_nonpos.mpr (log_le_log (norm_pos_iff.mpr u) l))
    rwa [abs_of_nonneg nn] at q
  rw [integral_const_mul,integral_add i (i.comp_sub_left (-z)),integral_sub_left_eq_self f] at j
  have a : transAt m.val v h 1 = ∫ x, d x := by
    unfold transAt
    rw [← integral_add_right_eq_self
      (fun x => (√(m.val (x-h • v))-√(dilation m.val 1 x))^2) z]
    simp only [dilation,one_pow,inv_one,one_smul,one_mul,d,z,add_sub_cancel_right]
  rw [a]
  exact j.trans_eq (by change K*((∫ x, f x)+(∫ x, f x)) = 2*K*∫ x, f x; ring)

private theorem swap_center (C : Center e m w) : Center e.swap w m := by
  have g := SmallWeightAndStrip.swap_extremal (e := e)
    ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt))
  exact ⟨C.cw,C.cm,C.pw,C.pm,C.rw,C.rm,SmoothDependence.optimizer_value
    ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp g)⟩

private theorem one_pin (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ a > 0, ∀ (v : Space n) (h : ℝ),
      a*(transAt m.val v h 1 + transAt w.val v h 1) ≤ pin m.val v h := by
  obtain ⟨K,p,b⟩ := reflection_estimate C o
  have q := Foundations.StabilityFull.kappa_pos e.hq
  let k := Stability.kappa e.q
  have q' : 0 < k := q
  refine ⟨k/((1+k)*K),by positivity,fun v h => ?_⟩
  let X := inputs e.toGlobal m w
  let Y := test e m w v h
  have x : e.toGlobal.extremal X := extremal_of_value C.opt
  have y : e.toGlobal.extremal Y := extremal_of_value
    (e := e) (translated_optimum o m w C.opt (-(h • v)))
  have i := (SmoothDependence.first_slot x (unit_slots y.1).1 (y.2.1.mono fun _ h => h.1)).2
  have j := (SmoothDependence.second_slot y (unit_slots x.1).2 (x.2.1.mono fun _ h => h.2)).1
  have l : k * mazurDistSq volume e.q Y.2 X.2 ≤ mazurDistSq volume e.p Y.1 X.1 := by
    rw [show mazurDistSq volume e.q Y.2 X.2 = mazurDistSq volume e.q X.2 Y.2 by
      apply integral_congr_ae; filter_upwards with y; rw [norm_sub_rev]]
    exact j.trans i
  have ex := trans_slot e.p_pos C.pm v h zero_lt_one
  have ey := trans_slot e.q_pos C.pw v h zero_lt_one
  simp only [one_rpow,one_mul,one_smul,inv_one] at ex ey
  change mazurDistSq volume e.p Y.1 X.1 = _ at ex
  change mazurDistSq volume e.q Y.2 X.2 = _ at ey
  rw [ex,ey] at l
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [l,mul_le_mul_of_nonneg_left (b v h) (show 0 ≤ 1+k by positivity)]

private theorem inf_pos (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ a > 0, ∀ v : Space n, ‖v‖ = 1 → ∀ b ∈ Icc (0:ℝ) 1,
      a ≤ sInf (q_w m.val w.val v b '' Ioi 0) := by
  obtain ⟨A,p,j⟩ := one_pin C o
  obtain ⟨B,q,k⟩ := one_pin (swap_center C) ⟨o.2,o.1⟩
  refine ⟨min A B,lt_min p q,fun v hv b hb => le_csInf (nonempty_Ioi.image _) ?_⟩
  rintro _ ⟨h,hh,rfl⟩
  have t := cost_bounds C.cm C.pm C.pw C.rm C.rw v h
    (by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (le_of_lt hh)]; exact hh)
  have d : transCost m.val w.val v h ≤ transAt m.val v h 1 + transAt w.val v h 1 := by
    refine csInf_le ?_ ⟨1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨r,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have i := (mul_le_mul (min_le_left A B) d t.1.le p.le).trans (j v h)
  have y := k v h
  rw [add_comm] at y
  have l := (mul_le_mul (min_le_right A B) d t.1.le q.le).trans y
  apply (le_div_iff₀ t.1).mpr
  linarith only [mul_le_mul_of_nonneg_left i hb.1,mul_le_mul_of_nonneg_left l
    (sub_nonneg.mpr hb.2)]

local notation "𝑸[" n "," m "," w "," v "," b "]" =>
  (fun h : ℝ =>
    let L := fun f : EuclideanSpace ℝ (Fin n) → ℝ => ∫ x, f x * log (‖x+h • v‖ / ‖x‖)
    let A := fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) =>
      ∫ x, (√(f (x-h • v)) - √((a^n)⁻¹ *
        f (a⁻¹ • x)))^2
    (b*L m + (1-b)*L w)/sInf ((fun a => A m a + A w a) '' Ioi 0))
local notation "𝑩[" e "," E "]" =>
  (∀ i : ℕ, BareExponents.α (E i) = BareExponents.α e ∧
    BareExponents.a (E i) = BareExponents.a e + BareExponents.β (E i) ∧
    BareExponents.b (E i) = BareExponents.b e + BareExponents.γ (E i))

/-- Arbitrary unweighted base, including the two one-weight paths.
The strict lower bound on the reduced infimum is uniform in the split.
The upper bound holds simultaneously for all three physical infima. -/
theorem bare_theorem_5_global_upper {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∃ a > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ∀ b ∈ Icc (0:ℝ) 1, let G := sInf (𝑸[n,m,w,v,b] '' Ioi 0)
      a ≤ G ∧ ∀ E : ℕ → BareExponents n, 𝑩[e,E] → (∀ i, IsWeighted (E i)) →
      let t := fun i => (E i).β + (E i).γ
      Tendsto t atTop (𝓝 0) → Tendsto (fun i => (E i).β / t i) atTop (𝓝 b) →
      ∀ k > G, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i],
        0 < sInf (R univ) / t i ∧ sInf (R univ) / t i < k := by
  obtain ⟨m,w,C⟩ := center_exists o
  obtain ⟨a,p,j⟩ := inf_pos C o
  exact ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    m.mass,w.mass,a,p,fun v hv b hb => ⟨j v hv b hb,fun E h g t l k hk =>
      upper C o (E := E) h g t l hv hk⟩⟩

/-! ## A bound at the origin for the directional score

In the odd integral equation we spend a fraction η of the order of
the Riesz kernel. The new singularity is still locally integrable.
This yields O(r^η) on the unit ball, including dimension one.
-/

open OddReflection (score difference riesz σ conditional applyK half_measurable)
open private integral_ball_rpow from HlsLean.Foundations.UnweightedCentering
open Metric (ball)
local notation "𝓗" => OddReflection.half

private theorem power_diff {a b r l η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hl : 0 < l) (hη : 0 < η) (hη' : η ≤ 1) (h : b ≤ a + 2*r) :
    a^(-l) - b^(-l) ≤ (1+2*l)*r^η * a^(-l-η) := by
  have p := rpow_pos_of_pos ha (-l)
  have e : (1+2*l)*r^η * a^(-l-η) = a^(-l)*((1+2*l)*(r/a)^η) := by
    rw [rpow_sub ha,div_rpow hr.le ha.le]
    ring
  rw [e]
  rcases le_total a r with t|t
  · apply (sub_le_self _ (rpow_nonneg hb.le _)).trans
    exact le_mul_of_one_le_right p.le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow ((one_le_div ha).mpr t) hη.le))
  have j := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have q : b/a - 1 ≤ 2*(r/a) := by
    rw [sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
    linarith
  have k := Real.add_one_le_exp (-l * log (b/a))
  rw [mul_comm (-l),← rpow_def_of_pos (div_pos hb ha),div_rpow hb.le ha.le] at k
  have m := (le_div_iff₀ p).mp k
  have z := self_le_rpow_of_le_one (div_pos hr ha).le ((div_le_one ha).mpr t) hη'
  have w := mul_le_mul_of_nonneg_left (j.trans q) hl.le
  have u : log (b/a)*l ≤ (1+2*l)*(r/a)^η := by
    nlinarith only [w,mul_le_mul_of_nonneg_left z hl.le,rpow_nonneg (div_pos hr ha).le η]
  linarith only [m,mul_le_mul_of_nonneg_left u p.le]

private theorem kernel_diff {l η : ℝ} (hl : 0 < l) (p : 0 < η) (q : η ≤ 1)
    {v x y : Space n} (hx : x ∈ 𝓗 v) (hy : y ∈ 𝓗 v) (h : x ≠ y) :
    difference l v x y ≤ (1+2*l)*‖x‖^η * ‖x-y‖^(-l-η) := by
  have j := OddReflection.closer hx hy
  have u := norm_sub_pos_iff.mpr h
  have w : x ≠ 0 := by intro e; simp [OddReflection.half,e] at hx
  apply power_diff u (u.trans j) (norm_pos_iff.mpr w) hl p q
  have b := norm_sub_le x (σ v y)
  rw [(σ v).norm_map] at b
  linarith [norm_sub_norm_le y x,norm_sub_rev y x]

private theorem half_row {d : Exponents n} (S : CenteredSolution d)
    (hβ : d.β = 0) (hγ : d.γ = 0)
    {v x : Space n} (hx : x ∈ 𝓗 v) :
    let g := fun y => difference S.l v x y * S.V y ^ d.Q * score S.V v y
    IntegrableOn g (𝓗 v) ∧ score S.U v x = (d.Q / S.U x) * ∫ y in 𝓗 v, g y := by
  intro g
  have hx₀ : x ≠ 0 := by intro h; simp [OddReflection.half,h] at hx
  have id := S.score_identity_left hx
  let K := conditional S.l d.β d.γ S.mass S.U S.V v
  let a := fun y => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (d.Q + 1)
  have hd : Measurable a := measurable_const.mul (S.regV.meas.enorm.pow_const _)
  have hp := S.ids.Q_pos
  have ht : ∀ᵐ y ∂volume.restrict (𝓗 v), a y < ∞ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) enorm_ne_top)
  have eq : S.probV.restrict (𝓗 v) = (volume.restrict (𝓗 v)).withDensity a := by
    rw [S.probV_eq_withDensity,restrict_withDensity (half_measurable v)]
  have pt (y) (hy : y ∈ 𝓗 v) :
      (a y).toReal • (K x y * score S.V v y) = (S.U x)⁻¹ * g y := by
    have hy₀ : y ≠ 0 := by intro h; simp [OddReflection.half,h] at hy
    have py := S.regV.pos y hy₀
    have px := S.regU.pos x hx₀
    have b : (a y).toReal = S.mass⁻¹ * S.V y ^ (d.Q+1) := by
      unfold a
      rw [ENNReal.toReal_mul,ENNReal.toReal_inv,
        ENNReal.toReal_ofReal S.mass_pos.le,← ENNReal.toReal_rpow,
        Real.enorm_eq_ofReal py.le,ENNReal.toReal_ofReal py.le]
    rw [smul_eq_mul,b]
    unfold K conditional g
    rw [hβ,hγ,rpow_zero,rpow_zero,mul_one,mul_one,rpow_add_one py.ne']
    field_simp [S.mass_pos.ne',px.ne',py.ne']
  constructor
  · have i := id.2.2.2.1
    rw [eq,integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable ht] at i
    refine (i.const_mul (S.U x)).congr ?_
    filter_upwards [ae_restrict_mem (half_measurable v)] with y hy
    rw [pt y hy,← mul_assoc,mul_inv_cancel₀ (S.regU.pos x hx₀).ne',one_mul]
  · have j : applyK (S.probV.restrict (𝓗 v)) K (score S.V v) x = (S.U x)⁻¹ * ∫ y in 𝓗 v, g y := by
      rw [applyK,eq,integral_withDensity_eq_integral_toReal_smul hd ht,← integral_const_mul]
      exact setIntegral_congr_fun (half_measurable v) pt
    rw [id.2.2.2.2.2,j,hβ,hγ,zero_mul,zero_mul,zero_add,add_zero]
    ring

private theorem score_origin {d : Exponents n} (S : CenteredSolution d)
    (hβ : d.β = 0) (hγ : d.γ = 0) {η : ℝ}
    (p : 0 < η) (q : η ≤ 1) (u : η < d.α) :
    ∃ K > 0, ∀ r > 0, score S.U S.pole (r • S.pole) ≤ K * r ^ η := by
  have := S.neZero
  obtain ⟨M,pm,_,m⟩ := S.unweighted_bdd hβ hγ
  obtain ⟨L,pl,b⟩ := S.score_bdd hβ hγ
  have hl := S.l_pos
  have pq := S.ids.Q_pos
  let J := (ball (0 : Space n) 1).indicator (fun y => ‖y‖ ^ (-S.l-η))
  have ij : Integrable J := (integral_ball_rpow (n := n) (p := -S.l-η)
    (by unfold CenteredSolution.l; linarith) zero_lt_one).1.integrable_indicator
      measurableSet_ball
  have pj (x) : 0 ≤ J x := indicator_nonneg (fun y _ => rpow_nonneg (norm_nonneg _) _) _
  let T := ∫ z, J z
  have pt : 0 ≤ T := integral_nonneg pj
  let A := (1+2*S.l)*L
  have pa : 0 < A := by unfold A; positivity
  have pU := S.regU.pos S.pole (norm_ne_zero_iff.mp (by rw [S.pole_norm]; exact one_ne_zero))
  let H := d.Q * A * (1 + M ^ d.Q * T / S.U S.pole)
  have ph : 0 < H := by unfold H; positivity
  refine ⟨max H L,lt_max_of_lt_left ph,fun r hr => ?_⟩
  let x := r • S.pole
  have hx : x ∈ 𝓗 S.pole := by
    change 0 < ⟪S.pole,r • S.pole⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,S.pole_norm,one_pow,mul_one]
    exact hr
  have normx : ‖x‖ = r := by simp [x,norm_smul,S.pole_norm,abs_of_pos hr]
  have nx : x ≠ 0 := norm_pos_iff.mp (by rw [normx]; exact hr)
  have px := S.regU.pos x nx
  rcases le_or_gt r 1 with hr'|hr'
  · have le : S.U S.pole ≤ S.U x := by
      rcases hr'.eq_or_lt with h|h
      · exact (S.physU.2.1.1 (normx.trans (h.trans S.pole_norm.symm))).ge
      exact (S.physU.2.1.2 x S.pole nx (by rwa [normx,S.pole_norm])).le
    let F := fun y => riesz S.l x y * S.V y ^ d.Q
    have row : (∫ y, F y) = S.U x := by
      rw [S.rowU _ nx,hβ,hγ,neg_zero,rpow_zero,one_mul]
      simp only [F,CenteredSolution.l,MovingPlanes.X,MovingPlanes.source,neg_zero,rpow_zero,one_mul]
    have iF := Integrable.of_integral_ne_zero (ne_of_eq_of_ne row px.ne')
    let B := fun y => A*r^η * (F y + M^d.Q * J (x-y))
    have iB : Integrable B := (iF.add ((ij.comp_sub_left x).const_mul _)).const_mul _
    have nn : ∀ᵐ y, 0 ≤ B y := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      have h := S.regV.pos y hy
      have j := pj (x-y)
      unfold B F riesz
      positivity
    obtain ⟨i,h⟩ := half_row S hβ hγ hx
    have g : (∫ y in 𝓗 S.pole, difference S.l S.pole x y * S.V y ^ d.Q * score S.V S.pole y)
        ≤ ∫ y, B y := by
      refine le_trans (integral_mono_ae i iB.integrableOn ?_) (setIntegral_le_integral iB nn)
      filter_upwards [ae_restrict_mem (half_measurable S.pole),
        ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
      have ny : y ≠ 0 := by intro t; simp [OddReflection.half,t] at hy
      have py := S.regV.pos y ny
      have l := kernel_diff hl p q hx hy (Ne.symm hyx)
      rw [normx] at l
      have z := (le_abs_self _).trans (b S.pole y ny).2
      rw [S.pole_norm,mul_one] at z
      have w := mul_le_mul (mul_le_mul_of_nonneg_right l (rpow_nonneg py.le d.Q)) z
        (S.score_identity_right hy).1.le (by positivity)
      refine w.trans ?_
      have a : ‖x-y‖^(-S.l-η) * S.V y ^ d.Q ≤ F y + M^d.Q * J (x-y) := by
        by_cases hy' : ‖x-y‖ < 1
        · unfold J
          rw [indicator_of_mem (mem_ball_zero_iff.mpr hy')]
          refine le_add_of_nonneg_of_le (mul_nonneg (rpow_nonneg (norm_nonneg _) _)
            (rpow_nonneg py.le _)) ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow py.le (m y ny) pq.le) (by positivity)
        apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (pj _))
        exact mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le (le_of_not_gt hy') (by linarith)) (rpow_nonneg py.le _)
      unfold B A
      linarith only [mul_le_mul_of_nonneg_left a
        (show 0 ≤ (1+2*S.l)*L*r^η by positivity)]
    have eq : (∫ y, B y) = A*r^η * (S.U x + M^d.Q * T) := by
      unfold B
      rw [integral_const_mul,integral_add iF ((ij.comp_sub_left x).const_mul _),
        integral_const_mul,integral_sub_left_eq_self J,row]
    rw [eq] at g
    rw [h]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left H L) (rpow_nonneg hr.le η))
    apply (mul_le_mul_of_nonneg_left g (div_pos pq px).le).trans
    have z := div_le_div_of_nonneg_left (mul_nonneg (rpow_nonneg pm.le d.Q) pt) pU le
    unfold H
    calc
      _ = d.Q * A * (1 + M ^ d.Q * T / S.U x) * r^η := by field_simp
      _ ≤ _ := by gcongr
  · have z := (le_abs_self _).trans (b S.pole x nx).1
    rw [S.pole_norm,mul_one] at z
    exact z.trans ((le_max_right H L).trans
      (le_mul_of_one_le_right (le_max_of_le_right pl.le) (one_le_rpow hr'.le p.le)))

private def radialLog (m : Density n) (v : Space n) (r : ℝ) := log (m.val (r • v))

private theorem radial_score (C : Center e m w) (o : IsUnweightedSymmetric e)
    {η : ℝ} (p : 0 < η) (q : η ≤ 1) (u : η < e.α) :
    ∃ (v : Space n) (K : ℝ), ‖v‖ = 1 ∧ 0 < K ∧
      ∀ r > 0, ∃ A > 0, A ≤ K ∧ A ≤ K*r^η ∧ HasDerivAt (radialLog m v) (-A) r := by
  obtain ⟨S,a,pa,f⟩ := density_potential C o
  obtain ⟨M,pm,g⟩ := S.score_bdd o.1 o.2
  obtain ⟨L,pl,h⟩ := score_origin S o.1 o.2 p q u
  let c := (e.p-1)*(1/e.p)
  have pc : 0 < c := mul_pos (sub_pos.mpr e.hp) (one_div_pos.mpr e.p_pos)
  refine ⟨S.pole,max M L / c,S.pole_norm,div_pos (lt_max_of_lt_left pm) pc,fun r hr => ?_⟩
  let x := r • S.pole
  have hx : x ∈ 𝓗 S.pole := by
    change 0 < ⟪S.pole,r • S.pole⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,S.pole_norm,one_pow,mul_one]
    exact hr
  have nx : x ≠ 0 := by intro t; simp [OddReflection.half,t] at hx
  have hh := (S.score_identity_left hx).1
  refine ⟨score S.U S.pole x / c,div_pos hh pc,?_,?_,?_⟩
  · have l := (g S.pole x nx).1
    rw [S.pole_norm,mul_one] at l
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (l.trans (le_max_left M L))) pc.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((h r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right M L) (rpow_nonneg hr.le _))) pc.le
  let F := fun s : ℝ => S.U (s • S.pole)
  have d : DifferentiableAt ℝ F r :=
    (TwoSlot.Physical.diffU S nx).comp r ((hasDerivAt_id' r).smul_const S.pole).differentiableAt
  have k : HasDerivAt (fun s : ℝ => S.U (x+s • S.pole)) (deriv F r) 0 := by
    have z : HasDerivAt F (deriv F r) (r+0) := by rw [add_zero]; exact d.hasDerivAt
    simpa only [Function.comp_def,F,x,add_smul,mul_one] using
      z.comp (0 : ℝ) ((hasDerivAt_id' 0).const_add r)
  have l : radialLog m S.pole = fun s => (log (F s) - log a)/c := by
    funext s
    unfold F radialLog
    rw [f,log_mul pa.ne' (rpow_pos_of_pos (rpow_pos_of_pos (C.pm _) _) _).ne',
      log_rpow (rpow_pos_of_pos (C.pm _) _),log_rpow (C.pm _),eq_div_iff pc.ne']
    unfold c
    ring
  rw [l,score,k.deriv]
  rw [← neg_div,← neg_div,neg_neg]
  exact ((d.hasDerivAt.log (S.regU.pos x nx).ne').sub_const (log a)).div_const c

private theorem radial_log_eq (C : Center e m w) {v : Space n} (hv : ‖v‖ = 1)
    (x : Space n) : radialLog m v ‖x‖ = log (m.val x) := by
  unfold radialLog
  rw [C.rm.1 (x := ‖x‖ • v) (y := x) (by simp [norm_smul,hv])]

private theorem radial_differentiation (C : Center e m w) {v : Space n} (hv : ‖v‖ = 1)
    {x : Space n} (hx : x ≠ 0) {A : ℝ} (ha : HasDerivAt (radialLog m v) (-A) ‖x‖)
    (u : Space n) :
    HasDerivAt (fun t : ℝ => m.val (x + t • u)) (m.val x * (-A / ‖x‖ * ⟪u,x⟫)) 0 := by
  have d := (OddReflection.radial_deriv hx ha u).exp
  simpa only [radial_log_eq C hv,exp_log (C.pm _),zero_smul,add_zero] using d

/-! ## Translation differences and the logarithmic integral

We integrate the half of each difference where the initial density
is larger. Reflection exchanges the two halves. For differentiation
the second copy is reflected around zero, keeping the majorant fixed.
-/

private theorem log_growth {x y η : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (p : 0 < η) (q : η < 1) :
    y^η * (log y - log x) ≤ x^(η-1) * (y-x) / (1-η) := by
  have hy := hx.trans_le hxy
  have hr := div_pos hy hx
  have a := log_le_sub_one_of_pos (rpow_pos_of_pos hr (1-η))
  rw [log_rpow hr] at a
  have h := mul_le_mul_of_nonneg_left a (rpow_nonneg hr.le η)
  rw [mul_sub,← rpow_add hr,add_sub_cancel, rpow_one,mul_one] at h
  have r : (y/x)^η * ((1-η)*log (y/x)) ≤ (y/x)-1 :=
    h.trans (sub_le_sub_left (one_le_rpow ((one_le_div hx).mpr hxy) p.le) _)
  rw [div_rpow hy.le hx.le,log_div hy.ne' hx.ne'] at r
  have k := mul_le_mul_of_nonneg_left r (rpow_nonneg hx.le η)
  rw [← mul_assoc,mul_div_cancel₀ _ (rpow_pos_of_pos hx η).ne'] at k
  rw [le_div_iff₀ (sub_pos.mpr q),rpow_sub hx,rpow_one]
  exact (show y^η*(log y-log x)*(1-η) = y^η*((1-η)*(log y-log x)) by ring).le.trans
    (k.trans_eq (by field_simp))

private theorem small_difference {a c K : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : log a - log c ≤ K) : a-c ≤ a*K := by
  have t := log_le_sub_one_of_pos (div_pos hc ha)
  rw [log_div hc.ne' ha.ne'] at t
  have z := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp t)
  nlinarith only [z,mul_le_mul_of_nonneg_left h ha.le]

private def RegularRay (m : Density n) (u : Space n) (K η : ℝ) :=
  ∀ r > 0, ∃ A > 0, A ≤ K ∧ A ≤ K*r^η ∧ HasDerivAt (radialLog m u) (-A) r

private theorem difference_bound (C : Center e m w)
    {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {K η : ℝ} (p : 0 < η)
    (pk : 0 < K) (d : RegularRay m u K η) {h : ℝ} (ph : 0 < h)
    {x : Space n} (hx : x ≠ 0) (hxy : m.val (x+h • v) < m.val x) :
    let y := x+h • v
    ‖x‖ ≤ ‖y‖ ∧ ‖y‖-‖x‖ ≤ h ∧ m.val x - m.val y ≤ m.val x*(K*h) ∧
      m.val x - m.val y ≤ m.val x*(K*‖y‖^η*h) := by
  let y := x+h • v
  have px := norm_pos_iff.mpr hx
  have py : y ≠ 0 := by
    intro ey
    have i : m.val x ≤ m.val 0 := by
      have lim : Tendsto (fun t : ℝ => m.val (t • x)) (𝓝[>] 0) (𝓝 (m.val 0)) := by
        have c : Continuous (fun t : ℝ => m.val (t • x)) := C.cm.comp (by fun_prop)
        simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
      exact (antitone_density C.pm C.rm).2 _ _ (smul_ne_zero (ne_of_gt ht) hx)
        (by rw [norm_smul,Real.norm_of_nonneg (le_of_lt ht)]; exact mul_le_of_le_one_left (norm_nonneg x) (le_of_lt ht'))
    exact hxy.not_ge (ey.symm ▸ i : m.val x ≤ m.val y)
  have r : ‖x‖ ≤ ‖y‖ :=
    le_of_not_gt fun t => hxy.not_ge ((antitone_density C.pm C.rm).2 _ _ py t.le)
  have b : ‖y‖-‖x‖ ≤ h := by
    have t := norm_add_le x (h • v)
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ph.le] at t
    exact sub_le_iff_le_add.mpr (t.trans_eq (add_comm _ _))
  have g (L : ℝ) (pl : 0 ≤ L)
      (j : ∀ r ∈ Icc ‖x‖ ‖y‖, ‖deriv (radialLog m u) r‖ ≤ L) :
      m.val x - m.val y ≤ m.val x*(L*h) := by
    have t := (convex_Icc ‖x‖ ‖y‖).norm_image_sub_le_of_norm_deriv_le
      (f := radialLog m u) (fun s hs =>
        let ⟨_,_,_,_,a⟩ := d s (px.trans_le hs.1)
        a.differentiableAt) j (right_mem_Icc.mpr r) (left_mem_Icc.mpr r)
    rw [radial_log_eq C hu,radial_log_eq C hu,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_sub_comm ‖x‖,abs_of_nonneg (sub_nonneg.mpr r)] at t
    exact small_difference (C.pm _) (C.pm _) ((le_abs_self _).trans
      (t.trans (mul_le_mul_of_nonneg_left b pl)))
  refine ⟨r,b,g K pk.le ?_,g (K*‖y‖^η) (by positivity) ?_⟩
  · intro s hs
    obtain ⟨A,pa,i,_,l⟩ := d s (px.trans_le hs.1)
    rwa [l.deriv,norm_neg,Real.norm_of_nonneg pa.le]
  · intro s hs
    obtain ⟨A,pa,_,i,l⟩ := d s (px.trans_le hs.1)
    rw [l.deriv,norm_neg,Real.norm_of_nonneg pa.le]
    exact i.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (px.le.trans hs.1) hs.2 p.le) pk.le)

private theorem origin_majorant (C : Center e m w) {η : ℝ} (p : 0 < η) (q : η < 1) :
    Integrable (fun x => m.val x * ‖x‖^(η-1)) := by
  have : NeZero n := ⟨Nat.ne_of_gt e.hn⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast e.hn
  obtain ⟨K,b⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    C.cm.continuousOn
  have i := (integral_ball_rpow (n := n) (p := η-1) (by linarith)
    zero_lt_one).1.integrable_indicator measurableSet_ball
  apply (m.int.add (i.const_mul K)).mono'
  · have := C.cm.measurable
    exact (this.mul (measurable_norm.pow_const _)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (C.pm _).le (rpow_nonneg (norm_nonneg _) _))]
  simp only [Pi.add_apply]
  by_cases hx : x ∈ ball (0 : Space n) 1
  · rw [indicator_of_mem hx]
    have l := b x (Metric.ball_subset_closedBall hx)
    rw [Real.norm_of_nonneg (C.pm _).le] at l
    exact le_add_of_nonneg_of_le (C.pm _).le (mul_le_mul_of_nonneg_right l (by positivity))
  · rw [indicator_of_notMem hx,mul_zero,add_zero]
    exact mul_le_of_le_one_right (C.pm _).le (rpow_le_one_of_one_le_of_nonpos
      (le_of_not_gt (mt mem_ball_zero_iff.mpr hx)) (sub_nonpos.mpr q.le))

private theorem folded_limit (hn : 1 ≤ n) (f : ℝ → Space n → ℝ) (g B : Space n → ℝ)
    (R : ℝ → ℝ) (i : Integrable B)
    (a : ∀ h, Measurable (f h))
    (d : ∀ h > 0, ∀ x ≠ 0, ‖f h x‖ ≤ B x)
    (u : ∀ x ≠ 0, Tendsto (fun h => f h x + f h (-x)) (𝓝[>] 0) (𝓝 (g x)))
    (j : ∀ h > 0, Integrable (f h) → (∫ x, f h x) + (∫ x, f h x) = R h) :
    Integrable g ∧ Tendsto R (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F := fun h x => f h x + f h (-x)
  have m (h) : AEStronglyMeasurable (F h) volume :=
    ((a h).add ((a h).comp measurable_neg)).aestronglyMeasurable
  have l : ∀ᵐ x, Tendsto (fun h => F h x) (𝓝[>] 0) (𝓝 (g x)) :=
    (volume.ae_ne (0 : Space n)).mono u
  have b (h : ℝ) (ph : 0 < h) (x : Space n) (nx : x ≠ 0) :
      ‖F h x‖ ≤ (B + fun z => B (-z)) x :=
    (norm_add_le _ _).trans (add_le_add (d h ph x nx) (d h ph _ (neg_ne_zero.mpr nx)))
  have r : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  constructor
  · exact (i.add i.comp_neg).mono' (aestronglyMeasurable_of_tendsto_ae _ m l)
      ((volume.ae_ne (0 : Space n)).mono fun x hx =>
        le_of_tendsto (u x hx).norm (r.mono fun h ph => b h ph x hx))
  · have t := tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall m) (r.mono fun h ph => (volume.ae_ne (0 : Space n)).mono
        (b h ph)) (i.add i.comp_neg) l
    refine t.congr' (r.mono fun h ph => ?_)
    have k := i.mono' (a h).aestronglyMeasurable ((volume.ae_ne (0 : Space n)).mono (d h ph))
    change (∫ x, f h x + f h (-x)) = R h
    rw [integral_add k k.comp_neg,integral_neg_eq_self]
    exact j h ph k

private theorem max_reflect (a b : ℝ) :
    max a 0*b + max (-a) 0*(-b) = a*b := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

private def densityDerivative (m : Density n) (v x : Space n) :=
  deriv (fun t : ℝ => m.val (x+t • v)) 0

private def rootDerivative (m : Density n) (v x : Space n) :=
  deriv (fun t : ℝ => √(m.val (x+t • v))) 0

private def logDerivative (v x : Space n) := ⟪v,x⟫ / ‖x‖^2

private theorem line_limits (C : Center e m w) {u : Space n} (hu : ‖u‖ = 1)
    {K η : ℝ} (d : RegularRay m u K η) (v : Space n) {x : Space n} (hx : x ≠ 0) :
    Tendsto (fun h : ℝ => (m.val x-m.val (x+h • v))/h) (𝓝[>] 0)
      (𝓝 (-densityDerivative m v x)) ∧
    Tendsto (fun h : ℝ => (√(m.val x)-√(m.val (x+h • v)))/h) (𝓝[>] 0)
      (𝓝 (-rootDerivative m v x)) ∧
    Tendsto (fun h : ℝ => (log ‖x+h • v‖-log ‖x‖)/h) (𝓝[>] 0)
      (𝓝 (logDerivative v x)) := by
  obtain ⟨A,_,_,_,a⟩ := d _ (norm_pos_iff.mpr hx)
  have h := radial_differentiation C hu hx a v
  have k := h.sqrt (by simpa only [zero_smul,add_zero] using (C.pm x).ne')
  have l := OddReflection.radial_deriv hx (hasDerivAt_log (norm_ne_zero_iff.mpr hx)) v
  have z (f : ℝ → ℝ) (j : DifferentiableAt ℝ f 0) :
      Tendsto (fun h => (f 0-f h)/h) (𝓝[>] 0) (𝓝 (-deriv f 0)) := by
    simpa only [zero_add,smul_eq_mul,← div_eq_inv_mul,← neg_div,neg_sub]
      using j.hasDerivAt.tendsto_slope_zero_right.neg
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_smul,add_zero,densityDerivative] using z _ h.differentiableAt
  · simpa only [zero_smul,add_zero,rootDerivative] using z _ k.differentiableAt
  · have w : ‖x‖⁻¹ / ‖x‖ * ⟪v,x⟫ = logDerivative v x := by
      unfold logDerivative
      ring
    simpa only [zero_smul,add_zero,zero_add,smul_eq_mul,← div_eq_inv_mul,w] using
      l.tendsto_slope_zero_right

private theorem line_parity (C : Center e m w) {u : Space n} (hu : ‖u‖ = 1)
    {K η : ℝ} (d : RegularRay m u K η) (v : Space n) {x : Space n} (hx : x ≠ 0) :
    densityDerivative m v (-x) = -densityDerivative m v x ∧
    rootDerivative m v (-x) = -rootDerivative m v x ∧
    logDerivative v (-x) = -logDerivative v x := by
  obtain ⟨A,_,_,_,a⟩ := d _ (norm_pos_iff.mpr hx)
  have h := radial_differentiation C hu hx a v
  have k := radial_differentiation C hu (neg_ne_zero.mpr hx) (A := A) (by rwa [norm_neg]) v
  have t := h.sqrt (by simpa only [zero_smul,add_zero] using (C.pm x).ne')
  have r := k.sqrt (by simpa only [zero_smul,add_zero] using (C.pm (-x)).ne')
  simp only [densityDerivative,rootDerivative,logDerivative,h.deriv,k.deriv,t.deriv,r.deriv,
    zero_smul,add_zero,C.rm.1 (norm_neg x),norm_neg,inner_neg_right,mul_neg,neg_div,and_self]

private theorem reflection_data (C : Center e m w) (x z : Space n) :
    m.val (-z-x) = m.val (x+z) ∧ m.val (-z-x+z) = m.val x ∧
    ‖-z-x+z‖ = ‖x‖ ∧ ‖-z-x‖ = ‖x+z‖ := by
  have i : ‖-z-x+z‖ = ‖x‖ := by rw [show -z-x+z = -x by abel,norm_neg]
  have j : ‖-z-x‖ = ‖x+z‖ := by rw [show -z-x = -(x+z) by abel,norm_neg]
  exact ⟨C.rm.1 j,C.rm.1 i,i,j⟩

private theorem root_limit (C : Center e m w) {u v : Space n} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {K η : ℝ} (p : 0 < η) (pk : 0 < K) (d : RegularRay m u K η) :
    Integrable (fun x => rootDerivative m v x ^ 2) ∧
    Tendsto (fun h => transAt m.val v h 1 / h^2) (𝓝[>] 0)
      (𝓝 (∫ x, rootDerivative m v x ^ 2)) := by
  let a := fun (h : ℝ) x => (√(m.val x)-√(m.val (x+h • v)))/h
  let f := fun h x => max (a h x) 0 * a h x
  refine folded_limit e.hn f _ (fun x => m.val x*K^2) _ (m.int.mul_const _) ?_ ?_ ?_ ?_
  · intro h
    have c := C.cm
    unfold f a
    fun_prop
  · intro h ph x hx
    unfold f
    by_cases t : 0 < a h x
    · have lt := (Real.sqrt_lt_sqrt_iff (C.pm (x+h • v)).le).mp
        (sub_pos.mp ((div_pos_iff_of_pos_right ph).mp t))
      have j := (difference_bound C hu hv p pk d ph hx lt).2.2.1
      have l := Real.sqrt_pos.mpr (C.pm x)
      have b : a h x ≤ √(m.val x)*K := by
        unfold a
        rw [div_le_iff₀ ph]
        apply le_of_mul_le_mul_left _ l
        nlinarith only [j,Real.sq_sqrt (C.pm x).le,Real.sq_sqrt (C.pm (x+h • v)).le,
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt lt.le) (Real.sqrt_nonneg (m.val (x+h • v))),
          congrArg (fun r => r*K*h) (Real.sq_sqrt (C.pm x).le)]
      rw [max_eq_left t.le,← sq,Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ t.le b 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (C.pm x).le])
    · rw [max_eq_right (le_of_not_gt t),zero_mul,norm_zero]
      exact mul_nonneg (C.pm _).le (sq_nonneg _)
  · intro x hx
    have l := (line_limits C hu d v hx).2.1
    have r := (line_limits C hu d v (neg_ne_zero.mpr hx)).2.1
    rw [(line_parity C hu d v hx).2.1] at r
    have t : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    have j := ((l.max t).mul l).add ((r.max t).mul r)
    simpa only [max_reflect,neg_mul_neg,← sq,neg_sq] using j
  · intro h _ i
    conv_lhs => rhs; rw [← integral_sub_left_eq_self (f h) volume (-(h • v))]
    rw [← integral_add i (i.comp_sub_left _)]
    unfold transAt
    rw [← integral_add_right_eq_self
      (fun x => (√(m.val (x-h • v))-√(dilation m.val 1 x))^2) (h • v),← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨i,j,_,_⟩ := reflection_data C x (h • v)
    simp only [f,a,i,j,dilation,one_pow,inv_one,one_smul,one_mul,add_sub_cancel_right]
    rw [← neg_sub (√(m.val x)),neg_div,max_reflect,← sq,div_pow]

private def Ivalue (m : Density n) (v : Space n) :=
  ∫ x, -densityDerivative m v x * logDerivative v x

private def Nvalue (m : Density n) (v : Space n) :=
  ∫ x, rootDerivative m v x ^ 2

private theorem pin_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {K η : ℝ}
    (p : 0 < η) (q : η < 1) (pk : 0 < K) (d : RegularRay m u K η) :
    Integrable (fun x => -densityDerivative m v x * logDerivative v x) ∧
    Tendsto (fun h => pin m.val v h / h^2) (𝓝[>] 0) (𝓝 (Ivalue m v / 2)) := by
  let a := fun (h : ℝ) x => (m.val x-m.val (x+h • v))/h
  let b := fun (h : ℝ) (x : Space n) => (log ‖x+h • v‖-log ‖x‖)/h
  let f := fun h x => max (a h x) 0 * b h x
  let B := fun x => m.val x*‖x‖^(η-1)*(K/(1-η))
  have i : Integrable B := (origin_majorant C p q).mul_const _
  have mf (h) : Measurable (f h) := by
    have c := C.cm.measurable
    unfold f a b
    fun_prop
  have bd (h) (ph : 0 < h) (x) (hx : x ≠ 0) : ‖f h x‖ ≤ B x := by
    let y := x+h • v
    have px := norm_pos_iff.mpr hx
    have pm := C.pm x
    have r := sub_pos.mpr q
    unfold f
    by_cases t : 0 < a h x
    · have lt := sub_pos.mp ((div_pos_iff_of_pos_right ph).mp t)
      obtain ⟨l,u,_,j⟩ := difference_bound C hu hv p pk d ph hx lt
      have i : 0 ≤ log ‖y‖ - log ‖x‖ := sub_nonneg.mpr (log_le_log px l)
      rw [max_eq_left t.le,Real.norm_of_nonneg (mul_nonneg t.le (div_nonneg i ph.le))]
      have g : ‖y‖^η * (log ‖y‖-log ‖x‖) ≤ ‖x‖^(η-1)*h / (1-η) :=
        (log_growth px l p q).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left u (by positivity)) r.le)
      calc
        _ ≤ m.val x*(K*‖y‖^η*h)/h * ((log ‖y‖-log ‖x‖)/h) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right j ph.le) (div_nonneg i ph.le)
        _ = m.val x*K/h * (‖y‖^η * (log ‖y‖-log ‖x‖)) := by field_simp
        _ ≤ m.val x*K/h * (‖x‖^(η-1)*h / (1-η)) :=
          mul_le_mul_of_nonneg_left g (by positivity)
        _ = B x := by unfold B; field_simp
    · rw [max_eq_right (le_of_not_gt t),zero_mul,norm_zero]
      unfold B
      positivity
  have li (x) (hx : x ≠ 0) :
      Tendsto (fun h => f h x + f h (-x)) (𝓝[>] 0)
        (𝓝 (-densityDerivative m v x * logDerivative v x)) := by
    obtain ⟨l,_,b⟩ := line_limits C hu d v hx
    obtain ⟨r,_,c⟩ := line_limits C hu d v (neg_ne_zero.mpr hx)
    obtain ⟨s,_,j⟩ := line_parity C hu d v hx
    rw [s] at r
    rw [j] at c
    have t : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    simpa only [max_reflect] using ((l.max t).mul b).add ((r.max t).mul c)
  have z (h) (_ : 0 < h) (i : Integrable (f h)) :
      (∫ x, f h x)+(∫ x, f h x) = 2*pin m.val v h/h^2 := by
    have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
    let z := h • v
    let W := fun x => m.val x * log (‖x+z‖/‖x‖)
    have iw : Integrable W := pin_int C o z
    change _ = 2*(∫ x, W x)/h^2
    rw [two_mul]
    conv_lhs => rhs; rw [← integral_sub_left_eq_self (f h) volume (-z)]
    conv_rhs => lhs; rhs; rw [← integral_sub_left_eq_self W volume (-z)]
    rw [← integral_add i (i.comp_sub_left _),← integral_add iw (iw.comp_sub_left _),← integral_div]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Space n),volume.ae_ne (-z)] with x hx hx'
    have hy : x+z ≠ 0 := mt eq_neg_of_add_eq_zero_left hx'
    obtain ⟨m₁,m₂,n₁,n₂⟩ := reflection_data C x z
    change max ((m.val x-m.val (x+z))/h) 0*((log ‖x+z‖-log ‖x‖)/h) +
      max ((m.val (-z-x)-m.val (-z-x+z))/h) 0*((log ‖-z-x+z‖-log ‖-z-x‖)/h) = _
    unfold W
    rw [m₁,m₂,n₁,n₂,← neg_sub (m.val x),← neg_sub (log ‖x+z‖),neg_div,neg_div,
      max_reflect,log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hx),
      log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
    ring_nf
  obtain ⟨i,l⟩ := folded_limit e.hn f _ B (fun h => 2*pin m.val v h/h^2) i mf bd li z
  refine ⟨i,(l.div_const 2).congr fun h => ?_⟩
  ring_nf

private theorem velocity_positive (C : Center e m w)
    {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {K η : ℝ} (d : RegularRay m u K η)
    (i : Integrable (fun x => rootDerivative m v x ^ 2)) : 0 < Nvalue m v := by
  have : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
  apply (integral_nonneg (fun _ => sq_nonneg _)).lt_of_ne
  intro j
  have q := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) i).mp j.symm
  have y : (fun x => ⟪v,x⟫) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [q,volume.ae_ne (0 : Space n)] with x g hx
    obtain ⟨A,pa,_,_,a⟩ := d _ (norm_pos_iff.mpr hx)
    have r := radial_differentiation C hu hx a v
    have t := r.sqrt (by simpa only [zero_smul,add_zero] using (C.pm x).ne')
    change rootDerivative m v x ^ 2 = 0 at g
    rw [rootDerivative,t.deriv,zero_smul,add_zero,sq_eq_zero_iff,div_eq_zero_iff,
      or_iff_left (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (C.pm _)).ne'),
      mul_eq_zero,or_iff_right (C.pm x).ne',mul_eq_zero,
      or_iff_right (div_ne_zero (neg_ne_zero.mpr pa.ne') (norm_ne_zero_iff.mpr hx))] at g
    exact g
  have eq := Measure.eq_of_ae_eq y (by fun_prop) continuous_const
  have l : ⟪v,v⟫ = 0 := congrFun eq v
  rw [real_inner_self_eq_norm_sq,hv,one_pow] at l
  exact one_ne_zero l

private theorem one_asymptotic (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) :
    0 < Nvalue m v ∧ 0 < Ivalue m v ∧
    Tendsto (fun h => transAt m.val v h 1 / h^2) (𝓝[>] 0) (𝓝 (Nvalue m v)) ∧
    Tendsto (fun h => pin m.val v h / h^2) (𝓝[>] 0) (𝓝 (Ivalue m v / 2)) := by
  let η := min 1 e.α / 2
  have p : 0 < η := half_pos (lt_min zero_lt_one e.hα_pos)
  have q : η < 1 := by unfold η; linarith [min_le_left (1:ℝ) e.α]
  have l : η < e.α := by unfold η; linarith [min_le_right (1:ℝ) e.α,e.hα_pos]
  obtain ⟨u,K,hu,pk,d⟩ := radial_score C o p q.le l
  obtain ⟨i,r⟩ := root_limit C hu hv p pk d
  obtain ⟨_,s⟩ := pin_limit C o hu hv p q pk d
  have a := velocity_positive C hu hv d i
  obtain ⟨k,pk,j⟩ := one_pin C o
  refine ⟨a,?_,r,s⟩
  have b : k*Nvalue m v ≤ Ivalue m v / 2 := by
    apply le_of_tendsto_of_tendsto' (r.const_mul k) s
    intro h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) pk.le).trans
        (j v h)) (sq_nonneg _)
  linarith [mul_pos pk a]

open private trans_at_bounds oddCost odd_integrable from HlsLean.Foundations.SmallWeightAndStrip

private theorem odd_identity (C : Center e m w) (v : Space n) (h : ℝ) :
    oddCost (shifted m (-(h • v))) = transAt m.val v (2*h) 1 / 4 := by
  unfold oddCost transAt
  rw [← integral_add_right_eq_self
    (fun x => (√(m.val (x-(2*h) • v))-√(dilation m.val 1 x))^2) (h • v)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have k : m.val (-x+ -(h • v)) = m.val (x+h • v) :=
    C.rm.1 (by rw [← neg_add,norm_neg])
  simp only [shifted,dilation,inv_one,one_pow,one_smul,one_mul,k,
    show x+h • v-(2*h) • v = x+ -(h • v) by module]

private theorem trans_squeeze (C : Center e m w) (v : Space n) (h : ℝ) :
    let V := fun h => transAt m.val v h 1 + transAt w.val v h 1
    V (2*h)/(2*h)^2 ≤ transCost m.val w.val v h / h^2 ∧
    transCost m.val w.val v h / h^2 ≤ V h/h^2 := by
  intro V
  have l : V (2*h)/4 ≤ transCost m.val w.val v h := by
    apply le_csInf (nonempty_Ioi.image _)
    rintro _ ⟨r,hr,rfl⟩
    unfold V
    rw [add_div,← odd_identity C,← odd_identity (swap_center C)]
    exact add_le_add (trans_at_bounds m C.pm C.rm v h hr).1
      (trans_at_bounds w C.pw C.rw v h hr).1
  have j : transCost m.val w.val v h ≤ V h :=
    csInf_le ⟨_,show V (2*h)/4 ∈ lowerBounds _ from by
      rintro _ ⟨r,hr,rfl⟩
      unfold V
      rw [add_div,← odd_identity C,← odd_identity (swap_center C)]
      exact add_le_add (trans_at_bounds m C.pm C.rm v h hr).1
        (trans_at_bounds w C.pw C.rw v h hr).1⟩ ⟨1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  rw [mul_pow,← div_div,show (2:ℝ)^2 = 4 by norm_num]
  exact ⟨div_le_div_of_nonneg_right l (sq_nonneg _),div_le_div_of_nonneg_right j (sq_nonneg _)⟩

private theorem reduced_asymptotic (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    let N := Nvalue m v + Nvalue w v
    let Λ := (b*Ivalue m v + (1-b)*Ivalue w v)/(2*N)
    0 < N ∧ 0 < Ivalue m v ∧ 0 < Ivalue w v ∧ 0 < Λ ∧
    Tendsto (fun h => transCost m.val w.val v h / h^2) (𝓝[>] 0) (𝓝 N) ∧
    Tendsto (fun h => pin m.val v h / h^2) (𝓝[>] 0) (𝓝 (Ivalue m v / 2)) ∧
    Tendsto (fun h => pin w.val v h / h^2) (𝓝[>] 0) (𝓝 (Ivalue w v / 2)) ∧
    Tendsto (q_w m.val w.val v b) (𝓝[>] 0) (𝓝 Λ) := by
  intro N Λ
  obtain ⟨x,p,u,s⟩ := one_asymptotic C o hv
  obtain ⟨y,q,w',t⟩ := one_asymptotic (swap_center C) ⟨o.2,o.1⟩ hv
  have pn : 0 < N := add_pos x y
  have pk : 0 < b*Ivalue m v + (1-b)*Ivalue w v :=
    lt_of_lt_of_le (lt_min p q) (by
      linarith only [mul_le_mul_of_nonneg_left (min_le_left (Ivalue m v) (Ivalue w v)) hb.1,
        mul_le_mul_of_nonneg_left (min_le_right (Ivalue m v) (Ivalue w v)) (sub_nonneg.mpr hb.2)])
  let V := fun h => transAt m.val v h 1 + transAt w.val v h 1
  have a : Tendsto (fun h => V h / h^2) (𝓝[>] 0) (𝓝 N) := by
    simpa only [V,add_div,N] using u.add w'
  have j : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,mul_zero] using
        (tendsto_id.const_mul (2:ℝ) : Tendsto _ (𝓝 (0:ℝ)) _).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with h ph
      exact mul_pos (show (0:ℝ) < 2 by norm_num) (show 0 < h from ph)
  have d : Tendsto (fun h => transCost m.val w.val v h / h^2) (𝓝[>] 0) (𝓝 N) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (a.comp j) a
      (fun h => (trans_squeeze C v h).1) (fun h => (trans_squeeze C v h).2)
  refine ⟨pn,p,q,div_pos pk (by positivity),d,s,t,?_⟩
  have r := ((s.const_mul b).add (t.const_mul (1-b))).div d pn.ne'
  rw [show (b*(Ivalue m v/2)+(1-b)*(Ivalue w v/2))/N = Λ by unfold Λ; ring_nf] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h ph
  change 0 < h at ph
  unfold q_w
  simp only [Pi.div_apply]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_div_div_cancel_right₀ (pow_ne_zero 2 ph.ne')]

local notation "𝑰[" n "," m "," v "]" =>
  (∫ x : EuclideanSpace ℝ (Fin n), -deriv (fun t : ℝ => m (x+t • v)) 0 * (⟪v,x⟫ / ‖x‖^2))
local notation "𝑵[" n "," m "," v "]" =>
  (∫ x : EuclideanSpace ℝ (Fin n), deriv (fun t : ℝ => √(m (x+t • v))) 0 ^ 2)
local notation "𝑳[" n "," m "," v "]" =>
  (fun h : ℝ => ∫ x : EuclideanSpace ℝ (Fin n), m x * log (‖x+h • v‖/‖x‖))
local notation "𝑻[" n "," m "," w "," v "]" =>
  (fun h : ℝ =>
    let A := fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) =>
      ∫ x, (√(f (x-h • v)) - √((a^n)⁻¹ * f (a⁻¹ • x)))^2
    sInf ((fun a => A m a + A w a) '' Ioi 0))

/-- The reduced problem on an arbitrary unweighted orbit. In all
dimensions the velocity is normal to all centered dilations. The
formula for the limit uses the physical derivatives of both densities. -/
theorem bare_theorem_5_reduced_limits {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∀ b ∈ Icc (0:ℝ) 1,
      let N := 𝑵[n,m,v] + 𝑵[n,w,v]
      let I := 𝑰[n,m,v]
      let J := 𝑰[n,w,v]
      let Q := 𝑸[n,m,w,v,b]
      let G := sInf (Q '' Ioi 0)
      let Λ := (b*I + (1-b)*J)/(2*N)
      0 < N ∧ 0 < I ∧ 0 < J ∧ 0 < G ∧ G ≤ Λ ∧ 0 < Λ ∧
      Tendsto (fun h => 𝑻[n,m,w,v] h / h^2) (𝓝[>] 0) (𝓝 N) ∧
      Tendsto (fun h => 𝑳[n,m,v] h / h^2) (𝓝[>] 0) (𝓝 (I / 2)) ∧
      Tendsto (fun h => 𝑳[n,w,v] h / h^2) (𝓝[>] 0) (𝓝 (J / 2)) ∧
      Tendsto Q (𝓝[>] 0) (𝓝 Λ) := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    C.cm,C.cw,C.pm,C.pw,m.mass,w.mass,?_⟩
  intro v hv b hb N I J Q G Λ
  obtain ⟨a,p,r⟩ := inf_pos C o
  obtain ⟨l,i,j,u,d,s,t,k⟩ := reduced_asymptotic C o hv hb
  refine ⟨l,i,j,p.trans_le (r v hv b hb),?_,u,d,s,t,k⟩
  apply ge_of_tendsto k
  filter_upwards [self_mem_nhdsWithin] with h ph
  apply csInf_le _ (mem_image_of_mem _ ph)
  refine ⟨0,?_⟩
  rintro _ ⟨h,_,rfl⟩
  exact pin_lower C v b hb h

/-! ## The conformal optimizer and the two possible reduced minima -/

open SmoothAnalytic.Diagonal (rho bracket bracket_pos mass₀ mass₀_pos)
open SmallWeightAndStrip (bubble bubbleMass conformal conformal_dichotomy)
open private attains from HlsLean.Foundations.SmoothAnalyticHessian

private theorem diagonal_center (o : IsDiagonalLieb e) :
    Center e (rho e.hn) (rho e.hn) := by
  have i : Continuous (bracket (n := n)) := by unfold bracket; fun_prop
  have c : Continuous (rho e.hn).val :=
    continuous_const.mul (i.rpow_const fun x => Or.inl (bracket_pos x).ne')
  have j := inv_pos.mpr (mass₀_pos e.hn)
  have p (x : Space n) : 0 < (rho e.hn).val x :=
    mul_pos j (rpow_pos_of_pos (bracket_pos x) _)
  have r : MovingPlanes.RadialStrict (rho e.hn).val := by
    constructor
    · intro x y h
      simp only [rho,bracket,h]
    intro x y _ l
    apply mul_lt_mul_of_pos_left _ j
    exact rpow_lt_rpow_of_neg (bracket_pos x) (by
      unfold bracket
      gcongr) (neg_lt_zero.mpr e.dim_pos)
  exact Center.mk c c p p r r (attains o)

private theorem diagonal_bubble (hn : 1 ≤ n) :
    (rho hn).val = conformal := by
  have k (x : Space n) : bracket x ^ (-(n:ℝ)) = bubble x := by
    rw [rpow_neg (bracket_pos _).le,rpow_natCast]
    rfl
  have a : mass₀ n = bubbleMass n := by
    unfold mass₀ bubbleMass
    simp_rw [k]
  funext x
  simp only [rho,conformal,a,k]

private theorem strict_minimum {Q : ℝ → ℝ} (p : ∀ h > 0, 0 ≤ Q h)
    {r : ℝ} (hr : 0 < r) (a : ∀ t > 0, t ≠ r → Q r < Q t) :
    Q r = sInf (Q '' Ioi 0) := by
  apply le_antisymm
  · apply le_csInf (nonempty_Ioi.image _)
    rintro _ ⟨h,hh,rfl⟩
    rcases eq_or_ne h r with l|l
    · rw [l]
    exact (a h hh l).le
  · refine csInf_le ⟨0,?_⟩ ⟨r,hr,rfl⟩
    rintro _ ⟨h,hh,rfl⟩
    exact p h hh

/-- The actual extremal probability on the diagonal. The global upper
estimate applies to every class, with a strict improvement over the
infinitesimal translation coefficient in dimensions one and two.
In those dimensions the unique optimal length gives a single fixed
test sequence attaining the reduced infimum in the limit. -/
theorem bare_theorem_5_conformal_upper {n : ℕ} (e : BareExponents n)
    (o : IsDiagonalLieb e) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (E : ℕ → BareExponents n) (h : 𝑩[e,E]) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β + (E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β / ((E i).β + (E i).γ)) atTop (𝓝 b)) :
    let u := fun x : EuclideanSpace ℝ (Fin n) => ((1+‖x‖^2)^n)⁻¹
    let m := fun x => (∫ y, u y)⁻¹*u x
    let Q := 𝑸[n,m,m,v,b]
    let Λ := ((n:ℝ)+1)/(n:ℝ)^2
    let G := sInf (Q '' Ioi 0)
    let t := fun i => (E i).β + (E i).γ
    let cost := fun (r : ℝ) i =>
      let f := fun x => m (x-r • v) ^ (1/(E i).p)
      let g := fun x => m (x-r • v) ^ (1/(E i).q)
      bianchiEgnellDeficit (E i) f g / bareMazurDistSq (E i) f g / t i
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => m x ^ (1/e.q)) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 Λ) ∧ 0 < G ∧
    Λ = (b*𝑰[n,m,v] + (1-b)*𝑰[n,m,v])/(2*(𝑵[n,m,v]+𝑵[n,m,v])) ∧
    (∀ k > G, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i],
      0 < sInf (R univ) / t i ∧ sInf (R univ) / t i < k) ∧
    ((3 ≤ n ∧ G = Λ ∧ ∀ h > 0, Λ < Q h) ∨
      (n ≤ 2 ∧ G < Λ ∧ (∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], sInf (R univ)/t i < Λ) ∧
        ∃! r : ℝ, 0 < r ∧ (∀ s > 0, s ≠ r → Q r < Q s) ∧
          Q r = G ∧ Tendsto (cost r) atTop (𝓝 G))) := by
  intro u m Q Λ G T cost
  have base : IsUnweightedSymmetric e := ⟨o.1,o.2.1⟩
  have C := diagonal_center o
  have a : (rho e.hn).val = m := diagonal_bubble e.hn
  have k := conformal_dichotomy e.hn hv b
  change Tendsto Q _ (𝓝 Λ) ∧ 0 < G ∧ _ at k
  have d := (reduced_asymptotic C base hv hb).2.2.2.2.2.2.2
  have i : Tendsto (q_w (rho e.hn).val (rho e.hn).val v b) (𝓝[>] 0) (𝓝 Λ) := by
    rw [a]
    exact k.1
  have y := tendsto_nhds_unique i d
  have j : ∀ k > G, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i],
      0 < sInf (R univ) / T i ∧ sInf (R univ) / T i < k := by
    intro k hk
    apply upper C base (E := E) h g t l hv
    rw [a]
    exact hk
  refine ⟨?_,k.1,k.2.1,?_,j,?_⟩
  · rw [← a]
    exact (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value (attains o))
  · rw [← a]
    exact y
  rcases k.2.2 with l'|⟨n',s,r,⟨pr,ar⟩,z⟩
  · exact Or.inl l'
  have q : Q r = G := by
    apply strict_minimum _ pr ar
    intro x _
    have p := pin_lower C v b hb x
    rw [a] at p
    exact p
  refine Or.inr ⟨n',s,(j Λ s).mono fun i p R hR => (p R hR).2,r,
    ⟨pr,ar,q,?_⟩,fun x hx => z x ⟨hx.1,hx.2.1⟩⟩
  have u := (test_limit C base (E := E) h g t l hv pr).2.2.2
  rw [a] at u
  rw [← q]
  refine u.congr fun i => ?_
  simp only [cost,sub_eq_add_neg,← a]
  rfl

/-! ## The angular determinant

The determinant computes the normalized gap for any coupling. A
first-order limit of either small quantity gives the other, without
a differentiability assumption on the singular value.
-/

open Stability (lowerRoot dq root_control)

private theorem block_pos {p : ℝ} (h : 1 < p) : 0 < dq p :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (sq_pos_of_pos (zero_lt_one.trans h))

private theorem block_tendsto (o : IsUnweightedSymmetric e) (h : ∀ j, based e (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    Tendsto (fun i => dq (E i).p) atTop (𝓝 (dq e.p)) ∧
    Tendsto (fun i => dq (E i).q) atTop (𝓝 (dq e.q)) := by
  have z := coord_limit o h t
  have a : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := z.fst_nhds
  have b : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := z.snd_nhds.fst_nhds
  have k {u : ℕ → ℝ} {x : ℝ} (px : 0 < x)
      (l : Tendsto (fun i => 1/u i) atTop (𝓝 (1/x))) :
      Tendsto (fun i => dq (u i)) atTop (𝓝 (dq x)) := by
    have r := l.inv₀ (one_div_pos.mpr px).ne'
    simp only [one_div,inv_inv] at r
    exact ((r.sub_const 1).const_mul 2).div (r.pow 2) (pow_ne_zero _ px.ne')
  exact ⟨k e.p_pos a,k e.q_pos b⟩

private def angularRoot (d : BareExponents n) (s : ℝ) :=
  lowerRoot (dq d.p) (dq d.q) (2*s/(d.p*d.q))

private def angularGap (d : BareExponents n) (s : ℝ) := 1-d.P*d.Q*s^2

private theorem determinant (d : BareExponents n) (s : ℝ) :
    let x := dq d.p
    let y := dq d.q
    let l := angularRoot d s
    l ≤ x ∧ l ≤ y ∧ l * (x+y-l) = x*y*angularGap d s := by
  intro x y l
  obtain ⟨a,b,c⟩ := root_control x y (2*s/(d.p*d.q))
  have r : (2*s/(d.p*d.q))^2 = x*y*(d.P*d.Q*s^2) := by
    have i := sub_pos.mpr d.hp
    have j := sub_pos.mpr d.hq
    have p := d.p_pos
    have q := d.q_pos
    unfold x y dq BareExponents.P BareExponents.Q
    field_simp
  refine ⟨a,b,?_⟩
  rw [r] at c
  change (x-l)*(y-l) = _ at c
  unfold angularGap
  linarith

private theorem rate_equivalence (o : IsUnweightedSymmetric e) (h : ∀ j, based e (E j))
    (g : ∀ j, IsWeighted (E j)) (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0))
    (s : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun i => angularRoot (E i) (s i) / totalWeight (E i)) atTop (𝓝 L) ↔
    Tendsto (fun i => angularGap (E i) (s i) / totalWeight (E i))
      atTop (𝓝 (L*(1/dq e.p + 1/dq e.q))) := by
  let x := fun i => dq (E i).p
  let y := fun i => dq (E i).q
  let r := fun i => angularRoot (E i) (s i)
  let z := fun i => angularGap (E i) (s i)
  let T := fun i => totalWeight (E i)
  have p := block_pos e.hp
  have q := block_pos e.hq
  have a (i) : 0 < x i := block_pos (E i).hp
  have c (i) : 0 < y i := block_pos (E i).hq
  have k (i) : 0 < T i := g i
  have j (i) : r i*(x i+y i-r i) = x i*y i*z i := (determinant (E i) (s i)).2.2
  have u (i) : y i ≤ x i+y i-r i := by
    have t : r i ≤ x i := (determinant (E i) (s i)).1
    linarith
  obtain ⟨f,b⟩ := block_tendsto o h t
  have l (F : ℕ → ℝ) (V : ℝ) (l : Tendsto (fun i => F i/T i) atTop (𝓝 V)) :
      Tendsto F atTop (𝓝 0) := by
    have h := l.mul t
    rw [mul_zero] at h
    exact h.congr fun i => div_mul_cancel₀ _ (k _).ne'
  constructor
  · intro d
    have v := l r _ d
    have m := (d.mul ((f.add b).sub v)).div (f.mul b) (mul_pos p q).ne'
    rw [sub_zero,show L*(dq e.p+dq e.q)/(dq e.p*dq e.q) =
      L*(1/dq e.p+1/dq e.q) by field_simp; ring] at m
    refine m.congr fun i => ?_
    change r i / T i * (x i + y i - r i) / (x i*y i) = z i/T i
    rw [div_mul_eq_mul_div,j,div_right_comm,mul_div_cancel_left₀ _ (mul_pos (a i) (c i)).ne']
  · intro d
    have v := l z _ d
    have w : Tendsto r atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have s := f.mul v.abs
      rw [abs_zero,mul_zero] at s
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) s
      rw [Real.norm_eq_abs]
      apply le_of_mul_le_mul_right _ (c i)
      apply (mul_le_mul_of_nonneg_left (u i) (abs_nonneg _)).trans
      rw [← abs_of_pos (show 0 < x i+y i-r i from (c i).trans_le (u i)),← abs_mul,j,
        abs_mul,abs_of_pos (mul_pos (a i) (c i))]
      change x i*y i*|z i| ≤ x i*|z i| * y i
      exact le_of_eq (by ring)
    have m := ((f.mul b).mul d).div ((f.add b).sub w) (by linarith)
    rw [sub_zero,show dq e.p * dq e.q * (L*(1/dq e.p+1/dq e.q))/(dq e.p+dq e.q) = L
      by field_simp; ring] at m
    refine m.congr fun i => ?_
    change x i*y i*(z i/T i)/(x i+y i-r i) = r i/T i
    rw [← mul_div_assoc,← j,div_right_comm,mul_div_cancel_right₀ _ ((c i).trans_le (u i)).ne']

/-- Equivalence of the two slope formulas for a degree-one coupling
sequence. This algebra also applies to the odd block on the line. -/
theorem bare_theorem_5_angular_rate_iff {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n)
    (h : 𝑩[e,E]) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β + (E i).γ) atTop (𝓝 0)) (s : ℕ → ℝ) (L : ℝ) :
    let x := fun p : ℝ => 2*(p-1)/p^2
    let r := fun i =>
      let p := (E i).p
      let q := (E i).q
      (x p + x q - √((x p-x q)^2 + 4*(2*s i/(p*q))^2))/2
    let T := fun i => (E i).β + (E i).γ
    Tendsto (fun i => r i/T i) atTop (𝓝 L) ↔
      Tendsto (fun i => (1-(E i).P*(E i).Q*(s i)^2)/T i)
        atTop (𝓝 (L*(1/x e.p+1/x e.q))) :=
  rate_equivalence o h g t s L

/-! ## Stability under perturbation of a fixed translated test

Zero sets of arbitrary measure are allowed in the competitors.
At each fixed endpoint the continuity estimate uses only total
variation of the two probabilities. There is no prescribed relation
between this error and the size of the weights.
-/

open SmallWeightAndStrip (repower repower_unit)
open private power_distance from HlsLean.Foundations.SmoothAnalyticHessian
open SmallWeightAndStrip (mazur_power)

private def frozen (d a : BareExponents n) (f g : Space n → ℝ) : Pair n :=
  (repower d.p a.p f,repower d.q a.q g)

private theorem chord_pointwise (o : IsUnweightedSymmetric e) {d A B : BareExponents n} {s : ℝ}
    (h : based e d) (a : based e A) (c : based e B)
    (a₁ : A.β = s) (a₂ : A.γ = 0) (c₁ : B.β = 0) (c₂ : B.γ = s)
    (p : 0 < s) (l : totalWeight d ≤ s) {f g : Space n → ℝ} (u : unitInputs d f g) :
    let F := fun v : BareExponents n =>
      SmoothDependence.kernelPair v.toGlobal (frozen d v f g)
    ∀ᵐ x ∂baseMeasure n, s * F d x ≤
      (s-totalWeight d)*F e x + d.β*F A x + d.γ*F B x := by
  intro F
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae u.2.2.1,
    Measure.quasiMeasurePreserving_snd.ae u.2.2.2.1,
    Measure.quasiMeasurePreserving_fst.ae (LiebExistence.ae_ne_zero e.toGlobal),
    Measure.quasiMeasurePreserving_snd.ae (LiebExistence.ae_ne_zero e.toGlobal),
    LiebExistence.ae_prod_ne e.toGlobal] with x hf hg hx hy hn
  rcases hf.eq_or_lt with m|m
  · have zero (v) : F v x = 0 := by
      simp [F,frozen,SmoothDependence.kernelPair,repower,← m,
        Real.zero_rpow (div_pos d.p_pos v.p_pos).ne']
    simp only [zero,mul_zero,add_zero,le_refl]
  rcases hg.eq_or_lt with w|w
  · have zero (v) : F v x = 0 := by
      simp [F,frozen,SmoothDependence.kernelPair,repower,← w,
        Real.zero_rpow (div_pos d.q_pos v.q_pos).ne']
    simp only [zero,mul_zero,add_zero,le_refl]
  let X := log (f x.1) * (d.p/e.p) + log (g x.2) * (d.q/e.q) + log ‖x.1-x.2‖ * (e.α-n)
  let Y := log (f x.1) * d.p/n + log ‖x.1‖
  let Z := log (g x.2) * d.q/n + log ‖x.2‖
  have logF (v) (hv : based e v) : F v x = exp (X-v.β*Y-v.γ*Z) := by
    obtain ⟨j₁,j₂⟩ := inverse_shift hv
    simp only [F,frozen,SmoothDependence.kernelPair,OddReflection.riesz,repower,
      BareExponents.toGlobal_β,BareExponents.toGlobal_γ,BareExponents.toGlobal_α,hv.1,
      Real.rpow_def_of_pos m,Real.rpow_def_of_pos w,Real.rpow_def_of_pos (norm_pos_iff.mpr hx),
      Real.rpow_def_of_pos (norm_pos_iff.mpr hy),
      Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),← Real.exp_add]
    congr 1
    unfold X Y Z
    linear_combination log (f x.1) * d.p * j₁ + log (g x.2) * d.q * j₂
  have base : based e e := ⟨rfl,by rw [o.1,add_zero],by rw [o.2,add_zero]⟩
  rw [logF d h,logF e base,logF A a,logF B c,o.1,o.2,a₁,a₂,c₁,c₂]
  simp only [zero_mul,sub_zero]
  exact exp_secant p d.hβ d.hγ l

private theorem raw_chord (o : IsUnweightedSymmetric e) {d A B : BareExponents n} {s : ℝ}
    (h : based e d) (a : based e A) (c : based e B)
    (a₁ : A.β = s) (a₂ : A.γ = 0) (c₁ : B.β = 0) (c₂ : B.γ = s)
    (p : 0 < s) (l : totalWeight d ≤ s) {f g : Space n → ℝ} (u : unitInputs d f g) :
    s * d.toGlobal.pairing (f,g) ≤ (s-totalWeight d) * sharpConst e.toGlobal +
      d.β * A.toGlobal.pairing (frozen d A f g) + d.γ * B.toGlobal.pairing (frozen d B f g) := by
  let z := fun v => frozen d v f g
  let F := fun v : BareExponents n => SmoothDependence.kernelPair v.toGlobal (z v)
  have hu (v : BareExponents n) : v.toGlobal.unitPair (z v) := inputs_global (repower_unit u v).1
  have fi (v) : Integrable (F v) (baseMeasure n) :=
    pairing_integrable_prod _ (hu v).1 (hu v).2.1
  have eq (v) : (∫ x, F v x ∂baseMeasure n) = v.toGlobal.pairing (z v) :=
    (pairing_eq_integral_prod _ (hu v).1 (hu v).2.1).symm
  have i : (∫ x, s * F d x ∂baseMeasure n) ≤
      ∫ x, (s-totalWeight d)*F e x + d.β*F A x + d.γ*F B x ∂baseMeasure n := by
    refine integral_mono_ae ((fi d).const_mul _) ((((fi e).const_mul _).add
      ((fi A).const_mul _)).add ((fi B).const_mul _)) ?_
    exact chord_pointwise o h a c a₁ a₂ c₁ c₂ p l u
  rw [integral_add (((fi e).const_mul _).fun_add ((fi A).const_mul _)) ((fi B).const_mul _),
    integral_add ((fi e).const_mul _) ((fi A).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    eq d,eq e,eq A,eq B] at i
  have self : z d = (f,g) := by
    apply Prod.ext <;> funext x
    · simp [z,frozen,repower,div_self d.p_pos.ne']
    · simp [z,frozen,repower,div_self d.q_pos.ne']
  rw [self] at i
  exact i.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit _ (hu e)))
      (sub_nonneg.mpr l)) le_rfl) le_rfl)

private def tv (p : ℝ) (f : Space n → ℝ) (m : Density n) :=
  ∫ x, |f x ^ p - m.val x|

private theorem difference_int {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (z : ∀ᵐ x, 0 ≤ f x) (m : Density n) :
    Integrable (fun x => |f x ^ p - m.val x|) := by
  have i : Integrable (fun x => f x ^ p) := by
    refine (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [z] with x hx
    rw [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg hx]
  exact (i.sub m.int).abs

private theorem lp_power_distance {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    {f : Space n → ℝ} (z : ∀ᵐ x, 0 ≤ f x)
    (i : MemLp f (ENNReal.ofReal p) volume)
    (j : MemLp (repower p q f) (ENNReal.ofReal q) volume) (m : Density n) :
    (∫ x, |repower p q f x - m.input q x| ^ q) ≤ tv p f m := by
  have hq' := zero_lt_one.trans hq
  have t := j.sub (m.unit hq').1
  have hi : Integrable (fun x => |repower p q f x - m.input q x| ^ q) := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,ENNReal.toReal_ofReal hq'.le] using
      t.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq').ne' ENNReal.ofReal_ne_top
  apply integral_mono_ae hi (difference_int hp i z m)
  filter_upwards [z,m.pos] with x hx hy
  have a := power_distance hq (rpow_nonneg hx (p/q)) (rpow_nonneg hy.le (1/q))
  rw [← rpow_mul hx,← rpow_mul hy.le,div_mul_cancel₀ _ hq'.ne',
    one_div_mul_cancel hq'.ne',rpow_one] at a
  exact a

private theorem tv_mazur {p : ℝ} (hp : 0 < p) {f : Space n → ℝ} (z : ∀ᵐ x, 0 ≤ f x)
    (i : MemLp f (ENNReal.ofReal p) volume) (m : Density n) :
    mazurDistSq volume p f (m.input p) ≤ tv p f m := by
  apply integral_mono_ae (sq_int hp i (m.unit hp).1) (difference_int hp i z m)
  filter_upwards [z,m.pos] with x hx hy
  have h : mazur p (f x) = √(f x ^ p) := by
    rw [Real.sqrt_eq_rpow,← rpow_mul hx,show p*(1/2) = p/2 by ring]
    exact mazur_power hp hx
  rw [h,Density.input,mazur_density hp hy.le,Real.norm_eq_abs,sq_abs]
  have a := rpow_nonneg hx p
  rcases le_total (f x ^ p) (m.val x) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith [sq_sqrt a,sq_sqrt hy.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) (sqrt_nonneg (f x ^ p))]
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    nlinarith [sq_sqrt a,sq_sqrt hy.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) (sqrt_nonneg (m.val x))]

private theorem frozen_error (d : BareExponents n)
    {f g : ℕ → Space n → ℝ} {M W : ℕ → Density n}
    (u : ∀ i, unitInputs (E i) (f i) (g i))
    (a : Tendsto (fun i => tv (E i).p (f i) (M i)) atTop (𝓝 0))
    (b : Tendsto (fun i => tv (E i).q (g i) (W i)) atTop (𝓝 0)) :
    Tendsto (fun i => d.toGlobal.pairing (frozen (E i) d (f i) (g i)) - value d (M i) (W i))
      atTop (𝓝 0) := by
  let D := d.toGlobal
  let U := fun i => (frozen (E i) d (f i) (g i)).1
  let V := fun i => (frozen (E i) d (f i) (g i)).2
  let X := fun i => (M i).input d.p
  let Y := fun i => (W i).input d.q
  have z (i) := inputs_global (repower_unit (u i) d).1
  have p := one_div_pos.mpr d.p_pos
  have q := one_div_pos.mpr d.q_pos
  have r := ((a.rpow_const (p := 1/d.p) (Or.inr p.le)).const_mul (sharpConst D)).add
    ((b.rpow_const (p := 1/d.q) (Or.inr q.le)).const_mul (sharpConst D))
  rw [Real.zero_rpow p.ne',Real.zero_rpow q.ne',mul_zero,add_zero] at r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) r
  obtain ⟨hu,hv,_,hv'⟩ := z i
  obtain ⟨hx,hy,hx',_⟩ := inputs_unit D (M i) (W i)
  have l := abs_pairing_le_sharpConst D (hu.sub hx) hv
  have k := abs_pairing_le_sharpConst D hx (hv.sub hy)
  rw [hv',Real.one_rpow,mul_one] at l
  rw [hx',Real.one_rpow,mul_one] at k
  have h : d.toGlobal.pairing (frozen (E i) d (f i) (g i)) - value d (M i) (W i) =
      D.pairing (U i-X i,V i) + D.pairing (X i,V i-Y i) := by
    have l := pairing_add_left D (hu.sub hx) hx hv
    have r := pairing_add_right D hx (hv.sub hy) hy
    change D.pairing (fun x => (U i-X i) x + X i x,V i) = _ at l
    change D.pairing (X i,fun x => (V i-Y i) x + Y i x) = _ at r
    simp only [Pi.sub_apply,sub_add_cancel] at l r
    change D.pairing (U i,V i) - D.pairing (X i,Y i) = _
    change D.pairing (U i,V i) = D.pairing (U i-X i,V i) + D.pairing (X i,V i) at l
    change D.pairing (X i,V i) = D.pairing (X i,V i-Y i) + D.pairing (X i,Y i) at r
    rw [l,r]
    ring
  have i₀ := inputs_global (u i)
  have l₁ := lp_power_distance (E i).p_pos d.hp (u i).2.2.1 i₀.1 hu (M i)
  have l₂ := lp_power_distance (E i).q_pos d.hq (u i).2.2.2.1 i₀.2.1 hv (W i)
  rw [Real.norm_eq_abs,h]
  have j := (sharpConst_pos D).le
  exact (abs_add_le _ _).trans (add_le_add
    (l.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) l₁ p.le) j))
    (k.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) l₂ q.le) j)))

private theorem distance_error {d : Exponents n} {F G : Pair n}
    (a : d.unitPair F) (b : d.unitPair G) {δ : ℝ} (p : 0 < δ) :
    distanceSq d F - distanceSq d G ≤ 8*δ+(1+1/δ)*cost d F G := by
  rw [sub_le_comm]
  apply (mazur_glb d G).2
  rintro _ ⟨X,hX,rfl⟩
  have h : d.extremal X := hX
  have i := cost_triangle p h.1 b a
  rw [cost_symm d X G,cost_symm d X F,cost_symm d G F] at i
  exact sub_le_iff_le_add.mpr (((mazur_glb d F).1 (mem_image_of_mem _ hX)).trans i)

private theorem tv_distance_error {f g : ℕ → Space n → ℝ} {M W : ℕ → Density n}
    (u : ∀ i, unitInputs (E i) (f i) (g i))
    (a : Tendsto (fun i => tv (E i).p (f i) (M i)) atTop (𝓝 0))
    (b : Tendsto (fun i => tv (E i).q (g i) (W i)) atTop (𝓝 0)) :
    Tendsto (fun i => bareMazurDistSq (E i) (f i) (g i) -
      distanceSq (E i).toGlobal (inputs (E i).toGlobal (M i) (W i))) atTop (𝓝 0) := by
  have z := a.add b
  rw [zero_add] at z
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/16
  have p : 0 < δ := by unfold δ; positivity
  have r := (z.const_mul (1+1/δ)).const_add (8*δ)
  rw [mul_zero,add_zero] at r
  filter_upwards [r.eventually_lt_const (show 8*δ < ε by unfold δ; linarith)] with i hi
  let d := E i
  have y := inputs_global (u i)
  have x := inputs_unit d.toGlobal (M i) (W i)
  have l := distance_error y x p
  have j := distance_error x y p
  rw [cost_symm] at j
  have q := add_le_add (tv_mazur d.p_pos (u i).2.2.1 y.1 (M i))
    (tv_mazur d.q_pos (u i).2.2.2.1 y.2.1 (W i))
  have w := (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (show 0 ≤ 1+1/δ by positivity))).trans_lt hi
  rw [Real.dist_eq,sub_zero,abs_lt,BareBridge.bareMazurDistSq_eq_smooth]
  exact ⟨neg_lt.mp (by rw [neg_sub]; exact j.trans_lt w),l.trans_lt w⟩

private theorem secant_lower (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    {s : ℝ} (p : 0 < s) {A B : BareExponents n}
    (a : based e A) (c : based e B) (a₁ : A.β = s) (a₂ : A.γ = 0)
    (c₁ : B.β = 0) (c₂ : B.γ = s) {U V k : ℝ}
    (x : Tendsto (fun i => A.toGlobal.pairing (frozen (E i) A (F i) (G i))) atTop (𝓝 U))
    (y : Tendsto (fun i => B.toGlobal.pairing (frozen (E i) B (F i) (G i))) atTop (𝓝 V))
    (r : b*((U-sharpConst e.toGlobal)/s) + (1-b)*((V-sharpConst e.toGlobal)/s) <
      slope e m w b - k*sharpConst e.toGlobal) :
    ∀ᶠ i in atTop, k < bianchiEgnellDeficit (E i) (F i) (G i) / totalWeight (E i) := by
  let S := sharpConst e.toGlobal
  have R := (sharp_derivative C o h g t l).sub ((sharp_limit o h t).const_mul k)
  have Z := (l.mul ((x.sub_const S).div_const s)).add
    ((l.const_sub 1).mul ((y.sub_const S).div_const s))
  filter_upwards [Z.eventually_lt R r,t.eventually_lt_const p] with i hi ht
  have z := (chord_div p (g i) (raw_chord o (h i) a c a₁ a₂ c₁ c₂ p ht.le (u i))).trans_lt hi
  have q : 0 < totalWeight (E i) := g i
  have v := sharpConst_pos (E i).toGlobal
  have j := inputs_global (u i)
  have r := pairing_nonneg _ j.1 j.2.1 (u i).2.2.1 (u i).2.2.2.1
  rw [BareBridge.bianchiEgnellDeficit_eq_smooth,SmoothDependence.deficit,abs_of_nonneg r]
  rw [lt_div_iff₀ q,lt_sub_comm,div_lt_iff₀ v]
  change ((E i).toGlobal.pairing (F i,G i) - S) / totalWeight (E i) <
    (sharpConst (E i).toGlobal - S) / totalWeight (E i) - k*sharpConst (E i).toGlobal at z
  rw [lt_sub_comm,← sub_div,lt_div_iff₀ q] at z
  linarith

private theorem add_error {f g : ℕ → ℝ} {a : ℝ}
    (u : Tendsto (fun i => f i - g i) atTop (𝓝 0))
    (v : Tendsto g atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  simpa only [sub_add_cancel,zero_add] using u.add v

private theorem finite_shift_lower (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (v : Space n) (r : ℝ)
    (x : Tendsto (fun i => tv (E i).p (F i) (shifted m (-(r • v)))) atTop (𝓝 0))
    (y : Tendsto (fun i => tv (E i).q (G i) (shifted w (-(r • v)))) atTop (𝓝 0)) :
    Tendsto (fun i => bareMazurDistSq (E i) (F i) (G i)) atTop
      (𝓝 (transCost m.val w.val v r)) ∧
    ∀ k < b*pin m.val v r + (1-b)*pin w.val v r,
      ∀ᶠ i in atTop, k < bianchiEgnellDeficit (E i) (F i) (G i) / totalWeight (E i) := by
  let z := -(r • v)
  have j (d : BareExponents n) :
      Tendsto (fun i => d.toGlobal.pairing (frozen (E i) d (F i) (G i))) atTop
        (𝓝 (value d (shifted m z) (shifted w z))) :=
    add_error (frozen_error d u (M := fun _ => shifted m z) (W := fun _ => shifted w z) x y)
      tendsto_const_nhds
  refine ⟨add_error (tv_distance_error u (M := fun _ => shifted m z)
    (W := fun _ => shifted w z) x y) (distance_limit C o h g t v r),?_⟩
  intro k hk
  obtain ⟨a,c,_⟩ := variation C o h g t l 0
  rw [shift_zero] at a c
  obtain ⟨a',c',_⟩ := variation C o h g t l z
  rw [← difference_pin e m v r a a',← difference_pin e w v r c c'] at hk
  have b : slope e (shifted m z) (shifted w z) b < slope e m w b - k*sharpConst e.toGlobal := by
    unfold slope
    unfold z at *
    linarith only [mul_lt_mul_of_pos_left hk (sharpConst_pos e.toGlobal)]
  obtain ⟨s,p,A,B,a,c,a₁,a₂,c₁,c₂,w⟩ := face_secants C o z b
  exact secant_lower C o h g t l u p a c a₁ a₂ c₁ c₂ (j A) (j B) w

private theorem finite_ratio {D V T : ℕ → ℝ} {d v : ℝ} (p : 0 < d)
    (h : Tendsto D atTop (𝓝 d)) (a : ∀ k < v, ∀ᶠ i in atTop, k < V i / T i)
    {k : ℝ} (hk : k < v/d) :
    ∀ᶠ i in atTop, k < V i / D i / T i := by
  obtain ⟨r,s,u⟩ := exists_between ((lt_div_iff₀ p).mp hk)
  filter_upwards [h.eventually_const_lt p,(h.const_mul k).eventually_lt_const s,a r u]
    with i hi j l
  rw [div_right_comm,lt_div_iff₀ hi]
  exact j.trans l

/-! ## Escaping centers

At a fixed one-weight endpoint the translated joint density tends
pointwise to zero after moving the origin to the center of the pair.
Its square factors as the base density times a density with twice
the weight. Truncation makes this observation uniform in the center.
-/

private theorem square_escape {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f g : ℕ → X → ℝ) (B : X → ℝ) {K : ℝ} (pk : 0 < K)
    (i : Integrable B μ) (p : ∀ x, 0 < B x)
    (a : ∀ j, Integrable (f j) μ) (b : ∀ j, Integrable (g j) μ)
    (c : ∀ j, (∫ x, g j x ∂μ) ≤ K) (d : ∀ j x, 0 < f j x)
    (q : ∀ j x, (f j x)^2 = B x * g j x)
    (l : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun j =>
    hy.trans_le (integral_nonneg fun x => (d j x).le),fun y hy => ?_⟩
  let M := 2*K/y
  have pm : 0 < M := by unfold M; positivity
  let H := fun j x => min (f j x) (M * B x)
  have m (j) : AEStronglyMeasurable (H j) μ :=
    (a j).aestronglyMeasurable.inf (i.const_mul M).aestronglyMeasurable
  have bd (j x) : ‖H j x‖ ≤ M * B x := by
    rw [Real.norm_of_nonneg (le_min (d _ _).le (mul_pos pm (p x)).le)]
    exact min_le_right _ _
  have h : Tendsto (fun j => ∫ x, H j x ∂μ) atTop (𝓝 0) := by
    have ht (x) : Tendsto (fun j => H j x) atTop (𝓝 0) :=
      squeeze_zero (fun j => le_min (d _ _).le (mul_pos pm (p x)).le)
        (fun _ => min_le_left _ _) (l x)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x => M*B x) (Eventually.of_forall m)
      (Eventually.of_forall fun j => ae_of_all _ (bd j)) (i.const_mul M) (ae_of_all _ ht)
  filter_upwards [h.eventually_lt_const (half_pos hy)] with j hj
  have k : (∫ x, f j x ∂μ) ≤ ∫ x, H j x + g j x / M ∂μ := by
    apply integral_mono (a j) (((i.const_mul M).mono' (m j) (ae_of_all _ (bd j))).add
      ((b j).div_const _))
    intro x
    change f j x ≤ min (f j x) (M*B x) + g j x/M
    have pos := p x
    have w : 0 ≤ g j x := nonneg_of_mul_nonneg_right (by rw [← q]; exact sq_nonneg _) pos
    rcases le_total (f j x) (M*B x) with v|v
    · rw [min_eq_left v]
      exact le_add_of_nonneg_right (div_nonneg w pm.le)
    rw [min_eq_right v]
    apply le_add_of_nonneg_of_le (mul_pos pm pos).le
    rw [le_div_iff₀ pm]
    apply le_of_mul_le_mul_left _ pos
    rw [← q]
    linarith only [mul_le_mul_of_nonneg_left v (d j x).le]
  rw [integral_add ((i.const_mul M).mono' (m j) (ae_of_all _ (bd j))) ((b j).div_const _),
    integral_div] at k
  have r : K / M = y/2 := by unfold M; field_simp
  linarith only [hj,k,(div_le_div_of_nonneg_right (c j) pm.le).trans_eq r]

private theorem translated_endpoint (m w : Density n) (o : IsUnweightedSymmetric e)
    {d : BareExponents n} (h : based e d) (p : IsWeighted d) (q : 2*totalWeight d < e.α)
    {Z : ℕ → Space n} (hz : Tendsto (fun i => ‖Z i‖) atTop atTop) :
    Tendsto (fun i => value d (shifted m (Z i)) (shifted w (Z i))) atTop (𝓝 0) := by
  have u : 0 < totalWeight d := p
  obtain ⟨a,ha,a₁,a₂⟩ := vertex o (mul_nonneg zero_le_two d.hβ) (mul_nonneg zero_le_two d.hγ)
    (by rw [← mul_add]; exact q)
  let F := fun (c : BareExponents n) i x =>
    exp (logKernel c.toGlobal (shifted m (Z i)) (shifted w (Z i)) (x + (-Z i,-Z i)))
  let B := fun x => exp (logKernel e.toGlobal m w x)
  have I (c : BareExponents n) (i) : Integrable (F c i) (baseMeasure n) :=
    (SmoothDependence.frozen_integral c.toGlobal (shifted m (Z i))
      (shifted w (Z i))).1.comp_add_right (-Z i,-Z i)
  have J (c : BareExponents n) (i) :
      (∫ x, F c i x ∂baseMeasure n) = value c (shifted m (Z i)) (shifted w (Z i)) := by
    unfold F
    rw [integral_add_right_eq_self (μ := baseMeasure n)
      (fun x => exp (logKernel c.toGlobal (shifted m (Z i)) (shifted w (Z i)) x)) (-Z i,-Z i)]
    exact (SmoothDependence.frozen_integral _ _ _).2
  let R := fun (f : Density n) i (x : Space n) => log (f.val x)/n + log ‖x-Z i‖
  have formula (c : BareExponents n) (hc : based e c) (i) (x) :
      F c i x = exp (logKernel e.toGlobal m w x - c.β*R m i x.1 - c.γ*R w i x.2) := by
    unfold F
    rw [log_shift o hc]
    simp only [R,drift,logKernel,shifted,Prod.fst_add,Prod.snd_add,
      BareExponents.toGlobal_β,BareExponents.toGlobal_γ,o.1,o.2,zero_mul,
      neg_add_cancel_right,add_sub_add_right_eq_sub]
    simp only [sub_eq_add_neg]
  have t (f : Density n) (x : Space n) : Tendsto (fun i => R f i x) atTop atTop := by
    have p : Tendsto (fun i => ‖x-Z i‖) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [hz.eventually (eventually_ge_atTop (k+‖x‖))] with i hi
      linarith [norm_sub_norm_le (Z i) x,norm_sub_rev (Z i) x]
    apply tendsto_atTop.2
    intro k
    filter_upwards [(tendsto_log_atTop.comp p).eventually
      (eventually_ge_atTop (k-log (f.val x)/n))] with i hi
    exact sub_le_iff_le_add'.mp hi
  refine (square_escape (μ := baseMeasure n) (F d) (F a) B (sharpConst_pos a.toGlobal)
    (SmoothDependence.frozen_integral e.toGlobal m w).1 (fun _ => exp_pos _) (I d) (I a)
    (fun j => (J a j).trans_le (value_le _ _ _)) (fun _ _ => exp_pos _) ?_ ?_).congr (J d)
  · intro i x
    rw [formula d h,formula a ha,a₁,a₂,sq,← exp_add]
    unfold B
    rw [← exp_add]
    congr 1
    ring
  · intro x
    simp_rw [formula d h]
    apply tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro k
    let M := (logKernel e.toGlobal m w x-k)/totalWeight d
    filter_upwards [(t m x.1).eventually (eventually_ge_atTop M),
      (t w x.2).eventually (eventually_ge_atTop M)] with i hi hj
    have j : M * totalWeight d = logKernel e.toGlobal m w x-k := div_mul_cancel₀ _ u.ne'
    unfold totalWeight at j
    linarith only [j,mul_le_mul_of_nonneg_left hi d.hβ,mul_le_mul_of_nonneg_left hj d.hγ]

private theorem escape (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    {Z : ℕ → Space n} (hz : Tendsto (fun i => ‖Z i‖) atTop atTop)
    (x : Tendsto (fun i => tv (E i).p (F i) (shifted m (Z i))) atTop (𝓝 0))
    (y : Tendsto (fun i => tv (E i).q (G i) (shifted w (Z i))) atTop (𝓝 0)) :
    Tendsto (fun i => bianchiEgnellDeficit (E i) (F i) (G i)/totalWeight (E i)) atTop atTop := by
  let S := sharpConst e.toGlobal
  have ps : 0 < S := sharpConst_pos _
  apply tendsto_atTop.2
  intro k
  let L := slope e m w b - k*S
  let s := min (e.α/4) (S/(|L|+1))
  have p : 0 < s := lt_min (div_pos e.hα_pos (by norm_num)) (by positivity)
  have q : 2*s < e.α := by unfold s; linarith [min_le_left (e.α/4) (S/(|L|+1)),e.hα_pos]
  obtain ⟨A,a,a₁,a₂⟩ := vertex o p.le (le_refl 0) (by linarith)
  obtain ⟨B,c,c₁,c₂⟩ := vertex o (le_refl 0) p.le (by linarith)
  have j (d : BareExponents n) (hd : based e d) (w' : totalWeight d = s) :
      Tendsto (fun i => d.toGlobal.pairing (frozen (E i) d (F i) (G i))) atTop (𝓝 0) :=
    add_error (frozen_error d u (M := fun i => shifted m (Z i)) (W := fun i => shifted w (Z i)) x y)
      (translated_endpoint m w o hd (show 0 < totalWeight d from w'.symm ▸ p)
        (by rwa [w']) hz)
  have r := j A a (by rw [totalWeight,a₁,a₂,add_zero])
  have z := j B c (by rw [totalWeight,c₁,c₂,zero_add])
  refine (secant_lower C o h g t l u p a c a₁ a₂ c₁ c₂ r z (k := k) ?_).mono fun _ hi => hi.le
  change b*((0-S)/s)+(1-b)*((0-S)/s) < L
  have i : s*(|L|+1) ≤ S := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have m : (0-S)/s < L := by
    rw [div_lt_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs L) p.le]
  linarith only [m]

/-- Three alternatives for the unweighted profiles. For a fixed finite
displacement the sharp lower estimate holds at any speed of convergence
of the two densities. For centers escaping to infinity the deficit
divided by total weight diverges. At zero shift the distance vanishes. -/
theorem bare_theorem_5_profile_lower {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (E : ℕ → BareExponents n) (b : ℝ), 𝑩[e,E] → (∀ i, IsWeighted (E i)) →
      let T := fun i => (E i).β + (E i).γ
      Tendsto T atTop (𝓝 0) → Tendsto (fun i => (E i).β / T i) atTop (𝓝 b) →
      ∀ F G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, AEMeasurable (F i) volume ∧ AEMeasurable (G i) volume ∧
        (∀ᵐ x, 0 ≤ F i x) ∧ (∀ᵐ x, 0 ≤ G i x) ∧
        eLpNorm (F i) (ENNReal.ofReal (E i).p) volume = 1 ∧
        eLpNorm (G i) (ENNReal.ofReal (E i).q) volume = 1) →
      let D := fun i => bareMazurDistSq (E i) (F i) (G i)
      let Δ := fun i => bianchiEgnellDeficit (E i) (F i) (G i)
      let close := fun Z : ℕ → EuclideanSpace ℝ (Fin n) =>
        Tendsto (fun i => ∫ x, |F i x ^ (E i).p - m (x+Z i)|) atTop (𝓝 0) ∧
        Tendsto (fun i => ∫ x, |G i x ^ (E i).q - w (x+Z i)|) atTop (𝓝 0)
      (∀ Z, close Z → Tendsto (fun i => ‖Z i‖) atTop atTop →
        Tendsto (fun i => Δ i / T i) atTop atTop) ∧
      (∀ (v : EuclideanSpace ℝ (Fin n)) (r : ℝ), close (fun _ => -(r • v)) →
        Tendsto D atTop (𝓝 (𝑻[n,m,w,v] r)) ∧
        (∀ k < b*𝑳[n,m,v] r + (1-b)*𝑳[n,w,v] r, ∀ᶠ i in atTop, k < Δ i / T i) ∧
        (‖v‖ = 1 → 0 < r → ∀ k < 𝑸[n,m,w,v,b] r, ∀ᶠ i in atTop, k < Δ i / D i / T i)) := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    m.mass,w.mass,?_⟩
  intro E b h g T t l F G u D Δ close
  refine ⟨fun Z z hz => escape C o (E := E) h g t l (F := F) (G := G) u hz z.1 z.2,?_⟩
  intro v r z
  obtain ⟨i,j⟩ := finite_shift_lower C o (E := E) h g t l (F := F) (G := G) u v r z.1 z.2
  refine ⟨i,j,?_⟩
  intro hv hr k hk
  have d := cost_bounds C.cm C.pm C.pw C.rm C.rw v r
    (by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]; exact hr)
  exact finite_ratio d.1 i j hk

/-! ## Compactness on the base orbit at every order -/

open TwoSlot (distanceSq_dilate)
open TwoSlot.Physical (positive_dilate)
open SmoothDependence (optimizers optimizers_ne PositiveUnit)

private theorem base_distance (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (f i) (g i))
    (d : Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => distanceSq e.toGlobal (frozen (E i) e (f i) (g i))) atTop (𝓝 0) := by
  obtain ⟨c,_,p,_,b⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg e
  have a := (SmallWeightAndStrip.base_maximizing o h t u d).div_const c
  rw [zero_div] at a
  refine squeeze_zero (fun i => ?_) (fun i => ?_) a
  · exact (SmoothDependence.physical_bounds (inputs_global (repower_unit (u i) e).1)).2.1.1
  · obtain ⟨l,m,v,w,z,k⟩ := (repower_unit (u i) e).1
    have r := (b _ _ l m z k v w).1
    rw [BareBridge.bareMazurDistSq_eq_smooth] at r
    exact (le_div_iff₀ p).mpr ((mul_comm ..).le.trans r)

private theorem dilate_repower {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) {f : Space n → ℝ} (hf : ∀ᵐ x, 0 ≤ f x) :
    repower p q (fun x => ρ ^ ((n:ℝ)/p) * f (ρ • x)) =ᵐ[volume]
      fun x => ρ ^ ((n:ℝ)/q) * repower p q f (ρ • x) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space n))
    hρ.ne').ae hf] with x hx
  unfold repower
  rw [mul_rpow (rpow_nonneg hρ.le _) hx,← rpow_mul hρ.le,
    show (n:ℝ)/p*(p/q) = n/q by field_simp]

private theorem normalize_base (C : Center e m w) {d : BareExponents n}
    {f g : Space n → ℝ} (u : unitInputs d f g) {ε : ℝ} (p : 0 < ε) :
    ∃ (F G : Space n → ℝ) (z : Space n), unitInputs d F G ∧
      bianchiEgnellDeficit d F G = bianchiEgnellDeficit d f g ∧
      bareMazurDistSq d F G = bareMazurDistSq d f g ∧
      cost e.toGlobal (frozen d e F G) (inputs e.toGlobal (shifted m z) (shifted w z)) ≤
        distanceSq e.toGlobal (frozen d e f g) + ε := by
  let Y := frozen d e f g
  have b : distanceSq e.toGlobal Y < distanceSq e.toGlobal Y + ε := lt_add_of_pos_right _ p
  obtain ⟨_,⟨H,hH,rfl⟩,i⟩ := exists_lt_of_csInf_lt ((optimizers_ne e.toGlobal).image _) b
  obtain ⟨ρ,hρ,z,_,l,k⟩ := same_orbit (e := e) hH (extremal_of_value C.opt)
  let X := dilatePair d.toGlobal ρ (f,g)
  have t : PositiveUnit d.toGlobal X :=
    positive_dilate hρ ⟨inputs_global u,u.2.2.1.and u.2.2.2.1⟩
  obtain ⟨a,c,j,r⟩ := (unitPair_iff_eLpNorm_eq_one d X.1 X.2).mp t.1
  refine ⟨X.1,X.2,z,⟨a,c,t.2.mono (fun _ h => h.1),t.2.mono (fun _ h => h.2),j,r⟩,?_,?_,?_⟩
  · rw [BareBridge.bianchiEgnellDeficit_eq_smooth,BareBridge.bianchiEgnellDeficit_eq_smooth]
    change SmoothDependence.deficit d.toGlobal (dilatePair d.toGlobal ρ (f,g)) = _
    rw [SmoothDependence.deficit,pairing_dilate _ hρ]
    rfl
  · rw [BareBridge.bareMazurDistSq_eq_smooth,BareBridge.bareMazurDistSq_eq_smooth]
    exact distanceSq_dilate _ hρ (f,g)
  · let V := inputs e.toGlobal (shifted m z) (shifted w z)
    let W := dilatePair e.toGlobal ρ H
    have h₁ : V.1 =ᵐ[volume] W.1 := by
      filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae l] with x hx
      simp only [add_sub_cancel_right] at hx
      exact hx
    have h₂ : V.2 =ᵐ[volume] W.2 := by
      filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae k] with x hx
      simp only [add_sub_cancel_right] at hx
      exact hx
    have t₁ : (frozen d e X.1 X.2).1 =ᵐ[volume] (dilatePair e.toGlobal ρ Y).1 :=
      dilate_repower d.p_pos e.p_pos hρ u.2.2.1
    have t₂ : (frozen d e X.1 X.2).2 =ᵐ[volume] (dilatePair e.toGlobal ρ Y).2 :=
      dilate_repower d.q_pos e.q_pos hρ u.2.2.2.1
    rw [cost_congr _ _ h₁ h₂,cost_symm,cost_congr _ _ t₁ t₂,cost_symm]
    unfold W
    rw [cost_dilate _ hρ]
    exact i.le

private theorem sqrt_tv {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : 0 < δ) :
    |x-y| ≤ δ*(x+y) + 1/δ*(√x-√y)^2 := by
  rw [← sq_sqrt hx,← sq_sqrt hy,sqrt_sq (sqrt_nonneg _),sqrt_sq (sqrt_nonneg _)]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ p
    rw [mul_neg,mul_add,← mul_assoc δ (1/δ),mul_one_div_cancel p.ne']
    nlinarith only [sq_nonneg (δ*√x+(√x-√y)),sq_nonneg (δ*√y+(√x-√y)),
      sq_nonneg (δ*√x),sq_nonneg (δ*√y)]
  · apply le_of_mul_le_mul_left _ p
    rw [mul_add,← mul_assoc δ (1/δ),mul_one_div_cancel p.ne']
    nlinarith only [sq_nonneg (δ*√x-(√x-√y)),sq_nonneg (δ*√y-(√x-√y)),
      sq_nonneg (δ*√x),sq_nonneg (δ*√y)]

private theorem tv_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f : Space n → ℝ}
    (hf : UnitLp volume p f) (z : ∀ᵐ x, 0 ≤ f x)
    (i : MemLp (repower p q f) (ENNReal.ofReal q) volume) (m : Density n)
    {δ : ℝ} (pd : 0 < δ) :
    tv p f m ≤ 2*δ + 1/δ*mazurDistSq volume q (repower p q f) (m.input q) := by
  have r : Integrable (fun x => ‖f x‖ ^ p) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hf.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  let W := fun x => ‖mazur q (repower p q f x) - mazur q (m.input q x)‖^2
  have a : Integrable W := sq_int hq i (m.unit hq).1
  have l : tv p f m ≤ ∫ x, δ*(‖f x‖^p + m.val x) + 1/δ*W x := by
    apply integral_mono_ae (difference_int hp hf.1 z m) (((r.fun_add m.int).const_mul _).add
      (a.const_mul _))
    filter_upwards [z,m.pos] with x hx hy
    have k : repower p q f x = (f x ^ p)^(1/q) := by
      rw [repower,← rpow_mul hx,mul_one_div]
    change |f x ^ p - m.val x| ≤ δ*(‖f x‖^p + m.val x) + 1/δ * W x
    unfold W
    rw [k,Density.input,Real.norm_of_nonneg hx,mazur_density hq hy.le,
      mazur_density hq (rpow_nonneg hx _),Real.norm_eq_abs,sq_abs]
    exact sqrt_tv (rpow_nonneg hx _) hy.le pd
  have j : (∫ x, ‖f x‖ ^ p) = 1 := hf.2
  rw [integral_add ((r.fun_add m.int).const_mul _) (a.const_mul _),
    integral_const_mul,integral_const_mul,integral_add r m.int,j,m.mass] at l
  rwa [show δ*(1+1) = 2*δ by ring] at l

private theorem profile (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (f i) (g i))
    (d : Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    ∃ (F G : ℕ → Space n → ℝ) (Z : ℕ → Space n),
      (∀ i, unitInputs (E i) (F i) (G i)) ∧
      (∀ i, bianchiEgnellDeficit (E i) (F i) (G i) = bianchiEgnellDeficit (E i) (f i) (g i)) ∧
      (∀ i, bareMazurDistSq (E i) (F i) (G i) = bareMazurDistSq (E i) (f i) (g i)) ∧
      Tendsto (fun i => tv (E i).p (F i) (shifted m (Z i))) atTop (𝓝 0) ∧
      Tendsto (fun i => tv (E i).q (G i) (shifted w (Z i))) atTop (𝓝 0) := by
  choose F G Z a b c r using fun i => normalize_base C (u i)
    (show 0 < 1/((i:ℝ)+1) by positivity)
  have t' := (base_distance o h t u d).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [zero_add] at t'
  let x := fun i => tv (E i).p (F i) (shifted m (Z i))
  let y := fun i => tv (E i).q (G i) (shifted w (Z i))
  have px (i) : 0 ≤ x i := integral_nonneg fun _ => abs_nonneg _
  have py (i) : 0 ≤ y i := integral_nonneg fun _ => abs_nonneg _
  have l : Tendsto (fun i => x i + y i) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun k hk => Eventually.of_forall fun i =>
      hk.trans_le (add_nonneg (px i) (py i)),fun k hk => ?_⟩
    let δ := k/8
    have p : 0 < δ := by unfold δ; positivity
    have t := t'.const_mul (1/δ)
    rw [mul_zero] at t
    filter_upwards [t.eventually_lt_const (half_pos hk)] with i hi
    have f := unit_slots (inputs_global (a i))
    have g := inputs_global (repower_unit (a i) e).1
    have j := tv_bound (E i).p_pos e.p_pos f.1 (a i).2.2.1 g.1 (shifted m (Z i)) p
    have k' := tv_bound (E i).q_pos e.q_pos f.2 (a i).2.2.2.1 g.2.1 (shifted w (Z i)) p
    have v := mul_le_mul_of_nonneg_left (r i) (one_div_pos.mpr p).le
    change x i + y i < k
    apply (add_le_add j k').trans_lt
    change 1/δ * (_ + _) ≤ _ at v
    have eq : 4*δ = k/2 := by unfold δ; ring
    linarith! only [eq,v,hi]
  exact ⟨F,G,Z,a,b,c,squeeze_zero px (fun i => le_add_of_nonneg_right (py i)) l,
    squeeze_zero py (fun i => le_add_of_nonneg_left (px i)) l⟩

private theorem translated_tv (C : Center e m w) {Z : ℕ → Space n} {z : Space n}
    (h : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun i => ∫ x, |m.val (x+Z i) - m.val (x+z)|) atTop (𝓝 0) := by
  let F := fun i x => m.val (x+Z i)
  let B := fun x => m.val (x+z)
  have i (j) : Integrable (F j) := m.int.comp_add_right _
  have b : Integrable B := m.int.comp_add_right _
  have l : Tendsto (fun i => ∫ x, min (F i x) (B x)) atTop (𝓝 (∫ x, B x)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun j => (i j).aestronglyMeasurable.inf b.aestronglyMeasurable)
      (Eventually.of_forall fun j => ae_of_all _ fun x => ?_) b (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (le_min (C.pm _).le (C.pm _).le)]
      exact min_le_right _ _
    · have t := (C.cm.tendsto (x+z)).comp (h.const_add x)
      simpa only [min_self,F,B,Function.comp_def] using t.min (tendsto_const_nhds (x := m.val (x+z)))
  have a : (∫ x, B x) = 1 := (integral_add_right_eq_self m.val z).trans m.mass
  rw [a] at l
  have k := (l.const_mul 2).const_sub 2
  rw [mul_one,sub_self] at k
  refine k.congr fun j => ?_
  have g : (∫ x, F j x) = 1 := (integral_add_right_eq_self m.val (Z j)).trans m.mass
  have r : Integrable (fun x => min (F j x) (B x)) := (i j).inf b
  conv_lhs => lhs; rw [show (2:ℝ) = (∫ x, F j x)+(∫ x, B x) by rw [g,a]; norm_num]
  rw [← integral_add (i j) b,← integral_const_mul,← integral_sub _ (r.const_mul _)]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [F,B]
    rcases le_total (m.val (x+Z j)) (m.val (x+z)) with t|t
    · rw [min_eq_left t,abs_of_nonpos (sub_nonpos.mpr t)]
      ring
    rw [min_eq_right t,abs_of_nonneg (sub_nonneg.mpr t)]
    ring
  exact (i j).add b

private theorem tv_limit (C : Center e m w)
    {Z : ℕ → Space n} {z : Space n} (h : Tendsto Z atTop (𝓝 z))
    {F : ℕ → Space n → ℝ} {p : ℕ → ℝ} (hp : ∀ i, 0 < p i)
    (i : ∀ j, MemLp (F j) (ENNReal.ofReal (p j)) volume) (q : ∀ j, ∀ᵐ x, 0 ≤ F j x)
    (l : Tendsto (fun j => tv (p j) (F j) (shifted m (Z j))) atTop (𝓝 0)) :
    Tendsto (fun j => tv (p j) (F j) (shifted m z)) atTop (𝓝 0) := by
  have k := l.add (translated_tv C h)
  rw [zero_add] at k
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_) k
  have a := difference_int (hp j) (i j) (q j) (shifted m (Z j))
  have b : Integrable (fun x => |m.val (x+Z j) - m.val (x+z)|) :=
    ((shifted m (Z j)).int.sub (shifted m z).int).abs
  unfold tv
  rw [← integral_add a b]
  exact integral_mono (difference_int (hp j) (i j) (q j) _) (a.add b)
    fun x => abs_sub_le _ (m.val (x+Z j)) _

/-! ## A sharp lower bound away from the dilation orbit -/

private theorem rotate_pin (C : Center e m w) {u v : Space n} (h : ‖u‖ = ‖v‖) (r : ℝ) :
    pin m.val u r = pin m.val v r := by
  let T := (ℝ ∙ (u-v))ᗮ.reflection
  have j : T u = v := Submodule.reflection_sub h
  unfold pin
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun x => m.val x * log (‖x+r • v‖ / ‖x‖))]
  have k (x) : m.val (T x) = m.val x := C.rm.1 (T.norm_map _)
  simp only [← j,← map_smul,← map_add,T.norm_map,k]

private theorem rotate_at (C : Center e m w) {u v : Space n} (h : ‖u‖ = ‖v‖) (r d : ℝ) :
    transAt m.val u r d = transAt m.val v r d := by
  let T := (ℝ ∙ (u-v))ᗮ.reflection
  have j : T u = v := Submodule.reflection_sub h
  unfold transAt
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun x => (√(m.val (x-r • v))-√(dilation m.val d x))^2)]
  have k (x) : m.val (T x) = m.val x := C.rm.1 (T.norm_map _)
  simp only [dilation,← j,← map_smul,← map_sub,k]

private theorem rotate_quotient (C : Center e m w) {u v : Space n}
    (h : ‖u‖ = ‖v‖) (b r : ℝ) :
    q_w m.val w.val u b r = q_w m.val w.val v b r := by
  unfold q_w transCost
  simp_rw [rotate_pin C h,rotate_pin (swap_center C) h,rotate_at C h,rotate_at (swap_center C) h]

private theorem distance_zero (_C : Center e m w) (v : Space n) :
    transCost m.val w.val v 0 = 0 := by
  refine le_antisymm ?_ (SmallWeightAndStrip.transCost_nonneg ..)
  suffices transCost m.val w.val v 0 ≤ transAt m.val v 0 1 + transAt w.val v 0 1 by
    simpa [transAt,dilation] using this
  refine csInf_le ⟨0,?_⟩ ⟨1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  rintro _ ⟨r,_,rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem compact_centers {Z : ℕ → Space n}
    (a : ¬Tendsto (fun i => ‖Z i‖) atTop atTop) :
    ∃ (z : Space n) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧ Tendsto (Z ∘ φ) atTop (𝓝 z) := by
  rw [tendsto_atTop] at a
  obtain ⟨R,h⟩ := not_forall.mp a
  have j : ∃ᶠ i in atTop, Z i ∈ Metric.closedBall (0 : Space n) R := by
    apply (not_eventually.mp h).mono
    intro i hi
    exact mem_closedBall_zero_iff.mpr (le_of_not_ge hi)
  obtain ⟨z,_,φ,l,t⟩ := (isCompact_closedBall _ _).tendsto_subseq' j
  exact ⟨z,φ,l.tendsto_atTop,t⟩

private theorem annulus_profile (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    {Z : ℕ → Space n} {z : Space n} (hz : Tendsto Z atTop (𝓝 z))
    (x : Tendsto (fun i => tv (E i).p (F i) (shifted m (Z i))) atTop (𝓝 0))
    (y : Tendsto (fun i => tv (E i).q (G i) (shifted w (Z i))) atTop (𝓝 0))
    {δ : ℝ} (pd : 0 < δ) (d : ∀ i, δ ≤ bareMazurDistSq (E i) (F i) (G i))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    {U : ℝ}
    (hk : ∀ r > 0, transCost m.val w.val v r ≤ U → k < q_w m.val w.val v b r)
    (cap : ∀ i, bareMazurDistSq (E i) (F i) (G i) ≤ U) :
    ∀ᶠ i in atTop, k < bianchiEgnellDeficit (E i) (F i) (G i) /
      bareMazurDistSq (E i) (F i) (G i) / totalWeight (E i) := by
  let r := ‖z‖
  let a := r⁻¹ • (-z)
  have eq : -(r • a) = z := by
    by_cases j : z = 0
    · simp [r,a,j]
    rw [show r • a = -z from smul_inv_smul₀ (norm_ne_zero_iff.mpr j) _,neg_neg]
  have X := tv_limit C hz (p := fun i => (E i).p) (F := F)
    (fun _ => BareExponents.p_pos _) (fun i => (inputs_global (u i)).1)
    (fun i => (u i).2.2.1) x
  have Y := tv_limit (swap_center C) hz (p := fun i => (E i).q) (F := G)
    (fun _ => BareExponents.q_pos _) (fun i => (inputs_global (u i)).2.1)
    (fun i => (u i).2.2.2.1) y
  obtain ⟨i,j⟩ := finite_shift_lower C o h g t l u a r (by rw [eq]; exact X)
    (by rw [eq]; exact Y)
  have p := pd.trans_le (ge_of_tendsto i (Eventually.of_forall d))
  have pr : 0 < r := (norm_nonneg z).lt_of_ne fun hr => by
    rw [show r = 0 from hr.symm,distance_zero C] at p
    exact lt_irrefl _ p
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_pos.mpr pr).le]
    exact inv_mul_cancel₀ pr.ne'
  apply finite_ratio p i j
  change k < q_w m.val w.val a b r
  rw [rotate_quotient C (ha.trans hv.symm)]
  apply hk r pr
  have b' := le_of_tendsto i (Eventually.of_forall cap)
  unfold transCost at b' ⊢
  simp_rw [rotate_at C (ha.trans hv.symm),rotate_at (swap_center C) (ha.trans hv.symm)] at b'
  exact b'

private theorem annulus_no_bad (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {f g' : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (f i) (g' i))
    {δ : ℝ} (pd : 0 < δ) (d : ∀ i, δ ≤ bareMazurDistSq (E i) (f i) (g' i))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    {U : ℝ}
    (hk : ∀ r > 0, transCost m.val w.val v r ≤ U → k < q_w m.val w.val v b r)
    (cap : ∀ i, bareMazurDistSq (E i) (f i) (g' i) ≤ U)
    (bad : ∀ i, bianchiEgnellDeficit (E i) (f i) (g' i) /
      bareMazurDistSq (E i) (f i) (g' i) / totalWeight (E i) ≤ k) : False := by
  let Δ := fun i => bianchiEgnellDeficit (E i) (f i) (g' i)
  let D := fun i => bareMazurDistSq (E i) (f i) (g' i)
  have pt (i) : 0 < totalWeight (E i) := g i
  have le (i) : Δ i / totalWeight (E i) ≤ |k| * 8 := by
    have a : D i ≤ 8 := by
      unfold D
      rw [BareBridge.bareMazurDistSq_eq_smooth]
      exact (SmoothDependence.physical_bounds (inputs_global (u i))).2.1.2
    have j : Δ i / D i / totalWeight (E i) ≤ |k| := (bad i).trans (le_abs_self _)
    rw [div_right_comm,div_le_iff₀ (pd.trans_le (d i))] at j
    exact j.trans (mul_le_mul_of_nonneg_left a (abs_nonneg _))
  have a : Tendsto Δ atTop (𝓝 0) := by
    have r := t.const_mul (|k| * 8)
    rw [mul_zero] at r
    exact squeeze_zero (fun i => SmallWeightAndStrip.deficit_nonneg (u i))
      (fun i => (div_le_iff₀ (pt i)).mp (le i)) r
  obtain ⟨F,G,Z,unit,V,W,x,y⟩ := profile C o h t u a
  have ne : ¬ Tendsto (fun i => ‖Z i‖) atTop atTop := by
    intro hz
    obtain ⟨i,hi⟩ := ((escape C o h g t l unit hz x y).eventually
      (eventually_gt_atTop (|k| * 8))).exists
    rw [V] at hi
    exact (le i).not_gt hi
  obtain ⟨z,φ,j,r⟩ := compact_centers ne
  obtain ⟨i,hi⟩ := (annulus_profile C o (E := E ∘ φ) (F := F ∘ φ) (G := G ∘ φ)
    (fun i => h _) (fun i => g _) (t.comp j) (l.comp j) (fun i => unit _) r (x.comp j)
    (y.comp j) pd (fun i => by simp only [Function.comp_apply,W]; exact d _) hv hk
    (fun i => by simp only [Function.comp_apply,W]; exact cap _)).exists
  simp only [Function.comp_apply,V,W] at hi
  exact (bad _).not_gt hi

private theorem annulus_lower (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    {U : ℝ}
    (hk : ∀ r > 0, transCost m.val w.val v r ≤ U → k < q_w m.val w.val v b r) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ f g, unitInputs (E i) f g → δ ≤ bareMazurDistSq (E i) f g →
      bareMazurDistSq (E i) f g ≤ U → k < bianchiEgnellDeficit (E i) f g / bareMazurDistSq (E i) f g / totalWeight (E i) := by
  by_contra! H
  choose φ j f g' u d cap b using frequently_atTop.mp H
  have r : Tendsto φ atTop atTop := tendsto_atTop_mono j tendsto_id
  exact annulus_no_bad C o (E := E ∘ φ) (fun _ => h _) (fun _ => g _) (t.comp r)
    (l.comp r) (f := f) (g' := g') u pd d hv hk cap b

private theorem away_lower (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    (hk : k < sInf (q_w m.val w.val v b '' Ioi 0)) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ f g, unitInputs (E i) f g → δ ≤ bareMazurDistSq (E i) f g →
      k < bianchiEgnellDeficit (E i) f g / bareMazurDistSq (E i) f g / totalWeight (E i) := by
  have s (r : ℝ) (pr : 0 < r) (_ : transCost m.val w.val v r ≤ 8) :
      k < q_w m.val w.val v b r := by
    refine hk.trans_le (csInf_le ⟨0,?_⟩ ⟨r,pr,rfl⟩)
    rintro _ ⟨j,_,rfl⟩
    exact pin_lower C v b (split_bounds g l) j
  filter_upwards [annulus_lower C o h g t l hv s pd] with i hi
  intro f g' u d
  apply hi _ _ u d
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  exact (SmoothDependence.physical_bounds (inputs_global u)).2.1.2

private theorem away_infimum (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {ε : ℝ} (p : 0 < ε) :
    let G := sInf (q_w m.val w.val v b '' Ioi 0)
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      (ratios (E i) (Ici δ)).Nonempty ∧
      |sInf (ratios (E i) (Ici δ)) / totalWeight (E i) - G| < ε := by
  intro G
  obtain ⟨_,⟨r,hr,rfl⟩,a⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image _)
    (show sInf (q_w m.val w.val v b '' Ioi 0) < G + ε from lt_add_of_pos_right _ p)
  obtain ⟨u,q,d,z⟩ := test_limit C o h g t l hv hr
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds q.1)] with δ pd hd
  change 0 < δ at pd
  have lo := away_lower C o h g t l hv (show G - ε/2 < G by linarith) pd
  filter_upwards [lo,d.eventually_const_lt hd,z.eventually_lt_const a] with i j hi hi'
  have pt : 0 < totalWeight (E i) := g i
  let S := ratios (E i) (Ici δ)
  let X := test (E i) m w v r
  have l : bianchiEgnellDeficit (E i) X.1 X.2 / bareMazurDistSq (E i) X.1 X.2 ∈ S :=
    ⟨_,_,u i,pd.trans hi,hi.le,rfl⟩
  have ne : S.Nonempty := ⟨_,l⟩
  have bb : BddBelow S := ⟨0,fun _ hx => (SmallWeightAndStrip.ratio_bounds hx).1⟩
  refine ⟨ne,abs_lt.mpr ⟨?_,sub_lt_iff_lt_add'.mpr
    ((div_le_div_of_nonneg_right (csInf_le bb l) pt.le).trans_lt hi')⟩⟩
  have a : G - ε/2 ≤ sInf S / totalWeight (E i) := by
    rw [le_div_iff₀ pt]
    apply le_csInf ne
    rintro _ ⟨f,g,k,_,x,rfl⟩
    exact (lt_div_iff₀ pt).mp (j f g k x) |>.le
  linarith

/-- The infimum over nonnegative pairs outside the δ-neighborhood
in squared Mazur distance has iterated limit G when the weights tend
to zero first and then δ tends to zero. -/
theorem bare_theorem_5_exterior_limit {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
      ∀ (E : ℕ → BareExponents n) (b : ℝ), 𝑩[e,E] → (∀ i, IsWeighted (E i)) →
      let T := fun i => (E i).β + (E i).γ
      let G := sInf (𝑸[n,m,w,v,b] '' Ioi 0)
      Tendsto T atTop (𝓝 0) → Tendsto (fun i => (E i).β / T i) atTop (𝓝 b) →
      0 < G ∧ ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
        (𝑹[E i] (Ici δ)).Nonempty ∧ |sInf (𝑹[E i] (Ici δ)) / T i - G| < ε := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    m.mass,w.mass,?_⟩
  intro v hv E b h g T G t l
  obtain ⟨_,p,u⟩ := inf_pos C o
  exact ⟨p.trans_le (u v hv b (split_bounds g l)),fun _ he =>
    away_infimum C o (E := E) h g t l hv he⟩

/-! ## Moving the phases to the base

The excess of the weighted modulus integrand over the base integrand
is bounded by two fixed endpoint integrands times the weights. Since
the complex directions agree pointwise, the absolute difference of
the two integrands is exactly the difference of the moduli in absolute
value. This gives a transfer estimate without changing the Mazur vectors.
-/

open ComplexExt (unitPhase unitPhase_norm unitPhase_mul_norm swFunctionalComplex
  complex_deficit_decomp swProd_complex_integrable_of_memLp)
open private unit_of_norm unit_norm from HlsLean.Foundations.PowerSharpnessAllOrders

private def modulus (f : Space n → ℂ) (x : Space n) := ‖f x‖
private def preserve (p q : ℝ) (f : Space n → ℂ) (x : Space n) :=
  unitPhase (f x) * (repower p q (modulus f) x : ℂ)

private theorem preserve_abs (p q : ℝ) (f : Space n → ℂ) (x : Space n) :
    ‖preserve p q f x‖ = repower p q (modulus f) x := by
  rw [preserve,norm_mul,unitPhase_norm,one_mul,Complex.norm_real]
  exact Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)

private theorem preserve_same {p : ℝ} (hp : 0 < p) (f : Space n → ℂ) :
    preserve p p f = f := by
  funext x
  rw [preserve,repower,div_self hp.ne',rpow_one]
  exact unitPhase_mul_norm _

private theorem preserve_vector {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : Space n → ℂ) (x : Space n) :
    mazur q (preserve p q f x) = mazur p (f x) := by
  have r (p : ℝ) (hp : 0 < p) (z : ℂ) : mazur p z = (‖z‖^(p/2) : ℝ) • unitPhase z := by
    by_cases h : z = 0
    · subst z
      simp [mazur,Stability.radial,zero_rpow (half_pos hp).ne']
    have y := norm_pos_iff.mpr h
    have i : z = ‖z‖ • unitPhase z := by rw [Complex.real_smul,mul_comm,unitPhase_mul_norm]
    change ‖z‖^(p/2-1) • z = _
    conv_lhs => rhs; rw [i]
    rw [smul_smul,← rpow_add_one y.ne',sub_add_cancel]
  rw [r p hp]
  change ‖preserve p q f x‖^(q/2-1) • preserve p q f x = _
  rw [preserve_abs]
  have t : preserve p q f x = repower p q (modulus f) x • unitPhase (f x) := by
    rw [Complex.real_smul,mul_comm]; rfl
  rw [t,smul_smul]
  by_cases y : f x = 0
  · simp [modulus,repower,y,zero_rpow (half_pos hp).ne',zero_rpow (div_pos hp hq).ne']
  have a : 0 < repower p q (modulus f) x := rpow_pos_of_pos (norm_pos_iff.mpr y) _
  rw [← rpow_add_one a.ne',sub_add_cancel,repower,modulus,← rpow_mul (norm_nonneg _),
    show p/q*(q/2) = p/2 by field_simp]

private theorem unit_modulus {f g : Space n → ℂ} (u : unitSphere e f g) :
    unitInputs e (modulus f) (modulus g) := by
  refine ⟨u.1.norm,u.2.1.norm,ae_of_all _ fun _ => norm_nonneg _,
    ae_of_all _ fun _ => norm_nonneg _,?_,?_⟩
  · rw [show modulus f = fun x => ‖f x‖ from rfl,eLpNorm_norm,u.2.2.1]
  · rw [show modulus g = fun x => ‖g x‖ from rfl,eLpNorm_norm,u.2.2.2]

private theorem unit_preserve {f g : Space n → ℂ} (u : unitSphere e f g) (d : BareExponents n) :
    unitSphere d (preserve e.p d.p f) (preserve e.q d.q g) := by
  obtain ⟨i,j,_,_,l,k⟩ := (repower_unit (unit_modulus u) d).1
  have a {p q : ℝ} {f : Space n → ℂ} (h : AEMeasurable f volume)
      (b : AEMeasurable (repower p q (modulus f)) volume) : AEMeasurable (preserve p q f) volume :=
    (ComplexExt.measurable_unitPhase.comp_aemeasurable h).mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable b)
  refine ⟨a u.1 i,a u.2.1 j,?_,?_⟩
  · rw [← eLpNorm_norm]
    simp_rw [preserve_abs]; exact l
  · rw [← eLpNorm_norm]
    simp_rw [preserve_abs]; exact k

private theorem modulus_le {f g : Space n → ℂ} (u : unitSphere e f g) :
    bianchiEgnellDeficit e (modulus f) (modulus g) ≤ complexDeficit e f g := by
  have a := (unit_of_norm e.p_pos u.1 u.2.2.1).1
  have b := (unit_of_norm e.q_pos u.2.1 u.2.2.2).1
  obtain ⟨h,_,p⟩ := complex_deficit_decomp e a b u.2.2.1 u.2.2.2
  exact (le_add_of_nonneg_right p).trans_eq h.symm

private def phaseKernel (d a : BareExponents n) (f g : Space n → ℂ)
    (x : Space n × Space n) :=
  preserve d.p a.p f x.1 * (swKernel n a.α a.β a.γ x.1 x.2 : ℂ) * preserve d.q a.q g x.2

private def absKernel (d a : BareExponents n) (f g : Space n → ℂ) :=
  SmoothDependence.kernelPair a.toGlobal (frozen d a (modulus f) (modulus g))

private theorem phase_factor (d a : BareExponents n) (f g : Space n → ℂ) (x) :
    phaseKernel d a f g x = unitPhase (f x.1)*unitPhase (g x.2) *
      (absKernel d a f g x : ℂ) ∧ ‖phaseKernel d a f g x‖ = absKernel d a f g x := by
  have l : phaseKernel d a f g x = unitPhase (f x.1)*unitPhase (g x.2) *
      (absKernel d a f g x : ℂ) := by
    simp only [phaseKernel,preserve,swKernel,absKernel,frozen,SmoothDependence.kernelPair,
      OddReflection.riesz,BareExponents.toGlobal_β,BareExponents.toGlobal_α,
      BareExponents.toGlobal_γ,show -((n:ℝ)-a.α) = -n+a.α by ring,Complex.ofReal_mul]
    ring
  have j : 0 ≤ absKernel d a f g x := by
    simp only [absKernel,frozen,SmoothDependence.kernelPair,OddReflection.riesz,repower,modulus]
    positivity
  exact ⟨l,by rw [l,norm_mul,norm_mul,unitPhase_norm,unitPhase_norm,
    one_mul,one_mul,Complex.norm_real,Real.norm_of_nonneg j]⟩

private theorem phase_transfer (o : IsUnweightedSymmetric e) {d A B : BareExponents n} {s : ℝ}
    (h : based e d) (a : based e A) (c : based e B)
    (a₁ : A.β = s) (a₂ : A.γ = 0) (c₁ : B.β = 0) (c₂ : B.γ = s)
    (p : 0 < s) (l : totalWeight d ≤ s) {f g : Space n → ℂ} (u : unitSphere d f g) :
    s * (sharpConst e.toGlobal -
      ‖swFunctionalComplex e (preserve d.p e.p f) (preserve d.q e.q g)‖) ≤
    2*s * (sharpConst e.toGlobal - ‖swFunctionalComplex d f g‖) +
      2*d.β*sharpConst A.toGlobal + 2*d.γ*sharpConst B.toGlobal := by
  let F := fun v => absKernel d v f g
  let J := fun v => phaseKernel d v f g
  let μ := baseMeasure n
  have i (v) : Integrable (J v) μ := by
    obtain ⟨m,n,r,t⟩ := unit_preserve u v
    exact swProd_complex_integrable_of_memLp v (unit_of_norm v.p_pos m r).1
      (unit_of_norm v.q_pos n t).1
  have j (v) : Integrable (F v) μ := (i v).norm.congr
    (ae_of_all _ fun x => (phase_factor d v f g x).2)
  have k (v : BareExponents n) : (∫ x, F v x ∂μ) ≤ sharpConst v.toGlobal := by
    have z := inputs_global (repower_unit (unit_modulus u) v).1
    exact (pairing_eq_integral_prod _ z.1 z.2.1).symm.trans_le
      ((le_abs_self _).trans (abs_pairing_le_sharpConst_unit _ z))
  have t : (∫ x, s * ‖J d x-J e x‖ ∂μ) ≤
      ∫ x, s*F e x - s*F d x + 2*d.β*F A x + 2*d.γ*F B x ∂μ := by
    apply integral_mono_ae (((i d).sub (i e)).norm.const_mul _)
      (((((j e).const_mul s).sub ((j d).const_mul s)).add
        ((j A).const_mul _)).add ((j B).const_mul _))
    filter_upwards [chord_pointwise o h a c a₁ a₂ c₁ c₂ p l (unit_modulus u)] with x hx
    change s * ‖J d x-J e x‖ ≤ s*F e x - s*F d x + 2*d.β*F A x + 2*d.γ*F B x
    have eq : ‖J d x-J e x‖ = |F d x-F e x| := by
      unfold J F
      rw [(phase_factor d d f g x).1,(phase_factor d e f g x).1,← mul_sub,
        norm_mul,norm_mul,unitPhase_norm,unitPhase_norm,one_mul,one_mul,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have nn (v) : 0 ≤ F v x := (norm_nonneg _).trans_eq (phase_factor d v f g x).2
    change s * F d x ≤ (s-totalWeight d)*F e x + d.β*F A x + d.γ*F B x at hx
    rw [eq,show s * |F d x - F e x| = |s*(F d x - F e x)| by rw [abs_mul,abs_of_pos p],abs_le]
    constructor
    · linarith only [mul_nonneg d.hβ (nn A),mul_nonneg d.hγ (nn B)]
    · linarith only [hx,mul_nonneg (show 0 ≤ totalWeight d from add_nonneg d.hβ d.hγ) (nn e)]
  have i₀ : Integrable (fun x => s*F e x - s*F d x) μ :=
    ((j e).const_mul s).sub ((j d).const_mul s)
  rw [integral_const_mul,
    integral_add (i₀.fun_add
      ((j A).const_mul _)) ((j B).const_mul _),
    integral_add i₀ ((j A).const_mul _),
    integral_sub ((j e).const_mul _) ((j d).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at t
  have Jd : (∫ x, J d x ∂μ) = swFunctionalComplex d f g := by
    unfold J phaseKernel
    rw [preserve_same d.p_pos,preserve_same d.q_pos]
    rfl
  have Je : (∫ x, J e x ∂μ) =
      swFunctionalComplex e (preserve d.p e.p f) (preserve d.q e.q g) := rfl
  have w := norm_integral_le_integral_norm (μ := μ) (fun x => J d x-J e x)
  rw [integral_sub (i d) (i e),Jd,Je] at w
  have y := (norm_sub_norm_le _ _).trans w
  have z := norm_integral_le_integral_norm (μ := μ) (J d)
  rw [Jd,show (fun x => ‖J d x‖) = F d from funext fun x => (phase_factor d d f g x).2] at z
  linarith only [t,mul_le_mul_of_nonneg_left y p.le,mul_le_mul_of_nonneg_left z p.le,
    mul_le_mul_of_nonneg_left (k e) p.le,mul_le_mul_of_nonneg_left (k A) d.hβ,
    mul_le_mul_of_nonneg_left (k B) d.hγ]

private theorem phase_limit (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℂ} (u : ∀ i, unitSphere (E i) (f i) (g i))
    (d : Tendsto (fun i => complexDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => complexDeficit e (preserve (E i).p e.p (f i))
      (preserve (E i).q e.q (g i))) atTop (𝓝 0) := by
  let s := e.α/2
  have p : 0 < s := half_pos e.hα_pos
  obtain ⟨A,a,a₁,a₂⟩ := vertex o p.le (le_refl 0) (by unfold s; linarith [e.hα_pos])
  obtain ⟨B,c,c₁,c₂⟩ := vertex o (le_refl 0) p.le (by unfold s; linarith [e.hα_pos])
  let S := sharpConst e.toGlobal
  have ps : 0 < S := sharpConst_pos _
  have l := (d.const_sub 1).mul (sharp_limit o h t)
  rw [sub_zero,one_mul] at l
  have v : Tendsto (fun i => ‖swFunctionalComplex (E i) (f i) (g i)‖) atTop (𝓝 S) := by
    refine l.congr fun i => ?_
    rw [complexDeficit,BareBridge.sharpSWConstant_eq_global_sharp,sub_sub_cancel]
    exact div_mul_cancel₀ _ (sharpConst_pos _).ne'
  have x := squeeze_zero (fun i => (E i).hβ)
    (fun i => le_add_of_nonneg_right (E i).hγ) t
  have y := squeeze_zero (fun i => (E i).hγ)
    (fun i => le_add_of_nonneg_left (E i).hβ) t
  have j := ((((v.const_sub S).const_mul (2*s)).add
    ((x.const_mul 2).mul_const (sharpConst A.toGlobal))).add
    ((y.const_mul 2).mul_const (sharpConst B.toGlobal))).div_const (s*S)
  simp only [S,sub_self,mul_zero,zero_mul,add_zero,zero_div] at j
  refine squeeze_zero' (Eventually.of_forall fun i =>
    (SmallWeightAndStrip.deficit_nonneg (unit_modulus (unit_preserve (u i) e))).trans
      (modulus_le (unit_preserve (u i) e))) ?_ j
  filter_upwards [t.eventually_lt_const p] with i hi
  have k := phase_transfer o (h i) a c a₁ a₂ c₁ c₂ p hi.le (u i)
  rw [complexDeficit,BareBridge.sharpSWConstant_eq_global_sharp,le_div_iff₀ (mul_pos p ps)]
  apply le_trans _ k
  change (1- _ / sharpConst e.toGlobal)*(s*sharpConst e.toGlobal) ≤ _
  have r := sharpConst_pos e.toGlobal
  exact le_of_eq (by field_simp)

private def phaseCost (p : ℝ) (f : Space n → ℂ) (F : Space n → ℝ) (u : ℂ) :=
  mazurDistSq volume p f (fun x => u * (F x : ℂ))

private def phaseCosts (e : BareExponents n) (f g : Space n → ℂ) :=
  {d : ℝ | ∃ (F G : Space n → ℝ) (u v : ℂ), IsBareExtremal e F G ∧
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ d = phaseCost e.p f F u + phaseCost e.q g G v}

private theorem phase_glb (e : BareExponents n) (f g : Space n → ℂ) :
    IsGLB (phaseCosts e f g) (complexMazurDistSq e f g) := by
  obtain ⟨F,G,h,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  refine isGLB_csInf (show (phaseCosts e f g).Nonempty from
    ⟨_,F,G,1,1,h,norm_one,norm_one,rfl⟩) ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
  exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)

private theorem phase_bounds {f g : Space n → ℂ} (u : unitSphere e f g) :
    complexMazurDistSq e f g ∈ Icc (0:ℝ) 8 := by
  obtain ⟨F,G,a,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨b,c⟩ := anchor_slots e a
  have j := phase_glb e f g
  have i : phaseCost e.p f F 1 + phaseCost e.q g G 1 ∈ phaseCosts e f g :=
    ⟨F,G,1,1,a,norm_one,norm_one,rfl⟩
  refine ⟨j.2 ?_,(j.1 i).trans ?_⟩
  · rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
    exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)
  · exact (add_le_add (mazurDistSq_le_four e.p_pos (unit_of_norm e.p_pos u.1 u.2.2.1)
      (unit_cast b norm_one)) (mazurDistSq_le_four e.q_pos (unit_of_norm e.q_pos u.2.1 u.2.2.2)
        (unit_cast c norm_one))).trans_eq (by norm_num)

private theorem rotated_mazur {u : ℂ} (h : ‖u‖ = 1) (p x : ℝ) :
    mazur p (u * (x : ℂ)) = u * (mazur p x : ℝ) := by
  simp only [mazur,Stability.radial,norm_mul,h,one_mul,Complex.norm_real,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul]
  ring

private theorem phase_geom {u : ℂ} (h : ‖u‖ = 1) (z : ℂ) {a b : ℝ} (hb : 0 ≤ b) :
    ‖z - u * (a : ℂ)‖ ≤ ‖‖z‖ - a‖ + 2*‖z - u * (b : ℂ)‖ := by
  have d (x y : ℝ) : ‖u*(x:ℂ)-u*(y:ℂ)‖ = ‖x-y‖ := by
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,h,one_mul,Complex.norm_real]
  have j := norm_sub_norm_le z (u*(b:ℂ))
  have k := norm_sub_norm_le (u*(b:ℂ)) z
  rw [norm_mul,h,one_mul,Complex.norm_real,Real.norm_of_nonneg hb] at j
  rw [norm_mul,h,one_mul,Complex.norm_real,Real.norm_of_nonneg hb,norm_sub_rev] at k
  have t : ‖‖z‖-b‖ ≤ ‖z-u*(b:ℂ)‖ := (abs_le.mpr ⟨by linarith,j⟩ : |‖z‖-b| ≤ _)
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    exact (congrArg norm (sub_add_sub_cancel a b c)).symm.le.trans (norm_add_le _ _)
  have a₁ := tri z (u*(‖z‖:ℂ)) (u*(a:ℂ))
  have a₂ := tri z (u*(b:ℂ)) (u*(‖z‖:ℂ))
  rw [d] at a₁
  rw [d,norm_sub_rev b] at a₂
  linarith

private theorem phase_slot {p q δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < δ)
    {f : Space n → ℂ} (hf : UnitLp volume p f) (hm : UnitLp volume p (modulus f))
    (hg : UnitLp volume q (preserve p q f))
    {F G : Space n → ℝ} (hF : UnitLp volume p F) (hG : UnitLp volume q G)
    (pG : ∀ᵐ x, 0 ≤ G x) {u : ℂ} (h : ‖u‖ = 1) :
    phaseCost p f F u ≤ mazurDistSq volume p (modulus f) F + 4*δ +
      (4*(1+1/δ))*phaseCost q (preserve p q f) G u := by
  have a := sq_int hp hm.1 hF.1
  have b := sq_int hq hg.1 (unit_cast hG h).1
  have j : phaseCost p f F u ≤ (1+δ)*mazurDistSq volume p (modulus f) F +
      (4*(1+1/δ))*phaseCost q (preserve p q f) G u := by
    unfold phaseCost mazurDistSq
    rw [← integral_const_mul,← integral_const_mul,← integral_add (a.const_mul _) (b.const_mul _)]
    apply integral_mono_ae (sq_int hp hf.1 (unit_cast hF h).1)
      ((a.const_mul _).add (b.const_mul _))
    filter_upwards [pG] with x hx
    have eq : mazur p (modulus f x) = ‖mazur p (f x)‖ := by
      rw [modulus,Stability.mazur_nonnegative (norm_nonneg _) hp,mazur,Stability.norm_radial (half_pos hp)]
    have k : 0 ≤ mazur q (G x) := by
      rw [Stability.mazur_nonnegative hx hq]
      exact rpow_nonneg hx _
    simp only [Pi.add_apply,rotated_mazur h,preserve_vector hp hq,eq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (phase_geom h _ k) 2).trans
    let A := ‖‖mazur p (f x)‖ - mazur p (F x)‖
    let B := ‖mazur p (f x) - u * (mazur q (G x) : ℝ)‖
    change (A+2*B)^2 ≤ (1+δ)*A^2+4*(1+1/δ)*B^2
    apply le_of_mul_le_mul_left _ hd
    have t : δ*(4*(1+1/δ)) = 4*(δ+1) := by field_simp
    rw [mul_add δ,← mul_assoc δ (4*(1+1/δ)),t]
    linarith only [sq_nonneg (δ*A-2*B)]
  linarith only [j,mul_le_mul_of_nonneg_right (mazurDistSq_le_four hp hm hF) hd.le]

private theorem phase_compare (e : BareExponents n) {d : BareExponents n}
    {f g : Space n → ℂ} (u : unitSphere d f g) {δ : ℝ} (p : 0 < δ) :
    complexMazurDistSq d f g ≤ bareMazurDistSq d (modulus f) (modulus g) + 8*δ +
      4*(1+1/δ)*complexMazurDistSq e (preserve d.p e.p f) (preserve d.q e.q g) := by
  let K := 4*(1+1/δ)
  have pk : 0 < K := by unfold K; positivity
  have z := unit_preserve u e
  have X := unit_of_norm d.p_pos u.1 u.2.2.1
  have Y := unit_of_norm d.q_pos u.2.1 u.2.2.2
  obtain ⟨a,c⟩ := unit_slots (inputs_global (unit_modulus u))
  have x := unit_of_norm e.p_pos z.1 z.2.2.1
  have y := unit_of_norm e.q_pos z.2.1 z.2.2.2
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
  apply (mazur_glb d.toGlobal (modulus f,modulus g)).2
  rintro _ ⟨M,hM,rfl⟩
  have r := (BareBridge.isBareExtremal_iff_global_extremal d M.1 M.2).mpr hM
  obtain ⟨l,k⟩ := anchor_slots d r
  rw [sub_le_iff_le_add,sub_le_comm,mul_comm (4*(1+1/δ)),← div_le_iff₀ pk]
  apply (phase_glb e _ _).2
  rintro _ ⟨F,G,v,w,hF,hv,hw,rfl⟩
  obtain ⟨i,j⟩ := anchor_slots e hF
  have h := (phase_glb d f g).1 (show phaseCost d.p f M.1 v + phaseCost d.q g M.2 w ∈
    phaseCosts d f g from ⟨_,_,_,_,r,hv,hw,rfl⟩)
  have s := phase_slot d.p_pos e.p_pos p X a x l i hF.2.2.1 hv
  have t := phase_slot d.q_pos e.q_pos p Y c y k j hF.2.2.2.1 hw
  rw [div_le_iff₀ pk,sub_le_iff_le_add]
  unfold K
  apply h.trans
  unfold mazurCost
  linarith!

private theorem phase_negligible (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {f g : ℕ → Space n → ℂ} (u : ∀ i, unitSphere (E i) (f i) (g i))
    (d : Tendsto (fun i => complexDeficit (E i) (f i) (g i)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in atTop, complexMazurDistSq (E i) (f i) (g i) ≤
      bareMazurDistSq (E i) (modulus (f i)) (modulus (g i)) + ε := by
  obtain ⟨c,_,pc,_,j⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex e
  let Z := fun i => complexMazurDistSq e (preserve (E i).p e.p (f i)) (preserve (E i).q e.q (g i))
  have l := (phase_limit o h t u d).div_const c
  rw [zero_div] at l
  have v : Tendsto Z atTop (𝓝 0) := by
    refine squeeze_zero (fun i => (phase_bounds (unit_preserve (u i) e)).1) (fun i => ?_) l
    obtain ⟨r,s,a,b⟩ := unit_preserve (u i) e
    rw [le_div_iff₀ pc,mul_comm]
    exact (j _ _ r s a b).1
  intro ε he
  let δ := ε/16
  have p : 0 < δ := by unfold δ; positivity
  have k := v.const_mul (4*(1+1/δ))
  rw [mul_zero] at k
  filter_upwards [k.eventually_lt_const (half_pos he)] with i hi
  exact (phase_compare e (u i) p).trans (by
    rw [add_assoc]; exact add_le_add le_rfl (by
      have : 8*δ = ε/2 := by unfold δ; ring
      rw [this]
      exact (add_le_add le_rfl hi.le).trans_eq (add_halves _)))

private theorem phase_sign {p : ℝ} (hp : 0 < p) {f F : Space n → ℝ}
    (a : UnitLp volume p f) (b : UnitLp volume p F) {u : ℂ} (h : ‖u‖ = 1) :
    ∃ s ∈ ({-1,1} : Set ℝ), mazurDistSq volume p f (fun x => s*F x) ≤
      phaseCost p (fun x => (f x : ℂ)) F u := by
  let r := (1+u.re)/2
  let t := (1-u.re)/2
  have j : 0 ≤ r := by unfold r; linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
  have k : 0 ≤ t := by unfold t; linarith [Complex.re_le_norm u]
  have l : r+t = 1 := by unfold r t; ring
  have i : MemLp (fun x => -F x) (ENNReal.ofReal p) volume := b.1.neg
  have w : phaseCost p (fun x => (f x : ℂ)) F u =
      r*mazurDistSq volume p f F + t*mazurDistSq volume p f (fun x => -F x) := by
    unfold phaseCost mazurDistSq
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((sq_int hp a.1 b.1).const_mul _) ((sq_int hp a.1 i).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    have e : mazur p (f x : ℂ) = (mazur p (f x) : ℝ) := by
      simpa using rotated_mazur (u := 1) norm_one p (f x)
    have g : mazur p (-F x) = -mazur p (F x) := by simp [mazur,Stability.radial]
    rw [e,rotated_mazur h,ComplexExt.complex_norm_sub_sq,norm_mul,h,one_mul,g]
    simp only [r,t,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.star_def,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
    ring
  rw [w]
  rcases le_total (mazurDistSq volume p f F) (mazurDistSq volume p f (fun x => -F x)) with v|v
  · refine ⟨1,by simp,?_⟩
    simp only [one_mul]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left v k))
    rw [← add_mul,l,one_mul]
  · refine ⟨-1,by simp,?_⟩
    simp only [neg_one_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left v j) le_rfl)
    rw [← add_mul,l,one_mul]

private theorem real_subset (d : BareExponents n) (S : Set ℝ) :
    realPrices d S ⊆ complexPrices d S := by
  rintro _ ⟨f,g,u,l,k,rfl⟩
  have z := (unitPair_iff_eLpNorm_eq_one d f g).mpr u
  obtain ⟨a,b⟩ := unit_slots z
  let F := fun x => (f x : ℂ)
  let G := fun x => (g x : ℂ)
  refine ⟨F,G,⟨(cast_unit a).1.1.aemeasurable,(cast_unit b).1.1.aemeasurable,
    unit_norm d.p_pos (cast_unit a),unit_norm d.q_pos (cast_unit b)⟩,?_⟩
  have eq : complexMazurDistSq d F G = signedRealMazurDistSq d f g := by
    have j := phase_glb d F G
    apply le_antisymm
    · obtain ⟨A,B,h,_⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence d).2.2
      refine le_csInf ⟨_,A,B,1,1,h,by simp,by simp,rfl⟩ ?_
      rintro _ ⟨X,Y,s,t,h,p,q,rfl⟩
      rw [← signed_cast,← signed_cast]
      exact j.1 ⟨_,_,_,_,h,sign_norm p,sign_norm q,rfl⟩
    · apply j.2
      rintro _ ⟨X,Y,s,t,h,p,q,rfl⟩
      obtain ⟨r,hr,ar⟩ := phase_sign d.p_pos a (anchor_slots d h).1 p
      obtain ⟨t,ht,bt⟩ := phase_sign d.q_pos b (anchor_slots d h).2 q
      apply le_trans _ (add_le_add ar bt)
      refine csInf_le ?_ ⟨X,Y,r,t,h,hr,ht,rfl⟩
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
      exact add_nonneg (mazurDistSq_nonneg ..) (mazurDistSq_nonneg ..)
  rw [eq,show complexDeficit d F G = _ from cast_deficit d a b]
  exact ⟨l,k,rfl⟩

/-! ## The exterior limit simultaneously in all three classes -/

private theorem modulus_slot {p : ℝ} (hp : 0 < p) {f : Space n → ℂ}
    (hf : UnitLp volume p f) (hm : UnitLp volume p (modulus f))
    {F : Space n → ℝ} (hF : UnitLp volume p F) (pF : ∀ᵐ x, 0 ≤ F x)
    {u : ℂ} (h : ‖u‖ = 1) :
    mazurDistSq volume p (modulus f) F ≤ phaseCost p f F u := by
  apply integral_mono_ae (sq_int hp hm.1 hF.1) (sq_int hp hf.1 (unit_cast hF h).1)
  filter_upwards [pF] with x hx
  have eq : mazur p (modulus f x) = ‖mazur p (f x)‖ := by
    rw [modulus,Stability.mazur_nonnegative (norm_nonneg _) hp,mazur,Stability.norm_radial (half_pos hp)]
  have px : 0 ≤ mazur p (F x) := by
    rw [Stability.mazur_nonnegative hx hp]
    exact rpow_nonneg hx _
  have k := abs_norm_sub_norm_le (mazur p (f x)) (mazur p (u*(F x:ℂ)))
  rw [rotated_mazur h,norm_mul,h,one_mul,Complex.norm_real,Real.norm_of_nonneg px] at k
  rw [eq,rotated_mazur h,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) k _

private theorem modulus_distance {f g : Space n → ℂ} (u : unitSphere e f g) :
    bareMazurDistSq e (modulus f) (modulus g) ≤ complexMazurDistSq e f g := by
  rw [BareBridge.bareMazurDistSq_eq_smooth]
  apply (phase_glb e f g).2
  rintro _ ⟨F,G,v,w,hF,hv,hw,rfl⟩
  obtain ⟨i,j⟩ := anchor_slots e hF
  obtain ⟨a,b⟩ := unit_slots (inputs_global (unit_modulus u))
  have k := (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mp hF
  have l := (mazur_glb e.toGlobal (modulus f,modulus g)).1 (mem_image_of_mem _ k)
  exact l.trans (add_le_add
    (modulus_slot e.p_pos (unit_of_norm e.p_pos u.1 u.2.2.1) a i hF.2.2.1 hv)
    (modulus_slot e.q_pos (unit_of_norm e.q_pos u.2.1 u.2.2.2) b j hF.2.2.2.1 hw))
private theorem complex_annulus (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    {s U : ℝ} (ks : k < s) (ps : 0 < s)
    (hk : ∀ r > 0, transCost m.val w.val v r ≤ U → s < q_w m.val w.val v b r)
    {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ a ∈ complexPrices (E i) (Icc δ U), k < a/totalWeight (E i) := by
  by_contra! H
  choose φ j r hr b' using frequently_atTop.mp H
  have a : Tendsto φ atTop atTop := tendsto_atTop_mono j tendsto_id
  let D := E ∘ φ
  have hd (i) : based e (D i) := h _
  have wd (i) : IsWeighted (D i) := g _
  let T := fun i => totalWeight (D i)
  have pt (i) : 0 < T i := wd i
  have lt : Tendsto T atTop (𝓝 0) := t.comp a
  change ∀ i, ∃ f g, unitSphere (D i) f g ∧ 0 < complexMazurDistSq (D i) f g ∧
      complexMazurDistSq (D i) f g ∈ Icc δ U ∧
      r i = complexDeficit (D i) f g / complexMazurDistSq (D i) f g at hr
  choose f g' u p x y using hr
  let Z := fun i => complexMazurDistSq (D i) (f i) (g' i)
  let R := fun i => complexDeficit (D i) (f i) (g' i)
  let M := fun i => bareMazurDistSq (D i) (modulus (f i)) (modulus (g' i))
  have bd (i) : R i / T i ≤ k * Z i := by
    have j : r i/T i ≤ k := b' i
    rw [y,div_right_comm,div_le_iff₀ (p i)] at j
    exact j
  have d : Tendsto R atTop (𝓝 0) := by
    have w := lt.const_mul (|k| * 8)
    rw [mul_zero] at w
    refine squeeze_zero (fun i => (SmallWeightAndStrip.deficit_nonneg (unit_modulus (u i))).trans
      (modulus_le (u i))) (fun i => ?_) w
    rw [← div_le_iff₀ (pt i)]
    exact (bd i).trans (mul_le_mul (le_abs_self _) (phase_bounds (u i)).2
      (p i).le (abs_nonneg _))
  let ε := min (δ/2) ((s-k)*δ/s)
  have pe : 0 < ε := lt_min (half_pos pd) (div_pos (mul_pos (sub_pos.mpr ks) pd) ps)
  have m := phase_negligible o hd lt u d ε pe
  have n := annulus_lower C o hd wd lt (l.comp a) hv hk (half_pos pd)
  obtain ⟨i,hi,ci⟩ := (m.and n).exists
  change Z i ≤ M i + ε at hi
  have pz : δ ≤ Z i := (x i).1
  have pm : δ/2 ≤ M i := by linarith [show ε ≤ δ/2 from min_le_left _ _]
  have b := ci _ _ (unit_modulus (u i)) pm ((modulus_distance (u i)).trans (x i).2)
  rw [div_right_comm,lt_div_iff₀ ((half_pos pd).trans_le pm)] at b
  have v := (b.trans_le (div_le_div_of_nonneg_right (modulus_le (u i)) (pt i).le)).trans_le (bd i)
  have y : ε*s ≤ (s-k)*δ := (le_div_iff₀ ps).mp (min_le_right _ _)
  change s*M i < k*Z i at v
  linarith only [y,v,mul_le_mul_of_nonneg_left hi ps.le,
    mul_le_mul_of_nonneg_left pz (sub_nonneg.mpr ks.le)]

private theorem complex_away (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {k : ℝ}
    (hk : k < sInf (q_w m.val w.val v b '' Ioi 0)) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ a ∈ complexPrices (E i) (Ici δ), k < a/totalWeight (E i) := by
  obtain ⟨_,pk,hg⟩ := inf_pos C o
  obtain ⟨s,r',k'⟩ := exists_between (max_lt hk (pk.trans_le (hg v hv b (split_bounds g l))))
  have ps := (le_max_right k 0).trans_lt r'
  have ks := (le_max_left k 0).trans_lt r'
  have w' (r : ℝ) (pr : 0 < r) (_ : transCost m.val w.val v r ≤ 8) :
      s < q_w m.val w.val v b r := by
    refine k'.trans_le (csInf_le ⟨0,?_⟩ ⟨r,pr,rfl⟩)
    rintro _ ⟨j,_,rfl⟩
    exact pin_lower C v b (split_bounds g l) j
  filter_upwards [complex_annulus C o h g t l hv ks ps w' pd] with i hi
  rintro a ⟨f,g',u,p,q,r⟩
  exact hi _ ⟨f,g',u,p,⟨q,(phase_bounds u).2⟩,r⟩

private theorem into_complex {R : Set ℝ → Set ℝ} (a : R ∈ families e) (S) :
    R S ⊆ complexPrices e S := by
  rcases a with rfl|rfl|rfl
  · exact (include_prices e S).2
  · exact real_subset e S
  · exact Subset.rfl

private theorem all_exterior (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {ε : ℝ} (p : 0 < ε) :
    let G := sInf (q_w m.val w.val v b '' Ioi 0)
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ R ∈ families (E i),
      (R (Ici δ)).Nonempty ∧ |sInf (R (Ici δ)) / totalWeight (E i) - G| < ε := by
  intro G
  filter_upwards [self_mem_nhdsWithin,away_infimum C o h g t l hv p] with δ pd w
  have k : G-ε/2 < G := sub_lt_self _ (half_pos p)
  filter_upwards [w,complex_away C o h g t l hv k pd] with i hi j
  intro R r
  obtain ⟨c,_,a⟩ := price_bounds _ r
  have n := hi.1.mono (a _).1
  have pt : 0 < totalWeight (E i) := g i
  have u : G-ε/2 ≤ sInf (R (Ici δ)) / totalWeight (E i) := by
    rw [le_div_iff₀ pt]
    exact le_csInf n fun _ q => ((lt_div_iff₀ pt).mp (j _ (into_complex r _ q))).le
  have v : sInf (R (Ici δ)) ≤ sInf (ratios (E i) (Ici δ)) :=
    le_csInf hi.1 fun _ q => csInf_le ⟨c,fun _ h => ((a _).2 h).1⟩ ((a _).1 q)
  exact ⟨n,abs_lt.mpr ⟨by linarith,
    (sub_le_sub (div_le_div_of_nonneg_right v pt.le) le_rfl).trans_lt (abs_lt.mp hi.2).2⟩⟩

private theorem split_prices {R : Set ℝ → Set ℝ} (r : R ∈ families e) (δ : ℝ) :
    R univ ⊆ R (Iic δ) ∪ R (Ici δ) := by
  rcases r with rfl|rfl|rfl <;> rintro _ ⟨f,g,u,d,_,rfl⟩
  · rcases le_total (bareMazurDistSq e f g) δ with t|t
    · exact Or.inl ⟨f,g,u,d,t,rfl⟩
    · exact Or.inr ⟨f,g,u,d,t,rfl⟩
  · rcases le_total (signedRealMazurDistSq e f g) δ with t|t
    · exact Or.inl ⟨f,g,u,d,t,rfl⟩
    · exact Or.inr ⟨f,g,u,d,t,rfl⟩
  · rcases le_total (complexMazurDistSq e f g) δ with t|t
    · exact Or.inl ⟨f,g,u,d,t,rfl⟩
    · exact Or.inr ⟨f,g,u,d,t,rfl⟩

private theorem global_iff (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) :
    let G := sInf (q_w m.val w.val v b '' Ioi 0)
    (∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i),
        |sInf (R univ) / totalWeight (E i) - G| < ε) ↔
      ∀ k < G, ∃ δ > 0, ∀ᶠ i in atTop,
        ∀ a ∈ complexPrices (E i) (Iic δ), k < a/totalWeight (E i) := by
  intro G
  constructor
  · intro z k hk
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [z _ (sub_pos.mpr hk)] with i hi
    have r : complexPrices (E i) ∈ families (E i) := by simp [families]
    have l := (abs_lt.mp (hi _ r)).1
    intro a ha
    obtain ⟨c,_,q⟩ := price_bounds _ r
    have a' := price_mono r (subset_univ _) ha
    have m : sInf (complexPrices (E i) univ) ≤ a :=
      csInf_le ⟨c,fun _ h => ((q _).2 h).1⟩ a'
    exact lt_of_lt_of_le (by linarith) (div_le_div_of_nonneg_right m
      (show 0 < totalWeight (E i) from g i).le)
  · intro z ε pe
    obtain ⟨δ,p,u⟩ := z (G-ε/2) (sub_lt_self _ (half_pos pe))
    filter_upwards [u,complex_away C o h g t l hv (show G-ε/2 < G from
      sub_lt_self _ (half_pos pe)) p,upper C o h g t l hv (show G < G+ε by linarith)]
      with i hi j a
    intro R r
    have d : (R univ).Nonempty :=
      (best_nonempty _).mono ((price_bounds _ r).choose_spec.2 _).1
    have pt : 0 < totalWeight (E i) := g i
    have s : G-ε/2 ≤ sInf (R univ)/totalWeight (E i) := by
      rw [le_div_iff₀ pt]
      apply le_csInf d
      intro x hx
      apply (le_div_iff₀ pt).mp
      rcases split_prices r δ hx with x|x
      · exact (hi _ (into_complex r _ x)).le
      · exact (j _ (into_complex r _ x)).le
    exact abs_lt.mpr ⟨by linarith,sub_lt_iff_lt_add'.mpr (a _ r).2⟩

/-- The exterior problem has the same limiting constant in all three
classes. The remaining condition for the full global limit only
concerns complex pairs in arbitrarily small neighborhoods. -/
theorem bare_theorem_5_global_slope_iff {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
      ∀ (E : ℕ → BareExponents n) (b : ℝ), 𝑩[e,E] → (∀ i, IsWeighted (E i)) →
      let T := fun i => (E i).β + (E i).γ
      let G := sInf (𝑸[n,m,w,v,b] '' Ioi 0)
      Tendsto T atTop (𝓝 0) → Tendsto (fun i => (E i).β / T i) atTop (𝓝 b) →
      0 < G ∧
      (∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i],
        (R (Ici δ)).Nonempty ∧ |sInf (R (Ici δ))/T i - G| < ε) ∧
      ((∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], |sInf (R univ)/T i - G| < ε) ↔
        ∀ k < G, ∃ δ > 0, ∀ᶠ i in atTop, ∀ a ∈ 𝑪[E i] (Iic δ), k < a/T i) := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    m.mass,w.mass,?_⟩
  intro v hv E b h g T G t l
  obtain ⟨_,p,u⟩ := inf_pos C o
  exact ⟨p.trans_le (u v hv b (split_bounds g l)),fun _ he =>
    all_exterior C o (E := E) h g t l hv he,global_iff C o (E := E) h g t l hv⟩

/-! ## Exact local constants and the normal singular value

Here the singular value is taken on the orthogonal complement of
the constants and the linearized kernel. The spectral comparison
does not by itself identify the first spherical sector.
-/

open private cn cr cc realSphere complexSphere shrinking_inf positive_local_exact_nonneg
  positive_local_exact_real positive_local_exact_complex all_identified critical_lt_one
  from HlsLean.Foundations.LocalBianchiEgnell
open Foundations.StabilityFull (kappaSigned kappa_half_le_kappaSigned
  kappaSigned_le_kappa kappa_pos)
open Stability (kappa)
open scoped InnerProductSpace InnerProduct

private def localCoefficient (R : Set ℝ → Set ℝ) :=
  liminf (near R) (𝓝[>] 0)

private theorem local_nonneg (e : BareExponents n) : localCoefficient (ratios e) = cn e := by
  have h := (positive_local_exact_nonneg e).2
  have j := shrinking_inf (U := fun z => realSphere e z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ x, 0 ≤ z.2 x)
    (D := fun z => bianchiEgnellDeficit e z.1 z.2) (d := fun z => bareMazurDistSq e z.1 z.2)
    (c := cn e) h.2.2.1 h.2.2.2
  apply Tendsto.liminf_eq
  refine j.congr fun r => ?_
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨⟨f,g⟩,⟨⟨a,b,c,d⟩,p,q⟩,l,k,v⟩
    exact ⟨f,g,⟨a,b,p,q,c,d⟩,l,k,v⟩
  · rintro ⟨f,g,⟨a,b,p,q,c,d⟩,l,k,v⟩
    exact ⟨⟨f,g⟩,⟨⟨a,b,c,d⟩,p,q⟩,l,k,v⟩

private theorem local_real (e : BareExponents n) : localCoefficient (realPrices e) = cr e := by
  have h := (positive_local_exact_real e).2
  have j := shrinking_inf (U := realSphere e)
    (D := fun z => bianchiEgnellDeficit e z.1 z.2) (d := fun z => signedRealMazurDistSq e z.1 z.2)
    (c := cr e) h.2.2.1 h.2.2.2
  apply Tendsto.liminf_eq
  refine j.congr fun r => ?_
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨⟨f,g⟩,a,l,k,v⟩
    exact ⟨f,g,a,l,k,v⟩
  · rintro ⟨f,g,a,l,k,v⟩
    exact ⟨⟨f,g⟩,a,l,k,v⟩

private theorem local_complex (e : BareExponents n) :
    localCoefficient (complexPrices e) = cc e := by
  have h := (positive_local_exact_complex e).2
  have j := shrinking_inf (U := complexSphere e)
    (D := fun z => complexDeficit e z.1 z.2) (d := fun z => complexMazurDistSq e z.1 z.2)
    (c := cc e) h.2.2.2.1 h.2.2.2.2
  apply Tendsto.liminf_eq
  refine j.congr fun r => ?_
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨⟨f,g⟩,a,l,k,v⟩
    exact ⟨f,g,a,l,k,v⟩
  · rintro ⟨f,g,a,l,k,v⟩
    exact ⟨⟨f,g⟩,a,l,k,v⟩

local notation "𝑶[" n "," d "," r "]" =>
  (let e : BareExponents n := d
   ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          r = σ)

private def floorCost (e : BareExponents n) :=
  min (min (kappa e.p/2) (kappa e.q/2)) ((1-√((e.p-1)*(e.q-1)))/2)

private theorem floor_pos (e : BareExponents n) : 0 < floorCost e :=
  lt_min (lt_min (half_pos (kappa_pos e.hp)) (half_pos (kappa_pos e.hq)))
    (half_pos (sub_pos.mpr (critical_lt_one e)))

set_option maxHeartbeats 1400000 in
private theorem normal_value (e : BareExponents n) :
    ∃ s : ℝ, 𝑶[n,e,s] ∧
      ∀ R ∈ families e, min (floorCost e) (angularRoot e s) ≤ localCoefficient R ∧
        localCoefficient R ≤ angularRoot e s := by
  obtain ⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hc,hk,ha,hb,hr,hd,hv,hK,hf,hrest⟩ :=
    all_identified e
  let N := ((ℝ ∙ a) ⊔ K)ᗮ
  let σ : ℝ := ‖(C†).comp N.subtypeL‖
  obtain ⟨p,q,j,w,_,_,hx,hy,hz⟩ := hrest
  refine ⟨σ,⟨U,V,F,G,hs,he,hn,μ,ν,hm,hμ,hν,C,a,b,K,hc,hk,ha,hb,hr,hd,hv,hK,hf,
    p,q,j,w,rfl⟩,?_⟩
  have gap : σ^2 < (e.p-1)*(e.q-1) := (Real.lt_sqrt p.le).mp q
  have eq : angularRoot e σ = (dq e.p + dq e.q -
      √((dq e.p-dq e.q)^2 + 16*σ^2/(e.p^2*e.q^2)))/2 :=
    (Stability.normal_spectral e.hp e.hq gap).2
  have f : floorCost e ≤ min (kappaSigned e.p) (kappaSigned e.q) :=
    (min_le_left _ _).trans (min_le_min (kappa_half_le_kappaSigned e.hp)
      (kappa_half_le_kappaSigned e.hq))
  have g : floorCost e ≤ min (kappa e.p) (kappa e.q) :=
    f.trans (min_le_min (kappaSigned_le_kappa e.hp) (kappaSigned_le_kappa e.hq))
  rintro R (rfl|rfl|rfl)
  · rw [local_nonneg,hx,eq]
    exact ⟨min_le_min g le_rfl,min_le_right _ _⟩
  · rw [local_real,hy,eq]
    exact ⟨min_le_min f le_rfl,min_le_right _ _⟩
  · rw [local_complex,hz,eq]
    exact ⟨le_min (min_le_min f le_rfl) ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans (min_le_right _ _)⟩

private theorem floor_limit (o : IsUnweightedSymmetric e) (h : ∀ j, based e (E j))
    (t : Tendsto (fun j => totalWeight (E j)) atTop (𝓝 0)) :
    Tendsto (fun i => floorCost (E i)) atTop (𝓝 (floorCost e)) := by
  have z := coord_limit o h t
  have a : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := z.fst_nhds
  have b : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := z.snd_nhds.fst_nhds
  have p := a.inv₀ (one_div_pos.mpr e.p_pos).ne'
  have q := b.inv₀ (one_div_pos.mpr e.q_pos).ne'
  simp only [one_div,inv_inv] at p q
  have K {x : ℕ → ℝ} {y : ℝ} (py : 0 < y) (r : Tendsto x atTop (𝓝 y)) :
      Tendsto (fun i => kappa (x i)) atTop (𝓝 (kappa y)) :=
    ((tendsto_const_nhds.min (r.sub_const 1)).div r py.ne')
  exact (((K e.p_pos p).div_const 2).min ((K e.q_pos q).div_const 2)).min
    ((((p.sub_const 1).mul (q.sub_const 1)).sqrt.const_sub 1).div_const 2)

private theorem clipping {x a t : ℕ → ℝ} {A L : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (pa : 0 < A) (ht : Tendsto t atTop (𝓝 0))
    (pt : ∀ i, 0 < t i) (R : ℕ → Set (Set ℝ → Set ℝ))
    (ne : ∀ i, (R i).Nonempty)
    (b : ∀ i, ∀ r ∈ R i, min (a i) (x i) ≤ localCoefficient r ∧ localCoefficient r ≤ x i) :
    Tendsto (fun i => x i / t i) atTop (𝓝 L) ↔
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ r ∈ R i, |localCoefficient r / t i - L| < ε := by
  constructor
  · intro h ε p
    have v := h.mul ht
    rw [mul_zero] at v
    have w : Tendsto x atTop (𝓝 0) := v.congr fun i => div_mul_cancel₀ _ (pt i).ne'
    filter_upwards [w.eventually_lt ha pa,Metric.tendsto_nhds.mp h ε p] with i hi j
    intro r hr
    have k := b i r hr
    rw [min_eq_right hi.le] at k
    rw [le_antisymm k.2 k.1]
    exact j
  · intro h
    choose r hr using ne
    have v : Tendsto (fun i => localCoefficient (r i)/t i) atTop (𝓝 L) :=
      Metric.tendsto_nhds.mpr fun ε p => (h ε p).mono fun i hi => hi _ (hr i)
    have w := v.mul ht
    rw [mul_zero] at w
    have y : Tendsto (fun i => localCoefficient (r i)) atTop (𝓝 0) :=
      w.congr fun i => div_mul_cancel₀ _ (pt i).ne'
    refine v.congr' ?_
    filter_upwards [y.eventually_lt ha pa] with i hi
    have k := b i (r i) (hr i)
    have j : x i ≤ localCoefficient (r i) := (min_le_iff.mp k.1).resolve_left (not_le.mpr hi)
    rw [le_antisymm k.2 j]

local notation "𝑯[" R "]" => liminf (fun r : ℝ => sInf (R (Iic (r^2)))) (𝓝[>] 0)

set_option maxHeartbeats 1400000 in
/-- A normal singular value of the actual weighted operator for each
index, and equivalence of its first-order gap with the simultaneous
physical local limit for all three fields. -/
theorem bare_theorem_5_local_slope_iff {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, (∀ i, 𝑶[n,E i,s i]) ∧
      let T := fun i => (E i).β+(E i).γ
      let d := fun p : ℝ => 2*(p-1)/p^2
      ∀ L : ℝ,
        (∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], |𝑯[R]/T i - L| < ε) ↔
        Tendsto (fun i => (1-(E i).P*(E i).Q*(s i)^2)/T i) atTop
          (𝓝 (L*(1/d e.p+1/d e.q))) := by
  choose s hσ b using fun i => normal_value (E i)
  refine ⟨s,hσ,?_⟩
  intro T d L
  have k := clipping (x := fun i => angularRoot (E i) (s i))
    (floor_limit o (E := E) h t) (floor_pos e) t g (fun i => families (E i))
    (fun i => ⟨ratios (E i),by simp [families]⟩) b (L := L)
  exact k.symm.trans (rate_equivalence o h g t s L)

/-! ## Testing the weighted normal space on a translation of the limit

Fix the dilation using the first median. This is important for the test
below since the ambient probability measures vary with the exponents.
-/

open private Law lawVariation mass_eq_integral meanZero fullKernelData normal_pos
  normal_spectrum spectral_path path_upper ltwo_norm_sq
  from HlsLean.Foundations.LocalBianchiEgnell
open private prob prob_integral kernel kernel_limit sharp_global_limit
  from HlsLean.Foundations.SmoothAnalyticHessian

private def Model (S : CenteredSolution e.toGlobal) (m w : Density n) : Prop :=
  IsBareExtremal e (m.input e.p) (w.input e.q) ∧
  IsCenteredNormalization e S.U S.V (m.input e.p) (w.input e.q) ∧
  (∀ u : Lp ℝ 2 S.probU, meanZero u →
    e.P*e.Q*‖(S.fullOp†) u‖^2 ≤ ‖u‖^2) ∧ Law e S (m.input e.p) (w.input e.q)

private theorem median_origin {F : Space n → ℝ} (r : RadialAntitonePos F)
    {A : ℝ} (p : 0 < A) {z : Space n} (S : CenteredSolution e.toGlobal)
    (h : (fun x => A * F (x+z) ^ (e.p-1)) =ᵐ[volume] S.U) : z = 0 := by
  have j : RadialAntitonePos (fun x => A * F x ^ (e.p-1)) :=
    ⟨fun x => mul_nonneg p.le (rpow_nonneg (r.1 x) _),fun x y hx hxy =>
      mul_le_mul_of_nonneg_left (rpow_le_rpow (r.1 y) (r.2 x y hx hxy)
        (sub_nonneg.mpr e.hp.le)) p.le⟩
  refine center_fixed e.hn S.physU.2.1 j zero_lt_one zero_lt_one ?_
  filter_upwards [(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae h]
    with x hx
  simpa only [one_smul,one_mul,sub_eq_add_neg,neg_add_cancel_right] using hx

private theorem supply_power {a p P x y : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hP : P = 1 / (p-1)) (hx : 0 ≤ x) (hy : a ^ (1/(P+1))*x^(p-1) = y) :
    x = a ^ (-(1/p)) * y ^ P ∧ y ^ (P+1) = a * x ^ p := by
  have h₁ : 0 < P := hP.symm ▸ one_div_pos.mpr (sub_pos.mpr hp)
  have h₂ := sub_pos.mpr hp
  have h₃ := zero_lt_one.trans hp
  have h₄ : (p-1)*P = 1 := by rw [hP,mul_one_div_cancel h₂.ne']
  have h₅ : P/(P+1) = 1/p := by
    apply (div_eq_div_iff (by linarith) h₃.ne').mpr
    linarith
  rw [← hy]
  constructor
  · rw [mul_rpow (by positivity) (by positivity),← rpow_mul ha.le,← rpow_mul hx,
      h₄,rpow_one,one_div_mul_eq_div,h₅,← mul_assoc,← rpow_add ha,neg_add_cancel,
      rpow_zero,one_mul]
  · rw [mul_rpow (by positivity) (by positivity),← rpow_mul ha.le,← rpow_mul hx,
      one_div_mul_cancel (show P+1 ≠ 0 by linarith),rpow_one,
      show (p-1)*(P+1) = p by linarith]

set_option maxHeartbeats 1200000 in
private theorem median_model (r : medianPair m w) (h : value e m w = sharpConst e.toGlobal) :
    ∃ S : CenteredSolution e.toGlobal, Model S m w := by
  let f := m.input e.p
  let g := w.input e.q
  have he : e.toGlobal.extremal (f,g) := extremal_of_value h
  have hb := (BareBridge.isBareExtremal_iff_global_extremal e f g).mpr he
  let c := e.toGlobal.pairing (f,g)
  let a := c ^ (-(n:ℝ)/(e.α-e.β-e.γ))
  have pc : 0 < c := (Unconditional.extremal_pairing_eq_sharpConst _ he).2
  have pa : 0 < a := rpow_pos_of_pos pc _
  obtain ⟨hs,hu,_⟩ := Unconditional.extremal_to_solves_unconditional _ he
  have j : ∃ S : CenteredSolution e.toGlobal,
      (fun x => a ^ (1/(e.P+1))*f x^(e.p-1)) =ᵐ[volume] S.U ∧
      (fun x => a ^ (1/(e.Q+1))*g x^(e.q-1)) =ᵐ[volume] S.V := by
    by_cases k : 0 < e.β+e.γ
    · exact CenteredSolution.ofWeighted _ k hs
    obtain ⟨z,S,u,v,_⟩ := CenteredSolution.ofUnweighted _
      (show e.β = 0 by linarith [e.hβ,e.hγ]) (show e.γ = 0 by linarith [e.hβ,e.hγ]) hs
    have q := median_origin (radial_input r.1 e.p_pos)
      (rpow_pos_of_pos pa (1/(e.P+1))) (z := z) S u
    subst z
    simp only [add_zero] at u v
    exact ⟨S,u,v⟩
  obtain ⟨S,hl,hr⟩ := j
  have hm : S.mass = a := by
    rw [mass_eq_integral S]
    refine Eq.trans (integral_congr_ae ?_) hu
    filter_upwards [hl] with x hx
    exact congrArg (· ^ (e.P+1)) hx.symm
  have u : ∀ᵐ x, f x = a ^ (-(1/e.p))*S.U x ^ e.P ∧ S.U x^(e.P+1) = a*f x^e.p :=
    hl.mono fun x hx => supply_power pa e.hp rfl ((radial_input r.1 e.p_pos).1 x) hx
  have v : ∀ᵐ x, g x = a ^ (-(1/e.q))*S.V x ^ e.Q ∧ S.V x^(e.Q+1) = a*g x^e.q :=
    hr.mono fun x hx => supply_power pa e.hq rfl ((radial_input r.2.1 e.q_pos).1 x) hx
  refine ⟨S,hb,⟨fun _ _ hxy => ⟨S.physU.2.1.1 hxy,S.physV.2.1.1 hxy⟩,?_⟩,
    lawVariation e S hb he pc pa rfl hm rfl (u.mono fun _ hx => hx.1)
      (v.mono fun _ hx => hx.1) (u.mono fun _ hx => hx.2) (v.mono fun _ hx => hx.2)⟩
  rw [← mass_eq_integral S,hm]
  exact (u.and v).mono fun _ hx => ⟨hx.1.1,hx.2.1⟩

private def BTest {X : Type} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ) : Prop :=
  AEStronglyMeasurable u μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, ‖u x‖ ≤ M

private theorem BTest.prod {u v : Space n → ℝ} (hu : BTest volume u) (hv : BTest volume v) :
    BTest (baseMeasure n) (fun z => u z.1 * v z.2) := by
  obtain ⟨mu,a,ha⟩ := hu
  obtain ⟨mv,b,hb⟩ := hv
  refine ⟨(mu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (mv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd),a*b,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hb] with z h k
  rw [norm_mul]
  exact mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)

private theorem BTest.square {u : Space n → ℝ} (hu : BTest volume u) :
    BTest volume (fun z => u z^2) := by
  obtain ⟨m,a,h⟩ := hu
  refine ⟨by simp only [sq]; exact m.mul m,a^2,?_⟩
  filter_upwards [h] with x hx
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

private theorem BTest.lift {u : Space n → ℝ} (hu : BTest volume u)
    {μ : Measure (Space n)} [IsProbabilityMeasure μ] (h : μ ≪ volume) (k : volume ≪ μ) :
    ∃ x : Lp ℝ 2 μ, (x : Space n → ℝ) =ᵐ[volume] u := by
  obtain ⟨m,a,b⟩ := hu
  have l : MemLp u 2 μ := MemLp.of_bound (m.mono_ac h) a (b.filter_mono h.ae_le)
  exact ⟨l.toLp u,k.ae_eq l.coeFn_toLp⟩

private def marginal (m : Density n) (u : Space n → ℝ) := ∫ x, u x ^ 2 * m.val x
private def coupling (e : BareExponents n) (m w : Density n) (u v : Space n → ℝ) :=
  ∫ z, (u z.1*v z.2) * prob e m w z ∂baseMeasure n

private theorem model_marginal {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {u v : Space n → ℝ} {x : Lp ℝ 2 S.probU} {y : Lp ℝ 2 S.probV}
    (a : (x : Space n → ℝ) =ᵐ[volume] u) (b : (y : Space n → ℝ) =ᵐ[volume] v) :
    marginal m u = ‖x‖^2 ∧ marginal w v = ‖y‖^2 := by
  constructor
  · rw [ltwo_norm_sq,j.2.2.2.1]
    refine integral_congr_ae ?_
    filter_upwards [a,m.pos] with z hz hp
    simp only [hz,Density.input,one_div,rpow_inv_rpow hp.le e.p_pos.ne']
  · rw [ltwo_norm_sq,j.2.2.2.2.1]
    refine integral_congr_ae ?_
    filter_upwards [b,w.pos] with z hz hp
    simp only [hz,Density.input,one_div,rpow_inv_rpow hp.le e.q_pos.ne']

set_option maxHeartbeats 800000 in
private theorem model_coupling {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {u v : Space n → ℝ} {x : Lp ℝ 2 S.probU} {y : Lp ℝ 2 S.probV}
    (hu : BTest volume u) (hv : BTest volume v)
    (a : (x : Space n → ℝ) =ᵐ[volume] u) (b : (y : Space n → ℝ) =ᵐ[volume] v) :
    coupling e m w u v = ⟪x,S.fullOp y⟫ := by
  obtain ⟨me,A,bd⟩ := hu.prod hv
  have hi := (SmoothDependence.frozen_integral e.toGlobal m w).1.bdd_mul (c := A) me bd
  rw [j.2.2.2.2.2, BareBridge.sharpSWConstant_eq_global_sharp]
  unfold coupling prob kernel
  simp only [← mul_div_assoc, integral_div]
  congr 1
  rw [integral_prod _ hi]
  unfold swFunctional
  have ha : ∀ᵐ z ∂baseMeasure n,
      u z.1 * v z.2 * exp (logKernel e.toGlobal m w z) =
        (m.input e.p z.1 * x z.1) * (w.input e.q z.2 * y z.2) *
          swKernel n e.α e.β e.γ z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,
      Measure.quasiMeasurePreserving_snd.ae w.pos,Measure.quasiMeasurePreserving_fst.ae a,
      Measure.quasiMeasurePreserving_snd.ae b,Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero e.toGlobal),
      Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero e.toGlobal),ae_prod_ne e.toGlobal]
      with z hm hw ha hb hx hy hxy
    have ht : exp (logKernel e.toGlobal m w z) =
        m.input e.p z.1 * w.input e.q z.2 * swKernel n e.α e.β e.γ z.1 z.2 := by
      dsimp only [logKernel,Density.input,swKernel]
      rw [rpow_def_of_pos hm,rpow_def_of_pos hw,
        rpow_def_of_pos (norm_pos_iff.mpr hx),rpow_def_of_pos (norm_pos_iff.mpr hy),
        rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
      simp only [BareExponents.toGlobal, ← exp_add]
      congr 1
      ring
    rw [ht,ha,hb]
    ring
  exact integral_congr_ae ((Measure.ae_ae_of_ae_prod ha).mono fun _ hh => integral_congr_ae hh)

private theorem reflect_normal {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (g : IsWeighted e) {v : Space n} (hv : v ≠ 0) {x : Lp ℝ 2 S.probU}
    (a : S.reflectIso v x = -x) [IsProbabilityMeasure S.probU] :
    x ∈ ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ := by
  have k := (fullKernelData S j.2.2.1).2.1 g
  have r : S.reflectIso v (Lp.const 2 S.probU (1:ℝ)) = Lp.const 2 S.probU (1:ℝ) := by
    apply Lp.ext
    filter_upwards [S.reflectIso_ae v (Lp.const 2 S.probU (1:ℝ)),
      Lp.coeFn_const 2 S.probU (1:ℝ),(S.mp_reflectU v).quasiMeasurePreserving.ae
        (Lp.coeFn_const 2 S.probU (1:ℝ))] with z hi hj hl
    rw [hi,hj,hl]
    rfl
  rw [k]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hc
  have ht := (S.reflectIso v).inner_map_map x
    (p • Lp.const 2 S.probU (1:ℝ) + q • S.dilationMode)
  rw [a,map_add,map_smul,map_smul,r,S.dilationMode_radial v hv,inner_neg_left] at ht
  exact neg_eq_self.mp ht

private theorem adj_bounded (S : CenteredSolution e.toGlobal) (x : Lp ℝ 2 S.probU)
    {M : ℝ} (h : ∀ᵐ z ∂S.probU, ‖x z‖ ≤ M) :
    ∀ᵐ y ∂S.probV, ‖(S.fullOp†) x y‖ ≤ M := by
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  filter_upwards [S.fullOp_adj_represents x,S.probV.ae_ne 0] with y hy hy'
  have k := S.swap.fullKernel_row hy'
  rw [S.swap_probV] at k
  rw [show S.swap.fullKernel y = Function.swap S.fullKernel y from funext (fun z => S.fullKernel_swap z y)] at k
  rw [hy.2]
  calc
    _ ≤ ∫ z, ‖Function.swap S.fullKernel y z * x z‖ ∂S.probU := norm_integral_le_integral_norm _
    _ ≤ ∫ z, Function.swap S.fullKernel y z * M ∂S.probU := by
      apply integral_mono_ae hy.1.norm (k.1.mul_const _)
      filter_upwards [h,S.probU.ae_ne 0] with z hz hz'
      have p := S.fullKernel_nonneg_of_ne hz' hy'
      rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ Function.swap S.fullKernel y z from p)]
      exact mul_le_mul_of_nonneg_left hz p
    _ = M := by rw [integral_mul_const,k.2.1,one_mul]

/-! ## The degree-one subspace

In one dimension this is the odd sector. In larger dimensions we
take the span of unrestricted radial multiples of the linear forms.
Taking its closure would leave the operator norm unchanged.
-/

private def firstSpace (μ : Measure (Space n)) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {h : Lp ℝ 2 μ |
    if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
    else ∃ l : Space n, l ≠ 0 ∧ ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l,x⟫}

private theorem reflected_line (hn : n = 1) {l : Space n} (hl : l ≠ 0) (z : Space n) :
    σ l z = -z := by
  have h : (ℝ ∙ l) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton hl]; simpa [Global.Space] using hn.symm)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (show z ∈ ℝ ∙ l from h.symm ▸ Submodule.mem_top)
  rw [← ht,map_smul,OddReflection.reflect_normal,smul_neg]

private theorem first_normal {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (g : IsWeighted e) [IsProbabilityMeasure S.probU] :
    firstSpace S.probU ≤ ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ := by
  apply Submodule.span_le.mpr
  intro h hh
  rw [mem_ofPred_eq] at hh
  split at hh
  · rename_i hn
    have p : S.pole ≠ 0 := norm_ne_zero_iff.mp (S.pole_norm.trans_ne one_ne_zero)
    apply reflect_normal j g p
    apply Lp.ext
    filter_upwards [S.reflectIso_ae S.pole h,Lp.coeFn_neg h,hh.filter_mono S.probU_ac.ae_le]
      with z hr hn' hz
    rw [hr,reflected_line hn p,hz,hn',Pi.neg_apply]
  · obtain ⟨v,hv,A,ha⟩ := hh
    apply reflect_normal j g hv
    apply Lp.ext
    have a := ha.filter_mono S.probU_ac.ae_le
    filter_upwards [S.reflectIso_ae v h,Lp.coeFn_neg h,a,
      (S.mp_reflectU v).quasiMeasurePreserving.ae a] with z hr hn hx ht
    rw [hr,ht,hn,Pi.neg_apply,hx,(σ v).norm_map,OddReflection.reflect_coord,mul_neg]

private def firstNorm (S : CenteredSolution e.toGlobal) :=
  ‖(S.fullOp†).comp (firstSpace S.probU).subtypeL‖

private def normalNorm (S : CenteredSolution e.toGlobal) [IsProbabilityMeasure S.probU] :=
  let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
  ‖(S.fullOp†).comp N.subtypeL‖

private theorem first_compare {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (g : IsWeighted e) [IsProbabilityMeasure S.probU] :
    firstNorm S ≤ normalNorm S := by
  let N := ((ℝ ∙ Lp.const 2 S.probU (1:ℝ)) ⊔ S.linKer)ᗮ
  unfold firstNorm normalNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((S.fullOp†).comp N.subtypeL)) ?_
  intro x
  exact ((S.fullOp†).comp N.subtypeL).le_opNorm ⟨x.val,first_normal j g x.property⟩

private theorem first_test_bound {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {u v : Space n → ℝ} (hu : BTest volume u) (hv : BTest volume v)
    {l : Space n} (hl : l ≠ 0) (a : ∀ᵐ z, u (σ l z) = -u z)
    (r : ∃ H : ℝ → ℝ, ∀ᵐ z, u z = H ‖z‖ * ⟪l,z⟫) :
    (coupling e m w u v)^2 ≤ firstNorm S ^ 2 * marginal m u * marginal w v := by
  have := S.probU_prob
  have := S.probV_prob
  obtain ⟨x,b⟩ := BTest.lift hu S.probU_ac S.volume_ac_probU
  obtain ⟨y,c⟩ := BTest.lift hv S.probV_ac S.volume_ac_probV
  have f : x ∈ firstSpace S.probU := by
    apply Submodule.subset_span
    rw [mem_ofPred_eq]
    split
    · rename_i hn
      filter_upwards [b,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae b,a]
        with z hz ht ha
      rw [reflected_line hn hl] at ha
      exact ht.trans (ha.trans (congrArg Neg.neg hz.symm))
    · obtain ⟨H,hH⟩ := r
      exact ⟨l,hl,H,(b.and hH).mono fun _ hx => hx.1.trans hx.2⟩
  have k : ‖(S.fullOp†) x‖ ≤ firstNorm S * ‖x‖ :=
    ((S.fullOp†).comp (firstSpace S.probU).subtypeL).le_opNorm ⟨x,f⟩
  obtain ⟨i₁,i₂⟩ := model_marginal j b c
  rw [i₁,i₂,model_coupling j hu hv b c,← ContinuousLinearMap.adjoint_inner_left,
    ← mul_pow,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right k (norm_nonneg _))) _

/- The unweighted translation and its image saturate the squared
correlation inequality. Both can be kept fixed as physical functions. -/
set_option maxHeartbeats 900000 in
private theorem saturated_test (o : IsUnweightedSymmetric e) (r : medianPair m w)
    (h : value e m w = sharpConst e.toGlobal) :
    ∃ (u v : Space n → ℝ) (l : Space n), BTest volume u ∧ BTest volume v ∧
      l ≠ 0 ∧ (∀ᵐ z, u (σ l z) = -u z) ∧
      (∃ H : ℝ → ℝ, ∀ᵐ z, u z = H ‖z‖ * ⟪l,z⟫) ∧ 0 < marginal m u * marginal w v ∧
      (coupling e m w u v)^2 = (e.p-1)*(e.q-1)*(marginal m u * marginal w v) := by
  obtain ⟨S,j⟩ := median_model r h
  let l := S.pole
  let x := S.transLinear o.1 o.2 l
  let y := (S.fullOp†) x
  have hl : l ≠ 0 := norm_ne_zero_iff.mp (S.pole_norm.trans_ne one_ne_zero)
  have nx : x ≠ 0 := by
    intro a
    exact hl (OddReflection.translation_injective (S.unweightedSystem o.1 o.2)
      (show S.transLinear o.1 o.2 l = S.transLinear o.1 o.2 0 from a.trans (map_zero _).symm))
  have k : x = (e.P*e.Q) • S.fullOp y :=
    S.mem_linKer_iff.mp (S.transLinear_mem_linKer o.1 o.2 l)
  have ny : y ≠ 0 := fun p => nx (by simpa only [p,map_zero,smul_zero] using k)
  have := S.probU_nullSingleton
  obtain ⟨M,_,hb⟩ := S.score_bdd o.1 o.2
  have bx : ∀ᵐ z ∂S.probU, ‖x z‖ ≤ M*‖l‖ := by
    filter_upwards [S.transMode_ae o.1 o.2 l,S.probU.ae_ne 0] with z he hz
    change ‖S.transMode o.1 o.2 l z‖ ≤ _
    rw [he, Real.norm_eq_abs]
    exact (hb _ _ hz).1
  have u : BTest volume (x : Space n → ℝ) :=
    ⟨(Lp.memLp x).1.mono_ac S.volume_ac_probU,_,bx.filter_mono S.volume_ac_probU.ae_le⟩
  have v : BTest volume (y : Space n → ℝ) :=
    ⟨(Lp.memLp y).1.mono_ac S.volume_ac_probV,_,
      (adj_bounded S x bx).filter_mono S.volume_ac_probV.ae_le⟩
  have r₁ : (x : Space n → ℝ) =ᵐ[volume] (x : Space n → ℝ) := .rfl
  have r₂ : (y : Space n → ℝ) =ᵐ[volume] (y : Space n → ℝ) := .rfl
  obtain ⟨a,b⟩ := model_marginal j (x := x) (y := y) r₁ r₂
  have pos : 0 < marginal m x * marginal w y := by
    rw [a,b]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nx))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ny))
  refine ⟨x,y,l,u,v,hl,?_,?_,pos,?_⟩
  · apply Eventually.filter_mono S.volume_ac_probU.ae_le
    filter_upwards [S.reflectIso_ae l x,Lp.coeFn_neg x] with z hz ha
    rw [show S.reflectIso l x = -x from S.transLinear_odd o.1 o.2 l] at hz
    exact hz.symm.trans ha
  · refine ⟨fun r => -deriv S.uRad r / r / S.uRad r,?_⟩
    filter_upwards [S.volume_ac_probU.ae_eq (S.transMode_ae o.1 o.2 l),
      ae_ne_zero e.toGlobal] with z h₁ h₂
    change S.transMode o.1 o.2 l z = _
    rw [h₁,S.score_eq_radial h₂,S.uRad_eq h₂,OddReflection.translation]
    ring
  have c : ⟪x,S.fullOp y⟫ = ‖y‖^2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_self_eq_norm_sq y
  have d : ‖x‖^2 = e.P*e.Q*‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [k]
    rw [real_inner_smul_right,c]
  rw [model_coupling j (x := x) (y := y) u v r₁ r₂,c,a,b,d]
  have p := sub_pos.mpr e.hp
  have q := sub_pos.mpr e.hq
  unfold BareExponents.P BareExponents.Q
  field_simp

private theorem test_limit_l1 {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g u : X → ℝ} (hu : BTest μ u) (hf : ∀ i, Integrable (f i) μ)
    (hg : Integrable g μ) (l : Tendsto (fun i => ∫ x, |f i x - g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, u x * f i x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)) := by
  obtain ⟨me,M,h⟩ := hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k := l.const_mul M
  rw [mul_zero] at k
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) k
  rw [← integral_sub ((hf i).bdd_mul me h) (hg.bdd_mul me h),← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (((hf i).bdd_mul me h).sub (hg.bdd_mul me h)).norm
    (((hf i).sub hg).abs.const_mul _) ?_
  filter_upwards [h] with x hx
  simp only [← mul_sub,norm_mul,Real.norm_eq_abs] at hx ⊢
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem joint_limit (z : Tendsto (SmoothAnalytic.coord ∘ E) atTop (𝓝 (SmoothAnalytic.coord e)))
    {a c : ℕ → Density n} (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (f : value e m w = sharpConst e.toGlobal)
    (l : ∀ᵐ x, Tendsto (fun i => log ((a i).val x)) atTop (𝓝 (log (m.val x))))
    (r : ∀ᵐ x, Tendsto (fun i => log ((c i).val x)) atTop (𝓝 (log (w.val x)))) :
    Tendsto (fun i => ∫ x, |prob (E i) (a i) (c i) x - prob e m w x| ∂baseMeasure n)
      atTop (𝓝 0) := by
  let p := fun i => prob (E i) (a i) (c i)
  let q := prob e m w
  let d := fun i x => |p i x-q x|-(p i x-q x)
  have dp (i) (x) : 0 < p i x :=
    div_pos (exp_pos _) (sharpConst_pos _)
  have dq' (x) : 0 < q x := div_pos (exp_pos _) (sharpConst_pos _)
  have ip (i) := (prob_integral (E i) (a i) (c i)).1
  have iq := (prob_integral e m w).1
  have j (i) : Integrable (d i) (baseMeasure n) :=
    ((ip i).sub iq).abs.sub ((ip i).sub iq)
  have b (i) : ∀ᵐ x ∂baseMeasure n, ‖d i x‖ ≤ 2*q x := by
    refine ae_of_all _ fun x => ?_
    unfold d
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
    rcases le_total (p i x) (q x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [dp i x]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [dq' x]
  have t : ∀ᵐ x ∂baseMeasure n, Tendsto (fun i => d i x) atTop (𝓝 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae l,
      Measure.quasiMeasurePreserving_snd.ae r] with x hx hy
    have k' := kernel_limit (z := x) (a := a) (b := c) (m := m) (w := w) z hx hy
    have k'' : Tendsto (fun i => p i x) atTop (𝓝 (q x)) :=
      k'.div (sharp_global_limit z) (sharpConst_pos _).ne'
    have v := k''.sub_const (q x)
    simpa only [sub_self,abs_zero] using! v.abs.sub v
  have l' := tendsto_integral_of_dominated_convergence (fun x => 2*q x)
    (fun i => (j i).1) (iq.const_mul 2) b t
  rw [integral_zero] at l'
  refine l'.congr fun i => ?_
  unfold d p q
  rw [integral_sub (f := fun x => |prob (E i) (a i) (c i) x - prob e m w x|)
    (g := fun x => prob (E i) (a i) (c i) x - prob e m w x) ((ip i).sub iq).abs ((ip i).sub iq)]
  simp only [integral_sub (ip i) iq,(prob_integral _ _ _).2.1,k i,f,
    div_self (sharpConst_pos _).ne',sub_self,sub_zero]

private theorem critical_limit (z : Tendsto (SmoothAnalytic.coord ∘ E) atTop
    (𝓝 (SmoothAnalytic.coord e))) :
    Tendsto (fun i => ((E i).p-1)*((E i).q-1)) atTop (𝓝 ((e.p-1)*(e.q-1))) := by
  have a : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := z.fst_nhds
  have b : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := z.snd_nhds.fst_nhds
  have p := a.inv₀ (one_div_pos.mpr e.p_pos).ne'
  have q := b.inv₀ (one_div_pos.mpr e.q_pos).ne'
  simp only [one_div,inv_inv] at p q
  exact (p.sub_const 1).mul (q.sub_const 1)

private theorem gap_formula (e : BareExponents n) (s : ℝ) :
    angularGap e s = 1-s^2/((e.p-1)*(e.q-1)) := by
  unfold angularGap BareExponents.P BareExponents.Q
  rw [one_div_mul_one_div,one_div,inv_mul_eq_div]

private theorem vanish_by_test (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {s : ℕ → ℝ} (u : ∀ i, cn (E i) ≤ angularRoot (E i) (s i))
    (v : Tendsto (fun i => (s i)^2) atTop (𝓝 ((e.p-1)*(e.q-1)))) :
    Tendsto (fun i => cn (E i)) atTop (𝓝 0) := by
  have a := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have k := (v.div (critical_limit (coord_limit o h t)) a.ne').const_sub 1
  rw [div_self a.ne', sub_self] at k
  have r := (block_tendsto o h t).1.mul k
  rw [mul_zero] at r
  have pc (i) : 0 < cn (E i) := (positive_local_exact_nonneg (E i)).2.1
  refine squeeze_zero (fun i => (pc i).le) (fun i => (u i).trans ?_) r
  change angularRoot (E i) (s i) ≤ dq (E i).p *
    (1 - s i ^ 2 / (((E i).p-1)*((E i).q-1)))
  rw [← gap_formula]
  obtain ⟨p,_,d⟩ := determinant (E i) (s i)
  apply le_of_mul_le_mul_right _ (block_pos (E i).hq)
  refine (mul_le_mul_of_nonneg_left (show dq (E i).q ≤ dq (E i).p + dq (E i).q -
    angularRoot (E i) (s i) by linarith) ((pc i).le.trans (u i))).trans ?_
  rw [d]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1000000 in
private theorem median_sector_limit (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {a c : ℕ → Density n} (r : ∀ i, medianPair (a i) (c i))
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (q : medianPair m w) (f : value e m w = sharpConst e.toGlobal)
    (l : ∀ᵐ x, Tendsto (fun i => log ((a i).val x)) atTop (𝓝 (log (m.val x))))
    (d : ∀ᵐ x, Tendsto (fun i => log ((c i).val x)) atTop (𝓝 (log (w.val x))))
    {S : ∀ i, CenteredSolution (E i).toGlobal} (J : ∀ i, Model (S i) (a i) (c i))
    (bound : ∀ i, firstNorm (S i) ^ 2 < ((E i).p-1)*((E i).q-1)) :
    Tendsto (fun i => firstNorm (S i) ^ 2) atTop (𝓝 ((e.p-1)*(e.q-1))) := by
  obtain ⟨u,v,y,hu,hv,hy,odd,fst,p,eq⟩ := saturated_test o q f
  have low := fun i => first_test_bound (J i) hu hv hy odd fst
  have z := coord_limit o h t
  have x₁ : Tendsto (fun i => marginal (a i) u) atTop (𝓝 (marginal m u)) :=
    test_limit_l1 (f := fun i => (a i).val) (BTest.square hu) (fun i => (a i).int) m.int
      (l1_of_logs (fun i => (r i).1) q.1 l)
  have x₂ : Tendsto (fun i => marginal (c i) v) atTop (𝓝 (marginal w v)) :=
    test_limit_l1 (f := fun i => (c i).val) (BTest.square hv) (fun i => (c i).int) w.int
      (l1_of_logs (fun i => (r i).2.1) q.2.1 d)
  have b : Tendsto (fun i => coupling (E i) (a i) (c i) u v) atTop (𝓝 (coupling e m w u v)) :=
    test_limit_l1 (f := fun i => prob (E i) (a i) (c i)) (BTest.prod hu hv)
      (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
      (joint_limit (a := a) (c := c) z k f l d)
  have j := (b.pow 2).div (x₁.mul x₂) p.ne'
  rw [eq,mul_div_cancel_right₀ _ p.ne'] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' j (critical_limit z) ?_
    (Eventually.of_forall fun i => (bound i).le)
  filter_upwards [(x₁.mul x₂).eventually_const_lt p] with i hi
  exact (div_le_iff₀ hi).mpr ((low i).trans_eq (mul_assoc _ _ _))

private theorem sector_limit (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {a c : ℕ → Density n} (r : ∀ i, medianPair (a i) (c i))
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    {S : ∀ i, CenteredSolution (E i).toGlobal} (J : ∀ i, Model (S i) (a i) (c i))
    (bound : ∀ i, firstNorm (S i) ^ 2 < ((E i).p-1)*((E i).q-1)) :
    Tendsto (fun i => firstNorm (S i) ^ 2) atTop (𝓝 ((e.p-1)*(e.q-1))) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,m,w,hψ,q,f,l,d⟩ := compact_densities (d := E ∘ φ) (a := a ∘ φ) (b := c ∘ φ)
    ((coord_limit o h t).comp hφ) (fun _ => r _) (fun _ => k _)
  exact ⟨ψ,median_sector_limit (E := E ∘ φ ∘ ψ) (a := a ∘ φ ∘ ψ) (c := c ∘ φ ∘ ψ)
    (S := fun i => S (φ (ψ i))) o (fun _ => h _) ((t.comp hφ).comp hψ.tendsto_atTop)
    (fun _ => r _) (fun _ => k _) q f l d (fun _ => J _) (fun _ => bound _)⟩

open private fullOp_bare_ae fullCompact full_row full_col spectral_lower bare_positive_seq
  from HlsLean.Foundations.LocalBianchiEgnell

local notation "𝑨[" n "," d "," r "," z "]" =>
  (let e : BareExponents n := d
   ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧
            C ((C†) x) = σ ^ 2 • x) ∧
          let J := Submodule.span ℝ {h : Lp ℝ 2 μ |
            if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
            else ∃ l : EuclideanSpace ℝ (Fin n), l ≠ 0 ∧ ∃ H : ℝ → ℝ,
              ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l,x⟫}
          J ≤ N ∧ r = σ ∧ z = ‖(C†).comp J.subtypeL‖)

set_option maxHeartbeats 1600000 in
private theorem physical_norms {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (g : IsWeighted e) :
    ∃ s : ℝ, 𝑨[n,e,s,firstNorm S] ∧ 0 ≤ firstNorm S ∧ firstNorm S ≤ s ∧
      s^2 < (e.p-1)*(e.q-1) ∧ cn e ≤ angularRoot e s ∧
      min (floorCost e) (angularRoot e s) ≤ cn e := by
  have := S.probU_prob
  have := S.probV_prob
  let s := normalNorm S
  have hσ : 0 < s := normal_pos S j.2.2.1
  have v := (normal_spectrum S j.2.2.1).1
  have hc := (positive_local_exact_nonneg e).2
  have hn := bare_positive_seq (b := e) (L := cn e) hc.2.2.2
  have b := spectral_lower j.1 j.2.1 j.2.2.1 j.2.2.2 hn
  have a : floorCost e ≤ min (kappa e.p) (kappa e.q) :=
    (min_le_left _ _).trans (min_le_min (half_le_self (kappa_pos e.hp).le)
      (half_le_self (kappa_pos e.hq).le))
  refine ⟨s,?_,norm_nonneg ((S.fullOp†).comp (firstSpace S.probU).subtypeL),
    first_compare j g,v,path_upper (spectral_path j.1 j.2.1 j.2.2.1 j.2.2.2 hσ),
    (min_le_min a le_rfl).trans b⟩
  refine ⟨S.U,S.V,m.input e.p,w.input e.q,(isBarePotentialSystem_iff_global_solves e _ _).mpr
    S.toSolves,j.1,j.2.1,S.probU,S.probV,?_,S.probU_prob,S.probV_prob,
    S.fullOp,Lp.const 2 S.probU (1:ℝ),Lp.const 2 S.probV (1:ℝ),S.linKer,
    fullOp_bare_ae S,fullCompact S,Lp.coeFn_const _ _ _,Lp.coeFn_const _ _ _,
    full_row S,full_col S,j.2.2.1,fun _ => S.mem_linKer_iff,(fullKernelData S j.2.2.1).1,
    hσ,Real.lt_sqrt_of_sq_lt v,critical_lt_one e,(normal_spectrum S j.2.2.1).2 hσ,
    first_normal j g,rfl,rfl⟩
  dsimp only
  rw [← mass_eq_integral S]
  exact ⟨S.probU_eq_withDensity,S.probV_eq_withDensity⟩

private theorem price_equality {s : ℝ} (l : cn e < floorCost e)
    (a : cn e ≤ angularRoot e s) (b : min (floorCost e) (angularRoot e s) ≤ cn e) :
    cn e = angularRoot e s ∧ ∀ R ∈ families e, localCoefficient R = cn e := by
  refine ⟨le_antisymm a ((min_le_iff.mp b).resolve_left (not_le.mpr l)),?_⟩
  obtain ⟨r,_,k⟩ := normal_value e
  have u := k (ratios e) (by simp [families])
  rw [local_nonneg] at u
  have j := le_antisymm u.2 ((min_le_iff.mp u.1).resolve_left (not_le.mpr l))
  intro R hR
  have v := k R hR
  rw [← j,min_eq_right l.le] at v
  exact le_antisymm v.2 v.1

private theorem vanishing_gap (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0)) {s : ℕ → ℝ}
    (v : Tendsto (fun i => (s i)^2) atTop (𝓝 ((e.p-1)*(e.q-1)))) :
    Tendsto (fun i => angularGap (E i) (s i)) atTop (𝓝 0) := by
  have a := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have k := (v.div (critical_limit (coord_limit o h t)) a.ne').const_sub 1
  rw [div_self a.ne',sub_self] at k
  exact k.congr fun i => (gap_formula (E i) (s i)).symm

private theorem root_formula (e : BareExponents n) (s : ℝ) (h : s^2 < (e.p-1)*(e.q-1)) :
    angularRoot e s = (dq e.p+dq e.q-√((dq e.p-dq e.q)^2+16*s^2/(e.p^2*e.q^2)))/2 :=
  (Stability.normal_spectral e.hp e.hq h).2

private theorem gap_difference (e : BareExponents n) (s z : ℝ) :
    angularGap e z - angularGap e s = e.P*e.Q*(s^2-z^2) := by
  unfold angularGap
  ring

private theorem joint_rate_iff (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    {s z : ℕ → ℝ} (k : ∀ᶠ i in atTop, ∀ R ∈ families (E i),
      localCoefficient R = angularRoot (E i) (s i)) (L : ℝ) :
    (let T := fun i => totalWeight (E i)
     let A := L*(1/dq e.p + 1/dq e.q)
     ((∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i), |localCoefficient R/T i - L| < ε) ∧
        Tendsto (fun i => angularGap (E i) (z i)/T i) atTop (𝓝 A)) ↔
     (Tendsto (fun i => angularGap (E i) (s i)/T i) atTop (𝓝 A) ∧
        Tendsto (fun i => ((s i)^2-(z i)^2)/T i) atTop (𝓝 0))) := by
  intro T A
  have j : (∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i), |localCoefficient R/T i - L| < ε) ↔
      Tendsto (fun i => angularGap (E i) (s i)/T i) atTop (𝓝 A) := by
    rw [← rate_equivalence o h g t]
    constructor
    · intro u
      refine Metric.tendsto_nhds.mpr fun ε p => ?_
      filter_upwards [k,u ε p] with i hi ui
      rw [Real.dist_eq,← hi (ratios (E i)) (by simp [families])]
      exact ui _ (by simp [families])
    · intro u ε p
      filter_upwards [k,Metric.tendsto_nhds.mp u ε p] with i hi ui
      intro R hr
      rw [hi _ hr]
      exact ui
  rw [j,and_congr_right_iff]
  intro m
  have r := critical_limit (coord_limit o h t)
  have p := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  have d (i) : (angularGap (E i) (z i)/T i - angularGap (E i) (s i)/T i) *
      (((E i).p-1)*((E i).q-1)) = ((s i)^2-(z i)^2)/T i := by
    have a := sub_pos.mpr (E i).hp
    have b := sub_pos.mpr (E i).hq
    rw [← sub_div,gap_difference]
    unfold BareExponents.P BareExponents.Q
    have u : 0 < T i := g i
    field_simp
  constructor
  · intro q
    have v := (q.sub m).mul r
    rw [sub_self,zero_mul] at v
    exact v.congr d
  · intro q
    have v := (q.div r p.ne').add m
    rw [zero_div,zero_add] at v
    refine v.congr fun i => ?_
    have a := mul_pos (sub_pos.mpr (E i).hp) (sub_pos.mpr (E i).hq)
    simp only [Pi.div_apply]
    rw [← d i,mul_div_cancel_right₀ _ a.ne',sub_add_cancel]

set_option maxHeartbeats 2400000 in
/-- For small weights the three physical local constants coincide exactly.
The normal norm and the norm on degree one both converge to the critical
value. The last equivalence quantifies the additional comparison of the
two norms needed for simultaneous first-order asymptotics. -/
theorem bare_theorem_5_local_and_angular_limits {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0)) :
    ∃ s z : ℕ → ℝ, (∀ i, 𝑨[n,E i,s i,z i] ∧ 0 ≤ z i ∧ z i ≤ s i ∧
        (s i)^2 < ((E i).p-1)*((E i).q-1)) ∧
      let T := fun i => (E i).β+(E i).γ
      let d := fun p : ℝ => 2*(p-1)/p^2
      let R := fun i => (d (E i).p + d (E i).q -
        √((d (E i).p-d (E i).q)^2+16*(s i)^2/((E i).p^2*(E i).q^2)))/2
      let D := fun (a : ℕ → ℝ) i => 1-(E i).P*(E i).Q*(a i)^2
      Tendsto (fun i => (z i)^2) atTop (𝓝 ((e.p-1)*(e.q-1))) ∧
      Tendsto (fun i => (s i)^2) atTop (𝓝 ((e.p-1)*(e.q-1))) ∧
      Tendsto (D z) atTop (𝓝 0) ∧ Tendsto (D s) atTop (𝓝 0) ∧
      Tendsto R atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, ∀ P ∈ 𝑲[E i], 𝑯[P] = R i) ∧
      ∀ L : ℝ, let A := L*(1/d e.p+1/d e.q)
        ((∀ ε > 0, ∀ᶠ i in atTop, ∀ P ∈ 𝑲[E i], |𝑯[P]/T i - L| < ε) ∧
          Tendsto (fun i => D z i/T i) atTop (𝓝 A)) ↔
        (Tendsto (fun i => D s i/T i) atTop (𝓝 A) ∧
          Tendsto (fun i => ((s i)^2-(z i)^2)/T i) atTop (𝓝 0)) := by
  choose a c r k using fun i => median_attained (E i)
  choose S J using fun i => median_model (r i) (k i)
  choose s H p v u up lo using fun i => physical_norms (J i) (g i)
  let z := fun i => firstNorm (S i)
  refine ⟨s,z,fun i => ⟨H i,p i,v i,u i⟩,?_⟩
  intro T d R D
  have b (i) : z i ^ 2 ≤ (s i)^2 := pow_le_pow_left₀ (p i) (v i) _
  have zl := sector_limit (E := E) (a := a) (c := c) (S := S) o h t r k J
    (fun i => (b i).trans_lt (u i))
  have sl := tendsto_of_tendsto_of_tendsto_of_le_of_le zl (critical_limit (coord_limit o h t))
    b (fun i => (u i).le)
  have q := vanish_by_test o (E := E) h t up sl
  have eq : ∀ᶠ i in atTop, cn (E i) = angularRoot (E i) (s i) ∧
      ∀ P ∈ families (E i), localCoefficient P = cn (E i) := by
    filter_upwards [q.eventually_lt (floor_limit o (E := E) h t) (floor_pos e)] with i hi
    exact price_equality hi (up i) (lo i)
  have d' (i) : angularRoot (E i) (s i) = R i := root_formula _ _ (u i)
  refine ⟨zl,sl,vanishing_gap (E := E) o h t (s := z) zl,
    vanishing_gap (E := E) o h t sl,q.congr' (eq.mono fun i hi => hi.1.trans (d' i)),?_,?_⟩
  · filter_upwards [eq] with i hi
    exact fun P hP => (hi.2 P hP).trans (hi.1.trans (d' i))
  · intro L
    exact joint_rate_iff (E := E) (s := s) (z := z) o h g t
      (eq.mono fun i hi P hP => (hi.2 P hP).trans hi.1) L

/-- Small distance to the dilation orbit forces a small translation.
The argument uses the mass excess over a fixed radial level. -/
private theorem small_shift (C : Center e m w) {v : Space n} (hv : ‖v‖ = 1)
    {a : ℝ} (p : 0 < a) : ∃ δ > 0, ∀ h : ℝ, transCost m.val w.val v h ≤ δ → h < a := by
  let z := a • v
  have pz : ‖z‖ = a := by unfold z; rw [norm_smul,hv,Real.norm_of_nonneg p.le,mul_one]
  let f := fun x => (max (√(m.val x)-√(m.val z)) 0)^2
  have i : Continuous f := by
    have u := C.cm
    unfold f
    fun_prop
  have b : Integrable f := by
    apply m.int.mono' i.aestronglyMeasurable
    filter_upwards with x
    have h : max (√(m.val x)-√(m.val z)) 0 ≤ √(m.val x) :=
      max_le (sub_le_self _ (sqrt_nonneg _)) (sqrt_nonneg _)
    rw [Real.norm_of_nonneg (show 0 ≤ f x from sq_nonneg _)]
    exact (pow_le_pow_left₀ (le_max_right _ _) h 2).trans_eq (Real.sq_sqrt (C.pm _).le)
  have j : 0 < ∫ x, f x := by
    apply (integral_nonneg (fun _ => sq_nonneg _)).lt_of_ne
    intro q
    have k := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) b).mp q.symm
    have l := Measure.eq_of_ae_eq k i continuous_const
    let y := (a/2) • v
    have hy : ‖y‖ = a/2 := by simp only [y,norm_smul,hv,Real.norm_of_nonneg (half_pos p).le,mul_one]
    have u := C.rm.2 y z (norm_pos_iff.mp (hy.trans_gt (half_pos p)))
      (by rw [hy,pz]; linarith)
    have t := Real.sqrt_lt_sqrt (C.pm _).le u
    have w : 0 < f y := sq_pos_of_pos ((sub_pos.mpr t).trans_le (le_max_left _ _))
    exact w.ne' (congrFun l y)
  refine ⟨(∫ x, f x)/8,by positivity,fun h hd => ?_⟩
  by_contra! ha
  let A := shifted m (-(h • v))
  have k : (∫ x, f x) / 4 ≤ oddCost A := by
    unfold oddCost
    rw [← integral_sub_right_eq_self f (h • v)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have u : Integrable (fun x => f (x-h • v)) := by
      simpa only [sub_eq_add_neg] using b.comp_add_right (-(h • v))
    apply integral_mono u (odd_integrable A)
    intro x
    let y := x-h • v
    let w := -x-h • v
    change f y ≤ (√(m.val (x+ -(h • v)))-√(m.val (-x+ -(h • v))))^2
    rw [← sub_eq_add_neg,← sub_eq_add_neg]
    by_cases hy : a ≤ ‖y‖
    · have l := (antitone_density C.pm C.rm).2 z y (norm_pos_iff.mp (pz.trans_gt p))
        (pz.trans_le hy)
      rw [show f y = 0 by unfold f; rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt l))]; norm_num]
      exact sq_nonneg _
    have hl : a ≤ ‖w‖ := by
      have t := norm_add_le y w
      rw [show y+w = -((2*h) • v) by unfold y w; module,norm_neg,norm_smul,hv,
        Real.norm_of_nonneg (mul_pos two_pos (p.trans_le ha)).le,mul_one] at t
      linarith
    have s := Real.sqrt_le_sqrt ((antitone_density C.pm C.rm).2 z w
      (norm_pos_iff.mp (pz.trans_gt p)) (pz.trans_le hl))
    by_cases u' : √(m.val y) ≤ √(m.val z)
    · rw [show f y = 0 by unfold f; rw [max_eq_right (sub_nonpos.mpr u')]; norm_num]
      exact sq_nonneg _
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (sub_le_sub_left s _) (sub_nonneg.mpr (s.trans (le_of_not_ge u')))
  have l : oddCost A ≤ transCost m.val w.val v h := by
    apply le_csInf (nonempty_Ioi.image _)
    rintro _ ⟨d,hd,rfl⟩
    exact (trans_at_bounds m C.pm C.rm v h hd).1.trans (le_add_of_nonneg_right
      (integral_nonneg fun _ => sq_nonneg _))
  linarith

/-! ## Closing the lower and upper bounds on annuli

The inner and outer radii are squared Mazur distances. In the iterated
limit the weight goes to zero first. The diagonal version gives a single
inner cutoff for both constants and for all three classes.
-/
private def band (d : BareExponents n) (S : Set ℝ) (L ε : ℝ) :=
  ∀ R ∈ families d, (R S).Nonempty ∧ |sInf (R S)/totalWeight d - L| < ε

private theorem band_criterion {S : Set ℝ} {L ε : ℝ} (g : IsWeighted e) (p : 0 < ε)
    (lo : ∀ a ∈ complexPrices e S, L-ε/2 < a/totalWeight e)
    (hi : ∃ a ∈ ratios e S, a/totalWeight e < L+ε) :
    band e S L ε := by
  intro R hR
  obtain ⟨c,_,b⟩ := price_bounds _ hR
  obtain ⟨a,ha,u⟩ := hi
  have m := (b S).1 ha
  have n : (R S).Nonempty := ⟨a,m⟩
  have t : 0 < totalWeight e := g
  have j : L - ε/2 ≤ sInf (R S)/totalWeight e := by
    rw [le_div_iff₀ t]
    exact le_csInf n fun _ hx => ((lt_div_iff₀ t).mp (lo _ (into_complex hR S hx))).le
  have k := (div_le_div_of_nonneg_right (csInf_le (show BddBelow (R S) from
    ⟨c,fun _ hx => ((b S).2 hx).1⟩) m) t.le).trans_lt u
  exact ⟨n,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem small_band (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {L : ℝ} (pl : 0 < L)
    (j : Tendsto (q_w m.val w.val v b) (𝓝[>] 0) (𝓝 L)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      band (E i) (Icc δ U) L ε := by
  obtain ⟨s,ps,sl⟩ := exists_between (max_lt (sub_lt_self L (half_pos p)) pl)
  have pk := (le_max_left _ _).trans_lt ps
  have ks := (le_max_right _ _).trans_lt ps
  obtain ⟨a,pa,f⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (j.eventually_const_lt sl)
  obtain ⟨D,pD,jD⟩ := small_shift C hv (show 0 < a from pa)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds pD)] with U pU hU
  have lo (r : ℝ) (pr : 0 < r) (hr : transCost m.val w.val v r ≤ U) :
      s < q_w m.val w.val v b r := f ⟨pr,jD r (hr.trans hU.le)⟩
  have d := (reduced_asymptotic C o hv (split_bounds g l)).2.2.2.2.1
  have e₀ : Tendsto (transCost m.val w.val v) (𝓝[>] 0) (𝓝 0) := by
    have v' := d.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at v'
    exact v'.congr' ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono fun r pr =>
      div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (show 0 < r from pr))))
  obtain ⟨r,pr,dU,hq⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((e₀.eventually_lt_const (show 0 < U from pU)).and
      (j.eventually_lt_const (lt_add_of_pos_right _ p)))).exists
  obtain ⟨u,q,d',z⟩ := test_limit C o h g t l hv pr
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds q.1)] with δ pd hd
  filter_upwards [complex_annulus C o h g t l hv pk ks lo pd,d'.eventually_const_lt hd,
    d'.eventually_lt_const dU,z.eventually_lt_const hq] with i a b c y
  apply band_criterion (g i) p a
  exact ⟨_,⟨_,_,u i,(show 0 < δ from pd).trans b,⟨b.le,c.le⟩,rfl⟩,y⟩

private theorem schedule (P : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∀ᶠ i in atTop, P (s i) i := by
  classical
  let s := fun i => Nat.findGreatest (fun j => P j i) i
  refine ⟨s,tendsto_atTop.mpr fun j => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop j,h j] with i hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun j => P j i) (Nat.zero_le i) hi

private theorem band_enlarge {A B D : Set ℝ} {L a b ε : ℝ} (g : IsWeighted e)
    (i : A ⊆ B) (j : B ⊆ D) (x : band e A L a) (y : band e D L b)
    (pa : a ≤ ε) (pb : b ≤ ε) : band e B L ε := by
  intro R r
  obtain ⟨p,h⟩ := x _ r
  obtain ⟨_,k⟩ := y _ r
  obtain ⟨c,_,hR⟩ := price_bounds _ r
  have bb (S) : BddBelow (R S) := ⟨c,fun _ u => ((hR _).2 u).1⟩
  have m := p.mono (price_mono r i)
  have h₁ : sInf (R B) ≤ sInf (R A) :=
    le_csInf p fun _ hx => csInf_le (bb _) (price_mono r i hx)
  have h₂ : sInf (R D) ≤ sInf (R B) :=
    le_csInf m fun _ hx => csInf_le (bb _) (price_mono r j hx)
  have pt : 0 < totalWeight e := g
  refine ⟨m,abs_lt.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg pb).trans_lt ((abs_lt.mp k).1.trans_le
      (sub_le_sub (div_le_div_of_nonneg_right h₂ pt.le) le_rfl))
  · exact (sub_le_sub (div_le_div_of_nonneg_right h₁ pt.le) le_rfl).trans_lt
      ((abs_lt.mp h).2.trans_le pa)

private theorem diagonal_bands {G L : ℝ} (g : ∀ i, IsWeighted (E i))
    (x : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, band (E i) (Ici δ) G ε)
    (y : ∀ ε > 0, ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      band (E i) (Icc δ U) L ε) :
    ∃ d u : ℕ → ℝ, (∀ i, 0 < d i ∧ d i < u i) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, band (E i) (Ici (d i)) G ε) ∧
      (∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) → (∀ᶠ i in atTop, u i ≤ w i) →
        ∀ ε > 0, ∀ᶠ i in atTop, band (E i) (Icc (d i) (w i)) L ε) := by
  let a := fun i : ℕ => 1/((i:ℝ)+1)
  have p (i) : 0 < a i := by unfold a; positivity
  have t : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have qs (j : ℕ) : ∃ U ∈ Ioo 0 (a j), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      band (E i) (Icc δ U) L (a j) := by
    exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (a j) from Ioo_mem_nhdsGT (p j)).and
      (y _ (p j))).exists
  choose U hU q using qs
  have qd (j : ℕ) : ∃ δ ∈ Ioo 0 (U j), ∀ᶠ i in atTop, band (E i) (Ici δ) G (a j) ∧
      ∀ k ∈ Finset.range (j+1), band (E i) (Icc δ (U k)) L (a k) := by
    have r := (eventually_all_finset (Finset.range (j+1))).mpr fun k _ => q k
    obtain ⟨δ,hδ,v,w⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (U j) from
      Ioo_mem_nhdsGT (hU j).1).and ((x _ (p j)).and r)).exists
    exact ⟨δ,hδ,v.and ((eventually_all_finset _).mpr w)⟩
  choose d hd k using qd
  obtain ⟨s,hs,ps⟩ := schedule _ k
  have h := squeeze_zero (fun i => (hU i).1.le) (fun i => (hU i).2.le) t
  have h' := squeeze_zero (fun i => (hd i).1.le) (fun i => (hd i).2.le) h
  refine ⟨d ∘ s,U ∘ s,fun i => hd _,h'.comp hs,h.comp hs,?_,?_⟩
  · intro ε pe
    filter_upwards [ps,(t.comp hs).eventually_lt_const pe] with i hi l
    exact band_enlarge (g i) Subset.rfl Subset.rfl hi.1 hi.1 l.le l.le
  intro w tw vw ε pe
  obtain ⟨j,hj⟩ := (t.eventually_lt_const pe).exists
  filter_upwards [ps,(t.comp hs).eventually_lt_const pe,hs.eventually (eventually_ge_atTop j),
    tw.eventually_lt_const (hU j).1,vw] with i hi pi ji wi vi
  exact band_enlarge (g i) (Icc_subset_Icc le_rfl vi) (Icc_subset_Icc le_rfl wi.le)
    (hi.2 (s i) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    (hi.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le ji))) pi.le hj.le

local notation "𝑾[" E "," G "," L "]" =>
  (let T := fun i : ℕ => BareExponents.β (E i) + BareExponents.γ (E i)
   let B := fun i (S : Set ℝ) (c ε : ℝ) =>
     ∀ R ∈ 𝑲[E i], (R S).Nonempty ∧ |sInf (R S)/T i - c| < ε
   (∀ ε > 0, ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      B i (Icc δ U) L ε) ∧
   ∃ d u : ℕ → ℝ, (∀ i, 0 < d i ∧ d i < u i) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, B i (Ici (d i)) G ε) ∧
      (∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) → (∀ᶠ i in atTop, u i ≤ w i) →
        ∀ ε > 0, ∀ᶠ i in atTop, B i (Icc (d i) (w i)) L ε))

private theorem physical_bands (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {L : ℝ} (pl : 0 < L)
    (j : Tendsto (q_w m.val w.val v b) (𝓝[>] 0) (𝓝 L)) :
    𝑾[E,sInf (q_w m.val w.val v b '' Ioi 0),L] := by
  have a := fun ε (pe : 0 < ε) => small_band C o h g t l hv pl j pe
  exact ⟨a,diagonal_bands (G := sInf (q_w m.val w.val v b '' Ioi 0)) g
    (fun _ p => all_exterior C o h g t l hv p) a⟩

set_option maxHeartbeats 1400000 in
/-- Both first-order coefficients are attained as limits of physical
infima with the same shrinking inner cutoff. There is no claim here
about smaller distances, or about reversing the iterated limit. -/
theorem bare_theorem_5_annular_limits {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
      ∀ (E : ℕ → BareExponents n) (b : ℝ), 𝑩[e,E] → (∀ i, IsWeighted (E i)) →
      let T := fun i => (E i).β + (E i).γ
      let G := sInf (𝑸[n,m,w,v,b] '' Ioi 0)
      let L := (b*𝑰[n,m,v]+(1-b)*𝑰[n,w,v])/(2*(𝑵[n,m,v]+𝑵[n,w,v]))
      Tendsto T atTop (𝓝 0) → Tendsto (fun i => (E i).β / T i) atTop (𝓝 b) →
      0 < G ∧ 0 < L ∧ 𝑾[E,G,L] := by
  obtain ⟨m,w,C⟩ := center_exists o
  refine ⟨m.val,w.val,
    (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value C.opt),
    ⟨fun _ _ h => C.rm.1 h,C.rm.2⟩,⟨fun _ _ h => C.rw.1 h,C.rw.2⟩,
    m.mass,w.mass,?_⟩
  intro v hv E b h g T G L t l
  obtain ⟨_,p,u⟩ := inf_pos C o
  obtain ⟨_,_,_,q,_,_,_,r⟩ := reduced_asymptotic C o hv (split_bounds g l)
  exact ⟨p.trans_le (u v hv b (split_bounds g l)),q,physical_bands C o (E := E) h g t l hv q r⟩

private theorem attained_exterior (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (j : q_w m.val w.val v b r = sInf (q_w m.val w.val v b '' Ioi 0))
    {δ : ℝ} (pd : 0 < δ) (d : δ < transCost m.val w.val v r) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, band (E i) (Ici δ) (sInf (q_w m.val w.val v b '' Ioi 0)) ε := by
  obtain ⟨u,_,x,y⟩ := test_limit C o h g t l hv hr
  let G := sInf (q_w m.val w.val v b '' Ioi 0)
  have z := complex_away C o h g t l hv (sub_lt_self G (half_pos p)) pd
  rw [j] at y
  filter_upwards [z,x.eventually_const_lt d,y.eventually_lt_const
    (lt_add_of_pos_right G p)] with i hi a c
  apply band_criterion (g i) p hi
  exact ⟨_,⟨_,_,u i,pd.trans a,a.le,rfl⟩,c⟩

set_option maxHeartbeats 2000000 in
/-- On the conformal diagonal there is also a fixed-cutoff statement
in dimensions one and two. Every cutoff strictly below the squared
distance of the unique minimizing translation gives the sharp limit. -/
theorem bare_theorem_5_conformal_annular_dichotomy {n : ℕ} (e : BareExponents n)
    (o : IsDiagonalLieb e) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (b : ℝ) (E : ℕ → BareExponents n) (h : 𝑩[e,E]) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β + (E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β / ((E i).β + (E i).γ)) atTop (𝓝 b)) :
    let u := fun x : EuclideanSpace ℝ (Fin n) => ((1+‖x‖^2)^n)⁻¹
    let m := fun x => (∫ y, u y)⁻¹*u x
    let Q := 𝑸[n,m,m,v,b]
    let L := ((n:ℝ)+1)/(n:ℝ)^2
    let G := sInf (Q '' Ioi 0)
    let T := fun i => (E i).β + (E i).γ
    0 < G ∧ 𝑾[E,G,L] ∧
    ((3 ≤ n ∧ G = L ∧ ∀ h > 0, L < Q h) ∨
      (n ≤ 2 ∧ G < L ∧ ∃! r : ℝ, 0 < r ∧ (∀ s > 0, s ≠ r → Q r < Q s) ∧
        Q r = G ∧ 0 < 𝑻[n,m,m,v] r ∧
        ∀ δ ∈ Ioo 0 (𝑻[n,m,m,v] r), ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i],
          (R (Ici δ)).Nonempty ∧ |sInf (R (Ici δ))/T i - G| < ε)) := by
  intro u m Q L G T
  have base : IsUnweightedSymmetric e := ⟨o.1,o.2.1⟩
  have C := diagonal_center o
  have a : (rho e.hn).val = m := diagonal_bubble e.hn
  have k := conformal_dichotomy e.hn hv b
  change Tendsto Q _ (𝓝 L) ∧ 0 < G ∧ _ at k
  have j : Tendsto (q_w (rho e.hn).val (rho e.hn).val v b) (𝓝[>] 0) (𝓝 L) := by
    rw [a]
    exact k.1
  have pl : 0 < L := by
    have hn := e.dim_pos
    unfold L
    positivity
  have s := physical_bands C base (E := E) h g t l hv pl j
  rw [a] at s
  refine ⟨k.2.1,s,?_⟩
  rcases k.2.2 with y|⟨hn,lt,r,⟨pr,ar⟩,z⟩
  · exact Or.inl y
  have hq : Q r = G := by
    apply strict_minimum _ pr ar
    intro x _
    have p := pin_lower C v b (split_bounds g l) x
    rw [a] at p
    exact p
  refine Or.inr ⟨hn,lt,r,⟨pr,ar,hq,?_,?_⟩,fun x hx => z x ⟨hx.1,hx.2.1⟩⟩
  · have p := (test_limit C base (E := E) h g t l hv pr).2.1.1
    rw [a] at p
    exact p
  intro δ pd ε pe
  have eq : q_w (rho e.hn).val (rho e.hn).val v b r =
      sInf (q_w (rho e.hn).val (rho e.hn).val v b '' Ioi 0) := by rw [a]; exact hq
  have d : δ < transCost (rho e.hn).val (rho e.hn).val v r := by rw [a]; exact pd.2
  have c := attained_exterior C base (E := E) h g t l hv pr eq pd.1 d pe
  rw [a] at c
  exact c

/-! ## Linear control in the weight parameter

The median is kept fixed by the implicit chart. The exponential weight in
the cylinder variable makes the derivative of each probability density
integrable in physical space, also at a resonance of the tail exponents.
-/

open scoped ContDiff
open SmoothAnalytic (Param coord)
open Thm6IFT (Z Bnd Family massAt total center reconstructAt)
open private densities from HlsLean.Foundations.Theorem6IFTCompletion
open private decay_int from HlsLean.Foundations.ChartEstimates

private def Speed {X : Type} [NormedAddCommGroup X] (T : ℕ → ℝ) (a : ℕ → X) (b : X) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, ‖a i - b‖ ≤ K * T i

section
variable {T : ℕ → ℝ} {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {a : ℕ → X} {x : X} {c : ℕ → Y} {y : Y}

private theorem Speed.limit (h : Speed T a x) (t : Tendsto T atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 x) := by
  obtain ⟨K,_,h⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l := t.const_mul K
  rw [mul_zero] at l
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h l

private theorem Speed.pair (h : Speed T a x) (j : Speed T c y) :
    Speed T (fun i => (a i,c i)) (x,y) := by
  obtain ⟨A,p,f⟩ := h
  obtain ⟨B,q,g⟩ := j
  refine ⟨A+B,add_nonneg p q,?_⟩
  filter_upwards [f,g] with i u v
  rw [Prod.norm_def,add_mul]
  exact max_le (u.trans (le_add_of_nonneg_right ((norm_nonneg _).trans v)))
    (v.trans (le_add_of_nonneg_left ((norm_nonneg _).trans u)))

private theorem Speed.change (h : Speed T a x) {a' : ℕ → X} {x' : X}
    (u : ∀ᶠ i in atTop, a i = a' i) (v : x = x') : Speed T a' x' := by
  subst x'
  obtain ⟨K,p,f⟩ := h
  exact ⟨K,p,(f.and u).mono fun i hi => (hi.2 ▸ hi.1 : ‖a' i - x‖ ≤ K * T i)⟩

private theorem Speed.smooth [NormedSpace ℝ X] [NormedSpace ℝ Y] (h : Speed T a x)
    (t : Tendsto T atTop (𝓝 0)) {f : X → Y} (k : ContDiffAt ℝ 1 f x) :
    Speed T (fun i => f (a i)) (f x) := by
  obtain ⟨B,U,v,w⟩ := k.exists_lipschitzOnWith
  have l := h.limit t
  obtain ⟨C,p,j⟩ := h
  refine ⟨B*C,mul_nonneg B.coe_nonneg p,?_⟩
  filter_upwards [l.eventually (eventually_mem_set.mpr v),j] with i hi ki
  have r := w.dist_le_mul _ hi _ (mem_of_mem_nhds v)
  rw [dist_eq_norm,dist_eq_norm] at r
  rw [mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left ki B.coe_nonneg)

end

private theorem coord_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i)) :
    Speed (totalWeight ∘ E) (coord ∘ E) (coord e) := by
  refine ⟨1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast e.hn
  have p := (E i).hβ
  have q := (E i).hγ
  have a := div_le_self p hn
  have d := div_le_self q hn
  have u (a b : ℝ) : a - b - a = -b := by ring
  simp only [Function.comp_apply,coord,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    (inverse_shift (h i)).1,(inverse_shift (h i)).2,o.1,o.2,sub_zero,u,
    norm_neg,Real.norm_of_nonneg p,Real.norm_of_nonneg q,
    Real.norm_of_nonneg (div_nonneg p (Nat.cast_nonneg n)),
    Real.norm_of_nonneg (div_nonneg q (Nat.cast_nonneg n)),one_mul,totalWeight,max_le_iff]
  exact ⟨a.trans (le_add_of_nonneg_right q),d.trans (le_add_of_nonneg_left p),
    le_add_of_nonneg_right q,le_add_of_nonneg_left p⟩

private theorem sharp_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    Speed (totalWeight ∘ E) (fun i => sharpConst (E i).toGlobal) (sharpConst e.toGlobal) := by
  obtain ⟨F,_,f,_,_,v⟩ := Thm6IFT.value_chart e (by decide : (∞ : ℕ∞ω) ≠ 0)
    (Thm6IFT.regular e).1 (Thm6IFT.regular e).2
  have a := coord_speed o h
  refine (a.smooth t (f.of_le (by decide))).change ?_ ?_
  · filter_upwards [(a.limit t).eventually v] with i hi
    exact (hi (E i) rfl).1.trans (congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp (E i)))
  · exact (v.self_of_nhds e rfl).1.trans (congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp e))

private def RadialChart (e : BareExponents n) (f : BareExponents n → ℝ → ℝ) :=
  ∃ r > 0, ∃ F : Param → Bnd, ContDiffAt ℝ 1 F (coord e) ∧
    ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
      ∀ s, F y s = exp (r*|s|) * (exp (n*s) * f d (exp s))

set_option maxHeartbeats 900000 in
private theorem radial_chart (e : BareExponents n) (f : BareExponents n → ℝ → ℝ)
    (H : Z → ℝ → ℝ)
    (b : ∃ r > 0, Family ∞ (center e) (fun y s => exp (r*|s|) * H y s))
    (v : ∀ d : BareExponents n, ∀ y : Z, y.1 = coord d →
      reconstructAt e y = TailsAndChart.fields (Thm6IFT.profile d) →
      ∀ s, exp (n*s) * f d (exp s) = H y s / total d) : RadialChart e f := by
  obtain ⟨g,hg,hd,hu⟩ := Thm6IFT.identified_chart e (by decide : (∞ : ℕ∞ω) ≠ 0)
    (Thm6IFT.regular e).1
  let z : Param → Z := fun y => (y,g y)
  have hz : ContDiffAt ℝ ∞ z (coord e) := contDiffAt_id.prodMk hd
  have he : z (coord e) = center e := by unfold z; rw [hg]; rfl
  obtain ⟨r,p,B⟩ := b
  have hm := (Thm6IFT.regular e).2
  have hp : massAt e (center e) ≠ 0 := by
    rw [Thm6IFT.base_mass]
    exact (Thm6IFT.total_pos e).ne'
  obtain ⟨F,hF,hf⟩ := B.scale (hm.inv hp)
  rw [← he] at hf hF
  refine ⟨r,p,F ∘ z,(hF.comp _ hz).of_le (by decide),?_⟩
  filter_upwards [hu,hz.continuousAt.eventually hf] with y hy h d j s
  obtain ⟨_,_,a,c⟩ := hy d j
  change massAt e (z y) = total d at c
  change F (z y) s = _
  rw [h s,Pi.inv_apply,c,v d (z y) j.symm a s]
  ring

private def firstDensity (d : BareExponents n) (r : ℝ) := |Thm6IFT.fRad d r| ^ d.p
private def lastDensity (d : BareExponents n) (r : ℝ) := |Thm6IFT.gRad d r| ^ d.q

set_option maxHeartbeats 1100000 in
private theorem charts (e : BareExponents n) :
    RadialChart e firstDensity ∧ RadialChart e lastDensity := by
  obtain ⟨D,J⟩ := Thm6IFT.data e
  obtain ⟨a,c⟩ := Thm6IFT.floors e
  constructor
  · refine radial_chart e firstDensity
      (fun y s => Thm6IFT.U e y s ^ (Thm6IFT.P n y + 1))
      (Thm6IFT.Physical.outer D a (q := fun y => Thm6IFT.P n y + 1)
        (J.degree.add analyticAt_const) (add_pos J.pos.2.2.1 one_pos)) ?_
    intro d y k r s
    rw [Thm6IFT.recon_eq] at r
    have w : Thm6IFT.U e y = (Thm6IFT.profile d).1 := congrArg Prod.fst r
    have a' : Thm6IFT.P n y = d.P := by
      rw [Thm6IFT.P,k]
      exact Thm6IFT.dual_inv d.hp
    rw [w,a']
    exact Thm6IFT.first_log d s
  · refine radial_chart e lastDensity
      (fun y s => Thm6IFT.Vv e y s ^ (Thm6IFT.Q n y + 1))
      (Thm6IFT.Physical.outer J c (q := fun y => Thm6IFT.Q n y + 1)
        (D.degree.add analyticAt_const) (add_pos D.pos.2.2.1 one_pos)) ?_
    intro d y k r s
    rw [Thm6IFT.recon_eq] at r
    have w : Thm6IFT.Vv e y = (Thm6IFT.profile d).2 := congrArg Prod.snd r
    have a' : Thm6IFT.Q n y = d.Q := by
      rw [Thm6IFT.Q,k]
      exact Thm6IFT.dual_inv d.hq
    rw [w,a']
    exact Thm6IFT.second_log d s

private def TVSpeed {X : Type} [MeasurableSpace X] (μ : Measure X)
    (T : ℕ → ℝ) (a : ℕ → X → ℝ) (b : X → ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, (∫ x, |a i x - b x| ∂μ) ≤ K*T i

set_option maxHeartbeats 1100000 in
private theorem radial_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {f : BareExponents n → ℝ → ℝ} (k : RadialChart e f)
    {a : ℕ → Density n} (u : ∀ i x, (a i).val x = f (E i) ‖x‖)
    (v : ∀ x, m.val x = f e ‖x‖) :
    TVSpeed volume (totalWeight ∘ E) (fun i => (a i).val) m.val := by
  let := finNonempty e.toGlobal
  obtain ⟨r,p,F,s,w⟩ := k
  have z := coord_speed o h
  obtain ⟨K,q,b⟩ := z.smooth t s
  let A := (volume : Measure (Space n)).toSphere.real univ
  let W : ℝ → ℝ := fun x => exp (-r*|x|)
  have ha : 0 < A := Unconditional.surface_real_univ_pos e.hn
  have hw : Integrable W := decay_int p
  have iw : 0 ≤ ∫ x, W x := integral_nonneg (fun _ => (exp_pos _).le)
  refine ⟨A * ((∫ x, W x) * K),by positivity,?_⟩
  filter_upwards [b,(z.limit t).eventually w] with i hi ki
  let R : ℝ → ℝ := fun x => |f (E i) x - f e x|
  have L (x : ℝ) :
      exp (n*x) * R (exp x) ≤ W x * (K*(totalWeight ∘ E) i) := by
    have j : |F (coord (E i)) x - F (coord e) x| ≤ K*(totalWeight ∘ E) i :=
      ((F (coord (E i)) - F (coord e)).norm_coe_le_norm x).trans hi
    have ki' : F (coord (E i)) x = _ := ki (E i) rfl x
    rw [ki',w.self_of_nhds e rfl x,← mul_sub,← mul_sub,
      abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)] at j
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left j (show 0 ≤ W x from (exp_pos _).le))
    unfold W R
    rw [← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]
  simp only [u,v]
  change (∫ x : Space n, R ‖x‖) ≤ _
  rw [Unconditional.integral_radial_log]
  have m' := integral_mono_of_nonneg (μ := volume) (f := fun x => exp (n*x) * R (exp x))
    (ae_of_all _ fun x => mul_nonneg (exp_pos _).le (abs_nonneg _))
    (hw.mul_const (K*(totalWeight ∘ E) i)) (ae_of_all _ L)
  rw [integral_mul_const] at m'
  exact (mul_le_mul_of_nonneg_left m' ha.le).trans_eq (by unfold A; ring)

private theorem radial_drift (e : BareExponents n) (r : RadialAntitonePos m.val) :
    ∃ K > 0, ∀ᵐ x, drift m x ≤ K := by
  let B := volume.real (Metric.ball (0 : Space n) 1)
  have b : 0 < B := LiebExistence.volume_real_ball_one_pos e.toGlobal
  have i : MemLp m.val (ENNReal.ofReal 1) volume := by
    rw [ENNReal.ofReal_one,memLp_one_iff_integrable]
    exact m.int
  have j : (∫ x, |m.val x| ^ (1:ℝ)) ≤ 1 := by
    simp only [rpow_one,fun x => abs_of_nonneg (r.1 x),m.mass,le_refl]
  refine ⟨|log (1/B)/n|+1,by positivity,?_⟩
  filter_upwards [m.pos,ae_ne_zero e.toGlobal] with x p hx
  have a := norm_pos_iff.mpr hx
  have f : m.val x ≤ 1 / (B * ‖x‖^n) := by
    simpa using radial_pointwise_decay e.toGlobal zero_lt_one zero_le_one i r j hx
  have g := (le_div_iff₀ (mul_pos b (pow_pos a n))).mp f
  have u : m.val x * ‖x‖^n ≤ 1/B := (le_div_iff₀ b).mpr (by linarith)
  have v := Real.log_le_log (mul_pos p (pow_pos a _)) u
  rw [Real.log_mul p.ne' (pow_pos a n).ne',Real.log_pow] at v
  have l := div_le_div_of_nonneg_right v e.dim_pos.le
  rw [add_div,mul_div_cancel_left₀ _ e.dim_pos.ne'] at l
  exact l.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

private theorem TVSpeed.test {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {b u : X → ℝ} (h : TVSpeed μ T a b)
    (hu : BTest μ u) (f : ∀ i, Integrable (a i) μ) (g : Integrable b μ) :
    Speed T (fun i => ∫ x, u x * a i x ∂μ) (∫ x, u x * b x ∂μ) := by
  obtain ⟨K,p,v⟩ := h
  obtain ⟨me,M,c⟩ := hu
  have d : ∀ᵐ x ∂μ, ‖u x‖ ≤ |M| := c.mono fun _ hx => hx.trans (le_abs_self _)
  refine ⟨|M| * K,by positivity,?_⟩
  filter_upwards [v] with i hi
  rw [mul_assoc,← integral_sub ((f i).bdd_mul me d) (g.bdd_mul me d)]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hi (abs_nonneg _)))
  rw [← integral_const_mul]
  refine integral_mono_ae (((f i).bdd_mul me d).sub (g.bdd_mul me d)).norm
    (((f i).sub g).abs.const_mul _) ?_
  filter_upwards [d] with x hx
  simp only [← mul_sub,norm_mul,Real.norm_eq_abs] at hx ⊢
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/- The two marginal laws control the negative part of the change
of the joint law. This avoids dividing by an estimate for a tail. -/

open private inner_const_one from HlsLean.Foundations.LocalBianchiEgnell
open private prob_exp from HlsLean.Foundations.SmoothAnalyticHessian
open SmoothDependence (logSharp)

private theorem model_laws {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {u v : Space n → ℝ} (hu : BTest volume u) (hv : BTest volume v) :
    (∫ z, u z.1 * prob e m w z ∂baseMeasure n) = (∫ x, u x * m.val x) ∧
    (∫ z, v z.2 * prob e m w z ∂baseMeasure n) = (∫ x, v x * w.val x) := by
  have := S.probU_prob
  have := S.probV_prob
  have c : BTest volume (fun _ : Space n => (1:ℝ)) :=
    ⟨aestronglyMeasurable_const,1,ae_of_all _ fun _ => le_of_eq (norm_one)⟩
  obtain ⟨x,a⟩ := BTest.lift hu S.probU_ac S.volume_ac_probU
  obtain ⟨y,b⟩ := BTest.lift hv S.probV_ac S.volume_ac_probV
  have p := model_coupling j hu c a (y := Lp.const 2 S.probV (1:ℝ))
    (S.volume_ac_probV.ae_eq (Lp.coeFn_const 2 S.probV (1:ℝ)))
  have q := model_coupling j c hv (x := Lp.const 2 S.probU (1:ℝ))
    (S.volume_ac_probU.ae_eq (Lp.coeFn_const 2 S.probU (1:ℝ))) b
  rw [full_row,inner_const_one,j.2.2.2.1] at p
  rw [← ContinuousLinearMap.adjoint_inner_left,full_col,real_inner_comm,inner_const_one,
    j.2.2.2.2.1] at q
  simp only [coupling,mul_one,one_mul] at p q
  constructor
  · refine p.trans (integral_congr_ae ?_)
    filter_upwards [a,m.pos] with z hz hp
    simp only [hz,Density.input,one_div,rpow_inv_rpow hp.le e.p_pos.ne']
  · refine q.trans (integral_congr_ae ?_)
    filter_upwards [b,w.pos] with z hz hp
    simp only [hz,Density.input,one_div,rpow_inv_rpow hp.le e.q_pos.ne']

private def loss (a m : Density n) (x : Space n) := max (1 - a.val x / m.val x) 0

private theorem loss_test (a m : Density n) :
    BTest volume (loss a m) ∧ (∫ x, loss a m x * m.val x) ≤ ∫ x, |a.val x - m.val x| := by
  have me : AEStronglyMeasurable (loss a m) volume :=
    ((aemeasurable_const.sub (a.int.1.aemeasurable.div m.int.1.aemeasurable)).max
      aemeasurable_const).aestronglyMeasurable
  have l : ∀ᵐ x, ‖loss a m x‖ ≤ 1 := by
    filter_upwards [a.pos,m.pos] with x ha hm
    rw [loss,Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (div_pos ha hm).le) zero_le_one
  refine ⟨⟨me,1,l⟩,integral_mono_ae (m.int.bdd_mul me l) (a.int.sub m.int).abs ?_⟩
  filter_upwards [m.pos] with x hx
  rw [loss,max_mul_of_nonneg _ _ hx.le,sub_mul,div_mul_cancel₀ _ hx.ne',one_mul,zero_mul]
  exact max_le (neg_sub (a.val x) (m.val x) ▸ neg_le_abs (a.val x-m.val x)) (abs_nonneg _)

private theorem loss_power {x y p : ℝ} (a : 0 < x) (b : 0 < y) (j : 1 < p) :
    1 - max (1-x/y) 0 ≤ exp (1/p*(log x-log y)) := by
  rw [← Real.log_div a.ne' b.ne']
  have k := div_pos a b
  have v := one_div_pos.mpr (zero_lt_one.trans j)
  rcases le_total (x/y) 1 with h|h
  · have w := Real.log_nonpos k.le h
    have u := (one_div_le_one_div_of_le zero_lt_one j.le)
    rw [div_one] at u
    rw [max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]
    exact (exp_log k).symm.le.trans (exp_le_exp.mpr
      (by simpa only [one_mul] using mul_le_mul_of_nonpos_right u w))
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero]
    exact Real.one_le_exp_iff.mpr (mul_nonneg v.le (Real.log_nonneg h))

private theorem product_loss {x y u v : ℝ} (p : 0 ≤ x) (q : 0 ≤ y)
    (a : 0 ≤ u) (b : 0 ≤ v) (h : 1-u ≤ x) (k : 1-v ≤ y) :
    1-(u+v) ≤ x*y := by
  rcases le_total x 1 with r|r
  · have j := mul_le_mul_of_nonneg_left k p
    linarith only [h,j,mul_le_mul_of_nonneg_right r b]
  · linarith only [a,k,mul_le_mul_of_nonneg_right r q]

set_option maxHeartbeats 1100000 in
private theorem joint_point (o : IsUnweightedSymmetric e) {d : BareExponents n}
    (h : based e d) (a c : Density n) {A B C : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (r : 0 ≤ C)
    (u : ∀ᵐ x, drift m x ≤ A) (v : ∀ᵐ y, drift w y ≤ B)
    (s : logSharp d.toGlobal - logSharp e.toGlobal ≤ C*totalWeight d) :
    ∀ᵐ z ∂baseMeasure n, (1 - ((loss a m z.1 + loss c w z.2) +
      (A+B+C)*totalWeight d)) * prob e m w z ≤ prob d a c z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.pos,
    Measure.quasiMeasurePreserving_snd.ae c.pos,Measure.quasiMeasurePreserving_fst.ae m.pos,
    Measure.quasiMeasurePreserving_snd.ae w.pos, Measure.quasiMeasurePreserving_fst.ae u,
    Measure.quasiMeasurePreserving_snd.ae v] with z ha hc hm hw hu hv
  let x := 1/d.p*(log (a.val z.1) - log (m.val z.1))
  let y := 1/d.q*(log (c.val z.2) - log (w.val z.2))
  let Z := -(d.β * drift m z.1 + d.γ * drift w z.2 +
    (logSharp d.toGlobal - logSharp e.toGlobal))
  have L : prob d a c z = exp (x+y) * exp Z * prob e m w z := by
    rw [prob_exp,prob_exp,← exp_add,← exp_add]
    have k : logKernel d.toGlobal a c z = logKernel d.toGlobal m w z + x + y := by
      simp only [logKernel,x,y,BareExponents.toGlobal_p,BareExponents.toGlobal_r]
      ring
    rw [k,log_shift o h]
    unfold Z
    ring_nf
  have I : 1 - (A+B+C)*totalWeight d ≤ exp Z := by
    refine le_trans ?_ (Real.add_one_le_exp Z)
    unfold Z totalWeight
    unfold totalWeight at s
    linarith only [s,mul_le_mul_of_nonneg_left hu d.hβ,mul_le_mul_of_nonneg_left hv d.hγ,
      mul_nonneg d.hγ p,mul_nonneg d.hβ q]
  have J : 1 - (loss a m z.1 + loss c w z.2) ≤ exp (x+y) := by
    rw [exp_add]
    exact product_loss (exp_pos _).le (exp_pos _).le (le_max_right _ _) (le_max_right _ _)
      (loss_power ha hm d.hp) (loss_power hc hw d.hq)
  have D := add_nonneg d.hβ d.hγ
  rw [L]
  exact mul_le_mul_of_nonneg_right (product_loss (exp_pos _).le (exp_pos _).le
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (mul_nonneg (add_nonneg (add_nonneg p q) r) D) J I)
    (div_pos (exp_pos _) (sharpConst_pos _)).le

private theorem change_mass {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b u v : X → ℝ} (ia : Integrable a μ) (ib : Integrable b μ)
    (ha : (∫ x, a x ∂μ) = 1) (hb : (∫ x, b x ∂μ) = 1)
    (hu : BTest μ u) (hv : BTest μ v) {K : ℝ} (p : 0 ≤ K)
    (c : ∀ᵐ x ∂μ, 0 ≤ b x) (d : ∀ᵐ x ∂μ, 0 ≤ u x) (e : ∀ᵐ x ∂μ, 0 ≤ v x)
    (l : ∀ᵐ x ∂μ, (1 - ((u x + v x) + K)) * b x ≤ a x) :
    (∫ x, |a x - b x| ∂μ) ≤
      2*((∫ x, u x * b x ∂μ) + (∫ x, v x * b x ∂μ) + K) := by
  obtain ⟨mu,_,au⟩ := hu
  obtain ⟨mv,_,av⟩ := hv
  have iu := ib.bdd_mul mu au
  have iv := ib.bdd_mul mv av
  have iuv : Integrable (fun x => u x*b x + v x*b x) μ := iu.add iv
  have j : Integrable (fun x => u x*b x + v x*b x + K*b x) μ := iuv.add (ib.const_mul K)
  have iw : Integrable (fun x => a x - b x) μ := ia.sub ib
  have q : (∫ x, |a x - b x| ∂μ) ≤ ∫ x, (a x - b x) +
      2*(u x*b x + v x*b x + K*b x) ∂μ := by
    refine integral_mono_ae (ia.sub ib).abs ((ia.sub ib).add (j.const_mul 2)) ?_
    filter_upwards [c,d,e,l] with x hc hd he hl
    exact abs_le.mpr ⟨by linarith only [hl],by
      linarith only [mul_nonneg hd hc,mul_nonneg he hc,mul_nonneg p hc]⟩
  rw [integral_add iw (j.const_mul 2),integral_sub ia ib,ha,hb,sub_self,
    zero_add,integral_const_mul,integral_add iuv (ib.const_mul K),
    integral_add iu iv,integral_const_mul,hb,mul_one] at q
  exact q

private theorem prob_unit (f : value e m w = sharpConst e.toGlobal) :
    (∫ z, prob e m w z ∂baseMeasure n) = 1 := by
  rw [(prob_integral _ _ _).2.1,f,div_self (sharpConst_pos _).ne']

set_option maxHeartbeats 1300000 in
private theorem joint_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) {a c : ℕ → Density n}
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (q : medianPair m w) (f : value e m w = sharpConst e.toGlobal)
    (u : TVSpeed volume (totalWeight ∘ E) (fun i => (a i).val) m.val)
    (v : TVSpeed volume (totalWeight ∘ E) (fun i => (c i).val) w.val) :
    TVSpeed (baseMeasure n) (totalWeight ∘ E) (fun i => prob (E i) (a i) (c i))
      (prob e m w) := by
  obtain ⟨S,j⟩ := median_model q f
  obtain ⟨A,p,l⟩ := radial_drift e q.1
  obtain ⟨B,r,d⟩ := radial_drift e q.2.1
  have s : ContDiffAt ℝ 1 Real.log (sharpConst e.toGlobal) :=
    contDiffAt_id.log (sharpConst_pos _).ne'
  obtain ⟨C,y,z⟩ := (sharp_speed o h t).smooth t s
  obtain ⟨M,g,b⟩ := u
  obtain ⟨N,i,w'⟩ := v
  refine ⟨2*(M+N+(A+B+C)),by positivity,?_⟩
  filter_upwards [z,b,w'] with k' hk hb hw
  have L := joint_point o (h k') (a k') (c k') p.le r.le y l d
    ((le_abs_self _).trans hk)
  obtain ⟨⟨ma,ma',ha⟩,sa⟩ := loss_test (a k') m
  obtain ⟨⟨mb,mb',hc⟩,sc⟩ := loss_test (c k') w
  have y₁ : BTest (baseMeasure n) (fun z => loss (a k') m z.1) :=
    ⟨ma.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst,ma',
      Measure.quasiMeasurePreserving_fst.ae ha⟩
  have y₂ : BTest (baseMeasure n) (fun z => loss (c k') w z.2) :=
    ⟨mb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd,mb',
      Measure.quasiMeasurePreserving_snd.ae hc⟩
  have K : 0 ≤ (A+B+C)*totalWeight (E k') :=
    mul_nonneg (by positivity) (add_nonneg (E k').hβ (E k').hγ)
  have b₀ := change_mass (prob_integral _ _ _).1 (prob_integral _ _ _).1
    (prob_unit (k k')) (prob_unit f) y₁ y₂ K
    (ae_of_all _ fun _ => (div_pos (exp_pos _) (sharpConst_pos _)).le)
    (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun _ => le_max_right _ _) L
  obtain ⟨a₁,a₂⟩ := model_laws j (loss_test (a k') m).1 (loss_test (c k') w).1
  rw [a₁,a₂] at b₀
  refine b₀.trans ?_
  rw [mul_assoc,add_mul (M+N),add_mul M]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sa.trans hb) (sc.trans hw))
    le_rfl) zero_le_two

private theorem critical_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    Speed (totalWeight ∘ E) (fun i => ((E i).p-1)*((E i).q-1)) ((e.p-1)*(e.q-1)) := by
  let f := fun x : Param => (x.1⁻¹-1)*(x.2.1⁻¹-1)
  have k : ContDiffAt ℝ 1 f (coord e) :=
    ((contDiffAt_fst.inv (one_div_pos.mpr e.p_pos).ne').sub contDiffAt_const).mul
      ((contDiffAt_snd.fst.inv (one_div_pos.mpr e.q_pos).ne').sub contDiffAt_const)
  have a := (coord_speed o h).smooth t k
  simpa only [f,Function.comp_apply,coord,one_div,inv_inv] using a

set_option maxHeartbeats 1000000 in
private theorem test_speed (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) {a c : ℕ → Density n}
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (q : medianPair m w) (f : value e m w = sharpConst e.toGlobal)
    (ma : TVSpeed volume (totalWeight ∘ E) (fun i => (a i).val) m.val)
    (mc : TVSpeed volume (totalWeight ∘ E) (fun i => (c i).val) w.val)
    {S : ∀ i, CenteredSolution (E i).toGlobal} (J : ∀ i, Model (S i) (a i) (c i)) :
    ∃ F : ℕ → ℝ, Speed (totalWeight ∘ E) F ((e.p-1)*(e.q-1)) ∧
      ∀ᶠ i in atTop, F i ≤ firstNorm (S i) ^ 2 := by
  obtain ⟨u,v,y,hu,hv,hy,odd,fst,p,eq⟩ := saturated_test o q f
  let T := totalWeight ∘ E
  have x : Speed T (fun i => marginal (a i) u) (marginal m u) :=
    ma.test (BTest.square hu) (fun i => (a i).int) m.int
  have z : Speed T (fun i => marginal (c i) v) (marginal w v) :=
    mc.test (BTest.square hv) (fun i => (c i).int) w.int
  have b : Speed T (fun i => coupling (E i) (a i) (c i) u v) (coupling e m w u v) :=
    (joint_speed o h t k q f ma mc).test (BTest.prod hu hv)
      (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
  let R := fun z : ℝ × ℝ × ℝ => z.1^2 / (z.2.1 * z.2.2)
  have l : ContDiffAt ℝ 1 R (coupling e m w u v,marginal m u,marginal w v) :=
    (contDiffAt_fst.pow 2).div (contDiffAt_snd.fst.mul contDiffAt_snd.snd) p.ne'
  have h' := (b.pair (x.pair z)).smooth t l
  dsimp only [R] at h'
  rw [eq,mul_div_cancel_right₀ _ p.ne'] at h'
  refine ⟨_,h',?_⟩
  filter_upwards [((x.limit t).mul (z.limit t)).eventually_const_lt p] with i pi
  exact (div_le_iff₀ pi).mpr ((first_test_bound (J i) hu hv hy odd fst).trans_eq
    (mul_assoc _ _ _))

/-! ## Bounded slopes and joint subsequences -/

private theorem gap_estimate (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {F s z : ℕ → ℝ} (l : Speed (totalWeight ∘ E) F ((e.p-1)*(e.q-1)))
    (k : ∀ᶠ i in atTop, F i ≤ z i ^ 2)
    (a : ∀ i, z i ^ 2 ≤ s i ^ 2) (b : ∀ i, s i ^ 2 < ((E i).p-1)*((E i).q-1)) :
    ∃ K > 0, ∀ᶠ i in atTop,
      0 < angularGap (E i) (s i) / totalWeight (E i) ∧
      angularGap (E i) (s i) / totalWeight (E i) ≤ angularGap (E i) (z i) / totalWeight (E i) ∧
      angularGap (E i) (z i) / totalWeight (E i) ≤ K := by
  let c := (e.p-1)*(e.q-1)
  have p : 0 < c := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  let f := fun x : ℝ × ℝ => 1-x.1/x.2
  have u : ContDiffAt ℝ 1 f (c,c) :=
    contDiffAt_const.sub (contDiffAt_fst.div contDiffAt_snd p.ne')
  obtain ⟨K,v,r⟩ := (l.pair (critical_speed o h t)).smooth t u
  dsimp only [f] at r
  rw [div_self p.ne',sub_self] at r
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [r,k] with i hi ki
  have w : 0 < totalWeight (E i) := g i
  have d := mul_pos (sub_pos.mpr (E i).hp) (sub_pos.mpr (E i).hq)
  rw [gap_formula,gap_formula]
  refine ⟨div_pos (sub_pos.mpr ((div_lt_one d).mpr (b i))) w,
    div_le_div_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_right (a i) d.le) _) w.le,?_⟩
  rw [sub_zero,Real.norm_eq_abs] at hi
  exact le_trans ((div_le_iff₀ w).mpr ((sub_le_sub_left
    (div_le_div_of_nonneg_right ki d.le) _).trans ((le_abs_self _).trans hi)))
    (le_add_of_nonneg_right zero_le_one)

private theorem price_estimate (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {s : ℕ → ℝ} (up : ∀ i, cn (E i) ≤ angularRoot (E i) (s i))
    (lo : ∀ i, min (floorCost (E i)) (angularRoot (E i) (s i)) ≤ cn (E i))
    {K : ℝ} (p : 0 < K) (r : ∀ᶠ i in atTop,
      angularGap (E i) (s i) / totalWeight (E i) ≤ K) :
    ∃ B > 0, ∀ᶠ i in atTop, 0 < cn (E i) / totalWeight (E i) ∧
      cn (E i) / totalWeight (E i) ≤ B ∧ cn (E i) = angularRoot (E i) (s i) ∧
      ∀ R ∈ families (E i), localCoefficient R = cn (E i) ∧
        0 < sInf (R univ) ∧ sInf (R univ) ≤ cn (E i) := by
  have a := block_pos e.hp
  let B := (dq e.p + 1) * K
  have b : 0 < B := by unfold B; positivity
  have u : ∀ᶠ i in atTop, cn (E i) ≤ B*totalWeight (E i) := by
    filter_upwards [r,(block_tendsto o h t).1.eventually_lt_const
      (lt_add_one (dq e.p))] with i ri hi
    have v : 0 < totalWeight (E i) := g i
    have j := (positive_local_exact_nonneg (E i)).2.1
    have y := block_pos (E i).hq
    have z := block_pos (E i).hp
    have l := up i
    obtain ⟨q,_,d⟩ := determinant (E i) (s i)
    refine l.trans (le_trans (b := dq (E i).p * angularGap (E i) (s i)) ?_ ?_)
    · apply le_of_mul_le_mul_right _ y
      refine (mul_le_mul_of_nonneg_left (show dq (E i).q ≤ dq (E i).p+dq (E i).q -
        angularRoot (E i) (s i) by linarith) (j.le.trans l)).trans ?_
      rw [d]
      exact le_of_eq (by ring)
    · unfold B
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ v).mp ri) z.le).trans
        (mul_le_mul_of_nonneg_right hi.le (mul_pos p v).le)
  have q := t.const_mul B
  rw [mul_zero] at q
  refine ⟨B,b,?_⟩
  filter_upwards [u,q.eventually_lt (floor_limit o h t) (floor_pos e)] with i hi ki
  have v : 0 < totalWeight (E i) := g i
  obtain ⟨x,y⟩ := price_equality (hi.trans_lt ki) (up i) (lo i)
  refine ⟨div_pos (positive_local_exact_nonneg (E i)).2.1 v,(div_le_iff₀ v).mpr hi,
    x,fun R hr => ⟨y _ hr,(price_limits hr).1,?_⟩⟩
  rw [← y R hr,localCoefficient,(price_limits hr).2.2.2.2.2]
  exact (price_limits hr).2.2.1

private theorem common_limits (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {s z : ℕ → ℝ} {K : ℝ}
    (v : ∀ᶠ i in atTop, cn (E i) = angularRoot (E i) (s i) ∧
      cn (E i)/totalWeight (E i) ∈ Icc (0:ℝ) K ∧
      angularGap (E i) (s i)/totalWeight (E i) ≤ angularGap (E i) (z i)/totalWeight (E i) ∧
      angularGap (E i) (z i)/totalWeight (E i) ∈ Icc (0:ℝ) K)
    (φ : ℕ → ℕ) (p : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L A : ℝ, L ∈ Icc (0:ℝ) K ∧ A ∈ Icc (0:ℝ) K ∧
      L*(1/dq e.p+1/dq e.q) ≤ A ∧
      let J := φ ∘ ψ
      Tendsto (fun i => cn (E (J i))/totalWeight (E (J i))) atTop (𝓝 L) ∧
      Tendsto (fun i => angularGap (E (J i)) (s (J i))/totalWeight (E (J i)))
        atTop (𝓝 (L*(1/dq e.p+1/dq e.q))) ∧
      Tendsto (fun i => angularGap (E (J i)) (z (J i))/totalWeight (E (J i)))
        atTop (𝓝 A) := by
  let U := fun i => cn (E i)/totalWeight (E i)
  let W := fun i => angularGap (E i) (z i)/totalWeight (E i)
  have hφ := p.tendsto_atTop
  have k : ∀ᶠ i in atTop, (U (φ i),W (φ i)) ∈ (Icc (0:ℝ) K) ×ˢ (Icc (0:ℝ) K) :=
    (hφ.eventually v).mono fun _ a => ⟨a.2.1,a.2.2.2⟩
  obtain ⟨⟨L,A⟩,r,ψ,q,f⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq'
    (x := fun i => (U (φ i),W (φ i))) k.frequently
  let J := φ ∘ ψ
  have w : Tendsto J atTop atTop := hφ.comp q.tendsto_atTop
  have x : Tendsto (U ∘ J) atTop (𝓝 L) := f.fst_nhds
  have y : Tendsto (W ∘ J) atTop (𝓝 A) := f.snd_nhds
  have d := (rate_equivalence (E := E ∘ J) o (fun _ => h _) (fun _ => g _)
    (t.comp w) (s ∘ J) L).mp (x.congr' ((w.eventually v).mono fun _ a =>
      congrArg (fun b => b / _) a.1))
  exact ⟨ψ,q,L,A,r.1,r.2,le_of_tendsto_of_tendsto d y
    ((w.eventually v).mono fun _ a => a.2.2.1),x,d,y⟩

set_option maxHeartbeats 2800000 in
/-- All physical slopes are bounded along every approach from the weighted
region. Every subsequence admits simultaneous local, normal and degree-one
slope limits. The normal gap has the exact determinant factor for every
such local limit. The first harmonic includes the odd space on the line. -/
theorem bare_theorem_5_bounded_slopes {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0)) :
    ∃ s z : ℕ → ℝ, (∀ i, 𝑨[n,E i,s i,z i] ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i)^2 < ((E i).p-1)*((E i).q-1)) ∧
      let T := fun i => (E i).β+(E i).γ
      let d := fun p : ℝ => 2*(p-1)/p^2
      let D := fun (a : ℕ → ℝ) i => (1-(E i).P*(E i).Q*(a i)^2)/T i
      let H := 1/d e.p + 1/d e.q
      ∃ K > 0, (∀ᶠ i in atTop, 0 < D s i ∧ D s i ≤ D z i ∧ D z i ≤ K ∧
        ∀ R ∈ 𝑲[E i], 0 < sInf (R univ)/T i ∧ sInf (R univ)/T i ≤ 𝑯[R]/T i ∧
          𝑯[R]/T i ≤ K ∧ 𝑯[R] = 𝑯[𝑹[E i]]) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ L A : ℝ, L ∈ Icc (0:ℝ) K ∧ A ∈ Icc (0:ℝ) K ∧ L*H ≤ A ∧
          let J := φ ∘ ψ
          (∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E (J i)], |𝑯[R]/T (J i) - L| < ε) ∧
          Tendsto (D s ∘ J) atTop (𝓝 (L*H)) ∧ Tendsto (D z ∘ J) atTop (𝓝 A) := by
  obtain ⟨m,w,q,f,fm,fw,_⟩ := densities e
  choose a c r k u v _ using fun i => densities (E i)
  choose S J using fun i => median_model (r i) (k i)
  choose s H p j b up lo using fun i => physical_norms (J i) (g i)
  let z := fun i => firstNorm (S i)
  refine ⟨s,z,fun i => ⟨H i,p i,j i,b i⟩,?_⟩
  intro T d D W
  have a' := radial_speed (E := E) (a := a) (m := m) o h t (charts e).1 u fm
  have c' := radial_speed (E := E) (a := c) (m := w) o h t (charts e).2 v fw
  obtain ⟨F,x,y⟩ := test_speed (E := E) (a := a) (c := c) (S := S) o h t k q f a' c' J
  obtain ⟨M,pm,mh⟩ := gap_estimate (E := E) (s := s) (z := z) o h g t x y
    (fun i => pow_le_pow_left₀ (p i) (j i) _) b
  obtain ⟨N,pn,nh⟩ := price_estimate (E := E) o h g t up lo pm
    (mh.mono fun _ hi => hi.2.1.trans hi.2.2)
  let K := max M N
  have km : M ≤ K := le_max_left _ _
  have kn : N ≤ K := le_max_right _ _
  refine ⟨K,pm.trans_le km,?_,?_⟩
  · filter_upwards [mh,nh] with i mi ni
    refine ⟨mi.1,mi.2.1,mi.2.2.trans km,?_⟩
    change ∀ R ∈ families (E i), 0 < sInf (R univ)/T i ∧
      sInf (R univ)/T i ≤ localCoefficient R/T i ∧ localCoefficient R/T i ≤ K ∧
      localCoefficient R = localCoefficient (ratios (E i))
    intro R hr
    have w' : 0 < T i := g i
    obtain ⟨r₀,r₁,r₂⟩ := ni.2.2.2 R hr
    rw [r₀,(ni.2.2.2 _ (show ratios (E i) ∈ families (E i) by simp [families])).1]
    exact ⟨div_pos r₁ w',div_le_div_of_nonneg_right r₂ w'.le,ni.2.1.trans kn,rfl⟩
  intro φ hφ
  have l := common_limits (E := E) (s := s) (z := z) (K := K) o h g t
    ((mh.and nh).mono fun _ i => ⟨i.2.2.2.1,⟨i.2.1.le,i.2.2.1.trans kn⟩,i.1.2.1,
      ⟨i.1.1.le.trans i.1.2.1,i.1.2.2.trans km⟩⟩) φ hφ
  obtain ⟨ψ,hψ,L,A,bL,bA,rLA,lL,lN,lA⟩ := l
  refine ⟨ψ,hψ,L,A,bL,bA,rLA,?_,lN,lA⟩
  intro ε pε
  have aψ := (hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually nh
  filter_upwards [aψ,Metric.tendsto_nhds.mp lL ε pε] with i hi ki
  intro R hr
  change |localCoefficient R/T ((φ ∘ ψ) i) - L| < ε
  rw [(hi.2.2.2 R hr).1]
  rw [Real.dist_eq] at ki
  exact ki

/-! ## A phase estimate independent of the distance to the orbit

Test the sharp inequality on opposite real multiplicative perturbations
of the two moduli. Averaging over the two signs cancels both linear
terms. A uniform strict inequality in the two conjugate exponents
controls the variance of the two phases even far inside the shrinking
annuli.
-/

open private rpow_one_add_taylor2 from HlsLean.Foundations.StabilityFull

private theorem small_power {P d : ℝ} (hP : 1 < P) (hd : P-1 < d) :
    ∃ r > 0, ∀ p : ℝ, 1 < p → p ≤ P → ∀ z : ℝ, |z| ≤ r →
      (1+z)^p ≤ 1 + p*z + p*d/2*z^2 := by
  obtain ⟨C,hC,v⟩ := rpow_one_add_taylor2 P
  have k := zero_lt_one.trans hP
  have u := sub_pos.mpr hd
  refine ⟨min (1/2) (P*(d-(P-1))/2/C),by positivity,?_⟩
  intro p hp s z hz
  obtain ⟨b,a⟩ := le_min_iff.mp hz
  have g := (le_div_iff₀ hC).mp a
  have f := abs_le.mp b
  have t := (abs_le.mp (v z ⟨by linarith,by linarith⟩)).2
  have y : (1+z)^P ≤ 1 + P*z + P*d/2*z^2 := by
    rw [pow_succ |z| 2,sq_abs] at t
    linarith only [t,mul_le_mul_of_nonneg_right g (sq_nonneg z)]
  have q := div_pos (zero_lt_one.trans hp) k
  have l : 0 < 1 + z := by linarith
  have w := rpow_one_add_le_one_add_mul_self (s := (1+z)^P-1)
    (by linarith [Real.rpow_pos_of_pos l P]) q.le ((div_le_one k).mpr s)
  rw [add_sub_cancel,← rpow_mul l.le,mul_div_cancel₀ _ k.ne'] at w
  apply w.trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub y (le_refl 1)) q.le))
  exact le_of_eq (by field_simp; ring)

private def UniformPower (P c r : ℝ) :=
  ∀ p : ℝ, 1 < p → p ≤ P → ∀ t : ℝ, |t| ≤ r → ∀ a : ℝ, |a| ≤ 1 →
    0 < 1+t*a ∧ ∀ z : ℝ, |z| ≤ 1 →
      |1+t*z| ^ p ≤ (1+t*a)^p *
        (1 + (p*t/(1+t*a))*(z-a) + (p*(c/2*t^2)/(1+t*a))*(z-a)^2)

set_option maxHeartbeats 1000000 in
private theorem uniform_power {P c : ℝ} (hP : 1 < P) (hc : P-1 < c) :
    ∃ r > 0, UniformPower P c r := by
  obtain ⟨d,d₁,d₂⟩ := exists_between hc
  obtain ⟨ε,k,l⟩ := small_power hP d₁
  have pc := (sub_pos.mpr hP).trans hc
  have u := sub_pos.mpr d₂
  refine ⟨min (min (1/2) (ε/4)) ((c-d)/c),by positivity,?_⟩
  intro p hp h t ht a ha
  obtain ⟨b',s⟩ := le_min_iff.mp ht
  obtain ⟨b,j⟩ := le_min_iff.mp b'
  have hmul (z : ℝ) (hz : |z| ≤ 1) : |t*z| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have ta := (abs_le.mp (hmul a ha)).1
  let A := 1+t*a
  have tA : 1/2 ≤ A := by unfold A; linarith
  have pA : 0 < A := by linarith
  have dc : d ≤ c*A := by
    unfold A
    linarith only [(le_div_iff₀ pc).mp s,mul_le_mul_of_nonneg_left ta pc.le]
  refine ⟨pA,?_⟩
  intro z hz
  let x := t*(z-a)/A
  have x' : |x| ≤ ε := by
    unfold x
    rw [abs_div,abs_of_pos pA,div_le_iff₀ pA,abs_mul]
    have m : |z-a| ≤ 2 := by
      have q := abs_sub_le z 0 a
      simp only [sub_zero,zero_sub,abs_neg] at q
      linarith
    linarith only [mul_le_mul_of_nonneg_left m (abs_nonneg t),j,
      mul_le_mul_of_nonneg_left tA k.le]
  have k' : 0 < 1+t*z := by linarith [(abs_le.mp (hmul z hz)).1]
  have z' : 1+t*z = A*(1+x) := by
    unfold x
    rw [mul_add,mul_div_cancel₀ _ pA.ne']
    unfold A
    ring
  have z₁ := pos_of_mul_pos_right (z' ▸ k' : 0 < A*(1+x)) pA.le
  change |1+t*z| ^ p ≤ A^p * (1 + (p*t/A)*(z-a) + (p*(c/2*t^2)/A)*(z-a)^2)
  rw [abs_of_pos k',z',Real.mul_rpow pA.le z₁.le]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos pA p).le
  apply (l p hp h x x').trans
  have q := mul_le_mul_of_nonneg_left dc (show 0 ≤ p/2*x^2 by
    have := zero_lt_one.trans hp
    positivity)
  refine le_trans (b := 1+p*x+(p/2*x^2)*(c*A)) (by linarith only [q]) ?_
  unfold x
  exact le_of_eq (by field_simp)

private def tilt (t : ℝ) (X f : Space n → ℝ) (x : Space n) := (1+t*X x)*f x

private def average (p : ℝ) (f X : Space n → ℝ) := ∫ x, X x * |f x|^p

private def spread (p : ℝ) (f X : Space n → ℝ) :=
  average p f (fun x => (X x - average p f X)^2)

private def Component (X : Space n → ℝ) :=
  AEStronglyMeasurable X volume ∧ ∀ x, |X x| ≤ 1

private theorem tilt_mem {p : ℝ} {f X : Space n → ℝ}
    (hf : UnitLp volume p f) (u : Component X) (t : ℝ) :
    MemLp (tilt t X f) (ENNReal.ofReal p) volume := by
  refine hf.1.of_le_mul (c := 1+|t|)
    ((aestronglyMeasurable_const.add (u.1.const_mul t)).mul hf.1.1) ?_
  refine ae_of_all _ fun x => ?_
  rw [tilt,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (u.2 _))

private theorem weights_int {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) :
    Integrable (fun x => |f x| ^ p) ∧ (∫ x, |f x| ^ p) = 1 := by
  simpa only [Real.norm_eq_abs,Stability.moment] using
    And.intro (Stability.moment_int (zero_lt_one.trans hp) hf.1) hf.2

private theorem component_data {p : ℝ} (hp : 1 < p) {f X : Space n → ℝ}
    (hf : UnitLp volume p f) (u : Component X) :
    |average p f X| ≤ 1 ∧ 0 ≤ spread p f X ∧ spread p f X ≤ 1 ∧
      spread p f X = average p f (fun x => X x ^ 2) - average p f X ^ 2 := by
  obtain ⟨w,h⟩ := weights_int hp hf
  have l (x) : ‖X x‖ ≤ 1 := u.2 x
  have k := w.bdd_mul u.1 (ae_of_all _ l)
  have m : Integrable (fun x => X x ^ 2 * |f x| ^ p) := by
    refine w.bdd_mul (c := 1) (by simp only [sq]; exact u.1.mul u.1) (ae_of_all _ fun x => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (l _)
  have r : average p f (fun x => X x ^ 2) ≤ 1 := by
    rw [average,← h]
    refine integral_mono m w fun x => mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (u.2 _)
  let A := average p f X
  have e : spread p f X = average p f (fun x => X x ^ 2) - A^2 := by
    calc
      _ = ∫ x, X x ^ 2 * |f x| ^ p - 2*A*(X x * |f x| ^ p) + A^2 * |f x|^p := by
        unfold spread average
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        unfold A average
        ring
      _ = _ := by
        rw [integral_add (f := fun x => X x ^ 2 * |f x| ^ p - 2*A*(X x * |f x| ^ p))
          (m.sub (k.const_mul _)) (w.const_mul _),integral_sub m (k.const_mul _),
          integral_const_mul,integral_const_mul,h]
        unfold A average
        ring
  refine ⟨?_,integral_nonneg (fun x => mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (abs_nonneg _) _)),by linarith only [e,r,sq_nonneg A],e⟩
  rw [average,← Real.norm_eq_abs,← h]
  refine (norm_integral_le_integral_norm _).trans (integral_mono k.norm w fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (l _)

set_option maxHeartbeats 1300000 in
private theorem tilt_norm {p P c r t : ℝ} (w : UniformPower P c r)
    (pc : 0 < c) (hp : 1 < p) (hp' : p ≤ P) (ht : |t| ≤ r) {f X : Space n → ℝ}
    (hf : UnitLp volume p f) (u : Component X) :
    (∫ x, |tilt t X f x| ^ p) ^ (1/p) ≤
      1+t*average p f X + c/2*t^2*spread p f X := by
  let a := average p f X
  let V := spread p f X
  let A := 1+t*a
  let B := c/2*t^2
  let C := p*t/A
  let D := p*B/A
  obtain ⟨ma,va,_⟩ := component_data hp hf u
  obtain ⟨pa,h⟩ := w p hp hp' t ht a ma
  change 0 < A at pa
  change 0 ≤ V at va
  obtain ⟨i,k⟩ := weights_int hp hf
  have l (x) : ‖X x-a‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    change |a| ≤ 1 at ma
    linarith [u.2 x]
  have am : AEStronglyMeasurable (fun x => X x-a) volume := u.1.sub aestronglyMeasurable_const
  have q := i.bdd_mul am (ae_of_all _ l)
  have q' : Integrable (fun x => (X x-a)^2 * |f x|^p) := by
    refine i.bdd_mul (c := 2^2) (by simp only [sq]; exact am.mul am) (ae_of_all _ fun x => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (l x) _
  have g : (∫ x, (X x-a) * |f x|^p) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (i.bdd_mul u.1 (c := 1) (ae_of_all _ u.2)) (i.const_mul _),
      integral_const_mul,k,mul_one]
    exact sub_self _
  have j : Integrable (fun x => |f x| ^ p + C*((X x-a)*|f x|^p) + D*((X x-a)^2*|f x|^p)) :=
    (i.add (q.const_mul _)).add (q'.const_mul _)
  have e : (∫ x, |tilt t X f x| ^ p) ≤ A ^ p * (1 + D*V) := by
    apply le_trans (integral_mono_of_nonneg
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (tilt t X f x)) p) (j.const_mul (A^p)) ?_)
    · rw [integral_const_mul,integral_add
        (f := fun x => |f x| ^ p + C*((X x-a)*|f x|^p))
        (i.add (q.const_mul C)) (q'.const_mul D),
        integral_add i (q.const_mul C),integral_const_mul,integral_const_mul,k,g,mul_zero,add_zero]
      exact le_rfl
    · refine ae_of_all _ fun x => ?_
      change |tilt t X f x| ^ p ≤ A^p*(|f x| ^ p + C*((X x-a)*|f x|^p) +
        D*((X x-a)^2*|f x|^p))
      rw [tilt,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      refine (mul_le_mul_of_nonneg_right (h (X x) (u.2 x)) (Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
      unfold D C B A
      exact le_of_eq (by ring)
  have pp := zero_lt_one.trans hp
  have pb : 0 ≤ B := by unfold B; positivity
  have i' : 0 ≤ 1 + D*V := by unfold D; positivity
  refine (Real.rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _) e
    (one_div_pos.mpr pp).le).trans ?_
  rw [Real.mul_rpow (rpow_nonneg pa.le _) i',one_div,Real.rpow_rpow_inv pa.le pp.ne']
  have j' := rpow_one_add_le_one_add_mul_self (s := D*V) (by linarith) (inv_nonneg.mpr pp.le)
    (inv_le_one_of_one_le₀ hp.le)
  apply le_trans (mul_le_mul_of_nonneg_left j' pa.le)
  change A * (1 + p⁻¹ * (D*V)) ≤ A+B*V
  unfold D
  exact le_of_eq (by field_simp)

private theorem component_int {p : ℝ} (hp : 1 < p) {f X : Space n → ℝ}
    (hf : UnitLp volume p f) (u : Component X) :
    Integrable (fun x => X x * |f x|^p) ∧ Integrable (fun x => X x ^ 2 * |f x|^p) := by
  have i := (weights_int hp hf).1
  refine ⟨i.bdd_mul u.1 (c := 1) (ae_of_all _ u.2),i.bdd_mul
    (c := 1) (by simp only [sq]; exact u.1.mul u.1) (ae_of_all _ fun x => ?_)⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (u.2 x)

private structure PhaseTest (P Q : ℝ) where
  c : ℝ
  d : ℝ
  x : ℝ
  y : ℝ
  k : ℝ
  pc : 0 < c
  pd : 0 < d
  px : 0 < x
  py : 0 < y
  pk : 0 < k
  first : UniformPower P c x
  last : UniformPower Q d y
  first_gap : c*x^2 + 2*(c/2*x^2)*(d/2*y^2) + k ≤ x*y
  last_gap : d*y^2 + k ≤ x*y

set_option maxHeartbeats 800000 in
private theorem phase_parameters (e : BareExponents n) :
    ∃ P Q : ℝ, e.p < P ∧ e.q < Q ∧ Nonempty (PhaseTest P Q) := by
  have q := sub_pos.mpr e.hq
  have p := sub_pos.mpr e.hp
  have h := e.PQ_gt_one
  unfold BareExponents.P BareExponents.Q at h
  rw [one_div_mul_one_div,one_lt_div (mul_pos p q)] at h
  obtain ⟨ρ,u,v⟩ := exists_between (show e.p-1 < 1/(e.q-1) from
    (lt_div_iff₀ q).mpr (by linarith))
  have r := p.trans u
  obtain ⟨c,i,j⟩ := exists_between u
  obtain ⟨d,g,l⟩ := exists_between (show e.q-1 < 1/ρ from
    (lt_div_iff₀ r).mpr (by linarith [(lt_div_iff₀ q).mp v]))
  obtain ⟨P,a,b⟩ := exists_between (show e.p < c+1 by linarith)
  obtain ⟨Q,f,w⟩ := exists_between (show e.q < d+1 by linarith)
  obtain ⟨R,pR,A⟩ := uniform_power (e.hp.trans a) (show P-1 < c by linarith)
  obtain ⟨S,pS,B⟩ := uniform_power (e.hq.trans f) (show Q-1 < d by linarith)
  let C := c*d*ρ^2/2
  have pc := p.trans i
  have pd := q.trans g
  have pC : 0 < C := by unfold C; positivity
  have t₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z : Tendsto (fun x : ℝ => c + C*x^2) (𝓝[>] 0) (𝓝 c) := by
    simpa using ((t₀.pow 2).const_mul C).const_add c
  have z' : Tendsto (fun x : ℝ => ρ*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul ρ
  have t₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hy,hc⟩ := (t₁.and
    ((t₀.eventually_lt_const pR).and
    ((z'.eventually_lt_const pS).and (z.eventually_lt_const j)))).exists
  change 0 < x at hx
  let y := ρ*x
  have py : 0 < y := mul_pos r hx
  have sx : c*x^2 + 2*(c/2*x^2)*(d/2*y^2) < x*y := by
    have s := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hx)
    unfold C at s
    unfold y
    linarith only [s]
  have sy : d*y^2 < x*y := by
    have s := mul_lt_mul_of_pos_right ((lt_div_iff₀ r).mp l) hx
    rw [sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by unfold y; linarith) py
  let k := min (x*y-(c*x^2 + 2*(c/2*x^2)*(d/2*y^2))) (x*y-d*y^2)
  have k₁ := min_le_left (x*y-(c*x^2 + 2*(c/2*x^2)*(d/2*y^2))) (x*y-d*y^2)
  have k₂ := min_le_right (x*y-(c*x^2 + 2*(c/2*x^2)*(d/2*y^2))) (x*y-d*y^2)
  refine ⟨P,Q,a,f,⟨⟨c,d,x,y,k,pc,pd,hx,py,lt_min (sub_pos.mpr sx) (sub_pos.mpr sy),
    ?_,?_,by unfold k; linarith only [k₁],by unfold k; linarith only [k₂]⟩⟩⟩
  · exact fun p h t s u => A p h t s (u.trans (le_of_lt hx'))
  · exact fun p h t s u => B p h t s (u.trans (le_of_lt hy))

private theorem phase_thresholds (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    ∃ P Q : ℝ, Nonempty (PhaseTest P Q) ∧ ∀ᶠ i in atTop, (E i).p ≤ P ∧ (E i).q ≤ Q := by
  obtain ⟨P,Q,a,b,c⟩ := phase_parameters e
  have z := coord_limit o h t
  have u : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := z.fst_nhds
  have v : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := z.snd_nhds.fst_nhds
  have p := u.inv₀ (one_div_pos.mpr e.p_pos).ne'
  have q := v.inv₀ (one_div_pos.mpr e.q_pos).ne'
  simp only [one_div,inv_inv] at p q
  exact ⟨P,Q,c,((p.eventually_lt_const a).and (q.eventually_lt_const b)).mono
    fun _ i => ⟨i.1.le,i.2.le⟩⟩

private def pairValue (d : BareExponents n) := swFunctional n d.α d.β d.γ
private def part (X f : Space n → ℝ) (z : Space n) := X z * f z

private theorem part_mem {p : ℝ} {f X : Space n → ℝ}
    (hf : UnitLp volume p f) (u : Component X) :
    MemLp (part X f) (ENNReal.ofReal p) volume := by
  refine hf.1.of_le_mul (c := 1) (u.1.mul hf.1.1) (ae_of_all _ fun x => ?_)
  rw [part,norm_mul]
  exact mul_le_mul_of_nonneg_right (u.2 _) (norm_nonneg _)

open ComplexExt (swProd_real_integrable_of_memLp swFunctional_eq_integral_prod)

private theorem opposite_signs {f g X Y : Space n → ℝ}
    (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g) (u : Component X)
    (v : Component Y) (x y : ℝ) :
    pairValue e (tilt x X f) (tilt y Y g) + pairValue e (tilt (-x) X f) (tilt (-y) Y g) =
      2*pairValue e f g + 2*(x*y)*pairValue e (part X f) (part Y g) := by
  have a := swProd_real_integrable_of_memLp e (tilt_mem hf u x) (tilt_mem hg v y)
  have b := swProd_real_integrable_of_memLp e (tilt_mem hf u (-x)) (tilt_mem hg v (-y))
  have c := swProd_real_integrable_of_memLp e hf.1 hg.1
  have d := swProd_real_integrable_of_memLp e (part_mem hf u) (part_mem hg v)
  unfold pairValue
  rw [swFunctional_eq_integral_prod e a,swFunctional_eq_integral_prod e b,
    swFunctional_eq_integral_prod e c,swFunctional_eq_integral_prod e d,
    ← integral_add a b,← integral_const_mul,← integral_const_mul,
    ← integral_add (c.const_mul _) (d.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [tilt,part]
  ring

variable {P Q : ℝ}

private theorem perturbed_bound (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {f g X Y : Space n → ℝ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    (u : Component X) (v : Component Y) {x y : ℝ} (px : |x| ≤ s.x) (py : |y| ≤ s.y) :
    pairValue e (tilt x X f) (tilt y Y g) ≤ sharpConst e.toGlobal *
      (1+x*average e.p f X + s.c/2*x^2*spread e.p f X) *
      (1+y*average e.q g Y + s.d/2*y^2*spread e.q g Y) := by
  have p := tilt_norm s.first s.pc e.hp a px hf u
  have q := tilt_norm s.last s.pd e.hq b py hg v
  have m : 0 ≤ (∫ z, |tilt x X f z| ^ e.p) ^ (1/e.p) := by positivity
  have n : 0 ≤ (∫ z, |tilt y Y g z| ^ e.q) ^ (1/e.q) := by positivity
  rw [pairValue,swFunctional_eq_global_pairing]
  exact (le_abs_self _).trans ((abs_pairing_le_sharpConst e.toGlobal (tilt_mem hf u x)
    (tilt_mem hg v y)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left p (sharpConst_pos _).le) q n
      (mul_nonneg (sharpConst_pos _).le (m.trans p))))

set_option maxHeartbeats 1100000 in
private theorem phase_arithmetic (s : PhaseTest P Q) {U V : ℝ}
    (i : 0 ≤ U) (j : V ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    (1+s.x*a+s.c/2*s.x^2*U)*(1+s.y*b+s.d/2*s.y^2*V) +
    (1+ -s.x*a+s.c/2*(-s.x)^2*U)*(1+ -s.y*b+s.d/2*(-s.y)^2*V) ≤
      2+s.x*s.y*((a^2+U)+(b^2+V))-s.k*(U+V) := by
  have h := mul_le_mul_of_nonneg_right s.first_gap i
  have t := mul_le_mul_of_nonneg_right s.last_gap j.1
  have m := mul_nonneg s.px.le s.py.le
  have l := mul_nonneg (div_pos s.pc two_pos).le (sq_nonneg s.x)
  have k := mul_nonneg (div_pos s.pd two_pos).le (sq_nonneg s.y)
  have y := mul_le_mul_of_nonneg_left j.2
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two l) k) i)
  linarith only [h,t,y,mul_nonneg m (sq_nonneg (a-b))]

set_option maxHeartbeats 1300000 in
private theorem component_bound (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {f g X Y : Space n → ℝ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    (u : Component X) (v : Component Y) :
    2*pairValue e f g + 2*(s.x*s.y)*pairValue e (part X f) (part Y g) ≤
      sharpConst e.toGlobal *
      (2+s.x*s.y*(average e.p f (fun z => X z ^ 2) + average e.q g (fun z => Y z ^ 2)) -
        s.k*(spread e.p f X + spread e.q g Y)) := by
  have x := (abs_of_pos s.px).le
  have y := (abs_of_pos s.py).le
  have h := add_le_add (perturbed_bound s a b hf hg u v x y)
    (perturbed_bound s a b hf hg u v (x := -s.x) (y := -s.y)
      (by rw [abs_neg]; exact x) (by rw [abs_neg]; exact y))
  rw [opposite_signs hf hg u v, mul_assoc (sharpConst e.toGlobal),
    mul_assoc (sharpConst e.toGlobal),← mul_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sharpConst_pos _).le)
  obtain ⟨_,i,_,r⟩ := component_data e.hp hf u
  obtain ⟨_,j,k,t⟩ := component_data e.hq hg v
  have z := phase_arithmetic s i ⟨j,k⟩ (average e.p f X) (average e.q g Y)
  rw [show average e.p f X ^ 2 + spread e.p f X = average e.p f (fun z => X z ^ 2)
      by linarith,show average e.q g Y ^ 2 + spread e.q g Y = average e.q g (fun z => Y z ^ 2)
      by linarith] at z
  exact z

private def CircleMap (U : Space n → ℂ) :=
  AEStronglyMeasurable U volume ∧ ∀ x, ‖U x‖ = 1

private def rePart (U : Space n → ℂ) (x : Space n) := (U x).re
private def imPart (U : Space n → ℂ) (x : Space n) := (U x).im

private theorem components {U : Space n → ℂ} (u : CircleMap U) :
    Component (rePart U) ∧ Component (imPart U) := by
  exact ⟨⟨Complex.continuous_re.comp_aestronglyMeasurable u.1,
    fun x => (Complex.abs_re_le_norm _).trans_eq (u.2 x)⟩,
    ⟨Complex.continuous_im.comp_aestronglyMeasurable u.1,
    fun x => (Complex.abs_im_le_norm _).trans_eq (u.2 x)⟩⟩

private def dispersion (p : ℝ) (f : Space n → ℝ) (U : Space n → ℂ) :=
  spread p f (rePart U) + spread p f (imPart U)

private theorem circle_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa only [Complex.normSq_apply,sq,hz,one_mul] using Complex.normSq_eq_norm_sq z

private theorem unit_components {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) {U : Space n → ℂ} (u : CircleMap U) :
    average p f (fun z => rePart U z ^ 2) + average p f (fun z => imPart U z ^ 2) = 1 := by
  obtain ⟨a,b⟩ := components u
  rw [average,average,← integral_add (component_int hp hf a).2 (component_int hp hf b).2]
  refine Eq.trans (integral_congr_ae ?_) (weights_int hp hf).2
  refine ae_of_all _ fun z => ?_
  dsimp only [rePart,imPart]
  rw [← add_mul,circle_sq (u.2 _),one_mul]

private theorem dispersion_nonneg {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) {U : Space n → ℂ} (u : CircleMap U) :
    0 ≤ dispersion p f U :=
  add_nonneg (component_data hp hf (components u).1).2.1
    (component_data hp hf (components u).2).2.1

private def direction (p : ℝ) (f : Space n → ℝ) (U : Space n → ℂ) : ℂ :=
  ⟨average p f (rePart U),average p f (imPart U)⟩

private theorem dispersion_formula {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) {U : Space n → ℂ} (u : CircleMap U) :
    dispersion p f U = 1 - ‖direction p f U‖^2 := by
  obtain ⟨a,b⟩ := components u
  have v := unit_components hp hf u
  rw [dispersion,(component_data hp hf a).2.2.2,(component_data hp hf b).2.2.2,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [direction]
  linarith only [v]

private theorem align_circle {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) {U : Space n → ℂ} (u : CircleMap U) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ average p f (fun x => ‖U x - a‖^2) ≤ 2*dispersion p f U := by
  let z := direction p f U
  let a := unitPhase z
  have ha : ‖a‖ = 1 := unitPhase_norm _
  have L : (z * star a).re = ‖z‖ := by
    have c : a * star a = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
      norm_num
    have h : a * (‖z‖ : ℂ) = z := unitPhase_mul_norm _
    calc
      _ = (a * (‖z‖ : ℂ) * star a).re := by rw [h]
      _ = ‖z‖ := by
        rw [mul_right_comm,c,one_mul,Complex.ofReal_re]
  obtain ⟨r,s⟩ := components u
  have m := (component_int hp hf r).1
  have w := (component_int hp hf s).1
  obtain ⟨i,j⟩ := weights_int hp hf
  have b : average p f (fun x => ‖U x - a‖^2) = 2-2*(z * star a).re := by
    calc
      _ = ∫ x, 2*|f x|^p - (2*a.re)*(rePart U x * |f x|^p) -
          (2*a.im)*(imPart U x * |f x|^p) := by
        unfold average
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [ComplexExt.complex_norm_sub_sq,u.2,ha,Complex.mul_re,Complex.star_def,
          Complex.conj_re,Complex.conj_im,rePart,imPart]
        ring
      _ = _ := by
        rw [integral_sub (f := fun x => 2*|f x|^p - (2*a.re)*(rePart U x*|f x|^p))
            ((i.const_mul _).sub (m.const_mul _)) (w.const_mul _),
          integral_sub (i.const_mul _) (m.const_mul _),integral_const_mul,integral_const_mul,
          integral_const_mul,j,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
        simp only [z,direction,average]
        ring
  have v := dispersion_nonneg hp hf u
  rw [dispersion_formula hp hf u] at v
  have hz : ‖z‖ ≤ 1 := by unfold z; nlinarith
  refine ⟨a,ha,?_⟩
  rw [b,L,dispersion_formula hp hf u]
  change 2-2*‖z‖ ≤ 2*(1-‖z‖^2)
  linarith only [mul_le_mul_of_nonneg_left hz (norm_nonneg z)]

private def phaseMap (f : Space n → ℂ) (x : Space n) := unitPhase (f x)
private def conjugateMap (a : ℂ) (f : Space n → ℂ) (x : Space n) := a * star (phaseMap f x)

private theorem phase_circle {f : Space n → ℂ} (u : AEMeasurable f volume) :
    CircleMap (phaseMap f) :=
  ⟨(ComplexExt.measurable_unitPhase.comp_aemeasurable u).aestronglyMeasurable,
    fun _ => unitPhase_norm _⟩

private theorem conjugate_circle {f : Space n → ℂ} (u : AEMeasurable f volume)
    {a : ℂ} (ha : ‖a‖ = 1) : CircleMap (conjugateMap a f) := by
  refine ⟨aestronglyMeasurable_const.mul (Complex.conjCLE.continuous.measurable.comp_aemeasurable
    (ComplexExt.measurable_unitPhase.comp_aemeasurable u)).aestronglyMeasurable,fun x => ?_⟩
  rw [conjugateMap,norm_mul,ha,norm_star,(phase_circle u).2,one_mul]

private theorem rotated_re (z : ℂ) : (star (unitPhase z) * z).re = ‖z‖ := by
  have h : star (unitPhase z) * unitPhase z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,unitPhase_norm]
    norm_num
  conv_lhs => arg 1; rhs; rw [← unitPhase_mul_norm z]
  rw [← mul_assoc,h,one_mul,Complex.ofReal_re]

set_option maxHeartbeats 850000 in
private theorem phase_value {f g : Space n → ℂ} (u : unitSphere e f g) :
    let U := phaseMap f
    let V := conjugateMap (unitPhase (swFunctionalComplex e f g)) g
    let F := modulus f
    let G := modulus g
    pairValue e (part (rePart U) F) (part (rePart V) G) +
      pairValue e (part (imPart U) F) (part (imPart V) G) = ‖swFunctionalComplex e f g‖ := by
  intro U V F G
  let a := unitPhase (swFunctionalComplex e f g)
  obtain ⟨hx,hy⟩ := unit_slots (inputs_global (unit_modulus u))
  obtain ⟨i,j⟩ := components (phase_circle u.1)
  obtain ⟨k,l⟩ := components (conjugate_circle u.2.1 (show ‖a‖ = 1 from unitPhase_norm _))
  have R := swProd_real_integrable_of_memLp e (part_mem hx i) (part_mem hy k)
  have I := swProd_real_integrable_of_memLp e (part_mem hx j) (part_mem hy l)
  have H := swProd_complex_integrable_of_memLp e (unit_of_norm e.p_pos u.1 u.2.2.1).1
    (unit_of_norm e.q_pos u.2.1 u.2.2.2).1
  have v := ContinuousLinearMap.integral_comp_comm Complex.reCLM (H.const_mul (star a))
  dsimp only [Complex.reCLM_apply] at v
  rw [integral_const_mul] at v
  have w := v.trans (rotated_re (swFunctionalComplex e f g))
  dsimp only [pairValue,U,V,F,G,a] at *
  rw [swFunctional_eq_integral_prod e R,swFunctional_eq_integral_prod e I,← integral_add R I]
  refine Eq.trans (integral_congr_ae ?_) w
  refine ae_of_all _ fun z => ?_
  have h (x y b : ℂ) (t : ℝ) :
      star b * (x*(t:ℂ)*y) = ((‖x‖*‖y‖*t : ℝ) : ℂ) *
        (unitPhase x * star (b * star (unitPhase y))) := by
    rw [star_mul,star_star]
    calc
      _ = star b * (unitPhase x * (‖x‖:ℂ) * (t:ℂ) * (unitPhase y * (‖y‖:ℂ))) := by
        rw [unitPhase_mul_norm,unitPhase_mul_norm]
      _ = _ := by push_cast; ring
  dsimp only
  rw [h,Complex.re_ofReal_mul,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  simp only [rePart,imPart,conjugateMap,phaseMap,part,modulus,Complex.star_def]
  ring

set_option maxHeartbeats 1400000 in
private theorem dispersion_bound (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {f g : Space n → ℂ} (u : unitSphere e f g) :
    let U := phaseMap f
    let V := conjugateMap (unitPhase (swFunctionalComplex e f g)) g
    (PhaseTest.k s)*(dispersion e.p (modulus f) U + dispersion e.q (modulus g) V) ≤
      (4+2*((PhaseTest.x s)*(PhaseTest.y s)))*complexDeficit e f g := by
  intro U V
  obtain ⟨hx,hy⟩ := unit_slots (inputs_global (unit_modulus u))
  have cu : CircleMap U := phase_circle u.1
  have cv : CircleMap V := conjugate_circle u.2.1 (unitPhase_norm _)
  obtain ⟨i,j⟩ := components cu
  obtain ⟨k,l⟩ := components cv
  let F := modulus f
  let G := modulus g
  have X := unit_components e.hp hx cu
  have Y := unit_components e.hq hy cv
  have R := component_bound s a b hx hy i k
  have I := component_bound s a b hx hy j l
  have z : pairValue e (part (rePart U) F) (part (rePart V) G) +
      pairValue e (part (imPart U) F) (part (imPart V) G) = ‖swFunctionalComplex e f g‖ :=
    phase_value u
  have m : ‖swFunctionalComplex e f g‖ ≤ pairValue e F G :=
    ComplexExt.norm_swFunctionalComplex_le_of_memLp e (unit_of_norm e.p_pos u.1 u.2.2.1).1
      (unit_of_norm e.q_pos u.2.1 u.2.2.2).1
  have p := sharpConst_pos e.toGlobal
  rw [complexDeficit,BareBridge.sharpSWConstant_eq_global_sharp]
  change _ ≤ (4+2*((PhaseTest.x s)*(PhaseTest.y s)))*(1-‖swFunctionalComplex e f g‖ / sharpConst e.toGlobal)
  rw [show 1-‖swFunctionalComplex e f g‖ / sharpConst e.toGlobal =
    (sharpConst e.toGlobal-‖swFunctionalComplex e f g‖) / sharpConst e.toGlobal by
    rw [sub_div,div_self p.ne']]
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc (4+_),div_mul_cancel₀ _ p.ne']
  simp only [dispersion,F,G] at *
  linarith only [I,R,m,
    congrArg (fun x => 2*((PhaseTest.x s)*(PhaseTest.y s))*x) z,
    congrArg (fun x => sharpConst e.toGlobal*((PhaseTest.x s)*(PhaseTest.y s))*x) X,
    congrArg (fun x => sharpConst e.toGlobal*((PhaseTest.x s)*(PhaseTest.y s))*x) Y]

private theorem conjugate_distance {a : ℂ} (ha : ‖a‖ = 1) (v z : ℂ) :
    ‖z-a*star v‖ = ‖a*star z-v‖ := by
  have p : a * star a = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  calc
    _ = ‖a * star (z-a*star v)‖ := by rw [norm_mul,ha,one_mul,norm_star]
    _ = _ := by rw [star_sub,star_mul,star_star,mul_sub,mul_left_comm a v,
      p,mul_one]

private theorem phase_expansion {p : ℝ} (hp : 1 < p) (f : Space n → ℂ)
    {u : ℂ} (hu : ‖u‖ = 1) :
    phaseCost p f (modulus f) u = average p (modulus f) (fun x => ‖phaseMap f x-u‖^2) := by
  unfold phaseCost mazurDistSq average
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have d : mazur p (f x) = phaseMap f x * ((mazur p (modulus f x) : ℝ) : ℂ) := by
    unfold phaseMap modulus
    rw [← rotated_mazur (unitPhase_norm (f x)) p ‖f x‖,unitPhase_mul_norm]
  rw [d,rotated_mazur hu,← sub_mul,norm_mul,mul_pow,Complex.norm_real,
    Stability.mazur_nonnegative (show 0 ≤ modulus f x from norm_nonneg _) (zero_lt_one.trans hp),
    Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ modulus f x from norm_nonneg _) _),
    ← Real.rpow_two (modulus f x ^ (p/2)),← Real.rpow_mul (show 0 ≤ modulus f x from norm_nonneg _),
    div_mul_cancel₀ _ two_ne_zero,abs_of_nonneg (show 0 ≤ modulus f x from norm_nonneg _)]

private def phaseFactor (s : PhaseTest P Q) := 2*(4+2*((PhaseTest.x s)*(PhaseTest.y s)))/(PhaseTest.k s)

private theorem phaseFactor_pos (s : PhaseTest P Q) : 0 < phaseFactor s :=
  div_pos (mul_pos two_pos (add_pos (by norm_num) (mul_pos two_pos (mul_pos (PhaseTest.px s) (PhaseTest.py s))))) (PhaseTest.pk s)

private theorem uniform_phase (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {f g : Space n → ℂ} (u : unitSphere e f g) :
    ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      phaseCost e.p f (modulus f) v + phaseCost e.q g (modulus g) w ≤
        phaseFactor s * complexDeficit e f g := by
  let ζ := unitPhase (swFunctionalComplex e f g)
  have z : ‖ζ‖ = 1 := unitPhase_norm _
  obtain ⟨hx,hy⟩ := unit_slots (inputs_global (unit_modulus u))
  obtain ⟨v,p,i⟩ := align_circle e.hp hx (phase_circle u.1)
  obtain ⟨w,q,j⟩ := align_circle e.hq hy (conjugate_circle u.2.1 z)
  have l : ‖ζ * star w‖ = 1 := by rw [norm_mul,norm_star,z,q,one_mul]
  refine ⟨v,ζ*star w,p,l,?_⟩
  rw [phase_expansion e.hp f p,phase_expansion e.hq g l]
  simp_rw [conjugate_distance z w]
  refine (add_le_add i j).trans ?_
  rw [← mul_add,phaseFactor,div_mul_eq_mul_div,le_div_iff₀ (PhaseTest.pk s)]
  have m := dispersion_bound s a b u
  dsimp only [ζ,conjugateMap] at *
  linarith only [m]

private theorem slot_control {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ)
    {f : Space n → ℂ} (hf : UnitLp volume p f) (hm : UnitLp volume p (modulus f))
    {F : Space n → ℝ} (hF : UnitLp volume p F) {u : ℂ} (h : ‖u‖ = 1) :
    phaseCost p f F u ≤ (1+δ)*mazurDistSq volume p (modulus f) F +
      (1+1/δ)*phaseCost p f (modulus f) u := by
  have a := sq_int hp hm.1 hF.1
  have b := sq_int hp hf.1 (unit_cast hm h).1
  unfold phaseCost mazurDistSq
  rw [← integral_const_mul,← integral_const_mul,← integral_add (a.const_mul _) (b.const_mul _)]
  apply integral_mono (sq_int hp hf.1 (unit_cast hF h).1)
    ((a.const_mul _).add (b.const_mul _))
  intro x
  let y := mazur p (u * (modulus f x : ℂ))
  let z := mazur p (u * (F x : ℂ))
  have j : ‖y-z‖ = ‖mazur p (modulus f x) - mazur p (F x)‖ := by
    unfold y z
    rw [rotated_mazur h,rotated_mazur h,← mul_sub,norm_mul,h,one_mul,
      ← Complex.ofReal_sub,Complex.norm_real]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ y z) 2).trans ?_
  change (‖mazur p (f x)-y‖+‖y-z‖)^2 ≤
    (1+δ)*‖mazur p (modulus f x)-mazur p (F x)‖^2 + (1+1/δ)*‖mazur p (f x)-y‖^2
  rw [← j]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add δ,← mul_assoc δ (1+1/δ),show δ*(1+1/δ) = δ+1 by field_simp]
  linarith only [sq_nonneg (δ*‖y-z‖-‖mazur p (f x)-y‖)]

set_option maxHeartbeats 1000000 in
private theorem orbit_phase (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {f g : Space n → ℂ} (u : unitSphere e f g) {δ : ℝ} (p : 0 < δ) :
    complexMazurDistSq e f g ≤
      (1+δ)*bareMazurDistSq e (modulus f) (modulus g) +
      (1+1/δ)*phaseFactor s * complexDeficit e f g := by
  obtain ⟨v,w,pv,pw,h⟩ := uniform_phase s a b u
  obtain ⟨i,j⟩ := unit_slots (inputs_global (unit_modulus u))
  have px := unit_of_norm e.p_pos u.1 u.2.2.1
  have py := unit_of_norm e.q_pos u.2.1 u.2.2.2
  have r : 0 < 1+δ := by positivity
  rw [BareBridge.bareMazurDistSq_eq_smooth,← sub_le_iff_le_add,mul_comm (1+δ),← div_le_iff₀ r]
  apply (mazur_glb e.toGlobal (modulus f,modulus g)).2
  rintro _ ⟨M,hM,rfl⟩
  have t := (BareBridge.isBareExtremal_iff_global_extremal e M.1 M.2).mpr hM
  obtain ⟨hx,hy⟩ := anchor_slots e t
  have z := (phase_glb e f g).1 (show phaseCost e.p f M.1 v + phaseCost e.q g M.2 w ∈
    phaseCosts e f g from ⟨_,_,_,_,t,pv,pw,rfl⟩)
  have x := slot_control e.p_pos p px i hx pv
  have y := slot_control e.q_pos p py j hy pw
  rw [div_le_iff₀ r,sub_le_iff_le_add]
  refine z.trans ?_
  unfold mazurCost
  have k := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+1/δ by positivity)
  change _ ≤ (Stability.mazurDistSq volume e.p (modulus f) M.1 +
    Stability.mazurDistSq volume e.q (modulus g) M.2)*(1+δ) + _
  linarith only [x,y,k]

private def Window (S : Set ℝ) :=
  (∃ r > 0, Iic (r^2) ⊆ S) ∧ ∀ x ∈ S, ∀ y ≤ x, y ∈ S

private theorem window_bounds {R : Set ℝ → Set ℝ} (a : R ∈ families e)
    {S : Set ℝ} (w : Window S) :
    (R S).Nonempty ∧ BddBelow (R S) ∧
    0 < sInf (R S) ∧ sInf (R S) ≤ sInf (ratios e S) ∧ sInf (ratios e S) ≤
      localCoefficient (ratios e) := by
  obtain ⟨r,p,h⟩ := w.1
  obtain ⟨c,q,j⟩ := price_bounds e a
  have n := (near_nonempty e p).mono (price_mono (e := e)
    (show ratios e ∈ families e by simp [families]) h)
  have m := n.mono (j S).1
  have b : BddBelow (R S) := ⟨c,fun _ u => ((j S).2 u).1⟩
  refine ⟨m,b,q.trans_le (le_csInf m fun _ u => ((j _).2 u).1),
    le_csInf n fun _ u => csInf_le b ((j S).1 u),?_⟩
  have x : ratios e ∈ families e := by simp [families]
  obtain ⟨_,_,_,_,l,f⟩ := price_limits x
  rw [localCoefficient,f]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := sInf (ratios e S))) l
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with y py hy
  exact le_csInf (near_nonempty e py) fun _ u => csInf_le (bdd_ratios _ _)
    (price_mono x ((Iic_subset_Iic.mpr (pow_le_pow_left₀ (le_of_lt py)
      (le_of_lt hy) 2)).trans h) u)

private theorem modulus_price {f g : Space n → ℂ} (u : unitSphere e f g)
    {S : Set ℝ} (w : Window S) (d : complexMazurDistSq e f g ∈ S) :
    sInf (ratios e S) * bareMazurDistSq e (modulus f) (modulus g) ≤
      complexDeficit e f g := by
  have r := unit_modulus u
  refine le_trans ?_ (modulus_le u)
  rcases lt_or_ge 0 (bareMazurDistSq e (modulus f) (modulus g)) with p|p
  · exact (le_div_iff₀ p).mp (csInf_le (bdd_ratios _ _)
      ⟨_,_,r,p,w.2 _ d _ (modulus_distance u),rfl⟩)
  have x := (window_bounds (show ratios e ∈ families e by simp [families]) w).2.2.1
  exact (mul_nonpos_of_nonneg_of_nonpos x.le p).trans (SmallWeightAndStrip.deficit_nonneg r)

private theorem window_comparison (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {δ : ℝ} (p : 0 < δ) {R : Set ℝ → Set ℝ} (r : R ∈ families e)
    {S : Set ℝ} (w : Window S) :
    let C := sInf (ratios e S)
    let B := 1+δ+(1+1/δ)*phaseFactor s * C
    C / B ≤ sInf (R S) := by
  intro C B
  have c : 0 < C := (window_bounds (show ratios e ∈ families e by simp [families]) w).2.2.1
  have k := phaseFactor_pos s
  have t : 0 < B := by unfold B; positivity
  refine le_csInf (window_bounds r w).1 ?_
  intro x hx
  obtain ⟨f,g,u,d,j,z⟩ := into_complex r S hx
  rw [z,div_le_div_iff₀ t d]
  have h := mul_le_mul_of_nonneg_left (orbit_phase s a b u p) c.le
  have i := mul_le_mul_of_nonneg_left (modulus_price u w j) (show 0 ≤ 1+δ by positivity)
  unfold B C at *
  linarith only [i,h]

private theorem squeeze_prices (s : PhaseTest P Q) (a : e.p ≤ P) (b : e.q ≤ Q)
    {K T : ℝ} (hK : 0 < K) (p : 0 < T) (q : T ≤ 1)
    (l : localCoefficient (ratios e) ≤ K*T)
    {R : Set ℝ → Set ℝ} (r : R ∈ families e) {S : Set ℝ} (w : Window S) :
    let C := sInf (ratios e S)
    0 < sInf (R S) ∧ sInf (R S) ≤ C ∧ C ≤ K*T ∧
      C - sInf (R S) ≤ (1+2*phaseFactor s*K)*√T*C := by
  intro C
  obtain ⟨_,_,m,i,j⟩ := window_bounds r w
  have u : C ≤ K*T := j.trans l
  refine ⟨m,i,u,?_⟩
  let δ := √T
  have d : 0 < δ := Real.sqrt_pos.mpr p
  have e' : δ^2 = T := Real.sq_sqrt p.le
  have e₁ : δ ≤ 1 := by nlinarith
  have h := phaseFactor_pos s
  let B := 1+δ+(1+1/δ)*phaseFactor s * C
  have pc : 0 < C := m.trans_le i
  have pb : 0 < B := by unfold B; positivity
  have x : C ≤ sInf (R S) * B := (div_le_iff₀ pb).mp (window_comparison s a b d r w)
  have g : B-1 ≤ (1+2*phaseFactor s*K)*δ := by
    have h₁ : 0 ≤ (1+1/δ)*phaseFactor s := by positivity
    have v := mul_le_mul_of_nonneg_left u h₁
    rw [← e'] at v
    have y : (1+1/δ)*phaseFactor s*(K*δ^2) = phaseFactor s*K*δ*(δ+1) := by
      field_simp
    unfold B
    rw [y] at v
    linarith only [v,mul_le_mul_of_nonneg_left (show δ+1 ≤ 2 by linarith)
      (show 0 ≤ phaseFactor s*K*δ by positivity)]
  calc
    _ ≤ (B-1)*sInf (R S) := by linarith only [x]
    _ ≤ _ := mul_le_mul g i m.le (by positivity)

private theorem bounded_local_prices (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ i in atTop, localCoefficient (ratios (E i)) ≤ K*totalWeight (E i) := by
  obtain ⟨_,_,_,K,p,u,_⟩ := bare_theorem_5_bounded_slopes e o E h g t
  refine ⟨K,p,?_⟩
  filter_upwards [u] with i hi
  have r : ratios (E i) ∈ families (E i) := by simp [families]
  exact (div_le_iff₀ (show 0 < totalWeight (E i) from g i)).mp
    (hi.2.2.2 (ratios (E i)) r).2.2.1

private theorem all_windows (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    ∃ K > 0, ∃ M > 0, ∀ᶠ i in atTop, ∀ S : Set ℝ, Window S → ∀ R ∈ families (E i),
      let C := sInf (ratios (E i) S)
      let T := totalWeight (E i)
      0 < sInf (R S) ∧ sInf (R S) ≤ C ∧ C ≤ K*T ∧ C-sInf (R S) ≤ M*√T*C := by
  obtain ⟨P,Q,⟨s⟩,y⟩ := phase_thresholds o h t
  obtain ⟨K,k,j⟩ := bounded_local_prices o h g t
  have m := phaseFactor_pos s
  refine ⟨K,k,1+2*phaseFactor s*K,by positivity,?_⟩
  filter_upwards [t.eventually_lt_const zero_lt_one,y,j] with i hi yi ji
  intro S u R v
  exact squeeze_prices s yi.1 yi.2 k (g i) hi.le ji v u

private theorem scalar_equivalence (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (S : ℕ → Set ℝ) (w : ∀ i, Window (S i)) (L : ℝ) :
    Tendsto (fun i => sInf (ratios (E i) (S i))/totalWeight (E i)) atTop (𝓝 L) ↔
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i),
        |sInf (R (S i))/totalWeight (E i)-L| < ε := by
  constructor
  · intro l ε p
    obtain ⟨K,k,M,m,j⟩ := all_windows o h g t
    have y := (t.sqrt.const_mul M).mul_const K
    rw [Real.sqrt_zero,mul_zero,zero_mul] at y
    filter_upwards [j,y.eventually_lt_const (half_pos p),
      Metric.tendsto_nhds.mp l (ε/2) (half_pos p)] with i hi yi li
    intro R hr
    obtain ⟨_,a,b,c⟩ := hi _ (w i) R hr
    have u : 0 < totalWeight (E i) := g i
    have d := (div_le_div_of_nonneg_right c u.le).trans
      (le_of_eq (mul_div_assoc _ _ _))
    have v := d.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ u).mpr b)
      (mul_nonneg m.le (Real.sqrt_nonneg _)))
    rw [sub_div] at v
    rw [Real.dist_eq] at li
    simp only [Function.comp_apply] at yi
    exact abs_lt.mpr ⟨by linarith only [v,yi,(abs_lt.mp li).1],
      by linarith only [div_le_div_of_nonneg_right a u.le,(abs_lt.mp li).2,p]⟩
  · intro l
    refine Metric.tendsto_nhds.mpr fun ε p => ?_
    filter_upwards [l ε p] with i hi
    rw [Real.dist_eq]
    exact hi _ (by simp [families])

set_option maxHeartbeats 1900000 in
/-- Uniform scalar transfer, including arbitrarily small radii.
The estimate is relative to the nonnegative infimum. The absolute
error is at most a constant times the weight to the power 3/2. -/
theorem bare_theorem_5_scalar_transfer {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0)) :
    let T := fun i => (E i).β+(E i).γ
    let W := fun S : Set ℝ => (∃ r > 0, Iic (r^2) ⊆ S) ∧ ∀ x ∈ S, ∀ y ≤ x, y ∈ S
    (∃ K > 0, ∃ M > 0, ∀ᶠ i in atTop, ∀ S : Set ℝ, W S → ∀ R ∈ 𝑲[E i],
      let C := sInf (𝑹[E i] S)
      0 < sInf (R S) ∧ sInf (R S) ≤ C ∧ C ≤ K*T i ∧ C-sInf (R S) ≤ M*√(T i)*C) ∧
    (∀ S : ℕ → Set ℝ, (∀ i, W (S i)) → ∀ L : ℝ,
      Tendsto (fun i => sInf (𝑹[E i] (S i))/T i) atTop (𝓝 L) ↔
        ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], |sInf (R (S i))/T i-L| < ε) ∧
    (∀ L : ℝ, Tendsto (fun i => sInf (𝑹[E i] univ)/T i) atTop (𝓝 L) ↔
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], |sInf (R univ)/T i-L| < ε) := by
  exact ⟨all_windows (E := E) o h g t,scalar_equivalence (E := E) o h g t,
    scalar_equivalence (E := E) o h g t (fun _ => univ)
      (fun _ => ⟨⟨1,zero_lt_one,subset_univ _⟩,fun _ _ _ _ => mem_univ _⟩)⟩

/-! ## First variation of the probability laws

For bounded tests the derivative of the coupling includes variations
of both marginals. They disappear on translating an unweighted
extremizer by the same vector in both variables.
-/

private def DiffSeq (T a : ℕ → ℝ) (x y : ℝ) :=
  Tendsto (fun i => (a i - x)/T i) atTop (𝓝 y)

section
variable {T a c : ℕ → ℝ} {x y z w : ℝ}

private theorem DiffSeq.value (d : DiffSeq T a x y) (p : ∀ i, 0 < T i)
    (t : Tendsto T atTop (𝓝 0)) : Tendsto a atTop (𝓝 x) := by
  have h := (Tendsto.mul d t).add_const x
  rw [mul_zero,zero_add] at h
  exact h.congr fun i => by
    simp only [div_mul_cancel₀ _ (p i).ne',sub_add_cancel]

private theorem DiffSeq.const (T : ℕ → ℝ) (x : ℝ) : DiffSeq T (fun _ => x) x 0 := by
  simp only [DiffSeq,sub_self,zero_div,tendsto_const_nhds]

private theorem DiffSeq.add (h : DiffSeq T a x y) (j : DiffSeq T c z w) :
    DiffSeq T (fun i => a i+c i) (x+z) (y+w) :=
  (Tendsto.add h j).congr fun i => by ring

private theorem DiffSeq.sub (h : DiffSeq T a x y) (j : DiffSeq T c z w) :
    DiffSeq T (fun i => a i-c i) (x-z) (y-w) :=
  (Tendsto.sub h j).congr fun i => by ring

private theorem DiffSeq.mul (h : DiffSeq T a x y) (j : DiffSeq T c z w)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) :
    DiffSeq T (fun i => a i*c i) (x*z) (y*z+x*w) :=
  ((Tendsto.mul h (j.value p t)).add (Tendsto.const_mul x j)).congr fun i => by
    ring

private theorem DiffSeq.scalar (h : DiffSeq T a x y) (u : ℝ) :
    DiffSeq T (fun i => u*a i) (u*x) (u*y) :=
  (Tendsto.const_mul u h).congr fun i => by ring

private theorem DiffSeq.chain (h : DiffSeq T a x y)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    {f : ℝ → ℝ} (d : HasDerivAt f z x) :
    DiffSeq T (fun i => f (a i)) (f x) (z*y) := by
  have q := h.value p t
  have b : Asymptotics.IsBigO atTop ((fun v : ℝ => v-x) ∘ a) T := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖y‖+1,?_⟩
    filter_upwards [(Tendsto.norm h).eventually_lt_const (lt_add_one _)] with i hi
    rw [norm_div] at hi
    exact (div_lt_iff₀ (norm_pos_iff.mpr (p i).ne')).mp hi |>.le
  have k := ((d.hasFDerivAt.isLittleO.comp_tendsto q).trans_isBigO b).tendsto_div_nhds_zero
  have l := k.add (Tendsto.const_mul z h)
  rw [zero_add] at l
  refine l.congr fun i => ?_
  change (f (a i)-f x-(a i-x)*z)/T i + z*((a i-x)/T i) = _
  ring

private theorem DiffSeq.logarithm (h : DiffSeq T a x y) (hx : 0 < x)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) :
    DiffSeq T (fun i => log (a i)) (log x) (y/x) := by
  rw [div_eq_inv_mul]
  exact h.chain p t (hasDerivAt_log hx.ne')

private theorem DiffSeq.exponential (h : DiffSeq T a x y)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) :
    DiffSeq T (fun i => exp (a i)) (exp x) (exp x*y) :=
  h.chain p t (hasDerivAt_exp x)

end

private def direction4 (n : ℕ) (b : ℝ) : Param := (-b/n,-(1-b)/n,b,1-b)

private theorem coord_velocity (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b)) :
    Tendsto (fun i => (totalWeight (E i))⁻¹ • (coord (E i)-coord e)) atTop
      (𝓝 (direction4 n b)) := by
  have w : Tendsto (fun i => (E i).γ / totalWeight (E i)) atTop (𝓝 (1-b)) := by
    refine (l.const_sub 1).congr fun i => ?_
    have a : 0 < totalWeight (E i) := g i
    rw [← div_self a.ne',← sub_div,totalWeight,add_sub_cancel_left]
  have k := (l.neg.div_const (n:ℝ)).prodMk_nhds
    ((w.neg.div_const (n:ℝ)).prodMk_nhds (l.prodMk_nhds w))
  refine k.congr fun i => ?_
  apply Prod.ext
  · simp only [coord,Prod.smul_fst,Prod.fst_sub,smul_eq_mul,(inverse_shift (h i)).1]
    ring
  apply Prod.ext
  · simp only [coord,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
      (inverse_shift (h i)).2]
    ring
  apply Prod.ext <;> simp [coord,o.1,o.2,div_eq_inv_mul]

private theorem chart_derivative (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F : Param → ℝ} (k : DifferentiableAt ℝ F (coord e)) :
    DiffSeq (totalWeight ∘ E) (fun i => F (coord (E i))) (F (coord e))
      (fderiv ℝ F (coord e) (direction4 n b)) := by
  let u := fderiv ℝ F (coord e)
  have z := (coord_speed o h).limit t
  have w := u.continuous.continuousAt.tendsto.comp (coord_velocity o h g l)
  have B : Asymptotics.IsBigO atTop ((fun v => v - coord e) ∘ (coord ∘ E)) (totalWeight ∘ E) := by
    obtain ⟨K,_,j⟩ := coord_speed o h
    refine Asymptotics.isBigO_iff.mpr ⟨K,?_⟩
    filter_upwards [j] with i hi
    change _ ≤ K*‖totalWeight (E i)‖
    rw [Real.norm_of_nonneg (show 0 < totalWeight (E i) from g i).le]
    exact hi
  have r := ((k.hasFDerivAt.isLittleO.comp_tendsto z).trans_isBigO B).tendsto_div_nhds_zero
  have v := r.add w
  rw [zero_add] at v
  refine v.congr fun i => ?_
  simp only [Function.comp_apply,map_smul,smul_eq_mul,u]
  ring

private def envRad (n : ℕ) (r t : ℝ) := exp (-r*|log t|) / exp (n*log t)

private theorem env_int (e : BareExponents n) {r : ℝ} (p : 0 < r) :
    Integrable (fun x : Space n => envRad n r ‖x‖) := by
  let := finNonempty e.toGlobal
  have me : Measurable (envRad n r) := by unfold envRad; fun_prop
  refine ⟨(me.comp measurable_norm).aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,Unconditional.lintegral_radial_log me.enorm]
  have a : (volume : Measure (Space n)).toSphere univ ≠ ⊤ := (measure_lt_top _ _).ne
  apply ENNReal.mul_lt_top a.lt_top
  have q := (decay_int p).2
  rw [HasFiniteIntegral] at q
  refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) q
  simp only [envRad,log_exp]
  rw [Real.enorm_eq_ofReal (div_pos (exp_pos _) (exp_pos _)).le,
    Real.enorm_eq_ofReal (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    mul_div_cancel₀ _ (exp_pos _).ne']

private def LawDiff {X : Type} [MeasurableSpace X] (μ : Measure X)
    (T : ℕ → ℝ) (a : ℕ → X → ℝ) (f d : X → ℝ) :=
  Integrable d μ ∧ (∀ᵐ x ∂μ, DiffSeq T (fun i => a i x) (f x) (d x)) ∧
    Tendsto (fun i => ∫ x, |(a i x-f x)/T i - d x| ∂μ) atTop (𝓝 0)

private theorem dominated_law {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d B : X → ℝ} (j : ∀ i, Integrable (a i) μ)
    (k : Integrable f μ) (p : ∀ᵐ x ∂μ, DiffSeq T (fun i => a i x) (f x) (d x))
    (m : Integrable B μ) (v : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, |(a i x-f x)/T i| ≤ B x) :
    LawDiff μ T a f d := by
  let r := fun i x => (a i x - f x) / T i
  have h (i) : Integrable (r i) μ := ((j i).sub k).div_const _
  have l : ∀ᵐ x ∂μ, Tendsto (fun i => r i x) atTop (𝓝 (d x)) := p
  obtain ⟨N,u⟩ := eventually_atTop.1 v
  have c : ∀ᵐ x ∂μ, ‖d x‖ ≤ B x := by
    filter_upwards [l,ae_all_iff.2 (fun i => u (i+N) (Nat.le_add_left N i))] with x hx hy
    refine le_of_tendsto hx.norm ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    have z := hy (i-N)
    rw [Nat.sub_add_cancel hi] at z
    exact z
  have w := m.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun i => (h i).1) l) c
  refine ⟨w,p,?_⟩
  have t : ∀ᵐ x ∂μ, Tendsto (fun i => |r i x - d x|) atTop (𝓝 0) :=
    l.mono fun x hx => by simpa only [sub_self,abs_zero] using (hx.sub_const (d x)).abs
  have v' : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, ‖|r i x - d x|‖ ≤ (B+B) x := by
    filter_upwards [v] with i hi
    filter_upwards [hi,c] with x b y
    rw [Real.norm_eq_abs,abs_abs]
    exact (norm_sub_le _ _).trans (add_le_add b y)
  have e := tendsto_integral_filter_of_dominated_convergence (B+B)
    (Eventually.of_forall fun i => ((h i).sub w).abs.1) v' (m.add m) t
  rw [integral_zero] at e
  exact e

set_option maxHeartbeats 1300000 in
private theorem radial_derivative (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {f : BareExponents n → ℝ → ℝ} (k : RadialChart e f)
    {a : ℕ → Density n} (u : ∀ i x, (a i).val x = f (E i) ‖x‖)
    (v : ∀ᵐ x, m.val x = f e ‖x‖) :
    ∃ d B, LawDiff volume (totalWeight ∘ E) (fun i => (a i).val) m.val d ∧
      Integrable B ∧ ∀ᶠ i in atTop, ∀ᵐ x, |((a i).val x - m.val x)/totalWeight (E i)| ≤ B x := by
  obtain ⟨r,p,F,s,w⟩ := k
  have z := coord_speed o h
  obtain ⟨K,q,H⟩ := z.smooth t s
  let D := fun x : Space n => envRad n r ‖x‖ *
    fderiv ℝ (fun y => F y (log ‖x‖)) (coord e) (direction4 n b)
  have eq (d : BareExponents n) (x : Space n) (hx : x ≠ 0)
      (hv : ∀ s, F (coord d) s = exp (r*|s|) * (exp (n*s) * f d (exp s))) :
      f d ‖x‖ = envRad n r ‖x‖ * F (coord d) (log ‖x‖) := by
    rw [hv,exp_log (norm_pos_iff.mpr hx),envRad,neg_mul,exp_neg]
    field_simp
  have A := (z.limit t).eventually w
  have D₁ : ∀ᵐ x, DiffSeq (totalWeight ∘ E) (fun i => (a i).val x) (m.val x) (D x) := by
    filter_upwards [v,ae_ne_zero e.toGlobal] with x vx hx
    let L : Bnd →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (log ‖x‖)
    have d : DifferentiableAt ℝ (fun y => F y (log ‖x‖)) (coord e) :=
      L.differentiableAt.comp _ (s.differentiableAt one_ne_zero)
    have r' := (chart_derivative o h g t l d).scalar (envRad n r ‖x‖)
    rw [vx,eq e x hx (w.self_of_nhds e rfl)]
    apply Tendsto.congr' _ r'
    filter_upwards [A] with i hi
    rw [u i,eq (E i) x hx (hi (E i) rfl)]
  have B := (env_int e p).mul_const K
  suffices L : ∀ᶠ i in atTop, ∀ᵐ x, |((a i).val x-m.val x)/totalWeight (E i)| ≤
      envRad n r ‖x‖ * K from
    ⟨D,_,dominated_law (fun i => (a i).int) m.int D₁ B L,B,L⟩
  filter_upwards [A,H] with i hi hi'
  filter_upwards [v,ae_ne_zero e.toGlobal] with x vx hx
  have q' : 0 < totalWeight (E i) := g i
  have e' : 0 < envRad n r ‖x‖ := div_pos (exp_pos _) (exp_pos _)
  have j : |F (coord (E i)) (log ‖x‖) - F (coord e) (log ‖x‖)| ≤ K*totalWeight (E i) :=
    ((F (coord (E i))-F (coord e)).norm_coe_le_norm _).trans hi'
  change |((a i).val x - m.val x)/totalWeight (E i)| ≤ envRad n r ‖x‖ * K
  rw [vx,u,eq e x hx (w.self_of_nhds e rfl),eq (E i) x hx (hi (E i) rfl),
    ← mul_sub,abs_div,abs_mul,abs_of_pos e',abs_of_pos q',div_le_iff₀ q',mul_assoc]
  exact mul_le_mul_of_nonneg_left j e'.le

private theorem LawDiff.test {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d u : X → ℝ}
    (h : LawDiff μ T a f d) (j : ∀ i, Integrable (a i) μ) (k : Integrable f μ)
    (v : BTest μ u) :
    DiffSeq T (fun i => ∫ x, u x * a i x ∂μ) (∫ x, u x * f x ∂μ) (∫ x, u x * d x ∂μ) := by
  have l := test_limit_l1 (f := fun i x => (a i x - f x)/T i) v
    (fun i => ((j i).sub k).div_const _) h.1 h.2.2
  obtain ⟨me,_,b⟩ := v
  refine l.congr fun i => ?_
  simp only [← mul_div_assoc,mul_sub,integral_div,
    integral_sub ((j i).bdd_mul me b) (k.bdd_mul me b)]

open private power_input from HlsLean.Foundations.SmoothAnalyticHessian
open private j_swap sharp_swap from HlsLean.Foundations.SmallWeightAndStrip
open private SmallWeightAndStrip.marginal from HlsLean.Foundations.SmallWeightAndStrip

private theorem density_version {a : Density n} {p ρ : ℝ} (hp : 0 < p) (hr : 0 < ρ)
    (cm : Continuous m.val) (pm : ∀ x, 0 < m.val x) (rm : MovingPlanes.RadialStrict m.val)
    (ra : RadialAntitonePos a.val)
    (h : ∀ᵐ x, a.input p x = ρ ^ ((n:ℝ)/p) * m.input p (ρ • x)) :
    ∃ b : Density n, Continuous b.val ∧ (∀ x, 0 < b.val x) ∧
      MovingPlanes.RadialStrict b.val ∧ b.val =ᵐ[volume] a.val := by
  let b := fun x => ρ ^ (n:ℝ) * m.val (ρ • x)
  have v : b =ᵐ[volume] a.val := by
    filter_upwards [h] with x hx
    rw [← power_input ra hp x,hx,abs_mul,abs_of_pos (rpow_pos_of_pos hr _),
      Real.mul_rpow (rpow_pos_of_pos hr _).le (abs_nonneg _),
      ← rpow_mul hr.le,div_mul_cancel₀ _ hp.ne',power_input (antitone_density pm rm) hp]
  have l : 0 < ρ ^ (n:ℝ) := rpow_pos_of_pos hr _
  have d (x) : 0 < b x := mul_pos l (pm _)
  refine ⟨⟨b,a.int.congr v.symm,ae_of_all _ d,(integral_congr_ae v).trans a.mass⟩,
    (show Continuous b by unfold b; fun_prop),d,⟨?_,?_⟩,v⟩
  · intro x y q
    exact congrArg (ρ ^ (n:ℝ) * ·) (rm.1 (x := ρ • x) (y := ρ • y) (by rw [norm_smul,norm_smul,q]))
  · intro x y hx q
    exact mul_lt_mul_of_pos_left (rm.2 _ _ (smul_ne_zero hr.ne' hx)
      (by rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le]; exact mul_lt_mul_of_pos_left q hr)) l

private theorem median_center (o : IsUnweightedSymmetric e) :
    ∃ m w : Density n, Center e m w ∧ medianPair m w ∧
      (∀ᵐ x, m.val x = |Thm6IFT.fRad e ‖x‖| ^ e.p) ∧
      (∀ᵐ x, w.val x = |Thm6IFT.gRad e ‖x‖| ^ e.q) := by
  obtain ⟨a,c,r,f,h,k,_⟩ := densities e
  obtain ⟨m,w,C⟩ := center_exists o
  obtain ⟨ρ,p,u⟩ := centered_orbit C r f
  obtain ⟨M,v₁,v₂,v₃,v⟩ := density_version e.p_pos p (Center.cm C) (Center.pm C) (Center.rm C) r.1 (u e).1
  obtain ⟨W,w₁,w₂,w₃,z⟩ := density_version e.q_pos p (Center.cw C) (Center.pw C) (Center.rw C) r.2.1 (u e).2
  refine ⟨M,W,Center.mk v₁ w₁ v₂ w₂ v₃ w₃ ?_,⟨antitone_density v₂ v₃,antitone_density w₂ w₃,?_⟩,
    v.mono fun x hx => hx.trans (h x),z.mono fun x hx => hx.trans (k x)⟩
  · exact (TwoSlot.Physical.congr_pairing e.toGlobal (f := inputs e.toGlobal M W)
      (g := inputs e.toGlobal a c) (v.mono fun _ hx => congrArg (· ^ (1/e.p)) hx)
      (z.mono fun _ hx => congrArg (· ^ (1/e.q)) hx)).trans f
  · exact (integral_congr_ae (ae_restrict_of_ae v)).trans
      r.2.2

private def PDF (e : BareExponents n) (m w : Density n) : Prop :=
  (∀ x, 0 < m.val x) ∧ (∀ x, 0 < w.val x) ∧ value e m w = sharpConst e.toGlobal

private theorem PDF.flip (f : PDF e m w) : PDF e.swap w m := by
  refine ⟨f.2.1,f.1,?_⟩
  rw [sharp_swap,← f.2.2,value,value,← (SmoothDependence.frozen_integral _ _ _).2,
    ← (SmoothDependence.frozen_integral _ _ _).2]
  exact (congrArg (fun j => ∫ z, j z ∂baseMeasure n) (j_swap e m w)).trans (integral_prod_swap _)

private theorem PDF.first (f : PDF e m w) (o : IsUnweightedSymmetric e) :
    ∀ᵐ x, (∫ y, prob e m w (x,y)) = m.val x := by
  filter_upwards [SmallWeightAndStrip.marginal o f.1 f.2.1 f.2.2] with x hx
  unfold prob kernel
  rw [integral_div]
  exact (congrArg (· / sharpConst e.toGlobal) hx).trans (mul_div_cancel_left₀ _ (sharpConst_pos _).ne')

private theorem prob_flip (e : BareExponents n) (m w : Density n) :
    prob e.swap w m = fun z => prob e m w z.swap := by
  funext z
  rw [prob,prob,sharp_swap]
  exact congrArg (· / sharpConst e.toGlobal) (congrFun (j_swap e m w) z)

/-- Both the integrability criterion and the integral are needed for
unbounded logarithmic velocities. -/
private theorem lift_first (f : PDF e m w) (o : IsUnweightedSymmetric e)
    {u : Space n → ℝ} (b : Integrable (fun x => m.val x * u x)) :
    Integrable (fun z => prob e m w z * u z.1) (baseMeasure n) ∧
      (∫ z, prob e m w z * u z.1 ∂baseMeasure n) = ∫ x, m.val x * u x := by
  have a := (prob_integral e m w).1
  have me : AEStronglyMeasurable u volume := by
    refine (b.1.aemeasurable.div m.int.1.aemeasurable).aestronglyMeasurable.congr ?_
    exact ae_of_all _ fun x => mul_div_cancel_left₀ _ (f.1 x).ne'
  have q : Integrable (fun z => prob e m w z * u z.1) (baseMeasure n) := by
    apply (integrable_prod_iff (f := fun z => prob e m w z * u z.1) (a.1.mul me.comp_fst)).mpr
    refine ⟨a.prod_right_ae.mono fun x hx => hx.mul_const (u x),b.norm.congr ?_⟩
    filter_upwards [f.first o] with x hx
    have pos (y) : 0 < prob e m w (x,y) := div_pos (exp_pos _) (sharpConst_pos _)
    simp only [norm_mul,fun y => Real.norm_of_nonneg (pos y).le,
      integral_mul_const,hx,Real.norm_of_nonneg (f.1 x).le]
  refine ⟨q,?_⟩
  rw [integral_prod _ q]
  refine integral_congr_ae ?_
  filter_upwards [f.first o] with x hx
  rw [integral_mul_const,hx]

private theorem lift_last (f : PDF e m w) (o : IsUnweightedSymmetric e)
    {u : Space n → ℝ} (b : Integrable (fun x => w.val x * u x)) :
    Integrable (fun z => prob e m w z * u z.2) (baseMeasure n) ∧
      (∫ z, prob e m w z * u z.2 ∂baseMeasure n) = ∫ x, w.val x * u x := by
  have q := lift_first f.flip (show IsUnweightedSymmetric e.swap from ⟨o.2,o.1⟩) b
  rw [prob_flip] at q
  exact ⟨q.1.swap,(integral_prod_swap (fun z => prob e m w z * u z.2)).symm.trans q.2⟩

private theorem lift_sum (f : PDF e m w) (o : IsUnweightedSymmetric e)
    {u v : Space n → ℝ} (b : Integrable (fun x => m.val x * u x))
    (a : Integrable (fun x => w.val x * v x)) :
    Integrable (fun z => prob e m w z * (u z.1 + v z.2)) (baseMeasure n) ∧
    (∫ z, prob e m w z * (u z.1 + v z.2) ∂baseMeasure n) =
      (∫ x, m.val x * u x) + (∫ x, w.val x * v x) := by
  obtain ⟨i,k⟩ := lift_first f o b
  obtain ⟨j,l⟩ := lift_last f o a
  simp_rw [mul_add]
  exact ⟨i.add j,(integral_add i j).trans (congrArg₂ (· + ·) k l)⟩

private theorem zero_speed {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ}
    (h : LawDiff μ T a f d) (j : ∀ i, Integrable (a i) μ) (k : Integrable f μ)
    (u : ∀ i, (∫ x, a i x ∂μ) = 1) (v : (∫ x, f x ∂μ) = 1) :
    (∫ x, d x ∂μ) = 0 := by
  have l := h.test j k (u := fun _ => 1)
    ⟨aestronglyMeasurable_const,1,ae_of_all _ fun _ => norm_one.le⟩
  simp only [DiffSeq,one_mul,u,v,sub_self,zero_div] at l
  exact tendsto_nhds_unique l tendsto_const_nhds

private theorem signed_scheffe {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d B : X → ℝ} (j : ∀ i, Integrable (a i) μ)
    (k : Integrable f μ) (u : ∀ i, (∫ x, a i x ∂μ) = 1) (v : (∫ x, f x ∂μ) = 1)
    (i : Integrable d μ) (l : (∫ x, d x ∂μ) = 0)
    (p : ∀ᵐ x ∂μ, DiffSeq T (fun i => a i x) (f x) (d x))
    (m : Integrable B μ) (w : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, -B x ≤ (a i x-f x)/T i) :
    LawDiff μ T a f d := by
  let r := fun n x => (a n x-f x)/T n-d x
  let s := fun n x => |r n x|-r n x
  have ir (n) : Integrable (r n) μ := (((j n).sub k).div_const _).sub i
  have is (n) : Integrable (s n) μ := (ir n).abs.sub (ir n)
  have a' (n) : (∫ x, r n x ∂μ) = 0 := by
    unfold r
    rw [integral_sub (f := fun x => (a n x - f x)/T n) (((j n).sub k).div_const _) i,integral_div,integral_sub (j n) k,
      u,v,l,sub_self,zero_div,sub_zero]
  have y : ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 0) := by
    filter_upwards [p] with x hx
    have z : Tendsto (fun n => r n x) atTop (𝓝 0) := by
      simpa only [sub_self] using (Tendsto.sub_const hx (d x))
    simpa only [abs_zero,sub_self] using z.abs.sub z
  have W : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖s n x‖ ≤ 2*(|B x|+|d x|) := by
    filter_upwards [w] with n hn
    filter_upwards [hn] with x h
    rw [show s n x = |r n x|-r n x from rfl,Real.norm_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
    rcases le_total 0 (r n x) with b|b
    · rw [abs_of_nonneg b,sub_self]
      positivity
    · rw [abs_of_nonpos b]
      unfold r
      linarith only [h,le_abs_self (B x),le_abs_self (d x)]
  have M : Integrable (fun x => 2*(|B x|+|d x|)) μ := (m.abs.add i.abs).const_mul _
  have z := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (is n).1) W M y
  rw [integral_zero] at z
  refine ⟨i,p,z.congr fun n => ?_⟩
  unfold s
  rw [integral_sub (ir n).abs (ir n),a',sub_zero]

private def relative (m : Density n) (d : Space n → ℝ) (p b : ℝ) (x : Space n) :=
  1/p * (d x / m.val x) - b * drift m x + b * moment m

private theorem relative_mean (p b : ℝ) {d : Space n → ℝ}
    (i : Integrable d) (j : (∫ x, d x) = 0)
    (k : Integrable (fun x => m.val x * drift m x)) :
    Integrable (fun x => m.val x * relative m d p b x) ∧
      (∫ x, m.val x * relative m d p b x) = 0 := by
  have q : (fun x => m.val x * relative m d p b x) =ᵐ[volume]
      (fun x => (1/p)*d x - b*(m.val x*drift m x) + (b*moment m)*m.val x) := by
    filter_upwards [m.pos] with x hx
    unfold relative
    rw [mul_add,mul_sub,mul_left_comm _ (1/p),mul_div_cancel₀ _ hx.ne']
    ring
  refine ⟨(((i.const_mul _).sub (k.const_mul _)).add
    (m.int.const_mul _)).congr q.symm,?_⟩
  rw [integral_congr_ae q,integral_add (f := fun x => (1/p)*d x - b*(m.val x*drift m x))
    ((i.const_mul _).sub (k.const_mul _)) (m.int.const_mul _),
    integral_sub (i.const_mul _) (k.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,j,m.mass]
  unfold moment
  ring


private def lawVelocity (e : BareExponents n) (m w : Density n)
    (d f : Space n → ℝ) (b : ℝ) (z : Space n × Space n) :=
  prob e m w z * (relative m d e.p b z.1 + relative w f e.q (1-b) z.2)

private theorem split_diff (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b)) :
    let T := totalWeight ∘ E
    DiffSeq T (fun i => (E i).β) 0 b ∧ DiffSeq T (fun i => (E i).γ) 0 (1-b) ∧
    DiffSeq T (fun i => 1/(E i).p) (1/e.p) (-b/n) ∧
    DiffSeq T (fun i => 1/(E i).q) (1/e.q) (-(1-b)/n) := by
  have w : Tendsto (fun i => (E i).γ / totalWeight (E i)) atTop (𝓝 (1-b)) := by
    refine (l.const_sub 1).congr fun i => ?_
    have a : 0 < totalWeight (E i) := g i
    rw [← div_self a.ne',← sub_div,totalWeight,add_sub_cancel_left]
  refine ⟨l.congr fun i => by simp,w.congr fun i => by simp,
    (l.neg.div_const (n:ℝ)).congr fun i => ?_,(w.neg.div_const (n:ℝ)).congr fun i => ?_⟩
  · simp only [(inverse_shift (h i)).1,Function.comp_apply]
    ring
  · simp only [(inverse_shift (h i)).2,Function.comp_apply]
    ring

set_option maxHeartbeats 1700000 in
private theorem law_point (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {a c : ℕ → Density n} {d f : Space n → ℝ} (z : Space n × Space n)
    (j : DiffSeq (totalWeight ∘ E) (fun i => (a i).val z.1) (m.val z.1) (d z.1))
    (k : DiffSeq (totalWeight ∘ E) (fun i => (c i).val z.2) (w.val z.2) (f z.2)) :
    DiffSeq (totalWeight ∘ E) (fun i => prob (E i) (a i) (c i) z)
      (prob e m w z) (lawVelocity e m w d f b z) := by
  let T := totalWeight ∘ E
  have p : ∀ i, 0 < T i := g
  obtain ⟨u,v,A,B⟩ := split_diff h g l
  have s : DiffSeq T (fun i => sharpConst (E i).toGlobal) (sharpConst e.toGlobal)
      (slope e m w b) := sharp_derivative C o h g t l
  have x := A.mul ((j.logarithm (Center.pm C z.1) p t).sub
    (DiffSeq.const T (log (m.val z.1)))) p t
  have y := B.mul ((k.logarithm (Center.pw C z.2) p t).sub
    (DiffSeq.const T (log (w.val z.2)))) p t
  have r := ((((((DiffSeq.const T (logKernel e.toGlobal m w z)).sub
    (u.scalar (drift m z.1))).sub (v.scalar (drift w z.2))).add x).add y).sub
    (s.logarithm (sharpConst_pos _) p t)).exponential p t
  simp only [sub_self,mul_zero,sub_zero,add_zero] at r
  unfold lawVelocity relative
  rw [prob_exp]
  have y' : slope e m w b / sharpConst e.toGlobal = -(b*moment m+(1-b)*moment w) := by
    rw [slope,neg_div,mul_div_cancel_left₀ _ (sharpConst_pos _).ne']
  rw [y'] at r
  unfold logSharp
  convert r using 1
  · funext i
    rw [prob_exp,logSharp]
    have a' : logKernel (E i).toGlobal (a i) (c i) z =
        logKernel (E i).toGlobal m w z +
        1/(E i).p*(log ((a i).val z.1)-log (m.val z.1)) +
        1/(E i).q*(log ((c i).val z.2)-log (w.val z.2)) := by
      simp only [logKernel,BareExponents.toGlobal_p,BareExponents.toGlobal_r]
      ring
    rw [a',log_shift o (h i)]
    ring_nf
  · ring

private theorem loss_bound {a : Density n} {x : Space n} {B t : ℝ}
    (p : 0 < t) (q : 0 < m.val x) (u : |(a.val x-m.val x)/t| ≤ B) :
    loss a m x ≤ t * (B/m.val x) := by
  have h := (abs_le.mp u).1
  rw [le_div_iff₀ p] at h
  apply max_le
  · rw [← mul_div_assoc,le_div_iff₀ q,sub_mul,one_mul,div_mul_cancel₀ _ q.ne']
    linarith only [h]
  exact mul_nonneg p.le (div_nonneg ((abs_nonneg _).trans u) q.le)

private theorem envelope_integral {f : Space n → ℝ} (m : Density n) (a : ℝ)
    (i : Integrable f) : Integrable (fun x => m.val x * (f x / m.val x + a)) := by
  refine (i.add (m.int.mul_const a)).congr ?_
  filter_upwards [m.pos] with x p
  rw [mul_add,mul_div_cancel₀ _ p.ne']
  rfl

private theorem joint_domination (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {a c : ℕ → Density n} (r : medianPair m w) (j : PDF e m w)
    {U V : Space n → ℝ} (u : Integrable U) (v : Integrable V)
    (k : ∀ᶠ i in atTop, ∀ᵐ x, |((a i).val x-m.val x)/totalWeight (E i)| ≤ U x)
    (l : ∀ᶠ i in atTop, ∀ᵐ x, |((c i).val x-w.val x)/totalWeight (E i)| ≤ V x) :
    ∃ B, Integrable B (baseMeasure n) ∧ ∀ᶠ i in atTop, ∀ᵐ z ∂baseMeasure n,
      -B z ≤ (prob (E i) (a i) (c i) z - prob e m w z)/totalWeight (E i) := by
  obtain ⟨A,p,a₀⟩ := radial_drift e r.1
  obtain ⟨B,q,b₀⟩ := radial_drift e r.2.1
  have s : ContDiffAt ℝ 1 Real.log (sharpConst e.toGlobal) :=
    contDiffAt_id.log (sharpConst_pos _).ne'
  obtain ⟨C,y,z⟩ := (sharp_speed o h t).smooth t s
  have M := (lift_sum j o (envelope_integral m (A+B+C) u) (envelope_integral w 0 v)).1
  refine ⟨_,M,?_⟩
  filter_upwards [z,k,l] with i hi ki li
  have L := joint_point o (h i) (a i) (c i) p.le q.le y a₀ b₀
    ((le_abs_self _).trans hi)
  filter_upwards [L,Measure.quasiMeasurePreserving_fst.ae ki,
    Measure.quasiMeasurePreserving_snd.ae li] with x hx ha hc
  have t' : 0 < totalWeight (E i) := g i
  have b₁ := loss_bound t' (j.1 x.1) (a := a i) ha
  have b₂ := loss_bound t' (j.2.1 x.2) (a := c i) hc
  have b₃ : 0 ≤ prob e m w x := (div_pos (exp_pos _) (sharpConst_pos _)).le
  rw [le_div_iff₀ t']
  linarith only [hx,mul_le_mul_of_nonneg_right (add_le_add b₁ b₂) b₃]

set_option maxHeartbeats 1300000 in
private theorem joint_derivative (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {a c : ℕ → Density n} (r : medianPair m w)
    (j : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    {d f U V : Space n → ℝ}
    (x : LawDiff volume (totalWeight ∘ E) (fun i => (a i).val) m.val d)
    (y : LawDiff volume (totalWeight ∘ E) (fun i => (c i).val) w.val f)
    (u : Integrable U) (v : Integrable V)
    (k : ∀ᶠ i in atTop, ∀ᵐ x, |((a i).val x-m.val x)/totalWeight (E i)| ≤ U x)
    (k' : ∀ᶠ i in atTop, ∀ᵐ x, |((c i).val x-w.val x)/totalWeight (E i)| ≤ V x) :
    LawDiff (baseMeasure n) (totalWeight ∘ E) (fun i => prob (E i) (a i) (c i))
      (prob e m w) (lawVelocity e m w d f b) := by
  have P : PDF e m w := ⟨Center.pm C,Center.pw C,Center.opt C⟩
  obtain ⟨B,I,L⟩ := joint_domination o h g t r P u v k k'
  obtain ⟨i₁,i₂,_⟩ := variation C o h g t l 0
  rw [shift_zero] at i₁ i₂
  have d₀ := zero_speed x (fun i => (a i).int) m.int (fun i => (a i).mass) m.mass
  have f₀ := zero_speed y (fun i => (c i).int) w.int (fun i => (c i).mass) w.mass
  obtain ⟨u₁,u₂⟩ := relative_mean e.p b x.1 d₀ i₁
  obtain ⟨v₁,v₂⟩ := relative_mean e.q (1-b) y.1 f₀ i₂
  obtain ⟨i₃,i₄⟩ := lift_sum P o u₁ v₁
  rw [u₂,v₂,zero_add] at i₄
  refine signed_scheffe (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
    (fun i => prob_unit (j i)) (prob_unit (Center.opt C)) i₃ i₄ ?_ I L
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae x.2.1,
    Measure.quasiMeasurePreserving_snd.ae y.2.1] with z hz kz
  exact law_point C o h g t l z hz kz

private def Laws (e : BareExponents n) (E : ℕ → BareExponents n)
    (m w : Density n) (a c : ℕ → Density n) (d f : Space n → ℝ) (b : ℝ) : Prop :=
  Center e m w ∧ medianPair m w ∧
  (∀ i, medianPair (a i) (c i)) ∧
  (∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal) ∧
  LawDiff volume (totalWeight ∘ E) (fun i => (a i).val) m.val d ∧
  LawDiff volume (totalWeight ∘ E) (fun i => (c i).val) w.val f ∧
  LawDiff (baseMeasure n) (totalWeight ∘ E) (fun i => prob (E i) (a i) (c i))
    (prob e m w) (lawVelocity e m w d f b)

private theorem laws_exist (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b)) :
    ∃ m w a c d f, Laws e E m w a c d f b := by
  obtain ⟨m,w,C,r,s,v⟩ := median_center o
  choose a c u j p q _ using fun i => densities (E i)
  obtain ⟨d,U,x,I,k⟩ := radial_derivative o h g t l (charts e).1 p s
  obtain ⟨f,V,y,J,k'⟩ := radial_derivative o h g t l (charts e).2 q v
  exact ⟨m,w,a,c,d,f,C,r,u,j,x,y,joint_derivative C o h g t l r j x y I J k k'⟩

local notation "𝑱[" n "," e "," m "," w "]" =>
  (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
    exp (1 / BareExponents.p e * log (m z.1) + 1 / BareExponents.q e * log (w z.2) -
      BareExponents.β e * log ‖z.1‖ - BareExponents.γ e * log ‖z.2‖ +
      (BareExponents.α e - n) * log ‖z.1-z.2‖) / (sharpSWConstant e).toReal)

local notation "𝑽[" n "," m "," d "," p "," b "]" =>
  (fun x : EuclideanSpace ℝ (Fin n) =>
    let R := fun y : EuclideanSpace ℝ (Fin n) => log (m y)/n + log ‖y‖
    1/p*(d x/m x) - b*R x + b*(∫ y, m y*R y))

local notation "𝑿[" μ "," T "," a "," m "," d "]" =>
  (Integrable d μ ∧
    (∀ᵐ x ∂μ, Tendsto (fun i : ℕ => (a i x - m x)/T i) atTop (𝓝 (d x))) ∧
    Tendsto (fun i : ℕ => ∫ x, |(a i x-m x)/T i - d x| ∂μ) atTop (𝓝 0))

set_option maxHeartbeats 1800000 in
/-- Directional derivatives in total variation of the two centered
extremal probabilities and of their joint law. All three derivatives
have zero total mass. The first marginal has median radius one. -/
theorem bare_theorem_5_law_derivatives {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    let T := fun i => (E i).β+(E i).γ
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (d f : EuclideanSpace ℝ (Fin n) → ℝ),
    let j := 𝑱[n,e,m,w]
    let J := fun i => 𝑱[n,E i,a i,c i]
    let D := fun z => j z * (𝑽[n,m,d,e.p,b] z.1 + 𝑽[n,w,f,e.q,(1-b)] z.2)
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧
    (∀ i, IsBareExtremal (E i) (fun x => a i x ^ (1/(E i).p))
      (fun x => c i x ^ (1/(E i).q)) ∧ (∫ x in Metric.closedBall 0 1, a i x) = 1/2) ∧
    𝑿[volume,T,a,m,d] ∧ 𝑿[volume,T,c,w,f] ∧ 𝑿[volume.prod volume,T,J,j,D] ∧
    (∫ x, d x) = 0 ∧ (∫ x, f x) = 0 ∧ (∫ z, D z ∂volume.prod volume) = 0 := by
  obtain ⟨m,w,a,c,d,f,C,r,u,j,x,y,z⟩ := laws_exist (E := E) o h g t l
  refine ⟨m.val,w.val,fun i => (a i).val,fun i => (c i).val,d,f,?_⟩
  simp only [BareBridge.sharpSWConstant_eq_global_sharp]
  exact ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (Center.opt C)),Center.cm C,Center.cw C,Center.pm C,Center.pw C,
    r.2.2,fun i => ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (j i)),(u i).2.2⟩,x,y,z,
    zero_speed x (fun i => (a i).int) m.int (fun i => (a i).mass) m.mass,
    zero_speed y (fun i => (c i).int) w.int (fun i => (c i).mass) w.mass,
    zero_speed z (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
      (fun i => prob_unit (j i)) (prob_unit (Center.opt C))⟩

private theorem BTest.fst {u : Space n → ℝ} (h : BTest volume u) :
    BTest (baseMeasure n) (fun z => u z.1) := by
  obtain ⟨a,M,c⟩ := h
  exact ⟨a.comp_fst,M,Measure.quasiMeasurePreserving_fst.ae c⟩

private theorem BTest.snd {u : Space n → ℝ} (h : BTest volume u) :
    BTest (baseMeasure n) (fun z => u z.2) := by
  obtain ⟨a,M,c⟩ := h
  exact ⟨a.comp_snd,M,Measure.quasiMeasurePreserving_snd.ae c⟩

private theorem BTest.int_mul {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u j : X → ℝ} (h : BTest μ u) (l : Integrable j μ) :
    Integrable (fun x => u x * j x) μ := by
  obtain ⟨a,M,c⟩ := h
  exact l.bdd_mul a c

private theorem BTest.mul_int {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u j : X → ℝ} (h : BTest μ u) (l : Integrable j μ) :
    Integrable (fun x => j x * u x) μ := by
  simpa only [mul_comm] using h.int_mul l

private theorem DiffSeq.unique {T a c : ℕ → ℝ} {x y z w : ℝ}
    (h : DiffSeq T a x y) (k : DiffSeq T c z w)
    (q : x = z) (r : ∀ i, a i = c i) : y = w := by
  rw [q,funext r] at h
  exact tendsto_nhds_unique h k

private theorem marginal_derivatives {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b) {u v : Space n → ℝ}
    (hu : BTest volume u) (hv : BTest volume v) :
    (∫ z, u z.1 * lawVelocity e m w d f b z ∂baseMeasure n) = (∫ x, u x * d x) ∧
    (∫ z, v z.2 * lawVelocity e m w d f b z ∂baseMeasure n) = (∫ x, v x * f x) := by
  obtain ⟨C,r,s,k,x,y,z⟩ := H
  obtain ⟨S,J⟩ := median_model r (Center.opt C)
  choose R K using fun i => median_model (s i) (k i)
  have A := model_laws J hu hv
  have B (i) := model_laws (K i) hu hv
  exact ⟨(z.test (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1 hu.fst).unique
      (x.test (fun i => (a i).int) m.int hu) A.1 (fun i => (B i).1),
    (z.test (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1 hv.snd).unique
      (y.test (fun i => (c i).int) w.int hv) A.2 (fun i => (B i).2)⟩

private def scaleLog (m M : Density n) (x : Space n) := log (M.val x) - log (m.val x)

private theorem scale_exp {M : Density n} (p : ∀ x, 0 < m.val x)
    (q : ∀ x, 0 < M.val x) (x : Space n) :
    exp (scaleLog m M x) = M.val x / m.val x := by
  rw [scaleLog,exp_sub,exp_log (p x),exp_log (q x)]

private theorem joint_scale (e : BareExponents n) (m w M W : Density n)
    (z : Space n × Space n) :
    exp (1/e.p * scaleLog m M z.1 + 1/e.q * scaleLog w W z.2) * prob e m w z =
      prob e M W z := by
  rw [prob_exp,prob_exp,← Real.exp_add]
  congr 1
  simp only [logKernel,scaleLog,BareExponents.toGlobal_p,BareExponents.toGlobal_r]
  ring

/-! ## Translated probabilities as tests for the linearized joint law

The derivative is evaluated on the entire family of translates
of the fixed base densities. The unknown derivatives of the
optimizers cancel by the marginal identities.
-/

private def HasMass {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (a : ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {a b : ℝ}

private theorem HasMass.add (h : HasMass μ f a) (k : HasMass μ g b) :
    HasMass μ (fun x => f x + g x) (a+b) :=
  ⟨h.1.add k.1,(integral_add h.1 k.1).trans (congrArg₂ (· + ·) h.2 k.2)⟩

private theorem HasMass.sub (h : HasMass μ f a) (k : HasMass μ g b) :
    HasMass μ (fun x => f x - g x) (a-b) :=
  ⟨h.1.sub k.1,(integral_sub h.1 k.1).trans (congrArg₂ (· - ·) h.2 k.2)⟩

private theorem HasMass.scale (h : HasMass μ f a) (c : ℝ) :
    HasMass μ (fun x => c*f x) (c*a) := by
  refine ⟨h.1.const_mul c,?_⟩
  rw [integral_const_mul,h.2]

private theorem HasMass.change (h : HasMass μ f a) (k : ∀ x, f x = g x) (l : a = b) :
    HasMass μ g b := by rwa [← funext k,← l]

end

private def slotTerm (m M : Density n) (d : Space n → ℝ) (p b : ℝ) (x : Space n) :=
  relative m d p b x + (-b/n)*scaleLog m M x

private theorem slot_mass {M : Density n} {d : Space n → ℝ} (p b : ℝ)
    (u : ∀ x, 0 < m.val x) (v : ∀ x, 0 < M.val x)
    (i : Integrable d) (j : Integrable (fun x => M.val x * drift M x))
    (r : BTest volume (fun x => exp (scaleLog m M x))) :
    HasMass volume (fun x => M.val x * slotTerm m M d p b x)
      (1/p*(∫ x, exp (scaleLog m M x)*d x) - b*(moment M - moment m)) := by
  have k : HasMass volume (fun x => exp (scaleLog m M x)*d x) _ := ⟨r.int_mul i,rfl⟩
  have l : HasMass volume (fun x => M.val x * drift M x) (moment M) := ⟨j,rfl⟩
  have a : HasMass volume M.val 1 := ⟨M.int,M.mass⟩
  refine (((k.scale (1/p)).sub (l.scale b)).add (a.scale (b*moment m))).change ?_ (by ring)
  intro x
  rw [scale_exp u v]
  unfold slotTerm relative drift scaleLog
  ring

private theorem slot_exp_mass {M : Density n}
    (u : ∀ x, 0 < m.val x) (v : ∀ x, 0 < M.val x) :
    HasMass volume (fun x => m.val x * exp (scaleLog m M x)) 1 := by
  have a : HasMass volume M.val 1 := ⟨M.int,M.mass⟩
  exact a.change (fun x => by rw [scale_exp u v,mul_div_cancel₀ _ (u x).ne']) rfl

private theorem joint_exp_mass (o : IsUnweightedSymmetric e) (P : PDF e m w)
    {M W : Density n} (Q : PDF e M W) :
    HasMass (baseMeasure n) (fun z => prob e m w z * exp (scaleLog m M z.1)) 1 ∧
    HasMass (baseMeasure n) (fun z => prob e m w z * exp (scaleLog w W z.2)) 1 := by
  obtain ⟨x,i⟩ := slot_exp_mass P.1 Q.1
  obtain ⟨y,j⟩ := slot_exp_mass P.2.1 Q.2.1
  obtain ⟨a,c⟩ := lift_first P o x
  obtain ⟨d,f⟩ := lift_last P o y
  exact ⟨⟨a,c.trans i⟩,⟨d,f.trans j⟩⟩

private def tiltDefect (p q x y : ℝ) :=
  p*(exp x-1)+q*(exp y-1)-(exp (p*x+q*y)-1)

private def tiltChange (p q r s x y : ℝ) :=
  r*(exp x-1)+s*(exp y-1)-exp (p*x+q*y)*(r*x+s*y)

private theorem tilt_mean (o : IsUnweightedSymmetric e) (P : PDF e m w)
    {M W : Density n} (Q : PDF e M W) :
    HasMass (baseMeasure n) (fun z =>
      tiltDefect (1/e.p) (1/e.q) (scaleLog m M z.1) (scaleLog w W z.2) * prob e m w z) 0 := by
  obtain ⟨x,y⟩ := joint_exp_mass o P Q
  have a : HasMass (baseMeasure n) (prob e m w) 1 :=
    ⟨(prob_integral _ _ _).1,prob_unit P.2.2⟩
  have c : HasMass (baseMeasure n) (prob e M W) 1 :=
    ⟨(prob_integral _ _ _).1,prob_unit Q.2.2⟩
  refine ((((x.sub a).scale (1/e.p)).add ((y.sub a).scale (1/e.q))).sub (c.sub a)).change
    (fun z => ?_) (by ring)
  rw [← joint_scale e m w M W]
  unfold tiltDefect
  ring

private def tiltPair (p q r s x y u v : ℝ) :=
  tiltDefect p q x y * v + tiltChange p q r s x y * u

set_option maxHeartbeats 1600000 in
private theorem tilt_algebra (p q r s x y u v : ℝ) :
    p*(exp x*(u*v)) + q*(exp y*(u*v)) - (exp (p*x+q*y)*u) *
      ((v + r*x) + s*y) + (1-p-q)*(u*v) +
      (r*(u*exp x - u)+s*(u*exp y - u)) = tiltPair p q r s x y u (u*v) := by
  unfold tiltPair tiltDefect tiltChange
  ring

set_option maxHeartbeats 1800000 in
private theorem tilt_derivative {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    {M W : Density n} (Q : PDF e M W)
    (i : Integrable (fun x => M.val x * drift M x))
    (j : Integrable (fun x => W.val x * drift W x))
    (u : BTest volume (fun x => exp (scaleLog m M x)))
    (v : BTest volume (fun x => exp (scaleLog w W x))) :
    HasMass (baseMeasure n) (fun z =>
      tiltPair (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) (scaleLog m M z.1)
        (scaleLog w W z.2) (prob e m w z) (lawVelocity e m w d f b z))
      (b*(moment M - moment m) + (1-b)*(moment W - moment w)) := by
  obtain ⟨l,r⟩ := marginal_derivatives H u v
  obtain ⟨C,_,_,k,x,y,z⟩ := H
  have P : PDF e m w := ⟨Center.pm C,Center.pw C,Center.opt C⟩
  have A : HasMass (baseMeasure n) (fun z => exp (scaleLog m M z.1) * lawVelocity e m w d f b z)
      (∫ x, exp (scaleLog m M x)*d x) := ⟨u.fst.int_mul z.1,l⟩
  have B : HasMass (baseMeasure n) (fun z => exp (scaleLog w W z.2) * lawVelocity e m w d f b z)
      (∫ x, exp (scaleLog w W x)*f x) := ⟨v.snd.int_mul z.1,r⟩
  have D : HasMass (baseMeasure n) (lawVelocity e m w d f b) 0 :=
    ⟨z.1,zero_speed z (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
      (fun i => prob_unit (k i)) (prob_unit P.2.2)⟩
  have J : HasMass (baseMeasure n) (prob e m w) 1 :=
    ⟨(prob_integral _ _ _).1,prob_unit P.2.2⟩
  have R := slot_mass e.p b P.1 Q.1 x.1 i u
  have S := slot_mass e.q (1-b) P.2.1 Q.2.1 y.1 j v
  have I := lift_sum Q o R.1 S.1
  have Y : HasMass (baseMeasure n) (fun z => prob e M W z *
      (slotTerm m M d e.p b z.1 + slotTerm w W f e.q (1-b) z.2))
      (1/e.p*(∫ x, exp (scaleLog m M x)*d x) - b*(moment M - moment m) +
      (1/e.q*(∫ x, exp (scaleLog w W x)*f x) - (1-b)*(moment W - moment w))) :=
    ⟨I.1,I.2.trans (congrArg₂ (· + ·) R.2 S.2)⟩
  obtain ⟨L,K⟩ := joint_exp_mass o P Q
  refine (((((A.scale (1/e.p)).add (B.scale (1/e.q))).sub Y).add
    (D.scale (1-1/e.p-1/e.q))).add (((L.sub J).scale (-b/n)).add
    ((K.sub J).scale (-(1-b)/n)))).change (fun z => ?_) (by ring)
  rw [← joint_scale e m w M W]
  unfold lawVelocity slotTerm
  rw [← tilt_algebra]
  ring

private def movingLog (m : Density n) (v : Space n) (r : ℝ) :=
  scaleLog m (shifted m (-(r • v)))

private theorem moving_eq (m : Density n) (v x : Space n) (r : ℝ) :
    movingLog m v r x = log (m.val (x + -(r • v))) - log (m.val x) := rfl

private theorem moving_test (C : Center e m w) {u : Space n} (hu : ‖u‖ = 1)
    {K η : ℝ} (p : 0 < K) (d : RegularRay m u K η) {v : Space n}
    (hv : ‖v‖ = 1) (h : ℝ) :
    Continuous (movingLog m v h) ∧ (∀ᵐ x, |movingLog m v h x| ≤ K*|h|) ∧
    BTest volume (fun x => exp (movingLog m v h x)) := by
  have k : Continuous (movingLog m v h) :=
    (((Center.cm C).comp (continuous_id.add continuous_const)).log
      (fun x => (Center.pm C _).ne')).sub ((Center.cm C).log (fun x => (Center.pm C _).ne'))
  have y : ∀ᵐ x, |movingLog m v h x| ≤ K*|h| := by
    filter_upwards [ae_ne_zero e.toGlobal,
      (measurePreserving_add_right volume (-(h • v))).quasiMeasurePreserving.ae
        (ae_ne_zero e.toGlobal)] with x hx hy
    let z := x + -(h • v)
    have a : 0 < ‖z‖ := norm_pos_iff.mpr hy
    have b : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have l := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := radialLog m u) (fun s hs =>
        let ⟨_,_,_,_,a⟩ := d s hs
        a.differentiableAt) (C := K) (fun s hs => by
          obtain ⟨A,pa,i,_,j⟩ := d s hs
          rwa [j.deriv,norm_neg,Real.norm_of_nonneg pa.le]) a b
    rw [radial_log_eq C hu,radial_log_eq C hu,Real.norm_eq_abs,Real.norm_eq_abs] at l
    have q := abs_norm_sub_norm_le x z
    rw [show x-z = h • v by unfold z; abel,norm_smul,hv,mul_one,Real.norm_eq_abs] at q
    rw [moving_eq,abs_sub_comm]
    exact l.trans (mul_le_mul_of_nonneg_left q p.le)
  refine ⟨k,y,k.rexp.aestronglyMeasurable,exp (K*|h|),?_⟩
  filter_upwards [y] with x hx
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans hx)

private theorem moving_bdd (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) :
    ∃ K > 0, ∀ h, Continuous (movingLog m v h) ∧ (∀ᵐ x, |movingLog m v h x| ≤ K*|h|) ∧
      BTest volume (fun x => exp (movingLog m v h x)) := by
  have a := lt_min zero_lt_one e.hα_pos
  obtain ⟨u,K,hu,p,d⟩ := radial_score C o (half_pos a)
    ((half_lt_self a).le.trans (min_le_left _ _))
    ((half_lt_self a).trans_le (min_le_right _ _))
  exact ⟨K,p,moving_test C hu p d hv⟩

private theorem moving_identity {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) (r : ℝ) :
    HasMass (baseMeasure n) (fun z =>
      tiltDefect (1/e.p) (1/e.q) (movingLog m v r z.1) (movingLog w v r z.2) * prob e m w z) 0 ∧
    HasMass (baseMeasure n) (fun z =>
      tiltPair (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) (movingLog m v r z.1)
        (movingLog w v r z.2) (prob e m w z) (lawVelocity e m w d f b z))
      (b*pin m.val v r + (1-b)*pin w.val v r) := by
  have C := H.1
  have P : PDF e m w := ⟨Center.pm C,Center.pw C,Center.opt C⟩
  have Q : PDF e (shifted m (-(r • v))) (shifted w (-(r • v))) :=
    ⟨fun x => Center.pm C (x+_),fun x => Center.pw C (x+_),translated_optimum o m w P.2.2 _⟩
  obtain ⟨_,_,u⟩ := moving_bdd C o hv
  obtain ⟨_,_,y⟩ := moving_bdd (swap_center C) ⟨o.2,o.1⟩ hv
  obtain ⟨i,j,_⟩ := variation C o h g t l 0
  rw [shift_zero] at i j
  obtain ⟨I,J,_⟩ := variation C o h g t l (-(r • v))
  rw [← difference_pin e m v r i I,← difference_pin e w v r j J]
  exact ⟨tilt_mean o P Q,tilt_derivative o H Q I J (u r).2.2 (y r).2.2⟩

private def tiltQuad (p q x y : ℝ) :=
  p*x^2/2 + q*y^2/2 - (p*x+q*y)^2/2

private def tiltQuadChange (p q r s x y : ℝ) :=
  r*x^2/2 + s*y^2/2 - (p*x+q*y)*(r*x+s*y)

/-! ## Passage to the infinitesimal translation test -/

private def expTail (x : ℝ) := if x = 0 then 1/2 else (exp x - 1 - x)/x^2

private theorem expTail_eq (x : ℝ) : exp x = 1+x+x^2*expTail x := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  rw [expTail,ite_eq_right h,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  ring

private theorem expTail_cont : Continuous expTail := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε p
    refine ⟨min 1 ε,lt_min zero_lt_one p,fun y hy => ?_⟩
    rw [Real.dist_eq,sub_zero] at hy
    obtain ⟨a,b⟩ := lt_min_iff.mp hy
    rcases eq_or_ne y 0 with e|e
    · simpa only [e,dist_self] using p
    have t := Real.exp_bound a.le (show 0 < 3 by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    rw [Real.dist_eq,expTail,ite_eq_right e,expTail,ite_eq_left rfl]
    rw [show (exp y-1-y)/y^2-1/2 = (exp y-(1+y+y^2/2))/y^2 by field_simp; ring,
      abs_div,abs_pow,div_lt_iff₀ (pow_pos (abs_pos.mpr e) 2)]
    have g := mul_lt_mul_of_pos_right b (pow_pos (abs_pos.mpr e) 2)
    linarith only [t,g,pow_pos (abs_pos.mpr e) 3]
  · have t : ContinuousAt (fun y : ℝ => (exp y - 1 - y)/y^2) x := by fun_prop (disch := positivity)
    exact t.congr (eventually_ne_nhds h |>.mono fun y hy => by rw [expTail,ite_eq_right hy])

private def expQuadratic (h x : ℝ) := x^2 * expTail (h*x)

private def scaledTilt (p q : ℝ) (z : ℝ × ℝ × ℝ) :=
  p * expQuadratic z.1 z.2.1 + q * expQuadratic z.1 z.2.2 -
    expQuadratic z.1 (p*z.2.1+q*z.2.2)

private def scaledChange (p q r s : ℝ) (z : ℝ × ℝ × ℝ) :=
  r * expQuadratic z.1 z.2.1 + s * expQuadratic z.1 z.2.2 -
    ((p*z.2.1+q*z.2.2) + z.1*expQuadratic z.1 (p*z.2.1+q*z.2.2)) *
      (r*z.2.1+s*z.2.2)

private theorem cont_scaled (p q r s : ℝ) :
    Continuous (scaledTilt p q) ∧ Continuous (scaledChange p q r s) := by
  have := expTail_cont
  constructor
  · unfold scaledTilt expQuadratic
    fun_prop
  · unfold scaledChange expQuadratic
    fun_prop

private theorem scaled_zero (p q r s x y : ℝ) :
    scaledTilt p q (0,x,y) = tiltQuad p q x y ∧
    scaledChange p q r s (0,x,y) = tiltQuadChange p q r s x y := by
  simp only [scaledTilt,scaledChange,tiltQuad,tiltQuadChange,expQuadratic,zero_mul,
    add_zero,show expTail 0 = 1/2 by simp [expTail]]
  constructor <;> ring

private theorem exp_scale (h x : ℝ) :
    exp (h*x) = 1+h*x+h^2*expQuadratic h x := by
  rw [expTail_eq,expQuadratic]
  ring

set_option maxHeartbeats 1100000 in
private theorem scaled_nonzero (p q r s h x y : ℝ) (ph : h ≠ 0) :
    scaledTilt p q (h,x/h,y/h) = tiltDefect p q x y / h^2 ∧
    scaledChange p q r s (h,x/h,y/h) = tiltChange p q r s x y / h^2 := by
  obtain ⟨X,rfl⟩ : ∃ X, x = h*X := ⟨x/h,(mul_div_cancel₀ _ ph).symm⟩
  obtain ⟨Y,rfl⟩ : ∃ Y, y = h*Y := ⟨y/h,(mul_div_cancel₀ _ ph).symm⟩
  simp only [mul_div_cancel_left₀ _ ph,scaledTilt,scaledChange,tiltDefect,tiltChange,
    show p*(h*X) + q*(h*Y) = h*(p*X+q*Y) by ring,exp_scale]
  constructor <;> rw [eq_div_iff (pow_ne_zero 2 ph)] <;> ring

private def scaledLog (m : Density n) (v : Space n) (h : ℝ) (x : Space n) :=
  movingLog m v h x / h

private theorem scaled_log_bound (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) :
    (∀ h, Continuous (scaledLog m v h)) ∧
    ∃ K > 0, ∀ h > 0, ∀ᵐ x, |scaledLog m v h x| ≤ K := by
  obtain ⟨K,p,d⟩ := moving_bdd C o hv
  refine ⟨fun h => (d h).1.div_const _,K,p,fun h ph => ?_⟩
  filter_upwards [(d h).2.1] with x hx
  rw [scaledLog,abs_div,div_le_iff₀ (abs_pos.mpr ph.ne')]
  exact hx

private def LogTest (m : Density n) (v : Space n) (u : Space n → ℝ) :=
  BTest volume u ∧
  (∀ᵐ x, Tendsto (fun h => scaledLog m v h x) (𝓝[>] 0) (𝓝 (u x))) ∧
  (∀ᵐ x, u (σ v x) = -u x) ∧
  (∃ H : ℝ → ℝ, ∀ᵐ x, u x = H ‖x‖ * ⟪v,x⟫) ∧
  marginal m u = 4 * Nvalue m v

set_option maxHeartbeats 1200000 in
private theorem log_test (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) : ∃ u, LogTest m v u := by
  have a := lt_min zero_lt_one e.hα_pos
  obtain ⟨w',K,hw,p,d⟩ := radial_score C o (half_pos a)
    ((half_lt_self a).le.trans (min_le_left _ _))
    ((half_lt_self a).trans_le (min_le_right _ _))
  let F := fun r => -deriv (radialLog m w') r / r
  let u := fun x => F ‖x‖ * ⟪v,x⟫
  have l : ∀ᵐ x, Tendsto (fun h => scaledLog m v h x) (𝓝[>] 0) (𝓝 (u x)) := by
    filter_upwards [ae_ne_zero e.toGlobal] with x hx
    obtain ⟨A,_,_,_,j⟩ := d _ (norm_pos_iff.mpr hx)
    have k := (radial_differentiation C hw hx j (-v)).log
      (by simpa only [zero_smul,add_zero] using (Center.pm C x).ne')
    have t := k.tendsto_slope_zero_right
    simp only [zero_smul,neg_zero,add_zero,zero_add,inner_neg_left,smul_neg,smul_eq_mul,
      ← div_eq_inv_mul,mul_div_cancel_left₀ _ (Center.pm C x).ne'] at t
    unfold u F
    rw [j.deriv,neg_neg,show A / ‖x‖ * ⟪v,x⟫ = -A / ‖x‖ * -⟪v,x⟫ by ring]
    exact t
  obtain ⟨c,_,_,_⟩ := scaled_log_bound C o hv
  have me := aestronglyMeasurable_of_tendsto_ae _ (fun h => (c h).aestronglyMeasurable) l
  have bd : ∀ᵐ x, ‖u x‖ ≤ K := by
    filter_upwards [ae_ne_zero e.toGlobal] with x hx
    obtain ⟨A,pa,j,_,k⟩ := d _ (norm_pos_iff.mpr hx)
    unfold u F
    rw [k.deriv,neg_neg,norm_mul,Real.norm_of_nonneg (div_nonneg pa.le (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm v x)
      (div_nonneg pa.le (norm_nonneg _))).trans ?_
    rwa [hv,one_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  refine ⟨u,⟨me,K,bd⟩,l,ae_of_all _ (fun x => ?_),⟨F,ae_of_all _ (fun x => rfl)⟩,?_⟩
  · unfold u
    rw [(σ v).norm_map,OddReflection.reflect_coord,mul_neg]
  · unfold marginal Nvalue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_ne_zero e.toGlobal] with x hx
    obtain ⟨A,_,_,_,k⟩ := d _ (norm_pos_iff.mpr hx)
    have j := (radial_differentiation C hw hx k v).sqrt
      (by simpa only [zero_smul,add_zero] using (Center.pm C x).ne')
    unfold rootDerivative u F
    rw [k.deriv,j.deriv,zero_smul,add_zero,div_pow,mul_pow (2:ℝ),Real.sq_sqrt (Center.pm C x).le]
    have px := Center.pm C x
    have nx := norm_pos_iff.mpr hx
    field_simp
    ring

private def logPoint (m w : Density n) (v : Space n) (h : ℝ) (z : Space n × Space n) :=
  (h,scaledLog m v h z.1,scaledLog w v h z.2)

private theorem compact_test (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ} (a : LogTest m v u) (b : LogTest w v y)
    {F : ℝ × ℝ × ℝ → ℝ} (k : Continuous F)
    {j : Space n × Space n → ℝ} (i : Integrable j (baseMeasure n)) :
    Tendsto (fun h => ∫ z, F (logPoint m w v h z) * j z ∂baseMeasure n) (𝓝[>] 0)
      (𝓝 (∫ z, F (0,u z.1,y z.2) * j z ∂baseMeasure n)) := by
  obtain ⟨x,A,_,d⟩ := scaled_log_bound C o hv
  obtain ⟨t,B,_,f⟩ := scaled_log_bound (swap_center C) ⟨o.2,o.1⟩ hv
  have q := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -B) (b := B)))
  obtain ⟨M,l⟩ := q.exists_bound_of_continuousOn k.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun z => M*‖j z‖)
    (Eventually.of_forall fun h => ?_) ?_ (i.norm.const_mul M) ?_
  · have a' : Continuous (logPoint m w v h) := continuous_const.prodMk
      (((x h).comp continuous_fst).prodMk ((t h).comp continuous_snd))
    exact (k.comp a').aestronglyMeasurable.mul i.1
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h p r
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (d h p),
      Measure.quasiMeasurePreserving_snd.ae (f h p)] with z hz jz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (l _ ⟨⟨le_of_lt p,r.le⟩,abs_le.mp hz,abs_le.mp jz⟩)
      (norm_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.2.1,
      Measure.quasiMeasurePreserving_snd.ae b.2.1] with z hz jz
    have t' : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ((k.tendsto _).comp (t'.prodMk_nhds (hz.prodMk_nhds jz))).mul_const _

private theorem compact_integrable (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {F : ℝ × ℝ × ℝ → ℝ} (k : Continuous F)
    {j : Space n × Space n → ℝ} (i : Integrable j (baseMeasure n))
    {h : ℝ} (p : 0 < h) :
    Integrable (fun z => F (logPoint m w v h z) * j z) (baseMeasure n) := by
  obtain ⟨x,A,_,d⟩ := scaled_log_bound C o hv
  obtain ⟨t,B,_,f⟩ := scaled_log_bound (swap_center C) ⟨o.2,o.1⟩ hv
  have q := (isCompact_singleton (x := h)).prod
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -B) (b := B)))
  obtain ⟨M,l⟩ := q.exists_bound_of_continuousOn k.continuousOn
  have a' : Continuous (logPoint m w v h) := continuous_const.prodMk
    (((x h).comp continuous_fst).prodMk ((t h).comp continuous_snd))
  refine i.bdd_mul (k.comp a').aestronglyMeasurable (c := M) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (d h p),
    Measure.quasiMeasurePreserving_snd.ae (f h p)] with z hz jz
  exact l _ ⟨rfl,abs_le.mp hz,abs_le.mp jz⟩

private theorem second_order_zero {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ} (x : LogTest m v u) (z : LogTest w v y) :
    (∫ j, tiltQuad (1/e.p) (1/e.q) (u j.1) (y j.2) * prob e m w j ∂baseMeasure n) = 0 := by
  have k := compact_test H.1 o hv x z (cont_scaled (1/e.p) (1/e.q) 0 0).1
    (prob_integral e m w).1
  simp_rw [fun a b => (scaled_zero (1/e.p) (1/e.q) 0 0 a b).1] at k
  apply tendsto_nhds_unique k
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r pr
  have eq := (moving_identity o H h g t l hv r).1.2
  simp only [logPoint,scaledLog,fun x y => (scaled_nonzero (1/e.p) (1/e.q) 0 0 r x y
    (ne_of_gt pr)).1,div_mul_eq_mul_div,integral_div,eq,zero_div]

set_option maxHeartbeats 1450000 in
private theorem second_order_first {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ} (x : LogTest m v u) (z : LogTest w v y) :
    (∫ j, tiltQuad (1/e.p) (1/e.q) (u j.1) (y j.2) * lawVelocity e m w d f b j ∂baseMeasure n) +
    (∫ j, tiltQuadChange (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) (u j.1) (y j.2) *
      prob e m w j ∂baseMeasure n) =
      (b*Ivalue m v + (1-b)*Ivalue w v)/2 := by
  obtain ⟨A,B⟩ := cont_scaled (1/e.p) (1/e.q) (-b/n) (-(1-b)/n)
  have i := H.2.2.2.2.2.2.1
  have j := (prob_integral e m w).1
  have k := (compact_test H.1 o hv x z A i).add (compact_test H.1 o hv x z B j)
  simp_rw [fun a c => (scaled_zero (1/e.p) (1/e.q) 0 0 a c).1,
    fun a c => (scaled_zero (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) a c).2] at k
  have p := (one_asymptotic H.1 o hv).2.2.2
  have q := (one_asymptotic (swap_center H.1) ⟨o.2,o.1⟩ hv).2.2.2
  have L := (p.const_mul b).add (q.const_mul (1-b))
  rw [show b*(Ivalue m v/2)+(1-b)*(Ivalue w v/2) =
    (b*Ivalue m v+(1-b)*Ivalue w v)/2 by ring] at L
  apply tendsto_nhds_unique k
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r pr
  have eq := (moving_identity o H h g t l hv r).2.2
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← eq,← integral_div,
    ← integral_add (compact_integrable H.1 o hv A i pr) (compact_integrable H.1 o hv B j pr)]
  apply integral_congr_ae
  exact ae_of_all _ fun w' => by
    have r' := scaled_nonzero (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) r
      (movingLog m v r w'.1) (movingLog w v r w'.2) (ne_of_gt pr)
    unfold logPoint scaledLog tiltPair
    simp only [r'.1,r'.2]
    ring

private def quadCost (p q X Y Z : ℝ) :=
  ((p-p^2)/2)*X + ((q-q^2)/2)*Y - (p*q)*Z

private def quadChange (p q r s X Y Z : ℝ) :=
  ((r-2*p*r)/2)*X + ((s-2*q*s)/2)*Y - (p*s+r*q)*Z

private theorem quad_integrals {j : Space n × Space n → ℝ} (h : Integrable j (baseMeasure n))
    {u y : Space n → ℝ} (x : BTest volume u) (z : BTest volume y)
    (p q r s : ℝ) :
    let X := ∫ a, (u a.1)^2*j a ∂baseMeasure n
    let Y := ∫ a, (y a.2)^2*j a ∂baseMeasure n
    let Z := ∫ a, (u a.1*y a.2)*j a ∂baseMeasure n
    (∫ a, tiltQuad p q (u a.1) (y a.2) * j a ∂baseMeasure n) = quadCost p q X Y Z ∧
    (∫ a, tiltQuadChange p q r s (u a.1) (y a.2) * j a ∂baseMeasure n) =
      quadChange p q r s X Y Z := by
  intro X Y Z
  have A : HasMass (baseMeasure n) (fun a => u a.1 ^ 2 * j a) X := ⟨x.square.fst.int_mul h,rfl⟩
  have B : HasMass (baseMeasure n) (fun a => y a.2 ^ 2 * j a) Y := ⟨z.square.snd.int_mul h,rfl⟩
  have C : HasMass (baseMeasure n) (fun a => u a.1 * y a.2 * j a) Z := ⟨(x.prod z).int_mul h,rfl⟩
  constructor
  · have t := ((A.scale ((p-p^2)/2)).add (B.scale ((q-q^2)/2))).sub (C.scale (p*q))
    exact (integral_congr_ae (ae_of_all _ fun a => by unfold tiltQuad; ring)).trans t.2
  · have t := ((A.scale ((r-2*p*r)/2)).add (B.scale ((s-2*q*s)/2))).sub (C.scale (p*s+r*q))
    exact (integral_congr_ae (ae_of_all _ fun a => by unfold tiltQuadChange; ring)).trans t.2

set_option maxHeartbeats 1600000 in
private theorem quad_diff {T p q X Y Z : ℕ → ℝ} {P Q R S A B C U V W : ℝ}
    (t : Tendsto T atTop (𝓝 0)) (g : ∀ i, 0 < T i)
    (a : DiffSeq T p P R) (b : DiffSeq T q Q S)
    (x : DiffSeq T X A U) (y : DiffSeq T Y B V) (z : DiffSeq T Z C W) :
    DiffSeq T (fun i => quadCost (p i) (q i) (X i) (Y i) (Z i)) (quadCost P Q A B C)
      (quadCost P Q U V W + quadChange P Q R S A B C) := by
  have h := ((((a.sub (a.mul a g t)).scalar (1/2)).mul x g t).add
    (((b.sub (b.mul b g t)).scalar (1/2)).mul y g t)).sub ((a.mul b g t).mul z g t)
  unfold quadCost quadChange
  convert h using 1
  · funext i
    ring
  · ring
  · ring

private def testQuad (e : BareExponents n) (m w : Density n) (u y : Space n → ℝ) :=
  quadCost (1/e.p) (1/e.q) (marginal m u) (marginal w y) (coupling e m w u y)

set_option maxHeartbeats 1400000 in
private theorem test_quad_diff {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {u y : Space n → ℝ} (x : BTest volume u) (z : BTest volume y) :
    DiffSeq (totalWeight ∘ E) (fun i => testQuad (E i) (a i) (c i) u y)
      (∫ j, tiltQuad (1/e.p) (1/e.q) (u j.1) (y j.2) * prob e m w j ∂baseMeasure n)
      ((∫ j, tiltQuad (1/e.p) (1/e.q) (u j.1) (y j.2) * lawVelocity e m w d f b j ∂baseMeasure n) +
        (∫ j, tiltQuadChange (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) (u j.1) (y j.2) *
          prob e m w j ∂baseMeasure n)) := by
  obtain ⟨l₁,l₂⟩ := marginal_derivatives H x.square z.square
  obtain ⟨C,r,_,_,i,j,k⟩ := H
  obtain ⟨_,_,A,B⟩ := split_diff h g l
  have a' := i.test (fun n => (a n).int) m.int x.square
  have b' := j.test (fun n => (c n).int) w.int z.square
  have c' := k.test (fun n => (prob_integral _ _ _).1) (prob_integral _ _ _).1 (x.prod z)
  have I := quad_integrals (prob_integral e m w).1 x z (1/e.p) (1/e.q) (-b/n) (-(1-b)/n)
  have J := quad_integrals k.1 x z (1/e.p) (1/e.q) 0 0
  obtain ⟨_,M⟩ := median_model r (Center.opt C)
  have D := model_laws M x.square z.square
  rw [I.1,I.2,J.1,l₁,l₂,D.1,D.2]
  exact quad_diff t g A B a' b' c'

private theorem quad_limit {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ} (x : LogTest m v u) (z : LogTest w v y) :
    Tendsto (fun i => testQuad (E i) (a i) (c i) u y / totalWeight (E i)) atTop
      (𝓝 ((b*Ivalue m v + (1-b)*Ivalue w v)/2)) := by
  have j := test_quad_diff H h g t l x.1 z.1
  rw [second_order_zero o H h g t l hv x z,second_order_first o H h g t l hv x z] at j
  simpa only [DiffSeq,sub_zero,Function.comp_def] using j

private def rayleighPrice (e : BareExponents n) (m w : Density n) (u y : Space n → ℝ) :=
  testQuad e m w u y / ((marginal m u + marginal w y)/4)

private theorem rayleigh_limit {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ} (x : LogTest m v u) (z : LogTest w v y) :
    (∀ᶠ i in atTop, 0 < marginal (a i) u + marginal (c i) y) ∧
    Tendsto (fun i => rayleighPrice (E i) (a i) (c i) u y / totalWeight (E i)) atTop
      (𝓝 ((b*Ivalue m v + (1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)))) := by
  have k := quad_limit o H h g t l hv x z
  have X : Tendsto (fun i => marginal (a i) u) atTop (𝓝 (marginal m u)) :=
    (H.2.2.2.2.1.test (fun i => (a i).int) m.int x.1.square).value g t
  have Y : Tendsto (fun i => marginal (c i) y) atTop (𝓝 (marginal w y)) :=
    (H.2.2.2.2.2.1.test (fun i => (c i).int) w.int z.1.square).value g t
  rw [x.2.2.2.2] at X
  rw [z.2.2.2.2] at Y
  have p := (one_asymptotic H.1 o hv).1
  have q := (one_asymptotic (swap_center H.1) ⟨o.2,o.1⟩ hv).1
  have r := (X.add Y).div_const 4
  rw [show (4*Nvalue m v+4*Nvalue w v)/4 = Nvalue m v+Nvalue w v by ring] at r
  refine ⟨(X.add Y).eventually_const_lt (by positivity),?_⟩
  rw [div_mul_eq_div_div _ 2 (Nvalue m v + Nvalue w v)]
  exact (k.div r (add_pos p q).ne').congr fun i => div_right_comm _ _ _

private theorem arithmetic_cross {a b t : ℝ} (x : 0 ≤ a) (y : 0 ≤ b)
    (h : t^2 ≤ a*b) : 2*t ≤ a+b := by
  by_contra! r
  have l := pow_lt_pow_left₀ r (add_nonneg x y) (show 2 ≠ (0:ℕ) by decide)
  linarith only [l,h,sq_nonneg (a-b)]

set_option maxHeartbeats 1200000 in
private theorem quad_rayleigh (e : BareExponents n) {X Y Z s : ℝ}
    (x : 0 ≤ X) (y : 0 ≤ Y) (k : 0 < X+Y)
    (z : Z^2 ≤ s^2*X*Y) :
    angularRoot e s ≤ quadCost (1/e.p) (1/e.q) X Y Z / ((X+Y)/4) := by
  let l := angularRoot e s
  obtain ⟨a,b,c⟩ := root_control (dq e.p) (dq e.q) (2*s/(e.p*e.q))
  change l ≤ _ at a b
  change (dq e.p-l)*(dq e.q-l) = _ at c
  have X' := mul_nonneg (sub_nonneg.mpr a) x
  have Y' := mul_nonneg (sub_nonneg.mpr b) y
  have i : (2*Z/(e.p*e.q))^2 ≤ (dq e.p-l)*X*((dq e.q-l)*Y) := by
    calc
      _ = (2/(e.p*e.q))^2 * Z^2 := by ring
      _ ≤ (2/(e.p*e.q))^2 * (s^2*X*Y) := mul_le_mul_of_nonneg_left z (sq_nonneg _)
      _ = _ := by
        rw [show (dq e.p-l)*X*((dq e.q-l)*Y) =
          (dq e.p-l)*(dq e.q-l)*X*Y by ring,c]
        ring
  have t := arithmetic_cross X' Y' i
  have j (p : ℝ) (hp : 0 < p) : (1/p-(1/p)^2)/2 = dq p/4 := by
    unfold dq
    field_simp
    ring
  rw [le_div_iff₀ (by positivity : 0 < (X+Y)/4),quadCost,j _ e.p_pos,j _ e.q_pos,
    show (1/e.p*(1/e.q))*Z = (2*Z/(e.p*e.q))/2 by ring]
  unfold l at t
  linarith only [t]

private theorem rayleigh_bound {S : CenteredSolution e.toGlobal} (J : Model S m w)
    {v : Space n} (hv : ‖v‖ = 1) {u y : Space n → ℝ}
    (X : BTest volume u) (Y : BTest volume y)
    (A : ∀ᵐ x, u (σ v x) = -u x)
    (B : ∃ H : ℝ → ℝ, ∀ᵐ x, u x = H ‖x‖ * ⟪v,x⟫)
    (k : 0 < marginal m u + marginal w y)
    {s : ℝ} (h : firstNorm S ^ 2 ≤ s^2) :
    angularRoot e s ≤ rayleighPrice e m w u y := by
  have x : 0 ≤ marginal m u := integral_nonneg_of_ae
    (m.pos.mono fun _ hx => mul_nonneg (sq_nonneg _) hx.le)
  have z : 0 ≤ marginal w y := integral_nonneg_of_ae
    (w.pos.mono fun _ hx => mul_nonneg (sq_nonneg _) hx.le)
  apply quad_rayleigh e x z k
  have p := first_test_bound J X Y (norm_ne_zero_iff.mp (hv ▸ one_ne_zero : ‖v‖ ≠ 0)) A B
  exact p.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h x) z)

private theorem gap_by_rayleigh (e : BareExponents n) (s : ℝ) {R : ℝ}
    (h : angularRoot e s ≤ R) :
    angularGap e s ≤ R*(1/dq e.p+1/dq e.q) := by
  have p := block_pos e.hp
  have q := block_pos e.hq
  have i := (determinant e s).2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos p q)
  rw [← i,show dq e.p*dq e.q*(angularRoot e s*(1/dq e.p+1/dq e.q)) =
      angularRoot e s*(dq e.p+dq e.q) by field_simp; ring]
  linarith only [sq_nonneg (angularRoot e s)]

private def factor (e : BareExponents n) := 1/dq e.p+1/dq e.q

private theorem factor_limit (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    Tendsto (factor ∘ E) atTop (𝓝 (factor e)) := by
  obtain ⟨u,v⟩ := block_tendsto o h t
  exact ((tendsto_const_nhds (x := (1:ℝ))).div u (block_pos e.hp).ne').add
    (tendsto_const_nhds.div v (block_pos e.hq).ne')

private theorem ordered_gaps (e : BareExponents n) {s z : ℝ}
    (p : 0 ≤ z) (j : z ≤ s) (b : s^2 < (e.p-1)*(e.q-1)) :
    0 < angularGap e s ∧ angularGap e s ≤ angularGap e z := by
  have a := mul_pos (sub_pos.mpr e.hp) (sub_pos.mpr e.hq)
  rw [gap_formula,gap_formula]
  exact ⟨sub_pos.mpr ((div_lt_one a).mpr b),sub_le_sub_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ p j 2) a.le) _⟩

private def PriceData (E : ℕ → BareExponents n) (s z : ℕ → ℝ) : Prop :=
  (∀ i, 0 < angularGap (E i) (s i) ∧ angularGap (E i) (s i) ≤ angularGap (E i) (z i)) ∧
  ∀ᶠ i in atTop, cn (E i) = angularRoot (E i) (s i) ∧
    ∀ P ∈ families (E i), localCoefficient P = cn (E i)

private theorem price_data (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {a c : ℕ → Density n} (r : ∀ i, medianPair (a i) (c i))
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    {S : ∀ i, CenteredSolution (E i).toGlobal} (J : ∀ i, Model (S i) (a i) (c i)) :
    ∃ s, (∀ i, 𝑨[n,E i,s i,firstNorm (S i)] ∧ 0 ≤ firstNorm (S i) ∧ firstNorm (S i) ≤ s i ∧
      s i ^ 2 < ((E i).p-1)*((E i).q-1)) ∧ PriceData E s (fun i => firstNorm (S i)) := by
  choose s H p v u up lo using fun i => physical_norms (J i) (g i)
  refine ⟨s,fun i => ⟨H i,p i,v i,u i⟩,fun i => ordered_gaps _ (p i) (v i) (u i),?_⟩
  have b (i) : firstNorm (S i) ^ 2 ≤ (s i)^2 := pow_le_pow_left₀ (p i) (v i) _
  have zl := sector_limit (E := E) (a := a) (c := c) (S := S) o h t r k J
    (fun i => (b i).trans_lt (u i))
  have sl := tendsto_of_tendsto_of_tendsto_of_le_of_le zl (critical_limit (coord_limit o h t))
    b (fun i => (u i).le)
  have q := vanish_by_test o (E := E) h t up sl
  filter_upwards [q.eventually_lt (floor_limit o (E := E) h t) (floor_pos e)] with i hi
  exact price_equality hi (up i) (lo i)

private def UpperData (E : ℕ → BareExponents n) (s z : ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 L) ∧
    ∀ᶠ i in atTop, angularRoot (E i) (s i)/totalWeight (E i) ≤ R i ∧
      angularGap (E i) (z i)/totalWeight (E i) ≤ R i*factor (E i)

private theorem upper_data (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {a c : ℕ → Density n} {d f : Space n → ℝ} (H : Laws e E m w a c d f b)
    {S : ∀ i, CenteredSolution (E i).toGlobal} (J : ∀ i, Model (S i) (a i) (c i))
    {s : ℕ → ℝ} (j : ∀ i, firstNorm (S i)^2 ≤ s i^2) {v : Space n} (hv : ‖v‖ = 1) :
    UpperData E s (fun i => firstNorm (S i))
      ((b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v))) := by
  obtain ⟨u,x⟩ := log_test H.1 o hv
  obtain ⟨y,z⟩ := log_test (swap_center H.1) ⟨o.2,o.1⟩ hv
  obtain ⟨p,q⟩ := rayleigh_limit o H h g t l hv x z
  refine ⟨_,q,?_⟩
  filter_upwards [p] with i hi
  have t' : 0 < totalWeight (E i) := g i
  have k (r) (hr : firstNorm (S i) ^ 2 ≤ r ^ 2) :=
    rayleigh_bound (J i) hv x.1 z.1 x.2.2.1 x.2.2.2.1 hi hr
  refine ⟨div_le_div_of_nonneg_right (k _ (j i)) t'.le,?_⟩
  have y' := gap_by_rayleigh (E i) (firstNorm (S i)) (k _ le_rfl)
  exact (div_le_div_of_nonneg_right y' t'.le).trans_eq (by unfold factor; ring)

private theorem upper_results (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {s z : ℕ → ℝ} (p : PriceData E s z) {L : ℝ} (u : UpperData E s z L) :
    let T := totalWeight ∘ E
    let D := fun (a : ℕ → ℝ) i => angularGap (E i) (a i)/T i
    (∀ ε > 0, ∀ᶠ i in atTop, 0 < D s i ∧ D s i ≤ D z i ∧ D z i < L*factor e+ε ∧
      ∀ P ∈ families (E i), localCoefficient P/T i < L+ε) ∧
    ((∀ ε > 0, ∀ᶠ i in atTop, ∀ P ∈ families (E i), |localCoefficient P/T i-L| < ε) ∧
      Tendsto (D s) atTop (𝓝 (L*factor e)) ∧ Tendsto (D z) atTop (𝓝 (L*factor e)) ↔
      ∀ k < L, ∀ᶠ i in atTop, k < cn (E i)/T i) := by
  intro T D
  obtain ⟨R,y,b⟩ := u
  have r := y.mul (factor_limit o h t)
  have q (i) : 0 < T i := g i
  have j (i) : D s i ≤ D z i := div_le_div_of_nonneg_right (p.1 i).2 (q i).le
  refine ⟨fun ε pe => ?_,fun ⟨m,_,_⟩ k hk => ?_,fun v => ?_⟩
  · filter_upwards [p.2,b,y.eventually_lt_const (lt_add_of_pos_right L pe),
      r.eventually_lt_const (lt_add_of_pos_right _ pe)] with i hi bi yi ri
    refine ⟨div_pos (p.1 i).1 (q i),j i,bi.2.trans_lt ri,fun P hP => ?_⟩
    rw [hi.2 _ hP,hi.1]
    exact bi.1.trans_lt yi
  · filter_upwards [m _ (sub_pos.mpr hk)] with i hi
    have a := hi (ratios (E i)) (by simp [families])
    rw [local_nonneg] at a
    linarith only [(abs_lt.mp a).1]
  · have a : Tendsto (fun i => cn (E i)/T i) atTop (𝓝 L) := by
      refine tendsto_order.mpr ⟨v,fun k hk => ?_⟩
      filter_upwards [p.2,b,y.eventually_lt_const hk] with i hi bi yi
      rw [hi.1]
      exact bi.1.trans_lt yi
    have d : Tendsto (D s) atTop (𝓝 (L*factor e)) :=
      (rate_equivalence o h g t s L).mp (a.congr' (p.2.mono fun i hi => by rw [hi.1]; rfl))
    refine ⟨fun ε pe => ?_,d,tendsto_of_tendsto_of_tendsto_of_le_of_le' d r
      (Eventually.of_forall j) (b.mono fun _ hi => hi.2)⟩
    filter_upwards [p.2,Metric.tendsto_nhds.mp a ε pe] with i hi ai
    intro P hP
    rw [hi.2 P hP]
    rw [Real.dist_eq] at ai
    exact ai

set_option maxHeartbeats 2700000 in
/-- The two sharp upper estimates on the median-normalized branch.
The second norm is taken on the first angular sector, which in
dimension one is the entire odd space. A lower bound on the
nonnegative local coefficient suffices for both limits. -/
theorem bare_theorem_5_local_and_angular_upper {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (s z : ℕ → ℝ),
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧ (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
    (∀ i, 𝑨[n,E i,s i,z i] ∧ 0 ≤ z i ∧ z i ≤ s i ∧ (s i)^2 < ((E i).p-1)*((E i).q-1)) ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      let T := fun i => (E i).β + (E i).γ
      let d := fun p : ℝ => 2*(p-1)/p^2
      let N := 𝑵[n,m,v] + 𝑵[n,w,v]
      let L := (b*𝑰[n,m,v] + (1-b)*𝑰[n,w,v])/(2*N)
      let A := L*(1/d e.p+1/d e.q)
      let D := fun (a : ℕ → ℝ) i => (1-(E i).P*(E i).Q*(a i)^2)/T i
      let Q := 𝑸[n,m,w,v,b]
      let G := sInf (Q '' Ioi 0)
      0 < G ∧ G ≤ L ∧ 0 < L ∧ Tendsto Q (𝓝[>] 0) (𝓝 L) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, 0 < D s i ∧ D s i ≤ D z i ∧ D z i < A+ε ∧
        ∀ P ∈ 𝑲[E i], 0 < sInf (P univ)/T i ∧ sInf (P univ)/T i < G+ε ∧
          sInf (P univ)/T i ≤ 𝑯[P]/T i ∧ 𝑯[P]/T i < L+ε) ∧
      ((∀ ε > 0, ∀ᶠ i in atTop, ∀ P ∈ 𝑲[E i], |𝑯[P]/T i-L| < ε) ∧
        Tendsto (D s) atTop (𝓝 A) ∧ Tendsto (D z) atTop (𝓝 A) ↔
        ∀ k < L, ∀ᶠ i in atTop, k < 𝑯[𝑹[E i]]/T i) := by
  obtain ⟨m,w,a,c,d,f,H⟩ := laws_exist (E := E) o h g t l
  have C := H.1
  have r := H.2.2.1
  have j := H.2.2.2.1
  choose S J using fun i => median_model (r i) (j i)
  obtain ⟨s,F,P⟩ := price_data (E := E) (S := S) o h g t r j J
  have K (i) := pow_le_pow_left₀ (F i).2.1 (F i).2.2.1 2
  refine ⟨m.val,w.val,s,fun i => firstNorm (S i),(BareBridge.isBareExtremal_iff_global_extremal
    _ _ _).mpr (extremal_of_value (Center.opt C)),⟨fun _ _ a => (Center.rm C).1 a,(Center.rm C).2⟩,
    ⟨fun _ _ a => (Center.rw C).1 a,(Center.rw C).2⟩,H.2.1.2.2,m.mass,w.mass,F,?_⟩
  intro v hv T d' N L A D Q G
  have hb := split_bounds g l
  obtain ⟨_,p,u⟩ := inf_pos C o
  obtain ⟨_,_,_,q,_,_,_,k⟩ := reduced_asymptotic C o hv hb
  have B := upper_data (E := E) (S := S) o h g t l H J K hv
  obtain ⟨b₁,b₂⟩ := upper_results (E := E) o h g t P B
  refine ⟨p.trans_le (u v hv b hb),?_,q,k,fun ε pe => ?_,?_⟩
  · apply ge_of_tendsto k
    filter_upwards [self_mem_nhdsWithin] with a pa
    refine csInf_le ⟨0,?_⟩ ⟨a,pa,rfl⟩
    rintro _ ⟨z,_,rfl⟩
    exact pin_lower C v b hb z
  · filter_upwards [b₁ ε pe,upper (E := E) C o h g t l hv (lt_add_of_pos_right _ pe)]
      with i hi yi
    refine ⟨hi.1,hi.2.1,hi.2.2.1,fun R hR => ?_⟩
    have a' := (bare_theorem_5_constants (E i) R hR).2.2.1
    exact ⟨(yi R hR).1,(yi R hR).2,div_le_div_of_nonneg_right a'
      (show 0 < T i from g i).le,hi.2.2.2 R hR⟩
  · simp_rw [← local_nonneg] at b₂
    exact b₂

/-! ## Estimates for simultaneous changes of the weights and the tests

The first variation in total variation gives a smaller order for the
squared Hellinger distance. The strict positivity of the base density
is used here. The resulting estimate is uniform over varying tests
with a common second moment bound under both laws.
-/

private def hell (x y : ℝ) := (√x-√y)^2

private theorem hell_le {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : hell x y ≤ |x-y| := by
  unfold hell
  rcases le_total x y with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith [sq_sqrt a,sq_sqrt b,mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) (sqrt_nonneg x)]
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    nlinarith [sq_sqrt a,sq_sqrt b,mul_le_mul_of_nonneg_left (sqrt_le_sqrt l) (sqrt_nonneg y)]

private theorem hell_point {T a : ℕ → ℝ} {x y : ℝ} (l : DiffSeq T a x y)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) (q : 0 < x) :
    Tendsto (fun i => hell (a i) x / T i) atTop (𝓝 0) := by
  have v := l.value p t
  have k := (Tendsto.mul l ((v.sqrt.sub_const (√x)).div
    (v.sqrt.add_const (√x)) (add_pos (Real.sqrt_pos.mpr q) (Real.sqrt_pos.mpr q)).ne'))
  rw [sub_self,zero_div,mul_zero] at k
  refine k.congr' ?_
  filter_upwards [v.eventually_const_lt q] with i hi
  have g := add_pos (Real.sqrt_pos.mpr hi) (Real.sqrt_pos.mpr q)
  change (a i-x)/T i*((√(a i)-√x)/(√(a i)+√x)) = _
  rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero (p i).ne' g.ne') (p i).ne']
  unfold hell
  rw [show a i - x = (√(a i)-√x)*(√(a i)+√x) by
    rw [mul_comm _ (√_+√_),← sq_sub_sq,Real.sq_sqrt hi.le,Real.sq_sqrt q.le]]
  ring

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ}

private theorem hell_int {g : X → ℝ} (i : Integrable g μ) (j : Integrable f μ)
    (u : ∀ᵐ x ∂μ, 0 < g x) (v : ∀ᵐ x ∂μ, 0 < f x) :
    Integrable (fun x => hell (g x) (f x)) μ := by
  have m := (continuous_sqrt.comp_aestronglyMeasurable i.1).sub
    (continuous_sqrt.comp_aestronglyMeasurable j.1)
  refine (i.sub j).abs.mono' (by unfold hell; simp only [sq]; exact m.mul m) ?_
  filter_upwards [u,v] with x hx hy
  unfold hell
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hell_le hx.le hy.le

private theorem LawDiff.hell_limit (L : LawDiff μ T a f d)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ)
    (u : ∀ r, ∀ᵐ x ∂μ, 0 < a r x) (v : ∀ᵐ x ∂μ, 0 < f x) :
    Tendsto (fun r => (∫ x, hell (a r x) (f x) ∂μ)/T r) atTop (𝓝 0) := by
  let k := fun r x => hell (a r x) (f x)/T r
  let z := fun r x => |(a r x-f x)/T r-d x|
  let w := fun r x => min (k r x) |d x|
  have k₁ (r) : Integrable (k r) μ := (hell_int (i r) j (u r) v).div_const _
  have k₂ (r x) : 0 ≤ k r x := div_nonneg (sq_nonneg _) (p r).le
  have z₁ (r) : Integrable (z r) μ := ((((i r).sub j).div_const _).sub L.1).abs
  have w₁ (r) : Integrable (w r) μ := (k₁ r).inf L.1.abs
  have w₂ (r) : ∀ᵐ x ∂μ, ‖w r x‖ ≤ |d x| := ae_of_all _ fun x =>
    (Real.norm_of_nonneg (le_min (k₂ r x) (abs_nonneg _))).le.trans (min_le_right _ _)
  have w₃ : ∀ᵐ x ∂μ, Tendsto (fun r => w r x) atTop (𝓝 0) := by
    filter_upwards [L.2.1,v] with x l hx
    exact squeeze_zero (fun r => le_min (k₂ r x) (abs_nonneg _))
      (fun r => min_le_left _ _) (hell_point l p t hx)
  have y := tendsto_integral_of_dominated_convergence (fun x => |d x|)
    (fun r => (w₁ r).1) L.1.abs w₂ w₃
  rw [integral_zero] at y
  have l := y.add L.2.2
  rw [zero_add] at l
  refine squeeze_zero (fun r => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (p r).le)
    (fun r => ?_) l
  rw [← integral_div,← integral_add (w₁ r) (z₁ r)]
  refine integral_mono_ae (k₁ r) ((w₁ r).add (z₁ r)) ?_
  filter_upwards [u r,v] with x hx hy
  have q : k r x ≤ |(a r x-f x)/T r| := by
    rw [abs_div,abs_of_pos (p r)]
    exact div_le_div_of_nonneg_right (hell_le hx.le hy.le) (p r).le
  have q' := abs_sub_abs_le_abs_sub ((a r x-f x)/T r) (d x)
  change k r x ≤ min (k r x) |d x| + |(a r x-f x)/T r-d x|
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right (abs_nonneg _)) (by linarith only [q,q'])

private theorem LawDiff.uniform (L : LawDiff μ T a f d) (i : ∀ r, Integrable (a r) μ)
    (j : Integrable f μ) {U : ℕ → X → ℝ} {M : ℝ}
    (m : ∀ᶠ r in atTop, AEStronglyMeasurable (U r) μ ∧ ∀ᵐ x ∂μ, ‖U r x‖ ≤ M) :
    Tendsto (fun r => ((∫ x, U r x*a r x ∂μ)-(∫ x, U r x*f x ∂μ))/T r -
      (∫ x, U r x*d x ∂μ)) atTop (𝓝 0) := by
  have l := L.2.2.const_mul |M|
  rw [mul_zero] at l
  refine squeeze_zero_norm' ?_ l
  filter_upwards [m] with r hr
  obtain ⟨e,b⟩ := hr
  let g := fun x => (a r x-f x)/T r-d x
  have k : Integrable g μ := (((i r).sub j).div_const _).sub L.1
  have eq : ((∫ x, U r x*a r x ∂μ)-(∫ x, U r x*f x ∂μ))/T r -
      (∫ x, U r x*d x ∂μ) = (∫ x, U r x*g x ∂μ) := by
    unfold g
    have h' : Integrable (fun x => (U r x*a r x-U r x*f x)/T r) μ :=
      (((i r).bdd_mul e b).sub (j.bdd_mul e b)).div_const _
    simp only [mul_sub,← mul_div_assoc,integral_sub h' (L.1.bdd_mul e b),
      integral_div,integral_sub ((i r).bdd_mul e b) (j.bdd_mul e b)]
  rw [eq,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (k.bdd_mul e b).norm (k.abs.const_mul _) ?_)
  filter_upwards [b] with x hx
  rw [norm_mul,Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _)

private theorem hell_young {x y ε : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (p : 0 < ε) (u : ℝ) :
    |u| *|x-y| ≤ ε*(u^2*(x+y)) + 1/ε*hell x y := by
  rw [show |x-y| = |√x-√y| *(√x+√y) by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),← abs_mul,
      mul_comm _ (√_+√_),← sq_sub_sq,sq_sqrt a,sq_sqrt b]]
  have A := sq_nonneg (ε*|u| *√x-|√x-√y|)
  have B := sq_nonneg (ε*|u| *√y-|√x-√y|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_sqrt a,sq_abs] at A
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_sqrt b,sq_abs] at B
  apply le_of_mul_le_mul_left _ p
  rw [mul_add ε (ε*_ : ℝ),← mul_assoc ε (1/ε),mul_one_div_cancel p.ne']
  unfold hell
  nlinarith only [A,B,mul_nonneg (sq_nonneg (ε*u)) a,mul_nonneg (sq_nonneg (ε*u)) b]

private theorem hell_change {g u : X → ℝ} (i : Integrable g μ) (j : Integrable f μ)
    (q : ∀ᵐ x ∂μ, 0 < g x) (v : ∀ᵐ x ∂μ, 0 < f x)
    (x : Integrable (fun x => u x*g x) μ) (y : Integrable (fun x => u x*f x) μ)
    (z : Integrable (fun x => (u x)^2*(g x+f x)) μ) {ε : ℝ} (p : 0 < ε) :
    |(∫ x, u x*g x ∂μ)-(∫ x, u x*f x ∂μ)| ≤
      ε*(∫ x, (u x)^2*(g x+f x) ∂μ) + 1/ε*(∫ x, hell (g x) (f x) ∂μ) := by
  rw [← integral_sub x y,← integral_const_mul,← integral_const_mul,
    ← integral_add (z.const_mul _) ((hell_int i j q v).const_mul _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (x.sub y).abs ((z.const_mul _).add ((hell_int i j q v).const_mul _)) ?_)
  filter_upwards [q,v] with t a b
  simp only [← mul_sub,abs_mul]
  exact hell_young a.le b.le p _

private theorem LawDiff.uniform_sqrt (L : LawDiff μ T a f d)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ)
    (u : ∀ r, ∀ᵐ x ∂μ, 0 < a r x) (v : ∀ᵐ x ∂μ, 0 < f x)
    {F : ℕ → X → ℝ} {K : ℝ} (q : 0 < K)
    (h : ∀ᶠ r in atTop, Integrable (fun x => F r x * a r x) μ ∧
      Integrable (fun x => F r x * f x) μ ∧ Integrable (fun x => (F r x)^2*(a r x+f x)) μ ∧
      (∫ x, (F r x)^2*(a r x+f x) ∂μ) ≤ K) :
    Tendsto (fun r => ((∫ x, F r x*a r x ∂μ)-(∫ x, F r x*f x ∂μ))/√(T r)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  let c := ε/2/K
  have pc : 0 < c := by unfold c; positivity
  have l := (L.hell_limit p t i j u v).div_const c
  rw [zero_div] at l
  filter_upwards [l.eventually_lt_const (half_pos pe),h] with r hr k
  obtain ⟨x,y,z,b⟩ := k
  have pr := sqrt_pos.mpr (p r)
  have a := hell_change (i r) j (u r) v x y z (mul_pos pc pr)
  have e := a.trans (add_le_add (mul_le_mul_of_nonneg_left b (mul_pos pc pr).le) le_rfl)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pr,div_lt_iff₀ pr]
  refine e.trans_lt ?_
  have g : c*K = ε/2 := div_mul_cancel₀ _ q.ne'
  have t' := p r
  have d' := mul_lt_mul_of_pos_right hr pr
  rw [show c * √(T r) * K = ε/2*√(T r) by rw [mul_right_comm,g]]
  have e' : ∀ a : ℝ, 1/(c*√(T r))*a = a/T r/c*√(T r) := by
    intro a
    field_simp
    rw [sq_sqrt t'.le,mul_comm]
  rw [e']
  linarith only [d']

end

private theorem hell_large {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (h : 4*x < y) :
    x+y ≤ 5*hell x y := by
  have a : 2*√x ≤ √y := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt p,sq_sqrt q]
    linarith
  unfold hell
  nlinarith only [sq_sqrt p,sq_sqrt q,
    mul_nonneg (sub_nonneg.mpr a) (sqrt_nonneg x),
    mul_nonneg (sub_nonneg.mpr a) (sqrt_nonneg y)]

private def comparable (x y : ℝ) := x ≤ 4*y ∧ y ≤ 4*x

private theorem hell_bad {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (h : ¬comparable x y) :
    x+y ≤ 5*hell x y := by
  unfold comparable at h
  rcases not_and_or.mp h with b|b
  · rw [add_comm,hell,← neg_sub,neg_sq]
    exact hell_large q p (lt_of_not_ge b)
  exact hell_large p q (lt_of_not_ge b)

private theorem law_hell {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    let T := totalWeight ∘ E
    Tendsto (fun i => (∫ x, hell ((a i).val x) (m.val x))/T i) atTop (𝓝 0) ∧
    Tendsto (fun i => (∫ x, hell ((c i).val x) (w.val x))/T i) atTop (𝓝 0) ∧
    Tendsto (fun i => (∫ z, hell (prob (E i) (a i) (c i) z) (prob e m w z)
      ∂baseMeasure n)/T i) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,x,y,z⟩ := H
  have v (k : BareExponents n) (r s : Density n) : ∀ᵐ q ∂baseMeasure n, 0 < prob k r s q :=
    ae_of_all _ fun _ => div_pos (exp_pos _) (sharpConst_pos _)
  exact ⟨x.hell_limit g t (fun i => (a i).int) m.int (fun i => (a i).pos) m.pos,
    y.hell_limit g t (fun i => (c i).int) w.int (fun i => (c i).pos) w.pos,
    z.hell_limit g t (fun i => (prob_integral _ _ _).1) (prob_integral _ _ _).1
      (fun _ => v _ _ _) (v _ _ _)⟩

private theorem hell_bad_mass {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (i : Integrable a μ) (j : Integrable b μ)
    (p : ∀ᵐ x ∂μ, 0 < a x) (q : ∀ᵐ x ∂μ, 0 < b x)
    {s : Set X} (h : ∀ᵐ x ∂μ.restrict s, ¬comparable (a x) (b x)) :
    (∫ x in s, a x+b x ∂μ) ≤ 5*(∫ x, hell (a x) (b x) ∂μ) := by
  have k := hell_int i j p q
  have u := integral_mono_ae ((i.add j).integrableOn (s := s))
    ((k.const_mul 5).integrableOn (s := s)) (by
      filter_upwards [ae_restrict_of_ae p,ae_restrict_of_ae q,h] with x px qx hx
      exact hell_bad px.le qx.le hx)
  rw [integral_const_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral k (ae_of_all _ fun _ => sq_nonneg _)) (by norm_num))

private def TestFamily {X : Type} [MeasurableSpace X] (μ : Measure X) (u : ℕ → X → ℝ) :=
  ∃ M : ℝ, ∀ᶠ r in atTop, AEStronglyMeasurable (u r) μ ∧ ∀ᵐ x ∂μ, ‖u r x‖ ≤ M

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ} {U V : ℕ → X → ℝ}

private theorem TestFamily.event (h : TestFamily μ U) :
    ∀ᶠ i in atTop, BTest μ (U i) := by
  obtain ⟨M,q⟩ := h
  exact q.mono fun _ u => ⟨u.1,M,u.2⟩

private theorem TestFamily.weight (h : TestFamily μ U) (t : Tendsto T atTop (𝓝 0))
    (i : Integrable f μ) : Tendsto (fun r => (∫ x, U r x * f x ∂μ)*T r) atTop (𝓝 0) := by
  obtain ⟨M,b⟩ := h
  have l := t.norm.const_mul (M*∫ x, ‖f x‖ ∂μ)
  rw [norm_zero,mul_zero] at l
  refine squeeze_zero_norm' ?_ l
  filter_upwards [b] with r hr
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (i.bdd_mul hr.1 hr.2).norm (i.norm.const_mul M) ?_)
  filter_upwards [hr.2] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem LawDiff.bounded_difference (L : LawDiff μ T a f d)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ) (u : TestFamily μ U) :
    Tendsto (fun r => (∫ x, U r x*a r x ∂μ)-(∫ x, U r x*f x ∂μ)) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := u
  have l := ((L.uniform i j m).mul t).add (TestFamily.weight ⟨M,m⟩ t L.1)
  rw [zero_mul,zero_add] at l
  exact l.congr fun r => by rw [sub_mul,sub_add_cancel,div_mul_cancel₀ _ (p r).ne']

private theorem LawDiff.varying (L : LawDiff μ T a f d)
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ)
    {W : ℕ → X → ℝ} (u : TestFamily μ U) (v : TestFamily μ V)
    (w : Tendsto (fun r => (∫ x, V r x*f x ∂μ)-(∫ x, W r x*f x ∂μ)) atTop (𝓝 0)) :
    Tendsto (fun r =>
      ((∫ x, (U r x+T r*V r x)*a r x ∂μ)-(∫ x, U r x*f x ∂μ))/T r -
        ((∫ x, U r x*d x ∂μ)+(∫ x, W r x*f x ∂μ))) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := u
  have l := ((L.uniform i j m).add (L.bounded_difference p t i j v)).add w
  rw [zero_add,zero_add] at l
  refine l.congr' ?_
  filter_upwards [m,v.event] with r hr vr
  have h₁ := (i r).bdd_mul hr.1 hr.2
  have h₂ := (vr.int_mul (i r)).const_mul (T r)
  simp only [add_mul,mul_assoc,integral_add h₁ h₂,integral_const_mul]
  have h := p r
  field_simp
  ring

private abbrev Triple := ℝ × ℝ × ℝ

private def CompactTests (μ : Measure X) (U : ℕ → X → Triple) :=
  ∃ S : Set Triple, IsCompact S ∧ ∀ᶠ i in atTop, Measurable (U i) ∧ ∀ᵐ x ∂μ, U i x ∈ S

private theorem CompactTests.apply {U : ℕ → X → Triple} (h : CompactTests μ U)
    {F : Triple → ℝ} (k : Continuous F) :
    TestFamily μ (fun i x => F (U i x)) := by
  obtain ⟨S,c,w⟩ := h
  obtain ⟨M,v⟩ := c.exists_bound_of_continuousOn k.continuousOn
  refine ⟨M,?_⟩
  filter_upwards [w] with i hi
  exact ⟨(k.measurable.comp hi.1).aestronglyMeasurable,hi.2.mono fun x hx => v _ hx⟩

private theorem CompactTests.parameters {U : ℕ → X → Triple} (h : CompactTests μ U)
    {F : Triple × Triple → ℝ} (k : Continuous F) {r : ℕ → Triple} {s : Triple}
    (l : Tendsto r atTop (𝓝 s)) (j : Integrable f μ) :
    TestFamily μ (fun i x => F (r i,U i x)) ∧
    Tendsto (fun i => (∫ x, F (r i,U i x)*f x ∂μ)-(∫ x, F (s,U i x)*f x ∂μ))
      atTop (𝓝 0) := by
  obtain ⟨S,c,w⟩ := h
  have d := (isCompact_closedBall s 1).prod c
  have m : ∀ᶠ i in atTop, r i ∈ Metric.closedBall s 1 :=
    l.eventually (Metric.closedBall_mem_nhds s zero_lt_one)
  have y := Metric.mem_closedBall_self (x := s) zero_le_one
  obtain ⟨M,v⟩ := d.exists_bound_of_continuousOn k.continuousOn
  have e : ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall s 1,
      AEStronglyMeasurable (fun x => F (z,U i x)) μ ∧ ∀ᵐ x ∂μ, ‖F (z,U i x)‖ ≤ M := by
    filter_upwards [w] with i hi
    intro z hz
    exact ⟨(k.measurable.comp (measurable_const.prodMk hi.1)).aestronglyMeasurable,
      hi.2.mono fun x hx => v _ ⟨hz,hx⟩⟩
  refine ⟨⟨M,(m.and e).mono fun i hi => hi.2 _ hi.1⟩,?_⟩
  have q := d.uniformContinuousOn_of_continuous k.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε p
  have t : Tendsto (fun b : ℝ => b*(∫ x, ‖f x‖ ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (∫ x, ‖f x‖ ∂μ)
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,pb,vb⟩ := (pos.and (t.eventually_lt_const p)).exists
  obtain ⟨δ,pδ,bδ⟩ := Metric.uniformContinuousOn_iff.mp q b pb
  filter_upwards [w,m,e,Metric.tendsto_nhds.mp l δ pδ] with i hi mi ei li
  obtain ⟨a₁,a₂⟩ := ei _ mi
  obtain ⟨b₁,b₂⟩ := ei _ y
  rw [dist_zero_right,← integral_sub (j.bdd_mul a₁ a₂) (j.bdd_mul b₁ b₂)]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) vb
  rw [← integral_const_mul]
  refine integral_mono_ae ((j.bdd_mul a₁ a₂).sub (j.bdd_mul b₁ b₂)).norm
    (j.norm.const_mul _) ?_
  filter_upwards [hi.2] with x hx
  have z := bδ (r i,U i x) ⟨mi,hx⟩ (s,U i x) ⟨y,hx⟩
    (by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]; exact li)
  rw [dist_eq_norm] at z
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right z.le (norm_nonneg _)

end

private def finiteChange (p q : ℝ) (z : Triple × Triple) :=
  let t := z.1.1
  let r := z.1.2.1
  let s := z.1.2.2
  let h := z.2.1
  let x := z.2.2.1
  let y := z.2.2.2
  scaledChange p q r s z.2 - t*exp (h*(p*x+q*y))*expQuadratic (t*h) (r*x+s*y)

private theorem finiteChange_cont (p q : ℝ) : Continuous (finiteChange p q) := by
  have := expTail_cont
  unfold finiteChange scaledChange expQuadratic
  fun_prop

private theorem finiteChange_zero (p q r s : ℝ) (z : Triple) :
    finiteChange p q ((0,r,s),z) = scaledChange p q r s z := by simp [finiteChange]

set_option maxHeartbeats 1600000 in
private theorem finite_exp (p q r s t h x y : ℝ) :
    tiltDefect (p+t*r) (q+t*s) (h*x) (h*y) =
    tiltDefect p q (h*x) (h*y) + t * (tiltChange p q r s (h*x) (h*y) -
      h^2 * (t*exp (h*(p*x+q*y))*expQuadratic (t*h) (r*x+s*y))) := by
  have a : (p+t*r)*(h*x)+(q+t*s)*(h*y) = h*(p*x+q*y)+t*h*(r*x+s*y) := by ring
  unfold tiltDefect tiltChange
  rw [a,exp_add,exp_scale (t*h) (r*x+s*y),show p*(h*x)+q*(h*y) = h*(p*x+q*y) by ring]
  ring

private theorem finite_tilt (p q r s t : ℝ) (z : Triple) (k : z.1 ≠ 0) :
    scaledTilt (p+t*r) (q+t*s) z =
      scaledTilt p q z + t * finiteChange p q ((t,r,s),z) := by
  obtain ⟨h,x,y⟩ := z
  change h ≠ 0 at k
  have eq (p q : ℝ) := scaled_nonzero p q r s h (h*x) (h*y) k
  simp only [mul_div_cancel_left₀ _ k] at eq
  rw [(eq _ _).1,(eq p q).1,finite_exp]
  unfold finiteChange
  simp only [(eq p q).2]
  field_simp

private theorem tilt_uniform {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ} (L : LawDiff μ T a f d)
    (w : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ)
    {U : ℕ → X → Triple} (u : CompactTests μ U) (k : ∀ r x, (U r x).1 ≠ 0)
    {p q : ℕ → ℝ} {P Q R S : ℝ} (p' : DiffSeq T p P R) (q' : DiffSeq T q Q S) :
    Tendsto (fun r =>
      ((∫ x, scaledTilt (p r) (q r) (U r x)*a r x ∂μ) -
       (∫ x, scaledTilt P Q (U r x)*f x ∂μ))/T r -
       ((∫ x, scaledTilt P Q (U r x)*d x ∂μ) +
       (∫ x, scaledChange P Q R S (U r x)*f x ∂μ))) atTop (𝓝 0) := by
  let A := fun r => (p r-P)/T r
  let B := fun r => (q r-Q)/T r
  have l : Tendsto (fun r => (T r,A r,B r)) atTop (𝓝 (0,R,S)) :=
    t.prodMk_nhds (Tendsto.prodMk_nhds p' q')
  obtain ⟨x,y⟩ := u.parameters (finiteChange_cont P Q) l j
  simp_rw [finiteChange_zero] at y
  have a' (r) : P+T r*A r = p r := by unfold A; rw [mul_div_cancel₀ _ (w r).ne',add_sub_cancel]
  have b' (r) : Q+T r*B r = q r := by unfold B; rw [mul_div_cancel₀ _ (w r).ne',add_sub_cancel]
  have eq (r) (x : X) : scaledTilt (p r) (q r) (U r x) =
      scaledTilt P Q (U r x) + T r * finiteChange P Q ((T r,A r,B r),U r x) := by
    simpa only [a',b'] using finite_tilt P Q (A r) (B r) (T r) (U r x) (k r x)
  simp_rw [eq]
  exact L.varying w t i j (u.apply (cont_scaled P Q R S).1) x y

private def shiftEnergy (e : BareExponents n) (a c : Density n) (U V : Space n → ℝ) :=
  ∫ z, tiltDefect (1/e.p) (1/e.q) (U z.1) (V z.2) * prob e a c z ∂baseMeasure n

private theorem scaled_energy (e : BareExponents n) (a c : Density n)
    (U V : Space n → ℝ) (r : ℝ) (p : 0 < r) :
    (∫ z, scaledTilt (1/e.p) (1/e.q) (r,U z.1/r,V z.2/r) * prob e a c z ∂baseMeasure n) =
      shiftEnergy e a c U V / r^2 := by
  simp only [fun x y => (scaled_nonzero (1/e.p) (1/e.q) 0 0 r x y p.ne').1,
    div_mul_eq_mul_div,integral_div,shiftEnergy]

private theorem scaled_uniform (C : Center e m w) (o : IsUnweightedSymmetric e) :
    ∃ K > 0, ∀ v : Space n, ‖v‖ = 1 → ∀ h > 0, Continuous (scaledLog m v h) ∧
      ∀ᵐ x, |scaledLog m v h x| ≤ K := by
  have a := lt_min zero_lt_one e.hα_pos
  obtain ⟨u,K,hu,p,d⟩ := radial_score C o (half_pos a)
    ((half_lt_self a).le.trans (min_le_left _ _))
    ((half_lt_self a).trans_le (min_le_right _ _))
  refine ⟨K,p,fun v hv h ph => ?_⟩
  obtain ⟨j,k,_⟩ := moving_test C hu p d hv h
  refine ⟨j.div_const _,?_⟩
  filter_upwards [k] with x hx
  rw [scaledLog,abs_div,div_le_iff₀ (abs_pos.mpr ph.ne')]
  exact hx

private theorem compact_log (C : Center e m w) (o : IsUnweightedSymmetric e)
    {V : ℕ → Space n} (w' : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (t : Tendsto r atTop (𝓝 0)) :
    CompactTests (baseMeasure n) (fun i => logPoint m w (V i) (r i)) := by
  obtain ⟨A,_,k⟩ := scaled_uniform C o
  obtain ⟨B,_,l⟩ := scaled_uniform (swap_center C) ⟨o.2,o.1⟩
  refine ⟨_,(isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -B) (b := B))),?_⟩
  filter_upwards [t.eventually_lt_const zero_lt_one] with i hi
  obtain ⟨x,u⟩ := k _ (w' i) _ (p i)
  obtain ⟨y,v⟩ := l _ (w' i) _ (p i)
  refine ⟨(continuous_const.prodMk ((x.comp continuous_fst).prodMk
    (y.comp continuous_snd))).measurable,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae u,
    Measure.quasiMeasurePreserving_snd.ae v] with z hz yz
  exact ⟨⟨(p i).le,hi.le⟩,abs_le.mp hz,abs_le.mp yz⟩

private def referenceEnergy (e : BareExponents n) (a c m w : Density n) (v : Space n) (r : ℝ) :=
  shiftEnergy e a c (movingLog m v r) (movingLog w v r)

set_option maxHeartbeats 1400000 in
private theorem scaled_reference {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {r : ℝ} (p : 0 < r) :
    let U := logPoint m w v r
    let J := prob e m w
    let D := lawVelocity e m w d f b
    (∫ x, scaledTilt (1/e.p) (1/e.q) (U x)*J x ∂baseMeasure n) = 0 ∧
    (∫ x, scaledTilt (1/e.p) (1/e.q) (U x)*D x ∂baseMeasure n) +
      (∫ x, scaledChange (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) (U x)*J x ∂baseMeasure n) =
      (b*pin m.val v r+(1-b)*pin w.val v r)/r^2 := by
  intro U J D
  obtain ⟨y,z⟩ := moving_identity o H h g t l hv r
  obtain ⟨A,B⟩ := cont_scaled (1/e.p) (1/e.q) (-b/n) (-(1-b)/n)
  constructor
  · unfold U J logPoint scaledLog
    rw [scaled_energy _ _ _ _ _ _ p]
    exact (congrArg (· / r^2) y.2).trans (zero_div _)
  rw [← z.2,← integral_div,← integral_add (compact_integrable H.1 o hv A H.2.2.2.2.2.2.1 p)
      (compact_integrable H.1 o hv B (prob_integral e m w).1 p)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    obtain ⟨i,j⟩ := scaled_nonzero (1/e.p) (1/e.q) (-b/n) (-(1-b)/n) r
      (movingLog m v r x.1) (movingLog w v r x.2) p.ne'
    simp only [logPoint,scaledLog,i,j]
    unfold tiltPair
    ring

set_option maxHeartbeats 1200000 in
private theorem simultaneous_variation {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1)
    {r : ℕ → ℝ} (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => referenceEnergy (E i) (a i) (c i) m w (V i) (r i) /
      (totalWeight (E i) * r i^2)) atTop (𝓝 ((b*Ivalue m v+(1-b)*Ivalue w v)/2)) := by
  obtain ⟨_,_,A,B⟩ := split_diff h g l
  have q := tilt_uniform H.2.2.2.2.2.2 g t (fun i => (prob_integral _ _ _).1)
    (prob_integral _ _ _).1 (compact_log H.1 o k p z) (fun i _ => (p i).ne') A B
  have y : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨z,Eventually.of_forall p⟩
  have x := (one_asymptotic H.1 o hv).2.2.2.comp y
  have j := (one_asymptotic (swap_center H.1) ⟨o.2,o.1⟩ hv).2.2.2.comp y
  have w' := q.add ((x.const_mul b).add (j.const_mul (1-b)))
  rw [zero_add,show b*(Ivalue m v/2)+(1-b)*(Ivalue w v/2) =
    (b*Ivalue m v+(1-b)*Ivalue w v)/2 by ring] at w'
  refine w'.congr fun i => ?_
  have Y := scaled_reference o H h g t l (k i) (p i)
  have Z : ‖V i‖ = ‖v‖ := (k i).trans hv.symm
  rw [Y.1,Y.2,rotate_pin H.1 Z,rotate_pin (swap_center H.1) Z]
  simp only [Function.comp_apply,logPoint,scaledLog,referenceEnergy]
  rw [scaled_energy _ _ _ _ _ _ (p i)]
  ring

private theorem simultaneous_cost (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1)
    {r : ℕ → ℝ} (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => (transAt m.val (V i) (r i) 1+transAt w.val (V i) (r i) 1)/r i^2)
      atTop (𝓝 (Nvalue m v+Nvalue w v)) := by
  have y : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨z,Eventually.of_forall p⟩
  have x := (one_asymptotic C o hv).2.2.1.comp y
  have j := (one_asymptotic (swap_center C) ⟨o.2,o.1⟩ hv).2.2.1.comp y
  refine (x.add j).congr fun i => ?_
  have Z : ‖V i‖ = ‖v‖ := (k i).trans hv.symm
  rw [rotate_at C Z,rotate_at (swap_center C) Z,add_div]
  rfl

private theorem simultaneous_ratio {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1)
    {r : ℕ → ℝ} (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => referenceEnergy (E i) (a i) (c i) m w (V i) (r i) /
      (totalWeight (E i)*(transAt m.val (V i) (r i) 1+transAt w.val (V i) (r i) 1))) atTop
      (𝓝 ((b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)))) := by
  have q := simultaneous_variation o H h g t l hv k p z
  have u := simultaneous_cost H.1 o hv k p z
  have x := add_pos (one_asymptotic H.1 o hv).1
    (one_asymptotic (swap_center H.1) ⟨o.2,o.1⟩ hv).1
  rw [div_mul_eq_div_div _ 2 (Nvalue m v+Nvalue w v)]
  refine (q.div u x.ne').congr fun i => ?_
  simp only [Pi.div_apply,div_mul_eq_div_div,div_div_div_cancel_right₀ (pow_ne_zero 2 (p i).ne')]

local notation "𝑬[" n "," e "," a "," c "," m "," w "," v "," r "]" =>
  (let U := fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
      log (f (x + -(r • v))) - log (f x)
   let p := 1/BareExponents.p e
   let q := 1/BareExponents.q e
   ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    (p*(exp (U m z.1)-1)+q*(exp (U w z.2)-1)-(exp (p*U m z.1 + q*U w z.2)-1)) *
      𝑱[n,e,a,c] z ∂volume.prod volume)

local notation "𝒁[" m "," v "," r "]" => (∫ x, (√(m (x-r • v)) - √(m x))^2)

private theorem trans_one (m : Density n) (v : Space n) (r : ℝ) :
    𝒁[m.val,v,r] = transAt m.val v r 1 := by
  simp [transAt,dilation]

set_option maxHeartbeats 2300000 in
/-- An expansion uniform down to arbitrarily small moving shifts.
Here the integrand is the deficit with its two linear mass corrections
at the weighted optimizer. The test uses the log ratios of translates
of the fixed base densities. Both their length and direction can vary. -/
theorem bare_theorem_5_joint_shift_limit {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    let T := fun i => (E i).β+(E i).γ
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
    (∀ i, IsBareExtremal (E i) (fun x => a i x ^ (1/(E i).p))
      (fun x => c i x ^ (1/(E i).q)) ∧ (∫ x in Metric.closedBall 0 1, a i x) = 1/2) ∧
    Tendsto (fun i => (∫ x, (√(a i x)-√(m x))^2)/T i) atTop (𝓝 0) ∧
    Tendsto (fun i => (∫ x, (√(c i x)-√(w x))^2)/T i) atTop (𝓝 0) ∧
    Tendsto (fun i => (∫ z, (√(𝑱[n,E i,a i,c i] z)-√(𝑱[n,e,m,w] z))^2
      ∂volume.prod volume)/T i) atTop (𝓝 0) ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ∀ V : ℕ → EuclideanSpace ℝ (Fin n), (∀ i, ‖V i‖ = 1) →
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      let N := 𝑵[n,m,v] + 𝑵[n,w,v]
      let I := b*𝑰[n,m,v]+(1-b)*𝑰[n,w,v]
      let W := fun i => 𝒁[m,V i,r i]+𝒁[w,V i,r i]
      let J := fun i => 𝑬[n,E i,a i,c i,m,w,V i,r i]
      0 < N ∧ Tendsto (fun i => W i/r i^2) atTop (𝓝 N) ∧
      Tendsto (fun i => J i/(T i*r i^2)) atTop (𝓝 (I/2)) ∧
      Tendsto (fun i => J i/(T i*W i)) atTop (𝓝 (I/(2*N))) := by
  obtain ⟨m,w,a,c,d,f,H⟩ := laws_exist (E := E) o h g t l
  have C := H.1
  have r := H.2.2.1
  have j := H.2.2.2.1
  obtain ⟨x,y,z⟩ := law_hell H g t
  refine ⟨m.val,w.val,fun i => (a i).val,fun i => (c i).val,?_⟩
  simp only [BareBridge.sharpSWConstant_eq_global_sharp,trans_one]
  refine ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (Center.opt C)),Center.cm C,Center.cw C,Center.pm C,Center.pw C,
    fun i => ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (j i)),(r i).2.2⟩,x,y,z,?_⟩
  intro v hv V k R p q
  exact ⟨add_pos (one_asymptotic C o hv).1 (one_asymptotic (swap_center C) ⟨o.2,o.1⟩ hv).1,
    simultaneous_cost C o hv k p q,simultaneous_variation o H h g t l hv k p q,
    simultaneous_ratio o H h g t l hv k p q⟩

private theorem exp_log_family (C : Center e m w) (o : IsUnweightedSymmetric e)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) (a : ℝ) :
    TestFamily volume (fun i x => (exp (a * movingLog m (V i) (r i) x)-1)/r i) := by
  obtain ⟨K,y,u⟩ := scaled_uniform C o
  have b := z.abs.const_mul (|a| * K)
  rw [abs_zero,mul_zero] at b
  refine ⟨2*(|a| * K),?_⟩
  filter_upwards [b.eventually_lt_const zero_lt_one] with i hi
  obtain ⟨_,w⟩ := u _ (k i) _ (p i)
  have g : Continuous (movingLog m (V i) (r i)) := by
    obtain ⟨_,_,g⟩ := moving_bdd C o (k i)
    exact (g _).1
  refine ⟨((((continuous_const.mul g).rexp).sub continuous_const).div_const _).aestronglyMeasurable,?_⟩
  filter_upwards [w] with x hx
  rw [scaledLog,abs_div,div_le_iff₀ (abs_pos.mpr (p i).ne')] at hx
  have q := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  rw [← mul_assoc,← abs_mul] at q
  rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (p i).ne'),mul_assoc 2]
  exact (Real.abs_exp_sub_one_le (q.trans hi.le)).trans
    (mul_le_mul_of_nonneg_left q (by norm_num))

private theorem shift_mass (C : Center e m w) (v : Space n) (r : ℝ) :
    (∫ x, exp (movingLog m v r x) * m.val x) = 1 := by
  have h := slot_exp_mass (Center.pm C) (M := shifted m (-(r • v)))
    (fun x => Center.pm C (x+_))
  exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans h.2

private theorem shift_mass_error (C : Center e m w) (o : IsUnweightedSymmetric e)
    {T : ℕ → ℝ} {a : ℕ → Density n} {d : Space n → ℝ}
    (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1)
    {r : ℕ → ℝ} (q : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => ((∫ x, exp (movingLog m (V i) (r i) x)*(a i).val x)-1)
      /r i/√(T i)) atTop (𝓝 0) := by
  have b := exp_log_family C o k q z 1
  simp only [one_mul] at b
  obtain ⟨M,h⟩ := b
  let U := fun i x => (exp (movingLog m (V i) (r i) x)-1)/r i
  have h' : ∀ᶠ i in atTop, Integrable (fun x => U i x*(a i).val x) ∧
      Integrable (fun x => U i x*m.val x) ∧
      Integrable (fun x => U i x^2*((a i).val x + m.val x)) ∧
      (∫ x, U i x^2*((a i).val x + m.val x)) ≤ 2*M^2+1 := by
    filter_upwards [h] with i hi
    have i' : Integrable (fun x => (a i).val x + m.val x) := (a i).int.add m.int
    have m' : AEStronglyMeasurable (fun x => U i x^2) volume := by
      simp only [sq]
      exact hi.1.mul hi.1
    have b' : ∀ᵐ x, ‖U i x^2‖ ≤ M^2 := hi.2.mono fun x hx => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    have I := i'.bdd_mul m' b'
    refine ⟨(a i).int.bdd_mul hi.1 hi.2,m.int.bdd_mul hi.1 hi.2,I,?_⟩
    refine (integral_mono_ae I (i'.const_mul (M^2)) ?_).trans ?_
    · filter_upwards [b',(a i).pos,m.pos] with x hx ax mx
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (add_pos ax mx).le
    · rw [integral_const_mul,integral_add (a i).int m.int,(a i).mass,m.mass]
      linarith
  have j := L.uniform_sqrt p t (fun i => (a i).int) m.int (fun i => (a i).pos) m.pos
    (by positivity : 0 < 2*M^2+1) h'
  refine j.congr fun i => ?_
  obtain ⟨_,_,y⟩ := moving_bdd C o (k i)
  have B := (y (r i)).2.2
  simp only [U,div_mul_eq_mul_div,integral_div,sub_mul,one_mul,
    integral_sub (B.int_mul (a i).int) (a i).int,integral_sub (B.int_mul m.int) m.int,
    (a i).mass,m.mass,shift_mass C,sub_self,zero_div,sub_zero]

/-! ## Uniform integrability of the mixed variation

Write the two competitors in relative Mazur coordinates. Their
powers have exponents in (0,2) with sum bounded away from two.
A pointwise estimate below is designed for integration against
the optimal joint probability. The first two powers are controlled
by the marginals, the product by the sharp two-slot inequality.
-/

private def powerMod (p x : ℝ) := if x ≤ 1 then x else x^p

private theorem powerMod_nonneg (a : ℝ) {x : ℝ} (p : 0 ≤ x) :
    0 ≤ powerMod a x := by
  unfold powerMod
  split
  · exact p
  exact Real.rpow_nonneg p _

private theorem bounded_power_diff {a u : ℝ} (p : 0 < a) (q : a ≤ 2) (i : 0 ≤ u) :
    |u^a-1| ≤ |u-1| * (u+1) := by
  have e : |u^2-1| = |u-1| * (u+1) := by
    rw [show u^2-1 = (u-1)*(u+1) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u+1)]
  rw [← e]
  rcases le_total u 1 with h|h
  · have b := rpow_le_rpow_of_exponent_ge' i h p.le q
    rw [rpow_two] at b
    have y := rpow_le_one i h p.le
    rw [abs_of_nonpos (sub_nonpos.mpr y),abs_of_nonpos (sub_nonpos.mpr (b.trans y))]
    linarith
  have b := rpow_le_rpow_of_exponent_le h q
  rw [rpow_two] at b
  exact (abs_of_nonneg (sub_nonneg.mpr (one_le_rpow h p.le))).le.trans
    ((sub_le_sub b le_rfl).trans (le_abs_self _))

private theorem power_difference {a x A : ℝ} (p : 0 < a) (q : a ≤ 2)
    (u : 0 ≤ x) (b : A ∈ Icc (1/2 : ℝ) 2) :
    |x^a-A^a| ≤ 56 * powerMod a |x-A| := by
  have i : 0 < A := lt_of_lt_of_le (by norm_num) b.1
  have j := Real.rpow_pos_of_pos i a
  have k : A^a ≤ 4 := by
    have y := (Real.rpow_le_rpow i.le b.2 p.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) q)
    rwa [rpow_two,show (2:ℝ)^2 = 4 by norm_num] at y
  unfold powerMod
  split_ifs with h
  · have v : x/A ≤ 6 := (div_le_iff₀ i).mpr (by linarith [(abs_le.mp h).2,b.1])
    have w := bounded_power_diff p q (div_nonneg u i.le)
    rw [Real.div_rpow u i.le,div_sub_one j.ne',div_sub_one i.ne',abs_div,abs_div,
      abs_of_pos j,abs_of_pos i,div_le_iff₀ j] at w
    refine w.trans ?_
    have s : |x-A|/A ≤ 2*|x-A| :=
      (div_le_iff₀ i).mpr (by nlinarith only [mul_le_mul_of_nonneg_left b.1 (abs_nonneg (x-A))])
    calc
      _ ≤ 2*|x-A| * 7 * 4 := by
        have g := div_nonneg u i.le
        gcongr
        linarith
      _ = _ := by ring
  · have y : 1 ≤ |x-A| := (not_le.mp h).le
    have r := abs_nonneg (x-A)
    have t : x ≤ 3*|x-A| := by linarith only [le_abs_self (x-A),b.2,y]
    have s := Real.rpow_le_rpow u t p.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) r] at s
    have v := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) q
    rw [Real.rpow_two] at v
    exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg u a,one_le_rpow y p.le],
      by linarith [mul_le_mul_of_nonneg_right v (Real.rpow_nonneg r a),one_le_rpow y p.le]⟩

private theorem linear_product {ε η M : ℝ} (p : 0 < ε) (q : ε ≤ 1)
    (a : 0 < η) (j : 1 ≤ M) (k : 1/ε^2 ≤ M^η)
    {r s x y : ℝ} (b : 0 < r) (c : 0 < s) (d : 2+η ≤ r+s)
    (u : 0 ≤ x) (v : 0 ≤ y) :
    x*y ≤ ε*(x^2+y^2+x^r*y^s) + (M/ε)^2 := by
  have g := mul_nonneg (rpow_nonneg u r) (rpow_nonneg v s)
  by_cases h : y ≤ ε*x
  · nlinarith only [mul_le_mul_of_nonneg_left h u,mul_nonneg p.le (sq_nonneg y),
      mul_nonneg p.le g,sq_nonneg (M/ε)]
  by_cases l : x ≤ ε*y
  · nlinarith only [mul_le_mul_of_nonneg_left l v,mul_nonneg p.le (sq_nonneg x),
      mul_nonneg p.le g,sq_nonneg (M/ε)]
  let z := min x y
  have zx := min_le_left x y
  have zy := min_le_right x y
  have xu : x ≤ z/ε := (le_div_iff₀ p).mpr (le_min
    (mul_le_of_le_one_right u q) (by rw [mul_comm]; exact le_of_not_ge h))
  have yu : y ≤ z/ε := (le_div_iff₀ p).mpr (le_min
    (by rw [mul_comm]; exact le_of_not_ge l) (mul_le_of_le_one_right v q))
  have xy : x*y ≤ z^2/ε := by
    rcases le_total x y with e|e
    · rw [show z = x from min_eq_left e] at yu ⊢
      exact (mul_le_mul_of_nonneg_left yu u).trans_eq (by ring)
    · rw [show z = y from min_eq_right e] at xu ⊢
      exact (mul_le_mul_of_nonneg_right xu v).trans_eq (by ring)
  rcases le_total z M with r'|r'
  · have h₁ := div_le_div_of_nonneg_right r' p.le
    have h₂ := mul_le_mul (xu.trans h₁) (yu.trans h₁) v (u.trans (xu.trans h₁))
    rw [sq (M/ε)]
    exact h₂.trans (le_add_of_nonneg_left
      (mul_nonneg p.le (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) g)))
  have zm := j.trans r'
  have zp := zero_lt_one.trans_le zm
  have m := k.trans (Real.rpow_le_rpow (zero_le_one.trans j) r' a.le)
  have f : z^2*z^η ≤ x^r*y^s := by
    rw [← rpow_two,← Real.rpow_add zp]
    exact (rpow_le_rpow_of_exponent_le zm d).trans (by
      rw [rpow_add zp]
      exact mul_le_mul (rpow_le_rpow zp.le zx b.le) (rpow_le_rpow zp.le zy c.le)
        (rpow_nonneg zp.le _) (rpow_nonneg u _))
  have w := (mul_le_mul_of_nonneg_left m (sq_nonneg z)).trans f
  have a' : z^2/ε ≤ ε*(x^r*y^s) :=
    (show z^2/ε = ε*(z^2*(1/ε^2)) by field_simp).le.trans (mul_le_mul_of_nonneg_left w p.le)
  exact (xy.trans a').trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) p.le).trans
      (le_add_of_nonneg_right (sq_nonneg _)))

private theorem large_modulus {r s X Y ε : ℝ} (p : 0 < ε) (q : ε ≤ 1)
    (b : r ≤ 2) (c : s ≤ 2) (i : 1 < X) (j : 0 ≤ Y) :
    powerMod r X * powerMod s Y ≤ ε*X^2 + (X^r*Y^s)/ε := by
  have x := zero_lt_one.trans i
  have v := rpow_nonneg j s
  have m := rpow_nonneg x.le r
  rw [powerMod,ite_eq_right (not_le.mpr i),powerMod]
  split_ifs with h
  · rcases le_total Y ε with d|d
    · have k := rpow_le_rpow_of_exponent_le i.le b
      rw [rpow_two] at k
      exact (mul_le_mul k d j (sq_nonneg _)).trans
        ((mul_comm _ _).le.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg m v) p.le)))
    have k := rpow_le_rpow_of_exponent_ge (p.trans_le d) h c
    rw [rpow_two] at k
    have g : Y ≤ Y^s/ε := (le_div_iff₀ p).mpr
      ((mul_le_mul_of_nonneg_left d j).trans ((sq Y).symm.le.trans k))
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left g m).trans (le_add_of_nonneg_left
      (mul_nonneg p.le (sq_nonneg _)))
  exact (le_div_self (mul_nonneg m v) p q).trans
    (le_add_of_nonneg_left (mul_nonneg p.le (sq_nonneg _)))

private def control (r s x y : ℝ) := x^2+y^2+x^r*y^s

private theorem tiny_product {ε η d : ℝ} (p : 0 < ε) (q : ε ≤ 1) (_hη : 0 < η)
    (u : 0 < d) (v : d ≤ 1) (t : d^η ≤ ε^2)
    {a b x y : ℝ} (i : a ≤ 2) (j : b ≤ 2) (s : 2+η ≤ a+b)
    (h : 1 < d*x) (r : 0 ≤ x) (k : 0 ≤ y) :
    powerMod a (d*x) * powerMod b (d*y) ≤ d^2*(ε*control a b x y) := by
  have z := large_modulus p q i j h (mul_nonneg u.le k)
  have l := rpow_le_rpow_of_exponent_ge u v s
  rw [rpow_add u 2 η,rpow_two] at l
  have L := l.trans (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  have K : (d*x)^a*(d*y)^b/ε ≤ d^2*ε*(x^a*y^b) := by
    rw [Real.mul_rpow u.le r,Real.mul_rpow u.le k,div_le_iff₀ p]
    have w := mul_le_mul_of_nonneg_right L (mul_nonneg (rpow_nonneg r a) (rpow_nonneg k b))
    rw [rpow_add u] at w
    linarith only [w]
  refine z.trans ((add_le_add le_rfl K).trans ?_)
  unfold control
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg d) p.le) (sq_nonneg y)]

set_option maxHeartbeats 950000 in
private theorem uniform_modulus {ε η M d : ℝ} (p : 0 < ε) (q : ε ≤ 1)
    (hη : 0 < η) (w : 1 ≤ M) (l : 1/ε^2 ≤ M^η)
    (u : 0 < d) (v : d ≤ 1) (t : d^η ≤ ε^2)
    {a b x y : ℝ} (px : 0 < a) (py : 0 < b) (i : a ≤ 2) (j : b ≤ 2) (s : 2+η ≤ a+b)
    (r : 0 ≤ x) (k : 0 ≤ y) :
    powerMod a (d*x) * powerMod b (d*y) ≤ d^2*(ε*control a b x y + (M/ε)^2) := by
  rcases lt_or_ge 1 (d*x) with e|e
  · exact (tiny_product p q hη u v t i j s e r k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  rcases lt_or_ge 1 (d*y) with f|f
  · have s' : 2+η ≤ b+a := s.trans_eq (add_comm _ _)
    rw [mul_comm (powerMod _ _),show control a b x y = control b a y x by unfold control; ring]
    exact (tiny_product p q hη u v t j i s' f k r).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  rw [powerMod,ite_eq_left e,powerMod,ite_eq_left f,show d*x*(d*y) = d^2*(x*y) by ring]
  exact mul_le_mul_of_nonneg_left (linear_product p q hη w l px py s r k) (sq_nonneg _)

set_option maxHeartbeats 1450000 in
private theorem mixed_uniform {ε η : ℝ} (p : 0 < ε) (hη : 0 < η) :
    ∃ K > 0, ∃ D > 0, ∀ d ∈ Ioo (0:ℝ) D, ∀ a b : ℝ, 0 < a → 0 < b →
    a ≤ 2 → b ≤ 2 → 2+η ≤ a+b → ∀ X Y A B : ℝ, 0 ≤ X → 0 ≤ Y →
    A ∈ Icc (1/2:ℝ) 2 → B ∈ Icc (1/2:ℝ) 2 →
      |(X^a-A^a)*(Y^b-B^b)|/d^2 ≤
        ε*control a b (|X-A|/d) (|Y-B|/d) + K := by
  let c := min (ε/3136) 1
  have pc : 0 < c := lt_min (by positivity) zero_lt_one
  obtain ⟨M,m,j⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (1/c^2)))).exists
  have z : Tendsto (fun d : ℝ => d^η) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hη.ne'] using (Real.continuous_rpow_const hη.le).tendsto 0
  obtain ⟨D,q,r⟩ := Metric.eventually_nhds_iff_ball.mp
    ((z.eventually_lt_const (sq_pos_of_pos pc)).and (gt_mem_nhds zero_lt_one))
  refine ⟨3136*(M/c)^2,by have := zero_lt_one.trans_le m; positivity,D,q,?_⟩
  rintro d ⟨u,w⟩ a b pa pb ha hb s X Y A B x y α β
  obtain ⟨e,f⟩ := r d (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos u])
  let P := |X-A|/d
  let Q := |Y-B|/d
  have l : 0 ≤ P := div_nonneg (abs_nonneg _) u.le
  have k : 0 ≤ Q := div_nonneg (abs_nonneg _) u.le
  have g := uniform_modulus pc (min_le_right _ _) hη m j u f.le e.le pa pb ha hb s l k
  rw [show d*P = |X-A| from mul_div_cancel₀ _ u.ne',show d*Q = |Y-B| from mul_div_cancel₀ _ u.ne'] at g
  have t := mul_le_mul (power_difference pa ha x α) (power_difference pb hb y β)
    (abs_nonneg _) (mul_nonneg (by norm_num) (powerMod_nonneg _ (abs_nonneg _)))
  have b' : 3136*c ≤ ε := by linarith [show c ≤ ε/3136 from min_le_left _ _]
  have l' : 0 ≤ control a b P Q := by unfold control; positivity
  rw [abs_mul,div_le_iff₀ (sq_pos_of_pos u)]
  change _ ≤ (ε*control a b P Q+3136*(M/c)^2)*d^2
  linarith only [t,g,mul_le_mul_of_nonneg_right b' (mul_nonneg l' (sq_nonneg d))]

private def powerRange (d : BareExponents n) (η : ℝ) :=
  0 < 2/d.p ∧ 0 < 2/d.q ∧ 2/d.p ≤ 2 ∧ 2/d.q ≤ 2 ∧ 2+η ≤ 2/d.p+2/d.q

private theorem power_range (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    ∃ η > 0, powerRange e η ∧ ∀ᶠ i in atTop, powerRange (E i) η := by
  have p := div_pos e.hα_pos e.dim_pos
  have y (d : BareExponents n) (a : d.α = e.α) (w : totalWeight d ≤ e.α/2) :
      powerRange d (e.α/n) := by
    refine ⟨div_pos (by norm_num) d.p_pos,div_pos (by norm_num) d.q_pos,
      div_le_self (by norm_num) d.hp.le,div_le_self (by norm_num) d.hq.le,?_⟩
    have g := d.inv_p_add_inv_q_eq
    have f := div_le_div_of_nonneg_right w e.dim_pos.le
    unfold totalWeight at f
    unfold BareExponents.δ at g
    rw [a] at g
    simp only [div_eq_mul_inv] at f g ⊢
    linarith only [f,g]
  refine ⟨_,p,y e rfl (by rw [totalWeight,o.1,o.2]; linarith [e.hα_pos]),?_⟩
  filter_upwards [t.eventually_lt_const (half_pos e.hα_pos)] with i hi
  exact y _ (h i).1 hi.le

open SmoothDependence (kernelPair)
open private left_weight right_weight from HlsLean.Foundations.SmoothDependence

private theorem kernel_law (e : BareExponents n) (m w : Density n) :
    (fun z => kernelPair e.toGlobal (inputs e.toGlobal m w) z / sharpConst e.toGlobal)
      =ᵐ[baseMeasure n] prob e m w := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,
    Measure.quasiMeasurePreserving_snd.ae w.pos, Measure.quasiMeasurePreserving_fst.ae
    (ae_ne_zero e.toGlobal),Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero e.toGlobal),
    ae_prod_ne e.toGlobal] with z hm hw hx hy hxy
  simp only [kernelPair,inputs,OddReflection.riesz,prob,kernel,logKernel,Density.input]
  rw [Real.rpow_def_of_pos hm,Real.rpow_def_of_pos hw,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hx),Real.rpow_def_of_pos (norm_pos_iff.mpr hy),
    Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
  simp only [← Real.exp_add]
  congr 2
  ring

private theorem weighted_first (o : value e m w = sharpConst e.toGlobal)
    {u : Space n → ℝ} (h : Integrable (fun x => u x*m.val x)) :
    HasMass (baseMeasure n) (fun z => u z.1 * prob e m w z) (∫ x, u x*m.val x) := by
  obtain ⟨i,j⟩ := left_weight (extremal_of_value o) h
  let F := inputs e.toGlobal m w
  let S := sharpConst e.toGlobal
  let B := fun z => kernelPair e.toGlobal F z * (u z.1*m.val z.1 / F.1 z.1 ^ e.p)
  have a : B =ᵐ[baseMeasure n] (fun z => (u z.1 * prob e m w z)*S) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,kernel_law e m w] with z hx hz
    unfold B
    rw [show F.1 z.1 ^ e.p = m.val z.1 from by
      simp only [F,inputs,Density.input,BareExponents.toGlobal_p,one_div,
        Real.rpow_inv_rpow hx.le e.p_pos.ne'],mul_div_cancel_right₀ _ hx.ne',← hz,
      mul_assoc (u z.1),div_mul_cancel₀ _ (sharpConst_pos _).ne',mul_comm]
  have b : (fun z => B z/S) =ᵐ[baseMeasure n] (fun z => u z.1 * prob e m w z) := by
    filter_upwards [a] with z hz
    rw [hz,mul_div_cancel_right₀ _ (sharpConst_pos _).ne']
  refine ⟨(i.div_const S).congr b,?_⟩
  rw [← integral_congr_ae b,integral_div]
  exact (congrArg (· / S) j).trans (mul_div_cancel_left₀ _ (sharpConst_pos _).ne')

private theorem weighted_last (o : value e m w = sharpConst e.toGlobal)
    {u : Space n → ℝ} (h : Integrable (fun x => u x*w.val x)) :
    HasMass (baseMeasure n) (fun z => u z.2 * prob e m w z) (∫ x, u x*w.val x) := by
  obtain ⟨i,j⟩ := right_weight (extremal_of_value o) h
  let F := inputs e.toGlobal m w
  let S := sharpConst e.toGlobal
  let B := fun z => kernelPair e.toGlobal F z * (u z.2*w.val z.2 / F.2 z.2 ^ e.q)
  have a : B =ᵐ[baseMeasure n] (fun z => (u z.2 * prob e m w z)*S) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae w.pos,kernel_law e m w] with z hx hz
    unfold B
    rw [show F.2 z.2 ^ e.q = w.val z.2 from by
      simp only [F,inputs,Density.input,BareExponents.toGlobal_r,one_div,
        Real.rpow_inv_rpow hx.le e.q_pos.ne'],mul_div_cancel_right₀ _ hx.ne',← hz,
      mul_assoc (u z.2),div_mul_cancel₀ _ (sharpConst_pos _).ne',mul_comm]
  have b : (fun z => B z/S) =ᵐ[baseMeasure n] (fun z => u z.2 * prob e m w z) := by
    filter_upwards [a] with z hz
    rw [hz,mul_div_cancel_right₀ _ (sharpConst_pos _).ne']
  refine ⟨(i.div_const S).congr b,?_⟩
  rw [← integral_congr_ae b,integral_div]
  exact (congrArg (· / S) j).trans (mul_div_cancel_left₀ _ (sharpConst_pos _).ne')

private def Coord (m : Density n) (x : Space n → ℝ) :=
  AEStronglyMeasurable x volume ∧ (∀ᵐ z, 0 ≤ x z) ∧ Integrable (fun z => x z ^ 2 * m.val z)

private def coordMass (m : Density n) (x : Space n → ℝ) := ∫ z, x z ^ 2 * m.val z

private def actual (m : Density n) (p : ℝ) (X : Space n → ℝ) (x : Space n) :=
  X x ^ (2/p) * m.input p x

private theorem actual_mass {X : Space n → ℝ} (x : Coord m X) {p : ℝ} (h : 0 < p) :
    MemLp (actual m p X) (ENNReal.ofReal p) volume ∧
    (∫ z, |actual m p X z| ^ p) = coordMass m X := by
  have k : (fun z => |actual m p X z| ^ p) =ᵐ[volume] (fun z => X z ^ 2 * m.val z) := by
    filter_upwards [m.pos,x.2.1] with z hz xz
    rw [actual,Density.input,abs_of_nonneg (mul_nonneg (rpow_nonneg xz _) (rpow_nonneg hz.le _)),
      Real.mul_rpow (rpow_nonneg xz _) (rpow_nonneg hz.le _),← rpow_mul xz,← rpow_mul hz.le,
      div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne',rpow_two,rpow_one]
  refine ⟨?_,integral_congr_ae k⟩
  have me : AEStronglyMeasurable (actual m p X) volume :=
    (x.1.aemeasurable.pow_const _).aestronglyMeasurable.mul (m.unit h).1.1
  apply (integrable_norm_rpow_iff me (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal h.le]
  exact x.2.2.congr k.symm

private def relativeValue (e : BareExponents n) (m w : Density n) (X Y : Space n → ℝ) :=
  e.toGlobal.pairing (actual m e.p X,actual w e.q Y) / sharpConst e.toGlobal

private theorem relative_pairing (e : BareExponents n) {X Y : Space n → ℝ}
    (x : Coord m X) (y : Coord w Y) :
    HasMass (baseMeasure n) (fun z => (X z.1 ^ (2/e.p) * Y z.2 ^ (2/e.q)) * prob e m w z)
      (relativeValue e m w X Y) ∧
    relativeValue e m w X Y ≤ coordMass m X ^ (1/e.p) * coordMass w Y ^ (1/e.q) := by
  obtain ⟨u,a⟩ := actual_mass x e.p_pos
  obtain ⟨v,c⟩ := actual_mass y e.q_pos
  let F := (actual m e.p X,actual w e.q Y)
  let S := sharpConst e.toGlobal
  have i : Integrable (fun z => kernelPair e.toGlobal F z/S) (baseMeasure n) :=
    (pairing_integrable_prod e.toGlobal u v).div_const _
  have r : (fun z => kernelPair e.toGlobal F z/S) =ᵐ[baseMeasure n]
      (fun z => X z.1 ^ (2/e.p) * Y z.2 ^ (2/e.q) * prob e m w z) := by
    filter_upwards [kernel_law e m w] with z hz
    rw [← hz]
    simp only [F,S,kernelPair,inputs,actual,BareExponents.toGlobal_p,BareExponents.toGlobal_r]
    ring
  refine ⟨⟨i.congr r,?_⟩,?_⟩
  · rw [← integral_congr_ae r,integral_div]
    exact congrArg (· / S) (pairing_eq_integral_prod e.toGlobal u v).symm
  · unfold relativeValue
    rw [div_le_iff₀ (sharpConst_pos _),← a,← c]
    exact (le_abs_self _).trans ((abs_pairing_le_sharpConst e.toGlobal u v).trans_eq
      (by simp only [BareExponents.toGlobal_p,BareExponents.toGlobal_r]; ring))

private theorem control_mass (o : value e m w = sharpConst e.toGlobal)
    {X Y : Space n → ℝ} (x : Coord m X) (y : Coord w Y)
    (a : coordMass m X ≤ 1) (c : coordMass w Y ≤ 1) :
    Integrable (fun z => control (2/e.p) (2/e.q) (X z.1) (Y z.2)*prob e m w z) (baseMeasure n) ∧
    (∫ z, control (2/e.p) (2/e.q) (X z.1) (Y z.2)*prob e m w z ∂baseMeasure n) ≤ 3 := by
  have u := weighted_first o (u := fun z => X z ^ 2) x.2.2
  have v := weighted_last o (u := fun z => Y z ^ 2) y.2.2
  obtain ⟨j,l⟩ := relative_pairing e x y
  have f : HasMass (baseMeasure n) (fun z =>
      control (2/e.p) (2/e.q) (X z.1) (Y z.2)*prob e m w z)
      (coordMass m X + coordMass w Y + relativeValue e m w X Y) :=
    ((u.add v).add j).change (fun z => by unfold control; ring) rfl
  have pm : 0 ≤ coordMass m X := integral_nonneg_of_ae
    (m.pos.mono fun _ h => mul_nonneg (sq_nonneg _) h.le)
  have pw : 0 ≤ coordMass w Y := integral_nonneg_of_ae
    (w.pos.mono fun _ h => mul_nonneg (sq_nonneg _) h.le)
  have i := Real.rpow_le_one pm a (one_div_pos.mpr e.p_pos).le
  have k := Real.rpow_le_one pw c (one_div_pos.mpr e.q_pos).le
  have b : relativeValue e m w X Y ≤ 1 :=
    l.trans (mul_le_one₀ i (rpow_nonneg pw _) k)
  exact ⟨f.1,f.2.le.trans (by linarith)⟩

private def remainderProd (e : BareExponents n) (d : ℝ) (X Y A B : Space n → ℝ)
    (z : Space n × Space n) :=
  |(X z.1^(2/e.p) - A z.1^(2/e.p)) * (Y z.2^(2/e.q) - B z.2^(2/e.q))| / d^2

private def residual (X A : Space n → ℝ) (d : ℝ) (x : Space n) :=
  |X x - A x|/d

private theorem residual_coord {X A : Space n → ℝ} (x : Coord m X) (a : Coord m A)
    {d : ℝ} (p : 0 < d) : Coord m (residual X A d) := by
  refine ⟨(((x.1.sub a.1).norm.aemeasurable.div_const d).aestronglyMeasurable),ae_of_all _ fun _ =>
    div_nonneg (abs_nonneg _) p.le,?_⟩
  have i := (x.2.2.add a.2.2).const_mul (2/d^2)
  have h : AEStronglyMeasurable (residual X A d) volume := ((x.1.sub a.1).norm.aemeasurable.div_const d).aestronglyMeasurable
  refine i.mono' (by simp only [sq]; exact (h.mul h).mul m.int.1) ?_
  filter_upwards [m.pos] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hz.le)]
  simp only [residual,Pi.add_apply,div_pow,sq_abs]
  have j := mul_le_mul_of_nonneg_right (show (X z-A z)^2 ≤ 2*(X z^2+A z^2) by
    nlinarith only [sq_nonneg (X z+A z)]) hz.le
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right j (sq_nonneg d)).trans_eq (by ring)

private theorem relative_remainder_int (e : BareExponents n) {X Y A B : Space n → ℝ}
    (x : Coord m X) (y : Coord w Y) (a : Coord m A) (b : Coord w B) (d : ℝ) :
    Integrable (fun z => remainderProd e d X Y A B z * prob e m w z) (baseMeasure n) := by
  have q := (((relative_pairing e x y).1.sub (relative_pairing e a y).1).sub
    ((relative_pairing e x b).1.sub (relative_pairing e a b).1))
  refine (q.1.abs.div_const (d^2)).congr (ae_of_all _ fun z => ?_)
  have p : 0 < prob e m w z := div_pos (exp_pos _) (sharpConst_pos _)
  unfold remainderProd
  have a' (u : ℝ) : |u| * prob e m w z = |u * prob e m w z| := by
    rw [abs_mul,abs_of_pos p]
  simp only [div_mul_eq_mul_div,a']
  congr 2
  ring

set_option maxHeartbeats 1300000 in
private theorem mixed_small_sets {ε η : ℝ} (p : 0 < ε) (q : 0 < η) :
    ∃ δ > 0, ∃ D > 0, ∀ d ∈ Ioo (0:ℝ) D, ∀ e : BareExponents n, powerRange e η →
      ∀ m w : Density n, value e m w = sharpConst e.toGlobal →
      ∀ X Y A B : Space n → ℝ, Coord m X → Coord w Y → Coord m A → Coord w B →
      (∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) → (∀ᵐ x, B x ∈ Icc (1/2:ℝ) 2) →
      coordMass m (residual X A d) ≤ 1 → coordMass w (residual Y B d) ≤ 1 →
      ∀ S : Set (Space n × Space n), (∫ z in S, prob e m w z ∂baseMeasure n) ≤ δ →
      (∫ z in S, remainderProd e d X Y A B z * prob e m w z ∂baseMeasure n) ≤ ε := by
  obtain ⟨K,pk,D,pd,l⟩ := mixed_uniform (show 0 < ε/6 by positivity) q
  refine ⟨ε/2/K,by positivity,D,pd,?_⟩
  rintro d hd E ⟨u,v,U,V,j⟩ m w o X Y A B x y a b h k i g S s
  obtain ⟨h₁,h₂⟩ := control_mass o (residual_coord x a hd.1) (residual_coord y b hd.1) i g
  let F := fun z : Space n × Space n =>
    control (2/E.p) (2/E.q) (residual X A d z.1) (residual Y B d z.2) * prob E m w z
  have f : Integrable F (baseMeasure n) := h₁
  have r := (prob_integral E m w).1
  have z := (relative_remainder_int E x y a b d).integrableOn (s := S)
  refine (integral_mono_ae z (((f.const_mul (ε/6)).add (r.const_mul K)).integrableOn) ?_).trans ?_
  · apply ae_restrict_of_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae x.2.1,
      Measure.quasiMeasurePreserving_snd.ae y.2.1,Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae k] with z' hx hy ha hb
    have W := l d hd _ _ u v U V j _ _ _ _ hx hy ha hb
    have N : 0 < prob E m w z' := div_pos (exp_pos _) (sharpConst_pos _)
    exact (mul_le_mul_of_nonneg_right W N.le).trans_eq (by
      simp only [F,residual,Pi.add_apply]; ring)
  · simp only [Pi.add_apply]
    rw [integral_add ((f.const_mul (ε/6)).integrableOn) ((r.const_mul K).integrableOn),
      integral_const_mul,integral_const_mul]
    have h₃ : ∀ᵐ z ∂baseMeasure n, 0 ≤ F z := by
      refine ae_of_all _ fun z => mul_nonneg ?_ (div_pos (exp_pos _) (sharpConst_pos _)).le
      unfold control residual
      have := hd.1
      positivity
    have a₁ : (∫ z in S, F z ∂baseMeasure n) ≤ 3 := (setIntegral_le_integral f h₃).trans h₂
    have a₂ := (le_div_iff₀ pk).mp s
    linarith only [a₂,mul_le_mul_of_nonneg_left a₁ p.le]

private theorem mixed_vanish {E : ℕ → BareExponents n} {a c : ℕ → Density n}
    {X Y A B : ℕ → Space n → ℝ} {d : ℕ → ℝ} {η : ℝ} (q : 0 < η)
    (r : ∀ᶠ i in atTop, powerRange (E i) η) (p : ∀ i, 0 < d i)
    (h : Tendsto d atTop (𝓝 0))
    (j : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (g : ∀ᶠ i in atTop, Coord (a i) (X i) ∧ Coord (c i) (Y i) ∧
      Coord (a i) (A i) ∧ Coord (c i) (B i) ∧
      (∀ᵐ x, A i x ∈ Icc (1/2:ℝ) 2) ∧ (∀ᵐ x, B i x ∈ Icc (1/2:ℝ) 2) ∧
      coordMass (a i) (residual (X i) (A i) (d i)) ≤ 1 ∧
      coordMass (c i) (residual (Y i) (B i) (d i)) ≤ 1)
    {S : ℕ → Set (Space n × Space n)}
    (s : Tendsto (fun i => ∫ z in S i, prob (E i) (a i) (c i) z ∂baseMeasure n) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in S i, remainderProd (E i) (d i) (X i) (Y i) (A i) (B i) z *
      prob (E i) (a i) (c i) z ∂baseMeasure n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  obtain ⟨δ,u,D,v,k⟩ := mixed_small_sets (n := n) (half_pos pe) q
  filter_upwards [r,h.eventually_lt_const v,s.eventually_lt_const u,g] with i ri hi si gi
  obtain ⟨x,y,a',c',f,l,I,J⟩ := gi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun z => mul_nonneg
    (div_nonneg (abs_nonneg _) (sq_nonneg _)) (div_pos (exp_pos _) (sharpConst_pos _)).le))]
  exact (k _ ⟨p i,hi⟩ _ ri _ _ (j i) _ _ _ _ x y a' c' f l I J _ si.le).trans_lt
    (half_lt_self pe)

/-! ## Convergence of the conditional kernels on a fixed Hilbert space

Conjugation by the square roots of the marginals puts all the
operators on Lebesgue space. Use the sharp inequality to truncate
large products. The truncated part costs at most a constant times
the total variation of the three laws, even in the tails.
-/

private def halfKernel (e : BareExponents n) (m w : Density n) (z : Space n × Space n) :=
  prob e m w z / (√(m.val z.1) * √(w.val z.2))

private def fracLoss (x y : ℝ) := |x-y|/x

private theorem root_frac {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    1-fracLoss x y ≤ √x/√y := by
  rcases le_total y x with u|u
  · exact (sub_le_self _ (div_nonneg (abs_nonneg _) a.le)).trans
      ((one_le_div (sqrt_pos.mpr b)).mpr (sqrt_le_sqrt u))
  have p := sqrt_pos.mpr a
  have q := sqrt_pos.mpr b
  have v : x/y ≤ √x/√y := by
    rw [div_le_div_iff₀ b q]
    have j := mul_le_mul_of_nonneg_right (sqrt_le_sqrt u) (mul_pos p q).le
    nlinarith only [j,congrArg (· * √y) (sq_sqrt a.le),congrArg (· * √x) (sq_sqrt b.le)]
  apply le_trans _ v
  rw [fracLoss,abs_of_nonpos (sub_nonpos.mpr u),le_div_iff₀ b]
  field_simp
  nlinarith [sq_nonneg (x-y)]

private theorem frac_control {a b c d x y : ℝ} (p : 0 < a) (q : 0 < b)
    (r : 0 < c) (s : 0 < d) (i : 0 < x) (j : 0 < y) :
    (1-(fracLoss a c+fracLoss b d+fracLoss x y)) * (x/(√a*√b)) ≤ y/(√c*√d) := by
  have u := product_loss (div_pos (sqrt_pos.mpr p) (sqrt_pos.mpr r)).le
    (div_pos (sqrt_pos.mpr q) (sqrt_pos.mpr s)).le
    (div_nonneg (abs_nonneg _) p.le) (div_nonneg (abs_nonneg _) q.le)
    (root_frac p r) (root_frac q s)
  have v : 1-fracLoss x y ≤ y/x := by
    rw [fracLoss,sub_le_comm,← div_self i.ne',← sub_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) i.le
  have t := product_loss (by positivity : 0 ≤ √a/√c*(√b/√d)) (div_pos j i).le
    (by positivity) (by unfold fracLoss; positivity) u v
  exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ x/(√a*√b))).trans_eq (by field_simp)

private def discrepancy (e d : BareExponents n) (m w a c : Density n) (z : Space n × Space n) :=
  (fracLoss (m.val z.1) (a.val z.1) + fracLoss (w.val z.2) (c.val z.2) +
    fracLoss (prob e m w z) (prob d a c z)) * prob e m w z

private def totalVariation (e d : BareExponents n) (m w a c : Density n) :=
  (∫ x, |m.val x-a.val x|) + (∫ x, |w.val x-c.val x|) +
    (∫ z, |prob e m w z-prob d a c z| ∂baseMeasure n)

private theorem variation_swap (e d : BareExponents n) (m w a c : Density n) :
    totalVariation e d m w a c = totalVariation d e a c m w := by
  unfold totalVariation
  simp_rw [fun x => abs_sub_comm (m.val x) (a.val x),fun x => abs_sub_comm (w.val x) (c.val x),
    fun z => abs_sub_comm (prob e m w z) (prob d a c z)]

private theorem frac_integral (m a : Density n) :
    HasMass volume (fun x => fracLoss (m.val x) (a.val x) * m.val x)
      (∫ x, |m.val x-a.val x|) := by
  have k : (fun x => fracLoss (m.val x) (a.val x)*m.val x) =ᵐ[volume]
      (fun x => |m.val x-a.val x|) := m.pos.mono fun x hx => div_mul_cancel₀ _ hx.ne'
  exact ⟨(m.int.sub a.int).abs.congr k.symm,integral_congr_ae k⟩

private theorem discrepancy_mass (o : value e m w = sharpConst e.toGlobal)
    (d : BareExponents n) (a c : Density n) :
    HasMass (baseMeasure n) (discrepancy e d m w a c) (totalVariation e d m w a c) := by
  have u := frac_integral m a
  have v := frac_integral w c
  have i := weighted_first o u.1
  have j := weighted_last o v.1
  have k : HasMass (baseMeasure n) (fun z => |prob e m w z-prob d a c z|)
      (∫ z, |prob e m w z-prob d a c z| ∂baseMeasure n) :=
    ⟨((prob_integral _ _ _).1.sub (prob_integral _ _ _).1).abs,rfl⟩
  refine ((i.add j).add k).change (fun z => ?_) (by rw [u.2,v.2]; rfl)
  have p : 0 < prob e m w z := div_pos (exp_pos _) (sharpConst_pos _)
  rw [discrepancy,add_mul,add_mul,show fracLoss (prob e m w z) (prob d a c z) * prob e m w z = _ from
    div_mul_cancel₀ |prob e m w z-prob d a c z| p.ne']

private def relAbs (m : Density n) (u : Space n → ℝ) (x : Space n) :=
  |u x| / √(m.val x)

private def BallTest (u : Space n → ℝ) :=
  AEStronglyMeasurable u volume ∧ Integrable (fun x => u x^2) ∧ (∫ x, u x^2) ≤ 1

private theorem relAbs_data (m : Density n) {u : Space n → ℝ} (j : BallTest u) :
    Coord m (relAbs m u) ∧ coordMass m (relAbs m u) ≤ 1 := by
  have E : (fun x => relAbs m u x ^ 2*m.val x) =ᵐ[volume] (fun x => u x^2) := by
    filter_upwards [m.pos] with x hx
    rw [relAbs,div_pow,sq_abs,sq_sqrt hx.le,div_mul_cancel₀ _ hx.ne']
  exact ⟨⟨(j.1.norm.aemeasurable.div
      (continuous_sqrt.comp_aestronglyMeasurable m.int.1).aemeasurable).aestronglyMeasurable,
    ae_of_all _ fun x => div_nonneg (abs_nonneg _) (sqrt_nonneg _),j.2.1.congr E.symm⟩,
    (integral_congr_ae E).le.trans j.2.2⟩

private def majorant (e : BareExponents n) (m w : Density n) (u v : Space n → ℝ)
    (z : Space n × Space n) :=
  control (2/e.p) (2/e.q) (relAbs m u z.1) (relAbs w v z.2) * prob e m w z

private theorem majorant_data (o : value e m w = sharpConst e.toGlobal)
    {u v : Space n → ℝ} (x : BallTest u) (y : BallTest v) :
    Integrable (majorant e m w u v) (baseMeasure n) ∧
    (∫ z, majorant e m w u v z ∂baseMeasure n) ≤ 3 := by
  obtain ⟨a,h⟩ := relAbs_data m x
  obtain ⟨b,k⟩ := relAbs_data w y
  exact control_mass o a b h k

private theorem positive_control {r s x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    0 ≤ control r s x y :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (rpow_nonneg a _) (rpow_nonneg b _))

private theorem truncation {x y r K D : ℝ} (q : 0 ≤ y)
    (k : 0 ≤ K) (v : 0 ≤ D) (h : (1-D)*x ≤ y)
    (s : x ≤ r+K) (j : 0 ≤ r) :
    x-y ≤ r + K*D := by
  rcases le_total D 1 with u|u
  · linarith only [h,mul_le_mul_of_nonneg_left s v,mul_le_of_le_one_right j u]
  linarith only [q,s,le_mul_of_one_le_right k u]

private theorem half_loss {η ε M : ℝ} (p : 0 < ε) (q : ε ≤ 1)
    (hη : 0 < η) (j : 1 ≤ M) (k : 1/ε^2 ≤ M^η) (r : powerRange e η)
    (d : BareExponents n) (a c : Density n) (u v : Space n → ℝ) :
    ∀ᵐ z ∂baseMeasure n, |u z.1*v z.2| * (halfKernel e m w z - halfKernel d a c z) ≤
      ε*majorant e m w u v z + (M/ε)^2*discrepancy e d m w a c z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,Measure.quasiMeasurePreserving_snd.ae w.pos,
    Measure.quasiMeasurePreserving_fst.ae a.pos,Measure.quasiMeasurePreserving_snd.ae c.pos] with z x y X Y
  have t : 0 < prob e m w z := div_pos (exp_pos _) (sharpConst_pos _)
  have t' : 0 < prob d a c z := div_pos (exp_pos _) (sharpConst_pos _)
  let D := fracLoss (m.val z.1) (a.val z.1) + fracLoss (w.val z.2) (c.val z.2) +
    fracLoss (prob e m w z) (prob d a c z)
  have s := frac_control x y X Y t t'
  have P : 0 ≤ relAbs m u z.1 := div_nonneg (abs_nonneg _) (sqrt_nonneg _)
  have Q : 0 ≤ relAbs w v z.2 := div_nonneg (abs_nonneg _) (sqrt_nonneg _)
  obtain ⟨α,β,_,_,l⟩ := r
  have L := linear_product p q hη j k α β l P Q
  have a' : |u z.1*v z.2| * halfKernel e m w z = relAbs m u z.1 * relAbs w v z.2 * prob e m w z := by
    rw [halfKernel,abs_mul,relAbs,relAbs]
    ring
  have b' : (1-D)*(|u z.1*v z.2| * halfKernel e m w z) ≤ |u z.1*v z.2| * halfKernel d a c z := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left s (abs_nonneg _)
  rw [mul_sub,discrepancy,← mul_assoc ((M/ε)^2),mul_right_comm ((M/ε)^2)]
  refine truncation (by unfold halfKernel; positivity)
    (mul_nonneg (sq_nonneg _) t.le) (by unfold fracLoss; positivity) b' ?_ ?_
  · rw [a']
    exact (mul_le_mul_of_nonneg_right L t.le).trans_eq (by unfold majorant control; ring)
  exact mul_nonneg p.le (mul_nonneg (positive_control P Q) t.le)

private theorem half_meas (e : BareExponents n) (m w : Density n) :
    AEStronglyMeasurable (halfKernel e m w) (baseMeasure n) := by
  have f : AEStronglyMeasurable (fun z => m.val z.1) (baseMeasure n) :=
    m.int.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have g : AEStronglyMeasurable (fun z => w.val z.2) (baseMeasure n) :=
    w.int.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((prob_integral e m w).1.1.aemeasurable.div
    ((continuous_sqrt.comp_aestronglyMeasurable f).mul
      (continuous_sqrt.comp_aestronglyMeasurable g)).aemeasurable).aestronglyMeasurable

private def halfError (e d : BareExponents n) (m w a c : Density n)
    (u v : Space n → ℝ) (z : Space n × Space n) :=
  |u z.1*v z.2| * |halfKernel e m w z - halfKernel d a c z|

private def halfBound (ε K : ℝ) (e d : BareExponents n) (m w a c : Density n)
    (u v : Space n → ℝ) (z : Space n × Space n) :=
  ε*majorant e m w u v z + K*discrepancy e d m w a c z

private theorem half_bound {ε K : ℝ} (p : 0 < ε) (k : 0 ≤ K)
    (o : value e m w = sharpConst e.toGlobal) (d : BareExponents n) (a c : Density n)
    {u v : Space n → ℝ} (x : BallTest u) (y : BallTest v) :
    Integrable (halfBound ε K e d m w a c u v) (baseMeasure n) ∧
    (∀ᵐ z ∂baseMeasure n, 0 ≤ halfBound ε K e d m w a c u v z) ∧
    (∫ z, halfBound ε K e d m w a c u v z ∂baseMeasure n) ≤
      ε*3 + K*totalVariation e d m w a c := by
  obtain ⟨i,l⟩ := majorant_data o x y
  have j := discrepancy_mass o d a c
  refine ⟨(i.const_mul ε).add (j.1.const_mul K),?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae m.pos,
      Measure.quasiMeasurePreserving_snd.ae w.pos] with z hx hy
    have t : 0 < prob e m w z := div_pos (exp_pos _) (sharpConst_pos _)
    have P : 0 ≤ relAbs m u z.1 := div_nonneg (abs_nonneg _) (sqrt_nonneg _)
    have Q : 0 ≤ relAbs w v z.2 := div_nonneg (abs_nonneg _) (sqrt_nonneg _)
    refine add_nonneg (mul_nonneg p.le (mul_nonneg (positive_control P Q) t.le))
      (mul_nonneg k (mul_nonneg ?_ t.le))
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) hx.le)
      (div_nonneg (abs_nonneg _) hy.le)) (div_nonneg (abs_nonneg _) t.le)
  · unfold halfBound
    rw [integral_add (i.const_mul ε) (j.1.const_mul K), integral_const_mul,
      integral_const_mul,j.2]
    exact add_le_add (mul_le_mul_of_nonneg_left l p.le) le_rfl

private theorem half_compare {η ε M : ℝ} (p : 0 < ε) (q : ε ≤ 1)
    (hη : 0 < η) (j : 1 ≤ M) (k : 1/ε^2 ≤ M^η) (r : powerRange e η)
    (o : value e m w = sharpConst e.toGlobal) {d : BareExponents n} {a c : Density n}
    (r' : powerRange d η) (o' : value d a c = sharpConst d.toGlobal)
    {u v : Space n → ℝ} (x : BallTest u) (y : BallTest v) :
    Integrable (halfError e d m w a c u v) (baseMeasure n) ∧
    (∫ z, halfError e d m w a c u v z ∂baseMeasure n) ≤
      6*ε + 2*(M/ε)^2*totalVariation e d m w a c := by
  have U : AEStronglyMeasurable (fun z => u z.1) (baseMeasure n) :=
    x.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have V : AEStronglyMeasurable (fun z => v z.2) (baseMeasure n) :=
    y.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have meas : AEStronglyMeasurable (halfError e d m w a c u v) (baseMeasure n) :=
    (U.mul V).norm.mul ((half_meas e m w).sub (half_meas d a c)).norm
  obtain ⟨I,N,L⟩ := half_bound p (sq_nonneg (M/ε)) o d a c x y
  obtain ⟨I',N',L'⟩ := half_bound p (sq_nonneg (M/ε)) o' e m w x y
  have W : ∀ᵐ z ∂baseMeasure n, ‖halfError e d m w a c u v z‖ ≤
      (halfBound ε ((M/ε)^2) e d m w a c u v + halfBound ε ((M/ε)^2) d e a c m w u v) z := by
    filter_upwards [N,N',half_loss (m := m) (w := w) p q hη j k r d a c u v,
      half_loss (m := a) (w := c) p q hη j k r' e m w u v] with z R T A B
    rw [halfError,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),Pi.add_apply]
    rcases le_total (halfKernel d a c z) (halfKernel e m w z) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact A.trans (le_add_of_nonneg_right T)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact B.trans (le_add_of_nonneg_left R)
  have i := (I.add I').mono' meas W
  refine ⟨i,(integral_mono_ae i (I.add I') (W.mono fun _ a' => (le_abs_self _).trans a')).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add I I']
  rw [variation_swap] at L'
  exact (add_le_add L L').trans_eq (by ring)

private def OperatorLimit (e : BareExponents n) (E : ℕ → BareExponents n)
    (m w : Density n) (a c : ℕ → Density n) :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ u v : Space n → ℝ, BallTest u → BallTest v →
    Integrable (halfError (E i) e (a i) (c i) m w u v) (baseMeasure n) ∧
    (∫ z, halfError (E i) e (a i) (c i) m w u v z ∂baseMeasure n) < ε

private theorem operator_limit {a c : ℕ → Density n} {η : ℝ} (hη : 0 < η)
    (r : powerRange e η) (o : value e m w = sharpConst e.toGlobal)
    (r' : ∀ᶠ i in atTop, powerRange (E i) η)
    (o' : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (t : Tendsto (fun i => totalVariation (E i) e (a i) (c i) m w) atTop (𝓝 0)) :
    OperatorLimit e E m w a c := by
  intro ε p
  let δ := min (ε/12) 1
  have k : 0 < δ := by unfold δ; positivity
  obtain ⟨M,j,l⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (1/δ^2)))).exists
  have L := t.const_mul (2*(M/δ)^2)
  rw [mul_zero] at L
  filter_upwards [r',L.eventually_lt_const (half_pos p)] with i ri hi u v x y
  obtain ⟨A,B⟩ := half_compare k (min_le_right _ _) hη j l ri (o' i) r o x y
  exact ⟨A,B.trans_lt (by linarith only [hi,show δ ≤ ε/12 from min_le_left _ _])⟩

private def opExponent (η : ℝ) := (3 + 4/η)⁻¹

private theorem op_parameters {η x : ℝ} (p : 0 < η) (q : 0 < x) (u : x ≤ 1) :
    let δ := x ^ opExponent η
    0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℝ, 1 ≤ M ∧ 1/δ^2 ≤ M^η ∧ (M/δ)^2*x = δ := by
  let δ := x ^ opExponent η
  have v : 0 < opExponent η := by unfold opExponent; positivity
  have y : 0 < δ := rpow_pos_of_pos q _
  have l : δ ≤ 1 := rpow_le_one q.le u v.le
  refine ⟨y,l,δ ^ (-(2/η)),one_le_rpow_of_pos_of_le_one_of_nonpos y l
    (neg_nonpos.mpr (by positivity)),?_,?_⟩
  · change 1/δ^2 ≤ (δ ^ (-(2/η)))^η
    rw [← rpow_mul y.le,neg_mul,div_mul_cancel₀ _ p.ne',rpow_neg y.le,rpow_two,one_div]
  · change (δ ^ (-(2/η))/δ)^2*x = δ
    have i : δ ^ (3+4/η : ℝ) = x := rpow_inv_rpow q.le (by positivity)
    rw [← i,div_pow,← rpow_two (δ ^ _),← rpow_mul y.le,div_mul_eq_mul_div,
      ← rpow_add y,show -(2/η)*2+(3+4/η) = 3 by ring,div_eq_iff (sq_pos_of_pos y).ne']
    rw [Real.rpow_ofNat]
    ring

private def OpBound (e : BareExponents n) (E : ℕ → BareExponents n)
    (m w : Density n) (a c : ℕ → Density n) (α K : ℝ) :=
  ∀ᶠ i in atTop, ∀ u v : Space n → ℝ, BallTest u → BallTest v →
    Integrable (halfError (E i) e (a i) (c i) m w u v) (baseMeasure n) ∧
    (∫ z, halfError (E i) e (a i) (c i) m w u v z ∂baseMeasure n) ≤
      K*totalWeight (E i)^α

private theorem sum_speed {a c : ℕ → Density n}
    (u : TVSpeed volume (totalWeight ∘ E) (fun i => (a i).val) m.val)
    (v : TVSpeed volume (totalWeight ∘ E) (fun i => (c i).val) w.val)
    (l : TVSpeed (baseMeasure n) (totalWeight ∘ E) (fun i => prob (E i) (a i) (c i))
      (prob e m w)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      totalVariation (E i) e (a i) (c i) m w ≤ K*totalWeight (E i) := by
  obtain ⟨A,i,x⟩ := u
  obtain ⟨B,j,y⟩ := v
  obtain ⟨C,k,z⟩ := l
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [x,y,z] with i hx hy hz
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add hx hy) hz

private theorem operator_bound {a c : ℕ → Density n} {η : ℝ} (hη : 0 < η)
    (r : powerRange e η) (o : value e m w = sharpConst e.toGlobal)
    (r' : ∀ᶠ i in atTop, powerRange (E i) η)
    (o' : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {K : ℝ} (k : ∀ᶠ i in atTop, totalVariation (E i) e (a i) (c i) m w ≤ K*totalWeight (E i)) :
    OpBound e E m w a c (opExponent η) (6+2*K) := by
  filter_upwards [r',k,t.eventually_lt_const zero_lt_one] with i ri ki hi
  obtain ⟨p,q,M,j,l,f⟩ := op_parameters hη (show 0 < totalWeight (E i) from g i) hi.le
  intro u v x y
  obtain ⟨A,B⟩ := half_compare p q hη j l ri (o' i) r o x y
  refine ⟨A,B.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ki
    (by positivity : 0 ≤ 2*(M/totalWeight (E i)^opExponent η)^2))).trans_eq ?_)⟩
  linarith only [congrArg (K * ·) f]

private theorem op_converges {a c : ℕ → Density n} {α K : ℝ}
    (r : 0 < α) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (v : OpBound e E m w a c α K) : OperatorLimit e E m w a c := by
  have l := (t.rpow_const (Or.inr r.le)).const_mul K
  rw [zero_rpow r.ne',mul_zero] at l
  intro ε p
  filter_upwards [l.eventually_lt_const p,v] with i hi vi u z x y
  exact ⟨(vi u z x y).1,(vi u z x y).2.trans_lt hi⟩

private theorem operator_data (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    ∃ (m w : Density n) (a c : ℕ → Density n) (α K : ℝ),
      medianPair m w ∧ value e m w = sharpConst e.toGlobal ∧
      (∀ i, medianPair (a i) (c i)) ∧
      (∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal) ∧
      0 < α ∧ 0 < K ∧ OpBound e E m w a c α K ∧ OperatorLimit e E m w a c := by
  obtain ⟨m,w,q,f,fm,fw,_⟩ := densities e
  choose a c r k u v _ using fun i => densities (E i)
  have a' := radial_speed (E := E) (a := a) (m := m) o h t (charts e).1 u fm
  have c' := radial_speed (E := E) (a := c) (m := w) o h t (charts e).2 v fw
  obtain ⟨K,p,j⟩ := sum_speed a' c' (joint_speed o h t k q f a' c')
  obtain ⟨η,P,R,L⟩ := power_range o h t
  have A := operator_bound P R f L k g t j
  have z : 0 < opExponent η := by unfold opExponent; positivity
  exact ⟨m,w,a,c,_,_,q,f,r,k,z,by positivity,A,op_converges z t A⟩

local notation "𝑪𝑲[" n "," e "," m "," w "]" =>
  (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
    𝑱[n,e,m,w] z / (√(m z.1) * √(w z.2)))

local notation "𝑩𝑻[" u "]" =>
  (AEStronglyMeasurable u volume ∧ Integrable (fun x => u x^2) ∧ (∫ x, u x^2) ≤ 1)

set_option maxHeartbeats 1200000 in
/-- Uniform convergence on the two unit balls after conjugation by
the square roots of the marginal densities. The absolute value is
inside the double integral. A positive Hölder exponent works without
any condition on the limit of the splitting fraction. -/
theorem bare_theorem_5_operator_convergence {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0)) :
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧
    (∀ i, IsBareExtremal (E i) (fun x => a i x ^ (1/(E i).p))
      (fun x => c i x ^ (1/(E i).q)) ∧ (∫ x in Metric.closedBall 0 1, a i x) = 1/2) ∧
    let F := fun (i : ℕ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      |u z.1 * v z.2| * |𝑪𝑲[n,E i,a i,c i] z - 𝑪𝑲[n,e,m,w] z|
    (∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ i in atTop,
      ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, 𝑩𝑻[u] → 𝑩𝑻[v] →
        Integrable (F i u v) (volume.prod volume) ∧
        (∫ z, F i u v z ∂volume.prod volume) ≤ K*((E i).β+(E i).γ)^α) ∧
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      𝑩𝑻[u] → 𝑩𝑻[v] → Integrable (F i u v) (volume.prod volume) ∧
        (∫ z, F i u v z ∂volume.prod volume) < ε := by
  obtain ⟨m,w,a,c,α,K,q,f,r,k,p,l,H,L⟩ := operator_data (E := E) o h g t
  refine ⟨m.val,w.val,fun i => (a i).val,fun i => (c i).val,?_⟩
  simp only [BareBridge.sharpSWConstant_eq_global_sharp]
  exact ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value f),
    q.2.2,fun i => ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (k i)),(r i).2.2⟩,⟨α,p,K,l,H⟩,L⟩

private theorem joint_normalization (f : (∫ z, prob e m w z ∂baseMeasure n) = 1) :
    value e m w = sharpConst e.toGlobal := by
  rw [(prob_integral _ _ _).2.1,div_eq_iff (sharpConst_pos _).ne',one_mul] at f
  exact f

local notation "𝑷𝑫[" m "]" =>
  (Integrable m volume ∧ (∀ᵐ x, 0 < m x) ∧ (∫ x, m x) = 1)
local notation "𝑴𝑽[" m "," X "]" =>
  (AEStronglyMeasurable X volume ∧ (∀ᵐ x, 0 ≤ X x) ∧ Integrable (fun x => X x^2*m x))
local notation "𝑺𝑴[" m "," X "," A "," d "]" =>
  ((∫ x, (|X x-A x|/d)^2*m x) ≤ 1)

set_option maxHeartbeats 1450000 in
/-- Uniform integrability of the product of the two normalized
power differences along the weighted optimal laws. The two
competitors may vanish or be unbounded. -/
theorem bare_theorem_5_mixed_tails {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (a c X Y A B : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (d : ℕ → ℝ) (p : ∀ i, 0 < d i) (l : Tendsto d atTop (𝓝 0))
    (q : ∀ i, 𝑷𝑫[a i] ∧ 𝑷𝑫[c i] ∧
      (∫ z, 𝑱[n,E i,a i,c i] z ∂volume.prod volume) = 1)
    (j : ∀ᶠ i in atTop, 𝑴𝑽[a i,X i] ∧ 𝑴𝑽[c i,Y i] ∧ 𝑴𝑽[a i,A i] ∧ 𝑴𝑽[c i,B i] ∧
      (∀ᵐ x, A i x ∈ Icc (1/2:ℝ) 2) ∧ (∀ᵐ x, B i x ∈ Icc (1/2:ℝ) 2) ∧
      𝑺𝑴[a i,X i,A i,d i] ∧ 𝑺𝑴[c i,Y i,B i,d i])
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (s : Tendsto (fun i => ∫ z in S i, 𝑱[n,E i,a i,c i] z ∂volume.prod volume)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z in S i,
      |(X i z.1^(2/(E i).p) - A i z.1^(2/(E i).p)) *
        (Y i z.2^(2/(E i).q) - B i z.2^(2/(E i).q))| / d i^2 *
        𝑱[n,E i,a i,c i] z ∂volume.prod volume) atTop (𝓝 0) := by
  let u : ℕ → Density n := fun i => ⟨a i,(q i).1.1,(q i).1.2.1,(q i).1.2.2⟩
  let v : ℕ → Density n := fun i => ⟨c i,(q i).2.1.1,(q i).2.1.2.1,(q i).2.1.2.2⟩
  obtain ⟨η,r,_,k⟩ := power_range (E := E) o h t
  have f (i) : value (E i) (u i) (v i) = sharpConst (E i).toGlobal := by
    apply joint_normalization
    have a' := (q i).2.2
    simp only [BareBridge.sharpSWConstant_eq_global_sharp] at a'
    exact a'
  simp only [BareBridge.sharpSWConstant_eq_global_sharp] at s ⊢
  exact mixed_vanish (X := X) (Y := Y) (A := A) (B := B) (S := S) r k p l f j s

/- Restricting to a different set in every step does not affect
the bound in the operator convergence theorem. -/
private theorem restricted_half {a c : ℕ → Density n} (H : OperatorLimit e E m w a c)
    {u v : ℕ → Space n → ℝ} (x : ∀ᶠ i in atTop, BallTest (u i))
    (y : ∀ᶠ i in atTop, BallTest (v i)) (S : ℕ → Set (Space n × Space n)) :
    Tendsto (fun i => ∫ z in S i, halfError (E i) e (a i) (c i) m w (u i) (v i) z
      ∂baseMeasure n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [H ε pe,x,y] with i hi xi yi
  have N (z) : 0 ≤ halfError (E i) e (a i) (c i) m w (u i) (v i) z :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg N)]
  exact (setIntegral_le_integral (hi _ _ xi yi).1 (ae_of_all _ N)).trans_lt (hi _ _ xi yi).2

private theorem laws_operator {a c : ℕ → Density n}
    (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (f : value e m w = sharpConst e.toGlobal)
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (q : medianPair m w)
    (u : TVSpeed volume (totalWeight ∘ E) (fun i => (a i).val) m.val)
    (v : TVSpeed volume (totalWeight ∘ E) (fun i => (c i).val) w.val) :
    OperatorLimit e E m w a c := by
  obtain ⟨K,_,j⟩ := sum_speed u v (joint_speed o h t k q f u v)
  obtain ⟨η,p,r,r'⟩ := power_range o h t
  refine operator_limit p r f r' k ?_
  have l := t.const_mul K
  rw [mul_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => add_nonneg (add_nonneg
      (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
        (integral_nonneg fun _ => abs_nonneg _)) j

private theorem LawDiff.speed {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ} (L : LawDiff μ T a f d)
    (p : ∀ i, 0 < T i) (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ) :
    TVSpeed μ T a f := by
  have k : 0 ≤ ∫ x, |d x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine ⟨1 + ∫ x, |d x| ∂μ,by positivity,?_⟩
  filter_upwards [L.2.2.eventually_lt_const zero_lt_one] with r hr
  rw [← div_le_iff₀ (p r),← integral_div]
  have u := ((i r).sub j).div_const (T r)
  have v := (u.sub L.1).abs
  have t := L.1.abs
  refine (integral_mono (((i r).sub j).abs.div_const (T r)) (v.add t) (fun x => ?_)).trans ?_
  · simp only [Pi.sub_apply,Pi.add_apply]
    rw [show |a r x - f x| / T r = |(a r x - f x)/T r| by rw [abs_div,abs_of_pos (p r)]]
    exact (congrArg abs (sub_add_cancel ((a r x-f x)/T r) (d x)).symm).le.trans
      (abs_add_le _ _)
  · simp only [Pi.add_apply]
    rw [integral_add v t]
    exact add_le_add hr.le le_rfl

private theorem Laws.operator {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b)
    (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    OperatorLimit e E m w a c := by
  obtain ⟨C,q,_,k,u,v,_⟩ := H
  exact laws_operator o h t (Center.opt C) k q
    (u.speed g (fun i => (a i).int) m.int) (v.speed g (fun i => (c i).int) w.int)

/-! ## Expansion at a translated, unweighted reference pair

Use relative Mazur coordinates, so the exponent on a displacement
in the first slot is 2/p. The single-slot remainder controls the
whole displacement even when the competitor vanishes. On a small
neighborhood of one we recover the larger quadratic coefficient.
-/

private def ratioFactor (p q A B : ℝ) := A^(2/p)*B^(2/q)/A^2

private def firstVariation (p q A B : ℝ) :=
  2/p*A*(1-ratioFactor p q A B)

private def slotRemainder (p q A B X : ℝ) :=
  (X^2-A^2)/p - B^(2/q)*(X^(2/p)-A^(2/p)) - firstVariation p q A B*(X-A)

private def scalarCost (p x : ℝ) := (x^2-1)/p - (x^(2/p)-1)

private theorem scalar_sandwich {p x : ℝ} (a : 1 < p) (b : 0 ≤ x) :
    kappa p*(x-1)^2 ≤ scalarCost p x ∧ scalarCost p x ≤ (x-1)^2 := by
  obtain ⟨i,j⟩ := Stability.positive_cost a b
  have r : Stability.displacement x 1 = (x-1)^2 := by unfold Stability.displacement; ring
  have q : Stability.cost p x 1 = scalarCost p x := by unfold Stability.cost scalarCost; ring
  rw [r,q] at i j
  exact ⟨i,j.trans (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (kappa_pos a).le))⟩

private theorem ratio_nonnegative {p q A B : ℝ} (a : 0 < A) (b : 0 < B) :
    0 ≤ ratioFactor p q A B := by unfold ratioFactor; positivity

private theorem slot_factor {p q A B X : ℝ} (a : 0 < A) (x : 0 ≤ X) :
    slotRemainder p q A B X =
      (1-ratioFactor p q A B)/p*(X-A)^2 +
        ratioFactor p q A B * (A^2 * scalarCost p (X/A)) := by
  have j : X^(2/p) = (X/A)^(2/p) * A^(2/p) := by
    rw [← Real.mul_rpow (div_nonneg x a.le) a.le,div_mul_cancel₀ _ a.ne']
  unfold slotRemainder firstVariation ratioFactor scalarCost
  rw [j]
  by_cases t : p = 0
  · subst p; simp
  field_simp
  ring

private def lowerSlot (p q A B : ℝ) :=
  (1-ratioFactor p q A B)/p + ratioFactor p q A B * kappa p

private def upperSlot (p q A B : ℝ) :=
  (1-ratioFactor p q A B)/p + ratioFactor p q A B

private theorem slot_sandwich {p q A B X : ℝ} (h : 1 < p)
    (a : 0 < A) (b : 0 < B) (x : 0 ≤ X) :
    lowerSlot p q A B*(X-A)^2 ≤ slotRemainder p q A B X ∧
    slotRemainder p q A B X ≤ upperSlot p q A B*(X-A)^2 := by
  rw [slot_factor a x]
  obtain ⟨i,j⟩ := scalar_sandwich h (div_nonneg x a.le)
  have u : A^2*(X/A-1)^2 = (X-A)^2 := by
    rw [← mul_pow,mul_sub,mul_div_cancel₀ _ a.ne',mul_one]
  have v := mul_le_mul_of_nonneg_left i (sq_nonneg A)
  have w := mul_le_mul_of_nonneg_left j (sq_nonneg A)
  rw [mul_left_comm,u] at v
  rw [u] at w
  have l := ratio_nonnegative (p := p) (q := q) a b
  unfold lowerSlot upperSlot
  rw [add_mul,add_mul,mul_assoc (ratioFactor p q A B)]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left v l),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left w l)⟩

private def secExp (x : ℝ) := 1 + x*expTail x

private theorem secExp_cont : Continuous secExp :=
  continuous_const.add (continuous_id.mul expTail_cont)

private theorem secExp_mul (x : ℝ) : x*secExp x = exp x-1 := by
  unfold secExp
  rw [expTail_eq]
  ring

private theorem secExp_ne_zero (x : ℝ) : secExp x ≠ 0 := by
  intro h
  have a := secExp_mul x
  rw [h,mul_zero] at a
  rw [← log_exp x,sub_eq_zero.mp a.symm,log_one] at h
  simp [secExp] at h

private def secPower (p A X : ℝ) :=
  let h := log (X/A)
  A^(2/p)/A*(2/p) * secExp (2/p*h) / secExp h

private def curvPower (p X : ℝ) :=
  let h := log X
  (4/p*expTail (2*h) - (2/p)^2*expTail (2/p*h)) / (secExp h)^2

private def slotCurv (p q A B X : ℝ) :=
  (1-ratioFactor p q A B)/p + ratioFactor p q A B * curvPower p (X/A)

private theorem secPower_eq {A X : ℝ} (p : ℝ) (a : 0 < A) (x : 0 < X) :
    X^(2/p)-A^(2/p) = secPower p A X * (X-A) := by
  let h := log (X/A)
  have e : X-A = A * (h*secExp h) := by
    rw [secExp_mul,exp_log (div_pos x a),mul_sub,mul_div_cancel₀ _ a.ne',mul_one]
  have k : X^(2/p) = A^(2/p)*exp (2/p*h) := by
    rw [mul_comm (2/p),← Real.rpow_def_of_pos (div_pos x a),
      ← Real.mul_rpow a.le (div_pos x a).le,mul_div_cancel₀ _ a.ne']
  rw [k,← mul_sub_one,← secExp_mul,e]
  change _ = A^(2/p)/A*(2/p)*secExp (2/p*h) / secExp h * _
  have i := secExp_ne_zero h
  field_simp

private theorem curvPower_eq {X : ℝ} (p : ℝ) (x : 0 < X) :
    scalarCost p X = curvPower p X * (X-1)^2 := by
  let h := log X
  have a : X^2 = exp (2*h) := by rw [two_mul,exp_add,exp_log x,sq]
  have b : X^(2/p) = exp (2/p*h) := by rw [Real.rpow_def_of_pos x,mul_comm]
  have c : X-1 = h*secExp h := by rw [secExp_mul,exp_log x]
  rw [scalarCost,a,b,c,mul_pow,← mul_assoc,mul_right_comm]
  unfold curvPower
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (secExp_ne_zero _)),expTail_eq,expTail_eq (2/p*h)]
  unfold h
  ring

private theorem slotCurv_eq {p q A B X : ℝ} (a : 0 < A) (x : 0 < X) :
    slotRemainder p q A B X = slotCurv p q A B X * (X-A)^2 := by
  rw [slot_factor a x.le,curvPower_eq _ (div_pos x a),mul_left_comm (A^2),
    ← mul_pow,mul_sub,mul_div_cancel₀ _ a.ne',mul_one,slotCurv,add_mul,mul_assoc]

private theorem ratio_tendsto {ι : Type} {l : Filter ι} {p q A B : ι → ℝ}
    {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) (u : Tendsto p l (𝓝 P)) (v : Tendsto q l (𝓝 Q))
    (a : Tendsto A l (𝓝 1)) (b : Tendsto B l (𝓝 1)) :
    Tendsto (fun i => ratioFactor (p i) (q i) (A i) (B i)) l (𝓝 1) := by
  have l₁ := a.rpow ((tendsto_const_nhds (x := (2:ℝ))).div u hp.ne') (Or.inl one_ne_zero)
  have l₂ := b.rpow ((tendsto_const_nhds (x := (2:ℝ))).div v hq.ne') (Or.inl one_ne_zero)
  simpa only [one_rpow,one_pow,mul_one,div_one] using!
    ((l₁.mul l₂).div (a.pow 2) (by norm_num))

private theorem slot_tendsto {ι : Type} {l : Filter ι} {p q A B : ι → ℝ}
    {P Q : ℝ} (hp : 1 < P) (hq : 1 < Q) (u : Tendsto p l (𝓝 P)) (v : Tendsto q l (𝓝 Q))
    (a : Tendsto A l (𝓝 1)) (b : Tendsto B l (𝓝 1)) :
    Tendsto (fun i => lowerSlot (p i) (q i) (A i) (B i)) l (𝓝 (kappa P)) ∧
    Tendsto (fun i => upperSlot (p i) (q i) (A i) (B i)) l (𝓝 1) := by
  have i := zero_lt_one.trans hp
  have h := ratio_tendsto i (zero_lt_one.trans hq) u v a b
  have y : Tendsto (fun r => kappa (p r)) l (𝓝 (kappa P)) :=
    (tendsto_const_nhds.min (u.sub_const 1)).div u i.ne'
  have j := (h.const_sub 1).div u i.ne'
  simpa only [sub_self,zero_div,zero_add,one_mul] using!
    And.intro (j.add (h.mul y)) (j.add h)

private theorem power_tendsto {ι : Type} {l : Filter ι} {p A X : ι → ℝ}
    {P : ℝ} (hp : 1 < P) (u : Tendsto p l (𝓝 P)) (a : Tendsto A l (𝓝 1))
    (x : Tendsto X l (𝓝 1)) :
    Tendsto (fun i => secPower (p i) (A i) (X i)) l (𝓝 (2/P)) ∧
    Tendsto (fun i => curvPower (p i) (X i)) l (𝓝 (dq P)) := by
  have i := zero_lt_one.trans hp
  have z : Tendsto (fun j => (2:ℝ)/p j) l (𝓝 (2/P)) := tendsto_const_nhds.div u i.ne'
  have j := a.rpow z (Or.inl one_ne_zero)
  have h := (x.div a one_ne_zero).log (by norm_num)
  have f := x.log one_ne_zero
  rw [one_div_one,log_one] at h
  rw [log_one] at f
  constructor
  · have k := (((j.div a one_ne_zero).mul z).mul (secExp_cont.continuousAt.tendsto.comp
      (z.mul h))).div (secExp_cont.continuousAt.tendsto.comp h) (secExp_ne_zero _)
    simpa only [one_rpow,div_one,one_mul,mul_one,mul_zero,secExp,zero_mul,add_zero] using! k
  · have k := ((((tendsto_const_nhds (x := (4:ℝ))).div u i.ne').mul
      (expTail_cont.continuousAt.tendsto.comp (f.const_mul 2))).sub
        ((z.pow 2).mul (expTail_cont.continuousAt.tendsto.comp (z.mul f)))).div
          ((secExp_cont.continuousAt.tendsto.comp f).pow 2)
            (pow_ne_zero 2 (secExp_ne_zero _))
    simp only [mul_zero,show secExp 0 = 1 by simp [secExp],one_pow,div_one,
      show expTail 0 = 1/2 by simp [expTail]] at k
    convert k using 2
    · rfl
    unfold dq
    field_simp
    ring

private theorem curv_tendsto {ι : Type} {l : Filter ι} {p q A B X : ι → ℝ}
    {P Q : ℝ} (hp : 1 < P) (hq : 1 < Q) (u : Tendsto p l (𝓝 P)) (v : Tendsto q l (𝓝 Q))
    (a : Tendsto A l (𝓝 1)) (b : Tendsto B l (𝓝 1)) (x : Tendsto X l (𝓝 1)) :
    Tendsto (fun i => slotCurv (p i) (q i) (A i) (B i) (X i)) l (𝓝 (dq P)) := by
  have i := zero_lt_one.trans hp
  have h := ratio_tendsto i (zero_lt_one.trans hq) u v a b
  have z := x.div a one_ne_zero
  rw [one_div_one] at z
  have w := (power_tendsto hp u a z).2
  simpa only [sub_self,zero_div,zero_add,one_mul] using!
    ((h.const_sub 1).div u i.ne').add (h.mul w)

private def jointFilter {X : Type} [MeasurableSpace X] (μ : Measure X) : Filter (ℕ × X) :=
  Filter.bind atTop (fun i => Filter.map (Prod.mk i) (ae μ))

private theorem uniform_iff {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ × X → ℝ} {a : ℝ} :
    Tendsto f (jointFilter μ) (𝓝 a) ↔
      ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ x ∂μ, |f (i,x)-a| < ε := by
  rw [Metric.tendsto_nhds]
  simp only [jointFilter,eventually_bind,eventually_map,Real.dist_eq]

private theorem joint_index {X : Type} [MeasurableSpace X] (μ : Measure X) :
    Tendsto Prod.fst (jointFilter μ) atTop := by
  refine tendsto_atTop.2 fun i => ?_
  simp only [jointFilter,eventually_bind,eventually_map]
  exact (eventually_ge_atTop i).mono fun _ h => ae_of_all _ fun _ => h

private theorem joint_left :
    Tendsto (fun z : ℕ × Space n × Space n => (z.1,z.2.1))
      (jointFilter (baseMeasure n)) (jointFilter volume) := by
  intro s hs
  change ∀ᶠ i : ℕ in atTop, ∀ᵐ x ∂(volume : Measure (Space n)), (i,x) ∈ s at hs
  change ∀ᶠ i : ℕ in atTop, ∀ᵐ z ∂baseMeasure n, (i,z.1) ∈ s
  exact hs.mono fun _ h => Measure.quasiMeasurePreserving_fst.ae h

private theorem joint_right :
    Tendsto (fun z : ℕ × Space n × Space n => (z.1,z.2.2))
      (jointFilter (baseMeasure n)) (jointFilter volume) := by
  intro s hs
  change ∀ᶠ i : ℕ in atTop, ∀ᵐ x ∂(volume : Measure (Space n)), (i,x) ∈ s at hs
  change ∀ᶠ i : ℕ in atTop, ∀ᵐ z ∂baseMeasure n, (i,z.2) ∈ s
  exact hs.mono fun _ h => Measure.quasiMeasurePreserving_snd.ae h

private theorem error_uniform {ι : Type} {l : Filter ι} {p q A B : ι → ℝ}
    {P Q : ℝ} (hp : 1 < P) (hq : 1 < Q) (u : Tendsto p l (𝓝 P)) (v : Tendsto q l (𝓝 Q))
    (a : Tendsto A l (𝓝 1)) (b : Tendsto B l (𝓝 1)) :
    ∀ᶠ i in l, ∀ X ≥ 0,
      kappa P/2*(X-A i)^2 ≤ slotRemainder (p i) (q i) (A i) (B i) X ∧
      slotRemainder (p i) (q i) (A i) (B i) X ≤ 2*(X-A i)^2 := by
  obtain ⟨m,w⟩ := slot_tendsto hp hq u v a b
  filter_upwards [u.eventually_const_lt hp,a.eventually_const_lt zero_lt_one,
    b.eventually_const_lt zero_lt_one,m.eventually_const_lt (half_lt_self (kappa_pos hp)),
    w.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with i pi ai bi mi wi X x
  obtain ⟨j,k⟩ := slot_sandwich (q := q i) pi ai bi x
  exact ⟨(mul_le_mul_of_nonneg_right mi.le (sq_nonneg _)).trans j,
    k.trans (mul_le_mul_of_nonneg_right wi.le (sq_nonneg _))⟩

/-! ## Perturbation of a vanishing first variation

To compare a test in a moving squared norm with a fixed centered
law, multiply it by twice the ratio of the moving marginal to the
sum of both marginals. The squared norm for the sum is controlled.
The comparison loses only a Hellinger error, which is little-oh
of the square root of the weight.
-/

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

private def JointLaw (μ : Measure X) (ν : Measure Y) (proj : X → Y) (j : X → ℝ) (a : Y → ℝ) :=
  ∀ u : Y → ℝ, Integrable (fun y => u y*a y) ν →
    HasMass μ (fun x => u (proj x)*j x) (∫ y, u y*a y ∂ν)

private theorem JointLaw.sum {proj : X → Y} {j f : X → ℝ} {a m : Y → ℝ}
    (u : JointLaw μ ν proj j a) (v : JointLaw μ ν proj f m)
    (i : ∀ᵐ y ∂ν, 0 < a y) (k : ∀ᵐ y ∂ν, 0 < m y)
    (l : Integrable a ν) (_r : Integrable m ν)
    {w : Y → ℝ} (me : AEStronglyMeasurable w ν)
    (h : Integrable (fun y => w y*(a y+m y)) ν) :
    HasMass μ (fun x => w (proj x)*(j x+f x)) (∫ y, w y*(a y+m y) ∂ν) := by
  have z : Integrable (fun y => w y*a y) ν := h.abs.mono' (me.mul l.1) (by
    filter_upwards [i,k] with y iy ky
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos iy,abs_mul,abs_of_pos (add_pos iy ky)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ky.le) (abs_nonneg _))
  have t : Integrable (fun y => w y*m y) ν := (h.sub z).congr (ae_of_all _ fun y => by
    simp only [Pi.sub_apply,mul_add,add_sub_cancel_left])
  refine ((u _ z).add (v _ t)).change (fun x => (mul_add ..).symm) ?_
  simp_rw [mul_add]
  exact (integral_add z t).symm

private theorem signed_int {a w : Y → ℝ} (l : Integrable a ν) (p : ∀ᵐ y ∂ν, 0 < a y)
    (me : AEStronglyMeasurable w ν) (h : Integrable (fun y => w y^2*a y) ν) :
    Integrable (fun y => w y*a y) ν := by
  apply (h.add l).mono' (me.mul l.1)
  filter_upwards [p] with y hy
  change ‖w y*a y‖ ≤ w y^2*a y+a y
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hy]
  have b : |w y| ≤ w y^2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w y+1),sq_nonneg (w y-1)]
  exact (mul_le_mul_of_nonneg_right b hy.le).trans_eq (by ring)

private def commonTest (a m U : Y → ℝ) (y : Y) := U y*a y/(a y+m y)

private theorem common_data {a m U : Y → ℝ} (i : Integrable a ν) (j : Integrable m ν)
    (p : ∀ᵐ y ∂ν, 0 < a y) (q : ∀ᵐ y ∂ν, 0 < m y)
    (u : AEStronglyMeasurable U ν) (k : Integrable (fun y => U y^2*a y) ν) :
    let W := commonTest a m U
    AEStronglyMeasurable W ν ∧
    Integrable (fun y => W y^2*(a y+m y)) ν ∧
    (∫ y, W y^2*(a y+m y) ∂ν) ≤ ∫ y, U y^2*a y ∂ν := by
  intro W
  have b : ∀ᵐ y ∂ν, ‖W y^2*(a y+m y)‖ ≤ U y^2*a y := by
    filter_upwards [p,q] with y py qy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (add_pos py qy).le)]
    unfold W commonTest
    have h := add_pos py qy
    rw [div_pow,mul_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h)]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (U y)) (mul_pos py qy).le) h.le]
  have me : AEStronglyMeasurable W ν :=
    ((u.mul i.1).aemeasurable.div (i.1.add j.1).aemeasurable).aestronglyMeasurable
  have v : Integrable (fun y => W y^2*(a y+m y)) ν :=
    k.mono' (by simp only [sq]; exact (me.mul me).mul (i.1.add j.1)) b
  exact ⟨me,v,integral_mono_ae v k (b.mono fun _ h => (le_abs_self _).trans h)⟩

private theorem LawDiff.absolute {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ}
    (L : LawDiff μ T a f d) (p : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (i : ∀ r, Integrable (a r) μ) (j : Integrable f μ)
    (u : ∀ r, ∀ᵐ x ∂μ, 0 < a r x) (v : ∀ᵐ x ∂μ, 0 < f x)
    {F : ℕ → X → ℝ} {K : ℝ} (q : 0 < K)
    (h : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) μ ∧
      Integrable (fun x => F r x^2*(a r x+f x)) μ ∧
      (∫ x, F r x^2*(a r x+f x) ∂μ) ≤ K) :
    (∀ᶠ r in atTop, Integrable (fun x => |F r x| *|a r x-f x|) μ) ∧
    Tendsto (fun r => (∫ x, |F r x| *|a r x-f x| ∂μ)/√(T r)) atTop (𝓝 0) := by
  have B (c : ℝ) (pc : 0 < c) : ∀ᶠ r in atTop,
      Integrable (fun x => |F r x| *|a r x-f x|) μ ∧
      (∫ x, |F r x| *|a r x-f x| ∂μ)/√(T r) ≤
        c*K + (∫ x, hell (a r x) (f x) ∂μ)/T r/c := by
    filter_upwards [h] with r hr
    obtain ⟨m,z,b⟩ := hr
    have y := sqrt_pos.mpr (p r)
    have e := hell_int (i r) j (u r) v
    have w := (z.const_mul (c*√(T r))).add (e.const_mul (1/(c*√(T r))))
    have W : ∀ᵐ x ∂μ, ‖|F r x| *|a r x-f x|‖ ≤ c*√(T r)*(F r x^2*(a r x+f x)) +
        1/(c*√(T r))*hell (a r x) (f x) := by
      filter_upwards [u r,v] with x px qx
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |F r x| *|a r x-f x|)]
      exact hell_young px.le qx.le (mul_pos pc y) _
    have I := w.mono' (m.norm.mul ((i r).1.sub j.1).norm) W
    refine ⟨I,(div_le_iff₀ y).mpr ((integral_mono_ae I w
      (W.mono fun _ hx => (le_abs_self _).trans hx)).trans ?_)⟩
    simp only [Pi.add_apply]
    rw [integral_add (z.const_mul _) (e.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left b (mul_pos pc y).le) le_rfl).trans_eq ?_
    have pr := p r
    field_simp
    rw [sq_sqrt pr.le]
    ring
  refine ⟨(B 1 zero_lt_one).mono fun _ b => b.1,Metric.tendsto_nhds.mpr fun ε pe => ?_⟩
  let c := ε/2/K
  have pc : 0 < c := by unfold c; positivity
  have l := (L.hell_limit p t i j u v).div_const c
  rw [zero_div] at l
  filter_upwards [B c pc,l.eventually_lt_const (half_pos pe)] with r b k
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (integral_nonneg fun _ => by positivity) (sqrt_nonneg _))]
  have eq : c*K = ε/2 := div_mul_cancel₀ _ q.ne'
  exact b.2.trans_lt (by linarith only [k,eq])

private def NormBound (ν : Measure Y) (a U : ℕ → Y → ℝ) (K : ℝ) :=
  ∀ᶠ i in atTop, AEStronglyMeasurable (U i) ν ∧
    Integrable (fun y => U i y ^ 2*a i y) ν ∧ (∫ y, U i y ^ 2*a i y ∂ν) ≤ K

private theorem common_bound {a U : ℕ → Y → ℝ} {m : Y → ℝ} {K : ℝ}
    (i : ∀ r, Integrable (a r) ν) (j : Integrable m ν)
    (p : ∀ r, ∀ᵐ y ∂ν, 0 < a r y) (q : ∀ᵐ y ∂ν, 0 < m y)
    (u : NormBound ν a U K) :
    NormBound ν (fun r y => a r y + m y) (fun r => commonTest (a r) m (U r)) K := by
  filter_upwards [u] with r ur
  obtain ⟨e,h,l⟩ := common_data (i r) j (p r) q ur.1 ur.2.1
  exact ⟨e,h,l.trans ur.2.2⟩

private theorem JointLaw.transfer {proj : X → Y} {a U : ℕ → Y → ℝ} {m : Y → ℝ}
    {b : ℕ → X → ℝ} {f : X → ℝ} {K : ℝ}
    (P : Measure.QuasiMeasurePreserving proj μ ν)
    (A : ∀ r, JointLaw μ ν proj (b r) (a r)) (B : JointLaw μ ν proj f m)
    (i : ∀ r, Integrable (a r) ν) (j : Integrable m ν)
    (p : ∀ r, ∀ᵐ y ∂ν, 0 < a r y) (q : ∀ᵐ y ∂ν, 0 < m y)
    (u : NormBound ν (fun r y => a r y + m y) U K) :
    NormBound μ (fun r x => b r x + f x) (fun r x => U r (proj x)) K := by
  filter_upwards [u] with r ur
  obtain ⟨z,h,l⟩ := ur
  have k : AEStronglyMeasurable (fun y => U r y ^ 2) ν := by simp only [sq]; exact z.mul z
  have M := JointLaw.sum (A r) B (p r) q (i r) j k h
  exact ⟨z.comp_quasiMeasurePreserving P,M.1,M.2.le.trans l⟩

private theorem common_diff {a m U : ℝ} (h : 0 < a) (k : 0 < m) :
    |U-2*(U*a/(a+m))| *a = |U*a/(a+m)| *|a-m| := by
  have x : -(U-2*(U*a/(a+m)))*a = U*a/(a+m)*(a-m) := by
    field_simp
    ring
  simpa only [abs_mul,abs_neg,abs_of_pos h] using congrArg abs x

private theorem common_cancellation {proj : X → Y} {j f F : X → ℝ} {U a m : Y → ℝ}
    (A : JointLaw μ ν proj j a) (i : ∀ᵐ y ∂ν, 0 < a y) (k : ∀ᵐ y ∂ν, 0 < m y)
    (p : ∀ᵐ x ∂μ, 0 < j x) {C : ℝ} (c : 0 ≤ C)
    (b : ∀ᵐ x ∂μ, ‖F x‖ ≤ C)
    (u : Integrable (fun x => U (proj x)*F x*j x) μ)
    (v : Integrable (fun x => commonTest a m U (proj x)*F x*f x) μ)
    (z : (∫ x, commonTest a m U (proj x)*F x*f x ∂μ) = 0)
    (l : Integrable (fun y => |commonTest a m U y| *|a y-m y|) ν)
    (r : Integrable (fun x => |commonTest a m U (proj x)| *|j x-f x|) μ) :
    |∫ x, U (proj x)*F x*j x ∂μ| ≤ C*((∫ y, |commonTest a m U y| *|a y-m y| ∂ν) +
      2*(∫ x, |commonTest a m U (proj x)| *|j x-f x| ∂μ)) := by
  let W := commonTest a m U
  have I : HasMass μ (fun x => |U (proj x)-2*W (proj x)| *j x)
      (∫ y, |W y| *|a y-m y| ∂ν) := by
    have eq : (fun y => |U y-2*W y| *a y) =ᵐ[ν] (fun y => |W y| *|a y-m y|) :=
      (i.and k).mono fun _ t => common_diff t.1 t.2
    exact ⟨(A _ (l.congr eq.symm)).1,(A _ (l.congr eq.symm)).2.trans (integral_congr_ae eq)⟩
  have R : HasMass μ (fun x => |W (proj x)| *|j x-f x|)
      (∫ x, |W (proj x)| *|j x-f x| ∂μ) := ⟨r,rfl⟩
  have M := (I.add (R.scale 2)).scale C
  refine (le_trans (b := |∫ x, U (proj x)*F x*j x-2*(W (proj x)*F x*f x) ∂μ|) ?_
    (abs_integral_le_integral_abs.trans ((integral_mono_ae (u.sub (v.const_mul 2)).abs
      M.1 ?_).trans_eq M.2)))
  · rw [integral_sub u (v.const_mul 2),integral_const_mul,z,mul_zero,sub_zero]
  filter_upwards [p,b] with x px bx
  change |U (proj x)*F x*j x-2*(W (proj x)*F x*f x)| ≤ _
  rw [show U (proj x)*F x*j x-2*(W (proj x)*F x*f x) =
    F x*((U (proj x)-2*W (proj x))*j x+2*(W (proj x)*(j x-f x))) by ring,abs_mul]
  refine mul_le_mul bx ?_ (abs_nonneg _) c
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_of_pos px,abs_of_pos (show (0:ℝ) < 2 by norm_num),le_refl]

private theorem transfer_cancellation {proj : X → Y} {a U : ℕ → Y → ℝ} {m D : Y → ℝ}
    {b F : ℕ → X → ℝ} {f d : X → ℝ} {K : ℝ} {T : ℕ → ℝ}
    (P : Measure.QuasiMeasurePreserving proj μ ν)
    (A : ∀ r, JointLaw μ ν proj (b r) (a r)) (B : JointLaw μ ν proj f m)
    (i : ∀ r, Integrable (a r) ν) (j : Integrable m ν)
    (p : ∀ r, ∀ᵐ y ∂ν, 0 < a r y) (q : ∀ᵐ y ∂ν, 0 < m y)
    (i' : ∀ r, Integrable (b r) μ) (j' : Integrable f μ)
    (p' : ∀ r, ∀ᵐ x ∂μ, 0 < b r x) (q' : ∀ᵐ x ∂μ, 0 < f x)
    (L : LawDiff ν T a m D) (J : LawDiff μ T b f d)
    (w : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (k : 0 < K) (u : NormBound ν a U K) (h : TestFamily μ F)
    (z : ∀ᶠ r in atTop, HasMass μ (fun x => commonTest (a r) m (U r) (proj x)*F r x*f x) 0) :
    Tendsto (fun r => (∫ x, U r (proj x)*F r x*b r x ∂μ)/√(T r)) atTop (𝓝 0) := by
  have y := common_bound i j p q u
  obtain ⟨l,v⟩ := L.absolute w t i j p q k y
  obtain ⟨r,s⟩ := J.absolute w t i' j' p' q' k (JointLaw.transfer P A B i j p q y)
  obtain ⟨C,H⟩ := h
  have N := (v.add (s.const_mul 2)).const_mul |C|
  rw [mul_zero,add_zero,mul_zero] at N
  refine squeeze_zero_norm' ?_ N
  filter_upwards [u,l,r,z,H] with i₀ u₀ l₀ r₀ z₀ h₀
  have h₁ := signed_int (i i₀) (p i₀) u₀.1 u₀.2.1
  have h₂ := ((A i₀ _ h₁).1.bdd_mul h₀.1 h₀.2)
  have h₃ : Integrable (fun x => U i₀ (proj x)*F i₀ x*b i₀ x) μ :=
    h₂.congr (ae_of_all _ fun x => by ring)
  have g := common_cancellation (A i₀) (p i₀) q (p' i₀) (abs_nonneg C)
    (h₀.2.mono fun _ hx => hx.trans (le_abs_self C)) h₃ z₀.1 z₀.2 l₀ r₀
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right g (sqrt_nonneg (T i₀))).trans_eq
    (by ring)

end

private theorem first_law (o : value e m w = sharpConst e.toGlobal) :
    JointLaw (baseMeasure n) volume Prod.fst (prob e m w) m.val :=
  fun _ h => weighted_first o h

private theorem last_law (o : value e m w = sharpConst e.toGlobal) :
    JointLaw (baseMeasure n) volume Prod.snd (prob e m w) w.val :=
  fun _ h => weighted_last o h

private theorem positive_joint (d : BareExponents n) (a c : Density n) :
    ∀ᵐ z ∂baseMeasure n, 0 < prob d a c z :=
  ae_of_all _ fun _ => div_pos (exp_pos _) (sharpConst_pos _)

private def linearWeight (p q x y : ℝ) := (p-1)*x+q*y

private def linearProfile (p q : ℝ) (z : Triple) :=
  let L := linearWeight p q z.2.1 z.2.2
  (-(2*p))*exp (z.1*z.2.1/2)*L*secExp (z.1*L)

private def linearChange (p q : ℝ) (z : Triple × Triple) :=
  let t := z.1.1
  let a := z.1.2.1
  let b := z.1.2.2
  let h := z.2.1
  let x := z.2.2.1
  let y := z.2.2.2
  let L := linearWeight p q x y
  let d := a*x+b*y
  (-(2*a))*exp (h*x/2)*L*secExp (h*L) -
    (2*(p+t*a))*exp (h*x/2)*exp (h*L)*d*secExp (h*t*d)

private theorem linear_continuous (p q : ℝ) :
    Continuous (linearProfile p q) ∧ Continuous (linearChange p q) := by
  have := secExp_cont
  unfold linearProfile linearChange linearWeight
  constructor <;> fun_prop

private theorem linear_identity (p q h x y : ℝ) :
    h*linearProfile p q (h,x,y) =
      2*p*exp (h*x/2)*(1-exp (h*linearWeight p q x y)) := by
  rw [show 1-exp (h*linearWeight p q x y) =
      -(h*linearWeight p q x y*secExp (h*linearWeight p q x y)) by
    rw [secExp_mul,neg_sub]]
  unfold linearProfile
  dsimp only
  ring

private theorem linear_eq (p q x y h : ℝ) (l : h ≠ 0) :
    firstVariation p q (exp (x/2)) (exp (y/2)) =
      h * linearProfile (1/p) (1/q) (h,x/h,y/h) := by
  rw [linear_identity,mul_div_cancel₀ _ l]
  have j : ratioFactor p q (exp (x/2)) (exp (y/2)) =
      exp (h*linearWeight (1/p) (1/q) (x/h) (y/h)) := by
    rw [ratioFactor,Real.rpow_def_of_pos (exp_pos _),Real.rpow_def_of_pos (exp_pos _),
      log_exp,log_exp,sq,← exp_add,← exp_add,← exp_sub]
    congr 1
    unfold linearWeight
    simp only [mul_add h,← mul_assoc]
    field_simp
    ring
  rw [firstVariation,j]
  ring

private theorem linear_change_eq (p q t a b h x y : ℝ) (k : h ≠ 0) :
    linearProfile (p+t*a) (q+t*b) (h,x,y) = linearProfile p q (h,x,y) +
      t * linearChange p q ((t,a,b),h,x,y) := by
  apply mul_left_cancel₀ k
  rw [linear_identity,mul_add h,linear_identity,show h*linearWeight (p+t*a) (q+t*b) x y =
    h*linearWeight p q x y + h*t*(a*x+b*y) by unfold linearWeight; ring,exp_add]
  have j := secExp_mul (h*linearWeight p q x y)
  have i := secExp_mul (h*t*(a*x+b*y))
  rw [show exp (h*linearWeight p q x y) = _ from (eq_sub_iff_add_eq.mp j).symm,
    show exp (h*t*(a*x+b*y)) = _ from (eq_sub_iff_add_eq.mp i).symm]
  unfold linearChange
  dsimp only
  rw [(eq_sub_iff_add_eq.mp j).symm]
  ring

private def LinearApprox {X : Type} [MeasurableSpace X] (μ : Measure X)
    (T r : ℕ → ℝ) (A B : ℕ → X → ℝ) :=
  TestFamily μ A ∧ ∃ D : ℕ → X → ℝ, TestFamily μ D ∧
    ∀ i x, B i x = r i*(A i x + T i*D i x)

private theorem linear_approx {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T r p q : ℕ → ℝ} {P Q a b : ℝ} {U V : ℕ → X → ℝ}
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) (j : ∀ i, 0 < r i)
    (u : DiffSeq T (fun i => 1/p i) (1/P) a) (v : DiffSeq T (fun i => 1/q i) (1/Q) b)
    (w : CompactTests μ (fun i x => (r i,U i x/r i,V i x/r i))) :
    LinearApprox μ T r
      (fun i x => linearProfile (1/P) (1/Q) (r i,U i x/r i,V i x/r i))
      (fun i x => firstVariation (p i) (q i) (exp (U i x/2)) (exp (V i x/2))) := by
  let A := fun i => (1/p i-1/P)/T i
  let B := fun i => (1/q i-1/Q)/T i
  let Z := fun i x => (r i,U i x/r i,V i x/r i)
  have l : Tendsto (fun i => (T i,A i,B i)) atTop (𝓝 (0,a,b)) :=
    t.prodMk_nhds (Tendsto.prodMk_nhds u v)
  obtain ⟨f,h⟩ := linear_continuous (1/P) (1/Q)
  have C := (w.parameters h l (show Integrable (fun _ : X => (0:ℝ)) μ from integrable_zero _ _ _)).1
  refine ⟨w.apply f,fun i x => linearChange (1/P) (1/Q) ((T i,A i,B i),Z i x),C,?_⟩
  intro i x
  dsimp only
  rw [linear_eq _ _ _ _ (r i) (j i).ne']
  have a' : 1/P + T i*A i = 1/p i := by unfold A; rw [mul_div_cancel₀ _ (g i).ne',add_sub_cancel]
  have b' : 1/Q + T i*B i = 1/q i := by unfold B; rw [mul_div_cancel₀ _ (g i).ne',add_sub_cancel]
  rw [← a',← b',linear_change_eq _ _ _ _ _ _ _ _ (j i).ne']


section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem linear_bound {proj : X → Y} {a U : Y → ℝ} {j F : X → ℝ}
    (A : JointLaw μ ν proj j a) (i : Integrable a ν) (p : ∀ᵐ y ∂ν, 0 < a y)
    (m : (∫ y, a y ∂ν) = 1) (q : ∀ᵐ x ∂μ, 0 < j x)
    (u : AEStronglyMeasurable U ν) (k : Integrable (fun y => U y^2*a y) ν)
    {K C : ℝ} (l : (∫ y, U y^2*a y ∂ν) ≤ K)
    (f : AEStronglyMeasurable F μ) (h : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) :
    Integrable (fun x => U (proj x)*F x*j x) μ ∧
    |∫ x, U (proj x)*F x*j x ∂μ| ≤ |C| *(K+1) := by
  have a' := signed_int i p u k
  have a₁ : Integrable (fun y => |U y| *a y) ν := a'.abs.congr (p.mono fun y py => by
    simp only [abs_mul,abs_of_pos py])
  have z := (A _ a').1.bdd_mul f h
  have g : Integrable (fun x => U (proj x)*F x*j x) μ :=
    z.congr (ae_of_all _ fun x => by ring)
  have r := A _ a₁
  have e : (∫ y, |U y| *a y ∂ν) ≤ K+1 := by
    refine (integral_mono_ae a₁ (k.add i) ?_).trans ?_
    · filter_upwards [p] with y py
      have b : |U y| ≤ U y^2 + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (U y+1),sq_nonneg (U y-1)]
      exact (mul_le_mul_of_nonneg_right b py.le).trans_eq (by simp only [Pi.add_apply]; ring)
    · simp only [Pi.add_apply]
      rw [integral_add k i,m]
      exact add_le_add l le_rfl
  refine ⟨g,abs_integral_le_integral_abs.trans ((integral_mono_ae g.abs
    (r.1.const_mul |C|) ?_).trans ?_)⟩
  · filter_upwards [q,h] with x px hx
    rw [abs_mul,abs_mul,abs_of_pos px,mul_comm |U (proj x)|,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (mul_nonneg (abs_nonneg _) px.le)
  rw [integral_const_mul,r.2]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

private theorem small_first_variation
    {proj : X → Y} {a U : ℕ → Y → ℝ} {m D : Y → ℝ}
    {b F G : ℕ → X → ℝ} {f d : X → ℝ} {K : ℝ} {T r : ℕ → ℝ}
    (P : Measure.QuasiMeasurePreserving proj μ ν)
    (A : ∀ n, JointLaw μ ν proj (b n) (a n)) (B : JointLaw μ ν proj f m)
    (i : ∀ n, Integrable (a n) ν) (j : Integrable m ν) (y : ∀ n, (∫ z, a n z ∂ν) = 1)
    (p : ∀ n, ∀ᵐ z ∂ν, 0 < a n z) (q : ∀ᵐ z ∂ν, 0 < m z)
    (i' : ∀ n, Integrable (b n) μ) (j' : Integrable f μ)
    (p' : ∀ n, ∀ᵐ z ∂μ, 0 < b n z) (q' : ∀ᵐ z ∂μ, 0 < f z)
    (L : LawDiff ν T a m D) (J : LawDiff μ T b f d)
    (w : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) (l : ∀ i, 0 < r i)
    (k : 0 < K) (u : NormBound ν a U K) (h : LinearApprox μ T r F G)
    (z : ∀ᶠ n in atTop, HasMass μ (fun x =>
      commonTest (a n) m (U n) (proj x)*F n x*f x) 0) :
    (∀ᶠ n in atTop, Integrable (fun x => U n (proj x)*G n x*b n x) μ) ∧
    Tendsto (fun n => (∫ x, U n (proj x)*G n x*b n x ∂μ)/(r n*√(T n))) atTop (𝓝 0) := by
  obtain ⟨h₀,H,⟨C,h₁⟩,eq⟩ := h
  have v := transfer_cancellation P A B i j p q i' j' p' q' L J w t k u h₀ z
  let W := fun n => ∫ x, U n (proj x)*H n x*b n x ∂μ
  have a₁ : ∀ᶠ n in atTop, Integrable (fun x => U n (proj x)*H n x*b n x) μ ∧
      |W n| ≤ |C| *(K+1) := by
    filter_upwards [u,h₁] with n un hn
    exact linear_bound (A n) (i n) (p n) (y n) (p' n) un.1 un.2.1 un.2.2 hn.1 hn.2
  have a₂ : Tendsto (fun n => √(T n)*W n) atTop (𝓝 0) := by
    have g := t.sqrt.mul_const (|C| *(K+1))
    rw [sqrt_zero,zero_mul] at g
    refine squeeze_zero_norm' ?_ g
    filter_upwards [a₁] with n hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn.2 (sqrt_nonneg _)
  have m' : ∀ᶠ n in atTop, HasMass μ (fun x => U n (proj x)*G n x*b n x)
      (r n*((∫ x, U n (proj x)*F n x*b n x ∂μ)+T n*W n)) := by
    filter_upwards [u,a₁,h₀.event] with n un hn fn'
    obtain ⟨me,M,mh⟩ := fn'
    have I := (linear_bound (A n) (i n) (p n) (y n) (p' n) un.1 un.2.1 un.2.2 me mh).1
    have m₁ : HasMass μ (fun x => U n (proj x)*F n x*b n x)
        (∫ x, U n (proj x)*F n x*b n x ∂μ) := ⟨I,rfl⟩
    have m₂ : HasMass μ (fun x => U n (proj x)*H n x*b n x) (W n) := ⟨hn.1,rfl⟩
    exact ((m₁.add (m₂.scale (T n))).scale (r n)).change (fun x => by rw [eq]; ring) rfl
  have g := v.add a₂
  rw [add_zero] at g
  refine ⟨m'.mono fun _ h => h.1,g.congr' ?_⟩
  filter_upwards [m'] with n hn
  rw [hn.2,mul_div_mul_left _ _ (l n).ne',add_div]
  have i₀ := sqrt_pos.mpr (w n)
  have b' : T n*W n/√(T n) = √(T n)*W n := by
    rw [div_eq_iff i₀.ne',mul_right_comm,← sq,sq_sqrt (w n).le]
  exact congrArg (_ + ·) b'.symm


private theorem reference_stationary {proj : X → Y} {m M U a : Y → ℝ} {f F L : X → ℝ}
    (J : JointLaw μ ν proj f m) (J' : JointLaw μ ν proj F M)
    (p : ∀ y, 0 < a y) (q : ∀ y, a y^2*m y = M y)
    (k : Integrable (fun y => U y*a y*m y) ν)
    (d : ℝ) (l : ∀ x, L x*f x = d * (a (proj x)*f x - F x/a (proj x))) :
    HasMass μ (fun x => U (proj x)*L x*f x) 0 := by
  have h := J _ k
  have r (y : Y) : U y/a y*M y = U y*a y*m y := by
    rw [← q y]
    have b := p y
    field_simp
  have v : Integrable (fun y => U y/a y*M y) ν := k.congr (ae_of_all _ fun y => (r y).symm)
  have w := J' _ v
  refine ((h.sub w).scale d).change (fun x => ?_) ?_
  · rw [mul_assoc (U (proj x)) (L x),l]
    ring
  simp only [r,sub_self,mul_zero]

private theorem linear_identity_density (p q r u v x y : ℝ)
    (s : exp (1/p*u+1/q*v)*x = y) (l : 0 < r) :
    linearProfile (1/p) (1/q) (r,u/r,v/r)*x =
      (2/p/r)*(exp (u/2)*x-y/exp (u/2)) := by
  apply mul_left_cancel₀ l.ne'
  rw [← mul_assoc,linear_identity,mul_div_cancel₀ _ l.ne',← mul_assoc,
    mul_div_cancel₀ _ l.ne',← s]
  have j : exp (u/2) * exp (r*linearWeight (1/p) (1/q) (u/r) (v/r)) =
      exp (1/p*u+1/q*v) / exp (u/2) := by
    rw [← exp_add,← exp_sub]
    congr 1
    unfold linearWeight
    field_simp
    ring
  rw [show exp (1/p*u+1/q*v)*x/exp (u/2) = exp (1/p*u+1/q*v)/exp (u/2)*x by ring,← j]
  ring

end

private def shiftRoot (m : Density n) (v : Space n) (r : ℝ) (x : Space n) :=
  exp (movingLog m v r x/2)

private theorem shiftRoot_sq (C : Center e m w) (v x : Space n) (r : ℝ) :
    (shiftRoot m v r x)^2*m.val x = (shifted m (-(r • v))).val x := by
  have y (x) : 0 < (shifted m (-(r • v))).val x := Center.pm C (x+_)
  rw [shiftRoot,sq,← exp_add,add_halves,movingLog,scale_exp (Center.pm C) y,
    div_mul_cancel₀ _ (Center.pm C x).ne']

private theorem shiftRoot_test (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) (r : ℝ) : BTest volume (shiftRoot m v r) := by
  obtain ⟨K,_,b⟩ := moving_bdd C o hv
  have l := (b r).1
  refine ⟨((l.div_const _).rexp).aestronglyMeasurable,exp (K*|r|/2),?_⟩
  filter_upwards [(b r).2.1] with x hx
  rw [shiftRoot,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans hx) zero_le_two)

private theorem common_integral {a U : ℕ → Space n → ℝ} {K : ℝ}
    (A : ℕ → Density n) (l : ∀ i, a i = (A i).val)
    (m : Density n) (u : NormBound volume a U K) :
    ∀ᶠ i in atTop, Integrable (fun x => commonTest (a i) m.val (U i) x*m.val x) := by
  have k := common_bound (fun i => l i ▸ (A i).int) m.int (fun i => l i ▸ (A i).pos) m.pos u
  filter_upwards [k] with i hi
  have p : ∀ᵐ x, 0 < a i x := l i ▸ (A i).pos
  apply signed_int m.int m.pos hi.1
  refine hi.2.1.mono' (by simp only [sq]; exact (hi.1.mul hi.1).mul m.int.1) ?_
  filter_upwards [p,m.pos] with x px mx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) mx.le)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left px.le) (sq_nonneg _)

private theorem stationary_left (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {r : ℝ} (p : 0 < r)
    {U : Space n → ℝ} (u : Integrable (fun x => U x*m.val x)) :
    HasMass (baseMeasure n) (fun z =>
      U z.1*linearProfile (1/e.p) (1/e.q) (logPoint m w v r z)*prob e m w z) 0 := by
  have k := (shiftRoot_test C o hv r).mul_int u
  have a : Integrable (fun x => U x*shiftRoot m v r x*m.val x) :=
    k.congr (ae_of_all _ fun _ => by ring)
  have t := translated_optimum o m w (Center.opt C) (-(r • v))
  refine reference_stationary (first_law (Center.opt C)) (first_law t) (fun _ => exp_pos _)
    (fun x => shiftRoot_sq C v x r) a (2/e.p/r) (fun z => ?_)
  exact linear_identity_density e.p e.q r (movingLog m v r z.1) (movingLog w v r z.2)
    _ _ (joint_scale _ _ _ _ _ z) p

private def logPointR (m w : Density n) (v : Space n) (r : ℝ) (z : Space n × Space n) :=
  (r,scaledLog w v r z.2,scaledLog m v r z.1)

private theorem stationary_right (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) {r : ℝ} (p : 0 < r)
    {U : Space n → ℝ} (u : Integrable (fun x => U x*w.val x)) :
    HasMass (baseMeasure n) (fun z =>
      U z.2*linearProfile (1/e.q) (1/e.p) (logPointR m w v r z)*prob e m w z) 0 := by
  have C' := swap_center C
  have k := (shiftRoot_test C' ⟨o.2,o.1⟩ hv r).mul_int u
  have a : Integrable (fun x => U x*shiftRoot w v r x*w.val x) :=
    k.congr (ae_of_all _ fun _ => by ring)
  have t := translated_optimum o m w (Center.opt C) (-(r • v))
  refine reference_stationary (last_law (Center.opt C)) (last_law t) (fun _ => exp_pos _)
    (fun x => shiftRoot_sq C' v x r) a (2/e.q/r) (fun z => ?_)
  refine linear_identity_density e.q e.p r (movingLog w v r z.2) (movingLog m v r z.1) _ _ ?_ p
  rw [add_comm]
  exact joint_scale _ _ _ _ _ z

private theorem reverse_compact {V : ℕ → Space n} {r : ℕ → ℝ}
    (h : CompactTests (baseMeasure n) (fun i => logPoint m w (V i) (r i))) :
    CompactTests (baseMeasure n) (fun i => logPointR m w (V i) (r i)) := by
  let G : Triple → Triple := fun z => (z.1,z.2.2,z.2.1)
  have g : Continuous G := continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
  obtain ⟨S,k,b⟩ := h
  refine ⟨G '' S,k.image g,?_⟩
  filter_upwards [b] with i hi
  exact ⟨g.measurable.comp hi.1,hi.2.mono fun _ x => mem_image_of_mem G x⟩

private def gradL (e : BareExponents n) (m w : Density n) (v : Space n) (r : ℝ)
    (z : Space n × Space n) :=
  firstVariation e.p e.q (shiftRoot m v r z.1) (shiftRoot w v r z.2)

private def gradR (e : BareExponents n) (m w : Density n) (v : Space n) (r : ℝ)
    (z : Space n × Space n) :=
  firstVariation e.q e.p (shiftRoot w v r z.2) (shiftRoot m v r z.1)

private def GradSmall (T r : ℕ → ℝ) (G : ℕ → Space n × Space n → ℝ) :=
  (∀ᶠ i in atTop, Integrable (G i) (baseMeasure n)) ∧
    Tendsto (fun i => (∫ z, G i z ∂baseMeasure n)/(r i * √(T i))) atTop (𝓝 0)

set_option maxHeartbeats 1800000 in
private theorem gradient_small {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {U W : ℕ → Space n → ℝ} {K : ℝ} (q : 0 < K)
    (u : NormBound volume (fun i => (a i).val) U K)
    (v : NormBound volume (fun i => (c i).val) W K) :
    GradSmall (totalWeight ∘ E) r (fun i x => U i x.1*gradL (E i) m w (V i) (r i) x*
      prob (E i) (a i) (c i) x) ∧
    GradSmall (totalWeight ∘ E) r (fun i x => W i x.2*gradR (E i) m w (V i) (r i) x*
      prob (E i) (a i) (c i) x) := by
  obtain ⟨_,_,x,y⟩ := split_diff h g l
  obtain ⟨C,_,_,s,A,B,J⟩ := H
  have r₁ := compact_log C o k p z
  have l₁ := linear_approx (X := Space n × Space n) (μ := baseMeasure n) (T := totalWeight ∘ E)
    (p := fun i => (E i).p) (q := fun i => (E i).q) (P := e.p) (Q := e.q)
    (U := fun i x => movingLog m (V i) (r i) x.1)
    (V := fun i x => movingLog w (V i) (r i) x.2) g t p x y r₁
  have l₂ := linear_approx (X := Space n × Space n) (μ := baseMeasure n) (T := totalWeight ∘ E)
    (p := fun i => (E i).q) (q := fun i => (E i).p) (P := e.q) (Q := e.p)
    (U := fun i x => movingLog w (V i) (r i) x.2)
    (V := fun i x => movingLog m (V i) (r i) x.1) g t p y x (reverse_compact r₁)
  constructor
  · refine small_first_variation (μ := baseMeasure n) (ν := volume) (T := totalWeight ∘ E)
      Measure.quasiMeasurePreserving_fst
      (fun i => first_law (s i)) (first_law (Center.opt C)) (fun i => (a i).int) m.int
      (fun i => (a i).mass) (fun i => (a i).pos) m.pos (fun i => (prob_integral _ _ _).1)
      (prob_integral _ _ _).1 (fun i => positive_joint _ _ _) (positive_joint _ _ _)
      A J g t p q u l₁ ?_
    filter_upwards [common_integral a (fun _ => rfl) m u] with i hi
    exact stationary_left C o (k i) (p i) hi
  · refine small_first_variation (μ := baseMeasure n) (ν := volume) (T := totalWeight ∘ E)
      Measure.quasiMeasurePreserving_snd
      (fun i => last_law (s i)) (last_law (Center.opt C)) (fun i => (c i).int) w.int
      (fun i => (c i).mass) (fun i => (c i).pos) w.pos (fun i => (prob_integral _ _ _).1)
      (prob_integral _ _ _).1 (fun i => positive_joint _ _ _) (positive_joint _ _ _)
      B J g t p q v l₂ ?_
    filter_upwards [common_integral c (fun _ => rfl) w v] with i hi
    exact stationary_right C o (k i) (p i) hi

private theorem GradSmall.add {T r : ℕ → ℝ} {G H : ℕ → Space n × Space n → ℝ}
    (u : GradSmall T r G) (v : GradSmall T r H) :
    GradSmall T r (fun i x => G i x + H i x) := by
  have j := u.2.add v.2
  rw [add_zero] at j
  refine ⟨(u.1.and v.1).mono (fun _ a => a.1.add a.2),j.congr' ?_⟩
  filter_upwards [u.1,v.1] with i a b
  rw [integral_add a b,add_div]

local notation "𝑻𝑹[" m "," v "," r "]" =>
  (fun x => exp ((log (m (x+ -(r • v))) - log (m x))/2))
local notation "𝑮𝑹[" p "," q "," A "," B "]" =>
  (2/p*A*(1-A^(2/p)*B^(2/q)/A^2))

set_option maxHeartbeats 1300000 in
/-- At the translated unweighted profile the gradient of the
mass-corrected energy is little-oh of the translation length times
the square root of the total weight. The two tests can depend on
the weights and can be arbitrary in the moving unit balls. -/
theorem bare_theorem_5_joint_shift_gradient {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧
    (∀ i, IsBareExtremal (E i) (fun x => a i x ^ (1/(E i).p))
      (fun x => c i x ^ (1/(E i).q)) ∧ (∫ x in Metric.closedBall 0 1, a i x) = 1/2) ∧
    ∀ (V : ℕ → EuclideanSpace ℝ (Fin n)), (∀ i, ‖V i‖ = 1) →
    ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
    ∀ U W : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᶠ i in atTop, AEStronglyMeasurable (U i) volume ∧
        Integrable (fun x => U i x^2*a i x) ∧ (∫ x, U i x^2*a i x) ≤ 1) →
      (∀ᶠ i in atTop, AEStronglyMeasurable (W i) volume ∧
        Integrable (fun x => W i x^2*c i x) ∧ (∫ x, W i x^2*c i x) ≤ 1) →
      let A := fun i => 𝑻𝑹[m,V i,r i]
      let B := fun i => 𝑻𝑹[w,V i,r i]
      let G := fun (i : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
        (U i z.1*𝑮𝑹[(E i).p,(E i).q,A i z.1,B i z.2] +
        W i z.2*𝑮𝑹[(E i).q,(E i).p,B i z.2,A i z.1])*𝑱[n,E i,a i,c i] z
      (∀ᶠ i in atTop, Integrable (G i) (volume.prod volume)) ∧
      Tendsto (fun i => (∫ z, G i z ∂volume.prod volume)/
        (r i * √((E i).β+(E i).γ))) atTop (𝓝 0) := by
  obtain ⟨m,w,a,c,d,f,H⟩ := laws_exist (E := E) o h g t l
  refine ⟨m.val,w.val,fun i => (a i).val,fun i => (c i).val,?_,H.2.1.2.2,?_,?_⟩
  · exact (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value (Center.opt H.1))
  · exact fun i => ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (H.2.2.2.1 i)),(H.2.2.1 i).2.2⟩
  intro V k r p z U W u v
  obtain ⟨x,y⟩ := gradient_small (U := U) (W := W) o H h g t l k p z zero_lt_one u v
  simp only [BareBridge.sharpSWConstant_eq_global_sharp,add_mul]
  exact x.add y

private theorem shiftRoot_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun x : ℕ × Space n => shiftRoot m (V x.1) (r x.1) x.2)
      (jointFilter volume) (𝓝 1) := by
  obtain ⟨M,b⟩ := exp_log_family C o k p z (1/2)
  have y := z.const_mul M
  rw [mul_zero] at y
  refine uniform_iff.mpr fun ε pe => ?_
  filter_upwards [b,y.eventually_lt_const pe] with i bi yi
  filter_upwards [bi.2] with x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (p i),div_le_iff₀ (p i),one_div,
    inv_mul_eq_div] at hx
  exact hx.trans_lt yi

private theorem shiftRoot_range (C : Center e m w) (o : IsUnweightedSymmetric e)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ᵐ x, shiftRoot m (V i) (r i) x ∈ Icc (1/2:ℝ) 2 := by
  have s := shiftRoot_limit C o k p z
  have z' : ∀ᶠ y in jointFilter (volume : Measure (Space n)),
      shiftRoot m (V y.1) (r y.1) y.2 ∈ Icc (1/2:ℝ) 2 := by
    filter_upwards [s.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
      s.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with x a q
    exact ⟨a.le,q.le⟩
  exact z'

/-! ## Energy in relative coordinates -/

private def energy (e : BareExponents n) (m w : Density n) (X Y : Space n → ℝ) :=
  (coordMass m X-1)/e.p + (coordMass w Y-1)/e.q - (relativeValue e m w X Y-1)

private def energyTerm (p q X Y : ℝ) :=
  (X^2-1)/p + (Y^2-1)/q - (X^(2/p)*Y^(2/q)-1)

private theorem energy_mass (o : value e m w = sharpConst e.toGlobal)
    {X Y : Space n → ℝ} (x : Coord m X) (y : Coord w Y) :
    HasMass (baseMeasure n) (fun z => energyTerm e.p e.q (X z.1) (Y z.2)*prob e m w z)
      (energy e m w X Y) := by
  have u := weighted_first o (u := fun t => X t^2) x.2.2
  have v := weighted_last o (u := fun t => Y t^2) y.2.2
  have k : HasMass (baseMeasure n) (prob e m w) 1 :=
    ⟨(prob_integral _ _ _).1,prob_unit o⟩
  have l := (relative_pairing e x y).1
  refine ((((u.sub k).scale (1/e.p)).add ((v.sub k).scale (1/e.q))).sub
    (l.sub k)).change (fun z => ?_) ?_
  · unfold energyTerm
    ring
  unfold energy coordMass
  ring

private theorem shiftRoot_coord (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (k : ‖v‖ = 1) (r : ℝ) (a : Density n) :
    Coord a (shiftRoot m v r) := by
  have u := shiftRoot_test C o k r
  exact ⟨u.1,ae_of_all _ fun _ => (exp_pos _).le,u.square.int_mul a.int⟩

private theorem energy_identity (p q x y : ℝ) :
    energyTerm p q (exp (x/2)) (exp (y/2)) = tiltDefect (1/p) (1/q) x y := by
  have g (p x : ℝ) : exp (x/2) ^ (2/p) = exp (1/p*x) := by
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp]
    congr 1
    ring
  rw [energyTerm,g,g,sq,sq,← exp_add,← exp_add,add_halves,add_halves,← exp_add]
  unfold tiltDefect
  ring

private theorem energy_shift {d : BareExponents n} {a c : Density n}
    (j : value d a c = sharpConst d.toGlobal) (C : Center e m w)
    (o : IsUnweightedSymmetric e) {v : Space n} (k : ‖v‖ = 1) (r : ℝ) :
    energy d a c (shiftRoot m v r) (shiftRoot w v r) = referenceEnergy d a c m w v r := by
  have f := energy_mass j (shiftRoot_coord C o k r a)
    (shiftRoot_coord (swap_center C) ⟨o.2,o.1⟩ k r c)
  exact f.2.symm.trans (integral_congr_ae (ae_of_all _ fun z =>
    congrArg (· * prob d a c z) (energy_identity d.p d.q (movingLog m v r z.1)
      (movingLog w v r z.2))))

private def jointRatio (p q A B : ℝ) := A^(2/p)*B^(2/q)

private theorem product_split {p q A B U V : ℝ} (a : 0 < A) (b : 0 < B)
    (u : 0 ≤ U) (v : 0 ≤ V) :
    energyTerm p q (A*U) (B*V) - energyTerm p q A B -
      ((A*U-A)*firstVariation p q A B + (B*V-B)*firstVariation q p B A) =
    jointRatio p q A B * energyTerm p q U V +
      (A^2-jointRatio p q A B)*((U-1)^2/p) + (B^2-jointRatio p q A B)*((V-1)^2/q) := by
  have k (p q A B U : ℝ) (h : 0 < A) :
      (A*U-A)*firstVariation p q A B = 2/p*(U-1)*(A^2-jointRatio p q A B) := by
    have x : A^2*(1-ratioFactor p q A B) = A^2-jointRatio p q A B := by
      rw [mul_sub,mul_one,ratioFactor,mul_div_cancel₀ _ (sq_pos_of_pos h).ne']
      rfl
    rw [← x,firstVariation]
    ring
  rw [k p q A B U a,k q p B A V b]
  unfold energyTerm jointRatio
  rw [Real.mul_rpow a.le u,Real.mul_rpow b.le v]
  ring

private def gapCost (m : Density n) (U : Space n → ℝ) :=
  ∫ x, (U x - 1)^2*m.val x

private theorem unit_coord (m : Density n) : Coord m (fun _ => 1) :=
  ⟨aestronglyMeasurable_const,ae_of_all _ fun _ => zero_le_one,by simpa using m.int⟩

private def scaledAbs (U : Space n → ℝ) (d : ℝ) (x : Space n) := |U x-1|/d

private theorem scaled_coord {U : Space n → ℝ} {d : ℝ} (u : Coord m U) (p : 0 < d) :
    Coord m (scaledAbs U d) ∧ coordMass m (scaledAbs U d) = gapCost m U / d^2 := by
  refine ⟨residual_coord u (unit_coord m) p,?_⟩
  simp only [coordMass,scaledAbs,gapCost,div_pow,sq_abs,div_mul_eq_mul_div,integral_div]

private theorem gap_int {U : Space n → ℝ} (u : Coord m U) :
    Integrable (fun x => (U x-1)^2*m.val x) := by
  simpa only [scaledAbs,div_one,sq_abs] using (scaled_coord u zero_lt_one).1.2.2

private theorem gap_nonneg (m : Density n) (U : Space n → ℝ) : 0 ≤ gapCost m U :=
  integral_nonneg_of_ae (m.pos.mono fun _ p => mul_nonneg (sq_nonneg _) p.le)

private theorem gap_control {U : Space n → ℝ} {d : ℝ} (u : Coord m U) (p : 0 < d)
    (j : gapCost m U ≤ d^2) : coordMass m (scaledAbs U d) ≤ 1 :=
  (scaled_coord u p).2.le.trans ((div_le_one (sq_pos_of_pos p)).mpr j)

private def totalControl (e : BareExponents n) (U V : Space n → ℝ) (d : ℝ)
    (z : Space n × Space n) :=
  control (2/e.p) (2/e.q) (scaledAbs U d z.1) (scaledAbs V d z.2)

private theorem gap_majorant (o : value e m w = sharpConst e.toGlobal)
    {U V : Space n → ℝ} (u : Coord m U) (v : Coord w V)
    {d : ℝ} (p : 0 < d) (i : gapCost m U ≤ d^2) (j : gapCost w V ≤ d^2) :
    Integrable (fun z => totalControl e U V d z * prob e m w z) (baseMeasure n) ∧
    (∫ z, totalControl e U V d z * prob e m w z ∂baseMeasure n) ≤ 3 :=
  control_mass o (scaled_coord u p).1 (scaled_coord v p).1
    (gap_control u p i) (gap_control v p j)

private theorem abs_energy {p q U V : ℝ} (h : 1 < p) (k : 1 < q)
    (u : 0 ≤ U) (v : 0 ≤ V) :
    |energyTerm p q U V| ≤ (U-1)^2 + (V-1)^2 + |(U^(2/p)-1)*(V^(2/q)-1)| := by
  have x := scalar_sandwich h u
  have y := scalar_sandwich k v
  rw [show energyTerm p q U V = scalarCost p U + scalarCost q V -
      (U^(2/p)-1)*(V^(2/q)-1) by unfold energyTerm scalarCost; ring]
  have i := (mul_nonneg (kappa_pos h).le (sq_nonneg _)).trans x.1
  have j := (mul_nonneg (kappa_pos k).le (sq_nonneg _)).trans y.1
  rw [sub_eq_add_neg (scalarCost p U + scalarCost q V)]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_neg _).le)
  rw [abs_of_nonneg (add_nonneg i j)]
  exact add_le_add x.2 y.2

private theorem energy_majorant {η : ℝ} (q : 0 < η) :
    ∃ K > 0, ∃ D > 0, ∀ d ∈ Ioo (0:ℝ) D, ∀ e : BareExponents n, powerRange e η →
      ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      (|energyTerm e.p e.q U V| + (U-1)^2/e.p + (V-1)^2/e.q)/d^2 ≤
        3*control (2/e.p) (2/e.q) (|U-1|/d) (|V-1|/d) + K := by
  obtain ⟨K,h,D,k,g⟩ := mixed_uniform zero_lt_one q
  refine ⟨K,h,D,k,?_⟩
  rintro d hd e ⟨x,y,X,Y,b⟩ U V u v
  have a : (1:ℝ) ∈ Icc (1/2:ℝ) 2 := by constructor <;> norm_num
  have j := g _ hd _ _ x y X Y b _ _ _ _ u v a a
  rw [one_rpow,one_rpow,one_mul] at j
  have i := abs_energy e.hp e.hq u v
  have l := div_le_self (sq_nonneg (U-1)) e.hp.le
  have r := div_le_self (sq_nonneg (V-1)) e.hq.le
  have t : ((U-1)^2+(V-1)^2)/d^2 ≤ control (2/e.p) (2/e.q) (|U-1|/d) (|V-1|/d) := by
    unfold control
    rw [div_pow,div_pow,sq_abs,sq_abs,add_div]
    have z := hd.1
    exact le_add_of_nonneg_right (by positivity)
  have s := div_le_div_of_nonneg_right (add_le_add (add_le_add i l) r) (sq_nonneg d)
  simp only [add_div] at s t ⊢
  linarith only [s,t,j]

private def energyError (e : BareExponents n) (A B U V : ℝ) :=
  (jointRatio e.p e.q A B-1)*energyTerm e.p e.q U V +
    (A^2-jointRatio e.p e.q A B)*((U-1)^2/e.p) +
    (B^2-jointRatio e.p e.q A B)*((V-1)^2/e.q)

private def factorError (e : BareExponents n) (A B : ℝ) :=
  |jointRatio e.p e.q A B-1| + |A^2-jointRatio e.p e.q A B| +
    |B^2-jointRatio e.p e.q A B|

private theorem energy_error_bound (e : BareExponents n) (A B U V : ℝ) :
    |energyError e A B U V| ≤ factorError e A B *
      (|energyTerm e.p e.q U V| + (U-1)^2/e.p + (V-1)^2/e.q) := by
  have i := div_nonneg (sq_nonneg (U-1)) e.p_pos.le
  have j := div_nonneg (sq_nonneg (V-1)) e.q_pos.le
  unfold energyError
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg i,abs_of_nonneg j,mul_add,mul_add]
  have L := abs_nonneg (jointRatio e.p e.q A B-1)
  have M := abs_nonneg (A^2-jointRatio e.p e.q A B)
  have N := abs_nonneg (B^2-jointRatio e.p e.q A B)
  unfold factorError
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right M).trans
      (le_add_of_nonneg_right N)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left L).trans (le_add_of_nonneg_right N)) i))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg L M)) j)

private theorem power_limits (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    Tendsto (fun i => 2/(E i).p) atTop (𝓝 (2/e.p)) ∧
    Tendsto (fun i => 2/(E i).q) atTop (𝓝 (2/e.q)) := by
  have f := coord_limit o h t
  have a : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := f.fst_nhds
  have b : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := f.snd_nhds.fst_nhds
  simpa only [mul_one_div] using! And.intro (a.const_mul 2) (b.const_mul 2)

private theorem factor_limit_shift (C : Center e m w) (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun x : ℕ × Space n × Space n =>
      factorError (E x.1) (shiftRoot m (V x.1) (r x.1) x.2.1)
        (shiftRoot w (V x.1) (r x.1) x.2.2)) (jointFilter (baseMeasure n)) (𝓝 0) := by
  obtain ⟨f,g⟩ := power_limits o h t
  have a := (shiftRoot_limit C o k p z).comp joint_left
  have b := (shiftRoot_limit (swap_center C) ⟨o.2,o.1⟩ k p z).comp joint_right
  have l := (a.rpow (f.comp (joint_index _)) (Or.inl one_ne_zero)).mul
    (b.rpow (g.comp (joint_index _)) (Or.inl one_ne_zero))
  simp only [one_rpow,mul_one] at l
  have w := (((l.sub_const 1).abs).add (((a.pow 2).sub l).abs)).add
    (((b.pow 2).sub l).abs)
  simpa only [one_pow,sub_self,abs_zero,add_zero] using! w

private theorem factor_nonneg (e : BareExponents n) (A B : ℝ) :
    0 ≤ factorError e A B := by unfold factorError; positivity

private theorem product_split_error {A B U V : ℝ} (a : 0 < A) (b : 0 < B)
    (u : 0 ≤ U) (v : 0 ≤ V) :
    energyTerm e.p e.q (A*U) (B*V) - energyTerm e.p e.q A B -
      ((A*U-A)*firstVariation e.p e.q A B + (B*V-B)*firstVariation e.q e.p B A) -
      energyTerm e.p e.q U V = energyError e A B U V := by
  rw [product_split a b u v,energyError]
  ring

private def transportError (e : BareExponents n) (a c : Density n)
    (A B U V : Space n → ℝ) (z : Space n × Space n) :=
  energyError e (A z.1) (B z.2) (U z.1) (V z.2)*prob e a c z

private def displacementRatio (A U : Space n → ℝ) (d : ℝ) (x : Space n) :=
  (A x*U x-A x)/d

private def linearTerm (e : BareExponents n) (a c : Density n)
    (A B U V : Space n → ℝ) (d : ℝ) (z : Space n × Space n) :=
  displacementRatio A U d z.1 * firstVariation e.p e.q (A z.1) (B z.2) * prob e a c z +
    displacementRatio B V d z.2 * firstVariation e.q e.p (B z.2) (A z.1) * prob e a c z

private theorem product_coord {A U : Space n → ℝ} (a : Coord m A) (u : Coord m U)
    (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) : Coord m (A * U) := by
  refine ⟨a.1.mul u.1,(a.2.1.and u.2.1).mono fun _ h => mul_nonneg h.1 h.2,
    (u.2.2.const_mul 4).mono' ?_ ?_⟩
  · simp only [sq]
    exact ((a.1.mul u.1).mul (a.1.mul u.1)).mul m.int.1
  filter_upwards [m.pos,a.2.1,k] with x mx ax kx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) mx.le),Pi.mul_apply,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [ax,kx.2]) (mul_nonneg (sq_nonneg _) mx.le)

private theorem displacement_bound {A U : Space n → ℝ} (a : Coord m A) (u : Coord m U)
    (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) {d : ℝ} (p : 0 < d) (j : gapCost m U ≤ d^2) :
    AEStronglyMeasurable (displacementRatio A U d) volume ∧
    Integrable (fun x => displacementRatio A U d x^2*m.val x) ∧
    (∫ x, displacementRatio A U d x^2*m.val x) ≤ 4 := by
  have b : AEStronglyMeasurable (displacementRatio A U d) volume :=
    (((a.1.mul u.1).sub a.1).aemeasurable.div_const d).aestronglyMeasurable
  have w : ∀ᵐ x, ‖displacementRatio A U d x^2*m.val x‖ ≤ 4*(scaledAbs U d x^2*m.val x) := by
    filter_upwards [k,a.2.1,m.pos] with x kx ax mx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) mx.le),displacementRatio,
      ← mul_sub_one,mul_div_assoc,mul_pow,mul_assoc,scaledAbs,div_pow,div_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ax,kx.2])
      (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) mx.le)
  obtain ⟨f,l⟩ := scaled_coord u p
  have t := f.2.2.const_mul 4
  have e := t.mono' (by simp only [sq]; exact (b.mul b).mul m.int.1) w
  refine ⟨b,e,(integral_mono_ae e t (w.mono fun _ hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (by norm_num)
    (l.le.trans ((div_le_one (sq_pos_of_pos p)).mpr j))

private theorem mass_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a : ℝ} (h : HasMass μ f a) (l : f =ᵐ[μ] g) : HasMass μ g a :=
  ⟨h.1.congr l,(integral_congr_ae l.symm).trans h.2⟩

private theorem transport_mass (o : value e m w = sharpConst e.toGlobal)
    {A B U V : Space n → ℝ} (a : Coord m A) (b : Coord w B) (u : Coord m U) (v : Coord w V)
    (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) (l : ∀ᵐ x, B x ∈ Icc (1/2:ℝ) 2)
    {d : ℝ} (p : 0 < d) (h : Integrable (linearTerm e m w A B U V d) (baseMeasure n)) :
    HasMass (baseMeasure n) (transportError e m w A B U V)
      (energy e m w (A*U) (B*V) - energy e m w A B -
        d*(∫ z, linearTerm e m w A B U V d z ∂baseMeasure n) - energy e m w U V) := by
  have x := energy_mass o (product_coord a u k) (product_coord b v l)
  have y := energy_mass o a b
  have g : HasMass (baseMeasure n) (linearTerm e m w A B U V d)
      (∫ z, linearTerm e m w A B U V d z ∂baseMeasure n) := ⟨h,rfl⟩
  have t := ((x.sub y).sub (g.scale d)).sub (energy_mass o u v)
  apply mass_ae t
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae k,
    Measure.quasiMeasurePreserving_snd.ae l,Measure.quasiMeasurePreserving_fst.ae u.2.1,
    Measure.quasiMeasurePreserving_snd.ae v.2.1] with z az bz uz vz
  have h₁ : 0 < A z.1 := lt_of_lt_of_le (by norm_num) az.1
  have h₂ : 0 < B z.2 := lt_of_lt_of_le (by norm_num) bz.1
  rw [transportError,← product_split_error h₁ h₂ uz vz]
  simp only [Pi.mul_apply,linearTerm,displacementRatio]
  field_simp

private theorem small_transport
    {a c : ℕ → Density n} {A B U V : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} (s : ∀ i, 0 < δ i) (b : Tendsto δ atTop (𝓝 0))
    {η : ℝ} (p : 0 < η) (y : ∀ᶠ i in atTop, powerRange (E i) η)
    (j : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ Coord (c i) (V i) ∧
      gapCost (a i) (U i) ≤ δ i^2 ∧ gapCost (c i) (V i) ≤ δ i^2)
    (F : Tendsto (fun x : ℕ × Space n × Space n =>
      factorError (E x.1) (A x.1 x.2.1) (B x.1 x.2.2)) (jointFilter (baseMeasure n)) (𝓝 0))
    {Z : ℕ → ℝ} (h : ∀ᶠ i in atTop,
      HasMass (baseMeasure n) (transportError (E i) (a i) (c i) (A i) (B i) (U i) (V i)) (Z i)) :
    Tendsto (fun i => Z i / δ i^2) atTop (𝓝 0) := by
  obtain ⟨K,hK,D,hD,m⟩ := energy_majorant (n := n) p
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  let r := ε/2/(9+K)
  have pr : 0 < r := by unfold r; positivity
  have e' : ∀ᶠ i in atTop, ∀ᵐ z ∂baseMeasure n, factorError (E i) (A i z.1) (B i z.2) < r :=
    F.eventually_lt_const pr
  filter_upwards [u,h,b.eventually_lt_const hD,e',y] with i ui hi bi ei yi
  obtain ⟨x,z,g,k⟩ := ui
  obtain ⟨J,L⟩ := gap_majorant (j i) x z (s i) g k
  let P := prob (E i) (a i) (c i)
  have R : HasMass (baseMeasure n) P 1 := ⟨(prob_integral _ _ _).1,prob_unit (j i)⟩
  let G := totalControl (E i) (U i) (V i) (δ i)
  have H : HasMass (baseMeasure n) (fun x => G x*P x)
      (∫ x, G x*P x ∂baseMeasure n) := ⟨J,rfl⟩
  have W := ((H.scale 3).add (R.scale K)).scale r
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos (s i)),← hi.2]
  refine (div_le_div_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)).trans_lt ?_
  rw [← integral_div]
  refine (integral_mono_ae (hi.1.abs.div_const _) W.1 ?_).trans_lt (W.2.le.trans_lt ?_)
  · filter_upwards [ei,Measure.quasiMeasurePreserving_fst.ae x.2.1,
      Measure.quasiMeasurePreserving_snd.ae z.2.1] with w ew xw zw
    have c' := (energy_error_bound (E i) (A i w.1) (B i w.2) (U i w.1) (V i w.2)).trans
      (mul_le_mul_of_nonneg_right ew.le (by
        have := (E i).p_pos
        have := (E i).q_pos
        positivity))
    have t := div_le_div_of_nonneg_right c' (sq_nonneg (δ i))
    rw [mul_div_assoc] at t
    have f := t.trans (mul_le_mul_of_nonneg_left (m _ ⟨s i,bi⟩ _ yi _ _ xw zw) pr.le)
    have d : 0 < P w := div_pos (exp_pos _) (sharpConst_pos _)
    change |energyError _ _ _ _ _ * P w| / _ ≤ _
    rw [abs_mul,abs_of_pos d,mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right f d.le).trans_eq (by
      simp only [G,totalControl,scaledAbs]; ring)
  · have l' : (∫ x, G x*P x ∂baseMeasure n) ≤ 3 := L
    have a' : r*(9+K) = ε/2 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [a',mul_le_mul_of_nonneg_left l' pr.le,pe]

private theorem small_bounded_product {u v : ℕ → ℝ} (l : Tendsto u atTop (𝓝 0))
    {K : ℝ} (_p : 0 < K) (h : ∀ᶠ i in atTop, |v i| ≤ K) :
    Tendsto (fun i => u i * v i) atTop (𝓝 0) := by
  have a := l.abs.mul_const K
  rw [abs_zero,zero_mul] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [h] with i hi
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

set_option maxHeartbeats 1500000 in
private theorem energy_transport {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {δ : ℕ → ℝ} (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {K : ℝ} (pk : 0 < K) (v : ∀ᶠ i in atTop, r i*√(totalWeight (E i)) ≤ K*δ i)
    {U V : ℕ → Space n → ℝ}
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ Coord (c i) (V i) ∧
      gapCost (a i) (U i) ≤ δ i^2 ∧ gapCost (c i) (V i) ≤ δ i^2) :
    let A := fun i => shiftRoot m (L i) (r i)
    let B := fun i => shiftRoot w (L i) (r i)
    Tendsto (fun i => (energy (E i) (a i) (c i) (A i*U i) (B i*V i) -
      referenceEnergy (E i) (a i) (c i) m w (L i) (r i) -
      energy (E i) (a i) (c i) (U i) (V i)) / δ i^2) atTop (𝓝 0) := by
  intro A B
  have C := H.1
  have j := H.2.2.2.1
  have C' := swap_center C
  have o' := And.intro o.2 o.1
  have a₁ := shiftRoot_range C o k p z
  have b₁ := shiftRoot_range C' o' k p z
  have a₂ (i) : Coord (a i) (A i) := shiftRoot_coord C o (k i) _ _
  have b₂ (i) : Coord (c i) (B i) := shiftRoot_coord C' o' (k i) _ _
  have x : NormBound volume (fun i => (a i).val) (fun i => displacementRatio (A i) (U i) (δ i)) 4 :=
    (a₁.and u).mono fun i r => displacement_bound (a₂ i) r.2.1 r.1 (s i) r.2.2.2.1
  have y : NormBound volume (fun i => (c i).val) (fun i => displacementRatio (B i) (V i) (δ i)) 4 :=
    (b₁.and u).mono fun i r => displacement_bound (b₂ i) r.2.2.1 r.1 (s i) r.2.2.2.2
  obtain ⟨u₁,u₂⟩ := gradient_small o H h g t l k p z (by norm_num : (0:ℝ) < 4) x y
  let G := fun i => linearTerm (E i) (a i) (c i) (A i) (B i) (U i) (V i) (δ i)
  have g' : GradSmall (totalWeight ∘ E) r G := u₁.add u₂
  have v' : ∀ᶠ i in atTop, |r i*√(totalWeight (E i))/δ i| ≤ K := by
    filter_upwards [v] with i hi
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (p i).le (sqrt_nonneg _)) (s i).le)]
    exact (div_le_iff₀ (s i)).mpr hi
  have z' := small_bounded_product g'.2 pk v'
  obtain ⟨η,hη,_,wr⟩ := power_range o h t
  let Z := fun i => energy (E i) (a i) (c i) (A i*U i) (B i*V i) -
    energy (E i) (a i) (c i) (A i) (B i) - δ i*(∫ x, G i x ∂baseMeasure n) -
    energy (E i) (a i) (c i) (U i) (V i)
  have e' := small_transport (A := A) (B := B) (Z := Z) s q hη wr j u
    (factor_limit_shift C o h t k p z) (by
      filter_upwards [u,a₁,b₁,g'.1] with i hi ia ib gi
      exact transport_mass (j i) (a₂ i) (b₂ i) hi.1 hi.2.1 ia ib (s i) gi)
  have y' := e'.add z'
  rw [add_zero] at y'
  refine y'.congr fun i => ?_
  have a' : energy (E i) (a i) (c i) (A i) (B i) =
      referenceEnergy (E i) (a i) (c i) m w (L i) (r i) := energy_shift (j i) C o (k i) _
  have R := p i
  have D := s i
  have W := sqrt_pos.mpr (show 0 < totalWeight (E i) from g i)
  simp only [Z,a',Function.comp_apply]
  field_simp
  ring

private theorem energy_lower (e : BareExponents n) {U V : Space n → ℝ}
    (u : Coord m U) (v : Coord w V) :
    (coordMass m U-1)/e.p + (coordMass w V-1)/e.q -
      (coordMass m U^(1/e.p) * coordMass w V^(1/e.q) - 1) ≤ energy e m w U V :=
  sub_le_sub le_rfl (sub_le_sub (relative_pairing e u v).2 le_rfl)

private theorem energy_positive (e : BareExponents n) {U V : Space n → ℝ}
    (u : Coord m U) (v : Coord w V) (x : coordMass m U = 1) (y : coordMass w V = 1) :
    0 ≤ energy e m w U V := by
  have h := energy_lower e u v
  simpa only [x,y,sub_self,zero_div,one_rpow,mul_one,add_zero,sub_zero] using h

private theorem energy_unit (e : BareExponents n) {U V : Space n → ℝ}
    (x : coordMass m U = 1) (y : coordMass w V = 1) :
    energy e m w U V = 1-relativeValue e m w U V := by
  rw [energy,x,y]
  ring

private theorem coord_nonneg (m : Density n) (X : Space n → ℝ) :
    0 ≤ coordMass m X :=
  integral_nonneg_of_ae (m.pos.mono fun _ p => mul_nonneg (sq_nonneg _) p.le)

private theorem root_tangent {p x : ℝ} (h : 1 < p) (k : 0 ≤ x) :
    x^(1/p) ≤ 1 + (x-1)/p := by
  have q := zero_lt_one.trans h
  have v := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith)
    (inv_nonneg.mpr q.le) (inv_le_one_of_one_le₀ h.le)
  rw [add_sub_cancel,inv_mul_eq_div] at v
  rwa [one_div]

private theorem energy_normalization (e : BareExponents n) {U V : Space n → ℝ}
    (u : Coord m U) (v : Coord w V) :
    -(|coordMass m U-1| * |coordMass w V-1|) ≤ energy e m w U V := by
  have i := coord_nonneg m U
  have j := coord_nonneg w V
  have A := root_tangent e.hp i
  have B := root_tangent e.hq j
  have l := mul_le_mul A B (rpow_nonneg j _) ((rpow_nonneg i _).trans A)
  have q (x : ℝ) {p : ℝ} (h : 1 < p) : |x/p| ≤ |x| := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans h)]
    exact div_le_self (abs_nonneg _) h.le
  have H := (le_abs_self ((coordMass m U-1)/e.p*((coordMass w V-1)/e.q))).trans
    ((abs_mul _ _).le.trans (mul_le_mul (q _ e.hp) (q _ e.hq) (abs_nonneg _) (abs_nonneg _)))
  exact le_trans (by linarith only [l,H]) (energy_lower e u v)

private theorem mass_l1_bound {U : Space n → ℝ} (u : Coord m U)
    {δ : ℝ} (p : 0 < δ) (b : gapCost m U ≤ δ^2) (k : δ ≤ 1) :
    Integrable (fun x => |U x^2-1| * m.val x) ∧
    (∫ x, |U x^2-1| * m.val x) ≤ 5*δ := by
  have i : Integrable (fun x => |U x^2-1| * m.val x) :=
    (u.2.2.sub m.int).abs.congr (m.pos.mono fun x hx => by
      simp only [Pi.sub_apply]
      rw [← sub_one_mul,abs_mul,abs_of_pos hx])
  have a := ((gap_int u).const_mul (3/δ)).add (m.int.const_mul (2*δ))
  refine ⟨i,(integral_mono_ae i a ?_).trans ?_⟩
  · filter_upwards [m.pos] with x hx
    have j : |U x^2-1| * δ ≤ 3*(U x-1)^2+2*δ^2 := by
      rw [← abs_of_pos p,← abs_mul,abs_of_pos p,abs_le]
      constructor <;> nlinarith only [sq_nonneg (U x-1+δ),sq_nonneg (U x-1-δ),
        mul_nonneg (sq_nonneg (U x-1)) (sub_nonneg.mpr k),
        mul_nonneg (sq_nonneg (U x-1)) p.le,sq_nonneg (U x-1),sq_nonneg δ]
    have l := (le_div_iff₀ p).mpr j
    simp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right l hx.le).trans_eq (by field_simp)
  · simp only [Pi.add_apply]
    rw [integral_add ((gap_int u).const_mul _) (m.int.const_mul _),integral_const_mul,
      integral_const_mul,m.mass]
    exact (add_le_add (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 3/δ)) le_rfl).trans_eq
      (by field_simp; ring)

private theorem mass_transport {A U : Space n → ℝ}
    (a : Coord m A) (u : Coord m U) (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2)
    {δ : ℝ} (p : 0 < δ) (b : gapCost m U ≤ δ^2) (l : δ ≤ 1)
    {ε : ℝ} (q : 0 < ε) (i : ∀ᵐ x, |A x^2-1| < ε) :
    |(coordMass m (A*U) - coordMass m A) - (coordMass m U-1)| ≤ ε*(5*δ) := by
  obtain ⟨z,f⟩ := mass_l1_bound u p b l
  have v := (product_coord a u k).2.2
  unfold coordMass
  have j : (∫ x, U x^2*m.val x) - 1 = (∫ x, U x^2*m.val x - m.val x) := by
    rw [integral_sub u.2.2 m.int,m.mass]
  rw [j,← integral_sub v a.2.2,← integral_sub (f := fun x => (A*U) x^2*m.val x - A x^2*m.val x)
    (g := fun x => U x^2*m.val x-m.val x) (v.sub a.2.2) (u.2.2.sub m.int)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae ((v.sub a.2.2).sub (u.2.2.sub m.int)).abs (z.const_mul ε) ?_).trans ?_)
  · filter_upwards [m.pos,i] with x hx ix
    simp only [Pi.mul_apply,Pi.sub_apply]
    rw [show (A x*U x)^2*m.val x-A x^2*m.val x-(U x^2*m.val x-m.val x) =
      (A x^2-1)*((U x^2-1)*m.val x) by ring,abs_mul,abs_mul,abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right ix.le (mul_nonneg (abs_nonneg _) hx.le)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left f q.le

private theorem mass_transport_limit {A U : ℕ → Space n → ℝ} {a : ℕ → Density n}
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (w : Tendsto (fun x : ℕ × Space n => A x.1 x.2) (jointFilter volume) (𝓝 1))
    (h : ∀ᶠ i in atTop, Coord (a i) (A i) ∧ Coord (a i) (U i) ∧
      (∀ᵐ x, A i x ∈ Icc (1/2:ℝ) 2) ∧ gapCost (a i) (U i) ≤ δ i^2) :
    Tendsto (fun i => ((coordMass (a i) (A i*U i)-coordMass (a i) (A i)) -
      (coordMass (a i) (U i)-1))/δ i) atTop (𝓝 0) := by
  have j := ((w.pow 2).sub_const 1).abs
  rw [one_pow,sub_self,abs_zero] at j
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  have r : ∀ᶠ i in atTop, ∀ᵐ x, |A i x^2-1| < ε/6 :=
    j.eventually_lt_const (by positivity)
  filter_upwards [h,r,q.eventually_lt_const zero_lt_one] with i hi ri qi
  obtain ⟨a,u,k,b⟩ := hi
  have l := mass_transport a u k (p i) b qi.le (by positivity : 0 < ε/6) ri
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (p i),div_lt_iff₀ (p i)]
  exact l.trans_lt (by nlinarith [p i])

private theorem mass_shift_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    {T δ : ℕ → ℝ} {a : ℕ → Density n} {d : Space n → ℝ}
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    (s : ∀ i, 0 < δ i) {K : ℝ} (pk : 0 < K)
    (v : ∀ᶠ i in atTop, r i*√(T i) ≤ K*δ i) :
    Tendsto (fun i => (coordMass (a i) (shiftRoot m (V i) (r i))-1)/δ i)
      atTop (𝓝 0) := by
  have q : ∀ᶠ i in atTop, |r i*√(T i)/δ i| ≤ K := by
    filter_upwards [v] with i hi
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (p i).le (sqrt_nonneg _)) (s i).le)]
    exact (div_le_iff₀ (s i)).mpr hi
  have j := small_bounded_product (shift_mass_error C o g t L k p z) pk q
  refine j.congr fun i => ?_
  have l := sqrt_pos.mpr (g i)
  have h := p i
  simp only [coordMass,shiftRoot,sq (exp _),← exp_add,add_halves]
  field_simp

private theorem relative_mass_limit (C : Center e m w) (o : IsUnweightedSymmetric e)
    {T δ : ℕ → ℝ} {a : ℕ → Density n} {d : Space n → ℝ}
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0)) {K : ℝ} (pk : 0 < K)
    (v : ∀ᶠ i in atTop, r i*√(T i) ≤ K*δ i) {U : ℕ → Space n → ℝ}
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2 ∧
      coordMass (a i) (shiftRoot m (V i) (r i)*U i) = 1) :
    Tendsto (fun i => (coordMass (a i) (U i)-1)/δ i) atTop (𝓝 0) := by
  let A := fun i => shiftRoot m (V i) (r i)
  have H := mass_transport_limit (a := a) (A := A) (U := U) s q (shiftRoot_limit C o k p z)
    (by
      filter_upwards [u,shiftRoot_range C o k p z] with i ui hi
      exact ⟨shiftRoot_coord C o (k i) _ _,ui.1,hi,ui.2.1⟩)
  have J := (H.add (mass_shift_limit C o g t L k p z s pk v)).neg
  rw [add_zero,neg_zero] at J
  refine J.congr' ?_
  filter_upwards [u] with i hi
  unfold A
  rw [hi.2.2]
  ring

private theorem negligible_normalization {a c : ℕ → Density n} {δ : ℕ → ℝ}
    {U V : ℕ → Space n → ℝ} (E : ℕ → BareExponents n)
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ Coord (c i) (V i))
    (x : Tendsto (fun i => (coordMass (a i) (U i)-1)/δ i) atTop (𝓝 0))
    (y : Tendsto (fun i => (coordMass (c i) (V i)-1)/δ i) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in atTop, -ε < energy (E i) (a i) (c i) (U i) (V i)/δ i^2 := by
  have a' := (x.abs.mul y.abs).neg
  rw [abs_zero,zero_mul,neg_zero] at a'
  intro ε pe
  filter_upwards [u,a'.eventually_const_lt (neg_lt_zero.mpr pe)] with i ui hi
  rw [abs_div,abs_div,div_mul_div_comm,← sq,sq_abs,← neg_div] at hi
  exact hi.trans_le (div_le_div_of_nonneg_right (energy_normalization _ ui.1 ui.2) (sq_nonneg _))

private theorem energy_lower_transport {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {δ : ℕ → ℝ} (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {K : ℝ} (pk : 0 < K) (v : ∀ᶠ i in atTop, r i*√(totalWeight (E i)) ≤ K*δ i)
    {U V : ℕ → Space n → ℝ}
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ Coord (c i) (V i) ∧
      gapCost (a i) (U i) ≤ δ i^2 ∧ gapCost (c i) (V i) ≤ δ i^2)
    (m₁ : ∀ᶠ i in atTop, coordMass (a i) (shiftRoot m (L i) (r i)*U i) = 1)
    (m₂ : ∀ᶠ i in atTop, coordMass (c i) (shiftRoot w (L i) (r i)*V i) = 1) :
    let A := fun i => shiftRoot m (L i) (r i)
    let B := fun i => shiftRoot w (L i) (r i)
    ∀ ε > 0, ∀ᶠ i in atTop, referenceEnergy (E i) (a i) (c i) m w (L i) (r i) - ε*δ i^2 <
      energy (E i) (a i) (c i) (A i*U i) (B i*V i) := by
  intro A B ε pe
  have F := energy_transport o H h g t l k p z s q pk v u
  have X := relative_mass_limit (U := U) H.1 o g t H.2.2.2.2.1 k p z s q pk v
    ((u.and m₁).mono fun _ h => ⟨h.1.1,h.1.2.2.1,h.2⟩)
  have Y := relative_mass_limit (U := V) (swap_center H.1) ⟨o.2,o.1⟩ g t H.2.2.2.2.2.1 k p z s q pk v
    ((u.and m₂).mono fun _ h => ⟨h.1.2.1,h.1.2.2.2,h.2⟩)
  have j := negligible_normalization E (u.mono fun _ h => ⟨h.1,h.2.1⟩) X Y
  filter_upwards [j _ (half_pos pe),F.eventually_const_lt (neg_lt_zero.mpr (half_pos pe))]
    with i hi fi
  have D := sq_pos_of_pos (s i)
  unfold A B
  linarith only [(lt_div_iff₀ D).mp hi,(lt_div_iff₀ D).mp fi]

private theorem narrow_scale {T r : ℕ → ℝ} (t : Tendsto T atTop (𝓝 0))
    (z : Tendsto r atTop (𝓝 0)) (K : ℝ) :
    Tendsto (fun i => K * (r i*√(T i))) atTop (𝓝 0) := by
  simpa only [zero_mul,mul_zero] using! (z.mul t.sqrt).const_mul K

private theorem narrow_scale_sq {t r K : ℝ} (p : 0 < t) :
    (K*(r*√t))^2 = K^2*(t*r^2) := by
  rw [mul_pow,mul_pow,sq_sqrt p.le,mul_comm t]

private theorem narrow_control {T r : ℕ → ℝ} {K : ℝ}
    (g : ∀ i, 0 < T i) (p : ∀ i, 0 < r i) (h : 1 ≤ K) :
    (∀ i, 0 < K * (r i*√(T i))) ∧
    ∀ᶠ i in atTop, r i*√(T i) ≤ 1 * (K*(r i*√(T i))) := by
  have y (i) := mul_pos (p i) (sqrt_pos.mpr (g i))
  exact ⟨fun i => mul_pos (zero_lt_one.trans_le h) (y i),Eventually.of_forall fun i => by
    rw [one_mul]
    exact le_mul_of_one_le_left (y i).le h⟩

private theorem positive_scale {T r : ℕ → ℝ} (g : ∀ i, 0 < T i) (p : ∀ i, 0 < r i) :
    ∀ i, 0 < T i * r i^2 := fun i => mul_pos (g i) (sq_pos_of_pos (p i))

private theorem narrow_error {K ε : ℝ} (h : 1 ≤ K) (l : 0 < ε)
    {v : ℝ} (_p : 0 < v) : 0 < ε/K^2 ∧ ε/K^2 * (K^2*v) = ε*v := by
  have u := zero_lt_one.trans_le h
  have i := sq_pos_of_pos u
  have j : K^2 ≠ 0 := i.ne'
  refine ⟨div_pos l i,?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ j]

/-! ## Competitors in physical coordinates -/

private def physCoord (a : Density n) (p : ℝ) (F : Space n → ℝ) (x : Space n) :=
  (F x)^(p/2) / √(a.val x)

private theorem phys_data (a : Density n) {p : ℝ} (h : 0 < p) {F : Space n → ℝ}
    (u : UnitLp volume p F) (j : ∀ᵐ x, 0 ≤ F x) :
    Coord a (physCoord a p F) ∧ coordMass a (physCoord a p F) = 1 ∧
    actual a p (physCoord a p F) =ᵐ[volume] F ∧
    gapCost a (physCoord a p F) = mazurDistSq volume p F (a.input p) := by
  have z : (fun x => physCoord a p F x ^ 2 * a.val x) =ᵐ[volume]
      (fun x => ‖F x‖^p) := by
    filter_upwards [a.pos,j] with x ax fx
    rw [physCoord,div_pow,sq_sqrt ax.le,div_mul_cancel₀ _ ax.ne',← rpow_two,
      ← rpow_mul fx,div_mul_cancel₀ _ two_ne_zero,Real.norm_eq_abs,abs_of_nonneg fx]
  have e : AEStronglyMeasurable (physCoord a p F) volume :=
    ((u.1.1.aemeasurable.pow_const _).div
      (continuous_sqrt.comp_aestronglyMeasurable a.int.1).aemeasurable).aestronglyMeasurable
  refine ⟨⟨e,j.mono fun x hx => div_nonneg (rpow_nonneg hx _) (sqrt_nonneg _),
    (Stability.moment_int h u.1).congr z.symm⟩,(integral_congr_ae z).trans u.2,?_,integral_congr_ae ?_⟩
  · filter_upwards [a.pos,j] with x ax fx
    have k : a.input p x = (√(a.val x))^(2/p) := by
      rw [Density.input,sqrt_eq_rpow,← rpow_mul ax.le]
      congr 1
      ring
    rw [actual,k,physCoord,← Real.mul_rpow (div_nonneg (rpow_nonneg fx _) (sqrt_nonneg _)) (sqrt_nonneg _),
      div_mul_cancel₀ _ (sqrt_pos.mpr ax).ne',← rpow_mul fx,
      show p/2*(2/p) = (1:ℝ) by field_simp,rpow_one]
  filter_upwards [a.pos,j] with x ax fx
  rw [Real.norm_eq_abs,sq_abs,Density.input,mazur_density h ax.le,Stability.mazur_nonnegative fx h,
    physCoord,← sq_sqrt ax.le,← mul_pow,sqrt_sq (sqrt_nonneg _),sub_mul,one_mul,
    div_mul_cancel₀ _ (sqrt_pos.mpr ax).ne']

private theorem pairing_ae_data (e : Exponents n) {X Y F G : Space n → ℝ}
    (x : X =ᵐ[volume] F) (y : Y =ᵐ[volume] G) : e.pairing (X,Y) = e.pairing (F,G) := by
  have l (z : Space n) : e.potential e.β e.γ Y z = e.potential e.β e.γ G z := by
    unfold Exponents.potential
    apply congrArg (‖z‖^(-e.β) * ·)
    exact integral_congr_ae (y.mono fun _ h => by simp only [h])
  exact integral_congr_ae (x.mono fun z h => congrArg₂ (· * ·) h (l z))

set_option maxHeartbeats 650000 in
private theorem physical_pair {F G : Space n → ℝ} (u : unitInputs e F G)
    (o : value e m w = sharpConst e.toGlobal) :
    let X := physCoord m e.p F
    let Y := physCoord w e.q G
    Coord m X ∧ Coord w Y ∧ coordMass m X = 1 ∧ coordMass w Y = 1 ∧
    bianchiEgnellDeficit e F G = energy e m w X Y ∧
    bareMazurDistSq e F G ≤ gapCost m X + gapCost w Y := by
  intro X Y
  have z := inputs_global u
  obtain ⟨x,a,l,r⟩ := phys_data m e.p_pos (unit_slots z).1 u.2.2.1
  obtain ⟨y,b,k,s⟩ := phys_data w e.q_pos (unit_slots z).2 u.2.2.2.1
  refine ⟨x,y,a,b,?_,?_⟩
  · have p := pairing_nonneg _ z.1 z.2.1 u.2.2.1 u.2.2.2.1
    change bianchiEgnellDeficit e F G =
      energy e m w (physCoord m e.p F) (physCoord w e.q G)
    rw [BareBridge.bianchiEgnellDeficit_eq_smooth,SmoothDependence.deficit,abs_of_nonneg p,
      energy_unit e a b,relativeValue,pairing_ae_data e.toGlobal l k]
  change bareMazurDistSq e F G ≤ gapCost m (physCoord m e.p F) + gapCost w (physCoord w e.q G)
  rw [BareBridge.bareMazurDistSq_eq_smooth,r,s]
  exact (mazur_glb e.toGlobal (F,G)).1 ⟨inputs e.toGlobal m w,extremal_of_value o,rfl⟩

private def divided (X A : Space n → ℝ) (x : Space n) := X x/A x

private theorem divided_coord {A X : Space n → ℝ} (a : Coord m A) (x : Coord m X)
    (l : ∀ᵐ y, A y ∈ Icc (1/2:ℝ) 2) : Coord m (divided X A) := by
  have b : AEStronglyMeasurable (divided X A) volume :=
    (x.1.aemeasurable.div a.1.aemeasurable).aestronglyMeasurable
  refine ⟨b,(x.2.1.and a.2.1).mono (fun _ j => div_nonneg j.1 j.2),
    (x.2.2.const_mul 4).mono' (by simp only [sq]; exact (b.mul b).mul m.int.1) ?_⟩
  filter_upwards [l,m.pos] with y ly my
  have h : 0 < A y := lt_of_lt_of_le (by norm_num) ly.1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) my.le),divided,div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h)]
  have r : 1 ≤ 4*A y^2 := by nlinarith [ly.1]
  exact (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) my.le) r).trans_eq (by ring)

private def shiftResidual (a m : Density n) (p : ℝ) (F : Space n → ℝ) (v : Space n) (r : ℝ) :=
  divided (physCoord a p F) (shiftRoot m v r)

private theorem shift_recompose (a m : Density n) (p : ℝ) (F : Space n → ℝ)
    (v : Space n) (r : ℝ) :
    shiftRoot m v r * shiftResidual a m p F v r = physCoord a p F := by
  funext x
  exact mul_div_cancel₀ _ (exp_pos _).ne'

private theorem narrow_energy {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1) {K : ℝ} (hk : 1 ≤ K)
    {U V : ℕ → Space n → ℝ}
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ Coord (c i) (V i) ∧
      gapCost (a i) (U i) ≤ K^2*(totalWeight (E i)*r i^2) ∧
      gapCost (c i) (V i) ≤ K^2*(totalWeight (E i)*r i^2))
    (m₁ : ∀ᶠ i in atTop, coordMass (a i) (shiftRoot m (L i) (r i)*U i) = 1)
    (m₂ : ∀ᶠ i in atTop, coordMass (c i) (shiftRoot w (L i) (r i)*V i) = 1) :
    let A := fun i => shiftRoot m (L i) (r i)
    let B := fun i => shiftRoot w (L i) (r i)
    ∀ l' < (b*Ivalue m v+(1-b)*Ivalue w v)/2, ∀ᶠ i in atTop,
      l' < energy (E i) (a i) (c i) (A i*U i) (B i*V i)/(totalWeight (E i)*r i^2) := by
  intro A B l' hl
  let T := totalWeight ∘ E
  have w : ∀ i, 0 < T i := g
  have y := simultaneous_variation o H h g t l hv k p z
  obtain ⟨q,s⟩ := narrow_control w p hk
  have j := energy_lower_transport (U := U) (V := V) o H h g t l k p z q (narrow_scale t z K)
    zero_lt_one s (by
      filter_upwards [u] with i hi
      rw [narrow_scale_sq (w i)]
      exact hi) m₁ m₂
  obtain ⟨ε,a',b'⟩ := exists_between hl
  have i' := sub_pos.mpr a'
  have p' := sq_pos_of_pos (zero_lt_one.trans_le hk)
  filter_upwards [j _ (div_pos i' p'),y.eventually_const_lt b'] with i hi yi
  have d' : 0 < totalWeight (E i)*r i^2 := positive_scale w p i
  change _ - _ * (K*(r i*√(totalWeight (E i))))^2 < _ at hi
  rw [narrow_scale_sq (show 0 < totalWeight (E i) from g i),(narrow_error hk i' d').2] at hi
  rw [lt_div_iff₀ d'] at yi ⊢
  unfold A B
  linarith only [hi,yi]

private def CloseShift (e : BareExponents n) (a c m w : Density n) (F G : Space n → ℝ)
    (v : Space n) (r K : ℝ) :=
  gapCost a (shiftResidual a m e.p F v r) ≤ K^2*(totalWeight e*r^2) ∧
  gapCost c (shiftResidual c w e.q G v r) ≤ K^2*(totalWeight e*r^2)

private theorem narrow_physical {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1) {K : ℝ} (hk : 1 ≤ K)
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (j : ∀ᶠ i in atTop, CloseShift (E i) (a i) (c i) m w (F i) (G i) (L i) (r i) K) :
    ∀ s < (b*Ivalue m v+(1-b)*Ivalue w v)/2, ∀ᶠ i in atTop,
      s < bianchiEgnellDeficit (E i) (F i) (G i)/(totalWeight (E i)*r i^2) := by
  let U := fun i => shiftResidual (a i) m (E i).p (F i) (L i) (r i)
  let V := fun i => shiftResidual (c i) w (E i).q (G i) (L i) (r i)
  have D (i) := physical_pair (u i) (H.2.2.2.1 i)
  have x := shiftRoot_range H.1 o k p z
  have y := shiftRoot_range (swap_center H.1) ⟨o.2,o.1⟩ k p z
  have e' := narrow_energy (U := U) (V := V) o H h g t l k p z hv hk (by
    filter_upwards [x,y,j] with i xi yi ji
    refine ⟨divided_coord (shiftRoot_coord H.1 o (k i) _ _) (D i).1 xi,?_,ji⟩
    exact divided_coord (shiftRoot_coord (swap_center H.1) ⟨o.2,o.1⟩ (k i) _ _) (D i).2.1 yi)
    (Eventually.of_forall fun i => by unfold U; rw [shift_recompose]; exact (D i).2.2.1)
    (Eventually.of_forall fun i => by unfold V; rw [shift_recompose]; exact (D i).2.2.2.1)
  intro s hs
  filter_upwards [e' s hs] with i hi
  unfold U V at hi
  rw [shift_recompose,shift_recompose,← (D i).2.2.2.2.1] at hi
  exact hi

private theorem gap_shift (C : Center e m w) (v : Space n) (r : ℝ) :
    gapCost m (shiftRoot m v r) = transAt m.val v r 1 := by
  unfold gapCost transAt
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have h : shiftRoot m v r x * √(m.val x) = √(m.val (x-r • v)) := by
    have a : 0 ≤ shiftRoot m v r x := (exp_pos _).le
    rw [← sqrt_sq (mul_nonneg a (sqrt_nonneg _)),mul_pow,sq_sqrt (Center.pm C x).le,
      shiftRoot_sq C]
    rfl
  simp only [dilation,one_pow,inv_one,one_smul,one_mul,← h]
  rw [← sub_one_mul,mul_pow,sq_sqrt (Center.pm C x).le]

private theorem gap_shift_change (C : Center e m w) (o : IsUnweightedSymmetric e)
    {T : ℕ → ℝ} {a : ℕ → Density n} {d : Space n → ℝ}
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => gapCost (a i) (shiftRoot m (V i) (r i))/r i^2 -
      transAt m.val (V i) (r i) 1/r i^2) atTop (𝓝 0) := by
  obtain ⟨M,b⟩ := exp_log_family C o k p z (1/2)
  let F := fun i x => ((shiftRoot m (V i) (r i) x-1)/r i)^2
  have y : TestFamily volume F := by
    refine ⟨M^2,?_⟩
    simp only [one_div,inv_mul_eq_div] at b
    filter_upwards [b] with i hi
    refine ⟨by unfold F; simp only [sq]; exact hi.1.mul hi.1,?_⟩
    filter_upwards [hi.2] with x hx
    unfold F
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  refine (L.bounded_difference g t (fun i => (a i).int) m.int y).congr fun i => ?_
  rw [← gap_shift C]
  simp only [F,gapCost,div_pow,div_mul_eq_mul_div,integral_div]

private theorem moving_gap {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1)
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => (gapCost (a i) (shiftRoot m (L i) (r i))+
      gapCost (c i) (shiftRoot w (L i) (r i)))/r i^2) atTop (𝓝 (Nvalue m v + Nvalue w v)) := by
  have i := gap_shift_change H.1 o g t H.2.2.2.2.1 k p z
  have j := gap_shift_change (swap_center H.1) ⟨o.2,o.1⟩ g t H.2.2.2.2.2.1 k p z
  have r' := (i.add j).add (simultaneous_cost H.1 o hv k p z)
  rw [add_zero,zero_add] at r'
  exact r'.congr fun _ => by ring

private theorem gap_product_bound {A U : Space n → ℝ} (a : Coord m A)
    (u : Coord m U) (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) {ε : ℝ} (p : 0 < ε) :
    gapCost m (A*U) ≤ (1+ε)*gapCost m A + 4*(1+1/ε)*gapCost m U := by
  unfold gapCost
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((gap_int a).const_mul _) ((gap_int u).const_mul _)]
  refine integral_mono_ae (gap_int (product_coord a u k))
    (((gap_int a).const_mul _).add ((gap_int u).const_mul _)) ?_
  filter_upwards [m.pos,a.2.1,k] with x mx ax kx
  have h : (A x*U x-1)^2 ≤ (1+ε)*(A x-1)^2 + (1+1/ε)*(A x*(U x-1))^2 := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add ε,← mul_assoc ε (1+1/ε),show ε*(1+1/ε) = ε+1 by field_simp]
    linarith only [sq_nonneg (ε*(A x-1)-A x*(U x-1))]
  have l : (A x*(U x-1))^2 ≤ 4*(U x-1)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [kx.2,ax]) (sq_nonneg _)
  have j := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by positivity)))
  exact (mul_le_mul_of_nonneg_right j mx.le).trans_eq (by ring)

private theorem gap_physical_upper (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (k : ‖v‖ = 1) {r ε : ℝ} {a : Density n} {p : ℝ} {F : Space n → ℝ}
    (x : Coord a (physCoord a p F)) (b : ∀ᵐ y, shiftRoot m v r y ∈ Icc (1/2:ℝ) 2)
    (s : 0 < ε) :
    gapCost a (physCoord a p F) ≤ (1+ε)*gapCost a (shiftRoot m v r) +
      4*(1+1/ε)*gapCost a (shiftResidual a m p F v r) := by
  have u := shiftRoot_coord C o k r a
  have w : Coord a (shiftResidual a m p F v r) := divided_coord u x b
  simpa only [shift_recompose] using gap_product_bound u w b s

private theorem narrow_distance {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1) {K : ℝ}
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (j : ∀ᶠ i in atTop, CloseShift (E i) (a i) (c i) m w (F i) (G i) (L i) (r i) K) :
    ∀ s > Nvalue m v + Nvalue w v, ∀ᶠ i in atTop,
      bareMazurDistSq (E i) (F i) (G i)/r i^2 < s := by
  intro s hs
  let N := Nvalue m v + Nvalue w v
  have t' : Tendsto (fun ε : ℝ => (1+ε)*N) (𝓝[>] 0) (𝓝 N) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero,one_mul] using! (h.const_add 1).mul_const N
  have b' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,pe,he⟩ := (b'.and (t'.eventually_lt_const hs)).exists
  let Z := 4*(1+1/ε)
  have L' := ((moving_gap o H g t hv k p z).const_mul (1+ε)).add
    (t.const_mul (2*Z*K^2))
  rw [mul_zero,add_zero] at L'
  have y := L'.eventually_lt_const he
  filter_upwards [j,y,shiftRoot_range H.1 o k p z,
    shiftRoot_range (swap_center H.1) ⟨o.2,o.1⟩ k p z] with i ji yi xi wi
  have D := physical_pair (u i) (H.2.2.2.1 i)
  have h₁ := gap_physical_upper H.1 o (k i) D.1 xi pe
  have h₂ := gap_physical_upper (swap_center H.1) ⟨o.2,o.1⟩ (k i) D.2.1 wi pe
  have a' := D.2.2.2.2.2.trans (add_le_add h₁ h₂)
  have q : 0 < Z := by unfold Z; positivity
  have H₁ := mul_le_mul_of_nonneg_left ji.1 q.le
  have H₂ := mul_le_mul_of_nonneg_left ji.2 q.le
  refine lt_of_le_of_lt ?_ yi
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (p i)),add_mul,div_mul_cancel₀ _
    (sq_pos_of_pos (p i)).ne']
  unfold Z at *
  linarith only [a',H₁,H₂]

private theorem narrow_price {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1) {K : ℝ} (hk : 1 ≤ K)
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (d₀ : ∀ i, 0 < bareMazurDistSq (E i) (F i) (G i))
    (j : ∀ᶠ i in atTop, CloseShift (E i) (a i) (c i) m w (F i) (G i) (L i) (r i) K) :
    ∀ s < (b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)), ∀ᶠ i in atTop,
      s < bianchiEgnellDeficit (E i) (F i) (G i)/bareMazurDistSq (E i) (F i) (G i) /
        totalWeight (E i) := by
  intro s hs
  let I := (b*Ivalue m v+(1-b)*Ivalue w v)/2
  let N := Nvalue m v+Nvalue w v
  have X := one_asymptotic H.1 o hv
  have Y := one_asymptotic (swap_center H.1) ⟨o.2,o.1⟩ hv
  have hb := split_bounds g l
  have pn : 0 < N := add_pos X.1 Y.1
  have pi : 0 < I := by
    unfold I
    have x := X.2.1
    have y := Y.2.1
    rcases eq_or_lt_of_le hb.1 with h'|h'
    · rw [← h',zero_mul,zero_add,sub_zero,one_mul]
      exact half_pos y
    exact half_pos (add_pos_of_pos_of_nonneg (mul_pos h' x)
      (mul_nonneg (sub_nonneg.mpr hb.2) y.le))
  have j' : max s 0 * N < I := by
    rw [max_mul_of_nonneg _ _ pn.le,zero_mul]
    refine max_lt ?_ pi
    unfold I N
    rw [lt_div_iff₀ (mul_pos zero_lt_two pn)] at hs
    linarith
  have hn : Tendsto (fun x => x) (𝓝[>] N) (𝓝 N) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t' : Tendsto (fun x => max s 0 * x) (𝓝[>] N) (𝓝 (max s 0 * N)) :=
    hn.const_mul _
  have b' : ∀ᶠ x in 𝓝[>] N, N < x := self_mem_nhdsWithin
  obtain ⟨B,nb,ib⟩ := (b'.and (t'.eventually_lt_const j')).exists
  filter_upwards [narrow_physical o H h g t l k p z hv hk u j _ ib,
    narrow_distance o H g t k p z hv u j _ nb] with i ai bi
  have pt : 0 < totalWeight (E i) := g i
  have pr := sq_pos_of_pos (p i)
  have a' := (mul_le_mul_of_nonneg_left bi.le (le_max_right s 0)).trans_lt ai
  rw [← mul_div_assoc,div_lt_div_iff₀ pr (mul_pos pt pr)] at a'
  rw [lt_div_iff₀ pt,lt_div_iff₀ (d₀ i)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left s 0) pt.le) (d₀ i).le)
  apply lt_of_mul_lt_mul_right _ pr.le
  linarith only [a']

local notation "𝑼𝑷[" n "," e "," F "," G "]" =>
  (AEMeasurable F (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
    AEMeasurable G volume ∧ (∀ᵐ x, 0 ≤ F x) ∧ (∀ᵐ x, 0 ≤ G x) ∧
    eLpNorm F (ENNReal.ofReal (BareExponents.p e)) volume = 1 ∧
    eLpNorm G (ENNReal.ofReal (BareExponents.q e)) volume = 1)
local notation "𝑿𝑺[" p "," a "," m "," F "," v "," r "]" =>
  (∫ x, ((F x)^(p/2)/√(a x)/𝑻𝑹[m,v,r] x - 1)^2*a x)

set_option maxHeartbeats 1900000 in
/-- The lower bound in physical coordinates for arbitrary nonnegative
competitors with relative errors of order at most the translation
length times the square root of the weight. The direction of
translation can vary, and the functions can have zero sets. -/
theorem bare_theorem_5_narrow_shift_lower {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
    IsBareExtremal e (fun x => m x ^ (1/e.p)) (fun x => w x ^ (1/e.q)) ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧
    (∀ i, IsBareExtremal (E i) (fun x => a i x ^ (1/(E i).p))
      (fun x => c i x ^ (1/(E i).q)) ∧ (∫ x in Metric.closedBall 0 1, a i x) = 1/2) ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
    ∀ L : ℕ → EuclideanSpace ℝ (Fin n), (∀ i, ‖L i‖ = 1) →
    ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
    ∀ F G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ i, 𝑼𝑷[n,E i,F i,G i]) → (∀ i, 0 < bareMazurDistSq (E i) (F i) (G i)) →
    let T := fun i => (E i).β+(E i).γ
    let D := fun i => bareMazurDistSq (E i) (F i) (G i)
    let R := fun i => bianchiEgnellDeficit (E i) (F i) (G i)
    let I := b*𝑰[n,m,v] + (1-b)*𝑰[n,w,v]
    let N := 𝑵[n,m,v] + 𝑵[n,w,v]
    (∃ K ≥ (1:ℝ), ∀ᶠ i in atTop,
      𝑿𝑺[(E i).p,a i,m,F i,L i,r i] ≤ K^2*(T i*r i^2) ∧
      𝑿𝑺[(E i).q,c i,w,G i,L i,r i] ≤ K^2*(T i*r i^2)) →
    (∀ s > N, ∀ᶠ i in atTop, D i/r i^2 < s) ∧
    (∀ s < I/2, ∀ᶠ i in atTop, s < R i/(T i*r i^2)) ∧
    (∀ s < I/(2*N), ∀ᶠ i in atTop, s < R i/D i/T i) := by
  obtain ⟨m,w,a,c,d,f,H⟩ := laws_exist (E := E) o h g t l
  refine ⟨m.val,w.val,fun i => (a i).val,fun i => (c i).val,?_,H.2.1.2.2,?_,?_⟩
  · exact (BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr (extremal_of_value (Center.opt H.1))
  · exact fun i => ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
      (extremal_of_value (H.2.2.2.1 i)),(H.2.2.1 i).2.2⟩
  rintro v hv L k r p z F G u x T D R I N ⟨K,hk,j⟩
  have q : ∀ᶠ i in atTop, CloseShift (E i) (a i) (c i) m w (F i) (G i) (L i) (r i) K := j
  have b' : ∀ i, unitInputs (E i) (F i) (G i) := u
  exact ⟨narrow_distance o H g t k p z hv b' q,narrow_physical o H h g t l k p z hv hk b' q,
    narrow_price o H h g t l k p z hv hk b' x q⟩

private def errorCost (a : Density n) (X A : Space n → ℝ) :=
  ∫ x, (X x-A x)^2 * a.val x

private theorem error_int {X A : Space n → ℝ} (x : Coord m X) (a : Coord m A) :
    Integrable (fun z => (X z-A z)^2*m.val z) := by
  have b := (x.2.2.add a.2.2).const_mul 2
  have e := x.1.sub a.1
  apply b.mono' (by simp only [sq]; exact (e.mul e).mul m.int.1)
  filter_upwards [m.pos] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hy.le)]
  have i : (X y-A y)^2 ≤ 2*(X y^2+A y^2) := by nlinarith [sq_nonneg (X y+A y)]
  exact (mul_le_mul_of_nonneg_right i hy.le).trans_eq (by simp only [Pi.add_apply]; ring)

private theorem gap_divided {X A : Space n → ℝ} (x : Coord m X) (a : Coord m A)
    (k : ∀ᵐ y, A y ∈ Icc (1/2:ℝ) 2) :
    gapCost m (divided X A) ≤ 4*errorCost m X A := by
  unfold gapCost errorCost
  rw [← integral_const_mul]
  refine integral_mono_ae (gap_int (divided_coord a x k)) ((error_int x a).const_mul _) ?_
  filter_upwards [k,m.pos] with y ky my
  have h : 0 < A y := lt_of_lt_of_le (by norm_num) ky.1
  have i : 1 ≤ 4*A y^2 := by nlinarith [ky.1]
  rw [divided,div_sub_one h.ne',div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h)]
  exact (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) my.le) i).trans_eq (by ring)

private theorem error_nonneg (m : Density n) (X A : Space n → ℝ) :
    0 ≤ errorCost m X A :=
  integral_nonneg_of_ae (m.pos.mono fun _ p => mul_nonneg (sq_nonneg _) p.le)

private theorem error_one (m : Density n) (X : Space n → ℝ) :
    errorCost m X (fun _ => 1) = gapCost m X := rfl

private theorem error_swap (m : Density n) (X A : Space n → ℝ) :
    errorCost m X A = errorCost m A X := by
  unfold errorCost
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-! ## Comparison of the residual with a perturbation of the fixed optimizer

We retain the part on which the relative error is small and the moving
marginal is at most twice the fixed one. Multiplication by the square
root of the density ratio is an isometry on this part. The discarded
part has a positive scalar cost, even at a zero of a competitor.
-/

private def keep (a m : Density n) (U : Space n → ℝ) (δ : ℝ) :=
  {x | (U x - 1)^2 ≤ δ} ∩ {x | a.val x ≤ 2*m.val x}

private def trimmed (a m : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :=
  1 + (keep a m U δ).indicator (fun y => U y-1) x

private def carried (a m : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :=
  1 + (trimmed a m U δ x-1)*√(a.val x)/√(m.val x)

private def discarded (a m : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :=
  (U x-1)^2/δ + 2*fracLoss (a.val x) (m.val x)

private theorem keep_meas {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (m : Density n) (δ : ℝ) : NullMeasurableSet (keep a m U δ) volume := by
  have i := u.1.aemeasurable.sub (aemeasurable_const (b := (1:ℝ)))
  exact (nullMeasurableSet_le (i.pow_const 2) aemeasurable_const).inter
    (nullMeasurableSet_le a.int.1.aemeasurable (aemeasurable_const.mul m.int.1.aemeasurable))

private theorem trim_meas {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (m : Density n) (δ : ℝ) : AEStronglyMeasurable (trimmed a m U δ) volume :=
  aestronglyMeasurable_const.add (((u.1.aemeasurable.sub aemeasurable_const).indicator₀
    (keep_meas u m δ)).aestronglyMeasurable)

private theorem carried_meas {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (m : Density n) (δ : ℝ) : AEStronglyMeasurable (carried a m U δ) volume :=
  aestronglyMeasurable_const.add (((((trim_meas u m δ).sub aestronglyMeasurable_const).mul
    (continuous_sqrt.comp_aestronglyMeasurable a.int.1)).aemeasurable.div
      (continuous_sqrt.comp_aestronglyMeasurable m.int.1).aemeasurable).aestronglyMeasurable)

private theorem trim_yes {a m : Density n} {U : Space n → ℝ} {δ : ℝ} {x : Space n}
    (h : x ∈ keep a m U δ) : trimmed a m U δ x = U x := by
  rw [trimmed,indicator_of_mem h,add_sub_cancel]

private theorem trim_no {a m : Density n} {U : Space n → ℝ} {δ : ℝ} {x : Space n}
    (h : x ∉ keep a m U δ) : trimmed a m U δ x = 1 := by
  rw [trimmed,indicator_of_notMem h,add_zero]

private theorem carry_vector {m : Density n} (a : Density n) (U : Space n → ℝ) (δ : ℝ)
    {x : Space n} (k : 0 < m.val x) :
    (carried a m U δ x-1)*√(m.val x) = (trimmed a m U δ x-1)*√(a.val x) := by
  rw [carried,add_sub_cancel_left,div_mul_cancel₀ _ (sqrt_pos.mpr k).ne']

private theorem carry_sq {a m : Density n} (U : Space n → ℝ) (δ : ℝ)
    {x : Space n} (j : 0 < a.val x) (k : 0 < m.val x) :
    (carried a m U δ x-1)^2*m.val x = (trimmed a m U δ x-1)^2*a.val x := by
  simpa only [mul_pow,sq_sqrt j.le,sq_sqrt k.le] using
    congrArg (fun t : ℝ => t ^ (2:ℕ)) (carry_vector a U δ k)

private theorem trim_sq (a m : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :
    (trimmed a m U δ x-1)^2 ≤ (U x-1)^2 := by
  by_cases h : x ∈ keep a m U δ
  · rw [trim_yes h]
  rw [trim_no h,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

private theorem crop_bound {a m : Density n} (U : Space n → ℝ) {δ : ℝ} (p : 0 < δ)
    {x : Space n} (j : 0 < a.val x) (k : 0 < m.val x) :
    (trimmed a m U δ x-1)^2 ≤ 2*δ ∧ (carried a m U δ x-1)^2 ≤ 2*δ := by
  constructor
  · by_cases h : x ∈ keep a m U δ
    · rw [trim_yes h]
      exact h.1.trans (by linarith)
    rw [trim_no h,sub_self]
    nlinarith
  apply le_of_mul_le_mul_right _ k
  rw [carry_sq U δ j k]
  by_cases h : x ∈ keep a m U δ
  · rw [trim_yes h,mul_comm 2 δ,mul_assoc]
    exact mul_le_mul h.1 h.2 j.le p.le
  rw [trim_no h,sub_self]
  norm_num
  positivity

private theorem crop_coord {m : Density n} {U : Space n → ℝ} {δ : ℝ}
    (_p : 0 < δ) (l : 2*δ < 1) (u : AEStronglyMeasurable U volume)
    (k : ∀ᵐ x, (U x-1)^2 ≤ 2*δ) : Coord m U := by
  have r : ∀ᵐ x, 0 ≤ U x ∧ U x^2 ≤ 4 := by
    filter_upwards [k] with x hx
    have h : U x ∈ Icc (0:ℝ) 2 := by constructor <;> nlinarith
    exact ⟨h.1,by nlinarith [h.2]⟩
  refine ⟨u,r.mono fun _ h => h.1,(m.int.const_mul 4).mono'
    (by simp only [sq]; exact (u.mul u).mul m.int.1) ?_⟩
  filter_upwards [r,m.pos] with x hx mx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) mx.le)]
  exact mul_le_mul_of_nonneg_right hx.2 mx.le

private theorem crop_data {a : Density n} {U : Space n → ℝ} (u : Coord a U) (m : Density n)
    {δ : ℝ} (p : 0 < δ) (l : 2*δ < 1) :
    Coord a (trimmed a m U δ) ∧ Coord m (carried a m U δ) ∧
    gapCost m (carried a m U δ) = gapCost a (trimmed a m U δ) ∧
    gapCost a (trimmed a m U δ) ≤ gapCost a U := by
  have i := (a.pos.and m.pos).mono fun _ h => crop_bound U p h.1 h.2
  have j := crop_coord (m := a) p l (trim_meas u m δ) (i.mono fun _ h => h.1)
  have k := crop_coord (m := m) p l (carried_meas u m δ) (i.mono fun _ h => h.2)
  exact ⟨j,k,integral_congr_ae ((a.pos.and m.pos).mono fun _ h => carry_sq U δ h.1 h.2),
    integral_mono_ae (gap_int j) (gap_int u) (a.pos.mono fun x h =>
      mul_le_mul_of_nonneg_right (trim_sq a m U δ x) h.le)⟩

private theorem crop_limit (a : ℕ → Density n) (m : Density n) (U : ℕ → Space n → ℝ)
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × Space n => trimmed (a z.1) m (U z.1) (δ z.1) z.2)
      (jointFilter volume) (𝓝 1) ∧
    Tendsto (fun z : ℕ × Space n => carried (a z.1) m (U z.1) (δ z.1) z.2)
      (jointFilter volume) (𝓝 1) := by
  have h (ε : ℝ) (pe : 0 < ε) : ∀ᶠ i in atTop, ∀ᵐ x,
      |trimmed (a i) m (U i) (δ i) x-1| < ε ∧ |carried (a i) m (U i) (δ i) x-1| < ε := by
    filter_upwards [q.eventually_lt_const (half_pos (sq_pos_of_pos pe))] with i hi
    filter_upwards [(a i).pos,m.pos] with x ax mx
    obtain ⟨j,k⟩ := crop_bound (U i) (p i) ax mx
    exact ⟨abs_lt.mpr (by constructor <;> nlinarith),abs_lt.mpr (by constructor <;> nlinarith)⟩
  exact ⟨uniform_iff.mpr fun ε pe => (h ε pe).mono fun _ H => H.mono fun _ hx => hx.1,
    uniform_iff.mpr fun ε pe => (h ε pe).mono fun _ H => H.mono fun _ hx => hx.2⟩

private theorem discard_nonneg {a : Density n} (m : Density n) (U : Space n → ℝ)
    {δ : ℝ} (p : 0 < δ) {x : Space n} (j : 0 < a.val x) :
    0 ≤ discarded a m U δ x := by
  unfold discarded fracLoss
  positivity

private theorem discard_ge {a m : Density n} {U : Space n → ℝ} {δ : ℝ} (p : 0 < δ)
    {x : Space n} (j : 0 < a.val x) (h : x ∉ keep a m U δ) :
    1 ≤ discarded a m U δ x := by
  unfold discarded fracLoss
  by_cases k : (U x-1)^2 ≤ δ
  · have r : ¬a.val x ≤ 2*m.val x := fun s => h ⟨k,s⟩
    have z : 1 ≤ 2*(|a.val x-m.val x|/a.val x) := by
      rw [← mul_div_assoc,le_div_iff₀ j]
      linarith [le_abs_self (a.val x-m.val x)]
    exact z.trans (le_add_of_nonneg_left (by positivity))
  exact ((one_le_div p).mpr (not_le.mp k).le).trans (le_add_of_nonneg_right (by positivity))

private def discardCost (a m : Density n) (U : Space n → ℝ) (δ : ℝ) :=
  gapCost a U/δ + 2*(∫ x, |a.val x-m.val x|)

private theorem discard_int {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (m : Density n) (δ : ℝ) :
    HasMass volume (fun x => discarded a m U δ x*a.val x) (discardCost a m U δ) := by
  have g : HasMass volume (fun x => (U x-1)^2*a.val x) (gapCost a U) := ⟨gap_int u,rfl⟩
  exact (((g.scale (1/δ)).add ((frac_integral a m).scale 2))).change
    (fun x => by unfold discarded; ring) (by unfold discardCost; ring)

private theorem discard_limit {a : ℕ → Density n} {U : ℕ → Space n → ℝ} {δ : ℕ → ℝ}
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (d : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0))
    (k : ∀ᶠ i in atTop, gapCost (a i) (U i) ≤ δ i^2) :
    Tendsto (fun i => discardCost (a i) m (U i) (δ i)) atTop (𝓝 0) := by
  have l := q.add (d.const_mul 2)
  rw [mul_zero,add_zero] at l
  refine squeeze_zero' ?_ ?_ l
  · exact Eventually.of_forall fun i => add_nonneg (div_nonneg (gap_nonneg _ _) (p i).le)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [k] with i hi
  exact add_le_add ((div_le_iff₀ (p i)).mpr (by rwa [← sq])) le_rfl

private def signedDisplacement (a : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :=
  (U x-1)*√(a.val x)/δ

private theorem displacement_ball {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    {δ : ℝ} (p : 0 < δ) (k : gapCost a U ≤ δ^2) :
    BallTest (signedDisplacement a U δ) := by
  have j : (fun x => signedDisplacement a U δ x ^ 2) =ᵐ[volume]
      (fun x => (U x-1)^2*a.val x / δ^2) := by
    filter_upwards [a.pos] with x hx
    rw [signedDisplacement,div_pow,mul_pow,sq_sqrt hx.le]
  refine ⟨((((u.1.sub aestronglyMeasurable_const).mul
    (continuous_sqrt.comp_aestronglyMeasurable a.int.1)).aemeasurable.div
      aemeasurable_const).aestronglyMeasurable),((gap_int u).div_const _).congr j.symm,?_⟩
  rw [integral_congr_ae j,integral_div]
  exact (div_le_one (sq_pos_of_pos p)).mpr k

private theorem exponent_limits (o : IsUnweightedSymmetric e)
    (h : ∀ i, based e (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0)) :
    Tendsto (fun i => (E i).p) atTop (𝓝 e.p) ∧ Tendsto (fun i => (E i).q) atTop (𝓝 e.q) := by
  have z := coord_limit o h t
  have i : Tendsto (fun i => 1/(E i).p) atTop (𝓝 (1/e.p)) := z.fst_nhds
  have j : Tendsto (fun i => 1/(E i).q) atTop (𝓝 (1/e.q)) := z.snd_nhds.fst_nhds
  simpa only [one_div,inv_inv] using!
    And.intro (i.inv₀ (one_div_pos.mpr e.p_pos).ne') (j.inv₀ (one_div_pos.mpr e.q_pos).ne')

private def slotCost (p : ℝ) (a : Density n) (U : Space n → ℝ) :=
  ∫ x, scalarCost p (U x)*a.val x

private theorem slotCost_int {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    {p : ℝ} (h : 1 < p) : Integrable (fun x => scalarCost p (U x)*a.val x) := by
  have i : AEMeasurable (fun x => scalarCost p (U x)) volume :=
    (((u.1.aemeasurable.pow_const 2).sub aemeasurable_const).div aemeasurable_const).sub
      ((u.1.aemeasurable.pow_const _).sub aemeasurable_const)
  apply (gap_int u).mono' (i.mul a.int.1.aemeasurable).aestronglyMeasurable
  filter_upwards [a.pos,u.2.1] with x hx j
  obtain ⟨l,k⟩ := scalar_sandwich h j
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg ((mul_nonneg (kappa_pos h).le (sq_nonneg _)).trans l) hx.le)]
  exact mul_le_mul_of_nonneg_right k hx.le

private theorem crop_scalar {a : ℕ → Density n} {U : ℕ → Space n → ℝ} {δ P : ℕ → ℝ}
    {p : ℝ} (h : 1 < p) (t : Tendsto P atTop (𝓝 p)) (m : Density n)
    (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ i in atTop, let Z := carried (a i) m (U i) (δ i)
      slotCost p m Z + kappa p/2 * (gapCost (a i) (U i)-gapCost m Z) ≤
        slotCost (P i) (a i) (U i) + ε*δ i^2 := by
  obtain ⟨v,w⟩ := crop_limit a m U s q
  have i := (power_tendsto h (t.comp (joint_index volume)) tendsto_const_nhds v).2
  have j := (power_tendsto h tendsto_const_nhds tendsto_const_nhds w).2
  have k := (j.sub i).eventually_lt_const (show dq p - dq p < ε by simpa)
  have K : Tendsto (fun i => kappa (P i)) atTop (𝓝 (kappa p)) :=
    (tendsto_const_nhds.min (t.sub_const 1)).div t (zero_lt_one.trans h).ne'
  have J : ∀ᶠ i in atTop, ∀ᵐ x,
      curvPower p (carried (a i) m (U i) (δ i) x) -
      curvPower (P i) (trimmed (a i) m (U i) (δ i) x) < ε ∧
      0 < trimmed (a i) m (U i) (δ i) x ∧ 0 < carried (a i) m (U i) (δ i) x :=
    k.and ((v.eventually_const_lt zero_lt_one).and (w.eventually_const_lt zero_lt_one))
  filter_upwards [J,u,t.eventually_const_lt h,K.eventually_const_lt (half_lt_self (kappa_pos h)),
    q.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with r jr ur hr kr qr
  have z := (crop_data ur.1 m (s r) (by linarith)).2.1
  have ca := slotCost_int ur.1 hr
  have cm := slotCost_int z h
  have ga := gap_int ur.1
  have gm := gap_int z
  have sub : Integrable (fun x => (U r x-1)^2*(a r).val x -
      (carried (a r) m (U r) (δ r) x-1)^2*m.val x) := ga.sub gm
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ur.2 pe.le))
  unfold slotCost gapCost
  rw [← integral_sub ga gm,← integral_const_mul,← integral_const_mul ε,← integral_add cm
    (sub.const_mul _),← integral_add ca (ga.const_mul _)]
  apply integral_mono_ae (cm.add (sub.const_mul _)) (ca.add (ga.const_mul _))
  filter_upwards [jr,(a r).pos,m.pos,ur.1.2.1] with x hx ax mx ux
  simp only [Pi.add_apply]
  rw [curvPower_eq p hx.2.2,mul_assoc,carry_sq (U r) (δ r) ax mx]
  by_cases H : x ∈ keep (a r) m (U r) (δ r)
  · have h₁ := hx.1
    have h₂ := hx.2.1
    rw [trim_yes H] at h₁ h₂ ⊢
    rw [sub_self,mul_zero,add_zero,curvPower_eq _ h₂,mul_assoc (curvPower _ _ )]
    exact (mul_le_mul_of_nonneg_right (sub_lt_iff_lt_add'.mp h₁).le
      (mul_nonneg (sq_nonneg _) ax.le)).trans_eq (by ring)
  have g := (scalar_sandwich hr ux).1
  rw [trim_no H,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add,sub_zero]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right kr.le (sq_nonneg _)).trans g) ax.le).trans
    (le_add_of_nonneg_right (by positivity))

private def mixedPart (e : BareExponents n) (a c : Density n) (U V : Space n → ℝ) (δ : ℝ) :=
  (slotCost e.p a U + slotCost e.q c V - energy e a c U V)/δ^2

private def mixedTerm (e : BareExponents n) (a c : Density n) (U V : Space n → ℝ) (δ : ℝ)
    (z : Space n × Space n) :=
  (U z.1^(2/e.p)-1)*(V z.2^(2/e.q)-1)/δ^2 * prob e a c z

private theorem mixed_mass (f : value e m w = sharpConst e.toGlobal)
    {U V : Space n → ℝ} (u : Coord m U) (v : Coord w V) (δ : ℝ) :
    HasMass (baseMeasure n) (mixedTerm e m w U V δ) (mixedPart e m w U V δ) := by
  have i := weighted_first f (u := fun x => scalarCost e.p (U x)) (slotCost_int u e.hp)
  have j := weighted_last f (u := fun x => scalarCost e.q (V x)) (slotCost_int v e.hq)
  refine ((((i.add j).sub (energy_mass f u v)).scale (1/δ^2))).change (fun z => ?_) ?_
  · unfold mixedTerm scalarCost energyTerm
    ring
  unfold mixedPart slotCost
  ring

private def cutSet (a c m w : Density n) (U V : Space n → ℝ) (δ : ℝ) :=
  (keep a m U δ ×ˢ keep c w V δ)ᶜ

private theorem cut_probability {a c : Density n}
    (f : value e a c = sharpConst e.toGlobal)
    {U V : Space n → ℝ} (u : Coord a U) (v : Coord c V) (m w : Density n)
    {δ : ℝ} (p : 0 < δ) :
    (∫ z in cutSet a c m w U V δ, prob e a c z ∂baseMeasure n) ≤
      discardCost a m U δ + discardCost c w V δ := by
  have x := discard_int u m δ
  have y := discard_int v w δ
  have h := (weighted_first f x.1).add (weighted_last f y.1)
  rw [x.2,y.2] at h
  have s : NullMeasurableSet (cutSet a c m w U V δ) (baseMeasure n) :=
    ((keep_meas u m δ).prod (keep_meas v w δ)).compl
  have z : ∀ᵐ z ∂baseMeasure n, 0 ≤ discarded a m U δ z.1 ∧ 0 ≤ discarded c w V δ z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.pos,
      Measure.quasiMeasurePreserving_snd.ae c.pos] with z l r
    exact ⟨discard_nonneg m U p l,discard_nonneg w V p r⟩
  rw [← h.2]
  refine le_trans ?_ (setIntegral_le_integral (s := cutSet a c m w U V δ) h.1
    (z.mono fun z k => add_nonneg (mul_nonneg k.1 (div_pos (exp_pos _) (sharpConst_pos _)).le)
      (mul_nonneg k.2 (div_pos (exp_pos _) (sharpConst_pos _)).le)))
  refine setIntegral_mono_on_ae₀ (prob_integral _ _ _).1.integrableOn h.1.integrableOn s ?_
  filter_upwards [z,Measure.quasiMeasurePreserving_fst.ae a.pos,
    Measure.quasiMeasurePreserving_snd.ae c.pos] with y ky l r yr
  rw [← add_mul]
  refine le_mul_of_one_le_left (div_pos (exp_pos _) (sharpConst_pos _)).le ?_
  by_cases b : y.1 ∈ keep a m U δ
  · exact (discard_ge p r (show y.2 ∉ keep c w V δ from fun k => yr ⟨b,k⟩)).trans
      (le_add_of_nonneg_left ky.1)
  exact (discard_ge p l b).trans (le_add_of_nonneg_right ky.2)

private theorem mixed_cut {a c : Density n} (f : value e a c = sharpConst e.toGlobal)
    {U V : Space n → ℝ} (u : Coord a U) (v : Coord c V) (m w : Density n)
    {δ : ℝ} (p : 0 < δ) (l : 2*δ < 1) :
    |mixedPart e a c U V δ -
      mixedPart e a c (trimmed a m U δ) (trimmed c w V δ) δ| ≤
      ∫ z in cutSet a c m w U V δ,
        remainderProd e δ U V (fun _ => 1) (fun _ => 1) z * prob e a c z ∂baseMeasure n := by
  have x := mixed_mass f u v δ
  have y := mixed_mass f (crop_data u m p l).1 (crop_data v w p l).1 δ
  have h := x.sub y
  rw [← h.2,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := cutSet a c m w U V δ) (fun z hz => ?_)]
  · apply setIntegral_congr_fun₀ ((keep_meas u m δ).prod (keep_meas v w δ)).compl
    intro z hz
    have k : mixedTerm e a c (trimmed a m U δ) (trimmed c w V δ) δ z = 0 := by
      by_cases b : z.1 ∈ keep a m U δ
      · have j : z.2 ∉ keep c w V δ := fun r => hz ⟨b,r⟩
        simp only [mixedTerm,trim_no j,one_rpow,sub_self,mul_zero,zero_div,zero_mul]
      simp only [mixedTerm,trim_no b,one_rpow,sub_self,zero_mul,zero_div]
    have j : 0 < prob e a c z := div_pos (exp_pos _) (sharpConst_pos _)
    dsimp only
    rw [k,sub_zero,Real.norm_eq_abs,mixedTerm,abs_mul,abs_div,abs_of_pos j,
      abs_of_nonneg (sq_nonneg δ),remainderProd,one_rpow,one_rpow]
  have h : z ∈ keep a m U δ ×ˢ keep c w V δ := not_not.mp hz
  simp only [mixedTerm,trim_yes h.1,trim_yes h.2,sub_self,norm_zero]

private def SmallGaps (a c : Density n) (U V : Space n → ℝ) (δ : ℝ) :=
  Coord a U ∧ Coord c V ∧ gapCost a U ≤ δ^2 ∧ gapCost c V ≤ δ^2

private theorem cut_limit {a c : ℕ → Density n} {U V : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} {η : ℝ} (j : 0 < η) (r : ∀ᶠ i in atTop, powerRange (E i) η)
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    (d : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0))
    (f : Tendsto (fun i => ∫ x, |(c i).val x-w.val x|) atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i)) :
    Tendsto (fun i => mixedPart (E i) (a i) (c i) (U i) (V i) (δ i) -
      mixedPart (E i) (a i) (c i) (trimmed (a i) m (U i) (δ i)) (trimmed (c i) w (V i) (δ i))
        (δ i)) atTop (𝓝 0) := by
  let S := fun i => cutSet (a i) (c i) m w (U i) (V i) (δ i)
  have z : Tendsto (fun i => ∫ x in S i, prob (E i) (a i) (c i) x ∂baseMeasure n)
      atTop (𝓝 0) := by
    have y := (discard_limit (U := U) p q d (u.mono fun _ h => h.2.2.1)).add
      (discard_limit (U := V) p q f (u.mono fun _ h => h.2.2.2))
    rw [add_zero] at y
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg
      fun _ => (div_pos (exp_pos _) (sharpConst_pos _)).le) ?_ y
    exact u.mono fun i h => cut_probability (k i) h.1 h.2.1 m w (p i)
  have O : (1:ℝ) ∈ Icc (1/2:ℝ) 2 := by constructor <;> norm_num
  have t := mixed_vanish (X := U) (Y := V) (A := fun _ _ => 1) (B := fun _ _ => 1)
    j r p q k (u.mono fun i h => ⟨h.1,h.2.1,unit_coord _,unit_coord _,
      ae_of_all _ fun _ => O,ae_of_all _ fun _ => O,gap_control h.1 (p i) h.2.2.1,
      gap_control h.2.1 (p i) h.2.2.2⟩) z
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [u,t.eventually_lt_const pe,q.eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num)] with i hi ti qi
  rw [Real.dist_eq,sub_zero]
  exact (mixed_cut (k i) hi.1 hi.2.1 m w (p i) (by linarith)).trans_lt ti

private def fluctuation (U : Space n → ℝ) (δ : ℝ) (x : Space n) := (U x-1)/δ

private theorem fluctuation_mass {U : Space n → ℝ} (u : Coord m U) (δ : ℝ) :
    HasMass volume (fun x => (fluctuation U δ x)^2*m.val x) (gapCost m U/δ^2) := by
  simp only [fluctuation,div_pow,div_mul_eq_mul_div]
  exact ⟨(gap_int u).div_const _,integral_div _ _⟩

private theorem fluctuation_bounded {U : Space n → ℝ} (u : Coord m U) (δ : ℝ)
    (h : ∀ᵐ x, |U x-1| ≤ 1) : BTest volume (fluctuation U δ) := by
  refine ⟨((u.1.aemeasurable.sub aemeasurable_const).div aemeasurable_const).aestronglyMeasurable,
    1/|δ|,?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,fluctuation,abs_div]
  exact div_le_div_of_nonneg_right hx (abs_nonneg _)

private theorem fluctuation_int (j : value e m w = sharpConst e.toGlobal)
    {U V : Space n → ℝ} (u : Coord m U) (v : Coord w V) (δ : ℝ) :
    Integrable (fun z => fluctuation U δ z.1*fluctuation V δ z.2 * prob e m w z)
      (baseMeasure n) ∧
    (∫ z, |fluctuation U δ z.1*fluctuation V δ z.2 * prob e m w z| ∂baseMeasure n) ≤
       gapCost m U/δ^2 + gapCost w V/δ^2 := by
  have i := fluctuation_mass u δ
  have l := fluctuation_mass v δ
  have r := (weighted_first j i.1).add (weighted_last j l.1)
  rw [i.2,l.2] at r
  have b : ∀ z, |fluctuation U δ z.1*fluctuation V δ z.2*prob e m w z| ≤
      fluctuation U δ z.1^2*prob e m w z + fluctuation V δ z.2^2*prob e m w z := by
    intro z
    have g : 0 < prob e m w z := div_pos (exp_pos _) (sharpConst_pos _)
    rw [abs_mul,abs_of_pos g,← add_mul]
    apply mul_le_mul_of_nonneg_right _ g.le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (fluctuation U δ z.1 + fluctuation V δ z.2),
      sq_nonneg (fluctuation U δ z.1 - fluctuation V δ z.2)]
  have t : AEStronglyMeasurable (fluctuation U δ) volume :=
    ((u.1.aemeasurable.sub aemeasurable_const).div aemeasurable_const).aestronglyMeasurable
  have s : AEStronglyMeasurable (fluctuation V δ) volume :=
    ((v.1.aemeasurable.sub aemeasurable_const).div aemeasurable_const).aestronglyMeasurable
  have a := r.1.mono' ((t.comp_fst.mul s.comp_snd).mul (prob_integral e m w).1.1)
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact b z))
  exact ⟨a,(integral_mono a.abs r.1 b).trans_eq r.2⟩

private theorem mixed_linear {a c : ℕ → Density n} (j : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i)
    {U V : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i))
    (x : Tendsto (fun z : ℕ × Space n => U z.1 z.2) (jointFilter volume) (𝓝 1))
    (y : Tendsto (fun z : ℕ × Space n => V z.1 z.2) (jointFilter volume) (𝓝 1))
    (l : Tendsto (fun i => (E i).p) atTop (𝓝 e.p))
    (r : Tendsto (fun i => (E i).q) atTop (𝓝 e.q)) :
    Tendsto (fun i => mixedPart (E i) (a i) (c i) (U i) (V i) (δ i) -
      (2/e.p*(2/e.q))*coupling (E i) (a i) (c i)
        (fluctuation (U i) (δ i)) (fluctuation (V i) (δ i))) atTop (𝓝 0) := by
  have X := x.comp joint_left
  have Y := y.comp joint_right
  have I := joint_index (baseMeasure n)
  have h := ((power_tendsto e.hp (l.comp I) tendsto_const_nhds X).1.mul
    (power_tendsto e.hq (r.comp I) tendsto_const_nhds Y).1)
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  have R := Metric.tendsto_nhds.mp h (ε/3) (by positivity)
  simp only [Real.dist_eq] at R
  have s : ∀ᶠ i in atTop, ∀ᵐ z ∂baseMeasure n, 0 < U i z.1 ∧ 0 < V i z.2 ∧
      |secPower (E i).p 1 (U i z.1)*secPower (E i).q 1 (V i z.2)-2/e.p*(2/e.q)| < ε/3 :=
    (X.eventually_const_lt zero_lt_one).and ((Y.eventually_const_lt zero_lt_one).and
      R)
  filter_upwards [u,s] with i hi si
  have m := mixed_mass (j i) hi.1 hi.2.1 (δ i)
  obtain ⟨t,w⟩ := fluctuation_int (j i) hi.1 hi.2.1 (δ i)
  have g := sq_pos_of_pos (p i)
  have v := w.trans (add_le_add ((div_le_one g).mpr hi.2.2.1) ((div_le_one g).mpr hi.2.2.2))
  rw [Real.dist_eq,sub_zero,← m.2,coupling,← integral_const_mul,← integral_sub m.1
    (t.const_mul _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono_ae
    (m.1.sub (t.const_mul _)).norm (t.abs.const_mul (ε/3)) ?_).trans_lt ?_)
  · filter_upwards [si] with z hz
    obtain ⟨a₁,b,d⟩ := hz
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    let B := fluctuation (U i) (δ i) z.1*fluctuation (V i) (δ i) z.2*prob (E i) (a i) (c i) z
    have w : mixedTerm (E i) (a i) (c i) (U i) (V i) (δ i) z =
        (secPower (E i).p 1 (U i z.1)*secPower (E i).q 1 (V i z.2))*B := by
      have g₁ := secPower_eq (E i).p zero_lt_one a₁
      have g₂ := secPower_eq (E i).q zero_lt_one b
      rw [one_rpow] at g₁ g₂
      rw [mixedTerm,g₁,g₂]
      unfold B fluctuation
      ring
    rw [w,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right d.le (abs_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left v (show 0 ≤ ε/3 by positivity)).trans_lt (by linarith)

private theorem fluctuation_kernel {a c : Density n} {U V : Space n → ℝ} {δ : ℝ}
    {z : Space n × Space n} (p : 0 < a.val z.1) (q : 0 < c.val z.2) (e : BareExponents n) :
    fluctuation U δ z.1*fluctuation V δ z.2*prob e a c z =
      signedDisplacement a U δ z.1*signedDisplacement c V δ z.2*halfKernel e a c z := by
  have x := sqrt_pos.mpr p
  have y := sqrt_pos.mpr q
  unfold fluctuation signedDisplacement halfKernel
  rw [show (U z.1-1)*√(a.val z.1)/δ*((V z.2-1)*√(c.val z.2)/δ) =
    (U z.1-1)/δ*((V z.2-1)/δ)*(√(a.val z.1)*√(c.val z.2)) by ring,mul_assoc _ (√(a.val z.1)*√(c.val z.2)),
    mul_div_cancel₀ _ (mul_pos x y).ne']

private theorem carry_mixed {a c : ℕ → Density n} (H : OperatorLimit e E m w a c)
    (b : value e m w = sharpConst e.toGlobal)
    (k : ∀ i, value (E i) (a i) (c i) = sharpConst (E i).toGlobal)
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {U V : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i)) :
    Tendsto (fun i => coupling (E i) (a i) (c i)
      (fluctuation (trimmed (a i) m (U i) (δ i)) (δ i)) (fluctuation (trimmed (c i) w (V i) (δ i)) (δ i)) -
      coupling e m w (fluctuation (carried (a i) m (U i) (δ i)) (δ i))
        (fluctuation (carried (c i) w (V i) (δ i)) (δ i))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [u,H ε pe,q.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hi' qi
  obtain ⟨x,y,_,l⟩ := crop_data hi.1 m (p i) (by linarith)
  obtain ⟨z,s,_,r⟩ := crop_data hi.2.1 w (p i) (by linarith)
  have a' := (fluctuation_int (k i) x z (δ i)).1
  have c' := (fluctuation_int b y s (δ i)).1
  obtain ⟨_,B⟩ := hi' _ _ (displacement_ball x (p i) (l.trans hi.2.2.1))
    (displacement_ball z (p i) (r.trans hi.2.2.2))
  rw [Real.dist_eq,sub_zero,coupling,coupling,← integral_sub a' c',← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt (lt_of_eq_of_lt (integral_congr_ae ?_) B)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (a i).pos,
    Measure.quasiMeasurePreserving_snd.ae (c i).pos,
    Measure.quasiMeasurePreserving_fst.ae m.pos,Measure.quasiMeasurePreserving_snd.ae w.pos]
    with t h j d f
  rw [Real.norm_eq_abs,fluctuation_kernel h j,fluctuation_kernel d f,halfError]
  simp only [signedDisplacement,carry_vector _ _ _ d,carry_vector _ _ _ f,← mul_sub,abs_mul]

private def proxy (a m : Density n) (U : Space n → ℝ) (δ : ℝ) :=
  fluctuation (carried a m U δ) δ

private def excess (a m : Density n) (U : Space n → ℝ) (δ : ℝ) :=
  gapCost a U/δ^2 - marginal m (proxy a m U δ)

private def quadPrice (e : BareExponents n) (m w : Density n) (x y : Space n → ℝ) :=
  dq e.p*marginal m x + dq e.q*marginal w y - (2/e.p*(2/e.q))*coupling e m w x y

private theorem law_l1 {a : ℕ → Density n} {T : ℕ → ℝ} {d : Space n → ℝ}
    (h : LawDiff volume T (fun i => (a i).val) m.val d) (p : ∀ i, 0 < T i)
    (t : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0) := by
  obtain ⟨K,_,l⟩ := LawDiff.speed h p (fun i => (a i).int) m.int
  have k := t.const_mul K
  rw [mul_zero] at k
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) l k

private theorem proxy_data {a : ℕ → Density n} {U : ℕ → Space n → ℝ} {δ : ℕ → ℝ}
    (m : Density n) (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2) :
    ∀ᶠ i in atTop, BTest volume (proxy (a i) m (U i) (δ i)) ∧
      0 ≤ excess (a i) m (U i) (δ i) ∧ marginal m (proxy (a i) m (U i) (δ i)) ≤ 1 := by
  have v := uniform_iff.mp (crop_limit a m U p q).2 1 zero_lt_one
  filter_upwards [u,v,q.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i h t k
  obtain ⟨_,z,r,s⟩ := crop_data h.1 m (p i) (by linarith)
  have l : marginal m (proxy (a i) m (U i) (δ i)) ≤ gapCost (a i) (U i)/(δ i)^2 :=
    (fluctuation_mass z (δ i)).2.le.trans
      (div_le_div_of_nonneg_right (r.le.trans s) (sq_nonneg _))
  exact ⟨fluctuation_bounded z _ (t.mono fun _ j => j.le),sub_nonneg.mpr l,
    l.trans ((div_le_one (sq_pos_of_pos (p i))).mpr h.2)⟩

private theorem proxy_scalar {a : ℕ → Density n} {U : ℕ → Space n → ℝ} {δ P : ℕ → ℝ}
    {p : ℝ} (h : 1 < p) (t : Tendsto P atTop (𝓝 p)) (m : Density n)
    (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ i in atTop, dq p*marginal m (proxy (a i) m (U i) (δ i)) +
      kappa p/2 * excess (a i) m (U i) (δ i) ≤
        slotCost (P i) (a i) (U i)/δ i^2 + 2*ε := by
  let Z := fun i => carried (a i) m (U i) (δ i)
  have l := (crop_limit a m U s q).2
  have c := (power_tendsto h tendsto_const_nhds tendsto_const_nhds l).2
  have k : ∀ᶠ i in atTop, ∀ᵐ x, dq p-ε < curvPower p (Z i x) ∧ 0 < Z i x :=
    (c.eventually_const_lt (sub_lt_self _ pe)).and (l.eventually_const_lt zero_lt_one)
  filter_upwards [k,crop_scalar h t m s q u ε pe,u,q.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2)] with i ki hi ui qi
  obtain ⟨_,z,r,b⟩ := crop_data ui.1 m (s i) (by linarith)
  have a₁ : (dq p-ε)*gapCost m (Z i) ≤ slotCost p m (Z i) := by
    rw [gapCost,← integral_const_mul,slotCost]
    apply integral_mono_ae ((gap_int z).const_mul _) (slotCost_int z h)
    filter_upwards [ki,m.pos] with x hx mx
    rw [curvPower_eq p hx.2,mul_assoc (curvPower _ _)]
    exact mul_le_mul_of_nonneg_right hx.1.le (mul_nonneg (sq_nonneg _) mx.le)
  have a₂ : gapCost m (Z i) ≤ δ i^2 := r.le.trans (b.trans ui.2)
  have a₃ : marginal m (proxy (a i) m (U i) (δ i)) = gapCost m (Z i)/δ i^2 :=
    (fluctuation_mass z _).2
  unfold excess
  rw [a₃]
  have g := sq_pos_of_pos (s i)
  apply le_of_mul_le_mul_right _ g
  rw [add_mul,add_mul,mul_assoc,mul_assoc (kappa p/2),sub_mul,
    div_mul_cancel₀ _ g.ne',div_mul_cancel₀ _ g.ne',div_mul_cancel₀ _ g.ne']
  dsimp only [Z] at *
  linarith only [hi,a₁,mul_le_mul_of_nonneg_left a₂ pe.le]

private theorem proxy_mixed {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {U V : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i)) :
    Tendsto (fun i => mixedPart (E i) (a i) (c i) (U i) (V i) (δ i) -
      (2/e.p*(2/e.q))*coupling e m w (proxy (a i) m (U i) (δ i)) (proxy (c i) w (V i) (δ i)))
      atTop (𝓝 0) := by
  obtain ⟨η,j,_,r⟩ := power_range o h t
  have k := H.2.2.2.1
  have T := cut_limit j r p q k (law_l1 H.2.2.2.2.1 g t) (law_l1 H.2.2.2.2.2.1 g t) u
  have b := carry_mixed (Laws.operator H o h g t) (Center.opt H.1) k p q u
  have v : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (trimmed (a i) m (U i) (δ i))
      (trimmed (c i) w (V i) (δ i)) (δ i) := by
    filter_upwards [u,q.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i ui qi
    obtain ⟨x,_,_,l⟩ := crop_data ui.1 m (p i) (by linarith)
    obtain ⟨y,_,_,s⟩ := crop_data ui.2.1 w (p i) (by linarith)
    exact ⟨x,y,l.trans ui.2.2.1,s.trans ui.2.2.2⟩
  obtain ⟨P,Q⟩ := exponent_limits o h t
  have S := mixed_linear k p v (crop_limit a m U p q).1 (crop_limit c w V p q).1 P Q
  have L := (T.add S).add (b.const_mul (2/e.p*(2/e.q)))
  rw [add_zero,mul_zero,add_zero] at L
  refine L.congr fun i => ?_
  unfold proxy
  ring

private def proxyPrice (e : BareExponents n) (a c m w : Density n)
    (U V : Space n → ℝ) (δ : ℝ) :=
  quadPrice e m w (proxy a m U δ) (proxy c w V δ) +
    kappa e.p/2 * excess a m U δ + kappa e.q/2 * excess c w V δ

private theorem proxy_lower {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {U V : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i))
    (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ i in atTop, proxyPrice e (a i) (c i) m w (U i) (V i) (δ i) <
      energy (E i) (a i) (c i) (U i) (V i)/δ i^2 + ε := by
  obtain ⟨P,Q⟩ := exponent_limits o h t
  have l := proxy_mixed o H h g t p q u
  have i := proxy_scalar e.hp P m p q (U := U) (a := a)
    (u.mono fun _ j => ⟨j.1,j.2.2.1⟩) (ε/6) (by positivity)
  have j := proxy_scalar e.hq Q w p q (U := V) (a := c)
    (u.mono fun _ j => ⟨j.2.1,j.2.2.2⟩) (ε/6) (by positivity)
  filter_upwards [i,j,l.eventually_lt_const (show 0 < ε/6 by positivity)] with r x y z
  unfold mixedPart at z
  rw [sub_div,add_div] at z
  unfold proxyPrice quadPrice
  linarith only [x,y,z,pe]

private theorem proxy_joint {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    {U V : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i))
    (z : ∀ ε > 0, ∀ᶠ i in atTop, energy (E i) (a i) (c i) (U i) (V i)/δ i^2 < ε) :
    ∀ ε > 0, ∀ᶠ i in atTop, proxyPrice e (a i) (c i) m w (U i) (V i) (δ i) < ε := by
  intro ε pe
  filter_upwards [proxy_lower o H h g t p q u _ (half_pos pe),z _ (half_pos pe)] with i hi ki
  exact hi.trans (by linarith only [ki])

private def massIncrement (a : Density n) (U : Space n → ℝ) (δ : ℝ) (x : Space n) :=
  (U x^2-1)*a.val x/(2*δ)

private theorem increment_int {a : Density n} {U : Space n → ℝ} (u : Coord a U) (δ : ℝ) :
    HasMass volume (massIncrement a U δ) ((coordMass a U - 1)/(2*δ)) := by
  have h : HasMass volume (fun x => U x^2*a.val x) (coordMass a U) := ⟨u.2.2,rfl⟩
  have k : HasMass volume a.val 1 := ⟨a.int,a.mass⟩
  exact ((h.sub k).scale (1/(2*δ))).change (fun x => by unfold massIncrement; ring) (by ring)

private theorem carry_increment_point {x a m ε δ : ℝ} (p : 0 < a) (q : 0 < m) (s : 0 < δ)
    (l : 0 < ε) :
    |(x^2-1)*a/(2*δ)-(x-1)*√a/√m/δ*m| ≤
      (x-1)^2*a/(2*δ)+ε*((x-1)^2*a/δ^2)+|a-m|/ε := by
  have u : (x^2-1)*a/(2*δ)-(x-1)*√a/√m/δ*m =
      (x-1)^2*a/(2*δ) + (x-1)*√a/δ*(√a-√m) := by
    rw [div_right_comm _ (√m),div_mul_eq_mul_div _ (√m) m,
      show (x-1)*√a/δ*m/√m = (x-1)*√a/δ*√m by
        rw [mul_div_assoc,div_sqrt]]
    rw [mul_sub _ (√a),show (x-1)*√a/δ*√a = (x-1)*a/δ by
      rw [div_mul_eq_mul_div,mul_assoc,← sq,sq_sqrt p.le]]
    ring
  rw [u]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (x-1)^2*a/(2*δ)),add_assoc]
  apply add_le_add le_rfl
  have h := hell_le p.le q.le
  unfold hell at h
  have t : ((x-1)*√a/δ)^2 = (x-1)^2*a/δ^2 := by rw [div_pow,mul_pow,sq_sqrt p.le]
  rw [← t]
  apply le_of_mul_le_mul_left _ l
  rw [mul_add,mul_div_cancel₀ _ l.ne',← abs_of_pos l,← abs_mul,abs_of_pos l,abs_le]
  constructor <;> nlinarith only [h,sq_nonneg (ε*((x-1)*√a/δ)+(√a-√m)),
    sq_nonneg (ε*((x-1)*√a/δ)-(√a-√m)),sq_nonneg (√a-√m),sq_nonneg (ε*((x-1)*√a/δ))]

private theorem discard_increment_point {x a ε δ : ℝ} (p : 0 < a) (s : 0 < δ) (l : 0 < ε) :
    |(x^2-1)*a/(2*δ)| ≤ (x-1)^2*a/(2*δ) + ε*((x-1)^2*a/δ^2)+a/ε := by
  rw [show (x^2-1)*a/(2*δ) = (x-1)^2*a/(2*δ) + (x-1)/δ*a by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (x-1)^2*a/(2*δ)),add_assoc,abs_mul,abs_of_pos p]
  have h : |(x-1)/δ| ≤ ε*((x-1)/δ)^2 + 1/ε := by
    apply le_of_mul_le_mul_left _ l
    rw [mul_add,mul_one_div_cancel l.ne',← abs_of_pos l,← abs_mul,abs_of_pos l,abs_le]
    constructor <;> nlinarith [sq_nonneg (ε*((x-1)/δ)-1),sq_nonneg (ε*((x-1)/δ)+1)]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right h p.le).trans_eq ?_
  ring

private def incBound (a m : Density n) (U : Space n → ℝ) (δ ε : ℝ) (x : Space n) :=
  (U x-1)^2*a.val x/(2*δ)+ε*((U x-1)^2*a.val x/δ^2) +
    |a.val x - m.val x|/ε + discarded a m U δ x*a.val x/ε

private theorem inc_dominated (a m : Density n) (U : Space n → ℝ) {δ ε : ℝ}
    (s : 0 < δ) (p : 0 < ε) :
    ∀ᵐ x, |massIncrement a U δ x - proxy a m U δ x*m.val x| ≤ incBound a m U δ ε x := by
  filter_upwards [a.pos,m.pos] with x ax mx
  unfold massIncrement proxy fluctuation carried incBound
  rw [add_sub_cancel_left]
  by_cases j : x ∈ keep a m U δ
  · rw [trim_yes j]
    exact (carry_increment_point ax mx s p).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (discard_nonneg m U s ax) ax.le) p.le))
  rw [trim_no j,sub_self,zero_mul,zero_div,zero_div,zero_mul,sub_zero]
  refine (discard_increment_point ax s p).trans (add_le_add
    (le_add_of_nonneg_right (by positivity)) ?_)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left ax.le (discard_ge s ax j)) p.le

private theorem inc_bound_int {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (m : Density n) (δ ε : ℝ) : HasMass volume (incBound a m U δ ε)
      (gapCost a U/(2*δ)+ε*(gapCost a U/δ^2)+(∫ x, |a.val x-m.val x|)/ε+
        discardCost a m U δ/ε) := by
  have i : HasMass volume (fun x => (U x-1)^2*a.val x) (gapCost a U) := ⟨gap_int u,rfl⟩
  have j : HasMass volume (fun x => |a.val x-m.val x|) (∫ x, |a.val x-m.val x|) :=
    ⟨(a.int.sub m.int).abs,rfl⟩
  exact ((((i.scale (1/(2*δ))).add (i.scale (ε/δ^2))).add (j.scale (1/ε))).add
    ((discard_int u m δ).scale (1/ε))).change (fun x => by unfold incBound; ring) (by ring)

/-! ## Physical constraints on the first variation -/

private theorem restricted_error {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g w : X → ℝ} {K : ℝ} (i : Integrable f μ) (j : Integrable g μ)
    (k : HasMass μ w K) (b : ∀ᵐ x ∂μ, |f x-g x| ≤ w x) (S : Set X) :
    |(∫ x in S, f x ∂μ) - ∫ x in S, g x ∂μ| ≤ K := by
  rw [← integral_sub i.integrableOn j.integrableOn,← k.2]
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_mono_ae (i.sub j).abs.integrableOn k.1.integrableOn b).trans
      (setIntegral_le_integral k.1 (b.mono fun _ h => (abs_nonneg _).trans h)))

private theorem proxy_increment {a : ℕ → Density n} {U : ℕ → Space n → ℝ} {δ : ℕ → ℝ}
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (d : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (S : Set (Space n)) :
    Tendsto (fun i => (∫ x in S, massIncrement (a i) (U i) (δ i) x) -
      ∫ x in S, proxy (a i) m (U i) (δ i) x*m.val x) atTop (𝓝 0) := by
  have l := discard_limit (U := U) p q d (u.mono fun _ h => h.2)
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  have t := (((q.div_const 2).add_const (ε/4)).add (d.div_const (ε/4))).add (l.div_const (ε/4))
  have h : (0:ℝ)/2+ε/4+0/(ε/4)+0/(ε/4) < ε := by rw [zero_div,zero_div]; linarith
  filter_upwards [t.eventually_lt_const h,u,proxy_data m p q u] with i ti ui bi
  have a₁ := restricted_error (increment_int ui.1 (δ i)).1 (BTest.int_mul bi.1 m.int)
    (inc_bound_int ui.1 m (δ i) (ε/4)) (inc_dominated _ _ _ (p i) (by positivity)) S
  rw [Real.dist_eq,sub_zero]
  refine a₁.trans_lt (lt_of_le_of_lt (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl) ti)
  · rw [div_le_iff₀ (by have := p i; positivity : 0 < 2*δ i)]
    exact ui.2.trans_eq (by ring)
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos (p i))).mpr ui.2)

private def measuredMass (a : Density n) (U : Space n → ℝ) (S : Set (Space n)) :=
  ∫ x in S, U x^2*a.val x

private def regionMass (a : Density n) (S : Set (Space n)) := ∫ x in S, a.val x

private theorem increment_mass {a : Density n} {U : Space n → ℝ} (u : Coord a U)
    (δ : ℝ) (S : Set (Space n)) :
    (∫ x in S, massIncrement a U δ x) = (measuredMass a U S-regionMass a S)/(2*δ) := by
  unfold measuredMass regionMass massIncrement
  simp only [sub_one_mul,integral_div,integral_sub u.2.2.integrableOn a.int.integrableOn]

private theorem restricted_transport {A U : Space n → ℝ} (a : Coord m A) (u : Coord m U)
    (k : ∀ᵐ x, A x ∈ Icc (1/2:ℝ) 2) {δ : ℝ} (p : 0 < δ)
    (b : gapCost m U ≤ δ^2) (l : δ ≤ 1) {ε : ℝ} (q : 0 < ε)
    (i : ∀ᵐ x, |A x^2-1| < ε) (S : Set (Space n)) :
    |(measuredMass m (A*U) S - measuredMass m A S) -
      (measuredMass m U S - regionMass m S)| ≤ ε*(5*δ) := by
  obtain ⟨z,f⟩ := mass_l1_bound u p b l
  have v := (product_coord a u k).2.2
  unfold measuredMass regionMass
  rw [← integral_sub v.integrableOn a.2.2.integrableOn,
    ← integral_sub u.2.2.integrableOn m.int.integrableOn]
  have h : HasMass volume (fun x => ε*(|U x^2-1| *m.val x)) (ε*∫ x, |U x^2-1| *m.val x) :=
    ⟨z.const_mul _,integral_const_mul _ _⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f q.le)
  refine restricted_error (v.sub a.2.2) (u.2.2.sub m.int) h ?_ S
  filter_upwards [m.pos,i] with x hx ix
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [show (A x*U x)^2*m.val x-A x^2*m.val x-(U x^2*m.val x-m.val x) =
    (A x^2-1)*((U x^2-1)*m.val x) by ring,abs_mul,abs_mul,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_right ix.le (mul_nonneg (abs_nonneg _) hx.le)

private theorem product_increment {a : ℕ → Density n} {U A : ℕ → Space n → ℝ} {δ : ℕ → ℝ}
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (w : Tendsto (fun x : ℕ × Space n => A x.1 x.2) (jointFilter volume) (𝓝 1))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (v : ∀ᶠ i in atTop, Coord (a i) (A i) ∧ ∀ᵐ x, A i x ∈ Icc (1/2:ℝ) 2)
    (S : Set (Space n)) :
    Tendsto (fun i => (measuredMass (a i) (A i*U i) S-measuredMass (a i) (A i) S)/(2*δ i) -
      ∫ x in S, massIncrement (a i) (U i) (δ i) x) atTop (𝓝 0) := by
  have j := ((w.pow 2).sub_const 1).abs
  rw [one_pow,sub_self,abs_zero] at j
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  have r : ∀ᶠ i in atTop, ∀ᵐ x, |A i x^2-1| < ε/6 :=
    j.eventually_lt_const (by positivity)
  filter_upwards [v,u,r,q.eventually_lt_const zero_lt_one] with i vi ui ri qi
  have l := restricted_transport vi.1 ui.1 vi.2 (p i) ui.2 qi.le
    (by positivity : 0 < ε/6) ri S
  have k := mul_pos two_pos (p i)
  rw [Real.dist_eq,sub_zero,increment_mass ui.1,← sub_div,abs_div,abs_of_pos k,div_lt_iff₀ k]
  exact l.trans_lt (by nlinarith [p i])

private def translatedRegion (m : Density n) (z : Space n) (S : Set (Space n)) :=
  regionMass (shifted m (-z)) S

private theorem region_shift_error {a : Density n} (C : Center e m w)
    (o : IsUnweightedSymmetric e) {v : Space n} (k : ‖v‖ = 1) {r : ℝ} (p : 0 < r)
    {M : ℝ} (h : ∀ᵐ x, ‖(exp (movingLog m v r x)-1)/r‖ ≤ M) (S : Set (Space n)) :
    |(measuredMass a (shiftRoot m v r) S - regionMass a S) -
      (translatedRegion m (r • v) S - regionMass m S)| ≤
      M*r*(∫ x, |a.val x-m.val x|) := by
  have u := (shiftRoot_coord C o k r a).2.2
  have y := (shifted m (-(r • v))).int
  have b : HasMass volume (fun x => M*r*|a.val x-m.val x|) (M*r*∫ x, |a.val x-m.val x|) :=
    ⟨(a.int.sub m.int).abs.const_mul _,integral_const_mul _ _⟩
  unfold measuredMass translatedRegion regionMass
  rw [← integral_sub u.integrableOn a.int.integrableOn,← integral_sub y.integrableOn m.int.integrableOn]
  refine restricted_error (u.sub a.int) (y.sub m.int) b ?_ S
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos p,div_le_iff₀ p] at hx
  simp only [Pi.sub_apply]
  rw [← shiftRoot_sq C v x r,← sub_one_mul,← sub_one_mul,← mul_sub,abs_mul,
    shiftRoot,sq,← exp_add,add_halves]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem region_shift_limit {a : ℕ → Density n} {T : ℕ → ℝ} {d : Space n → ℝ}
    (C : Center e m w) (o : IsUnweightedSymmetric e)
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {δ : ℕ → ℝ} (s : ∀ i, 0 < δ i) (v : ∀ᶠ i in atTop, r i*√(T i) ≤ δ i)
    (S : Set (Space n)) :
    Tendsto (fun i => ((measuredMass (a i) (shiftRoot m (V i) (r i)) S - regionMass (a i) S) -
      (translatedRegion m (r i • V i) S - regionMass m S))/(2*δ i)) atTop (𝓝 0) := by
  obtain ⟨M,u⟩ := exp_log_family C o k p z 1
  simp only [one_mul] at u
  obtain ⟨K,a₁,j⟩ := LawDiff.speed L g (fun i => (a i).int) m.int
  have l := t.sqrt.const_mul (|M| *K)
  rw [sqrt_zero,mul_zero] at l
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [u,j,v,l.eventually_lt_const pe] with i ui ji vi li
  have y := mul_pos two_pos (s i)
  have h := region_shift_error (a := a i) C o (k i) (p i) ui.2 S
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos y,div_lt_iff₀ y]
  refine h.trans_lt ?_
  calc
    _ ≤ |M| *r i*(K*T i) := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (p i).le)
      ji (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg (abs_nonneg _) (p i).le)
    _ = (|M| *K*√(T i))*(r i*√(T i)) := by
      rw [show |M| *K*√(T i)*(r i*√(T i)) = |M| *r i*(K*(√(T i))^2) by ring,sq_sqrt (g i).le]
    _ ≤ ε*δ i := mul_le_mul li.le vi (mul_nonneg (p i).le (sqrt_nonneg _)) pe.le
    _ < ε*(2*δ i) := by nlinarith [s i]

private def alignedRegion (a m : Density n) (X : Space n → ℝ) (z : Space n)
    (S : Set (Space n)) :=
  measuredMass a X S - regionMass a S = translatedRegion m z S - regionMass m S

private theorem proxy_region {a : ℕ → Density n} {T : ℕ → ℝ} {d : Space n → ℝ}
    (C : Center e m w) (o : IsUnweightedSymmetric e)
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0))
    (L : LawDiff volume T (fun i => (a i).val) m.val d)
    {V : ℕ → Space n} (k : ∀ i, ‖V i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {δ : ℕ → ℝ} (s : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (v : ∀ᶠ i in atTop, r i*√(T i) ≤ δ i)
    {U : ℕ → Space n → ℝ} (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (S : Set (Space n))
    (h : ∀ᶠ i in atTop, alignedRegion (a i) m (shiftRoot m (V i) (r i)*U i) (r i • V i) S) :
    Tendsto (fun i => ∫ x in S, proxy (a i) m (U i) (δ i) x*m.val x) atTop (𝓝 0) := by
  have b := proxy_increment s q (law_l1 L g t) u S
  have y := product_increment (A := fun i => shiftRoot m (V i) (r i)) s q
    (shiftRoot_limit C o k p z) u ((shiftRoot_range C o k p z).mono fun i hi =>
      ⟨shiftRoot_coord C o (k i) _ _,hi⟩) S
  have j := ((region_shift_limit C o g t L k p z s v S).add (y.add b)).neg
  rw [add_zero,add_zero,neg_zero] at j
  refine j.congr' ?_
  filter_upwards [h] with i hi
  unfold alignedRegion at hi
  rw [← hi]
  ring

private theorem align_univ {a : Density n} {X : Space n → ℝ} (u : coordMass a X = 1)
    (m : Density n) (z : Space n) : alignedRegion a m X z univ := by
  unfold coordMass at u
  simp only [alignedRegion,measuredMass,translatedRegion,regionMass,setIntegral_univ,
    Density.mass,u]

private theorem proxy_region_zero {a : ℕ → Density n} {U : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (d : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (S : Set (Space n)) (h : ∀ᶠ i in atTop, alignedRegion (a i) m (U i) 0 S) :
    Tendsto (fun i => ∫ x in S, proxy (a i) m (U i) (δ i) x*m.val x) atTop (𝓝 0) := by
  have y := (proxy_increment p q d u S).neg
  rw [neg_zero] at y
  refine y.congr' ?_
  filter_upwards [u,h] with i ui hi
  rw [increment_mass ui.1,hi]
  simp only [translatedRegion,regionMass,neg_zero,shifted,add_zero,sub_self,zero_div,zero_sub,neg_neg]

private def zeroRegions (a : ℕ → Density n) (U : ℕ → Space n → ℝ)
    (m : Density n) (δ : ℕ → ℝ) (D : Set (Set (Space n))) :=
  ∀ S ∈ D, Tendsto (fun i => ∫ x in S, proxy (a i) m (U i) (δ i) x*m.val x) atTop (𝓝 0)

private theorem proxy_mass {a : ℕ → Density n} {U : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (d : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2)
    (h : ∀ᶠ i in atTop, coordMass (a i) (U i) = 1) :
    Tendsto (fun i => ∫ x, proxy (a i) m (U i) (δ i) x*m.val x) atTop (𝓝 0) := by
  simpa only [setIntegral_univ] using proxy_region_zero p q d u univ
    (h.mono fun i hi => align_univ hi m 0)

private theorem model_region {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {u : Space n → ℝ} {x : Lp ℝ 2 S.probU}
    (a : (x : Space n → ℝ) =ᵐ[volume] u) {D : Set (Space n)} (h : MeasurableSet D) :
    (∫ z in D, x z ∂S.probU) = ∫ z in D, u z*m.val z := by
  rw [← integral_indicator h,← integral_indicator h,j.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [a,m.pos] with z hz p
  by_cases k : z ∈ D
  · simp only [indicator_of_mem k,hz,Density.input,one_div,rpow_inv_rpow p.le e.p_pos.ne']
  simp only [indicator_of_notMem k,zero_mul]

private def Detects (S : CenteredSolution e.toGlobal) (D : Set (Set (Space n))) :=
  (∀ R ∈ D, MeasurableSet R) ∧
  ∀ x : Lp ℝ 2 S.probU, x ∈ S.linKer → (∀ R ∈ D, (∫ z in R, x z ∂S.probU) = 0) → x = 0

/-! ## Removal of the tangent space by mass constraints

The interaction is continuous along weakly convergent bounded sequences.
The two norms are lower semicontinuous. Thus a vanishing upper bound
forces the weak limit into the critical space. Testing on a collection
of regions that separates the modes forces the interaction itself to
vanish. The scalar costs then control the entire residual.
-/

open private model_apply from HlsLean.Foundations.LocalBianchiEgnell

private theorem model_flat {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (x : Lp ℝ 2 S.probU) (y : Lp ℝ 2 S.probV) (c : (∫ z, x z ∂S.probU) = 0)
    (k : dq e.p*‖x‖^2+dq e.q*‖y‖^2-2/e.p*(2/e.q)*⟪x,S.fullOp y⟫ ≤ 0) :
    x ∈ S.linKer := by
  have h := model_apply j.1 j.2.1 j.2.2.1 j.2.2.2
    (fun μ ν C => ∀ X : Lp ℝ 2 μ, ∀ Y : Lp ℝ 2 ν, (∫ z, X z ∂μ) = 0 →
      dq e.p*‖X‖^2 + dq e.q*‖Y‖^2 - 2/e.p*(2/e.q)*⟪X,C Y⟫ ≤ 0 →
      X = (e.P*e.Q) • C ((C†) X)) (by
      intro D R _ _ _ _ X Y hx hy
      refine (TwoSlot.Physical.equality_case R (W := X) (Z := Y) hx le_rfl le_rfl ?_).2.2.1
      simp only [BareExponents.toGlobal_p,BareExponents.toGlobal_r,sub_self,mul_zero,zero_add]
      rwa [show 4/(e.p*e.q) = 2/e.p*(2/e.q) by ring])
  exact S.mem_linKer_iff.mpr (h x y c k)

private theorem weak_regions {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {x : ℕ → Lp ℝ 2 μ} {X : Lp ℝ 2 μ}
    (k : ∀ v, Tendsto (fun i => ⟪x i,v⟫) atTop (𝓝 ⟪X,v⟫)) {D : Set (Space n)}
    (h : MeasurableSet D) :
    Tendsto (fun i => ∫ z in D, x i z ∂μ) atTop (𝓝 (∫ z in D, X z ∂μ)) := by
  let f := D.indicator (fun _ => (1:ℝ))
  have a : MemLp f 2 μ := (memLp_const 1).indicator h
  have b (u : Lp ℝ 2 μ) : ⟪u,a.toLp f⟫ = ∫ z in D, u z ∂μ := by
    rw [L2.inner_def,← integral_indicator h]
    refine integral_congr_ae ?_
    filter_upwards [a.coeFn_toLp] with z hz
    by_cases p : z ∈ D <;> simp [hz,f,p,RCLike.inner_apply]
  simpa only [b] using k (a.toLp f)

private theorem weak_lower {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : 2*⟪x,y⟫ - ‖y‖^2 ≤ ‖x‖^2 := by
  have j := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at j
  linarith

private theorem weak_flat_limit {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {x : ℕ → Lp ℝ 2 S.probU} {y : ℕ → Lp ℝ 2 S.probV}
    {X : Lp ℝ 2 S.probU} {Y : Lp ℝ 2 S.probV}
    (u : ∀ i, ‖x i‖ ≤ 1) (v : ∀ i, ‖y i‖ ≤ 1)
    (l : ∀ z, Tendsto (fun i => ⟪x i,z⟫) atTop (𝓝 ⟪X,z⟫))
    (r : ∀ z, Tendsto (fun i => ⟪y i,z⟫) atTop (𝓝 ⟪Y,z⟫))
    (q : ∀ ε > 0, ∀ᶠ i in atTop, dq e.p*‖x i‖^2+dq e.q*‖y i‖^2-
      2/e.p*(2/e.q)*⟪x i,S.fullOp (y i)⟫ < ε)
    (b : ∃ c > 0, ∀ᶠ i in atTop, c ≤ 2/e.p*(2/e.q)*⟪x i,S.fullOp (y i)⟫)
    {D : Set (Set (Space n))} (d : Detects S D)
    (a : Tendsto (fun i => ∫ z, x i z ∂S.probU) atTop (𝓝 0))
    (k : ∀ R ∈ D, Tendsto (fun i => ∫ z in R, x i z ∂S.probU) atTop (𝓝 0)) : False := by
  have := S.probU_prob
  have A : (∫ z, X z ∂S.probU) = 0 := by
    have g := weak_regions l MeasurableSet.univ
    simp only [setIntegral_univ] at g
    exact tendsto_nhds_unique g a
  have B := (TwoSlot.compact_op_inner_tendsto S.fullOp (fullCompact S) zero_le_one u v l r).const_mul
    (2/e.p*(2/e.q))
  have t := ((((l X).const_mul 2).sub_const (‖X‖^2)).const_mul (dq e.p)).add
    ((((r Y).const_mul 2).sub_const (‖Y‖^2)).const_mul (dq e.q))
  have L := t.sub B
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,two_mul,two_mul,
    add_sub_cancel_right,add_sub_cancel_right] at L
  have h : dq e.p*‖X‖^2+dq e.q*‖Y‖^2-2/e.p*(2/e.q)*⟪X,S.fullOp Y⟫ ≤ 0 := by
    by_contra! H
    obtain ⟨ε,p,s⟩ := exists_between H
    obtain ⟨i,hi,ki⟩ := ((L.eventually_const_lt s).and (q ε p)).exists
    exact (hi.trans_le (sub_le_sub
      (add_le_add (mul_le_mul_of_nonneg_left (weak_lower (x i) X) (block_pos e.hp).le)
      (mul_le_mul_of_nonneg_left (weak_lower (y i) Y) (block_pos e.hq).le)) le_rfl)).not_ge ki.le
  have hx := d.2 X (model_flat j X Y A h) (fun R hr =>
    tendsto_nhds_unique (weak_regions l (d.1 R hr)) (k R hr))
  obtain ⟨c,hc,bc⟩ := b
  have z := ge_of_tendsto B bc
  rw [hx,inner_zero_left,mul_zero] at z
  exact hc.not_ge z

private theorem no_flat_model {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {D : Set (Set (Space n))} (d : Detects S D)
    {x y : ℕ → Space n → ℝ}
    (u : ∀ i, BTest volume (x i) ∧ marginal m (x i) ≤ 1)
    (v : ∀ i, BTest volume (y i) ∧ marginal w (y i) ≤ 1)
    (a : Tendsto (fun i => ∫ z, x i z*m.val z) atTop (𝓝 0))
    (k : ∀ R ∈ D, Tendsto (fun i => ∫ z in R, x i z*m.val z) atTop (𝓝 0))
    (q : ∀ ε > 0, ∀ᶠ i in atTop, quadPrice e m w (x i) (y i) < ε)
    (b : ∃ c > 0, ∀ᶠ i in atTop, c ≤ 2/e.p*(2/e.q)*coupling e m w (x i) (y i)) :
    False := by
  have := S.probU_prob
  have := S.probV_prob
  choose A ha using fun i => BTest.lift (u i).1 S.probU_ac S.volume_ac_probU
  choose B hb using fun i => BTest.lift (v i).1 S.probV_ac S.volume_ac_probV
  have r (i) := model_marginal j (ha i) (hb i)
  have s (i) := model_coupling j (u i).1 (v i).1 (ha i) (hb i)
  have l₁ (i) : ‖A i‖ ≤ 1 := by nlinarith [(r i).1.ge.trans (u i).2]
  have l₂ (i) : ‖B i‖ ≤ 1 := by nlinarith [(r i).2.ge.trans (v i).2]
  obtain ⟨φ,X,hφ,_,L⟩ := TwoSlot.hilbert_weak_subseq zero_le_one l₁
  obtain ⟨ψ,Y,hψ,_,R⟩ := TwoSlot.hilbert_weak_subseq (u := fun i => B (φ i)) zero_le_one
    (fun i => l₂ _)
  have h := (hφ.comp hψ).tendsto_atTop
  refine weak_flat_limit j (x := A ∘ (φ ∘ ψ)) (y := B ∘ (φ ∘ ψ)) (X := X) (Y := Y)
    (fun _ => l₁ _) (fun _ => l₂ _) (fun z => (L z).comp hψ.tendsto_atTop) R ?_ ?_ d ?_ ?_
  · intro ε pe
    filter_upwards [h.eventually (q ε pe)] with i hi
    unfold quadPrice at hi
    rw [(r _).1,(r _).2,s] at hi
    exact hi
  · obtain ⟨c,hc,bc⟩ := b
    refine ⟨c,hc,?_⟩
    filter_upwards [h.eventually bc] with i hi
    rw [s] at hi
    exact hi
  · refine (a.comp h).congr fun i => ?_
    simpa only [setIntegral_univ,Function.comp_apply] using! (model_region j (ha ((φ ∘ ψ) i)) MeasurableSet.univ).symm
  intro R hr
  exact ((k R hr).comp h).congr fun i => (model_region j (ha _) (d.1 R hr)).symm

private def priceFloor (e : BareExponents n) :=
  min (min (dq e.p) (dq e.q)) (min (kappa e.p/2) (kappa e.q/2))

private theorem priceFloor_pos (e : BareExponents n) : 0 < priceFloor e :=
  lt_min (lt_min (block_pos e.hp) (block_pos e.hq))
    (lt_min (half_pos (kappa_pos e.hp)) (half_pos (kappa_pos e.hq)))

private theorem proxy_bound (e : BareExponents n) {a c : Density n} {U V : Space n → ℝ}
    {δ : ℝ} (x : 0 ≤ excess a m U δ) (y : 0 ≤ excess c w V δ) :
    quadPrice e m w (proxy a m U δ) (proxy c w V δ) ≤ proxyPrice e a c m w U V δ ∧
    priceFloor e*(gapCost a U/δ^2 + gapCost c V/δ^2) ≤ proxyPrice e a c m w U V δ +
      2/e.p*(2/e.q)*coupling e m w (proxy a m U δ) (proxy c w V δ) := by
  have h (m : Density n) (f : Space n → ℝ) : 0 ≤ marginal m f :=
    integral_nonneg_of_ae (m.pos.mono fun _ p => mul_nonneg (sq_nonneg _) p.le)
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (half_pos (kappa_pos e.hp)).le x)).trans
      (le_add_of_nonneg_right (mul_nonneg (half_pos (kappa_pos e.hq)).le y))
  have p : priceFloor e ≤ min (dq e.p) (dq e.q) := min_le_left _ _
  have q : priceFloor e ≤ min (kappa e.p/2) (kappa e.q/2) := min_le_right _ _
  have l := mul_le_mul_of_nonneg_right (p.trans (min_le_left _ _)) (h m (proxy a m U δ))
  have r := mul_le_mul_of_nonneg_right (p.trans (min_le_right _ _)) (h w (proxy c w V δ))
  have i := mul_le_mul_of_nonneg_right (q.trans (min_le_left _ _)) x
  have j := mul_le_mul_of_nonneg_right (q.trans (min_le_right _ _)) y
  unfold proxyPrice quadPrice
  unfold excess at i j ⊢
  linarith only [i,j,l,r]

private theorem no_flat_proxy {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {D : Set (Set (Space n))} (d : Detects S D)
    {a c : ℕ → Density n} {δ : ℕ → ℝ} {U V : ℕ → Space n → ℝ}
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i))
    (l : Tendsto (fun i => ∫ z, proxy (a i) m (U i) (δ i) z*m.val z) atTop (𝓝 0))
    (k : zeroRegions a U m δ D)
    (z : ∀ ε > 0, ∀ᶠ i in atTop, proxyPrice e (a i) (c i) m w (U i) (V i) (δ i) < ε)
    {B : ℝ} (pb : 0 < B)
    (b : ∀ᶠ i in atTop, B ≤ gapCost (a i) (U i)/δ i^2+gapCost (c i) (V i)/δ i^2) : False := by
  have r := proxy_data (a := a) (U := U) m p q (u.mono fun _ h => ⟨h.1,h.2.2.1⟩)
  have s := proxy_data (a := c) (U := V) w p q (u.mono fun _ h => ⟨h.2.1,h.2.2.2⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (r.and s)
  let φ := fun i => i+N
  have h : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  have H (i) := hN (φ i) (Nat.le_add_left N i)
  refine no_flat_model j d (x := fun i => proxy (a (φ i)) m (U (φ i)) (δ (φ i)))
    (y := fun i => proxy (c (φ i)) w (V (φ i)) (δ (φ i)))
    (fun i => ⟨(H i).1.1,(H i).1.2.2⟩) (fun i => ⟨(H i).2.1,(H i).2.2.2⟩)
    (l.comp h) (fun R hr => (k R hr).comp h) ?_ ?_
  · intro ε pe
    filter_upwards [h.eventually (z ε pe)] with i hi
    exact (proxy_bound e (H i).1.2.1 (H i).2.2.1).1.trans_lt hi
  have y := half_pos (mul_pos (priceFloor_pos e) pb)
  refine ⟨_,y,?_⟩
  filter_upwards [h.eventually b,h.eventually (z _ y)] with i bi zi
  have v := (mul_le_mul_of_nonneg_left bi (priceFloor_pos e).le).trans
    (proxy_bound e (H i).1.2.1 (H i).2.2.1).2
  linarith only [v,zi]

private theorem residual_coercivity {S : CenteredSolution e.toGlobal} (j : Model S m w)
    {D : Set (Set (Space n))} (d : Detects S D)
    {a c : ℕ → Density n} {δ : ℕ → ℝ} {U V : ℕ → Space n → ℝ} {M W : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c M W b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (p : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (u : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i))
    (l : Tendsto (fun i => ∫ z, proxy (a i) m (U i) (δ i) z*m.val z) atTop (𝓝 0))
    (k : zeroRegions a U m δ D)
    (z : ∀ ε > 0, ∀ᶠ i in atTop, energy (E i) (a i) (c i) (U i) (V i)/δ i^2 < ε)
    {B : ℝ} (pb : 0 < B)
    (r : ∀ᶠ i in atTop, B ≤ gapCost (a i) (U i)/δ i^2+gapCost (c i) (V i)/δ i^2) : False :=
  no_flat_proxy j d p q u l k (proxy_joint o H h g t p q u z) pb r

private def axis (i : Fin n) : Space n := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

private theorem axis_ne (i : Fin n) : axis i ≠ 0 :=
  norm_ne_zero_iff.mp ((axis_norm i).trans_ne one_ne_zero)

private theorem axis_inner (i : Fin n) (x : Space n) : ⟪axis i,x⟫ = x i := by
  simp only [axis,EuclideanSpace.inner_single_left,map_one,one_mul]

private def testRegions (n : ℕ) (r : ℝ) : Set (Set (Space n)) :=
  {univ,Metric.ball 0 r} ∪ Set.range (fun i : Fin n => OddReflection.half (axis i))

private theorem testRegions_meas (r : ℝ) : ∀ S ∈ testRegions n r, MeasurableSet S := by
  rintro S (h|⟨i,rfl⟩)
  · rcases h with rfl|h
    · exact MeasurableSet.univ
    rw [mem_singleton_iff] at h
    exact h.symm ▸ measurableSet_ball
  exact OddReflection.half_measurable _

/-! ## Half-spaces and a small ball separate the kernel modes -/

open private integral_half_of_even volume_hyperplane_zero from HlsLean.Foundations.UnweightedCentering
open private identify_modes from HlsLean.Foundations.LocalBianchiEgnell

private theorem strict_region {X : Type} [MeasurableSpace X] {μ : Measure X} {D : Set X}
    (h : μ D ≠ 0) {f : X → ℝ} (i : Integrable f μ)
    (p : ∀ᵐ x ∂μ.restrict D, 0 < f x) : 0 < ∫ x in D, f x ∂μ := by
  have : (ae (μ.restrict D)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp h)
  have k := p.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae k) (fun h => ?_)
  obtain ⟨_,l,r⟩ := (p.and ((integral_eq_zero_iff_of_nonneg_ae k i.integrableOn).mp h.symm)).exists
  exact l.ne' r

private theorem score_direction (S : CenteredSolution e.toGlobal) (o : IsUnweightedSymmetric e)
    {v : Space n} (k : v ≠ 0) :
    Integrable (score S.U v) S.probU ∧ (∫ x, score S.U v x ∂S.probU) = 0 ∧
    0 < ∫ x in OddReflection.half v, score S.U v x ∂S.probU := by
  have := S.probU_prob
  have := S.probU_nullSingleton
  have i : Integrable (score S.U v) S.probU :=
    ((Lp.memLp (S.transMode o.1 o.2 v)).integrable (by norm_num)).congr (S.transMode_ae o.1 o.2 v)
  refine ⟨i,?_,strict_region (S.probU_half_ne_zero k) i ?_⟩
  · have h : (∫ x, score S.U v x ∂S.probU) = ∫ x, -(score S.U v x) ∂S.probU := by
      rw [← (S.mp_reflectU v).integral_comp (σ v).toHomeomorph.measurableEmbedding (score S.U v)]
      exact integral_congr_ae ((S.probU.ae_ne 0).mono fun _ hx => S.score_odd hx)
    rw [integral_neg] at h
    linarith
  exact (ae_restrict_mem (half_measurable v)).mono fun _ hx => (S.score_identity_left hx).1

private theorem reflect_tangent {x v d : Space n} (k : ‖v‖ = 1) :
    ⟪d,σ v x⟫ - ⟪d,v⟫*⟪v,σ v x⟫ = ⟪d,x⟫ - ⟪d,v⟫*⟪v,x⟫ := by
  rw [OddReflection.reflect_coord,σ,Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply,inner_neg_right,inner_sub_right,two_smul ℕ,
    inner_add_right,real_inner_smul_right,k]
  change -(⟪v,x⟫/(1:ℝ)^2*⟪d,v⟫ + ⟪v,x⟫/(1:ℝ)^2*⟪d,v⟫ - ⟪d,x⟫) -
    ⟪d,v⟫ * -⟪v,x⟫ = _
  ring

private theorem mode_reflect (S : CenteredSolution e.toGlobal) {v : Space n} (k : ‖v‖ = 1)
    (a : ℝ) (d : Space n) {x : Space n} (h : x ≠ 0) :
    TwoSlot.Physical.mode S a d (σ v x) - ⟪d,v⟫*score S.U v (σ v x) =
    TwoSlot.Physical.mode S a d x - ⟪d,v⟫*score S.U v x := by
  have y : σ v x ≠ 0 := fun hy => h ((σ v).map_eq_zero_iff.mp hy)
  simp only [TwoSlot.Physical.mode,S.score_eq_radial h,S.score_eq_radial y,
    OddReflection.translation,S.physU.2.1.1 ((σ v).norm_map x),(σ v).norm_map]
  rw [sub_eq_iff_eq_add.mp (reflect_tangent (x := x) (d := d) k)]
  ring

private theorem mode_axis {S : CenteredSolution e.toGlobal} (o : IsUnweightedSymmetric e)
    {X : Lp ℝ 2 S.probU} {a : ℝ} {d : Space n}
    (h : (X : Space n → ℝ) =ᵐ[S.probU] TwoSlot.Physical.mode S a d)
    (k : (∫ z, X z ∂S.probU) = 0) {v : Space n} (hv : ‖v‖ = 1)
    (l : (∫ z in OddReflection.half v, X z ∂S.probU) = 0) : ⟪d,v⟫ = 0 := by
  have := S.probU_prob
  have := S.probU_nullSingleton
  have t := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  obtain ⟨i,j,r⟩ := score_direction S o t
  have e : Integrable (X : Space n → ℝ) S.probU := (Lp.memLp X).integrable (by norm_num)
  let f := fun x => X x - ⟪d,v⟫ * score S.U v x
  have m : ∀ᵐ x ∂S.probU, f (σ v x) = f x := by
    filter_upwards [h,(S.mp_reflectU v).quasiMeasurePreserving.ae h,S.probU.ae_ne 0]
      with x hx hy hz
    change X (σ v x) = _ at hy
    unfold f
    rw [hx,hy,mode_reflect S hv a d hz]
  have w := integral_half_of_even (S.mp_reflectU v) (S.probU_hyperplane_zero t)
    (show Integrable f S.probU from e.sub (i.const_mul _)) m
  unfold f at w
  rw [integral_sub e.integrableOn (i.const_mul _).integrableOn,integral_sub e (i.const_mul _),
    integral_const_mul,integral_const_mul,k,j,l,mul_zero,sub_zero,zero_div] at w
  exact (mul_eq_zero.mp (by linarith only [w] : ⟪d,v⟫ * (∫ z in OddReflection.half v,
    score S.U v z ∂S.probU) = 0)).resolve_right r.ne'

private theorem mode_axes {S : CenteredSolution e.toGlobal} (o : IsUnweightedSymmetric e)
    {X : Lp ℝ 2 S.probU} {a : ℝ} {d : Space n}
    (h : (X : Space n → ℝ) =ᵐ[S.probU] TwoSlot.Physical.mode S a d)
    {R : ℝ} (k : ∀ D ∈ testRegions n R, (∫ z in D, X z ∂S.probU) = 0) : d = 0 := by
  have f := k univ (Or.inl (Or.inl rfl))
  rw [setIntegral_univ] at f
  ext i
  have r := mode_axis o h f (axis_norm i) (k _ (Or.inr ⟨i,rfl⟩))
  rw [real_inner_comm,axis_inner] at r
  exact r

private theorem dilation_near (S : CenteredSolution e.toGlobal) (o : IsUnweightedSymmetric e) :
    ∃ R > 0, ∀ x ∈ Metric.ball (0 : Space n) R, x ≠ 0 →
      0 < deriv S.uLog (log ‖x‖)/S.uLog (log ‖x‖) := by
  obtain ⟨M,p,k⟩ := S.score_bdd o.1 o.2
  have q : 0 < e.toGlobal.a := by linarith [S.ids.A_pos,e.toGlobal.admissible.left]
  refine ⟨_,div_pos q p,?_⟩
  intro x hx h
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ p] at hx
  have y := TwoSlot.Physical.mode_formula S 1 x h
  rw [TwoSlot.Physical.mode,one_mul,one_mul,one_smul,sub_self,map_zero,add_zero,
    mul_div_cancel_right₀ _ (S.regU.pos x h).ne'] at y
  linarith only [y,(le_abs_self _).trans (k x x h).1,hx]

private theorem separating_regions {S : CenteredSolution e.toGlobal} (j : Model S m w)
    (o : IsUnweightedSymmetric e) : ∃ R > 0, Detects S (testRegions n R) := by
  have := S.probU_prob
  have := S.probU_nullSingleton
  have := S.probU_openPos
  obtain ⟨R,p,k⟩ := dilation_near S o
  have i : Integrable (S.dilationMode : Space n → ℝ) S.probU :=
    (Lp.memLp _).integrable (by norm_num)
  have z := S.probU_ac.ae_le (TwoSlot.Physical.dilation_ae S)
  have r : 0 < ∫ x in Metric.ball 0 R, S.dilationMode x ∂S.probU := by
    refine strict_region (Metric.isOpen_ball.measure_pos S.probU
      ⟨0,Metric.mem_ball_self p⟩).ne' i ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae z,
      ae_restrict_of_ae (S.probU.ae_ne 0)] with x hx hy hz
    rw [hy]
    exact k x hx hz
  refine ⟨R,p,testRegions_meas R,?_⟩
  intro X hX g
  obtain ⟨a,d,_,l⟩ := identify_modes S j.2.2.1 X hX
  have h := S.probU_ac.ae_eq l
  have hd := mode_axes o h g
  subst d
  have t : (X : Space n → ℝ) =ᵐ[S.probU] fun x => a*S.dilationMode x := by
    filter_upwards [h,z] with x hx hz
    rw [hx,hz]
    simp [TwoSlot.Physical.mode,score]
  have b := g (Metric.ball 0 R) (Or.inl (Or.inr rfl))
  rw [integral_congr_ae (ae_restrict_of_ae t),integral_const_mul] at b
  have ha := (mul_eq_zero.mp b).resolve_right r.ne'
  exact Lp.ext (t.mono fun _ hx => by simp [hx,ha])

private theorem half_radial (i : Fin n) (h : RadialAntitonePos m.val) :
    regionMass m (OddReflection.half (axis i)) = 1/2 := by
  have k : ∀ᵐ x, m.val (σ (axis i) x) = m.val x := by
    refine ae_of_all _ fun x => ?_
    by_cases q : x = 0
    · simp [q]
    exact le_antisymm (h.2 _ _ q ((σ _).norm_map x).ge)
      (h.2 _ _ (fun hh => q ((σ (axis i)).map_eq_zero_iff.mp hh)) ((σ _).norm_map x).le)
  exact (integral_half_of_even (σ (axis i)).measurePreserving
    (volume_hyperplane_zero (axis_ne i)) m.int k).trans (by rw [m.mass])

private theorem translatedRegion_cont (C : Center e m w) (D : Set (Space n)) :
    Continuous (fun z => translatedRegion m z D) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_seq_tendsto.mpr
  intro Z h
  have t := translated_tv C h.neg
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [t.eventually_lt_const pe] with i hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (restricted_error (shifted m (-(Z i))).int (shifted m (-z)).int
    ⟨((m.int.comp_add_right (-(Z i))).sub (m.int.comp_add_right (-z))).abs,rfl⟩
    (ae_of_all _ fun _ => le_rfl) D) hi

private def halfMass (m : Density n) (i : Fin n) (t : ℝ) :=
  translatedRegion m (t • axis i) (OddReflection.half (axis i))

private theorem translated_half (m : Density n) (i : Fin n) (z : Space n) :
    translatedRegion m z (OddReflection.half (axis i)) =
      ∫ x in {x : Space n | -(z i) < x i}, m.val x := by
  unfold translatedRegion regionMass
  rw [← integral_indicator (half_measurable _),← integral_add_right_eq_self _ z,
    ← integral_indicator (isOpen_lt continuous_const (by fun_prop :
      Continuous (fun x : Space n => x i))).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : x+z ∈ OddReflection.half (axis i) ↔ -(z i) < x i := by
    rw [OddReflection.half,mem_ofPred_eq,axis_inner,PiLp.add_apply]
    constructor <;> intro ht <;> linarith
  dsimp only
  by_cases b : -(z i) < x i
  · rw [indicator_of_mem (h.mpr b),indicator_of_mem (show x ∈ {x : Space n | -(z i) < x i} from b)]
    simp [shifted]
  rw [indicator_of_notMem (mt h.mp b),indicator_of_notMem (show x ∉ {x : Space n | -(z i) < x i} from b)]

private theorem halfMass_formula (m : Density n) (i : Fin n) (t : ℝ) :
    halfMass m i t = ∫ x in {x : Space n | -t < x i}, m.val x := by
  rw [halfMass,translated_half]
  simp [axis]

private theorem halfMass_strict (m : Density n) (i : Fin n) : StrictMono (halfMass m i) := by
  intro a b h
  let s := {x : Space n | -a < x i}
  let t := {x : Space n | -b < x i}
  have j : Continuous (fun x : Space n => x i) := by fun_prop
  have u : s ⊆ t := fun _ k => (neg_lt_neg h).trans k
  have k := (isOpen_lt continuous_const j : IsOpen s).measurableSet
  have q : (volume : Measure (Space n)) (t \ s) ≠ 0 := by
    let A := t ∩ {x : Space n | x i < -a}
    have x : A.Nonempty := by
      obtain ⟨r,p,y⟩ := exists_between (neg_lt_neg h)
      exact ⟨r • axis i,by simpa [A,t,axis] using (And.intro p y)⟩
    have v : A ⊆ t \ s := fun y e => ⟨e.1,fun h => (show y i < -a from e.2).not_ge (show -a < y i from h).le⟩
    exact (((isOpen_lt continuous_const j : IsOpen t).inter
      (isOpen_lt j continuous_const)).measure_pos volume x |>.trans_le (measure_mono v)).ne'
  have c := strict_region q m.int (ae_restrict_of_ae m.pos)
  rw [setIntegral_sdiff k m.int.integrableOn u] at c
  rw [halfMass_formula,halfMass_formula]
  exact sub_pos.mp c

private theorem halfMass_inverse (C : Center e m w) (i : Fin n)
    {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 (halfMass m i 0))) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ j in atTop, halfMass m i (t j) = a j := by
  have l := halfMass_strict m i
  have x : Continuous (halfMass m i) := (translatedRegion_cont C _).comp
    (continuous_id.smul continuous_const)
  have b : ∀ j, ∃ r : ℝ, a j ∈ Icc (halfMass m i (-1)) (halfMass m i 1) →
      halfMass m i r = a j := by
    intro j
    by_cases b : a j ∈ Icc (halfMass m i (-1)) (halfMass m i 1)
    · obtain ⟨r,_,hr⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) x.continuousOn b
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun H => False.elim (b H)⟩
  choose t k using b
  have w : ∀ᶠ j in atTop, halfMass m i (t j) = a j :=
    (h.eventually (Icc_mem_nhds (l neg_one_lt_zero) (l zero_lt_one))).mono k
  refine ⟨t,Metric.tendsto_nhds.mpr fun ε pe => ?_,w⟩
  filter_upwards [w,h.eventually_const_lt (l (neg_lt_zero.mpr pe)),h.eventually_lt_const
    (l pe)] with j hj p q
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [← hj] at p q
  exact ⟨l.lt_iff_lt.mp p,l.lt_iff_lt.mp q⟩

/-! ## Choosing the translation and the scale

The masses of the coordinate half-spaces determine a small translation.
These masses are invariant under positive dilation. We can therefore
fix the remaining parameter by matching the mass of a single ball.
-/

private theorem translatedRegion_zero (m : Density n) (D : Set (Space n)) :
    translatedRegion m 0 D = regionMass m D := by
  simp [translatedRegion,regionMass,shifted]

private theorem translation_fit (C : Center e m w) {f : ℕ → Space n → ℝ}
    (h : ∀ D : Set (Space n), Tendsto (fun j => ∫ x in D, f j x) atTop (𝓝 (regionMass m D))) :
    ∃ Z : ℕ → Space n, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ i : Fin n,
      (∫ x in OddReflection.half (axis i), f j x) =
        translatedRegion m (Z j) (OddReflection.half (axis i)) := by
  have k (i : Fin n) : Tendsto (fun j => ∫ x in OddReflection.half (axis i), f j x)
      atTop (𝓝 (halfMass m i 0)) := by
    rw [halfMass,zero_smul,translatedRegion_zero]
    exact h _
  choose t l r using fun i => halfMass_inverse C i (k i)
  let Z : ℕ → Space n := fun j => WithLp.toLp 2 (fun i => t i j)
  have a : Tendsto (fun j i => t i j) atTop (𝓝 (fun _ => (0:ℝ))) := tendsto_pi_nhds.mpr l
  have b : Continuous (fun v : Fin n → ℝ => (WithLp.toLp 2 v : Space n)) := by fun_prop
  refine ⟨Z,(b.tendsto _).comp a,?_⟩
  filter_upwards [eventually_all.mpr r] with j hj i
  rw [← hj i,halfMass_formula,translated_half]

private def ballIntegral (f : Space n → ℝ) (r : ℝ) :=
  ∫ x in Metric.ball (0 : Space n) r, f x

private theorem ballIntegral_monotone {f : Space n → ℝ} (i : Integrable f) (p : ∀ᵐ x, 0 ≤ f x) :
    Monotone (ballIntegral f) := by
  intro a b h
  exact setIntegral_mono_set i.integrableOn (ae_restrict_of_ae p)
    (ae_of_all _ fun _ j => Metric.ball_subset_ball h j)

private theorem ballIntegral_cont (hn : 1 ≤ n) {f : Space n → ℝ} (i : Integrable f) :
    Continuous (ballIntegral f) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [continuous_iff_seqContinuous]
  intro u r h
  change Tendsto (fun j => ballIntegral f (u j)) atTop (𝓝 (ballIntegral f r))
  simp only [ballIntegral,← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun _ => (i.indicator measurableSet_ball).1) i.norm
    (fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _) ?_
  have k : ∀ᵐ x : Space n, x ∉ Metric.sphere (0 : Space n) r := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    exact Measure.addHaar_sphere volume 0 r
  filter_upwards [k] with x hx
  have v : dist x 0 ≠ r := hx
  rcases lt_or_gt_of_ne v with l|l
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_const_lt l] with j hj
    rw [indicator_of_mem (Metric.mem_ball.mpr l),indicator_of_mem (Metric.mem_ball.mpr hj)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_lt_const l] with j hj
  simp only [Set.indicator_of_notMem (show x ∉ Metric.ball (0 : Space n) r from l.not_gt),
    Set.indicator_of_notMem (show x ∉ Metric.ball (0 : Space n) (u j) from hj.not_gt)]

private theorem ballIntegral_strict (hn : 1 ≤ n) (m : Density n) :
    StrictMonoOn (ballIntegral m.val) (Ioi 0) := by
  intro a ha b _ h
  let D := {x : Space n | a < ‖x‖} ∩ Metric.ball (0 : Space n) b
  have k : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball
  have x : D.Nonempty := by
    obtain ⟨r,l,j⟩ := exists_between h
    let i : Fin n := ⟨0,hn⟩
    have v := (show 0 < a from ha).trans l
    refine ⟨r • axis i,?_⟩
    simpa only [D,mem_inter_iff,mem_ofPred_eq,Metric.mem_ball,dist_zero_right,
      norm_smul,Real.norm_of_nonneg v.le,axis_norm,mul_one] using And.intro l j
  have q : D ⊆ Metric.ball (0 : Space n) b \ Metric.ball 0 a := by
    rintro y ⟨l,s⟩
    exact ⟨s,by rw [Metric.mem_ball,dist_zero_right]; exact (show a < ‖y‖ from l).not_gt⟩
  have l := strict_region ((k.measure_pos volume x).trans_le (measure_mono q)).ne'
    m.int (ae_restrict_of_ae m.pos)
  rw [setIntegral_sdiff measurableSet_ball m.int.integrableOn (Metric.ball_subset_ball h.le)] at l
  exact sub_pos.mp l

private theorem radius_fit (hn : 1 ≤ n) {f : ℕ → Space n → ℝ}
    (i : ∀ j, Integrable (f j)) (p : ∀ j, ∀ᵐ x, 0 ≤ f j x)
    (h : ∀ r, Tendsto (fun j => ballIntegral (f j) r) atTop (𝓝 (ballIntegral m.val r)))
    {r : ℝ} (pr : 0 < r) {a : ℕ → ℝ} (t : Tendsto a atTop (𝓝 (ballIntegral m.val r))) :
    ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 1) ∧
      ∀ᶠ j in atTop, ballIntegral (f j) (ρ j*r) = a j := by
  have l := ballIntegral_strict hn m
  have s : ∀ j, ∃ y > 0, a j ∈ Icc (ballIntegral (f j) (r/2)) (ballIntegral (f j) (r+1)) →
      ballIntegral (f j) y = a j := by
    intro j
    by_cases b : a j ∈ Icc (ballIntegral (f j) (r/2)) (ballIntegral (f j) (r+1))
    · obtain ⟨y,k,hy⟩ := intermediate_value_Icc (by linarith : r/2 ≤ r+1)
        (ballIntegral_cont hn (i j)).continuousOn b
      exact ⟨y,(half_pos pr).trans_le k.1,fun _ => hy⟩
    exact ⟨r,pr,fun z => False.elim (b z)⟩
  choose y k b using s
  have v : ∀ᶠ j in atTop, ballIntegral (f j) (y j) = a j := by
    filter_upwards [Tendsto.eventually_lt (h (r/2)) t
      (l (half_pos pr) pr (half_lt_self pr)),Tendsto.eventually_lt t (h (r+1))
        (l pr (show 0 < r+1 by linarith) (by linarith))] with j lj rj
    exact b j ⟨lj.le,rj.le⟩
  have z : Tendsto y atTop (𝓝 r) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
    · obtain ⟨x,hx,px⟩ := exists_between (max_lt ha pr)
      have g := l ((le_max_right _ _).trans_lt hx : 0 < x) pr px
      filter_upwards [v,Tendsto.eventually_lt (h x) t g] with j hj tj
      rw [← hj] at tj
      exact ((le_max_left _ _).trans_lt hx).trans
        ((ballIntegral_monotone (i j) (p j)).reflect_lt tj)
    have g := l pr (pr.trans ha) ha
    filter_upwards [v,Tendsto.eventually_lt t (h a) g] with j hj tj
    rw [← hj] at tj
    exact (ballIntegral_monotone (i j) (p j)).reflect_lt tj
  refine ⟨fun j => y j/r,fun j => div_pos (k j) pr,by simpa only [div_self pr.ne'] using z.div_const r,?_⟩
  simpa only [div_mul_cancel₀ _ pr.ne'] using v

private theorem fit_regions (C : Center e m w) (r : medianPair m w)
    {a : ℕ → Density n} (v : ∀ j, RadialAntitonePos (a j).val)
    {R : ℝ} (pr : 0 < R) {f : ℕ → Space n → ℝ}
    (i : ∀ j, Integrable (f j)) (p : ∀ j, ∀ᵐ x, 0 ≤ f j x)
    (h : ∀ D : Set (Space n), Tendsto (fun j => ∫ x in D, f j x) atTop (𝓝 (regionMass m D)))
    (l : Tendsto (fun j => ballIntegral (a j).val R) atTop (𝓝 (ballIntegral m.val R))) :
    ∃ (Z : ℕ → Space n) (ρ : ℕ → ℝ), Tendsto Z atTop (𝓝 0) ∧
      (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 1) ∧ ∀ᶠ j in atTop,
      (∀ i : Fin n, (∫ x in OddReflection.half (axis i), f j x) -
        regionMass (a j) (OddReflection.half (axis i)) =
          translatedRegion m (Z j) (OddReflection.half (axis i)) -
          regionMass m (OddReflection.half (axis i))) ∧
      ballIntegral (f j) (ρ j*R) - ballIntegral (a j).val R =
        translatedRegion m (Z j) (Metric.ball 0 R) - ballIntegral m.val R := by
  obtain ⟨Z,k,g⟩ := translation_fit C h
  have b := ((translatedRegion_cont C (Metric.ball 0 R)).tendsto _).comp k
  simp only [translatedRegion_zero,Function.comp_def] at b
  have y := l.add (b.sub_const (regionMass m (Metric.ball 0 R)))
  rw [sub_self,add_zero] at y
  obtain ⟨ρ,pρ,lρ,hρ⟩ := radius_fit e.hn i p (fun r => h (Metric.ball 0 r)) pr y
  refine ⟨Z,ρ,k,pρ,lρ,?_⟩
  filter_upwards [g,hρ] with j gj hj
  refine ⟨fun d => by rw [gj d,half_radial d (v j),half_radial d r.1],?_⟩
  rw [hj,add_sub_cancel_left]
  rfl

section
open scoped Pointwise

private def rescale (p ρ : ℝ) (F : Space n → ℝ) (x : Space n) :=
  ρ ^ ((n : ℝ) / p) * F (ρ • x)

private def massFn (p : ℝ) (F : Space n → ℝ) (x : Space n) := ‖F x‖^p

private theorem massFn_rescale {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (F : Space n → ℝ)
    (x : Space n) : massFn p (rescale p ρ F) x = ρ^n * massFn p F (ρ • x) := by
  rw [massFn,rescale,norm_mul,Real.norm_of_nonneg (rpow_nonneg hρ.le _),
    Real.mul_rpow (rpow_nonneg hρ.le _) (norm_nonneg _),← rpow_mul hρ.le,
    div_mul_cancel₀ _ hp.ne',rpow_natCast]
  rfl

private theorem region_rescale {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (F : Space n → ℝ)
    (D : Set (Space n)) :
    (∫ x in D, massFn p (rescale p ρ F) x) = ∫ x in ρ • D, massFn p F x := by
  simp_rw [massFn_rescale hp hρ]
  rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos _ _ D hρ,
    show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (pow_pos hρ n).ne',one_mul]

private theorem half_rescale {ρ : ℝ} (p : 0 < ρ) (i : Fin n) :
    ρ • OddReflection.half (axis i) = OddReflection.half (axis i) := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change 0 < ⟪axis i,ρ • x⟫
    rw [real_inner_smul_right]
    exact mul_pos p hx
  intro h
  refine ⟨ρ⁻¹ • y,?_,smul_inv_smul₀ p.ne' _⟩
  change 0 < ⟪axis i,ρ⁻¹ • y⟫
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr p) h

private theorem ball_rescale {ρ : ℝ} (p : 0 < ρ) (R : ℝ) :
    ρ • Metric.ball (0 : Space n) R = Metric.ball 0 (ρ*R) := by
  ext y
  simp only [Set.mem_smul_set,Metric.mem_ball,dist_zero_right]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg p.le]
    exact mul_lt_mul_of_pos_left hx p
  intro h
  refine ⟨ρ⁻¹ • y,?_,smul_inv_smul₀ p.ne' _⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
  exact (inv_mul_lt_iff₀ p).mpr h

end

private theorem coord_region (a : Density n) {p : ℝ} (_h : 0 < p)
    {F : Space n → ℝ} (u : ∀ᵐ x, 0 ≤ F x) (D : Set (Space n)) :
    measuredMass a (physCoord a p F) D = ∫ x in D, massFn p F x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a.pos,ae_restrict_of_ae u] with x ax fx
  rw [physCoord,div_pow,sq_sqrt ax.le,div_mul_cancel₀ _ ax.ne',← rpow_two,
    ← rpow_mul fx,div_mul_cancel₀ _ two_ne_zero,massFn,Real.norm_of_nonneg fx]

private theorem coord_mass_limit {a : ℕ → Density n} {U : ℕ → Space n → ℝ}
    (u : ∀ i, Coord (a i) (U i))
    (l : Tendsto (fun i => gapCost (a i) (U i)) atTop (𝓝 0))
    (t : Tendsto (fun i => ∫ x, |(a i).val x-m.val x|) atTop (𝓝 0)) (D : Set (Space n)) :
    Tendsto (fun i => measuredMass (a i) (U i) D) atTop (𝓝 (regionMass m D)) := by
  have k : Tendsto (fun i => regionMass (a i) D) atTop (𝓝 (regionMass m D)) := by
    refine Metric.tendsto_nhds.mpr fun ε pe => ?_
    filter_upwards [t.eventually_lt_const pe] with i hi
    rw [Real.dist_eq]
    exact (restricted_error (a i).int m.int ⟨((a i).int.sub m.int).abs,rfl⟩
      (ae_of_all _ fun _ => le_rfl) D).trans_lt hi
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  let δ := min (ε/12) 1
  have p : 0 < δ := by unfold δ; positivity
  filter_upwards [l.eventually_lt_const (sq_pos_of_pos p),Metric.tendsto_nhds.mp k _ (half_pos pe)]
      with i hi ki
  obtain ⟨s,y⟩ := mass_l1_bound (u i) p hi.le (min_le_right _ _)
  have b := restricted_error (u i).2.2 (a i).int ⟨s,rfl⟩ (by
    filter_upwards [(a i).pos] with x hx
    rw [← sub_one_mul,abs_mul,abs_of_pos hx]) D
  have v : dist (measuredMass (a i) (U i) D) (regionMass (a i) D) ≤ 5*δ := by
    rw [Real.dist_eq]
    exact b.trans y
  exact (dist_triangle _ (regionMass (a i) D) _).trans_lt (by
    linarith only [v,ki,pe,show δ ≤ ε/12 from min_le_left _ _])

/-! ## Normalization near the dilation orbit -/

private theorem rescale_estimate {ρ p : ℝ} (hp : 0 < p) (hρ : 0 < ρ)
    (r : RadialAntitonePos m.val) :
    mazurDistSq volume p (rescale p ρ (m.input p)) (m.input p) ≤ 2*|ρ^n-1| := by
  let f := rescale p ρ (m.input p)
  have i : MemLp f (ENNReal.ofReal p) volume := memLp_dilate hp hρ (m.unit hp).1
  have k (x) : 0 ≤ f x := mul_nonneg (rpow_nonneg hρ.le _) ((radial_input r hp).1 _)
  have j : Integrable (fun x => f x ^ p) := by
    refine (Stability.moment_int hp i).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (k x)]
  have h : (∫ x, f x ^ p) = 1 := by
    have z := integral_abs_rpow_dilate hp hρ (m.input p)
    have u (x) : |ρ ^ ((n:ℝ)/p) * m.input p (ρ • x)| = f x := abs_of_nonneg (k x)
    simp only [u,power_input r hp,m.mass] at z
    exact z
  have x (y : Space n) : f y ^ p = ρ^n*m.val (ρ • y) := by
    have b := massFn_rescale hp hρ (m.input p) y
    rw [massFn,massFn,Real.norm_of_nonneg (k y),Real.norm_eq_abs,power_input r hp] at b
    exact b
  have a := ae_of_all (volume : Measure (Space n)) k
  refine (tv_mazur hp a i m).trans ?_
  unfold tv
  have v := difference_int hp i a m
  have y := m.int.const_mul (2*|ρ^n-1|)
  rcases le_total 1 ρ with b|b
  · have t := m.int.sub j
    refine (integral_mono_ae v (y.add t) ?_).trans_eq ?_
    · filter_upwards with z
      simp only [Pi.add_apply,Pi.sub_apply]
      have l : m.val (ρ • z) ≤ m.val z := by
        by_cases g : z = 0
        · simp [g]
        apply r.2 _ _ g
        rw [norm_smul,Real.norm_of_nonneg hρ.le]
        exact le_mul_of_one_le_left (norm_nonneg _) b
      rw [x,abs_le]
      have d := mul_le_mul_of_nonneg_left l (pow_nonneg hρ.le n)
      have f := mul_le_mul_of_nonneg_right (le_abs_self (ρ^n-1)) (r.1 z)
      constructor <;> nlinarith only [d,f,mul_nonneg (abs_nonneg (ρ^n-1)) (r.1 z)]
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [integral_add y (show Integrable (fun x => m.val x-f x^p) from t),
      integral_const_mul,integral_sub m.int j,h,m.mass]
    ring
  have t := j.sub m.int
  refine (integral_mono_ae v (y.add t) ?_).trans_eq ?_
  · filter_upwards with z
    simp only [Pi.add_apply,Pi.sub_apply]
    have l : m.val z ≤ m.val (ρ • z) := by
      by_cases g : z = 0
      · simp [g]
      apply r.2 _ _ (smul_ne_zero hρ.ne' g)
      rw [norm_smul,Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_left (norm_nonneg _) b
    rw [x,abs_le]
    have d := mul_le_mul_of_nonneg_left l (pow_nonneg hρ.le n)
    have f := mul_le_mul_of_nonneg_right (neg_le_abs (ρ^n-1)) (r.1 z)
    constructor <;> nlinarith only [d,f,mul_nonneg (abs_nonneg (ρ^n-1)) (r.1 z)]
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_add y (show Integrable (fun x => f x^p-m.val x) from t),
    integral_const_mul,integral_sub j m.int,h,m.mass]
  ring

private def rebase (e : BareExponents n) (a c : Density n) (F G : Space n → ℝ) :=
  gapCost a (physCoord a e.p F) + gapCost c (physCoord c e.q G)

private theorem rebase_eq {F G : Space n → ℝ} (u : unitInputs e F G) (m w : Density n) :
    rebase e m w F G = cost e.toGlobal (F,G) (inputs e.toGlobal m w) := by
  have k := unit_slots (inputs_global u)
  exact congrArg₂ (· + ·) (phys_data m e.p_pos k.1 u.2.2.1).2.2.2
    (phys_data w e.q_pos k.2 u.2.2.2.1).2.2.2

private theorem rebase_nonneg (e : BareExponents n) (a c : Density n) (F G : Space n → ℝ) :
    0 ≤ rebase e a c F G := add_nonneg (gap_nonneg _ _) (gap_nonneg _ _)

private theorem rescaled_pair {F G : Space n → ℝ} (u : unitInputs e F G)
    {ρ : ℝ} (p : 0 < ρ) :
    unitInputs e (rescale e.p ρ F) (rescale e.q ρ G) ∧
    bianchiEgnellDeficit e (rescale e.p ρ F) (rescale e.q ρ G) = bianchiEgnellDeficit e F G ∧
    bareMazurDistSq e (rescale e.p ρ F) (rescale e.q ρ G) = bareMazurDistSq e F G := by
  let X := dilatePair e.toGlobal ρ (F,G)
  have t : PositiveUnit e.toGlobal X :=
    positive_dilate p ⟨inputs_global u,u.2.2.1.and u.2.2.2.1⟩
  obtain ⟨a,c,j,r⟩ := (unitPair_iff_eLpNorm_eq_one e X.1 X.2).mp t.1
  refine ⟨⟨a,c,t.2.mono (fun _ h => h.1),t.2.mono (fun _ h => h.2),j,r⟩,?_,?_⟩
  · rw [BareBridge.bianchiEgnellDeficit_eq_smooth,BareBridge.bianchiEgnellDeficit_eq_smooth]
    change SmoothDependence.deficit e.toGlobal (dilatePair e.toGlobal ρ (F,G)) = _
    rw [SmoothDependence.deficit,pairing_dilate _ p]
    rfl
  rw [BareBridge.bareMazurDistSq_eq_smooth,BareBridge.bareMazurDistSq_eq_smooth]
  exact distanceSq_dilate _ p (F,G)

private theorem rebase_estimate {F G : Space n → ℝ} (u : unitInputs e F G)
    (r : medianPair m w) {ρ δ : ℝ} (p : 0 < ρ) (q : 0 < δ) :
    rebase e m w (rescale e.p ρ F) (rescale e.q ρ G) ≤
      rebase e m w F G + (8*δ + (1+1/δ)*(4*|ρ^n-1|)) := by
  let z := inputs e.toGlobal m w
  have hz : e.toGlobal.unitPair z := inputs_unit _ _ _
  have h : cost e.toGlobal (dilatePair e.toGlobal ρ z) z ≤ 4*|ρ^n-1| :=
    (add_le_add (rescale_estimate e.p_pos p r.1) (rescale_estimate e.q_pos p r.2.1)).trans_eq
      (show 2*|ρ^n-1| + 2*|ρ^n-1| = 4*|ρ^n-1| by ring)
  have i := cost_triangle q (unitPair_dilate _ p (inputs_global u)) (unitPair_dilate _ p hz) hz
  rw [cost_dilate _ p] at i
  rw [rebase_eq (rescaled_pair u p).1,rebase_eq u]
  exact i.trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity))))

private theorem rebase_limit {F G : ℕ → Space n → ℝ} {a c : ℕ → Density n}
    (u : ∀ i, unitInputs (E i) (F i) (G i)) (r : ∀ i, medianPair (a i) (c i))
    {ρ : ℕ → ℝ} (p : ∀ i, 0 < ρ i) (t : Tendsto ρ atTop (𝓝 1))
    (q : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0)) :
    Tendsto (fun i => rebase (E i) (a i) (c i) (rescale (E i).p (ρ i) (F i))
      (rescale (E i).q (ρ i) (G i))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  have s := q.add (((((t.pow n).sub_const 1).abs.const_mul 4).const_mul
    (1+1/(ε/16))).const_add (8*(ε/16)))
  simp only [one_pow,sub_self,abs_zero,mul_zero,add_zero,zero_add] at s
  filter_upwards [s.eventually_lt_const (by linarith : 8*(ε/16) < ε)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rebase_nonneg _ _ _ _ _)]
  exact (rebase_estimate (u i) (r i) (p i) (by positivity : 0 < ε/16)).trans_lt hi

private theorem rebase_near {F G : Space n → ℝ} (u : unitInputs e F G) (g : IsWeighted e)
    (o : value e m w = sharpConst e.toGlobal) (d : 0 < bareMazurDistSq e F G) :
    ∃ f z : Space n → ℝ, unitInputs e f z ∧
      bianchiEgnellDeficit e f z = bianchiEgnellDeficit e F G ∧
      bareMazurDistSq e f z = bareMazurDistSq e F G ∧
      rebase e m w f z ≤ 2*bareMazurDistSq e F G := by
  let Y := inputs e.toGlobal m w
  let K := fun a => cost e.toGlobal (F,G) (dilatePair e.toGlobal a Y)
  have h := glb_cost e g (F,G) (extremal_of_value o)
  rw [BareBridge.bareMazurDistSq_eq_smooth] at d
  have x : ∃ a > 0, K a < 2*distanceSq e.toGlobal (F,G) := by
    by_contra! hx
    have w : 2*distanceSq e.toGlobal (F,G) ≤ distanceSq e.toGlobal (F,G) := by
      apply h.2
      rintro _ ⟨a,ha,rfl⟩
      exact hx a ha
    linarith
  obtain ⟨a,p,k⟩ := x
  obtain ⟨i,j,l⟩ := rescaled_pair u (inv_pos.mpr p)
  refine ⟨_,_,i,j,l,?_⟩
  rw [rebase_eq i,BareBridge.bareMazurDistSq_eq_smooth]
  change cost e.toGlobal (dilatePair e.toGlobal a⁻¹ (F,G)) Y ≤ _
  have b : dilatePair e.toGlobal a (dilatePair e.toGlobal a⁻¹ (F,G)) = (F,G) := by
    ext x <;> simp only [dilatePair,inv_smul_smul₀ p.ne',← mul_assoc,
      Real.inv_rpow p.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos p _).ne',one_mul]
  rw [← cost_dilate _ p,b]
  exact k.le

private def aligned (e : BareExponents n) (a m : Density n) (F : Space n → ℝ)
    (Z : Space n) (R : ℝ) :=
  ∀ S ∈ testRegions n R, alignedRegion a m (physCoord a e.p F) Z S

private theorem aligned_rebase {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {R : ℝ} (p : 0 < R) {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (q : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0)) :
    ∃ (Z : ℕ → Space n) (ρ : ℕ → ℝ), Tendsto Z atTop (𝓝 0) ∧
      (∀ i, 0 < ρ i) ∧ Tendsto ρ atTop (𝓝 1) ∧ ∀ᶠ i in atTop,
      aligned (E i) (a i) m (rescale (E i).p (ρ i) (F i)) (Z i) R := by
  let X := fun i => physCoord (a i) (E i).p (F i)
  let f := fun i => massFn (E i).p (F i)
  have I (i) : Integrable (f i) := Stability.moment_int (E i).p_pos (inputs_global (u i)).1
  have P (i) : ∀ᵐ x, 0 ≤ f i x := ae_of_all _ fun _ => rpow_nonneg (norm_nonneg _) _
  have h := law_l1 H.2.2.2.2.1 g t
  have z (i) := physical_pair (u i) (H.2.2.2.1 i)
  have k : Tendsto (fun i => gapCost (a i) (X i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => gap_nonneg _ _) (fun _ => le_add_of_nonneg_right (gap_nonneg _ _)) q
  have j (D : Set (Space n)) : Tendsto (fun i => ∫ x in D, f i x) atTop (𝓝 (regionMass m D)) :=
    (coord_mass_limit (a := a) (U := X) (fun i => (z i).1) k h D).congr fun i =>
      coord_region _ (E i).p_pos (u i).2.2.1 D
  have y : Tendsto (fun i => ballIntegral (a i).val R) atTop (𝓝 (ballIntegral m.val R)) := by
    refine Metric.tendsto_nhds.mpr fun ε pe => ?_
    filter_upwards [h.eventually_lt_const pe] with i hi
    rw [Real.dist_eq]
    exact (restricted_error (a i).int m.int ⟨((a i).int.sub m.int).abs,rfl⟩
      (ae_of_all _ fun _ => le_rfl) (Metric.ball 0 R)).trans_lt hi
  obtain ⟨Z,ρ,l,r,s,b⟩ := fit_regions H.1 H.2.1 (fun i => (H.2.2.1 i).1) p I P j y
  refine ⟨Z,ρ,l,r,s,?_⟩
  filter_upwards [b] with i hi
  have w := (rescaled_pair (u i) (r i)).1
  rintro D (a'|⟨v,rfl⟩)
  · rcases a' with h'|h'
    · rw [h']
      exact align_univ (physical_pair w (H.2.2.2.1 i)).2.2.1 _ _
    rw [mem_singleton_iff] at h'
    rw [h',alignedRegion,coord_region _ (E i).p_pos w.2.2.1,region_rescale (E i).p_pos (r i),
      ball_rescale (r i)]
    exact hi.2
  rw [alignedRegion,coord_region _ (E i).p_pos w.2.2.1,region_rescale (E i).p_pos (r i),
    half_rescale (r i)]
  exact hi.1 v

private theorem normalize_collapsed {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {R : ℝ} (p : 0 < R) {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (x : ∀ i, 0 < bareMazurDistSq (E i) (F i) (G i))
    (q : Tendsto (fun i => bareMazurDistSq (E i) (F i) (G i)) atTop (𝓝 0)) :
    ∃ (X Y : ℕ → Space n → ℝ) (Z : ℕ → Space n), (∀ i, unitInputs (E i) (X i) (Y i)) ∧
      (∀ i, bianchiEgnellDeficit (E i) (X i) (Y i) = bianchiEgnellDeficit (E i) (F i) (G i)) ∧
      (∀ i, bareMazurDistSq (E i) (X i) (Y i) = bareMazurDistSq (E i) (F i) (G i)) ∧
      Tendsto Z atTop (𝓝 0) ∧ (∀ᶠ i in atTop, aligned (E i) (a i) m (X i) (Z i) R) ∧
      Tendsto (fun i => rebase (E i) (a i) (c i) (X i) (Y i)) atTop (𝓝 0) := by
  choose U V j l k y using fun i => rebase_near (u i) (g i) (H.2.2.2.1 i) (x i)
  have b := q.const_mul 2
  rw [mul_zero] at b
  have s := squeeze_zero (fun _ => rebase_nonneg _ _ _ _ _) y b
  obtain ⟨Z,ρ,h,r,v,w⟩ := aligned_rebase H g t p j s
  have i (n) := rescaled_pair (j n) (r n)
  exact ⟨_,_,Z,fun n => (i n).1,fun n => (i n).2.1.trans (l n),
    fun n => (i n).2.2.trans (k n),h,w,rebase_limit j H.2.2.1 r v s⟩

/-! ## Sequences whose distance from the weighted orbit tends to zero -/

private theorem law_subseq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : ℕ → ℝ} {a : ℕ → X → ℝ} {f d : X → ℝ} (L : LawDiff μ T a f d)
    {φ : ℕ → ℕ} (k : Tendsto φ atTop atTop) : LawDiff μ (T ∘ φ) (a ∘ φ) f d :=
  ⟨L.1,L.2.1.mono fun x hx => by unfold DiffSeq at hx; exact hx.comp k,L.2.2.comp k⟩

private theorem laws_subseq {a c : ℕ → Density n} {d f : Space n → ℝ}
    (H : Laws e E m w a c d f b) {φ : ℕ → ℕ} (k : Tendsto φ atTop atTop) :
    Laws e (E ∘ φ) m w (a ∘ φ) (c ∘ φ) d f b :=
  ⟨H.1,H.2.1,fun _ => H.2.2.1 _,fun _ => H.2.2.2.1 _,law_subseq H.2.2.2.2.1 k,
    law_subseq H.2.2.2.2.2.1 k,law_subseq H.2.2.2.2.2.2 k⟩

private def cheap (e : BareExponents n) (F G : Space n → ℝ) (s : ℝ) :=
  bianchiEgnellDeficit e F G ≤ s*totalWeight e*bareMazurDistSq e F G

private theorem gap_add {a : Density n} {U V : Space n → ℝ} (u : Coord a U) (v : Coord a V) :
    errorCost a U V ≤ 2*(gapCost a U+gapCost a V) := by
  unfold errorCost gapCost
  rw [← integral_add (gap_int u) (gap_int v),← integral_const_mul]
  refine integral_mono_ae (error_int u v) (((gap_int u).add (gap_int v)).const_mul _) ?_
  filter_upwards [a.pos] with x hx
  have i : (U x-V x)^2 ≤ 2*((U x-1)^2+(V x-1)^2) := by nlinarith [sq_nonneg (U x+V x-2)]
  exact (mul_le_mul_of_nonneg_right i hx.le).trans_eq (by ring)

private def shiftLoss (e : BareExponents n) (a c m w : Density n) (F G : Space n → ℝ)
    (v : Space n) (r : ℝ) :=
  gapCost a (shiftResidual a m e.p F v r) + gapCost c (shiftResidual c w e.q G v r)

private def shiftSize (a c m w : Density n) (v : Space n) (r : ℝ) :=
  gapCost a (shiftRoot m v r) + gapCost c (shiftRoot w v r)

private theorem shift_loss_bounds (C : Center e m w) (o : IsUnweightedSymmetric e)
    {d : BareExponents n} {a c : Density n} (j : value d a c = sharpConst d.toGlobal)
    {F G : Space n → ℝ} (u : unitInputs d F G) {v : Space n} (k : ‖v‖ = 1)
    {r : ℝ} (x : ∀ᵐ z, shiftRoot m v r z ∈ Icc (1/2:ℝ) 2)
    (y : ∀ᵐ z, shiftRoot w v r z ∈ Icc (1/2:ℝ) 2) :
    shiftLoss d a c m w F G v r ≤ 8*(rebase d a c F G + shiftSize a c m w v r) ∧
    bareMazurDistSq d F G ≤ 2*shiftSize a c m w v r + 8*shiftLoss d a c m w F G v r := by
  have i := physical_pair u j
  have l := shiftRoot_coord C o k r a
  have t := shiftRoot_coord (swap_center C) ⟨o.2,o.1⟩ k r c
  have h := gap_physical_upper C o k i.1 x zero_lt_one
  have h' := gap_physical_upper (swap_center C) ⟨o.2,o.1⟩ k i.2.1 y zero_lt_one
  unfold shiftLoss shiftSize rebase
  constructor
  · unfold shiftResidual
    linarith only [gap_add i.1 l,gap_add i.2.1 t,gap_divided i.1 l x,gap_divided i.2.1 t y]
  linarith only [i.2.2.2.2.2,h,h']

private theorem shift_loss_limit {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (g : ∀ i, IsWeighted (E i)) (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (q : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => shiftLoss (E i) (a i) (c i) m w (F i) (G i) (L i) (r i))
      atTop (𝓝 0) := by
  have y := moving_gap o H g t (axis_norm ⟨0,e.hn⟩) k p z
  have w₀ := y.mul (z.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at w₀
  have h : Tendsto (fun i => shiftSize (a i) (c i) m w (L i) (r i)) atTop (𝓝 0) := by
    exact w₀.congr fun i => div_mul_cancel₀ _ (sq_pos_of_pos (p i)).ne'
  have b := (q.add h).const_mul 8
  rw [zero_add,mul_zero] at b
  refine squeeze_zero' (Eventually.of_forall fun _ => add_nonneg
    (gap_nonneg _ _) (gap_nonneg _ _)) ?_ b
  filter_upwards [shiftRoot_range H.1 o k p z,shiftRoot_range (swap_center H.1)
    ⟨o.2,o.1⟩ k p z] with i xi yi
  exact (shift_loss_bounds H.1 o (H.2.2.2.1 i) (u i) (k i) xi yi).1

private theorem normal_scale {a c : Density n} {U V : Space n → ℝ} {δ : ℝ}
    (x : Coord a U) (y : Coord c V) (p : 0 < δ)
    (h : δ^2 = gapCost a U + gapCost c V) :
    SmallGaps a c U V δ ∧ 1 ≤ gapCost a U/δ^2+gapCost c V/δ^2 := by
  rw [← add_div,← h,div_self (sq_pos_of_pos p).ne']
  exact ⟨⟨x,y,(le_add_of_nonneg_right (gap_nonneg _ _)).trans_eq h.symm,
    (le_add_of_nonneg_left (gap_nonneg _ _)).trans_eq h.symm⟩,le_rfl⟩

private theorem rule_out_center {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    {S : CenteredSolution e.toGlobal} (j : Model S m w) {R : ℝ}
    (D : Detects S (testRegions n R)) {F G : ℕ → Space n → ℝ}
    (u : ∀ i, unitInputs (E i) (F i) (G i))
    (x : ∀ i, 0 < bareMazurDistSq (E i) (F i) (G i))
    (q : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0))
    (v : ∀ᶠ i in atTop, aligned (E i) (a i) m (F i) 0 R)
    {s : ℝ} (ps : 0 < s) (y : ∀ i, cheap (E i) (F i) (G i) s) : False := by
  let U := fun i => physCoord (a i) (E i).p (F i)
  let V := fun i => physCoord (c i) (E i).q (G i)
  let δ := fun i => √(rebase (E i) (a i) (c i) (F i) (G i))
  have I (i) := physical_pair (u i) (H.2.2.2.1 i)
  have B (i) : 0 < rebase (E i) (a i) (c i) (F i) (G i) := (x i).trans_le (I i).2.2.2.2.2
  have a₀ (i) : 0 < δ i := sqrt_pos.mpr (B i)
  have z : Tendsto δ atTop (𝓝 0) := by simpa only [sqrt_zero] using q.sqrt
  have W (i) := normal_scale (I i).1 (I i).2.1 (a₀ i) (sq_sqrt (B i).le)
  have A : ∀ᶠ i in atTop, Coord (a i) (U i) ∧ gapCost (a i) (U i) ≤ δ i^2 :=
    Eventually.of_forall fun i => ⟨(I i).1,(W i).1.2.2.1⟩
  have l := law_l1 H.2.2.2.2.1 g t
  refine residual_coercivity j D (U := U) (V := V) o H h g t a₀ z
    (Eventually.of_forall fun i => (W i).1)
    (proxy_mass a₀ z l A (Eventually.of_forall fun i => (I i).2.2.1))
    (fun T hT => proxy_region_zero a₀ z l A T (v.mono fun _ f => f _ hT))
    ?_ zero_lt_one (Eventually.of_forall fun i => (W i).2)
  have b := t.const_mul s
  rw [mul_zero] at b
  intro ε pe
  filter_upwards [b.eventually_lt_const pe] with i hi
  unfold U V
  rw [← (I i).2.2.2.2.1,div_lt_iff₀ (sq_pos_of_pos (a₀ i))]
  have θ : 0 < totalWeight (E i) := g i
  exact (y i).trans_lt ((mul_le_mul_of_nonneg_left (I i).2.2.2.2.2
    (mul_pos ps θ).le).trans_lt (by
      unfold δ
      rw [sq_sqrt (B i).le]
      exact mul_lt_mul_of_pos_right hi (B i)))

private theorem wide_scale {T r δ : ℕ → ℝ}
    (g : ∀ i, 0 < T i) (_p : ∀ i, 0 < r i) (s : ∀ i, 0 < δ i)
    (h : ∀ i : ℕ, ((i:ℝ)+1)^2*(T i*r i^2) < δ i^2) :
    (∀ i, r i*√(T i) ≤ δ i) ∧ Tendsto (fun i => T i*r i^2/δ i^2) atTop (𝓝 0) := by
  have y (i : ℕ) : 1 ≤ ((i:ℝ)+1)^2 := one_le_pow₀ (by simp)
  constructor
  · intro i
    apply le_of_sq_le_sq _ (s i).le
    rw [mul_pow,sq_sqrt (g i).le,mul_comm]
    exact (le_mul_of_one_le_left (mul_nonneg (g i).le (sq_nonneg _)) (y i)).trans (h i).le
  have j : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l := j.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at l
  refine squeeze_zero (fun i => div_nonneg (mul_nonneg (g i).le (sq_nonneg _)) (sq_nonneg _))
    (fun i => ?_) l
  rw [div_pow,one_pow,div_le_div_iff₀ (sq_pos_of_pos (s i)) (by positivity),one_mul,mul_comm]
  exact (h i).le

private theorem wide_deficit {T r δ A D Q : ℕ → ℝ} {N s : ℝ}
    (g : ∀ i, 0 < T i) (t : Tendsto T atTop (𝓝 0)) (p : ∀ i, 0 < r i)
    (a : Tendsto (fun i => A i/r i^2) atTop (𝓝 N)) (s₀ : ∀ i, 0 < δ i)
    (l : Tendsto (fun i => T i*r i^2/δ i^2) atTop (𝓝 0))
    (d : ∀ᶠ i in atTop, D i ≤ 2*A i+8*δ i^2) (ps : 0 < s)
    (c : ∀ i, Q i ≤ s*T i*D i) :
    ∀ ε > 0, ∀ᶠ i in atTop, Q i/δ i^2 < ε := by
  have h := (((a.mul l).const_mul 2).add (t.const_mul 8)).const_mul s
  rw [mul_zero,mul_zero,mul_zero,add_zero,mul_zero] at h
  intro ε pe
  filter_upwards [d,h.eventually_lt_const pe] with i di hi
  refine lt_of_le_of_lt ?_ hi
  refine (div_le_div_of_nonneg_right ((c i).trans
    (mul_le_mul_of_nonneg_left di (mul_pos ps (g i)).le)) (sq_nonneg _)).trans_eq ?_
  have := p i
  have := s₀ i
  field_simp

private theorem wide_energy {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    {δ : ℕ → ℝ} (s₀ : ∀ i, 0 < δ i) (q : Tendsto δ atTop (𝓝 0))
    (j : ∀ i, δ i^2 = shiftLoss (E i) (a i) (c i) m w (F i) (G i) (L i) (r i))
    (v : ∀ i, r i*√(totalWeight (E i)) ≤ δ i)
    (w₀ : Tendsto (fun i => totalWeight (E i)*r i^2/δ i^2) atTop (𝓝 0))
    {s : ℝ} (ps : 0 < s) (y : ∀ i, cheap (E i) (F i) (G i) s) :
    let U := fun i => shiftResidual (a i) m (E i).p (F i) (L i) (r i)
    let V := fun i => shiftResidual (c i) w (E i).q (G i) (L i) (r i)
    (∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i)) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, energy (E i) (a i) (c i) (U i) (V i)/δ i^2 < ε) := by
  intro U V
  have a₁ := shiftRoot_range H.1 o k p z
  have a₂ := shiftRoot_range (swap_center H.1) ⟨o.2,o.1⟩ k p z
  have D (i) := physical_pair (u i) (H.2.2.2.1 i)
  have J : ∀ᶠ i in atTop, SmallGaps (a i) (c i) (U i) (V i) (δ i) := by
    filter_upwards [a₁,a₂] with i xi yi
    exact (normal_scale (divided_coord (shiftRoot_coord H.1 o (k i) _ _) (D i).1 xi)
      (divided_coord (shiftRoot_coord (swap_center H.1) ⟨o.2,o.1⟩ (k i) _ _) (D i).2.1 yi)
      (s₀ i) (j i)).1
  let b := axis_norm (n := n) ⟨0,e.hn⟩
  have t₁ := energy_transport (U := U) (V := V) o H h g t l k p z s₀ q zero_lt_one
    (Eventually.of_forall fun i => by rw [one_mul]; exact v i) J
  have t₂ := (simultaneous_variation o H h g t l b k p z).mul w₀
  rw [mul_zero] at t₂
  have t₃ := wide_deficit (T := totalWeight ∘ E)
    (D := fun i => bareMazurDistSq (E i) (F i) (G i))
    (Q := fun i => bianchiEgnellDeficit (E i) (F i) (G i)) g t p
    (moving_gap o H g t b k p z) s₀ w₀ (by
      filter_upwards [a₁,a₂] with i xi yi
      rw [j]
      exact (shift_loss_bounds H.1 o (H.2.2.2.1 i) (u i) (k i) xi yi).2) ps y
  have b' := t₁.add t₂
  rw [add_zero] at b'
  refine ⟨J,fun ε pe => ?_⟩
  filter_upwards [t₃ _ (half_pos pe),b'.eventually_const_lt (neg_lt_zero.mpr (half_pos pe))]
    with i hi bi
  have B : 0 < totalWeight (E i)*r i^2 := mul_pos (g i) (sq_pos_of_pos (p i))
  unfold U V at bi ⊢
  rw [shift_recompose,shift_recompose,← (D i).2.2.2.2.1,
    div_mul_div_cancel₀ B.ne',sub_div,sub_div] at bi
  linarith only [bi,hi]

private theorem rule_out_wide {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {S : CenteredSolution e.toGlobal} (j : Model S m w) {R : ℝ}
    (D : Detects S (testRegions n R)) {F G : ℕ → Space n → ℝ}
    (u : ∀ i, unitInputs (E i) (F i) (G i))
    (t₀ : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0))
    {L : ℕ → Space n} (k : ∀ i, ‖L i‖ = 1) {r : ℕ → ℝ}
    (p : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0))
    (v : ∀ᶠ i in atTop, aligned (E i) (a i) m (F i) (r i • L i) R)
    (w₀ : ∀ i : ℕ, ((i:ℝ)+1)^2*(totalWeight (E i)*r i^2) <
      shiftLoss (E i) (a i) (c i) m w (F i) (G i) (L i) (r i))
    {s : ℝ} (ps : 0 < s) (y : ∀ i, cheap (E i) (F i) (G i) s) : False := by
  let U := fun i => shiftResidual (a i) m (E i).p (F i) (L i) (r i)
  let V := fun i => shiftResidual (c i) w (E i).q (G i) (L i) (r i)
  let B := fun i => shiftLoss (E i) (a i) (c i) m w (F i) (G i) (L i) (r i)
  let δ := fun i => √(B i)
  have B₀ (i) : 0 < B i :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (mul_nonneg
      (show 0 < totalWeight (E i) from g i).le (sq_nonneg _))) (w₀ i)
  have s₀ (i) : 0 < δ i := sqrt_pos.mpr (B₀ i)
  have q : Tendsto δ atTop (𝓝 0) := by
    simpa only [sqrt_zero] using (shift_loss_limit o H g t u t₀ k p z).sqrt
  have b₂ (i) : δ i^2 = B i := sq_sqrt (B₀ i).le
  obtain ⟨v',w'⟩ := wide_scale (T := totalWeight ∘ E) g p s₀
    (fun i => (w₀ i).trans_eq (b₂ i).symm)
  obtain ⟨J,W⟩ := wide_energy o H h g t l u k p z s₀ q b₂ v' w' ps y
  have A : zeroRegions a U m δ (testRegions n R) := by
    intro T hT
    refine proxy_region H.1 o (T := totalWeight ∘ E) g t H.2.2.2.2.1 k p z s₀ q
      (Eventually.of_forall v') (U := U) (J.mono fun _ j => ⟨j.1,j.2.2.1⟩) T ?_
    filter_upwards [v] with i vi
    unfold U
    rw [shift_recompose]
    exact vi T hT
  refine residual_coercivity j D (U := U) (V := V) o H h g t s₀ q J ?_ A W zero_lt_one ?_
  · simpa only [setIntegral_univ] using A univ (Or.inl (Or.inl rfl))
  refine Eventually.of_forall fun i => ?_
  rw [← add_div,show gapCost (a i) (U i)+gapCost (c i) (V i) = δ i^2 from (b₂ i).symm,
    div_self (sq_pos_of_pos (s₀ i)).ne']

private theorem close_of_loss {d : BareExponents n} {a c : Density n}
    {F G : Space n → ℝ} {v : Space n} {r K : ℝ}
    (u : shiftLoss d a c m w F G v r ≤ K^2*(totalWeight d*r^2)) :
    CloseShift d a c m w F G v r K :=
  ⟨(le_add_of_nonneg_right (gap_nonneg _ _)).trans u,
    (le_add_of_nonneg_left (gap_nonneg _ _)).trans u⟩

private theorem rule_out_nonzero {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {S : CenteredSolution e.toGlobal} (j : Model S m w) {R : ℝ}
    (D : Detects S (testRegions n R)) {F G : ℕ → Space n → ℝ}
    (u : ∀ i, unitInputs (E i) (F i) (G i))
    (x : ∀ i, 0 < bareMazurDistSq (E i) (F i) (G i))
    (q : Tendsto (fun i => rebase (E i) (a i) (c i) (F i) (G i)) atTop (𝓝 0))
    {Z : ℕ → Space n} (a₀ : ∀ i, Z i ≠ 0) (z₀ : Tendsto Z atTop (𝓝 0))
    (A : ∀ᶠ i in atTop, aligned (E i) (a i) m (F i) (Z i) R)
    {v : Space n} (hv : ‖v‖ = 1)
    {s : ℝ} (ps : 0 < s) (hs : s < (b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)))
    (y : ∀ i, cheap (E i) (F i) (G i) s) : False := by
  let r := fun i => ‖Z i‖
  let L := fun i => (r i)⁻¹ • Z i
  have p (i) : 0 < r i := norm_pos_iff.mpr (a₀ i)
  have z : Tendsto r atTop (𝓝 0) := by simpa only [norm_zero] using z₀.norm
  have k (i) : ‖L i‖ = 1 := by
    rw [show L i = (r i)⁻¹ • Z i from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (p i))]
    exact inv_mul_cancel₀ (p i).ne'
  have V : ∀ᶠ i in atTop, aligned (E i) (a i) m (F i) (r i • L i) R := by
    filter_upwards [A] with i hi
    unfold L
    rw [smul_inv_smul₀ (p i).ne']
    exact hi
  have B : ∃ K ≥ 1, ∀ᶠ i in atTop,
      CloseShift (E i) (a i) (c i) m w (F i) (G i) (L i) (r i) K := by
    by_contra! N
    choose φ eφ bad using fun i : ℕ => frequently_atTop.mp (N ((i:ℝ)+1) (by simp)) i
    have K : Tendsto φ atTop atTop := tendsto_atTop_mono eφ tendsto_id
    refine rule_out_wide o (laws_subseq H K) (fun i => h _) (fun i => g _)
      (t.comp K) (l.comp K) j D (F := F ∘ φ) (G := G ∘ φ) (fun i => u _) (q.comp K)
      (L := L ∘ φ) (fun i => k _) (r := r ∘ φ) (fun i => p _) (z.comp K)
      (K.eventually V) (fun i => ?_) ps (fun i => y _)
    exact lt_of_not_ge (fun h' => bad i (close_of_loss h'))
  obtain ⟨K,hk,c'⟩ := B
  obtain ⟨i,hi⟩ := (narrow_price o H h g t l k p z hv hk u x c' s hs).exists
  rw [lt_div_iff₀ (show 0 < totalWeight (E i) from g i),lt_div_iff₀ (x i)] at hi
  exact hi.not_ge (y i)

private theorem collapsed_absurd {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {F G : ℕ → Space n → ℝ} (u : ∀ i, unitInputs (E i) (F i) (G i))
    (x : ∀ i, 0 < bareMazurDistSq (E i) (F i) (G i))
    (q : Tendsto (fun i => bareMazurDistSq (E i) (F i) (G i)) atTop (𝓝 0))
    {v : Space n} (hv : ‖v‖ = 1)
    {s : ℝ} (ps : 0 < s) (hs : s < (b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)))
    (y : ∀ i, cheap (E i) (F i) (G i) s) : False := by
  obtain ⟨S,j⟩ := median_model H.2.1 (Center.opt H.1)
  obtain ⟨R,p,D⟩ := separating_regions j o
  obtain ⟨X,Y,Z,U,d',x',z,A,Q⟩ := normalize_collapsed H g t p u x q
  have P (i) : 0 < bareMazurDistSq (E i) (X i) (Y i) := (x i).trans_eq (x' i).symm
  have Y' (i) : cheap (E i) (X i) (Y i) s := by
    rw [cheap,d',x']
    exact y i
  by_cases B : ∀ᶠ i in atTop, Z i = 0
  · refine rule_out_center o H h g t j D U P Q ?_ ps Y'
    filter_upwards [B,A] with i hi ai
    exact hi ▸ ai
  push Not at B
  choose φ jφ aφ using frequently_atTop.mp B
  have K : Tendsto φ atTop atTop := tendsto_atTop_mono jφ tendsto_id
  exact rule_out_nonzero o (laws_subseq H K) (fun i => h _) (fun i => g _)
    (t.comp K) (l.comp K) j D (F := X ∘ φ) (G := Y ∘ φ) (fun i => U _) (fun i => P _)
    (Q.comp K) (Z := Z ∘ φ) aφ (z.comp K) (K.eventually A) hv ps hs (fun i => Y' _)

/-- A single physical radius works for a whole tail of the path. -/
private theorem collapsed_lower {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) :
    ∀ k < (b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v)),
      ∃ δ > 0, ∀ᶠ i in atTop, ∀ r ∈ ratios (E i) (Iic δ), k < r/totalWeight (E i) := by
  intro k hk
  have p := (reduced_asymptotic H.1 o hv (split_bounds g l)).2.2.2.1
  obtain ⟨s,a₀,hs⟩ := exists_between (max_lt hk p)
  obtain ⟨ks,ps⟩ := max_lt_iff.mp a₀
  by_contra! N
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  have pδ (i) : 0 < δ i := by unfold δ; positivity
  choose φ j r hr b' using fun i : ℕ => frequently_atTop.mp (N _ (pδ i)) i
  have K : Tendsto φ atTop atTop := tendsto_atTop_mono j tendsto_id
  let D := E ∘ φ
  change ∀ i, ∃ X Y, unitInputs (D i) X Y ∧ 0 < bareMazurDistSq (D i) X Y ∧
    bareMazurDistSq (D i) X Y ∈ Iic (δ i) ∧
    r i = bianchiEgnellDeficit (D i) X Y / bareMazurDistSq (D i) X Y at hr
  choose X Y u x v' y using hr
  have q : Tendsto (fun i => bareMazurDistSq (D i) (X i) (Y i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (x i).le) (fun i => v' i)
      (show Tendsto δ atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  refine collapsed_absurd o (laws_subseq H K) (fun i => h _) (fun i => g _)
    (t.comp K) (l.comp K) u x q hv ps hs ?_
  intro i
  have hi : r i / totalWeight (D i) < s := (b' i).trans_lt ks
  rw [y,div_lt_iff₀ (show 0 < totalWeight (D i) from g _),div_lt_iff₀ (x i)] at hi
  exact hi.le

/-! ## Limits on a fixed median-normalized unweighted orbit -/

private theorem median_open (hn : 1 ≤ n) (r : medianPair m w) :
    ballIntegral m.val 1 = 1/2 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have a : ∀ᵐ x : Space n, x ∉ Metric.sphere (0 : Space n) 1 := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    exact Measure.addHaar_sphere volume 0 1
  refine Eq.trans (setIntegral_congr_set ?_) r.2.2
  filter_upwards [a] with x hx
  have j : dist x 0 ≠ 1 := hx
  exact propext (lt_iff_le_and_ne.trans (and_iff_left j))

private theorem input_mass {p : ℝ} (hp : 0 < p) (r : RadialAntitonePos m.val) :
    massFn p (m.input p) = m.val := by
  funext x
  rw [massFn,Real.norm_eq_abs,power_input r hp]

private theorem density_identification {a : Density n}
    (c : Continuous m.val) (v : Continuous a.val) (r : RadialAntitonePos m.val)
    (u : RadialAntitonePos a.val) {p : ℝ} (hp : 0 < p) (k : a.input p =ᵐ[volume] m.input p) :
    a = m := by
  have z : a.val =ᵐ[volume] m.val := by
    rw [← input_mass hp u,← input_mass hp r]
    filter_upwards [k] with x hx
    exact congrArg (fun t : ℝ => ‖t‖^p) hx
  have E := Measure.eq_of_ae_eq z v c
  cases a
  cases m
  cases E
  rfl

private theorem median_unique {a c : Density n} (C : Center e m w) (r : medianPair m w)
    (A : Center e a c) (s : medianPair a c) : a = m ∧ c = w := by
  obtain ⟨ρ,p,H⟩ := centered_orbit C s (Center.opt A)
  have u : a.input e.p =ᵐ[volume] rescale e.p ρ (m.input e.p) := (H e).1
  have v : c.input e.q =ᵐ[volume] rescale e.q ρ (w.input e.q) := (H e).2
  have q := region_rescale e.p_pos p (m.input e.p) (Metric.ball 0 1)
  rw [ball_rescale p,mul_one,input_mass e.p_pos r.1] at q
  have k : ballIntegral m.val ρ = ballIntegral m.val 1 := by
    rw [median_open e.hn r,← median_open e.hn s,ballIntegral,ballIntegral,← q,
      ← input_mass e.p_pos s.1]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [u] with x hx
    exact congrArg (fun t : ℝ => ‖t‖^e.p) hx.symm
  have a₁ : ρ = 1 := (ballIntegral_strict e.hn m).injOn p (show (0:ℝ) < 1 from zero_lt_one) k
  subst ρ
  have id₁ (p : ℝ) (f : Space n → ℝ) : rescale p 1 f = f := by
    funext x
    simp [rescale]
  rw [id₁] at u v
  exact ⟨density_identification (Center.cm C) (Center.cm A) r.1 s.1 e.p_pos u,
    density_identification (Center.cw C) (Center.cw A) r.2.1 s.2.1 e.q_pos v⟩

private theorem path_laws (C : Center e m w) (r : medianPair m w)
    (o : IsUnweightedSymmetric e) (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b)) :
    ∃ a c d f, Laws e E m w a c d f b := by
  obtain ⟨M,W,a,c,d,f,H⟩ := laws_exist o h g t l
  obtain ⟨rfl,rfl⟩ := median_unique C r H.1 H.2.1
  exact ⟨a,c,d,f,H⟩

private def localSlope (m w : Density n) (v : Space n) (b : ℝ) :=
  (b*Ivalue m v+(1-b)*Ivalue w v)/(2*(Nvalue m v+Nvalue w v))

private def bestSlope (m w : Density n) (v : Space n) (b : ℝ) :=
  sInf (q_w m.val w.val v b '' Ioi 0)

private theorem slope_data (C : Center e m w) (o : IsUnweightedSymmetric e)
    {v : Space n} (hv : ‖v‖ = 1) (hb : b ∈ Icc (0:ℝ) 1) :
    0 < bestSlope m w v b ∧ bestSlope m w v b ≤ localSlope m w v b ∧
    0 < localSlope m w v b ∧ Tendsto (q_w m.val w.val v b) (𝓝[>] 0) (𝓝 (localSlope m w v b)) := by
  obtain ⟨_,p,u⟩ := inf_pos C o
  obtain ⟨_,_,_,q,_,_,_,k⟩ := reduced_asymptotic C o hv hb
  refine ⟨p.trans_le (u v hv b hb),?_,q,k⟩
  apply ge_of_tendsto k
  filter_upwards [self_mem_nhdsWithin] with a pa
  refine csInf_le ⟨0,?_⟩ ⟨a,pa,rfl⟩
  rintro _ ⟨z,_,rfl⟩
  exact pin_lower C v b hb z

private theorem global_physical {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i),
      |sInf (R univ)/totalWeight (E i)-bestSlope m w v b| < ε := by
  apply (scalar_equivalence o h g t (fun _ => univ)
    (fun _ => ⟨⟨1,zero_lt_one,subset_univ _⟩,fun _ _ _ _ => mem_univ _⟩) _).mp
  refine tendsto_order.mpr ⟨fun k hk => ?_,fun k hk => ?_⟩
  · obtain ⟨s,u,j⟩ := exists_between hk
    have y := (slope_data H.1 o hv (split_bounds g l)).2.1
    obtain ⟨δ,p,B⟩ := collapsed_lower o H h g t l hv s (j.trans_le y)
    filter_upwards [B,away_lower H.1 o h g t l hv j p] with i bi ai
    have q : 0 < totalWeight (E i) := g i
    refine u.trans_le ((le_div_iff₀ q).mpr (le_csInf (best_nonempty _) ?_))
    rintro _ ⟨F,G,w,x,_,rfl⟩
    apply (le_div_iff₀ q).mp
    rcases le_total δ (bareMazurDistSq (E i) F G) with a|a
    · exact (ai F G w a).le
    exact (bi _ ⟨F,G,w,x,a,rfl⟩).le
  filter_upwards [upper H.1 o h g t l hv hk] with i hi
  exact (hi (ratios (E i)) (by simp [families])).2

private theorem local_by_radius (e : BareExponents n) (g : IsWeighted e)
    {δ s : ℝ} (p : 0 < δ) (h : ∀ r ∈ ratios e (Iic δ), s < r/totalWeight e) :
    s ≤ cn e/totalWeight e := by
  have R : ratios e ∈ families e := by simp [families]
  have q : 0 < totalWeight e := g
  have y := (price_limits R).2.2.2.2
  rw [← local_nonneg,localCoefficient,y.2,le_div_iff₀ q]
  apply ge_of_tendsto y.1
  have a : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).pow 2
  filter_upwards [self_mem_nhdsWithin,a.eventually_lt_const p] with r hr hi
  apply le_csInf (near_nonempty e hr)
  exact fun _ u => (le_div_iff₀ q).mp (h _ (price_mono R (Iic_subset_Iic.mpr hi.le) u)).le

private theorem local_lower {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b))
    {v : Space n} (hv : ‖v‖ = 1) :
    ∀ k < localSlope m w v b, ∀ᶠ i in atTop, k < cn (E i)/totalWeight (E i) := by
  intro k hk
  obtain ⟨s,ks,hs⟩ := exists_between hk
  obtain ⟨δ,p,j⟩ := collapsed_lower o H h g t l hv s hs
  filter_upwards [j] with i hi
  exact ks.trans_le (local_by_radius _ (g i) p hi)

private theorem angular_remainder {D T : ℕ → ℝ} {A : ℝ} (p : ∀ i, 0 < T i)
    (h : Tendsto (fun i => D i/T i) atTop (𝓝 A)) :
    Asymptotics.IsLittleO atTop (fun i => D i-T i*A) T := by
  apply (Asymptotics.isLittleO_iff_tendsto (fun i hi => absurd hi (p i).ne')).mpr
  have j := h.sub_const A
  rw [sub_self] at j
  exact j.congr fun i => by rw [sub_div,mul_div_cancel_left₀ _ (p i).ne']

private def rate (E : ℕ → BareExponents n) (z : ℕ → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun i => angularGap (E i) (z i)/totalWeight (E i)) atTop (𝓝 A) ∧
  Asymptotics.IsLittleO atTop (fun i => angularGap (E i) (z i)-totalWeight (E i)*A)
    (totalWeight ∘ E)

set_option maxHeartbeats 1800000 in
private theorem local_physical {a c : ℕ → Density n} {d f : Space n → ℝ}
    (o : IsUnweightedSymmetric e) (H : Laws e E m w a c d f b)
    (h : ∀ i, based e (E i)) (g : ∀ i, IsWeighted (E i))
    (t : Tendsto (totalWeight ∘ E) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/totalWeight (E i)) atTop (𝓝 b)) :
    ∃ s z : ℕ → ℝ, (∀ i, 𝑨[n,E i,s i,z i] ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i)^2 < ((E i).p-1)*((E i).q-1)) ∧
    ∀ v : Space n, ‖v‖ = 1 →
      (∀ ε > 0, ∀ᶠ i in atTop, ∀ P ∈ families (E i),
        |localCoefficient P/totalWeight (E i)-localSlope m w v b| < ε) ∧
      rate E s (localSlope m w v b*factor e) ∧ rate E z (localSlope m w v b*factor e) := by
  have r := H.2.2.1
  have j := H.2.2.2.1
  choose S J using fun i => median_model (r i) (j i)
  obtain ⟨s,F,P⟩ := price_data (S := S) o h g t r j J
  have K (i) := pow_le_pow_left₀ (F i).2.1 (F i).2.2.1 2
  refine ⟨s,fun i => firstNorm (S i),F,fun v hv => ?_⟩
  have B := upper_data (S := S) o h g t l H J K hv
  obtain ⟨u,y,z⟩ := (upper_results o h g t P B).2.mpr (local_lower o H h g t l hv)
  exact ⟨u,⟨y,angular_remainder (D := fun i => angularGap (E i) (s i))
    (T := totalWeight ∘ E) g y⟩,z,angular_remainder
      (D := fun i => angularGap (E i) (firstNorm (S i))) (T := totalWeight ∘ E) g z⟩

private theorem any_scalar {T : ℕ → ℝ} {u : ℕ → (Set ℝ → Set ℝ) → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i), |u i R/T i-L| < ε)
    {P : ℕ → Set ℝ → Set ℝ} (p : ∀ i, P i ∈ families (E i)) :
    Tendsto (fun i => u i (P i)/T i) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [h ε pe] with i hi
  rw [Real.dist_eq]
  exact hi _ (p i)

local notation "𝑭𝟎[" n "," e "," m "," w "]" =>
  (IsBareExtremal e (fun x => m x ^ (1/BareExponents.p e))
      (fun x => w x ^ (1/BareExponents.q e)) ∧
    IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
    Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), m x) = 1 ∧ (∫ x, w x) = 1 ∧
    (∫ x in Metric.closedBall 0 1, m x) = 1/2 ∧
    (∀ x, (m x ^ (1/BareExponents.p e)) ^ BareExponents.p e = m x) ∧
    (∀ x, (w x ^ (1/BareExponents.q e)) ^ BareExponents.q e = w x) ∧
    (∀ (v : EuclideanSpace ℝ (Fin n)) (h : ℝ),
      let D := fun (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) =>
        ∫ x, (√(f (x+h • v))-√((a^n)⁻¹*f (a⁻¹ • x)))^2
      𝑻[n,m,w,v] h = sInf ((fun a => D m a + D w a) '' Ioi 0)))

private theorem fixed_profile (C : Center e m w) (r : medianPair m w) :
    𝑭𝟎[n,e,m.val,w.val] := by
  refine ⟨(BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr
    (extremal_of_value (Center.opt C)),
    ⟨fun _ _ h => (Center.rm C).1 h,(Center.rm C).2⟩,
    ⟨fun _ _ h => (Center.rw C).1 h,(Center.rw C).2⟩,
    Center.cm C,Center.cw C,Center.pm C,Center.pw C,m.mass,w.mass,r.2.2,?_,?_,?_⟩
  · intro x
    rw [one_div,rpow_inv_rpow (Center.pm C x).le e.p_pos.ne']
  · intro x
    rw [one_div,rpow_inv_rpow (Center.pw C x).le e.q_pos.ne']
  intro v h D
  have j : transCost m.val w.val v h = transCost m.val w.val (-v) h := by
    unfold transCost
    simp_rw [rotate_at C (norm_neg v),rotate_at (swap_center C) (norm_neg v)]
  refine j.trans ?_
  simp only [transCost,transAt,smul_neg,sub_neg_eq_add,dilation,D]

local notation "𝑮𝑨𝑷[" E "," z "," A "]" =>
  (let T := fun i : ℕ => BareExponents.β (E i)+BareExponents.γ (E i)
   let D := fun i : ℕ => 1-BareExponents.P (E i)*BareExponents.Q (E i)*(z i)^2
   Tendsto (fun i => D i/T i) atTop (𝓝 A) ∧
   Asymptotics.IsLittleO atTop (fun i => D i-T i*A) T)

local notation "𝑪𝟏[" n "," E "," s "," z "]" =>
  (∀ i : ℕ, 𝑨[n,E i,s i,z i] ∧ 0 ≤ z i ∧ z i ≤ s i ∧
    (s i)^2 < (BareExponents.p (E i)-1)*(BareExponents.q (E i)-1))

set_option maxHeartbeats 3200000 in
/-- The same normalized pair works for every path, direction and scalar class.
The punctured local coefficient is taken at each fixed positive weight.
Even the choice of scalar class may vary along the sequence. -/
theorem bare_theorem_5_physical_limits {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ, 𝑭𝟎[n,e,m,w] ∧
    ∀ (E : ℕ → BareExponents n), 𝑩[e,E] → (∀ i, IsWeighted (E i)) → ∀ b : ℝ,
    Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0) →
    Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b) →
    ∃ s z : ℕ → ℝ, 𝑪𝟏[n,E,s,z] ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      let T := fun i => (E i).β+(E i).γ
      let I := 𝑰[n,m,v]
      let J := 𝑰[n,w,v]
      let N := 𝑵[n,m,v]+𝑵[n,w,v]
      let Q := 𝑸[n,m,w,v,b]
      let G := sInf (Q '' Ioi 0)
      let L := (b*I+(1-b)*J)/(2*N)
      let d := fun p : ℝ => 2*(p-1)/p^2
      let A := L*(1/d e.p+1/d e.q)
      0 < N ∧ 0 < I ∧ 0 < J ∧ 0 < G ∧ G ≤ L ∧ 0 < L ∧
      (∀ h > 0, 0 < 𝑻[n,m,w,v] h) ∧
      Tendsto (fun h => 𝑻[n,m,w,v] h/h^2) (𝓝[>] 0) (𝓝 N) ∧
      Tendsto (fun h => 𝑳[n,m,v] h/h^2) (𝓝[>] 0) (𝓝 (I/2)) ∧
      Tendsto (fun h => 𝑳[n,w,v] h/h^2) (𝓝[>] 0) (𝓝 (J/2)) ∧
      Tendsto Q (𝓝[>] 0) (𝓝 L) ∧
      (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ 𝑲[E i]) →
        Tendsto (fun i => sInf (R i univ)/T i) atTop (𝓝 G) ∧
        Tendsto (fun i => 𝑯[R i]/T i) atTop (𝓝 L)) ∧
      𝑮𝑨𝑷[E,s,A] ∧ 𝑮𝑨𝑷[E,z,A] := by
  obtain ⟨m,w,C,r,_⟩ := median_center o
  refine ⟨m.val,w.val,fixed_profile C r,?_⟩
  intro E h g b t l
  obtain ⟨a,c,d,f,H⟩ := path_laws (E := E) C r o h g t l
  obtain ⟨s,z,F,U⟩ := local_physical (E := E) o H h g t l
  refine ⟨s,z,F,?_⟩
  intro v hv T I J N Q G L d' A
  have hb := split_bounds (E := E) g l
  obtain ⟨i,j,k,_,x,y,z',_⟩ := reduced_asymptotic C o hv hb
  obtain ⟨p,u,q,W⟩ := slope_data C o hv hb
  obtain ⟨Y,B,D⟩ := U v hv
  refine ⟨i,j,k,p,u,q,?_,x,y,z',W,?_,B,D⟩
  · intro h ph
    exact (cost_bounds (Center.cm C) (Center.pm C) (Center.pw C) (Center.rm C)
      (Center.rw C) v h (by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ph.le]; exact ph)).1
  intro R hR
  exact ⟨any_scalar (E := E) (T := T) (u := fun _ P => sInf (P univ))
    (global_physical (E := E) o H h g t l hv) hR,
    any_scalar (E := E) (T := T) (u := fun _ => localCoefficient) Y hR⟩

set_option maxHeartbeats 2400000 in
/-- The optimal global constant for nonnegative, real or complex inputs.
The reduced problem uses only common dilations in the denominator. -/
theorem bare_theorem_5_global_slope {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ, 𝑭𝟎[n,e,m,w] ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      let T := fun i => (E i).β+(E i).γ
      let Q := 𝑸[n,m,w,v,b]
      let G := sInf (Q '' Ioi 0)
      0 < G ∧ (∀ h > 0, 0 < 𝑻[n,m,w,v] h) ∧
      ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ 𝑲[E i]) →
        Tendsto (fun i => sInf (R i univ)/T i) atTop (𝓝 G) := by
  obtain ⟨m,w,C,u⟩ := bare_theorem_5_physical_limits e o
  obtain ⟨_,_,_,U⟩ := u E h g b t l
  refine ⟨m,w,C,?_⟩
  intro v hv T Q G
  obtain ⟨_,_,_,p,_,_,d,_,_,_,_,j,_⟩ := U v hv
  exact ⟨p,d,fun R hR => (j R hR).1⟩

set_option maxHeartbeats 2400000 in
/-- The punctured local liminf in all three scalar classes, with the
translation coefficient computed from the two unweighted densities. -/
theorem bare_theorem_5_local_slope {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ m w : EuclideanSpace ℝ (Fin n) → ℝ, 𝑭𝟎[n,e,m,w] ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      let T := fun i => (E i).β+(E i).γ
      let N := 𝑵[n,m,v]+𝑵[n,w,v]
      let L := (b*𝑰[n,m,v]+(1-b)*𝑰[n,w,v])/(2*N)
      0 < N ∧ 0 < L ∧ Tendsto 𝑸[n,m,w,v,b] (𝓝[>] 0) (𝓝 L) ∧
      ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ 𝑲[E i]) →
        Tendsto (fun i => 𝑯[R i]/T i) atTop (𝓝 L) := by
  obtain ⟨m,w,C,u⟩ := bare_theorem_5_physical_limits e o
  obtain ⟨_,_,_,U⟩ := u E h g b t l
  refine ⟨m,w,C,?_⟩
  intro v hv T N L
  obtain ⟨p,_,_,_,_,q,_,_,_,_,r,j,_⟩ := U v hv
  exact ⟨p,q,r,fun R hR => (j R hR).2⟩

set_option maxHeartbeats 2400000 in
/-- The first angular sector is the odd space when the dimension is one.
Both the normal operator norm and the first angular norm give the same
linear coefficient and a remainder of smaller order than the weight. -/
theorem bare_theorem_5_angular_rate {n : ℕ} (e : BareExponents n)
    (o : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (h : 𝑩[e,E])
    (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    ∃ (m w : EuclideanSpace ℝ (Fin n) → ℝ) (s z : ℕ → ℝ),
    𝑭𝟎[n,e,m,w] ∧ 𝑪𝟏[n,E,s,z] ∧
    ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      let d := fun p : ℝ => 2*(p-1)/p^2
      let N := 𝑵[n,m,v]+𝑵[n,w,v]
      let L := (b*𝑰[n,m,v]+(1-b)*𝑰[n,w,v])/(2*N)
      let A := L*(1/d e.p+1/d e.q)
      0 < L ∧ 0 < A ∧ 𝑮𝑨𝑷[E,z,A] ∧ 𝑮𝑨𝑷[E,s,A] := by
  obtain ⟨m,w,C,u⟩ := bare_theorem_5_physical_limits e o
  obtain ⟨s,z,F,U⟩ := u E h g b t l
  refine ⟨m,w,s,z,C,F,?_⟩
  intro v hv d N L A
  obtain ⟨_,_,_,_,_,q,_,_,_,_,_,_,a,c⟩ := U v hv
  have P : 0 < d e.p := div_pos (mul_pos (by norm_num) (sub_pos.mpr e.hp)) (sq_pos_of_pos e.p_pos)
  have Q : 0 < d e.q := div_pos (mul_pos (by norm_num) (sub_pos.mpr e.hq)) (sq_pos_of_pos e.q_pos)
  exact ⟨q,mul_pos q (add_pos (one_div_pos.mpr P) (one_div_pos.mpr Q)),c,a⟩

/-! ## The physical conformal dichotomy -/

open private input_F from HlsLean.Foundations.SmoothAnalyticHessian

private theorem diagonal_median (o : IsDiagonalLieb e) :
    medianPair (rho e.hn) (rho e.hn) := by
  have C := diagonal_center o
  have r := antitone_density (Center.pm C) (Center.rm C)
  refine ⟨r,r,?_⟩
  have h := SmoothAnalytic.Diagonal.median_one o
  rw [← input_F o] at h
  simp_rw [power_input r e.p_pos] at h
  exact h

private theorem strict_physical {G L : ℝ} (p : G < L) (g : ∀ i, IsWeighted (E i))
    (x : ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i),
      |sInf (R univ)/totalWeight (E i)-G| < ε)
    (y : ∀ ε > 0, ∀ᶠ i in atTop, ∀ R ∈ families (E i),
      |localCoefficient R/totalWeight (E i)-L| < ε) :
    ∀ᶠ i in atTop, ∀ R ∈ families (E i), sInf (R univ) < localCoefficient R := by
  have q := half_pos (sub_pos.mpr p)
  filter_upwards [x _ q,y _ q] with i xi yi
  intro R hR
  have a := (abs_lt.mp (xi R hR)).2
  have b := (abs_lt.mp (yi R hR)).1
  exact (div_lt_div_iff_of_pos_right (show 0 < totalWeight (E i) from g i)).mp
    (by linarith only [a,b])

private theorem minimum_unique {Q : ℝ → ℝ} {G r : ℝ} (p : 0 < r) (j : Q r = G)
    (h : ∀ t > 0, t ≠ r → Q r < Q t) : ∃! t : ℝ, 0 < t ∧ Q t = G := by
  refine ⟨r,⟨p,j⟩,fun t ht => ?_⟩
  by_contra ne
  exact (h t ht.1 ne).ne (j.trans ht.2.symm)

set_option maxHeartbeats 3200000 in
/-- The conformal slopes for the original deficit and both angular norms.
In dimensions one and two the optimal positive length is unique, and
the global constant is strictly below the local constant for every
scalar class at all sufficiently small weights along the path. -/
theorem bare_theorem_5_conformal_dichotomy_physical {n : ℕ} (e : BareExponents n)
    (o : IsDiagonalLieb e) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (E : ℕ → BareExponents n) (h : 𝑩[e,E]) (g : ∀ i, IsWeighted (E i)) (b : ℝ)
    (t : Tendsto (fun i => (E i).β+(E i).γ) atTop (𝓝 0))
    (l : Tendsto (fun i => (E i).β/((E i).β+(E i).γ)) atTop (𝓝 b)) :
    let u := fun x : EuclideanSpace ℝ (Fin n) => ((1+‖x‖^2)^n)⁻¹
    let m := fun x => (∫ y, u y)⁻¹*u x
    let Q := 𝑸[n,m,m,v,b]
    let G := sInf (Q '' Ioi 0)
    let L := ((n:ℝ)+1)/(n:ℝ)^2
    let T := fun i => (E i).β+(E i).γ
    let d := fun p : ℝ => 2*(p-1)/p^2
    let A := L*(1/d e.p+1/d e.q)
    𝑭𝟎[n,e,m,m] ∧ 0 < G ∧ 0 < L ∧ Tendsto Q (𝓝[>] 0) (𝓝 L) ∧
    L = (b*𝑰[n,m,v]+(1-b)*𝑰[n,m,v])/(2*(𝑵[n,m,v]+𝑵[n,m,v])) ∧
    (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ 𝑲[E i]) →
      Tendsto (fun i => sInf (R i univ)/T i) atTop (𝓝 G) ∧
      Tendsto (fun i => 𝑯[R i]/T i) atTop (𝓝 L)) ∧
    (∃ s z : ℕ → ℝ, 𝑪𝟏[n,E,s,z] ∧ 𝑮𝑨𝑷[E,z,A] ∧ 𝑮𝑨𝑷[E,s,A]) ∧
    ((3 ≤ n ∧ G = L ∧ ∀ h > 0, L < Q h) ∨
      ((n = 1 ∨ n = 2) ∧ G < L ∧ (∃! r : ℝ, 0 < r ∧ Q r = G) ∧
        ∀ᶠ i in atTop, ∀ R ∈ 𝑲[E i], sInf (R univ) < 𝑯[R])) := by
  intro u m Q G L T d A
  have base : IsUnweightedSymmetric e := ⟨o.1,o.2.1⟩
  have C := diagonal_center o
  have r := diagonal_median o
  have a : (rho e.hn).val = m := diagonal_bubble e.hn
  have k := conformal_dichotomy e.hn hv b
  change Tendsto Q _ (𝓝 L) ∧ 0 < G ∧ _ at k
  have hb := split_bounds (E := E) g l
  have j : Tendsto (q_w (rho e.hn).val (rho e.hn).val v b) (𝓝[>] 0) (𝓝 L) := by
    rw [a]
    exact k.1
  have data := slope_data C base hv hb
  have eq := tendsto_nhds_unique data.2.2.2 j
  have z : bestSlope (rho e.hn) (rho e.hn) v b = G := by
    rw [bestSlope,a]
    rfl
  obtain ⟨a',c',d',f,H⟩ := path_laws (E := E) C r base h g t l
  have x := global_physical (E := E) base H h g t l hv
  obtain ⟨s,z',F,U⟩ := local_physical (E := E) base H h g t l
  obtain ⟨y,B,D⟩ := U v hv
  rw [z] at x
  rw [eq] at y B D
  refine ⟨?_,k.2.1,data.2.2.1.trans_eq eq,k.1,?_,?_,⟨s,z',F,D,B⟩,?_⟩
  · have f' := fixed_profile C r
    rw [a] at f'
    exact f'
  · rw [← a]
    exact eq.symm
  · intro R hR
    exact ⟨any_scalar (E := E) (T := T) (u := fun _ P => sInf (P univ)) x hR,
      any_scalar (E := E) (T := T) (u := fun _ => localCoefficient) y hR⟩
  rcases k.2.2 with n₃|⟨n₂,p,r',⟨pr,h'⟩,_⟩
  · exact Or.inl n₃
  have q : Q r' = G := by
    apply strict_minimum _ pr h'
    intro s _
    have i := pin_lower C v b hb s
    rw [a] at i
    exact i
  have hn := e.hn
  exact Or.inr ⟨by omega,p,minimum_unique pr q h',strict_physical (E := E) p g x y⟩

end HlsLean.Thm5Limits
end

/- The proof dependency check includes private auxiliaries. Every
public statement must expand to bare mathematical vocabulary. -/
open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.Thm5Limits.bare_theorem_5_shifted_tests,
    `HlsLean.Thm5Limits.bare_theorem_5_constants,
    `HlsLean.Thm5Limits.bare_theorem_5_global_upper,
    `HlsLean.Thm5Limits.bare_theorem_5_reduced_limits,
    `HlsLean.Thm5Limits.bare_theorem_5_conformal_upper,
    `HlsLean.Thm5Limits.bare_theorem_5_angular_rate_iff,
    `HlsLean.Thm5Limits.bare_theorem_5_profile_lower,
    `HlsLean.Thm5Limits.bare_theorem_5_exterior_limit,
    `HlsLean.Thm5Limits.bare_theorem_5_global_slope_iff,
    `HlsLean.Thm5Limits.bare_theorem_5_local_slope_iff,
    `HlsLean.Thm5Limits.bare_theorem_5_local_and_angular_limits,
    `HlsLean.Thm5Limits.bare_theorem_5_annular_limits,
    `HlsLean.Thm5Limits.bare_theorem_5_conformal_annular_dichotomy,
    `HlsLean.Thm5Limits.bare_theorem_5_bounded_slopes,
    `HlsLean.Thm5Limits.bare_theorem_5_scalar_transfer,
    `HlsLean.Thm5Limits.bare_theorem_5_law_derivatives,
    `HlsLean.Thm5Limits.bare_theorem_5_local_and_angular_upper,
    `HlsLean.Thm5Limits.bare_theorem_5_joint_shift_limit,
    `HlsLean.Thm5Limits.bare_theorem_5_operator_convergence,
    `HlsLean.Thm5Limits.bare_theorem_5_mixed_tails,
    `HlsLean.Thm5Limits.bare_theorem_5_joint_shift_gradient,
    `HlsLean.Thm5Limits.bare_theorem_5_narrow_shift_lower,
    `HlsLean.Thm5Limits.bare_theorem_5_physical_limits,
    `HlsLean.Thm5Limits.bare_theorem_5_global_slope,
    `HlsLean.Thm5Limits.bare_theorem_5_local_slope,
    `HlsLean.Thm5Limits.bare_theorem_5_angular_rate,
    `HlsLean.Thm5Limits.bare_theorem_5_conformal_dichotomy_physical]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if info.isAxiom then throwError "Local postulate {name}"
    let deps ← collectAxioms name
    if (targets.extract 22 targets.size).contains name then
      logInfo m!"{name} depends on {deps}"
    for a in deps do
      unless allowed.contains a do throwError "Unexpected dependency {a} in {name}"
    if (`HlsLean.Thm5Limits).isPrefixOf name && !name.isInternal && !targets.contains name then
      if let .thmInfo _ := info then throwError "Missing public theorem {name} in manifest"
  for name in targets do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Missing local theorem {name}"
    for c in decl.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected type dependency {m} / {c} in {name}"
  logInfo m!"Theorem5LimitsCompletion verified {targets.size} bare types and {count} local declarations with allowed dependencies {allowed}."
