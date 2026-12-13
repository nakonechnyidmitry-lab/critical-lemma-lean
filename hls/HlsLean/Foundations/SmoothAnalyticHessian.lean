import HlsLean.Foundations.BareBridge
import HlsLean.Foundations.HighOrderGlobalUniqueness
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Curvature in the four affine Stein–Weiss coordinates

The two weights are allowed to vanish. We use an ambient vector space for
derivatives and keep the agreement with the sharp value on its physical domain.

* On the entire domain, the centered logarithmic second differences have a
  locally uniform positive quadratic lower bound.
* On each open face, the sharp value and its logarithm are jointly C¹.
  The Fréchet Hessian exists and is positive definite almost everywhere in
  that face's own dimension.
* The exponentially weighted angular kernel is locally analytic in L¹ in
  all four coordinates, including variation of the order.
* On the equal-exponent unweighted line, the normalized fields, the sharp
  constant and its logarithm are analytic in the order. The physical fields
  have the same regularity in the locally fixed spaces of Theorem 6.

The general higher regularity of the optimizer and existence of a C²
extension at every point are left open here.
-/

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal ContDiff ZeroAtInfty RealInnerProductSpace InnerProduct NNReal

namespace HlsLean.SmoothAnalytic

open Bare Global SmoothDependence LiebExistence
variable {n : ℕ}

/-! ## The affine domain -/

abbrev Param := ℝ × ℝ × ℝ × ℝ

/-- The order in affine coordinates. -/
def order (n : ℕ) (y : Param) : ℝ :=
  (n : ℝ) * (y.1 + y.2.1 - 1) + y.2.2.1 + y.2.2.2

def coord (e : BareExponents n) : Param := (1/e.p, 1/e.q, e.β, e.γ)

def clearEnds (n : ℕ) (d : Param) : Prop :=
  let A := (n : ℝ) * (1 - d.1) - d.2.2.1
  let B := (n : ℝ) * (1 - d.2.1) - d.2.2.2
  let P := d.1 / (1 - d.1)
  let Q := d.2.1 / (1 - d.2.1)
  Q*A ≠ B ∧ P*B ≠ A ∧ Q*B ≠ A ∧ P*A ≠ B

theorem order_coord (e : BareExponents n) : order n (coord e) = e.α := by
  have h : ((n : ℝ) - e.α + e.β + e.γ) = (2 - (1 / e.p + 1 / e.q)) * n :=
    (div_eq_iff e.dim_pos.ne').mp (by linarith only [e.hcrit])
  dsimp [order, coord]
  linarith only [h]

theorem coord_injective (n : ℕ) : Function.Injective (@coord n) := by
  intro e d he
  have h := congrArg (order n) he
  rw [order_coord, order_coord] at h
  simp only [coord, Prod.mk.injEq, one_div, inv_inj] at he
  exact BareExponents.ext h he.1 he.2.1 he.2.2.1 he.2.2.2

/-- The open set obtained by dropping the two weak weight inequalities. -/
def ambient (n : ℕ) : Set Param := {y |
  0 < y.1 ∧ y.1 < 1 ∧ 0 < y.2.1 ∧ y.2.1 < 1 ∧ 1 < y.1 + y.2.1 ∧
  y.2.2.1 < (n : ℝ) * (1 - y.1) ∧ y.2.2.2 < (n : ℝ) * (1 - y.2.1)}

theorem ambient_open (n : ℕ) : IsOpen (ambient n) := by
  unfold ambient
  simp only [ofPred_and]
  repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)

theorem coord_mem (e : BareExponents n) : coord e ∈ ambient n :=
  ⟨one_div_pos.mpr e.p_pos, (div_lt_one e.p_pos).mpr e.hp,
   one_div_pos.mpr e.q_pos, (div_lt_one e.q_pos).mpr e.hq, e.inv_p_add_inv_q_gt_one,
   e.hβ_lt, e.hγ_lt⟩

theorem realize (hn : 1 ≤ n) {y : Param} (h : y ∈ ambient n)
    (hb : 0 ≤ y.2.2.1) (hg : 0 ≤ y.2.2.2) : ∃ e : BareExponents n, coord e = y := by
  obtain ⟨hp,hp',hq,hq',hs,hu,hv⟩ := h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ := mul_pos hn' (sub_pos.mpr hs)
  refine ⟨⟨hn, order n y, 1/y.1, 1/y.2.1, y.2.2.1, y.2.2.2,
    by unfold order; linarith, by unfold order; linarith,
    (one_lt_div hp).mpr hp', (one_lt_div hq).mpr hq', hb, hg, by unfold order; linarith,
    by simpa using hu, by simpa using hv, ?_⟩, by simp [coord]⟩
  simp only [one_div_one_div, order]
  field_simp
  ring

/-- Encode the value only on admissible points. The default value outside
the domain is irrelevant to statements about extensions. -/
def logValue (n : ℕ) (y : Param) : ℝ := by
  classical
  exact if h : ∃ e : BareExponents n, coord e = y
    then Real.log (sharpSWConstant h.choose).toReal else 0

theorem logValue_coord (e : BareExponents n) :
    logValue n (coord e) = Real.log (sharpSWConstant e).toReal := by
  have h : ∃ d : BareExponents n, coord d = coord e := ⟨e,rfl⟩
  rw [logValue, dite_eq_left h, coord_injective n h.choose_spec]

theorem logValue_global (e : BareExponents n) :
    logValue n (coord e) = logSharp e.toGlobal := by
  rw [logValue_coord, BareBridge.sharpSWConstant_eq_global_sharp]
  rfl

private theorem along_iff {e d : BareExponents n} {s : ℝ} {v : Param} :
    Along e.toGlobal d.toGlobal v s ↔ coord d - coord e = s • v := Iff.rfl

/-! ## Uniform comparison of variational integrals -/

private def kernel (e : BareExponents n) (m w : Density n) (z : Space n × Space n) :=
  Real.exp (logKernel e.toGlobal m w z)

private def value (e : BareExponents n) (m w : Density n) :=
  e.toGlobal.pairing (inputs e.toGlobal m w)

private theorem int_kernel (e : BareExponents n) (m w : Density n) :
    Integrable (kernel e m w) (baseMeasure n) ∧
    (∫ z, kernel e m w z ∂baseMeasure n) = value e m w :=
  frozen_integral _ m w

private theorem value_le (e : BareExponents n) (m w : Density n) :
    value e m w ≤ sharpConst e.toGlobal :=
  (le_abs_self _).trans (abs_pairing_le_sharpConst_unit _ (inputs_unit _ _ _))

private theorem shift {e d : BareExponents n} {s : ℝ} {v : Param}
    (h : coord d - coord e = s • v) (m w : Density n) (z : Space n × Space n) :
    logKernel d.toGlobal m w z = logKernel e.toGlobal m w z + s * observable m w v z := by
  have ha : d.α - e.α = s * alphaDot n v := by
    rw [← order_coord, ← order_coord, sub_eq_iff_eq_add.mp h]
    simp only [order, alphaDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  simp only [coord, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  dsimp [logKernel, BareExponents.toGlobal]
  rw [sub_eq_iff_eq_add.mp h₁, sub_eq_iff_eq_add.mp h₂, sub_eq_iff_eq_add.mp h₃,
    sub_eq_iff_eq_add.mp h₄, sub_eq_iff_eq_add.mp ha]
  unfold observable
  ring

private def side (s : Bool) (r : ℝ) := if s then r else -r

private theorem side_mul {a r t : ℝ} (ha : |a| ≤ t * r) (z : ℝ) :
    ∃ s : Bool, a * z ≤ t * (side s r * z) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  rcases le_total 0 z with h|h
  · exact ⟨true, by simpa [side, mul_assoc] using mul_le_mul_of_nonneg_right hu h⟩
  · exact ⟨false, by simpa [side, mul_assoc] using mul_le_mul_of_nonpos_right hl h⟩

private theorem edge_mul {a r t : ℝ} (h : a ≥ 0) (ha : |a| ≤ t * r) (z : ℝ) :
    ∃ s : Bool, a * z ≤ t * ((if s then r else 0) * z) := by
  rcases le_total 0 z with hz|hz
  · exact ⟨true, by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hz⟩
  · exact ⟨false, by simpa using mul_nonpos_of_nonneg_of_nonpos h hz⟩

private def step (b r : ℝ) (s : Bool) :=
  if b = 0 then (if s then r else 0) else side s r

private theorem step_mul {a b r t : ℝ} (h : 0 ≤ a)
    (ha : |a - b| ≤ t * r) (z : ℝ) :
    ∃ s : Bool, (a-b) * z ≤ t * (step b r s * z) := by
  by_cases hb : b = 0
  · subst b
    simpa [step] using edge_mul h (by simpa using ha : |a| ≤ t*r) z
  · simpa [step, hb] using side_mul ha z

private def corner (e : BareExponents n) (r : ℝ) (i : (Bool × Bool × Bool × Bool)) : Param :=
  (side i.1 r, side i.2.1 r, step e.β r i.2.2.1, step e.γ r i.2.2.2)

private theorem corners (e : BareExponents n) :
    ∃ r > 0, ∃ D : (Bool × Bool × Bool × Bool) → BareExponents n, ∀ i, coord (D i) - coord e = corner e r i := by
  have hs (b : ℝ) (hb : 0 ≤ b) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ b + step b r i := by
    rcases hb.eq_or_lt with he|he
    · subst b
      filter_upwards [self_mem_nhdsWithin] with r hr i
      have hr' : 0 < r := hr
      cases i <;> simp [step, hr'.le]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
        with r hr hl i
      have hr' : 0 < r := hr
      have hl' : r < b := hl
      cases i <;> simp [step, he.ne', side] <;> linarith
  have hc (i : (Bool × Bool × Bool × Bool)) : Continuous (fun r => coord e + corner e r i) := by
    have h₁ (j : Bool) : Continuous (fun r => side j r) := by
      unfold side; split_ifs <;> fun_prop
    have h₂ (b : ℝ) (j : Bool) : Continuous (fun r => step b r j) := by
      unfold step; split_ifs <;> first | exact h₁ _ | fun_prop
    exact continuous_const.add ((h₁ _).prodMk ((h₁ _).prodMk ((h₂ _ _).prodMk (h₂ _ _))))
  have hm (i : (Bool × Bool × Bool × Bool)) : ∀ᶠ r in 𝓝[>] (0:ℝ), coord e + corner e r i ∈ ambient n := by
    have hz : corner e 0 i = 0 := by simp [corner, step, side, Prod.mk_zero_zero]
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (hc i).continuousAt.preimage_mem_nhds ((ambient_open _).mem_nhds
      (by rw [hz, add_zero]; exact coord_mem e))
  obtain ⟨r,hr,hb,hg,hm'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((hs _ e.hβ).and ((hs _ e.hγ).and (eventually_all.mpr hm)))).exists
  choose D hD using fun i => realize e.hn (hm' i) (hb i.2.2.1) (hg i.2.2.2)
  exact ⟨r,hr,D,fun i => by rw [hD, add_sub_cancel_left]⟩

private theorem corner_majorizes {e d : BareExponents n} {r t : ℝ} (ht : ‖coord d - coord e‖ ≤ t*r) (m w : Density n) (z : Space n × Space n) :
    ∃ i, observable m w (coord d - coord e) z ≤ t * observable m w (corner e r i) z := by
  simp only [coord, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff, Real.norm_eq_abs] at ht
  obtain ⟨hu,hv,hb,hg⟩ := ht
  let l := Real.log ‖z.1 - z.2‖
  obtain ⟨i,hi⟩ := side_mul hu (Real.log (m.val z.1) + n*l)
  obtain ⟨j,hj⟩ := side_mul hv (Real.log (w.val z.2) + n*l)
  obtain ⟨k,hk⟩ := step_mul d.hβ hb (l - Real.log ‖z.1‖)
  obtain ⟨a,ha⟩ := step_mul d.hγ hg (l - Real.log ‖z.2‖)
  refine ⟨(i,j,k,a),?_⟩
  dsimp [observable, coord, corner, alphaDot]
  dsimp [l] at hi hj hk ha
  linarith only [hi,hj,hk,ha]

private theorem majorant (e : BareExponents n) :
    ∃ r > 0, ∃ D : (Bool × Bool × Bool × Bool) → BareExponents n,
    ∀ (d : BareExponents n), ‖coord d - coord e‖ ≤ r →
    ∀ m w : Density n, ∀ z, kernel d m w z ≤
      kernel e m w z + (‖coord d - coord e‖ / r) * ∑ i, kernel (D i) m w z := by
  obtain ⟨r,hr,D,hD⟩ := corners e
  refine ⟨r,hr,D,?_⟩
  intro d hd m w z
  let t := ‖coord d - coord e‖ / r
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hr.le
  have ht' : t ≤ 1 := (div_le_one hr).mpr hd
  obtain ⟨i,hi⟩ := corner_majorizes (e := e) (d := d) (t := t)
    (div_mul_cancel₀ _ hr.ne').symm.le m w z
  have hn : logKernel d.toGlobal m w z ≤ (1-t) * logKernel e.toGlobal m w z +
      t * logKernel (D i).toGlobal m w z := by
    rw [shift (e := e) (s := 1) (v := coord d - coord e) (by simp) m w z,
        shift (e := e) (s := 1) (v := corner e r i) (d := D i) (by simp [hD]) m w z]
    linarith only [hi]
  have hs := convexOn_exp.2 (mem_univ (logKernel e.toGlobal m w z))
    (mem_univ (logKernel (D i).toGlobal m w z)) (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hs
  have hsum : kernel (D i) m w z ≤ ∑ j, kernel (D j) m w z :=
    Finset.single_le_sum (f := fun j => kernel (D j) m w z) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ i)
  refine ((Real.exp_le_exp.mpr hn).trans hs).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hsum ht))
  exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ ht)

private theorem compare_values (e : BareExponents n) :
    ∃ r > 0, ∃ C : ℝ, ∀ d : BareExponents n, ‖coord d - coord e‖ ≤ r →
      ∀ m w, value d m w ≤ value e m w + ‖coord d - coord e‖ * C := by
  obtain ⟨r,hr,D,hD⟩ := majorant e
  refine ⟨r,hr,(∑ i, sharpConst (D i).toGlobal) / r,?_⟩
  intro d hd m w
  have h (i) (_ : i ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool))) := (int_kernel (D i) m w).1
  have hi := integrable_finsetSum Finset.univ h
  have hl := integral_mono (int_kernel d m w).1
    ((int_kernel e m w).1.add (hi.const_mul (‖coord d - coord e‖ / r))) (hD d hd m w)
  simp only [Pi.add_apply] at hl
  rw [(int_kernel d m w).2, integral_add (int_kernel e m w).1 (hi.const_mul _),
    (int_kernel e m w).2, integral_const_mul, integral_finsetSum _ h] at hl
  rw [div_mul_eq_mul_div, mul_div_assoc] at hl
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (int_kernel (D i) m w).2.trans_le (value_le _ _ _)) hr.le) (norm_nonneg _)))

private theorem kernel_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)))
    {m w : Density n} {a b : ℕ → Density n} {z : Space n × Space n}
    (hm : Tendsto (fun i => Real.log ((a i).val z.1)) atTop (𝓝 (Real.log (m.val z.1))))
    (hw : Tendsto (fun i => Real.log ((b i).val z.2)) atTop (𝓝 (Real.log (w.val z.2)))) :
    Tendsto (fun i => kernel (d i) (a i) (b i) z) atTop (𝓝 (kernel e m w z)) := by
  have hc : Continuous (order n) := by unfold order; fun_prop
  have ha := (hc.tendsto _).comp hd
  simp only [Function.comp_def, order_coord] at ha
  exact (((((hd.fst_nhds.mul hm).add (hd.snd_nhds.fst_nhds.mul hw)).sub
    (hd.snd_nhds.snd_nhds.fst_nhds.mul_const _)).sub
    (hd.snd_nhds.snd_nhds.snd_nhds.mul_const _)).add
    ((ha.sub_const (n : ℝ)).mul_const _)).rexp

private theorem value_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) (m w : Density n) :
    Tendsto (fun i => value (d i) m w) atTop (𝓝 (value e m w)) := by
  obtain ⟨r,hr,D,hD⟩ := majorant e
  have hi := (int_kernel e m w).1.add (integrable_finsetSum Finset.univ
    (fun i (_ : i ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool))) => (int_kernel (D i) m w).1))
  have hl : Tendsto (fun i => ‖coord (d i) - coord e‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hd.sub_const (coord e)).norm
  simp_rw [← (int_kernel _ m w).2]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => (int_kernel (d i) m w).1.aestronglyMeasurable)
    ?_ hi (ae_of_all _ fun z => kernel_limit hd tendsto_const_nhds tendsto_const_nhds)
  filter_upwards [hl.eventually (gt_mem_nhds hr)] with i h
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (show 0 ≤ kernel (d i) m w z from (Real.exp_pos _).le)]
    exact (hD _ (le_of_lt h) m w z).trans (add_le_add le_rfl
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        ((div_le_one hr).mpr (le_of_lt h))))

/-- Joint continuity on the closed weight faces, with no order restriction. -/
theorem sharp_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    Tendsto (fun i => (sharpSWConstant (d i)).toReal) atTop (𝓝 (sharpSWConstant e).toReal) := by
  simp only [BareBridge.sharpSWConstant_eq_global_sharp]
  obtain ⟨m,w,hf⟩ := exists_frozen e.toGlobal
  have hl := value_limit hd m w
  rw [show value e m w = sharpConst e.toGlobal from hf] at hl
  obtain ⟨r,hr,C,hC⟩ := compare_values e
  have hδ : Tendsto (fun i => ‖coord (d i) - coord e‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hd.sub_const (coord e)).norm
  have hu := (hδ.mul_const C).const_add (sharpConst e.toGlobal)
  rw [zero_mul, add_zero] at hu
  refine hl.squeeze' hu (Eventually.of_forall fun i => value_le (d i) m w) ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with i h
  obtain ⟨a,b,hg⟩ := exists_frozen (d i).toGlobal
  exact (show sharpConst (d i).toGlobal = value (d i) a b from hg.symm).trans_le
    ((hC _ (le_of_lt h) a b).trans (add_le_add (value_le _ _ _) le_rfl))

private theorem sharp_global_limit {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) :
    Tendsto (fun i => sharpConst (d i).toGlobal) atTop (𝓝 (sharpConst e.toGlobal)) := by
  simpa only [BareBridge.sharpSWConstant_eq_global_sharp, sharpConst] using sharp_limit hd

/-- Joint continuity of the logarithm in all affine coordinates. -/
theorem logValue_continuous (n : ℕ) :
    ContinuousOn (logValue n) (range (@coord n)) := by
  classical
  rintro _ ⟨e,rfl⟩
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro y hy
  let d : ℕ → BareExponents n := fun i =>
    if h : y i ∈ range (@coord n) then h.choose else e
  have h : coord ∘ d =ᶠ[atTop] y := by
    filter_upwards [hy.eventually self_mem_nhdsWithin] with i hi
    dsimp [Function.comp_def, d]
    split
    · rename_i hx
      exact hx.choose_spec
    · contradiction
  have hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)) :=
    (hy.mono_right nhdsWithin_le_nhds).congr' h.symm
  rw [logValue_global]
  refine ((sharp_global_limit hd).log (sharpConst_pos _).ne').congr' ?_
  filter_upwards [h] with i hi
  change logSharp (d i).toGlobal = logValue n (y i)
  rw [← hi]
  exact (logValue_global _).symm

/-! ## Compactness with moving exponents, including the faces -/

private theorem positive_inputs {E : Exponents n} {f : Pair n} (hf : E.extremal f) :
    ∀ᵐ x, 0 < f.1 x ∧ 0 < f.2 x := by
  have hs := (Unconditional.extremal_to_solves_unconditional E hf).1.1
  filter_upwards [hs, hf.2.1] with x hx hn
  constructor
  · exact hn.1.lt_of_ne fun h => by
      simpa [← h, Real.zero_rpow (sub_pos.mpr (p_gt_one E)).ne'] using hx.1
  · exact hn.2.lt_of_ne fun h => by
      simpa [← h, Real.zero_rpow (sub_pos.mpr (r_gt_one E)).ne'] using hx.2

private theorem density_exists {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hp' : ∀ᵐ x, 0 < f x)
    (hu : (∫ x, |f x|^p) = 1) (hr : RadialAntitonePos f) :
    ∃ m : Density n, RadialAntitonePos m.val ∧ (∀ x, m.val x = |f x|^p) ∧ m.input p = f := by
  have hi : Integrable (fun x => |f x| ^ p) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine ⟨⟨_,hi,hp'.mono (fun x hx => Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _),hu⟩,
    ⟨fun x => Real.rpow_nonneg (abs_nonneg _) _,?_⟩,fun _ => rfl,?_⟩
  · intro x y hx hxy
    simp only [abs_of_nonneg (hr.1 _)]
    exact Real.rpow_le_rpow (hr.1 y) (hr.2 _ _ hx hxy) hp.le
  · funext x
    dsimp [Density.input]
    rw [abs_of_nonneg (hr.1 x), one_div, Real.rpow_rpow_inv (hr.1 x) hp.ne']

private theorem radial_input {m : Density n} (hm : RadialAntitonePos m.val)
    {p : ℝ} (hp : 0 < p) : RadialAntitonePos (m.input p) :=
  ⟨fun x => Real.rpow_nonneg (hm.1 x) _, fun x y hx hxy =>
    Real.rpow_le_rpow (hm.1 y) (hm.2 x y hx hxy) (one_div_pos.mpr hp).le⟩

private theorem power_input {m : Density n} (hm : RadialAntitonePos m.val)
    {p : ℝ} (hp : 0 < p) (x : Space n) : |m.input p x| ^ p = m.val x := by
  rw [abs_of_nonneg ((radial_input hm hp).1 x)]
  exact (show (m.val x ^ (1/p)) ^ p = m.val x by
    rw [one_div,Real.rpow_inv_rpow (hm.1 x) hp.ne'])

private def medianPair (m w : Density n) : Prop :=
  RadialAntitonePos m.val ∧ RadialAntitonePos w.val ∧
    (∫ x in Metric.closedBall (0 : Space n) 1, m.val x) = 1/2

private theorem median_attained (e : BareExponents n) :
    ∃ m w : Density n, medianPair m w ∧ value e m w = sharpConst e.toGlobal := by
  obtain ⟨f,hf,hv,h₁,h₂,hmed⟩ := exists_extremal e.toGlobal
  have hp := positive_inputs hf
  obtain ⟨m,hm,em,im⟩ := density_exists (p_pos _) hf.1.1 (hp.mono fun _ h => h.1) hf.1.2.2.1 h₁
  obtain ⟨w,hw,_,iw⟩ := density_exists (r_pos _) hf.1.2.1 (hp.mono fun _ h => h.2) hf.1.2.2.2 h₂
  refine ⟨m,w,⟨hm,hw,by simp_rw [em]; exact hmed⟩,?_⟩
  unfold value inputs
  rw [im,iw]
  exact hv

private theorem to_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {f : ℕ → X → ℝ} {F : X → ℝ} (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hF : MemLp F (ENNReal.ofReal p) μ)
    (h : Tendsto (fun i => ∫ x, |f i x - F x| ^ p ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun i => f (φ i) x) atTop (𝓝 (F x)) := by
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  apply TendstoInMeasure.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm hp' (fun i => (hf i).1) hF.1
  have ht := ENNReal.tendsto_ofReal (h.rpow_const (p := p⁻¹) (Or.inr (inv_pos.mpr hp).le))
  rw [Real.zero_rpow (inv_pos.mpr hp).ne', ENNReal.ofReal_zero] at ht
  exact ht.congr fun i => by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top ((hf i).sub hF)]
    simp only [Pi.sub_apply, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]

private theorem transfer {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)))
    {a b : ℕ → Density n} (hf : ∀ i, value (d i) (a i) (b i) = sharpConst (d i).toGlobal) :
    Tendsto (fun i => value e (a i) (b i)) atTop (𝓝 (sharpConst e.toGlobal)) := by
  obtain ⟨r,hr,C,hC⟩ := compare_values e
  have hδ : Tendsto (fun i => ‖coord (d i) - coord e‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hd.sub_const (coord e)).norm
  have hl := (sharp_global_limit hd).sub (hδ.mul_const C)
  rw [zero_mul, sub_zero] at hl
  refine hl.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall fun _ => value_le _ _ _)
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with i hi
  exact sub_le_iff_le_add.mpr ((hf i).symm.trans_le (hC _ (le_of_lt hi) _ _))

private theorem log_input_limit {p : ℝ} (hp : 0 < p)
    {a : ℕ → Density n} {m : Density n} (ha : ∀ i, RadialAntitonePos (a i).val)
    (hm : RadialAntitonePos m.val)
    (hl : ∀ᵐ x, Tendsto (fun i => (a i).input p x) atTop (𝓝 (m.input p x))) :
    ∀ᵐ x, Tendsto (fun i => Real.log ((a i).val x)) atTop (𝓝 (Real.log (m.val x))) := by
  filter_upwards [hl,m.pos] with x hx hpos
  have ht := hx.abs.rpow_const (p := p) (Or.inr hp.le)
  simp only [power_input (ha _) hp, power_input hm hp] at ht
  exact ht.log hpos.ne'

private theorem compact_densities {e : BareExponents n} {d : ℕ → BareExponents n}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)))
    {a b : ℕ → Density n} (hr : ∀ i, medianPair (a i) (b i))
    (hf : ∀ i, value (d i) (a i) (b i) = sharpConst (d i).toGlobal) :
    ∃ (φ : ℕ → ℕ) (m w : Density n), StrictMono φ ∧ medianPair m w ∧
      value e m w = sharpConst e.toGlobal ∧
      (∀ᵐ x, Tendsto (fun i => Real.log ((a (φ i)).val x)) atTop (𝓝 (Real.log (m.val x)))) ∧
      (∀ᵐ y, Tendsto (fun i => Real.log ((b (φ i)).val y)) atTop (𝓝 (Real.log (w.val y)))) := by
  let E := e.toGlobal
  let u := fun i => inputs E (a i) (b i)
  have hu : ∀ i, E.unitPair (u i) := fun _ => inputs_unit _ _ _
  have hp := p_pos E
  have hq := r_pos E
  have hmed (i) : (∫ x in Metric.closedBall (0 : Space n) 1, |(u i).1 x|^E.p) = 1/2 := by
    simp only [u, inputs, power_input (hr i).1 hp]
    exact (hr i).2.2
  obtain ⟨φ,F,hφ,hF,hv,h₁,h₂,h₀,hl,hl'⟩ := radial_maximizing_seq_compact E hu
    (fun i => radial_input (hr i).1 hp) (fun i => radial_input (hr i).2.1 hq)
    hmed (transfer hd hf)
  have hpos := positive_inputs hF
  obtain ⟨m,hm,em,im⟩ := density_exists hp hF.1.1 (hpos.mono fun _ h => h.1) hF.1.2.2.1 h₁
  obtain ⟨w,hw,_,iw⟩ := density_exists hq hF.1.2.1 (hpos.mono fun _ h => h.2) hF.1.2.2.2 h₂
  obtain ⟨ψ,hψ,hx⟩ := to_ae hp (fun i => (hu (φ i)).1) hF.1.1 hl
  obtain ⟨χ,hχ,hy⟩ := to_ae hq (fun i => (hu (φ (ψ i))).2.1) hF.1.2.1 (hl'.comp hψ.tendsto_atTop)
  let ρ := φ ∘ ψ ∘ χ
  refine ⟨ρ,m,w,hφ.comp (hψ.comp hχ),⟨hm,hw,by simp_rw [em]; exact h₀⟩,?_,?_,?_⟩
  · change E.pairing (m.input E.p, w.input E.r) = _
    rw [im,iw]
    exact hv
  · refine log_input_limit (a := a ∘ ρ) hp (fun i => (hr _).1) hm ?_
    rw [im]
    exact hx.mono fun _ h => h.comp hχ.tendsto_atTop
  · refine log_input_limit (a := b ∘ ρ) hq (fun i => (hr _).2.1) hw ?_
    rw [iw]
    exact hy

/-! ## A uniform, strictly positive second difference

We compare both endpoints with the *same* maximizing pair at the midpoint.
After centering by the secant slope, the sum of the two exponential likelihoods
dominates a square. This avoids passing to the limit in unbounded log moments.
-/

private theorem exp_square (x : ℝ) :
    x^2 ≤ 4 * (Real.exp x + Real.exp (-x) - 2) := by
  have h (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ 4 * (Real.exp y + Real.exp (-y) - 2) := by
    have ha := Real.add_one_le_exp (y/2)
    have hb := Real.exp_le_one_iff.mpr (show -(y/2) ≤ 0 by linarith)
    have he : (Real.exp (y/2) - Real.exp (-(y/2)))^2 = Real.exp y + Real.exp (-y) - 2 := by
      rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add,
        mul_assoc (2:ℝ), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show y/2+y/2=y by ring, show -(y/2) + -(y/2) = -y by ring]
      ring
    rw [← he]
    nlinarith [sq_le_sq₀ (show 0 ≤ y / 2 by linarith)
      (show 0 ≤ Real.exp (y/2) - Real.exp (-(y/2)) by linarith) |>.mpr (by linarith)]
  rcases le_total 0 x with hx|hx
  · exact h x hx
  · simpa only [neg_sq, neg_neg, add_comm (Real.exp (-x))] using h (-x) (neg_nonneg.mpr hx)

private def gap (e p q : BareExponents n) : ℝ :=
  (logSharp p.toGlobal + logSharp q.toGlobal) / 2 - logSharp e.toGlobal

private def sec (p q : BareExponents n) (s : ℝ) : ℝ :=
  (logSharp p.toGlobal - logSharp q.toGlobal) / (2*s)

private def prob (e : BareExponents n) (m w : Density n) (z : Space n × Space n) :=
  kernel e m w z / sharpConst e.toGlobal

private theorem prob_integral (e : BareExponents n) (m w : Density n) :
    Integrable (prob e m w) (baseMeasure n) ∧
    (∫ z, prob e m w z ∂baseMeasure n) = value e m w / sharpConst e.toGlobal ∧
    (∫ z, prob e m w z ∂baseMeasure n) ≤ 1 := by
  refine ⟨(int_kernel e m w).1.div_const _,?_⟩
  unfold prob
  rw [integral_div, (int_kernel e m w).2]
  exact ⟨rfl,(div_le_one (sharpConst_pos _)).mpr (value_le _ _ _)⟩

private theorem prob_exp (e : BareExponents n) (m w : Density n) (z : Space n × Space n) :
    prob e m w z = Real.exp (logKernel e.toGlobal m w z - logSharp e.toGlobal) := by
  rw [Real.exp_sub,logSharp,Real.exp_log (sharpConst_pos _)]
  rfl

private def cost (e p q : BareExponents n) (m w : Density n) (s : ℝ) (z : Space n × Space n) :=
  (4 / s^2) * ((prob p m w z + prob q m w z) - (2 * Real.exp (-gap e p q)) * prob e m w z)

private theorem cost_bound {e p q : BareExponents n} {v : Param} {s : ℝ} (hs : 0 < s)
    (hp : coord p - coord e = s • v) (hq : coord q - coord e = (-s) • v)
    (m w : Density n) (z : Space n × Space n) :
    (Real.exp (-gap e p q) * prob e m w z) * (observable m w v z - sec p q s)^2 ≤
      cost e p q m w s z := by
  let y := observable m w v z - sec p q s
  let c := Real.exp (-gap e p q) * prob e m w z
  have hc : 0 < c := mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (sharpConst_pos _))
  have hb : s * sec p q s = (logSharp p.toGlobal - logSharp q.toGlobal) / 2 := by
    unfold sec
    field_simp
  have h₁ : prob p m w z = c * Real.exp (s*y) := by
    unfold c y
    rw [prob_exp, prob_exp, ← Real.exp_add, ← Real.exp_add, shift hp, mul_sub, hb]
    congr 1
    unfold gap
    ring
  have h₂ : prob q m w z = c * Real.exp (-(s*y)) := by
    unfold c y
    rw [prob_exp, prob_exp, ← Real.exp_add, ← Real.exp_add, shift hq, mul_sub, hb]
    congr 1
    unfold gap
    ring
  change c * y^2 ≤ _
  unfold cost
  rw [h₁,h₂, mul_assoc (2:ℝ), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs)]
  change c * y^2 * s^2 ≤ 4 * (c * _ + c * _ - 2 * c)
  linarith only [mul_le_mul_of_nonneg_left (exp_square (s*y)) hc.le]

private theorem cost_integral {e p q : BareExponents n} {m w : Density n} {s : ℝ}
    (hf : value e m w = sharpConst e.toGlobal) :
    Integrable (cost e p q m w s) (baseMeasure n) ∧
    (∫ z, cost e p q m w s z ∂baseMeasure n) ≤ 8 * (gap e p q / s^2) := by
  obtain ⟨he,he',_⟩ := prob_integral e m w
  obtain ⟨hp,_,hp'⟩ := prob_integral p m w
  obtain ⟨hq,_,hq'⟩ := prob_integral q m w
  rw [hf,div_self (sharpConst_pos _).ne'] at he'
  refine ⟨((hp.add hq).sub (he.const_mul _)).const_mul _,?_⟩
  unfold cost
  rw [integral_const_mul, integral_sub (f := fun z => prob p m w z + prob q m w z) (hp.add hq) (he.const_mul _),
    integral_add hp hq, integral_const_mul, he', show 8 * (gap e p q / s^2) =
      (4 / s^2) * (2 * gap e p q) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp',hq',Real.add_one_le_exp (-gap e p q)])
    (by positivity)

private theorem cost_to_zero {d p q : ℕ → BareExponents n} {a b : ℕ → Density n}
    {v : ℕ → Param} {s r : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (hp : ∀ i, coord (p i) - coord (d i) = s i • v i)
    (hq : ∀ i, coord (q i) - coord (d i) = (-s i) • v i)
    (hf : ∀ i, value (d i) (a i) (b i) = sharpConst (d i).toGlobal)
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ i, gap (d i) (p i) (q i) < r i * (s i)^2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂baseMeasure n,
      Tendsto (fun i => cost (d (φ i)) (p (φ i)) (q (φ i)) (a (φ i)) (b (φ i))
        (s (φ i)) z) atTop (𝓝 0) := by
  let f := fun i => cost (d i) (p i) (q i) (a i) (b i) (s i)
  have hi (i) := cost_integral (p := p i) (q := q i) (s := s i) (hf i)
  have hn (i) (z) : 0 ≤ f i z :=
    le_trans (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Real.exp_pos _).le (sharpConst_pos _).le)) (sq_nonneg _))
      (cost_bound (hs i) (hp i) (hq i) (a i) (b i) z)
  have ht : Tendsto (fun i => ∫ z, f i z ∂baseMeasure n) atTop (𝓝 0) := by
    have hu := hr.const_mul 8
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => integral_nonneg (hn i)) (fun i => (hi i).2.trans
        (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (sq_pos_of_pos (hs i))).mpr (h i)).le (by norm_num)))
  have hf' (i) : MemLp (f i) (ENNReal.ofReal 1) (baseMeasure n) := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact (hi i).1
  refine to_ae (F := fun _ => 0) one_pos hf' (by simp [memLp_one_iff_integrable]) ?_
  simpa only [sub_zero, abs_of_nonneg (hn _ _), Real.rpow_one] using ht

private theorem sq_control {w x c g : ℕ → ℝ} {l y : ℝ}
    (hw : Tendsto w atTop (𝓝 l)) (hl : 0 < l) (hx : Tendsto x atTop (𝓝 y))
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ i, w i * (x i - c i)^2 ≤ g i) :
    Tendsto c atTop (𝓝 y) := by
  have ht := hg.div hw hl.ne'
  rw [zero_div] at ht
  have hsq : Tendsto (fun i => (x i - c i)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun i => sq_nonneg _) ?_
    filter_upwards [hw.eventually (lt_mem_nhds hl)] with i hi
    exact (le_div_iff₀ hi).mpr ((mul_comm _ _).trans_le (h i))
  have hs : Tendsto (fun i => x i - c i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Function.comp_def] using hsq.sqrt
  simpa only [sub_zero,sub_sub_cancel] using hx.sub hs

private theorem slope_limit {e : BareExponents n} {m w : Density n} {v : Param}
    {d p q : ℕ → BareExponents n} {a b : ℕ → Density n} {u : ℕ → Param} {s : ℕ → ℝ}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e)))
    (hu : Tendsto u atTop (𝓝 v))
    (hs : ∀ i, 0 < s i)
    (hp : ∀ i, coord (p i) - coord (d i) = s i • u i)
    (hq : ∀ i, coord (q i) - coord (d i) = (-s i) • u i)
    (hg : Tendsto (fun i => gap (d i) (p i) (q i)) atTop (𝓝 0))
    (ha : ∀ᵐ x, Tendsto (fun i => Real.log ((a i).val x)) atTop (𝓝 (Real.log (m.val x))))
    (hb : ∀ᵐ y, Tendsto (fun i => Real.log ((b i).val y)) atTop (𝓝 (Real.log (w.val y))))
    (hc : ∀ᵐ z ∂baseMeasure n, Tendsto (fun i => cost (d i) (p i) (q i) (a i) (b i)
      (s i) z) atTop (𝓝 0)) :
    ∀ᵐ z ∂joint e.toGlobal m w, Tendsto (fun i => sec (p i) (q i) (s i)) atTop
      (𝓝 (observable m w v z)) := by
  apply Eventually.filter_mono (show ae (joint e.toGlobal m w) ≤ ae (baseMeasure n) from
    (withDensity_absolutelyContinuous _ _).ae_le)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae hb,
    hc] with z h₁ h₂ hz
  have hk := kernel_limit (z := z) (a := a) (b := b) (m := m) (w := w) hd h₁ h₂
  have ht := hg.neg.rexp.mul (hk.div (sharp_global_limit hd) (sharpConst_pos _).ne')
  have ho : Tendsto (fun i => observable (a i) (b i) (u i) z) atTop (𝓝 (observable m w v z)) := by
    have hl : Continuous (alphaDot n) := by unfold alphaDot; fun_prop
    exact (((((hu.fst_nhds.mul h₁).add (hu.snd_nhds.fst_nhds.mul h₂)).sub
      (hu.snd_nhds.snd_nhds.fst_nhds.mul_const _)).sub
      (hu.snd_nhds.snd_nhds.snd_nhds.mul_const _)).add (((hl.tendsto _).comp hu).mul_const _))
  exact sq_control ht (mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (sharpConst_pos _)))
    ho hz (fun i => cost_bound (hs i) (hp i) (hq i) _ _ z)

private theorem no_flat_sequence {e : BareExponents n}
    {d p q : ℕ → BareExponents n} {u : ℕ → Param} {s r : ℕ → ℝ}
    (hd : Tendsto (coord ∘ d) atTop (𝓝 (coord e))) (hu : ∀ i, ‖u i‖ = 1)
    (hs : ∀ i, 0 < s i) (hs' : Tendsto s atTop (𝓝 0))
    (hp : ∀ i, coord (p i) - coord (d i) = s i • u i)
    (hq : ∀ i, coord (q i) - coord (d i) = (-s i) • u i)
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ i, gap (d i) (p i) (q i) < r i * (s i)^2) :
    False := by
  choose a b hm hf using fun i => median_attained (d i)
  obtain ⟨v,hv,φ,hφ,hv'⟩ := (isCompact_sphere (0 : Param) 1).tendsto_subseq
    (x := u) (fun i => by simp [hu])
  have hv₀ : v ≠ 0 := by
    intro hh
    simp [hh] at hv
  have hd' : Tendsto (coord ∘ (d ∘ φ)) atTop (𝓝 (coord e)) := hd.comp hφ.tendsto_atTop
  have hp' : Tendsto (coord ∘ (p ∘ φ)) atTop (𝓝 (coord e)) := by
    have ht := ((hs'.comp hφ.tendsto_atTop).smul hv').add hd'
    rw [zero_smul,zero_add] at ht
    exact ht.congr fun i => (sub_eq_iff_eq_add.mp (hp _)).symm
  have hq' : Tendsto (coord ∘ (q ∘ φ)) atTop (𝓝 (coord e)) := by
    have ht := ((hs'.comp hφ.tendsto_atTop).neg.smul hv').add hd'
    rw [neg_zero,zero_smul,zero_add] at ht
    exact ht.congr fun i => (sub_eq_iff_eq_add.mp (hq _)).symm
  have hl {D : ℕ → BareExponents n} (hD : Tendsto (coord ∘ D) atTop (𝓝 (coord e))) :
      Tendsto (fun i => logSharp (D i).toGlobal) atTop (𝓝 (logSharp e.toGlobal)) :=
    (sharp_global_limit hD).log (sharpConst_pos _).ne'
  have hg := (((hl hp').add (hl hq')).div_const 2).sub (hl hd')
  rw [show (logSharp e.toGlobal + logSharp e.toGlobal)/2 - logSharp e.toGlobal = 0 by ring] at hg
  obtain ⟨ψ,m,w,hψ,_,hopt,ha,hb⟩ := compact_densities (a := a ∘ φ) (b := b ∘ φ)
    hd' (fun i => hm _) (fun i => hf _)
  let ρ := φ ∘ ψ
  have ht := (hφ.comp hψ).tendsto_atTop
  obtain ⟨χ,hχ,hc⟩ := cost_to_zero (d := d ∘ ρ) (p := p ∘ ρ) (q := q ∘ ρ) (v := u ∘ ρ)
    (s := s ∘ ρ) (a := a ∘ ρ) (b := b ∘ ρ) (fun i => hs _) (fun i => hp _) (fun i => hq _)
    (fun i => hf _) (hr.comp ht) (fun i => h _)
  let τ := ρ ∘ χ
  have ht' := hψ.tendsto_atTop.comp hχ.tendsto_atTop
  have ht'' := ht.comp hχ.tendsto_atTop
  have lim := slope_limit (e := e) (m := m) (w := w) (d := d ∘ τ) (p := p ∘ τ)
    (q := q ∘ τ) (a := a ∘ τ) (b := b ∘ τ) (s := s ∘ τ) (u := u ∘ τ)
    (hd.comp ht'') (hv'.comp ht') (fun i => hs _) (fun i => hp _) (fun i => hq _)
    (hg.comp ht') (ha.mono fun _ ha' => ha'.comp hχ.tendsto_atTop)
    (hb.mono fun _ hb' => hb'.comp hχ.tendsto_atTop) hc
  let := joint_prob (e := e.toGlobal) (m := m) (w := w) hopt
  obtain ⟨z,hz⟩ := lim.exists
  exact observable_nonconstant e.toGlobal m w hv₀ (observable m w v z)
    (lim.mono fun _ hx => tendsto_nhds_unique hx hz)

/-- Local uniform quadratic convexity. The same positive modulus works for
all admissible midpoints and all directions nearby, even as both weights vanish.
No differentiability, gap, uniqueness or order bound is imposed. -/
theorem bare_theorem_6_uniform_curvature (e : BareExponents n) :
    ∃ δ > 0, ∃ κ > 0, ∀ d p q : BareExponents n, ‖coord d - coord e‖ < δ →
      ∀ v : Param, ‖v‖ = 1 → ∀ s : ℝ, 0 < s → s < δ →
      coord p - coord d = s • v → coord q - coord d = (-s) • v →
      Real.log (sharpSWConstant d).toReal + κ * s^2 ≤
        (Real.log (sharpSWConstant p).toReal + Real.log (sharpSWConstant q).toReal)/2 := by
  simp only [BareBridge.sharpSWConstant_eq_global_sharp]
  by_contra! h
  let r : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
  have hpos (i) : 0 < r i := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose d p q hd u hu s hs hs' hp hq hgap using fun i => h (r i) (hpos i) (r i) (hpos i)
  have ht : Tendsto (coord ∘ d) atTop (𝓝 (coord e)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => norm_nonneg _) (fun i => (hd i).le)
  have ht' : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => (hs i).le) (fun i => (hs' i).le)
  exact no_flat_sequence (p := p) (q := q) ht hu hs ht' hp hq hr fun i =>
    sub_lt_iff_lt_add'.mpr (hgap i)

/-! ## Fréchet Hessian of local extensions

For an arbitrary unit direction u, use the three inward rays b, b+u and b-u.
Their second variations cancel all entries of the Hessian involving b. This
argument is also valid at the corner β=γ=0, without any two-sided admissible
motion in direction u.
-/

private def ray (x v : Param) (t : ℝ) := x + t • v

private theorem ray_hasDeriv (x v : Param) (t : ℝ) : HasDerivAt (ray x v) v t := by
  simpa only [one_smul, ray] using! (((hasDerivAt_id' t).smul_const v).const_add x)

private theorem ray_lim (x v : Param) : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by
  simpa only [show ray x v 0 = x by simp [ray]] using (ray_hasDeriv x v 0).continuousAt.tendsto

private theorem ray_in (e : BareExponents n) {v : Param}
    (hb : 0 ≤ v.2.2.1) (hg : 0 ≤ v.2.2.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d : BareExponents n, coord d = ray (coord e) v t := by
  have h := (ray_lim (coord e) v).eventually ((ambient_open _).eventually_mem (coord_mem e))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp
  have hp' : 0 ≤ t := (show 0 < t from hp).le
  exact realize e.hn ht (add_nonneg e.hβ (mul_nonneg hp' hb))
    (add_nonneg e.hγ (mul_nonneg hp' hg))

private def inward : Param := (0,0,1,1)

private theorem inward_gap (e : BareExponents n) :
    ∃ κ > 0, ∀ u : Param, ‖u‖ = 1 →
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      2 * logValue n (ray (coord e) inward t) + 2 * κ * t^2 ≤
        logValue n (ray (coord e) (inward + u) t) + logValue n (ray (coord e) (inward - u) t) := by
  obtain ⟨δ,hδ,κ,hκ,h⟩ := bare_theorem_6_uniform_curvature e
  refine ⟨κ,hκ,?_⟩
  intro u hu
  have hn : ‖u‖ ≤ 1 := hu.le
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hn
  obtain ⟨_,_,⟨hb,hb'⟩,hg,hg'⟩ := hn
  have hm := ray_in e (v := inward) zero_le_one zero_le_one
  have hp := ray_in e (v := inward + u) (by change 0 ≤ 1 + u.2.2.1; linarith)
    (by change 0 ≤ 1 + u.2.2.2; linarith)
  have hq := ray_in e (v := inward - u) (sub_nonneg.mpr hb') (sub_nonneg.mpr hg')
  have ht := (ray_lim (coord e) inward).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hm,hp,hq,ht.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ), self_mem_nhdsWithin]
    with t ⟨d,hd⟩ ⟨p,hp'⟩ ⟨q,hq'⟩ hx ht' ht₀
  rw [← hd, ← hp', ← hq',logValue_coord,logValue_coord,logValue_coord]
  have he : ‖coord d - coord e‖ < δ := by rw [hd,← dist_eq_norm]; exact hx
  have hh := h d p q he u hu t ht₀ ht'
    (by rw [hp',hd]; unfold ray; rw [smul_add]; abel)
    (by rw [hq',hd]; unfold ray; rw [smul_sub,neg_smul]; abel)
  linarith only [hh]

private theorem ray_first {x : Param} {F : Param → ℝ} (hf : ContDiffAt ℝ 2 F x) (v : Param) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (F ∘ ray x v) (fderiv ℝ F (ray x v t) v) t := by
  filter_upwards [(ray_lim x v).eventually (hf.eventually (by decide))] with t ht
  exact (ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (ray_hasDeriv x v t)

private theorem ray_second {x : Param} {F : Param → ℝ} (hf : ContDiffAt ℝ 2 F x) (v : Param) :
    HasDerivAt (fun t => fderiv ℝ F (ray x v t) v)
      (fderiv ℝ (fderiv ℝ F) x v v) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hf.fderiv_right (by decide)
  have hh := hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_hasDeriv x v 0)
    (by simp [ray])
  simpa only [Function.comp_def,map_zero,add_zero] using hh.clm_apply (hasDerivAt_const (0:ℝ) v)

/-- Every local C² extension has a positive definite ambient Fréchet
Hessian, including at the corner. No regularity of the optimizing field
or continuation to negative weights is assumed in the comparison. -/
theorem hessian_of_extension (e : BareExponents n) (F : Param → ℝ)
    (hF : ContDiffAt ℝ 2 F (coord e))
    (he : F =ᶠ[𝓝[range (@coord n)] (coord e)] logValue n) :
    ∀ v : Param, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) (coord e) v v := by
  obtain ⟨κ,hκ,h⟩ := inward_gap e
  let x := coord e
  let H := fderiv ℝ (fderiv ℝ F) x
  have hu (u : Param) (hun : ‖u‖ = 1) : 0 < H u u := by
    by_contra! hneg
    let b := inward
    let f := fun t => F (ray x (b + u) t) + F (ray x (b - u) t) -
      2 * F (ray x b t) - κ * (t*t)
    let g := fun t => fderiv ℝ F (ray x (b+u) t) (b+u) +
      fderiv ℝ F (ray x (b-u) t) (b-u) - 2 * fderiv ℝ F (ray x b t) b - κ * (t+t)
    have hg : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t := by
      filter_upwards [ray_first hF (b+u),ray_first hF (b-u),ray_first hF b]
        with t h₁ h₂ h₃
      have ht := hasDerivAt_id' t
      simpa only [one_mul,mul_one,Function.comp_def] using!
        (((h₁.add h₂).sub (h₃.const_mul 2)).sub ((ht.mul ht).const_mul κ))
    have hf := hg.self_of_nhds
    have hz : deriv f 0 = 0 := by
      rw [hf.deriv]
      simp only [g,ray,zero_smul,add_zero,map_sub,map_add,mul_zero]
      ring
    have hn : deriv (deriv f) 0 < 0 := by
      have ht := hasDerivAt_id' (0:ℝ)
      have hd := (((ray_second hF (b+u)).add (ray_second hF (b-u))).sub
        ((ray_second hF b).const_mul 2)).sub ((ht.add ht).const_mul κ)
      have hde : deriv f =ᶠ[𝓝 (0:ℝ)] g := hg.mono fun _ hh => hh.deriv
      rw [hde.deriv_eq, show deriv g 0 = _ from hd.deriv]
      simp only [map_add,map_sub,add_apply,sub_apply]
      dsimp [H,x] at hneg
      linarith only [hneg,hκ]
    have hmax : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0 :=
      (isLocalMax_of_deriv_deriv_neg hn hz hf.continuousAt).filter_mono nhdsWithin_le_nhds
    have hn' : ‖u‖ ≤ 1 := hun.le
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le] at hn'
    obtain ⟨_,_,⟨h₁,h₂⟩,h₃,h₄⟩ := hn'
    have heq (a : Param) (hb : 0 ≤ a.2.2.1) (hg : 0 ≤ a.2.2.2) :
        ∀ᶠ t in 𝓝[>] (0:ℝ), F (ray x a t) = logValue n (ray x a t) := by
      have ha : Tendsto (ray x a) (𝓝[>] 0) (𝓝[range (@coord n)] (coord e)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(ray_lim x a).mono_left nhdsWithin_le_nhds, ray_in e hb hg⟩
      exact ha.eventually he
    have h₀ := heq b zero_le_one zero_le_one
    have hp := heq (b+u) (by change 0 ≤ 1 + u.2.2.1; linarith)
      (by change 0 ≤ 1 + u.2.2.2; linarith)
    have hq := heq (b-u) (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₄)
    obtain ⟨t,ht,hm,hi,hb,hp',hq'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
      self_mem_nhdsWithin).and (hmax.and ((h u hun).and (h₀.and (hp.and hq))))).exists
    have h0 : f 0 = 0 := by simp [f,ray]; ring
    rw [h0] at hm
    unfold f at hm
    rw [hb,hp',hq'] at hm
    dsimp [b,x] at hm
    linarith only [hm,hi,mul_pos hκ (sq_pos_of_pos ht)]
  intro v hv
  have hn := norm_pos_iff.mpr hv
  have hh := hu (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
    inv_mul_cancel₀ hn.ne'])
  simp only [map_smul,smul_apply,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (inv_pos.mpr hn).le) (inv_pos.mpr hn).le

/-! ## Uniqueness and the frozen variational integral

At a fixed parameter all maximizing radial inputs give the same value at
other parameters with the same weight faces. Indeed, changing the exponent
on a density transports a unit dilation to the corresponding unit dilation.
-/

private theorem extremal_of_value {e : BareExponents n} {m w : Density n}
    (h : value e m w = sharpConst e.toGlobal) :
    e.toGlobal.extremal (inputs e.toGlobal m w) := by
  refine ⟨inputs_unit _ _ _,?_,?_⟩
  · filter_upwards [m.pos,w.pos] with x hx hy
    exact ⟨Real.rpow_nonneg hx.le _, Real.rpow_nonneg hy.le _⟩
  · intro f hf
    exact (abs_pairing_le_sharpConst_unit _ hf).trans (h.symm.le.trans (le_abs_self _))

private theorem same_orbit {e : BareExponents n}
    {a b : Pair n} (ha : e.toGlobal.extremal a) (hb : e.toGlobal.extremal b) :
    e.toGlobal.orbit ((n : ℝ)/e.p) ((n : ℝ)/e.q) a b := by
  rcases le_total e.α 2 with ho|ho
  case inr => exact HighOrderGlobal.extremal_unique e.toGlobal ho ha hb
  by_cases hw : 0 < e.β + e.γ
  · obtain ⟨_,_,_,_,_,_,_,h⟩ :=
      Unconditional.unconditional_weighted_physical_uniqueness e.toGlobal ho hw
    exact BareBridge.orbit_trans _ (BareBridge.orbit_symm _ (h a ha)) (h b hb)
  · obtain ⟨_,_,_,_,_,_,h⟩ := BareBridge.unconditional_unweighted_physical_uniqueness
      e.toGlobal ho (show e.β = 0 by linarith [e.hβ,e.hγ])
      (show e.γ = 0 by linarith [e.hβ,e.hγ])
    exact BareBridge.orbit_trans _ (BareBridge.orbit_symm _ (h a ha)) (h b hb)

private theorem change_power {m a : Density n} (hm : RadialAntitonePos m.val)
    (ha : RadialAntitonePos a.val) {p : ℝ} (hp : 0 < p) (q : ℝ)
    {ρ : ℝ} (hr : 0 < ρ) {x y : Space n}
    (h : a.input p x = ρ^((n:ℝ)/p) * m.input p y) :
    a.input q x = ρ^((n:ℝ)/q) * m.input q y := by
  have he : a.val x = ρ^(n:ℝ) * m.val y := by
    rw [← power_input ha hp x,h,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _),
      Real.mul_rpow (Real.rpow_pos_of_pos hr _).le (abs_nonneg _),
      ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hp.ne', power_input hm hp]
  unfold Density.input
  rw [he,Real.mul_rpow (Real.rpow_pos_of_pos hr _).le (hm.1 _),← Real.rpow_mul hr.le,
    mul_one_div]

private theorem pairing_shift (E : Exponents n) (y : Space n)
    (hy : 0 < E.β + E.γ → y = 0) (f : Pair n) :
    E.pairing (fun x => f.1 (x-y), fun x => f.2 (x-y)) = E.pairing f := by
  by_cases hw : 0 < E.β + E.γ
  · simp [hy hw]
  have hb : E.β = 0 := by linarith [E.admissible.left,E.admissible.right]
  have hg : E.γ = 0 := by linarith [E.admissible.left,E.admissible.right]
  have h (x : Space n) :
      E.potential E.β E.γ (fun z => f.2 (z-y)) x = E.potential E.β E.γ f.2 (x-y) := by
    simp only [Exponents.potential,hb,hg,neg_zero,Real.rpow_zero,one_mul,mul_one]
    rw [← integral_sub_right_eq_self (fun z => OddReflection.riesz ((n:ℝ)-E.α) (x-y) z * f.2 z) y]
    simp only [OddReflection.riesz, sub_sub_sub_cancel_right]
  unfold Exponents.pairing
  simp_rw [h]
  exact integral_sub_right_eq_self (μ := volume)
    (fun x => f.1 x * E.potential E.β E.γ f.2 x) y

private theorem same_value {e : BareExponents n}
    {a b m w : Density n} (hr : medianPair a b) (hm : medianPair m w)
    (ha : value e a b = sharpConst e.toGlobal)
    (hf : value e m w = sharpConst e.toGlobal)
    (d : BareExponents n) (hw : 0 < d.β + d.γ → 0 < e.β + e.γ) :
    value d a b = value d m w := by
  obtain ⟨ρ,hρ,y,hy,h₁,h₂⟩ := same_orbit (e := e) (extremal_of_value hf) (extremal_of_value ha)
  have hp := h₁.mono fun _ h => change_power hm.1 hr.1 e.p_pos d.p hρ h
  have hq := h₂.mono fun _ h => change_power hm.2.1 hr.2.1 e.q_pos d.q hρ h
  let E := d.toGlobal
  let f := inputs E m w
  let g := dilatePair E ρ f
  refine Eq.trans ?_ ((pairing_shift E y (fun h => hy (hw h)) g).trans (pairing_dilate E hρ f))
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  change a.input d.p x * E.potential E.β E.γ (b.input d.q) x =
    g.1 (x-y) * E.potential E.β E.γ (fun z => g.2 (z-y)) x
  rw [hx]
  refine congrArg (_ * ·) (congrArg (_ * ·) (integral_congr_ae ?_))
  filter_upwards [hq] with z hz
  rw [hz]
  rfl

private theorem l1_of_logs {a : ℕ → Density n} {m : Density n}
    (ha : ∀ i, RadialAntitonePos (a i).val) (hm : RadialAntitonePos m.val)
    (h : ∀ᵐ x, Tendsto (fun i => Real.log ((a i).val x)) atTop (𝓝 (Real.log (m.val x)))) :
    Tendsto (fun i => ∫ x, |(a i).val x - m.val x|) atTop (𝓝 0) := by
  let f := fun (i : ℕ) (x : Space n) => |(a i).val x - m.val x| - ((a i).val x - m.val x)
  have hl : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 0) := by
    filter_upwards [h,m.pos,ae_all_iff.mpr (fun i => (a i).pos)] with x hx hp hi
    have ht := hx.rexp
    simp only [Real.exp_log hp,Real.exp_log (hi _)] at ht
    have hs := ht.sub_const (m.val x)
    simpa only [sub_self,abs_zero] using! hs.abs.sub hs
  have hi (i) : Integrable (f i) :=
    (((a i).int.sub m.int).abs).sub ((a i).int.sub m.int)
  have hb (i) : ∀ᵐ x, ‖f i x‖ ≤ 2 * m.val x := by
    refine ae_of_all _ fun x => ?_
    simp only [f, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
    rcases le_total ((a i).val x) (m.val x) with h'|h'
    · rw [abs_of_nonpos (sub_nonpos.mpr h')]
      linarith [(ha i).1 x]
    · rw [abs_of_nonneg (sub_nonneg.mpr h')]
      linarith [hm.1 x]
  have ht := tendsto_integral_of_dominated_convergence (fun x => 2 * m.val x)
    (fun i => (hi i).aestronglyMeasurable) (m.int.const_mul 2) hb hl
  rw [integral_zero] at ht
  refine ht.congr fun i => ?_
  unfold f
  rw [integral_sub (f := fun x => |(a i).val x - m.val x|)
    (g := fun x => (a i).val x - m.val x) ((a i).int.sub m.int).abs ((a i).int.sub m.int)]
  simp only [integral_sub (a i).int m.int, Density.mass,sub_self,sub_zero]

private theorem power_distance {p : ℝ} (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y|^p ≤ |x^p-y^p| := by
  have h {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) : |a-b|^p ≤ |a^p-b^p| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    have hl := Real.add_rpow_le_rpow_add (sub_nonneg.mpr ha) hb hp.le
    rw [sub_add_cancel] at hl
    exact (le_sub_iff_add_le.mpr hl).trans (le_abs_self _)
  rcases le_total x y with he|he
  · rw [abs_sub_comm x y, abs_sub_comm (x^p) (y^p)]
    exact h hx he
  exact h hy he

private theorem lp_of_logs {a : ℕ → Density n} {m : Density n} {p : ℝ} (hp : 1 < p)
    (ha : ∀ i, RadialAntitonePos (a i).val) (hm : RadialAntitonePos m.val)
    (h : ∀ᵐ x, Tendsto (fun i => Real.log ((a i).val x)) atTop (𝓝 (Real.log (m.val x)))) :
    Tendsto (fun i => ∫ x, |(a i).input p x - m.input p x| ^ p) atTop (𝓝 0) := by
  have hp' := zero_lt_one.trans hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (l1_of_logs ha hm h) (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  intro i
  have ht := ((a i).unit hp').1.sub (m.unit hp').1
  have hi : Integrable (fun x => |(a i).input p x - m.input p x| ^ p) := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,ENNReal.toReal_ofReal hp'.le] using
      ht.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
  exact integral_mono hi ((a i).int.sub m.int).abs fun x => by
    have hx := (radial_input (ha i) hp').1 x
    have hy := (radial_input hm hp').1 x
    have h₁ := power_input (ha i) hp' x
    have h₂ := power_input hm hp' x
    rw [abs_of_nonneg hx] at h₁
    rw [abs_of_nonneg hy] at h₂
    simpa only [h₁,h₂,Pi.sub_apply] using power_distance hp hx hy

private theorem fixed_value_limit (e : BareExponents n) {a b : ℕ → Density n} {m w : Density n}
    (hr : ∀ i, medianPair (a i) (b i)) (hm : medianPair m w)
    (ha : ∀ᵐ x, Tendsto (fun i => Real.log ((a i).val x)) atTop (𝓝 (Real.log (m.val x))))
    (hb : ∀ᵐ y, Tendsto (fun i => Real.log ((b i).val y)) atTop (𝓝 (Real.log (w.val y)))) :
    Tendsto (fun i => value e (a i) (b i)) atTop (𝓝 (value e m w)) := by
  let E := e.toGlobal
  let u := fun i => (a i).input E.p
  let v := fun i => (b i).input E.r
  let f := m.input E.p
  let g := w.input E.r
  have h₁ := lp_of_logs (p_gt_one E) (fun i => (hr i).1) hm.1 ha
  have h₂ := lp_of_logs (r_gt_one E) (fun i => (hr i).2.1) hm.2.1 hb
  have hp := one_div_pos.mpr (p_pos E)
  have hq := one_div_pos.mpr (r_pos E)
  have ht := ((h₁.rpow_const (p := 1/E.p) (Or.inr hp.le)).const_mul (sharpConst E)).add
    ((h₂.rpow_const (p := 1/E.r) (Or.inr hq.le)).const_mul (sharpConst E))
  rw [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne',mul_zero,add_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _) ?_
  intro i
  obtain ⟨hu,hv,_,hv'⟩ := inputs_unit E (a i) (b i)
  obtain ⟨hf,hg,hf',_⟩ := inputs_unit E m w
  have hl := abs_pairing_le_sharpConst E (hu.sub hf) hv
  have hr' := abs_pairing_le_sharpConst E hf (hv.sub hg)
  rw [hv', Real.one_rpow, mul_one] at hl
  rw [hf', Real.one_rpow, mul_one] at hr'
  have he : value e (a i) (b i) - value e m w =
      E.pairing (u i - f, v i) + E.pairing (f, v i - g) := by
    have l := pairing_add_left E (hu.sub hf) hf hv
    have r := pairing_add_right E hf (hv.sub hg) hg
    change E.pairing (fun x => (u i - f) x + f x, v i) = _ at l
    change E.pairing (f,fun x => (v i - g) x + g x) = _ at r
    simp only [Pi.sub_apply,sub_add_cancel] at l r
    change E.pairing (u i,v i) - E.pairing (f,g) = _
    change E.pairing (u i,v i) = E.pairing (u i - f,v i) + E.pairing (f,v i) at l
    change E.pairing (f,v i) = E.pairing (f,v i-g) + E.pairing (f,g) at r
    rw [l,r]
    ring
  dsimp only
  rw [Real.norm_eq_abs,he]
  exact (abs_add_le _ _).trans (add_le_add hl hr')

/-! ## First derivatives in open affine families -/

section Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : V → BareExponents n} {U : Set V} {A : V →L[ℝ] Param}

private def affineData (D : V → BareExponents n) (U : Set V) (A : V →L[ℝ] Param) :=
  ∀ x ∈ U, ∀ y ∈ U, coord (D y) - coord (D x) = A (y - x)

private theorem segment_mem (hU : IsOpen U) {x : V} (hx : x ∈ U) (v : V) :
    ∀ᶠ t in 𝓝 (0:ℝ), x + t • v ∈ U := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp [hx]))

private theorem affineData.along (h : affineData D U A) {x v : V} {t : ℝ}
    (hx : x ∈ U) (ht : x + t • v ∈ U) :
    Along (D x).toGlobal (D (x+t • v)).toGlobal (A v) t := by
  rw [along_iff, h _ hx _ ht, add_sub_cancel_left,map_smul]

private theorem affineData.weight (h : affineData D U A) (hU : IsOpen U)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hw : 0 < (D y).β + (D y).γ) : 0 < (D x).β + (D x).γ := by
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((segment_mem hU hx (x-y)).filter_mono nhdsWithin_le_nhds)).exists
  have he := along_iff.mp (h.along hx ht')
  rw [← h y hy x hx] at he
  have he' := congrArg (fun z : Param => z.2.2.1 + z.2.2.2) he
  simp only [coord, Prod.fst_sub, Prod.snd_sub, Prod.smul_snd, Prod.smul_fst,smul_eq_mul] at he'
  by_contra! hneg
  linarith only [he',mul_pos ht hw, (D (x + t • (x-y))).hβ, (D (x + t • (x-y))).hγ,
    hneg,mul_nonpos_of_nonneg_of_nonpos ht.le hneg]

private theorem affineData.cont (h : affineData D U A) (hU : IsOpen U)
    {x : V} (hx : x ∈ U) : ContinuousAt (coord ∘ D) x := by
  have ht₀ : Tendsto (fun y : V => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun y : V => y - x) by fun_prop).tendsto x
  have ht := (A.continuous.tendsto 0).comp ht₀
  have hh := ht.add_const (coord (D x))
  rw [map_zero,zero_add] at hh
  exact hh.congr' ((hU.eventually_mem hx).mono fun y hy => (sub_eq_iff_eq_add.mp (h x hx y hy)).symm)

private theorem affineData.moments (h : affineData D U A) (hU : IsOpen U)
    {x : V} (hx : x ∈ U) (m w : Density n) (v : V) :
    0 ∈ interior (integrableExpSet (observable m w (A v)) (joint (D x).toGlobal m w)) :=
  mem_interior_iff_mem_nhds.mpr ((segment_mem hU hx v).mono fun _ ht =>
    (frozen_mgf (h.along hx ht) m w).1)

private theorem affineData.differential [FiniteDimensional ℝ V] (h : affineData D U A) (hU : IsOpen U)
    {x : V} (hx : x ∈ U) (m w : Density n) :
    ∃ g : V →L[ℝ] ℝ, ∀ v,
      g v = sharpConst (D x).toGlobal *
        (∫ z, observable m w (A v) z ∂joint (D x).toGlobal m w) := by
  let π := joint (D x).toGlobal m w
  let M := fun v => observable m w (A v)
  let C := sharpConst (D x).toGlobal
  have hi (v) : Integrable (M v) π :=
    integrable_of_mem_interior_integrableExpSet (h.moments hU hx m w v)
  let g : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => C * ∫ z, M v z ∂π
      map_add' := by
        intro a b
        have he : M (a+b) = fun z => M a z + M b z := by
          funext z
          simp only [M,map_add,observable,alphaDot,Prod.fst_add,Prod.snd_add]
          ring
        rw [he,integral_add (hi a) (hi b),mul_add]
      map_smul' := by
        intro a v
        have he : M (a • v) = fun z => a * M v z := by
          funext z
          simp only [M,map_smul,observable,alphaDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
          ring
        rw [he,integral_const_mul]
        simp only [RingHom.id_apply,smul_eq_mul]
        ring }
  exact ⟨g.toContinuousLinearMap,fun _ => rfl⟩

private theorem affineData.test (h : affineData D U A) (hU : IsOpen U)
    {x : V} (hx : x ∈ U) {m w : Density n} (hf : value (D x) m w = sharpConst (D x).toGlobal)
    {g : V →L[ℝ] ℝ} (hg : ∀ v, g v = sharpConst (D x).toGlobal *
        (∫ z, observable m w (A v) z ∂joint (D x).toGlobal m w)) (v : V) :
    AnalyticAt ℝ (fun t : ℝ => value (D (x + t • v)) m w) 0 ∧
    HasDerivAt (fun t : ℝ => value (D (x + t • v)) m w) (g v) 0 ∧
    ∀ t : ℝ, x + t • v ∈ U →
      sharpConst (D x).toGlobal + t * g v ≤ value (D (x + t • v)) m w := by
  let e := (D x).toGlobal
  let Z := observable m w (A v)
  let π := joint e m w
  let := joint_prob (e := e) (m := m) (w := w) hf
  have hi : 0 ∈ interior (integrableExpSet Z π) := h.moments hU hx m w v
  have hp := sharpConst_pos e
  have he (t : ℝ) (ht : x + t • v ∈ U) :
      value (D (x+t • v)) m w = sharpConst e * mgf Z π t := by
    rw [(frozen_mgf (h.along hx ht) m w).2,mul_div_cancel₀ _ hp.ne']
    rfl
  have hh : (fun t : ℝ => value (D (x+t • v)) m w) =ᶠ[𝓝 0]
      fun t => sharpConst e * mgf Z π t := (segment_mem hU hx v).mono he
  have ha := analyticAt_mgf hi
  refine ⟨(analyticAt_const.mul ha).congr hh.symm,?_,?_⟩
  · rw [hg]
    have hd := ha.differentiableAt.hasDerivAt.const_mul (sharpConst e)
    rw [deriv_mgf_zero hi] at hd
    exact hd.congr_of_eventuallyEq hh
  · intro t ht
    have hZ := (integrable_of_mem_interior_integrableExpSet hi).const_mul t
    have hi' : Integrable (fun z => Real.exp (t * Z z)) π :=
      integrable_of_mem_integrableExpSet (frozen_mgf (h.along hx ht) m w).1
    have hle := integral_mono (hZ.add (integrable_const (1:ℝ))) hi'
      (fun z => Real.add_one_le_exp _)
    simp only [Pi.add_apply] at hle
    rw [integral_add hZ (integrable_const 1),integral_const,probReal_univ,one_smul,
      integral_const_mul] at hle
    rw [he _ ht,hg]
    change sharpConst e + t * (sharpConst e * ∫ z, Z z ∂π) ≤ sharpConst e * mgf Z π t
    unfold mgf
    linarith only [mul_le_mul_of_nonneg_left hle hp.le]

private theorem affineData.upper (h : affineData D U A) (hU : IsOpen U)
    {x : V} (hx : x ∈ U)
    (a b : V → Density n) (hr : ∀ y, medianPair (a y) (b y))
    (hf : ∀ y, value (D y) (a y) (b y) = sharpConst (D y).toGlobal)
    (g : V → V →L[ℝ] ℝ)
    (hg : ∀ y ∈ U, ∀ v, g y v = sharpConst (D y).toGlobal *
      (∫ z, observable (a y) (b y) (A v) z ∂joint (D y).toGlobal (a y) (b y)))
    (v : V) {c : ℝ} (hc : g x v < c) :
    ∀ᶠ y in 𝓝 x, g y v < c := by
  have ht := (h.test hU hx (hf x) (hg x hx) v).2.1.tendsto_slope_zero_right
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,hf x] at ht
  obtain ⟨t,ht',hm,hl⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((segment_mem hU hx v).filter_mono nhdsWithin_le_nhds).and (ht.eventually_lt_const hc))).exists
  have he : value (D (x + t • v)) (a x) (b x) < sharpConst (D x).toGlobal + t * c := by
    linarith only [(inv_mul_lt_iff₀ ht').mp hl]
  by_contra hbad
  have hfreq : ∃ᶠ y in 𝓝 x, c ≤ g y v := fun hn =>
    hbad (hn.mono fun _ hy => lt_of_not_ge hy)
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr' : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (i : ℕ) : ∃ y, c ≤ g y v ∧ dist y x < r i :=
    (hfreq.and_eventually (Metric.ball_mem_nhds x (show 0 < r i by unfold r; positivity))).exists
  choose y hy hyd using hex
  have hy' : Tendsto y atTop (𝓝 x) :=
    Metric.tendsto_nhds.mpr fun _ hε => (hr'.eventually_lt_const hε).mono fun i hi => (hyd i).trans hi
  have hdy : Tendsto (coord ∘ (D ∘ y)) atTop (𝓝 (coord (D x))) :=
    (h.cont hU hx).tendsto.comp hy'
  obtain ⟨φ,m,w,hφ,h₀,hop,ha,hb⟩ := compact_densities (a := a ∘ y) (b := b ∘ y)
    hdy (fun i => hr _) (fun i => hf _)
  let z := y ∘ φ
  have hz : Tendsto z atTop (𝓝 x) := hy'.comp hφ.tendsto_atTop
  have hu := fixed_value_limit (D (x + t • v)) (a := a ∘ z) (b := b ∘ z)
    (fun i => hr _) h₀ ha hb
  rw [same_value h₀ (hr x) hop (hf x) _ (h.weight hU hx hm)] at hu
  obtain ⟨δ,hδ,C,hC⟩ := compare_values (D (x+t • v))
  have hδ' : Tendsto (fun i => ‖coord (D (z i + t • v)) - coord (D (x + t • v))‖)
      atTop (𝓝 0) := by
    have h' := (h.cont hU hm).tendsto.comp (hz.add_const (t • v))
    simpa only [Function.comp_def,sub_self,norm_zero] using (h'.sub_const (coord (D (x+t • v)))).norm
  have hlu := hu.add (hδ'.mul_const C)
  rw [zero_mul,add_zero] at hlu
  have hll := (sharp_global_limit (d := D ∘ z) (e := D x)
    ((h.cont hU hx).tendsto.comp hz)).add_const (t*c)
  refine he.not_ge (le_of_tendsto_of_tendsto hll hlu ?_)
  filter_upwards [hz.eventually (hU.eventually_mem hx),
    (hz.add_const (t • v)).eventually (hU.eventually_mem hm),hδ'.eventually_lt_const hδ]
      with i hi hj hk
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy (φ i)) ht'.le)).trans
    (((h.test hU hi (hf (z i)) (hg _ hi) v).2.2 t hj).trans (hC _ hk.le _ _))

private theorem support_derivative {f : V → ℝ} {g : V → V →L[ℝ] ℝ}
    (hs : ∀ x ∈ U, ∀ y ∈ U, f x + g x (y-x) ≤ f y)
    {x : V} (hx : x ∈ U) (hU : IsOpen U) (hg : ContinuousAt g x) :
    HasFDerivAt f (g x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hU.eventually_mem hx, hg.tendsto.eventually (Metric.ball_mem_nhds _ hc)]
    with y hy hδ
  have hh := hs y hy x hx
  rw [← neg_sub y x, map_neg] at hh
  have hδ' : ‖g y - g x‖ < c := by rw [← dist_eq_norm]; exact hδ
  have hup := (le_abs_self _).trans (show |(g y - g x) (y - x)| ≤ c * ‖y-x‖ by
    rw [← Real.norm_eq_abs]
    exact ((g y - g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hδ'.le (norm_nonneg _)))
  rw [sub_apply] at hup
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hs x hx y hy])]
  linarith only [hup,hh]

variable [FiniteDimensional ℝ V]

private theorem affineData.smooth_one (h : affineData D U A) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (fun x => sharpConst (D x).toGlobal) U ∧
    ContDiffOn ℝ 1 (fun x => logSharp (D x).toGlobal) U := by
  classical
  choose a b hr hf using fun x => median_attained (D x)
  have hg' (x : V) : ∃ g : V →L[ℝ] ℝ, x ∈ U → ∀ v,
      g v = sharpConst (D x).toGlobal *
        (∫ z, observable (a x) (b x) (A v) z ∂joint (D x).toGlobal (a x) (b x)) := by
    by_cases hx : x ∈ U
    · obtain ⟨g,hg⟩ := h.differential hU hx (a x) (b x)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun hx' => (hx hx').elim⟩
  choose g hg using hg'
  have hc : ContinuousOn g U := by
    rw [← contDiffOn_zero (𝕜 := ℝ),contDiffOn_clm_apply]
    intro v
    rw [contDiffOn_zero]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,tendsto_order]
    have ht := h.upper hU hx a b hr hf g hg
    refine ⟨fun c hc => ?_,fun _ h' => ht v h'⟩
    have hl : g x (-v) < -c := by rw [map_neg]; exact neg_lt_neg hc
    simpa only [map_neg,neg_lt_neg_iff] using ht (-v) hl
  have hs (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      sharpConst (D x).toGlobal + g x (y - x) ≤ sharpConst (D y).toGlobal := by
    have hxy : x + (1:ℝ) • (y - x) = y := by rw [one_smul]; abel
    have hh := (h.test hU hx (hf x) (hg _ hx) (y-x)).2.2 1 (by rwa [hxy])
    rw [hxy,one_mul] at hh
    exact hh.trans (value_le _ _ _)
  have hd : ContDiffOn ℝ 1 (fun x => sharpConst (D x).toGlobal) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_one_iff.mpr ⟨g,U,hU.mem_nhds hx,hc,fun y hy =>
      support_derivative hs hy hU (hc.continuousAt (hU.mem_nhds hy))⟩
  exact ⟨hd,hd.log (fun x _ => (sharpConst_pos _).ne')⟩

/-- Simultaneous C¹ variation on an open affine family. The exponents may
cross the sublinear threshold or a resonance, and the order may vary. -/
theorem bare_theorem_6_affine_C1 (D : V → BareExponents n) (U : Set V) (hU : IsOpen U)
    (A : V →L[ℝ] (ℝ × ℝ × ℝ × ℝ))
    (h : ∀ x ∈ U, ∀ y ∈ U, coord (D y) - coord (D x) = A (y-x)) :
    ContDiffOn ℝ 1 (fun x => (sharpSWConstant (D x)).toReal) U ∧
    ContDiffOn ℝ 1 (fun x => Real.log (sharpSWConstant (D x)).toReal) U := by
  simp only [BareBridge.sharpSWConstant_eq_global_sharp]
  exact affineData.smooth_one h hU

end Affine

/-! ## The open four-dimensional locus and the unweighted face -/

/-- Open locus where both weights are positive. -/
def positiveDomain (n : ℕ) : Set Param :=
  ambient n ∩ {y | 0 < y.2.2.1 ∧ 0 < y.2.2.2}

theorem positiveDomain_open (n : ℕ) : IsOpen (positiveDomain n) := by
  unfold positiveDomain
  rw [ofPred_and]
  exact (ambient_open n).inter ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop)))

def chooseExp (e : BareExponents n) (y : Param) : BareExponents n := by
  classical
  exact if h : ∃ d : BareExponents n, coord d = y then h.choose else e

theorem coord_choose (e : BareExponents n) {y : Param} (h : y ∈ ambient n)
    (hb : 0 ≤ y.2.2.1) (hg : 0 ≤ y.2.2.2) : coord (chooseExp e y) = y := by
  unfold chooseExp
  have he := realize e.hn h hb hg
  rw [dite_eq_left he]
  exact he.choose_spec

/-- Joint Fréchet C¹ regularity, with variable order on the entire interior. -/
theorem bare_theorem_6_joint_C1 (e : BareExponents n) :
    ContDiffOn ℝ 1 (fun y => (sharpSWConstant (chooseExp e y)).toReal) (positiveDomain n) ∧
    ContDiffOn ℝ 1 (logValue n) (positiveDomain n) := by
  have he (x : Param) (hx : x ∈ positiveDomain n) : coord (chooseExp e x) = x :=
    coord_choose e hx.1 hx.2.1.le hx.2.2.le
  obtain ⟨h₁,h₂⟩ := bare_theorem_6_affine_C1 (chooseExp e) _ (positiveDomain_open n)
    (ContinuousLinearMap.id ℝ Param) (by intro x hx y hy; rw [he x hx, he y hy]; rfl)
  refine ⟨h₁,h₂.congr fun x hx => ?_⟩
  exact (congrArg (logValue n) (he x hx).symm).trans (logValue_coord _)

/-- Parametrization of the unweighted face by the two reciprocal exponents. -/
def plane : (ℝ × ℝ) →L[ℝ] Param :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

theorem plane_apply (x : ℝ × ℝ) : plane x = (x.1,x.2,0,0) := rfl

/-- Both the order and the ratio of exponents vary on this face. -/
theorem bare_theorem_6_unweighted_C1 (e : BareExponents n) :
    let U := plane ⁻¹' ambient n
    IsOpen U ∧ ContDiffOn ℝ 1 (fun y => (sharpSWConstant (chooseExp e (plane y))).toReal) U ∧
      ContDiffOn ℝ 1 (logValue n ∘ plane) U := by
  intro U
  have hu : IsOpen U := (ambient_open _).preimage plane.continuous
  have he (x) (hx : x ∈ U) : coord (chooseExp e (plane x)) = plane x :=
    coord_choose e hx le_rfl le_rfl
  obtain ⟨h₁,h₂⟩ := bare_theorem_6_affine_C1 (fun y => chooseExp e (plane y)) U hu plane
    (by intro x hx y hy; rw [he x hx, he y hy, map_sub])
  refine ⟨hu,h₁,h₂.congr fun x hx => ?_⟩
  exact (congrArg (logValue n) (he x hx).symm).trans (logValue_coord _)

/-! ## Explicit solution on the unweighted diagonal

We evaluate the Riesz integral by unit inversion in the integration
variable, followed by a translation and dilation. This calculation gives a
coefficient-one pair. Classification identifies its mass, so that no formula
for the sharp constant needs to be assumed.
-/

namespace Diagonal

open EuclideanGeometry

def bracket (x : Space n) : ℝ := 1 + ‖x‖^2

theorem bracket_pos (x : Space n) : 0 < bracket x := by unfold bracket; positivity

private theorem bracket_integrable {s : ℝ} (hs : (n:ℝ) < 2*s) :
    Integrable (fun x : Space n => bracket x ^ (-s)) := by
  have hf : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  simpa only [bracket,show -(2*s)/2 = -s by ring] using
    (integrable_rpow_neg_one_add_norm_sq (E := Space n) (μ := volume) (r := 2*s) (by rwa [hf]))

private theorem bracket_mass {s : ℝ} (hs : (n:ℝ) < 2*s) :
    0 < ∫ x : Space n, bracket x ^ (-s) := by
  have hc : Continuous (fun x : Space n => bracket x) := by unfold bracket; fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero
    (hc.rpow_const (fun x => Or.inl (bracket_pos x).ne'))
    (bracket_integrable hs) (fun x => (Real.rpow_pos_of_pos (bracket_pos x) _).le)
    (x := 0) (Real.rpow_pos_of_pos (bracket_pos _) _).ne'

private theorem invert_integral (hn : 1 ≤ n) (f : Space n → ℝ) :
    (∫ z, f z) = ∫ z, ((‖z‖⁻¹)^2)^n * f (inversion 0 1 z) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let D := fun z : Space n => (1 / dist z 0)^2 •
    ((ℝ ∙ (z - 0))ᗮ.reflection : Space n →L[ℝ] Space n)
  have hd (z) (hz : z ∈ ({0}ᶜ : Set (Space n))) :
      HasFDerivWithinAt (inversion 0 1) (D z) {0}ᶜ z :=
    (hasFDerivAt_inversion (R := 1) (show z ≠ 0 from hz)).hasFDerivWithinAt
  have hi : Function.Bijective (inversion (0 : Space n) 1) := inversion_bijective _ one_ne_zero
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton 0).compl hd hi.1.injOn f
  rw [image_compl_eq hi,image_singleton,inversion_self,restrict_compl_singleton] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hdet : |(D z).det| = (‖z‖⁻¹ ^ 2)^n := by
    change |LinearMap.det ((1 / dist z 0)^2 • (ℝ ∙ (z-0))ᗮ.reflection.toLinearEquiv.toLinearMap)| = _
    rw [LinearMap.det_smul, Submodule.det_reflection, abs_mul, abs_pow ((1 / dist z 0)^2), abs_pow (-1:ℝ), abs_neg,
      abs_one,one_pow,mul_one,abs_of_nonneg (sq_nonneg _)]
    simp [Space]
  dsimp only
  rw [smul_eq_mul,hdet]

private theorem complete_square (x z : Space n) (hz : z ≠ 0) :
    bracket (x - inversion 0 1 z) =
      bracket (bracket x • z - x) / (bracket x * ‖z‖^2) := by
  have hr := norm_pos_iff.mpr hz
  have hi : inversion 0 1 z = ‖z‖⁻¹ ^ 2 • z := by
    change (1 / dist z 0)^2 • (z - 0) + 0 = _
    rw [dist_zero_right,one_div,sub_zero,add_zero]
  change 1 + ‖x - inversion 0 1 z‖^2 = (1 + ‖bracket x • z - x‖^2) / _
  rw [hi,norm_sub_sq_real,norm_sub_sq_real,
    norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (bracket_pos x).le,
    real_inner_comm z x]
  have hb := bracket_pos x
  field_simp
  unfold bracket
  ring

private theorem cancel_powers {r B D α : ℝ} (hr : 0 < r) (hB : 0 < B) (hD : 0 < D) :
    (r⁻¹ ^ 2)^n * ((r⁻¹) ^ (α-(n:ℝ)) * (D / (B*r^2)) ^ (-((n:ℝ)+α)/2)) =
      B ^ (((n:ℝ)+α)/2) * D ^ (-((n:ℝ)+α)/2) := by
  have hi := inv_pos.mpr hr
  have hj := mul_pos hB (sq_pos_of_pos hr)
  rw [← Real.rpow_natCast (r⁻¹ ^ 2) n,Real.rpow_def_of_pos (sq_pos_of_pos hi),
      Real.rpow_def_of_pos hi,Real.rpow_def_of_pos (div_pos hD hj),
      Real.rpow_def_of_pos hB,Real.rpow_def_of_pos hD,Real.log_div hD.ne' hj.ne',
      Real.log_mul hB.ne' (sq_pos_of_pos hr).ne',Real.log_pow,Real.log_pow,Real.log_inv,
      ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem bubble_integral (hn : 1 ≤ n) (α : ℝ) (x : Space n) :
    (∫ y, ‖x-y‖ ^ (α-(n:ℝ)) * liebBubble n α y) =
      bracket x ^ (-((n:ℝ)-α)/2) * ∫ y, liebBubble n α y := by
  have hx := bracket_pos x
  let f := fun z : Space n => ‖z‖ ^ (α-(n:ℝ)) * liebBubble n α (x-z)
  have ht : (∫ y, ‖x-y‖ ^ (α-(n:ℝ)) * liebBubble n α y) = ∫ z, f z := by
    rw [← integral_sub_left_eq_self f volume x]
    simp only [f,sub_sub_cancel]
  rw [ht,invert_integral hn]
  have hI : (∫ z : Space n, liebBubble n α (bracket x • z - x)) =
      (bracket x ^ n)⁻¹ * ∫ z, liebBubble n α z := by
    rw [Measure.integral_comp_smul_of_nonneg (hR := hx.le) volume
      (fun y => liebBubble n α (y-x)) (bracket x),smul_eq_mul,
      integral_sub_right_eq_self (liebBubble n α) x,show Module.finrank ℝ (Space n) = n from
        finrank_euclideanSpace_fin]
  calc
    _ = ∫ z : Space n, bracket x ^ (((n:ℝ)+α)/2) * liebBubble n α (bracket x • z - x) := by
      have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : Space n)] with z hz
      have he : ‖inversion 0 1 z‖ = ‖z‖⁻¹ := by
        simpa using dist_inversion_center (0 : Space n) z 1
      change _ * (‖inversion 0 1 z‖ ^ _ *
        bracket (x - inversion 0 1 z) ^ (-((n:ℝ)+α)/2)) = _
      rw [he,complete_square x z hz]
      exact cancel_powers (n := n) (α := α) (norm_pos_iff.mpr hz) hx (bracket_pos _)
    _ = _ := by
      rw [integral_const_mul,hI,← mul_assoc,← Real.rpow_natCast,← Real.rpow_neg hx.le,
        ← Real.rpow_add hx]
      congr 2
      ring

def mass₀ (n : ℕ) := ∫ x : Space n, bracket x ^ (-(n:ℝ))

def rowMass (n : ℕ) (α : ℝ) := ∫ x, liebBubble n α x

def left (n : ℕ) (α : ℝ) := ((n:ℝ) - α)/2

def right (n : ℕ) (α : ℝ) := ((n:ℝ) + α)/2

def amplitude (n : ℕ) (α : ℝ) := rowMass n α ^ (-left n α / α)

def U (n : ℕ) (α : ℝ) (x : Space n) := amplitude n α * bracket x ^ (-left n α)

def F (n : ℕ) (α : ℝ) (x : Space n) :=
  mass₀ n ^ (-(right n α / (n:ℝ))) * liebBubble n α x

theorem mass₀_pos (hn : 1 ≤ n) : 0 < mass₀ n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  exact bracket_mass (by linarith)

theorem rowMass_pos {α : ℝ} (ha : 0 < α) : 0 < rowMass n α := by
  have h := bracket_mass (n := n) (s := right n α) (by unfold right; linarith)
  simpa only [rowMass,liebBubble,bracket,right,neg_div] using h

theorem amplitude_pos {α : ℝ} (ha : 0 < α) : 0 < amplitude n α :=
  Real.rpow_pos_of_pos (rowMass_pos ha) _

theorem U_pos {α : ℝ} (ha : 0 < α) (x : Space n) : 0 < U n α x :=
  mul_pos (amplitude_pos ha) (Real.rpow_pos_of_pos (bracket_pos _) _)

theorem F_pos (hn : 1 ≤ n) (α : ℝ) (x : Space n) : 0 < F n α x :=
  mul_pos (Real.rpow_pos_of_pos (mass₀_pos hn) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

variable {e : BareExponents n}

private theorem diag_relations (h : IsDiagonalLieb e) :
    left n e.α * (e.P+1) = (n:ℝ) ∧ left n e.α * e.P = right n e.α ∧
    1 < e.P ∧ 1/e.p = right n e.α / (n:ℝ) := by
  obtain ⟨hb,hg,hpq⟩ := h
  have hn := e.dim_pos
  have hθ : 1/e.p = right n e.α / (n:ℝ) := by
    have he := e.inv_p_add_inv_q_eq
    rw [← hpq,BareExponents.δ,hb,hg,sub_zero,sub_zero] at he
    unfold right
    rw [eq_div_iff hn.ne']
    have hh := (div_eq_iff hn.ne').mp (show e.α / (n:ℝ) = 1/e.p + 1/e.p - 1 by linarith)
    linarith
  have ha : e.a = left n e.α := by
    rw [e.a_eq,hθ]
    unfold left right
    field_simp
    ring
  have h₁ : left n e.α * (e.P+1) = (n:ℝ) := by
    rw [← ha,BareExponents.a,div_mul_cancel₀ _ (by linarith [e.P_pos] : e.P + 1 ≠ 0)]
  have h₂ : left n e.α * e.P = right n e.α := by
    unfold left at h₁ ⊢
    unfold right
    linarith
  refine ⟨h₁,h₂,?_,hθ⟩
  have h₃ : 0 < left n e.α := half_pos (sub_pos.mpr e.hα_lt)
  exact lt_of_mul_lt_mul_left (by rw [mul_one,h₂]; unfold left right; linarith [e.hα_pos]) h₃.le

private theorem power_U (h : IsDiagonalLieb e) (x : Space n) :
    U n e.α x ^ e.P = amplitude n e.α ^ e.P * liebBubble n e.α x := by
  rw [U,Real.mul_rpow (amplitude_pos e.hα_pos).le
    (Real.rpow_pos_of_pos (bracket_pos _) _).le,← Real.rpow_mul (bracket_pos x).le,
    neg_mul,(diag_relations h).2.1,right,← neg_div]
  rfl

private theorem energy_U (h : IsDiagonalLieb e) (x : Space n) :
    U n e.α x ^ (e.P+1) =
      rowMass n e.α ^ (-(n:ℝ)/e.α) * bracket x ^ (-(n:ℝ)) := by
  rw [U,Real.mul_rpow (amplitude_pos e.hα_pos).le (Real.rpow_pos_of_pos (bracket_pos _) _).le,
    ← Real.rpow_mul (bracket_pos x).le,neg_mul,(diag_relations h).1,amplitude,
    ← Real.rpow_mul (rowMass_pos e.hα_pos).le,div_mul_eq_mul_div,neg_mul,(diag_relations h).1]

private theorem energy_int (h : IsDiagonalLieb e) :
    Integrable (fun x => U n e.α x ^ (e.P+1)) := by
  simp_rw [energy_U h]
  exact (bracket_integrable (by linarith [e.dim_pos] : (n:ℝ) < 2*n)).const_mul _

private theorem unit_row (h : IsDiagonalLieb e) (x : Space n) :
    U n e.α x = ∫ y, swKernel n e.α 0 0 x y * U n e.α y ^ e.P := by
  have hp := rowMass_pos (n := n) e.hα_pos
  have he : amplitude n e.α ^ e.P * rowMass n e.α = amplitude n e.α := by
    have ht : (-left n e.α / e.α) * e.P + 1 = -left n e.α / e.α := by
      rw [div_mul_eq_mul_div,neg_mul,(diag_relations h).2.1]
      unfold left right
      have ha := e.hα_pos
      field_simp
      ring
    rw [amplitude,← Real.rpow_mul hp.le,← Real.rpow_add_one hp.ne',ht]
  simp only [swKernel,neg_zero,Real.rpow_zero,one_mul,mul_one,power_U h,
    show -(n:ℝ) + e.α = e.α - n by ring]
  have he' (y : Space n) : ‖x-y‖^(e.α-(n:ℝ)) * (amplitude n e.α ^ e.P * liebBubble n e.α y) =
      amplitude n e.α ^ e.P * (‖x-y‖^(e.α-(n:ℝ)) * liebBubble n e.α y) := by ring
  simp_rw [he']
  rw [integral_const_mul,bubble_integral e.hn]
  change U n e.α x = amplitude n e.α ^ e.P *
    (bracket x ^ (-((n:ℝ)-e.α)/2) * rowMass n e.α)
  rw [mul_left_comm,he,U,left,neg_div,mul_comm]

/-- Both coefficient-one potentials are the same centered radial function. -/
theorem solves (h : IsDiagonalLieb e) : IsBarePotentialSystem e (U n e.α) (U n e.α) := by
  have he : e.Q = e.P := by rw [BareExponents.Q,BareExponents.P,h.2.2]
  have hold : 0 < e.P+1 := by linarith [e.P_pos]
  have hi : MemLp (U n e.α) (ENNReal.ofReal (e.P+1)) volume := by
    have hm : Continuous (U n e.α) := continuous_const.mul
      ((show Continuous (bracket (n := n)) by unfold bracket; fun_prop).rpow_const
        fun x => Or.inl (bracket_pos x).ne')
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hold).ne'
      ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (U_pos e.hα_pos _).le, ENNReal.toReal_ofReal hold.le]
      using energy_int h
  unfold IsBarePotentialSystem
  rw [he,h.1,h.2.1]
  exact ⟨ae_of_all _ fun x => ⟨U_pos e.hα_pos x,U_pos e.hα_pos x⟩,hi,hi,
    ae_of_all _ (unit_row h),ae_of_all _ (unit_row h)⟩

private theorem classified (h : IsDiagonalLieb e) {u v : Pair n}
    (hu : e.toGlobal.solves u) (hv : e.toGlobal.solves v) :
    e.toGlobal.orbit e.a e.b u v := by
  rcases le_total e.α 2 with ho|ho
  · have hp := (diag_relations h).2.2.1.le
    have hq : 1 ≤ e.Q := by rw [BareExponents.Q,← h.2.2]; exact hp
    obtain ⟨_,_,_,_,horb,_⟩ := BareBridge.unconditional_classification_all e.toGlobal hp hq ho
    exact BareBridge.orbit_trans _ (BareBridge.orbit_symm _ (horb _ hu)) (horb _ hv)
  · exact HighOrderGlobal.physical_unique e.toGlobal ho hu hv

/-- Identification of the orbit mass with the actual sharp constant. -/
theorem sharp_energy (h : IsDiagonalLieb e) :
    (sharpSWConstant e).toReal ^ (-(n:ℝ)/e.α) =
      rowMass n e.α ^ (-(n:ℝ)/e.α) * mass₀ n := by
  obtain ⟨f,hf,hC,_⟩ := exists_extremal e.toGlobal
  obtain ⟨hz,hE,_⟩ := Unconditional.extremal_to_solves_unconditional _ hf
  have hsol := (isBarePotentialSystem_iff_global_solves e _ _).mp (solves h)
  obtain ⟨ρ,hρ,y,_,h₁,_⟩ := classified h hz hsol
  let W := fun x => (e.toGlobal.pairing f ^ (-(n:ℝ)/(e.α-e.β-e.γ))) ^ (1/(e.P+1)) *
    f.1 x ^ (e.p-1)
  have ht : (∫ x, U n e.α x ^ (e.P+1)) = ∫ z, W z ^ (e.P+1) := by
    calc
      _ = ∫ x, |ρ^((n:ℝ)/(e.P+1)) * W (ρ • (x-y))| ^ (e.P+1) := by
        refine integral_congr_ae (h₁.mono fun x hx => ?_)
        change U n e.α x = ρ ^ e.a * W (ρ • (x-y)) at hx
        dsimp only
        rw [show ρ^((n:ℝ)/(e.P+1)) * W (ρ • (x-y)) = U n e.α x from hx.symm,
          abs_of_pos (U_pos e.hα_pos x)]
      _ = ∫ z, |W z| ^ (e.P+1) := by
        rw [integral_sub_right_eq_self (fun x => |ρ^((n:ℝ)/(e.P+1)) * W (ρ • x)| ^ (e.P+1)) y]
        exact integral_abs_rpow_dilate (by linarith [e.P_pos]) hρ W
      _ = _ := by
        refine integral_congr_ae (hz.1.mono fun x hx => ?_)
        dsimp only
        rw [abs_of_pos (show 0 < W x from hx.1)]
  have hl : (∫ z, W z ^ (e.P+1)) = (e.toGlobal.pairing f) ^ (-(n:ℝ)/(e.α-e.β-e.γ)) := hE
  rw [← ht,hC,h.1,h.2.1,sub_zero,sub_zero] at hl
  simp_rw [energy_U h] at hl
  rw [integral_const_mul] at hl
  rw [BareBridge.sharpSWConstant_eq_global_sharp]
  exact hl.symm


theorem sharp_formula (h : IsDiagonalLieb e) :
    (sharpSWConstant e).toReal = rowMass n e.α * mass₀ n ^ (-e.α/(n:ℝ)) := by
  have hp : 0 < (sharpSWConstant e).toReal := by
    rw [BareBridge.sharpSWConstant_eq_global_sharp]
    exact sharpConst_pos _
  have hx : (-(n:ℝ)/e.α)*(-e.α/(n:ℝ)) = 1 := by
    have hn := e.dim_pos
    have ha := e.hα_pos
    field_simp
  have he := congrArg (fun t : ℝ => t ^ (-e.α/(n:ℝ))) (sharp_energy h)
  rwa [Real.mul_rpow (Real.rpow_pos_of_pos (rowMass_pos e.hα_pos) _).le (mass₀_pos e.hn).le,
    ← Real.rpow_mul hp.le,← Real.rpow_mul (rowMass_pos e.hα_pos).le,hx,Real.rpow_one,
    Real.rpow_one] at he

/-- This probability density is independent of the order. -/
def rho (hn : 1 ≤ n) : Density n where
  val x := (mass₀ n)⁻¹ * bracket x ^ (-(n:ℝ))
  int := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    exact (bracket_integrable (by linarith : (n:ℝ) < 2*n)).const_mul _
  pos := ae_of_all _ fun x => mul_pos (inv_pos.mpr (mass₀_pos hn))
    (Real.rpow_pos_of_pos (bracket_pos x) _)
  mass := by rw [integral_const_mul]; exact inv_mul_cancel₀ (mass₀_pos hn).ne'

private theorem input_F (h : IsDiagonalLieb e) : (rho e.hn).input e.p = F n e.α := by
  funext x
  have hp := mass₀_pos e.hn
  have hn := e.dim_pos
  have ht : -(n:ℝ) * (right n e.α / (n:ℝ)) = -((n:ℝ)+e.α)/2 := by
    unfold right
    field_simp
  simp only [rho,Density.input,F,(diag_relations h).2.2.2]
  rw [Real.mul_rpow (inv_pos.mpr hp).le (Real.rpow_pos_of_pos (bracket_pos _) _).le,
    Real.inv_rpow hp.le,← Real.rpow_mul (bracket_pos x).le,Real.rpow_neg hp.le,ht]
  rfl

private theorem inputs_F (h : IsDiagonalLieb e) :
    inputs e.toGlobal (rho e.hn) (rho e.hn) = (F n e.α,F n e.α) := by
  change ((rho e.hn).input e.p,(rho e.hn).input e.q) = _
  rw [← h.2.2,input_F h]

private theorem attains (h : IsDiagonalLieb e) :
    value e (rho e.hn) (rho e.hn) = sharpConst e.toGlobal := by
  let c := mass₀ n ^ (-(right n e.α / (n:ℝ)))
  have hp := mass₀_pos e.hn
  have hh (x : Space n) :
      e.toGlobal.potential e.toGlobal.β e.toGlobal.γ (F n e.α) x =
      c * (bracket x ^ (-left n e.α) * rowMass n e.α) := by
    change ‖x‖ ^ (-e.β) * (∫ y, ‖x-y‖ ^ (-((n:ℝ)-e.α)) * ‖y‖ ^ (-e.γ) *
      (c * liebBubble n e.α y)) = _
    simp only [h.1,h.2.1,neg_zero,Real.rpow_zero,one_mul,mul_one,neg_sub]
    simp_rw [mul_left_comm (‖x-_‖ ^ (e.α-(n:ℝ))) c]
    rw [integral_const_mul,bubble_integral e.hn,left,neg_div]
    rfl
  have hi (x : Space n) :
      F n e.α x * e.toGlobal.potential e.toGlobal.β e.toGlobal.γ (F n e.α) x =
      (rowMass n e.α * (c*c)) * bracket x ^ (-(n:ℝ)) := by
    rw [hh]
    change c * bracket x ^ (-((n:ℝ)+e.α)/2) * _ = _
    rw [show -(n:ℝ) = (-((n:ℝ)+e.α)/2) + -left n e.α by unfold left; ring,
      Real.rpow_add (bracket_pos x)]
    ring
  have hc : c*c*mass₀ n = mass₀ n ^ (-e.α/(n:ℝ)) := by
    have hn := e.dim_pos
    unfold c
    rw [← Real.rpow_add hp,← Real.rpow_add_one hp.ne']
    congr 1
    unfold right
    field_simp
    ring
  rw [value,inputs_F h,Exponents.pairing,
    ← (show (sharpSWConstant e).toReal = sharpConst e.toGlobal from
      congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp e)),
    sharp_formula h]
  simp only [hi,integral_const_mul]
  rw [mul_assoc,← hc]
  rfl

theorem extremal (h : IsDiagonalLieb e) : IsBareExtremal e (F n e.α) (F n e.α) := by
  have hh := extremal_of_value (attains h)
  rw [inputs_F h] at hh
  exact (BareBridge.isBareExtremal_iff_global_extremal e _ _).mpr hh

theorem normalized (h : IsDiagonalLieb e) :
    IsCenteredNormalization e (U n e.α) (U n e.α) (F n e.α) (F n e.α) := by
  refine ⟨fun x y he => by simp only [U,bracket,he,and_self],?_⟩
  have hr := rowMass_pos (n := n) e.hα_pos
  have hm := mass₀_pos e.hn
  have hi : (∫ x, U n e.α x ^ (e.P+1)) = rowMass n e.α ^ (-(n:ℝ)/e.α) * mass₀ n := by
    simp_rw [energy_U h]
    rw [integral_const_mul]; rfl
  have hx : -(n:ℝ)/e.α * (-(1/e.p)) + -left n e.α / e.α * e.P = 0 := by
    have hn := e.dim_pos
    have ha := e.hα_pos
    rw [(diag_relations h).2.2.2,div_mul_eq_mul_div (-left n e.α),neg_mul,
      (diag_relations h).2.1]
    field_simp
    ring
  have hQ : e.Q = e.P := by rw [BareExponents.Q,BareExponents.P,h.2.2]
  refine ae_of_all _ fun x => ?_
  rw [← h.2.2,hQ,and_self,hi,power_U h,amplitude,
    Real.mul_rpow (Real.rpow_pos_of_pos hr _).le hm.le,← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le,mul_comm (_ ^ _ : ℝ) (mass₀ n ^ _),mul_assoc,
    ← mul_assoc (rowMass n e.α ^ _) (rowMass n e.α ^ _),
    ← Real.rpow_add hr,hx,Real.rpow_zero,one_mul,(diag_relations h).2.2.2]
  rfl

/-- A total parametrization, used only in the open interval of orders. -/
def family (hn : 1 ≤ n) (α : ℝ) : BareExponents n :=
  if h : α ∈ Ioo (0:ℝ) n then liebDiagonalExponents n hn α h.1 h.2
  else liebDiagonalExponents n hn ((n:ℝ)/2) (half_pos (by exact_mod_cast hn))
    (half_lt_self (by exact_mod_cast hn))

variable {α : ℝ}

theorem family_spec (hn : 1 ≤ n) (ha : α ∈ Ioo (0:ℝ) n) :
    IsDiagonalLieb (family hn α) ∧ (family hn α).α = α := by
  rw [family,dite_eq_left ha]
  exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem family_eq (h : IsDiagonalLieb e) : family e.hn e.α = e := by
  obtain ⟨hd,ha⟩ := family_spec e.hn (show e.α ∈ Ioo (0:ℝ) n from ⟨e.hα_pos,e.hα_lt⟩)
  have he := (diag_relations hd).2.2.2
  rw [ha,← (diag_relations h).2.2.2,one_div,one_div,inv_inj] at he
  exact BareExponents.ext ha he (hd.2.2.symm.trans (he.trans h.2.2))
    (hd.1.trans h.1.symm) (hd.2.1.trans h.2.1.symm)

def velocity (n : ℕ) : Param := (1/(2*(n:ℝ)),1/(2*(n:ℝ)),0,0)

private theorem affine (hn : 1 ≤ n) :
    AffineOn (Ioo (0:ℝ) n) (fun a => (family hn a).toGlobal) (velocity n) := by
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) n) :
      coord (family hn t) = (right n t / n,right n t / n,0,0) := by
    obtain ⟨hd,ha⟩ := family_spec hn ht
    rw [coord,← hd.2.2,hd.1,hd.2.1,(diag_relations hd).2.2.2,ha]
  intro t ht u hu
  rw [along_iff,he t ht,he u hu]
  ext <;> simp [velocity,right] <;> ring

def sharp (hn : 1 ≤ n) (a : ℝ) := (sharpSWConstant (family hn a)).toReal

theorem sharp_pos (hn : 1 ≤ n) (a : ℝ) : 0 < sharp hn a := by
  rw [sharp,BareBridge.sharpSWConstant_eq_global_sharp]
  exact sharpConst_pos _

theorem analytic_sharp (hn : 1 ≤ n) : AnalyticOnNhd ℝ (sharp hn) (Ioo (0:ℝ) n) := by
  intro t ht
  have hi := interior_exp (affine hn) (by rwa [isOpen_Ioo.interior_eq] : t ∈ interior (Ioo (0:ℝ) n))
    (rho hn) (rho hn)
  have ha := (analyticAt_mgf hi).comp_of_eq
    (show AnalyticAt ℝ (fun u : ℝ => u-t) t from analyticAt_id.sub analyticAt_const) (sub_self t)
  refine (ha.mul (analyticAt_const (v := sharpConst (family hn t).toGlobal))).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  simp only [Pi.mul_apply,Function.comp_apply,sharp,BareBridge.sharpSWConstant_eq_global_sharp]
  rw [(frozen_mgf (affine hn t ht u hu) (rho hn) (rho hn)).2,div_mul_cancel₀ _ (sharpConst_pos _).ne']
  exact attains (family_spec hn hu).1

theorem analytic_log (hn : 1 ≤ n) :
    AnalyticOnNhd ℝ (fun a => Real.log (sharp hn a)) (Ioo (0:ℝ) n) :=
  fun a ha => (analytic_sharp hn a ha).log (sharp_pos hn a)

private theorem hess_one {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    deriv (deriv f) t = fderiv ℝ (fderiv ℝ f) t 1 1 := by
  have hh := hf.fderiv.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const t (1:ℝ))
  change deriv (fun y => fderiv ℝ f y 1) t = _
  simpa only [deriv,map_zero,add_zero] using hh.deriv

/-- Strict curvature for the varying-order diagonal, in Fréchet notation. -/
theorem positive_hessian (hn : 1 ≤ n) (ha : α ∈ Ioo (0:ℝ) n) (s : ℝ) (hs : s ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (fun a => Real.log (sharp hn a))) α s s := by
  have he : (fun a => Real.log (sharp hn a)) =
      (fun a => logSharp (family hn a).toGlobal) := by
    funext a
    rw [sharp,BareBridge.sharpSWConstant_eq_global_sharp]
    rfl
  have hv : velocity n ≠ 0 := fun hz => by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    exact (show 0 < 1/(2*(n:ℝ)) by positivity).ne' (congrArg Prod.fst hz)
  have hf := analytic_log hn α ha
  rw [he] at hf ⊢
  have hi : α ∈ interior (Ioo (0:ℝ) n) := by rwa [isOpen_Ioo.interior_eq]
  obtain ⟨hpos,hle⟩ := hessian_lower_bound (affine hn) hi hv
    (m := rho hn) (w := rho hn) (attains (family_spec hn ha).1)
    (hf.eventually_analyticAt.mono fun _ hh => hh.differentiableAt)
    hf.deriv.differentiableAt
  rw [hess_one hf] at hle
  have hp := lt_of_lt_of_le hpos hle
  conv_rhs =>
    arg 1
    arg 2
    rw [show s = s • (1:ℝ) by simp]
  conv_rhs =>
    arg 2
    rw [show s = s • (1:ℝ) by simp]
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq]
  exact mul_pos (sq_pos_of_ne_zero hs) hp

private theorem analytic_power {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f α)
    (hg : AnalyticAt ℝ g α) (hp : 0 < f α) :
    AnalyticAt ℝ (fun x => f x ^ g x) α := by
  refine (((hf.log hp).mul hg).rexp).congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  exact (Real.rpow_def_of_pos ht _).symm

private theorem analytic_left (n : ℕ) (a : ℝ) : AnalyticAt ℝ (left n) a :=
  (analyticAt_const.sub analyticAt_id).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)

private theorem analytic_right (n : ℕ) (a : ℝ) : AnalyticAt ℝ (right n) a :=
  (analyticAt_const.add analyticAt_id).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)

theorem analytic_rowMass (hn : 1 ≤ n) : AnalyticOnNhd ℝ (rowMass n) (Ioo (0:ℝ) n) := by
  intro a ha
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh := analytic_power (α := a) (f := fun _ => mass₀ n) (g := fun t => -t/(n:ℝ))
    analyticAt_const (analyticAt_id.neg.div analyticAt_const hp.ne') (mass₀_pos hn)
  refine ((analytic_sharp hn a ha).div hh (Real.rpow_pos_of_pos (mass₀_pos hn) _).ne').congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
  obtain ⟨he,hα⟩ := family_spec hn ht
  rw [Pi.div_apply,sharp,sharp_formula he,hα,mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (mass₀_pos hn) _).ne']

theorem analytic_amplitude (hn : 1 ≤ n) :
    AnalyticOnNhd ℝ (amplitude n) (Ioo (0:ℝ) n) := by
  intro a ha
  exact analytic_power (analytic_rowMass hn a ha)
    ((analytic_left n a).neg.div analyticAt_id ha.1.ne') (rowMass_pos ha.1)

end Diagonal

/-! ## Analyticity in the supremum norm

The power series below works on any space with a continuous nonnegative
exhaustion. Half the decay rate controls its radius. The other half forces
every coefficient to vanish at infinity.
-/

namespace Decay

variable {X : Type} [TopologicalSpace X]

private def point (x : X) : C₀(X,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => f x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C₀(X,ℝ) →ₗ[ℝ] ℝ)
    1 (by
      intro f
      rw [one_mul]
      exact f.toBCF.norm_coe_le_norm x)

private def factor (s u : ℝ) (k : ℕ) :=
  Real.exp (-s*u) * (-u)^k / (k.factorial : ℝ)

private theorem factor_bound {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (k : ℕ) :
    ‖factor s u k‖ * (s/2)^k ≤ Real.exp (-(s/2)*u) := by
  have hp : 0 ≤ (k.factorial : ℝ) := by positivity
  rw [factor,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg hu,abs_of_nonneg hp,abs_of_pos (Real.exp_pos _)]
  calc
    _ = Real.exp (-s*u) * (((s/2)*u)^k / (k.factorial:ℝ)) := by rw [mul_pow]; ring
    _ ≤ Real.exp (-s*u) * Real.exp (s/2*u) := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp _ (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

structure Profile (X : Type) [TopologicalSpace X] where
  L : X → ℝ
  cont : Continuous L
  nonneg : ∀ x, 0 ≤ L x
  proper : Tendsto L (cocompact X) atTop

namespace Profile

variable (p : Profile X) {s : ℝ}

private theorem vanish (hs : 0 < s) :
    Tendsto (fun x => Real.exp (-s*p.L x)) (cocompact X) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (p.proper.const_mul_atTop_of_neg (neg_neg_of_pos hs))

def curve (s : ℝ) : C₀(X,ℝ) :=
  if h : 0 < s then
    ⟨⟨fun x => Real.exp (-s*p.L x), (continuous_const.mul p.cont).rexp⟩,p.vanish h⟩
  else 0

theorem curve_apply (hs : 0 < s) (x : X) :
    p.curve s x = Real.exp (-s*p.L x) := by rw [curve,dite_eq_left hs]; rfl

private def coeff (hs : 0 < s) (k : ℕ) : C₀(X,ℝ) :=
  ⟨⟨fun x => factor s (p.L x) k,by
      have := p.cont
      unfold factor
      fun_prop⟩, by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (p.vanish (half_pos hs)).div_const ((s/2)^k)
    rw [zero_div] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun x =>
      (le_div_iff₀ (pow_pos (half_pos hs) k)).mpr (factor_bound hs (p.nonneg x) k)) ht⟩

private theorem coeff_le (hs : 0 < s) (k : ℕ) :
    ‖p.coeff hs k‖ * (s/2)^k ≤ 1 := by
  have hp := pow_pos (half_pos hs) k
  apply (le_div_iff₀ hp).mp
  apply (BoundedContinuousFunction.norm_le (f := (p.coeff hs k).toBCF)
    (div_nonneg zero_le_one hp.le)).mpr
  intro x
  apply (le_div_iff₀ hp).mpr
  exact (factor_bound hs (p.nonneg x) k).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (p.nonneg x)))

private def series (hs : 0 < s) : FormalMultilinearSeries ℝ ℝ C₀(X,ℝ) :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (p.coeff hs k)

private theorem eval_sum (hs : 0 < s) {y : ℝ} (hy : 0 < s+y) (x : X) :
    HasSum (fun k => point x (p.series hs k fun _ => y)) (p.curve (s+y) x) := by
  rw [curve_apply _ hy,show -(s+y)*p.L x = -s*p.L x + y*(-p.L x) by ring,Real.exp_add]
  have ht := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (y*(-p.L x))).mul_left
    (Real.exp (-s*p.L x))
  rw [← Real.exp_eq_exp_ℝ] at ht
  refine ht.congr_fun fun k => ?_
  rw [NormedSpace.expSeries_apply_eq,series,ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_smul,smul_eq_mul,smul_eq_mul]
  change y^k * factor s (p.L x) k = _
  rw [factor,mul_pow]
  ring

theorem analytic (hs : 0 < s) : AnalyticAt ℝ p.curve s := by
  let r : ℝ≥0 := ⟨s/2,(half_pos hs).le⟩
  have hr : (r:ℝ≥0∞) ≤ (p.series hs).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro k
    rw [series,ContinuousMultilinearMap.norm_mkPiRing]
    exact p.coeff_le hs k
  refine ⟨p.series hs,r,hr,ENNReal.coe_pos.mpr (show 0 < r from half_pos hs),?_⟩
  intro y hy
  have ht := (p.series hs).hasSum
    (Metric.mem_eball.mpr (lt_of_lt_of_le (Metric.mem_eball.mp hy) hr))
  have he : (p.series hs).sum y = p.curve (s+y) := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_coe_iff (norm_nonneg _),
      Real.norm_eq_abs] at hy
    have ha : 0 < s+y := by
      change |y| < s/2 at hy
      linarith [(abs_lt.mp hy).1]
    exact ZeroAtInftyContinuousMap.ext fun x =>
      ((point x).hasSum ht).unique (p.eval_sum hs ha x)
  exact he ▸ ht

end Profile
end Decay

namespace Diagonal

open EuclideanGeometry

private theorem measure_inversion (hn : 1 ≤ n) {z : Space n} (hz : z ≠ 0) :
    (‖z‖⁻¹ ^ 2)^n * (rho hn).val (inversion 0 1 z) = (rho hn).val z := by
  have he := complete_square (0 : Space n) z hz
  have h0 : bracket (0 : Space n) = 1 := by simp [bracket]
  rw [zero_sub,show bracket (-inversion 0 1 z) = bracket (inversion 0 1 z) by
    simp [bracket],h0,one_smul,sub_zero,one_mul] at he
  change _ * ((mass₀ n)⁻¹ * (bracket _ ^ (-(n:ℝ)))) = (mass₀ n)⁻¹ * bracket z ^ (-(n:ℝ))
  rw [he,mul_left_comm]
  congr 1
  have hh := cancel_powers (n := n) (α := (n:ℝ)) (norm_pos_iff.mpr hz) zero_lt_one (bracket_pos z)
  simpa only [sub_self,Real.rpow_zero,one_mul,Real.one_rpow,
    show -((n:ℝ)+n)/2 = -(n:ℝ) by ring] using hh

theorem median_one {e : BareExponents n} (h : IsDiagonalLieb e) :
    (∫ x in Metric.closedBall (0 : Space n) 1, |F n e.α x| ^ e.p) = 1/2 := by
  have hr : Nonempty (Fin n) := ⟨⟨0,e.hn⟩⟩
  let m := rho e.hn
  let B := Metric.closedBall (0 : Space n) 1
  have hb : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hi : (∫ x in B, m.val x) = ∫ x in Bᶜ, m.val x := by
    rw [← integral_indicator hb,← integral_indicator hb.compl,invert_integral e.hn]
    apply integral_congr_ae
    have hs : ∀ᵐ x : Space n, x ∉ Metric.sphere (0 : Space n) 1 := by
      rw [ae_iff]; simp only [not_not,Set.ofPred_mem_eq]; exact Measure.addHaar_sphere volume 0 1
    filter_upwards [volume.ae_ne (0 : Space n),hs] with z hz hs'
    have hne : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere] using hs'
    have hinv : ‖inversion 0 1 z‖ = ‖z‖⁻¹ := by
      simpa using dist_inversion_center (0 : Space n) z 1
    have he : inversion 0 1 z ∈ B ↔ z ∈ Bᶜ := by
      simp only [B,mem_compl_iff,Metric.mem_closedBall,dist_zero_right,hinv,not_le,
        inv_le_one₀ (norm_pos_iff.mpr hz)]
      exact ⟨fun hl => lt_of_le_of_ne hl hne.symm, fun hl => hl.le⟩
    by_cases hB : z ∈ Bᶜ
    · rw [indicator_of_mem (he.mpr hB),indicator_of_mem hB]
      exact measure_inversion e.hn hz
    · rw [indicator_of_notMem (mt he.mp hB),indicator_of_notMem hB,mul_zero]
  have ht := integral_add_compl hb m.int
  rw [m.mass,← hi] at ht
  have hpow (x : Space n) : |F n e.α x| ^ e.p = m.val x := by
    have hmp : 0 ≤ m.val x := (mul_pos (inv_pos.mpr (mass₀_pos e.hn))
      (Real.rpow_pos_of_pos (bracket_pos x) _)).le
    rw [abs_of_pos (F_pos e.hn e.α x),← input_F h,Density.input,one_div]
    exact Real.rpow_inv_rpow hmp (show e.p ≠ 0 from (p_pos e.toGlobal).ne')
  simp_rw [hpow]
  change (∫ x in B, m.val x) = 1/2
  linarith

/-! ### Physical curves and their fixed Banach spaces -/

private def physical (n : ℕ) : Decay.Profile (Space n) where
  L x := Real.log (bracket x)
  cont := (show Continuous (bracket (n := n)) by unfold bracket; fun_prop).log
    (fun x => (bracket_pos x).ne')
  nonneg x := Real.log_nonneg (by unfold bracket; nlinarith [sq_nonneg ‖x‖])
  proper := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (1:ℝ)
    ((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_norm_cocompact_atTop))

private theorem physical_apply {s : ℝ} (hs : 0 < s) (x : Space n) :
    (physical n).curve s x = bracket x ^ (-s) := by
  rw [Decay.Profile.curve_apply _ hs,Real.rpow_def_of_pos (bracket_pos x),mul_comm]
  rfl

def inputAmplitude (n : ℕ) (a : ℝ) := mass₀ n ^ (-(right n a / (n:ℝ)))

def physicalU (n : ℕ) (a : ℝ) := amplitude n a • (physical n).curve (left n a)
def physicalF (n : ℕ) (a : ℝ) := inputAmplitude n a • (physical n).curve (right n a)

theorem physicalU_apply {a : ℝ} (ha : a ∈ Ioo (0:ℝ) n) (x : Space n) :
    physicalU n a x = U n a x := by
  change amplitude n a * (physical n).curve (left n a) x = _
  rw [physical_apply (show 0 < left n a from half_pos (sub_pos.mpr ha.2))]
  rfl

theorem physicalF_apply {a : ℝ} (ha : a ∈ Ioo (0:ℝ) n) (x : Space n) :
    physicalF n a x = F n a x := by
  change inputAmplitude n a * (physical n).curve (right n a) x = _
  rw [physical_apply (show 0 < right n a from half_pos (add_pos (ha.1.trans ha.2) ha.1)),
    right,← neg_div]
  rfl

private theorem analytic_inputAmplitude (hn : 1 ≤ n) :
    AnalyticOnNhd ℝ (inputAmplitude n) (Ioo (0:ℝ) n) := by
  intro a ha
  exact analytic_power (f := fun _ => mass₀ n) analyticAt_const
    (((analytic_right n a).div analyticAt_const (ha.1.trans ha.2).ne').neg) (mass₀_pos hn)

theorem analytic_physicalU (hn : 1 ≤ n) :
    AnalyticOnNhd ℝ (physicalU n) (Ioo (0:ℝ) n) := by
  intro a ha
  exact (analytic_amplitude hn a ha).smul (((physical n).analytic
    (show 0 < left n a from half_pos (sub_pos.mpr ha.2))).comp (analytic_left n a))

theorem analytic_physicalF (hn : 1 ≤ n) :
    AnalyticOnNhd ℝ (physicalF n) (Ioo (0:ℝ) n) := by
  intro a ha
  exact (analytic_inputAmplitude hn a ha).smul (((physical n).analytic
    (show 0 < right n a from half_pos (add_pos (ha.1.trans ha.2) ha.1))).comp (analytic_right n a))

section Multiplier

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : Space n → ℝ}

private theorem dominates (g : Space n → ℝ) (f : C₀(Space n,ℝ)) :
    ∀ᵐ x, ‖f x * g x‖ ≤ ‖f‖ * ‖g x‖ := by
  refine ae_of_all _ fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm x) (norm_nonneg _)

omit [Fact (1 ≤ p)] in
private theorem multiplies (hg : MemLp g p volume) (f : C₀(Space n,ℝ)) :
    MemLp (fun x => f x * g x) p volume :=
  hg.of_le_mul (f.continuous.aestronglyMeasurable.mul hg.1) (dominates g f)

private def multiplier (hg : MemLp g p volume) :
    C₀(Space n,ℝ) →L[ℝ] Lp ℝ p (volume : Measure (Space n)) := by
  let A : C₀(Space n,ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure (Space n)) :=
    { toFun := fun f => (multiplies hg f).toLp _
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [(multiplies hg (f+h)).coeFn_toLp,
          Lp.coeFn_add ((multiplies hg f).toLp _) ((multiplies hg h).toLp _),
          (multiplies hg f).coeFn_toLp,(multiplies hg h).coeFn_toLp] with x he ha hf hh
        rw [he,ha,Pi.add_apply,hf,hh]
        exact add_mul (f x) (h x) (g x)
      map_smul' := by
        intro c f
        change (multiplies hg (c • f)).toLp _ = c • (multiplies hg f).toLp _
        apply Lp.ext
        filter_upwards [(multiplies hg (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((multiplies hg f).toLp _),(multiplies hg f).coeFn_toLp] with x he ha hf
        rw [he,ha,Pi.smul_apply,hf]
        exact mul_assoc c (f x) (g x) }
  refine A.mkContinuous (eLpNorm g p volume).toReal ?_
  intro f
  change ‖(multiplies hg f).toLp _‖ ≤ _
  rw [Lp.norm_toLp,mul_comm]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (dominates g f) p)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] at hh

private theorem multiplier_ae (hg : MemLp g p volume) (f : C₀(Space n,ℝ)) :
    (multiplier hg f : Space n → ℝ) =ᵐ[volume] fun x => f x * g x :=
  (multiplies hg f).coeFn_toLp

end Multiplier

private theorem mem_bracket {p d : ℝ} (hp : 0 < p) (hd : (n:ℝ) < 2*(d*p)) :
    MemLp (fun x : Space n => bracket x ^ (-d)) (ENNReal.ofReal p) volume := by
  have hm : Continuous (fun x : Space n => bracket x ^ (-d)) :=
    (show Continuous (bracket (n := n)) by unfold bracket; fun_prop).rpow_const
      fun x => Or.inl (bracket_pos x).ne'
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (bracket_pos _) _).le,← Real.rpow_mul (bracket_pos _).le,neg_mul]
  exact bracket_integrable hd

/-- A fixed integrable multiplier absorbs three quarters of the original
decay. This keeps the target space independent of the varying exponent. -/
private theorem lift_lp {p t : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {c s : ℝ → ℝ}
    (hp : 0 < p) (ht : t ∈ Ioo (0:ℝ) n) (hs : s t * p = (n:ℝ))
    (hc : AnalyticOnNhd ℝ c (Ioo (0:ℝ) n)) (hS : ∀ u, AnalyticAt ℝ s u) :
    ∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧ I ⊆ Ioo (0:ℝ) n ∧
      ∃ X : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)),
        AnalyticOnNhd ℝ X I ∧ ∀ a ∈ I, (X a : Space n → ℝ) =ᵐ[volume]
          fun x => c a * bracket x ^ (-s a) := by
  let d := 3 * s t / 4
  have hn := ht.1.trans ht.2
  have hpos : 0 < s t := pos_of_mul_pos_left (hs.symm ▸ hn : 0 < s t * p) hp.le
  have hd : (n:ℝ) < 2*(d*p) := by unfold d; linarith
  let g := fun x : Space n => bracket x ^ (-d)
  have hg : MemLp g (ENNReal.ofReal p) volume := mem_bracket hp hd
  let I := Ioo (0:ℝ) n ∩ {u | d < s u}
  have ho : IsOpen I := isOpen_Ioo.inter (isOpen_lt continuous_const
    (continuous_iff_continuousAt.mpr fun u => (hS u).continuousAt))
  let Y := fun a => c a • (physical n).curve (s a - d)
  refine ⟨I,ho,⟨ht,show d < s t by unfold d; linarith⟩,inter_subset_left,
    (multiplier hg) ∘ Y,?_,?_⟩
  · intro a ha
    have hy : AnalyticAt ℝ Y a := (hc a ha.1).smul
      (((physical n).analytic (sub_pos.mpr ha.2)).comp (f := fun b => s b - d)
        ((hS a).sub analyticAt_const))
    exact ((multiplier hg).analyticAt _).comp hy
  · intro a ha
    refine (multiplier_ae hg (Y a)).trans (ae_of_all _ fun x => ?_)
    change c a * (physical n).curve (s a - d) x * bracket x ^ (-d) = _
    rw [physical_apply (sub_pos.mpr ha.2),mul_assoc,← Real.rpow_add (bracket_pos x),
      show -(s a - d) + -d = -s a by ring]

/-- All four physical functions, in fixed spaces at the base order.
On this diagonal the second member of each pair is equal to the first. -/
theorem physical_regular {e : BareExponents n} (h : IsDiagonalLieb e) :
    letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (by linarith [e.P_pos])⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
    ∃ I : Set ℝ, IsOpen I ∧ e.α ∈ I ∧ I ⊆ Ioo (0:ℝ) n ∧
      ∃ (Y : ℝ → Lp ℝ (ENNReal.ofReal (e.P+1)) (volume : Measure (Space n)))
        (Z : ℝ → Lp ℝ (ENNReal.ofReal e.p) (volume : Measure (Space n))),
        AnalyticOnNhd ℝ Y I ∧ AnalyticOnNhd ℝ Z I ∧
        ContDiffOn ℝ ∞ Y I ∧ ContDiffOn ℝ ∞ Z I ∧
        ContDiffOn ℝ ∞ (physicalU n) I ∧ ContDiffOn ℝ ∞ (physicalF n) I ∧
        ∀ a ∈ I, (Y a : Space n → ℝ) =ᵐ[volume] U n a ∧
          (Z a : Space n → ℝ) =ᵐ[volume] F n a ∧
          (physicalU n a : Space n → ℝ) = U n a ∧ (physicalF n a : Space n → ℝ) = F n a ∧
          IsBarePotentialSystem (family e.hn a) (U n a) (U n a) ∧
          IsBareExtremal (family e.hn a) (F n a) (F n a) ∧
          IsCenteredNormalization (family e.hn a) (U n a) (U n a) (F n a) (F n a) ∧
          (∫ x in Metric.closedBall (0 : Space n) 1, |F n a x| ^ (family e.hn a).p) = 1/2 := by
  let : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
    ⟨ENNReal.one_le_ofReal.mpr (by linarith [e.P_pos])⟩
  let : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
  have ht : e.α ∈ Ioo (0:ℝ) n := ⟨e.hα_pos,e.hα_lt⟩
  have he : right n e.α * e.p = (n:ℝ) := by
    have hp := (div_eq_div_iff e.p_pos.ne' e.dim_pos.ne').mp (diag_relations h).2.2.2
    linarith
  obtain ⟨I,hI,hi,hs,Y,hy,hey⟩ :=
    lift_lp (show 0 < e.P+1 by linarith [e.P_pos]) ht (diag_relations h).1
      (analytic_amplitude e.hn) (analytic_left n)
  obtain ⟨J,hJ,hj,_,Z,hz,hez⟩ :=
    lift_lp e.p_pos ht he (analytic_inputAmplitude e.hn) (analytic_right n)
  refine ⟨I ∩ J,hI.inter hJ,⟨hi,hj⟩,fun _ ha => hs ha.1,Y,Z,
    fun a ha => hy a ha.1,fun a ha => hz a ha.2,
    fun a ha => (hy a ha.1).contDiffAt.contDiffWithinAt,
    fun a ha => (hz a ha.2).contDiffAt.contDiffWithinAt,
    fun a ha => (analytic_physicalU e.hn a (hs ha.1)).contDiffAt.contDiffWithinAt,
    fun a ha => (analytic_physicalF e.hn a (hs ha.1)).contDiffAt.contDiffWithinAt,?_⟩
  intro a ha
  obtain ⟨hd,ha'⟩ := family_spec e.hn (hs ha.1)
  refine ⟨hey a ha.1,?_,funext (physicalU_apply (hs ha.1)),
    funext (physicalF_apply (hs ha.1)),?_,?_,?_,?_⟩
  · refine (hez a ha.2).trans (ae_of_all _ fun x => ?_)
    rw [right,← neg_div]
    rfl
  · simpa only [ha'] using solves hd
  · simpa only [ha'] using extremal hd
  · simpa only [ha'] using normalized hd
  · simpa only [ha'] using median_one hd

/-! ### Cylindrical potentials with a locally fixed exponential weight -/

private def logSum (t : ℝ) := Real.log (Real.exp t + Real.exp (-t))

private theorem logSum_lower (t : ℝ) : |t| ≤ logSum t := by
  rw [logSum,← Real.exp_le_exp,Real.exp_log (by positivity)]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos ht]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem logSum_cont : Continuous logSum :=
  (show Continuous (fun t : ℝ => Real.exp t + Real.exp (-t)) by fun_prop).log
    (fun _ => by positivity)

private def cylinderProfile : Decay.Profile ℝ where
  L := logSum
  cont := logSum_cont
  nonneg x := (abs_nonneg _).trans (logSum_lower x)
  proper := tendsto_atTop_mono logSum_lower tendsto_norm_cocompact_atTop

private def weightedProfile : Decay.Profile ℝ where
  L t := 2 * logSum t - |t|
  cont := (continuous_const.mul logSum_cont).sub continuous_id.abs
  nonneg x := by linarith [logSum_lower x,abs_nonneg x]
  proper := tendsto_atTop_mono (f := fun t : ℝ => |t|)
    (fun t => by linarith [logSum_lower t]) tendsto_norm_cocompact_atTop

def cylinder (n : ℕ) (a t : ℝ) :=
  amplitude n a * Real.exp (-left n a * logSum t)

def weighted (n : ℕ) (ε a : ℝ) : C₀(ℝ,ℝ) :=
  amplitude n a • (weightedProfile.curve ε * cylinderProfile.curve (left n a - 2*ε))

def field (n : ℕ) (ε a : ℝ) : C₀(ℝ,ℝ) × C₀(ℝ,ℝ) :=
  (weighted n ε a,weighted n ε a)

theorem weighted_apply {ε a : ℝ} (hε : 0 < ε) (ha : 2*ε < left n a) (t : ℝ) :
    weighted n ε a t = Real.exp (ε*|t|) * cylinder n a t := by
  change amplitude n a * (weightedProfile.curve ε t *
    cylinderProfile.curve (left n a - 2*ε) t) = _
  rw [Decay.Profile.curve_apply _ hε,Decay.Profile.curve_apply _ (sub_pos.mpr ha),
    cylinder,mul_left_comm (Real.exp _),← Real.exp_add,← Real.exp_add]
  change amplitude n a * Real.exp (-ε * (2 * logSum t - |t|) +
    -(left n a - 2*ε) * logSum t) = _
  congr 2
  ring

theorem cylinder_eq {e : BareExponents n} (h : IsDiagonalLieb e)
    {x : Space n} {t : ℝ} (hx : ‖x‖ = Real.exp t) :
    cylinder n e.α t = Real.exp (e.a*t) * U n e.α x := by
  have ha : e.a = left n e.α := by
    rw [BareExponents.a,div_eq_iff (by linarith [e.P_pos] : e.P+1 ≠ 0)]
    exact (diag_relations h).1.symm
  have hb : bracket x = Real.exp t * (Real.exp t + Real.exp (-t)) := by
    rw [bracket,hx,mul_add,← Real.exp_add t (-t),add_neg_cancel,Real.exp_zero,sq,add_comm]
  have hh : Real.log (bracket x) = t + logSum t := by
    rw [hb,Real.log_mul (Real.exp_pos t).ne' (by positivity),Real.log_exp]
    rfl
  rw [cylinder,U,ha,Real.rpow_def_of_pos (bracket_pos x),hh,mul_left_comm (Real.exp _),
    ← Real.exp_add]
  congr 2
  ring

theorem median_zero (n : ℕ) (a p : ℝ) :
    TailsAndChart.median (fun t => cylinder n a t ^ p) = 0 := by
  have he (t : ℝ) : cylinder n a (-t) = cylinder n a t := by
    rw [cylinder,cylinder,logSum,logSum,neg_neg,add_comm (Real.exp (-t))]
  have ht := integral_neg_eq_self (fun t : ℝ => Real.sign t * cylinder n a t ^ p) volume
  simp only [he,Real.sign_neg,neg_mul,integral_neg] at ht
  unfold TailsAndChart.median
  linarith

private def multiplyC₀ (u : C₀(ℝ,ℝ)) : C₀(ℝ,ℝ) →L[ℝ] C₀(ℝ,ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f => u * f
       map_add' := fun f g => by
         exact ZeroAtInftyContinuousMap.ext fun x => mul_add (u x) (f x) (g x)
       map_smul' := fun c f => by
         exact ZeroAtInftyContinuousMap.ext fun x => mul_left_comm (u x) c (f x) } :
       C₀(ℝ,ℝ) →ₗ[ℝ] C₀(ℝ,ℝ)) ‖u‖ (by
      intro f
      refine (BoundedContinuousFunction.norm_le (f := (u*f).toBCF)
        (mul_nonneg (norm_nonneg u) (norm_nonneg f))).mpr ?_
      intro x
      change ‖u x * f x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (u.toBCF.norm_coe_le_norm x) (f.toBCF.norm_coe_le_norm x)
        (norm_nonneg _) (norm_nonneg _))

theorem field_analytic {a ε : ℝ} (hn : 1 ≤ n)
    (ha : a ∈ Ioo (0:ℝ) n) (hs : 2*ε < left n a) :
    AnalyticAt ℝ (field n ε) a := by
  have hy := (cylinderProfile.analytic (sub_pos.mpr hs)).comp (f := fun b => left n b - 2*ε)
    ((analytic_left n a).sub analyticAt_const)
  have hz := ((multiplyC₀ (weightedProfile.curve ε)).analyticAt _).comp hy
  have hw : AnalyticAt ℝ (weighted n ε) a := (analytic_amplitude hn a ha).smul hz
  exact hw.prod hw

theorem no_resonance {e : BareExponents n} (h : IsDiagonalLieb e) :
    clearEnds n (coord e) := by
  have ht : 1/2 < 1/e.p := by
    have hh := e.inv_p_add_inv_q_gt_one
    rw [← h.2.2] at hh
    linarith
  have hp : 0 < 1 - 1/e.p := sub_pos.mpr ((div_lt_one e.p_pos).mpr e.hp)
  have he := one_lt_div hp |>.mpr (show 1 - 1/e.p < 1/e.p by linarith)
  have hi := mul_lt_mul_of_pos_right he (mul_pos e.dim_pos hp)
  rw [one_mul] at hi
  simp only [clearEnds,coord,h.1,h.2.1,← h.2.2,sub_zero,and_self]
  exact hi.ne'

end Diagonal

/-- Simultaneous conclusions on the equal-exponent unweighted line. The
independent variable here is the order itself. -/
theorem bare_theorem_6_diagonal (e : BareExponents n) (h : IsDiagonalLieb e) :
    Diagonal.family e.hn e.α = e ∧
    ∃ ε > 0, ∃ I : Set ℝ, IsOpen I ∧ e.α ∈ I ∧ I ⊆ Ioo (0:ℝ) n ∧
      AnalyticOnNhd ℝ (Diagonal.sharp e.hn) I ∧
      AnalyticOnNhd ℝ (fun a => Real.log (Diagonal.sharp e.hn a)) I ∧
      AnalyticOnNhd ℝ (Diagonal.field n ε) I ∧
      ContDiffOn ℝ ∞ (Diagonal.sharp e.hn) I ∧
      ContDiffOn ℝ ∞ (fun a => Real.log (Diagonal.sharp e.hn a)) I ∧
      ContDiffOn ℝ ∞ (Diagonal.field n ε) I ∧
      ∀ a ∈ I, let d := Diagonal.family e.hn a; clearEnds n (coord d) ∧ d.α = a ∧
        (∀ s : ℝ, s ≠ 0 →
          0 < fderiv ℝ (fderiv ℝ (fun b => Real.log (Diagonal.sharp e.hn b))) a s s) ∧
        IsBarePotentialSystem d (Diagonal.U n a) (Diagonal.U n a) ∧
        IsBareExtremal d (Diagonal.F n a) (Diagonal.F n a) ∧
        IsCenteredNormalization d (Diagonal.U n a) (Diagonal.U n a)
          (Diagonal.F n a) (Diagonal.F n a) ∧
        (∫ x in Metric.closedBall (0 : Space n) 1, |Diagonal.F n a x| ^ d.p) = 1/2 ∧
        (∀ t : ℝ, ∀ x : Space n, ‖x‖ = Real.exp t →
          (Diagonal.field n ε a).1 t = Real.exp (ε*|t|) * (Real.exp (d.a*t) * Diagonal.U n a x) ∧
          (Diagonal.field n ε a).2 t = Real.exp (ε*|t|) * (Real.exp (d.b*t) * Diagonal.U n a x)) := by
  have hp : 0 < Diagonal.left n e.α := half_pos (sub_pos.mpr e.hα_lt)
  let ε := Diagonal.left n e.α / 4
  have hε : 0 < ε := by unfold ε; positivity
  let I := Ioo (0:ℝ) n ∩ {a | 2*ε < Diagonal.left n a}
  have ho : IsOpen I := isOpen_Ioo.inter (isOpen_lt continuous_const
    (show Continuous (Diagonal.left n) by unfold Diagonal.left; fun_prop))
  have hi : e.α ∈ I := ⟨⟨e.hα_pos,e.hα_lt⟩,show 2*ε < Diagonal.left n e.α by unfold ε; linarith⟩
  have hf : AnalyticOnNhd ℝ (Diagonal.field n ε) I :=
    fun _ ha => Diagonal.field_analytic e.hn ha.1 ha.2
  have hc : AnalyticOnNhd ℝ (Diagonal.sharp e.hn) I := fun a ha => Diagonal.analytic_sharp e.hn a ha.1
  have hl : AnalyticOnNhd ℝ (fun a => Real.log (Diagonal.sharp e.hn a)) I :=
    fun a ha => Diagonal.analytic_log e.hn a ha.1
  refine ⟨Diagonal.family_eq h,ε,hε,I,ho,hi,inter_subset_left,hc,hl,hf,
    hc.contDiffOn ho.uniqueDiffOn,hl.contDiffOn ho.uniqueDiffOn,hf.contDiffOn ho.uniqueDiffOn,?_⟩
  intro a ha d
  obtain ⟨hd,he⟩ := Diagonal.family_spec e.hn ha.1
  refine ⟨Diagonal.no_resonance hd,he,Diagonal.positive_hessian e.hn ha.1,
    by simpa only [he] using Diagonal.solves hd,
    by simpa only [he] using Diagonal.extremal hd,
    by simpa only [he] using Diagonal.normalized hd,
    by simpa only [he] using Diagonal.median_one hd,?_⟩
  intro t x hx
  have hb : d.b = d.a := by
    rw [BareExponents.a,BareExponents.b,BareExponents.P,BareExponents.Q,
      show d.p = d.q from hd.2.2]
  have hw := Diagonal.cylinder_eq hd hx
  rw [he] at hw
  rw [hb]
  simp only [Diagonal.field,Diagonal.weighted_apply hε ha.2,hw,d,and_self]

/-! ## Second differentiability on a set of full measure

Local strong monotonicity gives a Lipschitz inverse of the gradient on its
image. Rademacher's theorem applies on that image. The image under the inverse
of its critical set is null by the equal-dimensional area formula. Thus the
original gradient is Fréchet differentiable almost everywhere.
-/

section Inversion

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem ae_inverse [MeasurableSpace V] [BorelSpace V] {S : Set V} (hS : IsOpen S)
    {f g : V → V} (hc : ContinuousOn f S)
    (hi : LeftInvOn g f S) {K : ℝ≥0} (hg : LipschitzOnWith K g (f '' S)) :
    ∀ᵐ x ∂Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ), x ∈ S →
      DifferentiableAt ℝ f x := by
  let T := f '' S
  let d : ℝ := Module.finrank ℝ V
  let μ : Measure V := Measure.hausdorffMeasure d
  let A := {y | y ∈ T ∧ ¬ DifferentiableWithinAt ℝ g T y}
  let D := fderivWithin ℝ g T
  let B := {y | y ∈ T ∧ DifferentiableWithinAt ℝ g T y ∧ (D y).det = 0}
  have hA : μ A = 0 := by
    have hr := hg.ae_differentiableWithinAt_of_mem (μ := μ)
    rw [ae_iff] at hr
    refine measure_mono_null ?_ hr
    exact fun _ hy he => hy.2 (he hy.1)
  have hA' : μ (g '' A) = 0 := by
    have hl : LipschitzOnWith K g A := hg.mono (fun _ ha => ha.1)
    have hh := hl.hausdorffMeasure_image_le (show 0 ≤ d by unfold d; positivity)
    change μ (g '' A) ≤ _ * μ A at hh
    rwa [hA,mul_zero,nonpos_iff_eq_zero] at hh
  have hB : μ (g '' B) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := D) ?_
      (fun _ hb => hb.2.2)
    exact fun _ hb => hb.2.1.hasFDerivWithinAt.mono (fun _ hy => hy.1)
  have he : ∀ᵐ x ∂μ, x ∉ g '' A ∪ g '' B := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    exact measure_union_null hA' hB
  filter_upwards [he] with x hx hxs
  have ht : f x ∈ T := mem_image_of_mem f hxs
  have hd : DifferentiableWithinAt ℝ g T (f x) := by
    by_contra h
    exact hx (Or.inl ⟨f x,⟨ht,h⟩,hi hxs⟩)
  have hdet : (D (f x)).det ≠ 0 := fun hz => hx (Or.inr ⟨f x,⟨ht,hd,hz⟩,hi hxs⟩)
  let L := (D (f x)).toContinuousLinearEquivOfDetNeZero hdet
  have hL : HasFDerivWithinAt g (L : V →L[ℝ] V) T (f x) := by
    simpa only [L,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (show HasFDerivWithinAt g (D (f x)) T (f x) from hd.hasFDerivWithinAt)
  have hu : Tendsto f (𝓝[S] x) (𝓝[T] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc x hxs, ((show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).mono
      fun _ hy => mem_image_of_mem f hy)⟩
  have hv : ∀ᶠ y in 𝓝[S] x, g (f y) = y := (show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).mono fun _ hy => hi hy
  exact ((HasFDerivWithinAt.of_local_left_inverse hu hL hxs hv).hasFDerivAt
    (hS.mem_nhds hxs)).differentiableAt

private def identify (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (V →L[ℝ] ℝ) ≃L[ℝ] V := by
  apply ContinuousLinearEquiv.ofFinrankEq
  let e : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  exact e.symm.finrank_eq.trans Subspace.dual_finrank_eq

end Inversion

section LocalCurvature

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} {D : V → BareExponents n}
    {A : V →L[ℝ] Param} {L : V → ℝ}

/-- Recover a supporting functional at every point of an open affine family. -/
private theorem tangent_bound (h : affineData D U A) (hU : IsOpen U)
    (hn : ∀ v, ‖A v‖ = ‖v‖)
    (he : ∀ x ∈ U, L x = logSharp (D x).toGlobal)
    (hd : DifferentiableOn ℝ L U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    L x + fderiv ℝ L x (y-x) ≤ L y := by
  by_cases hxy : y = x
  · simp [hxy]
  let v := y-x
  let p := fun t : ℝ => x + t • v
  have h0 : p 0 = x := by simp [p]
  have h1 : p 1 = y := by simp [p,v]
  let I := p ⁻¹' U
  let E := fun t => (D (p t)).toGlobal
  have ho : IsOpen I := hU.preimage (show Continuous p by unfold p; fun_prop)
  have h₀ : (0:ℝ) ∈ I := by change p 0 ∈ U; rwa [h0]
  have h₁ : (1:ℝ) ∈ I := by change p 1 ∈ U; rwa [h1]
  have ha : AffineOn I E (A v) := by
    intro t ht u hu
    change coord (D (p u)) - coord (D (p t)) = (u-t) • A v
    rw [h (p t) ht (p u) hu,show p u - p t = (u-t) • v by unfold p; module,map_smul]
  have hv : A v ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hD := (hd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have ht : HasDerivAt (fun t => logSharp (E t)) (fderiv ℝ L x v) 0 :=
    hD.congr_of_eventuallyEq ((ho.eventually_mem h₀).mono fun t ht => (he (p t) ht).symm)
  obtain ⟨m,w,_,hf⟩ := median_attained (D (p 0))
  have hi : (0:ℝ) ∈ interior I := by rwa [ho.interior_eq]
  have hder := first_variation ha hi (m := m) (w := w) hf ht.differentiableAt
  have hseg := ha 0 h₀ 1 h₁
  rw [sub_zero] at hseg
  have hs := strict_support (m := m) (w := w) hf hseg one_ne_zero hv (interior_exp ha hi m w)
  rw [one_mul,← ht.unique hder] at hs
  change logSharp (D (p 0)).toGlobal + _ < logSharp (D (p 1)).toGlobal at hs
  rw [h0,h1,← he _ hx,← he _ hy] at hs
  exact hs.le

private theorem strong_gradient (h : affineData D U A) (hU : IsOpen U)
    (hn : ∀ v, ‖A v‖ = ‖v‖)
    (he : ∀ x ∈ U, L x = logSharp (D x).toGlobal)
    (hd : DifferentiableOn ℝ L U) (z : V) (hz : z ∈ U) :
    ∃ S : Set V, IsOpen S ∧ z ∈ S ∧ S ⊆ U ∧ ∃ κ > 0, ∀ x ∈ S, ∀ y ∈ S,
      κ * ‖y-x‖^2 ≤ (fderiv ℝ L y - fderiv ℝ L x) (y-x) := by
  obtain ⟨δ,hδ,κ,hκ,hk⟩ := bare_theorem_6_uniform_curvature (D z)
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU z hz
  let S := Metric.ball z (min r δ)
  have hS : S ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hrU
  refine ⟨S,Metric.isOpen_ball,Metric.mem_ball_self (lt_min hr hδ),hS,κ,hκ,?_⟩
  intro x hx y hy
  by_cases hxy : y = x
  · simp [hxy]
  let m := midpoint ℝ x y
  have hm : m ∈ S := (convex_ball z _).midpoint_mem hx hy
  have hmz : ‖coord (D m) - coord (D z)‖ < δ := by
    rw [h z hz m (hS hm),hn,← dist_eq_norm]
    exact (Metric.mem_ball.mp hm).trans_le (min_le_right _ _)
  let v := y-x
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hs : ‖v‖/2 < δ := by
    have hsum := dist_triangle_right y x z
    rw [dist_eq_norm y x] at hsum
    have h₁ := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have h₂ := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    unfold v
    linarith
  let u := ‖v‖⁻¹ • A v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,hn,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
      inv_mul_cancel₀ hv.ne']
  have hmx : m - x = (1/2:ℝ) • v := by
    unfold m v
    rw [midpoint_eq_smul_add,invOf_eq_inv]
    module
  have hmy : m - y = (-1/2:ℝ) • v := by
    unfold m v
    rw [midpoint_eq_smul_add,invOf_eq_inv]
    module
  have hpy : coord (D y) - coord (D m) = (‖v‖/2) • u := by
    rw [h m (hS hm) y (hS hy),← neg_sub m y,hmy,map_neg,map_smul]
    unfold u
    rw [smul_smul,show ‖v‖/2 * ‖v‖⁻¹ = 1/2 by field_simp]
    module
  have hpx : coord (D x) - coord (D m) = (-(‖v‖/2)) • u := by
    rw [h m (hS hm) x (hS hx),← neg_sub m x,hmx,map_neg,map_smul]
    unfold u
    rw [smul_smul,show -(‖v‖/2) * ‖v‖⁻¹ = -(1/2) by field_simp,neg_smul]
  have hg := hk _ _ _ hmz u hu _ (half_pos hv) hs hpy hpx
  simp only [BareBridge.sharpSWConstant_eq_global_sharp] at hg
  change logSharp (D m).toGlobal + κ * (‖v‖/2)^2 ≤
    (logSharp (D y).toGlobal + logSharp (D x).toGlobal)/2 at hg
  rw [← he _ (hS hm),← he _ (hS hy),← he _ (hS hx)] at hg
  have h₁ := tangent_bound h hU hn he hd (hS hx) (hS hm)
  have h₂ := tangent_bound h hU hn he hd (hS hy) (hS hm)
  rw [hmx,map_smul,smul_eq_mul] at h₁
  rw [hmy,map_smul,smul_eq_mul] at h₂
  change κ * ‖v‖^2 ≤ fderiv ℝ L y v - fderiv ℝ L x v
  linarith

private theorem positive_at {S : Set V} {κ : ℝ} (hS : IsOpen S) (hk : 0 < κ)
    (h : ∀ x ∈ S, ∀ y ∈ S, κ * ‖y-x‖^2 ≤ (fderiv ℝ L y - fderiv ℝ L x) (y-x))
    {x : V} (hx : x ∈ S) (hd : DifferentiableAt ℝ (fderiv ℝ L) x)
    (v : V) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ L) x v v := by
  let p := fun t : ℝ => x + t • v
  let g := fun t : ℝ => fderiv ℝ L (p t) v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h0 : p 0 = x := by simp [p]
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hg : HasDerivAt g (fderiv ℝ (fderiv ℝ L) x v v) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero,g] using
      hh.clm_apply (hasDerivAt_const (0:ℝ) v)
  refine lt_of_lt_of_le (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (le_of_tendsto_of_tendsto tendsto_const_nhds hg.tendsto_slope_zero_right ?_)
  filter_upwards [self_mem_nhdsWithin,(segment_mem hS hx v).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht hpt
  have ht' : 0 < t := ht
  have hc := h x hx (p t) hpt
  rw [show p t - x = t • v by simp [p],norm_smul,Real.norm_of_nonneg ht'.le,
    map_smul,smul_eq_mul] at hc
  change κ * (t * ‖v‖)^2 ≤ t * (g t - fderiv ℝ L x v) at hc
  have hbase : g 0 = fderiv ℝ L x v := by unfold g; rw [h0]
  rw [zero_add,hbase,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ ht']
  apply le_of_mul_le_mul_left _ ht'
  linarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem ae_gradient {S : Set V} {κ : ℝ} (hS : IsOpen S) (hk : 0 < κ)
    (h : ∀ x ∈ S, ∀ y ∈ S, κ * ‖y-x‖^2 ≤ (fderiv ℝ L y - fderiv ℝ L x) (y-x))
    (hc : ContinuousOn (fderiv ℝ L) S) :
    ∀ᵐ x ∂Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ), x ∈ S → DifferentiableAt ℝ (fderiv ℝ L) x := by
  let E := identify V
  let f := E ∘ fderiv ℝ L
  let K : ℝ≥0 := ⟨‖E.symm.toContinuousLinearMap‖ / κ,div_nonneg (norm_nonneg E.symm.toContinuousLinearMap) hk.le⟩
  have hb (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      dist x y ≤ (K:ℝ) * dist (f x) (f y) := by
    rw [dist_eq_norm,dist_eq_norm]
    by_cases hxy : x = y
    · simp [hxy]
    have hxy' := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle := (h y hy x hx).trans ((le_abs_self _).trans
      ((fderiv ℝ L x - fderiv ℝ L y).le_opNorm (x-y)))
    have h₁ : κ * ‖x-y‖ ≤ ‖fderiv ℝ L x - fderiv ℝ L y‖ :=
      le_of_mul_le_mul_right (by rwa [mul_assoc,← sq]) hxy'
    have h₂ := E.symm.toContinuousLinearMap.le_opNorm (f x - f y)
    change ‖E.symm (E (fderiv ℝ L x) - E (fderiv ℝ L y))‖ ≤ _ at h₂
    rw [map_sub,E.symm_apply_apply,E.symm_apply_apply] at h₂
    change _ ≤ ‖E.symm.toContinuousLinearMap‖ / κ * _
    rw [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm _ κ]
    exact h₁.trans h₂
  have hi : InjOn f S := by
    intro x hx y hy he
    have hh := hb x hx y hy
    rw [he,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  let g := Function.invFunOn f S
  have hg : LeftInvOn g f S := hi.leftInvOn_invFunOn
  have hl : LipschitzOnWith K g (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx,hg hy]
    exact hb x hx y hy
  have hh := ae_inverse hS (E.continuous.comp_continuousOn hc) hg hl
  filter_upwards [hh] with x hx hxs
  have hd := E.symm.differentiableAt.comp x (hx hxs)
  have he : E.symm ∘ f = fderiv ℝ L := by funext t; exact E.symm_apply_apply _
  rwa [he] at hd

private theorem ae_affine (h : affineData D U A) (hU : IsOpen U)
    (hn : ∀ v, ‖A v‖ = ‖v‖)
    (he : ∀ x ∈ U, L x = logSharp (D x).toGlobal) :
    ∀ᵐ x ∂Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ), x ∈ U → DifferentiableAt ℝ (fderiv ℝ L) x ∧
      ∀ v ≠ (0:V), 0 < fderiv ℝ (fderiv ℝ L) x v v := by
  have hs : ContDiffOn ℝ 1 L U := (h.smooth_one hU).2.congr he
  have hd := hs.differentiableOn_one
  have hc := hs.continuousOn_fderiv_of_isOpen hU le_rfl
  let P := fun x => DifferentiableAt ℝ (fderiv ℝ L) x ∧
    ∀ v ≠ (0:V), 0 < fderiv ℝ (fderiv ℝ L) x v v
  have hl (z : V) : ∃ S : Set V, z ∈ U → S ∈ 𝓝[U] z ∧ (∀ᵐ x ∂Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ), x ∈ S → P x) := by
    by_cases hz : z ∈ U
    · obtain ⟨S,hS,hz',hSU,κ,hκ,hg⟩ := strong_gradient h hU hn he hd z hz
      refine ⟨S,fun _ => ⟨mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hz'),?_⟩⟩
      filter_upwards [ae_gradient hS hκ hg (hc.mono hSU)] with x hx hxs
      exact ⟨hx hxs,positive_at hS hκ hg hxs (hx hxs)⟩
    exact ⟨∅,fun hz' => (hz hz').elim⟩
  choose S hS using hl
  obtain ⟨T,hT,ht,hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := S) (s := U) (fun z hz => (hS z hz).1)
  have ha : ∀ᵐ x ∂Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ), ∀ z ∈ T, x ∈ S z → P x :=
    (ae_ball_iff ht).mpr fun z hz => (hS z (hT hz)).2
  filter_upwards [ha] with x hx hxu
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hxu)
  exact hx z hz hxz

/-- Full ambient gradient differentiability and positive Fréchet Hessian
almost everywhere in the open four-dimensional region. -/
theorem bare_theorem_6_joint_hessian_ae (e : BareExponents n) :
    ∀ᵐ x : Param ∂Measure.hausdorffMeasure (Module.finrank ℝ Param : ℝ), x ∈ positiveDomain n →
      DifferentiableAt ℝ (fderiv ℝ (logValue n)) x ∧
      ∀ v ≠ (0:Param), 0 < fderiv ℝ (fderiv ℝ (logValue n)) x v v := by
  have he (x : Param) (hx : x ∈ positiveDomain n) : coord (chooseExp e x) = x :=
    coord_choose e hx.1 hx.2.1.le hx.2.2.le
  refine ae_affine (D := chooseExp e) (A := ContinuousLinearMap.id ℝ Param)
    ?_ (positiveDomain_open n) (fun _ => rfl) ?_
  · intro x hx y hy
    rw [he x hx,he y hy]; rfl
  · intro x hx
    exact (congrArg (logValue n) (he x hx).symm).trans (logValue_global _)

/-- The relative measure is two-dimensional here. The ambient almost-everywhere
result alone would give no information on this face. -/
theorem bare_theorem_6_unweighted_hessian_ae (e : BareExponents n) :
    ∀ᵐ x : ℝ × ℝ ∂Measure.hausdorffMeasure (Module.finrank ℝ (ℝ × ℝ) : ℝ), plane x ∈ ambient n →
      DifferentiableAt ℝ (fderiv ℝ (logValue n ∘ plane)) x ∧
      ∀ v ≠ (0:ℝ × ℝ), 0 < fderiv ℝ (fderiv ℝ (logValue n ∘ plane)) x v v := by
  let U := plane ⁻¹' ambient n
  have hu : IsOpen U := (ambient_open _).preimage plane.continuous
  have he (x) (hx : x ∈ U) : coord (chooseExp e (plane x)) = plane x :=
    coord_choose e hx le_rfl le_rfl
  refine ae_affine (D := fun y => chooseExp e (plane y)) (A := plane) ?_ hu ?_ ?_
  · intro x hx y hy
    rw [he x hx,he y hy,map_sub]
  · intro v
    simp [plane_apply,Prod.norm_def]
  · intro x hx
    exact (congrArg (logValue n) (he x hx).symm).trans (logValue_global _)

end LocalCurvature

/-- A three-dimensional face, with either the first or the second weight free. -/
def face (first : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] Param :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  x.prod (y.prod (if first then z.prod 0 else (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod z))

theorem face_apply (first : Bool) (x : ℝ × ℝ × ℝ) :
    face first x = (x.1,x.2.1,if first then x.2.2 else 0,if first then 0 else x.2.2) := by
  cases first <;> rfl

theorem bare_theorem_6_single_face (e : BareExponents n) (first : Bool) :
    let U := (face first ⁻¹' ambient n) ∩ {x | 0 < x.2.2}
    IsOpen U ∧ ContDiffOn ℝ 1 (logValue n ∘ face first) U ∧
    (∀ᵐ x : ℝ × ℝ × ℝ ∂Measure.hausdorffMeasure (Module.finrank ℝ (ℝ × ℝ × ℝ) : ℝ),
      x ∈ U → DifferentiableAt ℝ (fderiv ℝ (logValue n ∘ face first)) x ∧
        ∀ v ≠ (0:ℝ × ℝ × ℝ), 0 < fderiv ℝ (fderiv ℝ (logValue n ∘ face first)) x v v) := by
  intro U
  have hU : IsOpen U := ((ambient_open n).preimage (face first).continuous).inter
    (isOpen_lt continuous_const continuous_snd.snd)
  let D := fun x => chooseExp e (face first x)
  have he (x) (hx : x ∈ U) : coord (D x) = face first x := by
    have hp : 0 < x.2.2 := hx.2
    refine coord_choose e hx.1 ?_ ?_
    · rw [face_apply]
      cases first <;> simp [hp.le]
    · rw [face_apply]
      cases first <;> simp [hp.le]
  have ha : affineData D U (face first) := by
    intro x hx y hy
    rw [he x hx,he y hy,map_sub]
  have hv (x) (hx : x ∈ U) : (logValue n ∘ face first) x = logSharp (D x).toGlobal :=
    (congrArg (logValue n) (he x hx).symm).trans (logValue_global _)
  refine ⟨hU,(ha.smooth_one hU).2.congr hv,ae_affine ha hU ?_ hv⟩
  intro v
  cases first <;> simp [face_apply,Prod.norm_def]

/-! ## The angular operator with varying order

The angular singularity and both one-sided rates can vary independently.
Freeze a slightly more singular angular integrand and slower exponential
rates. The remaining factors are values of analytic curves in the supremum
norm. The angular integration is a fixed bounded bilinear map into L¹.
-/

namespace Lag

open MovingPlanes
open scoped BoundedContinuousFunction

private abbrev Dir (n : ℕ) := Metric.sphere (0 : Space n) 1

private def σ (n : ℕ) : Measure (Dir n) := (volume : Measure (Space n)).toSphere

private def radius (e : Space n) (z : ℝ) (y : Dir n) :=
  ‖e - Real.exp (-|z|) • (y : Space n)‖

private theorem radius_bounds {e : Space n} (he : ‖e‖ = 1) {z : ℝ} (hz : z ≠ 0) (y : Dir n) :
    0 < radius e z y ∧ radius e z y ≤ 2 := by
  have hy : ‖(y : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have ht : Real.exp (-|z|) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr hz))
  have hr : ‖Real.exp (-|z|) • (y : Space n)‖ = Real.exp (-|z|) := by
    rw [norm_smul,hy,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  constructor
  · apply lt_of_lt_of_le _ (norm_sub_norm_le e _)
    rw [he,hr]
    linarith
  · apply le_trans (norm_sub_le _ _) _
    rw [he,hr]
    linarith

private def radialProfile : Decay.Profile ℝ where
  L t := |t|
  cont := continuous_id.abs
  nonneg := abs_nonneg
  proper := tendsto_norm_cocompact_atTop

private def pull (f : C(ℝ,ℝ)) : C₀(ℝ,ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun h => h.toBCF.compContinuous f
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : C₀(ℝ,ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ))
    1 (by
      intro h
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun t =>
        h.toBCF.norm_coe_le_norm (f t))

private def tail (a b : ℝ) : ℝ →ᵇ ℝ :=
  pull ⟨fun z => max (-z) 0,by fun_prop⟩ (radialProfile.curve a) *
    pull ⟨fun z => max z 0,by fun_prop⟩ (radialProfile.curve b)

private theorem tail_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    tail a b z = Real.exp (-b * max z 0 - a * max (-z) 0) := by
  change radialProfile.curve a (max (-z) 0) * radialProfile.curve b (max z 0) = _
  rw [Decay.Profile.curve_apply _ ha,Decay.Profile.curve_apply _ hb,← Real.exp_add]
  simp only [radialProfile,abs_of_nonneg (le_max_right _ (0:ℝ))]
  congr 1
  ring

private def innerRow (e : Space n) (l : ℝ) (h : C₀(ℝ,ℝ)) (z : ℝ) (y : Dir n) :=
  h (Real.log (2 / radius e z y)) * radius e z y ^ (-l)

private def row (e : Space n) (l a b : ℝ) (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) (z : ℝ) :=
  f z * (Real.exp (-b * max z 0 - a * max (-z) 0) * ∫ y, innerRow e l h z y ∂σ n)

private theorem row_meas (e : Space n) (l a b : ℝ) (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) :
    Measurable (row e l a b f h) := by
  have hr : Measurable (fun p : ℝ × Dir n => radius e p.1 p.2) := by
    unfold radius
    fun_prop
  have hm : Measurable (fun p : ℝ × Dir n => innerRow e l h p.1 p.2) :=
    (h.continuous.measurable.comp ((show Measurable (fun _ : ℝ × Dir n => (2:ℝ)) from
      measurable_const).div hr).log).mul (hr.pow_const (-l))
  have ht : Measurable (fun z : ℝ => Real.exp (-b * max z 0 - a * max (-z) 0)) := by fun_prop
  unfold row σ
  exact f.continuous.measurable.mul (ht.mul hm.stronglyMeasurable.integral_prod_right'.measurable)

variable {e : Space n} {l a b : ℝ}

private theorem angular_int (he : ‖e‖ = 1) (l : ℝ) {z : ℝ} (hz : z ≠ 0) :
    Integrable (fun y => radius e z y ^ (-l)) (σ n) := by
  have hc : Continuous (radius e z) := by unfold radius; fun_prop
  have ht := hc.rpow_const (p := -l) (fun y => Or.inl (radius_bounds he hz y).1.ne')
  unfold σ
  exact ht.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem inner_le (e : Space n) (l : ℝ) (h : C₀(ℝ,ℝ)) (z : ℝ) (y : Dir n) :
    ‖innerRow e l h z y‖ ≤ ‖h‖ * radius e z y ^ (-l) := by
  have hp : 0 ≤ radius e z y ^ (-l) := Real.rpow_nonneg (norm_nonneg _) _
  rw [innerRow,norm_mul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (h.toBCF.norm_coe_le_norm _) hp

private theorem inner_int (he : ‖e‖ = 1) (l : ℝ) (h : C₀(ℝ,ℝ)) {z : ℝ} (hz : z ≠ 0) :
    Integrable (innerRow e l h z) (σ n) := by
  have hr : Measurable (radius e z) := by unfold radius; fun_prop
  have hm : Measurable (innerRow e l h z) :=
    (h.continuous.measurable.comp ((show Measurable (fun _ : Dir n => (2:ℝ)) from measurable_const).div hr).log).mul
      (hr.pow_const (-l))
  apply ((angular_int he l hz).const_mul ‖h‖).mono' hm.aestronglyMeasurable
  exact ae_of_all _ (inner_le e l h z)

private theorem dominates (he : ‖e‖ = 1) (l a b : ℝ) (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) :
    ∀ᵐ z, ‖row e l a b f h z‖ ≤ ‖f‖ * ‖h‖ * ‖sphericalLag l a b e z‖ := by
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  have hh := norm_integral_le_of_norm_le ((angular_int he l hz).const_mul ‖h‖)
    (ae_of_all _ (inner_le e l h z))
  rw [integral_const_mul] at hh
  rw [Real.norm_of_nonneg (sphericalLag_nonneg _ _ _ _ _),row,norm_mul,norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans (mul_le_mul (f.norm_coe_le_norm z)
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)) ?_
  unfold sphericalLag angularMass radius σ
  exact le_of_eq (by ring)

section IntegrableLag

variable (he : ‖e‖ = 1) (hi : Integrable (sphericalLag l a b e))

private theorem row_mem (he : ‖e‖ = 1) (hi : Integrable (sphericalLag l a b e))
    (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) : MemLp (row e l a b f h) 1 volume :=
  (memLp_one_iff_integrable.mpr hi).of_le_mul (row_meas _ _ _ _ f h).aestronglyMeasurable
    (dominates he l a b f h)

private def pair (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) : Lp ℝ 1 (volume : Measure ℝ) :=
  (row_mem he hi f h).toLp _

include he hi in
private theorem pair_ae (f : ℝ →ᵇ ℝ) (h : C₀(ℝ,ℝ)) :
    (pair he hi f h : ℝ → ℝ) =ᵐ[volume] row e l a b f h :=
  (row_mem he hi f h).coeFn_toLp

private def bilinear : (ℝ →ᵇ ℝ) →ₗ[ℝ] C₀(ℝ,ℝ) →ₗ[ℝ] Lp ℝ 1 (volume : Measure ℝ) := by
  refine LinearMap.mk₂ ℝ (pair he hi) ?_ ?_ ?_ ?_
  · intro f g h
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (pair he hi f h) (pair he hi g h),pair_ae he hi (f+g) h,
      pair_ae he hi f h,pair_ae he hi g h] with z hadd hh hf hg
    rw [hadd,Pi.add_apply,hh,hf,hg]
    exact add_mul (f z) (g z) _
  · intro c f h
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (pair he hi f h),pair_ae he hi (c • f) h,pair_ae he hi f h]
      with z hs hh hf
    rw [hs,Pi.smul_apply,hh,hf]
    exact mul_assoc c (f z) _
  · intro f h k
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (pair he hi f h) (pair he hi f k),pair_ae he hi f (h+k),
      pair_ae he hi f h,pair_ae he hi f k,volume.ae_ne (0:ℝ)] with z hadd hh hf hk hz
    have ht : innerRow e l (h+k) z = fun y => innerRow e l h z y + innerRow e l k z y :=
      funext fun y => add_mul (h _) (k _) _
    rw [hadd,Pi.add_apply,hh,hf,hk,row,row,row,ht,
      integral_add (inner_int he l h hz) (inner_int he l k hz),mul_add,mul_add]
  · intro c f h
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (pair he hi f h),pair_ae he hi f (c • h),pair_ae he hi f h]
      with z hs hh hf
    have ht : innerRow e l (c • h) z = fun y => c * innerRow e l h z y :=
      funext fun y => mul_assoc c (h _) _
    rw [hs,Pi.smul_apply,hh,hf,row,row,ht,integral_const_mul,smul_eq_mul]
    ring

private def operator : (ℝ →ᵇ ℝ) →L[ℝ] C₀(ℝ,ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) := by
  refine (bilinear he hi).mkContinuous₂ (eLpNorm (sphericalLag l a b e) 1 volume).toReal ?_
  intro f h
  change ‖(row_mem he hi f h).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_one_iff_integrable.mpr hi).2.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (dominates he l a b f h) 1)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at ht
  exact ht.trans_eq (by ring)

end IntegrableLag

private def angular (r : ℝ) := Real.exp (r*Real.log 2) • radialProfile.curve r

private theorem angular_apply {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 2) :
    angular r (Real.log (2/t)) = t ^ r := by
  change Real.exp (r*Real.log 2) * radialProfile.curve r (Real.log (2/t)) = _
  rw [Decay.Profile.curve_apply _ hr,Real.rpow_def_of_pos ht,← Real.exp_add]
  change Real.exp (r*Real.log 2 + -r*|Real.log (2/t)|) = _
  rw [abs_of_nonneg (Real.log_nonneg ((one_le_div ht).mpr ht')),
    Real.log_div (by norm_num) ht.ne']
  congr 1
  ring

/-- A canonical L¹ representative of the lag. -/
def kernelLp (e : Space n) (l a b : ℝ) : Lp ℝ 1 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp (sphericalLag l a b e) 1 volume then h.toLp _ else 0

theorem kernelLp_ae (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < n)
    (ha : 0 < a) (hb : 0 < b) :
    (kernelLp e l a b : ℝ → ℝ) =ᵐ[volume] sphericalLag l a b e := by
  have hh := memLp_one_iff_integrable.mpr (TailsAndChart.spherical_subcritical he hl hn ha hb)
  rw [kernelLp,dite_eq_left hh]
  exact hh.coeFn_toLp

private theorem factorize (he : ‖e‖ = 1) {L u v : ℝ}
    (hi : Integrable (sphericalLag L u v e)) (hl : 0 < l) (hn : l < n)
    (ha : 0 < a) (hb : 0 < b) (hL : l < L) (hu : u < a) (hv : v < b) :
    operator he hi (tail (a-u) (b-v)) (angular (L-l)) = kernelLp e l a b := by
  apply Lp.ext
  filter_upwards [pair_ae he hi (tail (a-u) (b-v)) (angular (L-l)),
    kernelLp_ae he hl hn ha hb,volume.ae_ne (0:ℝ)] with z hx hy hz
  have hrow : innerRow e L (angular (L-l)) z = fun y => radius e z y ^ (-l) := by
    funext y
    obtain ⟨hpos,hup⟩ := radius_bounds he hz y
    rw [innerRow,angular_apply (sub_pos.mpr hL) hpos hup,← Real.rpow_add hpos,
      show L-l + -L = -l by ring]
  refine hx.trans (Eq.trans ?_ hy.symm)
  rw [row,tail_apply (sub_pos.mpr hu) (sub_pos.mpr hv),hrow,← mul_assoc,← Real.exp_add,
    show -(b-v)*max z 0 - (a-u)*max (-z) 0 + (-v*max z 0 - u*max (-z) 0) =
      -b*max z 0 - a*max (-z) 0 by ring]
  rfl

section Parameters

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}

private theorem tail_analytic {a b : V → ℝ} (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (hp : 0 < a x) (hq : 0 < b x) :
    AnalyticAt ℝ (fun y => tail (a y) (b y)) x := by
  let i : C(ℝ,ℝ) := ⟨fun z => max (-z) 0,by fun_prop⟩
  let j : C(ℝ,ℝ) := ⟨fun z => max z 0,by fun_prop⟩
  have h₁ := ((pull i).analyticAt _).comp ((radialProfile.analytic hp).comp ha)
  have h₂ := ((pull j).analyticAt _).comp ((radialProfile.analytic hq).comp hb)
  exact h₁.mul h₂

private theorem angular_analytic {r : V → ℝ} (hr : AnalyticAt ℝ r x) (hp : 0 < r x) :
    AnalyticAt ℝ (fun y => angular (r y)) x :=
  (hr.mul (analyticAt_const (v := Real.log 2))).rexp.smul
    ((radialProfile.analytic hp).comp hr)

/-- Joint analyticity, including the angular exponent in the singular factor. -/
theorem analytic {l a b : V → ℝ} (he : ‖e‖ = 1)
    (hl : AnalyticAt ℝ l x) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hp : 0 < l x) (hn : l x < (n:ℝ)) (hu : 0 < a x) (hv : 0 < b x) :
    AnalyticAt ℝ (fun y => kernelLp e (l y) (a y) (b y)) x := by
  obtain ⟨L,hL,hL'⟩ := exists_between hn
  obtain ⟨u,hu',hu''⟩ := exists_between hu
  obtain ⟨v,hv',hv''⟩ := exists_between hv
  have hi := TailsAndChart.spherical_subcritical he (hp.trans hL) hL' hu' hv'
  have ht := tail_analytic (a := fun y => a y-u) (b := fun y => b y-v)
    (ha.sub analyticAt_const) (hb.sub analyticAt_const) (sub_pos.mpr hu'') (sub_pos.mpr hv'')
  have hg := angular_analytic (r := fun y => L-l y) (analyticAt_const.sub hl) (sub_pos.mpr hL)
  refine (((operator he hi).analyticAt_bilinear _).comp (ht.prod hg)).congr ?_
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hp),
    hl.continuousAt.eventually (gt_mem_nhds hL),ha.continuousAt.eventually (lt_mem_nhds hu''),
    hb.continuousAt.eventually (lt_mem_nhds hv'')] with y h₁ h₂ h₃ h₄
  exact factorize he hi h₁ (lt_trans h₂ hL') (lt_trans hu' h₃) (lt_trans hv' h₄) h₂ h₃ h₄

end Parameters

/-- The two lag rates and the angular exponent are functions of the original
four affine coordinates. Subtracting a common rate corresponds to the fixed
exponential weight on the cylinder. -/
def weightedKernel (n : ℕ) (ε : ℝ) (y : Param) :=
  kernelLp (SecantSpectrum.standardPole n) ((n:ℝ) - order n y)
    ((n:ℝ)*(1-y.1)-y.2.2.1-ε) ((n:ℝ)*(1-y.2.1)-y.2.2.2-ε)

theorem weighted_analytic (d : BareExponents n) {ε : ℝ}
    (ha : ε < d.a - d.β) (hb : ε < d.b - d.γ) :
    AnalyticAt ℝ (weightedKernel n ε) (coord d) ∧
    (weightedKernel n ε (coord d) : ℝ → ℝ) =ᵐ[volume] fun z =>
      Real.exp (ε*|z|) * (Unconditional.cylOfExponents d.toGlobal).G z := by
  let q := coord d
  have he := SecantSpectrum.standardPole_unit d.hn
  have hn := sub_pos.mpr d.hα_lt
  have hl := sub_lt_self (n:ℝ) d.hα_pos
  have h₁ : AnalyticAt ℝ (fun y : Param => y.1) q :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).analyticAt q
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).analyticAt q
  have h₃ := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt _).comp h₂
  have h₄ := ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).analyticAt _).comp h₂
  have h₅ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp h₄
  have h₆ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp h₄
  have hord : AnalyticAt ℝ (order n) q :=
    ((analyticAt_const.mul ((h₁.add h₃).sub analyticAt_const)).add h₅).add h₆
  constructor
  · unfold weightedKernel
    refine analytic he (analyticAt_const.sub hord)
      (((analyticAt_const.mul (analyticAt_const.sub h₁)).sub h₅).sub analyticAt_const)
      (((analyticAt_const.mul (analyticAt_const.sub h₃)).sub h₆).sub analyticAt_const) ?_ ?_ ?_ ?_
    · rwa [order_coord]
    · rwa [order_coord]
    · simpa only [coord,d.a_eq] using sub_pos.mpr ha
    · simpa only [coord,d.b_eq] using sub_pos.mpr hb
  · unfold weightedKernel
    rw [order_coord,coord]
    dsimp only
    rw [← d.a_eq,← d.b_eq]
    refine (kernelLp_ae he hn hl (sub_pos.mpr ha) (sub_pos.mpr hb)).trans ?_
    refine ae_of_all _ fun z => ?_
    change sphericalLag _ _ _ _ z =
      Real.exp (ε*|z|) * sphericalLag ((n:ℝ) - d.α) (d.a - d.β) (d.b - d.γ) _ z
    rw [sphericalLag,sphericalLag,← mul_assoc,← Real.exp_add]
    congr 2
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz)]
      ring
    · rw [abs_of_nonpos hz,max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
      ring

/-- A single weight and a single ambient analytic extension, also at the
boundary faces and the tail resonances. -/
theorem local_analytic_kernel (d : BareExponents n) :
    ∃ ε > 0, ∃ U : Set Param, IsOpen U ∧ coord d ∈ U ∧
      AnalyticOnNhd ℝ (weightedKernel n ε) U ∧ ContDiffOn ℝ ∞ (weightedKernel n ε) U ∧
      ∀ y : BareExponents n, coord y ∈ U →
        (weightedKernel n ε (coord y) : ℝ → ℝ) =ᵐ[volume] fun z =>
          Real.exp (ε*|z|) * (Unconditional.cylOfExponents y.toGlobal).G z := by
  have h₁ : 0 < d.a - d.β := by rw [d.a_eq]; exact sub_pos.mpr d.hβ_lt
  have h₂ : 0 < d.b - d.γ := by rw [d.b_eq]; exact sub_pos.mpr d.hγ_lt
  obtain ⟨ε,hε,hr⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hr
  have hf := (weighted_analytic d ha hb).1.eventually_analyticAt
  let S := {x : Param | ε < (n:ℝ)*(1-x.1)-x.2.2.1 ∧ ε < (n:ℝ)*(1-x.2.1)-x.2.2.2}
  have ho : IsOpen S := by
    unfold S
    simp only [ofPred_and]
    exact IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt continuous_const (by fun_prop))
  have hs : coord d ∈ S := by
    change ε < (n:ℝ)*(1-1/d.p)-d.β ∧ ε < (n:ℝ)*(1-1/d.q)-d.γ
    rw [← d.a_eq,← d.b_eq]
    exact ⟨ha,hb⟩
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hs) hf)
  have hg : AnalyticOnNhd ℝ (weightedKernel n ε) U := fun _ hy => (hU hy).2
  refine ⟨ε,hε,U,hu,hx,hg,hg.contDiffOn hu.uniqueDiffOn,?_⟩
  intro y hy
  have h := (hU hy).1
  change ε < (n:ℝ)*(1-1/y.p)-y.β ∧ ε < (n:ℝ)*(1-1/y.q)-y.γ at h
  rw [← y.a_eq,← y.b_eq] at h
  exact (weighted_analytic y h.1 h.2).2

end Lag

/-! ## Foundational dependencies -/

#print axioms Param
#print axioms order
#print axioms coord
#print axioms clearEnds
#print axioms order_coord
#print axioms coord_injective
#print axioms ambient
#print axioms ambient_open
#print axioms coord_mem
#print axioms realize
#print axioms logValue
#print axioms logValue_coord
#print axioms logValue_global
#print axioms along_iff
#print axioms kernel
#print axioms value
#print axioms int_kernel
#print axioms value_le
#print axioms shift
#print axioms side
#print axioms side_mul
#print axioms edge_mul
#print axioms step
#print axioms step_mul
#print axioms corner
#print axioms corners
#print axioms corner_majorizes
#print axioms majorant
#print axioms compare_values
#print axioms kernel_limit
#print axioms value_limit
#print axioms sharp_limit
#print axioms sharp_global_limit
#print axioms logValue_continuous
#print axioms positive_inputs
#print axioms density_exists
#print axioms radial_input
#print axioms power_input
#print axioms medianPair
#print axioms median_attained
#print axioms to_ae
#print axioms transfer
#print axioms log_input_limit
#print axioms compact_densities
#print axioms exp_square
#print axioms gap
#print axioms sec
#print axioms prob
#print axioms prob_integral
#print axioms prob_exp
#print axioms cost
#print axioms cost_bound
#print axioms cost_integral
#print axioms cost_to_zero
#print axioms sq_control
#print axioms slope_limit
#print axioms no_flat_sequence
#print axioms bare_theorem_6_uniform_curvature
#print axioms ray
#print axioms ray_hasDeriv
#print axioms ray_lim
#print axioms ray_in
#print axioms inward
#print axioms inward_gap
#print axioms ray_first
#print axioms ray_second
#print axioms hessian_of_extension
#print axioms extremal_of_value
#print axioms same_orbit
#print axioms change_power
#print axioms pairing_shift
#print axioms same_value
#print axioms l1_of_logs
#print axioms power_distance
#print axioms lp_of_logs
#print axioms fixed_value_limit
#print axioms affineData
#print axioms segment_mem
#print axioms affineData.along
#print axioms affineData.weight
#print axioms affineData.cont
#print axioms affineData.moments
#print axioms affineData.differential
#print axioms affineData.test
#print axioms affineData.upper
#print axioms support_derivative
#print axioms affineData.smooth_one
#print axioms bare_theorem_6_affine_C1
#print axioms positiveDomain
#print axioms positiveDomain_open
#print axioms chooseExp
#print axioms coord_choose
#print axioms bare_theorem_6_joint_C1
#print axioms plane
#print axioms plane_apply
#print axioms bare_theorem_6_unweighted_C1
#print axioms Diagonal.bracket
#print axioms Diagonal.bracket_pos
#print axioms Diagonal.bracket_integrable
#print axioms Diagonal.bracket_mass
#print axioms Diagonal.invert_integral
#print axioms Diagonal.complete_square
#print axioms Diagonal.cancel_powers
#print axioms Diagonal.bubble_integral
#print axioms Diagonal.mass₀
#print axioms Diagonal.rowMass
#print axioms Diagonal.left
#print axioms Diagonal.right
#print axioms Diagonal.amplitude
#print axioms Diagonal.U
#print axioms Diagonal.F
#print axioms Diagonal.mass₀_pos
#print axioms Diagonal.rowMass_pos
#print axioms Diagonal.amplitude_pos
#print axioms Diagonal.U_pos
#print axioms Diagonal.F_pos
#print axioms Diagonal.diag_relations
#print axioms Diagonal.power_U
#print axioms Diagonal.energy_U
#print axioms Diagonal.energy_int
#print axioms Diagonal.unit_row
#print axioms Diagonal.solves
#print axioms Diagonal.classified
#print axioms Diagonal.sharp_energy
#print axioms Diagonal.sharp_formula
#print axioms Diagonal.rho
#print axioms Diagonal.input_F
#print axioms Diagonal.inputs_F
#print axioms Diagonal.attains
#print axioms Diagonal.extremal
#print axioms Diagonal.normalized
#print axioms Diagonal.family
#print axioms Diagonal.family_spec
#print axioms Diagonal.family_eq
#print axioms Diagonal.velocity
#print axioms Diagonal.affine
#print axioms Diagonal.sharp
#print axioms Diagonal.sharp_pos
#print axioms Diagonal.analytic_sharp
#print axioms Diagonal.analytic_log
#print axioms Diagonal.hess_one
#print axioms Diagonal.positive_hessian
#print axioms Diagonal.analytic_power
#print axioms Diagonal.analytic_left
#print axioms Diagonal.analytic_right
#print axioms Diagonal.analytic_rowMass
#print axioms Diagonal.analytic_amplitude
#print axioms Decay.point
#print axioms Decay.factor
#print axioms Decay.factor_bound
#print axioms Decay.Profile
#print axioms Decay.Profile.mk
#print axioms Decay.Profile.L
#print axioms Decay.Profile.cont
#print axioms Decay.Profile.nonneg
#print axioms Decay.Profile.proper
#print axioms Decay.Profile.vanish
#print axioms Decay.Profile.curve
#print axioms Decay.Profile.curve_apply
#print axioms Decay.Profile.coeff
#print axioms Decay.Profile.coeff_le
#print axioms Decay.Profile.series
#print axioms Decay.Profile.eval_sum
#print axioms Decay.Profile.analytic
#print axioms Diagonal.measure_inversion
#print axioms Diagonal.median_one
#print axioms Diagonal.physical
#print axioms Diagonal.physical_apply
#print axioms Diagonal.inputAmplitude
#print axioms Diagonal.physicalU
#print axioms Diagonal.physicalF
#print axioms Diagonal.physicalU_apply
#print axioms Diagonal.physicalF_apply
#print axioms Diagonal.analytic_inputAmplitude
#print axioms Diagonal.analytic_physicalU
#print axioms Diagonal.analytic_physicalF
#print axioms Diagonal.dominates
#print axioms Diagonal.multiplies
#print axioms Diagonal.multiplier
#print axioms Diagonal.multiplier_ae
#print axioms Diagonal.mem_bracket
#print axioms Diagonal.lift_lp
#print axioms Diagonal.physical_regular
#print axioms Diagonal.logSum
#print axioms Diagonal.logSum_lower
#print axioms Diagonal.logSum_cont
#print axioms Diagonal.cylinderProfile
#print axioms Diagonal.weightedProfile
#print axioms Diagonal.cylinder
#print axioms Diagonal.weighted
#print axioms Diagonal.field
#print axioms Diagonal.weighted_apply
#print axioms Diagonal.cylinder_eq
#print axioms Diagonal.median_zero
#print axioms Diagonal.multiplyC₀
#print axioms Diagonal.field_analytic
#print axioms Diagonal.no_resonance
#print axioms bare_theorem_6_diagonal
#print axioms ae_inverse
#print axioms identify
#print axioms tangent_bound
#print axioms strong_gradient
#print axioms positive_at
#print axioms ae_gradient
#print axioms ae_affine
#print axioms bare_theorem_6_joint_hessian_ae
#print axioms bare_theorem_6_unweighted_hessian_ae
#print axioms face
#print axioms face_apply
#print axioms bare_theorem_6_single_face

#print axioms Lag.Dir
#print axioms Lag.σ
#print axioms Lag.radius
#print axioms Lag.radius_bounds
#print axioms Lag.radialProfile
#print axioms Lag.pull
#print axioms Lag.tail
#print axioms Lag.tail_apply
#print axioms Lag.innerRow
#print axioms Lag.row
#print axioms Lag.row_meas
#print axioms Lag.angular_int
#print axioms Lag.inner_le
#print axioms Lag.inner_int
#print axioms Lag.dominates
#print axioms Lag.row_mem
#print axioms Lag.pair
#print axioms Lag.pair_ae
#print axioms Lag.bilinear
#print axioms Lag.operator
#print axioms Lag.angular
#print axioms Lag.angular_apply
#print axioms Lag.kernelLp
#print axioms Lag.kernelLp_ae
#print axioms Lag.factorize
#print axioms Lag.tail_analytic
#print axioms Lag.angular_analytic
#print axioms Lag.analytic
#print axioms Lag.weightedKernel
#print axioms Lag.weighted_analytic
#print axioms Lag.local_analytic_kernel

end HlsLean.SmoothAnalytic
