import HlsLean.Foundations.SmallWeightAndStrip
import HlsLean.Foundations.BareSurfaceExtras
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Theorem 3(ii). The unweighted sublinear strip

* `bare_theorem_3ii_energy_index` gives two uniform bounds on a compact arc.
* `bare_theorem_3ii_varying_compactness` gives a common normalization for both
  fields and convergence in C₀, energy and operator norm, retaining the index bound.
* `bare_theorem_3ii_open_sublinear_strip` gives a single width for every
  compact interval of orders, without an index hypothesis.

We orient the smaller exponent to the right. On a bounded energy sublevel,
the crossing estimates give uniform control of the tails in the energy
median gauge. Convergence of the series for the spherical kernel and the
two exponential tilts gives operator convergence even when Q < 1.

For classification we first translate to a fixed low level of the first
field. At Q = 1 the limiting equation is a scalar convolution with an even,
strictly decreasing kernel on the positive half-line. Reflection and the
integral of the translation defect rule out a nondecaying right tail.
A dip after the crossing bounds the energies along a subsequence. Restoring
the median now lets us pass the spectral obstruction to the linear endpoint,
where classification and the strict third-mode gap give a contradiction.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal ZeroAtInfty RealInnerProductSpace InnerProduct NNReal

namespace HlsLean.Thm3iiStrip
open Bare
namespace Proof
open SmallWeightAndStrip EdgeExtraction EdgeExtraction.SegmentProof LeftEdge
variable {n : ℕ}

section

/-! ## Convergence of the spherical series and its integrable majorants -/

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

private structure Data (n : ℕ) extends BareExponents n where
  uw : IsUnweightedSymmetric toBareExponents
  low : α < 2
  small : toBareExponents.Q ≤ 1

private abbrev Data.e (d : Data n) := d.toBareExponents
private abbrev Data.G (d : Data n) := lag n d.α d.a d.b (area n)
private abbrev Data.S (d : Data n) := Sol n d.α d.a d.b (area n) d.P d.Q
private abbrev Data.H (d : Data n) := Crossing n d.α d.a d.b (area n) d.P d.Q

private theorem Data.st (d : Data n) : Strip n d.α d.a d.b (area n) d.P d.Q :=
  (sublinear_data d.e.toGlobal d.uw.1 d.uw.2 d.low d.small).1

private theorem Data.sol (d : Data n) {x : Pair} (h : normalized d.e x) : d.S x.1 x.2 :=
  (sublinear_data d.e.toGlobal d.uw.1 d.uw.2 d.low d.small).2 _ ((normalized_iff d.uw d.low).mp h)

private theorem Data.big (d : Data n) : 1 < d.P :=
  lt_of_lt_of_le d.st.pq (mul_le_of_le_one_right d.st.p.le d.small)

private theorem Data.balance (d : Data n) : d.a + d.b = (n : ℝ) - d.α := by
  have i := (Riesz.steinWeiss d.e.toGlobal.admissible).sumAB
  rw [show d.e.toGlobal.β = 0 from d.uw.1,show d.e.toGlobal.γ = 0 from d.uw.2,
    sub_zero,sub_zero] at i
  exact i

private structure Conv (D : ℕ → Data n) (d : Data n) : Prop where
  ord : Tendsto (fun i => (D i).α) atTop (𝓝 d.α)
  p : Tendsto (fun i => (D i).P) atTop (𝓝 d.P)
  q : Tendsto (fun i => (D i).Q) atTop (𝓝 d.Q)

variable {D : ℕ → Data n} {d : Data n}

private theorem Conv.sub (L : Conv D d) {φ : ℕ → ℕ} (m : StrictMono φ) : Conv (D ∘ φ) d :=
  ⟨L.ord.comp m.tendsto_atTop,L.p.comp m.tendsto_atTop,L.q.comp m.tendsto_atTop⟩

private theorem Conv.a (L : Conv D d) : Tendsto (fun i => (D i).a) atTop (𝓝 d.a) :=
  tendsto_const_nhds.div (L.p.add_const 1) (add_pos d.st.p zero_lt_one).ne'

private theorem Conv.b (L : Conv D d) : Tendsto (fun i => (D i).b) atTop (𝓝 d.b) :=
  tendsto_const_nhds.div (L.q.add_const 1) (add_pos d.st.q zero_lt_one).ne'

variable {α a b : ℝ}

private theorem upper {f : ℕ → ℝ} {x : ℝ} (l : Tendsto f atTop (𝓝 x)) :
    ∃ B ≥ (1:ℝ), ∀ i, f i ≤ B := by
  obtain ⟨C,h⟩ := l.bddAbove_range
  exact ⟨max 1 C,le_max_left _ _,fun i => le_max_of_le_right (h (mem_range_self i))⟩

private theorem lower {f : ℕ → ℝ} {x : ℝ} (l : Tendsto f atTop (𝓝 x)) (p : 0 < x)
    (q : ∀ i, 0 < f i) : ∃ c > 0, ∀ i, c ≤ f i := by
  obtain ⟨B,h,k⟩ := upper (l.inv₀ p.ne')
  refine ⟨B⁻¹,inv_pos.mpr (zero_lt_one.trans_le h),fun i => ?_⟩
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (q i)) (k i)

private theorem poch_le {x y : ℝ} (hx : 0 ≤ x) (hle : x ≤ y) (j : ℕ) :
    0 ≤ (ascPochhammer ℝ j).eval x ∧
      (ascPochhammer ℝ j).eval x ≤ (ascPochhammer ℝ j).eval y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact ⟨mul_nonneg ih.1 (by positivity),
      mul_le_mul ih.2 (by gcongr) (by positivity) (ih.1.trans ih.2)⟩

private theorem positive_lag (p : 0 < α) (q : α < min 2 (n:ℝ)) (a b z : ℝ) :
    0 ≤ seriesLag n α a b z := by
  by_cases h : z = 0
  · simp [seriesLag,Compactness.cylG0,h]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right h]
  exact mul_nonneg (exp_pos _).le (Riesz.omega_pos p q.le
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr h))⟩).le

private theorem smaller_lag {β ρ : ℝ} (hb : 0 < β) (ha : β ≤ α) (ho : α < min 2 (n:ℝ))
    (u : ρ ≤ a) (v : ρ ≤ b) (z : ℝ) :
    seriesLag n α a b z ≤ seriesLag n β ρ ρ z := by
  by_cases h : z = 0
  · simp [seriesLag,Compactness.cylG0,h]
  have hr : exp (-|z|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr h))⟩
  simp only [seriesLag,Compactness.cylG0,ite_eq_right h]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (Riesz.omega_pos (hb.trans_le ha) ho.le hr).le
    (exp_pos _).le
  · linarith [mul_le_mul_of_nonneg_right u (le_max_right z 0),
      mul_le_mul_of_nonneg_right v (le_max_right (-z) 0)]
  simp only [Riesz.omegaSer,Real.one_rpow,one_mul]
  refine (Riesz.series_summable (hb.trans_le ha) ho.le hr).tsum_le_tsum ?_
    (Riesz.series_summable hb (ha.trans ho.le) hr)
  intro j
  obtain ⟨ht,hn⟩ := lt_min_iff.mp ho
  have f := poch_le (x := ((n:ℝ)-α)/2) (y := ((n:ℝ)-β)/2) (by linarith) (by linarith) j
  have g := poch_le (x := 1-α/2) (y := 1-β/2) (by linarith) (by linarith) j
  have k := (poch_le (x := (n:ℝ)/2) (by positivity) le_rfl j).1
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul f.2 g.2 g.1 (f.1.trans f.2)) (mul_nonneg k (Nat.cast_nonneg _))) (by positivity)

private theorem sum_limit {A : ℕ → ℝ} (la : Tendsto A atTop (𝓝 α))
    (hp : ∀ i, 0 < A i) (ho : ∀ i, A i < min 2 (n:ℝ)) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun i => Riesz.omegaSer n (A i) r 1) atTop (𝓝 (Riesz.omegaSer n α r 1)) := by
  simp only [Riesz.omegaSer,Real.one_rpow,one_mul]
  have hs : Summable (fun j : ℕ => (r^2)^j) :=
    summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [hr.1,hr.2])
  apply tendsto_tsum_of_dominated_convergence hs
  · intro j
    have p : Continuous (fun x => Riesz.term n x r 1 j) := by
      unfold Riesz.term Riesz.a_j
      simp only [div_eq_mul_inv]
      fun_prop
    exact (p.tendsto _).comp la
  refine Eventually.of_forall fun i j => ?_
  have e := Riesz.a_mem (hp i) (ho i).le j
  rw [Riesz.term,div_one,pow_mul,Real.norm_of_nonneg (mul_nonneg e.1 (by positivity))]
  exact mul_le_of_le_one_left (by positivity) e.2

private theorem lag_limit (L : Conv D d) {a b : ℝ} {A B : ℕ → ℝ}
    (u : Tendsto A atTop (𝓝 a)) (v : Tendsto B atTop (𝓝 b)) (z : ℝ) :
    Tendsto (fun i => seriesLag n (D i).α (A i) (B i) z) atTop (𝓝 (seriesLag n d.α a b z)) := by
  by_cases h : z = 0
  · simp [seriesLag,Compactness.cylG0,h]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right h]
  exact (Real.continuous_exp.continuousAt.tendsto.comp ((u.neg.mul_const (max z 0)).sub (v.mul_const (max (-z) 0)))).mul
    (sum_limit L.ord (fun i => (D i).st.hp) (fun i => (D i).st.ho)
      ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr h))⟩)

private theorem Conv.gl (L : Conv D d) (z : ℝ) :
    Tendsto (fun i => (D i).G z) atTop (𝓝 (d.G z)) :=
  (lag_limit L L.b L.a z).const_mul _

private theorem Conv.envelope (L : Conv D d) {A B : ℕ → ℝ}
    (u : Tendsto A atTop (𝓝 a)) (v : Tendsto B atTop (𝓝 b)) (pa : 0 < a) (pb : 0 < b)
    (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w ∧ (∀ z, 0 ≤ w z) ∧
      ∀ i z, ‖seriesLag n (D i).α (A i) (B i) z‖ ≤ w z := by
  obtain ⟨r,pr,ur⟩ := lower u pa ha
  obtain ⟨s,ps,vs⟩ := lower v pb hb
  obtain ⟨β,pβ,hβ⟩ := lower L.ord d.st.hp (fun i => (D i).st.hp)
  have hs := (hβ 0).trans_lt (D 0).st.ho
  have p := lt_min pr ps
  refine ⟨_,seriesLag_measurable _ _ (min r s) (min r s),lag_int pβ hs p p,
    positive_lag pβ hs _ _,fun i z => ?_⟩
  rw [Real.norm_of_nonneg (positive_lag (D i).st.hp (D i).st.ho _ _ _)]
  exact smaller_lag pβ (hβ i) (D i).st.ho (min_le_of_left_le (ur i)) (min_le_of_right_le (vs i)) z

private theorem Conv.dom (L : Conv D d) :
    ∃ w : ℝ → ℝ, Integrable w ∧ ∀ i z, ‖(D i).G z‖ ≤ w z := by
  obtain ⟨w,_,h,_,g⟩ := L.envelope L.b L.a d.st.hb d.st.ha (fun i => (D i).st.hb)
    (fun i => (D i).st.ha)
  refine ⟨_,h.const_mul ‖area n‖,fun i z => ?_⟩
  rw [Data.G,lag,norm_mul]
  exact mul_le_mul_of_nonneg_left (g i z) (norm_nonneg _)

private theorem Conv.factor (L : Conv D d) {A B W : ℕ → ℝ} {v : ℝ}
    (la : Tendsto A atTop (𝓝 a)) (lb : Tendsto B atTop (𝓝 b)) (lw : Tendsto W atTop (𝓝 v))
    (pa : 0 < a) (pb : 0 < b) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i) :
    Tendsto (fun i => radialFactor n (D i).α (A i) (B i) (W i)) atTop
      (𝓝 (radialFactor n d.α a b v)) := by
  obtain ⟨w,_,iw,pw,g⟩ := L.envelope la lb pa pb ha hb
  have i : Tendsto (fun j => ∫ z, localLag n (D j).α (A j) (B j) z) atTop
      (𝓝 (∫ z, localLag n d.α a b z)) := by
    refine tendsto_integral_of_dominated_convergence w
      (fun j => ((seriesLag_measurable _ _ _ _).indicator measurableSet_Ioo).aestronglyMeasurable)
      iw (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (g j z)
    by_cases h : z ∈ Ioo (-1:ℝ) 1
    · simpa only [localLag,indicator_of_mem h] using lag_limit L la lb z
    simp [localLag,indicator_of_notMem h]
  exact (sum_limit L.ord (fun j => (D j).st.hp) (fun j => (D j).st.ho)
    ⟨exp_pos _,exp_lt_one_iff.mpr (by norm_num)⟩).add
    (((Real.continuous_exp.continuousAt.tendsto.comp (lw.const_mul 2)).mul ((la.add lw).mul (Real.continuous_exp.continuousAt.tendsto.comp la))).mul i)

private theorem Conv.fa (L : Conv D d) :
    Tendsto (fun i => radialFactor n (D i).α (D i).a (D i).b ((D i).a*(D i).P))
      atTop (𝓝 (radialFactor n d.α d.a d.b (d.a*d.P))) :=
  L.factor L.a L.b (L.a.mul L.p) d.st.ha d.st.hb (fun i => (D i).st.ha) (fun i => (D i).st.hb)

private theorem Conv.fb (L : Conv D d) :
    Tendsto (fun i => radialFactor n (D i).α (D i).b (D i).a ((D i).b*(D i).Q))
      atTop (𝓝 (radialFactor n d.α d.b d.a (d.b*d.Q))) :=
  L.factor L.b L.a (L.b.mul L.q) d.st.hb d.st.ha (fun i => (D i).st.hb) (fun i => (D i).st.ha)

private theorem cap_limit {P Q : ℕ → ℝ} {p q : ℝ} (w : 0 < area n / n) (u : Tendsto P atTop (𝓝 p))
    (v : Tendsto Q atTop (𝓝 q)) (g : 1 < p*q) :
    Tendsto (fun i => cap n (area n) (P i) (Q i)) atTop (𝓝 (cap n (area n) p q)) :=
  (tendsto_const_nhds.mul (tendsto_const_nhds.rpow v (Or.inl w.ne'))).rpow
    (tendsto_const_nhds.div ((u.mul v).sub_const 1) (sub_pos.mpr g).ne' |>.neg)
    (Or.inl (mul_pos w (rpow_pos_of_pos w _)).ne')

private abbrev Data.U (d : Data n) := cap n (area n) d.P d.Q
private abbrev Data.V (d : Data n) := cap n (area n) d.Q d.P

private theorem Conv.cu (L : Conv D d) : Tendsto (fun i => (D i).U) atTop (𝓝 d.U) :=
  cap_limit d.st.coeff L.p L.q d.st.pq

private theorem Conv.cv (L : Conv D d) : Tendsto (fun i => (D i).V) atTop (𝓝 d.V) :=
  cap_limit d.st.coeff L.q L.p (by rw [mul_comm]; exact d.st.pq)

end

section

/-! ## Uniform constants for the two alternatives on a sublevel

Here the inequalities in the component argument of LeftEdge are retained
explicitly. This permits a single choice for a whole convergent sequence.
-/
section Cross
variable {P Q R c K u v N L a δ : ℝ}

private theorem power_sum_bound (hc : 0 < c) (hq : 0 < Q)
    (hu : 0 < u) (hl : 0 < L) (hv : 0 < v) (b : v ≤ c * (L + u ^ R)) :
    v ^ Q ≤ (2*c)^Q * (L^Q + u^(R*Q)) := by
  rw [Real.rpow_mul hu.le]
  rcases le_total L (u^R) with h | h
  · have e : v ≤ 2*c * u^R := by nlinarith
    have p := Real.rpow_le_rpow hv.le e hq.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at p
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have e : v ≤ 2*c * L := by nlinarith
    have p := Real.rpow_le_rpow hv.le e hq.le
    rw [Real.mul_rpow (by positivity) hl.le] at p
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

private def Fits (a P Q R c K δ : ℝ) : Prop :=
  4 * valleyConstant c Q ≤ K ∧ 2 / a ≤ K ∧
  4 * valleyConstant c Q * δ^(R*Q-1) < 1 ∧ K^(1+Q) * δ^(P*Q-1) < 1 ∧
  (2+a)*c*(2*c)^Q * (K^Q * δ^(P*Q-1) + δ^(R*Q-1)) < a

private theorem fits_down (hc : 0 < c) (ha : 0 < a) (_hq : 0 < Q)
    (hpq : 1 < P*Q) (hr : 1 < R*Q) (l : Fits a P Q R c K δ) (p : 0 < u) (h : u ≤ δ) :
    (4 * valleyConstant c Q * u^(R*Q-1) < 1 ∧ K^(1+Q) * u^(P*Q-1) < 1) ∧
    (2+a)*c*(2*c)^Q * (K^Q * u^(P*Q-1) + u^(R*Q-1)) < a := by
  have hc' : 0 < valleyConstant c Q := by unfold valleyConstant; positivity
  have hk := (show 0 < 4 * valleyConstant c Q by positivity).trans_le l.1
  have i := Real.rpow_le_rpow p.le h (sub_pos.mpr hr).le
  have j := Real.rpow_le_rpow p.le h (sub_pos.mpr hpq).le
  exact ⟨⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left i (by positivity)) l.2.2.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left j (by positivity)) l.2.2.2.1⟩,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left j (by positivity)) i) (by positivity)) l.2.2.2.2⟩

private theorem component_fixed (hc : 0 < c) (ha : 0 < a) (hq : 0 < Q)
    (hpq : 1 < P*Q) (hr : 1 < R*Q) (ex : R*(Q+1) = P+1)
    (low : Fits a P Q R c K δ) :
    ∀ (S : Set ℝ) (u v L N : ℝ → ℝ),
      IsPreconnected S → Continuous u → Continuous L →
      (∀ t ∈ S, 0 < u t ∧ u t ≤ δ ∧ 0 < v t ∧ 0 < L t ∧
        L t * N t ≤ c * (u t ^ (P+1) + v t ^ (Q+1)) ∧
        v t ≤ c * (L t + u t ^ R) ∧ u t ≤ c * (N t + v t ^ Q) ∧
        HasDerivAt L (u t ^ P - a * L t) t ∧ HasDerivAt N (a * N t - v t ^ Q) t) →
      (∀ t ∈ S, u t ≤ K * L t ^ Q ∧ K * u t ^ P < L t ∧ deriv L t ≤ -(a/2) * L t) ∨
      (∀ t ∈ S, L t ≤ K * u t ^ P ∧ K * L t ^ Q < u t ∧ a/2 * N t ≤ deriv N t) := by
  let d := valleyConstant c Q
  have hk : 4*d ≤ K := low.1
  have kp : 0 < K := (show 0 < 4*d by unfold d valleyConstant; positivity).trans_le hk
  have ka : 2 ≤ K * a := (div_le_iff₀ ha).mp low.2.1
  let E := (2*c)^Q
  have ep : 0 < E := by unfold E; positivity
  intro S u v L N hs cu cl h
  let A := {t | u t ≤ K * L t ^ Q}
  let B := {t | L t ≤ K * u t ^ P}
  have p : 0 < P := pos_of_mul_pos_left (by linarith : 0 < P*Q) hq.le
  have ca : IsClosed A := isClosed_le cu
    (continuous_const.mul ((Real.continuous_rpow_const hq.le).comp cl))
  have cb : IsClosed B := isClosed_le cl
    (continuous_const.mul ((Real.continuous_rpow_const p.le).comp cu))
  have lo (t) (ht : t ∈ S) := fits_down (a:=a) hc ha hq hpq hr low (h t ht).1 (h t ht).2.1
  have cover : S ⊆ A ∪ B := by
    intro t ht
    obtain ⟨hu,_,hv,hl,cut,b,e,_⟩ := h t ht
    have sm : 4*d * u t ^ (R*Q) ≤ u t := by
      have w := (lo t ht).1.1
      rw [Real.rpow_sub_one hu.ne',← mul_div_assoc,div_lt_iff₀ hu,one_mul] at w
      exact w.le
    exact valley_choice hk hu hl sm (valley_reduce hc hq hu hl hv ex cut b e)
  have dis (t) (ht : t ∈ S) (x : t ∈ A) (y : t ∈ B) : False :=
    valley_exclusive kp (h t ht).1 (h t ht).2.2.2.1 hq (lo t ht).1.2 x y
  have empty : S ∩ (A ∩ B) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun t ht => dis t ht.1 ht.2.1 ht.2.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs A B ca cb cover empty with hA | hB
  · left
    intro t ht
    obtain ⟨hu,_,_,_,_,_,_,dl,_⟩ := h t ht
    have gt : K * u t ^ P < L t := lt_of_not_ge (dis t ht (hA ht))
    refine ⟨hA ht,gt,?_⟩
    rw [dl.deriv]
    nlinarith only [mul_le_mul_of_nonneg_right ka (Real.rpow_pos_of_pos hu P).le,
      mul_lt_mul_of_pos_left gt ha]
  · right
    intro t ht
    obtain ⟨hu,_,hv,hl,_,b,e,_,dn⟩ := h t ht
    refine ⟨hB ht,lt_of_not_ge (fun hx => dis t ht hx (hB ht)),?_⟩
    have z := power_sum_bound hc hq hu hl hv b
    have ll := Real.rpow_le_rpow hl.le (show L t ≤ K * u t ^ P from hB ht) hq.le
    rw [Real.mul_rpow kp.le (by positivity), ← Real.rpow_mul hu.le] at ll
    have z' : v t ^ Q ≤ E * (K^Q * u t ^ (P*Q) + u t ^ (R*Q)) :=
      z.trans (mul_le_mul_of_nonneg_left (add_le_add ll le_rfl) ep.le)
    have s := mul_lt_mul_of_pos_right (lo t ht).2 hu
    rw [mul_assoc _ _ (u t), add_mul _ _ (u t), mul_assoc (K^Q),
      Real.rpow_sub_one hu.ne',Real.rpow_sub_one hu.ne',
      div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hu.ne'] at s
    have w := mul_le_mul_of_nonneg_left z' (show 0 ≤ (2+a)*c by positivity)
    rw [dn.deriv]
    apply le_of_mul_le_mul_left _ hc
    linarith only [w,s,mul_le_mul_of_nonneg_left e ha.le]

end Cross

section Valley
variable {a b P Q γ ω α c M d C K δ : ℝ} {F u v : ℝ → ℝ}
private theorem past_int (hc : 0 < c) (hi : Integrable F) (t : ℝ) :
    IntegrableOn (fun x => exp (c*x) * F x) (Iio t) := by
  refine hi.integrableOn.bdd_mul (c := exp (c*t)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le)

private theorem past_nonneg (hf : ∀ t, 0 ≤ F t) (c t : ℝ) : 0 ≤ past c F t :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun x => mul_nonneg (exp_pos _).le (hf x))

private theorem future_nonneg (hf : ∀ t, 0 ≤ F t) (c t : ℝ) : 0 ≤ future c F t :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun x => mul_nonneg (exp_pos _).le (hf x))

private theorem scale_from_mode (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : Source F) (eq : Modes n α a b d F u)
    (hc : 0 < c) (upper : ∀ t, u t ≤ (d*c) * mode a b F t)
    (t s : ℝ) (st : s < t) : u s ≤ exp (a*(t-s)) * (c * u t) := by
  refine (upper s).trans ((mul_le_mul_of_nonneg_left (mode_backward ha hb h st.le)
    (mul_pos hd hc).le).trans ?_)
  have e := first_mode_le hp ho hd h eq t
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hc.le) (exp_pos _).le)
  ring

private theorem valley_combine {x y z d e C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (h₁ : c ≤ C) (h₂ : c*d ≤ C) (h₃ : z ≤ c * (x+e)) (h₄ : e ≤ d * y) :
    z ≤ C * (x+y) := by
  rw [mul_add] at h₃ ⊢
  exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ hx)
    ((mul_le_mul_of_nonneg_left h₄ hc.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ hy)))

private def vc (n : ℕ) (α a b P Q γ ω M : ℝ) :=
  let A := radialFactor n α a b (a*P)
  let B := radialFactor n α b a (b*Q)
  let d := 1/(a*P-b) + M^P/b
  let e := (1/(b-a*Q)) * A^Q
  let l := (a+γ*b) / ((n:ℝ)*(γ*ω*a))
  let c := ω*A
  let f := γ*ω*B
  l+c+c*d+f+f*e

private theorem rect (A : ℝ) (F H : ℝ → ℝ) (t : ℝ) :
    past A F t * future A H t =
      (∫ s in Iio t, exp (A*s) * F s) * (∫ y in Ioi t, exp (-A*y) * H y) := by
  rw [past, future, mul_mul_mul_comm, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_mul]

private theorem valley_fixed (hp : 0 < α) (ho : α < min 2 (n : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) (hω : 0 < ω)
    (hP : a*(P+1) = n) (hQ : b*(Q+1) = n) (pq : 1 < P*Q)
    (p : 0 < P) (q : 0 < Q) (ab : b < a*P) (ba : a < b*Q) (sub : a*Q < b) (hm : 0 < M)
    (bc : vc n α a b P Q γ ω M ≤ C) (low : Fits a P Q (b/a) C K δ) :
    ∀ (u v : ℝ → ℝ),
      Profile P u → Profile Q v → (∀ s, u s ≤ M) → RadialDecrease a u → RadialDecrease b v →
      (∀ t, u t = γ*ω * ∫ s, seriesLag n α b a (t-s) * (v s)^Q) →
      (∀ t, v t = ω * ∫ s, seriesLag n α a b (t-s) * (u s)^P) →
      let L := past a (fun s => u s ^ P)
      let N := future a (fun s => v s ^ Q)
      (∀ t, ω * L t ≤ v t ∧ γ*ω * N t ≤ u t ∧
        L t * N t ≤ C * (u t ^ (P+1) + v t ^ (Q+1)) ∧
        v t ≤ C * (L t + u t ^ (b/a)) ∧ u t ≤ C * (N t + v t ^ Q) ∧
        HasDerivAt L (u t ^ P - a * L t) t ∧ HasDerivAt N (a * N t - v t ^ Q) t) ∧
      ∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ δ) →
        (∀ t ∈ S, u t ≤ K * L t ^ Q ∧ K * u t ^ P < L t ∧ deriv L t ≤ -(a/2) * L t) ∨
        (∀ t ∈ S, L t ≤ K * u t ^ P ∧ K * L t ^ Q < u t ∧ a/2 * N t ≤ deriv N t) := by
  let A := radialFactor n α a b (a*P)
  let B := radialFactor n α b a (b*Q)
  let d := 1/(a*P-b) + M^P/b
  let e := (1/(b-a*Q)) * A^Q
  let l := (a+γ*b) / ((n:ℝ)*(γ*ω*a))
  let c := ω*A
  let f := γ*ω*B
  have bound : l+c+c*d+f+f*e ≤ C := bc
  have pa : 0 < A := radialFactor_pos hp ho ha (mul_pos ha p) b
  have pb : 0 < B := radialFactor_pos hp ho hb (mul_pos hb q) a
  have hn : 0 < (n:ℝ) := hp.trans (lt_min_iff.mp ho).2
  have pd : 0 < d := add_pos (one_div_pos.mpr (sub_pos.mpr ab)) (by positivity)
  have pe : 0 < e := mul_pos (one_div_pos.mpr (sub_pos.mpr sub)) (by positivity)
  have pl : 0 < l := by unfold l; positivity
  have pc : 0 < c := mul_pos hω pa
  have pf : 0 < f := mul_pos (mul_pos hγ hω) pb
  have hcd := mul_pos pc pd
  have hfe := mul_pos pf pe
  have hC : 0 < C := lt_of_lt_of_le (by positivity) bound
  have r : 1 < b/a*Q := by rw [div_mul_eq_mul_div,lt_div_iff₀ ha,one_mul]; exact ba
  have ex : b/a*(Q+1) = P+1 := by
    rw [div_mul_eq_mul_div,div_eq_iff ha.ne']
    linarith
  have component := component_fixed hC ha q pq r ex low
  intro u v hu hv hM du dv leq req
  let L := past a (fun s => u s ^ P)
  let N := future a (fun s => v s ^ Q)
  have lp (t : ℝ) : 0 < L t :=
    mul_pos (exp_pos _) (Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp)
      (past_int ha hu.source.integ t) (ae_of_all _ fun s =>
        mul_pos (exp_pos _) (rpow_pos_of_pos (hu.pos s) _)))
  have dl (t : ℝ) := past_deriv ha hu.source.integ hu.source.diff.continuous t
  have dn (t : ℝ) := future_deriv ha hv.source.integ hv.source.diff.continuous t
  have eq₁ := modes_of_integral hp ho hb ha (mul_pos hγ hω) hv.source hu.pos leq
  have eq₂ := modes_of_integral hp ho ha hb hω hu.source hv.pos req
  have ru := radial_mode_upper hp ho ha hb (mul_pos ha p) hω hu.source
    (fun s => rpow_pos_of_pos (hu.pos s) _) hv.pos (du.source hu) req
  have rv := radial_mode_upper hp ho hb ha (mul_pos hb q) (mul_pos hγ hω) hv.source
    (fun s => rpow_pos_of_pos (hv.pos s) _) hu.pos (dv.source hv) leq
  have sc := scale_from_mode hp ho ha hb hω hu.source eq₂ pa ru
  have hv' (t : ℝ) : v t ≤ C * (L t + u t ^ (b/a)) :=
    valley_combine (lp t).le (rpow_nonneg (hu.pos t).le _) pc
      (by linarith) (d := d) (by linarith)
      (ru t) (valley_future ha hb ab hu hM du t)
  have hu' (t : ℝ) : u t ≤ C * (N t + v t ^ Q) := by
    have j := valley_past hb sub hv pa sc t
    rw [Real.mul_rpow pa.le (hv.pos t).le,← mul_assoc] at j
    have m := rv t
    rw [mode,add_comm] at m
    exact valley_combine (future_nonneg hv.source.nonneg a t) (rpow_nonneg (hv.pos t).le _) pf
      (by linarith) (d := e) (by linarith) m j
  have cut (t : ℝ) : L t * N t ≤ C * (u t ^ (P+1) + v t ^ (Q+1)) := by
    have k := (le_div_iff₀ hn).mp (repaired_cut hp ho ha hb hγ hω hu hv hP hQ eq₁ eq₂ t)
    have pu := rpow_pos_of_pos (hu.pos t) (P+1)
    have pv := rpow_pos_of_pos (hv.pos t) (Q+1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show l ≤ C by linarith)
      (add_pos pu pv).le)
    unfold L N l
    rw [rect,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [k, mul_pos ha pv,mul_pos (mul_pos hγ hb) pu]
  constructor
  · intro t
    refine ⟨?_,?_,cut t,hv' t,hu' t,dl t,dn t⟩
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (future_nonneg hu.source.nonneg b t)) hω.le).trans
        (first_mode_le hp ho hω hu.source eq₂ t)
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (past_nonneg hv.source.nonneg b t)) (mul_pos hγ hω).le).trans
        (first_mode_le hp ho (mul_pos hγ hω) hv.source eq₁ t)
  · intro S hs low
    exact component S u v L N hs hu.diff.continuous
      (continuous_iff_continuousAt.mpr (fun t => (dl t).continuousAt))
      (fun t ht => ⟨hu.pos t,low t ht,hv.pos t,lp t,cut t,hv' t,hu' t,dl t,dn t⟩)

end Valley

section Travel
variable {α a b ω P Q x y C K η F : ℝ} {u : ℝ → ℝ}
private theorem pass_left {L : ℝ → ℝ} {K D : ℝ} (p : 0 < Q) (pd : 0 < D)
    (pk : 0 < K) (nn : ∀ t, 0 ≤ L t)
    (u₁ : D * L x ^ Q ≤ u x) (u₂ : u y ≤ K * L y ^ Q)
    (e : L y ≤ exp (-(a/2)*(y-x)) * L x) :
    u y ≤ K / D * exp (-(a*Q/2)*(y-x)) * u x := by
  have t := (Real.rpow_le_rpow (nn y) e p.le)
  rw [Real.mul_rpow (exp_pos _).le (nn _),←exp_mul,
    show -(a/2)*(y-x)*Q = -(a*Q/2)*(y-x) by ring] at t
  refine u₂.trans ((mul_le_mul_of_nonneg_left t pk.le).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left u₁
    (mul_pos (div_pos pk pd) (exp_pos _)).le)
  field_simp

private theorem fixed_travel (h : Strip n α a b ω P Q)
    (bc : vc n α a b P Q 1 ω (cap n ω P Q) ≤ C) (pc : 0 < C)
    (pk : 0 < K) (low : Fits a P Q (b/a) C K η)
    (f1 : K / (ω / n * ω ^ Q) ≤ F) (f2 : C * (1+a/2) / ω ≤ F) :
    Crossing n α a b ω P Q F η := by
  have W := valley_fixed h.hp h.ho h.ha h.hb zero_lt_one h.hw
    h.hP h.hQ h.pq h.p h.q h.ab h.ba h.sub h.cap_pos bc low
  simp only [one_mul] at W
  have H (u v : ℝ → ℝ) (r : Sol n α a b ω P Q u v) :=
    W u v r.hu r.hv (fun t => (h.maxima r t).1) r.du r.dv r.left r.right
  let D := ω/n * ω^Q
  let E := C * (1+a/2)
  have pd : 0 < D := mul_pos h.coeff (rpow_pos_of_pos h.hw _)
  have ef : 0 < E := mul_pos pc (add_pos zero_lt_one (half_pos h.ha))
  have kf : K/D ≤ F := f1
  have efb : E/ω ≤ F := f2
  intro u v r S conn small
  obtain ⟨sys,dich⟩ := H u v r
  let L := past a (fun z => u z^P)
  let N := future a (fun z => v z^Q)
  have nn (s) : 0 ≤ L s := mul_nonneg (exp_pos _).le (integral_nonneg fun t =>
    mul_nonneg (exp_pos _).le (r.hu.source.nonneg _))
  have dL : Differentiable ℝ L := fun t => (sys t).2.2.2.2.2.1.differentiableAt
  have dN : Differentiable ℝ N := fun t => (sys t).2.2.2.2.2.2.differentiableAt
  rcases dich S conn small with l | l
  · left
    intro x xx y yy xy
    have sub : Icc x y ⊆ S := conn.Icc_subset xx yy
    have u₁ : D * L x ^ Q ≤ u x := by
      unfold D
      rw [mul_assoc,←Real.mul_rpow h.hw.le (nn x)]
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg h.hw.le (nn x))
        (sys x).1 h.q.le) h.coeff.le).trans
          (row_lower h.hp h.ho h.hb h.ha h.hw h.hQ r.hv r.hu.pos r.dv r.left x)
    have k := pass_left h.q pd pk nn u₁ (l y yy).1 (decay_on dL xy fun t ht => (l t (sub ht)).2.2)
    exact k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right kf (exp_pos _).le)
        (r.hu.pos x).le)
  · right
    intro x xx y yy xy
    have sub : Icc x y ⊆ S := conn.Icc_subset xx yy
    have s := (l x xx).2.2
    rw [(sys x).2.2.2.2.2.2.deriv] at s
    have e : u x ≤ E * N x := by
      refine (sys x).2.2.2.2.1.trans ?_
      unfold E N
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) pc.le
    have z := growth_on dN xy fun t ht => (l t (sub ht)).2.2
    have w : N y ≤ u y / ω := (le_div_iff₀ h.hw).mpr (by rw [mul_comm]; exact (sys y).2.1)
    refine e.trans ((mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left w
      (exp_pos _).le)) ef.le).trans ?_)
    rw [show E * (exp (-(a/2)*(y-x)) * (u y/ω)) =
      E/ω * exp (-(a/2)*(y-x)) * u y by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right efb (exp_pos _).le)
        (r.hu.pos _).le

end Travel

private abbrev Data.cost (d : Data n) := vc n d.α d.a d.b d.P d.Q 1 (area n) d.U

variable {D : ℕ → Data n} {d : Data n}

private theorem Conv.cost (L : Conv D d) : Tendsto (fun i => (D i).cost) atTop (𝓝 d.cost) := by
  have w := d.st.hw
  have n' := d.dim_pos
  have h := d.st.ha
  have A := radialFactor_pos d.st.hp d.st.ho h (mul_pos h d.st.p) d.b
  have u := ((tendsto_const_nhds (x := (1:ℝ))).div ((L.a.mul L.p).sub L.b) (sub_pos.mpr d.st.ab).ne').add ((L.cu.rpow L.p (Or.inl d.st.cap_pos.ne')).div L.b d.st.hb.ne')
  have v := ((tendsto_const_nhds (x := (1:ℝ))).div (L.b.sub (L.a.mul L.q)) (sub_pos.mpr d.st.sub).ne').mul (L.fa.rpow L.q (Or.inl A.ne'))
  have l := (L.a.add (L.b.const_mul 1)).div ((L.a.const_mul (1*area n)).const_mul (n:ℝ))
    (by positivity)
  have f := L.fa.const_mul (area n)
  have g := L.fb.const_mul (1*area n)
  exact (((l.add f).add (f.mul u)).add g).add (g.mul v)

end

section

/-! ## A common crossing height and first hits -/

variable {D : ℕ → Data n} {d : Data n}

private abbrev Data.R (d : Data n) := d.b / d.a

private theorem Data.rq (d : Data n) : 1 < d.R * d.Q := by
  rw [Data.R,div_mul_eq_mul_div,lt_div_iff₀ d.st.ha,one_mul]
  exact d.st.ba

private theorem Conv.fits (L : Conv D d) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ i in atTop, Fits (D i).a (D i).P (D i).Q (D i).R c K δ := by
  let r := valleyConstant c d.Q
  have pr : 0 < r := by unfold r valleyConstant; positivity
  let K := max (4*r) (2/d.a) + 1
  have hK : 4*r < K := (le_max_left _ _).trans_lt (lt_add_one _)
  have hKa : 2/d.a < K := (le_max_right _ _).trans_lt (lt_add_one _)
  have pk : 0 < K := lt_trans (by positivity) hK
  let B := (2+d.a)*c*(2*c)^d.Q
  have z (s : ℝ) (h : 1 < s) : Tendsto (fun x : ℝ => x^(s-1)) (𝓝 0) (𝓝 0) := by
    have w := (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const
      (p := s-1) (Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : s-1 ≠ 0)] using w
  have z₁ := (z _ d.rq).const_mul (4*r)
  have z₂ := (z _ d.st.pq).const_mul (K^(1+d.Q))
  have z₃ := (((z _ d.st.pq).const_mul (K^d.Q)).add (z _ d.rq)).const_mul B
  simp only [mul_zero,add_zero] at z₁ z₂ z₃
  have ev := ((z₁.eventually (gt_mem_nhds zero_lt_one)).and
    (z₂.eventually (gt_mem_nhds zero_lt_one))).and (z₃.eventually (gt_mem_nhds d.st.ha))
  obtain ⟨δ,hd,⟨a,b⟩,e⟩ := ((eventually_mem_nhdsWithin.and
    (ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists)
  change 0 < δ at hd
  have U : Tendsto (fun i => (2*c)^(D i).Q) atTop (𝓝 ((2*c)^d.Q)) :=
    tendsto_const_nhds.rpow L.q (Or.inr d.st.q)
  have Y : Tendsto (fun i => (2*c)^((D i).Q+1)) atTop (𝓝 ((2*c)^(d.Q+1))) :=
    tendsto_const_nhds.rpow (L.q.add_const 1) (Or.inr (add_pos d.st.q zero_lt_one))
  have C : Tendsto (fun i => 4 * valleyConstant c (D i).Q) atTop (𝓝 (4*r)) :=
    ((((Y.const_add 1).const_mul c).add U).const_mul c).const_mul 4
  have A := (tendsto_const_nhds (x := (2:ℝ))).div L.a d.st.ha.ne'
  have X := (tendsto_const_nhds (x := δ)).rpow
    (((L.b.div L.a d.st.ha.ne').mul L.q).sub_const 1) (Or.inl hd.ne')
  have Z := (tendsto_const_nhds (x := δ)).rpow ((L.p.mul L.q).sub_const 1) (Or.inl hd.ne')
  have T := ((tendsto_const_nhds (x := K)).rpow (L.q.const_add 1) (Or.inl pk.ne')).mul Z
  have W := (((L.a.const_add 2).mul_const c).mul U).mul
    ((((tendsto_const_nhds (x := K)).rpow L.q (Or.inl pk.ne')).mul Z).add X)
  refine ⟨K,pk,δ,hd,?_⟩
  filter_upwards [C.eventually (gt_mem_nhds hK),A.eventually (gt_mem_nhds hKa),
    (C.mul X).eventually (gt_mem_nhds a),T.eventually (gt_mem_nhds b),
    W.eventually_lt L.a e] with i c₁ c₂ c₃ c₄ c₅
  exact ⟨le_of_lt c₁,le_of_lt c₂,c₃,c₄,c₅⟩

private theorem hit_lower {α a b ω P Q : ℝ} (h : Strip n α a b ω P Q) :
    let I := 1 + ∫ s, ‖lag n α a b ω s‖
    let δ := I ^ (-(1+Q)/(P*Q-1)) / 2
    ∀ u v, Sol n α a b ω P Q u v → ∃ t, δ ≤ u t := by
  let G := lag n α a b ω
  let I := 1 + ∫ s, ‖G s‖
  have pi : 0 < I := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => norm_nonneg _)
  let c := I ^ (-(1+Q)/(P*Q-1))
  have pc : 0 < c := rpow_pos_of_pos pi _
  change ∀ u v, Sol n α a b ω P Q u v → ∃ t, c/2 ≤ u t
  intro u v d
  let U := sSup (range u)
  let V := sSup (range v)
  have ub : BddAbove (range u) := ⟨cap n ω P Q,by rintro _ ⟨x,rfl⟩; exact (h.maxima d x).1⟩
  have vb : BddAbove (range v) := ⟨cap n ω Q P,by rintro _ ⟨x,rfl⟩; exact (h.maxima d x).2⟩
  have u₁ (t) : u t ≤ U := le_csSup ub (mem_range_self t)
  have v₁ (t) : v t ≤ V := le_csSup vb (mem_range_self t)
  have pu := (d.hu.pos 0).trans_le (u₁ _)
  have pv := (d.hv.pos 0).trans_le (v₁ _)
  have j := h.joint d
  have l : U ≤ I * V^Q := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (sup_conv h.q pv h.lagL j.left j.pu j.pv v₁ x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rpow_pos_of_pos pv _).le)
  have r : V ≤ I * U^P := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have b : ∀ s, v s = ∫ t, G (-(s-t)) * u t ^ P := by
      simp only [neg_sub]; exact j.right
    have w := sup_conv (G:=fun z => G (-z)) h.p pu h.lagL.comp_neg b j.pv j.pu u₁ x
    rw [integral_neg_eq_self (fun z => ‖G z‖)] at w
    exact w.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (rpow_pos_of_pos pu _).le)
  have e : c ≤ U := (MorseCompactness.sup_lower_bound h.p h.q h.pq pi pu pv l r).1
  by_contra! hn
  have s : U ≤ c/2 := csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact (hn x).le)
  linarith

private def Data.hit (d : Data n) :=
  (1 + ∫ s, ‖d.G s‖) ^ (-(1+d.Q)/(d.P*d.Q-1)) / 2

private theorem Conv.hit (L : Conv D d) : Tendsto (fun i => (D i).hit) atTop (𝓝 d.hit) := by
  obtain ⟨w,iw,g⟩ := L.dom
  have I : Tendsto (fun j => ∫ s, ‖(D j).G s‖) atTop (𝓝 (∫ s, ‖d.G s‖)) := by
    refine tendsto_integral_of_dominated_convergence w (fun j =>
      (D j).st.lagL.norm.aestronglyMeasurable) iw (fun j => ae_of_all _ fun s => ?_)
      (ae_of_all _ fun s => (L.gl s).norm)
    rw [norm_norm]
    exact g _ _
  have h : (0:ℝ) < 1 + ∫ s, ‖d.G s‖ :=
    add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => norm_nonneg _)
  exact ((I.const_add 1).rpow ((L.q.const_add 1).neg.div
    ((L.p.mul L.q).sub_const 1) (sub_pos.mpr d.st.pq).ne') (Or.inl h.ne')).div_const 2

private structure Window (D : ℕ → Data n) where
  F : ℝ
  η : ℝ
  f : 1 ≤ F
  p : 0 < η
  cross : ∀ i, (D i).H F η
  peak : ∀ i, η ≤ (D i).hit

private theorem Window.sub (W : Window D) (φ : ℕ → ℕ) : Nonempty (Window (D ∘ φ)) :=
  ⟨⟨W.F,W.η,W.f,W.p,fun i => W.cross (φ i),fun i => W.peak (φ i)⟩⟩

private theorem Conv.window (L : Conv D d) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Window (D ∘ φ)) := by
  obtain ⟨c,hc,b⟩ := upper L.cost
  have p := zero_lt_one.trans_le hc
  obtain ⟨K,pk,δ,pd,ev⟩ := L.fits p
  have w := d.st.hw
  obtain ⟨A,pa,ha⟩ := upper ((tendsto_const_nhds (x := K)).div
    (((tendsto_const_nhds (x := area n)).rpow L.q (Or.inl w.ne')).const_mul (area n/n))
      (mul_pos d.st.coeff (rpow_pos_of_pos w _)).ne')
  obtain ⟨B,_,hb⟩ := upper ((((L.a.div_const 2).const_add 1).const_mul c).div_const (area n))
  obtain ⟨r,pr,hr⟩ := lower L.hit (by
    unfold Data.hit
    exact half_pos (rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (integral_nonneg fun _ => norm_nonneg _)) _)) (fun i => by
    unfold Data.hit
    exact half_pos (rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (integral_nonneg fun _ => norm_nonneg _)) _))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨fun i => i+N,fun _ _ h => Nat.add_lt_add_right h _,⟨⟨max A B,min δ r,
    pa.trans (le_max_left _ _),lt_min pd pr,?_,fun i => min_le_of_right_le (hr _)⟩⟩⟩
  intro i
  exact Crossing.smaller (fixed_travel (D (i+N)).st (b _) p pk (hN _ (Nat.le_add_left _ _))
    (le_max_of_le_left (ha _)) (le_max_of_le_right (hb _))) (min_le_left _ _)

private theorem Window.first (W : Window D) (i : ℕ) {u v : ℝ → ℝ} (s : (D i).S u v) :
    ∃ x : ℝ, W.η ≤ u x ∧ ∀ t < x, u t < W.η := by
  obtain ⟨y,hy⟩ := hit_lower (D i).st u v s
  let S := {t | W.η ≤ u t}
  have ne : S.Nonempty := ⟨y,(W.peak i).trans hy⟩
  obtain ⟨r,hr⟩ := eventually_atBot.mp (s.hu.left.eventually (gt_mem_nhds W.p))
  have b : BddBelow S := ⟨r,fun x hx => le_of_not_gt fun xr => (lt_of_le_of_lt hx (hr x xr.le)).false⟩
  have c : IsClosed S := isClosed_le continuous_const s.hu.diff.continuous
  exact ⟨sInf S,c.csInf_mem ne b,fun t h => lt_of_not_ge fun ht => h.not_ge (csInf_le b ht)⟩

private def Decay (u : ℕ → ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ k > 0, ∀ i t, u i t ≤ C * exp (-k*|t|)

private theorem Conv.decay (L : Conv D d) (W : Window D) {u v : ℕ → ℝ → ℝ}
    (s : ∀ i, (D i).S (u i) (v i)) {R : ℝ} (_pR : 0 < R)
    (r : ∀ i t, R ≤ |t| → u i t ≤ W.η) : Decay u := by
  obtain ⟨k,pk,kb⟩ := lower ((L.a.mul L.q).div_const 2) (half_pos (mul_pos d.st.ha d.st.q))
    (fun i => half_pos (mul_pos (D i).st.ha (D i).st.q))
  obtain ⟨B,pb,b⟩ := upper L.cu
  have pf := zero_lt_one.trans_le W.f
  have bp := zero_lt_one.trans_le pb
  refine ⟨W.F*B*exp (k*R),by positivity,k,pk,fun i t => ?_⟩
  rw [mul_assoc _ (exp _),←Real.exp_add,show k*R + -k*|t| = -k*(|t|-R) by ring]
  by_cases h : R ≤ |t|
  · have g := (W.cross i).tails (D i).st W.f (s i) (r i) t h
    rw [mul_right_comm]
    exact g.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (kb i)) (sub_nonneg.mpr h))) pf.le)
      (b _) (D i).st.cap_pos.le (by positivity))
  exact ((D i).st.maxima (s i) t).1.trans ((b i).trans
    ((le_mul_of_one_le_left bp.le W.f).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))))

private theorem Decay.power {u : ℕ → ℝ → ℝ} (h : Decay u) (p : ∀ i t, 0 < u i t)
    {A : ℕ → ℝ} {a : ℝ} (l : Tendsto A atTop (𝓝 a)) (pa : 0 < a) (b : ∀ i, 0 < A i) :
    Decay (fun i t => u i t ^ A i) := by
  obtain ⟨C,pc,k,pk,r⟩ := h
  obtain ⟨B,pB,B'⟩ := upper ((tendsto_const_nhds (x := C)).rpow l (Or.inl pc.ne'))
  obtain ⟨m,pm,M⟩ := lower l pa b
  refine ⟨B,zero_lt_one.trans_le pB,k*m,mul_pos pk pm,fun i t => ?_⟩
  have e := Real.rpow_le_rpow (p i t).le (r i t) (b i).le
  rw [Real.mul_rpow pc.le (exp_pos _).le,←Real.exp_mul] at e
  exact e.trans (mul_le_mul (B' _) (exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right (M i) (mul_nonneg pk.le (abs_nonneg t))]))
    (exp_pos _).le (zero_le_one.trans pB))

private theorem exp_int {k : ℝ} (pk : 0 < k) (C : ℝ) :
    Integrable (fun t => C * exp (-k*|t|)) := by
  refine ((shape_integrable pk pk).const_mul C).congr (ae_of_all _ fun t => ?_)
  change C * shape k k t = _
  rw [shape,show k*min t 0 - k*max t 0 = -k*|t| by
    rcases le_total t 0 with g | g
    · rw [min_eq_left g,max_eq_right g,abs_of_nonpos g]; ring
    rw [min_eq_right g,max_eq_left g,abs_of_nonneg g]; ring]

private theorem Decay.energy {u v : ℕ → ℝ → ℝ} (h : Decay u) (L : Conv D d)
    (s : ∀ i, (D i).S (u i) (v i)) :
    ∃ B > 0, ∀ i, Joint.S (D i).P (u i) ≤ B := by
  obtain ⟨C,pc,k,pk,b⟩ := h.power (fun i => (s i).hu.pos) (L.p.add_const 1)
    (by linarith [d.st.p]) (fun i => by linarith [(D i).st.p])
  let A := ∫ t : ℝ, C * exp (-k*|t|)
  refine ⟨max 1 A,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun i => le_max_of_le_right ?_⟩
  exact integral_mono (energy_int (s i).hu) (exp_int pk C) (b i)

/-! The median cannot escape from the occupied interval. -/

private theorem Window.mass (W : Window D) (i : ℕ) {u v : ℝ → ℝ} (s : (D i).S u v) :
    (W.η / exp (D i).a) ^ ((D i).P+1) ≤ Joint.S (D i).P u := by
  obtain ⟨x,h,_⟩ := W.first i s
  have p := div_pos W.p (exp_pos (D i).a)
  have j := energy_int s.hu
  have m : (∫ _t in Icc (x-1) x, (W.η / exp (D i).a) ^ ((D i).P+1)) ≤
      ∫ t in Icc (x-1) x, u t ^ ((D i).P+1) := by
    refine integral_mono_ae (integrable_const _) j.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply rpow_le_rpow p.le _ (add_pos (D i).st.p zero_lt_one).le
    rw [div_le_iff₀ (exp_pos _),mul_comm]
    rcases ht.2.eq_or_lt with e | e
    · rw [e]
      exact h.trans (le_mul_of_one_le_left (s.hu.pos _).le
        (Real.one_le_exp_iff.mpr (D i).st.ha.le))
    exact h.trans ((s.du t x e).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_of_le_one_right (D i).st.ha.le (by linarith [ht.1]))) (s.hu.pos t).le))
  rw [setIntegral_const,Real.volume_real_Icc,show x-(x-1) = 1 by ring,max_eq_left zero_le_one,
    smul_eq_mul,one_mul] at m
  exact m.trans (setIntegral_le_integral j (ae_of_all _ fun t =>
    Real.rpow_nonneg (s.hu.pos t).le _))

section Median
open TailsAndChart (median)
variable {n : ℕ} {α a b ω P Q F η : ℝ} {u v : ℝ → ℝ}

private theorem impossible_tail {k M r c : ℝ} (pk : 0 < k) (p : 0 < c)
    (hi : ∀ t : ℝ, r ≤ t → c ≤ F * exp (-k*(t-r)) * M) : False := by
  have l := Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-r)
    tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr pk))
  have t : Tendsto (fun t => F * exp (-k*(t-r)) * M) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (l.const_mul F).mul_const M
  exact p.not_ge (ge_of_tendsto t ((eventually_ge_atTop r).mono hi))

private theorem halves (d : Sol n α a b ω P Q u v)
    (m : median (fun t => u t ^ (P+1)) = 0) :
    Joint.S P u = 2 * (∫ t in Iic (0:ℝ), u t ^ (P+1)) ∧
    Joint.S P u = 2 * (∫ t in Ioi (0:ℝ), u t ^ (P+1)) := by
  have hm : MorseCompactness.medianIntegral (fun t => u t ^ (P+1)) 0 = 0 := by
    simpa only [MorseCompactness.medianIntegral,sub_zero,median] using m
  rw [MorseCompactness.medianIntegral_eq (energy_int d.hu),
    ←integral_Iic_eq_integral_Iio] at hm
  rw [Joint.S,←integral_add_compl measurableSet_Iic (energy_int d.hu) (s:=Iic (0:ℝ)),
    compl_Iic]
  constructor <;> linarith

variable (h : Strip n α a b ω P Q)

include h in
private theorem median_control (d : Sol n α a b ω P Q u v)
    (m : median (fun t => u t ^ (P+1)) = 0)
    (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F) (l : u 0 < η/F) :
    Joint.S P u ≤ (2 * (F * cap n ω P Q ^ P) * (∫ t, shape (a/2) (a*Q/2) t)) * u 0 := by
  have pf := zero_lt_one.trans_le f
  have c := rpow_pos_of_pos h.cap_pos P
  have i := shape_integrable (half_pos h.ha) (half_pos (mul_pos h.ha h.q))
  let H := F * cap n ω P Q ^ P * u 0
  have ph : 0 < H := mul_pos (mul_pos pf c) (d.hu.pos _)
  have b (S : Set ℝ) (s : MeasurableSet S) (e : Joint.S P u = 2 * ∫ t in S, u t ^ (P+1))
      (lo : ∀ t ∈ S, u t ≤ F * shape (a/2) (a*Q/2) t * u 0) :
      Joint.S P u ≤ (2 * (F * cap n ω P Q ^ P) * (∫ t, shape (a/2) (a*Q/2) t)) * u 0 := by
    have k : (∫ t in S, u t ^ (P+1)) ≤ ∫ t, H * shape (a/2) (a*Q/2) t := by
      refine le_trans (setIntegral_mono_on (energy_int d.hu).integrableOn
        (i.const_mul H).integrableOn s ?_) (setIntegral_le_integral (i.const_mul H)
          (ae_of_all _ fun _ => (mul_pos ph (exp_pos _)).le))
      intro t ht
      rw [Real.rpow_add_one (d.hu.pos t).ne']
      exact (mul_le_mul (rpow_le_rpow (d.hu.pos _).le (h.maxima d t).1 h.p.le)
        (lo t ht) (d.hu.pos _).le c.le).trans_eq (by dsimp only [H]; ring)
    rw [integral_const_mul] at k
    exact e.trans_le ((mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold H; ring))
  by_cases hit : ∃ x ≤ (0:ℝ), η ≤ u x
  · obtain ⟨x,hx,mx⟩ := hit
    have r (t) (ht : t ∈ Ici (0:ℝ)) : u t ≤ η :=
      le_of_not_ge fun k => l.not_ge (V.floor h f d mx k ⟨hx,ht⟩)
    rcases V u v d _ isPreconnected_Ici r with g | g
    · refine b _ measurableSet_Ioi (halves d m).2 ?_
      intro t ht
      have t0 := (mem_Ioi.mp ht).le
      simpa only [shape,min_eq_right t0,max_eq_left t0,mul_zero,zero_sub,neg_mul,sub_zero]
        using g 0 self_mem_Ici t t0 t0
    exfalso
    exact impossible_tail (F:=F) (M:=cap n ω P Q) (r:=0) (half_pos h.ha)
      (d.hu.pos 0) (fun s hs => (g 0 self_mem_Ici s hs hs).trans
        (mul_le_mul_of_nonneg_left (h.maxima d s).1 (mul_pos pf (exp_pos _)).le))
  · have r (t) (ht : t ∈ Iic (0:ℝ)) : u t ≤ η := le_of_not_ge fun k => hit ⟨t,ht,k⟩
    rcases V u v d _ isPreconnected_Iic r with g | g
    · exfalso
      refine impossible_tail (F:=F) (M:=cap n ω P Q) (r:=0)
        (half_pos (mul_pos h.ha h.q)) (d.hu.pos 0) ?_
      intro s hs
      have z := g (-s) (neg_nonpos.mpr hs) 0 self_mem_Iic (neg_nonpos.mpr hs)
      rw [zero_sub,neg_neg] at z
      rw [sub_zero]
      exact z.trans (mul_le_mul_of_nonneg_left (h.maxima d _).1 (mul_pos pf (exp_pos _)).le)
    refine b _ measurableSet_Iic (halves d m).1 ?_
    intro t ht
    simpa only [shape,min_eq_left (mem_Iic.mp ht),max_eq_right (mem_Iic.mp ht),mul_zero,
      sub_zero,zero_sub,neg_mul_neg] using g t ht 0 self_mem_Iic ht

end Median

end

section

/-! ## Compactness in the median gauge -/

variable {D : ℕ → Data n} {d : Data n}

private theorem Conv.center (L : Conv D d) (W : Window D) {x : ℕ → Pair}
    (s : ∀ i, normalized (D i).e (x i)) :
    ∃ δ > 0, ∀ i, δ ≤ (x i).1 0 := by
  have f := zero_lt_one.trans_le W.f
  have e := W.p
  obtain ⟨m,pm,r⟩ := lower (((tendsto_const_nhds (x := W.η)).div
    (Real.continuous_exp.continuousAt.tendsto.comp L.a) (exp_pos _).ne').rpow
    (L.p.add_const 1) (Or.inl (div_pos e (exp_pos _)).ne'))
    (rpow_pos_of_pos (div_pos e (exp_pos _)) _) (fun i => rpow_pos_of_pos
      (div_pos e (exp_pos _)) _)
  obtain ⟨k,pk,kb⟩ := lower ((L.a.mul L.q).div_const 2) (half_pos (mul_pos d.st.ha d.st.q))
    (fun i => half_pos (mul_pos (D i).st.ha (D i).st.q))
  obtain ⟨B,pB,b⟩ := upper (L.cu.rpow L.p (Or.inl d.st.cap_pos.ne'))
  let I := ∫ t : ℝ, shape k k t
  have pi : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have pb := zero_lt_one.trans_le pB
  let A := 2 * (W.F * B) * I + 1
  have pa : 0 < A := by unfold A; positivity
  refine ⟨min (W.η/W.F) (m/A),lt_min (div_pos e f) (div_pos pm pa),fun i => ?_⟩
  by_contra! t
  obtain ⟨u,v⟩ := lt_min_iff.mp t
  have z := (D i).sol (s i)
  have l := (r i).trans ((W.mass i z).trans (median_control (D i).st z
    (s i).2.2.1 (W.cross i) W.f u))
  have h := (D i).st
  have hi : (∫ t, shape ((D i).a/2) ((D i).a*(D i).Q/2) t) ≤ I := by
    apply integral_mono (shape_integrable (half_pos h.ha) (half_pos (mul_pos h.ha h.q)))
      (shape_integrable pk pk)
    intro t
    have g : k ≤ (D i).a / 2 := (kb i).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right h.ha.le h.small) (by norm_num))
    exact exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonpos_right g (min_le_right _ _))
      (mul_le_mul_of_nonneg_right (kb i) (le_max_right _ _)))
  apply (lt_div_iff₀ pa).mp v |>.not_ge
  rw [mul_comm]
  exact l.trans (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b i) f.le) (by norm_num)) hi
    (integral_nonneg fun _ => (exp_pos _).le) (by positivity)) (le_add_of_nonneg_right zero_le_one))
    (z.hu.pos 0).le)

private theorem Conv.locate (L : Conv D d) (W : Window D) {x : ℕ → Pair} {E : ℝ}
    (s : ∀ i, normalized (D i).e (x i)) (b : ∀ i, Joint.S (D i).P (x i).1 ≤ E) :
    Decay (fun i => (x i).1) := by
  obtain ⟨δ,p,zero⟩ := L.center W s
  let c := min δ W.η
  have pc := lt_min p W.p
  have pf := zero_lt_one.trans_le W.f
  obtain ⟨B,pb,h⟩ := upper ((tendsto_const_nhds (x := E)).div
    ((tendsto_const_nhds (x := c/W.F)).rpow (L.p.add_const 1) (Or.inl (div_pos pc pf).ne'))
      (rpow_pos_of_pos (div_pos pc pf) _).ne')
  refine L.decay W (fun i => (D i).sol (s i)) (R := B+1) (by linarith) ?_
  intro i t ht
  by_contra! r
  have l : c ≤ (x i).1 0 := min_le_of_left_le (zero i)
  have j : c ≤ (x i).1 t := min_le_of_right_le r.le
  have V := (W.cross i).smaller (min_le_right δ W.η)
  have a : |t| ≤ E / (c/W.F)^((D i).P+1) := by
    rcases le_total 0 t with e | e
    · rw [abs_of_nonneg e]
      simpa only [sub_zero] using V.span (D i).st W.f pc ((D i).sol (s i)) l j (b i) e
    rw [abs_of_nonpos e]
    simpa only [zero_sub] using V.span (D i).st W.f pc ((D i).sol (s i)) j l (b i) e
  exact (lt_add_one B).not_ge (ht.trans (a.trans (h i)))

private theorem Conv.l1 (L : Conv D d) :
    Tendsto (fun i => ∫ z, ‖(D i).G z - d.G z‖) atTop (𝓝 0) := by
  obtain ⟨w,iw,g⟩ := L.dom
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence _ (fun i =>
    ((D i).st.lagL.sub d.st.lagL).norm.aestronglyMeasurable) (iw.add d.st.lagL.norm)
    (fun i => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (g i z) le_rfl)
  simpa only [sub_self,norm_zero] using ((L.gl z).sub_const (d.G z)).norm

private theorem shift_estimate {f g : ℝ → ℝ} (i : Integrable f) (j : Integrable g) (t : ℝ) :
    (∫ z, ‖f (z+t) - f z‖) ≤
      (∫ z, ‖f z - g z‖) + (∫ z, ‖g (z+t) - g z‖) + ∫ z, ‖f z - g z‖ := by
  have a := ((i.sub j).norm.comp_add_right t)
  have b := ((j.comp_add_right t).sub j).norm
  have c := (i.sub j).norm
  have h := integral_mono (((i.comp_add_right t).sub i).norm) ((a.add b).add c) (fun z => by
    change ‖f (z+t) - f z‖ ≤ ‖f (z+t) - g (z+t)‖ + ‖g (z+t) - g z‖ + ‖f z - g z‖
    simp only [← dist_eq_norm]
    exact (dist_triangle _ (g z) _).trans (add_le_add (dist_triangle _ _ _) (dist_comm _ _).le))
  rw [integral_add' (a.add b) c,integral_add' a b,integral_add_right_eq_self (fun z => ‖(f - g) z‖) t] at h
  exact h

private theorem modulus {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (i : ∀ j, Integrable (G j)) (ig : Integrable g)
    (l : Tendsto (fun j => ∫ z, ‖G j z - g z‖) atTop (𝓝 0))
    {f u : ℕ → ℝ → ℝ} {M : ℝ} (pm : 0 < M)
    (m : ∀ j, Measurable (f j)) (b : ∀ j t, |f j t| ≤ M)
    (r : ∀ j t, u j t = ∫ s, G j (t-s) * f j s)
    {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ j x y, |x-y| < δ → |u j x - u j y| < ε := by
  let η := ε/M
  have e : 0 < η := div_pos p pm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds
    (show 0 < η/3 by positivity)))
  have a : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ∈ Iio N, (∫ z, ‖G j (z+t)-G j z‖) < η :=
    (eventually_all_finite (finite_Iio N)).mpr fun j _ =>
      (MovingPlanes.translate_kernel (i j)).eventually (gt_mem_nhds e)
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, (∫ z, ‖G j (z+t)-G j z‖) < η := by
    filter_upwards [a,(MovingPlanes.translate_kernel ig).eventually
      (gt_mem_nhds (show 0 < η/3 by positivity))] with t ht h
    intro j
    rcases lt_or_ge j N with s | s
    · exact ht j s
    have w := hN j s
    change (∫ z, ‖G j z - g z‖) < η/3 at w
    change (∫ z, ‖g (z+t)-g z‖) < η/3 at h
    exact (shift_estimate (i j) ig t).trans_lt (by linarith)
  obtain ⟨δ,pδ,hδ⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,pδ,fun j x y hxy => ?_⟩
  refine (MorseCompactness.convolution_diff_le pm.le (i j) (m j).aestronglyMeasurable
    (b j) (r j) x y).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ pm).mp (hδ (y := x-y) (by simpa [Real.dist_eq] using hxy) j)

private theorem Conv.precompact (L : Conv D d) {x : ℕ → Pair}
    (s : ∀ i, (D i).S (x i).1 (x i).2) (b : Decay (fun i => (x i).1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, Tendsto (x ∘ φ) atTop (𝓝 z) := by
  suffices IsCompact (closure (range x)) by
    obtain ⟨z,_,φ,h,l⟩ := this.tendsto_subseq (fun i => subset_closure (mem_range_self (f := x) i))
    exact ⟨φ,h,z,l⟩
  apply MorseCompactness.isCompact_closure_zeroAtInfty_prod
  · obtain ⟨B,p,g⟩ := upper (L.cu.max L.cv)
    refine ⟨B,?_⟩
    rintro _ ⟨i,rfl⟩
    have u := (D i).st.maxima (s i)
    exact ⟨zero_norm _ (zero_le_one.trans p) (fun t => by
      rw [abs_of_pos ((s i).hu.pos _)]
      exact (u t).1.trans ((le_max_left _ _).trans (g i))),
      zero_norm _ (zero_le_one.trans p) (fun t => by
      rw [abs_of_pos ((s i).hv.pos _)]
      exact (u t).2.trans ((le_max_right _ _).trans (g i)))⟩
  · intro ε p
    obtain ⟨A,pa,ua⟩ := upper (L.cv.rpow L.q (Or.inl d.st.capV.ne'))
    obtain ⟨B,pb,ub⟩ := upper (L.cu.rpow L.p (Or.inl d.st.cap_pos.ne'))
    have j (i) := (D i).st.joint (s i)
    obtain ⟨r,pr,g⟩ := modulus (G := fun i => (D i).G) (fun i => (D i).st.lagL)
      d.st.lagL L.l1 (f := fun i t => (x i).2 t ^ (D i).Q)
      (u := fun i => (x i).1) (zero_lt_one.trans_le pa) (fun i => (j i).mv.pow_const _)
      (fun i t => by
        rw [abs_of_pos (rpow_pos_of_pos ((s i).hv.pos t) _)]
        exact (rpow_le_rpow ((s i).hv.pos t).le ((D i).st.maxima (s i) t).2 (D i).st.q.le).trans
          (ua i)) (fun i => (j i).left) p
    have rev : Tendsto (fun i => ∫ z, ‖(D i).G (-z) - d.G (-z)‖) atTop (𝓝 0) :=
      L.l1.congr fun i => (integral_neg_eq_self (fun z => ‖(D i).G z - d.G z‖) volume).symm
    obtain ⟨r',pr',g'⟩ := modulus (G := fun i t => (D i).G (-t))
      (fun i => (D i).st.lagL.comp_neg) d.st.lagL.comp_neg rev
      (f := fun i t => (x i).1 t ^ (D i).P) (u := fun i => (x i).2)
      (zero_lt_one.trans_le pb) (fun i => (j i).mu.pow_const _) (fun i t => by
        rw [abs_of_pos (rpow_pos_of_pos ((s i).hu.pos t) _)]
        exact (rpow_le_rpow ((s i).hu.pos t).le ((D i).st.maxima (s i) t).1 (D i).st.p.le).trans
          (ub i)) (by intro i; simp only [neg_sub]; exact (j i).right) p
    refine ⟨min r r',lt_min pr pr',?_⟩
    rintro _ ⟨i,rfl⟩ t y h
    exact ⟨g i t y (lt_min_iff.mp h).1,g' i t y (lt_min_iff.mp h).2⟩
  · intro ε p
    obtain ⟨C,_,k,pk,r⟩ := b
    obtain ⟨m,pm,m'⟩ := lower (((tendsto_const_nhds (x := ε)).rpow L.q
      (Or.inl p.ne')).const_mul (area n / n)) (mul_pos d.st.coeff (rpow_pos_of_pos p _))
        (fun i => mul_pos d.st.coeff (rpow_pos_of_pos p _))
    have t : Tendsto (fun z => C * exp (-k*z)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr pk))).const_mul C
    obtain ⟨R,hR⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (lt_min p pm)))
    refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    rintro _ ⟨i,rfl⟩ z hz
    have a := lt_min_iff.mp ((r i z).trans_lt (hR _ ((le_max_right _ _).trans hz)))
    rw [abs_of_pos ((s i).hu.pos _),abs_of_pos ((s i).hv.pos _)]
    refine ⟨a.1.le,le_of_not_gt fun g => ?_⟩
    have h := (D i).st
    exact (a.2.trans_le (m' i)).not_ge ((mul_le_mul_of_nonneg_left (rpow_le_rpow p.le
      g.le h.q.le) h.coeff.le).trans (row_lower h.hp h.ho h.hb h.ha h.hw h.hQ
        (s i).hv (s i).hu.pos (s i).dv (s i).left z))

/-- Pointwise passage in both rows. No bound on the total mass is used. -/
private theorem Conv.right (L : Conv D d) {u v : ℕ → ℝ → ℝ} (s : ∀ i, (D i).S (u i) (v i))
    {U : ℝ → ℝ} (l : ∀ t, Tendsto (fun i => u i t) atTop (𝓝 (U t))) (t : ℝ) :
    Tendsto (fun i => v i t) atTop (𝓝 (∫ y, d.G (y-t) * U y ^ d.P)) := by
  obtain ⟨w,iw,g⟩ := L.dom
  obtain ⟨B,p,b⟩ := upper (L.cu.rpow L.p (Or.inl d.st.cap_pos.ne'))
  have j (i) := (D i).st.joint (s i)
  simp_rw [show ∀ i, v i t = ∫ y, (D i).G (y-t) * u i y ^ (D i).P from fun i => (j i).right t]
  refine tendsto_integral_of_dominated_convergence _ (fun i => (((j i).mg.comp
    (measurable_id.sub measurable_const)).mul ((j i).mu.pow_const _)).aestronglyMeasurable)
    ((iw.comp_sub_right t).mul_const B) (fun i => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => (L.gl _).mul ((l y).rpow L.p (Or.inr d.st.p)))
  rw [norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos ((s i).hu.pos y) _).le]
  exact mul_le_mul (g i _) ((rpow_le_rpow ((s i).hu.pos y).le
    ((D i).st.maxima (s i) y).1 (D i).st.p.le).trans (b i))
    (rpow_pos_of_pos ((s i).hu.pos y) _).le ((norm_nonneg _).trans (g i _))

private theorem Conv.left (L : Conv D d) {u v : ℕ → ℝ → ℝ} (s : ∀ i, (D i).S (u i) (v i))
    {V : ℝ → ℝ} (l : ∀ t, Tendsto (fun i => v i t) atTop (𝓝 (V t))) (t : ℝ) :
    Tendsto (fun i => u i t) atTop (𝓝 (∫ y, d.G (t-y) * V y ^ d.Q)) := by
  obtain ⟨w,iw,g⟩ := L.dom
  obtain ⟨B,p,b⟩ := upper (L.cv.rpow L.q (Or.inl d.st.capV.ne'))
  have j (i) := (D i).st.joint (s i)
  simp_rw [show ∀ i, u i t = ∫ y, (D i).G (t-y) * v i y ^ (D i).Q from fun i => (j i).left t]
  refine tendsto_integral_of_dominated_convergence _ (fun i => (((j i).mg.comp
    (measurable_const.sub measurable_id)).mul ((j i).mv.pow_const _)).aestronglyMeasurable)
    ((iw.comp_sub_left t).mul_const B) (fun i => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => (L.gl _).mul ((l y).rpow L.q (Or.inr d.st.q)))
  rw [norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos ((s i).hv.pos y) _).le]
  exact mul_le_mul (g i _) ((rpow_le_rpow ((s i).hv.pos y).le
    ((D i).st.maxima (s i) y).2 (D i).st.q.le).trans (b i))
    (rpow_pos_of_pos ((s i).hv.pos y) _).le ((norm_nonneg _).trans (g i _))

private theorem Conv.positive (L : Conv D d) {u v : ℕ → ℝ → ℝ} (s : ∀ i, (D i).S (u i) (v i))
    {U V : ℝ → ℝ} (l : ∀ t, Tendsto (fun i => u i t) atTop (𝓝 (U t)))
    (r : ∀ t, Tendsto (fun i => v i t) atTop (𝓝 (V t))) (p : 0 < U 0) :
    (∀ t, 0 < U t) ∧ (∀ t, 0 < V t) := by
  have h (i) := (D i).st
  have v₀ : 0 < V 0 := (mul_pos d.st.coeff (rpow_pos_of_pos p d.P)).trans_le
    (le_of_tendsto_of_tendsto (((l 0).rpow L.p (Or.inr d.st.p)).const_mul _) (r 0)
      (Eventually.of_forall fun i => row_lower (h i).hp (h i).ho (h i).ha (h i).hb
        (h i).hw (h i).hP (s i).hu (s i).hv.pos (s i).du (s i).right 0))
  have pv (t) : 0 < V t := by
    have a := (tendsto_const_nhds (x := (1:ℝ))).max L.fa
    have b := Real.continuous_exp.continuousAt.tendsto.comp
      ((L.b.mul_const (max (0-t) 0)).add (L.a.mul_const (max (-(0-t)) 0)))
    have e := le_of_tendsto_of_tendsto (r 0) ((a.mul b).mul (r t))
      (Eventually.of_forall fun i => (h i).translated (s i) 0 t)
    exact pos_of_mul_pos_right (v₀.trans_le e)
      (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (exp_pos _).le)
  refine ⟨fun t => (mul_pos d.st.coeff (rpow_pos_of_pos (pv t) d.Q)).trans_le ?_,pv⟩
  exact le_of_tendsto_of_tendsto (((r t).rpow L.q (Or.inr d.st.q)).const_mul _) (l t)
    (Eventually.of_forall fun i => row_lower (h i).hp (h i).ho (h i).hb (h i).ha
      (h i).hw (h i).hQ (s i).hv (s i).hu.pos (s i).dv (s i).left t)

end

section

/-! ## Convergence of the median, energy, and conditional operator -/

variable {D : ℕ → Data n} {d : Data n}

variable {x : ℕ → Pair} {z : Pair}

private theorem Conv.closed (L : Conv D d) (W : Window D)
    (s : ∀ i, normalized (D i).e (x i)) (b : Decay (fun i => (x i).1))
    (l : Tendsto x atTop (𝓝 z)) :
    normalized d.e z ∧ Tendsto (fun i => mass (D i).e (x i)) atTop (𝓝 (mass d.e z)) := by
  have lu (t : ℝ) : Tendsto (fun i => (x i).1 t) atTop (𝓝 (z.1 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto.comp l)).tendsto_at t
  have lv (t : ℝ) : Tendsto (fun i => (x i).2 t) atTop (𝓝 (z.2 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_snd.tendsto.comp l)).tendsto_at t
  have S i := (D i).sol (s i)
  obtain ⟨_,p,a⟩ := L.center W s
  obtain ⟨pu,pv⟩ := L.positive S lu lv (p.trans_le (ge_of_tendsto (lu 0) (Eventually.of_forall a)))
  obtain ⟨C,_,k,pk,h⟩ := b.power (fun i => (S i).hu.pos) (L.p.add_const 1)
    (add_pos d.st.p zero_lt_one) (fun i => add_pos (D i).st.p zero_lt_one)
  have lp t := (lu t).rpow (L.p.add_const 1) (Or.inl (pu t).ne')
  have ms : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  refine ⟨⟨pu,pv,?_,?_,?_⟩,?_⟩
  · have r : Tendsto (fun j => ∫ t, Real.sign t * (x j).1 t ^ ((D j).P+1)) atTop
        (𝓝 (∫ t, Real.sign t * z.1 t ^ (d.P+1))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun j => ms.aestronglyMeasurable.mul (energy_int (S j).hu).aestronglyMeasurable)
        (exp_int pk C) (fun j => ae_of_all _ fun t => ?_)
        (ae_of_all _ fun t => (lp t).const_mul _)
      have g : |Real.sign t| ≤ 1 := by
        rcases Real.sign_apply_eq t with e | e | e <;> simp [e]
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (rpow_pos_of_pos ((S j).hu.pos t) _).le]
      exact (mul_le_of_le_one_left (rpow_pos_of_pos ((S j).hu.pos t) _).le g).trans (h j t)
    exact tendsto_nhds_unique r (tendsto_const_nhds.congr fun i => (s i).2.2.1.symm)
  · intro t
    rw [tendsto_nhds_unique (lu t) (L.left S lv t),
      ← integral_sub_left_eq_self (fun y => d.G (t-y) * z.2 y ^ d.Q) volume t]
    simp only [sub_sub_cancel]
    rfl
  · intro t
    rw [tendsto_nhds_unique (lv t) (L.right S lu t),
      ← integral_add_left_eq_self (fun y => d.G (y-t) * z.1 y ^ d.P) t]
    simp only [add_sub_cancel_left]
    rfl
  exact (tendsto_integral_of_dominated_convergence _
    (fun i => (energy_int (S i).hu).aestronglyMeasurable) (exp_int pk C)
    (fun i => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (rpow_pos_of_pos ((S i).hu.pos t) _).le]
      exact h i t) (ae_of_all _ lp)).const_mul (area n)

private abbrev Data.K (d : Data n) (z : Pair) := Function.swap (kernel d.e z)

private theorem Conv.dominates (L : Conv D d) (s : ∀ i, (D i).S (x i).1 (x i).2)
    (b : Decay (fun i => (x i).1)) : ∃ e : Envelope, ∀ i, Dominated e ((D i).K (x i)) := by
  obtain ⟨C,pc,k,pk,h⟩ := b.power (fun i => (s i).hu.pos)
    (((L.p.mul L.q).sub_const 1).div_const 2) d.st.kpos (fun i => (D i).st.kpos)
  have t : Tendsto (fun i => θ (D i).Q) atTop (𝓝 (θ d.Q)) :=
    (L.q.const_sub 1).div_const 2
  have p (a : Data n) : 0 < 1 - θ a.Q := by unfold θ; linarith [a.st.q]
  have r := t.const_sub 1
  obtain ⟨w,m,iw,q,g⟩ := L.envelope (r.mul L.a) (r.mul L.b)
    (mul_pos (p d) d.st.ha) (mul_pos (p d) d.st.hb)
    (fun i => mul_pos (p _) (D i).st.ha) (fun i => mul_pos (p _) (D i).st.hb)
  have f := (tendsto_const_nhds (x := (1:ℝ))).max L.fa
  obtain ⟨B,pB,bB⟩ := upper (((f.div_const (area n/n)).rpow t
    (Or.inl (div_pos (factor_pos ..) d.st.coeff).ne')).mul_const (area n))
  have nn (z) := mul_nonneg (zero_le_one.trans pB) (q z)
  refine ⟨expEnvelope (measurable_const.mul m) (iw.const_mul B) nn pc pk,fun i =>
    ⟨((D i).st.joint (s i)).measK.comp measurable_swap,fun x y => ?_⟩⟩
  have a := (D i).st
  refine (a.bound (s i) y x).trans (mul_le_mul (h i x) ?_ (a.majorant.2.2 _) (mul_pos pc (exp_pos _)).le)
  change _ ≤ B * w (-(x-y)) + _
  rw [neg_sub]
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  exact mul_le_mul (bB i) ((le_abs_self _).trans (g i (y-x)))
    (positive_lag a.hp a.ho _ _ _) (zero_le_one.trans pB)

private theorem Conv.operators (L : Conv D d) (s : ∀ i, (D i).S (x i).1 (x i).2)
    (b : Decay (fun i => (x i).1)) (l : Tendsto x atTop (𝓝 z)) (m : normalized d.e z) :
    ∃ (T : ℕ → Operator) (A : Operator),
      (∀ i, hasKernel (T i) ((D i).K (x i))) ∧ hasKernel A (d.K z) ∧
      Tendsto T atTop (𝓝 A) ∧ IsCompactOperator A := by
  obtain ⟨e,g⟩ := L.dominates s b
  have k (t y : ℝ) : Tendsto (fun i => (D i).K (x i) t y) atTop (𝓝 (d.K z t y)) := by
    have lu := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto.comp l)).tendsto_at t
    have lv := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_snd.tendsto.comp l)).tendsto_at y
    exact ((lu.rpow ((L.p.sub_const 1).div_const 2) (Or.inl (m.1 t).ne')).mul
      (L.gl (t-y))).mul (lv.rpow ((L.q.sub_const 1).div_const 2) (Or.inl (m.2.1 y).ne'))
  have a : Dominated e (d.K z) :=
    ⟨measurable_of_tendsto_metrizable (fun i => (g i).1)
      (tendsto_pi_nhds.mpr fun y => k y.1 y.2),fun t y => le_of_tendsto (k t y).norm
        (Eventually.of_forall fun i => (g i).2 t y)⟩
  exact ⟨fun i => (g i).operator,a.operator,fun i => (g i).representation,a.representation,
    envelope_limit g a (fun i => (g i).representation) a.representation k⟩

private structure Limit (D : ℕ → Data n) (d : Data n) (x : ℕ → Pair) (z : Pair)
    (T : ℕ → Operator) (A : Operator) : Prop where
  params : Conv D d
  mem : ∀ i, normalized (D i).e (x i)
  sol : normalized d.e z
  fields : Tendsto x atTop (𝓝 z)
  energy : Tendsto (fun i => mass (D i).e (x i)) atTop (𝓝 (mass d.e z))
  reps : ∀ i, hasKernel (T i) ((D i).K (x i))
  rep : hasKernel A (d.K z)
  ops : Tendsto T atTop (𝓝 A)
  compact : IsCompactOperator A

private theorem Conv.extract (L : Conv D d) (s : ∀ i, normalized (D i).e (x i))
    {E : ℝ} (b : ∀ i, Joint.S (D i).P (x i).1 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z T A, Limit (D ∘ φ) d (x ∘ φ) z T A := by
  obtain ⟨φ,p,⟨W⟩⟩ := L.window
  have h := L.sub p
  have m : ∀ i, normalized ((D ∘ φ) i).e ((x ∘ φ) i) := fun i => s _
  have g := h.locate W m (E := E) (fun i => b _)
  obtain ⟨ψ,q,y,l⟩ := h.precompact (x := x ∘ φ) (fun i => (D _).sol (m i)) g
  obtain ⟨W'⟩ := W.sub ψ
  have r : ∀ i, normalized (((D ∘ φ) ∘ ψ) i).e (((x ∘ φ) ∘ ψ) i) := fun i => m _
  have k : Decay (fun i => (((x ∘ φ) ∘ ψ) i).1) := by
    obtain ⟨a,u,b,v,t⟩ := g
    exact ⟨a,u,b,v,fun i => t (ψ i)⟩
  obtain ⟨j,e⟩ := (h.sub q).closed W' r k l
  obtain ⟨T,A,w,o,c,co⟩ := (h.sub q).operators (fun i => (D _).sol (r i)) k l j
  exact ⟨φ ∘ ψ,p.comp q,y,T,A,h.sub q,r,j,l,e,w,o,c,co⟩

section Index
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

private theorem local_spectrum (h : IsUnweightedSymmetric e) (ho : e.α < 2)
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

end Index

variable {T : ℕ → Operator} {A : Operator}

private theorem Limit.index (h : Limit D d x z T A) {M : ℕ}
    (b : ∀ i, ∃ k ≤ M, radialIndex (D i).e (x i) k) :
    ∃ k ≤ M, radialIndex d.e z k := by
  have v := (ContinuousLinearMap.continuous_singularValue M).continuousAt.tendsto.comp h.ops
  have t : Tendsto (fun i => threshold (D i).e) atTop (𝓝 (threshold d.e)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp (h.params.p.mul h.params.q)).inv₀
      (Real.sqrt_pos.2 (mul_pos d.st.p d.st.q)).ne'
  have a : (A.singularValue M : ℝ) ≤ threshold d.e := by
    refine le_of_tendsto_of_tendsto (NNReal.continuous_coe.continuousAt.tendsto.comp v)
      t (Eventually.of_forall fun i => ?_)
    obtain ⟨k,u,w⟩ := b i
    have j := (adjoint_index (D i).uw (D i).low (D i).small (h.mem i) (h.reps i) k).mp w
    exact (NNReal.coe_le_coe.mpr ((T i).antitone_singularValue u)).trans j.low
  obtain ⟨k,u,w⟩ := finite_index_of_le a
  exact ⟨k,u,(adjoint_index d.uw d.low d.small h.sol h.rep k).mpr w⟩

/-- The strict third-mode gap at the endpoint contradicts any convergent
sequence of nonoptimal solutions, even with different fractional orders. -/
private theorem Limit.no_bad (h : Limit D d x z T A) (q : d.Q = 1)
    (bad : ∀ i, 1 ≤ scaledThird (D i).e (T i)) : False := by
  have v := (ContinuousLinearMap.continuous_singularValue 2).continuousAt.tendsto.comp h.ops
  have b : 1 ≤ scaledThird d.e A := ge_of_tendsto
    ((h.params.p.mul h.params.q).mul ((NNReal.continuous_coe.continuousAt.tendsto.comp v).pow 2))
      (Eventually.of_forall bad)
  let E := d.e.toGlobal
  have f := (normalized_iff d.uw d.low).mp h.sol
  obtain ⟨_,F,_,hf,orbits,_⟩ := BareBridge.unconditional_classification_all E d.big.le q.ge d.low.le
  have u := (solves_of_fiber E f).1
  have w := (Unconditional.extremal_to_solves_unconditional E hf).1
  have o := (optimizerOfFields_extremal_and_orbit_of_solves_orbit E f hf
    (BareBridge.orbit_trans E (BareBridge.orbit_symm E (orbits _ u)) (orbits _ w))).1
  let y := Physical.of_optimizer E (α := d.α) rfl d.uw.1 d.uw.2 z f o
  let g := (y.extremizer d.low).point d.low
  have gap := g.gap
  obtain ⟨B,r,_,_,eq⟩ := local_spectrum d.uw d.low f
  have ab : A = B := by
    ext1 a
    apply Lp.ext
    filter_upwards [h.rep a,r a] with t i j
    exact i.2.trans j.2.symm
  subst B
  change 1 ≤ d.P*d.Q*(A.singularValue 2 : ℝ)^2 at b
  rw [eq] at b
  exact gap.not_ge b

end

section

/-! ## The scalar kernel at the linear endpoint

The effective kernel is an autocorrelation. A positive two-sided peak has
decreasing autocorrelation even if its two slopes differ. Split the product
into two contributions, each saturated when the second entry exceeds the
first. Translating one contribution leaves two pointwise monotone terms.
-/

private structure Peak (G : ℝ → ℝ) : Prop where
  m : Measurable G
  i : Integrable G
  mom : Integrable (fun x => |x| * G x)
  p : ∀ x, 0 ≤ G x
  pos : ∀ x, x ≠ 0 → 0 < G x
  right : StrictAntiOn G (Ioi 0)
  left : StrictMonoOn G (Iio 0)

private theorem Data.peak (d : Data n) : Peak d.G := by
  have h := d.st
  have r (z : ℝ) (hz : z ≠ 0) : exp (-|z|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))⟩
  have b {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (w : |x| ≤ |y|)
      (v : -d.b * max y 0 - d.a * max (-y) 0 < -d.b * max x 0 - d.a * max (-x) 0) :
      d.G y < d.G x := by
    simp only [G,lag,seriesLag,Compactness.cylG0,ite_eq_right hx,ite_eq_right hy]
    apply mul_lt_mul_of_pos_left _ h.hw
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (exp_lt_exp.mpr v)
      (Riesz.omega_mono h.hp h.ho.le 1 (r y hy) (r x hx) (exp_le_exp.mpr (neg_le_neg w)))
      (Riesz.omega_pos h.hp h.ho.le (r y hy)) (exp_pos _).le
  have mi := (lag_moment h.hp h.ho h.hb h.ha).const_mul (area n)
  refine ⟨measurable_const.mul (seriesLag_measurable ..),h.lagL,?_,
    fun z => mul_nonneg h.hw.le (positive_lag h.hp h.ho _ _ _),?_,?_,?_⟩
  · exact mi.congr (ae_of_all _ fun z => mul_left_comm _ _ _)
  · intro z hz
    simp only [G,lag,seriesLag,Compactness.cylG0,ite_eq_right hz]
    exact mul_pos h.hw (mul_pos (exp_pos _) (Riesz.omega_pos h.hp h.ho.le (r z hz)))
  · intro x hx y hy xy
    change 0 < x at hx
    change 0 < y at hy
    refine b hx.ne' hy.ne' (by rw [abs_of_pos hx,abs_of_pos hy]; exact xy.le) ?_
    rw [max_eq_left hx.le,max_eq_left hy.le,max_eq_right (neg_nonpos.mpr hx.le),
      max_eq_right (neg_nonpos.mpr hy.le)]
    nlinarith [h.hb]
  · intro x hx y hy xy
    change x < 0 at hx
    change y < 0 at hy
    refine b hy.ne hx.ne (by rw [abs_of_neg hx,abs_of_neg hy]; linarith) ?_
    rw [max_eq_right hx.le,max_eq_right hy.le,max_eq_left (neg_nonneg.mpr hx.le),
      max_eq_left (neg_nonneg.mpr hy.le)]
    nlinarith [h.ha]

private def corr (G : ℝ → ℝ) (x : ℝ) := ∫ t, G t * G (x+t)

private def part (a b : ℝ) := min a b * (2*a - min a b) / 2

private theorem parts (a b : ℝ) : part a b + part b a = a*b := by
  unfold part
  rw [min_comm b]
  cases le_total a b with
  | inl h => rw [min_eq_left h]; ring
  | inr h => rw [min_eq_right h]; ring

private theorem part_nn {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : 0 ≤ part a b :=
  div_nonneg (mul_nonneg (le_min p q) (by linarith [min_le_left a b])) (by norm_num)

private theorem part_lt {a b c : ℝ} (h : min a b < min a c) : part a b < part a c := by
  unfold part
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*a - min a c - min a b by
    linarith [min_le_left a c])]

section Correlation
variable {G : ℝ → ℝ} {x y : ℝ}

private theorem part_le {a b c : ℝ} (h : min a b ≤ min a c) : part a b ≤ part a c := by
  rcases h.eq_or_lt with e|e
  · unfold part; rw [e]
  exact (part_lt e).le

private theorem Peak.even (_h : Peak G) (x : ℝ) : corr G (-x) = corr G x := by
  unfold corr
  rw [← integral_add_left_eq_self (fun t => G t * G (-x+t)) x]
  simp only [neg_add_cancel_left,mul_comm (G (x+_))]

private theorem Peak.product (h : Peak G) (hx : 0 < x) :
    Integrable (fun t => G t * G (x+t)) := by
  let B := max (G (-(x/2))) (G (x/2))
  have p : 0 ≤ B := (h.p _).trans (le_max_left _ _)
  refine ((h.i.add (h.i.comp_add_left x)).const_mul B).mono'
    ((h.m.mul (h.m.comp (measurable_const.add measurable_id))).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (h.p _) (h.p _))]
  change _ ≤ B * (G t + G (x+t))
  rcases le_total t (-(x/2)) with b|b
  · have r : G t ≤ B := (h.left.monotoneOn (show t ∈ Iio (0:ℝ) by simp; linarith)
      (show -(x/2) ∈ Iio (0:ℝ) by simp; linarith) b).trans (le_max_left _ _)
    exact mul_le_mul r (le_add_of_nonneg_left (h.p _)) (h.p _) p
  have r : G (x+t) ≤ B := (h.right.antitoneOn (show x/2 ∈ Ioi (0:ℝ) by simp; linarith)
    (show x+t ∈ Ioi (0:ℝ) by simp; linarith) (by linarith)).trans (le_max_right _ _)
  rw [mul_comm]
  exact mul_le_mul r (le_add_of_nonneg_right (h.p _)) (h.p _) p

private def pieces (G : ℝ → ℝ) (x t : ℝ) :=
  part (G t) (G (x+t)) + part (G t) (G (-x+t))

private theorem split_corr (h : Peak G) (hx : 0 < x) :
    Integrable (pieces G x) ∧ corr G x = ∫ t, pieces G x t := by
  have k (f g : ℝ → ℝ) (m : Measurable f) (n : Measurable g)
      (p : ∀ t, 0 ≤ f t) (q : ∀ t, 0 ≤ g t) (i : Integrable (fun t => f t*g t)) :
      Integrable (fun t => part (f t) (g t)) := by
    refine i.mono' (by unfold part; fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (part_nn (p t) (q t)),←parts]
    exact le_add_of_nonneg_right (part_nn (q t) (p t))
  have m : Measurable (fun t => G (x+t)) := h.m.comp (measurable_const.add measurable_id)
  have a := k G (fun t => G (x+t)) h.m m h.p (fun t => h.p _) (h.product hx)
  have b := k (fun t => G (x+t)) G m h.m (fun t => h.p _) h.p
    (by simpa only [mul_comm] using h.product hx)
  have c : Integrable (fun t => part (G t) (G (-x+t))) := by
    simpa only [add_neg_cancel_left] using b.comp_add_left (-x)
  refine ⟨a.add c,?_⟩
  unfold pieces
  rw [corr,show (fun t => G t * G (x+t)) =
    (fun t => part (G t) (G (x+t)) + part (G (x+t)) (G t)) from funext fun _ => (parts ..).symm,
    integral_add a b,integral_add a c]
  rw [← integral_add_left_eq_self (fun t => part (G (x+t)) (G t)) (-x)]
  simp only [add_neg_cancel_left]

private theorem Peak.strict (h : Peak G) : StrictAntiOn (corr G) (Ioi 0) := by
  intro x hx y hy xy
  change 0 < x at hx
  change 0 < y at hy
  obtain ⟨a,u⟩ := split_corr h hx
  obtain ⟨b,v⟩ := split_corr h hy
  have e : ∀ᵐ t, 0 < pieces G x t - pieces G y t := by
    filter_upwards [volume.ae_ne 0,volume.ae_ne x,volume.ae_ne (-x)] with t ht tx nx
    apply sub_pos.mpr
    unfold pieces
    rcases ht.lt_or_gt with l|r
    · apply add_lt_add_of_le_of_lt
      · apply part_le
        rcases lt_or_gt_of_ne (show x+t ≠ 0 by intro z; apply nx; linarith) with s|s
        · exact le_min (min_le_left _ _) ((min_le_left _ _).trans
            (h.left l s (by linarith)).le)
        exact min_le_min_left _ (h.right s (show y+t ∈ Ioi (0:ℝ) by simp; linarith)
          (by linarith)).le
      · apply part_lt
        have w := h.left (show -x+t ∈ Iio (0:ℝ) by simp; linarith) l (by linarith)
        rw [min_eq_right w.le]
        exact (min_le_right _ _).trans_lt (h.left (show -y+t ∈ Iio (0:ℝ) by simp; linarith)
          (show -x+t ∈ Iio (0:ℝ) by simp; linarith) (by linarith))
    · apply add_lt_add_of_lt_of_le
      · apply part_lt
        have w := h.right r (show x+t ∈ Ioi (0:ℝ) by simp; linarith) (by linarith)
        rw [min_eq_right w.le]
        exact (min_le_right _ _).trans_lt (h.right (show x+t ∈ Ioi (0:ℝ) by simp; linarith)
          (show y+t ∈ Ioi (0:ℝ) by simp; linarith) (by linarith))
      · apply part_le
        rcases lt_or_gt_of_ne (show -x+t ≠ 0 by intro z; apply tx; linarith) with s|s
        · exact min_le_min_left _ (h.left (show -y+t ∈ Iio (0:ℝ) by simp; linarith)
            s (by linarith)).le
        exact le_min (min_le_left _ _) ((min_le_left _ _).trans (h.right s r (by linarith)).le)
  rw [u,v,← sub_pos,← integral_sub a b]
  exact (integral_nonneg_of_ae (e.mono fun _ z => z.le)).lt_of_ne fun z => by
    obtain ⟨t,p,q⟩ := (e.and ((integral_eq_zero_iff_of_nonneg_ae
      (e.mono fun _ z => z.le) (a.sub b)).mp z.symm)).exists
    exact p.ne' q

private theorem times {g f : ℝ → ℝ} (hg : Integrable g) (hgm : Measurable g)
    (hf : Integrable f) (hfm : Measurable f) :
    Integrable (Function.uncurry fun x z => g z * f (x+z)) (volume.prod volume) := by
  refine (integrable_prod_iff' (by unfold Function.uncurry; fun_prop)).mpr
    ⟨ae_of_all _ (fun z => (hf.comp_add_right z).const_mul (g z)), ?_⟩
  refine (hg.norm.mul_const (∫ x, ‖f x‖)).congr (ae_of_all _ fun z => ?_)
  dsimp only [Function.uncurry]
  simp_rw [norm_mul, integral_const_mul, integral_add_right_eq_self (fun x => ‖f x‖)]

private theorem Peak.integrable (h : Peak G) : Integrable (corr G) :=
  (times h.i h.m h.i h.m).integral_prod_left

private theorem Peak.nonneg (h : Peak G) (t) : 0 ≤ corr G t :=
  integral_nonneg fun _ => mul_nonneg (h.p _) (h.p _)

private theorem Peak.moment (h : Peak G) : Integrable (fun x => |x| * corr G x) := by
  have m : Measurable (fun t => |t| * G t) := (continuous_abs.measurable).mul h.m
  have a := times h.mom m h.i h.m
  have b := times h.i h.m h.mom m
  have k : Integrable (Function.uncurry fun x t => |x| * (G t * G (x+t)))
      (volume.prod volume) := by
    have g := h.m
    refine (a.add b).mono' (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun ⟨x,t⟩ => ?_)
    change ‖|x| * (G t * G (x+t))‖ ≤ |t| * G t * G (x+t) + G t * (|x+t| * G (x+t))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (h.p _) (h.p _)))]
    have u : |x| ≤ |t| + |x+t| := by simpa [add_comm] using abs_sub (x+t) t
    exact (mul_le_mul_of_nonneg_right u (mul_nonneg (h.p t) (h.p (x+t)))).trans_eq (by ring)
  simpa only [Function.uncurry,integral_const_mul,corr] using k.integral_prod_left

private theorem Peak.compose (h : Peak G) (f : ℝ → ℝ) (m : Measurable f) {B : ℝ}
    (b : ∀ t, ‖f t‖ ≤ B) (x : ℝ) :
    (∫ s, G (x-s) * ∫ t, G (t-s) * f t) = ∫ y, corr G (x-y) * f y := by
  let H := fun z t => G z * G (t + (z-x)) * f t
  have i : Integrable (Function.uncurry H) (volume.prod volume) := by
    have g := h.m
    have k : Integrable (Function.uncurry fun z t => G z * G (t+(z-x))) (volume.prod volume) := by
      refine (integrable_prod_iff (by unfold Function.uncurry; fun_prop)).mpr
        ⟨ae_of_all _ (fun z => (h.i.comp_add_right (z-x)).const_mul (G z)), ?_⟩
      refine (h.i.norm.mul_const (∫ t, ‖G t‖)).congr (ae_of_all _ fun z => ?_)
      dsimp only [Function.uncurry]
      simp_rw [norm_mul,integral_const_mul,integral_add_right_eq_self (fun t => ‖G t‖)]
    exact k.mul_bdd (m.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => b p.2)
  rw [← integral_sub_left_eq_self (fun s => G (x-s) * ∫ t, G (t-s) * f t) volume x]
  simp only [sub_sub_cancel]
  refine Eq.trans (b := ∫ z, ∫ t, H z t) ?_ ((integral_integral_swap i).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by
      dsimp only [H]; rw [show t-(x-z) = t+(z-x) by ring,mul_assoc])
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← h.even (x-t),corr,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun z => by
    dsimp only [H]; rw [show -(x-t)+z = t+(z-x) by ring])

end Correlation

/-- The limit is only assumed bounded. Finiteness of its energy will
follow from the reflected comparison. -/
private structure Front (K u : ℝ → ℝ) (P B : ℝ) : Prop where
  ki : Integrable K
  km : Measurable K
  kp : ∀ x, 0 ≤ K x
  ke : ∀ x, K (-x) = K x
  kd : StrictAntiOn K (Ioi 0)
  moment : Integrable (fun x => |x| * K x)
  big : 1 < P
  cont : Continuous u
  pos : ∀ x, 0 < u x
  bdd : ∀ x, u x ≤ B
  bot : Tendsto u atBot (𝓝 0)
  row : ∀ x, u x = ∫ y, K (x-y) * u y ^ P

namespace Front
variable {K u : ℝ → ℝ} {P B : ℝ} (h : Front K u P B)
include h

private theorem bp : 0 < B := (h.pos 0).trans_le (h.bdd 0)

private theorem row_int (x : ℝ) : Integrable (fun y => K (x-y) * u y ^ P) := by
  by_contra e
  exact (h.pos x).ne' ((h.row x).trans (integral_undef e))

private theorem shift_row (x : ℝ) : u x = ∫ t, K t * u (x-t) ^ P := by
  rw [h.row x,←integral_sub_left_eq_self (fun y => K (x-y) * u y ^ P) volume x]
  simp only [sub_sub_cancel]

end Front

end

section

/-! ## No monotone connection to the positive constant

For an increasing limit write f = u^P. The defect u - (∫ K) f is
nonnegative, and is strictly positive somewhere. Its integral on [-R,R]
is the integrated boundary flux of translates of f. Evenness makes the
limiting flux zero. The first moment is used only for this passage.
-/
section Flux
variable {f : ℝ → ℝ} {C b : ℝ}

private def flux (f : ℝ → ℝ) (R t : ℝ) := ∫ x in -R..R, f (x-t) - f x

private theorem flux_eq (c : Continuous f) (R t : ℝ) :
    flux f R t = ∫ y in 0..-t, f (R+y) - f (-R+y) := by
  have i (x y) := c.intervalIntegrable x y (μ := volume)
  rw [flux,intervalIntegral.integral_sub ((show Continuous (fun x => f (x-t)) by fun_prop).intervalIntegrable _ _) (i _ _),intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (i _ _) (i _ _) (i _ _),
    intervalIntegral.integral_sub ((show Continuous (fun y => f (R+y)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun y => f (-R+y)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left]
  simp only [add_zero,sub_eq_add_neg]

private theorem flux_bound (c : Continuous f) (a : ∀ t, ‖f t‖ ≤ C) (R t : ℝ) :
    ‖flux f R t‖ ≤ (C+C) * |t| := by
  rw [flux_eq c]
  rw [show |t| = |(-t)-0| by simp]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
    (norm_sub_le _ _).trans (add_le_add (a _) (a _))

private theorem flux_limit_line (c : Continuous f) (a : ∀ t, ‖f t‖ ≤ C)
    (l : Tendsto f atBot (𝓝 0)) (r : Tendsto f atTop (𝓝 b)) (t : ℝ) :
    Tendsto (fun R => flux f R t) atTop (𝓝 (-t*b)) := by
  simp_rw [flux_eq c]
  have z : Tendsto (fun R => ∫ y in 0..-t, f (R+y) - f (-R+y)) atTop
      (𝓝 (∫ _y : ℝ in 0..-t, b)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C+C)
      (Eventually.of_forall fun _ => by fun_prop) (Eventually.of_forall fun _ =>
        ae_of_all _ fun _ _ => (norm_sub_le _ _).trans (add_le_add (a _) (a _)))
      intervalIntegrable_const (ae_of_all _ fun y _ => ?_)
    simpa using (r.comp (tendsto_atTop_add_const_right _ y tendsto_id)).sub
      (l.comp (tendsto_atBot_add_const_right _ y tendsto_neg_atTop_atBot))
  simpa using z

end Flux

namespace Front
variable {K u : ℝ → ℝ} {P B : ℝ} (h : Front K u P B)
include h

private theorem lag_pos {t : ℝ} (p : t ≠ 0) : 0 < K t := by
  have a (x : ℝ) (q : 0 < x) : 0 < K x :=
    (h.kp (x+1)).trans_lt (h.kd q (show 0 < x+1 by linarith) (lt_add_one _))
  rcases p.lt_or_gt with e|e
  · rw [← h.ke t]
    exact a _ (neg_pos.mpr e)
  exact a _ e

private theorem flux_integrable {f : ℝ → ℝ} {C : ℝ} (c : Continuous f) (a : ∀ t, ‖f t‖ ≤ C)
    {R : ℝ} (_p : 0 ≤ R) :
    Integrable (Function.uncurry fun x t => K t * (f (x-t)-f x))
      ((volume.restrict (Ioc (-R) R)).prod volume) := by
  have i := (integrable_const (μ := volume.restrict (Ioc (-R) R)) (1:ℝ)).mul_prod h.ki
  refine (i.mul_bdd (g := fun z : ℝ × ℝ => f (z.1-z.2)-f z.1) (c := C+C) (by fun_prop)
    (ae_of_all _ fun z => (norm_sub_le _ _).trans (add_le_add (a _) (a _)))).congr ?_
  exact ae_of_all _ fun _ => by simp [Function.uncurry]

private theorem flux_zero {f : ℝ → ℝ} {C b : ℝ} (c : Continuous f) (a : ∀ t, ‖f t‖ ≤ C)
    (l : Tendsto f atBot (𝓝 0)) (r : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun R => ∫ x in -R..R, ∫ t, K t * (f (x-t)-f x)) atTop (𝓝 0) := by
  have z : (∫ t, K t * (-t*b)) = 0 := by
    have e := integral_neg_eq_self (fun t => K t * (-t*b)) volume
    simp only [h.ke,neg_neg] at e
    have w : (∫ t, K t * (-t*b)) = -(∫ t, K t * (t*b)) := by
      simp only [neg_mul,mul_neg,integral_neg]
    linarith
  rw [← z]
  have u : Tendsto (fun R => ∫ t, K t * flux f R t) atTop (𝓝 (∫ t, K t * (-t*b))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (h.moment.const_mul (C+C))
      (ae_of_all _ fun t => (flux_limit_line c a l r t).const_mul _)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with R p
      have e := (h.flux_integrable c a p).integral_prod_right
      simp only [Function.uncurry,integral_const_mul] at e
      simp only [flux,intervalIntegral.integral_of_le (neg_le_self p)]
      exact e.aestronglyMeasurable
    · refine Eventually.of_forall fun R => ae_of_all _ fun t => ?_
      rw [norm_mul,Real.norm_of_nonneg (h.kp t)]
      exact (mul_le_mul_of_nonneg_left (flux_bound c a R t) (h.kp t)).trans_eq (by ring)
  apply u.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R p
  simp only [flux,intervalIntegral.integral_of_le (neg_le_self p)]
  rw [integral_integral_swap (h.flux_integrable c a p)]
  simp only [integral_const_mul]

private theorem nonmonotone : ¬ Monotone u := by
  intro m
  have q := zero_lt_one.trans h.big
  let L := ⨆ x, u x
  have b : BddAbove (range u) := ⟨B,by rintro _ ⟨x,rfl⟩; exact h.bdd x⟩
  have hi (x) : u x ≤ L := le_ciSup b x
  have p := (h.pos 0).trans_le (hi 0)
  have r : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup m b
  let f := fun x => u x ^ P
  have c : Continuous f := h.cont.rpow_const (fun x => Or.inl (h.pos x).ne')
  have a (t) : ‖f t‖ ≤ B^P := by
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (h.pos t) P).le]
    exact Real.rpow_le_rpow (h.pos t).le (h.bdd t) q.le
  have l : Tendsto f atBot (𝓝 0) := by
    simpa only [Real.zero_rpow q.ne'] using h.bot.rpow_const (Or.inr q.le)
  have w : Tendsto f atTop (𝓝 (L^P)) := r.rpow_const (Or.inr q.le)
  let I := ∫ t, K t
  have e : L = I * L^P := by
    have k : Tendsto (fun x => ∫ t, K t * f (x-t)) atTop (𝓝 (∫ t, K t * L^P)) := by
      have mk := h.km
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun _ => by fun_prop)
        (Eventually.of_forall fun x => ae_of_all _ fun t => ?_) (h.ki.norm.mul_const (B^P))
        (ae_of_all _ fun t => (w.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).const_mul _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (a _) (norm_nonneg _)
    rw [integral_mul_const] at k
    exact tendsto_nhds_unique r (k.congr fun x => (h.shift_row x).symm)
  have ip : 0 < I := pos_of_mul_pos_left (e ▸ p : 0 < I*L^P) (rpow_pos_of_pos p _).le
  let D := fun x => u x - I*f x
  have cd : Continuous D := h.cont.sub (continuous_const.mul c)
  have rel (x) : D x = (I*u x) * (L^(P-1) - u x^(P-1)) := by
    have v : I * L^(P-1) = 1 := by
      rw [Real.rpow_sub_one p.ne',←mul_div_assoc,←e,div_self p.ne']
    unfold D f
    rw [mul_sub,mul_right_comm I (u x),v,one_mul,mul_assoc I,
      Real.rpow_sub_one (h.pos x).ne',mul_div_cancel₀ _ (h.pos x).ne']
  have nn (x) : 0 ≤ D x := by
    rw [rel]
    exact mul_nonneg (mul_pos ip (h.pos _)).le
      (sub_nonneg.mpr (Real.rpow_le_rpow (h.pos _).le (hi x) (sub_pos.mpr h.big).le))
  obtain ⟨x,hx⟩ := (h.bot.eventually (gt_mem_nhds p)).exists
  have j : 0 < D x := by
    rw [rel]
    exact mul_pos (mul_pos ip (h.pos _)) (sub_pos.mpr
      (Real.rpow_lt_rpow (h.pos _).le hx (sub_pos.mpr h.big)))
  have g : 0 < ∫ t in x..x+1, D t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (lt_add_one x) (continuousOn_const (c := (0:ℝ))) cd.continuousOn (fun t _ => nn t)
      ⟨x,left_mem_Icc.mpr (lt_add_one _).le,j⟩
  have eq : D = fun x => ∫ t, K t * (f (x-t)-f x) := by
    ext y
    have i : Integrable (fun t => K t*f (y-t)) :=
      h.ki.mul_bdd (by fun_prop) (ae_of_all _ fun _ => a _)
    simp_rw [mul_sub]
    rw [integral_sub i (h.ki.mul_const _),integral_mul_const]
    exact congrArg (· - I*f y) (h.shift_row y)
  apply g.not_ge
  have lim := h.flux_zero c a l w
  rw [← eq] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop (-x),eventually_ge_atTop (x+1)] with R r₁ r₂
  exact intervalIntegral.integral_mono_interval (by linarith) (lt_add_one _).le r₂
    (ae_of_all _ nn) (cd.intervalIntegrable _ _)
end Front

/-! ## Reflection on the logarithmic radius line -/
private def Ahead (u : ℝ → ℝ) (m : ℝ) := ∀ x < m, u x ≤ u (2*m-x)

private def reflected (K u : ℝ → ℝ) (P m x y : ℝ) :=
  (K (x-y)-K (2*m-x-y)) * (u y ^ P - u (2*m-y) ^ P)

private theorem fold_half {f : ℝ → ℝ} (i : Integrable f) (m : ℝ) :
    (∫ t, f t) = ∫ t in Iio m, f t + f (2*m-t) := by
  rw [integral_add i.integrableOn (i.comp_sub_left (2*m)).integrableOn,
    ← integral_add_compl (s := Iio m) measurableSet_Iio i,compl_Iio,
    integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_indicator (f := fun t => f (2*m-t)) measurableSet_Iio]
  congr 1
  rw [← integral_sub_left_eq_self ((Ioi m).indicator f) volume (2*m)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases a : t < m
  · rw [indicator_of_mem (mem_Iio.mpr a),indicator_of_mem
      (show 2*m-t ∈ Ioi m by simp; linarith)]
  rw [indicator_of_notMem (show t ∉ Iio m from a),indicator_of_notMem
    (show 2*m-t ∉ Ioi m by simp; linarith)]

namespace Front
variable {K u : ℝ → ℝ} {P B : ℝ} (h : Front K u P B)
include h

private theorem fold (m x : ℝ) :
    Integrable (reflected K u P m x) ∧
    u x - u (2*m-x) = ∫ t in Iio m, reflected K u P m x t := by
  let g := fun y => K (x-y) * u y ^ P - K (2*m-x-y) * u y ^ P
  have i : Integrable g := (h.row_int x).sub (h.row_int (2*m-x))
  have w : reflected K u P m x = fun y => g y + g (2*m-y) := by
    ext y
    dsimp only [reflected,g]
    rw [show x-(2*m-y) = -(2*m-x-y) by ring,show 2*m-x-(2*m-y) = -(x-y) by ring,h.ke,h.ke]
    ring
  rw [w]
  refine ⟨i.add (i.comp_sub_left _),?_⟩
  rw [← fold_half i,h.row x,h.row (2*m-x),← integral_sub (h.row_int _) (h.row_int _)]

private theorem reflection_pos {x m y : ℝ} (a : x < m) (b : y < m) (e : y ≠ x) :
    K (2*m-x-y) < K (x-y) := by
  have j : |x-y| < 2*m-x-y := abs_lt.mpr ⟨by linarith,by linarith⟩
  have k := abs_pos.mpr (sub_ne_zero.mpr e.symm)
  have l := h.kd k (k.trans j) j
  have e' : K |x-y| = K (x-y) := by
    rcases le_total 0 (x-y) with s|s
    · rw [abs_of_nonneg s]
    rw [abs_of_nonpos s,h.ke]
  rwa [e'] at l

private theorem strict {m : ℝ} (a : Ahead u m) (ne : ¬ ∀ x < m, u x = u (2*m-x)) :
    ∀ x < m, u x < u (2*m-x) := by
  intro x hx
  apply (a x hx).lt_of_ne
  intro eq
  obtain ⟨i,w⟩ := h.fold m x
  have q := zero_lt_one.trans h.big
  have n : 0 ≤ᵐ[volume.restrict (Iio m)] fun y => -reflected K u P m x y := by
    filter_upwards [ae_restrict_mem measurableSet_Iio,ae_restrict_of_ae (s := Iio m)
      (volume.ae_ne x)] with t ht tx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr
      (h.reflection_pos hx ht tx)).le (sub_nonpos.mpr (rpow_le_rpow (h.pos t).le (a t ht) q.le)))
  have z : (∫ y in Iio m, -reflected K u P m x y) = 0 := by
    rw [integral_neg,← w,eq,sub_self,neg_zero]
  have k : u =ᵐ[volume.restrict (Iio m)] fun t => u (2*m-t) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae n i.neg.integrableOn).mp z,
      ae_restrict_mem measurableSet_Iio,ae_restrict_of_ae (s := Iio m) (volume.ae_ne x)] with t e ht tx
    exact (a t ht).eq_of_not_lt fun l => (mul_neg_of_pos_of_neg
      (sub_pos.mpr (h.reflection_pos hx ht tx))
      (sub_neg.mpr (rpow_lt_rpow (h.pos t).le l q))).ne (neg_eq_zero.mp e)
  exact ne fun t ht => Measure.eqOn_open_of_ae_eq k isOpen_Iio h.cont.continuousOn
    (h.cont.comp (continuous_const.sub continuous_id)).continuousOn
    (show t ∈ Iio m from ht)
end Front

end

section

/-! A failed plane has a point with at least half the maximal defect.
The integral test there first confines the point to a compact interval,
then permits passage to the limit at a strict plane. -/
private def testWeight (u : ℝ → ℝ) (P m : ℝ) (y : ℝ) :=
  if y < m ∧ u (2*m-y) < u y then P*u y^(P-1) else 0

private def testMass (K u : ℝ → ℝ) (P m x : ℝ) :=
  ∫ t, K t * testWeight u P m (x-t)

namespace Front
variable {K u : ℝ → ℝ} {P B : ℝ} (h : Front K u P B)
include h

private theorem weight_m (m : ℝ) : Measurable (testWeight u P m) := by
  have mu := h.cont.measurable
  exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_lt (mu.comp (measurable_const.sub measurable_id)) mu))
      (measurable_const.mul (mu.pow_const _)) measurable_const

private theorem weight_nn (m t : ℝ) : 0 ≤ testWeight u P m t := by
  have p := zero_lt_one.trans h.big
  unfold testWeight
  split
  · exact (mul_pos p (rpow_pos_of_pos (h.pos t) _)).le
  exact le_rfl

private theorem weight_le (m t : ℝ) : testWeight u P m t ≤ P*u t^(P-1) := by
  unfold testWeight
  split
  · exact le_rfl
  exact (mul_pos (zero_lt_one.trans h.big) (rpow_pos_of_pos (h.pos t) _)).le

private theorem weight_norm (m t : ℝ) : ‖testWeight u P m t‖ ≤ P*B^(P-1) := by
  rw [Real.norm_of_nonneg (h.weight_nn _ _)]
  exact (h.weight_le _ _).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (h.pos _).le
    (h.bdd _) (sub_pos.mpr h.big).le) (zero_lt_one.trans h.big).le)

private theorem reflected_le {m x y M : ℝ} (a : x < m) (b : y < m) (e : y ≠ x)
    (_p : 0 < M) (g : u y - u (2*m-y) ≤ M) :
    reflected K u P m x y ≤ K (x-y) * testWeight u P m y * M := by
  have w := sub_pos.mpr (h.reflection_pos a b e)
  have q := zero_lt_one.trans h.big
  unfold reflected testWeight
  split
  · rename_i k
    have c := Secant.d_m_mono h.big.le (h.pos y).le (h.pos (2*m-y)).le le_rfl k.2.le
    rw [Secant.d_m_diag] at c
    rw [←Secant.d_m_identity q,←mul_assoc]
    exact mul_le_mul (mul_le_mul (sub_le_self _ (h.kp _)) c
      (Secant.d_m_pos q (h.pos _) (h.pos _)).le (h.kp _)) g (sub_pos.mpr k.2).le
        (mul_nonneg (h.kp _) (mul_pos q (rpow_pos_of_pos (h.pos _) _)).le)
  · rename_i k
    rw [mul_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos w.le (sub_nonpos.mpr (rpow_le_rpow (h.pos _).le
      (le_of_not_gt fun z => k ⟨b,z⟩) q.le))

private theorem obstruction {m : ℝ} (bad : ¬ Ahead u m) :
    ∃ x < m, 1/2 < testMass K u P m x := by
  let S := (fun x => u x-u (2*m-x)) '' Iio m
  have b : BddAbove S := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (sub_le_self _ (h.pos _).le).trans (h.bdd x)
  unfold Ahead at bad
  push Not at bad
  obtain ⟨y,hy,hb⟩ := bad
  have p : 0 < sSup S := (sub_pos.mpr hb).trans_le (le_csSup b ⟨y,hy,rfl⟩)
  obtain ⟨_,⟨x,hx,rfl⟩,v⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,y,hy,rfl⟩)
    (half_lt_self p)
  obtain ⟨i,j⟩ := h.fold m x
  have k : Integrable (fun t => K (x-t) * testWeight u P m t) :=
    (h.ki.comp_sub_left x).mul_bdd (h.weight_m m).aestronglyMeasurable
      (ae_of_all _ (h.weight_norm m))
  have r : u x-u (2*m-x) ≤ (∫ t, K (x-t) * testWeight u P m t) * sSup S := by
    rw [j,←integral_mul_const]
    refine le_trans (integral_mono_ae i.integrableOn (k.mul_const (sSup S)).integrableOn ?_)
      (setIntegral_le_integral (k.mul_const _) (ae_of_all _ fun t =>
        mul_nonneg (mul_nonneg (h.kp _) (h.weight_nn _ _)) p.le))
    filter_upwards [ae_restrict_mem measurableSet_Iio,ae_restrict_of_ae (s := Iio m)
      (volume.ae_ne x)] with t ht tx
    exact h.reflected_le hx ht tx p (le_csSup b ⟨t,ht,rfl⟩)
  rw [←integral_sub_left_eq_self (fun t => K (x-t)*testWeight u P m t) volume x] at r
  simp only [sub_sub_cancel] at r
  refine ⟨x,hx,lt_of_mul_lt_mul_right ?_ p.le⟩
  rw [show (1:ℝ)/2*sSup S = sSup S / 2 by ring]
  exact v.trans_le r

private theorem far : ∃ r : ℝ, ∀ x ≤ r, ∀ m, testMass K u P m x < 1/2 := by
  have q := sub_pos.mpr h.big
  have p := zero_lt_one.trans h.big
  have c := h.cont
  let F := fun x t => K t * (P * u (x-t) ^ (P-1))
  have j (x) : Integrable (F x) := h.ki.mul_bdd (g := fun t => P*u (x-t)^(P-1))
    (c := P*B^(P-1)) ((measurable_const.mul
      ((c.measurable.comp (measurable_const.sub measurable_id)).pow_const _)).aestronglyMeasurable) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (mul_pos p (rpow_pos_of_pos (h.pos _) _)).le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (h.pos _).le (h.bdd _) q.le) p.le)
  have l : Tendsto (fun x => ∫ t, F x t) atBot (𝓝 0) := by
    rw [←integral_zero ℝ ℝ]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun x => (j x).aestronglyMeasurable)
      (Eventually.of_forall fun x => ae_of_all _ fun t => ?_)
      (h.ki.mul_const (P*B^(P-1))) (ae_of_all _ fun t => ?_)
    · unfold F
      rw [Real.norm_of_nonneg (mul_nonneg (h.kp _) (mul_pos p (rpow_pos_of_pos (h.pos _) _)).le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_rpow
        (h.pos _).le (h.bdd _) q.le) p.le) (h.kp _)
    have bot : Tendsto (fun n : ℝ => u (n-t)) atBot (𝓝 0) := by
      simpa only [sub_eq_add_neg,Function.comp_def,id_eq] using
        h.bot.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id)
    simpa only [F,Real.zero_rpow q.ne',mul_zero] using
      ((bot.rpow_const
        (Or.inr q.le)).const_mul P).const_mul (K t)
  obtain ⟨r,b⟩ := eventually_atBot.mp (l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨r,fun x hx m => lt_of_le_of_lt ?_ (b x hx)⟩
  exact integral_mono (h.ki.mul_bdd ((h.weight_m m).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun t => h.weight_norm m (x-t))) (j x)
      (fun t => mul_le_mul_of_nonneg_left (h.weight_le m _) (h.kp _))

private theorem small {m x : ℝ} (a : ∀ t < m, u t < u (2*m-t))
    {s y : ℕ → ℝ} (b : Tendsto s atTop (𝓝 m)) (l : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => testMass K u P (s i) (y i)) atTop (𝓝 0) := by
  unfold testMass
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun i => h.ki.aestronglyMeasurable.mul (((h.weight_m (s i)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable))
    (h.ki.norm.mul_const (P*B^(P-1))) (fun i => ae_of_all _ fun t => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.weight_norm _ _) (norm_nonneg _)
  filter_upwards [volume.ae_ne (x-m)] with t ht
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne (show x-t ≠ m by intro e; apply ht; linarith) with w|w
  · have c := ((h.cont.tendsto _).comp (l.sub_const t)).eventually_lt
      ((h.cont.tendsto _).comp ((b.const_mul 2).sub (l.sub_const t))) (a _ w)
    filter_upwards [c] with i hi
    rw [testWeight,ite_eq_right (fun z => hi.not_ge z.2.le),mul_zero]
  filter_upwards [b.eventually_lt (l.sub_const t) w] with i hi
  rw [testWeight,ite_eq_right (fun z => hi.not_ge z.1.le),mul_zero]

private theorem right_zero : Tendsto u atTop (𝓝 0) := by
  by_contra n
  let S := {m | Ahead u m}
  have closed : IsClosed S := by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro m bad
    change ¬ Ahead u m at bad
    unfold Ahead at bad
    push Not at bad
    obtain ⟨x,a,b⟩ := bad
    have c : Continuous (fun r : ℝ => u (2*r-x)) := by
      have i := h.cont
      fun_prop
    filter_upwards [lt_mem_nhds a,(c.tendsto m).eventually (gt_mem_nhds b)] with r ar br
    exact fun z => (show u (2*r-x) < u x from br).not_ge (z x ar)
  obtain ⟨r,g⟩ := h.far
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro m hm
    have strict := h.strict hm (by
      intro symm
      apply n
      have c : Tendsto (fun x : ℝ => 2*m-x) atTop atBot :=
        by simpa only [sub_eq_add_neg,add_comm] using
          (tendsto_atBot_add_const_right atTop (2*m) tendsto_neg_atTop_atBot)
      refine (h.bot.comp c).congr' ?_
      filter_upwards [eventually_gt_atTop m] with x hx
      simpa only [Function.comp_apply,sub_sub_cancel] using symm (2*m-x) (by linarith))
    by_contra bad
    have f : ∃ᶠ s in 𝓝 m, s ∉ S := not_eventually.mp bad
    obtain ⟨s,l,q⟩ := exists_seq_forall_of_frequently f
    choose y a b using fun i => h.obstruction (show ¬ Ahead u (s i) from q i)
    have k : ∀ᶠ i in atTop, y i ∈ Icc r (m+1) := by
      filter_upwards [l.eventually (gt_mem_nhds (lt_add_one m))] with i e
      exact ⟨le_of_not_ge (fun w => (b i).not_ge (g _ w _).le),(a i).le.trans (le_of_lt e)⟩
    obtain ⟨x,_,φ,t,hx⟩ := isCompact_Icc.tendsto_subseq' k.frequently
    have lim := h.small strict (l.comp t.tendsto_atTop) hx
    exact (show (0:ℝ) < 1/2 by norm_num).not_ge
      (ge_of_tendsto lim (Eventually.of_forall fun i => (b _).le))
  have a : r ∈ S := by
    by_contra k
    obtain ⟨x,u,v⟩ := h.obstruction k
    exact v.not_ge (g x u.le r).le
  have all := IsClopen.eq_univ (show IsClopen S from ⟨closed,op⟩) ⟨r,a⟩
  apply h.nonmonotone
  intro x y xy
  rcases xy.eq_or_lt with e|e
  · exact (congrArg u e).le
  have w : Ahead u ((x+y)/2) := show (x+y)/2 ∈ S by rw [all]; trivial
  simpa only [show 2*((x+y)/2)-x = y by ring] using w x (by linarith)
end Front

/-! ## Selection without an index or mass bound -/

variable {D : ℕ → Data n} {d : Data n}

private theorem Conv.select (L : Conv D d) {u v : ℕ → ℝ → ℝ} (s : ∀ i, (D i).S (u i) (v i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ℝ → ℝ, ∀ t, Tendsto (fun i => u (φ i) t) atTop (𝓝 (U t)) := by
  let A := fun (i : ℕ) t => exp (-(D i).a*t)
  let w := fun i t => 1 - 1/(1 + A i t * u i t)
  have p (i t) : 0 < A i t * u i t := mul_pos (exp_pos _) ((s i).hu.pos t)
  have q (i t) : 0 < 1 + A i t * u i t := add_pos zero_lt_one (p i t)
  have hw i t : 0 < w i t := sub_pos.mpr ((div_lt_iff₀ (q i t)).mpr (by linarith [p i t]))
  have k (i) : Antitone (w i) := by
    intro x y xy
    unfold w
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (q i y)
    apply add_le_add_right
    rcases xy.eq_or_lt with e|e
    · rw [e]
    refine (mul_le_mul_of_nonneg_left ((s i).du x y e) (exp_pos _).le).trans_eq ?_
    rw [←mul_assoc]
    unfold A
    rw [←exp_add,show -(D i).a*y+(D i).a*(y-x) = -(D i).a*x by ring]
  obtain ⟨φ,f,h,_,_,l⟩ := helly (P := fun _ => 1) hw (fun i t =>
    sub_le_self _ (one_div_pos.mpr (q i t)).le) k (fun _ => zero_lt_one)
  simp only [Real.rpow_one] at l
  refine ⟨φ,h,fun t => (1/(1-f t)-1)/exp (-d.a*t),fun t => ?_⟩
  have a : Tendsto (fun i => A (φ i) t) atTop (𝓝 (exp (-d.a*t))) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((L.sub h).a.neg.mul_const t)
  have b : 0 < 1-f t := by
    obtain ⟨B,pB,b⟩ := upper ((a.mul (L.sub h).cu).const_add 1)
    refine (one_div_pos.mpr (zero_lt_one.trans_le pB)).trans_le
      (ge_of_tendsto ((l t).const_sub 1) (Eventually.of_forall fun i => ?_))
    change 1 / B ≤ 1 - w (φ i) t
    unfold w
    rw [sub_sub_cancel]
    exact one_div_le_one_div_of_le (q _ _) ((add_le_add_right (mul_le_mul_of_nonneg_left
      ((D _).st.maxima (s _) t).1 (exp_pos _).le) _).trans (b i))
  refine ((((tendsto_const_nhds (x := (1:ℝ))).div ((l t).const_sub 1) b.ne').sub_const 1).div
    a (exp_pos _).ne').congr fun i => ?_
  have pa : 0 < A (φ i) t := exp_pos _
  change (1/(1-w (φ i) t)-1)/A (φ i) t = _
  simp only [w,sub_sub_cancel,one_div,inv_inv,add_sub_cancel_left,mul_div_cancel_left₀ _ pa.ne']

end

section

/-! ## An index-free energy bound near the linear endpoint -/

variable {D : ℕ → Data n} {d : Data n}

private theorem Conv.dip (L : Conv D d) (q : d.Q = 1) {u v : ℕ → ℝ → ℝ}
    (s : ∀ i, (D i).S (u i) (v i)) {U : ℝ → ℝ}
    (l : ∀ t, Tendsto (fun i => u i t) atTop (𝓝 (U t)))
    (a : Tendsto U atBot (𝓝 0)) (p : 0 < U 0) : Tendsto U atTop (𝓝 0) := by
  let V := fun t => ∫ y, d.G (y-t) * U y ^ d.P
  have r (t) : Tendsto (fun i => v i t) atTop (𝓝 (V t)) := L.right s l t
  obtain ⟨pu,pv⟩ := L.positive s l r p
  have b (t) : U t ≤ d.U := le_of_tendsto_of_tendsto (l _) L.cu
    (Eventually.of_forall fun i => ((D i).st.maxima (s i) t).1)
  have m : Measurable U := measurable_of_tendsto_metrizable
    (fun i => (s i).hu.diff.continuous.measurable) (tendsto_pi_nhds.mpr l)
  have f (t) : ‖U t ^ d.P‖ ≤ d.U ^ d.P := by
    rw [Real.norm_of_nonneg (rpow_pos_of_pos (pu _) _).le]
    exact rpow_le_rpow (pu t).le (b _) d.st.p.le
  have g := d.peak
  have cm : Measurable (corr d.G) := by
    have k : Measurable (fun z : ℝ × ℝ => d.G z.2 * d.G (z.1+z.2)) :=
      (g.m.comp measurable_snd).mul (g.m.comp (measurable_fst.add measurable_snd))
    exact k.stronglyMeasurable.integral_prod_right'.measurable
  have row (t) : U t = ∫ y, corr d.G (t-y) * U y ^ d.P := by
    have j := tendsto_nhds_unique (l t) (L.left s r t)
    simp only [q,Real.rpow_one] at j
    exact j.trans (g.compose _ (m.pow_const d.P) f t)
  have uc : Continuous U := by
    have k := (MovingPlanes.uniform_lag g.integrable
      (memLp_top_of_bound (m.pow_const d.P).aestronglyMeasurable _ (ae_of_all _ f))).continuous
    exact k.congr fun t => (row t).symm
  exact Front.right_zero (K := corr d.G) (P := d.P) (B := d.U)
    ⟨g.integrable,cm,g.nonneg,g.even,g.strict,g.moment,d.big,uc,pu,b,a,row⟩

private theorem left_low {a b α ω P Q F η : ℝ} {u v : ℝ → ℝ}
    (h : Strip n α a b ω P Q) (s : Sol n α a b ω P Q u v)
    (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F) (l : ∀ t < 0, u t < η)
    (t : ℝ) (ht : t ≤ -1) : u t ≤ F * exp (-(a/2)*(-1-t)) * cap n ω P Q := by
  have pf := zero_lt_one.trans_le f
  rcases V _ _ s (Iio 0) isPreconnected_Iio (fun y hy => (l y hy).le) with g|g
  · have k : Tendsto (fun r => F*u r) atBot (𝓝 0) := by simpa using s.hu.left.const_mul F
    apply False.elim
    apply (s.hu.pos (-1)).not_ge
    apply ge_of_tendsto k
    filter_upwards [eventually_le_atBot (-1:ℝ)] with r hr
    exact (g r (show r < 0 by linarith) (-1) (by norm_num : (-1:ℝ) < 0) hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pf.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (mul_pos h.ha h.q)).le)
          (sub_nonneg.mpr hr)))) (s.hu.pos _).le)
  exact (g t (show t < 0 by linarith) (-1) (by norm_num : (-1:ℝ) < 0) ht).trans
    (mul_le_mul_of_nonneg_left (h.maxima s _).1 (mul_pos pf (exp_pos _)).le)

private theorem Conv.first_limit (L : Conv D d) (W : Window D) {u v : ℕ → ℝ → ℝ}
    (s : ∀ i, (D i).S (u i) (v i)) (first : ∀ i t, t < 0 → u i t < W.η)
    {U : ℝ → ℝ} (l : ∀ t, Tendsto (fun i => u i t) atTop (𝓝 (U t))) :
    Tendsto U atBot (𝓝 0) := by
  have k : Tendsto (fun t : ℝ => W.F * exp (-(d.a/2)*(-1-t)) * d.U) atBot (𝓝 0) := by
    have z : Tendsto (fun t : ℝ => -1-t) atBot atTop := by
      simpa only [sub_eq_add_neg,add_comm] using
        tendsto_atTop_add_const_right atBot (-1:ℝ) tendsto_neg_atBot_atTop
    simpa using ((Real.tendsto_exp_atBot.comp
      (z.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos d.st.ha)))).const_mul W.F).mul_const d.U
  apply squeeze_zero' _ _ k
  · exact Eventually.of_forall fun t => ge_of_tendsto (l t)
      (Eventually.of_forall fun i => ((s i).hu.pos _).le)
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht
  have e := Real.continuous_exp.continuousAt.tendsto.comp
    ((L.a.div_const 2).neg.mul_const (-1-t))
  exact le_of_tendsto_of_tendsto (l t) ((e.const_mul W.F).mul L.cu)
    (Eventually.of_forall fun i => left_low (D i).st (s i) (W.cross i) W.f (first i) _ ht)

private theorem Conv.boundary_energy (L : Conv D d) (q : d.Q = 1)
    {u v : ℕ → ℝ → ℝ} (s : ∀ i, (D i).S (u i) (v i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E, ∀ i, Joint.S (D (φ i)).P (u (φ i)) ≤ E := by
  obtain ⟨φ,h,⟨W⟩⟩ := L.window
  choose c m low using fun i => W.first i (s (φ i))
  let X := fun i t => u (φ i) (t+c i)
  let Y := fun i t => v (φ i) (t+c i)
  have j (i) : ((D ∘ φ) i).S (X i) (Y i) := (s (φ i)).shift (c i)
  obtain ⟨ψ,k,U,l⟩ := (L.sub h).select j
  have r := (L.sub h).sub k
  have a i : (((D ∘ φ) ∘ ψ) i).S ((X ∘ ψ) i) ((Y ∘ ψ) i) := j _
  have left : Tendsto U atBot (𝓝 0) := by
    apply r.first_limit (W := ⟨W.F,W.η,W.f,W.p,fun i => W.cross (ψ i),fun i => W.peak (ψ i)⟩)
      a _ l
    intro i t ht
    exact low _ _ (by simpa using ht)
  have pe (i) : W.η ≤ X (ψ i) 0 := by simpa only [X,zero_add] using m (ψ i)
  have p := W.p.trans_le (ge_of_tendsto (l 0) (Eventually.of_forall pe))
  have lim := r.dip q a l left p
  have pf := zero_lt_one.trans_le W.f
  obtain ⟨R,pR,e⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually (gt_mem_nhds (div_pos W.p pf)))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((l R).eventually (gt_mem_nhds e))
  let ι := fun i => i+N
  have sm : StrictMono ι := fun _ _ v => Nat.add_lt_add_right v _
  let Z : Window (((D ∘ φ) ∘ ψ) ∘ ι) :=
    ⟨W.F,W.η,W.f,W.p,fun i => W.cross (ψ (ι i)),fun i => W.peak (ψ (ι i))⟩
  have t (i) : ((((D ∘ φ) ∘ ψ) ∘ ι) i).S (((X ∘ ψ) ∘ ι) i) (((Y ∘ ψ) ∘ ι) i) := a _
  have b : Decay ((X ∘ ψ) ∘ ι) := by
    refine (r.sub sm).decay Z t pR ?_
    intro i y hy
    rcases le_total 0 y with w|w
    · rw [abs_of_nonneg w] at hy
      by_contra! v
      exact (show X (ψ (ι i)) R < W.η/W.F from hN (ι i) (Nat.le_add_left _ _)).not_ge
        ((Z.cross i).floor (D _).st Z.f (t i) (pe (ι i)) v.le (show R ∈ Icc 0 y from ⟨pR.le,hy⟩))
    rw [abs_of_nonpos w] at hy
    exact (low (ψ (ι i)) (y+c (ψ (ι i))) (by linarith)).le
  obtain ⟨E,_,e⟩ := b.energy (r.sub sm) t
  refine ⟨φ ∘ ψ ∘ ι,h.comp (k.comp sm),E,fun i => ?_⟩
  have w := e i
  simp only [Joint.S,Function.comp_apply,X,
    integral_add_right_eq_self (fun t => u (φ (ψ (ι i))) t ^ ((D (φ (ψ (ι i)))).P+1))] at w
  exact w

private def Classified (e : BareExponents n) : Prop :=
  ∀ U V U' V', IsBarePotentialSystem e U V → IsBarePotentialSystem e U' V' →
    SamePotentialOrbit e U V U' V'

private theorem Data.failure (d : Data n) (f : ¬ Classified d.e) :
    ∃ x T, normalized d.e x ∧ hasKernel T (d.K x) ∧ 1 ≤ scaledThird d.e T := by
  obtain ⟨u,v,_,_,_,_,_,g⟩ := classification_obstruction d.uw d.low
  have e : ¬ ∀ U V, IsBarePotentialSystem d.e U V → SamePotentialOrbit d.e u v U V := by
    intro k
    apply f
    intro U V U' V' a b
    exact (samePotentialOrbit_iff_global_orbit d.e ..).mpr (BareBridge.orbit_trans _
      (BareBridge.orbit_symm _ ((samePotentialOrbit_iff_global_orbit d.e ..).mp (k _ _ a)))
      ((samePotentialOrbit_iff_global_orbit d.e ..).mp (k _ _ b)))
  push Not at e
  obtain ⟨U,V,s,l⟩ := e
  obtain ⟨x,T,r,h,w⟩ := g U V s l
  exact ⟨x,T,r.1,h,w⟩

private theorem Conv.boundary (L : Conv D d) (q : d.Q = 1) (f : ∀ i, ¬ Classified (D i).e) : False := by
  choose x T a b c using fun i => (D i).failure (f i)
  obtain ⟨φ,h,E,m⟩ := L.boundary_energy q (fun i => (D i).sol (a i))
  obtain ⟨ψ,k,z,S,A,H⟩ := (L.sub h).extract (x := x ∘ φ) (fun i => a _) (E := E) m
  refine H.no_bad q ?_
  intro i
  have l : S i = T (φ (ψ i)) := by
    ext1 g
    apply Lp.ext
    filter_upwards [H.reps i g,b (φ (ψ i)) g] with t u v
    exact u.2.trans v.2.symm
  rw [l]
  exact c _

/-! ## Parameter recovery from the two reciprocal exponents -/

private theorem terminal_data (hn : 1 ≤ n) {α a b : ℝ} (p : 0 < α) (l : α < 2)
    (ha : 0 < a) (hb : 0 < b) (j : a+b = (n:ℝ)-α) (g : (n:ℝ)/b-1 ≤ 1) :
    ∃ d : Data n, d.α = α ∧ d.a = a ∧ d.b = b := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let E := terminal n α a b h ha hb p j
  have a' : E.a = a := terminal_a h ha hb p j
  have b' : E.b = b := by
    have q : E.a + E.b = (n:ℝ) - α := by
      have e := (Riesz.steinWeiss E.admissible).sumAB
      rw [show E.β = 0 from rfl,show E.γ = 0 from rfl,sub_zero,sub_zero] at e
      exact e
    linarith
  have q : E.Q ≤ 1 := by
    have w : E.b * (E.Q+1) = (n:ℝ) := div_mul_cancel₀ _ (add_pos
      (Riesz.steinWeiss E.admissible).Q_pos zero_lt_one).ne'
    rw [b'] at w
    rw [sub_le_iff_le_add,div_le_iff₀ hb] at g
    nlinarith
  exact ⟨⟨E.toBare,⟨rfl,rfl⟩,l,q⟩,rfl,a',b'⟩

private theorem Data.P_eq (d : Data n) : d.P = n/d.a - 1 := by
  rw [eq_sub_iff_add_eq,eq_div_iff d.st.ha.ne',mul_comm,d.st.hP]

private theorem Data.Q_eq (d : Data n) : d.Q = n/d.b - 1 := by
  rw [eq_sub_iff_add_eq,eq_div_iff d.st.hb.ne',mul_comm,d.st.hQ]

private theorem from_ab (hn : 1 ≤ n) {α a b : ℝ} (p : 0 < α) (l : α < 2)
    (ha : 0 < a) (hb : 0 < b)
    (A : Tendsto (fun i => (D i).α) atTop (𝓝 α))
    (B : Tendsto (fun i => (D i).a) atTop (𝓝 a))
    (C : Tendsto (fun i => (D i).b) atTop (𝓝 b)) :
    ∃ d, Conv D d ∧ d.α = α ∧ d.a = a ∧ d.b = b := by
  have t : a+b = (n:ℝ)-α := tendsto_nhds_unique (B.add C)
    ((A.const_sub (n:ℝ)).congr fun i => (D i).balance.symm)
  have u : Tendsto (fun i => (D i).P) atTop (𝓝 (n/a-1)) :=
    (((tendsto_const_nhds (x := (n:ℝ))).div B ha.ne').sub_const 1).congr
      (fun i => (D i).P_eq.symm)
  have v : Tendsto (fun i => (D i).Q) atTop (𝓝 (n/b-1)) :=
    (((tendsto_const_nhds (x := (n:ℝ))).div C hb.ne').sub_const 1).congr
      (fun i => (D i).Q_eq.symm)
  obtain ⟨d,r,x,y⟩ := terminal_data hn p l ha hb t
    (le_of_tendsto v (Eventually.of_forall fun i => (D i).small))
  refine ⟨d,⟨by rwa [r],?_,?_⟩,r,x,y⟩
  · rwa [d.P_eq,x]
  · rwa [d.Q_eq,y]

private theorem uniform (hn : 1 ≤ n) {lo hi : ℝ} (p : 0 < lo) (t : hi < min 2 ((n:ℝ)/2)) :
    ∃ ε > 0, ∀ d : Data n, d.α ∈ Icc lo hi → 1-ε < d.Q → Classified d.e := by
  by_contra! bad
  choose E a b c using fun i : ℕ => bad (1/((i:ℝ)+1)) (by positivity)
  have lim : Tendsto (fun i => (E i).Q) atTop (𝓝 1) := by
    have k := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le k tendsto_const_nhds
      (fun i => (b i).le) (fun i => (E i).small)
  obtain ⟨α,hα,φ,h,A⟩ := isCompact_Icc.tendsto_subseq a
  have l := hα.2.trans_lt t
  let D := E ∘ φ
  have q : Tendsto (fun i => (D i).Q) atTop (𝓝 1) := lim.comp h.tendsto_atTop
  have B : Tendsto (fun i => (D i).b) atTop (𝓝 ((n:ℝ)/2)) := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact tendsto_const_nhds.div (q.add_const 1) (by norm_num)
  have C : Tendsto (fun i => (D i).a) atTop (𝓝 ((n:ℝ)-α-n/2)) :=
    ((A.const_sub (n:ℝ)).sub B).congr fun i => sub_eq_of_eq_add (D i).balance.symm
  have g := (E 0).dim_pos
  obtain ⟨d,H,_⟩ := from_ab (D := D) hn (p.trans_le hα.1) (lt_min_iff.mp l).1
    (by linarith [(lt_min_iff.mp l).2]) (half_pos g) A C B
  exact H.boundary (tendsto_nhds_unique H.q q) (fun i => c (φ i))

private theorem swap_system {e : BareExponents n} {U V : Space n → ℝ} (s : IsBarePotentialSystem e U V) :
    IsBarePotentialSystem e.swap V U :=
  ⟨s.1.mono fun _ h => h.symm,s.2.2.1,s.2.1,s.2.2.2.2,s.2.2.2.1⟩

private theorem swap_orbit {e : BareExponents n} {U V U' V' : Space n → ℝ}
    (o : SamePotentialOrbit e U V U' V') : SamePotentialOrbit e.swap V U V' U' := by
  obtain ⟨r,z,p,a,b,c⟩ := o
  exact ⟨r,z,p,fun h => a (by rw [add_comm]; exact h),c,b⟩

private theorem all_classified (hn : 1 ≤ n) {lo hi : ℝ} (p : 0 < lo) (t : hi < min 2 ((n:ℝ)/2)) :
    ∃ ε > 0, ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α ∈ Icc lo hi →
      1-ε < min e.P e.Q → Classified e := by
  obtain ⟨ε,r,f⟩ := uniform hn p t
  refine ⟨ε,r,fun e w a g => ?_⟩
  have l := a.2.trans_lt (lt_min_iff.mp t).1
  by_cases q : e.Q ≤ 1
  · exact f ⟨e,w,l,q⟩ a (lt_min_iff.mp g).2
  by_cases b : e.P ≤ 1
  · have j := f ⟨e.swap,⟨w.2,w.1⟩,l,b⟩ a (lt_min_iff.mp g).1
    intro U V U' V' u v
    exact swap_orbit (j _ _ _ _ (swap_system u) (swap_system v))
  obtain ⟨_,_,_,_,_,_,_,o,_⟩ := BareExtras.bare_theorem_3i_superlinear_classification e l.le
    ⟨le_of_not_ge b,le_of_not_ge q⟩
  intro U V U' V' u v
  exact (samePotentialOrbit_iff_global_orbit e ..).mpr (BareBridge.orbit_trans _
    (BareBridge.orbit_symm _ ((samePotentialOrbit_iff_global_orbit e ..).mp (o _ _ u)))
    ((samePotentialOrbit_iff_global_orbit e ..).mp (o _ _ v)))

end

section

/-! ## Compact arcs and restoration of the original order of the fields -/

variable {α : ℝ} {K : Set (ℝ × ℝ)} {D : ℕ → Data n} {d : Data n}
  {M : ℕ} {x : ℕ → Pair} {z : Pair} {T : ℕ → Operator} {A : Operator}

private theorem parameter_limit (hp : 0 < α) (hl : α < 2)
    (hc : IsCompact K) (h : ∀ i, (D i).α = α) (k : ∀ i, ((D i).P,(D i).Q) ∈ K) :
    ∃ (φ : ℕ → ℕ) (d : Data n), StrictMono φ ∧ Conv (D ∘ φ) d ∧ d.α = α := by
  obtain ⟨⟨p,q⟩,_,φ,sm,l⟩ := hc.tendsto_subseq k
  have u : Tendsto (fun i => (D (φ i)).P) atTop (𝓝 p) := l.fst_nhds
  have v : Tendsto (fun i => (D (φ i)).Q) atTop (𝓝 q) := l.snd_nhds
  have a := add_pos_of_nonneg_of_pos
    (ge_of_tendsto u (Eventually.of_forall fun i => (D (φ i)).st.p.le)) zero_lt_one
  have b := add_pos_of_nonneg_of_pos
    (ge_of_tendsto v (Eventually.of_forall fun i => (D (φ i)).st.q.le)) zero_lt_one
  have g := (D 0).dim_pos
  obtain ⟨d,w,o,_⟩ := from_ab (D := D ∘ φ) (D 0).hn hp hl (div_pos g a) (div_pos g b)
    (tendsto_const_nhds.congr fun _ => (h _).symm)
    (tendsto_const_nhds.div (u.add_const 1) a.ne') (tendsto_const_nhds.div (v.add_const 1) b.ne')
  exact ⟨φ,d,sm,w,o⟩

private theorem arc_limit (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (h : ∀ i, (D i).α = α) (k : ∀ i, ((D i).P,(D i).Q) ∈ K)
    (s : ∀ i, normalized (D i).e (x i))
    (b : ∀ i, ∃ m ≤ M, radialIndex (D i).e (x i) m) :
    ∃ (φ : ℕ → ℕ) (d : Data n) (z : Pair) (T : ℕ → Operator) (A : Operator), StrictMono φ ∧ d.α = α ∧
      Limit (D ∘ φ) d (x ∘ φ) z T A ∧ ∃ m ≤ M, radialIndex d.e z m := by
  obtain ⟨φ,d,sm,l,o⟩ := parameter_limit hp (lt_min_iff.mp ho).1 hc h k
  obtain ⟨R,r⟩ := hc.bddAbove_image continuous_fst.continuousOn
  obtain ⟨C,p,_,_,f⟩ := uniform_index_box hp ho (le_max_left 1 R)
  have a : ∀ i, Joint.S (D i).P (x i).1 ≤ (C*M)/area n := by
    intro i
    obtain ⟨m,u,w⟩ := b i
    have j := f _ (h i) (D i).uw (D i).small
      (le_max_of_le_right (r ⟨_,k i,rfl⟩)) _ (s i) m w
    rw [le_div_iff₀ (area_pos (D i).hn),mul_comm]
    exact j.2.1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) p.le)
  obtain ⟨ψ,v,z,T,A,L⟩ := l.extract (x := x ∘ φ) (fun _ => s _) (E := C*M/area n)
    (fun i => a (φ i))
  exact ⟨φ ∘ ψ,d,z,T,A,sm.comp v,o,L,L.index (fun _ => b _)⟩

private theorem Data.self (d : Data n) (s : normalized d.e z) :
    representsPair d.e z (radial d.a z.1) (radial d.b z.2) :=
  ⟨s,(samePotentialOrbit_iff_global_orbit d.e ..).mpr (BareBridge.orbit_refl _ _ _ _)⟩

private theorem Data.transpose (d : Data n) (s : normalized d.e z) (r : hasKernel A (d.K z)) :
    hasKernel (ContinuousLinearMap.adjoint A) (Function.swap (kernel d.e.swap z.swap)) := by
  have j := d.st.joint (d.sol s)
  obtain ⟨B,b⟩ := d.st.operator (d.sol s)
  have e : ContinuousLinearMap.adjoint B = A := by
    ext1 f
    exact transpose_ground (K := kernel d.e z) b j.measK j.pk ((r f).mono fun _ h => h.2)
  have eq : Function.swap (kernel d.e.swap z.swap) = kernel d.e z := by
    funext u v
    have i : radialKernel d.e.swap (u-v) = radialKernel d.e (v-u) := by
      change area n * seriesLag n d.α d.a d.b (u-v) =
        area n * seriesLag n d.α d.b d.a (v-u)
      rw [← lag_neg,neg_sub]
    change z.2 u ^ ((d.Q-1)/2) * radialKernel d.e.swap (u-v) * z.1 v ^ ((d.P-1)/2) =
      z.1 v ^ ((d.P-1)/2) * radialKernel d.e (v-u) * z.2 u ^ ((d.Q-1)/2)
    rw [i]
    ring
  rw [eq,← e,ContinuousLinearMap.adjoint_adjoint]
  exact b

private theorem Limit.dual (h : Limit D d x z T A) :
    Tendsto (fun i => ContinuousLinearMap.adjoint (T i)) atTop
      (𝓝 (ContinuousLinearMap.adjoint A)) :=
  (ContinuousLinearMap.adjoint.continuous.tendsto A).comp h.ops

private theorem scaled {P Q : ℕ → ℝ} {p q : ℝ}
    (l : Tendsto (fun i => (P i,Q i)) atTop (𝓝 (p,q))) (o : Tendsto T atTop (𝓝 A)) :
    Tendsto (fun i => √(P i * Q i) • T i) atTop (𝓝 (√(p*q) • A)) :=
  (Real.continuous_sqrt.continuousAt.tendsto.comp (l.fst_nhds.mul l.snd_nhds)).smul o

private def Outcome (α : ℝ) (K : Set (ℝ × ℝ)) (M : ℕ) (E : ℕ → BareExponents n)
    (U V : ℕ → Space n → ℝ) : Prop :=
    ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Pair) (z : Pair)
        (T : ℕ → Operator) (A : Operator),
      StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
      Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
      (∀ i, SamePotentialOrbit (E (φ i))
        (radial (E (φ i)).a (x i).1) (radial (E (φ i)).b (x i).2) (U (φ i)) (V (φ i))) ∧
      (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
      Tendsto x atTop (𝓝 z) ∧
      IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
      indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
      Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
      (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
      Tendsto T atTop (𝓝 A) ∧
      Tendsto (fun i => √((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (√(e.P*e.Q) • A))

variable {E : ℕ → BareExponents n} {U V : ℕ → Space n → ℝ}

set_option maxHeartbeats 700000 in
private theorem compact_right (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (b : ∀ i, indexAtMost (E i) (U i) (V i) M)
    {ι : ℕ → ℕ} (v : StrictMono ι) (q : ∀ i, (E (ι i)).Q ≤ 1) :
    Outcome α K M E U V := by
  let D : ℕ → Data n := fun i => ⟨E (ι i),u _,(a _).trans_lt (lt_min_iff.mp ho).1,q i⟩
  have w : ∀ i, ∃ x, representsPair (D i).e x (U (ι i)) (V (ι i)) ∧
      ∃ m ≤ M, radialIndex (D i).e x m := by
    intro i
    simpa only [indexAtMost,centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,
      ite_eq_left (q i)] using b (ι i)
  choose x r j t ind using w
  obtain ⟨φ,d,z,T,A,sm,h,L,H⟩ := arc_limit (D := D) (x := x) (M := M) hp ho hc
    (fun _ => a _) (fun _ => k _) (fun i => (r i).1) (fun i => ⟨j i,t i,ind i⟩)
  have p : Tendsto (fun i => ((E (ι (φ i))).P,(E (ι (φ i))).Q)) atTop (𝓝 (d.P,d.Q)) :=
    L.params.p.prodMk_nhds L.params.q
  refine ⟨ι ∘ φ,d.e,x ∘ φ,z,T,A,v.comp sm,h,d.uw,
    hc.isClosed.mem_of_tendsto p (Eventually.of_forall fun _ => k _),
    min_le_of_right_le d.small,p,fun i => (r (φ i)).2,
    fun i y => ⟨(L.mem i).1 y,(L.mem i).2.1 y⟩,fun y => ⟨L.sol.1 y,L.sol.2.1 y⟩,L.fields,
    normalized_solves d.uw d.low L.sol,?_,?_,L.reps,L.rep,L.compact,L.ops,scaled p L.ops⟩
  · refine ⟨z,?_⟩
    simp only [centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,ite_eq_left d.small]
    exact ⟨d.self L.sol,H⟩
  · rw [(energy_eq_mass d.uw d.low (d.self L.sol)).1]
    exact L.energy.congr fun i =>
      (energy_eq_mass (D (φ i)).uw (D (φ i)).low (r (φ i))).1.symm

open Papers.arxiv_2607_05922 in
set_option maxHeartbeats 700000 in
private theorem compact_left (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (b : ∀ i, indexAtMost (E i) (U i) (V i) M)
    {ι : ℕ → ℕ} (v : StrictMono ι) (q : ∀ i, ¬ (E (ι i)).Q ≤ 1)
    (s : ∀ i, min (E i).P (E i).Q ≤ 1) :
    Outcome α K M E U V := by
  let D : ℕ → Data n := fun i => ⟨(E (ι i)).swap,⟨(u _).2,(u _).1⟩,
    (a (ι i)).trans_lt (lt_min_iff.mp ho).1,(min_le_iff.mp (s _)).resolve_right (q i)⟩
  have w : ∀ i, ∃ x, representsPair (D i).e x (V (ι i)) (U (ι i)) ∧
      ∃ m ≤ M, radialIndex (D i).e x m := by
    intro i
    simpa only [indexAtMost,centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,
      ite_eq_right (q i)] using b (ι i)
  choose x r j t ind using w
  obtain ⟨φ,d,z,T,A,sm,h,L,H⟩ := arc_limit (D := D) (x := x) (M := M) hp ho
    (hc.image continuous_swap) (fun i => a (ι i)) (fun i => ⟨_,k (ι i),rfl⟩)
    (fun i => (r i).1) (fun i => ⟨j i,t i,ind i⟩)
  have p : Tendsto (fun i => ((E (ι (φ i))).P,(E (ι (φ i))).Q)) atTop (𝓝 (d.Q,d.P)) :=
    L.params.q.prodMk_nhds L.params.p
  refine ⟨ι ∘ φ,d.e.swap,fun i => (x (φ i)).swap,z.swap,
    fun i => ContinuousLinearMap.adjoint (T i),ContinuousLinearMap.adjoint A,
    v.comp sm,h,⟨d.uw.2,d.uw.1⟩,hc.isClosed.mem_of_tendsto p (Eventually.of_forall fun _ => k _),
    min_le_of_left_le d.small,p,fun i => swap_orbit (r (φ i)).2,
    fun i y => ⟨(L.mem i).2.1 y,(L.mem i).1 y⟩,fun y => ⟨L.sol.2.1 y,L.sol.1 y⟩,
    L.fields.snd_nhds.prodMk_nhds L.fields.fst_nhds,swap_system (normalized_solves d.uw d.low L.sol),?_,?_,
    fun i => (D (φ i)).transpose (L.mem i) (L.reps i),d.transpose L.sol L.rep,
    Scout3HS.isCompactOperator_adjoint A L.compact,L.dual,scaled p L.dual⟩
  · have j' : ¬ d.e.swap.Q ≤ 1 := d.big.not_ge
    refine ⟨z,?_⟩
    simp only [centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,ite_eq_right j']
    exact ⟨d.self L.sol,H⟩
  · have m : energy d.e.swap (radial d.e.swap.a z.swap.1) = mass d.e z :=
      (energy_eq_mass d.uw d.low (d.self L.sol)).2.1
    rw [m]
    exact L.energy.congr fun i =>
      (energy_eq_mass (D (φ i)).uw (D (φ i)).low (r (φ i))).2.1.symm

private theorem compact (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (s : ∀ i, min (E i).P (E i).Q ≤ 1)
    (b : ∀ i, indexAtMost (E i) (U i) (V i) M) :
    Outcome α K M E U V := by
  by_cases h : ∃ᶠ i in atTop, (E i).Q ≤ 1
  · obtain ⟨ι,v,q⟩ := extraction_of_frequently_atTop h
    exact compact_right hp ho hc a u k b v q
  obtain ⟨ι,v,q⟩ := extraction_of_eventually_atTop (not_frequently.mp h)
  exact compact_left hp ho hc a u k b v q s

private theorem bounds (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (hc : IsCompact K) :
    ∃ c > 0, ∃ C > 0, ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      (e.P,e.Q) ∈ K → min e.P e.Q ≤ 1 →
      ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
        ∀ x, centered e x U V → ∃ m, radialIndex (orient e) x m ∧ 1 ≤ m ∧
          c * (m:ℝ) ≤ energy e U ∧ energy e U ≤ C * (m:ℝ) ∧
          energy e U = ∫ y, V y ^ (e.Q+1) := by
  obtain ⟨A,p,B,q,g⟩ := compact_arc_index_energy hp ho hc
  refine ⟨B⁻¹,inv_pos.mpr q,A,p,?_⟩
  intro e a u k s U V h
  obtain ⟨r,f⟩ := g e a u k s U V h
  refine ⟨r,fun x hx => ?_⟩
  obtain ⟨l,w,v,b⟩ := f x hx
  have t := centered_mass u (a.trans_lt (lt_min_iff.mp ho).1) hx
  exact ⟨_,l,w,(inv_mul_le_iff₀ q).mpr b,v,t.1.trans t.2.symm⟩

/-! ## Normalized optimizer associated to each physical solution -/

private theorem pull_affine {ρ : ℝ} (hρ : 0 < ρ) (z : Space n) {p : Space n → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ x, p (ρ • (x-z)) := by
  have t : ∀ᵐ x, p (ρ • x) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) hρ.ne').ae h
  exact (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae t

variable {e : BareExponents n} {U₀ V₀ F₀ G₀ W Z : Space n → ℝ}

private theorem transported (h : IsBareExtremal e F₀ G₀) (b : SameNormalizedOrbit e F₀ G₀ W Z) :
    IsBareExtremal e W Z := by
  obtain ⟨ρ,z,p,t,a,c⟩ := b
  have f := TwoSlot.Physical.extremal_dilate p
    ((BareBridge.isBareExtremal_iff_global_extremal e F₀ G₀).mp h)
  have g := TwoSlot.Physical.extremal_shift (b := z) t f
  apply (BareBridge.isBareExtremal_iff_global_extremal e W Z).mpr
  exact TwoSlot.Physical.congr_extremal g (a.mono fun _ i => i.symm) (c.mono fun _ i => i.symm)

private theorem densities (s : IsBarePotentialSystem e U₀ V₀) (c : IsCenteredNormalization e U₀ V₀ F₀ G₀)
    (r : SamePotentialOrbit e U₀ V₀ W Z) :
    SameNormalizedOrbit e F₀ G₀
      (fun x => energy e W ^ (-(1/e.p)) * W x ^ e.P)
      (fun x => energy e W ^ (-(1/e.q)) * Z x ^ e.Q) := by
  obtain ⟨ρ,z,p,t,a,b⟩ := r
  have g := pull_affine p z s.1
  have h := pull_affine p z c.2
  have d : e.a*(e.P+1) = n := div_mul_cancel₀ _ (add_pos e.P_pos one_pos).ne'
  have j : e.b*(e.Q+1) = n := div_mul_cancel₀ _ (add_pos e.Q_pos one_pos).ne'
  have ap : e.a*e.P = (n:ℝ)/e.p := by
    rw [div_eq_mul_one_div]
    linear_combination d - e.a_eq
  have bq : e.b*e.Q = (n:ℝ)/e.q := by
    rw [div_eq_mul_one_div]
    linear_combination j - e.b_eq
  have m : energy e W = ∫ x, U₀ x ^ (e.P+1) := by
    have w : (fun x => W x ^ (e.P+1)) =ᵐ[volume]
        fun x => ρ^(n:ℝ) * U₀ (ρ • (x-z)) ^ (e.P+1) := by
      filter_upwards [a,g] with y hy gy
      rw [hy,Real.mul_rpow (rpow_pos_of_pos p _).le gy.1.le,← rpow_mul p.le,d]
    rw [energy,integral_congr_ae w,integral_const_mul,
      integral_sub_right_eq_self (fun y => U₀ (ρ • y) ^ (e.P+1)) z,
      Measure.integral_comp_smul_of_nonneg (hR := p.le) volume (fun y => U₀ y ^ (e.P+1)) ρ,
      show Module.finrank ℝ (Space n) = n by simp [Space],smul_eq_mul,Real.rpow_natCast,
      ← mul_assoc,mul_inv_cancel₀ (pow_pos p n).ne',one_mul]
  rw [m]
  refine ⟨ρ,z,p,t,?_,?_⟩
  · filter_upwards [a,g,h] with y hy gy hy'
    rw [hy,hy'.1,Real.mul_rpow (rpow_pos_of_pos p _).le gy.1.le,← rpow_mul p.le,ap]
    ring
  · filter_upwards [b,g,h] with y hy gy hy'
    rw [hy,hy'.2,Real.mul_rpow (rpow_pos_of_pos p _).le gy.2.le,← rpow_mul p.le,bq]
    ring

end

section

variable {α : ℝ} {K : Set (ℝ × ℝ)} {E : ℕ → BareExponents n}
  {U V : ℕ → Space n → ℝ} {M : ℕ}

private theorem full_compactness (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (s : ∀ i, min (E i).P (E i).Q ≤ 1)
    (h : ∀ i, IsBarePotentialSystem (E i) (U i) (V i))
    (b : ∀ i, indexAtMost (E i) (U i) (V i) M) :
    ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Pair) (z : Pair)
        (T : ℕ → Operator) (A : Operator) (ρ : ℕ → ℝ) (y : ℕ → Space n),
      StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
      Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
      Tendsto (fun i => ((E (φ i)).p,(E (φ i)).q)) atTop (𝓝 (e.p,e.q)) ∧
      (∀ i, 0 < ρ i ∧
        (∀ᵐ w, U (φ i) w = ρ i ^ (E (φ i)).a *
          radial (E (φ i)).a (x i).1 (ρ i • (w-y i))) ∧
        (∀ᵐ w, V (φ i) w = ρ i ^ (E (φ i)).b *
          radial (E (φ i)).b (x i).2 (ρ i • (w-y i)))) ∧
      (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
      Tendsto x atTop (𝓝 z) ∧
      IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
      indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
      Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
      Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
        (𝓝 (∫ w : Space n, radial e.b z.2 w ^ (e.Q+1))) ∧
      (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
      Tendsto T atTop (𝓝 A) ∧
      Tendsto (fun i => √((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (√(e.P*e.Q) • A)) := by
  obtain ⟨φ,e,x,z,T,A,v,r,t,m,j,l,o,f,g,p,q,w,c,d⟩ := compact hp ho hc a u k s b
  choose ρ y pos _ left_eq right_eq using o
  have i : Tendsto (fun i => (E (φ i)).p) atTop (𝓝 e.p) := by
    simpa only [BareExponents.P,one_div,inv_inv,sub_add_cancel] using
      (l.fst_nhds.inv₀ e.P_pos.ne').add_const 1
  have i' : Tendsto (fun i => (E (φ i)).q) atTop (𝓝 e.q) := by
    simpa only [BareExponents.Q,one_div,inv_inv,sub_add_cancel] using
      (l.snd_nhds.inv₀ e.Q_pos.ne').add_const 1
  refine ⟨φ,e,x,z,T,A,ρ,y,v,r,t,m,j,l,i.prodMk_nhds i',
    fun n => ⟨pos n,left_eq n,right_eq n⟩,f,g,p,q,w,c,?_,d⟩
  have both {e : BareExponents n} {F G : Space n → ℝ}
      (eα : e.α = α) (uw : IsUnweightedSymmetric e) (sys : IsBarePotentialSystem e F G) :
      energy e F = ∫ w, G w ^ (e.Q+1) := by
    have low := eα.trans_lt (lt_min_iff.mp ho).1
    obtain ⟨x',hx⟩ := normalize_solution e uw low sys
    have eq := energy_eq_mass uw low hx
    exact eq.1.trans eq.2.1.symm
  rw [← both r t q]
  exact c.congr fun n => both (a (φ n)) (u _) (h _)

end

end Proof

/-! ## Theorem 3(ii)

The definitions in the two index statements are local to their types.
The median fixes the dilation after orienting the smaller exponent to the
right. The physical conclusions, including the kernel of the conditional
operator, always use the original order of the two fields.
-/

variable {n : ℕ}

/-- Uniform bounds on any compact set of exponent pairs. The index counts
the approximation numbers strictly above the dilation threshold. -/
theorem bare_theorem_3ii_energy_index {α : ℝ} (hp : 0 < α) (ho : α < min 2 ((n:ℝ)/2))
    {K : Set (ℝ × ℝ)} (hc : IsCompact K) :
    let Pair := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)
    let H := Lp ℝ 2 (volume : Measure ℝ)
    let Operator := H →L[ℝ] H
    let ω := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
    let lag (α a b z : ℝ) : ℝ :=
      if z = 0 then 0 else
        exp (-a * max z 0 - b * max (-z) 0) *
        ((1 : ℝ) ^ (-((n:ℝ)-α)) *
          ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-α)/2) *
            (ascPochhammer ℝ j).eval (1-α/2)) /
            ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial : ℝ)) *
            (exp (-|z|)/1)^(2*j))
    let G (e : BareExponents n) (t : ℝ) := ω * lag e.α e.b e.a t
    let radial (d : ℝ) (u : C₀(ℝ, ℝ)) (y : EuclideanSpace ℝ (Fin n)) :=
      exp (-(d * log ‖y‖)) * u (log ‖y‖)
    let energy (e : BareExponents n) (U : EuclideanSpace ℝ (Fin n) → ℝ) :=
      ∫ y, U y ^ (e.P+1)
    let normalized (e : BareExponents n) (x : Pair) :=
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, G e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, G e z * x.1 (t+z) ^ e.P)
    let kernel (e : BareExponents n) (x : Pair) (s t : ℝ) :=
      x.1 t ^ ((e.P-1)/2) * G e (t-s) * x.2 s ^ ((e.Q-1)/2)
    let hasKernel (T : Operator) (L : ℝ → ℝ → ℝ) :=
      ∀ f : H, ∀ᵐ s, Integrable (fun t => L s t * f t) ∧ T f s = ∫ t, L s t * f t
    let threshold (e : BareExponents n) := (√(e.P * e.Q))⁻¹
    let σ (T : Operator) (j : ℕ) : ℝ≥0 :=
      ⨅ R : {R : Operator // R.rank ≤ j}, ‖T - R.val‖₊
    let radialIndex (e : BareExponents n) (x : Pair) (m : ℕ) :=
      ∃ T : Operator, hasKernel T (kernel e x) ∧
        (∀ k < m, threshold e < (σ T k : ℝ)) ∧ (σ T m : ℝ) ≤ threshold e
    let orient (e : BareExponents n) := if e.Q ≤ 1 then e else e.swap
    let centered (e : BareExponents n) (x : Pair) (U V : EuclideanSpace ℝ (Fin n) → ℝ) :=
      let d := orient e
      normalized d x ∧ SamePotentialOrbit d (radial d.a x.1) (radial d.b x.2)
        (if e.Q ≤ 1 then U else V) (if e.Q ≤ 1 then V else U)
    ∃ c > 0, ∃ C > 0, ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      (e.P,e.Q) ∈ K → min e.P e.Q ≤ 1 →
      ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
        ∀ x, centered e x U V → ∃ m, radialIndex (orient e) x m ∧ 1 ≤ m ∧
          c * (m:ℝ) ≤ energy e U ∧ energy e U ≤ C * (m:ℝ) ∧
          energy e U = ∫ y, V y ^ (e.Q+1) := by
  have h := lt_min_iff.mp ho
  exact Proof.bounds hp (lt_min h.1 (by linarith [h.2])) hc

/-- Varying exponents on the arc. Both input fields have the same centers
and positive scales. The operator limits are in the norm of bounded maps
on real L² of the log-radius line, before and after multiplication by √(PQ). -/
theorem bare_theorem_3ii_varying_compactness {α : ℝ} (hp : 0 < α)
    (ho : α < min 2 ((n:ℝ)/2)) {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (E : ℕ → BareExponents n) (U V : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (M : ℕ)
    (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (s : ∀ i, min (E i).P (E i).Q ≤ 1)
    (h : ∀ i, IsBarePotentialSystem (E i) (U i) (V i)) :
    let Pair := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)
    let H := Lp ℝ 2 (volume : Measure ℝ)
    let Operator := H →L[ℝ] H
    let ω := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
    let lag (α a b z : ℝ) : ℝ :=
      if z = 0 then 0 else
        exp (-a * max z 0 - b * max (-z) 0) *
        ((1 : ℝ) ^ (-((n:ℝ)-α)) *
          ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-α)/2) *
            (ascPochhammer ℝ j).eval (1-α/2)) /
            ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial : ℝ)) *
            (exp (-|z|)/1)^(2*j))
    let G (e : BareExponents n) (t : ℝ) := ω * lag e.α e.b e.a t
    let radial (d : ℝ) (u : C₀(ℝ, ℝ)) (y : EuclideanSpace ℝ (Fin n)) :=
      exp (-(d * log ‖y‖)) * u (log ‖y‖)
    let energy (e : BareExponents n) (U : EuclideanSpace ℝ (Fin n) → ℝ) :=
      ∫ y, U y ^ (e.P+1)
    let normalized (e : BareExponents n) (x : Pair) :=
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, G e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, G e z * x.1 (t+z) ^ e.P)
    let kernel (e : BareExponents n) (x : Pair) (s t : ℝ) :=
      x.1 t ^ ((e.P-1)/2) * G e (t-s) * x.2 s ^ ((e.Q-1)/2)
    let hasKernel (T : Operator) (L : ℝ → ℝ → ℝ) :=
      ∀ f : H, ∀ᵐ s, Integrable (fun t => L s t * f t) ∧ T f s = ∫ t, L s t * f t
    let threshold (e : BareExponents n) := (√(e.P * e.Q))⁻¹
    let σ (T : Operator) (j : ℕ) : ℝ≥0 :=
      ⨅ R : {R : Operator // R.rank ≤ j}, ‖T - R.val‖₊
    let radialIndex (e : BareExponents n) (x : Pair) (m : ℕ) :=
      ∃ T : Operator, hasKernel T (kernel e x) ∧
        (∀ k < m, threshold e < (σ T k : ℝ)) ∧ (σ T m : ℝ) ≤ threshold e
    let orient (e : BareExponents n) := if e.Q ≤ 1 then e else e.swap
    let centered (e : BareExponents n) (x : Pair) (U V : EuclideanSpace ℝ (Fin n) → ℝ) :=
      let d := orient e
      normalized d x ∧ SamePotentialOrbit d (radial d.a x.1) (radial d.b x.2)
        (if e.Q ≤ 1 then U else V) (if e.Q ≤ 1 then V else U)
    let indexAtMost (e : BareExponents n) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ) :=
      ∃ x : Pair, centered e x F G ∧ ∃ k ≤ m, radialIndex (orient e) x k
    (∀ i, indexAtMost (E i) (U i) (V i) M) →
    ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Pair) (z : Pair)
        (T : ℕ → Operator) (A : Operator) (ρ : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
      StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
      Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
      Tendsto (fun i => ((E (φ i)).p,(E (φ i)).q)) atTop (𝓝 (e.p,e.q)) ∧
      (∀ i, 0 < ρ i ∧
        (∀ᵐ w, U (φ i) w = ρ i ^ (E (φ i)).a *
          radial (E (φ i)).a (x i).1 (ρ i • (w-y i))) ∧
        (∀ᵐ w, V (φ i) w = ρ i ^ (E (φ i)).b *
          radial (E (φ i)).b (x i).2 (ρ i • (w-y i)))) ∧
      (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
      Tendsto x atTop (𝓝 z) ∧
      IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
      indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
      Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
      Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
        (𝓝 (∫ w, radial e.b z.2 w ^ (e.Q+1))) ∧
      (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
      Tendsto T atTop (𝓝 A) ∧
      Tendsto (fun i => √((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (√(e.P*e.Q) • A)) := by
  have l := lt_min_iff.mp ho
  exact Proof.full_compactness hp (lt_min l.1 (by linarith [l.2])) hc a u k s h

/-- One width works throughout the interval, on both sides of the
hyperbola. Every positive solution is on the centered optimizer orbit,
and its own unit densities are extremizers. -/
theorem bare_theorem_3ii_open_sublinear_strip (hn : 1 ≤ n)
    {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : α₂ < min 2 ((n:ℝ)/2)) :
    ∃ ε > 0, ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α ∈ Icc α₁ α₂ →
      1-ε < min e.P e.Q →
      ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
        ∀ U V, IsBarePotentialSystem e U V →
          SamePotentialOrbit e U V U₀ V₀ ∧ SamePotentialOrbit e U₀ V₀ U V ∧
          let m := ∫ y, U y ^ (e.P + 1)
          let F := fun x => m ^ (-(1/e.p)) * U x ^ e.P
          let G := fun x => m ^ (-(1/e.q)) * V x ^ e.Q
          IsBareExtremal e F G ∧ SameNormalizedOrbit e F₀ G₀ F G := by
  obtain ⟨ε,p,f⟩ := Proof.all_classified hn h₁ h₂
  refine ⟨ε,p,fun e u a h => ?_⟩
  have all := f e u a h
  obtain ⟨U₀,V₀,F₀,G₀,s,t,c,_⟩ := BareExtras.bare_extremal_witness e
  refine ⟨U₀,V₀,F₀,G₀,s,t,c,fun U V b => ?_⟩
  have o := all U₀ V₀ U V s b
  have d := Proof.densities s c o
  exact ⟨all U V U₀ V₀ b s,o,Proof.transported t d,d⟩

end HlsLean.Thm3iiStrip
end

open Lean Elab Command in
set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let exports : Array Name := #[
    `HlsLean.Thm3iiStrip.bare_theorem_3ii_energy_index,
    `HlsLean.Thm3iiStrip.bare_theorem_3ii_varying_compactness,
    `HlsLean.Thm3iiStrip.bare_theorem_3ii_open_sublinear_strip]
  let mut total : Nat := 0
  let mut checked : Nat := 0
  for (name, info) in env.constants.map₂ do
    total := total + 1
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    unless exports.contains name do continue
    for c in info.type.getUsedConstants do
      let some idx := env.getModuleIdxFor? c | throwError "Unexpected local constant {c} in {name}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod ||
          (mod == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected type dependency {mod} / {c} in {name}"
    checked := checked + 1
  unless checked == exports.size do throwError "Only {checked} of {exports.size} exports checked"
  logInfo m!"Theorem3iiStripCompletion checked {total} local declarations and {checked} bare statements."

#print axioms HlsLean.Thm3iiStrip.bare_theorem_3ii_energy_index
#print axioms HlsLean.Thm3iiStrip.bare_theorem_3ii_varying_compactness
#print axioms HlsLean.Thm3iiStrip.bare_theorem_3ii_open_sublinear_strip
