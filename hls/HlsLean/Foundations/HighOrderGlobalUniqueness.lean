import HlsLean.Foundations.MainUpgrades
import Lean.Util.CollectAxioms

/-!
# Uniqueness on the high-order critical hyperbola

On the logarithmic line a positive TP₂ convolution preserves the property that
a difference has no crossing from below. We continue this property in relative
translation. Two issues matter for this argument. A zero in the interior must
be transverse, even for the piecewise exponential kernel. At either end a
strict separation must survive passage to nearby translates. We use the fast
row on each end to deal with the latter issue, including resonance.

All powers in the comparison are positive. In particular we never differentiate
a power at zero, or appeal to convexity of both powers.

The comparison proves pointwise uniqueness before parameter continuation.
The spectral argument then gives local charts at the unique solutions.
The charts yield a continuous global branch from the Lieb diagonal, with
compact graph and constant branch count. Finally the exact dilation and
translation laws transport the spectral test to arbitrary solutions.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ZeroAtInfty
open Real (exp)

namespace HlsLean.HighOrderGlobal

open Global UnweightedCentering TailsAndChart

/-! ## Positive waves and their equations -/

def tr (h : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (t + h)

structure Wave (f : ℝ → ℝ) : Prop extends Profile f where
  left : Tendsto f atBot (𝓝 0)
  smooth : ContDiff ℝ 1 f
  bound : LogBound f

variable {u v w z G H : ℝ → ℝ} {c d p q ω h : ℝ}

lemma Wave.diff (a : Wave u) : Differentiable ℝ u := a.smooth.differentiable one_ne_zero

lemma Wave.dc (a : Wave u) : Continuous (deriv u) := (contDiff_one_iff_deriv.mp a.smooth).2

lemma Wave.translate (a : Wave u) (h : ℝ) : Wave (tr h u) := by
  obtain ⟨B,hB⟩ := a.bounded
  obtain ⟨L,hL,hb⟩ := a.bound
  refine ⟨⟨fun _ => a.pos _, a.cont.comp (continuous_id.add continuous_const),
    ⟨B,fun _ => hB _⟩,a.vanishes.comp (tendsto_atTop_add_const_right _ h tendsto_id)⟩,
    a.left.comp (tendsto_atBot_add_const_right _ h tendsto_id),
    a.smooth.comp (contDiff_id.add contDiff_const),L,hL,fun x => ?_⟩
  have he : deriv (tr h u) x = deriv u (x+h) := by
    simpa only [one_mul,mul_one] using!
      (((a.diff (x+h)).hasDerivAt).comp x ((hasDerivAt_id' x).add_const h)).deriv
  rw [he]
  exact hb _

lemma Wave.reverse (a : Wave u) : Wave (rev u) := by
  obtain ⟨L,hL,hb⟩ := a.bound
  refine ⟨a.toProfile.reverse a.left,a.vanishes.comp tendsto_neg_atBot_atTop,
    a.smooth.comp contDiff_neg,L,hL,fun x => ?_⟩
  have he : deriv (rev u) x = -(deriv u (-x)) := by
    simpa using! (((a.diff (-x)).hasDerivAt).comp x (hasDerivAt_id' x).neg).deriv
  rw [he,abs_neg]
  exact hb _

lemma lag_eq (G f : ℝ → ℝ) : MovingPlanes.lag G f = conv G f := by
  funext t
  rw [conv, MovingPlanes.lag, ← integral_sub_left_eq_self (fun z => G z * f (t-z)) volume t]
  simp only [sub_sub_cancel]

structure System (c d q p ω : ℝ) (G H u v : ℝ → ℝ) : Prop where
  fst : Wave u
  snd : Wave v
  k : Kernel c ω G
  j : Kernel d ω H
  hq : 0 < q
  hp : 0 < p
  prod : 1 < q*p
  row : u = conv G (power q v)
  col : v = conv H (power p u)

lemma System.swap (a : System c d q p ω G H u v) : System d c p q ω H G v u :=
  ⟨a.snd,a.fst,a.j,a.k,a.hp,a.hq,by rw [mul_comm]; exact a.prod,a.col,a.row⟩

lemma tr_row (he : u = conv G (power q v)) (h : ℝ) :
    tr h u = conv G (power q (tr h v)) := by
  subst u
  funext t
  simp only [tr,conv,power,add_sub_right_comm t h]

lemma System.translate (a : System c d q p ω G H u v) (h : ℝ) :
    System c d q p ω G H (tr h u) (tr h v) :=
  ⟨a.fst.translate h,a.snd.translate h,a.k,a.j,a.hq,a.hp,a.prod,
    tr_row a.row h,tr_row a.col h⟩

lemma reverse_row (he : u = conv G (power q v)) :
    rev u = conv (rev G) (power q (rev v)) := by
  subst u
  rw [← convRev_eq]
  funext t
  simp only [rev,conv,convRev,power,neg_add,sub_eq_add_neg]

lemma System.reverse (a : System c d q p ω G (rev G) u v) :
    System d c q p ω (rev G) G (rev u) (rev v) := by
  have rr : rev (rev G) = G := by ext; simp [rev]
  exact ⟨a.fst.reverse,a.snd.reverse,a.j,a.k,a.hq,a.hp,a.prod,
    reverse_row a.row,by simpa only [rr] using reverse_row a.col⟩

lemma Wave.power_deriv (a : Wave v) (q : ℝ) (x : ℝ) :
    HasDerivAt (power q v) (deriv (power q v) x) x :=
  ((a.diff x).hasDerivAt.rpow_const (p := q) (Or.inl (a.pos x).ne')).differentiableAt.hasDerivAt

lemma Wave.power_bound (a : Wave v) (hq : 0 < q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖deriv (power q v) x‖ ≤ L * power q v x := by
  obtain ⟨L,hL,hb⟩ := a.bound
  refine ⟨L*q,mul_nonneg hL hq.le,fun x => ?_⟩
  have he : deriv (power q v) x = deriv v x * q * v x ^ (q-1) :=
    ((a.diff x).hasDerivAt.rpow_const (Or.inl (a.pos x).ne')).deriv
  rw [he,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hq,
    abs_of_pos (Real.rpow_pos_of_pos (a.pos x) _)]
  calc
    _ ≤ L * v x * q * v x ^ (q-1) := by
      gcongr
      · exact (Real.rpow_pos_of_pos (a.pos x) _).le
      · exact hb _
    _ = _ := by
      rw [power,Real.rpow_sub_one (a.pos x).ne']
      field_simp [(a.pos x).ne']

lemma Wave.power_dc (a : Wave v) (q : ℝ) : Continuous (deriv (power q v)) :=
  by
    have e : deriv (power q v) = fun x => deriv v x * q * v x ^ (q-1) :=
      funext fun x => ((a.diff x).hasDerivAt.rpow_const (Or.inl (a.pos x).ne')).deriv
    rw [e]
    exact (a.dc.mul continuous_const).mul (a.cont.rpow_const fun x => Or.inl (a.pos x).ne')

lemma System.deriv_row (a : System c d q p ω G H u v) :
    deriv u = conv G (deriv (power q v)) := by
  obtain ⟨L,hL,hb⟩ := a.snd.power_bound a.hq
  obtain ⟨B,hB⟩ := a.snd.bounded
  have bound (t : ℝ) : ‖power q v t‖ ≤ B^q := by
    rw [power,Real.norm_of_nonneg (Real.rpow_pos_of_pos (a.snd.pos t) _).le]
    exact Real.rpow_le_rpow (a.snd.pos t).le (hB t) a.hq.le
  have lip : LipschitzWith (L * B^q).toNNReal (power q v) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => (a.snd.power_deriv q t).differentiableAt)
      fun t => NNReal.coe_le_coe.mp ?_
    rw [coe_nnnorm]
    exact ((hb t).trans (mul_le_mul_of_nonneg_left
      ((Real.le_norm_self _).trans (bound t)) hL)).trans (Real.le_coe_toNNReal _)
  have hb' : MemLp (power q v) ∞ volume := memLp_top_of_bound
    (a.snd.power_cont _).aestronglyMeasurable _ (.of_forall bound)
  have hh := (MovingPlanes.lag_C1 a.k.integrable hb' lip).2
  rw [lag_eq,lag_eq,← a.row] at hh
  exact hh

/-! ## The derivative on each end

The first row is called fast at the right end when `c < q*d`. In the other
case the second row is fast. The logarithmic derivative estimate lets us use
the same convolution limits for the derivative as for the solution. -/

lemma tilted_bound (a : Wave v) (hq : 0 < q) (c : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖tilt c (deriv (power q v)) x‖ ≤ L * tilt c (power q v) x := by
  obtain ⟨L,hL,hb⟩ := a.power_bound hq
  refine ⟨L,hL,fun x => ?_⟩
  rw [tilt,tilt,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

lemma fast_deriv (a : Wave v) (k : Kernel c ω G) (hq : 0 < q) {s B : ℝ}
    (hs : c < q*s) (hb : ∀ t, tilt s v t ≤ B) :
    Tendsto (tilt c (conv G (deriv (power q v)))) atTop
      (𝓝 (-c * (ω * ∫ t, tilt c (power q v) t))) := by
  let F := tilt c (power q v)
  let D := tilt c (deriv (power q v))
  have hc : Continuous F := a.tilt_cont _ _
  have hd : Continuous D :=
    (show Continuous (fun x : ℝ => exp (c*x)) by fun_prop).mul (a.power_dc _)
  have hf (x : ℝ) : 0 < F x := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (a.pos _) _)
  have hi : Integrable F := by
    by_contra hn
    have hp := (fast_power k a.toProfile hq hs hb).1
    change 0 < ω * ∫ x, F x at hp
    rw [integral_undef hn,mul_zero] at hp
    exact lt_irrefl _ hp
  have hneg := sub_neg.mpr hs
  have lt : Tendsto F atTop (𝓝 0) := by
    have ht := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hneg)).mul_const (B^q)
    rw [zero_mul] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun t => (hf t).le)
    intro t
    unfold F
    rw [tilt_power a.toProfile q s]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (a.pos _)).le (hb t) hq.le) (Real.exp_pos _).le
  obtain ⟨L,hL,hD⟩ := tilted_bound a hq c
  have hiD : Integrable D := (hi.const_mul L).mono' hd.aestronglyMeasurable (.of_forall hD)
  have dF (t : ℝ) : HasDerivAt F (c * F t + D t) t := by
    have h := (((hasDerivAt_id' t).const_mul c).exp).mul (a.power_deriv q t)
    convert! h using 1
    simp only [F,D,tilt]
    ring
  have int := (hi.const_mul c).add hiD
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => dF x) int.integrableOn hi.integrableOn
  have ib := integral_of_hasDerivAt_of_tendsto dF int ht lt
  rw [integral_add (hi.const_mul c) hiD,integral_const_mul] at ib
  have eq : -c * (ω * ∫ t, F t) = ω * ∫ t, D t := by linear_combination -ω * ib
  rw [eq]
  obtain ⟨A,hA⟩ := (profile_of_limits hf hc ht lt).bounded
  refine fast_limit k.error hiD hd (B := L*A)
    (fun t => (hD t).trans (mul_le_mul_of_nonneg_left (hA t) hL)) ?_
  have hl := lt.const_mul L
  rw [mul_zero] at hl
  exact squeeze_zero_norm hD hl

def coeff (c q ω : ℝ) (v : ℝ → ℝ) := ω * ∫ t, tilt c (power q v) t

lemma System.fast (a : System c d q p ω G H u v) (he : c < q*d) :
    0 < coeff c q ω v ∧ Tendsto (tilt c u) atTop (𝓝 (coeff c q ω v)) ∧
    Tendsto (tilt c (deriv u)) atTop (𝓝 (-c * coeff c q ω v)) := by
  obtain ⟨s,B,_,hs,hb⟩ :=
    preliminary a.k a.j a.fst.toProfile a.snd.toProfile a.hq a.hp a.prod he a.row a.col
  obtain ⟨hL,ht⟩ := fast_power a.k a.snd.toProfile a.hq hs hb
  have hd := fast_deriv a.snd a.k a.hq hs hb
  rw [← a.row] at ht
  rw [← a.deriv_row] at hd
  exact ⟨hL,ht,hd⟩

lemma slow_input (a : Wave v) (hd : 0 < d) (hq : 0 < q) {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (tilt d v) atTop (𝓝 L))
    (ht' : Tendsto (tilt d (deriv v)) atTop (𝓝 (-d*L))) :
    Continuous (tilt (q*d) (deriv (power q v))) ∧
    (∃ B : ℝ, ∀ x, ‖tilt (q*d) (deriv (power q v)) x‖ ≤ B) ∧
    (∀ x, IntegrableOn (tilt (q*d) (deriv (power q v))) (Iic x)) ∧
    Tendsto (tilt (q*d) (deriv (power q v))) atTop (𝓝 (-(q*d) * L^q)) := by
  have hc : Continuous (tilt (q*d) (deriv (power q v))) :=
    (show Continuous (fun x : ℝ => exp (q*d*x)) by fun_prop).mul (a.power_dc _)
  obtain ⟨M,hM,hm⟩ := tilted_bound a hq (q*d)
  obtain ⟨_,_,B,_,_,hb⟩ := a.tilt_bounds hd hL ht
  refine ⟨hc,⟨M*B^q,fun x => (hm x).trans (mul_le_mul_of_nonneg_left ?_ hM)⟩,fun x => ?_,?_⟩
  · rw [tilt_power a.toProfile q d,sub_self,zero_mul,Real.exp_zero,one_mul]
    exact Real.rpow_le_rpow (mul_pos (Real.exp_pos _) (a.pos _)).le (hb _) hq.le
  · exact ((a.past (mul_pos hq hd) hq x).integrable.const_mul M).mono'
      hc.aestronglyMeasurable (.of_forall hm)
  · have t := (ht'.mul_const q).mul
      ((Real.continuousAt_rpow_const L (q-1) (Or.inl hL.ne')).tendsto.comp ht)
    rw [show (-d*L*q) * L^(q-1) = -(q*d) * L^q by
      rw [Real.rpow_sub_one hL.ne']; field_simp] at t
    refine t.congr fun x => ?_
    have he : deriv (power q v) x = deriv v x * q * v x ^ (q-1) :=
      ((a.diff x).hasDerivAt.rpow_const (Or.inl (a.pos x).ne')).deriv
    change tilt d (deriv v) x * q * tilt d v x ^ (q-1) = _
    rw [tilt,tilt,tilt,he,Real.mul_rpow (Real.exp_pos _).le (a.pos x).le,← Real.exp_mul,
      show q*d*x = d*x + d*x*(q-1) by ring, Real.exp_add]
    ring

def factor (c b x : ℝ) := exp (min c b * x) / (if c = b then x else 1)

def leading (c d q p ω : ℝ) (G u v : ℝ → ℝ) :=
  if c < q*d then coeff c q ω v
  else (if c = q*d then ω else ∫ x, tilt (q*d) G x) * (coeff d p ω u)^q

lemma System.asymptotic (a : System c d q p ω G H u v) (hg : ∀ x, 0 < G x) :
    let A := leading c d q p ω G u v
    0 < A ∧ Tendsto (fun x => factor c (q*d) x * u x) atTop (𝓝 A) ∧
    Tendsto (fun x => factor c (q*d) x * deriv u x) atTop (𝓝 (-(min c (q*d)) * A)) := by
  dsimp only [leading]
  by_cases he : c < q*d
  · simp only [ite_eq_left he,factor,ite_eq_right he.ne,div_one,min_eq_left he.le]
    exact a.fast he
  have hr := strict_return a.j.rate (show 1 < p*q by rw [mul_comm]; exact a.prod)
    (not_lt.mp he)
  have hd : d < p*c := hr.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) a.hp.le)
  obtain ⟨hl,ht,ht'⟩ := a.swap.fast hd
  obtain ⟨hc,⟨B,hb⟩,hi,htd⟩ := slow_input a.snd a.j.rate a.hq hl ht ht'
  obtain ⟨_,heq,hlt⟩ := power_limits a.k a.snd.toProfile a.j.rate a.hq hl ht
  rw [← a.row] at heq hlt
  have hp := Real.rpow_pos_of_pos hl q
  simp only [ite_eq_right he,min_eq_right (not_lt.mp he)]
  rcases (not_lt.mp he).eq_or_lt with eq|lt
  · specialize heq eq.symm
    have hder := a.deriv_row
    subst c
    have herr : Integrable (remainder (q*d) ω G) := a.k.error
    have hres := resonant_limit herr hi hc hb htd
    rw [← hder] at hres

    simp only [ite_true,factor,min_self,div_mul_eq_mul_div,tilt]
    refine ⟨mul_pos a.k.area hp, heq, ?_⟩
    rw [mul_left_comm (-(q*d)) ω]
    exact hres
  · have hgi := a.k.tilt_integrable (mul_pos a.hq a.j.rate).le lt
    have hgpos : 0 < ∫ t, tilt (q*d) G t := by
      refine (integral_pos_iff_support_of_nonneg
        (fun t => (mul_pos (Real.exp_pos _) (hg t)).le) hgi).mpr ?_
      have hs : Function.support (tilt (q*d) G) = univ :=
        eq_univ_of_forall fun t => (mul_pos (Real.exp_pos _) (hg t)).ne'
      change 0 < volume (Function.support (tilt (q*d) G))
      rw [hs,Real.volume_univ]; exact ENNReal.zero_lt_top
    have hslow := slow_limit hgi hc hb htd
    rw [← a.deriv_row] at hslow
    simp only [factor,ite_eq_right lt.ne',min_eq_right lt.le,div_one]
    refine ⟨mul_pos hgpos hp,hlt lt,?_⟩
    rw [mul_left_comm (-(q*d))]
    exact hslow

/-! ## Variation of signs under a TP₂ row -/

/-- A difference may cross from positive to negative but never the other way. -/
def Down (f : ℝ → ℝ) := ∀ x y, x < y → f x < 0 → f y ≤ 0

def Mixed (f : ℝ → ℝ) := (∃ x, 0 < f x) ∧ ∃ y, f y < 0

def Split (f : ℝ → ℝ) (r : ℝ) :=
  (∀ x < r, 0 ≤ f x) ∧ ∀ x > r, f x ≤ 0

lemma Down.cut (a : Down u) (m : Mixed u) : ∃ r, Split u r := by
  let S := {x | 0 < u x}
  obtain ⟨x,hx⟩ := m.1
  obtain ⟨y,hy⟩ := m.2
  have hb : BddAbove S :=
    ⟨y,fun z hz => le_of_not_gt fun h => (a _ _ h hy).not_gt hz⟩
  refine ⟨sSup S,fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨z,hz,htz⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ ht
    exact le_of_not_gt fun h => (a _ _ htz h).not_gt hz
  · exact le_of_not_gt fun h => ht.not_ge (le_csSup hb h)

lemma Down.power (a : Down (v-z)) (b : Wave v) (e : Wave z) (hq : 0 < q) :
    Down (power q v - power q z) := by
  intro x y hxy hx
  have h := a x y hxy (sub_neg.mpr ((Real.rpow_lt_rpow_iff (b.pos x).le
    (e.pos x).le hq).mp (sub_neg.mp hx)))
  exact sub_nonpos.mpr (Real.rpow_le_rpow (b.pos y).le (sub_nonpos.mp h) hq.le)

structure PositiveTP (G : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < G t
  tp : Hardy.TP2 (fun t s => G (t-s))

lemma PositiveTP.flip (k : PositiveTP G) : PositiveTP (rev G) := by
  refine ⟨fun x => k.pos _,fun x t y s h₁ h₂ => ?_⟩
  simpa only [rev,neg_sub,Function.swap] using k.tp.flip x t y s h₁ h₂

/-- A scalar row for the difference. Integrability here follows directly from
the two equations, without any bound on divided differences near zero. -/
structure Difference (G f g : ℝ → ℝ) : Prop where
  cont : Continuous g
  int : ∀ x, Integrable (fun s => G (x-s) * g s)
  eqn : ∀ x, f x = ∫ s, G (x-s) * g s

lemma System.sub (a : System c d q p ω G H u v) (b : System c d q p ω G H w z) :
    Difference G (u-w) (power q v - power q z) := by
  have row {u v : ℝ → ℝ} (a : System c d q p ω G H u v) (x : ℝ) :
      Integrable (fun s => G (x-s) * power q v s) ∧
        u x = ∫ s, G (x-s) * power q v s := by
    have he := congrFun (a.row.trans (lag_eq _ _).symm) x
    refine ⟨?_,he⟩
    by_contra h
    rw [MovingPlanes.lag,integral_undef h] at he
    exact (a.fst.pos x).ne' he
  refine ⟨(a.snd.power_cont _).sub (b.snd.power_cont _),fun x => ?_,fun x => ?_⟩
  · simp only [Pi.sub_apply,mul_sub]
    exact (row a x).1.sub (row b x).1
  · simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (row a x).1 (row b x).1,(row a x).2,(row b x).2]

lemma Difference.nonneg (a : Difference G u v) (k : PositiveTP G)
    (h : ∀ x, 0 ≤ v x) (t : ℝ) : 0 ≤ u t := by
  rw [a.eqn]
  exact integral_nonneg fun x => mul_nonneg (k.pos _).le (h _)

lemma Difference.pos (a : Difference G u v) (k : PositiveTP G)
    (h : ∀ x, 0 ≤ v x) (hp : ∃ x, 0 < v x) (t : ℝ) : 0 < u t := by
  rw [a.eqn]
  refine (integral_pos_iff_support_of_nonneg
    (fun s => mul_nonneg (k.pos (t-s)).le (h s)) (a.int t)).mpr ?_
  obtain ⟨x,hx⟩ := hp
  apply volume.measure_pos_of_mem_nhds (x := x)
  exact (a.cont.continuousAt.eventually (lt_mem_nhds hx)).mono fun s hs =>
    (mul_pos (k.pos _) hs).ne'

lemma Difference.neg (a : Difference G u v) : Difference G (-u) (-v) := by
  refine ⟨a.cont.neg,fun x => ?_,fun x => ?_⟩
  · simp only [Pi.neg_apply,mul_neg]
    exact (a.int x).neg
  · simp only [Pi.neg_apply,mul_neg,integral_neg,a.eqn]

lemma PositiveTP.sign (k : PositiveTP G) (s : Split v h) {x t : ℝ} (ht : x < t) (y : ℝ) :
    G (x-h) * (G (t-y) * v y) ≤ G (t-h) * (G (x-y) * v y) := by
  rw [← mul_assoc,← mul_assoc]
  rcases lt_trichotomy y h with hy|rfl|hy
  · rw [mul_comm (G (t-h))]
    exact mul_le_mul_of_nonneg_right (k.tp x t y h ht hy) (s.1 y hy)
  · rw [mul_comm (G (x-y)) (G (t-y))]
  · rw [mul_comm (G (t-h))]
    exact mul_le_mul_of_nonpos_right (k.tp x t h y ht hy) (s.2 y hy)

lemma Difference.order (a : Difference G u v) (k : PositiveTP G) (s : Split v h)
    {x t : ℝ} (ht : x < t) :
    G (x-h) * u t ≤ G (t-h) * u x := by
  rw [a.eqn t,a.eqn x,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((a.int _).const_mul _) ((a.int _).const_mul _) (k.sign s ht)

lemma Difference.down (a : Difference G u v) (k : PositiveTP G) (s : Down v) : Down u := by
  by_cases hp : ∃ x, 0 < v x
  · by_cases hn : ∃ x, v x < 0
    · obtain ⟨r,hr⟩ := s.cut ⟨hp,hn⟩
      intro x t ht hn
      exact le_of_not_gt fun h => (mul_pos (k.pos _) h).not_ge
        ((a.order k hr ht).trans (mul_nonpos_of_nonneg_of_nonpos (k.pos _).le hn.le))
    · push Not at hn
      exact fun x _ _ h => False.elim ((a.nonneg k hn x).not_gt h)
  · push Not at hp
    exact fun _ t _ _ => neg_nonneg.mp (a.neg.nonneg k (fun x => neg_nonneg.mpr (hp x)) t)

lemma System.down (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (s : Down (v-z)) : Down (u-w) :=
  (a.sub b).down k (s.power a.snd b.snd a.hq)

lemma System.strict (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (hs : ∀ x, z x ≤ v x) (hp : ∃ x, z x < v x) (t : ℝ) :
    w t < u t := by
  obtain ⟨x,hx⟩ := hp
  exact sub_pos.mp ((a.sub b).pos k
    (fun y => sub_nonneg.mpr (Real.rpow_le_rpow (b.snd.pos _).le (hs _) a.hq.le))
    ⟨x,sub_pos.mpr (Real.rpow_lt_rpow (b.snd.pos _).le hx a.hq)⟩ t)

lemma System.row_eq (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (h : v = z) : u = w := by rw [a.row,b.row,h]

lemma System.mixed (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (m : Mixed (u-w)) : Mixed (power q v - power q z) := by
  constructor
  · by_contra! hn
    obtain ⟨x,hx⟩ := m.1
    exact hx.not_ge (neg_nonneg.mp ((a.sub b).neg.nonneg k (fun y => neg_nonneg.mpr (hn y)) x))
  · by_contra! hn
    obtain ⟨x,hx⟩ := m.2
    exact hx.not_ge ((a.sub b).nonneg k hn x)

lemma System.mixed_row (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (m : Mixed (u-w)) : Mixed (v-z) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := a.mixed b k m
  exact ⟨⟨x,sub_pos.mpr ((Real.rpow_lt_rpow_iff (b.snd.pos x).le (a.snd.pos x).le
    a.hq).mp (sub_pos.mp hx))⟩,⟨y,sub_neg.mpr ((Real.rpow_lt_rpow_iff (a.snd.pos y).le
    (b.snd.pos y).le a.hq).mp (sub_neg.mp hy))⟩⟩

lemma Difference.tails (a : Difference G u v) (k : PositiveTP G)
    (s : Down v) (m : Mixed v) (mu : Mixed u) :
    (∀ᶠ x in atBot, 0 < u x) ∧ (∀ᶠ x in atTop, u x < 0) := by
  obtain ⟨r,hr⟩ := s.cut m
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := mu
  constructor
  · filter_upwards [eventually_lt_atBot x] with t ht
    exact pos_of_mul_pos_right ((mul_pos (k.pos _) hx).trans_le (a.order k hr ht)) (k.pos _).le
  · filter_upwards [eventually_gt_atTop y] with t ht
    exact neg_of_mul_neg_right ((a.order k hr ht).trans_lt
      (mul_neg_of_pos_of_neg (k.pos _) hy)) (k.pos _).le

/-! ## Strict separation of leading coefficients -/

lemma Difference.no_fast_contact (a : Difference G u v) (k : PositiveTP G)
    (kg : Kernel c ω G) (s : Split v h) (hu : ∃ x, u x < 0) :
    ¬ Tendsto (tilt c u) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨b,hb,hl⟩ := kg.lower
  have hr := mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos (c*h)) hb) hx
  intro ht
  have ht' := ht.const_mul (G (x-h))
  rw [mul_zero] at ht'
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht'.eventually (lt_mem_nhds hr))
  let R := max 0 (max (M-h) (x-h))
  have hn : (volume : Measure ℝ) (Ioi R) ≠ 0 := by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero
  obtain ⟨z,hz,hlo⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae hl)
  have hz0 : 0 ≤ z := (le_max_left _ _).trans (le_of_lt hz)
  rw [ite_eq_left hz0] at hlo
  have hzx : x < z+h := sub_lt_iff_lt_add.mp
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz)
  have hzm : M ≤ z+h := sub_le_iff_le_add.mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_of_lt hz))
  have hlow : exp (c*h)*b ≤ exp (c*(z+h))*G (z+h-h) := by
    rw [add_sub_cancel_right,mul_add,add_comm (c*z),Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  have ht₁ := mul_le_mul_of_nonneg_left (a.order k s hzx) (Real.exp_pos (c*(z+h))).le
  rw [← mul_assoc _ (G (z+h-h)),mul_left_comm (exp _) (G (x-h))] at ht₁
  exact (hM _ hzm).not_ge (ht₁.trans (mul_le_mul_of_nonpos_right hlow hx.le))

lemma System.coeff_strict (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (he : c < q*d) (hs : ∀ x, v x < z x) : coeff c q ω v < coeff c q ω z := by
  have hi {u v : ℝ → ℝ} (a : System c d q p ω G H u v) :
      Integrable (tilt c (power q v)) := by
    by_contra hn
    have hp := (a.fast he).1
    rw [coeff,integral_undef hn,mul_zero] at hp
    exact lt_irrefl _ hp
  apply mul_lt_mul_of_pos_left _ a.k.area
  have h (t : ℝ) : 0 < tilt c (power q z) t - tilt c (power q v) t :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (a.snd.pos t).le
      (hs t) a.hq) (Real.exp_pos _))
  have hp := integral_pos_of_integrable_nonneg_nonzero
    ((b.snd.tilt_cont q c).sub (a.snd.tilt_cont q c)) ((hi b).sub (hi a))
    (fun t => (h t).le) (h 0).ne'
  simp only [Pi.sub_apply] at hp
  rwa [integral_sub (hi b) (hi a),sub_pos] at hp

lemma System.coeff_ne (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (j : PositiveTP H) (he : c < q*d)
    (s : Down (v-z)) (hne : u ≠ w) :
    coeff c q ω v ≠ coeff c q ω z := by
  by_cases hm : Mixed (u-w)
  · obtain ⟨r,hr⟩ := (s.power a.snd b.snd a.hq).cut (a.mixed b k hm)
    intro e
    have ht := (a.fast he).2.1.sub (b.fast he).2.1
    rw [e,sub_self] at ht
    apply (a.sub b).no_fast_contact k a.k hr hm.2
    exact ht.congr fun t => (mul_sub _ _ _).symm
  · have h : ∃ x, u x ≠ w x := Function.ne_iff.mp hne
    obtain ⟨x,hx⟩ := h
    rcases hx.lt_or_gt with lt|gt
    · have hall (y : ℝ) : u y ≤ w y := le_of_not_gt fun hy =>
        hm ⟨⟨y,sub_pos.mpr hy⟩,x,sub_neg.mpr lt⟩
      exact (a.coeff_strict b he (b.swap.strict a.swap j hall ⟨x,lt⟩)).ne
    · have hall (y : ℝ) : w y ≤ u y := le_of_not_gt fun hy =>
        hm ⟨⟨x,sub_pos.mpr gt⟩,y,sub_neg.mpr hy⟩
      exact (b.coeff_strict a he (a.swap.strict b.swap j hall ⟨x,gt⟩)).ne'

lemma System.leading_ne (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (j : PositiveTP H) (s : Down (u-w)) (hne : u ≠ w) :
    leading c d q p ω G u v ≠ leading c d q p ω G w z := by
  unfold leading
  split_ifs with he heq
  · exact a.coeff_ne b k j he (a.swap.down b.swap j s) hne
  all_goals
    have hd : d < p*c := (strict_return a.j.rate a.swap.prod (not_lt.mp he)).trans_le
      (mul_le_mul_of_nonneg_left (min_le_left _ _) a.hp.le)
    have hn := a.swap.coeff_ne b.swap j k hd s (fun h => hne (a.row_eq b h))
    have hp := (a.swap.fast hd).1
    have hp' := (b.swap.fast hd).1
    have hn' : coeff d p ω u ^ q ≠ coeff d p ω w ^ q := by
      rcases hn.lt_or_gt with l|r
      · exact (Real.rpow_lt_rpow hp.le l a.hq).ne
      · exact (Real.rpow_lt_rpow hp'.le r a.hq).ne'
    intro h
    apply hn'
    apply mul_left_cancel₀ _ h
  · exact a.k.area.ne'
  · have hh := (a.asymptotic k.pos).1
    simp only [leading,ite_eq_right he,ite_eq_right heq] at hh
    exact left_ne_zero_of_mul hh.ne'

lemma factor_pos (c d : ℝ) {x : ℝ} (hx : 0 < x) : 0 < factor c d x := by
  unfold factor
  split <;> positivity

lemma System.decreasing (a : System c d q p ω G H u v) (k : PositiveTP G) :
    ∀ᶠ x in atTop, deriv u x < 0 := by
  obtain ⟨hl,_,ht⟩ := a.asymptotic k.pos
  have hn := mul_neg_of_neg_of_pos (neg_neg_of_pos
    (lt_min a.k.rate (mul_pos a.hq a.j.rate))) hl
  filter_upwards [ht.eventually (gt_mem_nhds hn),eventually_gt_atTop (0:ℝ)] with t ht ht'
  exact neg_of_mul_neg_right ht (factor_pos _ _ ht').le

/-! ## Transversality

No regularity of the kernel at the origin is needed. For a step of length
`1/n`, multiply the ordered ratios over the unit interval. At a zero of a
row, the gap between the two resulting exponential bounds gives a strictly
negative derivative, by integrating over one of two fixed tails. -/

def inc (G : ℝ → ℝ) (δ x : ℝ) := Real.log (G (x+δ)) - Real.log (G x)

lemma PositiveTP.anti (k : PositiveTP G) {δ : ℝ} (hδ : 0 < δ) : Antitone (inc G δ) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|h'
  · exact le_rfl
  have a := k.tp 0 δ (-y) (-x) hδ (neg_lt_neg h')
  simp only [zero_add,sub_neg_eq_add,add_comm δ] at a
  have b := Real.log_le_log (mul_pos (k.pos _) (k.pos _)) a
  rw [Real.log_mul (k.pos _).ne' (k.pos _).ne',Real.log_mul (k.pos _).ne' (k.pos _).ne'] at b
  unfold inc
  linarith

lemma telescope (G : ℝ → ℝ) (δ x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, inc G δ (x+i*δ) =
      Real.log (G (x+n*δ)) - Real.log (G x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,inc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    ring

lemma PositiveTP.step (k : PositiveTP G) {n : ℕ} (hn : 0 < (n:ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (he : (n:ℝ)*δ = 1) (x : ℝ) :
    (∀ y ≥ x+1, G (y+δ) ≤ exp (inc G 1 x * δ) * G y) ∧
    (∀ y ≤ x, exp (inc G 1 x * δ) * G y ≤ G (y+δ)) := by
  have sum := telescope G δ x n
  rw [he] at sum
  have hr {i : ℕ} (hi : i ∈ Finset.range n) : x ≤ x+i*δ ∧ x+i*δ ≤ x+1 := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
    exact ⟨le_add_of_nonneg_right (by positivity),add_le_add_right
      ((mul_le_mul_of_nonneg_right hi' hδ.le).trans_eq he) _⟩
  have e (y : ℝ) : G (y+δ) = exp (inc G δ y) * G y := by
    rw [inc,Real.exp_sub,Real.exp_log (k.pos _),Real.exp_log (k.pos _),div_mul_cancel₀ _ (k.pos _).ne']
  constructor
  · intro y hy
    have a := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      k.anti hδ ((hr hi).2.trans hy))
    rw [sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
    have b : inc G δ y ≤ inc G 1 x * δ := by
      apply le_of_mul_le_mul_left _ hn
      rw [mul_left_comm,he,mul_one]
      exact a
    rw [e y]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (k.pos _).le
  · intro y hy
    have a := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      k.anti hδ (hy.trans (hr hi).1))
    rw [sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
    have b : inc G 1 x * δ ≤ inc G δ y := by
      apply le_of_mul_le_mul_left _ hn
      rw [mul_left_comm,he,mul_one]
      exact a
    rw [e y]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr b) (k.pos _).le

lemma strict_inc (k : PositiveTP G) (hs : Hardy.OverlapStrict (fun t s => G (t-s))) :
    inc G 1 0 < inc G 1 (-1) := by
  have a := hs 0 1 0 1 (by norm_num) (by norm_num)
  norm_num at a
  have b := Real.log_lt_log (mul_pos (k.pos _) (k.pos _)) a
  rw [Real.log_mul (k.pos _).ne' (k.pos _).ne',Real.log_mul (k.pos _).ne' (k.pos _).ne'] at b
  unfold inc
  norm_num
  linarith

lemma tail_mass {f : ℝ → ℝ} {S : Set ℝ} (hi : Integrable f) (hs : IsOpen S)
    (hne : S.Nonempty) (hf : ∀ t ∈ S, 0 < f t) : 0 < ∫ t in S, f t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hs.measurableSet).mono fun t ht => (hf t ht).le) hi.integrableOn).mpr ?_
  have h : S ⊆ Function.support f := fun t ht => (hf _ ht).ne'
  rw [inter_eq_self_of_subset_right h]
  exact hs.measure_pos volume hne

lemma tail_estimate {F J : ℝ → ℝ} {S : Set ℝ} (hi : Integrable F) (hj : Integrable J)
    (hs : MeasurableSet S) (hf : ∀ t, 0 ≤ F t) (h : ∀ t ∈ S, J t ≤ F t) :
    (∫ t in S, J t) ≤ ∫ t, F t :=
  (integral_mono_ae hj.integrableOn hi.integrableOn
    ((ae_restrict_mem hs).mono h)).trans (setIntegral_le_integral hi (.of_forall hf))

lemma Difference.steep (a : Difference G u v) (k : PositiveTP G)
    (hs : Hardy.OverlapStrict (fun t s => G (t-s))) (s : Split v h)
    (hl : ∀ᶠ y in atBot, 0 < v y) (hr : ∀ᶠ y in atTop, v y < 0)
    {x : ℝ} (hx : u x = 0) :
    ∃ M > (0:ℝ), ∀ n : ℕ, 0 < (n:ℝ) → ∀ δ > (0:ℝ), (n:ℝ)*δ = 1 →
      (exp (inc G 1 (-1)*δ) - exp (inc G 1 0*δ)) * M ≤ -u (x+δ) := by
  obtain ⟨L,hL⟩ := eventually_atBot.mp hl
  obtain ⟨R,hR⟩ := eventually_atTop.mp hr
  let A := Iio (min L (x-1))
  let B := Ioi (max R (x+1))
  let F := fun y => G (x-y) * v y
  have al (y : ℝ) (hy : y ∈ A) : 0 < F y :=
    mul_pos (k.pos _) (hL y (le_trans (le_of_lt hy) (min_le_left _ _)))
  have br (y : ℝ) (hy : y ∈ B) : 0 < -F y :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (k.pos _) (hR y
      (le_trans (le_max_left _ _) (le_of_lt hy))))
  let l := ∫ y in A, F y
  let r := ∫ y in B, -F y
  have lp : 0 < l := tail_mass (a.int x) isOpen_Iio nonempty_Iio al
  have rp : 0 < r := tail_mass (a.int x).neg isOpen_Ioi nonempty_Ioi br
  refine ⟨min l r/2,by positivity,fun n hn δ hδ he => ?_⟩
  let C := exp (inc G 1 0*δ)
  let D := exp (inc G 1 (-1)*δ)
  have cd : C < D := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (strict_inc k hs) hδ)
  let m := G (x+δ-h)/G (x-h)
  let J := fun y => m * F y - G (x+δ-y)*v y
  have ji : Integrable J := ((a.int x).const_mul m).sub (a.int (x+δ))
  have jp (y : ℝ) : 0 ≤ J y := by
    apply sub_nonneg.mpr
    rw [show m = G (x+δ-h)/G (x-h) from rfl,div_mul_eq_mul_div]
    exact (le_div_iff₀' (k.pos _)).mpr (k.sign s (lt_add_of_pos_right x hδ) y)
  have je : (∫ y, J y) = -u (x+δ) := by
    unfold J F
    rw [integral_sub ((a.int x).const_mul m) (a.int _),integral_const_mul,← a.eqn,← a.eqn,
      hx,mul_zero,zero_sub]
  rw [← je]
  rcases le_total (D+C) (2*m) with hm|hm
  · have bound (y : ℝ) (hy : y ∈ A) : (m-C) * F y ≤ J y := by
      have hxy : y < x-1 := (lt_min_iff.mp hy).2
      have hh := (k.step hn hδ he 0).1 (x-y) (by linarith)
      rw [sub_add_eq_add_sub] at hh
      have hh' := mul_le_mul_of_nonneg_right hh
        (hL y (lt_min_iff.mp hy).1.le).le
      change _ ≤ C * _ * _ at hh'
      rw [mul_assoc] at hh'
      rw [sub_mul]
      exact sub_le_sub_left hh' _
    apply le_trans _ (tail_estimate ji ((a.int x).const_mul (m-C)) measurableSet_Iio jp bound)
    rw [integral_const_mul]
    change (D-C) * (min l r / 2) ≤ (m-C) * l
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul (by linarith) (min_le_left _ _) (lt_min lp rp).le (by linarith)
  · have bound (y : ℝ) (hy : y ∈ B) : (D-m) * -F y ≤ J y := by
      have hxy : x+1 < y := (max_lt_iff.mp hy).2
      have hh := (k.step hn hδ he (-1)).2 (x-y) (by linarith)
      rw [sub_add_eq_add_sub] at hh
      have hh' := mul_le_mul_of_nonpos_right hh (hR y (max_lt_iff.mp hy).1.le).le
      change _ ≤ D * _ * _ at hh'
      rw [mul_assoc] at hh'
      change (D-m) * -F y ≤ m * F y - _
      change _ ≤ D * F y at hh'
      linarith
    apply le_trans _ (tail_estimate ji ((a.int x).neg.const_mul (D-m)) measurableSet_Ioi jp bound)
    rw [integral_const_mul]
    change (D-C) * (min l r / 2) ≤ (D-m) * r
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul (by linarith) (min_le_right _ _) (lt_min lp rp).le (by linarith)

lemma Difference.transverse (a : Difference G u v) (k : PositiveTP G)
    (hs : Hardy.OverlapStrict (fun t s => G (t-s))) (s : Split v h)
    (hl : ∀ᶠ y in atBot, 0 < v y) (hr : ∀ᶠ y in atTop, v y < 0)
    {x m : ℝ} (hx : u x = 0) (hd : HasDerivAt u m x) : m < 0 := by
  obtain ⟨M,hM,hm⟩ := a.steep k hs s hl hr hx
  let b := inc G 1 (-1)
  let a₀ := inc G 1 0
  let F := fun t => (exp (b*t) - exp (a₀*t)) * M
  have hf : HasDerivAt F ((b-a₀)*M) 0 := by
    simpa [F] using ((((hasDerivAt_id' (0:ℝ)).const_mul b).exp.sub
      ((hasDerivAt_id' (0:ℝ)).const_mul a₀).exp).mul_const M)
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have htr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n =>
      show 0 < 1/((n:ℝ)+1) by positivity⟩
  have hle : (b-a₀)*M ≤ -m := by
    apply le_of_tendsto_of_tendsto ((hf.tendsto_slope_zero_right).comp htr)
      ((hd.neg.tendsto_slope_zero_right).comp htr)
    refine .of_forall fun n => ?_
    have hn : 0 < ((n+1 : ℕ):ℝ) := by positivity
    have hδ : 0 < r n := by unfold r; positivity
    have ht := hm (n+1) hn (r n) hδ (by simp [r,show (n:ℝ)+1 ≠ 0 by positivity])
    simp only [Function.comp_apply,smul_eq_mul,zero_add,Pi.neg_apply,hx,neg_zero,sub_zero,
      show F 0 = 0 by simp [F]]
    exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr hδ).le
  exact neg_pos.mp ((mul_pos (sub_pos.mpr (strict_inc k hs)) hM).trans_le hle)

lemma System.transverse (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (j : PositiveTP H) (hs : Hardy.OverlapStrict (fun t s => G (t-s)))
    (s : Down (u-w)) (hne : u ≠ w) {x : ℝ} (hx : u x = w x) :
    deriv u x < deriv w x := by
  have hm : Mixed (u-w) := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hne
    constructor
    · by_contra! hn
      have le (t : ℝ) : u t ≤ w t := sub_nonpos.mp (hn t)
      have ht := b.swap.strict a.swap j le ⟨y,(le y).lt_of_ne hy⟩
      exact hx.not_lt (b.strict a k (fun t => (ht t).le) ⟨0,ht 0⟩ x)
    · by_contra! hn
      have le (t : ℝ) : w t ≤ u t := sub_nonneg.mp (hn t)
      have ht := a.swap.strict b.swap j le ⟨y,(le y).lt_of_ne hy.symm⟩
      exact hx.not_gt (a.strict b k (fun t => (ht t).le) ⟨0,ht 0⟩ x)
  have mv := a.mixed_row b k hm
  obtain ⟨hl,hr⟩ := (a.swap.sub b.swap).tails j (s.power a.fst b.fst a.hp)
    (a.swap.mixed b.swap j mv) mv
  obtain ⟨r,cut⟩ := ((a.swap.down b.swap j s).power a.snd b.snd a.hq).cut (a.mixed b k hm)
  apply sub_neg.mp
  refine (a.sub b).transverse k hs cut ?_ ?_ (sub_eq_zero.mpr hx)
    (((a.fst.diff x).hasDerivAt).sub (b.fst.diff x).hasDerivAt)
  · exact hl.mono fun t ht => sub_pos.mpr (Real.rpow_lt_rpow (b.snd.pos t).le
      (sub_pos.mp ht) a.hq)
  · exact hr.mono fun t ht => sub_neg.mpr (Real.rpow_lt_rpow (a.snd.pos t).le
      (sub_neg.mp ht) a.hq)

/-! ## Sliding the two waves -/

lemma end_shift {b L : ℝ} (ht : Tendsto (fun x => factor c b x * u x) atTop (𝓝 L))
    (h : ℝ) : Tendsto (fun x => factor c b x * u (x+h)) atTop
      (𝓝 (exp (-min c b * h) * L)) := by
  have hh := (ht.comp (tendsto_atTop_add_const_right _ h tendsto_id)).const_mul
    (exp (-min c b * h))
  have e (x : ℝ) : exp (-min c b * h) * exp (min c b * (x+h)) = exp (min c b * x) := by
    rw [← Real.exp_add]; congr 1; ring
  by_cases he : c = b
  · have lim := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := h)).div_atTop (tendsto_id (α := ℝ)))
    rw [add_zero] at lim
    have hh' := hh.mul lim
    rw [mul_one] at hh'
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-h)] with x hx hx'
    simp only [Function.comp_apply,id_eq,factor,ite_eq_left he]
    rw [← e x]
    field_simp [show x+h ≠ 0 by linarith]
  · apply hh.congr
    intro x
    simp only [Function.comp_apply,id_eq,factor,ite_eq_right he,div_one]
    rw [← mul_assoc,e]

lemma System.far_right (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (D : ℝ) : ∀ᶠ h in atTop, ∀ t ≥ D, u (t+h) < w t := by
  obtain ⟨_,hu,_⟩ := a.asymptotic k.pos
  obtain ⟨hw,ht,_⟩ := b.asymptotic k.pos
  have hc := lt_min a.k.rate (mul_pos a.hq a.j.rate)
  have lim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).mul_const (leading c d q p ω G u v)
  rw [zero_mul] at lim
  obtain ⟨r,hr⟩ := (lim.eventually (gt_mem_nhds hw)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((end_shift hu r).eventually_lt ht hr).and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (a.decreasing k)
  have anti : StrictAntiOn u (Ici M) := strictAntiOn_of_deriv_neg (convex_Ici _)
    a.fst.cont.continuousOn (fun t h => hM t (interior_subset h))
  let T := max D (max N (M-r))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_max_left D (max N (M-r))))
    b.fst.cont.continuousOn
  obtain ⟨R,hR⟩ := eventually_atTop.mp (a.fst.vanishes.eventually (gt_mem_nhds (b.fst.pos x)))
  filter_upwards [eventually_gt_atTop r,eventually_ge_atTop (R-D)] with h hh hh'
  intro t hD
  rcases le_total t T with hT|hT
  · exact lt_of_lt_of_le (hR (t+h) (by linarith)) (hx ⟨hD,hT⟩)
  · have hN' := hN t (le_trans (le_max_left N (M-r)) (le_trans (le_max_right _ _) hT))
    have hm : M-r ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
    have hr' : t+r < t+h := add_lt_add_right hh t
    exact (anti (show M ≤ t+r by linarith) (show M ≤ t+h by linarith) hr').trans
      (lt_of_mul_lt_mul_left hN'.1 (factor_pos _ _ hN'.2).le)

lemma deriv_rev (a : Wave u) (t : ℝ) : deriv (rev u) t = -deriv u (-t) := by
  simpa using! (((a.diff (-t)).hasDerivAt).comp t (hasDerivAt_id' t).neg).deriv

lemma deriv_tr (a : Wave u) (h t : ℝ) : deriv (tr h u) t = deriv u (t+h) := by
  simpa using! (((a.diff (t+h)).hasDerivAt).comp t ((hasDerivAt_id' t).add_const h)).deriv

lemma down_of_transverse {f : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t, f t = 0 → deriv f t < 0) : Down f := by
  intro x y hxy hx
  by_contra! hy
  have nonempty : (Icc x y ∩ f ⁻¹' {0}).Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxy.le hf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx.le,hy.le⟩)
    exact ⟨t,ht,he⟩
  obtain ⟨t,⟨ht,hz⟩,hle⟩ := (isCompact_Icc.inter_right
    (isClosed_singleton.preimage hf)).exists_isLeast nonempty
  change f t = 0 at hz
  have hxt : x < t := ht.1.lt_of_ne fun h => hx.ne (h ▸ hz)
  have ht' := hd t hz
  have lim := (differentiableAt_of_deriv_ne_zero ht'.ne).hasDerivAt.tendsto_slope_zero_left
  obtain ⟨δ,hδ,hδ',hs⟩ := ((show ∀ᶠ δ in 𝓝[<] (0:ℝ), δ < 0 from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (sub_neg.mpr hxt))).and
      (lim.eventually (gt_mem_nhds ht')))).exists
  change δ < 0 at hδ
  change x-t < δ at hδ'
  simp only [hz,sub_zero,smul_eq_mul] at hs
  have hpos := pos_of_mul_neg_right hs (inv_lt_zero.mpr hδ).le
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show x ≤ t+δ by linarith) hf.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f (t+δ)) from ⟨hx.le,hpos.le⟩)
  have hrt : r < t := by linarith [hr.2]
  exact hrt.not_ge (hle (show r ∈ Icc x y ∩ f ⁻¹' {0} from ⟨⟨hr.1,hrt.le.trans ht.2⟩,he⟩))

lemma waves_down (a : Wave u) (b : Wave w) (h : ℝ)
    (hd : ∀ t, u (t+h) = w t → deriv u (t+h) < deriv w t) : Down (tr h u - w) := by
  have hu := a.translate h
  refine down_of_transverse (hu.cont.sub b.cont) fun t ht => ?_
  rw [deriv_sub (hu.diff t) (b.diff t),deriv_tr a]
  exact sub_neg.mpr (hd t (sub_eq_zero.mp ht))

lemma System.start (a : System c d q p ω G (rev G) u v)
    (b : System c d q p ω G (rev G) w z) (k : PositiveTP G) :
    ∀ᶠ h in atTop, Down (tr h u - w) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (a.decreasing k)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (b.reverse.decreasing k.flip)
  filter_upwards [a.far_right b k (-N),b.reverse.far_right a.reverse k.flip (-M)] with h ha hb
  refine waves_down a.fst b.fst h fun t ht => ?_
  have h₁ : t < -N := lt_of_not_ge fun h => ht.not_lt (ha _ h)
  have h₂ : M < t+h := by
    by_contra! hle
    have hh := hb (-(t+h)) (by linarith)
    simp only [rev,neg_neg,show -(-(t+h)+h) = t by ring] at hh
    exact ht.not_gt hh
  have hn := hN (-t) (by linarith)
  rw [deriv_rev b.fst,neg_neg,neg_lt_zero] at hn
  exact (hM _ h₂.le).trans hn

lemma uniform_separation {a b : ℝ} (hu : Wave u) (hw : Wave w)
    (tu : Tendsto (fun x => factor c d x * u x) atTop (𝓝 a))
    (tw : Tendsto (fun x => factor c d x * w x) atTop (𝓝 b)) (hab : a < b) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ≥ M, tr r u x < w x ∧ u x < tr r w x := by
  obtain ⟨Lu,_,bu⟩ := hu.bound
  obtain ⟨Lw,_,bw⟩ := hw.bound
  have he : Tendsto (fun r : ℝ => exp (max Lu Lw * |r|) * a) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun r : ℝ => exp (max Lu Lw * |r|) * a) by fun_prop).tendsto 0
  obtain ⟨ρ,hρ,hlt⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((he.eventually (gt_mem_nhds hab)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp (((tu.const_mul
    (exp (max Lu Lw * |ρ|))).eventually_lt tw hlt).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨M,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with r hr x hx
  have hr' : |r| < |ρ| := by simpa [Real.dist_eq,abs_of_pos hρ] using hr
  have e := (hM x hx).1
  rw [mul_left_comm] at e
  have ht := lt_of_mul_lt_mul_left e (factor_pos _ _ (hM x hx).2).le
  have hb : 0 ≤ max Lu Lw := by
    have h := (abs_nonneg _).trans (bu 0)
    exact (nonneg_of_mul_nonneg_left h (hu.pos _)).trans (le_max_left _ _)
  have le {A : ℝ} (hA : A ≤ max Lu Lw) :
      exp (A * |r|) ≤ exp (max Lu Lw * |ρ|) :=
    Real.exp_le_exp.mpr (mul_le_mul hA hr'.le (abs_nonneg _) hb)
  have up := MorseCompactness.log_deriv_bound_exp hu.pos (fun t => (hu.diff t).hasDerivAt) bu x r
  have lo := MorseCompactness.log_deriv_bound_exp hw.pos (fun t => (hw.diff t).hasDerivAt) bw (x+r) (-r)
  rw [add_neg_cancel_right,abs_neg] at lo
  simp only [tr]
  exact ⟨lt_of_le_of_lt (up.trans (mul_le_mul_of_nonneg_right (le (le_max_left _ _))
    (hu.pos x).le)) ht,lt_of_mul_lt_mul_left
      ((lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le (le_max_right _ _))
        (hu.pos x).le) ht).trans_le lo) (Real.exp_pos _).le⟩

lemma System.separated (a : System c d q p ω G H u v) (b : System c d q p ω G H w z)
    (k : PositiveTP G) (j : PositiveTP H) (s : Down (u-w)) (hne : u ≠ w) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ≥ M, tr r u x ≠ w x := by
  have tu := (a.asymptotic k.pos).2.1
  have tw := (b.asymptotic k.pos).2.1
  rcases (a.leading_ne b k j s hne).lt_or_gt with hlt|hgt
  · obtain ⟨M,hm⟩ := uniform_separation a.fst b.fst tu tw hlt
    exact ⟨M,hm.mono fun r hr x hx => (hr x hx).1.ne⟩
  · obtain ⟨M,hm⟩ := uniform_separation b.fst a.fst tw tu hgt
    exact ⟨M,hm.mono fun r hr x hx => (hr x hx).2.ne'⟩

lemma down_rev (s : Down (u-w)) : Down (rev w - rev u) := by
  intro x y hxy h
  by_contra! hn
  exact (s (-y) (-x) (neg_lt_neg hxy) (sub_neg.mpr (sub_pos.mp hn))).not_gt
    (sub_pos.mpr (sub_neg.mp h))

lemma System.persist (a : System c d q p ω G (rev G) u v) (b : System c d q p ω G (rev G) w z)
    (k : PositiveTP G) (hs : Hardy.OverlapStrict (fun t s => G (t-s)))
    (s : Down (u-w)) (hne : u ≠ w) :
    ∀ᶠ r in 𝓝 (0:ℝ), Down (tr r u - w) := by
  obtain ⟨R,hR⟩ := a.separated b k k.flip s hne
  have hne' : rev w ≠ rev u := fun h => hne (funext fun t => by
    simpa only [rev,neg_neg] using (congrFun h (-t)).symm)
  obtain ⟨L,hL⟩ := b.reverse.separated a.reverse k.flip k (down_rev s) hne'
  let P (r x : ℝ) := u (x+r) = w x → deriv u (x+r) < deriv w x
  have mid : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (-L-1) R, P r t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ad : Continuous (fun p : ℝ × ℝ => p.2 + p.1) := continuous_snd.add continuous_fst
    by_cases he : u t = w t
    · have h := a.transverse b k k.flip hs s hne he
      have hit := ((a.fst.dc.comp ad).tendsto (0,t)).eventually_lt
        ((b.fst.dc.comp continuous_snd).tendsto (0,t)) (by simpa using h)
      exact hit.mono fun _ hz _ => hz
    · have hit := (((a.fst.cont.comp ad).sub (b.fst.cont.comp continuous_snd)).tendsto (0,t)).eventually
        (eventually_ne_nhds (by simpa using sub_ne_zero.mpr he : _ ≠ (0:ℝ)))
      exact hit.mono fun _ hz eq => (hz (sub_eq_zero.mpr eq)).elim
  filter_upwards [hR,hL,mid,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr hl hm h1
  refine waves_down a.fst b.fst r fun t he => ?_
  rcases le_total R t with ht|ht
  · exact (hr _ ht he).elim
  rcases le_total (-L-1) t with ht'|ht'
  · exact hm t ⟨ht',ht⟩ he
  · exact (hl (-(t+r)) (by linarith) (by
      simp only [tr,rev,neg_neg,show -(-(t+r)+r) = t by ring,he])).elim

/-- The sliding comparison. If the two orbits were disjoint, the set of good
shifts would be clopen. Very negative shifts give the opposite crossing. -/
theorem translate_eq (a : System c d q p ω G (rev G) u v)
    (b : System c d q p ω G (rev G) w z)
    (k : PositiveTP G) (hs : Hardy.OverlapStrict (fun t s => G (t-s))) :
    ∃ h, tr h u = w ∧ tr h v = z := by
  by_contra! hn
  let S := {h : ℝ | Down (tr h u - w)}
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have ne : tr h u ≠ w := fun e => hn h e ((a.translate h).swap.row_eq b.swap e)
    have hp := (a.translate h).persist b k hs hh ne
    have ht : Tendsto (fun r => r-h) (𝓝 h) (𝓝 0) := by
      simpa using! (continuous_id.sub (continuous_const (y := h))).tendsto h
    apply (ht.eventually hp).mono
    intro r hr
    have eq : tr (r-h) (tr h u) = tr r u := by
      funext x
      simp [tr,add_assoc]
    exact eq ▸ hr
  have cl : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro h hh
    change ¬ Down (tr h u - w) at hh
    unfold Down at hh
    push Not at hh
    obtain ⟨x,y,hxy,hx,hy⟩ := hh
    have co (x : ℝ) : Continuous (fun r => (tr r u - w) x) :=
      (a.fst.cont.comp (continuous_const.add continuous_id)).sub continuous_const
    filter_upwards [(co x).continuousAt.eventually (gt_mem_nhds hx),
      (co y).continuousAt.eventually (lt_mem_nhds hy)] with r hr hr'
    exact fun h => hr'.not_ge (h x y hxy hr)
  have all : S = univ := (show IsClopen S from ⟨cl,op⟩).eq_univ (a.start b k).exists
  obtain ⟨r,hr,hu,hw⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((a.fst.left.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds (b.fst.pos 0)) |>.and
      (b.fst.vanishes.eventually (gt_mem_nhds (a.fst.pos 0))))).exists
  have good : -r ∈ S := all.symm ▸ mem_univ _
  have bad := good 0 r hr (sub_neg.mpr (by simpa only [tr,zero_add] using! hu))
  exact bad.not_gt (sub_pos.mpr (by simpa only [tr,add_neg_cancel] using hw))

/-! ## Application to the physical cylindrical equations -/

open Unconditional Bare

variable {n : ℕ} {E : Exponents n}

abbrev CylSystem (E : Exponents n) (u v : ℝ → ℝ) :=
  System (E.b-E.γ) (E.a-E.β) E.Q E.P ((SecantSpectrum.surface n).real univ)
    (cylOfExponents E).G (rev (cylOfExponents E).G) u v

lemma centered_wave {m : ℝ} (hp : MovingPlanes.ProfileFacts m u) (hl : LogBound u) : Wave u := by
  obtain ⟨pos,_,hc,_,left,right,hd,_⟩ := hp
  exact ⟨profile_of_limits pos hc.continuous left right,left,hd,hl⟩

lemma centered_system (S : CenteredSolution E) : CylSystem E S.uLog S.vLog := by
  obtain ⟨k,j⟩ := cylOfExponents_kernels E
  exact ⟨centered_wave S.uLog_facts S.logBound.1,centered_wave S.vLog_facts S.logBound.2,
    k,j,S.ids.Q_pos,S.ids.P_pos,by rw [mul_comm]; exact E.product,
    S.radial_row_u.2.trans (lag_eq _ _),S.radial_row_v.2.trans (lag_eq _ _)⟩

lemma smooth_of_slope {m : ℝ} (hu : Regular m u) (h : Continuous (SublinearChart.slope u)) :
    ContDiff ℝ 1 u := by
  have e : deriv u = fun t => SublinearChart.slope u t * u t :=
    funext fun t => (div_mul_cancel₀ _ (hu.pos t).ne').symm
  exact contDiff_one_iff_deriv.mpr ⟨hu.diff,by rw [e]; exact h.mul hu.diff.continuous⟩

lemma fiber_system {x : Fields} (hx : x ∈ fiber (cylOfExponents E)) :
    CylSystem E x.1 x.2 := by
  obtain ⟨k,j⟩ := cylOfExponents_kernels E
  obtain ⟨hu,hv,bu,bv,_⟩ := fiber_regular_and_energy E hx
  have ids := Riesz.steinWeiss E.admissible
  have hd := SublinearChart.dilation_mem (p := cylOfExponents E) (Z := fields x)
    ids.P_pos ids.Q_pos k.integrable j.integrable hu hv bu bv hx.1.1
  refine ⟨⟨hx.2.1,hx.2.2.2.1,smooth_of_slope hu hd.fst.1,bu⟩,
    ⟨hx.2.2.1,hx.2.2.2.2,smooth_of_slope hv hd.snd.1,bv⟩,
    k,j,ids.Q_pos,ids.P_pos,by rw [mul_comm]; exact E.product,?_,?_⟩
  · simpa only [T,zero_mul,Real.exp_zero,one_mul,power] using! congrArg Prod.fst hx.1.1
  · rw [← convRev_eq]
    exact congrArg Prod.snd hx.1.1

lemma centered_exists {f : Pair n} (hf : E.solves f) :
    ∃ (c : Space n) (S : CenteredSolution E), (0 < E.β + E.γ → c = 0) ∧
      (fun x => f.1 (x+c)) =ᵐ[volume] S.U ∧ (fun x => f.2 (x+c)) =ᵐ[volume] S.V := by
  by_cases hw : 0 < E.β + E.γ
  · obtain ⟨S,h₁,h₂⟩ := CenteredSolution.ofWeighted E hw hf
    exact ⟨0,S,fun _ => rfl,by simpa using h₁,by simpa using h₂⟩
  · have hβ : E.β = 0 := by linarith [E.admissible.left,E.admissible.right]
    have hγ : E.γ = 0 := by linarith [E.admissible.left,E.admissible.right]
    obtain ⟨c,S,h₁,h₂,_⟩ := CenteredSolution.ofUnweighted E hβ hγ hf
    exact ⟨c,S,fun h => (hw h).elim,h₁,h₂⟩

lemma cyl_tp (E : Exponents n) (ho : 2 ≤ E.α) :
    PositiveTP (cylOfExponents E).G ∧
    Hardy.OverlapStrict (fun t s => (cylOfExponents E).G (t-s)) := by
  obtain ⟨x,hx,_⟩ := exists_extremal_fiber E
  obtain ⟨_,S,_⟩ := centered_exists (solves_of_fiber E hx).1
  exact ⟨⟨S.G_pos_of_ge_two ho,(S.G_tp2_high_order ho).1⟩,(S.G_tp2_high_order ho).2⟩

/-- Each median-normalized fiber contains exactly one point. This holds
for the entire positive solution set, prior to testing the Morse index. -/
theorem fiber_unique (E : Exponents n) (ho : 2 ≤ E.α) :
    ∃! x : Fields, x ∈ fiber (cylOfExponents E) := by
  obtain ⟨x,hx,_⟩ := exists_extremal_fiber E
  refine ⟨x,hx,fun y hy => ?_⟩
  obtain ⟨k,hs⟩ := cyl_tp E ho
  obtain ⟨h,hu,hv⟩ := translate_eq (fiber_system hx) (fiber_system hy) k hs
  have h0 : h = 0 := by
    have hmx : MorseCompactness.medianIntegral (fun t => x.1 t ^ (E.P+1)) 0 = 0 := by
      simpa only [MorseCompactness.medianIntegral,sub_zero,median,power] using! hx.1.2
    apply MorseCompactness.shift_eq_zero_of_medianIntegral_zero
      (fiber_regular_and_energy E hx).2.2.2.2.1
      (.of_forall fun t => Real.rpow_pos_of_pos (hx.2.1.pos t) _) hmx
    have he (t : ℝ) : x.1 (t+h) = y.1 t := congrFun hu t
    simp_rw [he]
    exact hy.1.2
  subst h
  apply Prod.ext
  · ext t; simpa only [tr,add_zero] using (congrFun hu t).symm
  · ext t; simpa only [tr,add_zero] using (congrFun hv t).symm

lemma orbit_from_fiber {f : Pair n} (hf : E.solves f) :
    ∃ x ∈ fiber (cylOfExponents E), E.orbit E.a E.b (physicalPairOfFields E x) f := by
  obtain ⟨c,S,hc,hU,hV⟩ := centered_exists hf
  obtain ⟨x,hx,r,hr,h₁,h₂⟩ := center_solves_to_fiber E hf hU hV S.regU S.regV
    S.rowU S.rowV S.physU.2.1 S.physV.2.1
  exact ⟨x,hx,r,hr,c,hc,h₁,h₂⟩

theorem physical_unique (E : Exponents n) (ho : 2 ≤ E.α) {f g : Pair n}
    (hf : E.solves f) (hg : E.solves g) : E.orbit E.a E.b f g := by
  obtain ⟨x,hx,hf'⟩ := orbit_from_fiber hf
  obtain ⟨y,hy,hg'⟩ := orbit_from_fiber hg
  obtain rfl := (fiber_unique E ho).unique hx hy
  exact BareBridge.orbit_trans E (BareBridge.orbit_symm E hf') hg'

theorem extremal_unique (E : Exponents n) (ho : 2 ≤ E.α) {f g : Pair n}
    (hf : E.extremal f) (hg : E.extremal g) :
    E.orbit ((n:ℝ)/E.p) ((n:ℝ)/E.r) f g :=
  orbit_extremal_of_orbit_solves E hf hg (physical_unique E ho
    (extremal_to_solves_unconditional E hf).1 (extremal_to_solves_unconditional E hg).1)

/-! ## Bare orbit statements -/

/-- One normalized extremizer and one centered potential pair exhaust the
two orbits. In fact the potential orbit contains every positive solution. -/
theorem bare_orbit_representatives (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧ RadialMorseTest e U V ∧
      (∀ u v, IsBarePotentialSystem e u v → SamePotentialOrbit e U V u v) ∧
      (∀ f g, IsBareExtremal e f g → SameNormalizedOrbit e F G f g) := by
  obtain ⟨U,V,F,G,_,_,_,hu,hf,hc,hm,_⟩ :=
    (MainUpgrades.bare_theorem_2_high_order_nondegeneracy e ho).1
  refine ⟨U,V,F,G,hu,hf,hc,hm,fun u v huv => ?_,fun f g hfg => ?_⟩
  · exact (samePotentialOrbit_iff_global_orbit e U V u v).mpr (physical_unique e.toGlobal ho
      ((isBarePotentialSystem_iff_global_solves e U V).mp hu)
      ((isBarePotentialSystem_iff_global_solves e u v).mp huv))
  · exact (sameNormalizedOrbit_iff_global_orbit e F G f g).mpr (extremal_unique e.toGlobal ho
      ((BareBridge.isBareExtremal_iff_global_extremal e F G).mp hf)
      ((BareBridge.isBareExtremal_iff_global_extremal e f g).mp hfg))

/-- Theorem 1 at order at least two, including both sublinear regimes.
The dimension condition follows from `2 ≤ e.α < n`. -/
theorem bare_theorem_1_high_order_uniqueness (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  obtain ⟨U,V,F,G,hu,hf,hc,hm,hs,he⟩ := bare_orbit_representatives e ho
  exact ⟨U,V,F,G,hu,hf,hc,hm,fun u v huv _ => hs u v huv,he⟩

/-- Theorem 3(i), high orders. This includes `α = 2` without either convexity
restriction, with physical normalization by the sharp constant. -/
theorem bare_theorem_3_high_order_classification (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      (let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
       IsBarePotentialSystem e (fun x => E ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1))
         (fun y => E ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1))) ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ u₁ v₁ u₂ v₂, IsBareEulerLagrange e u₁ v₁ → IsBareEulerLagrange e u₂ v₂ →
        SameNormalizedOrbit e u₁ v₁ u₂ v₂) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  obtain ⟨U,V,F,G,hu,hf,_,_,hs,he⟩ := bare_orbit_representatives e ho
  refine ⟨U,V,F,G,hu,hf,?_,hs,fun _ _ _ _ h₁ h₂ => ?_,he⟩
  · apply (isBarePotentialSystem_iff_global_solves e _ _).mpr
    have hfg := (BareBridge.isBareExtremal_iff_global_extremal e F G).mp hf
    have h := (extremal_to_solves_unconditional e.toGlobal hfg).1
    rw [(extremal_pairing_eq_sharpConst e.toGlobal hfg).1] at h
    rw [BareBridge.sharpSWConstant_eq_global_sharp]
    exact h
  · exact sameNormalizedOrbit_of_potentialOrbit_rpow h₁.1 h₂.1
      (physical_unique e.toGlobal ho h₁.toGlobalSolves h₂.toGlobalSolves)

/-! ## From the physical Morse test to the cylindrical threshold

The public gap theorem supplies a *bare* centered witness. We need the spectral
identity on the same representative for the implicit function theorem. The
integral conversions below adapt the change of measure in `MainUpgrades`.
The upper bound is only needed on the lift of the principal Hardy vector.
-/

section Spectral

open Real
open scoped InnerProductSpace InnerProduct
open Papers.arxiv_2607_05922

lemma fullOp_adj_bare_ae {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (h : Lp ℝ 2 S.probU) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ((S.fullOp†) h) y =
        (∫ x : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * h x)) / S.V y := by
  have := S.neZero
  have hrep := S.volume_ac_probV.ae_le (S.fullOp_adj_represents h)
  filter_upwards [hrep, (volume : Measure (Space n)).ae_ne 0] with y hy hy0
  rw [hy.2]
  have hswap_int : (∫ x, Function.swap S.fullKernel y x * h x ∂S.probU) =
      ∫ x, S.swap.fullKernel y x * h x ∂S.swap.probV := by
    rw [S.swap_probV]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [Function.swap]; rw [S.fullKernel_swap]
  rw [hswap_int, S.swap.fullKernel_integral_row hy0 (h : Space n → ℝ)]
  have hVpos : 0 < S.V y := S.regV.pos y hy0
  have hrowV : S.V y = ‖y‖ ^ (-e.toGlobal.γ) * MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y :=
    S.rowV y hy0
  have hny : 0 < ‖y‖ ^ (-e.toGlobal.γ) := rpow_pos_of_pos (norm_pos_iff.mpr hy0) _
  have hXpos : 0 < MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hny.le hle).not_gt (hrowV ▸ hVpos)
  have hinv : (MovingPlanes.X S.swap.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ = ‖y‖ ^ (-e.toGlobal.γ) / S.V y := by
    change (MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ = ‖y‖ ^ (-e.toGlobal.γ) / S.V y
    rw [hrowV]; field_simp [hXpos.ne', hny.ne']
  change (MovingPlanes.X S.swap.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ *
      ∫ (y_1 : Space n),
        OddReflection.riesz S.swap.l y y_1 *
            MovingPlanes.source e.toGlobal.β e.toGlobal.P S.U y_1 *
          h y_1 = _
  rw [hinv, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold swKernel MovingPlanes.source OddReflection.riesz CenteredSolution.l
  simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ, BareExponents.toGlobal_P]
  have hα_sw : (swapExp e.toGlobal).α = e.α := rfl
  have hexp : -((n : ℝ) - e.α) = -(n : ℝ) + e.α := by ring
  rw [hα_sw, hexp]
  ring

lemma integral_probU_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (f : Space n → ℝ) :
    (∫ y, f y ∂S.probU) = S.mass⁻¹ * ∫ y, f y * S.U y ^ (e.P + 1) := by
  have := S.neZero
  have hd_meas : Measurable (fun y : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.U y‖ₑ ^ (e.toGlobal.P + 1)) :=
    measurable_const.mul (S.regU.meas.enorm.pow_const _)
  rw [S.probU_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hd_meas
    (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.P_pos]) enorm_ne_top))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
  have hUy : 0 < S.U y := S.regU.pos y hy
  have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.U y‖ₑ ^ (e.toGlobal.P + 1)).toReal =
      S.mass⁻¹ * S.U y ^ (e.P + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
      ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hUy.le, ENNReal.toReal_ofReal hUy.le]
    rfl
  rw [smul_eq_mul, hden]; ring

lemma integral_probV_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (g : Space n → ℝ) :
    (∫ w, g w ∂S.probV) = S.mass⁻¹ * ∫ w, g w * S.V w ^ (e.Q + 1) := by
  rw [← S.swap_probU, ← S.swap_mass]
  exact integral_probU_eq (e := e.swap) S.swap g

lemma radToLp_integrals_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal)
    (hL : Riesz.L2 S.radMu) {h : ℝ → ℝ} (he : (hL : ℝ → ℝ) =ᵐ[S.radMu] h) :
    (∫ r, hL r ∂S.radMu) = S.mass⁻¹ * ∫ y : Space n, h ‖y‖ * S.U y ^ (e.P + 1) ∧
    ‖hL‖ ^ 2 = S.mass⁻¹ * ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) ∧
    ‖(S.radOp†) hL‖ ^ 2 = S.mass⁻¹ *
      ∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
          S.V w ^ (e.Q + 1) := by
  have hmp : MeasurePreserving (norm : Space n → ℝ) S.probU S.radMu := ⟨measurable_norm, rfl⟩
  have hpull : ∀ᵐ y : Space n ∂volume, (S.pullU hL) y = h ‖y‖ :=
    by
      filter_upwards [S.volume_ac_probU.ae_le (S.pullU_ae hL),
        S.volume_ac_probU.ae_eq (hmp.quasiMeasurePreserving.ae_eq_comp he)] with y hy hy'
      exact hy.trans hy'
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (∫ r, hL r ∂S.radMu) = ∫ y, (S.pullU hL) y ∂S.probU := by
      have hae := S.pullU_ae hL
      rw [integral_congr_ae hae]
      exact MeasureTheory.integral_map measurable_norm.aemeasurable (Lp.aestronglyMeasurable hL)
    rw [h1, integral_probU_eq S]
    congr 1
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])
  · have h1 : ‖hL‖ ^ 2 = ∫ y, (S.pullU hL) y ^ 2 ∂S.probU := by
      rw [← S.pullU.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun y => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [h1, integral_probU_eq S]
    congr 1
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])
  · have h1 : ‖(S.radOp†) hL‖ ^ 2 = ∫ w, ((S.fullOp†) (S.pullU hL)) w ^ 2 ∂S.probV := by
      rw [← S.pullV.norm_map, S.pullV_radOp_adj, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun w => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [h1, integral_probV_eq S]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [fullOp_adj_bare_ae S (S.pullU hL)] with w hw
    rw [hw]
    congr 3
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])

lemma adjoint_bound {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal)
    (hmorse : ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y‖ * S.U y ^ (e.P + 1)) = 0 →
      e.P * e.Q *
        (∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1)) ≤
      ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) :
    ∀ f : Riesz.L2 S.radMu, Riesz.Centered f →
      e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have := S.radMu_prob
  intro f hf
  obtain ⟨seq, B, hseq, htend⟩ := MorseCompactness.exists_bounded_centered_approx f hf
  have hstep : ∀ k : ℕ, e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2 ≤ ‖seq k‖ ^ 2 :=
    fun k => by
      obtain ⟨hBk, hcen_k, hbd_k⟩ := hseq k
      let f0 : ℝ → ℝ := (Lp.aestronglyMeasurable (seq k)).mk (seq k)
      let h' : ℝ → ℝ := fun r => max (-B k) (min (B k) (f0 r))
      have hh'_m : Measurable h' :=
        measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable (seq k)).measurable_mk)
      have hh'_bd : ∀ r, |h' r| ≤ B k := fun r =>
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hseq_eq : (seq k : ℝ → ℝ) =ᵐ[S.radMu] h' := by
        filter_upwards [(Lp.aestronglyMeasurable (seq k)).ae_eq_mk, hbd_k] with r hmk hr
        dsimp only [h',f0]
        rw [← hmk,min_eq_right (abs_le.mp hr).2,max_eq_right (abs_le.mp hr).1]
      obtain ⟨h1,h2,h3⟩ := radToLp_integrals_eq S (seq k) hseq_eq
      have hcen_phys : (∫ y : Space n, h' ‖y‖ * S.U y ^ (e.P + 1)) = 0 := by
        have hzero : S.mass⁻¹ * ∫ y : Space n, h' ‖y‖ * S.U y ^ (e.P + 1) = 0 := by
          rw [← h1]; exact hcen_k
        exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero S.mass_pos.ne')
      have hphys := hmorse h' hh'_m ⟨B k, hh'_bd⟩ hcen_phys
      have hmul := mul_le_mul_of_nonneg_left hphys (inv_nonneg.mpr S.mass_pos.le)
      rw [← h2] at hmul
      calc e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2
          = S.mass⁻¹ * (e.P * e.Q * ∫ w : Space n,
              ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h' ‖y‖)) / S.V w) ^ 2 *
                S.V w ^ (e.Q + 1)) := by
            rw [h3]; simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]; ring
        _ ≤ ‖seq k‖ ^ 2 := hmul
  have hlhs : Tendsto (fun k => e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2)
      atTop (𝓝 (e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) f‖ ^ 2)) :=
    ((((S.radOp†).continuous.tendsto f).comp htend).norm.pow 2).const_mul _
  have hrhs : Tendsto (fun k => ‖seq k‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := htend.norm.pow 2
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)

lemma principal_test {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    (ho : 2 ≤ e.α)
    (hb : ∀ f : Riesz.L2 S.radMu, Riesz.Centered f →
      e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) f‖ ^ 2 ≤ ‖f‖ ^ 2) :
    e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  have := S.cylMu_nullSingleton
  have := S.cylNu_nullSingleton
  let v := S.cylPrincipal ho
  let u := ((Riesz.Dop S.cylMu)†) v
  let f := S.expIsoU.symm u
  have hu : S.expIsoU f = u := S.expIsoU.apply_symm_apply u
  obtain ⟨hc,hn⟩ := Riesz.lift_centered v
  have hf : Riesz.Centered f := by
    have hemb : MeasurableEmbedding Real.exp :=
      Real.continuous_exp.measurable.measurableEmbedding Real.exp_injective
    have hae : (S.expIsoU f : ℝ → ℝ) =ᵐ[S.cylMu] fun t => f (Real.exp t) :=
      Lp.coeFn_compMeasurePreserving f S.mp_expU
    unfold Riesz.Centered
    rw [← S.mp_expU.integral_comp hemb (f : ℝ → ℝ),← integral_congr_ae hae,hu]
    exact hc
  have hv : ‖v‖ = 1 := (S.cylPrincipal_exists ho).choose_spec.1
  have hw : ‖(S.cylT†) v‖ = ‖S.cylT‖ := (S.cylPrincipal_exists ho).choose_spec.2.2.1
  have norm : ‖f‖ = 1 := (S.expIsoU.symm.norm_map _).trans (hn.trans hv)
  have htr := Riesz.transfer_norm S.cylLaw S.cylOp_represents hc
  rw [Riesz.Dop_coisometry] at htr
  have adj : S.cylOp† = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]
    exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  have nt : ‖(S.radOp†) f‖ = ‖S.cylT‖ := by
    rw [← hw]
    change _ = ‖((Riesz.conjugate S.cylMu S.cylNu S.cylOp)†) v‖
    rw [htr,adj]
    simp only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,LinearIsometryEquiv.norm_map]
    rfl
  have h := hb f hf
  rw [norm,one_pow,nt] at h
  exact (S.cyl_occurrence ho).resolve_right
    ((mul_lt_mul_of_pos_left (S.cyl_gap ho).2.1 (mul_pos S.ids.P_pos S.ids.Q_pos)).trans_le h).not_ge

/-- The chosen representative passes the Morse test with center exactly zero.
The normalization and the test both prescribe antipodal symmetry. -/
lemma centered_test (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ S : CenteredSolution e.toGlobal, ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y‖ * S.U y ^ (e.P + 1)) = 0 →
      e.P * e.Q *
        (∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1)) ≤
      ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) := by
  obtain ⟨U,V,_,_,hsol,_,hnorm,⟨x₀,_,hsym,htest⟩,_⟩ :=
    bare_theorem_1_high_order_uniqueness e ho
  obtain ⟨c,S,_,hU,hV⟩ := centered_exists ((isBarePotentialSystem_iff_global_solves e U V).mp hsol)
  have hz : (0 : Space n) = c := center_unique_of_radialStrict hU S.regU S.physU.2.1
    (.of_forall fun x => by simp only [add_zero]; exact (hnorm.1 x (-x) (norm_neg _).symm).1)
  have hz' : x₀ = c := center_unique_of_radialStrict hU S.regU S.physU.2.1 hsym
  subst c
  subst x₀
  simp only [add_zero] at hU hV
  change U =ᵐ[volume] S.U at hU
  change V =ᵐ[volume] S.V at hV
  refine ⟨S,?_⟩
  intro f hf hB hcen
  have hc : (∫ y : Space n, f ‖y - 0‖ * U y ^ (e.P + 1)) = 0 := by
    rw [← hcen]
    exact integral_congr_ae (hU.mono fun y hy => by dsimp only; rw [sub_zero,hy])
  have hh := htest f hf hB hc
  simp only [sub_zero] at hh
  have eq (w : Space n) : (∫ y, swKernel n e.α e.γ e.β w y * (U y ^ e.P * f ‖y‖)) =
      ∫ y, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * f ‖y‖) :=
    integral_congr_ae (hU.mono fun y hy => by dsimp only; rw [hy])
  simp_rw [eq] at hh
  exact le_trans (le_of_eq (congrArg (e.P*e.Q*·)
    (integral_congr_ae (hV.mono fun w hw => by dsimp only; rw [hw]))))
    (hh.trans_eq (integral_congr_ae (hU.mono fun y hy => by dsimp only; rw [hy])))

/-- The same representative saturates the cylindrical spectral threshold. -/
theorem centered_threshold (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ S : CenteredSolution e.toGlobal, e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  obtain ⟨S,h⟩ := centered_test e ho
  exact ⟨S,principal_test S ho (adjoint_bound S h)⟩

end Spectral

/-! ## Local charts with the actual log-line marginals -/

section Charts
open scoped InnerProductSpace InnerProduct

lemma cyl_row {μ ν : Measure ℝ} {M : ℝ} {K : ℝ → ℝ → ℝ}
    {A : Riesz.L2 ν →L[ℝ] Riesz.L2 μ}
    (hu : Wave u) (hv : Wave v) (hM : 0 < M)
    (hν : ν = volume.withDensity (fun y => ENNReal.ofReal (M⁻¹ * v y ^ (q+1))))
    (hK : ∀ t y, K t y = M * G (t-y) / (u t * v y))
    (hA : Riesz.Represents A K)
    {f g : ℝ → ℝ} {a : Riesz.L2 μ} {b : Riesz.L2 ν}
    (ha : ∀ᵐ t ∂μ, a t = f t) (hb : ∀ᵐ t ∂ν, b t = g t)
    (h : ∀ t, u t * f t = q * conv G (fun y => v y ^ q * g y) t) :
    a = q • A b := by
  have hm : Measurable (fun y => ENNReal.ofReal (M⁻¹ * v y ^ (q+1))) :=
    (measurable_const.mul (hv.cont.measurable.pow_const _)).ennreal_ofReal
  apply Lp.ext
  filter_upwards [ha,hA b,Lp.coeFn_smul q (A b)] with t ht hA' he
  apply mul_left_cancel₀ (hu.pos t).ne'
  rw [ht,he,h]
  change _ = u t * (q * A b t)
  rw [mul_left_comm (u t),hA'.2]
  congr 1
  rw [← lag_eq,MovingPlanes.lag]
  have hbg : (∫ y, K t y * b y ∂ν) = ∫ y, K t y * g y ∂ν :=
    integral_congr_ae (hb.mono fun y hy => by dsimp only; rw [hy])
  rw [hbg,hν,integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul,hK,ENNReal.toReal_ofReal
    (mul_nonneg (inv_nonneg.mpr hM.le) (Real.rpow_pos_of_pos (hv.pos y) _).le),
    Real.rpow_add_one (hv.pos y).ne']
  field_simp [hM.ne',(hu.pos t).ne',(hv.pos y).ne']

lemma cyl_line (S : CenteredSolution E) (ho : 2 ≤ E.α)
    (hm : E.P * E.Q * S.cylSecond = 1)
    {a : Riesz.L2 S.cylMu} (ha : a = (E.P * E.Q) • S.cylOp ((S.cylOp†) a)) :
    ∃ r : ℝ, a = r • S.cylDilation := by
  let f := S.expIsoU.symm a
  have adj : S.cylOp† = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]
    exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  rw [adj,S.cylOp_eq] at ha
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] at ha
  have hf : f = (E.P * E.Q) • S.radOp ((S.radOp†) f) := by
    change a = (E.P * E.Q) • S.expIsoU (S.radOp ((S.radOp†) f)) at ha
    apply S.expIsoU.injective
    rw [map_smul,show S.expIsoU f = a from S.expIsoU.apply_symm_apply _]
    exact ha
  have hm' : S.pullU f ∈ S.linKer := by
    rw [S.mem_linKer_iff,← S.pullV_radOp_adj,← S.pullU_radOp,← map_smul]
    exact congrArg S.pullU hf
  obtain ⟨r,hr⟩ := (S.cyl_dilation_line ho hm).unique _ hm' (S.pullU_radial f)
  rw [CenteredSolution.dilationMode,← map_smul] at hr
  refine ⟨r,S.expIsoU.symm.injective ?_⟩
  rw [map_smul]
  exact S.pullU.injective hr

lemma simple_centered (S : CenteredSolution E) (ho : 2 ≤ E.α)
    (hm : E.P * E.Q * S.cylSecond = 1) :
    ChartEstimates.SimpleDilation (cylOfExponents E) (S.uLog,S.vLog) := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  intro f g hf hg hl hr
  obtain ⟨cf,B,bf⟩ := hf
  obtain ⟨cg,C,bg⟩ := hg
  have mf : MemLp f 2 S.cylMu := MemLp.of_bound cf.aestronglyMeasurable B (.of_forall bf)
  have mg : MemLp g 2 S.cylNu := MemLp.of_bound cg.aestronglyMeasurable C (.of_forall bg)
  let a := mf.toLp f
  let b := mg.toLp g
  have su := (centered_system S).fst
  have sv := (centered_system S).snd
  have ha : a = E.Q • S.cylOp b :=
    cyl_row (G := S.G) su sv S.cylMass_pos rfl (fun _ _ => rfl) S.cylOp_represents
      mf.coeFn_toLp mg.coeFn_toLp hl
  have hk (t y : ℝ) : Function.swap S.cylKernel t y =
      S.cylMass * rev S.G (t-y) / (S.vLog t * S.uLog y) := by
    simp only [Function.swap,CenteredSolution.cylKernel,rev,neg_sub,mul_comm (S.vLog t)]
  have hb : b = E.P • (S.cylOp†) a :=
    cyl_row sv su S.cylMass_pos rfl hk S.cylOp_adj_represents mg.coeFn_toLp mf.coeFn_toLp hr
  have gram : a = (E.P * E.Q) • S.cylOp ((S.cylOp†) a) := by
    rwa [hb,map_smul,smul_smul,mul_comm E.Q] at ha
  obtain ⟨r,he⟩ := cyl_line S ho hm gram
  have heq : f =ᵐ[S.cylMu] fun t => r * (deriv S.uLog t / S.uLog t) := by
    filter_upwards [mf.coeFn_toLp,Lp.coeFn_smul r S.cylDilation,S.cylDilation_spec.2.1]
      with t ht hsm hD
    change a t = f t at ht
    rw [← ht,he,hsm,Pi.smul_apply,smul_eq_mul,hD]
  have ac : volume ≪ S.cylMu := by
    refine Compactness.ac_withDensity_of_pos
      ((measurable_const.mul (su.cont.measurable.pow_const _)).ennreal_ofReal) ?_
    exact .of_forall fun t => (ENNReal.ofReal_pos.mpr
      (mul_pos (inv_pos.mpr S.cylMass_pos) (Real.rpow_pos_of_pos (su.pos t) _)))
  exact ⟨r,congrFun (Measure.eq_of_ae_eq (ac.ae_eq heq) cf
    (continuous_const.mul (su.dc.div su.cont (fun t => (su.pos t).ne'))))⟩

lemma tr_relative {f g : ℝ → ℝ}
    (hr : ∀ t, tr h u t * f t = q * conv G (fun y => tr h v y ^ q * g y) t) (t : ℝ) :
    u t * tr (-h) f t = q * conv G (fun y => v y ^ q * tr (-h) g y) t := by
  simpa only [tr,conv,add_sub_right_comm,add_assoc _ (-h) h,neg_add_cancel,add_zero] using hr (t + -h)

lemma simple_translate (a : Wave u) (h : ℝ)
    (hs : ChartEstimates.SimpleDilation (cylOfExponents E) (u,v)) :
    ChartEstimates.SimpleDilation (cylOfExponents E) (tr h u,tr h v) := by
  intro f g hf hg hl hr
  have shift {k : ℝ → ℝ} (hk : Continuous k ∧ ∃ B, ∀ t, ‖k t‖ ≤ B) :
      Continuous (tr (-h) k) ∧ ∃ B, ∀ t, ‖tr (-h) k t‖ ≤ B := by
    obtain ⟨hc,B,hB⟩ := hk
    exact ⟨hc.comp (continuous_id.add continuous_const),B,fun _ => hB _⟩
  obtain ⟨r,he⟩ := hs _ _ (shift hf) (shift hg) (tr_relative hl) (tr_relative hr)
  refine ⟨r,fun t => ?_⟩
  change f t = r * (deriv (tr h u) t / tr h u t)
  rw [deriv_tr a]
  simpa only [tr,add_neg_cancel_right] using he (t+h)

theorem fiber_simple (e : BareExponents n) (ho : 2 ≤ e.α)
    {x : Fields} (hx : x ∈ fiber (cylOfExponents e.toGlobal)) :
    ChartEstimates.SimpleDilation (cylOfExponents e.toGlobal) (fields x) := by
  obtain ⟨S,hm⟩ := centered_threshold e ho
  obtain ⟨k,hs⟩ := cyl_tp e.toGlobal ho
  obtain ⟨h,hu,hv⟩ := translate_eq (centered_system S) (fiber_system hx) k hs
  have hh := simple_translate (centered_system S).fst h (simple_centered S ho hm)
  rw [hu,hv] at hh
  exact hh

end Charts

/-! ## Continuation from the unweighted Lieb diagonal

The admissible region at fixed order is convex in the two reciprocal exponents
and the two weights. The whole segment stays in this region, even when a dual
power crosses one. The chart theorem needs a smooth extension at each point,
including the two endpoints, so we define the parameter functions on ℝ.
-/

def diagonal (e : BareExponents n) : BareExponents n :=
  liebDiagonalExponents n e.hn e.α e.hα_pos e.hα_lt

def blend (a b t : ℝ) : ℝ := (1-t)*a + t*b

lemma blend_lt {a b c d : ℝ} (hac : a < c) (hbd : b < d) (s : Segment) :
    blend a b s.1 < blend c d s.1 := by
  rcases eq_or_lt_of_le s.2.1 with h0 | hp
  · simpa [blend,← h0] using hac
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hac.le (sub_nonneg.mpr s.2.2))
    (mul_lt_mul_of_pos_left hbd hp)

lemma blend_bounds {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (s : Segment) :
    0 < blend (1/a) (1/b) s.1 ∧ blend (1/a) (1/b) s.1 < 1 := by
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  constructor
  · simpa [blend] using blend_lt (one_div_pos.mpr ha') (one_div_pos.mpr hb') s
  · simpa [blend] using blend_lt ((div_lt_one ha').mpr ha) ((div_lt_one hb').mpr hb) s

def ip (e : BareExponents n) := blend (1 / (diagonal e).p) (1/e.p)
def iq (e : BareExponents n) := blend (1 / (diagonal e).q) (1/e.q)

lemma mixed_crit (e : BareExponents n) (t : ℝ) :
    ip e t + iq e t + ((n:ℝ) - e.α + t*e.β + t*e.γ)/(n:ℝ) = 2 := by
  have hd : 1 / (diagonal e).p + 1 / (diagonal e).q +
      ((n:ℝ) - e.α + 0 + 0)/(n:ℝ) = 2 := (diagonal e).hcrit
  unfold ip iq blend
  linear_combination (1-t) * hd + t * e.hcrit

lemma blend_weight {a b w : ℝ} (ha : 0 < (n:ℝ) * (1-1/a))
    (hb : w < (n:ℝ) * (1-1/b)) (s : Segment) :
    s.1 * w < (n:ℝ) * (1 - 1 / (1 / blend (1/a) (1/b) s.1)) := by
  rw [one_div_one_div]
  convert! blend_lt ha hb s using 1 <;> unfold blend <;> ring

/-- The critical hyperbola with both weights turned on proportionally. -/
def criticalPath (e : BareExponents n) (s : Segment) : BareExponents n where
  hn := e.hn
  α := e.α
  p := 1 / ip e s.1
  q := 1 / iq e s.1
  β := s.1 * e.β
  γ := s.1 * e.γ
  hα_pos := e.hα_pos
  hα_lt := e.hα_lt
  hp := by
    have h := blend_bounds (diagonal e).hp e.hp s
    exact (one_lt_div h.1).mpr h.2
  hq := by
    have h := blend_bounds (diagonal e).hq e.hq s
    exact (one_lt_div h.1).mpr h.2
  hβ := mul_nonneg s.2.1 e.hβ
  hγ := mul_nonneg s.2.1 e.hγ
  hβγ_lt := by
    rw [← mul_add]
    exact (mul_le_of_le_one_left (add_nonneg e.hβ e.hγ) s.2.2).trans_lt e.hβγ_lt
  hβ_lt := blend_weight (diagonal e).hβ_lt e.hβ_lt s
  hγ_lt := blend_weight (diagonal e).hγ_lt e.hγ_lt s
  hcrit := by rw [one_div_one_div,one_div_one_div]; exact mixed_crit e s.1

theorem criticalPath_zero (e : BareExponents n) : criticalPath e 0 = diagonal e := by
  apply BareExponents.ext <;> simp [criticalPath,ip,iq,blend,diagonal,liebDiagonalExponents]

theorem criticalPath_one (e : BareExponents n) : criticalPath e 1 = e := by
  apply BareExponents.ext <;> simp [criticalPath,ip,iq,blend]

theorem lieb_anchor (e : BareExponents n) :
    (criticalPath e 0).p = 2 * (n:ℝ) / ((n:ℝ) + e.α) ∧
    (criticalPath e 0).q = 2 * (n:ℝ) / ((n:ℝ) + e.α) ∧
    (criticalPath e 0).β = 0 ∧ (criticalPath e 0).γ = 0 := by
  rw [criticalPath_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

def continuationCylinder (e : BareExponents n) (t : ℝ) : Cylinder where
  A := (n:ℝ) * (1 - ip e t) - t * e.β
  B := (n:ℝ) * (1 - iq e t) - t * e.γ
  P := 1 / (1 / ip e t - 1)
  Q := 1 / (1 / iq e t - 1)
  G := MovingPlanes.sphericalLag ((n:ℝ)-e.α)
    ((n:ℝ) * (1 - ip e t) - t * e.β) ((n:ℝ) * (1 - iq e t) - t * e.γ)
    (SecantSpectrum.standardPole n)

lemma model_eq (e : BareExponents n) (s : Segment) :
    cylOfExponents (criticalPath e s).toGlobal = continuationCylinder e s.1 := by
  simp only [cylOfExponents,BareExponents.toGlobal_a,BareExponents.toGlobal_b,
    BareExponents.a_eq,BareExponents.b_eq]
  simp only [criticalPath,one_div_one_div]
  rfl

lemma rates_sum (e : BareExponents n) (t : ℝ) :
    (continuationCylinder e t).A + (continuationCylinder e t).B = (n:ℝ) - e.α := by
  have hm := congrArg (fun x => x * (n:ℝ)) (mixed_crit e t)
  rw [add_mul,div_mul_cancel₀ _ e.dim_pos.ne'] at hm
  dsimp only [continuationCylinder]
  linarith

lemma dual_smooth {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 1 f t)
    (hf₀ : 0 < f t) (hg : 1 < 1 / f t) :
    ContDiffAt ℝ 1 (fun r => 1 / (1 / f r - 1)) t :=
  contDiffAt_const.div ((contDiffAt_const.div hf hf₀.ne').sub contDiffAt_const)
    (sub_pos.mpr hg).ne'

def pathFiber (e : BareExponents n) (s : Segment) : Set Fields :=
  fiber (continuationCylinder e s.1)

/-- A local implicit-function chart at every solution on the segment. -/
def branchChart (e : BareExponents n) (ho : 2 ≤ e.α)
    (s : Segment) (x : Fields) (hx : x ∈ pathFiber e s) :
    Secant.Chart (pathFiber e) s x := by
  have ha (i : Segment) : 0 < (continuationCylinder e i.1).A := by
    rw [← model_eq]
    exact (criticalPath e i).A_pos
  have hb (i : Segment) : 0 < (continuationCylinder e i.1).B := by
    rw [← model_eq]
    exact (criticalPath e i).B_pos
  have hr (i : Segment) : 0 < (continuationCylinder e i.1).P ∧
      0 < (continuationCylinder e i.1).Q ∧
      1 < (continuationCylinder e i.1).P * (continuationCylinder e i.1).Q := by
    rw [← model_eq]
    exact ⟨(criticalPath e i).P_pos,(criticalPath e i).Q_pos,(criticalPath e i).PQ_gt_one⟩
  have hs : ChartEstimates.SimpleDilation (continuationCylinder e s.1) (fields x) := by
    unfold pathFiber at hx
    rw [← model_eq] at hx ⊢
    exact fiber_simple (criticalPath e s) ho hx
  have hp : ContDiffAt ℝ 1 (ip e) s.1 := by unfold ip blend; fun_prop
  have hq : ContDiffAt ℝ 1 (iq e) s.1 := by unfold iq blend; fun_prop
  exact ChartEstimates.chart_of_simple_dilation (C := continuationCylinder e)
    (path := fun s : Segment => s.1)
    (SecantSpectrum.standardPole_unit e.hn) (sub_pos.mpr e.hα_lt)
    (sub_lt_self _ e.hα_pos) continuous_subtype_val ha hb hr (fun _ _ _ => rfl) s
    (by dsimp only [continuationCylinder]; fun_prop)
    (by dsimp only [continuationCylinder]; fun_prop)
    (dual_smooth hp (blend_bounds (diagonal e).hp e.hp s).1 (criticalPath e s).hp)
    (dual_smooth hq (blend_bounds (diagonal e).hq e.hq s).1 (criticalPath e s).hq)
    (.of_forall (rates_sum e)) (.of_forall fun _ _ _ => rfl) x hx hs

theorem path_fiber_unique (e : BareExponents n) (ho : 2 ≤ e.α) (s : Segment) :
    ∃! x : Fields, x ∈ pathFiber e s := by
  unfold pathFiber
  rw [← model_eq]
  exact fiber_unique _ ho

def branch (e : BareExponents n) (ho : 2 ≤ e.α) (s : Segment) : Fields :=
  (path_fiber_unique e ho s).exists.choose

theorem branch_mem (e : BareExponents n) (ho : 2 ≤ e.α) (s : Segment) :
    branch e ho s ∈ pathFiber e s :=
  (path_fiber_unique e ho s).exists.choose_spec

/-- The normalized branch is continuous in the product of the two uniform
norms on continuous functions vanishing at infinity. -/
theorem branch_continuous (e : BareExponents n) (ho : 2 ≤ e.α) :
    Continuous (branch e ho) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let D := branchChart e ho s _ (branch_mem e ho s)
  have hev : branch e ho =ᶠ[𝓝 s] D.branch :=
    D.solves.mono fun t ht => (path_fiber_unique e ho t).unique (branch_mem e ho t) ht
  exact D.cont.congr hev.symm

theorem graph_compact (e : BareExponents n) (ho : 2 ≤ e.α) :
    IsCompact (Secant.familyGraph (pathFiber e)) := by
  have he : Secant.familyGraph (pathFiber e) =
      (fun s => (s,branch e ho s)) '' Set.univ := by
    ext ⟨s,x⟩
    constructor
    · exact fun hx => ⟨s,mem_univ _,Prod.ext rfl
        ((path_fiber_unique e ho s).unique (branch_mem e ho s) hx)⟩
    · rintro ⟨t,_,ht⟩
      rw [← ht]
      exact branch_mem e ho t
  have : CompactSpace Segment := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [he]
  exact isCompact_univ.image (continuous_id.prodMk (branch_continuous e ho))

theorem anchor_count (e : BareExponents n) (ho : 2 ≤ e.α) :
    Nat.card (pathFiber e 0) = 1 := by
  unfold pathFiber
  rw [← model_eq,criticalPath_zero]
  obtain ⟨x,hx,h⟩ := fiber_unique (diagonal e).toGlobal ho
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun y z => ?_⟩,⟨⟨x,hx⟩⟩⟩
  exact Subtype.ext ((h _ y.2).trans (h _ z.2).symm)

/-- Counting by continuation, with the anchor at the unweighted diagonal. -/
theorem branch_count (e : BareExponents n) (ho : 2 ≤ e.α) (s : Segment) :
    Nat.card (pathFiber e s) = 1 :=
  (Secant.branch_counting (F := pathFiber e) (graph_compact e ho)
    (fun i x => branchChart e ho i x x.2) s 0).trans (anchor_count e ho)

/-- Along the exact critical segment the unique median-normalized branch
consists of optimizers. Its graph accounts for every positive finite-energy
solution after centering and scaling. -/
theorem high_order_continuation (e : BareExponents n) (ho : 2 ≤ e.α) :
    criticalPath e 0 = liebDiagonalExponents n e.hn e.α e.hα_pos e.hα_lt ∧
    criticalPath e 1 = e ∧ Continuous (branch e ho) ∧
    IsCompact (Secant.familyGraph (pathFiber e)) ∧
    ∀ s : Segment, let E := (criticalPath e s).toGlobal
      fiber (cylOfExponents E) = {branch e ho s} ∧
      E.extremal (optimizerOfFields E (branch e ho s)) ∧
      ∀ f, E.solves f → E.orbit E.a E.b (physicalPairOfFields E (branch e ho s)) f := by
  refine ⟨criticalPath_zero e,criticalPath_one e,branch_continuous e ho,graph_compact e ho,
    fun s => ?_⟩
  let E := (criticalPath e s).toGlobal
  have hm : branch e ho s ∈ fiber (cylOfExponents E) := by
    rw [model_eq]
    exact branch_mem e ho s
  have uniq {x : Fields} (hx : x ∈ fiber (cylOfExponents E)) : x = branch e ho s :=
    (fiber_unique E ho).unique hx hm
  refine ⟨Subset.antisymm (fun _ hx => uniq hx) (singleton_subset_iff.mpr hm),?_,
    fun f hf => ?_⟩
  · obtain ⟨x,hx,he⟩ := exists_extremal_fiber E
    rwa [uniq hx] at he
  · obtain ⟨x,hx,h⟩ := orbit_from_fiber hf
    rwa [uniq hx] at h

/-! ## Transport of the radial test to every solution

In the critical normalization both quadratic integrals and the centering
constraint have the same change of variables. For the potential in the
numerator the extra power of the scale is exactly the power in the
denominator. No integrability convention needs to be changed.
-/

section Transport
variable {ρ : ℝ} {o : Space n}

lemma scale_integral (hρ : 0 < ρ) (o : Space n) {f g : Space n → ℝ}
    (h : ∀ᵐ y, f y = ρ ^ (n:ℝ) * g (ρ • (y-o))) :
    (∫ y, f y) = ∫ y, g y := by
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [integral_congr_ae h,integral_const_mul,
    integral_sub_right_eq_self (fun y => g (ρ • y)) o,
    Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume g ρ,
    hd,smul_eq_mul,Real.rpow_natCast,← mul_assoc,mul_inv_cancel₀ (pow_pos hρ n).ne',one_mul]

lemma scale_weight (hρ : 0 < ρ) (k : ℝ) (h : o ≠ 0 → k = 0) (x : Space n) :
    ‖x‖ ^ (-k) = ρ ^ k * ‖ρ • (x-o)‖ ^ (-k) := by
  by_cases hx : o = 0
  · rw [hx,sub_zero,norm_smul,Real.norm_of_nonneg hρ.le,Real.mul_rpow hρ.le (norm_nonneg _),
      ← mul_assoc,← Real.rpow_add hρ,add_neg_cancel,Real.rpow_zero,one_mul]
  · simp [h hx]

lemma scale_kernel (e : BareExponents n) (hρ : 0 < ρ)
    (ho : 0 < e.β + e.γ → o = 0) (x y : Space n) :
    swKernel n e.α e.γ e.β x y =
    ρ ^ (e.a+e.b) * swKernel n e.α e.γ e.β (ρ • (x-o)) (ρ • (y-o)) := by
  have hz (h : o ≠ 0) : e.β + e.γ ≤ 0 := le_of_not_gt (fun hp => h (ho hp))
  have hb := scale_weight (o := o) hρ e.β (fun h => by linarith [hz h,e.hβ,e.hγ]) y
  have hg := scale_weight (o := o) hρ e.γ (fun h => by linarith [hz h,e.hβ,e.hγ]) x
  have hl := scale_weight (o := 0) hρ ((n:ℝ)-e.α) (fun h => (h rfl).elim) (x-y)
  rw [sub_zero] at hl
  have hs : e.a + e.b = (n:ℝ) - e.α + e.β + e.γ :=
    (Riesz.steinWeiss e.toGlobal.admissible).sum
  unfold swKernel
  rw [show -(n:ℝ)+e.α = -((n:ℝ)-e.α) by ring,← smul_sub,sub_sub_sub_cancel_right,
    hg,hl,hb,hs,Real.rpow_add hρ,Real.rpow_add hρ]
  ring

/-- Every positive solution passes the radial test, including the sublinear
endpoint at order two. Thus the Morse hypothesis is redundant in this range. -/
theorem bare_solution_morse (e : BareExponents n) (ho : 2 ≤ e.α)
    {U V : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBarePotentialSystem e U V) :
    RadialMorseTest e U V := by
  obtain ⟨S,htest⟩ := centered_test e ho
  obtain ⟨ρ,o,hρ,hw,hU,hV⟩ := (samePotentialOrbit_iff_global_orbit e S.U S.V U V).mpr
    (physical_unique e.toGlobal ho S.toSolves ((isBarePotentialSystem_iff_global_solves e U V).mp hf))
  have := S.neZero
  refine ⟨o,hw,?_,?_⟩
  · have h1 := (measurePreserving_add_right volume o).quasiMeasurePreserving.ae hU
    have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1
    filter_upwards [h1,h2] with y hy hz
    simp only [add_sub_cancel_right] at hy hz
    rw [hy,hz,smul_neg,S.physU.2.1.1 (norm_neg (ρ • y)).symm]
  intro h hh hB hc
  let g := fun r : ℝ => h (r / ρ)
  have hg : Measurable g := hh.comp (measurable_id.div_const _)
  have he (y : Space n) : g ‖ρ • (y-o)‖ = h ‖y-o‖ := by
    simp only [g,norm_smul,Real.norm_of_nonneg hρ.le,mul_div_cancel_left₀ _ hρ.ne']
  have ha : e.a * (e.P+1) = (n:ℝ) :=
    div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne'
  have hb : e.b * (e.Q+1) = (n:ℝ) :=
    div_mul_cancel₀ _ (add_pos e.Q_pos zero_lt_one).ne'
  have hz {y : Space n} (hy : y ≠ o) : ρ • (y-o) ≠ 0 :=
    smul_ne_zero hρ.ne' (sub_ne_zero.mpr hy)
  have pull (w : ℝ → ℝ) :
      (∫ y, w (h ‖y-o‖) * U y ^ (e.P+1)) = ∫ y : Space n, w (g ‖y‖) * S.U y ^ (e.P+1) := by
    apply scale_integral hρ o
    filter_upwards [hU,volume.ae_ne o] with y hy hy'
    rw [he,hy,Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (S.regU.pos _ (hz hy')).le,
      ← Real.rpow_mul hρ.le,ha]
    ring
  have ht := htest g hg (hB.imp fun _ hB r => hB (r/ρ)) ((pull id).symm.trans hc)
  have pot (z : Space n) : (∫ y, swKernel n e.α e.γ e.β z y * (U y ^ e.P * h ‖y-o‖)) =
      ρ ^ e.b * ∫ y, swKernel n e.α e.γ e.β (ρ • (z-o)) y * (S.U y ^ e.P * g ‖y‖) := by
    rw [← integral_const_mul]
    apply scale_integral hρ o
    filter_upwards [hU,volume.ae_ne o] with y hy hy'
    rw [he,hy,scale_kernel e hρ hw,Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le
      (S.regU.pos _ (hz hy')).le,← Real.rpow_mul hρ.le]
    have hex : ρ ^ (e.a+e.b) * ρ ^ (e.a*e.P) = ρ ^ (n:ℝ) * ρ ^ e.b := by
      rw [← Real.rpow_add hρ,← Real.rpow_add hρ]
      congr 1
      linarith
    linear_combination
      (swKernel n e.α e.γ e.β (ρ • (z-o)) (ρ • (y-o)) * S.U (ρ • (y-o)) ^ e.P * h ‖y-o‖) * hex
  refine le_trans (le_of_eq (congrArg (e.P*e.Q*·) (scale_integral hρ o ?_)))
    (ht.trans_eq (pull (fun r => r^2)).symm)
  filter_upwards [hV,volume.ae_ne o] with z hz' hzo
  rw [pot,hz',mul_div_mul_left _ _ (Real.rpow_pos_of_pos hρ _).ne',
    Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (S.regV.pos _ (hz hzo)).le,
    ← Real.rpow_mul hρ.le,hb]
  ring

end Transport

/-- Theorem 2(i) for every positive finite-energy solution. The strict radial
gap and the dimension of the full coupled kernel follow from the spectral
result in `MainUpgrades` once the preceding transport has supplied the test. -/
theorem bare_theorem_2_high_order_nondegeneracy (e : BareExponents n) (ho : 2 ≤ e.α)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsBarePotentialSystem e U V) :
    RadialMorseTest e U V ∧
      ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (b : ℝ) (ψ : ℝ → ℝ),
        (0 < e.β + e.γ → x₀ = 0) ∧
        (fun y => U (y + x₀)) =ᵐ[volume] U₀ ∧
        (fun y => V (y + x₀)) =ᵐ[volume] V₀ ∧
        (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
        b < 1 ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) =
          ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        (∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q *
            (∫ w : EuclideanSpace ℝ (Fin n),
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
            b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
        let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
          volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
        let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
          volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
        ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
          (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
            (∀ᵐ x : EuclideanSpace ℝ (Fin n),
              p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
            (∀ᵐ y : EuclideanSpace ℝ (Fin n),
              p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
          Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1 := by
  have hm := bare_solution_morse e ho hf
  exact ⟨hm,(MainUpgrades.bare_theorem_2_high_order_nondegeneracy e ho).2 U V hf hm⟩

/-! ## Combination with the low-order theorems -/

/-- Theorem 1 for every admissible choice of exponents and weights. -/
theorem bare_theorem_1_all_orders (e : BareExponents n) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  rcases le_total 2 e.α with ho | ho
  · exact bare_theorem_1_high_order_uniqueness e ho
  by_cases hw : 0 < e.β + e.γ
  · exact BareBridge.bare_theorem_1_weighted e ho hw
  exact BareBridge.bare_theorem_1_unweighted e ho
    ⟨by linarith [e.hβ,e.hγ],by linarith [e.hβ,e.hγ]⟩

/-- Theorem 3(i) with the full disjunction of parameter ranges. -/
theorem bare_theorem_3_classification (e : BareExponents n)
    (h : (1 ≤ e.P ∧ 1 ≤ e.Q) ∨ 2 ≤ e.α) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      (let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
       IsBarePotentialSystem e (fun x => E ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1))
         (fun y => E ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1))) ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ u₁ v₁ u₂ v₂, IsBareEulerLagrange e u₁ v₁ → IsBareEulerLagrange e u₂ v₂ →
        SameNormalizedOrbit e u₁ v₁ u₂ v₂) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  rcases lt_or_ge e.α 2 with hl | ho
  · exact BareBridge.bare_theorem_3_global_classification e (h.resolve_right hl.not_ge) hl.le
  exact bare_theorem_3_high_order_classification e ho

/-- The endpoint includes both orientations of the sublinear system. These
examples also check that neither choice of translation group is vacuous. -/
theorem bare_sublinear_endpoints :
    (∃ e : BareExponents 3, e.α = 2 ∧ IsWeighted e ∧ e.Q < 1 ∧ 1 < e.P) ∧
    (∃ e : BareExponents 5, e.α = 2 ∧ IsUnweightedSymmetric e ∧ e.P < 1 ∧ 1 < e.Q) := by
  constructor
  · refine ⟨⟨by norm_num, 2, 6/5, 3, 0, 3/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num [IsWeighted,BareExponents.P,BareExponents.Q]
  · refine ⟨⟨by norm_num, 2, 20/9, 20/19, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num [IsUnweightedSymmetric,BareExponents.P,BareExponents.Q]

end HlsLean.HighOrderGlobal

end

/-! ## Dependency checks

Print the dependencies of every named result and definition. The final check
also examines auxiliary declarations and enforces the type vocabulary of the
bare interface.
-/

set_option format.width 180

#print axioms HlsLean.HighOrderGlobal.tr
#print axioms HlsLean.HighOrderGlobal.Wave
#print axioms HlsLean.HighOrderGlobal.Wave.diff
#print axioms HlsLean.HighOrderGlobal.Wave.dc
#print axioms HlsLean.HighOrderGlobal.Wave.translate
#print axioms HlsLean.HighOrderGlobal.Wave.reverse
#print axioms HlsLean.HighOrderGlobal.lag_eq
#print axioms HlsLean.HighOrderGlobal.System
#print axioms HlsLean.HighOrderGlobal.System.swap
#print axioms HlsLean.HighOrderGlobal.tr_row
#print axioms HlsLean.HighOrderGlobal.System.translate
#print axioms HlsLean.HighOrderGlobal.reverse_row
#print axioms HlsLean.HighOrderGlobal.System.reverse
#print axioms HlsLean.HighOrderGlobal.Wave.power_deriv
#print axioms HlsLean.HighOrderGlobal.Wave.power_bound
#print axioms HlsLean.HighOrderGlobal.Wave.power_dc
#print axioms HlsLean.HighOrderGlobal.System.deriv_row
#print axioms HlsLean.HighOrderGlobal.tilted_bound
#print axioms HlsLean.HighOrderGlobal.fast_deriv
#print axioms HlsLean.HighOrderGlobal.coeff
#print axioms HlsLean.HighOrderGlobal.System.fast
#print axioms HlsLean.HighOrderGlobal.slow_input
#print axioms HlsLean.HighOrderGlobal.factor
#print axioms HlsLean.HighOrderGlobal.leading
#print axioms HlsLean.HighOrderGlobal.System.asymptotic
#print axioms HlsLean.HighOrderGlobal.Down
#print axioms HlsLean.HighOrderGlobal.Mixed
#print axioms HlsLean.HighOrderGlobal.Split
#print axioms HlsLean.HighOrderGlobal.Down.cut
#print axioms HlsLean.HighOrderGlobal.Down.power
#print axioms HlsLean.HighOrderGlobal.PositiveTP
#print axioms HlsLean.HighOrderGlobal.PositiveTP.flip
#print axioms HlsLean.HighOrderGlobal.Difference
#print axioms HlsLean.HighOrderGlobal.System.sub
#print axioms HlsLean.HighOrderGlobal.Difference.nonneg
#print axioms HlsLean.HighOrderGlobal.Difference.pos
#print axioms HlsLean.HighOrderGlobal.Difference.neg
#print axioms HlsLean.HighOrderGlobal.PositiveTP.sign
#print axioms HlsLean.HighOrderGlobal.Difference.order
#print axioms HlsLean.HighOrderGlobal.Difference.down
#print axioms HlsLean.HighOrderGlobal.System.down
#print axioms HlsLean.HighOrderGlobal.System.strict
#print axioms HlsLean.HighOrderGlobal.System.row_eq
#print axioms HlsLean.HighOrderGlobal.System.mixed
#print axioms HlsLean.HighOrderGlobal.System.mixed_row
#print axioms HlsLean.HighOrderGlobal.Difference.tails
#print axioms HlsLean.HighOrderGlobal.Difference.no_fast_contact
#print axioms HlsLean.HighOrderGlobal.System.coeff_strict
#print axioms HlsLean.HighOrderGlobal.System.coeff_ne
#print axioms HlsLean.HighOrderGlobal.System.leading_ne
#print axioms HlsLean.HighOrderGlobal.factor_pos
#print axioms HlsLean.HighOrderGlobal.System.decreasing
#print axioms HlsLean.HighOrderGlobal.inc
#print axioms HlsLean.HighOrderGlobal.PositiveTP.anti
#print axioms HlsLean.HighOrderGlobal.telescope
#print axioms HlsLean.HighOrderGlobal.PositiveTP.step
#print axioms HlsLean.HighOrderGlobal.strict_inc
#print axioms HlsLean.HighOrderGlobal.tail_mass
#print axioms HlsLean.HighOrderGlobal.tail_estimate
#print axioms HlsLean.HighOrderGlobal.Difference.steep
#print axioms HlsLean.HighOrderGlobal.Difference.transverse
#print axioms HlsLean.HighOrderGlobal.System.transverse
#print axioms HlsLean.HighOrderGlobal.end_shift
#print axioms HlsLean.HighOrderGlobal.System.far_right
#print axioms HlsLean.HighOrderGlobal.deriv_rev
#print axioms HlsLean.HighOrderGlobal.deriv_tr
#print axioms HlsLean.HighOrderGlobal.down_of_transverse
#print axioms HlsLean.HighOrderGlobal.waves_down
#print axioms HlsLean.HighOrderGlobal.System.start
#print axioms HlsLean.HighOrderGlobal.uniform_separation
#print axioms HlsLean.HighOrderGlobal.System.separated
#print axioms HlsLean.HighOrderGlobal.down_rev
#print axioms HlsLean.HighOrderGlobal.System.persist
#print axioms HlsLean.HighOrderGlobal.translate_eq
#print axioms HlsLean.HighOrderGlobal.CylSystem
#print axioms HlsLean.HighOrderGlobal.centered_wave
#print axioms HlsLean.HighOrderGlobal.centered_system
#print axioms HlsLean.HighOrderGlobal.smooth_of_slope
#print axioms HlsLean.HighOrderGlobal.fiber_system
#print axioms HlsLean.HighOrderGlobal.centered_exists
#print axioms HlsLean.HighOrderGlobal.cyl_tp
#print axioms HlsLean.HighOrderGlobal.fiber_unique
#print axioms HlsLean.HighOrderGlobal.orbit_from_fiber
#print axioms HlsLean.HighOrderGlobal.physical_unique
#print axioms HlsLean.HighOrderGlobal.extremal_unique
#print axioms HlsLean.HighOrderGlobal.bare_orbit_representatives
#print axioms HlsLean.HighOrderGlobal.bare_theorem_1_high_order_uniqueness
#print axioms HlsLean.HighOrderGlobal.bare_theorem_3_high_order_classification
#print axioms HlsLean.HighOrderGlobal.fullOp_adj_bare_ae
#print axioms HlsLean.HighOrderGlobal.integral_probU_eq
#print axioms HlsLean.HighOrderGlobal.integral_probV_eq
#print axioms HlsLean.HighOrderGlobal.radToLp_integrals_eq
#print axioms HlsLean.HighOrderGlobal.adjoint_bound
#print axioms HlsLean.HighOrderGlobal.principal_test
#print axioms HlsLean.HighOrderGlobal.centered_test
#print axioms HlsLean.HighOrderGlobal.centered_threshold
#print axioms HlsLean.HighOrderGlobal.cyl_row
#print axioms HlsLean.HighOrderGlobal.cyl_line
#print axioms HlsLean.HighOrderGlobal.simple_centered
#print axioms HlsLean.HighOrderGlobal.tr_relative
#print axioms HlsLean.HighOrderGlobal.simple_translate
#print axioms HlsLean.HighOrderGlobal.fiber_simple
#print axioms HlsLean.HighOrderGlobal.diagonal
#print axioms HlsLean.HighOrderGlobal.blend
#print axioms HlsLean.HighOrderGlobal.blend_lt
#print axioms HlsLean.HighOrderGlobal.blend_bounds
#print axioms HlsLean.HighOrderGlobal.ip
#print axioms HlsLean.HighOrderGlobal.iq
#print axioms HlsLean.HighOrderGlobal.mixed_crit
#print axioms HlsLean.HighOrderGlobal.blend_weight
#print axioms HlsLean.HighOrderGlobal.criticalPath
#print axioms HlsLean.HighOrderGlobal.criticalPath_zero
#print axioms HlsLean.HighOrderGlobal.criticalPath_one
#print axioms HlsLean.HighOrderGlobal.lieb_anchor
#print axioms HlsLean.HighOrderGlobal.continuationCylinder
#print axioms HlsLean.HighOrderGlobal.model_eq
#print axioms HlsLean.HighOrderGlobal.rates_sum
#print axioms HlsLean.HighOrderGlobal.dual_smooth
#print axioms HlsLean.HighOrderGlobal.pathFiber
#print axioms HlsLean.HighOrderGlobal.branchChart
#print axioms HlsLean.HighOrderGlobal.path_fiber_unique
#print axioms HlsLean.HighOrderGlobal.branch
#print axioms HlsLean.HighOrderGlobal.branch_mem
#print axioms HlsLean.HighOrderGlobal.branch_continuous
#print axioms HlsLean.HighOrderGlobal.graph_compact
#print axioms HlsLean.HighOrderGlobal.anchor_count
#print axioms HlsLean.HighOrderGlobal.branch_count
#print axioms HlsLean.HighOrderGlobal.high_order_continuation
#print axioms HlsLean.HighOrderGlobal.scale_integral
#print axioms HlsLean.HighOrderGlobal.scale_weight
#print axioms HlsLean.HighOrderGlobal.scale_kernel
#print axioms HlsLean.HighOrderGlobal.bare_solution_morse
#print axioms HlsLean.HighOrderGlobal.bare_theorem_2_high_order_nondegeneracy
#print axioms HlsLean.HighOrderGlobal.bare_theorem_1_all_orders
#print axioms HlsLean.HighOrderGlobal.bare_theorem_3_classification
#print axioms HlsLean.HighOrderGlobal.bare_sublinear_endpoints

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let bare : Array Name := #[
    `HlsLean.HighOrderGlobal.bare_orbit_representatives,
    `HlsLean.HighOrderGlobal.bare_theorem_1_high_order_uniqueness,
    `HlsLean.HighOrderGlobal.bare_theorem_3_high_order_classification,
    `HlsLean.HighOrderGlobal.bare_solution_morse,
    `HlsLean.HighOrderGlobal.bare_theorem_2_high_order_nondegeneracy,
    `HlsLean.HighOrderGlobal.bare_theorem_1_all_orders,
    `HlsLean.HighOrderGlobal.bare_theorem_3_classification,
    `HlsLean.HighOrderGlobal.bare_sublinear_endpoints
  ]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
  for name in bare do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Expected a local theorem {name}"
    let deps ← collectAxioms name
    unless allowed.all deps.contains do throwError "Unexpected dependencies for {name} {deps}"
    for c in decl.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Local or unknown type constant {c}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Unexpected type dependency {m} / {c} in {name}"
  logInfo m!"HighOrderGlobal checked {count} declarations and {bare.size} bare theorem types."
