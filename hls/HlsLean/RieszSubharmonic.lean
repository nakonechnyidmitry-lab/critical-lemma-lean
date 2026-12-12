import HlsLean.HardyIsometry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HlsLean.Riesz

/-! ### The critical hyperbola and both ends of the cylinder -/

section Exponents
variable {n α β γ p r P Q a b c d : ℝ}

/-- Three rates at one end of the cylinder, with the exact minimum at resonance. -/
def TailPositive (P Q c d : ℝ) : Prop :=
  let ρ := min c (Q*d)
  let τ := min d (P*c)
  0 < ρ*(P-1) + τ*(Q-1) ∧ 0 < 2*c + ρ*(P-1) ∧ 0 < 2*d + τ*(Q-1)

private theorem rate_le (hp : 0 < P) (hd : 0 < d) (hpq : 1 < P*Q) :
    min d (P*c) ≤ P * min c (Q*d) := by
  rw [mul_min_of_nonneg _ _ hp.le, ← mul_assoc]
  exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by nlinarith))

/-- Covers both slow regimes, both resonances and the fast-fast regime simultaneously. -/
theorem tail_pos (hp : 0 < P) (hq : 0 < Q) (hpq : 1 < P*Q)
    (hc : 0 < c) (hd : 0 < d) : TailPositive P Q c d := by
  let ρ := min c (Q*d)
  let τ := min d (P*c)
  have hr : 0 < ρ := lt_min hc (mul_pos hq hd)
  have ht : 0 < τ := lt_min hd (mul_pos hp hc)
  have he : τ ≤ P*ρ := rate_le hp hd hpq
  have hf : ρ ≤ Q*τ := rate_le hq hc (by rwa [mul_comm])
  refine ⟨?_, ?_, ?_⟩
  · change 0 < ρ*(P-1) + τ*(Q-1)
    by_contra! h
    have e : P*ρ = τ := by linarith
    have f : Q*τ = ρ := by linarith
    have eq : P*Q*ρ = ρ := by rw [mul_comm P, mul_assoc, e, f]
    exact (ne_of_gt (show P*Q*ρ > ρ by nlinarith)) eq
  · change 0 < 2*c + ρ*(P-1)
    linarith [show ρ ≤ c from min_le_left _ _]
  · change 0 < 2*d + τ*(Q-1)
    linarith [show τ ≤ d from min_le_left _ _]

/-- The six weighted compactness exponents of (18). -/
theorem six_tail_rates (hp : 0 < P) (hq : 0 < Q) (hpq : 1 < P*Q)
    (hc : 0 < c) (hd : 0 < d) : TailPositive P Q c d ∧ TailPositive P Q d c :=
  ⟨tail_pos hp hq hpq hc hd, tail_pos hp hq hpq hd hc⟩

/-- All variables are real. The dimension may in particular be a positive natural number. -/
structure Critical (n α β γ p r : ℝ) : Prop where
  dim : 1 ≤ n
  order : 0 < α
  subdim : α < n
  left : 0 ≤ β
  right : 0 ≤ γ
  strict : β + γ < α
  hyperbola : 1/p + 1/r + (β + γ + n - α)/n = 2
  leftWeight : β < n / (p / (p-1))
  rightWeight : γ < n / (r / (r-1))

/-- Full consequences, with explicit values for P,Q,a,b supplied by the constructor theorem. -/
structure Identities (n α β γ p r P Q a b : ℝ) : Prop where
  p_gt : 1 < p
  r_gt : 1 < r
  P_pos : 0 < P
  Q_pos : 0 < Q
  a_conj : a = n / (p / (p-1))
  b_conj : b = n / (r / (r-1))
  A_pos : 0 < a-β
  B_pos : 0 < b-γ
  sum : a+b = n-α+β+γ
  sumAB : (a-β)+(b-γ) = n-α
  aP : a*P = b+α-β-γ
  bQ : b*Q = a+α-β-γ
  AP : (a-β)*P-(b-γ) = α-(P+1)*β
  BQ : (b-γ)*Q-(a-β) = α-(Q+1)*γ
  product : P*Q-1 = ((α-β-γ)/n)*(P+1)*(Q+1)
  product_pos : 0 < P*Q-1
  below_two : min p r < 2
  tails : TailPositive P Q (a-β) (b-γ) ∧ TailPositive P Q (b-γ) (a-β)

private theorem recip_lt (hn : 0 < n) (h : 0 < n / (p / (p-1))) : 1/p < 1 := by
  have ht := (div_pos_iff_of_pos_left hn).mp h
  rcases div_pos_iff.mp ht with z | z
  · exact (div_lt_one z.1).mpr (by linarith [z.2])
  · exact (div_lt_iff_of_neg z.1).mpr (by linarith [z.1])

private theorem coord (hp : 1 < p) (n : ℝ) :
    let P := 1/(p-1)
    let a := n/(P+1)
    0 < P ∧ a = n / (p / (p-1)) ∧ a = n - n*(1/p) ∧ a*P = n*(1/p) := by
  have hm : 0 < p-1 := by linarith
  have h : 0 < p := by linarith
  dsimp only
  rw [show 1/(p-1)+1 = p/(p-1) by field_simp; ring]
  refine ⟨by positivity, rfl, ?_, ?_⟩ <;> field_simp

theorem steinWeiss (h : Critical n α β γ p r) :
    Identities n α β γ p r (1/(p-1)) (1/(r-1))
      (n/(1/(p-1)+1)) (n/(1/(r-1)+1)) := by
  have hn : 0 < n := by linarith [h.dim]
  have hs := h.hyperbola
  have hd : 0 < α-β-γ := by linarith [h.strict]
  have he : 1/p + 1/r = 1 + (α-β-γ)/n := by
    rw [eq_sub_of_add_eq hs]; field_simp; ring
  have hsum : 1 < 1/p + 1/r := by rw [he]; exact lt_add_of_pos_right _ (div_pos hd hn)
  have hl := recip_lt hn (h.left.trans_lt h.leftWeight)
  have hr := recip_lt hn (h.right.trans_lt h.rightWeight)
  have hpp : 0 < p := one_div_pos.mp (by linarith)
  have hrr : 0 < r := one_div_pos.mp (by linarith)
  have hp : 1 < p := (div_lt_one hpp).mp hl
  have hq : 1 < r := (div_lt_one hrr).mp hr
  have hmin : min p r < 2 := by
    by_contra! ht
    obtain ⟨h1,h2⟩ := le_min_iff.mp ht
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h1,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2]
  let P := 1/(p-1)
  let Q := 1/(r-1)
  let a := n/(P+1)
  let b := n/(Q+1)
  change Identities n α β γ p r P Q a b
  obtain ⟨hP, ac, av, ap⟩ := coord hp n
  obtain ⟨hQ, bc, bv, bq⟩ := coord hq n
  change 0 < P at hP
  change 0 < Q at hQ
  change a = _ at ac av
  change b = _ at bc bv
  change a * P = _ at ap
  change b * Q = _ at bq
  have ha : 0 < a-β := sub_pos.mpr (ac.symm ▸ h.leftWeight)
  have hb : 0 < b-γ := sub_pos.mpr (bc.symm ▸ h.rightWeight)
  have hs' : a+b = n-α+β+γ := by
    have hz := congrArg (n * ·) he
    rw [mul_add, mul_add, mul_div_cancel₀ _ hn.ne'] at hz
    linarith
  have ao : a*P = b+α-β-γ := by linarith
  have bo : b*Q = a+α-β-γ := by linarith
  have prod : P*Q-1 = ((α-β-γ)/n)*(P+1)*(Q+1) := by
    have h1 : a*(P+1) = n := by linarith
    have h2 : b*(Q+1) = n := by linarith
    have h3 : α-β-γ = n-a-b := by linarith
    rw [h3, div_eq_mul_inv (n-a-b), show (n-a-b)*n⁻¹*(P+1)*(Q+1) = ((n-a-b)*(P+1)*(Q+1))/n by ring, eq_div_iff hn.ne']
    linear_combination (Q+1) * h1 + (P+1) * h2
  have pos : 0 < P*Q-1 := by rw [prod]; positivity
  exact ⟨hp,hq,hP,hQ,ac,bc,ha,hb,hs',by linarith,ao,bo,by linarith,by linarith,
    prod,pos,hmin,six_tail_rates hP hQ (by linarith) ha hb⟩

/-- The unweighted conclusions, including the lower bounds needed for regularity. -/
structure HLSIdentities (n α p r P Q a b : ℝ) : Prop where
  positive : 0 < P ∧ 0 < Q
  sum : a+b = n-α
  left : a*P = b+α
  right : b*Q = a+α
  product : P*Q-1 = (α/n)*(P+1)*(Q+1)
  positive_gap : 0 < (α/n)*(P+1)*(Q+1)
  regularity : α/(n-α) < P ∧ α/(n-α) < Q
  large : n/2 ≤ α → 1 ≤ P ∧ 1 ≤ Q
  small : min p r < 2
  tails : TailPositive P Q a b ∧ TailPositive P Q b a
  left_rates : a*(P-1)+b*(Q-1) = 2*α ∧ 2*a+a*(P-1) = n ∧ 2*b+b*(Q-1) = n

theorem hls (h : Critical n α 0 0 p r) :
    HLSIdentities n α p r (1/(p-1)) (1/(r-1))
      (n/(1/(p-1)+1)) (n/(1/(r-1)+1)) := by
  suffices ∀ {P Q a b : ℝ}, Identities n α 0 0 p r P Q a b →
      HLSIdentities n α p r P Q a b from this (steinWeiss h)
  intro P Q a b e
  have ha : 0 < a := by simpa using e.A_pos
  have hb : 0 < b := by simpa using e.B_pos
  have hl := sub_pos.mpr h.subdim
  have ap : a*P = b+α := by simpa using e.aP
  have bq : b*Q = a+α := by simpa using e.bQ
  have s : a+b = n-α := by simpa using e.sum
  have hP : α/(n-α) < P := (div_lt_iff₀ hl).mpr (by nlinarith [mul_pos hb e.P_pos])
  have hQ : α/(n-α) < Q := (div_lt_iff₀ hl).mpr (by nlinarith [mul_pos ha e.Q_pos])
  refine ⟨⟨e.P_pos,e.Q_pos⟩,s,ap,bq,by simpa using e.product,?_,⟨hP,hQ⟩,?_,
    e.below_two,by simpa using e.tails,by constructor <;> [linarith; constructor <;> linarith]⟩
  · have epos := e.product_pos; rw [e.product] at epos; simpa using epos
  · intro ht
    have h1 : 1 ≤ α/(n-α) := (le_div_iff₀ hl).mpr (by linarith)
    exact ⟨h1.trans hP.le,h1.trans hQ.le⟩

end Exponents

/-! ### The spherical series below the diagonal -/

section Series
variable {n : ℕ} {α r s : ℝ}

def a_j (n : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  ((ascPochhammer ℝ j).eval (((n:ℝ)-α)/2) * (ascPochhammer ℝ j).eval (1-α/2)) /
    ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial : ℝ))

private theorem poch_pos {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < (ascPochhammer ℝ j).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private theorem poch_le {x y : ℝ} (hx : 0 ≤ x) (hle : x ≤ y) (j : ℕ) :
    0 ≤ (ascPochhammer ℝ j).eval x ∧
      (ascPochhammer ℝ j).eval x ≤ (ascPochhammer ℝ j).eval y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact ⟨mul_nonneg ih.1 (by positivity),
      mul_le_mul ih.2 (by gcongr) (by positivity) (ih.1.trans ih.2)⟩

@[simp] theorem a_zero (n : ℕ) (α : ℝ) : a_j n α 0 = 1 := by simp [a_j]

theorem a_pos (ha : 0 < α) (h : α < min 2 (n:ℝ)) (j : ℕ) : 0 < a_j n α j := by
  obtain ⟨ht,hn⟩ := lt_min_iff.mp h
  exact div_pos (mul_pos (poch_pos (by linarith) _) (poch_pos (by linarith) _))
    (mul_pos (poch_pos (by linarith) _) (by positivity))

theorem a_two (n j : ℕ) (hj : 1 ≤ j) : a_j n 2 j = 0 := by
  simp [a_j, Nat.ne_of_gt hj]

theorem a_dim (n j : ℕ) (hj : 1 ≤ j) : a_j n n j = 0 := by
  simp [a_j, Nat.ne_of_gt hj]

/-- The two numerator factors are separately majorized by the two denominator factors. -/
theorem a_mem (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (j : ℕ) : a_j n α j ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ht,hn⟩ := le_min_iff.mp h
  have f := poch_le (x := ((n:ℝ)-α)/2) (y := (n:ℝ)/2) (by linarith) (by linarith) j
  have g := poch_le (x := 1-α/2) (y := 1) (by linarith) (by linarith) j
  rw [ascPochhammer_eval_one] at g
  have hd := mul_pos (poch_pos (show 0 < (n:ℝ)/2 by linarith) j)
    (show 0 < (j.factorial:ℝ) by positivity)
  exact ⟨div_nonneg (mul_nonneg f.1 g.1) hd.le,
    (div_le_one hd).mpr (mul_le_mul f.2 g.2 g.1 (f.1.trans f.2))⟩

def term (n : ℕ) (α r s : ℝ) (j : ℕ) := a_j n α j * (r/s)^(2*j)

def omegaSer (n : ℕ) (α r s : ℝ) := s ^ (-((n:ℝ)-α)) * ∑' j, term n α r s j

theorem series_summable (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (hr : r ∈ Ioo 0 s) :
    Summable (term n α r s) := by
  have hs := hr.1.trans hr.2
  have hu := div_pos hr.1 hs
  have hv := (div_lt_one hs).mpr hr.2
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (a_mem ha h j).1 (by positivity))
    (fun j => ?_) (summable_geometric_of_lt_one (sq_nonneg (r/s)) (by nlinarith))
  rw [term, pow_mul]
  exact mul_le_of_le_one_left (by positivity) (a_mem ha h j).2

theorem series_abs (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (hr : r ∈ Ioo 0 s) :
    Summable (fun j => |s ^ (-((n:ℝ)-α)) * term n α r s j|) :=
  ((series_summable ha h hr).mul_left _).abs

theorem omega_pos (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (hr : r ∈ Ioo 0 s) :
    0 < omegaSer n α r s := by
  have hs := hr.1.trans hr.2
  have hu := div_pos hr.1 hs
  apply mul_pos (Real.rpow_pos_of_pos hs _)
  exact (series_summable ha h hr).tsum_pos
    (fun j => mul_nonneg (a_mem ha h j).1 (by positivity)) 0 (by simp [term])

private theorem term_mono (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) {x y : ℝ}
    (hx : x ∈ Ioo 0 s) (hxy : x ≤ y) (j : ℕ) : term n α x s j ≤ term n α y s j := by
  have hs := hx.1.trans hx.2
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_pos hx.1 hs).le (div_le_div_of_nonneg_right hxy hs.le) _)
    (a_mem ha h j).1

theorem omega_mono (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (s : ℝ) :
    MonotoneOn (fun r => omegaSer n α r s) (Ioo 0 s) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left ((series_summable ha h hx).tsum_le_tsum
    (term_mono ha h hx hxy) (series_summable ha h hy))
    (Real.rpow_pos_of_pos (hx.1.trans hx.2) _).le

theorem omega_strictMonoOn (ha : 0 < α) (h : α < min 2 (n:ℝ)) (s : ℝ) :
    StrictMonoOn (fun r => omegaSer n α r s) (Ioo 0 s) := by
  intro x hx y hy hxy
  have hs := hx.1.trans hx.2
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hs _)
  have hu := div_pos hx.1 hs
  have hv := (div_lt_div_iff_of_pos_right hs).mpr hxy
  have h1 : term n α x s 1 < term n α y s 1 := by
    apply mul_lt_mul_of_pos_left _ (a_pos ha h 1)
    exact pow_lt_pow_left₀ hv hu.le (by decide)
  exact (series_summable ha h.le hx).tsum_lt_tsum
    (term_mono ha h.le hx hxy.le) h1 (series_summable ha h.le hy)

private theorem omega_flat (h : ∀ j, 1 ≤ j → a_j n α j = 0) (r s : ℝ) :
    omegaSer n α r s = s ^ (-((n:ℝ)-α)) := by
  rw [omegaSer, tsum_eq_single 0]
  · simp [term]
  · intro j hj
    simp [term, h j (Nat.pos_of_ne_zero hj)]

theorem omega_two (n : ℕ) (r s : ℝ) : omegaSer n 2 r s = s ^ (-((n:ℝ)-2)) :=
  omega_flat (a_two n) r s

theorem omega_dim (n : ℕ) (r s : ℝ) : omegaSer n n r s = 1 := by
  rw [omega_flat (a_dim n)]
  simp

end Series

/-! ### The two-point sphere and the normalized kernel -/

section Kernels
variable {l r s E : ℝ} {X Y : ℝ → ℝ}

def omegaOne (l r s : ℝ) := ((s-r)^(-l) + (s+r)^(-l)) / 2

theorem omegaOne_deriv (hr : r ∈ Ioo 0 s) (l : ℝ) :
    HasDerivAt (fun u => omegaOne l u s)
      (l/2 * ((s-r)^(-l-1) - (s+r)^(-l-1))) r := by
  have hm := sub_pos.mpr hr.2
  have hp := add_pos (hr.1.trans hr.2) hr.1
  have f := ((hasDerivAt_id' r).const_sub s).rpow_const (p := -l) (Or.inl hm.ne')
  have g := ((hasDerivAt_id' r).const_add s).rpow_const (p := -l) (Or.inl hp.ne')
  convert (f.add g).div_const 2 using 1 <;> first | rfl | ring

theorem omegaOne_deriv_pos (hl : 0 < l) (hr : r ∈ Ioo 0 s) :
    0 < l/2 * ((s-r)^(-l-1) - (s+r)^(-l-1)) :=
  mul_pos (by positivity) (sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg (sub_pos.mpr hr.2) (by linarith [hr.1]) (by linarith)))

/-- In fact the derivative argument only needs a positive singularity order. -/
theorem omegaOne_strictMonoOn (hl : 0 < l) (s : ℝ) :
    StrictMonoOn (fun r => omegaOne l r s) (Ioo 0 s) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 s)
  · exact fun x hx => (omegaOne_deriv hx l).continuousAt.continuousWithinAt
  · intro x hx
    rw [(omegaOne_deriv (interior_subset hx) l).deriv]
    exact omegaOne_deriv_pos hl (interior_subset hx)

/-- Either triangle, after naming the variable radius first. No strictness is needed for Ω. -/
theorem kernel_strictMonoOn {Ω : ℝ → ℝ → ℝ} (hE : 0 < E)
    (hΩ : ∀ r ∈ Ioo 0 s, 0 < Ω r s) (hm : MonotoneOn (fun r => Ω r s) (Ioo 0 s))
    (hx : ∀ r ∈ Ioo 0 s, 0 < X r) (hd : StrictAntiOn X (Ioo 0 s)) (hy : 0 < Y s) :
    StrictMonoOn (fun r => E * Ω r s / (X r * Y s)) (Ioo 0 s) := by
  intro u hu v hv huv
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_left (mul_pos hE (hΩ u hu)) (mul_pos (hx v hv) hy)
      (mul_lt_mul_of_pos_right (hd hu hv huv) hy))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm hu hv huv.le) hE.le)
      (mul_pos (hx v hv) hy).le)

theorem normalized_strictMonoOn {n : ℕ} {α : ℝ} (ha : 0 < α) (h : α ≤ min 2 (n:ℝ))
    (hE : 0 < E) (hx : ∀ r ∈ Ioo 0 s, 0 < X r) (hd : StrictAntiOn X (Ioo 0 s)) (hy : 0 < Y s) :
    StrictMonoOn (fun r => E * omegaSer n α r s / (X r * Y s)) (Ioo 0 s) :=
  kernel_strictMonoOn (Ω := omegaSer n α) hE (fun _ hr => omega_pos ha h hr)
    (omega_mono ha h s) hx hd hy

/-- In the weighted case §4.5 supplies strict decrease of the reweighted potential X. -/
theorem weighted_strictMonoOn {n : ℕ} {α β γ : ℝ} {U V : ℝ → ℝ}
    (ha : 0 < α) (h : α ≤ min 2 (n:ℝ)) (hs : 0 < s)
    (hE : 0 < E) (hu : ∀ r ∈ Ioo 0 s, 0 < U r) (hv : 0 < V s)
    (hd : StrictAntiOn (fun r => r^β * U r) (Ioo 0 s)) :
    StrictMonoOn (fun r => E * omegaSer n α r s / (r^β * U r * (s^γ * V s))) (Ioo 0 s) :=
  normalized_strictMonoOn (Y := fun x => x^γ * V x) ha h hE
    (fun r hr => mul_pos (Real.rpow_pos_of_pos hr.1 _) (hu r hr)) hd
    (mul_pos (Real.rpow_pos_of_pos hs _) hv)

end Kernels

/-! ### Row cancellation on the two triangles -/
section Cancellation
open HlsLean.Hardy
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {K : ℝ → ℝ → ℝ} {t s : ℝ}

def Smaller (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → StrictMonoOn (fun x => K x y) (Ioo 0 y)

omit [IsFiniteMeasure ν] in
theorem cancel_row {f g : ℝ → ℝ} (hf : Marginal ν f) (hg : Marginal ν g) (s : ℝ) :
    D ν f s - D ν g s = f s - g s +
      (M ν s)⁻¹ * ∫ y in Ici s, f y - g y ∂ν := by
  rw [integral_sub hf.1.integrableOn hg.1.integrableOn]
  have e (u : ℝ → ℝ) (hu : Marginal ν u) :
      (∫ y in Ici s, u y ∂ν) = 1 - ∫ y in Iio s, u y ∂ν := by
    rw [← compl_Iio, setIntegral_compl measurableSet_Iio hu.1, hu.2]
  rw [e f hf, e g hg]
  simp only [D, H]
  ring

theorem smaller_integral (hl : Law μ ν K) (ht : Marginal ν (K t))
    (hs : Marginal μ (Function.swap K s)) (hp : 0 < M μ t) :
    L μ ν K t s = (M μ t)⁻¹ * ∫ x in Iio t, (K t s - K x s +
      (M ν s)⁻¹ * ∫ y in Ici s, K t y - K x y ∂ν) ∂μ := by
  have hi : Integrable (fun x => D ν (K x) s) μ := hs.1.sub (hl.avg_int s)
  have e : (fun x => D ν (K t) s - D ν (K x) s) =ᵐ[μ]
      (fun x => K t s - K x s + (M ν s)⁻¹ * ∫ y in Ici s, K t y - K x y ∂ν) :=
    hl.row.mono (fun _ hx => cancel_row ht hx _)
  rw [← integral_congr_ae (ae_restrict_of_ae e),
    integral_sub (integrable_const _) hi.integrableOn, mul_sub, setIntegral_const,
    smul_eq_mul, show μ.real (Iio t) = M μ t from rfl, inv_mul_cancel_left₀ hp.ne']
  rfl

theorem smaller_positive (hl : Law μ ν K) (hm : Smaller K)
    (hx : ∀ᵐ x ∂μ, 0 < x) (ht : Marginal ν (K t)) (hs : Marginal μ (Function.swap K s))
    (hp : 0 < M μ t) (ht0 : 0 < t) (hts : t < s) : 0 < L μ ν K t s := by
  have hi : Integrable (fun x => D ν (K x) s) μ := hs.1.sub (hl.avg_int s)
  change 0 < D ν (K t) s - H μ (fun x => D ν (K x) s) t
  rw [sub_pos, ← H_const hp (D ν (K t) s)]
  have e : ∀ᵐ x ∂μ.restrict (Iio t), D ν (K x) s < D ν (K t) s := by
    filter_upwards [ae_restrict_of_ae hl.row, ae_restrict_of_ae hx,
      ae_restrict_mem measurableSet_Iio] with x hrow hx0 hxt
    rw [← sub_pos, cancel_row ht hrow]
    have d (y) (hy : s ≤ y) : K x y < K t y :=
      hm y ((ht0.trans hts).trans_le hy) ⟨hx0, lt_trans hxt (hts.trans_le hy)⟩
        ⟨ht0, hts.trans_le hy⟩ hxt
    apply add_pos_of_pos_of_nonneg (sub_pos.mpr (d s le_rfl))
    apply mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ici).mono fun y hy =>
      (sub_pos.mpr (d y hy)).le)
  exact avg_strict hp le_rfl hi (integrable_const _) (e.mono fun _ hh => hh.le) e

theorem L_pos [NullSingletonClass μ] [NullSingletonClass ν] (hl : Law μ ν K)
    (hm : Smaller K) (hn : Smaller (Function.swap K))
    (hx : ∀ᵐ x ∂μ, 0 < x) (hy : ∀ᵐ y ∂ν, 0 < y) :
    ∀ᵐ t ∂μ, ∀ᵐ s ∂ν, 0 < L μ ν K t s := by
  filter_upwards [hl.row, hx, positive_ae (μ := μ)] with t ht ht0 hp
  have hnq : ∀ᵐ s ∂ν, s ≠ t := by simp [ae_iff]
  filter_upwards [hl.col, hy, positive_ae (μ := ν), hnq] with s hs hs0 hq hst
  rcases lt_or_gt_of_ne hst with h | h
  · rw [L_flip hl ht hs]
    exact smaller_positive hl.flip hn hy hs ht hq hs0 h
  · exact smaller_positive hl hm hx ht hs hp ht0 h

end Cancellation

/-! ### Compactness and the strict top singular gap -/
open scoped InnerProduct
section Hilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {T : E →L[ℝ] F}

theorem adjoint_bound (T : E →L[ℝ] F) {u : F} (hu : ‖u‖ = 1) : ‖(T†) u‖ ≤ ‖T‖ := by
  simpa [hu] using (T†).le_opNorm u

/-- Maximizing the norm on the compact closure of the image ball gives
an actual maximizing vector for the adjoint, without a weak limit. -/
theorem compact_max (hc : IsCompactOperator T) (ht : 0 < ‖T‖) :
    ∃ v : F, ‖v‖ = 1 ∧ ‖(T†) v‖ = ‖T‖ := by
  let B := Metric.closedBall (0 : E) 1
  have c : IsCompact (closure (T '' B)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := T.toLinearMap) hc _
  have ne : (closure (T '' B)).Nonempty :=
    ⟨T 0, subset_closure (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one))⟩
  obtain ⟨y, hy, hmax⟩ := c.exists_isMaxOn ne continuous_norm.continuousOn
  have hle : ‖T‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro x hx
    exact hmax (subset_closure (mem_image_of_mem T
      (show x ∈ B by simp [B, Metric.mem_closedBall, hx])))
  have hpy := ht.trans_le hle
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpy.le),
      inv_mul_cancel₀ hpy.ne']
  refine ⟨v, hv, le_antisymm (adjoint_bound T hv) (hle.trans ?_)⟩
  have e : ⟪v,y⟫ = ‖y‖ := by
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ hpy.ne']
  rw [← e]
  suffices closure (T '' B) ⊆ {z | ⟪v,z⟫ ≤ ‖(T†) v‖} from this hy
  apply closure_minimal _ (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  rintro _ ⟨x, hx, rfl⟩
  change ⟪v, T x⟫ ≤ _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simpa [B, Metric.mem_closedBall] using hx))

/-- The maximizing pair satisfies the two singular equations, hence the
squared norm is an eigenvalue of the left Gram operator. -/
theorem singular_pair (ht : 0 < ‖T‖) {u : F} (hu : ‖u‖ = 1) (he : ‖(T†) u‖ = ‖T‖) :
    ∃ w : E, ‖w‖ = 1 ∧ T w = ‖T‖ • u ∧ (T†) u = ‖T‖ • w := by
  let w := ‖T‖⁻¹ • (T†) u
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, he, ht.ne']
  have hw' : (T†) u = ‖T‖ • w := (smul_inv_smul₀ ht.ne' _).symm
  have hn : ‖T w‖ ≤ ‖T‖ := by simpa [hw] using T.le_opNorm w
  have hi : ⟪T w, u⟫ = ‖T‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hw', real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw]
    ring
  refine ⟨w, hw, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)), hw'⟩
  rw [norm_sub_sq_real, real_inner_smul_right, hi, norm_smul,
    Real.norm_of_nonneg ht.le, hu, mul_one]
  nlinarith [sq_nonneg ‖T w - ‖T‖ • u‖, (real_inner_le_norm (T w) u).trans_eq
    (show ‖T w‖ * ‖u‖ = ‖T w‖ by rw [hu, mul_one])]

theorem gram_top (ht : 0 < ‖T‖) {u : F} (hu : ‖u‖ = 1) (he : ‖(T†) u‖ = ‖T‖) :
    T ((T†) u) = ‖T‖^2 • u := by
  obtain ⟨w, _, h, e⟩ := singular_pair ht hu he
  rw [e, map_smul, h, smul_smul, sq]

end Hilbert

abbrev L2 (μ : Measure ℝ) := MeasureTheory.Lp ℝ 2 μ

section PositiveKernel
variable {μ ν : Measure ℝ} {T : L2 ν →L[ℝ] L2 μ} {K : ℝ → ℝ → ℝ}

def Represents (T : L2 ν →L[ℝ] L2 μ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : L2 ν, ∀ᵐ x ∂μ, Integrable (fun y => K x y * w y) ν ∧
    T w x = ∫ y, K x y * w y ∂ν

theorem sq_norm (u : L2 μ) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply, sq]

private theorem strict_integral {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) (hne : ¬ f =ᵐ[μ] g) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  refine (integral_mono_ae hf hg h).lt_of_ne fun e => ?_
  have hi : Integrable (fun x => g x - f x) μ := hg.sub hf
  have hn : 0 ≤ᵐ[μ] (fun x => g x - f x) := h.mono fun _ hh => sub_nonneg.mpr hh
  apply hne
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (by rw [integral_sub hg hf, e, sub_self])
  exact hz.mono fun _ he => (sub_eq_zero.mp he).symm

private theorem positive_row {k : ℝ → ℝ} (hp : ∀ᵐ y ∂ν, 0 < k y) {w : L2 ν}
    (hw : ‖w‖ = 1) (hs : ∀ᵐ y ∂ν, 0 ≤ w y) (hi : Integrable (fun y => k y * w y) ν) :
    0 < ∫ y, k y * w y ∂ν := by
  have hn : 0 ≤ᵐ[ν] (fun y => k y * w y) :=
    (hp.and hs).mono fun _ h => mul_nonneg h.1.le h.2
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have ew : w = 0 := by
    apply Lp.ext
    filter_upwards [hp, hz, Lp.coeFn_zero ℝ 2 ν] with y hy h e
    exact ((mul_eq_zero.mp h).resolve_left hy.ne').trans e.symm
  simp [ew] at hw

private theorem strict_majorant (hk : Represents T K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) (w : L2 ν)
    (hn : ¬ ∀ᵐ y ∂ν, 0 ≤ w y) : ∀ᵐ x ∂μ, T w x < T |w| x := by
  filter_upwards [hk w, hk |w|, hp] with x hw ha hpx
  rw [hw.2, ha.2]
  apply strict_integral hw.1 ha.1
  · filter_upwards [Lp.coeFn_abs w, hpx] with y hy hxy
    rw [hy]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hxy.le
  · intro e
    apply hn
    filter_upwards [Lp.coeFn_abs w, hpx, e] with y hy hxy hey
    change K x y * w y = K x y * (|w| : L2 ν) y at hey
    rw [hy] at hey
    exact (mul_left_cancel₀ hxy.ne' hey).symm ▸ abs_nonneg (w y)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem norm_positive (hk : Represents T K) (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) :
    0 < ‖T‖ := by
  let w : L2 ν := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).toLp _
  have hw : ∀ᵐ y ∂ν, w y = 1 := (memLp_const _).coeFn_toLp
  apply norm_pos_iff.mpr
  intro e
  have h0 : T w = 0 := by rw [e]; rfl
  have hz : ∀ᵐ x ∂μ, T w x = 0 := by rw [h0]; exact Lp.coeFn_zero _ _ _
  obtain ⟨x, ⟨hi, he⟩, hx, h⟩ := ((hk w).and (hp.and hz)).exists
  have : 0 < T w x := by
    rw [he]
    have hpos : ∀ᵐ y ∂ν, 0 < K x y * w y :=
      (hx.and hw).mono fun _ hh => mul_pos hh.1 (by rw [hh.2]; exact one_pos)
    have hn : 0 ≤ᵐ[ν] (fun y => K x y * w y) := hpos.mono fun _ hh => hh.le
    apply (integral_nonneg_of_ae hn).lt_of_ne
    intro hh
    obtain ⟨y, hy, hy'⟩ := (hpos.and
      ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp hh.symm)).exists
    exact hy.ne' hy'
  exact this.ne' h

omit [IsProbabilityMeasure ν] in
/-- A sign-changing input cannot attain the operator norm. -/
theorem maximizer_sign (hk : Represents T K) (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y)
    {w : L2 ν} (hw : ‖w‖ = 1) (he : ‖T w‖ = ‖T‖) :
    (∀ᵐ y ∂ν, 0 ≤ w y) ∨ (∀ᵐ y ∂ν, 0 ≤ (-w) y) := by
  by_contra hh
  have h := not_or.mp hh
  have a := strict_majorant hk hp w h.1
  have b := strict_majorant hk hp (-w) h.2
  rw [map_neg, abs_neg] at b
  have d : ∀ᵐ x ∂μ, T w x ^ 2 < T |w| x ^ 2 := by
    filter_upwards [a, b, Lp.coeFn_neg (T w)] with x ha hb e
    change (-T w) x = -(T w x) at e
    rw [e] at hb
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have hlt : ‖T w‖ ^ 2 < ‖T |w|‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    apply strict_integral (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq
      (d.mono fun _ h => h.le)
    intro e
    obtain ⟨x, hx, hx'⟩ := (d.and e).exists
    exact hx.ne hx'
  have hn := T.le_opNorm |w|
  rw [norm_abs_eq_norm, hw, mul_one, ← he] at hn
  exact hlt.not_ge (pow_le_pow_left₀ (norm_nonneg _) hn 2)

theorem left_sign (hk : Represents T K) (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y)
    {u : L2 μ} (hu : ‖u‖ = 1) (he : ‖(T†) u‖ = ‖T‖) :
    (∀ᵐ x ∂μ, 0 < u x) ∨ (∀ᵐ x ∂μ, 0 < (-u) x) := by
  have ht := norm_positive hk hp
  obtain ⟨w, hw, e, _⟩ := singular_pair ht hu he
  have lift (z : L2 ν) (v : L2 μ) (hz : ‖z‖ = 1)
      (e : T z = ‖T‖ • v) (hn : ∀ᵐ y ∂ν, 0 ≤ z y) : ∀ᵐ x ∂μ, 0 < v x := by
    filter_upwards [hk z, hp, Lp.coeFn_smul ‖T‖ v] with x hx hpx hs
    have h := positive_row hpx hz hn hx.1
    rw [← hx.2, e, hs] at h
    exact pos_of_mul_pos_right h ht.le
  have he' : ‖T w‖ = ‖T‖ := by simp [e, norm_smul, hu]
  rcases maximizer_sign hk hp hw he' with a | b
  · exact Or.inl (lift w u hw e a)
  · exact Or.inr (lift (-w) (-u) (by simpa) (by rw [map_neg, e, smul_neg]) b)

private theorem positive_inner {u v : L2 μ} (hu : ∀ᵐ x ∂μ, 0 < u x)
    (hv : ∀ᵐ x ∂μ, 0 < v x) : 0 < ⟪u,v⟫ := by
  rw [MeasureTheory.L2.inner_def]
  have h : ∀ᵐ x ∂μ, 0 < ⟪u x, v x⟫ := by
    filter_upwards [hu, hv] with x hx hy
    rw [Real.inner_apply]
    exact mul_pos hx hy
  have hn : 0 ≤ᵐ[μ] (fun x => ⟪u x, v x⟫) := h.mono fun _ hh => hh.le
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro he
  obtain ⟨x, hx, he'⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn
    (MeasureTheory.L2.integrable_inner u v)).mp he.symm)).exists
  exact hx.ne' he'

/-- Two-sided Perron–Frobenius argument for the conjugated operator. No
square-integrability of the kernel, symmetry, or finite-rank model is used. -/
theorem radial_simplicity (hc : IsCompactOperator T) (hk : Represents T K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) :
    0 < ‖T‖ ∧ ∃ v : L2 μ, ‖v‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v x) ∧ ‖(T†) v‖ = ‖T‖ ∧
      ∀ u : L2 μ, ‖u‖ = 1 → ⟪u,v⟫ = 0 → ‖(T†) u‖ < ‖T‖ := by
  have ht := norm_positive hk hp
  obtain ⟨u, hu, he⟩ := compact_max hc ht
  have ex : ∃ v : L2 μ, ‖v‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v x) ∧ ‖(T†) v‖ = ‖T‖ := by
    rcases left_sign hk hp hu he with a | b
    · exact ⟨u, hu, a, he⟩
    · exact ⟨-u, by simpa, b, by simpa⟩
  obtain ⟨v, hv, hvp, hev⟩ := ex
  refine ⟨ht, v, hv, hvp, hev, ?_⟩
  intro z hz hzv
  apply (adjoint_bound T hz).lt_of_ne
  intro e
  rcases left_sign hk hp hz e with a | b
  · exact (positive_inner a hvp).ne' hzv
  · exact (positive_inner b hvp).ne' (by rw [inner_neg_left, hzv, neg_zero])

theorem radial_gap (hc : IsCompactOperator T) (hk : Represents T K)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) :
    ∃ v : L2 μ, ‖v‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v x) ∧ T ((T†) v) = ‖T‖ ^ 2 • v ∧
      ∀ u : L2 μ, ‖u‖ = 1 → ⟪u,v⟫ = 0 → ‖(T†) u‖ ^ 2 < ‖T‖ ^ 2 := by
  obtain ⟨ht, v, hv, hvp, he, hgap⟩ := radial_simplicity hc hk hp
  exact ⟨v, hv, hvp, gram_top ht hv he, fun u hu h =>
    pow_lt_pow_left₀ (hgap u hu h) (norm_nonneg _) (by decide)⟩
end PositiveKernel
section Conjugation
open Hardy
open scoped InnerProduct
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NullSingletonClass μ] [NullSingletonClass ν]

private theorem D_mem (f : L2 μ) : MemLp (D μ f) 2 μ :=
  (Lp.memLp f).sub (H_mem (Lp.memLp f))

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
theorem D_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) : D μ f =ᵐ[μ] D μ g := by
  filter_upwards [h] with x hx
  rw [D, D, hx, H, H, integral_congr_ae (ae_restrict_of_ae h)]

def Dlin (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    L2 μ →ₗ[ℝ] L2 μ where
  toFun f := (D_mem f).toLp _
  map_add' f g := by
    apply Lp.ext
    apply (D_mem (f+g)).coeFn_toLp.trans
    apply (D_congr (Lp.coeFn_add f g)).trans
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(D_mem f).coeFn_toLp, (D_mem g).coeFn_toLp] with x hx hy
    simp only [Pi.add_apply, hx, hy, D, H, integral_add
      ((Lp.memLp f).integrable (by norm_num)).integrableOn
      ((Lp.memLp g).integrable (by norm_num)).integrableOn]
    ring
  map_smul' c f := by
    apply Lp.ext
    apply (D_mem (c • f)).coeFn_toLp.trans
    apply (D_congr (Lp.coeFn_smul c f)).trans
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [(D_mem f).coeFn_toLp] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul, D, H, integral_const_mul]
    ring

theorem D_energy (f : L2 μ) :
    ‖Dlin μ f‖ ^ 2 = ‖f‖ ^ 2 - (∫ x, f x ∂μ)^2 := by
  let c := ∫ x, f x ∂μ
  have fi := (Lp.memLp f).integrable (by norm_num)
  have hf : MemLp (fun x => f x - c) 2 μ := (Lp.memLp f).sub (memLp_const c)
  have hz : (∫ x, f x - c ∂μ) = 0 := by simp [integral_sub fi (integrable_const _), c]
  have he : (Dlin μ f : ℝ → ℝ) =ᵐ[μ] D μ (fun x => f x - c) := by
    apply (D_mem f).coeFn_toLp.trans
    filter_upwards [positive_ae (μ := μ)] with x hx
    have h : H μ (fun x => f x - c) x = H μ f x - H μ (fun _ => c) x := by
      simp only [H, integral_sub fi.integrableOn (integrable_const _), mul_sub]
    rw [D, D, h, H_const hx]
    ring
  rw [sq_norm, sq_norm, integral_congr_ae (show (fun x => Dlin μ f x ^ 2) =ᵐ[μ] (fun x => D μ (fun t => f t - c) x ^ 2) from he.mono fun _ h => congrArg (· ^ 2) h), (isometry hf hz).2]
  have h2 : Integrable (fun x => f x ^ 2 - 2 * f x * c) μ :=
    (Lp.memLp f).integrable_sq.sub ((fi.const_mul 2).mul_const c)
  simp_rw [sub_sq]
  rw [integral_add h2 (integrable_const _), integral_sub (Lp.memLp f).integrable_sq
    ((fi.const_mul 2).mul_const c), integral_mul_const, integral_const_mul]
  simp [c]
  ring

def Dop (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    L2 μ →L[ℝ] L2 μ :=
  (Dlin μ).mkContinuous 1 (by
    intro f
    rw [one_mul]
    nlinarith [D_energy f, sq_nonneg (∫ x, f x ∂μ), norm_nonneg f])

theorem Dop_apply (f : L2 μ) : Dop μ f =ᵐ[μ] D μ f := (D_mem f).coeFn_toLp

theorem Dop_adjoint (g : L2 μ) : ((Dop μ)†) g =ᵐ[μ] Dstar μ g := by
  let w := (coisometry (Lp.memLp g)).1.toLp (Dstar μ g)
  have hw : w =ᵐ[μ] Dstar μ g := MemLp.coeFn_toLp _
  suffices ((Dop μ)†) g = w by rw [this]; exact hw
  apply ext_inner_left ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]
  refine Eq.trans ?_ ((Hardy.adjoint (Lp.memLp f) (Lp.memLp g)).symm.trans ?_)
  · exact integral_congr_ae ((Dop_apply f).mul (EventuallyEq.rfl))
  · exact integral_congr_ae (EventuallyEq.rfl.mul hw.symm)

theorem Dop_coisometry (g : L2 μ) : Dop μ (((Dop μ)†) g) = g := by
  apply Lp.ext
  exact (Dop_apply _).trans ((D_congr (Dop_adjoint _)).trans (D_Dstar (Lp.memLp _)))

def conjugate (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (C : L2 ν →L[ℝ] L2 μ) :=
  (Dop μ) ∘L C ∘L (Dop ν)†

variable {C : L2 ν →L[ℝ] L2 μ} {K : ℝ → ℝ → ℝ}

theorem compact_conjugate (hc : IsCompactOperator C) :
    IsCompactOperator (conjugate μ ν C) :=
  (hc.comp_clm ((Dop ν)†)).clm_comp (Dop μ)

/-- Reverse the triangle using the tail integral as a majorant. In
particular f may be a single L¹ row, with no L² row hypothesis. -/
private theorem row_duality {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : MemLp g 2 ν)
    (hi : Integrable (fun x => ‖f x‖ * Hstar ν (fun y => ‖g y‖) x) ν) :
    Integrable (fun y => H ν f y * g y) ν ∧
      (∫ y, H ν f y * g y ∂ν) = ∫ x, f x * Hstar ν g x ∂ν := by
  let w := fun y => (M ν y)⁻¹ * g y
  let k := fun x y : ℝ => if x < y then f x * w y else 0
  have hw : AEStronglyMeasurable w ν :=
    (M_mono ν).measurable.inv.aestronglyMeasurable.mul hg.1
  have hk : Integrable (Function.uncurry k) (ν.prod ν) := by
    apply (integrable_prod_iff _).mpr
    · constructor
      · filter_upwards [positive_ae (μ := ν)] with x hx
        have wi : IntegrableOn w (Ioi x) ν :=
          (inv_int (hg.integrable (by norm_num)).integrableOn hx).mono_set Ioi_subset_Ici_self
        exact IntegrableOn.integrable_indicator (Integrable.const_mul wi (f x)) measurableSet_Ioi
      · refine hi.congr (ae_of_all _ fun x => ?_)
        change _ = ∫ y, ‖k x y‖ ∂ν
        have e (y : ℝ) : ‖k x y‖ = (Ioi x).indicator
            (fun t => ‖f x‖ * ((M ν t)⁻¹ * ‖g t‖)) y := by
          by_cases hxy : x < y <;> simp [k, w, Set.indicator, hxy, norm_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ M ν y from measureReal_nonneg))]
        simp_rw [e]
        rw [integral_indicator measurableSet_Ioi, integral_const_mul, Hstar, tail,
          setIntegral_congr_set Ioi_ae_eq_Ici]
    · exact (hf.aestronglyMeasurable.comp_fst.mul hw.comp_snd).indicator
        (measurableSet_lt measurable_fst measurable_snd)
  have e (x : ℝ) : (∫ y, k x y ∂ν) = f x * Hstar ν g x := by
    rw [show k x = (Ioi x).indicator (fun y => f x * w y) by rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul, Hstar, tail,
      setIntegral_congr_set Ioi_ae_eq_Ici]
  have e' (y : ℝ) : (∫ x, k x y ∂ν) = H ν f y * g y := by
    rw [show (fun x => k x y) = (Iio y).indicator (fun x => f x * w y) by rfl,
      integral_indicator measurableSet_Iio, integral_mul_const, H]
    unfold w
    ring
  constructor
  · simpa only [Function.uncurry_apply_pair, e'] using hk.integral_prod_right
  · simpa only [e, e'] using (integral_integral_swap (f := k) hk).symm

omit [NullSingletonClass μ] [NullSingletonClass ν] in
private theorem kernel_product (hl : Law μ ν K) (hm : Measurable (Function.uncurry K)) (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y)
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    Integrable (fun z : ℝ × ℝ => K z.1 z.2 * g z.2) (μ.prod ν) := by
  have hpos : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 ≤ K x y :=
    (Measure.ae_ae_comm (p := fun x y => 0 ≤ K x y) (measurableSet_le measurable_const hm)).mp hp
  apply (integrable_prod_iff' (hl.joint.1.mul hg.1.comp_snd)).mpr
  constructor
  · filter_upwards [hl.col] with y hy
    exact hy.1.mul_const (g y)
  · refine hg.norm.congr ?_
    filter_upwards [hl.col, hpos] with y hy hpy
    change ‖g y‖ = ∫ x, ‖K x y * g y‖ ∂μ
    simp_rw [norm_mul]
    rw [integral_mul_const, integral_congr_ae (show (fun x => ‖K x y‖) =ᵐ[μ]
      Function.swap K y from hpy.mono fun x hx => Real.norm_of_nonneg hx), hy.2, one_mul]

omit [NullSingletonClass μ] in
private theorem avg_product (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) {g : ℝ → ℝ} (hg : MemLp g 2 ν) :
    Integrable (fun z : ℝ × ℝ => H ν (K z.1) z.2 * g z.2) (μ.prod ν) ∧
      ∀ᵐ x ∂μ, (∫ y, H ν (K x) y * g y ∂ν) = ∫ y, K x y * Hstar ν g y ∂ν := by
  have hmaj := kernel_product hl hm hp (Hstar_mass hg.norm).1
  have hmg : ∀ᵐ x ∂μ, Integrable
      (fun y => ‖K x y‖ * Hstar ν (fun y => ‖g y‖) y) ν := by
    filter_upwards [hmaj.prod_right_ae, hp] with x hx hpx
    exact hx.congr (hpx.mono fun y h => by simp [Real.norm_of_nonneg h])
  have hr := (hl.row.and hmg).mono fun _ h => row_duality h.1.1 hg h.2
  refine ⟨?_, hr.mono fun _ h => h.2⟩
  have hmeas : Measurable (fun z : ℝ × ℝ => H ν (K z.1) z.2) := by
    let b := fun p : (ℝ × ℝ) × ℝ =>
      if p.2 < p.1.2 then K p.1.1 p.2 else 0
    have hm' : Measurable b := Measurable.ite
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
    have h1 := (hm'.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    have e (z : ℝ × ℝ) : (∫ y, b (z,y) ∂ν) = ∫ y in Iio z.2, K z.1 y ∂ν :=
      integral_indicator (s := Iio z.2) (f := K z.1) measurableSet_Iio
    simp_rw [e] at h1
    exact ((M_mono ν).measurable.comp measurable_snd).inv.mul h1
  apply (integrable_prod_iff (hmeas.aestronglyMeasurable.mul hg.1.comp_snd)).mpr
  refine ⟨hr.mono fun _ h => h.1, hmaj.integral_prod_left.congr ?_⟩
  filter_upwards [hmg, hp, hl.row] with x hi hx hrow
  have h' := (row_duality hrow.1 hg.norm (by simpa using hi)).2
  refine h'.symm.trans (integral_congr_ae ?_)
  filter_upwards with y
  have e : 0 ≤ H ν (K x) y := mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg_of_ae (ae_restrict_of_ae hx))
  change H ν (K x) y * ‖g y‖ = ‖H ν (K x) y * g y‖
  rw [norm_mul, Real.norm_of_nonneg e]

omit [NullSingletonClass μ] [NullSingletonClass ν] in
private theorem commute_outer {F : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry F) (μ.prod ν)) :
    ∀ᵐ t ∂μ, Integrable (fun y => D μ (fun x => F x y) t) ν ∧
      D μ (fun x => ∫ y, F x y ∂ν) t = ∫ y, D μ (fun x => F x y) t ∂ν := by
  filter_upwards [hf.prod_right_ae] with t ht
  have hi := hf.mono_measure (Measure.prod_mono
    (Measure.restrict_le_self (s := Iio t) (μ := μ)) (le_refl ν))
  have hm : Integrable (fun y => H μ (fun x => F x y) t) ν :=
    hi.integral_prod_right.const_mul _
  have hr : Integrable (F t) ν := ht
  refine ⟨hr.sub hm, ?_⟩
  change (∫ y, F t y ∂ν) - _ = ∫ y, F t y - H μ (fun x => F x y) t ∂ν
  rw [integral_sub hr hm]
  simp only [H, integral_const_mul, integral_integral_swap (f := F) hi]

/-- Identification on all of L² by absolute Fubini, using only L¹
rows and bistochasticity. This includes singular non-Hilbert–Schmidt kernels. -/
theorem represents_conjugate (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) (hc : Represents C K) :
    Represents (conjugate μ ν C) (L μ ν K) := by
  intro g
  have h1 := kernel_product hl hm hp ((Lp.memLp g).integrable (by norm_num))
  obtain ⟨h2, e⟩ := avg_product hl hm hp (Lp.memLp g)
  let F := fun x y => D ν (K x) y * g y
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    simp only [F, D, sub_mul]
    exact h1.sub h2
  have he : (C (((Dop ν)†) g) : ℝ → ℝ) =ᵐ[μ] fun x => ∫ y, F x y ∂ν := by
    filter_upwards [hc (((Dop ν)†) g), h1.prod_right_ae, h2.prod_right_ae,
      (kernel_product hl hm hp (Hstar_mass (Lp.memLp g)).1).prod_right_ae, e]
      with x hx hx1 hx2 hx3 ex
    rw [hx.2]
    have ei : (∫ y, K x y * (((Dop ν)†) g) y ∂ν) = ∫ y, K x y * Dstar ν g y ∂ν :=
      integral_congr_ae ((Dop_adjoint g).mono fun _ hh => by dsimp only; rw [hh])
    rw [ei]
    simp only [F, D, Dstar, sub_mul, mul_sub]
    rw [integral_sub (f := fun y => K x y * g y) (g := fun y => K x y * Hstar ν g y) hx1 hx3,
      integral_sub (f := fun y => K x y * g y) (g := fun y => H ν (K x) y * g y) hx1 hx2, ex]
  have hv := (Dop_apply _).trans (D_congr he)
  filter_upwards [hv, commute_outer hi] with t ht hrow
  have eq (y) : D μ (fun x => F x y) t = L μ ν K t y * g y := by
    change D ν (K t) y * g y - H μ (fun x => D ν (K x) y * g y) t = _
    rw [H_mul, ← sub_mul]
    rfl
  simp_rw [eq] at hrow
  exact ⟨hrow.1, ht.trans hrow.2⟩

theorem conjugate_gap (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) (hc : Represents C K) (hC : IsCompactOperator C)
    (hL : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < L μ ν K x y) :
    let T := conjugate μ ν C
    ∃ v : L2 μ, ‖v‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v x) ∧ T ((T†) v) = ‖T‖ ^ 2 • v ∧
      ∀ u : L2 μ, ‖u‖ = 1 → ⟪u,v⟫ = 0 → ‖(T†) u‖ ^ 2 < ‖T‖ ^ 2 :=
  radial_gap (compact_conjugate hC) (represents_conjugate hl hm hp hc) hL
end Conjugation
section CenteredGap
open Hardy
open scoped InnerProduct
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {C : L2 ν →L[ℝ] L2 μ} {K : ℝ → ℝ → ℝ}

def Centered (f : L2 μ) : Prop := (∫ x, f x ∂μ) = 0
def unitFn (μ : Measure ℝ) [IsProbabilityMeasure μ] : L2 μ :=
  (memLp_const (1 : ℝ)).toLp _

theorem unit_ae : ∀ᵐ x ∂μ, unitFn μ x = 1 := (memLp_const _).coeFn_toLp

theorem unit_inner (f : L2 μ) : ⟪f, unitFn μ⟫ = ∫ x, f x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [unit_ae (μ := μ)] with x hx
  rw [Real.inner_apply, hx, mul_one]

theorem row_unit (hl : Law μ ν K) (hc : Represents C K) : C (unitFn ν) = unitFn μ := by
  apply Lp.ext
  filter_upwards [unit_ae (μ := μ), hc (unitFn ν), hl.row] with x hx he hr
  rw [he.2, hx, ← hr.2]
  apply integral_congr_ae
  filter_upwards [unit_ae (μ := ν)] with y hy
  rw [hy, mul_one]

theorem col_unit (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ K x y) (hc : Represents C K) :
    (C†) (unitFn μ) = unitFn ν := by
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, unit_inner, unit_inner,
    integral_congr_ae ((hc g).mono fun _ h => h.2),
    integral_integral_swap (f := fun x y => K x y * g y)
      (kernel_product hl hm hp ((Lp.memLp g).integrable (by norm_num)))]
  apply integral_congr_ae
  filter_upwards [hl.col] with y hy
  have h : (∫ x, K x y ∂μ) = 1 := hy.2
  rw [integral_mul_const, h, one_mul]

theorem noncentered_of_pos {u : L2 μ} (h : ∀ᵐ x ∂μ, 0 < u x) : ¬ Centered u := by
  have hn : 0 ≤ᵐ[μ] (fun x => u x) := h.mono fun _ e => e.le
  intro he
  obtain ⟨x, hx, hx'⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn
    ((Lp.memLp u).integrable (by norm_num))).mp he)).exists
  exact hx.ne' hx'

theorem centered_strict (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) (hc : Represents C K) (hC : IsCompactOperator C) :
    ‖C‖ = 1 ∧ ∀ u : L2 μ, Centered u → ‖u‖ = 1 → ‖(C†) u‖ < 1 := by
  obtain ⟨ht, v, hv, hvp, he, _⟩ := radial_simplicity hC hc hp
  have h1 := row_unit hl hc
  have h2 := col_unit hl hm (hp.mono fun _ h => h.mono fun _ h' => h'.le) hc
  have e := congrArg (fun z => ⟪z, unitFn μ⟫) (gram_top ht hv he)
  rw [← ContinuousLinearMap.adjoint_inner_right, h2, ContinuousLinearMap.adjoint_inner_left,
    h1, real_inner_smul_left, unit_inner] at e
  have hh : (∫ x, v x ∂μ) ≠ 0 := noncentered_of_pos hvp
  have hs : ‖C‖ ^ 2 = 1 := mul_right_cancel₀ hh (by rw [one_mul]; exact e.symm)
  have hnorm : ‖C‖ = 1 := by nlinarith
  refine ⟨hnorm, ?_⟩
  intro u hu hu'
  rw [← hnorm]
  apply (adjoint_bound C hu').lt_of_ne
  intro ew
  rcases left_sign hc hp hu' ew with h | h
  · exact noncentered_of_pos h hu
  · apply noncentered_of_pos h
    unfold Centered at *
    rw [integral_congr_ae (Lp.coeFn_neg _)]
    simp only [Pi.neg_apply, integral_neg, hu, neg_zero]

variable [NullSingletonClass μ] [NullSingletonClass ν]

theorem Dop_inverse {f : L2 μ} (hf : Centered f) : ((Dop μ)†) (Dop μ f) = f := by
  apply Lp.ext
  refine (Dop_adjoint _).trans (EventuallyEq.trans ?_
    (Dstar_D ((Lp.memLp f).integrable (by norm_num)) hf))
  filter_upwards [Dop_apply f] with x hx
  have e : Hstar μ (Dop μ f) x = Hstar μ (D μ f) x :=
    integral_congr_ae (ae_restrict_of_ae ((Dop_apply f).mono fun _ h => by dsimp only; rw [h]))
  rw [Dstar, Dstar, hx, e]

theorem lift_centered (v : L2 μ) : Centered (((Dop μ)†) v) ∧ ‖((Dop μ)†) v‖ = ‖v‖ := by
  constructor
  · exact (integral_congr_ae (Dop_adjoint v)).trans (coisometry (Lp.memLp _)).2.1
  · have h : ‖((Dop μ)†) v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
        Dop_coisometry, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg v, norm_nonneg (((Dop μ)†) v)]

theorem transfer_norm (hl : Law μ ν K) (hc : Represents C K) {u : L2 μ} (hu : Centered u) :
    ‖((conjugate μ ν C)†) (Dop μ u)‖ = ‖(C†) u‖ := by
  have hm : Centered ((C†) u) := by
    unfold Centered
    rw [← unit_inner, ContinuousLinearMap.adjoint_inner_left, row_unit hl hc, unit_inner]
    exact hu
  simp only [conjugate, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, Dop_inverse hu]
  exact (lift_centered (Dop ν ((C†) u))).2.symm.trans (by rw [Dop_inverse hm])

/-- The top and second singular levels of the original conditional
operator, with strict separation from every remaining orthogonal vector.
The lifted extremizer has a positive Hardy difference. -/
theorem second_radial (hl : Law μ ν K) (hm : Measurable (Function.uncurry K))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < K x y) (hc : Represents C K) (hC : IsCompactOperator C)
    (hL : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 < L μ ν K x y) :
    let σ := ‖conjugate μ ν C‖
    ‖C‖ = 1 ∧ 0 < σ ∧ σ < 1 ∧ ∃ f : L2 μ, Centered f ∧ ‖f‖ = 1 ∧
      (∀ᵐ x ∂μ, 0 < D μ f x) ∧ ‖(C†) f‖ = σ ∧
      ∀ u : L2 μ, Centered u → ‖u‖ = 1 →
        ‖(C†) u‖ ≤ σ ∧ (⟪u,f⟫ = 0 → ‖(C†) u‖ ^ 2 < σ ^ 2) := by
  obtain ⟨h1, h2⟩ := centered_strict hl hm hp hc hC
  have hr := represents_conjugate hl hm (hp.mono fun _ h => h.mono fun _ e => e.le) hc
  obtain ⟨ht, v, hv, hvp, he, hgap⟩ := radial_simplicity (compact_conjugate hC) hr hL
  let f := ((Dop μ)†) v
  obtain ⟨hf, hnf⟩ := lift_centered v
  have fn : ‖f‖ = 1 := hnf.trans hv
  have hs := transfer_norm hl hc hf
  rw [Dop_coisometry, he] at hs
  refine ⟨h1, ht, hs.trans_lt (h2 f hf fn), f, hf, fn, ?_, hs.symm, ?_⟩
  · have e : Dop μ f = v := Dop_coisometry _
    rw [← e] at hvp
    exact (hvp.and (Dop_apply f)).mono fun _ h => h.1.trans_eq h.2
  intro u hu hun
  have hnu : ‖Dop μ u‖ = 1 := by
    have e := (lift_centered (Dop μ u)).2
    rw [Dop_inverse hu, hun] at e
    exact e.symm
  rw [← transfer_norm hl hc hu]
  refine ⟨adjoint_bound _ hnu, fun h => pow_lt_pow_left₀ (hgap (Dop μ u) hnu ?_)
    (norm_nonneg _) (by decide)⟩
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact h
end CenteredGap
section Spherical
open Real
/- The polar-angle marginal of the spherical mean in dimension n = m+2.
t is the ratio of the two radii. -/
def chord (t θ : ℝ) := 1 - 2*t*cos θ + t^2
def shell (m : ℕ) (q t θ : ℝ) := sin θ ^ m * chord t θ ^ q
def meanAngle (m : ℕ) (q t : ℝ) := ∫ θ in Icc 0 π, shell m q t θ
def angular (m : ℕ) (α r s : ℝ) :=
  s^(α-((m:ℝ)+2)) * meanAngle m ((α-((m:ℝ)+2))/2) (r/s) / meanAngle m 0 0

private def B (m : ℕ) (q t θ : ℝ) := shell m q t θ * (cos θ - t)
private def J (m : ℕ) (q t : ℝ) := ∫ θ in Icc 0 π, B m q t θ
private def C (m : ℕ) (q t θ : ℝ) :=
  -shell m q t θ - 2*q*shell m (q-1) t θ * (cos θ - t)^2
private def flux (m : ℕ) (q t : ℝ) := t^(m+1) * J m q t

variable {t q : ℝ}

theorem chord_pos (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) : 0 < chord t θ := by
  unfold chord
  rcases le_total 0 t with h | h
  · nlinarith [sq_pos_of_neg (sub_neg.mpr ht.2), mul_le_mul_of_nonneg_left (cos_le_one θ) h]
  · nlinarith [sq_pos_of_pos (show 0 < 1+t by linarith [ht.1]),
      mul_le_mul_of_nonpos_left (neg_one_le_cos θ) h]

private theorem angle_diff {f g : ℝ → ℝ → ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, Continuous (f x))
    (hg : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ θ, ContinuousAt (Function.uncurry g) (x,θ))
    (he : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ θ, HasDerivAt (fun u => f u θ) (g x θ) x) :
    HasDerivAt (fun x => ∫ θ in Icc 0 π, f x θ) (∫ θ in Icc 0 π, g t θ) t := by
  obtain ⟨l, hl, hlt⟩ := exists_between ht.1
  obtain ⟨r, htr, hr⟩ := exists_between ht.2
  have hs : Icc l r ∈ 𝓝 t := Icc_mem_nhds hlt htr
  have sub : Icc l r ⊆ Ioo (-1:ℝ) 1 := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  obtain ⟨d,hd⟩ := (isCompact_Icc (a:=l) (b:=r) |>.prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=π))).exists_bound_of_continuousOn
      (f := Function.uncurry g) (fun z hz => (hg _ (sub hz.1) z.2).continuousWithinAt)
  have hgc : Continuous (g t) := continuous_iff_continuousAt.mpr fun θ =>
    (hg t ht θ).comp (f := fun y => (t,y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => d) hs ?_ (hf t ht).continuousOn.integrableOn_Icc
    hgc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with x hx using (hf x (sub hx)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ x hx using hd (x,θ) ⟨hx,hθ⟩
  · exact ae_of_all _ fun θ x hx => he x (sub hx) θ

private theorem shell_cont (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    ContinuousAt (Function.uncurry (shell m q)) (t,θ) := by
  have h : ContinuousAt (Function.uncurry chord) (t,θ) := by
    unfold Function.uncurry chord
    fun_prop
  exact (show ContinuousAt (fun z : ℝ × ℝ => sin z.2 ^ m) (t,θ) by fun_prop).mul
    (h.rpow_const (Or.inl (chord_pos ht θ).ne'))

private theorem sc (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    Continuous (shell m q t) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (shell_cont m q ht θ).comp (f := fun y => (t,y)) (by fun_prop)

private theorem sd (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun u => shell m q u θ) (-2*q*B m (q-1) t θ) t := by
  have d : HasDerivAt (fun u => chord u θ) (2*t-2*cos θ) t := by
    convert (((hasDerivAt_id' t).const_mul 2).mul_const (cos θ) |>.const_sub 1).add
      ((hasDerivAt_id' t).pow 2) using 1 <;> first | rfl | (simp; ring)
  convert (d.rpow_const (p:=q) (Or.inl (chord_pos ht θ).ne')).const_mul (sin θ ^ m)
    using 1 <;> first | rfl | (unfold B shell; ring)

private theorem jd (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (J m q) (∫ θ in Icc 0 π, C m q t θ) t := by
  apply angle_diff (f := B m q) (g := C m q) ht
  · exact fun _ hx => (sc m q hx).mul (by fun_prop)
  · intro x hx θ
    have h1 := shell_cont m q hx θ
    have h2 := shell_cont m (q-1) hx θ
    have h3 : ContinuousAt (fun z : ℝ × ℝ => (cos z.2 - z.1)^2) (x,θ) := by fun_prop
    exact h1.neg.sub ((continuousAt_const.mul h2).mul h3)
  · intro x hx θ
    convert (sd m q hx θ).mul ((hasDerivAt_id' x).const_sub (cos θ))
      using 1 <;> first | rfl | (unfold C B; ring)

private theorem md (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (meanAngle m q) (-2*q*J m (q-1) t) t := by
  unfold J
  rw [← integral_const_mul]
  apply angle_diff (f := shell m q) (g := fun x θ => -2*q*B m (q-1) x θ) ht
    (fun _ hx => sc m q hx) _ (fun _ hx => sd m q hx)
  intro x hx θ
  have h : ContinuousAt (fun z : ℝ × ℝ => cos z.2 - z.1) (x,θ) := by fun_prop
  exact continuousAt_const.mul ((shell_cont m (q-1) hx θ).mul h)

private theorem divergence (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    HasDerivAt (shell (m+1) q t)
      (((m:ℝ)+1)*B m q t θ + t*C m q t θ -
        t*(-(m:ℝ)-2-2*q)*shell m q t θ) θ := by
  have d : HasDerivAt (chord t) (2*t*sin θ) θ := by
    convert (((hasDerivAt_cos θ).const_mul (2*t)).const_sub 1).add_const (t^2)
      using 1 <;> first | rfl | ring
  convert ((hasDerivAt_sin θ).pow (m+1)).mul
      (d.rpow_const (p := q) (Or.inl (chord_pos ht θ).ne')) using 1 <;> first | rfl | skip
  simp only [B, C, shell, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show chord t θ ^ q = chord t θ ^ (q-1) * chord t θ by
    rw [Real.rpow_sub_one (chord_pos ht θ).ne', div_mul_cancel₀ _ (chord_pos ht θ).ne']]
  unfold chord
  linear_combination -2*t*q*sin θ^m * (1-2*t*cos θ+t^2)^(q-1) * sin_sq_add_cos_sq θ

private theorem flux_deriv (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (flux m q)
      (t^m * (t*(-(m:ℝ)-2-2*q)*meanAngle m q t)) t := by
  have hB : Continuous (B m q t) := (sc m q ht).mul (by fun_prop)
  have hC : Continuous (C m q t) :=
    (sc m q ht).neg.sub ((continuous_const.mul (sc m (q-1) ht)).mul (by fun_prop))
  let d := fun θ => ((m:ℝ)+1)*B m q t θ + t*C m q t θ -
        t*(-(m:ℝ)-2-2*q)*shell m q t θ
  have hd : Continuous d :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).sub
      (continuous_const.mul (sc m q ht))
  have e : (∫ θ in Icc 0 π, d θ) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => divergence m q ht θ)
        (hd.intervalIntegrable _ _)]
    simp [shell]
  have hi : IntegrableOn (fun θ => ((m:ℝ)+1)*B m q t θ + t*C m q t θ) (Icc 0 π) :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).continuousOn.integrableOn_Icc
  unfold d at e
  rw [integral_sub hi (Integrable.const_mul (sc m q ht).continuousOn.integrableOn_Icc _),
    integral_add (Integrable.const_mul hB.continuousOn.integrableOn_Icc _)
      (Integrable.const_mul hC.continuousOn.integrableOn_Icc _),
    integral_const_mul, integral_const_mul, integral_const_mul] at e
  convert ((hasDerivAt_id' t).pow (m+1)).mul (jd m q ht) using 1 <;> first | rfl | skip
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ, meanAngle, J]
  linear_combination -t^m * e

theorem meanAngle_pos (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < meanAngle m q t := by
  rw [meanAngle, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  apply Hardy.integral_pos_on (by simp [Real.volume_Ioo, pi_pos])
    ((sc m q ht).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_pos (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _)
    (rpow_pos_of_pos (chord_pos ht θ) _)

private theorem flux_sign (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hq : 0 ≤ -(m:ℝ)-2-2*q) :
    0 ≤ J m q t ∧ (0 < -(m:ℝ)-2-2*q → 0 < J m q t) := by
  have h (x) (hx : x ∈ Icc (0:ℝ) t) : x ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith [hx.1], hx.2.trans_lt ht.2⟩
  have hc : ContinuousOn (flux m q) (Icc 0 t) :=
    fun x hx => (flux_deriv m q (h x hx)).continuousAt.continuousWithinAt
  have h0 : flux m q 0 = 0 := by simp [flux]
  have hd : DifferentiableOn ℝ (flux m q) (interior (Icc 0 t)) :=
    fun x hx => (flux_deriv m q (h x (interior_subset hx))).differentiableAt.differentiableWithinAt
  have a := left_mem_Icc.mpr ht.1.le
  have b := right_mem_Icc.mpr ht.1.le
  constructor
  · have hm : MonotoneOn (flux m q) (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hd
      intro x hx
      have hh := h x (interior_subset hx)
      have hp := (interior_subset hx : x ∈ Icc 0 t).1
      have hi := meanAngle_pos m q hh
      rw [(flux_deriv m q hh).deriv]
      positivity
    apply nonneg_of_mul_nonneg_right (a := t^(m+1)) _ (pow_pos ht.1 _)
    exact h0 ▸ (hm a b ht.1.le)
  · intro hq'
    have hm : StrictMonoOn (flux m q) (Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro x hx
      have hh := h x (interior_subset hx)
      rw [interior_Icc] at hx
      have hp := hx.1
      have hi := meanAngle_pos m q hh
      rw [(flux_deriv m q hh).deriv]
      positivity
    exact pos_of_mul_pos_right (show 0 < t^(m+1) * J m q t from
      h0.symm.trans_lt (hm a b ht.1)) (pow_pos ht.1 _).le

/-- Spherical average via its normalized polar-angle integral. The
integrated radial flux has derivative proportional to 2-α. -/
theorem angular_deriv (m : ℕ) {α r s : ℝ} (ha : α ≤ 2) (hr : r ∈ Ioo 0 s) :
    DifferentiableAt ℝ (fun u => angular m α u s) r ∧
      0 ≤ deriv (fun u => angular m α u s) r ∧
      (α < 2 → 0 < deriv (fun u => angular m α u s) r) := by
  have hs := hr.1.trans hr.2
  have hu := div_pos hr.1 hs
  have hv := (div_lt_one hs).mpr hr.2
  have ht : r/s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith, hv⟩
  let q := (α-((m:ℝ)+2))/2
  have hn : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hp := flux_sign m (q-1) (t:=r/s) ⟨hu,hv⟩ (by dsimp [q]; linarith)
  have hd := (((md m q ht).comp r ((hasDerivAt_id' r).div_const s)).const_mul
    (s^(α-((m:ℝ)+2)))).div_const (meanAngle m 0 0)
  have hd' : HasDerivAt (fun u => angular m α u s)
      (s^(α-((m:ℝ)+2)) * ((-2*q*J m (q-1) (r/s)) * (1/s)) / meanAngle m 0 0) r := hd
  have hden := meanAngle_pos m 0 (t:=0) ⟨by norm_num, by norm_num⟩
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.deriv]
  constructor
  · exact div_nonneg (mul_nonneg (rpow_nonneg hs.le _)
      (mul_nonneg (mul_nonneg (by dsimp [q]; linarith) hp.1) (by positivity))) hden.le
  · intro h
    exact div_pos (mul_pos (rpow_pos_of_pos hs _)
      (mul_pos (mul_pos (by dsimp [q]; linarith) (hp.2 (by dsimp [q]; linarith)))
        (by positivity))) hden

theorem angular_mono (m : ℕ) {α : ℝ} (ha : α ≤ 2) (s : ℝ) :
    MonotoneOn (fun u => angular m α u s) (Ioo 0 s) :=
  monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hr => (angular_deriv m ha hr).1.continuousAt.continuousWithinAt)
    (fun _ hr => (angular_deriv m ha (interior_subset hr)).1.differentiableWithinAt)
    (fun _ hr => (angular_deriv m ha (interior_subset hr)).2.1)

theorem angular_strictMonoOn (m : ℕ) {α : ℝ} (ha : α < 2) (s : ℝ) :
    StrictMonoOn (fun u => angular m α u s) (Ioo 0 s) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hr => (angular_deriv m ha.le hr).1.continuousAt.continuousWithinAt)
    (fun _ hr => (angular_deriv m ha.le (interior_subset hr)).2.2 ha)

theorem angular_pos (m : ℕ) (α : ℝ) {r s : ℝ} (hr : r ∈ Ioo 0 s) : 0 < angular m α r s := by
  have hs := hr.1.trans hr.2
  have hu := div_pos hr.1 hs
  have hv := (div_lt_one hs).mpr hr.2
  exact div_pos (mul_pos (rpow_pos_of_pos hs _)
    (meanAngle_pos m _ (t:=r/s) ⟨by linarith, hv⟩))
    (meanAngle_pos m 0 (t:=0) ⟨by norm_num, by norm_num⟩)

theorem angular_normalized (m : ℕ) {α s E : ℝ} {X Y : ℝ → ℝ}
    (ha : α ≤ 2) (hE : 0 < E) (hx : ∀ r ∈ Ioo 0 s, 0 < X r)
    (hd : StrictAntiOn X (Ioo 0 s)) (hy : 0 < Y s) :
    StrictMonoOn (fun r => E * angular m α r s / (X r * Y s)) (Ioo 0 s) :=
  kernel_strictMonoOn (Ω := angular m α) hE (fun _ hr => angular_pos m α hr)
    (angular_mono m ha s) hx hd hy
end Spherical
end HlsLean.Riesz
