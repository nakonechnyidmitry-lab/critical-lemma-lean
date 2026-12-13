import HlsLean.GlobalUniqueness
import HlsLean.Foundations.RieszRearrangement
import HlsLean.Foundations.OperatorCompactness
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.MovingPlanesReg
import HlsLean.Foundations.TailsAndChart
import Scout3.MinMax
import Scout3.OrderedSVD
import Scout3.Bridges
import Scout4.Scout4
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Secant spectrum of the critical radial system

* `standardData` constructs the unnormalized Haar kernel for the actual
  exponents. The two-ray formula includes dimension one.
* `standardOperators`, `standardSpectrum`, `standardSliding` and
  `standard_center` supply the core interfaces for this kernel.
  `RieszData.tracking` identifies the three unsquared singular values
  at indices 0, 1 and 2. `RieszData.difference` uses noncoincidence
  at the chosen shift on the positive ray.
* `standard_classification` gives a common scale, index one and a strict
  third-mode gap. `weighted_uniqueness` starts with two a.e. solutions
  for positive total weight. `star_orbit` includes the unweighted case
  when one component of each solution is rearranged.
* `RieszData.radialLaw` identifies the diagonal probability data for the
  physical chart. `anchorOfEquations` takes a path in the cylinder space
  with its initial fiber in the median-pinned radial equations.
  `anchorOfCylinder` uses the physical chart and order of the second
  potential. `weightedAnchor` derives order for positive total weight.
* `unit_pair_iff`, `shift_unique` and `RieszData.unique_exception`
  identify the unique shift at which the two differences vanish.

A raw `Secant.Solution` leaves the values at zero undetermined.
`raw_center_obstruction` and `canonical_scale` explain the use of
`canonical` for the finite-center comparison. The scale and physical
orbit conclusions hold for the original representatives.

The Hardy transform acts on the left, so the variational problem is
written for the adjoint of the conditional operator.
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProduct RealInnerProductSpace NNReal
namespace HlsLean.SecantSpectrum
open Secant Global

section Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem span_rank {u : E} (hu : ‖u‖ = 1) :
    Module.rank ℝ (ℝ ∙ u) = 1 := by
  rw [← Module.finrank_eq_rank, finrank_span_singleton
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)), Nat.cast_one]

private theorem add_rank {V : Submodule ℝ E} {u : E} (hu : ‖u‖ = 1) (ho : u ∈ Vᗮ) :
    Module.rank ℝ ↥(V ⊔ ℝ ∙ u) = Module.rank ℝ V + 1 := by
  have hd : Disjoint V (ℝ ∙ u) := Submodule.disjoint_span_singleton.mpr fun h =>
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ h)
  have e := V.rank_sup_add_rank_inf_eq (ℝ ∙ u)
  rw [show V ⊓ (ℝ ∙ u) = ⊥ from hd.eq_bot, rank_bot, add_zero, span_rank hu] at e
  exact e

private theorem span_lower (A : E →L[ℝ] F) {u : E} {a : ℝ}
    (hu : ‖u‖ = 1) (ha : a ≤ ‖A u‖) : ∀ x ∈ ℝ ∙ u, a * ‖x‖ ≤ ‖A x‖ := by
  intro x hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, norm_smul, norm_smul, hu, mul_one, mul_comm a]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

private theorem add_lower (A : E →L[ℝ] F) {V : Submodule ℝ E} {u : E} {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ x ∈ V, a * ‖x‖ ≤ ‖A x‖)
    (hu : ‖u‖ = 1) (hb : a ≤ ‖A u‖) (ho : u ∈ Vᗮ)
    (hi : ∀ x ∈ V, ⟪A x, A u⟫ = 0) :
    ∀ x ∈ V ⊔ ℝ ∙ u, a * ‖x‖ ≤ ‖A x‖ := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have h₁ := pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg y)) (hv y hy) 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg z)) (span_lower A hu hb z hz) 2
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have p : ⟪y,t • u⟫ = 0 := by
    rw [real_inner_smul_right, (Submodule.mem_orthogonal _ _).mp ho y hy, mul_zero]
  have q : ⟪A y,A (t • u)⟫ = 0 := by
    rw [map_smul, real_inner_smul_right, hi y hy, mul_zero]
  rw [map_add]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, norm_add_sq_real, norm_add_sq_real, p, q]
  rw [mul_pow] at h₁ h₂
  linarith

private theorem level (A : E →L[ℝ] F) {V : Submodule ℝ E} {n : ℕ} {a : ℝ}
    (hr : Module.rank ℝ V = n) (ha : 0 ≤ a)
    (hv : ∀ x ∈ V, a * ‖x‖ ≤ ‖A x‖) (hb : ∀ x ∈ Vᗮ, ‖A x‖ ≤ a * ‖x‖)
    (he : 0 < a → ∃ u : E, ‖u‖ = 1 ∧ u ∈ Vᗮ ∧ a ≤ ‖A u‖ ∧ ∀ x ∈ V, ⟪A x,A u⟫ = 0) :
    (A.singularValue n : ℝ) = a := by
  refine le_antisymm ((NNReal.coe_le_coe.mpr
    (A.singularValue_le_nnnorm_comp_orthogonal hr.le)).trans ?_) ?_
  · exact (A ∘L Vᗮ.subtypeL).opNorm_le_bound ha fun x => hb x x.property
  rcases ha.eq_or_lt with h|h
  · exact h ▸ NNReal.coe_nonneg _
  obtain ⟨u,hu,ho,hl,hi⟩ := he h
  apply A.le_singularValue_of_lt_rank _ (add_lower A ha hv hu hl ho hi)
  rw [add_rank hu ho, hr, ← Nat.cast_succ]
  exact_mod_cast n.lt_succ_self

/-- A leading direction, including orthogonality of its image to the residual range. -/
structure Lead (A : E →L[ℝ] F) (u : E) (a : ℝ) : Prop where
  unit : ‖u‖ = 1
  size : ‖A u‖ = a
  orth : ∀ x, ⟪x,u⟫ = 0 → ⟪A x,A u⟫ = 0

variable {A : E →L[ℝ] F} {u v : E} {a b c : ℝ}

theorem second_value (h : Lead A u a) (hb : 0 ≤ b) (hle : b ≤ a)
    (bound : ∀ x, ⟪x,u⟫ = 0 → ‖A x‖ ≤ b * ‖x‖)
    (hit : 0 < b → ∃ v, ‖v‖ = 1 ∧ ⟪v,u⟫ = 0 ∧ ‖A v‖ = b) :
    (A.singularValue 1 : ℝ) = b := by
  refine level A (V := ℝ ∙ u) (by simpa using span_rank h.unit) hb
    (span_lower A h.unit (hle.trans_eq h.size.symm))
    (fun x hx => bound x (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx)) ?_
  intro hp
  obtain ⟨w,hw,ho,he⟩ := hit hp
  refine ⟨w,hw,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho,he.ge,?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, real_inner_smul_left, real_inner_comm, h.orth w ho, mul_zero]

/-- The two leading levels may coincide, as they do in the separated limit. -/
theorem third_value (h : Lead A u a) (k : Lead A v b) (ho : ⟪v,u⟫ = 0)
    (hc : 0 ≤ c) (ca : c ≤ a) (cb : c ≤ b)
    (bound : ∀ x, ⟪x,u⟫ = 0 → ⟪x,v⟫ = 0 → ‖A x‖ ≤ c * ‖x‖)
    (hit : 0 < c → ∃ w, ‖w‖ = 1 ∧ ⟪w,u⟫ = 0 ∧ ⟪w,v⟫ = 0 ∧ ‖A w‖ = c) :
    (A.singularValue 2 : ℝ) = c := by
  have hv : v ∈ (ℝ ∙ u)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ho
  have orth : ∀ x ∈ ℝ ∙ u, ⟪A x,A v⟫ = 0 := by
    intro x hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, real_inner_smul_left, real_inner_comm, h.orth v ho, mul_zero]
  refine level A (V := (ℝ ∙ u) ⊔ (ℝ ∙ v)) ?_ hc
    (add_lower A hc (span_lower A h.unit (ca.trans_eq h.size.symm))
      k.unit (cb.trans_eq k.size.symm) hv orth) ?_ ?_
  · rw [add_rank k.unit hv, span_rank h.unit]
    norm_num
  · intro x hx
    rw [← Submodule.inf_orthogonal] at hx
    exact bound x (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx.1)
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx.2)
  · intro hp
    obtain ⟨w,hw,h₁,h₂,he⟩ := hit hp
    refine ⟨w,hw,?_,he.ge,?_⟩
    · rw [← Submodule.inf_orthogonal]
      exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h₁,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h₂⟩
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [real_inner_comm, map_add, inner_add_right, map_smul, map_smul,
      real_inner_smul_right, real_inner_smul_right, h.orth w h₁, k.orth w h₂]
    simp

variable [CompleteSpace E] [CompleteSpace F]

private theorem adjoint_le (A : E →L[ℝ] F) (n : ℕ) :
    (A†).singularValue n ≤ A.singularValue n := by
  apply ContinuousLinearMap.le_singularValue_iff.mpr
  intro R hR
  have hd : Disjoint (LinearMap.range (R†).toLinearMap) (LinearMap.ker R.toLinearMap) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨y,rfl⟩ hy
    change R ((R†) y) = 0 at hy
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    change ⟪(R†) y, (R†) y⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_right]
  have hr := (Submodule.lift_rank_le_of_disjoint_ker hd).trans (Cardinal.lift_le.mpr hR)
  rw [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hr
  refine ((A†).singularValue_le_nnnorm_sub (R := R†) hr).trans ?_
  rw [← map_sub]
  exact (ContinuousLinearMap.adjoint.nnnorm_map _).le

theorem adjoint_values (A : E →L[ℝ] F) (n : ℕ) :
    (A†).singularValue n = A.singularValue n :=
  le_antisymm (adjoint_le A n) (by simpa using adjoint_le (A†) n)

end Variational

section Conditional

/-- Top pair and exact norm on the orthogonal complement. -/
structure Peak {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : ℝ) where
  u : E
  v : E
  top : Lead A u 1
  lt : b < 1
  orth : ⟪v,u⟫ = 0
  unit : ‖v‖ = 1
  size : ‖A v‖ = b
  bound : ∀ x, ⟪x,u⟫ = 0 → ‖A x‖ ≤ b * ‖x‖

private theorem unit_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ‖Riesz.unitFn μ‖ = 1 := by
  have h := Riesz.unit_inner (Riesz.unitFn μ)
  rw [real_inner_self_eq_norm_sq, integral_congr_ae (Riesz.unit_ae (μ := μ))] at h
  have he : ‖Riesz.unitFn μ‖ ^ 2 = 1 := by simpa using h
  nlinarith [norm_nonneg (Riesz.unitFn μ)]

/-- The ground direction is the constant, the next direction is the
lift of the positive principal vector for the Hardy conjugate. -/
def radialPeak (D : RadialData) : Peak (D.C†) ‖D.T‖ := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  let v := ((Riesz.Dop D.μ)†) D.principal
  have hv : Riesz.Centered v ∧ ‖v‖ = ‖D.principal‖ := Riesz.lift_centered _
  have col := Riesz.col_unit D.law D.measurable
    (D.positive.mono fun _ h => h.mono fun _ e => e.le) D.reprC
  refine ⟨Riesz.unitFn D.μ, v, ⟨unit_norm _, by rw [col, unit_norm], ?_⟩,
    ?_, (Riesz.unit_inner v).trans hv.1, hv.2.trans D.principal_exists.choose_spec.1, ?_, ?_⟩
  · intro x hx
    rw [col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit D.law D.reprC, hx]
  · have h : ‖D.T‖ ^ 2 < 1 := D.second_lt
    nlinarith
  · rw [← Riesz.transfer_norm D.law D.reprC hv.1, show Riesz.Dop D.μ v = D.principal
      from Riesz.Dop_coisometry _]
    exact D.principal_exists.choose_spec.2.2.1
  · intro x hx
    rw [Riesz.unit_inner] at hx
    have hn := (Riesz.lift_centered (Riesz.Dop D.μ x)).2
    rw [Riesz.Dop_inverse (show Riesz.Centered x from hx)] at hn
    rw [← Riesz.transfer_norm D.law D.reprC (show Riesz.Centered x from hx)]
    exact ((D.T†).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map, ← hn])

/-- Identification with the first two nonleading approximation numbers.
In particular neither principal vectors nor varying probability spaces need
to be chosen continuously in the shift. -/
theorem radial_values (D : RadialData) :
    ((D.C†).singularValue 1 : ℝ) = ‖D.T‖ ∧
    ((D.C†).singularValue 2 : ℝ) = D.nextNorm :=
  ⟨Compactness.radialData_singularValue_one D,Compactness.radialData_singularValue_two D⟩

end Conditional

/-! ## Two independent profiles -/

abbrev Sum₂ (E F : Type*) := WithLp 2 (E × F)

section Blocks

variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def block (A : E →L[ℝ] F) (B : G →L[ℝ] H) : Sum₂ E G →L[ℝ] Sum₂ F H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F H).symm.toContinuousLinearMap ∘L
    (A.prodMap B) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ E G).toContinuousLinearMap

theorem block_apply (A : E →L[ℝ] F) (B : G →L[ℝ] H) (x : Sum₂ E G) :
    block A B x = WithLp.toLp 2 (A x.fst, B x.snd) := rfl

/-- The direct sum has two unit peaks. Removing them leaves the larger
of the individual second singular values, even when these are equal. -/
theorem block_third {A : E →L[ℝ] F} {B : G →L[ℝ] H} {a b : ℝ}
    (p : Peak A a) (q : Peak B b) :
    ((block A B).singularValue 2 : ℝ) = max a b := by
  let U : E → Sum₂ E G := fun x => WithLp.toLp 2 (x,0)
  let V : G → Sum₂ E G := fun x => WithLp.toLp 2 (0,x)
  have u (x : Sum₂ E G) (y : E) : ⟪x,U y⟫ = ⟪x.fst,y⟫ := by
    simp [U, WithLp.prod_inner_apply]
  have v (x : Sum₂ E G) (y : G) : ⟪x,V y⟫ = ⟪x.snd,y⟫ := by
    simp [V, WithLp.prod_inner_apply]
  have e (x : E) : ‖block A B (U x)‖ = ‖A x‖ := by
    simp [block_apply, U]
  have f (x : G) : ‖block A B (V x)‖ = ‖B x‖ := by
    simp [block_apply, V]
  have h : Lead (block A B) (U p.u) 1 := by
    refine ⟨by simp [U, p.top.unit], (e _).trans p.top.size, ?_⟩
    intro x hx
    rw [u] at hx
    simpa [block_apply, U, WithLp.prod_inner_apply] using p.top.orth x.fst hx
  have k : Lead (block A B) (V q.u) 1 := by
    refine ⟨by simp [V, q.top.unit], (f _).trans q.top.size, ?_⟩
    intro x hx
    rw [v] at hx
    simpa [block_apply, V, WithLp.prod_inner_apply] using q.top.orth x.snd hx
  have nn : 0 ≤ max a b := le_max_of_le_left ((norm_nonneg _).trans_eq p.size)
  have lt := (max_lt p.lt q.lt).le
  refine third_value h k (by simp [u,V]) nn lt lt ?_ ?_
  · intro x hx hy
    rw [u] at hx
    rw [v] at hy
    have h₁ := (p.bound _ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left a b) (norm_nonneg _))
    have h₂ := (q.bound _ hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right a b) (norm_nonneg _))
    apply le_of_sq_le_sq _ (mul_nonneg nn (norm_nonneg _))
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  · intro _
    rcases le_total b a with hl|hl
    · refine ⟨U p.v,by simp [U,p.unit],?_,?_,(e _).trans (p.size.trans (max_eq_left hl).symm)⟩
      · rw [u]; exact p.orth
      · simp [v,U]
    · refine ⟨V q.v,by simp [V,q.unit],?_,?_,(f _).trans (q.size.trans (max_eq_right hl).symm)⟩
      · simp [u,V]
      · rw [v]; exact q.orth

/-- Transport of all approximation numbers through a pair of contractions
with a contractive inverse on the image of the operator. -/
theorem same_values {A : E →L[ℝ] F} {B : G →L[ℝ] H}
    (i : E →L[ℝ] G) (j : F →L[ℝ] H) (r : G →L[ℝ] E) (s : H →L[ℝ] F)
    (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (h : ∀ x, B x = j (A (r x))) (k : ∀ x, A x = s (B (i x))) (n : ℕ) :
    B.singularValue n = A.singularValue n := by
  apply le_antisymm
  · rw [show B = j ∘L A ∘L r from ContinuousLinearMap.ext h]
    exact ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one hj hr A n
  · rw [show A = s ∘L B ∘L i from ContinuousLinearMap.ext k]
    exact ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one hs hi B n

theorem isometric_values {A : E →L[ℝ] F} {B : G →L[ℝ] H}
    (i : E ≃ₗᵢ[ℝ] G) (j : F ≃ₗᵢ[ℝ] H) (h : ∀ x, B (i x) = j (A x)) (n : ℕ) :
    B.singularValue n = A.singularValue n := by
  refine same_values (i : E →L[ℝ] G) (j : F →L[ℝ] H) (i.symm : G →L[ℝ] E)
    (j.symm : H →L[ℝ] F) ?_ ?_ ?_ ?_ ?_ ?_ n
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  · intro x
    simpa using h (i.symm x)
  · intro x
    simp [h]

end Blocks

/-! ## Moving half-lines on the cylinder

Cut at −h/2, then recenter the second piece. This is an isometry into a
fixed direct sum. Neither component is required to converge in operator norm.
-/

abbrev H := Riesz.L2 (volume : Measure ℝ)
abbrev Op := H →L[ℝ] H

def shift (h : ℝ) : Op :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)).toContinuousLinearMap

theorem shift_ae (h : ℝ) (x : H) : ∀ᵐ t, shift h x t = x (t + h) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume h)

theorem shift_norm (h : ℝ) (x : H) : ‖shift h x‖ = ‖x‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)).norm_map x

theorem shift_cancel (h : ℝ) (x : H) : shift (-h) (shift h x) = x := by
  apply Lp.ext
  filter_upwards [shift_ae (-h) (shift h x),
    (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae (shift_ae h x)]
    with t ht he
  simpa using ht.trans he

theorem shift_adjoint (h : ℝ) : (shift h)† = shift (-h) := by
  have hi := (shift h).norm_map_iff_adjoint_comp_self.mp (shift_norm h)
  ext x : 1
  have e := DFunLike.congr_fun hi (shift (-h) x)
  have hh : shift h (shift (-h) x) = x := by simpa using shift_cancel (-h) x
  change ((shift h)†) (shift h (shift (-h) x)) = shift (-h) x at e
  rwa [hh] at e

private def cut {s : Set ℝ} (hs : MeasurableSet s) : Op := by
  let f (x : H) := ((Lp.memLp x).indicator hs).toLp _
  have hf (x : H) : f x =ᵐ[volume] s.indicator (fun t => x t) :=
    ((Lp.memLp x).indicator hs).coeFn_toLp
  let A : H →ₗ[ℝ] H :=
    { toFun := f
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hf (x+y), hf x, hf y, Lp.coeFn_add x y, Lp.coeFn_add (f x) (f y)]
          with t h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply,h₂,h₃]
        by_cases ht : t ∈ s
        · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, h₄, Pi.add_apply]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, add_zero]
      map_smul' := by
        intro a x
        change f (a • x) = a • f x
        apply Lp.ext
        filter_upwards [hf (a • x), hf x, Lp.coeFn_smul a x, Lp.coeFn_smul a (f x)]
          with t h₁ h₂ h₃ h₄
        by_cases ht : t ∈ s <;> simp [h₁,h₄,ht,h₂,h₃] }
  refine A.mkContinuous 1 fun x => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf x] with t ht
  change ‖f x t‖ ≤ ‖x t‖
  rw [ht]
  exact norm_indicator_le_norm_self _ _

private theorem cut_ae {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    cut hs x =ᵐ[volume] s.indicator (fun t => x t) :=
  ((Lp.memLp x).indicator hs).coeFn_toLp

private theorem cut_norm {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    ‖cut hs x‖ ^ 2 = ∫ t, s.indicator (fun r => x r ^ 2) t := by
  rw [Riesz.sq_norm]
  apply integral_congr_ae
  filter_upwards [cut_ae hs x] with t ht
  by_cases h : t ∈ s <;> simp [ht,h]

private theorem cut_sum {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    cut hs x + cut hs.compl x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cut hs x) (cut hs.compl x), cut_ae hs x, cut_ae hs.compl x]
    with t ht h₁ h₂
  rw [ht, Pi.add_apply,h₁,h₂]
  by_cases h : t ∈ s <;> simp [h]

private theorem cut_energy {s : Set ℝ} (hs : MeasurableSet s) (x : H) :
    ‖cut hs x‖ ^ 2 + ‖cut hs.compl x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hi := (Lp.memLp x).integrable_sq
  rw [cut_norm, cut_norm, Riesz.sq_norm, ← integral_add (hi.indicator hs) (hi.indicator hs.compl)]
  exact integral_congr_ae (ae_of_all _ fun t => by
    by_cases h : t ∈ s <;> simp [h])

private theorem cut_vanish {s : ℝ → Set ℝ} (hs : ∀ h, MeasurableSet (s h))
    (hx : ∀ t, ∀ᶠ h in atTop, t ∉ s h) (x : H) :
    Tendsto (fun h => cut (hs h) x) atTop (𝓝 0) := by
  have ht : Tendsto (fun h => ‖cut (hs h) x‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [cut_norm]
    have hi := (Lp.memLp x).integrable_sq
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun h => (s h).indicator (fun t => x t ^ 2)) (f := fun _ => (0 : ℝ))
      (fun t => ‖x t ^ 2‖)
      (Eventually.of_forall fun h => (hi.indicator (hs h)).aestronglyMeasurable)
      (Eventually.of_forall fun h => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
      hi.norm (ae_of_all _ fun t => tendsto_const_nhds.congr'
        ((hx t).mono fun _ h => (indicator_of_notMem h _).symm))
    simpa using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

private def half (h : ℝ) : Set ℝ := Ici (-h/2)
private theorem half_meas (h : ℝ) : MeasurableSet (half h) := measurableSet_Ici

private def pairMap (A B : Op) : H →L[ℝ] Sum₂ H H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap ∘L A.prod B

private def in₀ := pairMap 1 0
private def in₁ := pairMap 0 1

def windows (h : ℝ) : H →L[ℝ] Sum₂ H H :=
  pairMap (cut (half_meas h)) (shift (-h) ∘L cut (half_meas h).compl)

theorem windows_norm (h : ℝ) (x : H) : ‖windows h x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change ‖cut (half_meas h) x‖ ^ 2 + ‖shift (-h) (cut (half_meas h).compl x)‖ ^ 2 = _
  rw [shift_norm, cut_energy]

private theorem windows_left (x : H) :
    Tendsto (fun h => windows h x) atTop (𝓝 (in₀ x)) := by
  have ht := cut_vanish (s := fun h => (half h)ᶜ) (fun h => (half_meas h).compl)
    (fun t => by
      filter_upwards [eventually_ge_atTop (-2*t)] with h hh
      simp only [half, mem_compl_iff, mem_Ici, not_not]
      linarith) x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e (h : ℝ) : ‖windows h x - in₀ x‖ =
      Real.sqrt (‖cut (half_meas h).compl x‖ ^ 2 + ‖cut (half_meas h).compl x‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖cut (half_meas h) x - x‖ ^ 2 +
      ‖shift (-h) (cut (half_meas h).compl x) - 0‖ ^ 2) = _
    rw [sub_zero, shift_norm, show cut (half_meas h) x - x = -cut (half_meas h).compl x by
      rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq]
      exact cut_sum (half_meas h) x, norm_neg]
  simp_rw [e]
  simpa using ((ht.norm.pow 2).add (ht.norm.pow 2)).sqrt

private theorem windows_right (x : H) :
    Tendsto (fun h => windows h (shift h x)) atTop (𝓝 (in₁ x)) := by
  have ht := cut_vanish (s := fun h => Ici (h/2)) (fun _ => measurableSet_Ici)
    (fun t => by
      filter_upwards [eventually_gt_atTop (2*t)] with h hh
      rw [mem_Ici]; linarith) x
  have e (h : ℝ) : cut (half_meas h) (shift h x) =
      shift h (cut (measurableSet_Ici (a := h/2)) x) := by
    apply Lp.ext
    filter_upwards [cut_ae (half_meas h) (shift h x), shift_ae h x,
      shift_ae h (cut (measurableSet_Ici (a := h/2)) x),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        (cut_ae (measurableSet_Ici (a := h/2)) x)] with t h₁ h₂ h₃ h₄
    have he : t ∈ half h ↔ t + h ∈ Ici (h/2) := by
      simp only [half, mem_Ici]; constructor <;> intro <;> linarith
    simp only [h₁, h₃, h₄, Set.indicator, he, h₂]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn (h : ℝ) : ‖windows h (shift h x) - in₁ x‖ =
      Real.sqrt (‖cut (measurableSet_Ici (a := h/2)) x‖ ^ 2 +
        ‖cut (measurableSet_Ici (a := h/2)) x‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖cut (half_meas h) (shift h x) - 0‖ ^ 2 +
      ‖shift (-h) (cut (half_meas h).compl (shift h x)) - x‖ ^ 2) = _
    have hc := cut_sum (half_meas h) (shift h x)
    rw [sub_zero, eq_sub_iff_add_eq'.mpr hc, map_sub, shift_cancel,
      sub_right_comm, sub_self, zero_sub, norm_neg, shift_norm, e, shift_norm]
  simp_rw [hn]
  simpa using ((ht.norm.pow 2).add (ht.norm.pow 2)).sqrt

private theorem strong_compact (W : ℝ → H →L[ℝ] Sum₂ H H) (I : H →L[ℝ] Sum₂ H H)
    (hw : ∀ h x, ‖W h x‖ = ‖x‖) (hi : ∀ x, ‖I x‖ = ‖x‖)
    (ht : ∀ x, Tendsto (fun h => W h x) atTop (𝓝 (I x)))
    {A : Op} (ha : IsCompactOperator A) :
    Tendsto (fun h => (W h - I) ∘L A) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc := IsCompactOperator.isCompact_closure_image_closedBall (f := A.toLinearMap) ha 1
  obtain ⟨s,_,hf,hc⟩ := hc.finite_cover_balls (show 0 < ε/8 by positivity)
  have hu : ∀ᶠ h in atTop, ∀ y ∈ s, dist (W h y) (I y) < ε/4 :=
    (eventually_all_finite hf).mpr fun y _ => Metric.tendsto_nhds.mp (ht y) _ (by positivity)
  filter_upwards [hu] with h hh
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hc (subset_closure (mem_image_of_mem _ (show
    x ∈ Metric.closedBall (0 : H) 1 by simp [Metric.mem_closedBall,hx]))))
  change dist (A x) y < ε/8 at hy'
  change ‖W h (A x) - I (A x)‖ ≤ _
  rw [← dist_eq_norm]
  have d₁ := dist_triangle (W h (A x)) (W h y) (I (A x))
  have d₂ := dist_triangle (W h y) (I y) (I (A x))
  rw [dist_eq_norm (W h (A x)) (W h y), ← map_sub, hw, ← dist_eq_norm] at d₁
  rw [dist_comm (I y), dist_eq_norm (I (A x)) (I y), ← map_sub, hi, ← dist_eq_norm] at d₂
  linarith [hh y hy]

private theorem sandwich (W : ℝ → H →L[ℝ] Sum₂ H H) (I : H →L[ℝ] Sum₂ H H)
    (hw : ∀ h x, ‖W h x‖ = ‖x‖) (hi : ∀ x, ‖I x‖ = ‖x‖)
    (ht : ∀ x, Tendsto (fun h => W h x) atTop (𝓝 (I x)))
    {A : Op} (ha : IsCompactOperator A) :
    Tendsto (fun h => W h ∘L A ∘L (W h)†) atTop (𝓝 (I ∘L A ∘L I†)) := by
  have h₀ := strong_compact W I hw hi ht ha
  have h₁ := strong_compact W I hw hi ht ((IsCompactOperator.adjoint_iff A).mpr ha)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz := h₀.norm.add h₁.norm
  simp only [norm_zero,add_zero] at hz
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) hz
  have hb : ‖(W h)†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (W h).opNorm_le_bound zero_le_one fun x => by rw [hw, one_mul]
  have hc : ‖I‖ ≤ 1 := I.opNorm_le_bound zero_le_one fun x => by rw [hi, one_mul]
  have e : W h ∘L A ∘L (W h)† - I ∘L A ∘L I† =
      ((W h - I) ∘L A) ∘L (W h)† + I ∘L (((W h - I) ∘L A†)†) := by
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      map_sub, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hb)) ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans_eq (LinearIsometryEquiv.norm_map _ _))

private theorem block_decomp (A B : Op) :
    in₀ ∘L A ∘L in₀† + in₁ ∘L B ∘L in₁† = block A B := by
  have e (x : Sum₂ H H) : (in₀†) x = x.fst := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x,WithLp.toLp 2 (y,(0 : H))⟫ = _
    simp [WithLp.prod_inner_apply]
  have f (x : Sum₂ H H) : (in₁†) x = x.snd := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x,WithLp.toLp 2 ((0 : H),y)⟫ = _
    simp [WithLp.prod_inner_apply]
  ext x : 1
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, e, f]
  change WithLp.toLp 2 (A x.fst, (0 : H)) + WithLp.toLp 2 ((0 : H), B x.snd) =
    WithLp.toLp 2 (A x.fst, B x.snd)
  apply WithLp.ofLp_injective
  simp

def copies (A B : Op) (h : ℝ) := A + shift h ∘L B ∘L shift (-h)

/-- Splitting for arbitrary compact single-profile maps on the line.
The comparison is exact in the limit, in every fixed singular slot. -/
theorem split_values {A B : Op} (ha : IsCompactOperator A) (hb : IsCompactOperator B)
    {J : ℝ → Op} (hJ : Tendsto (fun h => J h - copies A B h) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun h => ((J h).singularValue n : ℝ)) atTop
      (𝓝 ((block A B).singularValue n : ℝ)) := by
  have hu := sandwich windows in₀ windows_norm (fun x =>
    WithLp.norm_toLp_fst 2 H H x) windows_left ha
  have hv := sandwich (fun h => windows h ∘L shift h) in₁
    (fun h x => by rw [ContinuousLinearMap.comp_apply, windows_norm, shift_norm])
    (fun x => WithLp.norm_toLp_snd 2 H H x) windows_right hb
  have h := hu.add hv
  rw [block_decomp] at h
  have he (t : ℝ) : windows t ∘L copies A B t ∘L (windows t)† =
      windows t ∘L A ∘L (windows t)† +
      (windows t ∘L shift t) ∘L B ∘L (windows t ∘L shift t)† := by
    simp only [copies, ContinuousLinearMap.adjoint_comp, shift_adjoint,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
  have lim : Tendsto (fun t => windows t ∘L copies A B t ∘L (windows t)†) atTop
      (𝓝 (block A B)) := by simp_rw [he]; exact h
  have ht := (ContinuousLinearMap.continuous_singularValue n).continuousAt.tendsto.comp lim
  have eq (t : ℝ) : (windows t ∘L copies A B t ∘L (windows t)†).singularValue n =
      (copies A B t).singularValue n := by
    have le : ‖windows t‖ ≤ 1 :=
      (windows t).opNorm_le_bound zero_le_one fun x => by rw [windows_norm,one_mul]
    have le' : ‖(windows t)†‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact le
    have pr (x : H) : ((windows t)†) (windows t x) = x :=
      DFunLike.congr_fun ((windows t).norm_map_iff_adjoint_comp_self.mp (windows_norm t)) x
    exact same_values (windows t) (windows t) ((windows t)†) ((windows t)†)
      le le le' le' (fun _ => rfl) (fun x => by simp only [ContinuousLinearMap.comp_apply,pr]) n
  have ht' : Tendsto (fun t => ((copies A B t).singularValue n : ℝ)) atTop
      (𝓝 ((block A B).singularValue n : ℝ)) := by
    simp_rw [← eq]
    exact NNReal.continuous_coe.continuousAt.tendsto.comp ht
  have hd : Tendsto (fun t => ((J t).singularValue n : ℝ) - (copies A B t).singularValue n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz := hJ.norm
    rw [norm_zero] at hz
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hz
    intro t
    rw [Real.norm_eq_abs]
    exact ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ _ n
  simpa using hd.add ht'

/-! ## A lag representation of the actual weighted convolution

The scalar kernel is evaluated at the lag r. Its coefficient may depend
on both t and r. Young's bound is applied to the lag-wise supremum of
the coefficient error. This avoids any square-integrability assumption
on the singularity at r = 0.
-/

section Lag
open scoped ENNReal

def Lag (G : Profile) (k : ℝ → ℝ → ℝ) (A : Op) : Prop :=
  ∀ x : H, ∀ᵐ t : ℝ, Integrable (fun r => k t r * (G r * x (t-r))) ∧
    A x t = ∫ r, k t r * (G r * x (t-r))

private theorem young_lag {G : Profile} {k : ℝ → ℝ → ℝ} {x : H} {f : Profile}
    (hf : AEStronglyMeasurable f) (he : ∀ᵐ t : ℝ, f t = ∫ r, k t r * (G r * x (t-r)))
    {b : Profile} (hb : Integrable b) (h : ∀ t r, ‖k t r‖ * ‖G r‖ ≤ ‖b r‖) :
    eLpNorm f 2 volume ≤ eLpNorm b 1 volume * eLpNorm x 2 volume := by
  apply Scout4.Kernel.eLpNorm_le_of_lintegral_le hf (by norm_num) (by norm_num)
  refine le_trans ?_ (Scout4.Kernel.lintegral_rpow_lintegral_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num) hb.aestronglyMeasurable (Lp.memLp x).aestronglyMeasurable)
  apply lintegral_mono_ae
  filter_upwards [he] with t ht
  rw [ht]
  apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro r
  dsimp only
  rw [← mul_assoc, enorm_mul]
  exact mul_le_mul_of_nonneg_right (enorm_le_iff_norm_le.mpr (by rw [norm_mul]; exact h t r)) bot_le

private theorem lag_bound {G b : Profile} {k : ℝ → ℝ → ℝ} {x y : H}
    (he : ∀ᵐ t : ℝ, y t = ∫ r, k t r * (G r * x (t-r)))
    (hb : Integrable b) (h : ∀ t r, ‖k t r‖ * ‖G r‖ ≤ ‖b r‖) :
    ‖y‖ ≤ (∫ r, ‖b r‖) * ‖x‖ := by
  have hp := young_lag (x := x) (Lp.memLp y).aestronglyMeasurable he hb h
  rw [Lp.norm_def, Lp.norm_def, integral_norm_eq_lintegral_enorm hb.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (memLp_one_iff_integrable.mpr hb).eLpNorm_ne_top (Lp.memLp x).eLpNorm_ne_top) hp

/-- Build a bounded weighted convolution from its lag kernel. -/
theorem lag_exists {G : Profile} (hg : Integrable G) {k : ℝ → ℝ → ℝ}
    (hk : Continuous (Function.uncurry k)) {M : ℝ} (hm : ∀ t r, ‖k t r‖ ≤ M) :
    ∃ A : Op, Lag G k A := by
  let f (x : H) (t : ℝ) := ∫ r, k t r * (G r * x (t-r))
  let b (r : ℝ) := M * G r
  have hb : Integrable b := hg.const_mul M
  have hd (t r : ℝ) : ‖k t r‖ * ‖G r‖ ≤ ‖b r‖ := by
    unfold b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hm t r).trans (le_abs_self M)) (norm_nonneg _)
  have hi (x : H) : ∀ᵐ t : ℝ, Integrable (fun r => k t r * (G r * x (t-r))) := by
    filter_upwards [Scout4.Kernel.ae_convolutionExistsAt (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (by norm_num) hg (Lp.memLp x)] with t ht
    have ht' : Integrable (fun r => G r * x (t-r)) := ht
    have hc : Continuous (k t) := hk.comp (continuous_const.prodMk continuous_id)
    exact ht'.bdd_mul hc.aestronglyMeasurable (ae_of_all _ (hm t))
  have mem (x : H) : MemLp (f x) 2 volume := by
    have hf : AEStronglyMeasurable (f x) :=
      (hk.aestronglyMeasurable.mul (hg.aestronglyMeasurable.convolution_integrand
        (ContinuousLinearMap.mul ℝ ℝ) (Lp.memLp x).aestronglyMeasurable)).integral_prod_right'
    exact ⟨hf,(young_lag (x := x) hf (ae_of_all _ fun _ => rfl) hb hd).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hb).2 (Lp.memLp x).2)⟩
  let T (x : H) := (mem x).toLp _
  have he (x : H) : T x =ᵐ[volume] f x := (mem x).coeFn_toLp
  let A : H →ₗ[ℝ] H :=
    { toFun := T
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [he (x+y), he x, he y, Lp.coeFn_add (T x) (T y), hi x, hi y]
          with t h h₁ h₂ ht hx hy
        rw [h,ht,Pi.add_apply,h₁,h₂]
        unfold f
        rw [← integral_add hx hy]
        apply integral_congr_ae
        filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae
          (Lp.coeFn_add x y)] with r hr
        rw [hr, Pi.add_apply, mul_add, mul_add]
      map_smul' := by
        intro c x
        change T (c • x) = c • T x
        apply Lp.ext
        filter_upwards [he (c • x), he x, Lp.coeFn_smul c (T x)] with t h h₁ ht
        rw [h,ht,Pi.smul_apply,smul_eq_mul,h₁]
        unfold f
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae
          (Lp.coeFn_smul c x)] with r hr
        rw [hr, Pi.smul_apply, smul_eq_mul]
        ring }
  exact ⟨A.mkContinuous (∫ r, ‖b r‖) (fun x => lag_bound (x := x) (he x) hb hd),
    fun x => (hi x).and (he x)⟩

namespace Lag

variable {G : Profile} {k l : ℝ → ℝ → ℝ} {A B : Op}

theorem sub (ha : Lag G k A) (hb : Lag G l B) :
    Lag G (fun t r => k t r - l t r) (A-B) := by
  intro x
  filter_upwards [ha x, hb x, Lp.coeFn_sub (A x) (B x)] with t h₁ h₂ he
  simp only [sub_mul, sub_apply, he, Pi.sub_apply,
    h₁.2, h₂.2, integral_sub h₁.1 h₂.1, and_true]
  exact h₁.1.sub h₂.1

theorem translate (ha : Lag G k A) (h : ℝ) :
    Lag G (fun t r => k (t+h) r) (shift h ∘L A ∘L shift (-h)) := by
  intro x
  filter_upwards [shift_ae h (A (shift (-h) x)),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (ha (shift (-h) x))]
    with t ht he
  have eq : (fun r => k (t+h) r * (G r * shift (-h) x (t+h-r))) =ᵐ[volume]
      (fun r => k (t+h) r * (G r * x (t-r))) := by
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume (t+h)).ae
      (shift_ae (-h) x)] with r hr
    rw [hr, show t+h-r + -h = t-r by ring]
  exact ⟨he.1.congr eq, ht.trans (he.2.trans (integral_congr_ae eq))⟩

/-- Uniform smallness for each fixed lag and one global bound suffice.
No smallness at lags comparable to the separation is assumed. -/
theorem vanish {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (hg : Integrable G) {K : ι → ℝ → ℝ → ℝ} {J : ι → Op}
    (hr : ∀ i, Lag G (K i) (J i)) (hc : ∀ i t, Continuous (K i t))
    {M : ℝ} (bound : ∀ i t r, ‖K i t r‖ ≤ M)
    (small : ∀ r ε, 0 < ε → ∀ᶠ i in L, ∀ t, ‖K i t r‖ < ε) :
    Tendsto J L (𝓝 0) := by
  let a (i : ι) (r : ℝ) := ⨆ t, ‖K i t r‖
  have bdd (i : ι) (r : ℝ) : BddAbove (range fun t => ‖K i t r‖) :=
    ⟨M, forall_mem_range.mpr fun t => bound i t r⟩
  have hm (i : ι) : Measurable (a i) :=
    (lowerSemicontinuous_ciSup (f := fun t r => ‖K i t r‖) (bdd i)
      (fun t => (hc i t).norm.lowerSemicontinuous)).measurable
  have nn (i r) : 0 ≤ a i r := (norm_nonneg _).trans (le_ciSup (bdd i r) 0)
  have le (i r) : ‖a i r‖ ≤ M := by
    rw [Real.norm_of_nonneg (nn _ _)]
    exact ciSup_le fun t => bound i t r
  let b (i : ι) (r : ℝ) := a i r * G r
  have hi (i : ι) : Integrable (b i) :=
    hg.bdd_mul (hm i).aestronglyMeasurable (ae_of_all _ (le i))
  have hv (r : ℝ) : Tendsto (fun i => a i r) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [small r (ε/2) (half_pos he)] with i hh
    rw [dist_zero_right, Real.norm_of_nonneg (nn _ _)]
    exact (ciSup_le fun t => (hh t).le).trans_lt (half_lt_self he)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun i r => ‖b i r‖) (f := fun _ => (0 : ℝ)) (fun r => M * ‖G r‖)
    (Eventually.of_forall fun i => (hi i).norm.aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun r => by
      unfold b
      rw [norm_norm, norm_mul]
      exact mul_le_mul_of_nonneg_right (le i r) (norm_nonneg _))
    (hg.norm.const_mul M) (ae_of_all _ fun r => by
      simpa [b] using ((hv r).mul_const (G r)).norm)
  rw [integral_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro i
  apply (J i).opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _)
  intro x
  apply lag_bound (x := x) ((hr i x).mono fun _ h => h.2) (hi i)
  intro t r
  unfold b
  rw [norm_mul,Real.norm_of_nonneg (nn _ _)]
  exact mul_le_mul_of_nonneg_right (le_ciSup (bdd i r) t) (norm_nonneg _)

end Lag
end Lag

/-! ## The power secants on the cylinder -/

open scoped ZeroAtInfty

abbrev Fields := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)
abbrev Pair := ℝ × ℝ

def sample (u : Fields) (t r : ℝ) : Pair := (u.1 t, u.2 (t-r))

def amplitude (P Q : ℝ) (x : Pair × Pair) :=
  Real.sqrt (d_m P x.1.1 x.2.1) * Real.sqrt (d_m Q x.1.2 x.2.2)

private theorem power_cont {m : ℝ} (hm : 1 ≤ m) :
    Continuous (fun x : Pair => d_m m x.1 x.2) := by
  let f (x : Pair) (t : ℝ) := ((1-t) * x.1 + t * x.2) ^ (m-1)
  have hf : Continuous (Function.uncurry f) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (sub_nonneg.mpr hm))
    fun_prop
  exact continuous_const.mul
    (continuous_parametric_integral_of_continuous hf isCompact_Icc)

theorem amplitude_cont {P Q : ℝ} (hp : 1 ≤ P) (hq : 1 ≤ Q) :
    Continuous (amplitude P Q) :=
  ((power_cont hp).comp (continuous_fst.fst.prodMk continuous_snd.fst)).sqrt.mul
    ((power_cont hq).comp (continuous_fst.snd.prodMk continuous_snd.snd)).sqrt

theorem amplitude_zero {P Q : ℝ} (hp : 1 ≤ P) (hq : 1 ≤ Q) (hpq : 1 < P*Q) :
    amplitude P Q (0,0) = 0 := by
  have h : 1 < P ∨ 1 < Q := by
    by_contra! hh
    rw [hh.1.antisymm hp, hh.2.antisymm hq, one_mul] at hpq
    exact lt_irrefl _ hpq
  change Real.sqrt (d_m P 0 0) * Real.sqrt (d_m Q 0 0) = 0
  rcases h with h|h <;>
    simp [d_m_diag, Real.zero_rpow (sub_pos.mpr h).ne']

theorem axis_power {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z) :
    d_m m z 0 = z ^ (m-1) := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have h := d_m_identity hp z 0
  rw [sub_zero,Real.zero_rpow hp.ne',sub_zero] at h
  apply mul_right_cancel₀ hz.ne'
  rw [h, ← Real.rpow_add_one hz.ne', sub_add_cancel]

theorem amplitude_axis {P Q : ℝ} (hp : 1 ≤ P) (hq : 1 ≤ Q) {x : Pair}
    (hx : 0 < x.1) (hy : 0 < x.2) :
    amplitude P Q (x,0) = Real.sqrt (x.1 ^ (P-1)) * Real.sqrt (x.2 ^ (Q-1)) ∧
      amplitude P Q (0,x) = amplitude P Q (x,0) := by
  simp only [amplitude, Prod.fst_zero, Prod.snd_zero]
  rw [secant_swap (zero_lt_one.trans_le hp) 0, secant_swap (zero_lt_one.trans_le hq) 0,
    axis_power hp hx, axis_power hq hy]
  exact ⟨rfl,rfl⟩

private theorem sample_norm (u : Fields) (t r : ℝ) : ‖sample u t r‖ ≤ ‖u‖ := by
  rw [Prod.norm_def, Prod.norm_def u]
  exact max_le_max (u.1.toBCF.norm_coe_le_norm _) (u.2.toBCF.norm_coe_le_norm _)

private theorem sample_left (u : Fields) (r : ℝ) :
    Tendsto (fun t => sample u t r) atBot (𝓝 0) := by
  have lim (f : C₀(ℝ, ℝ)) : Tendsto f atBot (𝓝 0) :=
    (zero_at_infty f).mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  exact (lim u.1).prodMk_nhds ((lim u.2).comp (tendsto_atBot_add_const_right atBot (-r)
    tendsto_id))

private theorem sample_right (u : Fields) (r : ℝ) :
    Tendsto (fun t => sample u t r) atTop (𝓝 0) := by
  have lim (f : C₀(ℝ, ℝ)) : Tendsto f atTop (𝓝 0) :=
    (zero_at_infty f).mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  exact (lim u.1).prodMk_nhds ((lim u.2).comp (tendsto_atTop_add_const_right atTop (-r)
    tendsto_id))

private def box (u v : Fields) :=
  Metric.closedBall (0 : Pair) ‖u‖ ×ˢ Metric.closedBall (0 : Pair) ‖v‖

private theorem box_compact (u v : Fields) : IsCompact (box u v) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

private theorem sample_mem (u v : Fields) (t s r : ℝ) :
    (sample u t r, sample v s r) ∈ box u v := by
  simp only [box, mem_prod, Metric.mem_closedBall, dist_zero_right]
  exact ⟨sample_norm _ _ _,sample_norm _ _ _⟩

private theorem sample_uniform (u : Fields) (r : ℝ) :
    UniformContinuous fun t => sample u t r := by
  exact (ZeroAtInftyContinuousMap.uniformContinuous u.1).prodMk
    ((ZeroAtInftyContinuousMap.uniformContinuous u.2).comp
      (uniformContinuous_id.sub uniformContinuous_const))

private theorem sample_cont (u : Fields) :
    Continuous (Function.uncurry (sample u)) := by
  exact ((map_continuous u.1).comp continuous_fst).prodMk
    ((map_continuous u.2).comp (continuous_fst.sub continuous_snd))

section Family

variable {G : Profile} {F : Pair × Pair → ℝ}

def coeff (F : Pair × Pair → ℝ) (u v : Fields) (h t r : ℝ) :=
  F (sample u t r, sample v (t+h) r)

/-- The relative-scale operator for a continuous two-profile coefficient. -/
def family (hg : Integrable G) (hf : Continuous F) (u v : Fields) (h : ℝ) : Op :=
  (lag_exists hg (k := coeff F u v h)
    (hf.comp ((sample_cont u).prodMk ((sample_cont v).comp
      ((continuous_fst.add continuous_const).prodMk continuous_snd))))
    (fun t r => (box_compact u v).exists_bound_of_continuousOn hf.continuousOn
      |>.choose_spec _ (sample_mem u v t (t+h) r))).choose

theorem family_lag (hg : Integrable G) (hf : Continuous F) (u v : Fields) (h : ℝ) :
    Lag G (coeff F u v h) (family hg hf u v h) := by
  unfold family
  exact Classical.choose_spec _

private theorem coeff_cont (hf : Continuous F) (u v : Fields) (h t : ℝ) :
    Continuous (coeff F u v h t) := by
  have c (w : Fields) (s : ℝ) : Continuous (sample w s) :=
    (sample_cont w).comp (continuous_const.prodMk continuous_id)
  exact hf.comp ((c u t).prodMk (c v (t+h)))

theorem family_continuous (hg : Integrable G) (hf : Continuous F) (u v : Fields) :
    Continuous (family hg hf u v) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, ← tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨M,hM⟩ := (box_compact u v).exists_bound_of_continuousOn hf.continuousOn
  refine Lag.vanish hg (fun i => (family_lag hg hf u v i).sub (family_lag hg hf u v h))
    (fun i t => (coeff_cont hf u v i t).sub (coeff_cont hf u v h t))
    (M := M+M) (fun i t r => (norm_sub_le _ _).trans
      (add_le_add (hM _ (sample_mem _ _ t (t+i) r)) (hM _ (sample_mem _ _ t (t+h) r)))) ?_
  intro r ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((box_compact u v).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuous_iff.mp (sample_uniform v r) δ hd
  filter_upwards [Metric.ball_mem_nhds h hη] with i hi t
  rw [← dist_eq_norm]
  refine hδ _ (sample_mem _ _ t (t+i) r) _ (sample_mem _ _ t (t+h) r) ?_
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hd) (hh (by simpa using Metric.mem_ball.mp hi))

/-- Single-profile coefficient on the first axis. -/
def axis (F : Pair × Pair → ℝ) (x : Pair × Pair) := F (x.1,0)

theorem axis_cont (hf : Continuous F) : Continuous (axis F) :=
  hf.comp (continuous_fst.prodMk continuous_const)

def single (hg : Integrable G) (hf : Continuous F) (u : Fields) :=
  family hg (axis_cont hf) u u 0

private def defect (F : Pair × Pair → ℝ) (x : Pair × Pair) :=
  F x - F (x.1,0) - F (x.2,0)

private theorem defect_cont (hf : Continuous F) : Continuous (defect F) :=
  (hf.sub (axis_cont hf)).sub (hf.comp (continuous_snd.prodMk continuous_const))

/-- Separation is first proved at every fixed lag. The left and right tails
are used on opposite sides of a moving threshold. -/
private theorem defect_small (hf : Continuous F) (hz : F (0,0) = 0)
    (hs : ∀ x, F (0,x) = F (x,0)) (u v : Fields) (r ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in atTop, ∀ t, ‖coeff (defect F) u v h t r‖ < ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((box_compact u v).uniformContinuousOn_of_continuous (defect_cont hf).continuousOn) ε he
  obtain ⟨a,ha⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp (sample_left u r) δ hd)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (sample_right v r) δ hd)
  filter_upwards [eventually_ge_atTop (b-a)] with h hh t
  have m := sample_mem u v t (t+h) r
  rcases le_total t a with l|l
  · have h₀ : (0,sample v (t+h) r) ∈ box u v :=
      ⟨Metric.mem_closedBall_self (norm_nonneg _),m.2⟩
    have e := hδ _ m _ h₀ (by rw [Prod.dist_eq]; exact max_lt (ha _ l) (by simpa using hd))
    rw [show defect F (0,sample v (t+h) r) = 0 by simp [defect,hs,hz],
      dist_zero_right] at e
    exact e
  · have h₀ : (sample u t r,0) ∈ box u v :=
      ⟨m.1,Metric.mem_closedBall_self (norm_nonneg _)⟩
    have e := hδ _ m _ h₀ (by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hd) (hb (t+h) (by linarith)))
    rw [show defect F (sample u t r,0) = 0 by simp [defect,hz],dist_zero_right] at e
    exact e

theorem family_split (hg : Integrable G) (hf : Continuous F) (hz : F (0,0) = 0)
    (hs : ∀ x, F (0,x) = F (x,0)) (u v : Fields) :
    Tendsto (fun h => family hg hf u v h - copies (single hg hf u) (single hg hf v) h)
      atTop (𝓝 0) := by
  have hc := defect_cont hf
  obtain ⟨M,hM⟩ := (box_compact u v).exists_bound_of_continuousOn hc.continuousOn
  refine Lag.vanish (K := coeff (defect F) u v) hg ?_ (coeff_cont hc u v)
    (M := M) (fun h t r => hM _ (sample_mem u v t (t+h) r))
    (defect_small hf hz hs u v)
  intro h
  rw [copies, sub_add_eq_sub_sub]
  exact ((family_lag hg hf u v h).sub (family_lag hg (axis_cont hf) u u 0)).sub
    ((family_lag hg (axis_cont hf) v v 0).translate h)

end Family

section SpectrumLimit

variable {G : Profile} {P Q : ℝ} (hg : Integrable G) (hp : 1 ≤ P) (hq : 1 ≤ Q)

include hp hq in
theorem amplitude_symm (x : Pair) :
    amplitude P Q (0,x) = amplitude P Q (x,0) := by
  change Real.sqrt (d_m P (0 : Pair).1 x.1) * Real.sqrt (d_m Q (0 : Pair).2 x.2) = _
  rw [secant_swap (zero_lt_one.trans_le hp) (0 : Pair).1 x.1,
    secant_swap (zero_lt_one.trans_le hq) (0 : Pair).2 x.2]
  rfl

abbrev secOp (u v : Fields) (h : ℝ) := family hg (amplitude_cont hp hq) u v h
abbrev oneOp (u : Fields) := single hg (amplitude_cont hp hq) u

theorem secant_split (hpq : 1 < P*Q) (u v : Fields) :
    Tendsto (fun h => secOp hg hp hq u v h - copies (oneOp hg hp hq u) (oneOp hg hp hq v) h)
      atTop (𝓝 0) :=
  family_split hg (amplitude_cont hp hq) (amplitude_zero hp hq hpq)
    (amplitude_symm hp hq) u v

theorem split_limit (hpq : 1 < P*Q) {u v : Fields} {a b : ℝ}
    (hu : IsCompactOperator (oneOp hg hp hq u)) (hv : IsCompactOperator (oneOp hg hp hq v))
    (p : Peak (oneOp hg hp hq u) a) (q : Peak (oneOp hg hp hq v) b) :
    Tendsto (fun h => ((secOp hg hp hq u v h).singularValue 2 : ℝ)) atTop (𝓝 (max a b)) ∧
      max a b < 1 := by
  refine ⟨?_,max_lt p.lt q.lt⟩
  rw [← block_third p q]
  exact split_values hu hv (secant_split hg hp hq hpq u v) 2

/-- Continuity holds at every shift, including coalescence. -/
theorem secant_continuous (u v : Fields) (n : ℕ) :
    Continuous (fun h => ((secOp hg hp hq u v h).singularValue n : ℝ)) :=
  NNReal.continuous_coe.comp ((ContinuousLinearMap.continuous_singularValue n).comp
    (family_continuous hg (amplitude_cont hp hq) u v))

theorem self_secant {u : Fields} (hu : ∀ t, 0 < u.1 t ∧ 0 < u.2 t) :
    secOp hg hp hq u u 0 = Real.sqrt (P*Q) • oneOp hg hp hq u := by
  have e (t r : ℝ) : coeff (amplitude P Q) u u 0 t r =
      Real.sqrt (P*Q) * coeff (axis (amplitude P Q)) u u 0 t r := by
    simp only [coeff, axis, add_zero, amplitude, sample, Prod.fst_zero, Prod.snd_zero,
      d_m_diag, axis_power hp (hu t).1, axis_power hq (hu (t-r)).2,
      Real.sqrt_mul (zero_le_one.trans hp), Real.sqrt_mul (zero_le_one.trans hq)]
    ring
  ext x : 1
  apply Lp.ext
  filter_upwards [family_lag hg (amplitude_cont hp hq) u u 0 x,
    family_lag hg (axis_cont (amplitude_cont hp hq)) u u 0 x,
    Lp.coeFn_smul (Real.sqrt (P*Q)) (oneOp hg hp hq u x)] with t h₁ h₂ hs
  change secOp hg hp hq u u 0 x t = (Real.sqrt (P*Q) • oneOp hg hp hq u x : H) t
  rw [hs,Pi.smul_apply,smul_eq_mul]
  unfold secOp oneOp single
  rw [h₁.2,h₂.2,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp only; rw [e,mul_assoc]

end SpectrumLimit

/-! ## Canonical representatives at the origin

The equations and the scale relation in the core only see positive
radii. The value at zero must therefore be assigned explicitly.
-/
section Centers

variable {π : Parameters}

/-- The fast-side upper estimate in cylindrical variables. -/
def Fast (a : ℝ) (X : Profile) : Prop :=
  ∃ C, ∀ᶠ t in atBot, cylinder a X t ≤ C * Real.exp (a*t)

def OriginBounds (z : Solution π) : Prop :=
  (π.A < π.B * π.Q → Fast π.A z.X) ∧ (π.B < π.A * π.P → Fast π.B z.Y)

theorem fast_side (π : Parameters) : π.A < π.B * π.Q ∨ π.B < π.A * π.P := by
  rcases lt_or_ge π.A (π.B * π.Q) with h|h
  · exact .inl h
  right
  calc
    π.B < π.B * (π.P * π.Q) := lt_mul_of_one_lt_right π.b π.pq
    _ = (π.B * π.Q) * π.P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (zero_le_one.trans π.p)

def fill (X : Profile) : Profile := Function.update X 0 (sSup (X '' Ioi 0))

theorem fill_pos {X : Profile} {r : ℝ} (hr : 0 < r) : fill X r = X r :=
  Function.update_of_ne hr.ne' _ _

theorem center_of_fast {X : Profile} {a : ℝ} (hx : Decreasing X) (he : Fast a X) :
    Center (fill X) := by
  obtain ⟨C,hC⟩ := he
  obtain ⟨t,ht⟩ := eventually_atBot.mp hC
  have hh (r : ℝ) (hr : 0 < r) (hle : r ≤ Real.exp t) : X r ≤ C := by
    have h := ht (Real.log r) ((Real.log_le_iff_le_exp hr).mpr hle)
    rw [cylinder, Real.exp_log hr, mul_comm C] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos _)
  have hb : BddAbove (X '' Ioi 0) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    rcases le_total r (Real.exp t) with h|h
    · exact hh r hr h
    · exact (hx.2 (Real.exp_pos t) hr h).trans (hh _ (Real.exp_pos t) le_rfl)
  have h₀ : fill X 0 = sSup (X '' Ioi 0) := Function.update_self _ _ _
  have ne : (X '' Ioi 0).Nonempty := ⟨X 1, mem_image_of_mem X (show (1:ℝ) ∈ Ioi 0 by norm_num)⟩
  rw [Center, h₀]
  refine ⟨(hx.1 1 zero_lt_one).trans_le (le_csSup hb (mem_image_of_mem X (show (1:ℝ) ∈ Ioi 0 by norm_num))),
    tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b h
    obtain ⟨_,⟨r,hr,rfl⟩,hb'⟩ := exists_lt_of_lt_csSup ne h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < r from hr))] with x hx' hl
    rw [fill_pos hx']
    exact hb'.trans_le (hx.2 hx' hr (le_of_lt hl))
  · intro b h
    filter_upwards [self_mem_nhdsWithin] with x hx'
    rw [fill_pos hx']
    exact (le_csSup hb (mem_image_of_mem X hx')).trans_lt h

private theorem shift_update (X : Profile) (a h u : ℝ) {r : ℝ} (hr : r ≠ 0) :
    dilate a h (Function.update X 0 u) r = dilate a h X r := by
  unfold dilate
  rw [Function.update_of_ne (mul_ne_zero (Real.exp_pos h).ne' hr)]

private theorem fill_energy (u : ℝ) {μ : Measure ℝ} {X : Profile} {β m a h : ℝ}
    (he : Energy μ β m (dilate a h X)) : Energy μ β m (dilate a h (Function.update X 0 u)) := by
  constructor
  · apply measurable_of_measurable_on_compl_singleton 0
    have heq : {r : ℝ | r ≠ 0}.domRestrict (physical β (dilate a h (Function.update X 0 u))) =
        {r : ℝ | r ≠ 0}.domRestrict (physical β (dilate a h X)) := by
      ext r
      exact congrArg (factor β r * ·) (shift_update X a h u r.property)
    rw [heq]
    exact he.1.comp measurable_subtype_coe
  · refine he.2.congr_fun ?_ measurableSet_Ioi
    intro r hr
    simp only [physical, shift_update X a h u (show 0 < r from hr).ne']

private theorem fill_equation (u v : ℝ) {T : RadialKernel} {X Y : Profile} {β m a b h : ℝ}
    (he : Equation T (source β m (dilate b h Y)) (dilate a h X)) :
    Equation T (source β m (dilate b h (Function.update Y 0 v))) (dilate a h (Function.update X 0 u)) := by
  intro r hr
  have eq : EqOn (fun t => T.K r t * source β m (dilate b h Y) t)
      (fun t => T.K r t * source β m (dilate b h (Function.update Y 0 v)) t) (Ioi 0) := by
    intro t ht
    simp only [source, physical, shift_update Y b h v (show 0 < t from ht).ne']
  rw [shift_update X a h u hr.ne']
  exact ⟨(he r hr).1.congr_fun eq measurableSet_Ioi,
    (he r hr).2.trans (setIntegral_congr_fun measurableSet_Ioi eq)⟩

private theorem decreasing_fill (u : ℝ) {X : Profile} (hx : Decreasing X) : Decreasing (Function.update X 0 u) := by
  refine ⟨fun r h => by rw [Function.update_of_ne h.ne']; exact hx.1 _ h, ?_⟩
  intro r hr s hs h
  rw [Function.update_of_ne (show 0 < r from hr).ne',Function.update_of_ne (show 0 < s from hs).ne']
  exact hx.2 hr hs h

/-- This replacement alters only the two values at radius zero. -/
def atOrigin (z : Solution π) (u v : ℝ) : Solution π where
  X := Function.update z.X 0 u
  Y := Function.update z.Y 0 v
  x := decreasing_fill u z.x
  y := decreasing_fill v z.y
  eqX h := fill_equation u v (z.eqX h)
  eqY h := fill_equation v u (z.eqY h)
  energyX h := fill_energy u (z.energyX h)
  energyY h := fill_energy v (z.energyY h)
  bot := z.bot.congr' (Eventually.of_forall fun t => by
    simp [cylinder])
  top := z.top.congr' (Eventually.of_forall fun t => by
    simp [cylinder])

/-- The core equations impose no condition on either center value. -/
theorem raw_center_obstruction (z w : Solution π) : ¬ FiniteCenter (atOrigin z 0 0) w := by
  rintro (⟨⟨h,_⟩,_⟩|⟨⟨h,_⟩,_⟩) <;> simp [atOrigin] at h

def canonical (z : Solution π) : Solution π :=
  atOrigin z (sSup (z.X '' Ioi 0)) (sSup (z.Y '' Ioi 0))

theorem canonical_scale (z w : Solution π) (h : ℝ) :
    SameScale (canonical z) (canonical w) h ↔ SameScale z w h := by
  have eq (X Y : Profile) (a : ℝ) :
      EqOn (dilate a h (fill Y)) (fill X) (Ioi 0) ↔ EqOn (dilate a h Y) X (Ioi 0) := by
    unfold EqOn
    apply forall_congr'
    intro r
    exact forall_congr' fun hr => by
      rw [fill_pos hr]
      unfold fill
      rw [shift_update _ _ _ _ (show 0 < r from hr).ne']
  exact and_congr (eq _ _ _) (eq _ _ _)

theorem finiteCenter {z w : Solution π} (hz : OriginBounds z) (hw : OriginBounds w) :
    FiniteCenter (canonical z) (canonical w) := by
  rcases fast_side π with h|h
  · exact .inl ⟨center_of_fast z.x (hz.1 h),center_of_fast w.x (hw.1 h)⟩
  · exact .inr ⟨center_of_fast z.y (hz.2 h),center_of_fast w.y (hw.2 h)⟩

end Centers

/-! ## Physical radius and normalization of the two nonzero vectors -/

abbrev base (T : RadialKernel) := T.μ.restrict (Ioi 0)
abbrev Space (T : RadialKernel) := Riesz.L2 (base T)
abbrev Map (T : RadialKernel) := Space T →L[ℝ] Space T

def wk (T : RadialKernel) (D E : Profile) (r t : ℝ) :=
  Real.sqrt (D r) * (T.K r t * Real.sqrt (E t))

section Physical

variable {π : Parameters} {z w : Solution π} {h : ℝ} {T : RadialKernel}

private theorem singular_apply {D E f g : Profile} {J : Map T} {x y : Space T}
    (hj : Riesz.Represents J (wk T D E)) (he : SingularEq T D E f g)
    (hx : x =ᵐ[base T] f) (hy : y =ᵐ[base T] g) : J y = x := by
  apply Lp.ext
  filter_upwards [hj y, hx, ae_restrict_mem measurableSet_Ioi] with r hr hx' hp
  rw [hr.2, hx', he r hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  simp only [wk, ht,mul_assoc]

private theorem eq_zero_of_ae {D E f g : Profile} (he : SingularEq T D E f g)
    (hg : g =ᵐ[base T] 0) : EqOn f 0 (Ioi 0) := by
  intro r hr
  rw [he _ hr]
  have hz : (fun t => T.K r t * (Real.sqrt (E t) * g t)) =ᵐ[base T] 0 := by
    filter_upwards [hg] with t ht
    simp [ht]
  rw [integral_congr_ae hz]
  simp

/-- A pointwise nonzero pair cannot disappear on passing to either L²
class. The integral equations at every positive radius are crucial here. -/
theorem unit_nonzero (hu : UnitPair z w h) :
    ¬ leftVec z w h =ᵐ[base π.T] 0 ∧ ¬ rightVec z w h =ᵐ[base π.T] 0 := by
  have lift {f : Profile} (hf : EqOn f 0 (Ioi 0)) : f =ᵐ[base π.T] 0 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hr => hf hr
  constructor
  · intro e
    have hr := eq_zero_of_ae hu.right e
    exact hu.nonzero ⟨eq_zero_of_ae hu.left (lift hr),hr⟩
  · intro e
    have hl := eq_zero_of_ae hu.left e
    exact hu.nonzero ⟨hl,eq_zero_of_ae hu.right (lift hl)⟩

/-- The two differences before multiplication by square roots. -/
def dx (z w : Solution π) (h : ℝ) := dilate π.A h w.X - z.X
def dy (z w : Solution π) (h : ℝ) := dilate π.B h w.Y - z.Y

structure Regular (z : Solution π) : Prop where
  cx : ContinuousOn z.X (Ioi 0)
  cy : ContinuousOn z.Y (Ioi 0)
  ybot : Tendsto (cylinder π.B z.Y) atBot (𝓝 0)
  ytop : Tendsto (cylinder π.B z.Y) atTop (𝓝 0)

private theorem dilate_cont {X : Profile} (hx : ContinuousOn X (Ioi 0)) (a h : ℝ) :
    ContinuousOn (dilate a h X) (Ioi 0) :=
  continuousOn_const.mul (hx.comp (continuousOn_const.mul continuousOn_id)
    (fun _ hr => mul_pos (Real.exp_pos _) hr))

private theorem weight_cont {X Y : Profile} {m : ℝ} (hm : 1 ≤ m) (β : ℝ)
    (hx : ContinuousOn X (Ioi 0)) (hy : ContinuousOn Y (Ioi 0)) :
    ContinuousOn (multiplier β m X Y) (Ioi 0) := by
  have f : ContinuousOn (factor β) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ h => .inl (show (0 : ℝ) < _ from h).ne'
  exact (f.pow 2).mul ((power_cont hm).comp_continuousOn ((f.mul hx).prodMk (f.mul hy)))

/-- Actual singular vectors in physical L². Their norm is not fixed by
the definition of UnitPair. -/
theorem physical_pair (hz : Regular z) (hw : Regular w) (hu : UnitPair z w h)
    {J : Map π.T} (hj : Riesz.Represents J (wk π.T (leftWeight z w h) (rightWeight z w h)))
    (ht : Riesz.Represents (J†) (wk π.T (rightWeight z w h) (leftWeight z w h))) :
    ∃ x y : Space π.T, x ≠ 0 ∧ y ≠ 0 ∧ J y = x ∧ (J†) x = y ∧
      x =ᵐ[base π.T] leftVec z w h ∧ y =ᵐ[base π.T] rightVec z w h := by
  have cx := dilate_cont hw.cx π.A h
  have cy := dilate_cont hw.cy π.B h
  have cl : ContinuousOn (leftVec z w h) (Ioi 0) :=
    (weight_cont π.p π.β cx hz.cx).sqrt.mul (cx.sub hz.cx)
  have cr : ContinuousOn (rightVec z w h) (Ioi 0) :=
    (weight_cont π.q π.γ cy hz.cy).sqrt.mul (cy.sub hz.cy)
  have ml : MemLp (leftVec z w h) 2 (base π.T) :=
    (memLp_two_iff_integrable_sq (cl.aestronglyMeasurable measurableSet_Ioi)).mpr hu.left_energy
  have mr : MemLp (rightVec z w h) 2 (base π.T) :=
    (memLp_two_iff_integrable_sq (cr.aestronglyMeasurable measurableSet_Ioi)).mpr hu.right_energy
  have nz {f : Profile} (mf : MemLp f 2 (base π.T)) (hf : ¬ f =ᵐ[base π.T] 0) :
      mf.toLp f ≠ 0 := by
    intro e
    have he := mf.coeFn_toLp
    rw [e] at he
    exact hf (he.symm.trans (Lp.coeFn_zero _ _ _))
  exact ⟨ml.toLp _,mr.toLp _,nz ml (unit_nonzero hu).1,nz mr (unit_nonzero hu).2,
    singular_apply hj hu.left ml.coeFn_toLp mr.coeFn_toLp,
    singular_apply ht hu.right mr.coeFn_toLp ml.coeFn_toLp,ml.coeFn_toLp,mr.coeFn_toLp⟩

/-- Normalize *after* dividing by the ground state. The positive norm
factor belongs to the potential, keeping the physical difference fixed. -/
def normalize {D : RadialData} {p : ℝ} {d g : Profile}
    (x : Riesz.L2 D.μ) (hx : x ≠ 0) (he : x = p • D.C ((D.C†) x))
    (hg : Decreasing g) (hc : ∀ᵐ r ∂D.μ, d r = g r * x r)
    (hd : ContinuousOn d (Ioi 0)) : SecantMode D p d := by
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,fun r => g r * ‖x‖,?_,?_,?_,?_,hd⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · rw [map_smul, map_smul, smul_comm p, ← he]
  · exact ⟨fun r h => mul_pos (hg.1 _ h) hp,
      fun _ hr _ hs h => mul_le_mul_of_nonneg_right (hg.2 hr hs h) hp.le⟩
  · filter_upwards [hc,Lp.coeFn_smul ‖x‖⁻¹ x] with r hr he'
    rw [hr, he', Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hp.ne']

end Physical

/-! ## The ground-state change of measure

The base measure, spherical kernel and positive-radius geometry are not
specified by Secant.Parameters. We isolate these data here. The two
normalized probability operators and their joint laws are constructed,
not fields of the physical realization.
-/

structure RadialBase (T : RadialKernel) where
  atom : NullSingletonClass (base T)
  symm : ∀ x y, T.K x y = T.K y x
  full : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < base T (Ioo a b)
  measurable : Measurable (Function.uncurry T.K)
  mean : SphericalMean
  mass : ℝ
  pos : 0 < mass
  left : ∀ x y, 0 < x → x < y → T.K x y = mass * mean.value x y
  right : ∀ x y, 0 < x → x < y → T.K y x = mass * mean.value x y

def root (W X : Profile) (r : ℝ) := Real.sqrt (W r) * X r
def density (W X : Profile) (r : ℝ) := ENNReal.ofReal (root W X r ^ 2)
def tilted (T : RadialKernel) (W X : Profile) := (base T).withDensity (density W X)

/-- Weight transport is the shared L² multiplication isometry of track 05.
Only its action on equivalence classes is used. -/
structure Ground (T : RadialKernel) (W : Profile) where
  X : Profile
  measurable : Measurable X
  pos : ∀ r, 0 < r → 0 < X r
  strict : StrictAntiOn X (Ioi 0)
  prob : IsProbabilityMeasure (tilted T W X)
  U : Riesz.L2 (tilted T W X) ≃ₗᵢ[ℝ] Space T
  mul : ∀ f, ∀ᵐ r ∂base T, U f r = root W X r * f r

section GroundChange
variable {T : RadialKernel} {W V : Profile}

abbrev Ground.μ (g : Ground T W) := tilted T W g.X

theorem Ground.ac (g : Ground T W) : g.μ ≪ base T :=
  withDensity_absolutelyContinuous _ _

theorem Ground.full (g : Ground T W) (r : RadialBase T)
    (hw : Decreasing W) (hc : ContinuousOn W (Ioi 0)) :
    ∀ a b : ℝ, 0 ≤ a → a < b → 0 < g.μ (Ioo a b) := by
  have hd : AEMeasurable (density W g.X) (base T) :=
    (((hc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.sqrt.mul
      g.measurable.aemeasurable).pow_const 2).ennreal_ofReal
  have e : base T ≪ g.μ := by
    refine withDensity_absolutelyContinuous' hd ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos
      (mul_pos (Real.sqrt_pos.mpr (hw.1 x hx)) (g.pos x hx)))).ne'
  intro a b ha hb
  exact pos_iff_ne_zero.mpr fun h => (r.full a b ha hb).ne' (e h)

def normalizedKernel (g : Ground T W) (k : Ground T V) (s x y : ℝ) :=
  T.K x y / (s * g.X x * k.X y)

def conjugated (g : Ground T W) (k : Ground T V) (s : ℝ) (J : Map T) :
    Riesz.L2 k.μ →L[ℝ] Riesz.L2 g.μ :=
  s⁻¹ • ((g.U.symm : Space T →L[ℝ] Riesz.L2 g.μ) ∘L J ∘L
    (k.U : Riesz.L2 k.μ →L[ℝ] Space T))

theorem conjugated_adjoint (g : Ground T W) (k : Ground T V) (s : ℝ) (J : Map T) :
    (conjugated g k s J)† = conjugated k g s (J†) := by
  unfold conjugated
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.adjoint_eq_symm, ContinuousLinearMap.comp_assoc]
  rfl

theorem intertwine (g : Ground T W) (k : Ground T V) {s : ℝ} (hs : 0 < s)
    (J : Map T) (f : Riesz.L2 k.μ) :
    J (k.U f) = g.U (s • conjugated g k s J f) := by
  change _ = g.U (s • s⁻¹ • g.U.symm (J (k.U f)))
  rw [smul_inv_smul₀ hs.ne', g.U.apply_symm_apply]

/-- Dividing the weighted operator by its ground state produces the
conditional kernel, including a.e. integrability for every L² input. -/
theorem conjugated_repr (g : Ground T W) (k : Ground T V)
    (hw : Decreasing W) (hv : ContinuousOn V (Ioi 0))
    {s : ℝ} (hs : 0 < s) {J : Map T} (hj : Riesz.Represents J (wk T W V)) :
    Riesz.Represents (conjugated g k s J) (normalizedKernel g k s) := by
  have hd : AEMeasurable (density V k.X) (base T) :=
    (((hv.aestronglyMeasurable measurableSet_Ioi).aemeasurable.sqrt.mul
      k.measurable.aemeasurable).pow_const 2).ennreal_ofReal
  have ht : ∀ᵐ r ∂base T, density V k.X r < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  intro f
  apply Filter.Eventually.filter_mono g.ac.ae_le
  let F := conjugated g k s J f
  filter_upwards [hj (k.U f), g.mul F,
    Lp.coeFn_smul s (g.U F),
    ae_restrict_mem measurableSet_Ioi] with x hx hu hF hp
  have hX := g.pos x hp
  have hD := Real.sqrt_pos.mpr (hw.1 x hp)
  let a := s * root W g.X x
  have ha : 0 < a := mul_pos hs (mul_pos hD hX)
  let b (y : ℝ) := wk T W V x y * k.U f y
  let c (y : ℝ) := normalizedKernel g k s x y * f y
  have eq : (fun y => (density V k.X y).toReal • c y) =ᵐ[base T] fun y => a⁻¹ * b y := by
    filter_upwards [k.mul f, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hY := k.pos y hy'
    simp only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,c,b,a,
      wk,normalizedKernel,root,hy]
    field_simp
  constructor
  · exact (integrable_withDensity_iff_integrable_smul₀' hd ht).mpr
      ((hx.1.const_mul _).congr eq.symm)
  · change F x = ∫ y, c y ∂(base T).withDensity (density V k.X)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd ht,integral_congr_ae eq,
      integral_const_mul]
    change F x = a⁻¹ * ∫ y, wk T W V x y * k.U f y ∂base T
    rw [← hx.2, intertwine g k hs, map_smul]
    change F x = a⁻¹ * (s • g.U F : Space T) x
    rw [hF,Pi.smul_apply,smul_eq_mul,hu]
    unfold a root
    field_simp

end GroundChange

section PrincipalPair

variable {T : RadialKernel} {W V : Profile} {J : Map T}

def Ground.one (g : Ground T W) := @Riesz.unitFn g.μ g.prob

/-- The physical top pair. Its scale is identified below with the true
norm. No spectral ordering or separation is assumed. -/
structure PrincipalPair (J : Map T) (W V : Profile) where
  g : Ground T W
  k : Ground T V
  s : ℝ
  positive : 0 < s
  left : J (k.U k.one) = s • g.U g.one
  right : (J†) (g.U g.one) = s • k.U k.one

def PrincipalPair.flip (p : PrincipalPair J W V) : PrincipalPair (J†) V W :=
  ⟨p.k,p.g,p.s,p.positive,p.right,by rw [ContinuousLinearMap.adjoint_adjoint]; exact p.left⟩

private theorem row_law {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ → ℝ → ℝ} {C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ}
    (hr : Riesz.Represents C K) (he : C (Riesz.unitFn ν) = Riesz.unitFn μ) :
    ∀ᵐ x ∂μ, Hardy.Marginal ν (K x) := by
  filter_upwards [hr (Riesz.unitFn ν), Riesz.unit_ae (μ := μ)] with x hx h
  have e : (fun y => K x y * Riesz.unitFn ν y) =ᵐ[ν] K x := by
    filter_upwards [Riesz.unit_ae (μ := ν)] with y hy
    rw [hy,mul_one]
  refine ⟨hx.1.congr e,?_⟩
  rw [← integral_congr_ae e,← hx.2, he, h]

private theorem top_row (p : PrincipalPair J W V) (hw : Decreasing W)
    (hv : ContinuousOn V (Ioi 0)) (hj : Riesz.Represents J (wk T W V)) :
    ∀ᵐ x ∂p.g.μ, Hardy.Marginal p.k.μ (normalizedKernel p.g p.k p.s x) := by
  let _ := p.g.prob
  let _ := p.k.prob
  apply row_law (conjugated_repr p.g p.k hw hv p.positive hj)
  change p.s⁻¹ • p.g.U.symm (J (p.k.U p.k.one)) = p.g.one
  rw [p.left,map_smul,p.g.U.symm_apply_apply,inv_smul_smul₀ p.positive.ne']

private theorem normalized_swap (d : RadialBase T) (p : PrincipalPair J W V) :
    normalizedKernel p.k p.g p.s = Function.swap (normalizedKernel p.g p.k p.s) := by
  funext y x
  simp only [normalizedKernel,Function.swap]
  rw [d.symm y x, mul_right_comm p.s]

private theorem normalized_triangles (d : RadialBase T) (p : PrincipalPair J W V) :
    Nonempty (Triangles (normalizedKernel p.g p.k p.s)) := by
  refine ⟨⟨d.mean,d.mass / p.s,p.g.X,p.k.X,div_pos d.pos p.positive,
    p.g.pos,p.k.pos,p.g.strict,p.k.strict,?_,?_⟩⟩
  · intro x y hx hy
    rw [normalizedKernel,d.left x y hx hy]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro x y hx hy
    rw [normalizedKernel,d.right x y hx hy]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private theorem ground_pos (d : RadialBase T) (p : PrincipalPair J W V) :
    ∀ᵐ x ∂p.g.μ, ∀ᵐ y ∂p.k.μ, 0 < normalizedKernel p.g p.k p.s x y := by
  let _ := d.atom
  apply Filter.Eventually.filter_mono p.g.ac.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  apply Filter.Eventually.filter_mono p.k.ac.ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi, (base T).ae_ne x] with y hy hne
  apply div_pos _ (mul_pos (mul_pos p.positive (p.g.pos _ hx)) (p.k.pos _ hy))
  rcases lt_or_gt_of_ne hne with h|h
  · rw [d.right _ _ hy h]; exact mul_pos d.pos (d.mean.pos ⟨hy,h⟩)
  · rw [d.left _ _ hx h]; exact mul_pos d.pos (d.mean.pos ⟨hx,h⟩)

/-- Normalization from raw physical integral operators. The marginal
identities use the two top equations, including the transposed one. -/
def radial (d : RadialBase T) (p : PrincipalPair J W V)
    (hw : Decreasing W) (hv : Decreasing V)
    (cw : ContinuousOn W (Ioi 0)) (cv : ContinuousOn V (Ioi 0))
    (hc : IsCompactOperator J)
    (hj : Riesz.Represents J (wk T W V))
    (ht : Riesz.Represents (J†) (wk T V W)) : RadialData := by
  let _ := d.atom
  let _ := p.g.prob
  let _ := p.k.prob
  have hm : Measurable (Function.uncurry (normalizedKernel p.g p.k p.s)) :=
    d.measurable.div ((measurable_const.mul (p.g.measurable.comp measurable_fst)).mul
      (p.k.measurable.comp measurable_snd))
  have row := top_row p hw cv hj
  have col := top_row p.flip hv cw ht
  change ∀ᵐ y ∂p.k.μ, Hardy.Marginal p.g.μ (normalizedKernel p.k p.g p.s y) at col
  rw [normalized_swap d p] at col
  refine ⟨p.g.μ,p.k.μ,p.g.prob,p.k.prob,?_,?_,?_,?_,p.g.full d hw cw,p.k.full d hv cv,
    normalizedKernel p.g p.k p.s,⟨?_,row,col⟩,Or.inl (normalized_triangles d p),
    conjugated p.g p.k p.s J,hm,?_,conjugated_repr p.g p.k hw cv p.positive hj⟩
  · exact inferInstanceAs (NullSingletonClass ((base T).withDensity _))
  · exact inferInstanceAs (NullSingletonClass ((base T).withDensity _))
  · exact (ae_restrict_mem measurableSet_Ioi).filter_mono p.g.ac.ae_le
  · exact (ae_restrict_mem measurableSet_Ioi).filter_mono p.k.ac.ae_le
  · refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨row.mono fun _ h => h.1, (integrable_const (1:ℝ)).congr ?_⟩
    filter_upwards [row,ground_pos d p] with x hx hp
    refine hx.2.symm.trans (integral_congr_ae ?_)
    filter_upwards [hp] with y hy
    exact (Real.norm_of_nonneg hy.le).symm
  · exact ((hc.comp_clm (p.k.U : Riesz.L2 p.k.μ →L[ℝ] Space T)).clm_comp
      (p.g.U.symm : Space T →L[ℝ] Riesz.L2 p.g.μ)).smul p.s⁻¹

end PrincipalPair

/-! ## Moving from a physical realization to a tracked operator -/

section Native
variable {π : Parameters} {T : RadialKernel} {W V : Profile} {L : Op}

/-- Input at one shift. The two kernel representations and the change
to log radius refer to the same physical map. -/
structure Native (T : RadialKernel) (W V : Profile) (L : Op) where
  J : Map T
  logRadius : Space T ≃ₗᵢ[ℝ] H
  change : ∀ x, L (logRadius x) = logRadius (J x)
  compact : IsCompactOperator J
  repr : Riesz.Represents J (wk T W V)
  reprAdj : Riesz.Represents (J†) (wk T V W)
  top : PrincipalPair J W V

/-- The value of a normalized physical mode can be read off in the
original coordinates before division by the ground state. -/
private theorem coord {g : Ground T W} {x : Space T} {d : Profile}
    (hw : Decreasing W) (hx : ∀ᵐ r ∂base T, x r = Real.sqrt (W r) * d r) :
    ∀ᵐ r ∂g.μ, d r = g.X r * g.U.symm x r := by
  apply Filter.Eventually.filter_mono g.ac.ae_le
  have e := g.mul (g.U.symm x)
  rw [g.U.apply_symm_apply] at e
  filter_upwards [hx,e,ae_restrict_mem measurableSet_Ioi] with r hr he hp
  rw [hr,root,mul_assoc] at he
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hw.1 _ hp)).ne' he

private theorem gram_pull {g : Ground T W} {k : Ground T V} {s : ℝ} (hs : 0 < s)
    {J : Map T} {x : Space T} (hx : J ((J†) x) = x) :
    g.U.symm x = s ^ 2 • conjugated g k s J (((conjugated g k s J)†) (g.U.symm x)) := by
  rw [conjugated_adjoint]
  change _ = s ^ 2 • s⁻¹ • g.U.symm (J (k.U (s⁻¹ • k.U.symm ((J†) (g.U (g.U.symm x))))))
  rw [g.U.apply_symm_apply, map_smul,k.U.apply_symm_apply,map_smul,hx,map_smul,
    smul_smul, smul_smul, show s^2 * s⁻¹ * s⁻¹ = 1 by field_simp,one_smul]

variable {z w : Solution π} {h : ℝ}

/-- An operator with the prescribed two physical secant weights. -/
structure Slice (z w : Solution π) (h : ℝ) (L : Op) extends
    Native π.T (leftWeight z w h) (rightWeight z w h) L where
  data : RadialBase π.T
  rz : Regular z
  rw' : Regular w

namespace Slice
variable (a : Slice z w h L)

include a in
private theorem cx : ContinuousOn (leftWeight z w h) (Ioi 0) :=
  weight_cont π.p π.β (dilate_cont a.rw'.cx π.A h) a.rz.cx

include a in
private theorem cy : ContinuousOn (rightWeight z w h) (Ioi 0) :=
  weight_cont π.q π.γ (dilate_cont a.rw'.cy π.B h) a.rz.cy

def left : RadialData :=
  radial a.data a.top (weights z w h).1 (weights z w h).2 a.cx a.cy a.compact a.repr a.reprAdj

def right : RadialData :=
  radial a.data a.top.flip (weights z w h).2 (weights z w h).1 a.cy a.cx
    ((IsCompactOperator.adjoint_iff a.J).mpr a.compact) a.reprAdj
    (by rw [ContinuousLinearMap.adjoint_adjoint]; exact a.repr)

theorem adjoint : a.right.C = (a.left.C)† :=
  (conjugated_adjoint a.top.g a.top.k a.top.s a.J).symm

theorem transpose : a.right.second = a.left.second := by
  have e : ‖a.right.T‖ = ‖a.left.T‖ := by
    rw [← (radial_values a.right).1, ← (radial_values a.left).1,
      adjoint_values,adjoint_values, a.adjoint]
    exact congrArg NNReal.toReal (adjoint_values a.left.C 1)
  exact congrArg (· ^ 2) e

def inMap := a.top.k.U.trans a.logRadius
def outMap := a.top.g.U.trans a.logRadius

theorem transport (x : Riesz.L2 a.left.ν) :
    L (a.inMap x) = a.outMap (a.top.s • a.left.C x) := by
  change L (a.logRadius (a.top.k.U x)) = _
  exact (a.change _).trans (congrArg a.logRadius
    (intertwine a.top.g a.top.k a.top.positive a.J x))

theorem values (n : ℕ) :
    (L.singularValue n : ℝ) = a.top.s * (a.left.C.singularValue n : ℝ) := by
  have e := isometric_values (A := a.top.s • a.left.C) (B := L)
    a.inMap a.outMap a.transport n
  rw [e, ContinuousLinearMap.singularValue_smul,NNReal.coe_mul,
    coe_nnnorm,Real.norm_of_nonneg a.top.positive.le]

theorem tracked :
    ((L.singularValue 0 : ℝ) = a.top.s) ∧
    ((L.singularValue 1 : ℝ) = a.top.s * ‖a.left.T‖) ∧
    ((L.singularValue 2 : ℝ) = a.top.s * a.left.nextNorm) := by
  obtain ⟨b,c⟩ := radial_values a.left
  rw [adjoint_values] at b c
  rw [a.values, a.values, a.values, b, c, ContinuousLinearMap.singularValue_zero,
    coe_nnnorm, a.left.normalized,mul_one]
  exact ⟨rfl,rfl,rfl⟩

/-- Both physical singular vectors, divided by their respective positive
ground states. Positivity at a single radius supplies the majorant in
the core's SecantMode.second. -/
theorem modes (hu : UnitPair z w h) :
    Nonempty (SecantMode a.left (a.top.s ^ 2) (dx z w h) ×
      SecantMode a.right (a.top.s ^ 2) (dy z w h)) := by
  obtain ⟨x,y,hx,hy,hl,hr,ex,ey⟩ :=
    physical_pair a.rz a.rw' hu a.repr a.reprAdj
  have nex : a.top.g.U.symm x ≠ 0 := by simpa using hx
  have ney : a.top.k.U.symm y ≠ 0 := by simpa using hy
  refine ⟨normalize (D := a.left) (a.top.g.U.symm x) nex ?_
      ⟨a.top.g.pos,a.top.g.strict.antitoneOn⟩ (coord (g := a.top.g) (d := dx z w h)
        (weights z w h).1 ex) ((dilate_cont a.rw'.cx π.A h).sub a.rz.cx),
    normalize (D := a.right) (a.top.k.U.symm y) ney ?_
      ⟨a.top.k.pos,a.top.k.strict.antitoneOn⟩ (coord (g := a.top.k) (d := dy z w h)
        (weights z w h).2 ey) ((dilate_cont a.rw'.cy π.B h).sub a.rz.cy)⟩
  · exact gram_pull (g := a.top.g) (k := a.top.k) (J := a.J)
      a.top.positive (by rw [hr,hl])
  · exact gram_pull (g := a.top.k) (k := a.top.g) (J := a.J†)
      a.top.positive (by rw [ContinuousLinearMap.adjoint_adjoint,hl,hr])

end Slice
end Native

section Self

variable {π : Parameters} {z : Solution π} {L : Op}

private theorem diagonal_source {X : Profile} {m β r : ℝ}
    (hx : Decreasing X) (hb : 0 ≤ β) (hr : 0 < r) :
    multiplier β m X X r * X r = m * source β m X r := by
  have hp := (hx.phys hb).1 _ hr
  rw [multiplier,d_m_diag,source, Real.rpow_sub_one hp.ne']
  have hn := hx.1 r hr
  have hf : 0 < factor β r := Real.rpow_pos_of_pos hr _
  unfold physical at *
  field_simp

private theorem diag_mem {X : Profile} {μ : Measure ℝ} {m β : ℝ}
    (hm : 1 ≤ m) (hb : 0 ≤ β) (hx : Decreasing X)
    (hc : ContinuousOn X (Ioi 0)) (he : Energy μ β m X) :
    MemLp (root (multiplier β m X X) X) 2 (μ.restrict (Ioi 0)) := by
  have c : ContinuousOn (root (multiplier β m X X) X) (Ioi 0) :=
    (weight_cont hm β hc hc).sqrt.mul hc
  apply (memLp_two_iff_integrable_sq (c.aestronglyMeasurable measurableSet_Ioi)).mpr
  apply (he.2.const_mul m).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp := (hx.phys hb).1 _ hr
  have hq := (multiplier_decreasing hm hb hx hx).1 _ hr
  rw [root, mul_pow, Real.sq_sqrt hq.le, sq, ← mul_assoc,
    diagonal_source hx hb hr, Real.rpow_add_one hp.ne',source]
  unfold physical
  ring

private theorem diag_apply {T : RadialKernel} {X Y D : Profile} {m β : ℝ}
    {x y : Space T} {J : Map T} (hm : 1 ≤ m) (hb : 0 ≤ β)
    (hy : Decreasing Y) (he : Equation T (source β m Y) X)
    (hx : x =ᵐ[base T] root D X)
    (hy' : y =ᵐ[base T] root (multiplier β m Y Y) Y)
    (hj : Riesz.Represents J (wk T D (multiplier β m Y Y))) :
    J y = m • x := by
  apply Lp.ext
  filter_upwards [hj y, hx, Lp.coeFn_smul m x, ae_restrict_mem measurableSet_Ioi]
    with r hJ hX hs hr
  rw [hJ.2, hs, Pi.smul_apply, smul_eq_mul, hX, root, (he r hr).2,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy',ae_restrict_mem measurableSet_Ioi] with t ht hp
  have hn := (multiplier_decreasing hm hb hy hy).1 t hp
  simp only [wk,ht,root]
  rw [mul_assoc, mul_assoc, ← mul_assoc (Real.sqrt (multiplier β m Y Y t)),
    Real.mul_self_sqrt hn.le, diagonal_source hy hb hp]
  ring

private theorem self_vectors (a : Slice z z 0 L) :
    ∃ (x y : Space π.T), (x =ᵐ[base π.T] root (leftWeight z z 0) z.X) ∧
      (y =ᵐ[base π.T] root (rightWeight z z 0) z.Y) ∧ a.J y = π.Q • x ∧
      (a.J†) x = π.P • y := by
  have wl : leftWeight z z 0 = multiplier π.β π.P z.X z.X := by simp [leftWeight]
  have wr : rightWeight z z 0 = multiplier π.γ π.Q z.Y z.Y := by simp [rightWeight]
  have ml : MemLp (root (leftWeight z z 0) z.X) 2 (base π.T) := by
    rw [wl]
    exact diag_mem π.p π.beta z.x a.rz.cx (by simpa using z.energyX 0)
  have mr : MemLp (root (rightWeight z z 0) z.Y) 2 (base π.T) := by
    rw [wr]
    exact diag_mem π.q π.gamma z.y a.rz.cy (by simpa using z.energyY 0)
  let x := ml.toLp _
  let y := mr.toLp _
  have ex : x =ᵐ[base π.T] root (leftWeight z z 0) z.X := ml.coeFn_toLp
  have ey : y =ᵐ[base π.T] root (rightWeight z z 0) z.Y := mr.coeFn_toLp
  have left : a.J y = π.Q • x :=
    diag_apply π.q π.gamma z.y (by simpa using z.eqX 0) ex
      (by rw [← wr]; exact ey) (by rw [← wr]; exact a.repr)
  have right : (a.J†) x = π.P • y :=
    diag_apply π.p π.beta z.x (by simpa using z.eqY 0) ey
      (by rw [← wl]; exact ex) (by rw [← wl]; exact a.reprAdj)
  exact ⟨x,y,ex,ey,left,right⟩

/-- A positive physical Gram vector fixes the scale of the top pair.
No assumption on the secant norm at zero is needed. -/
theorem self_normalization (a : Slice z z 0 L) : a.top.s ^ 2 = π.P * π.Q := by
  obtain ⟨x,y,ex,_,left,right⟩ := self_vectors a
  let g := a.top.g
  let _ := g.prob
  have pos : ∀ᵐ t ∂g.μ, 0 < g.U.symm x t := by
    have e := coord (g := g) (d := z.X) (weights z z 0).1 ex
    filter_upwards [e,(ae_restrict_mem measurableSet_Ioi).filter_mono g.ac.ae_le] with t ht hp
    exact pos_of_mul_pos_right ((z.x.1 t hp).trans_eq ht) (g.pos _ hp).le
  have nz : ⟪x,g.U g.one⟫ ≠ 0 := by
    have e := g.U.inner_map_map (g.U.symm x) g.one
    rw [g.U.apply_symm_apply] at e
    exact (e.trans (Riesz.unit_inner _)).trans_ne (Riesz.noncentered_of_pos pos)
  have e : ⟪a.J ((a.J†) x),g.U g.one⟫ = ⟪x,a.J ((a.J†) (g.U g.one))⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  rw [right, show (a.J†) (g.U g.one) = _ from a.top.right, map_smul, map_smul, left,
    a.top.left, real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right] at e
  exact mul_right_cancel₀ nz (by rw [sq]; linarith)

end Self

/-! ## Assembly on the initial fibre -/

section Assembly
variable {π : Parameters} {z w : Solution π} {G : Profile}

private def logProfile (a : ℝ) (X : Profile) (hx : ContinuousOn X (Ioi 0))
    (hl : Tendsto (cylinder a X) atBot (𝓝 0))
    (hr : Tendsto (cylinder a X) atTop (𝓝 0)) : C₀(ℝ,ℝ) where
  toFun := cylinder a X
  continuous_toFun := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hx.comp_continuous Real.continuous_exp (fun _ => Real.exp_pos _))
  zero_at_infty' := by rw [cocompact_eq_atBot_atTop]; exact tendsto_sup.mpr ⟨hl,hr⟩

def fields (hz : Regular z) : Fields :=
  (logProfile π.A z.X hz.cx z.bot z.top,logProfile π.B z.Y hz.cy hz.ybot hz.ytop)

theorem fields_pos (hz : Regular z) (t : ℝ) :
    0 < (fields hz).1 t ∧ 0 < (fields hz).2 t :=
  ⟨mul_pos (Real.exp_pos _) (z.x.1 _ (Real.exp_pos _)),
    mul_pos (Real.exp_pos _) (z.y.1 _ (Real.exp_pos _))⟩

private def movePeak {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : E →L[ℝ] F} {B : Op} {b : ℝ}
    (p : Peak A b) (U : E ≃ₗᵢ[ℝ] H) (V : F ≃ₗᵢ[ℝ] H)
    (he : ∀ x, B (U x) = V (A x)) : Peak B b := by
  refine ⟨U p.u,U p.v,⟨by rw [U.norm_map,p.top.unit],by rw [he,V.norm_map,p.top.size],?_⟩,
    p.lt,by rw [U.inner_map_map,p.orth],by rw [U.norm_map,p.unit],
    by rw [he,V.norm_map,p.size],?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := U.surjective x
    rw [he,he,U.inner_map_map,V.inner_map_map]
    exact p.top.orth y
  · intro x
    obtain ⟨y,rfl⟩ := U.surjective x
    rw [he,U.inner_map_map,V.norm_map,U.norm_map]
    exact p.bound y

variable {hg : Integrable G}

abbrev Sliding (hg : Integrable G) (hz : Regular z) (hw : Regular w) :=
  ∀ h : ℝ, Slice z w h (secOp hg π.p π.q (fields hz) (fields hw) h)

/-- Recover the unscaled single-profile operator directly from a
coalesced physical secant, including the exact leading value. -/
theorem single_transport {hz : Regular z} (a : Sliding hg hz hz)
    (x : Riesz.L2 (a 0).left.ν) :
    oneOp hg π.p π.q (fields hz) ((a 0).inMap x) =
      (a 0).outMap ((a 0).left.C x) := by
  have e := (a 0).transport x
  have hs : Real.sqrt (π.P * π.Q) = (a 0).top.s := by
    rw [← self_normalization (a 0),Real.sqrt_sq (a 0).top.positive.le]
  have he := (DFunLike.congr_fun (self_secant hg π.p π.q (fields_pos hz))
    ((a 0).inMap x)).symm.trans e
  rw [hs, smul_apply] at he
  let V : Riesz.L2 (a 0).left.μ ≃ₗᵢ[ℝ] H := (a 0).outMap
  exact smul_right_injective _ (a 0).top.positive.ne'
    (he.trans (map_smul V (a 0).top.s ((a 0).left.C x)))

theorem single_compact {hz : Regular z} (a : Sliding hg hz hz) :
    IsCompactOperator (oneOp hg π.p π.q (fields hz)) := by
  let U : Riesz.L2 (a 0).left.ν ≃ₗᵢ[ℝ] H := (a 0).inMap
  let V : Riesz.L2 (a 0).left.μ ≃ₗᵢ[ℝ] H := (a 0).outMap
  have e : oneOp hg π.p π.q (fields hz) =
      (V : Riesz.L2 (a 0).left.μ →L[ℝ] H) ∘L (a 0).left.C ∘L
        (U.symm : H →L[ℝ] Riesz.L2 (a 0).left.ν) := by
    ext x : 1
    have he := single_transport a (U.symm x)
    change oneOp hg π.p π.q (fields hz) (U (U.symm x)) = _ at he
    rw [U.apply_symm_apply] at he
    exact he
  rw [e]
  exact ((a 0).left.compactC.comp_clm
    (U.symm : H →L[ℝ] Riesz.L2 (a 0).left.ν)).clm_comp (V : Riesz.L2 (a 0).left.μ →L[ℝ] H)

def single_peak {hz : Regular z} (a : Sliding hg hz hz) :
    Peak (oneOp hg π.p π.q (fields hz)) ‖(a 0).right.T‖ := by
  have eq : ((a 0).right.C)† = (a 0).left.C :=
    (congrArg ContinuousLinearMap.adjoint (a 0).adjoint).trans
      (ContinuousLinearMap.adjoint_adjoint _)
  refine movePeak (radialPeak (a 0).right) (a 0).inMap (a 0).outMap ?_
  intro x
  exact (single_transport a x).trans (congrArg (a 0).outMap (DFunLike.congr_fun eq x).symm)

variable {hz : Regular z} {hw : Regular w}

/-- Continuous spectral tracking and splitting. All three families can
use unrelated choices of ground vectors at different shifts. -/
def operators (a : Sliding hg hz hw) (b : Sliding hg hz hz) (c : Sliding hg hw hw) :
    SecantOperators z w := by
  let F (n : ℕ) (h : ℝ) := ((secOp hg π.p π.q (fields hz) (fields hw) h).singularValue n : ℝ)
  have cont (n : ℕ) : Continuous (F n) := secant_continuous hg π.p π.q _ _ n
  have e₀ : F 0 = fun h => (a h).top.s := funext fun h => (a h).tracked.1
  have e₁ : F 1 = fun h => (a h).top.s * ‖(a h).left.T‖ :=
    funext fun h => (a h).tracked.2.1
  have e₂ : F 2 = fun h => (a h).top.s * (a h).left.nextNorm :=
    funext fun h => (a h).tracked.2.2
  refine ⟨fun h => (a h).left, fun h => (a h).right, fun h => (a h).transpose,
    fun h => (a h).top.s,fun h => (a h).top.positive, e₀ ▸ cont 0,e₁ ▸ cont 1,e₂ ▸ cont 2,
    fun h hu => (Classical.choice ((a h).modes hu)).1,
    fun h hu => (Classical.choice ((a h).modes hu)).2,
    (b 0).right,(c 0).right,?_⟩
  rw [← e₂]
  exact (split_limit hg π.p π.q π.pq (single_compact b) (single_compact c)
    (single_peak b) (single_peak c)).1

def spectrum (a : Sliding hg hz hw) (b : Sliding hg hz hz) (c : Sliding hg hw hw) :
    Secant.Spectrum z w :=
  (operators a b c).spectrum

def sliding (a : Sliding hg hz hw) (b : Sliding hg hz hz) (c : Sliding hg hw hw) :
    SlidingInput (spectrum a b c) :=
  (operators a b c).sliding

/-- Initial orbit classification, with the self-comparison norm discharged. -/
theorem classification (a : Sliding hg hz hw) (b : Sliding hg hz hz) (c : Sliding hg hw hw)
    (hc : FiniteCenter z w) :
    (∃ h, SameScale z w h) ∧ π.P * π.Q * (b 0).left.second = 1 ∧
    π.P * π.Q * (b 0).left.third < 1 :=
  (operators a b c).classification hc (operators b b b) (self_normalization (b 0))

theorem regular_canonical (hz : Regular z) : Regular (canonical z) := by
  have e : cylinder π.B (canonical z).Y = cylinder π.B z.Y := by
    ext t
    simp [cylinder,canonical,atOrigin]
  exact ⟨hz.cx.congr (fun _ hr => fill_pos hr),hz.cy.congr (fun _ hr => fill_pos hr),
    by rw [e]; exact hz.ybot,by rw [e]; exact hz.ytop⟩

/-- The path and its median implication are external to the secant argument.
The common center is obtained from the two fast-side bounds. -/
def anchor {Z : Type*} [TopologicalSpace Z] {B : Path Z}
    (π : Parameters) (hg : Integrable G) (profiles : B.morse 0 → Solution π)
    (reg : ∀ x, Regular (profiles x)) (bounds : ∀ x, OriginBounds (profiles x))
    (op : ∀ x y, Sliding hg (regular_canonical (reg x)) (regular_canonical (reg y)))
    (median : ∀ x y h, SameScale (profiles x) (profiles y) h → x = y) : Anchor B :=
  Anchor.of_operators π (fun x => canonical (profiles x))
    (fun x y => operators (op x y) (op x x) (op y y))
    (fun x y => finiteCenter (bounds x) (bounds y))
    (fun x y h e => median x y h ((canonical_scale _ _ h).mp e))

end Assembly

/-! ## From the logarithmic to the physical kernel -/

section LogRadius

open Real (exp)
variable {π : Parameters} {z w : Solution π} {G : Profile}

private theorem homogeneity {u v c m : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) :
    d_m m (c*u) (c*v) = c^(m-1) * d_m m u v := by
  unfold d_m
  rw [mul_left_comm (c^(m-1))]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have nn : 0 ≤ (1-t) * u + t * v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu.le) (mul_nonneg ht.1 hv.le)
  dsimp only
  rw [← Real.mul_rpow hc.le nn, show (1-t)*(c*u) + t*(c*v) = c*((1-t)*u+t*v) by ring]

private theorem physical_cylinder (a β : ℝ) (Z : Profile) (t : ℝ) :
    cylinder a Z t = exp ((a+β)*t) * physical β Z (exp t) := by
  unfold cylinder physical factor
  rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The exact critical cancellation of the volume factor. The identity
includes the diagonal of the divided difference and the endpoint m = 1. -/
theorem log_weight {n a β m : ℝ} {X Y : Profile} (hx : Decreasing X) (hy : Decreasing Y)
    (hb : 0 ≤ β) (hn : n = (a+β)*(m+1)) (t : ℝ) :
    exp (n*t/2) * Real.sqrt (multiplier β m X Y (exp t)) =
      exp (a*t) * Real.sqrt (d_m m (cylinder a X t) (cylinder a Y t)) := by
  rw [physical_cylinder a β X,physical_cylinder a β Y,homogeneity ((hx.phys hb).1 _ (Real.exp_pos _))
    ((hy.phys hb).1 _ (Real.exp_pos _)) (Real.exp_pos _),multiplier,
    Real.sqrt_mul (sq_nonneg _),factor,Real.sqrt_sq (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
    Real.sqrt_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).le]
  simp only [← Real.exp_mul,← Real.exp_half]
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  rw [hn]
  ring_nf

def jac (n ω t : ℝ) := Real.sqrt ω * exp (n*t/2)
def logVolume (n ω : ℝ) :=
  (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (jac n ω t ^ 2))

theorem jac_pos {ω : ℝ} (hω : 0 < ω) (n t : ℝ) : 0 < jac n ω t :=
  mul_pos (Real.sqrt_pos.mpr hω) (Real.exp_pos _)

private theorem jac_meas (n ω : ℝ) : Measurable (fun t => jac n ω t ^ 2) := by
  unfold jac
  fun_prop

private theorem jac_sq {ω : ℝ} (hω : 0 < ω) (n t : ℝ) :
    jac n ω t ^ 2 = ω * exp (n*t) := by
  rw [jac,mul_pow,Real.sq_sqrt hω.le,pow_two,← Real.exp_add,add_halves]

/-- Contract provided by the shared weight isometry on an everywhere
positive density. We also use it on positive radii by completing the
density by 1 on the null complement. -/
def WeightChange (μ : Measure ℝ) : Prop :=
  ∀ (w : Profile), Measurable w → (∀ t, 0 < w t) →
    ∃ U : Riesz.L2 (μ.withDensity (fun t => ENNReal.ofReal (w t))) ≃ₗᵢ[ℝ] Riesz.L2 μ,
      ∀ f, ∀ᵐ t ∂μ, U f t = Real.sqrt (w t) * f t

theorem weightChange (μ : Measure ℝ) : WeightChange μ := by
  intro w hw hp
  exact ⟨Compactness.lpWeightEquiv hw hp,Compactness.lpWeightEquiv_ae hw hp⟩

theorem exp_map {T : RadialKernel} {n ω : ℝ} (hω : 0 < ω)
    (hp : base T = (ENNReal.ofReal ω • (volume : Measure ℝ).withDensity
      (fun r => ENNReal.ofReal (r ^ (n-1)))).restrict (Ioi 0)) :
    (logVolume n ω).map exp = base T := by
  ext s hs
  have ha := Real.measurable_exp hs
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f := exp) (f' := exp)
    ha (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => ENNReal.ofReal (r ^ (n-1)))
  rw [image_preimage_eq_inter_range,Real.range_exp] at he
  rw [Measure.map_apply Real.measurable_exp hs,logVolume,withDensity_apply _ ha,hp,
    Measure.restrict_apply hs,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ (hs.inter measurableSet_Ioi),he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [jac_sq hω,abs_of_pos (Real.exp_pos _),ENNReal.ofReal_mul hω.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_mul,← Real.exp_add]
  rw [show t+t*(n-1) = n*t by ring]

private theorem exp_emb : MeasurableEmbedding exp :=
  Real.measurable_exp.measurableEmbedding Real.exp_injective

variable {T : RadialKernel} {n ω : ℝ}

structure Chart (T : RadialKernel) (n ω : ℝ) where
  pos : 0 < ω
  map : (logVolume n ω).map exp = base T
  U : Space T ≃ₗᵢ[ℝ] H
  coe : ∀ f, ∀ᵐ t : ℝ, U f t = jac n ω t * f (exp t)

def chart (wc : WeightChange volume) (hω : 0 < ω)
    (hm : (logVolume n ω).map exp = base T) : Chart T n ω := by
  have e : MeasurePreserving exp (logVolume n ω) (base T) := ⟨Real.measurable_exp,hm⟩
  have l : MeasurePreserving Real.log (base T) (logVolume n ω) := by
    refine ⟨Real.measurable_log,?_⟩
    rw [← hm, Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ exp = id from funext Real.log_exp,Measure.map_id]
  let i : Space T →ₗᵢ[ℝ] Riesz.L2 (logVolume n ω) := Lp.compMeasurePreservingₗᵢ ℝ _ e
  have hi : Function.Surjective i := by
    intro f
    refine ⟨Lp.compMeasurePreserving _ l f,?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ l f) e,
      e.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f l)] with t ht ht'
    exact ht.trans (ht'.trans (congrArg f (Real.log_exp t)))
  have ha : volume ≪ logVolume n ω := by
    apply withDensity_absolutelyContinuous' (jac_meas n ω |>.ennreal_ofReal).aemeasurable
    exact ae_of_all _ fun t => ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (jac_pos hω n t) 2)
  let b := wc _ (jac_meas n ω) (fun t => pow_pos (jac_pos hω n t) 2)
  refine ⟨hω,hm,(LinearIsometryEquiv.ofSurjective i hi).trans b.choose,?_⟩
  intro f
  filter_upwards [b.choose_spec (i f),ha.ae_le (Lp.coeFn_compMeasurePreserving f e)]
    with t ht he
  rw [Real.sqrt_sq (jac_pos hω n t).le] at ht
  exact ht.trans (congrArg (jac n ω t * ·) he)

def Chart.pull (c : Chart T n ω) (L : Op) : Map T :=
  (c.U.symm : H →L[ℝ] Space T) ∘L L ∘L (c.U : Space T →L[ℝ] H)

theorem Chart.change (c : Chart T n ω) (L : Op) (f : Space T) :
    L (c.U f) = c.U (c.pull L f) :=
  (c.U.apply_symm_apply _).symm

theorem Chart.adjoint (c : Chart T n ω) (L : Op) : (c.pull L)† = c.pull (L†) := by
  rw [Chart.pull,Chart.pull,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp,LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.adjoint_eq_symm,LinearIsometryEquiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

theorem lag_repr {k : ℝ → ℝ → ℝ} {L : Op} (hl : Lag G k L) :
    Riesz.Represents L (fun t s => k t (t-s) * G (t-s)) := by
  intro f
  filter_upwards [hl f] with t ht
  have e : (fun s => k t (t-s) * G (t-s) * f s) =
      fun s => k t (t-s) * (G (t-s) * f (t-(t-s))) := by
    ext s
    rw [sub_sub_cancel,mul_assoc]
  rw [e]
  exact ⟨ht.1.comp_sub_left t,ht.2.trans
    (integral_sub_left_eq_self (fun r => k t r * (G r * f (t-r))) volume t).symm⟩

/-- Change variables on each section. The diagonal may carry arbitrary
kernel values, including for singular spherical means. -/
theorem cylinder_repr {L : Op} {K D : ℝ → ℝ → ℝ} (c : Chart T n ω)
    (hl : Riesz.Represents L D)
    (link : ∀ t s : ℝ, t ≠ s → jac n ω t * jac n ω s * K (exp t) (exp s) = D t s) :
    Riesz.Represents (c.pull L) K := by
  have he : MeasurePreserving exp (logVolume n ω) (base T) := ⟨Real.measurable_exp,c.map⟩
  have ae_exp {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, p (exp t)) : ∀ᵐ r ∂base T, p r := by
    rw [← c.map,exp_emb.ae_map_iff]
    exact h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hd := (jac_meas n ω).ennreal_ofReal
  have ht : ∀ᵐ t : ℝ, ENNReal.ofReal (jac n ω t ^ 2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  intro f
  apply ae_exp
  filter_upwards [hl (c.U f),c.coe (c.pull L f)] with t hL hout
  let g (r : ℝ) := K (exp t) r * f r
  have hj := jac_pos c.pos n t
  have eq : (fun s => (ENNReal.ofReal (jac n ω s ^ 2)).toReal • g (exp s)) =ᵐ[volume]
      (fun s => (jac n ω t)⁻¹ * (D t s * c.U f s)) := by
    filter_upwards [c.coe f,volume.ae_ne t] with s hs hne
    rw [hs,← link t s (Ne.symm hne),ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    simp only [g]
    field_simp
  constructor
  · exact (he.integrable_comp_emb exp_emb (g := g)).mp
      ((integrable_withDensity_iff_integrable_smul' hd ht).mpr
        ((hL.1.const_mul _).congr eq.symm))
  · change c.pull L f (exp t) = ∫ r, g r ∂base T
    rw [← he.integral_comp exp_emb,logVolume,
      integral_withDensity_eq_integral_toReal_smul hd ht,integral_congr_ae eq,
      integral_const_mul,← hL.2,c.change,hout,inv_mul_cancel_left₀ hj.ne']

private theorem adjoint_by_rows {A B C : Op} {D : ℝ → ℝ → ℝ}
    (ha : Riesz.Represents A D) (hb : Riesz.Represents B (fun s t => D t s))
    (hc : Riesz.Represents C (fun t s => |D t s|))
    (hm : Measurable (Function.uncurry D)) : A† = B := by
  ext g : 1
  apply ext_inner_right ℝ
  intro f
  let F : ℝ × ℝ → ℝ := fun p => D p.1 p.2 * f p.2 * g p.1
  have hF : Integrable F (volume.prod volume) := by
    have hm' : Measurable F :=
      (hm.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).mul
        ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
    apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ha f] with t ht
      exact ht.1.mul_const (g t)
    · refine ((Lp.memLp (C |f|)).integrable_mul (Lp.memLp |g|)).congr ?_
      filter_upwards [hc |f|,Lp.coeFn_abs g] with t ht htg
      change C |f| t * (|g| : H) t = _
      rw [ht.2,htg,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs f] with s hs
      simp only [hs,F,Real.norm_eq_abs,abs_mul]
  rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  calc
    _ = ∫ t, ∫ s, F (t,s) := by
      apply integral_congr_ae
      filter_upwards [ha f] with t ht
      rw [Real.inner_apply,ht.2,mul_comm,← integral_mul_const]
    _ = ∫ s, ∫ t, F (t,s) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hb g] with s hs
      rw [Real.inner_apply,hs.2,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      ring

theorem lag_adjoint {L : Op} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hg : Integrable G) (gm : Measurable G) (hk : Continuous (Function.uncurry k))
    (hm : ∀ t r, ‖k t r‖ ≤ M) (hl : Lag G k L) :
    Riesz.Represents (L†) (fun s t => k t (t-s) * G (t-s)) := by
  let j (s r : ℝ) := k (s-r) (-r)
  have hj : Continuous (Function.uncurry j) :=
    hk.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd.neg)
  obtain ⟨B,hB⟩ := lag_exists hg.comp_neg hj (fun s r => hm (s-r) (-r))
  obtain ⟨C,hC⟩ := lag_exists hg.abs (k := fun t r => |k t r|) hk.abs
    (fun t r => by simpa using hm t r)
  have b : Riesz.Represents B (fun s t => k t (t-s) * G (t-s)) := by
    simpa only [j,sub_sub_cancel,neg_sub] using lag_repr hB
  have a : L† = B := by
    refine adjoint_by_rows (C := C) (lag_repr hl) b ?_ ?_
    · simpa only [abs_mul] using lag_repr hC
    · exact (hk.measurable.comp (measurable_fst.prodMk
        (measurable_fst.sub measurable_snd))).mul (gm.comp (measurable_fst.sub measurable_snd))
  rw [a]
  exact b

/-- Physical dilation identities. The factor ω can be placed in the
measure or absorbed into the spherical kernel (ω = 1). -/
structure Geometry (π : Parameters) (G : Profile) where
  d : RadialBase π.T
  n : ℝ
  ω : ℝ
  mass : 0 < ω
  polar : base π.T = (ENNReal.ofReal ω • (volume : Measure ℝ).withDensity
    (fun r => ENNReal.ofReal (r ^ (n-1)))).restrict (Ioi 0)
  a : n = (π.A+π.β)*(π.P+1)
  b : n = (π.B+π.γ)*(π.Q+1)
  kernel : ∀ t s, t ≠ s → ω * exp (π.A*t) * exp (π.B*s) * π.T.K (exp t) (exp s) = G (t-s)
  meas : Measurable G

abbrev Geometry.coord (g : Geometry π G) (wc : WeightChange volume) :=
  chart wc g.mass (exp_map g.mass g.polar)

def secKernel (G : Profile) (hz : Regular z) (hw : Regular w) (h t s : ℝ) :=
  coeff (amplitude π.P π.Q) (fields hz) (fields hw) h t (t-s) * G (t-s)

theorem secant_kernel (g : Geometry π G) (hz : Regular z) (hw : Regular w)
    (h t s : ℝ) (hne : t ≠ s) :
    jac g.n g.ω t * jac g.n g.ω s *
      wk π.T (leftWeight z w h) (rightWeight z w h) (exp t) (exp s) =
      secKernel G hz hw h t s := by
  have hx := log_weight (w.x.shift π.A h) z.x π.beta g.a t
  have hy := log_weight (w.y.shift π.B h) z.y π.gamma g.b s
  have ca : cylinder π.A (dilate π.A h w.X) t = cylinder π.A w.X (t+h) :=
    (cylinder_shift _ _ _ _).symm
  have cb : cylinder π.B (dilate π.B h w.Y) s = cylinder π.B w.Y (s+h) :=
    (cylinder_shift _ _ _ _).symm
  rw [ca,secant_swap (zero_lt_one.trans_le π.p)] at hx
  rw [cb,secant_swap (zero_lt_one.trans_le π.q)] at hy
  unfold secKernel coeff amplitude sample
  rw [sub_sub_cancel, show t+h-(t-s) = s+h by ring,← g.kernel t s hne]
  change _ = Real.sqrt (d_m π.P (cylinder π.A z.X t) (cylinder π.A w.X (t+h))) *
    Real.sqrt (d_m π.Q (cylinder π.B z.Y s) (cylinder π.B w.Y (s+h))) * _
  unfold wk jac leftWeight rightWeight
  calc
    _ = Real.sqrt g.ω ^ 2 * (exp (g.n*t/2) *
        Real.sqrt (multiplier π.β π.P (dilate π.A h w.X) z.X (exp t))) *
        (exp (g.n*s/2) * Real.sqrt (multiplier π.γ π.Q (dilate π.B h w.Y) z.Y (exp s))) *
        π.T.K (exp t) (exp s) := by ring
    _ = _ := by rw [hx,hy,Real.sq_sqrt g.mass.le]; ring

theorem secant_representations (g : Geometry π G) (wc : WeightChange volume)
    (hg : Integrable G) (hz : Regular z) (hw : Regular w) (h : ℝ) :
    let J := (g.coord wc).pull (secOp hg π.p π.q (fields hz) (fields hw) h)
    Riesz.Represents J (wk π.T (leftWeight z w h) (rightWeight z w h)) ∧
    Riesz.Represents (J†) (wk π.T (rightWeight z w h) (leftWeight z w h)) := by
  let u := fields hz
  let v := fields hw
  have hf := amplitude_cont π.p π.q
  have hc : Continuous (Function.uncurry (coeff (amplitude π.P π.Q) u v h)) :=
    hf.comp ((sample_cont u).prodMk ((sample_cont v).comp
      ((continuous_fst.add continuous_const).prodMk continuous_snd)))
  have hl := family_lag hg hf u v h
  have ha := lag_adjoint hg g.meas hc
    (fun t r => (box_compact u v).exists_bound_of_continuousOn hf.continuousOn
      |>.choose_spec _ (sample_mem u v t (t+h) r)) hl
  dsimp only
  constructor
  · exact cylinder_repr _ (lag_repr hl) (secant_kernel g hz hw h)
  · rw [Chart.adjoint]
    apply cylinder_repr _ ha
    intro t s hne
    change _ = secKernel G hz hw h s t
    rw [← secant_kernel g hz hw h s t hne.symm,wk,wk,g.d.symm (exp t) (exp s)]
    ring

end LogRadius

/-! ## A variational construction in the cone of radial decreasing functions -/

section Cone

variable {T : RadialKernel} {W V : Profile} {J : Map T}

/-- Order on one common conull set of radii. -/
def Ordered (x : Space T) : Prop :=
  ∃ S : Set ℝ, (∀ᵐ t ∂base T, t ∈ S) ∧ (∀ t ∈ S, 0 ≤ x t) ∧ AntitoneOn x S

theorem ordered_closed (T : RadialKernel) : IsClosed {x : Space T | Ordered x} := by
  apply IsSeqClosed.isClosed
  intro x y hx hxy
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hxy).exists_seq_tendsto_ae
  have ho (i : ℕ) := show Ordered (x (φ i)) from hx (φ i)
  choose S hS hp hd using ho
  let R := {t : ℝ | Tendsto (fun i => x (φ i) t) atTop (𝓝 (y t)) ∧ ∀ i, t ∈ S i}
  refine ⟨R,hφ.and (ae_all_iff.mpr hS),?_,?_⟩
  · intro t ht
    exact ge_of_tendsto' ht.1 (fun i => hp i t (ht.2 i))
  · intro a ha b hb hab
    exact le_of_tendsto_of_tendsto' hb.1 ha.1 (fun i => hd i (ha.2 i) (hb.2 i) hab)

private theorem ordered_scale {x : Space T} (hx : Ordered x) {a : ℝ} (ha : 0 < a) :
    Ordered (a • x) := by
  obtain ⟨S,hS,hp,hd⟩ := hx
  refine ⟨{t | t ∈ S ∧ (a • x) t = a * x t},hS.and (Lp.coeFn_smul a x),?_,?_⟩
  · intro t ht
    rw [ht.2]
    exact mul_nonneg ha.le (hp t ht.1)
  · intro t ht u hu h
    rw [ht.2,hu.2]
    exact mul_le_mul_of_nonneg_left (hd ht.1 hu.1 h) ha.le

private theorem ordered_root {x : Space T} {X : Profile} (hw : Decreasing W)
    (hx : Decreasing X) (e : x =ᵐ[base T] root W X) :
    Ordered x ∧ ∀ᵐ r ∂base T, 0 < x r := by
  let S := {r | 0 < r ∧ x r = root W X r}
  have hS : ∀ᵐ r ∂base T, r ∈ S := (ae_restrict_mem measurableSet_Ioi).and e
  have hp (r : ℝ) (hr : r ∈ S) : 0 < x r := by
    rw [hr.2]
    exact mul_pos (Real.sqrt_pos.mpr (hw.1 _ hr.1)) (hx.1 _ hr.1)
  refine ⟨⟨S,hS,fun r hr => (hp r hr).le,?_⟩,hS.mono hp⟩
  intro t ht u hu h
  rw [ht.2,hu.2,root,root]
  exact mul_le_mul (Real.sqrt_le_sqrt (hw.2 ht.1 hu.1 h)) (hx.2 ht.1 hu.1 h)
    (hx.1 u hu.1).le (Real.sqrt_nonneg _)

/-- The potential, after division by the output weight. -/
def StrictPotential (W : Profile) (x : Space T) : Prop :=
  ∃ X, Measurable X ∧ Decreasing X ∧ StrictAntiOn X (Ioi 0) ∧ x =ᵐ[base T] root W X

theorem StrictPotential.scale {x : Space T} (hx : StrictPotential W x)
    {c : ℝ} (hc : 0 < c) : StrictPotential W (c • x) := by
  obtain ⟨X,hm,hd,hs,he⟩ := hx
  have ha : StrictAntiOn (fun t => c * X t) (Ioi 0) :=
    fun _ ht _ hu h => mul_lt_mul_of_pos_left (hs ht hu h) hc
  refine ⟨_,measurable_const.mul hm,⟨fun t ht => mul_pos hc (hd.1 t ht),ha.antitoneOn⟩,ha,?_⟩
  filter_upwards [Lp.coeFn_smul c x,he] with t ht h
  rw [ht,Pi.smul_apply,smul_eq_mul,h,root,root,mul_left_comm]
  rfl

private theorem pos_ne (d : RadialBase T) {x : Space T} (h : ∀ᵐ r ∂base T, 0 < x r) :
    x ≠ 0 := by
  intro e
  have : NeZero (base T) :=
    ⟨fun he => (d.full 0 1 le_rfl one_pos).ne' (by rw [he]; rfl)⟩
  rw [e] at h
  obtain ⟨_,hp,he⟩ := (h.and (Lp.coeFn_zero ℝ 2 (base T))).exists
  exact hp.ne' he

theorem StrictPotential.ordered {x : Space T} (hx : StrictPotential W x)
    (d : RadialBase T) (hw : Decreasing W) : Ordered x ∧ x ≠ 0 := by
  obtain ⟨_,_,hd,_,he⟩ := hx
  have h := ordered_root hw hd he
  exact ⟨h.1,pos_ne d h.2⟩

def Improves (J : Map T) (W : Profile) : Prop :=
  ∀ x : Space T, Ordered x → x ≠ 0 → StrictPotential W (J x)

private theorem normalized_order {x : Space T} (hx : Ordered x) (hn : x ≠ 0) :
    Ordered (‖x‖⁻¹ • x) ∧ ‖‖x‖⁻¹ • x‖ = 1 := by
  have hp := norm_pos_iff.mpr hn
  refine ⟨ordered_scale hx (inv_pos.mpr hp),?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']

/-- Maximizing on the decreasing cone suffices. The two normalized
marginal identities will subsequently identify this value as the full
operator norm by conditional expectation contraction. -/
theorem cone_pair (d : RadialBase T) (hw : Decreasing W) (hv : Decreasing V)
    (hc : IsCompactOperator J) (hj : Improves J W) (ht : Improves (J†) V)
    (seed : ∃ x : Space T, Ordered x ∧ x ≠ 0) :
    ∃ (s : ℝ) (x y : Space T), 0 < s ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      StrictPotential W x ∧ StrictPotential V y ∧ J y = s • x ∧ (J†) x = s • y := by
  let B := {x : Space T | Ordered x ∧ ‖x‖ = 1}
  have hb {x : Space T} (hx : x ∈ B) : Ordered (J x) ∧ J x ≠ 0 :=
    (hj x hx.1 (norm_ne_zero_iff.mp (hx.2.trans_ne one_ne_zero))).ordered d hw
  have hsub : B ⊆ Metric.closedBall (0 : Space T) 1 := by
    intro x hx
    simpa [Metric.mem_closedBall] using hx.2.le
  have cp : IsCompact (closure (J '' B)) :=
    IsCompactOperator.isCompact_closure_image_of_bounded (f := J.toLinearMap)
      hc (Metric.isBounded_closedBall.subset hsub)
  obtain ⟨x₀, h₀, hn₀⟩ := seed
  have ha : ‖x₀‖⁻¹ • x₀ ∈ B := normalized_order h₀ hn₀
  have hn := subset_closure (mem_image_of_mem J ha)
  obtain ⟨u, hu, hmax⟩ := cp.exists_isMaxOn ⟨_,hn⟩ continuous_norm.continuousOn
  have hp : 0 < ‖u‖ := (norm_pos_iff.mpr (hb ha).2).trans_le (hmax hn)
  have sub : J '' B ⊆ {x : Space T | Ordered x} := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hb hx).1
  have ho : Ordered u := closure_minimal sub (ordered_closed T) hu
  let x := ‖u‖⁻¹ • u
  have hx : x ∈ B := normalized_order ho (norm_pos_iff.mp hp)
  let v := (J†) x
  have hvt : StrictPotential V v :=
    ht x hx.1 (norm_ne_zero_iff.mp (hx.2.trans_ne one_ne_zero))
  have hvo := hvt.ordered d hv
  have hvp := norm_pos_iff.mpr hvo.2
  let y := ‖v‖⁻¹ • v
  have hy : y ∈ B := normalized_order hvo.1 hvo.2
  have hvx : (J†) x = ‖v‖ • y := (smul_inv_smul₀ hvp.ne' _).symm
  have lower : ‖u‖ ≤ ‖v‖ := by
    have hh : ⟪x,u⟫ = ‖u‖ := by
      unfold x
      rw [real_inner_smul_left,real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ hp.ne']
    rw [← hh]
    suffices closure (J '' B) ⊆ {w | ⟪x,w⟫ ≤ ‖v‖} from this hu
    apply closure_minimal _ (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨z,hz,rfl⟩
    change ⟪x,J z⟫ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simpa only [hz.2,mul_one] using real_inner_le_norm v z
  have upper : ‖J y‖ ≤ ‖v‖ :=
    (hmax (subset_closure (mem_image_of_mem J hy))).trans lower
  have inner : ⟪J y,x⟫ = ‖v‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hvx,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hy.2]
    ring
  have eq : J y = ‖v‖ • x := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← sq_eq_zero_iff,norm_sub_sq_real,real_inner_smul_right,inner,norm_smul,hx.2,
      Real.norm_of_nonneg hvp.le]
    have eqn : ‖J y‖ = ‖v‖ := upper.antisymm (by
      simpa only [inner,hx.2,mul_one] using real_inner_le_norm (J y) x)
    rw [eqn]
    ring
  refine ⟨‖v‖,x,y,hvp,hx.2,hy.2,?_,hvt.scale (inv_pos.mpr hvp),eq,hvx⟩
  have h := (hj y hy.1 (norm_ne_zero_iff.mp (hy.2.trans_ne one_ne_zero))).scale
    (inv_pos.mpr hvp)
  rwa [eq,inv_smul_smul₀ hvp.ne'] at h

end Cone

section GroundExistence

variable {T : RadialKernel} {W V : Profile} {J : Map T}

private theorem root_isometry (wc : WeightChange (base T)) {X : Profile}
    (hw : Decreasing W) (cw : ContinuousOn W (Ioi 0))
    (hm : Measurable X) (hp : Decreasing X) :
    ∃ U : Riesz.L2 (tilted T W X) ≃ₗᵢ[ℝ] Space T,
      ∀ f, ∀ᵐ t ∂base T, U f t = root W X t * f t := by
  let q (t : ℝ) := if 0 < t then root W X t ^ 2 else 1
  have hq : Measurable q := by
    let v := (Ioi (0 : ℝ)).piecewise W (fun _ => 1)
    have hv : Measurable v := cw.measurable_piecewise continuousOn_const measurableSet_Ioi
    have he : q = fun t => if 0 < t then (Real.sqrt (v t) * X t)^2 else 1 := by
      ext t
      by_cases ht : 0 < t <;> simp [ht,q,v,root]
    rw [he]
    exact Measurable.ite measurableSet_Ioi ((hv.sqrt.mul hm).pow_const 2) measurable_const
  have pos (t : ℝ) : 0 < q t := by
    by_cases ht : 0 < t
    · simp only [q,ht,↓reduceIte]
      exact pow_pos (mul_pos (Real.sqrt_pos.mpr (hw.1 _ ht)) (hp.1 _ ht)) 2
    · simp [q,ht]
  have eq : tilted T W X = (base T).withDensity (fun t => ENNReal.ofReal (q t)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [density,q,show 0 < t from ht,↓reduceIte]
  rw [eq]
  obtain ⟨U,hU⟩ := wc q hq pos
  refine ⟨U,fun f => ?_⟩
  filter_upwards [hU f,ae_restrict_mem measurableSet_Ioi] with t he ht
  have hr : 0 < root W X t := mul_pos (Real.sqrt_pos.mpr (hw.1 _ ht)) (hp.1 _ ht)
  simp only [he,q,show 0 < t from ht,↓reduceIte,Real.sqrt_sq hr.le]

theorem StrictPotential.ground {x : Space T} (hx : StrictPotential W x)
    (wc : WeightChange (base T)) (hw : Decreasing W) (cw : ContinuousOn W (Ioi 0))
    (hn : ‖x‖ = 1) : ∃ g : Ground T W, g.U g.one = x := by
  obtain ⟨X,hm,hp,hs,he⟩ := hx
  have hprob : IsProbabilityMeasure (tilted T W X) := by
    constructor
    rw [tilted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    have e : density W X =ᵐ[base T] fun r => ENNReal.ofReal (x r ^ 2) := by
      filter_upwards [he] with r hr
      rw [hr,density]
    rw [lintegral_congr_ae e,← ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp x).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),← Riesz.sq_norm,hn]
    simp
  obtain ⟨U,hU⟩ := root_isometry wc hw cw hm hp
  let g : Ground T W := ⟨X,hm,hp.1,hs,hprob,U,hU⟩
  have hac : base T ≪ tilted T W X := by
    refine withDensity_absolutelyContinuous'
      (((cw.aestronglyMeasurable measurableSet_Ioi).aemeasurable.sqrt.mul hm.aemeasurable
        |>.pow_const 2).ennreal_ofReal) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (pow_pos (mul_pos (Real.sqrt_pos.mpr (hw.1 _ hr)) (hp.1 _ hr)) 2)
  refine ⟨g,?_⟩
  apply Lp.ext
  filter_upwards [hU g.one,hac.ae_le (Riesz.unit_ae (μ := tilted T W X)),he] with t ht hu hx
  change g.one t = 1 at hu
  exact ht.trans (by rw [hu,mul_one,hx])

def principal (wc : WeightChange (base T)) (d : RadialBase T)
    (hw : Decreasing W) (hv : Decreasing V)
    (cw : ContinuousOn W (Ioi 0)) (cv : ContinuousOn V (Ioi 0))
    (hc : IsCompactOperator J) (hj : Improves J W) (ht : Improves (J†) V)
    (seed : ∃ x : Space T, Ordered x ∧ x ≠ 0) : PrincipalPair J W V := by
  apply Classical.choice
  obtain ⟨s,x,y,hs,hx,hy,hx',hy',e,f⟩ := cone_pair d hw hv hc hj ht seed
  obtain ⟨g,hg⟩ := hx'.ground wc hw cw hx
  obtain ⟨k,hk⟩ := hy'.ground wc hv cv hy
  exact ⟨⟨g,k,s,hs,by rw [hk,hg,e],by rw [hk,hg,f]⟩⟩

theorem ordered_seed {π : Parameters} {z : Solution π} (d : RadialBase π.T) (hz : Regular z) :
    ∃ x : Space π.T, Ordered x ∧ x ≠ 0 := by
  have ml : MemLp (root (leftWeight z z 0) z.X) 2 (base π.T) := by
    rw [show leftWeight z z 0 = multiplier π.β π.P z.X z.X by simp [leftWeight]]
    exact diag_mem π.p π.beta z.x hz.cx (by simpa using z.energyX 0)
  have ho := ordered_root (weights z z 0).1 z.x ml.coeFn_toLp
  exact ⟨_,ho.1,pos_ne d ho.2⟩

end GroundExistence

/-! ## Riesz potentials on the monotone cone -/

section RieszCone

open OddReflection
variable {T : RadialKernel} {W V : Profile} {J : Map T}

private theorem full_point (d : RadialBase T) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {p : ℝ → Prop} (h : ∀ᵐ r ∂base T, p r) : ∃ t ∈ Ioo a b, p t :=
  Measure.exists_mem_of_measure_ne_zero_of_ae (d.full a b ha hab).ne' (ae_restrict_of_ae h)

private theorem meas_anti {f : Profile} (h : AntitoneOn f (Ioi 0)) :
    Measurable ((Ioi (0 : ℝ)).indicator f) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0:ℝ)))
  · have h' : Antitone ((Ioi (0 : ℝ)).domRestrict f) := fun r s hrs => h r.2 s.2 hrs
    convert h'.measurable using 1
    ext r
    exact Set.indicator_of_mem r.2 _
  · have he : ((Ioi (0 : ℝ))ᶜ).domRestrict ((Ioi (0 : ℝ)).indicator f) =
        fun _ => (0 : ℝ) := by
      ext r
      exact Set.indicator_of_notMem r.2 _
    rw [he]
    exact measurable_const

/-- Choose a monotone representative on the entire open ray. At a
point of the original conull set the right-hand supremum includes the
point itself, so even jump values are preserved. -/
theorem ordered_source (d : RadialBase T) (hv : Decreasing V)
    {x : Space T} (ho : Ordered x) :
    ∃ f : Profile, Measurable f ∧ AntitoneOn f (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ f r) ∧
      ∀ᵐ r ∂base T, f r = Real.sqrt (V r) * x r := by
  obtain ⟨S,hS,hp,hd⟩ := ho
  let A (r : ℝ) := x '' (S ∩ Ici r)
  have ne (r : ℝ) (hr : 0 < r) : (A r).Nonempty := by
    obtain ⟨t,ht,ht'⟩ := full_point d hr.le (lt_add_one r) hS
    exact ⟨_,t,⟨ht',ht.1.le⟩,rfl⟩
  have bd (r : ℝ) (hr : 0 < r) : BddAbove (A r) := by
    obtain ⟨t,ht,ht'⟩ := full_point d le_rfl hr hS
    refine ⟨x t,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hd ht' hu.1 (ht.2.le.trans hu.2)
  have pos (r : ℝ) (hr : 0 < r) : 0 ≤ sSup (A r) := by
    obtain ⟨_,t,ht,rfl⟩ := ne r hr
    exact (hp t ht.1).trans (le_csSup (bd r hr) ⟨t,ht,rfl⟩)
  let f (r : ℝ) := Real.sqrt (V r) * sSup (A r)
  have dec : AntitoneOn f (Ioi 0) := by
    intro r hr s hs h
    refine mul_le_mul (Real.sqrt_le_sqrt (hv.2 hr hs h)) ?_ (pos s hs) (Real.sqrt_nonneg _)
    exact csSup_le_csSup (bd r hr) (ne s hs)
      (image_mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr h)))
  refine ⟨_,meas_anti dec,?_,?_,?_⟩
  · intro r hr s hs h
    rw [Set.indicator_of_mem hr,Set.indicator_of_mem hs]
    exact dec hr hs h
  · intro r hr
    rw [Set.indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
    exact mul_nonneg (Real.sqrt_nonneg _) (pos r hr)
  · filter_upwards [hS,ae_restrict_mem measurableSet_Ioi] with r h hr
    rw [Set.indicator_of_mem hr]
    have eq : sSup (A r) = x r := by
      apply le_antisymm _ (le_csSup (bd r hr) ⟨r,⟨h,mem_Ici.mpr le_rfl⟩,rfl⟩)
      apply csSup_le (ne r hr)
      rintro _ ⟨t,ht,rfl⟩
      exact hd h ht.1 ht.2
    simp only [f,eq]

/-- Two consequences of polar coordinates. The transfer is needed
only on absolutely integrable rows of nonnegative functions. -/
structure Rays (T : RadialKernel) where
  n : ℕ
  e : Global.Space n
  l : ℝ
  unit : ‖e‖ = 1
  pos : 0 < l
  lt : l < n
  norm : ∀ {p : ℝ → Prop}, (∀ᵐ r ∂base T, p r) → ∀ᵐ z : Global.Space n, p ‖z‖
  transfer : ∀ (f : Profile), Measurable f → (∀ r, 0 < r → 0 ≤ f r) →
    ∀ r, 0 < r → Integrable (fun s => T.K r s * f s) (base T) →
      (∫ s, T.K r s * f s ∂base T) = Rearrangement.radialRiesz e l f r

private theorem kernel_pos_ae (d : RadialBase T) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ s ∂base T, 0 < T.K r s := by
  let _ := d.atom
  filter_upwards [ae_restrict_mem measurableSet_Ioi,(base T).ae_ne r] with s hs h
  rcases lt_or_gt_of_ne h with a|a
  · rw [d.right s r hs a]; exact mul_pos d.pos (d.mean.pos ⟨hs,a⟩)
  · rw [d.left r s hr a]; exact mul_pos d.pos (d.mean.pos ⟨hr,a⟩)

theorem improves_riesz (d : RadialBase T) (q : Rays T)
    (hw : Decreasing W) (hv : Decreasing V)
    (hj : Riesz.Represents J (wk T W V)) : Improves J W := by
  have : Nonempty (Fin q.n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast q.pos.trans q.lt)
  intro x hx hn
  obtain ⟨f,hf,hd,hp,he⟩ := ordered_source d hv hx
  let X := Rearrangement.radialRiesz q.e q.l f
  have eq : ∀ᵐ r ∂base T, 0 < X r ∧ J x r = root W X r := by
    filter_upwards [hj x,ae_restrict_mem measurableSet_Ioi] with r h hr
    have hw' := Real.sqrt_pos.mpr (hw.1 r hr)
    have ef : (fun s => wk T W V r s * x s) =ᵐ[base T]
        (fun s => Real.sqrt (W r) * (T.K r s * f s)) := by
      filter_upwards [he] with s hs
      rw [wk,hs]
      ring
    have hi : Integrable (fun s => T.K r s * f s) (base T) := by
      refine ((h.1.const_mul (Real.sqrt (W r))⁻¹)).congr ?_
      filter_upwards [ef] with s hs
      exact (congrArg ((Real.sqrt (W r))⁻¹ * ·) hs).trans (inv_mul_cancel_left₀ hw'.ne' _)
    have eqr : (∫ s, T.K r s * f s ∂base T) = X r := q.transfer f hf hp r hr hi
    constructor
    · rw [← eqr]
      have hnn : 0 ≤ᵐ[base T] fun s => T.K r s * f s := by
        filter_upwards [kernel_pos_ae d hr,ae_restrict_mem measurableSet_Ioi] with s hs hs'
        exact mul_nonneg hs.le (hp s hs')
      refine (integral_nonneg_of_ae hnn).lt_of_ne fun hz => hn ?_
      have ez := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
      apply Lp.ext
      filter_upwards [he,ez,kernel_pos_ae d hr,ae_restrict_mem measurableSet_Ioi,
        Lp.coeFn_zero ℝ 2 (base T)] with s hs hs' hK hs₀ h₀
      have hf₀ := (mul_eq_zero.mp hs').resolve_left hK.ne'
      rw [hs] at hf₀
      exact ((mul_eq_zero.mp hf₀).resolve_left (Real.sqrt_pos.mpr (hv.1 s hs₀)).ne').trans h₀.symm
    · rw [h.2,integral_congr_ae ef,integral_const_mul,eqr,root]
  have hi : ∀ᵐ a : Global.Space q.n, Integrable (fun z => riesz q.l a z * f ‖z‖) := by
    filter_upwards [q.norm eq] with a ha
    apply Integrable.of_integral_ne_zero
    rw [Rearrangement.riesz_radial q.unit]
    exact ha.1.ne'
  have dec : AntitoneOn X (Ioi 0) := by
    apply Rearrangement.riesz_antitone q.unit q.pos hd
    intro r hr
    exact Rearrangement.integrable_off_zero q.pos.le hf hd hp hi
      (smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (q.unit.trans_ne one_ne_zero)))
  have pos (r : ℝ) (hr : 0 < r) : 0 < X r := by
    obtain ⟨s,hs,heq⟩ := full_point d hr.le (lt_add_one r) eq
    exact heq.1.trans_le (dec hr (hr.trans hs.1) hs.1.le)
  have strict := Rearrangement.strict_of_positive_riesz q.unit q.pos q.lt hd pos
    (fun _ _ => rfl)
  refine ⟨_,meas_anti dec,⟨?_,?_⟩,?_,?_⟩
  · intro r hr
    rw [Set.indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
    exact pos r hr
  · intro r hr s hs h
    rw [Set.indicator_of_mem hr,Set.indicator_of_mem hs]
    exact dec hr hs h
  · intro r hr s hs h
    rw [Set.indicator_of_mem hr,Set.indicator_of_mem hs]
    exact strict hr hs h
  · filter_upwards [eq,ae_restrict_mem measurableSet_Ioi] with r hr hr'
    rw [hr.2,root,root,Set.indicator_of_mem hr']

end RieszCone

section Haar

open OddReflection
variable {T : RadialKernel} {m : ℕ} {ω l : ℝ} {e : Global.Space m}

abbrev Ray := Ioi (0 : ℝ)
abbrev Directions (m : ℕ) := Metric.sphere (0 : Global.Space m) 1

private theorem radial_map (hm : 1 ≤ m)
    (hp : base T = (ENNReal.ofReal ω • (volume : Measure ℝ).withDensity
      (fun r => ENNReal.ofReal (r ^ ((m : ℝ)-1)))).restrict (Ioi 0)) :
    base T = ENNReal.ofReal ω • (Measure.volumeIoiPow (m-1)).map Subtype.val := by
  ext s hs
  rw [hp,Measure.restrict_apply hs,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_subtype_coe hs,Measure.volumeIoiPow,
    withDensity_apply _ (measurable_subtype_coe hs),
    withDensity_apply _ (hs.inter measurableSet_Ioi),
    setLIntegral_subtype measurableSet_Ioi _ (fun t : ℝ => ENNReal.ofReal (t^(m-1))),
    image_preimage_eq_inter_range,Subtype.range_coe]
  simp only [show (m : ℝ)-1 = ((m-1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hm,Nat.cast_one],Real.rpow_natCast]

private theorem polar_norm [Nonempty (Fin m)] (hω : 0 < ω)
    (h : base T = ENNReal.ofReal ω • (Measure.volumeIoiPow (m-1)).map Subtype.val)
    {p : ℝ → Prop} (hp : ∀ᵐ r ∂base T, p r) : ∀ᵐ z : Global.Space m, p ‖z‖ := by
  let μ := (volume : Measure (Global.Space m))
  let ν := Measure.volumeIoiPow (m-1)
  have hn : Module.finrank ℝ (Global.Space m) = m := by simp [Global.Space]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hn] at hm
  have he : (ν.map Subtype.val) ≪ base T := by
    rw [h]
    exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr hω)
  have ha := hp.filter_mono he.ae_le
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff] at ha
  have hq : ∀ᵐ x ∂μ.toSphere.prod ν, p x.2.val := Measure.quasiMeasurePreserving_snd.ae ha
  have hc : ∀ᵐ x ∂μ.restrict ({(0 : Global.Space m)}ᶜ), p ‖x‖ := by
    apply (ae_restrict_iff_subtype (measurableSet_singleton _).compl).mpr
    filter_upwards [hm.quasiMeasurePreserving.ae hq] with x hx
    simpa using hx
  rwa [restrict_compl_singleton] at hc

/-- The angular integral includes the full Haar area. The angular
representation is imposed only on positive radii away from the diagonal. -/
def Angular (T : RadialKernel) (ω l : ℝ) (e : Global.Space m) : Prop :=
  ∀ r s : ℝ, 0 < r → 0 < s → r ≠ s →
    (∫ θ : Directions m, riesz l (r • e) (s • (θ : Global.Space m))
      ∂(volume : Measure (Global.Space m)).toSphere) = ω * T.K r s

private theorem polar_transfer [Nonempty (Fin m)] (d : RadialBase T)
    (hω : 0 < ω) (hm : base T =
      ENNReal.ofReal ω • (Measure.volumeIoiPow (m-1)).map Subtype.val)
    (hk : Angular T ω l e) (f : Profile) (hf : Measurable f)
    (hp : ∀ s, 0 < s → 0 ≤ f s) (r : ℝ) (hr : 0 < r)
    (hi : Integrable (fun s => T.K r s * f s) (base T)) :
    (∫ s, T.K r s * f s ∂base T) = Rearrangement.radialRiesz e l f r := by
  let _ := d.atom
  let μ := (volume : Measure (Global.Space m))
  let ν := Measure.volumeIoiPow (m-1)
  let F (x : Global.Space m) := riesz l (r • e) x * f ‖x‖
  let g : Directions m × Ray → ℝ := fun p =>
    riesz l (r • e) ((p.2 : ℝ) • (p.1 : Global.Space m)) * f p.2
  have em := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0:ℝ)))
  have ha : ∀ᵐ s : Ray ∂ν, 0 < T.K r s ∧ s.val ≠ r := by
    have he : (ν.map Subtype.val) ≪ base T := by
      rw [hm]
      exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr hω)
    exact em.ae_map_iff.mp (((kernel_pos_ae d hr).and ((base T).ae_ne r)).filter_mono he.ae_le)
  have hg : Measurable g := by
    exact ((measurable_const.sub
      ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))).norm.pow_const _).mul
        (hf.comp (measurable_subtype_coe.comp measurable_snd))
  have hc : ∀ᵐ s : Ray ∂ν, Integrable (fun θ => g (θ,s)) μ.toSphere ∧
      (∫ θ, g (θ,s) ∂μ.toSphere) = ω * (T.K r s * f s) := by
    filter_upwards [ha] with s hs
    have he := hk r s hr s.2 hs.2.symm
    have hii := Integrable.of_integral_ne_zero (he.trans_ne (mul_pos hω hs.1).ne')
    refine ⟨hii.mul_const (f s),?_⟩
    simp only [g,integral_mul_const,μ,he,mul_assoc]
  have hgi : Integrable g (μ.toSphere.prod ν) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨hc.mono fun _ h => h.1,?_⟩
    rw [hm,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hω) ENNReal.ofReal_ne_top,
      em.integrable_map_iff] at hi
    refine (hi.const_mul ω).congr ?_
    filter_upwards [hc] with s hs
    refine hs.2.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with θ
    exact (Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (hp s s.2))).symm
  have hν : (∫ s, T.K r s * f s ∂base T) = ∫ p, g p ∂μ.toSphere.prod ν := by
    rw [hm,integral_smul_measure,ENNReal.toReal_ofReal hω.le,smul_eq_mul,
      em.integral_map,← integral_const_mul,integral_prod_symm g hgi]
    exact integral_congr_ae (hc.mono fun _ h => h.2.symm)
  have hn : Module.finrank ℝ (Global.Space m) = m := by simp [Global.Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hn] at mp
  have eq : g ∘ homeomorphUnitSphereProd (Global.Space m) =
      fun x : ({(0 : Global.Space m)}ᶜ : Set (Global.Space m)) => F (x : Global.Space m) := by
    ext x
    have hx : (x : Global.Space m) ≠ 0 := x.2
    simp [g,F,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [hν,← mp.integral_comp (Homeomorph.measurableEmbedding _) g]
  calc
    _ = ∫ x : ({(0 : Global.Space m)}ᶜ : Set (Global.Space m)), F (x : Global.Space m)
        ∂(μ.comap Subtype.val) := integral_congr_ae (EventuallyEq.of_eq eq)
    _ = _ := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
      rfl

def haar_rays (d : RadialBase T) (hω : 0 < ω)
    (hp : base T = (ENNReal.ofReal ω • (volume : Measure ℝ).withDensity
      (fun r => ENNReal.ofReal (r ^ ((m : ℝ)-1)))).restrict (Ioi 0))
    (he : ‖e‖ = 1) (hl : 0 < l) (hn : l < m) (hk : Angular T ω l e) : Rays T := by
  have mh : 1 ≤ m := by exact_mod_cast (show 0 < (m : ℝ) from hl.trans hn)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp mh
  exact ⟨m,e,l,he,hl,hn,polar_norm hω (radial_map mh hp),
    polar_transfer d hω (radial_map mh hp) hk⟩

end Haar

section Cuts

/-- Local boundedness is only required off the singular lag. -/
def OffZero (G : Profile) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ C ≥ 0, ∀ r : ℝ, a ≤ |r| → |r| ≤ b → |G r| ≤ C

variable {G : Profile}

private theorem cut_factor {L : Op} {a b : Profile} {A B : ℝ}
    (rep : Riesz.Represents L (fun t s => a t * b s * G (t-s)))
    (hg : Integrable G) (gm : Measurable G) (gb : OffZero G)
    (ha : Continuous a) (hb : Continuous b) (pa : 0 < A) (pb : 0 < B)
    (ba : ∀ t, |a t| ≤ A) (bb : ∀ t, |b t| ≤ B)
    (va : ∀ δ > 0, ∃ M > 0, ∀ t : ℝ, M < |t| → |a t| ≤ δ) :
    IsCompactOperator L := by
  have hdom (t s : ℝ) : |a t * b s * G (t-s)| ≤ |a t| * (B * |G (t-s)|) := by
    rw [abs_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bb _) (abs_nonneg _)) (abs_nonneg _)
  refine Compactness.isCompactOperator_of_majorant_cuts
    (Compactness.representsGen_iff_riesz.mpr rep)
    (((ha.measurable.comp measurable_fst).mul (hb.measurable.comp measurable_snd)).mul
      (gm.comp (measurable_fst.sub measurable_snd)))
    (fun _ => mul_nonneg pb.le (abs_nonneg _)) (hg.abs.const_mul B) pa hdom ba va ?_
  intro h H' M hh hh' _
  obtain ⟨C,hC,hc⟩ := gb h H' hh hh'
  refine ⟨A*(B*C),by positivity,?_⟩
  intro p hp
  exact (hdom _ _).trans (mul_le_mul (ba _)
    (mul_le_mul_of_nonneg_left (hc _ hp.2.1 hp.2.2) pb.le)
    (mul_nonneg pb.le (abs_nonneg _)) pa.le)

private def leg (m : ℝ) (u v : C₀(ℝ,ℝ)) (h t : ℝ) :=
  Real.sqrt (d_m m (u t) (v (t+h)))

set_option maxHeartbeats 520000 in
private theorem leg_bounds {m : ℝ} (hm : 1 ≤ m) (u v : C₀(ℝ,ℝ)) (h : ℝ) :
    Continuous (leg m u v h) ∧ (∃ A > 0, ∀ t, |leg m u v h t| ≤ A) ∧
    (1 < m → ∀ δ > 0, ∃ M > 0, ∀ t : ℝ, M < |t| → |leg m u v h t| ≤ δ) := by
  have hc := (power_cont hm).sqrt
  refine ⟨hc.comp (u.continuous.prodMk (v.continuous.comp
    (continuous_id.add continuous_const))),?_,?_⟩
  · obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Pair) (max ‖u‖ ‖v‖)
      ).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max A 1,zero_lt_one.trans_le (le_max_right _ _),fun t => ?_⟩
    apply le_trans _ (le_max_left _ _)
    exact hA (u t,v (t+h)) (by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le_max (u.toBCF.norm_coe_le_norm _) (v.toBCF.norm_coe_le_norm _))
  · intro h1 δ hδ
    have lim {l : Filter ℝ} (hl : l ≤ cocompact ℝ)
        (ht : Tendsto (fun t => t+h) l l) : Tendsto (leg m u v h) l (𝓝 0) := by
      have he : Real.sqrt (d_m m 0 0) = 0 := by
        simp [d_m_diag,Real.zero_rpow (sub_pos.mpr h1).ne']
      have pair : Tendsto (fun t => (u t,v (t+h))) l (𝓝 ((0,0) : Pair)) :=
        ((zero_at_infty u).mono_left hl).prodMk_nhds (((zero_at_infty v).mono_left hl).comp ht)
      have target : Tendsto (leg m u v h) l (𝓝 (Real.sqrt (d_m m 0 0))) :=
        (hc.tendsto ((0,0) : Pair)).comp pair
      rwa [he] at target
    have e₁ := lim (l := atBot) (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
      (tendsto_atBot_add_const_right _ _ tendsto_id)
    have e₂ := lim (l := atTop) (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    obtain ⟨s,hs⟩ := eventually_atBot.mp (e₁.abs.eventually_le_const (u := δ) (by simpa using hδ))
    obtain ⟨r,hr⟩ := eventually_atTop.mp (e₂.abs.eventually_le_const (u := δ) (by simpa using hδ))
    refine ⟨max (max (-s) r) 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro t ht
    rw [lt_abs] at ht
    rcases ht with ht|ht
    · exact hr t (by linarith [le_max_right (-s) r,le_max_left (max (-s) r) (1 : ℝ)])
    · exact hs t (by linarith [le_max_left (-s) r,le_max_left (max (-s) r) (1 : ℝ)])

set_option maxHeartbeats 500000 in
theorem secant_compact {P Q : ℝ} (hg : Integrable G) (gm : Measurable G)
    (gb : OffZero G) (hp : 1 ≤ P) (hq : 1 ≤ Q) (hpq : 1 < P*Q)
    (u v : Fields) (h : ℝ) : IsCompactOperator (secOp hg hp hq u v h) := by
  let a := leg P u.1 v.1 h
  let b := leg Q u.2 v.2 h
  obtain ⟨ha,⟨A,pa,ba⟩,va⟩ := leg_bounds hp u.1 v.1 h
  obtain ⟨hb,⟨B,pb,bb⟩,vb⟩ := leg_bounds hq u.2 v.2 h
  have e : (fun t s => coeff (amplitude P Q) u v h t (t-s) * G (t-s)) =
      fun t s => a t * b s * G (t-s) := by
    ext t s
    unfold coeff amplitude sample
    rw [sub_sub_cancel,show t+h-(t-s) = s+h by ring]
    rfl
  have hf := amplitude_cont hp hq
  have hl := family_lag hg hf u v h
  rcases hp.eq_or_lt with h1|h1
  · have h2 : 1 < Q := by rwa [← h1,one_mul] at hpq
    have hc : Continuous (Function.uncurry (coeff (amplitude P Q) u v h)) :=
      hf.comp ((sample_cont u).prodMk ((sample_cont v).comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd)))
    have ht := lag_adjoint hg gm hc
      (fun t r => (box_compact u v).exists_bound_of_continuousOn hf.continuousOn
        |>.choose_spec _ (sample_mem u v t (t+h) r)) hl
    have er : (fun s t => coeff (amplitude P Q) u v h t (t-s) * G (t-s)) =
        fun s t => b s * a t * G (-(s-t)) := by
      ext s t
      exact (congrFun (congrFun e t) s).trans (by rw [neg_sub,mul_comm (a t)])
    rw [er] at ht
    have gb' : OffZero (fun r => G (-r)) := by
      intro c d h₁ h₂
      obtain ⟨C,pC,hC⟩ := gb c d h₁ h₂
      exact ⟨C,pC,fun r h₃ h₄ => hC _ (by simpa) (by simpa)⟩
    exact (IsCompactOperator.adjoint_iff _).mp
      (cut_factor (a := b) (b := a) (G := fun t => G (-t)) ht hg.comp_neg (gm.comp measurable_id.neg) gb' hb ha pb pa bb ba (vb h2))
  · have hr := lag_repr hl
    rw [e] at hr
    exact cut_factor (a := a) (b := b) (G := G) hr hg gm gb ha hb pa pb ba bb (va h1)

end Cuts

section PhysicalSpectrum

open Real (exp)
open OddReflection

variable {π : Parameters} {G : Profile} {m : ℕ} {e : Global.Space m}
    {z w : Solution π}

theorem angular_off_zero (g : Geometry π G) (he : ‖e‖ = 1)
    (hk : Angular π.T g.ω (π.A + π.B) e) : OffZero G := by
  let μ := (volume : Measure (Global.Space m)).toSphere
  let l := π.A + π.B
  have hl : 0 < l := add_pos π.a π.b
  intro a b ha _
  let S := Icc (-b) b ∩ {r : ℝ | a ≤ |r|}
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_id.abs)
  have ne (r : ℝ) (hr : r ∈ S) : r ≠ 0 := abs_pos.mp (ha.trans_le hr.2)
  have hne (r : ℝ) (hr : r ∈ S) : exp r ≠ 1 :=
    fun h => ne r hr ((Real.exp_eq_one_iff r).mp h)
  let f (r : ℝ) := exp (π.A*r) * (|exp r - 1| ^ (-l) * μ.real univ)
  have hf : ContinuousOn f S :=
    (continuous_const.mul continuous_id).rexp.continuousOn.mul
      ((((Real.continuous_exp.sub continuous_const).abs.continuousOn).rpow_const
        (fun r hr => .inl (abs_pos.mpr (sub_ne_zero.mpr (hne r hr))).ne')).mul
          continuousOn_const)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro r hr ht
  have hS : r ∈ S := ⟨abs_le.mp ht,hr⟩
  have hs : G r = exp (π.A*r) *
      (∫ θ : Directions m, riesz l (exp r • e) ((1 : ℝ) • (θ : Global.Space m)) ∂μ) := by
    have h := g.kernel r 0 (ne r hS)
    rw [mul_zero,Real.exp_zero,sub_zero] at h
    rw [← h]
    unfold μ l
    rw [hk _ _ (Real.exp_pos _) one_pos (hne r hS)]
    ring
  have hrow : ‖∫ θ : Directions m, riesz l (exp r • e) ((1 : ℝ) • (θ : Global.Space m)) ∂μ‖ ≤
      |exp r - 1| ^ (-l) * μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with θ
    have hθ : ‖(θ : Global.Space m)‖ = 1 := by simp
    have h := abs_norm_sub_norm_le (exp r • e) (θ : Global.Space m)
    rw [norm_smul,he,hθ,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one] at h
    rw [one_smul,riesz,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr (hne r hS))) h (neg_nonpos.mpr hl.le)
  rw [hs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le).trans
    ((le_abs_self (f r)).trans ((hC r hS).trans (le_max_left _ _)))

/-- Physical data for the sharp Riesz kernel. There are no singular
vectors, operator bounds, norm continuities or splitting hypotheses in
these inputs. -/
structure PhysicalData (π : Parameters) (G : Profile) extends Geometry π G where
  dim : ℕ
  axis : Global.Space dim
  unit : ‖axis‖ = 1
  dimension : n = dim
  subcritical : π.A + π.B < dim
  angular : Angular π.T ω (π.A + π.B) axis
  integrable : Integrable G

def PhysicalData.rays (g : PhysicalData π G) : Rays π.T :=
  haar_rays g.d g.mass (by rw [← g.dimension]; exact g.polar)
    g.unit (add_pos π.a π.b) g.subcritical g.angular

/-- Construction of the complete operator family from the radial kernel. -/
def familyOfSolutions (g : PhysicalData π G) (hz : Regular z) (hw : Regular w) :
    Sliding g.integrable hz hw := by
  intro h
  let L := secOp g.integrable π.p π.q (fields hz) (fields hw) h
  let c := g.coord (weightChange volume)
  let J := c.pull L
  have co : IsCompactOperator L :=
    secant_compact g.integrable g.meas (angular_off_zero g.toGeometry g.unit g.angular)
      π.p π.q π.pq _ _ h
  have cp : IsCompactOperator J :=
    (co.comp_clm (c.U : Space π.T →L[ℝ] H)).clm_comp (c.U.symm : H →L[ℝ] Space π.T)
  have rep := secant_representations g.toGeometry (weightChange volume) g.integrable hz hw h
  have wd := weights z w h
  have cw : ContinuousOn (leftWeight z w h) (Ioi 0) :=
    weight_cont π.p π.β (dilate_cont hw.cx π.A h) hz.cx
  have cv : ContinuousOn (rightWeight z w h) (Ioi 0) :=
    weight_cont π.q π.γ (dilate_cont hw.cy π.B h) hz.cy
  exact ⟨⟨J,c.U,c.change L,cp,rep.1,rep.2,
    principal (weightChange _) g.d wd.1 wd.2 cw cv cp
      (improves_riesz g.d g.rays wd.1 wd.2 rep.1)
      (improves_riesz g.d g.rays wd.2 wd.1 rep.2) (ordered_seed g.d hz)⟩,g.d,hz,hw⟩

def PhysicalData.operators (g : PhysicalData π G) (hz : Regular z) (hw : Regular w) :
    SecantOperators z w :=
  SecantSpectrum.operators (familyOfSolutions g hz hw)
    (familyOfSolutions g hz hz) (familyOfSolutions g hw hw)

def PhysicalData.spectrum (g : PhysicalData π G) (hz : Regular z) (hw : Regular w) :
    Secant.Spectrum z w := (g.operators hz hw).spectrum

def PhysicalData.sliding (g : PhysicalData π G) (hz : Regular z) (hw : Regular w) :
    SlidingInput (g.spectrum hz hw) := (g.operators hz hw).sliding

theorem PhysicalData.sameScale (g : PhysicalData π G) (hz : Regular z) (hw : Regular w)
    (bz : OriginBounds z) (bw : OriginBounds w) : ∃ h, SameScale z w h := by
  let a := familyOfSolutions g (regular_canonical hz) (regular_canonical hw)
  let b := familyOfSolutions g (regular_canonical hz) (regular_canonical hz)
  let c := familyOfSolutions g (regular_canonical hw) (regular_canonical hw)
  obtain ⟨h,he⟩ := (classification a b c (finiteCenter bz bw)).1
  exact ⟨h,(canonical_scale z w h).mp he⟩

def PhysicalData.anchor (g : PhysicalData π G) {Z : Type*} [TopologicalSpace Z] {B : Path Z}
    (profiles : B.morse 0 → Solution π)
    (reg : ∀ x, Regular (profiles x)) (bounds : ∀ x, OriginBounds (profiles x))
    (median : ∀ x y h, SameScale (profiles x) (profiles y) h → x = y) : Anchor B :=
  SecantSpectrum.anchor π g.integrable profiles reg bounds (fun _ _ => familyOfSolutions g _ _) median

end PhysicalSpectrum

/-! ## Regularity from the equations -/

section Regularity

open Real (exp)
variable {π : Parameters} {z : Solution π} {G X : Profile} {a p : ℝ}

private theorem cyl_pos (hx : Decreasing X) (a t : ℝ) : 0 < cylinder a X t :=
  mul_pos (Real.exp_pos _) (hx.1 _ (Real.exp_pos _))

private theorem cyl_mono (hx : Decreasing X) : Antitone fun t => X (exp t) :=
  fun _ _ h => hx.2 (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr h)

private theorem cyl_bound (hx : Decreasing X) (ha : 0 < a)
    (hb : Tendsto (cylinder a X) atBot (𝓝 0)) (ht : Tendsto (cylinder a X) atTop (𝓝 0)) :
    ∃ B, ∀ t, cylinder a X t ≤ B := by
  obtain ⟨s,hs⟩ := eventually_atBot.mp (hb.eventually_le_const zero_lt_one)
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.eventually_le_const zero_lt_one)
  refine ⟨max 1 (exp (a*r) * X (exp s)),fun t => ?_⟩
  rcases le_total t s with h|h
  · exact (hs t h).trans (le_max_left _ _)
  rcases le_total r t with k|k
  · exact (hr t k).trans (le_max_left _ _)
  exact le_trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left k ha.le))
    (cyl_mono hx h) (hx.1 _ (Real.exp_pos _)).le (Real.exp_pos _).le) (le_max_right _ _)

private theorem cyl_row (hg : Integrable G) (hx : Decreasing X) (ha : 0 < a) (hp : 0 < p)
    (hb : Tendsto (cylinder a X) atBot (𝓝 0)) (ht : Tendsto (cylinder a X) atTop (𝓝 0)) :
    let F (t : ℝ) := ∫ r, G r * cylinder a X (t-r) ^ p
    Continuous F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 0) := by
  let u := cylinder a X
  let f (t r : ℝ) := G r * u (t-r)^p
  have hm : Measurable u :=
    (measurable_const.mul measurable_id).exp.mul (cyl_mono hx).measurable
  have hf (t : ℝ) : AEStronglyMeasurable (f t) :=
    hg.aestronglyMeasurable.mul
      ((hm.comp (measurable_const.sub measurable_id)).pow_const p).aestronglyMeasurable
  obtain ⟨B,hB⟩ := cyl_bound hx ha hb ht
  have bound (t : ℝ) : ∀ᵐ r : ℝ, ‖f t r‖ ≤ ‖G r‖ * B^p := by
    filter_upwards with r
    have hu : 0 < u (t-r) := cyl_pos hx _ _
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu.le (hB _) hp.le) (norm_nonneg _)
  have conv {l : Filter ℝ} [l.IsCountablyGenerated] {v : Profile}
      (hv : ∀ᵐ r : ℝ, Tendsto (fun t => f t r) l (𝓝 (v r))) :
      Tendsto (fun t => ∫ r, f t r) l (𝓝 (∫ r, v r)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hf)
      (Eventually.of_forall bound) (hg.norm.mul_const (B^p)) hv
  have ends {l : Filter ℝ} [l.IsCountablyGenerated] (h : Tendsto u l (𝓝 0))
      (tr : ∀ r : ℝ, Tendsto (fun t => t-r) l l) :
      Tendsto (fun t => ∫ r, f t r) l (𝓝 0) := by
    have lim : ∀ᵐ r : ℝ, Tendsto (fun t => f t r) l (𝓝 ((fun _ => (0:ℝ)) r)) := by
      filter_upwards with r
      simpa only [Real.zero_rpow hp.ne',mul_zero,Function.comp_apply,f] using
        (tendsto_const_nhds (x := G r)).mul
          ((h.comp (tr r)).rpow_const (p := p) (.inr hp.le))
    simpa using conv (v := fun _ => 0) lim
  refine ⟨continuous_iff_continuousAt.mpr ?_,
    ends hb (fun r => tendsto_atBot_add_const_right _ (-r) tendsto_id),
    ends ht (fun r => tendsto_atTop_add_const_right _ (-r) tendsto_id)⟩
  intro t
  apply conv (v := f t)
  have ae : ∀ᵐ r : ℝ, ContinuousAt (fun s => X (exp s)) (t-r) := by
    rw [ae_iff]
    exact ((cyl_mono hx).countable_not_continuousAt.preimage
      (f := fun r => t-r) (fun x y h => by dsimp at h; linarith)).measure_zero _
  filter_upwards [ae] with r hr
  have hu : ContinuousAt u (t-r) := (continuous_const.mul continuous_id).rexp.continuousAt.mul hr
  exact tendsto_const_nhds.mul
    ((hu.tendsto.comp (tendsto_id.sub tendsto_const_nhds)).rpow_const (.inr hp.le))

private theorem from_cylinder (h : Continuous (cylinder a X)) : ContinuousOn X (Ioi 0) := by
  have c : ContinuousOn Real.log (Ioi 0) :=
    fun _ ht => (Real.continuousAt_log (ne_of_gt ht)).continuousWithinAt
  refine (((continuousOn_const (c := a)).mul c).neg.rexp.mul (h.comp_continuousOn c)).congr ?_
  intro r hr
  change X r = exp (-(a*Real.log r)) * cylinder a X (Real.log r)
  rw [cylinder,Real.exp_log hr,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem regular_of_rows (hg : Integrable G)
    (hx : cylinder π.A z.X = fun t => ∫ r, G r * cylinder π.B z.Y (t-r) ^ π.Q)
    (hy : cylinder π.B z.Y = fun t => ∫ r, G (-r) * cylinder π.A z.X (t-r) ^ π.P) :
    Regular z := by
  have cy : Continuous (cylinder π.B z.Y) ∧ Tendsto (cylinder π.B z.Y) atBot (𝓝 0) ∧
      Tendsto (cylinder π.B z.Y) atTop (𝓝 0) := by
    rw [hy]
    exact cyl_row hg.comp_neg z.x π.a (zero_lt_one.trans_le π.p) z.bot z.top
  have cx : Continuous (cylinder π.A z.X) := by
    rw [hx]
    exact (cyl_row hg z.y π.b (zero_lt_one.trans_le π.q) cy.2.1 cy.2.2).1
  exact ⟨from_cylinder cx,from_cylinder cy.1,cy.2.1,cy.2.2⟩

end Regularity

section AngularRows

open Real (exp)
open OddReflection

variable {π : Parameters} {G : Profile} {m : ℕ} {e : Global.Space m}
    {z w : Solution π}

/-- On either triangle, first choose the larger radius to be one.
This uses the physical normalization of the full surface integral. -/
theorem angular_row (g : Geometry π G) (hk : Angular π.T g.ω (π.A + π.B) e)
    {r : ℝ} (hr : r ≠ 0) :
    exp (π.B * max r 0 + π.A * max (-r) 0) * G r =
      ∫ θ : Directions m, ‖e - exp (-|r|) • (θ : Global.Space m)‖ ^ (-(π.A+π.B))
        ∂(volume : Measure (Global.Space m)).toSphere := by
  have hx : exp (-|r|) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hr))
  have he := hk 1 _ one_pos (Real.exp_pos _) hx.ne.symm
  simp only [one_smul,riesz] at he
  rw [he]
  rcases lt_or_gt_of_ne hr with h|h
  · have eq := g.kernel r 0 hr
    rw [sub_zero,mul_zero,Real.exp_zero,mul_one,g.d.symm (exp r) 1] at eq
    rw [← eq,abs_of_neg h,neg_neg,max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le)]
    rw [show π.B*0 + π.A*(-r) = -(π.A*r) by ring,Real.exp_neg]
    field_simp
  · have eq := g.kernel 0 (-r) (neg_ne_zero.mpr hr).symm
    rw [zero_sub,neg_neg,mul_zero,Real.exp_zero,mul_one] at eq
    rw [← eq,abs_of_pos h,max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le),mul_zero,add_zero,
      mul_neg,Real.exp_neg]
    field_simp

private theorem lag_tail (g : Geometry π G) (he : ‖e‖ = 1)
    (hk : Angular π.T g.ω (π.A+π.B) e) : IntegrableOn G (Icc (-1) 1)ᶜ := by
  let H := Compactness.cylG0 (fun _ => 1) π.A π.B
  have hi : Integrable H := by
    have hi' := Compactness.cylG0_tilted_integrable (j0 := fun _ => (1:ℝ))
      (C := 1) measurable_const π.a π.b zero_lt_one le_rfl le_rfl zero_lt_one
      (fun _ _ => zero_le_one) (fun t _ => by simp)
    simpa [H] using hi'
  let μ := (volume : Measure (Global.Space m)).toSphere
  let c := 1 - exp (-1)
  let l := π.A + π.B
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hl : 0 < l := add_pos π.a π.b
  refine ((hi.mul_const (c^(-l) * μ.real univ)).integrableOn (s := (Icc (-1) 1)ᶜ)).integrable.mono'
    g.meas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with r hr
  have h : 1 < |r| := lt_of_not_ge (fun h => hr (abs_le.mp h))
  have hr0 : r ≠ 0 := abs_pos.mp (zero_lt_one.trans h)
  let D := π.B * max r 0 + π.A * max (-r) 0
  have hs : ‖exp D * G r‖ ≤ c ^ (-l) * μ.real univ := by
    unfold D
    rw [angular_row g hk hr0]
    apply norm_integral_le_of_norm_le_const
    filter_upwards with θ
    have hθ : ‖(θ : Global.Space m)‖ = 1 := by simp
    have hle := norm_sub_norm_le e (exp (-|r|) • (θ : Global.Space m))
    rw [he,norm_smul,hθ,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one] at hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hc ((sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg h.le)) 1).trans hle) (neg_nonpos.mpr hl.le)
  have ee : H r = (exp D)⁻¹ := by
    simp only [H,Compactness.cylG0,hr0,↓reduceIte,mul_one,← Real.exp_neg]
    unfold D
    ring_nf
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at hs
  rw [ee,le_inv_mul_iff₀ (Real.exp_pos D)]
  exact hs

/-- The single equation at radius one controls the possible singularity
of G. A positive lower bound on a compact interval follows from
monotonicity of Y before any continuity has been established. -/
theorem lag_integrable (g : Geometry π G) (he : ‖e‖ = 1)
    (hk : Angular π.T g.ω (π.A+π.B) e)
    (hx : cylinder π.A z.X = fun t => ∫ r, G r * cylinder π.B z.Y (t-r) ^ π.Q) :
    Integrable G := by
  have hi : Integrable (fun r => G r * cylinder π.B z.Y (0-r) ^ π.Q) := by
    apply Integrable.of_integral_ne_zero
    exact (congrFun hx 0).symm.trans_ne (cyl_pos z.x _ _).ne'
  let b := exp (π.B * (-1)) * z.Y (exp 1)
  have hb : 0 < b := mul_pos (Real.exp_pos _) (z.y.1 _ (Real.exp_pos _))
  have mid : IntegrableOn G (Icc (-1) 1) := by
    refine ((hi.norm.div_const (b^π.Q)).integrableOn (s := Icc (-1) 1)).integrable.mono'
      g.meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
    have hle : b ≤ cylinder π.B z.Y (0-r) := by
      exact mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) π.b.le))
        (cyl_mono z.y (by linarith)) (z.y.1 _ (Real.exp_pos _)).le (Real.exp_pos _).le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hb _),norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans hle) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hle (zero_le_one.trans π.q))
      (norm_nonneg _)
  rw [← integrableOn_univ,← union_compl_self (Icc (-1 : ℝ) 1)]
  exact mid.union (lag_tail g he hk)

end AngularRows

/-! ## Physical hypotheses

These specify the original radial measure and spherical formula. The
atomlessness, interval support, homogeneity, integrability and spectral
properties are conclusions. No behavior of the measure at nonpositive
radii is prescribed.
-/

section Input

open OddReflection
open Real (exp)
variable {π : Parameters}

structure RieszData (π : Parameters) where
  m : ℕ
  e : Global.Space m
  unit : ‖e‖ = 1
  subcritical : π.A + π.B < m
  a : (m : ℝ) = (π.A+π.β)*(π.P+1)
  b : (m : ℝ) = (π.B+π.γ)*(π.Q+1)
  ω : ℝ
  mass : 0 < ω
  polar : base π.T = (ENNReal.ofReal ω • (volume : Measure ℝ).withDensity
    (fun r => ENNReal.ofReal (r ^ ((m:ℝ)-1)))).restrict (Ioi 0)
  measurable : Measurable (Function.uncurry π.T.K)
  symmetric : ∀ r s, π.T.K r s = π.T.K s r
  angular : Angular π.T ω (π.A+π.B) e
  mean : SphericalMean
  factor : ℝ
  pos : 0 < factor
  triangle : ∀ r s, 0 < r → r < s → π.T.K r s = factor * mean.value r s

namespace RieszData

variable (d : RieszData π)

def radialBase : RadialBase π.T := by
  let w := fun r : ℝ => ENNReal.ofReal (r ^ ((d.m:ℝ)-1))
  have hm : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  have eq : base π.T = ENNReal.ofReal d.ω •
      ((volume : Measure ℝ).restrict (Ioi 0)).withDensity w := by
    rw [d.polar,Measure.restrict_smul,restrict_withDensity measurableSet_Ioi]
  refine ⟨?_,d.symmetric,?_,d.measurable,d.mean,d.factor,d.pos,d.triangle,?_⟩
  · rw [eq]
    constructor
    intro x
    rw [Measure.smul_apply,measure_singleton,smul_zero]
  · intro a b ha hab
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    have hac : μ ≪ μ.withDensity w := by
      refine withDensity_absolutelyContinuous' hm.aemeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr _)
    have pos : 0 < μ (Ioo a b) := by
      unfold μ
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (show Ioo a b ⊆ Ioi (0:ℝ) from fun _ h => ha.trans_lt h.1)]
      exact isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hab)
    rw [eq]
    exact pos_iff_ne_zero.mpr fun h => pos.ne' ((hac.trans (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_ne_zero_iff.mpr d.mass))) h)
  · intro r s hr hrs
    rw [d.symmetric s r]
    exact d.triangle r s hr hrs

include d in
theorem homogeneous (c r s : ℝ) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    π.T.K (c*r) (c*s) = c ^ (-(π.A + π.B)) * π.T.K r s := by
  have h₀ := d.angular r s hr hs hne
  have h₁ := d.angular (c*r) (c*s) (mul_pos hc hr) (mul_pos hc hs)
    (fun h => hne (mul_left_cancel₀ hc.ne' h))
  apply mul_left_cancel₀ d.mass.ne'
  rw [← h₁, mul_left_comm d.ω,← h₀,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  rw [riesz,riesz,mul_smul,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le (norm_nonneg _)]

end RieszData
end Input

/-! ## Zonal integration for the actual surface measure -/

section Zonal

open scoped ENNReal
open Real (cos sin)
open Metric (ball)
variable {F : ℝ → ℝ≥0∞}

private def unitMass (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r^(m+1))

def angleMass (m : ℕ) (F : ℝ → ℝ≥0∞) :=
  ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (sin θ ^ m) * F (cos θ)

private def disk (F : ℝ → ℝ≥0∞) (x y : ℝ) :=
  let r := Real.sqrt (x^2+y^2)
  if r < 1 then F (x/r) else 0

private def strip (m : ℕ) (F : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  if 0 < p.2 then ENNReal.ofReal (p.2^m) * disk F p.1 p.2 else 0

private theorem planar (m : ℕ) (hf : Measurable F) :
    (∫⁻ p, strip m F p) = unitMass m * angleMass m F := by
  let u := (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal (r^(m+1)))
  let v := (Ioi (0:ℝ)).indicator (fun θ => ENNReal.ofReal (sin θ ^ m) * F (cos θ))
  have hu : Measurable u := Measurable.indicator (by fun_prop) measurableSet_Iio
  have hv : Measurable v :=
    Measurable.indicator (((Real.continuous_sin.measurable.pow_const _).ennreal_ofReal).mul
      (hf.comp Real.continuous_cos.measurable)) measurableSet_Ioi
  have he : (∫⁻ p, strip m F p) =
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, u p.1 * v p.2 := by
    rw [← lintegral_comp_polarCoord_symm]
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    rintro ⟨r,t⟩ ⟨hr,hl,ht⟩
    change 0 < r at hr
    change -Real.pi < t at hl
    change t < Real.pi at ht
    change ENNReal.ofReal r * strip m F (r*cos t,r*sin t) = u r * v t
    by_cases hp : 0 < t
    · have hs := Real.sin_pos_of_pos_of_lt_pi hp ht
      have hv' : v t = ENNReal.ofReal (sin t ^ m) * F (cos t) :=
        Set.indicator_of_mem hp _
      have hsq : Real.sqrt ((r*cos t)^2+(r*sin t)^2) = r := by
        rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le]
      simp only [strip,mul_pos hr hs,↓reduceIte,disk,hsq,mul_div_cancel_left₀ _ hr.ne',hv']
      by_cases h : r < 1
      · rw [show u r = ENNReal.ofReal (r^(m+1)) from Set.indicator_of_mem (show r ∈ Iio (1:ℝ) from h) _]
        simp only [h,↓reduceIte,mul_pow,pow_succ,ENNReal.ofReal_mul (pow_nonneg hr.le m)]
        ring
      · simp [u,h]
    · have hle := mul_nonpos_of_nonneg_of_nonpos hr.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hp) hl.le)
      simp [strip,v,hp,not_lt.mpr hle]
  rw [he,Measure.volume_eq_prod,← Measure.prod_restrict,
    lintegral_prod_mul hu.aemeasurable hv.aemeasurable]
  unfold u v
  rw [lintegral_indicator measurableSet_Iio,lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Iio,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm (Iio (1:ℝ)),Ioi_inter_Iio,
    show Ioi (0:ℝ) ∩ Ioo (-Real.pi) Real.pi = Ioo 0 Real.pi by
      ext x
      simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,(neg_lt_zero.mpr Real.pi_pos).trans h.1,h.2⟩]
  rfl

private def direction {n : ℕ} (e : Global.Space n) (F : ℝ → ℝ≥0∞) (x : Global.Space n) :=
  F (⟪e,x⟫/‖x‖)

abbrev surface (n : ℕ) := (volume : Measure (Global.Space n)).toSphere

private theorem direction_meas {n : ℕ} (e : Global.Space n) (hf : Measurable F) :
    Measurable (direction e F) :=
  hf.comp ((continuous_const.inner continuous_id).measurable.div measurable_norm)

private theorem by_surface (m : ℕ) {e : Global.Space (m+2)} (hf : Measurable F) :
    (∫⁻ x in ball (0 : Global.Space (m+2)) 1, direction e F x) =
    unitMass m * ∫⁻ θ : Directions (m+2), F ⟪e, (θ : Global.Space (m+2))⟫ ∂surface (m+2) := by
  have he : Module.finrank ℝ (Global.Space (m+2)) - 1 = m+1 := by simp [Global.Space]
  have hg : Measurable (fun θ : Directions (m+2) => F ⟪e,(θ : Global.Space (m+2))⟫) :=
    hf.comp (continuous_const.inner continuous_subtype_val).measurable
  rw [Scout4.Polar.setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo volume _ _
    (direction_meas e hf),he,← lintegral_const_mul _ hg]
  apply lintegral_congr
  intro θ
  have hθ : ‖(θ : Global.Space (m+2))‖ = 1 := by simp
  rw [unitMass,← lintegral_mul_const _ (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [zero_add,direction,real_inner_smul_right,norm_smul,hθ,
    Real.norm_of_nonneg hr.1.le,mul_one,mul_div_cancel_left₀ _ hr.1.ne']

private theorem strip_meas (m : ℕ) (hf : Measurable F) : Measurable (strip m F) := by
  unfold strip disk
  dsimp
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_snd.pow_const _).ennreal_ofReal.mul
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (hf.comp (by fun_prop)) measurable_const)) measurable_const

private theorem by_plane (m : ℕ) (hf : Measurable F) :
    (∫⁻ p : ℝ × Global.Space (m+1), disk F p.1 ‖p.2‖) =
      surface (m+1) univ * (unitMass m * angleMass m F) := by
  have hh : Measurable (fun p : ℝ × Global.Space (m+1) => disk F p.1 ‖p.2‖) := by
    unfold disk
    dsimp
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) _ measurable_const
    exact hf.comp (by fun_prop)
  have hd : Module.finrank ℝ (Global.Space (m+1)) - 1 = m := by simp [Global.Space]
  rw [← planar m hf,Measure.volume_eq_prod,lintegral_prod _ hh.aemeasurable,
    Measure.volume_eq_prod,lintegral_prod _ (strip_meas m hf).aemeasurable,
    ← lintegral_const_mul _ ((strip_meas m hf).lintegral_prod_right')]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun y : Global.Space (m+1) => disk F x ‖y‖) :=
    hh.comp ((measurable_const (a := x)).prodMk measurable_id)
  rw [Scout4.Polar.lintegral_addHaar_eq_lintegral_toSphere_lintegral_Ioi volume hfx,hd]
  rw [mul_comm,← lintegral_const]
  apply lintegral_congr
  intro θ
  have hθ : ‖(θ : Global.Space (m+1))‖ = 1 := by simp
  have he : (fun y => strip m F (x,y)) =
      (Ioi (0:ℝ)).indicator (fun y => ENNReal.ofReal (y^m) * disk F x y) := by
    ext y
    simp [strip,Set.indicator]
  rw [he,lintegral_indicator measurableSet_Ioi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [norm_smul,hθ,Real.norm_of_nonneg (le_of_lt hr),mul_one]

private abbrev Decomposition (m : ℕ) := WithLp 2 (ℝ × Global.Space (m+1))

private def rotate (m : ℕ) : Decomposition m ≃ₗᵢ[ℝ] Global.Space (m+2) := by
  have h : Module.finrank ℝ (Decomposition m) = m+2 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Global.Space (m+1))).toLinearEquiv.finrank_eq,
      Module.finrank_prod,Module.finrank_self]
    simp [Global.Space]
    omega
  exact (stdOrthonormalBasis ℝ (Decomposition m)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h))

def pole (m : ℕ) : Global.Space (m+2) :=
  rotate m (WithLp.toLp 2 (1,0))

private theorem rotate_norm (m : ℕ) (x : ℝ) (y : Global.Space (m+1)) :
    ‖rotate m (WithLp.toLp 2 (x,y))‖ = Real.sqrt (x^2 + ‖y‖^2) := by
  rw [LinearIsometryEquiv.norm_map,← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (x,y))),
    WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem pole_unit (m : ℕ) : ‖pole m‖ = 1 := by
  simp [pole]

private theorem by_product (m : ℕ) (hf : Measurable F) :
    (∫⁻ x in ball (0 : Global.Space (m+2)) 1, direction (pole m) F x) =
    (∫⁻ p : ℝ × Global.Space (m+1), disk F p.1 ‖p.2‖) := by
  have mp := (rotate m).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (Global.Space (m+1)))
  rw [← lintegral_indicator measurableSet_ball,← mp.lintegral_comp
    ((direction_meas (pole m) hf).indicator measurableSet_ball)]
  apply lintegral_congr
  rintro ⟨x,y⟩
  have e : ⟪pole m,rotate m (WithLp.toLp 2 (x,y))⟫ = x := by
    rw [pole,LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]
    simp
  simp only [Set.indicator,Function.comp_apply,Metric.mem_ball,dist_zero_right,rotate_norm,
    direction,e,disk]

private theorem unitMass_finite (m : ℕ) : unitMass m ≠ 0 ∧ unitMass m ≠ ⊤ := by
  have e := by_surface (e := pole m) m (F := fun _ => 1) measurable_const
  simp only [direction,lintegral_const,one_mul,Measure.restrict_apply_univ] at e
  constructor
  · intro h
    rw [h,zero_mul] at e
    exact (Metric.measure_ball_pos volume _ one_pos).ne' e
  · intro h
    rw [h] at e
    have hn : surface (m+2) univ ≠ 0 := by
      intro hn
      rw [hn,mul_zero] at e
      exact (Metric.measure_ball_pos volume _ one_pos).ne' e
    rw [ENNReal.top_mul hn] at e
    exact measure_ball_lt_top.ne e

/-- Distribution of one coordinate of Haar surface measure. -/
theorem zonal_integral (m : ℕ) (hf : Measurable F) :
    (∫⁻ θ : Directions (m+2), F ⟪pole m,(θ : Global.Space (m+2))⟫ ∂surface (m+2)) =
      surface (m+1) univ * angleMass m F := by
  obtain ⟨hn,ht⟩ := unitMass_finite m
  apply (ENNReal.mul_right_inj hn ht).mp
  rw [← by_surface m hf,by_product m hf,by_plane m hf,mul_left_comm]

theorem surface_pos {n : ℕ} (hn : 0 < n) : 0 < (surface n).real univ := by
  rw [surface,Measure.toSphere_real_apply_univ,show Module.finrank ℝ (Global.Space n) = n by
    simp [Global.Space]]
  exact mul_pos (by exact_mod_cast hn)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

private theorem shell_real (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    (angleMass m (fun u => ENNReal.ofReal ((1 - 2*t*u + t^2)^q))).toReal =
      Riesz.meanAngle m q t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 Real.pi)] Riesz.shell m q t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _)
      (Real.rpow_pos_of_pos (Riesz.chord_pos ht θ) _).le
  have hm : Measurable (Riesz.shell m q t) := by
    unfold Riesz.shell Riesz.chord
    fun_prop
  rw [Riesz.meanAngle,setIntegral_congr_set Ioo_ae_eq_Icc.symm,
    integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  exact (ENNReal.ofReal_mul (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le m)).symm

private theorem chord_sq {n : ℕ} {e : Global.Space n} (he : ‖e‖ = 1)
    (θ : Directions n) (t : ℝ) :
    ‖t • e - (θ : Global.Space n)‖ ^ 2 =
      1 - 2*t*⟪e,(θ : Global.Space n)⟫ + t^2 := by
  have hy : ‖(θ : Global.Space n)‖ = 1 := by simp
  rw [norm_sub_sq_real,norm_smul,he,hy,Real.norm_eq_abs,real_inner_smul_left,mul_one,
    sq_abs]
  ring

theorem zonal_real (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    (∫ θ : Directions (m+2), (1 - 2*t*⟪pole m,(θ : Global.Space (m+2))⟫ + t^2)^q
        ∂surface (m+2)) =
      (surface (m+1)).real univ * Riesz.meanAngle m q t := by
  let f (u : ℝ) := (1 - 2*t*u + t^2)^q
  have hm : Measurable f := by unfold f; fun_prop
  have hg : Measurable (fun θ : Directions (m+2) => f ⟪pole m,(θ : Global.Space (m+2))⟫) :=
    hm.comp ((continuous_const.inner continuous_subtype_val).measurable)
  have hn : 0 ≤ᵐ[surface (m+2)] (fun θ => f ⟪pole m,(θ : Global.Space (m+2))⟫) := by
    filter_upwards with θ
    change 0 ≤ (1 - 2*t*⟪pole m,(θ : Global.Space (m+2))⟫ + t^2)^q
    rw [← chord_sq (pole_unit m) θ t]
    exact Real.rpow_nonneg (sq_nonneg _) _
  change (∫ θ : Directions (m+2), f ⟪pole m,(θ : Global.Space (m+2))⟫ ∂surface (m+2)) = _
  rw [integral_eq_lintegral_of_nonneg_ae hn hg.aestronglyMeasurable,
    zonal_integral m hm.ennreal_ofReal,ENNReal.toReal_mul]
  exact congrArg ((surface (m+1)).real univ * ·) (shell_real m q ht)

end Zonal

section Model

open OddReflection
variable {n : ℕ} {e : Global.Space n} {l : ℝ}

/-- Full area in the kernel, unscaled radial Lebesgue measure in the
outer integral. Values on the diagonal are never used. -/
def haarKernel (e : Global.Space n) (l : ℝ) : RadialKernel where
  μ := volume.withDensity (fun r : ℝ => ENNReal.ofReal (r^((n:ℝ)-1)))
  K r s := ∫ θ : Directions n, riesz l (r • e) (s • (θ : Global.Space n)) ∂surface n

theorem haar_measurable (e : Global.Space n) (l : ℝ) :
    Measurable (Function.uncurry (haarKernel e l).K) := by
  change Measurable (fun p : ℝ × ℝ =>
    ∫ θ : Directions n, riesz l (p.1 • e) (p.2 • (θ : Global.Space n)) ∂surface n)
  have h : Measurable (fun p : (ℝ × ℝ) × Directions n =>
      riesz l (p.1.1 • e) (p.1.2 • (p.2 : Global.Space n))) := by
    unfold riesz
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem haar_symm (he : ‖e‖ = 1) (l r s : ℝ) :
    (haarKernel e l).K r s = (haarKernel e l).K s r := by
  apply integral_congr_ae
  filter_upwards with θ
  have ht : ‖(θ : Global.Space n)‖ = 1 := by simp
  unfold riesz
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul,norm_smul,norm_smul,ht,he]
  ring

theorem haar_polar (m : ℕ) (α : ℝ) {r s : ℝ} (hr : 0 < r) (hs : r < s) :
    (haarKernel (pole m) (((m:ℝ)+2)-α)).K r s =
      ((surface (m+1)).real univ * Riesz.meanAngle m 0 0) * Riesz.angular m α r s := by
  have h := hr.trans hs
  let q := α-((m:ℝ)+2)
  have ht : r/s ∈ Ioo (-1:ℝ) 1 :=
    ⟨(by linarith [div_pos hr h]), (div_lt_one h).mpr hs⟩
  have he : (haarKernel (pole m) (((m:ℝ)+2)-α)).K r s =
      s^q * ((surface (m+1)).real univ * Riesz.meanAngle m (q/2) (r/s)) := by
    rw [← zonal_real m (q/2) ht,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    rw [riesz,← chord_sq (pole_unit m) θ (r/s)]
    have eq : ‖r • pole m - s • (θ : Global.Space (m+2))‖ =
        s * ‖(r/s) • pole m - (θ : Global.Space (m+2))‖ := by
      have he := norm_smul s ((r/s) • pole m - (θ : Global.Space (m+2)))
      rw [Real.norm_of_nonneg h.le,smul_sub,smul_smul,mul_div_cancel₀ _ h.ne'] at he
      exact he
    rw [eq,Real.mul_rpow h.le (norm_nonneg _),neg_sub,← Real.rpow_natCast_mul
      (norm_nonneg _),show ((2:ℕ):ℝ)*(q/2) = q by norm_num; ring]
  rw [he,Riesz.angular]
  have hn := Riesz.meanAngle_pos m 0 (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)
  unfold q
  field_simp

/-- Supply the physical normalization from a single angular identity. -/
private def model (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (he : ‖e‖ = 1) (q : SphericalMean) (M : ℝ) (hM : 0 < M)
    (ht : ∀ r s, 0 < r → r < s → (haarKernel e ((n:ℝ)-E.α)).K r s = M*q.value r s) :
    RieszData (E.secantParameters (haarKernel e ((n:ℝ)-E.α)) hp hq) := by
  have hs : (E.a-E.β)+(E.b-E.γ) = (n:ℝ)-E.α := (Riesz.steinWeiss E.admissible).sumAB
  refine ⟨n,e,he,?_,?_,?_,1,one_pos,?_,haar_measurable _ _,haar_symm he _,?_,q,M,hM,ht⟩
  · exact hs.trans_lt (sub_lt_self _ E.admissible.order)
  · change (n:ℝ) = (E.a-E.β+E.β)*(E.P+1)
    rw [sub_add_cancel,Exponents.a,div_mul_cancel₀ _ (by linarith)]
  · change (n:ℝ) = (E.b-E.γ+E.γ)*(E.Q+1)
    rw [sub_add_cancel,Exponents.b,div_mul_cancel₀ _ (by linarith)]
  · rw [ENNReal.ofReal_one,one_smul]
    rfl
  · change Angular _ _ ((E.a-E.β)+(E.b-E.γ)) _
    rw [hs]
    intro r s _ _ _
    rw [one_mul]
    rfl

def polarData (m : ℕ) (E : Exponents (m+2)) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) :
    RieszData (E.secantParameters (haarKernel (pole m) (((m+2:ℕ):ℝ)-E.α)) hp hq) := by
  apply model E hp hq (pole_unit m) (.polar m E.α E.admissible.order ho)
    ((surface (m+1)).real univ * Riesz.meanAngle m 0 0)
    (mul_pos (surface_pos (Nat.succ_pos _)) (Riesz.meanAngle_pos m 0 (by norm_num)))
  intro r s hr hrs
  push_cast
  exact haar_polar m E.α hr hrs

end Model

section RaysModel

open scoped Pointwise
open OddReflection

private def antipode {n : ℕ} (θ : Directions n) : Directions n :=
  ⟨-(θ : Global.Space n),by simp⟩

private theorem antipodal (n : ℕ) : MeasurePreserving antipode (surface n) (surface n) := by
  have hm : Measurable (antipode (n := n)) :=
    measurable_subtype_coe.neg.subtype_mk
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,surface,Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have eq : Ioo (0:ℝ) 1 • (Subtype.val '' (antipode ⁻¹' s)) =
      Neg.neg ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨antipode θ,hθ,rfl⟩,by simp [antipode]⟩
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,he⟩
      have ht : antipode θ ∈ antipode ⁻¹' s := by
        change antipode (antipode θ) ∈ s
        simpa [antipode] using hθ
      refine ⟨r,hr,_,⟨antipode θ,ht,rfl⟩,?_⟩
      change r • -(θ : Global.Space n) = x
      change r • (θ : Global.Space n) = -x at he
      rw [smul_neg,he,neg_neg]
  rw [eq]
  exact (Measure.measurePreserving_neg volume).measure_preimage_emb
    (Homeomorph.neg _).measurableEmbedding _

def poleOne : Global.Space 1 := EuclideanSpace.single 0 1

theorem poleOne_unit : ‖poleOne‖ = 1 := by simp [poleOne]

private theorem two_directions (θ : Directions 1) :
    (θ : Global.Space 1) = poleOne ∨ (θ : Global.Space 1) = -poleOne := by
  have he := norm_ne_zero_iff.mp (poleOne_unit.trans_ne one_ne_zero)
  have h : (ℝ ∙ poleOne) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton he]; simp [Global.Space])
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (show (θ : Global.Space 1) ∈ ℝ ∙ poleOne from h.symm ▸ Submodule.mem_top)
  have hn : ‖(θ : Global.Space 1)‖ = 1 := by simp
  rw [← ht,norm_smul,poleOne_unit,mul_one,Real.norm_eq_abs] at hn
  rw [← ht]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with a|a <;> simp [a]

theorem haar_rays_mean (l : ℝ) {r s : ℝ} (hr : 0 < r) (hs : r < s) :
    (haarKernel poleOne l).K r s = (surface 1).real univ * Riesz.omegaOne l r s := by
  let f (θ : Directions 1) := riesz l (r • poleOne) (s • (θ : Global.Space 1))
  let a := (s-r)^(-l)
  let b := (s+r)^(-l)
  have ha (θ : Directions 1) (h : (θ : Global.Space 1) = poleOne) : f θ = a := by
    unfold f riesz a
    rw [h,← sub_smul,norm_smul,poleOne_unit,mul_one,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hs),neg_sub]
  have hb (θ : Directions 1) (h : (θ : Global.Space 1) = -poleOne) : f θ = b := by
    unfold f riesz b
    rw [h,smul_neg,sub_neg_eq_add,← add_smul,norm_smul,poleOne_unit,mul_one,
      Real.norm_of_nonneg (add_pos hr (hr.trans hs)).le,add_comm]
  have hi : Integrable f (surface 1) := by
    have hm : Measurable f := by unfold f riesz; fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (max ‖a‖ ‖b‖) ?_
    filter_upwards with θ
    rcases two_directions θ with h|h
    · rw [ha _ h]; exact le_max_left _ _
    · rw [hb _ h]; exact le_max_right _ _
  have eq (θ : Directions 1) : f θ + f (antipode θ) = a+b := by
    rcases two_directions θ with h|h
    · rw [ha _ h,hb _ (congrArg Neg.neg h)]
    · rw [hb _ h,ha _ (by simp [antipode,h]),add_comm]
  have hemb : MeasurableEmbedding (antipode (n := 1)) :=
    (antipodal 1).measurable.measurableEmbedding (fun _ _ h =>
      Subtype.ext (neg_injective (congrArg Subtype.val h)))
  have hh : (∫ θ, f θ + f (antipode θ) ∂surface 1) = (surface 1).real univ * (a+b) := by
    simp only [eq,integral_const,smul_eq_mul]
  have hi' : Integrable (fun θ => f (antipode θ)) (surface 1) :=
    ((antipodal 1).integrable_comp_emb hemb).mpr hi
  rw [integral_add hi hi'] at hh
  have hf : (∫ θ, f (antipode θ) ∂surface 1) = ∫ θ, f θ ∂surface 1 :=
    (antipodal 1).integral_comp hemb f
  rw [hf] at hh
  change (∫ θ, f θ ∂surface 1) = (surface 1).real univ * ((a+b)/2)
  linarith

end RaysModel

section Standard

/-- A chosen unit direction in every admissible dimension. The zero
case is unreachable under the critical hyperbola assumptions. -/
def standardPole : (n : ℕ) → Global.Space n
  | 0 => 0
  | 1 => poleOne
  | m+2 => pole m

abbrev standardKernel {n : ℕ} (E : Exponents n) :=
  haarKernel (standardPole n) ((n:ℝ)-E.α)

abbrev standardParameters {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) :=
  E.secantParameters (standardKernel E) hp hq

def rayData (E : Exponents 1) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) :
    RieszData (standardParameters E hp hq) := by
  exact model E hp hq poleOne_unit
    (.rays (((1:ℕ):ℝ)-E.α) (sub_pos.mpr E.admissible.subdim))
    ((surface 1).real univ) (surface_pos one_pos)
    (fun _ _ hr hs => haar_rays_mean _ hr hs)

/-- Physical model generated from the exponents alone. -/
def standardData {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2) :
    RieszData (standardParameters E hp hq) := by
  match n with
  | 0 => have h := E.admissible.dim; norm_num at h
  | 1 => exact rayData E hp hq
  | m+2 => exact polarData m E hp hq ho

end Standard

/-! ## Unit singular vectors in physical coordinates -/

section UnitVectors

variable {π : Parameters} {z w : Solution π} {h : ℝ} {L : Op}

/-- The two differences have the *same* positive norm, so one
common scaling preserves both operator equations. -/
theorem Slice.unit_vectors (a : Slice z w h L) (hd : ¬ SameScale z w h) :
    ∃ (c : ℝ) (x y : Space π.T), 0 < c ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      a.J y = x ∧ (a.J†) x = y ∧
      x =ᵐ[base π.T] c • leftVec z w h ∧ y =ᵐ[base π.T] c • rightVec z w h := by
  obtain ⟨u,v,hu,_,hl,hr,el,er⟩ :=
    physical_pair a.rz a.rw' (unit_pair hd) a.repr a.reprAdj
  have hp := norm_pos_iff.mpr hu
  have en : ‖v‖ = ‖u‖ := by
    have e := ContinuousLinearMap.adjoint_inner_left a.J v u
    rw [hr,hl,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    nlinarith [norm_nonneg v]
  refine ⟨‖u‖⁻¹,‖u‖⁻¹ • u,‖u‖⁻¹ • v,inv_pos.mpr hp,?_,?_,by rw [map_smul,hl],
    by rw [map_smul,hr],?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  · rw [norm_smul,en,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  · filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ u,el] with r he he'
    rw [he,Pi.smul_apply,Pi.smul_apply,he']
  · filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ v,er] with r he he'
    rw [he,Pi.smul_apply,Pi.smul_apply,he']

end UnitVectors

/-! ## Median-pinned profiles in the cylinder space -/

section Pinned

variable {π : Parameters}

private theorem dilate_twice (a k h : ℝ) (X : Profile) :
    dilate a k (dilate a h X) = dilate a (k+h) X := by
  funext r
  simp only [dilate,mul_add,Real.exp_add]
  rw [← mul_assoc (Real.exp h),mul_comm (Real.exp h) (Real.exp k)]
  simp only [mul_assoc]

/-- Sliding stays inside the type of solutions, with no extra
differentiability hypothesis on the two profiles. -/
def translated (z : Solution π) (h : ℝ) : Solution π where
  X := dilate π.A h z.X
  Y := dilate π.B h z.Y
  x := z.x.shift _ _
  y := z.y.shift _ _
  eqX k := by rw [dilate_twice,dilate_twice]; exact z.eqX _
  eqY k := by rw [dilate_twice,dilate_twice]; exact z.eqY _
  energyX k := by rw [dilate_twice]; exact z.energyX _
  energyY k := by rw [dilate_twice]; exact z.energyY _
  bot := by
    have he : cylinder π.A (dilate π.A h z.X) = fun t => cylinder π.A z.X (t+h) :=
      funext fun t => (cylinder_shift _ _ _ _).symm
    rw [he]
    exact z.bot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  top := by
    have he : cylinder π.A (dilate π.A h z.X) = fun t => cylinder π.A z.X (t+h) :=
      funext fun t => (cylinder_shift _ _ _ _).symm
    rw [he]
    exact z.top.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

/-- The actual normalized initial set. Equality here ignores the
value chosen at the physical center and all negative radii. -/
def normalizedFiber (π : Parameters) : Set Fields :=
  {u | ∃ z : Solution π,
    (u.1 : Profile) = cylinder π.A z.X ∧ (u.2 : Profile) = cylinder π.B z.Y ∧
      MorseCompactness.medianIntegral (fun t => u.1 t ^ (π.P+1)) 0 = 0}

private theorem pinned_ext {u v : Fields} {z w : Solution π}
    (hu : (u.1 : Profile) = cylinder π.A z.X) (hv : (u.2 : Profile) = cylinder π.B z.Y)
    (hu' : (v.1 : Profile) = cylinder π.A w.X) (hv' : (v.2 : Profile) = cylinder π.B w.Y)
    (hx : EqOn w.X z.X (Ioi 0)) (hy : EqOn w.Y z.Y (Ioi 0)) : u = v := by
  apply Prod.ext
  · ext t
    rw [congrFun hu t,congrFun hu' t,cylinder,cylinder,hx (Real.exp_pos t)]
  · ext t
    rw [congrFun hv t,congrFun hv' t,cylinder,cylinder,hy (Real.exp_pos t)]

theorem pinned_exists (z : Solution π) (hz : ∀ w : Solution π, Regular w)
    (hi : Integrable (fun t => cylinder π.A z.X t ^ (π.P+1))) :
    (normalizedFiber π).Nonempty := by
  obtain ⟨h,hh,_⟩ := MorseCompactness.existsUnique_shift_median_zero
    (ae_of_all _ (cyl_pos z.x π.A)) hi
  refine ⟨fields (hz (translated z h)),translated z h,rfl,rfl,?_⟩
  have he : cylinder π.A (translated z h).X = fun t => cylinder π.A z.X (t+h) :=
    funext fun t => (cylinder_shift _ _ _ _).symm
  change MorseCompactness.medianIntegral (fun t => cylinder π.A (translated z h).X t ^
    (π.P+1)) 0 = 0
  rw [he]
  exact hh

end Pinned

/-! ## From the physical equations to the Haar kernel -/

section PhysicalRows

open OddReflection
open Real (exp)
variable {n : ℕ} {e : Global.Space n} {l β γ P Q : ℝ} {U V : Global.Space n → ℝ}

theorem standardPole_unit (hn : 1 ≤ n) : ‖standardPole n‖ = 1 := by
  match n with
  | 0 => omega
  | 1 => exact poleOne_unit
  | m+2 => exact pole_unit m

private theorem radial_view (he : ‖e‖ = 1) (hu : MovingPlanes.Row l β γ Q U V)
    (hr : MovingPlanes.RadialStrict (MovingPlanes.X l γ Q V)) :
    ∀ x, x ≠ 0 → U x =
      physical β (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) ‖x‖ := by
  intro x hx
  rw [hu x hx]
  unfold physical factor MovingPlanes.ray
  rw [hr.1 (x := x) (y := ‖x‖ • e) (by simp [norm_smul,he])]

/-- Disintegrate an actual potential along the two factors of the
polar homeomorphism. Its nonzero value forces absolute integrability. -/
theorem haar_equation (hn : 1 ≤ n) {Y : Profile}
    (hv : ∀ x, x ≠ 0 → V x = physical γ Y ‖x‖)
    (hx : Decreasing (MovingPlanes.ray e (MovingPlanes.X l γ Q V))) :
    Equation (haarKernel e l) (source γ Q Y)
      (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  intro r hr
  let μ := (volume : Measure (Global.Space n))
  let ν := Measure.volumeIoiPow (n-1)
  let F (x : Global.Space n) := riesz l (r • e) x * MovingPlanes.source γ Q V x
  let g (p : Directions n × Ray) :=
    riesz l (r • e) ((p.2 : ℝ) • (p.1 : Global.Space n)) * source γ Q Y p.2
  have hdim : Module.finrank ℝ (Global.Space n) = n := by simp [Global.Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  have eq : g ∘ homeomorphUnitSphereProd (Global.Space n) =
      fun x : ({(0 : Global.Space n)}ᶜ : Set (Global.Space n)) => F (x : Global.Space n) := by
    ext x
    have h : (x : Global.Space n) ≠ 0 := x.2
    simp [g,F,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),
      MovingPlanes.source,hv _ h,source,factor]
  have he : MovingPlanes.ray e (MovingPlanes.X l γ Q V) r =
      ∫ p, g p ∂μ.toSphere.prod ν := by
    rw [← mp.integral_comp (Homeomorph.measurableEmbedding _) g]
    have hc : (∫ x : ({(0 : Global.Space n)}ᶜ : Set (Global.Space n)), F (x : Global.Space n)
        ∂(μ.comap Subtype.val)) = MovingPlanes.ray e (MovingPlanes.X l γ Q V) r := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
      rfl
    exact hc.symm.trans (integral_congr_ae (EventuallyEq.of_eq eq.symm))
  have hi := Integrable.of_integral_ne_zero (he.symm.trans_ne (hx.1 r hr).ne')
  have hm : base (haarKernel e l) = ν.map Subtype.val := by
    have h := radial_map (T := haarKernel e l) (ω := 1) hn
      (by rw [ENNReal.ofReal_one,one_smul]; rfl)
    simpa using h
  have hh : MovingPlanes.ray e (MovingPlanes.X l γ Q V) r =
      ∫ s, (haarKernel e l).K r s * source γ Q Y s ∂base (haarKernel e l) := by
    rw [he,integral_prod_symm g hi,hm,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integral_map]
    simp only [g,integral_mul_const]
    rfl
  exact ⟨Integrable.of_integral_ne_zero (hh.symm.trans_ne (hx.1 r hr).ne'),hh⟩

private theorem potential_measurable (h : MovingPlanes.Regular V) :
    Measurable (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) := by
  have m : Measurable (fun p : ℝ × Global.Space n =>
      riesz l (p.1 • e) p.2 * MovingPlanes.source γ Q V p.2) := by
    unfold riesz MovingPlanes.source
    have := h.meas
    fun_prop
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem cylinder_to_energy {π : Parameters} (d : RieszData π) {a : ℝ} {X : Profile}
    (hn : (d.m : ℝ) = (a+β)*(P+1)) (hx : ∀ r, 0 < r → 0 < X r) (hm : Measurable X)
    (hi : Integrable (fun t => cylinder a X t ^ (P+1))) :
    Energy π.T.μ β P X := by
  refine ⟨(measurable_id.pow_const (-β)).mul hm,?_⟩
  have mp : MeasurePreserving exp (logVolume d.m d.ω) (base π.T) :=
    ⟨Real.measurable_exp,exp_map d.mass d.polar⟩
  apply (mp.integrable_comp_emb exp_emb (g := fun r => physical β X r ^ (P+1))).mp
  apply (integrable_withDensity_iff_integrable_smul' (jac_meas d.m d.ω).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  refine (hi.const_mul d.ω).congr (ae_of_all _ fun t => ?_)
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [jac_sq d.mass,mul_assoc]
  congr 1
  simp only [cylinder,physical,factor,← Real.exp_mul,
    Real.mul_rpow (Real.exp_pos _).le (hx _ (Real.exp_pos _)).le,← mul_assoc,← Real.exp_add]
  rw [hn]
  ring_nf

theorem shifted_energy {π : Parameters} (d : RieszData π) {a : ℝ} {X : Profile}
    (hn : (d.m : ℝ) = (a+β)*(P+1)) (hx : Decreasing X) (hm : Measurable X)
    (hi : Integrable (fun t => cylinder a X t ^ (P+1))) (h : ℝ) :
    Energy π.T.μ β P (dilate a h X) := by
  refine cylinder_to_energy d hn (hx.shift a h).1
    (measurable_const.mul (hm.comp (measurable_const.mul measurable_id))) ?_
  refine ((measurePreserving_add_right volume h).integrable_comp_of_integrable hi).congr
    (ae_of_all _ fun t => ?_)
  change cylinder a X (t+h) ^ (P+1) = _
  rw [cylinder_shift]
  rfl

theorem canonical_radialAt {π : Parameters} {z : Solution π} {u : Global.Pair n}
    {E : Exponents n} {c : Global.Space n} (h : E.radialAt c u z) :
    E.radialAt c u (canonical z) := by
  refine ⟨h.1,fun x hx => ?_⟩
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  change u.1 x = physical E.β (fill z.X) ‖x-c‖ ∧ u.2 x = physical E.γ (fill z.Y) ‖x-c‖
  simp only [physical,fill_pos hp]
  exact h.2 x hx

end PhysicalRows

/-! ## Dilation of the physical equations -/

section Scaling

open Real (exp)
variable {π : Parameters}

namespace RieszData
variable (d : RieszData π)

private theorem shift_integral (f : Profile) (h : ℝ) :
    (∫ r, f r ∂base π.T) = exp (d.m*h) * ∫ r, f (exp h*r) ∂base π.T := by
  have mp : MeasurePreserving exp (logVolume d.m d.ω) (base π.T) :=
    ⟨Real.measurable_exp,exp_map d.mass d.polar⟩
  have hd := (jac_meas d.m d.ω).ennreal_ofReal
  have ht : ∀ᵐ t : ℝ, ENNReal.ofReal (jac d.m d.ω t ^ 2) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [← mp.integral_comp exp_emb,← mp.integral_comp exp_emb,logVolume,
    integral_withDensity_eq_integral_toReal_smul hd ht,
    integral_withDensity_eq_integral_toReal_smul hd ht,← integral_const_mul,
    ← integral_add_right_eq_self (μ := volume)
      (fun t => (ENNReal.ofReal (jac d.m d.ω t ^ 2)).toReal • f (exp t)) h]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul,smul_eq_mul,jac_sq d.mass,jac_sq d.mass,mul_add,Real.exp_add,
    Real.exp_add,mul_comm (exp t) (exp h)]
  ring

include d in
theorem shift_equation {X Y : Profile} {a b γ q : ℝ}
    (hs : π.A + π.B = a+b) (hn : (d.m:ℝ) = (b+γ)*(q+1))
    (hx : Decreasing X) (hy : Decreasing Y) (hg : 0 ≤ γ)
    (he : Equation π.T (source γ q Y) X) (h : ℝ) :
    Equation π.T (source γ q (dilate b h Y)) (dilate a h X) := by
  intro r hr
  have hv := Real.exp_pos h
  have ht := (he _ (mul_pos hv hr)).2
  change X _ = ∫ s, π.T.K (exp h*r) s * source γ q Y s ∂base π.T at ht
  have eq : dilate a h X r =
      ∫ s, π.T.K r s * source γ q (dilate b h Y) s ∂base π.T := by
    rw [dilate,ht,d.shift_integral _ h,← integral_const_mul,← integral_const_mul]
    let _ := d.radialBase.atom
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (base π.T).ae_ne r] with s hs' hne
    have hp : 0 < s := hs'
    have hp' := (hy.phys hg).1 _ (mul_pos hv hp)
    rw [d.homogeneous _ _ _ hv hr hp (Ne.symm hne),hs,source,source,
      physical_dilate b γ h Y hp,Real.mul_rpow (Real.rpow_pos_of_pos hv _).le hp'.le,
      Secant.factor,Secant.factor,Real.mul_rpow hv.le hp.le,← Real.rpow_mul hv.le]
    simp only [← Real.exp_mul]
    rw [hn]
    have hc : exp (a*h) * exp ((b+γ)*(q+1)*h) * exp (h * -(a+b)) * exp (h * -γ) =
        exp (h*((b+γ)*q)) := by
      simp only [← Real.exp_add]
      ring_nf
    linear_combination (π.T.K r s * s^(-γ) * physical γ Y (exp h*s) ^ q) * hc
  exact ⟨Integrable.of_integral_ne_zero (eq.symm.trans_ne ((hx.shift a h).1 r hr).ne'),eq⟩

end RieszData
end Scaling

section SolutionData
variable {π : Parameters}
namespace RieszData
variable (d : RieszData π)

/-- Construct a core solution from the two *unshifted* equations and
two finite cylinder energies. All translated rows and both limits
follow from the critical identities. -/
def solution {X Y : Profile}
    (hx : Decreasing X) (hy : Decreasing Y) (mx : Measurable X) (my : Measurable Y)
    (ex : Equation π.T (source π.γ π.Q Y) X) (ey : Equation π.T (source π.β π.P X) Y)
    (ix : Integrable (fun t => cylinder π.A X t ^ (π.P+1)))
    (iy : Integrable (fun t => cylinder π.B Y t ^ (π.Q+1))) : Solution π := by
  have hl := TailsAndChart.cylinder_limits π.a (show 0 < π.P+1 by linarith [π.p]) hx ix
  exact ⟨X,Y,hx,hy,d.shift_equation rfl d.b hx hy π.gamma ex,
    d.shift_equation (add_comm π.A π.B) d.a hy hx π.beta ey,
    shifted_energy d d.a hx mx ix,shifted_energy d d.b hy my iy,hl.1,hl.2⟩

end RieszData
end SolutionData

section Realization
variable {n : ℕ} {E : Exponents n}

private theorem moving_data {a β γ P Q l : ℝ} {U V : Global.Space n → ℝ}
    {e : Global.Space n} (he : ‖e‖ = 1) (hp : 1 ≤ P)
    (h : MovingPlanes.PhysicalFacts a β P U (MovingPlanes.X l γ Q V))
    (hV : MovingPlanes.Regular V) :
    Decreasing (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) ∧
    Measurable (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) ∧
    Integrable (fun t => cylinder (a-β) (MovingPlanes.ray e (MovingPlanes.X l γ Q V)) t
      ^ (P+1)) := by
  obtain ⟨_,hx,heq,hpr⟩ := h.2.2.2.2.2 e he
  refine ⟨hx,potential_measurable hV,?_⟩
  rw [← heq]
  exact hpr.2.2.2.2.2.2.2.1 _ (by linarith)

/-- From an a.e. weighted solution to physical representatives and
a radial solution for the explicit Haar kernel of the same exponents. -/
theorem standard_realization (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    (hw : 0 < E.β + E.γ) {u : Global.Pair n} (hu : E.solves u) :
    ∃ (z : Solution (standardParameters E hp hq)) (v : Global.Pair n),
      E.radialAt 0 v z ∧ u.1 =ᵐ[volume] v.1 ∧ u.2 =ᵐ[volume] v.2 := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he := standardPole_unit hn
  obtain ⟨U,V,eu,ev,ru,rv,hU,hV⟩ := MovingPlanes.weighted_solutions E hw hu
  have vx := radial_view he ru hU.2.2.1
  have vy := radial_view he rv hV.2.2.1
  obtain ⟨hx,mx,ix⟩ := moving_data he hp hU hV.1
  obtain ⟨hy,my,iy⟩ := moving_data he hq hV hU.1
  refine ⟨(standardData E hp hq ho).solution hx hy mx my
    (haar_equation hn vy hx) (haar_equation hn vx hy) ix iy,(U,V),⟨fun _ => rfl,?_⟩,eu,ev⟩
  intro x hx'
  rw [sub_zero]
  exact ⟨vx x hx',vy x hx'⟩

end Realization

/-! ## Physical data with one rearranged component -/

section Star

open OddReflection Rearrangement
open PDE.Analysis.Rearrangement Papers.arxiv_2607_05922
variable {n : ℕ} {e : Global.Space n} {E : Exponents n}

private theorem rays_measurable {f : Profile} {l : ℝ} (hf : Measurable f) :
    Measurable (radialRiesz e l f) := by
  have hm : Measurable (fun p : ℝ × Global.Space n =>
      riesz l (p.1 • e) p.2 * f ‖p.2‖) :=
    (((measurable_fst.smul measurable_const).sub measurable_snd).norm.pow_const _).mul
      (hf.comp measurable_snd.norm)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem star_measurable (z : Global.Pair n) :
    Measurable (starX E e z) ∧ Measurable (starY E e z) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hv : Measurable (fun r : ℝ => realStar z.2 (r • e)) :=
    (measurable_symmDecr volume _).ennreal_toReal.comp (continuous_id.smul continuous_const).measurable
  have hx : Measurable (starX E e z) := rays_measurable
    ((measurable_id.pow_const (-E.γ)).mul (hv.pow_const E.Q))
  exact ⟨hx,rays_measurable ((measurable_id.pow_const (-E.β)).mul
    (((measurable_id.pow_const (-E.β)).mul hx).pow_const E.P))⟩

private theorem star_row {β γ q : ℝ} {X Y : Profile} (hn : 1 ≤ n)
    (he : ‖e‖ = 1) (hx : Decreasing X)
    (h : (fun x : Global.Space n => physical β X ‖x‖) =
      E.potential β γ (fun x => physical γ Y ‖x‖ ^ q)) :
    Equation (haarKernel e ((n:ℝ)-E.α)) (source γ q Y) X := by
  let V := fun x : Global.Space n => physical γ Y ‖x‖
  let Z := MovingPlanes.ray e (MovingPlanes.X ((n:ℝ)-E.α) γ q V)
  have eq (r : ℝ) (hr : 0 < r) : X r = Z r := by
    have hh := congrFun h (r • e)
    simp only [physical,factor,Exponents.potential,norm_smul,he,mul_one,
      Real.norm_of_nonneg hr.le] at hh
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-β)).ne'
    rw [hh]
    unfold Z MovingPlanes.ray MovingPlanes.X MovingPlanes.source V
    simp only [physical,factor,mul_assoc]
  have hz : Decreasing Z := by
    refine ⟨fun r hr => (hx.1 r hr).trans_eq (eq r hr),?_⟩
    intro r hr s hs hrs
    rw [← eq _ hr,← eq _ hs]
    exact hx.2 hr hs hrs
  intro r hr
  rw [eq r hr]
  exact haar_equation hn (Y := Y) (V := V) (fun _ _ => rfl) hz r hr

theorem physical_memLp_iff {X : Profile} {β m : ℝ} (E : Exponents n)
    (hp : 1 ≤ m) (hx : ∀ r, 0 < r → 0 < X r) (hm : Measurable (physical β X)) :
    MemLp (fun x : Global.Space n => physical β X ‖x‖) (ENNReal.ofReal (m+1)) volume ↔
      Energy (standardKernel E).μ β m X := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hp' : 0 < m+1 := by linarith
  have hf : Measurable (fun x : Global.Space n => physical β X ‖x‖) := hm.comp measurable_id.norm
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp'.le]
  let f := fun r => physical β X r ^ (m+1)
  have hh : (fun x : Global.Space n => ‖physical β X (‖x‖)‖ ^ (m+1)) =ᵐ[volume]
      (fun x => f ‖x‖) := by
    filter_upwards [volume.ae_ne (0 : Global.Space n)] with y hy
    exact congrArg (fun u : ℝ => u^(m+1)) (Real.norm_of_nonneg
      (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) (-β))
        (hx _ (norm_pos_iff.mpr hy))).le)
  have hdim : Module.finrank ℝ (Global.Space n) = n := by simp [Global.Space]
  rw [integrable_congr hh,integrable_fun_norm_addHaar volume (f := f),hdim,
    Energy,and_iff_right hm]
  change IntegrableOn _ _ _ ↔ IntegrableOn f (Ioi 0)
    (volume.withDensity (fun r : ℝ => ENNReal.ofReal (r^((n:ℝ)-1))))
  rw [IntegrableOn,IntegrableOn,restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp'' : 0 < r := hr
  simp only [show (n:ℝ)-1 = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub hn,Nat.cast_one],
    Real.rpow_natCast,ENNReal.toReal_ofReal (pow_nonneg hp''.le _)]

end Star

/-! ## An initial fiber specified by the equations -/

section RawFiber

open Real (exp log)
variable {π : Parameters}

def unroll (a : ℝ) (u : C₀(ℝ,ℝ)) : Profile :=
  fun r => exp (-(a*log r)) * u (log r)

theorem unroll_measurable (a : ℝ) (u : C₀(ℝ,ℝ)) : Measurable (unroll a u) :=
  ((measurable_const.mul Real.measurable_log).neg.exp).mul
    (u.continuous.measurable.comp Real.measurable_log)

theorem roll_unroll (a : ℝ) (u : C₀(ℝ,ℝ)) : cylinder a (unroll a u) = u := by
  funext t
  rw [cylinder,unroll,Real.log_exp,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- The equations in this set definition are imposed only at shift
zero, with no separate assumptions on the row integrals. -/
def radialFiber (π : Parameters) : Set Fields :=
  {u | let X := unroll π.A u.1
       let Y := unroll π.B u.2
       Decreasing X ∧ Decreasing Y ∧
       (∀ r, 0 < r → X r = ∫ s, π.T.K r s * source π.γ π.Q Y s ∂base π.T) ∧
       (∀ r, 0 < r → Y r = ∫ s, π.T.K r s * source π.β π.P X s ∂base π.T) ∧
       Integrable (fun t => u.1 t ^ (π.P+1)) ∧ Integrable (fun t => u.2 t ^ (π.Q+1)) ∧
       MorseCompactness.medianIntegral (fun t => u.1 t ^ (π.P+1)) 0 = 0}

theorem RieszData.radial_subset (d : RieszData π) :
    radialFiber π ⊆ normalizedFiber π := by
  rintro u ⟨hx,hy,ex,ey,ix,iy,hp⟩
  let X := unroll π.A u.1
  let Y := unroll π.B u.2
  have ex' : Equation π.T (source π.γ π.Q Y) X :=
    fun r hr => ⟨Integrable.of_integral_ne_zero
      ((ex r hr).symm.trans_ne (hx.1 r hr).ne'),ex r hr⟩
  have ey' : Equation π.T (source π.β π.P X) Y :=
    fun r hr => ⟨Integrable.of_integral_ne_zero
      ((ey r hr).symm.trans_ne (hy.1 r hr).ne'),ey r hr⟩
  refine ⟨d.solution hx hy (unroll_measurable _ _) (unroll_measurable _ _) ex' ey'
    (by rw [roll_unroll]; exact ix) (by rw [roll_unroll]; exact iy),
    (roll_unroll _ _).symm,(roll_unroll _ _).symm,hp⟩

end RawFiber

theorem orbit_congr {n : ℕ} {E : Exponents n} {a b : ℝ} {u v u' v' : Global.Pair n}
    (ex : u.1 =ᵐ[volume] u'.1) (ey : u.2 =ᵐ[volume] u'.2)
    (fx : v.1 =ᵐ[volume] v'.1) (fy : v.2 =ᵐ[volume] v'.2)
    (h : E.orbit a b u' v') : E.orbit a b u v := by
  obtain ⟨ρ,hρ,c,hc,hx,hy⟩ := h
  have ha : Measure.QuasiMeasurePreserving (fun x : Global.Space n => ρ • x) volume volume := by
    refine ⟨measurable_const_smul ρ,?_⟩
    rw [Measure.map_addHaar_smul volume hρ.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hm := ha.comp (measurePreserving_sub_right volume c).quasiMeasurePreserving
  refine ⟨ρ,hρ,c,hc,?_,?_⟩
  · filter_upwards [fx,hx,hm.ae_eq_comp ex] with x he he' he''
    change u.1 (ρ • (x-c)) = u'.1 (ρ • (x-c)) at he''
    rw [he,he',he'']
  · filter_upwards [fy,hy,hm.ae_eq_comp ey] with x he he' he''
    change u.2 (ρ • (x-c)) = u'.2 (ρ • (x-c)) at he''
    rw [he,he',he'']

/-! ## Sharp monotonicity at the linear endpoints -/

section StrictWeights

variable {π : Parameters} {X Y : Profile} {β m : ℝ}

private theorem strict_divided {x y X Y : ℝ} (hm : 1 < m) (hx : 0 < x) (hy : 0 < y)
    (h : x < X) (k : y < Y) : d_m m x y < d_m m X Y := by
  let c := min (X/x) (Y/y)
  have hc : 1 < c := lt_min ((one_lt_div hx).mpr h) ((one_lt_div hy).mpr k)
  have hp := zero_lt_one.trans hc
  have hz : c*x ≤ X := (le_div_iff₀ hx).mp (min_le_left _ _)
  have hw : c*y ≤ Y := (le_div_iff₀ hy).mp (min_le_right _ _)
  calc
    _ < c^(m-1) * d_m m x y := lt_mul_of_one_lt_left
      (d_m_pos (zero_lt_one.trans hm) hx hy) (Real.one_lt_rpow hc (sub_pos.mpr hm))
    _ = d_m m (c*x) (c*y) := (homogeneity hx hy hp).symm
    _ ≤ _ := d_m_mono hm.le (mul_pos hp hx).le (mul_pos hp hy).le hz hw

private theorem strict_shift (hx : StrictAntiOn X (Ioi 0)) (a h : ℝ) :
    StrictAntiOn (dilate a h X) (Ioi 0) := by
  intro r hr s hs hrs
  exact mul_lt_mul_of_pos_left (hx (mul_pos (Real.exp_pos h) (show 0 < r from hr))
    (mul_pos (Real.exp_pos h) (show 0 < s from hs))
    (mul_lt_mul_of_pos_left hrs (Real.exp_pos h))) (Real.exp_pos _)

theorem exact_weight (hm : 1 ≤ m) (hb : 0 ≤ β)
    (hx : Decreasing X) (hy : Decreasing Y)
    (hx' : StrictAntiOn X (Ioi 0)) (hy' : StrictAntiOn Y (Ioi 0)) :
    (m = 1 ∧ β = 0 ∧ multiplier β m X Y = 1) ∨
    ((1 < m ∨ 0 < β) ∧ StrictAntiOn (multiplier β m X Y) (Ioi 0)) := by
  rcases hb.eq_or_lt with rfl|hβ
  · rcases hm.eq_or_lt with rfl|h
    · left
      refine ⟨rfl,rfl,?_⟩
      funext r
      simp [multiplier,d_m_one,factor]
    · right
      refine ⟨.inl h,?_⟩
      intro r hr s hs hrs
      simpa [multiplier,physical,factor] using
        strict_divided h (hx.1 s hs) (hy.1 s hs) (hx' hr hs hrs) (hy' hr hs hrs)
  · right
    refine ⟨.inr hβ,?_⟩
    intro r hr s hs hrs
    have a := hx.phys hb
    have b := hy.phys hb
    have h1 : factor β s ^ 2 < factor β r ^ 2 := by
      have u : 0 < s := hs
      exact pow_lt_pow_left₀ (Real.rpow_lt_rpow_of_neg (show 0 < r from hr) hrs
        (neg_neg_of_pos hβ)) (Real.rpow_pos_of_pos u _).le (by norm_num)
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1
      (d_m_mono hm (a.1 s hs).le (b.1 s hs).le (a.2 hr hs hrs.le) (b.2 hr hs hrs.le))
      (sq_nonneg _) (d_m_pos (zero_lt_one.trans_le hm) (a.1 _ hr) (b.1 _ hr))

private theorem strict_row (a : Rays π.T) (hy : Decreasing Y) (hx : ∀ r, 0 < r → 0 < X r)
    (hm : 1 ≤ m) (hb : 0 ≤ β) (he : Energy π.T.μ β m Y)
    (eq : Equation π.T (source β m Y) X) : StrictAntiOn X (Ioi 0) := by
  have hd := Rearrangement.source_decreasing hb (zero_lt_one.trans_le hm) hy
  have hf : Measurable (source β m Y) :=
    (measurable_id.pow_const (-β)).mul (he.1.pow_const m)
  have ht (r : ℝ) (hr : 0 < r) :
      X r = Rearrangement.radialRiesz a.e a.l (source β m Y) r :=
    (eq r hr).2.trans (a.transfer _ hf (fun s hs => (hd.1 s hs).le) r hr (eq r hr).1)
  exact (Rearrangement.riesz_decreasing a.unit a.pos a.lt hd ht
    (fun r hr => Integrable.of_integral_ne_zero ((ht r hr).symm.trans_ne (hx r hr).ne'))).2

variable (d : RieszData π)

include d in
theorem RieszData.strict_profiles (z : Solution π) :
    StrictAntiOn z.X (Ioi 0) ∧ StrictAntiOn z.Y (Ioi 0) := by
  let a := haar_rays d.radialBase d.mass d.polar d.unit (add_pos π.a π.b)
    d.subcritical d.angular
  exact ⟨strict_row (π := π) a z.y z.x.1 π.q π.gamma (by simpa using z.energyY 0)
    (by simpa using z.eqX 0),strict_row (π := π) a z.x z.y.1 π.p π.beta
    (by simpa using z.energyX 0) (by simpa using z.eqY 0)⟩

include d in
theorem RieszData.strict_weights (z w : Solution π) (h : ℝ) :
    ((π.P = 1 ∧ π.β = 0 ∧ leftWeight z w h = 1) ∨
      ((1 < π.P ∨ 0 < π.β) ∧ StrictAntiOn (leftWeight z w h) (Ioi 0))) ∧
    ((π.Q = 1 ∧ π.γ = 0 ∧ rightWeight z w h = 1) ∨
      ((1 < π.Q ∨ 0 < π.γ) ∧ StrictAntiOn (rightWeight z w h) (Ioi 0))) := by
  have hz := d.strict_profiles z
  have hw := d.strict_profiles w
  exact ⟨exact_weight π.p π.beta (w.x.shift _ _) z.x (strict_shift hw.1 _ _) hz.1,
    exact_weight π.q π.gamma (w.y.shift _ _) z.y (strict_shift hw.2 _ _) hz.2⟩

end StrictWeights

/-! ## Inverse passage to the physical equations -/

section Inverse

open Rearrangement
variable {n : ℕ} {E : Exponents n}

def physicalPair {hp : 1 ≤ E.P} {hq : 1 ≤ E.Q}
    (z : Solution (standardParameters E hp hq)) : Global.Pair n :=
  (fun x => physical E.β z.X ‖x‖,fun x => physical E.γ z.Y ‖x‖)

private theorem potential_on_ray {β γ m : ℝ} {X Y : Profile}
    (d : RadialBase (standardKernel E)) (he : ‖standardPole n‖ = 1)
    (hy : ∀ r, 0 < r → 0 < Y r)
    (h : Energy (standardKernel E).μ γ m Y)
    (eq : Equation (standardKernel E) (source γ m Y) X) :
    (fun x : Global.Space n => physical β X ‖x‖) =ᵐ[volume]
      E.potential β γ (fun x => physical γ Y ‖x‖ ^ m) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hr : base (standardKernel E) = ENNReal.ofReal 1 •
      (Measure.volumeIoiPow (n-1)).map Subtype.val :=
    radial_map hn (by rw [ENNReal.ofReal_one,one_smul]; rfl)
  have ha : Angular (standardKernel E) 1 ((n:ℝ)-E.α) (standardPole n) := by
    intro r s _ _ _
    rw [one_mul]
    rfl
  have hd (s : ℝ) (hs : 0 < s) : 0 ≤ source γ m Y s :=
    (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos hs _) (hy _ hs)) m)).le
  have hf : Measurable (source γ m Y) :=
    (measurable_id.pow_const (-γ)).mul (h.1.pow_const m)
  filter_upwards [volume.ae_ne (0 : Global.Space n)] with x hx
  have hv := norm_pos_iff.mpr hx
  have ht := (eq _ hv).2.trans
    (polar_transfer d one_pos hr ha _ hf hd _ hv (eq _ hv).1)
  rw [physical_potential_eq E he β γ m Y x,physical,physical,ht]

theorem solves_of_rows (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    {X Y : Profile} (hx : ∀ r, 0 < r → 0 < X r) (hy : ∀ r, 0 < r → 0 < Y r)
    (ix : Energy (standardKernel E).μ E.β E.P X) (iy : Energy (standardKernel E).μ E.γ E.Q Y)
    (ex : Equation (standardKernel E) (source E.γ E.Q Y) X)
    (ey : Equation (standardKernel E) (source E.β E.P X) Y) :
    E.solves (fun x => physical E.β X ‖x‖,fun x => physical E.γ Y ‖x‖) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have he := standardPole_unit hn
  let d := (standardData E hp hq ho).radialBase
  refine ⟨?_,(physical_memLp_iff E hp hx ix.1).mpr ix,
    (physical_memLp_iff E hq hy iy.1).mpr iy,
    potential_on_ray (E := E) d he hy iy ex, potential_on_ray (E := E) d he hx ix ey⟩
  filter_upwards [volume.ae_ne (0 : Global.Space n)] with x h
  have ht := norm_pos_iff.mpr h
  exact ⟨mul_pos (Real.rpow_pos_of_pos ht _) (hx _ ht),
    mul_pos (Real.rpow_pos_of_pos ht _) (hy _ ht)⟩

/-- Every radial solution for the explicit kernel solves both physical
equations a.e., with the very same critical powers and no scaling constant. -/
theorem solves_of_secant {hp : 1 ≤ E.P} {hq : 1 ≤ E.Q} (ho : E.α ≤ 2)
    (z : Solution (standardParameters E hp hq)) : E.solves (physicalPair z) :=
  solves_of_rows E hp hq ho z.x.1 z.y.1 (by simpa using! z.energyX 0)
    (by simpa using! z.energyY 0) (by simpa using! z.eqX 0) (by simpa using! z.eqY 0)

end Inverse

/-! ## Exact ground states of a self-comparison -/

section Identification

variable {π : Parameters} {z : Solution π} {L : Op}

private theorem top_constant (D : RadialData) (x : Riesz.L2 D.μ)
    (he : D.C ((D.C†) x) = x) :
    ∃ c : ℝ, x = c • @Riesz.unitFn D.μ D.probμ := by
  let _ := D.probμ
  let _ := D.probν
  let u := Riesz.unitFn D.μ
  let c := ⟪x,u⟫
  let v := x - c • u
  have hu : D.C ((D.C†) u) = u := by
    unfold u
    rw [Riesz.col_unit D.law D.measurable
      (D.positive.mono fun _ h => h.mono fun _ e => e.le) D.reprC,Riesz.row_unit D.law D.reprC]
  have ho : ⟪v,u⟫ = 0 := by
    rw [show v = x - c • u from rfl,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,show ‖u‖ = 1 from unit_norm _,one_pow,mul_one]
    exact sub_self _
  have hv : D.C ((D.C†) v) = v := by
    unfold v
    rw [map_sub,map_smul,map_sub,map_smul,hu,he]
  have hn : ‖(D.C†) v‖ = ‖v‖ := by
    have h := ContinuousLinearMap.adjoint_inner_left D.C ((D.C†) v) v
    rw [hv,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v,norm_nonneg ((D.C†) v)]
  have b := (radialPeak D).bound v ho
  rw [hn] at b
  refine ⟨c,sub_eq_zero.mp (show v = 0 from ?_)⟩
  by_contra h
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) (radialPeak D).lt).not_ge b

private theorem point_ground {T : RadialKernel} {W X : Profile} (d : RadialBase T)
    (g : Ground T W) (hw : Decreasing W) (cw : ContinuousOn W (Ioi 0))
    (hx : Decreasing X) (cx : ContinuousOn X (Ioi 0)) {x : Space T}
    (ex : x =ᵐ[base T] root W X) {c : ℝ} (ec : g.U.symm x = c • g.one) :
    0 < c ∧ ∀ r, 0 < r → X r = g.X r * c := by
  let _ := g.prob
  have ha := coord (g := g) (d := X) hw ex
  rw [ec] at ha
  have he : ∀ᵐ r ∂g.μ, X r = g.X r * c := by
    filter_upwards [ha,Lp.coeFn_smul c g.one,Riesz.unit_ae (μ := g.μ)] with r hr hs ht
    change g.one r = 1 at ht
    rw [hr,hs,Pi.smul_apply,smul_eq_mul,ht,mul_one]
  obtain ⟨t,ht,he'⟩ := (((ae_restrict_mem measurableSet_Ioi).filter_mono g.ac.ae_le).and he).exists
  have hc := pos_of_mul_pos_right ((hx.1 _ ht).trans_eq he') (g.pos _ ht).le
  refine ⟨hc,fun r hr => ?_⟩
  have co := cx.continuousAt (isOpen_Ioi.mem_nhds hr)
  have pt (a b : ℝ) (ha : 0 ≤ a) (hb : a < b) : ∃ y ∈ Ioo a b, X y = g.X y * c :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (g.full d hw cw a b ha hb).ne'
      (ae_restrict_of_ae he)
  rcases lt_trichotomy (X r) (g.X r * c) with h|h|h
  · obtain ⟨a,ha,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (mem_nhdsWithin_of_mem_nhds (co.eventually (gt_mem_nhds h)))
    obtain ⟨y,hy,hey⟩ := pt (max a 0) r (le_max_right _ _) (max_lt ha hr)
    obtain ⟨ay,yp⟩ := max_lt_iff.mp hy.1
    have h' : X y < g.X r * c := hh ⟨ay,hy.2⟩
    rw [hey] at h'
    exact False.elim ((mul_lt_mul_of_pos_right (g.strict yp hr hy.2) hc).asymm h')
  · exact h
  · obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (mem_nhdsWithin_of_mem_nhds (co.eventually (lt_mem_nhds h)))
    obtain ⟨y,hy,hey⟩ := pt r b hr.le hb
    have h' : g.X r * c < X y := hh hy
    rw [hey] at h'
    exact False.elim ((mul_lt_mul_of_pos_right (g.strict hr (hr.trans hy.1) hy.1) hc).asymm h')

theorem self_ground (a : Slice z z 0 L) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ b * π.P = c * a.top.s ∧
      (∀ r, 0 < r → z.X r = a.top.g.X r * c) ∧
      (∀ r, 0 < r → z.Y r = a.top.k.X r * b) := by
  obtain ⟨x,y,ex,ey,hl,hr⟩ := self_vectors a
  let g := a.top.g
  let k := a.top.k
  let s := a.top.s
  have hp := zero_lt_one.trans_le π.p
  have hs : 0 < s := a.top.positive
  have hv : s^2 = π.P * π.Q := self_normalization a
  have gram : a.left.C ((a.left.C†) (g.U.symm x)) = g.U.symm x := by
    change conjugated g k s a.J (((conjugated g k s a.J)†) (g.U.symm x)) = _
    rw [conjugated_adjoint]
    change s⁻¹ • g.U.symm (a.J (k.U (s⁻¹ • k.U.symm ((a.J†) (g.U (g.U.symm x)))))) = _
    rw [g.U.apply_symm_apply,hr,map_smul,k.U.apply_symm_apply,map_smul,map_smul,map_smul,hl,
      map_smul,map_smul,smul_smul,smul_smul,smul_smul]
    rw [show s⁻¹ * s⁻¹ * π.P * π.Q = 1 by field_simp; nlinarith,one_smul]
  obtain ⟨c,hc⟩ := top_constant a.left _ gram
  change g.U.symm x = c • g.one at hc
  let b := (c*s)/π.P
  have hb : k.U.symm y = b • k.one := by
    have ee : x = c • g.U g.one := by rw [← map_smul,← hc,g.U.apply_symm_apply]
    rw [ee,map_smul,show (a.J†) (g.U g.one) = s • k.U k.one from a.top.right,
      smul_smul] at hr
    have hy : y = b • k.U k.one := by
      rw [show b = π.P⁻¹ * (c*s) by unfold b; ring,mul_smul,hr,inv_smul_smul₀ hp.ne']
    rw [hy,map_smul,k.U.symm_apply_apply]
  obtain ⟨pc,ec⟩ := point_ground a.data g (weights z z 0).1 a.cx z.x a.rz.cx ex hc
  obtain ⟨pb,eb⟩ := point_ground a.data k (weights z z 0).2 a.cy z.y a.rz.cy ey hb
  exact ⟨c,b,pc,pb,div_mul_cancel₀ _ hp.ne',ec,eb⟩

end Identification

section Probability

open Real (exp)
variable {π : Parameters}

private theorem self_measure (d : RieszData π) {a β m c M : ℝ} {W X : Profile}
    (g : Ground π.T W) (hw : W = multiplier β m X X) (hx : Decreasing X)
    (hm : 1 ≤ m) (hb : 0 ≤ β) (hn : (d.m:ℝ) = (a+β)*(m+1))
    (he : Measurable (physical β X)) (hc : 0 < c)
    (eh : ∀ r, 0 < r → X r = g.X r * c) (mass : c^2 = M * m * d.ω) :
    g.μ = (volume.withDensity
      (fun t => ENNReal.ofReal (cylinder a X t ^ (m+1) / M))).map exp := by
  have hW : Measurable W := by
    have eq : W = fun r => Secant.factor β r ^ 2 * (m * physical β X r ^ (m-1)) := by
      funext r
      rw [hw,multiplier,d_m_diag]
    rw [eq]
    exact ((measurable_id.pow_const (-β)).pow_const (2:ℕ)).mul
      (measurable_const.mul (he.pow_const (m-1)))
  have hd : Measurable (density W g.X) :=
    ((hW.sqrt.mul g.measurable).pow_const (2:ℕ)).ennreal_ofReal
  have mp := exp_map (T := π.T) d.mass d.polar
  ext S hS
  rw [Ground.μ,tilted,withDensity_apply _ hS,← mp,setLIntegral_map hS hd Real.measurable_exp,
    logVolume,setLIntegral_withDensity_eq_setLIntegral_mul volume
      (g := fun t => density W g.X (exp t)) (jac_meas d.m d.ω).ennreal_ofReal
      (hd.comp Real.measurable_exp) (Real.measurable_exp hS),
    Measure.map_apply Real.measurable_exp hS,withDensity_apply _ (Real.measurable_exp hS)]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,density]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have ht := Real.exp_pos t
  have hu := cyl_pos hx a t
  have hp := zero_lt_one.trans_le hm
  have ho := d.mass
  have hm' : 0 < M := pos_of_mul_pos_left
    (pos_of_mul_pos_left ((sq_pos_of_pos hc).trans_eq mass) ho.le) hp.le
  have hg : g.X (exp t) = X (exp t) / c := (eq_div_iff hc.ne').mpr (eh _ ht).symm
  have hv : 0 ≤ d_m m (cylinder a X t) (cylinder a X t) := (d_m_pos hp hu hu).le
  rw [← mul_pow,root,hg,hw,jac,mul_assoc,← mul_assoc (exp _),
    log_weight hx hx hb hn, mul_assoc (exp _),mul_left_comm (exp (a*t)),← mul_div_assoc,
    ← cylinder,mul_pow,Real.sq_sqrt ho.le,mul_pow,Real.sq_sqrt hv,div_pow,d_m_diag,
    Real.rpow_sub_one hu.ne',Real.rpow_add_one hu.ne',mass]
  field_simp

end Probability

section SelfLaw

open Real (exp)
variable {π : Parameters} {z : Solution π} {L : Op}

/-- Both physical probabilities are the exponential pushforwards of
the two cylinder energy densities divided by one and the same mass.
The corresponding kernel equality is pointwise off the diagonal. -/
theorem self_law (d : RieszData π) (a : Slice z z 0 L) {G : Profile}
    (hk : ∀ t y, t ≠ y → d.ω * exp (π.A*t) * exp (π.B*y) * π.T.K (exp t) (exp y) = G (t-y)) :
    ∃ M > 0, a.left.μ = (volume.withDensity
      (fun t => ENNReal.ofReal (cylinder π.A z.X t ^ (π.P+1) / M))).map exp ∧
      a.left.ν = (volume.withDensity
      (fun t => ENNReal.ofReal (cylinder π.B z.Y t ^ (π.Q+1) / M))).map exp ∧
      ∀ t y, t ≠ y → a.left.K (exp t) (exp y) =
        M * G (t-y) / (cylinder π.A z.X t * cylinder π.B z.Y y) := by
  obtain ⟨c,b,hc,hb,hbc,ex,ey⟩ := self_ground a
  let M := c^2 / (π.P * d.ω)
  have hp := zero_lt_one.trans_le π.p
  have ho := d.mass
  have hu : 0 < M := div_pos (sq_pos_of_pos hc) (mul_pos hp ho)
  have hm : c^2 = M * π.P * d.ω := by unfold M; field_simp
  have hs := self_normalization a
  have hv : b^2 = M * π.Q * d.ω := by
    apply mul_right_cancel₀ (pow_pos hp 2).ne'
    rw [← mul_pow,hbc,mul_pow,hs,hm]
    ring
  have hx : Energy π.T.μ π.β π.P z.X := by simpa using z.energyX 0
  have hy : Energy π.T.μ π.γ π.Q z.Y := by simpa using z.energyY 0
  refine ⟨M,hu,self_measure d a.top.g (by simp [leftWeight]) z.x π.p π.beta d.a hx.1 hc ex hm,
    self_measure d a.top.k (by simp [rightWeight]) z.y π.q π.gamma d.b hy.1 hb ey hv,?_⟩
  intro t y hne
  change normalizedKernel a.top.g a.top.k a.top.s (exp t) (exp y) = _
  have ht := Real.exp_pos t
  have hy' := Real.exp_pos y
  have he : c*b = M*d.ω*a.top.s := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc,hbc,← mul_assoc,← sq,hm]
    ring
  have hn := a.top.positive
  have hx' := a.top.g.pos _ ht
  have hb' := a.top.k.pos _ hy'
  rw [normalizedKernel,← hk t y hne,cylinder,cylinder,ex _ ht,ey _ hy']
  field_simp
  linear_combination π.T.K (exp t) (exp y) * he

end SelfLaw

section Reverse

open Real (exp)
variable {π : Parameters}

/-- In the reverse direction no integrability of a radial row is
assumed. The nonzero cylinder value certifies it. -/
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

theorem RieszData.sphericalLag (d : RieszData π) {G : Profile}
    (g : Geometry π G) (ta : Angular π.T g.ω (π.A+π.B) d.e)
    (t : ℝ) (ht : t ≠ 0) :
    G t = MovingPlanes.sphericalLag (π.A+π.B) π.A π.B d.e t := by
  have e := angular_row g ta ht
  rw [MovingPlanes.sphericalLag, MovingPlanes.angularMass,← e,← mul_assoc,← Real.exp_add]
  rw [show -π.B * max t 0 - π.A * max (-t) 0 +
    (π.B * max t 0 + π.A * max (-t) 0) = 0 by ring,Real.exp_zero,one_mul]

end Reverse

section ContinuousOrbit

open Real (exp log)

private theorem read_ray {n : ℕ} {e : Global.Space n} (he : ‖e‖ = 1)
    {a β : ℝ} {u : C₀(ℝ,ℝ)} {X : Profile} {v : Global.Space n → ℝ}
    (hc : ContinuousOn X (Ioi 0))
    (ha : (fun x : Global.Space n => physical β (unroll a u) ‖x‖) =ᵐ[volume] v)
    (hv : ∀ x, x ≠ 0 → v x = physical β X ‖x‖) : (u : Profile) = cylinder a X := by
  have ho : IsOpen {x : Global.Space n | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hv' : (fun x : Global.Space n => unroll a u ‖x‖) =ᵐ[volume.restrict {x | x ≠ 0}]
      (fun x => X ‖x‖) := by
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem ho.measurableSet] with x h hx
    rw [hv _ hx] at h
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (-β)).ne' h
  have hu : ContinuousOn (fun x : Global.Space n => unroll a u ‖x‖) {x | x ≠ 0} := by
    intro x hx
    have hl := continuousAt_id.norm.log (norm_ne_zero_iff.mpr (show x ≠ 0 from hx))
    apply ContinuousAt.continuousWithinAt
    have hc' : ContinuousAt (fun _ : Global.Space n => a) x := continuousAt_const
    exact (Real.continuous_exp.continuousAt.comp (hc'.mul hl).neg).mul
      (u.continuous.continuousAt.comp hl)
  have hx : ContinuousOn (fun x : Global.Space n => X ‖x‖) {x | x ≠ 0} :=
    hc.comp continuous_norm.continuousOn (fun _ h => norm_pos_iff.mpr h)
  have eq := Measure.eqOn_open_of_ae_eq hv' ho hu hx
  funext t
  have hn : ‖exp t • e‖ = exp t := by
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht : unroll a u ‖exp t • e‖ = X ‖exp t • e‖ :=
    eq (norm_ne_zero_iff.mp (hn.trans_ne (Real.exp_pos _).ne'))
  rw [hn] at ht
  exact (congrFun (roll_unroll a u) t).symm.trans (congrArg (exp (a*t) * ·) ht)

end ContinuousOrbit

section Exception

variable {π : Parameters} {z w : Solution π} {h k : ℝ}

/-- At a coincident shift the two differences vanish, so the
noncoincidence hypothesis of the core construction is necessary. -/
theorem unit_pair_iff : UnitPair z w h ↔ ¬ SameScale z w h := by
  refine ⟨fun p he => p.nonzero ⟨?_,?_⟩,unit_pair⟩
  · intro r hr
    simp [leftVec,vec,he.1 hr]
  · intro r hr
    simp [rightVec,vec,he.2 hr]

private theorem shift_le (hh : SameScale z w h) (hk : SameScale z w k) : k ≤ h := by
  by_contra! hlt
  apply no_positive_period z (sub_pos.mpr hlt)
  have e {X Y : Profile} {a : ℝ} (ea : EqOn (dilate a h Y) X (Ioi 0))
      (eb : EqOn (dilate a k Y) X (Ioi 0)) :
      EqOn (dilate a (k-h) X) X (Ioi 0) := by
    intro r hr
    calc
      _ = dilate a (k-h) (dilate a h Y) r :=
        congrArg (Real.exp (a*(k-h)) * ·)
          (ea (mul_pos (Real.exp_pos (k-h)) (show 0 < r from hr))).symm
      _ = X r := by rw [dilate_twice,sub_add_cancel,eb hr]
  exact ⟨e hh.1 hk.1,e hh.2 hk.2⟩

theorem shift_unique (hh : SameScale z w h) (hk : SameScale z w k) : h = k :=
  le_antisymm (shift_le hk hh) (shift_le hh hk)

/-- Even at shift zero, inequality of the raw structures alone
does not imply that the difference is a singular pair. -/
theorem distinct_raw (z : Solution π) : ∃ w : Solution π, z ≠ w ∧ ¬ UnitPair z w 0 := by
  let w := atOrigin z (z.X 0+1) 0
  refine ⟨w,?_,fun h => unit_pair_iff.mp h ?_⟩
  · intro he
    have eq := congrArg (fun q : Solution π => q.X 0) he
    simp [w,atOrigin] at eq
  · rw [SameScale,dilate_zero,dilate_zero]
    constructor <;> intro r hr <;> simp [w,atOrigin,(show 0 < r from hr).ne']

end Exception

/-! ## Assembly with the radial tail theorem and median fixing -/

section Closed

open Real (exp)
variable {π : Parameters} {z w : Solution π}

namespace RieszData

variable (d : RieszData π)

abbrev G := TailsAndChart.cylinderKernel π d.ω

def geometry : Geometry π d.G where
  d := d.radialBase
  n := d.m
  ω := d.ω
  mass := d.mass
  polar := d.polar
  a := d.a
  b := d.b
  kernel := TailsAndChart.cylinderKernel_eq (π := π) (ω := d.ω) d.homogeneous
  meas := (measurable_const.mul (measurable_const.mul measurable_id).exp).mul
    (d.measurable.comp (Real.measurable_exp.prodMk measurable_const))

private abbrev fullKernel : RadialKernel :=
  ⟨TailsAndChart.polarMeasure d.m d.ω,π.T.K⟩

private theorem rebase {f X : Profile} (he : Equation π.T f X) :
    Equation d.fullKernel f X := by
  intro r hr
  have h := he r hr
  unfold IntegrableOn at h
  change Integrable (fun s => π.T.K r s * f s) (base π.T) ∧
    X r = ∫ s, π.T.K r s * f s ∂base π.T at h
  rw [d.polar] at h
  exact h

private abbrev rebased : Parameters := { π with T := d.fullKernel }

private theorem rebase_energy {X : Profile} {m β : ℝ} (h : Energy π.T.μ β m X) :
    Energy d.fullKernel.μ β m X := by
  refine ⟨h.1,?_⟩
  have hi : Integrable (fun r => physical β X r ^ (m+1)) (base π.T) := h.2
  rw [d.polar] at hi
  exact hi

private def onRay (z : Solution π) : Solution d.rebased :=
  ⟨z.X,z.Y,z.x,z.y,fun h => d.rebase (z.eqX h),fun h => d.rebase (z.eqY h),
    fun h => d.rebase_energy (z.energyX h),fun h => d.rebase_energy (z.energyY h),z.bot,z.top⟩

abbrev system := TailsAndChart.toCylinder π d.ω
abbrev state (z : Solution π) : TailsAndChart.Raw := (cylinder π.A z.X,cylinder π.B z.Y)

theorem fixed (z : Solution π) : state z = TailsAndChart.T d.system 0 (state z) :=
  TailsAndChart.radial_system (d.onRay z) d.mass rfl d.a d.b
    (fun r s _ _ => d.symmetric r s) d.homogeneous

theorem left_row (z : Solution π) :
    cylinder π.A z.X = fun t => ∫ r, d.G r * cylinder π.B z.Y (t-r) ^ π.Q := by
  simpa only [TailsAndChart.T,zero_mul,Real.exp_zero,one_mul] using!
    congrArg Prod.fst (d.fixed z)

theorem right_row (z : Solution π) :
    cylinder π.B z.Y = fun t => ∫ r, d.G (-r) * cylinder π.A z.X (t-r) ^ π.P := by
  simpa only [TailsAndChart.T,TailsAndChart.convRev_eq] using!
    congrArg Prod.snd (d.fixed z)

theorem integrable (z : Solution π) : Integrable d.G :=
  lag_integrable d.geometry d.unit d.angular (d.left_row z)

def physicalData (z : Solution π) : PhysicalData π d.G :=
  ⟨d.geometry,d.m,d.e,d.unit,rfl,d.subcritical,d.angular,d.integrable z⟩

include d in
theorem regular (z : Solution π) : Regular z :=
  regular_of_rows (d.integrable z) (d.left_row z) (d.right_row z)

include d in
theorem energy (z : Solution π) :
    Integrable (fun t => cylinder π.A z.X t ^ (π.P+1)) := by
  have h : Energy π.T.μ π.β π.P z.X := by simpa using z.energyX 0
  exact TailsAndChart.polar_energy (n := d.m) d.mass (d.rebase_energy h) d.a z.x

private theorem fast_bound {a L : ℝ} {X : Profile}
    (hl : Tendsto (TailsAndChart.tilt a (TailsAndChart.rev (cylinder a X))) atTop (𝓝 L)) :
    Fast a X := by
  refine ⟨L+1,?_⟩
  have he := (hl.comp tendsto_neg_atBot_atTop).eventually_le_const (lt_add_one L)
  filter_upwards [he] with t ht
  change exp (a*(-t)) * cylinder a X (- -t) ≤ L+1 at ht
  rw [neg_neg,mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  rwa [mul_comm (L+1)]

theorem kernels (z : Solution π) :
    TailsAndChart.Kernel π.B ((surface d.m).real univ) d.G ∧
    TailsAndChart.Kernel π.A ((surface d.m).real univ) (TailsAndChart.rev d.G) := by
  have dim : 0 < (d.m : ℝ) := (add_pos π.a π.b).trans d.subcritical
  exact TailsAndChart.spherical_kernel (σ := surface d.m)
    (y := fun θ : Directions d.m => (θ : Global.Space d.m)) π.a π.b (add_pos π.a π.b)
    d.unit (fun θ => by simp)
    (fun _ => (measurable_const.sub (measurable_const.smul measurable_subtype_coe)).norm)
    (surface_pos (by exact_mod_cast dim)) (d.integrable z)
    (fun _ hr => angular_row d.geometry d.angular hr)

include d in
theorem origin (z : Solution π) : OriginBounds z := by
  have reg := d.regular z
  have kg := d.kernels z
  let p := d.system
  let Z := state z
  have hZ := d.fixed z
  have hu : TailsAndChart.Profile Z.1 :=
    TailsAndChart.profile_of_limits (cyl_pos z.x _) (fields reg).1.continuous z.bot z.top
  have hv : TailsAndChart.Profile Z.2 :=
    TailsAndChart.profile_of_limits (cyl_pos z.y _) (fields reg).2.continuous reg.ybot reg.ytop
  have a := (TailsAndChart.both_ends (p := p) (Z := Z) kg.1 kg.2 hu hv z.bot reg.ybot
    (zero_lt_one.trans_le π.p) (zero_lt_one.trans_le π.q) π.pq hZ).1
  constructor
  · intro h
    exact fast_bound (a.1 (by rw [mul_comm] at h; exact h)).fast
  · intro h
    by_cases h' : π.A < π.Q * π.B
    · exact fast_bound ((a.1 h').faster (by rw [mul_comm] at h; exact h))
    · exact fast_bound (a.2 (le_of_not_gt h')).fast

def operators (z w : Solution π) : SecantOperators z w :=
  (d.physicalData z).operators (d.regular z) (d.regular w)

def spectrum (z w : Solution π) : Secant.Spectrum z w := (d.operators z w).spectrum

def sliding (z w : Solution π) : SlidingInput (d.spectrum z w) := (d.operators z w).sliding

/-- Actual integral operators, in the physical and logarithmic Hilbert spaces. -/
def family (z w : Solution π) : Sliding (d.integrable z) (d.regular z) (d.regular w) :=
  familyOfSolutions (d.physicalData z) (d.regular z) (d.regular w)

/-- Actual physical chart data on the diagonal. -/
def radialLaw (z : Solution π) :
    TailsAndChart.RadialLaw ((d.operators z z).left 0) d.system (state z) := by
  apply Classical.choice
  obtain ⟨M,hM,hx,hy,hk⟩ := self_law d (d.family z z 0) d.geometry.kernel
  exact ⟨⟨M,hM,hx,hy,hk⟩⟩

def cylinderOperator (z w : Solution π) (h : ℝ) : Op :=
  secOp (d.integrable z) π.p π.q (fields (d.regular z)) (fields (d.regular w)) h

theorem tracking (z w : Solution π) (h : ℝ) :
    (((d.cylinderOperator z w h).singularValue 0 : ℝ) = (d.spectrum z w).s₁ h) ∧
    (((d.cylinderOperator z w h).singularValue 1 : ℝ) = (d.spectrum z w).s₂ h) ∧
    (((d.cylinderOperator z w h).singularValue 2 : ℝ) = (d.spectrum z w).s₃ h) :=
  (d.family z w h).tracked

/-- The precise noncoincidence condition is on the positive ray at
the given shift. Both vectors are normalized by the same positive scalar. -/
theorem difference {z w : Solution π} {h : ℝ} (hd : ¬ SameScale z w h) :
    Decreasing (leftWeight z w h) ∧ Decreasing (rightWeight z w h) ∧
    UnitPair z w h ∧
    ∃ (c : ℝ) (x y : Space π.T), 0 < c ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (d.family z w h).J y = x ∧ ((d.family z w h).J†) x = y ∧
      x =ᵐ[base π.T] c • leftVec z w h ∧ y =ᵐ[base π.T] c • rightVec z w h :=
  ⟨(weights z w h).1,(weights z w h).2,unit_pair hd,(d.family z w h).unit_vectors hd⟩

theorem self_value (z : Solution π) : (d.operators z z).s 0 ^ 2 = π.P * π.Q :=
  self_normalization (d.family z z 0)

include d in
theorem center (z w : Solution π) : FiniteCenter (canonical z) (canonical w) :=
  finiteCenter (d.origin z) (d.origin w)

include d in
theorem sameScale (z w : Solution π) : ∃ h, SameScale z w h :=
  (d.physicalData z).sameScale (d.regular z) (d.regular w) (d.origin z) (d.origin w)

include d in
theorem unique_exception (z w : Solution π) :
    ∃! h, ¬ UnitPair z w h := by
  obtain ⟨h,hh⟩ := d.sameScale z w
  exact ⟨h,fun p => unit_pair_iff.mp p hh,
    fun k hk => shift_unique (Classical.byContradiction fun e => hk (unit_pair e)) hh⟩

/-- On a median-pinned path the only remaining path data are the
encoding of its initial fiber and injectivity on positive radii. -/
def anchor {Z : Type*} [TopologicalSpace Z] {B : Path Z}
    (profiles : B.morse 0 → Solution π)
    (pin : ∀ x, MorseCompactness.medianIntegral
      (fun t => cylinder π.A (profiles x).X t ^ (π.P + 1)) 0 = 0)
    (inj : ∀ x y, EqOn (profiles y).X (profiles x).X (Ioi 0) →
      EqOn (profiles y).Y (profiles x).Y (Ioi 0) → x = y) : Anchor B :=
  Anchor.of_operators π (fun x => canonical (profiles x))
    (fun x y => d.operators (canonical (profiles x)) (canonical (profiles y)))
    (fun x y => d.center (profiles x) (profiles y))
    (fun x y h e => MorseCompactness.anchor_median_of_normalized profiles
      (fun x => d.energy (profiles x)) pin inj x y h ((canonical_scale _ _ h).mp e))

/-- The normalization and faithfulness fields of the anchor follow
from membership alone when the points are actual cylinder functions. -/
def fieldAnchor {B : Path Fields} (init : B.morse 0 ⊆ normalizedFiber π) : Anchor B := by
  have incl (x : B.morse 0) := init x.property
  unfold normalizedFiber at incl
  simp only [mem_ofPred_eq] at incl
  choose z hx hy hm using incl
  refine d.anchor z (fun x => ?_) (fun x y e f => ?_)
  · rw [← hx x]
    exact hm x
  · exact Subtype.ext (pinned_ext (hx x) (hy x) (hx y) (hy y) e f)

include d in
theorem pinned_subsingleton : (normalizedFiber π).Subsingleton := by
  rintro u ⟨z,hx,hy,hz⟩ v ⟨w,hx',hy',hw⟩
  obtain ⟨h,he⟩ := d.sameScale z w
  rw [hx] at hz
  rw [hx'] at hw
  obtain ⟨_,e,f⟩ := MorseCompactness.sameScale_eq_zero_of_median he (d.energy w) hz hw
  exact pinned_ext hx hy hx' hy' e f

include d in
theorem pinned_singleton (z : Solution π) : ∃ u, normalizedFiber π = {u} := by
  obtain ⟨u,hu⟩ := pinned_exists z d.regular (d.energy z)
  exact ⟨u,Set.Subsingleton.eq_singleton_of_mem d.pinned_subsingleton hu⟩

end RieszData
end Closed

section StandardResults

variable {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)

def standardOperators (z w : Solution (standardParameters E hp hq)) : SecantOperators z w :=
  (standardData E hp hq ho).operators z w

def standardSpectrum (z w : Solution (standardParameters E hp hq)) : Secant.Spectrum z w :=
  (standardOperators E hp hq ho z w).spectrum

def standardSliding (z w : Solution (standardParameters E hp hq)) :
    SlidingInput (standardSpectrum E hp hq ho z w) :=
  (standardOperators E hp hq ho z w).sliding

include ho in
theorem standard_center (z w : Solution (standardParameters E hp hq)) :
    FiniteCenter (canonical z) (canonical w) :=
  (standardData E hp hq ho).center z w

include ho in
theorem standard_same_scale (z w : Solution (standardParameters E hp hq)) :
    ∃ h, SameScale z w h :=
  (standardData E hp hq ho).sameScale z w

theorem standard_classification (z w : Solution (standardParameters E hp hq)) :
    (∃ h, SameScale z w h) ∧
    E.P * E.Q * ((standardOperators E hp hq ho (canonical z) (canonical z)).left 0).second = 1 ∧
    E.P * E.Q * ((standardOperators E hp hq ho (canonical z) (canonical z)).left 0).third < 1 := by
  let d := standardData E hp hq ho
  obtain ⟨⟨h,he⟩,h₁,h₂⟩ := (d.operators (canonical z) (canonical w)).classification
    (d.center z w) (d.operators (canonical z) (canonical z)) (d.self_value _)
  exact ⟨⟨h,(canonical_scale z w h).mp he⟩,h₁,h₂⟩

/-- An initial inclusion suffices. Neither an anchor nor a count nor
a choice of normalized representatives is an input. -/
def standardAnchor {B : Path Fields}
    (init : B.morse 0 ⊆ normalizedFiber (standardParameters E hp hq)) : Anchor B :=
  (standardData E hp hq ho).fieldAnchor init

include ho in
theorem standard_count {B : Path Fields}
    (init : B.morse 0 ⊆ normalizedFiber (standardParameters E hp hq)) :
    Nat.card (B.morse 0) = 1 :=
  anchor_count B (standardAnchor E hp hq ho init)

end StandardResults

/-- This constructor takes only the exponents and the unshifted
equations, order, integrability and median pin at the initial fiber. -/
def anchorOfEquations {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) {B : Path Fields}
    (init : B.morse 0 ⊆ radialFiber (standardParameters E hp hq)) : Anchor B :=
  standardAnchor E hp hq ho (init.trans (standardData E hp hq ho).radial_subset)

section Realization

variable {n : ℕ} {E : Exponents n}

theorem standard_orbit (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    {z w : Solution (standardParameters E hp hq)}
    {u v : Global.Pair n} {c b : Global.Space n}
    (hu : E.radialAt c u w) (hv : E.radialAt b v z) : E.orbit E.a E.b u v :=
  E.secant_orbit (standardSliding E hp hq ho (canonical z) (canonical w))
    (standard_center E hp hq ho z w) (canonical_radialAt hu) (canonical_radialAt hv)

/-- The weighted orbit conclusion uses only the original a.e.
coefficient-one equations and critical exponent hypotheses. -/
theorem weighted_uniqueness (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    (hw : 0 < E.β + E.γ) {u v : Global.Pair n} (hu : E.solves u) (hv : E.solves v) :
    E.orbit E.a E.b u v := by
  obtain ⟨z,u',hu',ex,ey⟩ := standard_realization hp hq ho hw hu
  obtain ⟨w,v',hv',fx,fy⟩ := standard_realization hp hq ho hw hv
  exact orbit_congr ex ey fx fy (standard_orbit hp hq ho hu' hv')

end Realization

section StarRealization

open Rearrangement

variable {n : ℕ} {E : Exponents n}

/-- Includes the unweighted case. One rearranged component suffices.
The physical representative agrees with the original pair almost everywhere. -/
theorem star_realization (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    {u : Global.Pair n} (hu : E.solves u) (hs : u.2 =ᵐ[volume] realStar u.2) :
    ∃ z : Solution (standardParameters E hp hq),
      E.radialAt 0 (representative E (standardPole n) u) z ∧
      StrictAntiOn z.X (Ioi 0) ∧ StrictAntiOn z.Y (Ioi 0) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he := standardPole_unit hn
  let d := standardData E hp hq ho
  obtain ⟨_,_,hx,hy⟩ := strict_of_solves_star E he hu hs
  obtain ⟨_,_,hv,ex,ey⟩ := representative_solves E he hu hs
  obtain ⟨mx,my⟩ := star_measurable (E := E) (e := standardPole n) u
  have ix := (physical_memLp_iff E hp hx.1.1
    ((measurable_id.pow_const (-E.β)).mul mx)).mp hv.2.1
  have iy := (physical_memLp_iff E hq hy.1.1
    ((measurable_id.pow_const (-E.γ)).mul my)).mp hv.2.2.1
  have ha : (n:ℝ) = (E.a-E.β+E.β)*(E.P+1) := by
    rw [sub_add_cancel,Exponents.a,div_mul_cancel₀ _ (by linarith)]
  have hb : (n:ℝ) = (E.b-E.γ+E.γ)*(E.Q+1) := by
    rw [sub_add_cancel,Exponents.b,div_mul_cancel₀ _ (by linarith)]
  let z := d.solution hx.1 hy.1 mx my (star_row hn he hx.1 ex) (star_row hn he hy.1 ey)
    (TailsAndChart.cylinder_energy ix ha hx.1) (TailsAndChart.cylinder_energy iy hb hy.1)
  exact secant_of_solves_star E he hu hs _ hp hq z.eqX z.eqY z.energyX z.energyY z.bot z.top

theorem star_orbit (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)
    {u v : Global.Pair n} (hu : E.solves u) (hv : E.solves v)
    (hs : u.2 =ᵐ[volume] realStar u.2) (ht : v.2 =ᵐ[volume] realStar v.2) :
    E.orbit E.a E.b u v := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he := standardPole_unit hn
  obtain ⟨z,hz,_,_⟩ := star_realization hp hq ho hu hs
  obtain ⟨w,hw,_,_⟩ := star_realization hp hq ho hv ht
  obtain ⟨ex,ey,_⟩ := representative_solves E he hu hs
  obtain ⟨fx,fy,_⟩ := representative_solves E he hv ht
  exact orbit_congr ex ey fx fy (standard_orbit hp hq ho hz hw)

end StarRealization

/-! ## The initial fiber in the chart of Track 06 -/

section ChartFiber

open Real (exp)
variable {π : Parameters}
namespace RieszData

variable (d : RieszData π)

theorem normalized_chart : normalizedFiber π ⊆ TailsAndChart.fiber d.system := by
  rintro u ⟨z,hx,hy,hmed⟩
  have reg := d.regular z
  have he : TailsAndChart.fields u = state z := Prod.ext hx hy
  change TailsAndChart.physicalSolution d.system (TailsAndChart.fields u)
  rw [he]
  refine ⟨⟨d.fixed z,?_⟩,
    TailsAndChart.profile_of_limits (cyl_pos z.x _) (fields reg).1.continuous z.bot z.top,
    TailsAndChart.profile_of_limits (cyl_pos z.y _) (fields reg).2.continuous reg.ybot reg.ytop,
    z.bot,reg.ybot⟩
  rw [hx] at hmed
  simpa only [MorseCompactness.medianIntegral,sub_zero] using! hmed

theorem chart_energy {u : Fields} (h : u ∈ TailsAndChart.fiber d.system) :
    Integrable (fun t => u.1 t ^ (π.P+1)) ∧ Integrable (fun t => u.2 t ^ (π.Q+1)) := by
  let p := d.system
  let Z := TailsAndChart.fields u
  change TailsAndChart.physicalSolution p Z at h
  have hp : 0 < p.P := zero_lt_one.trans_le π.p
  have hq : 0 < p.Q := zero_lt_one.trans_le π.q
  have hk := TailsAndChart.spherical_path_of_solutions (p := fun _ : Unit => p)
    (l := fun _ => π.A+π.B) () (fun _ => π.a) (fun _ => π.b)
    (fun _ => ⟨hp,hq,π.pq⟩) continuousAt_const continuousAt_const continuousAt_const
    continuousAt_const (fun _ => add_pos π.a π.b) continuous_const d.unit
    (fun _ => d.sphericalLag d.geometry d.angular) (fun _ => ⟨Z,h⟩)
  obtain ⟨ω,k,j⟩ := hk.kernels ()
  obtain ⟨hc,hf,hv,hl,hr⟩ := h
  let a := TailsAndChart.frozen p
  have ha := TailsAndChart.compatible_frozen (p := p) π.a π.b hp π.pq
  obtain ⟨z,hz,_⟩ := TailsAndChart.physical_lift k j hf hv hl hr hp hq π.pq ha hc.1
  obtain ⟨δ,hδ,hball⟩ := TailsAndChart.positive_coordinates k j hf hv hl hr hp hq π.pq ha hc.1
  let v := TailsAndChart.inverseCoord a p Z
  have pos (t : EReal) : 0 < v.1.1 t ∧ 0 < v.1.2 t := by
    obtain ⟨h₁,h₂⟩ := hball _ (Metric.mem_ball_self hδ) t
    exact ⟨hδ.trans h₁,hδ.trans h₂⟩
  have he : TailsAndChart.forward a p v = Z :=
    (TailsAndChart.centered_lift (C := fun _ : Unit => p) (r := ()) (a := a) hc ⟨z,hz⟩).2
  have decay := TailsAndChart.forward_decay (p := p) (v := v) a k j hp hq pos
  rw [he] at decay
  exact ⟨decay.1.2.2.2 (p.P+1) (by positivity),decay.2.2.2.2 (p.Q+1) (by positivity)⟩

private theorem physical_rows {u : Fields} (h : u ∈ TailsAndChart.fiber d.system) :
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

/-- Order of the second physical potential alone suffices. The
first-row order is supplied by strict Riesz rearrangement. -/
theorem chart_fiber {u : Fields} (h : u ∈ TailsAndChart.fiber d.system)
    (order : AntitoneOn (unroll π.B u.2) (Ioi 0)) : u ∈ normalizedFiber π := by
  obtain ⟨ix,iy⟩ := d.chart_energy h
  obtain ⟨ex,ey⟩ := d.physical_rows h
  change TailsAndChart.physicalSolution d.system (TailsAndChart.fields u) at h
  let X := unroll π.A u.1
  let Y := unroll π.B u.2
  have hy : Decreasing Y := ⟨fun _ _ => mul_pos (Real.exp_pos _) (h.2.2.1.pos _),order⟩
  have hY : Energy π.T.μ π.γ π.Q Y :=
    cylinder_to_energy d d.b hy.1 (unroll_measurable _ _) (by unfold Y; rw [roll_unroll]; exact iy)
  let a := haar_rays d.radialBase d.mass d.polar d.unit (add_pos π.a π.b)
    d.subcritical d.angular
  have hx : Decreasing X :=
    ⟨fun _ _ => mul_pos (Real.exp_pos _) (h.2.1.pos _),
      (strict_row (π := π) a hy (X := X)
        (fun _ _ => mul_pos (Real.exp_pos _) (h.2.1.pos _)) π.q π.gamma hY ex).antitoneOn⟩
  refine d.radial_subset ⟨hx,hy,fun r hr => (ex r hr).2,fun r hr => (ey r hr).2,ix,iy,?_⟩
  simpa only [MorseCompactness.medianIntegral,sub_zero] using! h.1.2

end RieszData

def anchorOfCylinder {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q)
    (ho : E.α ≤ 2) {B : Path Fields}
    (init : B.morse 0 ⊆ TailsAndChart.fiber (standardData E hp hq ho).system)
    (order : ∀ x ∈ B.morse 0, AntitoneOn (unroll (E.b-E.γ) x.2) (Ioi 0)) : Anchor B :=
  standardAnchor E hp hq ho (fun x hx =>
    (standardData E hp hq ho).chart_fiber (init hx) (order x hx))

end ChartFiber

section WeightedChart

variable {n : ℕ} (E : Exponents n) (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2)

theorem weighted_chart_fiber (hw : 0 < E.β + E.γ) :
    TailsAndChart.fiber (standardData E hp hq ho).system =
      normalizedFiber (standardParameters E hp hq) := by
  let d := standardData E hp hq ho
  refine Subset.antisymm ?_ d.normalized_chart
  intro u h
  obtain ⟨ix,iy⟩ := d.chart_energy h
  obtain ⟨ex,ey⟩ := d.physical_rows h
  change TailsAndChart.physicalSolution d.system (TailsAndChart.fields u) at h
  let X := unroll (standardParameters E hp hq).A u.1
  let Y := unroll (standardParameters E hp hq).B u.2
  have hx (r : ℝ) (_ : 0 < r) : 0 < X r := mul_pos (Real.exp_pos _) (h.2.1.pos _)
  have hy (r : ℝ) (_ : 0 < r) : 0 < Y r := mul_pos (Real.exp_pos _) (h.2.2.1.pos _)
  have ux := cylinder_to_energy d d.a hx (unroll_measurable _ _)
    (by unfold X; rw [roll_unroll]; exact ix)
  have uy := cylinder_to_energy d d.b hy (unroll_measurable _ _)
    (by unfold Y; rw [roll_unroll]; exact iy)
  have hu := solves_of_rows E hp hq ho hx hy ux uy ex ey
  obtain ⟨z,v,hr,fx,fy⟩ := standard_realization hp hq ho hw hu
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he := standardPole_unit hn
  have hz := d.regular z
  refine ⟨z,read_ray he hz.cx fx (fun x hx => ?_),read_ray he hz.cy fy (fun x hx => ?_),?_⟩
  · simpa only [sub_zero] using (hr.2 x hx).1
  · simpa only [sub_zero] using (hr.2 x hx).2
  · simpa only [MorseCompactness.medianIntegral,sub_zero] using! h.1.2

def weightedAnchor (hw : 0 < E.β+E.γ) {B : Path Fields}
    (init : B.morse 0 ⊆ TailsAndChart.fiber (standardData E hp hq ho).system) :
    Anchor B :=
  standardAnchor E hp hq ho (init.trans (weighted_chart_fiber E hp hq ho hw).subset)

end WeightedChart

/-! ## Dependency audit -/

#print axioms HlsLean.SecantSpectrum.span_rank
#print axioms HlsLean.SecantSpectrum.add_rank
#print axioms HlsLean.SecantSpectrum.span_lower
#print axioms HlsLean.SecantSpectrum.add_lower
#print axioms HlsLean.SecantSpectrum.level
#print axioms HlsLean.SecantSpectrum.Lead
#print axioms HlsLean.SecantSpectrum.second_value
#print axioms HlsLean.SecantSpectrum.third_value
#print axioms HlsLean.SecantSpectrum.adjoint_le
#print axioms HlsLean.SecantSpectrum.adjoint_values
#print axioms HlsLean.SecantSpectrum.Peak
#print axioms HlsLean.SecantSpectrum.unit_norm
#print axioms HlsLean.SecantSpectrum.radialPeak
#print axioms HlsLean.SecantSpectrum.radial_values
#print axioms HlsLean.SecantSpectrum.Sum₂
#print axioms HlsLean.SecantSpectrum.block
#print axioms HlsLean.SecantSpectrum.block_apply
#print axioms HlsLean.SecantSpectrum.block_third
#print axioms HlsLean.SecantSpectrum.same_values
#print axioms HlsLean.SecantSpectrum.isometric_values
#print axioms HlsLean.SecantSpectrum.H
#print axioms HlsLean.SecantSpectrum.Op
#print axioms HlsLean.SecantSpectrum.shift
#print axioms HlsLean.SecantSpectrum.shift_ae
#print axioms HlsLean.SecantSpectrum.shift_norm
#print axioms HlsLean.SecantSpectrum.shift_cancel
#print axioms HlsLean.SecantSpectrum.shift_adjoint
#print axioms HlsLean.SecantSpectrum.cut
#print axioms HlsLean.SecantSpectrum.cut_ae
#print axioms HlsLean.SecantSpectrum.cut_norm
#print axioms HlsLean.SecantSpectrum.cut_sum
#print axioms HlsLean.SecantSpectrum.cut_energy
#print axioms HlsLean.SecantSpectrum.cut_vanish
#print axioms HlsLean.SecantSpectrum.half
#print axioms HlsLean.SecantSpectrum.half_meas
#print axioms HlsLean.SecantSpectrum.pairMap
#print axioms HlsLean.SecantSpectrum.in₀
#print axioms HlsLean.SecantSpectrum.in₁
#print axioms HlsLean.SecantSpectrum.windows
#print axioms HlsLean.SecantSpectrum.windows_norm
#print axioms HlsLean.SecantSpectrum.windows_left
#print axioms HlsLean.SecantSpectrum.windows_right
#print axioms HlsLean.SecantSpectrum.strong_compact
#print axioms HlsLean.SecantSpectrum.sandwich
#print axioms HlsLean.SecantSpectrum.block_decomp
#print axioms HlsLean.SecantSpectrum.copies
#print axioms HlsLean.SecantSpectrum.split_values
#print axioms HlsLean.SecantSpectrum.Lag
#print axioms HlsLean.SecantSpectrum.young_lag
#print axioms HlsLean.SecantSpectrum.lag_bound
#print axioms HlsLean.SecantSpectrum.lag_exists
#print axioms HlsLean.SecantSpectrum.Lag.sub
#print axioms HlsLean.SecantSpectrum.Lag.translate
#print axioms HlsLean.SecantSpectrum.Lag.vanish
#print axioms HlsLean.SecantSpectrum.Fields
#print axioms HlsLean.SecantSpectrum.Pair
#print axioms HlsLean.SecantSpectrum.sample
#print axioms HlsLean.SecantSpectrum.amplitude
#print axioms HlsLean.SecantSpectrum.power_cont
#print axioms HlsLean.SecantSpectrum.amplitude_cont
#print axioms HlsLean.SecantSpectrum.amplitude_zero
#print axioms HlsLean.SecantSpectrum.axis_power
#print axioms HlsLean.SecantSpectrum.amplitude_axis
#print axioms HlsLean.SecantSpectrum.sample_norm
#print axioms HlsLean.SecantSpectrum.sample_left
#print axioms HlsLean.SecantSpectrum.sample_right
#print axioms HlsLean.SecantSpectrum.box
#print axioms HlsLean.SecantSpectrum.box_compact
#print axioms HlsLean.SecantSpectrum.sample_mem
#print axioms HlsLean.SecantSpectrum.sample_uniform
#print axioms HlsLean.SecantSpectrum.sample_cont
#print axioms HlsLean.SecantSpectrum.coeff
#print axioms HlsLean.SecantSpectrum.family
#print axioms HlsLean.SecantSpectrum.family_lag
#print axioms HlsLean.SecantSpectrum.coeff_cont
#print axioms HlsLean.SecantSpectrum.family_continuous
#print axioms HlsLean.SecantSpectrum.axis
#print axioms HlsLean.SecantSpectrum.axis_cont
#print axioms HlsLean.SecantSpectrum.single
#print axioms HlsLean.SecantSpectrum.defect
#print axioms HlsLean.SecantSpectrum.defect_cont
#print axioms HlsLean.SecantSpectrum.defect_small
#print axioms HlsLean.SecantSpectrum.family_split
#print axioms HlsLean.SecantSpectrum.amplitude_symm
#print axioms HlsLean.SecantSpectrum.secOp
#print axioms HlsLean.SecantSpectrum.oneOp
#print axioms HlsLean.SecantSpectrum.secant_split
#print axioms HlsLean.SecantSpectrum.split_limit
#print axioms HlsLean.SecantSpectrum.secant_continuous
#print axioms HlsLean.SecantSpectrum.self_secant
#print axioms HlsLean.SecantSpectrum.Fast
#print axioms HlsLean.SecantSpectrum.OriginBounds
#print axioms HlsLean.SecantSpectrum.fast_side
#print axioms HlsLean.SecantSpectrum.fill
#print axioms HlsLean.SecantSpectrum.fill_pos
#print axioms HlsLean.SecantSpectrum.center_of_fast
#print axioms HlsLean.SecantSpectrum.shift_update
#print axioms HlsLean.SecantSpectrum.fill_energy
#print axioms HlsLean.SecantSpectrum.fill_equation
#print axioms HlsLean.SecantSpectrum.decreasing_fill
#print axioms HlsLean.SecantSpectrum.atOrigin
#print axioms HlsLean.SecantSpectrum.raw_center_obstruction
#print axioms HlsLean.SecantSpectrum.canonical
#print axioms HlsLean.SecantSpectrum.canonical_scale
#print axioms HlsLean.SecantSpectrum.finiteCenter
#print axioms HlsLean.SecantSpectrum.base
#print axioms HlsLean.SecantSpectrum.Space
#print axioms HlsLean.SecantSpectrum.Map
#print axioms HlsLean.SecantSpectrum.wk
#print axioms HlsLean.SecantSpectrum.singular_apply
#print axioms HlsLean.SecantSpectrum.eq_zero_of_ae
#print axioms HlsLean.SecantSpectrum.unit_nonzero
#print axioms HlsLean.SecantSpectrum.dx
#print axioms HlsLean.SecantSpectrum.dy
#print axioms HlsLean.SecantSpectrum.Regular
#print axioms HlsLean.SecantSpectrum.dilate_cont
#print axioms HlsLean.SecantSpectrum.weight_cont
#print axioms HlsLean.SecantSpectrum.physical_pair
#print axioms HlsLean.SecantSpectrum.normalize
#print axioms HlsLean.SecantSpectrum.RadialBase
#print axioms HlsLean.SecantSpectrum.root
#print axioms HlsLean.SecantSpectrum.density
#print axioms HlsLean.SecantSpectrum.tilted
#print axioms HlsLean.SecantSpectrum.Ground
#print axioms HlsLean.SecantSpectrum.Ground.μ
#print axioms HlsLean.SecantSpectrum.Ground.ac
#print axioms HlsLean.SecantSpectrum.Ground.full
#print axioms HlsLean.SecantSpectrum.normalizedKernel
#print axioms HlsLean.SecantSpectrum.conjugated
#print axioms HlsLean.SecantSpectrum.conjugated_adjoint
#print axioms HlsLean.SecantSpectrum.intertwine
#print axioms HlsLean.SecantSpectrum.conjugated_repr
#print axioms HlsLean.SecantSpectrum.Ground.one
#print axioms HlsLean.SecantSpectrum.PrincipalPair
#print axioms HlsLean.SecantSpectrum.PrincipalPair.flip
#print axioms HlsLean.SecantSpectrum.row_law
#print axioms HlsLean.SecantSpectrum.top_row
#print axioms HlsLean.SecantSpectrum.normalized_swap
#print axioms HlsLean.SecantSpectrum.normalized_triangles
#print axioms HlsLean.SecantSpectrum.ground_pos
#print axioms HlsLean.SecantSpectrum.radial
#print axioms HlsLean.SecantSpectrum.Native
#print axioms HlsLean.SecantSpectrum.coord
#print axioms HlsLean.SecantSpectrum.gram_pull
#print axioms HlsLean.SecantSpectrum.Slice
#print axioms HlsLean.SecantSpectrum.Slice.cx
#print axioms HlsLean.SecantSpectrum.Slice.cy
#print axioms HlsLean.SecantSpectrum.Slice.left
#print axioms HlsLean.SecantSpectrum.Slice.right
#print axioms HlsLean.SecantSpectrum.Slice.adjoint
#print axioms HlsLean.SecantSpectrum.Slice.transpose
#print axioms HlsLean.SecantSpectrum.Slice.inMap
#print axioms HlsLean.SecantSpectrum.Slice.outMap
#print axioms HlsLean.SecantSpectrum.Slice.transport
#print axioms HlsLean.SecantSpectrum.Slice.values
#print axioms HlsLean.SecantSpectrum.Slice.tracked
#print axioms HlsLean.SecantSpectrum.Slice.modes
#print axioms HlsLean.SecantSpectrum.diagonal_source
#print axioms HlsLean.SecantSpectrum.diag_mem
#print axioms HlsLean.SecantSpectrum.diag_apply
#print axioms HlsLean.SecantSpectrum.self_vectors
#print axioms HlsLean.SecantSpectrum.self_normalization
#print axioms HlsLean.SecantSpectrum.logProfile
#print axioms HlsLean.SecantSpectrum.fields
#print axioms HlsLean.SecantSpectrum.fields_pos
#print axioms HlsLean.SecantSpectrum.movePeak
#print axioms HlsLean.SecantSpectrum.Sliding
#print axioms HlsLean.SecantSpectrum.single_transport
#print axioms HlsLean.SecantSpectrum.single_compact
#print axioms HlsLean.SecantSpectrum.single_peak
#print axioms HlsLean.SecantSpectrum.operators
#print axioms HlsLean.SecantSpectrum.spectrum
#print axioms HlsLean.SecantSpectrum.sliding
#print axioms HlsLean.SecantSpectrum.classification
#print axioms HlsLean.SecantSpectrum.regular_canonical
#print axioms HlsLean.SecantSpectrum.anchor
#print axioms HlsLean.SecantSpectrum.homogeneity
#print axioms HlsLean.SecantSpectrum.physical_cylinder
#print axioms HlsLean.SecantSpectrum.log_weight
#print axioms HlsLean.SecantSpectrum.jac
#print axioms HlsLean.SecantSpectrum.logVolume
#print axioms HlsLean.SecantSpectrum.jac_pos
#print axioms HlsLean.SecantSpectrum.jac_meas
#print axioms HlsLean.SecantSpectrum.jac_sq
#print axioms HlsLean.SecantSpectrum.WeightChange
#print axioms HlsLean.SecantSpectrum.weightChange
#print axioms HlsLean.SecantSpectrum.exp_map
#print axioms HlsLean.SecantSpectrum.exp_emb
#print axioms HlsLean.SecantSpectrum.Chart
#print axioms HlsLean.SecantSpectrum.chart
#print axioms HlsLean.SecantSpectrum.Chart.pull
#print axioms HlsLean.SecantSpectrum.Chart.change
#print axioms HlsLean.SecantSpectrum.Chart.adjoint
#print axioms HlsLean.SecantSpectrum.lag_repr
#print axioms HlsLean.SecantSpectrum.cylinder_repr
#print axioms HlsLean.SecantSpectrum.adjoint_by_rows
#print axioms HlsLean.SecantSpectrum.lag_adjoint
#print axioms HlsLean.SecantSpectrum.Geometry
#print axioms HlsLean.SecantSpectrum.Geometry.coord
#print axioms HlsLean.SecantSpectrum.secKernel
#print axioms HlsLean.SecantSpectrum.secant_kernel
#print axioms HlsLean.SecantSpectrum.secant_representations
#print axioms HlsLean.SecantSpectrum.Ordered
#print axioms HlsLean.SecantSpectrum.ordered_closed
#print axioms HlsLean.SecantSpectrum.ordered_scale
#print axioms HlsLean.SecantSpectrum.ordered_root
#print axioms HlsLean.SecantSpectrum.StrictPotential
#print axioms HlsLean.SecantSpectrum.StrictPotential.scale
#print axioms HlsLean.SecantSpectrum.pos_ne
#print axioms HlsLean.SecantSpectrum.StrictPotential.ordered
#print axioms HlsLean.SecantSpectrum.Improves
#print axioms HlsLean.SecantSpectrum.normalized_order
#print axioms HlsLean.SecantSpectrum.cone_pair
#print axioms HlsLean.SecantSpectrum.root_isometry
#print axioms HlsLean.SecantSpectrum.StrictPotential.ground
#print axioms HlsLean.SecantSpectrum.principal
#print axioms HlsLean.SecantSpectrum.ordered_seed
#print axioms HlsLean.SecantSpectrum.full_point
#print axioms HlsLean.SecantSpectrum.meas_anti
#print axioms HlsLean.SecantSpectrum.ordered_source
#print axioms HlsLean.SecantSpectrum.Rays
#print axioms HlsLean.SecantSpectrum.kernel_pos_ae
#print axioms HlsLean.SecantSpectrum.improves_riesz
#print axioms HlsLean.SecantSpectrum.Ray
#print axioms HlsLean.SecantSpectrum.Directions
#print axioms HlsLean.SecantSpectrum.radial_map
#print axioms HlsLean.SecantSpectrum.polar_norm
#print axioms HlsLean.SecantSpectrum.Angular
#print axioms HlsLean.SecantSpectrum.polar_transfer
#print axioms HlsLean.SecantSpectrum.haar_rays
#print axioms HlsLean.SecantSpectrum.OffZero
#print axioms HlsLean.SecantSpectrum.cut_factor
#print axioms HlsLean.SecantSpectrum.leg
#print axioms HlsLean.SecantSpectrum.leg_bounds
#print axioms HlsLean.SecantSpectrum.secant_compact
#print axioms HlsLean.SecantSpectrum.angular_off_zero
#print axioms HlsLean.SecantSpectrum.PhysicalData
#print axioms HlsLean.SecantSpectrum.PhysicalData.rays
#print axioms HlsLean.SecantSpectrum.familyOfSolutions
#print axioms HlsLean.SecantSpectrum.PhysicalData.operators
#print axioms HlsLean.SecantSpectrum.PhysicalData.spectrum
#print axioms HlsLean.SecantSpectrum.PhysicalData.sliding
#print axioms HlsLean.SecantSpectrum.PhysicalData.sameScale
#print axioms HlsLean.SecantSpectrum.PhysicalData.anchor
#print axioms HlsLean.SecantSpectrum.cyl_pos
#print axioms HlsLean.SecantSpectrum.cyl_mono
#print axioms HlsLean.SecantSpectrum.cyl_bound
#print axioms HlsLean.SecantSpectrum.cyl_row
#print axioms HlsLean.SecantSpectrum.from_cylinder
#print axioms HlsLean.SecantSpectrum.regular_of_rows
#print axioms HlsLean.SecantSpectrum.angular_row
#print axioms HlsLean.SecantSpectrum.lag_tail
#print axioms HlsLean.SecantSpectrum.lag_integrable
#print axioms HlsLean.SecantSpectrum.RieszData
#print axioms HlsLean.SecantSpectrum.RieszData.radialBase
#print axioms HlsLean.SecantSpectrum.RieszData.homogeneous
#print axioms HlsLean.SecantSpectrum.unitMass
#print axioms HlsLean.SecantSpectrum.angleMass
#print axioms HlsLean.SecantSpectrum.disk
#print axioms HlsLean.SecantSpectrum.strip
#print axioms HlsLean.SecantSpectrum.planar
#print axioms HlsLean.SecantSpectrum.direction
#print axioms HlsLean.SecantSpectrum.surface
#print axioms HlsLean.SecantSpectrum.direction_meas
#print axioms HlsLean.SecantSpectrum.by_surface
#print axioms HlsLean.SecantSpectrum.strip_meas
#print axioms HlsLean.SecantSpectrum.by_plane
#print axioms HlsLean.SecantSpectrum.Decomposition
#print axioms HlsLean.SecantSpectrum.rotate
#print axioms HlsLean.SecantSpectrum.pole
#print axioms HlsLean.SecantSpectrum.rotate_norm
#print axioms HlsLean.SecantSpectrum.pole_unit
#print axioms HlsLean.SecantSpectrum.by_product
#print axioms HlsLean.SecantSpectrum.unitMass_finite
#print axioms HlsLean.SecantSpectrum.zonal_integral
#print axioms HlsLean.SecantSpectrum.surface_pos
#print axioms HlsLean.SecantSpectrum.shell_real
#print axioms HlsLean.SecantSpectrum.chord_sq
#print axioms HlsLean.SecantSpectrum.zonal_real
#print axioms HlsLean.SecantSpectrum.haarKernel
#print axioms HlsLean.SecantSpectrum.haar_measurable
#print axioms HlsLean.SecantSpectrum.haar_symm
#print axioms HlsLean.SecantSpectrum.haar_polar
#print axioms HlsLean.SecantSpectrum.model
#print axioms HlsLean.SecantSpectrum.polarData
#print axioms HlsLean.SecantSpectrum.antipode
#print axioms HlsLean.SecantSpectrum.antipodal
#print axioms HlsLean.SecantSpectrum.poleOne
#print axioms HlsLean.SecantSpectrum.poleOne_unit
#print axioms HlsLean.SecantSpectrum.two_directions
#print axioms HlsLean.SecantSpectrum.haar_rays_mean
#print axioms HlsLean.SecantSpectrum.standardPole
#print axioms HlsLean.SecantSpectrum.standardKernel
#print axioms HlsLean.SecantSpectrum.standardParameters
#print axioms HlsLean.SecantSpectrum.rayData
#print axioms HlsLean.SecantSpectrum.standardData
#print axioms HlsLean.SecantSpectrum.Slice.unit_vectors
#print axioms HlsLean.SecantSpectrum.dilate_twice
#print axioms HlsLean.SecantSpectrum.translated
#print axioms HlsLean.SecantSpectrum.normalizedFiber
#print axioms HlsLean.SecantSpectrum.pinned_ext
#print axioms HlsLean.SecantSpectrum.pinned_exists
#print axioms HlsLean.SecantSpectrum.standardPole_unit
#print axioms HlsLean.SecantSpectrum.radial_view
#print axioms HlsLean.SecantSpectrum.haar_equation
#print axioms HlsLean.SecantSpectrum.potential_measurable
#print axioms HlsLean.SecantSpectrum.cylinder_to_energy
#print axioms HlsLean.SecantSpectrum.shifted_energy
#print axioms HlsLean.SecantSpectrum.canonical_radialAt
#print axioms HlsLean.SecantSpectrum.RieszData.shift_integral
#print axioms HlsLean.SecantSpectrum.RieszData.shift_equation
#print axioms HlsLean.SecantSpectrum.RieszData.solution
#print axioms HlsLean.SecantSpectrum.moving_data
#print axioms HlsLean.SecantSpectrum.standard_realization
#print axioms HlsLean.SecantSpectrum.rays_measurable
#print axioms HlsLean.SecantSpectrum.star_measurable
#print axioms HlsLean.SecantSpectrum.star_row
#print axioms HlsLean.SecantSpectrum.physical_memLp_iff
#print axioms HlsLean.SecantSpectrum.unroll
#print axioms HlsLean.SecantSpectrum.unroll_measurable
#print axioms HlsLean.SecantSpectrum.roll_unroll
#print axioms HlsLean.SecantSpectrum.radialFiber
#print axioms HlsLean.SecantSpectrum.RieszData.radial_subset
#print axioms HlsLean.SecantSpectrum.orbit_congr
#print axioms HlsLean.SecantSpectrum.strict_divided
#print axioms HlsLean.SecantSpectrum.strict_shift
#print axioms HlsLean.SecantSpectrum.exact_weight
#print axioms HlsLean.SecantSpectrum.strict_row
#print axioms HlsLean.SecantSpectrum.RieszData.strict_profiles
#print axioms HlsLean.SecantSpectrum.RieszData.strict_weights
#print axioms HlsLean.SecantSpectrum.physicalPair
#print axioms HlsLean.SecantSpectrum.potential_on_ray
#print axioms HlsLean.SecantSpectrum.solves_of_rows
#print axioms HlsLean.SecantSpectrum.solves_of_secant
#print axioms HlsLean.SecantSpectrum.top_constant
#print axioms HlsLean.SecantSpectrum.point_ground
#print axioms HlsLean.SecantSpectrum.self_ground
#print axioms HlsLean.SecantSpectrum.self_measure
#print axioms HlsLean.SecantSpectrum.self_law
#print axioms HlsLean.SecantSpectrum.reverse_row
#print axioms HlsLean.SecantSpectrum.RieszData.sphericalLag
#print axioms HlsLean.SecantSpectrum.read_ray
#print axioms HlsLean.SecantSpectrum.unit_pair_iff
#print axioms HlsLean.SecantSpectrum.shift_le
#print axioms HlsLean.SecantSpectrum.shift_unique
#print axioms HlsLean.SecantSpectrum.distinct_raw
#print axioms HlsLean.SecantSpectrum.RieszData.G
#print axioms HlsLean.SecantSpectrum.RieszData.geometry
#print axioms HlsLean.SecantSpectrum.RieszData.fullKernel
#print axioms HlsLean.SecantSpectrum.RieszData.rebase
#print axioms HlsLean.SecantSpectrum.RieszData.rebased
#print axioms HlsLean.SecantSpectrum.RieszData.rebase_energy
#print axioms HlsLean.SecantSpectrum.RieszData.onRay
#print axioms HlsLean.SecantSpectrum.RieszData.system
#print axioms HlsLean.SecantSpectrum.RieszData.state
#print axioms HlsLean.SecantSpectrum.RieszData.fixed
#print axioms HlsLean.SecantSpectrum.RieszData.left_row
#print axioms HlsLean.SecantSpectrum.RieszData.right_row
#print axioms HlsLean.SecantSpectrum.RieszData.integrable
#print axioms HlsLean.SecantSpectrum.RieszData.physicalData
#print axioms HlsLean.SecantSpectrum.RieszData.regular
#print axioms HlsLean.SecantSpectrum.RieszData.energy
#print axioms HlsLean.SecantSpectrum.RieszData.fast_bound
#print axioms HlsLean.SecantSpectrum.RieszData.kernels
#print axioms HlsLean.SecantSpectrum.RieszData.origin
#print axioms HlsLean.SecantSpectrum.RieszData.operators
#print axioms HlsLean.SecantSpectrum.RieszData.spectrum
#print axioms HlsLean.SecantSpectrum.RieszData.sliding
#print axioms HlsLean.SecantSpectrum.RieszData.family
#print axioms HlsLean.SecantSpectrum.RieszData.radialLaw
#print axioms HlsLean.SecantSpectrum.RieszData.cylinderOperator
#print axioms HlsLean.SecantSpectrum.RieszData.tracking
#print axioms HlsLean.SecantSpectrum.RieszData.difference
#print axioms HlsLean.SecantSpectrum.RieszData.self_value
#print axioms HlsLean.SecantSpectrum.RieszData.center
#print axioms HlsLean.SecantSpectrum.RieszData.sameScale
#print axioms HlsLean.SecantSpectrum.RieszData.unique_exception
#print axioms HlsLean.SecantSpectrum.RieszData.anchor
#print axioms HlsLean.SecantSpectrum.RieszData.fieldAnchor
#print axioms HlsLean.SecantSpectrum.RieszData.pinned_subsingleton
#print axioms HlsLean.SecantSpectrum.RieszData.pinned_singleton
#print axioms HlsLean.SecantSpectrum.standardOperators
#print axioms HlsLean.SecantSpectrum.standardSpectrum
#print axioms HlsLean.SecantSpectrum.standardSliding
#print axioms HlsLean.SecantSpectrum.standard_center
#print axioms HlsLean.SecantSpectrum.standard_same_scale
#print axioms HlsLean.SecantSpectrum.standard_classification
#print axioms HlsLean.SecantSpectrum.standardAnchor
#print axioms HlsLean.SecantSpectrum.standard_count
#print axioms HlsLean.SecantSpectrum.anchorOfEquations
#print axioms HlsLean.SecantSpectrum.standard_orbit
#print axioms HlsLean.SecantSpectrum.weighted_uniqueness
#print axioms HlsLean.SecantSpectrum.star_realization
#print axioms HlsLean.SecantSpectrum.star_orbit
#print axioms HlsLean.SecantSpectrum.RieszData.normalized_chart
#print axioms HlsLean.SecantSpectrum.RieszData.chart_energy
#print axioms HlsLean.SecantSpectrum.RieszData.physical_rows
#print axioms HlsLean.SecantSpectrum.RieszData.chart_fiber
#print axioms HlsLean.SecantSpectrum.anchorOfCylinder
#print axioms HlsLean.SecantSpectrum.weighted_chart_fiber
#print axioms HlsLean.SecantSpectrum.weightedAnchor

end HlsLean.SecantSpectrum
