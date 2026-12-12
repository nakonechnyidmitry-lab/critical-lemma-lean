/- Ported to mathlib v4.34.0-rc2. Adapted TauCeti to the rc2 rank, norm and closure APIs. Combined selected sections. See source map in the accompanying catalog. -/
module
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.MetricSpace.Lipschitz

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Basic facts about continuous linear maps

A commutative square of continuous (semi)linear maps between topological modules is also a
commutative square of the underlying (semi)linear maps. This lets results about commuting squares
of linear maps, such as the module snake lemma, be applied to continuous linear maps.

A continuous linear map vanishes exactly when its underlying linear map does, and precomposing
with a continuous linear equivalence does not change whether it vanishes. A continuous semilinear
map whose scalar ring homomorphism is surjective vanishes exactly when the submodule range of its
underlying semilinear map is trivial.

A continuous linear map out of `κ → R`, with `κ` finite, is determined by its values on the
coordinate vectors `Pi.single k 1`, and expands as `f x = ∑ k, x k • f (Pi.single k 1)`.

A semilinear family `μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃` of continuous semilinear maps becomes a
family of semilinear maps after composing with the coercion `ContinuousLinearMap.coeLMₛₗ`, and
then Mathlib's algebraic flip `LinearMap.flip` applies to it.

## Main results

* `ContinuousLinearMap.toLinearMap_comp_eq`: a commutative square of continuous semilinear maps
  commutes after coercion to semilinear maps.
* `ContinuousLinearMap.toLinearMap_eq_zero`: a continuous semilinear map is zero exactly when its
  underlying semilinear map is.
* `ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff`: `L ∘ e = 0` exactly when `L = 0`,
  for a continuous semilinear equivalence `e`.
* `ContinuousLinearMap.range_toLinearMap_eq_bot`: for a surjective scalar ring homomorphism, a
  continuous semilinear map is zero exactly when the submodule range of its underlying semilinear
  map is `⊥`.
* `ContinuousLinearMap.surjective_iff_ne_zero`: a continuous linear functional is surjective
  exactly when it is nonzero.
* `ContinuousLinearMap.pi_ext_single_one`: a continuous linear map out of `κ → R`, `κ` finite, is
  determined by its values on the coordinate vectors.
* `ContinuousLinearMap.apply_eq_sum_smul_single`: the expansion
  `f x = ∑ k, x k • f (Pi.single k 1)` of such a map in the coordinate vectors.
* `ContinuousLinearMap.units_inv_apply_apply`, `ContinuousLinearMap.units_apply_inv_apply`: a
  unit continuous linear endomorphism and its inverse undo each other pointwise.
* `ContinuousLinearMap.mul_self_eq_neg_one_iff_comp_eq_neg_id`: `A * A = -1` in the ring of
  continuous linear endomorphisms is `A ∘ A = -id`.
* `ContinuousLinearMap.involutive_of_mul_self_eq_one`: a continuous linear endomorphism `f` with
  `f * f = 1` is involutive.
* `ContinuousLinearMap.ker_equiv_comp_comp_symm`: the kernel of a conjugate `e ∘ T ∘ f⁻¹` by
  continuous linear equivalences is the image of the kernel of `T` under `f`.
* `LinearMap.flip_coeLMₛₗ_comp_apply`: evaluation of the algebraic flip of such a family `μ`,
  `((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y`.
* `RingHom.map_apply_map_comm`: for a ring homomorphism `F` from a commutative semiring into the
  continuous linear endomorphisms, the operators `F r` and `F s` commute pointwise.
-/

public section

namespace ContinuousLinearMap

variable {R₁ R₂ R₃ R₄ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄]
  {σ₁₂ : R₁ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₂₄ : R₂ →+* R₄} {σ₃₄ : R₃ →+* R₄} {σ₁₄ : R₁ →+* R₄}
  [RingHomCompTriple σ₁₂ σ₂₄ σ₁₄] [RingHomCompTriple σ₁₃ σ₃₄ σ₁₄]
  {M₁ M₂ M₃ M₄ : Type*}
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R₃ M₃]
  [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R₄ M₄]

/-- A commutative square of continuous semilinear maps commutes as a square of semilinear
maps. -/
theorem toLinearMap_comp_eq {f : M₁ →SL[σ₁₂] M₂} {g : M₃ →SL[σ₃₄] M₄} {i : M₁ →SL[σ₁₃] M₃}
    {i' : M₂ →SL[σ₂₄] M₄} (h : g ∘SL i = i' ∘SL f) :
    (g : M₃ →ₛₗ[σ₃₄] M₄) ∘ₛₗ (i : M₁ →ₛₗ[σ₁₃] M₃) =
      (i' : M₂ →ₛₗ[σ₂₄] M₄) ∘ₛₗ (f : M₁ →ₛₗ[σ₁₂] M₂) := by
  rw [← toLinearMap_comp, h, toLinearMap_comp]

/-- A continuous semilinear map is zero exactly when its underlying semilinear map is zero. -/
@[simp, norm_cast]
theorem toLinearMap_eq_zero {f : M₁ →SL[σ₁₂] M₂} : (f : M₁ →ₛₗ[σ₁₂] M₂) = 0 ↔ f = 0 :=
  coe_injective.eq_iff' toLinearMap_zero

/-- Precomposing with a continuous semilinear equivalence gives the zero map exactly when the
original map is zero. -/
theorem comp_continuousLinearEquiv_eq_zero_iff {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁]
    [RingHomInvPair σ₂₁ σ₁₂] (L : M₂ →SL[σ₂₄] M₄)
    (e : M₁ ≃SL[σ₁₂] M₂) : L.comp (e : M₁ →SL[σ₁₂] M₂) = 0 ↔ L = 0 := by
  refine ⟨fun h ↦ ext fun v ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  simpa using congr($h (e.symm v))

/-- A continuous semilinear map `f`, along a surjective scalar ring homomorphism `σ₁₂`, is the
zero map exactly when the submodule range of its underlying semilinear map is `⊥`. Surjectivity of
`σ₁₂` is what makes `LinearMap.range` a submodule of the target. -/
@[simp]
theorem range_toLinearMap_eq_bot [RingHomSurjective σ₁₂] {f : M₁ →SL[σ₁₂] M₂} :
    (f : M₁ →ₛₗ[σ₁₂] M₂).range = ⊥ ↔ f = 0 :=
  LinearMap.range_eq_bot.trans toLinearMap_eq_zero

/-- A continuous linear functional with values in a division semiring is surjective exactly when
it is nonzero. -/
theorem surjective_iff_ne_zero {R M : Type*} [DivisionSemiring R] [TopologicalSpace R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] {f : M →L[R] R} :
    Function.Surjective f ↔ f ≠ 0 :=
  LinearMap.surjective_iff_ne_zero.trans (not_congr (coe_inj (g := 0)))

/-- A continuous linear map out of `κ → R`, with `κ` finite, is determined by its values on the
coordinate vectors `Pi.single k 1`. -/
theorem pi_ext_single_one {R M κ : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace M]
    [AddCommMonoid M] [Module R M] [Finite κ] [DecidableEq κ] {f g : (κ → R) →L[R] M}
    (h : ∀ k, f (Pi.single k 1) = g (Pi.single k 1)) : f = g :=
  coe_injective <| LinearMap.pi_ext' fun k ↦ LinearMap.ext_ring <| h k

/-- A continuous linear map out of `κ → R`, with `κ` finite, expanded in the coordinate vectors:
`f x = ∑ k, x k • f (Pi.single k 1)`. -/
theorem apply_eq_sum_smul_single {R M κ : Type*} [Semiring R] [TopologicalSpace R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ]
    (f : (κ → R) →L[R] M) (x : κ → R) : f x = ∑ k, x k • f (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum]

/-- Applying the inverse of a unit continuous linear endomorphism undoes applying the unit. -/
@[simp]
theorem units_inv_apply_apply (u : (M₁ →L[R₁] M₁)ˣ) (x : M₁) :
    (↑u⁻¹ : M₁ →L[R₁] M₁) ((u : M₁ →L[R₁] M₁) x) = x := by
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

/-- Applying a unit continuous linear endomorphism undoes applying its inverse. -/
@[simp]
theorem units_apply_inv_apply (u : (M₁ →L[R₁] M₁)ˣ) (x : M₁) :
    (u : M₁ →L[R₁] M₁) ((↑u⁻¹ : M₁ →L[R₁] M₁) x) = x := by
  rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]

/-- `A * A = -1` in the ring of continuous linear endomorphisms is `A ∘ A = -id`. -/
theorem mul_self_eq_neg_one_iff_comp_eq_neg_id {R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M] {A : M →L[R] M} :
    A * A = -1 ↔ A.comp A = -ContinuousLinearMap.id R M := by
  rw [mul_def, one_def]

/-- A continuous linear endomorphism `f` with `f * f = 1` is involutive. -/
theorem involutive_of_mul_self_eq_one {f : M₁ →L[R₁] M₁} (h : f * f = 1) :
    Function.Involutive f :=
  fun x ↦ by rw [← mul_apply_eq_comp, h, one_apply_eq_self]

/-- The kernel of a conjugate `e ∘ T ∘ f⁻¹` by continuous linear equivalences `e` and `f` is the
image of the kernel of `T` under `f`. -/
theorem ker_equiv_comp_comp_symm {R E F E' F' : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    [TopologicalSpace E'] [AddCommMonoid E'] [Module R E'] [TopologicalSpace F']
    [AddCommMonoid F'] [Module R F'] (e : F ≃L[R] F') (T : E →L[R] F) (f : E ≃L[R] E') :
    LinearMap.ker ((e : F →L[R] F') ∘L T ∘L (f.symm : E' →L[R] E)).toLinearMap =
      (LinearMap.ker T.toLinearMap).map (f : E →L[R] E').toLinearMap := by
  rw [toLinearMap_comp, toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearEquiv.ker_comp,
    LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.symm_symm, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

end ContinuousLinearMap

namespace LinearMap

variable {R₁ R₂ R₃ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  {σ₁₃ : R₁ →+* R₃} {σ₂₃ : R₂ →+* R₃} {M₁ M₂ M₃ : Type*}
  [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R₃ M₃] [ContinuousAdd M₃]
  [ContinuousConstSMul R₃ M₃] [SMulCommClass R₃ R₃ M₃]

/-- Evaluation of the algebraic flip of a semilinear family `μ` of continuous semilinear maps,
with each `μ x` viewed as a semilinear map through `ContinuousLinearMap.coeLMₛₗ`: it sends `y`
and then `x` to `μ x y`. -/
theorem flip_coeLMₛₗ_comp_apply (μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃) (y : M₂) (x : M₁) :
    ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y := by
  rw [flip_apply, comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]

end LinearMap

namespace RingHom

variable {S R M : Type*} [CommSemiring S] [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [ContinuousAdd M]

/-- The operators `F r` and `F s` commute when `F` is a ring homomorphism from a commutative
semiring into the continuous linear endomorphisms of `M`. -/
theorem map_apply_map_comm (F : S →+* (M →L[R] M)) (r s : S) (x : M) :
    F r (F s x) = F s (F r x) := by
  simpa only [mul_apply_eq_comp] using
    DFunLike.congr_fun ((Commute.all r s).map F).eq x

end RingHom


/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Rank bounds for continuous linear maps

The rank of a continuous linear map `R` is the rank of its underlying linear map, the dimension of
its range. This file records facts used to work with maps of bounded rank, for instance in the
infimum defining approximation numbers.

* `ContinuousLinearMap.instNonemptyRankLE`: over a nontrivial semiring, for every cardinal `c`,
  some continuous linear map has rank at most `c`, namely the zero map.
* `ContinuousLinearMap.rank_comp_le_of_rank_le`: postcomposition preserves a rank bound by a
  natural number. The bound is a natural number so that the three spaces may lie in different
  universes.
* `ContinuousLinearMap.rank_eq_zero_iff`: over a domain, among maps with torsion-free range, only
  the zero map has rank `0`.
* `ContinuousLinearMap.rank_add_le_of_le`: rank bounds add along a sum of maps.
-/

public section

universe v

namespace ContinuousLinearMap

variable {K E F G : Type*} [Semiring K]
  [TopologicalSpace E] [AddCommMonoid E] [Module K E]
  [TopologicalSpace F] [AddCommMonoid F] [Module K F]
  [TopologicalSpace G] [AddCommMonoid G] [Module K G]

/-- Over a nontrivial semiring, the continuous linear maps of rank at most `c` form a nonempty
type: the zero map has rank `0`. -/
instance instNonemptyRankLE [Nontrivial K] (c : Cardinal) :
    Nonempty {R : E →L[K] F // R.rank ≤ c} :=
  ⟨⟨0, by simp⟩⟩

/-- **Postcomposition preserves a finite rank bound.** If `R` has rank at most `n`, so does
`A ∘ R`, whatever the universes of the three spaces. -/
theorem rank_comp_le_of_rank_le (A : F →L[K] G) {R : E →L[K] F} {n : ℕ} (hR : R.rank ≤ n) :
    (A.comp R).rank ≤ n := by
  rw [toLinearMap_comp]
  exact Cardinal.lift_le_nat_iff.mp <|
    (LinearMap.lift_rank_comp_le_right _ _).trans (by simpa using hR)

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {K E F : Type*} [Ring K]
  [TopologicalSpace E] [AddCommMonoid E] [Module K E]
  [TopologicalSpace F] [AddCommMonoid F] [Module K F]

/-- Over a domain, a continuous linear map with torsion-free range has rank `0` exactly when it is
the zero map. The range is torsion-free in particular when the target `F` is. -/
@[simp]
theorem rank_eq_zero_iff [IsDomain K] {R : E →L[K] F}
    [Module.IsTorsionFree K (R : E →ₗ[K] F).range] : R.rank = 0 ↔ R = 0 := by
  let := Module.addCommMonoidToAddCommGroup K (M := F)
  rw [LinearMap.rank, rank_zero_iff, Submodule.subsingleton_iff_eq_bot, range_toLinearMap_eq_bot]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {K E : Type*} {F : Type v} [DivisionRing K]
  [TopologicalSpace E] [AddCommGroup E] [Module K E]
  [TopologicalSpace F] [AddCommGroup F] [Module K F] [ContinuousAdd F]

/-- **Subadditivity of rank bounds.** If `R₁` has rank at most `a` and `R₂` rank at most `b`, then
`R₁ + R₂` has rank at most `a + b`. -/
theorem rank_add_le_of_le {R₁ R₂ : E →L[K] F} {a b : Cardinal} (h₁ : R₁.rank ≤ a)
    (h₂ : R₂.rank ≤ b) : (R₁ + R₂).rank ≤ a + b := by
  rw [toLinearMap_add]
  exact (LinearMap.rank_add_le _ _).trans (add_le_add h₁ h₂)

end ContinuousLinearMap


/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# Approximation numbers of bounded operators

For a bounded linear map `T : E →L[𝕜] F` between seminormed spaces, the `n`-th approximation
number `aₙ(T)` is the distance in operator norm from `T` to the bounded maps of rank at most `n`:
`aₙ(T) = inf {‖T - R‖ : rank R ≤ n}`. The indexing is zero-based, so `a₀(T) = ‖T‖`. On
finite-dimensional Hilbert spaces the approximation numbers are the singular values, and in
general they are the basic `s`-number sequence measuring how well `T` is approximated by
finite-rank maps.

The sequence is `ContinuousLinearMap.singularValue T : ℕ → ℝ≥0`. This file proves its
elementary calculus: the infimum characterization, antitonicity, the bound by the operator norm,
the additive and multiplicative index laws `a_{m+n}(S + T) ≤ aₘ(S) + aₙ(T)` and
`a_{m+n}(S T) ≤ aₘ(S) aₙ(T)`, the two-sided ideal inequality `aₙ(A T B) ≤ ‖A‖ aₙ(T) ‖B‖`, scalar
homogeneity, and Lipschitz continuity in operator norm. It also defines the Ky Fan gauge
`Kₖ(T) = ∑_{n<k} aₙ(T)`, the prefix sums from which the Ky Fan operator ideals are built.

No completeness, finite dimension, or inner product is assumed: the scalars form any nontrivially
normed field and the spaces are seminormed. Spaces in different universes are allowed, so the
laws apply to rectangular maps.

## Main declarations

* `ContinuousLinearMap.singularValue`: the approximation numbers `aₙ(T)`.
* `ContinuousLinearMap.isGLB_singularValue`: `aₙ(T)` is the infimum of `‖T - R‖` over bounded
  maps `R` of rank at most `n`.
* `ContinuousLinearMap.singularValue_eq_zero_of_rank_le`: `aₙ(T) = 0` when `rank T ≤ n`.
* `ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le`: `aₙ(T) = 0` when the source has
  rank at most `n`.
* `ContinuousLinearMap.singularValue_zero`: `a₀(T) = ‖T‖`.
* `ContinuousLinearMap.antitone_singularValue`: `n ↦ aₙ(T)` is antitone.
* `ContinuousLinearMap.iSup_singularValue`: `supₙ aₙ(T) = ‖T‖`.
* `ContinuousLinearMap.singularValue_add_index_le`: `a_{m+n}(S + T) ≤ aₘ(S) + aₙ(T)`.
* `ContinuousLinearMap.singularValue_comp_add_le_mul`: `a_{m+n}(S T) ≤ aₘ(S) aₙ(T)`.
* `ContinuousLinearMap.singularValue_comp_comp_le`: `aₙ(A T B) ≤ ‖A‖ aₙ(T) ‖B‖`.
* `ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one`: `aₙ(A T B) ≤ aₙ(T)` for
  contractions `A` and `B`.
* `ContinuousLinearMap.singularValue_smul`: `aₙ(c T) = ‖c‖ aₙ(T)`.
* `ContinuousLinearMap.lipschitzWith_singularValue`: `T ↦ aₙ(T)` is `1`-Lipschitz.
* `ContinuousLinearMap.kyFanGauge`: the Ky Fan gauge `Kₖ(T) = ∑_{n<k} aₙ(T)`.

## References

* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), §§2.2–2.3.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS (1969), Chapter II.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

/-! ### The approximation numbers -/

/-- The `n`-th approximation number `aₙ(T)` of a bounded linear map `T`: the infimum of the
operator norms `‖T - R‖` over all bounded linear maps `R` of rank at most `n`. The indexing is
zero-based, so `a₀(T) = ‖T‖` (`singularValue_zero`).

On finite-dimensional Hilbert spaces these are the singular values of `T`. -/
noncomputable def singularValue (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  ⨅ R : {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R.val‖₊

/-- `aₙ(T)` is the infimum of `‖T - R‖` over the bounded maps `R` of rank at most `n`. -/
theorem singularValue_def (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = ⨅ R : {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R.val‖₊ := by
  rw [singularValue]

/-- **Approximation upper bound.** Every bounded map of rank at most `n` bounds `aₙ(T)`. -/
theorem singularValue_le_nnnorm_sub (T : E →L[𝕜] F) {n : ℕ} {R : E →L[𝕜] F} (hR : R.rank ≤ n) :
    T.singularValue n ≤ ‖T - R‖₊ := by
  rw [singularValue_def]
  exact ciInf_le (OrderBot.bddBelow _) (⟨R, hR⟩ : {R : E →L[𝕜] F // R.rank ≤ n})

/-- **Lower-bound characterization.** `c ≤ aₙ(T)` exactly when `c ≤ ‖T - R‖` for every bounded
map `R` of rank at most `n`. -/
theorem le_singularValue_iff {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0} :
    c ≤ T.singularValue n ↔ ∀ R : E →L[𝕜] F, R.rank ≤ n → c ≤ ‖T - R‖₊ := by
  unfold singularValue
  exact le_ciInf_iff (f := fun R : {R : E →L[𝕜] F // R.rank ≤ n} ↦ ‖T - R.val‖₊)
    (OrderBot.bddBelow _) |>.trans Subtype.forall

/-- **Infimum formula.** `aₙ(T)` is the greatest lower bound of the operator norms `‖T - R‖`
over the bounded maps `R` of rank at most `n`. -/
theorem isGLB_singularValue (T : E →L[𝕜] F) (n : ℕ) :
    IsGLB {x | ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖T - R‖₊ = x} (T.singularValue n) := by
  refine ⟨?_, fun c hc ↦ le_singularValue_iff.mpr fun R hR ↦ hc ⟨R, hR, rfl⟩⟩
  rintro _ ⟨R, hR, rfl⟩
  exact T.singularValue_le_nnnorm_sub hR

/-- **Near-best approximants.** If `aₙ(T) < c`, some bounded map of rank at most `n` lies within
operator-norm distance `c` of `T`. -/
theorem exists_rank_le_nnnorm_sub_lt {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0}
    (h : T.singularValue n < c) : ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖T - R‖₊ < c := by
  unfold singularValue at h
  obtain ⟨⟨R, hR⟩, hlt⟩ := exists_lt_of_ciInf_lt h
  exact ⟨R, hR, hlt⟩

/-- **Best approximants.** A bounded map `R` of rank at most `n` attains the infimum, that is its
distance to `T` is `aₙ(T)`, exactly when it is at least as close to `T` as every other bounded map
of rank at most `n`. -/
theorem singularValue_eq_nnnorm_sub_iff {T R : E →L[𝕜] F} {n : ℕ} (hR : R.rank ≤ n) :
    T.singularValue n = ‖T - R‖₊ ↔
      ∀ R' : E →L[𝕜] F, R'.rank ≤ n → ‖T - R‖₊ ≤ ‖T - R'‖₊ :=
  ⟨fun h _ hR' ↦ h ▸ T.singularValue_le_nnnorm_sub hR',
    fun hmin ↦ (T.singularValue_le_nnnorm_sub hR).antisymm (le_singularValue_iff.mpr hmin)⟩

/-- The approximation numbers are bounded by the operator norm. -/
theorem singularValue_le_nnnorm (T : E →L[𝕜] F) (n : ℕ) : T.singularValue n ≤ ‖T‖₊ := by
  simpa using T.singularValue_le_nnnorm_sub (R := 0) (by simp)

/-- **Vanishing from rank.** A bounded map of rank at most `n` has `aₙ(T) = 0`. -/
theorem singularValue_eq_zero_of_rank_le {T : E →L[𝕜] F} {n : ℕ} (hT : T.rank ≤ n) :
    T.singularValue n = 0 := by
  simpa using T.singularValue_le_nnnorm_sub hT

/-- **Dimension cutoff.** If the source has rank at most `n`, then `aₙ(T) = 0`. -/
theorem singularValue_eq_zero_of_rank_domain_le (T : E →L[𝕜] F) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : T.singularValue n = 0 :=
  singularValue_eq_zero_of_rank_le <| Cardinal.lift_le_nat_iff.mp <|
    (lift_rank_range_le (T : E →ₗ[𝕜] F)).trans (by simpa using hE)

/-- **Zeroth approximation number.** `a₀(T) = ‖T‖`, since only the zero map has rank `0`. -/
@[simp]
theorem singularValue_zero (T : E →L[𝕜] F) : T.singularValue 0 = ‖T‖₊ := by
  refine (T.singularValue_le_nnnorm 0).antisymm (le_singularValue_iff.mpr fun R hR ↦ ?_)
  obtain rfl : R = 0 := rank_eq_zero_iff.mp (by simpa using hR)
  simp

/-- The approximation numbers form an antitone sequence. -/
theorem antitone_singularValue (T : E →L[𝕜] F) : Antitone T.singularValue :=
  fun _ _ hmn ↦ le_singularValue_iff.mpr fun _ hR ↦
    T.singularValue_le_nnnorm_sub (hR.trans (by exact_mod_cast hmn))

/-- The approximation numbers are bounded above by the operator norm. -/
theorem bddAbove_range_singularValue (T : E →L[𝕜] F) : BddAbove (Set.range T.singularValue) :=
  ⟨‖T‖₊, Set.forall_mem_range.2 T.singularValue_le_nnnorm⟩

/-- The supremum of the approximation numbers is the operator norm, attained at `a₀(T)`. -/
@[simp]
theorem iSup_singularValue (T : E →L[𝕜] F) : ⨆ n, T.singularValue n = ‖T‖₊ :=
  (ciSup_le T.singularValue_le_nnnorm).antisymm
    (T.singularValue_zero ▸ le_ciSup T.bddAbove_range_singularValue 0)

/-- The approximation numbers of the zero map vanish. -/
@[simp]
theorem zero_singularValue (n : ℕ) : (0 : E →L[𝕜] F).singularValue n = 0 :=
  singularValue_eq_zero_of_rank_le (by simp)

/-- **Mixed-index additive inequality.** `a_{m+n}(S + T) ≤ aₘ(S) + aₙ(T)`. -/
theorem singularValue_add_index_le (S T : E →L[𝕜] F) (m n : ℕ) :
    (S + T).singularValue (m + n) ≤ S.singularValue m + T.singularValue n := by
  rw [S.singularValue_def m, T.singularValue_def n]
  refine NNReal.le_iInf_add_iInf fun R₁ R₂ ↦
    ((S + T).singularValue_le_nnnorm_sub (R := R₁.val + R₂.val) <|
      (rank_add_le_of_le R₁.property R₂.property).trans_eq (Nat.cast_add m n).symm).trans ?_
  rw [add_sub_add_comm]
  exact nnnorm_add_le _ _

/-- **Perturbative triangle bound.** `aₙ(S + T) ≤ aₙ(S) + ‖T‖`. -/
theorem singularValue_add_le (S T : E →L[𝕜] F) (n : ℕ) :
    (S + T).singularValue n ≤ S.singularValue n + ‖T‖₊ := by
  simpa using S.singularValue_add_index_le T n 0

/-- **Lipschitz bound at a fixed index.** `|aₙ(S) - aₙ(T)| ≤ ‖S - T‖`. -/
theorem abs_singularValue_sub_singularValue_le (S T : E →L[𝕜] F) (n : ℕ) :
    |(S.singularValue n : ℝ) - T.singularValue n| ≤ ‖S - T‖ := by
  have key (S T : E →L[𝕜] F) : (S.singularValue n : ℝ) ≤ T.singularValue n + ‖S - T‖ := by
    have := T.singularValue_add_le (S - T) n
    rw [add_sub_cancel] at this
    exact_mod_cast this
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (key S T), sub_le_iff_le_add'.mpr (norm_sub_rev T S ▸ key T S)⟩

/-- **Lipschitz continuity.** At each index, `T ↦ aₙ(T)` is `1`-Lipschitz in operator norm. -/
theorem lipschitzWith_singularValue (n : ℕ) :
    LipschitzWith 1 fun T : E →L[𝕜] F ↦ T.singularValue n :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa [NNReal.dist_eq, dist_eq_norm] using abs_singularValue_sub_singularValue_le S T n

/-- **Norm continuity.** At each index, `T ↦ aₙ(T)` is continuous in operator norm. -/
@[fun_prop]
theorem continuous_singularValue (n : ℕ) : Continuous fun T : E →L[𝕜] F ↦ T.singularValue n :=
  (lipschitzWith_singularValue n).continuous

/-- **Mixed-index product inequality.** `a_{m+n}(S T) ≤ aₘ(S) aₙ(T)`. -/
theorem singularValue_comp_add_le_mul (S : F →L[𝕜] G) (T : E →L[𝕜] F) (m n : ℕ) :
    (S.comp T).singularValue (m + n) ≤ S.singularValue m * T.singularValue n := by
  rw [S.singularValue_def m, T.singularValue_def n]
  refine NNReal.le_iInf_mul fun R₁ ↦ NNReal.le_mul_iInf fun R₂ ↦ ?_
  -- `S T - (R₁ T + (S - R₁) R₂) = (S - R₁)(T - R₂)`, and the subtracted map has rank `≤ m + n`.
  have h₁ : (R₁.val.comp T).rank ≤ m := by
    rw [toLinearMap_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans R₁.property
  have hrank : (R₁.val.comp T + (S - R₁.val).comp R₂.val).rank ≤ ↑(m + n) :=
    (rank_add_le_of_le h₁ ((S - R₁.val).rank_comp_le_of_rank_le R₂.property)).trans_eq
      (Nat.cast_add m n).symm
  refine ((S.comp T).singularValue_le_nnnorm_sub hrank).trans ?_
  have : S.comp T - (R₁.val.comp T + (S - R₁.val).comp R₂.val) = (S - R₁.val).comp (T - R₂.val)
      := by
    simp only [comp_sub, sub_comp]
    abel
  rw [this]
  exact opNNNorm_comp_le _ _

/-- Postcomposition with a bounded map scales approximation numbers by at most its norm. -/
theorem singularValue_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (A.comp T).singularValue n ≤ ‖A‖₊ * T.singularValue n := by
  simpa using A.singularValue_comp_add_le_mul T 0 n

/-- Precomposition with a bounded map scales approximation numbers by at most its norm. -/
theorem singularValue_comp_le_right (T : F →L[𝕜] G) (B : E →L[𝕜] F) (n : ℕ) :
    (T.comp B).singularValue n ≤ T.singularValue n * ‖B‖₊ := by
  simpa using T.singularValue_comp_add_le_mul B n 0

/-- **Two-sided ideal inequality.** `aₙ(A T B) ≤ ‖A‖ aₙ(T) ‖B‖`. -/
theorem singularValue_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) (n : ℕ) :
    (A.comp (T.comp B)).singularValue n ≤ ‖A‖₊ * T.singularValue n * ‖B‖₊ :=
  (A.singularValue_comp_le_left _ n).trans <| by
    rw [mul_assoc]
    gcongr
    exact T.singularValue_comp_le_right B n

/-- **Compression by contractions.** `aₙ(A T B) ≤ aₙ(T)` when `‖A‖ ≤ 1` and `‖B‖ ≤ 1`. -/
theorem singularValue_comp_comp_le_of_norm_le_one {A : G →L[𝕜] H} {B : E →L[𝕜] F}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (T : F →L[𝕜] G) (n : ℕ) :
    (A.comp (T.comp B)).singularValue n ≤ T.singularValue n := by
  have hA' : ‖A‖₊ ≤ 1 := mod_cast hA
  have hB' : ‖B‖₊ ≤ 1 := mod_cast hB
  calc (A.comp (T.comp B)).singularValue n ≤ ‖A‖₊ * T.singularValue n * ‖B‖₊ :=
        A.singularValue_comp_comp_le T B n
    _ ≤ 1 * T.singularValue n * 1 := by gcongr
    _ = T.singularValue n := by simp

/-- **Scalar homogeneity.** `aₙ(c T) = ‖c‖ aₙ(T)`. -/
@[simp]
theorem singularValue_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).singularValue n = ‖c‖₊ * T.singularValue n := by
  have hle (c : 𝕜) (T : E →L[𝕜] F) : (c • T).singularValue n ≤ ‖c‖₊ * T.singularValue n := by
    unfold singularValue
    rw [NNReal.mul_iInf]
    refine le_ciInf fun R ↦ ((c • T).singularValue_le_nnnorm_sub (R := c • R.val)
      ((Submodule.rank_mono (LinearMap.range_smul_le_range _ c)).trans R.property)).trans ?_
    rw [← smul_sub]
    exact nnnorm_smul_le _ _
  refine (hle c T).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ‖c‖₊ * T.singularValue n = ‖c‖₊ * (c⁻¹ • c • T).singularValue n := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖₊ * (‖c⁻¹‖₊ * (c • T).singularValue n) := by gcongr; exact hle _ _
    _ = (c • T).singularValue n := by
        rw [← mul_assoc, nnnorm_inv, mul_inv_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul]

/-! ### The Ky Fan gauge -/

/-- The Ky Fan gauge `Kₖ(T) = ∑_{n<k} aₙ(T)`: the sum of the first `k` approximation numbers
of `T`. -/
noncomputable def kyFanGauge (T : E →L[𝕜] F) (k : ℕ) : ℝ≥0 :=
  ∑ n ∈ Finset.range k, T.singularValue n

/-- `Kₖ(T)` is the sum of the approximation numbers `aₙ(T)` for `n < k`. -/
theorem kyFanGauge_def (T : E →L[𝕜] F) (k : ℕ) :
    T.kyFanGauge k = ∑ n ∈ Finset.range k, T.singularValue n := by
  rw [kyFanGauge]

/-- Each finite Ky Fan gauge is continuous for the operator norm topology. -/
@[fun_prop]
theorem continuous_kyFanGauge (k : ℕ) :
    Continuous fun T : E →L[𝕜] F ↦ T.kyFanGauge k := by
  simp only [kyFanGauge_def]
  exact continuous_finsetSum _ fun n _ ↦ continuous_singularValue n

/-- The empty Ky Fan gauge vanishes. -/
@[simp]
theorem kyFanGauge_zero (T : E →L[𝕜] F) : T.kyFanGauge 0 = 0 := by
  simp [kyFanGauge]

/-- Each Ky Fan gauge adds the next approximation number to the previous one. -/
theorem kyFanGauge_succ (T : E →L[𝕜] F) (k : ℕ) :
    T.kyFanGauge (k + 1) = T.kyFanGauge k + T.singularValue k :=
  Finset.sum_range_succ _ _

/-- The first Ky Fan gauge is the operator norm: `K₁(T) = ‖T‖`. -/
@[simp]
theorem kyFanGauge_one (T : E →L[𝕜] F) : T.kyFanGauge 1 = ‖T‖₊ := by
  simp [kyFanGauge_succ]

/-- The Ky Fan gauge is monotone in the number of summands. -/
theorem monotone_kyFanGauge (T : E →L[𝕜] F) : Monotone T.kyFanGauge :=
  fun _ _ hkl ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hkl)

/-- **Ky Fan lower comparison.** For `0 < k`, `‖T‖ ≤ Kₖ(T)`. -/
theorem nnnorm_le_kyFanGauge (T : E →L[𝕜] F) {k : ℕ} (hk : 0 < k) : ‖T‖₊ ≤ T.kyFanGauge k :=
  T.kyFanGauge_one ▸ T.monotone_kyFanGauge hk

/-- **Ky Fan upper comparison.** `Kₖ(T) ≤ k ‖T‖`. -/
theorem kyFanGauge_le_mul_nnnorm (T : E →L[𝕜] F) (k : ℕ) : T.kyFanGauge k ≤ k * ‖T‖₊ := by
  simpa [kyFanGauge] using
    Finset.sum_le_sum fun n (_ : n ∈ Finset.range k) ↦ T.singularValue_le_nnnorm n

/-- **Ky Fan comparison with the last term.** Since the approximation numbers decrease,
`(k + 1) aₖ(T) ≤ Kₖ₊₁(T)`. -/
theorem mul_singularValue_le_kyFanGauge_succ (T : E →L[𝕜] F) (k : ℕ) :
    (k + 1) * T.singularValue k ≤ T.kyFanGauge (k + 1) := by
  simpa [kyFanGauge] using Finset.card_nsmul_le_sum (Finset.range (k + 1)) T.singularValue
    (T.singularValue k) fun n hn ↦
      T.antitone_singularValue (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))

/-- **Ky Fan homogeneity.** `Kₖ(c T) = ‖c‖ Kₖ(T)`. -/
@[simp]
theorem kyFanGauge_smul (c : 𝕜) (T : E →L[𝕜] F) (k : ℕ) :
    (c • T).kyFanGauge k = ‖c‖₊ * T.kyFanGauge k := by
  simp [kyFanGauge, Finset.mul_sum]

/-- **Ky Fan two-sided ideal inequality.** `Kₖ(A T B) ≤ ‖A‖ Kₖ(T) ‖B‖`. -/
theorem kyFanGauge_comp_comp_le (A : G →L[𝕜] H) (T : F →L[𝕜] G) (B : E →L[𝕜] F) (k : ℕ) :
    (A.comp (T.comp B)).kyFanGauge k ≤ ‖A‖₊ * T.kyFanGauge k * ‖B‖₊ := by
  simp only [kyFanGauge, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun n _ ↦ singularValue_comp_comp_le A T B n

end ContinuousLinearMap


/- Min-max portion adapted from the Tau Ceti contributors' MinMax, Submodule and
Projection/Basic. Replaced a closure lemma and used the rc2 rank API. -/
namespace Submodule
variable {𝕜 : Type*}
universe u
theorem lift_rank_le_of_disjoint_ker [Ring 𝕜] {M : Type u} {N : Type v}
    [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    {V : Submodule 𝕜 M} {f : M →ₗ[𝕜] N} (h : Disjoint V (LinearMap.ker f)) :
    Cardinal.lift.{v} (Module.rank 𝕜 V) ≤ Cardinal.lift.{u} f.rank := by
  apply (f.rangeRestrict.domRestrict V).lift_rank_le_of_injective
  simpa only [LinearMap.injective_domRestrict_iff, LinearMap.ker_rangeRestrict] using h
end Submodule
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### Lower bounds from coercive subspaces -/

section Coercive

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Coercive-subspace lower bound.** If `V` has rank greater than `n` and `c ‖x‖ ≤ ‖T x‖` for
every `x ∈ V`, then `c ≤ aₙ(T)`. -/
theorem le_singularValue_of_lt_rank (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : (n : Cardinal) < Module.rank 𝕜 V) {c : ℝ} (hc : ∀ x ∈ V, c * ‖x‖ ≤ ‖T x‖) :
    c ≤ T.singularValue n := by
  rcases le_or_gt c 0 with h | h
  · exact h.trans (NNReal.coe_nonneg _)
  lift c to ℝ≥0 using h.le
  refine NNReal.coe_le_coe.mpr (le_singularValue_iff.mpr fun R hR ↦ ?_)
  -- Since `rank R ≤ n < rank V`, the map `R` kills a nonzero vector of `V`.
  obtain ⟨x, hxV, hRx, hx0⟩ : ∃ x ∈ V, R x = 0 ∧ x ≠ 0 := by
    by_contra! h
    have hle := (Submodule.lift_rank_le_of_disjoint_ker (Submodule.disjoint_def.mpr h)).trans
      (Cardinal.lift_le.mpr hR)
    rw [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
    exact hV.not_ge hle
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine NNReal.coe_le_coe.mp (le_of_mul_le_mul_right ?_ hx)
  calc (c : ℝ) * ‖x‖ ≤ ‖T x‖ := hc x hxV
    _ = ‖(T - R) x‖ := by simp [hRx]
    _ ≤ ‖T - R‖ * ‖x‖ := (T - R).le_opNorm x

/-- **Independent-family lower bound.** If `T` is `c`-coercive on the span of `n + 1` linearly
independent vectors, then `c ≤ aₙ(T)`. -/
theorem le_singularValue_of_linearIndependent (T : E →L[𝕜] F) {n : ℕ} {v : Fin (n + 1) → E}
    (hv : LinearIndependent 𝕜 v) {c : ℝ}
    (hc : ∀ x ∈ Submodule.span 𝕜 (Set.range v), c * ‖x‖ ≤ ‖T x‖) :
    c ≤ T.singularValue n := by
  refine T.le_singularValue_of_lt_rank ?_ hc
  have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  rw [← Module.finrank_eq_rank, finrank_span_eq_card hv, Fintype.card_fin]
  exact_mod_cast n.lt_succ_self

/-- **Approximation numbers of the identity.** On a normed space of rank `r`, a possibly infinite
cardinal, `aₙ(id) = 1` for `n < r` and `aₙ(id) = 0` for `r ≤ n`. -/
@[simp]
theorem singularValue_id (n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).singularValue n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 := by
  split_ifs with hn
  · refine le_antisymm (((ContinuousLinearMap.id 𝕜 E).singularValue_le_nnnorm n).trans ?_) ?_
    · exact_mod_cast norm_id_le
    · exact_mod_cast (ContinuousLinearMap.id 𝕜 E).le_singularValue_of_lt_rank
        (V := ⊤) (by rwa [rank_top]) (c := 1) (by simp)
  · exact singularValue_eq_zero_of_rank_domain_le _ (le_of_not_gt hn)

/-- **Approximation numbers of a finite-dimensional identity.** `aₙ(id) = 1` below the dimension
and `aₙ(id) = 0` at and above it. -/
theorem singularValue_id_of_finiteDimensional [FiniteDimensional 𝕜 E] (n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).singularValue n =
      if n < Module.finrank 𝕜 E then 1 else 0 := by
  simp [← Module.finrank_eq_rank]

end Coercive

section UnitNorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Coercive-subspace lower bound on unit vectors.** If `V` has rank greater than `n` and
`c ≤ ‖T x‖` for every unit vector `x ∈ V`, then `c ≤ aₙ(T)`. -/
theorem le_singularValue_of_lt_rank_of_unit_norm (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : (n : Cardinal) < Module.rank 𝕜 V) {c : ℝ}
    (hc : ∀ x ∈ V, ‖x‖ = 1 → c ≤ ‖T x‖) :
    c ≤ T.singularValue n := by
  refine T.le_singularValue_of_lt_rank hV fun x hxV ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu := hc (((‖x‖⁻¹ : ℝ) : 𝕜) • x) (V.smul_mem _ hxV) (by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hx.ne'])
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, ← div_eq_inv_mul,
    le_div_iff₀ hx] at hu
  exact hu

end UnitNorm

/-! ### The orthogonal-tail formula -/

section OrthogonalTail

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem rank_comp_starProjection_le {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module 𝕜 F] (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    [V.HasOrthogonalProjection] (hV : Module.rank 𝕜 V ≤ n) :
    (T ∘L V.starProjection).rank ≤ n := by
  apply T.rank_comp_le_of_rank_le
  rwa [LinearMap.rank, Submodule.range_starProjection]

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The projection approximant's error is bounded by the norm on the orthogonal complement. -/
theorem nnnorm_sub_comp_starProjection_le (T : E →L[𝕜] F) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] : ‖T - T ∘L V.starProjection‖₊ ≤ ‖T ∘L Vᗮ.subtypeL‖₊ := by
  refine opNNNorm_le_bound _ _ fun x ↦ ?_
  have hx : x - V.starProjection x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  calc ‖(T - T ∘L V.starProjection) x‖₊ = ‖(T ∘L Vᗮ.subtypeL) ⟨_, hx⟩‖₊ := by simp
    _ ≤ ‖T ∘L Vᗮ.subtypeL‖₊ * ‖x - V.starProjection x‖₊ :=
      (T ∘L Vᗮ.subtypeL).le_opNNNorm ⟨_, hx⟩
    _ ≤ ‖T ∘L Vᗮ.subtypeL‖₊ * ‖x‖₊ := by
      gcongr
      rw [← Submodule.starProjection_orthogonal_val]
      exact_mod_cast Vᗮ.norm_starProjection_apply_le x

/-- **Orthogonal-tail upper bound.** For every subspace `V` of rank at most `n`, `aₙ(T)` is at
most the operator norm of `T` restricted to `Vᗮ`. -/
theorem singularValue_le_nnnorm_comp_orthogonal (T : E →L[𝕜] F) {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) : T.singularValue n ≤ ‖T ∘L Vᗮ.subtypeL‖₊ := by
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt (Cardinal.natCast_lt_aleph0))
  exact (T.singularValue_le_nnnorm_sub (T.rank_comp_starProjection_le hV)).trans
    (T.nnnorm_sub_comp_starProjection_le V)

/-- **Orthogonal-tail min–max formula.** On a complete inner product space, `aₙ(T)` is the
infimum, over subspaces `V` of rank at most `n`, of the operator norm of `T` restricted
to `Vᗮ`. -/
theorem singularValue_eq_iInf_nnnorm_comp_orthogonal [CompleteSpace E] (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n =
      ⨅ V : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ n}, ‖T ∘L V.valᗮ.subtypeL‖₊ := by
  have : Nonempty {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  refine le_antisymm (le_ciInf fun V ↦ T.singularValue_le_nnnorm_comp_orthogonal V.property) ?_
  refine le_singularValue_iff.mpr fun R hR ↦ ?_
  -- `V = (ker R)ᗮ` meets `ker R` trivially, so `rank V ≤ rank R ≤ n`.
  set V := (LinearMap.ker (R : E →ₗ[𝕜] F))ᗮ
  have hV : Module.rank 𝕜 V ≤ n := by
    have hle := (Submodule.lift_rank_le_of_disjoint_ker
      (LinearMap.ker (R : E →ₗ[𝕜] F)).orthogonal_disjoint.symm).trans (Cardinal.lift_le.mpr hR)
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  refine (ciInf_le (OrderBot.bddBelow _) ⟨V, hV⟩).trans ?_
  -- `Vᗮ` is the closure of `ker R`, on which `‖R x‖ = 0`; so `‖T x‖ ≤ ‖(T - R) x‖` there.
  refine opNNNorm_le_bound _ _ fun x ↦ ?_
  have hx : (x : E) ∈ closure (LinearMap.ker (R : E →ₗ[𝕜] F) : Set E) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    exact x.property
  have hRx : ‖R x‖₊ = 0 := by
    have hs : closure (LinearMap.ker (R : E →ₗ[𝕜] F) : Set E) ⊆ {y | ‖R y‖₊ = 0} := by
      refine closure_minimal ?_ (isClosed_eq R.continuous.nnnorm continuous_const)
      intro y hy
      simp [show R y = 0 from hy]
    exact hs hx
  calc ‖(T ∘L Vᗮ.subtypeL) x‖₊ = ‖(T - R) x + R x‖₊ := by simp
    _ ≤ ‖(T - R) x‖₊ := by simpa [hRx] using nnnorm_add_le ((T - R) x) (R x)
    _ ≤ ‖T - R‖₊ * ‖x‖₊ := (T - R).le_opNNNorm x

end OrthogonalTail
end ContinuousLinearMap
open Filter Topology
open scoped NNReal
section InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Compactness implies approximability on an inner product space target.** The approximation
numbers of a compact operator into an inner product space tend to zero. The target need not be
complete. -/
theorem IsCompactOperator.tendsto_singularValue {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    Tendsto T.singularValue atTop (𝓝 0) := by
  -- For every `ε > 0` some approximation number of `T` is at most `ε`.
  have key (ε : ℝ) (hε : 0 < ε) : ∃ N, (T.singularValue N : ℝ) ≤ ε := by
    -- Cover the image of the closed unit ball by finitely many `ε`-balls centred in `t`.
    obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
    obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls hε
    -- Project onto the span `V` of the centres; the composite `P_V ∘ T` has finite rank.
    set V := Submodule.span 𝕜 t
    have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 ht
    set R := V.starProjection.comp T
    have hR : R.rank ≤ Module.finrank 𝕜 V := by
      refine (Submodule.rank_mono ?_).trans_eq (Module.finrank_eq_rank 𝕜 V).symm
      refine (LinearMap.range_comp_le_range _ _).trans ?_
      simp
    refine ⟨Module.finrank 𝕜 V, (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hR)).trans ?_⟩
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hKt (hTK ⟨x, by simp [hx], rfl⟩))
    have hyV : y ∈ V := Submodule.subset_span hy
    calc ‖(T - R) x‖ = Metric.infDist (T x) V := by
          change ‖T x - V.starProjection (T x)‖ = _
          rw [V.starProjection_minimal, Metric.infDist_eq_iInf]
          simp only [dist_eq_norm]
          rfl
      _ ≤ dist (T x) y := Metric.infDist_le_dist_of_mem hyV
      _ ≤ ε := (Metric.mem_ball.mp hxy).le
  refine (tendsto_order.mpr ⟨fun _ ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩)
  obtain ⟨N, hN⟩ := key (b / 2) (by positivity)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have : (T.singularValue n : ℝ) ≤ b / 2 :=
    (NNReal.coe_le_coe.mpr (T.antitone_singularValue hn)).trans hN
  exact NNReal.coe_lt_coe.mp (this.trans_lt (half_lt_self (NNReal.coe_pos.mpr hb)))
end InnerProductSpace
