/- Port note, 4.34.0-rc2. Replaced RadialFunction with an explicit equal-norm
predicate, inserted propext for set equality a.e., added strict radial decrease and the negative-power kernel comparison. -/
module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moving-Plane Reflections, Kernel Differences, and Radial Symmetry Criteria

Hyperplane reflection geometry, measure preservation, half-space integral decomposition,
Riesz-kernel difference signs, and criteria deducing radial symmetry and radial monotonicity
from reflection symmetries across hyperplanes through the origin.

## Main declarations

* `Papers.arxiv_2607_05922.movingPlane`, `Papers.arxiv_2607_05922.movingHalfSpace`,
  `Papers.arxiv_2607_05922.reflectMovingPlane`, `Papers.arxiv_2607_05922.movingGreenDiff`,
  `Papers.arxiv_2607_05922.stdUnitVec`, `Papers.arxiv_2607_05922.reflectMovingPlaneIsom`:
  moving-plane geometry and bundled affine isometry equivalence.
* `Papers.arxiv_2607_05922.measurePreserving_reflectMovingPlane`,
  `Papers.arxiv_2607_05922.integral_eq_add_setIntegral_movingHalfSpace`:
  volume preservation and half-space integral splitting.
* `Papers.arxiv_2607_05922.movingGreenDiff_nonneg`,
  `Papers.arxiv_2607_05922.movingGreenDiff_pos`: kernel-difference sign properties.
* `Papers.arxiv_2607_05922.isRadial_of_forall_reflectMovingPlane_zero_eq`,
  `Papers.arxiv_2607_05922.radialMono_of_reflectMovingPlane_le`: radial symmetry and radial
  monotonicity from hyperplane reflection identities and inequalities.

## Source correspondence

* `arXiv:2607.05922`, Section 2 (`\label{le2}`, `\label{603}`, `\label{604}`) and Section 3
  (Step 4): `movingPlane`, `movingHalfSpace`, `reflectMovingPlane`, `movingGreenDiff`,
  `stdUnitVec`, `reflectMovingPlaneIsom`, `integral_eq_add_setIntegral_movingHalfSpace`,
  `movingGreenDiff_nonneg`, `movingGreenDiff_pos`,
  `isRadial_of_forall_reflectMovingPlane_zero_eq`, `radialMono_of_reflectMovingPlane_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Moving-plane reflections and kernel differences -/

section MovingPlanes

/-- The moving hyperplane $T_\mu = \{x \in \mathbb{R}^n \mid \langle x, e \rangle = \mu\}$. -/
def movingPlane {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x e = μ}

theorem movingPlane_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    movingPlane e μ = {x | inner ℝ x e = μ} := by
  rfl

@[simp, grind =]
theorem mem_movingPlane_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingPlane e μ ↔ inner ℝ x e = μ :=
  Iff.rfl

/-- Every moving hyperplane $T_\mu$ is a Borel-measurable subset of $\mathbb{R}^n$. -/
theorem measurableSet_movingPlane {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    MeasurableSet (movingPlane e μ) :=
  (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet

/-- The closed moving half-space
$\Sigma_\mu = \{x \in \mathbb{R}^n \mid \langle x, e \rangle \le \mu\}$. -/
def movingHalfSpace {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x e ≤ μ}

theorem movingHalfSpace_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    movingHalfSpace e μ = {x | inner ℝ x e ≤ μ} := by
  rfl

@[simp, grind =]
theorem mem_movingHalfSpace_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingHalfSpace e μ ↔ inner ℝ x e ≤ μ :=
  Iff.rfl

/-- Every closed moving half-space $\Sigma_\mu$ is Borel measurable. -/
theorem measurableSet_movingHalfSpace {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    MeasurableSet (movingHalfSpace e μ) :=
  (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet

/-- Reflection $x_\mu = x - 2 (\langle x, e \rangle - \mu) e$ across the hyperplane $T_\mu$. -/
def reflectMovingPlane {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (2 * (inner ℝ x e - μ)) • e

theorem reflectMovingPlane_def {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlane e μ x = x - (2 * (inner ℝ x e - μ)) • e := by
  rfl

/-- Negating both the unit direction $e$ and the parameter $\mu$ preserves hyperplane
reflection. -/
theorem reflectMovingPlane_neg {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlane (-e) (-μ) x = reflectMovingPlane e μ x := by
  rw [reflectMovingPlane_def, reflectMovingPlane_def, inner_neg_right, smul_neg,
    show 2 * (-inner ℝ x e - -μ) = -(2 * (inner ℝ x e - μ)) by ring, neg_smul, neg_neg]

/-- The reflected Riesz-type kernel difference
$G(x, y) = \|x_\mu - y\|^\Lambda - \|x - y\|^\Lambda$. -/
def movingGreenDiff {n : ℕ} (Λ : ℝ) (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖reflectMovingPlane e μ x - y‖ ^ Λ - ‖x - y‖ ^ Λ

theorem movingGreenDiff_def {n : ℕ} (Λ : ℝ) (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    movingGreenDiff Λ e μ x y = ‖reflectMovingPlane e μ x - y‖ ^ Λ - ‖x - y‖ ^ Λ := by
  rfl

/-- The first standard basis vector $e_1 \in \mathbb{R}^n$ for $n \ge 1$. -/
def stdUnitVec {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

theorem stdUnitVec_def {n : ℕ} (hn : 1 ≤ n) :
    stdUnitVec hn = EuclideanSpace.single ⟨0, hn⟩ 1 := by
  rfl

@[simp, grind =]
theorem norm_stdUnitVec {n : ℕ} (hn : 1 ≤ n) : ‖stdUnitVec hn‖ = 1 := by
  simp [stdUnitVec]

@[simp, grind =]
theorem inner_stdUnitVec_right {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (stdUnitVec hn) = x ⟨0, hn⟩ := by
  rw [stdUnitVec_def, EuclideanSpace.inner_single_right]
  simp

@[simp, grind =]
theorem inner_stdUnitVec_left {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (stdUnitVec hn) x = x ⟨0, hn⟩ := by
  rw [real_inner_comm, inner_stdUnitVec_right]

@[simp, grind =]
theorem stdUnitVec_apply_zero {n : ℕ} (hn : 1 ≤ n) :
    stdUnitVec hn ⟨0, hn⟩ = 1 := by
  simp [stdUnitVec]

@[simp, grind =]
theorem stdUnitVec_apply_of_ne {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    stdUnitVec hn i = 0 := by
  simp [stdUnitVec, hi]

@[simp, grind =]
theorem reflectMovingPlane_stdUnitVec_zero {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlane (stdUnitVec hn) μ x ⟨0, hn⟩ = 2 * μ - x ⟨0, hn⟩ := by
  simp only [reflectMovingPlane, inner_stdUnitVec_right, PiLp.sub_apply, PiLp.smul_apply,
    stdUnitVec_apply_zero, smul_eq_mul, mul_one]
  ring

@[simp, grind =]
theorem reflectMovingPlane_stdUnitVec_of_ne {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    reflectMovingPlane (stdUnitVec hn) μ x i = x i := by
  simp [reflectMovingPlane, stdUnitVec_apply_of_ne hn hi]

private def reflectOriginLinear {n : ℕ} (e x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - (2 * inner ℝ x e) • e

private lemma reflectOriginLinear_norm {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectOriginLinear e x‖ = ‖x‖ := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsq : ‖reflectOriginLinear e x‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp only [reflectOriginLinear]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he2]
    ring
  nlinarith [norm_nonneg (reflectOriginLinear e x), norm_nonneg x]

private lemma reflectOriginLinear_invol {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectOriginLinear e (reflectOriginLinear e x) = x := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  dsimp only [reflectOriginLinear]
  rw [inner_sub_left, real_inner_smul_left, hee, mul_one,
    show 2 * (inner ℝ x e - 2 * inner ℝ x e) = -(2 * inner ℝ x e) by ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

private def reflectOriginLinearIsom {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectOriginLinear e
  map_add' x y := by
    dsimp only [reflectOriginLinear]
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    dsimp only [reflectOriginLinear, RingHom.id_apply]
    rw [real_inner_smul_left, smul_sub, smul_smul]
    congr 2
    ring
  invFun := reflectOriginLinear e
  left_inv := reflectOriginLinear_invol he
  right_inv := reflectOriginLinear_invol he
  norm_map' := reflectOriginLinear_norm he

private lemma reflectMovingPlane_eq_linear_add {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlane e μ x = reflectOriginLinear e x + (2 * μ) • e := by
  dsimp only [reflectMovingPlane, reflectOriginLinear]
  rw [mul_sub, sub_smul]
  abel

/-- For any unit vector $e$, reflection across $T_\mu$ reverses the inner product relative to
$\mu$: $\langle x_\mu, e \rangle = 2 \mu - \langle x, e \rangle$. -/
theorem inner_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (reflectMovingPlane e μ x) e = 2 * μ - inner ℝ x e := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [reflectMovingPlane_def, inner_sub_left, real_inner_smul_left, hee, mul_one]
  ring

/-- For any unit vector $e$, reflection across $T_\mu$ is an involution:
$(x_\mu)_\mu = x$. -/
theorem reflectMovingPlane_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlane e μ (reflectMovingPlane e μ x) = x := by
  rw [reflectMovingPlane_def, inner_reflectMovingPlane he, reflectMovingPlane_def]
  rw [show 2 * (2 * μ - inner ℝ x e - μ) = -(2 * (inner ℝ x e - μ)) by ring,
    neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- For any unit vector $e$, `reflectMovingPlane e μ` is involutive. -/
theorem involutive_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (μ : ℝ) : Function.Involutive (reflectMovingPlane e μ) :=
  reflectMovingPlane_reflectMovingPlane he μ

/-- Reflection across the hyperplane $T_\mu$ along a unit vector $e$, bundled as an affine isometry
equivalence of $\mathbb{R}^n$. -/
def reflectMovingPlaneIsom {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  AffineIsometryEquiv.mk' (reflectMovingPlane e μ) (reflectOriginLinearIsom e he) 0 fun x ↦ by
    have h0 : reflectMovingPlane e μ 0 = (2 * μ) • e := by
      simp [reflectMovingPlane, neg_smul]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, h0]
    exact reflectMovingPlane_eq_linear_add e μ x

@[simp, grind =]
theorem coe_reflectMovingPlaneIsom {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (he : ‖e‖ = 1) :
    ⇑(reflectMovingPlaneIsom e μ he) = reflectMovingPlane e μ := by
  rfl

theorem reflectMovingPlaneIsom_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    reflectMovingPlaneIsom e μ he x = reflectMovingPlane e μ x := by
  rfl

@[simp, grind =]
theorem reflectMovingPlaneIsom_symm {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (he : ‖e‖ = 1) :
    (reflectMovingPlaneIsom e μ he).symm = reflectMovingPlaneIsom e μ he := by
  refine AffineIsometryEquiv.ext fun x ↦ ?_
  apply (reflectMovingPlaneIsom e μ he).injective
  rw [AffineIsometryEquiv.apply_symm_apply, coe_reflectMovingPlaneIsom,
    reflectMovingPlane_reflectMovingPlane he]

/-- Reflection across any hyperplane $T_\mu$ along a unit vector $e$ preserves Lebesgue measure on
$\mathbb{R}^n$. -/
theorem measurePreserving_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) :
    MeasurePreserving (reflectMovingPlane e μ) volume volume := by
  have heq : reflectMovingPlane e μ =
      (fun y ↦ y + (2 * μ) • e) ∘ (reflectOriginLinearIsom e he) :=
    funext fun x ↦ reflectMovingPlane_eq_linear_add e μ x
  rw [heq]
  exact (measurePreserving_add_right volume ((2 * μ) • e)).comp
    (reflectOriginLinearIsom e he).measurePreserving

/-- Reflection across any hyperplane $T_\mu$ along a unit vector $e$ is a measurable embedding. -/
theorem measurableEmbedding_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) :
    MeasurableEmbedding (reflectMovingPlane e μ) :=
  (reflectMovingPlaneIsom e μ he).toHomeomorph.isClosedEmbedding.measurableEmbedding

/-- For any unit vector $e$, the hyperplane $T_\mu$ has Lebesgue measure zero in $\mathbb{R}^n$. -/
theorem volume_movingPlane_eq_zero {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (μ : ℝ) : volume (movingPlane e μ) = 0 := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ e).toLinearMap
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' (μ • e) K
  have hsub : movingPlane e μ ⊆ (S : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    change inner ℝ e (x - μ • e) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm x e, mem_movingPlane_iff.mp hx,
      hee, mul_one, sub_self]
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (μ + 1) • e ∈ S :=
      htop ▸ AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin n)) ((μ + 1) • e)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hmem
    change inner ℝ e ((μ + 1) • e - μ • e) = 0 at hmem
    rw [← sub_smul, add_sub_cancel_left, one_smul, hee] at hmem
    exact one_ne_zero hmem
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne)

/-- Points on the hyperplane $T_\mu$ are fixed by `reflectMovingPlane e μ`. -/
theorem reflectMovingPlane_of_mem_movingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingPlane e μ) :
    reflectMovingPlane e μ x = x := by
  rw [reflectMovingPlane_def, mem_movingPlane_iff.mp hx, sub_self, mul_zero, zero_smul, sub_zero]

/-- For a unit vector $e$, a point is fixed by `reflectMovingPlane e μ` if and only if it lies on
the hyperplane $T_\mu$. -/
theorem reflectMovingPlane_eq_self_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    reflectMovingPlane e μ x = x ↔ x ∈ movingPlane e μ := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  rw [reflectMovingPlane_def, sub_eq_self, smul_eq_zero, or_iff_left he0, mul_eq_zero,
    or_iff_right two_ne_zero, sub_eq_zero, mem_movingPlane_iff]

/-- Reflection along a unit vector $e$ maps points with $\langle x, e \rangle \ge \mu$ onto
$\Sigma_\mu$ and vice versa. -/
theorem reflectMovingPlane_mem_movingHalfSpace_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    reflectMovingPlane e μ x ∈ movingHalfSpace e μ ↔ μ ≤ inner ℝ x e := by
  rw [mem_movingHalfSpace_iff, inner_reflectMovingPlane he]
  constructor <;> intro h <;> linarith

/-- Reflection along a unit vector $e$ maps $\Sigma_\mu$ onto
$\{x \in \mathbb{R}^n \mid \mu \le \langle x, e \rangle\}$. -/
theorem le_inner_reflectMovingPlane_iff {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    μ ≤ inner ℝ (reflectMovingPlane e μ x) e ↔ x ∈ movingHalfSpace e μ := by
  rw [mem_movingHalfSpace_iff, inner_reflectMovingPlane he]
  constructor <;> intro h <;> linarith

/-- Preimage of $\Sigma_\mu$ under `reflectMovingPlane e μ` for a unit vector $e$. -/
theorem preimage_reflectMovingPlane_movingHalfSpace {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) :
    reflectMovingPlane e μ ⁻¹' movingHalfSpace e μ = {x | μ ≤ inner ℝ x e} := by
  ext x
  exact reflectMovingPlane_mem_movingHalfSpace_iff he

/-- Image of $\Sigma_\mu$ under `reflectMovingPlane e μ` for a unit vector $e$. -/
theorem image_reflectMovingPlane_movingHalfSpace {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) :
    reflectMovingPlane e μ '' movingHalfSpace e μ = {x | μ ≤ inner ℝ x e} := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (le_inner_reflectMovingPlane_iff he).mpr hy
  · intro hx
    exact ⟨reflectMovingPlane e μ x, (reflectMovingPlane_mem_movingHalfSpace_iff he).mpr hx,
      reflectMovingPlane_reflectMovingPlane he μ x⟩

/-- Composing a function with reflection across $T_\mu$ preserves Lebesgue integrability. -/
theorem integrable_comp_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (μ : ℝ) {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable (fun y ↦ F (reflectMovingPlane e μ y)) volume ↔ Integrable F volume :=
  (measurePreserving_reflectMovingPlane he μ).integrable_comp_emb
    (measurableEmbedding_reflectMovingPlane he μ)

/-- Decomposes an integral over $\mathbb{R}^n$ into integrals over the half-space $\Sigma_\mu$ of
$F(y)$ and its reflection $F(y_\mu)$. -/
theorem integral_eq_add_setIntegral_movingHalfSpace {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    ∫ y, F y =
      (∫ y in movingHalfSpace e μ, F y) +
        ∫ y in movingHalfSpace e μ, F (reflectMovingPlane e μ y) := by
  rw [← integral_add_compl (measurableSet_movingHalfSpace e μ) hF]
  congr 1
  rw [← (measurePreserving_reflectMovingPlane he μ).setIntegral_preimage_emb
    (measurableEmbedding_reflectMovingPlane he μ) F (movingHalfSpace e μ)ᶜ]
  have hpre : reflectMovingPlane e μ ⁻¹' (movingHalfSpace e μ)ᶜ =
      movingHalfSpace e μ \ movingPlane e μ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_movingHalfSpace_iff, inner_reflectMovingPlane he,
      not_le, Set.mem_sdiff, mem_movingPlane_iff]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hle, hne⟩; exact lt_of_le_of_ne (by linarith) (by intro h; apply hne; linarith)
  have hae : (movingHalfSpace e μ \ movingPlane e μ : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      movingHalfSpace e μ := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_movingPlane_eq_zero he μ)] with y hy
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  rw [hpre, setIntegral_congr_set hae]

/-- Reflection across $T_\mu$ along a unit vector $e$ preserves pairwise Euclidean distances:
$\|x_\mu - y_\mu\| = \|x - y\|$. -/
theorem norm_reflectMovingPlane_sub_reflectMovingPlane {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectMovingPlane e μ x - reflectMovingPlane e μ y‖ = ‖x - y‖ := by
  simpa only [dist_eq_norm, coe_reflectMovingPlaneIsom] using
    (reflectMovingPlaneIsom e μ he).isometry.dist_eq x y

/-- Symmetry of distance under hyperplane reflection: $\|x_\mu - y\| = \|x - y_\mu\|$. -/
theorem norm_reflectMovingPlane_sub {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectMovingPlane e μ x - y‖ = ‖x - reflectMovingPlane e μ y‖ := by
  rw [← norm_reflectMovingPlane_sub_reflectMovingPlane he μ x (reflectMovingPlane e μ y),
    reflectMovingPlane_reflectMovingPlane he]

/-- Exact norm-square difference under reflection across $T_\mu$:
$\|x_\mu - y\|^2 - \|x - y\|^2 = 4 (\mu - \langle x, e \rangle) (\mu - \langle y, e \rangle)$. -/
theorem norm_reflectMovingPlane_sub_sq_sub_norm_sub_sq {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectMovingPlane e μ x - y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (μ - inner ℝ x e) * (μ - inner ℝ y e) := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsub : reflectMovingPlane e μ x - y = (x - y) - (2 * (inner ℝ x e - μ)) • e := by
    rw [reflectMovingPlane_def, sub_right_comm]
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, he2]
  ring

/-- Exact origin norm-square difference under reflection across $T_\mu$:
$\|x\|^2 - \|x_\mu\|^2 = -4 \mu (\mu - \langle x, e \rangle)$. -/
theorem norm_sq_sub_norm_reflectMovingPlane_sq {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 - ‖reflectMovingPlane e μ x‖ ^ 2 = -4 * μ * (μ - inner ℝ x e) := by
  have h := norm_reflectMovingPlane_sub_sq_sub_norm_sub_sq he μ x 0
  simp only [sub_zero, inner_zero_left] at h
  linarith

/-- When $\mu \le 0$ and $x \in \Sigma_\mu$, reflection moves $x$ closer to the origin:
$\|x_\mu\| \le \|x\|$. -/
theorem norm_reflectMovingPlane_le {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {μ : ℝ} (hμ : μ ≤ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingHalfSpace e μ) :
    ‖reflectMovingPlane e μ x‖ ≤ ‖x‖ := by
  have hsq := norm_sq_sub_norm_reflectMovingPlane_sq he μ x
  have hprod : 0 ≤ -4 * μ * (μ - inner ℝ x e) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (mem_movingHalfSpace_iff.mp hx))
  nlinarith [norm_nonneg (reflectMovingPlane e μ x), norm_nonneg x]

/-- When $\mu < 0$ and $\langle x, e \rangle < \mu$, reflection moves $x$ strictly closer to the
origin: $\|x_\mu\| < \|x\|$. -/
theorem norm_reflectMovingPlane_lt {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {μ : ℝ} (hμ : μ < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ x e < μ) :
    ‖reflectMovingPlane e μ x‖ < ‖x‖ := by
  have hsq := norm_sq_sub_norm_reflectMovingPlane_sq he μ x
  have hprod : 0 < -4 * μ * (μ - inner ℝ x e) :=
    mul_pos (by linarith) (sub_pos.mpr hx)
  nlinarith [norm_nonneg (reflectMovingPlane e μ x), norm_nonneg x]

/-- For $x, y \in \Sigma_\mu$, reflection across $T_\mu$ does not decrease pairwise distance:
$\|x - y\| \le \|x_\mu - y\|$. -/
theorem norm_sub_le_norm_reflectMovingPlane_sub {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) {μ : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ movingHalfSpace e μ) (hy : y ∈ movingHalfSpace e μ) :
    ‖x - y‖ ≤ ‖reflectMovingPlane e μ x - y‖ := by
  have hsq := norm_reflectMovingPlane_sub_sq_sub_norm_sub_sq he μ x y
  have hprod : 0 ≤ 4 * (μ - inner ℝ x e) * (μ - inner ℝ y e) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (mem_movingHalfSpace_iff.mp hx)))
      (sub_nonneg.mpr (mem_movingHalfSpace_iff.mp hy))
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectMovingPlane e μ x - y)]

/-- For $x, y$ strictly inside $\Sigma_\mu$, reflection across $T_\mu$ strictly increases pairwise
distance: $\|x - y\| < \|x_\mu - y\|$. -/
theorem norm_sub_lt_norm_reflectMovingPlane_sub {n : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) {μ : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : inner ℝ x e < μ) (hy : inner ℝ y e < μ) :
    ‖x - y‖ < ‖reflectMovingPlane e μ x - y‖ := by
  have hsq := norm_reflectMovingPlane_sub_sq_sub_norm_sub_sq he μ x y
  have hprod : 0 < 4 * (μ - inner ℝ x e) * (μ - inner ℝ y e) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (sub_pos.mpr hy)
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectMovingPlane e μ x - y)]

/-- For $\Lambda > 0$ and $x, y \in \Sigma_\mu$, the kernel difference $G(x, y)$ is nonnegative. -/
theorem movingGreenDiff_nonneg {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) {μ : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ movingHalfSpace e μ) (hy : y ∈ movingHalfSpace e μ) :
    0 ≤ movingGreenDiff Λ e μ x y :=
  sub_nonneg.mpr <|
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_norm_reflectMovingPlane_sub he hx hy) hΛ.le

/-- For $\Lambda > 0$ and $\langle x, e \rangle < \mu$, $\langle y, e \rangle < \mu$, the kernel
difference $G(x, y)$ is strictly positive. -/
theorem movingGreenDiff_pos {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) {μ : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : inner ℝ x e < μ) (hy : inner ℝ y e < μ) :
    0 < movingGreenDiff Λ e μ x y :=
  sub_pos.mpr <|
    Real.rpow_lt_rpow (norm_nonneg _) (norm_sub_lt_norm_reflectMovingPlane_sub he hx hy) hΛ

/-- If a function is invariant under reflection across every hyperplane through the origin, then
it is radially symmetric about the origin (`Function.IsRadial`). -/
theorem isRadial_of_forall_reflectMovingPlane_zero_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∀ x, f (reflectMovingPlane e 0 x) = f x) :
    ∀ ⦃x y⦄, ‖x‖ = ‖y‖ → f x = f y := by
  intro x y hxy
  by_cases hxeq : x = y
  · subst hxeq; rfl
  · have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxeq
    have hdiff_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hdiff_ne
    let e : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdiff_pos.le),
        inv_mul_cancel₀ hdiff_pos.ne']
    have hinner : 2 * inner ℝ x (x - y) = ‖x - y‖ ^ 2 := by
      have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [hxy]
      have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hrefl : reflectMovingPlane e 0 x = y := by
      rw [reflectMovingPlane_def, sub_zero, real_inner_smul_right, smul_smul]
      have hcoeff : 2 * (‖x - y‖⁻¹ * inner ℝ x (x - y)) * ‖x - y‖⁻¹ = 1 := by
        calc
          2 * (‖x - y‖⁻¹ * inner ℝ x (x - y)) * ‖x - y‖⁻¹
              = (2 * inner ℝ x (x - y)) * (‖x - y‖ ^ 2)⁻¹ := by ring
          _ = ‖x - y‖ ^ 2 * (‖x - y‖ ^ 2)⁻¹ := by rw [hinner]
          _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hdiff_pos.ne')
      rw [hcoeff, one_smul, sub_sub_cancel]
    rw [← hrefl]
    exact (hf e he x).symm

/-- If a function on $\mathbb{R}^n$ ($n \ge 1$) is radially symmetric about the origin and
nonincreasing under negative-threshold hyperplane reflections along $e_1$, then it is radially
increasing about the origin. -/
theorem radialMono_of_reflectMovingPlane_le {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ ⦃x y⦄, ‖x‖ = ‖y‖ → f x = f y)
    (hle : ∀ μ < 0, ∀ x ∈ movingHalfSpace (stdUnitVec hn) μ,
      f (reflectMovingPlane (stdUnitVec hn) μ x) ≤ f x) :
    ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ → f x ≤ f y := by
  intro x y hxy
  rcases hxy.eq_or_lt with hxeq | hxlt
  · exact le_of_eq (hf hxeq)
  · let μ : ℝ := -(‖x‖ + ‖y‖) / 2
    have hμ : μ < 0 := by dsimp only [μ]; linarith [norm_nonneg x]
    let e := stdUnitVec hn
    let z : EuclideanSpace ℝ (Fin n) := (-‖y‖) • e
    let z' : EuclideanSpace ℝ (Fin n) := (-‖x‖) • e
    have hz_mem : z ∈ movingHalfSpace e μ := by
      rw [mem_movingHalfSpace_iff]
      simp only [z, real_inner_smul_left, real_inner_self_eq_norm_sq, e, norm_stdUnitVec hn,
        one_pow, mul_one, μ]
      linarith
    have hz_refl : reflectMovingPlane e μ z = z' := by
      rw [reflectMovingPlane_def]
      simp only [z, z', e, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_stdUnitVec hn,
        one_pow, mul_one, ← sub_smul, μ]
      congr 1
      ring
    have hz_norm : ‖z‖ = ‖y‖ := by simp [z, e, norm_smul]
    have hz'_norm : ‖z'‖ = ‖x‖ := by simp [z', e, norm_smul]
    calc
      f x = f z' := hf hz'_norm.symm
      _ = f (reflectMovingPlane e μ z) := by rw [hz_refl]
      _ ≤ f z := hle μ hμ z hz_mem
      _ = f y := hf hz_norm

/-- Added for the decreasing HLS orientation, with strict comparison off the plane. -/
theorem strictRadialDecrease_of_reflect_lt {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ ⦃x y⦄, ‖x‖ = ‖y‖ → f x = f y)
    (hle : ∀ μ < 0, ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x (stdUnitVec hn) < μ →
      f x < f (reflectMovingPlane (stdUnitVec hn) μ x)) :
    ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ < ‖y‖ → f y < f x := by
  intro x y hxlt
  let μ : ℝ := -(‖x‖ + ‖y‖) / 2
  have hμ : μ < 0 := by dsimp only [μ]; linarith [norm_nonneg x]
  let e := stdUnitVec hn
  let z : EuclideanSpace ℝ (Fin n) := (-‖y‖) • e
  let z' : EuclideanSpace ℝ (Fin n) := (-‖x‖) • e
  have hz_mem : inner ℝ z e < μ := by
    simp only [z, real_inner_smul_left, real_inner_self_eq_norm_sq, e, norm_stdUnitVec hn,
      one_pow, mul_one, μ]
    linarith
  have hz_refl : reflectMovingPlane e μ z = z' := by
    rw [reflectMovingPlane_def]
    simp only [z, z', e, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_stdUnitVec hn,
      one_pow, mul_one, ← sub_smul, μ]
    congr 1
    ring
  have hz_norm : ‖z‖ = ‖y‖ := by simp [z, e, norm_smul]
  have hz'_norm : ‖z'‖ = ‖x‖ := by simp [z', e, norm_smul]
  calc
    f y = f z := hf hz_norm.symm
    _ < f (reflectMovingPlane e μ z) := hle μ hμ z hz_mem
    _ = f z' := by rw [hz_refl]
    _ = f x := hf hz'_norm

/-- Riesz powers have the opposite comparison. Remove the diagonal before
using this identity in an integral with a negative exponent. -/
theorem rieszDifference_pos {n : ℕ} {a : ℝ} (ha : a < 0)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {μ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : inner ℝ x e < μ) (hy : inner ℝ y e < μ) (hne : x ≠ y) :
    0 < ‖x - y‖ ^ a - ‖reflectMovingPlane e μ x - y‖ ^ a :=
  sub_pos.mpr (Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (norm_sub_lt_norm_reflectMovingPlane_sub he hx hy) ha)

end MovingPlanes

end Papers.arxiv_2607_05922
