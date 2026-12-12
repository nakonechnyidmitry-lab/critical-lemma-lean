/- Adapted from l-oksanen/autoip to Lean 4.34.0-rc2. Consolidated
selected chapters in dependency order, removed citation-only attributes,
and used direct Mathlib imports. The source list is in SOURCES.md. -/
module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_def_singular_system/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _def_singular_system

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The conditions of a singular system `{(σ i, v i, u i)}` for `K` that do not concern the order of
the singular values: positivity from (1), and (2)–(4). The index set is an arbitrary type; the
initial segment of `ℕ`, the ordering and the null-sequence clause of (1) are the further conditions
of an ordered singular system. An orthonormal basis of a closed subspace is stated as an orthonormal
family whose closed span is that subspace. -/
public structure IsSingularSystem (K : E →L[𝕜] F) {ι : Type*}
    (σ : ι → ℝ) (v : ι → E) (u : ι → F) : Prop where
  /-- Condition (1), positivity: `σ i > 0` for every index. -/
  pos : ∀ i, 0 < σ i
  /-- Condition (2), orthonormality: `{v i}` is an orthonormal family. -/
  orthonormal_left : Orthonormal 𝕜 v
  /-- Condition (3), orthonormality: `{u i}` is an orthonormal family. -/
  orthonormal_right : Orthonormal 𝕜 u
  /-- Condition (2), completeness: the closed span of `{v i}` is `𝒩(K)ᗮ`. -/
  span_left : (Submodule.span 𝕜 (Set.range v)).topologicalClosure = (K.toLinearMap.ker)ᗮ
  /-- Condition (3), completeness: the closed span of `{u i}` is the closure of `ℛ(K)`. -/
  span_right :
    (Submodule.span 𝕜 (Set.range u)).topologicalClosure =
      K.toLinearMap.range.topologicalClosure
  /-- Condition (4), first half: `K v i = σ i u i`. -/
  map_left : ∀ i, K (v i) = (σ i : 𝕜) • u i
  /-- Condition (4), second half: `K* u i = σ i v i`. -/
  map_right : ∀ i, K.adjoint (u i) = (σ i : 𝕜) • v i

/-- A singular system `{(σₙ, vₙ, uₙ)}_{n ∈ I}` for `K`, indexed by an initial segment `I ⊆ ℕ`.
The indices start at `0` rather than `1`. -/
public structure IsOrderedSingularSystem (K : E →L[𝕜] F) {I : Set ℕ}
    (σ : I → ℝ) (v : I → E) (u : I → F) : Prop extends IsSingularSystem K σ v u where
  /-- The index set `I` is an initial segment of `ℕ`. -/
  isLowerSet : ∀ ⦃m n : ℕ⦄, n ∈ I → m ≤ n → m ∈ I
  /-- Condition (1), ordering: `σ₁ ≥ σ₂ ≥ ⋯`. -/
  antitone : Antitone σ
  /-- Condition (1), null sequence: `σₙ → 0` if `I` is infinite. -/
  tendsto_zero : I.Infinite → Filter.Tendsto σ Filter.atTop (nhds 0)

end _def_singular_system
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_def_singular_system/API.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {K : E →L[𝕜] F} {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F}

/-- Each left singular vector is orthogonal to `ker K`. -/
public theorem IsSingularSystem.mem_orthogonal_ker (hs : IsSingularSystem K σ v u) (i : ι) :
    v i ∈ (K.toLinearMap.ker)ᗮ := by
  rw [← hs.span_left]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
end

-- From AutoIp/_part_1_funcanal/_ch_03_hilbert_spaces/_lem_kernel_normal/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_kernel_normal

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The normal operator has the same co-range: for `T ∈ 𝓛(X, Y)` between Hilbert spaces, the
closure of `R(T*T)` equals the closure of `R(T*)`, the second identity of the node. -/
public theorem ContinuousLinearMap.topologicalClosure_range_adjoint_comp_self
    [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) :
    (T.adjoint ∘L T).toLinearMap.range.topologicalClosure =
      T.adjoint.toLinearMap.range.topologicalClosure := by
  have hsa : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T ∘L T) =
      ContinuousLinearMap.adjoint T ∘L T := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  calc (LinearMap.range (ContinuousLinearMap.adjoint T ∘L T).toLinearMap).topologicalClosure
      = ((ContinuousLinearMap.adjoint T ∘L T).ker)ᗮ := by
        rw [ContinuousLinearMap.orthogonal_ker, hsa]
    _ = (T.ker)ᗮ := by rw [ContinuousLinearMap.ker_adjoint_comp_self]
    _ = (LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).topologicalClosure :=
        ContinuousLinearMap.orthogonal_ker T

end _lem_kernel_normal
end

-- From AutoIp/_part_1_funcanal/_ch_04_orthonormal_series/_lem_inner_through_series/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_inner_through_series

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- The inner product commutes with a series in its second slot, the display (*) of the
node's proof: if `∑ₙ xₙ` converges to `x`, then `∑ₙ ⟨z, xₙ⟩` converges to `⟨z, x⟩`. -/
public theorem HasSum.inner_right {f : ι → E} {x : E} (hf : HasSum f x) (z : E) :
    HasSum (fun i => inner 𝕜 z (f i)) (inner 𝕜 z x) := by
  simpa using hf.mapL (innerSL 𝕜 z)

/-- The inner product commutes with a series: if `∑ₙ xₙ` converges to `x`, then
`∑ₙ ⟨xₙ, z⟩` converges to `⟨x, z⟩`, so `⟨∑ₙ xₙ, z⟩ = ∑ₙ ⟨xₙ, z⟩`. -/
public theorem HasSum.inner_left {f : ι → E} {x : E} (hf : HasSum f x) (z : E) :
    HasSum (fun i => inner 𝕜 (f i) z) (inner 𝕜 x z) := by
  have h := (HasSum.inner_right hf z).map (starRingEnd 𝕜) continuous_star
  simpa only [Function.comp_def, inner_conj_symm] using h

/-- Consequently the coefficients of an expansion in an orthonormal system `{eₙ}` are unique:
if `∑ₙ cₙ eₙ` and `∑ₙ dₙ eₙ` both converge to `x`, then `cₙ = dₙ` for every `n`. -/
public theorem Orthonormal.eq_of_hasSum_smul {e : ι → E} (he : Orthonormal 𝕜 e) {c d : ι → 𝕜}
    {x : E} (hc : HasSum (fun i => c i • e i) x) (hd : HasSum (fun i => d i • e i) x) :
    c = d := by
  classical
  have key : ∀ b : ι → 𝕜, HasSum (fun i => b i • e i) x → ∀ j, inner 𝕜 (e j) x = b j := by
    intro b hb j
    have h := HasSum.inner_right (𝕜 := 𝕜) hb (e j)
    simp only [inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero] at h
    have hfun : (fun i => if j = i then b i else 0) = fun i => if i = j then b j else 0 := by
      funext i
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hfun] at h
    exact h.unique (hasSum_ite_eq j (b j))
  funext j
  rw [← key c hc j, ← key d hd j]

end _lem_inner_through_series
end

-- From AutoIp/_part_1_funcanal/_ch_04_orthonormal_series/_lem_riesz_fischer/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_riesz_fischer

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- Riesz–Fischer for orthonormal systems, the last assertion: if `∑ₙ cₙ eₙ` converges to
`x`, the coefficients of the sum are the `cₙ`, that is, `⟨eⱼ, x⟩ = cⱼ` for every `j`.

This holds without completeness of `X`. -/
public theorem Orthonormal.inner_right_of_hasSum {e : ι → E} (he : Orthonormal 𝕜 e)
    {c : ι → 𝕜} {x : E} (hx : HasSum (fun i => c i • e i) x) (j : ι) :
    inner 𝕜 (e j) x = c j := by
  classical
  have h := HasSum.inner_right (𝕜 := 𝕜) hx (e j)
  simp only [inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero] at h
  have hfun : (fun i => if j = i then c i else 0) = fun i => if i = j then c j else 0 := by
    funext i
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hfun] at h
  exact h.unique (hasSum_ite_eq j (c j))

/-- Riesz–Fischer for orthonormal systems, the norm identity: if `∑ₙ cₙ eₙ` converges to `x`,
then `‖x‖² = ∑ₙ |cₙ|²`.

This holds without completeness of `X`. -/
public theorem Orthonormal.norm_sq_eq_tsum_norm_sq
    {e : ι → E} (he : Orthonormal 𝕜 e) {c : ι → 𝕜} {x : E}
    (hx : HasSum (fun i => c i • e i) x) :
    ‖x‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 := by
  -- Push `x` through the *first* slot: the `i`-th term becomes `conj (c i) * ⟪e i, x⟫`,
  -- and `inner_right_of_hasSum` identifies `⟪e i, x⟫` with `c i`, leaving `‖c i‖ ^ 2`.
  have h := HasSum.inner_left (𝕜 := 𝕜) hx x
  have hfun : (fun i => (inner 𝕜 (c i • e i) x : 𝕜)) =
      fun i => (RCLike.ofReal (‖c i‖ ^ 2) : 𝕜) := by
    funext i
    rw [inner_smul_left, Orthonormal.inner_right_of_hasSum he hx i, RCLike.conj_mul]
    simp
  rw [hfun] at h
  have hre := h.mapL (RCLike.reCLM (K := 𝕜))
  simp only [RCLike.reCLM_apply, RCLike.ofReal_re] at hre
  rw [hre.tsum_eq, inner_self_eq_norm_sq]

/-- Riesz–Fischer for orthonormal systems: for scalars `cₙ`, the series `∑ₙ cₙ eₙ` converges
if and only if `∑ₙ |cₙ|² < ∞`. -/
public theorem Orthonormal.summable_iff_norm_sq_summable [CompleteSpace E]
    {e : ι → E} (he : Orthonormal 𝕜 e) (c : ι → 𝕜) :
    Summable (fun i => c i • e i) ↔ Summable (fun i => ‖c i‖ ^ 2) := by
  -- The family form is stated through `LinearIsometry.toSpanSingleton`; `simpa` applies its
  -- `@[simp]` apply-equation.
  simpa using he.orthogonalFamily.summable_iff_norm_sq_summable c

end _lem_riesz_fischer
end

-- From AutoIp/_part_1_funcanal/_ch_04_orthonormal_series/_lem_riesz_fischer/API.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- For an orthonormal family `eᵢ` and bounded scalars `aᵢ`, the series `∑ᵢ aᵢ ⟨eᵢ, x⟩ eᵢ`
converges for every `x`. -/
public
theorem Orthonormal.summable_mul_inner_smul [CompleteSpace E] {e : ι → E} (he : Orthonormal 𝕜 e)
    {a : ι → 𝕜} (ha : ∃ C, ∀ i, ‖a i‖ ≤ C) (x : E) :
    Summable (fun i => (a i * inner 𝕜 (e i) x) • e i) := by
  obtain ⟨C, hC⟩ := ha
  rw [he.summable_iff_norm_sq_summable]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((he.inner_products_summable (x := x)).mul_left (max C 0 ^ 2))
  rw [norm_mul, mul_pow]
  have hb : ‖a i‖ ≤ max C 0 := le_trans (hC i) (le_max_left _ _)
  have h2 : ‖a i‖ ^ 2 ≤ max C 0 ^ 2 := by nlinarith [norm_nonneg (a i)]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)
end

-- From AutoIp/_part_1_funcanal/_ch_06_compact_operators/_lem_compact_seq/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_compact_seq

open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- T is compact if and only if every bounded sequence (xₙ) in `E` has a subsequence
(x_{φ(k)}) with (Tx_{φ(k)}) convergent in `F`. Here T is taken to be a bounded linear
operator. -/
public theorem isCompactOperator_iff_tendsto_subseq (T : E →L[𝕜] F) :
    IsCompactOperator T ↔
      ∀ (x : ℕ → E) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
        ∃ (φ : ℕ → ℕ) (y : F), StrictMono φ ∧
          Filter.Tendsto (fun k => T (x (φ k))) Filter.atTop (nhds y) := by
  constructor
  · -- `→`: the range of a bounded sequence is bounded, so its image has compact closure,
    -- and a compact metric space is sequentially compact.
    intro hT x C hC
    have hbdd : Bornology.IsBounded (Set.range x) :=
      isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
    have hcomp := hT.isCompact_closure_image_of_bounded hbdd
    have hmem : ∀ n, T (x n) ∈ closure (T '' Set.range x) := fun n =>
      subset_closure ⟨x n, ⟨n, rfl⟩, rfl⟩
    obtain ⟨y, -, φ, hφ, hconv⟩ := hcomp.tendsto_subseq hmem
    exact ⟨φ, y, hφ, hconv⟩
  · -- `←`: sequential compactness of `closure (T '' closedBall 0 1)`, via approximants.
    intro h
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (T : E →ₗ[𝕜] F) one_pos).mpr (IsSeqCompact.isCompact ?_)
    intro z hz
    have hpick : ∀ n : ℕ, ∃ v : E, ‖v‖ ≤ 1 ∧ dist (z n) (T v) < 1 / (n + 1) := by
      intro n
      obtain ⟨w, hw, hd⟩ :=
        Metric.mem_closure_iff.mp (hz n) (1 / (n + 1)) (by positivity)
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, by simpa using hv, hd⟩
    choose v hv hd using hpick
    obtain ⟨φ, y, hφ, hconv⟩ := h v 1 hv
    have hy : y ∈ closure ((T : E →ₗ[𝕜] F) '' Metric.closedBall 0 1) :=
      mem_closure_of_tendsto hconv
        (Filter.Eventually.of_forall fun k => ⟨v (φ k), by simpa using hv (φ k), rfl⟩)
    refine ⟨y, hy, φ, hφ, ?_⟩
    -- `z ∘ φ` and `T ∘ v ∘ φ` differ by a null sequence
    rw [tendsto_iff_dist_tendsto_zero]
    have hle : ∀ k : ℕ, dist (z (φ k)) y ≤ 1 / (k + 1) + dist (T (v (φ k))) y := by
      intro k
      refine (dist_triangle (z (φ k)) (T (v (φ k))) y).trans ?_
      gcongr
      refine (hd (φ k)).le.trans ?_
      gcongr
      exact_mod_cast hφ.le_apply
    have hzero : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + dist (T (v (φ k))) y)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.add (tendsto_iff_dist_tendsto_zero.mp hconv)
    exact squeeze_zero (fun k => dist_nonneg) hle hzero

end _lem_compact_seq
end

-- From AutoIp/_part_1_funcanal/_ch_06_compact_operators/_lem_compact_seq/API.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An operator into a Banach space is compact if the image of the closed unit ball is
totally bounded. -/
public
theorem isCompactOperator_of_totallyBounded_image_closedBall [CompleteSpace F] {T : E →L[𝕜] F}
    (h : TotallyBounded ((T : E →ₗ[𝕜] F) '' Metric.closedBall (0 : E) 1)) :
    IsCompactOperator T :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[𝕜] F) one_pos).mpr
    (TotallyBounded.isCompact_of_isClosed h.closure isClosed_closure)
end

-- From AutoIp/_part_1_funcanal/_ch_06_compact_operators/_lem_finrank_compact/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_finrank_compact

open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded linear operator T between normed spaces with finite-dimensional range 𝓡(T) is
compact. -/
public theorem IsCompactOperator.of_finiteDimensional_range (T : E →L[𝕜] F)
    (h : FiniteDimensional 𝕜 T.toLinearMap.range) : IsCompactOperator T := by
  -- Corestrict to the range, which is proper because it is finite-dimensional over an
  -- `RCLike` field, then compose back in.
  have hproper : ProperSpace (LinearMap.range T.toLinearMap) :=
    FiniteDimensional.proper_rclike 𝕜 _
  have hcod : IsCompactOperator
      (T.codRestrict (LinearMap.range T.toLinearMap) fun x => ⟨x, rfl⟩) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact hcod.clm_comp (LinearMap.range T.toLinearMap).subtypeL

end _lem_finrank_compact
end

-- From AutoIp/_part_1_funcanal/_ch_07_spectral_theory/_thm_max_eigenvalue/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _thm_max_eigenvalue

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]

/-- A nonzero compact self-adjoint operator K on a Hilbert space has an eigenvalue λ₁ with
|λ₁| = ‖K‖: there is u ≠ 0 with Ku = λ₁u. The statement holds over the real and the
complex scalars alike. -/
public theorem IsSelfAdjoint.exists_eigenvalue_norm_eq_norm {K : H →L[𝕜] H}
    (hsa : IsSelfAdjoint K) (hc : IsCompactOperator K) (hne : K ≠ 0) :
    ∃ (lam : 𝕜) (u : H), u ≠ 0 ∧ K u = lam • u ∧ ‖lam‖ = ‖K‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hK0 : 0 < ‖K‖ := norm_pos_iff.mpr hne
  have hrad : spectralRadius 𝕜 K = ‖K‖₊ := ContinuousLinearMap.spectralRadius_eq_nnnorm K hsa
  have hnonempty : (spectrum 𝕜 K).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h
    rw [spectralRadius, h] at hrad
    simp only [iSup_emptyset] at hrad
    exact hK0.ne' (by exact_mod_cast congrArg ENNReal.toReal hrad.symm)
  obtain ⟨lam, hlam, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hnonempty
  have hlamnorm : ‖lam‖ = ‖K‖ := by
    have h1 : ‖lam‖₊ = ‖K‖₊ := by exact_mod_cast hnorm.trans hrad
    exact congrArg NNReal.toReal h1
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h] at hlamnorm; simp at hlamnorm; exact hK0.ne' hlamnorm.symm
  have hev : Module.End.HasEigenvalue (K : Module.End 𝕜 H) lam :=
    (hc.hasEigenvalue_iff_mem_spectrum hlam0).mpr hlam
  obtain ⟨u, hmem, hu0⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hmem
  exact ⟨lam, u, hu0, hmem, hlamnorm⟩

end _thm_max_eigenvalue
end

-- From AutoIp/_part_1_funcanal/_ch_07_spectral_theory/_thm_spectral_diagonal/Helpers.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A rank-one operator `x ↦ a ⟪v, x⟫ • v` with a **real** coefficient is self-adjoint. -/
public theorem isSelfAdjoint_of_apply_eq_smul_inner [CompleteSpace H] {T : H →L[𝕜] H} {a : ℝ}
    {v : H}
    (hT : ∀ x, T x = ((a : 𝕜) * inner 𝕜 v x) • v) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change (inner 𝕜 (T x) y : 𝕜) = inner 𝕜 x (T y)
  rw [hT, hT, inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal,
    inner_conj_symm]
  ring

/-- A rank-one operator is compact. -/
public theorem isCompactOperator_of_apply_eq_smul_inner {T : H →L[𝕜] H} {a : ℝ} {v : H}
    (hT : ∀ x, T x = ((a : 𝕜) * inner 𝕜 v x) • v) : IsCompactOperator T := by
  refine IsCompactOperator.of_finiteDimensional_range _ ?_
  have hle : LinearMap.range T.toLinearMap ≤ Submodule.span 𝕜 {v} := by
    rintro y ⟨x, rfl⟩
    change T x ∈ _
    rw [hT]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({v} : Set H)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _)
  exact Submodule.finiteDimensional_of_le hle

/-- Every compact self-adjoint operator on a nontrivial space has a **unit** eigenvector
whose eigenvalue is real and has modulus the operator norm. -/
public theorem exists_unit_eigenvector_norm_eq_norm [CompleteSpace H] [Nontrivial H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTs : IsSelfAdjoint T) :
    ∃ p : ℝ × H, ‖p.2‖ = 1 ∧ T p.2 = ((p.1 : 𝕜)) • p.2 ∧ |p.1| = ‖T‖ := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H)
  have hunit : ∀ z : H, z ≠ 0 → ‖((‖z‖ : 𝕜))⁻¹ • z‖ = 1 := by
    intro z hz
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr hz]
  rcases eq_or_ne T 0 with rfl | hT0
  · exact ⟨(0, ((‖z₀‖ : 𝕜))⁻¹ • z₀), hunit z₀ hz₀, by simp, by simp⟩
  · obtain ⟨mu, v, hv0, hTv, hmun⟩ := hTs.exists_eigenvalue_norm_eq_norm hTc hT0
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hTs
    have hvv : (inner 𝕜 v v : 𝕜) ≠ 0 := by
      simpa [inner_self_eq_zero] using hv0
    have hconj : (starRingEnd 𝕜) mu = mu := by
      have h1 : (inner 𝕜 (T v) v : 𝕜) = inner 𝕜 v (T v) := hsym v v
      rw [hTv, inner_smul_left, inner_smul_right] at h1
      exact mul_right_cancel₀ hvv h1
    have hre : ((RCLike.re mu : ℝ) : 𝕜) = mu := RCLike.conj_eq_iff_re.mp hconj
    refine ⟨(RCLike.re mu, ((‖v‖ : 𝕜))⁻¹ • v), hunit v hv0, ?_, ?_⟩
    · dsimp only
      rw [hre, map_smul, hTv, smul_comm]
    · dsimp only
      conv_rhs => rw [← hmun, ← hre]
      exact (RCLike.norm_ofReal _).symm

/-- In an expansion `K x = ∑ λᵢ ⟪uᵢ, x⟫ uᵢ` over an orthonormal family with `λᵢ → 0`, each
nonzero `μ` is taken by finitely many `λᵢ`, its eigenspace is finite-dimensional, and its
dimension is the number of indices with `λᵢ = μ`. -/
public theorem finite_and_finrank_eigenspace_eq_card {K : H →L[𝕜] H} {I : Set ℕ}
    {lam : I → ℝ} {u : I → H} (hon : Orthonormal 𝕜 u)
    (htend : I.Infinite → Filter.Tendsto lam Filter.atTop (nhds 0))
    (hsum : ∀ x : H, HasSum (fun i => ((lam i : 𝕜) * inner 𝕜 (u i) x) • u i)
      (K x)) {μ : ℝ} (hμ : μ ≠ 0) :
    {i | lam i = μ}.Finite ∧
      FiniteDimensional 𝕜 (Module.End.eigenspace (K : Module.End 𝕜 H) (μ : 𝕜)) ∧
      Module.finrank 𝕜 (Module.End.eigenspace (K : Module.End 𝕜 H) (μ : 𝕜)) =
        Nat.card {i // lam i = μ} := by
  classical
  set S : Set I := {i | lam i = μ} with hSdef
  have hSfin : S.Finite := by
    by_cases hI : I.Infinite
    · have : Nonempty I := hI.nonempty.to_subtype
      have hev := (htend hI).eventually (Metric.ball_mem_nhds 0 (abs_pos.mpr hμ))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine (Set.finite_Iio N).subset fun i hi => ?_
      by_contra hlt
      have h := hN i (not_lt.mp hlt)
      rw [Real.dist_eq, sub_zero] at h
      have hi' : lam i = μ := hi
      rw [hi'] at h
      exact lt_irrefl _ h
    · have : Finite I := Set.not_infinite.mp hI |>.to_subtype
      exact Set.toFinite S
  have hcoef : ∀ (x : H) (j : I),
      inner 𝕜 (u j) (K x) = (RCLike.ofReal (lam j) : 𝕜) * inner 𝕜 (u j) x :=
    fun x j => hon.inner_right_of_hasSum (hsum x) j
  have heig : ∀ j : I, K (u j) = (RCLike.ofReal (lam j) : 𝕜) • u j := by
    intro j
    have h := hsum (u j)
    have hfun : (fun i => ((RCLike.ofReal (lam i) : 𝕜) * inner 𝕜 (u i) (u j)) • u i)
        = fun i => if i = j then (RCLike.ofReal (lam j) : 𝕜) • u j else 0 := by
      funext i
      rw [orthonormal_iff_ite.mp hon i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hfun] at h
    exact h.unique (hasSum_ite_eq j _)
  have hspan : Module.End.eigenspace (K : Module.End 𝕜 H) (RCLike.ofReal μ)
      = Submodule.span 𝕜 (Set.range (fun i : S => u i)) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx' : K x = (RCLike.ofReal μ : 𝕜) • x := hx
      have hzero : ∀ j : I, j ∉ S → inner 𝕜 (u j) x = 0 := by
        intro j hj
        have h1 := hcoef x j
        rw [hx', inner_smul_right] at h1
        have hne : (RCLike.ofReal μ : 𝕜) - RCLike.ofReal (lam j) ≠ 0 := by
          rw [sub_ne_zero, Ne, RCLike.ofReal_inj]
          exact fun h => hj h.symm
        have h2 : ((RCLike.ofReal μ : 𝕜) - RCLike.ofReal (lam j)) * inner 𝕜 (u j) x = 0 := by
          rw [sub_mul, h1, sub_self]
        exact (mul_eq_zero.mp h2).resolve_left hne
      have hfs := hsum x
      have hsupp : ∀ j ∉ hSfin.toFinset,
          ((RCLike.ofReal (lam j) : 𝕜) * inner 𝕜 (u j) x) • u j = 0 := by
        intro j hj
        rw [Set.Finite.mem_toFinset] at hj
        rw [hzero j hj, mul_zero, zero_smul]
      have hKx := hfs.unique (hasSum_sum_of_ne_finset_zero hsupp)
      have hμ' : (RCLike.ofReal μ : 𝕜) ≠ 0 := by simpa using hμ
      have hxeq : x = (RCLike.ofReal μ : 𝕜)⁻¹ • K x := by
        rw [hx', smul_smul, inv_mul_cancel₀ hμ', one_smul]
      rw [hxeq, hKx]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
      rw [Set.Finite.mem_toFinset] at hj
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      change K (u j) = (RCLike.ofReal μ : 𝕜) • u j
      have hj' : lam j = μ := hj
      rw [heig j, hj']
  have : Fintype S := hSfin.fintype
  have hli : LinearIndependent 𝕜 (fun i : S => u i) :=
    hon.linearIndependent.comp _ Subtype.val_injective
  refine ⟨hSfin, ?_, ?_⟩
  · rw [hspan]
    exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  · rw [hspan, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card]
    rfl
end

-- From AutoIp/_part_1_funcanal/_ch_07_spectral_theory/_thm_spectral_diagonal/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _thm_spectral_diagonal

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]

/-- Let K be compact and self-adjoint on a Hilbert space `H`. Then there are an initial
segment I ⊆ ℕ, an orthonormal system (uₙ)_{n ∈ I} and nonzero reals (λₙ)_{n ∈ I} with
|λ₁| ≥ |λ₂| ≥ ⋯ such that Kx = ∑_{n ∈ I} λₙ⟨uₙ, x⟩uₙ for all x ∈ H, and the closed span of
(uₙ) is the closure of 𝓡(K), so that (uₙ) is an orthonormal basis of it. If I is infinite then
λₙ → 0. Each nonzero real μ occurs among the λₙ exactly dim 𝒩(K − μ Id) < ∞ times. -/
public theorem IsSelfAdjoint.exists_ordered_hasSum_smul_inner {K : H →L[𝕜] H}
    (hsa : IsSelfAdjoint K) (hc : IsCompactOperator K) :
    ∃ (I : Set ℕ) (lam : I → ℝ) (u : I → H),
      (∀ ⦃m n : ℕ⦄, n ∈ I → m ≤ n → m ∈ I) ∧
      Orthonormal 𝕜 u ∧
      (∀ i, lam i ≠ 0) ∧
      Antitone (fun i => |lam i|) ∧
      (I.Infinite → Filter.Tendsto lam Filter.atTop (nhds 0)) ∧
      (∀ x : H, HasSum (fun i => ((lam i : 𝕜) * inner 𝕜 (u i) x) • u i)
        (K x)) ∧
      (Submodule.span 𝕜 (Set.range u)).topologicalClosure =
        K.toLinearMap.range.topologicalClosure ∧
      (∀ μ : ℝ, μ ≠ 0 → {i | lam i = μ}.Finite ∧
        FiniteDimensional 𝕜 (Module.End.eigenspace (K : Module.End 𝕜 H) (μ : 𝕜)) ∧
        Module.finrank 𝕜 (Module.End.eigenspace (K : Module.End 𝕜 H) (μ : 𝕜)) =
          Nat.card {i // lam i = μ}) := by
  have aux :
      ∃ (I : Set ℕ) (lam : I → ℝ) (u : I → H),
        (∀ ⦃m n : ℕ⦄, n ∈ I → m ≤ n → m ∈ I) ∧
        Orthonormal 𝕜 u ∧
        (∀ i, lam i ≠ 0) ∧
        Antitone (fun i => |lam i|) ∧
        (I.Infinite → Filter.Tendsto lam Filter.atTop (nhds 0)) ∧
        (∀ x : H, HasSum (fun i => ((RCLike.ofReal (lam i) : 𝕜) * inner 𝕜 (u i) x) • u i)
          (K x)) ∧
        (Submodule.span 𝕜 (Set.range u)).topologicalClosure =
          (LinearMap.range K.toLinearMap).topologicalClosure := by
    classical
    rcases eq_or_ne K 0 with rfl | hK0
    · -- `K = 0`: the empty index set works, and every clause is vacuous.
      have : IsEmpty ((∅ : Set ℕ) : Type) := Set.isEmpty_coe_sort.mpr rfl
      refine ⟨∅, isEmptyElim, isEmptyElim, ?_,
        ⟨fun i => isEmptyElim i, fun {i j} _ => isEmptyElim i⟩, fun i => isEmptyElim i,
        fun i j _ => isEmptyElim i, ?_, ?_, ?_⟩
      · intro m n hn _; simp at hn
      · intro h; simp at h
      · intro x
        show HasSum _ ((0 : H →L[𝕜] H) x)
        rw [show ((0 : H →L[𝕜] H) x) = 0 from rfl]
        exact hasSum_empty
      · have h1 : Set.range (isEmptyElim : ((∅ : Set ℕ) : Type) → H) = ∅ := Set.range_eq_empty _
        rw [h1, Submodule.span_empty]
        congr 1
        simp
    -- `K ≠ 0` forces `H` to be nontrivial, which is what the step below needs.
    obtain ⟨z₀, hz₀⟩ : ∃ z : H, z ≠ 0 := by
      by_contra hcon
      have hall : ∀ z : H, z = 0 := fun z => not_not.mp fun h => hcon ⟨z, h⟩
      exact hK0 (by ext z; rw [hall z]; simp)
    have : Nontrivial H := ⟨⟨z₀, 0, hz₀⟩⟩
    -- Step 1: a unit eigenvector at each stage of the recursion.
    have hstep : ∀ T : H →L[𝕜] H, IsCompactOperator T → IsSelfAdjoint T →
        ∃ p : ℝ × H, ‖p.2‖ = 1 ∧ T p.2 = ((p.1 : 𝕜)) • p.2 ∧ |p.1| = ‖T‖ :=
      fun _ hTc hTs => exists_unit_eigenvector_norm_eq_norm hTc hTs
    choose! g hg1 hg2 hg3 using hstep
    -- The rank-one operator `x ↦ (a ⟪v, x⟫) • v` subtracted at each step.
    obtain ⟨rk1, hrk1⟩ : ∃ rk1 : ℝ × H → (H →L[𝕜] H),
        ∀ p x, rk1 p x = ((p.1 : 𝕜) * inner 𝕜 p.2 x) • p.2 :=
      ⟨fun p => ((p.1 : 𝕜) • (innerSL 𝕜 p.2)).smulRight p.2,
        fun p x => by simp [RCLike.real_smul_eq_coe_mul]⟩
    have hrk1sa : ∀ p : ℝ × H, IsSelfAdjoint (rk1 p) :=
      fun p => isSelfAdjoint_of_apply_eq_smul_inner (hrk1 p)
    have hrk1c : ∀ p : ℝ × H, IsCompactOperator (rk1 p) :=
      fun p => isCompactOperator_of_apply_eq_smul_inner (hrk1 p)
    -- Step 2: the recursion.  `A n` is `K` with the first `n` rank-one pieces removed.
    obtain ⟨A, hA0, hAsucc⟩ : ∃ A : ℕ → (H →L[𝕜] H),
        A 0 = K ∧ ∀ n, A (n + 1) = A n - rk1 (g (A n)) :=
      ⟨fun n => Nat.rec K (fun _ T => T - rk1 (g T)) n, rfl, fun _ => rfl⟩
    obtain ⟨lam, u, hlamdef, hudef⟩ : ∃ (lam : ℕ → ℝ) (u : ℕ → H),
        (∀ n, lam n = (g (A n)).1) ∧ ∀ n, u n = (g (A n)).2 :=
      ⟨_, _, fun _ => rfl, fun _ => rfl⟩
    have hrk1n : ∀ (n : ℕ) (x : H),
        rk1 (g (A n)) x = ((lam n : 𝕜) * inner 𝕜 (u n) x) • u n := by
      intro n x
      rw [hrk1, hlamdef, hudef]
    -- The invariant carried along the recursion.
    have hind : ∀ n : ℕ, IsCompactOperator (A n) ∧ IsSelfAdjoint (A n) ∧
        ∀ k, k < n → A n (u k) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨hA0 ▸ hc, hA0 ▸ hsa, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ n ih =>
        obtain ⟨hAcn, hAsn, hAkn⟩ := ih
        have hn1 : ‖u n‖ = 1 := by rw [hudef]; exact hg1 _ hAcn hAsn
        have hn2 : A n (u n) = ((lam n : 𝕜)) • u n := by
          rw [hudef, hlamdef]; exact hg2 _ hAcn hAsn
        have hsymn := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAsn
        have horthn : ∀ k, k < n → ((lam n : 𝕜)) * inner 𝕜 (u k) (u n) = 0 := by
          intro k hk
          have h1 : (inner 𝕜 (A n (u k)) (u n) : 𝕜) = inner 𝕜 (u k) (A n (u n)) := hsymn _ _
          rw [hAkn k hk, hn2, inner_zero_left, inner_smul_right] at h1
          exact h1.symm
        refine ⟨?_, ?_, ?_⟩
        · rw [hAsucc n]
          simpa using hAcn.sub (hrk1c (g (A n)))
        · rw [hAsucc n]
          exact hAsn.sub (hrk1sa _)
        · intro k hk
          rw [hAsucc n, sub_apply, hrk1n n]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · have h0 : ((lam n : 𝕜)) * inner 𝕜 (u n) (u k) = 0 := by
              have h2 := congrArg (starRingEnd 𝕜) (horthn k hk')
              simpa [map_mul, RCLike.conj_ofReal, inner_conj_symm] using h2
            rw [hAkn k hk', h0, zero_smul, sub_zero]
          · rw [hn2, inner_self_eq_norm_sq_to_K, hn1]
            simp
    have hAc : ∀ n, IsCompactOperator (A n) := fun n => (hind n).1
    have hAs : ∀ n, IsSelfAdjoint (A n) := fun n => (hind n).2.1
    have hun : ∀ n, ‖u n‖ = 1 := fun n => by rw [hudef]; exact hg1 _ (hAc n) (hAs n)
    have hAu : ∀ n, A n (u n) = ((lam n : 𝕜)) • u n := fun n => by
      rw [hudef, hlamdef]; exact hg2 _ (hAc n) (hAs n)
    have hlamnorm : ∀ n, |lam n| = ‖A n‖ := fun n => by
      rw [hlamdef]; exact hg3 _ (hAc n) (hAs n)
    -- Step 3: orthogonality.
    have horth : ∀ m n : ℕ, m < n → lam n ≠ 0 → (inner 𝕜 (u m) (u n) : 𝕜) = 0 := by
      intro m n hmn hne
      have hsymn := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hAs n)
      have h1 : (inner 𝕜 (A n (u m)) (u n) : 𝕜) = inner 𝕜 (u m) (A n (u n)) := hsymn _ _
      rw [(hind n).2.2 m hmn, hAu n, inner_zero_left, inner_smul_right] at h1
      have hne' : ((lam n : 𝕜)) ≠ 0 := by simpa using hne
      exact (mul_eq_zero.mp h1.symm).resolve_left hne'
    have hAapply : ∀ (n : ℕ) (x : H), A n x = K x - ∑ k ∈ Finset.range n,
        ((lam k : 𝕜) * inner 𝕜 (u k) x) • u k := by
      intro n
      induction n with
      | zero => intro x; rw [hA0]; simp
      | succ n ih =>
        intro x
        rw [hAsucc n, sub_apply, ih x, hrk1n n x, Finset.sum_range_succ]
        abel
    have hKu : ∀ n, lam n ≠ 0 → K (u n) = ((lam n : 𝕜)) • u n := by
      intro n hn
      have h := hAapply n (u n)
      rw [hAu n] at h
      have hz : ∑ k ∈ Finset.range n, ((lam k : 𝕜) * inner 𝕜 (u k) (u n)) • u k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [horth k n (Finset.mem_range.mp hk) hn, mul_zero, zero_smul]
      rw [hz, sub_zero] at h
      exact h.symm
    -- Step 4: `‖A n‖` is non-increasing, which is the ordering of the eigenvalues.
    have hAanti : Antitone fun n => ‖A n‖ := by
      refine antitone_nat_of_succ_le fun n => ?_
      rw [hAsucc n]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      have hval : (A n - rk1 (g (A n))) x = A n (x - (inner 𝕜 (u n) x : 𝕜) • u n) := by
        rw [sub_apply, hrk1n n, map_sub, map_smul, hAu n, smul_smul,
          mul_comm (inner 𝕜 (u n) x : 𝕜) ((lam n : ℝ) : 𝕜)]
      -- `x - ⟪uₙ, x⟫ uₙ` is the orthogonal projection of `x` onto `(𝕜 ∙ uₙ)ᗮ`.
      have hnormle : ‖x - (inner 𝕜 (u n) x : 𝕜) • u n‖ ≤ ‖x‖ := by
        have hsub : x - (inner 𝕜 (u n) x : 𝕜) • u n = ((𝕜 ∙ u n)ᗮ).starProjection x := by
          rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, hun n]
          simp
        rw [hsub]
        exact Submodule.norm_starProjection_apply_le _ x
      rw [hval]
      calc ‖A n (x - (inner 𝕜 (u n) x : 𝕜) • u n)‖
          ≤ ‖A n‖ * ‖x - (inner 𝕜 (u n) x : 𝕜) • u n‖ := (A n).le_opNorm _
        _ ≤ ‖A n‖ * ‖x‖ := mul_le_mul_of_nonneg_left hnormle (norm_nonneg _)
    -- Step 5: the null sequence.  `‖A n‖` decreases to `0`, by compactness.
    have hbdd : BddBelow (Set.range fun n => ‖A n‖) := ⟨0, by
      rintro r ⟨n, rfl⟩; exact norm_nonneg _⟩
    have hAtend : Filter.Tendsto (fun n => ‖A n‖) Filter.atTop (nhds (⨅ n, ‖A n‖)) :=
      tendsto_atTop_ciInf hAanti hbdd
    have hinf : (⨅ n, ‖A n‖) = 0 := by
      by_contra hne0
      have hge : ∀ n, (⨅ m, ‖A m‖) ≤ ‖A n‖ := fun n => ciInf_le hbdd n
      have hc0 : (0 : ℝ) ≤ ⨅ m, ‖A m‖ := le_ciInf fun n => norm_nonneg _
      set c := ⨅ m, ‖A m‖ with hcdef
      have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne0)
      have hlamne : ∀ n, lam n ≠ 0 := by
        intro n h0
        have h1 := hge n
        rw [← hlamnorm n, h0, abs_zero] at h1
        linarith
      obtain ⟨φ, y, hφ, hy⟩ :=
        (isCompactOperator_iff_tendsto_subseq K).mp hc u 1 (fun n => le_of_eq (hun n))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (c / 2) (by positivity)
      have h1 := hN N le_rfl
      have h2 := hN (N + 1) (Nat.le_succ N)
      rw [dist_eq_norm] at h1 h2
      have hlt : ‖K (u (φ N)) - K (u (φ (N + 1)))‖ < c := by
        have h3 := norm_sub_le_norm_sub_add_norm_sub (K (u (φ N))) y (K (u (φ (N + 1))))
        have h2' : ‖y - K (u (φ (N + 1)))‖ < c / 2 := by
          rw [← norm_neg]; simpa using h2
        linarith
      have hidx : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
      have hsq : ‖K (u (φ N)) - K (u (φ (N + 1)))‖ ^ 2
          = lam (φ N) ^ 2 + lam (φ (N + 1)) ^ 2 := by
        rw [hKu _ (hlamne _), hKu _ (hlamne _), norm_sub_sq (𝕜 := 𝕜),
          inner_smul_left, inner_smul_right,
          horth (φ N) (φ (N + 1)) hidx (hlamne _), norm_smul, norm_smul,
          RCLike.norm_ofReal, RCLike.norm_ofReal, hun (φ N), hun (φ (N + 1))]
        simp [sq_abs]
      have e1 : c ≤ |lam (φ N)| := by rw [hlamnorm]; exact hge _
      have e2 : c ≤ |lam (φ (N + 1))| := by rw [hlamnorm]; exact hge _
      nlinarith [norm_nonneg (K (u (φ N)) - K (u (φ (N + 1)))), sq_abs (lam (φ N)),
        sq_abs (lam (φ (N + 1))), abs_nonneg (lam (φ N)), abs_nonneg (lam (φ (N + 1)))]
    have hAtend0 : Filter.Tendsto (fun n => ‖A n‖) Filter.atTop (nhds 0) := by
      rw [← hinf]; exact hAtend
    have hlamtend : Filter.Tendsto lam Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) hAtend0
      simp [Real.norm_eq_abs, hlamnorm n]
    -- Step 6: the index set, an initial segment of `ℕ`.
    have hseg : ∀ m n : ℕ, lam n ≠ 0 → m ≤ n → lam m ≠ 0 := by
      intro m n hn hmn h0
      have h1 : ‖A n‖ ≤ ‖A m‖ := hAanti hmn
      rw [← hlamnorm m, ← hlamnorm n, h0, abs_zero] at h1
      exact hn (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    have horthI : Orthonormal 𝕜 (fun i : ({n : ℕ | lam n ≠ 0} : Set ℕ) => u ↑i) := by
      refine ⟨fun i => hun _, fun {i j} hij => ?_⟩
      rcases lt_or_gt_of_ne (fun h : (i : ℕ) = (j : ℕ) => hij (Subtype.ext h)) with h | h
      · exact horth _ _ h j.2
      · rw [← inner_conj_symm (u ↑i) (u ↑j), horth _ _ h i.2, map_zero]
    have htendsum : ∀ x : H, Filter.Tendsto
        (fun n => ∑ k ∈ Finset.range n, ((lam k : 𝕜) * inner 𝕜 (u k) x) • u k)
        Filter.atTop (nhds (K x)) := by
      intro x
      have hgx : Filter.Tendsto (fun n => ‖A n‖ * ‖x‖) Filter.atTop (nhds 0) := by
        simpa using hAtend0.mul_const ‖x‖
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hgx
      have he : (∑ k ∈ Finset.range n, ((lam k : 𝕜) * inner 𝕜 (u k) x) • u k) - K x
          = -(A n x) := by rw [hAapply n x]; abel
      rw [he, norm_neg]
      exact (A n).le_opNorm x
    refine ⟨{n : ℕ | lam n ≠ 0}, fun i => lam ↑i, fun i => u ↑i, ?_, horthI, fun i => i.2,
      ?_, ?_, ?_, ?_⟩
    · intro m n hn hmn
      exact hseg m n hn hmn
    · intro i j hij
      simp only
      rw [hlamnorm, hlamnorm]
      exact hAanti hij
    · intro hinfI
      have huniv : ∀ n : ℕ, lam n ≠ 0 := by
        intro n
        by_contra h0
        have hsub : ({m : ℕ | lam m ≠ 0} : Set ℕ) ⊆ Set.Iio n := by
          intro m hm
          by_contra hmn
          exact (hseg n m hm (not_lt.mp hmn)) h0
        exact hinfI (Set.Finite.subset (Set.finite_Iio n) hsub)
      have : Nonempty ({n : ℕ | lam n ≠ 0} : Set ℕ) := ⟨⟨0, huniv 0⟩⟩
      have hval : Filter.Tendsto (fun i : ({n : ℕ | lam n ≠ 0} : Set ℕ) => (i : ℕ))
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨⟨b, huniv b⟩, fun j hj => hj⟩
      exact hlamtend.comp hval
    · intro x
      obtain ⟨f, hfdef⟩ : ∃ f : ℕ → H, ∀ n, f n = ((lam n : 𝕜) * inner 𝕜 (u n) x) • u n :=
        ⟨_, fun _ => rfl⟩
      have hsupp : Function.support f ⊆ {n : ℕ | lam n ≠ 0} := by
        intro n hn
        change lam n ≠ 0
        intro h0
        exact hn (by rw [hfdef, h0]; simp)
      have hbess := horthI.inner_products_summable (x := x)
      have hsq : Summable fun i : ({n : ℕ | lam n ≠ 0} : Set ℕ) =>
          ‖((lam ↑i : 𝕜) * inner 𝕜 (u ↑i) x)‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
          (hbess.mul_left (‖K‖ ^ 2))
        rw [norm_mul, mul_pow]
        have hle : ‖((lam ↑i : ℝ) : 𝕜)‖ ≤ ‖K‖ := by
          rw [RCLike.norm_ofReal, hlamnorm]
          have h3 : ‖A (i : ℕ)‖ ≤ ‖A 0‖ := hAanti (Nat.zero_le (i : ℕ))
          rwa [hA0] at h3
        have h2 : ‖((lam ↑i : ℝ) : 𝕜)‖ ^ 2 ≤ ‖K‖ ^ 2 := by
          nlinarith [norm_nonneg (((lam (i : ℕ) : ℝ)) : 𝕜), norm_nonneg K]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have hsummI : Summable fun i : ({n : ℕ | lam n ≠ 0} : Set ℕ) => f ↑i := by
        simp only [hfdef]
        exact (horthI.summable_iff_norm_sq_summable _).mpr hsq
      obtain ⟨S, hS⟩ := hsummI
      have hSN : HasSum f S := (hasSum_subtype_iff_of_support_subset hsupp).mp hS
      have hfinal : HasSum f (K x) := by
        refine (Summable.hasSum_iff_tendsto_nat ⟨S, hSN⟩).mpr ?_
        simpa only [hfdef] using htendsum x
      have hres := (hasSum_subtype_iff_of_support_subset hsupp).mpr hfinal
      simpa only [hfdef, Function.comp_def] using hres
    · apply le_antisymm
      · refine Submodule.topologicalClosure_mono ?_
        rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        have hi : lam (i : ℕ) ≠ 0 := i.2
        have hi' : ((lam (i : ℕ) : ℝ) : 𝕜) ≠ 0 := by simpa using hi
        refine ⟨((lam ↑i : 𝕜))⁻¹ • u ↑i, ?_⟩
        change K (((lam ↑i : 𝕜))⁻¹ • u ↑i) = u ↑i
        rw [map_smul, hKu _ hi, smul_smul, inv_mul_cancel₀ hi', one_smul]
      · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
        rintro y ⟨x, rfl⟩
        change (K x) ∈ _
        refine IsClosed.mem_of_tendsto (Submodule.isClosed_topologicalClosure _)
          (htendsum x) ?_
        filter_upwards with n
        refine Submodule.sum_mem _ fun k _ => ?_
        by_cases h0 : lam k = 0
        · simp [h0]
        · exact Submodule.smul_mem _ _
            (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨k, h0⟩, rfl⟩))
  obtain ⟨I, lam, u, hinit, hon, hne, hanti, htend, hsum, hspan⟩ := aux
  exact ⟨I, lam, u, hinit, hon, hne, hanti, htend, hsum, hspan,
    fun μ hμ => finite_and_finrank_eigenspace_eq_card hon htend hsum hμ⟩

end _thm_spectral_diagonal
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_lem_svd_companion/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _lem_svd_companion

section

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The expansion `K x = ∑ₙ σₙ ⟨vₙ, x⟩ uₙ` for every `x ∈ X`. It is stated for a singular system
without the ordering conditions, over an arbitrary index type, and the series as an unconditional
sum. -/
public theorem IsSingularSystem.hasSum {K : E →L[𝕜] F} {ι : Type*} {σ : ι → ℝ} {v : ι → E}
    {u : ι → F} (hs : IsSingularSystem K σ v u) (x : E) :
    HasSum (fun i => ((σ i : 𝕜) * inner 𝕜 (v i) x) • u i) (K x) := by
  classical
  set U : Submodule 𝕜 E := (LinearMap.ker K.toLinearMap)ᗮ with hUdef
  have : CompleteSpace U :=
    (Submodule.isClosed_orthogonal (LinearMap.ker K.toLinearMap)).completeSpace_coe
  have hUperp : Uᗮ = LinearMap.ker K.toLinearMap := by
    rw [hUdef, Submodule.orthogonal_orthogonal]
  -- The `v i` lie in `U = (ker K)ᗮ`, by `span_left`.
  have hvU : ∀ i, v i ∈ U := fun i => by
    rw [hUdef, ← hs.span_left]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  set w : ι → U := fun i => ⟨v i, hvU i⟩ with hwdef
  -- `w` is an orthonormal basis of `U`: orthonormality is inherited from the ambient
  -- space, and totality is `span_left` again.
  have hwon : Orthonormal 𝕜 w := by
    rw [orthonormal_iff_ite]
    have hv := hs.orthonormal_left
    rw [orthonormal_iff_ite] at hv
    intro i j
    simpa [hwdef] using hv i j
  have hwsp : (Submodule.span 𝕜 (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz0 : ∀ i, inner 𝕜 (v i) (z : E) = 0 := by
      intro i
      simpa [hwdef] using hz (w i) (Submodule.subset_span ⟨i, rfl⟩)
    have hzperp : (z : E) ∈ (Submodule.span 𝕜 (Set.range v))ᗮ :=
      (Submodule.isOrtho_span (𝕜 := 𝕜) (s := {(z : E)}) (t := Set.range v)).mpr
        (by rintro u rfl y ⟨i, rfl⟩; exact inner_eq_zero_symm.mp (hz0 i))
        |>.le (Submodule.mem_span_singleton_self _)
    rw [← Submodule.orthogonal_closure, hs.span_left, ← hUdef, hUperp] at hzperp
    have : (z : E) = 0 := by
      have hmem : (z : E) ∈ LinearMap.ker K.toLinearMap ⊓ (LinearMap.ker K.toLinearMap)ᗮ :=
        ⟨hzperp, z.2⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact Submodule.coe_eq_zero.mp this
  have hb : ⇑(HilbertBasis.mkOfOrthogonalEqBot hwon hwsp) = w :=
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  -- Expand the projection, then push `K` through the series.
  have hproj := (HilbertBasis.mkOfOrthogonalEqBot hwon hwsp).hasSum_orthogonalProjectionOnto x
  have hmap := hproj.mapL (K ∘L U.subtypeL)
  -- `K` does not see the kernel component of `x`.
  have hKproj : K ((U.orthogonalProjectionOnto x : U) : E) = K x := by
    have hmem : x - U.starProjection x ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
    rw [hUperp, LinearMap.mem_ker] at hmem
    simp only [ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hmem
    exact hmem.symm
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_smul, hb, hwdef,
    hs.map_left, smul_smul, mul_comm, hKproj] using hmap

end

section

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {K : E →L[𝕜] F}

/-- The eigenrelation `K*K vₙ = σₙ² vₙ` for every index `n`. It is stated for a singular system
without the ordering conditions, over an arbitrary index type. -/
public theorem IsSingularSystem.adjoint_comp_self_apply
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u)
    (i : ι) :
    (K.adjoint ∘L K) (v i) = ((σ i ^ 2 : ℝ) : 𝕜) • v i := by
  rw [ContinuousLinearMap.comp_apply, hs.map_left, map_smul, hs.map_right, smul_smul,
    ← RCLike.ofReal_mul, ← sq]

/-- `{(σₙ, uₙ, vₙ)}` satisfies the conditions of a singular system of `K*` that do not concern the
order of the singular values. -/
public theorem IsSingularSystem.adjoint
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) :
    IsSingularSystem K.adjoint σ u v where
  pos := hs.pos
  orthonormal_left := hs.orthonormal_right
  orthonormal_right := hs.orthonormal_left
  span_left := by
    rw [hs.span_right, ContinuousLinearMap.orthogonal_ker,
      ContinuousLinearMap.adjoint_adjoint]
  span_right := by
    rw [hs.span_left, ContinuousLinearMap.orthogonal_ker]
  map_left := hs.map_right
  map_right := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hs.map_left

/-- `{(σₙ², vₙ, vₙ)}` satisfies the conditions of a singular system of `K*K` that do not concern
the order of the singular values. -/
public theorem IsSingularSystem.adjoint_comp_self
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) :
    IsSingularSystem (K.adjoint ∘L K) (fun i => σ i ^ 2) v v where
  pos i := pow_pos (hs.pos i) 2
  orthonormal_left := hs.orthonormal_left
  orthonormal_right := hs.orthonormal_left
  span_left := by
    rw [hs.span_left, ContinuousLinearMap.ker_adjoint_comp_self]
  span_right := by
    rw [hs.span_left, ContinuousLinearMap.topologicalClosure_range_adjoint_comp_self,
      ContinuousLinearMap.orthogonal_ker]
  map_left := hs.adjoint_comp_self_apply
  map_right i := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    exact hs.adjoint_comp_self_apply i

/-- The expansion `K* y = ∑ₙ σₙ ⟨uₙ, y⟩ vₙ` for every `y ∈ Y`. It is stated for a singular system
without the ordering conditions, over an arbitrary index type, and the series as an unconditional
sum. -/
public theorem IsSingularSystem.hasSum_adjoint
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) (y : F) :
    HasSum (fun i => ((σ i : 𝕜) * inner 𝕜 (u i) y) • v i)
      (K.adjoint y) :=
  hs.adjoint.hasSum y

/-- The expansion `K*K x = ∑ₙ σₙ² ⟨vₙ, x⟩ vₙ` for every `x ∈ X`. It is stated for a singular
system without the ordering conditions, over an arbitrary index type, and the series as an
unconditional sum. -/
public theorem IsSingularSystem.hasSum_adjoint_comp_self
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) (x : E) :
    HasSum (fun i => (((σ i ^ 2 : ℝ) : 𝕜) * inner 𝕜 (v i) x) • v i)
      ((K.adjoint ∘L K) x) :=
  hs.adjoint_comp_self.hasSum x

/-- The eigenrelation `KK* uₙ = σₙ² uₙ` for every index `n`. It is stated for a singular system
without the ordering conditions, over an arbitrary index type. -/
public theorem IsSingularSystem.self_comp_adjoint_apply
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) (i : ι) :
    (K ∘L K.adjoint) (u i) = ((σ i ^ 2 : ℝ) : 𝕜) • u i := by
  rw [ContinuousLinearMap.comp_apply, hs.map_right, map_smul, hs.map_left, smul_smul,
    ← RCLike.ofReal_mul, ← sq]

/-- A real `λ ≠ 0` is an eigenvalue of `K*K` if and only if `λ = σₙ²` for some index `n`. It is
stated for a singular system without the ordering conditions, over an arbitrary index type. -/
public
theorem IsSingularSystem.hasEigenvalue_sq_iff_of_ne_zero
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) {lam : ℝ}
    (hlam : lam ≠ 0) :
    Module.End.HasEigenvalue (K.adjoint ∘L K).toLinearMap
        (lam : 𝕜) ↔ ∃ i, σ i ^ 2 = lam := by
  have hlam' : (RCLike.ofReal lam : 𝕜) ≠ 0 := by
    simpa using hlam
  constructor
  · intro hev
    obtain ⟨w, hwmem, hw0⟩ := hev.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hwmem
    simp only [ContinuousLinearMap.coe_coe] at hwmem
    by_contra hcon
    push Not at hcon
    -- Testing the eigenrelation against `v i` and using `K*K v i = σ i ² v i`, every
    -- coefficient `⟪v i, w⟫` vanishes, since `σ i ² ≠ lam`.
    have hzero : ∀ i, inner 𝕜 (v i) w = 0 := by
      intro i
      have h1 : inner 𝕜 (v i) ((ContinuousLinearMap.adjoint K ∘L K) w)
          = (RCLike.ofReal (σ i ^ 2) : 𝕜) * inner 𝕜 (v i) w := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
          hs.adjoint_comp_self_apply i, inner_smul_left, RCLike.conj_ofReal]
      have h2 : inner 𝕜 (v i) ((ContinuousLinearMap.adjoint K ∘L K) w)
          = (RCLike.ofReal lam : 𝕜) * inner 𝕜 (v i) w := by
        rw [hwmem, inner_smul_right]
      have h3 : ((RCLike.ofReal (σ i ^ 2) : 𝕜) - RCLike.ofReal lam) * inner 𝕜 (v i) w = 0 := by
        rw [sub_mul, ← h1, ← h2, sub_self]
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h) (hcon i)
      · exact h
    -- So `w` is orthogonal to every `v i`, hence lies in `ker K`.
    have hwperp : w ∈ (Submodule.span 𝕜 (Set.range v))ᗮ :=
      (Submodule.isOrtho_span (𝕜 := 𝕜) (s := {w}) (t := Set.range v)).mpr
        (by rintro y rfl x ⟨i, rfl⟩; exact inner_eq_zero_symm.mp (hzero i))
        |>.le (Submodule.mem_span_singleton_self _)
    rw [← Submodule.orthogonal_closure, hs.span_left, Submodule.orthogonal_orthogonal] at hwperp
    -- But `lam ≠ 0` puts `w` in the range of `K*`, hence in `(ker K)ᗮ`.
    have hwU : w ∈ (LinearMap.ker K.toLinearMap)ᗮ := by
      have hrange : LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
          ≤ (LinearMap.ker K.toLinearMap)ᗮ := by
        rw [ContinuousLinearMap.orthogonal_ker]
        exact Submodule.le_topologicalClosure _
      have hw : w = (RCLike.ofReal lam : 𝕜)⁻¹ • ContinuousLinearMap.adjoint K (K w) := by
        rw [← ContinuousLinearMap.comp_apply, hwmem, smul_smul, inv_mul_cancel₀ hlam', one_smul]
      rw [hw]
      exact Submodule.smul_mem _ _ (hrange ⟨K w, rfl⟩)
    refine hw0 ?_
    have hmem : w ∈ LinearMap.ker K.toLinearMap ⊓ (LinearMap.ker K.toLinearMap)ᗮ :=
      ⟨hwperp, hwU⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v i) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      exact hs.adjoint_comp_self_apply i
    · intro h
      have hn := hs.orthonormal_left.1 i
      rw [h, norm_zero] at hn
      exact one_ne_zero hn.symm

/-- `{(σₙ², uₙ, uₙ)}` satisfies the conditions of a singular system of `KK*` that do not concern
the order of the singular values. -/
public theorem IsSingularSystem.self_comp_adjoint
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u) :
    IsSingularSystem (K ∘L K.adjoint) (fun i => σ i ^ 2) u u := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hs.adjoint.adjoint_comp_self

/-- `{(σₙ, uₙ, vₙ)}_{n ∈ I}` is a singular system of `K*`. -/
public theorem IsOrderedSingularSystem.adjoint {I : Set ℕ} {σ : I → ℝ} {v : I → E} {u : I → F}
    (hs : IsOrderedSingularSystem K σ v u) :
    IsOrderedSingularSystem K.adjoint σ u v :=
  { hs.toIsSingularSystem.adjoint with
    isLowerSet := hs.isLowerSet
    antitone := hs.antitone
    tendsto_zero := hs.tendsto_zero }

/-- `{(σₙ², vₙ, vₙ)}_{n ∈ I}` is a singular system of `K*K`. -/
public theorem IsOrderedSingularSystem.adjoint_comp_self {I : Set ℕ} {σ : I → ℝ} {v : I → E}
    {u : I → F} (hs : IsOrderedSingularSystem K σ v u) :
    IsOrderedSingularSystem (K.adjoint ∘L K) (fun i => σ i ^ 2) v v :=
  { hs.toIsSingularSystem.adjoint_comp_self with
    isLowerSet := hs.isLowerSet
    antitone := fun _ _ hij => pow_le_pow_left₀ (hs.pos _).le (hs.antitone hij) 2
    tendsto_zero := fun h => by simpa using (hs.tendsto_zero h).pow 2 }

/-- `{(σₙ², uₙ, uₙ)}_{n ∈ I}` is a singular system of `KK*`. -/
public theorem IsOrderedSingularSystem.self_comp_adjoint {I : Set ℕ} {σ : I → ℝ} {v : I → E}
    {u : I → F} (hs : IsOrderedSingularSystem K σ v u) :
    IsOrderedSingularSystem (K ∘L K.adjoint) (fun i => σ i ^ 2) u u :=
  { hs.toIsSingularSystem.self_comp_adjoint with
    isLowerSet := hs.isLowerSet
    antitone := fun _ _ hij => pow_le_pow_left₀ (hs.pos _).le (hs.antitone hij) 2
    tendsto_zero := fun h => by simpa using (hs.tendsto_zero h).pow 2 }

end

end _lem_svd_companion
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_lem_svd_companion/API.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {K : E →L[𝕜] F} {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F}

/-- If `z = ∑ᵢ bᵢ vᵢ`, then `‖K z‖² = ∑ᵢ σᵢ² ‖bᵢ‖²`. -/
public theorem IsSingularSystem.norm_map_sq_eq_tsum_of_hasSum (hs : IsSingularSystem K σ v u)
    {b : ι → 𝕜} {z : E}
    (hz : HasSum (fun i => b i • v i) z) :
    ‖K z‖ ^ 2 = ∑' i, σ i ^ 2 * ‖b i‖ ^ 2 := by
  have hinner : ∀ j, (inner 𝕜 (v j) z : 𝕜) = b j := fun j =>
    hs.orthonormal_left.inner_right_of_hasSum hz j
  have h := hs.hasSum z
  simp only [hinner] at h
  rw [hs.orthonormal_right.norm_sq_eq_tsum_norm_sq h]
  refine tsum_congr fun i => ?_
  rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_thm_svd/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _thm_svd

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every `K ∈ 𝒦(X,Y)` admits a singular system `{(σₙ, vₙ, uₙ)}_{n ∈ I}`, indexed by an initial
segment `I ⊆ ℕ` and ordered, and `K x = ∑ₙ σₙ ⟨vₙ, x⟩ uₙ` for all `x ∈ X`. The series is stated
as an unconditional sum. -/
public theorem IsCompactOperator.exists_isOrderedSingularSystem {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) :
    ∃ (I : Set ℕ) (σ : I → ℝ) (v : I → E) (u : I → F),
      IsOrderedSingularSystem K σ v u ∧
      ∀ x : E,
        HasSum (fun i => ((σ i : 𝕜) * inner 𝕜 (v i) x) • u i) (K x) := by
  classical
  -- `T := K* K` is compact, self-adjoint and positive; diagonalise it.
  have hTsa : IsSelfAdjoint (ContinuousLinearMap.adjoint K ∘L K) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hTc : IsCompactOperator (ContinuousLinearMap.adjoint K ∘L K) :=
    hK.clm_comp (ContinuousLinearMap.adjoint K)
  obtain ⟨I, lam, v, hinit, hvon, hlamne, hanti, htend, hsumT, hspanT, -⟩ :=
    hTsa.exists_ordered_hasSum_smul_inner hTc
  -- The expansion of `T` at `v j` collapses to a single term: the eigenrelation.
  have heig : ∀ j, (ContinuousLinearMap.adjoint K ∘L K) (v j) =
      (RCLike.ofReal (lam j) : 𝕜) • v j := by
    intro j
    have h := hsumT (v j)
    have hfun : (fun i => ((RCLike.ofReal (lam i) : 𝕜) * inner 𝕜 (v i) (v j)) • v i)
        = fun i => if i = j then (RCLike.ofReal (lam j) : 𝕜) • v j else 0 := by
      funext i
      rw [orthonormal_iff_ite.mp hvon i j]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [hfun] at h
    exact h.unique (hasSum_ite_eq j _)
  -- `lam j = ‖K (v j)‖ ^ 2 > 0`, with no reference to the system under construction.
  have hlamsq0 : ∀ j, lam j = ‖K (v j)‖ ^ 2 := by
    intro j
    have hv1 : ‖v j‖ = 1 := hvon.1 j
    have h1 : (inner 𝕜 ((ContinuousLinearMap.adjoint K ∘L K) (v j)) (v j) : 𝕜)
        = inner 𝕜 (K (v j)) (K (v j)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [heig j, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hv1] at h1
    have h2 : (RCLike.ofReal (lam j) : 𝕜) = RCLike.ofReal (‖K (v j)‖ ^ 2) := by
      push_cast
      simpa using h1
    exact_mod_cast h2
  have hlampos : ∀ j, 0 < lam j := by
    intro j
    rcases (hlamsq0 j) ▸ (sq_nonneg ‖K (v j)‖) with h
    exact lt_of_le_of_ne h (Ne.symm (hlamne j))
  -- The singular values and the right family.
  obtain ⟨σ, hσdef⟩ : ∃ σ : I → ℝ, ∀ i, σ i = Real.sqrt (lam i) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : I → F, ∀ i, u i = ((RCLike.ofReal (σ i) : 𝕜))⁻¹ • K (v i) :=
    ⟨_, fun _ => rfl⟩
  have hσpos : ∀ i, 0 < σ i := fun i => by rw [hσdef]; exact Real.sqrt_pos.mpr (hlampos i)
  have hσne : ∀ i, (RCLike.ofReal (σ i) : 𝕜) ≠ 0 := fun i => by
    simpa using (hσpos i).ne'
  have hlamsq : ∀ i, lam i = σ i ^ 2 := fun i => by
    rw [hσdef, Real.sq_sqrt (hlampos i).le]
  -- Condition (4) of a singular system.
  have hmapl : ∀ i, K (v i) = (RCLike.ofReal (σ i) : 𝕜) • u i := by
    intro i
    rw [hudef i, smul_inv_smul₀ (hσne i)]
  have hmapr : ∀ i, ContinuousLinearMap.adjoint K (u i) = (RCLike.ofReal (σ i) : 𝕜) • v i := by
    intro i
    rw [hudef i, map_smul, ← ContinuousLinearMap.comp_apply, heig i, smul_smul]
    congr 1
    rw [hlamsq i]
    push_cast
    field_simp
  have huon : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : (inner 𝕜 (K (v i)) (K (v j)) : 𝕜)
        = (RCLike.ofReal (lam i) : 𝕜) * inner 𝕜 (v i) (v j) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, heig i,
        inner_smul_left, RCLike.conj_ofReal]
    rw [hudef i, hudef j, inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal, h1,
      orthonormal_iff_ite.mp hvon i j]
    rcases eq_or_ne i j with rfl | hij
    · rw [hlamsq i]
      have := hσne i
      push_cast
      field_simp
    · simp [hij]
  -- Condition (2), the closed span of the `v i`.
  have hspanv : (Submodule.span 𝕜 (Set.range v)).topologicalClosure
      = (LinearMap.ker K.toLinearMap)ᗮ := by
    rw [hspanT, ContinuousLinearMap.topologicalClosure_range_adjoint_comp_self,
      ← ContinuousLinearMap.orthogonal_ker]
  -- Condition (3): the closed spans agree.  `⊆` because every `u i` is in the
  -- range of `K`; `⊇` by testing against the orthogonal complement.
  have hspanu : (Submodule.span 𝕜 (Set.range u)).topologicalClosure
      = (LinearMap.range K.toLinearMap).topologicalClosure := by
    have hle : (Submodule.span 𝕜 (Set.range u)).topologicalClosure
        ≤ (LinearMap.range K.toLinearMap).topologicalClosure := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (Submodule.isClosed_topologicalClosure _)
      rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      refine Submodule.le_topologicalClosure _ ?_
      exact ⟨((RCLike.ofReal (σ i) : 𝕜))⁻¹ • v i, by rw [map_smul]; exact (hudef i).symm⟩
    have hperp : (Submodule.span 𝕜 (Set.range u))ᗮ ≤ (LinearMap.range K.toLinearMap)ᗮ := by
      intro y hy
      have hyu : ∀ i, (inner 𝕜 (u i) y : 𝕜) = 0 := fun i =>
        hy (u i) (Submodule.subset_span ⟨i, rfl⟩)
      -- `K* y` is orthogonal to every `v i`, hence lies in `ker K`; but it also lies in
      -- `(ker K)ᗮ`, so it vanishes.
      have hadj : ContinuousLinearMap.adjoint K y = 0 := by
        have hperpv : ContinuousLinearMap.adjoint K y ∈ (Submodule.span 𝕜 (Set.range v))ᗮ :=
          (Submodule.isOrtho_span (𝕜 := 𝕜) (s := {ContinuousLinearMap.adjoint K y})
              (t := Set.range v)).mpr
            (by
              rintro w rfl x ⟨i, rfl⟩
              rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_right, hmapl i,
                inner_smul_left, hyu i, mul_zero, map_zero])
            |>.le (Submodule.mem_span_singleton_self _)
        rw [← Submodule.orthogonal_closure, hspanv, Submodule.orthogonal_orthogonal] at hperpv
        have hmem : ContinuousLinearMap.adjoint K y ∈
            LinearMap.ker K.toLinearMap ⊓ (LinearMap.ker K.toLinearMap)ᗮ := by
          refine ⟨hperpv, ?_⟩
          have hrange : LinearMap.range (ContinuousLinearMap.adjoint K).toLinearMap
              ≤ (LinearMap.ker K.toLinearMap)ᗮ := by
            rw [ContinuousLinearMap.orthogonal_ker]
            exact Submodule.le_topologicalClosure _
          exact hrange ⟨y, rfl⟩
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      rw [Submodule.mem_orthogonal]
      rintro w ⟨x, rfl⟩
      rw [ContinuousLinearMap.coe_coe]
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
    have hge : (LinearMap.range K.toLinearMap).topologicalClosure
        ≤ (Submodule.span 𝕜 (Set.range u)).topologicalClosure := by
      have := Submodule.orthogonal_le hperp
      rwa [Submodule.orthogonal_orthogonal_eq_closure,
        Submodule.orthogonal_orthogonal_eq_closure] at this
    exact le_antisymm hle hge
  have hsys : IsSingularSystem K σ v u :=
    { pos := hσpos
      orthonormal_left := hvon
      orthonormal_right := huon
      span_left := hspanv
      span_right := hspanu
      map_left := hmapl
      map_right := hmapr }
  refine ⟨I, σ, v, u, ⟨hsys, hinit, ?_, ?_⟩, fun x => hsys.hasSum x⟩
  · intro i j hij
    rw [hσdef, hσdef]
    refine Real.sqrt_le_sqrt ?_
    have h : |lam j| ≤ |lam i| := hanti hij
    rwa [abs_of_pos (hlampos i), abs_of_pos (hlampos j)] at h
  · intro hI
    have hfun : σ = fun i => Real.sqrt (lam i) := funext hσdef
    rw [hfun]
    simpa using (htend hI).sqrt

end _thm_svd
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_cor_sigma_null/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _cor_sigma_null

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {K : E →L[𝕜] F}

/-- If `dim ℛ(K) = ∞` then the index set of a singular system of `K` is infinite. This is stated
for a singular system without the ordering conditions and over an arbitrary index type. -/
public theorem IsSingularSystem.infinite_of_not_finiteDimensional_range
    {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F} (hs : IsSingularSystem K σ v u)
    (h : ¬ FiniteDimensional 𝕜 K.toLinearMap.range) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hfd : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range u)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
  have hclosed : (Submodule.span 𝕜 (Set.range u)).topologicalClosure
      = Submodule.span 𝕜 (Set.range u) :=
    (Submodule.span 𝕜
      (Set.range u)).closed_of_finiteDimensional.submodule_topologicalClosure_eq
  have hle : LinearMap.range K.toLinearMap ≤ Submodule.span 𝕜 (Set.range u) := by
    have hsub : LinearMap.range K.toLinearMap
        ≤ (LinearMap.range K.toLinearMap).topologicalClosure :=
      Submodule.le_topologicalClosure _
    rwa [← hs.span_right, hclosed] at hsub
  exact h (Submodule.finiteDimensional_of_le hle)

/-- If `dim ℛ(K) = ∞` then the index set `I` of a singular system of `K` is infinite and `σₙ → 0`.
The singular system is any one of `K`, not only the one the singular value decomposition gives. -/
public
theorem IsOrderedSingularSystem.infinite_and_tendsto_zero_of_not_finiteDimensional_range {I : Set ℕ}
    {σ : I → ℝ} {v : I → E} {u : I → F} (hs : IsOrderedSingularSystem K σ v u)
    (h : ¬ FiniteDimensional 𝕜 K.toLinearMap.range) :
    I.Infinite ∧ Filter.Tendsto σ Filter.atTop (nhds 0) := by
  have hI : I.Infinite :=
    Set.infinite_coe_iff.1 (hs.toIsSingularSystem.infinite_of_not_finiteDimensional_range h)
  exact ⟨hI, hs.tendsto_zero hI⟩

end _cor_sigma_null
end

-- From AutoIp/_part_1_funcanal/_ch_08_svd/_cor_sigma_null/API.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {K : E →L[𝕜] F} {ι : Type*} {σ : ι → ℝ} {v : ι → E} {u : ι → F}

/-- Distinct singular vectors have images at least `σ i` apart. -/
private theorem IsSingularSystem.le_norm_map_sub_map_of_ne (hs : IsSingularSystem K σ v u)
    {i j : ι} (hij : i ≠ j) : σ i ≤ ‖K (v i) - K (v j)‖ := by
  classical
  have hexp : K (v i) - K (v j)
      = (RCLike.ofReal (σ i) : 𝕜) • u i - (RCLike.ofReal (σ j) : 𝕜) • u j := by
    rw [hs.map_left i, hs.map_left j]
  have hinner : (inner 𝕜 (u i) (K (v i) - K (v j)) : 𝕜) = (RCLike.ofReal (σ i) : 𝕜) := by
    rw [hexp, inner_sub_right, inner_smul_right, inner_smul_right]
    have h1 : (inner 𝕜 (u i) (u i) : 𝕜) = 1 := by
      simpa using (orthonormal_iff_ite.mp hs.orthonormal_right i i)
    have h2 : (inner 𝕜 (u i) (u j) : 𝕜) = 0 := by
      simpa [hij] using (orthonormal_iff_ite.mp hs.orthonormal_right i j)
    rw [h1, h2]; ring
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (u i) (K (v i) - K (v j))
  rw [hinner, RCLike.norm_ofReal, abs_of_pos (hs.pos i), hs.orthonormal_right.1 i,
    one_mul] at hcs
  exact hcs

/-- The singular values of a compact operator with infinite-dimensional range get
arbitrarily small. -/
public theorem IsSingularSystem.exists_lt_of_not_finiteDimensional_range
    (hs : IsSingularSystem K σ v u) (hKc : IsCompactOperator K)
    (hinf : ¬ FiniteDimensional 𝕜 K.toLinearMap.range)
    {ε : ℝ} (hε : 0 < ε) : ∃ i, σ i < ε := by
  by_contra hcon
  push Not at hcon
  have hIinf : Infinite ι := hs.infinite_of_not_finiteDimensional_range hinf
  have hcomp : IsCompact (closure (K '' Metric.closedBall (0 : E) 1)) :=
    hKc.isCompact_closure_image_of_bounded Metric.isBounded_closedBall
  obtain ⟨t, ht, htcov⟩ :=
    Metric.totallyBounded_iff.mp hcomp.totallyBounded (ε / 2) (by positivity)
  have hmem : ∀ i : ι, K (v i) ∈ closure (K '' Metric.closedBall (0 : E) 1) := by
    intro i
    refine subset_closure ⟨v i, ?_, rfl⟩
    simp [Metric.mem_closedBall, hs.orthonormal_left.1 i]
  choose f hft hfb using fun i : ι => Set.mem_iUnion₂.mp (htcov (hmem i))
  have hinj : Function.Injective f := by
    intro i j hijf
    by_contra hij
    have h1 : dist (K (v i)) (f i) < ε / 2 := Metric.mem_ball.mp (hfb i)
    have h2 : dist (K (v j)) (f j) < ε / 2 := Metric.mem_ball.mp (hfb j)
    rw [hijf] at h1
    have h3 : ‖K (v i) - K (v j)‖ < ε := by
      have htri := dist_triangle (K (v i)) (f j) (K (v j))
      rw [dist_comm (f j) (K (v j)), dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
      rw [dist_eq_norm] at h1 h2
      linarith
    linarith [hs.le_norm_map_sub_map_of_ne hij, hcon i]
  have hft' : Finite ↥t := ht.to_subtype
  have : Finite ι := Finite.of_injective (fun i => (⟨f i, hft i⟩ : ↥t))
    (fun i j hij => hinj (by simpa using congrArg Subtype.val hij))
  exact (not_finite ι)
end

-- From AutoIp/_part_1_funcanal/_ch_06_compact_operators/_thm_schauder/Helpers.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section

open Metric
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Naturality of the canonical embedding into the bidual: `T'' ∘ J_E = J_F ∘ T`. -/
public theorem precomp_precomp_comp_inclusionInDoubleDual (T : E →L[𝕜] F) :
    ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)
        : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)).comp
      (NormedSpace.inclusionInDoubleDual 𝕜 E))
      = (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T := by
  ext x g
  simp [NormedSpace.dual_def]

end
end

-- From AutoIp/_part_1_funcanal/_ch_06_compact_operators/_thm_schauder/Spec.lean
section
/-
Copyright (c) 2026 Tapio Helin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tapio Helin, Lauri Oksanen
-/

section _thm_schauder

section

open Metric
variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If T ∈ 𝓛(E, F) is compact then so is its dual operator T′ ∈ 𝓛(F′, E′), g ↦ g ∘ T.
This direction does not assume `F` complete. -/
public theorem IsCompactOperator.dualMap {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    IsCompactOperator
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) := by
  refine isCompactOperator_of_totallyBounded_image_closedBall ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hS : IsCompact (closure ((T : E →ₗ[𝕜] F) '' closedBall 0 1)) :=
    hT.isCompact_closure_image_closedBall 1
  set S := closure ((T : E →ₗ[𝕜] F) '' closedBall (0 : E) 1) with hSdef
  obtain ⟨t, ht, htS⟩ := Metric.totallyBounded_iff.1 hS.totallyBounded (ε / 8) (by positivity)
  have : Fintype ↥t := ht.fintype
  have : ProperSpace (↥t → 𝕜) := FiniteDimensional.proper_rclike 𝕜 _
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 ht.isBounded
  set C' : ℝ := max C 0 with hC'
  set Θ : StrongDual 𝕜 F → (↥t → 𝕜) := fun g y => g (y : F) with hΘ
  have hΘmem : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ 1 → Θ g ∈ closedBall (0 : ↥t → 𝕜) C' := by
    intro g hg
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun y => ?_
    calc ‖g (y : F)‖ ≤ 1 * C' := g.le_of_opNorm_le_of_le hg ((hC _ y.2).trans (le_max_left _ _))
      _ = C' := one_mul _
  obtain ⟨N, hN, hNcov⟩ :=
    Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : ↥t → 𝕜) C').totallyBounded
      (ε / 8) (by positivity)
  have main : ∀ g₁ g₂ : StrongDual 𝕜 F, ‖g₁‖ ≤ 1 → ‖g₂‖ ≤ 1 →
      (∀ y ∈ t, ‖g₁ y - g₂ y‖ ≤ ε / 4) →
      ‖ContinuousLinearMap.precomp 𝕜 T g₁ - ContinuousLinearMap.precomp 𝕜 T g₂‖ ≤ ε / 2 := by
    intro g₁ g₂ h1 h2 hcl
    have hsub : ContinuousLinearMap.precomp 𝕜 T g₁ - ContinuousLinearMap.precomp 𝕜 T g₂
        = ContinuousLinearMap.precomp 𝕜 T (g₁ - g₂) := (map_sub _ _ _).symm
    rw [hsub]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro x hx
    have hTx : T x ∈ S := subset_closure ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hyt, hy⟩ : ∃ y ∈ t, T x ∈ ball y (ε / 8) := by
      simpa using htS hTx
    have hdist : ‖T x - y‖ < ε / 8 := by
      rw [mem_ball, dist_eq_norm] at hy; exact hy
    have hval : ContinuousLinearMap.precomp 𝕜 T (g₁ - g₂) x = (g₁ - g₂) (T x) := rfl
    rw [hval]
    have hsplit : (g₁ - g₂) (T x) = (g₁ - g₂) (T x - y) + (g₁ - g₂) y := by
      rw [← map_add]; congr 1; abel
    rw [hsplit]
    have e1 : ‖(g₁ - g₂) (T x - y)‖ ≤ ε / 4 := by
      have : ‖(g₁ - g₂) (T x - y)‖ ≤ ‖g₁ (T x - y)‖ + ‖g₂ (T x - y)‖ := by
        simpa using norm_sub_le (g₁ (T x - y)) (g₂ (T x - y))
      have b1 : ‖g₁ (T x - y)‖ ≤ ε / 8 := by
        simpa using g₁.le_of_opNorm_le_of_le h1 hdist.le
      have b2 : ‖g₂ (T x - y)‖ ≤ ε / 8 := by
        simpa using g₂.le_of_opNorm_le_of_le h2 hdist.le
      linarith
    have e2 : ‖(g₁ - g₂) y‖ ≤ ε / 4 := by
      have : (g₁ - g₂) y = g₁ y - g₂ y := by simp
      rw [this]; exact hcl y hyt
    calc ‖(g₁ - g₂) (T x - y) + (g₁ - g₂) y‖
        ≤ ‖(g₁ - g₂) (T x - y)‖ + ‖(g₁ - g₂) y‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  have key : ∀ v : ↥t → 𝕜, ∃ w : StrongDual 𝕜 E,
      ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ 1 → dist (Θ g) v < ε / 8 →
        dist (ContinuousLinearMap.precomp 𝕜 T g) w < ε := by
    intro v
    by_cases hne : ∃ g₀ : StrongDual 𝕜 F, ‖g₀‖ ≤ 1 ∧ dist (Θ g₀) v < ε / 8
    · obtain ⟨g₀, hg₀, hd₀⟩ := hne
      refine ⟨ContinuousLinearMap.precomp 𝕜 T g₀, fun g hg hgd => ?_⟩
      have hΘd : dist (Θ g) (Θ g₀) < ε / 4 := by
        have := dist_triangle (Θ g) v (Θ g₀)
        rw [dist_comm v (Θ g₀)] at this
        linarith
      have hcl : ∀ y ∈ t, ‖g y - g₀ y‖ ≤ ε / 4 := by
        intro y hy
        have h1 : dist (Θ g ⟨y, hy⟩) (Θ g₀ ⟨y, hy⟩) ≤ dist (Θ g) (Θ g₀) :=
          dist_le_pi_dist _ _ _
        have h2 : dist (Θ g ⟨y, hy⟩) (Θ g₀ ⟨y, hy⟩) = ‖g y - g₀ y‖ := dist_eq_norm _ _
        rw [h2] at h1
        linarith
      have := main g g₀ hg hg₀ hcl
      rw [dist_eq_norm]
      linarith
    · exact ⟨0, fun g hg hgd => absurd ⟨g, hg, hgd⟩ hne⟩
  choose w hw using key
  refine ⟨w '' N, hN.image w, ?_⟩
  rintro a ⟨g, hg, rfl⟩
  have hgb : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.1 hg
  obtain ⟨v, hvN, hv⟩ : ∃ v ∈ N, Θ g ∈ ball v (ε / 8) := by
    simpa using Set.mem_iUnion₂.1 (hNcov (hΘmem g hgb))
  refine Set.mem_iUnion₂.2 ⟨w v, ⟨v, hvN, rfl⟩, ?_⟩
  exact hw v g hgb hv

/-- Let `E` be a normed space, `F` a Banach space and T ∈ 𝓛(E, F). Then the dual operator
T′ ∈ 𝓛(F′, E′), g ↦ g ∘ T, is compact if and only if T is. -/
public theorem IsCompactOperator.dualMap_iff [CompleteSpace F] (T : E →L[𝕜] F) :
    IsCompactOperator
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
      ↔ IsCompactOperator T := by
  refine ⟨fun h => ?_, fun h => h.dualMap⟩
  have h2 : IsCompactOperator (ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)
      : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) :=
    h.dualMap
  set JE : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := NormedSpace.inclusionInDoubleDual 𝕜 E with hJE
  set JF : F →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := NormedSpace.inclusionInDoubleDual 𝕜 F with hJF
  set R : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
    (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)).comp JE with hR
  have hRcomp : IsCompactOperator R := h2.comp_clm JE
  have hcomm : (⇑R) = (⇑JF) ∘ (⇑T) := by
    rw [hR, hJE, hJF, ← ContinuousLinearMap.coe_comp,
      precomp_precomp_comp_inclusionInDoubleDual]
  have htb : TotallyBounded ((R : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) '' closedBall 0 1) :=
    (hRcomp.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have himg : (R : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) '' closedBall (0 : E) 1
      = (⇑JF) '' ((T : E →ₗ[𝕜] F) '' closedBall (0 : E) 1) := by
    rw [Set.image_image]
    exact Set.image_congr' (fun x => congrFun hcomm x)
  rw [himg] at htb
  have hiso : Isometry (⇑JF) :=
    (NormedSpace.inclusionInDoubleDualLi (E := F) 𝕜).isometry
  have htb2 : TotallyBounded ((T : E →ₗ[𝕜] F) '' closedBall (0 : E) 1) :=
    TotallyBounded.subset (Set.subset_preimage_image _ _)
      (totallyBounded_preimage hiso.isUniformInducing htb)
  exact isCompactOperator_of_totallyBounded_image_closedBall htb2

end

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For T ∈ 𝓛(H, K) between Hilbert spaces, the adjoint T* is compact if and only if T
is. -/
public theorem IsCompactOperator.adjoint_iff
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] (T : H →L[𝕜] K) :
    IsCompactOperator T.adjoint ↔ IsCompactOperator T := by
  rw [← IsCompactOperator.dualMap_iff T]
  set A := (InnerProductSpace.toDual 𝕜 H).toLinearIsometry.toContinuousLinearMap with hA
  set A' := (InnerProductSpace.toDual 𝕜 H).symm.toLinearIsometry.toContinuousLinearMap with hA'
  set B := (InnerProductSpace.toDual 𝕜 K).toLinearIsometry.toContinuousLinearMap with hB
  set B' := (InnerProductSpace.toDual 𝕜 K).symm.toLinearIsometry.toContinuousLinearMap with hB'
  have hid : ∀ g : StrongDual 𝕜 K, ContinuousLinearMap.precomp 𝕜 T g
      = InnerProductSpace.toDual 𝕜 H
          (ContinuousLinearMap.adjoint T ((InnerProductSpace.toDual 𝕜 K).symm g)) := by
    intro g
    ext x
    rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro h
    have h1 : IsCompactOperator ((⇑(ContinuousLinearMap.adjoint T)) ∘ (⇑B')) := h.comp_clm B'
    have h2 : IsCompactOperator ((⇑A) ∘ ((⇑(ContinuousLinearMap.adjoint T)) ∘ (⇑B'))) :=
      h1.clm_comp A
    have : (⇑(ContinuousLinearMap.precomp 𝕜 T))
        = (⇑A) ∘ ((⇑(ContinuousLinearMap.adjoint T)) ∘ (⇑B')) := funext hid
    rw [this]
    exact h2
  · intro h
    have h1 : IsCompactOperator ((⇑(ContinuousLinearMap.precomp 𝕜 T)) ∘ (⇑B)) := h.comp_clm B
    have h2 : IsCompactOperator ((⇑A') ∘ ((⇑(ContinuousLinearMap.precomp 𝕜 T)) ∘ (⇑B))) :=
      h1.clm_comp A'
    have : (⇑(ContinuousLinearMap.adjoint T))
        = (⇑A') ∘ ((⇑(ContinuousLinearMap.precomp 𝕜 T)) ∘ (⇑B)) := by
      funext y
      change _ = (InnerProductSpace.toDual 𝕜 H).symm
        (ContinuousLinearMap.precomp 𝕜 T (InnerProductSpace.toDual 𝕜 K y))
      rw [hid, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [this]
    exact h2

end

end _thm_schauder
end
