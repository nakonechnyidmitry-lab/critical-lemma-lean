import HlsLean.BareDefinitions
import HlsLean.Foundations.BareBridge
import HlsLean.Foundations.OperatorCompactness
import HlsLean.Foundations.MainUpgrades
import Lean.Util.CollectAxioms

set_option maxHeartbeats 2500000

/-!
# Simultaneous two-slot Bianchi–Egnell stability

The radial argument below gives a quantitative normal block estimate. For general
pairs we work on the two physical probability spaces of a common optimizer.
The relaxed second variation and compactness of the mixed term force strong
convergence of rescaled perturbations whenever the rescaled deficit vanishes.
Concrete nondegeneracy identifies the limit with a symmetry direction.

Globalization uses simultaneous polarizations. Moving a mirror to infinity
provides a continuous path with deficit bounded by the initial deficit. A local
bound prevents crossing the boundary of an optimizer neighbourhood. Compactness
of the radial class then suffices for a uniform global estimate.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace ZeroAtInfty

namespace HlsLean.TwoSlot

open HlsLean.Global HlsLean.Stability HlsLean.LiebExistence
  HlsLean.Foundations.StabilityFull HlsLean.Unconditional HlsLean.SmoothDependence
  HlsLean.Bare HlsLean.BareBridge

local postfix:max "†" => ContinuousLinearMap.adjoint

/-! ## Section 1: General Hilbert Weak Sequential Compactness & Compact-Operator Continuity -/

section HilbertWeak

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Cantor diagonal extraction for a countable family of bounded real sequences. -/
theorem exists_subseq_tendsto_countable {a : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hB : ∀ m k, |a m k| ≤ B m) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ m, Tendsto (fun k => a m (φ k)) atTop (𝓝 (L m)) := by
  -- Iteratively build nested strictly increasing subsequences `sub m : ℕ → ℕ`
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (l : ℝ), StrictMono τ ∧
        Tendsto (fun k => a m (ψ (τ k))) atTop (𝓝 l) := by
    intro m ψ _
    have hmem : ∀ k, a m (ψ k) ∈ Icc (-B m) (B m) := fun k => abs_le.mp (hB m (ψ k))
    obtain ⟨l, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, l, hτ, hlim⟩
  -- Recursively define the chain of subsequences `(ψ_m, l_m)`
  let stepFn : (m : ℕ) → (ψ : {ψ : ℕ → ℕ // StrictMono ψ}) →
      {p : {ψ' : ℕ → ℕ // StrictMono ψ'} × ℝ //
        (∃ τ : ℕ → ℕ, StrictMono τ ∧ p.1.1 = ψ.1 ∘ τ) ∧
        Tendsto (fun k => a m (p.1.1 k)) atTop (𝓝 p.2)} := fun m ψ => by
    let h := hstep m ψ.1 ψ.2
    refine ⟨(⟨ψ.1 ∘ h.choose, ψ.2.comp h.choose_spec.choose_spec.1⟩, h.choose_spec.choose),
      ⟨h.choose, h.choose_spec.choose_spec.1, rfl⟩, h.choose_spec.choose_spec.2⟩
  let chain : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} × ℝ :=
    Nat.rec (⟨id, strictMono_id⟩, 0) fun m prev => (stepFn m prev.1).1
  have hchain_lim : ∀ m : ℕ,
      Tendsto (fun k => a m ((chain (m + 1)).1.1 k)) atTop (𝓝 (chain (m + 1)).2) :=
    fun m => (stepFn m (chain m).1).2.2
  have hchain_sub : ∀ m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (chain (m + 1)).1.1 = (chain m).1.1 ∘ τ :=
    fun m => (stepFn m (chain m).1).2.1
  have hchain_sub_le : ∀ m k : ℕ, m ≤ k → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (chain k).1.1 = (chain m).1.1 ∘ τ := by
    intro m k hmk
    induction hmk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step j hmj ih =>
      obtain ⟨τ₁, hτ₁, h1⟩ := ih
      obtain ⟨τ₂, hτ₂, h2⟩ := hchain_sub j
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [h2, h1]; rfl⟩
  let φ : ℕ → ℕ := fun k => (chain (k + 1)).1.1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, hcomp⟩ := hchain_sub (k + 1)
    change (chain (k + 1)).1.1 k < (chain (k + 2)).1.1 (k + 1)
    rw [hcomp]
    exact (chain (k + 1)).1.2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  refine ⟨φ, fun m => (chain (m + 1)).2, hφ_mono, fun m => ?_⟩
  -- For `k ≥ m`, `φ k = (chain (k+1)).1.1 k` lies along `(chain (m+1)).1.1` at index `≥ k`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hchain_lim m) ε hε
  refine ⟨max N m, fun k hk => ?_⟩
  have hkm : m + 1 ≤ k + 1 := Nat.succ_le_succ (le_of_max_le_right hk)
  obtain ⟨τ, hτ, hcomp⟩ := hchain_sub_le (m + 1) (k + 1) hkm
  have hval : φ k = (chain (m + 1)).1.1 (τ k) := congrFun hcomp k
  rw [hval]
  exact hN (τ k) ((le_of_max_le_left hk).trans (hτ.id_le k))

/-- **Weak Sequential Compactness in Any Real Hilbert Space:**
Every bounded sequence `u : ℕ → H` (`∀ k, ‖u k‖ ≤ M`) has a weakly convergent subsequence
`u ∘ φ ⇀ W` with `‖W‖ ≤ M`. No `SeparableSpace H` instance is required! -/
theorem hilbert_weak_subseq {u : ℕ → H} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (W : H), StrictMono φ ∧ ‖W‖ ≤ M ∧
      ∀ v : H, Tendsto (fun k => ⟪u (φ k), v⟫) atTop (𝓝 ⟪W, v⟫) := by
  obtain ⟨φ, L, hφ, hlim⟩ := exists_subseq_tendsto_countable (a := fun m k => ⟪u k, u m⟫)
    (B := fun _ => M * M) (fun m k => by
      calc |⟪u k, u m⟫| ≤ ‖u k‖ * ‖u m‖ := abs_real_inner_le_norm _ _
        _ ≤ M * M := mul_le_mul (hu k) (hu m) (norm_nonneg _) hM)
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let V : Submodule ℝ H := S.topologicalClosure
  have hV_closed : IsClosed (V : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace V := hV_closed.completeSpace_coe
  -- Cauchy property of `k ↦ ⟪u (φ k), v⟫` for every `v ∈ S`
  have hcauchy_S : ∀ v ∈ S, CauchySeq (fun k => ⟪u (φ k), v⟫) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      exact (hlim m).cauchySeq
    · simp only [inner_zero_right]
      exact tendsto_const_nhds.cauchySeq
    · intro x y _ _ hx hy
      simp_rw [inner_add_right]
      exact hx.add hy
    · intro c x _ hx
      simp_rw [inner_smul_right]
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hx
      exact (hl.const_mul c).cauchySeq
  -- Extend Cauchy property by density to `V = S.topologicalClosure`
  have hcauchy_V : ∀ v ∈ V, CauchySeq (fun k => ⟪u (φ k), v⟫) := by
    intro v hv
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hM1 : 0 < M + 1 := by linarith
    obtain ⟨w, hwS, hvw⟩ := Metric.mem_closure_iff.mp hv (ε / (3 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_S w hwS) (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 : |⟪u (φ i), v⟫ - ⟪u (φ i), w⟫| < ε / 3 := by
      rw [← inner_sub_right]
      calc |⟪u (φ i), v - w⟫| ≤ ‖u (φ i)‖ * ‖v - w‖ := abs_real_inner_le_norm _ _
        _ ≤ M * dist v w := by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ ≤ (M + 1) * dist v w := by nlinarith [dist_nonneg (x := v) (y := w)]
        _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hvw hM1
        _ = ε / 3 := by field_simp [hM1.ne']
    have h2 : |⟪u (φ j), v⟫ - ⟪u (φ j), w⟫| < ε / 3 := by
      rw [← inner_sub_right]
      calc |⟪u (φ j), v - w⟫| ≤ ‖u (φ j)‖ * ‖v - w‖ := abs_real_inner_le_norm _ _
        _ ≤ M * dist v w := by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ ≤ (M + 1) * dist v w := by nlinarith [dist_nonneg (x := v) (y := w)]
        _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hvw hM1
        _ = ε / 3 := by field_simp [hM1.ne']
    have h3 : |⟪u (φ i), w⟫ - ⟪u (φ j), w⟫| < ε / 3 := by
      simpa only [Real.dist_eq] using hN i hi j hj
    rw [Real.dist_eq]
    have htri : |⟪u (φ i), v⟫ - ⟪u (φ j), v⟫| ≤
        |⟪u (φ i), v⟫ - ⟪u (φ i), w⟫| + |⟪u (φ i), w⟫ - ⟪u (φ j), w⟫| +
          |⟪u (φ j), v⟫ - ⟪u (φ j), w⟫| := by
      have : ⟪u (φ i), v⟫ - ⟪u (φ j), v⟫ =
          (⟪u (φ i), v⟫ - ⟪u (φ i), w⟫) + (⟪u (φ i), w⟫ - ⟪u (φ j), w⟫) -
            (⟪u (φ j), v⟫ - ⟪u (φ j), w⟫) := by ring
      rw [this]
      calc |(⟪u (φ i), v⟫ - ⟪u (φ i), w⟫) + (⟪u (φ i), w⟫ - ⟪u (φ j), w⟫) -
              (⟪u (φ j), v⟫ - ⟪u (φ j), w⟫)|
          ≤ |(⟪u (φ i), v⟫ - ⟪u (φ i), w⟫) + (⟪u (φ i), w⟫ - ⟪u (φ j), w⟫)| +
              |⟪u (φ j), v⟫ - ⟪u (φ j), w⟫| := abs_sub _ _
        _ ≤ |⟪u (φ i), v⟫ - ⟪u (φ i), w⟫| + |⟪u (φ i), w⟫ - ⟪u (φ j), w⟫| +
              |⟪u (φ j), v⟫ - ⟪u (φ j), w⟫| := add_le_add (abs_add_le _ _) le_rfl
    linarith
  -- Extend to all of `H = V ⊕ Vᗮ`
  have hexists : ∀ v : H, ∃ l : ℝ, Tendsto (fun k => ⟪u (φ k), v⟫) atTop (𝓝 l) := by
    intro v
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := V) v
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy_V v₁ hv₁)
    refine ⟨l, hl.congr fun k => ?_⟩
    have huV : u (φ k) ∈ V := S.le_topologicalClosure (Submodule.subset_span (mem_range_self _))
    have horth : ⟪u (φ k), v₂⟫ = 0 := hv₂ (u (φ k)) huV
    rw [inner_add_right, horth, add_zero]
  choose F hF using hexists
  have hF_add : ∀ x y : H, F (x + y) = F x + F y := fun x y =>
    tendsto_nhds_unique (hF (x + y)) ((hF x).add (hF y) |>.congr fun k => (inner_add_right _ _ _).symm)
  have hF_smul : ∀ (c : ℝ) (x : H), F (c • x) = c * F x := fun c x =>
    tendsto_nhds_unique (hF (c • x))
      (((hF x).const_mul c).congr fun k => (inner_smul_right _ _ _).symm)
  have hF_bd : ∀ x : H, ‖F x‖ ≤ M * ‖x‖ := fun x =>
    le_of_tendsto (hF x).norm (Eventually.of_forall fun k => by
      simpa only [Real.norm_eq_abs] using (abs_real_inner_le_norm (u (φ k)) x).trans
        (mul_le_mul_of_nonneg_right (hu (φ k)) (norm_nonneg x)))
  let Llin : H →L[ℝ] ℝ := LinearMap.mkContinuous ⟨⟨F, hF_add⟩, hF_smul⟩ M hF_bd
  let W : H := (InnerProductSpace.toDual ℝ H).symm Llin
  have hW_inner : ∀ v : H, ⟪W, v⟫ = F v := fun v => by
    change (InnerProductSpace.toDual ℝ H) W v = F v
    simp only [W, LinearIsometryEquiv.apply_symm_apply, Llin, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hW_norm : ‖W‖ ≤ M := by
    have h1 : ‖W‖ = ‖Llin‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map Llin
    rw [h1]
    exact LinearMap.mkContinuous_norm_le _ hM _
  exact ⟨φ, W, hφ, hW_norm, fun v => (hW_inner v).symm ▸ hF v⟩

/-- A compact operator between real Hilbert spaces maps weakly convergent sequences to strongly
convergent sequences. -/
theorem compact_op_weak_to_strong (C : H₂ →L[ℝ] H₁) (hC : IsCompactOperator C)
    {v : ℕ → H₂} {V : H₂} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ k, ‖v k‖ ≤ M)
    (hweak : ∀ w : H₂, Tendsto (fun k => ⟪v k, w⟫) atTop (𝓝 ⟪V, w⟫)) :
    Tendsto (fun k => C (v k)) atTop (𝓝 (C V)) := by
  -- Use `isCompactOperator_iff_isCompact_closure_image_closedBall`
  have hcomp_big : IsCompact (closure (C '' Metric.closedBall (0 : H₂) (M + 1))) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall C.toLinearMap
      (show (0 : ℝ) < M + 1 by linarith)).mp hC
  have hsub_cb : C '' Metric.closedBall (0 : H₂) M ⊆ C '' Metric.closedBall (0 : H₂) (M + 1) :=
    Set.image_mono (Metric.closedBall_subset_closedBall (show M ≤ M + 1 by linarith))
  have hcomp : IsCompact (closure (C '' Metric.closedBall (0 : H₂) M)) :=
    hcomp_big.of_isClosed_subset isClosed_closure (closure_mono hsub_cb)
  have hmem : ∀ k, C (v k) ∈ closure (C '' Metric.closedBall (0 : H₂) M) := fun k =>
    subset_closure ⟨v k, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv k, rfl⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  choose idx hidx hdist using fun k => hfar k
  -- Build a strictly increasing bad subsequence
  let ψ : ℕ → ℕ := Nat.rec (idx 0) fun _ prev => idx (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (hidx (ψ k + 1))
  have hψ_far : ∀ k, ε ≤ dist (C (v (ψ k))) (C V) := fun k => by
    cases k with
    | zero => exact hdist 0
    | succ m => exact hdist (ψ m + 1)
  obtain ⟨y, _, τ, hτ, hy⟩ := hcomp.tendsto_subseq (fun k => hmem (ψ k))
  have hy_eq : y = C V := by
    apply ext_inner_right ℝ
    intro w
    have h1 : Tendsto (fun k => ⟪C (v (ψ (τ k))), w⟫) atTop (𝓝 ⟪y, w⟫) :=
      hy.inner tendsto_const_nhds
    have h2 : Tendsto (fun k => ⟪C (v (ψ (τ k))), w⟫) atTop (𝓝 ⟪C V, w⟫) := by
      have hsub := (hweak ((C†) w)).comp (hψ_mono.comp hτ).tendsto_atTop
      simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_right] using hsub
    have h3 : ⟪y, w⟫ = ⟪C V, w⟫ := tendsto_nhds_unique h1 h2
    exact h3
  rw [hy_eq] at hy
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hy ε hε)
  exact (hψ_far (τ k)).not_gt (hk k le_rfl)

/-- Bilinear continuity of a compact operator on weakly convergent bounded sequences. -/
theorem compact_op_inner_tendsto (C : H₂ →L[ℝ] H₁) (hC : IsCompactOperator C)
    {u : ℕ → H₁} {U : H₁} {v : ℕ → H₂} {V : H₂} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M)
    (hwu : ∀ w : H₁, Tendsto (fun k => ⟪u k, w⟫) atTop (𝓝 ⟪U, w⟫))
    (hwv : ∀ w : H₂, Tendsto (fun k => ⟪v k, w⟫) atTop (𝓝 ⟪V, w⟫)) :
    Tendsto (fun k => ⟪u k, C (v k)⟫) atTop (𝓝 ⟪U, C V⟫) := by
  have hstrong := compact_op_weak_to_strong C hC hM hv hwv
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hstrong (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hwu (C V)) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 : |⟪u k, C (v k)⟫ - ⟪u k, C V⟫| < ε / 2 := by
    rw [← inner_sub_right]
    have hdist := hN₁ k (le_of_max_le_left hk)
    rw [dist_eq_norm] at hdist
    calc |⟪u k, C (v k) - C V⟫| ≤ ‖u k‖ * ‖C (v k) - C V‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖C (v k) - C V‖ := mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
      _ ≤ (M + 1) * ‖C (v k) - C V‖ := by nlinarith [norm_nonneg (C (v k) - C V)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < M + 1 by linarith).ne']
  have h2 : |⟪u k, C V⟫ - ⟪U, C V⟫| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₂ k (le_of_max_le_right hk)
  have htri : |⟪u k, C (v k)⟫ - ⟪U, C V⟫| ≤
      |⟪u k, C (v k)⟫ - ⟪u k, C V⟫| + |⟪u k, C V⟫ - ⟪U, C V⟫| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (⟪u k, C (v k)⟫ - ⟪u k, C V⟫)
      (⟪u k, C V⟫ - ⟪U, C V⟫)
  linarith

/-- A sequence bounded in `L²(μ)` whose `L¹(μ)` norm tends to `0` converges weakly to `0` in `L²(μ)`. -/
theorem weak_null_of_L1_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {u : ℕ → Lp ℝ 2 μ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ k, ‖u k‖ ≤ M)
    (hL1 : Tendsto (fun k => ∫ x, |u k x| ∂μ) atTop (𝓝 0)) :
    ∀ w : Lp ℝ 2 μ, Tendsto (fun k => ⟪u k, w⟫) atTop (𝓝 0) := by
  intro w
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Truncate `w` at level `R` so `‖w - w_R‖₂ < ε / (2 (M + 1))`
  let trunc : ℕ → α → ℝ := fun R x => max (-(R : ℝ)) (min (R : ℝ) (w x))
  have htrunc_meas : ∀ R, AEStronglyMeasurable (trunc R) μ := fun R =>
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (Lp.aestronglyMeasurable w))
  have htrunc_le : ∀ R x, |trunc R x| ≤ |w x| := fun R x => by
    dsimp only [trunc]
    rw [abs_le]
    rcases le_total 0 (w x) with hw | hw
    · rw [abs_of_nonneg hw]
      constructor
      · exact le_max_of_le_right (le_min (by linarith) (by linarith))
      · exact max_le (by linarith) (min_le_right _ _)
    · rw [abs_of_nonpos hw]
      exact ⟨le_max_of_le_right (le_min (by linarith [Nat.cast_nonneg (α := ℝ) R]) (by linarith)),
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) ((min_le_right _ _).trans (by linarith))⟩
  have htrunc_bd : ∀ R x, |trunc R x| ≤ (R : ℝ) := fun R x => by
    dsimp only [trunc]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  have hdiff_sq_lim : Tendsto (fun R : ℕ => ∫ x, (w x - trunc R x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom : Integrable (fun x => (2 * |w x|) ^ 2) μ := by
      have hsq : Integrable (fun x => (w x) ^ 2) μ := (Lp.memLp w).integrable_sq
      refine (hsq.const_mul 4).congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [mul_pow, sq_abs]; ring
    have hpt : ∀ x, Tendsto (fun R : ℕ => (w x - trunc R x) ^ 2) atTop (𝓝 0) := fun x => by
      obtain ⟨N, hN⟩ := exists_nat_gt |w x|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR => ?_⟩)
      have hle : |w x| ≤ (R : ℝ) := hN.le.trans (Nat.cast_le.mpr hR)
      obtain ⟨h1, h2⟩ := abs_le.mp hle
      have htr : trunc R x = w x := by
        dsimp only [trunc]; rw [min_eq_right h2, max_eq_right h1]
      dsimp only
      rw [htr, sub_self, zero_pow two_ne_zero]
    have h0 := tendsto_integral_of_dominated_convergence (F := fun R x => (w x - trunc R x) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun x => (2 * |w x|) ^ 2)
      (fun R => ((Lp.aestronglyMeasurable w).sub (htrunc_meas R)).pow 2) hdom
      (fun R => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : |w x - trunc R x| ≤ 2 * |w x| := by
          calc |w x - trunc R x| ≤ |w x| + |trunc R x| := abs_sub _ _
            _ ≤ |w x| + |w x| := add_le_add le_rfl (htrunc_le R x)
            _ = 2 * |w x| := by ring
        rw [← sq_abs (w x - trunc R x)]
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2)
      (ae_of_all _ hpt)
    simpa only [integral_zero] using h0
  have hδ : 0 < (ε / (2 * (M + 1))) ^ 2 := by positivity
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdiff_sq_lim ((ε / (2 * (M + 1))) ^ 2) hδ
  specialize hR R le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hR
  have htr_mem : MemLp (trunc R) 2 μ :=
    MemLp.of_bound (htrunc_meas R) (R : ℝ)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using htrunc_bd R x)
  let wR : Lp ℝ 2 μ := htr_mem.toLp (trunc R)
  have hnorm_sub : ‖w - wR‖ < ε / (2 * (M + 1)) := by
    have hsq_eq : ‖w - wR‖ ^ 2 = ∫ x, (w x - trunc R x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w wR, htr_mem.coeFn_toLp] with x hx1 hx2
      rw [RCLike.inner_apply, conj_trivial, hx1, Pi.sub_apply, hx2, sq]
    have hsq_lt : ‖w - wR‖ ^ 2 < (ε / (2 * (M + 1))) ^ 2 := hsq_eq.symm ▸ hR
    nlinarith [norm_nonneg (w - wR), show 0 < ε / (2 * (M + 1)) by positivity]
  have hR1 : 0 < (R : ℝ) + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1 (ε / (2 * ((R : ℝ) + 1))) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsplit : ⟪u k, w⟫ = ⟪u k, w - wR⟫ + ⟪u k, wR⟫ := by
    rw [← inner_add_right, sub_add_cancel]
  have h1 : |⟪u k, w - wR⟫| < ε / 2 := by
    calc |⟪u k, w - wR⟫| ≤ ‖u k‖ * ‖w - wR‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖w - wR‖ := mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg _)
      _ ≤ (M + 1) * ‖w - wR‖ := by nlinarith [norm_nonneg (w - wR)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hnorm_sub (by linarith)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < M + 1 by linarith).ne']
  have h2 : |⟪u k, wR⟫| < ε / 2 := by
    rw [L2.inner_def]
    have hint1 : Integrable (fun x => ⟪u k x, wR x⟫) μ :=
      L2.integrable_inner (u k) wR
    have hint2 : Integrable (fun x => ((R : ℝ) + 1) * |u k x|) μ :=
      ((Lp.memLp (u k)).integrable one_le_two).norm.const_mul _
    have hle : |∫ x, ⟪u k x, wR x⟫ ∂μ| ≤
        ((R : ℝ) + 1) * ∫ x, |u k x| ∂μ := by
      rw [← integral_const_mul]
      calc |∫ x, ⟪u k x, wR x⟫ ∂μ|
          ≤ ∫ x, |⟪u k x, wR x⟫| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((R : ℝ) + 1) * |u k x| ∂μ := by
            refine integral_mono_ae hint1.abs hint2 ?_
            filter_upwards [htr_mem.coeFn_toLp] with x hx
            rw [RCLike.inner_apply, conj_trivial, hx, abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((htrunc_bd R x).trans (show (R : ℝ) ≤ (R : ℝ) + 1 by linarith)) (abs_nonneg _)
    have hL1k : ∫ x, |u k x| ∂μ < ε / (2 * ((R : ℝ) + 1)) := by
      have h := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h
      exact h
    calc |∫ x, ⟪u k x, wR x⟫ ∂μ|
        ≤ ((R : ℝ) + 1) * ∫ x, |u k x| ∂μ := hle
      _ < ((R : ℝ) + 1) * (ε / (2 * ((R : ℝ) + 1))) := mul_lt_mul_of_pos_left hL1k hR1
      _ = ε / 2 := by field_simp [hR1.ne']
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

end HilbertWeak

/-! ## Section 2: Exact Pure-Dilation Reduction on `RadialUnit e` -/

section RadialDilationReduction

/-- Translation preserves Schwarz symmetric decreasing rearrangement pointwise. -/
theorem realStar_translate {n : ℕ} (u : Space n → ℝ) (c : Space n) :
    Rearrangement.realStar (fun x => u (x - c)) = Rearrangement.realStar u := by
  ext x
  unfold Rearrangement.realStar PDE.Analysis.Rearrangement.symmDecr
  congr 2
  ext t
  have hpre : {y : Space n | t < ‖u (y - c)‖ₑ} = (fun y : Space n => y + (-c)) ⁻¹' {y : Space n | t < ‖u y‖ₑ} := by
    ext y; simp [sub_eq_add_neg]
  simp only [Set.mem_ofPred_eq]
  rw [hpre, (measurePreserving_add_right (volume : Measure (Space n)) (-c)).measure_preimage_emb
    (measurableEmbedding_addRight (-c))]

private theorem memLp_rpow_half {n : ℕ} {q : ℝ} (hq : 0 < q) {u : Space n → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) (hnn : ∀ᵐ x, 0 ≤ u x) :
    MemLp (fun x => u x ^ (q / 2)) 2 volume := by
  have h := radial_mem hq two_pos hu
  rw [ENNReal.ofReal_ofNat] at h
  exact h.ae_eq (hnn.mono fun x hx => mazur_nonnegative hx hq)

private theorem physical_unroll_pos {a β : ℝ} {u : C₀(ℝ, ℝ)} (hu : ∀ t, 0 < u t)
    {r : ℝ} (hr : 0 < r) :
    0 < Secant.physical β (SecantSpectrum.unroll (a - β) u) r := by
  unfold Secant.physical Secant.factor SecantSpectrum.unroll
  exact mul_pos (Real.rpow_pos_of_pos hr _) (mul_pos (Real.exp_pos _) (hu _))

private theorem physical_unroll_nonneg {a β : ℝ} {u : C₀(ℝ, ℝ)} (hu : ∀ t, 0 < u t)
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Secant.physical β (SecantSpectrum.unroll (a - β) u) r := by
  unfold Secant.physical Secant.factor SecantSpectrum.unroll
  exact mul_nonneg (Real.rpow_nonneg hr _) (mul_nonneg (Real.exp_pos _).le (hu _).le)

private theorem physical_unroll_eq_rpow {a β : ℝ} {u : C₀(ℝ, ℝ)} {r : ℝ} (hr : 0 < r) :
    Secant.physical β (SecantSpectrum.unroll (a - β) u) r = r ^ (-a) * u (Real.log r) := by
  unfold Secant.physical Secant.factor SecantSpectrum.unroll
  rw [Real.rpow_def_of_pos hr (-β), Real.rpow_def_of_pos hr (-a), ← mul_assoc, ← Real.exp_add]
  congr 2; ring

private theorem measurable_physical_unroll {n : ℕ} (a β P : ℝ) (u : C₀(ℝ, ℝ)) :
    Measurable (fun y : Space n =>
      (Secant.physical β (SecantSpectrum.unroll (a - β) u) ‖y‖) ^ P) := by
  unfold Secant.physical Secant.factor SecantSpectrum.unroll
  exact ((measurable_norm.pow_const (-β)).mul
    (((measurable_const.mul (Real.measurable_log.comp measurable_norm)).neg.exp).mul
      (u.continuous.measurable.comp (Real.measurable_log.comp measurable_norm)))).pow_const P

/-- Translation of a radially decreasing unit `L^p` function never reduces its Mazur distance to
another radially decreasing unit `L^p` function (via Hardy–Littlewood rearrangement). -/
theorem mazurDistSq_le_translate_of_radial {n : ℕ} [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p)
    {u v : Space n → ℝ} (hu : UnitLp volume p u) (hv : UnitLp volume p v)
    (hru : RadialAntitonePos u) (hrv : RadialAntitonePos v) (c : Space n) :
    mazurDistSq volume p u v ≤ mazurDistSq volume p u (fun x => v (x - c)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp2 : 0 < p / 2 := half_pos hp0
  let fu : Space n → ℝ := fun x => u x ^ (p / 2)
  let fv : Space n → ℝ := fun x => v x ^ (p / 2)
  let fvc : Space n → ℝ := fun x => v (x - c) ^ (p / 2)
  have hfu_eq : ∀ x, mazur p (u x) = fu x := fun x => mazur_nonnegative (hru.1 x) hp0
  have hfv_eq : ∀ x, mazur p (v x) = fv x := fun x => mazur_nonnegative (hrv.1 x) hp0
  have hfvc_eq : ∀ x, mazur p (v (x - c)) = fvc x := fun x => mazur_nonnegative (hrv.1 _) hp0
  have hvc_mem : MemLp (fun x => v (x - c)) (ENNReal.ofReal p) volume :=
    hv.1.comp_measurePreserving (measurePreserving_sub_right volume c)
  have hfu_mem : MemLp fu 2 volume := memLp_rpow_half hp0 hu.1 (ae_of_all _ hru.1)
  have hfv_mem : MemLp fv 2 volume := memLp_rpow_half hp0 hv.1 (ae_of_all _ hrv.1)
  have hfvc_mem : MemLp fvc 2 volume := memLp_rpow_half hp0 hvc_mem (ae_of_all _ fun x => hrv.1 (x - c))
  have hfu_sq : Integrable (fun x => fu x ^ 2) volume := hfu_mem.integrable_sq
  have hfv_sq : Integrable (fun x => fv x ^ 2) volume := hfv_mem.integrable_sq
  have hfvc_sq : Integrable (fun x => fvc x ^ 2) volume := hfvc_mem.integrable_sq
  have hprod1 : Integrable (fun x => fu x * fv x) volume := hfu_mem.integrable_mul hfv_mem
  have hprod2 : Integrable (fun x => fu x * fvc x) volume := hfu_mem.integrable_mul hfvc_mem
  have hfv_sq_eq : (∫ x, fvc x ^ 2) = ∫ x, fv x ^ 2 := by
    simpa only [fvc, fv] using integral_sub_right_eq_self (fun y => (v y ^ (p / 2)) ^ 2) c
  have hdist1 : mazurDistSq volume p u v =
      (∫ x, fu x ^ 2) + (∫ x, fv x ^ 2) - 2 * ∫ x, fu x * fv x := by
    unfold mazurDistSq
    simp_rw [hfu_eq, hfv_eq, Real.norm_eq_abs, sq_abs]
    have hexp : (fun x => (fu x - fv x) ^ 2) = fun x => (fu x ^ 2 + fv x ^ 2) - 2 * (fu x * fv x) := by
      ext x; ring
    have hadd1 : Integrable (fun x => fu x ^ 2 + fv x ^ 2) volume := hfu_sq.add hfv_sq
    rw [hexp, integral_sub hadd1 (hprod1.const_mul 2), integral_add hfu_sq hfv_sq,
      integral_const_mul]
  have hdist2 : mazurDistSq volume p u (fun x => v (x - c)) =
      (∫ x, fu x ^ 2) + (∫ x, fvc x ^ 2) - 2 * ∫ x, fu x * fvc x := by
    unfold mazurDistSq
    simp_rw [hfu_eq, hfvc_eq, Real.norm_eq_abs, sq_abs]
    have hexp : (fun x => (fu x - fvc x) ^ 2) = fun x => (fu x ^ 2 + fvc x ^ 2) - 2 * (fu x * fvc x) := by
      ext x; ring
    have hadd2 : Integrable (fun x => fu x ^ 2 + fvc x ^ 2) volume := hfu_sq.add hfvc_sq
    rw [hexp, integral_sub hadd2 (hprod2.const_mul 2), integral_add hfu_sq hfvc_sq,
      integral_const_mul]
  -- Apply Hardy–Littlewood rearrangement inequality to `fu` and `fvc`
  have hfu_star : fu =ᵐ[volume] Rearrangement.realStar fu :=
    ae_eq_realStar_of_radial_antitone two_pos (by simpa only [ENNReal.ofReal_ofNat] using hfu_mem)
      (fun x => Real.rpow_nonneg (hru.1 x) _)
      (fun x y hx hxy => Real.rpow_le_rpow (hru.1 y) (hru.2 x y hx hxy) hp2.le)
  have hfv_star : fv =ᵐ[volume] Rearrangement.realStar fv :=
    ae_eq_realStar_of_radial_antitone two_pos (by simpa only [ENNReal.ofReal_ofNat] using hfv_mem)
      (fun x => Real.rpow_nonneg (hrv.1 x) _)
      (fun x y hx hxy => Real.rpow_le_rpow (hrv.1 y) (hrv.2 x y hx hxy) hp2.le)
  have hfvc_star : Rearrangement.realStar fvc = Rearrangement.realStar fv :=
    realStar_translate fv c
  have hstar_int : Integrable (fun x => Rearrangement.realStar fu x * Rearrangement.realStar fvc x) := by
    rw [hfvc_star]
    refine hprod1.congr ?_
    filter_upwards [hfu_star, hfv_star] with x hx hy
    rw [hx, hy]
  have hHL := Rearrangement.hardyLittlewood two_pos two_pos
    (by simpa only [ENNReal.ofReal_ofNat] using hfu_mem)
    (by simpa only [ENNReal.ofReal_ofNat] using hfvc_mem) hstar_int
  have hstar_eq : (∫ x, Rearrangement.realStar fu x * Rearrangement.realStar fvc x) =
      ∫ x, fu x * fv x := by
    rw [hfvc_star]
    refine integral_congr_ae ?_
    filter_upwards [hfu_star, hfv_star] with x hx hy
    rw [← hx, ← hy]
  have hineq : (∫ x, fu x * fvc x) ≤ ∫ x, fu x * fv x :=
    (le_abs_self _).trans (hHL.trans_eq hstar_eq)
  rw [hdist1, hdist2, hfv_sq_eq]
  linarith

/-- Any fiber optimizer `optimizerOfFields e x` is nonnegative and radially decreasing (`RadialUnit`). -/
theorem radialUnit_optimizerOfFields {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e)) :
    RadialUnit e (optimizerOfFields e x) := by
  have hid := Riesz.steinWeiss e.admissible
  obtain ⟨_, hEtot_pos, _, hunit, _, _, _, _, _⟩ := optimizerOfFields_props e hx
  obtain ⟨hdec1, hdec2⟩ := fiberDecreasing_unconditional e x hx
  have hrad_comp : ∀ (a β P c : ℝ) (u : C₀(ℝ, ℝ)), 0 ≤ β → 0 < P → 0 < c →
      (∀ t, 0 < u t) → StrictAntiOn (SecantSpectrum.unroll (a - β) u) (Ioi 0) →
      RadialAntitonePos (fun y : Space n =>
        c * (Secant.physical β (SecantSpectrum.unroll (a - β) u) ‖y‖) ^ P) := by
    intro a β P c u hβ hP hc hu_pos hanti
    refine ⟨fun y => mul_nonneg hc.le (Real.rpow_nonneg (physical_unroll_nonneg hu_pos (norm_nonneg y)) _),
      fun y z hy hyz => ?_⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hz_pos : 0 < ‖z‖ := hy_pos.trans_le hyz
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (physical_unroll_nonneg hu_pos hz_pos.le) ?_ hP.le) hc.le
    unfold Secant.physical Secant.factor
    have hunr : SecantSpectrum.unroll (a - β) u ‖z‖ ≤ SecantSpectrum.unroll (a - β) u ‖y‖ := by
      rcases hyz.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (hanti hy_pos hz_pos hlt).le
    have hpow : ‖z‖ ^ (-β) ≤ ‖y‖ ^ (-β) := by
      rw [Real.rpow_neg hz_pos.le, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos β) (Real.rpow_le_rpow hy_pos.le hyz hβ)
    have hu_nn : 0 ≤ SecantSpectrum.unroll (a - β) u ‖z‖ := by
      unfold SecantSpectrum.unroll
      exact mul_nonneg (Real.exp_pos _).le (hu_pos _).le
    exact mul_le_mul hpow hunr hu_nn (Real.rpow_nonneg hy_pos.le _)
  refine ⟨hunit, ?_, ?_⟩
  · exact hrad_comp e.a e.β e.P ((∫ z, (physicalPairOfFields e x).1 z ^ (e.P + 1)) ^ (-(1 / e.p)))
      x.1 e.admissible.left hid.P_pos (Real.rpow_pos_of_pos hEtot_pos _) hx.2.1.pos hdec1
  · exact hrad_comp e.b e.γ e.Q ((∫ z, (physicalPairOfFields e x).1 z ^ (e.P + 1)) ^ (-(1 / e.r)))
      x.2 e.admissible.right hid.Q_pos (Real.rpow_pos_of_pos hEtot_pos _) hx.2.2.1.pos hdec2

/-- **Pure-Dilation Reduction on `RadialUnit e` (ALL `e.α ≤ 2`):**
For any canonical centered radial extremizer `F₀ = optimizerOfFields e x₀` and ANY radially
decreasing unit pair `z ∈ RadialUnit e`, the full Mazur distance `distanceSq e z` (infimum over
ALL extremizers including translations) equals the pure-dilation infimum over `s : ℝ`. -/
theorem distanceSq_eq_inf_dilate_of_radial {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    {x₀ : TailsAndChart.Fields} (hx₀ : x₀ ∈ TailsAndChart.fiber (cylOfExponents e))
    (hF₀_ext : e.extremal (optimizerOfFields e x₀))
    {z : Pair n} (hz : RadialUnit e z) :
    let F₀ := optimizerOfFields e x₀
    distanceSq e z =
      sInf (Set.range fun s : ℝ => mazurCost volume e.p e.r z.1 z.2 (dilatePair e (Real.exp s) F₀)) := by
  intro F₀
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF₀_rad : RadialUnit e F₀ := radialUnit_optimizerOfFields e hx₀
  have hbd_below : BddBelow (Set.range fun s : ℝ =>
      mazurCost volume e.p e.r z.1 z.2 (dilatePair e (Real.exp s) F₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)
  have hdil_opt : ∀ s : ℝ, dilatePair e (Real.exp s) F₀ ∈ optimizers e := fun s => by
    have hρ := Real.exp_pos s
    refine ⟨unitPair_dilate e hρ hF₀_ext.1, ae_of_all _ fun y =>
      ⟨mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_rad.2.1.1 _),
       mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_rad.2.2.1 _)⟩, ?_⟩
    intro g hg
    rw [pairing_dilate e hρ]
    exact hF₀_ext.2.2 g hg
  apply le_antisymm
  · refine le_csInf ⟨_, mem_range_self 0⟩ ?_
    rintro _ ⟨s, rfl⟩
    exact (mazur_glb e z).1 (mem_image_of_mem _ (hdil_opt s))
  · refine (mazur_glb e z).2 ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨_, f₀, _, _, hf₀_ext, _, hunique⟩ := unconditional_physical_uniqueness_all e ho
    have horb₁ := hunique F₀ hF₀_ext
    have horb₂ := hunique F hF
    have horb : e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) F₀ F :=
      orbit_trans e (orbit_symm e horb₁) horb₂
    obtain ⟨ρ, hρ, c, _, hF1, hF2⟩ := horb
    let s : ℝ := Real.log ρ
    have hs_exp : Real.exp s = ρ := Real.exp_log hρ
    let G := dilatePair e (Real.exp s) F₀
    have hG_rad : RadialUnit e G := by
      have hre := Real.exp_pos s
      refine ⟨unitPair_dilate e hre hF₀_rad.1, ?_, ?_⟩
      · refine ⟨fun y => mul_nonneg (Real.rpow_nonneg hre.le _) (hF₀_rad.2.1.1 _),
          fun y w hy hyw => mul_le_mul_of_nonneg_left
            (hF₀_rad.2.1.2 _ _ (smul_ne_zero hre.ne' hy) (by
              rw [norm_smul, norm_smul]; exact mul_le_mul_of_nonneg_left hyw (norm_nonneg _)))
            (Real.rpow_nonneg hre.le _)⟩
      · refine ⟨fun y => mul_nonneg (Real.rpow_nonneg hre.le _) (hF₀_rad.2.2.1 _),
          fun y w hy hyw => mul_le_mul_of_nonneg_left
            (hF₀_rad.2.2.2 _ _ (smul_ne_zero hre.ne' hy) (by
              rw [norm_smul, norm_smul]; exact mul_le_mul_of_nonneg_left hyw (norm_nonneg _)))
            (Real.rpow_nonneg hre.le _)⟩
    have hF1_eq : F.1 =ᵐ[volume] fun y => G.1 (y - c) := by
      filter_upwards [hF1] with y hy
      simp only [G, dilatePair, hs_exp, hy]
    have hF2_eq : F.2 =ᵐ[volume] fun y => G.2 (y - c) := by
      filter_upwards [hF2] with y hy
      simp only [G, dilatePair, hs_exp, hy]
    have hcost_eq : mazurCost volume e.p e.r z.1 z.2 F =
        mazurCost volume e.p e.r z.1 z.2 (fun y => G.1 (y - c), fun y => G.2 (y - c)) := by
      unfold mazurCost mazurDistSq
      congr 1
      · exact integral_congr_ae (hF1_eq.mono fun y hy => by simp only [hy])
      · exact integral_congr_ae (hF2_eq.mono fun y hy => by simp only [hy])
    have hle1 := mazurDistSq_le_translate_of_radial (p_gt_one e)
      (unit_slots hz.1).1 (unit_slots hG_rad.1).1 hz.2.1 hG_rad.2.1 c
    have hle2 := mazurDistSq_le_translate_of_radial (r_gt_one e)
      (unit_slots hz.1).2 (unit_slots hG_rad.1).2 hz.2.2 hG_rad.2.2 c
    have hcost_le : mazurCost volume e.p e.r z.1 z.2 G ≤ mazurCost volume e.p e.r z.1 z.2 F := by
      rw [hcost_eq]
      exact add_le_add hle1 hle2
    exact (csInf_le hbd_below (mem_range_self s)).trans hcost_le

end RadialDilationReduction

/-! ## Section 3: Dilation Coercivity at `±∞`, Differentiability & Stationarity at `s = 0` -/

section DilationStationarity

/-- Inner product of any two `L²(ℝ^n)` functions vanishes under extreme dilations `s → ±∞`. -/
theorem dilate_L2_inner_tendsto_zero {n : ℕ} [Nonempty (Fin n)] {f g : Space n → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun s : ℝ => ∫ x, f x * (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x))) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ => ∫ x, f x * (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x))) atBot (𝓝 0) := by
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hf_sq : Integrable (fun x => f x ^ 2) volume := hf.integrable_sq
  have hg_sq : Integrable (fun x => g x ^ 2) volume := hg.integrable_sq
  have hnorm_g_sq : ∀ s : ℝ,
      (∫ x, (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) ^ 2) = ∫ y, g y ^ 2 := fun s => by
    have hρ := Real.exp_pos s
    have hexp : ∀ x, (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) ^ 2 =
        Real.exp s ^ (n : ℝ) * g (Real.exp s • x) ^ 2 := fun x => by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ two_ne_zero]
    simp_rw [hexp]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
      (fun y => g y ^ 2) (Real.exp s), hdim, smul_eq_mul, ← Real.rpow_natCast,
      ← mul_assoc, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
  -- Helper: Cauchy–Schwarz on any measurable set `A`
  have hCS_set : ∀ (A : Set (Space n)) (_ : MeasurableSet A) (u v : Space n → ℝ),
      MemLp u 2 volume → MemLp v 2 volume →
      |∫ x in A, u x * v x| ≤ Real.sqrt (∫ x in A, u x ^ 2) * Real.sqrt (∫ x in A, v x ^ 2) := by
    intro A hA u v hu hv
    have h1 : IntegrableOn (fun x => u x * v x) A volume := (hu.integrable_mul hv).integrableOn
    have h2 : IntegrableOn (fun x => |u x| * |v x|) A volume :=
      (hu.norm.integrable_mul hv.norm).integrableOn
    have h3 : IntegrableOn (fun x => u x ^ 2) A volume := hu.integrable_sq.integrableOn
    have h4 : IntegrableOn (fun x => v x ^ 2) A volume := hv.integrable_sq.integrableOn
    have habs : |∫ x in A, u x * v x| ≤ ∫ x in A, |u x| * |v x| := by
      calc |∫ x in A, u x * v x| ≤ ∫ x in A, |u x * v x| := abs_integral_le_integral_abs
        _ = ∫ x in A, |u x| * |v x| := by simp_rw [abs_mul]
    refine habs.trans ?_
    -- Standard discriminant trick: `0 ≤ ∫ (t |u| - |v|)²` for all `t`
    set a := ∫ x in A, u x ^ 2
    set b := ∫ x in A, v x ^ 2
    set c := ∫ x in A, |u x| * |v x|
    have ha : 0 ≤ a := setIntegral_nonneg hA fun _ _ => sq_nonneg _
    have hb : 0 ≤ b := setIntegral_nonneg hA fun _ _ => sq_nonneg _
    have hc : 0 ≤ c := setIntegral_nonneg hA fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * c + b := fun t => by
      have h0 : 0 ≤ ∫ x in A, (t * |u x| - |v x|) ^ 2 :=
        setIntegral_nonneg hA fun _ _ => sq_nonneg _
      have hexp : (fun x => (t * |u x| - |v x|) ^ 2) =
          fun x => (t ^ 2 * u x ^ 2 - 2 * t * (|u x| * |v x|)) + v x ^ 2 := by
        ext x; rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
      have hsub_on : IntegrableOn (fun x => t ^ 2 * u x ^ 2 - 2 * t * (|u x| * |v x|)) A volume :=
        (h3.const_mul _).sub (h2.const_mul _)
      rw [hexp, integral_add hsub_on h4,
        integral_sub (h3.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul] at h0
      exact h0
    have hcs_sq : c ^ 2 ≤ a * b := by
      rcases ha.eq_or_lt with ha0 | ha_pos
      · by_contra hgt
        push Not at hgt
        have hc_pos : 0 < c := by nlinarith
        have hq := hquad ((b + 1) / (2 * c))
        rw [← ha0, mul_zero, zero_sub] at hq
        have hcalc : 2 * ((b + 1) / (2 * c)) * c = b + 1 := by field_simp [hc_pos.ne']
        linarith
      · have hq := hquad (c / a)
        have hcalc : (c / a) ^ 2 * a - 2 * (c / a) * c + b = (a * b - c ^ 2) / a := by
          field_simp [ha_pos.ne']; ring
        rw [hcalc, div_nonneg_iff] at hq
        rcases hq with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> linarith
    have hsqrt : c ≤ Real.sqrt (a * b) := by
      rw [← Real.sqrt_sq hc]
      exact Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_mul ha] at hsqrt
  -- Tail decay of `∫_{‖x‖ ≤ r} h² → 0` as `r ↓ 0` and `∫_{‖x‖ > R} h² → 0` as `R → ∞`
  have hsmall_ball : ∀ (h : Space n → ℝ), Integrable (fun x => h x ^ 2) volume →
      ∀ δ > 0, ∃ r > 0, (∫ x in Metric.closedBall (0 : Space n) r, h x ^ 2) < δ := by
    intro h hh δ hδ
    have hlim : Tendsto (fun k : ℕ =>
        ∫ x, (Metric.closedBall (0 : Space n) (1 / ((k : ℝ) + 1))).indicator (fun y => h y ^ 2) x)
        atTop (𝓝 0) := by
      have h0 := tendsto_integral_of_dominated_convergence
        (F := fun k : ℕ => (Metric.closedBall (0 : Space n) (1 / ((k : ℝ) + 1))).indicator (fun y => h y ^ 2))
        (f := fun _ => (0 : ℝ)) (fun x => h x ^ 2)
        (fun k => hh.1.indicator measurableSet_closedBall) hh
        (fun k => ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)]
          exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) x)
        (by
          filter_upwards [volume.ae_ne (0 : Space n)] with x hx
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hnx
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
          have hlt : 1 / ((k : ℝ) + 1) < ‖x‖ :=
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN
          have hnot : x ∉ Metric.closedBall (0 : Space n) (1 / ((k : ℝ) + 1)) := by
            simp only [Metric.mem_closedBall, dist_zero_right, not_le]; exact hlt
          exact (Set.indicator_of_notMem hnot _).symm)
      simpa only [integral_zero] using h0
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    rwa [← integral_indicator measurableSet_closedBall]
  have hlarge_ball : ∀ (h : Space n → ℝ), Integrable (fun x => h x ^ 2) volume →
      ∀ δ > 0, ∃ R > 0, (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, h x ^ 2) < δ := by
    intro h hh δ hδ
    have hlim : Tendsto (fun k : ℕ =>
        ∫ x, ((Metric.closedBall (0 : Space n) ((k : ℝ) + 1))ᶜ).indicator (fun y => h y ^ 2) x)
        atTop (𝓝 0) := by
      have h0 := tendsto_integral_of_dominated_convergence
        (F := fun k : ℕ => ((Metric.closedBall (0 : Space n) ((k : ℝ) + 1))ᶜ).indicator (fun y => h y ^ 2))
        (f := fun _ => (0 : ℝ)) (fun x => h x ^ 2)
        (fun k => hh.1.indicator measurableSet_closedBall.compl) hh
        (fun k => ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)]
          exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) x)
        (ae_of_all _ fun x => by
          obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
          have hle : ‖x‖ ≤ (k : ℝ) + 1 := hN.le.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
          have hnot : x ∉ (Metric.closedBall (0 : Space n) ((k : ℝ) + 1))ᶜ := by
            simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]; exact hle
          exact (Set.indicator_of_notMem hnot _).symm)
      simpa only [integral_zero] using h0
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    rwa [← integral_indicator measurableSet_closedBall.compl]
  -- Helper: scaling a set integral of `g_s²`
  have hscale_set : ∀ (s : ℝ) (A : Set (Space n)), MeasurableSet A →
      (∫ x in A, (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) ^ 2) =
        ∫ y in (Real.exp s • ·) '' A, g y ^ 2 := fun s A hA => by
    have hρ := Real.exp_pos s
    have hA' : MeasurableSet ((Real.exp s • ·) '' A) := by
      have heq : (Real.exp s • ·) '' A = (fun y : Space n => (Real.exp s)⁻¹ • y) ⁻¹' A := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; simpa only [Set.mem_preimage, inv_smul_smul₀ hρ.ne'] using hx
        · intro hy; exact ⟨(Real.exp s)⁻¹ • y, hy, smul_inv_smul₀ hρ.ne' y⟩
      rw [heq]; exact hA.preimage (continuous_const_smul _).measurable
    rw [← integral_indicator hA, ← integral_indicator hA']
    have hexp : ∀ x, A.indicator (fun x => (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) ^ 2) x =
        Real.exp s ^ (n : ℝ) * ((Real.exp s • ·) '' A).indicator (fun y => g y ^ 2) (Real.exp s • x) := fun x => by
      by_cases hx : x ∈ A
      · have hx' : Real.exp s • x ∈ (Real.exp s • ·) '' A := ⟨x, hx, rfl⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', mul_pow, ← Real.rpow_two,
          ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ two_ne_zero]
      · have hx' : Real.exp s • x ∉ (Real.exp s • ·) '' A := by
          rintro ⟨y, hy, heq⟩; exact hx ((smul_right_injective _ hρ.ne' heq) ▸ hy)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero]
    simp_rw [hexp]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
      (fun y => ((Real.exp s • ·) '' A).indicator (fun y => g y ^ 2) y) (Real.exp s),
      hdim, smul_eq_mul, ← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_neg hρ.le,
      ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
  -- Helper: `g_s ∈ MemLp · 2`
  have hg_s_mem : ∀ s : ℝ, MemLp (fun x => Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) 2 volume := by
    intro s
    have hρ := Real.exp_pos s
    have hmeas : AEStronglyMeasurable (fun x => Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) volume :=
      (hg.1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hρ.ne')).const_mul _
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    have hexp : (fun x => (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)) ^ 2) =
        fun x => Real.exp s ^ (n : ℝ) * g (Real.exp s • x) ^ 2 := by
      ext x; rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ two_ne_zero]
    rw [hexp]
    exact (hg_sq.comp_smul hρ.ne').const_mul _
  -- Common 3-region splitting bound
  have hsplit_bound : ∀ (r R s : ℝ), 0 < r → r < R →
      |∫ x, f x * (Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x))| ≤
        Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) +
        Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) +
        Real.sqrt (∫ x, f x ^ 2) *
          Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) := by
    intro r R s hr hR
    let B₁ := Metric.closedBall (0 : Space n) r
    let B₂ := Metric.closedBall (0 : Space n) R
    let A := B₂ \ B₁
    let gs := fun x => Real.exp s ^ ((n : ℝ) / 2) * g (Real.exp s • x)
    have hint : Integrable (fun x => f x * gs x) volume := hf.integrable_mul (hg_s_mem s)
    have hsub : B₁ ⊆ B₂ := Metric.closedBall_subset_closedBall hR.le
    have hsplit1 : (∫ x, f x * gs x) = (∫ x in B₂, f x * gs x) + ∫ x in B₂ᶜ, f x * gs x :=
      (integral_add_compl measurableSet_closedBall hint).symm
    have hsplit2 : (∫ x in B₂, f x * gs x) = (∫ x in B₁, f x * gs x) + ∫ x in A, f x * gs x := by
      have hunion : B₁ ∪ A = B₂ := Set.union_sdiff_cancel hsub
      have hdisj : Disjoint B₁ A := disjoint_sdiff_self_right
      rw [← hunion, setIntegral_union hdisj (measurableSet_closedBall.diff measurableSet_closedBall)
        hint.integrableOn hint.integrableOn]
    rw [hsplit1, hsplit2]
    have h1 := hCS_set B₁ measurableSet_closedBall f gs hf (hg_s_mem s)
    have h2 := hCS_set B₂ᶜ measurableSet_closedBall.compl f gs hf (hg_s_mem s)
    have h3 := hCS_set A (measurableSet_closedBall.diff measurableSet_closedBall) f gs hf (hg_s_mem s)
    have hgs_le1 : (∫ x in B₁, gs x ^ 2) ≤ ∫ y, g y ^ 2 := by
      rw [← hnorm_g_sq s]
      exact setIntegral_le_integral (hg_s_mem s).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    have hgs_le2 : (∫ x in B₂ᶜ, gs x ^ 2) ≤ ∫ y, g y ^ 2 := by
      rw [← hnorm_g_sq s]
      exact setIntegral_le_integral (hg_s_mem s).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    have hf_le3 : (∫ x in A, f x ^ 2) ≤ ∫ x, f x ^ 2 :=
      setIntegral_le_integral hf_sq (ae_of_all _ fun _ => sq_nonneg _)
    have h1' : |∫ x in B₁, f x * gs x| ≤ Real.sqrt (∫ x in B₁, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgs_le1) (Real.sqrt_nonneg _))
    have h2' : |∫ x in B₂ᶜ, f x * gs x| ≤ Real.sqrt (∫ x in B₂ᶜ, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgs_le2) (Real.sqrt_nonneg _))
    have h3' : |∫ x in A, f x * gs x| ≤ Real.sqrt (∫ x, f x ^ 2) *
        Real.sqrt (∫ y in (Real.exp s • ·) '' A, g y ^ 2) := by
      rw [hscale_set s A (measurableSet_closedBall.diff measurableSet_closedBall)] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf_le3) (Real.sqrt_nonneg _))
    have htri : |((∫ x in B₁, f x * gs x) + ∫ x in A, f x * gs x) + ∫ x in B₂ᶜ, f x * gs x| ≤
        |∫ x in B₁, f x * gs x| + |∫ x in A, f x * gs x| + |∫ x in B₂ᶜ, f x * gs x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  set Mf := Real.sqrt (∫ x, f x ^ 2) + 1
  set Mg := Real.sqrt (∫ y, g y ^ 2) + 1
  have hMf : 0 < Mf := by positivity
  have hMg : 0 < Mg := by positivity
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr, hr_lt⟩ := hsmall_ball f hf_sq ((ε / (3 * Mg)) ^ 2) (by positivity)
    obtain ⟨R₀, hR₀, hR₀_lt⟩ := hlarge_ball f hf_sq ((ε / (3 * Mg)) ^ 2) (by positivity)
    set R := max R₀ (r + 1)
    have hR_gt : r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR_lt : (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) < (ε / (3 * Mg)) ^ 2 :=
      lt_of_le_of_lt (setIntegral_mono_set hf_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall (Set.compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (le_max_left _ _))))) hR₀_lt
    obtain ⟨M, hM, hM_lt⟩ := hlarge_ball g hg_sq ((ε / (3 * Mf)) ^ 2) (by positivity)
    refine ⟨Real.log (M / r), fun s hs => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsr : M ≤ Real.exp s * r := by
      have h1 : M / r ≤ Real.exp s := (Real.log_le_iff_le_exp (div_pos hM hr)).mp hs
      exact (div_le_iff₀ hr).mp h1
    have hsub : (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r) ⊆
        (Metric.closedBall (0 : Space n) M)ᶜ := by
      rintro _ ⟨x, ⟨_, hxr⟩, rfl⟩
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le] at hxr ⊢
      exact lt_of_le_of_lt hsr (mul_lt_mul_of_pos_left hxr (Real.exp_pos s))
    have hmid_le : (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) <
        (ε / (3 * Mf)) ^ 2 :=
      lt_of_le_of_lt (setIntegral_mono_set hg_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)) hM_lt
    have h1 : Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) < ε / (3 * Mg) := by
        calc Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2)
            < Real.sqrt ((ε / (3 * Mg)) ^ 2) := Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _) hr_lt
          _ = ε / (3 * Mg) := Real.sqrt_sq (by positivity)
      calc Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2)
          ≤ Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Mg :=
            mul_le_mul_of_nonneg_left (by dsimp [Mg]; linarith) (Real.sqrt_nonneg _)
        _ < (ε / (3 * Mg)) * Mg := mul_lt_mul_of_pos_right hsq hMg
        _ = ε / 3 := by field_simp [hMg.ne']
    have h2 : Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) < ε / (3 * Mg) := by
        calc Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2)
            < Real.sqrt ((ε / (3 * Mg)) ^ 2) := Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_closedBall.compl fun _ _ => sq_nonneg _) hR_lt
          _ = ε / (3 * Mg) := Real.sqrt_sq (by positivity)
      calc Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2)
          ≤ Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Mg :=
            mul_le_mul_of_nonneg_left (by dsimp [Mg]; linarith) (Real.sqrt_nonneg _)
        _ < (ε / (3 * Mg)) * Mg := mul_lt_mul_of_pos_right hsq hMg
        _ = ε / 3 := by field_simp [hMg.ne']
    have h3 : Real.sqrt (∫ x, f x ^ 2) *
        Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) <
          ε / (3 * Mf) := by
        calc _ < Real.sqrt ((ε / (3 * Mf)) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hmid_le
          _ = ε / (3 * Mf) := Real.sqrt_sq (by positivity)
      calc Real.sqrt (∫ x, f x ^ 2) *
            Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2)
          ≤ Mf * Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) :=
            mul_le_mul_of_nonneg_right (by dsimp [Mf]; linarith) (Real.sqrt_nonneg _)
        _ < Mf * (ε / (3 * Mf)) := mul_lt_mul_of_pos_left hsq hMf
        _ = ε / 3 := by field_simp [hMf.ne']
    linarith [hsplit_bound r R s hr hR_gt]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    obtain ⟨r, hr, hr_lt⟩ := hsmall_ball f hf_sq ((ε / (3 * Mg)) ^ 2) (by positivity)
    obtain ⟨R₀, hR₀, hR₀_lt⟩ := hlarge_ball f hf_sq ((ε / (3 * Mg)) ^ 2) (by positivity)
    set R := max R₀ (r + 1)
    have hR_gt : r < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR_pos : 0 < R := hr.trans hR_gt
    have hR_lt : (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) < (ε / (3 * Mg)) ^ 2 :=
      lt_of_le_of_lt (setIntegral_mono_set hf_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall (Set.compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (le_max_left _ _))))) hR₀_lt
    obtain ⟨δ, hδ, hδ_lt⟩ := hsmall_ball g hg_sq ((ε / (3 * Mf)) ^ 2) (by positivity)
    refine ⟨Real.log (δ / R), fun s hs => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsR : Real.exp s * R ≤ δ := by
      have h1 : Real.exp s ≤ δ / R := (Real.le_log_iff_exp_le (div_pos hδ hR_pos)).mp hs
      exact (le_div_iff₀ hR_pos).mp h1
    have hsub : (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r) ⊆
        Metric.closedBall (0 : Space n) δ := by
      rintro _ ⟨x, ⟨hxR, _⟩, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos s).le] at hxR ⊢
      exact (mul_le_mul_of_nonneg_left hxR (Real.exp_pos s).le).trans hsR
    have hmid_le : (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) <
        (ε / (3 * Mf)) ^ 2 :=
      lt_of_le_of_lt (setIntegral_mono_set hg_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)) hδ_lt
    have h1 : Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) < ε / (3 * Mg) := by
        calc _ < Real.sqrt ((ε / (3 * Mg)) ^ 2) := Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _) hr_lt
          _ = ε / (3 * Mg) := Real.sqrt_sq (by positivity)
      calc _ ≤ Real.sqrt (∫ x in Metric.closedBall (0 : Space n) r, f x ^ 2) * Mg :=
            mul_le_mul_of_nonneg_left (by dsimp [Mg]; linarith) (Real.sqrt_nonneg _)
        _ < (ε / (3 * Mg)) * Mg := mul_lt_mul_of_pos_right hsq hMg
        _ = ε / 3 := by field_simp [hMg.ne']
    have h2 : Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Real.sqrt (∫ y, g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) < ε / (3 * Mg) := by
        calc _ < Real.sqrt ((ε / (3 * Mg)) ^ 2) := Real.sqrt_lt_sqrt (setIntegral_nonneg measurableSet_closedBall.compl fun _ _ => sq_nonneg _) hR_lt
          _ = ε / (3 * Mg) := Real.sqrt_sq (by positivity)
      calc _ ≤ Real.sqrt (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, f x ^ 2) * Mg :=
            mul_le_mul_of_nonneg_left (by dsimp [Mg]; linarith) (Real.sqrt_nonneg _)
        _ < (ε / (3 * Mg)) * Mg := mul_lt_mul_of_pos_right hsq hMg
        _ = ε / 3 := by field_simp [hMg.ne']
    have h3 : Real.sqrt (∫ x, f x ^ 2) *
        Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) < ε / 3 := by
      have hsq : Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) <
          ε / (3 * Mf) := by
        calc _ < Real.sqrt ((ε / (3 * Mf)) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hmid_le
          _ = ε / (3 * Mf) := Real.sqrt_sq (by positivity)
      calc _ ≤ Mf * Real.sqrt (∫ y in (Real.exp s • ·) '' (Metric.closedBall (0 : Space n) R \ Metric.closedBall (0 : Space n) r), g y ^ 2) :=
            mul_le_mul_of_nonneg_right (by dsimp [Mf]; linarith) (Real.sqrt_nonneg _)
        _ < Mf * (ε / (3 * Mf)) := mul_lt_mul_of_pos_left hsq hMf
        _ = ε / 3 := by field_simp [hMf.ne']
    linarith [hsplit_bound r R s hr hR_gt]

/-- Log-derivative growth bound: if `|u'(t)| ≤ L * u(t)` and `u > 0`, then `u(t + s) ≤ exp(L |s|) u(t)`. -/
private theorem logBound_growth {u : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hpos : ∀ t, 0 < u t) (hdiff : Differentiable ℝ u) (hbd : ∀ t, |deriv u t| ≤ L * u t)
    (t s : ℝ) : u (t + s) ≤ Real.exp (L * |s|) * u t := by
  have hlog_diff : Differentiable ℝ (fun τ => Real.log (u τ)) := fun τ =>
    (hdiff τ).log (hpos τ).ne'
  have hlog_deriv : ∀ τ, ‖deriv (fun r => Real.log (u r)) τ‖ ≤ L := fun τ => by
    have hd : HasDerivAt (fun r => Real.log (u r)) (deriv u τ / u τ) τ :=
      (hdiff τ).hasDerivAt.log (hpos τ).ne'
    rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_of_pos (hpos τ)]
    exact (div_le_iff₀ (hpos τ)).mpr (hbd τ)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun r => Real.log (u r))
    (fun τ _ => hlog_diff τ) (fun τ _ => hlog_deriv τ) convex_univ (mem_univ t) (mem_univ (t + s))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hlip
  have hsub : Real.log (u (t + s)) - Real.log (u t) ≤ L * |s| := (le_abs_self _).trans hlip
  have hle : Real.log (u (t + s)) ≤ Real.log (Real.exp (L * |s|) * u t) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos t).ne', Real.log_exp]; linarith
  exact (Real.log_le_log_iff (hpos _) (mul_pos (Real.exp_pos _) (hpos _))).mp hle

/-- Pointwise cylindrical identity for the Mazur square-root of a dilated fiber optimizer:
`(e^s)^{n/2} * F₀.1(e^s y)^{p/2} = E_tot^{-1/2} * ‖y‖^{-n/2} * x₀.1(log ‖y‖ + s)^{(P+1)/2}`. -/
private theorem mazur_dilate_fiber_eq {n : ℕ} (e : Exponents n) {x₀ : TailsAndChart.Fields}
    (hx₀ : x₀ ∈ TailsAndChart.fiber (cylOfExponents e)) :
    let F₀ := optimizerOfFields e x₀
    let E_tot := ∫ z : Space n, (physicalPairOfFields e x₀).1 z ^ (e.P + 1)
    (∀ s : ℝ, ∀ y : Space n, y ≠ 0 →
      (Real.exp s ^ ((n : ℝ) / 2)) * F₀.1 (Real.exp s • y) ^ (e.p / 2) =
        E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
          x₀.1 (Real.log ‖y‖ + s) ^ ((e.P + 1) / 2)) ∧
    (∀ s : ℝ, ∀ y : Space n, y ≠ 0 →
      (Real.exp s ^ ((n : ℝ) / 2)) * F₀.2 (Real.exp s • y) ^ (e.r / 2) =
        E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
          x₀.2 (Real.log ‖y‖ + s) ^ ((e.Q + 1) / 2)) := by
  intro F₀ E_tot
  have hid := Riesz.steinWeiss e.admissible
  have hP_pos : 0 < e.P := hid.P_pos
  have hQ_pos : 0 < e.Q := hid.Q_pos
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hp1 : 0 < e.p - 1 := sub_pos.mpr (p_gt_one e)
  have hr1 : 0 < e.r - 1 := sub_pos.mpr (r_gt_one e)
  obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props e hx₀
  have hPp : e.P * (e.p / 2) = (e.P + 1) / 2 := by
    unfold Exponents.P; field_simp [hp1.ne']; ring
  have hQr : e.Q * (e.r / 2) = (e.Q + 1) / 2 := by
    unfold Exponents.Q; field_simp [hr1.ne']; ring
  have haP : -e.a * ((e.P + 1) / 2) = -(n : ℝ) / 2 := by
    have hP1 : e.P + 1 ≠ 0 := (by linarith : 0 < e.P + 1).ne'
    unfold Exponents.a; field_simp [hP1]
  have hbQ : -e.b * ((e.Q + 1) / 2) = -(n : ℝ) / 2 := by
    have hQ1 : e.Q + 1 ≠ 0 := (by linarith : 0 < e.Q + 1).ne'
    unfold Exponents.b; field_simp [hQ1]
  have hcomp : ∀ (a β P p : ℝ) (u : C₀(ℝ, ℝ)),
      0 < p → (∀ t, 0 < u t) → P * (p / 2) = (P + 1) / 2 → -a * ((P + 1) / 2) = -(n : ℝ) / 2 →
      ∀ s : ℝ, ∀ y : Space n, y ≠ 0 →
        Real.exp s ^ ((n : ℝ) / 2) *
          (E_tot ^ (-(1 / p)) * (Secant.physical β (SecantSpectrum.unroll (a - β) u) ‖Real.exp s • y‖) ^ P) ^ (p / 2) =
          E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * u (Real.log ‖y‖ + s) ^ ((P + 1) / 2) := by
    intro a β P p u hp_pos hu_pos hPp' haP' s y hy
    have hρ := Real.exp_pos s
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hnsy : 0 < ‖Real.exp s • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]; exact mul_pos hρ hny
    have hphys : Secant.physical β (SecantSpectrum.unroll (a - β) u) ‖Real.exp s • y‖ =
        ‖Real.exp s • y‖ ^ (-a) * u (Real.log ‖y‖ + s) := by
      rw [physical_unroll_eq_rpow hnsy, norm_smul, Real.norm_of_nonneg hρ.le,
        Real.log_mul hρ.ne' hny.ne', Real.log_exp, add_comm]
    rw [hphys, Real.mul_rpow (Real.rpow_nonneg hEtot_pos.le _)
      (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hnsy.le _) (hu_pos _).le) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hnsy.le _) (hu_pos _).le),
      hPp', show -(1 / p) * (p / 2) = -(1 / 2 : ℝ) by field_simp [hp_pos.ne'],
      Real.mul_rpow (Real.rpow_nonneg hnsy.le _) (hu_pos _).le,
      ← Real.rpow_mul hnsy.le, haP',
      norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le hny.le]
    have hcan : Real.exp s ^ ((n : ℝ) / 2) * Real.exp s ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hρ, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc Real.exp s ^ ((n : ℝ) / 2) *
          (E_tot ^ (-(1 / 2 : ℝ)) * (Real.exp s ^ (-(n : ℝ) / 2) * ‖y‖ ^ (-(n : ℝ) / 2) * u (Real.log ‖y‖ + s) ^ ((P + 1) / 2)))
        = (Real.exp s ^ ((n : ℝ) / 2) * Real.exp s ^ (-(n : ℝ) / 2)) *
            (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * u (Real.log ‖y‖ + s) ^ ((P + 1) / 2)) := by ring
      _ = E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * u (Real.log ‖y‖ + s) ^ ((P + 1) / 2) := by
            rw [hcan, one_mul]
  exact ⟨hcomp e.a e.β e.P e.p x₀.1 hp0 hx₀.2.1.pos hPp haP,
         hcomp e.b e.γ e.Q e.r x₀.2 hr0 hx₀.2.2.1.pos hQr hbQ⟩

/-- Smoothness and exact first derivative of the dilated Mazur overlap
`s ↦ ∫ z.1^{p/2} * (dilatePair e (exp s) F₀).1^{p/2}` at EVERY `s₀ ∈ ℝ`,
via dominated convergence using `TailsAndChart.LogBound`. -/
theorem mazur_dilate_overlap_hasDerivAt {n : ℕ} (e : Exponents n) {x₀ : TailsAndChart.Fields}
    (hx₀ : x₀ ∈ TailsAndChart.fiber (cylOfExponents e))
    {f : Space n → ℝ} (hf : UnitLp volume e.p f) (hf_nn : ∀ᵐ y, 0 ≤ f y) (s₀ : ℝ) :
    let F₀ := optimizerOfFields e x₀
    let ψ₁ : ℝ → ℝ := fun r => if 0 < r then deriv x₀.1 (Real.log r) / x₀.1 (Real.log r) else 0
    HasDerivAt
      (fun s : ℝ => ∫ y, f y ^ (e.p / 2) *
        (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)))
      (((e.P + 1) / 2) * ∫ y, f y ^ (e.p / 2) *
        (Real.exp s₀ ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s₀ • y) ^ (e.p / 2)) *
        ψ₁ (Real.exp s₀ * ‖y‖)) s₀ := by
  intro F₀ ψ₁
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hid := Riesz.steinWeiss e.admissible
  have hP_pos : 0 < e.P := hid.P_pos
  have hp0 : 0 < e.p := p_pos e
  obtain ⟨hreg1, _, ⟨L, hL_nn, hL_bd⟩, _, _, _, _, _⟩ := fiber_regular_and_energy e hx₀
  obtain ⟨_, hEtot_pos, _, hF₀_unit, hF₀_nn, _, _, _, _⟩ := optimizerOfFields_props e hx₀
  obtain ⟨hEq1, _⟩ := mazur_dilate_fiber_eq e hx₀
  set E_tot := ∫ z : Space n, (physicalPairOfFields e x₀).1 z ^ (e.P + 1)
  let G : ℝ → Space n → ℝ := fun s y =>
    f y ^ (e.p / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2))
  let G' : ℝ → Space n → ℝ := fun s y =>
    f y ^ (e.p / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)) *
      (((e.P + 1) / 2) * ψ₁ (Real.exp s * ‖y‖))
  have hf_half : MemLp (fun y => f y ^ (e.p / 2)) 2 volume := memLp_rpow_half hp0 hf.1 hf_nn
  have hF0_half : MemLp (fun y => F₀.1 y ^ (e.p / 2)) 2 volume :=
    memLp_rpow_half hp0 hF₀_unit.1 (ae_of_all _ fun y => (hF₀_nn y).1)
  have hF0_s_half : ∀ s : ℝ, MemLp (fun y => Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)) 2 volume := by
    intro s
    have hρ := Real.exp_pos s
    have hunit_s := (unit_slots (unitPair_dilate e hρ hF₀_unit)).1
    have h := memLp_rpow_half hp0 hunit_s.1 (ae_of_all _ fun y =>
      mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_nn _).1)
    refine h.ae_eq (ae_of_all _ fun y => ?_)
    simp only [dilatePair]
    rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (hF₀_nn _).1,
      ← Real.rpow_mul hρ.le, show ((n : ℝ) / e.p) * (e.p / 2) = (n : ℝ) / 2 by field_simp [hp0.ne']]
  -- Domination bound on `s ∈ Metric.ball s₀ 1`
  let C : ℝ := ((e.P + 1) / 2) * L * Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1))
  let bound : Space n → ℝ := fun y => C * (|f y ^ (e.p / 2)| * F₀.1 y ^ (e.p / 2))
  have hbound_int : Integrable bound volume :=
    (hf_half.norm.integrable_mul hF0_half).const_mul C
  have hψ₁_meas : Measurable ψ₁ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_deriv _).comp Real.measurable_log).div (x₀.1.continuous.measurable.comp Real.measurable_log))
      measurable_const
  have hF₀_s_eq_bound : ∀ s ∈ Metric.ball s₀ 1, ∀ y : Space n, y ≠ 0 →
      Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2) ≤
        Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) * F₀.1 y ^ (e.p / 2) := by
    intro s hs y hy
    have hs_abs : |s| ≤ |s₀| + 1 := by
      have h1 : |s - s₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
      have h2 := abs_sub_abs_le_abs_sub s s₀
      linarith
    have h0 := hEq1 0 y hy
    simp only [Real.exp_zero, Real.one_rpow, one_mul, one_smul, add_zero] at h0
    rw [hEq1 s y hy, h0]
    have hgr := logBound_growth hL_nn hreg1.pos hreg1.diff hL_bd (Real.log ‖y‖) s
    have hrp := Real.rpow_le_rpow (hreg1.pos _).le hgr (show 0 ≤ (e.P + 1) / 2 by linarith)
    rw [Real.mul_rpow (Real.exp_pos _).le (hreg1.pos _).le, ← Real.exp_mul] at hrp
    have hexp_le : Real.exp (L * |s| * ((e.P + 1) / 2)) ≤ Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) := by
      apply Real.exp_le_exp.mpr
      have : L * |s| * ((e.P + 1) / 2) = ((e.P + 1) / 2) * L * |s| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hs_abs (by positivity)
    have hpre : 0 ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg hEtot_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    calc E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * x₀.1 (Real.log ‖y‖ + s) ^ ((e.P + 1) / 2)
        ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            (Real.exp (L * |s| * ((e.P + 1) / 2)) * x₀.1 (Real.log ‖y‖) ^ ((e.P + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hrp hpre
      _ ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            (Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) * x₀.1 (Real.log ‖y‖) ^ ((e.P + 1) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (hreg1.pos _).le _)) hpre
      _ = Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) *
            (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * x₀.1 (Real.log ‖y‖) ^ ((e.P + 1) / 2)) := by ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') (bound := bound)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s => (hf_half.integrable_mul (hF0_s_half s)).1)
    (hf_half.integrable_mul (hF0_s_half s₀))
    ((hf_half.integrable_mul (hF0_s_half s₀)).1.mul
      ((hψ₁_meas.comp (measurable_const.mul measurable_norm)).const_mul _).aestronglyMeasurable)
    (by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy s hs
      have hψ_bd : |ψ₁ (Real.exp s * ‖y‖)| ≤ L := by
        have hpos_r : 0 < Real.exp s * ‖y‖ := mul_pos (Real.exp_pos s) (norm_pos_iff.mpr hy)
        simp only [ψ₁, hpos_r, ↓reduceIte]
        rw [abs_div, abs_of_pos (hreg1.pos _)]
        exact (div_le_iff₀ (hreg1.pos _)).mpr (hL_bd _)
      have hG'_norm : ‖G' s y‖ =
          |f y ^ (e.p / 2)| * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)) *
            (((e.P + 1) / 2) * |ψ₁ (Real.exp s * ‖y‖)|) := by
        dsimp only [G']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (Real.exp_pos s).le _),
          abs_of_nonneg (Real.rpow_nonneg (hF₀_nn _).1 _),
          abs_of_pos (show 0 < (e.P + 1) / 2 by linarith)]
      rw [hG'_norm]
      dsimp only [bound, C]
      have h1 := hF₀_s_eq_bound s hs y hy
      calc |f y ^ (e.p / 2)| * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)) *
              (((e.P + 1) / 2) * |ψ₁ (Real.exp s * ‖y‖)|)
          ≤ |f y ^ (e.p / 2)| * (Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) * F₀.1 y ^ (e.p / 2)) *
              (((e.P + 1) / 2) * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hψ_bd (by linarith))
              (mul_nonneg (by linarith) (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hF₀_nn y).1 _)))
        _ = ((e.P + 1) / 2) * L * Real.exp (((e.P + 1) / 2) * L * (|s₀| + 1)) *
              (|f y ^ (e.p / 2)| * F₀.1 y ^ (e.p / 2)) := by ring)
    hbound_int
    (by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy s _
      have hcongr : (fun τ => G τ y) = fun τ =>
          f y ^ (e.p / 2) * (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            x₀.1 (Real.log ‖y‖ + τ) ^ ((e.P + 1) / 2)) := by
        ext τ; dsimp only [G]; rw [hEq1 τ y hy]
      rw [hcongr]
      have hinner : HasDerivAt (fun τ => x₀.1 (Real.log ‖y‖ + τ)) (deriv x₀.1 (Real.log ‖y‖ + s)) s := by
        have h1 := (hreg1.diff (Real.log ‖y‖ + s)).hasDerivAt
        have h2 : HasDerivAt (fun τ => Real.log ‖y‖ + τ) 1 s :=
          (hasDerivAt_id s).const_add (Real.log ‖y‖)
        exact (h1.comp s h2).congr_deriv (mul_one _)
      have hpow : HasDerivAt (fun τ => x₀.1 (Real.log ‖y‖ + τ) ^ ((e.P + 1) / 2))
          (((e.P + 1) / 2) * x₀.1 (Real.log ‖y‖ + s) ^ ((e.P + 1) / 2 - 1) *
            deriv x₀.1 (Real.log ‖y‖ + s)) s :=
        (hinner.rpow_const (Or.inl (hreg1.pos _).ne')).congr_deriv (by ring)
      have htot := (hpow.const_mul (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2))).const_mul (f y ^ (e.p / 2))
      refine htot.congr_deriv ?_
      dsimp only [G']
      rw [hEq1 s y hy]
      have hpos_r : 0 < Real.exp s * ‖y‖ := mul_pos (Real.exp_pos s) (norm_pos_iff.mpr hy)
      have hlog_eq : Real.log (Real.exp s * ‖y‖) = Real.log ‖y‖ + s := by
        rw [Real.log_mul (Real.exp_pos s).ne' (norm_pos_iff.mpr hy).ne', Real.log_exp, add_comm]
      simp only [ψ₁, hpos_r, ↓reduceIte, hlog_eq]
      rw [Real.rpow_sub_one (hreg1.pos _).ne']
      field_simp [(hreg1.pos _).ne'])).2
  refine hres.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [G']; ring

/-- Symmetric right-slot version of `mazur_dilate_overlap_hasDerivAt`. -/
theorem mazur_dilate_overlap_hasDerivAt_right {n : ℕ} (e : Exponents n) {x₀ : TailsAndChart.Fields}
    (hx₀ : x₀ ∈ TailsAndChart.fiber (cylOfExponents e))
    {g : Space n → ℝ} (hg : UnitLp volume e.r g) (hg_nn : ∀ᵐ y, 0 ≤ g y) (s₀ : ℝ) :
    let F₀ := optimizerOfFields e x₀
    let ψ₂ : ℝ → ℝ := fun r => if 0 < r then deriv x₀.2 (Real.log r) / x₀.2 (Real.log r) else 0
    HasDerivAt
      (fun s : ℝ => ∫ y, g y ^ (e.r / 2) *
        (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)))
      (((e.Q + 1) / 2) * ∫ y, g y ^ (e.r / 2) *
        (Real.exp s₀ ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s₀ • y) ^ (e.r / 2)) *
        ψ₂ (Real.exp s₀ * ‖y‖)) s₀ := by
  -- Identical proof for the second slot using `hreg2`, `hEq2`, `e.Q`, `e.r`
  intro F₀ ψ₂
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hid := Riesz.steinWeiss e.admissible
  have hQ_pos : 0 < e.Q := hid.Q_pos
  have hr0 : 0 < e.r := r_pos e
  obtain ⟨_, hreg2, _, ⟨L, hL_nn, hL_bd⟩, _, _, _, _⟩ := fiber_regular_and_energy e hx₀
  obtain ⟨_, hEtot_pos, _, hF₀_unit, hF₀_nn, _, _, _, _⟩ := optimizerOfFields_props e hx₀
  obtain ⟨_, hEq2⟩ := mazur_dilate_fiber_eq e hx₀
  set E_tot := ∫ z : Space n, (physicalPairOfFields e x₀).1 z ^ (e.P + 1)
  let G : ℝ → Space n → ℝ := fun s y =>
    g y ^ (e.r / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2))
  let G' : ℝ → Space n → ℝ := fun s y =>
    g y ^ (e.r / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)) *
      (((e.Q + 1) / 2) * ψ₂ (Real.exp s * ‖y‖))
  have hg_half : MemLp (fun y => g y ^ (e.r / 2)) 2 volume := memLp_rpow_half hr0 hg.1 hg_nn
  have hF0_half : MemLp (fun y => F₀.2 y ^ (e.r / 2)) 2 volume :=
    memLp_rpow_half hr0 hF₀_unit.2.1 (ae_of_all _ fun y => (hF₀_nn y).2)
  have hF0_s_half : ∀ s : ℝ, MemLp (fun y => Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)) 2 volume := by
    intro s
    have hρ := Real.exp_pos s
    have hunit_s := (unit_slots (unitPair_dilate e hρ hF₀_unit)).2
    have h := memLp_rpow_half hr0 hunit_s.1 (ae_of_all _ fun y =>
      mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_nn _).2)
    refine h.ae_eq (ae_of_all _ fun y => ?_)
    simp only [dilatePair]
    rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (hF₀_nn _).2,
      ← Real.rpow_mul hρ.le, show ((n : ℝ) / e.r) * (e.r / 2) = (n : ℝ) / 2 by field_simp [hr0.ne']]
  let C : ℝ := ((e.Q + 1) / 2) * L * Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1))
  let bound : Space n → ℝ := fun y => C * (|g y ^ (e.r / 2)| * F₀.2 y ^ (e.r / 2))
  have hbound_int : Integrable bound volume :=
    (hg_half.norm.integrable_mul hF0_half).const_mul C
  have hψ₂_meas : Measurable ψ₂ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_deriv _).comp Real.measurable_log).div (x₀.2.continuous.measurable.comp Real.measurable_log))
      measurable_const
  have hF₀_s_eq_bound : ∀ s ∈ Metric.ball s₀ 1, ∀ y : Space n, y ≠ 0 →
      Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2) ≤
        Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) * F₀.2 y ^ (e.r / 2) := by
    intro s hs y hy
    have hs_abs : |s| ≤ |s₀| + 1 := by
      have h1 : |s - s₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hs
      have h2 := abs_sub_abs_le_abs_sub s s₀
      linarith
    have h0 := hEq2 0 y hy
    simp only [Real.exp_zero, Real.one_rpow, one_mul, one_smul, add_zero] at h0
    rw [hEq2 s y hy, h0]
    have hgr := logBound_growth hL_nn hreg2.pos hreg2.diff hL_bd (Real.log ‖y‖) s
    have hrp := Real.rpow_le_rpow (hreg2.pos _).le hgr (show 0 ≤ (e.Q + 1) / 2 by linarith)
    rw [Real.mul_rpow (Real.exp_pos _).le (hreg2.pos _).le, ← Real.exp_mul] at hrp
    have hexp_le : Real.exp (L * |s| * ((e.Q + 1) / 2)) ≤ Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) := by
      apply Real.exp_le_exp.mpr
      have : L * |s| * ((e.Q + 1) / 2) = ((e.Q + 1) / 2) * L * |s| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hs_abs (by positivity)
    have hpre : 0 ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg hEtot_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    calc E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * x₀.2 (Real.log ‖y‖ + s) ^ ((e.Q + 1) / 2)
        ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            (Real.exp (L * |s| * ((e.Q + 1) / 2)) * x₀.2 (Real.log ‖y‖) ^ ((e.Q + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hrp hpre
      _ ≤ E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            (Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) * x₀.2 (Real.log ‖y‖) ^ ((e.Q + 1) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (hreg2.pos _).le _)) hpre
      _ = Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) *
            (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) * x₀.2 (Real.log ‖y‖) ^ ((e.Q + 1) / 2)) := by ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') (bound := bound)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s => (hg_half.integrable_mul (hF0_s_half s)).1)
    (hg_half.integrable_mul (hF0_s_half s₀))
    ((hg_half.integrable_mul (hF0_s_half s₀)).1.mul
      ((hψ₂_meas.comp (measurable_const.mul measurable_norm)).const_mul _).aestronglyMeasurable)
    (by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy s hs
      have hψ_bd : |ψ₂ (Real.exp s * ‖y‖)| ≤ L := by
        have hpos_r : 0 < Real.exp s * ‖y‖ := mul_pos (Real.exp_pos s) (norm_pos_iff.mpr hy)
        simp only [ψ₂, hpos_r, ↓reduceIte]
        rw [abs_div, abs_of_pos (hreg2.pos _)]
        exact (div_le_iff₀ (hreg2.pos _)).mpr (hL_bd _)
      have hG'_norm : ‖G' s y‖ =
          |g y ^ (e.r / 2)| * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)) *
            (((e.Q + 1) / 2) * |ψ₂ (Real.exp s * ‖y‖)|) := by
        dsimp only [G']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (Real.exp_pos s).le _),
          abs_of_nonneg (Real.rpow_nonneg (hF₀_nn _).2 _),
          abs_of_pos (show 0 < (e.Q + 1) / 2 by linarith)]
      rw [hG'_norm]
      dsimp only [bound, C]
      have h1 := hF₀_s_eq_bound s hs y hy
      calc |g y ^ (e.r / 2)| * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)) *
              (((e.Q + 1) / 2) * |ψ₂ (Real.exp s * ‖y‖)|)
          ≤ |g y ^ (e.r / 2)| * (Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) * F₀.2 y ^ (e.r / 2)) *
              (((e.Q + 1) / 2) * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hψ_bd (by linarith))
              (mul_nonneg (by linarith) (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hF₀_nn y).2 _)))
        _ = ((e.Q + 1) / 2) * L * Real.exp (((e.Q + 1) / 2) * L * (|s₀| + 1)) *
              (|g y ^ (e.r / 2)| * F₀.2 y ^ (e.r / 2)) := by ring)
    hbound_int
    (by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy s _
      have hcongr : (fun τ => G τ y) = fun τ =>
          g y ^ (e.r / 2) * (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2) *
            x₀.2 (Real.log ‖y‖ + τ) ^ ((e.Q + 1) / 2)) := by
        ext τ; dsimp only [G]; rw [hEq2 τ y hy]
      rw [hcongr]
      have hinner : HasDerivAt (fun τ => x₀.2 (Real.log ‖y‖ + τ)) (deriv x₀.2 (Real.log ‖y‖ + s)) s := by
        have h1 := (hreg2.diff (Real.log ‖y‖ + s)).hasDerivAt
        have h2 : HasDerivAt (fun τ => Real.log ‖y‖ + τ) 1 s :=
          (hasDerivAt_id s).const_add (Real.log ‖y‖)
        exact (h1.comp s h2).congr_deriv (mul_one _)
      have hpow : HasDerivAt (fun τ => x₀.2 (Real.log ‖y‖ + τ) ^ ((e.Q + 1) / 2))
          (((e.Q + 1) / 2) * x₀.2 (Real.log ‖y‖ + s) ^ ((e.Q + 1) / 2 - 1) *
            deriv x₀.2 (Real.log ‖y‖ + s)) s :=
        (hinner.rpow_const (Or.inl (hreg2.pos _).ne')).congr_deriv (by ring)
      have htot := (hpow.const_mul (E_tot ^ (-(1 / 2 : ℝ)) * ‖y‖ ^ (-(n : ℝ) / 2))).const_mul (g y ^ (e.r / 2))
      refine htot.congr_deriv ?_
      dsimp only [G']
      rw [hEq2 s y hy]
      have hpos_r : 0 < Real.exp s * ‖y‖ := mul_pos (Real.exp_pos s) (norm_pos_iff.mpr hy)
      have hlog_eq : Real.log (Real.exp s * ‖y‖) = Real.log ‖y‖ + s := by
        rw [Real.log_mul (Real.exp_pos s).ne' (norm_pos_iff.mpr hy).ne', Real.log_exp, add_comm]
      simp only [ψ₂, hpos_r, ↓reduceIte, hlog_eq]
      rw [Real.rpow_sub_one (hreg2.pos _).ne']
      field_simp [(hreg2.pos _).ne'])).2
  refine hres.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [G']; ring

theorem mazurCost_dilate {n : ℕ} (e : Exponents n) {ρ : ℝ} (hρ : 0 < ρ) (z F : Pair n) :
    mazurCost volume e.p e.r (dilatePair e ρ z).1 (dilatePair e ρ z).2 (dilatePair e ρ F) =
      mazurCost volume e.p e.r z.1 z.2 F := by
  have hslot : ∀ (q : ℝ) (f g : Space n → ℝ), 0 < q →
      mazurDistSq volume q (fun x => ρ ^ ((n : ℝ) / q) * f (ρ • x))
        (fun x => ρ ^ ((n : ℝ) / q) * g (ρ • x)) = mazurDistSq volume q f g := by
    intro q f g hq
    unfold mazurDistSq
    have hpt : ∀ x, ‖mazur q (ρ ^ ((n : ℝ) / q) * f (ρ • x)) -
          mazur q (ρ ^ ((n : ℝ) / q) * g (ρ • x))‖ ^ 2 =
        ρ ^ (n : ℝ) * ‖mazur q (f (ρ • x)) - mazur q (g (ρ • x))‖ ^ 2 := fun x => by
      have hsmul : ∀ t : ℝ, mazur q (ρ ^ ((n : ℝ) / q) * t) = ρ ^ ((n : ℝ) / 2) * mazur q t := fun t => by
        unfold mazur Stability.radial
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hρ _), Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (abs_nonneg _),
          ← Real.rpow_mul hρ.le]
        have hexp : ((n : ℝ) / q) * (q / 2 - 1) + (n : ℝ) / q = (n : ℝ) / 2 := by
          field_simp [hq.ne']; ring
        calc ρ ^ ((n : ℝ) / q * (q / 2 - 1)) * |t| ^ (q / 2 - 1) * (ρ ^ ((n : ℝ) / q) * t)
            = (ρ ^ ((n : ℝ) / q * (q / 2 - 1)) * ρ ^ ((n : ℝ) / q)) * (|t| ^ (q / 2 - 1) * t) := by ring
          _ = ρ ^ ((n : ℝ) / 2) * (|t| ^ (q / 2 - 1) * t) := by rw [← Real.rpow_add hρ, hexp]
      rw [hsmul, hsmul, ← mul_sub, norm_mul, mul_pow, Real.norm_of_nonneg (Real.rpow_pos_of_pos hρ _).le,
        ← Real.rpow_two, ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ two_ne_zero]
    simp_rw [hpt]
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
      (fun y => ‖mazur q (f y) - mazur q (g y)‖ ^ 2) ρ, hdim, smul_eq_mul, ← Real.rpow_natCast,
      ← mul_assoc, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
  exact congrArg₂ (· + ·) (hslot e.p z.1 F.1 (p_pos e)) (hslot e.r z.2 F.2 (r_pos e))

/-- **Dilation Invariance of `distanceSq e z`:** `distanceSq e (dilatePair e ρ z) = distanceSq e z`. -/
theorem distanceSq_dilate {n : ℕ} (e : Exponents n) {ρ : ℝ} (hρ : 0 < ρ) (z : Pair n) :
    distanceSq e (dilatePair e ρ z) = distanceSq e z := by
  have hcost_dil := mazurCost_dilate e hρ z
  have hopt_dil : ∀ {σ : ℝ} (hσ : 0 < σ) {F : Pair n}, F ∈ optimizers e → dilatePair e σ F ∈ optimizers e := by
    intro σ hσ F hF
    refine ⟨unitPair_dilate e hσ hF.1, ?_, ?_⟩
    · have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) hσ.ne'
      filter_upwards [hqmp.ae hF.2.1] with x hx
      exact ⟨mul_nonneg (Real.rpow_nonneg hσ.le _) hx.1, mul_nonneg (Real.rpow_nonneg hσ.le _) hx.2⟩
    · intro g hg
      rw [pairing_dilate e hσ]
      exact hF.2.2 g hg
  have hcancel : ∀ F : Pair n, dilatePair e ρ (dilatePair e ρ⁻¹ F) = F := fun F => by
    ext x <;> simp only [dilatePair, inv_smul_smul₀ hρ.ne', ← mul_assoc,
      Real.inv_rpow hρ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne', one_mul]
  apply le_antisymm
  · refine (mazur_glb e z).2 ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [← hcost_dil F]
    exact (mazur_glb e (dilatePair e ρ z)).1 (mem_image_of_mem _ (hopt_dil hρ hF))
  · refine (mazur_glb e (dilatePair e ρ z)).2 ?_
    rintro _ ⟨F, hF, rfl⟩
    have hF' := hopt_dil (inv_pos.mpr hρ) hF
    have heq := hcost_dil (dilatePair e ρ⁻¹ F)
    rw [hcancel F] at heq
    rw [heq]
    exact (mazur_glb e z).1 (mem_image_of_mem _ hF')

/-- **Existence & First-Order Stationarity of Optimal Dilation on `RadialUnit e`:**
For any `z ∈ RadialUnit e` with `distanceSq e z < 4`, there exists a dilated copy `zStar = dilatePair e ρ z`
in `RadialUnit e` with the SAME `deficit` and `distanceSq`, achieving `mazurCost zStar F₀ = distanceSq e zStar`,
and satisfying the exact first-order dilation orthogonality condition:
`(e.P + 1) * ∫ (zStar.1^{p/2} * F₀.1^{p/2} * ψ₁(‖·‖)) + (e.Q + 1) * ∫ (zStar.2^{r/2} * F₀.2^{r/2} * ψ₂(‖·‖)) = 0`. -/
theorem exists_stationary_dilation_of_radial {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    {x₀ : TailsAndChart.Fields} (hx₀ : x₀ ∈ TailsAndChart.fiber (cylOfExponents e))
    (hF₀_ext : e.extremal (optimizerOfFields e x₀))
    {z : Pair n} (hz : RadialUnit e z) (hsmall : distanceSq e z < 4) :
    let F₀ := optimizerOfFields e x₀
    let ψ₁ : ℝ → ℝ := fun r => if 0 < r then deriv x₀.1 (Real.log r) / x₀.1 (Real.log r) else 0
    let ψ₂ : ℝ → ℝ := fun r => if 0 < r then deriv x₀.2 (Real.log r) / x₀.2 (Real.log r) else 0
    ∃ zStar : Pair n, RadialUnit e zStar ∧ deficit e zStar = deficit e z ∧ distanceSq e zStar = distanceSq e z ∧
      mazurCost volume e.p e.r zStar.1 zStar.2 F₀ = distanceSq e zStar ∧
      (e.P + 1) * (∫ y, zStar.1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖) +
      (e.Q + 1) * (∫ y, zStar.2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖) = 0 := by
  intro F₀ ψ₁ ψ₂
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hF₀_rad := radialUnit_optimizerOfFields e hx₀
  obtain ⟨_, _, _, hF₀_unit, hF₀_nn, _, _, _, _⟩ := optimizerOfFields_props e hx₀
  -- Express `Φ(s) := mazurCost z (dilatePair e (exp s) F₀) = 4 - 2 (I₁(s) + I₂(s))`
  let I₁ : ℝ → ℝ := fun s => ∫ y, z.1 y ^ (e.p / 2) *
    (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2))
  let I₂ : ℝ → ℝ := fun s => ∫ y, z.2 y ^ (e.r / 2) *
    (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2))
  let Φ : ℝ → ℝ := fun s => mazurCost volume e.p e.r z.1 z.2 (dilatePair e (Real.exp s) F₀)
  have hΦ_eq : ∀ s : ℝ, Φ s = 4 - 2 * (I₁ s + I₂ s) := fun s => by
    have hρ := Real.exp_pos s
    have hunit_s := unitPair_dilate e hρ hF₀_unit
    have hslot : ∀ (q : ℝ) (u v : Space n → ℝ), 0 < q → UnitLp volume q u → UnitLp volume q v →
        (∀ y, 0 ≤ u y) → (∀ y, 0 ≤ v y) →
        mazurDistSq volume q u v = 2 - 2 * ∫ y, u y ^ (q / 2) * v y ^ (q / 2) := by
      intro q u v hq hu hv hun hvn
      have hu2 : MemLp (fun y => u y ^ (q / 2)) 2 volume := memLp_rpow_half hq hu.1 (ae_of_all _ hun)
      have hv2 : MemLp (fun y => v y ^ (q / 2)) 2 volume := memLp_rpow_half hq hv.1 (ae_of_all _ hvn)
      have hsq1 : (∫ y, (u y ^ (q / 2)) ^ 2) = 1 := by
        have h := hu.2; unfold Stability.moment at h
        refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
        rw [Real.norm_eq_abs, abs_of_nonneg (hun y), ← Real.rpow_two, ← Real.rpow_mul (hun y),
          div_mul_cancel₀ _ two_ne_zero]
      have hsq2 : (∫ y, (v y ^ (q / 2)) ^ 2) = 1 := by
        have h := hv.2; unfold Stability.moment at h
        refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
        rw [Real.norm_eq_abs, abs_of_nonneg (hvn y), ← Real.rpow_two, ← Real.rpow_mul (hvn y),
          div_mul_cancel₀ _ two_ne_zero]
      unfold mazurDistSq
      have hrew : (fun y => ‖mazur q (u y) - mazur q (v y)‖ ^ 2) =
          fun y => ((u y ^ (q / 2)) ^ 2 + (v y ^ (q / 2)) ^ 2) - 2 * (u y ^ (q / 2) * v y ^ (q / 2)) := by
        ext y; rw [mazur_nonnegative (hun y) hq, mazur_nonnegative (hvn y) hq, Real.norm_eq_abs, sq_abs]; ring
      have hadd_sq : Integrable (fun y => (u y ^ (q / 2)) ^ 2 + (v y ^ (q / 2)) ^ 2) volume :=
        hu2.integrable_sq.add hv2.integrable_sq
      have hmul_uv : Integrable (fun y => u y ^ (q / 2) * v y ^ (q / 2)) volume :=
        hu2.integrable_mul hv2
      rw [hrew, integral_sub hadd_sq (hmul_uv.const_mul 2),
        integral_add hu2.integrable_sq hv2.integrable_sq, integral_const_mul, hsq1, hsq2]
      ring
    have h1 := hslot e.p z.1 (dilatePair e (Real.exp s) F₀).1 hp0
      (unit_slots hz.1).1 (unit_slots hunit_s).1 hz.2.1.1
      (fun y => mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_nn _).1)
    have h2 := hslot e.r z.2 (dilatePair e (Real.exp s) F₀).2 hr0
      (unit_slots hz.1).2 (unit_slots hunit_s).2 hz.2.2.1
      (fun y => mul_nonneg (Real.rpow_nonneg hρ.le _) (hF₀_nn _).2)
    have hI1_eq : (∫ y, z.1 y ^ (e.p / 2) * (dilatePair e (Real.exp s) F₀).1 y ^ (e.p / 2)) = I₁ s := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [dilatePair]
      rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (hF₀_nn _).1,
        ← Real.rpow_mul hρ.le, show ((n : ℝ) / e.p) * (e.p / 2) = (n : ℝ) / 2 by field_simp [hp0.ne']]
    have hI2_eq : (∫ y, z.2 y ^ (e.r / 2) * (dilatePair e (Real.exp s) F₀).2 y ^ (e.r / 2)) = I₂ s := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [dilatePair]
      rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (hF₀_nn _).2,
        ← Real.rpow_mul hρ.le, show ((n : ℝ) / e.r) * (e.r / 2) = (n : ℝ) / 2 by field_simp [hr0.ne']]
    dsimp only [Φ, mazurCost]
    rw [h1, h2, hI1_eq, hI2_eq]; ring
  -- `Φ` is differentiable (hence continuous) on all of `ℝ`
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hd1 := mazur_dilate_overlap_hasDerivAt e hx₀ (unit_slots hz.1).1 (ae_of_all _ hz.2.1.1) s₀
    have hd2 := mazur_dilate_overlap_hasDerivAt_right e hx₀ (unit_slots hz.1).2 (ae_of_all _ hz.2.2.1) s₀
    have hdΦ : DifferentiableAt ℝ Φ s₀ := by
      have heq : Φ = fun s => 4 - 2 * (I₁ s + I₂ s) := funext hΦ_eq
      rw [heq]
      exact (((hd1.add hd2).const_mul 2).const_sub 4).differentiableAt
    exact hdΦ.continuousAt
  -- `Φ(s) → 4` as `s → ±∞`
  have hΦ_top : Tendsto Φ atTop (𝓝 4) := by
    have hz1 : MemLp (fun y => z.1 y ^ (e.p / 2)) 2 volume :=
      memLp_rpow_half hp0 (unit_slots hz.1).1.1 (ae_of_all _ hz.2.1.1)
    have hF1 : MemLp (fun y => F₀.1 y ^ (e.p / 2)) 2 volume :=
      memLp_rpow_half hp0 hF₀_unit.1 (ae_of_all _ fun y => (hF₀_nn y).1)
    have hz2 : MemLp (fun y => z.2 y ^ (e.r / 2)) 2 volume :=
      memLp_rpow_half hr0 (unit_slots hz.1).2.1 (ae_of_all _ hz.2.2.1)
    have hF2 : MemLp (fun y => F₀.2 y ^ (e.r / 2)) 2 volume :=
      memLp_rpow_half hr0 hF₀_unit.2.1 (ae_of_all _ fun y => (hF₀_nn y).2)
    have h1 := (dilate_L2_inner_tendsto_zero hz1 hF1).1
    have h2 := (dilate_L2_inner_tendsto_zero hz2 hF2).1
    have hlim := ((h1.add h2).const_mul 2).const_sub 4
    simp only [add_zero, mul_zero, sub_zero] at hlim
    exact hlim.congr fun s => (hΦ_eq s).symm
  have hΦ_bot : Tendsto Φ atBot (𝓝 4) := by
    have hz1 : MemLp (fun y => z.1 y ^ (e.p / 2)) 2 volume :=
      memLp_rpow_half hp0 (unit_slots hz.1).1.1 (ae_of_all _ hz.2.1.1)
    have hF1 : MemLp (fun y => F₀.1 y ^ (e.p / 2)) 2 volume :=
      memLp_rpow_half hp0 hF₀_unit.1 (ae_of_all _ fun y => (hF₀_nn y).1)
    have hz2 : MemLp (fun y => z.2 y ^ (e.r / 2)) 2 volume :=
      memLp_rpow_half hr0 (unit_slots hz.1).2.1 (ae_of_all _ hz.2.2.1)
    have hF2 : MemLp (fun y => F₀.2 y ^ (e.r / 2)) 2 volume :=
      memLp_rpow_half hr0 hF₀_unit.2.1 (ae_of_all _ fun y => (hF₀_nn y).2)
    have h1 := (dilate_L2_inner_tendsto_zero hz1 hF1).2
    have h2 := (dilate_L2_inner_tendsto_zero hz2 hF2).2
    have hlim := ((h1.add h2).const_mul 2).const_sub 4
    simp only [add_zero, mul_zero, sub_zero] at hlim
    exact hlim.congr fun s => (hΦ_eq s).symm
  -- Attainment of global minimum of `Φ` on `ℝ`
  have hinf_eq : distanceSq e z = sInf (Set.range Φ) :=
    distanceSq_eq_inf_dilate_of_radial e ho hx₀ hF₀_ext hz
  set M := (distanceSq e z + 4) / 2
  have hM_lt : M < 4 := by dsimp only [M]; linarith
  have hM_gt : distanceSq e z < M := by dsimp only [M]; linarith
  obtain ⟨R₁, hR₁⟩ := (eventually_atTop.mp (hΦ_top.eventually (lt_mem_nhds hM_lt)))
  obtain ⟨R₂, hR₂⟩ := (eventually_atBot.mp (hΦ_bot.eventually (lt_mem_nhds hM_lt)))
  -- Pick some `s₁` with `Φ s₁ < M`
  obtain ⟨s₁, hs₁_lt⟩ : ∃ s₁ : ℝ, Φ s₁ < M := by
    have hbdd : BddBelow (Set.range Φ) := ⟨0, by rintro _ ⟨s, rfl⟩; exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)⟩
    rw [hinf_eq] at hM_gt
    obtain ⟨_, ⟨s₁, rfl⟩, hs₁⟩ := exists_lt_of_csInf_lt ⟨_, mem_range_self 0⟩ hM_gt
    exact ⟨s₁, hs₁⟩
  set R := max (max |R₁| |R₂|) |s₁|
  have hne_Icc : (Icc (-R) R).Nonempty := ⟨0, by constructor <;> linarith [abs_nonneg s₁, le_max_right (max |R₁| |R₂|) |s₁|]⟩
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hΦ_cont.continuousOn
  have hsStar_global : IsMinOn Φ univ sStar := by
    intro s _
    by_cases hs_in : s ∈ Icc (-R) R
    · exact hsStar_min hs_in
    · have hs₁_in : s₁ ∈ Icc (-R) R := by
        have h1 : |s₁| ≤ R := le_max_right _ _
        exact abs_le.mp h1
      have hle_M : Φ sStar ≤ M := (hsStar_min hs₁_in).trans hs₁_lt.le
      simp only [mem_Icc, not_and_or, not_le] at hs_in
      rcases hs_in with hlt | hgt
      · have hle2 : s ≤ R₂ := by
          have : -R ≤ -|R₂| := neg_le_neg ((le_max_right |R₁| |R₂|).trans (le_max_left _ _))
          linarith [neg_abs_le R₂]
        exact hle_M.trans (hR₂ s hle2).le
      · have hge1 : R₁ ≤ s := by
          have : |R₁| ≤ R := (le_max_left |R₁| |R₂|).trans (le_max_left _ _)
          linarith [le_abs_self R₁]
        exact hle_M.trans (hR₁ s hge1).le
  have hsStar_val : Φ sStar = distanceSq e z := by
    rw [hinf_eq]
    have hbdd : BddBelow (Set.range Φ) := ⟨0, by rintro _ ⟨s, rfl⟩; exact add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)⟩
    exact le_antisymm (le_csInf ⟨_, mem_range_self 0⟩ (by rintro _ ⟨s, rfl⟩; exact hsStar_global (mem_univ s)))
      (csInf_le hbdd (mem_range_self sStar))
  -- Rescale `z` by `exp (-sStar)` so the minimum sits at `s = 0`!
  let ρ := Real.exp (-sStar)
  have hρ : 0 < ρ := Real.exp_pos _
  let zStar := dilatePair e ρ z
  have hzStar_rad : RadialUnit e zStar := by
    refine ⟨unitPair_dilate e hρ hz.1, ?_, ?_⟩
    · refine ⟨fun y => mul_nonneg (Real.rpow_nonneg hρ.le _) (hz.2.1.1 _),
        fun y w hy hyw => mul_le_mul_of_nonneg_left
          (hz.2.1.2 _ _ (smul_ne_zero hρ.ne' hy) (by
            rw [norm_smul, norm_smul]; exact mul_le_mul_of_nonneg_left hyw (norm_nonneg _)))
          (Real.rpow_nonneg hρ.le _)⟩
    · refine ⟨fun y => mul_nonneg (Real.rpow_nonneg hρ.le _) (hz.2.2.1 _),
        fun y w hy hyw => mul_le_mul_of_nonneg_left
          (hz.2.2.2 _ _ (smul_ne_zero hρ.ne' hy) (by
            rw [norm_smul, norm_smul]; exact mul_le_mul_of_nonneg_left hyw (norm_nonneg _)))
          (Real.rpow_nonneg hρ.le _)⟩
  have hdef_eq : deficit e zStar = deficit e z := by
    unfold deficit; rw [pairing_dilate e hρ]
  have hdist_eq : distanceSq e zStar = distanceSq e z := distanceSq_dilate e hρ z
  -- Shift invariance: `mazurCost zStar (dilatePair e (exp s) F₀) = Φ (s + sStar)`
  have hshift : ∀ s : ℝ, mazurCost volume e.p e.r zStar.1 zStar.2 (dilatePair e (Real.exp s) F₀) =
      Φ (s + sStar) := fun s => by
    have hcomp_dil : dilatePair e (Real.exp sStar) (dilatePair e (Real.exp s) F₀) =
        dilatePair e (Real.exp (s + sStar)) F₀ := by
      ext y
      · simp only [dilatePair, smul_smul, ← mul_assoc, ← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_add, add_comm sStar s]
      · simp only [dilatePair, smul_smul, ← mul_assoc, ← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_add, add_comm sStar s]
    have hcancel_z : dilatePair e (Real.exp sStar) zStar = z := by
      ext y <;> simp only [zStar, ρ, dilatePair, smul_smul, ← mul_assoc,
        ← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add,
        neg_add_cancel, add_neg_cancel, Real.exp_zero, Real.one_rpow, one_mul, one_smul]
    have hcost_inv : ∀ (F : Pair n),
        mazurCost volume e.p e.r (dilatePair e (Real.exp sStar) zStar).1 (dilatePair e (Real.exp sStar) zStar).2
          (dilatePair e (Real.exp sStar) F) = mazurCost volume e.p e.r zStar.1 zStar.2 F := by
      intro F
      have hslot : ∀ (q : ℝ) (f g : Space n → ℝ), 0 < q →
          mazurDistSq volume q (fun x => Real.exp sStar ^ ((n : ℝ) / q) * f (Real.exp sStar • x))
            (fun x => Real.exp sStar ^ ((n : ℝ) / q) * g (Real.exp sStar • x)) = mazurDistSq volume q f g := by
        intro q f g hq
        have hσ := Real.exp_pos sStar
        unfold mazurDistSq
        have hpt : ∀ x, ‖mazur q (Real.exp sStar ^ ((n : ℝ) / q) * f (Real.exp sStar • x)) -
              mazur q (Real.exp sStar ^ ((n : ℝ) / q) * g (Real.exp sStar • x))‖ ^ 2 =
            Real.exp sStar ^ (n : ℝ) * ‖mazur q (f (Real.exp sStar • x)) - mazur q (g (Real.exp sStar • x))‖ ^ 2 := fun x => by
          have hsmul : ∀ t : ℝ, mazur q (Real.exp sStar ^ ((n : ℝ) / q) * t) =
              Real.exp sStar ^ ((n : ℝ) / 2) * mazur q t := fun t => by
            unfold mazur Stability.radial
            simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hσ _), Real.mul_rpow (Real.rpow_pos_of_pos hσ _).le (abs_nonneg _),
              ← Real.rpow_mul hσ.le]
            have hexp : ((n : ℝ) / q) * (q / 2 - 1) + (n : ℝ) / q = (n : ℝ) / 2 := by
              field_simp [hq.ne']; ring
            calc Real.exp sStar ^ ((n : ℝ) / q * (q / 2 - 1)) * |t| ^ (q / 2 - 1) * (Real.exp sStar ^ ((n : ℝ) / q) * t)
                = (Real.exp sStar ^ ((n : ℝ) / q * (q / 2 - 1)) * Real.exp sStar ^ ((n : ℝ) / q)) * (|t| ^ (q / 2 - 1) * t) := by ring
              _ = Real.exp sStar ^ ((n : ℝ) / 2) * (|t| ^ (q / 2 - 1) * t) := by rw [← Real.rpow_add hσ, hexp]
          rw [hsmul, hsmul, ← mul_sub, norm_mul, mul_pow, Real.norm_of_nonneg (Real.rpow_pos_of_pos hσ _).le,
            ← Real.rpow_two, ← Real.rpow_mul hσ.le, div_mul_cancel₀ _ two_ne_zero]
        simp_rw [hpt]
        have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
        rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (hR := hσ.le) volume
          (fun y => ‖mazur q (f y) - mazur q (g y)‖ ^ 2) (Real.exp sStar), hdim, smul_eq_mul,
          ← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ,
          add_neg_cancel, Real.rpow_zero, one_mul]
      exact congrArg₂ (· + ·) (hslot e.p zStar.1 F.1 hp0) (hslot e.r zStar.2 F.2 hr0)
    rw [← hcost_inv (dilatePair e (Real.exp s) F₀), hcancel_z, hcomp_dil]
  have hat0 : mazurCost volume e.p e.r zStar.1 zStar.2 F₀ = distanceSq e zStar := by
    have h0 := hshift 0
    have hF0_eq : dilatePair e (Real.exp 0) F₀ = F₀ := by
      ext y <;> simp only [dilatePair, Real.exp_zero, Real.one_rpow, one_mul, one_smul]
    rw [hF0_eq, zero_add, hsStar_val] at h0
    rw [h0, hdist_eq]
  -- Stationarity at `s = 0` for `Ψ(s) := mazurCost zStar (dilatePair e (exp s) F₀)`
  let Ψ : ℝ → ℝ := fun s => mazurCost volume e.p e.r zStar.1 zStar.2 (dilatePair e (Real.exp s) F₀)
  have hΨ_min : IsLocalMin Ψ 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    show Ψ 0 ≤ Ψ s
    rw [show Ψ 0 = Φ (0 + sStar) from hshift 0, show Ψ s = Φ (s + sStar) from hshift s, zero_add]
    exact hsStar_global (mem_univ _)
  -- Compute `HasDerivAt Ψ _ 0` via `mazur_dilate_overlap_hasDerivAt`
  have hΨ_eq : ∀ s : ℝ, Ψ s = 4 - 2 *
      ((∫ y, zStar.1 y ^ (e.p / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2))) +
       (∫ y, zStar.2 y ^ (e.r / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)))) := by
    intro s
    have hσ := Real.exp_pos s
    have hunit_s := unitPair_dilate e hσ hF₀_unit
    have hslot : ∀ (q : ℝ) (u v : Space n → ℝ), 0 < q → UnitLp volume q u → UnitLp volume q v →
        (∀ y, 0 ≤ u y) → (∀ y, 0 ≤ v y) →
        mazurDistSq volume q u v = 2 - 2 * ∫ y, u y ^ (q / 2) * v y ^ (q / 2) := by
      intro q u v hq hu hv hun hvn
      have hu2 : MemLp (fun y => u y ^ (q / 2)) 2 volume := memLp_rpow_half hq hu.1 (ae_of_all _ hun)
      have hv2 : MemLp (fun y => v y ^ (q / 2)) 2 volume := memLp_rpow_half hq hv.1 (ae_of_all _ hvn)
      have hsq1 : (∫ y, (u y ^ (q / 2)) ^ 2) = 1 := by
        have h := hu.2; unfold Stability.moment at h
        refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
        rw [Real.norm_eq_abs, abs_of_nonneg (hun y), ← Real.rpow_two, ← Real.rpow_mul (hun y),
          div_mul_cancel₀ _ two_ne_zero]
      have hsq2 : (∫ y, (v y ^ (q / 2)) ^ 2) = 1 := by
        have h := hv.2; unfold Stability.moment at h
        refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
        rw [Real.norm_eq_abs, abs_of_nonneg (hvn y), ← Real.rpow_two, ← Real.rpow_mul (hvn y),
          div_mul_cancel₀ _ two_ne_zero]
      unfold mazurDistSq
      have hrew : (fun y => ‖mazur q (u y) - mazur q (v y)‖ ^ 2) =
          fun y => ((u y ^ (q / 2)) ^ 2 + (v y ^ (q / 2)) ^ 2) - 2 * (u y ^ (q / 2) * v y ^ (q / 2)) := by
        ext y; rw [mazur_nonnegative (hun y) hq, mazur_nonnegative (hvn y) hq, Real.norm_eq_abs, sq_abs]; ring
      have hadd_sq : Integrable (fun y => (u y ^ (q / 2)) ^ 2 + (v y ^ (q / 2)) ^ 2) volume :=
        hu2.integrable_sq.add hv2.integrable_sq
      have hmul_uv : Integrable (fun y => u y ^ (q / 2) * v y ^ (q / 2)) volume :=
        hu2.integrable_mul hv2
      rw [hrew, integral_sub hadd_sq (hmul_uv.const_mul 2),
        integral_add hu2.integrable_sq hv2.integrable_sq, integral_const_mul, hsq1, hsq2]
      ring
    have h1 := hslot e.p zStar.1 (dilatePair e (Real.exp s) F₀).1 hp0
      (unit_slots hzStar_rad.1).1 (unit_slots hunit_s).1 hzStar_rad.2.1.1
      (fun y => mul_nonneg (Real.rpow_nonneg hσ.le _) (hF₀_nn _).1)
    have h2 := hslot e.r zStar.2 (dilatePair e (Real.exp s) F₀).2 hr0
      (unit_slots hzStar_rad.1).2 (unit_slots hunit_s).2 hzStar_rad.2.2.1
      (fun y => mul_nonneg (Real.rpow_nonneg hσ.le _) (hF₀_nn _).2)
    have hI1 : (∫ y, zStar.1 y ^ (e.p / 2) * (dilatePair e (Real.exp s) F₀).1 y ^ (e.p / 2)) =
        ∫ y, zStar.1 y ^ (e.p / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2)) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [dilatePair]
      rw [Real.mul_rpow (Real.rpow_nonneg hσ.le _) (hF₀_nn _).1,
        ← Real.rpow_mul hσ.le, show ((n : ℝ) / e.p) * (e.p / 2) = (n : ℝ) / 2 by field_simp [hp0.ne']]
    have hI2 : (∫ y, zStar.2 y ^ (e.r / 2) * (dilatePair e (Real.exp s) F₀).2 y ^ (e.r / 2)) =
        ∫ y, zStar.2 y ^ (e.r / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [dilatePair]
      rw [Real.mul_rpow (Real.rpow_nonneg hσ.le _) (hF₀_nn _).2,
        ← Real.rpow_mul hσ.le, show ((n : ℝ) / e.r) * (e.r / 2) = (n : ℝ) / 2 by field_simp [hr0.ne']]
    dsimp only [Ψ, mazurCost]
    rw [h1, h2, hI1, hI2]; ring
  have hd1 := mazur_dilate_overlap_hasDerivAt e hx₀ (unit_slots hzStar_rad.1).1 (ae_of_all _ hzStar_rad.2.1.1) 0
  have hd2 := mazur_dilate_overlap_hasDerivAt_right e hx₀ (unit_slots hzStar_rad.1).2 (ae_of_all _ hzStar_rad.2.2.1) 0
  simp only [Real.exp_zero, Real.one_rpow, one_mul, one_smul] at hd1 hd2
  have hdΨ : HasDerivAt Ψ
      (-(2 * (((e.P + 1) / 2) * (∫ y, zStar.1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖) +
              ((e.Q + 1) / 2) * (∫ y, zStar.2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖)))) 0 := by
    have heq : Ψ = fun s => 4 - 2 *
        ((∫ y, zStar.1 y ^ (e.p / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.1 (Real.exp s • y) ^ (e.p / 2))) +
         (∫ y, zStar.2 y ^ (e.r / 2) * (Real.exp s ^ ((n : ℝ) / 2) * F₀.2 (Real.exp s • y) ^ (e.r / 2)))) :=
      funext hΨ_eq
    rw [heq]
    exact ((hd1.add hd2).const_mul 2).const_sub 4
  have hzero := hΨ_min.hasDerivAt_eq_zero hdΨ
  refine ⟨zStar, hzStar_rad, hdef_eq, hdist_eq, hat0, ?_⟩
  linarith

end DilationStationarity

/-! ## Section 4: Physical Deficit Identity, Radial Coupling & Two-Slot Linearization -/

section RadialCouplingAndLinearization

/-- Polar-log lift for `optimizerOfFields e x`: `F₀.1^p dx` pushes forward by `‖·‖` to `D.μ`,
and `F₀.2^r dy` pushes forward by `‖·‖` to `D.ν` (the total energy `E_tot` cancels identically!). -/
theorem radialLaw_lift_optimizer {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1)) :
    let F₀ := optimizerOfFields e x
    (∀ (g : ℝ → ℝ), Measurable g →
      (∫ y : Space n, g ‖y‖ * F₀.1 y ^ e.p) = ∫ r, g r ∂D.μ) ∧
    (∀ (g : ℝ → ℝ), Measurable g →
      (∫ y : Space n, g ‖y‖ * F₀.2 y ^ e.r) = ∫ s, g s ∂D.ν) := by
  intro F₀
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hp1 : 0 < e.p - 1 := sub_pos.mpr (p_gt_one e)
  have hr1 : 0 < e.r - 1 := sub_pos.mpr (r_gt_one e)
  obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props e hx
  obtain ⟨hlift1, hlift2⟩ := radialLaw_lift_integral e hx D hD hM_eq
  set U := (physicalPairOfFields e x).1
  set V := (physicalPairOfFields e x).2
  set E_tot := ∫ z : Space n, U z ^ (e.P + 1)
  have hPp : e.P * e.p = e.P + 1 := by unfold Exponents.P; field_simp [hp1.ne']; ring
  have hQr : e.Q * e.r = e.Q + 1 := by unfold Exponents.Q; field_simp [hr1.ne']; ring
  have hF1_pow : ∀ y : Space n, y ≠ 0 → F₀.1 y ^ e.p = E_tot⁻¹ * U y ^ (e.P + 1) := fun y hy => by
    have hU_pos : 0 < U y := physical_unroll_pos hx.2.1.pos (norm_pos_iff.mpr hy)
    dsimp only [F₀, optimizerOfFields]
    rw [Real.mul_rpow (Real.rpow_nonneg hEtot_pos.le _) (Real.rpow_nonneg hU_pos.le _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul hU_pos.le, hPp,
      show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
  have hF2_pow : ∀ y : Space n, y ≠ 0 → F₀.2 y ^ e.r = E_tot⁻¹ * V y ^ (e.Q + 1) := fun y hy => by
    have hV_pos : 0 < V y := physical_unroll_pos hx.2.2.1.pos (norm_pos_iff.mpr hy)
    dsimp only [F₀, optimizerOfFields]
    rw [Real.mul_rpow (Real.rpow_nonneg hEtot_pos.le _) (Real.rpow_nonneg hV_pos.le _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul hV_pos.le, hQr,
      show -(1 / e.r) * e.r = -1 by field_simp [hr0.ne'], Real.rpow_neg_one]
  constructor
  · intro g hg
    have hae : (fun y : Space n => g ‖y‖ * F₀.1 y ^ e.p) =ᵐ[volume]
        fun y => E_tot⁻¹ * (g ‖y‖ * U y ^ (e.P + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hF1_pow y hy]; ring
    rw [integral_congr_ae hae, integral_const_mul, hlift1 g hg, inv_mul_cancel_left₀ hEtot_pos.ne']
  · intro g hg
    have hae : (fun y : Space n => g ‖y‖ * F₀.2 y ^ e.r) =ᵐ[volume]
        fun y => E_tot⁻¹ * (g ‖y‖ * V y ^ (e.Q + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hF2_pow y hy]; ring
    rw [integral_congr_ae hae, integral_const_mul, hlift2 g hg, inv_mul_cancel_left₀ hEtot_pos.ne']

/-- **Exact Bilinear Representation on `Riesz.L2 D.μ × Riesz.L2 D.ν`:**
For any measurable radial `h, k : ℝ → ℝ` with `u ∈ L²(D.μ)` (`u =ᵐ h`) and `v ∈ L²(D.ν)` (`v =ᵐ k`),
and `F₀.1 * h ‖·‖ ∈ L^p`, `F₀.2 * k ‖·‖ ∈ L^r`, the physical Stein–Weiss pairing equals
`sharpConst e * ⟪u, D.C v⟫`. -/
theorem radial_pairing_eq_sharp_mul_inner {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1))
    (hext : e.extremal (optimizerOfFields e x))
    {h k : ℝ → ℝ} (hh_m : Measurable h) (hk_m : Measurable k)
    (u : Riesz.L2 D.μ) (v : Riesz.L2 D.ν)
    (hu : (u : ℝ → ℝ) =ᵐ[D.μ] h) (hv : (v : ℝ → ℝ) =ᵐ[D.ν] k)
    (hfp : MemLp (fun y : Space n => (optimizerOfFields e x).1 y * h ‖y‖) (ENNReal.ofReal e.p) volume)
    (hgr : MemLp (fun y : Space n => (optimizerOfFields e x).2 y * k ‖y‖) (ENNReal.ofReal e.r) volume) :
    let F₀ := optimizerOfFields e x
    e.pairing (fun y => F₀.1 y * h ‖y‖, fun y => F₀.2 y * k ‖y‖) = sharpConst e * ⟪u, D.C v⟫ := by
  intro F₀
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := D.probμ
  let _ := D.probν
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  obtain ⟨_, hEtot_pos, _, hF₀_unit, hF₀_nn, hpair_F0, _, _, _⟩ := optimizerOfFields_props e hx
  have hF1_meas : Measurable F₀.1 :=
    measurable_const.mul (measurable_physical_unroll e.a e.β e.P x.1)
  have hsharp_eq : sharpConst e = e.pairing F₀ := (optimizer_value hext).symm
  obtain ⟨_, hlift_V⟩ := radialLaw_lift_integral e hx D hD hM_eq
  set U := (physicalPairOfFields e x).1
  set V := (physicalPairOfFields e x).2
  set E_tot := ∫ z : Space n, U z ^ (e.P + 1)
  have hEtot_pow : E_tot ^ (-(1 / e.p)) * E_tot ^ (-(1 / e.r)) * E_tot = sharpConst e := by
    rw [hsharp_eq, hpair_F0, ← Real.rpow_add hEtot_pos]
    calc E_tot ^ (-(1 / e.p) + -(1 / e.r)) * E_tot
        = E_tot ^ (-(1 / e.p) + -(1 / e.r)) * E_tot ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = E_tot ^ (-(1 / e.p) + -(1 / e.r) + 1) := (Real.rpow_add hEtot_pos _ _).symm
      _ = _ := by congr 1; ring
  -- Step 1: prove for bounded measurable `h₀` directly via `BareBridge.radialLaw_potential_action_right`
  have hbdd_case : ∀ (h₀ : ℝ → ℝ), Measurable h₀ → (∃ B, ∀ r, |h₀ r| ≤ B) →
      ∀ (u₀ : Riesz.L2 D.μ), (u₀ : ℝ → ℝ) =ᵐ[D.μ] h₀ →
      MemLp (fun y : Space n => F₀.1 y * h₀ ‖y‖) (ENNReal.ofReal e.p) volume →
      e.pairing (fun y => F₀.1 y * h₀ ‖y‖, fun y => F₀.2 y * k ‖y‖) = sharpConst e * ⟪u₀, D.C v⟫ := by
    intro h₀ hh₀_m hB u₀ hu₀ hfp₀
    -- Swap slots via `pairing_eq_integral_prod` + `integral_prod_swap`
    have hprod_int := pairing_integrable_prod e hfp₀ hgr
    have hswap : e.pairing (fun y => F₀.1 y * h₀ ‖y‖, fun y => F₀.2 y * k ‖y‖) =
        ∫ z : Space n, (F₀.2 z * k ‖z‖) * e.potential e.γ e.β (fun y => F₀.1 y * h₀ ‖y‖) z := by
      rw [pairing_eq_integral_prod e hfp₀ hgr, ← integral_prod_swap]
      have hswap_int : Integrable (fun p : Space n × Space n =>
          (F₀.1 p.2 * h₀ ‖p.2‖) * ‖p.2‖ ^ (-e.β) * OddReflection.riesz ((n : ℝ) - e.α) p.2 p.1 *
            ‖p.1‖ ^ (-e.γ) * (F₀.2 p.1 * k ‖p.1‖)) (volume.prod volume) := hprod_int.swap
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [integral_prod _ hswap_int]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      unfold Exponents.potential
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      unfold OddReflection.riesz
      dsimp only; rw [norm_sub_rev z y]
      ring
    rw [hswap]
    have hact := radialLaw_potential_action_right e hx D hD hM_eq h₀ hh₀_m hB
    -- Relate `∫ r, D.K r s * h₀ r ∂D.μ` to `((D.C†) u₀) s` a.e. (`D.ν`)
    have hadj_ae : (fun s => ((D.C†) u₀) s) =ᵐ[D.ν] fun s => ∫ r, D.K r s * h₀ r ∂D.μ := by
      filter_upwards [(TailsAndChart.adjoint_probability D) u₀] with s hs
      rw [hs.2]
      refine integral_congr_ae (hu₀.mono fun r hr => ?_)
      simp only [Function.swap, hr]
    let g_adj : ℝ → ℝ := fun s => ∫ r, D.K r s * h₀ r ∂D.μ
    have hg_adj_m : Measurable g_adj :=
      (((D.measurable.comp measurable_swap).mul (hh₀_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
    have hV_pos : ∀ z : Space n, z ≠ 0 → 0 < V z := fun z hz =>
      physical_unroll_pos hx.2.2.1.pos (norm_pos_iff.mpr hz)
    have hae_z : (fun z : Space n => (F₀.2 z * k ‖z‖) * e.potential e.γ e.β (fun y => F₀.1 y * h₀ ‖y‖) z) =ᵐ[volume]
        fun z => (E_tot ^ (-(1 / e.p)) * E_tot ^ (-(1 / e.r))) * ((k ‖z‖ * g_adj ‖z‖) * V z ^ (e.Q + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with z hz
      have hpot_scale : e.potential e.γ e.β (fun y => F₀.1 y * h₀ ‖y‖) z =
          E_tot ^ (-(1 / e.p)) * e.potential e.γ e.β (fun y => U y ^ e.P * h₀ ‖y‖) z := by
        unfold Exponents.potential
        rw [← mul_assoc, mul_comm (E_tot ^ (-(1 / e.p))) (‖z‖ ^ (-e.γ)), mul_assoc]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [F₀, optimizerOfFields, U]; ring
      have hpot_val : e.potential e.γ e.β (fun y => U y ^ e.P * h₀ ‖y‖) z = V z * g_adj ‖z‖ := by
        have h := hact z hz
        exact ((div_eq_iff (hV_pos z hz).ne').mp h).trans (mul_comm _ _)
      rw [hpot_scale, hpot_val]
      dsimp only [F₀, optimizerOfFields, V]
      have hVQ1 : V z ^ e.Q * V z = V z ^ (e.Q + 1) := by
        rw [Real.rpow_add (hV_pos z hz), Real.rpow_one]
      calc (E_tot ^ (-(1 / e.r)) * V z ^ e.Q * k ‖z‖) * (E_tot ^ (-(1 / e.p)) * (V z * g_adj ‖z‖))
          = (E_tot ^ (-(1 / e.p)) * E_tot ^ (-(1 / e.r))) * ((k ‖z‖ * g_adj ‖z‖) * (V z ^ e.Q * V z)) := by ring
        _ = (E_tot ^ (-(1 / e.p)) * E_tot ^ (-(1 / e.r))) * ((k ‖z‖ * g_adj ‖z‖) * V z ^ (e.Q + 1)) := by rw [hVQ1]
    rw [integral_congr_ae hae_z, integral_const_mul, hlift_V (fun s => k s * g_adj s) (hk_m.mul hg_adj_m),
      ← mul_assoc, hEtot_pow]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv, hadj_ae] with s hsv hsa
    rw [RCLike.inner_apply, conj_trivial, hsv, hsa]
  -- Step 2: pass from bounded truncations `h_N` to general `h` by dominated convergence in `L^p` & `L^2`
  let hN : ℕ → ℝ → ℝ := fun N r => max (-(N : ℝ)) (min (N : ℝ) (h r))
  have hhN_m : ∀ N, Measurable (hN N) := fun N =>
    measurable_const.max (measurable_const.min hh_m)
  have hhN_bd : ∀ N r, |hN N r| ≤ (N : ℝ) := fun N r => by
    dsimp only [hN]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩
  have hhN_le : ∀ N r, |hN N r| ≤ |h r| := fun N r => by
    dsimp only [hN]; rw [abs_le]
    rcases le_total 0 (h r) with hr | hr
    · rw [abs_of_nonneg hr]
      exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)), max_le (by linarith) (min_le_right _ _)⟩
    · rw [abs_of_nonpos hr]
      exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
  have hhN_memLp : ∀ N, MemLp (fun y : Space n => F₀.1 y * hN N ‖y‖) (ENNReal.ofReal e.p) volume := fun N =>
    hfp.mono (hF₀_unit.1.1.mul ((hhN_m N).comp measurable_norm).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hhN_le N ‖y‖) (abs_nonneg _))
  have hhN_L2 : ∀ N, MemLp (hN N) 2 D.μ := fun N =>
    MemLp.of_bound (hhN_m N).aestronglyMeasurable (N : ℝ)
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hhN_bd N r)
  let uN : ℕ → Riesz.L2 D.μ := fun N => (hhN_L2 N).toLp (hN N)
  have huN_eq : ∀ N, e.pairing (fun y => F₀.1 y * hN N ‖y‖, fun y => F₀.2 y * k ‖y‖) =
      sharpConst e * ⟪uN N, D.C v⟫ := fun N =>
    hbdd_case (hN N) (hhN_m N) ⟨(N : ℝ), hhN_bd N⟩ (uN N) (hhN_L2 N).coeFn_toLp (hhN_memLp N)
  -- Show LHS converges to `e.pairing (F₀.1 * h, F₀.2 * k)` via `abs_pairing_le_sharpConst`
  have hLHS_lim : Tendsto (fun N => e.pairing (fun y => F₀.1 y * hN N ‖y‖, fun y => F₀.2 y * k ‖y‖))
      atTop (𝓝 (e.pairing (fun y => F₀.1 y * h ‖y‖, fun y => F₀.2 y * k ‖y‖))) := by
    have hdiff_p : Tendsto (fun N : ℕ => ∫ y : Space n, |F₀.1 y * (hN N ‖y‖ - h ‖y‖)| ^ e.p) atTop (𝓝 0) := by
      have hdom : Integrable (fun y : Space n => (2 * |F₀.1 y * h ‖y‖|) ^ e.p) volume := by
        have hp_int := moment_int hp0 hfp
        refine (hp_int.const_mul (2 ^ e.p)).congr (ae_of_all _ fun y => ?_)
        dsimp only
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.norm_eq_abs]
      have hpt : ∀ y : Space n, Tendsto (fun N : ℕ => |F₀.1 y * (hN N ‖y‖ - h ‖y‖)| ^ e.p) atTop (𝓝 0) := fun y => by
        obtain ⟨M, hM⟩ := exists_nat_gt |h ‖y‖|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun N hN' => ?_⟩)
        obtain ⟨h1, h2⟩ := abs_le.mp (hM.le.trans (Nat.cast_le.mpr hN'))
        have heq : hN N ‖y‖ = h ‖y‖ := by dsimp only [hN]; rw [min_eq_right h2, max_eq_right h1]
        dsimp only
        rw [heq, sub_self, mul_zero, abs_zero, Real.zero_rpow hp0.ne']
      have h0 := tendsto_integral_of_dominated_convergence
        (F := fun N y => |F₀.1 y * (hN N ‖y‖ - h ‖y‖)| ^ e.p) (f := fun _ => (0 : ℝ))
        (fun y => (2 * |F₀.1 y * h ‖y‖|) ^ e.p)
        (fun N => ((continuous_abs.measurable.comp
          (hF1_meas.mul (((hhN_m N).sub hh_m).comp measurable_norm))).pow_const e.p).aestronglyMeasurable)
        hdom
        (fun N => ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
          rw [abs_mul, abs_mul]
          calc |F₀.1 y| * |hN N ‖y‖ - h ‖y‖|
              ≤ |F₀.1 y| * (|hN N ‖y‖| + |h ‖y‖|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
            _ ≤ |F₀.1 y| * (|h ‖y‖| + |h ‖y‖|) := mul_le_mul_of_nonneg_left (add_le_add (hhN_le N ‖y‖) le_rfl) (abs_nonneg _)
            _ = 2 * (|F₀.1 y| * |h ‖y‖|) := by ring)
        (ae_of_all _ hpt)
      simpa only [integral_zero] using h0
    have hsub_pair : ∀ N,
        |e.pairing (fun y => F₀.1 y * hN N ‖y‖, fun y => F₀.2 y * k ‖y‖) -
          e.pairing (fun y => F₀.1 y * h ‖y‖, fun y => F₀.2 y * k ‖y‖)| ≤
        sharpConst e * (∫ y : Space n, |F₀.1 y * (hN N ‖y‖ - h ‖y‖)| ^ e.p) ^ (1 / e.p) *
          (∫ y : Space n, |F₀.2 y * k ‖y‖| ^ e.r) ^ (1 / e.r) := fun N => by
      have hdiff_mem : MemLp (fun y : Space n => F₀.1 y * (hN N ‖y‖ - h ‖y‖)) (ENNReal.ofReal e.p) volume := by
        have h := (hhN_memLp N).sub hfp
        refine h.ae_eq (ae_of_all _ fun y => by simp only [Pi.sub_apply]; ring)
      have hlin : e.pairing (fun y => F₀.1 y * hN N ‖y‖, fun y => F₀.2 y * k ‖y‖) -
          e.pairing (fun y => F₀.1 y * h ‖y‖, fun y => F₀.2 y * k ‖y‖) =
          e.pairing (fun y => F₀.1 y * (hN N ‖y‖ - h ‖y‖), fun y => F₀.2 y * k ‖y‖) := by
        unfold Exponents.pairing
        rw [← integral_sub (e.pairing_integrable (hhN_memLp N) hgr) (e.pairing_integrable hfp hgr)]
        refine integral_congr_ae (ae_of_all _ fun y => by dsimp only; ring)
      rw [hlin]
      exact abs_pairing_le_sharpConst e hdiff_mem hgr
    have hpow_lim : Tendsto (fun N =>
        sharpConst e * (∫ y : Space n, |F₀.1 y * (hN N ‖y‖ - h ‖y‖)| ^ e.p) ^ (1 / e.p) *
          (∫ y : Space n, |F₀.2 y * k ‖y‖| ^ e.r) ^ (1 / e.r)) atTop (𝓝 0) := by
      have h1 := hdiff_p.rpow_const (p := 1 / e.p) (Or.inr (one_div_pos.mpr hp0).le)
      rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at h1
      simpa only [mul_zero, zero_mul] using (h1.const_mul (sharpConst e)).mul_const _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun _ => norm_nonneg _) (fun N => by simpa only [Real.norm_eq_abs] using hsub_pair N)
  -- Show RHS converges to `sharpConst e * ⟪u, D.C v⟫` via `uN → u` in `L²(D.μ)`
  have hRHS_lim : Tendsto (fun N => sharpConst e * ⟪uN N, D.C v⟫) atTop (𝓝 (sharpConst e * ⟪u, D.C v⟫)) := by
    have huN_lim : Tendsto uN atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto (fun N : ℕ => ∫ r, (hN N r - h r) ^ 2 ∂D.μ) atTop (𝓝 0) := by
        have hdom : Integrable (fun r => (2 * |h r|) ^ 2) D.μ := by
          have hsq : Integrable (fun r => (h r) ^ 2) D.μ :=
            ((Lp.memLp u).integrable_sq).congr (hu.mono fun r hr => by dsimp only; rw [hr])
          refine (hsq.const_mul 4).congr (ae_of_all _ fun r => ?_)
          dsimp only; rw [mul_pow, sq_abs]; ring
        have hpt : ∀ r, Tendsto (fun N : ℕ => (hN N r - h r) ^ 2) atTop (𝓝 0) := fun r => by
          obtain ⟨M, hM⟩ := exists_nat_gt |h r|
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun N hN' => ?_⟩)
          obtain ⟨h1, h2⟩ := abs_le.mp (hM.le.trans (Nat.cast_le.mpr hN'))
          have heq : hN N r = h r := by dsimp only [hN]; rw [min_eq_right h2, max_eq_right h1]
          dsimp only; rw [heq, sub_self, zero_pow two_ne_zero]
        have h0 := tendsto_integral_of_dominated_convergence
          (F := fun N r => (hN N r - h r) ^ 2) (f := fun _ => (0 : ℝ))
          (fun r => (2 * |h r|) ^ 2)
          (fun N => (((hhN_m N).sub hh_m).pow_const 2).aestronglyMeasurable) hdom
          (fun N => ae_of_all _ fun r => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (hN N r - h r)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            calc |hN N r - h r| ≤ |hN N r| + |h r| := abs_sub _ _
              _ ≤ |h r| + |h r| := add_le_add (hhN_le N r) le_rfl
              _ = 2 * |h r| := by ring)
          (ae_of_all _ hpt)
        simpa only [integral_zero] using h0
      have hnorm_eq : ∀ N, ‖uN N - u‖ = Real.sqrt (∫ r, (hN N r - h r) ^ 2 ∂D.μ) := fun N => by
        rw [← Real.sqrt_sq (norm_nonneg (uN N - u)), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (uN N) u, (hhN_L2 N).coeFn_toLp, hu] with r hr1 hr2 hr3
        rw [RCLike.inner_apply, conj_trivial, hr1, Pi.sub_apply, hr2, hr3, sq]
      simp_rw [hnorm_eq]
      simpa only [Real.sqrt_zero] using hsq_lim.sqrt
    exact (huN_lim.inner tendsto_const_nhds).const_mul (sharpConst e)
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun N => (huN_eq N).symm)

/-- The two probability spaces associated to an optimizer.  The map ρ is the
radius for the radial calculation and the identity for the full problem.
All three lift identities are imposed for this same map and this same pair. -/
structure DisplacementLaw {n : ℕ} (e : Exponents n) (X : Type) [MeasurableSpace X] where
  ρ : Space n → X
  meas : Measurable ρ
  F : Pair n
  ext : e.extremal F
  measF : Measurable F.1
  measG : Measurable F.2
  nn : ∀ x, 0 ≤ F.1 x ∧ 0 ≤ F.2 x
  pos : ∀ x, x ≠ 0 → 0 < F.1 x ∧ 0 < F.2 x
  eul1 : e.potential e.β e.γ F.2 =ᵐ[volume] fun y => sharpConst e * F.1 y ^ (e.p - 1)
  eul2 : e.potential e.γ e.β F.1 =ᵐ[volume] fun y => sharpConst e * F.2 y ^ (e.r - 1)
  μ : Measure X
  ν : Measure X
  probμ : IsProbabilityMeasure μ
  probν : IsProbabilityMeasure ν
  C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ
  compactC : IsCompactOperator C
  left : ∀ (h : X → ℝ), Measurable h →
    (∫ y : Space n, h (ρ y) * F.1 y ^ e.p) = ∫ r, h r ∂μ
  right : ∀ (h : X → ℝ), Measurable h →
    (∫ y : Space n, h (ρ y) * F.2 y ^ e.r) = ∫ r, h r ∂ν
  joint : ∀ {h k : X → ℝ}, Measurable h → Measurable k →
    ∀ (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν), ⇑u =ᵐ[μ] h → ⇑v =ᵐ[ν] k →
    MemLp (fun y : Space n => F.1 y * h (ρ y)) (ENNReal.ofReal e.p) volume →
    MemLp (fun y : Space n => F.2 y * k (ρ y)) (ENNReal.ofReal e.r) volume →
    e.pairing (fun y => F.1 y * h (ρ y), fun y => F.2 y * k (ρ y)) =
      sharpConst e * ⟪u, C v⟫

private def radialModel {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1))
    (hext : e.extremal (optimizerOfFields e x)) : DisplacementLaw e ℝ where
  ρ := norm
  meas := measurable_norm
  F := optimizerOfFields e x
  ext := hext
  measF := measurable_const.mul (measurable_physical_unroll e.a e.β e.P x.1)
  measG := measurable_const.mul (measurable_physical_unroll e.b e.γ e.Q x.2)
  nn := (optimizerOfFields_props e hx).2.2.2.2.1
  pos y hy := by
    have ht := (optimizerOfFields_props e hx).2.1
    exact ⟨mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos (physical_unroll_pos hx.2.1.pos (norm_pos_iff.mpr hy)) _),
      mul_pos (Real.rpow_pos_of_pos ht _)
      (Real.rpow_pos_of_pos (physical_unroll_pos hx.2.2.1.pos (norm_pos_iff.mpr hy)) _)⟩
  eul1 := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := optimizerOfFields_props e hx
    rwa [optimizer_value hext] at h
  eul2 := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := optimizerOfFields_props e hx
    rwa [optimizer_value hext] at h
  μ := D.μ
  ν := D.ν
  probμ := D.probμ
  probν := D.probν
  C := D.C
  compactC := D.compactC
  left := (radialLaw_lift_optimizer e hx D hD hM_eq).1
  right := (radialLaw_lift_optimizer e hx D hD hM_eq).2
  joint := fun hm km => radial_pairing_eq_sharp_mul_inner e hx D hD hM_eq hext hm km


/-- The exact deficit including the interaction of both perturbations. -/
theorem DisplacementLaw.deficit_id {n : ℕ} {X : Type} [MeasurableSpace X] {e : Exponents n}
    (D : DisplacementLaw e X)
    {z : Pair n} (hz : PositiveUnit e z)
    {h k : X → ℝ} (hh_m : Measurable h) (hk_m : Measurable k)
    (hz1_eq : ∀ᵐ y : Space n, z.1 y = (D.F).1 y * (1 + h (D.ρ y)))
    (hz2_eq : ∀ᵐ y : Space n, z.2 y = (D.F).2 y * (1 + k (D.ρ y))) :
    let F₀ := D.F
    Integrable (fun r => mazurCostC e.p ((1 + h r : ℝ) : ℂ)) D.μ ∧
    Integrable (fun s => mazurCostC e.r ((1 + k s : ℝ) : ℂ)) D.ν ∧
    deficit e z =
      (∫ r, mazurCostC e.p ((1 + h r : ℝ) : ℂ) ∂D.μ) +
      (∫ s, mazurCostC e.r ((1 + k s : ℝ) : ℂ) ∂D.ν) -
      (sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h (D.ρ y), fun y => F₀.2 y * k (D.ρ y)) := by
  intro F₀
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := D.probμ
  let _ := D.probν
  have hid := Riesz.steinWeiss e.admissible
  have hP_pos : 0 < e.P := hid.P_pos
  have hQ_pos : 0 < e.Q := hid.Q_pos
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hsc_pos : 0 < sharpConst e := sharpConst_pos e
  have hF₀_unit := D.ext.1
  have hF₀_nn := D.nn
  have hlift1 := D.left
  have hlift2 := D.right
  have hF1_meas : Measurable F₀.1 := D.measF
  have hF2_meas : Measurable F₀.2 := D.measG
  have hext := D.ext
  have hF1_pos : ∀ᵐ y : Space n, 0 < F₀.1 y :=
    (volume.ae_ne (0 : Space n)).mono fun y hy => (D.pos y hy).1
  have hF2_pos : ∀ᵐ y : Space n, 0 < F₀.2 y :=
    (volume.ae_ne (0 : Space n)).mono fun y hy => (D.pos y hy).2
  have hF1_eul := D.eul1
  have hF2_eul := D.eul2
  -- Show `h ‖·‖ * F₀.1 ∈ L^p`, `k ‖·‖ * F₀.2 ∈ L^r`
  have hfh_mem : MemLp (fun y : Space n => F₀.1 y * h (D.ρ y)) (ENNReal.ofReal e.p) volume := by
    have hsub := hz.1.1.sub hF₀_unit.1
    refine hsub.ae_eq ?_
    filter_upwards [hz1_eq] with y hy
    simp only [Pi.sub_apply, hy]; ring
  have hgk_mem : MemLp (fun y : Space n => F₀.2 y * k (D.ρ y)) (ENNReal.ofReal e.r) volume := by
    have hsub := hz.1.2.1.sub hF₀_unit.2.1
    refine hsub.ae_eq ?_
    filter_upwards [hz2_eq] with y hy
    simp only [Pi.sub_apply, hy]; ring
  -- Integrability and value of `∫ mazurCostC e.p (1 + h r) ∂D.μ = - ∫ h r ∂D.μ`
  have h1h_pow_int : Integrable (fun y : Space n => |1 + h (D.ρ y)| ^ e.p * F₀.1 y ^ e.p) volume := by
    have h := moment_int hp0 hz.1.1
    refine h.congr ?_
    filter_upwards [hz1_eq] with y hy
    rw [Real.norm_eq_abs, hy, abs_mul, abs_of_nonneg (hF₀_nn y).1,
      Real.mul_rpow (hF₀_nn y).1 (abs_nonneg _), mul_comm]
  have hh_F1_int : Integrable (fun y : Space n => h (D.ρ y) * F₀.1 y ^ e.p) volume := by
    have : (ENNReal.ofReal e.p).HolderConjugate (ENNReal.ofReal (e.P + 1)) :=
      ENNReal.HolderConjugate.of_toReal (by
        rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith)]
        exact holderConjugate_p e)
    have hdual_mem : MemLp (fun y : Space n => F₀.1 y ^ (e.p - 1)) (ENNReal.ofReal (e.P + 1)) volume := by
      have h := radial_mem hp0 (show 0 < e.P + 1 by linarith) hF₀_unit.1
      have hexp : e.p / (e.P + 1) = e.p - 1 := by
        have hp1 : 0 < e.p - 1 := sub_pos.mpr (p_gt_one e)
        unfold Exponents.P; field_simp [hp0.ne', hp1.ne']; ring
      refine h.ae_eq (ae_of_all _ fun y => ?_)
      dsimp only
      unfold Stability.radial
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y).1, hexp]
      rcases (hF₀_nn y).1.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (sub_pos.mpr (p_gt_one e)).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hprod := hfh_mem.integrable_mul hdual_mem
    refine hprod.congr ?_
    filter_upwards [hF1_pos] with y hF
    dsimp only [Pi.mul_apply]
    rw [mul_assoc, mul_comm (h (D.ρ y)), ← mul_assoc, ← Real.rpow_one_add' hF.le (by linarith), add_sub_cancel, mul_comm]
  have hk_F2_int : Integrable (fun y : Space n => k (D.ρ y) * F₀.2 y ^ e.r) volume := by
    have : (ENNReal.ofReal e.r).HolderConjugate (ENNReal.ofReal (e.Q + 1)) :=
      ENNReal.HolderConjugate.of_toReal (by
        rw [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal (by linarith)]
        exact holderConjugate_r e)
    have hdual_mem : MemLp (fun y : Space n => F₀.2 y ^ (e.r - 1)) (ENNReal.ofReal (e.Q + 1)) volume := by
      have h := radial_mem hr0 (show 0 < e.Q + 1 by linarith) hF₀_unit.2.1
      have hexp : e.r / (e.Q + 1) = e.r - 1 := by
        have hr1 : 0 < e.r - 1 := sub_pos.mpr (r_gt_one e)
        unfold Exponents.Q; field_simp [hr0.ne', hr1.ne']; ring
      refine h.ae_eq (ae_of_all _ fun y => ?_)
      dsimp only
      unfold Stability.radial
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y).2, hexp]
      rcases (hF₀_nn y).2.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (sub_pos.mpr (r_gt_one e)).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hprod := hgk_mem.integrable_mul hdual_mem
    refine hprod.congr ?_
    filter_upwards [hF2_pos] with y hF
    dsimp only [Pi.mul_apply]
    rw [mul_assoc, mul_comm (k (D.ρ y)), ← mul_assoc, ← Real.rpow_one_add' hF.le (by linarith), add_sub_cancel, mul_comm]
  -- Helper: pull `Integrable` on `D.μ` / `D.ν` from `Space n` using `radialLaw_lift_optimizer`!
  have hint_lift_μ : ∀ (g : X → ℝ), Measurable g → Integrable (fun y : Space n => |g (D.ρ y)| * F₀.1 y ^ e.p) volume →
      Integrable g D.μ := by
    intro g hg hint_abs
    have hga : Measurable (fun r => |g r|) := continuous_abs.measurable.comp hg
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have htop : (∫⁻ r, ‖g r‖ₑ ∂D.μ) < ⊤ := by
      -- Prove via `radialLaw_lift_optimizer` on `min (|g r|) N` + Monotone Convergence!
      have hmon : ∀ N : ℕ, (∫ r, min |g r| (N : ℝ) ∂D.μ) ≤ ∫ y : Space n, |g (D.ρ y)| * F₀.1 y ^ e.p := fun N => by
        rw [← hlift1 (fun r => min |g r| (N : ℝ)) (hga.min measurable_const)]
        refine integral_mono_ae ?_ hint_abs (ae_of_all _ fun y =>
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
        exact hint_abs.mono' ((((hga.min measurable_const).comp D.meas).mul
          (hF1_meas.pow_const e.p)).aestronglyMeasurable) (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).1 _))]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
      have hsup : (∫⁻ r, ‖g r‖ₑ ∂D.μ) = ⨆ N : ℕ, ∫⁻ r, ENNReal.ofReal (min |g r| (N : ℝ)) ∂D.μ := by
        rw [← lintegral_iSup (f := fun (N : ℕ) (r : X) => ENNReal.ofReal (min |g r| (N : ℝ)))
          (fun N => (hga.min measurable_const).ennreal_ofReal)
          (fun i j hij r => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
        refine lintegral_congr fun r => ?_
        rw [Real.enorm_eq_ofReal_abs]
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge |g r|
          exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min |g r| (k : ℝ))) N)
        · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      rw [hsup]
      refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, |g (D.ρ y)| * F₀.1 y ^ e.p))
      have hintN : Integrable (fun r => min |g r| (N : ℝ)) D.μ :=
        Integrable.of_bound (hga.min measurable_const).aestronglyMeasurable (N : ℝ)
          (ae_of_all _ fun r => by
            rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg N))]
            exact min_le_right _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun r => le_min (abs_nonneg _) (Nat.cast_nonneg N))]
      exact ENNReal.ofReal_le_ofReal (hmon N)
    exact htop
  have hint_lift_ν : ∀ (g : X → ℝ), Measurable g → Integrable (fun y : Space n => |g (D.ρ y)| * F₀.2 y ^ e.r) volume →
      Integrable g D.ν := by
    intro g hg hint_abs
    have hga : Measurable (fun s => |g s|) := continuous_abs.measurable.comp hg
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hmon : ∀ N : ℕ, (∫ s, min |g s| (N : ℝ) ∂D.ν) ≤ ∫ y : Space n, |g (D.ρ y)| * F₀.2 y ^ e.r := fun N => by
      rw [← hlift2 (fun s => min |g s| (N : ℝ)) (hga.min measurable_const)]
      refine integral_mono_ae ?_ hint_abs (ae_of_all _ fun y =>
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
      exact hint_abs.mono' ((((hga.min measurable_const).comp D.meas).mul
        (hF2_meas.pow_const e.r)).aestronglyMeasurable) (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).2 _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
    have hsup : (∫⁻ s, ‖g s‖ₑ ∂D.ν) = ⨆ N : ℕ, ∫⁻ s, ENNReal.ofReal (min |g s| (N : ℝ)) ∂D.ν := by
      rw [← lintegral_iSup (f := fun (N : ℕ) (s : X) => ENNReal.ofReal (min |g s| (N : ℝ)))
        (fun N => (hga.min measurable_const).ennreal_ofReal)
        (fun i j hij s => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun s => ?_
      rw [Real.enorm_eq_ofReal_abs]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge |g s|
        exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min |g s| (k : ℝ))) N)
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, |g (D.ρ y)| * F₀.2 y ^ e.r))
    have hintN : Integrable (fun s => min |g s| (N : ℝ)) D.ν :=
      Integrable.of_bound (hga.min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun s => by
          rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg N))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun s => le_min (abs_nonneg _) (Nat.cast_nonneg N))]
    exact ENNReal.ofReal_le_ofReal (hmon N)
  have hh_int_μ : Integrable h D.μ := hint_lift_μ h hh_m
    (hh_F1_int.norm.congr (ae_of_all _ fun y => by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hF₀_nn y).1 _)]))
  have hk_int_ν : Integrable k D.ν := hint_lift_ν k hk_m
    (hk_F2_int.norm.congr (ae_of_all _ fun y => by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hF₀_nn y).2 _)]))
  have hh_pow_m : Measurable (fun r => |1 + h r| ^ e.p) :=
    (continuous_abs.measurable.comp (measurable_const.add hh_m)).pow_const e.p
  have hk_pow_m : Measurable (fun s => |1 + k s| ^ e.r) :=
    (continuous_abs.measurable.comp (measurable_const.add hk_m)).pow_const e.r
  have hh_pow_μ : Integrable (fun r => |1 + h r| ^ e.p) D.μ :=
    hint_lift_μ (fun r => |1 + h r| ^ e.p) hh_pow_m
      (h1h_pow_int.congr (ae_of_all _ fun y => by dsimp only; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]))
  have h1k_pow_int : Integrable (fun y : Space n => |1 + k (D.ρ y)| ^ e.r * F₀.2 y ^ e.r) volume := by
    have h := moment_int hr0 hz.1.2.1
    refine h.congr ?_
    filter_upwards [hz2_eq] with y hy
    rw [Real.norm_eq_abs, hy, abs_mul, abs_of_nonneg (hF₀_nn y).2,
      Real.mul_rpow (hF₀_nn y).2 (abs_nonneg _), mul_comm]
  have hk_pow_ν : Integrable (fun s => |1 + k s| ^ e.r) D.ν :=
    hint_lift_ν (fun s => |1 + k s| ^ e.r) hk_pow_m
      (h1k_pow_int.congr (ae_of_all _ fun y => by dsimp only; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]))
  have hcost1_eq : ∀ r, mazurCostC e.p ((1 + h r : ℝ) : ℂ) = (|1 + h r| ^ e.p - 1) / e.p - h r := fun r => by
    unfold mazurCostC
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    ring
  have hcost2_eq : ∀ s, mazurCostC e.r ((1 + k s : ℝ) : ℂ) = (|1 + k s| ^ e.r - 1) / e.r - k s := fun s => by
    unfold mazurCostC
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    ring
  have hcost1_int : Integrable (fun r => mazurCostC e.p ((1 + h r : ℝ) : ℂ)) D.μ := by
    simp_rw [hcost1_eq]; exact ((hh_pow_μ.sub (integrable_const 1)).div_const e.p).sub hh_int_μ
  have hcost2_int : Integrable (fun s => mazurCostC e.r ((1 + k s : ℝ) : ℂ)) D.ν := by
    simp_rw [hcost2_eq]; exact ((hk_pow_ν.sub (integrable_const 1)).div_const e.r).sub hk_int_ν
  -- Unit normalization gives `∫ |1+h|^p dD.μ = 1` and `∫ |1+k|^r dD.ν = 1`
  have hunit_h : (∫ r, |1 + h r| ^ e.p ∂D.μ) = 1 := by
    rw [← hlift1 (fun r => |1 + h r| ^ e.p) hh_pow_m]
    have heq : (fun y : Space n => |1 + h (D.ρ y)| ^ e.p * F₀.1 y ^ e.p) =ᵐ[volume] fun y => |z.1 y| ^ e.p := by
      filter_upwards [hz1_eq] with y hy
      rw [hy, abs_mul, abs_of_nonneg (hF₀_nn y).1, Real.mul_rpow (hF₀_nn y).1 (abs_nonneg _), mul_comm]
    rw [integral_congr_ae heq]
    exact hz.1.2.2.1
  have hunit_k : (∫ s, |1 + k s| ^ e.r ∂D.ν) = 1 := by
    rw [← hlift2 (fun s => |1 + k s| ^ e.r) hk_pow_m]
    have heq : (fun y : Space n => |1 + k (D.ρ y)| ^ e.r * F₀.2 y ^ e.r) =ᵐ[volume] fun y => |z.2 y| ^ e.r := by
      filter_upwards [hz2_eq] with y hy
      rw [hy, abs_mul, abs_of_nonneg (hF₀_nn y).2, Real.mul_rpow (hF₀_nn y).2 (abs_nonneg _), mul_comm]
    rw [integral_congr_ae heq]
    exact hz.1.2.2.2
  have hcost1_val : (∫ r, mazurCostC e.p ((1 + h r : ℝ) : ℂ) ∂D.μ) = -(∫ r, h r ∂D.μ) := by
    simp_rw [hcost1_eq]
    have hsub1 : Integrable (fun r => (|1 + h r| ^ e.p - 1) / e.p) D.μ :=
      (hh_pow_μ.sub (integrable_const 1)).div_const e.p
    rw [integral_sub hsub1 hh_int_μ, integral_div, integral_sub hh_pow_μ (integrable_const 1),
      hunit_h, integral_const, probReal_univ, one_smul, sub_self, zero_div, zero_sub]
  have hcost2_val : (∫ s, mazurCostC e.r ((1 + k s : ℝ) : ℂ) ∂D.ν) = -(∫ s, k s ∂D.ν) := by
    simp_rw [hcost2_eq]
    have hsub2 : Integrable (fun s => (|1 + k s| ^ e.r - 1) / e.r) D.ν :=
      (hk_pow_ν.sub (integrable_const 1)).div_const e.r
    rw [integral_sub hsub2 hk_int_ν, integral_div, integral_sub hk_pow_ν (integrable_const 1),
      hunit_k, integral_const, probReal_univ, one_smul, sub_self, zero_div, zero_sub]
  -- Expand `e.pairing z = e.pairing F₀ + e.pairing (F₀.1 * h, F₀.2) + e.pairing (F₀.1, F₀.2 * k) + e.pairing (F₀.1 * h, F₀.2 * k)`
  have hpair_h0 : e.pairing (fun y => F₀.1 y * h (D.ρ y), F₀.2) = sharpConst e * ∫ r, h r ∂D.μ := by
    rw [← hlift1 h hh_m]
    unfold Exponents.pairing
    have heq : (fun y : Space n => (F₀.1 y * h (D.ρ y)) * e.potential e.β e.γ F₀.2 y) =ᵐ[volume]
        fun y => sharpConst e * (h (D.ρ y) * F₀.1 y ^ e.p) := by
      filter_upwards [hF1_eul, hF1_pos] with y heul hF
      rw [heul]
      have hpow : F₀.1 y * F₀.1 y ^ (e.p - 1) = F₀.1 y ^ e.p := by
        rw [← Real.rpow_one_add' hF.le (by linarith), add_sub_cancel]
      calc F₀.1 y * h (D.ρ y) * (sharpConst e * F₀.1 y ^ (e.p - 1))
          = sharpConst e * (h (D.ρ y) * (F₀.1 y * F₀.1 y ^ (e.p - 1))) := by ring
        _ = sharpConst e * (h (D.ρ y) * F₀.1 y ^ e.p) := by rw [hpow]
    rw [integral_congr_ae heq, integral_const_mul]
  have hpair_0k : e.pairing (F₀.1, fun y => F₀.2 y * k (D.ρ y)) = sharpConst e * ∫ s, k s ∂D.ν := by
    have hsw_pair : e.pairing (F₀.1, fun y => F₀.2 y * k (D.ρ y)) =
        ∫ y : Space n, (F₀.2 y * k (D.ρ y)) * e.potential e.γ e.β F₀.1 y := by
      have hpi := pairing_integrable_prod e hF₀_unit.1 hgk_mem
      rw [pairing_eq_integral_prod e hF₀_unit.1 hgk_mem, ← integral_prod_swap]
      have hpi_sw : Integrable (fun p : Space n × Space n =>
          F₀.1 p.2 * ‖p.2‖ ^ (-e.β) * OddReflection.riesz ((n : ℝ) - e.α) p.2 p.1 *
            ‖p.1‖ ^ (-e.γ) * (F₀.2 p.1 * k (D.ρ p.1))) (volume.prod volume) := hpi.swap
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [integral_prod _ hpi_sw]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      unfold Exponents.potential
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      unfold OddReflection.riesz; dsimp only; rw [norm_sub_rev z y]; ring
    rw [hsw_pair, ← hlift2 k hk_m]
    have heq : (fun y : Space n => (F₀.2 y * k (D.ρ y)) * e.potential e.γ e.β F₀.1 y) =ᵐ[volume]
        fun y => sharpConst e * (k (D.ρ y) * F₀.2 y ^ e.r) := by
      filter_upwards [hF2_eul, hF2_pos] with y heul hF
      rw [heul]
      have hpow : F₀.2 y * F₀.2 y ^ (e.r - 1) = F₀.2 y ^ e.r := by
        rw [← Real.rpow_one_add' hF.le (by linarith), add_sub_cancel]
      calc F₀.2 y * k (D.ρ y) * (sharpConst e * F₀.2 y ^ (e.r - 1))
          = sharpConst e * (k (D.ρ y) * (F₀.2 y * F₀.2 y ^ (e.r - 1))) := by ring
        _ = sharpConst e * (k (D.ρ y) * F₀.2 y ^ e.r) := by rw [hpow]
    rw [integral_congr_ae heq, integral_const_mul]
  have hpair_expand : e.pairing z = sharpConst e + sharpConst e * (∫ r, h r ∂D.μ) +
      sharpConst e * (∫ s, k s ∂D.ν) + e.pairing (fun y => F₀.1 y * h (D.ρ y), fun y => F₀.2 y * k (D.ρ y)) := by
    have h00 := pairing_integrable_prod e hF₀_unit.1 hF₀_unit.2.1
    have h10 := pairing_integrable_prod e hfh_mem hF₀_unit.2.1
    have h01 := pairing_integrable_prod e hF₀_unit.1 hgk_mem
    have h11 := pairing_integrable_prod e hfh_mem hgk_mem
    have h0010 := h00.add h10
    have h001001 := h0010.add h01
    rw [pairing_eq_integral_prod e hz.1.1 hz.1.2.1,
      ← hpair_h0, ← hpair_0k, ← optimizer_value hext,
      pairing_eq_integral_prod e hF₀_unit.1 hF₀_unit.2.1,
      pairing_eq_integral_prod e hfh_mem hF₀_unit.2.1,
      pairing_eq_integral_prod e hF₀_unit.1 hgk_mem,
      pairing_eq_integral_prod e hfh_mem hgk_mem,
      ← integral_add' h00 h10, ← integral_add' h0010 h01, ← integral_add' h001001 h11]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz1_eq,
      Measure.quasiMeasurePreserving_snd.ae hz2_eq] with p hp1 hp2
    simp only [Pi.add_apply]
    rw [hp1, hp2]; ring
  have hpair_nn : 0 ≤ e.pairing z := pairing_nonneg e hz.1.1 hz.1.2.1
    (hz.2.mono fun _ h => h.1) (hz.2.mono fun _ h => h.2)
  refine ⟨hcost1_int, hcost2_int, ?_⟩
  unfold deficit
  rw [abs_of_nonneg hpair_nn, hpair_expand, hcost1_val, hcost2_val]
  field_simp [hsc_pos.ne']
  ring

/-- Linearization for arbitrary displacements controlled by a common scale.
The compact operator is used on the larger of the two exponent slots. -/
theorem DisplacementLaw.cross {n : ℕ} {X : Type} [MeasurableSpace X] {e : Exponents n}
    (D : DisplacementLaw e X)
    {h k : ℕ → X → ℝ} {ε : ℕ → ℝ}
    (hh_m : ∀ j, Measurable (h j)) (hk_m : ∀ j, Measurable (k j))
    (hh_nn : ∀ j r, 0 ≤ 1 + h j r) (hk_nn : ∀ j s, 0 ≤ 1 + k j s)
    (hfh_mem : ∀ j, MemLp (fun y : Space n => (D.F).1 y * h j (D.ρ y)) (ENNReal.ofReal e.p) volume)
    (hgk_mem : ∀ j, MemLp (fun y : Space n => (D.F).2 y * k j (D.ρ y)) (ENNReal.ofReal e.r) volume)
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    {wL2 : ℕ → Lp ℝ 2 D.μ} {zL2 : ℕ → Lp ℝ 2 D.ν}
    (hw_ae : ∀ j, (wL2 j : X → ℝ) =ᵐ[D.μ] fun r => (1 + h j r) ^ (e.p / 2) - 1)
    (hz_ae : ∀ j, (zL2 j : X → ℝ) =ᵐ[D.ν] fun s => (1 + k j s) ^ (e.r / 2) - 1)
    (hnorm_eq : ∀ j, ‖wL2 j‖ ^ 2 + ‖zL2 j‖ ^ 2 ≤ ε j ^ 2)
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    (hweakW : ∀ u : Lp ℝ 2 D.μ, Tendsto (fun j => ⟪(ε j)⁻¹ • wL2 j, u⟫) atTop (𝓝 ⟪W, u⟫))
    (hweakZ : ∀ v : Lp ℝ 2 D.ν, Tendsto (fun j => ⟪(ε j)⁻¹ • zL2 j, v⟫) atTop (𝓝 ⟪Z, v⟫)) :
    let F₀ := D.F
    Tendsto (fun j => ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y))) / (ε j) ^ 2)
      atTop (𝓝 ((4 / (e.p * e.r)) * ⟪W, D.C Z⟫)) := by
  intro F₀
  let _ := D.probμ
  let _ := D.probν
  have hp_gt : 1 < e.p := p_gt_one e
  have hr_gt : 1 < e.r := r_gt_one e
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hsc_pos : 0 < sharpConst e := sharpConst_pos e
  have hid := Riesz.steinWeiss e.admissible
  have hinv_sum : 1 < 1 / e.p + 1 / e.r := by
    have hhyp := e.admissible.hyperbola
    have hn_ne : (n : ℝ) ≠ 0 := by linarith [e.admissible.dim]
    have hpos : 0 < (e.α - e.β - e.γ) / (n : ℝ) :=
      div_pos (by linarith [e.admissible.strict]) (by exact_mod_cast e.admissible.dim)
    have hsplit : (e.β + e.γ + (n : ℝ) - e.α) / (n : ℝ) = 1 - (e.α - e.β - e.γ) / (n : ℝ) := by
      field_simp [hn_ne]; ring
    linarith
  have hF₀_unit := D.ext.1
  have hF₀_nn := D.nn
  have hlift1 := D.left
  have hlift2 := D.right
  have hF1_meas : Measurable F₀.1 := D.measF
  have hF2_meas : Measurable F₀.2 := D.measG
  -- Boundedness of `W_j := ε_j⁻¹ • wL2 j` and `Z_j := ε_j⁻¹ • zL2 j`
  have hw_le : ∀ j, ‖wL2 j‖ ≤ ε j := fun j => by
    have h := hnorm_eq j
    nlinarith [sq_nonneg ‖zL2 j‖, norm_nonneg (wL2 j), hε_pos j]
  have hz_le : ∀ j, ‖zL2 j‖ ≤ ε j := fun j => by
    have h := hnorm_eq j
    nlinarith [sq_nonneg ‖wL2 j‖, norm_nonneg (zL2 j), hε_pos j]
  have hW_bd : ∀ j, ‖(ε j)⁻¹ • wL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr (hw_le j)
  have hZ_bd : ∀ j, ‖(ε j)⁻¹ • zL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr (hz_le j)
  -- Main term limit via compactness of `D.C`
  have hmain_lim : Tendsto (fun j => (4 / (e.p * e.r)) * ⟪(ε j)⁻¹ • wL2 j, D.C ((ε j)⁻¹ • zL2 j)⟫)
      atTop (𝓝 ((4 / (e.p * e.r)) * ⟪W, D.C Z⟫)) :=
    (compact_op_inner_tendsto D.C D.compactC zero_le_one hW_bd hZ_bd hweakW hweakZ).const_mul _
  -- Real inverse-Mazur remainder bounds from `StabilityFull.invMazurRem_global_bounds`
  have hrem_real : ∀ (q : ℝ), 1 < q → ∃ C > 0, ∀ a : ℝ, 0 ≤ a →
      let v := a ^ (q / 2) - 1
      let R := (a - 1) - (2 / q) * v
      |R| ≤ C * v ^ 2 ∧ |R| ≤ C * (if q < 2 then |v| ^ (2 / q) else |v|) := by
    intro q hq
    have hq0 : 0 < q := zero_lt_one.trans hq
    obtain ⟨C, hC, hbd⟩ := invMazurRem_global_bounds hq
    refine ⟨C, hC, fun a ha => ?_⟩
    dsimp only
    let v : ℝ := a ^ (q / 2) - 1
    have h1v : (1 : ℂ) + (v : ℂ) = ((a ^ (q / 2) : ℝ) : ℂ) := by
      simp only [v]; push_cast; ring
    have hrad_eq : HlsLean.Stability.radial (2 / q) ((1 : ℂ) + (v : ℂ)) = (a : ℂ) := by
      rw [h1v]
      unfold HlsLean.Stability.radial
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha _), Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_mul ha, show q / 2 * (2 / q - 1) = 1 - q / 2 by field_simp [hq0.ne']]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [Real.zero_rpow (half_pos hq0).ne', mul_zero]
      · rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
    have hlin_eq : linInvMazur q (v : ℂ) = (((2 / q) * v : ℝ) : ℂ) := by
      unfold linInvMazur; simp
    have hR_eq : invMazurRem q (v : ℂ) = (((a - 1) - (2 / q) * v : ℝ) : ℂ) := by
      unfold invMazurRem; rw [hrad_eq, hlin_eq]; push_cast; ring
    have hspec := hbd (v : ℂ)
    rw [hR_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hspec
    exact hspec
  obtain ⟨Cp, hCp, hRp_bd⟩ := hrem_real e.p hp_gt
  obtain ⟨Cr, hCr, hRr_bd⟩ := hrem_real e.r hr_gt
  -- Helper: `L^q` pairing bound on radial functions via `abs_pairing_le_sharpConst`
  have hpair_bd : ∀ (f_rad g_rad : X → ℝ), Measurable f_rad → Measurable g_rad →
      MemLp (fun y : Space n => F₀.1 y * f_rad (D.ρ y)) (ENNReal.ofReal e.p) volume →
      MemLp (fun y : Space n => F₀.2 y * g_rad (D.ρ y)) (ENNReal.ofReal e.r) volume →
      |(sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * f_rad (D.ρ y), fun y => F₀.2 y * g_rad (D.ρ y))| ≤
        (∫ r, |f_rad r| ^ e.p ∂D.μ) ^ (1 / e.p) * (∫ s, |g_rad s| ^ e.r ∂D.ν) ^ (1 / e.r) := by
    intro f_rad g_rad hfm hgm hfm_lp hgm_lp
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsc_pos)]
    have hle := abs_pairing_le_sharpConst e hfm_lp hgm_lp
    have h1 : (∫ y : Space n, |F₀.1 y * f_rad (D.ρ y)| ^ e.p) = ∫ r, |f_rad r| ^ e.p ∂D.μ := by
      rw [← hlift1 (fun r => |f_rad r| ^ e.p) ((continuous_abs.measurable.comp hfm).pow_const e.p)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [abs_mul, abs_of_nonneg (hF₀_nn y).1, Real.mul_rpow (hF₀_nn y).1 (abs_nonneg _), mul_comm]
    have h2 : (∫ y : Space n, |F₀.2 y * g_rad (D.ρ y)| ^ e.r) = ∫ s, |g_rad s| ^ e.r ∂D.ν := by
      rw [← hlift2 (fun s => |g_rad s| ^ e.r) ((continuous_abs.measurable.comp hgm).pow_const e.r)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [abs_mul, abs_of_nonneg (hF₀_nn y).2, Real.mul_rpow (hF₀_nn y).2 (abs_nonneg _), mul_comm]
    rw [h1, h2] at hle
    have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hsc_pos).le
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsc_pos.ne', one_mul] at this
  -- Helper: `L^q(μ)` norm of `u = (1+h) - 1` bounded by `C * ε^{min(1, 2/q)}`
  have hslot_norm : ∀ (q : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] (u : X → ℝ) (vL2 : Lp ℝ 2 μ) (E Cq : ℝ),
      1 < q → 0 < E → 0 < Cq → Measurable u → (∀ r, 0 ≤ 1 + u r) →
      (∀ r, |u r - (2 / q) * ((1 + u r) ^ (q / 2) - 1)| ≤
        Cq * (if q < 2 then |(1 + u r) ^ (q / 2) - 1| ^ (2 / q) else |(1 + u r) ^ (q / 2) - 1|)) →
      (vL2 : X → ℝ) =ᵐ[μ] (fun r => (1 + u r) ^ (q / 2) - 1) → ‖vL2‖ ≤ E →
      Integrable (fun r => |u r| ^ q) μ ∧
        (∫ r, |u r| ^ q ∂μ) ^ (1 / q) ≤ (if q < 2 then 2 * ((2 / q) * E + Cq * E ^ (2 / q)) else E ^ (2 / q)) := by
    intro q μ _ u vL2 E Cq hq hE hCq hu_m hu_nn hrem_u hv_ae hv_le
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hv_sq : (∫ r, ((1 + u r) ^ (q / 2) - 1) ^ 2 ∂μ) = ‖vL2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hv_ae.symm.mono fun r hr => ?_)
      dsimp only at hr ⊢
      rw [RCLike.inner_apply, conj_trivial, hr, sq]
    have hv_sq_int : Integrable (fun r => ((1 + u r) ^ (q / 2) - 1) ^ 2) μ :=
      ((Lp.memLp vL2).integrable_sq).congr (hv_ae.mono fun r hr => by dsimp only at hr ⊢; rw [hr])
    by_cases hq2 : q < 2
    · simp only [hq2, ↓reduceIte]
      have hpt : ∀ r, |u r| ≤ (2 / q) * |(1 + u r) ^ (q / 2) - 1| +
          Cq * |(1 + u r) ^ (q / 2) - 1| ^ (2 / q) := fun r => by
        have h1 := hrem_u r
        simp only [hq2, ↓reduceIte] at h1
        have htri : |u r| ≤ |(2 / q) * ((1 + u r) ^ (q / 2) - 1)| +
            |u r - (2 / q) * ((1 + u r) ^ (q / 2) - 1)| := by
          have : u r = (2 / q) * ((1 + u r) ^ (q / 2) - 1) +
              (u r - (2 / q) * ((1 + u r) ^ (q / 2) - 1)) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        rw [abs_mul, abs_of_pos (div_pos two_pos hq0)] at htri
        linarith
      -- Bound `|u r|^q ≤ 2^q * ((2/q)^q * |v|^q + Cq^q * v²)`
      have hpow_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := fun a b ha hb => by
        have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
        calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hm hq0.le
          _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
              rcases le_total a b with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]
      have hv_q_int : Integrable (fun r => |(1 + u r) ^ (q / 2) - 1| ^ q) μ := by
        have hmem := (Lp.memLp vL2).mono_exponent (show ENNReal.ofReal q ≤ 2 by
          rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2.le)
        exact (moment_int hq0 hmem).congr (hv_ae.mono fun r hr => by dsimp only at hr ⊢; rw [Real.norm_eq_abs, hr])
      have hv_q_le : (∫ r, |(1 + u r) ^ (q / 2) - 1| ^ q ∂μ) ≤ ‖vL2‖ ^ q := by
        -- Hölder / `eLpNorm_le_eLpNorm_of_exponent_le` on probability space `μ`!
        have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := ENNReal.ofReal q) (q := 2)
          (show ENNReal.ofReal q ≤ 2 by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq2.le)
          (Lp.aestronglyMeasurable vL2) (μ := μ)
        have hle_r := ENNReal.toReal_mono (Lp.memLp vL2).2.ne hle
        have hL : (eLpNorm (vL2 : X → ℝ) (ENNReal.ofReal q) μ).toReal =
            (∫ r, |(1 + u r) ^ (q / 2) - 1| ^ q ∂μ) ^ (1 / q) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow]
          congr 1
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
            hv_q_int.1]
          congr 1
          refine lintegral_congr_ae (hv_ae.mono fun r hr => ?_)
          dsimp only at hr ⊢
          rw [hr, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
        have hR : (eLpNorm (vL2 : X → ℝ) 2 μ).toReal = ‖vL2‖ := rfl
        rw [hL, hR] at hle_r
        have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) hle_r hq0.le
        rwa [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one] at hrp
      have hdom : Integrable (fun r => 2 ^ q * ((2 / q) ^ q * |(1 + u r) ^ (q / 2) - 1| ^ q +
          Cq ^ q * ((1 + u r) ^ (q / 2) - 1) ^ 2)) μ :=
        ((hv_q_int.const_mul _).add (hv_sq_int.const_mul _)).const_mul _
      have hpt_q : ∀ r, |u r| ^ q ≤ 2 ^ q * ((2 / q) ^ q * |(1 + u r) ^ (q / 2) - 1| ^ q +
          Cq ^ q * ((1 + u r) ^ (q / 2) - 1) ^ 2) := fun r => by
        have h1 := Real.rpow_le_rpow (abs_nonneg _) (hpt r) hq0.le
        have h2 := hpow_add ((2 / q) * |(1 + u r) ^ (q / 2) - 1|) (Cq * |(1 + u r) ^ (q / 2) - 1| ^ (2 / q))
          (by positivity) (by positivity)
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow hCq.le (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs] at h2
        exact h1.trans h2
      have hint : Integrable (fun r => |u r| ^ q) μ :=
        hdom.mono' ((continuous_abs.measurable.comp hu_m).pow_const q).aestronglyMeasurable (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact hpt_q r)
      refine ⟨hint, ?_⟩
      have hint_le : (∫ r, |u r| ^ q ∂μ) ≤ 2 ^ q * ((2 / q) ^ q * E ^ q + Cq ^ q * E ^ 2) := by
        calc (∫ r, |u r| ^ q ∂μ)
            ≤ ∫ r, 2 ^ q * ((2 / q) ^ q * |(1 + u r) ^ (q / 2) - 1| ^ q +
                Cq ^ q * ((1 + u r) ^ (q / 2) - 1) ^ 2) ∂μ :=
              integral_mono_ae hint hdom (ae_of_all _ hpt_q)
          _ = 2 ^ q * ((2 / q) ^ q * (∫ r, |(1 + u r) ^ (q / 2) - 1| ^ q ∂μ) +
                Cq ^ q * (∫ r, ((1 + u r) ^ (q / 2) - 1) ^ 2 ∂μ)) := by
              rw [integral_const_mul, integral_add (hv_q_int.const_mul _) (hv_sq_int.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ 2 ^ q * ((2 / q) ^ q * E ^ q + Cq ^ q * E ^ 2) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg zero_le_two _)
              · exact mul_le_mul_of_nonneg_left (hv_q_le.trans (Real.rpow_le_rpow (norm_nonneg _) hv_le hq0.le))
                  (Real.rpow_nonneg (by positivity) _)
              · rw [hv_sq]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) (Real.rpow_nonneg hCq.le _)
      have hsub_add : (2 ^ q * ((2 / q) ^ q * E ^ q + Cq ^ q * E ^ 2)) ^ (1 / q) ≤
          2 * ((2 / q) * E + Cq * E ^ (2 / q)) := by
        have hsum_le : (2 / q) ^ q * E ^ q + Cq ^ q * E ^ 2 ≤ ((2 / q) * E + Cq * E ^ (2 / q)) ^ q := by
          have h1 : ((2 / q) * E) ^ q = (2 / q) ^ q * E ^ q := Real.mul_rpow (by positivity) hE.le
          have h2 : (Cq * E ^ (2 / q)) ^ q = Cq ^ q * E ^ 2 := by
            rw [Real.mul_rpow hCq.le (Real.rpow_nonneg hE.le _), ← Real.rpow_mul hE.le,
              div_mul_cancel₀ _ hq0.ne', Real.rpow_two]
          rw [← h1, ← h2]
          exact Real.add_rpow_le_rpow_add
            (mul_nonneg (div_nonneg zero_le_two hq0.le) hE.le)
            (mul_nonneg hCq.le (Real.rpow_nonneg hE.le _)) hq.le
        calc (2 ^ q * ((2 / q) ^ q * E ^ q + Cq ^ q * E ^ 2)) ^ (1 / q)
            ≤ (2 ^ q * ((2 / q) * E + Cq * E ^ (2 / q)) ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg zero_le_two _)) (one_div_pos.mpr hq0).le
          _ = 2 * ((2 / q) * E + Cq * E ^ (2 / q)) := by
              rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity),
                mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        hint_le (one_div_pos.mpr hq0).le).trans hsub_add
    · simp only [hq2, ↓reduceIte]
      push Not at hq2
      have hpt : ∀ r, |u r| ^ q ≤ ((1 + u r) ^ (q / 2) - 1) ^ 2 := fun r => by
        have h := mazur_large (hu_nn r) zero_le_one hq2
        simpa only [add_sub_cancel_left, Real.one_rpow] using h
      have hint : Integrable (fun r => |u r| ^ q) μ :=
        hv_sq_int.mono' ((continuous_abs.measurable.comp hu_m).pow_const q).aestronglyMeasurable (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact hpt r)
      refine ⟨hint, ?_⟩
      have hle : (∫ r, |u r| ^ q ∂μ) ≤ E ^ 2 := by
        calc (∫ r, |u r| ^ q ∂μ) ≤ ∫ r, ((1 + u r) ^ (q / 2) - 1) ^ 2 ∂μ := integral_mono_ae hint hv_sq_int (ae_of_all _ hpt)
          _ = ‖vL2‖ ^ 2 := hv_sq
          _ ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      calc (∫ r, |u r| ^ q ∂μ) ^ (1 / q) ≤ (E ^ 2) ^ (1 / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hle (one_div_pos.mpr hq0).le
        _ = E ^ (2 / q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hE.le]; congr 1; push_cast; ring
  -- Define `w_j, z_j, Rp_j, Rr_j` pointwise
  let wf : ℕ → X → ℝ := fun j r => (1 + h j r) ^ (e.p / 2) - 1
  let zf : ℕ → X → ℝ := fun j s => (1 + k j s) ^ (e.r / 2) - 1
  let Rp : ℕ → X → ℝ := fun j r => h j r - (2 / e.p) * wf j r
  let Rr : ℕ → X → ℝ := fun j s => k j s - (2 / e.r) * zf j s
  have hwf_m : ∀ j, Measurable (wf j) := fun j => ((measurable_const.add (hh_m j)).pow_const _).sub measurable_const
  have hzf_m : ∀ j, Measurable (zf j) := fun j => ((measurable_const.add (hk_m j)).pow_const _).sub measurable_const
  have hRp_m : ∀ j, Measurable (Rp j) := fun j => (hh_m j).sub ((hwf_m j).const_mul _)
  have hRr_m : ∀ j, Measurable (Rr j) := fun j => (hk_m j).sub ((hzf_m j).const_mul _)
  have hRp_pt : ∀ j r, |Rp j r| ≤ Cp * (wf j r) ^ 2 ∧
      |Rp j r| ≤ Cp * (if e.p < 2 then |wf j r| ^ (2 / e.p) else |wf j r|) := fun j r => by
    have h := hRp_bd (1 + h j r) (hh_nn j r)
    simpa only [add_sub_cancel_left, wf, Rp] using h
  have hRr_pt : ∀ j s, |Rr j s| ≤ Cr * (zf j s) ^ 2 ∧
      |Rr j s| ≤ Cr * (if e.r < 2 then |zf j s| ^ (2 / e.r) else |zf j s|) := fun j s => by
    have h := hRr_bd (1 + k j s) (hk_nn j s)
    simpa only [add_sub_cancel_left, zf, Rr] using h
  -- Helper: pull `MemLp (F₀.1 * g ‖·‖) (ofReal p) volume` from `Integrable (|g|^p) D.μ`
  have hmemLp_of_μ : ∀ (g : X → ℝ), Measurable g → Integrable (fun r => |g r| ^ e.p) D.μ →
      MemLp (fun y : Space n => F₀.1 y * g (D.ρ y)) (ENNReal.ofReal e.p) volume := by
    intro g hg_m hg_int
    have hga : Measurable (fun r => |g r| ^ e.p) := (continuous_abs.measurable.comp hg_m).pow_const e.p
    refine ⟨(hF1_meas.mul (hg_m.comp D.meas)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hfin : (∫⁻ y : Space n, ‖F₀.1 y * g (D.ρ y)‖ₑ ^ e.p) < ⊤ := by
      have hsup : (∫⁻ y : Space n, ‖F₀.1 y * g (D.ρ y)‖ₑ ^ e.p) =
          ⨆ N : ℕ, ∫⁻ y : Space n, ENNReal.ofReal (min (|g (D.ρ y)| ^ e.p) (N : ℝ) * F₀.1 y ^ e.p) := by
        rw [← lintegral_iSup
          (f := fun (N : ℕ) (y : Space n) => ENNReal.ofReal (min (|g (D.ρ y)| ^ e.p) (N : ℝ) * F₀.1 y ^ e.p))
          (fun N => (((hga.min measurable_const).comp D.meas).mul
            (hF1_meas.pow_const e.p)).ennreal_ofReal)
          (fun i j hij y => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (min_le_min_left _ (Nat.cast_le.mpr hij)) (Real.rpow_nonneg (hF₀_nn y).1 _)))]
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          abs_mul, abs_of_nonneg (hF₀_nn y).1, Real.mul_rpow (hF₀_nn y).1 (abs_nonneg _), mul_comm]
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge (|g (D.ρ y)| ^ e.p)
          exact (le_of_eq (by rw [min_eq_left hN])).trans
            (le_iSup (fun k : ℕ => ENNReal.ofReal (min (|g (D.ρ y)| ^ e.p) (k : ℝ) * F₀.1 y ^ e.p)) N)
        · exact iSup_le fun N => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
      rw [hsup]
      refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ r, |g r| ^ e.p ∂D.μ))
      have hintN : Integrable (fun y : Space n => min (|g (D.ρ y)| ^ e.p) (N : ℝ) * F₀.1 y ^ e.p) volume := by
        have hF1_p : Integrable (fun y : Space n => F₀.1 y ^ e.p) volume :=
          (moment_int hp0 hF₀_unit.1).congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y).1])
        refine (hF1_p.const_mul (N : ℝ)).mono'
          (((hga.min measurable_const).comp D.meas).mul (hF1_meas.pow_const e.p)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        have hnn1 : 0 ≤ min (|g (D.ρ y)| ^ e.p) (N : ℝ) := le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N)
        rw [Real.norm_of_nonneg (mul_nonneg hnn1 (Real.rpow_nonneg (hF₀_nn y).1 _))]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (hF₀_nn y).1 _)
      rw [← ofReal_integral_eq_lintegral_ofReal hintN
        (ae_of_all _ fun y => mul_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N))
          (Real.rpow_nonneg (hF₀_nn y).1 _)),
        hlift1 (fun r => min (|g r| ^ e.p) (N : ℝ)) (hga.min measurable_const)]
      apply ENNReal.ofReal_le_ofReal
      refine integral_mono_ae ?_ hg_int (ae_of_all _ fun r => min_le_left _ _)
      exact Integrable.of_bound (hga.min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N))]
          exact min_le_right _ _)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hfin.ne
  have hmemLp_of_ν : ∀ (g : X → ℝ), Measurable g → Integrable (fun s => |g s| ^ e.r) D.ν →
      MemLp (fun y : Space n => F₀.2 y * g (D.ρ y)) (ENNReal.ofReal e.r) volume := by
    intro g hg_m hg_int
    have hga : Measurable (fun s => |g s| ^ e.r) := (continuous_abs.measurable.comp hg_m).pow_const e.r
    refine ⟨(hF2_meas.mul (hg_m.comp D.meas)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    have hfin : (∫⁻ y : Space n, ‖F₀.2 y * g (D.ρ y)‖ₑ ^ e.r) < ⊤ := by
      have hsup : (∫⁻ y : Space n, ‖F₀.2 y * g (D.ρ y)‖ₑ ^ e.r) =
          ⨆ N : ℕ, ∫⁻ y : Space n, ENNReal.ofReal (min (|g (D.ρ y)| ^ e.r) (N : ℝ) * F₀.2 y ^ e.r) := by
        rw [← lintegral_iSup
          (f := fun (N : ℕ) (y : Space n) => ENNReal.ofReal (min (|g (D.ρ y)| ^ e.r) (N : ℝ) * F₀.2 y ^ e.r))
          (fun N => (((hga.min measurable_const).comp D.meas).mul
            (hF2_meas.pow_const e.r)).ennreal_ofReal)
          (fun i j hij y => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (min_le_min_left _ (Nat.cast_le.mpr hij)) (Real.rpow_nonneg (hF₀_nn y).2 _)))]
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
          abs_mul, abs_of_nonneg (hF₀_nn y).2, Real.mul_rpow (hF₀_nn y).2 (abs_nonneg _), mul_comm]
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge (|g (D.ρ y)| ^ e.r)
          exact (le_of_eq (by rw [min_eq_left hN])).trans
            (le_iSup (fun k : ℕ => ENNReal.ofReal (min (|g (D.ρ y)| ^ e.r) (k : ℝ) * F₀.2 y ^ e.r)) N)
        · exact iSup_le fun N => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
      rw [hsup]
      refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ s, |g s| ^ e.r ∂D.ν))
      have hintN : Integrable (fun y : Space n => min (|g (D.ρ y)| ^ e.r) (N : ℝ) * F₀.2 y ^ e.r) volume := by
        have hF2_r : Integrable (fun y : Space n => F₀.2 y ^ e.r) volume :=
          (moment_int hr0 hF₀_unit.2.1).congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hF₀_nn y).2])
        refine (hF2_r.const_mul (N : ℝ)).mono'
          (((hga.min measurable_const).comp D.meas).mul (hF2_meas.pow_const e.r)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        have hnn1 : 0 ≤ min (|g (D.ρ y)| ^ e.r) (N : ℝ) := le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N)
        rw [Real.norm_of_nonneg (mul_nonneg hnn1 (Real.rpow_nonneg (hF₀_nn y).2 _))]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (hF₀_nn y).2 _)
      rw [← ofReal_integral_eq_lintegral_ofReal hintN
        (ae_of_all _ fun y => mul_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N))
          (Real.rpow_nonneg (hF₀_nn y).2 _)),
        hlift2 (fun s => min (|g s| ^ e.r) (N : ℝ)) (hga.min measurable_const)]
      apply ENNReal.ofReal_le_ofReal
      refine integral_mono_ae ?_ hg_int (ae_of_all _ fun s => min_le_left _ _)
      exact Integrable.of_bound (hga.min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun s => by
          rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg N))]
          exact min_le_right _ _)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hr0).le hfin.ne
  -- Helper: bound `‖R_q‖_{L^q}` when `q < 2`
  have hRp_Lq : e.p < 2 → ∀ j, Integrable (fun r => |Rp j r| ^ e.p) D.μ ∧
      (∫ r, |Rp j r| ^ e.p ∂D.μ) ^ (1 / e.p) ≤ Cp * (ε j) ^ (2 / e.p) := fun hp2 j => by
    have hv_sq : (∫ r, (wf j r) ^ 2 ∂D.μ) = ‖wL2 j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((hw_ae j).symm.mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, ← hr, sq])
    have hv_sq_int : Integrable (fun r => (wf j r) ^ 2) D.μ :=
      ((Lp.memLp (wL2 j)).integrable_sq).congr ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [hr])
    have hpt : ∀ r, |Rp j r| ^ e.p ≤ Cp ^ e.p * (wf j r) ^ 2 := fun r => by
      have h1 := (hRp_pt j r).2; simp only [hp2, ↓reduceIte] at h1
      calc |Rp j r| ^ e.p ≤ (Cp * |wf j r| ^ (2 / e.p)) ^ e.p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
        _ = Cp ^ e.p * (wf j r) ^ 2 := by
            rw [Real.mul_rpow hCp.le (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
              div_mul_cancel₀ _ hp0.ne', Real.rpow_two, sq_abs]
    have hint : Integrable (fun r => |Rp j r| ^ e.p) D.μ :=
      (hv_sq_int.const_mul _).mono' ((continuous_abs.measurable.comp (hRp_m j)).pow_const e.p).aestronglyMeasurable (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt r)
    refine ⟨hint, ?_⟩
    have hle : (∫ r, |Rp j r| ^ e.p ∂D.μ) ≤ Cp ^ e.p * (ε j) ^ 2 := by
      calc (∫ r, |Rp j r| ^ e.p ∂D.μ) ≤ ∫ r, Cp ^ e.p * (wf j r) ^ 2 ∂D.μ :=
            integral_mono_ae hint (hv_sq_int.const_mul _) (ae_of_all _ hpt)
        _ = Cp ^ e.p * ‖wL2 j‖ ^ 2 := by rw [integral_const_mul, hv_sq]
        _ ≤ Cp ^ e.p * (ε j) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le j) 2) (Real.rpow_nonneg hCp.le _)
    calc (∫ r, |Rp j r| ^ e.p ∂D.μ) ^ (1 / e.p) ≤ (Cp ^ e.p * (ε j) ^ 2) ^ (1 / e.p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hle (one_div_pos.mpr hp0).le
      _ = Cp * (ε j) ^ (2 / e.p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hCp.le _) (sq_nonneg _), ← Real.rpow_mul hCp.le,
            mul_one_div_cancel hp0.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (hε_pos j).le]
          congr 2; push_cast; ring
  have hRr_Lr : e.r < 2 → ∀ j, Integrable (fun s => |Rr j s| ^ e.r) D.ν ∧
      (∫ s, |Rr j s| ^ e.r ∂D.ν) ^ (1 / e.r) ≤ Cr * (ε j) ^ (2 / e.r) := fun hr2 j => by
    have hv_sq : (∫ s, (zf j s) ^ 2 ∂D.ν) = ‖zL2 j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((hz_ae j).symm.mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, ← hs, sq])
    have hv_sq_int : Integrable (fun s => (zf j s) ^ 2) D.ν :=
      ((Lp.memLp (zL2 j)).integrable_sq).congr ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [hs])
    have hpt : ∀ s, |Rr j s| ^ e.r ≤ Cr ^ e.r * (zf j s) ^ 2 := fun s => by
      have h1 := (hRr_pt j s).2; simp only [hr2, ↓reduceIte] at h1
      calc |Rr j s| ^ e.r ≤ (Cr * |zf j s| ^ (2 / e.r)) ^ e.r := Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
        _ = Cr ^ e.r * (zf j s) ^ 2 := by
            rw [Real.mul_rpow hCr.le (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
              div_mul_cancel₀ _ hr0.ne', Real.rpow_two, sq_abs]
    have hint : Integrable (fun s => |Rr j s| ^ e.r) D.ν :=
      (hv_sq_int.const_mul _).mono' ((continuous_abs.measurable.comp (hRr_m j)).pow_const e.r).aestronglyMeasurable (ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt s)
    refine ⟨hint, ?_⟩
    have hle : (∫ s, |Rr j s| ^ e.r ∂D.ν) ≤ Cr ^ e.r * (ε j) ^ 2 := by
      calc (∫ s, |Rr j s| ^ e.r ∂D.ν) ≤ ∫ s, Cr ^ e.r * (zf j s) ^ 2 ∂D.ν :=
            integral_mono_ae hint (hv_sq_int.const_mul _) (ae_of_all _ hpt)
        _ = Cr ^ e.r * ‖zL2 j‖ ^ 2 := by rw [integral_const_mul, hv_sq]
        _ ≤ Cr ^ e.r * (ε j) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz_le j) 2) (Real.rpow_nonneg hCr.le _)
    calc (∫ s, |Rr j s| ^ e.r ∂D.ν) ^ (1 / e.r) ≤ (Cr ^ e.r * (ε j) ^ 2) ^ (1 / e.r) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hle (one_div_pos.mpr hr0).le
      _ = Cr * (ε j) ^ (2 / e.r) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hCr.le _) (sq_nonneg _), ← Real.rpow_mul hCr.le,
            mul_one_div_cancel hr0.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (hε_pos j).le]
          congr 2; push_cast; ring
  -- Now split cleanly into the 3 exhaustive cases (`p < 2 ∧ r < 2`, `p < 2 ∧ 2 ≤ r`, `2 ≤ p ∧ r < 2`)!
  have hinner_scale : ∀ j, ((4 / (e.p * e.r)) * ⟪wL2 j, D.C (zL2 j)⟫) / (ε j) ^ 2 =
      (4 / (e.p * e.r)) * ⟪(ε j)⁻¹ • wL2 j, D.C ((ε j)⁻¹ • zL2 j)⟫ := fun j => by
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp [(hε_pos j).ne']
  by_cases hp2 : e.p < 2
  · -- `p < 2`: telescope `h k = Rp * k + (2/p) * wf * k`
    have hwf_Lp : ∀ j, Integrable (fun r => |wf j r| ^ e.p) D.μ ∧
        (∫ r, |wf j r| ^ e.p ∂D.μ) ^ (1 / e.p) ≤ ε j := fun j => by
      have hmem := (Lp.memLp (wL2 j)).mono_exponent (show ENNReal.ofReal e.p ≤ 2 by
        rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le)
      have hint : Integrable (fun r => |wf j r| ^ e.p) D.μ :=
        (moment_int hp0 hmem).congr ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [Real.norm_eq_abs, hr])
      refine ⟨hint, ?_⟩
      have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := ENNReal.ofReal e.p) (q := 2)
        (show ENNReal.ofReal e.p ≤ 2 by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le)
        (Lp.aestronglyMeasurable (wL2 j)) (μ := D.μ)
      have hle_r := ENNReal.toReal_mono (Lp.memLp (wL2 j)).2.ne hle
      have hL : (eLpNorm (wL2 j : X → ℝ) (ENNReal.ofReal e.p) D.μ).toReal =
          (∫ r, |wf j r| ^ e.p ∂D.μ) ^ (1 / e.p) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
        congr 1
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hint.1]
        congr 1
        refine lintegral_congr_ae ((hw_ae j).mono fun r hr => ?_)
        dsimp only at hr ⊢
        rw [hr, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      rw [hL] at hle_r
      exact hle_r.trans (hw_le j)
    have hfwf_mem : ∀ j, MemLp (fun y : Space n => F₀.1 y * wf j (D.ρ y)) (ENNReal.ofReal e.p) volume :=
      fun j => hmemLp_of_μ (wf j) (hwf_m j) (hwf_Lp j).1
    have hfRp_mem : ∀ j, MemLp (fun y : Space n => F₀.1 y * Rp j (D.ρ y)) (ENNReal.ofReal e.p) volume :=
      fun j => hmemLp_of_μ (Rp j) (hRp_m j) (hRp_Lq hp2 j).1
    -- Term 1: `((sharpConst e)⁻¹ * pairing(F₀.1 * Rp_j, F₀.2 * k_j)) / ε_j² → 0`
    have hT1_zero : Tendsto (fun j =>
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * Rp j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y))) / (ε j) ^ 2)
        atTop (𝓝 0) := by
      have hk_bd := fun j => hslot_norm e.r D.ν (k j) (zL2 j) (ε j) Cr hr_gt (hε_pos j) hCr
        (hk_m j) (hk_nn j) (fun s => (hRr_pt j s).2) (hz_ae j) (hz_le j)
      have hdom_lim : Tendsto (fun j =>
          Cp * (ε j) ^ (2 / e.p - 2) * (if e.r < 2 then 2 * ((2 / e.r) * ε j + Cr * (ε j) ^ (2 / e.r)) else (ε j) ^ (2 / e.r)))
          atTop (𝓝 0) := by
        by_cases hr2 : e.r < 2
        · simp only [hr2, ↓reduceIte]
          have h1 : Tendsto (fun j => (ε j) ^ (2 / e.p - 1)) atTop (𝓝 0) := by
            simpa only [Real.zero_rpow (show (2 / e.p - 1 : ℝ) ≠ 0 by linarith [(one_lt_div hp0).mpr hp2])] using
              hε_zero.rpow_const (p := 2 / e.p - 1) (Or.inr (by linarith [(one_lt_div hp0).mpr hp2]))
          have h2 : Tendsto (fun j => (ε j) ^ (2 / e.p + 2 / e.r - 2)) atTop (𝓝 0) := by
            have hexp : 0 < 2 / e.p + 2 / e.r - 2 := by
              rw [div_eq_mul_one_div (2 : ℝ) e.p, div_eq_mul_one_div (2 : ℝ) e.r]; linarith only [hinv_sum]
            simpa only [Real.zero_rpow hexp.ne'] using hε_zero.rpow_const (p := 2 / e.p + 2 / e.r - 2) (Or.inr hexp.le)
          have hsum := ((h1.const_mul (Cp * 2 * (2 / e.r))).add (h2.const_mul (Cp * 2 * Cr)))
          simp only [mul_zero, add_zero] at hsum
          refine hsum.congr fun j => ?_
          have hε := hε_pos j
          have ha : (ε j) ^ (2 / e.p - 2) * ε j = (ε j) ^ (2 / e.p - 1) := by
            rw [← Real.rpow_add_one hε.ne']; congr 1; ring
          have hb : (ε j) ^ (2 / e.p - 2) * (ε j) ^ (2 / e.r) = (ε j) ^ (2 / e.p + 2 / e.r - 2) := by
            rw [← Real.rpow_add hε]; congr 1; ring
          calc Cp * 2 * (2 / e.r) * (ε j) ^ (2 / e.p - 1) + Cp * 2 * Cr * (ε j) ^ (2 / e.p + 2 / e.r - 2)
              = Cp * 2 * (2 / e.r) * ((ε j) ^ (2 / e.p - 2) * ε j) +
                  Cp * 2 * Cr * ((ε j) ^ (2 / e.p - 2) * (ε j) ^ (2 / e.r)) := by rw [ha, hb]
            _ = Cp * (ε j) ^ (2 / e.p - 2) * (2 * (2 / e.r * ε j + Cr * (ε j) ^ (2 / e.r))) := by ring
        · simp only [hr2, ↓reduceIte]
          have hexp : 0 < 2 / e.p + 2 / e.r - 2 := by
            rw [div_eq_mul_one_div (2 : ℝ) e.p, div_eq_mul_one_div (2 : ℝ) e.r]; linarith only [hinv_sum]
          have h2 : Tendsto (fun j => Cp * (ε j) ^ (2 / e.p + 2 / e.r - 2)) atTop (𝓝 0) := by
            simpa only [Real.zero_rpow hexp.ne', mul_zero] using
              (hε_zero.rpow_const (p := 2 / e.p + 2 / e.r - 2) (Or.inr hexp.le)).const_mul Cp
          refine h2.congr fun j => ?_
          rw [mul_assoc, ← Real.rpow_add (hε_pos j)]; congr 2; ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim (fun _ => norm_nonneg _) fun j => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hε_pos j))]
      have hp1 := hpair_bd (Rp j) (k j) (hRp_m j) (hk_m j) (hfRp_mem j) (hgk_mem j)
      have hmul := mul_le_mul (hRp_Lq hp2 j).2 (hk_bd j).2
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (mul_nonneg hCp.le (Real.rpow_nonneg (hε_pos j).le _))
      have hdiv := div_le_div_of_nonneg_right (hp1.trans hmul) (sq_nonneg (ε j))
      refine hdiv.trans_eq ?_
      have hpow : (ε j) ^ (2 / e.p) / (ε j) ^ 2 = (ε j) ^ (2 / e.p - 2) := by
        rw [Real.rpow_sub (hε_pos j), Real.rpow_two]
      rw [mul_div_right_comm, mul_div_assoc, hpow, mul_assoc]
    by_cases hr2 : e.r < 2
    · -- Subcase 1a: `p < 2 ∧ r < 2`
      have hzf_Lr : ∀ j, Integrable (fun s => |zf j s| ^ e.r) D.ν := fun j => by
        have hmem := (Lp.memLp (zL2 j)).mono_exponent (show ENNReal.ofReal e.r ≤ 2 by
          rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hr2.le)
        exact (moment_int hr0 hmem).congr ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [Real.norm_eq_abs, hs])
      have hgzf_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * zf j (D.ρ y)) (ENNReal.ofReal e.r) volume :=
        fun j => hmemLp_of_ν (zf j) (hzf_m j) (hzf_Lr j)
      have hgRr_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * Rr j (D.ρ y)) (ENNReal.ofReal e.r) volume :=
        fun j => hmemLp_of_ν (Rr j) (hRr_m j) (hRr_Lr hr2 j).1
      -- Term 2: `(2/p) * ((sharpConst e)⁻¹ * pairing(F₀.1 * wf_j, F₀.2 * Rr_j)) / ε_j² → 0`
      have hT2_zero : Tendsto (fun j =>
          (2 / e.p) * (((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * Rr j (D.ρ y))) / (ε j) ^ 2))
          atTop (𝓝 0) := by
        have hexp : 0 < 2 / e.r - 1 := by linarith [(one_lt_div hr0).mpr hr2]
        have hdom_lim : Tendsto (fun j => (2 / e.p) * Cr * (ε j) ^ (2 / e.r - 1)) atTop (𝓝 0) := by
          simpa only [Real.zero_rpow hexp.ne', mul_zero] using
            (hε_zero.rpow_const (p := 2 / e.r - 1) (Or.inr hexp.le)).const_mul ((2 / e.p) * Cr)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim (fun _ => norm_nonneg _) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos (sq_pos_of_pos (hε_pos j))]
        have hp2' := hpair_bd (wf j) (Rr j) (hwf_m j) (hRr_m j) (hfwf_mem j) (hgRr_mem j)
        have hmul := mul_le_mul (hwf_Lp j).2 (hRr_Lr hr2 j).2
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) (hε_pos j).le
        have hle := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hp2'.trans hmul) (sq_nonneg (ε j))) (by positivity : (0 : ℝ) ≤ 2 / e.p)
        refine hle.trans_eq ?_
        have hpow : ε j * (ε j) ^ (2 / e.r) / (ε j) ^ 2 = (ε j) ^ (2 / e.r - 1) := by
          have hε := hε_pos j
          rw [Real.rpow_sub hε, Real.rpow_one, sq]; field_simp [hε.ne']
        calc 2 / e.p * (ε j * (Cr * (ε j) ^ (2 / e.r)) / (ε j) ^ 2)
            = 2 / e.p * Cr * (ε j * (ε j) ^ (2 / e.r) / (ε j) ^ 2) := by ring
          _ = 2 / e.p * Cr * (ε j) ^ (2 / e.r - 1) := by rw [hpow]
      -- Combine: `pairing(h, k) = pairing(Rp, k) + (2/p) * pairing(wf, Rr) + (4/(pr)) * sharpConst * ⟪wL2, D.C zL2⟫`
      have htot_lim := (hT1_zero.add hT2_zero).add hmain_lim
      simp only [zero_add] at htot_lim
      refine htot_lim.congr fun j => ?_
      have hdecomp1 : e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) =
          e.pairing (fun y => F₀.1 y * Rp j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) +
          (2 / e.p) * e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) := by
        have h1 := e.pairing_integrable (hfRp_mem j) (hgk_mem j)
        have h2 := e.pairing_integrable (hfwf_mem j) (hgk_mem j)
        unfold Exponents.pairing
        rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [Pi.add_apply]
        have hh_eq : h j (D.ρ y) = Rp j (D.ρ y) + (2 / e.p) * wf j (D.ρ y) := by dsimp [Rp]; ring
        rw [hh_eq]; ring
      have hdecomp2 : e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) =
          e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * Rr j (D.ρ y)) +
          (2 / e.r) * e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * zf j (D.ρ y)) := by
        have h1 := pairing_integrable_prod e (hfwf_mem j) (hgRr_mem j)
        have h2 := pairing_integrable_prod e (hfwf_mem j) (hgzf_mem j)
        rw [pairing_eq_integral_prod e (hfwf_mem j) (hgk_mem j),
          pairing_eq_integral_prod e (hfwf_mem j) (hgRr_mem j),
          pairing_eq_integral_prod e (hfwf_mem j) (hgzf_mem j),
          ← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only [Pi.add_apply]
        have hk_eq : k j (D.ρ p.2) = Rr j (D.ρ p.2) + (2 / e.r) * zf j (D.ρ p.2) := by dsimp [Rr]; ring
        rw [hk_eq]; ring
      have hinner_j := D.joint (hwf_m j) (hzf_m j)
        (wL2 j) (zL2 j) (hw_ae j) (hz_ae j) (hfwf_mem j) (hgzf_mem j)
      rw [hdecomp1, hdecomp2, hinner_j, ← hinner_scale j]
      field_simp [hsc_pos.ne', (hε_pos j).ne', hp0.ne', hr0.ne']; ring
    · -- Subcase 1b: `p < 2 ∧ 2 ≤ r` (`k_j ∈ L^r(D.ν) ↪ L^2(D.ν)` AND `Rr_j ∈ L^2(D.ν)` weakly null!)
      push Not at hr2
      have hRr_L2 : ∀ j, MemLp (Rr j) 2 D.ν := fun j => by
        refine ((Lp.memLp (zL2 j)).const_mul Cr).mono (hRr_m j).aestronglyMeasurable ?_
        filter_upwards [hz_ae j] with s hs
        have h1 := (hRr_pt j s).2; simp only [hr2.not_gt, ↓reduceIte] at h1

        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hCr, hs]
        exact h1
      let rL2 : ℕ → Lp ℝ 2 D.ν := fun j => (hRr_L2 j).toLp (Rr j)
      have hrL2_norm : ∀ j, ‖rL2 j‖ ≤ Cr * ε j := fun j => by
        have hsq : ‖rL2 j‖ ^ 2 ≤ (Cr * ε j) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hsq_z : (∫ s, (zf j s) ^ 2 ∂D.ν) = ‖zL2 j‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ((hz_ae j).symm.mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, ← hs, sq])
          have hint_z : Integrable (fun s => (zf j s) ^ 2) D.ν :=
            ((Lp.memLp (zL2 j)).integrable_sq).congr ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [hs])
          have hint_r : Integrable (fun s => (Rr j s) ^ 2) D.ν :=
            ((Lp.memLp (rL2 j)).integrable_sq).congr ((hRr_L2 j).coeFn_toLp.mono fun s hs => by dsimp only at hs ⊢; rw [hs])
          calc ∫ s, ⟪rL2 j s, rL2 j s⟫ ∂D.ν
              = ∫ s, (Rr j s) ^ 2 ∂D.ν := integral_congr_ae ((hRr_L2 j).coeFn_toLp.mono fun s hs => by
                  dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, hs, sq])
            _ ≤ ∫ s, Cr ^ 2 * (zf j s) ^ 2 ∂D.ν := integral_mono_ae hint_r (hint_z.const_mul _)
                (ae_of_all _ fun s => by
                  dsimp only
                  have h1 := (hRr_pt j s).2; simp only [hr2.not_gt, ↓reduceIte] at h1
                  rw [← sq_abs (Rr j s), ← sq_abs (zf j s), ← mul_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
            _ = Cr ^ 2 * ‖zL2 j‖ ^ 2 := by rw [integral_const_mul, hsq_z]
            _ ≤ Cr ^ 2 * (ε j) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz_le j) 2) (sq_nonneg _)
            _ = (Cr * ε j) ^ 2 := by ring
        nlinarith [norm_nonneg (rL2 j), mul_pos hCr (hε_pos j)]
      have hrL2_weak0 : ∀ w : Lp ℝ 2 D.ν, Tendsto (fun j => ⟪(ε j)⁻¹ • rL2 j, w⟫) atTop (𝓝 0) := by
        refine weak_null_of_L1_tendsto_zero (M := Cr) hCr.le (fun j => by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
          calc (ε j)⁻¹ * ‖rL2 j‖ ≤ (ε j)⁻¹ * (Cr * ε j) := mul_le_mul_of_nonneg_left (hrL2_norm j) (inv_nonneg.mpr (hε_pos j).le)
            _ = Cr := by field_simp [(hε_pos j).ne']) ?_
        have hlim : Tendsto (fun j => Cr * ε j) atTop (𝓝 0) := by
          simpa only [mul_zero] using hε_zero.const_mul Cr
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ => integral_nonneg fun _ => abs_nonneg _) fun j => ?_
        have hsq_z : (∫ s, (zf j s) ^ 2 ∂D.ν) = ‖zL2 j‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ((hz_ae j).symm.mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, ← hs, sq])
        have hint_z : Integrable (fun s => (zf j s) ^ 2) D.ν :=
          ((Lp.memLp (zL2 j)).integrable_sq).congr ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [hs])
        have hint_u : Integrable (fun s => |((ε j)⁻¹ • rL2 j) s|) D.ν :=
          ((Lp.memLp ((ε j)⁻¹ • rL2 j)).integrable one_le_two).norm
        calc ∫ s, |((ε j)⁻¹ • rL2 j) s| ∂D.ν
            ≤ ∫ s, (ε j)⁻¹ * (Cr * (zf j s) ^ 2) ∂D.ν := by
              refine integral_mono_ae hint_u ((hint_z.const_mul Cr).const_mul (ε j)⁻¹) ?_
              filter_upwards [Lp.coeFn_smul (ε j)⁻¹ (rL2 j), (hRr_L2 j).coeFn_toLp] with s hs1 hs2
              rw [hs1, Pi.smul_apply, smul_eq_mul, hs2, abs_mul, abs_of_pos (inv_pos.mpr (hε_pos j))]
              exact mul_le_mul_of_nonneg_left (hRr_pt j s).1 (inv_nonneg.mpr (hε_pos j).le)
          _ = (ε j)⁻¹ * (Cr * ‖zL2 j‖ ^ 2) := by rw [integral_const_mul, integral_const_mul, hsq_z]
          _ ≤ (ε j)⁻¹ * (Cr * (ε j) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hz_le j) 2) hCr.le) (inv_nonneg.mpr (hε_pos j).le)
          _ = Cr * ε j := by field_simp [(hε_pos j).ne']
      have hkL2 : ∀ j, (((rL2 j + (2 / e.r) • zL2 j : Lp ℝ 2 D.ν) : X → ℝ)) =ᵐ[D.ν] k j := fun j => by
        filter_upwards [Lp.coeFn_add (rL2 j) ((2 / e.r) • zL2 j),
          Lp.coeFn_smul (2 / e.r) (zL2 j), (hRr_L2 j).coeFn_toLp, hz_ae j] with s h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
        dsimp only [Rr]; ring
      have hT2_zero : Tendsto (fun j =>
          (2 / e.p) * ⟪(ε j)⁻¹ • wL2 j, D.C ((ε j)⁻¹ • rL2 j)⟫) atTop (𝓝 0) := by
        have h := compact_op_inner_tendsto D.C D.compactC (v := fun j => (ε j)⁻¹ • rL2 j) (V := 0) (M := max 1 Cr) (by positivity)
          (fun j => (hW_bd j).trans (le_max_left _ _))
          (fun j => by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
            calc (ε j)⁻¹ * ‖rL2 j‖ ≤ (ε j)⁻¹ * (Cr * ε j) :=
                  mul_le_mul_of_nonneg_left (hrL2_norm j) (inv_nonneg.mpr (hε_pos j).le)
              _ = Cr := by field_simp [(hε_pos j).ne']
              _ ≤ max 1 Cr := le_max_right _ _)
          hweakW (fun w => by simpa only [inner_zero_left] using hrL2_weak0 w)
        simpa only [map_zero, inner_zero_right, mul_zero] using h.const_mul (2 / e.p)
      have htot_lim := (hT1_zero.add hT2_zero).add hmain_lim
      simp only [zero_add] at htot_lim
      refine htot_lim.congr fun j => ?_
      have hdecomp1 : e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) =
          e.pairing (fun y => F₀.1 y * Rp j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) +
          (2 / e.p) * e.pairing (fun y => F₀.1 y * wf j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) := by
        have h1 := e.pairing_integrable (hfRp_mem j) (hgk_mem j)
        have h2 := e.pairing_integrable (hfwf_mem j) (hgk_mem j)
        unfold Exponents.pairing
        rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [Pi.add_apply]
        have hh_eq : h j (D.ρ y) = Rp j (D.ρ y) + (2 / e.p) * wf j (D.ρ y) := by dsimp [Rp]; ring
        rw [hh_eq]; ring
      have hinner_j := D.joint (hwf_m j) (hk_m j)
        (wL2 j) (rL2 j + (2 / e.r) • zL2 j) (hw_ae j) (hkL2 j) (hfwf_mem j) (hgk_mem j)
      have hscale_r : ⟪(ε j)⁻¹ • wL2 j, D.C ((ε j)⁻¹ • rL2 j)⟫ = ⟪wL2 j, D.C (rL2 j)⟫ / (ε j) ^ 2 := by
        rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
        field_simp [(hε_pos j).ne']
      rw [hscale_r, ← hinner_scale j, hdecomp1, hinner_j, map_add, map_smul, inner_add_right, inner_smul_right]
      field_simp [hsc_pos.ne', (hε_pos j).ne', hp0.ne', hr0.ne']
      ring
  · -- Case 2: `2 ≤ p` (hence `r < 2` since `1/p + 1/r > 1`!)
    push Not at hp2
    have hr2 : e.r < 2 := by
      have h1 : 1 / e.p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      have h2 : 1 / 2 < 1 / e.r := by linarith
      exact (one_div_lt_one_div two_pos hr0).mp h2
    have hzf_Lr : ∀ j, Integrable (fun s => |zf j s| ^ e.r) D.ν := fun j => by
      have hmem := (Lp.memLp (zL2 j)).mono_exponent (show ENNReal.ofReal e.r ≤ 2 by
        rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hr2.le)
      exact (moment_int hr0 hmem).congr ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [Real.norm_eq_abs, hs])
    have hgzf_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * zf j (D.ρ y)) (ENNReal.ofReal e.r) volume :=
      fun j => hmemLp_of_ν (zf j) (hzf_m j) (hzf_Lr j)
    have hgRr_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * Rr j (D.ρ y)) (ENNReal.ofReal e.r) volume :=
      fun j => hmemLp_of_ν (Rr j) (hRr_m j) (hRr_Lr hr2 j).1
    -- Term 1: `((sharpConst e)⁻¹ * pairing(F₀.1 * h_j, F₀.2 * Rr_j)) / ε_j² → 0`
    have hT1_zero : Tendsto (fun j =>
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * Rr j (D.ρ y))) / (ε j) ^ 2)
        atTop (𝓝 0) := by
      have hh_bd := fun j => hslot_norm e.p D.μ (h j) (wL2 j) (ε j) Cp hp_gt (hε_pos j) hCp
        (hh_m j) (hh_nn j) (fun r => (hRp_pt j r).2) (hw_ae j) (hw_le j)
      have hexp : 0 < 2 / e.p + 2 / e.r - 2 := by
        rw [div_eq_mul_one_div (2 : ℝ) e.p, div_eq_mul_one_div (2 : ℝ) e.r]; linarith only [hinv_sum]
      have hdom_lim : Tendsto (fun j => Cr * (ε j) ^ (2 / e.p + 2 / e.r - 2)) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow hexp.ne', mul_zero] using
          (hε_zero.rpow_const (p := 2 / e.p + 2 / e.r - 2) (Or.inr hexp.le)).const_mul Cr
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim (fun _ => norm_nonneg _) fun j => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hε_pos j))]
      have h1 := hpair_bd (h j) (Rr j) (hh_m j) (hRr_m j) (hfh_mem j) (hgRr_mem j)
      have hh2 := (hh_bd j).2; simp only [hp2.not_gt, ↓reduceIte] at hh2
      have hmul := mul_le_mul hh2 (hRr_Lr hr2 j).2
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (hε_pos j).le _)
      have hdiv := div_le_div_of_nonneg_right (h1.trans hmul) (sq_nonneg (ε j))
      refine hdiv.trans_eq ?_
      have hε := hε_pos j
      have hpow : (ε j) ^ (2 / e.p) * (ε j) ^ (2 / e.r) / (ε j) ^ 2 = (ε j) ^ (2 / e.p + 2 / e.r - 2) := by
        rw [← Real.rpow_add hε, Real.rpow_sub hε, Real.rpow_two]
      calc (ε j) ^ (2 / e.p) * (Cr * (ε j) ^ (2 / e.r)) / (ε j) ^ 2
          = Cr * ((ε j) ^ (2 / e.p) * (ε j) ^ (2 / e.r) / (ε j) ^ 2) := by ring
        _ = Cr * (ε j) ^ (2 / e.p + 2 / e.r - 2) := by rw [hpow]
    -- Term 2: `Rp_j / ε_j ∈ L²(D.μ)` weakly null!
    have hRp_L2 : ∀ j, MemLp (Rp j) 2 D.μ := fun j => by
      refine ((Lp.memLp (wL2 j)).const_mul Cp).mono (hRp_m j).aestronglyMeasurable ?_
      filter_upwards [hw_ae j] with r hr
      have h1 := (hRp_pt j r).2; simp only [hp2.not_gt, ↓reduceIte] at h1

      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hCp, hr]
      exact h1
    let rL2 : ℕ → Lp ℝ 2 D.μ := fun j => (hRp_L2 j).toLp (Rp j)
    have hrL2_norm : ∀ j, ‖rL2 j‖ ≤ Cp * ε j := fun j => by
      have hsq : ‖rL2 j‖ ^ 2 ≤ (Cp * ε j) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq_w : (∫ r, (wf j r) ^ 2 ∂D.μ) = ‖wL2 j‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ((hw_ae j).symm.mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, ← hr, sq])
        have hint_w : Integrable (fun r => (wf j r) ^ 2) D.μ :=
          ((Lp.memLp (wL2 j)).integrable_sq).congr ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [hr])
        have hint_r : Integrable (fun r => (Rp j r) ^ 2) D.μ :=
          ((Lp.memLp (rL2 j)).integrable_sq).congr ((hRp_L2 j).coeFn_toLp.mono fun r hr => by dsimp only at hr ⊢; rw [hr])
        calc ∫ r, ⟪rL2 j r, rL2 j r⟫ ∂D.μ
            = ∫ r, (Rp j r) ^ 2 ∂D.μ := integral_congr_ae ((hRp_L2 j).coeFn_toLp.mono fun r hr => by
                dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, sq])
          _ ≤ ∫ r, Cp ^ 2 * (wf j r) ^ 2 ∂D.μ := integral_mono_ae hint_r (hint_w.const_mul _)
              (ae_of_all _ fun r => by
                dsimp only
                have h1 := (hRp_pt j r).2; simp only [hp2.not_gt, ↓reduceIte] at h1
                rw [← sq_abs (Rp j r), ← sq_abs (wf j r), ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
          _ = Cp ^ 2 * ‖wL2 j‖ ^ 2 := by rw [integral_const_mul, hsq_w]
          _ ≤ Cp ^ 2 * (ε j) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le j) 2) (sq_nonneg _)
          _ = (Cp * ε j) ^ 2 := by ring
      nlinarith [norm_nonneg (rL2 j), mul_pos hCp (hε_pos j)]
    have hrL2_weak0 : ∀ w : Lp ℝ 2 D.μ, Tendsto (fun j => ⟪(ε j)⁻¹ • rL2 j, w⟫) atTop (𝓝 0) := by
      refine weak_null_of_L1_tendsto_zero (M := Cp) hCp.le (fun j => by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
        calc (ε j)⁻¹ * ‖rL2 j‖ ≤ (ε j)⁻¹ * (Cp * ε j) := mul_le_mul_of_nonneg_left (hrL2_norm j) (inv_nonneg.mpr (hε_pos j).le)
          _ = Cp := by field_simp [(hε_pos j).ne']) ?_
      have hlim : Tendsto (fun j => Cp * ε j) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε_zero.const_mul Cp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => integral_nonneg fun _ => abs_nonneg _) fun j => ?_
      have hsq_w : (∫ r, (wf j r) ^ 2 ∂D.μ) = ‖wL2 j‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((hw_ae j).symm.mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, ← hr, sq])
      have hint_w : Integrable (fun r => (wf j r) ^ 2) D.μ :=
        ((Lp.memLp (wL2 j)).integrable_sq).congr ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [hr])
      have hint_u : Integrable (fun r => |((ε j)⁻¹ • rL2 j) r|) D.μ :=
        ((Lp.memLp ((ε j)⁻¹ • rL2 j)).integrable one_le_two).norm
      calc ∫ r, |((ε j)⁻¹ • rL2 j) r| ∂D.μ
          ≤ ∫ r, (ε j)⁻¹ * (Cp * (wf j r) ^ 2) ∂D.μ := by
            refine integral_mono_ae hint_u ((hint_w.const_mul Cp).const_mul (ε j)⁻¹) ?_
            filter_upwards [Lp.coeFn_smul (ε j)⁻¹ (rL2 j), (hRp_L2 j).coeFn_toLp] with r hr1 hr2
            rw [hr1, Pi.smul_apply, smul_eq_mul, hr2, abs_mul, abs_of_pos (inv_pos.mpr (hε_pos j))]
            exact mul_le_mul_of_nonneg_left (hRp_pt j r).1 (inv_nonneg.mpr (hε_pos j).le)
        _ = (ε j)⁻¹ * (Cp * ‖wL2 j‖ ^ 2) := by rw [integral_const_mul, integral_const_mul, hsq_w]
        _ ≤ (ε j)⁻¹ * (Cp * (ε j) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hw_le j) 2) hCp.le) (inv_nonneg.mpr (hε_pos j).le)
        _ = Cp * ε j := by field_simp [(hε_pos j).ne']
    have hhL2 : ∀ j, (((rL2 j + (2 / e.p) • wL2 j : Lp ℝ 2 D.μ) : X → ℝ)) =ᵐ[D.μ] h j := fun j => by
      filter_upwards [Lp.coeFn_add (rL2 j) ((2 / e.p) • wL2 j),
        Lp.coeFn_smul (2 / e.p) (wL2 j), (hRp_L2 j).coeFn_toLp, hw_ae j] with r h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      dsimp only [Rp]; ring
    have hT2_zero : Tendsto (fun j =>
        (2 / e.r) * ⟪(ε j)⁻¹ • rL2 j, D.C ((ε j)⁻¹ • zL2 j)⟫) atTop (𝓝 0) := by
      have h := compact_op_inner_tendsto D.C D.compactC (u := fun j => (ε j)⁻¹ • rL2 j) (U := 0) (M := max 1 Cp) (by positivity)
        (fun j => by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
          calc (ε j)⁻¹ * ‖rL2 j‖ ≤ (ε j)⁻¹ * (Cp * ε j) :=
                mul_le_mul_of_nonneg_left (hrL2_norm j) (inv_nonneg.mpr (hε_pos j).le)
            _ = Cp := by field_simp [(hε_pos j).ne']
            _ ≤ max 1 Cp := le_max_right _ _)
        (fun j => (hZ_bd j).trans (le_max_left _ _))
        (fun w => by simpa only [inner_zero_left] using hrL2_weak0 w) hweakZ
      simpa only [inner_zero_left, mul_zero] using h.const_mul (2 / e.r)
    have htot_lim := (hT1_zero.add hT2_zero).add hmain_lim
    simp only [zero_add] at htot_lim
    refine htot_lim.congr fun j => ?_
    have hdecomp1 : e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * k j (D.ρ y)) =
        e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * Rr j (D.ρ y)) +
        (2 / e.r) * e.pairing (fun y => F₀.1 y * h j (D.ρ y), fun y => F₀.2 y * zf j (D.ρ y)) := by
      have h1 := pairing_integrable_prod e (hfh_mem j) (hgRr_mem j)
      have h2 := pairing_integrable_prod e (hfh_mem j) (hgzf_mem j)
      rw [pairing_eq_integral_prod e (hfh_mem j) (hgk_mem j),
        pairing_eq_integral_prod e (hfh_mem j) (hgRr_mem j),
        pairing_eq_integral_prod e (hfh_mem j) (hgzf_mem j),
        ← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [Pi.add_apply]
      have hk_eq : k j (D.ρ p.2) = Rr j (D.ρ p.2) + (2 / e.r) * zf j (D.ρ p.2) := by dsimp [Rr]; ring
      rw [hk_eq]; ring
    have hinner_j := D.joint (hh_m j) (hzf_m j)
      (rL2 j + (2 / e.p) • wL2 j) (zL2 j) (hhL2 j) (hz_ae j) (hfh_mem j) (hgzf_mem j)
    have hscale_r : ⟪(ε j)⁻¹ • rL2 j, D.C ((ε j)⁻¹ • zL2 j)⟫ = ⟪rL2 j, D.C (zL2 j)⟫ / (ε j) ^ 2 := by
      rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      field_simp [(hε_pos j).ne']
    rw [hscale_r, ← hinner_scale j, hdecomp1, hinner_j, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp [hsc_pos.ne', (hε_pos j).ne', hp0.ne', hr0.ne']
    ring

/-- **Exact Physical Deficit Identity for Radial Pairs (`eq:deficit-id`):**
For any `z ∈ RadialUnit e` and fiber optimizer `F₀ = optimizerOfFields e x`, writing
`h(r) = z.1(r e₀) / F₀.1(r e₀) - 1`, `k(r) = z.2(r e₀) / F₀.2(r e₀) - 1`:
`deficit e z = ∫ mazurCostC e.p (1 + h r) ∂D.μ + ∫ mazurCostC e.r (1 + k s) ∂D.ν -
  (sharpConst e)⁻¹ * e.pairing (F₀.1 * h ‖·‖, F₀.2 * k ‖·‖)`. -/
theorem deficit_eq_scalar_sub_cross_radial {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1))
    (hext : e.extremal (optimizerOfFields e x))
    {z : Pair n} (hz : RadialUnit e z)
    {h k : ℝ → ℝ} (hh_m : Measurable h) (hk_m : Measurable k)
    (hz1_eq : ∀ᵐ y : Space n, z.1 y = (optimizerOfFields e x).1 y * (1 + h ‖y‖))
    (hz2_eq : ∀ᵐ y : Space n, z.2 y = (optimizerOfFields e x).2 y * (1 + k ‖y‖)) :
    let F₀ := optimizerOfFields e x
    Integrable (fun r => mazurCostC e.p ((1 + h r : ℝ) : ℂ)) D.μ ∧
    Integrable (fun s => mazurCostC e.r ((1 + k s : ℝ) : ℂ)) D.ν ∧
    deficit e z =
      (∫ r, mazurCostC e.p ((1 + h r : ℝ) : ℂ) ∂D.μ) +
      (∫ s, mazurCostC e.r ((1 + k s : ℝ) : ℂ) ∂D.ν) -
      (sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h ‖y‖, fun y => F₀.2 y * k ‖y‖) := by
  exact (radialModel e hx D hD hM_eq hext).deficit_id hz.positive hh_m hk_m hz1_eq hz2_eq

/-- **Two-Slot Cross-Term Linearization on `RadialUnit e` (`eq:cross-lim`):**
For radial unit perturbations `z_j = (F₀.1 (1 + h_j), F₀.2 (1 + k_j))` with Mazur displacements
`w_j = (1 + h_j)^{p/2} - 1`, `ζ_j = (1 + k_j)^{r/2} - 1`, `ε_j = √(‖w_j‖² + ‖ζ_j‖²) → 0`,
and weak limits `w_j / ε_j ⇀ W` in `L²(D.μ)`, `ζ_j / ε_j ⇀ Z` in `L²(D.ν)`:
`((sharpConst e)⁻¹ * e.pairing (F₀.1 * h_j, F₀.2 * k_j)) / ε_j² → (4 / (e.p * e.r)) * ⟪W, D.C Z⟫`. -/
theorem radial_cross_term_limit {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1))
    (hext : e.extremal (optimizerOfFields e x))
    {h k : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hh_m : ∀ j, Measurable (h j)) (hk_m : ∀ j, Measurable (k j))
    (hh_nn : ∀ j r, 0 ≤ 1 + h j r) (hk_nn : ∀ j s, 0 ≤ 1 + k j s)
    (hfh_mem : ∀ j, MemLp (fun y : Space n => (optimizerOfFields e x).1 y * h j ‖y‖) (ENNReal.ofReal e.p) volume)
    (hgk_mem : ∀ j, MemLp (fun y : Space n => (optimizerOfFields e x).2 y * k j ‖y‖) (ENNReal.ofReal e.r) volume)
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    {wL2 : ℕ → Riesz.L2 D.μ} {zL2 : ℕ → Riesz.L2 D.ν}
    (hw_ae : ∀ j, (wL2 j : ℝ → ℝ) =ᵐ[D.μ] fun r => (1 + h j r) ^ (e.p / 2) - 1)
    (hz_ae : ∀ j, (zL2 j : ℝ → ℝ) =ᵐ[D.ν] fun s => (1 + k j s) ^ (e.r / 2) - 1)
    (hnorm_eq : ∀ j, ‖wL2 j‖ ^ 2 + ‖zL2 j‖ ^ 2 = ε j ^ 2)
    {W : Riesz.L2 D.μ} {Z : Riesz.L2 D.ν}
    (hweakW : ∀ u : Riesz.L2 D.μ, Tendsto (fun j => ⟪(ε j)⁻¹ • wL2 j, u⟫) atTop (𝓝 ⟪W, u⟫))
    (hweakZ : ∀ v : Riesz.L2 D.ν, Tendsto (fun j => ⟪(ε j)⁻¹ • zL2 j, v⟫) atTop (𝓝 ⟪Z, v⟫)) :
    let F₀ := optimizerOfFields e x
    Tendsto (fun j => ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h j ‖y‖, fun y => F₀.2 y * k j ‖y‖)) / (ε j) ^ 2)
      atTop (𝓝 ((4 / (e.p * e.r)) * ⟪W, D.C Z⟫)) := by
  exact (radialModel e hx D hD hM_eq hext).cross hh_m hk_m hh_nn hk_nn hfh_mem hgk_mem
    hε_pos hε_zero hw_ae hz_ae (fun j => (hnorm_eq j).le) hweakW hweakZ

end RadialCouplingAndLinearization

/-! ## Section 5: Dilation + Normal Spectral Block Coercivity & Unconditional Level A Global Stability -/

section LevelARadialGlobal

private theorem radialData_adjoint_centered (D : Global.RadialData)
    {u : Riesz.L2 D.μ} (hu : Riesz.Centered u) : Riesz.Centered ((D.C†) u) := by
  let _ := D.probμ
  let _ := D.probν
  unfold Riesz.Centered
  rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
    Riesz.row_unit D.law D.reprC, Riesz.unit_inner]
  exact hu

private theorem dop_inner_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u v : Riesz.L2 μ} (hu : Riesz.Centered u) (hv : Riesz.Centered v) :
    ⟪Riesz.Dop μ u, Riesz.Dop μ v⟫ = ⟪u, v⟫ := by
  have hiso : ∀ w : Riesz.L2 μ, Riesz.Centered w → ‖Riesz.Dop μ w‖ = ‖w‖ := fun w hw => by
    have h := (Riesz.lift_centered (Riesz.Dop μ w)).2
    rw [Riesz.Dop_inverse hw] at h
    exact h.symm
  have huv : Riesz.Centered (u + v) := by
    unfold Riesz.Centered
    rw [integral_congr_ae (Lp.coeFn_add u v)]
    simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two)]
    change (∫ x, u x ∂μ) + (∫ x, v x ∂μ) = 0
    rw [hu, hv, add_zero]
  have h1 := norm_add_sq_real (Riesz.Dop μ u) (Riesz.Dop μ v)
  have h2 := norm_add_sq_real u v
  have h3 : ‖Riesz.Dop μ u + Riesz.Dop μ v‖ = ‖u + v‖ := by
    rw [← map_add]; exact hiso (u + v) huv
  rw [h3, hiso u hu, hiso v hv] at h1
  linarith

/-- Extract BOTH dilation eigenvectors `d₁ ∈ L²(D.μ)` (`deriv x.1 / x.1`) and
`d₂ = e.P • (D.C†) d₁ ∈ L²(D.ν)` (`deriv x.2 / x.2`) together with `d₁ = e.Q • D.C d₂`. -/
theorem dilation_pair_of_radialLaw {n : ℕ} (e : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents e))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents e) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (e.P + 1)) :
    let ψ₁ : ℝ → ℝ := fun r => if 0 < r then deriv x.1 (Real.log r) / x.1 (Real.log r) else 0
    let ψ₂ : ℝ → ℝ := fun r => if 0 < r then deriv x.2 (Real.log r) / x.2 (Real.log r) else 0
    ∃ (d₁ : Riesz.L2 D.μ) (d₂ : Riesz.L2 D.ν),
      d₁ ≠ 0 ∧ (d₁ : ℝ → ℝ) =ᵐ[D.μ] ψ₁ ∧ (d₂ : ℝ → ℝ) =ᵐ[D.ν] ψ₂ ∧
      d₂ = e.P • (D.C†) d₁ ∧ d₁ = e.Q • D.C d₂ := by
  intro ψ₁ ψ₂
  let _ := D.probμ
  let _ := D.probν
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hid := Riesz.steinWeiss e.admissible
  obtain ⟨k₁, k₂⟩ := cylOfExponents_kernels e
  obtain ⟨hreg1, hreg2, hlog1, hlog2, hint1, _, hM_pos, _⟩ := fiber_regular_and_energy e hx
  obtain ⟨d₁, hd₁_ae, hd₁_eig⟩ := hD.scale k₁ k₂ hid.P_pos hid.Q_pos hreg1 hreg2 hlog1 hlog2 hx.1.1
  obtain ⟨L₁, hL₁_nn, hL₁_bd⟩ := hlog1
  obtain ⟨L₂, hL₂_nn, hL₂_bd⟩ := hlog2
  have hψ₁_m : Measurable ψ₁ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_deriv _).comp Real.measurable_log).div (x.1.continuous.measurable.comp Real.measurable_log))
      measurable_const
  have hψ₁_bd : ∀ r, |ψ₁ r| ≤ L₁ := fun r => by
    dsimp only [ψ₁]; split_ifs with hr
    · rw [abs_div, abs_of_pos (hreg1.pos _)]; exact (div_le_iff₀ (hreg1.pos _)).mpr (hL₁_bd _)
    · simpa using hL₁_nn
  have hψ₂_m : Measurable ψ₂ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_deriv _).comp Real.measurable_log).div (x.2.continuous.measurable.comp Real.measurable_log))
      measurable_const
  let wd₁ : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (e.P + 1) / ∫ s, x.1 s ^ (e.P + 1))
  let wd₂ : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (x.2 t ^ (e.Q + 1) / ∫ s, x.1 s ^ (e.P + 1))
  have hμ_eq : D.μ = Measure.map Real.exp wd₁ := by rw [hD.left, hM_eq]; rfl
  have hν_eq : D.ν = Measure.map Real.exp wd₂ := by rw [hD.right, hM_eq]; rfl
  have hmeas_wd₁ : Measurable (fun t : ℝ => ENNReal.ofReal (x.1 t ^ (e.P + 1) / ∫ s, x.1 s ^ (e.P + 1))) :=
    ((x.1.continuous.measurable.pow_const _).div_const _).ennreal_ofReal
  have hmeas_wd₂ : Measurable (fun t : ℝ => ENNReal.ofReal (x.2 t ^ (e.Q + 1) / ∫ s, x.1 s ^ (e.P + 1))) :=
    ((x.2.continuous.measurable.pow_const _).div_const _).ennreal_ofReal
  have hqmp₁ : Measure.QuasiMeasurePreserving Real.exp wd₁ D.μ :=
    ⟨Real.measurable_exp, hμ_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hd₁_eq_ψ₁ : (d₁ : ℝ → ℝ) =ᵐ[D.μ] ψ₁ := by
    let d₀ : ℝ → ℝ := (Lp.aestronglyMeasurable d₁).mk d₁
    have hd₀_m : Measurable d₀ := (Lp.aestronglyMeasurable d₁).measurable_mk
    have hd₀_ae : (d₁ : ℝ → ℝ) =ᵐ[D.μ] d₀ := (Lp.aestronglyMeasurable d₁).ae_eq_mk
    have hd₀_exp : ∀ᵐ t ∂wd₁, d₁ (Real.exp t) = d₀ (Real.exp t) := hqmp₁.ae hd₀_ae
    have hd_wd : ∀ᵐ t ∂wd₁, d₁ (Real.exp t) = deriv x.1 t / x.1 t := by
      rw [ae_withDensity_iff hmeas_wd₁]; exact hd₁_ae.mono fun t ht _ => ht
    have hd₀_ψ : d₀ =ᵐ[D.μ] ψ₁ := by
      rw [hμ_eq]
      refine (ae_map_iff Real.measurable_exp.aemeasurable (measurableSet_eq_fun hd₀_m hψ₁_m)).mpr ?_
      filter_upwards [hd₀_exp, hd_wd] with t h1 h2
      rw [← h1, h2]; simp only [ψ₁, Real.exp_pos, ↓reduceIte, Real.log_exp]
    exact hd₀_ae.trans hd₀_ψ
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    have hψ_z : ψ₁ =ᵐ[D.μ] (fun _ => (0 : ℝ)) := hd₁_eq_ψ₁.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 D.μ)
    have hψ_wd : ∀ᵐ t ∂wd₁, ψ₁ (Real.exp t) = 0 := by
      rw [hμ_eq] at hψ_z
      exact (ae_map_iff Real.measurable_exp.aemeasurable (measurableSet_eq_fun hψ₁_m measurable_const)).mp hψ_z
    have hderiv_z : ∀ᵐ t ∂volume, deriv x.1 t / x.1 t = 0 := by
      rw [ae_withDensity_iff hmeas_wd₁] at hψ_wd
      filter_upwards [hψ_wd] with t ht
      have hpos := ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (hreg1.pos t) (e.P + 1)) hM_pos)
      simpa only [ψ₁, Real.exp_pos, ↓reduceIte, Real.log_exp] using ht hpos.ne'
    exact MorseCompactness.dilation_mode_not_ae_zero (u := x.1) (u' := deriv x.1) (P := e.P) (M := L₁)
      hL₁_nn hreg1.pos (fun t => (hreg1.diff t).hasDerivAt)
      (fun t => by simpa only [Real.norm_eq_abs] using hL₁_bd t) hint1 hderiv_z
  let d₂ : Riesz.L2 D.ν := e.P • (D.C†) d₁
  have hd₁_eq_Q : d₁ = e.Q • D.C d₂ := by
    dsimp only [d₂]; rw [map_smul, smul_smul, mul_comm e.Q e.P]; exact hd₁_eig
  -- Identify `d₂ =ᵐ[D.ν] ψ₂` using `MorseCompactness.hasDerivAt_cylindrical_left` on `x.2 = conv (rev G) (x.1^P)`!
  have hd₂_eq_ψ₂ : (d₂ : ℝ → ℝ) =ᵐ[D.ν] ψ₂ := by
    -- By `TailsAndChart.adjoint_probability D`, `((D.C†) d₁) s = ∫ r, D.K r s * ψ₁ r ∂D.μ` a.e. (`D.ν`)
    have hK_eq : (d₂ : ℝ → ℝ) =ᵐ[D.ν] fun s => e.P * ∫ r, D.K r s * ψ₁ r ∂D.μ := by
      filter_upwards [Lp.coeFn_smul e.P ((D.C†) d₁), (TailsAndChart.adjoint_probability D) d₁] with s hs1 hs2
      rw [hs1, Pi.smul_apply, smul_eq_mul, hs2.2]
      congr 1
      refine integral_congr_ae (hd₁_eq_ψ₁.mono fun r hr => ?_)
      simp only [Function.swap, hr]
    -- Show `e.P * ∫ r, D.K r (exp s) * ψ₁ r ∂D.μ = deriv x.2 s / x.2 s` for ALL `s : ℝ`!
    let Krev := fun z => max (k₂.integrable.1.mk (TailsAndChart.rev (cylOfExponents e).G) z) 0
    have hKrev_m : Measurable Krev := k₂.integrable.1.measurable_mk.max measurable_const
    have hKrev_ae : Krev =ᵐ[volume] TailsAndChart.rev (cylOfExponents e).G := by
      filter_upwards [k₂.integrable.1.ae_eq_mk, k₂.nonneg] with z hz hn'
      exact (max_eq_left (hn'.trans_eq hz)).trans hz.symm
    have hx2_conv : ∀ t : ℝ, Integrable (fun u => Krev (t - u) * x.1 u ^ e.P) volume ∧
        x.2 t = ∫ u, Krev (t - u) * x.1 u ^ e.P := fun t => by
      have h2 := congrFun (congrArg Prod.snd hx.1.1) t
      have hlag : (∫ u, Krev (t - u) * x.1 u ^ e.P) = TailsAndChart.convRev (cylOfExponents e).G (fun y => x.1 y ^ e.P) t := by
        rw [TailsAndChart.convRev_eq, TailsAndChart.conv,
          ← integral_sub_left_eq_self (fun u => Krev (t - u) * x.1 u ^ e.P) volume t]
        simp only [sub_sub_cancel]
        exact integral_congr_ae (hKrev_ae.mono fun z hz => congrArg (fun a => a * x.1 (t - z) ^ e.P) hz)
      have heq : x.2 t = ∫ u, Krev (t - u) * x.1 u ^ e.P := h2.trans hlag.symm
      refine ⟨?_, heq⟩
      by_contra hnot
      exact (hreg2.pos t).ne' (heq.trans (integral_undef hnot))
    have hpt_s : ∀ s : ℝ, e.P * (∫ r, D.K r (Real.exp s) * ψ₁ r ∂D.μ) = ψ₂ (Real.exp s) := by
      intro s
      have hderiv := MorseCompactness.hasDerivAt_cylindrical_left hid.P_pos hL₁_nn hKrev_m
        (fun _ => le_max_right _ _) hreg1.pos (fun u => (hreg1.diff u).hasDerivAt) hL₁_bd
        (fun u => (hreg2.diff u).hasDerivAt) hx2_conv s
      -- Compute `∫ r, D.K r (exp s) * ψ₁ r ∂D.μ` via `hμ_eq` and `hD.kernel`
      have hK_m : Measurable (fun r => D.K r (Real.exp s) * ψ₁ r) :=
        (D.measurable.comp (measurable_id.prodMk measurable_const)).mul hψ₁_m
      have hint_μ : (∫ r, D.K r (Real.exp s) * ψ₁ r ∂D.μ) =
          (x.2 s)⁻¹ * ∫ t, Krev (s - t) * (x.1 t ^ e.P * (deriv x.1 t / x.1 t)) := by
        rw [hμ_eq, integral_map Real.measurable_exp.aemeasurable hK_m.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hmeas_wd₁ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        have hae_rev : ∀ᵐ t : ℝ, Krev (s - t) = (cylOfExponents e).G (t - s) := by
          have hq := ((volume : Measure ℝ).measurePreserving_sub_left s).quasiMeasurePreserving.ae hKrev_ae
          filter_upwards [hq] with t ht
          simpa only [TailsAndChart.rev, neg_sub] using ht
        filter_upwards [volume.ae_ne s, hae_rev] with t hts hrev
        have hpos_d : 0 ≤ x.1 t ^ (e.P + 1) / ∫ u, x.1 u ^ (e.P + 1) :=
          div_nonneg (Real.rpow_pos_of_pos (hreg1.pos t) _).le hM_pos.le
        rw [smul_eq_mul, ENNReal.toReal_ofReal hpos_d, hD.kernel t s hts, hM_eq, hrev]
        simp only [TailsAndChart.fields, ψ₁, Real.exp_pos, ↓reduceIte, Real.log_exp]
        have hx1_pow : x.1 t ^ (e.P + 1) = x.1 t ^ e.P * x.1 t := by
          rw [Real.rpow_add (hreg1.pos t), Real.rpow_one]
        rw [hx1_pow]
        field_simp [hM_pos.ne', (hreg1.pos t).ne', (hreg2.pos s).ne']
      rw [hint_μ]
      simp only [ψ₂, Real.exp_pos, ↓reduceIte, Real.log_exp]
      rw [hderiv.2]
      have hrew : (fun t => Krev (s - t) * x.1 t ^ (e.P - 1) * deriv x.1 t) =
          fun t => Krev (s - t) * (x.1 t ^ e.P * (deriv x.1 t / x.1 t)) := by
        ext t
        rw [Real.rpow_sub_one (hreg1.pos t).ne']
        field_simp [(hreg1.pos t).ne']
      change e.P * ((x.2 s)⁻¹ * ∫ t, Krev (s - t) * (x.1 t ^ e.P * (deriv x.1 t / x.1 t))) =
        (e.P * ∫ t, Krev (s - t) * x.1 t ^ (e.P - 1) * deriv x.1 t) / x.2 s
      rw [hrew]
      ring
    have hK_m_s : Measurable (fun s => e.P * ∫ r, D.K r s * ψ₁ r ∂D.μ) :=
      (((D.measurable.comp measurable_swap).mul (hψ₁_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable.const_mul e.P
    have hfn_ae : (fun s => e.P * ∫ r, D.K r s * ψ₁ r ∂D.μ) =ᵐ[D.ν] ψ₂ := by
      rw [hν_eq]
      exact (ae_map_iff Real.measurable_exp.aemeasurable (measurableSet_eq_fun hK_m_s hψ₂_m)).mpr
        (ae_of_all _ hpt_s)
    exact hK_eq.trans hfn_ae
  exact ⟨d₁, d₂, hd₁_ne, hd₁_eq_ψ₁, hd₂_eq_ψ₂, rfl, hd₁_eq_Q⟩

/-- **Dilation + Normal Spectral Block Lower Bound:**
For any centered `(W, Z) ∈ L²(D.μ) × L²(D.ν)` obeying the first-order dilation stationarity
`(e.P + 1) ⟪W, d₁⟫ + (e.Q + 1) ⟪Z, d₂⟫ = 0`:
`dq e.p * ‖W‖² + dq e.r * ‖Z‖² - (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ ≥
  lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)) * (‖W‖² + ‖Z‖²)`. -/
theorem dilation_plus_normal_quadratic_lower {n : ℕ} (e : Exponents n) (D : Global.RadialData)
    (hm : e.P * e.Q * D.second = 1)
    {d₁ : Riesz.L2 D.μ} {d₂ : Riesz.L2 D.ν}
    (hd₁_ne : d₁ ≠ 0) (hd₂_eq : d₂ = e.P • (D.C†) d₁) (hd₁_eq : d₁ = e.Q • D.C d₂)
    {W : Riesz.L2 D.μ} {Z : Riesz.L2 D.ν}
    (hW_cen : Riesz.Centered W) (hZ_cen : Riesz.Centered Z)
    (hstat : (e.P + 1) * ⟪W, d₁⟫ + (e.Q + 1) * ⟪Z, d₂⟫ = 0) :
    let σ := ‖compression D‖
    lowerRoot (dq e.p) (dq e.r) (2 * σ / (e.p * e.r)) * (‖W‖ ^ 2 + ‖Z‖ ^ 2) ≤
      dq e.p * ‖W‖ ^ 2 + dq e.r * ‖Z‖ ^ 2 - (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ := by
  intro σ
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hid := Riesz.steinWeiss e.admissible
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hP0 : 0 < e.P := hid.P_pos
  have hQ0 : 0 < e.Q := hid.Q_pos
  have hPQ0 : 0 < e.P * e.Q := mul_pos hP0 hQ0
  have hd₁_eig : d₁ = (e.P * e.Q) • D.C ((D.C†) d₁) := by
    conv_lhs => rw [hd₁_eq, hd₂_eq]
    rw [map_smul, smul_smul, mul_comm e.Q e.P]
  have hd₁_cen : Riesz.Centered d₁ := D.centered_eigen e.product.ne' hd₁_eig
  have hd₂_cen : Riesz.Centered d₂ := by
    have h : (∫ s, ((D.C†) d₁) s ∂D.ν) = 0 := radialData_adjoint_centered D hd₁_cen
    rw [hd₂_eq]; unfold Riesz.Centered
    rw [integral_congr_ae (Lp.coeFn_smul e.P ((D.C†) d₁))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h, mul_zero]
  have hd₁_norm_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
  -- Norm balance: `e.P * ‖d₁‖² = e.Q * ‖d₂‖²`
  have hnorm_bal : e.P * ‖d₁‖ ^ 2 = e.Q * ‖d₂‖ ^ 2 := by
    have h1 : ‖d₁‖ ^ 2 = e.Q * ⟪d₁, D.C d₂⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hd₁_eq]
      rw [inner_smul_right]
    have h2 : ‖d₂‖ ^ 2 = e.P * ⟪d₁, D.C d₂⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 1 [hd₂_eq]
      rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left]; simp only [conj_trivial]
    nlinarith
  have hd₂_norm_pos : 0 < ‖d₂‖ := by
    have : 0 < ‖d₂‖ ^ 2 := by nlinarith [sq_pos_of_pos hd₁_norm_pos]
    nlinarith [norm_nonneg d₂]
  let c₀ : ℝ := 1 / Real.sqrt (e.P * e.Q)
  have hc₀_pos : 0 < c₀ := by positivity
  let e₁ : Riesz.L2 D.μ := ‖d₁‖⁻¹ • d₁
  let e₂ : Riesz.L2 D.ν := ‖d₂‖⁻¹ • d₂
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁_norm_pos.le), inv_mul_cancel₀ hd₁_norm_pos.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂_norm_pos.le), inv_mul_cancel₀ hd₂_norm_pos.ne']
  have he₁_cen : Riesz.Centered e₁ := by
    have h0 : (∫ r, d₁ r ∂D.μ) = 0 := hd₁_cen
    unfold Riesz.Centered; rw [integral_congr_ae (Lp.coeFn_smul ‖d₁‖⁻¹ d₁)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h0, mul_zero]
  have he₂_cen : Riesz.Centered e₂ := by
    have h0 : (∫ s, d₂ s ∂D.ν) = 0 := hd₂_cen
    unfold Riesz.Centered; rw [integral_congr_ae (Lp.coeFn_smul ‖d₂‖⁻¹ d₂)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h0, mul_zero]
  have hC_e₂ : D.C e₂ = c₀ • e₁ := by
    have hratio : ‖d₁‖ / (‖d₂‖ * e.Q) = c₀ := by
      have hsq : (‖d₁‖ / (‖d₂‖ * e.Q)) ^ 2 = c₀ ^ 2 := by
        dsimp only [c₀]
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt hPQ0.le, mul_pow]
        field_simp [hd₂_norm_pos.ne', hQ0.ne', hP0.ne']
        linarith [hnorm_bal]
      nlinarith [div_pos hd₁_norm_pos (mul_pos hd₂_norm_pos hQ0), hc₀_pos]
    dsimp only [e₁, e₂]
    have hCd₂ : D.C d₂ = e.Q⁻¹ • d₁ := by rw [hd₁_eq, inv_smul_smul₀ hQ0.ne']
    rw [map_smul, hCd₂, smul_smul, smul_smul]
    congr 1
    rw [← hratio]; field_simp [hd₁_norm_pos.ne', hd₂_norm_pos.ne', hQ0.ne']
  have hCadj_e₁ : (D.C†) e₁ = c₀ • e₂ := by
    have hratio : ‖d₂‖ / (‖d₁‖ * e.P) = c₀ := by
      have hsq : (‖d₂‖ / (‖d₁‖ * e.P)) ^ 2 = c₀ ^ 2 := by
        dsimp only [c₀]
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt hPQ0.le, mul_pow]
        field_simp [hd₁_norm_pos.ne', hP0.ne', hQ0.ne']
        linarith [hnorm_bal]
      nlinarith [div_pos hd₂_norm_pos (mul_pos hd₁_norm_pos hP0), hc₀_pos]
    dsimp only [e₁, e₂]
    have hCadj_d₁ : (D.C†) d₁ = e.P⁻¹ • d₂ := by rw [hd₂_eq, inv_smul_smul₀ hP0.ne']
    rw [map_smul, hCadj_d₁, smul_smul, smul_smul]
    congr 1
    rw [← hratio]; field_simp [hd₁_norm_pos.ne', hd₂_norm_pos.ne', hP0.ne']
  -- Identify `Riesz.Dop D.μ e₁` as a nonzero scalar multiple of `D.principal`
  have hdop_e₁_span : ∃ c : ℝ, c ≠ 0 ∧ Riesz.Dop D.μ e₁ = c • D.principal := by
    have hT_norm : ‖D.T‖ ^ 2 = (e.P * e.Q)⁻¹ := by
      have hsec : D.second = ‖D.T‖ ^ 2 := rfl
      rw [← hsec]; field_simp [hPQ0.ne'] at hm ⊢; linarith
    let u₀ := Riesz.Dop D.μ e₁
    have hu₀_norm : ‖u₀‖ = 1 := by
      have h := (Riesz.lift_centered u₀).2
      rw [Riesz.Dop_inverse he₁_cen] at h
      rw [← h, he₁_norm]
    have hu₀_gram : D.T ((D.T†) u₀) = ‖D.T‖ ^ 2 • u₀ := by
      have h1 : (D.T†) u₀ = Riesz.Dop D.ν ((D.C†) e₁) := by
        apply ext_inner_right ℝ
        intro v
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪Riesz.Dop D.μ e₁, Riesz.Dop D.μ (D.C (((Riesz.Dop D.ν)†) v))⟫ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, Riesz.Dop_inverse he₁_cen,
          ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      have h2 : D.T ((D.T†) u₀) = Riesz.Dop D.μ (D.C ((D.C†) e₁)) := by
        rw [h1]
        change Riesz.Dop D.μ (D.C (((Riesz.Dop D.ν)†) (Riesz.Dop D.ν ((D.C†) e₁)))) = _
        rw [Riesz.Dop_inverse (radialData_adjoint_centered D he₁_cen)]
      rw [h2, hCadj_e₁, map_smul, hC_e₂, smul_smul, map_smul]
      congr 1
      dsimp only [c₀]; rw [hT_norm, div_mul_div_comm, one_mul, Real.mul_self_sqrt hPQ0.le, one_div]
    have hp_norm : ‖D.principal‖ = 1 := D.principal_exists.choose_spec.1
    let c := ⟪u₀, D.principal⟫
    let w := u₀ - c • D.principal
    have hw_orth : ⟪w, D.principal⟫ = 0 := by
      dsimp only [w, c]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hp_norm]; simp
    have hw_zero : w = 0 := by
      by_contra hne
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hne
      have hgram_p : D.T ((D.T†) D.principal) = ‖D.T‖ ^ 2 • D.principal := by
        have h' : ‖(D.T†) D.principal‖ = ‖D.T‖ := D.principal_exists.choose_spec.2.2.1
        have h_le : ‖D.T ((D.T†) D.principal) - ‖D.T‖ ^ 2 • D.principal‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
            hp_norm, mul_one, inner_smul_right,
            ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, h']
          have htop : ‖D.T ((D.T†) D.principal)‖ ≤ ‖D.T‖ * ‖D.T‖ := by
            have := D.T.le_opNorm ((D.T†) D.principal)
            rwa [h'] at this
          have hsq : ‖D.T ((D.T†) D.principal)‖ ^ 2 ≤ (‖D.T‖ ^ 2) ^ 2 := by
            rw [← sq] at htop
            exact pow_le_pow_left₀ (norm_nonneg _) htop 2
          linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (D.T ((D.T†) D.principal) - ‖D.T‖ ^ 2 • D.principal)]))
      have hw_gram : D.T ((D.T†) w) = ‖D.T‖ ^ 2 • w := by
        dsimp only [w]; rw [map_sub, map_sub, map_smul, map_smul, hu₀_gram, hgram_p, smul_sub, smul_comm]
      let w' := ‖w‖⁻¹ • w
      have hw'_norm : ‖w'‖ = 1 := by
        dsimp only [w']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have hw'_orth : ⟪w', D.principal⟫ = 0 := by dsimp only [w']; rw [inner_smul_left, hw_orth, mul_zero]
      have hw'_eq : ‖(D.T†) w'‖ = ‖D.T‖ := by
        have hsq : ‖(D.T†) w'‖ ^ 2 = ‖D.T‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
          have : D.T ((D.T†) w') = ‖D.T‖ ^ 2 • w' := by
            dsimp only [w']; rw [map_smul, map_smul, hw_gram, smul_comm]
          rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, hw'_norm, one_pow, mul_one]
        nlinarith [norm_nonneg ((D.T†) w'), norm_nonneg D.T]
      exact (D.principal_exists.choose_spec.2.2.2 w' hw'_norm hw'_orth).ne hw'_eq
    have hu₀_eq : u₀ = c • D.principal := sub_eq_zero.mp hw_zero
    exact ⟨c, fun hc0 => by rw [hc0, zero_smul] at hu₀_eq; rw [hu₀_eq, norm_zero] at hu₀_norm; norm_num at hu₀_norm, hu₀_eq⟩
  -- Orthogonal decomposition `W = x • e₁ + W_⊥`, `Z = y • e₂ + Z_⊥`
  let x : ℝ := ⟪W, e₁⟫
  let y : ℝ := ⟪Z, e₂⟫
  let Wp : Riesz.L2 D.μ := W - x • e₁
  let Zp : Riesz.L2 D.ν := Z - y • e₂
  have hWp_orth : ⟪Wp, e₁⟫ = 0 := by
    dsimp only [Wp, x]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; simp
  have hZp_orth : ⟪Zp, e₂⟫ = 0 := by
    dsimp only [Zp, y]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₂_norm]; simp
  have hWp_cen : Riesz.Centered Wp := by
    have h0e : (∫ r, e₁ r ∂D.μ) = 0 := he₁_cen
    have h0W : (∫ r, W r ∂D.μ) = 0 := hW_cen
    unfold Riesz.Centered
    rw [integral_congr_ae (Lp.coeFn_sub W (x • e₁)),
      integral_sub' ((Lp.memLp W).integrable one_le_two) ((Lp.memLp (x • e₁)).integrable one_le_two)]
    have hsm : (∫ r, (x • e₁) r ∂D.μ) = 0 := by
      rw [integral_congr_ae (Lp.coeFn_smul x e₁)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h0e, mul_zero]
    change (∫ r, W r ∂D.μ) - (∫ r, (x • e₁) r ∂D.μ) = 0
    rw [h0W, hsm, sub_zero]
  have hZp_cen : Riesz.Centered Zp := by
    have h0e : (∫ s, e₂ s ∂D.ν) = 0 := he₂_cen
    have h0Z : (∫ s, Z s ∂D.ν) = 0 := hZ_cen
    unfold Riesz.Centered
    rw [integral_congr_ae (Lp.coeFn_sub Z (y • e₂)),
      integral_sub' ((Lp.memLp Z).integrable one_le_two) ((Lp.memLp (y • e₂)).integrable one_le_two)]
    have hsm : (∫ s, (y • e₂) s ∂D.ν) = 0 := by
      rw [integral_congr_ae (Lp.coeFn_smul y e₂)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h0e, mul_zero]
    change (∫ s, Z s ∂D.ν) - (∫ s, (y • e₂) s ∂D.ν) = 0
    rw [h0Z, hsm, sub_zero]
  have hW_pyth : ‖W‖ ^ 2 = x ^ 2 + ‖Wp‖ ^ 2 := by
    have heq : W = x • e₁ + Wp := by dsimp [Wp]; abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs,
      inner_smul_left, ← real_inner_comm e₁ Wp, hWp_orth]
    simp
  have hZ_pyth : ‖Z‖ ^ 2 = y ^ 2 + ‖Zp‖ ^ 2 := by
    have heq : Z = y • e₂ + Zp := by dsimp [Zp]; abel
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₂_norm, mul_one, sq_abs,
      inner_smul_left, ← real_inner_comm e₂ Zp, hZp_orth]
    simp
  have hcross_split : ⟪W, D.C Z⟫ = c₀ * x * y + ⟪Wp, D.C Zp⟫ := by
    have hW_eq : W = x • e₁ + Wp := by dsimp [Wp]; abel
    have hZ_eq : Z = y • e₂ + Zp := by dsimp [Zp]; abel
    conv_lhs => rw [hW_eq, hZ_eq]
    rw [map_add, map_smul, hC_e₂, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm,
      inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left, hCadj_e₁, inner_smul_left,
      ← real_inner_comm e₂ Zp, hZp_orth,
      inner_smul_right, inner_smul_right, hWp_orth]
    simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero, zero_add]
    ring
  -- Stationarity forces `x * y ≤ 0`!
  have hxy_nonpos : x * y ≤ 0 := by
    have h1 : ⟪W, d₁⟫ = ‖d₁‖ * x := by
      dsimp only [x, e₁]; rw [inner_smul_right, mul_inv_cancel_left₀ hd₁_norm_pos.ne']
    have h2 : ⟪Z, d₂⟫ = ‖d₂‖ * y := by
      dsimp only [y, e₂]; rw [inner_smul_right, mul_inv_cancel_left₀ hd₂_norm_pos.ne']
    rw [h1, h2] at hstat
    have ha_pos : 0 < (e.P + 1) * ‖d₁‖ := mul_pos (by linarith) hd₁_norm_pos
    have hb_pos : 0 < (e.Q + 1) * ‖d₂‖ := mul_pos (by linarith) hd₂_norm_pos
    have hprod : ((e.P + 1) * ‖d₁‖) * ((e.Q + 1) * ‖d₂‖) * (x * y) = -(((e.P + 1) * ‖d₁‖) * x) ^ 2 := by
      have heq : (e.Q + 1) * ‖d₂‖ * y = -((e.P + 1) * ‖d₁‖ * x) := by linarith
      calc ((e.P + 1) * ‖d₁‖) * ((e.Q + 1) * ‖d₂‖) * (x * y)
          = ((e.P + 1) * ‖d₁‖ * x) * ((e.Q + 1) * ‖d₂‖ * y) := by ring
        _ = ((e.P + 1) * ‖d₁‖ * x) * (-((e.P + 1) * ‖d₁‖ * x)) := by rw [heq]
        _ = -(((e.P + 1) * ‖d₁‖) * x) ^ 2 := by ring
    nlinarith [mul_pos ha_pos hb_pos, sq_nonneg (((e.P + 1) * ‖d₁‖) * x)]
  -- Normal gap on `(Wp, Zp)`: `|⟪Wp, D.C Zp⟫| ≤ σ * ‖Wp‖ * ‖Zp‖`
  have hnorm_gap : |⟪Wp, D.C Zp⟫| ≤ σ * ‖Wp‖ * ‖Zp‖ := by
    obtain ⟨c, hc_ne, hc_eq⟩ := hdop_e₁_span
    have hWp_comp : Riesz.Dop D.μ Wp ∈ D.complement := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have h1 : ⟪Riesz.Dop D.μ Wp, Riesz.Dop D.μ e₁⟫ = ⟪Wp, e₁⟫ :=
        dop_inner_eq hWp_cen he₁_cen
      rw [hc_eq, real_inner_smul_right, hWp_orth] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc_ne
    have hgap := normal_gap D ⟨Riesz.Dop D.μ Wp, hWp_comp⟩ (Riesz.Dop D.ν Zp)
    have hinner_eq : ⟪normalFirst D ⟨Riesz.Dop D.μ Wp, hWp_comp⟩, normalSecond D (Riesz.Dop D.ν Zp)⟫ =
        ⟪Wp, D.C Zp⟫ := by
      change ⟪liftFirst D (((Riesz.Dop D.μ)†) (Riesz.Dop D.μ Wp)),
        liftSecond D (((Riesz.Dop D.ν)†) (Riesz.Dop D.ν Zp))⟫ = _
      rw [coupling_inner, Riesz.Dop_inverse hWp_cen, Riesz.Dop_inverse hZp_cen]
    have hnormW : ‖(⟨Riesz.Dop D.μ Wp, hWp_comp⟩ : D.complement)‖ = ‖Wp‖ := by
      change ‖Riesz.Dop D.μ Wp‖ = ‖Wp‖
      have h := (Riesz.lift_centered (Riesz.Dop D.μ Wp)).2
      rwa [Riesz.Dop_inverse hWp_cen, eq_comm] at h
    have hnormZ : ‖Riesz.Dop D.ν Zp‖ = ‖Zp‖ := by
      have h := (Riesz.lift_centered (Riesz.Dop D.ν Zp)).2
      rwa [Riesz.Dop_inverse hZp_cen, eq_comm] at h
    rwa [hinner_eq, hnormW, hnormZ] at hgap
  -- Apply `Stability.block_le` on BOTH blocks `(x, y)` and `(‖Wp‖, ‖Zp‖)`!
  have hblk1 := block_le (dq e.p) (dq e.r) (2 * σ / (e.p * e.r)) |x| |y|
  have hblk2 := block_le (dq e.p) (dq e.r) (2 * σ / (e.p * e.r)) ‖Wp‖ ‖Zp‖
  unfold block at hblk1 hblk2
  rw [sq_abs, sq_abs] at hblk1
  have h1 : lowerRoot (dq e.p) (dq e.r) (2 * σ / (e.p * e.r)) * (x ^ 2 + y ^ 2) ≤
      dq e.p * x ^ 2 + dq e.r * y ^ 2 - (4 / (e.p * e.r)) * (c₀ * x * y) := by
    have hσ_nn : 0 ≤ σ := norm_nonneg (compression D)
    have hterm1 : 0 ≤ 2 * (2 * σ / (e.p * e.r)) * |x| * |y| := by positivity
    have hterm2 : (4 / (e.p * e.r)) * (c₀ * x * y) ≤ 0 := by
      have : 0 ≤ (4 / (e.p * e.r)) * c₀ := by positivity
      nlinarith
    linarith
  have h2 : lowerRoot (dq e.p) (dq e.r) (2 * σ / (e.p * e.r)) * (‖Wp‖ ^ 2 + ‖Zp‖ ^ 2) ≤
      dq e.p * ‖Wp‖ ^ 2 + dq e.r * ‖Zp‖ ^ 2 - (4 / (e.p * e.r)) * ⟪Wp, D.C Zp⟫ := by
    have hle := (le_abs_self ⟪Wp, D.C Zp⟫).trans hnorm_gap
    have hmul : (4 / (e.p * e.r)) * ⟪Wp, D.C Zp⟫ ≤ 2 * (2 * σ / (e.p * e.r)) * ‖Wp‖ * ‖Zp‖ := by
      have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 / (e.p * e.r) by positivity)
      linarith [show (4 / (e.p * e.r)) * (σ * ‖Wp‖ * ‖Zp‖) = 2 * (2 * σ / (e.p * e.r)) * ‖Wp‖ * ‖Zp‖ by ring]
    linarith
  rw [hW_pyth, hZ_pyth, hcross_split]
  linarith

/-- Strictly positive local radial coercivity constant using `kappaSigned` and the radial spectral gap. -/
def radialLocalCoeff {n : ℕ} (e : Exponents n) (D : Global.RadialData) : ℝ :=
  min (min (kappaSigned e.p) (kappaSigned e.r))
    (lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)))

set_option maxHeartbeats 5000000 in
/-- **Local Two-Slot Coercivity on `RadialUnit e` (ALL `n ≥ 1, 0 < α ≤ min 2 n`,
ALL `1 < p, q < ∞` including sublinear `min P Q < 1`):**
There exists the canonical radial spectral data `D` (`e.P * e.Q * D.third < 1`, `radialLocalCoeff e D > 0`)
such that for every `δ > 0`, there exists `r > 0` with
`(radialLocalCoeff e D - δ) * distanceSq e z ≤ deficit e z` for ALL `z ∈ RadialUnit e` with
`distanceSq e z ≤ r`. -/
theorem radial_local_lower_exact {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    ∃ D : Global.RadialData, e.P * e.Q * D.third < 1 ∧ 0 < radialLocalCoeff e D ∧
      ∀ δ > 0, ∃ r > 0, ∀ z : Pair n, RadialUnit e z → distanceSq e z ≤ r →
        (radialLocalCoeff e D - δ) * distanceSq e z ≤ deficit e z := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp_gt : 1 < e.p := p_gt_one e
  have hr_gt : 1 < e.r := r_gt_one e
  have hp0 : 0 < e.p := p_pos e
  have hr0 : 0 < e.r := r_pos e
  have hid := Riesz.steinWeiss e.admissible
  -- Extract canonical centered fiber extremizer `x₀` and `D` with `PQ * D.second = 1`, `PQ * D.third < 1`
  obtain ⟨_, x₀, _, hopt, _, _⟩ := unconditional_global_hls_uniqueness e ho 1
  have hx₀_mem : x₀ ∈ (unconditionalPath e ho).opt 1 := by rw [hopt]; exact mem_singleton x₀
  have hx₀_sol1 : x₀ ∈ (unconditionalPath e ho).sol 1 := (unconditionalPath e ho).euler 1 hx₀_mem
  have hx₀_fib : x₀ ∈ TailsAndChart.fiber (cylOfExponents e) := by
    have h1 : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e 1)) := by
      rw [cylOfExponents_pathExponents e 1]; exact hx₀_sol1
    rwa [pathExponents_one e] at h1
  have hF₀_ext : e.extremal (optimizerOfFields e x₀) := by
    have h2 : (pathExponents e 1).extremal (optimizerOfFields (pathExponents e 1) x₀) := hx₀_mem.2
    simpa only [pathExponents_one e] using h2
  let F₀ := optimizerOfFields e x₀
  let D := radialOfFiber e ho hx₀_fib (fiberDecreasing_unconditional e x₀ hx₀_fib)
  let hD := radialLaw_of_fiber e ho hx₀_fib (fiberDecreasing_unconditional e x₀ hx₀_fib)
  let _ := D.probμ
  let _ := D.probν
  have hvar : e.P * e.Q * D.second ≤ 1 := extremal_fiber_second_variation e hx₀_fib hF₀_ext D hD rfl
  have hdil := fiber_dilation_eigen e hx₀_fib D hD rfl
  obtain ⟨hm_eq, hthird_lt⟩ := MorseCompactness.extremizer_morse_exact D hid.P_pos hid.Q_pos e.product hvar hdil
  have hcoeff_pos : 0 < radialLocalCoeff e D := by
    have hrad_pos : 0 < radialCoefficient e D := (radial_coefficient_exact e D hthird_lt).1
    have hroot_pos : 0 < lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)) :=
      lt_of_lt_of_le hrad_pos (min_le_right _ _)
    exact lt_min (lt_min (kappaSigned_pos hp_gt) (kappaSigned_pos hr_gt)) hroot_pos
  obtain ⟨d₁, d₂, hd₁_ne, hd₁_ae, hd₂_ae, hd₂_eq, hd₁_eq⟩ := dilation_pair_of_radialLaw e hx₀_fib D hD rfl
  obtain ⟨hlift1, hlift2⟩ := radialLaw_lift_optimizer e hx₀_fib D hD rfl
  obtain ⟨_, _, _, hF₀_unit, hF₀_nn, _, _, _, _⟩ := optimizerOfFields_props e hx₀_fib
  let e₀ : Space n := SecantSpectrum.standardPole n
  have he₀ : ‖e₀‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hF₁_pos : ∀ y : Space n, y ≠ 0 → 0 < F₀.1 y := fun y hy => by
    obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props e hx₀_fib
    exact mul_pos (Real.rpow_pos_of_pos hEtot_pos _)
      (Real.rpow_pos_of_pos (physical_unroll_pos hx₀_fib.2.1.pos (norm_pos_iff.mpr hy)) _)
  have hF₂_pos : ∀ y : Space n, y ≠ 0 → 0 < F₀.2 y := fun y hy => by
    obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props e hx₀_fib
    exact mul_pos (Real.rpow_pos_of_pos hEtot_pos _)
      (Real.rpow_pos_of_pos (physical_unroll_pos hx₀_fib.2.2.1.pos (norm_pos_iff.mpr hy)) _)
  have hF1_meas : Measurable F₀.1 :=
    measurable_const.mul (measurable_physical_unroll e.a e.β e.P x₀.1)
  have hF2_meas : Measurable F₀.2 :=
    measurable_const.mul (measurable_physical_unroll e.b e.γ e.Q x₀.2)
  refine ⟨D, hthird_lt, hcoeff_pos, fun δ hδ => ?_⟩
  by_contra hnot
  push Not at hnot
  -- Extract contradicting sequence `z_k ∈ RadialUnit e` with `0 < d_k² ≤ 1/(k+1)` and `deficit < (c_loc - δ) * d_k²`
  have hex : ∀ k : ℕ, ∃ z : Pair n, RadialUnit e z ∧
      0 < distanceSq e z ∧ distanceSq e z ≤ 1 / ((k : ℝ) + 1) ∧
      deficit e z < (radialLocalCoeff e D - δ) * distanceSq e z := by
    intro k
    obtain ⟨z, hz, hle, hlt⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    have hpos : 0 < distanceSq e z := by
      have hnn := (physical_bounds hz.1).2.1.1
      rcases hnn.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero] at hlt
        linarith [(physical_bounds hz.1).1.1]
      · exact hpos
    exact ⟨z, hz, hpos, hle, hlt⟩
  choose z_raw hz_raw hd_pos hd_le hbad_raw using hex
  -- Replace each `z_raw k` by its stationary dilation `z k` at `F₀`!
  have hstat_ex : ∀ k : ℕ, ∃ zStar : Pair n, RadialUnit e zStar ∧ deficit e zStar = deficit e (z_raw k) ∧
      distanceSq e zStar = distanceSq e (z_raw k) ∧ mazurCost volume e.p e.r zStar.1 zStar.2 F₀ = distanceSq e zStar ∧
      (e.P + 1) * (∫ y, zStar.1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) *
        (if 0 < ‖y‖ then deriv x₀.1 (Real.log ‖y‖) / x₀.1 (Real.log ‖y‖) else 0)) +
      (e.Q + 1) * (∫ y, zStar.2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) *
        (if 0 < ‖y‖ then deriv x₀.2 (Real.log ‖y‖) / x₀.2 (Real.log ‖y‖) else 0)) = 0 := fun k =>
    exists_stationary_dilation_of_radial e ho hx₀_fib hF₀_ext (hz_raw k)
      ((hd_le k).trans_lt (by
        have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith))
  choose z hz hdef_eq hdist_eq hcost_eq hstat_raw using hstat_ex
  let ε : ℕ → ℝ := fun k => Real.sqrt (distanceSq e (z k))
  have hε_pos : ∀ k, 0 < ε k := fun k => Real.sqrt_pos.mpr (hdist_eq k ▸ hd_pos k)
  have hε_sq : ∀ k, ε k ^ 2 = distanceSq e (z k) := fun k => Real.sq_sqrt (hdist_eq k ▸ (hd_pos k).le)
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hd_zero : Tendsto (fun k => distanceSq e (z k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hdist_eq k ▸ (hd_pos k).le))
        (fun k => hdist_eq k ▸ hd_le k)
    simpa only [Real.sqrt_zero] using hd_zero.sqrt
  -- Extract 1D radial profiles `h_rad j, k_rad j` and Mazur displacements `w_rad j, ζ_rad j`
  let h_rad : ℕ → ℝ → ℝ := fun j r => if 0 < r then (z j).1 (r • e₀) / F₀.1 (r • e₀) - 1 else 0
  let k_rad : ℕ → ℝ → ℝ := fun j s => if 0 < s then (z j).2 (s • e₀) / F₀.2 (s • e₀) - 1 else 0
  have hmeas_antitone_Ioi : ∀ (g : ℝ → ℝ), AntitoneOn g (Ioi 0) →
      Measurable (fun r : ℝ => if 0 < r then g r else 0) := by
    intro g hg
    refine measurable_of_Iio fun c => ?_
    -- Split `{r | (if 0 < r then g r else 0) < c}` into `r ≤ 0` and `r > 0`
    have heq : (fun r : ℝ => if 0 < r then g r else 0) ⁻¹' Iio c =
        ({r : ℝ | r ≤ 0 ∧ (0 : ℝ) < c} ∪ {r : ℝ | 0 < r ∧ g r < c}) := by
      ext r; simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq]
      by_cases hr : 0 < r
      · simp [hr, hr.not_ge]
      · simp [hr, le_of_not_gt hr]
    rw [heq]
    refine MeasurableSet.union ?_ ?_
    · by_cases hc : (0 : ℝ) < c
      · simp only [hc, and_true]; exact measurableSet_Iic
      · simp [hc]
    · -- `{r > 0 | g r < c}` is upward-closed inside `Ioi 0`, hence `∅`, `Ioi a`, or `Ici a`!
      set S := {r : ℝ | 0 < r ∧ g r < c}
      by_cases hne : S.Nonempty
      · set a := sInf S
        have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1.le⟩
        have hsub : Ioi a ⊆ S := fun r hr => by
          obtain ⟨s, hsS, hsa⟩ := exists_lt_of_csInf_lt hne hr
          exact ⟨hsS.1.trans hsa, (hg hsS.1 (hsS.1.trans hsa) hsa.le).trans_lt hsS.2⟩
        have hsup : S ⊆ Ici a := fun r hr => csInf_le hbdd hr
        by_cases ha : a ∈ S
        · have : S = Ici a := Set.Subset.antisymm hsup (fun r hr => (le_iff_eq_or_lt.mp (mem_Ici.mp hr)).elim (fun h => h ▸ ha) (fun h => hsub h))
          rw [this]; exact measurableSet_Ici
        · have : S = Ioi a := Set.Subset.antisymm (fun r hr => lt_of_le_of_ne (mem_Ici.mp (hsup hr)) (fun h => ha (h.symm ▸ hr))) hsub
          rw [this]; exact measurableSet_Ioi
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
  have hF1_ray_meas : Measurable (fun r : ℝ => F₀.1 (r • e₀)) :=
    hF1_meas.comp (measurable_id.smul_const e₀)
  have hF2_ray_meas : Measurable (fun s : ℝ => F₀.2 (s • e₀)) :=
    hF2_meas.comp (measurable_id.smul_const e₀)
  have hh_m : ∀ j, Measurable (h_rad j) := fun j => by
    have hanti : AntitoneOn (fun r : ℝ => (z j).1 (r • e₀)) (Ioi 0) := fun r hr s hs hrs => by
      have hr0 : r • e₀ ≠ 0 := by rw [← norm_pos_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]; exact hr
      exact (hz j).2.1.2 _ _ hr0 (by rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le]; exact hrs)
    have hm1 := hmeas_antitone_Ioi _ hanti
    have heq : h_rad j = fun r => if 0 < r then (if 0 < r then (z j).1 (r • e₀) else 0) / F₀.1 (r • e₀) - 1 else 0 := by
      ext r; dsimp only [h_rad]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((hm1.div hF1_ray_meas).sub measurable_const) measurable_const
  have hk_m : ∀ j, Measurable (k_rad j) := fun j => by
    have hanti : AntitoneOn (fun s : ℝ => (z j).2 (s • e₀)) (Ioi 0) := fun r hr s hs hrs => by
      have hr0 : r • e₀ ≠ 0 := by rw [← norm_pos_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]; exact hr
      exact (hz j).2.2.2 _ _ hr0 (by rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le]; exact hrs)
    have hm2 := hmeas_antitone_Ioi _ hanti
    have heq : k_rad j = fun s => if 0 < s then (if 0 < s then (z j).2 (s • e₀) else 0) / F₀.2 (s • e₀) - 1 else 0 := by
      ext s; dsimp only [k_rad]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((hm2.div hF2_ray_meas).sub measurable_const) measurable_const
  have hh_nn : ∀ j r, 0 ≤ 1 + h_rad j r := fun j r => by
    dsimp only [h_rad]; split_ifs with hr
    · have hr0 : r • e₀ ≠ 0 := by rw [← norm_pos_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]; exact hr
      rw [add_sub_cancel]
      exact div_nonneg ((hz j).2.1.1 _) (hF₁_pos _ hr0).le
    · norm_num
  have hk_nn : ∀ j s, 0 ≤ 1 + k_rad j s := fun j s => by
    dsimp only [k_rad]; split_ifs with hs
    · have hs0 : s • e₀ ≠ 0 := by rw [← norm_pos_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hs.le]; exact hs
      rw [add_sub_cancel]
      exact div_nonneg ((hz j).2.2.1 _) (hF₂_pos _ hs0).le
    · norm_num
  have hF0_rad := radialUnit_optimizerOfFields e hx₀_fib
  have hrad_val : ∀ (f : Space n → ℝ), RadialAntitonePos f → ∀ y : Space n, y ≠ 0 → f y = f (‖y‖ • e₀) := by
    intro f hf y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hne : ‖y‖ • e₀ ≠ 0 := by rw [← norm_pos_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hny.le]; exact hny
    have hnorm : ‖‖y‖ • e₀‖ = ‖y‖ := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hny.le]
    exact le_antisymm (hf.2 _ _ hne hnorm.le) (hf.2 _ _ hy hnorm.ge)
  have hz1_eq : ∀ j, ∀ᵐ y : Space n, (z j).1 y = F₀.1 y * (1 + h_rad j ‖y‖) := fun j => by
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp only [h_rad]; simp only [hny, ↓reduceIte, add_sub_cancel]
    rw [← hrad_val _ (hz j).2.1 y hy, ← hrad_val _ hF0_rad.2.1 y hy, mul_div_cancel₀ _ (hF₁_pos y hy).ne']
  have hz2_eq : ∀ j, ∀ᵐ y : Space n, (z j).2 y = F₀.2 y * (1 + k_rad j ‖y‖) := fun j => by
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp only [k_rad]; simp only [hny, ↓reduceIte, add_sub_cancel]
    rw [← hrad_val _ (hz j).2.2 y hy, ← hrad_val _ hF0_rad.2.2 y hy, mul_div_cancel₀ _ (hF₂_pos y hy).ne']
  -- Build `wL2 j ∈ Riesz.L2 D.μ` and `zL2 j ∈ Riesz.L2 D.ν`
  let wf : ℕ → ℝ → ℝ := fun j r => (1 + h_rad j r) ^ (e.p / 2) - 1
  let zf : ℕ → ℝ → ℝ := fun j s => (1 + k_rad j s) ^ (e.r / 2) - 1
  have hwf_m : ∀ j, Measurable (wf j) := fun j => ((measurable_const.add (hh_m j)).pow_const _).sub measurable_const
  have hzf_m : ∀ j, Measurable (zf j) := fun j => ((measurable_const.add (hk_m j)).pow_const _).sub measurable_const
  have hwf_sq_eq : ∀ j, (∫ r, (wf j r) ^ 2 ∂D.μ) = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← hlift1 (fun r => (wf j r) ^ 2) ((hwf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j] with y hy hy1
    have hF := hF₁_pos y hy
    rw [mazur_nonnegative ((hz j).2.1.1 y) hp0, mazur_nonnegative hF.le hp0,
      Real.norm_eq_abs, sq_abs, hy1, Real.mul_rpow hF.le (hh_nn j ‖y‖),
      show F₀.1 y ^ (e.p / 2) * (1 + h_rad j ‖y‖) ^ (e.p / 2) - F₀.1 y ^ (e.p / 2) =
        wf j ‖y‖ * F₀.1 y ^ (e.p / 2) by dsimp [wf]; ring,
      mul_pow, ← Real.rpow_two (F₀.1 y ^ (e.p / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  have hzf_sq_eq : ∀ j, (∫ s, (zf j s) ^ 2 ∂D.ν) = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← hlift2 (fun s => (zf j s) ^ 2) ((hzf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j] with y hy hy2
    have hF := hF₂_pos y hy
    rw [mazur_nonnegative ((hz j).2.2.1 y) hr0, mazur_nonnegative hF.le hr0,
      Real.norm_eq_abs, sq_abs, hy2, Real.mul_rpow hF.le (hk_nn j ‖y‖),
      show F₀.2 y ^ (e.r / 2) * (1 + k_rad j ‖y‖) ^ (e.r / 2) - F₀.2 y ^ (e.r / 2) =
        zf j ‖y‖ * F₀.2 y ^ (e.r / 2) by dsimp [zf]; ring,
      mul_pow, ← Real.rpow_two (F₀.2 y ^ (e.r / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  -- `wf j ∈ MemLp · 2 D.μ` and `zf j ∈ MemLp · 2 D.ν`
  have hwf_mem2 : ∀ j, MemLp (wf j) 2 D.μ := fun j => by
    refine (memLp_two_iff_integrable_sq (hwf_m j).aestronglyMeasurable).mpr ?_
    have hint_space : Integrable (fun y : Space n => (wf j ‖y‖) ^ 2 * F₀.1 y ^ e.p) volume := by
      have h1 := (memLp_rpow_half hp0 (hz j).1.1 (ae_of_all _ (hz j).2.1.1)).sub
        (memLp_rpow_half hp0 hF₀_unit.1 (ae_of_all _ fun y => (hF₀_nn y).1))
      have hsq := h1.integrable_sq
      refine hsq.congr ?_
      filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j] with y hy hy1
      have hF := hF₁_pos y hy
      simp only [Pi.sub_apply]
      rw [hy1, Real.mul_rpow hF.le (hh_nn j ‖y‖),
        show F₀.1 y ^ (e.p / 2) * (1 + h_rad j ‖y‖) ^ (e.p / 2) - F₀.1 y ^ (e.p / 2) =
          wf j ‖y‖ * F₀.1 y ^ (e.p / 2) by dsimp [wf]; ring,
        mul_pow, ← Real.rpow_two (F₀.1 y ^ (e.p / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
    -- Monotone convergence via `hlift1`
    refine ⟨((hwf_m j).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (∫⁻ r, ‖(wf j r) ^ 2‖ₑ ∂D.μ) = ⨆ N : ℕ, ∫⁻ r, ENNReal.ofReal (min ((wf j r) ^ 2) (N : ℝ)) ∂D.μ := by
      rw [← lintegral_iSup
        (f := fun (N : ℕ) (r : ℝ) => ENNReal.ofReal (min ((wf j r) ^ 2) (N : ℝ)))
        (fun N => (((hwf_m j).pow_const 2).min measurable_const).ennreal_ofReal)
        (fun i j' hij r => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun r => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ((wf j r) ^ 2)
        exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min ((wf j r) ^ 2) (k : ℝ))) N)
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, (wf j ‖y‖) ^ 2 * F₀.1 y ^ e.p))
    have hintN : Integrable (fun r => min ((wf j r) ^ 2) (N : ℝ)) D.μ :=
      Integrable.of_bound (((hwf_m j).pow_const 2).min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N))]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun r => le_min (sq_nonneg _) (Nat.cast_nonneg N)),
      ← hlift1 (fun r => min ((wf j r) ^ 2) (N : ℝ)) (((hwf_m j).pow_const 2).min measurable_const)]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae ?_ hint_space (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
    exact hint_space.mono' (((((hwf_m j).pow_const 2).min measurable_const).comp measurable_norm).mul
      (hF1_meas.pow_const e.p)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).1 _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
  have hzf_mem2 : ∀ j, MemLp (zf j) 2 D.ν := fun j => by
    refine (memLp_two_iff_integrable_sq (hzf_m j).aestronglyMeasurable).mpr ?_
    have hint_space : Integrable (fun y : Space n => (zf j ‖y‖) ^ 2 * F₀.2 y ^ e.r) volume := by
      have h1 := (memLp_rpow_half hr0 (hz j).1.2.1 (ae_of_all _ (hz j).2.2.1)).sub
        (memLp_rpow_half hr0 hF₀_unit.2.1 (ae_of_all _ fun y => (hF₀_nn y).2))
      have hsq := h1.integrable_sq
      refine hsq.congr ?_
      filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j] with y hy hy2
      have hF := hF₂_pos y hy
      simp only [Pi.sub_apply]
      rw [hy2, Real.mul_rpow hF.le (hk_nn j ‖y‖),
        show F₀.2 y ^ (e.r / 2) * (1 + k_rad j ‖y‖) ^ (e.r / 2) - F₀.2 y ^ (e.r / 2) =
          zf j ‖y‖ * F₀.2 y ^ (e.r / 2) by dsimp [zf]; ring,
        mul_pow, ← Real.rpow_two (F₀.2 y ^ (e.r / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
    refine ⟨((hzf_m j).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (∫⁻ s, ‖(zf j s) ^ 2‖ₑ ∂D.ν) = ⨆ N : ℕ, ∫⁻ s, ENNReal.ofReal (min ((zf j s) ^ 2) (N : ℝ)) ∂D.ν := by
      rw [← lintegral_iSup
        (f := fun (N : ℕ) (s : ℝ) => ENNReal.ofReal (min ((zf j s) ^ 2) (N : ℝ)))
        (fun N => (((hzf_m j).pow_const 2).min measurable_const).ennreal_ofReal)
        (fun i j' hij s => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun s => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ((zf j s) ^ 2)
        exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min ((zf j s) ^ 2) (k : ℝ))) N)
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, (zf j ‖y‖) ^ 2 * F₀.2 y ^ e.r))
    have hintN : Integrable (fun s => min ((zf j s) ^ 2) (N : ℝ)) D.ν :=
      Integrable.of_bound (((hzf_m j).pow_const 2).min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N))]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun s => le_min (sq_nonneg _) (Nat.cast_nonneg N)),
      ← hlift2 (fun s => min ((zf j s) ^ 2) (N : ℝ)) (((hzf_m j).pow_const 2).min measurable_const)]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae ?_ hint_space (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
    exact hint_space.mono' (((((hzf_m j).pow_const 2).min measurable_const).comp measurable_norm).mul
      (hF2_meas.pow_const e.r)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).2 _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
  let wL2 : ℕ → Riesz.L2 D.μ := fun j => (hwf_mem2 j).toLp (wf j)
  let zL2 : ℕ → Riesz.L2 D.ν := fun j => (hzf_mem2 j).toLp (zf j)
  have hw_ae : ∀ j, (wL2 j : ℝ → ℝ) =ᵐ[D.μ] wf j := fun j => (hwf_mem2 j).coeFn_toLp
  have hz_ae : ∀ j, (zL2 j : ℝ → ℝ) =ᵐ[D.ν] zf j := fun j => (hzf_mem2 j).coeFn_toLp
  have hw_norm_sq : ∀ j, ‖wL2 j‖ ^ 2 = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hwf_sq_eq j]
    refine integral_congr_ae ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, sq])
  have hz_norm_sq : ∀ j, ‖zL2 j‖ ^ 2 = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hzf_sq_eq j]
    refine integral_congr_ae ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, hs, sq])
  have hnorm_sum : ∀ j, ‖wL2 j‖ ^ 2 + ‖zL2 j‖ ^ 2 = ε j ^ 2 := fun j => by
    rw [hw_norm_sq j, hz_norm_sq j, hε_sq j]; exact hcost_eq j
  -- Extract weakly convergent subsequence for `(ε_j⁻¹ • wL2_j, ε_j⁻¹ • zL2_j)` AND mass split `(α₁, α₂)`!
  have hW_bd : ∀ j, ‖(ε j)⁻¹ • wL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖wL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖zL2 j‖, norm_nonneg (wL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  have hZ_bd : ∀ j, ‖(ε j)⁻¹ • zL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖zL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖wL2 j‖, norm_nonneg (zL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  obtain ⟨φ₁, W, hφ₁, _, hweakW₁⟩ := hilbert_weak_subseq zero_le_one hW_bd
  obtain ⟨φ₂, Z, hφ₂, _, hweakZ₂⟩ := hilbert_weak_subseq zero_le_one (fun j => hZ_bd (φ₁ j))
  have hmass_mem : ∀ j, ‖(ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j))‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨sq_nonneg _, by nlinarith [hW_bd (φ₁ (φ₂ j)), norm_nonneg ((ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j)))]⟩
  obtain ⟨α₁, hα₁_mem, φ₃, hφ₃, hα₁_lim⟩ := isCompact_Icc.tendsto_subseq hmass_mem
  let φ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ j))
  have hφ_mono : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hweakW : ∀ u : Riesz.L2 D.μ, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • wL2 (φ j), u⟫) atTop (𝓝 ⟪W, u⟫) :=
    fun u => (hweakW₁ u).comp (hφ₂.comp hφ₃).tendsto_atTop
  have hweakZ : ∀ v : Riesz.L2 D.ν, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • zL2 (φ j), v⟫) atTop (𝓝 ⟪Z, v⟫) :=
    fun v => (hweakZ₂ v).comp hφ₃.tendsto_atTop
  set α₂ : ℝ := 1 - α₁
  have hα_sum : α₁ + α₂ = 1 := by dsimp [α₂]; ring
  have hmass1 : Tendsto (fun j => (∫ r, (wf (φ j) r) ^ 2 ∂D.μ) / (ε (φ j)) ^ 2) atTop (𝓝 α₁) := by
    refine hα₁_lim.congr fun j => ?_
    change ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
      hw_norm_sq (φ j), ← hwf_sq_eq (φ j), inv_mul_eq_div]
  have hmass2 : Tendsto (fun j => (∫ s, (zf (φ j) s) ^ 2 ∂D.ν) / (ε (φ j)) ^ 2) atTop (𝓝 α₂) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hmass1
    refine h1.congr fun j => ?_
    rw [hwf_sq_eq (φ j), hzf_sq_eq (φ j), ← hw_norm_sq (φ j), ← hz_norm_sq (φ j)]
    have hsum := hnorm_sum (φ j)
    field_simp [(hε_pos (φ j)).ne']
    linarith
  -- Centering of `W` and `Z`: `∫ wf j ∂D.μ = -‖wL2 j‖² / 2` (and same for `zf j`)
  have hW_cen : Riesz.Centered W := by
    let one_μ : Riesz.L2 D.μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have hone_ae : (one_μ : ℝ → ℝ) =ᵐ[D.μ] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hW_eq : ⟪W, one_μ⟫ = ∫ r, W r ∂D.μ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hone_ae.mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, one_mul])
    have hstep : ∀ j, ⟪(ε (φ j))⁻¹ • wL2 (φ j), one_μ⟫ = -(‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j))) := fun j => by
      rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial]
      have hint_eq : (∫ r, ⟪wL2 (φ j) r, one_μ r⟫ ∂D.μ) = ∫ r, wf (φ j) r ∂D.μ :=
        integral_congr_ae ((hw_ae (φ j)).mp (hone_ae.mono fun r h1 h2 => by
          dsimp only at h1 h2 ⊢; rw [RCLike.inner_apply, conj_trivial, h1, h2, one_mul]))
      rw [hint_eq]
      -- `1 = ∫ (1 + wf)² = 1 + 2 ∫ wf + ∫ wf²`
      have hunit1 : (∫ r, (1 + wf (φ j) r) ^ 2 ∂D.μ) = 1 := by
        rw [← hlift1 (fun r => (1 + wf (φ j) r) ^ 2) ((measurable_const.add (hwf_m (φ j))).pow_const 2)]
        have hae : (fun y : Space n => (1 + wf (φ j) ‖y‖) ^ 2 * F₀.1 y ^ e.p) =ᵐ[volume] fun y => |(z (φ j)).1 y| ^ e.p := by
          filter_upwards [volume.ae_ne (0 : Space n), hz1_eq (φ j)] with y hy hy1
          dsimp only [wf]; rw [add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul (hh_nn (φ j) ‖y‖),
            div_mul_cancel₀ _ two_ne_zero, hy1, abs_mul, abs_of_nonneg (hF₁_pos y hy).le,
            abs_of_nonneg (hh_nn (φ j) ‖y‖), Real.mul_rpow (hF₁_pos y hy).le (hh_nn (φ j) ‖y‖), mul_comm]
        rw [integral_congr_ae hae]; exact (hz (φ j)).1.2.2.1
      have hwf_int : Integrable (wf (φ j)) D.μ := (hwf_mem2 (φ j)).integrable one_le_two
      have hwf_sq_int : Integrable (fun r => (wf (φ j) r) ^ 2) D.μ := (hwf_mem2 (φ j)).integrable_sq
      have hexp : (fun r => (1 + wf (φ j) r) ^ 2) = fun r => (1 + 2 * wf (φ j) r) + (wf (φ j) r) ^ 2 := by
        ext r; ring
      have h12w : Integrable (fun r => (1 : ℝ) + 2 * wf (φ j) r) D.μ :=
        (integrable_const 1).add (hwf_int.const_mul 2)
      rw [hexp, integral_add h12w hwf_sq_int,
        integral_add (integrable_const 1) (hwf_int.const_mul 2), integral_const, probReal_univ, one_smul,
        integral_const_mul, hwf_sq_eq (φ j), ← hw_norm_sq (φ j)] at hunit1
      have hval : (∫ r, wf (φ j) r ∂D.μ) = -(‖wL2 (φ j)‖ ^ 2 / 2) := by linarith
      rw [hval]; field_simp [(hε_pos (φ j)).ne']
    have hzero : Tendsto (fun j => -(‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j)))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun j => ε (φ j) / 2) atTop (𝓝 0) := by
        simpa only [zero_div, Function.comp_def] using (hε_zero.comp hφ_mono.tendsto_atTop).div_const 2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => norm_nonneg _) fun j => ?_
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      have hle : ‖wL2 (φ j)‖ ^ 2 ≤ ε (φ j) ^ 2 := by nlinarith [hnorm_sum (φ j), sq_nonneg ‖zL2 (φ j)‖]
      have h2 : ‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j)) ≤ ε (φ j) ^ 2 / (2 * ε (φ j)) :=
        div_le_div_of_nonneg_right hle (by positivity)
      refine h2.trans_eq ?_; field_simp [(hε_pos (φ j)).ne']
    unfold Riesz.Centered; rw [← hW_eq]
    exact tendsto_nhds_unique (hweakW one_μ) (hzero.congr fun j => (hstep j).symm)
  have hZ_cen : Riesz.Centered Z := by
    let one_ν : Riesz.L2 D.ν := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have hone_ae : (one_ν : ℝ → ℝ) =ᵐ[D.ν] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hZ_eq : ⟪Z, one_ν⟫ = ∫ s, Z s ∂D.ν := by
      rw [L2.inner_def]
      refine integral_congr_ae (hone_ae.mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, hs, one_mul])
    have hstep : ∀ j, ⟪(ε (φ j))⁻¹ • zL2 (φ j), one_ν⟫ = -(‖zL2 (φ j)‖ ^ 2 / (2 * ε (φ j))) := fun j => by
      rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial]
      have hint_eq : (∫ s, ⟪zL2 (φ j) s, one_ν s⟫ ∂D.ν) = ∫ s, zf (φ j) s ∂D.ν :=
        integral_congr_ae ((hz_ae (φ j)).mp (hone_ae.mono fun s h1 h2 => by
          dsimp only at h1 h2 ⊢; rw [RCLike.inner_apply, conj_trivial, h1, h2, one_mul]))
      rw [hint_eq]
      have hunit2 : (∫ s, (1 + zf (φ j) s) ^ 2 ∂D.ν) = 1 := by
        rw [← hlift2 (fun s => (1 + zf (φ j) s) ^ 2) ((measurable_const.add (hzf_m (φ j))).pow_const 2)]
        have hae : (fun y : Space n => (1 + zf (φ j) ‖y‖) ^ 2 * F₀.2 y ^ e.r) =ᵐ[volume] fun y => |(z (φ j)).2 y| ^ e.r := by
          filter_upwards [volume.ae_ne (0 : Space n), hz2_eq (φ j)] with y hy hy2
          dsimp only [zf]; rw [add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul (hk_nn (φ j) ‖y‖),
            div_mul_cancel₀ _ two_ne_zero, hy2, abs_mul, abs_of_nonneg (hF₂_pos y hy).le,
            abs_of_nonneg (hk_nn (φ j) ‖y‖), Real.mul_rpow (hF₂_pos y hy).le (hk_nn (φ j) ‖y‖), mul_comm]
        rw [integral_congr_ae hae]; exact (hz (φ j)).1.2.2.2
      have hzf_int : Integrable (zf (φ j)) D.ν := (hzf_mem2 (φ j)).integrable one_le_two
      have hzf_sq_int : Integrable (fun s => (zf (φ j) s) ^ 2) D.ν := (hzf_mem2 (φ j)).integrable_sq
      have hexp : (fun s => (1 + zf (φ j) s) ^ 2) = fun s => (1 + 2 * zf (φ j) s) + (zf (φ j) s) ^ 2 := by
        ext s; ring
      have h12z : Integrable (fun s => (1 : ℝ) + 2 * zf (φ j) s) D.ν :=
        (integrable_const 1).add (hzf_int.const_mul 2)
      rw [hexp, integral_add h12z hzf_sq_int,
        integral_add (integrable_const 1) (hzf_int.const_mul 2), integral_const, probReal_univ, one_smul,
        integral_const_mul, hzf_sq_eq (φ j), ← hz_norm_sq (φ j)] at hunit2
      have hval : (∫ s, zf (φ j) s ∂D.ν) = -(‖zL2 (φ j)‖ ^ 2 / 2) := by linarith
      rw [hval]; field_simp [(hε_pos (φ j)).ne']
    have hzero : Tendsto (fun j => -(‖zL2 (φ j)‖ ^ 2 / (2 * ε (φ j)))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun j => ε (φ j) / 2) atTop (𝓝 0) := by
        simpa only [zero_div, Function.comp_def] using (hε_zero.comp hφ_mono.tendsto_atTop).div_const 2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => norm_nonneg _) fun j => ?_
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      have hle : ‖zL2 (φ j)‖ ^ 2 ≤ ε (φ j) ^ 2 := by nlinarith [hnorm_sum (φ j), sq_nonneg ‖wL2 (φ j)‖]
      have h2 : ‖zL2 (φ j)‖ ^ 2 / (2 * ε (φ j)) ≤ ε (φ j) ^ 2 / (2 * ε (φ j)) :=
        div_le_div_of_nonneg_right hle (by positivity)
      refine h2.trans_eq ?_; field_simp [(hε_pos (φ j)).ne']
    unfold Riesz.Centered; rw [← hZ_eq]
    exact tendsto_nhds_unique (hweakZ one_ν) (hzero.congr fun j => (hstep j).symm)
  -- Stationarity passes to the weak limit `(W, Z)`: `(e.P + 1) ⟪W, d₁⟫ + (e.Q + 1) ⟪Z, d₂⟫ = 0`!
  have hstat_lim : (e.P + 1) * ⟪W, d₁⟫ + (e.Q + 1) * ⟪Z, d₂⟫ = 0 := by
    let ψ₁ : ℝ → ℝ := fun r => if 0 < r then deriv x₀.1 (Real.log r) / x₀.1 (Real.log r) else 0
    let ψ₂ : ℝ → ℝ := fun s => if 0 < s then deriv x₀.2 (Real.log s) / x₀.2 (Real.log s) else 0
    have hψ₁_m : Measurable ψ₁ :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (((measurable_deriv _).comp Real.measurable_log).div (x₀.1.continuous.measurable.comp Real.measurable_log))
        measurable_const
    have hψ₂_m : Measurable ψ₂ :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (((measurable_deriv _).comp Real.measurable_log).div (x₀.2.continuous.measurable.comp Real.measurable_log))
        measurable_const
    have hd₁_cen : (∫ r, ψ₁ r ∂D.μ) = 0 := by
      have hd1_eig : d₁ = (e.P * e.Q) • D.C ((D.C†) d₁) := by
        conv_lhs => rw [hd₁_eq, hd₂_eq]
        rw [map_smul, smul_smul, mul_comm e.Q e.P]
      have hcen : (∫ r, d₁ r ∂D.μ) = 0 := D.centered_eigen e.product.ne' hd1_eig
      rw [← hcen]; exact integral_congr_ae (hd₁_ae.symm)
    have hd₂_cen : (∫ s, ψ₂ s ∂D.ν) = 0 := by
      have hd1_eig : d₁ = (e.P * e.Q) • D.C ((D.C†) d₁) := by
        conv_lhs => rw [hd₁_eq, hd₂_eq]
        rw [map_smul, smul_smul, mul_comm e.Q e.P]
      have hcen : (∫ s, ((D.C†) d₁) s ∂D.ν) = 0 := radialData_adjoint_centered D
        (D.centered_eigen e.product.ne' hd1_eig)
      have hd2_c : (∫ s, d₂ s ∂D.ν) = 0 := by
        rw [hd₂_eq, integral_congr_ae (Lp.coeFn_smul e.P ((D.C†) d₁))]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hcen, mul_zero]
      rw [← hd2_c]; exact integral_congr_ae (hd₂_ae.symm)
    have hstat_j : ∀ j, (e.P + 1) * ⟪(ε (φ j))⁻¹ • wL2 (φ j), d₁⟫ +
        (e.Q + 1) * ⟪(ε (φ j))⁻¹ • zL2 (φ j), d₂⟫ = 0 := fun j => by
      have h1 : ⟪wL2 (φ j), d₁⟫ = ∫ y : Space n, (z (φ j)).1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖ := by
        have hint_lift := hlift1 (fun r => (1 + wf (φ j) r) * ψ₁ r) ((measurable_const.add (hwf_m (φ j))).mul hψ₁_m)
        have hvol_eq : (∫ y : Space n, (z (φ j)).1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖) =
            ∫ y : Space n, ((1 + wf (φ j) ‖y‖) * ψ₁ ‖y‖) * F₀.1 y ^ e.p := by
          refine integral_congr_ae ?_
          filter_upwards [volume.ae_ne (0 : Space n), hz1_eq (φ j)] with y hy hy1
          have hF := hF₁_pos y hy
          dsimp only [wf]; rw [add_sub_cancel, hy1, Real.mul_rpow hF.le (hh_nn (φ j) ‖y‖)]
          have hF_sq : F₀.1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) = F₀.1 y ^ e.p := by
            rw [← Real.rpow_add hF, add_halves]
          calc F₀.1 y ^ (e.p / 2) * (1 + h_rad (φ j) ‖y‖) ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖
              = (1 + h_rad (φ j) ‖y‖) ^ (e.p / 2) * ψ₁ ‖y‖ * (F₀.1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2)) := by ring
            _ = (1 + h_rad (φ j) ‖y‖) ^ (e.p / 2) * ψ₁ ‖y‖ * F₀.1 y ^ e.p := by rw [hF_sq]
        rw [hvol_eq, hint_lift]
        have hadd_int : (∫ r, (1 + wf (φ j) r) * ψ₁ r ∂D.μ) = (∫ r, ψ₁ r ∂D.μ) + ∫ r, wf (φ j) r * ψ₁ r ∂D.μ := by
          have hi1 : Integrable ψ₁ D.μ := ((Lp.memLp d₁).integrable one_le_two).congr hd₁_ae
          have hi2 : Integrable (fun r => wf (φ j) r * ψ₁ r) D.μ :=
            ((Lp.memLp (wL2 (φ j))).integrable_mul (Lp.memLp d₁)).congr ((hw_ae (φ j)).mp (hd₁_ae.mono fun r h1 h2 => by dsimp only [Pi.mul_apply] at h1 h2 ⊢; rw [h1, h2]))
          have hrew : (fun r => (1 + wf (φ j) r) * ψ₁ r) = fun r => ψ₁ r + wf (φ j) r * ψ₁ r := by ext r; ring
          rw [hrew, integral_add hi1 hi2]
        rw [hadd_int, hd₁_cen, zero_add, L2.inner_def]
        refine integral_congr_ae ((hw_ae (φ j)).mp (hd₁_ae.mono fun r h1 h2 => ?_))
        dsimp only at h1 h2 ⊢
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      have h2 : ⟪zL2 (φ j), d₂⟫ = ∫ y : Space n, (z (φ j)).2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖ := by
        have hint_lift := hlift2 (fun s => (1 + zf (φ j) s) * ψ₂ s) ((measurable_const.add (hzf_m (φ j))).mul hψ₂_m)
        have hvol_eq : (∫ y : Space n, (z (φ j)).2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖) =
            ∫ y : Space n, ((1 + zf (φ j) ‖y‖) * ψ₂ ‖y‖) * F₀.2 y ^ e.r := by
          refine integral_congr_ae ?_
          filter_upwards [volume.ae_ne (0 : Space n), hz2_eq (φ j)] with y hy hy2
          have hF := hF₂_pos y hy
          dsimp only [zf]; rw [add_sub_cancel, hy2, Real.mul_rpow hF.le (hk_nn (φ j) ‖y‖)]
          have hF_sq : F₀.2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) = F₀.2 y ^ e.r := by
            rw [← Real.rpow_add hF, add_halves]
          calc F₀.2 y ^ (e.r / 2) * (1 + k_rad (φ j) ‖y‖) ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖
              = (1 + k_rad (φ j) ‖y‖) ^ (e.r / 2) * ψ₂ ‖y‖ * (F₀.2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2)) := by ring
            _ = (1 + k_rad (φ j) ‖y‖) ^ (e.r / 2) * ψ₂ ‖y‖ * F₀.2 y ^ e.r := by rw [hF_sq]
        rw [hvol_eq, hint_lift]
        have hadd_int : (∫ s, (1 + zf (φ j) s) * ψ₂ s ∂D.ν) = (∫ s, ψ₂ s ∂D.ν) + ∫ s, zf (φ j) s * ψ₂ s ∂D.ν := by
          have hi1 : Integrable ψ₂ D.ν := ((Lp.memLp d₂).integrable one_le_two).congr hd₂_ae
          have hi2 : Integrable (fun s => zf (φ j) s * ψ₂ s) D.ν :=
            ((Lp.memLp (zL2 (φ j))).integrable_mul (Lp.memLp d₂)).congr ((hz_ae (φ j)).mp (hd₂_ae.mono fun s h1 h2 => by dsimp only [Pi.mul_apply] at h1 h2 ⊢; rw [h1, h2]))
          have hrew : (fun s => (1 + zf (φ j) s) * ψ₂ s) = fun s => ψ₂ s + zf (φ j) s * ψ₂ s := by ext s; ring
          rw [hrew, integral_add hi1 hi2]
        rw [hadd_int, hd₂_cen, zero_add, L2.inner_def]
        refine integral_congr_ae ((hz_ae (φ j)).mp (hd₂_ae.mono fun s h1 h2 => ?_))
        dsimp only at h1 h2 ⊢
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      rw [inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      rw [h1, h2]
      have hraw := hstat_raw (φ j)
      have hfact : (e.P + 1) * ((ε (φ j))⁻¹ * ∫ y, (z (φ j)).1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖) +
          (e.Q + 1) * ((ε (φ j))⁻¹ * ∫ y, (z (φ j)).2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖) =
          (ε (φ j))⁻¹ * ((e.P + 1) * (∫ y, (z (φ j)).1 y ^ (e.p / 2) * F₀.1 y ^ (e.p / 2) * ψ₁ ‖y‖) +
            (e.Q + 1) * (∫ y, (z (φ j)).2 y ^ (e.r / 2) * F₀.2 y ^ (e.r / 2) * ψ₂ ‖y‖)) := by ring
      rw [hfact, hraw, mul_zero]
    have hlim := ((hweakW d₁).const_mul (e.P + 1)).add ((hweakZ d₂).const_mul (e.Q + 1))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => (hstat_j j).symm)
  -- Apply `deficit_eq_scalar_sub_cross_radial`, `radial_cross_term_limit`, and `slot_relaxed_liminf_of_weak`!
  have hfh_mem : ∀ j, MemLp (fun y : Space n => F₀.1 y * h_rad j ‖y‖) (ENNReal.ofReal e.p) volume := fun j =>
    ((hz j).1.1.sub hF₀_unit.1).ae_eq ((hz1_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hgk_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * k_rad j ‖y‖) (ENNReal.ofReal e.r) volume := fun j =>
    ((hz j).1.2.1.sub hF₀_unit.2.1).ae_eq ((hz2_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hdef_id := fun j => deficit_eq_scalar_sub_cross_radial e hx₀_fib D hD rfl hF₀_ext (hz (φ j))
    (hh_m (φ j)) (hk_m (φ j)) (hz1_eq (φ j)) (hz2_eq (φ j))
  have hcross_lim := radial_cross_term_limit e hx₀_fib D hD rfl hF₀_ext
    (fun j => hh_m (φ j)) (fun j => hk_m (φ j)) (fun j => hh_nn (φ j)) (fun j => hk_nn (φ j))
    (fun j => hfh_mem (φ j)) (fun j => hgk_mem (φ j))
    (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => hw_ae (φ j)) (fun j => hz_ae (φ j)) (fun j => hnorm_sum (φ j))
    hweakW hweakZ
  -- Single-slot relaxed lower bounds via `StabilityFull.slot_relaxed_liminf_of_weak`!
  have hw_C_eq : ∀ j r, HlsLean.Stability.mazur e.p (1 + ((h_rad (φ j) r : ℝ) : ℂ)) - 1 = ((wf (φ j) r : ℝ) : ℂ) := fun j r => by
    have h1 : (1 : ℂ) + ((h_rad (φ j) r : ℝ) : ℂ) = (((1 + h_rad (φ j) r : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hh_nn (φ j) r), Complex.real_smul]
    push_cast
    have ha := hh_nn (φ j) r
    have hpow : (1 + h_rad (φ j) r) ^ (e.p / 2 - 1) * (1 + h_rad (φ j) r) = (1 + h_rad (φ j) r) ^ (e.p / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hp0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [wf]; rw [← hpow]; push_cast; rfl
  have hz_C_eq : ∀ j s, HlsLean.Stability.mazur e.r (1 + ((k_rad (φ j) s : ℝ) : ℂ)) - 1 = ((zf (φ j) s : ℝ) : ℂ) := fun j s => by
    have h1 : (1 : ℂ) + ((k_rad (φ j) s : ℝ) : ℂ) = (((1 + k_rad (φ j) s : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hk_nn (φ j) s), Complex.real_smul]
    push_cast
    have ha := hk_nn (φ j) s
    have hpow : (1 + k_rad (φ j) s) ^ (e.r / 2 - 1) * (1 + k_rad (φ j) s) = (1 + k_rad (φ j) s) ^ (e.r / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hr0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [zf]; rw [← hpow]; push_cast; rfl
  have hslot1 := slot_relaxed_liminf_of_weak (μ := D.μ) (q := e.p) (κ := kappaSigned e.p) (α := α₁)
    hp_gt ((kappaSigned_le_kappa hp_gt).trans (kappa_le_dq hp_gt))
    ((kappaSigned_le_kappa hp_gt).trans (kappa_le_half hp_gt))
    (kappaSigned_mul_le_mazurCostC hp_gt)
    (h := fun j r => ((h_rad (φ j) r : ℝ) : ℂ)) (ε := fun j => ε (φ j))
    (W_re := (W : ℝ → ℝ)) (W_im := fun _ => (0 : ℝ))
    (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => by
      simp_rw [hw_C_eq j]
      exact Complex.ofRealCLM.comp_memLp' (hwf_mem2 (φ j)))
    (fun j => by
      have h := (hdef_id j).1
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
    (by
      refine hmass1.congr fun j => ?_
      congr 1; refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only; rw [hw_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    (Lp.memLp W) (memLp_const 0)
    (by
      have h := hweakW W
      rw [real_inner_self_eq_norm_sq] at h
      have hW_sq : ‖W‖ ^ 2 = ∫ r, (W r) ^ 2 ∂D.μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      rw [hW_sq] at h
      refine h.congr fun j => ?_
      rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
      refine integral_congr_ae ((hw_ae (φ j)).mono fun r hr => ?_)
      dsimp only at hr ⊢
      rw [hw_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hr, div_eq_inv_mul, mul_comm (W r), mul_assoc])
    (by
      refine tendsto_const_nhds.congr fun j => ?_
      simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
    (show 0 < δ / 3 by positivity)
  have hslot2 := slot_relaxed_liminf_of_weak (μ := D.ν) (q := e.r) (κ := kappaSigned e.r) (α := α₂)
    hr_gt ((kappaSigned_le_kappa hr_gt).trans (kappa_le_dq hr_gt))
    ((kappaSigned_le_kappa hr_gt).trans (kappa_le_half hr_gt))
    (kappaSigned_mul_le_mazurCostC hr_gt)
    (h := fun j s => ((k_rad (φ j) s : ℝ) : ℂ)) (ε := fun j => ε (φ j))
    (W_re := (Z : ℝ → ℝ)) (W_im := fun _ => (0 : ℝ))
    (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => by
      simp_rw [hz_C_eq j]
      exact Complex.ofRealCLM.comp_memLp' (hzf_mem2 (φ j)))
    (fun j => by
      have h := (hdef_id j).2.1
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
    (by
      refine hmass2.congr fun j => ?_
      congr 1; refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only; rw [hz_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
    (Lp.memLp Z) (memLp_const 0)
    (by
      have h := hweakZ Z
      rw [real_inner_self_eq_norm_sq] at h
      have hZ_sq : ‖Z‖ ^ 2 = ∫ s, (Z s) ^ 2 ∂D.ν := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
      rw [hZ_sq] at h
      refine h.congr fun j => ?_
      rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
      refine integral_congr_ae ((hz_ae (φ j)).mono fun s hs => ?_)
      dsimp only at hs ⊢
      rw [hz_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hs, div_eq_inv_mul, mul_comm (Z s), mul_assoc])
    (by
      refine tendsto_const_nhds.congr fun j => ?_
      simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
    (show 0 < δ / 3 by positivity)
  -- Weak lower semicontinuity: `‖W‖² ≤ α₁` and `‖Z‖² ≤ α₂`
  have hW_sq_eq : (∫ r, (W r) ^ 2 ∂D.μ) = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hZ_sq_eq : (∫ s, (Z s) ^ 2 ∂D.ν) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hW_le_α1 : ‖W‖ ^ 2 ≤ α₁ := by
    have hlim_in : Tendsto (fun j => ⟪(ε (φ j))⁻¹ • wL2 (φ j), W⟫) atTop (𝓝 (‖W‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using hweakW W
    have hlim_n : Tendsto (fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ * ‖W‖) atTop (𝓝 (Real.sqrt α₁ * ‖W‖)) := by
      have hsq : Tendsto (fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2) atTop (𝓝 α₁) := hα₁_lim
      have hsqrt := hsq.sqrt
      have heq : (fun j => Real.sqrt (‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2)) = fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ := by
        ext j; exact Real.sqrt_sq (norm_nonneg _)
      rw [heq] at hsqrt
      exact hsqrt.mul_const ‖W‖
    have hle : ‖W‖ ^ 2 ≤ Real.sqrt α₁ * ‖W‖ :=
      le_of_tendsto_of_tendsto hlim_in hlim_n (Eventually.of_forall fun j => real_inner_le_norm _ _)
    have hα1_nn : 0 ≤ α₁ := hα₁_mem.1
    rcases (norm_nonneg W).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]; exact hα1_nn
    · have h1 : ‖W‖ ≤ Real.sqrt α₁ := by nlinarith
      calc ‖W‖ ^ 2 ≤ (Real.sqrt α₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = α₁ := Real.sq_sqrt hα1_nn
  have hZ_le_α2 : ‖Z‖ ^ 2 ≤ α₂ := by
    have hlim_in : Tendsto (fun j => ⟪(ε (φ j))⁻¹ • zL2 (φ j), Z⟫) atTop (𝓝 (‖Z‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using hweakZ Z
    have hsq_Z : Tendsto (fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ ^ 2) atTop (𝓝 α₂) := by
      refine hmass2.congr fun j => ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
        hz_norm_sq (φ j), ← hzf_sq_eq (φ j), inv_mul_eq_div]
    have hlim_n : Tendsto (fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ * ‖Z‖) atTop (𝓝 (Real.sqrt α₂ * ‖Z‖)) := by
      have hsqrt := hsq_Z.sqrt
      have heq : (fun j => Real.sqrt (‖(ε (φ j))⁻¹ • zL2 (φ j)‖ ^ 2)) = fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ := by
        ext j; exact Real.sqrt_sq (norm_nonneg _)
      rw [heq] at hsqrt
      exact hsqrt.mul_const ‖Z‖
    have hle : ‖Z‖ ^ 2 ≤ Real.sqrt α₂ * ‖Z‖ :=
      le_of_tendsto_of_tendsto hlim_in hlim_n (Eventually.of_forall fun j => real_inner_le_norm _ _)
    have hα2_nn : 0 ≤ α₂ := sub_nonneg.mpr hα₁_mem.2
    rcases (norm_nonneg Z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]; exact hα2_nn
    · have h1 : ‖Z‖ ≤ Real.sqrt α₂ := by nlinarith
      calc ‖Z‖ ^ 2 ≤ (Real.sqrt α₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = α₂ := Real.sq_sqrt hα2_nn
  -- Combine spectral block lower bound + relaxed lower bounds + cross-term limit → contradiction!
  have hspec := dilation_plus_normal_quadratic_lower e D hm_eq hd₁_ne hd₂_eq hd₁_eq hW_cen hZ_cen hstat_lim
  have hcross_ev : ∀ᶠ j in atTop,
      ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h_rad (φ j) ‖y‖, fun y => F₀.2 y * k_rad (φ j) ‖y‖)) /
        (ε (φ j)) ^ 2 ≤ (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 := by
    have h := hcross_lim.eventually (gt_mem_nhds (show (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ <
      (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 by linarith))
    exact h.mono fun _ hj => hj.le
  obtain ⟨j, hj1, hj2, hj3⟩ := (hslot1.and (hslot2.and hcross_ev)).exists
  simp only [zero_pow two_ne_zero, integral_zero, add_zero, mul_zero, hW_sq_eq, hZ_sq_eq] at hj1 hj2
  have hdef_j : deficit e (z (φ j)) / (ε (φ j)) ^ 2 =
      (∫ r, mazurCostC e.p (1 + ((h_rad (φ j) r : ℝ) : ℂ)) ∂D.μ) / (ε (φ j)) ^ 2 +
      (∫ s, mazurCostC e.r (1 + ((k_rad (φ j) s : ℝ) : ℂ)) ∂D.ν) / (ε (φ j)) ^ 2 -
      ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h_rad (φ j) ‖y‖, fun y => F₀.2 y * k_rad (φ j) ‖y‖)) / (ε (φ j)) ^ 2 := by
    have h := (hdef_id j).2.2
    simp only [Complex.ofReal_add, Complex.ofReal_one] at h
    rw [h]; ring
  have hlow : radialLocalCoeff e D - δ ≤ deficit e (z (φ j)) / (ε (φ j)) ^ 2 := by
    have hc1 : radialLocalCoeff e D ≤ kappaSigned e.p := (min_le_left _ _).trans (min_le_left _ _)
    have hc2 : radialLocalCoeff e D ≤ kappaSigned e.r := (min_le_left _ _).trans (min_le_right _ _)
    have hc3 : radialLocalCoeff e D ≤ lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)) :=
      min_le_right _ _
    have hm1 : radialLocalCoeff e D * (α₁ - ‖W‖ ^ 2) ≤ kappaSigned e.p * (α₁ - ‖W‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hW_le_α1)
    have hm2 : radialLocalCoeff e D * (α₂ - ‖Z‖ ^ 2) ≤ kappaSigned e.r * (α₂ - ‖Z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc2 (sub_nonneg.mpr hZ_le_α2)
    have hm3 : radialLocalCoeff e D * (‖W‖ ^ 2 + ‖Z‖ ^ 2) ≤
        lowerRoot (dq e.p) (dq e.r) (2 * ‖compression D‖ / (e.p * e.r)) * (‖W‖ ^ 2 + ‖Z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc3 (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hdef_j]
    linarith [hα_sum]
  have hbad_j : deficit e (z (φ j)) / (ε (φ j)) ^ 2 < radialLocalCoeff e D - δ := by
    rw [hdef_eq (φ j), hε_sq (φ j), hdist_eq (φ j), div_lt_iff₀ (hd_pos (φ j))]
    exact hbad_raw (φ j)
  linarith

/-- **Unconditional Local Lower Bound on `RadialUnit e` (`SmoothDependence.LocalLower`):**
for ALL `n ≥ 1`, ALL `0 < α ≤ min 2 n`, ALL `1 < p, q < ∞` (weighted & unweighted, super- & sublinear). -/
theorem radial_local_lower {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    LocalLower e {z | RadialUnit e z} := by
  obtain ⟨D, _, hc_pos, hloc⟩ := radial_local_lower_exact e ho
  obtain ⟨r, hr, hbound⟩ := hloc (radialLocalCoeff e D / 2) (half_pos hc_pos)
  refine ⟨r, hr, radialLocalCoeff e D / 2, half_pos hc_pos, fun z hz hle => ?_⟩
  have h := hbound z hz hle
  linarith

/-- **LEVEL A MAIN THEOREM — Unconditional Full Two-Slot Global Bianchi–Egnell Stability on
Radially Decreasing Pairs (ALL `n ≥ 1`, ALL `0 < α ≤ min 2 n`, ALL `1 < p, q < ∞` including
sublinear `min P Q < 1`, weighted AND unweighted — NO `f = F ∨ g = G` restriction!):** -/
theorem radial_two_slot_global_stability {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    GlobalEstimate e {z | RadialUnit e z} :=
  (physical_bianchi_egnell_unconditional e).2.2.2.mpr (radial_local_lower e ho)

/-- **Pure Bare-Mathlib Level A Main Theorem (Zero Internal Wrappers):**
For EVERY admissible `e : BareExponents n` with `e.α ≤ 2` (weighted OR unweighted, superlinear OR
sublinear), there exist `c, c' > 0` such that EVERY pair of nonnegative radially decreasing unit
functions `f, g : EuclideanSpace ℝ (Fin n) → ℝ` simultaneously satisfies:
1. `c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g`, AND
2. `c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g`. -/
theorem bare_radial_two_slot_global_stability {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        IsRadialDecreasing f → IsRadialDecreasing g →
        c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
        bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g ∧
        c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨c, hc, hc', hglob⟩ := radial_two_slot_global_stability e.toGlobal ho
  refine ⟨c, c / max (comparison 2 e.toGlobal.p) (comparison 2 e.toGlobal.r), hc, hc',
    fun f g hfm hgm hfn hgn hf_nn hg_nn hf_rad hg_rad => ?_⟩
  have hrad : RadialUnit e.toGlobal (f, g) :=
    ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfn, hgn⟩,
     ⟨hf_nn, hf_rad.2⟩, ⟨hg_nn, hg_rad.2⟩⟩
  have h := hglob (f, g) hrad
  rw [← bianchiEgnellDeficit_eq_smooth e f g, ← bareMazurDistSq_eq_smooth e f g,
    ← bareLpPowerDist_eq_smooth e f g] at h
  exact h

end LevelARadialGlobal


/-! ## From local coercivity to global coercivity by simultaneous polarization

A common polarization can be joined to the identity by moving its mirror
to infinity. On the whole path the deficit is bounded by its initial value.
A local lower bound therefore prevents crossing a small fixed distance level.
We use this observation before passing to the limit in the polarizations.
-/
section Polarization
open PDE.Analysis.Rearrangement
open scoped NNReal
open HlsLean.Rearrangement
variable {n : ℕ}

namespace Truncation
variable {A B K : ℝ → ℝ≥0∞} {F G : Space n → ℝ≥0∞}
private def cap (i : ℕ) (A : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := A t ⊓ (i : ℝ≥0∞)

private theorem cap_le (A : ℝ → ℝ≥0∞) (t : ℝ) (i : ℕ) : cap i A t ≤ A t :=
  inf_le_left

private theorem cap_top (A : ℝ → ℝ≥0∞) (t : ℝ) (i : ℕ) : cap i A t ≠ ∞ :=
  ((inf_le_right : A t ⊓ (i : ℝ≥0∞) ≤ i).trans_lt (ENNReal.natCast_lt_top _)).ne

private theorem cap_mono (A : ℝ → ℝ≥0∞) (t : ℝ) : Monotone fun i => cap i A t :=
  fun _ _ hij => inf_le_inf_left _ (Nat.cast_le.mpr hij)

private theorem cap_anti (hA : Antitone A) (i : ℕ) : Antitone (cap i A) :=
  fun _ _ h => inf_le_inf_right _ (hA h)

private theorem cap_sup (A : ℝ → ℝ≥0∞) (t : ℝ) : (⨆ i, cap i A t) = A t := by
  unfold cap
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

private theorem capped_pair (hA : Antitone A) (hB : Antitone B) (hK : Antitone K)
    (hF : Measurable F) (hG : Measurable G) :
    integralPair A B K F G =
      ⨆ i, integralPair (cap i A) (cap i B) (cap i K) F G := by
  let W (i : ℕ) (p : Space n × Space n) := cap i K (dist p.1 p.2) * cap i A ‖p.1‖ *
    cap i B ‖p.2‖ * (F p.1 * G p.2)
  have hm (i : ℕ) : Measurable (W i) :=
    ((((cap_anti hK i).measurable.comp (measurable_fst.dist measurable_snd)).mul
      ((cap_anti hA i).measurable.comp measurable_fst.norm)).mul
      ((cap_anti hB i).measurable.comp measurable_snd.norm)).mul
      ((hF.comp measurable_fst).mul (hG.comp measurable_snd))
  have hd : Monotone W := by
    intro i j h p
    unfold W
    gcongr <;> exact cap_mono _ _ h
  change _ = ⨆ i, ∫⁻ p, W i p ∂((volume : Measure (Space n)).prod volume)
  rw [← lintegral_iSup hm hd]
  refine lintegral_congr fun p => ?_
  apply le_antisymm
  · rw [← cap_sup K (dist p.1 p.2), ← cap_sup A ‖p.1‖, ← cap_sup B ‖p.2‖]
    simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine iSup_le fun i => iSup_le fun j => iSup_le fun k => ?_
    refine le_iSup_of_le (max (max i j) k) ?_
    unfold W
    gcongr <;> apply cap_mono <;> omega
  · refine iSup_le fun i => ?_
    unfold W
    gcongr <;> apply cap_le

private def bounded (i : ℕ) (A : ℝ → ℝ≥0∞) (r : ℝ) := (cap i A r).toReal
private theorem pair_iterated (hA : Antitone A) (hB : Antitone B) (hK : Antitone K)
    (hF : AEMeasurable F volume) (hG : AEMeasurable G volume) :
    integralPair A B K F G =
      ∫⁻ x, ∫⁻ y, K (dist x y) * A ‖x‖ * B ‖y‖ * (F x * G y) := by
  have h : Measurable (fun p : Space n × Space n => K (dist p.1 p.2) * A ‖p.1‖ * B ‖p.2‖) :=
    ((hK.measurable.comp (measurable_fst.dist measurable_snd)).mul
      (hA.measurable.comp measurable_fst.norm)).mul (hB.measurable.comp measurable_snd.norm)
  apply lintegral_prod
  exact h.aemeasurable.mul ((hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

theorem negativePower {l : ℝ} (hl : 0 ≤ l) :
    Antitone fun t : ℝ => (ENNReal.ofReal t) ^ (-l) := by
  intro a b h
  dsimp only
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hl)


private theorem bounded_anti (hA : Antitone A) (i : ℕ) : Antitone (bounded i A) :=
  fun _ _ h => ENNReal.toReal_mono (cap_top _ _ _) (cap_anti hA i h)

private theorem capped_interaction (A B K : ℝ → ℝ≥0∞) {f g : Space n → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (i : ℕ) :
    integralPair (cap i A) (cap i B) (cap i K) (fun x => ‖f x‖ₑ) (fun y => ‖g y‖ₑ) =
      interaction (bounded i A) (bounded i B) (bounded i K) f g := by
  refine lintegral_congr fun z => ?_
  have h₁ : 0 ≤ f z.1 := hf _
  have h₂ : 0 ≤ g z.2 := hg _
  simp only [bounded, Real.enorm_eq_ofReal_abs, abs_of_nonneg h₁, abs_of_nonneg h₂,
    ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cap_top _ _ _), mul_assoc]

theorem pol_nn {f : Space n → ℝ} (hf : 0 ≤ f) (a : Space n) : 0 ≤ polarize a f :=
  fun x => polarize_mem (s := Ici (0:ℝ)) hf a x

theorem pairing_polarize (e : Exponents n) {f g : Space n → ℝ} (a : Space n)
    (hm : Measurable f) (hn : Measurable g) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : e.unitPair (f,g)) (h' : e.unitPair (polarize a f,polarize a g)) :
    e.pairing (f,g) ≤ e.pairing (polarize a f,polarize a g) := by
  have hp := pol_nn hf a
  have hq := pol_nn hg a
  apply (ENNReal.ofReal_le_ofReal_iff (pairing_nonneg e h'.1 h'.2.1
    (ae_of_all _ hp) (ae_of_all _ hq))).mp
  rw [ofReal_pairing_eq_lintegral e h.1 h.2.1 (ae_of_all _ hf) (ae_of_all _ hg),
      ofReal_pairing_eq_lintegral e h'.1 h'.2.1 (ae_of_all _ hp) (ae_of_all _ hq)]
  have A := negativePower e.admissible.left
  have B := negativePower e.admissible.right
  have K := negativePower (sub_nonneg.mpr e.admissible.subdim.le)
  have hle : integralPair _ _ _ (fun x => ‖f x‖ₑ) (fun y => ‖g y‖ₑ) ≤
      integralPair _ _ _ (fun x => ‖polarize a f x‖ₑ) (fun y => ‖polarize a g y‖ₑ) :=
    (capped_pair A B K hm.enorm hn.enorm).trans_le
      ((iSup_mono fun i => by
        rw [capped_interaction _ _ _ hf hg, capped_interaction _ _ _ hp hq]
        exact polarization_le (bounded_anti A i) (bounded_anti B i) (bounded_anti K i)
          (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
          (fun _ => ENNReal.toReal_nonneg) hm hn hf hg a).trans_eq
        (capped_pair A B K (hm.polarize a).enorm (hn.polarize a).enorm).symm)
  rw [pair_iterated A B K hm.enorm.aemeasurable hn.enorm.aemeasurable,
    pair_iterated A B K (hm.polarize a).enorm.aemeasurable
      (hn.polarize a).enorm.aemeasurable] at hle
  simpa only [dist_eq_norm, ofReal_norm] using hle

end Truncation

private theorem pol_unit_slot {p : ℝ} {u : Space n → ℝ} (hp : 0 < p)
    (hm : Measurable u) (hu : UnitLp volume p u) (a : Space n) :
    MemLp (polarize a u) (ENNReal.ofReal p) volume ∧ (∫ x, |polarize a u x| ^ p) = 1 := by
  have h : eLpNorm u (ENNReal.ofReal p) volume = 1 :=
    ((memLp_unit_iff_eLpNorm hp).mp ⟨hu.1, by simpa only [moment,Real.norm_eq_abs] using hu.2⟩).2
  refine (memLp_unit_iff_eLpNorm hp).mpr ⟨(hm.polarize a).aestronglyMeasurable, ?_⟩
  rw [← h, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    lintegral_comp_polarize a hm (ψ := fun t => ‖t‖ₑ ^ (ENNReal.ofReal p).toReal) (by fun_prop)]

private def pol (a : Space n) (z : Pair n) : Pair n := (polarize a z.1, polarize a z.2)

private theorem pol_unit {e : Exponents n} {z : Pair n} (h : e.unitPair z)
    (hf : Measurable z.1) (hg : Measurable z.2) (a : Space n) : e.unitPair (pol a z) := by
  have h₁ := pol_unit_slot (p_pos e) hf (unit_slots h).1 a
  have h₂ := pol_unit_slot (r_pos e) hg (unit_slots h).2 a
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

private theorem pol_deficit {e : Exponents n} {z : Pair n} (h : e.unitPair z)
    (hf : Measurable z.1) (hg : Measurable z.2) (hu : 0 ≤ z.1) (hv : 0 ≤ z.2)
    (a : Space n) : deficit e (pol a z) ≤ deficit e z := by
  have hp := pol_unit h hf hg a
  have hle := Truncation.pairing_polarize e a hf hg hu hv h hp
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (sharpConst_pos e).le) _
  rw [abs_of_nonneg (pairing_nonneg e h.1 h.2.1 (ae_of_all _ hu) (ae_of_all _ hv))]
  exact hle.trans (le_abs_self _)



/-- A change in one input changes its squared cost uniformly over unit comparison functions. -/
private lemma slot_variation {p : ℝ} (hp : 0 < p) {u v F : Space n → ℝ}
    (hu : UnitLp volume p u) (hv : UnitLp volume p v) (hF : UnitLp volume p F) :
    mazurDistSq volume p u F - mazurDistSq volume p v F ≤
      4 * Real.sqrt (mazurDistSq volume p u v) := by
  let M (a : Space n → ℝ) (ha : UnitLp volume p a) : Lp ℝ 2 (volume : Measure (Space n)) :=
    (show MemLp (fun x => mazur p (a x)) 2 volume by
      simpa only [mazur, ENNReal.ofReal_ofNat] using radial_mem hp two_pos ha.1).toLp _
  have hM (a : Space n → ℝ) (ha : UnitLp volume p a) :
      ⇑(M a ha) =ᵐ[volume] fun x => mazur p (a x) := MemLp.coeFn_toLp _
  have hsq (a b : Space n → ℝ) (ha : UnitLp volume p a) (hb : UnitLp volume p b) :
      mazurDistSq volume p a b = ‖M a ha - M b hb‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M a ha) (M b hb), hM a ha, hM b hb] with x hs h₁ h₂
    simp only [hs, Pi.sub_apply, h₁, h₂, real_inner_self_eq_norm_sq]
  have hu' := mazurDistSq_le_four hp hu hF
  have hv' := mazurDistSq_le_four hp hv hF
  rw [hsq u F hu hF] at hu' ⊢
  rw [hsq v F hv hF] at hv' ⊢
  rw [hsq u v hu hv, Real.sqrt_sq (norm_nonneg _), sq_sub_sq]
  have h₁ := norm_nonneg (M u hu - M F hF)
  have h₂ := norm_nonneg (M v hv - M F hF)
  have hd := norm_sub_norm_le (M u hu - M F hF) (M v hv - M F hF)
  rw [sub_sub_sub_cancel_right] at hd
  rw [mul_comm (_ + _), mul_comm (4 : ℝ)]
  exact mul_le_mul hd (by nlinarith [sq_nonneg (‖M u hu - M F hF‖ - 2), sq_nonneg (‖M v hv - M F hF‖ - 2)]) (add_nonneg h₁ h₂) (norm_nonneg _)

private lemma distance_variation {e : Exponents n} {x y : Pair n} (hx : e.unitPair x)
    (hy : e.unitPair y) :
    distanceSq e x - distanceSq e y ≤
      4 * Real.sqrt (mazurDistSq volume e.p x.1 y.1) +
      4 * Real.sqrt (mazurDistSq volume e.r x.2 y.2) := by
  rw [sub_le_comm]
  apply (mazur_glb e y).2
  rintro _ ⟨F, hF, rfl⟩
  have ha := slot_variation (p_pos e) (unit_slots hx).1 (unit_slots hy).1
    (optimizer_slots e F hF).1
  have hb := slot_variation (r_pos e) (unit_slots hx).2 (unit_slots hy).2
    (optimizer_slots e F hF).2
  have hc := (mazur_glb e x).1 (mem_image_of_mem _ hF)
  unfold mazurCost at hc ⊢
  linarith only [ha,hb,hc]

private lemma distance_limit {e : Exponents n} {z : Pair n} {u : ℕ → Pair n}
    (hz : e.unitPair z) (hu : ∀ i, e.unitPair (u i))
    (hf : Tendsto (fun i => ∫ x, |(u i).1 x - z.1 x| ^ e.p) atTop (𝓝 0))
    (hg : Tendsto (fun i => ∫ x, |(u i).2 x - z.2 x| ^ e.r) atTop (𝓝 0)) :
    Tendsto (fun i => distanceSq e (u i)) atTop (𝓝 (distanceSq e z)) := by
  have ha := mazur_tendsto (p_gt_one e) (fun i => (unit_slots (hu i)).1)
    (fun _ => (unit_slots hz).1) hf
  have hb := mazur_tendsto (r_gt_one e) (fun i => (unit_slots (hu i)).2)
    (fun _ => (unit_slots hz).2) hg
  have hd := (ha.sqrt.const_mul 4).add (hb.sqrt.const_mul 4)
  rw [Real.sqrt_zero, mul_zero, add_zero] at hd
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd
  rw [Real.dist_eq, abs_le]
  refine ⟨?_,distance_variation (hu i) hz⟩
  have h := distance_variation hz (hu i)
  have heq (q : ℝ) (a b : Space n → ℝ) :
      mazurDistSq volume q a b = mazurDistSq volume q b a :=
    integral_congr_ae <| ae_of_all _ fun x => by dsimp only; rw [norm_sub_rev]
  rw [heq _ z.1, heq _ z.2] at h
  exact neg_le.mp (by simpa only [neg_sub] using h)

private lemma deficit_limit {e : Exponents n} {z : Pair n} {u : ℕ → Pair n}
    (hz : e.unitPair z) (hu : ∀ i, e.unitPair (u i))
    (hf : Tendsto (fun i => ∫ x, |(u i).1 x - z.1 x| ^ e.p) atTop (𝓝 0))
    (hg : Tendsto (fun i => ∫ x, |(u i).2 x - z.2 x| ^ e.r) atTop (𝓝 0)) :
    Tendsto (fun i => deficit e (u i)) atTop (𝓝 (deficit e z)) := by
  have ht : Tendsto (fun i => e.pairing (u i)) atTop (𝓝 (e.pairing z)) := by
    have ha := hf.rpow_const (p := 1 / e.p) (Or.inr (one_div_pos.mpr (p_pos e)).le)
    have hb := hg.rpow_const (p := 1 / e.r) (Or.inr (one_div_pos.mpr (r_pos e)).le)
    have hd := (ha.const_mul (sharpConst e)).add (hb.const_mul (sharpConst e))
    rw [Real.zero_rpow (one_div_pos.mpr (p_pos e)).ne',
      Real.zero_rpow (one_div_pos.mpr (r_pos e)).ne', mul_zero, add_zero] at hd
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd
    rw [Real.dist_eq]
    have h₁ := (hu i).1.sub hz.1
    have h₂ := (hu i).2.1.sub hz.2.1
    have hp := abs_pairing_le_sharpConst e h₁ (hu i).2.1
    have hq := abs_pairing_le_sharpConst e hz.1 h₂
    rw [(hu i).2.2.2, Real.one_rpow, mul_one] at hp
    rw [hz.2.2.1, Real.one_rpow, mul_one] at hq
    have he := pairing_add_left e h₁ hz.1 (hu i).2.1
    have he' := pairing_add_right e hz.1 h₂ hz.2.1
    simp only [Pi.sub_apply, sub_add_cancel] at he he'
    have eq : e.pairing (u i) - e.pairing z =
        e.pairing ((u i).1 - z.1, (u i).2) + e.pairing (z.1, (u i).2 - z.2) := by
      change e.pairing (u i) = _ at he
      change e.pairing (z.1, (u i).2) = _ at he'
      rw [he, he']; ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  exact tendsto_const_nhds.sub (ht.abs.div_const _)



variable {L L' : ℝ≥0} {R R' M M' : ℝ}

private theorem lip_limit {p : ℝ} (hp : 0 < p) {v : Space n → ℝ}
    {u : ℕ → Space n → ℝ} (hv : v ∈ lipClass L R M)
    (hu : ∀ i, u i ∈ lipClass L R M)
    (h : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    Tendsto (fun i => ∫ x, |u i x - v x| ^ p) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, |u i x| ^ p) atTop (𝓝 (∫ x, |v x| ^ p)) := by
  have step (w : Space n → ℝ) (hw : Continuous w) (hb : ∀ x, |w x| ≤ M)
      (hr : ∀ x, R < ‖x‖ → w x = 0) :
      Tendsto (fun i => ∫ x, |u i x - w x| ^ p) atTop (𝓝 (∫ x, |v x - w x| ^ p)) := by
    let b := (Metric.closedBall (0 : Space n) R).indicator (fun _ => (2 * M) ^ p)
    have hb' : Integrable b volume := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence b
      (fun i => ((continuous_abs.measurable.comp ((hu i).1.continuous.measurable.sub hw.measurable)).pow_const p).aestronglyMeasurable)
      hb' (fun i => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hx : x ∈ Metric.closedBall (0 : Space n) R
      · rw [show b x = _ from indicator_of_mem hx _]
        apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
        have h₁ := (hu i).2.1 x
        have h₂ := abs_le.mp (hb x)
        exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,h₂.2], by linarith [h₁.2,h₂.1]⟩
      · have hx' : R < ‖x‖ := by simpa using hx
        rw [(hu i).2.2 x hx', hr x hx', sub_self, abs_zero, Real.zero_rpow hp.ne']
        exact le_of_eq (indicator_of_notMem hx _).symm
    · exact ((h x).sub tendsto_const_nhds).abs.rpow_const (Or.inr hp.le)
  refine ⟨?_,?_⟩
  · simpa only [sub_self, abs_zero, Real.zero_rpow hp.ne', integral_zero] using
      step v hv.1.continuous (fun x => by
        rw [abs_of_nonneg (hv.2.1 x).1]; exact (hv.2.1 x).2) hv.2.2
  · simpa only [sub_zero] using step (fun _ => 0) continuous_const
      (fun _ => by rw [abs_zero]; exact (hv.2.1 0).1.trans (hv.2.1 0).2) (fun _ _ => rfl)

private lemma pol_far {u : Space n → ℝ} (h : u ∈ lipClass L R M)
    {a : Space n} (ha : 2 * R < ‖a‖) : polarize a u = u := by
  funext x
  by_cases hx : R < ‖x‖
  · rw [(polarize_mem_lipClass a h).2.2 x hx, h.2.2 x hx]
  have h' : R < ‖mirror a x‖ := by
    rw [norm_mirror, norm_sub_rev]
    linarith [norm_sub_norm_le a x]
  rw [polarize_of_le ((le_of_not_gt hx).trans h'.le), h.2.2 _ h', max_eq_left (h.2.1 x).1]

private lemma pol_cont {u : Space n → ℝ} (hu : Continuous u) {a : Space n} (ha : a ≠ 0)
    (x : Space n) (T : ℝ) :
    Continuous (fun t : Icc (1:ℝ) T => polarize (t.val • a) u x) := by
  have hn : ∀ t : Icc (1:ℝ) T, (t.val • a) ≠ 0 :=
    fun t => smul_ne_zero (zero_lt_one.trans_le t.property.1).ne' ha
  have hc : Continuous (fun t : Icc (1:ℝ) T => mirror (t.val • a) x) := by
    simp only [mirror_apply_eq]
    have hne : ∀ t : Icc (1:ℝ) T, ‖t.val • a‖ ^ 2 ≠ 0 :=
      fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn t))
    fun_prop (disch := solve_by_elim)
  exact Continuous.if_le (continuous_const.max (hu.comp hc)) (continuous_const.min (hu.comp hc))
    continuous_const hc.norm fun t he => by
      simp only [mirror_eq_self_of_norm_eq he.symm, max_self, min_self]

private lemma pol_cont_distance {e : Exponents n} {z : Pair n} (hz : e.unitPair z)
    (hf : z.1 ∈ lipClass L R M) (hg : z.2 ∈ lipClass L' R' M')
    {a : Space n} (ha : a ≠ 0) (T : ℝ) :
    ContinuousOn (fun t : ℝ => distanceSq e (pol (t • a) z)) (Icc 1 T) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro s t ht
  have H := pol_unit hz hf.1.continuous.measurable hg.1.continuous.measurable
  exact distance_limit (H (t.val • a)) (fun i => H ((s i).val • a))
    (lip_limit (p_pos e) (polarize_mem_lipClass _ hf)
      (fun i => polarize_mem_lipClass _ hf)
      (fun x => (pol_cont hf.1.continuous ha x T).continuousAt.tendsto.comp ht)).1
    (lip_limit (r_pos e) (polarize_mem_lipClass _ hg)
      (fun i => polarize_mem_lipClass _ hg)
      (fun x => (pol_cont hg.1.continuous ha x T).continuousAt.tendsto.comp ht)).1

private lemma pol_barrier {e : Exponents n} {r k : ℝ}
    (hloc : ∀ z, PositiveUnit e z → distanceSq e z ≤ r → k * distanceSq e z ≤ deficit e z)
    {z : Pair n} (hz : e.unitPair z) (hf : z.1 ∈ lipClass L R M)
    (hg : z.2 ∈ lipClass L' R' M') (hd : deficit e z < k * r) (hr : r ≤ distanceSq e z)
    (a : Space n) : r ≤ distanceSq e (pol a z) := by
  by_cases ha : a = 0
  · have he : pol a z = z := by
      ext x <;> simp [ha, pol, polarize, mirror_zero]
    rwa [he]
  let T := max 1 (2 * max R R' / ‖a‖ + 1)
  have hT : 1 ≤ T := le_max_left _ _
  have hfar : 2 * max R R' < ‖T • a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hT), ← div_lt_iff₀ (norm_pos_iff.mpr ha)]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hend : pol (T • a) z = z := by
    unfold pol
    rw [pol_far hf (lt_of_le_of_lt (by gcongr; exact le_max_left R R') hfar),
        pol_far hg (lt_of_le_of_lt (by gcongr; exact le_max_right R R') hfar)]
  by_contra! hbad
  obtain ⟨t,_,he⟩ := intermediate_value_Icc hT (pol_cont_distance hz hf hg ha T)
    (show r ∈ Icc (distanceSq e (pol ((1 : ℝ) • a) z)) (distanceSq e (pol (T • a) z)) by
      rw [one_smul,hend]; exact ⟨hbad.le,hr⟩)
  have hu : 0 ≤ z.1 := fun x => (hf.2.1 x).1
  have hv : 0 ≤ z.2 := fun x => (hg.2.1 x).1
  have h := pol_deficit hz hf.1.continuous.measurable hg.1.continuous.measurable hu hv (t • a)
  have hp : PositiveUnit e (pol (t • a) z) :=
    ⟨pol_unit hz hf.1.continuous.measurable hg.1.continuous.measurable _,
      ae_of_all _ fun x => ⟨Truncation.pol_nn hu _ x, Truncation.pol_nn hv _ x⟩⟩
  have h₀ := hloc _ hp he.le
  dsimp only at he
  rw [he] at h₀
  exact hd.not_ge (h₀.trans h)



/-- Uniform separation of small deficit from the complement of the local neighbourhood.
Only the compactness theorem on decreasing radial pairs is used here. -/
private theorem lip_threshold {e : Exponents n} {r k ε : ℝ}
    (hloc : ∀ z, PositiveUnit e z → distanceSq e z ≤ r → k * distanceSq e z ≤ deficit e z)
    (hrad : ∀ z, RadialUnit e z → deficit e z < ε → distanceSq e z < r)
    {z : Pair n} (hz : e.unitPair z) (hf : z.1 ∈ lipClass L R M) (hg : z.2 ∈ lipClass L' R' M')
    (hd : deficit e z < min ε (k * r)) : distanceSq e z < r := by
  by_contra! hr
  let K : Set (Pair n) := {p | p.1 ∈ lipClass L R M ∧ p.2 ∈ lipClass L' R' M' ∧
    e.unitPair p ∧ deficit e p ≤ deficit e z ∧ r ≤ distanceSq e p}
  have hsub : K ⊆ (lipClass L R M ×ˢ lipClass L' R' M') := fun _ h => ⟨h.1,h.2.1⟩
  have hc : IsCompact (closure K) :=
    ((isCompact_lipClass _ _ _).prod (isCompact_lipClass _ _ _)).closure_of_subset hsub
  have hs := closure_minimal hsub ((isClosed_lipClass _ _ _).prod (isClosed_lipClass _ _ _))
  have hn : (closure K).Nonempty := ⟨z,subset_closure (show z ∈ K from ⟨hf,hg,hz,le_rfl,hr⟩)⟩
  have hstable (p) (hp : p ∈ closure K) (a : Space n) :
      (polarize a p.1,polarize a p.2) ∈ closure K := by
    have hT : Continuous (pol a) := ((continuous_polarize a).comp continuous_fst).prodMk
      ((continuous_polarize a).comp continuous_snd)
    have hK : pol a '' K ⊆ K := by
      rintro _ ⟨w,⟨hx,hy,hw,hD,hR⟩,rfl⟩
      have mx := hx.1.continuous.measurable
      have my := hy.1.continuous.measurable
      exact ⟨polarize_mem_lipClass _ hx,polarize_mem_lipClass _ hy,
        pol_unit hw mx my a, (pol_deficit hw mx my (fun x => (hx.2.1 x).1)
          (fun y => (hy.2.1 y).1) a).trans hD,
        pol_barrier hloc hw hx hy (hD.trans_lt (lt_min_iff.mp hd).2) hR a⟩
    exact closure_mono hK (image_closure_subset_closure_image hT ⟨p,hp,rfl⟩)
  obtain ⟨p,hp,hx,hy⟩ := exists_radial_antitone_pair hc hn
    (fun _ h => (hs h).1) (fun _ h => (hs h).2) hstable
  obtain ⟨hf',hg'⟩ := hs hp
  have approx (i : ℕ) : ∃ w ∈ K,
      (∀ x, |w.1 x - p.1 x| ≤ 1 / (i + 1 : ℝ)) ∧
      (∀ x, |w.2 x - p.2 x| ≤ 1 / (i + 1 : ℝ)) := by
    have hεi : 0 < 1 / (i + 1 : ℝ) := by positivity
    obtain ⟨A,hA,ha⟩ := exists_nhds_forall_abs_sub_le hf' hεi
    obtain ⟨B,hB,hb⟩ := exists_nhds_forall_abs_sub_le hg' hεi
    obtain ⟨w,⟨hw₁,hw₂⟩,hw⟩ := mem_closure_iff_nhds.mp hp (A ×ˢ B) (prod_mem_nhds hA hB)
    exact ⟨w,hw,ha w.1 hw₁ hw.1,hb w.2 hw₂ hw.2.1⟩
  choose w hw h₁ h₂ using approx
  have hlim {u : ℕ → ℝ} {v : ℝ} (h : ∀ i, |u i - v| ≤ 1 / (i + 1 : ℝ)) :
      Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun i => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact h i)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hfL := lip_limit (p_pos e) hf' (fun i => (hw i).1) (fun x => hlim (fun i => h₁ i x))
  have hgL := lip_limit (r_pos e) hg' (fun i => (hw i).2.1) (fun x => hlim (fun i => h₂ i x))
  have hu : ∀ i, e.unitPair (w i) := fun i => (hw i).2.2.1
  have hpU : e.unitPair p :=
    ⟨hf'.1.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_mem_lipClass hf'),
      hg'.1.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_mem_lipClass hg'),
      tendsto_nhds_unique hfL.2 (tendsto_const_nhds.congr fun i => (hu i).2.2.1.symm),
      tendsto_nhds_unique hgL.2 (tendsto_const_nhds.congr fun i => (hu i).2.2.2.symm)⟩
  have hradp : RadialUnit e p :=
    ⟨hpU, ⟨fun x => (hf'.2.1 x).1,fun x y _ => hx x y⟩,
      ⟨fun x => (hg'.2.1 x).1,fun x y _ => hy x y⟩⟩
  have hD := le_of_tendsto (deficit_limit hpU hu hfL.1 hgL.1)
    (Eventually.of_forall fun i => (hw i).2.2.2.1)
  have hR := ge_of_tendsto (distance_limit hpU hu hfL.1 hgL.1)
    (Eventually.of_forall fun i => (hw i).2.2.2.2)
  exact (hrad p hradp (hD.trans_lt (lt_min_iff.mp hd).1)).not_ge hR



private lemma lip_approx {p : ℝ} (hp : 1 < p) {f : Space n → ℝ}
    (hf : UnitLp volume p f) (hn : ∀ᵐ x, 0 ≤ f x) :
    ∃ u : ℕ → Space n → ℝ, (∀ i, UnitLp volume p (u i)) ∧
      (∀ i, ∃ L R M, u i ∈ lipClass L R M) ∧
      Tendsto (fun i => ∫ x, |u i x - f x| ^ p) atTop (𝓝 0) := by
  have hp₀ := zero_lt_one.trans hp
  let q := ENNReal.ofReal p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hfn := ((memLp_unit_iff_eLpNorm hp₀).mp ⟨hf.1, by
    simpa only [moment,Real.norm_eq_abs] using hf.2⟩).2
  let F : Lp ℝ q (volume : Measure (Space n)) := hf.1.toLp f
  have hF : ‖F‖ = 1 := by unfold F; rw [Lp.norm_toLp,hfn,ENNReal.toReal_one]
  have aux (ε : ℝ) (hε : 0 < ε) (he : ε < 1) :
      ∃ u : Space n → ℝ, UnitLp volume p u ∧ (∃ L R M, u ∈ lipClass L R M) ∧
        (eLpNorm (u - f) q volume).toReal ≤ 2 * ε := by
    obtain ⟨g,hc,hs,hd⟩ := hf.1.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (ENNReal.one_le_ofReal.mpr hp.le) hε
    let v := fun x => ‖g x‖
    have hv : MemLp v q volume := (hs.continuous.memLp_of_hasCompactSupport hc).norm
    let V := hv.toLp v
    have hd' : ‖V - F‖ ≤ ε := by
      rw [show V - F = (hv.sub hf.1).toLp (v - f) from rfl, Lp.norm_toLp]
      refine (ENNReal.toReal_le_of_le_ofReal hε.le) ?_
      refine (eLpNorm_mono_ae ?_).trans hd
      filter_upwards [hn] with x hx
      dsimp only [Pi.sub_apply, v]
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_sub_comm (f x)] using
        (abs_abs_sub_abs_le (g x) (f x))
    have hVN : |‖V‖ - 1| ≤ ε := by rw [← hF]; exact (abs_norm_sub_norm_le V F).trans hd'
    have hvp : 0 < ‖V‖ := by linarith [(abs_le.mp hVN).1]
    let c := ‖V‖⁻¹
    have hcp : 0 < c := inv_pos.mpr hvp
    let u : Space n → ℝ := c • v
    have hu : MemLp u q volume := hv.const_smul c
    have hU : ‖c • V‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hcp.le]; exact inv_mul_cancel₀ hvp.ne'
    have hnu : eLpNorm u q volume = 1 := by
      apply (ENNReal.toReal_eq_toReal_iff' hu.eLpNorm_ne_top ENNReal.one_ne_top).mp
      rw [ENNReal.toReal_one, ← Lp.norm_toLp u hu]
      exact hU
    have hi := ((memLp_unit_iff_eLpNorm hp₀).mpr ⟨hu.1,hnu⟩).2
    refine ⟨u, ⟨hu,by simpa only [moment,Real.norm_eq_abs] using hi⟩, ?_, ?_⟩
    · obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
      obtain ⟨D,hD⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hs.continuous
      refine ⟨‖c‖₊ * K, D, c * B, ?_, fun x => ⟨mul_nonneg hcp.le (norm_nonneg _),
          mul_le_mul_of_nonneg_left (hB x) hcp.le⟩, fun x hx => ?_⟩
      · refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
        change dist (c • ‖g x‖) (c • ‖g y‖) ≤ _
        rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm, NNReal.coe_mul,
          coe_nnnorm, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((dist_norm_norm_le _ _).trans (hK.dist_le_mul x y))
          (norm_nonneg _)
      · have hzero : g x = 0 := by
          by_contra h
          exact hx.not_ge (by simpa using hD (subset_tsupport g (show x ∈ Function.support g from h)))
        simp [u,v,hzero]
    · rw [← Lp.norm_toLp _ (hu.sub hf.1)]
      change ‖c • V - F‖ ≤ _
      have heq : ‖c • V - V‖ = |‖V‖ - 1| := by
        rw [show c • V - V = (c-1) • V by rw [sub_smul,one_smul], norm_smul, Real.norm_eq_abs, show |c - 1| * ‖V‖ = |c - 1| * |‖V‖| by rw [abs_of_pos hvp],
          ← abs_mul, sub_mul, one_mul, show c * ‖V‖ = 1 from inv_mul_cancel₀ hvp.ne', abs_sub_comm]
      calc
        ‖c • V - F‖ ≤ ‖c • V - V‖ + ‖V - F‖ := norm_sub_le_norm_sub_add_norm_sub _ V _
        _ ≤ 2 * ε := by rw [heq]; linarith
  let δ : ℕ → ℝ := fun i => (1 / (i + 1 : ℝ)) / 2
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)
  choose u hu hLip hbd using fun i => aux (δ i) (by unfold δ; positivity)
    (by unfold δ; rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg (α := ℝ) i)])
  refine ⟨u, hu, hLip, ?_⟩
  have ht : Tendsto (fun i => (eLpNorm (u i - f) q volume).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbd (by simpa using hδ.const_mul 2)
  have h := ht.rpow_const (p := p) (Or.inr hp₀.le)
  rw [Real.zero_rpow hp₀.ne'] at h
  refine h.congr fun i => ?_
  rw [eLpNorm_toReal_eq hp₀ ((hu i).1.sub hf.1), one_div,
    Real.rpow_inv_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hp₀.ne']
  rfl

/-- Local lower stability on the full positive cone implies global stability,
for both the Mazur and the optimal-power costs. -/
theorem global_of_local {e : Exponents n} (h : LocalLower e {z | PositiveUnit e z}) :
    GlobalEstimate e {z | PositiveUnit e z} := by
  obtain ⟨r,hr,k,hk,hloc⟩ := h
  obtain ⟨ε,hε,hrad⟩ := radial_threshold e hr
  let c := min k (min ε (k*r) / 8)
  have hc : 0 < c := lt_min hk (div_pos (lt_min hε (mul_pos hk hr)) (by norm_num))
  have hcomp : 0 < max (comparison 2 e.p) (comparison 2 e.r) :=
    lt_of_lt_of_le (comparison_pos two_pos (p_pos e)) (le_max_left _ _)
  refine ⟨c,hc,div_pos hc hcomp,fun z hz => ?_⟩
  have hD : c * distanceSq e z ≤ deficit e z := by
    obtain ⟨f,hf,lf,tf⟩ := lip_approx (p_gt_one e) (unit_slots hz.1).1 (hz.2.mono fun _ h => h.1)
    obtain ⟨g,hg,lg,tg⟩ := lip_approx (r_gt_one e) (unit_slots hz.1).2 (hz.2.mono fun _ h => h.2)
    let w : ℕ → Pair n := fun i => (f i,g i)
    have hw : ∀ i, e.unitPair (w i) := fun i =>
      ⟨(hf i).1, (hg i).1, by simpa only [moment,Real.norm_eq_abs] using (hf i).2,
        by simpa only [moment,Real.norm_eq_abs] using (hg i).2⟩
    refine le_of_tendsto_of_tendsto ((distance_limit hz.1 hw tf tg).const_mul c)
      (deficit_limit hz.1 hw tf tg) (Eventually.of_forall fun i => ?_)
    obtain ⟨_,_,_,hu⟩ := lf i
    obtain ⟨_,_,_,hv⟩ := lg i
    have hp : PositiveUnit e (w i) :=
      ⟨hw i,ae_of_all _ fun x => ⟨(hu.2.1 x).1,(hv.2.1 x).1⟩⟩
    obtain ⟨h₁,h₂⟩ := (physical_bounds (hw i)).2.1
    rcases lt_or_ge (deficit e (w i)) (min ε (k*r)) with hd|hd
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h₁).trans
        (hloc _ hp (lip_threshold hloc hrad (hw i) hu hv hd).le)
    · exact (mul_le_mul_of_nonneg_left h₂ hc.le).trans
        (le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp (min_le_right _ _)) hd)
  exact ⟨hD, physical_upper hz, (Global.sharp_hls_stability (p_gt_one e) (r_gt_one e)
    (unit_slots hz.1).1 (unit_slots hz.1).2 (optimizer_slots e) hc hD
    (mazur_glb e z) (power_glb e z)).2⟩

end Polarization

/-! ## Equality in the relaxed second variation -/
namespace Physical

variable {n : ℕ} {e : Exponents n}

def cost (e : Exponents n) (z F : Pair n) :=
  mazurCost volume e.p e.r z.1 z.2 F

structure Regular (D : DisplacementLaw e (Space n)) : Prop where
  base : D.ρ = id
  acU : (volume : Measure (Space n)) ≪ D.μ
  acV : (volume : Measure (Space n)) ≪ D.ν
  variance : ∀ W : Lp ℝ 2 D.μ, (∫ x, W x ∂D.μ) = 0 →
    e.P * e.Q * ‖(D.C†) W‖ ^ 2 ≤ ‖W‖ ^ 2
  centered : ∀ W : Lp ℝ 2 D.μ, (∫ x, W x ∂D.μ) = 0 →
    (∫ x, D.C ((D.C†) W) x ∂D.μ) = 0

theorem saturated {D : DisplacementLaw e (Space n)} (R : Regular D)
    {W : Lp ℝ 2 D.μ} (hc : (∫ x, W x ∂D.μ) = 0)
    (hs : e.P * e.Q * ‖(D.C†) W‖ ^ 2 = ‖W‖ ^ 2) :
    W = (e.P * e.Q) • D.C ((D.C†) W) := by
  let s := e.P * e.Q
  have hpos : 0 < s := zero_lt_one.trans e.product
  let V := (D.C†) W
  let U := D.C V
  have hv : s * ‖(D.C†) U‖ ^ 2 ≤ ‖U‖ ^ 2 := R.variance U (R.centered W hc)
  have hu : ‖U‖ ^ 2 = ⟪(D.C†) U, V⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hsq : s * ‖U‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg U) with heq | hlt
    · rw [← heq, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    have hle := hu.trans_le (real_inner_le_norm _ _)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hlt)
    calc
      _ = s * (‖U‖ ^ 2) ^ 2 := by ring
      _ ≤ s * (‖(D.C†) U‖ * ‖V‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hle _) hpos.le
      _ = s * ‖(D.C†) U‖ ^ 2 * ‖V‖ ^ 2 := by ring
      _ ≤ _ := by rw [mul_comm (‖V‖ ^ 2)]; exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  have hip : ⟪W, U⟫ = ‖V‖ ^ 2 := by
    change ⟪W, D.C V⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  change s * ‖V‖ ^ 2 = _ at hs
  change W = s • U
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hzero : ‖W - s • U‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hip, norm_smul, Real.norm_of_nonneg hpos.le]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hsq hpos.le]
  exact le_antisymm (by nlinarith only [hzero]) (norm_nonneg _)

theorem equality_case {D : DisplacementLaw e (Space n)} (R : Regular D)
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν} (hc : (∫ x, W x ∂D.μ) = 0)
    {a b : ℝ} (ha : ‖W‖ ^ 2 ≤ a) (hb : ‖Z‖ ^ 2 ≤ b)
    (h : kappaSigned e.p * (a - ‖W‖ ^ 2) + dq e.p * ‖W‖ ^ 2 +
        (kappaSigned e.r * (b - ‖Z‖ ^ 2) + dq e.r * ‖Z‖ ^ 2) -
        4 / (e.p * e.r) * ⟪W, D.C Z⟫ ≤ 0) :
    ‖W‖ ^ 2 = a ∧ ‖Z‖ ^ 2 = b ∧ W = (e.P * e.Q) • D.C ((D.C†) W) ∧
      Z = (e.r * e.Q / e.p) • (D.C†) W := by
  have hp := p_gt_one e
  have hr := r_gt_one e
  have hp0 := p_pos e
  have hr0 := r_pos e
  have hdp : 0 < dq e.p := by unfold dq; have := sub_pos.mpr hp; positivity
  have hdr : 0 < dq e.r := by unfold dq; have := sub_pos.mpr hr; positivity
  have hv := R.variance W hc
  have h₁ := mul_nonneg (kappaSigned_pos hp).le (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (kappaSigned_pos hr).le (sub_nonneg.mpr hb)
  have h₃ := mul_nonneg hdp.le (sub_nonneg.mpr hv)
  have h₄ := mul_nonneg hdr.le (sq_nonneg ‖Z - (e.r * e.Q / e.p) • (D.C†) W‖)
  have hid : dq e.p * ‖W‖ ^ 2 + dq e.r * ‖Z‖ ^ 2 -
      4 / (e.p * e.r) * ⟪W, D.C Z⟫ =
      dq e.p * (‖W‖ ^ 2 - e.P * e.Q * ‖(D.C†) W‖ ^ 2) +
      dq e.r * ‖Z - (e.r * e.Q / e.p) • (D.C†) W‖ ^ 2 := by
    have hQ : 0 < e.Q := (Riesz.steinWeiss e.admissible).Q_pos
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ e.r * e.Q / e.p),
      real_inner_smul_right, real_inner_comm _ Z, ContinuousLinearMap.adjoint_inner_left]
    unfold dq Exponents.P Exponents.Q
    field_simp [hp0.ne', hr0.ne', (sub_pos.mpr hp).ne', (sub_pos.mpr hr).ne']
    ring
  refine ⟨?_, ?_, saturated R hc ?_, ?_⟩
  · apply le_antisymm ha; by_contra! h'
    linarith only [h, hid, h₂, h₃, h₄, mul_pos (kappaSigned_pos hp) (sub_pos.mpr h')]
  · apply le_antisymm hb; by_contra! h'
    linarith only [h, hid, h₁, h₃, h₄, mul_pos (kappaSigned_pos hr) (sub_pos.mpr h')]
  · apply le_antisymm hv; by_contra! h'
    linarith only [h, hid, h₁, h₂, h₄, mul_pos hdp (sub_pos.mpr h')]
  · by_contra hn
    linarith only [h, hid, h₁, h₂, h₃, mul_pos hdr (sq_pos_of_pos (norm_sub_pos_iff.mpr hn))]

theorem strong_of_mass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : ℕ → H} {W : H} (h : Tendsto (fun i => ⟪x i, W⟫) atTop (𝓝 ⟪W, W⟫))
    (h₂ : Tendsto (fun i => ‖x i‖ ^ 2) atTop (𝓝 (‖W‖ ^ 2))) :
    Tendsto x atTop (𝓝 W) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun i => ‖x i - W‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_sq_real]
    rw [real_inner_self_eq_norm_sq] at h
    rw [← show ‖W‖ ^ 2 - 2 * ‖W‖ ^ 2 + ‖W‖ ^ 2 = 0 by ring]
    exact
      (h₂.sub (h.const_mul 2)).add_const (‖W‖ ^ 2)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Physical

/-! ## The physical coupling and its second variation

The density and compactness arguments in this section are adapted from the
full-space analysis in LocalBianchiEgnell and MainUpgrades. We retain the
two marginal identities and the joint pairing identity for unbounded scores.
-/
namespace Physical
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace
open HlsLean.Bare HlsLean.Global HlsLean.ComplexExt HlsLean.UnweightedCentering
open HlsLean.Stability HlsLean.Foundations.StabilityFull
open Papers.arxiv_2607_05922

/-! ## Full-space second variation

The truncation argument in `MorseCompactness` is formulated on the radial line.
Here it is needed on the physical probability spaces.
-/

section FullSpace

open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X]

private abbrev Ltwo (μ : Measure X) := Lp ℝ 2 μ
private def meanZero {μ : Measure X} (h : Ltwo μ) : Prop := (∫ x, h x ∂μ) = 0

private lemma inner_const_one {μ : Measure X} [IsProbabilityMeasure μ] (f : Ltwo μ) :
    ⟪f, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun x _ => by
    simp [RCLike.inner_apply])

private lemma ltwo_norm_sq {μ : Measure X} (f : Ltwo μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

private theorem exists_bounded_centered_approx {μ : Measure X} [IsProbabilityMeasure μ]
    (f : Ltwo μ) (hf : meanZero f) :
    ∃ (seq : ℕ → Ltwo μ) (B : ℕ → ℝ),
      (∀ n, 0 ≤ B n ∧ meanZero (seq n) ∧ ∀ᵐ x ∂μ, |seq n x| ≤ B n) ∧
      Tendsto seq atTop (𝓝 f) := by
  let t : ℕ → X → ℝ := fun n x => max (-(n : ℝ)) (min (f x) (n : ℝ))
  let m : ℕ → ℝ := fun n => ∫ x, t n x ∂μ
  let g : ℕ → X → ℝ := fun n x => t n x - m n
  have htm : ∀ n, AEStronglyMeasurable (t n) μ := fun n =>
    aestronglyMeasurable_const.sup ((Lp.memLp f).aestronglyMeasurable.inf aestronglyMeasurable_const)
  have htb : ∀ n x, |t n x| ≤ (n : ℝ) := fun n x => by
    dsimp only [t]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩
  have htle : ∀ n x, |t n x| ≤ |f x| := fun n x => by
    dsimp only [t]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        rcases le_total (-(n : ℝ)) (f x) with h1 | h1
        · exact Or.inr (le_min (neg_abs_le _) (by linarith [abs_nonneg (f x)]))
        · exact Or.inl (by linarith [neg_abs_le (f x)]))
    · exact max_le (by linarith [abs_nonneg (f x)]) ((min_le_left _ _).trans (le_abs_self _))
  have hmem_t : ∀ n, MemLp (t n) 2 μ := fun n =>
    MemLp.of_bound (htm n) (n : ℝ) (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htb n x)
  have hmem_g : ∀ n, MemLp (g n) 2 μ := fun n => (hmem_t n).sub (memLp_const (m n))
  let seq : ℕ → Ltwo μ := fun n => (hmem_g n).toLp (g n)
  let B : ℕ → ℝ := fun n => (n : ℝ) + |m n|
  refine ⟨seq, B, ?_, ?_⟩
  · intro n
    refine ⟨by positivity, ?_, ?_⟩
    · unfold meanZero
      rw [integral_congr_ae (hmem_g n).coeFn_toLp]
      dsimp only [g, m]
      rw [integral_sub ((hmem_t n).integrable (by norm_num)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    · filter_upwards [(hmem_g n).coeFn_toLp] with x hx
      rw [hx]
      dsimp only [g, B]
      exact (abs_sub _ _).trans (add_le_add (htb n x) le_rfl)
  · have hpt : ∀ x, Tendsto (fun n : ℕ => t n x) atTop (𝓝 (f x)) := by
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt |f x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hfx : |f x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
      dsimp only [t]
      rw [min_eq_left (le_trans (le_abs_self _) hfx), max_eq_right (by linarith [(abs_le.mp hfx).1])]
    have hm_lim : Tendsto m atTop (𝓝 0) := by
      rw [← hf]
      refine tendsto_integral_of_dominated_convergence (fun x => |f x|) htm
        ((Lp.memLp f).integrable (by norm_num)).norm ?_ (ae_of_all _ hpt)
      intro n
      exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using htle n x
    have hsq_lim : Tendsto (fun n : ℕ => ∫ x, (g n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hm_le : ∀ n, |m n| ≤ ∫ x, |f x| ∂μ := fun n => by
        dsimp only [m]
        calc
          |∫ x, t n x ∂μ| ≤ ∫ x, |t n x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (t n)
          _ ≤ ∫ x, |f x| ∂μ :=
            integral_mono_ae ((hmem_t n).integrable (by norm_num)).abs
              ((Lp.memLp f).integrable (by norm_num)).abs (ae_of_all _ (htle n))
      let Mf := ∫ x, |f x| ∂μ
      have hdom_int : Integrable (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2) μ :=
        ((Lp.memLp f).integrable_sq.const_mul 8).add (integrable_const _)
      have hlim0 : (∫ x : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
      rw [← hlim0]
      refine tendsto_integral_of_dominated_convergence (fun x => 8 * f x ^ 2 + 2 * Mf ^ 2)
        (fun n => ((hmem_g n).sub (Lp.memLp f)).aestronglyMeasurable.pow 2) hdom_int ?_ ?_
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [g]
        have h1 : (t n x - m n - f x) ^ 2 ≤ 2 * (t n x - f x) ^ 2 + 2 * (m n) ^ 2 := by
          nlinarith [sq_nonneg ((t n x - f x) + m n)]
        have h2 : (t n x - f x) ^ 2 ≤ 4 * f x ^ 2 := by
          have h3 : |t n x - f x| ≤ 2 * |f x| := by
            calc
              |t n x - f x| ≤ |t n x| + |f x| := abs_sub _ _
              _ ≤ |f x| + |f x| := add_le_add (htle n x) le_rfl
              _ = 2 * |f x| := by ring
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs, mul_pow, sq_abs] at h4
          linarith
        have h3 : (m n) ^ 2 ≤ Mf ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm_le n) 2
        linarith
      · refine ae_of_all _ fun x => ?_
        have hsub : Tendsto (fun n : ℕ => g n x - f x) atTop (𝓝 (f x - 0 - f x)) :=
          ((hpt x).sub hm_lim).sub tendsto_const_nhds
        simpa using hsub.pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n, ‖seq n - f‖ ^ 2 = ∫ x, (g n x - f x) ^ 2 ∂μ := fun n => by
      rw [ltwo_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (seq n) f, (hmem_g n).coeFn_toLp] with x hsub hgn
      rw [hsub, Pi.sub_apply, hgn]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

/-- Density extension of the second-variation quadratic bound to all centered `L²` vectors,
yielding `P * Q * ‖(C†) h‖^2 ≤ ‖h‖^2` for every centered `h : L2 μ`. -/
private theorem second_variation_centered_bound {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : Ltwo ν →L[ℝ] Ltwo μ}
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hrow : C (Lp.const 2 ν (1 : ℝ)) = Lp.const 2 μ (1 : ℝ))
    (hquad : ∀ (h : Ltwo μ) (k : Ltwo ν) (B : ℝ), 0 ≤ B →
      meanZero h → meanZero k →
      (∀ᵐ x ∂μ, |h x| ≤ B) → (∀ᵐ y ∂ν, |k y| ≤ B) →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2) :
    let P := 1 / (p - 1)
    let Q := 1 / (r - 1)
    ∀ h : Ltwo μ, meanZero h → P * Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  intro P Q
  have hP : 0 < P := div_pos zero_lt_one (sub_pos.mpr hp)
  have hQ : 0 < Q := div_pos zero_lt_one (sub_pos.mpr hr)
  -- First extend the bilinear inequality to all centered `(h, k)` by density
  have hfull : ∀ (h : Ltwo μ) (k : Ltwo ν),
      meanZero h → meanZero k →
      ⟪h, C k⟫ ≤ ((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2 := by
    intro h k hh hk
    obtain ⟨sh, Bh, hsh, hth⟩ := exists_bounded_centered_approx h hh
    obtain ⟨sk, Bk, hsk, htk⟩ := exists_bounded_centered_approx k hk
    have hlhs : Tendsto (fun n => ⟪sh n, C (sk n)⟫) atTop (𝓝 ⟪h, C k⟫) :=
      hth.inner (C.continuous.tendsto k |>.comp htk)
    have hrhs : Tendsto (fun n => ((p - 1) / 2) * ‖sh n‖ ^ 2 + ((r - 1) / 2) * ‖sk n‖ ^ 2)
        atTop (𝓝 (((p - 1) / 2) * ‖h‖ ^ 2 + ((r - 1) / 2) * ‖k‖ ^ 2)) :=
      (((hth.norm.pow 2).const_mul _).add ((htk.norm.pow 2).const_mul _))
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
    let B := max (Bh n) (Bk n)
    exact hquad (sh n) (sk n) B (le_trans (hsh n).1 (le_max_left _ _))
      (hsh n).2.1 (hsk n).2.1
      ((hsh n).2.2.mono fun _ hx => hx.trans (le_max_left _ _))
      ((hsk n).2.2.mono fun _ hy => hy.trans (le_max_right _ _))
  -- Now plug in `k = Q • (C†) h`
  intro h hh
  have hCh_cen : meanZero ((C†) h) := by
    unfold meanZero
    rw [← inner_const_one, ContinuousLinearMap.adjoint_inner_left, hrow, inner_const_one]
    exact hh
  have hk_cen : meanZero (Q • (C†) h) := by
    unfold meanZero
    rw [← inner_const_one, real_inner_smul_left, inner_const_one, hCh_cen, mul_zero]
  have hineq := hfull h (Q • (C†) h) hh hk_cen
  rw [map_smul, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hQ.le, mul_pow] at hineq
  have hp1 : p - 1 = P⁻¹ := by dsimp only [P]; simp
  have hr1 : r - 1 = Q⁻¹ := by dsimp only [Q]; simp
  rw [hp1, hr1] at hineq
  have hQeq : Q⁻¹ / 2 * (Q ^ 2 * ‖(C†) h‖ ^ 2) = (Q / 2) * ‖(C†) h‖ ^ 2 := by
    field_simp [hQ.ne']
  rw [hQeq] at hineq
  have hstep : (Q / 2) * ‖(C†) h‖ ^ 2 ≤ (P⁻¹ / 2) * ‖h‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * P by positivity)
  have hL : 2 * P * (Q / 2 * ‖(C†) h‖ ^ 2) = P * Q * ‖(C†) h‖ ^ 2 := by ring
  have hR : 2 * P * (P⁻¹ / 2 * ‖h‖ ^ 2) = ‖h‖ ^ 2 := by field_simp [hP.ne']
  linarith


end FullSpace

/-! ## Compactness on the physical space

Use the cut estimate from `MovingPlanes` before radial restriction, with
the probability normalization used for `CenteredSolution.fullOp`.
-/

section FullCompact

open CenteredSolution

variable {n : ℕ} {E : Exponents n} (S : CenteredSolution E)

/-- `LinearIsometry` version of `Lp.compMeasurePreserving` on `L²`. -/
private def lpCompLI {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (f : α → β) (hf : MeasurePreserving f μ ν) :
    Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := Lp.compMeasurePreserving f hf
  map_add' g₁ g₂ := map_add (Lp.compMeasurePreserving f hf) g₁ g₂
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (Lp.compMeasurePreserving f hf g),
      Lp.coeFn_compMeasurePreserving g hf] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving f hf (c • g)) x = (c • Lp.compMeasurePreserving f hf g) x
    have hx1' : (Lp.compMeasurePreserving f hf (c • g)) x = (c • g) (f x) := hx1
    have hx2' : (c • g) (f x) = c * g (f x) := hx2
    have hx3' : (c • Lp.compMeasurePreserving f hf g) x = c * (Lp.compMeasurePreserving f hf g) x := hx3
    have hx4' : (Lp.compMeasurePreserving f hf g) x = g (f x) := hx4
    rw [hx1', hx2', hx3', hx4']
  norm_map' g := by
    change ‖Lp.compMeasurePreserving f hf g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving g hf),
      eLpNorm_comp_measurePreserving (Lp.memLp g).1 hf]

private lemma fullCompactRight (hr : E.r ≤ 2) : IsCompactOperator S.fullOp := by
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have := S.finite_engU
  have := S.finite_engV
  obtain ⟨hq2, M, hM_ne, hgain⟩ := MovingPlanes.gain_for_cuts E hr S.regU S.regV S.rowU S.memU S.memV
  let q : ℝ := (E.P + 1) * (2 / E.r)
  have hq0 : 0 < q := by linarith
  -- Construct the rescaled full-space operator on `(S.engU, S.engV)` representing `cutKernel univ univ`
  have hKcut_eq : ∀ x y : Space n,
      MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y = S.mass⁻¹ * S.fullKernel x y := by
    intro x y
    unfold MovingPlanes.cutKernel fullKernel
    simp only [univ_prod_univ, indicator_univ, Function.uncurry_apply_pair]
    field_simp [S.mass_pos.ne']
  have hT_meas : AEStronglyMeasurable
      (Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ))
      (S.engU.prod S.engV) := by
    have h1 : Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) =
        fun p => S.mass⁻¹ * Function.uncurry S.fullKernel p := by
      funext p; exact hKcut_eq p.1 p.2
    rw [h1]
    exact (S.fullKernel_meas.const_mul _).aestronglyMeasurable
  have hengU_eq : S.engU = ENNReal.ofReal S.mass • S.probU := by
    rw [probU, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hengV_eq : S.engV = ENNReal.ofReal S.mass • S.probV := by
    rw [probV, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hm_ne0 : ENNReal.ofReal S.mass ≠ 0 := (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
  have hacU_le : S.engU ≪ S.probU := by rw [hengU_eq]; exact Measure.smul_absolutelyContinuous
  have hacU_ge : S.probU ≪ S.engU := by rw [hengU_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hacV_le : S.engV ≪ S.probV := by rw [hengV_eq]; exact Measure.smul_absolutelyContinuous
  have hacV_ge : S.probV ≪ S.engV := by rw [hengV_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hrow_eng : ∀ᵐ x ∂S.engU,
      ∫⁻ y, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engV ≤ 1 := by
    refine hacU_le.ae_le (S.fullKernel_row_enorm.mono fun x hx => ?_)
    rw [hengV_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hx
  have hcol_eng : ∀ᵐ y ∂S.engV,
      ∫⁻ x, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engU ≤ 1 := by
    refine hacV_le.ae_le (S.fullKernel_col_enorm.mono fun y hy => ?_)
    rw [hengU_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hy
  let Teng : Lp ℝ 2 S.engV →L[ℝ] Lp ℝ 2 S.engU :=
    Compactness.schurOp hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  have hTeng_repr : Compactness.RepresentsGen Teng
      (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) :=
    Compactness.schurOp_representsGen hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  let M' : ℝ≥0∞ :=
    (ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ) - 1 / q) * M
  have hM'_ne : M' ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ hM_ne
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq2.le)) ENNReal.ofReal_ne_top
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  have hnn : ∀ᵐ z ∂S.probU.prod S.probV, 0 ≤ Function.uncurry S.fullKernel z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.probU.ae_ne 0),
      Measure.quasiMeasurePreserving_snd.ae (S.probV.ae_ne 0)] with z hx hy
    exact S.fullKernel_nonneg_of_ne hx hy
  have hi : Integrable (Function.uncurry S.fullKernel) (S.probU.prod S.probV) := by
    refine ⟨S.fullKernel_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm,
      lintegral_prod _ S.fullKernel_meas.enorm.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono_ae S.fullKernel_row_enorm) (by simp)
  refine Compactness.isCompactOperator_of_hypercontractive S.fullKernel_meas hnn hi
    S.fullKernel_col_enorm S.fullOp_represents hq2 hM'_ne (fun f => ?_)
  have hpullV_mem : MemLp (f : Space n → ℝ) 2 S.engV := by
    rw [hengV_eq]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  let g_eng : Lp ℝ 2 S.engV := hpullV_mem.toLp f
  let g_fn : Space n → ℝ := g_eng
  let t_fn : Space n → ℝ := Teng g_eng
  have hg_ae : g_fn =ᵐ[S.probV] (f : Space n → ℝ) :=
    hacV_ge.ae_eq hpullV_mem.coeFn_toLp
  have hTeng_eq_full : t_fn =ᵐ[S.probU] (S.fullOp f : Space n → ℝ) := by
    have h1 := hacU_ge.ae_le (hTeng_repr g_eng)
    filter_upwards [h1, S.fullOp_represents f] with x hx1 hx2
    have hx1' : t_fn x = ∫ y, MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y * g_fn y ∂S.engV := hx1.2
    rw [hx1', hx2.2, hengV_eq, integral_smul_measure, ENNReal.toReal_ofReal S.mass_pos.le,
      ← integral_smul]
    refine integral_congr_ae (hg_ae.mono fun y hy => ?_)
    dsimp only
    rw [hy, hKcut_eq, smul_eq_mul]
    field_simp [S.mass_pos.ne']
  have hgain_g : eLpNorm t_fn (ENNReal.ofReal q) S.engU ≤ M * eLpNorm g_fn 2 S.engV :=
    hgain univ univ MeasurableSet.univ MeasurableSet.univ Teng hTeng_repr g_eng
  rw [hengU_eq, hengV_eq,
    eLpNorm_smul_measure_of_ne_zero hm_ne0,
    eLpNorm_smul_measure_of_ne_zero hm_ne0] at hgain_g
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofNat] at hgain_g
  rw [← eLpNorm_congr_ae hTeng_eq_full, ← eLpNorm_congr_ae hg_ae]
  calc eLpNorm t_fn (ENNReal.ofReal q) S.probU
      = (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          ((ENNReal.ofReal S.mass) ^ (1 / q) * eLpNorm t_fn (ENNReal.ofReal q) S.probU) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top,
          neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          (M * ((ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ)) * eLpNorm g_fn 2 S.probV)) :=
        mul_le_mul_right hgain_g _
    _ = M' * eLpNorm g_fn 2 S.probV := by
        dsimp only [M']
        rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top]
        ring

private lemma fullCompact : IsCompactOperator S.fullOp := by
  rcases min_lt_iff.mp S.ids.below_two with hp | hr
  · have hswap_cpt : IsCompactOperator S.swap.fullOp := fullCompactRight S.swap hp.le
    have hmpU' : MeasurePreserving (id : Space n → Space n) S.swap.probV S.probU :=
      ⟨measurable_id, by simp [S.swap_probV]⟩
    have hmpV' : MeasurePreserving (id : Space n → Space n) S.probV S.swap.probU :=
      ⟨measurable_id, by simp [S.swap_probU]⟩
    let iU' : Ltwo S.probU →L[ℝ] Ltwo S.swap.probV :=
      (lpCompLI id hmpU').toContinuousLinearMap
    let iV' : Ltwo S.swap.probU →L[ℝ] Ltwo S.probV :=
      (lpCompLI id hmpV').toContinuousLinearMap
    have hadj_eq : (S.fullOp†) = iV'.comp (S.swap.fullOp.comp iU') := by
      ext f : 1
      apply Lp.ext
      have h1 := S.fullOp_adj_represents f
      have h2 := Lp.coeFn_compMeasurePreserving (S.swap.fullOp (iU' f)) hmpV'
      have h3 := hmpV'.quasiMeasurePreserving.ae_eq_comp
        ((S.swap.fullOp_represents (iU' f)).mono fun s hs => hs.2)
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      change ((S.fullOp†) f) s = (iV' (S.swap.fullOp (iU' f))) s
      have hs2' : (iV' (S.swap.fullOp (iU' f))) s = (S.swap.fullOp (iU' f)) s := hs2
      have hs3' : (S.swap.fullOp (iU' f)) s =
          ∫ r, S.swap.fullKernel s r * (iU' f) r ∂S.swap.probV := hs3
      rw [hs1.2, hs2', hs3']
      let f_fn : Space n → ℝ := (iU' f : Space n → ℝ)
      change (∫ y, Function.swap S.fullKernel s y * f y ∂S.probU) =
        ∫ r, S.swap.fullKernel s r * f_fn r ∂S.swap.probV
      rw [S.swap_probV]
      refine integral_congr_ae ?_
      have h4 : f_fn =ᵐ[S.probU] (f : Space n → ℝ) := by
        have h : f_fn =ᵐ[S.swap.probV] (f : Space n → ℝ) := Lp.coeFn_compMeasurePreserving f hmpU'
        rwa [S.swap_probV] at h
      filter_upwards [h4] with r hr
      dsimp only [Function.swap]
      rw [S.fullKernel_swap, hr]
    have hcpt_adj : IsCompactOperator (S.fullOp†) := by
      rw [hadj_eq]
      exact (hswap_cpt.comp_clm iU').clm_comp iV'
    have := Scout3HS.isCompactOperator_adjoint (S.fullOp†) hcpt_adj
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  · exact fullCompactRight S hr.le


end FullCompact

/-! ## Passing between Lebesgue and energy measures

These local change-of-measure lemmas follow the corresponding private
calculations of `MainUpgrades`. They also apply to nonradial scores.
-/

/-- Lebesgue measure is absolutely continuous with respect to `S.probU`. -/
private lemma volume_ac_probU {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    (volume : Measure (Space n)) ≪ S.probU := by
  have := S.neZero
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  have hd_meas : Measurable (fun x : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (e.toGlobal.P + 1)) :=
    measurable_const.mul (S.regU.meas.enorm.pow_const _)
  rw [S.probU_eq_withDensity, withDensity_apply _ htm, lintegral_eq_zero_iff hd_meas] at ht0
  have hpos : ∀ᵐ x ∂volume, (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (e.toGlobal.P + 1) ≠ 0 := by
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hUx : 0 < S.U x := S.regU.pos x hx
    rw [Real.enorm_eq_ofReal hUx.le]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hUx) ENNReal.ofReal_ne_top).ne'
  have hfalse : ∀ᵐ x ∂volume.restrict t, False := by
    filter_upwards [ht0, ae_restrict_of_ae hpos] with x hx0 hxne
    exact hxne hx0
  have hcompl : ∀ᵐ x ∂volume, x ∉ t := by
    filter_upwards [(ae_restrict_iff' htm).mp hfalse] with x hx hxt
    exact hx hxt
  exact measure_mono_null (fun x hx => hx) (by simpa [ae_iff] using hcompl)
/-- Helper: `S.mass` equals the bare energy integral `∫ x, S.U x ^ (e.P + 1)`. -/
private lemma mass_eq_integral {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    S.mass = ∫ x : EuclideanSpace ℝ (Fin n), S.U x ^ (e.P + 1) :=
  S.engU_real_univ

/-- Lebesgue measure is absolutely continuous with respect to `S.probV`. -/
private lemma volume_ac_probV {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    (volume : Measure (Space n)) ≪ S.probV := by
  have := S.neZero
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  have hd_meas : Measurable (fun y : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (e.toGlobal.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  rw [S.probV_eq_withDensity, withDensity_apply _ htm, lintegral_eq_zero_iff hd_meas] at ht0
  have hpos : ∀ᵐ y ∂volume, (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (e.toGlobal.Q + 1) ≠ 0 := by
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hVy : 0 < S.V y := S.regV.pos y hy
    rw [Real.enorm_eq_ofReal hVy.le]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hVy) ENNReal.ofReal_ne_top).ne'
  have hfalse : ∀ᵐ y ∂volume.restrict t, False := by
    filter_upwards [ht0, ae_restrict_of_ae hpos] with y hy0 hyne
    exact hyne hy0
  have hcompl : ∀ᵐ y ∂volume, y ∉ t := by
    filter_upwards [(ae_restrict_iff' htm).mp hfalse] with y hy hyt
    exact hy hyt
  exact measure_mono_null (fun y hy => hy) (by simpa [ae_iff] using hcompl)
/-- Pointwise a.e. bare formula for `S.fullOp k`:
`(S.fullOp k) x = (∫ y, swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) / S.U x`. -/
private lemma fullOp_bare_ae {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (k : Lp ℝ 2 S.probV) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      (S.fullOp k) x =
        (∫ y : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) / S.U x := by
  have := S.neZero
  have hrep := (volume_ac_probU S).ae_le (S.fullOp_represents k)
  filter_upwards [hrep, (volume : Measure (Space n)).ae_ne 0] with x hx hx0
  rw [hx.2, S.fullKernel_integral_row hx0 (k : Space n → ℝ)]
  have hUpos : 0 < S.U x := S.regU.pos x hx0
  have hrowU : S.U x = ‖x‖ ^ (-e.toGlobal.β) * MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x :=
    S.rowU x hx0
  have hnx : 0 < ‖x‖ ^ (-e.toGlobal.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx0) _
  have hXpos : 0 < MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnx.le hle).not_gt (hrowU ▸ hUpos)
  have hinv : (MovingPlanes.X S.l e.toGlobal.γ e.toGlobal.Q S.V x)⁻¹ = ‖x‖ ^ (-e.toGlobal.β) / S.U x := by
    rw [hrowU]; field_simp [hXpos.ne', hnx.ne']
  rw [hinv, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  unfold swKernel MovingPlanes.source OddReflection.riesz CenteredSolution.l
  simp only [BareExponents.toGlobal_α, BareExponents.toGlobal_β, BareExponents.toGlobal_γ,
    BareExponents.toGlobal_Q]
  have hexp : -((n : ℝ) - e.α) = -(n : ℝ) + e.α := by ring
  rw [hexp]
  ring
private lemma integral_probU_eq {n : ℕ} {e : BareExponents n}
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

/-- Exact `S.probV`-integral conversion for any function `g : Space n → ℝ`:
`∫ w, g w ∂S.probV = S.mass⁻¹ * ∫ w, g w * S.V w ^ (e.Q + 1)`. -/
private lemma integral_probV_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (g : Space n → ℝ) :
    (∫ w, g w ∂S.probV) = S.mass⁻¹ * ∫ w, g w * S.V w ^ (e.Q + 1) := by
  have := S.neZero
  have hd_meas : Measurable (fun w : Space n =>
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.V w‖ₑ ^ (e.toGlobal.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  rw [S.probV_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hd_meas
    (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.Q_pos]) enorm_ne_top))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with w hw
  have hVw : 0 < S.V w := S.regV.pos w hw
  have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V w‖ₑ ^ (e.toGlobal.Q + 1)).toReal =
      S.mass⁻¹ * S.V w ^ (e.Q + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
      ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVw.le, ENNReal.toReal_ofReal hVw.le]
    rfl
  rw [smul_eq_mul, hden]; ring



private lemma full_row {n : ℕ} {E : Exponents n} (S : CenteredSolution E)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    S.fullOp (Lp.const 2 S.probV (1 : ℝ)) = Lp.const 2 S.probU (1 : ℝ) := by
  have := S.probU_nullSingleton
  apply Lp.ext
  filter_upwards [S.fullOp_represents (Lp.const 2 S.probV (1 : ℝ)),
    Lp.coeFn_const 2 S.probU (1 : ℝ), S.probU.ae_ne 0] with x hx he h0
  rw [hx.2, he, Function.const_apply]
  refine Eq.trans ?_ (S.fullKernel_row h0).2.1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 S.probV (1 : ℝ)] with y hy
  simp only [hy, Function.const_apply, mul_one]

private lemma full_col {n : ℕ} {E : Exponents n} (S : CenteredSolution E)
    [IsProbabilityMeasure S.probU] [IsProbabilityMeasure S.probV] :
    (S.fullOp†) (Lp.const 2 S.probU (1 : ℝ)) = Lp.const 2 S.probV (1 : ℝ) := by
  have := S.probV_nullSingleton
  apply Lp.ext
  filter_upwards [S.fullOp_adj_represents (Lp.const 2 S.probU (1 : ℝ)),
    Lp.coeFn_const 2 S.probV (1 : ℝ), S.probV.ae_ne 0] with y hy he h0
  have h := (S.swap.fullKernel_row h0).2.1
  rw [S.swap_probV] at h
  simp_rw [S.fullKernel_swap] at h
  rw [hy.2, he, Function.const_apply]
  refine Eq.trans ?_ h
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 S.probU (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply, mul_one, Function.swap]

/- Multiplicative variations on the full space, including all angular modes.
We first test bounded scores, then use density and optimize in the second score. -/
set_option maxHeartbeats 1200000 in
private lemma fullVariation {n : ℕ} (e : BareExponents n)
    (S : CenteredSolution e.toGlobal) {F₀ G₀ : Space n → ℝ}
    (hFG₀ : IsBareExtremal e F₀ G₀)
    (hext₀ : e.toGlobal.extremal (F₀, G₀))
    {C_val E_val : ℝ} (hC_pos : 0 < C_val) (hE_pos : 0 < E_val)
    (hE_def : E_val = C_val ^ (-(n : ℝ) / (e.α - e.β - e.γ)))
    (hmass_eq : S.mass = E_val)
    (hpair_eq : e.toGlobal.pairing (F₀, G₀) = C_val)
    (hF₀_inv : ∀ᵐ x : Space n, F₀ x = E_val ^ (-(1 / e.p)) * S.U x ^ e.P)
    (hG₀_inv : ∀ᵐ y : Space n, G₀ y = E_val ^ (-(1 / e.q)) * S.V y ^ e.Q)
    (hU_pow : ∀ᵐ x : Space n, S.U x ^ (e.P + 1) = E_val * F₀ x ^ e.p)
    (hV_pow : ∀ᵐ y : Space n, S.V y ^ (e.Q + 1) = E_val * G₀ y ^ e.q) :
    (∀ w : Space n → ℝ, (∫ x, w x ∂S.probU) = ∫ x, w x * F₀ x ^ e.p) ∧
    (∀ w : Space n → ℝ, (∫ y, w y ∂S.probV) = ∫ y, w y * G₀ y ^ e.q) ∧
    (∀ (h : Lp ℝ 2 S.probU) (k : Lp ℝ 2 S.probV), ⟪h, S.fullOp k⟫ =
      e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) /
        e.toGlobal.pairing (F₀, G₀)) ∧
    ∀ h : Lp ℝ 2 S.probU, meanZero h →
      e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  have := S.probU_prob
  have := S.probV_prob
  have hp1 : 1 < e.p := e.hp
  have hq1 : 1 < e.q := e.hq
  have hEC : E_val⁻¹ * E_val ^ (1 / e.p) * E_val ^ (1 / e.q) = C_val⁻¹ := by
    have hn := e.dim_pos
    have hα_pos : 0 < e.α - e.β - e.γ := e.δ_pos
    have hexp_sum : -(1 : ℝ) + 1 / e.p + 1 / e.q = (e.α - e.β - e.γ) / n := by
      change _ = e.δ / n
      linarith [e.inv_p_add_inv_q_eq]
    rw [← rpow_neg_one E_val, ← rpow_add hE_pos, ← rpow_add hE_pos, hexp_sum, hE_def,
      ← rpow_mul hC_pos.le]
    have hprod : -(n : ℝ) / (e.α - e.β - e.γ) * ((e.α - e.β - e.γ) / n) = -1 := by
      field_simp [hn.ne', hα_pos.ne']
    rw [hprod, rpow_neg_one]
  have hF_scale : ∀ᵐ x : Space n, S.U x ^ e.P = E_val ^ (1 / e.p) * F₀ x := by
    filter_upwards [hF₀_inv] with x hx
    rw [hx, ← mul_assoc, ← rpow_add hE_pos, add_neg_cancel, rpow_zero, one_mul]
  have hG_scale : ∀ᵐ y : Space n, S.V y ^ e.Q = E_val ^ (1 / e.q) * G₀ y := by
    filter_upwards [hG₀_inv] with y hy
    rw [hy, ← mul_assoc, ← rpow_add hE_pos, add_neg_cancel, rpow_zero, one_mul]
  have hEL_pair : e.toGlobal.potential e.β e.γ G₀ =ᵐ[volume]
        (fun x => C_val * F₀ x ^ (e.p - 1)) ∧
      e.toGlobal.potential e.γ e.β F₀ =ᵐ[volume]
        (fun y => C_val * G₀ y ^ (e.q - 1)) := by
    obtain ⟨_, hEL1, hEL2⟩ := bareExtremal_euler_equations e hFG₀
    have hC_sharp : (sharpSWConstant e).toReal = C_val := by
      rw [BareBridge.sharpSWConstant_eq_global_sharp, ← hpair_eq]
      exact (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext₀).1.symm
    rw [hC_sharp] at hEL1 hEL2
    exact ⟨hEL1, hEL2⟩
  have hbilin : ∀ (a b : Space n → ℝ),
      MemLp a (ENNReal.ofReal e.p) volume → MemLp b (ENNReal.ofReal e.q) volume →
      e.toGlobal.pairing (fun x => F₀ x + a x, fun y => G₀ y + b y) =
        e.toGlobal.pairing (F₀, G₀) + e.toGlobal.pairing (a, G₀) +
          e.toGlobal.pairing (F₀, b) + e.toGlobal.pairing (a, b) :=
    fun a b ha hb => Unconditional.pairing_bilin_of_memLp e.toGlobal hext₀.1.1 hext₀.1.2.1 a b ha hb
  have hadj : ∀ b : Space n → ℝ, MemLp b (ENNReal.ofReal e.q) volume →
      e.toGlobal.pairing (F₀, b) = ∫ y, b y * e.toGlobal.potential e.γ e.β F₀ y :=
    fun b hb => Unconditional.pairing_adjoint e.toGlobal hext₀.1.1 hb
  have hμ : ∀ w : Space n → ℝ, (∫ x, w x ∂S.probU) = ∫ x, w x * F₀ x ^ e.p := by
    intro w
    rw [integral_probU_eq S, hmass_eq, ← integral_const_mul]
    exact integral_congr_ae (hU_pow.mono fun x hx => by
      dsimp only; rw [hx]; field_simp [hE_pos.ne'])
  have hν : ∀ w : Space n → ℝ, (∫ y, w y ∂S.probV) = ∫ y, w y * G₀ y ^ e.q := by
    intro w
    rw [integral_probV_eq S, hmass_eq, ← integral_const_mul]
    exact integral_congr_ae (hV_pow.mono fun y hy => by
      dsimp only; rw [hy]; field_simp [hE_pos.ne'])
  have hJ_eq (h : Lp ℝ 2 S.probU) (k : Lp ℝ 2 S.probV) : ⟪h, S.fullOp k⟫_ℝ =
      e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) /
        e.toGlobal.pairing (F₀, G₀) := by
    have h1 : ⟪h, S.fullOp k⟫_ℝ = ∫ x, h x * (S.fullOp k) x ∂S.probU := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [h1, integral_probU_eq S, hmass_eq, hpair_eq]
    have hint_eq : (∫ x : Space n,
          h x * (S.fullOp k) x * S.U x ^ (e.P + 1)) =
        E_val ^ (1 / e.p) * E_val ^ (1 / e.q) *
          e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) := by
      unfold Exponents.pairing
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have := S.neZero
      filter_upwards [fullOp_bare_ae S k, hF_scale,
        (volume : Measure (Space n)).ae_ne 0] with x hfx hFs hx0
      have hUpos : 0 < S.U x := S.regU.pos x hx0
      rw [hfx, rpow_add_one hUpos.ne']
      have hinner : (∫ y : Space n,
            swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * k y)) =
          E_val ^ (1 / e.q) * e.toGlobal.potential e.β e.γ (fun y => G₀ y * k y) x := by
        rw [← integral_swKernel_mul_eq_potential, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hG_scale] with y hGs
        rw [hGs]; ring
      rw [hinner, hFs]
      simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ]
      field_simp [hUpos.ne']
    rw [hint_eq, ← mul_assoc, ← mul_assoc, hEC, div_eq_inv_mul]
  refine ⟨hμ, hν, hJ_eq, ?_⟩
  refine second_variation_centered_bound (C := S.fullOp) hp1 hq1 (full_row S) ?_
  intro h k B hB hh_cen hk_cen hbh hbk
  have hh'_m := (Lp.memLp h).aestronglyMeasurable
  have hk'_m := (Lp.memLp k).aestronglyMeasurable
  have hch := (hμ h).symm.trans hh_cen
  have hck := (hν k).symm.trans hk_cen
  rw [ltwo_norm_sq h, ltwo_norm_sq k]
  refine MorseCompactness.second_variation_bounded (μ := S.probU) (ν := S.probV)
    hp1 hq1 hB hh'_m hk'_m hbh hbk hh_cen hk_cen ?_
  intro ε hε hεB
  rw [hJ_eq, hμ, hν]
  exact MorseCompactness.extremal_multiplicative_variation e.toGlobal hext₀
    (hpair_eq.symm ▸ hC_pos) (hpair_eq.symm ▸ hEL_pair.1) (hpair_eq.symm ▸ hEL_pair.2)
    hbilin hadj hB (hh'_m.mono_ac (volume_ac_probU S)) (hk'_m.mono_ac (volume_ac_probV S))
    ((volume_ac_probU S).ae_le hbh) ((volume_ac_probV S).ae_le hbk) hch hck ε hε hεB

/-- Helper: unweighted translation preserves `IsBareExtremal`. -/
private lemma isBareExtremal_translate_unweighted {n : ℕ} (e : BareExponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) {F G : Space n → ℝ} (hFG : IsBareExtremal e F G)
    (x₁ : Space n) :
    IsBareExtremal e (fun x => F (x + x₁)) (fun y => G (y + x₁)) := by
  obtain ⟨hFm, hGm, hFnn, hGnn, hFnorm, hGnorm, hatt⟩ := hFG
  have hmp := measurePreserving_add_right (volume : Measure (Space n)) x₁
  refine ⟨hFm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
    hGm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
    hmp.quasiMeasurePreserving.ae hFnn,
    hmp.quasiMeasurePreserving.ae hGnn, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal e.p) hFm.aestronglyMeasurable hmp).trans hFnorm
  · simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := ENNReal.ofReal e.q) hGm.aestronglyMeasurable hmp).trans hGnorm
  · rw [← hatt]
    unfold swFunctionalENNReal
    have hker : ∀ x y : EuclideanSpace ℝ (Fin n),
        swKernelENNReal n e.α e.β e.γ (x + x₁) (y + x₁) = swKernelENNReal n e.α e.β e.γ x y :=
      fun x y => by
        unfold swKernelENNReal; rw [hβ, hγ]
        simp only [neg_zero, ENNReal.rpow_zero, one_mul, mul_one, add_sub_add_right_eq_sub]
    have houter : ∀ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G (y + x₁)) *
            swKernelENNReal n e.α e.β e.γ x y) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G y) *
            swKernelENNReal n e.α e.β e.γ (x + x₁) y :=
      fun x => by
        rw [← lintegral_add_right_eq_self
          (fun y => ENNReal.ofReal (F (x + x₁)) * ENNReal.ofReal (G y) *
            swKernelENNReal n e.α e.β e.γ (x + x₁) y) x₁]
        exact lintegral_congr fun y => by rw [hker]
    simp_rw [houter]
    exact lintegral_add_right_eq_self
      (fun x => ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (F x) * ENNReal.ofReal (G y) * swKernelENNReal n e.α e.β e.γ x y) x₁


set_option maxHeartbeats 1200000 in
private lemma existsCentered {n : ℕ} (e : BareExponents n) :
    ∃ (S : CenteredSolution e.toGlobal) (F₀ G₀ : Space n → ℝ),
    e.toGlobal.extremal (F₀, G₀) ∧
    (∀ᵐ x : Space n, F₀ x = S.mass ^ (-(1 / e.p)) * S.U x ^ e.P) ∧
    (∀ᵐ y : Space n, G₀ y = S.mass ^ (-(1 / e.q)) * S.V y ^ e.Q) ∧
    (∀ w : Space n → ℝ, (∫ x, w x ∂S.probU) = ∫ x, w x * F₀ x ^ e.p) ∧
    (∀ w : Space n → ℝ, (∫ y, w y ∂S.probV) = ∫ y, w y * G₀ y ^ e.q) ∧
    (∀ (h : Lp ℝ 2 S.probU) (k : Lp ℝ 2 S.probV), ⟪h, S.fullOp k⟫ =
      e.toGlobal.pairing (fun x => F₀ x * h x, fun y => G₀ y * k y) /
        e.toGlobal.pairing (F₀, G₀)) ∧
      ∀ h : Lp ℝ 2 S.probU, meanZero h →
        e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  obtain ⟨F_raw, G_raw, hFG_raw, _, _⟩ := (BareBridge.bare_stein_weiss_bound_and_lieb_existence e).2.2
  have hext_raw : e.toGlobal.extremal (F_raw, G_raw) :=
    (BareBridge.isBareExtremal_iff_global_extremal e F_raw G_raw).mp hFG_raw
  set C_val := e.toGlobal.pairing (F_raw, G_raw)
  set E_val := C_val ^ (-(n : ℝ) / (e.α - e.β - e.γ))
  obtain ⟨hsol_raw, hEU_raw, _⟩ :=
    Unconditional.extremal_to_solves_unconditional e.toGlobal hext_raw
  have hC_pos : 0 < C_val := (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext_raw).2
  have hE_pos : 0 < E_val := rpow_pos_of_pos hC_pos _
  have hcenter : ∃ (x₁ : Space n) (S : CenteredSolution e.toGlobal),
      (0 < e.β + e.γ → x₁ = 0) ∧
      (fun x => E_val ^ (1 / (e.P + 1)) * F_raw (x + x₁) ^ (e.p - 1)) =ᵐ[volume] S.U ∧
      (fun y => E_val ^ (1 / (e.Q + 1)) * G_raw (y + x₁) ^ (e.q - 1)) =ᵐ[volume] S.V ∧
      IsBareExtremal e (fun x => F_raw (x + x₁)) (fun y => G_raw (y + x₁)) := by
    by_cases hw : 0 < e.β + e.γ
    · obtain ⟨S, hU, hV⟩ := CenteredSolution.ofWeighted e.toGlobal hw hsol_raw
      exact ⟨0, S, fun _ => rfl, by simpa using hU, by simpa using hV, by simpa using hFG_raw⟩
    · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
      have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
      obtain ⟨x₁, S, hU, hV, _, _, _, _, _, _⟩ :=
        CenteredSolution.ofUnweighted e.toGlobal hβ hγ hsol_raw
      exact ⟨x₁, S, fun h => (hw h).elim, hU, hV,
        isBareExtremal_translate_unweighted e hβ hγ hFG_raw x₁⟩
  obtain ⟨x₁, S, hx₁w, hU_ae, hV_ae, hFG₀⟩ := hcenter
  let F₀ : Space n → ℝ := fun x => F_raw (x + x₁)
  let G₀ : Space n → ℝ := fun y => G_raw (y + x₁)
  have hext₀ : e.toGlobal.extremal (F₀, G₀) :=
    (BareBridge.isBareExtremal_iff_global_extremal e F₀ G₀).mp hFG₀
  have hmass_eq : S.mass = E_val := by
    rw [mass_eq_integral S]
    have h1 : (∫ x : Space n, S.U x ^ (e.P + 1)) =
        ∫ x : Space n, (E_val ^ (1 / (e.P + 1)) * F_raw (x + x₁) ^ (e.p - 1)) ^ (e.P + 1) :=
      integral_congr_ae (hU_ae.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [h1, integral_add_right_eq_self
      (fun x => (E_val ^ (1 / (e.P + 1)) * F_raw x ^ (e.p - 1)) ^ (e.P + 1)) x₁]
    exact hEU_raw
  have hpair_eq : e.toGlobal.pairing (F₀, G₀) = C_val := by
    change e.toGlobal.pairing (F₀, G₀) = e.toGlobal.pairing (F_raw, G_raw)
    rw [(Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext₀).1,
      (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext_raw).1]
  have hp0 : 0 < e.p := e.p_pos
  have hq0 : 0 < e.q := e.q_pos
  have hpm : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hqm : 0 < e.q - 1 := sub_pos.mpr e.hq
  have hP0 : 0 < e.P := e.P_pos
  have hQ0 : 0 < e.Q := e.Q_pos
  have hPp : e.P * e.p = e.P + 1 := by unfold BareExponents.P; field_simp [hpm.ne']; ring
  have hQq : e.Q * e.q = e.Q + 1 := by unfold BareExponents.Q; field_simp [hqm.ne']; ring
  have hP_div : e.P / (e.P + 1) = 1 / e.p := by
    rw [← hPp]; field_simp [hP0.ne', hp0.ne']
  have hQ_div : e.Q / (e.Q + 1) = 1 / e.q := by
    rw [← hQq]; field_simp [hQ0.ne', hq0.ne']
  have hPm : (e.p - 1) * e.P = 1 := by unfold BareExponents.P; exact mul_one_div_cancel hpm.ne'
  have hQm : (e.q - 1) * e.Q = 1 := by unfold BareExponents.Q; exact mul_one_div_cancel hqm.ne'
  have hPm1 : (e.p - 1) * (e.P + 1) = e.p := by rw [mul_add, mul_one, hPm]; ring
  have hQm1 : (e.q - 1) * (e.Q + 1) = e.q := by rw [mul_add, mul_one, hQm]; ring
  have hF₀_nn : ∀ᵐ x : Space n, 0 ≤ F₀ x := hFG₀.2.2.1
  have hG₀_nn : ∀ᵐ y : Space n, 0 ≤ G₀ y := hFG₀.2.2.2.1
  have hF₀_inv : ∀ᵐ x : Space n, F₀ x = E_val ^ (-(1 / e.p)) * S.U x ^ e.P := by
    filter_upwards [hU_ae, hF₀_nn] with x hx hnn
    dsimp only [F₀] at hx hnn ⊢
    rw [← hx, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, hPm, rpow_one, one_div_mul_eq_div, hP_div,
      ← mul_assoc, ← rpow_add hE_pos, neg_add_cancel, rpow_zero, one_mul]
  have hG₀_inv : ∀ᵐ y : Space n, G₀ y = E_val ^ (-(1 / e.q)) * S.V y ^ e.Q := by
    filter_upwards [hV_ae, hG₀_nn] with y hy hnn
    dsimp only [G₀] at hy hnn ⊢
    rw [← hy, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, hQm, rpow_one, one_div_mul_eq_div, hQ_div,
      ← mul_assoc, ← rpow_add hE_pos, neg_add_cancel, rpow_zero, one_mul]
  have hU_pow : ∀ᵐ x : Space n, S.U x ^ (e.P + 1) = E_val * F₀ x ^ e.p := by
    filter_upwards [hU_ae, hF₀_nn] with x hx hnn
    dsimp only [F₀] at hx hnn ⊢
    rw [← hx, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, one_div_mul_cancel (by linarith : e.P + 1 ≠ 0),
      rpow_one, hPm1]
  have hV_pow : ∀ᵐ y : Space n, S.V y ^ (e.Q + 1) = E_val * G₀ y ^ e.q := by
    filter_upwards [hV_ae, hG₀_nn] with y hy hnn
    dsimp only [G₀] at hy hnn ⊢
    rw [← hy, mul_rpow (rpow_nonneg hE_pos.le _) (rpow_nonneg hnn _),
      ← rpow_mul hE_pos.le, ← rpow_mul hnn, one_div_mul_cancel (by linarith : e.Q + 1 ≠ 0),
      rpow_one, hQm1]
  refine ⟨S, F₀, G₀, hext₀, by rwa [hmass_eq], by rwa [hmass_eq], ?_⟩
  exact fullVariation e S hFG₀ hext₀ hC_pos hE_pos rfl hmass_eq hpair_eq
    hF₀_inv hG₀_inv hU_pow hV_pow

end Physical

namespace Physical
variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

/-- Physical representatives of a pair of relative Mazur displacements. -/
def Represents (D : DisplacementLaw e (Space n)) (z : Pair n)
    (u : Lp ℝ 2 D.μ) (v : Lp ℝ 2 D.ν) : Prop :=
  (∀ᵐ x, u x = (z.1 x / D.F.1 x) ^ (e.p / 2) - 1) ∧
  (∀ᵐ x, v x = (z.2 x / D.F.2 x) ^ (e.r / 2) - 1)

theorem relative {f F : Space n → ℝ} (hf : AEMeasurable f volume)
    (hn : ∀ᵐ x, 0 ≤ f x) (hF : Measurable F) (hnF : ∀ x, 0 ≤ F x)
    (hp : ∀ x, x ≠ 0 → 0 < F x) [Nonempty (Fin n)] :
    ∃ h : Space n → ℝ, Measurable h ∧ (∀ x, 0 ≤ 1 + h x) ∧
      (∀ᵐ x, f x = F x * (1 + h x)) ∧ (∀ᵐ x, 1 + h x = f x / F x) := by
  refine ⟨fun x => |hf.mk f x| / F x - 1,
    (((continuous_abs.measurable.comp hf.measurable_mk).div hF).sub measurable_const), fun x => ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact div_nonneg (abs_nonneg _) (hnF x)
  · filter_upwards [hf.ae_eq_mk, hn, volume.ae_ne (0 : Space n)] with x hx hx' hx0
    rw [add_sub_cancel, ← hx, abs_of_nonneg hx', mul_div_cancel₀ _ (hp x hx0).ne']
  · filter_upwards [hf.ae_eq_mk, hn] with x hx hx'
    rw [add_sub_cancel, ← hx, abs_of_nonneg hx']

/- Vanishing normalized deficit forces strong convergence to a coupled null vector.
The normalization can dominate the displacement, allowing a second application
to a curve of exact optimizers without assuming its L² differentiability. -/
set_option maxHeartbeats 5600000 in
theorem flat (R : Regular D) {z : ℕ → Pair n} (hz : ∀ j, PositiveUnit e (z j))
    {ε : ℕ → ℝ} (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hcost : ∀ j, cost e (z j) D.F ≤ ε j ^ 2)
    {m : ℝ} (hmass : Tendsto (fun j => cost e (z j) D.F / ε j ^ 2) atTop (𝓝 m))
    (hdef : Tendsto (fun j => deficit e (z j) / ε j ^ 2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (W : Lp ℝ 2 D.μ) (Z : Lp ℝ 2 D.ν)
      (u : ℕ → Lp ℝ 2 D.μ) (v : ℕ → Lp ℝ 2 D.ν),
      StrictMono φ ∧ (∀ j, Represents D (z (φ j)) (u j) (v j)) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • u j) atTop (𝓝 W) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • v j) atTop (𝓝 Z) ∧
      ‖W‖ ^ 2 + ‖Z‖ ^ 2 = m ∧ W = (e.P * e.Q) • D.C ((D.C†) W) ∧
      Z = (e.r * e.Q / e.p) • (D.C†) W := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := D.probμ
  let _ := D.probν
  let F₀ := D.F
  have hp_gt := p_gt_one e
  have hr_gt := r_gt_one e
  have hp0 := p_pos e
  have hr0 := r_pos e
  have hF₀_unit := D.ext.1
  have hF₀_nn := D.nn
  have hF₁_pos : ∀ x, x ≠ 0 → 0 < F₀.1 x := fun x hx => (D.pos x hx).1
  have hF₂_pos : ∀ x, x ≠ 0 → 0 < F₀.2 x := fun x hx => (D.pos x hx).2
  have hF1_meas : Measurable F₀.1 := D.measF
  have hF2_meas : Measurable F₀.2 := D.measG
  have hlift1 := D.left
  have hlift2 := D.right
  simp only [R.base, id_eq] at hlift1 hlift2
  have hz1_nn : ∀ j, ∀ᵐ x, 0 ≤ (z j).1 x := fun j => (hz j).2.mono fun _ h => h.1
  have hz2_nn : ∀ j, ∀ᵐ x, 0 ≤ (z j).2 x := fun j => (hz j).2.mono fun _ h => h.2
  choose h₁ hh_m hh_nn hz1_eq hrat1 using fun j =>
    relative (hz j).1.1.aemeasurable (hz1_nn j) D.measF (fun x => (D.nn x).1) hF₁_pos
  choose h₂ hk_m hk_nn hz2_eq hrat2 using fun j =>
    relative (hz j).1.2.1.aemeasurable (hz2_nn j) D.measG (fun x => (D.nn x).2) hF₂_pos
  let wf : ℕ → Space n → ℝ := fun j r => (1 + h₁ j r) ^ (e.p / 2) - 1
  let zf : ℕ → Space n → ℝ := fun j s => (1 + h₂ j s) ^ (e.r / 2) - 1
  have hwf_m : ∀ j, Measurable (wf j) := fun j => ((measurable_const.add (hh_m j)).pow_const _).sub measurable_const
  have hzf_m : ∀ j, Measurable (zf j) := fun j => ((measurable_const.add (hk_m j)).pow_const _).sub measurable_const
  have hwf_sq_eq : ∀ j, (∫ r, (wf j r) ^ 2 ∂D.μ) = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← hlift1 (fun r => (wf j r) ^ 2) ((hwf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j, hz1_nn j] with y hy hy1 hnz
    have hF := hF₁_pos y hy
    rw [mazur_nonnegative hnz hp0, mazur_nonnegative hF.le hp0,
      Real.norm_eq_abs, sq_abs, hy1, Real.mul_rpow hF.le (hh_nn j y),
      show F₀.1 y ^ (e.p / 2) * (1 + h₁ j y) ^ (e.p / 2) - F₀.1 y ^ (e.p / 2) =
        wf j y * F₀.1 y ^ (e.p / 2) by dsimp [wf]; ring,
      mul_pow, ← Real.rpow_two (F₀.1 y ^ (e.p / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  have hzf_sq_eq : ∀ j, (∫ s, (zf j s) ^ 2 ∂D.ν) = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← hlift2 (fun s => (zf j s) ^ 2) ((hzf_m j).pow_const 2)]
    unfold mazurDistSq
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j, hz2_nn j] with y hy hy2 hnz
    have hF := hF₂_pos y hy
    rw [mazur_nonnegative hnz hr0, mazur_nonnegative hF.le hr0,
      Real.norm_eq_abs, sq_abs, hy2, Real.mul_rpow hF.le (hk_nn j y),
      show F₀.2 y ^ (e.r / 2) * (1 + h₂ j y) ^ (e.r / 2) - F₀.2 y ^ (e.r / 2) =
        zf j y * F₀.2 y ^ (e.r / 2) by dsimp [zf]; ring,
      mul_pow, ← Real.rpow_two (F₀.2 y ^ (e.r / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
  -- `wf j ∈ MemLp · 2 D.μ` and `zf j ∈ MemLp · 2 D.ν`
  have hwf_mem2 : ∀ j, MemLp (wf j) 2 D.μ := fun j => by
    refine (memLp_two_iff_integrable_sq (hwf_m j).aestronglyMeasurable).mpr ?_
    have hint_space : Integrable (fun y : Space n => (wf j y) ^ 2 * F₀.1 y ^ e.p) volume := by
      have h1 := (memLp_rpow_half hp0 (hz j).1.1 (hz1_nn j)).sub
        (memLp_rpow_half hp0 hF₀_unit.1 (ae_of_all _ fun y => (hF₀_nn y).1))
      have hsq := h1.integrable_sq
      refine hsq.congr ?_
      filter_upwards [volume.ae_ne (0 : Space n), hz1_eq j, hz1_nn j] with y hy hy1 hnz
      have hF := hF₁_pos y hy
      simp only [Pi.sub_apply]
      rw [hy1, Real.mul_rpow hF.le (hh_nn j y),
        show F₀.1 y ^ (e.p / 2) * (1 + h₁ j y) ^ (e.p / 2) - F₀.1 y ^ (e.p / 2) =
          wf j y * F₀.1 y ^ (e.p / 2) by dsimp [wf]; ring,
        mul_pow, ← Real.rpow_two (F₀.1 y ^ (e.p / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
    -- Monotone convergence via `hlift1`
    refine ⟨((hwf_m j).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (∫⁻ r, ‖(wf j r) ^ 2‖ₑ ∂D.μ) = ⨆ N : ℕ, ∫⁻ r, ENNReal.ofReal (min ((wf j r) ^ 2) (N : ℝ)) ∂D.μ := by
      rw [← lintegral_iSup
        (f := fun (N : ℕ) (r : Space n) => ENNReal.ofReal (min ((wf j r) ^ 2) (N : ℝ)))
        (fun N => (((hwf_m j).pow_const 2).min measurable_const).ennreal_ofReal)
        (fun i j' hij r => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun r => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ((wf j r) ^ 2)
        exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min ((wf j r) ^ 2) (k : ℝ))) N)
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, (wf j y) ^ 2 * F₀.1 y ^ e.p))
    have hintN : Integrable (fun r => min ((wf j r) ^ 2) (N : ℝ)) D.μ :=
      Integrable.of_bound (((hwf_m j).pow_const 2).min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N))]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun r => le_min (sq_nonneg _) (Nat.cast_nonneg N)),
      ← hlift1 (fun r => min ((wf j r) ^ 2) (N : ℝ)) (((hwf_m j).pow_const 2).min measurable_const)]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae ?_ hint_space (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
    exact hint_space.mono' (((((hwf_m j).pow_const 2).min measurable_const).comp measurable_id).mul
      (hF1_meas.pow_const e.p)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).1 _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).1 _))
  have hzf_mem2 : ∀ j, MemLp (zf j) 2 D.ν := fun j => by
    refine (memLp_two_iff_integrable_sq (hzf_m j).aestronglyMeasurable).mpr ?_
    have hint_space : Integrable (fun y : Space n => (zf j y) ^ 2 * F₀.2 y ^ e.r) volume := by
      have h1 := (memLp_rpow_half hr0 (hz j).1.2.1 (hz2_nn j)).sub
        (memLp_rpow_half hr0 hF₀_unit.2.1 (ae_of_all _ fun y => (hF₀_nn y).2))
      have hsq := h1.integrable_sq
      refine hsq.congr ?_
      filter_upwards [volume.ae_ne (0 : Space n), hz2_eq j, hz2_nn j] with y hy hy2 hnz
      have hF := hF₂_pos y hy
      simp only [Pi.sub_apply]
      rw [hy2, Real.mul_rpow hF.le (hk_nn j y),
        show F₀.2 y ^ (e.r / 2) * (1 + h₂ j y) ^ (e.r / 2) - F₀.2 y ^ (e.r / 2) =
          zf j y * F₀.2 y ^ (e.r / 2) by dsimp [zf]; ring,
        mul_pow, ← Real.rpow_two (F₀.2 y ^ (e.r / 2)), ← Real.rpow_mul hF.le, div_mul_cancel₀ _ two_ne_zero]
    refine ⟨((hzf_m j).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (∫⁻ s, ‖(zf j s) ^ 2‖ₑ ∂D.ν) = ⨆ N : ℕ, ∫⁻ s, ENNReal.ofReal (min ((zf j s) ^ 2) (N : ℝ)) ∂D.ν := by
      rw [← lintegral_iSup
        (f := fun (N : ℕ) (s : Space n) => ENNReal.ofReal (min ((zf j s) ^ 2) (N : ℝ)))
        (fun N => (((hzf_m j).pow_const 2).min measurable_const).ennreal_ofReal)
        (fun i j' hij s => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun s => ?_
      rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ((zf j s) ^ 2)
        exact (le_of_eq (by rw [min_eq_left hN])).trans (le_iSup (fun k : ℕ => ENNReal.ofReal (min ((zf j s) ^ 2) (k : ℝ))) N)
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [hsup]
    refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ∫ y : Space n, (zf j y) ^ 2 * F₀.2 y ^ e.r))
    have hintN : Integrable (fun s => min ((zf j s) ^ 2) (N : ℝ)) D.ν :=
      Integrable.of_bound (((hzf_m j).pow_const 2).min measurable_const).aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N))]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun s => le_min (sq_nonneg _) (Nat.cast_nonneg N)),
      ← hlift2 (fun s => min ((zf j s) ^ 2) (N : ℝ)) (((hzf_m j).pow_const 2).min measurable_const)]
    apply ENNReal.ofReal_le_ofReal
    refine integral_mono_ae ?_ hint_space (ae_of_all _ fun y =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
    exact hint_space.mono' (((((hzf_m j).pow_const 2).min measurable_const).comp measurable_id).mul
      (hF2_meas.pow_const e.r)).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg N)) (Real.rpow_nonneg (hF₀_nn y).2 _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hF₀_nn y).2 _))
  let wL2 : ℕ → Lp ℝ 2 D.μ := fun j => (hwf_mem2 j).toLp (wf j)
  let zL2 : ℕ → Lp ℝ 2 D.ν := fun j => (hzf_mem2 j).toLp (zf j)
  have hw_ae : ∀ j, (wL2 j : Space n → ℝ) =ᵐ[D.μ] wf j := fun j => (hwf_mem2 j).coeFn_toLp
  have hz_ae : ∀ j, (zL2 j : Space n → ℝ) =ᵐ[D.ν] zf j := fun j => (hzf_mem2 j).coeFn_toLp
  have hw_norm_sq : ∀ j, ‖wL2 j‖ ^ 2 = mazurDistSq volume e.p (z j).1 F₀.1 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hwf_sq_eq j]
    refine integral_congr_ae ((hw_ae j).mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, sq])
  have hz_norm_sq : ∀ j, ‖zL2 j‖ ^ 2 = mazurDistSq volume e.r (z j).2 F₀.2 := fun j => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hzf_sq_eq j]
    refine integral_congr_ae ((hz_ae j).mono fun s hs => by dsimp only at hs ⊢; rw [RCLike.inner_apply, conj_trivial, hs, sq])
  have hnorm_sum : ∀ j, ‖wL2 j‖ ^ 2 + ‖zL2 j‖ ^ 2 ≤ ε j ^ 2 := fun j => by
    rw [hw_norm_sq j, hz_norm_sq j]; exact hcost j
  -- Extract weakly convergent subsequence for `(ε_j⁻¹ • wL2_j, ε_j⁻¹ • zL2_j)` AND mass split `(α₁, α₂)`!
  have hW_bd : ∀ j, ‖(ε j)⁻¹ • wL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖wL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖zL2 j‖, norm_nonneg (wL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  have hZ_bd : ∀ j, ‖(ε j)⁻¹ • zL2 j‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos j).le)]
    have hle : ‖zL2 j‖ ≤ ε j := by nlinarith [hnorm_sum j, sq_nonneg ‖wL2 j‖, norm_nonneg (zL2 j), hε_pos j]
    exact (inv_mul_le_one₀ (hε_pos j)).mpr hle
  obtain ⟨φ₁, W, hφ₁, _, hweakW₁⟩ := hilbert_weak_subseq zero_le_one hW_bd
  obtain ⟨φ₂, Z, hφ₂, _, hweakZ₂⟩ := hilbert_weak_subseq zero_le_one (fun j => hZ_bd (φ₁ j))
  have hmass_mem : ∀ j, ‖(ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j))‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨sq_nonneg _, by nlinarith [hW_bd (φ₁ (φ₂ j)), norm_nonneg ((ε (φ₁ (φ₂ j)))⁻¹ • wL2 (φ₁ (φ₂ j)))]⟩
  obtain ⟨α₁, hα₁_mem, φ₃, hφ₃, hα₁_lim⟩ := isCompact_Icc.tendsto_subseq hmass_mem
  let φ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ j))
  have hφ_mono : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hweakW : ∀ u : Lp ℝ 2 D.μ, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • wL2 (φ j), u⟫) atTop (𝓝 ⟪W, u⟫) :=
    fun u => (hweakW₁ u).comp (hφ₂.comp hφ₃).tendsto_atTop
  have hweakZ : ∀ v : Lp ℝ 2 D.ν, Tendsto (fun j => ⟪(ε (φ j))⁻¹ • zL2 (φ j), v⟫) atTop (𝓝 ⟪Z, v⟫) :=
    fun v => (hweakZ₂ v).comp hφ₃.tendsto_atTop
  let α₂ : ℝ := m - α₁
  have hmass1 : Tendsto (fun j => (∫ r, (wf (φ j) r) ^ 2 ∂D.μ) / (ε (φ j)) ^ 2) atTop (𝓝 α₁) := by
    refine hα₁_lim.congr fun j => ?_
    change ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
      hw_norm_sq (φ j), ← hwf_sq_eq (φ j), inv_mul_eq_div]
  have hmass2 : Tendsto (fun j => (∫ s, (zf (φ j) s) ^ 2 ∂D.ν) / (ε (φ j)) ^ 2) atTop (𝓝 α₂) := by
    refine ((hmass.comp hφ_mono.tendsto_atTop).sub hmass1).congr fun j => ?_
    simp only [Function.comp_apply, cost, mazurCost, hwf_sq_eq, hzf_sq_eq, F₀]
    ring
  -- Centering of `W` and `Z`: `∫ wf j ∂D.μ = -‖wL2 j‖² / 2` (and same for `zf j`)
  have hW_cen : (∫ x, W x ∂D.μ) = 0 := by
    let one_μ : Lp ℝ 2 D.μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
    have hone_ae : (one_μ : Space n → ℝ) =ᵐ[D.μ] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hW_eq : ⟪W, one_μ⟫ = ∫ r, W r ∂D.μ := by
      rw [L2.inner_def]
      refine integral_congr_ae (hone_ae.mono fun r hr => by dsimp only at hr ⊢; rw [RCLike.inner_apply, conj_trivial, hr, one_mul])
    have hstep : ∀ j, ⟪(ε (φ j))⁻¹ • wL2 (φ j), one_μ⟫ = -(‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j))) := fun j => by
      rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial]
      have hint_eq : (∫ r, ⟪wL2 (φ j) r, one_μ r⟫ ∂D.μ) = ∫ r, wf (φ j) r ∂D.μ :=
        integral_congr_ae ((hw_ae (φ j)).mp (hone_ae.mono fun r h1 h2 => by
          dsimp only at h1 h2 ⊢; rw [RCLike.inner_apply, conj_trivial, h1, h2, one_mul]))
      rw [hint_eq]
      -- `1 = ∫ (1 + wf)² = 1 + 2 ∫ wf + ∫ wf²`
      have hunit1 : (∫ r, (1 + wf (φ j) r) ^ 2 ∂D.μ) = 1 := by
        rw [← hlift1 (fun r => (1 + wf (φ j) r) ^ 2) ((measurable_const.add (hwf_m (φ j))).pow_const 2)]
        have hae : (fun y : Space n => (1 + wf (φ j) y) ^ 2 * F₀.1 y ^ e.p) =ᵐ[volume] fun y => |(z (φ j)).1 y| ^ e.p := by
          filter_upwards [volume.ae_ne (0 : Space n), hz1_eq (φ j)] with y hy hy1
          dsimp only [wf]; rw [add_sub_cancel, ← Real.rpow_two, ← Real.rpow_mul (hh_nn (φ j) y),
            div_mul_cancel₀ _ two_ne_zero, hy1, abs_mul, abs_of_nonneg (hF₁_pos y hy).le,
            abs_of_nonneg (hh_nn (φ j) y), Real.mul_rpow (hF₁_pos y hy).le (hh_nn (φ j) y), mul_comm]
        rw [integral_congr_ae hae]; exact (hz (φ j)).1.2.2.1
      have hwf_int : Integrable (wf (φ j)) D.μ := (hwf_mem2 (φ j)).integrable one_le_two
      have hwf_sq_int : Integrable (fun r => (wf (φ j) r) ^ 2) D.μ := (hwf_mem2 (φ j)).integrable_sq
      have hexp : (fun r => (1 + wf (φ j) r) ^ 2) = fun r => (1 + 2 * wf (φ j) r) + (wf (φ j) r) ^ 2 := by
        ext r; ring
      have h12w : Integrable (fun r => (1 : ℝ) + 2 * wf (φ j) r) D.μ :=
        (integrable_const 1).add (hwf_int.const_mul 2)
      rw [hexp, integral_add h12w hwf_sq_int,
        integral_add (integrable_const 1) (hwf_int.const_mul 2), integral_const, probReal_univ, one_smul,
        integral_const_mul, hwf_sq_eq (φ j), ← hw_norm_sq (φ j)] at hunit1
      have hval : (∫ r, wf (φ j) r ∂D.μ) = -(‖wL2 (φ j)‖ ^ 2 / 2) := by linarith
      rw [hval]; field_simp [(hε_pos (φ j)).ne']
    have hzero : Tendsto (fun j => -(‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j)))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun j => ε (φ j) / 2) atTop (𝓝 0) := by
        simpa only [zero_div, Function.comp_def] using (hε_zero.comp hφ_mono.tendsto_atTop).div_const 2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => norm_nonneg _) fun j => ?_
      have := hε_pos (φ j)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      have hle : ‖wL2 (φ j)‖ ^ 2 ≤ ε (φ j) ^ 2 := by nlinarith [hnorm_sum (φ j), sq_nonneg ‖zL2 (φ j)‖]
      have h2 : ‖wL2 (φ j)‖ ^ 2 / (2 * ε (φ j)) ≤ ε (φ j) ^ 2 / (2 * ε (φ j)) :=
        div_le_div_of_nonneg_right hle (by positivity)
      refine h2.trans_eq ?_; field_simp [(hε_pos (φ j)).ne']
    rw [← hW_eq]
    exact tendsto_nhds_unique (hweakW one_μ) (hzero.congr fun j => (hstep j).symm)
  have hfh_mem : ∀ j, MemLp (fun y : Space n => F₀.1 y * h₁ j y) (ENNReal.ofReal e.p) volume := fun j =>
    ((hz j).1.1.sub hF₀_unit.1).ae_eq ((hz1_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hgk_mem : ∀ j, MemLp (fun y : Space n => F₀.2 y * h₂ j y) (ENNReal.ofReal e.r) volume := fun j =>
    ((hz j).1.2.1.sub hF₀_unit.2.1).ae_eq ((hz2_eq j).mono fun y hy => by simp only [Pi.sub_apply, hy]; ring)
  have hdef_id := fun j => D.deficit_id (hz (φ j)) (hh_m (φ j)) (hk_m (φ j))
    (by simpa only [R.base, id_eq] using hz1_eq (φ j))
    (by simpa only [R.base, id_eq] using hz2_eq (φ j))
  have hcross_lim := D.cross
    (fun j => hh_m (φ j)) (fun j => hk_m (φ j)) (fun j => hh_nn (φ j)) (fun j => hk_nn (φ j))
    (fun j => by simpa only [R.base, id_eq] using hfh_mem (φ j))
    (fun j => by simpa only [R.base, id_eq] using hgk_mem (φ j))
    (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
    (fun j => hw_ae (φ j)) (fun j => hz_ae (φ j)) (fun j => hnorm_sum (φ j))
    hweakW hweakZ
  simp only [R.base, id_eq] at hdef_id hcross_lim
  have hw_C_eq : ∀ j r, HlsLean.Stability.mazur e.p (1 + ((h₁ (φ j) r : ℝ) : ℂ)) - 1 = ((wf (φ j) r : ℝ) : ℂ) := fun j r => by
    have h1 : (1 : ℂ) + ((h₁ (φ j) r : ℝ) : ℂ) = (((1 + h₁ (φ j) r : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hh_nn (φ j) r), Complex.real_smul]
    push_cast
    have ha := hh_nn (φ j) r
    have hpow : (1 + h₁ (φ j) r) ^ (e.p / 2 - 1) * (1 + h₁ (φ j) r) = (1 + h₁ (φ j) r) ^ (e.p / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hp0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [wf]; rw [← hpow]; push_cast; rfl
  have hz_C_eq : ∀ j s, HlsLean.Stability.mazur e.r (1 + ((h₂ (φ j) s : ℝ) : ℂ)) - 1 = ((zf (φ j) s : ℝ) : ℂ) := fun j s => by
    have h1 : (1 : ℂ) + ((h₂ (φ j) s : ℝ) : ℂ) = (((1 + h₂ (φ j) s : ℝ)) : ℂ) := by push_cast; ring
    rw [h1]
    unfold HlsLean.Stability.mazur HlsLean.Stability.radial
    rw [Complex.norm_real, Real.norm_of_nonneg (hk_nn (φ j) s), Complex.real_smul]
    push_cast
    have ha := hk_nn (φ j) s
    have hpow : (1 + h₂ (φ j) s) ^ (e.r / 2 - 1) * (1 + h₂ (φ j) s) = (1 + h₂ (φ j) s) ^ (e.r / 2) := by
      rcases ha.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (half_pos hr0).ne']
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    dsimp only [zf]; rw [← hpow]; push_cast; rfl
  -- Weak lower semicontinuity: `‖W‖² ≤ α₁` and `‖Z‖² ≤ α₂`
  have hW_sq_eq : (∫ r, (W r) ^ 2 ∂D.μ) = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hZ_sq_eq : (∫ s, (Z s) ^ 2 ∂D.ν) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hW_le_α1 : ‖W‖ ^ 2 ≤ α₁ := by
    have hlim_in : Tendsto (fun j => ⟪(ε (φ j))⁻¹ • wL2 (φ j), W⟫) atTop (𝓝 (‖W‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using hweakW W
    have hlim_n : Tendsto (fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ * ‖W‖) atTop (𝓝 (Real.sqrt α₁ * ‖W‖)) := by
      have hsq : Tendsto (fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2) atTop (𝓝 α₁) := hα₁_lim
      have hsqrt := hsq.sqrt
      have heq : (fun j => Real.sqrt (‖(ε (φ j))⁻¹ • wL2 (φ j)‖ ^ 2)) = fun j => ‖(ε (φ j))⁻¹ • wL2 (φ j)‖ := by
        ext j; exact Real.sqrt_sq (norm_nonneg _)
      rw [heq] at hsqrt
      exact hsqrt.mul_const ‖W‖
    have hle : ‖W‖ ^ 2 ≤ Real.sqrt α₁ * ‖W‖ :=
      le_of_tendsto_of_tendsto hlim_in hlim_n (Eventually.of_forall fun j => real_inner_le_norm _ _)
    have hα1_nn : 0 ≤ α₁ := hα₁_mem.1
    rcases (norm_nonneg W).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]; exact hα1_nn
    · have h1 : ‖W‖ ≤ Real.sqrt α₁ := by nlinarith
      calc ‖W‖ ^ 2 ≤ (Real.sqrt α₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = α₁ := Real.sq_sqrt hα1_nn
  have hZ_le_α2 : ‖Z‖ ^ 2 ≤ α₂ := by
    have hlim_in : Tendsto (fun j => ⟪(ε (φ j))⁻¹ • zL2 (φ j), Z⟫) atTop (𝓝 (‖Z‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using hweakZ Z
    have hsq_Z : Tendsto (fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ ^ 2) atTop (𝓝 α₂) := by
      refine hmass2.congr fun j => ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
        hz_norm_sq (φ j), ← hzf_sq_eq (φ j), inv_mul_eq_div]
    have hlim_n : Tendsto (fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ * ‖Z‖) atTop (𝓝 (Real.sqrt α₂ * ‖Z‖)) := by
      have hsqrt := hsq_Z.sqrt
      have heq : (fun j => Real.sqrt (‖(ε (φ j))⁻¹ • zL2 (φ j)‖ ^ 2)) = fun j => ‖(ε (φ j))⁻¹ • zL2 (φ j)‖ := by
        ext j; exact Real.sqrt_sq (norm_nonneg _)
      rw [heq] at hsqrt
      exact hsqrt.mul_const ‖Z‖
    have hle : ‖Z‖ ^ 2 ≤ Real.sqrt α₂ * ‖Z‖ :=
      le_of_tendsto_of_tendsto hlim_in hlim_n (Eventually.of_forall fun j => real_inner_le_norm _ _)
    have hα2_nn : 0 ≤ α₂ := ge_of_tendsto hsq_Z (Eventually.of_forall fun _ => sq_nonneg _)
    rcases (norm_nonneg Z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]; exact hα2_nn
    · have h1 : ‖Z‖ ≤ Real.sqrt α₂ := by nlinarith
      calc ‖Z‖ ^ 2 ≤ (Real.sqrt α₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = α₂ := Real.sq_sqrt hα2_nn
  have hgap : kappaSigned e.p * (α₁ - ‖W‖ ^ 2) + dq e.p * ‖W‖ ^ 2 +
        (kappaSigned e.r * (α₂ - ‖Z‖ ^ 2) + dq e.r * ‖Z‖ ^ 2) -
        4 / (e.p * e.r) * ⟪W, D.C Z⟫ ≤ 0 := by
    by_contra! hgap
    obtain ⟨δ, hδ, hd⟩ := exists_between hgap
    have hslot1 := slot_relaxed_liminf_of_weak (μ := D.μ) (q := e.p) (κ := kappaSigned e.p) (α := α₁)
      hp_gt ((kappaSigned_le_kappa hp_gt).trans (kappa_le_dq hp_gt))
      ((kappaSigned_le_kappa hp_gt).trans (kappa_le_half hp_gt))
      (kappaSigned_mul_le_mazurCostC hp_gt)
      (h := fun j r => ((h₁ (φ j) r : ℝ) : ℂ)) (ε := fun j => ε (φ j))
      (W_re := (W : Space n → ℝ)) (W_im := fun _ => (0 : ℝ))
      (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
      (fun j => by
        simp_rw [hw_C_eq j]
        exact Complex.ofRealCLM.comp_memLp' (hwf_mem2 (φ j)))
      (fun j => by
        have h := (hdef_id j).1
        simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
      (by
        refine hmass1.congr fun j => ?_
        congr 1; refine integral_congr_ae (ae_of_all _ fun r => ?_)
        dsimp only; rw [hw_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      (Lp.memLp W) (memLp_const 0)
      (by
        have h := hweakW W
        rw [real_inner_self_eq_norm_sq] at h
        have hW_sq : ‖W‖ ^ 2 = ∫ r, (W r) ^ 2 ∂D.μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun r => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
        rw [hW_sq] at h
        refine h.congr fun j => ?_
        rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
        refine integral_congr_ae ((hw_ae (φ j)).mono fun r hr => ?_)
        dsimp only at hr ⊢
        rw [hw_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hr, div_eq_inv_mul, mul_comm (W r), mul_assoc])
      (by
        refine tendsto_const_nhds.congr fun j => ?_
        simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
      (show 0 < δ / 3 by positivity)
    have hslot2 := slot_relaxed_liminf_of_weak (μ := D.ν) (q := e.r) (κ := kappaSigned e.r) (α := α₂)
      hr_gt ((kappaSigned_le_kappa hr_gt).trans (kappa_le_dq hr_gt))
      ((kappaSigned_le_kappa hr_gt).trans (kappa_le_half hr_gt))
      (kappaSigned_mul_le_mazurCostC hr_gt)
      (h := fun j s => ((h₂ (φ j) s : ℝ) : ℂ)) (ε := fun j => ε (φ j))
      (W_re := (Z : Space n → ℝ)) (W_im := fun _ => (0 : ℝ))
      (fun j => hε_pos (φ j)) (hε_zero.comp hφ_mono.tendsto_atTop)
      (fun j => by
        simp_rw [hz_C_eq j]
        exact Complex.ofRealCLM.comp_memLp' (hzf_mem2 (φ j)))
      (fun j => by
        have h := (hdef_id j).2.1
        simpa only [Complex.ofReal_add, Complex.ofReal_one] using h)
      (by
        refine hmass2.congr fun j => ?_
        congr 1; refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only; rw [hz_C_eq j, Complex.norm_real, Real.norm_eq_abs, sq_abs])
      (Lp.memLp Z) (memLp_const 0)
      (by
        have h := hweakZ Z
        rw [real_inner_self_eq_norm_sq] at h
        have hZ_sq : ‖Z‖ ^ 2 = ∫ s, (Z s) ^ 2 ∂D.ν := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun s => by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
        rw [hZ_sq] at h
        refine h.congr fun j => ?_
        rw [inner_smul_left, L2.inner_def]; simp only [conj_trivial, ← integral_const_mul]
        refine integral_congr_ae ((hz_ae (φ j)).mono fun s hs => ?_)
        dsimp only at hs ⊢
        rw [hz_C_eq j, Complex.ofReal_re, RCLike.inner_apply, conj_trivial, hs, div_eq_inv_mul, mul_comm (Z s), mul_assoc])
      (by
        refine tendsto_const_nhds.congr fun j => ?_
        simp only [zero_pow two_ne_zero, integral_zero, mul_zero])
      (show 0 < δ / 3 by positivity)
    have hcross_ev : ∀ᶠ j in atTop,
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h₁ (φ j) y, fun y => F₀.2 y * h₂ (φ j) y)) /
          (ε (φ j)) ^ 2 ≤ (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 := by
      have h := hcross_lim.eventually (gt_mem_nhds (show (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ <
        (4 / (e.p * e.r)) * ⟪W, D.C Z⟫ + δ / 3 by linarith))
      exact h.mono fun _ hj => hj.le
    have hev := (hdef.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (sub_pos.mpr hd))
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (hslot1.and (hslot2.and (hcross_ev.and hev))).exists
    simp only [zero_pow two_ne_zero, integral_zero, add_zero, mul_zero, hW_sq_eq, hZ_sq_eq] at hj1 hj2
    have hdef_j : deficit e (z (φ j)) / (ε (φ j)) ^ 2 =
        (∫ r, mazurCostC e.p (1 + ((h₁ (φ j) r : ℝ) : ℂ)) ∂D.μ) / (ε (φ j)) ^ 2 +
        (∫ s, mazurCostC e.r (1 + ((h₂ (φ j) s : ℝ) : ℂ)) ∂D.ν) / (ε (φ j)) ^ 2 -
        ((sharpConst e)⁻¹ * e.pairing (fun y => F₀.1 y * h₁ (φ j) y, fun y => F₀.2 y * h₂ (φ j) y)) / (ε (φ j)) ^ 2 := by
      have h := (hdef_id j).2.2
      simp only [Complex.ofReal_add, Complex.ofReal_one] at h
      rw [h]; ring
    simp only [Function.comp_apply] at hj4
    linarith only [hj1, hj2, hj3, hj4, hdef_j]
  obtain ⟨hWa, hZb, heig, hlink⟩ := equality_case R hW_cen hW_le_α1 hZ_le_α2 hgap
  refine ⟨φ, W, Z, fun j => wL2 (φ j), fun j => zL2 (φ j), hφ_mono,
    fun j => ⟨?_, ?_⟩, strong_of_mass (hweakW W) ?_, strong_of_mass (hweakZ Z) ?_,
    by rw [hWa, hZb]; dsimp [α₂]; ring, heig, hlink⟩
  · filter_upwards [R.acU.ae_eq (hw_ae (φ j)), hrat1 (φ j)] with x hx hx'
    rw [hx]; dsimp only [wf]; rw [hx']
  · filter_upwards [R.acV.ae_eq (hz_ae (φ j)), hrat2 (φ j)] with x hx hx'
    rw [hx]; dsimp only [zf]; rw [hx']
  · rw [hWa]; exact hα₁_lim
  · rw [hZb]
    refine hmass2.congr fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ j)).le), mul_pow, inv_pow,
      hz_norm_sq (φ j), ← hzf_sq_eq (φ j), inv_mul_eq_div]

end Physical

/-! ## Simultaneous normalization modulo translations and dilations -/

namespace Physical
variable {n : ℕ} {e : Exponents n}

theorem orbit_of_extremal (ho : e.α ≤ 2) {F G : Pair n} (hF : e.extremal F)
    (hG : e.extremal G) : e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) F G := by
  obtain ⟨_, _, _, _, _, _, hu⟩ := unconditional_physical_uniqueness_all e ho
  exact orbit_trans e (orbit_symm e (hu _ hF)) (hu _ hG)

def shift (b : Space n) (z : Pair n) : Pair n :=
  (fun x => z.1 (x - b), fun y => z.2 (y - b))

theorem cost_shift (e : Exponents n) (b : Space n) (z w : Pair n) :
    cost e (shift b z) (shift b w) = cost e z w :=
  congrArg₂ (· + ·)
    (integral_sub_right_eq_self (fun x => ‖mazur e.p (z.1 x) - mazur e.p (w.1 x)‖ ^ 2) b)
    (integral_sub_right_eq_self (fun y => ‖mazur e.r (z.2 y) - mazur e.r (w.2 y)‖ ^ 2) b)

theorem pairing_shift (e : Exponents n) {b : Space n} (hb : 0 < e.β + e.γ → b = 0)
    (z : Pair n) : e.pairing (shift b z) = e.pairing z := by
  by_cases hw : 0 < e.β + e.γ
  · simp [hb hw, shift]
  have hβ : e.β = 0 := by linarith [e.admissible.left, e.admissible.right]
  have hγ : e.γ = 0 := by linarith [e.admissible.left, e.admissible.right]
  have hpot : ∀ x, e.potential e.β e.γ (shift b z).2 x = e.potential e.β e.γ z.2 (x - b) := by
    intro x
    unfold Exponents.potential
    rw [hβ, hγ, ← integral_sub_right_eq_self
      (fun y => OddReflection.riesz ((n : ℝ) - e.α) (x - b) y * ‖y‖ ^ (-(0 : ℝ)) * z.2 y) b]
    simp [shift, OddReflection.riesz]
  unfold Exponents.pairing
  simp_rw [hpot]
  exact integral_sub_right_eq_self (fun x => z.1 x * e.potential e.β e.γ z.2 x) b

theorem positive_shift (b : Space n) {z : Pair n} (hz : PositiveUnit e z) :
    PositiveUnit e (shift b z) := by
  have hm := measurePreserving_sub_right (volume : Measure (Space n)) b
  exact ⟨⟨hz.1.1.comp_measurePreserving hm, hz.1.2.1.comp_measurePreserving hm,
    (integral_sub_right_eq_self (fun x => |z.1 x| ^ e.p) b).trans hz.1.2.2.1,
    (integral_sub_right_eq_self (fun x => |z.2 x| ^ e.r) b).trans hz.1.2.2.2⟩,
    hm.quasiMeasurePreserving.ae hz.2⟩

theorem positive_dilate {ρ : ℝ} (hρ : 0 < ρ) {z : Pair n} (hz : PositiveUnit e z) :
    PositiveUnit e (dilatePair e ρ z) := by
  refine ⟨unitPair_dilate e hρ hz.1, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) hρ.ne').ae
    hz.2] with x hx
  exact ⟨mul_nonneg (Real.rpow_nonneg hρ.le _) hx.1, mul_nonneg (Real.rpow_nonneg hρ.le _) hx.2⟩

theorem extremal_shift {b : Space n} (hb : 0 < e.β + e.γ → b = 0)
    {z : Pair n} (hz : e.extremal z) : e.extremal (shift b z) := by
  have hs := positive_shift b (show PositiveUnit e z from ⟨hz.1, hz.2.1⟩)
  exact ⟨hs.1, hs.2, fun w hw => by rw [pairing_shift e hb]; exact hz.2.2 w hw⟩

theorem extremal_dilate {ρ : ℝ} (hρ : 0 < ρ) {z : Pair n} (hz : e.extremal z) :
    e.extremal (dilatePair e ρ z) := by
  have hs := positive_dilate hρ (show PositiveUnit e z from ⟨hz.1, hz.2.1⟩)
  exact ⟨hs.1, hs.2, fun w hw => by rw [pairing_dilate e hρ]; exact hz.2.2 w hw⟩

theorem lower_shift {b : Space n} (hb : 0 < e.β + e.γ → b = 0) (z : Pair n) :
    distanceSq e z ≤ distanceSq e (shift b z) := by
  refine (mazur_glb e (shift b z)).2 ?_
  rintro _ ⟨w, hw, rfl⟩
  have h' := extremal_shift (e := e) (b := -b) (fun h => by rw [hb h, neg_zero]) hw
  have hd : distanceSq e z ≤ cost e z (shift (-b) w) :=
    (mazur_glb e z).1 (mem_image_of_mem _ h')
  rw [← cost_shift e b, show shift b (shift (-b) w) = w by ext <;> simp [shift]] at hd
  exact hd

theorem cost_dilate (e : Exponents n) {ρ : ℝ} (hρ : 0 < ρ) (z F : Pair n) :
    cost e (dilatePair e ρ z) (dilatePair e ρ F) = cost e z F :=
  mazurCost_dilate e hρ z F

theorem normalize (ho : e.α ≤ 2) {F : Pair n} (hF : e.extremal F)
    {z : Pair n} (hz : PositiveUnit e z) (hd : 0 < distanceSq e z) :
    ∃ w : Pair n, PositiveUnit e w ∧ deficit e w = deficit e z ∧
      distanceSq e z ≤ distanceSq e w ∧ cost e w F ≤ 2 * distanceSq e z := by
  have hb : distanceSq e z < 2 * distanceSq e z := by linarith
  obtain ⟨_, ⟨G, hG, rfl⟩, hg⟩ := exists_lt_of_csInf_lt ((optimizers_ne e).image _) hb
  obtain ⟨ρ, hρ, b, hb, h₁, h₂⟩ := orbit_of_extremal ho hG hF
  let w := shift b (dilatePair e ρ z)
  let H := shift b (dilatePair e ρ G)
  refine ⟨w, positive_shift _ (positive_dilate hρ hz), by
    unfold deficit w
    rw [pairing_shift e hb, pairing_dilate e hρ],
    (distanceSq_dilate e hρ z).symm.le.trans (lower_shift hb _), ?_⟩
  have he : cost e w F = cost e w H := by
    apply congrArg₂ (· + ·)
    · exact integral_congr_ae (h₁.mono fun x hx => by dsimp [H, shift, dilatePair]; rw [hx])
    · exact integral_congr_ae (h₂.mono fun x hx => by dsimp [H, shift, dilatePair]; rw [hx])
  rw [he, cost_shift, cost_dilate e hρ]
  exact hg.le

end Physical

namespace Physical
open HlsLean.UnweightedCentering HlsLean.ComplexExt
variable {n : ℕ}

theorem congr_pairing (e : Exponents n) {f g : Pair n}
    (h : f.1 =ᵐ[volume] g.1) (k : f.2 =ᵐ[volume] g.2) :
    e.pairing f = e.pairing g := by
  refine integral_congr_ae (h.mono fun x hx => ?_)
  dsimp only [Exponents.potential]
  rw [hx]
  exact congrArg (fun t => g.1 x * (‖x‖ ^ (-e.β) * t))
    (integral_congr_ae (k.mono fun y hy => by dsimp only; rw [hy]))

theorem congr_extremal {e : Exponents n} {f g : Pair n} (hf : e.extremal f)
    (h : f.1 =ᵐ[volume] g.1) (k : f.2 =ᵐ[volume] g.2) : e.extremal g := by
  refine ⟨⟨hf.1.1.ae_eq h, hf.1.2.1.ae_eq k, ?_, ?_⟩, ?_, ?_⟩
  · refine (integral_congr_ae ?_).trans hf.1.2.2.1
    exact h.mono fun x hx => by dsimp; rw [hx]
  · refine (integral_congr_ae ?_).trans hf.1.2.2.2
    exact k.mono fun x hx => by dsimp; rw [hx]
  · filter_upwards [hf.2.1, h, k] with x hx h₁ h₂
    rwa [← h₁, ← h₂]
  · intro w hw; rw [← congr_pairing e h k]; exact hf.2.2 w hw

variable {E : Exponents n}

def profile (S : CenteredSolution E) : Pair n :=
  (fun x => S.mass ^ (-(1 / E.p)) * |S.U x| ^ E.P,
   fun y => S.mass ^ (-(1 / E.r)) * |S.V y| ^ E.Q)

theorem dilation_ae (S : CenteredSolution E) :
    ∀ᵐ x, S.dilationMode x = deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖) := by
  have hr : ∀ᵐ r ∂S.radMu,
      S.radDilation r = deriv S.uLog (Real.log r) / S.uLog (Real.log r) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving S.cylDilation S.mp_logU,
      S.mp_logU.quasiMeasurePreserving.ae S.cylDilation_spec.2.1] with r hr hs
    exact hr.trans hs
  have hm : MeasurePreserving norm S.probU S.radMu := ⟨measurable_norm, rfl⟩
  apply S.volume_ac_probU.ae_le
  filter_upwards [S.pullU_ae S.radDilation, hm.quasiMeasurePreserving.ae hr] with x hx he
  exact hx.trans he

def mode (S : CenteredSolution E) (a : ℝ) (d : Space n) (x : Space n) :=
  OddReflection.score S.U d x + a * (deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖))

variable {e : BareExponents n}

theorem identify (S : CenteredSolution e.toGlobal) (ho : e.α ≤ 2)
    (hv : ∀ h : Lp ℝ 2 S.probU, meanZero h → e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2)
    (W : Lp ℝ 2 S.probU) (hW : W ∈ S.linKer) :
    ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d := by
  have hbd : ∀ u : Riesz.L2 S.radMu, Riesz.Centered u →
      e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u hu
    have hc : meanZero (S.pullU u) := by
      unfold meanZero
      rw [integral_congr_ae (S.pullU_ae u),
        ← MeasureTheory.integral_map measurable_norm.aemeasurable (Lp.aestronglyMeasurable u)]
      exact hu
    have h := hv (S.pullU u) hc
    rw [← S.pullV_radOp_adj, S.pullV.norm_map, S.pullU.norm_map] at h
    exact h
  have hvar := MorseCompactness.radialData_second_variation (S.radialData ho)
      S.ids.P_pos S.ids.Q_pos hbd
  have hm := (MorseCompactness.extremizer_morse_exact (S.radialData ho) S.ids.P_pos
      S.ids.Q_pos e.PQ_gt_one hvar ⟨S.radDilation, S.radDilation_ne_zero,
        S.radDilation_eigen⟩).1
  by_cases hw : 0 < e.β + e.γ
  · rw [(weighted_nondegeneracy_concrete e.toGlobal hw ho S hm).2.1] at hW
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hW
    refine ⟨a, 0, fun _ => rfl, ?_⟩
    rw [← ha]
    filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode),
      dilation_ae S] with x hx hx'
    simp [mode, hx, hx', OddReflection.score]
  have hb : e.toGlobal.β = 0 := by change e.β = 0; linarith [e.hβ, e.hγ]
  have hg : e.toGlobal.γ = 0 := by change e.γ = 0; linarith [e.hβ, e.hγ]
  rw [(hls_nondegeneracy_concrete e.toGlobal hb hg ho S hm).2.1] at hW
  obtain ⟨⟨d,a⟩, ha⟩ := hW
  change S.transMode hb hg d + a • S.dilationMode = W at ha
  refine ⟨a, d, fun h => (hw h).elim, ?_⟩
  rw [← ha]
  filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_add (S.transMode hb hg d) (a • S.dilationMode)),
    S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode), dilation_ae S,
    S.volume_ac_probU.ae_eq (S.transMode_ae hb hg d)] with x hx h₁ h₂ h₃
  simp only [mode, hx, Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]

theorem exists_model (e : BareExponents n) (ho : e.α ≤ 2) :
    ∃ (S : CenteredSolution e.toGlobal) (D : DisplacementLaw e.toGlobal (Space n)),
      Regular D ∧ D.μ ≪ volume ∧ D.F = profile S ∧
      ∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
        ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d := by
  obtain ⟨S, f, g, hfg, hf, hg, hμ, hν, hj, hv⟩ := existsCentered e
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have h₁ : f =ᵐ[volume] (profile S).1 := by
    filter_upwards [hf, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [profile, abs_of_pos (S.regU.pos x hx')]; rfl)
  have h₂ : g =ᵐ[volume] (profile S).2 := by
    filter_upwards [hg, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [profile, abs_of_pos (S.regV.pos x hx')]; rfl)
  have he := congr_extremal (g := profile S) hfg h₁ h₂
  obtain ⟨_, hu, hw⟩ := bareExtremal_euler_equations e
    ((BareBridge.isBareExtremal_iff_global_extremal e _ _).mpr he)
  rw [BareBridge.sharpSWConstant_eq_global_sharp] at hu hw
  let D : DisplacementLaw e.toGlobal (Space n) := {
    ρ := id
    meas := measurable_id
    F := profile S
    ext := he
    measF := measurable_const.mul ((continuous_abs.measurable.comp S.regU.meas).pow_const _)
    measG := measurable_const.mul ((continuous_abs.measurable.comp S.regV.meas).pow_const _)
    nn := fun x => ⟨mul_nonneg (Real.rpow_nonneg S.mass_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _),
      mul_nonneg (Real.rpow_nonneg S.mass_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)⟩
    pos := fun x hx => ⟨mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regU.pos x hx).ne') _),
      mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regV.pos x hx).ne') _)⟩
    eul1 := hu
    eul2 := hw
    μ := S.probU
    ν := S.probV
    probμ := S.probU_prob
    probν := S.probV_prob
    C := S.fullOp
    compactC := fullCompact S
    left := fun w _ => by
      rw [hμ]
      exact integral_congr_ae (h₁.mono fun x hx => by dsimp only; rw [hx]; rfl)
    right := fun w _ => by
      rw [hν]
      exact integral_congr_ae (h₂.mono fun y hy => by dsimp only; rw [hy]; rfl)
    joint := by
      intro h k _ _ u v uh vk _ _
      rw [hj, optimizer_value hfg, mul_div_cancel₀ _ (sharpConst_pos _).ne']
      apply congr_pairing
      · filter_upwards [h₁, S.volume_ac_probU.ae_eq uh] with x hx hx'
        dsimp only [id_eq]; rw [hx, hx']
      · filter_upwards [h₂, S.volume_ac_probV.ae_eq vk] with y hy hy'
        dsimp only [id_eq]; rw [hy, hy']
  }
  refine ⟨S, D, ⟨rfl, S.volume_ac_probU, S.volume_ac_probV, hv, ?_⟩,
    S.probU_ac, rfl, fun W hW => identify S ho hv W (S.mem_linKer_iff.mpr hW)⟩
  intro W hW
  change (∫ x, S.fullOp ((S.fullOp†) W) x ∂S.probU) = 0
  rw [← inner_const_one, ← ContinuousLinearMap.adjoint_inner_right, full_col S,
    ContinuousLinearMap.adjoint_inner_left, full_row S, inner_const_one]
  exact hW

end Physical

/-! ## Realizing all zero modes by exact optimizers -/
namespace Physical
open HlsLean.UnweightedCentering
variable {n : ℕ} {e : Exponents n}

def curve (e : Exponents n) (F : Pair n) (a : ℝ) (d : Space n) (t : ℝ) :=
  shift (t • d) (dilatePair e (Real.exp (a*t)) F)

theorem curve_zero (e : Exponents n) (F : Pair n) (a : ℝ) (d : Space n) :
    curve e F a d 0 = F := by ext <;> simp [curve, shift, dilatePair]

theorem curve_ext {F : Pair n} (hF : e.extremal F)
    {d : Space n} (hd : 0 < e.β + e.γ → d = 0) (a t : ℝ) :
    e.extremal (curve e F a d t) :=
  extremal_shift (fun h => by rw [hd h, smul_zero]) (extremal_dilate (Real.exp_pos _) hF)

theorem diffU (S : CenteredSolution e) {x : Space n} (hx : x ≠ 0) :
    DifferentiableAt ℝ S.U x := by
  have hr := norm_pos_iff.mpr hx
  have hg := (S.uRad_contDiffOn.differentiableOn one_ne_zero _ hr).differentiableAt
    (isOpen_Ioi.mem_nhds hr)
  refine (hg.comp x ((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact S.uRad_eq hy

theorem mode_formula (S : CenteredSolution e) (a : ℝ) (d : Space n)
    {x : Space n} (hx : x ≠ 0) :
    mode S a d x = (a * e.a * S.U x + fderiv ℝ S.U x (a • x - d)) / S.U x := by
  let L := fderiv ℝ S.U x
  have hU : HasFDerivAt S.U L x := (diffU S hx).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hl : HasDerivAt (fun t : ℝ => S.U (x + t • d)) (L d) 0 :=
    (show HasFDerivAt S.U L (x + (0 : ℝ) • d) by simpa using hU).comp_hasDerivAt 0 hd
  have hv : HasDerivAt (fun t : ℝ => Real.exp t • x) x 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const x
  have hV : HasDerivAt (fun t : ℝ => S.U (Real.exp t • x)) (L x) 0 :=
    (show HasFDerivAt S.U L (Real.exp 0 • x) by simpa using hU).comp_hasDerivAt 0 hv
  let r := Real.log ‖x‖
  have he : ∀ t : ℝ, S.uLog (t+r) = Real.exp (e.a * (t+r)) * S.U (Real.exp t • x) := by
    intro t
    unfold CenteredSolution.uLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    congr 1
    apply S.physU.2.1.1
    rw [norm_smul, norm_smul, S.pole_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, mul_one, Real.exp_log (norm_pos_iff.mpr hx)]
  have hD := ((((hasDerivAt_id' (0 : ℝ)).add_const r).const_mul e.a).exp).mul hV
  simp only [zero_add, mul_one, Real.exp_zero, one_smul] at hD
  have hfun : ((fun t => Real.exp (e.a * (t+r))) * fun t => S.U (Real.exp t • x)) =
      fun t => S.uLog (t+r) := funext fun t => (he t).symm
  rw [hfun] at hD
  have hD' : HasDerivAt (fun t => S.uLog (t+r)) (deriv S.uLog r) 0 := by
    have hu := (S.uLog_contDiff.differentiable one_ne_zero (0+r)).hasDerivAt
    simpa only [Function.comp_def, zero_add, mul_one] using hu.comp 0 ((hasDerivAt_id' 0).add_const r)
  have hderiv := hD'.unique hD
  have he0 := he 0
  simp only [zero_add, Real.exp_zero, one_smul] at he0
  have hpos := S.regU.pos x hx
  unfold mode OddReflection.score
  rw [hl.deriv, hderiv, he0, map_sub, map_smul, smul_eq_mul]
  dsimp only [L]
  field_simp [hpos.ne', (Real.exp_pos _).ne']
  ring

theorem curve_deriv (S : CenteredSolution e) (a : ℝ) (d : Space n)
    {x : Space n} (hx : x ≠ 0) :
    HasDerivAt (fun t => ((curve e (profile S) a d t).1 x / (profile S).1 x) ^ (e.p / 2))
      ((e.P + 1) / 2 * mode S a d x) 0 := by
  let X : ℝ → Space n := fun t => Real.exp (a*t) • (x - t • d)
  have hX0 : X 0 = x := by simp [X]
  have hX : HasDerivAt X (a • x - d) 0 := by
    have h₁ := ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
    have h₂ := ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_sub x
    have h := h₁.smul h₂
    simp only [mul_zero, Real.exp_zero, zero_smul, mul_one, one_mul, one_smul, sub_zero,
      show -d + a • x = a • x - d by abel] at h
    exact h
  have hU := (show HasFDerivAt S.U (fderiv ℝ S.U x) (X 0) by
    rw [hX0]; exact (diffU S hx).hasFDerivAt).comp_hasDerivAt 0 hX
  let A : ℝ → ℝ := fun t => Real.exp (e.a * (a*t)) * S.U (X t) / S.U x
  have hu := S.regU.pos x hx
  have hA0 : A 0 = 1 := by simp [A, hX0, hu.ne']
  have hA : HasDerivAt A (mode S a d x) 0 := by
    rw [mode_formula S a d hx]
    have h₁ := (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_mul e.a).exp
    simpa only [A, Function.comp_def, mul_zero, Real.exp_zero, hX0, mul_one, one_mul,
      mul_comm e.a a] using! (h₁.mul hU).div_const (S.U x)
  have hpow := hA.rpow_const (p := (e.P + 1) / 2) (Or.inl (by rw [hA0]; exact one_ne_zero))
  rw [hA0, Real.one_rpow, mul_one, mul_comm (mode S a d x)] at hpow
  refine hpow.congr_of_eventuallyEq ?_
  have hpos : 0 < S.U (X 0) := hX0.symm ▸ hu
  filter_upwards [hU.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
  change 0 < S.U (X t) at ht
  have hp := p_pos e
  have hpm := sub_pos.mpr (p_gt_one e)
  have hPp : e.P * e.p = e.P + 1 := by unfold Exponents.P; field_simp [hpm.ne']; ring
  have hPa : e.a * e.P = (n : ℝ) / e.p := by
    unfold Exponents.a
    have hP : 0 < e.P := (Riesz.steinWeiss e.admissible).P_pos
    rw [← hPp]; field_simp [hp.ne', hP.ne']
  have hscale : Real.exp (a*t) ^ ((n : ℝ) / e.p) = Real.exp (e.a * (a*t)) ^ e.P := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← hPa]; congr 1; ring
  let m := S.mass ^ (-(1 / e.p))
  have hm : 0 < m := Real.rpow_pos_of_pos S.mass_pos _
  change (Real.exp (a*t) ^ ((n : ℝ) / e.p) * (m * |S.U (X t)| ^ e.P) /
    (m * |S.U x| ^ e.P)) ^ (e.p / 2) = A t ^ ((e.P+1)/2)
  rw [abs_of_pos hu, abs_of_pos ht, hscale, mul_left_comm, mul_div_mul_left _ _ hm.ne',
    ← Real.mul_rpow (Real.exp_pos _).le ht.le,
    ← Real.div_rpow (mul_pos (Real.exp_pos _) ht).le hu.le,
    ← Real.rpow_mul (div_pos (mul_pos (Real.exp_pos _) ht) hu).le, ← mul_div_assoc, hPp]

end Physical

namespace Physical
open HlsLean.UnweightedCentering
variable {n : ℕ} {e : Exponents n}

theorem min_ineq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    |a-b| ^ p ≤ ‖a‖ ^ p + ‖b‖ ^ p - 2 * min (‖a‖ ^ p) (‖b‖ ^ p) := by
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rcases le_total a b with h|h
  · have h₁ := Real.add_rpow_le_rpow_add ha (sub_nonneg.mpr h) hp.le
    rw [add_sub_cancel] at h₁
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [min_le_left (a ^ p) (b ^ p)]
  · have h₁ := Real.add_rpow_le_rpow_add hb (sub_nonneg.mpr h) hp.le
    rw [add_sub_cancel] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [min_le_right (a ^ p) (b ^ p)]

theorem scheffe {p : ℝ} (hp : 1 < p) {u : ℕ → Space n → ℝ} {v : Space n → ℝ}
    (hu : ∀ i, UnitLp volume p (u i)) (hv : UnitLp volume p v)
    (hu₀ : ∀ i, ∀ᵐ x, 0 ≤ u i x) (hv₀ : ∀ᵐ x, 0 ≤ v x)
    (h : ∀ᵐ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    Tendsto (fun i => mazurDistSq volume p (u i) v) atTop (𝓝 0) := by
  have hp₀ := zero_lt_one.trans hp
  apply mazur_tendsto hp hu (fun _ => hv)
  let w : ℕ → Space n → ℝ := fun i x => min (‖u i x‖ ^ p) (‖v x‖ ^ p)
  have hi := moment_int hp₀ hv.1
  have hj := fun i => moment_int hp₀ (hu i).1
  have hw : ∀ i, Integrable (w i) volume := fun i => (hj i).inf hi
  have ht : Tendsto (fun i => ∫ x, w i x) atTop (𝓝 1) := by
    rw [← hv.2]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖ ^ p)
      (fun i => (hw i).1) hi (fun i => ae_of_all _ fun x => ?_) (h.mono fun x hx => ?_)
    · rw [Real.norm_of_nonneg (show 0 ≤ w i x from le_min
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact min_le_right _ _
    · have h₁ := hx.norm.rpow_const (p := p) (.inr hp₀.le)
      simpa only [min_self] using h₁.min (tendsto_const_nhds (x := ‖v x‖ ^ p))
  have hlim : Tendsto (fun i => (1:ℝ) + 1 - 2 * ∫ x, w i x) atTop (𝓝 0) := by
    simpa only [show (1:ℝ)+1-2*1 = 0 by norm_num] using (tendsto_const_nhds (x := (1:ℝ)+1)).sub (ht.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun i => ?_)
  have hdom := ((hj i).add hi).sub ((hw i).const_mul 2)
  have hf : Integrable (fun x => |u i x - v x| ^ p) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using moment_int hp₀ ((hu i).1.sub hv.1)
  refine (integral_mono_ae hf hdom ?_).trans_eq ?_
  · filter_upwards [hu₀ i, hv₀] with x hx hy
    exact min_ineq hx hy hp
  · simp only [Pi.sub_apply]
    rw [integral_sub ((hj i).add hi) ((hw i).const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (hj i) hi,
      integral_const_mul]
    exact congrArg (fun r => r - 2 * ∫ x, w i x) (congrArg₂ (· + ·) (hu i).2 hv.2)

theorem curve_small (S : CenteredSolution e) (hF : e.extremal (profile S))
    {d : Space n} (hd : 0 < e.β + e.γ → d = 0) (a : ℝ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => cost e (curve e (profile S) a d (ε i)) (profile S)) atTop (𝓝 0) := by
  have := S.neZero
  let z := curve e (profile S) a d
  have hz : ∀ i, e.extremal (z (ε i)) := fun i => curve_ext hF hd a _
  have harg (x : Space n) :
      Tendsto (fun i => Real.exp (a * ε i) • (x - ε i • d)) atTop (𝓝 x) := by
    simpa using (hε.const_mul a).rexp.smul (tendsto_const_nhds (x := x) |>.sub
      (hε.smul (tendsto_const_nhds (x := d))))
  have hscale (b : ℝ) : Tendsto (fun i => Real.exp (a * ε i) ^ b) atTop (𝓝 1) := by
    simpa using (hε.const_mul a).rexp.rpow_const (p := b) (Or.inl (Real.exp_pos _).ne')
  have h₁ : Tendsto (fun i => mazurDistSq volume e.p (z (ε i)).1 (profile S).1) atTop (𝓝 0) := by
    refine scheffe (p_gt_one e) (fun i => (unit_slots (hz i).1).1) (unit_slots hF.1).1
      (fun i => (hz i).2.1.mono fun _ h => h.1) (hF.2.1.mono fun _ h => h.1) ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with x hx
    have hm := ((S.regU.cont x hx).tendsto.comp (harg x)).abs.rpow_const
      (p := e.P) (Or.inr S.ids.P_pos.le)
    simpa only [one_mul] using! (hscale ((n : ℝ) / e.p)).mul
      (hm.const_mul (S.mass ^ (-(1 / e.p))))
  have h₂ : Tendsto (fun i => mazurDistSq volume e.r (z (ε i)).2 (profile S).2) atTop (𝓝 0) := by
    refine scheffe (r_gt_one e) (fun i => (unit_slots (hz i).1).2) (unit_slots hF.1).2
      (fun i => (hz i).2.1.mono fun _ h => h.2) (hF.2.1.mono fun _ h => h.2) ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with x hx
    have hm := ((S.regV.cont x hx).tendsto.comp (harg x)).abs.rpow_const
      (p := e.Q) (Or.inr S.ids.Q_pos.le)
    simpa only [one_mul] using! (hscale ((n : ℝ) / e.r)).mul
      (hm.const_mul (S.mass ^ (-(1 / e.r))))
  simpa only [add_zero] using! h₁.add h₂

end Physical

namespace Physical
variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

theorem slot_distance {μ : Measure (Space n)} {p : ℝ} (hp : 0 < p)
    (hac : (volume : Measure (Space n)) ≪ μ) {F : Space n → ℝ} (hF : ∀ᵐ x, 0 < F x)
    (hlift : ∀ g : Space n → ℝ, Measurable g →
      (∫ x, g x * F x ^ p) = ∫ x, g x ∂μ)
    {f g : Space n → ℝ} (hf : ∀ᵐ x, 0 ≤ f x) (hg : ∀ᵐ x, 0 ≤ g x)
    {u v : Lp ℝ 2 μ} (hu : ∀ᵐ x, u x = (f x / F x) ^ (p/2) - 1)
    (hv : ∀ᵐ x, v x = (g x / F x) ^ (p/2) - 1) :
    mazurDistSq volume p f g = ‖u - v‖ ^ 2 := by
  let w := u - v
  have hm := (Lp.memLp w).aemeasurable
  have hsq : ‖u - v‖ ^ 2 = ∫ x, (hm.mk w x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hm.ae_eq_mk.mono fun x hx => by
      change ⟪w x, w x⟫ = _
      rw [hx]; simp [sq])
  rw [hsq, ← hlift _ (hm.measurable_mk.pow_const 2)]
  refine integral_congr_ae ?_
  filter_upwards [hF, hf, hg, hu, hv, hac.ae_eq hm.ae_eq_mk, hac.ae_eq (Lp.coeFn_sub u v)]
    with x hF' h₁ h₂ h₃ h₄ h₅ h₆
  change (u - v) x = hm.mk w x at h₅
  simp only [← h₅, h₆, Pi.sub_apply, h₃, h₄, mazur_nonnegative h₁ hp,
    mazur_nonnegative h₂ hp, Real.norm_eq_abs, sq_abs, Real.div_rpow h₁ hF'.le,
    Real.div_rpow h₂ hF'.le]
  have hpw : (F x ^ (p/2)) ^ 2 = F x ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hF'.le, div_mul_cancel₀ _ two_ne_zero]
  rw [← hpw]
  field_simp [(Real.rpow_pos_of_pos hF' (p/2)).ne']
  ring

theorem scaled_distance (R : Regular D) {f g : Pair n}
    (hf : PositiveUnit e f) (hg : PositiveUnit e g)
    {u u' : Lp ℝ 2 D.μ} {v v' : Lp ℝ 2 D.ν}
    (hu : Represents D f u v) (hv : Represents D g u' v') (t : ℝ) :
    cost e f g / t ^ 2 = ‖t⁻¹ • u - t⁻¹ • u'‖ ^ 2 + ‖t⁻¹ • v - t⁻¹ • v'‖ ^ 2 := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h₁ := D.left
  have h₂ := D.right
  simp only [R.base, id_eq] at h₁ h₂
  have hF := (volume.ae_ne (0 : Space n)).mono (fun x hx => D.pos x hx)
  unfold cost mazurCost
  rw [slot_distance (p_pos e) R.acU (hF.mono fun _ h => h.1) h₁
        (hf.2.mono fun _ h => h.1) (hg.2.mono fun _ h => h.1) hu.1 hv.1,
      slot_distance (r_pos e) R.acV (hF.mono fun _ h => h.2) h₂
        (hf.2.mono fun _ h => h.2) (hg.2.mono fun _ h => h.2) hu.2 hv.2,
      ← smul_sub, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_pow, add_div, inv_mul_eq_div, inv_mul_eq_div]

/-- Strong convergence identifies the derivative on any common scale by a.e. convergence. -/
theorem recover {μ : Measure (Space n)} (hac : μ ≪ volume)
    {u : ℕ → Lp ℝ 2 μ} {W W' : Lp ℝ 2 μ} {ε η : ℕ → ℝ} (hε : ∀ i, 0 < ε i)
    (hpt : ∀ᵐ x, Tendsto (fun i => (ε i)⁻¹ * u i x) atTop (𝓝 (W x)))
    (hs : Tendsto (fun i => (η i)⁻¹ • u i) atTop (𝓝 W'))
    {r : ℝ} (hr : Tendsto (fun i => ε i / η i) atTop (𝓝 r)) :
    W' = r • W := by
  obtain ⟨φ, hφ, hφ'⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [hφ', hac.ae_le hpt, Lp.coeFn_smul r W, ae_all_iff.mpr
    (fun i => Lp.coeFn_smul (η i)⁻¹ (u i))] with x hx hx' hW hu
  rw [hW, Pi.smul_apply, smul_eq_mul]
  refine tendsto_nhds_unique hx (((hr.mul hx').comp hφ.tendsto_atTop).congr fun i => ?_)
  simp only [Function.comp_apply, hu, Pi.smul_apply, smul_eq_mul]
  field_simp [(hε (φ i)).ne']

end Physical

namespace Physical
open HlsLean.UnweightedCentering
variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

def Tangent (D : DisplacementLaw e (Space n)) : Prop :=
  ∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
    ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
      ∃ y : ℕ → Pair n, (∀ i, e.extremal (y i)) ∧
        Tendsto (fun i => cost e (y i) D.F) atTop (𝓝 0) ∧
        ∀ᵐ x, Tendsto (fun i => (ε i)⁻¹ * (((y i).1 x / D.F.1 x) ^ (e.p/2) - 1))
          atTop (𝓝 (W x))

theorem tangent_of_modes (S : CenteredSolution e) (hF : D.F = profile S)
    (hm : ∀ W : Lp ℝ 2 D.μ, W = (e.P * e.Q) • D.C ((D.C†) W) →
      ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d)
    (R : Regular D) : Tangent D := by
  intro W hW ε he hε
  let b := 2 / (e.P + 1)
  have hker : b • W = (e.P * e.Q) • D.C ((D.C†) (b • W)) := by
    rw [map_smul, map_smul, smul_comm (e.P * e.Q) b, ← hW]
  obtain ⟨a, d, hd, hmode⟩ := hm _ hker
  have hext : e.extremal (profile S) := hF ▸ D.ext
  rw [hF]
  refine ⟨fun i => curve e (profile S) a d (ε i), fun i => curve_ext hext hd a _,
    curve_small S hext hd a hε, ?_⟩
  have := S.neZero
  filter_upwards [hmode, R.acU.ae_eq (Lp.coeFn_smul b W), volume.ae_ne (0 : Space n)]
    with x hx hx' hx0
  have hder := (curve_deriv S a d hx0).tendsto_slope_zero
  have hpf : 0 < (profile S).1 x :=
    mul_pos (Real.rpow_pos_of_pos S.mass_pos _) (Real.rpow_pos_of_pos
      (abs_pos.mpr (S.regU.pos x hx0).ne') _)
  have hscale : (e.P + 1) / 2 * mode S a d x = W x := by
    have hp : 0 < e.P := (Riesz.steinWeiss e.admissible).P_pos
    rw [← hx, hx', Pi.smul_apply, smul_eq_mul]
    unfold b
    field_simp [(add_pos hp zero_lt_one).ne']
  have hne : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε, Eventually.of_forall fun i => (he i).ne'⟩
  simpa only [Function.comp_def, zero_add, curve_zero, div_self hpf.ne', Real.one_rpow,
    smul_eq_mul, hscale] using hder.comp hne

end Physical

/-! ## Local stability for arbitrary nonnegative pairs -/
namespace Physical
variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

theorem cost_nonneg (e : Exponents n) (z w : Pair n) : 0 ≤ cost e z w :=
  add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _)

theorem cost_lower {w : Pair n} (hw : e.extremal w) (z : Pair n) :
    distanceSq e z ≤ cost e z w := (mazur_glb e z).1 (mem_image_of_mem _ hw)

/-- Use a second application of the compactness lemma on the optimizer curve.
The scale is allowed to grow if the curve moves faster than its parameter.
The limiting mass identity then rules out a vanishing parameter ratio. -/
theorem no_escape (R : Regular D) (hac : D.μ ≪ volume) (htan : Tangent D)
    {z : ℕ → Pair n} (hz : ∀ j, PositiveUnit e (z j))
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ j, ε j ^ 2 ≤ 2 * distanceSq e (z j))
    {W : Lp ℝ 2 D.μ} {Z : Lp ℝ 2 D.ν}
    {u : ℕ → Lp ℝ 2 D.μ} {v : ℕ → Lp ℝ 2 D.ν}
    (huv : ∀ j, Represents D (z j) (u j) (v j))
    (hu : Tendsto (fun j => (ε j)⁻¹ • u j) atTop (𝓝 W))
    (hv : Tendsto (fun j => (ε j)⁻¹ • v j) atTop (𝓝 Z))
    (hW : W = (e.P * e.Q) • D.C ((D.C†) W))
    (hZ : Z = (e.r * e.Q / e.p) • (D.C†) W) : False := by
  obtain ⟨y, hy, hsmall, hpt⟩ := htan W hW ε he hε
  let η := fun i => ε i + Real.sqrt (cost e (y i) D.F)
  have hη : ∀ i, 0 < η i := fun i => add_pos_of_pos_of_nonneg (he i) (Real.sqrt_nonneg _)
  have hη₀ : Tendsto η atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, add_zero] using hε.add hsmall.sqrt
  have hratio : ∀ i, ε i / η i ∈ Icc (0:ℝ) 1 := fun i =>
    ⟨(div_pos (he i) (hη i)).le, (div_le_one (hη i)).mpr
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩
  obtain ⟨r, _, φ, hφ, hr⟩ := isCompact_Icc.tendsto_subseq hratio
  have hcost : ∀ i, cost e (y i) D.F ≤ η i ^ 2 := fun i => by
    have hle : Real.sqrt (cost e (y i) D.F) ≤ η i := le_add_of_nonneg_left (he i).le
    exact (Real.sq_sqrt (cost_nonneg e (y i) D.F)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle _)
  have hmass : Tendsto (fun i => cost e (y (φ i)) D.F / η (φ i) ^ 2) atTop
      (𝓝 ((1-r)^2)) := by
    refine ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hr).pow 2).congr fun i => ?_
    change (1 - ε (φ i) / η (φ i)) ^ 2 = _
    rw [← div_self (hη (φ i)).ne', ← sub_div, div_pow]
    simp only [η, add_sub_cancel_left, Real.sq_sqrt (cost_nonneg _ _ _)]
  have hdef : Tendsto (fun i => deficit e (y (φ i)) / η (φ i) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [deficit, optimizer_value (hy (φ i)), abs_of_pos (sharpConst_pos _),
      div_self (sharpConst_pos e).ne', sub_self, zero_div]
  obtain ⟨ψ, W', Z', u', v', hψ, hrep, hu', hv', hmass', _, hZ'⟩ :=
    flat R (z := fun i => y (φ i)) (fun i => ⟨(hy _).1, (hy _).2.1⟩)
      (ε := fun i => η (φ i)) (fun i => hη _) (hη₀.comp hφ.tendsto_atTop)
      (fun i => hcost _) hmass hdef
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hψ
  have hrs : Tendsto (fun i => ε (τ i) / η (τ i)) atTop (𝓝 r) := hr.comp hψ.tendsto_atTop
  have hW' : W' = r • W := by
    refine recover hac (ε := fun i => ε (τ i)) (η := fun i => η (τ i))
      (u := u') (fun i => he _) ?_ hu' hrs
    filter_upwards [hpt, ae_all_iff.mpr (fun i => (hrep i).1)] with x hx hx'
    refine (hx.comp hτ.tendsto_atTop).congr fun i => ?_
    rw [hx' i]; rfl
  have hZr : Z' = r • Z := by
    rw [hZ', hW', hZ, map_smul, smul_comm]
  have hr0 : r ≠ 0 := by
    intro h
    simp [hW', hZr, h] at hmass'
  have aux {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : H}
      {w : ℕ → H} (hw : Tendsto (fun i => (ε i)⁻¹ • w i) atTop (𝓝 A)) :
      Tendsto (fun i => (η (τ i))⁻¹ • w (τ i)) atTop (𝓝 (r • A)) := by
    refine (hrs.smul (hw.comp hτ.tendsto_atTop)).congr fun i => ?_
    simp only [Function.comp_apply, smul_smul]
    rw [show ε (τ i) / η (τ i) * (ε (τ i))⁻¹ = (η (τ i))⁻¹ by
      field_simp [(he (τ i)).ne', (hη (τ i)).ne']]
  have hl : Tendsto (fun i => cost e (z (τ i)) (y (τ i)) / η (τ i) ^ 2)
      atTop (𝓝 0) := by
    rw [hW'] at hu'
    rw [hZr] at hv'
    have hh := (((aux hu).sub hu').norm.pow 2).add (((aux hv).sub hv').norm.pow 2)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hh
    refine hh.congr fun i => ?_
    exact (scaled_distance R (hz (τ i)) ⟨(hy (τ i)).1, (hy (τ i)).2.1⟩
      (huv (τ i)) (hrep i) _).symm
  have hle : r ^ 2 ≤ 2 * 0 := by
    refine le_of_tendsto_of_tendsto (hrs.pow 2) (hl.const_mul 2) (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hd _).trans
      (mul_le_mul_of_nonneg_left (cost_lower (hy _) _) zero_le_two)) (sq_nonneg _)
  exact (sq_pos_of_ne_zero hr0).not_ge (by linarith)

end Physical

namespace Physical
variable {n : ℕ} {e : Exponents n} {D : DisplacementLaw e (Space n)}

theorem local_of_tangent (ho : e.α ≤ 2) (R : Regular D)
    (hac : D.μ ≪ volume) (htan : Tangent D) : LocalLower e {z | PositiveUnit e z} := by
  by_contra hn
  unfold LocalLower at hn
  push Not at hn
  let δ : ℕ → ℝ := fun i => 1 / ((i:ℝ) + 1)
  have hp : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ i, ∃ z : Pair n, PositiveUnit e z ∧ 0 < cost e z D.F ∧
      cost e z D.F ≤ 2 * δ i ∧ cost e z D.F ≤ 2 * distanceSq e z ∧
      deficit e z ≤ δ i * cost e z D.F := by
    intro i
    obtain ⟨w, hw, hw₁, hw₂⟩ := hn (δ i) (hp i) (δ i) (hp i)
    change PositiveUnit e w at hw
    have hd : 0 < distanceSq e w :=
      pos_of_mul_pos_right (((physical_bounds hw.1).1.1).trans_lt hw₂) (hp i).le
    obtain ⟨z, hz, hdef, hdw, hc⟩ := normalize ho D.ext hw hd
    have hle := hdw.trans (cost_lower D.ext z)
    exact ⟨z, hz, hd.trans_le hle, hc.trans (by gcongr), hc.trans (by gcongr),
      hdef.le.trans (hw₂.le.trans (mul_le_mul_of_nonneg_left hle (hp i).le))⟩
  choose z hz hc hδc hd hf using hex
  let ε : ℕ → ℝ := fun i => Real.sqrt (cost e (z i) D.F)
  have he : ∀ i, 0 < ε i := fun i => Real.sqrt_pos.mpr (hc i)
  have heq : ∀ i, ε i ^ 2 = cost e (z i) D.F := fun i => Real.sq_sqrt (hc i).le
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hb : Tendsto (fun i => 2 * δ i) atTop (𝓝 0) := by simpa using hδ.const_mul 2
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun i => (hc i).le) hδc
    simpa only [Real.sqrt_zero] using ht.sqrt
  have hm : Tendsto (fun i => cost e (z i) D.F / ε i ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun i => by rw [heq, div_self (hc i).ne']
  have hdef : Tendsto (fun i => deficit e (z i) / ε i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun i =>
      div_nonneg (physical_bounds (hz i).1).1.1 (sq_nonneg _)) (fun i => ?_)
    rw [heq]; exact (div_le_iff₀ (hc i)).mpr (hf i)
  obtain ⟨φ, W, Z, u, v, hφ, huv, hu, hv, _, hW, hZ⟩ :=
    flat R hz he hε (fun i => (heq i).ge) hm hdef
  exact no_escape R hac htan (z := z ∘ φ) (ε := ε ∘ φ)
    (fun i => hz _) (fun i => he _) (hε.comp hφ.tendsto_atTop)
    (fun i => (heq (φ i)).le.trans (hd _)) huv hu hv hW hZ

theorem local_lower (e : BareExponents n) (ho : IsLowOrder e) :
    LocalLower e.toGlobal {z | PositiveUnit e.toGlobal z} := by
  obtain ⟨S, D, R, hac, hF, hm⟩ := exists_model e ho
  exact local_of_tangent ho R hac (tangent_of_modes S hF hm R)

end Physical

/-! ## Theorem 4 on the bare interface

Both distances take the infimum over pairs of extremizers. Thus the two slots
use the same spatial symmetries. The signs or phases are independent.
-/

/-- Global two-slot stability for all nonnegative unit pairs, including the
quadratic upper bound and the sharp exponents in the power distance. -/
theorem bare_two_slot_global_stability_nonneg {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
        c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
        bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g ∧
        c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨c, hc, hc', hglob⟩ := global_of_local (Physical.local_lower e ho)
  refine ⟨c, c / max (comparison 2 e.toGlobal.p) (comparison 2 e.toGlobal.r), hc, hc',
    fun f g hfm hgm hfn hgn hf hg => ?_⟩
  have hz : PositiveUnit e.toGlobal (f, g) :=
    ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfn, hgn⟩, hf.and hg⟩
  have h := hglob (f, g) hz
  rw [← bianchiEgnellDeficit_eq_smooth e f g, ← bareMazurDistSq_eq_smooth e f g,
    ← bareLpPowerDist_eq_smooth e f g] at h
  exact h

private theorem unique_orbit {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e)
    (F G H K : EuclideanSpace ℝ (Fin n) → ℝ) (ha : IsBareExtremal e F G)
    (hb : IsBareExtremal e H K) : SameNormalizedOrbit e F G H K :=
  (sameNormalizedOrbit_iff_global_orbit e F G H K).mpr
    (Physical.orbit_of_extremal (e := e.toGlobal) ho
      ((isBareExtremal_iff_global_extremal e F G).mp ha)
      ((isBareExtremal_iff_global_extremal e H K).mp hb))

/-- Signed real pairs. The two independent signs act on a single extremizing pair. -/
theorem bare_two_slot_global_stability_real {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        let M := fun p x : ℝ => ‖x‖ ^ (p/2-1) • x
        c * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
          IsBareExtremal e F G ∧ u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
          d = (∫ x, ‖M e.p (f x) - M e.p (u * F x)‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (v * G y)‖ ^ 2)} ≤ bianchiEgnellDeficit e f g ∧
        c' * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
          IsBareExtremal e F G ∧ u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
          d = ((∫ x, ‖f x - u * F x‖ ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
              ((∫ y, ‖g y - v * G y‖ ^ e.q) ^ (1 / e.q)) ^ max 2 e.q} ≤
            bianchiEgnellDeficit e f g := by
  obtain ⟨F, G, hFG, _, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨_, _, hc, _, h⟩ := bare_two_slot_global_stability_nonneg e ho
  obtain ⟨a, ha, b, hb, hfg⟩ := ComplexExt.real_bianchi_egnell_of_nonneg e
    ⟨F, G, hFG⟩ (unique_orbit e ho) hc
    (fun f g hf hg h₁ h₂ h₃ h₄ => (h f g hf hg h₃ h₄ h₁ h₂).1)
  exact ⟨a, b, ha, hb, hfg⟩

/-- Complex bilinear stability, modulo two independent constant unit phases. -/
theorem bare_two_slot_global_stability_complex {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℂ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        let M := fun (p : ℝ) (x : ℂ) => ‖x‖ ^ (p/2-1) • x
        let δ := 1 - ‖∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ /
            (sharpSWConstant e).toReal
        c * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = (∫ x, ‖M e.p (f x) - M e.p (u * (F x : ℂ))‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (v * (G y : ℂ))‖ ^ 2)} ≤ δ ∧
        c' * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = ((∫ x, ‖f x - u * (F x : ℂ)‖ ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
              ((∫ y, ‖g y - v * (G y : ℂ)‖ ^ e.q) ^ (1 / e.q)) ^ max 2 e.q} ≤ δ := by
  obtain ⟨F, G, hFG, _, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨_, _, hc, _, h⟩ := bare_two_slot_global_stability_nonneg e ho
  obtain ⟨a, ha, b, hb, hfg⟩ := ComplexExt.complex_bianchi_egnell_of_nonneg e
    ⟨F, G, hFG⟩ (unique_orbit e ho) hc
    (fun f g hf hg h₁ h₂ h₃ h₄ => (h f g hf hg h₃ h₄ h₁ h₂).1)
  exact ⟨a, b, ha, hb, hfg⟩

/-! ## Dependency checks for the bare statements -/

open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.TwoSlot.bare_radial_two_slot_global_stability,
    `HlsLean.TwoSlot.bare_two_slot_global_stability_nonneg,
    `HlsLean.TwoSlot.bare_two_slot_global_stability_real,
    `HlsLean.TwoSlot.bare_two_slot_global_stability_complex]
  for name in targets do
    let some info := env.find? name | throwError "Missing declaration {name}"
    let .thmInfo _ := info | throwError "Expected a theorem at {name}"
    let cs := info.type.getUsedConstants
    for c in cs do
      let some i := env.getModuleIdxFor? c | throwError "Local dependency {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Type of {name} depends on {c} from {m}"
    let deps ← collectAxioms name
    unless deps.all allowed.contains do
      throwError "Unexpected assumptions for {name} {deps}"
    logInfo m!"{name} — {cs.size} type constants checked, assumptions {deps}"

end HlsLean.TwoSlot
