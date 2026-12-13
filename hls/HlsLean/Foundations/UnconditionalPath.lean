import HlsLean.Foundations.HLSBound
import HlsLean.Foundations.RieszRearrangement
import HlsLean.Foundations.LiebExistence
import HlsLean.Foundations.MovingPlanesReg
import HlsLean.Foundations.OperatorCompactness
import HlsLean.Foundations.TailsAndChart
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.SecantSpectrum
import HlsLean.Foundations.LeftEdgeGap
import HlsLean.Foundations.StabilityFull
import HlsLean.Foundations.ChartEstimates
import HlsLean.Foundations.SublinearChartBridge

/-!
# Unconditional Assembly of the Critical Fractional HLS and Stein–Weiss Programs

This file assembles all ten first-principles foundations modules in `HlsLean.Foundations.*`
together with Phase 2A (`HlsLean.Foundations.ChartEstimates`) and Phase 2F
(`HlsLean.Foundations.SublinearChartBridge`) into two clean tiers:

* **Tier 1 (Zero-Hypothesis Unconditional Main Theorems):** proved directly from bare
  `e : Global.Exponents n` (and arithmetic conditions on `(n, α, β, γ, p, r)`) with **zero**
  residual structure hypotheses, completely proved, and strictly standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`.
* **Tier 2 (Full Continuation Path, Anchor, and Representatives covering ALL `e.α ≤ 2`,
  INCLUDING sublinear `min(P, Q) < 1`!):**
  constructs `Global.Path`, `Global.Anchor`, and `Global.Representatives` on the canonical
  median-normalized cylinder space `TailsAndChart.Fields := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)` along the
  concrete linear segment connecting the superlinear anchor (`P₀ > 1, Q₀ > 1`) to any target
  `e : Global.Exponents n` with `e.α ≤ 2`:
  - **`unconditional_global_hls_uniqueness`** is **100% ZERO-HYPOTHESIS UNCONDITIONAL** for
    EVERY `e : Global.Exponents n` with `e.α ≤ 2` (weighted **AND** unweighted, superlinear **AND**
    sublinear `min(P, Q) < 1`!), discharging every field of `Global.Path` and `Global.Anchor` with
    zero residual structures!
  - **`unconditional_weighted_physical_uniqueness`** is **100% ZERO-HYPOTHESIS UNCONDITIONAL**
    in physical variables (`Global.physical_uniqueness` with intrinsic `HasRadialMorseOne`) for
    EVERY weighted `e : Global.Exponents n` with `0 < e.β + e.γ` and `e.α ≤ 2` (including
    `min(P, Q) < 1`!).
  - **`physical_uniqueness_of_centering`** gives full physical uniqueness for EVERY unweighted
    `e : Global.Exponents n` with `e.β = 0, e.γ = 0, e.α ≤ 2` (including `min(P, Q) < 1`!),
    taking solely the single-point centering hypothesis `UnweightedCentering e` (Phase 2B).
-/

noncomputable section

open MeasureTheory Set Filter Topology PDE.Analysis.Rearrangement
open scoped ENNReal ZeroAtInfty RealInnerProductSpace InnerProduct

namespace HlsLean.Unconditional

open HlsLean HlsLean.Global HlsLean.OddReflection

/-! ## Tier 1: Zero-Hypothesis Unconditional Main Theorems -/

section Tier1

/-! ### Helper bridges between `Exponents.extremal`, `Exponents.solves`, and `Rearrangement.realStar` -/

lemma support_pos_of_unit_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hunit : (∫ x, |f x| ^ p) = 1) :
    0 < volume (Function.support f) := by
  by_contra h
  have hzero : volume (Function.support f) = 0 := le_antisymm (not_lt.mp h) bot_le
  have hae : f =ᵐ[volume] 0 := by
    rw [EventuallyEq, ae_iff]
    exact hzero
  have hint : (∫ x, |f x| ^ p) = 0 := by
    have hae' : (fun x => |f x| ^ p) =ᵐ[volume] fun _ => (0 : ℝ) :=
      hae.mono fun x hx => by simp [hx, Real.zero_rpow hp.ne']
    rw [integral_congr_ae hae', integral_zero]
  linarith

/-- Any `Exponents.extremal` pair attains the strictly positive sharp constant `sharpConst e`. -/
theorem extremal_pairing_eq_sharpConst {n : ℕ} (e : Exponents n) {f : Pair n}
    (hext : e.extremal f) :
    e.pairing f = LiebExistence.sharpConst e ∧ 0 < e.pairing f := by
  have hle : |e.pairing f| ≤ LiebExistence.sharpConst e :=
    LiebExistence.abs_pairing_le_sharpConst_unit e hext.1
  obtain ⟨g, hg_ext, hg_pair, _, _, _⟩ := LiebExistence.exists_extremal e
  have hge : LiebExistence.sharpConst e ≤ |e.pairing f| := by
    have h1 := hext.2.2 g hg_ext.1
    rwa [hg_pair, abs_of_pos (LiebExistence.sharpConst_pos e)] at h1
  have habs : |e.pairing f| = LiebExistence.sharpConst e := le_antisymm hle hge
  have hnn : 0 ≤ e.pairing f := by
    unfold Exponents.pairing Exponents.potential
    refine integral_nonneg_of_ae ?_
    filter_upwards [hext.2.1] with x hx
    refine mul_nonneg hx.1 (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_)
    refine integral_nonneg_of_ae ?_
    filter_upwards [hext.2.1] with y hy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hy.2
  rw [abs_of_nonneg hnn] at habs
  exact ⟨habs, habs.symm ▸ LiebExistence.sharpConst_pos e⟩

/-- Adjoint symmetry of `Exponents.potential` directly from Track 01 `HLSBound`. -/
theorem pairing_adjoint {n : ℕ} (e : Exponents n) {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    (∫ x, f x * e.potential e.β e.γ g x) = ∫ y, g y * e.potential e.γ e.β f y := by
  have hadj := HlsLean.SteinWeiss.adjoint (μ := (volume : Measure (Space n)))
    (LiebExistence.admissible_finrank e) hf hg
  have hfin : (Module.finrank ℝ (Space n) : ℝ) = (n : ℝ) := by simp [Space]
  have hw (β γ : ℝ) (u : Space n → ℝ) :
      HlsLean.SteinWeiss.weighted volume e.α β γ u = e.potential β γ u := by
    funext x
    simp only [HlsLean.SteinWeiss.weighted, Exponents.potential, riesz, hfin, neg_sub]
  simpa only [hw] using hadj

/-- **Zero-hypothesis Euler–Lagrange reduction (`extremal → solves`)**:
combines Track 01 `HLSBound` with Track 07 `MorseCompactness.extremal_to_solves`. -/
theorem extremal_to_solves_unconditional {n : ℕ} (e : Exponents n) {f : Pair n}
    (hext : e.extremal f) :
    let C := e.pairing f
    let E := C ^ (-(n : ℝ) / (e.α - e.β - e.γ))
    let U : Space n → ℝ := fun x => E ^ (1 / (e.P + 1)) * f.1 x ^ (e.p - 1)
    let V : Space n → ℝ := fun y => E ^ (1 / (e.Q + 1)) * f.2 y ^ (e.r - 1)
    e.solves (U, V) ∧ (∫ x, U x ^ (e.P + 1)) = E ∧ (∫ y, V y ^ (e.Q + 1)) = E := by
  have hC_pos : 0 < e.pairing f := (extremal_pairing_eq_sharpConst e hext).2
  obtain ⟨_, _, hsw⟩ := e.steinWeiss
  obtain ⟨_, _, hsw_swap⟩ := e.steinWeiss_swap
  have hS_mem := (hsw hext.1.2.1).2.1
  have hSt_mem := (hsw_swap hext.1.1).2.1
  have hsupp2 : 0 < volume (Function.support f.2) :=
    support_pos_of_unit_rpow (LiebExistence.r_pos e) hext.1.2.2.2
  have hsupp1 : 0 < volume (Function.support f.1) :=
    support_pos_of_unit_rpow (LiebExistence.p_pos e) hext.1.2.2.1
  have hS_pos : ∀ᵐ x, 0 < e.potential e.β e.γ f.2 x :=
    e.potential_pos hext.1.2.1 (hext.2.1.mono fun _ h => h.2) hsupp2
  have hSt_pos : ∀ᵐ y, 0 < e.potential e.γ e.β f.1 y := by
    have h := (LiebExistence.swapExp e).potential_pos hext.1.1 (hext.2.1.mono fun _ h => h.1) hsupp1
    simpa only [LiebExistence.swapExp, Exponents.potential] using h
  exact MorseCompactness.extremal_to_solves e hext hC_pos hS_mem hSt_mem hS_pos hSt_pos
    (fun g hg => pairing_adjoint e hext.1.1 hg)

/-- Pulling an orbit relation on Euler–Lagrange solutions `(U, V)` back to the underlying
unit extremizers `(f, g)` preserves the exact scale `ρ` and center `x₀`, converting
exponents `(e.a, e.b)` to `(n / e.p, n / e.r)`. -/
theorem orbit_extremal_of_orbit_solves {n : ℕ} (e : Exponents n) {f g : Pair n}
    (hf : e.extremal f) (hg : e.extremal g)
    (horb :
      let Cf := e.pairing f
      let Ef := Cf ^ (-(n : ℝ) / (e.α - e.β - e.γ))
      let Cg := e.pairing g
      let Eg := Cg ^ (-(n : ℝ) / (e.α - e.β - e.γ))
      e.orbit e.a e.b
        (fun x => Ef ^ (1 / (e.P + 1)) * f.1 x ^ (e.p - 1),
         fun y => Ef ^ (1 / (e.Q + 1)) * f.2 y ^ (e.r - 1))
        (fun x => Eg ^ (1 / (e.P + 1)) * g.1 x ^ (e.p - 1),
         fun y => Eg ^ (1 / (e.Q + 1)) * g.2 y ^ (e.r - 1))) :
    e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f g := by
  have hCf := extremal_pairing_eq_sharpConst e hf
  have hCg := extremal_pairing_eq_sharpConst e hg
  have hC_eq : e.pairing f = e.pairing g := hCf.1.trans hCg.1.symm
  dsimp only at horb
  rw [← hC_eq] at horb
  set C := e.pairing f
  set E := C ^ (-(n : ℝ) / (e.α - e.β - e.γ))
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hCf.2 _
  have hid := Riesz.steinWeiss e.admissible
  have hp1 : 1 < e.p := hid.p_gt
  have hr1 : 1 < e.r := hid.r_gt
  have hpm : 0 < e.p - 1 := sub_pos.mpr hp1
  have hrm : 0 < e.r - 1 := sub_pos.mpr hr1
  have hP_pos : 0 < e.P := hid.P_pos
  have hQ_pos : 0 < e.Q := hid.Q_pos
  have haP : e.a * e.P = (n : ℝ) / e.p := by
    unfold Exponents.a Exponents.P
    have hp0 : e.p ≠ 0 := (zero_lt_one.trans hp1).ne'
    field_simp [hpm.ne', hp0]
    ring
  have hbQ : e.b * e.Q = (n : ℝ) / e.r := by
    unfold Exponents.b Exponents.Q
    have hr0 : e.r ≠ 0 := (zero_lt_one.trans hr1).ne'
    field_simp [hrm.ne', hr0]
    ring
  have hinv_p : (e.p - 1) * e.P = 1 := by unfold Exponents.P; field_simp [hpm.ne']
  have hinv_r : (e.r - 1) * e.Q = 1 := by unfold Exponents.Q; field_simp [hrm.ne']
  obtain ⟨ρ, hρ, x₀, hx₀, h1, h2⟩ := horb
  have hqmp : Measure.QuasiMeasurePreserving (fun x : Space n => ρ • (x - x₀)) volume volume := by
    have ha : Measure.QuasiMeasurePreserving (fun x : Space n => ρ • x) volume volume := by
      refine ⟨measurable_const_smul ρ, ?_⟩
      rw [Measure.map_addHaar_smul volume hρ.ne']
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact ha.comp (measurePreserving_sub_right volume x₀).quasiMeasurePreserving
  refine ⟨ρ, hρ, x₀, hx₀, ?_, ?_⟩
  · filter_upwards [h1, hg.2.1, hqmp.ae (hf.2.1.mono fun _ h => h.1)] with x hx hgx hfx
    have hEpow : 0 < E ^ (1 / (e.P + 1)) := Real.rpow_pos_of_pos hE_pos _
    have hcancel : g.1 x ^ (e.p - 1) = ρ ^ e.a * f.1 (ρ • (x - x₀)) ^ (e.p - 1) := by
      apply mul_left_cancel₀ hEpow.ne'
      linarith
    have hpow := congrArg (fun t : ℝ => t ^ e.P) hcancel
    rw [← Real.rpow_mul hgx.1, hinv_p, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hfx _),
      ← Real.rpow_mul hρ.le, haP, ← Real.rpow_mul hfx, hinv_p, Real.rpow_one] at hpow
    exact hpow
  · filter_upwards [h2, hg.2.1, hqmp.ae (hf.2.1.mono fun _ h => h.2)] with y hy hgy hfy
    have hEpow : 0 < E ^ (1 / (e.Q + 1)) := Real.rpow_pos_of_pos hE_pos _
    have hcancel : g.2 y ^ (e.r - 1) = ρ ^ e.b * f.2 (ρ • (y - x₀)) ^ (e.r - 1) := by
      apply mul_left_cancel₀ hEpow.ne'
      linarith
    have hpow := congrArg (fun t : ℝ => t ^ e.Q) hcancel
    rw [← Real.rpow_mul hgy.2, hinv_r, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hfy _),
      ← Real.rpow_mul hρ.le, hbQ, ← Real.rpow_mul hfy, hinv_r, Real.rpow_one] at hpow
    exact hpow

/-- A nonnegative, radial-antitone `L^q` function agrees a.e. with its symmetric decreasing
rearrangement `Rearrangement.realStar`. -/
theorem ae_eq_realStar_of_radial_antitone {n : ℕ} [Nonempty (Fin n)] {q : ℝ} (hq : 0 < q)
    {u : Space n → ℝ} (hu_mem : MemLp u (ENNReal.ofReal q) volume)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_anti : ∀ x y : Space n, x ≠ 0 → ‖x‖ ≤ ‖y‖ → u y ≤ u x) :
    u =ᵐ[volume] Rearrangement.realStar u := by
  let e₀ : Space n := EuclideanSpace.single (Classical.arbitrary (Fin n)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_ray : ∀ r : ℝ, 0 < r → ‖r • e₀‖ = r := fun r hr => by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]
  let f : ℝ → ℝ := fun r => u (r • e₀)
  have hf_anti : AntitoneOn f (Ioi 0) := fun r hr s hs hrs =>
    hu_anti _ _ (norm_pos_iff.mp (by rw [hnorm_ray r hr]; exact hr))
      (by rw [hnorm_ray r hr, hnorm_ray s hs]; exact hrs)
  have hf_eq : ∀ x : Space n, x ≠ 0 → u x = f ‖x‖ := fun x hx => by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have heq : ‖x‖ = ‖‖x‖ • e₀‖ := (hnorm_ray ‖x‖ hnx).symm
    have hne : ‖x‖ • e₀ ≠ 0 := norm_pos_iff.mp (by rw [← heq]; exact hnx)
    exact le_antisymm (hu_anti _ _ hne heq.ge) (hu_anti _ _ hx heq.le)
  let F : Space n → ℝ≥0∞ := fun y => ‖u y‖ₑ
  have hF_eq : ∀ y, F y = ENNReal.ofReal (u y) := fun y => Real.enorm_eq_ofReal (hu_nn y)
  -- The countable discontinuity set of the antitone radial profile `f` on `(0, ∞)` has measure 0
  let D : Set ℝ := {r : ℝ | 0 < r ∧ ¬ ContinuousAt f r}
  have hD_count : D.Countable := by
    have hsub : D ⊆ {r ∈ Ioi (0 : ℝ) | ¬ ContinuousWithinAt f (Ioi 0) r} := by
      rintro r ⟨hr, hnc⟩
      refine ⟨hr, fun hc => hnc (hc.continuousAt (isOpen_Ioi.mem_nhds hr))⟩
    exact (hf_anti.countable_not_continuousWithinAt).mono hsub
  have hpre_zero : volume {x : Space n | ‖x‖ ∈ D} = 0 := by
    have hunion : {x : Space n | ‖x‖ ∈ D} = ⋃ r ∈ D, Metric.sphere (0 : Space n) r := by
      ext x; simp
    rw [hunion]
    exact (MeasureTheory.measure_biUnion_null_iff hD_count).mpr fun r _ => by
      simpa using Measure.addHaar_sphere (μ := (volume : Measure (Space n))) (0 : Space n) r
  have hae_cont : ∀ᵐ x : Space n, x ≠ 0 ∧ ContinuousAt f ‖x‖ := by
    filter_upwards [volume.ae_ne (0 : Space n),
      show ∀ᵐ x : Space n, ‖x‖ ∉ D from (ae_iff.mpr (by simpa using hpre_zero))] with x hx hnd
    exact ⟨hx, by
      by_contra hnc
      exact hnd ⟨norm_pos_iff.mpr hx, hnc⟩⟩
  filter_upwards [hae_cont] with x ⟨hx, hcont⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfin : symmDecr volume F x < ⊤ := Rearrangement.realStar_finite hq hu_mem hx
  have hFx : symmDecr volume F x = F x := by
    refine le_antisymm ?_ ?_
    · -- symmDecr F x ≤ F x
      refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
      -- If `t > F x`, pick `t' ∈ (u x, t.toReal)` or work directly with `t : ℝ≥0∞`
      by_cases ht_top : t = ⊤
      · subst ht_top; exact le_top
      have ht_pos : 0 < t.toReal := ENNReal.toReal_pos (pos_of_gt ht).ne' ht_top
      have hux_lt : u x < t.toReal := by
        rw [hF_eq, ← ENNReal.ofReal_toReal ht_top] at ht
        exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp ht
      have hfx_lt : f ‖x‖ < t.toReal := by rwa [← hf_eq x hx]
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (t.toReal - f ‖x‖) (sub_pos.mpr hfx_lt)
      set r := max (‖x‖ / 2) (‖x‖ - δ / 2)
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hnx) (le_max_left _ _)
      have hr_lt : r < ‖x‖ := max_lt (half_lt_self hnx) (by linarith)
      have hfr_lt : f r < t.toReal := by
        have hdist : dist r ‖x‖ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
          have : ‖x‖ - δ / 2 ≤ r := le_max_right _ _
          linarith
        have hlt := hball hdist
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2]
      have hsub : {y : Space n | t < F y} ⊆ Metric.closedBall (0 : Space n) r := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt
        push Not at hgt
        have hy0 : y ≠ 0 := norm_pos_iff.mp (hr_pos.trans hgt)
        have huy_le : u y ≤ f r := by
          rw [hf_eq y hy0]
          exact hf_anti hr_pos (hr_pos.trans hgt) hgt.le
        have hFy_le : F y ≤ t := by
          rw [hF_eq, ← ENNReal.ofReal_toReal ht_top]
          exact ENNReal.ofReal_le_ofReal (huy_le.trans hfr_lt.le)
        exact hy.not_ge hFy_le
      have hvol_le : volume {y : Space n | t < F y} ≤ volume (Metric.ball (0 : Space n) ‖x‖) := by
        refine (measure_mono hsub).trans ?_
        rw [Measure.addHaar_closedBall_eq_addHaar_ball]
        exact measure_mono (Metric.ball_subset_ball hr_lt.le)
      exact le_of_not_gt fun hlt => hvol_le.not_gt ((lt_symmDecr_iff (μ := volume)).mp hlt)
    · -- F x ≤ symmDecr F x
      refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
      have ht_top : t ≠ ⊤ := ne_top_of_lt ht
      have hux_pos : 0 < u x := by
        by_contra hle
        have hu0 : u x = 0 := le_antisymm (not_lt.mp hle) (hu_nn x)
        rw [hF_eq, hu0, ENNReal.ofReal_zero] at ht
        exact not_lt_zero ht
      have ht_lt_ux : t.toReal < u x := by
        rw [hF_eq, ← ENNReal.ofReal_toReal ht_top] at ht
        exact (ENNReal.ofReal_lt_ofReal_iff hux_pos).mp ht
      have ht_lt_fx : t.toReal < f ‖x‖ := by rwa [← hf_eq x hx]
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (f ‖x‖ - t.toReal) (sub_pos.mpr ht_lt_fx)
      set r := ‖x‖ + δ / 2
      have hr_gt : ‖x‖ < r := by dsimp only [r]; linarith
      have ht_lt_fr : t.toReal < f r := by
        have hdist : dist r ‖x‖ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]; dsimp only [r]; linarith
        have hlt := hball hdist
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1]
      have hsub : Metric.ball (0 : Space n) r \ {0} ⊆ {y : Space n | t < F y} := by
        intro y hy
        have hy_ball : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
        have hy0 : y ≠ 0 := hy.2
        have huy_ge : f r ≤ u y := hu_anti y (r • e₀) hy0 (by rw [hnorm_ray r (hnx.trans hr_gt)]; exact hy_ball.le)
        change t < F y
        rw [hF_eq, ← ENNReal.ofReal_toReal ht_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg (ht_lt_fr.trans_le huy_ge))).mpr
          (ht_lt_fr.trans_le huy_ge)
      have hvol_diff : volume (Metric.ball (0 : Space n) r \ {0}) = volume (Metric.ball (0 : Space n) r) :=
        measure_sdiff_null (measure_singleton 0)
      have hvol_lt : volume (Metric.ball (0 : Space n) ‖x‖) < volume {y : Space n | t < F y} := by
        refine lt_of_lt_of_le ?_ (hvol_diff.symm ▸ measure_mono hsub)
        have hdim : 0 < Module.finrank ℝ (Space n) := by
          rw [finrank_euclideanSpace_fin]
          exact Fin.pos_iff_nonempty.mpr inferInstance
        rw [Measure.addHaar_ball_of_pos volume (0 : Space n) hnx,
          Measure.addHaar_ball_of_pos volume (0 : Space n) (hnx.trans hr_gt)]
        have hball1_pos : 0 < volume (Metric.ball (0 : Space n) 1) :=
          Metric.measure_ball_pos volume 0 zero_lt_one
        have hball1_top : volume (Metric.ball (0 : Space n) 1) ≠ ⊤ := measure_ball_lt_top.ne
        exact ENNReal.mul_lt_mul_left hball1_pos.ne' hball1_top
          ((ENNReal.ofReal_lt_ofReal_iff (pow_pos (hnx.trans hr_gt) _)).mpr
            (pow_lt_pow_left₀ hr_gt hnx.le hdim.ne'))
      exact ((lt_symmDecr_iff (μ := volume)).mpr hvol_lt).le
  change u x = (symmDecr volume F x).toReal
  rw [hFx, hF_eq, ENNReal.toReal_ofReal (hu_nn x)]

/-! ### 1. Unconditional Sharp Stein–Weiss / HLS Boundedness (Track 01) -/

/-- **Tier 1 Theorem 1 (Sharp Stein–Weiss / HLS Boundedness):**
for EVERY admissible `e : Global.Exponents n`, `0 < e.sharp < ∞`, both operator norms
`L^r → L^{P+1}` and `L^p → L^{Q+1}` attain the exact same least constant `e.sharp`,
and the bilinear pairing obeys the sharp bound on all signed `L^p × L^r` pairs. -/
theorem unconditional_stein_weiss_bound {n : ℕ} (e : Exponents n) :
    (0 < e.sharp ∧ e.sharp < ⊤) ∧
    (∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal e.r) volume →
      eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
        e.sharp * eLpNorm g (ENNReal.ofReal e.r) volume) ∧
    (∀ {f : Space n → ℝ}, MemLp f (ENNReal.ofReal e.p) volume →
      eLpNorm (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ≤
        e.sharp * eLpNorm f (ENNReal.ofReal e.p) volume) ∧
    (∀ {f g : Space n → ℝ}, MemLp f (ENNReal.ofReal e.p) volume →
      MemLp g (ENNReal.ofReal e.r) volume →
      ‖e.pairing (f, g)‖ₑ ≤
        e.sharp * eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume) ∧
    IsLeast {C : ℝ≥0∞ | ∀ g, MemLp g (ENNReal.ofReal e.r) volume →
      eLpNorm (e.potential e.β e.γ g) (ENNReal.ofReal (e.P + 1)) volume ≤
        C * eLpNorm g (ENNReal.ofReal e.r) volume} e.sharp ∧
    IsLeast {C : ℝ≥0∞ | ∀ f, MemLp f (ENNReal.ofReal e.p) volume →
      eLpNorm (e.potential e.γ e.β f) (ENNReal.ofReal (e.Q + 1)) volume ≤
        C * eLpNorm f (ENNReal.ofReal e.p) volume} e.sharp :=
  ⟨e.sharp_bounds, fun hg => e.steinWeiss_sharp hg, fun hf => e.steinWeiss_sharp_swap hf,
    fun hf hg => e.pairing_le hf hg, e.sharp_isLeast, e.sharp_isLeast_swap⟩

/-! ### 2. Unconditional Lieb (1983) Existence of Radial Decreasing Extremizers (Track 03) -/

/-- **Tier 1 Theorem 2 (Lieb Existence for Doubly-Weighted Stein–Weiss & Critical HLS):**
every admissible `e : Global.Exponents n` admits a nonnegative, radially nonincreasing,
median-normalized unit extremizer attaining `e.sharp.toReal`. -/
theorem unconditional_lieb_existence {n : ℕ} (e : Exponents n) :
    ∃ f : Pair n,
      e.extremal f ∧
      e.pairing f = LiebExistence.sharpConst e ∧
      LiebExistence.RadialAntitonePos f.1 ∧
      LiebExistence.RadialAntitonePos f.2 ∧
      (∫ x in Metric.closedBall (0 : Space n) 1, |f.1 x| ^ e.p) = 1 / 2 :=
  LiebExistence.exists_extremal e

/-! ### 3. Unconditional Weighted Classification & Uniqueness (Tracks 01, 03, 04, 07, 08) -/

/-- **Tier 1 Theorem 3 (Complete Weighted Classification & Uniqueness, `0 < β + γ, P, Q ≥ 1, α ≤ 2`):**
for EVERY admissible `e : Global.Exponents n` with `0 < e.β + e.γ`, `1 ≤ e.P`, `1 ≤ e.Q`, `e.α ≤ 2`:
1. There exists a positive finite-energy solution `x_sol` and an extremizer `x_opt`.
2. EVERY positive finite-energy solution `u` is radially symmetric, strictly decreasing,
   `C¹` off `0` (with `C₀ ∩ C¹` log-profiles of all positive powers in `L¹`).
3. ALL positive finite-energy solutions form a SINGLE common dilation orbit (centered at `0`).
4. ALL extremizers form a SINGLE common dilation orbit (centered at `0`). -/
theorem unconditional_weighted_classification_and_uniqueness {n : ℕ} (e : Exponents n)
    (hw : 0 < e.β + e.γ) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ (x_sol x_opt : Pair n),
      e.solves x_sol ∧ e.extremal x_opt ∧
      (∀ u, e.solves u → e.orbit e.a e.b x_sol u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) x_opt f) ∧
      (∀ u, e.solves u →
        ∃ U V, u.1 =ᵐ[volume] U ∧ u.2 =ᵐ[volume] V ∧
          MovingPlanes.Row ((n : ℝ) - e.α) e.β e.γ e.Q U V ∧
          MovingPlanes.Row ((n : ℝ) - e.α) e.γ e.β e.P V U ∧
          MovingPlanes.PhysicalFacts e.a e.β e.P U (MovingPlanes.X ((n : ℝ) - e.α) e.γ e.Q V) ∧
          MovingPlanes.PhysicalFacts e.b e.γ e.Q V (MovingPlanes.X ((n : ℝ) - e.α) e.β e.P U)) := by
  obtain ⟨f₀, hf₀_ext, _, _, _, _⟩ := LiebExistence.exists_extremal e
  have hEL₀ := extremal_to_solves_unconditional e hf₀_ext
  set C₀ := e.pairing f₀
  set E₀ := C₀ ^ (-(n : ℝ) / (e.α - e.β - e.γ))
  set U₀ : Space n → ℝ := fun x => E₀ ^ (1 / (e.P + 1)) * f₀.1 x ^ (e.p - 1)
  set V₀ : Space n → ℝ := fun y => E₀ ^ (1 / (e.Q + 1)) * f₀.2 y ^ (e.r - 1)
  have hsol₀ : e.solves (U₀, V₀) := hEL₀.1
  refine ⟨(U₀, V₀), f₀, hsol₀, hf₀_ext, ?_, ?_, ?_⟩
  · intro u hu
    exact SecantSpectrum.weighted_uniqueness hp hq ho hw hsol₀ hu
  · intro f hf
    have hELf := extremal_to_solves_unconditional e hf
    have horb := SecantSpectrum.weighted_uniqueness hp hq ho hw hsol₀ hELf.1
    exact orbit_extremal_of_orbit_solves e hf₀_ext hf horb
  · intro u hu
    exact MovingPlanes.weighted_solutions e hw hu

/-! ### 4. Unconditional Unweighted Rearranged Uniqueness (Tracks 02, 03, 07, 08) -/

/-- **Tier 1 Theorem 4 (Unweighted Radial-Decreasing & Rearranged Uniqueness, `P, Q ≥ 1, α ≤ 2`):**
for EVERY admissible `e : Global.Exponents n` with `1 ≤ e.P`, `1 ≤ e.Q`, `e.α ≤ 2` (in particular
unweighted HLS `e.β = 0, e.γ = 0`):
1. There exists a radial-decreasing extremizer `x_opt` and its Euler–Lagrange solution `x_sol`.
2. ALL rearranged (a.e. `realStar`-invariant) positive finite-energy solutions form a SINGLE
   dilation orbit.
3. ALL rearranged extremizers — and the symmetric decreasing rearrangement `(realStar f.1, realStar f.2)`
   of EVERY extremizer `f` — lie in the SINGLE dilation orbit of `x_opt`! -/
theorem unconditional_unweighted_rearranged_uniqueness {n : ℕ} (e : Exponents n)
    (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ (x_sol x_opt : Pair n),
      e.solves x_sol ∧ e.extremal x_opt ∧
      x_sol.2 =ᵐ[volume] Rearrangement.realStar x_sol.2 ∧
      x_opt.2 =ᵐ[volume] Rearrangement.realStar x_opt.2 ∧
      (∀ u, e.solves u → u.2 =ᵐ[volume] Rearrangement.realStar u.2 → e.orbit e.a e.b x_sol u) ∧
      (∀ f, e.extremal f → f.2 =ᵐ[volume] Rearrangement.realStar f.2 →
        e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) x_opt f) ∧
      (∀ f, e.extremal f →
        e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) x_opt
          (Rearrangement.realStar f.1, Rearrangement.realStar f.2)) := by
  have : Nonempty (Fin n) := LiebExistence.finNonempty e
  obtain ⟨f₀, hf₀_ext, _, _, hrad₂, _⟩ := LiebExistence.exists_extremal e
  have hEL₀ := extremal_to_solves_unconditional e hf₀_ext
  set C₀ := e.pairing f₀
  set E₀ := C₀ ^ (-(n : ℝ) / (e.α - e.β - e.γ))
  set U₀ : Space n → ℝ := fun x => E₀ ^ (1 / (e.P + 1)) * f₀.1 x ^ (e.p - 1)
  set V₀ : Space n → ℝ := fun y => E₀ ^ (1 / (e.Q + 1)) * f₀.2 y ^ (e.r - 1)
  have hsol₀ : e.solves (U₀, V₀) := hEL₀.1
  have hE₀_pos : 0 < E₀ := Real.rpow_pos_of_pos (extremal_pairing_eq_sharpConst e hf₀_ext).2 _
  have hrm : 0 < e.r - 1 := sub_pos.mpr (LiebExistence.r_gt_one e)
  have hf₀_star : f₀.2 =ᵐ[volume] Rearrangement.realStar f₀.2 :=
    ae_eq_realStar_of_radial_antitone (LiebExistence.r_pos e) hf₀_ext.1.2.1 hrad₂.1 hrad₂.2
  have hV₀_star : V₀ =ᵐ[volume] Rearrangement.realStar V₀ :=
    ae_eq_realStar_of_radial_antitone (LiebExistence.rConj_pos e) hsol₀.2.2.1
      (fun y => mul_nonneg (Real.rpow_nonneg hE₀_pos.le _) (Real.rpow_nonneg (hrad₂.1 y) _))
      (fun x y hx hxy => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hrad₂.1 y) (hrad₂.2 x y hx hxy) hrm.le)
        (Real.rpow_nonneg hE₀_pos.le _))
  have hpow_star : ∀ {g : Pair n} (hg : e.extremal g),
      g.2 =ᵐ[volume] Rearrangement.realStar g.2 →
      let C := e.pairing g
      let E := C ^ (-(n : ℝ) / (e.α - e.β - e.γ))
      let V : Space n → ℝ := fun y => E ^ (1 / (e.Q + 1)) * g.2 y ^ (e.r - 1)
      V =ᵐ[volume] Rearrangement.realStar V := by
    intro g hg hg_star C E V
    have hE_pos : 0 < E := Real.rpow_pos_of_pos (extremal_pairing_eq_sharpConst e hg).2 _
    have hV_eq_star : V =ᵐ[volume] fun y => E ^ (1 / (e.Q + 1)) * (Rearrangement.realStar g.2 y) ^ (e.r - 1) :=
      hg_star.mono fun y hy => by dsimp only [V]; rw [hy]
    set c : ℝ := E ^ (1 / (e.Q + 1))
    have hc : 0 < c := Real.rpow_pos_of_pos hE_pos _
    have hF_eq : (fun y => ‖V y‖ₑ) =ᵐ[volume]
        fun y => ENNReal.ofReal c * (symmDecr volume (fun z => ‖g.2 z‖ₑ) y) ^ (e.r - 1) := by
      filter_upwards [hV_eq_star, Rearrangement.realStar_ae (LiebExistence.r_pos e) hg.1.2.1] with y hy hst
      have hrs_nn : 0 ≤ Rearrangement.realStar g.2 y := ENNReal.toReal_nonneg
      rw [hy, enorm_mul, Real.enorm_eq_ofReal hc.le,
        Real.enorm_eq_ofReal (Real.rpow_nonneg hrs_nn _),
        ← ENNReal.ofReal_rpow_of_nonneg hrs_nn hrm.le, ← Real.enorm_eq_ofReal hrs_nn, hst]
    have hsymm_eq : symmDecr volume (fun y => ‖V y‖ₑ) =
        fun y => ENNReal.ofReal c * (symmDecr volume (fun z => ‖g.2 z‖ₑ) y) ^ (e.r - 1) := by
      rw [symmDecr_congr_ae volume hF_eq]
      funext x
      refine le_antisymm ?_ ?_
      · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
        by_cases h0 : t = 0
        · subst h0; exact (not_lt_zero ht).elim
        by_cases htop : t = ⊤
        · subst htop; exact le_top
        set s : ℝ≥0∞ := (t / ENNReal.ofReal c) ^ (1 / (e.r - 1))
        have hcs : ENNReal.ofReal c * s ^ (e.r - 1) = t := by
          dsimp only [s]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hrm.ne', ENNReal.rpow_one,
            ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
        have hs_gt : symmDecr volume (fun z => ‖g.2 z‖ₑ) x < s := by
          by_contra hle; push Not at hle
          have : t ≤ ENNReal.ofReal c * symmDecr volume (fun z => ‖g.2 z‖ₑ) x ^ (e.r - 1) := by
            rw [← hcs]
            gcongr
          exact ht.not_ge this
        have hset : {y : Space n | t < ENNReal.ofReal c * symmDecr volume (fun z => ‖g.2 z‖ₑ) y ^ (e.r - 1)} =
            {y : Space n | s < symmDecr volume (fun z => ‖g.2 z‖ₑ) y} := by
          ext y; simp only [mem_ofPred_eq]
          rw [← hcs]
          constructor
          · intro h
            by_contra hle; push Not at hle
            exact h.not_ge (by gcongr)
          · intro h
            exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
              (ENNReal.rpow_lt_rpow h hrm)
        have hmeas : volume {y : Space n | s < symmDecr volume (fun z => ‖g.2 z‖ₑ) y} ≤
            volume (Metric.ball (0 : Space n) ‖x‖) := by
          rw [measure_lt_symmDecr]
          exact le_of_not_gt fun hlt => hs_gt.not_ge ((lt_symmDecr_iff (μ := volume)).mpr hlt).le
        exact le_of_not_gt fun hlt => by
          have := (lt_symmDecr_iff (μ := volume)).mp hlt
          rw [hset] at this
          exact hmeas.not_gt this
      · refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
        by_cases h0 : t = 0
        · subst h0; exact bot_le
        have htop : t ≠ ⊤ := ne_top_of_lt ht
        set s : ℝ≥0∞ := (t / ENNReal.ofReal c) ^ (1 / (e.r - 1))
        have hcs : ENNReal.ofReal c * s ^ (e.r - 1) = t := by
          dsimp only [s]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hrm.ne', ENNReal.rpow_one,
            ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
        have hs_lt : s < symmDecr volume (fun z => ‖g.2 z‖ₑ) x := by
          by_contra hle; push Not at hle
          have : ENNReal.ofReal c * symmDecr volume (fun z => ‖g.2 z‖ₑ) x ^ (e.r - 1) ≤ t := by
            rw [← hcs]
            gcongr
          exact ht.not_ge this
        have hset : {y : Space n | t < ENNReal.ofReal c * symmDecr volume (fun z => ‖g.2 z‖ₑ) y ^ (e.r - 1)} =
            {y : Space n | s < symmDecr volume (fun z => ‖g.2 z‖ₑ) y} := by
          ext y; simp only [mem_ofPred_eq]
          rw [← hcs]
          constructor
          · intro h
            by_contra hle; push Not at hle
            exact h.not_ge (by gcongr)
          · intro h
            exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
              (ENNReal.rpow_lt_rpow h hrm)
        have hmeas : volume (Metric.ball (0 : Space n) ‖x‖) <
            volume {y : Space n | s < symmDecr volume (fun z => ‖g.2 z‖ₑ) y} := by
          rw [measure_lt_symmDecr]
          exact (lt_symmDecr_iff (μ := volume)).mp hs_lt
        rw [← hset] at hmeas
        exact ((lt_symmDecr_iff (μ := volume)).mpr hmeas).le
    filter_upwards [hV_eq_star, volume.ae_ne (0 : Space n)] with y hy _
    rw [hy]
    unfold Rearrangement.realStar
    rw [hsymm_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_rpow]
  refine ⟨(U₀, V₀), f₀, hsol₀, hf₀_ext, hV₀_star, hf₀_star, ?_, ?_, ?_⟩
  · intro u hu hstar
    exact SecantSpectrum.star_orbit hp hq ho hsol₀ hu hV₀_star hstar
  · intro f hf hf_star
    have hELf := extremal_to_solves_unconditional e hf
    have horb := SecantSpectrum.star_orbit hp hq ho hsol₀ hELf.1 hV₀_star (hpow_star hf hf_star)
    exact orbit_extremal_of_orbit_solves e hf₀_ext hf horb
  · intro f hf
    let fs : Pair n := (Rearrangement.realStar f.1, Rearrangement.realStar f.2)
    have hfs_unit : e.unitPair fs := Rearrangement.unitPair_star e hf.1
    have hfs_nn : ∀ᵐ x, 0 ≤ fs.1 x ∧ 0 ≤ fs.2 x :=
      ae_of_all _ fun _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    have hfs_max : ∀ g : Pair n, e.unitPair g → |e.pairing g| ≤ |e.pairing fs| := by
      intro g hg
      have h1 := hf.2.2 g hg
      have h2 := LiebExistence.abs_pairing_le_pairing_realStar e hf.1
      exact h1.trans (h2.trans (le_abs_self _))
    have hfs_ext : e.extremal fs := ⟨hfs_unit, hfs_nn, hfs_max⟩
    have hfs_star : fs.2 =ᵐ[volume] Rearrangement.realStar fs.2 := by
      have hsymm : symmDecr volume (fun y => ‖fs.2 y‖ₑ) = symmDecr volume (fun y => ‖f.2 y‖ₑ) := by
        rw [symmDecr_congr_ae volume (Rearrangement.realStar_ae (LiebExistence.r_pos e) hf.1.2.1)]
        funext x
        refine le_antisymm ?_ ?_ <;>
          refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
        · have h := (lt_symmDecr_iff (μ := volume)).mp ht
          rw [measure_lt_symmDecr] at h
          exact ((lt_symmDecr_iff (μ := volume)).mpr h).le
        · have h := (lt_symmDecr_iff (μ := volume)).mp ht
          rw [← measure_lt_symmDecr] at h
          exact ((lt_symmDecr_iff (μ := volume)).mpr h).le
      filter_upwards with x
      change (symmDecr volume (fun y => ‖f.2 y‖ₑ) x).toReal =
        (symmDecr volume (fun y => ‖fs.2 y‖ₑ) x).toReal
      rw [hsymm]
    have hELfs := extremal_to_solves_unconditional e hfs_ext
    have horb := SecantSpectrum.star_orbit hp hq ho hsol₀ hELfs.1 hV₀_star (hpow_star hfs_ext hfs_star)
    exact orbit_extremal_of_orbit_solves e hf₀_ext hfs_ext horb

/-! ### 5. Unconditional Small-Weight Dimension Dichotomy & Low-Dim Minimizer (Track 10) -/

/-- **Tier 1 Theorem 5 (Theorem 5 Small-Weight Dimension Dichotomy + Unique Low-Dim Minimizer):**
for every dimension `n ≥ 1`, separates `n ≥ 3` (infimum `loc n` approached at `0`, never attained
on `(0, ∞)`) from `n = 1, 2` (strictly smaller infimum attained at a unique `uStar > 0`). -/
theorem unconditional_small_weight_dichotomy (n : ℕ) (hn : 0 < n) :
    Tendsto (Stability.slopeQuotient (Foundations.StabilityFull.overlapH n)) (𝓝[>] 0)
      (𝓝 (Stability.loc n)) ∧
    ((3 ≤ n ∧ IsGLB (Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) '' Ioi 0)
        (Stability.loc n) ∧
        ∀ u, 0 < u → Stability.loc n < Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) u) ∨
     (n ≤ 2 ∧
       sInf (Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) '' Ioi 0) <
         Stability.loc n ∧
       ∃! uStar : ℝ, 0 < uStar ∧
         ∀ u : ℝ, 0 < u → u ≠ uStar →
           Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) uStar <
             Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) u)) := by
  obtain ⟨htend, hcases⟩ := Foundations.StabilityFull.conformal_small_weight_dichotomy n hn
  refine ⟨htend, ?_⟩
  rcases hcases with hhigh | ⟨hn2, hlow⟩
  · exact Or.inl hhigh
  · exact Or.inr ⟨hn2, hlow, Foundations.StabilityFull.low_dim_unique_minimizer n hn hn2⟩

/-! ### 6. Unconditional Positive-Definiteness of the Conformal Hessian (Track 10) -/

/-- **Tier 1 Theorem 6 (Strict Positive-Definiteness of the Conformal Hessian via 4 Positive Squares):**
for every `n ≥ 1`, `0 < α < n`, and every nonzero affine velocity `v = (dθ, dη, dβ, dγ) ≠ 0`,
`conformalHessian n α v > 0`. -/
theorem unconditional_conformal_hessian_pos_def {n : ℕ} {α : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hαn : α < n) {v : ℝ × ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < Foundations.StabilityFull.conformalHessian n α v :=
  Foundations.StabilityFull.conformal_hessian_four_squares_pos_def hn hα hαn hv

/-! ### 7. Unconditional §5.3 Fractional Lane–Emden Distributional Equivalence (Track 09) -/

/-- **Tier 1 Theorem 7 (§5.3 Fractional Lane–Emden Distributional Equivalence):**
on the full open critical hyperbola `(P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n`, nonnegative
finite-energy distributional solutions of `(-Δ)^{α/2} U = V^Q, (-Δ)^{α/2} V = U^P`
coincide with a.e. Riesz-potential integral solutions. -/
theorem unconditional_fractional_lane_emden {n : ℕ} {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n)
    {U V : Space n → ℝ} (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    (Distributional (LeftEdge.fractional α) U (fun x => V x ^ Q) ∧
      Distributional (LeftEdge.fractional α) V (fun x => U x ^ P)) ↔
      U =ᵐ[volume] rieszPotential α (fun x => V x ^ Q) ∧
      V =ᵐ[volume] rieszPotential α (fun x => U x ^ P) :=
  LeftEdge.fractional_lane_emden ha han hp hq crit pu pv hu hv

/-- Specialization of Tier 1 Theorem 7 directly from bare unweighted `e : Global.Exponents n`. -/
theorem unconditional_fractional_lane_emden_of_exponents {n : ℕ} (e : Exponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0)
    {U V : Space n → ℝ} (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (e.P + 1)) volume)
    (hv : MemLp V (ENNReal.ofReal (e.Q + 1)) volume) :
    (Distributional (LeftEdge.fractional e.α) U (fun x => V x ^ e.Q) ∧
      Distributional (LeftEdge.fractional e.α) V (fun x => U x ^ e.P)) ↔
      U =ᵐ[volume] rieszPotential e.α (fun x => V x ^ e.Q) ∧
      V =ᵐ[volume] rieszPotential e.α (fun x => U x ^ e.P) := by
  have hid := Riesz.steinWeiss e.admissible
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  have hcrit : (e.P + 1)⁻¹ + (e.Q + 1)⁻¹ = 1 - e.α / n := by
    have hs : e.a + e.b = (n : ℝ) - e.α := by
      simpa [Exponents.a, Exponents.b, Exponents.P, Exponents.Q, hβ, hγ] using hid.sum
    have ha' : (e.P + 1)⁻¹ = e.a / n := by
      unfold Exponents.a; field_simp [hn.ne', (LiebExistence.pConj_pos e).ne']
    have hb' : (e.Q + 1)⁻¹ = e.b / n := by
      unfold Exponents.b; field_simp [hn.ne', (LiebExistence.rConj_pos e).ne']
    rw [ha', hb', ← add_div, hs, sub_div, div_self hn.ne']
  exact unconditional_fractional_lane_emden e.admissible.order e.admissible.subdim
    hid.P_pos hid.Q_pos hcrit pu pv hu hv

end Tier1

/-! ## Tier 2: Full Continuation Path, Anchor, and Representatives (`0 < α ≤ min 2 n`, arbitrary `P, Q`) -/

section Tier2

/-! ### Section 2.1: Canonical Linear Continuation Segment -/

section ContinuationSegment

/-- Anchor weight `β₀` chosen so `0 ≤ β₀ < e.α / 2` (and `β₀ = e.β` whenever `e.β, e.γ < e.α / 2`,
including the entire unweighted regime `β = γ = 0`). -/
def anchorβ {n : ℕ} (e : Exponents n) : ℝ :=
  if e.β < e.α / 2 ∧ e.γ < e.α / 2 then e.β else e.β / 2

/-- Anchor weight `γ₀` chosen so `0 ≤ γ₀ < e.α / 2`. -/
def anchorγ {n : ℕ} (e : Exponents n) : ℝ :=
  if e.β < e.α / 2 ∧ e.γ < e.α / 2 then e.γ else e.γ / 2

lemma anchorβ_nonneg {n : ℕ} (e : Exponents n) : 0 ≤ anchorβ e := by
  unfold anchorβ
  split_ifs
  · exact e.admissible.left
  · exact div_nonneg e.admissible.left zero_le_two

lemma anchorγ_nonneg {n : ℕ} (e : Exponents n) : 0 ≤ anchorγ e := by
  unfold anchorγ
  split_ifs
  · exact e.admissible.right
  · exact div_nonneg e.admissible.right zero_le_two

lemma anchorβ_lt_half_alpha {n : ℕ} (e : Exponents n) : anchorβ e < e.α / 2 := by
  unfold anchorβ
  split_ifs with h
  · exact h.1
  · linarith [e.admissible.strict, e.admissible.right]

lemma anchorγ_lt_half_alpha {n : ℕ} (e : Exponents n) : anchorγ e < e.α / 2 := by
  unfold anchorγ
  split_ifs with h
  · exact h.2
  · linarith [e.admissible.strict, e.admissible.left]

lemma anchor_weights_sum_lt {n : ℕ} (e : Exponents n) : anchorβ e + anchorγ e < e.α := by
  linarith [anchorβ_lt_half_alpha e, anchorγ_lt_half_alpha e]

lemma anchor_weights_sum_pos {n : ℕ} (e : Exponents n) (hw : 0 < e.β + e.γ) :
    0 < anchorβ e + anchorγ e := by
  unfold anchorβ anchorγ
  split_ifs
  · exact hw
  · linarith

lemma anchor_weights_zero {n : ℕ} (e : Exponents n) (hβ : e.β = 0) (hγ : e.γ = 0) :
    anchorβ e = 0 ∧ anchorγ e = 0 := by
  unfold anchorβ anchorγ
  split_ifs <;> simp [hβ, hγ]

/-- Left cylindrical exponent along the continuation line `t : ℝ`. -/
def pathA {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * (((n : ℝ) - e.α) / 2) + t * (e.a - e.β)

/-- Right cylindrical exponent along the continuation line `t : ℝ`. -/
def pathB {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * (((n : ℝ) - e.α) / 2) + t * (e.b - e.γ)

/-- Left weight along the continuation line `t : ℝ`. -/
def pathβ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * anchorβ e + t * e.β

/-- Right weight along the continuation line `t : ℝ`. -/
def pathγ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * anchorγ e + t * e.γ

def patha {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := pathA e t + pathβ e t
def pathb {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := pathB e t + pathγ e t
def pathP {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := (n : ℝ) / patha e t - 1
def pathQ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := (n : ℝ) / pathb e t - 1

/-- Canonical `TailsAndChart.Cylinder` attached to any admissible `E : Exponents n`. -/
def cylOfExponents {n : ℕ} (E : Exponents n) : TailsAndChart.Cylinder where
  A := E.a - E.β
  B := E.b - E.γ
  P := E.P
  Q := E.Q
  G := MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n)

/-- Smooth 1-parameter family `ℝ → TailsAndChart.Cylinder` along the continuation line,
with fixed subcritical singularity order `l = n - e.α`. -/
def pathCylinder {n : ℕ} (e : Exponents n) (t : ℝ) : TailsAndChart.Cylinder where
  A := pathA e t
  B := pathB e t
  P := pathP e t
  Q := pathQ e t
  G := MovingPlanes.sphericalLag ((n : ℝ) - e.α) (pathA e t) (pathB e t) (SecantSpectrum.standardPole n)

theorem pathA_add_pathB {n : ℕ} (e : Exponents n) (t : ℝ) :
    pathA e t + pathB e t = (n : ℝ) - e.α := by
  have hs : e.a - e.β + (e.b - e.γ) = (n : ℝ) - e.α := (Riesz.steinWeiss e.admissible).sumAB
  unfold pathA pathB
  linear_combination t * hs

lemma pathA_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathA e t := by
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hA1 : 0 < e.a - e.β := (Riesz.steinWeiss e.admissible).A_pos
  unfold pathA
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp; linarith
  · have h1 : 0 ≤ (1 - t) * (((n : ℝ) - e.α) / 2) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
    have h2 : 0 < t * (e.a - e.β) := mul_pos ht0 hA1
    linarith

lemma pathB_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathB e t := by
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hB1 : 0 < e.b - e.γ := (Riesz.steinWeiss e.admissible).B_pos
  unfold pathB
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp; linarith
  · have h1 : 0 ≤ (1 - t) * (((n : ℝ) - e.α) / 2) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
    have h2 : 0 < t * (e.b - e.γ) := mul_pos ht0 hB1
    linarith

lemma pathβ_nonneg {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ pathβ e t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (anchorβ_nonneg e))
    (mul_nonneg ht.1 e.admissible.left)

lemma pathγ_nonneg {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ pathγ e t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (anchorγ_nonneg e))
    (mul_nonneg ht.1 e.admissible.right)

lemma pathβ_add_pathγ_lt {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathβ e t + pathγ e t < e.α := by
  have h0 : anchorβ e + anchorγ e < e.α := anchor_weights_sum_lt e
  have h1 : e.β + e.γ < e.α := e.admissible.strict
  have hsum : pathβ e t + pathγ e t = (1 - t) * (anchorβ e + anchorγ e) + t * (e.β + e.γ) := by
    unfold pathβ pathγ; ring
  rw [hsum]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using h0
  · have hle : (1 - t) * (anchorβ e + anchorγ e) ≤ (1 - t) * e.α :=
      mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr ht.2)
    have hlt : t * (e.β + e.γ) < t * e.α := mul_lt_mul_of_pos_left h1 ht0
    linarith

lemma patha_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < patha e t :=
  add_pos_of_pos_of_nonneg (pathA_pos e ht) (pathβ_nonneg e ht)

lemma pathb_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathb e t :=
  add_pos_of_pos_of_nonneg (pathB_pos e ht) (pathγ_nonneg e ht)

lemma patha_add_pathb_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    patha e t + pathb e t < (n : ℝ) := by
  have hAB := pathA_add_pathB e t
  have hbg := pathβ_add_pathγ_lt e ht
  unfold patha pathb
  linarith

lemma patha_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    patha e t < (n : ℝ) := by
  linarith [patha_add_pathb_lt_n e ht, pathb_pos e ht]

lemma pathb_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathb e t < (n : ℝ) := by
  linarith [patha_add_pathb_lt_n e ht, patha_pos e ht]

/-- Admissible `Global.Exponents n` at every point `s : Global.Segment` along the continuation path. -/
def pathExponents {n : ℕ} (e : Exponents n) (s : Segment) : Exponents n where
  α := e.α
  β := pathβ e s.1
  γ := pathγ e s.1
  p := (n : ℝ) / ((n : ℝ) - patha e s.1)
  r := (n : ℝ) / ((n : ℝ) - pathb e s.1)
  admissible := by
    have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
    have ha0 : 0 < patha e s.1 := patha_pos e s.2
    have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
    have ha_lt : patha e s.1 < n := patha_lt_n e s.2
    have hb_lt : pathb e s.1 < n := pathb_lt_n e s.2
    have hna : 0 < (n : ℝ) - patha e s.1 := sub_pos.mpr ha_lt
    have hnb : 0 < (n : ℝ) - pathb e s.1 := sub_pos.mpr hb_lt
    have hAB : pathA e s.1 + pathB e s.1 = (n : ℝ) - e.α := pathA_add_pathB e s.1
    refine ⟨e.admissible.dim, e.admissible.order, e.admissible.subdim,
      pathβ_nonneg e s.2, pathγ_nonneg e s.2, pathβ_add_pathγ_lt e s.2, ?_, ?_, ?_⟩
    · have h1 : 1 / ((n : ℝ) / ((n : ℝ) - patha e s.1)) = ((n : ℝ) - patha e s.1) / n := by
        field_simp [hn.ne', hna.ne']
      have h2 : 1 / ((n : ℝ) / ((n : ℝ) - pathb e s.1)) = ((n : ℝ) - pathb e s.1) / n := by
        field_simp [hn.ne', hnb.ne']
      rw [h1, h2]
      have hsum : pathβ e s.1 + pathγ e s.1 + (n : ℝ) - e.α = patha e s.1 + pathb e s.1 := by
        unfold patha pathb; linarith
      rw [hsum]
      field_simp [hn.ne']
      ring
    · have hp_conj : ((n : ℝ) / ((n : ℝ) - patha e s.1)) / (((n : ℝ) / ((n : ℝ) - patha e s.1)) - 1) =
          (n : ℝ) / patha e s.1 := by
        field_simp [hna.ne', ha0.ne']; ring
      rw [hp_conj]
      have hdiv : (n : ℝ) / ((n : ℝ) / patha e s.1) = patha e s.1 := by
        field_simp [hn.ne', ha0.ne']
      rw [hdiv]
      unfold patha
      linarith [pathA_pos e s.2]
    · have hr_conj : ((n : ℝ) / ((n : ℝ) - pathb e s.1)) / (((n : ℝ) / ((n : ℝ) - pathb e s.1)) - 1) =
          (n : ℝ) / pathb e s.1 := by
        field_simp [hnb.ne', hb0.ne']; ring
      rw [hr_conj]
      have hdiv : (n : ℝ) / ((n : ℝ) / pathb e s.1) = pathb e s.1 := by
        field_simp [hn.ne', hb0.ne']
      rw [hdiv]
      unfold pathb
      linarith [pathB_pos e s.2]

theorem pathExponents_P {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).P = pathP e s.1 := by
  have ha0 : 0 < patha e s.1 := patha_pos e s.2
  have hna : 0 < (n : ℝ) - patha e s.1 := sub_pos.mpr (patha_lt_n e s.2)
  unfold Exponents.P pathExponents pathP
  dsimp only
  field_simp [ha0.ne', hna.ne']; ring

theorem pathExponents_Q {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).Q = pathQ e s.1 := by
  have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
  have hnb : 0 < (n : ℝ) - pathb e s.1 := sub_pos.mpr (pathb_lt_n e s.2)
  unfold Exponents.Q pathExponents pathQ
  dsimp only
  field_simp [hb0.ne', hnb.ne']; ring

theorem pathExponents_a {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).a = patha e s.1 := by
  have ha0 : 0 < patha e s.1 := patha_pos e s.2
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  unfold Exponents.a
  rw [pathExponents_P]
  unfold pathP
  field_simp [ha0.ne', hn.ne']; ring

theorem pathExponents_b {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).b = pathb e s.1 := by
  have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  unfold Exponents.b
  rw [pathExponents_Q]
  unfold pathQ
  field_simp [hb0.ne', hn.ne']; ring

theorem pathExponents_A {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).a - (pathExponents e s).β = pathA e s.1 := by
  rw [pathExponents_a]; change (pathA e s.1 + pathβ e s.1) - pathβ e s.1 = _; ring

theorem pathExponents_B {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).b - (pathExponents e s).γ = pathB e s.1 := by
  rw [pathExponents_b]; change (pathB e s.1 + pathγ e s.1) - pathγ e s.1 = _; ring

theorem cylOfExponents_pathExponents {n : ℕ} (e : Exponents n) (s : Segment) :
    cylOfExponents (pathExponents e s) = pathCylinder e s.1 := by
  unfold cylOfExponents pathCylinder
  congr 1
  · exact pathExponents_A e s
  · exact pathExponents_B e s
  · exact pathExponents_P e s
  · exact pathExponents_Q e s
  · rw [pathExponents_A, pathExponents_B]; rfl

/-- At `s = 0`, BOTH powers are strictly superlinear (`1 < P₀` and `1 < Q₀`). -/
theorem pathExponents_zero_ge_one {n : ℕ} (e : Exponents n) :
    1 ≤ (pathExponents e 0).P ∧ 1 ≤ (pathExponents e 0).Q := by
  have ha0 : 0 < patha e 0 := patha_pos e (left_mem_Icc.mpr zero_le_one)
  have hb0 : 0 < pathb e 0 := pathb_pos e (left_mem_Icc.mpr zero_le_one)
  have ha_half : patha e 0 < (n : ℝ) / 2 := by
    unfold patha pathA pathβ
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith [anchorβ_lt_half_alpha e]
  have hb_half : pathb e 0 < (n : ℝ) / 2 := by
    unfold pathb pathB pathγ
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith [anchorγ_lt_half_alpha e]
  rw [pathExponents_P, pathExponents_Q]
  change 1 ≤ (n : ℝ) / patha e 0 - 1 ∧ 1 ≤ (n : ℝ) / pathb e 0 - 1
  constructor
  · have : 2 ≤ (n : ℝ) / patha e 0 := (le_div_iff₀ ha0).mpr (by linarith)
    linarith
  · have : 2 ≤ (n : ℝ) / pathb e 0 := (le_div_iff₀ hb0).mpr (by linarith)
    linarith

/-- At `s = 1`, `pathExponents e 1 = e`. -/
theorem pathExponents_one {n : ℕ} (e : Exponents n) :
    pathExponents e 1 = e := by
  have hid := Riesz.steinWeiss e.admissible
  have hp1 : 1 < e.p := hid.p_gt
  have hr1 : 1 < e.r := hid.r_gt
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  have ha1 : patha e 1 = e.a := by unfold patha pathA pathβ; simp
  have hb1 : pathb e 1 = e.b := by unfold pathb pathB pathγ; simp
  have hp_eq : (n : ℝ) / ((n : ℝ) - e.a) = e.p := by
    have ha_c := hid.a_conj
    have hpm : 0 < e.p - 1 := sub_pos.mpr hp1
    have hp0 : 0 < e.p := zero_lt_one.trans hp1
    change e.a = (n : ℝ) / (e.p / (e.p - 1)) at ha_c
    rw [ha_c]
    field_simp [hn.ne', hp0.ne', hpm.ne']
    ring
  have hr_eq : (n : ℝ) / ((n : ℝ) - e.b) = e.r := by
    have hb_c := hid.b_conj
    have hrm : 0 < e.r - 1 := sub_pos.mpr hr1
    have hr0 : 0 < e.r := zero_lt_one.trans hr1
    change e.b = (n : ℝ) / (e.r / (e.r - 1)) at hb_c
    rw [hb_c]
    field_simp [hn.ne', hr0.ne', hrm.ne']
    ring
  cases e with
  | mk α β γ p r adm =>
    unfold pathExponents
    simp only [Set.Icc.coe_one]
    have hβ1 : pathβ ⟨α, β, γ, p, r, adm⟩ 1 = β := by unfold pathβ; simp
    have hγ1 : pathγ ⟨α, β, γ, p, r, adm⟩ 1 = γ := by unfold pathγ; simp
    congr 1
    · rw [ha1]; exact hp_eq
    · rw [hb1]; exact hr_eq

theorem pathExponents_weighted {n : ℕ} (e : Exponents n) (hw : 0 < e.β + e.γ) (s : Segment) :
    0 < (pathExponents e s).β + (pathExponents e s).γ := by
  change 0 < pathβ e s.1 + pathγ e s.1
  have hsum : pathβ e s.1 + pathγ e s.1 = (1 - s.1) * (anchorβ e + anchorγ e) + s.1 * (e.β + e.γ) := by
    unfold pathβ pathγ; ring
  rw [hsum]
  rcases eq_or_lt_of_le s.2.1 with h0 | hpos
  · rw [← h0]; simp; exact anchor_weights_sum_pos e hw
  · linarith [mul_nonneg (sub_nonneg.mpr s.2.2) (anchor_weights_sum_pos e hw).le, mul_pos hpos hw]

theorem pathExponents_unweighted {n : ℕ} (e : Exponents n) (hβ : e.β = 0) (hγ : e.γ = 0) (s : Segment) :
    (pathExponents e s).β = 0 ∧ (pathExponents e s).γ = 0 := by
  obtain ⟨h1, h2⟩ := anchor_weights_zero e hβ hγ
  constructor <;> simp [pathExponents, pathβ, pathγ, h1, h2, hβ, hγ]

/-- Smoothness (`ContDiffAt ℝ 1`) of all four parameter curves of `pathCylinder e` at every `s : Segment`,
matching `HlsLean.ChartEstimates.of_path` (Phase 2A) directly. -/
theorem pathCylinder_contDiffAt {n : ℕ} (e : Exponents n) (s : Segment) :
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).A) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).B) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).P) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).Q) s.1 := by
  have hA : ContDiffAt ℝ 1 (pathA e) s.1 := by unfold pathA; fun_prop
  have hB : ContDiffAt ℝ 1 (pathB e) s.1 := by unfold pathB; fun_prop
  have hβ : ContDiffAt ℝ 1 (pathβ e) s.1 := by unfold pathβ; fun_prop
  have hγ : ContDiffAt ℝ 1 (pathγ e) s.1 := by unfold pathγ; fun_prop
  have ha : ContDiffAt ℝ 1 (patha e) s.1 := hA.add hβ
  have hb : ContDiffAt ℝ 1 (pathb e) s.1 := hB.add hγ
  have hP : ContDiffAt ℝ 1 (pathP e) s.1 :=
    (contDiffAt_const.div ha (patha_pos e s.2).ne').sub contDiffAt_const
  have hQ : ContDiffAt ℝ 1 (pathQ e) s.1 :=
    (contDiffAt_const.div hb (pathb_pos e s.2).ne').sub contDiffAt_const
  exact ⟨hA, hB, hP, hQ⟩

theorem pathCylinder_continuous_params {n : ℕ} (e : Exponents n) :
    Continuous (fun s : Segment => (pathCylinder e s.1).A) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).B) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).P) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).Q) := by
  refine ⟨continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_⟩
  · exact (pathCylinder_contDiffAt e s).1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.2.1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.2.2.continuousAt.comp continuous_subtype_val.continuousAt

end ContinuationSegment

/-! ### Section 2.2: Polar Disintegration, Fiber ↔ Physical Solutions, and Monotonicity -/

section PolarAndFiber

/-- Exact identity relating `SecantSpectrum.haarKernel` and `MovingPlanes.sphericalLag` off the diagonal
for ANY `A + B = l` (no `1 ≤ P, Q` needed!). -/
theorem haarKernel_eq_sphericalLag {n : ℕ} {e : Space n} (he : ‖e‖ = 1)
    {l A B : ℝ} (hAB : A + B = l) {t s : ℝ} (hne : t ≠ s) :
    Real.exp (A * t) * Real.exp (B * s) *
      (SecantSpectrum.haarKernel e l).K (Real.exp t) (Real.exp s) =
    MovingPlanes.sphericalLag l A B e (t - s) := by
  have h1 : ∀ u v : ℝ, v < u →
      (SecantSpectrum.haarKernel e l).K (Real.exp u) (Real.exp v) =
        Real.exp (-l * u) * MovingPlanes.angularMass l e (Real.exp (-(u - v))) := by
    intro u v hvu
    unfold SecantSpectrum.haarKernel MovingPlanes.angularMass SecantSpectrum.surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hu : 0 < Real.exp u := Real.exp_pos u
    have hnorm : ‖Real.exp u • e - Real.exp v • (θ : Space n)‖ =
        Real.exp u * ‖e - Real.exp (-(u - v)) • (θ : Space n)‖ := by
      have hsc := norm_smul (Real.exp u) (e - Real.exp (-(u - v)) • (θ : Space n))
      rw [Real.norm_of_nonneg hu.le, smul_sub, smul_smul, ← Real.exp_add,
        show u + -(u - v) = v by ring] at hsc
      exact hsc
    unfold riesz
    dsimp only
    rw [hnorm, Real.mul_rpow hu.le (norm_nonneg _), ← Real.exp_mul, mul_comm u (-l)]
  unfold MovingPlanes.sphericalLag
  rcases lt_or_gt_of_ne hne with hts | hst
  · -- t < s
    rw [SecantSpectrum.haar_symm he, h1 s t hts]
    have habs : |t - s| = s - t := by rw [abs_of_neg (sub_neg.mpr hts)]; ring
    have hmax1 : max (t - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hts.le)
    have hmax2 : max (-(t - s)) 0 = s - t := by
      rw [max_eq_left (by linarith)]; ring
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination s * hAB
  · -- s < t
    rw [h1 t s hst]
    have habs : |t - s| = t - s := abs_of_pos (sub_pos.mpr hst)
    have hmax1 : max (t - s) 0 = t - s := max_eq_left (sub_nonneg.mpr hst.le)
    have hmax2 : max (-(t - s)) 0 = 0 := max_eq_right (by linarith)
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination t * hAB

/-- The Haar sphere surface measure `σ` satisfies `0 < σ.real univ`. -/
lemma surface_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (Space n)).toSphere.real univ :=
  SecantSpectrum.surface_pos hn

/-- Every `cylOfExponents E` has `TailsAndChart.Kernel` on both sides, directly from `spherical_subcritical`. -/
theorem cylOfExponents_kernels {n : ℕ} (E : Exponents n) :
    let p := cylOfExponents E
    let ω := (volume : Measure (Space n)).toSphere.real univ
    TailsAndChart.Kernel p.B ω p.G ∧ TailsAndChart.Kernel p.A ω (TailsAndChart.rev p.G) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have hG_int : Integrable (cylOfExponents E).G :=
    TailsAndChart.spherical_subcritical he hl hln hid.A_pos hid.B_pos
  refine TailsAndChart.spherical_kernel (σ := (volume : Measure (Space n)).toSphere)
    (y := fun v : Metric.sphere (0 : Space n) 1 => (v : Space n))
    hid.A_pos hid.B_pos hl he (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop))
    (surface_real_univ_pos hn) hG_int fun z _ => ?_
  unfold TailsAndChart.shape cylOfExponents MovingPlanes.sphericalLag MovingPlanes.angularMass
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : (E.b - E.γ) * max z 0 + (E.a - E.β) * max (-z) 0 +
      (-(E.b - E.γ) * max z 0 - (E.a - E.β) * max (-z) 0) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

/-- Measurability of `MovingPlanes.sphericalLag`. -/
lemma measurable_sphericalLag {n : ℕ} (l A B : ℝ) (e : Space n) :
    Measurable (MovingPlanes.sphericalLag l A B e) := by
  unfold MovingPlanes.sphericalLag MovingPlanes.angularMass
  have h1 : Measurable (fun z : ℝ => Real.exp (-B * max z 0 - A * max (-z) 0)) := by fun_prop
  have h2 : Measurable (fun p : ℝ × Metric.sphere (0 : Space n) 1 =>
      ‖e - Real.exp (-|p.1|) • (p.2 : Space n)‖ ^ (-l)) := by
    have hm1 : Measurable (fun p : ℝ × Metric.sphere (0 : Space n) 1 =>
        e - Real.exp (-|p.1|) • (p.2 : Space n)) := by fun_prop
    exact (hm1.norm).pow_const (-l)
  exact h1.mul h2.stronglyMeasurable.integral_prod_right'.measurable

/-- Every `x ∈ TailsAndChart.fiber (cylOfExponents E)` has `Regular`, `LogBound`, finite positive
equal energies `∫ u^(P+1) = ∫ v^(Q+1) > 0`, for ALL `E : Exponents n` (including `min(P, Q) < 1`!). -/
theorem fiber_regular_and_energy {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    TailsAndChart.Regular E.P x.1 ∧ TailsAndChart.Regular E.Q x.2 ∧
    TailsAndChart.LogBound x.1 ∧ TailsAndChart.LogBound x.2 ∧
    Integrable (fun t => x.1 t ^ (E.P + 1)) ∧
    Integrable (fun y => x.2 y ^ (E.Q + 1)) ∧
    0 < (∫ t, x.1 t ^ (E.P + 1)) ∧
    (∫ t, x.1 t ^ (E.P + 1)) = ∫ y, x.2 y ^ (E.Q + 1) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hPQ : 1 < E.P * E.Q := E.product
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  let p := cylOfExponents E
  obtain ⟨k, j⟩ := cylOfExponents_kernels E
  obtain ⟨hc, hf, hv, hbot1, hbot2⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  let a := TailsAndChart.frozen p
  have ha := TailsAndChart.compatible_frozen (p := p) hid.A_pos hid.B_pos hP hPQ
  obtain ⟨z, hz, _⟩ := TailsAndChart.physical_lift k j hf hv hbot1 hbot2 hP hQ hPQ ha hc.1
  obtain ⟨δ, hδ, hball⟩ := TailsAndChart.positive_coordinates k j hf hv hbot1 hbot2 hP hQ hPQ ha hc.1
  let v := TailsAndChart.inverseCoord a p (TailsAndChart.fields x)
  have hv_pos : ∀ t : EReal, δ < v.1.1 t ∧ δ < v.1.2 t := fun t =>
    hball _ (Metric.mem_ball_self hδ) t
  have hfwd : TailsAndChart.forward a p v = TailsAndChart.fields x :=
    (TailsAndChart.centered_lift (C := fun _ : Unit => p) (r := ()) (a := a) hc ⟨z, hz⟩).2
  have hsep := TailsAndChart.spherical_separated (p := p) he hl hid.A_pos hid.B_pos (fun _ _ => rfl)
  have hv_eq : TailsAndChart.forward a p v = TailsAndChart.T p 0 (TailsAndChart.forward a p v) := by
    rw [hfwd]; exact hc.1
  have hreg := TailsAndChart.multiplied_regular (a := a) k j hP hQ hsep.1 hsep.2 hδ hv_pos hv_eq
  rw [hfwd] at hreg
  obtain ⟨hreg1, hreg2, hlog1, hlog2⟩ := hreg
  have hint1 : Integrable (fun t => x.1 t ^ (E.P + 1)) := hreg1.energy
  have hint2 : Integrable (fun y => x.2 y ^ (E.Q + 1)) := hreg2.energy
  have hpos1 : 0 < ∫ t, x.1 t ^ (E.P + 1) := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hx1_pos t) _).le) hint1).mpr ?_
    have hsupp : Function.support (fun t => x.1 t ^ (E.P + 1)) = univ := by
      ext t; simp [(Real.rpow_pos_of_pos (hx1_pos t) _).ne']
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  -- Equality of energies via Tonelli/Fubini on `G(t - y) * u(t)^P * v(y)^Q`
  have heq1 : ∀ t, x.1 t = ∫ y, p.G (t - y) * x.2 y ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields] at h
    change x.1 t = ∫ z, p.G z * x.2 (t - z) ^ E.Q at h
    rw [h, ← integral_sub_left_eq_self (fun z => p.G z * x.2 (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have heq2 : ∀ y, x.2 y = ∫ t, p.G (t - y) * x.1 t ^ E.P := fun y => by
    have h := congrFun (congrArg Prod.snd hc.1) y
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
    change x.2 y = ∫ z, p.G z * x.1 (y + z) ^ E.P at h
    rw [h, ← integral_sub_right_eq_self (fun z => p.G z * x.1 (y + z) ^ E.P) y]
    simp_rw [add_sub_cancel]
  have hG_nn : ∀ w, 0 ≤ p.G w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hG_meas : Measurable p.G := measurable_sphericalLag _ _ _ _
  have hG_int : Integrable p.G := k.integrable
  obtain ⟨Bu, hBu⟩ := hreg1.bdd
  obtain ⟨Bv, hBv⟩ := hreg2.bdd
  have hBv' : ∀ t, ‖x.2 t‖ ≤ Bv := hBv
  have hBv0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv' 0)
  have hprod_meas : Measurable (fun q : ℝ × ℝ => p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q) :=
    ((hG_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((x.1.continuous.measurable.pow_const E.P).comp measurable_fst)).mul
      ((x.2.continuous.measurable.pow_const E.Q).comp measurable_snd)
  have hprod_nn : ∀ q : ℝ × ℝ, 0 ≤ p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q := fun q =>
    mul_nonneg (mul_nonneg (hG_nn _) (Real.rpow_pos_of_pos (hx1_pos q.1) _).le)
      (Real.rpow_pos_of_pos (hx2_pos q.2) _).le
  have hprod_int : Integrable (fun q : ℝ × ℝ => p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q)
      (volume.prod volume) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ?_, ?_⟩
    · refine ((hG_int.comp_sub_left t).const_mul (x.1 t ^ E.P * Bv ^ E.Q)).mono'
        (hprod_meas.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (hprod_nn (t, y))]
      have hvle : x.2 y ^ E.Q ≤ Bv ^ E.Q :=
        Real.rpow_le_rpow (hx2_pos y).le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBv' y)) hQ.le
      calc p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q
          ≤ p.G (t - y) * x.1 t ^ E.P * Bv ^ E.Q :=
            mul_le_mul_of_nonneg_left hvle (mul_nonneg (hG_nn _) (Real.rpow_pos_of_pos (hx1_pos t) _).le)
        _ = x.1 t ^ E.P * Bv ^ E.Q * p.G (t - y) := by ring
    · refine hint1.congr (ae_of_all _ fun t => ?_)
      have hinner : (∫ y, ‖p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q‖) = x.1 t ^ (E.P + 1) := by
        simp_rw [Real.norm_of_nonneg (hprod_nn (t, _))]
        have hpull : (fun y => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
            fun y => x.1 t ^ E.P * (p.G (t - y) * x.2 y ^ E.Q) := by ext y; ring
        rw [hpull, integral_const_mul, ← heq1 t, Real.rpow_add_one (hx1_pos t).ne']
      exact hinner.symm
  have hE_eq : (∫ t, x.1 t ^ (E.P + 1)) = ∫ y, x.2 y ^ (E.Q + 1) := by
    have hL : (∫ q : ℝ × ℝ, p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q ∂(volume.prod volume)) =
        ∫ t, x.1 t ^ (E.P + 1) := by
      rw [integral_prod _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      have hpull : (fun y => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
          fun y => x.1 t ^ E.P * (p.G (t - y) * x.2 y ^ E.Q) := by ext y; ring
      rw [hpull, integral_const_mul, ← heq1 t, Real.rpow_add_one (hx1_pos t).ne']
    have hR : (∫ q : ℝ × ℝ, p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q ∂(volume.prod volume)) =
        ∫ y, x.2 y ^ (E.Q + 1) := by
      rw [integral_prod_symm _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hpull : (fun t => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
          fun t => x.2 y ^ E.Q * (p.G (t - y) * x.1 t ^ E.P) := by ext t; ring
      rw [hpull, integral_const_mul, ← heq2 y, Real.rpow_add_one (hx2_pos y).ne']
    exact hL.symm.trans hR
  exact ⟨hreg1, hreg2, hlog1, hlog2, hint1, hint2, hpos1, hE_eq⟩

/-- Physical solution `(U, V)` on `ℝⁿ` unrolled from a cylinder profile `x : TailsAndChart.Fields`. -/
def physicalPairOfFields {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) : Pair n :=
  (fun y => Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖,
   fun y => Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) ‖y‖)

/-- Unit-normalized optimizer `(f₁, f₂)` associated with a cylinder profile `x : TailsAndChart.Fields`. -/
def optimizerOfFields {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) : Pair n :=
  let U := (physicalPairOfFields E x).1
  let V := (physicalPairOfFields E x).2
  let E_tot := ∫ z, U z ^ (E.P + 1)
  (fun z => E_tot ^ (-(1 / E.p)) * U z ^ E.P,
   fun z => E_tot ^ (-(1 / E.r)) * V z ^ E.Q)

/-- Polar integration on `Space n` for nonnegative measurable radial functions `f ‖y‖`
expressed in logarithmic coordinate `t = log ‖y‖`. -/
theorem lintegral_radial_log {n : ℕ} [Nonempty (Fin n)] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Space n, f ‖y‖) =
      (volume : Measure (Space n)).toSphere univ *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * f (Real.exp t) := by
  let μ := (volume : Measure (Space n))
  let ν := Measure.volumeIoiPow (n - 1)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  have h1 : (∫⁻ y : Space n, f ‖y‖) =
      ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν := by
    have hc : (∫⁻ y : Space n, f ‖y‖) =
        ∫⁻ y : ({(0 : Space n)}ᶜ : Set (Space n)), f ‖(y : Space n)‖ ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun y => f ‖y‖),
        restrict_compl_singleton]
    rw [hc, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p => f p.2)]
    refine lintegral_congr fun y => ?_
    simp [homeomorphUnitSphereProd]
  rw [h1, lintegral_prod (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) => f p.2)
    (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
  simp only [lintegral_const]
  rw [mul_comm]
  congr 1
  -- Evaluate `∫⁻ r : Ioi 0, f r ∂volumeIoiPow (n - 1)` via `exp : ℝ → (0, ∞)`
  have h2 : (∫⁻ r : Ioi (0 : ℝ), f r ∂ν) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * f r := by
    unfold ν Measure.volumeIoiPow
    rw [lintegral_withDensity_eq_lintegral_mul₀
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
        (g := fun r : Ioi (0 : ℝ) => f r)
        ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
        (hf.comp measurable_subtype_coe).aemeasurable]
    simp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * f r)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
      cases n with
      | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
      | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
    rw [hpow]
  rw [h2]
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * f r)
  rw [image_univ, Real.range_exp, setLIntegral_univ] at he
  rw [he]
  refine lintegral_congr fun t => ?_
  have ht := Real.exp_pos t
  rw [abs_of_pos ht, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, ← Real.exp_mul, ← Real.exp_add]
  congr 3
  ring

/-- Bochner polar integration on `Space n` for a radial function `f ‖y‖` in log coordinate `t`. -/
theorem integral_radial_log {n : ℕ} [Nonempty (Fin n)] (f : ℝ → ℝ) :
    (∫ y : Space n, f ‖y‖) =
      (volume : Measure (Space n)).toSphere.real univ *
        ∫ t : ℝ, Real.exp ((n : ℝ) * t) * f (Real.exp t) := by
  let μ := (volume : Measure (Space n))
  let ν := Measure.volumeIoiPow (n - 1)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  have h1 : (∫ y : Space n, f ‖y‖) = ∫ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν := by
    have hc : (∫ y : Space n, f ‖y‖) =
        ∫ y : ({(0 : Space n)}ᶜ : Set (Space n)), f ‖(y : Space n)‖ ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun y => f ‖y‖),
        restrict_compl_singleton]
    rw [hc, ← mp.integral_comp (Homeomorph.measurableEmbedding _) (fun p => f p.2)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [homeomorphUnitSphereProd]
  have hprod : (∫ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν) =
      μ.toSphere.real univ * ∫ r : Ioi (0 : ℝ), f r ∂ν := by
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one] using
      integral_prod_mul (μ := μ.toSphere) (ν := ν) (f := fun _ : Metric.sphere (0 : Space n) 1 => (1 : ℝ))
        (g := fun r : Ioi (0 : ℝ) => f r)
  rw [h1, hprod]
  congr 1
  have h2 : (∫ r : Ioi (0 : ℝ), f r ∂ν) =
      ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * f r := by
    unfold ν Measure.volumeIoiPow
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (ENNReal.ofReal (r ^ (n - 1))).toReal • f r)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have hpow : (r : ℝ) ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      have hr0 : 0 < r := mem_Ioi.mp hr
      rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
      cases n with
      | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
      | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
    rw [hpow]
  rw [h2]
  have he := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => r ^ ((n : ℝ) - 1) * f r)
  rw [image_univ, Real.range_exp, setIntegral_univ] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have ht := Real.exp_pos t
  rw [abs_of_pos ht, smul_eq_mul, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

private lemma row_of_cyl_conv {n : ℕ} [Nonempty (Fin n)] (hn : 1 ≤ n)
    {l β γ A B Q_p : ℝ} {u v : C₀(ℝ, ℝ)} {U V : Space n → ℝ}
    (hl : 0 < l) (_hQp : 0 < Q_p) (hAB : A + B = l) (hBQ : (B + γ) * (Q_p + 1) = (n : ℝ))
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ s, 0 < v s)
    (hU : ∀ y : Space n, y ≠ 0 → U y = ‖y‖ ^ (-(A + β)) * u (Real.log ‖y‖))
    (hV : ∀ y : Space n, y ≠ 0 → V y = ‖y‖ ^ (-(B + γ)) * v (Real.log ‖y‖))
    (hconv : ∀ t, u t = ∫ s, MovingPlanes.sphericalLag l A B (SecantSpectrum.standardPole n) (t - s) * v s ^ Q_p) :
    MovingPlanes.Row l β γ Q_p U V := by
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro y hy
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let e₀ := SecantSpectrum.standardPole n
  let F : ℝ → ℝ := fun r => r ^ (-γ) * (r ^ (-(B + γ)) * v (Real.log r)) ^ Q_p
  have hF_src : ∀ w : Space n, w ≠ 0 → MovingPlanes.source γ Q_p V w = F ‖w‖ := fun w hw => by
    simp only [MovingPlanes.source, F, hV w hw]
  have hX_eq : MovingPlanes.X l γ Q_p V y =
      ∫ w, riesz l (‖y‖ • e₀) w * F ‖w‖ := by
    unfold MovingPlanes.X
    have hae : (fun w => riesz l y w * MovingPlanes.source γ Q_p V w) =ᵐ[volume]
        fun w => riesz l y w * F ‖w‖ := by
      filter_upwards [volume.ae_ne (0 : Space n)] with w hw
      rw [hF_src w hw]
    rw [integral_congr_ae hae]
    exact Rearrangement.riesz_radial he l F y
  set t := Real.log ‖y‖
  have het : Real.exp t = ‖y‖ := Real.exp_log hny
  have hF_exp : ∀ s : ℝ, F (Real.exp s) = Real.exp ((B - (n : ℝ)) * s) * v s ^ Q_p := fun s => by
    dsimp only [F]
    have hes : 0 < Real.exp s := Real.exp_pos s
    rw [Real.log_exp, Real.mul_rpow (Real.rpow_pos_of_pos hes _).le (hv_pos s).le,
      ← Real.rpow_mul hes.le, ← mul_assoc, ← Real.rpow_add hes, Real.rpow_def_of_pos hes, Real.log_exp]
    congr 2
    linear_combination -s * hBQ
  have hG_int_row : Integrable (fun s => MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p) := by
    apply Integrable.of_integral_ne_zero
    exact (hconv t).symm.trans_ne (hu_pos t).ne'
  have hF_int_y : Integrable (fun w : Space n => riesz l (Real.exp t • e₀) w * F ‖w‖) := by
    have hmF : Measurable F := by unfold F; fun_prop
    have hm_int : Measurable (fun w : Space n => riesz l (Real.exp t • e₀) w * F ‖w‖) := by
      unfold riesz; exact ((measurable_const.sub measurable_id).norm.pow_const _).mul (hmF.comp measurable_norm)
    refine ⟨hm_int.aestronglyMeasurable, ?_⟩
    let μ := (volume : Measure (Space n))
    let ν := Measure.volumeIoiPow (n - 1)
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    have mp := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at mp
    have hc : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
        ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ),
          ‖riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n)) * F p.2‖ₑ
          ∂μ.toSphere.prod ν := by
      have hc0 : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
          ∫⁻ w : ({(0 : Space n)}ᶜ : Set (Space n)),
            ‖riesz l (Real.exp t • e₀) (w : Space n) * F ‖(w : Space n)‖‖ₑ
            ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl
          (fun w : Space n => ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ), restrict_compl_singleton]
      rw [hc0, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
      refine lintegral_congr fun w => ?_
      have hw0 : (w : Space n) ≠ 0 := w.2
      simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hν_ae : ∀ᵐ r : Ioi (0 : ℝ) ∂ν, (r : ℝ) ≠ Real.exp t := by
      have hsub : ({⟨Real.exp t, Real.exp_pos t⟩} : Set (Ioi (0 : ℝ))) = Subtype.val ⁻¹' {Real.exp t} := by
        ext r; simp [Subtype.ext_iff]
      change ν {r : Ioi (0 : ℝ) | ¬ (r : ℝ) ≠ Real.exp t} = 0
      simp only [not_not]
      have hset : {r : Ioi (0 : ℝ) | (r : ℝ) = Real.exp t} = {⟨Real.exp t, Real.exp_pos t⟩} := by
        ext r; simp [Subtype.ext_iff]
      rw [hset]
      unfold ν Measure.volumeIoiPow
      apply withDensity_absolutelyContinuous
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => MeasurableSet.subtype_image measurableSet_Ioi hs) _ (measurableSet_singleton _), hsub]
      exact measure_mono_null (image_preimage_subset _ _) (measure_singleton _)
    have hpol : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
        ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) ∂ν := by
      rw [hc, lintegral_prod_symm]
      · refine lintegral_congr_ae ?_
        filter_upwards [hν_ae] with r hrt
        have hr_pos : 0 < (r : ℝ) := r.2
        have hFr_nn : 0 ≤ F r := mul_nonneg (Real.rpow_nonneg hr_pos.le _)
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (hv_pos _).le) _)
        have hpull : (fun θ : Metric.sphere (0 : Space n) 1 =>
            ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n)) * F r‖ₑ) =
            fun θ : Metric.sphere (0 : Space n) 1 =>
              ENNReal.ofReal (F r) * ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ := by
          ext θ; rw [enorm_mul, Real.enorm_eq_ofReal hFr_nn, mul_comm]
        rw [hpull, lintegral_const_mul'']
        · have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          have hgap : 0 < |Real.exp t - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hrt))
          have hint_θ : Integrable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) μ.toSphere := by
            refine Integrable.of_bound hm_θ.aestronglyMeasurable (|Real.exp t - (r : ℝ)| ^ (-l)) (ae_of_all _ fun θ => ?_)
            unfold riesz
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hlow : |Real.exp t - (r : ℝ)| ≤ ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have h1 := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at h1
              exact h1
            exact Real.rpow_le_rpow_of_nonpos hgap hlow (neg_nonpos.mpr hl.le)
          have hlin : (∫⁻ θ : Metric.sphere (0 : Space n) 1,
              ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ ∂μ.toSphere) =
              ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r) := by
            have h1 : (fun θ : Metric.sphere (0 : Space n) 1 =>
                ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ) =
                fun θ : Metric.sphere (0 : Space n) 1 =>
                  ENNReal.ofReal (riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
              ext θ; exact Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
            rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => Real.rpow_nonneg (norm_nonneg _) _)]
            unfold SecantSpectrum.haarKernel SecantSpectrum.surface
            rfl
          rw [hlin, ← ENNReal.ofReal_mul hFr_nn, mul_comm (F r)]
        · have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          exact hm_θ.enorm.aemeasurable
      · have hm_prod : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
            riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n)) * F p.2) := by
          have hm1 : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
              riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n))) := by
            unfold riesz; fun_prop
          exact hm1.mul (hmF.comp (measurable_subtype_coe.comp measurable_snd))
        exact hm_prod.enorm.aemeasurable
    unfold HasFiniteIntegral
    rw [hpol]
    have h2 : (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) ∂ν) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((n : ℝ) - 1)) *
          ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) := by
      unfold ν Measure.volumeIoiPow
      have hK_meas : Measurable (fun r : ℝ => (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r) :=
        (SecantSpectrum.haar_measurable e₀ l).of_uncurry_left
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
          (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))
          ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
          (((hK_meas.mul hmF).ennreal_ofReal).comp measurable_subtype_coe).aemeasurable]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
        rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
        cases n with
        | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
        | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
      rw [hpow]
    rw [h2]
    have hexp := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
      Real.exp_injective.injOn (fun r => ENNReal.ofReal (r ^ ((n : ℝ) - 1)) *
        ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))
    rw [image_univ, Real.range_exp, setLIntegral_univ] at hexp
    rw [hexp]
    have h_ae_s : (fun s : ℝ => ENNReal.ofReal |Real.exp s| * (ENNReal.ofReal (Real.exp s ^ ((n : ℝ) - 1)) *
        ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) * F (Real.exp s)))) =ᵐ[volume]
        fun s : ℝ => ENNReal.ofReal (Real.exp (-A * t) * (MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p)) := by
      filter_upwards [volume.ae_ne t] with s hst
      have hs := Real.exp_pos s
      rw [abs_of_pos hs, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hs.le _))]
      congr 1
      rw [← Real.exp_mul, ← Real.exp_add, show s + s * ((n : ℝ) - 1) = (n : ℝ) * s by ring, hF_exp s]
      have hlag := haarKernel_eq_sphericalLag he hAB (ne_comm.mp hst)
      calc Real.exp ((n : ℝ) * s) * ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) *
            (Real.exp ((B - (n : ℝ)) * s) * v s ^ Q_p))
          = Real.exp (-A * t) * ((Real.exp (A * t) * Real.exp (B * s) *
              (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s)) * v s ^ Q_p) := by
            have hexp_eq : Real.exp ((n : ℝ) * s) * Real.exp ((B - (n : ℝ)) * s) = Real.exp (-A * t) * (Real.exp (A * t) * Real.exp (B * s)) := by
              simp only [← Real.exp_add]; congr 1; ring
            linear_combination (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) * v s ^ Q_p * hexp_eq
        _ = Real.exp (-A * t) * (MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p) := by
            rw [hlag]
    rw [lintegral_congr_ae h_ae_s, ← ofReal_integral_eq_lintegral_ofReal (hG_int_row.const_mul (Real.exp (-A * t)))
      (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (mul_nonneg (MovingPlanes.sphericalLag_nonneg _ _ _ _ _) (Real.rpow_pos_of_pos (hv_pos s) _).le))]
    exact ENNReal.ofReal_lt_top
  have hB_eq := MovingPlanes.B_eq_lag (n := n) (l := l) (a := B)
    (e := e₀) (F := F) (f := fun s => v s ^ Q_p) he hF_exp t hF_int_y
  have hX_val : MovingPlanes.X l γ Q_p V y = Real.exp (-A * t) * u t := by
    rw [hX_eq, ← het]
    have hB_def : MovingPlanes.B l F e₀ t =
        Real.exp (l * t) * ∫ w, riesz l (Real.exp t • e₀) w * F ‖w‖ := rfl
    have hlB : l - B = A := by linarith
    rw [hlB] at hB_eq
    have hB_val : MovingPlanes.B l F e₀ t = Real.exp (B * t) * u t := by
      have h1 := congrArg (Real.exp (B * t) * ·) hB_eq
      rw [← mul_assoc, ← Real.exp_add, show B * t + -B * t = 0 by ring, Real.exp_zero, one_mul] at h1
      rw [h1, MovingPlanes.lag, ← hconv t]
    have h1 := congrArg (Real.exp (-l * t) * ·) (hB_def.symm.trans hB_val)
    rw [← mul_assoc, ← Real.exp_add, show -l * t + l * t = 0 by ring,
      Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at h1
    rw [h1]
    congr 2
    linear_combination t * hAB
  rw [hU y hy, hX_val, ← het, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
    Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Every `x ∈ TailsAndChart.fiber (cylOfExponents E)` unrolls to a pointwise physical solution
satisfying BOTH `E.solves (physicalPairOfFields E x)` and `MovingPlanes.Row` off `0`
(valid for ALL `E : Exponents n`, including `min(P, Q) < 1`!). -/
theorem solves_of_fiber {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let z := physicalPairOfFields E x
    E.solves z ∧
    MovingPlanes.Regular z.1 ∧ MovingPlanes.Regular z.2 ∧
    MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q z.1 z.2 ∧
    MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P z.2 z.1 := by
  have : Nonempty (Fin n) := LiebExistence.finNonempty E
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  obtain ⟨hreg1, hreg2, _, _, hint1, hint2, _, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨hc, hf, hv, _, _⟩ := hx
  let z := physicalPairOfFields E x
  -- Pointwise formula `z.1 y = ‖y‖^(-E.a) * x.1 (log ‖y‖)` for `y ≠ 0`
  have hz1_eq : ∀ y : Space n, y ≠ 0 → z.1 y = ‖y‖ ^ (-E.a) * x.1 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [z, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hz2_eq : ∀ y : Space n, y ≠ 0 → z.2 y = ‖y‖ ^ (-E.b) * x.2 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [z, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hReg1 : MovingPlanes.Regular z.1 := by
    refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
    · rw [hz1_eq y hy]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (hf.pos _)
    · simp only [z, physicalPairOfFields, Secant.physical, Secant.factor]
      exact (measurable_norm.pow_const (-E.β)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
    · have hcont : ContinuousAt (fun w : Space n => ‖w‖ ^ (-E.a) * x.1 (Real.log ‖w‖)) y :=
        ((continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))).mul
          (x.1.continuous.continuousAt.comp (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hy))))
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_id.eventually_ne (show id y ≠ (0 : Space n) from hy)] with w hw
      exact hz1_eq w hw
  have hReg2 : MovingPlanes.Regular z.2 := by
    refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
    · rw [hz2_eq y hy]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (hv.pos _)
    · simp only [z, physicalPairOfFields, Secant.physical, Secant.factor]
      exact (measurable_norm.pow_const (-E.γ)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
    · have hcont : ContinuousAt (fun w : Space n => ‖w‖ ^ (-E.b) * x.2 (Real.log ‖w‖)) y :=
        ((continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))).mul
          (x.2.continuous.continuousAt.comp (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hy))))
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_id.eventually_ne (show id y ≠ (0 : Space n) from hy)] with w hw
      exact hz2_eq w hw
  -- MemLp via `lintegral_radial_log`
  have hmem1 : MemLp z.1 (ENNReal.ofReal (E.P + 1)) volume := by
    have hP1 : 0 < E.P + 1 := by linarith
    refine ⟨hReg1.meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hP1).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hP1.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_ae : (fun y : Space n => ‖z.1 y‖ₑ ^ (E.P + 1)) =ᵐ[volume]
        fun y : Space n => ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)) * x.1 (Real.log ‖y‖) ^ (E.P + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hfx : 0 < x.1 (Real.log ‖y‖) := hf.pos _
      rw [hz1_eq y hy, Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_pos_of_pos hny _).le hfx.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hny _).le hfx.le) hP1.le,
        Real.mul_rpow (Real.rpow_pos_of_pos hny _).le hfx.le, ← Real.rpow_mul hny.le]
      have haP1 : -E.a * (E.P + 1) = -(n : ℝ) := by
        unfold Exponents.a; field_simp [hP1.ne']
      rw [haP1]
    rw [lintegral_congr_ae h_ae]
    let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-(n : ℝ)) * x.1 (Real.log r) ^ (E.P + 1))
    have hg_meas : Measurable g :=
      ((measurable_id.pow_const (-(n : ℝ))).mul
        ((x.1.continuous.measurable.comp Real.measurable_log).pow_const (E.P + 1))).ennreal_ofReal
    change (∫⁻ y : Space n, g ‖y‖) ≠ ⊤
    rw [lintegral_radial_log hg_meas]
    refine ENNReal.mul_ne_top (measure_lt_top _ _).ne ?_
    have hsimp : (fun t : ℝ => ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * g (Real.exp t)) =
        fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1)) := by
      ext t
      dsimp only [g]
      rw [Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + t * -(n : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    rw [hsimp, ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hf.pos t) _).le)]
    exact ENNReal.ofReal_ne_top
  have hmem2 : MemLp z.2 (ENNReal.ofReal (E.Q + 1)) volume := by
    have hQ1 : 0 < E.Q + 1 := by linarith
    refine ⟨hReg2.meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hQ1).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hQ1.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_ae : (fun y : Space n => ‖z.2 y‖ₑ ^ (E.Q + 1)) =ᵐ[volume]
        fun y : Space n => ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)) * x.2 (Real.log ‖y‖) ^ (E.Q + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hvx : 0 < x.2 (Real.log ‖y‖) := hv.pos _
      rw [hz2_eq y hy, Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_pos_of_pos hny _).le hvx.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hny _).le hvx.le) hQ1.le,
        Real.mul_rpow (Real.rpow_pos_of_pos hny _).le hvx.le, ← Real.rpow_mul hny.le]
      have hbQ1 : -E.b * (E.Q + 1) = -(n : ℝ) := by
        unfold Exponents.b; field_simp [hQ1.ne']
      rw [hbQ1]
    rw [lintegral_congr_ae h_ae]
    let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-(n : ℝ)) * x.2 (Real.log r) ^ (E.Q + 1))
    have hg_meas : Measurable g :=
      ((measurable_id.pow_const (-(n : ℝ))).mul
        ((x.2.continuous.measurable.comp Real.measurable_log).pow_const (E.Q + 1))).ennreal_ofReal
    change (∫⁻ y : Space n, g ‖y‖) ≠ ⊤
    rw [lintegral_radial_log hg_meas]
    refine ENNReal.mul_ne_top (measure_lt_top _ _).ne ?_
    have hsimp : (fun t : ℝ => ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * g (Real.exp t)) =
        fun t : ℝ => ENNReal.ofReal (x.2 t ^ (E.Q + 1)) := by
      ext t
      dsimp only [g]
      rw [Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + t * -(n : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    rw [hsimp, ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hv.pos t) _).le)]
    exact ENNReal.ofReal_ne_top
  -- Pointwise Row equations via `row_of_cyl_conv`!
  have hconv1 : ∀ t, x.1 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) (t - s) * x.2 s ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields, cylOfExponents] at h
    rw [h, ← integral_sub_left_eq_self (fun w => MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) w * x.2 (t - w) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have hconv2 : ∀ t, x.2 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
      (SecantSpectrum.standardPole n) (t - s) * x.1 s ^ E.P := fun t => by
    have h := congrFun (congrArg Prod.snd hc.1) t
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields, cylOfExponents] at h
    rw [h, ← integral_sub_right_eq_self (fun w => MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) w * x.1 (t + w) ^ E.P) t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [add_sub_cancel]
    congr 1
    unfold MovingPlanes.sphericalLag
    have habs : |s - t| = |t - s| := abs_sub_comm s t
    have hm1 : max (s - t) 0 = max (-(t - s)) 0 := by congr 1; ring
    have hm2 : max (-(s - t)) 0 = max (t - s) 0 := by congr 1; ring
    rw [habs, hm1, hm2]
    congr 2; ring
  have hAB_sum : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have hrow1 : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q z.1 z.2 :=
    row_of_cyl_conv hn hl hQ hAB_sum
      (by rw [sub_add_cancel]; unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne'])
      hf.pos hv.pos
      (fun y hy => by rw [sub_add_cancel]; exact hz1_eq y hy)
      (fun y hy => by rw [sub_add_cancel]; exact hz2_eq y hy)
      hconv1
  have hrow2 : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P z.2 z.1 :=
    row_of_cyl_conv hn hl hP (by linarith)
      (by rw [sub_add_cancel]; unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne'])
      hv.pos hf.pos
      (fun y hy => by rw [sub_add_cancel]; exact hz2_eq y hy)
      (fun y hy => by rw [sub_add_cancel]; exact hz1_eq y hy)
      hconv2
  have hsol : E.solves z := by
    refine ⟨?_, hmem1, hmem2, ?_, ?_⟩
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      exact ⟨hReg1.pos y hy, hReg2.pos y hy⟩
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hrow1 y hy]
      unfold MovingPlanes.X MovingPlanes.source Exponents.potential
      congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hrow2 y hy]
      unfold MovingPlanes.X MovingPlanes.source Exponents.potential
      congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
  exact ⟨hsol, hReg1, hReg2, hrow1, hrow2⟩

/-- Radial strict decrease of both unrolled potentials `X = unroll A x.1`, `Y = unroll B x.2`
for every element of the fiber `TailsAndChart.fiber (cylOfExponents E)`. -/
def FiberDecreasing {n : ℕ} (E : Exponents n) : Prop :=
  ∀ x ∈ TailsAndChart.fiber (cylOfExponents E),
    StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
    StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)

/-- In the weighted regime `0 < E.β + E.γ`, EVERY fiber element is automatically strictly
radially decreasing (`FiberDecreasing E`), with ZERO extra hypotheses (via Track 04)! -/
theorem fiberDecreasing_of_weighted {n : ℕ} (E : Exponents n) (hw : 0 < E.β + E.γ) :
    FiberDecreasing E := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  intro x hx
  obtain ⟨hsol, hReg1, hReg2, hrow1, hrow2⟩ := solves_of_fiber E hx
  obtain ⟨_, _, hX1, hX2⟩ := MovingPlanes.symmetry_of_energy E hw hReg1 hReg2 hrow1 hrow2
    hsol.2.1 hsol.2.2.1
  have h1 := (MovingPlanes.radial_fields he (fun y hy => by
    have hp := hReg1.pos y hy
    rw [hrow1 y hy] at hp
    exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).le) hX1).1
  have h2 := (MovingPlanes.radial_fields he (fun y hy => by
    have hp := hReg2.pos y hy
    rw [hrow2 y hy] at hp
    exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).le) hX2).1
  have hu1 : EqOn (SecantSpectrum.unroll (E.a - E.β) x.1)
      (MovingPlanes.ray (SecantSpectrum.standardPole n) (MovingPlanes.X ((n : ℝ) - E.α) E.γ E.Q (physicalPairOfFields E x).2)) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hnm : ‖r • SecantSpectrum.standardPole n‖ = r := by
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    have hr1 := hrow1 (r • SecantSpectrum.standardPole n) hre
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm] at hr1
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-E.β)).ne' hr1
  have hu2 : EqOn (SecantSpectrum.unroll (E.b - E.γ) x.2)
      (MovingPlanes.ray (SecantSpectrum.standardPole n) (MovingPlanes.X ((n : ℝ) - E.α) E.β E.P (physicalPairOfFields E x).1)) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hnm : ‖r • SecantSpectrum.standardPole n‖ = r := by
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    have hr2 := hrow2 (r • SecantSpectrum.standardPole n) hre
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm] at hr2
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-E.γ)).ne' hr2
  exact ⟨h1.congr hu1.symm, h2.congr hu2.symm⟩

/-- Minimal Phase 2B unweighted centering contract (`β = γ = 0`): every finite-energy positive
solution admits a common center `x₀` around which it is regular, solves both pointwise rows,
and is strictly radially decreasing. -/
def UnweightedCentering {n : ℕ} (E : Exponents n) : Prop :=
  ∀ {z : Pair n}, E.solves z →
    ∃ (x₀ : Space n) (U V : Space n → ℝ),
      (fun x => z.1 (x + x₀)) =ᵐ[volume] U ∧ (fun x => z.2 (x + x₀)) =ᵐ[volume] V ∧
      MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧ MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U ∧
      MovingPlanes.RadialStrict U ∧ MovingPlanes.RadialStrict V

/-- In the unweighted regime (`E.β = 0, E.γ = 0`), `UnweightedCentering E` immediately yields
`FiberDecreasing E` (any radial fiber profile must have center `x₀ = 0`). -/
theorem fiberDecreasing_of_unweightedCentering {n : ℕ} (E : Exponents n)
    (hβ : E.β = 0) (hγ : E.γ = 0) (hc : UnweightedCentering E) :
    FiberDecreasing E := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  intro x hx
  obtain ⟨hsol, hReg1, hReg2, _, _⟩ := solves_of_fiber E hx
  obtain ⟨x₀, U, V, hU_ae, hV_ae, hRU, hRV, _, _, hSU, hSV⟩ := hc hsol
  -- Show `x₀ = 0` by comparing two points equidistant from `-x₀` with distinct norms!
  let O : Set (Space n) := ({(0 : Space n), -x₀} : Set (Space n))ᶜ
  have hO_open : IsOpen O := ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hcont_z1 : ContinuousOn (fun y => (physicalPairOfFields E x).1 (y + x₀)) O := by
    intro y hy
    have hy' : y + x₀ ≠ 0 := by
      intro h0; exact hy (Or.inr (eq_neg_of_add_eq_zero_left h0))
    exact ((hReg1.cont _ hy').comp (f := fun z => z + x₀) (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have hcont_z2 : ContinuousOn (fun y => (physicalPairOfFields E x).2 (y + x₀)) O := by
    intro y hy
    have hy' : y + x₀ ≠ 0 := by
      intro h0; exact hy (Or.inr (eq_neg_of_add_eq_zero_left h0))
    exact ((hReg2.cont _ hy').comp (f := fun z => z + x₀) (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have hcont_U : ContinuousOn U O := fun y hy =>
    (hRU.cont y (fun h0 => hy (Or.inl h0))).continuousWithinAt
  have hcont_V : ContinuousOn V O := fun y hy =>
    (hRV.cont y (fun h0 => hy (Or.inl h0))).continuousWithinAt
  have heqU : EqOn (fun y => (physicalPairOfFields E x).1 (y + x₀)) U O :=
    Measure.eqOn_open_of_ae_eq hU_ae.restrict hO_open hcont_z1 hcont_U
  have heqV : EqOn (fun y => (physicalPairOfFields E x).2 (y + x₀)) V O :=
    Measure.eqOn_open_of_ae_eq hV_ae.restrict hO_open hcont_z2 hcont_V
  have hx0 : x₀ = 0 := by
    by_contra hne
    have hnx0 : 0 < ‖x₀‖ := norm_pos_iff.mpr hne
    let y₁ : Space n := (-(1 / 2 : ℝ)) • x₀
    let y₂ : Space n := (-(3 / 2 : ℝ)) • x₀
    have h1 : y₁ + x₀ = (1 / 2 : ℝ) • x₀ := by dsimp only [y₁]; module
    have h2 : y₂ + x₀ = (-(1 / 2 : ℝ)) • x₀ := by dsimp only [y₂]; module
    have hy1_O : y₁ ∈ O := by
      rintro (h0 | hneg)
      · have := congrArg norm h0
        simp only [y₁, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          norm_zero] at this
        linarith
      · have hsub : (1 / 2 : ℝ) • x₀ = 0 := by
          have := congrArg (· + x₀) hneg
          simp only [neg_add_cancel] at this
          rw [h1] at this
          exact this
        have := congrArg norm hsub
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_zero] at this
        linarith
    have hy2_O : y₂ ∈ O := by
      rintro (h0 | hneg)
      · have := congrArg norm h0
        simp only [y₂, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          norm_zero] at this
        linarith
      · have hsub : (-(1 / 2 : ℝ)) • x₀ = 0 := by
          have := congrArg (· + x₀) hneg
          simp only [neg_add_cancel] at this
          rw [h2] at this
          exact this
        have := congrArg norm hsub
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          norm_zero] at this
        linarith
    have hnorm_eq : ‖y₁ + x₀‖ = ‖y₂ + x₀‖ := by
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have hUeq : U y₁ = U y₂ := by
      rw [← heqU hy1_O, ← heqU hy2_O]
      simp only [physicalPairOfFields, hnorm_eq]
    have hlt : ‖y₁‖ < ‖y₂‖ := by
      simp only [y₁, y₂, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    exact (hSU.2 y₁ y₂ (fun h0 => hy1_O (Or.inl h0)) hlt).ne' hUeq
  -- With `x₀ = 0`, `unroll (E.a - E.β) x.1 r = U (r • e₀)` for all `r > 0`
  subst hx0
  have h1 := (MovingPlanes.radial_fields he hRU.pos hSU).1
  have h2 := (MovingPlanes.radial_fields he hRV.pos hSV).1
  have hu1 : EqOn (SecantSpectrum.unroll (E.a - E.β) x.1) (MovingPlanes.ray (SecantSpectrum.standardPole n) U) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hmemO : r • SecantSpectrum.standardPole n ∈ O := by simp [O, hre]
    have h := heqU hmemO
    simp only [add_zero, physicalPairOfFields, Secant.physical, Secant.factor, hβ, neg_zero,
      Real.rpow_zero, one_mul, norm_smul, he, Real.norm_of_nonneg hr.le, mul_one] at h
    rw [hβ]
    exact h
  have hu2 : EqOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (MovingPlanes.ray (SecantSpectrum.standardPole n) V) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hmemO : r • SecantSpectrum.standardPole n ∈ O := by simp [O, hre]
    have h := heqV hmemO
    simp only [add_zero, physicalPairOfFields, Secant.physical, Secant.factor, hγ, neg_zero,
      Real.rpow_zero, one_mul, norm_smul, he, Real.norm_of_nonneg hr.le, mul_one] at h
    rw [hγ]
    exact h
  exact ⟨h1.congr hu1.symm, h2.congr hu2.symm⟩

end PolarAndFiber

/-! ### Section 2.3: `RadialData`, `RadialLaw`, and Log-Space Unitary Equivalences -/

section RadialDataAndUnitary

/-- Probability, atomless, positive-support, and full-support properties of `TailsAndChart.firstMarginal`. -/
lemma firstMarginal_props {u : C₀(ℝ, ℝ)} {P M : ℝ}
    (hu_pos : ∀ t, 0 < u t) (hint : Integrable (fun t => u t ^ (P + 1)))
    (hM : 0 < M) (hMeq : M = ∫ t, u t ^ (P + 1)) :
    let μ := TailsAndChart.firstMarginal u P M
    IsProbabilityMeasure μ ∧
    NullSingletonClass μ ∧
    (∀ᵐ r ∂μ, 0 < r) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)) := by
  intro μ
  have hw_meas : Measurable (fun t : ℝ => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) :=
    ((u.continuous.measurable.pow_const (P + 1)).div_const M).ennreal_ofReal
  have hw_pos : ∀ t : ℝ, 0 < ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M) := fun t =>
    ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (hu_pos t) _) hM)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [TailsAndChart.power]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const M)
        (ae_of_all _ fun t => div_nonneg (Real.rpow_pos_of_pos (hu_pos t) _).le hM.le),
      integral_div, ← hMeq, div_self hM.ne', ENNReal.ofReal_one]
  · refine ⟨fun a => ?_⟩
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp (measurableSet_singleton a)]
    apply withDensity_absolutelyContinuous
    refine measure_mono_null (t := {Real.log a}) ?_ (measure_singleton _)
    intro t ht
    rw [mem_preimage, mem_singleton_iff] at ht
    rw [mem_singleton_iff, ← ht, Real.log_exp]
  · exact (ae_map_iff Real.measurable_exp.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr
      (ae_of_all _ fun t => Real.exp_pos t)
  · intro a b ha hab
    have hb : 0 < b := ha.trans_lt hab
    let a' : ℝ := max a (b / 2)
    have ha'_pos : 0 < a' := lt_max_of_lt_right (half_pos hb)
    have ha'_lt_b : a' < b := max_lt hab (half_lt_self hb)
    have hsub : Ioo (Real.log a') (Real.log b) ⊆ Real.exp ⁻¹' (Ioo a b) := fun t ht => by
      have h1 : a' < Real.exp t := by rw [← Real.exp_log ha'_pos]; exact Real.exp_lt_exp.mpr ht.1
      have h2 : Real.exp t < b := by rw [← Real.exp_log hb]; exact Real.exp_lt_exp.mpr ht.2
      exact ⟨(le_max_left a (b / 2)).trans_lt h1, h2⟩
    have hvol_pos : 0 < volume (Ioo (Real.log a') (Real.log b)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.log_lt_log ha'_pos ha'_lt_b))
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp measurableSet_Ioo]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hw_meas]
    have hsupp : Function.support (fun t : ℝ => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) = univ := by
      ext t; simp [(hw_pos t).ne']
    rwa [hsupp, univ_inter]

/-- Reflection invariance of `lintegral` for radial kernels on `Space n`. -/
private lemma radial_lintegral {n : ℕ} (k f : ℝ → ℝ≥0∞) {x y : Space n} (h : ‖x‖ = ‖y‖) :
    (∫⁻ z, k ‖x - z‖ * f ‖z‖) = ∫⁻ z, k ‖y - z‖ * f ‖z‖ := by
  by_cases hxy : x = y
  · rw [hxy]
  · let a : Space n := ‖x - y‖⁻¹ • (x - y)
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have ha : ‖a‖ = 1 := by
      dsimp only [a]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), inv_mul_cancel₀ hxy_pos.ne']
    have href : Papers.arxiv_2607_05922.reflectMovingPlane a 0 x = y := by
      have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [h]
      have hinner : ⟪x, x - y⟫ = ‖x - y‖ ^ 2 / 2 := by
        have := norm_sub_sq_real x y
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      rw [Papers.arxiv_2607_05922.reflectMovingPlane_def, sub_zero]
      have hxa : ⟪x, a⟫ = ‖x - y‖ / 2 := by
        dsimp only [a]
        rw [real_inner_smul_right, hinner]
        field_simp [hxy_pos.ne']
      rw [hxa, smul_smul]
      have hc : 2 * (‖x - y‖ / 2) * ‖x - y‖⁻¹ = 1 := by field_simp [hxy_pos.ne']
      rw [hc, one_smul, sub_sub_cancel]
    have hp := Papers.arxiv_2607_05922.measurePreserving_reflectMovingPlane ha 0
    rw [← href, ← hp.lintegral_comp_emb (Papers.arxiv_2607_05922.measurableEmbedding_reflectMovingPlane ha 0)
      (fun z => k ‖Papers.arxiv_2607_05922.reflectMovingPlane a 0 x - z‖ * f ‖z‖)]
    refine lintegral_congr fun z => ?_
    have hz := Papers.arxiv_2607_05922.norm_reflectMovingPlane_sub_reflectMovingPlane ha 0 z 0
    have h0 : Papers.arxiv_2607_05922.reflectMovingPlane a 0 0 = 0 := by
      simp [Papers.arxiv_2607_05922.reflectMovingPlane_def]
    simp only [h0, sub_zero] at hz
    simp only [Papers.arxiv_2607_05922.norm_reflectMovingPlane_sub_reflectMovingPlane ha, hz]

/-- Canonical conditional kernel on `(0, ∞) × (0, ∞)` attached to `x ∈ fiber (cylOfExponents E)`. -/
def fiberKernel {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) (r s : ℝ) : ℝ :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  if 0 < r ∧ 0 < s then
    M * (SecantSpectrum.standardKernel E).K r s /
      (SecantSpectrum.unroll (E.a - E.β) x.1 r * SecantSpectrum.unroll (E.b - E.γ) x.2 s)
  else 0

lemma fiberKernel_exp {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) {t y : ℝ} (hne : t ≠ y) :
    fiberKernel E x (Real.exp t) (Real.exp y) =
      (∫ s, x.1 s ^ (E.P + 1)) * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := (Riesz.steinWeiss E.admissible).sumAB
  unfold fiberKernel SecantSpectrum.unroll cylOfExponents
  simp only [Real.exp_pos, and_self, ↓reduceIte, Real.log_exp]
  rw [← haarKernel_eq_sphericalLag he hAB hne, Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

lemma fiberKernel_measurable {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) :
    Measurable (Function.uncurry (fiberKernel E x)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hm : Measurable (fun p : ℝ × ℝ =>
      (∫ t, x.1 t ^ (E.P + 1)) * (SecantSpectrum.standardKernel E).K p.1 p.2 /
        (SecantSpectrum.unroll (E.a - E.β) x.1 p.1 * SecantSpectrum.unroll (E.b - E.γ) x.2 p.2)) :=
    (measurable_const.mul (SecantSpectrum.haar_measurable _ _)).div
      (((SecantSpectrum.unroll_measurable _ _).comp measurable_fst).mul
        ((SecantSpectrum.unroll_measurable _ _).comp measurable_snd))
  exact Measurable.ite hset hm measurable_const

lemma fiberKernel_nonneg {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) (r s : ℝ) :
    0 ≤ fiberKernel E x r s := by
  obtain ⟨_, _, _, _, _, _, hM, _⟩ := fiber_regular_and_energy E hx
  have ⟨_, hf, hv, _, _⟩ := hx
  unfold fiberKernel
  split_ifs with h
  · refine div_nonneg (mul_nonneg hM.le ?_) (mul_pos (mul_pos (Real.exp_pos _) (hf.pos _)) (mul_pos (Real.exp_pos _) (hv.pos _))).le
    exact integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- `Hardy.Law` for `fiberKernel E x` on the two probability marginals `firstMarginal`. -/
lemma fiberKernel_law {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    Hardy.Law (TailsAndChart.firstMarginal x.1 E.P M)
      (TailsAndChart.firstMarginal x.2 E.Q M) (fiberKernel E x) := by
  intro M
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  have hx_orig := hx
  obtain ⟨hc, hf, hv, _, _⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  obtain ⟨hprobμ, _, _, _⟩ := firstMarginal_props hx1_pos hint1 hM_pos rfl
  obtain ⟨hprobν, _, _, _⟩ := firstMarginal_props hx2_pos hint2 hM_pos hE_eq
  let w₁ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (TailsAndChart.power (E.P + 1) x.1 t / M)
  let w₂ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (TailsAndChart.power (E.Q + 1) x.2 y / M)
  have hw₁_meas : Measurable w₁ := ((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal
  have hw₂_meas : Measurable w₂ := ((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal
  have hrow_exp : ∀ t : ℝ, Integrable (fiberKernel E x (Real.exp t)) (TailsAndChart.firstMarginal x.2 E.Q M) ∧
      (∫ s, fiberKernel E x (Real.exp t) s ∂TailsAndChart.firstMarginal x.2 E.Q M) = 1 := fun t => by
    have heq1 : x.1 t = ∫ y, (cylOfExponents E).G (t - y) * x.2 y ^ E.Q := by
      have h := congrFun (congrArg Prod.fst hc.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    have hrow_int : Integrable (fun y => (cylOfExponents E).G (t - y) * x.2 y ^ E.Q) volume :=
      Integrable.of_integral_ne_zero (heq1.symm.trans_ne (hx1_pos t).ne')
    have hprod_ae : (fun y : ℝ => (w₂ y).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun y : ℝ => (x.1 t)⁻¹ * ((cylOfExponents E).G (t - y) * x.2 y ^ E.Q) := by
      filter_upwards [volume.ae_ne t] with y hyt
      rw [fiberKernel_exp E x (ne_comm.mp hyt)]
      dsimp only [w₂, TailsAndChart.power]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx2_pos y) _).le hM_pos.le),
        Real.rpow_add_one (hx2_pos y).ne']
      field_simp [hM_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']
    have hint_vol : Integrable (fun y : ℝ => (w₂ y).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) volume :=
      (hrow_int.const_mul (x.1 t)⁻¹).congr hprod_ae.symm
    have hint_wd : Integrable (fun y : ℝ => fiberKernel E x (Real.exp t) (Real.exp y)) (volume.withDensity w₂) :=
      (integrable_withDensity_iff_integrable_smul₀' hw₂_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hint_vol
    have hK_meas : Measurable (fiberKernel E x (Real.exp t)) :=
      (fiberKernel_measurable E x).comp (measurable_const.prodMk measurable_id)
    have hint_ν : Integrable (fiberKernel E x (Real.exp t)) (TailsAndChart.firstMarginal x.2 E.Q M) :=
      (integrable_map_measure hK_meas.aestronglyMeasurable Real.measurable_exp.aemeasurable).mpr hint_wd
    refine ⟨hint_ν, ?_⟩
    rw [TailsAndChart.firstMarginal, integral_map Real.measurable_exp.aemeasurable hK_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw₂_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae hprod_ae, integral_const_mul, ← heq1, inv_mul_cancel₀ (hx1_pos t).ne']
  have hcol_exp : ∀ y : ℝ, Integrable (fun r => fiberKernel E x r (Real.exp y)) (TailsAndChart.firstMarginal x.1 E.P M) ∧
      (∫ r, fiberKernel E x r (Real.exp y) ∂TailsAndChart.firstMarginal x.1 E.P M) = 1 := fun y => by
    have heq2 : x.2 y = ∫ t, (cylOfExponents E).G (t - y) * x.1 t ^ E.P := by
      have h := congrFun (congrArg Prod.snd hc.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (cylOfExponents E).G z * x.1 (y + z) ^ E.P at h
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (y + z) ^ E.P) y]
      simp_rw [add_sub_cancel]
    have hcol_int : Integrable (fun t => (cylOfExponents E).G (t - y) * x.1 t ^ E.P) volume :=
      Integrable.of_integral_ne_zero (heq2.symm.trans_ne (hx2_pos y).ne')
    have hprod_ae : (fun t : ℝ => (w₁ t).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun t : ℝ => (x.2 y)⁻¹ * ((cylOfExponents E).G (t - y) * x.1 t ^ E.P) := by
      filter_upwards [volume.ae_ne y] with t hty
      rw [fiberKernel_exp E x hty]
      dsimp only [w₁, TailsAndChart.power]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx1_pos t) _).le hM_pos.le),
        Real.rpow_add_one (hx1_pos t).ne']
      field_simp [hM_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']
    have hint_vol : Integrable (fun t : ℝ => (w₁ t).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) volume :=
      (hcol_int.const_mul (x.2 y)⁻¹).congr hprod_ae.symm
    have hint_wd : Integrable (fun t : ℝ => fiberKernel E x (Real.exp t) (Real.exp y)) (volume.withDensity w₁) :=
      (integrable_withDensity_iff_integrable_smul₀' hw₁_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hint_vol
    have hK_meas : Measurable (fun r => fiberKernel E x r (Real.exp y)) :=
      (fiberKernel_measurable E x).comp (measurable_id.prodMk measurable_const)
    have hint_μ : Integrable (fun r => fiberKernel E x r (Real.exp y)) (TailsAndChart.firstMarginal x.1 E.P M) :=
      (integrable_map_measure hK_meas.aestronglyMeasurable Real.measurable_exp.aemeasurable).mpr hint_wd
    refine ⟨hint_μ, ?_⟩
    rw [TailsAndChart.firstMarginal, integral_map Real.measurable_exp.aemeasurable hK_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw₁_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae hprod_ae, integral_const_mul, ← heq2, inv_mul_cancel₀ (hx2_pos y).ne']
  have hrow : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
      Hardy.Marginal (TailsAndChart.firstMarginal x.2 E.Q M) (fiberKernel E x r) := by
    have hpos_ae := (firstMarginal_props hx1_pos hint1 hM_pos rfl).2.2.1
    filter_upwards [hpos_ae] with r hr
    rw [← Real.exp_log hr]
    exact hrow_exp (Real.log r)
  have hcol : ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M,
      Hardy.Marginal (TailsAndChart.firstMarginal x.1 E.P M) (Function.swap (fiberKernel E x) s) := by
    have hpos_ae := (firstMarginal_props hx2_pos hint2 hM_pos hE_eq).2.2.1
    filter_upwards [hpos_ae] with s hs
    rw [← Real.exp_log hs]
    exact hcol_exp (Real.log s)
  have hjoint : Integrable (Function.uncurry (fiberKernel E x))
      ((TailsAndChart.firstMarginal x.1 E.P M).prod (TailsAndChart.firstMarginal x.2 E.Q M)) := by
    rw [integrable_prod_iff (fiberKernel_measurable E x).aestronglyMeasurable]
    refine ⟨hrow.mono fun r hr => hr.1, ?_⟩
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hrow] with r hr
    have hnn : ∀ s, ‖fiberKernel E x r s‖ = fiberKernel E x r s := fun s =>
      Real.norm_of_nonneg (fiberKernel_nonneg E hx_orig r s)
    dsimp only [Function.uncurry]
    simp_rw [hnn]
    exact hr.2.symm
  exact ⟨hjoint, hrow, hcol⟩

/-- Uniform `L^p × L^r` bilinear bound for `fiberKernel E x` on `(μ, ν)` for EVERY `E : Exponents n`
(including `min(P, Q) < 1` and `n = 1, β = γ = 0`), deduced directly from Track 01 `HlsLean.SteinWeiss.bilinear`! -/
lemma fiberKernel_bilinear {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let μ := TailsAndChart.firstMarginal x.1 E.P M
    let ν := TailsAndChart.firstMarginal x.2 E.Q M
    ∃ C_bil : ℝ≥0∞, C_bil ≠ ∞ ∧ ∀ (h k : ℝ → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h r * k s ∂ν ∂μ ≤
        C_bil * eLpNorm h (ENNReal.ofReal E.p) μ * eLpNorm k (ENNReal.ofReal E.r) ν := by
  intro M μ ν
  have : Nonempty (Fin n) := LiebExistence.finNonempty E
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hp0 : 0 < E.p := zero_lt_one.trans hid.p_gt
  have hr0 : 0 < E.r := zero_lt_one.trans hid.r_gt
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  have ⟨_, hf, hv, _, _⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hcrit : Riesz.Critical (Module.finrank ℝ (Space n)) E.α E.β E.γ E.p E.r := by
    rw [hdim]; exact E.admissible
  obtain ⟨C_sw, hC_sw_lt, hC_sw⟩ := HlsLean.SteinWeiss.bilinear (volume : Measure (Space n)) hcrit
  let ω : ℝ≥0∞ := (volume : Measure (Space n)).toSphere univ
  have hω_pos : 0 < ω := by
    have hreal : 0 < (volume : Measure (Space n)).toSphere.real univ := surface_real_univ_pos hn
    exact ENNReal.ofReal_pos.mpr hreal |>.trans_le (ENNReal.ofReal_toReal_le)
  have hω_top : ω ≠ ⊤ := (measure_lt_top _ _).ne
  have hωM_pos : 0 < ω * ENNReal.ofReal M := ENNReal.mul_pos hω_pos.ne' (ENNReal.ofReal_pos.mpr hM_pos).ne'
  have hωM_top : ω * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hω_top ENNReal.ofReal_ne_top
  let C_bil : ℝ≥0∞ := (ω * ENNReal.ofReal M)⁻¹ * C_sw * (ω * ENNReal.ofReal M) ^ (1 / E.p) * (ω * ENNReal.ofReal M) ^ (1 / E.r)
  have hC_bil_top : C_bil ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hC_sw_lt.ne) ?_) ?_
    · exact ENNReal.inv_ne_top.mpr hωM_pos.ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hωM_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hωM_top
  refine ⟨C_bil, hC_bil_top, fun h k hh hk => ?_⟩
  -- Reduce to measurable `h', k'` via `AEMeasurable.mk`
  let h' := hh.mk h
  let k' := hk.mk k
  have hh'_m : Measurable h' := hh.measurable_mk
  have hk'_m : Measurable k' := hk.measurable_mk
  have hh_eq : h =ᵐ[μ] h' := hh.ae_eq_mk
  have hk_eq : k =ᵐ[ν] k' := hk.ae_eq_mk
  have hLHS_eq : (∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h r * k s ∂ν ∂μ) =
      ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ := by
    refine lintegral_congr_ae (hh_eq.mono fun r hr => ?_)
    refine lintegral_congr_ae (hk_eq.mono fun s hs => ?_)
    dsimp only; rw [hr, hs]
  rw [hLHS_eq, eLpNorm_congr_ae hh_eq, eLpNorm_congr_ae hk_eq]
  -- Define radial test functions `F, G` on `Space n`
  let U := (physicalPairOfFields E x).1
  let V := (physicalPairOfFields E x).2
  have hU_m : Measurable U := by
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor]
    exact (measurable_norm.pow_const (-E.β)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
  have hV_m : Measurable V := by
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor]
    exact (measurable_norm.pow_const (-E.γ)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
  let F : Space n → ℝ≥0∞ := fun y => ENNReal.ofReal (U y ^ E.P) * h' ‖y‖
  let G : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal (V z ^ E.Q) * k' ‖z‖
  have hF_m : Measurable F := ((hU_m.pow_const E.P).ennreal_ofReal).mul (hh'_m.comp measurable_norm)
  have hG_m : Measurable G := ((hV_m.pow_const E.Q).ennreal_ofReal).mul (hk'_m.comp measurable_norm)
  have hU_exp : ∀ t : ℝ, U (Real.exp t • SecantSpectrum.standardPole n) = Real.exp (-E.a * t) * x.1 t := fun t => by
    have hnm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one]
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, hnm,
      Real.log_exp, ← mul_assoc, Real.rpow_def_of_pos (Real.exp_pos t), ← Real.exp_add]
    congr 2; ring
  have hV_exp : ∀ s : ℝ, V (Real.exp s • SecantSpectrum.standardPole n) = Real.exp (-E.b * s) * x.2 s := fun s => by
    have hnm : ‖Real.exp s • SecantSpectrum.standardPole n‖ = Real.exp s := by
      rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos s).le, mul_one]
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, hnm,
      Real.log_exp, ← mul_assoc, Real.rpow_def_of_pos (Real.exp_pos s), ← Real.exp_add]
    congr 2; ring
  have hPp : E.P * E.p = E.P + 1 := by
    have hp1 : E.p - 1 ≠ 0 := (sub_pos.mpr hid.p_gt).ne'
    unfold Exponents.P; field_simp [hp1]; ring
  have hQr : E.Q * E.r = E.Q + 1 := by
    have hr1 : E.r - 1 ≠ 0 := (sub_pos.mpr hid.r_gt).ne'
    unfold Exponents.Q; field_simp [hr1]; ring
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  -- Step 1: Identify `eLpNorm F p volume` and `eLpNorm G r volume`
  have hnormF : eLpNorm F (ENNReal.ofReal E.p) volume = (ω * ENNReal.ofReal M) ^ (1 / E.p) * eLpNorm h' (ENNReal.ofReal E.p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    let gF : ℝ → ℝ≥0∞ := fun r => (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r) ^ E.p
    have hgF_m : Measurable gF := by
      unfold gF Secant.physical Secant.factor
      exact ((((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P).ennreal_ofReal.mul hh'_m).pow_const E.p
    have hL : (∫⁻ y : Space n, F y ^ E.p) = ω * ∫⁻ t : ℝ, ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p := by
      change (∫⁻ y : Space n, gF ‖y‖) = _
      rw [lintegral_radial_log hgF_m]
      congr 1
      refine lintegral_congr fun t => ?_
      dsimp only [gF]
      have hexp_eq : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) = Real.exp (-E.a * t) * x.1 t := by
        simpa only [U, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one] using hU_exp t
      rw [hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hx1_pos t) _)),
        Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx1_pos t) _).le,
        ← Real.exp_mul, ← Real.rpow_mul (hx1_pos t).le, hPp, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      have h0 : (n : ℝ) * t + (-E.a * t * E.P) * E.p = 0 := by
        have : E.a * (E.P * E.p) = (n : ℝ) := by rw [hPp]; exact haP1
        linear_combination -t * this
      rw [h0, Real.exp_zero, one_mul]
    have hR : (∫⁻ r, h' r ^ E.p ∂μ) = (ENNReal.ofReal M)⁻¹ * ∫⁻ t : ℝ, ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p := by
      unfold μ TailsAndChart.firstMarginal
      rw [lintegral_map (hh'_m.pow_const E.p) Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M))
          (g := fun t : ℝ => h' (Real.exp t) ^ E.p)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.aemeasurable)
          ((hh'_m.comp Real.measurable_exp).pow_const E.p).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)⁻¹
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).ennreal_ofReal.mul
            ((hh'_m.comp Real.measurable_exp).pow_const E.p)).aemeasurable)]
      refine lintegral_congr fun t => ?_
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hx1_pos t) _).le, ENNReal.ofReal_inv_of_pos hM_pos, mul_comm (ENNReal.ofReal _)]
    rw [hL, hR, mul_assoc, ← mul_assoc (ENNReal.ofReal M),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hnormG : eLpNorm G (ENNReal.ofReal E.r) volume = (ω * ENNReal.ofReal M) ^ (1 / E.r) * eLpNorm k' (ENNReal.ofReal E.r) ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    simp only [enorm_eq_self]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    let gG : ℝ → ℝ≥0∞ := fun r => (ENNReal.ofReal ((Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q) * k' r) ^ E.r
    have hgG_m : Measurable gG := by
      unfold gG Secant.physical Secant.factor
      exact ((((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q).ennreal_ofReal.mul hk'_m).pow_const E.r
    have hL : (∫⁻ z : Space n, G z ^ E.r) = ω * ∫⁻ s : ℝ, ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r := by
      change (∫⁻ z : Space n, gG ‖z‖) = _
      rw [lintegral_radial_log hgG_m]
      congr 1
      refine lintegral_congr fun s => ?_
      dsimp only [gG]
      have hexp_eq : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp s) = Real.exp (-E.b * s) * x.2 s := by
        simpa only [V, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg (Real.exp_pos s).le, mul_one] using hV_exp s
      rw [hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx2_pos s).le, ← Real.exp_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hx2_pos s) _)),
        Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx2_pos s) _).le,
        ← Real.exp_mul, ← Real.rpow_mul (hx2_pos s).le, hQr, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      have h0 : (n : ℝ) * s + (-E.b * s * E.Q) * E.r = 0 := by
        have : E.b * (E.Q * E.r) = (n : ℝ) := by rw [hQr]; exact hbQ1
        linear_combination -s * this
      rw [h0, Real.exp_zero, one_mul]
    have hR : (∫⁻ s, k' s ^ E.r ∂ν) = (ENNReal.ofReal M)⁻¹ * ∫⁻ s : ℝ, ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r := by
      unfold ν TailsAndChart.firstMarginal
      rw [lintegral_map (hk'_m.pow_const E.r) Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M))
          (g := fun s : ℝ => k' (Real.exp s) ^ E.r)
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal.aemeasurable)
          ((hk'_m.comp Real.measurable_exp).pow_const E.r).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)⁻¹
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r)
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).ennreal_ofReal.mul
            ((hk'_m.comp Real.measurable_exp).pow_const E.r)).aemeasurable)]
      refine lintegral_congr fun s => ?_
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hx2_pos s) _).le, ENNReal.ofReal_inv_of_pos hM_pos, mul_comm (ENNReal.ofReal _)]
    rw [hL, hR, mul_assoc, ← mul_assoc (ENNReal.ofReal M),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  -- Step 2: Identify the bilinear form via polar disintegration and `radial_lintegral`!
  have hform_eq : ω * ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ =
      HlsLean.SteinWeiss.form volume (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (Space n)) E.α E.β E.γ) F G := by
    rw [hdim]
    -- Directly evaluate `form` by `lintegral_prod`
    have hRHS_fub : HlsLean.SteinWeiss.form volume (HlsLean.SteinWeiss.kernel n E.α E.β E.γ) F G =
        ∫⁻ y : Space n, (‖y‖ₑ ^ (-E.β) * F y) *
          (∫⁻ z : Space n, ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
      unfold HlsLean.SteinWeiss.form HlsLean.SteinWeiss.kernel
      have hm_sw : Measurable (fun p : Space n × Space n =>
          F p.1 * (‖p.1‖ₑ ^ (-E.β) * ‖p.1 - p.2‖ₑ ^ (E.α - (n : ℝ)) * ‖p.2‖ₑ ^ (-E.γ) * G p.2)) := by
        have hm1 : Measurable (fun p : Space n × Space n => ‖p.1‖ₑ ^ (-E.β)) :=
          (measurable_fst.enorm).pow_const (-E.β)
        have hm2 : Measurable (fun p : Space n × Space n => ‖p.1 - p.2‖ₑ ^ (E.α - (n : ℝ))) :=
          ((measurable_fst.sub measurable_snd).enorm).pow_const (E.α - (n : ℝ))
        have hm3 : Measurable (fun p : Space n × Space n => ‖p.2‖ₑ ^ (-E.γ)) :=
          (measurable_snd.enorm).pow_const (-E.γ)
        exact (hF_m.comp measurable_fst).mul (((hm1.mul hm2).mul hm3).mul (hG_m.comp measurable_snd))
      rw [lintegral_prod _ hm_sw.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hpull : (fun z : Space n => F y * (‖y‖ₑ ^ (-E.β) * ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * ‖z‖ₑ ^ (-E.γ) * G z)) =
          fun z => (‖y‖ₑ ^ (-E.β) * F y) * (‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
        ext z; ring
      rw [hpull, lintegral_const_mul'']
      exact (((measurable_const.sub measurable_id).enorm.pow_const (E.α - (n : ℝ))).mul
        ((measurable_id.enorm.pow_const (-E.γ)).mul hG_m)).aemeasurable
    -- Compute inner `z`-integral for `y = exp t • e₀` via polar coordinates
    let fG : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r ^ (-E.γ) *
      (ENNReal.ofReal ((Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q) * k' r)
    have hfG_m : Measurable fG := by
      unfold fG Secant.physical Secant.factor
      exact ((measurable_id.ennreal_ofReal).pow_const (-E.γ)).mul
        ((((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q).ennreal_ofReal.mul hk'_m)
    have hfG_eq : ∀ z : Space n, ‖z‖ₑ ^ (-E.γ) * G z = fG ‖z‖ := fun z => by
      simp only [fG, G, V, physicalPairOfFields, ofReal_norm]
    have hinner : ∀ t : ℝ,
        (∫⁻ z : Space n, ‖Real.exp t • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) =
        ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) *
          (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * k' (Real.exp s) := fun t => by
      let e₀ := SecantSpectrum.standardPole n
      let μs := (volume : Measure (Space n))
      let νs := Measure.volumeIoiPow (n - 1)
      have mp := μs.measurePreserving_homeomorphUnitSphereProd
      rw [hdim] at mp
      have hc : (∫⁻ z : Space n, ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖) =
          ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ),
            ‖Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG p.2
            ∂μs.toSphere.prod νs := by
        have hc0 : (∫⁻ z : Space n, ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖) =
            ∫⁻ z : ({(0 : Space n)}ᶜ : Set (Space n)),
              ‖Real.exp t • e₀ - (z : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG ‖(z : Space n)‖
              ∂(μs.comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl
            (fun z : Space n => ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖),
            restrict_compl_singleton]
        rw [hc0, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun w => ?_
        have hw0 : (w : Space n) ≠ 0 := w.2
        simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hν_ae : ∀ᵐ r : Ioi (0 : ℝ) ∂νs, (r : ℝ) ≠ Real.exp t := by
        have hsub : ({⟨Real.exp t, Real.exp_pos t⟩} : Set (Ioi (0 : ℝ))) = Subtype.val ⁻¹' {Real.exp t} := by
          ext r; simp [Subtype.ext_iff]
        change νs {r : Ioi (0 : ℝ) | ¬ (r : ℝ) ≠ Real.exp t} = 0
        simp only [not_not]
        have hset : {r : Ioi (0 : ℝ) | (r : ℝ) = Real.exp t} = {⟨Real.exp t, Real.exp_pos t⟩} := by
          ext r; simp [Subtype.ext_iff]
        rw [hset]
        unfold νs Measure.volumeIoiPow
        apply withDensity_absolutelyContinuous
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => MeasurableSet.subtype_image measurableSet_Ioi hs) _ (measurableSet_singleton _), hsub]
        exact measure_mono_null (image_preimage_subset _ _) (measure_singleton _)
      simp_rw [hfG_eq]
      rw [hc, lintegral_prod_symm]
      · have hstep1 : (∫⁻ r : Ioi (0 : ℝ), ∫⁻ θ : Metric.sphere (0 : Space n) 1,
            ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG r ∂μs.toSphere ∂νs) =
            ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r ∂νs := by
          refine lintegral_congr_ae ?_
          filter_upwards [hν_ae] with r hrt
          have hr_pos : 0 < (r : ℝ) := r.2
          have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          have hgap : 0 < |Real.exp t - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hrt))
          have hint_θ : Integrable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) μs.toSphere := by
            refine Integrable.of_bound hm_θ.aestronglyMeasurable (|Real.exp t - (r : ℝ)| ^ (-((n : ℝ) - E.α)))
              (ae_of_all _ fun θ => ?_)
            unfold riesz
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hlow : |Real.exp t - (r : ℝ)| ≤ ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have h1 := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at h1
              exact h1
            exact Real.rpow_le_rpow_of_nonpos hgap hlow (neg_nonpos.mpr hl.le)
          have hrew : (fun θ : Metric.sphere (0 : Space n) 1 =>
              ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG r) =
              fun θ : Metric.sphere (0 : Space n) 1 =>
                fG r * ENNReal.ofReal (riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            ext θ
            rw [mul_comm]
            congr 1
            have hne_θ : 0 < ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have hlow := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at hlow
              exact hgap.trans_le hlow
            unfold riesz
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hne_θ, show E.α - (n : ℝ) = -((n : ℝ) - E.α) by ring]
          rw [hrew, lintegral_const_mul'' _ hm_θ.ennreal_ofReal.aemeasurable,
            ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
          rfl
        rw [hstep1]
        -- Substitute `r = exp s` in `∫⁻ r ∂νs`
        have hK_m : Measurable (fun r : ℝ => (SecantSpectrum.standardKernel E).K (Real.exp t) r) :=
          (SecantSpectrum.haar_measurable _ _).of_uncurry_left
        unfold νs Measure.volumeIoiPow
        rw [lintegral_withDensity_eq_lintegral_mul₀
            (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
            (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r)
            ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
            ((hK_m.ennreal_ofReal.mul hfG_m).comp measurable_subtype_coe).aemeasurable]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * (ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r))]
        have hexp := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
          MeasurableSet.univ (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
          Real.exp_injective.injOn (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * (ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r))
        rw [image_univ, Real.range_exp, setLIntegral_univ] at hexp
        rw [hexp]
        refine lintegral_congr fun s => ?_
        have hs := Real.exp_pos s
        have hK_nn : 0 ≤ (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) :=
          integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
        have hexp_eq : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp s) = Real.exp (-E.b * s) * x.2 s := by
          simpa only [V, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg hs.le, mul_one] using hV_exp s
        have hpow_nat : Real.exp s ^ (n - 1) = Real.exp (((n : ℝ) - 1) * s) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hs, Real.log_exp]
          congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
        dsimp only [fG]
        rw [abs_of_pos hs, hpow_nat, hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx2_pos s).le, ← Real.exp_mul,
          ENNReal.ofReal_rpow_of_pos hs, ← Real.exp_mul]
        simp only [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) hK_nn),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) hK_nn) (Real.exp_pos _).le)]
        congr 1
        have hexp_comb : Real.exp s * Real.exp (((n : ℝ) - 1) * s) * Real.exp (s * -E.γ) * Real.exp (-E.b * s * E.Q) =
            Real.exp ((E.b - E.γ) * s) := by
          simp only [← Real.exp_add]; congr 1; linear_combination s * hbQ1.symm
        linear_combination (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q * hexp_comb
      · have hm_p : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
            ‖Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)‖ₑ ^ (E.α - (n : ℝ))) := by
          have hm0 : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
              Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)) := by fun_prop
          exact (hm0.enorm).pow_const (E.α - (n : ℝ))
        exact (hm_p.mul (hfG_m.comp (measurable_subtype_coe.comp measurable_snd))).aemeasurable
    -- Now integrate outer `y` in polar coordinates!
    rw [hRHS_fub]
    let outer : ℝ → ℝ≥0∞ := fun r =>
      (ENNReal.ofReal r ^ (-E.β) * (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r)) *
      (∫⁻ z : Space n, ‖r • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z))
    have houter_eq : ∀ y : Space n,
        (‖y‖ₑ ^ (-E.β) * F y) * (∫⁻ z : Space n, ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) = outer ‖y‖ := fun y => by
      dsimp only [outer, F, U, physicalPairOfFields]
      rw [← ofReal_norm y]
      congr 1
      have hnm : ‖y‖ = ‖‖y‖ • SecantSpectrum.standardPole n‖ := by
        rw [norm_smul, he, Real.norm_of_nonneg (norm_nonneg y), mul_one]
      have hrl := radial_lintegral (fun d => ENNReal.ofReal d ^ (E.α - (n : ℝ))) fG hnm
      simpa only [hfG_eq, ofReal_norm] using hrl
    have houter_m : Measurable outer := by
      unfold outer
      have hm1 : Measurable (fun r : ℝ =>
          ENNReal.ofReal r ^ (-E.β) * (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r)) := by
        unfold Secant.physical Secant.factor
        exact ((measurable_id.ennreal_ofReal).pow_const (-E.β)).mul
          ((((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P).ennreal_ofReal.mul hh'_m)
      have hm2 : Measurable (fun r : ℝ => ∫⁻ z : Space n, ‖r • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
        have hm_rz : Measurable (fun p : ℝ × Space n => ‖p.1 • SecantSpectrum.standardPole n - p.2‖ₑ ^ (E.α - (n : ℝ)) * (‖p.2‖ₑ ^ (-E.γ) * G p.2)) := by
          have hm0 : Measurable (fun p : ℝ × Space n => p.1 • SecantSpectrum.standardPole n - p.2) := by fun_prop
          exact ((hm0.enorm).pow_const (E.α - (n : ℝ))).mul (((measurable_snd.enorm).pow_const (-E.γ)).mul (hG_m.comp measurable_snd))
        exact hm_rz.lintegral_prod_right'
      exact hm1.mul hm2
    simp_rw [houter_eq]
    rw [lintegral_radial_log houter_m]
    -- Also expand the LHS `ω * M * ∫⁻ r, ∫⁻ s, ‖K r s‖ₑ * h' r * k' s ∂ν ∂μ`
    have hLHS_exp : ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ =
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * outer (Real.exp t) := by
      have : IsProbabilityMeasure ν := (firstMarginal_props hx2_pos hint2 hM_pos hE_eq).1
      have hm_inner : Measurable (fun r : ℝ => ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν) :=
        ((((fiberKernel_measurable E x).enorm).mul (hh'_m.comp measurable_fst)).mul (hk'_m.comp measurable_snd)).lintegral_prod_right'
      rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (E.P + 1) x.1 t / M)) from rfl,
        lintegral_map hm_inner Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M))
          (g := fun t : ℝ => ∫⁻ s, ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s ∂ν)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.aemeasurable)
          (hm_inner.comp Real.measurable_exp).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) * ∫⁻ s, ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s ∂ν)
          ((((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.mul (hm_inner.comp Real.measurable_exp)).aemeasurable)]
      refine lintegral_congr fun t => ?_
      have ht := Real.exp_pos t
      have hm_s : Measurable (fun s : ℝ => ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s) :=
        (((fiberKernel_measurable E x).comp ((measurable_const (a := Real.exp t)).prodMk measurable_id)).enorm.mul measurable_const).mul hk'_m
      rw [show ν = Measure.map Real.exp (volume.withDensity fun y => ENNReal.ofReal (TailsAndChart.power (E.Q + 1) x.2 y / M)) from rfl,
        lintegral_map hm_s Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M))
          (g := fun s : ℝ => ‖fiberKernel E x (Real.exp t) (Real.exp s)‖ₑ * h' (Real.exp t) * k' (Real.exp s))
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal.aemeasurable)
          (hm_s.comp Real.measurable_exp).aemeasurable]
      simp only [Pi.mul_apply]
      -- Simplify `outer (Real.exp t)`
      dsimp only [outer]
      rw [hinner t, ENNReal.ofReal_rpow_of_pos ht, ← Real.exp_mul]
      have hexp_u : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) = Real.exp (-E.a * t) * x.1 t := by
        simpa only [U, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg ht.le, mul_one] using hU_exp t
      rw [hexp_u, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul]
      -- Pull factors inside the `s`-lintegral on BOTH sides!
      have hm_R : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) *
          (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * k' (Real.exp s)) := by
        have hK_m : Measurable (fun s : ℝ => (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s)) :=
          ((SecantSpectrum.haar_measurable (SecantSpectrum.standardPole n) ((n : ℝ) - E.α)).of_uncurry_left (x := Real.exp t)).comp Real.measurable_exp
        exact (((((measurable_const.mul measurable_id).exp).mul hK_m).mul
          (x.2.continuous.measurable.pow_const E.Q)).ennreal_ofReal).mul (hk'_m.comp Real.measurable_exp)
      have hm_L : Measurable (fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
          (‖fiberKernel E x (Real.exp t) (Real.exp s)‖ₑ * h' (Real.exp t) * k' (Real.exp s))) :=
        (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal).mul (hm_s.comp Real.measurable_exp)
      rw [← mul_assoc (ENNReal.ofReal M), ← lintegral_const_mul'' _ hm_L.aemeasurable,
        ← mul_assoc (ENNReal.ofReal (Real.exp ((n : ℝ) * t))), ← lintegral_const_mul'' _ hm_R.aemeasurable]
      refine lintegral_congr fun s => ?_
      have hK_nn : 0 ≤ (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) :=
        integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
      have hFK_val : fiberKernel E x (Real.exp t) (Real.exp s) =
          M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
            Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s) := by
        unfold fiberKernel SecantSpectrum.unroll
        simp only [Real.exp_pos, and_self, ↓reduceIte, Real.log_exp]
        rw [Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
        dsimp only [M]; ring
      rw [Real.enorm_eq_ofReal (fiberKernel_nonneg E hx _ _), hFK_val]
      -- Rearrange scalar ENNReal.ofReal factors on both sides!
      have hLHS_r : ENNReal.ofReal M * ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) *
          (ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
            (ENNReal.ofReal (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
              Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s)) *
            h' (Real.exp t) * k' (Real.exp s))) =
          ENNReal.ofReal (Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) *
            (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.1 t ^ E.P * x.2 s ^ E.Q) *
          (h' (Real.exp t) * k' (Real.exp s)) := by
        have hM0 : 0 < M := hM_pos
        have hnn1 : 0 ≤ x.1 t ^ (E.P + 1) / M := div_nonneg (Real.rpow_pos_of_pos (hx1_pos t) _).le hM0.le
        have hnn2 : 0 ≤ x.2 s ^ (E.Q + 1) / M := div_nonneg (Real.rpow_pos_of_pos (hx2_pos s) _).le hM0.le
        have hnn3 : 0 ≤ M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
            Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0.le hK_nn) (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_pos (hx1_pos t) (hx2_pos s)).le
        calc _ = (ENNReal.ofReal M * ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) *
                  ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
                  ENNReal.ofReal (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
                    Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s))) *
                  (h' (Real.exp t) * k' (Real.exp s)) := by ring
          _ = ENNReal.ofReal (M * (x.1 t ^ (E.P + 1) / M) * (x.2 s ^ (E.Q + 1) / M) *
                (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
                  Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s))) *
                (h' (Real.exp t) * k' (Real.exp s)) := by
                rw [← ENNReal.ofReal_mul hM0.le, ← ENNReal.ofReal_mul (mul_nonneg hM0.le hnn1),
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM0.le hnn1) hnn2)]
          _ = _ := by
                congr 2
                rw [Real.rpow_add_one (hx1_pos t).ne', Real.rpow_add_one (hx2_pos s).ne']
                field_simp [hM0.ne', (hx1_pos t).ne', (hx2_pos s).ne']
      have hRHS_r : ENNReal.ofReal (Real.exp ((n : ℝ) * t)) *
          (ENNReal.ofReal (Real.exp (t * -E.β)) *
            (ENNReal.ofReal (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) * h' (Real.exp t))) *
          (ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) *
            k' (Real.exp s)) =
          ENNReal.ofReal (Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) *
            (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.1 t ^ E.P * x.2 s ^ E.Q) *
          (h' (Real.exp t) * k' (Real.exp s)) := by
        have hnn1 : 0 ≤ Real.exp (-E.a * t * E.P) * x.1 t ^ E.P := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx1_pos t) _).le
        have hnn2 : 0 ≤ Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hK_nn) (Real.rpow_pos_of_pos (hx2_pos s) _).le
        calc _ = (ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * ENNReal.ofReal (Real.exp (t * -E.β)) *
                  ENNReal.ofReal (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) *
                  ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q)) *
                  (h' (Real.exp t) * k' (Real.exp s)) := by ring
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * t) * Real.exp (t * -E.β) * (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) *
                (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q)) *
                (h' (Real.exp t) * k' (Real.exp s)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                  ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnn1)]
          _ = _ := by
                congr 2
                have hexp_t : Real.exp ((n : ℝ) * t) * Real.exp (t * -E.β) * Real.exp (-E.a * t * E.P) = Real.exp ((E.a - E.β) * t) := by
                  simp only [← Real.exp_add]; congr 1; linear_combination t * haP1.symm
                linear_combination x.1 t ^ E.P * (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * hexp_t
      rw [hLHS_r, hRHS_r]
    rw [mul_assoc, hLHS_exp]
  -- Step 3: Conclude by applying `hC_sw` and multiplying both sides by `(ω * ofReal M)⁻¹`
  have hsw := hC_sw hF_m.aemeasurable hG_m.aemeasurable
  rw [← hform_eq, hnormF, hnormG] at hsw
  calc ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ
      = (ω * ENNReal.ofReal M)⁻¹ * (ω * ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hωM_pos.ne' hωM_top, one_mul]
    _ ≤ (ω * ENNReal.ofReal M)⁻¹ * (C_sw * ((ω * ENNReal.ofReal M) ^ (1 / E.p) * eLpNorm h' (ENNReal.ofReal E.p) μ) *
          ((ω * ENNReal.ofReal M) ^ (1 / E.r) * eLpNorm k' (ENNReal.ofReal E.r) ν)) := by
          gcongr
    _ = C_bil * eLpNorm h' (ENNReal.ofReal E.p) μ * eLpNorm k' (ENNReal.ofReal E.r) ν := by
          dsimp only [C_bil]; ring

/-- Spherical-triangle monotonicity certificate for `fiberKernel E x` in all dimensions `n ≥ 1`. -/
lemma fiberKernel_triangles : ∀ {n : ℕ} (E : Exponents n) (_ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (_hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (_hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
             StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)),
    Nonempty (Triangles (fiberKernel E x))
  | 0, E, _, _, _, _ => by
      have hn : 1 ≤ (0 : ℕ) := by exact_mod_cast E.admissible.dim
      omega
  | 1, E, _, x, hx, hdec => by
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
      have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
      have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
      let M := ∫ t, x.1 t ^ (E.P + 1)
      let X := SecantSpectrum.unroll (E.a - E.β) x.1
      let Y := SecantSpectrum.unroll (E.b - E.γ) x.2
      refine ⟨⟨SphericalMean.rays (((1 : ℕ) : ℝ) - E.α) (sub_pos.mpr E.admissible.subdim),
        M * (SecantSpectrum.surface 1).real univ, X, Y,
        mul_pos hM_pos (SecantSpectrum.surface_pos one_pos),
        fun r _ => mul_pos (Real.exp_pos _) (hx1_pos _),
        fun s _ => mul_pos (Real.exp_pos _) (hx2_pos _), hdec.1, hdec.2, ?_, ?_⟩⟩
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel SecantSpectrum.poleOne (((1 : ℕ) : ℝ) - E.α)).K r s / (X r * Y s) = _
        rw [SecantSpectrum.haar_rays_mean _ hr hrs, mul_assoc]; rfl
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel SecantSpectrum.poleOne (((1 : ℕ) : ℝ) - E.α)).K s r / (X s * Y r) = _
        rw [SecantSpectrum.haar_symm SecantSpectrum.poleOne_unit, SecantSpectrum.haar_rays_mean _ hr hrs,
          mul_assoc, mul_comm (X s) (Y r)]; rfl
  | m + 2, E, ho, x, hx, hdec => by
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
      have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
      have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
      let M := ∫ t, x.1 t ^ (E.P + 1)
      let X := SecantSpectrum.unroll (E.a - E.β) x.1
      let Y := SecantSpectrum.unroll (E.b - E.γ) x.2
      refine ⟨⟨SphericalMean.polar m E.α E.admissible.order ho,
        M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0), X, Y,
        mul_pos hM_pos (mul_pos (SecantSpectrum.surface_pos (Nat.succ_pos _))
          (Riesz.meanAngle_pos m 0 (by norm_num))),
        fun r _ => mul_pos (Real.exp_pos _) (hx1_pos _),
        fun s _ => mul_pos (Real.exp_pos _) (hx2_pos _), hdec.1, hdec.2, ?_, ?_⟩⟩
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel (SecantSpectrum.pole m) (((m + 2 : ℕ) : ℝ) - E.α)).K r s / (X r * Y s) = _
        push_cast
        rw [SecantSpectrum.haar_polar m E.α hr hrs]
        change _ = M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
          Riesz.angular m E.α r s / (X r * Y s)
        ring
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel (SecantSpectrum.pole m) (((m + 2 : ℕ) : ℝ) - E.α)).K s r / (X s * Y r) = _
        push_cast
        rw [SecantSpectrum.haar_symm (SecantSpectrum.pole_unit m), SecantSpectrum.haar_polar m E.α hr hrs]
        change _ = M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
          Riesz.angular m E.α r s / (Y r * X s)
        ring

private lemma fiberKernel_condOp_compact_repr {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let hfe := fiber_regular_and_energy E hx
    let hμ := firstMarginal_props hx.2.1.pos hfe.2.2.2.2.1 hfe.2.2.2.2.2.2.1 rfl
    let hν := firstMarginal_props hx.2.2.1.pos hfe.2.2.2.2.2.1 hfe.2.2.2.2.2.2.1 hfe.2.2.2.2.2.2.2
    let hlaw := fiberKernel_law E hx
    let hmeas := fiberKernel_measurable E x
    let hnn : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
        ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M, 0 ≤ fiberKernel E x r s :=
      ae_of_all _ fun r => ae_of_all _ fun s => fiberKernel_nonneg E hx r s
    have : IsProbabilityMeasure (TailsAndChart.firstMarginal x.1 E.P M) := hμ.1
    have : IsProbabilityMeasure (TailsAndChart.firstMarginal x.2 E.Q M) := hν.1
    IsCompactOperator (Compactness.condOp hlaw hmeas hnn) ∧
      Riesz.Represents (Compactness.condOp hlaw hmeas hnn) (fiberKernel E x) := by
  intro M hfe hμ hν hlaw hmeas hnn _ _
  have hid := Riesz.steinWeiss E.admissible
  obtain ⟨C_bil, hC_bil_top, hbil⟩ := fiberKernel_bilinear E hx
  have hsub : 1 < 1 / E.p + 1 / E.r := LiebExistence.inv_p_add_inv_r_gt_one E
  have hcr := Compactness.condOp_compact_of_bilinear hlaw hmeas hnn hid.p_gt hid.r_gt hsub hC_bil_top hbil
  exact ⟨hcr.1, hcr.2.1⟩

/-- Construct `Global.RadialData` for ANY `E : Exponents n` (`E.α ≤ 2`, INCLUDING `min(P, Q) < 1`!)
and ANY `x ∈ TailsAndChart.fiber (cylOfExponents E)` whose unrolled potentials are strictly decreasing. -/
noncomputable def radialOfFiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Global.RadialData :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hfe := fiber_regular_and_energy E hx
  let hμ := firstMarginal_props hx.2.1.pos hfe.2.2.2.2.1 hfe.2.2.2.2.2.2.1 rfl
  let hν := firstMarginal_props hx.2.2.1.pos hfe.2.2.2.2.2.1 hfe.2.2.2.2.2.2.1 hfe.2.2.2.2.2.2.2
  let hlaw := fiberKernel_law E hx
  let hmeas := fiberKernel_measurable E x
  let hnn : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
      ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M, 0 ≤ fiberKernel E x r s :=
    ae_of_all _ fun r => ae_of_all _ fun s => fiberKernel_nonneg E hx r s
  haveI : IsProbabilityMeasure (TailsAndChart.firstMarginal x.1 E.P M) := hμ.1
  haveI : IsProbabilityMeasure (TailsAndChart.firstMarginal x.2 E.Q M) := hν.1
  { μ := TailsAndChart.firstMarginal x.1 E.P M
    ν := TailsAndChart.firstMarginal x.2 E.Q M
    probμ := hμ.1
    probν := hν.1
    atomμ := hμ.2.1
    atomν := hν.2.1
    suppμ := hμ.2.2.1
    suppν := hν.2.2.1
    fullμ := hμ.2.2.2
    fullν := hν.2.2.2
    K := fiberKernel E x
    law := hlaw
    geometry := Or.inl (fiberKernel_triangles E ho hx hdec)
    C := Compactness.condOp hlaw hmeas hnn
    measurable := hmeas
    compactC := (fiberKernel_condOp_compact_repr E hx).1
    reprC := (fiberKernel_condOp_compact_repr E hx).2 }

/-- `radialOfFiber` satisfies `TailsAndChart.RadialLaw` tautologically! -/
def radialLaw_of_fiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    TailsAndChart.RadialLaw (radialOfFiber E ho hx hdec) (cylOfExponents E) (TailsAndChart.fields x) where
  M := ∫ t, x.1 t ^ (E.P + 1)
  pos := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  left := rfl
  right := rfl
  kernel := fun _ _ hne => fiberKernel_exp E x hne

/-- Unitary equivalence `L²(Measure.map exp μ₀) ≃ₗᵢ[ℝ] L²(μ₀)` pulling back along `Real.exp`. -/
noncomputable def expPullEquiv (μ₀ : Measure ℝ) :
    Riesz.L2 (Measure.map Real.exp μ₀) ≃ₗᵢ[ℝ] Riesz.L2 μ₀ := by
  have he : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
  have hl : MeasurePreserving Real.log (Measure.map Real.exp μ₀) μ₀ := by
    refine ⟨Real.measurable_log, ?_⟩
    rw [Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ Real.exp = id from funext Real.log_exp, Measure.map_id]
  let i : Riesz.L2 (Measure.map Real.exp μ₀) →ₗᵢ[ℝ] Riesz.L2 μ₀ :=
    Lp.compMeasurePreservingₗᵢ ℝ _ he
  have hi : Function.Surjective i := fun f => by
    refine ⟨Lp.compMeasurePreserving _ hl f, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hl f) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hl)] with t ht ht'
    exact ht.trans (ht'.trans (congrArg f (Real.log_exp t)))
  exact LinearIsometryEquiv.ofSurjective i hi

lemma expPullEquiv_ae (μ₀ : Measure ℝ) (f : Riesz.L2 (Measure.map Real.exp μ₀)) :
    (expPullEquiv μ₀ f : ℝ → ℝ) =ᵐ[μ₀] fun t => f (Real.exp t) :=
  Lp.coeFn_compMeasurePreserving f ⟨Real.measurable_exp, rfl⟩

/-- Pullback of a represented operator `C : L²(map exp ν₀) →L L²(map exp μ₀)` to `L²(ν₀) →L L²(μ₀)`
along `Real.exp` represents the kernel `(t, y) ↦ K (exp t) (exp y)`. -/
theorem representsGen_expPull_conj {μ₀ ν₀ : Measure ℝ}
    {C : Riesz.L2 (Measure.map Real.exp ν₀) →L[ℝ] Riesz.L2 (Measure.map Real.exp μ₀)}
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hC : Riesz.Represents C K) :
    Compactness.RepresentsGen
      ((Compactness.isoCLM (expPullEquiv μ₀)).comp (C.comp (Compactness.isoCLM (expPullEquiv ν₀).symm)))
      (fun t y => K (Real.exp t) (Real.exp y)) := by
  have heμ : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
  have heν : MeasurePreserving Real.exp ν₀ (Measure.map Real.exp ν₀) := ⟨Real.measurable_exp, rfl⟩
  intro g
  let g_rad : Riesz.L2 (Measure.map Real.exp ν₀) := (expPullEquiv ν₀).symm g
  have hg_ae : (fun y : ℝ => g_rad (Real.exp y)) =ᵐ[ν₀] g := by
    have h := expPullEquiv_ae ν₀ g_rad
    simpa only [g_rad, LinearIsometryEquiv.apply_symm_apply] using h.symm
  have hrep := heμ.quasiMeasurePreserving.ae (hC g_rad)
  have hU := expPullEquiv_ae μ₀ (C g_rad)
  filter_upwards [hrep, hU] with t ⟨hint, heq⟩ hUt
  have hKm : Measurable (fun s => K (Real.exp t) s) := hK.comp (measurable_const.prodMk measurable_id)
  have hprod_m : AEStronglyMeasurable (fun s => K (Real.exp t) s * g_rad s) (Measure.map Real.exp ν₀) :=
    hKm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g_rad)
  have hint_comp : Integrable (fun y => K (Real.exp t) (Real.exp y) * g_rad (Real.exp y)) ν₀ :=
    (integrable_map_measure hprod_m Real.measurable_exp.aemeasurable).mp hint
  have hint_g : Integrable (fun y => K (Real.exp t) (Real.exp y) * g y) ν₀ :=
    hint_comp.congr (hg_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  refine ⟨hint_g, ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Compactness.isoCLM_apply]
  rw [hUt, heq, integral_map Real.measurable_exp.aemeasurable hprod_m]
  exact integral_congr_ae (hg_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])

/-- Combined unitary equivalence `L²(firstMarginal u P M) ≃ₗᵢ[ℝ] L²(volume : Measure ℝ)`! -/
noncomputable def logWeightEquiv {u : C₀(ℝ, ℝ)} {P M : ℝ}
    (hu_pos : ∀ t, 0 < u t) (hM : 0 < M) :
    Riesz.L2 (TailsAndChart.firstMarginal u P M) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (expPullEquiv (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M))).trans
    (Compactness.lpWeightEquiv (base := volume)
      ((u.continuous.measurable.pow_const (P + 1)).div_const M)
      (fun t => div_pos (Real.rpow_pos_of_pos (hu_pos t) _) hM))

/-- Conjugation of `(radialOfFiber E ho hx hdec).C` to the fixed Hilbert space `Lp ℝ 2 volume`. -/
private noncomputable def logConjOfFiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U_iso := logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V_iso := logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  (Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm))

/-- Fixed-space `L²(ℝ)` kernel conjugation for `radialOfFiber E ho hx hdec`: the conjugated kernel is
`u(t)^((P-1)/2) * G(t - y) * v(y)^((Q-1)/2)` off the diagonal (independent of `M`!). -/
theorem representsGen_radialOfFiber_logConj {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Compactness.RepresentsGen (logConjOfFiber E ho hx hdec)
      (fun t y => x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2)) := by
  unfold logConjOfFiber
  dsimp only
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U_iso := logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V_iso := logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  change Compactness.RepresentsGen
    ((Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm))) _
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  let w₁ : ℝ → ℝ := fun t => TailsAndChart.power (E.P + 1) x.1 t / M
  let w₂ : ℝ → ℝ := fun y => TailsAndChart.power (E.Q + 1) x.2 y / M
  have hw₁_m : Measurable w₁ := (x.1.continuous.measurable.pow_const (E.P + 1)).div_const M
  have hw₂_m : Measurable w₂ := (x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M
  have hw₁_pos : ∀ t, 0 < w₁ t := fun t => div_pos (Real.rpow_pos_of_pos (hx1_pos t) _) hM
  have hw₂_pos : ∀ y, 0 < w₂ y := fun y => div_pos (Real.rpow_pos_of_pos (hx2_pos y) _) hM
  have h1 := representsGen_expPull_conj (μ₀ := volume.withDensity fun t => ENNReal.ofReal (w₁ t))
    (ν₀ := volume.withDensity fun y => ENNReal.ofReal (w₂ y)) D.measurable D.reprC
  have h2 := Compactness.representsGen_lpWeightEquiv_conj (base₁ := volume) (base₂ := volume)
    hw₁_m hw₁_pos hw₂_m hw₂_pos h1
  -- Rewrite the composite CLM to match `U_iso` / `V_iso` and simplify the kernel a.e. (`y ≠ t`)
  have hclm_eq : (Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm)) =
      (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₁_m hw₁_pos)).comp
        (((Compactness.isoCLM (expPullEquiv _)).comp
          (D.C.comp (Compactness.isoCLM (expPullEquiv _).symm))).comp
          (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₂_m hw₂_pos).symm)) := by
    ext g; rfl
  rw [hclm_eq]
  intro g
  filter_upwards [h2 g] with t ⟨hint, heq⟩
  have hker_ae : (fun y : ℝ => Real.sqrt (w₁ t) * D.K (Real.exp t) (Real.exp y) * Real.sqrt (w₂ y) * g y) =ᵐ[volume]
      fun y : ℝ => x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2) * g y := by
    filter_upwards [volume.ae_ne t] with y hyt
    congr 1
    change Real.sqrt (w₁ t) * fiberKernel E x (Real.exp t) (Real.exp y) * Real.sqrt (w₂ y) = _
    rw [fiberKernel_exp E x (ne_comm.mp hyt)]
    have hs1 : Real.sqrt (w₁ t) = x.1 t ^ ((E.P + 1) / 2) / Real.sqrt M := by
      dsimp only [w₁, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx1_pos t) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx1_pos t).le, mul_one_div]
    have hs2 : Real.sqrt (w₂ y) = x.2 y ^ ((E.Q + 1) / 2) / Real.sqrt M := by
      dsimp only [w₂, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx2_pos y) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx2_pos y).le, mul_one_div]
    have hdiv1 : x.1 t ^ ((E.P + 1) / 2) / x.1 t = x.1 t ^ ((E.P - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx1_pos t).ne']; congr 1; ring
    have hdiv2 : x.2 y ^ ((E.Q + 1) / 2) / x.2 y = x.2 y ^ ((E.Q - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx2_pos y).ne']; congr 1; ring
    rw [hs1, hs2]
    have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    calc x.1 t ^ ((E.P + 1) / 2) / Real.sqrt M *
            (M * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) *
            (x.2 y ^ ((E.Q + 1) / 2) / Real.sqrt M)
        = (M / (Real.sqrt M * Real.sqrt M)) * (x.1 t ^ ((E.P + 1) / 2) / x.1 t) *
            (cylOfExponents E).G (t - y) * (x.2 y ^ ((E.Q + 1) / 2) / x.2 y) := by ring
      _ = x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2) := by
            rw [hsqM, div_self hM.ne', one_mul, hdiv1, hdiv2]
  exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩

end RadialDataAndUnitary

/-! ### Section 2.4: Comparison Bounds, Operator-Norm Continuity (`Path.continuity`), and Morse-1 Compactness (`Path.compact`) -/

section ContinuityAndCompactness

/-- Two-sided uniform bounds on `MovingPlanes.angularMass l e r` for `0 ≤ r < 1`. -/
lemma angularMass_bounds {n : ℕ} {e : Space n} (he : ‖e‖ = 1) {l r : ℝ}
    (hl : 0 < l) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) ≤
      MovingPlanes.angularMass l e r ∧
    MovingPlanes.angularMass l e r ≤
      (volume : Measure (Space n)).toSphere.real univ * (1 - r) ^ (-l) := by
  unfold MovingPlanes.angularMass
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hm : Measurable (fun θ : Metric.sphere (0 : Space n) 1 => ‖e - r • (θ : Space n)‖ ^ (-l)) := by
    have hm0 : Measurable (fun θ : Metric.sphere (0 : Space n) 1 => e - r • (θ : Space n)) := by fun_prop
    exact (hm0.norm).pow_const (-l)
  have hpt : ∀ θ : Metric.sphere (0 : Space n) 1,
      (2 : ℝ) ^ (-l) ≤ ‖e - r • (θ : Space n)‖ ^ (-l) ∧
      ‖e - r • (θ : Space n)‖ ^ (-l) ≤ (1 - r) ^ (-l) := fun θ => by
    have hlow : 1 - r ≤ ‖e - r • (θ : Space n)‖ := by
      have h1 := norm_sub_norm_le e (r • (θ : Space n))
      rw [he, norm_smul, mem_sphere_zero_iff_norm.mp θ.2, Real.norm_of_nonneg hr0, mul_one] at h1
      exact h1
    have hpos : 0 < ‖e - r • (θ : Space n)‖ := h1r.trans_le hlow
    have hup : ‖e - r • (θ : Space n)‖ ≤ 2 := by
      calc ‖e - r • (θ : Space n)‖ ≤ ‖e‖ + ‖r • (θ : Space n)‖ := norm_sub_le _ _
        _ = 1 + r := by rw [he, norm_smul, mem_sphere_zero_iff_norm.mp θ.2, Real.norm_of_nonneg hr0, mul_one]
        _ ≤ 2 := by linarith
    exact ⟨Real.rpow_le_rpow_of_nonpos hpos hup (neg_nonpos.mpr hl.le),
      Real.rpow_le_rpow_of_nonpos h1r hlow (neg_nonpos.mpr hl.le)⟩
  have hi : Integrable (fun θ : Metric.sphere (0 : Space n) 1 => ‖e - r • (θ : Space n)‖ ^ (-l))
      (volume : Measure (Space n)).toSphere := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((1 - r) ^ (-l)) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hpt θ).2
  have hc1 : (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) =
      ∫ _ : Metric.sphere (0 : Space n) 1, (2 : ℝ) ^ (-l) ∂(volume : Measure (Space n)).toSphere := by
    rw [integral_const, smul_eq_mul]
  have hc2 : (volume : Measure (Space n)).toSphere.real univ * (1 - r) ^ (-l) =
      ∫ _ : Metric.sphere (0 : Space n) 1, (1 - r) ^ (-l) ∂(volume : Measure (Space n)).toSphere := by
    rw [integral_const, smul_eq_mul]
  exact ⟨by rw [hc1]; exact integral_mono (integrable_const _) hi (fun θ => (hpt θ).1),
    by rw [hc2]; exact integral_mono hi (integrable_const _) (fun θ => (hpt θ).2)⟩

lemma sphericalLag_mono_params {n : ℕ} {l A₁ B₁ A₂ B₂ : ℝ} {e : Space n}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (w : ℝ) :
    MovingPlanes.sphericalLag l A₂ B₂ e w ≤ MovingPlanes.sphericalLag l A₁ B₁ e w := by
  unfold MovingPlanes.sphericalLag
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : B₁ * max w 0 ≤ B₂ * max w 0 := mul_le_mul_of_nonneg_right hB (le_max_right _ _)
  have h2 : A₁ * max (-w) 0 ≤ A₂ * max (-w) 0 := mul_le_mul_of_nonneg_right hA (le_max_right _ _)
  linarith

lemma sphericalLag_tilted {n : ℕ} (l A B θ : ℝ) (e : Space n) (w : ℝ) :
    MovingPlanes.sphericalLag l A B e w * Real.exp (θ * (B * max w 0 + A * max (-w) 0)) =
      MovingPlanes.sphericalLag l ((1 - θ) * A) ((1 - θ) * B) e w := by
  unfold MovingPlanes.sphericalLag
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

lemma sphericalLag_rev {n : ℕ} (l A B : ℝ) (e : Space n) (w : ℝ) :
    TailsAndChart.rev (MovingPlanes.sphericalLag l A B e) w =
      MovingPlanes.sphericalLag l B A e w := by
  unfold TailsAndChart.rev MovingPlanes.sphericalLag
  rw [abs_neg, neg_neg]
  congr 2
  ring

lemma sphericalLag_pos_of_ne {n : ℕ} (hn : 1 ≤ n) {e : Space n} (he : ‖e‖ = 1)
    {l A B w : ℝ} (hl : 0 < l) (hw : w ≠ 0) :
    0 < MovingPlanes.sphericalLag l A B e w := by
  unfold MovingPlanes.sphericalLag
  have h1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw))
  have hang := (angularMass_bounds he hl (Real.exp_pos _).le h1).1
  have hlow : 0 < (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) :=
    mul_pos (surface_real_univ_pos hn) (Real.rpow_pos_of_pos two_pos _)
  exact mul_pos (Real.exp_pos _) (hlow.trans_le hang)

/-- All uniform kernel properties (`pos`, `L¹` continuity, uniform `L¹` translation modulus,
uniform 2nd lag moment `J₂`, and uniform `L¹` mass bound `IG_max`) along `pathCylinder e`. -/
lemma path_kernel_props {n : ℕ} (e : Exponents n) :
    let G := fun s : Segment => (pathCylinder e s.1).G
    (∀ s, ∀ᵐ w, 0 < G s w) ∧
    (∀ s₀, Tendsto (fun s : Segment => ∫ w, |G s w - G s₀ w|) (𝓝 s₀) (𝓝 0)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (s : Segment) (h : ℝ), |h| < δ → (∫ w, |G s (w + h) - G s w|) < ε) ∧
    (∃ J₂ : ℝ, ∀ s : Segment, Integrable (fun w => w ^ 2 * G s w) volume ∧ (∫ w, w ^ 2 * G s w) ≤ J₂) ∧
    (∃ IG_max : ℝ, 0 < IG_max ∧ ∀ s : Segment, (∫ w, G s w) ≤ IG_max) := by
  intro G
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  -- Uniform lower bounds `A_min, B_min > 0` for `pathA e s.1` and `pathB e s.1` on `Segment`
  have hA0 : 0 < pathA e 0 := pathA_pos e (left_mem_Icc.mpr zero_le_one)
  have hA1 : 0 < pathA e 1 := pathA_pos e (right_mem_Icc.mpr zero_le_one)
  have hB0 : 0 < pathB e 0 := pathB_pos e (left_mem_Icc.mpr zero_le_one)
  have hB1 : 0 < pathB e 1 := pathB_pos e (right_mem_Icc.mpr zero_le_one)
  let A_min : ℝ := min (pathA e 0) (pathA e 1)
  let B_min : ℝ := min (pathB e 0) (pathB e 1)
  have hAmin_pos : 0 < A_min := lt_min hA0 hA1
  have hBmin_pos : 0 < B_min := lt_min hB0 hB1
  have hA_ge : ∀ s : Segment, A_min ≤ pathA e s.1 := fun s => by
    unfold pathA
    have h1 : (1 - s.1) * A_min ≤ (1 - s.1) * (l / 2) :=
      mul_le_mul_of_nonneg_left (by simp [A_min, pathA, l])
        (sub_nonneg.mpr s.2.2)
    have h2 : s.1 * A_min ≤ s.1 * (e.a - e.β) :=
      mul_le_mul_of_nonneg_left (by simp [A_min, pathA]) s.2.1
    linarith
  have hB_ge : ∀ s : Segment, B_min ≤ pathB e s.1 := fun s => by
    unfold pathB
    have h1 : (1 - s.1) * B_min ≤ (1 - s.1) * (l / 2) :=
      mul_le_mul_of_nonneg_left (by simp [B_min, pathB, l])
        (sub_nonneg.mpr s.2.2)
    have h2 : s.1 * B_min ≤ s.1 * (e.b - e.γ) :=
      mul_le_mul_of_nonneg_left (by simp [B_min, pathB]) s.2.1
    linarith
  let G_dom : ℝ → ℝ := MovingPlanes.sphericalLag l A_min B_min e₀
  have hGdom_int : Integrable G_dom volume :=
    TailsAndChart.spherical_subcritical he hl hln hAmin_pos hBmin_pos
  have hG_le_dom : ∀ (s : Segment) (w : ℝ), G s w ≤ G_dom w := fun s w =>
    sphericalLag_mono_params (hA_ge s) (hB_ge s) w
  have hG_nn : ∀ (s : Segment) (w : ℝ), 0 ≤ G s w := fun s w =>
    MovingPlanes.sphericalLag_nonneg _ _ _ _ w
  have hG_int : ∀ s : Segment, Integrable (G s) volume := fun s =>
    TailsAndChart.spherical_subcritical he hl hln (pathA_pos e s.2) (pathB_pos e s.2)
  -- 1. Positivity a.e.
  have hpos : ∀ s, ∀ᵐ w, 0 < G s w := fun s =>
    (volume.ae_ne (0 : ℝ)).mono fun w hw => sphericalLag_pos_of_ne hn he hl hw
  -- 2. L¹ continuity by DCT dominated by `2 * G_dom`
  have hcont : ∀ s₀, Tendsto (fun s : Segment => ∫ w, |G s w - G s₀ w|) (𝓝 s₀) (𝓝 0) := fun s₀ => by
    have h0 : (0 : ℝ) = ∫ _w : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun w => 2 * G_dom w)
      (Eventually.of_forall fun s => (continuous_abs.measurable.comp ((measurable_sphericalLag _ _ _ _).sub (measurable_sphericalLag _ _ _ _))).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun w => ?_)
      (hGdom_int.const_mul 2) ?_
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 : |G s w - G s₀ w| ≤ G s w + G s₀ w := by
        calc |G s w - G s₀ w| ≤ |G s w| + |G s₀ w| := abs_sub _ _
          _ = G s w + G s₀ w := by rw [abs_of_nonneg (hG_nn s w), abs_of_nonneg (hG_nn s₀ w)]
      linarith [hG_le_dom s w, hG_le_dom s₀ w]
    · refine ae_of_all _ fun w => ?_
      have hcA := (pathCylinder_continuous_params e).1.continuousAt (x := s₀)
      have hcB := (pathCylinder_continuous_params e).2.1.continuousAt (x := s₀)
      have hcG : ContinuousAt (fun s : Segment => G s w) s₀ := by
        have hce : ContinuousAt (fun s : Segment =>
            Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0)) s₀ :=
          Real.continuous_exp.continuousAt.comp ((hcB.neg.mul continuousAt_const).sub (hcA.mul continuousAt_const))
        exact hce.mul continuousAt_const
      have hsub : ContinuousAt (fun s : Segment => |G s w - G s₀ w|) s₀ :=
        continuous_abs.continuousAt.comp (hcG.sub continuousAt_const)
      simpa only [sub_self, abs_zero] using hsub.tendsto
  -- 3. Uniform L¹ translation modulus by compactness of `Segment`
  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ (s : Segment) (h : ℝ), |h| < δ → (∫ w, |G s (w + h) - G s w|) < ε := by
    intro ε hε
    have : CompactSpace Segment := isCompact_iff_compactSpace.mp isCompact_Icc
    -- Around each `s₀ : Segment`, get an open neighborhood `U s₀` with `∫ |G s - G s₀| < ε / 3`
    -- and a `δ s₀ > 0` with `∫ |G s₀ (w + h) - G s₀ w| < ε / 3` for `|h| < δ s₀`!
    have hloc : ∀ s₀ : Segment, ∃ (U : Set Segment) (δ₀ : ℝ),
        IsOpen U ∧ s₀ ∈ U ∧ 0 < δ₀ ∧
        (∀ s ∈ U, (∫ w, |G s w - G s₀ w|) < ε / 3) ∧
        (∀ h : ℝ, |h| < δ₀ → (∫ w, |G s₀ (w + h) - G s₀ w|) < ε / 3) := fun s₀ => by
      obtain ⟨U, hU_sub, hU_open, hs₀_U⟩ := mem_nhds_iff.mp ((hcont s₀).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
      have htr := MovingPlanes.translate_kernel (hG_int s₀)
      obtain ⟨δ₀, hδ₀, htr_le⟩ := Metric.tendsto_nhds.mp htr (ε / 3) (by linarith) |> Metric.eventually_nhds_iff.mp
      refine ⟨U, δ₀, hU_open, hs₀_U, hδ₀, fun s hs => hU_sub hs, fun h hh => ?_⟩
      have h1 := htr_le (by simpa only [Real.dist_eq, sub_zero] using hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
      simpa only [Real.norm_eq_abs] using h1
    choose U δ₀ hU_open hs₀_U hδ₀_pos hU_bd htr_bd using hloc
    obtain ⟨t_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun s _ => mem_iUnion.mpr ⟨s, hs₀_U s⟩)
    let δ : ℝ := if hne : t_fin.Nonempty then t_fin.inf' hne δ₀ else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun s _ => hδ₀_pos s
      · exact zero_lt_one
    refine ⟨δ, hδ_pos, fun s h hh => ?_⟩
    have hs_mem := ht_cov (mem_univ s)
    simp only [mem_iUnion, exists_prop] at hs_mem
    obtain ⟨s₀, hs₀_fin, hs_U⟩ := hs_mem
    have hne : t_fin.Nonempty := ⟨s₀, hs₀_fin⟩
    have hδ_le : δ ≤ δ₀ s₀ := by
      simp only [δ, hne, ↓reduceDIte]; exact Finset.inf'_le δ₀ hs₀_fin
    have h1 : (∫ w, |G s w - G s₀ w|) < ε / 3 := hU_bd s₀ s hs_U
    have h2 : (∫ w, |G s₀ (w + h) - G s₀ w|) < ε / 3 := htr_bd s₀ h (hh.trans_le hδ_le)
    have h3 : (∫ w, |G s (w + h) - G s₀ (w + h)|) = ∫ w, |G s w - G s₀ w| :=
      integral_add_right_eq_self (fun w => |G s w - G s₀ w|) h
    have hi1 : Integrable (fun w => |G s (w + h) - G s w|) volume :=
      (((hG_int s).comp_add_right h).sub (hG_int s)).abs
    have hi_a : Integrable (fun w => |G s (w + h) - G s₀ (w + h)|) volume :=
      (((hG_int s).comp_add_right h).sub ((hG_int s₀).comp_add_right h)).abs
    have hi_b : Integrable (fun w => |G s₀ (w + h) - G s₀ w|) volume :=
      (((hG_int s₀).comp_add_right h).sub (hG_int s₀)).abs
    have hi_c : Integrable (fun w => |G s₀ w - G s w|) volume :=
      ((hG_int s₀).sub (hG_int s)).abs
    have hi_ab : Integrable (fun w => |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w|) volume :=
      hi_a.add hi_b
    have hi2 : Integrable (fun w => |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w| + |G s₀ w - G s w|) volume :=
      hi_ab.add hi_c
    have htri : (∫ w, |G s (w + h) - G s w|) ≤
        (∫ w, |G s (w + h) - G s₀ (w + h)|) + (∫ w, |G s₀ (w + h) - G s₀ w|) + (∫ w, |G s₀ w - G s w|) := by
      have hsum_int : (∫ w, |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w| + |G s₀ w - G s w|) =
          (∫ w, |G s (w + h) - G s₀ (w + h)|) + (∫ w, |G s₀ (w + h) - G s₀ w|) + (∫ w, |G s₀ w - G s w|) := by
        rw [integral_add hi_ab hi_c, integral_add hi_a hi_b]
      rw [← hsum_int]
      refine integral_mono hi1 hi2 fun w => ?_
      have hstep1 := abs_sub_le (G s (w + h)) (G s₀ (w + h)) (G s w)
      have hstep2 := abs_sub_le (G s₀ (w + h)) (G s₀ w) (G s w)
      linarith
    have hsym : (∫ w, |G s₀ w - G s w|) = ∫ w, |G s w - G s₀ w| :=
      integral_congr_ae (ae_of_all _ fun w => abs_sub_comm _ _)
    linarith
  -- 4. Uniform 2nd lag moment `J₂` via half-rate exponential domination
  have hJ₂ : ∃ J₂ : ℝ, ∀ s : Segment, Integrable (fun w => w ^ 2 * G s w) volume ∧ (∫ w, w ^ 2 * G s w) ≤ J₂ := by
    let c_min : ℝ := min (A_min / 2) (B_min / 2)
    have hc_pos : 0 < c_min := lt_min (half_pos hAmin_pos) (half_pos hBmin_pos)
    let G_half : ℝ → ℝ := MovingPlanes.sphericalLag l (A_min / 2) (B_min / 2) e₀
    have hGhalf_int : Integrable G_half volume :=
      TailsAndChart.spherical_subcritical he hl hln (half_pos hAmin_pos) (half_pos hBmin_pos)
    let C_w : ℝ := 2 / c_min ^ 2
    have hCw_pos : 0 < C_w := by positivity
    have hw_bound : ∀ (s : Segment) (w : ℝ), w ^ 2 * G s w ≤ C_w * G_half w := fun s w => by
      have h1 : w ^ 2 * G s w ≤ w ^ 2 * G_dom w :=
        mul_le_mul_of_nonneg_left (hG_le_dom s w) (sq_nonneg w)
      have h2 : w ^ 2 ≤ C_w * Real.exp (c_min * |w|) := by
        have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg w))
        have hsq : (c_min * |w|) ^ 2 / 2 ≤ Real.exp (c_min * |w|) := by
          linarith [mul_nonneg hc_pos.le (abs_nonneg w)]
        rw [mul_pow, sq_abs] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq hCw_pos.le
        have hsimp : C_w * (c_min ^ 2 * w ^ 2 / 2) = w ^ 2 := by
          dsimp only [C_w]; field_simp [hc_pos.ne']
        linarith
      have h3 : Real.exp (c_min * |w|) * G_dom w ≤ G_half w := by
        have htil := sphericalLag_tilted l A_min B_min (1 / 2) e₀ w
        have hhalf_eq : MovingPlanes.sphericalLag l ((1 - 1 / 2) * A_min) ((1 - 1 / 2) * B_min) e₀ w = G_half w := by
          dsimp only [G_half]; congr 1 <;> ring
        rw [hhalf_eq] at htil
        rw [← htil, mul_comm (G_dom w)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
        have hcm1 : c_min ≤ B_min / 2 := min_le_right _ _
        have hcm2 : c_min ≤ A_min / 2 := min_le_left _ _
        have habs_eq : |w| = max w 0 + max (-w) 0 := by
          rcases le_total 0 w with hw | hw
          · rw [abs_of_nonneg hw, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), add_zero]
          · rw [abs_of_nonpos hw, max_eq_right hw, max_eq_left (neg_nonneg.mpr hw), zero_add]
        rw [habs_eq, mul_add]
        linarith [mul_le_mul_of_nonneg_right hcm1 (le_max_right w 0),
          mul_le_mul_of_nonneg_right hcm2 (le_max_right (-w) 0)]
      calc w ^ 2 * G s w ≤ w ^ 2 * G_dom w := h1
        _ ≤ (C_w * Real.exp (c_min * |w|)) * G_dom w :=
            mul_le_mul_of_nonneg_right h2 (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
        _ = C_w * (Real.exp (c_min * |w|) * G_dom w) := by ring
        _ ≤ C_w * G_half w := mul_le_mul_of_nonneg_left h3 hCw_pos.le
    refine ⟨C_w * ∫ w, G_half w, fun s => ?_⟩
    have hint_s : Integrable (fun w => w ^ 2 * G s w) volume := by
      refine (hGhalf_int.const_mul C_w).mono'
        (((measurable_id.pow_const 2).mul (measurable_sphericalLag _ _ _ _)).aestronglyMeasurable)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg w) (hG_nn s w))]
      exact hw_bound s w
    refine ⟨hint_s, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono hint_s (hGhalf_int.const_mul C_w) (hw_bound s)
  -- 5. Uniform L¹ mass bound `IG_max > 0`
  have hIG : ∃ IG_max : ℝ, 0 < IG_max ∧ ∀ s : Segment, (∫ w, G s w) ≤ IG_max := by
    refine ⟨max (∫ w, G_dom w) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
    exact (integral_mono (hG_int s) hGdom_int (hG_le_dom s)).trans (le_max_left _ _)
  exact ⟨hpos, hcont, hmod, hJ₂, hIG⟩

/-- Explicit cross-lower and Harnack ratio comparison bounds for EVERY `x ∈ fiber (cylOfExponents E)`
whose unrolled potentials are strictly decreasing (`E.α` arbitrary in `(0, n)`, `min(P, Q) < 1` allowed!). -/
lemma fiber_comparison_bounds {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    let l := (n : ℝ) - E.α
    let ω := (volume : Measure (Space n)).toSphere.real univ
    let c₁ := ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.Q + 1) * (E.b - E.γ))
    let c₂ := ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.P + 1) * (E.a - E.β))
    let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
    0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ C₂ ∧
    (∀ t, c₁ * x.2 t ^ E.Q ≤ x.1 t) ∧
    (∀ t, c₂ * x.1 t ^ E.P ≤ x.2 t) ∧
    (∀ t s, x.1 t / x.1 s ≤ C₂ * Real.exp ((E.a - E.β) * max (t - s) 0 + (E.b - E.γ) * max (s - t) 0)) ∧
    (∀ t s, x.2 t / x.2 s ≤ C₂ * Real.exp ((E.b - E.γ) * max (t - s) 0 + (E.a - E.β) * max (s - t) 0)) := by
  intro l ω c₁ c₂ C₂
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hA : 0 < E.a - E.β := hid.A_pos
  have hB : 0 < E.b - E.γ := hid.B_pos
  have hAB : E.a - E.β + (E.b - E.γ) = l := hid.sumAB
  have hl : 0 < l := sub_pos.mpr E.admissible.subdim
  have hln : l < n := sub_lt_self _ E.admissible.order
  have hω_pos : 0 < ω := surface_real_univ_pos hn
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hC₂_ge : 1 ≤ C₂ := by
    have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := Real.one_le_rpow one_le_two hl.le
    have h3l : (1 : ℝ) ≤ (3 : ℝ) ^ l := Real.one_le_rpow (by norm_num) hl.le
    have hfrac : 0 < (n : ℝ) / ((n : ℝ) - l) := div_pos (LiebExistence.dim_pos E) (sub_pos.mpr hln)
    have hsum : 1 ≤ (2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l := by
      linarith [mul_pos (zero_lt_one.trans_le h2l) hfrac]
    dsimp only [C₂]
    nlinarith
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  -- Step 1: Cross lower bounds via `MorseCompactness.cylindrical_cross_lower`
  have hG_int : Integrable (cylOfExponents E).G volume :=
    TailsAndChart.spherical_subcritical he hl hln hA hB
  have hanti_u : Antitone (fun s => Real.exp (-(E.a - E.β) * s) * x.1 s) := by
    intro s₁ s₂ h12
    have h1 : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp s₁) = Real.exp (-(E.a - E.β) * s₁) * x.1 s₁ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    have h2 : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp s₂) = Real.exp (-(E.a - E.β) * s₂) * x.1 s₂ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    dsimp only
    rw [← h1, ← h2]
    exact hdec.1.antitoneOn (Real.exp_pos s₁) (Real.exp_pos s₂) (Real.exp_le_exp.mpr h12)
  have hanti_v : Antitone (fun s => Real.exp (-(E.b - E.γ) * s) * x.2 s) := by
    intro s₁ s₂ h12
    have h1 : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp s₁) = Real.exp (-(E.b - E.γ) * s₁) * x.2 s₁ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    have h2 : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp s₂) = Real.exp (-(E.b - E.γ) * s₂) * x.2 s₂ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    dsimp only
    rw [← h1, ← h2]
    exact hdec.2.antitoneOn (Real.exp_pos s₁) (Real.exp_pos s₂) (Real.exp_le_exp.mpr h12)
  have heq1 : ∀ t, Integrable (fun s => (cylOfExponents E).G (t - s) * x.2 s ^ E.Q) volume ∧
      x.1 t = ∫ s, (cylOfExponents E).G (t - s) * x.2 s ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hx.1.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields] at h
    change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
    have heqt : x.1 t = ∫ s, (cylOfExponents E).G (t - s) * x.2 s ^ E.Q := by
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx1_pos t).ne'), heqt⟩
  have heq2 : ∀ t, Integrable (fun s => TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P) volume ∧
      x.2 t = ∫ s, TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P := fun t => by
    have h := congrFun (congrArg Prod.snd hx.1.1) t
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
    change x.2 t = ∫ z, (cylOfExponents E).G z * x.1 (t + z) ^ E.P at h
    have heqt : x.2 t = ∫ s, TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P := by
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (t + z) ^ E.P) t]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [TailsAndChart.rev]
      rw [add_sub_cancel, neg_sub]
    exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx2_pos t).ne'), heqt⟩
  have hloc1 : IntegrableOn (fun w => (cylOfExponents E).G w * Real.exp (-E.Q * (E.b - E.γ) * w)) (Icc 0 1) volume := by
    refine hG_int.integrableOn.mono'
      (((measurable_sphericalLag _ _ _ _).mul (by fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun w hw => ?_)
    have hnn : 0 ≤ (cylOfExponents E).G w := MovingPlanes.sphericalLag_nonneg _ _ _ _ w
    have hQB : 0 < E.Q * (E.b - E.γ) := mul_pos hQ hB
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnn
      (Real.exp_le_one_iff.mpr (by nlinarith [hw.1, hQB]))
  have hloc2 : IntegrableOn (fun w => TailsAndChart.rev (cylOfExponents E).G w * Real.exp (-E.P * (E.a - E.β) * w)) (Icc 0 1) volume := by
    have hrev_int : Integrable (TailsAndChart.rev (cylOfExponents E).G) volume := hG_int.comp_neg
    refine hrev_int.integrableOn.mono'
      ((((measurable_sphericalLag _ _ _ _).comp measurable_neg).mul (by fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun w hw => ?_)
    have hnn : 0 ≤ TailsAndChart.rev (cylOfExponents E).G w := MovingPlanes.sphericalLag_nonneg _ _ _ _ (-w)
    have hPA : 0 < E.P * (E.a - E.β) := mul_pos hP hA
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnn
      (Real.exp_le_one_iff.mpr (by nlinarith [hw.1, hPA]))
  have hc1_le : c₁ ≤ ∫ w in Icc (0 : ℝ) 1, (cylOfExponents E).G w * Real.exp (-E.Q * (E.b - E.γ) * w) := by
    have hconst : c₁ = ∫ _w in Icc (0 : ℝ) 1, c₁ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne)) hloc1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with w hw hw0
    have hr1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw0))
    have hang := (angularMass_bounds he hl (Real.exp_pos _).le hr1).1
    dsimp only [c₁, cylOfExponents, MovingPlanes.sphericalLag]
    rw [max_eq_left hw.1, max_eq_right (neg_nonpos.mpr hw.1), mul_zero, sub_zero]
    have hexp_le : Real.exp (-(E.Q + 1) * (E.b - E.γ)) ≤ Real.exp (-(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w) := by
      apply Real.exp_le_exp.mpr
      have : -(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w = -(E.Q + 1) * (E.b - E.γ) * w := by ring
      rw [this]
      have hQB1 : 0 < (E.Q + 1) * (E.b - E.γ) := mul_pos (by linarith) hB
      nlinarith [hw.2, hQB1]
    calc ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.Q + 1) * (E.b - E.γ))
        ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.Q + 1) * (E.b - E.γ)) :=
          mul_le_mul_of_nonneg_right hang (Real.exp_pos _).le
      _ ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w) :=
          mul_le_mul_of_nonneg_left hexp_le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ = Real.exp (-(E.b - E.γ) * w) *
          MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-E.Q * (E.b - E.γ) * w) := by rw [Real.exp_add]; ring
  have hc2_le : c₂ ≤ ∫ w in Icc (0 : ℝ) 1, TailsAndChart.rev (cylOfExponents E).G w * Real.exp (-E.P * (E.a - E.β) * w) := by
    have hconst : c₂ = ∫ _w in Icc (0 : ℝ) 1, c₂ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne)) hloc2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with w hw hw0
    have hr1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw0))
    have hang := (angularMass_bounds he hl (Real.exp_pos _).le hr1).1
    change c₂ ≤ TailsAndChart.rev (MovingPlanes.sphericalLag l (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n)) w *
      Real.exp (-E.P * (E.a - E.β) * w)
    rw [sphericalLag_rev]
    dsimp only [c₂, MovingPlanes.sphericalLag]
    rw [max_eq_left hw.1, max_eq_right (neg_nonpos.mpr hw.1), mul_zero, sub_zero]
    have hexp_le : Real.exp (-(E.P + 1) * (E.a - E.β)) ≤ Real.exp (-(E.a - E.β) * w + -E.P * (E.a - E.β) * w) := by
      apply Real.exp_le_exp.mpr
      have : -(E.a - E.β) * w + -E.P * (E.a - E.β) * w = -(E.P + 1) * (E.a - E.β) * w := by ring
      rw [this]
      have hPA1 : 0 < (E.P + 1) * (E.a - E.β) := mul_pos (by linarith) hA
      nlinarith [hw.2, hPA1]
    calc ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.P + 1) * (E.a - E.β))
        ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.P + 1) * (E.a - E.β)) :=
          mul_le_mul_of_nonneg_right hang (Real.exp_pos _).le
      _ ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.a - E.β) * w + -E.P * (E.a - E.β) * w) :=
          mul_le_mul_of_nonneg_left hexp_le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ = Real.exp (-(E.a - E.β) * w) *
          MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-E.P * (E.a - E.β) * w) := by rw [Real.exp_add]; ring
  have hcross1 : ∀ t, c₁ * x.2 t ^ E.Q ≤ x.1 t := fun t =>
    (mul_le_mul_of_nonneg_right hc1_le (Real.rpow_pos_of_pos (hx2_pos t) _).le).trans
      (MorseCompactness.cylindrical_cross_lower hQ (MovingPlanes.sphericalLag_nonneg _ _ _ _) hx2_pos
        hanti_v hloc1 heq1 t)
  have hcross2 : ∀ t, c₂ * x.1 t ^ E.P ≤ x.2 t := fun t =>
    (mul_le_mul_of_nonneg_right hc2_le (Real.rpow_pos_of_pos (hx1_pos t) _).le).trans
      (MorseCompactness.cylindrical_cross_lower hP (fun w => MovingPlanes.sphericalLag_nonneg _ _ _ _ (-w)) hx1_pos
        hanti_u hloc2 heq2 t)
  -- Step 2: Harnack ratio bounds via `MovingPlanes.cylinder_comparison` + `solves_of_fiber`!
  obtain ⟨_, hReg1, hReg2, hrow1, hrow2⟩ := solves_of_fiber E hx
  let z := physicalPairOfFields E x
  let e₀ := SecantSpectrum.standardPole n
  have hne_exp : ∀ t : ℝ, Real.exp t • e₀ ≠ 0 := fun t h0 => by
    have := congrArg norm h0
    rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one, norm_zero] at this
    exact (Real.exp_pos t).ne' this
  have hnm_exp : ∀ t : ℝ, ‖Real.exp t • e₀‖ = Real.exp t := fun t => by
    rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one]
  -- Ratio bound for `x.1` (from `hrow1`, source `F₂` built from `z.2`, `A_param = E.b - E.γ`, `l - A_param = E.a - E.β`)
  have hratio1 : ∀ t s, x.1 t / x.1 s ≤ C₂ * Real.exp ((E.a - E.β) * max (t - s) 0 + (E.b - E.γ) * max (s - t) 0) := by
    let F₂ : ℝ → ℝ := fun r => r ^ (-E.γ) * (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q
    have hF₂_nn : ∀ r, 0 < r → 0 ≤ F₂ r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_pos (Real.exp_pos _) (hx2_pos _)).le) _)
    have hF₂_anti : AntitoneOn F₂ (Ioi 0) := by
      intro r₁ hr₁ r₂ hr₂ h12
      have hpos1 : 0 < Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₁ :=
        mul_pos (Real.rpow_pos_of_pos hr₁ _) (mul_pos (Real.exp_pos _) (hx2_pos _))
      have hpos2 : 0 < Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₂ :=
        mul_pos (Real.rpow_pos_of_pos hr₂ _) (mul_pos (Real.exp_pos _) (hx2_pos _))
      have hphys_le : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₂ ≤
          Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₁ :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.right))
          (hdec.2.antitoneOn hr₁ hr₂ h12) (mul_pos (Real.exp_pos _) (hx2_pos _)).le (Real.rpow_pos_of_pos hr₁ _).le
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.right))
        (Real.rpow_le_rpow hpos2.le hphys_le hQ.le) (Real.rpow_pos_of_pos hpos2 _).le (Real.rpow_pos_of_pos hr₁ _).le
    have hF₂_meas : Measurable F₂ := by
      unfold F₂ Secant.physical Secant.factor
      exact (measurable_id.pow_const (-E.γ)).mul (((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q)
    have hF₂_eq_X : ∀ t : ℝ, MovingPlanes.X l E.γ E.Q z.2 (Real.exp t • e₀) =
        ∫ y, riesz l (Real.exp t • e₀) y * F₂ ‖y‖ := fun t => rfl
    have hF₂_int : ∀ t : ℝ, Integrable (fun y => riesz l (Real.exp t • e₀) y * F₂ ‖y‖) := fun t => by
      apply Integrable.of_integral_ne_zero
      rw [← hF₂_eq_X t]
      have hpos := hReg1.pos (Real.exp t • e₀) (hne_exp t)
      rw [hrow1 _ (hne_exp t)] at hpos
      exact (pos_of_mul_pos_right hpos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne_exp t)) _).le).ne'
    have hx1_B : ∀ t : ℝ, x.1 t = Real.exp (-(E.b - E.γ) * t) * MovingPlanes.B l F₂ e₀ t := fun t => by
      have hr := hrow1 (Real.exp t • e₀) (hne_exp t)
      simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm_exp t] at hr
      have hX_val : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp t) =
          MovingPlanes.X l E.γ E.Q z.2 (Real.exp t • e₀) :=
        mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos t) (-E.β)).ne' hr
      unfold MovingPlanes.B
      rw [← hF₂_eq_X t, ← hX_val]
      unfold SecantSpectrum.unroll
      rw [Real.log_exp, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : -(E.b - E.γ) * t + l * t + -((E.a - E.β) * t) = 0 := by linear_combination t * hAB.symm
      rw [h0, Real.exp_zero, one_mul]
    intro t s
    have hcc := (MovingPlanes.cylinder_comparison hl hln hF₂_nn hF₂_anti hF₂_meas he hF₂_int (fun t => x.1 t) hx1_B t s).2
    rw [show l - (E.b - E.γ) = E.a - E.β by linarith] at hcc
    exact (div_le_iff₀ (hx1_pos s)).mpr hcc
  -- Ratio bound for `x.2` (from `hrow2`, source `F₁` built from `z.1`, `A_param = E.a - E.β`, `l - A_param = E.b - E.γ`)
  have hratio2 : ∀ t s, x.2 t / x.2 s ≤ C₂ * Real.exp ((E.b - E.γ) * max (t - s) 0 + (E.a - E.β) * max (s - t) 0) := by
    let F₁ : ℝ → ℝ := fun r => r ^ (-E.β) * (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P
    have hF₁_nn : ∀ r, 0 < r → 0 ≤ F₁ r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_pos (Real.exp_pos _) (hx1_pos _)).le) _)
    have hF₁_anti : AntitoneOn F₁ (Ioi 0) := by
      intro r₁ hr₁ r₂ hr₂ h12
      have hpos1 : 0 < Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₁ :=
        mul_pos (Real.rpow_pos_of_pos hr₁ _) (mul_pos (Real.exp_pos _) (hx1_pos _))
      have hpos2 : 0 < Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₂ :=
        mul_pos (Real.rpow_pos_of_pos hr₂ _) (mul_pos (Real.exp_pos _) (hx1_pos _))
      have hphys_le : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₂ ≤
          Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₁ :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.left))
          (hdec.1.antitoneOn hr₁ hr₂ h12) (mul_pos (Real.exp_pos _) (hx1_pos _)).le (Real.rpow_pos_of_pos hr₁ _).le
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.left))
        (Real.rpow_le_rpow hpos2.le hphys_le hP.le) (Real.rpow_pos_of_pos hpos2 _).le (Real.rpow_pos_of_pos hr₁ _).le
    have hF₁_meas : Measurable F₁ := by
      unfold F₁ Secant.physical Secant.factor
      exact (measurable_id.pow_const (-E.β)).mul (((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P)
    have hF₁_eq_X : ∀ t : ℝ, MovingPlanes.X l E.β E.P z.1 (Real.exp t • e₀) =
        ∫ y, riesz l (Real.exp t • e₀) y * F₁ ‖y‖ := fun t => rfl
    have hF₁_int : ∀ t : ℝ, Integrable (fun y => riesz l (Real.exp t • e₀) y * F₁ ‖y‖) := fun t => by
      apply Integrable.of_integral_ne_zero
      rw [← hF₁_eq_X t]
      have hpos := hReg2.pos (Real.exp t • e₀) (hne_exp t)
      rw [hrow2 _ (hne_exp t)] at hpos
      exact (pos_of_mul_pos_right hpos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne_exp t)) _).le).ne'
    have hx2_B : ∀ t : ℝ, x.2 t = Real.exp (-(E.a - E.β) * t) * MovingPlanes.B l F₁ e₀ t := fun t => by
      have hr := hrow2 (Real.exp t • e₀) (hne_exp t)
      simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm_exp t] at hr
      have hX_val : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp t) =
          MovingPlanes.X l E.β E.P z.1 (Real.exp t • e₀) :=
        mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos t) (-E.γ)).ne' hr
      unfold MovingPlanes.B
      rw [← hF₁_eq_X t, ← hX_val]
      unfold SecantSpectrum.unroll
      rw [Real.log_exp, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : -(E.a - E.β) * t + l * t + -((E.b - E.γ) * t) = 0 := by linear_combination t * hAB.symm
      rw [h0, Real.exp_zero, one_mul]
    intro t s
    have hcc := (MovingPlanes.cylinder_comparison hl hln hF₁_nn hF₁_anti hF₁_meas he hF₁_int (fun t => x.2 t) hx2_B t s).2
    rw [show l - (E.a - E.β) = E.b - E.γ by linarith] at hcc
    exact (div_le_iff₀ (hx2_pos s)).mpr hcc
  exact ⟨hc₁_pos, hc₂_pos, hC₂_ge, hcross1, hcross2, hratio1, hratio2⟩

/-- Uniform supremum upper bound `M_sup ≥ 1`, uniform cross-lower constant `0 < c_low ≤ 1`,
and uniform energy lower bound `c_en > 0` across the ENTIRE continuation segment `Segment`. -/
lemma path_uniform_sup_and_energy {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s)) :
    (∃ M_sup : ℝ, 1 ≤ M_sup ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup) ∧
    (∃ c_low : ℝ, 0 < c_low ∧ c_low ≤ 1 ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t) ∧
    (∃ c_en : ℝ, 0 < c_en ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        c_en ≤ ∫ t, x.1 t ^ ((pathExponents e s).P + 1)) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  let l := (n : ℝ) - e.α
  let ω := (volume : Measure (Space n)).toSphere.real univ
  have hω_pos : 0 < ω := surface_real_univ_pos hn
  have : CompactSpace Segment := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (univ : Set Segment).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) := by
    have := (pathCylinder_continuous_params e).2.2.1
    exact this.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) := by
    have := (pathCylinder_continuous_params e).2.2.2
    exact this.congr fun s => (pathExponents_Q e s).symm
  obtain ⟨sPmax, _, hPmax⟩ := isCompact_univ.exists_isMaxOn hne hP_cont.continuousOn
  obtain ⟨sQmax, _, hQmax⟩ := isCompact_univ.exists_isMaxOn hne hQ_cont.continuousOn
  obtain ⟨sPQmin, _, hPQmin⟩ := isCompact_univ.exists_isMinOn hne (hP_cont.mul hQ_cont).continuousOn
  let P_max := (pathExponents e sPmax).P
  let Q_max := (pathExponents e sQmax).Q
  let PQ_min := (pathExponents e sPQmin).P * (pathExponents e sPQmin).Q
  have hPmax_pos : 0 < P_max := (Riesz.steinWeiss (pathExponents e sPmax).admissible).P_pos
  have hQmax_pos : 0 < Q_max := (Riesz.steinWeiss (pathExponents e sQmax).admissible).Q_pos
  have hPQmin_gt : 1 < PQ_min := (pathExponents e sPQmin).product
  let R_max := max P_max Q_max
  have hRmax_pos : 0 < R_max := lt_max_of_lt_left hPmax_pos
  -- Uniform cross-lower constant `c_low ∈ (0, 1]`
  let c_low : ℝ := min 1 (ω * (2 : ℝ) ^ (-l) * Real.exp (-(R_max + 1) * l))
  have hc_low_pos : 0 < c_low := lt_min zero_lt_one (by positivity)
  have hc_low_le1 : c_low ≤ 1 := min_le_left _ _
  have hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t := fun s x hx t => by
    have hx' : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    have hcb := fiber_comparison_bounds (pathExponents e s) hx' (hdec_all s x hx')
    have hA_le : (pathExponents e s).a - (pathExponents e s).β ≤ l := by
      have hs : (pathExponents e s).a - (pathExponents e s).β + ((pathExponents e s).b - (pathExponents e s).γ) = l :=
        (Riesz.steinWeiss (pathExponents e s).admissible).sumAB
      have hB : 0 < (pathExponents e s).b - (pathExponents e s).γ :=
        (Riesz.steinWeiss (pathExponents e s).admissible).B_pos
      linarith
    have hB_le : (pathExponents e s).b - (pathExponents e s).γ ≤ l := by
      have hs : (pathExponents e s).a - (pathExponents e s).β + ((pathExponents e s).b - (pathExponents e s).γ) = l :=
        (Riesz.steinWeiss (pathExponents e s).admissible).sumAB
      have hA : 0 < (pathExponents e s).a - (pathExponents e s).β :=
        (Riesz.steinWeiss (pathExponents e s).admissible).A_pos
      linarith
    have hPs_le : (pathExponents e s).P ≤ R_max := (hPmax (mem_univ s)).trans (le_max_left _ _)
    have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
    have hc1 : c_low ≤ ω * (2 : ℝ) ^ (-l) * Real.exp (-((pathExponents e s).Q + 1) * ((pathExponents e s).b - (pathExponents e s).γ)) := by
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
      have hB0 : 0 < (pathExponents e s).b - (pathExponents e s).γ := (Riesz.steinWeiss (pathExponents e s).admissible).B_pos
      nlinarith
    have hc2 : c_low ≤ ω * (2 : ℝ) ^ (-l) * Real.exp (-((pathExponents e s).P + 1) * ((pathExponents e s).a - (pathExponents e s).β)) := by
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
      have hA0 : 0 < (pathExponents e s).a - (pathExponents e s).β := (Riesz.steinWeiss (pathExponents e s).admissible).A_pos
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hc1 (Real.rpow_pos_of_pos (hx.2.2.1.pos t) _).le).trans (hcb.2.2.2.1 t),
      (mul_le_mul_of_nonneg_right hc2 (Real.rpow_pos_of_pos (hx.2.1.pos t) _).le).trans (hcb.2.2.2.2.1 t)⟩
  -- Uniform supremum upper bound `M_sup ≥ 1` via `MorseCompactness.universal_sup_upper`
  let M_sup : ℝ := max 1 (c_low ^ (-(R_max + 1) / (PQ_min - 1)))
  have hM_sup_ge1 : 1 ≤ M_sup := le_max_left _ _
  have hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup := fun s x hx t => by
    have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
    have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
    have hPQ := (pathExponents e s).product
    have hcr := hcross_all s x hx t
    have hup := MorseCompactness.universal_sup_upper hP0 hQ0 hPQ hc_low_pos hc_low_pos
      (hx.2.1.pos t) (hx.2.2.1.pos t) hcr.1 hcr.2
    have hPQ_ge : PQ_min - 1 ≤ (pathExponents e s).P * (pathExponents e s).Q - 1 := by
      have hPQ_s : PQ_min ≤ (pathExponents e s).P * (pathExponents e s).Q := hPQmin (mem_univ s)
      linarith
    have hPQm_pos : 0 < PQ_min - 1 := sub_pos.mpr hPQmin_gt
    have hPs_le : (pathExponents e s).P ≤ R_max := (hPmax (mem_univ s)).trans (le_max_left _ _)
    have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
    have hbase : ∀ (r : ℝ), 0 < r → r ≤ R_max →
        (c_low * c_low ^ r) ^ (-(1 / ((pathExponents e s).P * (pathExponents e s).Q - 1))) ≤ M_sup := fun r hr0 hrR => by
      have hcomb : c_low * c_low ^ r = c_low ^ (1 + r) := by
        rw [Real.rpow_one_add' hc_low_pos.le (by linarith)]
      rw [hcomb, ← Real.rpow_mul hc_low_pos.le]
      have hexp : -(R_max + 1) / (PQ_min - 1) ≤ (1 + r) * -(1 / ((pathExponents e s).P * (pathExponents e s).Q - 1)) := by
        rw [neg_div, mul_neg, neg_le_neg_iff, mul_one_div]
        exact div_le_div₀ (by linarith) (by linarith) hPQm_pos hPQ_ge
      exact (Real.rpow_le_rpow_of_exponent_ge hc_low_pos hc_low_le1 hexp).trans (le_max_right _ _)
    exact ⟨hup.1.trans (hbase _ hQ0 hQs_le), hup.2.trans (hbase _ hP0 hPs_le)⟩
  -- Uniform energy lower bound `c_en > 0` via `sup_lower_bound` + `convolution_diff_le` + `hG_mod` + `energy_lower_of_modulus`
  obtain ⟨_, _, hG_mod, _, ⟨IG_max, hIG_pos, hIG_le⟩⟩ := path_kernel_props e
  let IG₁ : ℝ := max IG_max 1
  have hIG₁_ge1 : 1 ≤ IG₁ := le_max_right _ _
  have hIG₁_pos : 0 < IG₁ := lt_of_lt_of_le zero_lt_one hIG₁_ge1
  let c₀ : ℝ := IG₁ ^ (-(1 + R_max) / (PQ_min - 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hIG₁_pos _
  let M_src : ℝ := M_sup ^ R_max
  have hMsrc_pos : 0 < M_src := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM_sup_ge1) _
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := hG_mod (c₀ / (2 * M_src)) (by positivity)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let c_en : ℝ := 2 * δ' * (min 1 (c₀ / 2)) ^ (P_max + 1)
  have hc_en_pos : 0 < c_en := by
    have : 0 < min 1 (c₀ / 2) := lt_min zero_lt_one (half_pos hc₀_pos)
    dsimp only [c_en]; positivity
  have hen_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        c_en ≤ ∫ t, x.1 t ^ ((pathExponents e s).P + 1) := fun s x hx => by
    have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
    have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
    have hPQ := (pathExponents e s).product
    have hx' : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    have hint1 : Integrable (fun t => x.1 t ^ ((pathExponents e s).P + 1)) volume :=
      (fiber_regular_and_energy (pathExponents e s) hx').2.2.2.2.1
    -- Both `x.1` and `x.2` attain their global maxima on `ℝ` since they belong to `C₀(ℝ, ℝ)` and are positive
    have hex_max : ∀ f : C₀(ℝ, ℝ), (∀ t, 0 < f t) → ∃ t₀ : ℝ, ∀ t, f t ≤ f t₀ := fun f hf_pos => by
      have h0 : Tendsto f (cocompact ℝ) (𝓝 0) := f.zero_at_infty'
      have hev := h0.eventually (gt_mem_nhds (hf_pos 0))
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hev
      obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp hev.1
      obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp hev.2
      let R : ℝ := max (max (-R₁) R₂) 1
      have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
        ⟨0, by linarith, hR0⟩ f.continuous.continuousOn
      refine ⟨t₀, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-R) R
      · exact ht₀_max ht
      · have h0_le : f 0 ≤ f t₀ := ht₀_max ⟨by linarith, hR0⟩
        have hlt : f t < f 0 := by
          rcases lt_or_ge t (-R) with hlt' | hge'
          · exact hR₁ t (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
          · have hgt' : R < t := by
              by_contra hle; push Not at hle; exact ht ⟨hge', hle⟩
            exact hR₂ t (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
        exact hlt.le.trans h0_le
    obtain ⟨t₀, ht₀⟩ := hex_max x.1 hx.2.1.pos
    obtain ⟨s₀, hs₀⟩ := hex_max x.2 hx.2.2.1.pos
    have hG_int_s : Integrable (pathCylinder e s.1).G volume :=
      TailsAndChart.spherical_subcritical (SecantSpectrum.standardPole_unit hn) hl
        (sub_lt_self _ e.admissible.order) (pathA_pos e s.2) (pathB_pos e s.2)
    have heq1_s : ∀ t, x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1 at h
      rw [← pathExponents_Q e s] at h
      rw [h, ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
      simp_rw [sub_sub_cancel]
    have heq2_s : ∀ y, x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1 at h
      rw [← pathExponents_P e s] at h
      rw [h, ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
      simp_rw [add_sub_cancel]
    have hMu_le : x.1 t₀ ≤ IG₁ * x.2 s₀ ^ (pathExponents e s).Q := by
      rw [heq1_s t₀]
      have hdom : Integrable (fun y => (pathCylinder e s.1).G (t₀ - y) * x.2 s₀ ^ (pathExponents e s).Q) volume :=
        (hG_int_s.comp_sub_left t₀).mul_const _
      have hint_row : Integrable (fun y => (pathCylinder e s.1).G (t₀ - y) * x.2 y ^ (pathExponents e s).Q) volume :=
        Integrable.of_integral_ne_zero ((heq1_s t₀).symm.trans_ne (hx.2.1.pos t₀).ne')
      have hle : (∫ y, (pathCylinder e s.1).G (t₀ - y) * x.2 y ^ (pathExponents e s).Q) ≤
          ∫ y, (pathCylinder e s.1).G (t₀ - y) * x.2 s₀ ^ (pathExponents e s).Q :=
        integral_mono hint_row hdom fun y =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.2.2.1.pos y).le (hs₀ y) hQ0.le)
            (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
      rw [integral_mul_const, integral_sub_left_eq_self (pathCylinder e s.1).G volume t₀] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ((hIG_le s).trans (le_max_left _ _))
        (Real.rpow_pos_of_pos (hx.2.2.1.pos s₀) _).le)
    have hMv_le : x.2 s₀ ≤ IG₁ * x.1 t₀ ^ (pathExponents e s).P := by
      rw [heq2_s s₀]
      have hdom : Integrable (fun t => (pathCylinder e s.1).G (t - s₀) * x.1 t₀ ^ (pathExponents e s).P) volume :=
        (hG_int_s.comp_sub_right s₀).mul_const _
      have hint_col : Integrable (fun t => (pathCylinder e s.1).G (t - s₀) * x.1 t ^ (pathExponents e s).P) volume :=
        Integrable.of_integral_ne_zero ((heq2_s s₀).symm.trans_ne (hx.2.2.1.pos s₀).ne')
      have hle : (∫ t, (pathCylinder e s.1).G (t - s₀) * x.1 t ^ (pathExponents e s).P) ≤
          ∫ t, (pathCylinder e s.1).G (t - s₀) * x.1 t₀ ^ (pathExponents e s).P :=
        integral_mono hint_col hdom fun t =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.2.1.pos t).le (ht₀ t) hP0.le)
            (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
      rw [integral_mul_const, integral_sub_right_eq_self (pathCylinder e s.1).G s₀] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ((hIG_le s).trans (le_max_left _ _))
        (Real.rpow_pos_of_pos (hx.2.1.pos t₀) _).le)
    have hlow_t₀ : c₀ ≤ x.1 t₀ := by
      have hsb := (MorseCompactness.sup_lower_bound hP0 hQ0 hPQ hIG₁_pos (hx.2.1.pos t₀) (hx.2.2.1.pos s₀)
        hMu_le hMv_le).1
      refine le_trans ?_ hsb
      apply Real.rpow_le_rpow_of_exponent_le hIG₁_ge1
      have hPQ_ge : PQ_min - 1 ≤ (pathExponents e s).P * (pathExponents e s).Q - 1 := by
        have hPQ_s : PQ_min ≤ (pathExponents e s).P * (pathExponents e s).Q := hPQmin (mem_univ s)
        linarith
      have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hPQmin_gt) hPQ_ge
    have hmod_x1 : ∀ t, |t - t₀| ≤ δ' → |x.1 t - x.1 t₀| ≤ c₀ / 2 := fun t ht => by
      have hsrc_bd : ∀ y, |x.2 y ^ (pathExponents e s).Q| ≤ M_src := fun y => by
        have hy_pos : 0 < x.2 y := hx.2.2.1.pos y
        rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        have hyM : x.2 y ≤ M_sup := (hsup_all s x hx y).2
        have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
        exact (Real.rpow_le_rpow hy_pos.le hyM hQ0.le).trans
          (Real.rpow_le_rpow_of_exponent_le hM_sup_ge1 hQs_le)
      have hdiff := MorseCompactness.convolution_diff_le hMsrc_pos.le hG_int_s
        (x.2.continuous.measurable.pow_const _).aestronglyMeasurable hsrc_bd heq1_s t t₀
      have hlt : |t - t₀| < δ := ht.trans_lt (half_lt_self hδ_pos)
      have hG_small := hδ_mod s (t - t₀) hlt
      calc |x.1 t - x.1 t₀| ≤ M_src * ∫ w, |(pathCylinder e s.1).G (w + (t - t₀)) - (pathCylinder e s.1).G w| := hdiff
        _ ≤ M_src * (c₀ / (2 * M_src)) := mul_le_mul_of_nonneg_left hG_small.le hMsrc_pos.le
        _ = c₀ / 2 := by field_simp [hMsrc_pos.ne']
    have hel := MorseCompactness.energy_lower_of_modulus hP0 hc₀_pos hδ'_pos
      (fun t => (hx.2.1.pos t).le) hint1 hlow_t₀ hmod_x1
    refine le_trans ?_ hel
    dsimp only [c_en]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmin_pos : 0 < min 1 (c₀ / 2) := lt_min zero_lt_one (half_pos hc₀_pos)
    have hPs_mem : (pathExponents e s).P ≤ P_max := hPmax (mem_univ s)
    have hPs_le : (pathExponents e s).P + 1 ≤ P_max + 1 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hmin_pos (min_le_left _ _) hPs_le).trans
      (Real.rpow_le_rpow hmin_pos.le (min_le_right _ _) (by linarith))
  exact ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, ⟨c_low, hc_low_pos, hc_low_le1, hcross_all⟩, ⟨c_en, hc_en_pos, hen_all⟩⟩

/-- Uniform pointwise majorant `(2.5)` for the conjugated log-space kernel
`u(t)^((P-1)/2) * sphericalLag l A B e₀ (t - s) * v(s)^((Q-1)/2)` when `P > 1` (allows `Q ≤ 1`!). -/
private lemma unif_majorant_pointwise {n : ℕ} {l A B P Q A_min B_min Q_max κ_min κ_max M_sup c_low C₂ : ℝ}
    {e₀ : Space n} {u v : ℝ → ℝ}
    (_hP1 : 1 < P) (hQ0 : 0 < Q) (_hPQ : 1 < P * Q) (hQmax : Q ≤ Q_max)
    (hM_sup : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1) (hC₂ : 1 ≤ C₂)
    (_hκ_min_pos : 0 < κ_min)
    (hκ_ge : κ_min ≤ (P - 1) / 2 - P * (max (1 - Q) 0 / 2))
    (hκ_le : (P - 1) / 2 - P * (max (1 - Q) 0 / 2) ≤ κ_max)
    (hA_min : A_min ≤ (1 - max (1 - Q) 0 / 2) * A)
    (hB_min : B_min ≤ (1 - max (1 - Q) 0 / 2) * B)
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ s, 0 < v s)
    (hu_le : ∀ t, u t ≤ M_sup) (hv_le : ∀ s, v s ≤ M_sup)
    (hvu : ∀ t, c_low * u t ^ P ≤ v t)
    (hv_ratio : ∀ t s, v t / v s ≤ C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0))
    (t s : ℝ) :
    |u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ ((Q - 1) / 2)| ≤
      (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)) *
        u t ^ κ_min * MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
  let θ : ℝ := max (1 - Q) 0 / 2
  let κ : ℝ := (P - 1) / 2 - P * θ
  have hθ0 : 0 ≤ θ := div_nonneg (le_max_right _ _) zero_le_two
  have hθ_lt : θ < 1 / 2 := by
    have : max (1 - Q) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ]; linarith
  have hQθ_nn : 0 ≤ (Q - 1) / 2 + θ := by
    dsimp only [θ]
    rcases le_total 1 Q with h1Q | hQ1
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  have hQθ_le : (Q - 1) / 2 + θ ≤ (Q_max + 1) / 2 := by linarith
  have hG_nn : 0 ≤ MovingPlanes.sphericalLag l A B e₀ (t - s) := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hu_pos t) _).le hG_nn)
    (Real.rpow_pos_of_pos (hv_pos s) _).le)]
  -- Split `v s ^ ((Q - 1)/2) = v s ^ ((Q - 1)/2 + θ) * v s ^ (-θ)`
  have hvs_split : v s ^ ((Q - 1) / 2) = v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ) := by
    rw [← Real.rpow_add (hv_pos s)]; congr 1; ring
  have hvs_hi : v s ^ ((Q - 1) / 2 + θ) ≤ M_sup ^ ((Q_max + 1) / 2) :=
    (Real.rpow_le_rpow (hv_pos s).le (hv_le s) hQθ_nn).trans
      (Real.rpow_le_rpow_of_exponent_le hM_sup hQθ_le)
  have hvs_inv : (v s)⁻¹ ≤ C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0) * (v t)⁻¹ := by
    have h1 := hv_ratio t s
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (hv_pos t)).le
    have hL : v t / v s * (v t)⁻¹ = (v s)⁻¹ := by field_simp [(hv_pos t).ne', (hv_pos s).ne']
    rwa [hL] at h2
  have hvs_neg : v s ^ (-θ) ≤ C₂ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) * v t ^ (-θ) := by
    rw [Real.rpow_neg (hv_pos s).le, ← Real.inv_rpow (hv_pos s).le]
    have h1 := Real.rpow_le_rpow (inv_pos.mpr (hv_pos s)).le hvs_inv hθ0
    rw [Real.mul_rpow (mul_nonneg (by linarith) (Real.exp_pos _).le) (inv_pos.mpr (hv_pos t)).le,
      Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul,
      Real.inv_rpow (hv_pos t).le, ← Real.rpow_neg (hv_pos t).le, mul_comm _ θ] at h1
    have hCθ : C₂ ^ θ ≤ C₂ := by
      calc C₂ ^ θ ≤ C₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC₂ (by linarith)
        _ = C₂ := Real.rpow_one C₂
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCθ (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos (hv_pos t) _).le)
  have hvt_neg : v t ^ (-θ) ≤ c_low⁻¹ * u t ^ (-(P * θ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc_low_pos (Real.rpow_pos_of_pos (hu_pos t) P))
      (hvu t) (neg_nonpos.mpr hθ0)
    rw [Real.mul_rpow hc_low_pos.le (Real.rpow_pos_of_pos (hu_pos t) P).le,
      ← Real.rpow_mul (hu_pos t).le, mul_neg] at h1
    have hcθ : c_low ^ (-θ) ≤ c_low⁻¹ := by
      rw [← Real.rpow_neg_one c_low]
      exact Real.rpow_le_rpow_of_exponent_ge hc_low_pos hc_low_le1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hcθ (Real.rpow_pos_of_pos (hu_pos t) _).le)
  have hu_comb : u t ^ ((P - 1) / 2) * u t ^ (-(P * θ)) ≤ M_sup ^ (κ_max - κ_min) * u t ^ κ_min := by
    rw [← Real.rpow_add (hu_pos t), show (P - 1) / 2 + -(P * θ) = κ from rfl]
    have hrat_le1 : u t / M_sup ≤ 1 := (div_le_one (zero_lt_one.trans_le hM_sup)).mpr (hu_le t)
    have hrat_pos : 0 < u t / M_sup := div_pos (hu_pos t) (zero_lt_one.trans_le hM_sup)
    have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup
    have h1 : (u t / M_sup) ^ κ ≤ (u t / M_sup) ^ κ_min :=
      Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hκ_ge
    have h2 : u t ^ κ = M_sup ^ κ * (u t / M_sup) ^ κ := by
      rw [Real.div_rpow (hu_pos t).le hM0.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM0 _).ne']
    have h3 : M_sup ^ κ ≤ M_sup ^ κ_max := Real.rpow_le_rpow_of_exponent_le hM_sup hκ_le
    rw [h2]
    calc M_sup ^ κ * (u t / M_sup) ^ κ
        ≤ M_sup ^ κ_max * (u t / M_sup) ^ κ_min :=
          mul_le_mul h3 h1 (Real.rpow_pos_of_pos hrat_pos _).le (Real.rpow_pos_of_pos hM0 _).le
      _ = M_sup ^ (κ_max - κ_min) * u t ^ κ_min := by
          rw [Real.div_rpow (hu_pos t).le hM0.le, Real.rpow_sub hM0]
          ring
  have hG_dom : MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) ≤
      MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
    have hneg : -(t - s) = s - t := by ring
    rw [← hneg, sphericalLag_tilted]
    exact sphericalLag_mono_params hA_min hB_min (t - s)
  -- Assemble all factors
  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂
  rw [hvs_split]
  have hstep1 : v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ) ≤
      M_sup ^ ((Q_max + 1) / 2) * (C₂ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) * (c_low⁻¹ * u t ^ (-(P * θ)))) := by
    refine mul_le_mul hvs_hi ?_ (Real.rpow_pos_of_pos (hv_pos s) _).le (by positivity)
    exact hvs_neg.trans (mul_le_mul_of_nonneg_left hvt_neg (by positivity))
  have hstep2 : u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * (v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ)) ≤
      (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (u t ^ ((P - 1) / 2) * u t ^ (-(P * θ))) *
        (MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by
    have := mul_le_mul_of_nonneg_left hstep1
      (mul_nonneg (Real.rpow_pos_of_pos (hu_pos t) ((P - 1) / 2)).le hG_nn)
    linarith
  calc u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * (v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ))
      ≤ (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (u t ^ ((P - 1) / 2) * u t ^ (-(P * θ))) *
          (MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := hstep2
    _ ≤ (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (M_sup ^ (κ_max - κ_min) * u t ^ κ_min) *
          MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
        have hu_pos_t : 0 < u t := hu_pos t
        refine mul_le_mul (mul_le_mul_of_nonneg_left hu_comb (by positivity)) hG_dom
          (mul_nonneg hG_nn (Real.exp_pos _).le) (by positivity)
    _ = (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)) *
          u t ^ κ_min * MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by ring

private lemma c0_abs_sub_le_dist (f g : C₀(ℝ, ℝ)) (t : ℝ) : |f t - g t| ≤ dist f g := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, ← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) t

private lemma c0_vanish_of_pow {α : Type*} [TopologicalSpace α] {S : Set α} {p₀ : α}
    (proj : α → C₀(ℝ, ℝ)) (hcont : Continuous proj)
    (hpos : ∀ p ∈ S, ∀ t, 0 < proj p t) (hp₀ : p₀ ∈ S)
    {C_unif κ_min δ : ℝ} (hC : 0 < C_unif) (hκ : 0 < κ_min) (hδ : 0 < δ) :
    ∃ M > 0,
      (∀ t, M < |t| → C_unif * (proj p₀ t) ^ κ_min ≤ δ) ∧
      (∀ᶠ p in 𝓝[S] p₀, ∀ t, M < |t| → C_unif * (proj p t) ^ κ_min ≤ δ) := by
  let η_u : ℝ := (δ / C_unif) ^ κ_min⁻¹
  have hηu_pos : 0 < η_u := Real.rpow_pos_of_pos (div_pos hδ hC) _
  have h0 := (proj p₀).zero_at_infty'.eventually (gt_mem_nhds (half_pos hηu_pos))
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at h0
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp h0.1
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp h0.2
  let M : ℝ := max (max (-R₁) R₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx0_small : ∀ t, M < |t| → proj p₀ t < η_u / 2 := fun t ht => by
    rcases lt_or_ge t 0 with htn | htp
    · rw [abs_of_neg htn] at ht
      exact hR₁ t (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
    · rw [abs_of_nonneg htp] at ht
      exact hR₂ t (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
  have hlift : ∀ (f : C₀(ℝ, ℝ)), (∀ t, 0 < f t) → (∀ t, M < |t| → f t ≤ η_u) →
      ∀ t, M < |t| → C_unif * f t ^ κ_min ≤ δ := fun f hf_pos hle t ht => by
    have h1 := Real.rpow_le_rpow (hf_pos t).le (hle t ht) hκ.le
    dsimp only [η_u] at h1
    rw [← Real.rpow_mul (div_pos hδ hC).le, inv_mul_cancel₀ hκ.ne', Real.rpow_one] at h1
    calc C_unif * f t ^ κ_min ≤ C_unif * (δ / C_unif) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = δ := mul_div_cancel₀ _ hC.ne'
  refine ⟨M, hM_pos, hlift (proj p₀) (hpos p₀ hp₀)
    (fun t ht => (hx0_small t ht).le.trans (half_le_self hηu_pos.le)), ?_⟩
  have hdist_ev : ∀ᶠ p in 𝓝 p₀, dist (proj p) (proj p₀) < η_u / 2 :=
    Metric.tendsto_nhds.mp hcont.continuousAt.tendsto (η_u / 2) (half_pos hηu_pos)
  filter_upwards [nhdsWithin_le_nhds hdist_ev, self_mem_nhdsWithin] with p hp_dist hp_mem
  refine hlift (proj p) (hpos p hp_mem) fun t ht => ?_
  have hpt : |proj p t - proj p₀ t| < η_u / 2 := (c0_abs_sub_le_dist _ _ t).trans_lt hp_dist
  linarith [(abs_lt.mp hpt).2, hx0_small t ht]

private lemma representsGen_radialOfFiber_logConj_adj {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Compactness.RepresentsGen ((logConjOfFiber E ho hx hdec)†)
      (fun t y => x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) * x.2 t ^ ((E.Q - 1) / 2)) := by
  unfold logConjOfFiber
  dsimp only
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U : Riesz.L2 D.μ ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V : Riesz.L2 D.ν ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  change Compactness.RepresentsGen (((Compactness.isoCLM U).comp (D.C.comp (Compactness.isoCLM V.symm)))†) _
  rw [Compactness.adjoint_iso_conj U V D.C]
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  let w₁ : ℝ → ℝ := fun t => TailsAndChart.power (E.P + 1) x.1 t / M
  let w₂ : ℝ → ℝ := fun y => TailsAndChart.power (E.Q + 1) x.2 y / M
  have hw₁_m : Measurable w₁ := (x.1.continuous.measurable.pow_const _).div_const M
  have hw₂_m : Measurable w₂ := (x.2.continuous.measurable.pow_const _).div_const M
  have hw₁_pos : ∀ t, 0 < w₁ t := fun t => div_pos (Real.rpow_pos_of_pos (hx1_pos t) _) hM
  have hw₂_pos : ∀ y, 0 < w₂ y := fun y => div_pos (Real.rpow_pos_of_pos (hx2_pos y) _) hM
  have hswap_m : Measurable (Function.uncurry (Function.swap D.K)) := D.measurable.comp measurable_swap
  have h1 := representsGen_expPull_conj (μ₀ := volume.withDensity fun y => ENNReal.ofReal (w₂ y))
    (ν₀ := volume.withDensity fun t => ENNReal.ofReal (w₁ t)) hswap_m (TailsAndChart.adjoint_probability D)
  have h2 := Compactness.representsGen_lpWeightEquiv_conj (base₁ := volume) (base₂ := volume)
    hw₂_m hw₂_pos hw₁_m hw₁_pos h1
  have hclm_eq : (Compactness.isoCLM V).comp ((D.C†).comp (Compactness.isoCLM U.symm)) =
      (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₂_m hw₂_pos)).comp
        (((Compactness.isoCLM (expPullEquiv _)).comp
          ((D.C†).comp (Compactness.isoCLM (expPullEquiv _).symm))).comp
          (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₁_m hw₁_pos).symm)) := by
    ext g; rfl
  rw [hclm_eq]
  intro g
  filter_upwards [h2 g] with t ⟨hint, heq⟩
  have hker_ae : (fun y : ℝ => Real.sqrt (w₂ t) * Function.swap D.K (Real.exp t) (Real.exp y) * Real.sqrt (w₁ y) * g y) =ᵐ[volume]
      fun y : ℝ => x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) * x.2 t ^ ((E.Q - 1) / 2) * g y := by
    filter_upwards [volume.ae_ne t] with y hyt
    congr 1
    change Real.sqrt (w₂ t) * fiberKernel E x (Real.exp y) (Real.exp t) * Real.sqrt (w₁ y) = _
    rw [fiberKernel_exp E x hyt]
    have hs1 : Real.sqrt (w₁ y) = x.1 y ^ ((E.P + 1) / 2) / Real.sqrt M := by
      dsimp only [w₁, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx1_pos y) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx1_pos y).le, mul_one_div]
    have hs2 : Real.sqrt (w₂ t) = x.2 t ^ ((E.Q + 1) / 2) / Real.sqrt M := by
      dsimp only [w₂, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx2_pos t) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx2_pos t).le, mul_one_div]
    have hdiv1 : x.1 y ^ ((E.P + 1) / 2) / x.1 y = x.1 y ^ ((E.P - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx1_pos y).ne']; congr 1; ring
    have hdiv2 : x.2 t ^ ((E.Q + 1) / 2) / x.2 t = x.2 t ^ ((E.Q - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx2_pos t).ne']; congr 1; ring
    rw [hs1, hs2]
    have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    calc x.2 t ^ ((E.Q + 1) / 2) / Real.sqrt M *
          (M * (cylOfExponents E).G (y - t) / (x.1 y * x.2 t)) *
          (x.1 y ^ ((E.P + 1) / 2) / Real.sqrt M)
        = (M / (Real.sqrt M * Real.sqrt M)) * (x.1 y ^ ((E.P + 1) / 2) / x.1 y) *
            (cylOfExponents E).G (y - t) * (x.2 t ^ ((E.Q + 1) / 2) / x.2 t) := by ring
      _ = x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) *
            x.2 t ^ ((E.Q - 1) / 2) := by
            rw [hsqM, div_self hM.ne', one_mul, hdiv1, hdiv2]
  exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩

private lemma path_L_fwd_unif_sepRegion {n : ℕ} (e : Exponents n)
    {M_sup : ℝ} (hM_sup_ge1 : 1 ≤ M_sup)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (h H M : ℝ) (hh0 : 0 < h) (hhH : h < H) (hM0 : 0 < M) (η : ℝ) (hη : 0 < η) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s₀, x₀), ∀ q ∈ Compactness.sepRegion h H M,
      |p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2) * (pathCylinder e p.1.1).G (q.1 - q.2) *
          p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) -
       x₀.1 q.1 ^ (((pathExponents e s₀).P - 1) / 2) * (pathCylinder e s₀.1).G (q.1 - q.2) *
          x₀.2 q.2 ^ (((pathExponents e s₀).Q - 1) / 2)| ≤ η := by
  intro sol
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let ω := (volume : Measure (Space n)).toSphere.real univ
  have hH0 : 0 < H := hh0.trans hhH
  let R : ℝ := M + H
  have hR0 : 0 < R := by linarith
  obtain ⟨t₁, _, ht₁_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by linarith, hR0.le⟩ x₀.1.continuous.continuousOn
  obtain ⟨t₂, _, ht₂_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by linarith, hR0.le⟩ x₀.2.continuous.continuousOn
  let m₀ : ℝ := min (x₀.1 t₁) (x₀.2 t₂)
  have hm₀_pos : 0 < m₀ := lt_min (hx₀.2.1.pos t₁) (hx₀.2.2.1.pos t₂)
  have h1h : 0 < 1 - Real.exp (-h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0))
  let Ang_max : ℝ := ω * (1 - Real.exp (-h)) ^ (-l)
  have hAng_pos : 0 < Ang_max := mul_pos (surface_real_univ_pos hn) (Real.rpow_pos_of_pos h1h _)
  have hang_le : ∀ w : ℝ, h ≤ |w| → MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) ≤ Ang_max := fun w hw => by
    have h1 : Real.exp (-|w|) ≤ Real.exp (-h) := Real.exp_le_exp.mpr (neg_le_neg hw)
    have h2 := (angularMass_bounds he hl (Real.exp_pos _).le (h1.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0)))).2
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1h (by linarith) (neg_nonpos.mpr hl.le))
      (surface_real_univ_pos hn).le)
  have hP_cont := (pathCylinder_continuous_params e).2.2.1
  have hQ_cont := (pathCylinder_continuous_params e).2.2.2
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let P₀ := (pathExponents e s₀).P
  let Q₀ := (pathExponents e s₀).Q
  let A₀ := (pathCylinder e s₀.1).A
  let B₀ := (pathCylinder e s₀.1).B
  have hpow_unif : ∀ (r₀ : ℝ) (f₀ : C₀(ℝ, ℝ)), (∀ t ∈ Icc (-R) R, m₀ ≤ f₀ t ∧ f₀ t ≤ M_sup) →
      ∀ ε > 0, ∃ δ_f > 0, ∃ δ_r > 0, ∀ (f : C₀(ℝ, ℝ)) (r : ℝ),
        dist f f₀ < δ_f → |r - r₀| < δ_r →
          ∀ t ∈ Icc (-R) R, |f t ^ r - f₀ t ^ r₀| ≤ ε := fun r₀ f₀ hf₀ ε hε => by
    let K_box : Set (ℝ × ℝ) := Icc (m₀ / 2) (M_sup + 1) ×ˢ Icc (r₀ - 1) (r₀ + 1)
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    have hcont_pow : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ q.2) K_box := by
      intro q hq
      exact (ContinuousAt.rpow continuousAt_fst continuousAt_snd (Or.inl (by linarith [hq.1.1]))).continuousWithinAt
    have hunif_pow := hK_comp.uniformContinuousOn_of_continuous hcont_pow
    rw [Metric.uniformContinuousOn_iff] at hunif_pow
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif_pow ε hε
    refine ⟨min (m₀ / 2) (min 1 δ), lt_min (half_pos hm₀_pos) (lt_min zero_lt_one hδ_pos),
      min 1 δ, lt_min zero_lt_one hδ_pos, fun f r hff hrr t ht => ?_⟩
    have hft_dist : |f t - f₀ t| < min (m₀ / 2) (min 1 δ) := (c0_abs_sub_le_dist f f₀ t).trans_lt hff
    have h1 : (f t, r) ∈ K_box := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [(abs_lt.mp (hft_dist.trans_le (min_le_left _ _))).1, (hf₀ t ht).1]
      · linarith [(abs_lt.mp (hft_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2, (hf₀ t ht).2]
      · linarith [(abs_lt.mp (hrr.trans_le (min_le_left _ _))).1]
      · linarith [(abs_lt.mp (hrr.trans_le (min_le_left _ _))).2]
    have h2 : (f₀ t, r₀) ∈ K_box :=
      ⟨⟨by linarith [(hf₀ t ht).1], by linarith [(hf₀ t ht).2]⟩, ⟨by linarith, by linarith⟩⟩
    have hdist : dist (f t, r) (f₀ t, r₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hft_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        hrr.trans_le (min_le_right _ _)⟩
    exact (Real.dist_eq _ _ ▸ hδ (f t, r) h1 (f₀ t, r₀) h2 hdist).le
  let B_pow : ℝ := max (M_sup + 1) (m₀ / 2)⁻¹ ^ (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1) + 1
  have hBp_pos : 0 < B_pow := by positivity
  let B_G : ℝ := Ang_max + 1
  have hBG_pos : 0 < B_G := by positivity
  let ε_step : ℝ := η / (3 * (B_pow * B_G * B_pow + 1))
  have hεs_pos : 0 < ε_step := by positivity
  obtain ⟨δ_f1, hδf1, δ_r1, hδr1, hpow1⟩ := hpow_unif ((P₀ - 1) / 2) x₀.1
    (fun t ht => ⟨(min_le_left _ _).trans (ht₁_min ht), (hsup_all s₀ x₀ hx₀ t).1⟩) (min 1 ε_step) (lt_min zero_lt_one hεs_pos)
  obtain ⟨δ_f2, hδf2, δ_r2, hδr2, hpow2⟩ := hpow_unif ((Q₀ - 1) / 2) x₀.2
    (fun t ht => ⟨(min_le_right _ _).trans (ht₂_min ht), (hsup_all s₀ x₀ hx₀ t).2⟩) (min 1 ε_step) (lt_min zero_lt_one hεs_pos)
  have hG_unif : ∀ᶠ s in 𝓝 s₀, ∀ w : ℝ, h ≤ |w| → |w| ≤ H →
      |(pathCylinder e s.1).G w - (pathCylinder e s₀.1).G w| ≤ ε_step := by
    have hA_ev : ∀ᶠ s in 𝓝 s₀, |(pathCylinder e s.1).A - A₀| < ε_step / (2 * H * Ang_max + 1) :=
      Metric.tendsto_nhds.mp hA_cont.continuousAt.tendsto _ (by positivity)
    have hB_ev : ∀ᶠ s in 𝓝 s₀, |(pathCylinder e s.1).B - B₀| < ε_step / (2 * H * Ang_max + 1) :=
      Metric.tendsto_nhds.mp hB_cont.continuousAt.tendsto _ (by positivity)
    filter_upwards [hA_ev, hB_ev] with s hAs hBs w hwh hwH
    change |Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) *
        MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) -
      Real.exp (-B₀ * max w 0 - A₀ * max (-w) 0) *
        MovingPlanes.angularMass l e₀ (Real.exp (-|w|))| ≤ ε_step
    have hang_nn : 0 ≤ MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← sub_mul, abs_mul, abs_of_nonneg hang_nn]
    have hexp_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := fun a b ha hb => by
      have h1 : ∀ u v : ℝ, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := fun u v huv hv0 => by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
          (s := Iic (0 : ℝ)) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
          (fun z hz => by rw [Real.norm_of_nonneg (Real.exp_pos z).le]; exact Real.exp_le_one_iff.mpr hz)
          (convex_Iic 0) (huv.trans hv0) hv0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
          abs_of_nonneg (sub_nonneg.mpr huv)] at hmv
        exact hmv
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (Real.exp a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
          abs_of_nonneg (sub_nonneg.mpr hab)]
        exact h1 a b hab hb
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
        exact h1 b a hba ha
    have ha_le0 : -(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0 ≤ 0 := by
      have hApos := pathA_pos e s.2; have hBpos := pathB_pos e s.2
      change -(pathB e s.1) * max w 0 - pathA e s.1 * max (-w) 0 ≤ 0
      nlinarith [le_max_right w 0, le_max_right (-w) 0]
    have hb_le0 : -B₀ * max w 0 - A₀ * max (-w) 0 ≤ 0 := by
      have hApos := pathA_pos e s₀.2; have hBpos := pathB_pos e s₀.2
      change -(pathB e s₀.1) * max w 0 - pathA e s₀.1 * max (-w) 0 ≤ 0
      nlinarith [le_max_right w 0, le_max_right (-w) 0]
    have hdiff_exp : |Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) -
        Real.exp (-B₀ * max w 0 - A₀ * max (-w) 0)| ≤
        (|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H := by
      refine (hexp_lip _ _ ha_le0 hb_le0).trans ?_
      have hrew : (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) -
          (-B₀ * max w 0 - A₀ * max (-w) 0) =
          -((pathCylinder e s.1).B - B₀) * max w 0 - ((pathCylinder e s.1).A - A₀) * max (-w) 0 := by ring
      rw [hrew]
      have hmw1 : max w 0 ≤ H := max_le ((le_abs_self w).trans hwH) hH0.le
      have hmw2 : max (-w) 0 ≤ H := max_le ((neg_le_abs w).trans hwH) hH0.le
      calc |-((pathCylinder e s.1).B - B₀) * max w 0 - ((pathCylinder e s.1).A - A₀) * max (-w) 0|
          ≤ |-((pathCylinder e s.1).B - B₀) * max w 0| + |((pathCylinder e s.1).A - A₀) * max (-w) 0| := abs_sub _ _
        _ = |(pathCylinder e s.1).B - B₀| * max w 0 + |(pathCylinder e s.1).A - A₀| * max (-w) 0 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (le_max_right w 0), abs_mul, abs_of_nonneg (le_max_right (-w) 0)]
        _ ≤ |(pathCylinder e s.1).B - B₀| * H + |(pathCylinder e s.1).A - A₀| * H := by gcongr
        _ = (|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H := by ring
    calc _ ≤ ((|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H) * Ang_max :=
          mul_le_mul hdiff_exp (hang_le w hwh) hang_nn
            (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hH0.le)
      _ ≤ ((ε_step / (2 * H * Ang_max + 1) + ε_step / (2 * H * Ang_max + 1)) * H) * Ang_max := by
          have hsum : |(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀| ≤
              ε_step / (2 * H * Ang_max + 1) + ε_step / (2 * H * Ang_max + 1) := by linarith [hAs, hBs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hH0.le) hAng_pos.le
      _ = ε_step * ((2 * H * Ang_max) / (2 * H * Ang_max + 1)) := by ring
      _ ≤ ε_step * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hεs_pos.le
      _ = ε_step := mul_one _
  have hP_ev : ∀ᶠ s in 𝓝 s₀, |((pathExponents e s).P - 1) / 2 - (P₀ - 1) / 2| < δ_r1 := by
    have hc : ContinuousAt (fun s : Segment => ((pathExponents e s).P - 1) / 2) s₀ := by
      have h0 : ContinuousAt (fun s : Segment => ((pathCylinder e s.1).P - 1) / 2) s₀ :=
        ((hP_cont.continuousAt (x := s₀)).sub continuousAt_const).div_const 2
      exact h0.congr (Eventually.of_forall fun s => by change _ = ((pathExponents e s).P - 1) / 2; rw [pathExponents_P]; rfl)
    exact Metric.tendsto_nhds.mp hc.tendsto δ_r1 hδr1
  have hQ_ev : ∀ᶠ s in 𝓝 s₀, |((pathExponents e s).Q - 1) / 2 - (Q₀ - 1) / 2| < δ_r2 := by
    have hc : ContinuousAt (fun s : Segment => ((pathExponents e s).Q - 1) / 2) s₀ := by
      have h0 : ContinuousAt (fun s : Segment => ((pathCylinder e s.1).Q - 1) / 2) s₀ :=
        ((hQ_cont.continuousAt (x := s₀)).sub continuousAt_const).div_const 2
      exact h0.congr (Eventually.of_forall fun s => by change _ = ((pathExponents e s).Q - 1) / 2; rw [pathExponents_Q]; rfl)
    exact Metric.tendsto_nhds.mp hc.tendsto δ_r2 hδr2
  have hf1_ev : ∀ᶠ x : TailsAndChart.Fields in 𝓝 x₀, dist x.1 x₀.1 < δ_f1 :=
    Metric.tendsto_nhds.mp continuous_fst.continuousAt.tendsto δ_f1 hδf1
  have hf2_ev : ∀ᶠ x : TailsAndChart.Fields in 𝓝 x₀, dist x.2 x₀.2 < δ_f2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt.tendsto δ_f2 hδf2
  have hnbhd : ∀ᶠ p : Segment × TailsAndChart.Fields in 𝓝 (s₀, x₀),
      |((pathExponents e p.1).P - 1) / 2 - (P₀ - 1) / 2| < δ_r1 ∧
      |((pathExponents e p.1).Q - 1) / 2 - (Q₀ - 1) / 2| < δ_r2 ∧
      (∀ w : ℝ, h ≤ |w| → |w| ≤ H → |(pathCylinder e p.1.1).G w - (pathCylinder e s₀.1).G w| ≤ ε_step) ∧
      dist p.2.1 x₀.1 < δ_f1 ∧ dist p.2.2 x₀.2 < δ_f2 := by
    have h1 := (continuous_fst.continuousAt (x := (s₀, x₀))).eventually (hP_ev.and (hQ_ev.and hG_unif))
    have h2 := (continuous_snd.continuousAt (x := (s₀, x₀))).eventually (hf1_ev.and hf2_ev)
    exact (h1.and h2).mono fun p ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with p ⟨hPr, hQr, hGs, hf1, hf2⟩ hp_mem
  have hps : p.2 ∈ sol p.1 := hp_mem
  intro q hq
  have hq1_mem : q.1 ∈ Icc (-R) R := abs_le.mp (hq.1.trans (by linarith [hh0, hhH]))
  have hq2_mem : q.2 ∈ Icc (-R) R := abs_le.mp (by
    calc |q.2| = |q.1 - (q.1 - q.2)| := by ring_nf
      _ ≤ |q.1| + |q.1 - q.2| := abs_sub _ _
      _ ≤ M + H := add_le_add hq.1 hq.2.2)
  have hd1 : |p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2) - x₀.1 q.1 ^ ((P₀ - 1) / 2)| ≤ min 1 ε_step :=
    hpow1 p.2.1 _ hf1 hPr q.1 hq1_mem
  have hd2 : |p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) - x₀.2 q.2 ^ ((Q₀ - 1) / 2)| ≤ min 1 ε_step :=
    hpow2 p.2.2 _ hf2 hQr q.2 hq2_mem
  have hdG : |(pathCylinder e p.1.1).G (q.1 - q.2) - (pathCylinder e s₀.1).G (q.1 - q.2)| ≤ ε_step :=
    hGs (q.1 - q.2) hq.2.1 hq.2.2
  have hpow_le_B : ∀ (a r : ℝ), m₀ ≤ a → a ≤ M_sup → |r| ≤ max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| →
      a ^ r ≤ B_pow - 1 := fun a r ha1 ha2 hr => by
    have ha_pos : 0 < a := hm₀_pos.trans_le ha1
    let base := max (M_sup + 1) (m₀ / 2)⁻¹
    have hbase1 : 1 ≤ base := (by linarith : (1 : ℝ) ≤ M_sup + 1).trans (le_max_left _ _)
    have ha_le : a ≤ base := (by linarith : a ≤ M_sup + 1).trans (le_max_left _ _)
    have hainv_le : a⁻¹ ≤ base :=
      (inv_anti₀ (half_pos hm₀_pos) (by linarith : m₀ / 2 ≤ a)).trans (le_max_right _ _)
    have hbd : a ^ r ≤ base ^ |r| := by
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0]; exact Real.rpow_le_rpow ha_pos.le ha_le hr0
      · rw [abs_of_nonpos hr0]
        have : a ^ r = (a⁻¹) ^ (-r) := by rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, neg_neg]
        rw [this]
        exact Real.rpow_le_rpow (inv_pos.mpr ha_pos).le hainv_le (neg_nonneg.mpr hr0)
    calc a ^ r ≤ base ^ |r| := hbd
      _ ≤ base ^ (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
      _ = B_pow - 1 := by dsimp only [B_pow, base]; ring
  have hu0_bd : x₀.1 q.1 ^ ((P₀ - 1) / 2) ≤ B_pow - 1 :=
    hpow_le_B _ _ ((min_le_left _ _).trans (ht₁_min hq1_mem)) (hsup_all s₀ x₀ hx₀ q.1).1 (le_max_left _ _)
  have hv0_bd : x₀.2 q.2 ^ ((Q₀ - 1) / 2) ≤ B_pow - 1 :=
    hpow_le_B _ _ ((min_le_right _ _).trans (ht₂_min hq2_mem)) (hsup_all s₀ x₀ hx₀ q.2).2 (le_max_right _ _)
  have hv_bd : p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) ≤ B_pow := by
    linarith [(abs_le.mp (hd2.trans (min_le_left _ _))).2, hv0_bd]
  have hG_bd : (pathCylinder e p.1.1).G (q.1 - q.2) ≤ B_G := by
    change Real.exp _ * MovingPlanes.angularMass l e₀ (Real.exp (-|q.1 - q.2|)) ≤ Ang_max + 1
    have hexp1 : Real.exp (-(pathCylinder e p.1.1).B * max (q.1 - q.2) 0 - (pathCylinder e p.1.1).A * max (-(q.1 - q.2)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hApos := pathA_pos e p.1.2; have hBpos := pathB_pos e p.1.2
      change -(pathB e p.1.1) * max (q.1 - q.2) 0 - pathA e p.1.1 * max (-(q.1 - q.2)) 0 ≤ 0
      nlinarith [le_max_right (q.1 - q.2) 0, le_max_right (-(q.1 - q.2)) 0]
    calc _ ≤ 1 * Ang_max := mul_le_mul hexp1 (hang_le _ hq.2.1)
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ Ang_max + 1 := by linarith
  have hG0_bd : (pathCylinder e s₀.1).G (q.1 - q.2) ≤ B_G := by
    change Real.exp _ * MovingPlanes.angularMass l e₀ (Real.exp (-|q.1 - q.2|)) ≤ Ang_max + 1
    have hexp1 : Real.exp (-(pathCylinder e s₀.1).B * max (q.1 - q.2) 0 - (pathCylinder e s₀.1).A * max (-(q.1 - q.2)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hApos := pathA_pos e s₀.2; have hBpos := pathB_pos e s₀.2
      change -(pathB e s₀.1) * max (q.1 - q.2) 0 - pathA e s₀.1 * max (-(q.1 - q.2)) 0 ≤ 0
      nlinarith [le_max_right (q.1 - q.2) 0, le_max_right (-(q.1 - q.2)) 0]
    calc _ ≤ 1 * Ang_max := mul_le_mul hexp1 (hang_le _ hq.2.1)
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ Ang_max + 1 := by linarith
  set a := p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2)
  set b := (pathCylinder e p.1.1).G (q.1 - q.2)
  set c := p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2)
  set a₀ := x₀.1 q.1 ^ ((P₀ - 1) / 2)
  set b₀ := (pathCylinder e s₀.1).G (q.1 - q.2)
  set c₀ := x₀.2 q.2 ^ ((Q₀ - 1) / 2)
  have ha0_nn : 0 ≤ a₀ := (Real.rpow_pos_of_pos (hx₀.2.1.pos _) _).le
  have hb_nn : 0 ≤ b := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  have hb0_nn : 0 ≤ b₀ := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  have hc_nn : 0 ≤ c := (Real.rpow_pos_of_pos (hps.2.2.1.pos _) _).le
  have htel : a * b * c - a₀ * b₀ * c₀ =
      (a - a₀) * b * c + a₀ * (b - b₀) * c + a₀ * b₀ * (c - c₀) := by ring
  rw [htel]
  have hterm1 : |(a - a₀) * b * c| ≤ ε_step * B_G * B_pow := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb_nn, abs_of_nonneg hc_nn]
    exact mul_le_mul (mul_le_mul (hd1.trans (min_le_right _ _)) hG_bd hb_nn hεs_pos.le) hv_bd hc_nn (by positivity)
  have hterm2 : |a₀ * (b - b₀) * c| ≤ B_pow * ε_step * B_pow := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0_nn, abs_of_nonneg hc_nn]
    exact mul_le_mul (mul_le_mul (by linarith : a₀ ≤ B_pow) hdG (abs_nonneg _) hBp_pos.le) hv_bd hc_nn (by positivity)
  have hterm3 : |a₀ * b₀ * (c - c₀)| ≤ B_pow * B_G * ε_step := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0_nn, abs_of_nonneg hb0_nn]
    exact mul_le_mul (mul_le_mul (by linarith : a₀ ≤ B_pow) hG0_bd hb0_nn hBp_pos.le) (hd2.trans (min_le_right _ _))
      (abs_nonneg _) (by positivity)
  have htot : |(a - a₀) * b * c + a₀ * (b - b₀) * c + a₀ * b₀ * (c - c₀)| ≤
      ε_step * (3 * (B_pow * B_G * B_pow + 1)) := by
    have htri1 := abs_add_le ((a - a₀) * b * c + a₀ * (b - b₀) * c) (a₀ * b₀ * (c - c₀))
    have htri2 := abs_add_le ((a - a₀) * b * c) (a₀ * (b - b₀) * c)
    have hBp1 : 1 ≤ B_pow := by
      dsimp only [B_pow]
      have hbase_nn : 0 ≤ max (M_sup + 1) (m₀ / 2)⁻¹ := (by linarith : (0 : ℝ) ≤ M_sup + 1).trans (le_max_left _ _)
      linarith [Real.rpow_nonneg hbase_nn (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1)]
    have hBG1 : 1 ≤ B_G := by dsimp only [B_G]; linarith
    have ht1 : ε_step * B_G * B_pow ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_G * B_pow ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : 1 * (B_G * B_pow) ≤ B_pow * (B_G * B_pow) :=
          mul_le_mul_of_nonneg_right hBp1 (mul_nonneg hBG_pos.le hBp_pos.le)
        linarith
      calc ε_step * B_G * B_pow = ε_step * (B_G * B_pow) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    have ht2 : B_pow * ε_step * B_pow ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_pow * B_pow ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : 1 * (B_pow * B_pow) ≤ B_G * (B_pow * B_pow) :=
          mul_le_mul_of_nonneg_right hBG1 (mul_nonneg hBp_pos.le hBp_pos.le)
        linarith
      calc B_pow * ε_step * B_pow = ε_step * (B_pow * B_pow) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    have ht3 : B_pow * B_G * ε_step ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_pow * B_G ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : (B_pow * B_G) * 1 ≤ (B_pow * B_G) * B_pow :=
          mul_le_mul_of_nonneg_left hBp1 (mul_nonneg hBp_pos.le hBG_pos.le)
        linarith
      calc B_pow * B_G * ε_step = ε_step * (B_pow * B_G) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    linarith
  exact htot.trans_eq (by dsimp only [ε_step]; field_simp [show (3 : ℝ) * (B_pow * B_G * B_pow + 1) ≠ 0 by positivity])

private lemma path_S_op_tendsto_P {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    {M_sup c_low : ℝ} (hM_sup_ge1 : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t)
    (S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)))
    (L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ)
    (hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2))
    (hrep_fwd : ∀ p, Compactness.RepresentsGen (S_op p) (L_fwd p))
    (hLm_fwd : ∀ p, Measurable (Function.uncurry (L_fwd p)))
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hP1 : 1 < (pathExponents e s₀).P)
    (hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η) :
    Tendsto S_op
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 (S_op (s₀, x₀))) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  have hQ0_pos : 0 < (pathExponents e s₀).Q := (Riesz.steinWeiss (pathExponents e s₀).admissible).Q_pos
  have hPQ0 := (pathExponents e s₀).product
  have hA0_pos : 0 < (pathCylinder e s₀.1).A := pathA_pos e s₀.2
  have hB0_pos : 0 < (pathCylinder e s₀.1).B := pathB_pos e s₀.2
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let θ₀ : ℝ := max (1 - (pathExponents e s₀).Q) 0 / 2
  let κ₀ : ℝ := ((pathExponents e s₀).P - 1) / 2 - (pathExponents e s₀).P * θ₀
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀, θ₀]
    rcases le_total 1 (pathExponents e s₀).Q with h1Q | hQ1
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  let κ_min : ℝ := κ₀ / 2
  let κ_max : ℝ := κ₀ + 1
  let Q_max : ℝ := (pathExponents e s₀).Q + 1
  let A_min : ℝ := (pathCylinder e s₀.1).A / 4
  let B_min : ℝ := (pathCylinder e s₀.1).B / 4
  have hκmin_pos : 0 < κ_min := half_pos hκ₀_pos
  have hAmin_pos : 0 < A_min := div_pos hA0_pos (by norm_num)
  have hBmin_pos : 0 < B_min := div_pos hB0_pos (by norm_num)
  let Φ : ℝ → ℝ := MovingPlanes.sphericalLag l A_min B_min e₀
  have hΦ_nn : ∀ w, 0 ≤ Φ w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hΦ_int : Integrable Φ volume := TailsAndChart.spherical_subcritical he hl hln hAmin_pos hBmin_pos
  have hC₂_ge : 1 ≤ C₂ := (fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)).2.2.1
  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup_ge1
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂_ge
  let C_unif : ℝ := M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)
  have hCunif_pos : 0 < C_unif := by positivity
  let U_fn : Segment × TailsAndChart.Fields → ℝ → ℝ := fun p t => C_unif * p.2.1 t ^ κ_min
  let C_U : ℝ := C_unif * M_sup ^ κ_min
  have hCU_pos : 0 < C_U := by positivity
  have hθ_cont : Continuous (fun s : Segment => max (1 - (pathExponents e s).Q) 0 / 2) :=
    ((continuous_const.sub hQ_cont).max continuous_const).div_const 2
  have hκ_cont : Continuous (fun s : Segment => ((pathExponents e s).P - 1) / 2 -
      (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2)) :=
    ((hP_cont.sub continuous_const).div_const 2).sub (hP_cont.mul hθ_cont)
  have hθ₀_lt : θ₀ < 1 / 2 := by
    have : max (1 - (pathExponents e s₀).Q) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ₀]; linarith
  have hAmin_lt : A_min < (1 - θ₀) * (pathCylinder e s₀.1).A := by
    calc A_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).A := by dsimp only [A_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).A := mul_lt_mul_of_pos_right (by linarith) hA0_pos
  have hBmin_lt : B_min < (1 - θ₀) * (pathCylinder e s₀.1).B := by
    calc B_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).B := by dsimp only [B_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).B := mul_lt_mul_of_pos_right (by linarith) hB0_pos
  have hnbhd_s : ∀ᶠ s in 𝓝 s₀,
      1 < (pathExponents e s).P ∧ (pathExponents e s).Q ≤ Q_max ∧
      κ_min ≤ ((pathExponents e s).P - 1) / 2 - (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2) ∧
      ((pathExponents e s).P - 1) / 2 - (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2) ≤ κ_max ∧
      A_min ≤ (1 - max (1 - (pathExponents e s).Q) 0 / 2) * (pathCylinder e s.1).A ∧
      B_min ≤ (1 - max (1 - (pathExponents e s).Q) 0 / 2) * (pathCylinder e s.1).B := by
    have h1 := hP_cont.continuousAt.eventually (lt_mem_nhds hP1)
    have h2 := hQ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : (pathExponents e s₀).Q < Q_max))
    have h3 := hκ_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hκ₀_pos))
    have h4 := hκ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : κ₀ < κ_max))
    have h5 := ((continuous_const.sub hθ_cont).mul hA_cont).continuousAt.eventually (lt_mem_nhds hAmin_lt)
    have h6 := ((continuous_const.sub hθ_cont).mul hB_cont).continuousAt.eventually (lt_mem_nhds hBmin_lt)
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs1 hs2 hs3 hs4 hs5 hs6
    exact ⟨hs1, hs2.le, hs3.le, hs4.le, hs5.le, hs6.le⟩
  have hdom₀ : ∀ t y, |L_fwd (s₀, x₀) t y| ≤ U_fn (s₀, x₀) t * Φ (t - y) := fun t y => by
    rw [hL_eq (s₀, x₀) hx₀ t y]
    have hcb := fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
    have hcr := hcross_all s₀ x₀ hx₀
    exact unif_majorant_pointwise hP1 hQ0_pos hPQ0 (by dsimp only [Q_max]; linarith) hM_sup_ge1
      hc_low_pos hc_low_le1 hC₂_ge hκmin_pos (half_le_self hκ₀_pos.le)
      (by dsimp only [κ_max, κ₀, θ₀]; linarith) hAmin_lt.le hBmin_lt.le
      hx₀.2.1.pos hx₀.2.2.1.pos (fun t => (hsup_all s₀ x₀ hx₀ t).1) (fun s => (hsup_all s₀ x₀ hx₀ s).2)
      (fun t => (hcr t).2) (fun t y => by
        have hα : (pathExponents e s₀).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.2 t y) t y
  have hU₀_le : ∀ t, U_fn (s₀, x₀) t ≤ C_U := fun t =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx₀.2.1.pos t).le (hsup_all s₀ x₀ hx₀ t).1 hκmin_pos.le) hCunif_pos.le
  have hdom : ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
      (∀ t y, |L_fwd p t y| ≤ U_fn p t * Φ (t - y)) ∧ (∀ t, U_fn p t ≤ C_U) := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hnbhd_s), self_mem_nhdsWithin]
      with p ⟨hPs1, hQs_le, hκs_ge, hκs_le, hAs_ge, hBs_ge⟩ hp_mem
    have hps : p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) := hp_mem
    have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
      rwa [cylOfExponents_pathExponents e p.1]
    have hcb := fiber_comparison_bounds (pathExponents e p.1) hx_cyl (hdec_all p.1 p.2 hx_cyl)
    have hcr := hcross_all p.1 p.2 hps
    refine ⟨fun t y => ?_, fun t => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hps.2.1.pos t).le (hsup_all p.1 p.2 hps t).1 hκmin_pos.le) hCunif_pos.le⟩
    rw [hL_eq p hps t y]
    exact unif_majorant_pointwise hPs1 (Riesz.steinWeiss (pathExponents e p.1).admissible).Q_pos
      (pathExponents e p.1).product hQs_le hM_sup_ge1 hc_low_pos hc_low_le1 hC₂_ge
      hκmin_pos hκs_ge hκs_le hAs_ge hBs_ge
      hps.2.1.pos hps.2.2.1.pos (fun t => (hsup_all p.1 p.2 hps t).1) (fun s => (hsup_all p.1 p.2 hps s).2)
      (fun t => (hcr t).2) (fun t y => by
        have hα : (pathExponents e p.1).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.2 t y) t y
  have hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U_fn (s₀, x₀) t ≤ δ) ∧
      (∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ t, M < |t| → U_fn p t ≤ δ) := fun δ hδ =>
    c0_vanish_of_pow (fun p : Segment × TailsAndChart.Fields => p.2.1)
      (continuous_fst.comp continuous_snd) (fun _ hp => hp.2.1.pos) hx₀ hCunif_pos hκmin_pos hδ
  exact Compactness.opNorm_tendsto_of_majorant_cuts hrep_fwd (hrep_fwd (s₀, x₀)) hLm_fwd (hLm_fwd (s₀, x₀))
    hΦ_nn hΦ_int hCU_pos hdom₀ hU₀_le hdom hvanish hunif_fwd

private lemma path_S_op_tendsto_Q {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    {M_sup c_low : ℝ} (hM_sup_ge1 : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t)
    (S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)))
    (L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ)
    (hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2))
    (hrep_adj : ∀ p, Compactness.RepresentsGen ((S_op p)†) (fun t y => L_fwd p y t))
    (hLm_adj : ∀ p, Measurable (Function.uncurry (fun t y => L_fwd p y t)))
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hQ1 : 1 < (pathExponents e s₀).Q)
    (hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η) :
    Tendsto S_op
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 (S_op (s₀, x₀))) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  have hP0_pos : 0 < (pathExponents e s₀).P := (Riesz.steinWeiss (pathExponents e s₀).admissible).P_pos
  have hPQ0 : 1 < (pathExponents e s₀).Q * (pathExponents e s₀).P := by
    rw [mul_comm]; exact (pathExponents e s₀).product
  have hA0_pos : 0 < (pathCylinder e s₀.1).A := pathA_pos e s₀.2
  have hB0_pos : 0 < (pathCylinder e s₀.1).B := pathB_pos e s₀.2
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let θ₀ : ℝ := max (1 - (pathExponents e s₀).P) 0 / 2
  let κ₀ : ℝ := ((pathExponents e s₀).Q - 1) / 2 - (pathExponents e s₀).Q * θ₀
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀, θ₀]
    rcases le_total 1 (pathExponents e s₀).P with h1P | hP1'
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  let κ_min : ℝ := κ₀ / 2
  let κ_max : ℝ := κ₀ + 1
  let P_max : ℝ := (pathExponents e s₀).P + 1
  let A_min : ℝ := (pathCylinder e s₀.1).A / 4
  let B_min : ℝ := (pathCylinder e s₀.1).B / 4
  have hκmin_pos : 0 < κ_min := half_pos hκ₀_pos
  have hAmin_pos : 0 < A_min := div_pos hA0_pos (by norm_num)
  have hBmin_pos : 0 < B_min := div_pos hB0_pos (by norm_num)
  let Φ : ℝ → ℝ := MovingPlanes.sphericalLag l B_min A_min e₀
  have hΦ_nn : ∀ w, 0 ≤ Φ w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hΦ_int : Integrable Φ volume := TailsAndChart.spherical_subcritical he hl hln hBmin_pos hAmin_pos
  have hC₂_ge : 1 ≤ C₂ := (fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)).2.2.1
  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup_ge1
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂_ge
  let C_unif : ℝ := M_sup ^ ((P_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)
  have hCunif_pos : 0 < C_unif := by positivity
  let U_fn : Segment × TailsAndChart.Fields → ℝ → ℝ := fun p t => C_unif * p.2.2 t ^ κ_min
  let C_U : ℝ := C_unif * M_sup ^ κ_min
  have hCU_pos : 0 < C_U := by positivity
  have hθ_cont : Continuous (fun s : Segment => max (1 - (pathExponents e s).P) 0 / 2) :=
    ((continuous_const.sub hP_cont).max continuous_const).div_const 2
  have hκ_cont : Continuous (fun s : Segment => ((pathExponents e s).Q - 1) / 2 -
      (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2)) :=
    ((hQ_cont.sub continuous_const).div_const 2).sub (hQ_cont.mul hθ_cont)
  have hθ₀_lt : θ₀ < 1 / 2 := by
    have : max (1 - (pathExponents e s₀).P) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ₀]; linarith
  have hAmin_lt : A_min < (1 - θ₀) * (pathCylinder e s₀.1).A := by
    calc A_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).A := by dsimp only [A_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).A := mul_lt_mul_of_pos_right (by linarith) hA0_pos
  have hBmin_lt : B_min < (1 - θ₀) * (pathCylinder e s₀.1).B := by
    calc B_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).B := by dsimp only [B_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).B := mul_lt_mul_of_pos_right (by linarith) hB0_pos
  have hnbhd_s : ∀ᶠ s in 𝓝 s₀,
      1 < (pathExponents e s).Q ∧ (pathExponents e s).P ≤ P_max ∧
      κ_min ≤ ((pathExponents e s).Q - 1) / 2 - (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2) ∧
      ((pathExponents e s).Q - 1) / 2 - (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2) ≤ κ_max ∧
      B_min ≤ (1 - max (1 - (pathExponents e s).P) 0 / 2) * (pathCylinder e s.1).B ∧
      A_min ≤ (1 - max (1 - (pathExponents e s).P) 0 / 2) * (pathCylinder e s.1).A := by
    have h1 := hQ_cont.continuousAt.eventually (lt_mem_nhds hQ1)
    have h2 := hP_cont.continuousAt.eventually (gt_mem_nhds (by linarith : (pathExponents e s₀).P < P_max))
    have h3 := hκ_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hκ₀_pos))
    have h4 := hκ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : κ₀ < κ_max))
    have h5 := ((continuous_const.sub hθ_cont).mul hB_cont).continuousAt.eventually (lt_mem_nhds hBmin_lt)
    have h6 := ((continuous_const.sub hθ_cont).mul hA_cont).continuousAt.eventually (lt_mem_nhds hAmin_lt)
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs1 hs2 hs3 hs4 hs5 hs6
    exact ⟨hs1, hs2.le, hs3.le, hs4.le, hs5.le, hs6.le⟩
  have hrev_lag : ∀ (s : Segment) (t y : ℝ),
      (pathCylinder e s.1).G (y - t) = MovingPlanes.sphericalLag l (pathCylinder e s.1).B (pathCylinder e s.1).A e₀ (t - y) := fun s t y => by
    change MovingPlanes.sphericalLag l (pathCylinder e s.1).A (pathCylinder e s.1).B e₀ (y - t) = _
    have := sphericalLag_rev l (pathCylinder e s.1).A (pathCylinder e s.1).B e₀ (t - y)
    simpa only [TailsAndChart.rev, neg_sub] using this
  have hdom₀ : ∀ t y, |L_fwd (s₀, x₀) y t| ≤ U_fn (s₀, x₀) t * Φ (t - y) := fun t y => by
    rw [hL_eq (s₀, x₀) hx₀ y t, hrev_lag s₀ t y]
    have hcb := fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
    have hcr := hcross_all s₀ x₀ hx₀
    have hcomm : x₀.1 y ^ (((pathExponents e s₀).P - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e s₀.1).B (pathCylinder e s₀.1).A e₀ (t - y) *
        x₀.2 t ^ (((pathExponents e s₀).Q - 1) / 2) =
        x₀.2 t ^ (((pathExponents e s₀).Q - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e s₀.1).B (pathCylinder e s₀.1).A e₀ (t - y) *
        x₀.1 y ^ (((pathExponents e s₀).P - 1) / 2) := by ring
    rw [hcomm]
    exact unif_majorant_pointwise hQ1 hP0_pos hPQ0 (by dsimp only [P_max]; linarith) hM_sup_ge1
      hc_low_pos hc_low_le1 hC₂_ge hκmin_pos (half_le_self hκ₀_pos.le)
      (by dsimp only [κ_max, κ₀, θ₀]; linarith) hBmin_lt.le hAmin_lt.le
      hx₀.2.2.1.pos hx₀.2.1.pos (fun t => (hsup_all s₀ x₀ hx₀ t).2) (fun s => (hsup_all s₀ x₀ hx₀ s).1)
      (fun t => (hcr t).1) (fun t y => by
        have hα : (pathExponents e s₀).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.1 t y) t y
  have hU₀_le : ∀ t, U_fn (s₀, x₀) t ≤ C_U := fun t =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx₀.2.2.1.pos t).le (hsup_all s₀ x₀ hx₀ t).2 hκmin_pos.le) hCunif_pos.le
  have hdom : ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
      (∀ t y, |L_fwd p y t| ≤ U_fn p t * Φ (t - y)) ∧ (∀ t, U_fn p t ≤ C_U) := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hnbhd_s), self_mem_nhdsWithin]
      with p ⟨hQs1, hPs_le, hκs_ge, hκs_le, hBs_ge, hAs_ge⟩ hp_mem
    have hps : p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) := hp_mem
    have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
      rwa [cylOfExponents_pathExponents e p.1]
    have hcb := fiber_comparison_bounds (pathExponents e p.1) hx_cyl (hdec_all p.1 p.2 hx_cyl)
    have hcr := hcross_all p.1 p.2 hps
    refine ⟨fun t y => ?_, fun t => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hps.2.2.1.pos t).le (hsup_all p.1 p.2 hps t).2 hκmin_pos.le) hCunif_pos.le⟩
    rw [hL_eq p hps y t, hrev_lag p.1 t y]
    have hcomm : p.2.1 y ^ (((pathExponents e p.1).P - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e p.1.1).B (pathCylinder e p.1.1).A e₀ (t - y) *
        p.2.2 t ^ (((pathExponents e p.1).Q - 1) / 2) =
        p.2.2 t ^ (((pathExponents e p.1).Q - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e p.1.1).B (pathCylinder e p.1.1).A e₀ (t - y) *
        p.2.1 y ^ (((pathExponents e p.1).P - 1) / 2) := by ring
    rw [hcomm]
    exact unif_majorant_pointwise hQs1 (Riesz.steinWeiss (pathExponents e p.1).admissible).P_pos
      (by rw [mul_comm]; exact (pathExponents e p.1).product) hPs_le hM_sup_ge1 hc_low_pos hc_low_le1 hC₂_ge
      hκmin_pos hκs_ge hκs_le hBs_ge hAs_ge
      hps.2.2.1.pos hps.2.1.pos (fun t => (hsup_all p.1 p.2 hps t).2) (fun s => (hsup_all p.1 p.2 hps s).1)
      (fun t => (hcr t).1) (fun t y => by
        have hα : (pathExponents e p.1).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.1 t y) t y
  have hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U_fn (s₀, x₀) t ≤ δ) ∧
      (∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ t, M < |t| → U_fn p t ≤ δ) := fun δ hδ =>
    c0_vanish_of_pow (fun p : Segment × TailsAndChart.Fields => p.2.2)
      (continuous_snd.comp continuous_snd) (fun _ hp => hp.2.2.1.pos) hx₀ hCunif_pos hκmin_pos hδ
  have hunif_adj : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.2 q.1 - L_fwd (s₀, x₀) q.2 q.1| ≤ η := fun h H M hh0 hhH hM0 η hη => by
    have hH0 : 0 < H := hh0.trans hhH
    filter_upwards [hunif_fwd h H (M + H) hh0 hhH (by positivity) η hη] with p hp q hq
    have hq_swap : (q.2, q.1) ∈ Compactness.sepRegion h H (M + H) := by
      refine ⟨?_, ?_, ?_⟩
      · calc |q.2| = |q.1 - (q.1 - q.2)| := by ring_nf
          _ ≤ |q.1| + |q.1 - q.2| := abs_sub _ _
          _ ≤ M + H := add_le_add hq.1 hq.2.2
      · rw [abs_sub_comm]; exact hq.2.1
      · rw [abs_sub_comm]; exact hq.2.2
    exact hp (q.2, q.1) hq_swap
  have hadj_tend : Tendsto (fun p => (S_op p)†)
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 ((S_op (s₀, x₀))†)) :=
    Compactness.opNorm_tendsto_of_majorant_cuts hrep_adj (hrep_adj (s₀, x₀)) hLm_adj (hLm_adj (s₀, x₀))
      hΦ_nn hΦ_int hCU_pos hdom₀ hU₀_le hdom hvanish hunif_adj
  rw [Metric.tendsto_nhds] at hadj_tend ⊢
  intro ε hε
  filter_upwards [hadj_tend ε hε] with p hp
  rw [dist_eq_norm] at hp ⊢
  rwa [← map_sub, ContinuousLinearMap.adjoint.norm_map] at hp

/-- Specification that a path's `radial` field coincides with `radialOfFiber` on every fiber. -/
def MatchesRadial {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData) : Prop :=
  ∀ (s : Segment) (x : TailsAndChart.Fields)
    (hx : x ∈ TailsAndChart.fiber (pathCylinder e s.1)),
    radial s x = radialOfFiber (pathExponents e s) ho
      (by rwa [cylOfExponents_pathExponents e s])
      (hdec_all s x (by rwa [cylOfExponents_pathExponents e s]))

/-- **Operator-norm continuity on `Secant.familyGraph sol`** (handling BOTH `1 < P` directly and
`1 < Q` via adjoint `S†`), yielding BOTH `Path.continuity` (`pq * third`) AND continuity of `second`
(for `MorseCompactness.morse_one_familyGraph_isCompact`)! -/
theorem path_continuity_and_second {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1)) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields =>
        (pathExponents e p.1).P * (pathExponents e p.1).Q * (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s₀, x₀) ∧
    ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second)
      (Secant.familyGraph sol) (s₀, x₀) := by
  classical
  intro sol
  obtain ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, ⟨c_low, hc_low_pos, hc_low_le1, hcross_all⟩, _⟩ :=
    path_uniform_sup_and_energy e hdec_all
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  let S₀ := logConjOfFiber (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  let S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :=
    fun p =>
      if hp : p.2 ∈ sol p.1 then
        have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
          rwa [cylOfExponents_pathExponents e p.1]
        logConjOfFiber (pathExponents e p.1) ho hx_cyl (hdec_all p.1 p.2 hx_cyl)
      else S₀
  have hx₀' : x₀ ∈ sol s₀ := hx₀
  have hS_op_0 : S_op (s₀, x₀) = S₀ := by
    simp only [S_op, hx₀', ↓reduceDIte]; rfl
  have hS_lip : ∀ p ∈ Secant.familyGraph sol,
      |‖(radial p.1 p.2).T‖ - ‖(radial s₀ x₀).T‖| ≤ ‖S_op p - S₀‖ ∧
      |(radial p.1 p.2).nextNorm - (radial s₀ x₀).nextNorm| ≤ ‖S_op p - S₀‖ := fun p hp => by
    have hps : p.2 ∈ sol p.1 := hp
    rw [hrad_eq p.1 p.2 hps, hrad_eq s₀ x₀ hx₀]
    simp only [S_op, hps, ↓reduceDIte, S₀, logConjOfFiber]
    exact Compactness.abs_radialData_nextNorm_sub_le _ _ _ _ _ _
  let L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ := fun p t y =>
    if _hp : p.2 ∈ sol p.1 then
      p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) *
        p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2)
    else
      x₀.1 t ^ (((pathExponents e s₀).P - 1) / 2) *
        (pathCylinder e s₀.1).G (t - y) *
        x₀.2 y ^ (((pathExponents e s₀).Q - 1) / 2)
  have hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ sol p.1 →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2) := fun p hp t y => by
    simp only [L_fwd, hp, ↓reduceDIte]
  have hrep_fwd : ∀ p, Compactness.RepresentsGen (S_op p) (L_fwd p) := fun p => by
    dsimp only [S_op, L_fwd]
    split_ifs with hp
    · have hG : (pathCylinder e p.1.1).G = (cylOfExponents (pathExponents e p.1)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e p.1).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj (pathExponents e p.1) ho _ _
    · have hG : (pathCylinder e s₀.1).G = (cylOfExponents (pathExponents e s₀)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e s₀).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  have hrep_adj : ∀ p, Compactness.RepresentsGen ((S_op p)†) (fun t y => L_fwd p y t) := fun p => by
    dsimp only [S_op, L_fwd]
    split_ifs with hp
    · have hG : (pathCylinder e p.1.1).G = (cylOfExponents (pathExponents e p.1)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e p.1).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj_adj (pathExponents e p.1) ho _ _
    · have hG : (pathCylinder e s₀.1).G = (cylOfExponents (pathExponents e s₀)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e s₀).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj_adj (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  have hLm_fwd : ∀ p, Measurable (Function.uncurry (L_fwd p)) := fun p => by
    dsimp only [Function.uncurry, L_fwd]
    split_ifs
    · exact (((p.2.1.continuous.measurable.pow_const _).comp measurable_fst).mul
        ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).mul
        ((p.2.2.continuous.measurable.pow_const _).comp measurable_snd)
    · exact (((x₀.1.continuous.measurable.pow_const _).comp measurable_fst).mul
        ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).mul
        ((x₀.2.continuous.measurable.pow_const _).comp measurable_snd)
  have hLm_adj : ∀ p, Measurable (Function.uncurry (fun t y => L_fwd p y t)) := fun p =>
    (hLm_fwd p).comp measurable_swap
  have hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s₀, x₀), ∀ q ∈ Compactness.sepRegion h H M,
        |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η := fun h H M hh0 hhH hM0 η hη => by
    filter_upwards [path_L_fwd_unif_sepRegion e hM_sup_ge1 hsup_all s₀ x₀ hx₀ h H M hh0 hhH hM0 η hη,
      self_mem_nhdsWithin] with p hp hp_mem q hq
    have hps : p.2 ∈ sol p.1 := hp_mem
    simp only [L_fwd, hps, hx₀', ↓reduceDIte]
    exact hp q hq
  have hS_cont : Tendsto S_op (𝓝[Secant.familyGraph sol] (s₀, x₀)) (𝓝 S₀) := by
    rw [← hS_op_0]
    by_cases hP1 : 1 < (pathExponents e s₀).P
    · exact path_S_op_tendsto_P e hdec_all hM_sup_ge1 hc_low_pos hc_low_le1 hsup_all hcross_all
        S_op L_fwd hL_eq hrep_fwd hLm_fwd s₀ x₀ hx₀ hP1 hunif_fwd
    · push Not at hP1
      have hQ1 : 1 < (pathExponents e s₀).Q := by
        have hP0_pos : 0 < (pathExponents e s₀).P := (Riesz.steinWeiss (pathExponents e s₀).admissible).P_pos
        have hPQ0 := (pathExponents e s₀).product
        by_contra hQle; push Not at hQle
        have : (pathExponents e s₀).P * (pathExponents e s₀).Q ≤ 1 := by nlinarith
        linarith
      exact path_S_op_tendsto_Q e hdec_all hM_sup_ge1 hc_low_pos hc_low_le1 hsup_all hcross_all
        S_op L_fwd hL_eq hrep_adj hLm_adj s₀ x₀ hx₀ hQ1 hunif_fwd
  have hT_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => ‖(radial p.1 p.2).T‖)
      (Secant.familyGraph sol) (s₀, x₀) := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hS_cont ε hε, self_mem_nhdsWithin] with p hp hpmem
    rw [Real.dist_eq]
    exact (hS_lip p hpmem).1.trans_lt (by simpa only [dist_eq_norm] using hp)
  have hnext_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).nextNorm)
      (Secant.familyGraph sol) (s₀, x₀) := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hS_cont ε hε, self_mem_nhdsWithin] with p hp hpmem
    rw [Real.dist_eq]
    exact (hS_lip p hpmem).2.trans_lt (by simpa only [dist_eq_norm] using hp)
  have hsecond_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second)
      (Secant.familyGraph sol) (s₀, x₀) := by
    have heq : (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second) =
        fun p => ‖(radial p.1 p.2).T‖ ^ 2 := by funext p; rfl
    rw [heq]; exact hT_cont.pow 2
  have hthird_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s₀, x₀) := by
    have heq : (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).third) =
        fun p => (radial p.1 p.2).nextNorm ^ 2 := by funext p; rfl
    rw [heq]; exact hnext_cont.pow 2
  have hpq_cont : Continuous (fun s : Segment => (pathExponents e s).P * (pathExponents e s).Q) :=
    ((pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm).mul
      ((pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm)
  exact ⟨(hpq_cont.comp continuous_fst).continuousWithinAt.mul hthird_cont, hsecond_cont⟩

private lemma represents_lpMeasureCast {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (C : Riesz.L2 ν₁ →L[ℝ] Riesz.L2 μ₁) (K : ℝ → ℝ → ℝ)
    (hC : Riesz.Represents C K) :
    Riesz.Represents
      ((Compactness.isoCLM (Compactness.lpMeasureCast hμ)).comp
        (C.comp (Compactness.isoCLM (Compactness.lpMeasureCast hν).symm))) K := by
  subst hμ; subst hν
  have hEq : (Compactness.isoCLM (Compactness.lpMeasureCast (rfl : μ₁ = μ₁))).comp
      (C.comp (Compactness.isoCLM (Compactness.lpMeasureCast (rfl : ν₁ = ν₁)).symm)) = C := by
    ext g; rfl
  rwa [hEq]

private lemma lpMeasureCast_ae {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ = μ₂) (f : Riesz.L2 μ₁) :
    ((Compactness.lpMeasureCast hμ f : ℝ → ℝ) =ᵐ[μ₂] (f : ℝ → ℝ)) := by
  subst hμ; exact EventuallyEq.rfl

private lemma tailsMedian_eq_medianIntegral (f : ℝ → ℝ) :
    TailsAndChart.median f = MorseCompactness.medianIntegral f 0 := by
  simp [TailsAndChart.median, MorseCompactness.medianIntegral]

private lemma radialLaw_log_second_bound {n : ℕ} (E : Exponents n)
    (x : TailsAndChart.Fields) (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    let S := ∫ t, x.1 t ^ (E.P + 1)
    let μ₀ := volume.withDensity fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))
    let ν₀ := volume.withDensity fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))
    ∃ (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀) (C : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀),
      Hardy.Law μ₀ ν₀ (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ∧
      Riesz.Represents C (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ∧
      ∀ g : Riesz.L2 μ₀, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ D.second * ‖g‖ ^ 2 := by
  intro S μ₀ ν₀
  obtain ⟨_, _, _, _, hint1, hint2, hS_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    dsimp only [μ₀]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul S⁻¹)
        (ae_of_all _ fun t => mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx1_pos t) _).le),
      integral_const_mul, inv_mul_cancel₀ hS_pos.ne', ENNReal.ofReal_one]
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    dsimp only [ν₀]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint2.const_mul S⁻¹)
        (ae_of_all _ fun t => mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx2_pos t) _).le),
      integral_const_mul, ← hE_eq, inv_mul_cancel₀ hS_pos.ne', ENNReal.ofReal_one]
  have hμ_eq : D.μ = Measure.map Real.exp μ₀ := by
    rw [hD.left, hM_eq]
    unfold TailsAndChart.firstMarginal
    congr 2; ext1 t; simp only [cylOfExponents, TailsAndChart.power, TailsAndChart.fields, S, div_eq_inv_mul]
  have hν_eq : D.ν = Measure.map Real.exp ν₀ := by
    rw [hD.right, hM_eq]
    unfold TailsAndChart.firstMarginal
    congr 2; ext1 y; simp only [cylOfExponents, TailsAndChart.power, TailsAndChart.fields, S, div_eq_inv_mul]
  let eμ : Riesz.L2 D.μ ≃ₗᵢ[ℝ] Riesz.L2 μ₀ :=
    (Compactness.lpMeasureCast hμ_eq).trans (expPullEquiv μ₀)
  let eν : Riesz.L2 D.ν ≃ₗᵢ[ℝ] Riesz.L2 ν₀ :=
    (Compactness.lpMeasureCast hν_eq).trans (expPullEquiv ν₀)
  let C_log : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀ :=
    (Compactness.isoCLM eμ).comp (D.C.comp (Compactness.isoCLM eν.symm))
  have hlaw_log : Hardy.Law μ₀ ν₀ (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := by
    have heq1 : ∀ t, x.1 t = ∫ y, (cylOfExponents E).G (t - y) * x.2 y ^ E.Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv, TailsAndChart.fields] at h
      change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    have heq2 : ∀ y, x.2 y = ∫ t, (cylOfExponents E).G (t - y) * x.1 t ^ E.P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (cylOfExponents E).G z * x.1 (y + z) ^ E.P at h
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (y + z) ^ E.P) y]
      simp_rw [add_sub_cancel]
    have hw₁_m : Measurable (fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))) :=
      (measurable_const.mul (x.1.continuous.measurable.pow_const _)).ennreal_ofReal
    have hw₂_m : Measurable (fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))) :=
      (measurable_const.mul (x.2.continuous.measurable.pow_const _)).ennreal_ofReal
    have hrow : ∀ t : ℝ, Hardy.Marginal ν₀ (fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := fun t => by
      have hrow_int : Integrable (fun y => (cylOfExponents E).G (t - y) * x.2 y ^ E.Q) volume :=
        Integrable.of_integral_ne_zero ((heq1 t).symm.trans_ne (hx1_pos t).ne')
      have hrew : (fun y => (ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))).toReal •
          (S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y))) =
          fun y => (x.1 t)⁻¹ * ((cylOfExponents E).G (t - y) * x.2 y ^ E.Q) := by
        ext y
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx2_pos y) _).le),
          Real.rpow_add_one (hx2_pos y).ne']
        field_simp [hS_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']; ring
      have hint_ν₀ : Integrable (fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ν₀ :=
        (integrable_withDensity_iff_integrable_smul₀' hw₂_m.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (by rw [hrew]; exact hrow_int.const_mul _)
      refine ⟨hint_ν₀, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hw₂_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        hrew, integral_const_mul, ← heq1 t, inv_mul_cancel₀ (hx1_pos t).ne']
    have hcol : ∀ y : ℝ, Hardy.Marginal μ₀ (fun t => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := fun y => by
      have hcol_int : Integrable (fun t => (cylOfExponents E).G (t - y) * x.1 t ^ E.P) volume :=
        Integrable.of_integral_ne_zero ((heq2 y).symm.trans_ne (hx2_pos y).ne')
      have hrew : (fun t => (ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))).toReal •
          (S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y))) =
          fun t => (x.2 y)⁻¹ * ((cylOfExponents E).G (t - y) * x.1 t ^ E.P) := by
        ext t
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx1_pos t) _).le),
          Real.rpow_add_one (hx1_pos t).ne']
        field_simp [hS_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']; ring
      have hint_μ₀ : Integrable (fun t => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) μ₀ :=
        (integrable_withDensity_iff_integrable_smul₀' hw₁_m.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (by rw [hrew]; exact hcol_int.const_mul _)
      refine ⟨hint_μ₀, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hw₁_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        hrew, integral_const_mul, ← heq2 y, inv_mul_cancel₀ (hx2_pos y).ne']
    have hjoint : Integrable (Function.uncurry fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) (μ₀.prod ν₀) := by
      have hmK : Measurable (Function.uncurry fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) :=
        (measurable_const.mul ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).div
          ((x.1.continuous.measurable.comp measurable_fst).mul (x.2.continuous.measurable.comp measurable_snd))
      rw [integrable_prod_iff hmK.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun t => (hrow t).1, (integrable_const (1 : ℝ)).congr (ae_of_all _ fun t => ?_)⟩
      dsimp only [Function.uncurry]
      have hnn : ∀ y, ‖S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)‖ =
          S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) := fun y =>
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hS_pos.le (MovingPlanes.sphericalLag_nonneg _ _ _ _ _))
          (mul_pos (hx1_pos t) (hx2_pos y)).le)
      simp_rw [hnn]
      exact (hrow t).2.symm
    exact ⟨hjoint, ae_of_all _ hrow, ae_of_all _ hcol⟩
  have hrep_log : Riesz.Represents C_log (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := by
    have hC_cast := represents_lpMeasureCast hμ_eq hν_eq D.C D.K D.reprC
    have hpull := representsGen_expPull_conj D.measurable hC_cast
    have hClog_eq : C_log = (Compactness.isoCLM (expPullEquiv μ₀)).comp
        (((Compactness.isoCLM (Compactness.lpMeasureCast hμ_eq)).comp
          (D.C.comp (Compactness.isoCLM (Compactness.lpMeasureCast hν_eq).symm))).comp
          (Compactness.isoCLM (expPullEquiv ν₀).symm)) := by
      ext g; rfl
    rw [hClog_eq]
    intro g
    filter_upwards [hpull g] with t ⟨hint, heq⟩
    have hν₀_ne : ∀ᵐ y ∂ν₀, y ≠ t := withDensity_absolutelyContinuous _ _ (volume.ae_ne t)
    have hker_ae : (fun y => D.K (Real.exp t) (Real.exp y) * g y) =ᵐ[ν₀]
        fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) * g y := by
      filter_upwards [hν₀_ne] with y hyt
      congr 1
      rw [hD.kernel t y (ne_comm.mp hyt), hM_eq]
      dsimp only [TailsAndChart.fields, S]
    exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩
  refine ⟨hμ₀_prob, hν₀_prob, C_log, hlaw_log, hrep_log, fun g hg_cen => ?_⟩
  have hadj : (C_log†) g = eν ((D.C†) (eμ.symm g)) := by
    dsimp only [C_log]
    rw [Compactness.adjoint_iso_conj eμ eν D.C]
    rfl
  rw [hadj, eν.norm_map]
  have hcen_rad : Riesz.Centered (eμ.symm g) := by
    unfold Riesz.Centered
    have hcomp_ae : (fun t : ℝ => (eμ.symm g : ℝ → ℝ) (Real.exp t)) =ᵐ[μ₀] g := by
      have h1 := expPullEquiv_ae μ₀ ((Compactness.lpMeasureCast hμ_eq) (eμ.symm g))
      have h2 : (Compactness.lpMeasureCast hμ_eq) (eμ.symm g) = (expPullEquiv μ₀).symm g := by
        change (Compactness.lpMeasureCast hμ_eq) ((Compactness.lpMeasureCast hμ_eq).symm ((expPullEquiv μ₀).symm g)) = _
        exact LinearIsometryEquiv.apply_symm_apply _ _
      rw [h2, LinearIsometryEquiv.apply_symm_apply] at h1
      have hcast_eq : ((Compactness.lpMeasureCast hμ_eq) (eμ.symm g) : ℝ → ℝ) =ᵐ[Measure.map Real.exp μ₀]
          (eμ.symm g : ℝ → ℝ) := lpMeasureCast_ae hμ_eq (eμ.symm g)
      rw [h2] at hcast_eq
      have hmp : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
      filter_upwards [h1, hmp.quasiMeasurePreserving.ae hcast_eq] with t ht1 ht2
      exact ht2.symm.trans ht1.symm
    have hint_rad : (∫ r, (eμ.symm g : ℝ → ℝ) r ∂D.μ) = ∫ t, g t ∂μ₀ := by
      have hmeas_g : AEStronglyMeasurable (eμ.symm g : ℝ → ℝ) (Measure.map Real.exp μ₀) := by
        rw [← hμ_eq]; exact Lp.aestronglyMeasurable _
      have hEq_int : (∫ r, (eμ.symm g : ℝ → ℝ) r ∂D.μ) = ∫ r, (eμ.symm g : ℝ → ℝ) r ∂Measure.map Real.exp μ₀ :=
        congrArg (fun ν => ∫ r, (eμ.symm g : ℝ → ℝ) r ∂ν) hμ_eq
      rw [hEq_int, integral_map Real.measurable_exp.aemeasurable hmeas_g, integral_congr_ae hcomp_ae]
    rw [hint_rad]
    exact hg_cen
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := D.probμ; have := D.probν; have := D.atomμ; have := D.atomν
  have htr := Riesz.transfer_norm D.law D.reprC hcen_rad
  have hDnorm : ‖Riesz.Dop D.μ (eμ.symm g)‖ = ‖eμ.symm g‖ := by
    have hn := (Riesz.lift_centered (Riesz.Dop D.μ (eμ.symm g))).2
    rw [Riesz.Dop_inverse hcen_rad] at hn
    exact hn.symm
  have hle : ‖(D.C†) (eμ.symm g)‖ ≤ ‖D.T‖ * ‖g‖ := by
    rw [← htr]
    calc ‖(D.T†) (Riesz.Dop D.μ (eμ.symm g))‖
        ≤ ‖D.T†‖ * ‖Riesz.Dop D.μ (eμ.symm g)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖D.T‖ * ‖g‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hDnorm, eμ.symm.norm_map]
  unfold Global.RadialData.second
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma path_radial_log_second_bound {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (s : Segment) (x : TailsAndChart.Fields) (hx : x ∈ TailsAndChart.fiber (pathCylinder e s.1))
    (hdec : StrictAntiOn (SecantSpectrum.unroll ((pathExponents e s).a - (pathExponents e s).β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll ((pathExponents e s).b - (pathExponents e s).γ) x.2) (Ioi 0))
    (D : Global.RadialData)
    (hD : D = radialOfFiber (pathExponents e s) ho (by rwa [cylOfExponents_pathExponents e s]) hdec) :
    let S := ∫ t, x.1 t ^ ((pathExponents e s).P + 1)
    let μ₀ := volume.withDensity fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ ((pathExponents e s).P + 1))
    let ν₀ := volume.withDensity fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ ((pathExponents e s).Q + 1))
    ∃ (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀) (C : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀),
      Hardy.Law μ₀ ν₀ (fun t y => S * (pathCylinder e s.1).G (t - y) / (x.1 t * x.2 y)) ∧
      Riesz.Represents C (fun t y => S * (pathCylinder e s.1).G (t - y) / (x.1 t * x.2 y)) ∧
      ∀ g : Riesz.L2 μ₀, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ D.second * ‖g‖ ^ 2 := by
  intro S μ₀ ν₀
  subst hD
  have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
    rwa [cylOfExponents_pathExponents e s]
  simpa only [cylOfExponents_pathExponents e s] using
    radialLaw_log_second_bound (pathExponents e s) x hx_cyl
      (radialOfFiber (pathExponents e s) ho hx_cyl hdec)
      (radialLaw_of_fiber (pathExponents e s) ho hx_cyl hdec) rfl

private lemma fiber_pathCylinder_iff {n : ℕ} (e : Exponents n) {M_sup : ℝ}
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (s : Segment) (x : C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) :
    x ∈ TailsAndChart.fiber (pathCylinder e s.1) ↔
      (∀ t, 0 < x.1 t ∧ 0 < x.2 t) ∧
      (∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup) ∧
      (∀ t, Integrable (fun y => (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) volume ∧
        x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) ∧
      (∀ y, Integrable (fun t => (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) volume ∧
        x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) ∧
      Integrable (fun t => x.1 t ^ ((pathExponents e s).P + 1)) volume ∧
      Integrable (fun y => x.2 y ^ ((pathExponents e s).Q + 1)) volume ∧
      (∫ t, x.1 t ^ ((pathExponents e s).P + 1)) = (∫ y, x.2 y ^ ((pathExponents e s).Q + 1)) ∧
      MorseCompactness.medianIntegral (fun t => x.1 t ^ ((pathExponents e s).P + 1)) 0 = 0 := by
  constructor
  · intro hx
    have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    obtain ⟨_, _, _, _, hint1, hint2, _, hE_eq⟩ := fiber_regular_and_energy (pathExponents e s) hx_cyl
    have hconv1 : ∀ t, Integrable (fun y => (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) volume ∧
        x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1 at h
      rw [← pathExponents_Q e s] at h
      have heqt : x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := by
        rw [h, ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
        simp_rw [sub_sub_cancel]
      exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx.2.1.pos t).ne'), heqt⟩
    have hconv2 : ∀ y, Integrable (fun t => (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) volume ∧
        x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1 at h
      rw [← pathExponents_P e s] at h
      have heqy : x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := by
        rw [h, ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
        simp_rw [add_sub_cancel]
      exact ⟨Integrable.of_integral_ne_zero (heqy.symm.trans_ne (hx.2.2.1.pos y).ne'), heqy⟩
    have hmed : MorseCompactness.medianIntegral (fun t => x.1 t ^ ((pathExponents e s).P + 1)) 0 = 0 := by
      have hm := hx.1.2
      have hm' : TailsAndChart.median (fun t => x.1 t ^ ((pathExponents e s).P + 1)) = 0 := by
        change TailsAndChart.median (fun t => x.1 t ^ (pathP e s.1 + 1)) = 0 at hm
        rwa [← pathExponents_P e s] at hm
      rwa [tailsMedian_eq_medianIntegral] at hm'
    exact ⟨fun t => ⟨hx.2.1.pos t, hx.2.2.1.pos t⟩, hsup_all s x hx, hconv1, hconv2,
      hint1, hint2, hE_eq, hmed⟩
  · rintro ⟨hpos, hbdd, hconv1, hconv2, _, _, _, hmed⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext (funext fun t => ?_) (funext fun y => ?_)
      · simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv, TailsAndChart.fields]
        change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1
        rw [← pathExponents_Q e s, (hconv1 t).2,
          ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
        simp_rw [sub_sub_cancel]
      · simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields]
        change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1
        rw [← pathExponents_P e s, (hconv2 y).2,
          ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
        simp_rw [add_sub_cancel]
    · change TailsAndChart.median (fun t => x.1 t ^ (pathP e s.1 + 1)) = 0
      rw [← pathExponents_P e s, tailsMedian_eq_medianIntegral]
      exact hmed
    · exact ⟨fun t => (hpos t).1, x.1.continuous, ⟨M_sup, fun t => (hbdd t).1⟩,
        x.1.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    · exact ⟨fun t => (hpos t).2, x.2.continuous, ⟨M_sup, fun t => (hbdd t).2⟩,
        x.2.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    · exact x.1.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
    · exact x.2.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

private lemma path_second_seq_tendsto {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial)
    (sn : ℕ → Segment) (xn : ℕ → TailsAndChart.Fields)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields)
    (hxn : ∀ k, xn k ∈ TailsAndChart.fiber (pathCylinder e (sn k).1))
    (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hsn : Tendsto sn atTop (𝓝 s₀)) (hxn_tend : Tendsto xn atTop (𝓝 x₀)) :
    Tendsto (fun k => (radial (sn k) (xn k)).second) atTop (𝓝 (radial s₀ x₀).second) := by
  have hcont2 := (path_continuity_and_second e ho hdec_all radial hrad_eq s₀ x₀ hx₀).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ p : Segment × TailsAndChart.Fields in 𝓝 (s₀, x₀),
      p ∈ Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)) →
      dist (radial p.1 p.2).second (radial s₀ x₀).second < ε :=
    eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hcont2.tendsto ε hε)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hsn.eventually hp₁).and (hxn_tend.eventually hp₂))
  exact ⟨N, fun k hk => hp (hN k hk).1 (hN k hk).2 (hxn k)⟩

/-- **Discharge of `Global.Path.compact`** along `pathCylinder e` directly via Track 07
`MorseCompactness.morse_one_familyGraph_isCompact`! -/
theorem path_compact_of_decreasing {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    IsCompact (Secant.familyGraph (fun s =>
      {x ∈ sol s | ((pathExponents e s).P * (pathExponents e s).Q) * (radial s x).second = 1})) := by
  intro sol
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  obtain ⟨hG_pos, hG_cont, hG_mod, ⟨J₂, hJ₂⟩, _⟩ := path_kernel_props e
  obtain ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, _, ⟨c_en, hc_en_pos, hen_all⟩⟩ :=
    path_uniform_sup_and_energy e hdec_all
  refine MorseCompactness.morse_one_familyGraph_isCompact
    (fun s => (pathExponents e s).P) (fun s => (pathExponents e s).Q)
    (fun s => (pathCylinder e s.1).G) sol radial
    hP_cont hQ_cont
    (fun s => (Riesz.steinWeiss (pathExponents e s).admissible).P_pos)
    (fun s => (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos)
    (fun s => (pathExponents e s).product)
    (fun s => measurable_sphericalLag _ _ _ _)
    hG_pos
    (fun s w => MovingPlanes.sphericalLag_nonneg _ _ _ _ w)
    (fun s => TailsAndChart.spherical_subcritical he hl hln (pathA_pos e s.2) (pathB_pos e s.2))
    hG_cont hG_mod J₂ hJ₂ M_sup hM_sup_ge1
    (fiber_pathCylinder_iff e hsup_all)
    c_en hc_en_pos hen_all
    (fun s x hx =>
      path_radial_log_second_bound e ho s x hx
        (hdec_all s x (by rwa [cylOfExponents_pathExponents e s]))
        (radial s x) (hrad_eq s x hx))
    (path_second_seq_tendsto e ho hdec_all radial hrad_eq)

end ContinuityAndCompactness

/-! ### Section 2.5: Full Continuation Path, Conformal Anchor, Representatives, and Tier-2 Main Theorems -/

section AssemblyAndMainTheorems

/-- Translation of a `C₀(ℝ, ℝ)` profile by `h : ℝ`: `(shiftC0 h f) t = f (t + h)`. -/
def shiftC0 (h : ℝ) (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) where
  toFun := fun t => f (t + h)
  continuous_toFun := f.continuous.comp (continuous_id.add continuous_const)
  zero_at_infty' := by
    have ht : Tendsto (fun t : ℝ => t + h) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      exact Filter.tendsto_sup.mpr
        ⟨(tendsto_atBot_add_const_right atBot h tendsto_id).mono_right le_sup_left,
         (tendsto_atTop_add_const_right atTop h tendsto_id).mono_right le_sup_right⟩
    exact f.zero_at_infty'.comp ht

@[simp]
lemma shiftC0_apply (h : ℝ) (f : C₀(ℝ, ℝ)) (t : ℝ) : shiftC0 h f t = f (t + h) := rfl

/-- Shifting a positive finite-energy `C₀ × C₀` solution of the cylindrical equations to its
unique median-zero translate places it in `TailsAndChart.fiber (cylOfExponents E)`. -/
lemma exists_shift_mem_fiber {n : ℕ} (E : Exponents n) {u₀ v₀ : C₀(ℝ, ℝ)}
    (hu_pos : ∀ t, 0 < u₀ t) (hv_pos : ∀ t, 0 < v₀ t)
    (heq1 : ∀ t, u₀ t = ∫ z, (cylOfExponents E).G z * v₀ (t - z) ^ E.Q)
    (heq2 : ∀ y, v₀ y = ∫ z, (cylOfExponents E).G z * u₀ (y + z) ^ E.P)
    (hint1 : Integrable (fun t => u₀ t ^ (E.P + 1)) volume) :
    ∃ h : ℝ, (shiftC0 h u₀, shiftC0 h v₀) ∈ TailsAndChart.fiber (cylOfExponents E) := by
  obtain ⟨h, hh_med, _⟩ := MorseCompactness.existsUnique_shift_median_zero (P := E.P)
    (ae_of_all _ hu_pos) hint1
  refine ⟨h, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun t => ?_) (funext fun y => ?_)
    · simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields, shiftC0_apply]
      have := heq1 (t + h)
      simpa only [cylOfExponents, add_sub_right_comm] using this
    · simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields, shiftC0_apply]
      have := heq2 (y + h)
      simpa only [cylOfExponents, add_right_comm] using this
  · change TailsAndChart.median (fun t => u₀ (t + h) ^ (E.P + 1)) = 0
    rw [tailsMedian_eq_medianIntegral]
    exact hh_med
  · obtain ⟨C₁, hC₁⟩ := u₀.toBCF.isBounded_range.subset_closedBall 0
    refine ⟨fun t => hu_pos (t + h), (shiftC0 h u₀).continuous, ⟨C₁, fun t => ?_⟩,
      (shiftC0 h u₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    have hmem := hC₁ ⟨t + h, rfl⟩
    simpa [TailsAndChart.fields, shiftC0_apply, Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (hu_pos (t + h)).le] using hmem
  · obtain ⟨C₂, hC₂⟩ := v₀.toBCF.isBounded_range.subset_closedBall 0
    refine ⟨fun t => hv_pos (t + h), (shiftC0 h v₀).continuous, ⟨C₂, fun t => ?_⟩,
      (shiftC0 h v₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    have hmem := hC₂ ⟨t + h, rfl⟩
    simpa [TailsAndChart.fields, shiftC0_apply, Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (hv_pos (t + h)).le] using hmem
  · exact (shiftC0 h u₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  · exact (shiftC0 h v₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

/-- Shifting a cylinder profile by `h` corresponds to dilating its physical unrolling by `exp h`. -/
lemma physicalPairOfFields_shift {n : ℕ} (E : Exponents n) (h : ℝ) (u₀ v₀ : C₀(ℝ, ℝ)) :
    (∀ y : Space n, y ≠ 0 →
      (physicalPairOfFields E (shiftC0 h u₀, shiftC0 h v₀)).1 y =
        Real.exp h ^ E.a * (physicalPairOfFields E (u₀, v₀)).1 (Real.exp h • y)) ∧
    (∀ y : Space n, y ≠ 0 →
      (physicalPairOfFields E (shiftC0 h u₀, shiftC0 h v₀)).2 y =
        Real.exp h ^ E.b * (physicalPairOfFields E (u₀, v₀)).2 (Real.exp h • y)) := by
  have hexp_pos : 0 < Real.exp h := Real.exp_pos h
  have haux : ∀ (a β : ℝ) (f : C₀(ℝ, ℝ)) (y : Space n), y ≠ 0 →
      Secant.physical β (SecantSpectrum.unroll (a - β) (shiftC0 h f)) ‖y‖ =
        Real.exp h ^ a * Secant.physical β (SecantSpectrum.unroll (a - β) f) ‖Real.exp h • y‖ := fun a β f y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 : ∀ (g : C₀(ℝ, ℝ)) (r : ℝ), 0 < r →
        Secant.physical β (SecantSpectrum.unroll (a - β) g) r = r ^ (-a) * g (Real.log r) := fun g r hr => by
      simp only [Secant.physical, Secant.factor, SecantSpectrum.unroll]
      rw [← mul_assoc, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, ← Real.exp_add]
      congr 2; ring
    have hnorm : ‖Real.exp h • y‖ = Real.exp h * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hexp_pos.le]
    rw [h1 (shiftC0 h f) ‖y‖ hny, hnorm, h1 f (Real.exp h * ‖y‖) (mul_pos hexp_pos hny),
      shiftC0_apply, Real.log_mul hexp_pos.ne' hny.ne', Real.log_exp, add_comm h (Real.log ‖y‖),
      Real.mul_rpow hexp_pos.le hny.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hexp_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  exact ⟨fun y hy => haux E.a E.β u₀ y hy, fun y hy => haux E.b E.γ v₀ y hy⟩

private lemma physicalPairOfFields_nonneg {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) (y : Space n) :
    0 ≤ (physicalPairOfFields E x).1 y ∧ 0 ≤ (physicalPairOfFields E x).2 y := by
  refine ⟨?_, ?_⟩
  · unfold physicalPairOfFields Secant.physical Secant.factor SecantSpectrum.unroll
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.exp_pos _).le (hx.2.1.pos _).le)
  · unfold physicalPairOfFields Secant.physical Secant.factor SecantSpectrum.unroll
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.exp_pos _).le (hx.2.2.1.pos _).le)

/-- Algebraic and variational identities for `optimizerOfFields E x` at any fiber point
`x ∈ TailsAndChart.fiber (cylOfExponents E)`. -/
theorem optimizerOfFields_props {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    let E_tot := ∫ z : Space n, U z ^ (E.P + 1)
    let f := optimizerOfFields E x
    E_tot = (volume : Measure (Space n)).toSphere.real univ * ∫ t, x.1 t ^ (E.P + 1) ∧
    0 < E_tot ∧
    (∫ z : Space n, V z ^ (E.Q + 1)) = E_tot ∧
    E.unitPair f ∧
    (∀ z, 0 ≤ f.1 z ∧ 0 ≤ f.2 z) ∧
    E.pairing f = E_tot ^ (1 - 1 / E.p - 1 / E.r) ∧
    0 < E.pairing f ∧
    E.potential E.β E.γ f.2 =ᵐ[volume] (fun z => E.pairing f * f.1 z ^ (E.p - 1)) ∧
    E.potential E.γ E.β f.1 =ᵐ[volume] (fun z => E.pairing f * f.2 z ^ (E.r - 1)) := by
  intro U V E_tot f
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hPp : E.P * E.p = E.P + 1 := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']; ring
  have hQr : E.Q * E.r = E.Q + 1 := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']; ring
  have hPpm : E.P * (E.p - 1) = 1 := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']
  have hQrm : E.Q * (E.r - 1) = 1 := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  obtain ⟨hsol, hRegU, hRegV, _, _⟩ := solves_of_fiber E hx
  have hU_eq : ∀ y : Space n, y ≠ 0 → U y = ‖y‖ ^ (-E.a) * x.1 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hV_eq : ∀ y : Space n, y ≠ 0 → V y = ‖y‖ ^ (-E.b) * x.2 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hU_nn : ∀ y, 0 ≤ U y := fun y => (physicalPairOfFields_nonneg E hx y).1
  have hV_nn : ∀ y, 0 ≤ V y := fun y => (physicalPairOfFields_nonneg E hx y).2
  have hx1p : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2p : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  have hEtot_eq : E_tot = (volume : Measure (Space n)).toSphere.real univ * ∫ t, x.1 t ^ (E.P + 1) := by
    have hrad : (fun y : Space n => U y ^ (E.P + 1)) =
        fun y => (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖) ^ (E.P + 1) := rfl
    change (∫ y : Space n, (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖) ^ (E.P + 1)) = _
    rw [integral_radial_log (fun r => (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ (E.P + 1))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hne : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, SecantSpectrum.standardPole_unit hn, mul_one,
        Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_pos t
    have hnorm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, SecantSpectrum.standardPole_unit hn, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hU_t : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) =
        Real.exp (-E.a * t) * x.1 t := by
      have := hU_eq _ hne
      simpa only [U, physicalPairOfFields, hnorm, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos t),
        mul_comm t (-E.a)] using this
    dsimp only
    rw [hU_t, Real.mul_rpow (Real.exp_pos _).le (hx1p t).le, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + -E.a * t * (E.P + 1) = 0 by linear_combination -t * haP1,
      Real.exp_zero, one_mul]
  have hEtot_pos : 0 < E_tot := by
    rw [hEtot_eq]; exact mul_pos (surface_real_univ_pos hn) hM_pos
  have hVtot_eq : (∫ z : Space n, V z ^ (E.Q + 1)) = E_tot := by
    rw [hEtot_eq, hE_eq]
    change (∫ y : Space n, (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) ‖y‖) ^ (E.Q + 1)) = _
    rw [integral_radial_log (fun r => (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ (E.Q + 1))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hne : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, SecantSpectrum.standardPole_unit hn, mul_one,
        Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_pos t
    have hnorm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, SecantSpectrum.standardPole_unit hn, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hV_t : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp t) =
        Real.exp (-E.b * t) * x.2 t := by
      have := hV_eq _ hne
      simpa only [V, physicalPairOfFields, hnorm, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos t),
        mul_comm t (-E.b)] using this
    dsimp only
    rw [hV_t, Real.mul_rpow (Real.exp_pos _).le (hx2p t).le, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + -E.b * t * (E.Q + 1) = 0 by linear_combination -t * hbQ1,
      Real.exp_zero, one_mul]
  have hf_nn : ∀ z, 0 ≤ f.1 z ∧ 0 ≤ f.2 z := fun z =>
    ⟨mul_nonneg (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
     mul_nonneg (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _)⟩
  have hmem_UP : MemLp (fun z => U z ^ E.P) (ENNReal.ofReal E.p) volume := by
    have h1 := hsol.2.1
    refine ⟨(hRegU.meas.pow_const E.P).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h2 : (∫⁻ z : Space n, ‖U z ^ E.P‖ₑ ^ E.p) = ∫⁻ z : Space n, ‖U z‖ₑ ^ (E.P + 1) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hU_nn z) _), Real.enorm_eq_ofReal (hU_nn z),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hU_nn z) _) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (hU_nn z) (by linarith), ← Real.rpow_mul (hU_nn z), hPp]
    rw [h2]
    have hU_lt := h1.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.P + 1)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.P + 1)] at hU_lt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.P + 1))).mp hU_lt |>.ne
  have hmem_VQ : MemLp (fun z => V z ^ E.Q) (ENNReal.ofReal E.r) volume := by
    have h1 := hsol.2.2.1
    refine ⟨(hRegV.meas.pow_const E.Q).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h2 : (∫⁻ z : Space n, ‖V z ^ E.Q‖ₑ ^ E.r) = ∫⁻ z : Space n, ‖V z‖ₑ ^ (E.Q + 1) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hV_nn z) _), Real.enorm_eq_ofReal (hV_nn z),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hV_nn z) _) hr0.le,
        ENNReal.ofReal_rpow_of_nonneg (hV_nn z) (by linarith), ← Real.rpow_mul (hV_nn z), hQr]
    rw [h2]
    have hV_lt := h1.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.Q + 1)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.Q + 1)] at hV_lt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.Q + 1))).mp hV_lt |>.ne
  have hunit : E.unitPair f := by
    refine ⟨hmem_UP.const_mul _, hmem_VQ.const_mul _, ?_, ?_⟩
    · have hrew : (fun z => |f.1 z| ^ E.p) = fun z => E_tot⁻¹ * U z ^ (E.P + 1) := by
        ext z
        rw [abs_of_nonneg (hf_nn z).1]
        change (E_tot ^ (-(1 / E.p)) * U z ^ E.P) ^ E.p = _
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
          ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hU_nn z), hPp,
          show -(1 / E.p) * E.p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
      rw [hrew, integral_const_mul, inv_mul_cancel₀ hEtot_pos.ne']
    · have hrew : (fun z => |f.2 z| ^ E.r) = fun z => E_tot⁻¹ * V z ^ (E.Q + 1) := by
        ext z
        rw [abs_of_nonneg (hf_nn z).2]
        change (E_tot ^ (-(1 / E.r)) * V z ^ E.Q) ^ E.r = _
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _),
          ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hV_nn z), hQr,
          show -(1 / E.r) * E.r = -1 by field_simp [hr0.ne'], Real.rpow_neg_one]
      rw [hrew, integral_const_mul, hVtot_eq, inv_mul_cancel₀ hEtot_pos.ne']
  have hpot_left : E.potential E.β E.γ f.2 =ᵐ[volume] fun z => E_tot ^ (-(1 / E.r)) * U z := by
    have hlin : ∀ z, E.potential E.β E.γ f.2 z = E_tot ^ (-(1 / E.r)) * E.potential E.β E.γ (fun y => V y ^ E.Q) z := fun z => by
      unfold Exponents.potential
      have hpull : (fun y => riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.γ) * f.2 y) =
          fun y => E_tot ^ (-(1 / E.r)) * (riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.γ) * V y ^ E.Q) := by
        ext y; dsimp only [f, optimizerOfFields, E_tot, V]; ring
      rw [hpull, integral_const_mul]; ring
    filter_upwards [hsol.2.2.2.1] with z hz
    rw [hlin z, ← hz]
  have hpot_right : E.potential E.γ E.β f.1 =ᵐ[volume] fun z => E_tot ^ (-(1 / E.p)) * V z := by
    have hlin : ∀ z, E.potential E.γ E.β f.1 z = E_tot ^ (-(1 / E.p)) * E.potential E.γ E.β (fun y => U y ^ E.P) z := fun z => by
      unfold Exponents.potential
      have hpull : (fun y => riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.β) * f.1 y) =
          fun y => E_tot ^ (-(1 / E.p)) * (riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.β) * U y ^ E.P) := by
        ext y; dsimp only [f, optimizerOfFields, E_tot, U]; ring
      rw [hpull, integral_const_mul]; ring
    filter_upwards [hsol.2.2.2.2] with z hz
    rw [hlin z, ← hz]
  have hpair : E.pairing f = E_tot ^ (1 - 1 / E.p - 1 / E.r) := by
    unfold Exponents.pairing
    have hae : (fun z => f.1 z * E.potential E.β E.γ f.2 z) =ᵐ[volume]
        fun z => (E_tot ^ (-(1 / E.p)) * E_tot ^ (-(1 / E.r))) * U z ^ (E.P + 1) := by
      filter_upwards [hpot_left, volume.ae_ne (0 : Space n)] with z hz hne
      rw [hz]
      change E_tot ^ (-(1 / E.p)) * U z ^ E.P * (E_tot ^ (-(1 / E.r)) * U z) = _
      rw [Real.rpow_add_one (hRegU.pos z hne).ne']
      ring
    rw [integral_congr_ae hae, integral_const_mul, ← Real.rpow_add hEtot_pos,
      ← Real.rpow_add_one hEtot_pos.ne']
    congr 1; ring
  have hpair_pos : 0 < E.pairing f := hpair.symm ▸ Real.rpow_pos_of_pos hEtot_pos _
  have hEL1 : E.potential E.β E.γ f.2 =ᵐ[volume] fun z => E.pairing f * f.1 z ^ (E.p - 1) := by
    filter_upwards [hpot_left] with z hz
    rw [hz, hpair]
    change E_tot ^ (-(1 / E.r)) * U z =
      E_tot ^ (1 - 1 / E.p - 1 / E.r) * (E_tot ^ (-(1 / E.p)) * U z ^ E.P) ^ (E.p - 1)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hU_nn z), hPpm, Real.rpow_one,
      ← mul_assoc, ← Real.rpow_add hEtot_pos]
    congr 2
    field_simp [hp0.ne']; ring
  have hEL2 : E.potential E.γ E.β f.1 =ᵐ[volume] fun z => E.pairing f * f.2 z ^ (E.r - 1) := by
    filter_upwards [hpot_right] with z hz
    rw [hz, hpair]
    change E_tot ^ (-(1 / E.p)) * V z =
      E_tot ^ (1 - 1 / E.p - 1 / E.r) * (E_tot ^ (-(1 / E.r)) * V z ^ E.Q) ^ (E.r - 1)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hV_nn z), hQrm, Real.rpow_one,
      ← mul_assoc, ← Real.rpow_add hEtot_pos]
    congr 2
    field_simp [hr0.ne']; ring
  exact ⟨hEtot_eq, hEtot_pos, hVtot_eq, hunit, hf_nn, hpair, hpair_pos, hEL1, hEL2⟩

/-- If an extremizer `f_ext` has its Euler–Lagrange solution in the `E.orbit E.a E.b` orbit of
`physicalPairOfFields E x` (for `x ∈ fiber (cylOfExponents E)`), then `optimizerOfFields E x`
is itself an extremizer and `f_ext` lies in its `(n / E.p, n / E.r)` orbit! -/
theorem optimizerOfFields_extremal_and_orbit_of_solves_orbit {n : ℕ} (E : Exponents n)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    {f_ext : Pair n} (hf_ext : E.extremal f_ext)
    (horb :
      let Cf := E.pairing f_ext
      let Ef := Cf ^ (-(n : ℝ) / (E.α - E.β - E.γ))
      E.orbit E.a E.b (physicalPairOfFields E x)
        (fun y => Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1),
         fun z => Ef ^ (1 / (E.Q + 1)) * f_ext.2 z ^ (E.r - 1))) :
    E.extremal (optimizerOfFields E x) ∧
    E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) (optimizerOfFields E x) f_ext := by
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos E
  have hαβγ : 0 < E.α - E.β - E.γ := by linarith [E.admissible.strict]
  have hhyper : 1 - 1 / E.p - 1 / E.r = -(E.α - E.β - E.γ) / (n : ℝ) := by
    have hh := E.admissible.hyperbola
    have hmul := congrArg (· * (n : ℝ)) hh
    field_simp [hn.ne'] at hmul ⊢
    linarith
  obtain ⟨hCf_eq, hCf_pos⟩ := extremal_pairing_eq_sharpConst E hf_ext
  set Cf := E.pairing f_ext
  set Ef := Cf ^ (-(n : ℝ) / (E.α - E.β - E.γ))
  have hEf_pos : 0 < Ef := Real.rpow_pos_of_pos hCf_pos _
  obtain ⟨_, hEtot_pos, _, hunit, hf_nn, hpair_x, hpair_x_pos, _, _⟩ := optimizerOfFields_props E hx
  set U := (physicalPairOfFields E x).1
  set V := (physicalPairOfFields E x).2
  set E_tot := ∫ z : Space n, U z ^ (E.P + 1)
  obtain ⟨ρ, hρ, x₀, hx₀, h1, h2⟩ := horb
  have hPpm1 : (E.p - 1) * (E.P + 1) = E.p := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']; ring
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hEtot_eq_Ef : E_tot = Ef := by
    have hL : (∫ y : Space n, (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) = Ef := by
      have hae : (fun y : Space n => (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) =ᵐ[volume]
          fun y => Ef * |f_ext.1 y| ^ E.p := by
        filter_upwards [hf_ext.2.1] with y hy
        rw [abs_of_nonneg hy.1, Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy.1 _),
          ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy.1, hPpm1,
          one_div_mul_cancel (show E.P + 1 ≠ 0 by linarith), Real.rpow_one]
      rw [integral_congr_ae hae, integral_const_mul, hf_ext.1.2.2.1, mul_one]
    have hR : (∫ y : Space n, (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) = E_tot := by
      have hU_nn : ∀ y, 0 ≤ U y := fun y => (physicalPairOfFields_nonneg E hx y).1
      have hae : (fun y : Space n => (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) =ᵐ[volume]
          fun y => ρ ^ (n : ℝ) * U (ρ • (y - x₀)) ^ (E.P + 1) := by
        filter_upwards [h1] with y hy
        rw [hy, Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (hU_nn _), ← Real.rpow_mul hρ.le, haP1]
      rw [integral_congr_ae hae, integral_const_mul]
      have hsub : (∫ y : Space n, U (ρ • (y - x₀)) ^ (E.P + 1)) =
          ∫ y : Space n, U (ρ • y) ^ (E.P + 1) :=
        integral_sub_right_eq_self (fun y => U (ρ • y) ^ (E.P + 1)) x₀
      rw [hsub, Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume (fun z => U z ^ (E.P + 1)) ρ]
      have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
      rw [hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
    exact hR.symm.trans hL
  have hpair_eq : E.pairing (optimizerOfFields E x) = Cf := by
    rw [hpair_x, hEtot_eq_Ef, hhyper]
    dsimp only [Ef]
    rw [← Real.rpow_mul hCf_pos.le]
    have hexp : -(n : ℝ) / (E.α - E.β - E.γ) * (-(E.α - E.β - E.γ) / (n : ℝ)) = 1 := by
      field_simp [hαβγ.ne', hn.ne']
    rw [hexp, Real.rpow_one]
  have hext_x : E.extremal (optimizerOfFields E x) := by
    refine ⟨hunit, ae_of_all _ hf_nn, fun g hg => ?_⟩
    rw [hpair_eq]
    exact hf_ext.2.2 g hg
  have haP : E.a * E.P = (n : ℝ) / E.p := by
    unfold Exponents.a Exponents.P; field_simp [(sub_pos.mpr hp1).ne', hp0.ne']; ring
  have hbQ : E.b * E.Q = (n : ℝ) / E.r := by
    unfold Exponents.b Exponents.Q; field_simp [(sub_pos.mpr hr1).ne', hr0.ne']; ring
  have hPpm : (E.p - 1) * E.P = 1 := by unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']
  have hQrm : (E.r - 1) * E.Q = 1 := by unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']
  have hPp_inv : 1 / (E.P + 1) * E.P = 1 / E.p := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne', hp0.ne']; ring
  have hQr_inv : 1 / (E.Q + 1) * E.Q = 1 / E.r := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne', hr0.ne']; ring
  refine ⟨hext_x, ρ, hρ, x₀, hx₀, ?_, ?_⟩
  · filter_upwards [h1, hf_ext.2.1] with y hy hy_nn
    have hU_nn : 0 ≤ U (ρ • (y - x₀)) := (physicalPairOfFields_nonneg E hx _).1
    have hpow := congrArg (fun t => E_tot ^ (-(1 / E.p)) * t ^ E.P) hy
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy_nn.1 _),
      ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy_nn.1, hPpm, Real.rpow_one, hPp_inv,
      ← hEtot_eq_Ef, ← mul_assoc, ← Real.rpow_add hEtot_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le hU_nn, ← Real.rpow_mul hρ.le, haP] at hpow
    change f_ext.1 y = ρ ^ ((n : ℝ) / E.p) * (E_tot ^ (-(1 / E.p)) * U (ρ • (y - x₀)) ^ E.P)
    linarith
  · filter_upwards [h2, hf_ext.2.1] with y hy hy_nn
    have hV_nn : 0 ≤ V (ρ • (y - x₀)) := (physicalPairOfFields_nonneg E hx _).2
    have hpow := congrArg (fun t => E_tot ^ (-(1 / E.r)) * t ^ E.Q) hy
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy_nn.2 _),
      ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy_nn.2, hQrm, Real.rpow_one, hQr_inv,
      ← hEtot_eq_Ef, ← mul_assoc, ← Real.rpow_add hEtot_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le hV_nn, ← Real.rpow_mul hρ.le, hbQ] at hpow
    change f_ext.2 y = ρ ^ ((n : ℝ) / E.r) * (E_tot ^ (-(1 / E.r)) * V (ρ • (y - x₀)) ^ E.Q)
    linarith

/-- **Unconditional existence of a median-normalized cylindrical extremizer (`Path.attained`)**
for EVERY admissible `E : Global.Exponents n` (weighted OR unweighted, superlinear OR sublinear!). -/
theorem exists_extremal_fiber {n : ℕ} (E : Exponents n) :
    ∃ x ∈ TailsAndChart.fiber (cylOfExponents E), E.extremal (optimizerOfFields E x) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hA0 : 0 < E.a - E.β := hid.A_pos
  have hB0 : 0 < E.b - E.γ := hid.B_pos
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨f₀, hf₀_ext, _, _, hf₀_rad2, _⟩ := LiebExistence.exists_extremal E
  have hEL₀ := extremal_to_solves_unconditional E hf₀_ext
  set C₀ := E.pairing f₀
  set E₀ := C₀ ^ (-(n : ℝ) / (E.α - E.β - E.γ))
  have hC₀_pos : 0 < C₀ := (extremal_pairing_eq_sharpConst E hf₀_ext).2
  have hE₀_pos : 0 < E₀ := Real.rpow_pos_of_pos hC₀_pos _
  let u₀_pair : Pair n :=
    (fun y => E₀ ^ (1 / (E.P + 1)) * f₀.1 y ^ (E.p - 1),
     fun z => E₀ ^ (1 / (E.Q + 1)) * f₀.2 z ^ (E.r - 1))
  have hu₀_star : u₀_pair.2 =ᵐ[volume] Rearrangement.realStar u₀_pair.2 := by
    refine ae_eq_realStar_of_radial_antitone (by linarith : 0 < E.Q + 1) hEL₀.1.2.2.1
      (fun z => mul_nonneg (Real.rpow_pos_of_pos hE₀_pos _).le (Real.rpow_nonneg (hf₀_rad2.1 z) _))
      (fun x y hx hxy => ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hf₀_rad2.1 y) (hf₀_rad2.2 x y hx hxy) (sub_pos.mpr hr1).le)
      (Real.rpow_pos_of_pos hE₀_pos _).le
  obtain ⟨hrep_ae1, hrep_ae2, hrep_sol, hrep_eq1, hrep_eq2⟩ :=
    Rearrangement.representative_solves E he hEL₀.1 hu₀_star
  obtain ⟨_, _, hX_str, hY_str⟩ := Rearrangement.strict_of_solves_star E he hEL₀.1 hu₀_star
  let X := Rearrangement.starX E (SecantSpectrum.standardPole n) u₀_pair
  let Y := Rearrangement.starY E (SecantSpectrum.standardPole n) u₀_pair
  let u_raw : ℝ → ℝ := Secant.cylinder (E.a - E.β) X
  let v_raw : ℝ → ℝ := Secant.cylinder (E.b - E.γ) Y
  have hu_pos : ∀ t, 0 < u_raw t := fun t => mul_pos (Real.exp_pos _) (hX_str.1.1 _ (Real.exp_pos t))
  have hv_pos : ∀ t, 0 < v_raw t := fun t => mul_pos (Real.exp_pos _) (hY_str.1.1 _ (Real.exp_pos t))
  have hX_exp_meas : Measurable (fun t : ℝ => X (Real.exp t)) :=
    Antitone.measurable fun a b hab => hX_str.1.2 (Real.exp_pos a) (Real.exp_pos b) (Real.exp_le_exp.mpr hab)
  have hY_exp_meas : Measurable (fun t : ℝ => Y (Real.exp t)) :=
    Antitone.measurable fun a b hab => hY_str.1.2 (Real.exp_pos a) (Real.exp_pos b) (Real.exp_le_exp.mpr hab)
  -- Finite `L^{P+1}` and `L^{Q+1}` cylindrical energies via `lintegral_radial_log`!
  have hω_pos : 0 < (volume : Measure (Space n)).toSphere univ := by
    exact (ENNReal.ofReal_pos.mpr (surface_real_univ_pos hn)).trans_le ENNReal.ofReal_toReal_le
  have hω_top : (volume : Measure (Space n)).toSphere univ ≠ ⊤ := (measure_lt_top _ _).ne
  have hint_u : Integrable (fun t => u_raw t ^ (E.P + 1)) volume := by
    have hm : Measurable (fun t => u_raw t ^ (E.P + 1)) :=
      (((measurable_const.mul measurable_id).exp).mul hX_exp_meas).pow_const _
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlin : (volume : Measure (Space n)).toSphere univ *
        (∫⁻ t : ℝ, ‖u_raw t ^ (E.P + 1)‖ₑ) =
        ∫⁻ y : Space n, ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).1 y‖ₑ ^ (E.P + 1) := by
      let g : ℝ → ℝ≥0∞ := fun r => ‖r ^ (-E.β) * X (Real.exp (Real.log r))‖ₑ ^ (E.P + 1)
      have hg_m : Measurable g :=
        (((measurable_id.pow_const (-E.β)).mul (hX_exp_meas.comp Real.measurable_log)).enorm).pow_const (E.P + 1)
      have h_ae : (fun y : Space n => ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).1 y‖ₑ ^ (E.P + 1)) =ᵐ[volume]
          fun y => g ‖y‖ := by
        filter_upwards [volume.ae_ne (0 : Space n)] with y hy
        dsimp only [g, Rearrangement.representative, Secant.physical, Secant.factor, X]
        rw [Real.exp_log (norm_pos_iff.mpr hy)]
      rw [lintegral_congr_ae h_ae, lintegral_radial_log hg_m]
      congr 1
      refine lintegral_congr fun t => ?_
      dsimp only [g]
      rw [Real.log_exp]
      have hXt : 0 < X (Real.exp t) := hX_str.1.1 _ (Real.exp_pos t)
      have h1 : 0 ≤ Real.exp t ^ (-E.β) * X (Real.exp t) := mul_nonneg (Real.rpow_pos_of_pos (Real.exp_pos t) _).le hXt.le
      rw [Real.enorm_eq_ofReal (Real.rpow_pos_of_pos (hu_pos t) _).le, Real.enorm_eq_ofReal h1,
        ENNReal.ofReal_rpow_of_nonneg h1 (by linarith : 0 ≤ E.P + 1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold u_raw Secant.cylinder
      rw [Real.mul_rpow (Real.exp_pos _).le hXt.le, Real.mul_rpow (Real.rpow_pos_of_pos (Real.exp_pos t) _).le hXt.le,
        ← Real.exp_mul, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add]
      congr 2; linear_combination t * haP1
    have hfin_sp : (∫⁻ y : Space n, ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).1 y‖ₑ ^ (E.P + 1)) < ⊤ := by
      have h := hrep_sol.2.1.2
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.P + 1)).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.P + 1)] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.P + 1))).mp h
    rw [← hlin] at hfin_sp
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hω_pos.ne'] at hfin_sp
    exact lt_irrefl ⊤ hfin_sp
  have hint_v : Integrable (fun t => v_raw t ^ (E.Q + 1)) volume := by
    have hm : Measurable (fun t => v_raw t ^ (E.Q + 1)) :=
      (((measurable_const.mul measurable_id).exp).mul hY_exp_meas).pow_const _
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlin : (volume : Measure (Space n)).toSphere univ *
        (∫⁻ t : ℝ, ‖v_raw t ^ (E.Q + 1)‖ₑ) =
        ∫⁻ y : Space n, ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).2 y‖ₑ ^ (E.Q + 1) := by
      let g : ℝ → ℝ≥0∞ := fun r => ‖r ^ (-E.γ) * Y (Real.exp (Real.log r))‖ₑ ^ (E.Q + 1)
      have hg_m : Measurable g :=
        (((measurable_id.pow_const (-E.γ)).mul (hY_exp_meas.comp Real.measurable_log)).enorm).pow_const (E.Q + 1)
      have h_ae : (fun y : Space n => ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).2 y‖ₑ ^ (E.Q + 1)) =ᵐ[volume]
          fun y => g ‖y‖ := by
        filter_upwards [volume.ae_ne (0 : Space n)] with y hy
        dsimp only [g, Rearrangement.representative, Secant.physical, Secant.factor, Y]
        rw [Real.exp_log (norm_pos_iff.mpr hy)]
      rw [lintegral_congr_ae h_ae, lintegral_radial_log hg_m]
      congr 1
      refine lintegral_congr fun t => ?_
      dsimp only [g]
      rw [Real.log_exp]
      have hYt : 0 < Y (Real.exp t) := hY_str.1.1 _ (Real.exp_pos t)
      have h1 : 0 ≤ Real.exp t ^ (-E.γ) * Y (Real.exp t) := mul_nonneg (Real.rpow_pos_of_pos (Real.exp_pos t) _).le hYt.le
      rw [Real.enorm_eq_ofReal (Real.rpow_pos_of_pos (hv_pos t) _).le, Real.enorm_eq_ofReal h1,
        ENNReal.ofReal_rpow_of_nonneg h1 (by linarith : 0 ≤ E.Q + 1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold v_raw Secant.cylinder
      rw [Real.mul_rpow (Real.exp_pos _).le hYt.le, Real.mul_rpow (Real.rpow_pos_of_pos (Real.exp_pos t) _).le hYt.le,
        ← Real.exp_mul, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add]
      congr 2; linear_combination t * hbQ1
    have hfin_sp : (∫⁻ y : Space n, ‖(Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).2 y‖ₑ ^ (E.Q + 1)) < ⊤ := by
      have h := hrep_sol.2.2.1.2
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.Q + 1)).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.Q + 1)] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.Q + 1))).mp h
    rw [← hlin] at hfin_sp
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hω_pos.ne'] at hfin_sp
    exact lt_irrefl ⊤ hfin_sp
  -- Vanishing at `±∞` via `TailsAndChart.cylinder_limits` and global boundedness via monotonicity!
  obtain ⟨hu_bot, hu_top⟩ := TailsAndChart.cylinder_limits hA0 (by linarith : 0 < E.P + 1) hX_str.1 hint_u
  obtain ⟨hv_bot, hv_top⟩ := TailsAndChart.cylinder_limits hB0 (by linarith : 0 < E.Q + 1) hY_str.1 hint_v
  have hbdd_of_dec : ∀ (a : ℝ) (f : ℝ → ℝ), 0 < a → Secant.Decreasing f →
      Tendsto (Secant.cylinder a f) atBot (𝓝 0) → Tendsto (Secant.cylinder a f) atTop (𝓝 0) →
      ∃ M : ℝ, ∀ t, Secant.cylinder a f t ≤ M := fun a f ha hf hbot htop => by
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp (hbot.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (htop.eventually (gt_mem_nhds zero_lt_one))
    let R := max (max |R₁| |R₂|) 1
    refine ⟨max 1 (Real.exp (a * R) * f (Real.exp (-R))), fun t => ?_⟩
    by_cases h1 : t ≤ R₁
    · exact (hR₁ t h1).le.trans (le_max_left _ _)
    · by_cases h2 : R₂ ≤ t
      · exact (hR₂ t h2).le.trans (le_max_left _ _)
      · push Not at h1 h2
        have ht_le : t ≤ R := h2.le.trans ((le_abs_self R₂).trans ((le_max_right _ _).trans (le_max_left _ _)))
        have ht_ge : -R ≤ t := by
          have : |R₁| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
          linarith [(abs_le.mp (le_rfl : |R₁| ≤ |R₁|)).1]
        have hf_le : f (Real.exp t) ≤ f (Real.exp (-R)) :=
          hf.2 (Real.exp_pos (-R)) (Real.exp_pos t) (Real.exp_le_exp.mpr ht_ge)
        have hexp_le : Real.exp (a * t) ≤ Real.exp (a * R) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le ha.le)
        exact (mul_le_mul hexp_le hf_le (hf.1 _ (Real.exp_pos t)).le (Real.exp_pos _).le).trans (le_max_right _ _)
  obtain ⟨Mu, hMu⟩ := hbdd_of_dec (E.a - E.β) X hA0 hX_str.1 hu_bot hu_top
  obtain ⟨Mv, hMv⟩ := hbdd_of_dec (E.b - E.γ) Y hB0 hY_str.1 hv_bot hv_top
  -- Exact cylindrical convolution equations via `MovingPlanes.B_eq_lag`!
  have hconv1 : ∀ t, u_raw t = ∫ s, (cylOfExponents E).G (t - s) * v_raw s ^ E.Q := fun t => by
    let F : ℝ → ℝ := fun r => r ^ (-E.γ) * (Secant.physical E.γ Y r) ^ E.Q
    have hne : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_pos t
    have hnorm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hsrc : ∀ s, F (Real.exp s) = Real.exp (((E.b - E.γ) - (n : ℝ)) * s) * v_raw s ^ E.Q := fun s => by
      dsimp only [F, Secant.physical, Secant.factor, v_raw, Secant.cylinder]
      have hYs : 0 < Y (Real.exp s) := hY_str.1.1 _ (Real.exp_pos s)
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (Real.exp_pos s) _).le hYs.le,
        Real.mul_rpow (Real.exp_pos _).le hYs.le, Real.rpow_def_of_pos (Real.exp_pos s),
        Real.log_exp, ← Real.exp_mul, ← Real.exp_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; linear_combination s * hbQ1.symm
    have hpot_t : MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) t =
        Real.exp (((n : ℝ) - E.α) * t) * X (Real.exp t) := by
      have h := congrFun hrep_eq1 (Real.exp t • SecantSpectrum.standardPole n)
      simp only [Rearrangement.representative, Secant.physical, Secant.factor, Exponents.potential, hnorm] at h
      have hcan := mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos t) (-E.β)).ne' h
      unfold MovingPlanes.B
      dsimp only [X]
      rw [hcan]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [F, Secant.physical, Secant.factor, Y]; ring)
    have hint_t : Integrable (fun y => riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) y * F ‖y‖) volume := by
      have hne0 : (∫ y, riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) y * F ‖y‖) ≠ 0 := by
        have h := mul_left_cancel₀ (Real.exp_pos (((n : ℝ) - E.α) * t)).ne' hpot_t
        rw [h]; exact (hX_str.1.1 _ (Real.exp_pos t)).ne'
      exact Integrable.of_integral_ne_zero hne0
    have hlag := MovingPlanes.B_eq_lag (l := (n : ℝ) - E.α) (a := E.b - E.γ) he hsrc t hint_t
    have hsub_l : (n : ℝ) - E.α - (E.b - E.γ) = E.a - E.β := by linarith
    rw [hsub_l, hpot_t, ← mul_assoc, ← Real.exp_add] at hlag
    have hexp_eq : -(E.b - E.γ) * t + ((n : ℝ) - E.α) * t = (E.a - E.β) * t := by linear_combination t * hAB.symm
    rw [hexp_eq] at hlag
    exact hlag
  have hconv2 : ∀ y, v_raw y = ∫ t, (cylOfExponents E).G (t - y) * u_raw t ^ E.P := fun y => by
    let F : ℝ → ℝ := fun r => r ^ (-E.β) * (Secant.physical E.β X r) ^ E.P
    have hnorm : ‖Real.exp y • SecantSpectrum.standardPole n‖ = Real.exp y := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.exp_pos y).le]
    have hsrc : ∀ s, F (Real.exp s) = Real.exp (((E.a - E.β) - (n : ℝ)) * s) * u_raw s ^ E.P := fun s => by
      dsimp only [F, Secant.physical, Secant.factor, u_raw, Secant.cylinder]
      have hXs : 0 < X (Real.exp s) := hX_str.1.1 _ (Real.exp_pos s)
      rw [Real.mul_rpow (Real.rpow_pos_of_pos (Real.exp_pos s) _).le hXs.le,
        Real.mul_rpow (Real.exp_pos _).le hXs.le, Real.rpow_def_of_pos (Real.exp_pos s),
        Real.log_exp, ← Real.exp_mul, ← Real.exp_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; linear_combination s * haP1.symm
    have hpot_y : MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) y =
        Real.exp (((n : ℝ) - E.α) * y) * Y (Real.exp y) := by
      have h := congrFun hrep_eq2 (Real.exp y • SecantSpectrum.standardPole n)
      simp only [Rearrangement.representative, Secant.physical, Secant.factor, Exponents.potential, hnorm] at h
      have hcan := mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos y) (-E.γ)).ne' h
      unfold MovingPlanes.B
      dsimp only [Y]
      rw [hcan]
      have hint_eq : (∫ z, riesz ((n : ℝ) - E.α) (Real.exp y • SecantSpectrum.standardPole n) z * F ‖z‖) =
          ∫ z, riesz ((n : ℝ) - E.α) (Real.exp y • SecantSpectrum.standardPole n) z * ‖z‖ ^ (-E.β) *
            (Secant.physical E.β X ‖z‖) ^ E.P :=
        integral_congr_ae (ae_of_all _ fun z => by dsimp only [F, Secant.physical, Secant.factor, X]; ring)
      exact congrArg (Real.exp (((n : ℝ) - E.α) * y) * ·) hint_eq
    have hint_y : Integrable (fun z => riesz ((n : ℝ) - E.α) (Real.exp y • SecantSpectrum.standardPole n) z * F ‖z‖) volume := by
      have hne0 : (∫ z, riesz ((n : ℝ) - E.α) (Real.exp y • SecantSpectrum.standardPole n) z * F ‖z‖) ≠ 0 := by
        have h := mul_left_cancel₀ (Real.exp_pos (((n : ℝ) - E.α) * y)).ne' hpot_y
        rw [h]; exact (hY_str.1.1 _ (Real.exp_pos y)).ne'
      exact Integrable.of_integral_ne_zero hne0
    have hlag := MovingPlanes.B_eq_lag (l := (n : ℝ) - E.α) (a := E.a - E.β) he hsrc y hint_y
    have hsub_l : (n : ℝ) - E.α - (E.a - E.β) = E.b - E.γ := by linarith
    rw [hsub_l, hpot_y, ← mul_assoc, ← Real.exp_add] at hlag
    have hexp_eq : -(E.a - E.β) * y + ((n : ℝ) - E.α) * y = (E.b - E.γ) * y := by linear_combination y * hAB.symm
    rw [hexp_eq] at hlag
    refine hlag.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    dsimp only
    congr 1
    have hrev := sphericalLag_rev ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n) (y - t)
    simpa only [TailsAndChart.rev, neg_sub, cylOfExponents] using hrev.symm
  -- Continuity of `u_raw, v_raw` from `L¹` kernel translation continuity + bounded sources -> `C₀(ℝ, ℝ)`!
  have hG_int : Integrable (cylOfExponents E).G volume :=
    TailsAndChart.spherical_subcritical he hl hln hA0 hB0
  have hcont_of_conv : ∀ (G f u : ℝ → ℝ) (B : ℝ), 0 ≤ B → Integrable G volume →
      (∀ s, |f s| ≤ B) → Measurable f → (∀ t, u t = ∫ s, G (t - s) * f s) → Continuous u := by
    intro G f u B hB hGi hfb hfm heq
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have htr := MovingPlanes.translate_kernel hGi
    rw [Metric.tendsto_nhds_nhds] at htr
    obtain ⟨δ, hδ, hδ_lt⟩ := htr (ε / (B + 1)) (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hdiff := MorseCompactness.convolution_diff_le hB hGi hfm.aestronglyMeasurable hfb heq t t₀
    have hnorm_lt : (∫ w, |G (w + (t - t₀)) - G w|) < ε / (B + 1) := by
      have h1 := hδ_lt (show dist (t - t₀) 0 < δ by simpa [Real.dist_eq] using ht)
      simpa [Real.dist_eq, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] using h1
    have hle : |u t - u t₀| ≤ B * (ε / (B + 1)) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hnorm_lt.le hB)
    have hlt : B * (ε / (B + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < B + 1)]; nlinarith
    exact hle.trans_lt hlt
  have hMu_nn : 0 ≤ Mu := (hu_pos 0).le.trans (hMu 0)
  have hMv_nn : 0 ≤ Mv := (hv_pos 0).le.trans (hMv 0)
  have hu_cont : Continuous u_raw :=
    hcont_of_conv (cylOfExponents E).G (fun s => v_raw s ^ E.Q) u_raw (Mv ^ E.Q)
      (Real.rpow_nonneg hMv_nn _) hG_int
      (fun s => by rw [abs_of_nonneg (Real.rpow_pos_of_pos (hv_pos s) _).le]; exact Real.rpow_le_rpow (hv_pos s).le (hMv s) hQ0.le)
      ((((measurable_const.mul measurable_id).exp).mul hY_exp_meas).pow_const _) hconv1
  have hv_cont : Continuous v_raw := by
    refine hcont_of_conv (fun w => (cylOfExponents E).G (-w)) (fun s => u_raw s ^ E.P) v_raw (Mu ^ E.P)
      (Real.rpow_nonneg hMu_nn _) hG_int.comp_neg
      (fun s => by rw [abs_of_nonneg (Real.rpow_pos_of_pos (hu_pos s) _).le]; exact Real.rpow_le_rpow (hu_pos s).le (hMu s) hP0.le)
      ((((measurable_const.mul measurable_id).exp).mul hX_exp_meas).pow_const _)
      (fun y => (hconv2 y).trans (integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [neg_sub])))
  let u₀_c0 : C₀(ℝ, ℝ) := ⟨⟨u_raw, hu_cont⟩, by rw [cocompact_eq_atBot_atTop]; exact Filter.tendsto_sup.mpr ⟨hu_bot, hu_top⟩⟩
  let v₀_c0 : C₀(ℝ, ℝ) := ⟨⟨v_raw, hv_cont⟩, by rw [cocompact_eq_atBot_atTop]; exact Filter.tendsto_sup.mpr ⟨hv_bot, hv_top⟩⟩
  have heq1' : ∀ t, u₀_c0 t = ∫ z, (cylOfExponents E).G z * v₀_c0 (t - z) ^ E.Q := fun t => by
    change u_raw t = ∫ z, (cylOfExponents E).G z * v_raw (t - z) ^ E.Q
    rw [hconv1 t, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * v_raw (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have heq2' : ∀ y, v₀_c0 y = ∫ z, (cylOfExponents E).G z * u₀_c0 (y + z) ^ E.P := fun y => by
    change v_raw y = ∫ z, (cylOfExponents E).G z * u_raw (y + z) ^ E.P
    rw [hconv2 y, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * u_raw (y + z) ^ E.P) y]
    simp_rw [add_sub_cancel]
  obtain ⟨h, hx_mem⟩ := exists_shift_mem_fiber E hu_pos hv_pos heq1' heq2' hint_u
  let x : TailsAndChart.Fields := (shiftC0 h u₀_c0, shiftC0 h v₀_c0)
  have hphys_u0 : (physicalPairOfFields E (u₀_c0, v₀_c0)).1 =ᵐ[volume] u₀_pair.1 ∧
      (physicalPairOfFields E (u₀_c0, v₀_c0)).2 =ᵐ[volume] u₀_pair.2 := by
    have h1 : ∀ y : Space n, y ≠ 0 →
        (physicalPairOfFields E (u₀_c0, v₀_c0)).1 y =
          (Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).1 y := fun y hy => by
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      change ‖y‖ ^ (-E.β) * (Real.exp (-((E.a - E.β) * Real.log ‖y‖)) *
        (Real.exp ((E.a - E.β) * Real.log ‖y‖) * X (Real.exp (Real.log ‖y‖)))) =
        ‖y‖ ^ (-E.β) * X ‖y‖
      rw [Real.exp_log hny, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h2 : ∀ y : Space n, y ≠ 0 →
        (physicalPairOfFields E (u₀_c0, v₀_c0)).2 y =
          (Rearrangement.representative E (SecantSpectrum.standardPole n) u₀_pair).2 y := fun y hy => by
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      change ‖y‖ ^ (-E.γ) * (Real.exp (-((E.b - E.γ) * Real.log ‖y‖)) *
        (Real.exp ((E.b - E.γ) * Real.log ‖y‖) * Y (Real.exp (Real.log ‖y‖)))) =
        ‖y‖ ^ (-E.γ) * Y ‖y‖
      rw [Real.exp_log hny, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact ⟨Filter.EventuallyEq.trans ((volume.ae_ne (0 : Space n)).mono h1) hrep_ae1.symm,
      Filter.EventuallyEq.trans ((volume.ae_ne (0 : Space n)).mono h2) hrep_ae2.symm⟩
  -- Relate `u₀_pair` to `physicalPairOfFields E x` by dilation `ρ = exp (-h)`!
  have horb : E.orbit E.a E.b (physicalPairOfFields E x) u₀_pair := by
    refine ⟨Real.exp (-h), Real.exp_pos (-h), 0, fun _ => rfl, ?_, ?_⟩
    · have hsh := (physicalPairOfFields_shift E h u₀_c0 v₀_c0).1
      filter_upwards [hphys_u0.1, volume.ae_ne (0 : Space n)] with y hy hne
      rw [sub_zero, ← hy]
      have hne' : Real.exp (-h) • y ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hne
      have hstep := hsh (Real.exp (-h) • y) hne'
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hstep
      have hcan : Real.exp (-h) ^ E.a * Real.exp h ^ E.a = 1 := by
        rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
      have := congrArg (Real.exp (-h) ^ E.a * ·) hstep
      rw [← mul_assoc, hcan, one_mul] at this
      exact this.symm
    · have hsh := (physicalPairOfFields_shift E h u₀_c0 v₀_c0).2
      filter_upwards [hphys_u0.2, volume.ae_ne (0 : Space n)] with y hy hne
      rw [sub_zero, ← hy]
      have hne' : Real.exp (-h) • y ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hne
      have hstep := hsh (Real.exp (-h) • y) hne'
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hstep
      have hcan : Real.exp (-h) ^ E.b * Real.exp h ^ E.b = 1 := by
        rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
      have := congrArg (Real.exp (-h) ^ E.b * ·) hstep
      rw [← mul_assoc, hcan, one_mul] at this
      exact this.symm
  exact ⟨x, hx_mem, (optimizerOfFields_extremal_and_orbit_of_solves_orbit E hx_mem hf₀_ext horb).1⟩

/-- Concrete `Global.RadialData` assignment along `pathCylinder e` (equal to `radialOfFiber` on
every fiber point, and using an arbitrary fiber extremizer in the unreachable `else` branch). -/
noncomputable def pathRadial {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (s : Segment) (x : TailsAndChart.Fields) : Global.RadialData :=
  letI := Classical.dec (x ∈ TailsAndChart.fiber (pathCylinder e s.1))
  if hx : x ∈ TailsAndChart.fiber (pathCylinder e s.1) then
    have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    radialOfFiber (pathExponents e s) ho hx_cyl (hdec_all s x hx_cyl)
  else
    let x₀ := (exists_extremal_fiber (pathExponents e s)).choose
    have hx₀ := (exists_extremal_fiber (pathExponents e s)).choose_spec.1
    radialOfFiber (pathExponents e s) ho hx₀ (hdec_all s x₀ hx₀)

lemma pathRadial_matches {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s)) :
    MatchesRadial e ho hdec_all (pathRadial e ho hdec_all) := by
  intro s x hx
  unfold pathRadial
  simp only [hx, ↓reduceDIte]

/-- Bilinearity of `E.pairing` on `L^p × L^r` pairs (via Track 01 `Exponents.pairing_integrable`). -/
lemma pairing_bilin_of_memLp {n : ℕ} (E : Exponents n) {f : Pair n}
    (hf1 : MemLp f.1 (ENNReal.ofReal E.p) volume) (hf2 : MemLp f.2 (ENNReal.ofReal E.r) volume)
    (a b : Space n → ℝ)
    (ha : MemLp a (ENNReal.ofReal E.p) volume) (hb : MemLp b (ENNReal.ofReal E.r) volume) :
    E.pairing (fun x => f.1 x + a x, fun y => f.2 y + b y) =
      E.pairing f + E.pairing (a, f.2) + E.pairing (f.1, b) + E.pairing (a, b) := by
  have hpot_add : E.potential E.β E.γ (fun y => f.2 y + b y) =ᵐ[volume]
      fun x => E.potential E.β E.γ f.2 x + E.potential E.β E.γ b x := by
    obtain ⟨_, _, h1⟩ := E.steinWeiss
    filter_upwards [(h1 hf2).1, (h1 hb).1] with x hfx hbx
    unfold Exponents.potential
    have hmul : (fun y => riesz ((n : ℝ) - E.α) x y * ‖y‖ ^ (-E.γ) * (f.2 y + b y)) =
        fun y => riesz ((n : ℝ) - E.α) x y * ‖y‖ ^ (-E.γ) * f.2 y +
                 riesz ((n : ℝ) - E.α) x y * ‖y‖ ^ (-E.γ) * b y := by ext y; ring
    rw [hmul, integral_add hfx hbx, mul_add]
  have h1 : Integrable (fun x => f.1 x * E.potential E.β E.γ f.2 x) volume := E.pairing_integrable hf1 hf2
  have h2 : Integrable (fun x => a x * E.potential E.β E.γ f.2 x) volume := E.pairing_integrable ha hf2
  have h3 : Integrable (fun x => f.1 x * E.potential E.β E.γ b x) volume := E.pairing_integrable hf1 hb
  have h4 : Integrable (fun x => a x * E.potential E.β E.γ b x) volume := E.pairing_integrable ha hb
  unfold Exponents.pairing
  have hae : (fun x => (f.1 x + a x) * E.potential E.β E.γ (fun y => f.2 y + b y) x) =ᵐ[volume]
      fun x => (f.1 x * E.potential E.β E.γ f.2 x + a x * E.potential E.β E.γ f.2 x) +
               (f.1 x * E.potential E.β E.γ b x + a x * E.potential E.β E.γ b x) := by
    filter_upwards [hpot_add] with x hx
    rw [hx]; ring
  have h12 : Integrable (fun x => f.1 x * E.potential E.β E.γ f.2 x + a x * E.potential E.β E.γ f.2 x) volume := h1.add h2
  have h34 : Integrable (fun x => f.1 x * E.potential E.β E.γ b x + a x * E.potential E.β E.γ b x) volume := h3.add h4
  rw [integral_congr_ae hae, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
  ring

/-- Polar-to-radial integration identity for `RadialLaw`: lifting a bounded measurable function
`h : ℝ → ℝ` to `y ↦ h ‖y‖` against `U^(P+1)` equals `E_tot * ∫ r, h r ∂D.μ` (and same for `V^(Q+1)`). -/
private lemma radialLaw_lift_integral {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    let E_tot := ∫ z : Space n, U z ^ (E.P + 1)
    (∀ (g : ℝ → ℝ), Measurable g →
      (∫ y : Space n, g ‖y‖ * U y ^ (E.P + 1)) = E_tot * ∫ r, g r ∂D.μ) ∧
    (∀ (g : ℝ → ℝ), Measurable g →
      (∫ y : Space n, g ‖y‖ * V y ^ (E.Q + 1)) = E_tot * ∫ s, g s ∂D.ν) := by
  intro U V E_tot
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  obtain ⟨hEtot_eq, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props E hx
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ s, 0 < x.2 s := hx.2.2.1.pos
  set M := ∫ t, x.1 t ^ (E.P + 1)
  constructor
  · intro g hg_m
    have hμ_eq : D.μ = Measure.map Real.exp
        (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) := by
      rw [hD.left, hM_eq]; rfl
    have hw_m : Measurable (fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) :=
      ((x.1.continuous.measurable.pow_const _).div_const M).ennreal_ofReal
    have hint_rad : (∫ r, g r ∂D.μ) = M⁻¹ * ∫ t, g (Real.exp t) * x.1 t ^ (E.P + 1) := by
      rw [hμ_eq, integral_map Real.measurable_exp.aemeasurable hg_m.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun t => (ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)).toReal • g (Real.exp t)) =
          fun t => M⁻¹ * (g (Real.exp t) * x.1 t ^ (E.P + 1)) := by
        ext t
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx1_pos t) _).le hM_pos.le)]
        ring
      rw [hrew, integral_const_mul]
    rw [hint_rad]
    dsimp only [E_tot]
    rw [hEtot_eq]
    have hrad : (∫ y : Space n, g ‖y‖ * U y ^ (E.P + 1)) =
        (volume : Measure (Space n)).toSphere.real univ * ∫ t, g (Real.exp t) * x.1 t ^ (E.P + 1) := by
      change (∫ y : Space n, (fun r => g r * (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ (E.P + 1)) ‖y‖) = _
      rw [integral_radial_log (fun r => g r * (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ (E.P + 1))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      have hU_t : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) =
          Real.exp (-E.a * t) * x.1 t := by
        simp only [Secant.physical, Secant.factor, SecantSpectrum.unroll, Real.log_exp,
          Real.rpow_def_of_pos (Real.exp_pos t), ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hU_t, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul]
      have hexp0 : Real.exp ((n : ℝ) * t) * Real.exp (-E.a * t * (E.P + 1)) = 1 := by
        rw [← Real.exp_add, show (n : ℝ) * t + -E.a * t * (E.P + 1) = 0 by linear_combination -t * haP1, Real.exp_zero]
      calc Real.exp ((n : ℝ) * t) * (g (Real.exp t) * (Real.exp (-E.a * t * (E.P + 1)) * x.1 t ^ (E.P + 1)))
          = (Real.exp ((n : ℝ) * t) * Real.exp (-E.a * t * (E.P + 1))) * (g (Real.exp t) * x.1 t ^ (E.P + 1)) := by ring
        _ = g (Real.exp t) * x.1 t ^ (E.P + 1) := by rw [hexp0, one_mul]
    rw [hrad]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    change (volume : Measure (Space n)).toSphere.real univ * (∫ t, g (Real.exp t) * x.1 t ^ (E.P + 1)) =
      (volume : Measure (Space n)).toSphere.real univ * M * (M⁻¹ * ∫ t, g (Real.exp t) * x.1 t ^ (E.P + 1))
    field_simp [hM_ne]
  · intro g hg_m
    have hν_eq : D.ν = Measure.map Real.exp
        (volume.withDensity fun s => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M)) := by
      rw [hD.right, hM_eq]; rfl
    have hw_m : Measurable (fun s => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M)) :=
      ((x.2.continuous.measurable.pow_const _).div_const M).ennreal_ofReal
    have hint_rad : (∫ s, g s ∂D.ν) = M⁻¹ * ∫ s, g (Real.exp s) * x.2 s ^ (E.Q + 1) := by
      rw [hν_eq, integral_map Real.measurable_exp.aemeasurable hg_m.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun s => (ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M)).toReal • g (Real.exp s)) =
          fun s => M⁻¹ * (g (Real.exp s) * x.2 s ^ (E.Q + 1)) := by
        ext s
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx2_pos s) _).le hM_pos.le)]
        ring
      rw [hrew, integral_const_mul]
    rw [hint_rad]
    dsimp only [E_tot]
    rw [hEtot_eq]
    have hrad : (∫ y : Space n, g ‖y‖ * V y ^ (E.Q + 1)) =
        (volume : Measure (Space n)).toSphere.real univ * ∫ s, g (Real.exp s) * x.2 s ^ (E.Q + 1) := by
      change (∫ y : Space n, (fun r => g r * (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ (E.Q + 1)) ‖y‖) = _
      rw [integral_radial_log (fun r => g r * (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ (E.Q + 1))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      have hV_s : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp s) =
          Real.exp (-E.b * s) * x.2 s := by
        simp only [Secant.physical, Secant.factor, SecantSpectrum.unroll, Real.log_exp,
          Real.rpow_def_of_pos (Real.exp_pos s), ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hV_s, Real.mul_rpow (Real.exp_pos _).le (hx2_pos s).le, ← Real.exp_mul]
      have hexp0 : Real.exp ((n : ℝ) * s) * Real.exp (-E.b * s * (E.Q + 1)) = 1 := by
        rw [← Real.exp_add, show (n : ℝ) * s + -E.b * s * (E.Q + 1) = 0 by linear_combination -s * hbQ1, Real.exp_zero]
      calc Real.exp ((n : ℝ) * s) * (g (Real.exp s) * (Real.exp (-E.b * s * (E.Q + 1)) * x.2 s ^ (E.Q + 1)))
          = (Real.exp ((n : ℝ) * s) * Real.exp (-E.b * s * (E.Q + 1))) * (g (Real.exp s) * x.2 s ^ (E.Q + 1)) := by ring
        _ = g (Real.exp s) * x.2 s ^ (E.Q + 1) := by rw [hexp0, one_mul]
    rw [hrad]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    change (volume : Measure (Space n)).toSphere.real univ * (∫ s, g (Real.exp s) * x.2 s ^ (E.Q + 1)) =
      (volume : Measure (Space n)).toSphere.real univ * M * (M⁻¹ * ∫ s, g (Real.exp s) * x.2 s ^ (E.Q + 1))
    field_simp [hM_ne]

/-- Polar identification of the weighted potential on a bounded radial perturbation:
`E.potential E.β E.γ (V^Q * k‖·‖) (exp t • e₀) / U (exp t • e₀) = ∫ s, D.K (exp t) s * k s ∂D.ν`
(and symmetrically for `E.potential E.γ E.β (U^P * h‖·‖) / V` against `D.K r (exp s)`). -/
private lemma radialLaw_potential_action {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    (∀ (k : ℝ → ℝ), Measurable k → (∃ B, ∀ s, |k s| ≤ B) → ∀ y : Space n, y ≠ 0 →
      E.potential E.β E.γ (fun z => V z ^ E.Q * k ‖z‖) y / U y =
        ∫ s, D.K ‖y‖ s * k s ∂D.ν) ∧
    (∀ (h : ℝ → ℝ), Measurable h → (∃ B, ∀ r, |h r| ≤ B) → ∀ z : Space n, z ≠ 0 →
      E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) z / V z =
        ∫ r, D.K r ‖z‖ * h r ∂D.μ) := by
  intro U V
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨_, _, _, _, _, _, hM_pos, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨hsol, hRegU, hRegV, hrow1, hrow2⟩ := solves_of_fiber E hx
  have hx1p : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2p : ∀ s, 0 < x.2 s := hx.2.2.1.pos
  set M := ∫ t, x.1 t ^ (E.P + 1)
  constructor
  · intro k hk_m ⟨B, hkB⟩ y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set t := Real.log ‖y‖
    have hty : Real.exp t = ‖y‖ := Real.exp_log hny
    let F : ℝ → ℝ := fun r => r ^ (-E.γ) * (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r ^ E.Q * k r)
    have hrot : E.potential E.β E.γ (fun z => V z ^ E.Q * k ‖z‖) y =
        ‖y‖ ^ (-E.β) * ∫ z, riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * F ‖z‖ := by
      unfold Exponents.potential
      congr 1
      have := Rearrangement.riesz_radial he ((n : ℝ) - E.α) F y
      simpa only [Rearrangement.radialRiesz, F, hty, V, physicalPairOfFields, mul_assoc] using this
    have hsrc : ∀ s, F (Real.exp s) = Real.exp (((E.b - E.γ) - (n : ℝ)) * s) * (x.2 s ^ E.Q * k (Real.exp s)) := fun s => by
      dsimp only [F, Secant.physical, Secant.factor, SecantSpectrum.unroll]
      have hinner : Real.exp (s * -E.γ) * (Real.exp (-((E.b - E.γ) * s)) * x.2 s) =
          Real.exp (-E.b * s) * x.2 s := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, hinner,
        Real.mul_rpow (Real.exp_pos _).le (hx2p s).le, ← Real.exp_mul,
        ← mul_assoc (Real.exp (s * -E.γ)), ← mul_assoc (Real.exp (s * -E.γ)), ← Real.exp_add]
      have hexp : s * -E.γ + -E.b * s * E.Q = ((E.b - E.γ) - (n : ℝ)) * s := by
        linear_combination s * hbQ1.symm
      rw [hexp, mul_assoc]
    have hint_abs : Integrable (fun z => riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z *
        (‖z‖ ^ (-E.γ) * V z ^ E.Q)) volume := by
      have hne_e : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
        rw [← norm_pos_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]; exact Real.exp_pos t
      have hrow_t := hrow1 (Real.exp t • SecantSpectrum.standardPole n) hne_e
      have hne0 : (∫ z, riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * (‖z‖ ^ (-E.γ) * V z ^ E.Q)) ≠ 0 := by
        intro h0
        have hu0 : U (Real.exp t • SecantSpectrum.standardPole n) = 0 := by
          dsimp only [U]
          rw [hrow_t]
          unfold MovingPlanes.X MovingPlanes.source
          rw [h0, mul_zero]
        exact (hRegU.pos _ hne_e).ne' hu0
      exact Integrable.of_integral_ne_zero hne0
    have hint_F : Integrable (fun z => riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * F ‖z‖) volume := by
      have hm_F : Measurable (fun z : Space n => riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * F ‖z‖) := by
        have hm1 : Measurable (fun z : Space n => riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z) :=
          ((measurable_const.sub measurable_id).norm).pow_const _
        have hm2 : Measurable (fun z : Space n => F ‖z‖) :=
          ((measurable_norm.pow_const _).mul ((hRegV.meas.pow_const _).mul (hk_m.comp measurable_norm)))
        exact hm1.mul hm2
      refine (hint_abs.norm.const_mul (max B 0)).mono' hm_F.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      change ‖riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * (‖z‖ ^ (-E.γ) * (V z ^ E.Q * k ‖z‖))‖ ≤ _
      rw [show riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * (‖z‖ ^ (-E.γ) * (V z ^ E.Q * k ‖z‖)) =
          (riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * (‖z‖ ^ (-E.γ) * V z ^ E.Q)) * k ‖z‖ by ring,
        norm_mul, Real.norm_eq_abs (k ‖z‖), mul_comm (max B 0)]
      exact mul_le_mul_of_nonneg_left ((hkB ‖z‖).trans (le_max_left B 0)) (norm_nonneg _)
    have hlag := MovingPlanes.B_eq_lag (l := (n : ℝ) - E.α) (a := E.b - E.γ) he hsrc t hint_F
    have hsub_l : (n : ℝ) - E.α - (E.b - E.γ) = E.a - E.β := by linarith
    rw [hsub_l] at hlag
    have hU_y : U y = ‖y‖ ^ (-E.β) * (Real.exp (-(E.a - E.β) * t) * x.1 t) := by
      simp only [U, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, t, neg_mul]
    have hLHS : E.potential E.β E.γ (fun z => V z ^ E.Q * k ‖z‖) y / U y =
        (x.1 t)⁻¹ * ∫ s, (cylOfExponents E).G (t - s) * (x.2 s ^ E.Q * k (Real.exp s)) := by
      rw [hrot, hU_y]
      have hB : ∫ z, riesz ((n : ℝ) - E.α) (Real.exp t • SecantSpectrum.standardPole n) z * F ‖z‖ =
          Real.exp (-((n : ℝ) - E.α) * t) * MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) t := by
        unfold MovingPlanes.B
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hB]
      have hmul_lag : Real.exp (-((n : ℝ) - E.α) * t) * MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) t =
          Real.exp (-(E.a - E.β) * t) * MovingPlanes.lag (cylOfExponents E).G (fun s => x.2 s ^ E.Q * k (Real.exp s)) t := by
        dsimp only [cylOfExponents]
        rw [← hlag, ← mul_assoc, ← Real.exp_add]
        congr 2; linear_combination t * hAB
      rw [hmul_lag]
      have h1 : ‖y‖ ^ (-E.β) ≠ 0 := (Real.rpow_pos_of_pos hny _).ne'
      have h2 : Real.exp (-(E.a - E.β) * t) ≠ 0 := (Real.exp_pos _).ne'
      have h3 : x.1 t ≠ 0 := (hx.2.1.pos t).ne'
      unfold MovingPlanes.lag
      field_simp [h1, h2, h3]
    rw [hLHS, ← hty]
    have hν_eq : D.ν = Measure.map Real.exp
        (volume.withDensity fun s => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M)) := by
      rw [hD.right, hM_eq]; rfl
    have hw_m : Measurable (fun s => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M)) :=
      ((x.2.continuous.measurable.pow_const _).div_const M).ennreal_ofReal
    have hm_s : Measurable (fun s => D.K (Real.exp t) s * k s) :=
      (D.measurable.of_uncurry_left).mul hk_m
    rw [hν_eq, integral_map Real.measurable_exp.aemeasurable hm_s.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne t] with s hst
    have hker := hD.kernel t s (ne_comm.mp hst)
    dsimp only [TailsAndChart.fields] at hker
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx2p s) _).le hM_pos.le),
      hker, hM_eq, Real.rpow_add_one (hx2p s).ne']
    field_simp [hM_pos.ne', (hx1p t).ne', (hx2p s).ne']
  · intro h hh_m ⟨B, hhB⟩ z hz
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s := Real.log ‖z‖
    have hsz : Real.exp s = ‖z‖ := Real.exp_log hnz
    let F : ℝ → ℝ := fun r => r ^ (-E.β) * (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r ^ E.P * h r)
    have hrot : E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) z =
        ‖z‖ ^ (-E.γ) * ∫ y, riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * F ‖y‖ := by
      unfold Exponents.potential
      congr 1
      have := Rearrangement.riesz_radial he ((n : ℝ) - E.α) F z
      simpa only [Rearrangement.radialRiesz, F, hsz, U, physicalPairOfFields, mul_assoc] using this
    have hsrc : ∀ t, F (Real.exp t) = Real.exp (((E.a - E.β) - (n : ℝ)) * t) * (x.1 t ^ E.P * h (Real.exp t)) := fun t => by
      dsimp only [F, Secant.physical, Secant.factor, SecantSpectrum.unroll]
      have hinner : Real.exp (t * -E.β) * (Real.exp (-((E.a - E.β) * t)) * x.1 t) =
          Real.exp (-E.a * t) * x.1 t := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, hinner,
        Real.mul_rpow (Real.exp_pos _).le (hx1p t).le, ← Real.exp_mul,
        ← mul_assoc (Real.exp (t * -E.β)), ← mul_assoc (Real.exp (t * -E.β)), ← Real.exp_add]
      have hexp : t * -E.β + -E.a * t * E.P = ((E.a - E.β) - (n : ℝ)) * t := by
        linear_combination t * haP1.symm
      rw [hexp, mul_assoc]
    have hint_abs : Integrable (fun y => riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y *
        (‖y‖ ^ (-E.β) * U y ^ E.P)) volume := by
      have hne_e : Real.exp s • SecantSpectrum.standardPole n ≠ 0 := by
        rw [← norm_pos_iff, norm_smul, he, mul_one, Real.norm_of_nonneg (Real.exp_pos s).le]; exact Real.exp_pos s
      have hrow_s := hrow2 (Real.exp s • SecantSpectrum.standardPole n) hne_e
      have hne0 : (∫ y, riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * (‖y‖ ^ (-E.β) * U y ^ E.P)) ≠ 0 := by
        intro h0
        have hv0 : V (Real.exp s • SecantSpectrum.standardPole n) = 0 := by
          dsimp only [V]
          rw [hrow_s]
          unfold MovingPlanes.X MovingPlanes.source
          rw [h0, mul_zero]
        exact (hRegV.pos _ hne_e).ne' hv0
      exact Integrable.of_integral_ne_zero hne0
    have hint_F : Integrable (fun y => riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * F ‖y‖) volume := by
      have hm_F : Measurable (fun y : Space n => riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * F ‖y‖) := by
        have hm1 : Measurable (fun y : Space n => riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y) :=
          ((measurable_const.sub measurable_id).norm).pow_const _
        have hm2 : Measurable (fun y : Space n => F ‖y‖) :=
          ((measurable_norm.pow_const _).mul ((hRegU.meas.pow_const _).mul (hh_m.comp measurable_norm)))
        exact hm1.mul hm2
      refine (hint_abs.norm.const_mul (max B 0)).mono' hm_F.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      change ‖riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * (‖y‖ ^ (-E.β) * (U y ^ E.P * h ‖y‖))‖ ≤ _
      rw [show riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * (‖y‖ ^ (-E.β) * (U y ^ E.P * h ‖y‖)) =
          (riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * (‖y‖ ^ (-E.β) * U y ^ E.P)) * h ‖y‖ by ring,
        norm_mul, Real.norm_eq_abs (h ‖y‖), mul_comm (max B 0)]
      exact mul_le_mul_of_nonneg_left ((hhB ‖y‖).trans (le_max_left B 0)) (norm_nonneg _)
    have hlag := MovingPlanes.B_eq_lag (l := (n : ℝ) - E.α) (a := E.a - E.β) he hsrc s hint_F
    have hsub_l : (n : ℝ) - E.α - (E.a - E.β) = E.b - E.γ := by linarith
    rw [hsub_l] at hlag
    have hV_z : V z = ‖z‖ ^ (-E.γ) * (Real.exp (-(E.b - E.γ) * s) * x.2 s) := by
      simp only [V, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, s, neg_mul]
    have hLHS : E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) z / V z =
        (x.2 s)⁻¹ * ∫ t, (cylOfExponents E).G (t - s) * (x.1 t ^ E.P * h (Real.exp t)) := by
      rw [hrot, hV_z]
      have hB : ∫ y, riesz ((n : ℝ) - E.α) (Real.exp s • SecantSpectrum.standardPole n) y * F ‖y‖ =
          Real.exp (-((n : ℝ) - E.α) * s) * MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) s := by
        unfold MovingPlanes.B
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hB]
      have hmul_lag : Real.exp (-((n : ℝ) - E.α) * s) * MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) s =
          Real.exp (-(E.b - E.γ) * s) * MovingPlanes.lag
            (MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β) (SecantSpectrum.standardPole n))
            (fun t => x.1 t ^ E.P * h (Real.exp t)) s := by
        rw [← hlag, ← mul_assoc, ← Real.exp_add]
        congr 2; linear_combination s * hAB
      rw [hmul_lag]
      have h1 : ‖z‖ ^ (-E.γ) ≠ 0 := (Real.rpow_pos_of_pos hnz _).ne'
      have h2 : Real.exp (-(E.b - E.γ) * s) ≠ 0 := (Real.exp_pos _).ne'
      have h3 : x.2 s ≠ 0 := (hx.2.2.1.pos s).ne'
      unfold MovingPlanes.lag
      have hrev_int : (∫ t, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
            (SecantSpectrum.standardPole n) (s - t) * (x.1 t ^ E.P * h (Real.exp t))) =
          ∫ t, (cylOfExponents E).G (t - s) * (x.1 t ^ E.P * h (Real.exp t)) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        congr 1
        have hrev := sphericalLag_rev ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n) (s - t)
        simpa only [TailsAndChart.rev, neg_sub, cylOfExponents] using hrev.symm
      rw [hrev_int]
      field_simp [h1, h2, h3]
    rw [hLHS, ← hsz]
    have hμ_eq : D.μ = Measure.map Real.exp
        (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) := by
      rw [hD.left, hM_eq]; rfl
    have hw_m : Measurable (fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) :=
      ((x.1.continuous.measurable.pow_const _).div_const M).ennreal_ofReal
    have hm_r : Measurable (fun r => D.K r (Real.exp s) * h r) :=
      (D.measurable.comp (measurable_id.prodMk measurable_const)).mul hh_m
    rw [hμ_eq, integral_map Real.measurable_exp.aemeasurable hm_r.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne s] with t hts
    have hker := hD.kernel t s hts
    dsimp only [TailsAndChart.fields] at hker
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx1p t) _).le hM_pos.le),
      hker, hM_eq, Real.rpow_add_one (hx1p t).ne']
    field_simp [hM_pos.ne', (hx1p t).ne', (hx2p s).ne']

/-- **Discharge of `Global.Path.variation` (`P * Q * D.second ≤ 1`)** for any fiber extremizer
(abstracted over `D : Global.RadialData` + `TailsAndChart.RadialLaw` so kernel stays instant!). -/
theorem extremal_fiber_second_variation {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hext : E.extremal (optimizerOfFields E x))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    E.P * E.Q * D.second ≤ 1 := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := D.probμ; have := D.probν; have := D.atomμ; have := D.atomν
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hPp : E.P * E.p = E.P + 1 := by unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']; ring
  have hQr : E.Q * E.r = E.Q + 1 := by unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']; ring
  obtain ⟨_, hEtot_pos, _, hunit, hf_nn, hpair_eq, hpair_pos, hEL1, hEL2⟩ := optimizerOfFields_props E hx
  obtain ⟨hlift_μ, hlift_ν⟩ := radialLaw_lift_integral E hx D hD hM_eq
  obtain ⟨hpot_k, _⟩ := radialLaw_potential_action E hx D hD hM_eq
  set U := (physicalPairOfFields E x).1
  set V := (physicalPairOfFields E x).2
  set E_tot := ∫ z : Space n, U z ^ (E.P + 1)
  set f := optimizerOfFields E x
  refine MorseCompactness.radialData_second_variation D hP0 hQ0 ?_
  have hrow := Riesz.row_unit D.law D.reprC
  refine MorseCompactness.second_variation_centered_bound hp1 hr1 hrow ?_
  intro h k B hB hh_cen hk_cen hbh hbk
  -- Construct strictly bounded measurable representatives `h', k'` on `ℝ`
  let h0 : ℝ → ℝ := (Lp.aestronglyMeasurable h).mk h
  let k0 : ℝ → ℝ := (Lp.aestronglyMeasurable k).mk k
  let h' : ℝ → ℝ := fun r => max (-B) (min B (h0 r))
  let k' : ℝ → ℝ := fun s => max (-B) (min B (k0 s))
  have hh'_m : Measurable h' :=
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable h).measurable_mk)
  have hk'_m : Measurable k' :=
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable k).measurable_mk)
  have hh'_bd : ∀ r, |h' r| ≤ B := fun r => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hk'_bd : ∀ s, |k' s| ≤ B := fun s => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hh'_ae : (h : ℝ → ℝ) =ᵐ[D.μ] h' := by
    filter_upwards [(Lp.aestronglyMeasurable h).ae_eq_mk, hbh] with r hr hbr
    dsimp only [h', h0]
    rw [← hr, min_eq_right (abs_le.mp hbr).2, max_eq_right (abs_le.mp hbr).1]
  have hk'_ae : (k : ℝ → ℝ) =ᵐ[D.ν] k' := by
    filter_upwards [(Lp.aestronglyMeasurable k).ae_eq_mk, hbk] with s hs hbs
    dsimp only [k', k0]
    rw [← hs, min_eq_right (abs_le.mp hbs).2, max_eq_right (abs_le.mp hbs).1]
  have hh'_cen : (∫ r, h' r ∂D.μ) = 0 := (integral_congr_ae hh'_ae.symm).trans hh_cen
  have hk'_cen : (∫ s, k' s ∂D.ν) = 0 := (integral_congr_ae hk'_ae.symm).trans hk_cen
  -- Lift `h', k'` to radial functions on `Space n`
  let H : Space n → ℝ := fun y => h' ‖y‖
  let K : Space n → ℝ := fun z => k' ‖z‖
  have hH_m : Measurable H := hh'_m.comp measurable_norm
  have hK_m : Measurable K := hk'_m.comp measurable_norm
  have hU_nn : ∀ y, 0 ≤ U y := fun y => (physicalPairOfFields_nonneg E hx y).1
  have hV_nn : ∀ z, 0 ≤ V z := fun z => (physicalPairOfFields_nonneg E hx z).2
  have hf1_pow : ∀ y, f.1 y ^ E.p = E_tot⁻¹ * U y ^ (E.P + 1) := fun y => by
    change (E_tot ^ (-(1 / E.p)) * U y ^ E.P) ^ E.p = _
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn y) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hU_nn y), hPp,
      show -(1 / E.p) * E.p = -1 by field_simp [(zero_lt_one.trans hp1).ne'], Real.rpow_neg_one]
  have hf2_pow : ∀ z, f.2 z ^ E.r = E_tot⁻¹ * V z ^ (E.Q + 1) := fun z => by
    change (E_tot ^ (-(1 / E.r)) * V z ^ E.Q) ^ E.r = _
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hV_nn z), hQr,
      show -(1 / E.r) * E.r = -1 by field_simp [(zero_lt_one.trans hr1).ne'], Real.rpow_neg_one]
  have hH_cen : (∫ y : Space n, H y * f.1 y ^ E.p) = 0 := by
    simp_rw [hf1_pow, show ∀ y, H y * (E_tot⁻¹ * U y ^ (E.P + 1)) = E_tot⁻¹ * (h' ‖y‖ * U y ^ (E.P + 1)) by intro y; ring]
    rw [integral_const_mul, hlift_μ h' hh'_m, hh'_cen, mul_zero, mul_zero]
  have hK_cen : (∫ z : Space n, K z * f.2 z ^ E.r) = 0 := by
    simp_rw [hf2_pow, show ∀ z, K z * (E_tot⁻¹ * V z ^ (E.Q + 1)) = E_tot⁻¹ * (k' ‖z‖ * V z ^ (E.Q + 1)) by intro z; ring]
    rw [integral_const_mul, hlift_ν k' hk'_m, hk'_cen, mul_zero, mul_zero]
  -- Identify `E.pairing (f.1 * H, f.2 * K) / E.pairing f = ⟪h, D.C k⟫`!
  have hJ_eq : E.pairing (fun y => f.1 y * H y, fun z => f.2 z * K z) / E.pairing f = ⟪h, D.C k⟫ := by
    have hpot_scale : ∀ y : Space n, y ≠ 0 →
        E.potential E.β E.γ (fun z => f.2 z * K z) y =
          E_tot ^ (-(1 / E.r)) * (U y * ∫ s, D.K ‖y‖ s * k' s ∂D.ν) := fun y hy => by
      have hlin : E.potential E.β E.γ (fun z => f.2 z * K z) y =
          E_tot ^ (-(1 / E.r)) * E.potential E.β E.γ (fun z => V z ^ E.Q * k' ‖z‖) y := by
        unfold Exponents.potential
        have hrew : (fun z => riesz ((n : ℝ) - E.α) y z * ‖z‖ ^ (-E.γ) * (f.2 z * K z)) =
            fun z => E_tot ^ (-(1 / E.r)) * (riesz ((n : ℝ) - E.α) y z * ‖z‖ ^ (-E.γ) * (V z ^ E.Q * k' ‖z‖)) := by
          ext z; dsimp only [f, optimizerOfFields, K, V, E_tot]; ring
        rw [hrew, integral_const_mul]; ring
      rw [hlin, ← hpot_k k' hk'_m ⟨B, hk'_bd⟩ y hy, mul_div_cancel₀ _ ((solves_of_fiber E hx).2.1.pos y hy).ne']
    have hCk_ae : (D.C k : ℝ → ℝ) =ᵐ[D.μ] fun r => ∫ s, D.K r s * k' s ∂D.ν := by
      filter_upwards [D.reprC k] with r ⟨_, heq_r⟩
      rw [heq_r]
      exact integral_congr_ae (hk'_ae.mono fun s hs => by dsimp only; rw [hs])
    have hpair_val : E.pairing (fun y => f.1 y * H y, fun z => f.2 z * K z) =
        E.pairing f * ⟪h, D.C k⟫ := by
      unfold Exponents.pairing
      have hEpow : E_tot ^ (-(1 / E.p)) * E_tot ^ (-(1 / E.r)) = E_tot ^ (-(1 / E.p) - 1 / E.r) := by
        rw [sub_eq_add_neg, Real.rpow_add hEtot_pos]
      have hae : (fun y : Space n => (f.1 y * H y) * E.potential E.β E.γ (fun z => f.2 z * K z) y) =ᵐ[volume]
          fun y => (E_tot ^ (-(1 / E.p) - 1 / E.r)) *
            ((fun r => h' r * ∫ s, D.K r s * k' s ∂D.ν) ‖y‖ * U y ^ (E.P + 1)) := by
        filter_upwards [volume.ae_ne (0 : Space n)] with y hy
        rw [hpot_scale y hy]
        change (E_tot ^ (-(1 / E.p)) * U y ^ E.P * h' ‖y‖) *
          (E_tot ^ (-(1 / E.r)) * (U y * ∫ s, D.K ‖y‖ s * k' s ∂D.ν)) = _
        rw [Real.rpow_add_one ((solves_of_fiber E hx).2.1.pos y hy).ne']
        calc (E_tot ^ (-(1 / E.p)) * U y ^ E.P * h' ‖y‖) *
              (E_tot ^ (-(1 / E.r)) * (U y * ∫ s, D.K ‖y‖ s * k' s ∂D.ν))
            = (E_tot ^ (-(1 / E.p)) * E_tot ^ (-(1 / E.r))) *
              ((h' ‖y‖ * ∫ s, D.K ‖y‖ s * k' s ∂D.ν) * (U y ^ E.P * U y)) := by ring
          _ = E_tot ^ (-(1 / E.p) - 1 / E.r) *
              ((h' ‖y‖ * ∫ s, D.K ‖y‖ s * k' s ∂D.ν) * (U y ^ E.P * U y)) := by rw [hEpow]
      have hker_m : Measurable (fun r => ∫ s, D.K r s * k' s ∂D.ν) :=
        ((D.measurable.mul (hk'_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
      rw [integral_congr_ae hae, integral_const_mul,
        hlift_μ (fun r => h' r * ∫ s, D.K r s * k' s ∂D.ν) (hh'_m.mul hker_m),
        ← mul_assoc, ← Real.rpow_add_one hEtot_pos.ne',
        show -(1 / E.p) - 1 / E.r + 1 = 1 - 1 / E.p - 1 / E.r by ring]
      change E_tot ^ (1 - 1 / E.p - 1 / E.r) * _ = E.pairing f * _
      rw [← hpair_eq]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh'_ae, hCk_ae] with r hr hck
      rw [RCLike.inner_apply, conj_trivial, hr, hck, mul_comm]
    rw [hpair_val, mul_div_cancel_left₀ _ hpair_pos.ne']
  -- Apply `second_variation_bounded`!
  have hquad := MorseCompactness.second_variation_bounded hp1 hr1 hB hh'_m.aestronglyMeasurable
    hk'_m.aestronglyMeasurable (ae_of_all _ hh'_bd) (ae_of_all _ hk'_bd) hh'_cen hk'_cen
    (Jhk := ⟪h, D.C k⟫) (fun ε hε hεB => by
      have hvar := MorseCompactness.extremal_multiplicative_variation E hext hpair_pos hEL1 hEL2
        (pairing_bilin_of_memLp E hunit.1 hunit.2.1)
        (fun b hb => pairing_adjoint E hunit.1 hb) hB hH_m.aestronglyMeasurable hK_m.aestronglyMeasurable
        (ae_of_all _ fun y => hh'_bd ‖y‖) (ae_of_all _ fun z => hk'_bd ‖z‖) hH_cen hK_cen ε hε hεB
      rw [hJ_eq] at hvar
      refine hvar.trans_eq ?_
      congr 2
      · have hrew : (fun y : Space n => (1 + ε * H y) ^ E.p * f.1 y ^ E.p) =
            fun y => E_tot⁻¹ * ((fun r => (1 + ε * h' r) ^ E.p) ‖y‖ * U y ^ (E.P + 1)) := by
          ext y; rw [hf1_pow y]; ring
        rw [hrew, integral_const_mul,
          hlift_μ (fun r => (1 + ε * h' r) ^ E.p) ((measurable_const.add (measurable_const.mul hh'_m)).pow_const _),
          ← mul_assoc, inv_mul_cancel₀ hEtot_pos.ne', one_mul]
      · have hrew : (fun z : Space n => (1 + ε * K z) ^ E.r * f.2 z ^ E.r) =
            fun z => E_tot⁻¹ * ((fun s => (1 + ε * k' s) ^ E.r) ‖z‖ * V z ^ (E.Q + 1)) := by
          ext z; rw [hf2_pow z]; ring
        rw [hrew, integral_const_mul,
          hlift_ν (fun s => (1 + ε * k' s) ^ E.r) ((measurable_const.add (measurable_const.mul hk'_m)).pow_const _),
          ← mul_assoc, inv_mul_cancel₀ hEtot_pos.ne', one_mul])
  refine hquad.trans_eq ?_
  rw [Riesz.sq_norm h, Riesz.sq_norm k,
    integral_congr_ae (hh'_ae.symm.mono fun r hr => congrArg (· ^ 2) hr),
    integral_congr_ae (hk'_ae.symm.mono fun s hs => congrArg (· ^ 2) hs)]

/-- **Discharge of `Global.Path.scale`:** every fiber point admits a nonzero dilation eigenmode
`d = (E.P * E.Q) • D.C ((D.C†) d)` (via Track 06 `RadialLaw.scale` + Track 07 `dilation_mode_not_ae_zero`). -/
theorem fiber_dilation_eigen {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    ∃ d : Riesz.L2 D.μ, d ≠ 0 ∧ d = (E.P * E.Q) • D.C ((D.C†) d) := by
  have hid := Riesz.steinWeiss E.admissible
  obtain ⟨k₁, k₂⟩ := cylOfExponents_kernels E
  obtain ⟨hreg1, hreg2, hlog1, hlog2, hint1, _, hM_pos, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨d, hd_ae, hd_eig⟩ := hD.scale k₁ k₂ hid.P_pos hid.Q_pos hreg1 hreg2 hlog1 hlog2 hx.1.1
  refine ⟨d, ?_, hd_eig⟩
  intro hd0
  have hzero_μ : (d : ℝ → ℝ) =ᵐ[D.μ] 0 := by
    rw [hd0]; exact Lp.coeFn_zero ℝ 2 D.μ
  have hμ_eq : D.μ = Measure.map Real.exp
      (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1)))) := by
    rw [hD.left, hM_eq]; rfl
  have hzero_map : (d : ℝ → ℝ) =ᵐ[Measure.map Real.exp
      (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1))))] 0 :=
    (congrArg (fun ν => (d : ℝ → ℝ) =ᵐ[ν] 0) hμ_eq).mp hzero_μ
  have hmp : Measure.QuasiMeasurePreserving Real.exp
      (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1))))
      (Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1))))) :=
    ⟨Real.measurable_exp, Measure.AbsolutelyContinuous.rfl⟩
  have hzero_wd : ∀ᵐ t ∂(volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1)))),
      d (Real.exp t) = 0 := hmp.ae hzero_map
  have hzero_vol : ∀ᵐ t ∂volume, d (Real.exp t) = 0 := by
    have hmeas_wd : Measurable (fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / ∫ s, x.1 s ^ (E.P + 1))) :=
      ((x.1.continuous.measurable.pow_const _).div_const _).ennreal_ofReal
    rw [ae_withDensity_iff hmeas_wd] at hzero_wd
    filter_upwards [hzero_wd] with t ht
    exact ht (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (hx.2.1.pos t) _) hM_pos)).ne'
  have hderiv_zero : ∀ᵐ t ∂volume, deriv x.1 t / x.1 t = 0 := by
    filter_upwards [hd_ae, hzero_vol] with t h1 h2
    exact h1.symm.trans h2
  obtain ⟨M_log, hM_log_nn, hM_log⟩ := hlog1
  exact MorseCompactness.dilation_mode_not_ae_zero (u := x.1) (u' := deriv x.1) (P := E.P) (M := M_log)
    hM_log_nn hx.2.1.pos (fun t => (hreg1.diff t).hasDerivAt)
    (fun t => by simpa only [Real.norm_eq_abs] using hM_log t)
    hint1 hderiv_zero

/-- **Unconditional Discharge of `Global.Path.halfLine`** along `pathCylinder e` across the ENTIRE
range `1 < P * Q` (INCLUDING sublinear `min(P, Q) < 1`!) directly via Track 06
`TailsAndChart.subcritical_halfLine` + Phase 2A `HlsLean.ChartEstimates.of_path` — **ZERO**
residual structure hypotheses! -/
noncomputable def path_halfLine {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s)) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    let pq := fun s : Segment => (pathExponents e s).P * (pathExponents e s).Q
    let radial := pathRadial e ho hdec_all
    ∀ s, ∀ x ∈ sol s, pq s * (radial s x).second = 1 → pq s * (radial s x).third < 1 →
      Secant.Chart sol s x := by
  intro sol pq radial
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  have hP_pos : ∀ i : Segment, 0 < (pathCylinder e i.1).P := fun i => by
    change 0 < pathP e i.1
    rw [← pathExponents_P e i]; exact (Riesz.steinWeiss (pathExponents e i).admissible).P_pos
  have hQ_pos : ∀ i : Segment, 0 < (pathCylinder e i.1).Q := fun i => by
    change 0 < pathQ e i.1
    rw [← pathExponents_Q e i]; exact (Riesz.steinWeiss (pathExponents e i).admissible).Q_pos
  have hPQ : ∀ i : Segment, 1 < (pathCylinder e i.1).P * (pathCylinder e i.1).Q := fun i => by
    change 1 < pathP e i.1 * pathQ e i.1
    rw [← pathExponents_P e i, ← pathExponents_Q e i]; exact (pathExponents e i).product
  have hchart := TailsAndChart.subcritical_halfLine (H := ℝ) (e := SecantSpectrum.standardPole n)
    (pathCylinder e) Subtype.val (fun _ => (n : ℝ) - e.α) radial he continuous_subtype_val
    (fun i => pathA_pos e i.2) (fun i => pathB_pos e i.2)
    (fun i => ⟨hP_pos i, hQ_pos i, hPQ i⟩)
    (pathCylinder_continuous_params e).1 (pathCylinder_continuous_params e).2.1
    (pathCylinder_continuous_params e).2.2.1 (pathCylinder_continuous_params e).2.2.2
    (fun _ => hl) continuous_const (fun _ _ _ => rfl) (fun _ => hln)
    (fun i x hx _ _ => by
      have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e i)) := by
        rwa [cylOfExponents_pathExponents e i]
      refine ⟨?_⟩
      dsimp only [radial]
      rw [pathRadial_matches e ho hdec_all i x hx, ← cylOfExponents_pathExponents e i]
      exact radialLaw_of_fiber (pathExponents e i) ho hx_cyl (hdec_all i x hx_cyl))
    (fun i x hx _ _ =>
      HlsLean.ChartEstimates.of_path he hl hln
        (pathCylinder_contDiffAt e i).1 (pathCylinder_contDiffAt e i).2.1
        (pathCylinder_contDiffAt e i).2.2.1 (pathCylinder_contDiffAt e i).2.2.2
        (pathA_pos e i.2) (pathB_pos e i.2) (hP_pos i) (hQ_pos i) (hPQ i)
        (Eventually.of_forall fun t => pathA_add_pathB e t)
        (Eventually.of_forall fun _ _ _ => rfl) hx)
  intro s x hx h2 h3
  have hpq_eq : (pathCylinder e s.1).P * (pathCylinder e s.1).Q = pq s := by
    dsimp only [pq]; rw [pathExponents_P e s, pathExponents_Q e s]; rfl
  exact hchart s x hx (by rwa [hpq_eq]) (by rwa [hpq_eq])

/-- **Complete `Global.Path TailsAndChart.Fields` assembly** along `pathCylinder e` (all 8 fields
discharged unconditionally from `e : Exponents n`, `e.α ≤ 2`, and `∀ s, FiberDecreasing (pathExponents e s)`!). -/
noncomputable def canonicalPath {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s)) :
    Global.Path TailsAndChart.Fields where
  sol := fun s => TailsAndChart.fiber (pathCylinder e s.1)
  opt := fun s => {x ∈ TailsAndChart.fiber (pathCylinder e s.1) |
    (pathExponents e s).extremal (optimizerOfFields (pathExponents e s) x)}
  pq := fun s => (pathExponents e s).P * (pathExponents e s).Q
  radial := pathRadial e ho hdec_all
  hyperbola := fun s => (pathExponents e s).product
  attained := fun s => by
    obtain ⟨x, hx, hext⟩ := exists_extremal_fiber (pathExponents e s)
    exact ⟨x, by rw [← cylOfExponents_pathExponents e s]; exact hx, hext⟩
  euler := fun _ _ hx => hx.1
  variation := fun s x hx => by
    have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rw [cylOfExponents_pathExponents e s]; exact hx.1
    rw [pathRadial_matches e ho hdec_all s x hx.1]
    exact extremal_fiber_second_variation (pathExponents e s) hx_cyl hx.2
      (radialOfFiber (pathExponents e s) ho hx_cyl (hdec_all s x hx_cyl))
      (radialLaw_of_fiber (pathExponents e s) ho hx_cyl (hdec_all s x hx_cyl)) rfl
  scale := fun s x hx => by
    have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    rw [pathRadial_matches e ho hdec_all s x hx]
    exact fiber_dilation_eigen (pathExponents e s) hx_cyl
      (radialOfFiber (pathExponents e s) ho hx_cyl (hdec_all s x hx_cyl))
      (radialLaw_of_fiber (pathExponents e s) ho hx_cyl (hdec_all s x hx_cyl)) rfl
  compact := path_compact_of_decreasing e ho hdec_all (pathRadial e ho hdec_all) (pathRadial_matches e ho hdec_all)
  halfLine := path_halfLine e ho hdec_all
  continuity := fun s x hx =>
    (path_continuity_and_second e ho hdec_all (pathRadial e ho hdec_all) (pathRadial_matches e ho hdec_all) s x hx).1

/-- Exact fiber identification between `cylOfExponents E` and Track 08's
`(SecantSpectrum.standardData E hp hq ho).system` (their lag kernels agree everywhere off `0`). -/
theorem fiber_cylOfExponents_eq_standardData {n : ℕ} (E : Exponents n)
    (hp : 1 ≤ E.P) (hq : 1 ≤ E.Q) (ho : E.α ≤ 2) :
    TailsAndChart.fiber (cylOfExponents E) =
      TailsAndChart.fiber (SecantSpectrum.standardData E hp hq ho).system := by
  let d := SecantSpectrum.standardData E hp hq ho
  have hG_eq : ∀ t : ℝ, t ≠ 0 → d.system.G t = (cylOfExponents E).G t := fun t ht => by
    have hAB : (SecantSpectrum.standardParameters E hp hq).A + (SecantSpectrum.standardParameters E hp hq).B =
        (n : ℝ) - E.α := (Riesz.steinWeiss E.admissible).sumAB
    cases n with
    | zero => have h := E.admissible.dim; norm_num at h
    | succ k =>
      cases k with
      | zero =>
        have h1 := d.sphericalLag d.geometry d.angular t ht
        change d.G t = MovingPlanes.sphericalLag (((1 : ℕ) : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole 1) t
        rw [h1, hAB]; rfl
      | succ m =>
        have h1 := d.sphericalLag d.geometry d.angular t ht
        change d.G t = MovingPlanes.sphericalLag (((m + 2 : ℕ) : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole (m + 2)) t
        rw [h1, hAB]; rfl
  have hG_ae : d.system.G =ᵐ[volume] (cylOfExponents E).G :=
    (volume.ae_ne (0 : ℝ)).mono hG_eq
  have hT_eq : ∀ Z : TailsAndChart.Raw, TailsAndChart.T (cylOfExponents E) 0 Z = TailsAndChart.T d.system 0 Z := fun Z => by
    refine Prod.ext (funext fun t => ?_) (funext fun y => ?_)
    · simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv]
      exact integral_congr_ae (hG_ae.symm.mono fun z hz => by dsimp only; rw [hz]; rfl)
    · simp only [TailsAndChart.T, TailsAndChart.convRev]
      exact integral_congr_ae (hG_ae.symm.mono fun z hz => by dsimp only; rw [hz]; rfl)
  ext x
  change TailsAndChart.physicalSolution (cylOfExponents E) (TailsAndChart.fields x) ↔
    TailsAndChart.physicalSolution d.system (TailsAndChart.fields x)
  simp only [TailsAndChart.physicalSolution, TailsAndChart.centered, hT_eq]
  rfl

/-- **100% Zero-Hypothesis Weighted Continuation Path (`0 < e.β + e.γ, e.α ≤ 2`, ALL `1 < P * Q`,
INCLUDING `min(P, Q) < 1`!)** -/
noncomputable def weightedPath {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    Global.Path TailsAndChart.Fields :=
  canonicalPath e ho (fun s => fiberDecreasing_of_weighted (pathExponents e s) (pathExponents_weighted e hw s))

/-- **100% Zero-Hypothesis Weighted Conformal Anchor (`Global.Anchor (weightedPath e ho hw)`):**
discharged directly via Track 08 `SecantSpectrum.weightedAnchor`! -/
noncomputable def weightedPathAnchor {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    Global.Anchor (weightedPath e ho hw) :=
  SecantSpectrum.weightedAnchor (pathExponents e 0)
    (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho
    (pathExponents_weighted e hw 0) (fun x hx =>
      (fiber_cylOfExponents_eq_standardData (pathExponents e 0)
        (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho).subset
        (by rw [cylOfExponents_pathExponents e 0]; exact hx.1))

/-- **Unweighted Continuation Path (`e.β = 0, e.γ = 0, e.α ≤ 2`, ALL `1 < P * Q`, INCLUDING `min(P, Q) < 1`!):**
parametrized solely by `UnweightedCentering` (Phase 2B). -/
noncomputable def unweightedPath {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hβ : e.β = 0) (hγ : e.γ = 0)
    (hcen_all : ∀ s : Segment, UnweightedCentering (pathExponents e s)) :
    Global.Path TailsAndChart.Fields :=
  canonicalPath e ho (fun s =>
    fiberDecreasing_of_unweightedCentering (pathExponents e s)
      (pathExponents_unweighted e hβ hγ s).1 (pathExponents_unweighted e hβ hγ s).2 (hcen_all s))

/-- **Unweighted Conformal Anchor (`Global.Anchor (unweightedPath e ho hβ hγ hcen_all)`):**
discharged directly via Track 08 `SecantSpectrum.anchorOfCylinder`! -/
noncomputable def unweightedPathAnchor {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hβ : e.β = 0) (hγ : e.γ = 0)
    (hcen_all : ∀ s : Segment, UnweightedCentering (pathExponents e s)) :
    Global.Anchor (unweightedPath e ho hβ hγ hcen_all) :=
  SecantSpectrum.anchorOfCylinder (pathExponents e 0)
    (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho
    (fun x hx =>
      (fiber_cylOfExponents_eq_standardData (pathExponents e 0)
        (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho).subset
        (by rw [cylOfExponents_pathExponents e 0]; exact hx.1))
    (fun x hx =>
      (fiberDecreasing_of_unweightedCentering (pathExponents e 0)
        (pathExponents_unweighted e hβ hγ 0).1 (pathExponents_unweighted e hβ hγ 0).2 (hcen_all 0) x
        (by rw [cylOfExponents_pathExponents e 0]; exact hx.1)).2.antitoneOn)

/-- **TIER 2 MAIN THEOREM 1 (100% Zero-Hypothesis Unconditional Global Weighted Uniqueness,
INCLUDING sublinear `min(P, Q) < 1`!):**
for EVERY admissible `e : Global.Exponents n` with `0 < e.β + e.γ` and `e.α ≤ 2` (with **NO**
assumption `1 ≤ e.P` or `1 ≤ e.Q`, and **ZERO** residual structure hypotheses!), the normalized
Morse-index-1 fiber and the extremizer fiber along `weightedPath e ho hw` are the SAME singleton
at every `s ∈ [0, 1]` (in particular at the target `s = 1`, where `pathExponents e 1 = e`) with
exact Morse-1 spectral gap `e.P * e.Q * third < 1`! -/
theorem unconditional_global_weighted_uniqueness {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) (s : Segment) :
    let B := weightedPath e ho hw
    (∀ z ∈ B.sol s, (B.radial s z).third < (B.radial s z).second ∧
      (B.radial s z).second < 1) ∧
    ∃ x, B.morse s = {x} ∧ B.opt s = {x} ∧
      B.pq s * (B.radial s x).second = 1 ∧ B.pq s * (B.radial s x).third < 1 :=
  Global.global_hls_uniqueness (weightedPath e ho hw) (weightedPathAnchor e ho hw) s

/-- **TIER 2 MAIN THEOREM 2 (Global Unweighted HLS Uniqueness for ALL `e.α ≤ 2`, INCLUDING
sublinear `min(P, Q) < 1`!):**
taking solely `UnweightedCentering` (Phase 2B) — **ZERO** `ChartEstimates` or other structures! -/
theorem global_hls_uniqueness_of_centering {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hβ : e.β = 0) (hγ : e.γ = 0)
    (hcen_all : ∀ s : Segment, UnweightedCentering (pathExponents e s)) (s : Segment) :
    let B := unweightedPath e ho hβ hγ hcen_all
    (∀ z ∈ B.sol s, (B.radial s z).third < (B.radial s z).second ∧
      (B.radial s z).second < 1) ∧
    ∃ x, B.morse s = {x} ∧ B.opt s = {x} ∧
      B.pq s * (B.radial s x).second = 1 ∧ B.pq s * (B.radial s x).third < 1 :=
  Global.global_hls_uniqueness (unweightedPath e ho hβ hγ hcen_all)
    (unweightedPathAnchor e ho hβ hγ hcen_all) s

/-! ### Universal Zero-Weight-Hypothesis Continuation (`Path` + `Anchor` + `global_hls_uniqueness`)
and Intrinsic Physical `Representatives` + `physical_uniqueness` -/

/-- **Unconditional strict radial monotonicity of every cylindrical fiber element** for ALL
admissible `E : Global.Exponents n` (weighted OR unweighted, superlinear OR sublinear
`min(P, Q) < 1`), supplied directly by Phase 2F (`HlsLean.SublinearChart.fiber_decreasing`). -/
theorem fiberDecreasing_unconditional {n : ℕ} (E : Exponents n) :
    FiberDecreasing E :=
  HlsLean.SublinearChart.fiber_decreasing E

/-- **100% Universal Zero-Hypothesis Continuation Path** for EVERY admissible
`e : Global.Exponents n` with `e.α ≤ 2` (weighted **OR** unweighted, superlinear **OR** sublinear
`min(P, Q) < 1`, **ZERO** residual structure hypotheses!). -/
noncomputable def unconditionalPath {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    Global.Path TailsAndChart.Fields :=
  canonicalPath e ho (fun s => fiberDecreasing_unconditional (pathExponents e s))

/-- **100% Universal Zero-Hypothesis Conformal Anchor** (`Global.Anchor (unconditionalPath e ho)`)
for EVERY admissible `e : Global.Exponents n` with `e.α ≤ 2` (weighted **OR** unweighted!). -/
noncomputable def unconditionalPathAnchor {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    Global.Anchor (unconditionalPath e ho) :=
  SecantSpectrum.anchorOfCylinder (pathExponents e 0)
    (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho
    (fun x hx =>
      (fiber_cylOfExponents_eq_standardData (pathExponents e 0)
        (pathExponents_zero_ge_one e).1 (pathExponents_zero_ge_one e).2 ho).subset
        (by rw [cylOfExponents_pathExponents e 0]; exact hx.1))
    (fun x hx =>
      (fiberDecreasing_unconditional (pathExponents e 0) x
        (by rw [cylOfExponents_pathExponents e 0]; exact hx.1)).2.antitoneOn)

/-- **TIER 2 FLAGSHIP THEOREM A (100% ZERO-HYPOTHESIS UNCONDITIONAL GLOBAL HLS & STEIN–WEISS
UNIQUENESS ACROSS THE ENTIRE CRITICAL HYPERBOLA `e.α ≤ 2`, INCLUDING `min(P, Q) < 1` AND
`e.β = e.γ = 0`!):**
for EVERY admissible `e : Global.Exponents n` with `e.α ≤ 2` (NO weight condition, NO `1 ≤ P, Q`,
NO chart/centering structures!), the normalized Morse-index-1 fiber and the extremizer fiber along
`unconditionalPath e ho` are the SAME singleton at every `s ∈ [0, 1]` (in particular at the target
`s = 1`, where `pathExponents e 1 = e`) with strict Morse-1 spectral gap `e.P * e.Q * third < 1`! -/
theorem unconditional_global_hls_uniqueness {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (s : Segment) :
    let B := unconditionalPath e ho
    (∀ z ∈ B.sol s, (B.radial s z).third < (B.radial s z).second ∧
      (B.radial s z).second < 1) ∧
    ∃ x, B.morse s = {x} ∧ B.opt s = {x} ∧
      B.pq s * (B.radial s x).second = 1 ∧ B.pq s * (B.radial s x).third < 1 :=
  Global.global_hls_uniqueness (unconditionalPath e ho) (unconditionalPathAnchor e ho) s

/-- Intrinsic physical-space radial Morse-index-1 condition on a pair `u : Pair n`: `u` has a center
`x₀` (fixed at `0` when `0 < e.β + e.γ`) about which `u.1` is antipodally symmetric and the radial
second variation is nonnegative on every bounded measurable centered radial test `h ‖· - x₀‖`. -/
def HasRadialMorseOne {n : ℕ} (e : Exponents n) (u : Pair n) : Prop :=
  ∃ x₀ : Space n, (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ y : Space n, u.1 (y + x₀) = u.1 (-y + x₀)) ∧
    ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y - x₀‖ * u.1 y ^ (e.P + 1)) = 0 →
      e.P * e.Q *
        (∫ z : Space n,
          (e.potential e.γ e.β (fun y => u.1 y ^ e.P * h ‖y - x₀‖) z / u.2 z) ^ 2 *
            u.2 z ^ (e.Q + 1)) ≤
      ∫ y : Space n, h ‖y - x₀‖ ^ 2 * u.1 y ^ (e.P + 1)

/-- Uniqueness of the center of antipodal symmetry for a regular strictly radially decreasing function. -/
lemma center_unique_of_radialStrict {n : ℕ} {u₁ U : Space n → ℝ} {x₀ x₁ : Space n}
    (hae : (fun y => u₁ (y + x₁)) =ᵐ[volume] U)
    (hU : MovingPlanes.Regular U) (hUr : MovingPlanes.RadialStrict U)
    (hsym : ∀ᵐ y : Space n, u₁ (y + x₀) = u₁ (-y + x₀)) :
    x₀ = x₁ := by
  by_contra hne
  set d := x₀ - x₁
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have h1 : (fun y : Space n => u₁ ((y + d) + x₁)) =ᵐ[volume] (fun y => U (y + d)) :=
    (measurePreserving_add_right volume d).quasiMeasurePreserving.ae_eq_comp hae
  have hneg_add : Measure.QuasiMeasurePreserving (fun y : Space n => -y + d) volume volume :=
    ((measurePreserving_add_right volume d).comp (Measure.measurePreserving_neg volume)).quasiMeasurePreserving
  have h2 : (fun y : Space n => u₁ ((-y + d) + x₁)) =ᵐ[volume] (fun y => U (-y + d)) :=
    hneg_add.ae_eq_comp hae
  have hU_ae : ∀ᵐ y : Space n, U (y + d) = U (-y + d) := by
    filter_upwards [hsym, h1, h2] with y hy h1y h2y
    have ha1 : (y + d) + x₁ = y + x₀ := by dsimp only [d]; abel
    have ha2 : (-y + d) + x₁ = -y + x₀ := by dsimp only [d]; abel
    rw [← h1y, ← h2y, ha1, ha2, hy]
  let y₀ : Space n := (1 / 2 : ℝ) • d
  have hy1 : y₀ + d = (3 / 2 : ℝ) • d := by
    calc (1 / 2 : ℝ) • d + d = (1 / 2 : ℝ) • d + (1 : ℝ) • d := by rw [one_smul]
      _ = ((1 / 2 : ℝ) + 1) • d := (add_smul _ _ _).symm
      _ = (3 / 2 : ℝ) • d := by norm_num
  have hy2 : -y₀ + d = (1 / 2 : ℝ) • d := by
    calc -((1 / 2 : ℝ) • d) + d = (-(1 / 2 : ℝ)) • d + (1 : ℝ) • d := by rw [neg_smul, one_smul]
      _ = (-(1 / 2 : ℝ) + 1) • d := (add_smul _ _ _).symm
      _ = (1 / 2 : ℝ) • d := by norm_num
  have hy1_ne : y₀ + d ≠ 0 := by rw [hy1]; exact smul_ne_zero (by norm_num) hd
  have hy2_ne : -y₀ + d ≠ 0 := by rw [hy2]; exact smul_ne_zero (by norm_num) hd
  have hnorm_lt : ‖-y₀ + d‖ < ‖y₀ + d‖ := by
    rw [hy1, hy2, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_pos_iff.mpr hd]
  have hU_lt : U (y₀ + d) < U (-y₀ + d) := hUr.2 (-y₀ + d) (y₀ + d) hy2_ne hnorm_lt
  have hcont1 : ContinuousAt (fun y : Space n => U (y + d)) y₀ :=
    ContinuousAt.comp (g := U) (f := fun y : Space n => y + d) (hU.cont (y₀ + d) hy1_ne)
      (continuous_id.add continuous_const).continuousAt
  have hcont2 : ContinuousAt (fun y : Space n => U (-y + d)) y₀ :=
    ContinuousAt.comp (g := U) (f := fun y : Space n => -y + d) (hU.cont (-y₀ + d) hy2_ne)
      (continuous_neg.add continuous_const).continuousAt
  have hev : ∀ᶠ y in 𝓝 y₀, 0 < U (-y + d) - U (y + d) :=
    (hcont2.sub hcont1).eventually (lt_mem_nhds (sub_pos.mpr hU_lt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let _ : (ae (volume.restrict (Metric.ball y₀ δ))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (Metric.measure_ball_pos volume y₀ hδ).ne')
  obtain ⟨y, hy_ball, hy_eq⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae hU_ae : ∀ᵐ y ∂volume.restrict (Metric.ball y₀ δ), U (y + d) = U (-y + d))).exists
  have hpos := hball (Metric.mem_ball.mp hy_ball)
  linarith

/-- Scale- and translation-invariance of the radial second-variation inequality from an arbitrary
pair `u` in the `(E.a, E.b)`-orbit of `physicalPairOfFields E z` back to `z` at center `0`. -/
private lemma hasRadialMorseOne_of_fiber_scale {n : ℕ} (E : Exponents n) {z : TailsAndChart.Fields}
    (hx : z ∈ TailsAndChart.fiber (cylOfExponents E)) {u : Pair n} {ρ : ℝ} (hρ : 0 < ρ)
    {x₁ : Space n} (hx₁ : 0 < E.β + E.γ → x₁ = 0)
    (hu1 : ∀ᵐ y : Space n, u.1 y = ρ ^ E.a * (physicalPairOfFields E z).1 (ρ • (y - x₁)))
    (hu2 : ∀ᵐ y : Space n, u.2 y = ρ ^ E.b * (physicalPairOfFields E z).2 (ρ • (y - x₁)))
    (hmorse : ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y - x₁‖ * u.1 y ^ (E.P + 1)) = 0 →
      E.P * E.Q *
        (∫ w : Space n,
          (E.potential E.γ E.β (fun y => u.1 y ^ E.P * h ‖y - x₁‖) w / u.2 w) ^ 2 *
            u.2 w ^ (E.Q + 1)) ≤
      ∫ y : Space n, h ‖y - x₁‖ ^ 2 * u.1 y ^ (E.P + 1)) :
    ∀ h_z : ℝ → ℝ, Measurable h_z → (∃ B : ℝ, ∀ r, |h_z r| ≤ B) →
      (∫ y : Space n, h_z ‖y‖ * (physicalPairOfFields E z).1 y ^ (E.P + 1)) = 0 →
      E.P * E.Q *
        (∫ w : Space n,
          (E.potential E.γ E.β (fun y => (physicalPairOfFields E z).1 y ^ E.P * h_z ‖y‖) w /
            (physicalPairOfFields E z).2 w) ^ 2 *
            (physicalPairOfFields E z).2 w ^ (E.Q + 1)) ≤
      ∫ y : Space n, h_z ‖y‖ ^ 2 * (physicalPairOfFields E z).1 y ^ (E.P + 1) := by
  intro h_z hh_z_m ⟨B, hB⟩ hcen_z
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  set U_z := (physicalPairOfFields E z).1
  set V_z := (physicalPairOfFields E z).2
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hβγ_zero : x₁ ≠ 0 → E.β = 0 ∧ E.γ = 0 := fun hne => by
    have hle : E.β + E.γ ≤ 0 := le_of_not_gt fun hpos => hne (hx₁ hpos)
    exact ⟨by linarith [E.admissible.left, E.admissible.right],
           by linarith [E.admissible.left, E.admissible.right]⟩
  have hscale_U : ∀ g : ℝ → ℝ,
      (∫ y : Space n, g (ρ * ‖y - x₁‖) * u.1 y ^ (E.P + 1)) =
        ∫ w : Space n, g ‖w‖ * U_z w ^ (E.P + 1) := fun g => by
    have hae : (fun y : Space n => g (ρ * ‖y - x₁‖) * u.1 y ^ (E.P + 1)) =ᵐ[volume]
        fun y => ρ ^ (n : ℝ) * (g ‖ρ • (y - x₁)‖ * U_z (ρ • (y - x₁)) ^ (E.P + 1)) := by
      filter_upwards [hu1] with y hy
      rw [hy, Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (physicalPairOfFields_nonneg E hx _).1,
        ← Real.rpow_mul hρ.le, haP1, norm_smul, Real.norm_of_nonneg hρ.le]
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sub_right_eq_self (fun y => g ‖ρ • y‖ * U_z (ρ • y) ^ (E.P + 1)) x₁,
      Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume (fun w => g ‖w‖ * U_z w ^ (E.P + 1)) ρ,
      hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
  let h : ℝ → ℝ := fun r => h_z (ρ * r)
  have hh_m : Measurable h := hh_z_m.comp (measurable_const.mul measurable_id)
  have hh_cen : (∫ y : Space n, h ‖y - x₁‖ * u.1 y ^ (E.P + 1)) = 0 :=
    (hscale_U h_z).trans hcen_z
  have hRHS_eq : (∫ y : Space n, h ‖y - x₁‖ ^ 2 * u.1 y ^ (E.P + 1)) =
      ∫ y : Space n, h_z ‖y‖ ^ 2 * U_z y ^ (E.P + 1) :=
    hscale_U (fun r => h_z r ^ 2)
  have hpot_scale : ∀ w : Space n, w ≠ x₁ →
      E.potential E.γ E.β (fun y => u.1 y ^ E.P * h ‖y - x₁‖) w =
        ρ ^ E.b * E.potential E.γ E.β (fun y => U_z y ^ E.P * h_z ‖y‖) (ρ • (w - x₁)) := fun w hw => by
    have hwt_w : ‖w‖ ^ (-E.γ) = ρ ^ E.γ * ‖ρ • (w - x₁)‖ ^ (-E.γ) := by
      by_cases hx0 : x₁ = 0
      · subst hx0
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _),
          ← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
      · obtain ⟨_, hγ0⟩ := hβγ_zero hx0
        simp [hγ0]
    have hwt_y : ∀ y : Space n, y ≠ x₁ → ‖y‖ ^ (-E.β) = ρ ^ E.β * ‖ρ • (y - x₁)‖ ^ (-E.β) := fun y _ => by
      by_cases hx0 : x₁ = 0
      · subst hx0
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _),
          ← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
      · obtain ⟨hβ0, _⟩ := hβγ_zero hx0
        simp [hβ0]
    have hriesz : ∀ y : Space n,
        riesz ((n : ℝ) - E.α) w y =
          ρ ^ ((n : ℝ) - E.α) * riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) (ρ • (y - x₁)) := fun y => by
      unfold riesz
      have hsub : ρ • (w - x₁) - ρ • (y - x₁) = ρ • (w - y) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _),
        ← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, one_mul]
    unfold Exponents.potential
    have hae_y : (fun y : Space n => riesz ((n : ℝ) - E.α) w y * ‖y‖ ^ (-E.β) * (u.1 y ^ E.P * h ‖y - x₁‖)) =ᵐ[volume]
        fun y => ρ ^ (((n : ℝ) - E.α) + E.β + E.a * E.P) *
          (riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) (ρ • (y - x₁)) * ‖ρ • (y - x₁)‖ ^ (-E.β) *
            (U_z (ρ • (y - x₁)) ^ E.P * h_z ‖ρ • (y - x₁)‖)) := by
      filter_upwards [hu1, volume.ae_ne x₁] with y hy hyx
      rw [hy, hriesz y, hwt_y y hyx,
        Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (physicalPairOfFields_nonneg E hx _).1,
        ← Real.rpow_mul hρ.le, norm_smul, Real.norm_of_nonneg hρ.le]
      dsimp only [h]
      rw [Real.rpow_add hρ, Real.rpow_add hρ]
      ring
    rw [hwt_w, integral_congr_ae hae_y, integral_const_mul,
      integral_sub_right_eq_self (fun y => riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) (ρ • y) *
        ‖ρ • y‖ ^ (-E.β) * (U_z (ρ • y) ^ E.P * h_z ‖ρ • y‖)) x₁,
      Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
        (fun y => riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) y * ‖y‖ ^ (-E.β) * (U_z y ^ E.P * h_z ‖y‖)) ρ,
      hdim, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_neg hρ.le]
    have hexp : E.γ + (-(n : ℝ) + ((n : ℝ) - E.α + E.β + E.a * E.P)) = E.b := by
      have hsum : E.a + E.b = (n : ℝ) - E.α + E.β + E.γ := hid.sum
      linarith
    calc ρ ^ E.γ * ‖ρ • (w - x₁)‖ ^ (-E.γ) *
          (ρ ^ ((n : ℝ) - E.α + E.β + E.a * E.P) *
            (ρ ^ (-(n : ℝ)) * ∫ y, riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) y * ‖y‖ ^ (-E.β) * (U_z y ^ E.P * h_z ‖y‖)))
        = (ρ ^ E.γ * (ρ ^ (-(n : ℝ)) * ρ ^ ((n : ℝ) - E.α + E.β + E.a * E.P))) *
          (‖ρ • (w - x₁)‖ ^ (-E.γ) * ∫ y, riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) y * ‖y‖ ^ (-E.β) * (U_z y ^ E.P * h_z ‖y‖)) := by ring
      _ = ρ ^ E.b * (‖ρ • (w - x₁)‖ ^ (-E.γ) * ∫ y, riesz ((n : ℝ) - E.α) (ρ • (w - x₁)) y * ‖y‖ ^ (-E.β) * (U_z y ^ E.P * h_z ‖y‖)) := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, hexp]
  have hLHS_eq : (∫ w : Space n,
        (E.potential E.γ E.β (fun y => u.1 y ^ E.P * h ‖y - x₁‖) w / u.2 w) ^ 2 * u.2 w ^ (E.Q + 1)) =
      ∫ w : Space n,
        (E.potential E.γ E.β (fun y => U_z y ^ E.P * h_z ‖y‖) w / V_z w) ^ 2 * V_z w ^ (E.Q + 1) := by
    have hae_w : (fun w : Space n =>
          (E.potential E.γ E.β (fun y => u.1 y ^ E.P * h ‖y - x₁‖) w / u.2 w) ^ 2 * u.2 w ^ (E.Q + 1)) =ᵐ[volume]
        fun w => ρ ^ (n : ℝ) *
          ((E.potential E.γ E.β (fun y => U_z y ^ E.P * h_z ‖y‖) (ρ • (w - x₁)) / V_z (ρ • (w - x₁))) ^ 2 *
            V_z (ρ • (w - x₁)) ^ (E.Q + 1)) := by
      filter_upwards [hu2, volume.ae_ne x₁] with w hw hwx
      rw [hpot_scale w hwx, hw, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hρ _).ne',
        Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (physicalPairOfFields_nonneg E hx _).2,
        ← Real.rpow_mul hρ.le, hbQ1]
      ring
    rw [integral_congr_ae hae_w, integral_const_mul,
      integral_sub_right_eq_self (fun w =>
        (E.potential E.γ E.β (fun y => U_z y ^ E.P * h_z ‖y‖) (ρ • w) / V_z (ρ • w)) ^ 2 *
          V_z (ρ • w) ^ (E.Q + 1)) x₁,
      Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume (fun w =>
        (E.potential E.γ E.β (fun y => U_z y ^ E.P * h_z ‖y‖) w / V_z w) ^ 2 * V_z w ^ (E.Q + 1)) ρ,
      hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
  rw [← hLHS_eq, ← hRHS_eq]
  exact hmorse h hh_m ⟨B, fun r => hB (ρ * r)⟩ hh_cen

/-- Exact `L²` identification of all three integrals in `HasRadialMorseOne` with `D.μ`, `D.ν`,
and `‖(D.C†) h_L2‖²` for any bounded measurable `h` at a fiber point `z`. -/
private lemma radialLaw_second_integral_eq {n : ℕ} (E : Exponents n) {z : TailsAndChart.Fields}
    (hx : z ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields z))
    (hM_eq : hD.M = ∫ t, z.1 t ^ (E.P + 1))
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B) :
    let _ := D.probμ
    let _ := D.probν
    let U := (physicalPairOfFields E z).1
    let V := (physicalPairOfFields E z).2
    let E_tot := ∫ y : Space n, U y ^ (E.P + 1)
    let h_L2 : Riesz.L2 D.μ :=
      (MemLp.of_bound hh_m.aestronglyMeasurable B (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r)).toLp h
    (∫ y : Space n, h ‖y‖ * U y ^ (E.P + 1)) = E_tot * ∫ r, (h_L2 : ℝ → ℝ) r ∂D.μ ∧
    (∫ y : Space n, h ‖y‖ ^ 2 * U y ^ (E.P + 1)) = E_tot * ‖h_L2‖ ^ 2 ∧
    (∫ w : Space n,
      (E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) w / V w) ^ 2 * V w ^ (E.Q + 1)) =
      E_tot * ‖(D.C†) h_L2‖ ^ 2 := by
  intro _ _ U V E_tot h_L2
  let _ := D.probμ
  let _ := D.probν
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hlift_μ, hlift_ν⟩ := radialLaw_lift_integral E hx D hD hM_eq
  obtain ⟨_, hpot_h⟩ := radialLaw_potential_action E hx D hD hM_eq
  have hh_ae : (h_L2 : ℝ → ℝ) =ᵐ[D.μ] h :=
    (MemLp.of_bound hh_m.aestronglyMeasurable B (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r)).coeFn_toLp
  refine ⟨?_, ?_, ?_⟩
  · rw [hlift_μ h hh_m, integral_congr_ae hh_ae.symm]
  · rw [hlift_μ (fun r => h r ^ 2) (hh_m.pow_const 2), Riesz.sq_norm h_L2,
      integral_congr_ae (hh_ae.symm.mono fun r hr => congrArg (· ^ 2) hr)]
  · let g : ℝ → ℝ := fun s => ∫ r, D.K r s * h r ∂D.μ
    have hg_m : Measurable g :=
      (((D.measurable.comp measurable_swap).mul (hh_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
    have hae_w : (fun w : Space n =>
          (E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) w / V w) ^ 2 * V w ^ (E.Q + 1)) =ᵐ[volume]
        fun w => (fun s => g s ^ 2) ‖w‖ * V w ^ (E.Q + 1) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with w hw
      rw [hpot_h h hh_m ⟨B, hB⟩ w hw]
    rw [integral_congr_ae hae_w, hlift_ν (fun s => g s ^ 2) (hg_m.pow_const 2), Riesz.sq_norm ((D.C†) h_L2)]
    congr 1
    have hadj := TailsAndChart.adjoint_probability D h_L2
    refine integral_congr_ae ?_
    filter_upwards [hadj] with s ⟨_, hs⟩
    have hs_eq : ((D.C†) h_L2 : ℝ → ℝ) s = g s :=
      hs.trans (integral_congr_ae (hh_ae.mono fun r hr => by dsimp only [Function.swap]; rw [hr]))
    rw [hs_eq]

/-- Forward implication (`liftSol`): `E.P * E.Q * D.second ≤ 1` implies `HasRadialMorseOne` for
`physicalPairOfFields E z`. -/
theorem hasRadialMorseOne_of_radialLaw_second {n : ℕ} (E : Exponents n) {z : TailsAndChart.Fields}
    (hx : z ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields z))
    (hM_eq : hD.M = ∫ t, z.1 t ^ (E.P + 1))
    (hsec : E.P * E.Q * D.second ≤ 1) :
    HasRadialMorseOne E (physicalPairOfFields E z) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props E hx
  refine ⟨0, fun _ => rfl, ae_of_all _ fun y => ?_, fun h hh_m ⟨B, hB⟩ hcen => ?_⟩
  · simp only [add_zero, physicalPairOfFields, norm_neg]
  · simp only [sub_zero] at hcen ⊢
    obtain ⟨h1, h2, h3⟩ := radialLaw_second_integral_eq E hx D hD hM_eq hh_m hB
    set h_L2 : Riesz.L2 D.μ :=
      (MemLp.of_bound hh_m.aestronglyMeasurable B (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r)).toLp h
    have hh_cen : Riesz.Centered h_L2 := by
      unfold Riesz.Centered
      rw [h1] at hcen
      exact (mul_eq_zero.mp hcen).resolve_left hEtot_pos.ne'
    have htr := Riesz.transfer_norm D.law D.reprC hh_cen
    have hnw : ‖Riesz.Dop D.μ h_L2‖ = ‖h_L2‖ := by
      have := (Riesz.lift_centered (Riesz.Dop D.μ h_L2)).2
      rw [Riesz.Dop_inverse hh_cen] at this
      exact this.symm
    have hle : ‖(D.C†) h_L2‖ ≤ ‖D.T‖ * ‖h_L2‖ := by
      calc ‖(D.C†) h_L2‖ = ‖(D.T†) (Riesz.Dop D.μ h_L2)‖ := htr.symm
        _ ≤ ‖D.T†‖ * ‖Riesz.Dop D.μ h_L2‖ := (D.T†).le_opNorm _
        _ = ‖D.T‖ * ‖h_L2‖ := by rw [LinearIsometryEquiv.norm_map, hnw]
    have hsq : ‖(D.C†) h_L2‖ ^ 2 ≤ D.second * ‖h_L2‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      simpa only [mul_pow, Global.RadialData.second] using this
    have hPQ_pos : 0 < E.P * E.Q := mul_pos (Riesz.steinWeiss E.admissible).P_pos (Riesz.steinWeiss E.admissible).Q_pos
    have hbound : E.P * E.Q * ‖(D.C†) h_L2‖ ^ 2 ≤ ‖h_L2‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq hPQ_pos.le).trans
        (by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) hsec)
    rw [h3, h2]
    calc E.P * E.Q * ((∫ y : Space n, (physicalPairOfFields E z).1 y ^ (E.P + 1)) * ‖(D.C†) h_L2‖ ^ 2)
        = (∫ y : Space n, (physicalPairOfFields E z).1 y ^ (E.P + 1)) * (E.P * E.Q * ‖(D.C†) h_L2‖ ^ 2) := by ring
      _ ≤ (∫ y : Space n, (physicalPairOfFields E z).1 y ^ (E.P + 1)) * ‖h_L2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbound hEtot_pos.le

/-- Backward implication (`centerSol`): the physical radial second-variation inequality at center `0`
on `physicalPairOfFields E z` implies `E.P * E.Q * D.second ≤ 1` (by bounded centered `L²` density). -/
theorem radialLaw_second_le_of_hasRadialMorseOne {n : ℕ} (E : Exponents n) {z : TailsAndChart.Fields}
    (hx : z ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields z))
    (hM_eq : hD.M = ∫ t, z.1 t ^ (E.P + 1))
    (hmorse : ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y‖ * (physicalPairOfFields E z).1 y ^ (E.P + 1)) = 0 →
      E.P * E.Q *
        (∫ w : Space n,
          (E.potential E.γ E.β (fun y => (physicalPairOfFields E z).1 y ^ E.P * h ‖y‖) w /
            (physicalPairOfFields E z).2 w) ^ 2 *
            (physicalPairOfFields E z).2 w ^ (E.Q + 1)) ≤
      ∫ y : Space n, h ‖y‖ ^ 2 * (physicalPairOfFields E z).1 y ^ (E.P + 1)) :
    E.P * E.Q * D.second ≤ 1 := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hid := Riesz.steinWeiss E.admissible
  obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props E hx
  refine MorseCompactness.radialData_second_variation D hid.P_pos hid.Q_pos fun f hf => ?_
  obtain ⟨seq, B, hseq, htend⟩ := MorseCompactness.exists_bounded_centered_approx f hf
  have hstep : ∀ k : ℕ, E.P * E.Q * ‖(D.C†) (seq k)‖ ^ 2 ≤ ‖seq k‖ ^ 2 := fun k => by
    obtain ⟨hBk, hcen_k, hbd_k⟩ := hseq k
    let f0 : ℝ → ℝ := (Lp.aestronglyMeasurable (seq k)).mk (seq k)
    let h' : ℝ → ℝ := fun r => max (-B k) (min (B k) (f0 r))
    have hh'_m : Measurable h' :=
      measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable (seq k)).measurable_mk)
    have hh'_bd : ∀ r, |h' r| ≤ B k := fun r =>
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hh'_ae : (seq k : ℝ → ℝ) =ᵐ[D.μ] h' := by
      filter_upwards [(Lp.aestronglyMeasurable (seq k)).ae_eq_mk, hbd_k] with r hr hbr
      dsimp only [h', f0]
      rw [← hr, min_eq_right (abs_le.mp hbr).2, max_eq_right (abs_le.mp hbr).1]
    obtain ⟨h1, h2, h3⟩ := radialLaw_second_integral_eq E hx D hD hM_eq hh'_m hh'_bd
    set h_L2 : Riesz.L2 D.μ :=
      (MemLp.of_bound hh'_m.aestronglyMeasurable (B k)
        (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hh'_bd r)).toLp h'
    have hL2_eq : h_L2 = seq k :=
      Lp.ext ((MemLp.of_bound hh'_m.aestronglyMeasurable (B k)
        (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hh'_bd r)).coeFn_toLp.trans hh'_ae.symm)
    rw [hL2_eq] at h1 h2 h3
    have hphys := hmorse h' hh'_m ⟨B k, hh'_bd⟩ (by rw [h1, hcen_k, mul_zero])
    rw [h3, h2] at hphys
    have hphys' : (∫ y : Space n, (physicalPairOfFields E z).1 y ^ (E.P + 1)) * (E.P * E.Q * ‖(D.C†) (seq k)‖ ^ 2) ≤
        (∫ y : Space n, (physicalPairOfFields E z).1 y ^ (E.P + 1)) * ‖seq k‖ ^ 2 := by
      linarith
    exact le_of_mul_le_mul_left hphys' hEtot_pos
  have hlhs : Tendsto (fun k => E.P * E.Q * ‖(D.C†) (seq k)‖ ^ 2) atTop (𝓝 (E.P * E.Q * ‖(D.C†) f‖ ^ 2)) :=
    ((((D.C†).continuous.tendsto f).comp htend).norm.pow 2).const_mul _
  have hrhs : Tendsto (fun k => ‖seq k‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := htend.norm.pow 2
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)

/-- Centering and median-normalizing any regular radially-strict solution `(U, V)` centered at `x₁`
into a point `z ∈ TailsAndChart.fiber (cylOfExponents E)` with exact dilation scale `ρ > 0`. -/
theorem center_solves_to_fiber {n : ℕ} (E : Exponents n) {u : Pair n} (hu : E.solves u)
    {x₁ : Space n} {U V : Space n → ℝ}
    (hU_ae : (fun y => u.1 (y + x₁)) =ᵐ[volume] U)
    (hV_ae : (fun y => u.2 (y + x₁)) =ᵐ[volume] V)
    (hRegU : MovingPlanes.Regular U) (hRegV : MovingPlanes.Regular V)
    (hrow1 : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U V)
    (hrow2 : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V U)
    (hUr : MovingPlanes.RadialStrict U) (hVr : MovingPlanes.RadialStrict V) :
    ∃ z ∈ TailsAndChart.fiber (cylOfExponents E), ∃ ρ > (0 : ℝ),
      (∀ᵐ y : Space n, u.1 y = ρ ^ E.a * (physicalPairOfFields E z).1 (ρ • (y - x₁))) ∧
      (∀ᵐ y : Space n, u.2 y = ρ ^ E.b * (physicalPairOfFields E z).2 (ρ • (y - x₁))) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hA0 : 0 < E.a - E.β := hid.A_pos
  have hB0 : 0 < E.b - E.γ := hid.B_pos
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  have hmemU : MemLp U (ENNReal.ofReal (E.P + 1)) volume :=
    (hu.2.1.comp_measurePreserving (measurePreserving_add_right volume x₁)).ae_eq hU_ae
  have hmemV : MemLp V (ENNReal.ofReal (E.Q + 1)) volume :=
    (hu.2.2.1.comp_measurePreserving (measurePreserving_add_right volume x₁)).ae_eq hV_ae
  obtain ⟨hpfU, hpfV⟩ := MovingPlanes.profiles_of_radial E he hRegU hRegV hrow1 hrow2 hUr hVr hmemU hmemV
  obtain ⟨u₀, hu₀⟩ := hpfU.2.2.2.1
  obtain ⟨v₀, hv₀⟩ := hpfV.2.2.2.1
  have hu₀_pos : ∀ t, 0 < u₀ t := fun t => by rw [hu₀]; exact hpfU.1 t
  have hv₀_pos : ∀ t, 0 < v₀ t := fun t => by rw [hv₀]; exact hpfV.1 t
  have hint_u₀ : Integrable (fun t => u₀ t ^ (E.P + 1)) volume := by
    simpa only [hu₀] using hpfU.2.2.2.2.2.2.2.1 (E.P + 1) (by linarith)
  have hrr1 := (MovingPlanes.radial_row (a := E.a) (b := E.b) (Q := E.Q) he hl hln hA0 hB0
    E.admissible.right hQ0 hAB (by linear_combination hbQ1.symm) hRegU hRegV hVr hrow1).2
  have hrr2 := (MovingPlanes.radial_row (a := E.b) (b := E.a) (Q := E.P) he hl hln hB0 hA0
    E.admissible.left hP0 (by linarith) (by linear_combination haP1.symm) hRegV hRegU hUr hrow2).2
  have heq1 : ∀ t, u₀ t = ∫ z, (cylOfExponents E).G z * v₀ (t - z) ^ E.Q := fun t => by
    have h1 := congrFun hrr1 t
    rw [← hu₀] at h1
    dsimp only [MovingPlanes.lag] at h1
    simp_rw [← hv₀] at h1
    rw [h1, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * v₀ (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]; rfl
  have heq2 : ∀ y, v₀ y = ∫ z, (cylOfExponents E).G z * u₀ (y + z) ^ E.P := fun y => by
    have h2 := congrFun hrr2 y
    rw [← hv₀] at h2
    dsimp only [MovingPlanes.lag] at h2
    simp_rw [← hu₀] at h2
    have hrev_int : (∫ t, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
          (SecantSpectrum.standardPole n) (y - t) * u₀ t ^ E.P) =
        ∫ t, (cylOfExponents E).G (t - y) * u₀ t ^ E.P := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      congr 1
      have hrev := sphericalLag_rev ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n) (y - t)
      simpa only [TailsAndChart.rev, neg_sub, cylOfExponents] using hrev.symm
    rw [h2, hrev_int, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * u₀ (y + z) ^ E.P) y]
    simp_rw [add_sub_cancel]
  obtain ⟨h, hz_mem⟩ := exists_shift_mem_fiber E hu₀_pos hv₀_pos heq1 heq2 hint_u₀
  let z : TailsAndChart.Fields := (shiftC0 h u₀, shiftC0 h v₀)
  have hphys1 : ∀ y : Space n, y ≠ 0 → (physicalPairOfFields E (u₀, v₀)).1 y = U y := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [hu₀]
    unfold MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [Real.exp_log hny, ← mul_assoc, Real.rpow_def_of_pos hny, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    have h0 : Real.log ‖y‖ * -E.β + -((E.a - E.β) * Real.log ‖y‖) + E.a * Real.log ‖y‖ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
    exact hUr.1 (by rw [norm_smul, Real.norm_of_nonneg hny.le, he, mul_one])
  have hphys2 : ∀ y : Space n, y ≠ 0 → (physicalPairOfFields E (u₀, v₀)).2 y = V y := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [hv₀]
    unfold MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [Real.exp_log hny, ← mul_assoc, Real.rpow_def_of_pos hny, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    have h0 : Real.log ‖y‖ * -E.γ + -((E.b - E.γ) * Real.log ‖y‖) + E.b * Real.log ‖y‖ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
    exact hVr.1 (by rw [norm_smul, Real.norm_of_nonneg hny.le, he, mul_one])
  have hu1_shift : u.1 =ᵐ[volume] fun y => U (y - x₁) := by
    have := (measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae_eq_comp hU_ae
    filter_upwards [this] with y hy
    simpa only [Function.comp_apply, sub_add_cancel] using hy
  have hu2_shift : u.2 =ᵐ[volume] fun y => V (y - x₁) := by
    have := (measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae_eq_comp hV_ae
    filter_upwards [this] with y hy
    simpa only [Function.comp_apply, sub_add_cancel] using hy
  refine ⟨z, hz_mem, Real.exp (-h), Real.exp_pos (-h), ?_, ?_⟩
  · have hsh := (physicalPairOfFields_shift E h u₀ v₀).1
    filter_upwards [hu1_shift, volume.ae_ne x₁] with y hy hne
    have hne' : Real.exp (-h) • (y - x₁) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hne)
    have hstep := hsh (Real.exp (-h) • (y - x₁)) hne'
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, hphys1 _ (sub_ne_zero.mpr hne)] at hstep
    have hcan : Real.exp (-h) ^ E.a * Real.exp h ^ E.a = 1 := by
      rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
    have hmul := congrArg (Real.exp (-h) ^ E.a * ·) hstep
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hy.trans hmul.symm
  · have hsh := (physicalPairOfFields_shift E h u₀ v₀).2
    filter_upwards [hu2_shift, volume.ae_ne x₁] with y hy hne
    have hne' : Real.exp (-h) • (y - x₁) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hne)
    have hstep := hsh (Real.exp (-h) • (y - x₁)) hne'
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, hphys2 _ (sub_ne_zero.mpr hne)] at hstep
    have hcan : Real.exp (-h) ^ E.b * Real.exp h ^ E.b = 1 := by
      rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
    have hmul := congrArg (Real.exp (-h) ^ E.b * ·) hstep
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hy.trans hmul.symm

private lemma unconditionalPath_radial_one {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    {z : TailsAndChart.Fields} (hz : z ∈ (unconditionalPath e ho).sol 1) :
    ∃ hD : TailsAndChart.RadialLaw ((unconditionalPath e ho).radial 1 z) (cylOfExponents e) (TailsAndChart.fields z),
      hD.M = ∫ t, z.1 t ^ (e.P + 1) := by
  have hz_cyl : z ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e 1)) := by
    rw [cylOfExponents_pathExponents e 1]; exact hz
  have hD_eq : (unconditionalPath e ho).radial 1 z =
      radialOfFiber (pathExponents e 1) ho hz_cyl (fiberDecreasing_unconditional _ z hz_cyl) :=
    pathRadial_matches e ho (fun s => fiberDecreasing_unconditional (pathExponents e s)) 1 z hz
  rw [hD_eq]
  have haux : ∀ (E : Exponents n) (hE : E = e) (hoE : E.α ≤ 2)
      (hzE : z ∈ TailsAndChart.fiber (cylOfExponents E)),
      ∃ hD : TailsAndChart.RadialLaw (radialOfFiber E hoE hzE (fiberDecreasing_unconditional E z hzE))
        (cylOfExponents e) (TailsAndChart.fields z),
        hD.M = ∫ t, z.1 t ^ (e.P + 1) := by
    rintro E rfl hoE hzE
    exact ⟨radialLaw_of_fiber E hoE hzE (fiberDecreasing_unconditional E z hzE), rfl⟩
  exact haux (pathExponents e 1) (pathExponents_one e) ho hz_cyl

/-- **Complete `Global.Representatives` constructor** for `unconditionalPath e ho` and intrinsic
`HasRadialMorseOne e`, given a single-point centering/regularity witness at the target `e`. -/
noncomputable def canonicalRepresentatives {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hcen : ∀ u : Pair n, e.solves u →
      ∃ x₁ : Space n, ∃ U V : Space n → ℝ,
        (0 < e.β + e.γ → x₁ = 0) ∧
        (fun y => u.1 (y + x₁)) =ᵐ[volume] U ∧
        (fun y => u.2 (y + x₁)) =ᵐ[volume] V ∧
        MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
        MovingPlanes.Row ((n : ℝ) - e.α) e.β e.γ e.Q U V ∧
        MovingPlanes.Row ((n : ℝ) - e.α) e.γ e.β e.P V U ∧
        MovingPlanes.RadialStrict U ∧ MovingPlanes.RadialStrict V) :
    Global.Representatives e (unconditionalPath e ho) (HasRadialMorseOne e) where
  solution := physicalPairOfFields e
  optimizer := optimizerOfFields e
  parameter := by
    change (pathExponents e 1).P * (pathExponents e 1).Q = e.P * e.Q
    rw [pathExponents_one e]
  liftSol := fun z hz => by
    have hz1 : z ∈ TailsAndChart.fiber (cylOfExponents e) := by
      have h1 : z ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e 1)) := by
        rw [cylOfExponents_pathExponents e 1]; exact hz.1
      rwa [pathExponents_one e] at h1
    refine ⟨(solves_of_fiber e hz1).1, ?_⟩
    obtain ⟨hD, hM⟩ := unconditionalPath_radial_one e ho hz.1
    have hsec : e.P * e.Q * ((unconditionalPath e ho).radial 1 z).second ≤ 1 := by
      have h1 : (pathExponents e 1).P * (pathExponents e 1).Q * ((unconditionalPath e ho).radial 1 z).second ≤ 1 := hz.2.le
      rwa [pathExponents_one e] at h1
    exact hasRadialMorseOne_of_radialLaw_second e hz1 ((unconditionalPath e ho).radial 1 z) hD hM hsec
  liftOpt := fun z hz => by
    have h2 : (pathExponents e 1).extremal (optimizerOfFields (pathExponents e 1) z) := hz.2
    simpa only [pathExponents_one e] using h2
  centerSol := fun u hu hmorse => by
    obtain ⟨x₁, U, V, hx₁, hU_ae, hV_ae, hRegU, hRegV, hrow1, hrow2, hUr, hVr⟩ := hcen u hu
    obtain ⟨z, hz_e, ρ, hρ, hu1, hu2⟩ := center_solves_to_fiber e hu hU_ae hV_ae hRegU hRegV hrow1 hrow2 hUr hVr
    obtain ⟨x₀, _, hsym, hm_ineq⟩ := hmorse
    have hx_eq : x₀ = x₁ := center_unique_of_radialStrict hU_ae hRegU hUr hsym
    subst hx_eq
    have hz_sol : z ∈ (unconditionalPath e ho).sol 1 := by
      change z ∈ TailsAndChart.fiber (pathCylinder e (1 : Segment).1)
      rw [← cylOfExponents_pathExponents e 1, pathExponents_one e]
      exact hz_e
    obtain ⟨hD, hM⟩ := unconditionalPath_radial_one e ho hz_sol
    have hsec_e : e.P * e.Q * ((unconditionalPath e ho).radial 1 z).second ≤ 1 :=
      radialLaw_second_le_of_hasRadialMorseOne e hz_e ((unconditionalPath e ho).radial 1 z) hD hM
        (hasRadialMorseOne_of_fiber_scale e hz_e hρ hx₁ hu1 hu2 hm_ineq)
    have hsec1 : (unconditionalPath e ho).pq 1 * ((unconditionalPath e ho).radial 1 z).second ≤ 1 := by
      change (pathExponents e 1).P * (pathExponents e 1).Q * ((unconditionalPath e ho).radial 1 z).second ≤ 1
      rwa [pathExponents_one e]
    have hthird_lt : (unconditionalPath e ho).pq 1 * ((unconditionalPath e ho).radial 1 z).third < 1 :=
      (mul_lt_mul_of_pos_left ((unconditionalPath e ho).radial 1 z).gap.1
        (zero_lt_one.trans ((unconditionalPath e ho).hyperbola 1))).trans_le hsec1
    have hm_eq : (unconditionalPath e ho).pq 1 * ((unconditionalPath e ho).radial 1 z).second = 1 :=
      ((unconditionalPath e ho).dilation 1 z hz_sol).resolve_right hthird_lt.not_ge
    exact ⟨z, ⟨hz_sol, hm_eq⟩, ρ, hρ, x₀, hx₁, hu1, hu2⟩
  centerOpt := fun f hf => by
    have hEL := extremal_to_solves_unconditional e hf
    set Cf := e.pairing f
    set Ef := Cf ^ (-(n : ℝ) / (e.α - e.β - e.γ))
    let u_f : Pair n :=
      (fun y => Ef ^ (1 / (e.P + 1)) * f.1 y ^ (e.p - 1),
       fun z => Ef ^ (1 / (e.Q + 1)) * f.2 z ^ (e.r - 1))
    obtain ⟨x₁, U, V, hx₁, hU_ae, hV_ae, hRegU, hRegV, hrow1, hrow2, hUr, hVr⟩ := hcen u_f hEL.1
    obtain ⟨z, hz_e, ρ, hρ, hu1, hu2⟩ := center_solves_to_fiber e hEL.1 hU_ae hV_ae hRegU hRegV hrow1 hrow2 hUr hVr
    have horb_u : e.orbit e.a e.b (physicalPairOfFields e z) u_f := ⟨ρ, hρ, x₁, hx₁, hu1, hu2⟩
    obtain ⟨hext_z, horb_f⟩ := optimizerOfFields_extremal_and_orbit_of_solves_orbit e hz_e hf horb_u
    have hz_sol : z ∈ TailsAndChart.fiber (pathCylinder e (1 : Segment).1) := by
      rw [← cylOfExponents_pathExponents e 1, pathExponents_one e]; exact hz_e
    refine ⟨z, ⟨hz_sol, ?_⟩, horb_f⟩
    simpa only [pathExponents_one e] using hext_z

/-- **100% Zero-Hypothesis Weighted `Global.Representatives`** for EVERY admissible
`e : Global.Exponents n` with `0 < e.β + e.γ` and `e.α ≤ 2` (INCLUDING `min(P, Q) < 1`!). -/
noncomputable def weightedRepresentatives {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    Global.Representatives e (unconditionalPath e ho) (HasRadialMorseOne e) :=
  canonicalRepresentatives e ho fun u hu => by
    obtain ⟨U, V, hU_ae, hV_ae, hrow1, hrow2, hPU, hPV⟩ := MovingPlanes.weighted_solutions e hw hu
    exact ⟨0, U, V, fun _ => rfl, by simpa only [add_zero] using hU_ae, by simpa only [add_zero] using hV_ae,
      hPU.1, hPV.1, hrow1, hrow2, hPU.2.1, hPV.2.1⟩

/-- **Unweighted `Global.Representatives`** for EVERY admissible `e : Global.Exponents n` with
`e.β = 0, e.γ = 0, e.α ≤ 2` (INCLUDING `min(P, Q) < 1`!), taking solely single-point
`UnweightedCentering e` (Phase 2B). -/
noncomputable def unweightedRepresentatives {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hβ : e.β = 0) (hγ : e.γ = 0) (hcen : UnweightedCentering e) :
    Global.Representatives e (unconditionalPath e ho) (HasRadialMorseOne e) :=
  canonicalRepresentatives e ho fun u hu => by
    obtain ⟨x₀, U, V, hU_ae, hV_ae, hRegU, hRegV, hrow1, hrow2, hUr, hVr⟩ := hcen hu
    refine ⟨x₀, U, V, fun hw => absurd (by linarith : ¬ 0 < e.β + e.γ) (not_not.mpr hw),
      hU_ae, hV_ae, hRegU, hRegV, ?_, ?_, hUr, hVr⟩
    · simpa only [hβ, hγ] using hrow1
    · simpa only [hβ, hγ] using hrow2

/-- **TIER 2 FLAGSHIP THEOREM B (100% ZERO-HYPOTHESIS UNCONDITIONAL WEIGHTED PHYSICAL UNIQUENESS
FOR ALL `0 < e.β + e.γ`, `e.α ≤ 2`, INCLUDING SUBLINEAR `min(P, Q) < 1`!):**
for EVERY admissible weighted `e : Global.Exponents n` with `e.α ≤ 2` (NO `1 ≤ e.P`, NO `1 ≤ e.Q`,
ZERO residual structure hypotheses!), there is a unique normalized representative `x` such that:
1. `physicalPairOfFields e x` solves the Euler–Lagrange system and has `HasRadialMorseOne e`;
2. `optimizerOfFields e x` is an extremizer of the sharp Stein–Weiss inequality;
3. `e.P * e.Q * second = 1` and `e.P * e.Q * third < 1` (strict Morse-1 spectral gap);
4. EVERY positive finite-energy solution with `HasRadialMorseOne e` lies in its common dilation orbit;
5. EVERY extremizer of the sharp Stein–Weiss inequality lies in its common dilation orbit! -/
theorem unconditional_weighted_physical_uniqueness {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    let B := unconditionalPath e ho
    let R := weightedRepresentatives e ho hw
    ∃ x, e.solves (R.solution x) ∧ HasRadialMorseOne e (R.solution x) ∧ e.extremal (R.optimizer x) ∧
      e.P * e.Q * (B.radial 1 x).second = 1 ∧ e.P * e.Q * (B.radial 1 x).third < 1 ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b (R.solution x) u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) (R.optimizer x) f) :=
  Global.physical_uniqueness (unconditionalPathAnchor e ho) (weightedRepresentatives e ho hw)

/-- **TIER 2 FLAGSHIP THEOREM C (PHYSICAL UNIQUENESS FOR UNWEIGHTED FRACTIONAL HLS, ALL `e.α ≤ 2`,
INCLUDING SUBLINEAR `min(P, Q) < 1`!):**
taking solely the single-point centering theorem `UnweightedCentering e` (Phase 2B) — **ZERO**
path-wide assumptions, **ZERO** `ChartEstimates` structures, **ZERO** `1 ≤ P, Q` restrictions! -/
theorem physical_uniqueness_of_centering {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hβ : e.β = 0) (hγ : e.γ = 0) (hcen : UnweightedCentering e) :
    let B := unconditionalPath e ho
    let R := unweightedRepresentatives e ho hβ hγ hcen
    ∃ x, e.solves (R.solution x) ∧ HasRadialMorseOne e (R.solution x) ∧ e.extremal (R.optimizer x) ∧
      e.P * e.Q * (B.radial 1 x).second = 1 ∧ e.P * e.Q * (B.radial 1 x).third < 1 ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b (R.solution x) u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) (R.optimizer x) f) :=
  Global.physical_uniqueness (unconditionalPathAnchor e ho) (unweightedRepresentatives e ho hβ hγ hcen)

end AssemblyAndMainTheorems

end Tier2

end HlsLean.Unconditional

/-! ## Complete Axiom Audit (Strictly Standard Lean Axioms `[propext, Classical.choice, Quot.sound]`) -/

-- Tier 1 (Zero-Hypothesis Unconditional Main Theorems)
#print axioms HlsLean.Unconditional.unconditional_stein_weiss_bound
#print axioms HlsLean.Unconditional.unconditional_lieb_existence
#print axioms HlsLean.Unconditional.unconditional_weighted_classification_and_uniqueness
#print axioms HlsLean.Unconditional.unconditional_unweighted_rearranged_uniqueness
#print axioms HlsLean.Unconditional.unconditional_small_weight_dichotomy
#print axioms HlsLean.Unconditional.unconditional_conformal_hessian_pos_def
#print axioms HlsLean.Unconditional.unconditional_fractional_lane_emden
#print axioms HlsLean.Unconditional.unconditional_fractional_lane_emden_of_exponents

-- Tier 2 (Continuation Path, Anchor, Representatives, Global & Physical Uniqueness)
#print axioms HlsLean.Unconditional.pathExponents
#print axioms HlsLean.Unconditional.pathExponents_zero_ge_one
#print axioms HlsLean.Unconditional.pathExponents_one
#print axioms HlsLean.Unconditional.solves_of_fiber
#print axioms HlsLean.Unconditional.fiberDecreasing_of_weighted
#print axioms HlsLean.Unconditional.fiberDecreasing_of_unweightedCentering
#print axioms HlsLean.Unconditional.fiberDecreasing_unconditional
#print axioms HlsLean.Unconditional.radialOfFiber
#print axioms HlsLean.Unconditional.radialLaw_of_fiber
#print axioms HlsLean.Unconditional.path_continuity_and_second
#print axioms HlsLean.Unconditional.path_compact_of_decreasing
#print axioms HlsLean.Unconditional.exists_extremal_fiber
#print axioms HlsLean.Unconditional.extremal_fiber_second_variation
#print axioms HlsLean.Unconditional.fiber_dilation_eigen
#print axioms HlsLean.Unconditional.path_halfLine
#print axioms HlsLean.Unconditional.canonicalPath
#print axioms HlsLean.Unconditional.weightedPath
#print axioms HlsLean.Unconditional.weightedPathAnchor
#print axioms HlsLean.Unconditional.unweightedPath
#print axioms HlsLean.Unconditional.unweightedPathAnchor
#print axioms HlsLean.Unconditional.unconditionalPath
#print axioms HlsLean.Unconditional.unconditionalPathAnchor
#print axioms HlsLean.Unconditional.unconditional_global_weighted_uniqueness
#print axioms HlsLean.Unconditional.global_hls_uniqueness_of_centering
#print axioms HlsLean.Unconditional.unconditional_global_hls_uniqueness
#print axioms HlsLean.Unconditional.center_solves_to_fiber
#print axioms HlsLean.Unconditional.canonicalRepresentatives
#print axioms HlsLean.Unconditional.weightedRepresentatives
#print axioms HlsLean.Unconditional.unweightedRepresentatives
#print axioms HlsLean.Unconditional.unconditional_weighted_physical_uniqueness
#print axioms HlsLean.Unconditional.physical_uniqueness_of_centering

