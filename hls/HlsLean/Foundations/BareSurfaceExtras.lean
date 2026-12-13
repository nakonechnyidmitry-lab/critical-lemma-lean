import HlsLean.Foundations.PowerSharpnessHLS
import HlsLean.Foundations.MainUpgrades
import Lean.Util.CollectAxioms

/-!
# Bare statements for power optimality, classification and the full linearized kernel

All public statements use only the vocabulary of `HlsLean.BareDefinitions` and Mathlib.
In particular, all the infima below range over actual extremizers. A radial Morse
inequality is transported along the solution orbit, so the kernel calculation applies
to the given solution in its own weighted spaces.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology RealInnerProductSpace
open HlsLean.Bare

namespace HlsLean.BareExtras

open HlsLean.BareBridge HlsLean.PowerSharpness

/-! ## Non-vacuity -/

/-- The sharp constant is positive and finite for every admissible tuple. -/
theorem bare_sharpSWConstant_pos_and_lt_top {n : ℕ} (e : BareExponents n) :
    0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ :=
  sharpSWConstant_pos_and_lt_top e

/-- A centered extremizer and its coefficient-one potentials exist in every regime.
The two densities are strictly positive almost everywhere. -/
theorem bare_extremal_witness {n : ℕ} (e : BareExponents n) :
    ∃ U V F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧ RadialMorseTest e U V ∧
      (∀ᵐ x, 0 < F x ∧ 0 < G x) := by
  by_cases hw : 0 < e.β + e.γ
  · obtain ⟨U, V, F, G, h, he, hn, hm, _⟩ :=
      (MainUpgrades.bare_theorem_2_weighted_full_kernel_dim_one e hw).1
    exact ⟨U, V, F, G, h, he, hn, hm, (ComplexExt.bareExtremal_euler_equations e he).1⟩
  · have hu : IsUnweightedSymmetric e := ⟨by linarith [e.hβ, e.hγ], by linarith [e.hβ, e.hγ]⟩
    obtain ⟨U, V, F, G, h, he, hn, hm, _⟩ :=
      (MainUpgrades.bare_theorem_2_unweighted_full_kernel_dim_n_plus_one e hu).1
    exact ⟨U, V, F, G, h, he, hn, hm, (ComplexExt.bareExtremal_euler_equations e he).1⟩

theorem witness_1d_weighted_sublinear :
    ∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 8 / 3 ∧ e.q = 8 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 1 / 2, 8 / 3, 8 / 7, 1 / 4, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsWeighted, IsSublinear, BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_1d_unweighted :
    ∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsUnweightedSymmetric e ∧ IsSuperlinear e ∧
      e.p = 4 / 3 ∧ e.q = 4 / 3 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 1 / 2, 4 / 3, 4 / 3, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsUnweightedSymmetric, IsSuperlinear, BareExponents.P, BareExponents.Q]

theorem witness_low_order_weighted_superlinear :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsWeighted e ∧ IsSuperlinear e ∧
      e.p = 12 / 7 ∧ e.q = 12 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 1 / 4 := by
  refine ⟨⟨by decide, 1, 12 / 7, 12 / 7, 1 / 4, 1 / 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsWeighted, IsSuperlinear, BareExponents.P, BareExponents.Q]

theorem witness_low_order_unweighted_sublinear :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 1, 12 / 5, 12 / 11, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsUnweightedSymmetric, IsSublinear, BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_high_order_weighted :
    ∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsWeighted e ∧
      e.p = 10 / 7 ∧ e.q = 10 / 7 ∧ e.β = 1 / 2 ∧ e.γ = 1 / 2 := by
  refine ⟨⟨by decide, 3, 10 / 7, 10 / 7, 1 / 2, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsWeighted]

theorem witness_high_order_unweighted :
    ∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsUnweightedSymmetric e ∧
      e.p = 5 / 4 ∧ e.q = 5 / 4 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 3, 5 / 4, 5 / 4, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsUnweightedSymmetric]

theorem witness_critical_alpha_two_sublinear :
    ∃ e : BareExponents 3, e.α = 2 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 1 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 2, 12 / 5, 12 / 11, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsWeighted, IsSublinear, BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_linear_boundary :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ e.P = 1 ∧ 1 < e.Q ∧
      e.p = 2 ∧ e.q = 6 / 5 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 1, 2, 6 / 5, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsUnweightedSymmetric, BareExponents.P, BareExponents.Q]

/-- The explicit diagonal test function and the sharp constant are simultaneously
nonzero and finite. Attainment for general data is supplied by `bare_extremal_witness`. -/
theorem bare_liebBubble_witness (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α) (han : α < n) :
    let e := liebDiagonalExponents n hn α hα han
    let u := liebBubble n α
    (∀ x, 0 < u x) ∧ IsStrictlyRadialDecreasing u ∧
    (0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧ eLpNorm u (ENNReal.ofReal e.p) volume < ⊤) ∧
    (0 < swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x)) (fun x => ENNReal.ofReal (u x)) ∧
      swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x)) (fun x => ENNReal.ofReal (u x)) < ⊤) ∧
    0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ := by
  obtain ⟨hp, _, _, _, hr, h₁, h₂, _, h₃, h₄, _⟩ := liebBubble_witness n hn α hα han
  exact ⟨hp, hr, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, bare_sharpSWConstant_pos_and_lt_top _⟩

/-! ## Theorems 3(i) and 2(i) -/

variable {n : ℕ}

/-- One centered, normalized representative simultaneously generates the solution
orbit and the extremizer orbit. This includes either endpoint with a linear equation. -/
theorem bare_theorem_3i_superlinear_classification (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) ∧
      (∀ u v u' v', IsBareEulerLagrange e u v → IsBareEulerLagrange e u' v' →
        SameNormalizedOrbit e u v u' v') := by
  obtain ⟨U₀, V₀, F₀, G₀, hu, hf, hn, _⟩ := bare_extremal_witness e
  obtain ⟨_, _, _, _, _, _, _, hsol, hd, hext⟩ := bare_theorem_3_global_classification e hs ho
  refine ⟨U₀, V₀, F₀, G₀, hu, hf, hn, ?_, ?_, hd⟩
  · intro U V h
    apply (samePotentialOrbit_iff_global_orbit e ..).mpr
    exact orbit_trans _ (orbit_symm _ ((samePotentialOrbit_iff_global_orbit e ..).mp (hsol _ _ hu)))
      ((samePotentialOrbit_iff_global_orbit e ..).mp (hsol _ _ h))
  · intro F G h
    apply (sameNormalizedOrbit_iff_global_orbit e ..).mpr
    exact orbit_trans _ (orbit_symm _ ((sameNormalizedOrbit_iff_global_orbit e ..).mp (hext _ _ hf)))
      ((sameNormalizedOrbit_iff_global_orbit e ..).mp (hext _ _ h))

private lemma pull_integral {ρ : ℝ} (hρ : 0 < ρ) (a : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ y, ρ ^ (n : ℝ) * g (ρ • (y - a))) = ∫ y, g y := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => g (ρ • y)) a,
    Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume g ρ,
    finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_natCast,
    ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]

private lemma kernel_scale (e : BareExponents n) {ρ : ℝ} (hρ : 0 < ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : 0 < e.β + e.γ → a = 0)
    (w y : EuclideanSpace ℝ (Fin n)) :
    swKernel n e.α e.γ e.β w y = ρ ^ (e.a + e.b) *
      swKernel n e.α e.γ e.β (ρ • (w - a)) (ρ • (y - a)) := by
  have wt (r : ℝ) (hr : a ≠ 0 → r = 0) (x : EuclideanSpace ℝ (Fin n)) :
      ‖ρ • (x - a)‖ ^ (-r) = ρ ^ (-r) * ‖x‖ ^ (-r) := by
    by_cases h : a = 0
    · rw [h, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _)]
    · simp [hr h]
  have hsum : e.a + e.b = (n : ℝ) - e.α + e.β + e.γ :=
    (Riesz.steinWeiss e.toGlobal.admissible).sum
  unfold swKernel
  rw [wt e.γ (fun h => by linarith [e.hβ, e.hγ, le_of_not_gt (mt ha h)]),
    wt e.β (fun h => by linarith [e.hβ, e.hγ, le_of_not_gt (mt ha h)]),
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ.le,
    Real.mul_rpow hρ.le (norm_nonneg _)]
  have fac : ρ ^ (e.a + e.b) * ρ ^ (-e.γ) * ρ ^ (-(n : ℝ) + e.α) * ρ ^ (-e.β) = 1 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show e.a + e.b + -e.γ + (-(n : ℝ) + e.α) + -e.β = 0 by linarith, Real.rpow_zero]
  calc
    _ = 1 * (‖w‖ ^ (-e.γ) * ‖w - y‖ ^ (-(n : ℝ) + e.α) * ‖y‖ ^ (-e.β)) := (one_mul _).symm
    _ = _ := by rw [← fac]; ring

private lemma scaled_energy {ρ d p x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x)
    (hd : d * (p + 1) = (n : ℝ)) :
    (ρ ^ d * x) ^ (p + 1) = ρ ^ (n : ℝ) * x ^ (p + 1) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) hx, ← Real.rpow_mul hρ.le, hd]

/-- In the adjoint potential the kernel contributes degree `a + b`, the input
degree `a P`, and the Jacobian cancels `a (P + 1) = n`. -/
private lemma adjoint_scale (e : BareExponents n) {ρ : ℝ} (hρ : 0 < ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : 0 < e.β + e.γ → a = 0)
    {U₀ U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ∀ᵐ y, U y = ρ ^ e.a * U₀ (ρ • (y - a)))
    (hn : ∀ᵐ y, 0 ≤ U₀ (ρ • (y - a)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (∫ y, swKernel n e.α e.γ e.β w y * (U y ^ e.P * g (ρ • (y - a)))) =
      ρ ^ e.b * ∫ y, swKernel n e.α e.γ e.β (ρ • (w - a)) y * (U₀ y ^ e.P * g y) := by
  have hd : e.a * (e.P + 1) = n := div_mul_cancel₀ _ (by linarith [e.P_pos])
  have fac : ρ ^ (e.a + e.b) * ρ ^ (e.a * e.P) = ρ ^ e.b * ρ ^ (n : ℝ) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, show e.a + e.b + e.a * e.P = e.b + n by linarith]
  rw [← pull_integral hρ a (fun y => swKernel n e.α e.γ e.β (ρ • (w - a)) y *
    (U₀ y ^ e.P * g y)), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hU, hn] with y hy hpos
  rw [kernel_scale e hρ ha w y, hy, Real.mul_rpow (Real.rpow_nonneg hρ.le _) hpos,
    ← Real.rpow_mul hρ.le]
  linear_combination (swKernel n e.α e.γ e.β (ρ • (w - a)) (ρ • (y - a)) *
    U₀ (ρ • (y - a)) ^ e.P * g (ρ • (y - a))) * fac

/-- Invariance for a.e. representatives, including translations at zero weights. -/
private lemma morse_of_orbit (e : BareExponents n)
    {U₀ V₀ U V : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₀ : IsBarePotentialSystem e U₀ V₀) (hm : RadialMorseTest e U₀ V₀)
    (horb : SamePotentialOrbit e U₀ V₀ U V) : RadialMorseTest e U V := by
  obtain ⟨ρ, a, hρ, ha, hU, hV⟩ := horb
  obtain ⟨b, hb, hsym, htest⟩ := hm
  let c := ρ⁻¹ • b + a
  let T := fun y => ρ • (y - a)
  have mp : Measure.QuasiMeasurePreserving T volume volume :=
    (Measure.quasiMeasurePreserving_smul volume hρ.ne').comp
      (measurePreserving_sub_right volume a).quasiMeasurePreserving
  have hn := mp.ae h₀.1
  have hshift (y : EuclideanSpace ℝ (Fin n)) : T (y + c) = ρ • y + b := by
    simp only [T, c, ← add_assoc, add_sub_cancel_right, smul_add, smul_inv_smul₀ hρ.ne']
  refine ⟨c, fun hw => by simp [c, hb hw, ha hw], ?_, ?_⟩
  · have tr := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hU
    filter_upwards [tr, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae tr,
      (Measure.quasiMeasurePreserving_smul volume hρ.ne').ae hsym] with y hy hy' hs
    change U (y + c) = ρ ^ e.a * U₀ (T (y + c)) at hy
    change U (-y + c) = ρ ^ e.a * U₀ (T (-y + c)) at hy'
    rw [hy, hy', hshift, hshift, smul_neg, hs]
  · intro h hh hB hcen
    let k := fun r : ℝ => h (ρ⁻¹ * r)
    have hk : Measurable k := hh.comp (measurable_const.mul measurable_id)
    have hkB : ∃ B : ℝ, ∀ r, |k r| ≤ B := hB.imp fun _ h' r => h' (ρ⁻¹ * r)
    have hkT (y) : k ‖T y - b‖ = h ‖y - c‖ := by
      have hdiff : T y - b = ρ • (y - c) := by
        simp only [T, c, smul_sub, smul_add, smul_inv_smul₀ hρ.ne']
        abel
      simp only [k, hdiff, norm_smul, Real.norm_of_nonneg hρ.le, inv_mul_cancel_left₀ hρ.ne']
    have hd : e.a * (e.P + 1) = n := div_mul_cancel₀ _ (by linarith [e.P_pos])
    have hd' : e.b * (e.Q + 1) = n := div_mul_cancel₀ _ (by linarith [e.Q_pos])
    have hmass (φ : ℝ → ℝ) :
        (∫ y, φ (h ‖y - c‖) * U y ^ (e.P + 1)) =
          ∫ y, φ (k ‖y - b‖) * U₀ y ^ (e.P + 1) := by
      rw [← pull_integral hρ a (fun y => φ (k ‖y - b‖) * U₀ y ^ (e.P + 1))]
      refine integral_congr_ae ?_
      filter_upwards [hU, hn] with y hy hpos
      rw [hy, scaled_energy hρ hpos.1.le hd, ← hkT y]
      exact mul_left_comm _ _ _
    have hpot (w) :
        (∫ y, swKernel n e.α e.γ e.β w y * (U y ^ e.P * h ‖y - c‖)) =
        ρ ^ e.b * ∫ y, swKernel n e.α e.γ e.β (T w) y * (U₀ y ^ e.P * k ‖y - b‖) := by
      have hp := adjoint_scale e hρ ha hU (hn.mono fun _ hy => hy.1.le)
        (fun y => k ‖y - b‖) w
      simp only [show ∀ y, k ‖ρ • (y - a) - b‖ = h ‖y - c‖ from hkT] at hp
      exact hp
    have hc₀ : (∫ y, k ‖y - b‖ * U₀ y ^ (e.P + 1)) = 0 := (hmass id).symm.trans hcen
    have ht := htest k hk hkB hc₀
    rw [hmass (fun t => t ^ 2)]
    refine le_trans (le_of_eq (congrArg (e.P * e.Q * ·) ?_)) ht
    rw [← pull_integral hρ a (fun w => ((∫ y, swKernel n e.α e.γ e.β w y *
      (U₀ y ^ e.P * k ‖y - b‖)) / V₀ w) ^ 2 * V₀ w ^ (e.Q + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hV, hn] with w hw hpos
    rw [hpot, hw, scaled_energy hρ hpos.2.le hd',
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hρ e.b).ne']
    exact mul_left_comm _ _ _

/-- The centered radial second-variation inequality is automatic in the convex range. -/
theorem bare_superlinear_radial_morse (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q)
    {U V : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsBarePotentialSystem e U V) :
    RadialMorseTest e U V := by
  obtain ⟨U₀, V₀, _, _, h₀, _, _, hm, _⟩ := bare_extremal_witness e
  obtain ⟨_, _, _, _, _, _, _, horb, _⟩ := bare_theorem_3i_superlinear_classification e ho hs
  apply morse_of_orbit e h₀ hm
  apply (samePotentialOrbit_iff_global_orbit e ..).mpr
  exact orbit_trans _ (orbit_symm _ ((samePotentialOrbit_iff_global_orbit e ..).mp (horb _ _ h₀)))
    ((samePotentialOrbit_iff_global_orbit e ..).mp (horb _ _ hu))

/-- Dimension of the entire real coupled kernel in the two energy spaces of the
input solution. There are no a priori symmetry or index assumptions on the solution. -/
theorem bare_theorem_2_superlinear_nondegeneracy_unconditional (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) (hu : IsBarePotentialSystem e U V) :
    let m : ℝ := ∫ x, U x ^ (e.P + 1)
    let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
    ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
      (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
        (∀ᵐ x, p.1 x = e.Q * (∫ y, swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
        (∀ᵐ y, p.2 y = e.P * (∫ x, swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
      Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1 := by
  have hm := bare_superlinear_radial_morse e ho hs hu
  by_cases hw : 0 < e.β + e.γ
  · rw [ite_eq_left hw]
    exact (MainUpgrades.bare_theorem_2_weighted_full_kernel_dim_one e hw).2 U V hu hm
  · have hzero : IsUnweightedSymmetric e := ⟨by linarith [e.hβ, e.hγ], by linarith [e.hβ, e.hγ]⟩
    rw [ite_eq_right hw]
    exact (MainUpgrades.bare_theorem_2_unweighted_full_kernel_dim_n_plus_one e hzero).2 U V hu hm

/-- Direct joint-infimum form of the two separate optimality assertions at the
paper's exponents for nonnegative pairs. -/
theorem bare_theorem_4_power_sharpness_nonnegative (e : BareExponents n) (ho : e.α ≤ 2) :
    let fails := fun s t : ℝ => ∀ c > (0 : ℝ), ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      (AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
       eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1) ∧
      bianchiEgnellDeficit e f g < c * sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧ d =
        (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
        (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal ^ t}
    (∀ s, 0 < s → s < max 2 e.p → fails s (max 2 e.q)) ∧
    (∀ t, 0 < t → t < max 2 e.q → fails (max 2 e.p) t) :=
  hls_power_sharpness e ho

open HlsLean.Global (Space)

/-! ## Theorem 4. A fixed optimal partner and the projected infimum

The joint infimum does not by itself imply sharpness for a single projected
distance. On each ray a translated radial decreasing profile orders the two
antipodes in the same way at radii `r` and `2r`. Increasing the density on a
ball and on its image under `x ↦ -2x` reverses that order. Thus one of four
pointwise errors is large for every competitor, regardless of its center or
scale. Small amplitudes give the quadratic obstruction, small balls the
`p`-power obstruction.
-/

private lemma radial_order {e : BareExponents n} {F G H K : Space n → ℝ}
    (hr : IsRadialDecreasing F) (horb : SameNormalizedOrbit e F G H K) :
    ∀ᵐ x, H x ≤ H (-x) ∨ H (-((2 : ℝ) • x)) ≤ H ((2 : ℝ) • x) := by
  have : NeZero n := ⟨e.nat_dim_pos.ne'⟩
  obtain ⟨ρ, a, hρ, _, hH, _⟩ := horb
  have cmp : ∀ᵐ x, ⟪x, a⟫ ≤ 0 → H x ≤ H (-x) := by
    filter_upwards [hH, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hH,
      volume.ae_ne (-a)] with x hx hx' hne
    intro h
    have hn : ‖-x - a‖ ≤ ‖x - a‖ := by
      have hl : ‖-x - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left]
        linarith
      nlinarith [norm_nonneg (x - a)]
    rw [hx, hx']
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hρ.le _)
    apply hr.2
    · exact smul_ne_zero hρ.ne' (sub_ne_zero.mpr (fun h' => hne (neg_eq_iff_eq_neg.mp h')))
    · rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  filter_upwards [cmp, (Measure.quasiMeasurePreserving_smul volume
    (by norm_num : (-2 : ℝ) ≠ 0)).ae cmp] with x h h'
  rcases le_total ⟪x, a⟫ 0 with hle | hge
  · exact Or.inl (h hle)
  · have hle : ⟪(-2 : ℝ) • x, a⟫ ≤ 0 := by rw [real_inner_smul_left]; linarith
    exact Or.inr (by simpa only [neg_smul, neg_neg] using h' hle)

private lemma pair_error {p u v a b d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (h : 2 * d ≤ u - v) (hab : a ≤ b) :
    d ^ p ≤ |u - a| ^ p + |v - b| ^ p := by
  rcases le_total d |u - a| with hl | hl
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow hd hl hp.le) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hl' : d ≤ |v - b| := by linarith [le_abs_self (u - a), neg_le_abs (v - b)]
    exact le_add_of_nonneg_of_le (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_le_rpow hd hl' hp.le)

private lemma four_integrals {D : Space n → ℝ} (hi : Integrable D volume)
    (hn : ∀ x, 0 ≤ D x) {A : Set (Space n)} (hA : MeasurableSet A)
    (hfin : volume A ≠ ⊤) {b : ℝ}
    (h : ∀ᵐ x, x ∈ A → b ≤ D x + D (-x) + (D ((2 : ℝ) • x) + D (-((2 : ℝ) • x)))) :
    volume.real A * b ≤ 4 * ∫ x, D x := by
  let E := fun x => D x + D (-x)
  have hiE : Integrable E volume := hi.add hi.comp_neg
  have hiE' := hiE.comp_smul (R := (2 : ℝ)) two_ne_zero
  have hle : volume.real A * b ≤ ∫ x, E x + E ((2 : ℝ) • x) := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hA]
    refine integral_mono_ae ((integrable_indicator_iff hA).mpr (integrableOn_const hfin))
      (hiE.add hiE') ?_
    filter_upwards [h] with x hx
    by_cases ha : x ∈ A
    · rw [indicator_of_mem ha]; exact hx ha
    · rw [indicator_of_notMem ha]
      exact add_nonneg (add_nonneg (hn _) (hn _)) (add_nonneg (hn _) (hn _))
  rw [integral_add hiE hiE', Measure.integral_comp_smul_of_nonneg (hR := zero_le_two) volume E 2,
    smul_eq_mul] at hle
  have he : (∫ x, E x) = 2 * ∫ x, D x := by
    unfold E
    rw [integral_add hi hi.comp_neg, integral_neg_eq_self, two_mul]
  have hk : ((2 : ℝ) ^ Module.finrank ℝ (Space n))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have he0 : 0 ≤ ∫ x, E x := integral_nonneg fun _ => add_nonneg (hn _) (hn _)
  linarith [mul_le_of_le_one_left he0 hk]

private lemma projected_lower_bound {e : BareExponents n} {F G f : Space n → ℝ}
    (he : IsBareExtremal e F G) (hr : IsRadialDecreasing F)
    (ho : ∀ H K, IsBareExtremal e H K → SameNormalizedOrbit e F G H K)
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    {A : Set (Space n)} (hA : MeasurableSet A) (hfin : volume A ≠ ⊤)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ A,
      2 * d ≤ f x - f (-x) ∧ 2 * d ≤ f (-((2 : ℝ) • x)) - f ((2 : ℝ) • x)) :
    (volume.real A / 4) ^ (1 / e.p) * d ≤
      sInf {b : ℝ | ∃ H K, IsBareExtremal e H K ∧
        b = (eLpNorm (f - H) (ENNReal.ofReal e.p) volume).toReal} := by
  refine le_csInf ⟨_, F, G, he, rfl⟩ ?_
  rintro _ ⟨H, K, he', rfl⟩
  have hH : MemLp H (ENNReal.ofReal e.p) volume :=
    ⟨he'.1.aestronglyMeasurable, he'.2.2.2.2.1.trans_lt ENNReal.one_lt_top⟩
  have hp := e.p_pos
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  let D := fun x => |f x - H x| ^ e.p
  have hi : Integrable D volume := by
    simpa only [D, Real.norm_eq_abs, Pi.sub_apply, ENNReal.toReal_ofReal hp.le] using
      (hf.sub hH).integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  have hn (x) : 0 ≤ D x := Real.rpow_nonneg (abs_nonneg _) _
  have hle : volume.real A * d ^ e.p ≤ 4 * ∫ x, D x := by
    refine four_integrals hi hn hA hfin ?_
    filter_upwards [radial_order hr (ho H K he')] with x hx
    intro ha
    rcases hx with hx | hx
    · exact le_add_of_le_of_nonneg (pair_error hp hd (h x ha).1 hx) (add_nonneg (hn _) (hn _))
    · exact le_add_of_nonneg_of_le (add_nonneg (hn _) (hn _))
        ((pair_error hp hd (h x ha).2 hx).trans_eq (add_comm _ _))
  have hl : volume.real A / 4 * d ^ e.p ≤ ∫ x, D x := by linarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (div_nonneg measureReal_nonneg (by norm_num : (0 : ℝ) ≤ 4))
    (Real.rpow_nonneg hd _)) hl (one_div_pos.mpr hp).le
  rw [Real.mul_rpow (div_nonneg measureReal_nonneg (by norm_num)) (Real.rpow_nonneg hd _),
    ← Real.rpow_mul hd, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  rw [(hf.sub hH).eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, Pi.sub_apply]
  change _ ≤ (ENNReal.ofReal ((∫ x, D x) ^ e.p⁻¹)).toReal
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg hn) _), ← one_div]
  exact hpow

private lemma two_balls {o : Space n} (ho : ‖o‖ = 1) {r : ℝ} (hr' : r ≤ 1 / 8) :
    ∃ S : Set (Space n), MeasurableSet S ∧ volume S ≠ ⊤ ∧
      volume.real S ≤ (1 + (2 : ℝ) ^ n) * volume.real (ball o r) ∧
      (∀ x ∈ S, (1 / 2 : ℝ) ≤ ‖x‖) ∧
      ∀ x ∈ ball o r, x ∈ S ∧ -x ∉ S ∧ -((2 : ℝ) • x) ∈ S ∧ (2 : ℝ) • x ∉ S ∧
        ‖x‖ ≤ 3 ∧ ‖(2 : ℝ) • x‖ ≤ 3 := by
  let B := ball (-((2 : ℝ) • o)) (2 * r)
  have hb : ‖-((2 : ℝ) • o)‖ = 2 := by rw [norm_neg, norm_smul, ho]; norm_num
  have near {x z : Space n} {r : ℝ} (h : x ∈ ball z r) : |‖x‖ - ‖z‖| < r :=
    (abs_norm_sub_norm_le x z).trans_lt (by rwa [← dist_eq_norm])
  have ha {x : Space n} (hx : x ∈ ball o r) : |‖x‖ - 1| < r := by simpa [ho] using near hx
  have hc {x : Space n} (hx : x ∈ B) : |‖x‖ - 2| < 2 * r := by
    simpa only [hb] using near hx
  refine ⟨ball o r ∪ B, measurableSet_ball.union measurableSet_ball,
    measure_union_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne, ?_, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans (le_of_eq ?_)
    have heq : volume.real B = (2 : ℝ) ^ n * volume.real (ball o r) := by
      unfold B
      rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume _ two_pos,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        Measure.addHaar_real_ball_center volume o]
      rfl
    rw [heq, add_mul, one_mul]
  · rintro x (hx | hx)
    · linarith [(abs_lt.mp (ha hx)).1]
    · linarith [(abs_lt.mp (hc hx)).1]
  · intro x hx
    have hx' := abs_lt.mp (ha hx)
    have hs : -x ∉ ball o r := by
      intro hy
      have h := dist_triangle (-o) (-x) o
      have h₁ : dist (-o) o = 2 := by
        rw [dist_eq_norm, neg_sub_left, norm_neg, ← two_smul ℝ, norm_smul, ho]
        norm_num
      rw [h₁, dist_neg_neg, dist_comm o x] at h
      linarith [mem_ball.mp hx, mem_ball.mp hy]
    have h₂ (y : Space n) : ‖(2 : ℝ) • y‖ = 2 * ‖y‖ := by rw [norm_smul]; norm_num
    refine ⟨Or.inl hx, ?_, Or.inr ?_, ?_, by linarith, by rw [h₂]; linarith⟩
    · rintro (h | h)
      · exact hs h
      · have h' := (abs_lt.mp (hc h)).1
        rw [norm_neg] at h'
        linarith
    · unfold B
      rw [mem_ball, dist_neg_neg, dist_eq_norm, ← smul_sub, h₂, ← dist_eq_norm]
      exact mul_lt_mul_of_pos_left (mem_ball.mp hx) two_pos
    · rintro (h | h)
      · have h' := (abs_lt.mp (ha h)).2
        rw [h₂] at h'
        linarith
      · apply hs
        rw [mem_ball, dist_eq_norm, neg_sub_left, norm_neg]
        change dist ((2 : ℝ) • x) (-((2 : ℝ) • o)) < 2 * r at h
        rw [dist_eq_norm, sub_neg_eq_add, ← smul_add, h₂] at h
        rw [add_comm]
        exact (mul_lt_mul_iff_right₀ two_pos).mp h

private lemma normalization_bounds {p t μ C : ℝ} (hp : 1 < p)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hC : 0 < C)
    (hq : (1 + t) ^ p ≤ 1 + p * t + C * t ^ 2) :
    let Z := (1 + ((1 + t) ^ p - 1) * μ) ^ (1 / p)
    1 ≤ Z ∧ Z ≤ 2 ∧ 1 - Z⁻¹ * (1 + t * μ) ≤ C / p * t ^ 2 * μ := by
  intro Z
  have hp0 := zero_lt_one.trans hp
  have hpow : 1 ≤ (1 + t) ^ p := Real.one_le_rpow (by linarith) hp0.le
  have ha := mul_nonneg (sub_nonneg.mpr hpow) hμ
  have hlo : 1 ≤ Z := Real.one_le_rpow (by linarith) (one_div_pos.mpr hp0).le
  have hhi : Z ≤ 2 := by
    have h : 1 + ((1 + t) ^ p - 1) * μ ≤ (1 + t) ^ p := by
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr hpow) hμ']
    have h' := Real.rpow_le_rpow (by linarith) h (one_div_pos.mpr hp0).le
    rw [← Real.rpow_mul (by linarith : 0 ≤ 1 + t), mul_one_div_cancel hp0.ne', Real.rpow_one] at h'
    exact h'.trans (by linarith)
  refine ⟨hlo, hhi, ?_⟩
  have hz : Z ≤ 1 + t * μ + C / p * t ^ 2 * μ := by
    refine (rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ ((1 + t) ^ p - 1) * μ)
      (one_div_pos.mpr hp0).le ((div_le_one hp0).mpr hp.le)).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_right hq hμ]
  rw [inv_mul_eq_div, sub_le_comm, le_div_iff₀ (zero_lt_one.trans_le hlo)]
  linarith [mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (mul_nonneg (div_pos hC hp0).le (sq_nonneg t)) hμ)]

/-- Normalizing the density multiplied by `1+t` on `S` costs only second order
in the amplitude, with a factor equal to the original mass of `S`. -/
private lemma bump {e : BareExponents n} {F G : Space n → ℝ} (he : IsBareExtremal e F G)
    {S : Set (Space n)} (hS : MeasurableSet S)
    {t C : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) (hC : 0 < C)
    (hq : (1 + t) ^ e.p ≤ 1 + e.p * t + C * t ^ 2) :
    ∃ (f : Space n → ℝ) (k : ℝ), 1 / 2 ≤ k ∧
      (∀ x, f x = k * (F x + t * S.indicator F x)) ∧
      AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
      bianchiEgnellDeficit e f G ≤ C / e.p * t ^ 2 * ∫ x in S, |F x| ^ e.p := by
  have hp := e.p_pos
  obtain ⟨hF, hmass⟩ := (eLpNorm_eq_one_iff_memLp_integral hp he.1).mp he.2.2.2.2.1
  have hi : Integrable (fun x => |F x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hF.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  let μ := ∫ x in S, |F x| ^ e.p
  have hn (x) := Real.rpow_nonneg (abs_nonneg (F x)) e.p
  have hμ : 0 ≤ μ := integral_nonneg hn
  have hμ' : μ ≤ 1 := (setIntegral_le_integral hi (ae_of_all _ hn)).trans_eq hmass
  let A := 1 + ((1 + t) ^ e.p - 1) * μ
  have ha : 0 < A := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) hp.le)) hμ)
  let Z := A ^ (1 / e.p)
  obtain ⟨hz, hz', hbound⟩ := normalization_bounds e.hp ht ht' hμ hμ' hC hq
  have hz0 : 0 < Z := zero_lt_one.trans_le hz
  let f := fun x => Z⁻¹ * (F x + t * S.indicator F x)
  have hf : MemLp f (ENNReal.ofReal e.p) volume :=
    (hF.add ((hF.indicator hS).const_mul t)).const_mul Z⁻¹
  have hnorm : (∫ x, |f x| ^ e.p) = 1 := by
    have heq : (fun x => |f x| ^ e.p) = fun x => A⁻¹ *
        (|F x| ^ e.p + ((1 + t) ^ e.p - 1) * S.indicator (fun y => |F y| ^ e.p) x) := by
      funext x
      have hzpow : (Z⁻¹) ^ e.p = A⁻¹ := by
        rw [Real.inv_rpow hz0.le]
        unfold Z
        rw [← Real.rpow_mul ha.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      dsimp only [f]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hz0),
        Real.mul_rpow (inv_pos.mpr hz0).le (abs_nonneg _), hzpow]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx, ← one_add_mul, abs_mul,
          abs_of_pos (by linarith : 0 < 1 + t), Real.mul_rpow (by linarith) (abs_nonneg _)]
        ring
      · simp [hx]
    rw [heq, integral_const_mul, integral_add hi ((hi.indicator hS).const_mul _),
      integral_const_mul, integral_indicator hS, hmass]
    exact inv_mul_cancel₀ ha.ne'
  have hnn : ∀ᵐ x, 0 ≤ f x := by
    filter_upwards [he.2.2.1] with x hx
    exact mul_nonneg (inv_pos.mpr hz0).le (add_nonneg hx
      (mul_nonneg ht.le (by by_cases h : x ∈ S <;> simp [h, hx])))
  have hunit := (eLpNorm_eq_one_iff_memLp_integral hp hf.1.aemeasurable).mpr ⟨hf, hnorm⟩
  refine ⟨f, Z⁻¹, (one_div_le_one_div_of_le hz0 hz').trans_eq (one_div _),
    fun _ => rfl, hf.1.aemeasurable, hnn, hunit, ?_⟩
  have hpair : swFunctional n e.α e.β e.γ f G =
      (sharpSWConstant e).toReal * (Z⁻¹ * (1 + t * μ)) := by
    have hel := ComplexExt.bareExtremal_euler_equations e he
    rw [swFunctional_eq_global_pairing]
    unfold Global.Exponents.pairing
    have haux : (∫ x, |F x| ^ e.p + t * S.indicator (fun z => |F z| ^ e.p) x) = 1 + t * μ := by
      rw [integral_add hi ((hi.indicator hS).const_mul _), integral_const_mul, integral_indicator hS, hmass]
    rw [← haux, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hel.1, hel.2.1] with x hx hx'
    have hpow : F x * F x ^ (e.p - 1) = |F x| ^ e.p := by
      rw [abs_of_pos hx.1, ← Real.rpow_one_add' hx.1.le (by linarith : 1 + (e.p - 1) ≠ 0),
        show 1 + (e.p - 1) = e.p by ring]
    dsimp only [f]
    rw [BareExponents.toGlobal_β, BareExponents.toGlobal_γ, hx']
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, ← hpow]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, ← hpow]; ring
  have hc := ComplexExt.sharpSWConstant_toReal_pos e
  rw [bianchiEgnellDeficit, hpair,
    abs_of_pos (mul_pos hc (mul_pos (inv_pos.mpr hz0) (by positivity))),
    mul_div_cancel_left₀ _ hc.ne']
  exact hbound

private lemma power_comparison {s d L B : ℝ} (h : s < d) (hL : 0 < L) (hB : 0 < B) :
    ∃ ε > (0 : ℝ), ∀ x : ℝ, 0 < x → x < ε → L * x ^ d < B * x ^ s := by
  have he : 0 < d - s := sub_pos.mpr h
  refine ⟨(B / L) ^ (1 / (d - s)), by positivity, ?_⟩
  intro x hx hx'
  have hm := Real.rpow_lt_rpow hx.le hx' he
  rw [← Real.rpow_mul (div_pos hB hL).le, one_div_mul_cancel he.ne', Real.rpow_one,
    Real.rpow_sub hx, div_lt_div_iff₀ (Real.rpow_pos_of_pos hx _) hL] at hm
  rwa [mul_comm L]

private lemma choose_scales (o : Space n) (hn : 0 < n)
    {s p L m c : ℝ} (hp : 0 < p) (hs : s < max 2 p)
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) :
    ∃ r t : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ 0 < t ∧ t ≤ 1 / 2 ∧
      L * t ^ 2 * volume.real (ball o r) <
        c * ((volume.real (ball o r) / 4) ^ (1 / p) * (m * t / 4)) ^ s := by
  have hv (r : ℝ) (hr : 0 < r) : 0 < volume.real (ball o r) :=
    ENNReal.toReal_pos (measure_ball_pos volume o hr).ne' measure_ball_lt_top.ne
  rcases lt_max_iff.mp hs with h | h
  · let v := volume.real (ball o (1 / 8))
    have hv' : 0 < v := hv _ (by norm_num)
    obtain ⟨ε, hε, hsmall⟩ := power_comparison (L := L * v)
      (B := c * ((v / 4) ^ (1 / p) * (m / 4)) ^ s) h (by positivity) (by positivity)
    let t := min (1 / 2) (ε / 2)
    have ht : 0 < t := lt_min (by norm_num) (half_pos hε)
    refine ⟨1 / 8, t, by norm_num, le_rfl, ht, min_le_left _ _, ?_⟩
    have hlt := hsmall t ht ((min_le_right _ _).trans_lt (half_lt_self hε))
    rw [Real.rpow_two] at hlt
    change L * t ^ 2 * v < c * ((v / 4) ^ (1 / p) * (m * t / 4)) ^ s
    rw [show m * t / 4 = m / 4 * t by ring, ← mul_assoc, Real.mul_rpow (by positivity) ht.le]
    linarith
  · obtain ⟨ε, hε, hsmall⟩ := power_comparison (L := L)
      (B := c * (m * (1 / 2) / 4) ^ s)
      (show 1 / p * s < 1 by rw [one_div, inv_mul_eq_div, div_lt_one hp]; exact h)
      hL (by positivity)
    let V := volume.real (ball (0 : Space n) 1)
    have htend : Tendsto (fun r : ℝ => r ^ n * V / 4) (𝓝 0) (𝓝 0) := by
      simpa only [zero_pow hn.ne', zero_mul, zero_div] using
        (((show Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) from tendsto_id).pow n).mul_const V).div_const 4
    have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ n * V / 4 < ε ∧ r < 1 / 8 :=
      ((htend.eventually (gt_mem_nhds hε)).and
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hlt, hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and small).exists
    have hvol : volume.real (ball o r) = r ^ n * V := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume o hr, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
      rfl
    have hv' := hv r hr
    have hl := hsmall (volume.real (ball o r) / 4) (by positivity) (by rwa [hvol])
    rw [Real.rpow_one] at hl
    refine ⟨r, 1 / 2, hr, hr'.le, by norm_num, le_rfl, ?_⟩
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    linarith

private lemma extremal_orbit (e : BareExponents n) (ho : e.α ≤ 2) {F G H K : Space n → ℝ}
    (he : IsBareExtremal e F G) (he' : IsBareExtremal e H K) :
    SameNormalizedOrbit e F G H K := by
  obtain ⟨_, _, _, _, _, _, h⟩ := unconditional_physical_uniqueness_all e.toGlobal ho
  apply (sameNormalizedOrbit_iff_global_orbit e ..).mpr
  exact orbit_trans _ (orbit_symm _ (h _ ((isBareExtremal_iff_global_extremal e ..).mp he)))
    (h _ ((isBareExtremal_iff_global_extremal e ..).mp he'))

private lemma annular_bounds {e : BareExponents n} {F G : Space n → ℝ}
    (he : IsBareExtremal e F G) (hr : IsRadialDecreasing F)
    {o : Space n} (ho : ‖o‖ = 1) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ (∀ x, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 → m ≤ F x) ∧
      ∀ S : Set (Space n), MeasurableSet S → volume S ≠ ⊤ → (∀ x ∈ S, 1 / 2 ≤ ‖x‖) →
        (∫ x in S, |F x| ^ e.p) ≤ volume.real S * M ^ e.p := by
  have hpos := (ComplexExt.bareExtremal_euler_equations e he).1
  have hne : {x : Space n | (3 : ℝ) < ‖x‖}.Nonempty := by
    refine ⟨(4 : ℝ) • o, ?_⟩
    change 3 < ‖(4 : ℝ) • o‖
    rw [norm_smul, ho]
    norm_num
  obtain ⟨z, hz, hz', _⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_lt continuous_const continuous_norm).measure_pos volume hne).ne' (ae_restrict_of_ae hpos)
  change 3 < ‖z‖ at hz
  let a := (1 / 2 : ℝ) • o
  have ha : ‖a‖ = 1 / 2 := by simp [a, norm_smul, ho]
  have ha' := norm_pos_iff.mp (show 0 < ‖a‖ by linarith)
  refine ⟨F z, F a, hz', hz'.trans_le (hr.2 a z ha' (by linarith)),
    fun x hx hx' => hr.2 x z (norm_pos_iff.mp (by linarith)) (by linarith), ?_⟩
  intro S hs hf hS
  have hF : MemLp F (ENNReal.ofReal e.p) volume :=
    ⟨he.1.aestronglyMeasurable, he.2.2.2.2.1.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable (fun x => |F x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal e.p_pos.le] using
      hF.integrable_norm_rpow (ENNReal.ofReal_pos.mpr e.p_pos).ne' ENNReal.ofReal_ne_top
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict hi.integrableOn (integrableOn_const hf) ?_
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae he.2.2.1] with x hx hx'
  simp only [abs_of_nonneg hx']
  exact Real.rpow_le_rpow hx' (hr.2 a x ha' (ha.trans_le (hS x hx))) e.p_pos.le

private def firstDist (e : BareExponents n) (f : Space n → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
    d = (eLpNorm (f - H) (ENNReal.ofReal e.p) volume).toReal}

private lemma sharp_radial {e : BareExponents n} (ho : e.α ≤ 2) {F G : Space n → ℝ}
    (he : IsBareExtremal e F G) (hr : IsRadialDecreasing F)
    {s c : ℝ} (hs : 0 < s) (hs' : s < max 2 e.p) (hc : 0 < c) :
    ∃ f : Space n → ℝ, AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ 0 < firstDist e f ∧
      bianchiEgnellDeficit e f G < c * firstDist e f ^ s := by
  let o : Space n := EuclideanSpace.single ⟨0, e.nat_dim_pos⟩ (1 : ℝ)
  have h₀ : ‖o‖ = 1 := by simp [o]
  obtain ⟨m, M, hm, hM, hlo, hhi⟩ := annular_bounds he hr h₀
  obtain ⟨C, hC, hq⟩ := rpow_one_add_le_quad e.hp
  let L := C / e.p * ((1 + (2 : ℝ) ^ n) * M ^ e.p)
  have hp := e.p_pos
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨r, t, hrr, hr', ht, ht', hlt⟩ := choose_scales o e.nat_dim_pos hp hs' hL hm hc
  obtain ⟨S, hS, hfin, hvol, hS', hpattern⟩ := two_balls h₀ hr'
  obtain ⟨f, k, hk, hform, hmeas, hnn, hu, hdef⟩ :=
    bump he hS ht ht' hC (hq _ ⟨by linarith, ht'⟩)
  have hmass := (hhi S hS hfin hS').trans (mul_le_mul_of_nonneg_right hvol
    (Real.rpow_nonneg hM.le e.p))
  have hub : bianchiEgnellDeficit e f G ≤ L * t ^ 2 * volume.real (ball o r) := by
    refine (hdef.trans (mul_le_mul_of_nonneg_left hmass (by positivity))).trans_eq ?_
    unfold L
    ring
  have hf : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hmeas.aestronglyMeasurable, hu.trans_lt ENNReal.one_lt_top⟩
  have step (x : Space n) (hx : x ∈ S) (hy : -x ∉ S) (hl : ‖x‖ ≤ 3) :
      2 * (m * t / 4) ≤ f x - f (-x) := by
    have h := hlo x (hS' _ hx) hl
    have hh := mul_le_mul hk h hm.le (by linarith : 0 ≤ k)
    rw [hform, hform, indicator_of_mem hx, indicator_of_notMem hy, hr.1 (-x) x (norm_neg _)]
    linarith [mul_le_mul_of_nonneg_right hh ht.le]
  have hlb : (volume.real (ball o r) / 4) ^ (1 / e.p) * (m * t / 4) ≤ firstDist e f := by
    apply projected_lower_bound he hr (fun _ _ h => extremal_orbit e ho he h) hf
      measurableSet_ball measure_ball_lt_top.ne (by positivity)
    intro x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpattern x hx
    refine ⟨step _ h₁ h₂ h₅, ?_⟩
    simpa only [neg_neg] using step _ h₃ (by simpa only [neg_neg] using h₄)
      (by simpa only [norm_neg] using h₆)
  have hv : 0 < volume.real (ball o r) :=
    ENNReal.toReal_pos (measure_ball_pos volume o hrr).ne' measure_ball_lt_top.ne
  have hpos : 0 < (volume.real (ball o r) / 4) ^ (1 / e.p) * (m * t / 4) := by positivity
  exact ⟨f, hmeas, hnn, hu, hpos.trans_le hlb, (hub.trans_lt hlt).trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hlb hs.le) hc.le)⟩

/-! Transport the construction to a prescribed optimal partner. -/

private def rescale (ρ : ℝ) (a : Space n) (p : ℝ) (f : Space n → ℝ) : Space n → ℝ :=
  fun x => ρ ^ ((n : ℝ) / p) * f (ρ • (x - a))

private lemma rescale_inverse {ρ : ℝ} (hρ : 0 < ρ) (a : Space n) (p : ℝ) (f : Space n → ℝ) :
    rescale ρ⁻¹ (-(ρ • a)) p (rescale ρ a p f) = f := by
  funext x
  unfold rescale
  rw [smul_sub ρ, smul_inv_smul₀ hρ.ne', sub_neg_eq_add, add_sub_cancel_right,
    Real.inv_rpow hρ.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hρ _).ne']

private lemma rescale_norm {ρ p : ℝ} (hρ : 0 < ρ) (a : Space n) (hp : 0 < p) (f : Space n → ℝ) :
    eLpNorm (rescale ρ a p f) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume := by
  have hp' := (ENNReal.ofReal_pos.mpr hp).ne'
  let D := fun x => ‖f x‖ₑ ^ p
  have h (x) : ‖rescale ρ a p f x‖ₑ ^ p =
      ENNReal.ofReal (ρ ^ (n : ℝ)) * D (ρ • (x - a)) := by
    unfold rescale D
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      Real.enorm_eq_ofReal (Real.rpow_pos_of_pos hρ _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hρ _).le hp.le,
      ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ hp.ne']
  have hs : (∫⁻ x, D (ρ • x)) =
      ENNReal.ofReal |(ρ ^ n)⁻¹| * ∫⁻ x, D x := by
    simpa only [zero_add, Space, finrank_euclideanSpace_fin] using
      Measure.lintegral_comp_add_smul (volume : Measure (Space n)) D 0 hρ.ne'
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self (fun x => D (ρ • x)) a, hs,
    abs_of_pos (inv_pos.mpr (pow_pos hρ n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hρ _).le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_pos hρ n).ne', ENNReal.ofReal_one, one_mul]

private lemma rescale_pos_unit {ρ p : ℝ} (hρ : 0 < ρ) (a : Space n) (hp : 0 < p)
    {f : Space n → ℝ} (hm : AEMeasurable f volume) (hn : ∀ᵐ x, 0 ≤ f x)
    (hu : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    AEMeasurable (rescale ρ a p f) volume ∧ (∀ᵐ x, 0 ≤ rescale ρ a p f x) ∧
      eLpNorm (rescale ρ a p f) (ENNReal.ofReal p) volume = 1 := by
  have mp : Measure.QuasiMeasurePreserving (fun x => ρ • (x - a)) volume volume :=
    (Measure.quasiMeasurePreserving_smul volume hρ.ne').comp
      (measurePreserving_sub_right volume a).quasiMeasurePreserving
  exact ⟨aemeasurable_const.mul (hm.comp_quasiMeasurePreserving mp),
    (mp.ae hn).mono fun _ hx => mul_nonneg (Real.rpow_nonneg hρ.le _) hx,
    (rescale_norm hρ a hp f).trans hu⟩

private lemma rescale_value (e : BareExponents n) {ρ : ℝ} (hρ : 0 < ρ) {a : Space n}
    (ha : 0 < e.β + e.γ → a = 0) (f g : Space n → ℝ) :
    swFunctional n e.α e.β e.γ (rescale ρ a e.p f) (rescale ρ a e.q g) =
      swFunctional n e.α e.β e.γ f g := by
  have fac : ρ ^ ((n : ℝ) / e.p) * ρ ^ ((n : ℝ) / e.q) * ρ ^ (e.a + e.b) =
      ρ ^ (n : ℝ) * ρ ^ (n : ℝ) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ, e.a_eq, e.b_eq]
    congr 1
    ring
  unfold swFunctional
  conv_rhs => rw [← pull_integral hρ a]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← pull_integral hρ a (fun y => f (ρ • (x - a)) * g y * swKernel n e.α e.β e.γ (ρ • (x - a)) y),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [rescale]
  rw [← swKernel_swap e.α e.β e.γ y x, kernel_scale e hρ ha,
    swKernel_swap e.α e.β e.γ (ρ • (y - a)) (ρ • (x - a))]
  linear_combination (f (ρ • (x - a)) * g (ρ • (y - a)) *
    swKernel n e.α e.β e.γ (ρ • (x - a)) (ρ • (y - a))) * fac

private lemma rescale_extremal {e : BareExponents n} {ρ : ℝ} (hρ : 0 < ρ) {a : Space n}
    (ha : 0 < e.β + e.γ → a = 0) {F G : Space n → ℝ} (he : IsBareExtremal e F G) :
    IsBareExtremal e (rescale ρ a e.p F) (rescale ρ a e.q G) := by
  obtain ⟨hm, hn, hu⟩ := rescale_pos_unit hρ a e.p_pos he.1 he.2.2.1 he.2.2.2.2.1
  obtain ⟨hm', hn', hu'⟩ := rescale_pos_unit hρ a e.q_pos he.2.1 he.2.2.2.1 he.2.2.2.2.2.1
  apply (isBareExtremal_iff_global_extremal e ..).mpr
  refine ⟨(unitPair_iff_eLpNorm_eq_one e ..).mpr ⟨hm, hm', hu, hu'⟩, hn.and hn', ?_⟩
  intro z hz
  rw [← swFunctional_eq_global_pairing e (rescale ρ a e.p F) (rescale ρ a e.q G),
    rescale_value e hρ ha, swFunctional_eq_global_pairing]
  exact ((isBareExtremal_iff_global_extremal e ..).mp he).2.2 z hz

private lemma rescale_dist (e : BareExponents n) {ρ : ℝ} (hρ : 0 < ρ) {a : Space n}
    (ha : 0 < e.β + e.γ → a = 0) (f : Space n → ℝ) :
    firstDist e (rescale ρ a e.p f) = firstDist e f := by
  have step {r : ℝ} (hr : 0 < r) {b : Space n} (hb : 0 < e.β + e.γ → b = 0)
      (u : Space n → ℝ) : firstDist e (rescale r b e.p u) ≤ firstDist e u := by
    obtain ⟨F, G, he, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
    unfold firstDist
    refine le_csInf ⟨_, F, G, he, rfl⟩ ?_
    rintro _ ⟨H, K, h, rfl⟩
    have heq : rescale r b e.p u - rescale r b e.p H = rescale r b e.p (u - H) := by
      ext x
      simp only [rescale, Pi.sub_apply, mul_sub]
    refine csInf_le ⟨0, ?_⟩ ⟨_, _, rescale_extremal hr hb h, ?_⟩
    · rintro _ ⟨_, _, _, rfl⟩
      exact ENNReal.toReal_nonneg
    · rw [heq, rescale_norm hr b e.p_pos]
  refine le_antisymm (step hρ ha f) ?_
  have h := step (inv_pos.mpr hρ) (b := -(ρ • a)) (fun hw => by simp [ha hw]) (rescale ρ a e.p f)
  rwa [rescale_inverse hρ] at h

private lemma sharp_with_partner {e : BareExponents n} (ho : e.α ≤ 2)
    {F G : Space n → ℝ} (he : IsBareExtremal e F G)
    {s c : ℝ} (hs : 0 < s) (hs' : s < max 2 e.p) (hc : 0 < c) :
    ∃ f : Space n → ℝ, AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ 0 < firstDist e f ∧
      bianchiEgnellDeficit e f G < c * firstDist e f ^ s := by
  obtain ⟨F₀, G₀, he₀, hr, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨ρ, a, hρ, ha, _, hG⟩ := extremal_orbit e ho he₀ he
  obtain ⟨f, hfm, hfn, hfu, hd, hlt⟩ := sharp_radial ho he₀ hr hs hs' hc
  obtain ⟨hm, hn, hu⟩ := rescale_pos_unit hρ a e.p_pos hfm hfn hfu
  refine ⟨rescale ρ a e.p f, hm, hn, hu, ?_⟩
  rw [rescale_dist e hρ ha]
  have heq : swFunctional n e.α e.β e.γ (rescale ρ a e.p f) G =
      swFunctional n e.α e.β e.γ f G₀ := by
    refine Eq.trans ?_ (rescale_value e hρ ha f G₀)
    exact integral_congr_ae (ae_of_all _ fun _ =>
      integral_congr_ae (hG.mono fun y hy => by dsimp only [rescale]; rw [hy]))
  refine ⟨hd, ?_⟩
  rwa [bianchiEgnellDeficit, heq]

/-- A positive distance on the unit sphere is at most two. This lets us state
failure even for nonpositive powers without evaluating at zero. -/
private lemma sharp_any_power {e : BareExponents n} (ho : e.α ≤ 2)
    {F G : Space n → ℝ} (he : IsBareExtremal e F G)
    {θ c : ℝ} (hθ : θ < max 2 e.p) (hc : 0 < c) :
    ∃ f : Space n → ℝ, AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ 0 < firstDist e f ∧
      bianchiEgnellDeficit e f G < c * firstDist e f ^ θ := by
  let s := max 1 θ
  have hs : s < max 2 e.p := max_lt (lt_max_of_lt_left (by norm_num)) hθ
  have hsc : 0 < c / (2 : ℝ) ^ (s - θ) := by positivity
  obtain ⟨f, hm, hn, hu, hd, hlt⟩ :=
    sharp_with_partner ho he (lt_max_of_lt_left zero_lt_one) hs hsc
  have hd' : firstDist e f ≤ 2 := by
    have hle := eLpNorm_sub_le hm.aestronglyMeasurable he.1.aestronglyMeasurable
      (ENNReal.one_le_ofReal.mpr e.hp.le)
    rw [hu, he.2.2.2.2.1, one_add_one_eq_two] at hle
    unfold firstDist
    refine le_trans (b := (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal) ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨F, G, he, rfl⟩
      rintro _ ⟨_, _, _, rfl⟩
      exact ENNReal.toReal_nonneg
    · simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hle
  refine ⟨f, hm, hn, hu, hd, hlt.trans_le ?_⟩
  have hpow := Real.rpow_le_rpow hd.le hd' (sub_nonneg.mpr (le_max_right 1 θ))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * firstDist e f ^ s = c * firstDist e f ^ θ * firstDist e f ^ (s - θ) := by
         rw [mul_assoc, ← Real.rpow_add hd, show θ + (s - θ) = s by ring]
       _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- First-slot sharpness for any prescribed optimal second slot. The infimum is
over all first components of extremizers, even those paired with a different
second component. Every proposed positive constant has a counterexample. -/
theorem bare_theorem_4_power_sharpness_p (e : BareExponents n) (ho : e.α ≤ 2)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (he : IsBareExtremal e F G)
    (θ : ℝ) (hθ : θ < max 2 e.p) (c : ℝ) (hc : 0 < c) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
      let d := sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
        d = (eLpNorm (f - H) (ENNReal.ofReal e.p) volume).toReal}
      0 < d ∧ 1 - |∫ x, ∫ y, f x * G y * swKernel n e.α e.β e.γ x y| /
        (sharpSWConstant e).toReal < c * d ^ θ :=
  sharp_any_power ho he hθ hc

/-- Second-slot sharpness for any prescribed optimal first slot. -/
theorem bare_theorem_4_power_sharpness_q (e : BareExponents n) (ho : e.α ≤ 2)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (he : IsBareExtremal e F G)
    (θ : ℝ) (hθ : θ < max 2 e.q) (c : ℝ) (hc : 0 < c) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, AEMeasurable g volume ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
      let d := sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
        d = (eLpNorm (g - K) (ENNReal.ofReal e.q) volume).toReal}
      0 < d ∧ 1 - |∫ x, ∫ y, F x * g y * swKernel n e.α e.β e.γ x y| /
        (sharpSWConstant e).toReal < c * d ^ θ := by
  obtain ⟨g, hm, hn, hu, hd, hlt⟩ :=
    sharp_any_power (e := swapExponents e) ho ((isBareExtremal_swap e F G).mpr he) hθ hc
  have heq : firstDist (swapExponents e) g =
      sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
        d = (eLpNorm (g - K) (ENNReal.ofReal e.q) volume).toReal} := by
    unfold firstDist
    congr 1
    ext d
    constructor
    · rintro ⟨K, H, h, rfl⟩
      exact ⟨H, K, (isBareExtremal_swap e H K).mp h, rfl⟩
    · rintro ⟨H, K, h, rfl⟩
      exact ⟨K, H, (isBareExtremal_swap e H K).mpr h, rfl⟩
  have hF : MemLp F (ENNReal.ofReal e.p) volume :=
    ⟨he.1.aestronglyMeasurable, he.2.2.2.2.1.trans_lt ENNReal.one_lt_top⟩
  have hg : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hm.aestronglyMeasurable, hu.trans_lt ENNReal.one_lt_top⟩
  rw [bianchiEgnellDeficit_swap e hF hg, heq] at hlt
  exact ⟨g, hm, hn, hu, heq ▸ hd, hlt⟩

/-- Consequently there is no global one-coordinate lower estimate with a
smaller exponent, even on the nonnegative unit spheres. -/
theorem bare_theorem_4_power_sharpness_no_constants (e : BareExponents n) (ho : e.α ≤ 2) :
    let unit := fun f g : EuclideanSpace ℝ (Fin n) → ℝ =>
      AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1
    (∀ θ : ℝ, θ < max 2 e.p → ¬ ∃ c > (0 : ℝ), ∀ f g, unit f g →
      c * (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧
        d = (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal}) ^ θ ≤
          bianchiEgnellDeficit e f g) ∧
    (∀ θ : ℝ, θ < max 2 e.q → ¬ ∃ c > (0 : ℝ), ∀ f g, unit f g →
      c * (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧
        d = (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal}) ^ θ ≤
          bianchiEgnellDeficit e f g) := by
  obtain ⟨F, G, he, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  constructor
  · rintro θ hθ ⟨c, hc, h⟩
    obtain ⟨f, hm, hn, hu, _, hlt⟩ := bare_theorem_4_power_sharpness_p e ho he θ hθ c hc
    exact hlt.not_ge (h f G ⟨hm, he.2.1, hn, he.2.2.2.1, hu, he.2.2.2.2.2.1⟩)
  · rintro θ hθ ⟨c, hc, h⟩
    obtain ⟨g, hm, hn, hu, _, hlt⟩ := bare_theorem_4_power_sharpness_q e ho he θ hθ c hc
    exact hlt.not_ge (h F g ⟨he.1, hm, he.2.2.1, hn, he.2.2.2.2.1, hu⟩)

/-! ## Theorem 4. The joint infimum for the three scalar classes -/

private lemma complex_unit {p : ℝ} {f : Space n → ℝ} (hm : AEMeasurable f volume)
    (hf : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    AEMeasurable (fun x => (f x : ℂ)) volume ∧
    eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume = 1 :=
  ⟨Complex.continuous_ofReal.measurable.comp_aemeasurable hm,
    (eLpNorm_congr_norm_ae (ae_of_all _ fun x => Complex.norm_real (f x))).trans hf⟩

private lemma real_and_complex_ext {e : BareExponents n} {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) :
    ComplexExt.IsSignedRealBareExtremal e F G ∧
    ComplexExt.IsComplexBareExtremal e (fun x => (F x : ℂ)) (fun y => (G y : ℂ)) := by
  obtain ⟨hm, hm', hn, hn', hf, hg, he⟩ := h
  have hF : MemLp F (ENNReal.ofReal e.p) volume :=
    ⟨hm.aestronglyMeasurable, hf.trans_lt ENNReal.one_lt_top⟩
  have hG : MemLp G (ENNReal.ofReal e.q) volume :=
    ⟨hm'.aestronglyMeasurable, hg.trans_lt ENNReal.one_lt_top⟩
  rw [ComplexExt.swFunctionalENNReal_eq_ofReal_swFunctional e hF hG hn hn'] at he
  have hp := ComplexExt.sharpSWConstant_pos e
  rw [← he, ENNReal.ofReal_pos] at hp
  have hR : ‖swFunctional n e.α e.β e.γ F G‖ₑ = sharpSWConstant e := by
    rw [← ofReal_norm, Real.norm_of_nonneg hp.le, he]
  obtain ⟨hFm, hFn⟩ := complex_unit hm hf
  obtain ⟨hGm, hGn⟩ := complex_unit hm' hg
  refine ⟨⟨hm, hm', hf, hg, hR⟩, hFm, hGm, hFn, hGn, ?_⟩
  rw [ComplexExt.swFunctionalComplex_ofReal e (ComplexExt.swProd_real_integrable_of_memLp e hF hG),
    ← ofReal_norm, Complex.norm_real, ofReal_norm, hR]

private lemma modulus_power_le {E : Type*} [NormedAddCommGroup E]
    {u F : Space n → E} {f : Space n → ℝ} {p s : ℝ} (hs : 0 ≤ s)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hF : MemLp F (ENNReal.ofReal p) volume)
    (he : ∀ᵐ x, ‖u x‖ = f x) :
    (eLpNorm (f - fun x => ‖F x‖) (ENNReal.ofReal p) volume).toReal ^ s ≤
    (eLpNorm (u - F) (ENNReal.ofReal p) volume).toReal ^ s := by
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (hu.sub hF).2.ne (eLpNorm_mono_ae ?_)) hs
  filter_upwards [he] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, ← hx, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le (u x) (F x)

/-- Taking moduli maps every competitor into the nonnegative extremizer set
and is contractive in both coordinates. This also handles independent phases. -/
private lemma lift_inf {E : Type*} [NormedAddCommGroup E] {e : BareExponents n}
    {f g : Space n → ℝ} {u v : Space n → E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : MemLp u (ENNReal.ofReal e.p) volume) (hv : MemLp v (ENNReal.ofReal e.q) volume)
    (hu' : ∀ᵐ x, ‖u x‖ = f x) (hv' : ∀ᵐ x, ‖v x‖ = g x)
    (M : (Space n → E) → (Space n → E) → Prop) (hne : ∃ F G, M F G)
    (hm : ∀ F G, M F G → MemLp F (ENNReal.ofReal e.p) volume ∧
      MemLp G (ENNReal.ofReal e.q) volume ∧ IsBareExtremal e (fun x => ‖F x‖) (fun y => ‖G y‖)) :
    powerDistanceAt e s t f g ≤
      sInf {d : ℝ | ∃ F G, M F G ∧ d =
        (eLpNorm (u - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
        (eLpNorm (v - G) (ENNReal.ofReal e.q) volume).toReal ^ t} := by
  obtain ⟨F₀, G₀, h₀⟩ := hne
  refine le_csInf ⟨_, F₀, G₀, h₀, rfl⟩ ?_
  rintro _ ⟨F, G, hFG, rfl⟩
  obtain ⟨hF, hG, he⟩ := hm _ _ hFG
  refine le_trans ?_ (add_le_add (modulus_power_le hs hu hF hu') (modulus_power_le ht hv hG hv'))
  unfold powerDistanceAt
  refine csInf_le ⟨0, ?_⟩ ⟨_, _, he, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

private lemma joint_counterexample (e : BareExponents n) (ho : e.α ≤ 2)
    {s t c : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s < max 2 e.p ∨ t < max 2 e.q) (hc : 0 < c) :
    ∃ f g, NonnegativeUnit e f g ∧ bianchiEgnellDeficit e f g < c * powerDistanceAt e s t f g := by
  obtain ⟨F, G, he, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  rcases h with h | h
  · obtain ⟨f, hm, hn, hu, hd, hlt⟩ := bare_theorem_4_power_sharpness_p e ho he s h c hc
    refine ⟨f, G, ⟨hm, he.2.1, hn, he.2.2.2.1, hu, he.2.2.2.2.2.1⟩, ?_⟩
    refine hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hc.le)
    unfold powerDistanceAt
    refine le_csInf ⟨_, F, G, he, rfl⟩ ?_
    rintro _ ⟨H, K, hHK, rfl⟩
    refine le_add_of_le_of_nonneg (Real.rpow_le_rpow hd.le ?_ hs.le)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    refine csInf_le ⟨0, ?_⟩ ⟨H, K, hHK, rfl⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact ENNReal.toReal_nonneg
  · obtain ⟨g, hm, hn, hu, hd, hlt⟩ := bare_theorem_4_power_sharpness_q e ho he t h c hc
    refine ⟨F, g, ⟨he.1, hm, he.2.2.1, hn, he.2.2.2.2.1, hu⟩, ?_⟩
    refine hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hc.le)
    unfold powerDistanceAt
    refine le_csInf ⟨_, F, G, he, rfl⟩ ?_
    rintro _ ⟨H, K, hHK, rfl⟩
    refine le_add_of_nonneg_of_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_le_rpow hd.le ?_ ht.le)
    refine csInf_le ⟨0, ?_⟩ ⟨H, K, hHK, rfl⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact ENNReal.toReal_nonneg

/-- Reducing either exponent destroys the global estimate, simultaneously in all
three scalar classes. The signed and complex infima allow every maximizing pair,
including arbitrary independent signs or phases. The same nonnegative pair works
in all three inequalities, for any positive value of the other exponent. -/
theorem bare_theorem_4_power_sharpness_full (e : BareExponents n) (ho : e.α ≤ 2)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : s < max 2 e.p ∨ t < max 2 e.q)
    (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
      (bianchiEgnellDeficit e f g < c * sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧ d =
        (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
        (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal ^ t}) ∧
      (bianchiEgnellDeficit e f g < c * sInf {d : ℝ | ∃ F G : EuclideanSpace ℝ (Fin n) → ℝ,
        (AEMeasurable F volume ∧ AEMeasurable G volume ∧
         eLpNorm F (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm G (ENNReal.ofReal e.q) volume = 1 ∧
         ‖swFunctional n e.α e.β e.γ F G‖ₑ = sharpSWConstant e) ∧ d =
          (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
          (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal ^ t}) ∧
      let J := fun F G : EuclideanSpace ℝ (Fin n) → ℂ =>
        ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          F z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * G z.2 ∂volume.prod volume
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      AEMeasurable u volume ∧ AEMeasurable v volume ∧
      eLpNorm u (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm v (ENNReal.ofReal e.q) volume = 1 ∧
      1 - ‖J u v‖ / (sharpSWConstant e).toReal <
        c * sInf {d : ℝ | ∃ F G : EuclideanSpace ℝ (Fin n) → ℂ,
          (AEMeasurable F volume ∧ AEMeasurable G volume ∧
           eLpNorm F (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm G (ENNReal.ofReal e.q) volume = 1 ∧
           ‖J F G‖ₑ = sharpSWConstant e) ∧ d =
            (eLpNorm (u - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
            (eLpNorm (v - G) (ENNReal.ofReal e.q) volume).toReal ^ t} := by
  obtain ⟨f, g, hunit, hlt⟩ := joint_counterexample e ho hs ht h hc
  obtain ⟨hm, hm', hn, hn', hf, hg⟩ := hunit
  have hF : MemLp f (ENNReal.ofReal e.p) volume :=
    ⟨hm.aestronglyMeasurable, hf.trans_lt ENNReal.one_lt_top⟩
  have hG : MemLp g (ENNReal.ofReal e.q) volume :=
    ⟨hm'.aestronglyMeasurable, hg.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨_, _, F₀, G₀, _, he, _⟩ := bare_extremal_witness e
  obtain ⟨hR, hC⟩ := real_and_complex_ext he
  obtain ⟨hum, hu⟩ := complex_unit hm hf
  obtain ⟨hvm, hv⟩ := complex_unit hm' hg
  refine ⟨f, g, hm, hm', hn, hn', hf, hg, hlt, ?_, hum, hvm, hu, hv, ?_⟩
  · refine hlt.trans_le (mul_le_mul_of_nonneg_left (lift_inf hs.le ht.le hF hG
      (hn.mono fun _ hx => Real.norm_of_nonneg hx) (hn'.mono fun _ hy => Real.norm_of_nonneg hy)
      (ComplexExt.IsSignedRealBareExtremal e) ⟨F₀, G₀, hR⟩ ?_) hc.le)
    intro F G hFG
    refine ⟨⟨hFG.1.aestronglyMeasurable, hFG.2.2.1.trans_lt ENNReal.one_lt_top⟩,
      ⟨hFG.2.1.aestronglyMeasurable, hFG.2.2.2.1.trans_lt ENNReal.one_lt_top⟩, ?_⟩
    simpa only [Real.norm_eq_abs] using (ComplexExt.real_extremal_sign_rigidity e hFG).1
  · have hu' : MemLp (fun x => (f x : ℂ)) (ENNReal.ofReal e.p) volume :=
      ⟨hum.aestronglyMeasurable, hu.trans_lt ENNReal.one_lt_top⟩
    have hv' : MemLp (fun x => (g x : ℂ)) (ENNReal.ofReal e.q) volume :=
      ⟨hvm.aestronglyMeasurable, hv.trans_lt ENNReal.one_lt_top⟩
    have heq : ComplexExt.complexDeficit e (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) =
        bianchiEgnellDeficit e f g := by
      unfold ComplexExt.complexDeficit bianchiEgnellDeficit
      rw [ComplexExt.norm_swFunctionalComplex_ofReal e (ComplexExt.swProd_real_integrable_of_memLp e hF hG)]
    refine (heq.trans_lt hlt).trans_le (mul_le_mul_of_nonneg_left (lift_inf hs.le ht.le hu' hv'
      (hn.mono fun x hx => (Complex.norm_real (f x)).trans (Real.norm_of_nonneg hx))
      (hn'.mono fun y hy => (Complex.norm_real (g y)).trans (Real.norm_of_nonneg hy))
      (ComplexExt.IsComplexBareExtremal e) ⟨_, _, hC⟩ ?_) hc.le)
    intro F G hFG
    exact ⟨⟨hFG.1.aestronglyMeasurable, hFG.2.2.1.trans_lt ENNReal.one_lt_top⟩,
      ⟨hFG.2.1.aestronglyMeasurable, hFG.2.2.2.1.trans_lt ENNReal.one_lt_top⟩,
      (ComplexExt.complex_extremal_phase_rigidity e hFG).1⟩

end HlsLean.BareExtras

/-! ## Kernel and signature audit

Check every local declaration, including private proofs. The manifest is also
checked against the public theorem names, so a missing or an unlisted export fails
the build. No type dependency is accepted merely by looking at its namespace.
-/

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.BareExtras.bare_sharpSWConstant_pos_and_lt_top,
    `HlsLean.BareExtras.bare_extremal_witness,
    `HlsLean.BareExtras.bare_liebBubble_witness,
    `HlsLean.BareExtras.witness_1d_weighted_sublinear,
    `HlsLean.BareExtras.witness_1d_unweighted,
    `HlsLean.BareExtras.witness_low_order_weighted_superlinear,
    `HlsLean.BareExtras.witness_low_order_unweighted_sublinear,
    `HlsLean.BareExtras.witness_high_order_weighted,
    `HlsLean.BareExtras.witness_high_order_unweighted,
    `HlsLean.BareExtras.witness_critical_alpha_two_sublinear,
    `HlsLean.BareExtras.witness_linear_boundary,
    `HlsLean.BareExtras.bare_theorem_3i_superlinear_classification,
    `HlsLean.BareExtras.bare_superlinear_radial_morse,
    `HlsLean.BareExtras.bare_theorem_2_superlinear_nondegeneracy_unconditional,
    `HlsLean.BareExtras.bare_theorem_4_power_sharpness_p,
    `HlsLean.BareExtras.bare_theorem_4_power_sharpness_q,
    `HlsLean.BareExtras.bare_theorem_4_power_sharpness_full,
    `HlsLean.BareExtras.bare_theorem_4_power_sharpness_nonnegative,
    `HlsLean.BareExtras.bare_theorem_4_power_sharpness_no_constants
  ]
  unless targets.toList.Nodup do throwError "Duplicate theorem in audit"
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := info then throwError "Forbidden local postulate {name}"
    let deps ← collectAxioms name
    for a in deps do
      unless allowed.contains a do throwError "Forbidden dependency {a} in {name}"
    -- Unfolding an imported definition may generate its equation lemmas locally.
    -- Check their dependencies too, but count exports in this module's namespace.
    if let .thmInfo _ := info then
      if (`HlsLean.BareExtras).isPrefixOf name && !name.isInternal && !targets.contains name then
        throwError "Unlisted public theorem {name}"
  for name in targets do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Expected a local theorem {name}"
    for c in decl.type.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "Unknown or local type constant {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Forbidden type dependency {m} / {c} in {name}"
    let deps ← collectAxioms name
    unless allowed.all deps.contains do throwError "Unexpected dependencies for {name} {deps}"
  logInfo m!"BareSurfaceExtras checked {targets.size} public types and {count} local declarations. Each public theorem depends on exactly {allowed}."
