import HlsLean.BareDefinitions
import HlsLean.Foundations.UnconditionalPath
import HlsLean.Foundations.SmoothDependence
import HlsLean.Foundations.EdgeExtraction

/-!
# Bare-Mathlib Unification Bridge (`HlsLean.Foundations.BareBridge`)

This internal bridge module connects the compiled Phase-1 and Phase-2 foundational modules
(`UnconditionalPath`, `SmoothDependence`, `EdgeExtraction`, `StabilityFull`, `HLSBound`,
`LiebExistence`, `LeftEdgeGap`) to pure bare-Mathlib statements over `EuclideanSpace ℝ (Fin n)`,
`MeasureTheory.volume`, `eLpNorm`, and Bochner integrals `∫`, eliminating all internal
representation wrappers (`RadialData`, `TailsAndChart.Fields`, `Physical`, `Path`, `Anchor`,
`Representatives`) from the final theorem conclusions.

Every theorem in this file is proved strictly from Mathlib4 and the compiled `HlsLean.Foundations`
modules with zero placeholders, zero admits, zero native_decide, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ZeroAtInfty RealInnerProductSpace InnerProduct

namespace HlsLean.BareBridge

open HlsLean HlsLean.Global HlsLean.OddReflection HlsLean.Unconditional

/-! ## Section 1: Pure Bare-Mathlib Norm, Orbit, and Translation Helpers -/

/-- Exact equivalence between `MemLp f (.ofReal p) volume ∧ (∫ x, |f x|^p) = 1` and
`AEStronglyMeasurable f volume ∧ eLpNorm f (.ofReal p) volume = 1` for every `0 < p`. -/
theorem memLp_unit_iff_eLpNorm {n : ℕ} {p : ℝ} (hp : 0 < p) {f : Space n → ℝ} :
    (MemLp f (ENNReal.ofReal p) volume ∧ (∫ x, |f x| ^ p) = 1) ↔
      (AEStronglyMeasurable f volume ∧ eLpNorm f (ENNReal.ofReal p) volume = 1) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  constructor
  · rintro ⟨hmem, hint⟩
    refine ⟨hmem.1, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, hto]
    have hi : Integrable (fun x => |f x| ^ p) volume := by
      simpa only [Real.norm_eq_abs, hto] using hmem.integrable_norm_rpow hp_ne hp_top
    have hlint : (∫⁻ x, ‖f x‖ₑ ^ p) = ENNReal.ofReal (∫ x, |f x| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hlint, hint, ENNReal.ofReal_one, ENNReal.one_rpow]
  · rintro ⟨haesm, hnorm⟩
    have hlt : eLpNorm f (ENNReal.ofReal p) volume < ⊤ := hnorm.symm ▸ ENNReal.one_lt_top
    have hmem : MemLp f (ENNReal.ofReal p) volume := ⟨haesm, hlt⟩
    refine ⟨hmem, ?_⟩
    have hi : Integrable (fun x => |f x| ^ p) volume := by
      simpa only [Real.norm_eq_abs, hto] using hmem.integrable_norm_rpow hp_ne hp_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, hto] at hnorm
    have hpow := congrArg (fun t : ℝ≥0∞ => t ^ p) hnorm
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at hpow
    have hlint : (∫⁻ x, ‖f x‖ₑ ^ p) = ENNReal.ofReal (∫ x, |f x| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hlint] at hpow
    exact ENNReal.ofReal_eq_one.mp hpow

/-- Reflexivity of the physical symmetry orbit `e.orbit a b`. -/
theorem orbit_refl {n : ℕ} (e : Exponents n) (a b : ℝ) (u : Pair n) :
    e.orbit a b u u :=
  ⟨1, one_pos, 0, fun _ => rfl,
    ae_of_all _ fun x => by simp,
    ae_of_all _ fun x => by simp⟩

/-- Symmetry of the physical symmetry orbit `e.orbit a b`. -/
theorem orbit_symm {n : ℕ} (e : Exponents n) {a b : ℝ} {u v : Pair n}
    (h : e.orbit a b u v) : e.orbit a b v u := by
  obtain ⟨ρ, hρ, x₀, hx₀, h1, h2⟩ := h
  have hmp : Measure.QuasiMeasurePreserving (fun x : Space n => ρ⁻¹ • x + x₀) volume volume := by
    have hsm : Measure.QuasiMeasurePreserving (fun x : Space n => ρ⁻¹ • x) volume volume := by
      refine ⟨measurable_const_smul ρ⁻¹, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_pos.mpr hρ).ne']
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (measurePreserving_add_right volume x₀).quasiMeasurePreserving.comp hsm
  refine ⟨ρ⁻¹, inv_pos.mpr hρ, -(ρ • x₀), fun hw => by simp [hx₀ hw], ?_, ?_⟩
  · filter_upwards [hmp.ae h1] with x hx
    have heq : ρ • (ρ⁻¹ • x + x₀ - x₀) = x := by
      rw [add_sub_cancel_right, smul_inv_smul₀ hρ.ne']
    rw [heq] at hx
    have harg : ρ⁻¹ • (x - -(ρ • x₀)) = ρ⁻¹ • x + x₀ := by
      rw [sub_neg_eq_add, smul_add, inv_smul_smul₀ hρ.ne']
    rw [harg, hx, ← mul_assoc, Real.inv_rpow hρ.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ a).ne', one_mul]
  · filter_upwards [hmp.ae h2] with x hx
    have heq : ρ • (ρ⁻¹ • x + x₀ - x₀) = x := by
      rw [add_sub_cancel_right, smul_inv_smul₀ hρ.ne']
    rw [heq] at hx
    have harg : ρ⁻¹ • (x - -(ρ • x₀)) = ρ⁻¹ • x + x₀ := by
      rw [sub_neg_eq_add, smul_add, inv_smul_smul₀ hρ.ne']
    rw [harg, hx, ← mul_assoc, Real.inv_rpow hρ.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hρ b).ne', one_mul]

/-- Transitivity of the physical symmetry orbit `e.orbit a b`. -/
theorem orbit_trans {n : ℕ} (e : Exponents n) {a b : ℝ} {u v w : Pair n}
    (h1 : e.orbit a b u v) (h2 : e.orbit a b v w) : e.orbit a b u w := by
  obtain ⟨ρ₁, hρ₁, x₁, hx₁, hu1, hu2⟩ := h1
  obtain ⟨ρ₂, hρ₂, x₂, hx₂, hv1, hv2⟩ := h2
  have hmp : Measure.QuasiMeasurePreserving (fun x : Space n => ρ₂ • (x - x₂)) volume volume := by
    have hsm : Measure.QuasiMeasurePreserving (fun x : Space n => ρ₂ • x) volume volume := by
      refine ⟨measurable_const_smul ρ₂, ?_⟩
      rw [Measure.map_addHaar_smul volume hρ₂.ne']
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact hsm.comp (measurePreserving_sub_right volume x₂).quasiMeasurePreserving
  have harg : ∀ x : Space n,
      ρ₁ • (ρ₂ • (x - x₂) - x₁) = (ρ₁ * ρ₂) • (x - (x₂ + ρ₂⁻¹ • x₁)) := fun x => by
    rw [mul_smul]
    congr 1
    rw [smul_sub, smul_sub, smul_add, smul_inv_smul₀ hρ₂.ne', sub_add_eq_sub_sub]
  refine ⟨ρ₁ * ρ₂, mul_pos hρ₁ hρ₂, x₂ + ρ₂⁻¹ • x₁,
    fun hw => by simp [hx₁ hw, hx₂ hw], ?_, ?_⟩
  · filter_upwards [hv1, hmp.ae hu1] with x hxv hxu
    rw [hxv, hxu, ← mul_assoc, mul_comm (ρ₂ ^ a), ← Real.mul_rpow hρ₁.le hρ₂.le, harg]
  · filter_upwards [hv2, hmp.ae hu2] with x hxv hxu
    rw [hxv, hxu, ← mul_assoc, mul_comm (ρ₂ ^ b), ← Real.mul_rpow hρ₁.le hρ₂.le, harg]

/-- Translation invariance of the unweighted Euler–Lagrange system `e.solves`. -/
theorem solves_translate_unweighted {n : ℕ} (e : Exponents n) (hβ : e.β = 0) (hγ : e.γ = 0)
    {u : Pair n} (hu : e.solves u) (x₀ : Space n) :
    e.solves (fun x => u.1 (x + x₀), fun x => u.2 (x + x₀)) := by
  have hmp := measurePreserving_add_right (volume : Measure (Space n)) x₀
  refine ⟨hmp.quasiMeasurePreserving.ae hu.1,
    hu.2.1.comp_measurePreserving hmp,
    hu.2.2.1.comp_measurePreserving hmp, ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae hu.2.2.2.1] with x hx
    change u.1 (x + x₀) = e.potential e.β e.γ (fun y => u.2 (y + x₀) ^ e.Q) x
    rw [hx]
    unfold Exponents.potential riesz
    simp only [hβ, hγ, neg_zero, Real.rpow_zero, one_mul, mul_one]
    rw [← integral_add_right_eq_self (fun y => ‖x + x₀ - y‖ ^ (-((n : ℝ) - e.α)) * u.2 y ^ e.Q) x₀]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hsub : x + x₀ - (y + x₀) = x - y := by abel
    rw [hsub]
  · filter_upwards [hmp.quasiMeasurePreserving.ae hu.2.2.2.2] with x hx
    change u.2 (x + x₀) = e.potential e.γ e.β (fun y => u.1 (y + x₀) ^ e.P) x
    rw [hx]
    unfold Exponents.potential riesz
    simp only [hβ, hγ, neg_zero, Real.rpow_zero, one_mul, mul_one]
    rw [← integral_add_right_eq_self (fun y => ‖x + x₀ - y‖ ^ (-((n : ℝ) - e.α)) * u.1 y ^ e.P) x₀]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hsub : x + x₀ - (y + x₀) = x - y := by abel
    rw [hsub]

/-- Congruence of `e.solves` under a.e. equality of both components. -/
theorem solves_congr_ae {n : ℕ} (e : Exponents n) {u v : Pair n}
    (hu : e.solves u) (h1 : u.1 =ᵐ[volume] v.1) (h2 : u.2 =ᵐ[volume] v.2) :
    e.solves v := by
  refine ⟨?_, hu.2.1.ae_eq h1, hu.2.2.1.ae_eq h2, ?_, ?_⟩
  · filter_upwards [hu.1, h1, h2] with x hx h1x h2x
    rwa [← h1x, ← h2x]
  · refine h1.symm.trans (hu.2.2.2.1.trans (ae_of_all _ fun x => ?_))
    unfold Exponents.potential
    congr 1
    exact integral_congr_ae (h2.mono fun y hy => by dsimp only; rw [hy])
  · refine h2.symm.trans (hu.2.2.2.2.trans (ae_of_all _ fun x => ?_))
    unfold Exponents.potential
    congr 1
    exact integral_congr_ae (h1.mono fun y hy => by dsimp only; rw [hy])

/-! ## Section 2: Bare-Mathlib Euclidean Integral Realization of Radial Spectral Gaps -/

/-- Polar-log lift of measurable radial integrals from `D.μ` and `D.ν` to Euclidean space. -/
theorem radialLaw_lift_integral {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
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
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨_, _, _, _, _, _, hM_pos, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨hEtot_eq, _, _, _, _, _, _, _, _⟩ := optimizerOfFields_props E hx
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

/-- Polar identification of the adjoint weighted potential on bounded measurable radial perturbations. -/
theorem radialLaw_potential_action_right {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    ∀ (h : ℝ → ℝ), Measurable h → (∃ B, ∀ r, |h r| ≤ B) → ∀ z : Space n, z ≠ 0 →
      E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) z / V z =
        ∫ r, D.K r ‖z‖ * h r ∂D.μ := by
  intro U V h hh_m ⟨B, hhB⟩ z hz
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  obtain ⟨_, _, _, _, _, _, hM_pos, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨_, hRegU, hRegV, _, hrow2⟩ := solves_of_fiber E hx
  have hx1p : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2p : ∀ s, 0 < x.2 s := hx.2.2.1.pos
  set M := ∫ t, x.1 t ^ (E.P + 1)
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
    have hrev_G : ∀ w : ℝ,
        MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β) (SecantSpectrum.standardPole n) w =
          (cylOfExponents E).G (-w) := fun w => by
      dsimp only [cylOfExponents, MovingPlanes.sphericalLag]
      have hsym := Unconditional.sphericalLag_rev ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
        (SecantSpectrum.standardPole n) w
      simpa only [TailsAndChart.rev, MovingPlanes.sphericalLag] using hsym.symm
    have hmul_lag : Real.exp (-((n : ℝ) - E.α) * s) * MovingPlanes.B ((n : ℝ) - E.α) F (SecantSpectrum.standardPole n) s =
        Real.exp (-(E.b - E.γ) * s) * ∫ t, (cylOfExponents E).G (t - s) * (x.1 t ^ E.P * h (Real.exp t)) := by
      have hexp : -((n : ℝ) - E.α) * s = -(E.b - E.γ) * s + -(E.a - E.β) * s := by
        linear_combination s * hAB
      rw [hexp, Real.exp_add, mul_assoc, hlag]
      congr 1
      unfold MovingPlanes.lag
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [hrev_G (s - t), neg_sub]
    rw [hmul_lag]
    have h1 : ‖z‖ ^ (-E.γ) ≠ 0 := (Real.rpow_pos_of_pos hnz _).ne'
    have h2 : Real.exp (-(E.b - E.γ) * s) ≠ 0 := (Real.exp_pos _).ne'
    have h3 : x.2 s ≠ 0 := (hx2p s).ne'
    field_simp [h1, h2, h3]
  rw [hLHS, ← hsz]
  have hμ_eq : D.μ = Measure.map Real.exp
      (volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) := by
    rw [hD.left, hM_eq]; rfl
  have hw_m : Measurable (fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M)) :=
    ((x.1.continuous.measurable.pow_const _).div_const M).ennreal_ofReal
  have hm_t : Measurable (fun r => D.K r (Real.exp s) * h r) :=
    (D.measurable.of_uncurry_right).mul hh_m
  rw [hμ_eq, integral_map Real.measurable_exp.aemeasurable hm_t.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne s] with t hts
  have hker := hD.kernel t s hts
  dsimp only [TailsAndChart.fields] at hker
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx1p t) _).le hM_pos.le),
    hker, hM_eq, Real.rpow_add_one (hx1p t).ne']
  field_simp [hM_pos.ne', (hx1p t).ne', (hx2p s).ne']

/-- Exact Euclidean-space `L²` identification of mean, variance, and adjoint potential
energy for any bounded measurable radial perturbation at a fiber point `x`. -/
theorem radialLaw_quad_eq {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1))
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B)
    (h_L2 : Riesz.L2 D.μ) (hh_ae : (h_L2 : ℝ → ℝ) =ᵐ[D.μ] h) :
    let _ := D.probμ
    let _ := D.probν
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    let E_tot := ∫ y : Space n, U y ^ (E.P + 1)
    (∫ y : Space n, h ‖y‖ * U y ^ (E.P + 1)) = E_tot * ∫ r, (h_L2 : ℝ → ℝ) r ∂D.μ ∧
    (∫ y : Space n, h ‖y‖ ^ 2 * U y ^ (E.P + 1)) = E_tot * ‖h_L2‖ ^ 2 ∧
    (∫ w : Space n,
      (E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) w / V w) ^ 2 * V w ^ (E.Q + 1)) =
      E_tot * ‖(D.C†) h_L2‖ ^ 2 := by
  intro _ _ U V E_tot
  let _ := D.probμ
  let _ := D.probν
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hlift_μ, hlift_ν⟩ := radialLaw_lift_integral E hx D hD hM_eq
  have hpot_h := radialLaw_potential_action_right E hx D hD hM_eq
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

/-- Any nonzero centered eigenvector `d = pq • D.C ((D.C†) d)` at threshold `pq * D.second = 1`
has Hardy transform `Riesz.Dop D.μ d` equal to a nonzero scalar multiple of `D.principal`. -/
private lemma dop_eigen_eq_smul_principal (D : Global.RadialData) {pq : ℝ} (hpq : 1 < pq)
    (hm : pq * D.second = 1) {d : Riesz.L2 D.μ} (hd_ne : d ≠ 0)
    (hd_eig : d = pq • D.C ((D.C†) d)) :
    let _ := D.probμ
    let _ := D.atomμ
    ∃ c : ℝ, c ≠ 0 ∧ Riesz.Dop D.μ d = c • D.principal := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hcen_d : Riesz.Centered d := D.centered_eigen hpq.ne' hd_eig
  have hright_d : Riesz.Centered ((D.C†) d) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
      Riesz.row_unit D.law D.reprC, Riesz.unit_inner]
    exact hcen_d
  let u₀ : Riesz.L2 D.μ := Riesz.Dop D.μ d
  have hu₀_norm : ‖u₀‖ = ‖d‖ := by
    have h := (Riesz.lift_centered (Riesz.Dop D.μ d)).2
    rw [Riesz.Dop_inverse hcen_d] at h
    exact h.symm
  have hu₀_ne : u₀ ≠ 0 := fun h0 =>
    hd_ne (norm_eq_zero.mp (hu₀_norm.symm.trans (by rw [h0, norm_zero])))
  have hu₀_eig : u₀ = pq • D.T ((D.T†) u₀) := by
    simp only [u₀, Global.RadialData.T, Riesz.conjugate, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      Riesz.Dop_inverse hcen_d, Riesz.Dop_inverse hright_d]
    exact (congrArg (Riesz.Dop D.μ) hd_eig).trans (map_smul _ _ _)
  have hu₀_gram : D.T ((D.T†) u₀) = D.second • u₀ := by
    calc D.T ((D.T†) u₀) = (1 : ℝ) • D.T ((D.T†) u₀) := (one_smul _ _).symm
      _ = (D.second * pq) • D.T ((D.T†) u₀) := by rw [mul_comm, hm]
      _ = D.second • (pq • D.T ((D.T†) u₀)) := mul_smul _ _ _
      _ = D.second • u₀ := by rw [← hu₀_eig]
  have htop : D.T ((D.T†) D.principal) = D.second • D.principal :=
    Riesz.gram_top (Riesz.norm_positive D.reprT D.hardy_positive)
      D.principal_exists.choose_spec.1 D.principal_exists.choose_spec.2.2.1
  let c : ℝ := ⟪u₀, D.principal⟫
  let w : Riesz.L2 D.μ := u₀ - c • D.principal
  have hp1 : ‖D.principal‖ = 1 := D.principal_exists.choose_spec.1
  have hw_orth : ⟪w, D.principal⟫ = 0 := by
    simp only [w, c, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hp1, one_pow, mul_one, sub_self]
  have hw_gram : D.T ((D.T†) w) = D.second • w := by
    simp only [w, map_sub, map_smul, hu₀_gram, htop, smul_sub, smul_comm D.second]
  have hw_zero : w = 0 := by
    by_contra hw_ne
    let w' : Riesz.L2 D.μ := ‖w‖⁻¹ • w
    have hw'_norm : ‖w'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hw'_orth : ⟪w', D.principal⟫ = 0 := by
      rw [real_inner_smul_left, hw_orth, mul_zero]
    have hw'_gram : D.T ((D.T†) w') = D.second • w' := by
      simp only [w', map_smul, hw_gram, smul_comm D.second]
    have hw'_sq : ‖(D.T†) w'‖ ^ 2 = ‖D.T‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hw'_gram,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hw'_norm, one_pow, mul_one]
      rfl
    have hw'_eq : ‖(D.T†) w'‖ = ‖D.T‖ := by
      nlinarith [norm_nonneg ((D.T†) w'), norm_nonneg D.T]
    exact (D.principal_exists.choose_spec.2.2.2 w' hw'_norm hw'_orth).ne hw'_eq
  have hu₀_eq : u₀ = c • D.principal := sub_eq_zero.mp hw_zero
  exact ⟨c, fun hc0 => hu₀_ne (by rw [hu₀_eq, hc0, zero_smul]), hu₀_eq⟩

set_option maxHeartbeats 800000 in
/-- **Pure Bare-Mathlib Radial Spectral Gap & Dilation Mode Realization:**
Given any fiber point `x` with `RadialLaw` and `E.P * E.Q * D.second = 1`, `E.P * E.Q * D.third ≤ b`:
the explicit bounded dilation log-derivative `ψ(r) = (x.1' / x.1)(log r)` is nonzero, centered,
saturates `P * Q * λ₂ = 1` in Euclidean integrals, and EVERY bounded measurable radial perturbation
orthogonal to `{1, ψ}` in `L²(U^{P+1} dx)` satisfies the strict spectral gap `≤ b`. -/
theorem radial_spectral_gap_of_law {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1))
    (hm : E.P * E.Q * D.second = 1) {b : ℝ} (hb : E.P * E.Q * D.third ≤ b) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : Space n, ψ ‖y‖ ^ 2 * U y ^ (E.P + 1)) ∧
      (∫ y : Space n, ψ ‖y‖ * U y ^ (E.P + 1)) = 0 ∧
      E.P * E.Q *
        (∫ w : Space n,
          (E.potential E.γ E.β (fun y => U y ^ E.P * ψ ‖y‖) w / V w) ^ 2 * V w ^ (E.Q + 1)) =
        ∫ y : Space n, ψ ‖y‖ ^ 2 * U y ^ (E.P + 1) ∧
      ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : Space n, h ‖y‖ * U y ^ (E.P + 1)) = 0 →
        (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * U y ^ (E.P + 1)) = 0 →
        E.P * E.Q *
          (∫ w : Space n,
            (E.potential E.γ E.β (fun y => U y ^ E.P * h ‖y‖) w / V w) ^ 2 * V w ^ (E.Q + 1)) ≤
          b * ∫ y : Space n, h ‖y‖ ^ 2 * U y ^ (E.P + 1) := by
  intro U V
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hid := Riesz.steinWeiss E.admissible
  have hPQ_pos : 0 < E.P * E.Q := mul_pos hid.P_pos hid.Q_pos
  obtain ⟨k₁, k₂⟩ := cylOfExponents_kernels E
  obtain ⟨hreg1, hreg2, hlog1, hlog2, hint1, _, hM_pos, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨_, hEtot_pos, _, _, _, _, _, _, _⟩ := optimizerOfFields_props E hx
  obtain ⟨d, hd_ae, hd_eig⟩ := hD.scale k₁ k₂ hid.P_pos hid.Q_pos hreg1 hreg2 hlog1 hlog2 hx.1.1
  obtain ⟨L, hL_nn, hL_bd⟩ := hlog1
  let ψ : ℝ → ℝ := fun r => if 0 < r then deriv x.1 (Real.log r) / x.1 (Real.log r) else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite measurableSet_Ioi
      (((measurable_deriv x.1).comp Real.measurable_log).div
        (x.1.continuous.measurable.comp Real.measurable_log))
      measurable_const
  have hψ_bd : ∀ r, |ψ r| ≤ L := fun r => by
    dsimp only [ψ]
    split_ifs with hr
    · rw [abs_div, abs_of_pos (hreg1.pos _)]
      exact (div_le_iff₀ (hreg1.pos _)).mpr (hL_bd _)
    · simpa using hL_nn
  let wd : Measure ℝ :=
    volume.withDensity fun t => ENNReal.ofReal (x.1 t ^ (E.P + 1) / (∫ s, x.1 s ^ (E.P + 1)))
  have hμ_eq : D.μ = Measure.map Real.exp wd := by
    rw [hD.left, hM_eq]; rfl
  have hmeas_wd : Measurable (fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / ∫ s, x.1 s ^ (E.P + 1))) :=
    ((x.1.continuous.measurable.pow_const _).div_const _).ennreal_ofReal
  have hqmp : Measure.QuasiMeasurePreserving Real.exp wd D.μ :=
    ⟨Real.measurable_exp, hμ_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hd_eq_ψ : (d : ℝ → ℝ) =ᵐ[D.μ] ψ := by
    let d₀ : ℝ → ℝ := (Lp.aestronglyMeasurable d).mk d
    have hd₀_meas : Measurable d₀ := (Lp.aestronglyMeasurable d).measurable_mk
    have hd₀_ae : (d : ℝ → ℝ) =ᵐ[D.μ] d₀ := (Lp.aestronglyMeasurable d).ae_eq_mk
    have hd₀_exp : ∀ᵐ t ∂wd, d (Real.exp t) = d₀ (Real.exp t) := hqmp.ae hd₀_ae
    have hd_wd : ∀ᵐ t ∂wd, d (Real.exp t) = deriv x.1 t / x.1 t := by
      rw [ae_withDensity_iff hmeas_wd]
      exact hd_ae.mono fun t ht _ => ht
    have hd₀_ψ_wd : ∀ᵐ t ∂wd, d₀ (Real.exp t) = ψ (Real.exp t) := by
      filter_upwards [hd₀_exp, hd_wd] with t h1 h2
      rw [← h1, h2]
      simp only [ψ, Real.exp_pos, ↓reduceIte, Real.log_exp]
    have hd₀_ψ_μ : d₀ =ᵐ[D.μ] ψ := by
      rw [hμ_eq]
      exact (ae_map_iff Real.measurable_exp.aemeasurable
        (measurableSet_eq_fun hd₀_meas hψ_meas)).mpr hd₀_ψ_wd
    exact hd₀_ae.trans hd₀_ψ_μ
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hψ_zero_μ : ψ =ᵐ[D.μ] (fun _ : ℝ => (0 : ℝ)) := by
      have h0 : (d : ℝ → ℝ) =ᵐ[D.μ] (fun _ : ℝ => (0 : ℝ)) := by
        rw [hd0]; exact Lp.coeFn_zero ℝ 2 D.μ
      exact hd_eq_ψ.symm.trans h0
    have hψ_zero_wd : ∀ᵐ t ∂wd, ψ (Real.exp t) = 0 := by
      rw [hμ_eq] at hψ_zero_μ
      exact (ae_map_iff Real.measurable_exp.aemeasurable
        (measurableSet_eq_fun hψ_meas measurable_const)).mp hψ_zero_μ
    have hderiv_zero : ∀ᵐ t ∂volume, deriv x.1 t / x.1 t = 0 := by
      rw [ae_withDensity_iff hmeas_wd] at hψ_zero_wd
      filter_upwards [hψ_zero_wd] with t ht
      have hpos := ENNReal.ofReal_pos.mpr
        (div_pos (Real.rpow_pos_of_pos (hreg1.pos t) (E.P + 1)) hM_pos)
      have hψt := ht hpos.ne'
      simpa only [ψ, Real.exp_pos, ↓reduceIte, Real.log_exp] using hψt
    exact MorseCompactness.dilation_mode_not_ae_zero (u := x.1) (u' := deriv x.1) (P := E.P) (M := L)
      hL_nn hreg1.pos (fun t => (hreg1.diff t).hasDerivAt)
      (fun t => by simpa only [Real.norm_eq_abs] using hL_bd t)
      hint1 hderiv_zero
  have hcen_d : Riesz.Centered d := D.centered_eigen E.product.ne' hd_eig
  obtain ⟨c, hc_ne, hu₀_eq⟩ := dop_eigen_eq_smul_principal D E.product hm hd_ne hd_eig
  have hnorm_iso : ∀ f : Riesz.L2 D.μ, Riesz.Centered f → ‖Riesz.Dop D.μ f‖ = ‖f‖ := fun f hf => by
    have h := (Riesz.lift_centered (Riesz.Dop D.μ f)).2
    rw [Riesz.Dop_inverse hf] at h
    exact h.symm
  -- Assemble all bare-Mathlib conclusions directly on `d` (zero `toLp` unfolding!)
  obtain ⟨hψ1, hψ2, hψ3⟩ := radialLaw_quad_eq E hx D hD hM_eq hψ_meas hψ_bd d hd_eq_ψ
  have hd_en : E.P * E.Q * ‖(D.C†) d‖ ^ 2 = ‖d‖ ^ 2 := by
    have h := congrArg (fun v => ⟪v, d⟫) hd_eig
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact h.symm
  refine ⟨ψ, hψ_meas, ⟨L, hψ_bd⟩, ?_, ?_, ?_, ?_⟩
  · rw [hψ2]
    exact mul_pos hEtot_pos (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  · rw [hψ1, hcen_d, mul_zero]
  · rw [hψ3, hψ2]
    calc E.P * E.Q * ((∫ y : Space n, U y ^ (E.P + 1)) * ‖(D.C†) d‖ ^ 2)
        = (∫ y : Space n, U y ^ (E.P + 1)) * (E.P * E.Q * ‖(D.C†) d‖ ^ 2) := by ring
      _ = (∫ y : Space n, U y ^ (E.P + 1)) * ‖d‖ ^ 2 := by rw [hd_en]
  · intro h hh_m ⟨B, hB⟩ hcen_h horth_h
    have hh_mem : MemLp h 2 D.μ :=
      MemLp.of_bound hh_m.aestronglyMeasurable B
        (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r)
    obtain ⟨h_L2, hh_ae⟩ : ∃ h_L2 : Riesz.L2 D.μ, (h_L2 : ℝ → ℝ) =ᵐ[D.μ] h :=
      ⟨hh_mem.toLp h, hh_mem.coeFn_toLp⟩
    obtain ⟨hh1, hh2, hh3⟩ := radialLaw_quad_eq E hx D hD hM_eq hh_m hB h_L2 hh_ae
    have hcen_L2 : Riesz.Centered h_L2 := by
      unfold Riesz.Centered
      rw [hh1] at hcen_h
      exact (mul_eq_zero.mp hcen_h).resolve_left hEtot_pos.ne'
    have hinner_0 : ⟪h_L2, d⟫ = 0 := by
      obtain ⟨hlift_μ, _⟩ := radialLaw_lift_integral E hx D hD hM_eq
      have hmul_eq : (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * U y ^ (E.P + 1)) =
          (∫ y : Space n, U y ^ (E.P + 1)) * ∫ r, h r * ψ r ∂D.μ :=
        hlift_μ (fun r => h r * ψ r) (hh_m.mul hψ_meas)
      rw [hmul_eq] at horth_h
      have hint0 : (∫ r, h r * ψ r ∂D.μ) = 0 := (mul_eq_zero.mp horth_h).resolve_left hEtot_pos.ne'
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans hint0
      filter_upwards [hh_ae, hd_eq_ψ] with r hr1 hr2
      rw [RCLike.inner_apply, conj_trivial, hr1, hr2, mul_comm]
    have hcen_add : Riesz.Centered (h_L2 + d) := by
      unfold Riesz.Centered
      have hae_add := Lp.coeFn_add h_L2 d
      rw [integral_congr_ae hae_add]
      simp only [Pi.add_apply]
      rw [integral_add ((Lp.memLp h_L2).integrable one_le_two) ((Lp.memLp d).integrable one_le_two)]
      change (∫ x, h_L2 x ∂D.μ) + (∫ x, d x ∂D.μ) = 0
      rw [hcen_L2, hcen_d, add_zero]
    have hdop_inner : ⟪Riesz.Dop D.μ h_L2, Riesz.Dop D.μ d⟫ = 0 := by
      have h1 := norm_add_sq_real (Riesz.Dop D.μ h_L2) (Riesz.Dop D.μ d)
      have h2 := norm_add_sq_real h_L2 d
      have h3 : ‖Riesz.Dop D.μ h_L2 + Riesz.Dop D.μ d‖ = ‖h_L2 + d‖ := by
        rw [← map_add]
        exact hnorm_iso (h_L2 + d) hcen_add
      rw [h3, hnorm_iso h_L2 hcen_L2, hnorm_iso d hcen_d] at h1
      linarith
    have horth_p : ⟪Riesz.Dop D.μ h_L2, D.principal⟫ = 0 := by
      rw [hu₀_eq, real_inner_smul_right] at hdop_inner
      exact (mul_eq_zero.mp hdop_inner).resolve_left hc_ne
    let z : D.complement :=
      ⟨Riesz.Dop D.μ h_L2, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth_p⟩
    let Bop := D.complement.orthogonalProjectionOnto ∘L D.T
    have hbound : ‖(D.C†) h_L2‖ ≤ ‖Bop‖ * ‖h_L2‖ := by
      calc ‖(D.C†) h_L2‖ = ‖(D.T†) (Riesz.Dop D.μ h_L2)‖ := (Riesz.transfer_norm D.law D.reprC hcen_L2).symm
        _ = ‖(Bop†) z‖ := by
            simp only [Bop, ContinuousLinearMap.adjoint_comp,
              Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_apply, z]
            rfl
        _ ≤ ‖Bop†‖ * ‖z‖ := (Bop†).le_opNorm z
        _ = ‖Bop‖ * ‖Riesz.Dop D.μ h_L2‖ := by rw [LinearIsometryEquiv.norm_map]; rfl
        _ = ‖Bop‖ * ‖h_L2‖ := by rw [hnorm_iso h_L2 hcen_L2]
    have hsq : ‖(D.C†) h_L2‖ ^ 2 ≤ D.third * ‖h_L2‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      simpa only [mul_pow, Global.RadialData.third] using this
    have hmul_b : E.P * E.Q * ‖(D.C†) h_L2‖ ^ 2 ≤ b * ‖h_L2‖ ^ 2 := by
      calc E.P * E.Q * ‖(D.C†) h_L2‖ ^ 2
          ≤ E.P * E.Q * (D.third * ‖h_L2‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hPQ_pos.le
        _ = (E.P * E.Q * D.third) * ‖h_L2‖ ^ 2 := by ring
        _ ≤ b * ‖h_L2‖ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    rw [hh3, hh2]
    calc E.P * E.Q * ((∫ y : Space n, U y ^ (E.P + 1)) * ‖(D.C†) h_L2‖ ^ 2)
        = (∫ y : Space n, U y ^ (E.P + 1)) * (E.P * E.Q * ‖(D.C†) h_L2‖ ^ 2) := by ring
      _ ≤ (∫ y : Space n, U y ^ (E.P + 1)) * (b * ‖h_L2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul_b hEtot_pos.le
      _ = b * ((∫ y : Space n, U y ^ (E.P + 1)) * ‖h_L2‖ ^ 2) := by ring

/-! ## Section 3: Theorem 1 — Unconditional Weighted & Unweighted Physical Uniqueness (`α ≤ 2`) -/

/-- The canonical fiber potential pair `physicalPairOfFields e x` and its normalized density pair
`optimizerOfFields e x` satisfy `Bare.IsCenteredNormalization e.toBare` by definition. -/
theorem fields_normalized {n : ℕ} (e : Exponents n) (x : TailsAndChart.Fields) :
    let u := physicalPairOfFields e x
    let f := optimizerOfFields e x
    Bare.IsCenteredNormalization e.toBare u.1 u.2 f.1 f.2 :=
  ⟨by intro y z h; simp [physicalPairOfFields, h], ae_of_all _ fun _ => ⟨rfl, rfl⟩⟩

/-- **100% Zero-Hypothesis Unconditional Unweighted Physical Uniqueness (`e.β = e.γ = 0, e.α ≤ 2`):**
snaps `EdgeExtraction.CenterProof.unweighted_centering` directly into
`Unconditional.physical_uniqueness_of_centering`, covering ALL `1 < p, r < ∞` on the critical
hyperbola (INCLUDING sublinear `min(P, Q) < 1`) with zero wrapper hypotheses. -/
theorem unconditional_unweighted_physical_uniqueness {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hβ : e.β = 0) (hγ : e.γ = 0) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ HasRadialMorseOne e u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  have hcen : UnweightedCentering e := fun hu =>
    EdgeExtraction.CenterProof.unweighted_centering e hβ hγ hu
  obtain ⟨x, hsol, hmorse, hext, _, _, horb_sol, horb_opt⟩ :=
    Unconditional.physical_uniqueness_of_centering e ho hβ hγ hcen
  exact ⟨(unweightedRepresentatives e ho hβ hγ hcen).solution x,
    (unweightedRepresentatives e ho hβ hγ hcen).optimizer x,
    hsol, hmorse, hext, horb_sol, horb_opt⟩

/-- Strengthened sibling of `unconditional_unweighted_physical_uniqueness` also exporting the
explicit centered normalization link `Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2`. -/
theorem unconditional_unweighted_physical_uniqueness_linked {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hβ : e.β = 0) (hγ : e.γ = 0) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ HasRadialMorseOne e u₀ ∧ e.extremal f₀ ∧
      Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  have hcen : UnweightedCentering e := fun hu =>
    EdgeExtraction.CenterProof.unweighted_centering e hβ hγ hu
  obtain ⟨x, hsol, hmorse, hext, _, _, horb_sol, horb_opt⟩ :=
    Unconditional.physical_uniqueness_of_centering e ho hβ hγ hcen
  exact ⟨(unweightedRepresentatives e ho hβ hγ hcen).solution x,
    (unweightedRepresentatives e ho hβ hγ hcen).optimizer x,
    hsol, hmorse, hext, fields_normalized e x, horb_sol, horb_opt⟩

/-- **100% Zero-Hypothesis Unconditional Weighted Physical Uniqueness (`0 < e.β + e.γ, e.α ≤ 2`):**
pure bare-Mathlib form of `Unconditional.unconditional_weighted_physical_uniqueness`, covering ALL
admissible weighted exponents with `e.α ≤ 2` (INCLUDING sublinear `min(P, Q) < 1`). -/
theorem unconditional_weighted_physical_uniqueness_bare {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ HasRadialMorseOne e u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  obtain ⟨x, hsol, hmorse, hext, _, _, horb_sol, horb_opt⟩ :=
    Unconditional.unconditional_weighted_physical_uniqueness e ho hw
  exact ⟨(weightedRepresentatives e ho hw).solution x,
    (weightedRepresentatives e ho hw).optimizer x,
    hsol, hmorse, hext, horb_sol, horb_opt⟩

/-- Strengthened sibling of `unconditional_weighted_physical_uniqueness_bare` also exporting the
explicit centered normalization link `Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2`. -/
theorem unconditional_weighted_physical_uniqueness_linked {n : ℕ} (e : Exponents n)
    (ho : e.α ≤ 2) (hw : 0 < e.β + e.γ) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ HasRadialMorseOne e u₀ ∧ e.extremal f₀ ∧
      Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  obtain ⟨x, hsol, hmorse, hext, _, _, horb_sol, horb_opt⟩ :=
    Unconditional.unconditional_weighted_physical_uniqueness e ho hw
  exact ⟨(weightedRepresentatives e ho hw).solution x,
    (weightedRepresentatives e ho hw).optimizer x,
    hsol, hmorse, hext, fields_normalized e x, horb_sol, horb_opt⟩

/-- **Unified Theorem 1 (`e.α ≤ 2`, ALL admissible weighted AND unweighted exponents, INCLUDING
sublinear `min(P, Q) < 1`):** nonnegative unit extremizers form a single geometric orbit, and their
potentials exhaust all positive finite-energy solutions of radial Morse index one. -/
theorem unconditional_physical_uniqueness_all {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ HasRadialMorseOne e u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → HasRadialMorseOne e u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  rcases (add_nonneg e.admissible.left e.admissible.right).eq_or_lt with h0 | hw
  · have hβ : e.β = 0 := by linarith [e.admissible.left, e.admissible.right]
    have hγ : e.γ = 0 := by linarith [e.admissible.left, e.admissible.right]
    exact unconditional_unweighted_physical_uniqueness e ho hβ hγ
  · exact unconditional_weighted_physical_uniqueness_bare e ho hw

/-! ## Section 4: Theorem 2 — Radial Morse-Index-1, Pointwise & Uniform Radial Spectral Gap -/

/-- **Theorem 2(i) (Pure Bare-Mathlib Pointwise Radial Morse-Index-1 & Strict Spectral Gap, ALL
`e.α ≤ 2`, weighted OR unweighted, superlinear OR sublinear):**
at the unique extremizer potential `(U, V)` of `e`, there exists a strict gap `b < 1` and a bounded
measurable nonzero centered radial dilation mode `ψ` attaining `P * Q * λ₂ = 1` such that every
bounded measurable radial perturbation orthogonal to `{1, ψ}` in `L²(U^{P+1} dx)` satisfies
`P * Q * ∫ (S^*(U^P h) / V)^2 V^{Q+1} ≤ b * ∫ h^2 U^{P+1}`. -/
theorem unconditional_pointwise_radial_gap_bare {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n) (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧ e.solves u₀ ∧ e.extremal f₀ ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1)) ∧
      (∫ y : Space n, ψ ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : Space n,
          (e.potential e.γ e.β (fun y => u₀.1 y ^ e.P * ψ ‖y‖) w / u₀.2 w) ^ 2 *
            u₀.2 w ^ (e.Q + 1)) =
        ∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1) ∧
      ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : Space n, h ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 →
        (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : Space n,
            (e.potential e.γ e.β (fun y => u₀.1 y ^ e.P * h ‖y‖) w / u₀.2 w) ^ 2 *
              u₀.2 w ^ (e.Q + 1)) ≤
          b * ∫ y : Space n, h ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1) := by
  obtain ⟨_, x, _, hopt, _, _⟩ := unconditional_global_hls_uniqueness e ho 1
  have hx_mem : x ∈ (unconditionalPath e ho).opt 1 := by rw [hopt]; exact mem_singleton x
  have hx_sol1 : x ∈ (unconditionalPath e ho).sol 1 := (unconditionalPath e ho).euler 1 hx_mem
  have hx_fib : x ∈ TailsAndChart.fiber (cylOfExponents e) := by
    have h1 : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e 1)) := by
      rw [cylOfExponents_pathExponents e 1]; exact hx_sol1
    rwa [pathExponents_one e] at h1
  have hext_x : e.extremal (optimizerOfFields e x) := by
    have h2 : (pathExponents e 1).extremal (optimizerOfFields (pathExponents e 1) x) := hx_mem.2
    simpa only [pathExponents_one e] using h2
  let D := radialOfFiber e ho hx_fib (fiberDecreasing_unconditional e x hx_fib)
  let hD := radialLaw_of_fiber e ho hx_fib (fiberDecreasing_unconditional e x hx_fib)
  have hvar : e.P * e.Q * D.second ≤ 1 :=
    extremal_fiber_second_variation e hx_fib hext_x D hD rfl
  have hid := Riesz.steinWeiss e.admissible
  have hdil := fiber_dilation_eigen e hx_fib D hD rfl
  obtain ⟨hm_eq, hthird_lt⟩ :=
    MorseCompactness.extremizer_morse_exact D hid.P_pos hid.Q_pos e.product hvar hdil
  obtain ⟨ψ, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    radial_spectral_gap_of_law e hx_fib D hD rfl hm_eq (le_refl (e.P * e.Q * D.third))
  exact ⟨physicalPairOfFields e x, optimizerOfFields e x, e.P * e.Q * D.third, ψ,
    hthird_lt, (solves_of_fiber e hx_fib).1, hext_x, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩

/-- Strengthened sibling of `unconditional_pointwise_radial_gap_bare` explicitly exporting
`Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧ HasRadialMorseOne e u₀`. -/
theorem unconditional_pointwise_radial_gap_linked {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n) (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧ e.solves u₀ ∧ e.extremal f₀ ∧
      Bare.IsCenteredNormalization e.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧
      HasRadialMorseOne e u₀ ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1)) ∧
      (∫ y : Space n, ψ ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : Space n,
          (e.potential e.γ e.β (fun y => u₀.1 y ^ e.P * ψ ‖y‖) w / u₀.2 w) ^ 2 *
            u₀.2 w ^ (e.Q + 1)) =
        ∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1) ∧
      ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : Space n, h ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 →
        (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * u₀.1 y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : Space n,
            (e.potential e.γ e.β (fun y => u₀.1 y ^ e.P * h ‖y‖) w / u₀.2 w) ^ 2 *
              u₀.2 w ^ (e.Q + 1)) ≤
          b * ∫ y : Space n, h ‖y‖ ^ 2 * u₀.1 y ^ (e.P + 1) := by
  obtain ⟨_, x, _, hopt, _, _⟩ := unconditional_global_hls_uniqueness e ho 1
  have hx_mem : x ∈ (unconditionalPath e ho).opt 1 := by rw [hopt]; exact mem_singleton x
  have hx_sol1 : x ∈ (unconditionalPath e ho).sol 1 := (unconditionalPath e ho).euler 1 hx_mem
  have hx_fib : x ∈ TailsAndChart.fiber (cylOfExponents e) := by
    have h1 : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e 1)) := by
      rw [cylOfExponents_pathExponents e 1]; exact hx_sol1
    rwa [pathExponents_one e] at h1
  have hext_x : e.extremal (optimizerOfFields e x) := by
    have h2 : (pathExponents e 1).extremal (optimizerOfFields (pathExponents e 1) x) := hx_mem.2
    simpa only [pathExponents_one e] using h2
  let D := radialOfFiber e ho hx_fib (fiberDecreasing_unconditional e x hx_fib)
  let hD := radialLaw_of_fiber e ho hx_fib (fiberDecreasing_unconditional e x hx_fib)
  have hvar : e.P * e.Q * D.second ≤ 1 :=
    extremal_fiber_second_variation e hx_fib hext_x D hD rfl
  have hid := Riesz.steinWeiss e.admissible
  have hdil := fiber_dilation_eigen e hx_fib D hD rfl
  obtain ⟨hm_eq, hthird_lt⟩ :=
    MorseCompactness.extremizer_morse_exact D hid.P_pos hid.Q_pos e.product hvar hdil
  obtain ⟨ψ, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    radial_spectral_gap_of_law e hx_fib D hD rfl hm_eq (le_refl (e.P * e.Q * D.third))
  exact ⟨physicalPairOfFields e x, optimizerOfFields e x, e.P * e.Q * D.third, ψ,
    hthird_lt, (solves_of_fiber e hx_fib).1, hext_x, fields_normalized e x,
    hasRadialMorseOne_of_radialLaw_second e hx_fib D hD rfl hm_eq.le,
    hψm, hψb, hψpos, hψcen, hψsat, hgap⟩

/-- **Theorem 2(ii) (Pure Bare-Mathlib Uniform Radial Spectral Gap Across the Entire Unweighted
Critical Hyperbola, `0 < α < min(2, n)`):**
there exists a SINGLE constant `b < 1`, depending ONLY on `(n, α)`, such that for EVERY admissible
unweighted `(p, r)` and EVERY extremizer `f`, its normalized Euler–Lagrange potential `(U, V)`
satisfies the strict radial spectral gap `≤ b` on all bounded measurable radial perturbations
orthogonal to `{1, ψ}` in `L²(U^{P+1} dx)`! -/
theorem unconditional_uniform_radial_gap_bare (n : ℕ) {α : ℝ} (ho : α < 2) :
    ∃ b < (1 : ℝ), ∀ (E : Exponents n) (f : Pair n),
      E.α = α → E.β = 0 → E.γ = 0 → E.extremal f →
      ∃ (u₀ f₀ : Pair n) (ψ : ℝ → ℝ),
        E.solves u₀ ∧ E.extremal f₀ ∧
        E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) f₀ f ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1)) ∧
        (∫ y : Space n, ψ ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 ∧
        E.P * E.Q *
          (∫ w : Space n,
            (E.potential E.γ E.β (fun y => u₀.1 y ^ E.P * ψ ‖y‖) w / u₀.2 w) ^ 2 *
              u₀.2 w ^ (E.Q + 1)) =
          ∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : Space n, h ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 →
          (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 →
          E.P * E.Q *
            (∫ w : Space n,
              (E.potential E.γ E.β (fun y => u₀.1 y ^ E.P * h ‖y‖) w / u₀.2 w) ^ 2 *
                u₀.2 w ^ (E.Q + 1)) ≤
            b * ∫ y : Space n, h ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1) := by
  obtain ⟨b, hb_lt, hunif⟩ := EdgeExtraction.uniform_gap_of_extremal n ho
  refine ⟨b, hb_lt, fun E f hα hβ hγ hf => ?_⟩
  obtain ⟨z, hzE, horb_z, hscaled⟩ := hunif E f hα hβ hγ hf
  cases hzE
  have hx_fib : z.x ∈ TailsAndChart.fiber (cylOfExponents z.E) := z.sol
  have ho_le : z.E.α ≤ 2 := (z.order.trans_lt ho).le
  let D := (z.extremizer ho).D
  let hD : TailsAndChart.RadialLaw D (cylOfExponents z.E) (TailsAndChart.fields z.x) :=
    (z.extremizer ho).law
  have hM_eq : hD.M = ∫ t, z.x.1 t ^ (z.E.P + 1) := rfl
  have hm_eq : z.E.P * z.E.Q * D.second = 1 := by
    let hpt := (z.extremizer ho).point ho
    exact (hpt.params.morse hpt.rows hpt.law hpt.variation).1
  have hthird_le : z.E.P * z.E.Q * D.third ≤ b := hscaled
  obtain ⟨ψ, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    radial_spectral_gap_of_law z.E hx_fib D hD hM_eq hm_eq hthird_le
  -- `EdgeExtraction.SegmentProof.optimizerOfFields` is definitionally `Unconditional.optimizerOfFields`
  have horb_z' : z.E.orbit ((n : ℝ) / z.E.p) ((n : ℝ) / z.E.r) (optimizerOfFields z.E z.x) f := horb_z
  have hext_opt : z.E.extremal (optimizerOfFields z.E z.x) := by
    obtain ⟨_, _, _, hu, hnn, _, _, _, _⟩ := optimizerOfFields_props z.E hx_fib
    obtain ⟨ρ, hρ, x₀, _, h1, h2⟩ := horb_z'
    have hpair_eq : z.E.pairing (optimizerOfFields z.E z.x) = z.E.pairing f := by
      have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
      have hsub_sum : (n : ℝ) / z.E.p + (n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) = 2 * (n : ℝ) := by
        have hh := z.E.admissible.hyperbola
        rw [z.left, z.right, zero_add, zero_add] at hh
        have hn0 : (n : ℝ) ≠ 0 := (zero_lt_one.trans_le z.E.admissible.dim).ne'
        field_simp [hn0] at hh ⊢
        linarith
      unfold Exponents.pairing Exponents.potential riesz
      simp only [z.left, z.right, neg_zero, Real.rpow_zero, one_mul, mul_one]
      have hinner : ∀ x : Space n,
          (∫ y : Space n, ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =
            ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) *
              ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 w := fun x => by
        have hae_y : (fun y : Space n => ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =ᵐ[volume]
            fun y => ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α)) *
              (‖ρ • (x - x₀) - ρ • (y - x₀)‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 (ρ • (y - x₀))) := by
          filter_upwards [h2] with y hy
          rw [hy]
          have hsub : ρ • (x - x₀) - ρ • (y - x₀) = ρ • (x - y) := by
            rw [← smul_sub, sub_sub_sub_cancel_right]
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _),
            Real.rpow_add hρ]
          have hcan : ρ ^ ((n : ℝ) - z.E.α) * ρ ^ (-((n : ℝ) - z.E.α)) = 1 := by
            rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
          calc ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (ρ ^ ((n : ℝ) / z.E.r) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))
              = ρ ^ ((n : ℝ) / z.E.r) * (1 * (‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))) := by ring
            _ = ρ ^ ((n : ℝ) / z.E.r) * ((ρ ^ ((n : ℝ) - z.E.α) * ρ ^ (-((n : ℝ) - z.E.α))) *
                  (‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))) := by rw [hcan]
            _ = ρ ^ ((n : ℝ) / z.E.r) * ρ ^ ((n : ℝ) - z.E.α) *
                  (ρ ^ (-((n : ℝ) - z.E.α)) * ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) *
                    (optimizerOfFields z.E z.x).2 (ρ • (y - x₀))) := by ring
        rw [integral_congr_ae hae_y, integral_const_mul,
          integral_sub_right_eq_self (fun y => ‖ρ • (x - x₀) - ρ • y‖ ^ (-((n : ℝ) - z.E.α)) *
            (optimizerOfFields z.E z.x).2 (ρ • y)) x₀,
          Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
            (fun w => ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) ρ,
          hdim, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_neg hρ.le, ← mul_assoc,
          ← Real.rpow_add hρ, ← sub_eq_add_neg]
      have hae_x : (fun x : Space n => f.1 x * ∫ y : Space n, ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =ᵐ[volume]
          fun x => ρ ^ (n : ℝ) *
            ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
              ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 w) := by
        filter_upwards [h1] with x hx1
        have hexp : (n : ℝ) / z.E.p + ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) = (n : ℝ) := by
          linarith
        rw [hx1, hinner x]
        calc ρ ^ ((n : ℝ) / z.E.p) * (optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
              (ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w)
            = (ρ ^ ((n : ℝ) / z.E.p) * ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ))) *
              ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) := by ring
          _ = ρ ^ (n : ℝ) *
              ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) := by
              rw [← Real.rpow_add hρ, hexp]
      symm
      rw [integral_congr_ae hae_x, integral_const_mul,
        integral_sub_right_eq_self (fun x => (optimizerOfFields z.E z.x).1 (ρ • x) *
          ∫ w : Space n, ‖ρ • x - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) x₀,
        Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
          (fun u => (optimizerOfFields z.E z.x).1 u *
            ∫ w : Space n, ‖u - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) ρ,
        hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
    refine ⟨hu, ae_of_all _ hnn, fun g hg => ?_⟩
    rw [hpair_eq]
    exact hf.2.2 g hg
  exact ⟨physicalPairOfFields z.E z.x, optimizerOfFields z.E z.x, ψ,
    (solves_of_fiber z.E hx_fib).1, hext_opt, horb_z, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩

/-- Strengthened sibling of `unconditional_uniform_radial_gap_bare` explicitly exporting
`Bare.IsCenteredNormalization E.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧ HasRadialMorseOne E u₀`. -/
theorem unconditional_uniform_radial_gap_linked (n : ℕ) {α : ℝ} (ho : α < 2) :
    ∃ b < (1 : ℝ), ∀ (E : Exponents n) (f : Pair n),
      E.α = α → E.β = 0 → E.γ = 0 → E.extremal f →
      ∃ (u₀ f₀ : Pair n) (ψ : ℝ → ℝ),
        E.solves u₀ ∧ E.extremal f₀ ∧
        Bare.IsCenteredNormalization E.toBare u₀.1 u₀.2 f₀.1 f₀.2 ∧
        HasRadialMorseOne E u₀ ∧
        E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) f₀ f ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1)) ∧
        (∫ y : Space n, ψ ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 ∧
        E.P * E.Q *
          (∫ w : Space n,
            (E.potential E.γ E.β (fun y => u₀.1 y ^ E.P * ψ ‖y‖) w / u₀.2 w) ^ 2 *
              u₀.2 w ^ (E.Q + 1)) =
          ∫ y : Space n, ψ ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : Space n, h ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 →
          (∫ y : Space n, h ‖y‖ * ψ ‖y‖ * u₀.1 y ^ (E.P + 1)) = 0 →
          E.P * E.Q *
            (∫ w : Space n,
              (E.potential E.γ E.β (fun y => u₀.1 y ^ E.P * h ‖y‖) w / u₀.2 w) ^ 2 *
                u₀.2 w ^ (E.Q + 1)) ≤
            b * ∫ y : Space n, h ‖y‖ ^ 2 * u₀.1 y ^ (E.P + 1) := by
  obtain ⟨b, hb_lt, hunif⟩ := EdgeExtraction.uniform_gap_of_extremal n ho
  refine ⟨b, hb_lt, fun E f hα hβ hγ hf => ?_⟩
  obtain ⟨z, hzE, horb_z, hscaled⟩ := hunif E f hα hβ hγ hf
  cases hzE
  have hx_fib : z.x ∈ TailsAndChart.fiber (cylOfExponents z.E) := z.sol
  have ho_le : z.E.α ≤ 2 := (z.order.trans_lt ho).le
  let D := (z.extremizer ho).D
  let hD : TailsAndChart.RadialLaw D (cylOfExponents z.E) (TailsAndChart.fields z.x) :=
    (z.extremizer ho).law
  have hM_eq : hD.M = ∫ t, z.x.1 t ^ (z.E.P + 1) := rfl
  have hm_eq : z.E.P * z.E.Q * D.second = 1 := by
    let hpt := (z.extremizer ho).point ho
    exact (hpt.params.morse hpt.rows hpt.law hpt.variation).1
  have hthird_le : z.E.P * z.E.Q * D.third ≤ b := hscaled
  obtain ⟨ψ, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    radial_spectral_gap_of_law z.E hx_fib D hD hM_eq hm_eq hthird_le
  have horb_z' : z.E.orbit ((n : ℝ) / z.E.p) ((n : ℝ) / z.E.r) (optimizerOfFields z.E z.x) f := horb_z
  have hext_opt : z.E.extremal (optimizerOfFields z.E z.x) := by
    obtain ⟨_, _, _, hu, hnn, _, _, _, _⟩ := optimizerOfFields_props z.E hx_fib
    obtain ⟨ρ, hρ, x₀, _, h1, h2⟩ := horb_z'
    have hpair_eq : z.E.pairing (optimizerOfFields z.E z.x) = z.E.pairing f := by
      have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
      have hsub_sum : (n : ℝ) / z.E.p + (n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) = 2 * (n : ℝ) := by
        have hh := z.E.admissible.hyperbola
        rw [z.left, z.right, zero_add, zero_add] at hh
        have hn0 : (n : ℝ) ≠ 0 := (zero_lt_one.trans_le z.E.admissible.dim).ne'
        field_simp [hn0] at hh ⊢
        linarith
      unfold Exponents.pairing Exponents.potential riesz
      simp only [z.left, z.right, neg_zero, Real.rpow_zero, one_mul, mul_one]
      have hinner : ∀ x : Space n,
          (∫ y : Space n, ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =
            ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) *
              ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 w := fun x => by
        have hae_y : (fun y : Space n => ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =ᵐ[volume]
            fun y => ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α)) *
              (‖ρ • (x - x₀) - ρ • (y - x₀)‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 (ρ • (y - x₀))) := by
          filter_upwards [h2] with y hy
          rw [hy]
          have hsub : ρ • (x - x₀) - ρ • (y - x₀) = ρ • (x - y) := by
            rw [← smul_sub, sub_sub_sub_cancel_right]
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _),
            Real.rpow_add hρ]
          have hcan : ρ ^ ((n : ℝ) - z.E.α) * ρ ^ (-((n : ℝ) - z.E.α)) = 1 := by
            rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
          calc ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (ρ ^ ((n : ℝ) / z.E.r) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))
              = ρ ^ ((n : ℝ) / z.E.r) * (1 * (‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))) := by ring
            _ = ρ ^ ((n : ℝ) / z.E.r) * ((ρ ^ ((n : ℝ) - z.E.α) * ρ ^ (-((n : ℝ) - z.E.α))) *
                  (‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 (ρ • (y - x₀)))) := by rw [hcan]
            _ = ρ ^ ((n : ℝ) / z.E.r) * ρ ^ ((n : ℝ) - z.E.α) *
                  (ρ ^ (-((n : ℝ) - z.E.α)) * ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) *
                    (optimizerOfFields z.E z.x).2 (ρ • (y - x₀))) := by ring
        rw [integral_congr_ae hae_y, integral_const_mul,
          integral_sub_right_eq_self (fun y => ‖ρ • (x - x₀) - ρ • y‖ ^ (-((n : ℝ) - z.E.α)) *
            (optimizerOfFields z.E z.x).2 (ρ • y)) x₀,
          Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
            (fun w => ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) ρ,
          hdim, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_neg hρ.le, ← mul_assoc,
          ← Real.rpow_add hρ, ← sub_eq_add_neg]
      have hae_x : (fun x : Space n => f.1 x * ∫ y : Space n, ‖x - y‖ ^ (-((n : ℝ) - z.E.α)) * f.2 y) =ᵐ[volume]
          fun x => ρ ^ (n : ℝ) *
            ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
              ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) *
                (optimizerOfFields z.E z.x).2 w) := by
        filter_upwards [h1] with x hx1
        have hexp : (n : ℝ) / z.E.p + ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) = (n : ℝ) := by
          linarith
        rw [hx1, hinner x]
        calc ρ ^ ((n : ℝ) / z.E.p) * (optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
              (ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w)
            = (ρ ^ ((n : ℝ) / z.E.p) * ρ ^ ((n : ℝ) / z.E.r + ((n : ℝ) - z.E.α) - (n : ℝ))) *
              ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) := by ring
          _ = ρ ^ (n : ℝ) *
              ((optimizerOfFields z.E z.x).1 (ρ • (x - x₀)) *
                ∫ w : Space n, ‖ρ • (x - x₀) - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) := by
              rw [← Real.rpow_add hρ, hexp]
      symm
      rw [integral_congr_ae hae_x, integral_const_mul,
        integral_sub_right_eq_self (fun x => (optimizerOfFields z.E z.x).1 (ρ • x) *
          ∫ w : Space n, ‖ρ • x - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) x₀,
        Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume
          (fun u => (optimizerOfFields z.E z.x).1 u *
            ∫ w : Space n, ‖u - w‖ ^ (-((n : ℝ) - z.E.α)) * (optimizerOfFields z.E z.x).2 w) ρ,
        hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
    refine ⟨hu, ae_of_all _ hnn, fun g hg => ?_⟩
    rw [hpair_eq]
    exact hf.2.2 g hg
  exact ⟨physicalPairOfFields z.E z.x, optimizerOfFields z.E z.x, ψ,
    (solves_of_fiber z.E hx_fib).1, hext_opt, fields_normalized z.E z.x,
    hasRadialMorseOne_of_radialLaw_second z.E hx_fib D hD hM_eq hm_eq.le,
    horb_z, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩

/-! ## Section 5: Theorem 3 — Global Classification (`P, Q ≥ 1, α ≤ 2`, Weighted & Unweighted) -/

/-- **Theorem 3(i) Unweighted Global Classification (`e.β = e.γ = 0, 1 ≤ e.P, 1 ≤ e.Q, e.α ≤ 2`):**
EVERY positive finite-energy solution `u` (with NO rearrangement or Morse-index assumption!) belongs
to the single common dilation-and-translation orbit of the unique extremizer potential! -/
theorem unconditional_unweighted_classification {n : ℕ} (e : Exponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  have : Nonempty (Fin n) := LiebExistence.finNonempty e
  obtain ⟨u₀, f₀, hu₀, hf₀, _, _, horb_star, _, _⟩ :=
    Unconditional.unconditional_unweighted_rearranged_uniqueness e hp hq ho
  have hQ1 : 0 < e.Q + 1 := by linarith [(Riesz.steinWeiss e.admissible).Q_pos]
  have hall_sol : ∀ u : Pair n, e.solves u → e.orbit e.a e.b u₀ u := by
    intro u hu
    obtain ⟨x₀, U, V, hU_ae, hV_ae, _, hRegV, _, _, _, hVr⟩ :=
      EdgeExtraction.CenterProof.unweighted_centering e hβ hγ hu
    have htr : e.solves (fun x => u.1 (x + x₀), fun x => u.2 (x + x₀)) :=
      solves_translate_unweighted e hβ hγ hu x₀
    have hUV_sol : e.solves (U, V) := solves_congr_ae e htr hU_ae hV_ae
    -- Modify `V` at the origin so `V'` is globally nonnegative and radially antitone
    let V' : Space n → ℝ := fun x => if x = 0 then 0 else V x
    have hV_eq_V' : V =ᵐ[volume] V' := by
      filter_upwards [volume.ae_ne (0 : Space n)] with x hx
      simp [V', hx]
    have hUV'_sol : e.solves (U, V') := solves_congr_ae e hUV_sol EventuallyEq.rfl hV_eq_V'
    have hV'_nn : ∀ x : Space n, 0 ≤ V' x := fun x => by
      dsimp only [V']
      split_ifs with hx
      · exact le_rfl
      · exact (hRegV.pos x hx).le
    have hV'_anti : ∀ x y : Space n, x ≠ 0 → ‖x‖ ≤ ‖y‖ → V' y ≤ V' x := fun x y hx hxy => by
      have hy : y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le hxy)
      simp only [V', hx, hy, ↓reduceIte]
      rcases hxy.eq_or_lt with heq | hlt
      · exact (hVr.1 heq.symm).le
      · exact (hVr.2 x y hx hlt).le
    have hV'_star : V' =ᵐ[volume] Rearrangement.realStar V' :=
      Unconditional.ae_eq_realStar_of_radial_antitone hQ1 hUV'_sol.2.2.1 hV'_nn hV'_anti
    obtain ⟨ρ, hρ, c₀, _, h1, h2⟩ := horb_star (U, V') hUV'_sol hV'_star
    have hmp_sub := (measurePreserving_sub_right (volume : Measure (Space n)) x₀).quasiMeasurePreserving
    refine ⟨ρ, hρ, x₀ + c₀, fun hw => absurd (by linarith : ¬ 0 < e.β + e.γ) (not_not.mpr hw), ?_, ?_⟩
    · filter_upwards [hmp_sub.ae (hU_ae.trans h1)] with x hx
      simpa only [Function.comp_apply, sub_add_cancel, sub_add_eq_sub_sub] using hx
    · filter_upwards [hmp_sub.ae (hV_ae.trans (hV_eq_V'.trans h2))] with x hx
      simpa only [Function.comp_apply, sub_add_cancel, sub_add_eq_sub_sub] using hx
  refine ⟨u₀, f₀, hu₀, hf₀, hall_sol, fun f hf => ?_⟩
  have hEL₀ := Unconditional.extremal_to_solves_unconditional e hf₀
  have hELf := Unconditional.extremal_to_solves_unconditional e hf
  have h0 : e.orbit e.a e.b u₀ _ := hall_sol _ hEL₀.1
  have h1 : e.orbit e.a e.b u₀ _ := hall_sol _ hELf.1
  exact Unconditional.orbit_extremal_of_orbit_solves e hf₀ hf (orbit_trans e (orbit_symm e h0) h1)

/-- **Unified Theorem 3(i) Global Classification (`1 ≤ e.P, 1 ≤ e.Q, e.α ≤ 2`, BOTH weighted AND
unweighted!):** EVERY positive finite-energy solution `u` of the critical Stein–Weiss / HLS
Euler–Lagrange system lies in the single geometric orbit of the unique extremizer potential. -/
theorem unconditional_classification_all {n : ℕ} (e : Exponents n)
    (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  rcases (add_nonneg e.admissible.left e.admissible.right).eq_or_lt with h0 | hw
  · have hβ : e.β = 0 := by linarith [e.admissible.left, e.admissible.right]
    have hγ : e.γ = 0 := by linarith [e.admissible.left, e.admissible.right]
    exact unconditional_unweighted_classification e hβ hγ hp hq ho
  · obtain ⟨u₀, f₀, hu₀, hf₀, hsol, hopt, _⟩ :=
      Unconditional.unconditional_weighted_classification_and_uniqueness e hw hp hq ho
    exact ⟨u₀, f₀, hu₀, hf₀, hsol, hopt⟩

/-- **Full-Hyperbola Unweighted Classification Corollary (`n / 2 ≤ e.α ≤ 2`, e.g., 2D Coulomb
`n = 2, α = 1`):** when `e.β = e.γ = 0` and `(n : ℝ) / 2 ≤ e.α ≤ 2`, EVERY point on the entire
critical hyperbola satisfies `1 ≤ e.P ∧ 1 ≤ e.Q`, so ALL positive finite-energy solutions belong
to the single geometric orbit! -/
theorem unconditional_classification_half_dim {n : ℕ} (e : Exponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) (hhalf : (n : ℝ) / 2 ≤ e.α) (ho : e.α ≤ 2) :
    ∃ (u₀ f₀ : Pair n),
      e.solves u₀ ∧ e.extremal f₀ ∧
      (∀ u, e.solves u → e.orbit e.a e.b u₀ u) ∧
      (∀ f, e.extremal f → e.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.r) f₀ f) := by
  obtain ⟨hp, hq⟩ := e.convex_of_half hβ hγ hhalf
  exact unconditional_unweighted_classification e hβ hγ hp hq ho

/-! ## Section 6: Theorem 4 — Quantitative Bianchi–Egnell Stability & Exponent Sharpness -/

/-- **Theorem 4 Unconditional Quantitative Stability Package (ALL admissible `e`, `0 < α < n`):**
1. Global upper bound `deficit e z ≤ 4 * distanceSq e z` on all nonnegative unit pairs;
2. Explicit two-sided one-slot stability (`c * distanceSq ≤ deficit ≤ 4 * distanceSq` and
   `c' * powerDistance ≤ deficit`) with explicit `c = min (κ p) (κ r) > 0`;
3. Subsequential distance decay `distanceSq → 0` for radial decreasing near-extremizers;
4. Local-to-global Bianchi–Egnell equivalence on radial and nonnegative unit spheres;
5. Sharpness of the scalar Mazur comparison exponents `max 2 p` and `max 2 r` on triples. -/
theorem unconditional_stability_package {n : ℕ} (e : Exponents n) :
    (∀ z, SmoothDependence.PositiveUnit e z →
      SmoothDependence.deficit e z ≤ 4 * SmoothDependence.distanceSq e z) ∧
    (∀ z F, SmoothDependence.PositiveUnit e z → e.extremal F → (z.1 = F.1 ∨ z.2 = F.2) →
      let c := min (Stability.kappa e.p) (Stability.kappa e.r)
      0 < c ∧ c * SmoothDependence.distanceSq e z ≤ SmoothDependence.deficit e z ∧
        SmoothDependence.deficit e z ≤ 4 * SmoothDependence.distanceSq e z ∧
        c / max (Stability.comparison 2 e.p) (Stability.comparison 2 e.r) *
          SmoothDependence.powerDistance e z ≤ SmoothDependence.deficit e z) ∧
    SmoothDependence.CompactAtSharp e {z | SmoothDependence.RadialUnit e z} ∧
    (SmoothDependence.GlobalEstimate e {z | SmoothDependence.RadialUnit e z} ↔
      SmoothDependence.LocalLower e {z | SmoothDependence.RadialUnit e z}) ∧
    (SmoothDependence.GlobalEstimate e {z | SmoothDependence.PositiveUnit e z} ↔
      SmoothDependence.LocalLower e {z | SmoothDependence.PositiveUnit e z} ∧
      SmoothDependence.CompactAtSharp e {z | SmoothDependence.PositiveUnit e z}) ∧
    (∀ q : ℝ, 0 < q → q < max 2 e.p → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ e.p + y ^ e.p + z ^ e.p = 1 ∧
        C' * (2 * (y ^ (e.p / 2) - z ^ (e.p / 2)) ^ 2) < ((2 * |y - z| ^ e.p) ^ (1 / e.p)) ^ q) ∧
    (∀ q : ℝ, 0 < q → q < max 2 e.r → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ e.r + y ^ e.r + z ^ e.r = 1 ∧
        C' * (2 * (y ^ (e.r / 2) - z ^ (e.r / 2)) ^ 2) < ((2 * |y - z| ^ e.r) ^ (1 / e.r)) ^ q) := by
  obtain ⟨hup, hiff_pos, hcomp_rad, hiff_rad⟩ := SmoothDependence.physical_bianchi_egnell_unconditional e
  have hid := Riesz.steinWeiss e.admissible
  exact ⟨hup, fun _ _ hz hF he => SmoothDependence.stability_one_slot hz hF he,
    hcomp_rad, hiff_rad, hiff_pos,
    fun q hq hq' C' hC' => Stability.optimal_exponent hid.p_gt hq hq' C' hC',
    fun q hq hq' C' hC' => Stability.optimal_exponent hid.r_gt hq hq' C' hC'⟩

/-! ## Section 7: Theorem 5 — Small-Weight Dimension Dichotomy & Low-Dim Unique Minimizer -/

/-- Re-export of the unconditional Theorem 5 conformal small-weight dichotomy (`n ≥ 1`). -/
theorem unconditional_small_weight_dichotomy_bare (n : ℕ) (hn : 0 < n) :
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
             Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) u)) :=
  Unconditional.unconditional_small_weight_dichotomy n hn

/-! ## Section 8: Theorem 6 — Sharp-Constant Strict Log-Convexity, Curvature & Conformal Hessian -/

/-- **Theorem 6 Unconditional Sharp-Constant Curvature Package (ALL `n ≥ 1, 0 < α < n`):**
1. Strict convexity of `t ↦ log C_♯(E t)` along EVERY nonzero affine line `(1/p, 1/r, β, γ)`
   on EVERY convex interval `I` (with NO differentiability or spectral-gap hypothesis!);
2. Uniform strictly positive touching-parabola lower curvature `κ > 0` at every interior point
   `t ∈ interior I` (`log C_♯(E(t+s)) ≥ log C_♯(E t) + s · μ₁ + (c/2) s²` for all `c < κ`);
3. Quantitative lower bound `deriv (deriv (log C_♯ ∘ E)) t ≥ κ > 0` at every twice-differentiable
   interior point `t ∈ interior I`;
4. Unconditional `C¹` smooth dependence of `C_♯` and `log C_♯` along fixed-order `α ≤ 2, P, Q ≥ 1`
   curves;
5. Strict positive-definiteness of the 4-parameter conformal Hessian `conformalHessian n α v > 0`
   for every `n ≥ 1`, `0 < α < n`, and nonzero velocity `v ≠ 0`. -/
theorem unconditional_sharp_constant_log_convexity {n : ℕ} {I : Set ℝ} {E : ℝ → Exponents n}
    {v : SmoothDependence.Velocity} (hi : Convex ℝ I) (h : SmoothDependence.AffineOn I E v)
    (hv : v ≠ 0) :
    StrictConvexOn ℝ I (fun t => Real.log (E t).sharp.toReal) :=
  SmoothDependence.sharp_constant_log_convexity_unconditional hi h hv

theorem unconditional_interior_curvature_lower {n : ℕ} {I : Set ℝ} {E : ℝ → Exponents n}
    {v : SmoothDependence.Velocity} {t : ℝ}
    (h : SmoothDependence.AffineOn I E v) (ht : t ∈ interior I) (hv : v ≠ 0) :
    ∃ (μ₁ κ : ℝ), 0 < κ ∧
      (∀ c < κ, ∀ᶠ s in 𝓝 (0 : ℝ),
        Real.log (E t).sharp.toReal + s * μ₁ + c / 2 * s ^ 2 ≤
          Real.log (E (t + s)).sharp.toReal) ∧
      ((∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => Real.log (E u).sharp.toReal) x) →
        DifferentiableAt ℝ (deriv (fun u => Real.log (E u).sharp.toReal)) t →
        κ ≤ deriv (deriv (fun u => Real.log (E u).sharp.toReal)) t) := by
  obtain ⟨m, w, hf, hvar, hpar⟩ := SmoothDependence.positive_second_variation h ht hv
  refine ⟨∫ z, SmoothDependence.observable m w v z ∂SmoothDependence.joint (E t) m w,
    Stability.variance (SmoothDependence.joint (E t) m w) (SmoothDependence.observable m w v),
    hvar, hpar, fun hd h2 => ?_⟩
  exact (SmoothDependence.hessian_lower_bound h ht hv hf hd h2).2

/-! ## Section 9: Theorem 7 (Paper Theorem 3(iii)) — Fractional Lane–Emden Equivalence -/

/-- Re-export of unconditional distributional fractional Lane–Emden equivalence across the ENTIRE
critical hyperbola (`n ≥ 1, 0 < α < n`). -/
theorem unconditional_fractional_lane_emden_bare {n : ℕ} {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n)
    {U V : Space n → ℝ} (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    (Distributional (LeftEdge.fractional α) U (fun x => V x ^ Q) ∧
      Distributional (LeftEdge.fractional α) V (fun x => U x ^ P)) ↔
      U =ᵐ[volume] rieszPotential α (fun x => V x ^ Q) ∧
      V =ᵐ[volume] rieszPotential α (fun x => U x ^ P) :=
  Unconditional.unconditional_fractional_lane_emden ha han hp hq crit pu pv hu hv

/-! ## Section 10: Complete Lossless Bridges to `HlsLean.Bare` (`HlsLean/BareDefinitions.lean`) -/

section BareAdapters

open HlsLean.Bare
open scoped FourierTransform

/-- For any nonnegative `L^p × L^q` pair `(f, g)`, the extended Lebesgue functional
`swFunctionalENNReal` coincides identically with `ENNReal.ofReal (e.toGlobal.pairing (f, g))`. -/
theorem swFunctionalENNReal_eq_ofReal_pairing {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume)
    (hfn : ∀ᵐ x, 0 ≤ f x) (hgn : ∀ᵐ y, 0 ≤ g y) :
    swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
      ENNReal.ofReal (e.toGlobal.pairing (f, g)) := by
  let F : Space n × Space n → ℝ := fun z =>
    f z.1 * (‖z.1‖ ^ (-e.β) * (‖z.1 - z.2‖ ^ (e.α - (n : ℝ)) * ‖z.2‖ ^ (-e.γ) * g z.2))
  have hi : Integrable F (volume.prod volume) := by
    simpa only [F, BareExponents.toGlobal, Space, finrank_euclideanSpace_fin] using
      SteinWeiss.integrable_product (μ := (volume : Measure (Space n)))
        (LiebExistence.admissible_finrank e.toGlobal) hf hg
  have hF_nn : 0 ≤ᵐ[volume.prod volume] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfn,
      Measure.quasiMeasurePreserving_snd.ae hgn] with z h1 h2
    exact mul_nonneg h1 (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) h2))
  have hpair_eq : (∫ z, F z ∂(volume.prod volume)) = e.toGlobal.pairing (f, g) := by
    rw [integral_prod F hi]
    simp only [F, Exponents.pairing, Exponents.potential, BareExponents.toGlobal, riesz,
      neg_sub, integral_const_mul]
  have hae_ofReal :
      (fun z : Space n × Space n => ENNReal.ofReal (F z)) =ᵐ[volume.prod volume]
        fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
          swKernelENNReal n e.α e.β e.γ z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfn,
      Measure.quasiMeasurePreserving_snd.ae hgn,
      Measure.quasiMeasurePreserving_fst.ae (LiebExistence.ae_ne_zero e.toGlobal),
      Measure.quasiMeasurePreserving_snd.ae (LiebExistence.ae_ne_zero e.toGlobal),
      LiebExistence.ae_prod_ne e.toGlobal] with z h1 h2 hx hy hxy
    have hnx : 0 < ‖z.1‖ := norm_pos_iff.mpr hx
    have hny : 0 < ‖z.2‖ := norm_pos_iff.mpr hy
    have hnxy : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    dsimp only [F, swKernelENNReal]
    rw [show -(n : ℝ) + e.α = e.α - (n : ℝ) by ring,
      ENNReal.ofReal_mul h1,
      ENNReal.ofReal_mul (Real.rpow_nonneg hnx.le _),
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hnxy.le _) (Real.rpow_nonneg hny.le _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hnxy.le _),
      ← ENNReal.ofReal_rpow_of_pos hnx, ← ENNReal.ofReal_rpow_of_pos hnxy,
      ← ENNReal.ofReal_rpow_of_pos hny, ofReal_norm, ofReal_norm, ofReal_norm]
    ring
  have hmeas_rhs : AEMeasurable (fun z : Space n × Space n =>
      ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2) *
        swKernelENNReal n e.α e.β e.γ z.1 z.2) (volume.prod volume) :=
    hi.aemeasurable.ennreal_ofReal.congr hae_ofReal
  rw [← hpair_eq, ofReal_integral_eq_lintegral_ofReal hi hF_nn,
    lintegral_congr_ae hae_ofReal, lintegral_prod _ hmeas_rhs]
  rfl

/-- Exact identification of the pure bare sharp constant `sharpSWConstant e` (defined via `∫⁻`
over measurable nonnegative unit pairs) with `e.toGlobal.sharp` (defined over signed unit pairs). -/
theorem sharpSWConstant_eq_global_sharp {n : ℕ} (e : BareExponents n) :
    sharpSWConstant e = e.toGlobal.sharp := by
  apply le_antisymm
  · unfold sharpSWConstant
    refine iSup_le fun f => iSup_le fun g => iSup_le fun hfm => iSup_le fun hgm =>
      iSup_le fun hfn => iSup_le fun hgn => iSup_le fun hfnorm => iSup_le fun hgnorm => ?_
    have hunit : e.toGlobal.unitPair (f, g) :=
      (unitPair_iff_eLpNorm_eq_one e f g).mpr
        ⟨hfm.aemeasurable, hgm.aemeasurable, hfnorm, hgnorm⟩
    rw [swFunctionalENNReal_eq_ofReal_pairing e hunit.1 hunit.2.1
      (ae_of_all _ hfn) (ae_of_all _ hgn)]
    have hnn : 0 ≤ e.toGlobal.pairing (f, g) :=
      LiebExistence.pairing_nonneg e.toGlobal hunit.1 hunit.2.1
        (ae_of_all _ hfn) (ae_of_all _ hgn)
    rw [← Real.enorm_eq_ofReal hnn]
    exact e.toGlobal.unit_le_sharp hunit
  · unfold HlsLean.Global.Exponents.sharp
    refine iSup₂_le fun z hz => ?_
    let f₀ : Space n → ℝ := fun x => |hz.1.1.mk z.1 x|
    let g₀ : Space n → ℝ := fun y => |hz.2.1.1.mk z.2 y|
    have hf₀_m : Measurable f₀ := continuous_abs.measurable.comp hz.1.1.measurable_mk
    have hg₀_m : Measurable g₀ := continuous_abs.measurable.comp hz.2.1.1.measurable_mk
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun _ => abs_nonneg _
    have hg₀_nn : ∀ y, 0 ≤ g₀ y := fun _ => abs_nonneg _
    have hf₀_ae : f₀ =ᵐ[volume] fun x => |z.1 x| := hz.1.1.ae_eq_mk.symm.mono fun _ h => by
      dsimp only [f₀]; rw [h]
    have hg₀_ae : g₀ =ᵐ[volume] fun y => |z.2 y| := hz.2.1.1.ae_eq_mk.symm.mono fun _ h => by
      dsimp only [g₀]; rw [h]
    have hf₀_norm : eLpNorm f₀ (ENNReal.ofReal e.p) volume = 1 := by
      have h1 : eLpNorm f₀ (ENNReal.ofReal e.p) volume = eLpNorm z.1 (ENNReal.ofReal e.p) volume := by
        refine (eLpNorm_congr_ae hf₀_ae).trans ?_
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (μ := (volume : Measure (Space n)))
          (p := ENNReal.ofReal e.p) z.1
      rw [h1]
      exact ((unitPair_iff_eLpNorm_eq_one e z.1 z.2).mp hz).2.2.1
    have hg₀_norm : eLpNorm g₀ (ENNReal.ofReal e.q) volume = 1 := by
      have h1 : eLpNorm g₀ (ENNReal.ofReal e.q) volume = eLpNorm z.2 (ENNReal.ofReal e.q) volume := by
        refine (eLpNorm_congr_ae hg₀_ae).trans ?_
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (μ := (volume : Measure (Space n)))
          (p := ENNReal.ofReal e.q) z.2
      rw [h1]
      exact ((unitPair_iff_eLpNorm_eq_one e z.1 z.2).mp hz).2.2.2
    have hunit₀ : e.toGlobal.unitPair (f₀, g₀) :=
      (unitPair_iff_eLpNorm_eq_one e f₀ g₀).mpr
        ⟨hf₀_m.aemeasurable, hg₀_m.aemeasurable, hf₀_norm, hg₀_norm⟩
    -- Compare `|pairing z| ≤ pairing (f₀, g₀)` via `volume.prod volume`
    let Fz : Space n × Space n → ℝ := fun p =>
      z.1 p.1 * (‖p.1‖ ^ (-e.β) * (‖p.1 - p.2‖ ^ (e.α - (n : ℝ)) * ‖p.2‖ ^ (-e.γ) * z.2 p.2))
    let F₀ : Space n × Space n → ℝ := fun p =>
      f₀ p.1 * (‖p.1‖ ^ (-e.β) * (‖p.1 - p.2‖ ^ (e.α - (n : ℝ)) * ‖p.2‖ ^ (-e.γ) * g₀ p.2))
    have hiz : Integrable Fz (volume.prod volume) := by
      simpa only [Fz, BareExponents.toGlobal, Space, finrank_euclideanSpace_fin] using
        SteinWeiss.integrable_product (μ := (volume : Measure (Space n)))
          (LiebExistence.admissible_finrank e.toGlobal) hz.1 hz.2.1
    have hi₀ : Integrable F₀ (volume.prod volume) := by
      simpa only [F₀, BareExponents.toGlobal, Space, finrank_euclideanSpace_fin] using
        SteinWeiss.integrable_product (μ := (volume : Measure (Space n)))
          (LiebExistence.admissible_finrank e.toGlobal) hunit₀.1 hunit₀.2.1
    have hpz : e.toGlobal.pairing z = ∫ p, Fz p ∂(volume.prod volume) := by
      rw [integral_prod Fz hiz]
      simp only [Fz, Exponents.pairing, Exponents.potential, BareExponents.toGlobal, riesz,
        neg_sub, integral_const_mul]
    have hp₀ : e.toGlobal.pairing (f₀, g₀) = ∫ p, F₀ p ∂(volume.prod volume) := by
      rw [integral_prod F₀ hi₀]
      simp only [F₀, Exponents.pairing, Exponents.potential, BareExponents.toGlobal, riesz,
        neg_sub, integral_const_mul]
    have hnorm_le : |e.toGlobal.pairing z| ≤ e.toGlobal.pairing (f₀, g₀) := by
      rw [hpz, hp₀, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm Fz).trans ?_
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₀_ae,
        Measure.quasiMeasurePreserving_snd.ae hg₀_ae] with p h1 h2
      dsimp only [Fz, F₀]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← h1, ← h2]
    calc ‖e.toGlobal.pairing z‖ₑ = ENNReal.ofReal |e.toGlobal.pairing z| := Real.enorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (e.toGlobal.pairing (f₀, g₀)) := ENNReal.ofReal_le_ofReal hnorm_le
      _ = swFunctionalENNReal n e.α e.β e.γ
            (fun x => ENNReal.ofReal (f₀ x)) (fun y => ENNReal.ofReal (g₀ y)) :=
          (swFunctionalENNReal_eq_ofReal_pairing e hunit₀.1 hunit₀.2.1
            (ae_of_all _ hf₀_nn) (ae_of_all _ hg₀_nn)).symm
      _ ≤ sharpSWConstant e := by
          unfold sharpSWConstant
          exact le_iSup_of_le f₀ (le_iSup_of_le g₀ (le_iSup_of_le hf₀_m (le_iSup_of_le hg₀_m
            (le_iSup_of_le hf₀_nn (le_iSup_of_le hg₀_nn (le_iSup_of_le hf₀_norm
              (le_iSup_of_le hg₀_norm le_rfl)))))))

/-- Strict positivity and finiteness of `sharpSWConstant e` for EVERY admissible `BareExponents n`. -/
theorem sharpSWConstant_pos_and_lt_top {n : ℕ} (e : BareExponents n) :
    0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ := by
  rw [sharpSWConstant_eq_global_sharp]
  exact e.toGlobal.sharp_bounds

/-- Exact equivalence between the bare `ℝ≥0∞`-attainment definition `IsBareExtremal e f g` and
`e.toGlobal.extremal (f, g)`. -/
theorem isBareExtremal_iff_global_extremal {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBareExtremal e f g ↔ e.toGlobal.extremal (f, g) := by
  constructor
  · rintro ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, hatt⟩
    have hunit : e.toGlobal.unitPair (f, g) :=
      (unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfnorm, hgnorm⟩
    rw [swFunctionalENNReal_eq_ofReal_pairing e hunit.1 hunit.2.1 hfn hgn,
      sharpSWConstant_eq_global_sharp] at hatt
    have hnn : 0 ≤ e.toGlobal.pairing (f, g) :=
      LiebExistence.pairing_nonneg e.toGlobal hunit.1 hunit.2.1 hfn hgn
    refine ⟨hunit, hfn.and hgn, fun z hz => ?_⟩
    have hle : ‖e.toGlobal.pairing z‖ₑ ≤ ‖e.toGlobal.pairing (f, g)‖ₑ := by
      rw [Real.enorm_eq_ofReal hnn, hatt]
      exact e.toGlobal.unit_le_sharp hz
    have hle' := ENNReal.toReal_mono (by rw [Real.enorm_eq_ofReal hnn]; exact ENNReal.ofReal_ne_top) hle
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hle'
  · intro hext
    obtain ⟨hfm, hgm, hfnorm, hgnorm⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mp hext.1
    have hfn : ∀ᵐ x, 0 ≤ f x := hext.2.1.mono fun _ h => h.1
    have hgn : ∀ᵐ y, 0 ≤ g y := hext.2.1.mono fun _ h => h.2
    refine ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, ?_⟩
    rw [swFunctionalENNReal_eq_ofReal_pairing e hext.1.1 hext.1.2.1 hfn hgn,
      sharpSWConstant_eq_global_sharp]
    have hpair := (Unconditional.extremal_pairing_eq_sharpConst e.toGlobal hext).1
    rw [hpair]
    change ENNReal.ofReal e.toGlobal.sharp.toReal = e.toGlobal.sharp
    exact ENNReal.ofReal_toReal e.toGlobal.sharp_lt_top.ne

theorem bianchiEgnellDeficit_eq_smooth {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bianchiEgnellDeficit e f g = SmoothDependence.deficit e.toGlobal (f, g) := by
  unfold bianchiEgnellDeficit SmoothDependence.deficit LiebExistence.sharpConst
  rw [swFunctional_eq_global_pairing, sharpSWConstant_eq_global_sharp]

theorem bareMazurDistSq_eq_smooth {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bareMazurDistSq e f g = SmoothDependence.distanceSq e.toGlobal (f, g) := by
  unfold bareMazurDistSq SmoothDependence.distanceSq
  congr 1
  ext d
  constructor
  · rintro ⟨F, G, hext, rfl⟩
    refine ⟨(F, G), (isBareExtremal_iff_global_extremal e F G).mp hext, ?_⟩
    simp only [Global.mazurCost, BareExponents.toGlobal, integral_bareMazurMap_sq_eq_mazurDistSq]
  · rintro ⟨⟨F, G⟩, hext, rfl⟩
    refine ⟨F, G, (isBareExtremal_iff_global_extremal e F G).mpr hext, ?_⟩
    simp only [Global.mazurCost, BareExponents.toGlobal, integral_bareMazurMap_sq_eq_mazurDistSq]

theorem bareLpPowerDist_eq_smooth {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bareLpPowerDist e f g = SmoothDependence.powerDistance e.toGlobal (f, g) := by
  unfold bareLpPowerDist SmoothDependence.powerDistance
  congr 1
  ext d
  constructor
  · rintro ⟨F, G, hext, rfl⟩
    exact ⟨(F, G), (isBareExtremal_iff_global_extremal e F G).mp hext,
      (lpPowerCost_eq_global_powerCost e f g F G).symm⟩
  · rintro ⟨⟨F, G⟩, hext, rfl⟩
    exact ⟨F, G, (isBareExtremal_iff_global_extremal e F G).mpr hext,
      lpPowerCost_eq_global_powerCost e f g F G⟩

/-- Exact equivalence between `Unconditional.HasRadialMorseOne e.toGlobal (U, V)` and the pure
bare-Mathlib radial second-variation inequality written directly with `swKernel`. -/
theorem hasRadialMorseOne_iff_bare {n : ℕ} (e : BareExponents n)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) :
    Unconditional.HasRadialMorseOne e.toGlobal (U, V) ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin n), (0 < e.β + e.γ → x₀ = 0) ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n), U (y + x₀) = U (-y + x₀)) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y - x₀‖ * U y ^ (e.P + 1)) = 0 →
          e.P * e.Q *
            (∫ z : EuclideanSpace ℝ (Fin n),
              ((∫ y : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.γ e.β z y * (U y ^ e.P * h ‖y - x₀‖)) / V z) ^ 2 *
                V z ^ (e.Q + 1)) ≤
          ∫ y : EuclideanSpace ℝ (Fin n), h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1) := by
  unfold Unconditional.HasRadialMorseOne
  simp_rw [integral_swKernel_mul_eq_potential_swap]
  rfl

/-- Sharp Stein–Weiss / HLS boundedness, product integrability, and Lieb existence in pure
`HlsLean.Bare` vocabulary (valid for EVERY `n ≥ 1`, EVERY `0 < α < n`, ALL admissible weighted
and unweighted exponents). -/
theorem bare_stein_weiss_bound_and_lieb_existence {n : ℕ} (e : BareExponents n) :
    (0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤) ∧
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) ∧
      ‖swFunctional n e.α e.β e.γ f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    (∃ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G) := by
  obtain ⟨hb, _, _, hpair, _, _⟩ := Unconditional.unconditional_stein_weiss_bound e.toGlobal
  obtain ⟨⟨F, G⟩, hext, _, hradF, hradG, _⟩ := Unconditional.unconditional_lieb_existence e.toGlobal
  refine ⟨sharpSWConstant_pos_and_lt_top e, fun f g hf hg => ?_, F, G,
    (isBareExtremal_iff_global_extremal e F G).mpr hext, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hi := SteinWeiss.integrable_product (μ := volume) (LiebExistence.admissible_finrank e.toGlobal) hf hg
      refine hi.congr (ae_of_all _ fun z => ?_)
      simp only [swKernel, BareExponents.toGlobal, Space, finrank_euclideanSpace_fin, sub_eq_neg_add]
      ring
    · rw [swFunctional_eq_global_pairing, sharpSWConstant_eq_global_sharp]
      exact hpair hf hg
  · exact ⟨fun x y hxy => by
      by_cases hx : x = 0
      · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy, hx, norm_zero])
        rw [hx, hy]
      · have hy : y ≠ 0 := fun h0 => hx (norm_eq_zero.mp (by rw [hxy, h0, norm_zero]))
        exact le_antisymm (hradF.2 y x hy hxy.ge) (hradF.2 x y hx hxy.le), hradF.2⟩
  · exact ⟨fun x y hxy => by
      by_cases hx : x = 0
      · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy, hx, norm_zero])
        rw [hx, hy]
      · have hy : y ≠ 0 := fun h0 => hx (norm_eq_zero.mp (by rw [hxy, h0, norm_zero]))
        exact le_antisymm (hradG.2 y x hy hxy.ge) (hradG.2 x y hx hxy.le), hradG.2⟩

/-- **Bare Theorem 1 (Weighted, `0 < e.β + e.γ, 0 < e.α < n, e.α ≤ 2`, ALL `1 < p, q < ∞`
including sublinear):** pure `HlsLean.Bare` uniqueness of extremizers, explicit centered
normalization & Morse-1 witness, and exhaustion of solutions satisfying `RadialMorseTest`. -/
theorem bare_theorem_1_weighted {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (hw : IsWeighted e) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  obtain ⟨⟨U₀, V₀⟩, ⟨F₀, G₀⟩, hsol, hmorse, hext, hlink, horb_sol, horb_opt⟩ :=
    unconditional_weighted_physical_uniqueness_linked e.toGlobal ho hw
  refine ⟨U₀, V₀, F₀, G₀,
    (isBarePotentialSystem_iff_global_solves e U₀ V₀).mpr hsol,
    (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext,
    BareExponents.toBare_toGlobal e ▸ hlink,
    (hasRadialMorseOne_iff_bare e U₀ V₀).mp hmorse,
    fun U V hUV hm => (samePotentialOrbit_iff_global_orbit e U₀ V₀ U V).mpr
      (horb_sol (U, V) ((isBarePotentialSystem_iff_global_solves e U V).mp hUV)
        ((hasRadialMorseOne_iff_bare e U V).mpr hm)),
    fun F G hFG => (sameNormalizedOrbit_iff_global_orbit e F₀ G₀ F G).mpr
      (horb_opt (F, G) ((isBareExtremal_iff_global_extremal e F G).mp hFG))⟩

/-- **Bare Theorem 1 (Unweighted, `e.β = 0 ∧ e.γ = 0, 0 < e.α < n, e.α ≤ 2`, ALL `1 < p, q < ∞`
including sublinear):** pure `HlsLean.Bare` uniqueness of extremizers, explicit centered
normalization & Morse-1 witness, and exhaustion of solutions satisfying `RadialMorseTest`. -/
theorem bare_theorem_1_unweighted {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (huw : IsUnweightedSymmetric e) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) := by
  obtain ⟨⟨U₀, V₀⟩, ⟨F₀, G₀⟩, hsol, hmorse, hext, hlink, horb_sol, horb_opt⟩ :=
    unconditional_unweighted_physical_uniqueness_linked e.toGlobal ho huw.1 huw.2
  refine ⟨U₀, V₀, F₀, G₀,
    (isBarePotentialSystem_iff_global_solves e U₀ V₀).mpr hsol,
    (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext,
    BareExponents.toBare_toGlobal e ▸ hlink,
    (hasRadialMorseOne_iff_bare e U₀ V₀).mp hmorse,
    fun U V hUV hm => (samePotentialOrbit_iff_global_orbit e U₀ V₀ U V).mpr
      (horb_sol (U, V) ((isBarePotentialSystem_iff_global_solves e U V).mp hUV)
        ((hasRadialMorseOne_iff_bare e U V).mpr hm)),
    fun F G hFG => (sameNormalizedOrbit_iff_global_orbit e F₀ G₀ F G).mpr
      (horb_opt (F, G) ((isBareExtremal_iff_global_extremal e F G).mp hFG))⟩

/-- **Bare Theorem 2(i) (Centered radial second-variation gap on a normalized extremizer
representative, ALL `0 < e.α < n` with `e.α ≤ 2`, weighted and unweighted).** -/
theorem bare_theorem_2_pointwise_radial_gap {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧ IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
      (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : EuclideanSpace ℝ (Fin n),
          ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
            V₀ w ^ (e.Q + 1)) =
        ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
      ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) ≤
          b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) := by
  obtain ⟨⟨U₀, V₀⟩, ⟨F₀, G₀⟩, b, ψ, hb, hsol, hext, hlink, hmorse, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    unconditional_pointwise_radial_gap_linked e.toGlobal ho
  refine ⟨U₀, V₀, F₀, G₀, b, ψ, hb,
    (isBarePotentialSystem_iff_global_solves e U₀ V₀).mpr hsol,
    (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext,
    BareExponents.toBare_toGlobal e ▸ hlink,
    (hasRadialMorseOne_iff_bare e U₀ V₀).mp hmorse,
    hψm, hψb, hψpos, hψcen, ?_, ?_⟩
  · simpa only [integral_swKernel_mul_eq_potential_swap, BareExponents.toGlobal,
      Global.Exponents.P, Global.Exponents.Q, BareExponents.P, BareExponents.Q] using hψsat
  · intro h hh_m hh_b hh_cen hh_orth
    simpa only [integral_swKernel_mul_eq_potential_swap, BareExponents.toGlobal,
      Global.Exponents.P, Global.Exponents.Q, BareExponents.P, BareExponents.Q] using
        hgap h hh_m hh_b hh_cen hh_orth

/-- **Bare Theorem 2(ii) (Uniform centered radial second-variation gap on a normalized extremizer
representative across the unweighted critical hyperbola, fixed `0 < α < n` with `α < 2`).** -/
theorem bare_theorem_2_uniform_radial_gap (n : ℕ) {α : ℝ} (ho : α < 2) :
    ∃ b < (1 : ℝ), ∀ (e : BareExponents n) (F G : EuclideanSpace ℝ (Fin n) → ℝ),
      e.α = α → IsUnweightedSymmetric e → IsBareExtremal e F G →
      ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → ℝ),
        IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
        SameNormalizedOrbit e F₀ G₀ F G ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) =
          ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q *
            (∫ w : EuclideanSpace ℝ (Fin n),
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
            b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) := by
  obtain ⟨b, hb, hunif⟩ := unconditional_uniform_radial_gap_linked n ho
  refine ⟨b, hb, fun e F G hα huw hFG => ?_⟩
  obtain ⟨⟨U₀, V₀⟩, ⟨F₀, G₀⟩, ψ, hsol, hext, hlink, hmorse, horb, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
    hunif e.toGlobal (F, G) hα huw.1 huw.2 ((isBareExtremal_iff_global_extremal e F G).mp hFG)
  refine ⟨U₀, V₀, F₀, G₀, ψ,
    (isBarePotentialSystem_iff_global_solves e U₀ V₀).mpr hsol,
    (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext,
    BareExponents.toBare_toGlobal e ▸ hlink,
    (hasRadialMorseOne_iff_bare e U₀ V₀).mp hmorse,
    (sameNormalizedOrbit_iff_global_orbit e F₀ G₀ F G).mpr horb,
    hψm, hψb, hψpos, hψcen, ?_, ?_⟩
  · simpa only [integral_swKernel_mul_eq_potential_swap, BareExponents.toGlobal,
      Global.Exponents.P, Global.Exponents.Q, BareExponents.P, BareExponents.Q] using hψsat
  · intro h hh_m hh_b hh_cen hh_orth
    simpa only [integral_swKernel_mul_eq_potential_swap, BareExponents.toGlobal,
      Global.Exponents.P, Global.Exponents.Q, BareExponents.P, BareExponents.Q] using
        hgap h hh_m hh_b hh_cen hh_orth

/-- **Bare Theorem 3 (Global Classification of ALL Positive Finite-Energy Solutions for
`1 ≤ P, 1 ≤ Q, 0 < α < n, α ≤ 2`, BOTH weighted AND unweighted, in both potential and density
forms, with the explicit optimizer-to-potential normalization).** -/
theorem bare_theorem_3_global_classification {n : ℕ} (e : BareExponents n)
    (hsup : IsSuperlinear e) (ho : IsLowOrder e) :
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
  obtain ⟨⟨U₀, V₀⟩, ⟨F₀, G₀⟩, hsol, hext, horb_sol, horb_opt⟩ :=
    unconditional_classification_all e.toGlobal hsup.1 hsup.2 ho
  refine ⟨U₀, V₀, F₀, G₀,
    (isBarePotentialSystem_iff_global_solves e U₀ V₀).mpr hsol,
    (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext, ?_,
    fun U V hUV => (samePotentialOrbit_iff_global_orbit e U₀ V₀ U V).mpr
      (horb_sol (U, V) ((isBarePotentialSystem_iff_global_solves e U V).mp hUV)),
    fun u₁ v₁ u₂ v₂ h1 h2 => ?_,
    fun F G hFG => (sameNormalizedOrbit_iff_global_orbit e F₀ G₀ F G).mpr
      (horb_opt (F, G) ((isBareExtremal_iff_global_extremal e F G).mp hFG))⟩
  · apply (isBarePotentialSystem_iff_global_solves e _ _).mpr
    have h := (extremal_to_solves_unconditional e.toGlobal hext).1
    rw [(extremal_pairing_eq_sharpConst e.toGlobal hext).1] at h
    rw [sharpSWConstant_eq_global_sharp]
    exact h
  · have ho1 := horb_sol _ h1.toGlobalSolves
    have ho2 := horb_sol _ h2.toGlobalSolves
    exact sameNormalizedOrbit_of_potentialOrbit_rpow h1.1 h2.1
      (orbit_trans e.toGlobal (orbit_symm e.toGlobal ho1) ho2)

/-- **Bare Theorem 4 (Quantitative Bianchi–Egnell Stability & Scalar Mazur Comparison Sharpness,
ALL admissible `BareExponents n`, `0 < α < n`).** -/
theorem bare_theorem_4_bianchi_egnell_stability {n : ℕ} (e : BareExponents n) :
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume →
      (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g F G : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        IsBareExtremal e F G → (f =ᵐ[volume] F ∨ g =ᵐ[volume] G) →
        c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
        bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g ∧
        c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g) ∧
    (∀ u v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, AEMeasurable (u i) volume ∧ AEMeasurable (v i) volume ∧
        eLpNorm (u i) (ENNReal.ofReal e.p) volume = 1 ∧
        eLpNorm (v i) (ENNReal.ofReal e.q) volume = 1 ∧
        (∀ x, 0 ≤ u i x) ∧ (∀ x, 0 ≤ v i x) ∧
        IsRadialDecreasing (u i) ∧ IsRadialDecreasing (v i)) →
      Tendsto (fun i => bianchiEgnellDeficit e (u i) (v i)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i => bareMazurDistSq e (u (φ i)) (v (φ i))) atTop (𝓝 0)) ∧
    (∀ s : ℝ, 0 < s → s < max 2 e.p → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ e.p + y ^ e.p + z ^ e.p = 1 ∧
        C' * (2 * (y ^ (e.p / 2) - z ^ (e.p / 2)) ^ 2) < ((2 * |y - z| ^ e.p) ^ (1 / e.p)) ^ s) ∧
    (∀ s : ℝ, 0 < s → s < max 2 e.q → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ e.q + y ^ e.q + z ^ e.q = 1 ∧
        C' * (2 * (y ^ (e.q / 2) - z ^ (e.q / 2)) ^ 2) < ((2 * |y - z| ^ e.q) ^ (1 / e.q)) ^ s) := by
  obtain ⟨hup, hone, hcomp, _, _, hopt_p, hopt_q⟩ := unconditional_stability_package e.toGlobal
  have hc_pos : 0 < min (Stability.kappa e.p) (Stability.kappa e.q) :=
    lt_min (Foundations.StabilityFull.kappa_pos e.hp) (Foundations.StabilityFull.kappa_pos e.hq)
  have hcomp_pos : 0 < max (Stability.comparison 2 e.p) (Stability.comparison 2 e.q) :=
    (Stability.comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  refine ⟨fun f g hfm hgm hfn hgn hfnorm hgnorm => ?_,
    ⟨min (Stability.kappa e.p) (Stability.kappa e.q),
     min (Stability.kappa e.p) (Stability.kappa e.q) /
       max (Stability.comparison 2 e.p) (Stability.comparison 2 e.q),
     hc_pos, div_pos hc_pos hcomp_pos, fun f g F G hfm hgm hfn hgn hfnorm hgnorm hFG heq => ?_⟩,
    fun u v huv hdef => ?_, hopt_p, hopt_q⟩
  · rw [bianchiEgnellDeficit_eq_smooth, bareMazurDistSq_eq_smooth]
    exact hup (f, g) ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfnorm, hgnorm⟩, hfn.and hgn⟩
  · rw [bianchiEgnellDeficit_eq_smooth, bareMazurDistSq_eq_smooth, bareLpPowerDist_eq_smooth]
    have hpos : SmoothDependence.PositiveUnit e.toGlobal (f, g) :=
      ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfnorm, hgnorm⟩, hfn.and hgn⟩
    rcases heq with h | h
    · have he : IsBareExtremal e f G := by
        obtain ⟨_, hG, _, hGn, _, hGu, ht⟩ := hFG
        refine ⟨hfm, hG, hfn, hGn, hfnorm, hGu, Eq.trans ?_ ht⟩
        exact lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
      exact (hone (f, g) (f, G) hpos ((isBareExtremal_iff_global_extremal e f G).mp he) (.inl rfl)).2
    · have he : IsBareExtremal e F g := by
        obtain ⟨hF, _, hFn, _, hFu, _, ht⟩ := hFG
        refine ⟨hF, hgm, hFn, hgn, hFu, hgnorm, Eq.trans ?_ ht⟩
        exact lintegral_congr_ae (.of_forall fun x => lintegral_congr_ae (h.mono fun y hy => by simp only [hy]))
      exact (hone (f, g) (F, g) hpos ((isBareExtremal_iff_global_extremal e F g).mp he) (.inr rfl)).2
  · have hrad : ∀ i, (u i, v i) ∈ {z | SmoothDependence.RadialUnit e.toGlobal z} := fun i => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := huv i
      exact ⟨(unitPair_iff_eLpNorm_eq_one e (u i) (v i)).mpr ⟨h1, h2, h3, h4⟩,
        ⟨h5, h7.2⟩, ⟨h6, h8.2⟩⟩
    have hdef' : Tendsto (SmoothDependence.deficit e.toGlobal ∘ fun i => (u i, v i)) atTop (𝓝 0) :=
      hdef.congr fun i => bianchiEgnellDeficit_eq_smooth e (u i) (v i)
    obtain ⟨φ, hφ, htend⟩ := hcomp (fun i => (u i, v i)) hrad hdef'
    exact ⟨φ, hφ, htend.congr fun i => (bareMazurDistSq_eq_smooth e (u (φ i)) (v (φ i))).symm⟩

/-- **Bare Theorem 5 (Dimension dichotomy for the reduced conformal quotient in §7, ALL `n ≥ 1`):**
stated directly with the explicit angle integral `h_n(u)` (with `h_n(u) < 1` explicit) and slope
quotient `log(cosh u) / (4 (1 - h_n(u)))`. The limits of `c_best(t)/t` and `c_loc(t)/t` are outside
this statement. -/
theorem bare_theorem_5_small_weight_dichotomy (n : ℕ) (hn : 1 ≤ n) :
    let h : ℝ → ℝ := fun u =>
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1))⁻¹ *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (n - 1) * (Real.cosh u + Real.sinh u * Real.cos t) ^ (-(n : ℝ) / 2)
    let Q : ℝ → ℝ := fun u => Real.log (Real.cosh u) / (4 * (1 - h u))
    let slope₀ : ℝ := ((n : ℝ) + 1) / (n : ℝ) ^ 2
    (∀ u, 0 < u → h u < 1) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 slope₀) ∧
    ((3 ≤ n ∧ IsGLB (Q '' Ioi 0) slope₀ ∧ ∀ u, 0 < u → slope₀ < Q u) ∨
     (n ≤ 2 ∧ sInf (Q '' Ioi 0) < slope₀ ∧
       ∃! uStar : ℝ, 0 < uStar ∧ ∀ u : ℝ, 0 < u → u ≠ uStar → Q uStar < Q u)) := by
  intro h Q slope₀
  have h5 := unconditional_small_weight_dichotomy_bare n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hH : Foundations.StabilityFull.overlapH n = h := by
    funext u
    unfold Foundations.StabilityFull.overlapH Foundations.StabilityFull.sinPowIntegral
      Foundations.StabilityFull.overlapIntegrand Foundations.StabilityFull.overlapDen
    rfl
  have hQ : Stability.slopeQuotient h = Q := by
    funext u
    unfold Stability.slopeQuotient Stability.shiftCost
    rfl
  have hL : Stability.loc n = slope₀ := rfl
  rw [hH, hQ, hL] at h5
  exact ⟨fun _ hu => hH ▸ Foundations.StabilityFull.overlapH_lt_one n hn hu, h5⟩

/-- **Bare Theorem 6 (Sharp-Constant Strict Log-Convexity, Uniform Interior Lower Curvature,
and Fixed-Order `C¹` Smooth Dependence):** stated directly over `E : ℝ → BareExponents n` and
`Real.log (sharpSWConstant (E t)).toReal` with zero wrapper types. -/
theorem bare_theorem_6_sharp_constant_convexity_hessian {n : ℕ}
    {I : Set ℝ} {E : ℝ → BareExponents n} {v₁ v₂ v₃ v₄ : ℝ}
    (hi : Convex ℝ I)
    (haff : ∀ t ∈ I, ∀ u ∈ I,
      1 / (E u).p - 1 / (E t).p = (u - t) * v₁ ∧
      1 / (E u).q - 1 / (E t).q = (u - t) * v₂ ∧
      (E u).β - (E t).β = (u - t) * v₃ ∧
      (E u).γ - (E t).γ = (u - t) * v₄)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0 ∨ v₃ ≠ 0 ∨ v₄ ≠ 0) :
    StrictConvexOn ℝ I (fun t => Real.log (sharpSWConstant (E t)).toReal) ∧
    (∀ t ∈ interior I, ∃ (μ₁ κ : ℝ), 0 < κ ∧
      (∀ c < κ, ∀ᶠ s in 𝓝 (0 : ℝ),
        Real.log (sharpSWConstant (E t)).toReal + s * μ₁ + c / 2 * s ^ 2 ≤
          Real.log (sharpSWConstant (E (t + s))).toReal) ∧
      ((∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => Real.log (sharpSWConstant (E u)).toReal) x) →
        DifferentiableAt ℝ (deriv (fun u => Real.log (sharpSWConstant (E u)).toReal)) t →
        κ ≤ deriv (deriv (fun u => Real.log (sharpSWConstant (E u)).toReal)) t)) := by
  let Eg : ℝ → Exponents n := fun t => (E t).toGlobal
  let v : SmoothDependence.Velocity := (v₁, v₂, v₃, v₄)
  have hv_ne : v ≠ 0 := by
    intro h0
    simp only [v, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    rcases hv with h | h | h | h
    · exact h h0.1
    · exact h h0.2.1
    · exact h h0.2.2.1
    · exact h h0.2.2.2
  have hAff : SmoothDependence.AffineOn I Eg v := by
    intro t ht u hu
    obtain ⟨h1, h2, h3, h4⟩ := haff t ht u hu
    change SmoothDependence.displacement (Eg t) (Eg u) = (u - t) • v
    simp only [SmoothDependence.displacement, Eg, v, BareExponents.toGlobal,
      Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have h_eg : ∀ u, sharpSWConstant (E u) = (Eg u).sharp :=
    fun u => sharpSWConstant_eq_global_sharp (E u)
  simp_rw [h_eg]
  refine ⟨unconditional_sharp_constant_log_convexity hi hAff hv_ne, fun t ht => ?_⟩
  exact unconditional_interior_curvature_lower hAff ht hv_ne

/-- **Bare Theorem 6b (Unconditional `C¹` Smooth Dependence of `C_♯` and `log C_♯` along
fixed-order `α ≤ 2, P, Q ≥ 1` curves).** -/
theorem bare_theorem_6_smooth_dependence_C1 {n : ℕ} {E : ℝ → BareExponents n} {t : ℝ}
    (ho : IsLowOrder (E t))
    (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (hsup : ∀ᶠ u in 𝓝 t, IsSuperlinear (E u))
    (hβ : ContDiffAt ℝ 1 (fun u => (E u).β) t)
    (hγ : ContDiffAt ℝ 1 (fun u => (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).p) t)
    (hq : ContDiffAt ℝ 1 (fun u => (E u).q) t) :
    ContDiffAt ℝ 1 (fun u => (sharpSWConstant (E u)).toReal) t ∧
    ContDiffAt ℝ 1 (fun u => Real.log (sharpSWConstant (E u)).toReal) t := by
  have h := (SmoothDependence.smooth_dependence_unconditional (E := fun u => (E u).toGlobal)
    ho hl hsup hβ hγ hp hq).2
  simpa only [sharpSWConstant_eq_global_sharp] using h

/-- **Bare Theorem 7 (Paper Theorem 3(iii): Fractional Lane–Emden Distributional Equivalence,
ALL `n ≥ 1`, ALL `0 < α < n`, FULL critical hyperbola):** stated purely with Mathlib's
`Real.fourierIntegral`, `Real.Gamma`, `ContDiff ℝ ∞`, `HasCompactSupport`, `MemLp`, and `∫`. -/
theorem bare_theorem_7_fractional_lane_emden {n : ℕ} {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n)
    {U V : EuclideanSpace ℝ (Fin n) → ℝ}
    (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    let fracLap : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun φ x => (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (2 * Real.pi * ‖ξ‖) ^ α • 𝓕 (fun y => (φ y : ℂ)) ξ) x).re
    let rieszPot : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun g x =>
        (Real.Gamma (((n : ℝ) - α) / 2) /
          (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2))) *
          ∫ y, ‖x - y‖ ^ (-((n : ℝ) - α)) * g y
    ((∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, U x * fracLap φ x) = ∫ x, V x ^ Q * φ x) ∧
     (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, V x * fracLap φ x) = ∫ x, U x ^ P * φ x)) ↔
      (U =ᵐ[volume] rieszPot (fun x => V x ^ Q) ∧
       V =ᵐ[volume] rieszPot (fun x => U x ^ P)) := by
  intro fracLap rieszPot
  have h := unconditional_fractional_lane_emden_bare ha han hp hq crit pu pv hu hv
  have hFL : LeftEdge.fractional α = fracLap := by funext φ x; rfl
  have hRP : Global.rieszPotential α = rieszPot := by funext g x; rfl
  dsimp only [Global.Distributional, Global.Test] at h
  rw [hFL, hRP] at h
  simpa only [and_imp] using h

end BareAdapters

end HlsLean.BareBridge
