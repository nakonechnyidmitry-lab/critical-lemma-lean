import Batteries.Tactic.OpenPrivate
import HlsLean.Foundations.HighOrderGlobalUniqueness
import HlsLean.Foundations.ComplexExtension
import HlsLean.Foundations.PowerSharpnessHLS
import HlsLean.Foundations.MainUpgrades
import Lean.Util.CollectAxioms

/-!
# Power sharpness, phases and duality on the critical hyperbola

Each infimum uses one common optimizer. Two scalar phases are allowed in the
signed and complex problems. The sharpness tests are nonnegative pairs whose
real values and complex inclusions obstruct the same bound.

For the upper estimate we reflect the component with exponent at most two
and apply the sharp complex bound. The estimate for the other component
uses the Euler equation at the actual comparison optimizer.

For duality we distinguish two ranges. Independent exponents at least two
allow a quadratic comparison on both unit spheres. On the critical hyperbola
at least one exponent is below two. The separate slot criterion gives a
nonvacuous HLS conclusion, and the shrinking holes rule out a purely dual
two-component bound on every admissible hyperbola.
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.Bare
open scoped ENNReal

namespace HlsLean.PowerUpperAll

open HlsLean.Global HlsLean.Unconditional HlsLean.BareBridge HlsLean.PowerSharpness

set_option maxHeartbeats 800000

open private sameNormalizedOrbit_symm sameNormalizedOrbit_trans bareExtremal_pos_ae
  from HlsLean.Foundations.MainUpgrades

private lemma unique_moduli {n : ℕ} (e : BareExponents n)
    (F G F' G' : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : IsBareExtremal e F G) (h' : IsBareExtremal e F' G') :
    SameNormalizedOrbit e F G F' G' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, orbit⟩ := HighOrderGlobal.bare_theorem_1_all_orders e
  exact sameNormalizedOrbit_trans e (sameNormalizedOrbit_symm e (orbit F G h)) (orbit F' G' h')

private lemma anchor_value {n : ℕ} (e : BareExponents n) {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) :
    swFunctional n e.α e.β e.γ F G = (sharpSWConstant e).toReal := by
  rw [swFunctional_eq_global_pairing, sharpSWConstant_eq_global_sharp]
  exact (extremal_pairing_eq_sharpConst _ ((isBareExtremal_iff_global_extremal e F G).mp h)).1

theorem bare_theorem_1_complex_uniqueness_all_orders {n : ℕ} (e : BareExponents n) :
    ∃ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₀ G₀ ∧
      IsRadialDecreasing F₀ ∧
      IsRadialDecreasing G₀ ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n), 0 < F₀ x) ∧
      (∀ᵐ y : EuclideanSpace ℝ (Fin n), 0 < G₀ y) ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℂ,
        AEMeasurable f volume →
        AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        ‖∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ₑ =
          sharpSWConstant e →
        ∃ (u v : ℂ) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
          ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            f x = u * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * (F₀ (lam • (x - x₀)) : ℂ)) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            g y = v * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * (G₀ (lam • (y - x₀)) : ℂ)) := by
  obtain ⟨F₀, G₀, hFG₀, hradF, hradG⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨hF₀_pos, hG₀_pos⟩ := bareExtremal_pos_ae e hFG₀
  refine ⟨F₀, G₀, hFG₀, hradF, hradG, hF₀_pos, hG₀_pos, fun f g hfm hgm hfn hgn hatt => ?_⟩
  have hr := (isBareExtremal_iff_global_extremal e F₀ G₀).mp hFG₀
  have hbase : ComplexExt.IsComplexBareExtremal e (fun x => (F₀ x : ℂ)) (fun y => (G₀ y : ℂ)) := by
    have hF := Complex.continuous_ofReal.measurable.comp_aemeasurable hFG₀.1
    have hG := Complex.continuous_ofReal.measurable.comp_aemeasurable hFG₀.2.1
    refine ⟨hF, hG, ?_, ?_, ?_⟩
    · rw [← eLpNorm_norm]; simp only [Complex.norm_real, eLpNorm_norm, hFG₀.2.2.2.2.1]
    · rw [← eLpNorm_norm]; simp only [Complex.norm_real, eLpNorm_norm, hFG₀.2.2.2.2.2.1]
    · rw [← ofReal_norm, ComplexExt.norm_swFunctionalComplex_ofReal e
        (ComplexExt.swProd_real_integrable_of_memLp e hr.1.1 hr.1.2.1), anchor_value e hFG₀,
        abs_of_pos (ComplexExt.sharpSWConstant_toReal_pos e),
        ENNReal.ofReal_toReal (ComplexExt.sharpSWConstant_lt_top e).ne]
  exact ComplexExt.complex_uniqueness_of_nonneg_uniqueness e (unique_moduli e)
    hbase (show ComplexExt.IsComplexBareExtremal e f g from ⟨hfm, hgm, hfn, hgn, hatt⟩)

theorem bare_theorem_1_signed_real_uniqueness_all_orders {n : ℕ} (e : BareExponents n) :
    ∃ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F₀ G₀ ∧
      IsRadialDecreasing F₀ ∧
      IsRadialDecreasing G₀ ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n), 0 < F₀ x) ∧
      (∀ᵐ y : EuclideanSpace ℝ (Fin n), 0 < G₀ y) ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume →
        AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        ‖swFunctional n e.α e.β e.γ f g‖ₑ = sharpSWConstant e →
        ∃ (s₁ s₂ lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
          s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
          0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            f x = s₁ * lam ^ ((n : ℝ) / e.p) * F₀ (lam • (x - x₀))) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            g y = s₂ * lam ^ ((n : ℝ) / e.q) * G₀ (lam • (y - x₀))) := by
  obtain ⟨F₀, G₀, hFG₀, hradF, hradG⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨hF₀_pos, hG₀_pos⟩ := bareExtremal_pos_ae e hFG₀
  refine ⟨F₀, G₀, hFG₀, hradF, hradG, hF₀_pos, hG₀_pos, fun f g hfm hgm hfn hgn hatt => ?_⟩
  have hbase : ComplexExt.IsSignedRealBareExtremal e F₀ G₀ := by
    refine ⟨hFG₀.1, hFG₀.2.1, hFG₀.2.2.2.2.1, hFG₀.2.2.2.2.2.1, ?_⟩
    rw [Real.enorm_eq_ofReal_abs, anchor_value e hFG₀,
      abs_of_pos (ComplexExt.sharpSWConstant_toReal_pos e),
      ENNReal.ofReal_toReal (ComplexExt.sharpSWConstant_lt_top e).ne]
  exact ComplexExt.signed_real_uniqueness_of_nonneg_uniqueness e (unique_moduli e)
    hbase (show ComplexExt.IsSignedRealBareExtremal e f g from ⟨hfm, hgm, hfn, hgn, hatt⟩)

/-! ## Full-orbit witnesses

Only the choice of canonical representative needs a new orbit argument.
The annular estimates apply to any maximizing fiber. We use the existing
separation, hole and oscillating-slab lemmas with that representative.
-/

open private CanonicalExtremizer CanonicalExtremizer.mk orbit_G_separation hls_power_sharpness_p_gt2
  hls_power_sharpness_p_le2 near_orbit_arg_bounds eLpNorm_toReal_ge_setIntegral
  from HlsLean.Foundations.PowerSharpnessHLS

private lemma canonical {n : ℕ} (e : BareExponents n) :
    Nonempty (CanonicalExtremizer e) := by
  let E := e.toGlobal
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  obtain ⟨x, hx_fib, hext_x⟩ := exists_extremal_fiber E
  set U₀ := (physicalPairOfFields E x).1
  set V₀ := (physicalPairOfFields E x).2
  set F₀ := (optimizerOfFields E x).1
  set G₀ := (optimizerOfFields E x).2
  set E_tot := ∫ z : Space n, U₀ z ^ (E.P + 1)
  obtain ⟨_, hEtot_pos, _, _, hf_nn, _, _, hEL1, _⟩ := optimizerOfFields_props E hx_fib
  obtain ⟨_, hRegU, hRegV, _, _⟩ := solves_of_fiber E hx_fib
  obtain ⟨hdec1, hdec2⟩ := fiberDecreasing_unconditional E x hx_fib
  obtain ⟨hreg1, _, hlog1, _, _, _, _, _⟩ := fiber_regular_and_energy E hx_fib
  have hF₀_def : ∀ y, F₀ y = E_tot ^ (-(1 / E.p)) * U₀ y ^ E.P := fun _ => rfl
  have hG₀_def : ∀ y, G₀ y = E_tot ^ (-(1 / E.r)) * V₀ y ^ E.Q := fun _ => rfl
  have hU₀_rad : MovingPlanes.RadialStrict U₀ := by
    refine ⟨fun y z hyz => ?_, fun y z hy hlt => ?_⟩
    · simp only [U₀, physicalPairOfFields, hyz]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hnz : 0 < ‖z‖ := hny.trans hlt
      simp only [U₀, physicalPairOfFields, Secant.physical, Secant.factor]
      have h1 : ‖z‖ ^ (-E.β) ≤ ‖y‖ ^ (-E.β) :=
        Real.rpow_le_rpow_of_nonpos hny hlt.le (neg_nonpos.mpr E.admissible.left)
      have h2 : SecantSpectrum.unroll (E.a - E.β) x.1 ‖z‖ < SecantSpectrum.unroll (E.a - E.β) x.1 ‖y‖ :=
        hdec1 hny hnz hlt
      have h3 : 0 < SecantSpectrum.unroll (E.a - E.β) x.1 ‖z‖ :=
        mul_pos (Real.exp_pos _) (hx_fib.2.1.pos _)
      exact (mul_le_mul_of_nonneg_right h1 h3.le).trans_lt
        (mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos hny _))
  have hV₀_rad : MovingPlanes.RadialStrict V₀ := by
    refine ⟨fun y z hyz => ?_, fun y z hy hlt => ?_⟩
    · simp only [V₀, physicalPairOfFields, hyz]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hnz : 0 < ‖z‖ := hny.trans hlt
      simp only [V₀, physicalPairOfFields, Secant.physical, Secant.factor]
      have h1 : ‖z‖ ^ (-E.γ) ≤ ‖y‖ ^ (-E.γ) :=
        Real.rpow_le_rpow_of_nonpos hny hlt.le (neg_nonpos.mpr E.admissible.right)
      have h2 : SecantSpectrum.unroll (E.b - E.γ) x.2 ‖z‖ < SecantSpectrum.unroll (E.b - E.γ) x.2 ‖y‖ :=
        hdec2 hny hnz hlt
      have h3 : 0 < SecantSpectrum.unroll (E.b - E.γ) x.2 ‖z‖ :=
        mul_pos (Real.exp_pos _) (hx_fib.2.2.1.pos _)
      exact (mul_le_mul_of_nonneg_right h1 h3.le).trans_lt
        (mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos hny _))
  have hF₀_reg : MovingPlanes.Regular F₀ :=
    ⟨fun y hy => mul_pos (Real.rpow_pos_of_pos hEtot_pos _) (Real.rpow_pos_of_pos (hRegU.pos y hy) _),
     (hRegU.meas.pow_const E.P).const_mul _,
     fun y hy => ((hRegU.cont y hy).rpow_const (Or.inl (hRegU.pos y hy).ne')).const_mul _⟩
  have hG₀_reg : MovingPlanes.Regular G₀ :=
    ⟨fun y hy => mul_pos (Real.rpow_pos_of_pos hEtot_pos _) (Real.rpow_pos_of_pos (hRegV.pos y hy) _),
     (hRegV.meas.pow_const E.Q).const_mul _,
     fun y hy => ((hRegV.cont y hy).rpow_const (Or.inl (hRegV.pos y hy).ne')).const_mul _⟩
  have hF₀_rad : MovingPlanes.RadialStrict F₀ :=
    ⟨fun y z hyz => by simp only [hF₀_def, hU₀_rad.1 hyz],
     fun y z hy hlt => mul_lt_mul_of_pos_left
       (Real.rpow_lt_rpow (hRegU.pos z (norm_pos_iff.mp ((norm_pos_iff.mpr hy).trans hlt))).le
         (hU₀_rad.2 y z hy hlt) hP0) (Real.rpow_pos_of_pos hEtot_pos _)⟩
  have hG₀_rad : MovingPlanes.RadialStrict G₀ :=
    ⟨fun y z hyz => by simp only [hG₀_def, hV₀_rad.1 hyz],
     fun y z hy hlt => mul_lt_mul_of_pos_left
       (Real.rpow_lt_rpow (hRegV.pos z (norm_pos_iff.mp ((norm_pos_iff.mpr hy).trans hlt))).le
         (hV₀_rad.2 y z hy hlt) hQ0) (Real.rpow_pos_of_pos hEtot_pos _)⟩
  -- Radial profile `g(r) = E_tot^(-1/p) * (r^(-a) * x.1 (log r))^P` on `[1/2, 4]`
  let g_rad : ℝ → ℝ := fun r => E_tot ^ (-(1 / E.p)) * (r ^ (-E.a) * x.1 (Real.log r)) ^ E.P
  have hg_eq : ∀ y : Space n, y ≠ 0 → F₀ y = g_rad ‖y‖ := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [F₀, optimizerOfFields, U₀, physicalPairOfFields, Secant.physical, Secant.factor,
      SecantSpectrum.unroll, g_rad, E_tot]
    congr 2
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hg_pos : ∀ r : ℝ, 0 < r → 0 < g_rad r := fun r hr =>
    mul_pos (Real.rpow_pos_of_pos hEtot_pos _)
      (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hr _) (hx_fib.2.1.pos _)) _)
  have hg_cont : ContinuousOn g_rad (Icc (1 / 2) 4) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const ?_ (fun r hr => Or.inl
      (mul_pos (Real.rpow_pos_of_pos (by linarith [hr.1] : 0 < r) _) (hx_fib.2.1.pos _)).ne')
    refine (ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (ne_of_gt (show (0 : ℝ) < id r by dsimp; linarith [hr.1])))).mul ?_
    exact x.1.continuous.comp_continuousOn (Real.continuousOn_log.mono fun r hr => ne_of_gt (by linarith [hr.1]))
  obtain ⟨r_min, hr_min_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hg_cont
  obtain ⟨r_max, hr_max_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num, by norm_num⟩ hg_cont
  -- Derivative bound on `[1/2, 4]` from `LogBound x.1`!
  obtain ⟨M_log, hM_log_nn, hM_log⟩ := hlog1
  have hcomp_cont : ContinuousOn (fun r : ℝ => x.1 (Real.log r)) (Icc (1 / 2) 4) :=
    x.1.continuous.comp_continuousOn (Real.continuousOn_log.mono fun r hr => ne_of_gt (by linarith [hr.1]))
  obtain ⟨r_x_min, hr_x_min_mem, hr_x_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hcomp_cont
  obtain ⟨r_x_max, hr_x_max_mem, hr_x_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num, by norm_num⟩ hcomp_cont
  set c_x := x.1 (Real.log r_x_min)
  set C_x := x.1 (Real.log r_x_max)
  have hc_x_pos : 0 < c_x := hx_fib.2.1.pos _
  let u_rad : ℝ → ℝ := fun r => r ^ (-E.a) * x.1 (Real.log r)
  have hu_bounds : ∀ r ∈ Icc (1 / 2 : ℝ) 4,
      (4 : ℝ) ^ (-E.a) * c_x ≤ u_rad r ∧ u_rad r ≤ (1 / 2 : ℝ) ^ (-E.a) * C_x := fun r hr => by
    have ha_pos : 0 < E.a := by
      unfold Exponents.a
      exact div_pos (LiebExistence.dim_pos E) (by linarith)
    have h1 : (4 : ℝ) ^ (-E.a) ≤ r ^ (-E.a) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hr.1]) hr.2 (neg_nonpos.mpr ha_pos.le)
    have h2 : r ^ (-E.a) ≤ (1 / 2 : ℝ) ^ (-E.a) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1 (neg_nonpos.mpr ha_pos.le)
    exact ⟨mul_le_mul h1 (hr_x_min hr) hc_x_pos.le (Real.rpow_pos_of_pos (by linarith [hr.1]) _).le,
      mul_le_mul h2 (hr_x_max hr) (hx_fib.2.1.pos _).le (Real.rpow_pos_of_pos (by norm_num) _).le⟩
  set u_lo := (4 : ℝ) ^ (-E.a) * c_x
  set u_hi := (1 / 2 : ℝ) ^ (-E.a) * C_x
  have hu_lo_pos : 0 < u_lo := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hc_x_pos
  have hu_deriv : ∀ r ∈ Icc (1 / 2 : ℝ) 4,
      HasDerivAt u_rad ((-E.a) * r ^ (-E.a - 1) * x.1 (Real.log r) +
        r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)) r := fun r hr => by
    have hr0 : 0 < r := by linarith [hr.1]
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-E.a)) ((-E.a) * r ^ (-E.a - 1)) r := by
      have hr := (hasDerivAt_id' r).rpow_const (p := -E.a) (Or.inl hr0.ne')
      rwa [one_mul] at hr
    have h2 : HasDerivAt (fun t : ℝ => x.1 (Real.log t)) (deriv x.1 (Real.log r) * r⁻¹) r :=
      (hreg1.diff (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr0.ne')
    exact h1.mul h2
  have hg_deriv : ∀ r ∈ Icc (1 / 2 : ℝ) 4,
      HasDerivAt g_rad (E_tot ^ (-(1 / E.p)) * (E.P * u_rad r ^ (E.P - 1) *
        ((-E.a) * r ^ (-E.a - 1) * x.1 (Real.log r) +
          r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)))) r := fun r hr => by
    have hu_pos : 0 < u_rad r := hu_lo_pos.trans_le (hu_bounds r hr).1
    have h := ((hu_deriv r hr).rpow_const (p := E.P) (Or.inl hu_pos.ne')).const_mul (E_tot ^ (-(1 / E.p)))
    rwa [show (-E.a * r ^ (-E.a - 1) * x.1 (Real.log r) + r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)) *
        E.P * u_rad r ^ (E.P - 1) =
        E.P * u_rad r ^ (E.P - 1) *
        (-E.a * r ^ (-E.a - 1) * x.1 (Real.log r) + r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)) by ring] at h
  set L_u : ℝ := |E.a| * (1 / 2 : ℝ) ^ (-E.a - 1) * C_x + (1 / 2 : ℝ) ^ (-E.a) * (M_log * C_x * 2)
  set L_rad : ℝ := E_tot ^ (-(1 / E.p)) * (E.P * max (u_lo ^ (E.P - 1)) (u_hi ^ (E.P - 1)) * L_u)
  have hL_u_nn : 0 ≤ L_u := by
    have hCx_nn : 0 ≤ C_x := (hx_fib.2.1.pos _).le
    exact add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le) hCx_nn)
      (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (mul_nonneg (mul_nonneg hM_log_nn hCx_nn) (by norm_num)))
  have hL_nn : 0 ≤ L_rad :=
    mul_nonneg (Real.rpow_pos_of_pos hEtot_pos _).le
      (mul_nonneg (mul_nonneg hP0.le (le_max_of_le_left (Real.rpow_pos_of_pos hu_lo_pos _).le)) hL_u_nn)
  have hg_deriv_bd : ∀ r ∈ Icc (1 / 2 : ℝ) 4, ‖deriv g_rad r‖ ≤ L_rad := fun r hr => by
    rw [(hg_deriv r hr).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hEtot_pos _), abs_mul, abs_mul,
      abs_of_pos hP0, abs_of_pos (Real.rpow_pos_of_pos (hu_lo_pos.trans_le (hu_bounds r hr).1) _)]
    have h1 : u_rad r ^ (E.P - 1) ≤ max (u_lo ^ (E.P - 1)) (u_hi ^ (E.P - 1)) := by
      rcases le_or_gt (E.P - 1) 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos hu_lo_pos (hu_bounds r hr).1 hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (hu_lo_pos.trans_le (hu_bounds r hr).1).le (hu_bounds r hr).2 hgt.le).trans
          (le_max_right _ _)
    have h2 : |(-E.a) * r ^ (-E.a - 1) * x.1 (Real.log r) +
        r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)| ≤ L_u := by
      have ha_pos : 0 < E.a := by unfold Exponents.a; exact div_pos (LiebExistence.dim_pos E) (by linarith)
      have hr0 : 0 < r := by linarith [hr.1]
      have hterm1 : |(-E.a) * r ^ (-E.a - 1) * x.1 (Real.log r)| ≤ |E.a| * (1 / 2 : ℝ) ^ (-E.a - 1) * C_x := by
        have hxpos : 0 < x.1 (Real.log r) := hx_fib.2.1.pos _
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_of_pos hxpos]
        have hp_le : r ^ (-E.a - 1) ≤ (1 / 2 : ℝ) ^ (-E.a - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1 (by linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)) (hr_x_max hr)
          (hx_fib.2.1.pos _).le (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le)
      have hterm2 : |r ^ (-E.a) * (deriv x.1 (Real.log r) * r⁻¹)| ≤ (1 / 2 : ℝ) ^ (-E.a) * (M_log * C_x * 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_of_pos (inv_pos.mpr hr0)]
        have hp_le : r ^ (-E.a) ≤ (1 / 2 : ℝ) ^ (-E.a) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1 (by linarith)
        have hd_le : |deriv x.1 (Real.log r)| ≤ M_log * C_x :=
          (hM_log (Real.log r)).trans (mul_le_mul_of_nonneg_left (hr_x_max hr) hM_log_nn)
        have hinv_le : r⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hr0 two_pos]; linarith [hr.1]
        have hprod : |deriv x.1 (Real.log r)| * r⁻¹ ≤ M_log * C_x * 2 :=
          mul_le_mul hd_le hinv_le (inv_pos.mpr hr0).le (mul_nonneg hM_log_nn (hx_fib.2.1.pos _).le)
        exact mul_le_mul hp_le hprod (mul_nonneg (abs_nonneg _) (inv_pos.mpr hr0).le)
          (Real.rpow_pos_of_pos (by norm_num) _).le
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hEtot_pos _).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hP0.le) h2 (abs_nonneg _)
      (mul_nonneg hP0.le (le_max_of_le_left (Real.rpow_pos_of_pos hu_lo_pos _).le))
  have hg_lip : ∀ r₁ ∈ Icc (1 / 2 : ℝ) 4, ∀ r₂ ∈ Icc (1 / 2 : ℝ) 4,
      |g_rad r₁ - g_rad r₂| ≤ L_rad * |r₁ - r₂| := by
    intro r₁ hr₁ r₂ hr₂
    have h := (convex_Icc (1 / 2 : ℝ) 4).norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hg_deriv r hr).differentiableAt)
      (fun r hr => hg_deriv_bd r hr) hr₂ hr₁
    simpa only [Real.norm_eq_abs] using h
  refine ⟨CanonicalExtremizer.mk F₀ G₀
    ((isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext_x) hext_x
    (fun F G hFG => unique_moduli e F₀ G₀ F G
      ((isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext_x) hFG)
    (fun y => (hf_nn y).1) (fun y => (hf_nn y).2) hF₀_reg hG₀_reg hF₀_rad hG₀_rad
    (g_rad r_min) (g_rad r_max) (hg_pos r_min (by linarith [hr_min_mem.1]))
    (fun y hlo hhi => by
      rw [hg_eq y (norm_pos_iff.mp (by linarith))]; exact hr_min ⟨hlo, hhi⟩)
    (fun y hlo hhi => by
      rw [hg_eq y (norm_pos_iff.mp (by linarith))]; exact hr_max ⟨hlo, hhi⟩)
    L_rad hL_nn (fun y₁ y₂ h1lo h1hi h2lo h2hi => by
      rw [hg_eq y₁ (norm_pos_iff.mp (by linarith)), hg_eq y₂ (norm_pos_iff.mp (by linarith))]
      exact (hg_lip ‖y₁‖ ⟨h1lo, h1hi⟩ ‖y₂‖ ⟨h2lo, h2hi⟩).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y₁ y₂) hL_nn))
    (fun h => by
      rw [swFunctional_eq_global_pairing e h G₀]
      unfold Global.Exponents.pairing
      have hpair_eq : E.pairing (F₀, G₀) = (sharpSWConstant e).toReal := by
        rw [(extremal_pairing_eq_sharpConst E hext_x).1, sharpSWConstant_eq_global_sharp]
        rfl
      have hae : (fun z => h z * E.potential E.β E.γ G₀ z) =ᵐ[volume]
          fun z => (sharpSWConstant e).toReal * (h z * F₀ z ^ (e.p - 1)) := by
        filter_upwards [hEL1] with z hz
        change E.potential E.β E.γ G₀ z = E.pairing (F₀, G₀) * F₀ z ^ (e.p - 1) at hz
        rw [hz, hpair_eq]; ring
      rw [integral_congr_ae hae, integral_const_mul])⟩

private lemma witness_p {n : ℕ} (e : BareExponents n)
    (s : ℝ) (hs0 : 0 < s) (hsp : s < max 2 e.p) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g := by
  obtain ⟨C⟩ := canonical e
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := orbit_G_separation e C
  rcases lt_or_ge 2 e.p with hp2 | hp2
  · rw [max_eq_right hp2.le] at hsp
    exact hls_power_sharpness_p_gt2 e C hδ₀_pos hδ₀ hs0 hsp hc
  · rw [max_eq_left hp2] at hsp
    exact hls_power_sharpness_p_le2 e C hδ₀_pos hδ₀ hs0 hsp hc

private lemma witness_q {n : ℕ} (e : BareExponents n)
    (s : ℝ) (hs0 : 0 < s) (hsq : s < max 2 e.q) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e (max 2 e.p) s f g := by
  obtain ⟨g, f, hunit, hlt⟩ := witness_p (swapExponents e) s hs0 hsq c hc
  have hunit' : NonnegativeUnit e f g := (nonnegativeUnit_swap e f g).mp hunit
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    ((unitPair_iff_eLpNorm_eq_one e f g).mpr
      ⟨hunit'.1, hunit'.2.1, hunit'.2.2.2.2.1, hunit'.2.2.2.2.2⟩).1
  have hg_mem : MemLp g (ENNReal.ofReal e.q) volume :=
    ((unitPair_iff_eLpNorm_eq_one e f g).mpr
      ⟨hunit'.1, hunit'.2.1, hunit'.2.2.2.2.1, hunit'.2.2.2.2.2⟩).2.1
  change bianchiEgnellDeficit (swapExponents e) g f <
    c * powerDistanceAt (swapExponents e) s (max 2 e.p) g f at hlt
  rw [bianchiEgnellDeficit_swap e hf_mem hg_mem, powerDistanceAt_swap e (max 2 e.p) s f g] at hlt
  exact ⟨f, g, hunit', hlt⟩

open Stability

variable {n : ℕ}

private lemma unit_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} (hp : 0 < p) {f : Space n → E} (h : AEMeasurable f volume)
    (hn : eLpNorm f (ENNReal.ofReal p) volume = 1) : UnitLp volume p f := by
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    ⟨h.aestronglyMeasurable, by rw [hn]; exact ENNReal.one_lt_top⟩
  have hnorm : eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal p) volume = 1 := by
    rw [eLpNorm_norm, hn]
  refine ⟨hf, ?_⟩
  simpa only [moment, abs_of_nonneg (norm_nonneg _)] using
    ((eLpNorm_eq_one_iff_memLp_integral hp hf.norm.1.aemeasurable).mp hnorm).2

private lemma norm_eq_power {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {f : Space n → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal = powerNorm volume p f := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← one_div]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (moment_nonneg _ _ _) _)

private lemma anchor_slots (e : BareExponents n) {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) : UnitLp volume e.p F ∧ UnitLp volume e.q G :=
  ⟨unit_of_norm e.p_pos h.1 h.2.2.2.2.1, unit_of_norm e.q_pos h.2.1 h.2.2.2.2.2.1⟩

private lemma exists_anchor (e : BareExponents n) : ∃ F G, IsBareExtremal e F G := by
  obtain ⟨F,G,h,_,_⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
  exact ⟨F,G,h⟩

private lemma unit_cast {p : ℝ} {F : Space n → ℝ} (h : UnitLp volume p F)
    {u : ℂ} (hu : ‖u‖ = 1) : UnitLp volume p (fun x => u * (F x : ℂ)) := by
  refine ⟨h.1.ofReal.const_mul u, ?_⟩
  simpa only [moment, norm_mul, hu, one_mul, Complex.norm_real] using h.2

private lemma unit_sign {p : ℝ} {F : Space n → ℝ} (h : UnitLp volume p F)
    {u : ℝ} (hu : u ∈ ({-1, 1} : Set ℝ)) : UnitLp volume p (fun x => u * F x) := by
  have hu' : ‖u‖ = 1 := by rcases hu with rfl|rfl <;> norm_num
  refine ⟨h.1.const_mul u, ?_⟩
  simpa only [moment, norm_mul, hu', one_mul] using h.2

/-! ## Reflection in the slot with exponent at most two

If ‖f‖ = ‖F‖ = 1, the estimate below gives
‖2F - f‖ ≤ 1 + 4 d(f,F)². Combining the sharp bound on (2F - f,g)
with the Euler equation at (F,G) avoids estimating an indefinite mixed
term by a product of two primal distances.
-/

private lemma tangent_pow {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    {b u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    b ^ p ≤ u ^ p + p / 2 * u ^ (p - 2) * (b^2 - u^2) := by
  have h := rpow_one_add_le_one_add_mul_self (s := (b/u)^2 - 1)
    (by nlinarith [sq_nonneg (b/u)]) (show 0 ≤ p/2 by linarith) (by linarith)
  rw [show (1:ℝ) + ((b/u)^2 - 1) = (b/u)^2 by ring, ← Real.rpow_two,
    ← Real.rpow_mul (div_nonneg hb hu.le), show (2:ℝ)*(p/2) = p by ring,
    Real.div_rpow hb hu.le, div_le_iff₀ (Real.rpow_pos_of_pos hu _)] at h
  apply h.trans_eq
  rw [Real.rpow_two (b/u), div_pow, Real.rpow_sub hu, Real.rpow_two u]
  generalize hv : u^2 = v
  have hvp : 0 < v := by rw [← hv]; positivity
  field_simp

private lemma tangent_one {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) : b ^ p ≤ 1 + p/2 * (b^2 - 1) := by
  simpa only [Real.one_rpow, one_pow, mul_one] using tangent_pow hp h₂ hb one_pos

private lemma reflection_small {p a : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    (ha : 0 ≤ a) (ha₃ : a ≤ 3) :
    a ^ p - 1 + p/2 * ((a-2)^2 - 1) ≤ 4*p*(a^(p/2)-1)^2 := by
  have hp0 := zero_lt_one.trans hp
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hroot := Real.sqrt_nonneg a
  have he : a^(p/2) = (Real.sqrt a)^p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; ring_nf
  rcases le_total a 1 with h | h
  · have hr : a^(p/2) ≤ Real.sqrt a := by
      rw [he]
      exact Real.rpow_le_self_of_le_one hroot (by nlinarith) hp.le
    have hdist : 1-a ≤ 2*(1-a^(p/2)) := by nlinarith [sq_nonneg (Real.sqrt a - 1)]
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h) hdist 2) hp0.le
    linarith only [hsq, tangent_one hp h₂ ha]
  · have hr : 1 ≤ Real.sqrt a := by nlinarith
    have hg := one_add_mul_self_le_rpow_one_add (s := Real.sqrt a - 1)
      (by linarith) hp.le
    rw [show 1 + (Real.sqrt a - 1) = Real.sqrt a by ring, ← he] at hg
    have hsq : p^2 * (a-1)^2 ≤ 8 * (a^(p/2)-1)^2 := by
      have hh : (Real.sqrt a + 1)^2 ≤ 8 := by nlinarith
      calc
        _ = (Real.sqrt a + 1)^2 * (p * (Real.sqrt a - 1))^2 := by
          rw [show a-1 = (Real.sqrt a + 1)*(Real.sqrt a - 1) by nlinarith]; ring
        _ ≤ 8 * (a^(p/2)-1)^2 := mul_le_mul hh
          (pow_le_pow_left₀ (mul_nonneg hp0.le (sub_nonneg.mpr hr)) (by linarith) _) (sq_nonneg _)
          (by norm_num)
    have ht := rpow_one_add_le_one_add_mul_self (s := a-1)
      (by linarith) (show 0 ≤ p-1 by linarith) (by linarith)
    rw [show 1 + (a - 1) = a by ring, Real.rpow_sub_one (by linarith : a ≠ 0),
      div_le_iff₀ (by linarith : 0 < a)] at ht
    have hv : 3*p-2 ≤ p^3 := by nlinarith [mul_nonneg (sq_nonneg (p-1)) (show 0 ≤ p+2 by linarith)]
    linarith only [ht, mul_le_mul_of_nonneg_right hv (sq_nonneg (a-1)),
      mul_le_mul_of_nonneg_left hsq hp0.le]

private lemma reflection_large {p a : ℝ} (hp : 1 < p) (ha : 3 ≤ a) :
    a ^ p + (a-2) ^ p - 2 ≤ 4*p*(a^(p/2)-1)^2 := by
  have hp0 := zero_lt_one.trans hp
  have ha0 : 0 < a := by linarith
  have ht : ∀ x : ℝ, 1 ≤ x → x ≤ a → x ^ p - 1 ≤ p * a^(p-1) * (x-1) := by
    intro x hx hxa
    have hx0 := zero_lt_one.trans_le hx
    have h := one_add_mul_self_le_rpow_one_add (s := 1/x - 1)
      (by linarith [one_div_pos.mpr hx0]) hp.le
    rw [show 1+(1/x-1) = 1/x by ring, Real.div_rpow zero_le_one hx0.le,
      Real.one_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)] at h
    refine le_trans (b := p * x^(p-1) * (x-1)) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx0.le hxa (by linarith : 0 ≤ p-1)) hp0.le) (sub_nonneg.mpr hx))
    rw [Real.rpow_sub_one hx0.ne']
    field_simp at h ⊢
    linarith only [h]
  have hr : 1 ≤ Real.sqrt a := by nlinarith [Real.sq_sqrt ha0.le, Real.sqrt_nonneg a]
  have hsmall : 2*(a-2) ≤ 4*(Real.sqrt a-1)^2 := by
    nlinarith [Real.sq_sqrt ha0.le, sq_nonneg (Real.sqrt a-2)]
  let t := a^((p-1)/2)
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by linarith)
  have hts : t^2 = a^(p-1) := by
    rw [← Real.rpow_two]; unfold t; rw [← Real.rpow_mul ha0.le]; ring_nf
  have he : t * Real.sqrt a = a^(p/2) := by
    unfold t; rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha0]; ring_nf
  have hd : t*(Real.sqrt a-1) ≤ a^(p/2)-1 := by linarith only [he,ht1]
  have hsq := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ht1) (sub_nonneg.mpr hr)) hd 2
  rw [mul_pow, hts] at hsq
  have hu := mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg hp0.le (Real.rpow_nonneg ha0.le (p-1)))
  linarith only [ht a (by linarith) le_rfl, ht (a-2) (by linarith) (by linarith),
    hu, mul_le_mul_of_nonneg_left hsq hp0.le]

private lemma reflection_scalar {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) (z : ℂ) :
    ‖z‖ ^ p + ‖(2 : ℂ) - z‖ ^ p ≤ 2 + 4*p*‖mazur p z - 1‖^2 := by
  let a := ‖z‖
  let b := ‖(2 : ℂ) - z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hp0 := zero_lt_one.trans hp
  have hφ : 0 ≤ a - z.re := sub_nonneg.mpr (Complex.re_le_norm z)
  have hb2 : b^2 = (a-2)^2 + 4*(a-z.re) := by
    unfold a b
    rw [norm_sub_rev, ComplexExt.complex_norm_sub_sq]
    norm_num [Complex.mul_re]
    ring
  have hD : ‖mazur p z - 1‖^2 =
      (a^(p/2)-1)^2 + 2 * a^(p/2-1) * (a-z.re) := by
    have hn : ‖mazur p z‖ = a^(p/2) := norm_radial (half_pos hp0) z
    have he : (mazur p z).re = a^(p/2-1)*z.re := by
      rw [mazur, radial, Complex.real_smul, Complex.re_ofReal_mul]
    have hpow : a^(p/2-1)*a = a^(p/2) := by
      simpa using (Real.rpow_add_one' (y := p/2-1) ha (by linarith)).symm
    rw [ComplexExt.complex_norm_sub_sq, hn, norm_one, star_one, mul_one, he]
    linarith only [hpow]
  rw [hD]
  change a^p + b^p ≤ _
  rcases le_total a 3 with h | h
  · have hφ' : a-z.re ≤ 4 * a^(p/2-1) * (a-z.re) := by
      rcases ha.eq_or_lt with h0 | h0
      · have hz : z = 0 := norm_eq_zero.mp h0.symm
        simp [← h0,hz]
      have he : a ^ (1 - p/2) ≤ 4 := by
        rcases le_total a 1 with hl | hl
        · exact (Real.rpow_le_one ha hl (by linarith : 0 ≤ 1-p/2)).trans (by norm_num)
        exact (Real.rpow_le_self_of_one_le hl (by linarith : 1-p/2 ≤ 1)).trans (by linarith)
      refine le_mul_of_one_le_left hφ ?_
      rw [show p/2-1 = -(1-p/2) by ring, Real.rpow_neg ha, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos h0 _)]
      exact he
    have hh := tangent_one hp h₂ hb
    rw [hb2] at hh
    linarith only [reflection_small hp h₂ ha h, hh, mul_le_mul_of_nonneg_left hφ' hp0.le]
  · have hu : 0 < a-2 := by linarith
    have he : (a-2)^(p-2) ≤ 4 * a^(p/2-1) := by
      have h2 : a ≤ 4 * (a-2)^2 := by nlinarith
      have h3 := Real.rpow_le_rpow_of_nonpos (show 0 < a by linarith) h2
        (show p/2-1 ≤ 0 by linarith)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two,
        ← Real.rpow_mul hu.le, show (2:ℝ)*(p/2-1) = p-2 by ring] at h3
      have h4 : 1 ≤ 4 * (4:ℝ)^(p/2-1) := by
        rw [mul_comm, ← Real.rpow_add_one (by norm_num : (4:ℝ) ≠ 0), sub_add_cancel]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      linarith only [h3, mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu.le (p-2))]
    have hh := tangent_pow hp h₂ hb hu
    rw [hb2] at hh
    linarith only [reflection_large hp h, hh, mul_le_mul_of_nonneg_left he (mul_nonneg hp0.le hφ)]

open ComplexExt (swFunctionalComplex complexDeficit bareExtremal_euler_equations
  swProd_complex_integrable_of_memLp sharpSWConstant_toReal_pos)
open Foundations.StabilityFull (mazurCostC_le_two_mul mazurCostC)

private lemma scaled_mazur (z : ℂ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ‖mazur p ((a : ℂ) * z) - mazur p (a : ℂ)‖^2 =
      a^p * ‖mazur p z - 1‖^2 := by
  have h : mazur p ((a : ℂ) * z) - mazur p (a : ℂ) =
      (a ^ (p/2)) • (mazur p z - 1) := by
    have he : a ^ (p/2-1) * a = a ^ (p/2) := by
      simpa using (Real.rpow_add_one' (y := p/2-1) ha.le (by linarith)).symm
    simp only [mazur, radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.mul_rpow ha.le (norm_nonneg _), Complex.real_smul, Complex.ofReal_mul, ← he]
    ring
  rw [h, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_pow,
    ← Real.rpow_two (a^(p/2)), ← Real.rpow_mul ha.le, div_mul_cancel₀ _ two_ne_zero]

private lemma support_scalar {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (w : ℂ) :
    ‖(a : ℂ)‖^p + (‖w‖^p - ‖(a : ℂ)‖^p)/p - 2*‖mazur p w - mazur p (a : ℂ)‖^2
      ≤ w.re * a^(p-1) := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = (a : ℂ) * z :=
    ⟨w/a, (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')).symm⟩
  have h := mazurCostC_le_two_mul hp z
  unfold mazurCostC at h
  rw [scaled_mazur z (zero_lt_one.trans hp) ha, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _), Complex.re_ofReal_mul,
    mul_comm a z.re, mul_assoc z.re, mul_comm a (a^(p-1)), ← Real.rpow_add_one ha.ne', sub_add_cancel]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le p)]

private lemma reflect_point {p a : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) (ha : 0 < a) (w : ℂ) :
    ‖w‖^p + ‖2 * (a : ℂ) - w‖^p ≤
      2 * ‖(a : ℂ)‖^p + 4*p*‖mazur p w - mazur p (a : ℂ)‖^2 := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = (a : ℂ) * z :=
    ⟨w/a, (mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')).symm⟩
  rw [scaled_mazur z (zero_lt_one.trans hp) ha,
    show 2 * (a : ℂ) - a * z = (a : ℂ) * (2-z) by ring, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le (norm_nonneg _), Real.mul_rpow ha.le (norm_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left (reflection_scalar hp h₂ z) (Real.rpow_nonneg ha.le p)]

private lemma mazur_int {p : ℝ} (hp : 0 < p) {f F : Space n → ℂ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F) :
    Integrable (fun x => ‖mazur p (f x) - mazur p (F x)‖^2) volume := by
  simpa only [Pi.sub_apply, Real.rpow_two, mazur] using
    moment_int two_pos ((radial_mem hp two_pos hf.1).sub (radial_mem hp two_pos hF.1))

private lemma cast_unit {p : ℝ} {F : Space n → ℝ} (hF : UnitLp volume p F) :
    UnitLp volume p (fun x => (F x : ℂ)) := by
  simpa only [one_mul] using unit_cast hF (norm_one (α := ℂ))

private lemma reflect_norm {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    {f : Space n → ℂ} {F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F) (hpos : ∀ᵐ x, 0 < F x) :
    (eLpNorm (fun x => 2 * (F x : ℂ) - f x) (ENNReal.ofReal p) volume).toReal ≤
      1 + 4 * mazurDistSq volume p f (fun x => (F x : ℂ)) := by
  have hp0 := zero_lt_one.trans hp
  let A := fun x => (F x : ℂ)
  let w := fun x => 2 * A x - f x
  have hA := cast_unit hF
  have hw : MemLp w (ENNReal.ofReal p) volume := (hA.1.const_mul 2).sub hf.1
  have hi := moment_int hp0 hf.1
  have hj := moment_int hp0 hw
  have hk := moment_int hp0 hA.1
  have hm := mazur_int hp0 hf hA
  have hb : (∫ x, ‖f x‖^p + ‖w x‖^p) ≤
      ∫ x, 2 * ‖A x‖^p + 4*p * ‖mazur p (f x) - mazur p (A x)‖^2 :=
    integral_mono_ae (hi.add hj) ((hk.const_mul 2).add (hm.const_mul (4*p)))
      (hpos.mono fun x hx => reflect_point hp h₂ hx (f x))
  rw [integral_add hi hj, integral_add (hk.const_mul 2) (hm.const_mul (4*p)),
    integral_const_mul, integral_const_mul] at hb
  change moment volume p f + moment volume p w ≤
    2 * moment volume p A + 4*p * mazurDistSq volume p f A at hb
  rw [hf.2, hA.2] at hb
  have h0 := moment_nonneg volume p w
  have ht := rpow_one_add_le_one_add_mul_self (s := moment volume p w - 1)
    (by linarith) (one_div_pos.mpr hp0).le ((div_le_one hp0).mpr hp.le)
  rw [show 1+(moment volume p w-1) = moment volume p w by ring] at ht
  rw [norm_eq_power hp0 hw, powerNorm]
  refine ht.trans (add_le_add le_rfl ?_)
  rw [one_div, inv_mul_le_iff₀ hp0]
  change moment volume p w - 1 ≤ p * (4 * mazurDistSq volume p f A)
  linarith only [hb]

private lemma transpose (e : BareExponents n) (f g : Space n → ℂ) :
    swFunctionalComplex (swapExponents e) g f = swFunctionalComplex e f g := by
  unfold swFunctionalComplex
  rw [← integral_prod_swap (fun z : Space n × Space n =>
    f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [swapExponents, Prod.swap]
  rw [swKernel_swap]; ring

private lemma support_at (e : BareExponents n) {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) {f : Space n → ℂ} (hf : UnitLp volume e.p f) :
    (sharpSWConstant e).toReal *
      (1 - 2 * mazurDistSq volume e.p f (fun x => (F x : ℂ))) ≤
      ‖swFunctionalComplex e f (fun x => (G x : ℂ))‖ := by
  obtain ⟨hF,hG⟩ := anchor_slots e h
  obtain ⟨hpos,hE,_⟩ := bareExtremal_euler_equations e h
  let A := fun x => (F x : ℂ)
  let r := fun x => (f x).re
  have hr : MemLp r (ENNReal.ofReal e.p) volume :=
    hf.1.of_le (Complex.continuous_re.comp_aestronglyMeasurable hf.1.1)
      (ae_of_all _ fun x => Complex.abs_re_le_norm (f x))
  have he : swFunctional n e.α e.β e.γ r G =
      (swFunctionalComplex e f (fun x => (G x : ℂ))).re := by
    have hi := swProd_complex_integrable_of_memLp e hf.1 (cast_unit hG).1
    rw [ComplexExt.swFunctional_eq_integral_prod e
      (ComplexExt.swProd_real_integrable_of_memLp e hr hG.1)]
    refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [r, Complex.mul_re]
    ring
  apply le_trans _ (Complex.re_le_norm _)
  rw [← he, swFunctional_eq_global_pairing, Global.Exponents.pairing]
  let C := (sharpSWConstant e).toReal
  have hC : 0 < C := sharpSWConstant_toReal_pos e
  have hA := cast_unit hF
  have h1 := moment_int e.p_pos hA.1
  have h2 := moment_int e.p_pos hf.1
  have h3 := mazur_int e.p_pos hf hA
  let T := fun x => ‖A x‖^e.p + (‖f x‖^e.p - ‖A x‖^e.p)/e.p -
      2*‖mazur e.p (f x) - mazur e.p (A x)‖^2
  have hint : Integrable T volume :=
    (h1.add ((h2.sub h1).div_const e.p)).sub (h3.const_mul 2)
  have hI : (∫ x, T x) = 1 - 2 * mazurDistSq volume e.p f A := by
    unfold T
    have h4 : Integrable (fun x => (‖f x‖^e.p - ‖A x‖^e.p)/e.p) volume :=
      (h2.sub h1).div_const e.p
    have h5 : Integrable (fun x => ‖A x‖^e.p + (‖f x‖^e.p - ‖A x‖^e.p)/e.p) volume :=
      h1.add h4
    rw [integral_sub h5 (h3.const_mul 2),
      integral_add h1 h4, integral_div, integral_sub h2 h1,
      integral_const_mul]
    change moment volume e.p A + (moment volume e.p f - moment volume e.p A)/e.p - _ = _
    rw [hA.2, hf.2, sub_self, zero_div, add_zero]
    rfl
  rw [← hI, ← integral_const_mul]
  refine integral_mono_ae (hint.const_mul C) (e.toGlobal.pairing_integrable hr hG.1) ?_
  filter_upwards [hpos,hE] with x hx hy
  change C * T x ≤ r x * e.toGlobal.potential e.β e.γ G x
  rw [hy, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (support_scalar e.hp hx.1 (f x)) hC.le

private lemma upper_left (e : BareExponents n) (hp : e.p ≤ 2)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    complexDeficit e f g ≤ 4 * (mazurDistSq volume e.p f (fun x => (F x : ℂ)) +
      mazurDistSq volume e.q g (fun x => (G x : ℂ))) := by
  let A := fun x => (F x : ℂ)
  let w := fun x => 2 * A x - f x
  have hA : UnitLp volume e.p A := cast_unit (anchor_slots e h).1
  have hw : MemLp w (ENNReal.ofReal e.p) volume := (hA.1.const_mul 2).sub hf.1
  have hC := sharpSWConstant_toReal_pos e
  have hs := support_at (swapExponents e) ((isBareExtremal_swap e F G).mpr h) hg
  rw [sharpSWConstant_swap, transpose] at hs
  have ht := reflect_norm e.hp hp hf (anchor_slots e h).1
    ((bareExtremal_euler_equations e h).1.mono fun _ hx => hx.1)
  have he : eLpNorm g (ENNReal.ofReal e.q) volume = 1 := by
    rw [hg.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr e.q_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal e.q_pos.le]
    change ENNReal.ofReal (moment volume e.q g ^ e.q⁻¹) = 1
    rw [hg.2, Real.one_rpow, ENNReal.ofReal_one]
  have hb : ‖swFunctionalComplex e w g‖ ≤
      (sharpSWConstant e).toReal * (1 + 4 * mazurDistSq volume e.p f A) := by
    have hsw := (MainUpgrades.bare_theorem_0_complex e w g hw hg.1).2
    rw [he, mul_one] at hsw
    have hk := ENNReal.toReal_mono (ENNReal.mul_ne_top (ComplexExt.sharpSWConstant_lt_top e).ne
      hw.2.ne) hsw
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left ht hC.le)
  have hlin : swFunctionalComplex e w g + swFunctionalComplex e f g =
      2 * swFunctionalComplex e A g := by
    unfold swFunctionalComplex
    rw [← integral_add (swProd_complex_integrable_of_memLp e hw hg.1)
      (swProd_complex_integrable_of_memLp e hf.1 hg.1), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [w]; ring
  have htri := norm_add_le (swFunctionalComplex e w g) (swFunctionalComplex e f g)
  rw [hlin, norm_mul, Complex.norm_ofNat] at htri
  unfold complexDeficit
  rw [← div_self hC.ne', ← sub_div, div_le_iff₀ hC]
  change (sharpSWConstant e).toReal *
    (1 - 2 * mazurDistSq volume e.q g (fun x => (G x : ℂ))) ≤ ‖swFunctionalComplex e A g‖ at hs
  dsimp only [A] at hs hb htri
  linarith only [hs,hb,htri]

private lemma upper_base (e : BareExponents n)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    complexDeficit e f g ≤ 4 * (mazurDistSq volume e.p f (fun x => (F x : ℂ)) +
      mazurDistSq volume e.q g (fun x => (G x : ℂ))) := by
  rcases min_lt_iff.mp e.min_pq_lt_two with hp|hq
  · exact upper_left e hp.le hf hg h
  have ht := upper_left (swapExponents e) hq.le hg hf ((isBareExtremal_swap e F G).mpr h)
  unfold complexDeficit at ht ⊢
  rw [transpose, sharpSWConstant_swap, add_comm] at ht
  exact ht

private lemma rotated {p : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    {f : Space n → ℂ} (hf : UnitLp volume p f) :
    UnitLp volume p (fun x => star u * f x) ∧
    ∀ F : Space n → ℝ, mazurDistSq volume p (fun x => star u * f x) (fun x => (F x : ℂ)) =
      mazurDistSq volume p f (fun x => u * (F x : ℂ)) := by
  refine ⟨⟨hf.1.const_mul _, ?_⟩, fun F => ?_⟩
  · simpa only [moment, norm_mul, norm_star, hu, one_mul] using hf.2
  apply integral_congr_ae
  filter_upwards with x
  have he (z : ℂ) : mazur p (u*z) = u * mazur p z := by
    rw [mazur, radial, mazur, radial, norm_mul, hu, one_mul, Complex.real_smul, Complex.real_smul]
    ring
  have he' (z : ℂ) : mazur p (star u*z) = star u * mazur p z := by
    rw [mazur, radial, mazur, radial, norm_mul, norm_star, hu, one_mul,
      Complex.real_smul, Complex.real_smul]
    ring
  have hinv : star u * u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  rw [he', he, show star u * mazur p (f x) - mazur p (F x : ℂ) =
    star u * (mazur p (f x) - u * mazur p (F x : ℂ)) by rw [mul_sub, ← mul_assoc, hinv, one_mul],
    norm_mul, norm_star, hu, one_mul]

private lemma upper_at (e : BareExponents n)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    complexDeficit e f g ≤ 4 * (mazurDistSq volume e.p f (fun x => u * (F x : ℂ)) +
      mazurDistSq volume e.q g (fun x => v * (G x : ℂ))) := by
  obtain ⟨hf',h1⟩ := rotated hu hf
  obtain ⟨hg',h2⟩ := rotated hv hg
  have h3 := upper_base e hf' hg' h
  have he : swFunctionalComplex e (fun x => star u * f x) (fun x => star v * g x) =
      (star u * star v) * swFunctionalComplex e f g := by
    unfold swFunctionalComplex
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; ring
  unfold complexDeficit at h3 ⊢
  rw [he, norm_mul, norm_mul, norm_star, norm_star, hu, hv, one_mul, one_mul, h1, h2] at h3
  exact h3

private lemma cast_deficit (e : BareExponents n) {f g : Space n → ℝ}
    (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g) :
    complexDeficit e (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) = bianchiEgnellDeficit e f g := by
  rw [complexDeficit, ComplexExt.norm_swFunctionalComplex_ofReal e
    (ComplexExt.swProd_real_integrable_of_memLp e hf.1 hg.1)]
  rfl

private lemma cast_mazur (p : ℝ) (f F : Space n → ℝ) (s : ℝ) :
    mazurDistSq volume p (fun x => (f x : ℂ)) (fun x => (s : ℂ) * (F x : ℂ)) =
      ∫ x, (bareMazurMap p (f x) - bareMazurMap p (s * F x))^2 := by
  have he (r : ℝ) : mazur p (r : ℂ) = (bareMazurMap p r : ℂ) := by
    simp only [mazur, radial, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs,
      bareMazurMap, Complex.ofReal_mul]
  unfold mazurDistSq
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Complex.ofReal_mul, he, he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sInf_bound {a C : ℝ} (hC : 0 < C) {S : Set ℝ} (hne : S.Nonempty)
    (h : ∀ d ∈ S, a ≤ C * d) : a ≤ C * sInf S := by
  rw [mul_comm, ← div_le_iff₀ hC]
  exact le_csInf hne (fun d hd => (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact h d hd))

private lemma sign_norm {s : ℝ} (h : s ∈ ({-1,1} : Set ℝ)) : ‖(s : ℂ)‖ = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-! Local notation only. Every expression expands to its physical formula in theorem types. -/

-- Local notation contains set comprehensions and projections. The final audit
-- inspects the elaborated types after notation expansion.
set_option quotPrecheck false

local notation "𝓓ℂ[" e "," f "," g "]" =>
  (1 - ‖∫ z : EuclideanSpace ℝ (Fin _) × EuclideanSpace ℝ (Fin _),
    f z.1 * (swKernel _ (BareExponents.α e) (BareExponents.β e) (BareExponents.γ e)
      z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ / (sharpSWConstant e).toReal)
local notation "𝓜ℂ[" p "," z "]" => (‖z‖ ^ (p / 2 - 1) • (z : ℂ))
local notation "𝓓₂ℂ[" e "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℂ),
    IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ d =
      (∫ x, ‖𝓜ℂ[BareExponents.p e, f x] - 𝓜ℂ[BareExponents.p e, u * (F x : ℂ)]‖^2) +
      (∫ x, ‖𝓜ℂ[BareExponents.q e, g x] - 𝓜ℂ[BareExponents.q e, v * (G x : ℂ)]‖^2)})
local notation "𝓓₂ℝ[" e "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℝ),
    IsBareExtremal e F G ∧ u ∈ ({-1,1} : Set ℝ) ∧ v ∈ ({-1,1} : Set ℝ) ∧ d =
      (∫ x, (bareMazurMap (BareExponents.p e) (f x) - bareMazurMap (BareExponents.p e) (u * F x))^2) +
      (∫ x, (bareMazurMap (BareExponents.q e) (g x) - bareMazurMap (BareExponents.q e) (v * G x))^2)})

/-- Global upper bound with two independent unit phases and a common extremizer. -/
theorem bare_upper_bianchi_egnell_complex (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) (hfm : AEMeasurable f volume) (hgm : AEMeasurable g volume)
    (hfn : eLpNorm f (ENNReal.ofReal e.p) volume = 1) (hgn : eLpNorm g (ENNReal.ofReal e.q) volume = 1) :
    𝓓ℂ[e,f,g] ≤ 4 * 𝓓₂ℂ[e,f,g] := by
  obtain ⟨F,G,h⟩ := exists_anchor e
  refine sInf_bound (by norm_num) ⟨_, F,G,1,1,h,norm_one,norm_one,rfl⟩ ?_
  rintro d ⟨F',G',u,v,h',hu,hv,rfl⟩
  exact upper_at e (unit_of_norm e.p_pos hfm hfn) (unit_of_norm e.q_pos hgm hgn) h' hu hv

/-- Global upper bound on arbitrary signed real inputs. -/
theorem bare_upper_bianchi_egnell_real (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : AEMeasurable f volume) (hgm : AEMeasurable g volume)
    (hfn : eLpNorm f (ENNReal.ofReal e.p) volume = 1) (hgn : eLpNorm g (ENNReal.ofReal e.q) volume = 1) :
    bianchiEgnellDeficit e f g ≤ 4 * 𝓓₂ℝ[e,f,g] := by
  obtain ⟨F,G,h⟩ := exists_anchor e
  have hf := unit_of_norm e.p_pos hfm hfn
  have hg := unit_of_norm e.q_pos hgm hgn
  refine sInf_bound (by norm_num) ⟨_, F,G,1,1,h,by simp,by simp,rfl⟩ ?_
  rintro d ⟨F',G',u,v,h',hu,hv,rfl⟩
  have ht := upper_at e (cast_unit hf) (cast_unit hg) h' (sign_norm hu) (sign_norm hv)
  rw [cast_deficit e hf hg, cast_mazur, cast_mazur] at ht
  exact ht

/-! ## Norm comparisons on a common comparison set -/

local notation "𝓟₊[" e "," s "," t "," f "," g "]" =>
  (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧ d =
    (eLpNorm (f - F) (ENNReal.ofReal (BareExponents.p e)) volume).toReal ^ (s : ℝ) +
    (eLpNorm (g - G) (ENNReal.ofReal (BareExponents.q e)) volume).toReal ^ (t : ℝ)})
local notation "𝓟ℝ[" e "," s "," t "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℝ),
    IsBareExtremal e F G ∧ u ∈ ({-1,1} : Set ℝ) ∧ v ∈ ({-1,1} : Set ℝ) ∧ d =
    (eLpNorm (f - fun x => u * F x) (ENNReal.ofReal (BareExponents.p e)) volume).toReal ^ (s : ℝ) +
    (eLpNorm (g - fun x => v * G x) (ENNReal.ofReal (BareExponents.q e)) volume).toReal ^ (t : ℝ)})
local notation "𝓟ℂ[" e "," s "," t "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℂ),
    IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ d =
    (eLpNorm (f - fun x => u * (F x : ℂ)) (ENNReal.ofReal (BareExponents.p e)) volume).toReal ^ (s : ℝ) +
    (eLpNorm (g - fun x => v * (G x : ℂ)) (ENNReal.ofReal (BareExponents.q e)) volume).toReal ^ (t : ℝ)})

private lemma lp_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p C : ℝ} (hp : 1 < p) {f F : Space n → E}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F) (hc : comparison 2 p ≤ C) :
    (eLpNorm (f-F) (ENNReal.ofReal p) volume).toReal ^ max 2 p ≤
      C * mazurDistSq volume p f F := by
  rw [norm_eq_power (zero_lt_one.trans hp) (hf.1.sub hF.1)]
  exact (Stability.mazur_two_sided hp hf.1 hF.1 hf.2 hF.2).1.trans
    (mul_le_mul_of_nonneg_right hc (integral_nonneg fun _ => sq_nonneg _))

private lemma inf_le_power {S : Set ℝ} {a : ℝ} (h : a ∈ S) (hb : ∀ d ∈ S, 0 ≤ d) :
    sInf S ≤ a := csInf_le ⟨0, fun _ hd => hb _ hd⟩ h

theorem bare_lp_le_mazur_real (e : BareExponents n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      𝓟ℝ[e,max 2 e.p,max 2 e.q,f,g] ≤ C * 𝓓₂ℝ[e,f,g] := by
  let C := max (comparison 2 e.p) (comparison 2 e.q)
  have hC : 0 < C := (comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  refine ⟨C,hC,fun f g hfm hgm hfn hgn => ?_⟩
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor e
  have hf := unit_of_norm e.p_pos hfm hfn
  have hg := unit_of_norm e.q_pos hgm hgn
  refine sInf_bound hC ⟨_, F₀,G₀,1,1,h₀,by simp,by simp,rfl⟩ ?_
  rintro d ⟨F,G,u,v,h,hu,hv,rfl⟩
  obtain ⟨hF,hG⟩ := anchor_slots e h
  have hp := lp_slot e.hp hf (unit_sign hF hu) (le_max_left _ (comparison 2 e.q))
  have hq := lp_slot e.hq hg (unit_sign hG hv) (le_max_right (comparison 2 e.p) _)
  rw [mul_add, integral_bareMazurMap_sq_eq_mazurDistSq e.p f (fun x => u * F x),
    integral_bareMazurMap_sq_eq_mazurDistSq e.q g (fun x => v * G x)]
  refine le_trans ?_ (add_le_add hp hq)
  refine inf_le_power ⟨F,G,u,v,h,hu,hv,rfl⟩ ?_
  rintro d ⟨_,_,_,_,_,_,_,rfl⟩
  exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

theorem bare_lp_le_mazur_complex (e : BareExponents n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      𝓟ℂ[e,max 2 e.p,max 2 e.q,f,g] ≤ C * 𝓓₂ℂ[e,f,g] := by
  let C := max (comparison 2 e.p) (comparison 2 e.q)
  have hC : 0 < C := (comparison_pos two_pos e.p_pos).trans_le (le_max_left _ _)
  refine ⟨C,hC,fun f g hfm hgm hfn hgn => ?_⟩
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor e
  have hf := unit_of_norm e.p_pos hfm hfn
  have hg := unit_of_norm e.q_pos hgm hgn
  refine sInf_bound hC ⟨_, F₀,G₀,1,1,h₀,norm_one,norm_one,rfl⟩ ?_
  rintro d ⟨F,G,u,v,h,hu,hv,rfl⟩
  obtain ⟨hF,hG⟩ := anchor_slots e h
  have hp := lp_slot e.hp hf (unit_cast hF hu) (le_max_left _ (comparison 2 e.q))
  have hq := lp_slot e.hq hg (unit_cast hG hv) (le_max_right (comparison 2 e.p) _)
  rw [mul_add]
  refine le_trans ?_ (add_le_add hp hq)
  refine inf_le_power ⟨F,G,u,v,h,hu,hv,rfl⟩ ?_
  rintro d ⟨_,_,_,_,_,_,_,rfl⟩
  exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-! ## A single nonnegative witness obstructs all three inequalities -/

private lemma moduli_lower {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    {f F : Space n → ℝ} {u U : Space n → E}
    (hn : ∀ᵐ x, f x = ‖u x‖) (hN : ∀ᵐ x, F x = ‖U x‖)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hU : MemLp U (ENNReal.ofReal p) volume) :
    (eLpNorm (f-F) (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm (u-U) (ENNReal.ofReal p) volume).toReal := by
  refine ENNReal.toReal_mono (hu.sub hU).2.ne (eLpNorm_mono_ae ?_)
  filter_upwards [hn,hN] with x hx hX
  rw [Pi.sub_apply, Pi.sub_apply, hx, hX, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

private lemma sign_lower {p : ℝ} {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (hn : ∀ᵐ x, 0 ≤ f x) (hN : ∀ᵐ x, 0 ≤ F x)
    {u : ℝ} (hu : u ∈ ({-1,1} : Set ℝ)) :
    (eLpNorm (f-F) (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm (f - fun x => u * F x) (ENNReal.ofReal p) volume).toReal := by
  refine moduli_lower ?_ ?_ hf.1 (unit_sign hF hu).1
  · exact hn.mono fun x hx => (Real.norm_of_nonneg hx).symm
  · filter_upwards [hN] with x hx
    rw [norm_mul, ← Complex.norm_real u, sign_norm hu, one_mul, Real.norm_of_nonneg hx]

private lemma phase_lower {p : ℝ} {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (hn : ∀ᵐ x, 0 ≤ f x) (hN : ∀ᵐ x, 0 ≤ F x)
    {u : ℂ} (hu : ‖u‖ = 1) :
    (eLpNorm (f-F) (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm ((fun x => (f x : ℂ)) - fun x => u * (F x : ℂ)) (ENNReal.ofReal p) volume).toReal := by
  refine moduli_lower ?_ ?_ (cast_unit hf).1 (unit_cast hF hu).1
  · filter_upwards [hn] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  · filter_upwards [hN] with x hx
    rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hx]

local notation "𝓤₊[" e "," f "," g "]" =>
  (AEMeasurable f volume ∧ AEMeasurable g volume ∧
    (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ g x) ∧
    eLpNorm f (ENNReal.ofReal (BareExponents.p e)) volume = 1 ∧
    eLpNorm g (ENNReal.ofReal (BareExponents.q e)) volume = 1)
local notation "𝓒[" f "]" => (fun x => (f x : ℂ))
local notation "𝓦[" e "," s "," t "," c "]" =>
  (∃ f g : EuclideanSpace ℝ (Fin _) → ℝ, 𝓤₊[e,f,g] ∧
    bianchiEgnellDeficit e f g < c * 𝓟₊[e,s,t,f,g] ∧
    bianchiEgnellDeficit e f g < c * 𝓟ℝ[e,s,t,f,g] ∧
    𝓓ℂ[e,𝓒[f],𝓒[g]] < c * 𝓟ℂ[e,s,t,𝓒[f],𝓒[g]])

private lemma transfer (e : BareExponents n) {s t c : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (hw : ∃ f g, NonnegativeUnit e f g ∧ bianchiEgnellDeficit e f g < c * powerDistanceAt e s t f g) :
    𝓦[e,s,t,c] := by
  obtain ⟨f,g,h,hlt⟩ := hw
  have hf := unit_of_norm e.p_pos h.1 h.2.2.2.2.1
  have hg := unit_of_norm e.q_pos h.2.1 h.2.2.2.2.2
  have hb : ∀ F G, IsBareExtremal e F G → powerDistanceAt e s t f g ≤
      (eLpNorm (f-F) (ENNReal.ofReal e.p) volume).toReal ^ s +
      (eLpNorm (g-G) (ENNReal.ofReal e.q) volume).toReal ^ t := by
    intro F G hFG
    refine inf_le_power ⟨F,G,hFG,rfl⟩ ?_
    rintro d ⟨_,_,_,rfl⟩
    exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor e
  refine ⟨f,g,h,hlt, hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hc.le), ?_⟩
  · refine le_csInf ⟨_,F₀,G₀,1,1,h₀,by simp,by simp,rfl⟩ ?_
    rintro d ⟨F,G,u,v,hFG,hu,hv,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots e hFG
    exact (hb F G hFG).trans (add_le_add
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (sign_lower hf hF h.2.2.1 hFG.2.2.1 hu) hs.le)
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (sign_lower hg hG h.2.2.2.1 hFG.2.2.2.1 hv) ht.le))
  · rw [← cast_deficit e hf hg] at hlt
    refine hlt.trans_le (mul_le_mul_of_nonneg_left
      (le_csInf ⟨_,F₀,G₀,1,1,h₀,norm_one,norm_one,rfl⟩ ?_) hc.le)
    rintro d ⟨F,G,u,v,hFG,hu,hv,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots e hFG
    exact (hb F G hFG).trans (add_le_add
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (phase_lower hf hF h.2.2.1 hFG.2.2.1 hu) hs.le)
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (phase_lower hg hG h.2.2.2.1 hFG.2.2.2.1 hv) ht.le))

theorem bare_power_sharpness_all_orders_p (e : BareExponents n)
    (s : ℝ) (hs : 0 < s) (hsp : s < max 2 e.p) (c : ℝ) (hc : 0 < c) :
    𝓦[e,s,max 2 e.q,c] :=
  transfer e hs (lt_max_of_lt_left two_pos) hc (witness_p e s hs hsp c hc)

theorem bare_power_sharpness_all_orders_q (e : BareExponents n)
    (s : ℝ) (hs : 0 < s) (hsq : s < max 2 e.q) (c : ℝ) (hc : 0 < c) :
    𝓦[e,max 2 e.p,s,c] :=
  transfer e (lt_max_of_lt_left two_pos) hs hc (witness_q e s hs hsq c hc)

/-- Both separate sharpness tests with the other exponent held fixed. -/
theorem bare_power_sharpness_all_orders_full (e : BareExponents n) :
    (∀ s : ℝ, 0 < s → s < max 2 e.p → ∀ c > (0:ℝ), 𝓦[e,s,max 2 e.q,c]) ∧
    (∀ s : ℝ, 0 < s → s < max 2 e.q → ∀ c > (0:ℝ), 𝓦[e,max 2 e.p,s,c]) :=
  ⟨bare_power_sharpness_all_orders_p e, bare_power_sharpness_all_orders_q e⟩

/-! ## Duality and the mixed quadratic cost

The critical relation implies min p q < 2. We first prove the positive
estimate for independent exponents, so that it has content on both sides
of two. The coefficient in the transfer is uniform over the comparison set.
-/

local notation "𝓙[" p "," f "]" =>
  (fun x => ‖f x‖ ^ ((p : ℝ)-2) • f x)
local notation "𝓡[" p "]" => ((p : ℝ) / (p-1))
local notation "𝓣[" p "]" => (if (p : ℝ) ≤ 2 then p else 𝓡[p])
local notation "𝓝ₚ[" p "," f "]" => (if (p : ℝ) ≤ 2 then f else 𝓙[p,f])
local notation "𝓛₂[" p "," f "," F "]" =>
  ((eLpNorm (f-F) (ENNReal.ofReal p) volume).toReal ^ 2)
local notation "𝓙₂[" p "," f "," F "]" => 𝓛₂[𝓡[p],𝓙[p,f],𝓙[p,F]]
local notation "𝓝₂[" p "," f "," F "]" => 𝓛₂[𝓣[p],𝓝ₚ[p,f],𝓝ₚ[p,F]]
local notation "𝓐₂[" p "," f "," F "]" =>
  (∫ x, ‖‖f x‖^((p : ℝ)/2-1) • f x - ‖F x‖^((p : ℝ)/2-1) • F x‖^2)

private lemma conjugate_gt {p : ℝ} (hp : 1 < p) : 1 < 𝓡[p] :=
  (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)

private lemma conjugate_le {p : ℝ} (hp : 2 ≤ p) : 𝓡[p] ≤ 2 :=
  (div_le_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)

private lemma dual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (f : Space n → E) :
    𝓙[p,f] = fun x => radial (p / 𝓡[p]) (f x) := by
  have hp0 := zero_lt_one.trans hp
  have hm := sub_pos.mpr hp
  rw [show p / 𝓡[p] = p-1 by field_simp]
  simp only [radial, show p-1-1 = p-2 by ring]

private lemma dual_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {f : Space n → E} (hf : UnitLp volume p f) :
    UnitLp volume 𝓡[p] 𝓙[p,f] := by
  have hp0 := zero_lt_one.trans hp
  have hr := zero_lt_one.trans (conjugate_gt hp)
  rw [dual_eq hp]
  refine ⟨radial_mem hp0 hr hf.1, ?_⟩
  unfold moment
  simp_rw [norm_radial (div_pos hp0 hr), ← Real.rpow_mul (norm_nonneg _),
    div_mul_cancel₀ _ hr.ne']
  exact hf.2

private lemma dual_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (z : E) :
    ‖‖z‖^(p-2) • z‖ = ‖z‖^(p-1) := by
  have h := norm_radial (sub_pos.mpr hp) z
  rwa [radial, show p-1-1 = p-2 by ring] at h

private lemma dual_mazur {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (z : E) : mazur 𝓡[p] (‖z‖^(p-2) • z) = mazur p z := by
  by_cases hz : z = 0
  · simp [hz, mazur, radial]
  have ha := norm_pos_iff.mpr hz
  have hm := sub_pos.mpr hp
  rw [mazur, radial, dual_norm hp, smul_smul, ← Real.rpow_mul ha.le,
    ← Real.rpow_add ha, show (p-1)*(𝓡[p]/2-1)+(p-2) = p/2-1 by field_simp; ring]
  rfl

private lemma unit_norm {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {f : Space n → E} (hf : UnitLp volume p f) :
    eLpNorm f (ENNReal.ofReal p) volume = 1 := by
  rw [hf.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  change ENNReal.ofReal (moment volume p f ^ p⁻¹) = 1
  rw [hf.2, Real.one_rpow, ENNReal.ofReal_one]

/-- Unit-norm preservation and the pointwise commutation with the Mazur map. -/
theorem bare_dual_map_unit_mazur {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ} (hp : 1 < p) (f : EuclideanSpace ℝ (Fin n) → E)
    (hm : AEMeasurable f volume) (hu : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    eLpNorm 𝓙[p,f] (ENNReal.ofReal 𝓡[p]) volume = 1 ∧
    ∀ x, ‖𝓙[p,f] x‖ ^ (𝓡[p]/2-1) • 𝓙[p,f] x = ‖f x‖ ^ (p/2-1) • f x :=
  ⟨unit_norm (zero_lt_one.trans (conjugate_gt hp)) (dual_unit hp
    (unit_of_norm (zero_lt_one.trans hp) hm hu)), fun x => dual_mazur hp (f x)⟩

private lemma mixed_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {f F : Space n → E} (hf : UnitLp volume p f) (hF : UnitLp volume p F) :
    𝓝₂[p,f,F] ≤ comparison 2 𝓣[p] * mazurDistSq volume p f F := by
  by_cases h : p ≤ 2
  · simp only [ite_eq_left h]
    have ht := lp_slot hp hf hF le_rfl
    rwa [max_eq_left h, Real.rpow_two] at ht
  · simp only [ite_eq_right h]
    have ht := lp_slot (conjugate_gt hp) (dual_unit hp hf) (dual_unit hp hF) le_rfl
    rw [max_eq_left (conjugate_le (le_of_not_ge h)), Real.rpow_two] at ht
    simpa only [mazurDistSq, dual_mazur hp] using ht

private lemma selected_pos {p : ℝ} (hp : 1 < p) : 0 < 𝓣[p] := by
  split
  · exact zero_lt_one.trans hp
  · exact zero_lt_one.trans (conjugate_gt hp)

private lemma mixed_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {f F g G : Space n → E}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (hg : UnitLp volume q g) (hG : UnitLp volume q G) :
    𝓝₂[p,f,F] + 𝓝₂[q,g,G] ≤
      max (comparison 2 𝓣[p]) (comparison 2 𝓣[q]) * (𝓐₂[p,f,F] + 𝓐₂[q,g,G]) := by
  rw [mul_add]
  exact add_le_add ((mixed_estimate hp hf hF).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => sq_nonneg _)))
    ((mixed_estimate hq hg hG).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _ => sq_nonneg _)))

/-- Quadratic dual comparison for arbitrary two unit spheres, including both endpoints at two. -/
theorem bare_dual_map_quadratic (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (f F g G : EuclideanSpace ℝ (Fin n) → E),
      AEMeasurable f volume → AEMeasurable F volume → AEMeasurable g volume → AEMeasurable G volume →
      eLpNorm f (ENNReal.ofReal p) volume = 1 → eLpNorm F (ENNReal.ofReal p) volume = 1 →
      eLpNorm g (ENNReal.ofReal q) volume = 1 → eLpNorm G (ENNReal.ofReal q) volume = 1 →
      𝓙₂[p,f,F] + 𝓙₂[q,g,G] ≤ C * (𝓐₂[p,f,F] + 𝓐₂[q,g,G]) := by
  have hp' : 1 < p := by linarith
  have hq' : 1 < q := by linarith
  refine ⟨max (comparison 2 𝓡[p]) (comparison 2 𝓡[q]),
    (comparison_pos two_pos (zero_lt_one.trans (conjugate_gt hp'))).trans_le (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ f F g G hfm hFm hgm hGm hfn hFn hgn hGn
  have h1 := lp_slot (conjugate_gt hp')
    (dual_unit hp' (unit_of_norm (zero_lt_one.trans hp') hfm hfn))
    (dual_unit hp' (unit_of_norm (zero_lt_one.trans hp') hFm hFn)) (le_max_left _ (comparison 2 𝓡[q]))
  have h2 := lp_slot (conjugate_gt hq')
    (dual_unit hq' (unit_of_norm (zero_lt_one.trans hq') hgm hgn))
    (dual_unit hq' (unit_of_norm (zero_lt_one.trans hq') hGm hGn)) (le_max_right (comparison 2 𝓡[p]) _)
  rw [max_eq_left (conjugate_le hp), Real.rpow_two] at h1
  rw [max_eq_left (conjugate_le hq), Real.rpow_two] at h2
  rw [mul_add]
  unfold mazurDistSq at h1 h2
  simp only [dual_mazur hp'] at h1
  simp only [dual_mazur hq'] at h2
  exact add_le_add h1 h2

/-- Mixed distance for arbitrary comparison sets. Any Mazur lower estimate
passes to the squared distances with the smaller exponent in each slot. -/
theorem bare_mixed_quadratic_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f g : EuclideanSpace ℝ (Fin n) → E)
      (S : Set ((EuclideanSpace ℝ (Fin n) → E) × (EuclideanSpace ℝ (Fin n) → E))),
      S.Nonempty → AEMeasurable f volume → AEMeasurable g volume →
      eLpNorm f (ENNReal.ofReal p) volume = 1 → eLpNorm g (ENNReal.ofReal q) volume = 1 →
      (∀ z ∈ S, AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
        eLpNorm z.1 (ENNReal.ofReal p) volume = 1 ∧ eLpNorm z.2 (ENNReal.ofReal q) volume = 1) →
      let d := sInf {d : ℝ | ∃ z ∈ S, d = 𝓐₂[p,f,z.1] + 𝓐₂[q,g,z.2]}
      let L := sInf {t : ℝ | ∃ z ∈ S, t = 𝓝₂[p,f,z.1] + 𝓝₂[q,g,z.2]}
      L ≤ C * d ∧ ∀ (c D : ℝ), 0 < c → c * d ≤ D → c / C * L ≤ D := by
  let C := max (comparison 2 𝓣[p]) (comparison 2 𝓣[q])
  have hC : 0 < C := (comparison_pos two_pos (selected_pos hp)).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro f g S hS hfm hgm hfn hgn hu d L
  obtain ⟨z,hz⟩ := hS
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans hq
  have hl : L ≤ C * d := by
    refine sInf_bound hC ⟨_,z,hz,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨hF,hG,hFn,hGn⟩ := hu w hw
    refine le_trans ?_ (mixed_pair hp hq (unit_of_norm hp0 hfm hfn)
      (unit_of_norm hp0 hF hFn) (unit_of_norm hq0 hgm hgn) (unit_of_norm hq0 hG hGn))
    refine inf_le_power ⟨w,hw,rfl⟩ ?_
    rintro _ ⟨_,_,rfl⟩
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨hl,fun c D hc hD => ?_⟩
  calc
    _ ≤ c / C * (C * d) := mul_le_mul_of_nonneg_left hl (div_pos hc hC).le
    _ = c * d := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
    _ ≤ D := hD

/-- The unconditional mixed estimate for physical nonnegative pairs
when the other component is left at an extremizer. -/
theorem bare_mixed_quadratic_one_slot (e : BareExponents n) :
    ∃ k : ℝ, 0 < k ∧ ∀ f g F G : EuclideanSpace ℝ (Fin n) → ℝ, 𝓤₊[e,f,g] →
      IsBareExtremal e F G → (f =ᵐ[volume] F ∨ g =ᵐ[volume] G) →
      k * sInf {d : ℝ | ∃ A B, IsBareExtremal e A B ∧ d =
        𝓝₂[e.p,f,A] + 𝓝₂[e.q,g,B]} ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨c,_,hc,_,hb⟩ := (bare_theorem_4_bianchi_egnell_stability e).2.1
  let C := max (comparison 2 𝓣[e.p]) (comparison 2 𝓣[e.q])
  have hC : 0 < C := (comparison_pos two_pos (selected_pos e.hp)).trans_le (le_max_left _ _)
  refine ⟨c/C,div_pos hc hC,?_⟩
  rintro f g F G ⟨hfm,hgm,hf0,hg0,hfn,hgn⟩ h hfg
  have hf := unit_of_norm e.p_pos hfm hfn
  have hg := unit_of_norm e.q_pos hgm hgn
  have hx := (hb f g F G hfm hgm hf0 hg0 hfn hgn h hfg).1
  refine le_trans ?_ hx
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc, mul_comm (bareMazurDistSq e f g)]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  unfold bareMazurDistSq
  refine sInf_bound hC ⟨_,F,G,h,rfl⟩ ?_
  rintro _ ⟨A,B,hAB,rfl⟩
  obtain ⟨hA,hB⟩ := anchor_slots e hAB
  rw [integral_bareMazurMap_sq_eq_mazurDistSq, integral_bareMazurMap_sq_eq_mazurDistSq]
  refine le_trans ?_ (mixed_pair e.hp e.hq hf hA hg hB)
  refine inf_le_power ⟨A,B,hAB,rfl⟩ ?_
  rintro _ ⟨_,_,_,rfl⟩
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ## The hole seen in the dual space -/

local notation "𝓙₊[" e "," f "," g "]" =>
  (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧ d =
    𝓙₂[BareExponents.p e,f,F] + 𝓙₂[BareExponents.q e,g,G]})

private lemma dual_separation {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ f F : Space n → ℝ,
      UnitLp volume q f → UnitLp volume q F →
      δ ≤ (eLpNorm (f-F) (ENNReal.ofReal q) volume).toReal →
      η ≤ 𝓙₂[q,f,F] := by
  let r := 𝓡[q]
  have hq0 := zero_lt_one.trans hq
  have hr : 0 < r := zero_lt_one.trans (conjugate_gt hq)
  have hc := comparison_pos hr hq0
  refine ⟨(δ ^ max r q / comparison r q) ^ (2/r),
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hδ _) hc) _, ?_⟩
  intro f F hf hF hd
  have hu := dual_unit hq hf
  have hv := dual_unit hq hF
  have h := Stability.power_transport hr hq0 hu.1 hv.1 hu.2 hv.2
  have hi (z : Space n → ℝ) (x : Space n) : radial (r/q) (𝓙[q,z] x) = z x := by
    rw [dual_eq hq z, show r/q = (q/r)⁻¹ by rw [inv_div]]
    exact radial_inverse (div_pos hq0 hr) _
  simp only [hi] at h
  rw [norm_eq_power hq0 (hf.1.sub hF.1)] at hd
  have he : δ ^ max r q / comparison r q ≤
      moment volume r (𝓙[q,f] - 𝓙[q,F]) := by
    rw [div_le_iff₀ hc, mul_comm]
    exact (Real.rpow_le_rpow hδ.le hd (le_max_of_le_left hr.le)).trans h
  rw [norm_eq_power hr (hu.1.sub hv.1), powerNorm, ← Real.rpow_two,
    ← Real.rpow_mul (moment_nonneg _ _ _), show 1/r * 2 = 2/r by ring]
  exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hδ.le _) hc.le) he (div_pos two_pos hr).le

private lemma dual_hole_bound {p : ℝ} (hp : 1 < p) {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    {A : Set (Space n)} (hA : MeasurableSet A) (hf0 : ∀ y ∈ A, f y = 0)
    {v : ℝ} (hv : 0 ≤ v) (hfA : ∀ᵐ y ∂volume.restrict A, v ≤ F y)
    (hfin : volume A ≠ ⊤) {a : ℝ} (ha : 0 ≤ a)
    (hle : a ≤ v ^ p * (volume A).toReal) :
    a ^ (2 / 𝓡[p]) ≤ 𝓙₂[p,f,F] := by
  have hr := zero_lt_one.trans (conjugate_gt hp)
  have hp0 := zero_lt_one.trans hp
  have hm := sub_pos.mpr hp
  let w := 𝓙[p,f] - 𝓙[p,F]
  have hw : MemLp w (ENNReal.ofReal 𝓡[p]) volume :=
    (dual_unit hp hf).1.sub (dual_unit hp hF).1
  have hi : Integrable (fun y => |w y| ^ 𝓡[p]) volume := moment_int hr hw
  have ht : a ≤ ∫ y in A, |w y| ^ 𝓡[p] := by
    refine hle.trans ?_
    calc
      _ = ∫ _y in A, v ^ p := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ y in A, |w y| ^ 𝓡[p] := by
        refine integral_mono_ae (integrableOn_const (hs := hfin)) hi.integrableOn ?_
        filter_upwards [hfA, ae_restrict_mem hA] with y hy hyA
        have hFy := hv.trans hy
        change v ^ p ≤ ‖w y‖ ^ 𝓡[p]
        unfold w
        rw [Pi.sub_apply, hf0 y hyA, smul_zero, zero_sub, norm_neg, dual_norm hp,
          Real.norm_of_nonneg hFy, ← Real.rpow_mul hFy, show (p-1)*𝓡[p] = p by field_simp]
        exact Real.rpow_le_rpow hv hy hp0.le
  have h := eLpNorm_toReal_ge_setIntegral hr w A a ha hw ht
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg ha _) h 2
  rw [← Real.rpow_two (a ^ _), ← Real.rpow_mul ha, show 1 / 𝓡[p] * 2 = 2 / 𝓡[p] by ring] at h'
  exact h'

set_option maxHeartbeats 1000000

/-! ## Vanishing holes against the full orbit -/

open private
  CanonicalExtremizer.F₀
  CanonicalExtremizer.G₀
  CanonicalExtremizer.ext₀
  CanonicalExtremizer.F₀_nn
  CanonicalExtremizer.F₀_reg
  CanonicalExtremizer.m₀
  CanonicalExtremizer.M₀
  CanonicalExtremizer.hm₀_pos
  CanonicalExtremizer.hF₀_lo
  CanonicalExtremizer.hF₀_hi
  CanonicalExtremizer.orb
  CanonicalExtremizer.hEL
  from HlsLean.Foundations.PowerSharpnessHLS

/-- The untouched component separates the distant parameters even after dualizing.
On nearby parameters the missing mass is raised to 2/p', strictly below one. -/
theorem bare_dual_hole_p (e : BareExponents n) (hp2 : e.p < 2) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ, (∃ F, IsBareExtremal e F g) ∧
      𝓤₊[e,f,g] ∧ bianchiEgnellDeficit e f g < c * 𝓙₊[e,f,g] := by
  obtain ⟨C⟩ := canonical e
  let F₀ := CanonicalExtremizer.F₀ C
  let G₀ := CanonicalExtremizer.G₀ C
  have hopt := CanonicalExtremizer.ext₀ C
  let M₀ := CanonicalExtremizer.M₀ C
  let m₀ := CanonicalExtremizer.m₀ C
  have hfnn := CanonicalExtremizer.F₀_nn C
  have hm₀ := CanonicalExtremizer.hm₀_pos C
  have hloF := CanonicalExtremizer.hF₀_lo C
  have hhiF := CanonicalExtremizer.hF₀_hi C
  obtain ⟨δ₀,hδ₀_pos,hδ₀⟩ := orbit_G_separation e C
  obtain ⟨η,hη,hfar⟩ := dual_separation (n := n) e.hq hδ₀_pos
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hp := e.hp
  have hp0 := e.p_pos
  let s := 2*(e.p-1)
  have hsp : s < e.p := by unfold s; linarith
  have hr : 2 / 𝓡[e.p] = s / e.p := by unfold s; rw [div_div_eq_mul_div]
  obtain ⟨hF₀,hG₀⟩ := anchor_slots e hopt
  have hF₀_int : Integrable (fun y : Space n => F₀ y ^ e.p) volume := by
    simpa only [Real.norm_of_nonneg (hfnn _)] using moment_int hp0 hF₀.1
  have hF₀_int_one : (∫ y : Space n, F₀ y ^ e.p) = 1 := by
    simpa only [moment, Real.norm_of_nonneg (hfnn _)] using hF₀.2
  have hsharp_pos := ComplexExt.sharpSWConstant_toReal_pos e
  set c_min : ℝ := (7 / 8 : ℝ) ^ ((n : ℝ) / e.p) * m₀
  have hc_min_pos : 0 < c_min := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hm₀
  have hnear_lo : ∀ (lam : ℝ) (x₀ y : Space n), |lam - 1| ≤ 1 / 8 → ‖x₀‖ ≤ 1 / 8 →
      1 ≤ ‖y‖ → ‖y‖ ≤ 3 → c_min ≤ lam ^ ((n : ℝ) / e.p) * F₀ (lam • (y - x₀)) := by
    intro lam x₀ y hlam hx₀ h1 h3
    have hlam_lo : (7 / 8 : ℝ) ≤ lam := by linarith [(abs_le.mp hlam).1]
    have harg := near_orbit_arg_bounds hlam hx₀ h1 h3
    exact mul_le_mul (Real.rpow_le_rpow (by norm_num) hlam_lo (by positivity))
      (hloF _ harg.1 harg.2) hm₀.le (Real.rpow_pos_of_pos (by linarith) _).le
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hM₀_pos : 0 < M₀ :=
    hm₀.trans_le ((hloF ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
      (by rw [norm_smul, he₀_norm]; norm_num)).trans
      (hhiF ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
        (by rw [norm_smul, he₀_norm]; norm_num)))
  let H : ℕ → Set (Space n) := fun k => Metric.ball ((2 : ℝ) • e₀) (1 / ((k : ℝ) + 2))
  have hH_sub : ∀ k : ℕ, ∀ y ∈ H k, (1 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 3 := fun k y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h2e : ‖(2 : ℝ) • e₀‖ = 2 := by rw [norm_smul, he₀_norm, mul_one]; norm_num
    have hr : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h1 : ‖(2 : ℝ) • e₀‖ - ‖y‖ ≤ ‖y - (2 : ℝ) • e₀‖ := by
      have := norm_sub_norm_le ((2 : ℝ) • e₀) y
      rw [norm_sub_rev] at this; exact this
    have h2 : ‖y‖ - ‖(2 : ℝ) • e₀‖ ≤ ‖y - (2 : ℝ) • e₀‖ := norm_sub_norm_le y ((2 : ℝ) • e₀)
    exact ⟨by linarith, by linarith⟩
  let μ : ℕ → ℝ := fun k => ∫ y in H k, F₀ y ^ e.p
  have hμ_pos : ∀ k : ℕ, 0 < μ k := fun k => by
    have hvol_pos : 0 < (volume (H k)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by positivity)).ne'
        measure_ball_lt_top.ne
    have hge : m₀ ^ e.p * (volume (H k)).toReal ≤ μ k := by
      calc m₀ ^ e.p * (volume (H k)).toReal
          = ∫ _y in H k, m₀ ^ e.p := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ y in H k, F₀ y ^ e.p :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hF₀_int.integrableOn measurableSet_ball (fun y hy =>
                Real.rpow_le_rpow hm₀.le
                  (hloF y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
    exact (mul_pos (Real.rpow_pos_of_pos hm₀ _) hvol_pos).trans_le hge
  have hμ_tend : Tendsto μ atTop (𝓝 0) := by
    have hvol_tend : Tendsto (fun k : ℕ => (volume (H k)).toReal) atTop (𝓝 0) := by
      have hcl_tend : Tendsto (fun k : ℕ => volume (Metric.closedBall ((2 : ℝ) • e₀) (1 / ((k : ℝ) + 2))))
          atTop (𝓝 0) := by
        have hinter : (⋂ k : ℕ, Metric.closedBall ((2 : ℝ) • e₀) (1 / ((k : ℝ) + 2))) = {(2 : ℝ) • e₀} := by
          ext y
          simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
          constructor
          · intro h
            refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
            have h1 : 1 / ((k : ℝ) + 2) < ε := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hk
              nlinarith
            exact (h k).trans (by linarith)
          · rintro rfl k; rw [dist_self]; positivity
        have hanti : Antitone (fun k : ℕ => Metric.closedBall ((2 : ℝ) • e₀) (1 / ((k : ℝ) + 2))) :=
          fun a b hab => Metric.closedBall_subset_closedBall
            (one_div_le_one_div_of_le (by positivity) (by gcongr))
        have h0 := MeasureTheory.tendsto_measure_iInter_atTop
          (fun k => measurableSet_closedBall.nullMeasurableSet) hanti
          ⟨0, (measure_closedBall_lt_top (μ := volume)).ne⟩
        rwa [hinter, measure_singleton] at h0
      have hball_t : Tendsto (fun k : ℕ => volume (H k)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcl_tend
          (fun _ => zero_le) (fun k => measure_mono Metric.ball_subset_closedBall)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hball_t
    have hle : ∀ k : ℕ, μ k ≤ M₀ ^ e.p * (volume (H k)).toReal := fun k => by
      calc μ k = ∫ y in H k, F₀ y ^ e.p := rfl
        _ ≤ ∫ _y in H k, M₀ ^ e.p :=
            setIntegral_mono_on hF₀_int.integrableOn
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
              (fun y hy => Real.rpow_le_rpow (hfnn y)
                (hhiF y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
        _ = M₀ ^ e.p * (volume (H k)).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hvol_tend.const_mul (M₀ ^ e.p)) (fun k => (hμ_pos k).le) hle
  set coeff : ℝ := c * (c_min / M₀) ^ s
  have hcoeff_pos : 0 < coeff := mul_pos hc (Real.rpow_pos_of_pos (div_pos hc_min_pos hM₀_pos) _)
  have hexp_pos : 0 < 1 - s / e.p := by
    have : s / e.p < 1 := (div_lt_one hp0).mpr hsp
    linarith
  have hbound_pos : 0 < min (1 / 2) (min (c * η) (coeff ^ (1 / (1 - s / e.p)))) :=
    lt_min (by norm_num) (lt_min (mul_pos hc hη)
      (Real.rpow_pos_of_pos hcoeff_pos _))
  obtain ⟨k, hk_lt⟩ := (hμ_tend.eventually (gt_mem_nhds hbound_pos)).exists
  have hμ_half : μ k ≤ 1 / 2 := (hk_lt.trans_le (min_le_left _ _)).le
  have hμ_far : μ k < c * η :=
    hk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_near : μ k < coeff * (μ k) ^ (s / e.p) := by
    have h1 : μ k < coeff ^ (1 / (1 - s / e.p)) :=
      hk_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := Real.rpow_lt_rpow (hμ_pos k).le h1 hexp_pos
    rw [← Real.rpow_mul hcoeff_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h2
    have h3 := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos (hμ_pos k) (s / e.p))
    rwa [← Real.rpow_add (hμ_pos k), sub_add_cancel, Real.rpow_one] at h3
  have h1m_pos : 0 < 1 - μ k := by linarith
  let f : Space n → ℝ := fun y => (1 - μ k) ^ (-(1 / e.p)) * (H k)ᶜ.indicator F₀ y
  have hf_meas : Measurable f :=
    ((CanonicalExtremizer.F₀_reg C).meas.indicator measurableSet_ball.compl).const_mul _
  have hf_nn : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (Real.rpow_pos_of_pos h1m_pos _).le (Set.indicator_nonneg (fun z _ => hfnn z) y)
  have hint_compl : (∫ y in (H k)ᶜ, F₀ y ^ e.p) = 1 - μ k := by
    have hadd := setIntegral_union₀ (s := H k) (t := (H k)ᶜ)
      disjoint_compl_right.aedisjoint measurableSet_ball.compl.nullMeasurableSet
      hF₀_int.integrableOn hF₀_int.integrableOn
    rw [union_compl_self, Measure.restrict_univ, hF₀_int_one] at hadd
    dsimp only [μ]; linarith
  have hf_int_p : (∫ y : Space n, |f y| ^ e.p) = 1 := by
    have hrew : (fun y : Space n => |f y| ^ e.p) =
        fun y => (1 - μ k)⁻¹ * (H k)ᶜ.indicator (fun z => F₀ z ^ e.p) y := by
      ext y
      rw [abs_of_nonneg (hf_nn y)]
      dsimp only [f]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos h1m_pos _).le (Set.indicator_nonneg (fun z _ => hfnn z) y),
        ← Real.rpow_mul h1m_pos.le, show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]
      by_cases hy : y ∈ (H k)ᶜ <;> simp [hy, F₀, Real.zero_rpow hp0.ne']
    rw [hrew, integral_const_mul, integral_indicator measurableSet_ball.compl, hint_compl,
      inv_mul_cancel₀ h1m_pos.ne']

  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume :=
    (hF₀.1.indicator measurableSet_ball.compl).const_mul _
  have hf_eLp : eLpNorm f (ENNReal.ofReal e.p) volume = 1 :=
    ((BareBridge.memLp_unit_iff_eLpNorm hp0).mp ⟨hf_mem, hf_int_p⟩).2
  have hunit : NonnegativeUnit e f G₀ :=
    ⟨hf_meas.aemeasurable, hopt.2.1, ae_of_all _ hf_nn, hopt.2.2.2.1,
      hf_eLp, hopt.2.2.2.2.2.1⟩
  have hdef_le : bianchiEgnellDeficit e f G₀ ≤ μ k := by
    unfold bianchiEgnellDeficit
    rw [(CanonicalExtremizer.hEL C) f]
    have hint_fF : (∫ y : Space n, f y * F₀ y ^ (e.p - 1)) = (1 - μ k) ^ (1 - 1 / e.p) := by
      have hrew : (fun y : Space n => f y * F₀ y ^ (e.p - 1)) =
          fun y => (1 - μ k) ^ (-(1 / e.p)) * (H k)ᶜ.indicator (fun z => F₀ z ^ e.p) y := by
        ext y
        dsimp only [f]
        by_cases hy : y ∈ (H k)ᶜ
        · simp only [Set.indicator_of_mem hy]
          by_cases h0 : F₀ y = 0
          · simp only [h0, mul_zero, zero_mul, Real.zero_rpow hp0.ne']
          · have hpos : 0 < F₀ y := lt_of_le_of_ne (hfnn y) (Ne.symm h0)
            rw [mul_assoc, ← Real.rpow_one_add' hpos.le (by linarith : 1 + (e.p - 1) ≠ 0),
              show 1 + (e.p - 1) = e.p by ring]
        · simp [hy]
      rw [hrew, integral_const_mul, integral_indicator measurableSet_ball.compl, hint_compl,
        ← Real.rpow_add_one h1m_pos.ne', show -(1 / e.p) + 1 = 1 - 1 / e.p by ring]
    rw [hint_fF, abs_of_pos (mul_pos hsharp_pos (Real.rpow_pos_of_pos h1m_pos _)),
      mul_div_cancel_left₀ _ hsharp_pos.ne']
    exact one_sub_rpow_le hp (hμ_pos k).le (by linarith)

  have hf := unit_of_norm hp0 hunit.1 hf_eLp
  have hdist : min ((c_min / M₀)^s * (μ k)^(s/e.p)) η ≤ 𝓙₊[e,f,G₀] := by
    refine le_csInf ⟨_,F₀,G₀,hopt,rfl⟩ ?_
    rintro d ⟨F,G,hFG,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots e hFG
    obtain ⟨lam,x₀,hlam,_,hF_ae,hG_ae⟩ := (CanonicalExtremizer.orb C) F G hFG
    by_cases hsep : 1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖
    · have hG_eq : eLpNorm (G₀ - G) (ENNReal.ofReal e.q) volume =
          eLpNorm (G₀ - fun y => lam ^ ((n : ℝ) / e.q) * G₀ (lam • (y - x₀)))
            (ENNReal.ofReal e.q) volume :=
        eLpNorm_congr_ae (hG_ae.mono fun y hy => by dsimp only [Pi.sub_apply]; rw [hy])
      have hge := hδ₀ lam x₀ hlam hsep
      rw [← hG_eq] at hge
      exact (min_le_right _ _).trans
        (le_add_of_nonneg_of_le (sq_nonneg _) (hfar G₀ G hG₀ hG hge))
    · push Not at hsep
      have hlow : ∀ᵐ y ∂volume.restrict (H k), c_min ≤ F y := by
        filter_upwards [ae_restrict_of_ae hF_ae, ae_restrict_mem (s := H k) measurableSet_ball]
          with y hy hyH
        rw [hy]
        exact hnear_lo lam x₀ y hsep.1 hsep.2 (hH_sub k y hyH).1 (hH_sub k y hyH).2
      have hμ_le : μ k ≤ M₀ ^ e.p * (volume (H k)).toReal := by
        calc μ k = ∫ y in H k, F₀ y ^ e.p := rfl
          _ ≤ ∫ _y in H k, M₀ ^ e.p :=
              setIntegral_mono_on hF₀_int.integrableOn
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                (fun y hy => Real.rpow_le_rpow (hfnn y)
                  (hhiF y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
          _ = M₀ ^ e.p * (volume (H k)).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      have h1 : (c_min / M₀) ^ e.p * μ k ≤ c_min ^ e.p * (volume (H k)).toReal := by
        rw [Real.div_rpow hc_min_pos.le hM₀_pos.le]
        calc c_min ^ e.p / M₀ ^ e.p * μ k
            ≤ c_min ^ e.p / M₀ ^ e.p * (M₀ ^ e.p * (volume (H k)).toReal) :=
              mul_le_mul_of_nonneg_left hμ_le (by positivity)
          _ = c_min ^ e.p * (volume (H k)).toReal := by
              field_simp [(Real.rpow_pos_of_pos hM₀_pos _).ne']

      have hval := mul_nonneg (Real.rpow_nonneg (div_pos hc_min_pos hM₀_pos).le e.p) (hμ_pos k).le
      have hle := dual_hole_bound hp hf hF (A := H k) measurableSet_ball
        (fun y hy => by simp [f,hy]) hc_min_pos.le hlow measure_ball_lt_top.ne hval h1
      rw [hr, Real.mul_rpow (Real.rpow_nonneg (div_pos hc_min_pos hM₀_pos).le _)
        (hμ_pos k).le, ← Real.rpow_mul (div_pos hc_min_pos hM₀_pos).le,
        show e.p * (s / e.p) = s by field_simp] at hle
      exact (min_le_left _ _).trans (le_add_of_le_of_nonneg hle (sq_nonneg _))
  refine ⟨f,G₀,⟨F₀,hopt⟩,hunit,hdef_le.trans_lt ?_⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hdist hc.le)
  rw [mul_min_of_nonneg _ _ hc.le]
  exact lt_min (by simpa only [coeff,mul_assoc] using hμ_near) hμ_far

/-- The transposed construction keeps the first component optimal. -/
theorem bare_dual_hole_q (e : BareExponents n) (hq2 : e.q < 2) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ, (∃ G, IsBareExtremal e f G) ∧
      𝓤₊[e,f,g] ∧ bianchiEgnellDeficit e f g < c * 𝓙₊[e,f,g] := by
  obtain ⟨g,f,⟨G,hG⟩,hu,hd⟩ := bare_dual_hole_p (swapExponents e) hq2 c hc
  have hu' := (nonnegativeUnit_swap e f g).mp hu
  have hf := unit_of_norm e.p_pos hu'.1 hu'.2.2.2.2.1
  have hg := unit_of_norm e.q_pos hu'.2.1 hu'.2.2.2.2.2
  have he : 𝓙₊[swapExponents e,g,f] = 𝓙₊[e,f,g] := by
    congr 1
    ext d
    constructor
    · rintro ⟨G,F,h,rfl⟩
      refine ⟨F,G,(isBareExtremal_swap e F G).mp h,?_⟩
      rw [add_comm]; rfl
    · rintro ⟨F,G,h,rfl⟩
      refine ⟨G,F,(isBareExtremal_swap e F G).mpr h,?_⟩
      rw [add_comm]; rfl
  rw [bianchiEgnellDeficit_swap e hf.1 hg.1, he] at hd
  exact ⟨f,g,⟨G,(isBareExtremal_swap e f G).mp hG⟩,hu',hd⟩

/-- No positive dual-distance coefficient works even on the nonnegative cone.
The proof uses the first eligible slot, including when both exponents are below two. -/
theorem bare_pure_dual_failure_nonnegative (e : BareExponents n) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ, 𝓤₊[e,f,g] ∧
      bianchiEgnellDeficit e f g < c * 𝓙₊[e,f,g] := by
  rcases min_lt_iff.mp e.min_pq_lt_two with hp|hq
  · obtain ⟨f,g,_,hu,hd⟩ := bare_dual_hole_p e hp c hc
    exact ⟨f,g,hu,hd⟩
  · obtain ⟨f,g,_,hu,hd⟩ := bare_dual_hole_q e hq c hc
    exact ⟨f,g,hu,hd⟩

/-! ## Consequences for the physical deficit -/

private lemma mixed_eq_dual {p : ℝ} (hp : 2 ≤ p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f F : Space n → E) :
    𝓝₂[p,f,F] = 𝓙₂[p,f,F] := by
  rcases hp.eq_or_lt with h|h
  · subst p
    norm_num
  · simp only [ite_eq_right h.not_ge]

/-- The pure quadratic conclusion at independent exponents p,q ≥ 2.
The hypothesis on D is exactly the lower Mazur estimate in the paper.
In particular the comparison set may include independent phases. -/
theorem bare_dual_quadratic_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) (c : ℝ) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (f g : EuclideanSpace ℝ (Fin n) → E)
        (S : Set ((EuclideanSpace ℝ (Fin n) → E) × (EuclideanSpace ℝ (Fin n) → E))) (D : ℝ),
        S.Nonempty → AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal p) volume = 1 → eLpNorm g (ENNReal.ofReal q) volume = 1 →
        (∀ z ∈ S, AEMeasurable z.1 volume ∧ AEMeasurable z.2 volume ∧
          eLpNorm z.1 (ENNReal.ofReal p) volume = 1 ∧ eLpNorm z.2 (ENNReal.ofReal q) volume = 1) →
        c * sInf {d : ℝ | ∃ z ∈ S, d = 𝓐₂[p,f,z.1] + 𝓐₂[q,g,z.2]} ≤ D →
        k * sInf {t : ℝ | ∃ z ∈ S, t = 𝓙₂[p,f,z.1] + 𝓙₂[q,g,z.2]} ≤ D := by
  obtain ⟨C,hC,h⟩ := bare_mixed_quadratic_transfer (n := n) (E := E) p q
    (by linarith) (by linarith)
  refine ⟨c/C,div_pos hc hC,?_⟩
  intro f g S D hs hfm hgm hfn hgn hu hd
  have ht := (h f g S hs hfm hgm hfn hgn hu).2 c D hc hd
  simpa only [mixed_eq_dual hp, mixed_eq_dual hq] using ht

private lemma dual_slot_deficit {p : ℝ} (hp : 2 ≤ p)
    {f F : Space n → ℝ} (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    {D : ℝ} (hD : Stability.kappa p * mazurDistSq volume p f F ≤ D) :
    Stability.kappa p / comparison 2 𝓣[p] * 𝓙₂[p,f,F] ≤ D := by
  have h : 1 < p := by linarith
  have hc := comparison_pos two_pos (selected_pos h)
  have hk : 0 < Stability.kappa p :=
    div_pos (lt_min one_pos (sub_pos.mpr h)) (zero_lt_one.trans h)
  have ht := mixed_estimate h hf hF
  rw [mixed_eq_dual hp] at ht
  refine (mul_le_mul_of_nonneg_left ht (div_pos hk hc).le).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  exact hD

/-- Unconditional quadratic dual lower bounds for either admissible
superquadratic slot, at the actual optimum in the other component. -/
theorem bare_dual_map_quadratic_hls (e : BareExponents n) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
      ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ, IsBareExtremal e F G →
      (2 ≤ e.p → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → (∀ᵐ x, 0 ≤ f x) → eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        k₁ * 𝓙₂[e.p,f,F] ≤ bianchiEgnellDeficit e f G) ∧
      (2 ≤ e.q → ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable g volume → (∀ᵐ x, 0 ≤ g x) → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        k₂ * 𝓙₂[e.q,g,G] ≤ bianchiEgnellDeficit e F g) := by
  have hpos {p : ℝ} (hp : 1 < p) : 0 < Stability.kappa p / comparison 2 𝓣[p] :=
    div_pos (div_pos (lt_min one_pos (sub_pos.mpr hp)) (zero_lt_one.trans hp))
      (comparison_pos two_pos (selected_pos hp))
  refine ⟨_,_,hpos e.hp,hpos e.hq,?_⟩
  intro F G h
  have he := (BareBridge.isBareExtremal_iff_global_extremal e F G).mp h
  obtain ⟨hF,hG⟩ := anchor_slots e h
  constructor
  · intro hp f hm hn hu
    have hf := unit_of_norm e.p_pos hm hu
    rw [bianchiEgnellDeficit_eq_smooth]
    exact dual_slot_deficit hp hf hF (SmoothDependence.first_slot he hf hn).1
  · intro hq g hm hn hu
    have hg := unit_of_norm e.q_pos hm hu
    rw [bianchiEgnellDeficit_eq_smooth]
    exact dual_slot_deficit hq hg hG (SmoothDependence.second_slot he hg hn).1

private lemma pure_inf_at (e : BareExponents n) (f g : Space n → ℝ)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    𝓙₊[e,f,g] ≤ 𝓙₂[e.p,f,F] + 𝓙₂[e.q,g,G] := by
  refine inf_le_power ⟨F,G,h,rfl⟩ ?_
  rintro _ ⟨_,_,_,rfl⟩
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Necessary and sufficient conditions for a quadratic bound with the full
joint dual infimum when just one component varies. Both directions concern
the same orbit. Each coefficient is uniform in the choice of anchor. -/
theorem bare_dual_map_slot_criterion (e : BareExponents n) :
    ((∃ k : ℝ, 0 < k ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ, 𝓤₊[e,f,g] →
      (∃ F, IsBareExtremal e F g) → k * 𝓙₊[e,f,g] ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.p) ∧
    ((∃ k : ℝ, 0 < k ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ, 𝓤₊[e,f,g] →
      (∃ G, IsBareExtremal e f G) → k * 𝓙₊[e,f,g] ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.q) := by
  obtain ⟨k₁,k₂,h₁,h₂,h⟩ := bare_dual_map_quadratic_hls e
  have hz (p : ℝ) (u : Space n → ℝ) : 𝓙₂[p,u,u] = 0 := by simp
  constructor
  · constructor
    · rintro ⟨k,hk,hu⟩
      by_contra! hp
      obtain ⟨f,g,hg,hn,hd⟩ := bare_dual_hole_p e hp k hk
      exact hd.not_ge (hu f g hn hg)
    · intro hp
      refine ⟨k₁,h₁,?_⟩
      rintro f g hu ⟨F,hF⟩
      have ht := pure_inf_at e f g hF
      rw [hz,add_zero] at ht
      exact (mul_le_mul_of_nonneg_left ht h₁.le).trans
        ((h F g hF).1 hp f hu.1 hu.2.2.1 hu.2.2.2.2.1)
  · constructor
    · rintro ⟨k,hk,hu⟩
      by_contra! hq
      obtain ⟨f,g,hf,hn,hd⟩ := bare_dual_hole_q e hq k hk
      exact hd.not_ge (hu f g hn hf)
    · intro hq
      refine ⟨k₂,h₂,?_⟩
      rintro f g hu ⟨G,hG⟩
      have ht := pure_inf_at e f g hG
      rw [hz,zero_add] at ht
      exact (mul_le_mul_of_nonneg_left ht h₂.le).trans
        ((h f G hG).2 hq g hu.2.1 hu.2.2.2.1 hu.2.2.2.2.2)

/-! ## Obstruction on the sign and phase orbits -/

private lemma dual_modulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {f F : Space n → ℝ} {u U : Space n → E}
    (hn : ∀ᵐ x, f x = ‖u x‖) (hN : ∀ᵐ x, F x = ‖U x‖)
    (hu : UnitLp volume p u) (hU : UnitLp volume p U) :
    𝓙₂[p,f,F] ≤ 𝓙₂[p,u,U] := by
  have he (z : E) : ‖‖z‖‖^(p-2) • ‖z‖ = ‖‖z‖^(p-2) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  refine moduli_lower ?_ ?_ (dual_unit hp hu).1 (dual_unit hp hU).1
  · filter_upwards [hn] with x hx
    rw [hx]
    exact he _
  · filter_upwards [hN] with x hx
    rw [hx]
    exact he _

private lemma dual_sign_lower {p : ℝ} (hp : 1 < p) {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (hn : ∀ᵐ x, 0 ≤ f x) (hN : ∀ᵐ x, 0 ≤ F x)
    {u : ℝ} (hu : u ∈ ({-1,1} : Set ℝ)) :
    𝓙₂[p,f,F] ≤ 𝓙₂[p,f,(fun x => u * F x)] := by
  refine dual_modulus hp ?_ ?_ hf (unit_sign hF hu)
  · exact hn.mono fun _ hx => (Real.norm_of_nonneg hx).symm
  · filter_upwards [hN] with x hx
    rw [norm_mul, ← Complex.norm_real u, sign_norm hu, one_mul, Real.norm_of_nonneg hx]

private lemma dual_phase_lower {p : ℝ} (hp : 1 < p) {f F : Space n → ℝ}
    (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    (hn : ∀ᵐ x, 0 ≤ f x) (hN : ∀ᵐ x, 0 ≤ F x)
    {u : ℂ} (hu : ‖u‖ = 1) :
    𝓙₂[p,f,F] ≤ 𝓙₂[p,𝓒[f],(fun x => u * (F x : ℂ))] := by
  refine dual_modulus hp ?_ ?_ (cast_unit hf) (unit_cast hF hu)
  · filter_upwards [hn] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  · filter_upwards [hN] with x hx
    rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hx]

local notation "𝓙ℝ[" e "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℝ),
    IsBareExtremal e F G ∧ u ∈ ({-1,1} : Set ℝ) ∧ v ∈ ({-1,1} : Set ℝ) ∧ d =
      𝓙₂[BareExponents.p e,f,(fun x => u * F x)] +
      𝓙₂[BareExponents.q e,g,(fun x => v * G x)]})
local notation "𝓙ℂ[" e "," f "," g "]" =>
  (sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin _) → ℝ) (u v : ℂ),
    IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ d =
      𝓙₂[BareExponents.p e,f,(fun x => u * (F x : ℂ))] +
      𝓙₂[BareExponents.q e,g,(fun x => v * (G x : ℂ))]})

/-- For every admissible parameter and every proposed positive coefficient,
a single nonnegative pair strictly violates all three pure dual estimates.
The complex pair is its isometric inclusion in the complex unit spheres. -/
theorem bare_pure_dual_failure (e : BareExponents n) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ, 𝓤₊[e,f,g] ∧
      bianchiEgnellDeficit e f g < c * 𝓙₊[e,f,g] ∧
      bianchiEgnellDeficit e f g < c * 𝓙ℝ[e,f,g] ∧
      𝓓ℂ[e,𝓒[f],𝓒[g]] < c * 𝓙ℂ[e,𝓒[f],𝓒[g]] := by
  obtain ⟨f,g,h,hlt⟩ := bare_pure_dual_failure_nonnegative e c hc
  have hf := unit_of_norm e.p_pos h.1 h.2.2.2.2.1
  have hg := unit_of_norm e.q_pos h.2.1 h.2.2.2.2.2
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor e
  refine ⟨f,g,h,hlt,hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hc.le),?_⟩
  · refine le_csInf ⟨_,F₀,G₀,1,1,h₀,by simp,by simp,rfl⟩ ?_
    rintro _ ⟨F,G,u,v,hFG,hu,hv,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots e hFG
    exact (pure_inf_at e f g hFG).trans (add_le_add
      (dual_sign_lower e.hp hf hF h.2.2.1 hFG.2.2.1 hu)
      (dual_sign_lower e.hq hg hG h.2.2.2.1 hFG.2.2.2.1 hv))
  · rw [← cast_deficit e hf hg] at hlt
    refine hlt.trans_le (mul_le_mul_of_nonneg_left
      (le_csInf ⟨_,F₀,G₀,1,1,h₀,norm_one,norm_one,rfl⟩ ?_) hc.le)
    rintro _ ⟨F,G,u,v,hFG,hu,hv,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots e hFG
    exact (pure_inf_at e f g hFG).trans (add_le_add
      (dual_phase_lower e.hp hf hF h.2.2.1 hFG.2.2.1 hu)
      (dual_phase_lower e.hq hg hG h.2.2.2.1 hFG.2.2.2.1 hv))

/-- The two conditions in the duality remark cannot both be realized by an
HLS parameter. This is why the positive result above separates the slots. -/
theorem bare_critical_dual_range (e : BareExponents n) :
    min e.p e.q < 2 ∧ ¬ (2 ≤ e.p ∧ 2 ≤ e.q) :=
  ⟨e.min_pq_lt_two,fun h => e.min_pq_lt_two.not_ge (le_min h.1 h.2)⟩

end HlsLean.PowerUpperAll

/-! Audit every declaration in this module and inspect the expanded public types. -/

open Lean Elab Command in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut checked : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if let .axiomInfo _ := info then throwError "Unexpected postulate {name}"
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    if name.getPrefix == `HlsLean.PowerUpperAll && name.toString.startsWith "HlsLean.PowerUpperAll.bare_" then
      let .thmInfo decl := info | throwError "Unexpected public declaration {name}"
      unless allowed.all deps.contains do throwError "Unexpected dependencies for {name} {deps}"
      for c in decl.type.getUsedConstants do
        let some i := env.getModuleIdxFor? c | throwError "Local or unknown type constant {c} in {name}"
        let m := env.header.moduleNames[i.toNat]!
        unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
            (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
          throwError "Unexpected type dependency {m} / {c} in {name}"
      checked := checked + 1
      logInfo m!"{name} checked with {deps}"
  unless checked ≥ 21 do throwError "Missing public theorems"
  logInfo m!"PowerUpperAll checked {count} declarations and {checked} bare theorem types."
