import HlsLean.BareDefinitions
import HlsLean.Foundations.BareBridge
import HlsLean.Foundations.ComplexExtension
import HlsLean.Foundations.UnweightedCentering

/-!
# Pure-Bare Top-Level Upgrade Theorems (`HlsLean.MainUpgrades`)

This module packages the complex/signed-real extensions (`ComplexExtension.lean`) and the
full non-radial kernel dimension & high-order `2 ≤ α < n` nondegeneracy transfers
(`UnweightedCentering.lean`) into **100% pure-bare Mathlib + `HlsLean.Bare`** theorem statements
ready for direct re-export by `HlsLean.Main`.

Every exported `bare_theorem_*` declaration uses **strictly** constants from `Init.*`, `Mathlib.*`,
and `HlsLean.BareDefinitions` (`HlsLean.Bare.*`) in its type signature — zero internal wrapper
structures (`Global.Exponents`, `UnweightedCentering.CenteredSolution`, `OddReflection.System`,
`ComplexExt.*`, etc.) appear in any public theorem type.

## Exported Theorems
1. `bare_theorem_0_complex`: Complex sharp Stein–Weiss / HLS product integrability and
   sharp `eLpNorm` inequality for all `n ≥ 1`, all `0 < α < n`, all weighted & unweighted
   `BareExponents n`.
2. `bare_theorem_1_complex_uniqueness`: Complex extremizer uniqueness up to dilation,
   (unweighted) translation, and two independent constant unit phases `u, v ∈ 𝕊¹` for all
   `e.α ≤ 2` (weighted and unweighted, including the sublinear regime `min P Q < 1`).
3. `bare_theorem_1_signed_real_uniqueness`: Sign-changing real extremizer uniqueness up to
   dilation, (unweighted) translation, and two independent constant signs `s₁, s₂ ∈ {-1, 1}`
   for all `e.α ≤ 2`.
4. `bare_theorem_2_weighted_full_kernel_dim_one`: Full non-radial coupled linearized kernel
   dimension `Module.finrank ℝ K = 1` for **ALL** weighted `BareExponents n` (`0 < β + γ`,
   **ALL `0 < α < n`** including both `α ≤ 2` and `2 ≤ α < n`, and the sublinear regime),
   both for a centered extremizer witness AND for every positive finite-energy solution
   satisfying `RadialMorseTest`.
5. `bare_theorem_2_unweighted_full_kernel_dim_n_plus_one`: Full non-radial coupled linearized
   kernel dimension `Module.finrank ℝ K = n + 1` for **ALL** unweighted `BareExponents n`
   (`β = γ = 0`, **ALL `0 < α < n`** including both `α ≤ 2` and `2 ≤ α < n`, and the
   sublinear regime), both for a centered extremizer witness AND for every positive
   finite-energy solution satisfying `RadialMorseTest`.
6. `bare_theorem_2_high_order_nondegeneracy`: High-order (`2 ≤ α < n`) nondegeneracy combining
   the strict third-eigenvalue radial gap `b < 1` on `{1, ψ}ᗮ` (with explicit bounded
   measurable dilation mode `ψ`) and full non-radial coupled linearized kernel dimension
   `if 0 < β + γ then 1 else n + 1`, both unconditionally on a centered extremizer AND for
   every positive finite-energy solution satisfying `RadialMorseTest`.
-/

noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct
open HlsLean.Bare HlsLean.Global HlsLean.BareBridge HlsLean.ComplexExt
open HlsLean.UnweightedCentering
open Papers.arxiv_2607_05922

namespace HlsLean.MainUpgrades

/-! ## Section 1: Complex & Signed Real Theorem 0 and Theorem 1 -/

section ComplexAndSignedReal

/-- Helper: `SameNormalizedOrbit` is symmetric (via `BareBridge.orbit_symm`). -/
private lemma sameNormalizedOrbit_symm {n : ℕ} (e : BareExponents n)
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : SameNormalizedOrbit e f₁ g₁ f₂ g₂) :
    SameNormalizedOrbit e f₂ g₂ f₁ g₁ := by
  have h' : e.toGlobal.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.q) (f₁, g₁) (f₂, g₂) := by
    obtain ⟨lam, x₀, hlam, hx₀, hf, hg⟩ := h
    exact ⟨lam, hlam, x₀, hx₀, hf, hg⟩
  obtain ⟨lam, hlam, x₀, hx₀, hf, hg⟩ := BareBridge.orbit_symm e.toGlobal h'
  exact ⟨lam, x₀, hlam, hx₀, hf, hg⟩

/-- Helper: `SameNormalizedOrbit` is transitive (via `BareBridge.orbit_trans`). -/
private lemma sameNormalizedOrbit_trans {n : ℕ} (e : BareExponents n)
    {f₁ g₁ f₂ g₂ f₃ g₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁₂ : SameNormalizedOrbit e f₁ g₁ f₂ g₂)
    (h₂₃ : SameNormalizedOrbit e f₂ g₂ f₃ g₃) :
    SameNormalizedOrbit e f₁ g₁ f₃ g₃ := by
  have h₁ : e.toGlobal.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.q) (f₁, g₁) (f₂, g₂) := by
    obtain ⟨lam, x₀, hlam, hx₀, hf, hg⟩ := h₁₂
    exact ⟨lam, hlam, x₀, hx₀, hf, hg⟩
  have h₂ : e.toGlobal.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.q) (f₂, g₂) (f₃, g₃) := by
    obtain ⟨lam, x₀, hlam, hx₀, hf, hg⟩ := h₂₃
    exact ⟨lam, hlam, x₀, hx₀, hf, hg⟩
  obtain ⟨lam, hlam, x₀, hx₀, hf, hg⟩ := BareBridge.orbit_trans e.toGlobal h₁ h₂
  exact ⟨lam, x₀, hlam, hx₀, hf, hg⟩

/-- Pairwise uniqueness of nonnegative bare extremizers for ALL low-order `BareExponents n`
(`e.α ≤ 2`, both weighted and unweighted, including the sublinear regime `min P Q < 1`). -/
private lemma nonneg_extremizer_uniqueness_all {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e)
    (F₁ G₁ F₂ G₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (h₁ : IsBareExtremal e F₁ G₁) (h₂ : IsBareExtremal e F₂ G₂) :
    SameNormalizedOrbit e F₁ G₁ F₂ G₂ := by
  by_cases hw : 0 < e.β + e.γ
  · obtain ⟨_, _, F₀, G₀, _, _, _, _, _, horb⟩ := bare_theorem_1_weighted e ho hw
    exact sameNormalizedOrbit_trans e (sameNormalizedOrbit_symm e (horb F₁ G₁ h₁)) (horb F₂ G₂ h₂)
  · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
    have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
    obtain ⟨_, _, F₀, G₀, _, _, _, _, _, horb⟩ := bare_theorem_1_unweighted e ho ⟨hβ, hγ⟩
    exact sameNormalizedOrbit_trans e (sameNormalizedOrbit_symm e (horb F₁ G₁ h₁)) (horb F₂ G₂ h₂)

/-- Positive a.e. witness for any nonnegative bare extremizer. -/
private lemma bareExtremal_pos_ae {n : ℕ} (e : BareExponents n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsBareExtremal e F G) :
    (∀ᵐ x, 0 < F x) ∧ (∀ᵐ y, 0 < G y) := by
  obtain ⟨hpos, _, _⟩ := bareExtremal_euler_equations e h
  exact ⟨hpos.mono fun _ hx => hx.1, hpos.mono fun _ hy => hy.2⟩

/-- **Bare Theorem 0 (Complex Sharp Stein–Weiss / HLS Bound, ALL `n ≥ 1`, ALL `0 < α < n`):**
For every admissible `e : BareExponents n` (weighted or unweighted) and all complex
`f ∈ L^p(ℝⁿ; ℂ)`, `g ∈ L^q(ℝⁿ; ℂ)`, the Stein–Weiss integrand is integrable on `ℝⁿ × ℝⁿ`
and satisfies the sharp bound
`‖∬ f(x) K(x, y) g(y) dx dy‖ₑ ≤ C_*(e) · ‖f‖_{L^p} · ‖g‖_{L^q}`. -/
theorem bare_theorem_0_complex {n : ℕ} (e : BareExponents n) :
    ∀ f g : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp f (ENNReal.ofReal e.p) volume →
      MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2) (volume.prod volume) ∧
      ‖∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ₑ ≤
        sharpSWConstant e *
          eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume := by
  intro f g hf hg
  have hint := swProd_complex_integrable_of_memLp e hf hg
  have htri : ‖swFunctionalComplex e f g‖ ≤
      swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖) :=
    norm_swFunctionalComplex_le_of_memLp e hf hg
  have hreal := (bare_stein_weiss_bound_and_lieb_existence e).2.1
    (fun x => ‖f x‖) (fun y => ‖g y‖) hf.norm hg.norm
  have hen : ‖swFunctionalComplex e f g‖ₑ ≤
      ‖swFunctional n e.α e.β e.γ (fun x => ‖f x‖) (fun y => ‖g y‖)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (htri.trans (le_abs_self _))
  refine ⟨hint, hen.trans ?_⟩
  simpa only [eLpNorm_norm] using hreal.2

/-- **Bare Theorem 1 (Complex Uniqueness of Extremizers, ALL `e.α ≤ 2`, Weighted & Unweighted,
including Sublinear `min P Q < 1`):**
There exists a strictly positive a.e., radially decreasing nonnegative bare extremizer `(F₀, G₀)`
such that every complex unit-norm extremizer `(f, g : ℝⁿ → ℂ)` agrees a.e. with
`(u · λ^{n/p} · F₀(λ(· - x₀)), v · λ^{n/q} · G₀(λ(· - x₀)))` for constant unit phases
`u, v ∈ ℂ` (`‖u‖ = ‖v‖ = 1`), `λ > 0`, and `x₀ ∈ ℝⁿ` (with `x₀ = 0` whenever `β + γ > 0`). -/
theorem bare_theorem_1_complex_uniqueness {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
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
  have hc : IsComplexBareExtremal e f g := ⟨hfm, hgm, hfn, hgn, hatt⟩
  obtain ⟨hmod, u, v, hu, hv, hf_ph, hg_ph⟩ := complex_extremal_phase_rigidity e hc
  obtain ⟨lam, x₀, hlam, hx₀, hF_orb, hG_orb⟩ :=
    nonneg_extremizer_uniqueness_all e ho F₀ G₀ (fun x => ‖f x‖) (fun y => ‖g y‖) hFG₀ hmod
  refine ⟨u, v, lam, x₀, hu, hv, hlam, hx₀, ?_, ?_⟩
  · filter_upwards [hf_ph, hF_orb] with x hx1 hx2
    rw [hx1, hx2, Complex.ofReal_mul, mul_assoc]
  · filter_upwards [hg_ph, hG_orb] with y hy1 hy2
    rw [hy1, hy2, Complex.ofReal_mul, mul_assoc]

/-- **Bare Theorem 1 (Sign-Changing Real Uniqueness of Extremizers, ALL `e.α ≤ 2`, Weighted &
Unweighted, including Sublinear `min P Q < 1`):**
There exists a strictly positive a.e., radially decreasing nonnegative bare extremizer `(F₀, G₀)`
such that every (possibly sign-changing) real unit-norm extremizer `(f, g : ℝⁿ → ℝ)` agrees a.e.
with `(s₁ · λ^{n/p} · F₀(λ(· - x₀)), s₂ · λ^{n/q} · G₀(λ(· - x₀)))` for constant signs
`s₁, s₂ ∈ {-1, 1}`, `λ > 0`, and `x₀ ∈ ℝⁿ` (with `x₀ = 0` whenever `β + γ > 0`). -/
theorem bare_theorem_1_signed_real_uniqueness {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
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
  have hs : IsSignedRealBareExtremal e f g := ⟨hfm, hgm, hfn, hgn, hatt⟩
  obtain ⟨hmod, s₁, s₂, hs₁, hs₂, hf_sg, hg_sg⟩ := real_extremal_sign_rigidity e hs
  obtain ⟨lam, x₀, hlam, hx₀, hF_orb, hG_orb⟩ :=
    nonneg_extremizer_uniqueness_all e ho F₀ G₀ (fun x => |f x|) (fun y => |g y|) hFG₀ hmod
  refine ⟨s₁, s₂, lam, x₀, hs₁, hs₂, hlam, hx₀, ?_, ?_⟩
  · filter_upwards [hf_sg, hF_orb] with x hx1 hx2
    rw [hx1, hx2, mul_assoc]
  · filter_upwards [hg_sg, hG_orb] with y hy1 hy2
    rw [hy1, hy2, mul_assoc]

end ComplexAndSignedReal

/-! ## Section 2: Bare Coupled Linearized Kernel & Measure-Preserving Transport -/

section BareCoupledKernel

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

/-- `S.probU` is absolutely continuous with respect to Lebesgue measure. -/
private lemma probU_ac_volume {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    S.probU ≪ (volume : Measure (Space n)) := by
  rw [S.probU_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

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

/-- `S.probV` is absolutely continuous with respect to Lebesgue measure. -/
private lemma probV_ac_volume {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    S.probV ≪ (volume : Measure (Space n)) := by
  rw [S.probV_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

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

/-- Pointwise a.e. bare formula for `(S.fullOp†) h`:
`((S.fullOp†) h) y = (∫ x, swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * h x)) / S.V y`. -/
private lemma fullOp_adj_bare_ae {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (h : Lp ℝ 2 S.probU) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ((S.fullOp†) h) y =
        (∫ x : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * h x)) / S.V y := by
  have := S.neZero
  have hrep := (volume_ac_probV S).ae_le (S.fullOp_adj_represents h)
  filter_upwards [hrep, (volume : Measure (Space n)).ae_ne 0] with y hy hy0
  rw [hy.2]
  have hswap_int : (∫ x, Function.swap S.fullKernel y x * h x ∂S.probU) =
      ∫ x, S.swap.fullKernel y x * h x ∂S.swap.probV := by
    rw [S.swap_probV]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [Function.swap]; rw [S.fullKernel_swap]
  rw [hswap_int, S.swap.fullKernel_integral_row hy0 (h : Space n → ℝ)]
  have hVpos : 0 < S.V y := S.regV.pos y hy0
  have hrowV : S.V y = ‖y‖ ^ (-e.toGlobal.γ) * MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y :=
    S.rowV y hy0
  have hny : 0 < ‖y‖ ^ (-e.toGlobal.γ) := rpow_pos_of_pos (norm_pos_iff.mpr hy0) _
  have hXpos : 0 < MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hny.le hle).not_gt (hrowV ▸ hVpos)
  have hinv : (MovingPlanes.X S.swap.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ = ‖y‖ ^ (-e.toGlobal.γ) / S.V y := by
    change (MovingPlanes.X S.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ = ‖y‖ ^ (-e.toGlobal.γ) / S.V y
    rw [hrowV]; field_simp [hXpos.ne', hny.ne']
  change (MovingPlanes.X S.swap.l e.toGlobal.β e.toGlobal.P S.U y)⁻¹ *
      ∫ (y_1 : Space n),
        OddReflection.riesz S.swap.l y y_1 *
            MovingPlanes.source e.toGlobal.β e.toGlobal.P S.U y_1 *
          h y_1 = _
  rw [hinv, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  unfold swKernel MovingPlanes.source OddReflection.riesz CenteredSolution.l
  simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ, BareExponents.toGlobal_P]
  have hα_sw : (swapExp e.toGlobal).α = e.α := rfl
  have hexp : -((n : ℝ) - e.α) = -(n : ℝ) + e.α := by ring
  rw [hα_sw, hexp]
  ring

/-- Canonical identification of the bare coupled linearized kernel of any `CenteredSolution S`
as a `Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV)` whose `Module.finrank` equals `Module.finrank ℝ S.linKer`. -/
private lemma coupledKer_of_centered {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), S.U x ^ (e.P + 1)
    let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖S.U x‖ₑ ^ (e.P + 1))
    let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖S.V y‖ₑ ^ (e.Q + 1))
    ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
      (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
        (∀ᵐ x : EuclideanSpace ℝ (Fin n),
          p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * p.2 y)) / S.U x) ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n),
          p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * p.1 x)) / S.V y)) ∧
      Module.finrank ℝ K = Module.finrank ℝ S.linKer := by
  intro m μU μV
  have hm_eq : S.mass = m := mass_eq_integral S
  have hμU : S.probU = μU := by
    rw [S.probU_eq_withDensity, hm_eq]; rfl
  have hμV : S.probV = μV := by
    rw [S.probV_eq_withDensity, hm_eq]; rfl
  -- Work directly over `S.probU` and `S.probV`, then transport along `hμU, hμV`
  suffices h : ∃ K : Submodule ℝ (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV),
      (∀ p : Lp ℝ 2 S.probU × Lp ℝ 2 S.probV, p ∈ K ↔
        (∀ᵐ x : EuclideanSpace ℝ (Fin n),
          p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * p.2 y)) / S.U x) ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n),
          p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * p.1 x)) / S.V y)) ∧
      Module.finrank ℝ K = Module.finrank ℝ S.linKer by
    have hgen : ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))),
        S.probU = μ₁ → S.probV = μ₂ →
        ∃ K : Submodule ℝ (Lp ℝ 2 μ₁ × Lp ℝ 2 μ₂),
          (∀ p : Lp ℝ 2 μ₁ × Lp ℝ 2 μ₂, p ∈ K ↔
            (∀ᵐ x : EuclideanSpace ℝ (Fin n),
              p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * p.2 y)) / S.U x) ∧
            (∀ᵐ y : EuclideanSpace ℝ (Fin n),
              p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * p.1 x)) / S.V y)) ∧
          Module.finrank ℝ K = Module.finrank ℝ S.linKer := by
      rintro _ _ rfl rfl; exact h
    exact hgen μU μV hμU hμV
  let L : (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV) →ₗ[ℝ] (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV) :=
    { toFun := fun p => (p.1 - e.Q • S.fullOp p.2, p.2 - e.P • (S.fullOp†) p.1)
      map_add' := fun p q => by
        ext1 <;> simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add] <;> abel
      map_smul' := fun c p => by
        ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_comm c,
          RingHom.id_apply] }
  let K : Submodule ℝ (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV) := LinearMap.ker L
  have hmem_op : ∀ p : Lp ℝ 2 S.probU × Lp ℝ 2 S.probV,
      p ∈ K ↔ p.1 = e.Q • S.fullOp p.2 ∧ p.2 = e.P • (S.fullOp†) p.1 := fun p => by
    change L p = 0 ↔ _
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, sub_eq_zero]
  have hmem_bare : ∀ p : Lp ℝ 2 S.probU × Lp ℝ 2 S.probV, p ∈ K ↔
      (∀ᵐ x : EuclideanSpace ℝ (Fin n),
        p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * p.2 y)) / S.U x) ∧
      (∀ᵐ y : EuclideanSpace ℝ (Fin n),
        p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
          swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * p.1 x)) / S.V y) := fun p => by
    rw [hmem_op p]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have hsm : (e.Q • S.fullOp p.2) =ᵐ[volume] fun x => e.Q * (S.fullOp p.2) x :=
          (volume_ac_probU S).ae_eq (Lp.coeFn_smul e.Q (S.fullOp p.2))
        filter_upwards [hsm, fullOp_bare_ae S p.2] with x hx1 hx2
        rw [h1, hx1, hx2, mul_div_assoc]
      · have hsm : (e.P • (S.fullOp†) p.1) =ᵐ[volume] fun y => e.P * ((S.fullOp†) p.1) y :=
          (volume_ac_probV S).ae_eq (Lp.coeFn_smul e.P ((S.fullOp†) p.1))
        filter_upwards [hsm, fullOp_adj_bare_ae S p.1] with y hy1 hy2
        rw [h2, hy1, hy2, mul_div_assoc]
    · rintro ⟨h1, h2⟩
      constructor
      · apply Lp.ext
        have hsm := Lp.coeFn_smul e.Q (S.fullOp p.2)
        have h1' := (probU_ac_volume S).ae_eq h1
        have hbar := (probU_ac_volume S).ae_eq (fullOp_bare_ae S p.2)
        filter_upwards [hsm, h1', hbar] with x hx_sm hx1 hx2
        rw [hx1, hx_sm, Pi.smul_apply, smul_eq_mul, hx2, mul_div_assoc]
      · apply Lp.ext
        have hsm := Lp.coeFn_smul e.P ((S.fullOp†) p.1)
        have h2' := (probV_ac_volume S).ae_eq h2
        have hbar := (probV_ac_volume S).ae_eq (fullOp_adj_bare_ae S p.1)
        filter_upwards [hsm, h2', hbar] with y hy_sm hy1 hy2
        rw [hy1, hy_sm, Pi.smul_apply, smul_eq_mul, hy2, mul_div_assoc]
  -- Linear equivalence `S.linKer ≃ₗ[ℝ] K`
  let eEquiv : S.linKer ≃ₗ[ℝ] K :=
    { toFun := fun h =>
        ⟨(h.1, e.P • (S.fullOp†) h.1), (hmem_op _).mpr ⟨by
          have hker := S.mem_linKer_iff.mp h.2
          rw [map_smul, smul_smul, mul_comm e.Q e.P]
          exact hker, rfl⟩⟩
      invFun := fun p =>
        ⟨p.1.1, S.mem_linKer_iff.mpr (by
          obtain ⟨h1, h2⟩ := (hmem_op p.1).mp p.2
          calc p.1.1 = e.Q • S.fullOp p.1.2 := h1
            _ = e.Q • S.fullOp (e.P • (S.fullOp†) p.1.1) := by rw [h2]
            _ = (e.toGlobal.P * e.toGlobal.Q) • S.fullOp ((S.fullOp†) p.1.1) := by
                rw [map_smul, smul_smul, mul_comm e.Q e.P]; rfl)⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply Prod.ext <;> simp [map_add, smul_add]
      map_smul' := fun c a => by
        apply Subtype.ext; apply Prod.ext <;> simp [map_smul, smul_comm c]
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact ((hmem_op p.1).mp p.2).2.symm }
  exact ⟨K, hmem_bare, (LinearEquiv.finrank_eq eEquiv).symm⟩

/-- A.e.-invariance of the bare coupled linearized kernel (`U =ᵐ U₀`, `V =ᵐ V₀`). -/
private lemma coupledKer_congr_ae {n : ℕ} {e : BareExponents n}
    {U V U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : U =ᵐ[volume] U₀) (hV : V =ᵐ[volume] V₀) {d : ℕ}
    (hK₀ :
      let m₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U₀ x ^ (e.P + 1)
      let μU₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m₀)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1))
      let μV₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m₀)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU₀ × Lp ℝ 2 μV₀),
        (∀ p : Lp ℝ 2 μU₀ × Lp ℝ 2 μV₀, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * p.2 y)) / U₀ x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U₀ x ^ e.P * p.1 x)) / V₀ y)) ∧
        Module.finrank ℝ K = d) :
    let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
    let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
    ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
      (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
        (∀ᵐ x : EuclideanSpace ℝ (Fin n),
          p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n),
          p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
      Module.finrank ℝ K = d := by
  intro m μU μV
  have hm : m = ∫ x : EuclideanSpace ℝ (Fin n), U₀ x ^ (e.P + 1) :=
    integral_congr_ae (hU.mono fun x hx => by dsimp only; rw [hx])
  have hμU : μU = volume.withDensity (fun x =>
      (ENNReal.ofReal (∫ x, U₀ x ^ (e.P + 1)))⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1)) := by
    dsimp only [μU]; rw [hm]
    exact withDensity_congr_ae (hU.mono fun x hx => by dsimp only; rw [hx])
  have hμV : μV = volume.withDensity (fun y =>
      (ENNReal.ofReal (∫ x, U₀ x ^ (e.P + 1)))⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1)) := by
    dsimp only [μV]; rw [hm]
    exact withDensity_congr_ae (hV.mono fun y hy => by dsimp only; rw [hy])
  rcases hK₀ with ⟨K₀, hmem₀, hdim₀⟩
  rw [hμU, hμV]
  refine ⟨K₀, fun p => (hmem₀ p).trans ?_, hdim₀⟩
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · filter_upwards [h1, hU] with x hx1 hxU
    rw [hx1, hxU]; congr 2
    exact integral_congr_ae (hV.mono fun y hy => by dsimp only; rw [hy])
  · filter_upwards [h2, hV] with y hy2 hyV
    rw [hy2, hyV]; congr 2
    exact integral_congr_ae (hU.mono fun x hx => by dsimp only; rw [hx])
  · filter_upwards [h1, hU] with x hx1 hxU
    rw [hx1, hxU]; congr 2
    exact integral_congr_ae (hV.mono fun y hy => by dsimp only; rw [hy])
  · filter_upwards [h2, hV] with y hy2 hyV
    rw [hy2, hyV]; congr 2
    exact integral_congr_ae (hU.mono fun x hx => by dsimp only; rw [hx])

/-- Translation-invariance of the bare coupled linearized kernel in the unweighted case
(`e.β = 0, e.γ = 0`): transports `K` from `(S.U, S.V)` directly to `(U, V)` whenever
`U (· + x₁) =ᵐ S.U` and `V (· + x₁) =ᵐ S.V`, preserving `Module.finrank ℝ K`. -/
private lemma coupledKer_translate_unweighted {n : ℕ} {e : BareExponents n}
    (hβ : e.β = 0) (hγ : e.γ = 0)
    (x₁ : EuclideanSpace ℝ (Fin n))
    {U V : EuclideanSpace ℝ (Fin n) → ℝ}
    (S : CenteredSolution e.toGlobal)
    (hU : (fun x => U (x + x₁)) =ᵐ[volume] S.U)
    (hV : (fun y => V (y + x₁)) =ᵐ[volume] S.V)
    {d : ℕ} (hdimS : Module.finrank ℝ S.linKer = d) :
    let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
    let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
    let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
      volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
    ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
      (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
        (∀ᵐ x : EuclideanSpace ℝ (Fin n),
          p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
        (∀ᵐ y : EuclideanSpace ℝ (Fin n),
          p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
            swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
      Module.finrank ℝ K = d := by
  -- First replace `(U, V)` by `(S.U (· - x₁), S.V (· - x₁))` using `coupledKer_congr_ae`
  have hU' : U =ᵐ[volume] fun x => S.U (x - x₁) := by
    have hmp := (measurePreserving_sub_right (volume : Measure (Space n)) x₁).quasiMeasurePreserving
    filter_upwards [hmp.ae_eq_comp hU] with x hx
    dsimp only [Function.comp_def] at hx
    simpa only [sub_add_cancel] using hx
  have hV' : V =ᵐ[volume] fun y => S.V (y - x₁) := by
    have hmp := (measurePreserving_sub_right (volume : Measure (Space n)) x₁).quasiMeasurePreserving
    filter_upwards [hmp.ae_eq_comp hV] with y hy
    dsimp only [Function.comp_def] at hy
    simpa only [sub_add_cancel] using hy
  refine coupledKer_congr_ae hU' hV' ?_
  let U₁ : Space n → ℝ := fun x => S.U (x - x₁)
  let V₁ : Space n → ℝ := fun y => S.V (y - x₁)
  let m₁ : ℝ := ∫ x : Space n, U₁ x ^ (e.P + 1)
  let μU₁ : Measure (Space n) :=
    volume.withDensity (fun x => (ENNReal.ofReal m₁)⁻¹ * ‖U₁ x‖ₑ ^ (e.P + 1))
  let μV₁ : Measure (Space n) :=
    volume.withDensity (fun y => (ENNReal.ofReal m₁)⁻¹ * ‖V₁ y‖ₑ ^ (e.Q + 1))
  have hm₁ : m₁ = ∫ x : Space n, S.U x ^ (e.P + 1) := by
    dsimp only [m₁, U₁]
    exact integral_sub_right_eq_self (fun x => S.U x ^ (e.P + 1)) x₁
  have hmp_addU : MeasurePreserving (fun x : Space n => x + x₁) S.probU μU₁ := by
    refine ⟨measurable_add_const x₁, ?_⟩
    have hmeas_d : Measurable (fun x : Space n => (ENNReal.ofReal m₁)⁻¹ * ‖U₁ x‖ₑ ^ (e.P + 1)) :=
      measurable_const.mul ((S.regU.meas.comp (measurable_sub_const x₁)).enorm.pow_const _)
    ext s hs
    rw [Measure.map_apply (measurable_add_const x₁) hs, S.probU_eq_withDensity,
      withDensity_apply _ ((measurable_add_const x₁) hs), withDensity_apply _ hs]
    have hmpV := measurePreserving_add_right (volume : Measure (Space n)) x₁
    have h1 := hmpV.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight x₁)
      (fun x => (ENNReal.ofReal m₁)⁻¹ * ‖U₁ x‖ₑ ^ (e.P + 1)) s
    rw [← h1]
    refine setLIntegral_congr_fun ((measurable_add_const x₁) hs) fun x _ => ?_
    dsimp only [U₁]
    rw [add_sub_cancel_right, mass_eq_integral S, ← hm₁]
    rfl
  have hmp_subU : MeasurePreserving (fun x : Space n => x - x₁) μU₁ S.probU := by
    refine ⟨measurable_sub_const x₁, ?_⟩
    rw [← hmp_addU.map_eq, Measure.map_map (measurable_sub_const x₁) (measurable_add_const x₁)]
    have : (fun x : Space n => x - x₁) ∘ (fun x : Space n => x + x₁) = id := by
      ext x; simp
    rw [this, Measure.map_id]
  have hmp_addV : MeasurePreserving (fun y : Space n => y + x₁) S.probV μV₁ := by
    refine ⟨measurable_add_const x₁, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_add_const x₁) hs, S.probV_eq_withDensity,
      withDensity_apply _ ((measurable_add_const x₁) hs), withDensity_apply _ hs]
    have hmpV := measurePreserving_add_right (volume : Measure (Space n)) x₁
    have h1 := hmpV.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight x₁)
      (fun y => (ENNReal.ofReal m₁)⁻¹ * ‖V₁ y‖ₑ ^ (e.Q + 1)) s
    rw [← h1]
    refine setLIntegral_congr_fun ((measurable_add_const x₁) hs) fun y _ => ?_
    dsimp only [V₁]
    rw [add_sub_cancel_right, mass_eq_integral S, ← hm₁]
    rfl
  have hmp_subV : MeasurePreserving (fun y : Space n => y - x₁) μV₁ S.probV := by
    refine ⟨measurable_sub_const x₁, ?_⟩
    rw [← hmp_addV.map_eq, Measure.map_map (measurable_sub_const x₁) (measurable_add_const x₁)]
    have : (fun y : Space n => y - x₁) ∘ (fun y : Space n => y + x₁) = id := by
      ext y; simp
    rw [this, Measure.map_id]
  -- Linear equivalence `eProd : (Lp ℝ 2 μU₁ × Lp ℝ 2 μV₁) ≃ₗ[ℝ] (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV)`
  let eU : Lp ℝ 2 μU₁ ≃ₗ[ℝ] Lp ℝ 2 S.probU :=
    { toFun := fun f => Lp.compMeasurePreserving (fun x => x + x₁) hmp_addU f
      invFun := fun g => Lp.compMeasurePreserving (fun x => x - x₁) hmp_subU g
      map_add' := fun f₁ f₂ => (Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + x₁) hmp_addU).map_add f₁ f₂
      map_smul' := fun c f => (Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + x₁) hmp_addU).map_smul c f
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving (fun x => x + x₁) hmp_addU f) hmp_subU,
          hmp_subU.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f hmp_addU)] with x hx1 hx2
        dsimp only [Function.comp_def] at hx1 hx2
        rw [hx1, hx2, sub_add_cancel]
      right_inv := fun g => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving (fun x => x - x₁) hmp_subU g) hmp_addU,
          hmp_addU.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving g hmp_subU)] with x hx1 hx2
        dsimp only [Function.comp_def] at hx1 hx2
        rw [hx1, hx2, add_sub_cancel_right] }
  let eV : Lp ℝ 2 μV₁ ≃ₗ[ℝ] Lp ℝ 2 S.probV :=
    { toFun := fun f => Lp.compMeasurePreserving (fun y => y + x₁) hmp_addV f
      invFun := fun g => Lp.compMeasurePreserving (fun y => y - x₁) hmp_subV g
      map_add' := fun f₁ f₂ => (Lp.compMeasurePreservingₗᵢ ℝ (fun y => y + x₁) hmp_addV).map_add f₁ f₂
      map_smul' := fun c f => (Lp.compMeasurePreservingₗᵢ ℝ (fun y => y + x₁) hmp_addV).map_smul c f
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving (fun y => y + x₁) hmp_addV f) hmp_subV,
          hmp_subV.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f hmp_addV)] with y hy1 hy2
        dsimp only [Function.comp_def] at hy1 hy2
        rw [hy1, hy2, sub_add_cancel]
      right_inv := fun g => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving (fun y => y - x₁) hmp_subV g) hmp_addV,
          hmp_addV.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving g hmp_subV)] with y hy1 hy2
        dsimp only [Function.comp_def] at hy1 hy2
        rw [hy1, hy2, add_sub_cancel_right] }
  let eProd := LinearEquiv.prodCongr eU eV
  -- Obtain `KS'` on `S.probU × S.probV` from `coupledKer_of_centered S`
  have hprobU_eq : S.probU = volume.withDensity (fun x =>
      (ENNReal.ofReal (∫ x, S.U x ^ (e.P + 1)))⁻¹ * ‖S.U x‖ₑ ^ (e.P + 1)) := by
    rw [S.probU_eq_withDensity, mass_eq_integral S]; rfl
  have hprobV_eq : S.probV = volume.withDensity (fun y =>
      (ENNReal.ofReal (∫ x, S.U x ^ (e.P + 1)))⁻¹ * ‖S.V y‖ₑ ^ (e.Q + 1)) := by
    rw [S.probV_eq_withDensity, mass_eq_integral S]; rfl
  have hKS_raw := coupledKer_of_centered S
  have hKS'_ex : ∃ KS' : Submodule ℝ (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV),
      (∀ q : Lp ℝ 2 S.probU × Lp ℝ 2 S.probV, q ∈ KS' ↔
        (∀ᵐ x : Space n, q.1 x = e.Q * (∫ y : Space n,
          swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * q.2 y)) / S.U x) ∧
        (∀ᵐ y : Space n, q.2 y = e.P * (∫ x : Space n,
          swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * q.1 x)) / S.V y)) ∧
      Module.finrank ℝ KS' = d := by
    have hgen : ∀ (μ₁ μ₂ : Measure (Space n)),
        μ₁ = S.probU → μ₂ = S.probV →
        (∃ KS : Submodule ℝ (Lp ℝ 2 μ₁ × Lp ℝ 2 μ₂),
          (∀ q : Lp ℝ 2 μ₁ × Lp ℝ 2 μ₂, q ∈ KS ↔
            (∀ᵐ x : Space n, q.1 x = e.Q * (∫ y : Space n,
              swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * q.2 y)) / S.U x) ∧
            (∀ᵐ y : Space n, q.2 y = e.P * (∫ x : Space n,
              swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * q.1 x)) / S.V y)) ∧
          Module.finrank ℝ KS = Module.finrank ℝ S.linKer) →
        ∃ KS' : Submodule ℝ (Lp ℝ 2 S.probU × Lp ℝ 2 S.probV),
          (∀ q : Lp ℝ 2 S.probU × Lp ℝ 2 S.probV, q ∈ KS' ↔
            (∀ᵐ x : Space n, q.1 x = e.Q * (∫ y : Space n,
              swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * q.2 y)) / S.U x) ∧
            (∀ᵐ y : Space n, q.2 y = e.P * (∫ x : Space n,
              swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * q.1 x)) / S.V y)) ∧
          Module.finrank ℝ KS' = d := by
      rintro _ _ rfl rfl ⟨KS, hmem, hdim⟩
      exact ⟨KS, hmem, hdim.trans hdimS⟩
    exact hgen _ _ hprobU_eq.symm hprobV_eq.symm hKS_raw
  obtain ⟨KS', hKS'_mem, hKS'_dim⟩ := hKS'_ex
  -- Pull `KS'` back along `eProd`
  let K : Submodule ℝ (Lp ℝ 2 μU₁ × Lp ℝ 2 μV₁) := KS'.comap eProd.toLinearMap
  have hK_dim : Module.finrank ℝ K = d := by
    have heq : K ≃ₗ[ℝ] KS' :=
      { toFun := fun x => ⟨eProd x.1, x.2⟩
        invFun := fun y => ⟨eProd.symm y.1, by
          change eProd (eProd.symm y.1) ∈ KS'; simp [y.2]⟩
        map_add' := fun a b => Subtype.ext (map_add eProd a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul eProd c a.1)
        left_inv := fun a => Subtype.ext (eProd.symm_apply_apply a.1)
        right_inv := fun y => Subtype.ext (eProd.apply_symm_apply y.1) }
    rw [LinearEquiv.finrank_eq heq, hKS'_dim]
  refine ⟨K, fun p => ?_, hK_dim⟩
  change eProd p ∈ KS' ↔ _
  rw [hKS'_mem]
  have hp1_ae : (eU p.1 : Space n → ℝ) =ᵐ[volume] fun x => p.1 (x + x₁) :=
    (volume_ac_probU S).ae_eq (Lp.coeFn_compMeasurePreserving p.1 hmp_addU)
  have hp2_ae : (eV p.2 : Space n → ℝ) =ᵐ[volume] fun y => p.2 (y + x₁) :=
    (volume_ac_probV S).ae_eq (Lp.coeFn_compMeasurePreserving p.2 hmp_addV)
  have hker_tr : ∀ x y : Space n,
      swKernel n e.α e.β e.γ (x + x₁) (y + x₁) = swKernel n e.α e.β e.γ x y := fun x y => by
    unfold swKernel; rw [hβ, hγ]; simp [add_sub_add_right_eq_sub]
  have hker_tr_sw : ∀ y x : Space n,
      swKernel n e.α e.γ e.β (y + x₁) (x + x₁) = swKernel n e.α e.γ e.β y x := fun y x => by
    unfold swKernel; rw [hβ, hγ]; simp [add_sub_add_right_eq_sub]
  have hint1 : ∀ x : Space n,
      (∫ y : Space n, swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * (eV p.2) y)) =
      ∫ y : Space n, swKernel n e.α e.β e.γ (x + x₁) y * (V₁ y ^ e.Q * p.2 y) := fun x => by
    rw [← integral_add_right_eq_self
      (fun y => swKernel n e.α e.β e.γ (x + x₁) y * (V₁ y ^ e.Q * p.2 y)) x₁]
    refine integral_congr_ae (hp2_ae.mono fun y hy => ?_)
    dsimp only [V₁] at hy ⊢
    rw [hy, add_sub_cancel_right, hker_tr]
  have hint2 : ∀ y : Space n,
      (∫ x : Space n, swKernel n e.α e.γ e.β y x * (S.U x ^ e.P * (eU p.1) x)) =
      ∫ x : Space n, swKernel n e.α e.γ e.β (y + x₁) x * (U₁ x ^ e.P * p.1 x) := fun y => by
    rw [← integral_add_right_eq_self
      (fun x => swKernel n e.α e.γ e.β (y + x₁) x * (U₁ x ^ e.P * p.1 x)) x₁]
    refine integral_congr_ae (hp1_ae.mono fun x hx => ?_)
    dsimp only [U₁] at hx ⊢
    rw [hx, add_sub_cancel_right, hker_tr_sw]
  have hmp_sub := (measurePreserving_sub_right (volume : Measure (Space n)) x₁).quasiMeasurePreserving
  have hmp_add := (measurePreserving_add_right (volume : Measure (Space n)) x₁).quasiMeasurePreserving
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : ∀ᵐ x : Space n,
          p.1 (x + x₁) = e.Q * (∫ y : Space n,
            swKernel n e.α e.β e.γ (x + x₁) y * (V₁ y ^ e.Q * p.2 y)) / U₁ (x + x₁) := by
        filter_upwards [h1, hp1_ae] with x hx1 hxe
        dsimp only [eProd, LinearEquiv.prodCongr_apply] at hx1
        rw [← hxe, hx1, hint1 x]
        dsimp only [U₁]; rw [add_sub_cancel_right]
      filter_upwards [hmp_sub.ae_eq_comp h1'] with x hx
      dsimp only [Function.comp_def] at hx
      simpa only [sub_add_cancel] using hx
    · have h2' : ∀ᵐ y : Space n,
          p.2 (y + x₁) = e.P * (∫ x : Space n,
            swKernel n e.α e.γ e.β (y + x₁) x * (U₁ x ^ e.P * p.1 x)) / V₁ (y + x₁) := by
        filter_upwards [h2, hp2_ae] with y hy2 hye
        dsimp only [eProd, LinearEquiv.prodCongr_apply] at hy2
        rw [← hye, hy2, hint2 y]
        dsimp only [V₁]; rw [add_sub_cancel_right]
      filter_upwards [hmp_sub.ae_eq_comp h2'] with y hy
      dsimp only [Function.comp_def] at hy
      simpa only [sub_add_cancel] using hy
  · rintro ⟨h1, h2⟩
    constructor
    · filter_upwards [hmp_add.ae_eq_comp h1, hp1_ae] with x hx1 hxe
      dsimp only [Function.comp_def, U₁] at hx1
      rw [add_sub_cancel_right] at hx1
      dsimp only [eProd, LinearEquiv.prodCongr_apply]
      rw [hxe, hx1, ← hint1 x]
    · filter_upwards [hmp_add.ae_eq_comp h2, hp2_ae] with y hy2 hye
      dsimp only [Function.comp_def, V₁] at hy2
      rw [add_sub_cancel_right] at hy2
      dsimp only [eProd, LinearEquiv.prodCongr_apply]
      rw [hye, hy2, ← hint2 y]

end BareCoupledKernel

/-! ## Section 3: Radial Second-Variation Bridge & High-Order `2 ≤ α < n` Radial Gap -/

section RadialMorseAndHighOrder

/-- `S.expIsoU` preserves the integral over `S.radMu` / `S.cylMu`. -/
private lemma expIsoU_integral {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    (∫ t, (S.expIsoU u) t ∂S.cylMu) = ∫ r, u r ∂S.radMu := by
  have hemb : MeasurableEmbedding Real.exp :=
    Real.continuous_exp.measurable.measurableEmbedding Real.exp_injective
  have hae : (S.expIsoU u : ℝ → ℝ) =ᵐ[S.cylMu] fun t => u (Real.exp t) :=
    Lp.coeFn_compMeasurePreserving u S.mp_expU
  rw [integral_congr_ae hae, S.mp_expU.integral_comp hemb (u : ℝ → ℝ)]

/-- `S.expIsoU` preserves `Riesz.Centered`. -/
private lemma expIsoU_centered_iff {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    Riesz.Centered (S.expIsoU u) ↔ Riesz.Centered u := by
  unfold Riesz.Centered
  rw [expIsoU_integral S u]

/-- Adjoint intertwining `‖(S.cylOp†) (S.expIsoU u)‖ = ‖(S.radOp†) u‖`. -/
private lemma cylOp_adj_expIsoU_norm {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (u : Riesz.L2 S.radMu) :
    ‖(S.cylOp†) (S.expIsoU u)‖ = ‖(S.radOp†) u‖ := by
  have hadj : (S.cylOp†) = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]
    exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  rw [hadj]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map]

/-- Exact characterization of `S.cylSecond` on centered radial `L²` vectors (valid for ALL `0 < α < n`):
`e.P * e.Q * S.cylSecond ≤ 1 ↔ ∀ u : Riesz.L2 S.radMu, Riesz.Centered u → e.P * e.Q * ‖(S.radOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2`. -/
private lemma PQ_cylSecond_le_one_iff {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1 ↔
      ∀ u : Riesz.L2 S.radMu, Riesz.Centered u →
        e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have hPQ_pos : 0 < e.toGlobal.P * e.toGlobal.Q := mul_pos S.ids.P_pos S.ids.Q_pos
  constructor
  · intro hle u hu
    have huc : Riesz.Centered (S.expIsoU u) := (expIsoU_centered_iff S u).mpr hu
    have htr := Riesz.transfer_norm S.cylLaw S.cylOp_represents huc
    have hnw : ‖Riesz.Dop S.cylMu (S.expIsoU u)‖ = ‖S.expIsoU u‖ := by
      have := (Riesz.lift_centered (Riesz.Dop S.cylMu (S.expIsoU u))).2
      rw [Riesz.Dop_inverse huc] at this
      exact this.symm
    have h1 : ‖(S.radOp†) u‖ ≤ ‖S.cylT‖ * ‖u‖ := by
      calc ‖(S.radOp†) u‖ = ‖(S.cylOp†) (S.expIsoU u)‖ := (cylOp_adj_expIsoU_norm S u).symm
        _ = ‖(S.cylT†) (Riesz.Dop S.cylMu (S.expIsoU u))‖ := htr.symm
        _ ≤ ‖S.cylT†‖ * ‖Riesz.Dop S.cylMu (S.expIsoU u)‖ := (S.cylT†).le_opNorm _
        _ = ‖S.cylT‖ * ‖u‖ := by
            rw [LinearIsometryEquiv.norm_map, hnw, S.expIsoU.norm_map]
    have hsq : ‖(S.radOp†) u‖ ^ 2 ≤ S.cylSecond * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa only [mul_pow, CenteredSolution.cylSecond] using this
    exact (mul_le_mul_of_nonneg_left hsq hPQ_pos.le).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) hle)
  · intro hbd
    have hnorm_le : ‖S.cylT†‖ ≤ (e.toGlobal.P * e.toGlobal.Q)⁻¹.sqrt := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
      let u_cyl := ((Riesz.Dop S.cylMu)†) v
      obtain ⟨hc_cyl, hn_cyl⟩ := Riesz.lift_centered v
      let u := S.expIsoU.symm u_cyl
      have huc : Riesz.Centered u :=
        (expIsoU_centered_iff S u).mp (by simpa [u] using hc_cyl)
      have htr := Riesz.transfer_norm S.cylLaw S.cylOp_represents hc_cyl
      rw [Riesz.Dop_coisometry] at htr
      have hnorm_eq : ‖(S.cylT†) v‖ = ‖(S.radOp†) u‖ := by
        change ‖((Riesz.conjugate S.cylMu S.cylNu S.cylOp)†) v‖ = ‖(S.radOp†) u‖
        rw [htr, ← cylOp_adj_expIsoU_norm S u]
        simp only [u, LinearIsometryEquiv.apply_symm_apply]
        rfl
      have hu_norm : ‖u‖ = ‖v‖ := by
        dsimp only [u]; rw [S.expIsoU.symm.norm_map, hn_cyl]
      have hsq : ‖(S.cylT†) v‖ ^ 2 ≤ ((e.toGlobal.P * e.toGlobal.Q)⁻¹.sqrt * ‖v‖) ^ 2 := by
        rw [hnorm_eq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hPQ_pos.le), ← hu_norm]
        have hstep := hbd u huc
        rw [inv_mul_eq_div, le_div_iff₀' hPQ_pos]
        exact hstep
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map] at hnorm_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [Real.sq_sqrt (inv_nonneg.mpr hPQ_pos.le)] at hsq
    change e.toGlobal.P * e.toGlobal.Q * ‖S.cylT‖ ^ 2 ≤ 1
    exact (mul_le_mul_of_nonneg_left hsq hPQ_pos.le).trans_eq (mul_inv_cancel₀ hPQ_pos.ne')

/-- For EVERY `0 < e.α < n` and EVERY `S : CenteredSolution e.toGlobal`, the dilation eigenmode
forces `1 ≤ e.P * e.Q * S.cylSecond`. -/
private lemma one_le_PQ_cylSecond {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) :
    1 ≤ e.toGlobal.P * e.toGlobal.Q * S.cylSecond := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have hPQ_pos : 0 < e.toGlobal.P * e.toGlobal.Q := mul_pos S.ids.P_pos S.ids.Q_pos
  have hne : e.toGlobal.P * e.toGlobal.Q ≠ 1 := (sub_pos.mp S.ids.product_pos).ne'
  let f := S.cylDilation
  have hf : f ≠ 0 := S.cylDilation_spec.1
  have he : f = (e.toGlobal.P * e.toGlobal.Q) • S.cylOp ((S.cylOp†) f) := S.cylDilation_spec.2.2
  have hnn : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 ≤ S.cylKernel t s :=
    .of_forall fun t => .of_forall (S.cylKernel_nonneg t)
  have cen : Riesz.Centered f := by
    have eq := congrArg (fun u => ⟪u, Riesz.unitFn S.cylMu⟫_ℝ) he
    have col := Riesz.col_unit S.cylLaw S.cylKernel_meas hnn S.cylOp_represents
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit S.cylLaw S.cylOp_represents,
      Riesz.unit_inner] at eq
    exact (mul_eq_zero.mp (show (e.toGlobal.P * e.toGlobal.Q - 1) * (∫ t, f t ∂S.cylMu) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr hne)
  have right : Riesz.Centered ((S.cylOp†) f) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
      Riesz.row_unit S.cylLaw S.cylOp_represents, Riesz.unit_inner]
    exact cen
  let x := Riesz.Dop S.cylMu f
  have nx : x ≠ 0 := fun h => hf (by unfold x at h; rw [← Riesz.Dop_inverse cen, h, map_zero])
  have eq : x = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) x) := by
    simp only [x, CenteredSolution.cylT, Riesz.conjugate, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      Riesz.Dop_inverse cen, Riesz.Dop_inverse right]
    exact (congrArg (Riesz.Dop S.cylMu) he).trans (map_smul _ _ _)
  have en := congrArg (fun y => ⟪y, x⟫_ℝ) eq
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right S.cylT,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at en
  have hle : ‖(S.cylT†) x‖ ^ 2 ≤ S.cylSecond * ‖x‖ ^ 2 := by
    have b : ‖(S.cylT†) x‖ ≤ ‖S.cylT‖ * ‖x‖ := by
      simpa [LinearIsometryEquiv.norm_map] using (S.cylT†).le_opNorm x
    have := pow_le_pow_left₀ (norm_nonneg _) b 2
    simpa only [mul_pow, CenteredSolution.cylSecond] using this
  have h1 := mul_le_mul_of_nonneg_left hle hPQ_pos.le
  rw [← en, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h1) (pow_pos (norm_pos_iff.mpr nx) 2)

/-- For `e.α ≤ 2`, `S.cylSecond` equals `(S.radialData hα).second` identically. -/
private lemma cylSecond_eq_radialData_second {n : ℕ} {e : BareExponents n}
    (hα : e.toGlobal.α ≤ 2) (S : CenteredSolution e.toGlobal) :
    S.cylSecond = (S.radialData hα).second := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have := S.radMu_prob; have := S.radNu_prob
  have := S.radMu_nullSingleton; have := S.radNu_nullSingleton
  have h1 : ‖S.cylT‖ ≤ ‖(S.radialData hα).T‖ := by
    rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) S.cylT]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let u_cyl := ((Riesz.Dop S.cylMu)†) v
    obtain ⟨hc_cyl, hn_cyl⟩ := Riesz.lift_centered v
    let u := S.expIsoU.symm u_cyl
    have huc : Riesz.Centered u :=
      (expIsoU_centered_iff S u).mp (by simpa [u] using hc_cyl)
    have htr1 := Riesz.transfer_norm S.cylLaw S.cylOp_represents hc_cyl
    rw [Riesz.Dop_coisometry] at htr1
    have htr2 := Riesz.transfer_norm S.radLaw S.radOp_represents huc
    have hnw : ‖Riesz.Dop S.radMu u‖ = ‖u‖ := by
      have := (Riesz.lift_centered (Riesz.Dop S.radMu u)).2
      rw [Riesz.Dop_inverse huc] at this
      exact this.symm
    calc ‖(S.cylT†) v‖ = ‖(S.cylOp†) u_cyl‖ := htr1
      _ = ‖(S.radOp†) u‖ := by
          rw [← cylOp_adj_expIsoU_norm S u]; simp [u]
      _ = ‖((S.radialData hα).T†) (Riesz.Dop S.radMu u)‖ := htr2.symm
      _ ≤ ‖(S.radialData hα).T†‖ * ‖Riesz.Dop S.radMu u‖ := ((S.radialData hα).T†).le_opNorm _
      _ = ‖(S.radialData hα).T‖ * ‖v‖ := by
          rw [LinearIsometryEquiv.norm_map, hnw]
          dsimp only [u]; rw [S.expIsoU.symm.norm_map, hn_cyl]
  have h2 : ‖(S.radialData hα).T‖ ≤ ‖S.cylT‖ := by
    let _ := (S.radialData hα).probμ
    let _ := (S.radialData hα).probν
    let _ := (S.radialData hα).atomμ
    let _ := (S.radialData hα).atomν
    rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) (S.radialData hα).T]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let u : Riesz.L2 S.radMu := ((Riesz.Dop S.radMu)†) v
    obtain ⟨huc, hnu⟩ := Riesz.lift_centered (μ := S.radMu) v
    let u_cyl := S.expIsoU u
    have hc_cyl : Riesz.Centered u_cyl := (expIsoU_centered_iff S u).mpr huc
    have htr1 := Riesz.transfer_norm S.radLaw S.radOp_represents huc
    have hco : Riesz.Dop S.radMu u = v := Riesz.Dop_coisometry (μ := S.radMu) v
    rw [hco] at htr1
    have htr2 := Riesz.transfer_norm S.cylLaw S.cylOp_represents hc_cyl
    have hnw : ‖Riesz.Dop S.cylMu u_cyl‖ = ‖u_cyl‖ := by
      have := (Riesz.lift_centered (Riesz.Dop S.cylMu u_cyl)).2
      rw [Riesz.Dop_inverse hc_cyl] at this
      exact this.symm
    calc ‖((S.radialData hα).T†) v‖ = ‖(S.radOp†) u‖ := htr1
      _ = ‖(S.cylOp†) u_cyl‖ := (cylOp_adj_expIsoU_norm S u).symm
      _ = ‖(S.cylT†) (Riesz.Dop S.cylMu u_cyl)‖ := htr2.symm
      _ ≤ ‖S.cylT†‖ * ‖Riesz.Dop S.cylMu u_cyl‖ := (S.cylT†).le_opNorm _
      _ = ‖S.cylT‖ * ‖v‖ := by
          rw [LinearIsometryEquiv.norm_map, hnw]
          dsimp only [u_cyl]; rw [S.expIsoU.norm_map, hnu]
          rfl
  have heq := le_antisymm h1 h2
  change ‖S.cylT‖ ^ 2 = ‖(S.radialData hα).T‖ ^ 2
  rw [heq]

/-- Helper: build the `Riesz.L2 S.radMu` class of a bounded measurable radial function `h : ℝ → ℝ`. -/
private def radToLp {n : ℕ} {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B) : Riesz.L2 S.radMu :=
  have := S.radMu_prob
  (MemLp.of_bound hh_m.aestronglyMeasurable B
    (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r)).toLp h

private lemma radToLp_coeFn {n : ℕ} {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B) :
    (radToLp S hh_m hB : ℝ → ℝ) =ᵐ[S.radMu] h := by
  have := S.radMu_prob
  exact MemLp.coeFn_toLp (p := 2) (μ := S.radMu)
    (MemLp.of_bound hh_m.aestronglyMeasurable B
      (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hB r))

private lemma pullU_radToLp_ae {n : ℕ} {e : BareExponents n} (S : CenteredSolution e.toGlobal)
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B) :
    ∀ᵐ y : Space n ∂volume, (S.pullU (radToLp S hh_m hB)) y = h ‖y‖ := by
  have h1 := (volume_ac_probU S).ae_eq (S.pullU_ae (radToLp S hh_m hB))
  have hmp : MeasurePreserving (norm : Space n → ℝ) S.probU S.radMu := ⟨measurable_norm, rfl⟩
  have h2 := (volume_ac_probU S).ae_eq
    (hmp.quasiMeasurePreserving.ae_eq_comp (radToLp_coeFn S hh_m hB))
  filter_upwards [h1, h2] with y hy1 hy2
  exact hy1.trans hy2

/-- Exact `S.probU`-integral conversion for any function `f : Space n → ℝ`:
`∫ y, f y ∂S.probU = S.mass⁻¹ * ∫ y, f y * S.U y ^ (e.P + 1)`. -/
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

/-- Exact bare integral identities for bounded measurable radial tests `h, g : ℝ → ℝ` on
`CenteredSolution S`: mean, `L²` norm squared, `L²` inner product, and adjoint norm squared. -/
private lemma radToLp_integrals_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal)
    {h : ℝ → ℝ} (hh_m : Measurable h) {B : ℝ} (hB : ∀ r, |h r| ≤ B) :
    let hL : Riesz.L2 S.radMu := radToLp S hh_m hB
    (∫ r, hL r ∂S.radMu) = S.mass⁻¹ * ∫ y : Space n, h ‖y‖ * S.U y ^ (e.P + 1) ∧
    ‖hL‖ ^ 2 = S.mass⁻¹ * ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) ∧
    ‖(S.radOp†) hL‖ ^ 2 = S.mass⁻¹ *
      ∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
          S.V w ^ (e.Q + 1) := by
  intro hL
  have hpull := pullU_radToLp_ae S hh_m hB
  have hmp : MeasurePreserving (norm : Space n → ℝ) S.probU S.radMu := ⟨measurable_norm, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (∫ r, hL r ∂S.radMu) = ∫ y, (S.pullU hL) y ∂S.probU := by
      have hae := S.pullU_ae hL
      rw [integral_congr_ae hae]
      exact MeasureTheory.integral_map measurable_norm.aemeasurable (Lp.aestronglyMeasurable hL)
    rw [h1, integral_probU_eq S]
    congr 1
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])
  · have h1 : ‖hL‖ ^ 2 = ∫ y, (S.pullU hL) y ^ 2 ∂S.probU := by
      rw [← S.pullU.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun y => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [h1, integral_probU_eq S]
    congr 1
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])
  · have h1 : ‖(S.radOp†) hL‖ ^ 2 = ∫ w, ((S.fullOp†) (S.pullU hL)) w ^ 2 ∂S.probV := by
      rw [← S.pullV.norm_map, S.pullV_radOp_adj, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun w => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [h1, integral_probV_eq S]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [fullOp_adj_bare_ae S (S.pullU hL)] with w hw
    rw [hw]
    congr 3
    exact integral_congr_ae (hpull.mono fun y hy => by dsimp only; rw [hy])

/-- Bare inner product identity for two bounded measurable radial test functions. -/
private lemma radToLp_inner_eq {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal)
    {h g : ℝ → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hBh : ∀ r, |h r| ≤ Bh)
    (hg_m : Measurable g) {Bg : ℝ} (hBg : ∀ r, |g r| ≤ Bg) :
    ⟪radToLp S hh_m hBh, radToLp S hg_m hBg⟫_ℝ =
      S.mass⁻¹ * ∫ y : Space n, h ‖y‖ * g ‖y‖ * S.U y ^ (e.P + 1) := by
  have h1 : ⟪radToLp S hh_m hBh, radToLp S hg_m hBg⟫_ℝ =
      ∫ y, (S.pullU (radToLp S hh_m hBh)) y * (S.pullU (radToLp S hg_m hBg)) y ∂S.probU := by
    rw [← S.pullU.inner_map_map, L2.inner_def]
    exact integral_congr_ae (.of_forall fun y => by simp [mul_comm])
  rw [h1, integral_probU_eq S]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [pullU_radToLp_ae S hh_m hBh, pullU_radToLp_ae S hg_m hBg] with y hyh hyg
  rw [hyh, hyg]

/-- Radial second-variation inequality at center `0` on `S` implies `e.P * e.Q * S.cylSecond = 1`
(valid for ALL `0 < e.α < n`). -/
private lemma cylSecond_eq_one_of_radialMorse_at_zero {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal)
    (hmorse : ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y : Space n, h ‖y‖ * S.U y ^ (e.P + 1)) = 0 →
      e.P * e.Q *
        (∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1)) ≤
      ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) :
    e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  have := S.radMu_prob
  refine le_antisymm ?_ (one_le_PQ_cylSecond S)
  refine (PQ_cylSecond_le_one_iff S).mpr fun f hf => ?_
  obtain ⟨seq, B, hseq, htend⟩ := MorseCompactness.exists_bounded_centered_approx f hf
  have hstep : ∀ k : ℕ, e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2 ≤ ‖seq k‖ ^ 2 :=
    fun k => by
      obtain ⟨hBk, hcen_k, hbd_k⟩ := hseq k
      let f0 : ℝ → ℝ := (Lp.aestronglyMeasurable (seq k)).mk (seq k)
      let h' : ℝ → ℝ := fun r => max (-B k) (min (B k) (f0 r))
      have hh'_m : Measurable h' :=
        measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable (seq k)).measurable_mk)
      have hh'_bd : ∀ r, |h' r| ≤ B k := fun r =>
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hseq_eq : radToLp S hh'_m hh'_bd = seq k := by
        apply Lp.ext
        have hmk := (Lp.aestronglyMeasurable (seq k)).ae_eq_mk
        filter_upwards [radToLp_coeFn S hh'_m hh'_bd, hmk, hbd_k] with r hr1 hr2 hr3
        rw [hr1]
        dsimp only [h', f0]
        rw [← hr2]
        have hlo : -B k ≤ seq k r := (abs_le.mp hr3).1
        have hhi : seq k r ≤ B k := (abs_le.mp hr3).2
        rw [min_eq_right hhi, max_eq_right hlo]
      obtain ⟨h1, h2, h3⟩ := radToLp_integrals_eq S hh'_m hh'_bd
      rw [hseq_eq] at h1 h2 h3
      have hcen_phys : (∫ y : Space n, h' ‖y‖ * S.U y ^ (e.P + 1)) = 0 := by
        have hzero : S.mass⁻¹ * ∫ y : Space n, h' ‖y‖ * S.U y ^ (e.P + 1) = 0 := by
          rw [← h1]; exact hcen_k
        exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero S.mass_pos.ne')
      have hphys := hmorse h' hh'_m ⟨B k, hh'_bd⟩ hcen_phys
      have hmul := mul_le_mul_of_nonneg_left hphys (inv_nonneg.mpr S.mass_pos.le)
      rw [← h2] at hmul
      calc e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2
          = S.mass⁻¹ * (e.P * e.Q * ∫ w : Space n,
              ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h' ‖y‖)) / S.V w) ^ 2 *
                S.V w ^ (e.Q + 1)) := by
            rw [h3]; simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]; ring
        _ ≤ ‖seq k‖ ^ 2 := hmul
  have hlhs : Tendsto (fun k => e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) (seq k)‖ ^ 2)
      atTop (𝓝 (e.toGlobal.P * e.toGlobal.Q * ‖(S.radOp†) f‖ ^ 2)) :=
    ((((S.radOp†).continuous.tendsto f).comp htend).norm.pow 2).const_mul _
  have hrhs : Tendsto (fun k => ‖seq k‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := htend.norm.pow 2
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)

/-- Backward implication: `e.P * e.Q * S.cylSecond ≤ 1` implies `RadialMorseTest e S.U S.V`. -/
private lemma radialMorse_of_cylSecond_le_one {n : ℕ} {e : BareExponents n}
    (S : CenteredSolution e.toGlobal) (hsec : e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1) :
    RadialMorseTest e S.U S.V := by
  refine ⟨0, fun _ => rfl, ae_of_all _ fun y => ?_, fun h hh_m ⟨B, hB⟩ hcen => ?_⟩
  · simp only [add_zero]
    exact S.physU.2.1.1 (norm_neg y).symm
  · simp only [sub_zero] at hcen ⊢
    obtain ⟨h1, h2, h3⟩ := radToLp_integrals_eq S hh_m hB
    have hcen_L2 : Riesz.Centered (radToLp S hh_m hB) := by
      unfold Riesz.Centered; rw [h1, hcen, mul_zero]
    have hbd := (PQ_cylSecond_le_one_iff S).mp hsec (radToLp S hh_m hB) hcen_L2
    have hmul := mul_le_mul_of_nonneg_left hbd S.mass_pos.le
    rw [h3, h2] at hmul
    have hL : S.mass * (e.toGlobal.P * e.toGlobal.Q * (S.mass⁻¹ *
        ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1))) =
        e.P * e.Q * ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1) := by
      simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]
      field_simp [S.mass_pos.ne']
    have hR : S.mass * (S.mass⁻¹ * ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) =
        ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) := by
      field_simp [S.mass_pos.ne']
    rw [hL, hR] at hmul
    exact hmul

/-- Uniqueness of the radial symmetry center for an unweighted continuous strictly radially
decreasing solution: if `U (· + x₁) =ᵐ S.U` (with `Continuous S.U` and `RadialStrict S.U`)
and `∀ᵐ y, U (y + x₀) = U (-y + x₀)`, then `x₀ = x₁`. -/
private lemma center_eq_of_radialMorse_unweighted {n : ℕ} {e : BareExponents n}
    {U : Space n → ℝ} {x₀ x₁ : Space n} {S : CenteredSolution e.toGlobal}
    (hUc : Continuous S.U)
    (hUae : (fun y => U (y + x₁)) =ᵐ[volume] S.U)
    (hsym : ∀ᵐ y : Space n, U (y + x₀) = U (-y + x₀)) :
    x₀ = x₁ := by
  -- Shift `hsym` by `x₁ - x₀` to get `S.U z =ᵐ S.U (-z + 2 • (x₀ - x₁))`
  let d : Space n := x₀ - x₁
  have hshift1 : ∀ᵐ z : Space n, U (z + x₁) = U ((-z + (2 : ℝ) • d) + x₁) := by
    have hmp := (measurePreserving_add_right (volume : Measure (Space n)) (x₁ - x₀)).quasiMeasurePreserving
    filter_upwards [hmp.ae_eq_comp hsym] with z hz
    dsimp only [Function.comp_def] at hz
    have hL : z + (x₁ - x₀) + x₀ = z + x₁ := by abel
    have hR : -(z + (x₁ - x₀)) + x₀ = (-z + (2 : ℝ) • d) + x₁ := by
      dsimp only [d]; rw [two_smul]; abel
    rw [hL, hR] at hz
    exact hz
  have hmp_ref : MeasurePreserving (fun z : Space n => -z + (2 : ℝ) • d) volume volume :=
    (measurePreserving_add_right (volume : Measure (Space n)) ((2 : ℝ) • d)).comp
      (Measure.measurePreserving_neg volume)
  have hU_ref : (fun z : Space n => U ((-z + (2 : ℝ) • d) + x₁)) =ᵐ[volume]
      fun z : Space n => S.U (-z + (2 : ℝ) • d) :=
    hmp_ref.quasiMeasurePreserving.ae_eq_comp hUae
  have hS_ae : S.U =ᵐ[volume] fun z : Space n => S.U (-z + (2 : ℝ) • d) := by
    filter_upwards [hUae, hshift1, hU_ref] with z hz1 hz2 hz3
    exact hz1.symm.trans (hz2.trans hz3)
  have hS_eq : ∀ z : Space n, S.U z = S.U (-z + (2 : ℝ) • d) :=
    congrFun (MeasureTheory.Measure.eq_of_ae_eq hS_ae hUc
      (hUc.comp (continuous_neg.add continuous_const)))
  by_contra hne
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let z₀ : Space n := (1 / 2 : ℝ) • d
  have hz₀_ne : z₀ ≠ 0 := smul_ne_zero (by norm_num) hd
  have hw_eq : -z₀ + (2 : ℝ) • d = (3 / 2 : ℝ) • d := by
    dsimp only [z₀]; module
  have hlt : ‖z₀‖ < ‖-z₀ + (2 : ℝ) • d‖ := by
    rw [hw_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    linarith
  exact (S.physU.2.1.2 z₀ (-z₀ + (2 : ℝ) • d) hz₀_ne hlt).ne (hS_eq z₀).symm

/-- For ANY `e : BareExponents n` (ALL `0 < e.α < n`!) and ANY `(U, V)` satisfying
`IsBarePotentialSystem e U V` and `RadialMorseTest e U V`, extracts a center `x₁`
(with `0 < e.β + e.γ → x₁ = 0`) and a `CenteredSolution e.toGlobal` matching
`(U (· + x₁), V (· + x₁))` a.e. at the critical Morse threshold `e.P * e.Q * S.cylSecond = 1`. -/
private lemma centeredSolution_of_radialMorse {n : ℕ} (e : BareExponents n)
    {U V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsys : IsBarePotentialSystem e U V) (hmorse : RadialMorseTest e U V) :
    ∃ (x₁ : Space n) (S : CenteredSolution e.toGlobal),
      (0 < e.β + e.γ → x₁ = 0) ∧
      (fun y => U (y + x₁)) =ᵐ[volume] S.U ∧
      (fun y => V (y + x₁)) =ᵐ[volume] S.V ∧
      e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  have hsol : e.toGlobal.solves (U, V) := (isBarePotentialSystem_iff_global_solves e U V).mp hsys
  obtain ⟨x₀, hx₀w, hsym, htest⟩ := hmorse
  by_cases hw : 0 < e.β + e.γ
  · have hx₀ : x₀ = 0 := hx₀w hw
    subst hx₀
    obtain ⟨S, hUae, hVae⟩ := CenteredSolution.ofWeighted e.toGlobal hw hsol
    refine ⟨0, S, fun _ => rfl, by simpa using hUae, by simpa using hVae, ?_⟩
    refine cylSecond_eq_one_of_radialMorse_at_zero S fun h hh_m hB hcen => ?_
    have hcenU : (∫ y : Space n, h ‖y - 0‖ * U y ^ (e.P + 1)) = 0 := by
      rw [← hcen]; refine integral_congr_ae (hUae.mono fun y hy => by dsimp only at hy ⊢; rw [sub_zero, hy])
    have hres := htest h hh_m hB hcenU
    have hL : (∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
          S.V w ^ (e.Q + 1)) =
      ∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (U y ^ e.P * h ‖y - 0‖)) / V w) ^ 2 *
          V w ^ (e.Q + 1) := by
      refine integral_congr_ae (hVae.mono fun w hwV => ?_)
      dsimp only at hwV ⊢; rw [← hwV]; congr 3
      exact integral_congr_ae (hUae.mono fun y hyU => by dsimp only at hyU ⊢; rw [sub_zero, hyU])
    have hR : (∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) =
        ∫ y : Space n, h ‖y - 0‖ ^ 2 * U y ^ (e.P + 1) :=
      integral_congr_ae (hUae.mono fun y hy => by dsimp only at hy ⊢; rw [sub_zero, hy])
    rw [hL, hR]
    exact hres
  · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
    have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
    obtain ⟨x₁, S, hUae, hVae, hUc, _, _, _, _, _⟩ :=
      CenteredSolution.ofUnweighted e.toGlobal hβ hγ hsol
    have hx₀_eq : x₀ = x₁ := center_eq_of_radialMorse_unweighted hUc hUae hsym
    subst hx₀_eq
    refine ⟨x₀, S, fun h => (hw h).elim, hUae, hVae, ?_⟩
    refine cylSecond_eq_one_of_radialMorse_at_zero S fun h hh_m hB hcen => ?_
    have hcenU : (∫ y : Space n, h ‖y - x₀‖ * U y ^ (e.P + 1)) = 0 := by
      rw [← integral_add_right_eq_self (fun y => h ‖y - x₀‖ * U y ^ (e.P + 1)) x₀, ← hcen]
      refine integral_congr_ae (hUae.mono fun y hy => ?_)
      dsimp only at hy ⊢; rw [add_sub_cancel_right, hy]
    have hres := htest h hh_m hB hcenU
    have hker_tr : ∀ w y : Space n,
        swKernel n e.α e.γ e.β (w + x₀) (y + x₀) = swKernel n e.α e.γ e.β w y := fun w y => by
      unfold swKernel; rw [hβ, hγ]; simp [add_sub_add_right_eq_sub]
    have hL : (∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
          S.V w ^ (e.Q + 1)) =
      ∫ w : Space n,
        ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (U y ^ e.P * h ‖y - x₀‖)) / V w) ^ 2 *
          V w ^ (e.Q + 1) := by
      rw [← integral_add_right_eq_self
        (fun w => ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (U y ^ e.P * h ‖y - x₀‖)) / V w) ^ 2 *
          V w ^ (e.Q + 1)) x₀]
      refine integral_congr_ae (hVae.mono fun w hwV => ?_)
      dsimp only at hwV ⊢; rw [hwV]; congr 3
      rw [← integral_add_right_eq_self
        (fun y => swKernel n e.α e.γ e.β (w + x₀) y * (U y ^ e.P * h ‖y - x₀‖)) x₀]
      refine integral_congr_ae (hUae.mono fun y hyU => ?_)
      dsimp only at hyU ⊢; rw [add_sub_cancel_right, hyU, hker_tr]
    have hR : (∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) =
        ∫ y : Space n, h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1) := by
      rw [← integral_add_right_eq_self (fun y => h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1)) x₀]
      refine integral_congr_ae (hUae.mono fun y hy => ?_)
      dsimp only at hy ⊢; rw [add_sub_cancel_right, hy]
    rw [hL, hR]
    exact hres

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

/-- Isolated second-variation quadratic bound on `S.radOp` for a centered normalized extremizer
`(S, F₀, G₀)` (extracted as its own lemma so kernel heartbeats remain small). -/
private lemma centeredExtremizer_cylSecond_le_one {n : ℕ} (e : BareExponents n)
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
    e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1 := by
  have := S.radMu_prob; have := S.radNu_prob
  have := S.radMu_nullSingleton; have := S.radNu_nullSingleton
  have hp1 : 1 < e.p := e.hp
  have hq1 : 1 < e.q := e.hq
  have hp0 : 0 < e.p := e.p_pos
  have hq0 : 0 < e.q := e.q_pos
  have hrow : S.radOp (Riesz.unitFn S.radNu) = Riesz.unitFn S.radMu :=
    Riesz.row_unit S.radLaw S.radOp_represents
  have hEC : E_val⁻¹ * E_val ^ (1 / e.p) * E_val ^ (1 / e.q) = C_val⁻¹ := by
    have hn : (0 : ℝ) < n := by exact_mod_cast e.hn
    have hα_pos : 0 < e.α - e.β - e.γ := by
      have hPQ1 : 1 < e.P * e.Q := sub_pos.mp S.ids.product_pos
      have hpm : 0 < e.p - 1 := sub_pos.mpr hp1
      have hqm : 0 < e.q - 1 := sub_pos.mpr hq1
      have hmul_lt : (e.p - 1) * (e.q - 1) < 1 := by
        unfold BareExponents.P BareExponents.Q at hPQ1
        rw [one_div_mul_one_div, one_lt_div (mul_pos hpm hqm)] at hPQ1
        exact hPQ1
      have hsum_gt : 1 < 1 / e.p + 1 / e.q := by
        rw [one_div_add_one_div hp0.ne' hq0.ne', one_lt_div (mul_pos hp0 hq0)]
        nlinarith only [hmul_lt]
      have hcr : 1 / e.p + 1 / e.q + ((n : ℝ) - e.α + e.β + e.γ) / (n : ℝ) = 2 := e.hcrit
      have hlt1 : ((n : ℝ) - e.α + e.β + e.γ) / (n : ℝ) < 1 := by linarith
      have : (n : ℝ) - e.α + e.β + e.γ < n := (div_lt_one hn).mp hlt1
      linarith
    have hexp_sum : -(1 : ℝ) + 1 / e.p + 1 / e.q = (e.α - e.β - e.γ) / n := by
      have hcr := e.hcrit
      field_simp [hn.ne'] at hcr ⊢
      linarith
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
  refine (PQ_cylSecond_le_one_iff S).mpr ?_
  refine MorseCompactness.second_variation_centered_bound (C := S.radOp) hp1 hq1 hrow ?_
  intro h k B hB hh_cen hk_cen hbh hbk
  let h0 : ℝ → ℝ := (Lp.aestronglyMeasurable h).mk h
  let k0 : ℝ → ℝ := (Lp.aestronglyMeasurable k).mk k
  let h' : ℝ → ℝ := fun r => max (-B) (min B (h0 r))
  let k' : ℝ → ℝ := fun s => max (-B) (min B (k0 s))
  have hh'_m : Measurable h' :=
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable h).measurable_mk)
  have hk'_m : Measurable k' :=
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable k).measurable_mk)
  have hh'_bd : ∀ r, |h' r| ≤ B := fun r =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hk'_bd : ∀ s, |k' s| ≤ B := fun s =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hh_eq : radToLp S hh'_m hh'_bd = h := by
    apply Lp.ext
    have hmk := (Lp.aestronglyMeasurable h).ae_eq_mk
    filter_upwards [radToLp_coeFn S hh'_m hh'_bd, hmk, hbh] with r hr1 hr2 hr3
    rw [hr1]; dsimp only [h', h0]; rw [← hr2]
    rw [min_eq_right (abs_le.mp hr3).2, max_eq_right (abs_le.mp hr3).1]
  have hk_mem : MemLp k' 2 S.radNu :=
    MemLp.of_bound hk'_m.aestronglyMeasurable B
      (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hk'_bd s)
  have hk_eq : hk_mem.toLp k' = k := by
    apply Lp.ext
    have hmk := (Lp.aestronglyMeasurable k).ae_eq_mk
    filter_upwards [MemLp.coeFn_toLp hk_mem, hmk, hbk] with s hs1 hs2 hs3
    rw [hs1]; dsimp only [k', k0]; rw [← hs2]
    rw [min_eq_right (abs_le.mp hs3).2, max_eq_right (abs_le.mp hs3).1]
  have hh'_ae : h' =ᵐ[S.radMu] h := (radToLp_coeFn S hh'_m hh'_bd).symm.trans (by rw [hh_eq])
  have hk'_ae : k' =ᵐ[S.radNu] k := (MemLp.coeFn_toLp hk_mem).symm.trans (by rw [hk_eq])
  have hpull_h : ∀ᵐ x : Space n, (S.pullU h) x = h' ‖x‖ := by
    rw [← hh_eq]; exact pullU_radToLp_ae S hh'_m hh'_bd
  have hpull_k : ∀ᵐ y : Space n, (S.pullV k) y = k' ‖y‖ := by
    have h1 := (volume_ac_probV S).ae_eq (S.pullV_ae k)
    have hmp : MeasurePreserving (norm : Space n → ℝ) S.probV S.radNu := ⟨measurable_norm, rfl⟩
    have h2 := (volume_ac_probV S).ae_eq (hmp.quasiMeasurePreserving.ae_eq_comp hk'_ae.symm)
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  have hh'_cen : (∫ r, h' r ∂S.radMu) = 0 := (integral_congr_ae hh'_ae).trans hh_cen
  have hk'_cen : (∫ s, k' s ∂S.radNu) = 0 := (integral_congr_ae hk'_ae).trans hk_cen
  have hch : (∫ x : Space n, h' ‖x‖ * F₀ x ^ e.p) = 0 := by
    have h1 := (radToLp_integrals_eq S hh'_m hh'_bd).1
    rw [hh_eq] at h1
    have h2 : (∫ x : Space n, h' ‖x‖ * S.U x ^ (e.P + 1)) = 0 :=
      (mul_eq_zero.mp (h1.symm.trans hh_cen)).resolve_left (inv_ne_zero S.mass_pos.ne')
    have h3 : (∫ x : Space n, h' ‖x‖ * S.U x ^ (e.P + 1)) =
        E_val * ∫ x : Space n, h' ‖x‖ * F₀ x ^ e.p := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hU_pow.mono fun x hx => by dsimp only; rw [hx]; ring)
    rw [h3] at h2
    exact (mul_eq_zero.mp h2).resolve_left hE_pos.ne'
  have hck : (∫ y : Space n, k' ‖y‖ * G₀ y ^ e.q) = 0 := by
    have h1 : (∫ s, k s ∂S.radNu) = S.mass⁻¹ * ∫ y : Space n, k' ‖y‖ * S.V y ^ (e.Q + 1) := by
      have hae := S.pullV_ae k
      have hmap : (∫ s, k s ∂S.radNu) = ∫ y, (S.pullV k) y ∂S.probV := by
        rw [integral_congr_ae hae]
        exact MeasureTheory.integral_map measurable_norm.aemeasurable
          (Lp.aestronglyMeasurable k)
      rw [hmap, integral_probV_eq S]
      congr 1
      exact integral_congr_ae (hpull_k.mono fun y hy => by dsimp only; rw [hy])
    have h2 : (∫ y : Space n, k' ‖y‖ * S.V y ^ (e.Q + 1)) = 0 :=
      (mul_eq_zero.mp (h1.symm.trans hk_cen)).resolve_left (inv_ne_zero S.mass_pos.ne')
    have h3 : (∫ y : Space n, k' ‖y‖ * S.V y ^ (e.Q + 1)) =
        E_val * ∫ y : Space n, k' ‖y‖ * G₀ y ^ e.q := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hV_pow.mono fun y hy => by dsimp only; rw [hy]; ring)
    rw [h3] at h2
    exact (mul_eq_zero.mp h2).resolve_left hE_pos.ne'
  have hJ_eq : ⟪h, S.radOp k⟫_ℝ =
      e.toGlobal.pairing (fun x => F₀ x * h' ‖x‖, fun y => G₀ y * k' ‖y‖) /
        e.toGlobal.pairing (F₀, G₀) := by
    have h1 : ⟪h, S.radOp k⟫_ℝ = ∫ x, (S.pullU h) x * (S.fullOp (S.pullV k)) x ∂S.probU := by
      rw [← S.pullU.inner_map_map, S.pullU_radOp, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x => by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [h1, integral_probU_eq S, hmass_eq, hpair_eq]
    have hint_eq : (∫ x : Space n,
          (S.pullU h) x * (S.fullOp (S.pullV k)) x * S.U x ^ (e.P + 1)) =
        E_val ^ (1 / e.p) * E_val ^ (1 / e.q) *
          e.toGlobal.pairing (fun x => F₀ x * h' ‖x‖, fun y => G₀ y * k' ‖y‖) := by
      unfold Exponents.pairing
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have := S.neZero
      filter_upwards [hpull_h, fullOp_bare_ae S (S.pullV k), hF_scale,
        (volume : Measure (Space n)).ae_ne 0] with x hxh hfx hFs hx0
      have hUpos : 0 < S.U x := S.regU.pos x hx0
      rw [hxh, hfx, rpow_add_one hUpos.ne']
      have hinner : (∫ y : Space n,
            swKernel n e.α e.β e.γ x y * (S.V y ^ e.Q * (S.pullV k) y)) =
          E_val ^ (1 / e.q) * e.toGlobal.potential e.β e.γ (fun y => G₀ y * k' ‖y‖) x := by
        rw [← integral_swKernel_mul_eq_potential, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hpull_k, hG_scale] with y hyk hGs
        rw [hyk, hGs]; ring
      rw [hinner, hFs]
      simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ]
      field_simp [hUpos.ne']
    rw [hint_eq, ← mul_assoc, ← mul_assoc, hEC, div_eq_inv_mul]
  have hRHS_p : ∀ ε : ℝ, (∫ r, (1 + ε * h' r) ^ e.p ∂S.radMu) =
      ∫ x : Space n, (1 + ε * h' ‖x‖) ^ e.p * F₀ x ^ e.p := fun ε => by
    have hm1 : Measurable (fun r : ℝ => (1 + ε * h' r) ^ e.p) :=
      (measurable_const.add (measurable_const.mul hh'_m)).pow_const _
    have hmap : (∫ r, (1 + ε * h' r) ^ e.p ∂S.radMu) =
        ∫ x : Space n, (1 + ε * h' ‖x‖) ^ e.p ∂S.probU :=
      MeasureTheory.integral_map measurable_norm.aemeasurable hm1.aestronglyMeasurable
    rw [hmap, integral_probU_eq S, hmass_eq, ← integral_const_mul]
    refine integral_congr_ae (hU_pow.mono fun x hx => ?_)
    dsimp only; rw [hx]; field_simp [hE_pos.ne']
  have hRHS_q : ∀ ε : ℝ, (∫ s, (1 + ε * k' s) ^ e.q ∂S.radNu) =
      ∫ y : Space n, (1 + ε * k' ‖y‖) ^ e.q * G₀ y ^ e.q := fun ε => by
    have hm2 : Measurable (fun s : ℝ => (1 + ε * k' s) ^ e.q) :=
      (measurable_const.add (measurable_const.mul hk'_m)).pow_const _
    have hmap : (∫ s, (1 + ε * k' s) ^ e.q ∂S.radNu) =
        ∫ y : Space n, (1 + ε * k' ‖y‖) ^ e.q ∂S.probV :=
      MeasureTheory.integral_map measurable_norm.aemeasurable hm2.aestronglyMeasurable
    rw [hmap, integral_probV_eq S, hmass_eq, ← integral_const_mul]
    refine integral_congr_ae (hV_pow.mono fun y hy => ?_)
    dsimp only; rw [hy]; field_simp [hE_pos.ne']
  have hsv := MorseCompactness.second_variation_bounded (μ := S.radMu) (ν := S.radNu)
    hp1 hq1 hB hh'_m.aestronglyMeasurable hk'_m.aestronglyMeasurable
    (ae_of_all _ hh'_bd) (ae_of_all _ hk'_bd) hh'_cen hk'_cen (Jhk := ⟪h, S.radOp k⟫_ℝ)
    (fun ε hε hεB => by
      rw [hJ_eq, hRHS_p ε, hRHS_q ε]
      exact MorseCompactness.extremal_multiplicative_variation e.toGlobal hext₀
        (hpair_eq.symm ▸ hC_pos) (hpair_eq.symm ▸ hEL_pair.1) (hpair_eq.symm ▸ hEL_pair.2)
        hbilin hadj hB
        (hh'_m.comp measurable_norm).aestronglyMeasurable
        (hk'_m.comp measurable_norm).aestronglyMeasurable
        (ae_of_all _ fun x => hh'_bd ‖x‖) (ae_of_all _ fun y => hk'_bd ‖y‖)
        hch hck ε hε hεB)
  have hh_sq : (∫ r, h' r ^ 2 ∂S.radMu) = ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hh'_ae.mono fun r hr => by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hr, sq])
  have hk_sq : (∫ s, k' s ^ 2 ∂S.radNu) = ‖k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hk'_ae.mono fun s hs => by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hs, sq])
  rwa [hh_sq, hk_sq] at hsv

/-- **Unconditional centered extremizer & Morse-1 saturation for ALL `0 < e.α < n`**
(covers BOTH low order `e.α ≤ 2` AND high order `2 ≤ e.α < n`, weighted and unweighted!). -/
private lemma centeredExtremizer_morse_one {n : ℕ} (e : BareExponents n) :
    ∃ (S : CenteredSolution e.toGlobal) (F₀ G₀ : Space n → ℝ),
      IsBarePotentialSystem e S.U S.V ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e S.U S.V F₀ G₀ ∧
      RadialMorseTest e S.U S.V ∧
      e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  obtain ⟨F_raw, G_raw, hFG_raw, _, _⟩ := (bare_stein_weiss_bound_and_lieb_existence e).2.2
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
  have hsys_S : IsBarePotentialSystem e S.U S.V := by
    rw [isBarePotentialSystem_iff_global_solves]
    have hsol_tr : e.toGlobal.solves (fun x => E_val ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1),
        fun y => E_val ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1)) := by
      have hsol_raw' : e.toGlobal.solves (fun x => E_val ^ (1 / (e.P + 1)) * F_raw x ^ (e.p - 1),
          fun y => E_val ^ (1 / (e.Q + 1)) * G_raw y ^ (e.q - 1)) := hsol_raw
      by_cases hw : 0 < e.β + e.γ
      · have hx : x₁ = 0 := hx₁w hw
        subst hx; simpa only [F₀, G₀, add_zero] using hsol_raw'
      · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
        have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
        exact BareBridge.solves_translate_unweighted e.toGlobal hβ hγ hsol_raw' x₁
    exact BareBridge.solves_congr_ae e.toGlobal hsol_tr hU_ae hV_ae
  have hnorm_S : IsCenteredNormalization e S.U S.V F₀ G₀ := by
    refine ⟨fun x y hxy => ⟨S.physU.2.1.1 hxy, S.physV.2.1.1 hxy⟩, ?_⟩
    have hm : (∫ x : Space n, S.U x ^ (e.P + 1)) = E_val := by
      rw [← mass_eq_integral S]; exact hmass_eq
    filter_upwards [hF₀_inv, hG₀_inv] with x hx1 hx2
    rw [hm]
    exact ⟨hx1, hx2⟩
  have hsec_le : e.toGlobal.P * e.toGlobal.Q * S.cylSecond ≤ 1 :=
    centeredExtremizer_cylSecond_le_one e S hFG₀ hext₀ hC_pos hE_pos rfl hmass_eq hpair_eq
      hF₀_inv hG₀_inv hU_pow hV_pow
  have hsec_eq : e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 :=
    le_antisymm hsec_le (one_le_PQ_cylSecond S)
  exact ⟨S, F₀, G₀, hsys_S, hFG₀, hnorm_S, radialMorse_of_cylSecond_le_one S hsec_le, hsec_eq⟩

/-- **High-order (`2 ≤ e.α`) bare radial spectral gap on `{1, ψ}ᗮ`:**
for any `S : CenteredSolution e.toGlobal` with `2 ≤ e.α` and `e.P * e.Q * S.cylSecond = 1`,
constructs `b := e.P * e.Q * S.cylThird hα2 < 1` and the explicit bounded measurable radial
dilation mode `ψ(r) = if r ≤ 0 then 0 else deriv S.uLog (log r) / S.uLog (log r)` saturating
the Morse threshold and separating every bounded measurable test `h ⊥ {1, ψ}` below `b < 1`. -/
private lemma high_order_radial_gap_of_centered {n : ℕ} {e : BareExponents n}
    (hα2 : 2 ≤ e.α) (S : CenteredSolution e.toGlobal)
    (hm : e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1) :
    ∃ (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) ∧
      (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * S.U y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : EuclideanSpace ℝ (Fin n),
          ((∫ y, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * ψ ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1)) =
        ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * S.U y ^ (e.P + 1) ∧
      ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * S.U y ^ (e.P + 1)) = 0 →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * S.U y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
              S.V w ^ (e.Q + 1)) ≤
          b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have := S.radMu_prob; have := S.radNu_prob
  have hPQ_pos : 0 < e.toGlobal.P * e.toGlobal.Q := mul_pos S.ids.P_pos S.ids.Q_pos
  have hne : e.toGlobal.P * e.toGlobal.Q ≠ 1 := (sub_pos.mp S.ids.product_pos).ne'
  have hgap3 : e.toGlobal.P * e.toGlobal.Q * S.cylThird hα2 < 1 :=
    ((high_order_transfer e.toGlobal hα2 S).2.2.2.2.2.2.2.2 hm).1
  obtain ⟨⟨Lu, hLu, hbu⟩, _⟩ := S.logBound
  let ψ : ℝ → ℝ := fun r => if r ≤ 0 then 0 else deriv S.uLog (Real.log r) / S.uLog (Real.log r)
  have hψ_meas : Measurable ψ := by
    have hdu : Measurable (deriv S.uLog) := (S.uLog_contDiff.continuous_deriv le_rfl).measurable
    have hu : Measurable S.uLog := S.uLog_contDiff.continuous.measurable
    exact Measurable.ite measurableSet_Iic measurable_const
      ((hdu.comp Real.measurable_log).div (hu.comp Real.measurable_log))
  have hψ_bd : ∀ r, |ψ r| ≤ Lu := fun r => by
    dsimp only [ψ]
    split_ifs with hr
    · simpa using hLu
    · rw [abs_div, abs_of_pos (S.uLog_pos _), div_le_iff₀ (S.uLog_pos _)]
      exact hbu _
  -- Identify `radToLp S hψ_meas hψ_bd` with `S.radDilation`
  have hψ_eq_rad : radToLp S hψ_meas hψ_bd = S.radDilation := by
    apply S.expIsoU.injective
    have hRHS : S.expIsoU S.radDilation = S.cylDilation := by
      unfold CenteredSolution.radDilation; exact S.expIsoU.apply_symm_apply _
    rw [hRHS]
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (radToLp S hψ_meas hψ_bd) S.mp_expU
    have h2 := S.mp_expU.quasiMeasurePreserving.ae_eq_comp (radToLp_coeFn S hψ_meas hψ_bd)
    filter_upwards [h1, h2, S.cylDilation_spec.2.1] with t ht1 ht2 htd
    dsimp only [Function.comp_def] at ht2
    change ((Lp.compMeasurePreserving Real.exp S.mp_expU) (radToLp S hψ_meas hψ_bd)) t = S.cylDilation t
    rw [ht1, Function.comp_apply, ht2, htd]
    dsimp only [ψ]
    simp only [not_le.mpr (Real.exp_pos t), ↓reduceIte, Real.log_exp]
  -- Centeredness of `S.cylDilation` and `S.radDilation`
  have hcyl_cen : Riesz.Centered S.cylDilation := by
    have he := S.cylDilation_spec.2.2
    have hnn : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 ≤ S.cylKernel t s :=
      .of_forall fun t => .of_forall (S.cylKernel_nonneg t)
    have eq := congrArg (fun u => ⟪u, Riesz.unitFn S.cylMu⟫_ℝ) he
    have col := Riesz.col_unit S.cylLaw S.cylKernel_meas hnn S.cylOp_represents
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit S.cylLaw S.cylOp_represents,
      Riesz.unit_inner] at eq
    exact (mul_eq_zero.mp (show (e.toGlobal.P * e.toGlobal.Q - 1) *
      (∫ t, S.cylDilation t ∂S.cylMu) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hne)
  have hrad_cen : Riesz.Centered S.radDilation :=
    (expIsoU_centered_iff S S.radDilation).mp (by
      simpa [CenteredSolution.radDilation] using hcyl_cen)
  -- Show `Riesz.Dop S.cylMu S.cylDilation = c • S.cylPrincipal hα2` for some `c ≠ 0`
  let v := S.cylPrincipal hα2
  have hv_norm : ‖v‖ = 1 := (S.cylPrincipal_exists hα2).choose_spec.1
  have hv_top : ‖(S.cylT†) v‖ = ‖S.cylT‖ := (S.cylPrincipal_exists hα2).choose_spec.2.2.1
  have hv_below : ∀ u : Riesz.L2 S.cylMu, ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → ‖(S.cylT†) u‖ < ‖S.cylT‖ :=
    (S.cylPrincipal_exists hα2).choose_spec.2.2.2
  have ht_pos : 0 < ‖S.cylT‖ := Riesz.norm_positive S.cylT_represents (S.cylHardy_positive hα2)
  have hv_gram : S.cylT ((S.cylT†) v) = S.cylSecond • v :=
    Riesz.gram_top ht_pos hv_norm hv_top
  let xD := Riesz.Dop S.cylMu S.cylDilation
  have hxD_ne : xD ≠ 0 := fun h =>
    S.cylDilation_spec.1 (by dsimp only [xD] at h; rw [← Riesz.Dop_inverse hcyl_cen, h, map_zero])
  have hright_D : Riesz.Centered ((S.cylOp†) S.cylDilation) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
      Riesz.row_unit S.cylLaw S.cylOp_represents, Riesz.unit_inner]
    exact hcyl_cen
  have hxD_eq : xD = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) xD) := by
    simp only [xD, CenteredSolution.cylT, Riesz.conjugate, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      Riesz.Dop_inverse hcyl_cen, Riesz.Dop_inverse hright_D]
    exact (congrArg (Riesz.Dop S.cylMu) S.cylDilation_spec.2.2).trans (map_smul _ _ _)
  have hv_eq : v = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) v) := by
    rw [hv_gram, smul_smul, hm, one_smul]
  have hxD_prop : xD = ⟪xD, v⟫_ℝ • v := by
    let w := xD - ⟪xD, v⟫_ℝ • v
    have hw_orth : ⟪w, v⟫_ℝ = 0 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        mul_one, sub_self]
    have hw_eq : w = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) w) := by
      dsimp only [w]
      rw [map_sub, map_sub, map_smul, map_smul, smul_sub, smul_comm (e.toGlobal.P * e.toGlobal.Q)]
      rw [← hxD_eq, ← hv_eq]
    by_contra hne_prop
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne_prop
    let u := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hu_orth : ⟪u, v⟫_ℝ = 0 := by
      dsimp only [u]; rw [real_inner_smul_left, hw_orth, mul_zero]
    have hu_eq : u = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) u) := by
      calc u = ‖w‖⁻¹ • ((e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) w)) :=
              congrArg (‖w‖⁻¹ • ·) hw_eq
        _ = (e.toGlobal.P * e.toGlobal.Q) • (‖w‖⁻¹ • S.cylT ((S.cylT†) w)) :=
              smul_comm ‖w‖⁻¹ (e.toGlobal.P * e.toGlobal.Q) _
        _ = (e.toGlobal.P * e.toGlobal.Q) • S.cylT ((S.cylT†) u) := by
              rw [← map_smul S.cylT, ← map_smul (S.cylT†)]
    have hu_en : 1 = e.toGlobal.P * e.toGlobal.Q * ‖(S.cylT†) u‖ ^ 2 := by
      have heq := congrArg (fun y => ⟪y, u⟫_ℝ) hu_eq
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, real_inner_smul_left,
        ← ContinuousLinearMap.adjoint_inner_right S.cylT, real_inner_self_eq_norm_sq] at heq
      exact heq
    have hlt := pow_lt_pow_left₀ (hv_below u hu_norm hu_orth) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have hlt' : e.toGlobal.P * e.toGlobal.Q * ‖(S.cylT†) u‖ ^ 2 < 1 :=
      (mul_lt_mul_of_pos_left hlt hPQ_pos).trans_eq hm
    linarith
  have hc_ne : ⟪xD, v⟫_ℝ ≠ 0 := fun h0 =>
    hxD_ne (by rw [hxD_prop, h0, zero_smul])
  -- Now assemble all 6 bare radial properties!
  obtain ⟨hψ1, hψ2, hψ3⟩ := radToLp_integrals_eq S hψ_meas hψ_bd
  rw [hψ_eq_rad] at hψ1 hψ2 hψ3
  refine ⟨e.P * e.Q * S.cylThird hα2, ψ, hgap3, hψ_meas, ⟨Lu, hψ_bd⟩, ?_, ?_, ?_, ?_⟩
  · -- `0 < ∫ ψ² U^{P+1}`
    have hnorm_pos : 0 < ‖S.radDilation‖ ^ 2 := pow_pos (norm_pos_iff.mpr S.radDilation_ne_zero) 2
    have hmul := mul_pos S.mass_pos hnorm_pos
    rw [hψ2] at hmul
    rwa [← mul_assoc, mul_inv_cancel₀ S.mass_pos.ne', one_mul] at hmul
  · -- `∫ ψ U^{P+1} = 0`
    exact (mul_eq_zero.mp (hψ1.symm.trans hrad_cen)).resolve_left (inv_ne_zero S.mass_pos.ne')
  · -- Exact threshold saturation by `ψ`
    have hrad_en := congrArg (fun y => ⟪y, S.radDilation⟫_ℝ) S.radDilation_eigen
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right S.radOp,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hrad_en
    have hmul := congrArg (S.mass * ·) hrad_en.symm
    rw [hψ3, hψ2] at hmul
    have hL : S.mass * (e.toGlobal.P * e.toGlobal.Q * (S.mass⁻¹ *
        ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * ψ ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1))) =
        e.P * e.Q * ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * ψ ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1) := by
      simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]
      field_simp [S.mass_pos.ne']
    have hR : S.mass * (S.mass⁻¹ * ∫ y : Space n, ψ ‖y‖ ^ 2 * S.U y ^ (e.P + 1)) =
        ∫ y : Space n, ψ ‖y‖ ^ 2 * S.U y ^ (e.P + 1) := by
      field_simp [S.mass_pos.ne']
    rw [hL, hR] at hmul
    exact hmul
  · -- Strict third-eigenvalue radial gap on `{1, ψ}ᗮ`
    intro h hh_m ⟨Bh, hBh⟩ hcen horth
    obtain ⟨h1, h2, h3⟩ := radToLp_integrals_eq S hh_m hBh
    let hL := radToLp S hh_m hBh
    have hh_cen : Riesz.Centered hL := by
      unfold Riesz.Centered; rw [h1, hcen, mul_zero]
    let h_cyl := S.expIsoU hL
    have hcyl_h : Riesz.Centered h_cyl := (expIsoU_centered_iff S hL).mpr hh_cen
    have hinner_rad : ⟪hL, S.radDilation⟫_ℝ = 0 := by
      rw [← hψ_eq_rad, radToLp_inner_eq S hh_m hBh hψ_meas hψ_bd, horth, mul_zero]
    have hinner_cyl : ⟪h_cyl, S.cylDilation⟫_ℝ = 0 := by
      have hD_eq : S.cylDilation = S.expIsoU S.radDilation := by
        unfold CenteredSolution.radDilation; exact (S.expIsoU.apply_symm_apply _).symm
      rw [hD_eq]
      exact (S.expIsoU.inner_map_map hL S.radDilation).trans hinner_rad
    let u := Riesz.Dop S.cylMu h_cyl
    have hu_orth_xD : ⟪u, xD⟫_ℝ = 0 := by
      dsimp only [u, xD]
      rw [← ContinuousLinearMap.adjoint_inner_right (Riesz.Dop S.cylMu) h_cyl
        (Riesz.Dop S.cylMu S.cylDilation), Riesz.Dop_inverse hcyl_cen]
      exact hinner_cyl
    have hu_orth_v : ⟪u, v⟫_ℝ = 0 := by
      rw [hxD_prop, real_inner_smul_right] at hu_orth_xD
      exact (mul_eq_zero.mp hu_orth_xD).resolve_left hc_ne
    let Bop := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L S.cylT
    let uz : (ℝ ∙ v)ᗮ := ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hu_orth_v⟩
    have htr := Riesz.transfer_norm S.cylLaw S.cylOp_represents hcyl_h
    have hnw : ‖u‖ = ‖hL‖ := by
      have := (Riesz.lift_centered u).2
      rw [Riesz.Dop_inverse hcyl_h] at this
      exact this.symm.trans (S.expIsoU.norm_map hL)
    have hbound : ‖(S.radOp†) hL‖ ≤ ‖Bop‖ * ‖hL‖ := by
      calc ‖(S.radOp†) hL‖ = ‖(S.cylOp†) h_cyl‖ := (cylOp_adj_expIsoU_norm S hL).symm
        _ = ‖(S.cylT†) u‖ := htr.symm
        _ = ‖(Bop†) uz‖ := by
            dsimp only [Bop]
            rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
            rfl
        _ ≤ ‖Bop†‖ * ‖uz‖ := (Bop†).le_opNorm uz
        _ = ‖Bop‖ * ‖hL‖ := by
            rw [LinearIsometryEquiv.norm_map]; exact congrArg (‖Bop‖ * ·) hnw
    have hsq : ‖(S.radOp†) hL‖ ^ 2 ≤ S.cylThird hα2 * ‖hL‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      simpa only [mul_pow, CenteredSolution.cylThird, Bop, v] using this
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hPQ_pos.le) S.mass_pos.le
    rw [h3, h2] at hmul
    have hL_simp : S.mass * (e.toGlobal.P * e.toGlobal.Q * (S.mass⁻¹ *
        ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1))) =
        e.P * e.Q * ∫ w : Space n,
          ((∫ y : Space n, swKernel n e.α e.γ e.β w y * (S.U y ^ e.P * h ‖y‖)) / S.V w) ^ 2 *
            S.V w ^ (e.Q + 1) := by
      simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]
      field_simp [S.mass_pos.ne']
    have hR_simp : S.mass * (e.toGlobal.P * e.toGlobal.Q * (S.cylThird hα2 *
        (S.mass⁻¹ * ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1)))) =
        (e.P * e.Q * S.cylThird hα2) * ∫ y : Space n, h ‖y‖ ^ 2 * S.U y ^ (e.P + 1) := by
      simp only [BareExponents.toGlobal_P, BareExponents.toGlobal_Q]
      field_simp [S.mass_pos.ne']
    rw [hL_simp, hR_simp] at hmul
    exact hmul

/-- Unified weighted kernel dimension `Module.finrank ℝ S.linKer = 1` for **ALL `0 < e.α < n`**
(combining `weighted_nondegeneracy_concrete` for `e.α ≤ 2` and `weighted_nondegeneracy_high_order`
for `2 ≤ e.α`). -/
private lemma linKer_finrank_weighted_all {n : ℕ} {e : BareExponents n}
    (hw : 0 < e.β + e.γ) (S : CenteredSolution e.toGlobal)
    (hm : e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1) :
    Module.finrank ℝ S.linKer = 1 := by
  rcases le_total e.α 2 with hα | hα2
  · have hm' : e.toGlobal.P * e.toGlobal.Q * (S.radialData hα).second = 1 := by
      rw [← cylSecond_eq_radialData_second hα S]; exact hm
    exact (weighted_nondegeneracy_concrete e.toGlobal hw hα S hm').2.2
  · exact (weighted_nondegeneracy_high_order e.toGlobal hw hα2 S hm).2.2

/-- Unified unweighted kernel dimension `Module.finrank ℝ S.linKer = n + 1` for **ALL `0 < e.α < n`**
(combining `hls_nondegeneracy_concrete` for `e.α ≤ 2` and `hls_nondegeneracy_high_order`
for `2 ≤ e.α`). -/
private lemma linKer_finrank_unweighted_all {n : ℕ} {e : BareExponents n}
    (hβ : e.β = 0) (hγ : e.γ = 0) (S : CenteredSolution e.toGlobal)
    (hm : e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1) :
    Module.finrank ℝ S.linKer = n + 1 := by
  rcases le_total e.α 2 with hα | hα2
  · have hm' : e.toGlobal.P * e.toGlobal.Q * (S.radialData hα).second = 1 := by
      rw [← cylSecond_eq_radialData_second hα S]; exact hm
    exact (hls_nondegeneracy_concrete e.toGlobal hβ hγ hα S hm').2.2
  · exact (hls_nondegeneracy_high_order e.toGlobal hβ hγ hα2 S hm).2.2

end RadialMorseAndHighOrder

/-! ## Section 4: Pure-Bare Non-Radial Kernel Dimension & High-Order `2 ≤ α < n` Theorems -/

section BareKernelAndHighOrderTheorems

/-- **Bare Theorem 2 (Weighted Full Non-Radial Linearized Kernel Dimension `= 1`,
ALL `n ≥ 1`, ALL `0 < e.α < n`, ALL weighted `0 < e.β + e.γ`, including sublinear `min P Q < 1`):**
1. There exists a centered normalized extremizer `(U₀, V₀, F₀, G₀)` satisfying `RadialMorseTest`
   whose full non-radial coupled linearized kernel `K ⊆ L²(μ_{U₀}) × L²(μ_{V₀})` has
   `Module.finrank ℝ K = 1`.
2. For **every** positive finite-energy solution `(U, V)` of the critical Stein–Weiss system
   satisfying `RadialMorseTest e U V`, its full non-radial coupled linearized kernel
   `K ⊆ L²(μ_U) × L²(μ_V)` satisfies `Module.finrank ℝ K = 1`. -/
theorem bare_theorem_2_weighted_full_kernel_dim_one {n : ℕ} (e : BareExponents n)
    (hw : IsWeighted e) :
    (∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U₀ x ^ (e.P + 1)
      let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1))
      let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
        (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * p.2 y)) / U₀ x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U₀ x ^ e.P * p.1 x)) / V₀ y)) ∧
        Module.finrank ℝ K = 1) ∧
    (∀ U V : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
      let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
      let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
        (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
        Module.finrank ℝ K = 1) := by
  constructor
  · obtain ⟨S, F₀, G₀, hsys, hext, hnorm, hmorse, hcyl⟩ := centeredExtremizer_morse_one e
    obtain ⟨K, hK_mem, hK_dim⟩ := coupledKer_of_centered S
    exact ⟨S.U, S.V, F₀, G₀, hsys, hext, hnorm, hmorse, K, hK_mem,
      hK_dim.trans (linKer_finrank_weighted_all hw S hcyl)⟩
  · intro U V hsys hmorse
    obtain ⟨x₁, S, hx₁w, hUae, hVae, hcyl⟩ := centeredSolution_of_radialMorse e hsys hmorse
    have hx₁ : x₁ = 0 := hx₁w hw
    subst hx₁
    have hU : U =ᵐ[volume] S.U := by simpa using hUae
    have hV : V =ᵐ[volume] S.V := by simpa using hVae
    obtain ⟨K, hK_mem, hK_dim⟩ := coupledKer_of_centered S
    exact coupledKer_congr_ae hU hV ⟨K, hK_mem, hK_dim.trans (linKer_finrank_weighted_all hw S hcyl)⟩

/-- **Bare Theorem 2 (Unweighted HLS Full Non-Radial Linearized Kernel Dimension `= n + 1`,
ALL `n ≥ 1`, ALL `0 < e.α < n`, ALL unweighted `e.β = e.γ = 0`, including sublinear `min P Q < 1`):**
1. There exists a centered normalized extremizer `(U₀, V₀, F₀, G₀)` satisfying `RadialMorseTest`
   whose full non-radial coupled linearized kernel `K ⊆ L²(μ_{U₀}) × L²(μ_{V₀})` has
   `Module.finrank ℝ K = n + 1` (spanned by the radial dilation mode and the `n` translation modes).
2. For **every** positive finite-energy solution `(U, V)` of the unweighted critical HLS system
   satisfying `RadialMorseTest e U V`, its full non-radial coupled linearized kernel
   `K ⊆ L²(μ_U) × L²(μ_V)` satisfies `Module.finrank ℝ K = n + 1`. -/
theorem bare_theorem_2_unweighted_full_kernel_dim_n_plus_one {n : ℕ} (e : BareExponents n)
    (huw : IsUnweightedSymmetric e) :
    (∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U₀ x ^ (e.P + 1)
      let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1))
      let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
        (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * p.2 y)) / U₀ x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U₀ x ^ e.P * p.1 x)) / V₀ y)) ∧
        Module.finrank ℝ K = n + 1) ∧
    (∀ U V : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
      let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
      let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
        (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
        Module.finrank ℝ K = n + 1) := by
  rcases huw with ⟨hβ, hγ⟩
  constructor
  · obtain ⟨S, F₀, G₀, hsys, hext, hnorm, hmorse, hcyl⟩ := centeredExtremizer_morse_one e
    obtain ⟨K, hK_mem, hK_dim⟩ := coupledKer_of_centered S
    exact ⟨S.U, S.V, F₀, G₀, hsys, hext, hnorm, hmorse, K, hK_mem,
      hK_dim.trans (linKer_finrank_unweighted_all hβ hγ S hcyl)⟩
  · intro U V hsys hmorse
    obtain ⟨x₁, S, _, hUae, hVae, hcyl⟩ := centeredSolution_of_radialMorse e hsys hmorse
    exact coupledKer_translate_unweighted hβ hγ x₁ S hUae hVae
      (linKer_finrank_unweighted_all hβ hγ S hcyl)

/-- **Bare Theorem 2 (High-Order `2 ≤ α < n` Radial Spectral Gap & Full Non-Radial Nondegeneracy,
Weighted & Unweighted, including Sublinear `min P Q < 1`):**
For EVERY admissible `e : BareExponents n` with `2 ≤ e.α`:
1. **Unconditional extremizer witness:** There exists a centered normalized extremizer
   `(U₀, V₀, F₀, G₀)` satisfying `RadialMorseTest`, a strict third-eigenvalue radial gap `b < 1`,
   and a bounded measurable radial dilation mode `ψ` saturating the Morse threshold and separating
   every bounded measurable test `h ⊥ {1, ψ}` below `b`, together with full non-radial coupled
   linearized kernel dimension `if 0 < e.β + e.γ then 1 else n + 1`.
2. **Every solution with `RadialMorseTest`:** For EVERY `(U, V)` satisfying
   `IsBarePotentialSystem e U V` and `RadialMorseTest e U V`, there exists a center `x₀`
   (`0 < e.β + e.γ → x₀ = 0`), a radial representative `(U₀, V₀)` matching `(U (· + x₀), V (· + x₀))`
   a.e., a strict radial spectral gap `b < 1` on `{1, ψ}ᗮ` with bounded measurable saturating
   dilation mode `ψ`, AND the full non-radial coupled linearized kernel `K` on `(U, V)` itself has
   `Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1`. -/
theorem bare_theorem_2_high_order_nondegeneracy {n : ℕ} (e : BareExponents n)
    (hα2 : 2 ≤ e.α) :
    (∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
      (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : EuclideanSpace ℝ (Fin n),
          ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
            V₀ w ^ (e.Q + 1)) =
        ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
      (∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) ≤
          b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
      let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U₀ x ^ (e.P + 1)
      let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U₀ x‖ₑ ^ (e.P + 1))
      let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
        volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V₀ y‖ₑ ^ (e.Q + 1))
      ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
        (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
          (∀ᵐ x : EuclideanSpace ℝ (Fin n),
            p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.β e.γ x y * (V₀ y ^ e.Q * p.2 y)) / U₀ x) ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n),
            p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
              swKernel n e.α e.γ e.β y x * (U₀ x ^ e.P * p.1 x)) / V₀ y)) ∧
        Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1) ∧
    (∀ U V : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (U₀ V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (b : ℝ) (ψ : ℝ → ℝ),
        (0 < e.β + e.γ → x₀ = 0) ∧
        (fun y => U (y + x₀)) =ᵐ[volume] U₀ ∧
        (fun y => V (y + x₀)) =ᵐ[volume] V₀ ∧
        (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
        b < 1 ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q *
          (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) =
          ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        (∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q *
            (∫ w : EuclideanSpace ℝ (Fin n),
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
            b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        let m : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), U x ^ (e.P + 1)
        let μU : Measure (EuclideanSpace ℝ (Fin n)) :=
          volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
        let μV : Measure (EuclideanSpace ℝ (Fin n)) :=
          volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
        ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
          (∀ p : Lp ℝ 2 μU × Lp ℝ 2 μV, p ∈ K ↔
            (∀ᵐ x : EuclideanSpace ℝ (Fin n),
              p.1 x = e.Q * (∫ y : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.β e.γ x y * (V y ^ e.Q * p.2 y)) / U x) ∧
            (∀ᵐ y : EuclideanSpace ℝ (Fin n),
              p.2 y = e.P * (∫ x : EuclideanSpace ℝ (Fin n),
                swKernel n e.α e.γ e.β y x * (U x ^ e.P * p.1 x)) / V y)) ∧
          Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1) := by
  constructor
  · obtain ⟨S, F₀, G₀, hsys, hext, hnorm, hmorse, hcyl⟩ := centeredExtremizer_morse_one e
    obtain ⟨b, ψ, hb, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
      high_order_radial_gap_of_centered hα2 S hcyl
    obtain ⟨K, hK_mem, hK_dim⟩ := coupledKer_of_centered S
    have hdim : Module.finrank ℝ K = if 0 < e.β + e.γ then 1 else n + 1 := by
      rw [hK_dim]
      split_ifs with hw
      · exact (weighted_nondegeneracy_high_order e.toGlobal hw hα2 S hcyl).2.2
      · have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
        have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
        exact (hls_nondegeneracy_high_order e.toGlobal hβ hγ hα2 S hcyl).2.2
    exact ⟨S.U, S.V, F₀, G₀, b, ψ, hb, hsys, hext, hnorm, hmorse,
      hψm, hψb, hψpos, hψcen, hψsat, hgap, K, hK_mem, hdim⟩
  · intro U V hsys hmorse
    obtain ⟨x₀, S, hx₀w, hUae, hVae, hcyl⟩ := centeredSolution_of_radialMorse e hsys hmorse
    obtain ⟨b, ψ, hb, hψm, hψb, hψpos, hψcen, hψsat, hgap⟩ :=
      high_order_radial_gap_of_centered hα2 S hcyl
    refine ⟨x₀, S.U, S.V, b, ψ, hx₀w, hUae, hVae,
      fun x y hxy => ⟨S.physU.2.1.1 hxy, S.physV.2.1.1 hxy⟩,
      hb, hψm, hψb, hψpos, hψcen, hψsat, hgap, ?_⟩
    by_cases hw : 0 < e.β + e.γ
    · simp only [hw, ↓reduceIte]
      have hx0 : x₀ = 0 := hx₀w hw
      subst hx0
      obtain ⟨K, hK_mem, hK_dim⟩ := coupledKer_of_centered S
      exact coupledKer_congr_ae (by simpa using hUae) (by simpa using hVae)
        ⟨K, hK_mem, hK_dim.trans (weighted_nondegeneracy_high_order e.toGlobal hw hα2 S hcyl).2.2⟩
    · simp only [hw, ↓reduceIte]
      have hβ : e.β = 0 := by linarith [e.hβ, e.hγ]
      have hγ : e.γ = 0 := by linarith [e.hβ, e.hγ]
      exact coupledKer_translate_unweighted hβ hγ x₀ S hUae hVae
        (hls_nondegeneracy_high_order e.toGlobal hβ hγ hα2 S hcyl).2.2

end BareKernelAndHighOrderTheorems

end HlsLean.MainUpgrades

