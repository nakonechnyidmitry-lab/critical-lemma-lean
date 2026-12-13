import HlsLean.PureBareDefinitions
import HlsLean.BareDefinitions
import HlsLean.Main
import HlsLean.Foundations.MainUpgrades
import HlsLean.Foundations.BareSurfaceExtras

/-!
# Transport of the public Stein–Weiss theorems

The equivalence and its comparison lemmas are confined to
`HlsLean.PureBareEquiv`. The 36 statements in `HlsLean.PureBare` are
explicitly typed. Only their proofs cross the comparison boundary.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

namespace HlsLean.PureBareEquiv

open HlsLean.PureBare

variable {n : ℕ}

def toBare (e : BareExponents n) : Bare.BareExponents n :=
  ⟨e.hn, e.α, e.p, e.q, e.β, e.γ, e.hα_pos, e.hα_lt, e.hp, e.hq, e.hβ, e.hγ,
    e.hβγ_lt, e.hβ_lt, e.hγ_lt, e.hcrit⟩

def ofBare (e : Bare.BareExponents n) : BareExponents n :=
  ⟨e.hn, e.α, e.p, e.q, e.β, e.γ, e.hα_pos, e.hα_lt, e.hp, e.hq, e.hβ, e.hγ,
    e.hβγ_lt, e.hβ_lt, e.hγ_lt, e.hcrit⟩

@[simp] theorem ofBare_toBare (e : BareExponents n) : ofBare (toBare e) = e := rfl
@[simp] theorem toBare_ofBare (e : Bare.BareExponents n) : toBare (ofBare e) = e := rfl

def bareEquiv (n : ℕ) : BareExponents n ≃ Bare.BareExponents n where
  toFun := toBare
  invFun := ofBare
  left_inv := ofBare_toBare
  right_inv := toBare_ofBare

variable (e : BareExponents n)

theorem swap_eq : toBare e.swap = (toBare e).swap := rfl

theorem swKernel_eq : swKernel = Bare.swKernel := rfl
theorem swKernelENNReal_eq : swKernelENNReal = Bare.swKernelENNReal := rfl
theorem swFunctional_eq : swFunctional = Bare.swFunctional := rfl
theorem swFunctionalENNReal_eq : swFunctionalENNReal = Bare.swFunctionalENNReal := rfl

theorem sharpSWConstant_eq : sharpSWConstant e = Bare.sharpSWConstant (toBare e) := rfl

theorem IsBareExtremal_eq : IsBareExtremal e = Bare.IsBareExtremal (toBare e) := rfl

theorem IsBareEulerLagrange_eq :
    IsBareEulerLagrange e = Bare.IsBareEulerLagrange (toBare e) := rfl

theorem IsBarePotentialSystem_eq :
    IsBarePotentialSystem e = Bare.IsBarePotentialSystem (toBare e) := rfl

theorem SameNormalizedOrbit_eq :
    SameNormalizedOrbit e = Bare.SameNormalizedOrbit (toBare e) := rfl

theorem SamePotentialOrbit_eq :
    SamePotentialOrbit e = Bare.SamePotentialOrbit (toBare e) := rfl

theorem bianchiEgnellDeficit_eq :
    bianchiEgnellDeficit e = Bare.bianchiEgnellDeficit (toBare e) := rfl

theorem bareMazurDistSq_eq : bareMazurDistSq e = Bare.bareMazurDistSq (toBare e) := rfl

theorem bareLpPowerDist_eq : bareLpPowerDist e = Bare.bareLpPowerDist (toBare e) := rfl

theorem RadialMorseTest_eq : RadialMorseTest e = Bare.RadialMorseTest (toBare e) := rfl

theorem IsCenteredNormalization_eq :
    IsCenteredNormalization e = Bare.IsCenteredNormalization (toBare e) := rfl

theorem swFunctionalComplex_eq :
    swFunctionalComplex e = ComplexExt.swFunctionalComplex (toBare e) := rfl

theorem IsBareExtremalReal_eq :
    IsBareExtremalReal e = ComplexExt.IsSignedRealBareExtremal (toBare e) := rfl

theorem IsBareExtremalComplex_eq :
    IsBareExtremalComplex e = ComplexExt.IsComplexBareExtremal (toBare e) := rfl

theorem SameRealOrbit_eq :
    SameRealOrbit e = ComplexExt.SameSignedRealSymmetryOrbit (toBare e) := rfl

theorem SameComplexOrbit_eq :
    SameComplexOrbit e = ComplexExt.SameComplexSymmetryOrbit (toBare e) := rfl

end HlsLean.PureBareEquiv

namespace HlsLean.PureBare

open HlsLean.PureBareEquiv

/-! ## Main -/

theorem theorem_0_stein_weiss_bound_and_lieb_existence {n : ℕ} (e : BareExponents n) :
    (0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤) ∧
    (∀ f g : RF n,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (fun z : X n × X n =>
        f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) ∧
      ‖swFunctional n e.α e.β e.γ f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    (∃ F G : RF n,
      IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G) :=
  HlsLean.Main.theorem_0_stein_weiss_bound_and_lieb_existence (toBare e)

theorem theorem_1_weighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (hw : IsWeighted e) :
    ∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.Main.theorem_1_weighted_hls_uniqueness (toBare e) ho hw

theorem theorem_1_unweighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (huw : IsUnweightedSymmetric e) :
    ∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.Main.theorem_1_unweighted_hls_uniqueness (toBare e) ho huw

theorem theorem_2_nondegeneracy_morse_index (n : ℕ) :
    (∀ (e : BareExponents n), IsLowOrder e →
      ∃ (U₀ V₀ F₀ G₀ : RF n) (b : ℝ) (ψ : ℝ → ℝ),
        b < 1 ∧ IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : X n, ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q * (∫ w : X n,
          ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
            V₀ w ^ (e.Q + 1)) = ∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : X n, h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : X n, h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q * (∫ w : X n,
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) ≤ b * ∫ y : X n, h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
    (∀ (α : ℝ), α < 2 →
      ∃ b < (1 : ℝ), ∀ (e : BareExponents n) (F G : RF n),
        e.α = α → IsUnweightedSymmetric e → IsBareExtremal e F G →
        ∃ (U₀ V₀ F₀ G₀ : RF n) (ψ : ℝ → ℝ),
          IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
          IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
          SameNormalizedOrbit e F₀ G₀ F G ∧ Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
          0 < (∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
          (∫ y : X n, ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
          e.P * e.Q * (∫ w : X n,
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) = ∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
          ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
            (∫ y : X n, h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
            (∫ y : X n, h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
            e.P * e.Q * (∫ w : X n,
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
              b * ∫ y : X n, h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) := by
  obtain ⟨pointwise, uniform⟩ := HlsLean.Main.theorem_2_nondegeneracy_morse_index n
  exact ⟨fun e ho => pointwise (toBare e) ho,
    fun α hα => by
      obtain ⟨b, hb, gap⟩ := uniform α hα
      exact ⟨b, hb, fun e => gap (toBare e)⟩⟩

theorem theorem_3_global_classification {n : ℕ} (e : BareExponents n)
    (hsup : IsSuperlinear e) (ho : IsLowOrder e) :
    ∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      (let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
       IsBarePotentialSystem e (fun x => E ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1))
         (fun y => E ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1))) ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ u₁ v₁ u₂ v₂, IsBareEulerLagrange e u₁ v₁ → IsBareEulerLagrange e u₂ v₂ →
        SameNormalizedOrbit e u₁ v₁ u₂ v₂) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.Main.theorem_3_global_classification (toBare e) hsup ho

theorem theorem_4_bianchi_egnell_stability {n : ℕ} (e : BareExponents n) :
    (∀ f g : RF n,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g F G : RF n,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      IsBareExtremal e F G → (f =ᵐ[volume] F ∨ g =ᵐ[volume] G) →
      c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
      bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g ∧
      c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g) ∧
    (∀ u v : ℕ → RF n,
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
        C' * (2 * (y ^ (e.q / 2) - z ^ (e.q / 2)) ^ 2) < ((2 * |y - z| ^ e.q) ^ (1 / e.q)) ^ s) :=
  HlsLean.Main.theorem_4_bianchi_egnell_stability (toBare e)

theorem theorem_5_small_weight_dichotomy (n : ℕ) (hn : 1 ≤ n) :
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
       ∃! uStar : ℝ, 0 < uStar ∧ ∀ u : ℝ, 0 < u → u ≠ uStar → Q uStar < Q u)) :=
  HlsLean.Main.theorem_5_small_weight_dichotomy n hn

theorem theorem_6_sharp_constant_convexity_hessian {n : ℕ}
    {I : Set ℝ} {E : ℝ → BareExponents n} {v₁ v₂ v₃ v₄ : ℝ} (hi : Convex ℝ I)
    (haff : ∀ t ∈ I, ∀ u ∈ I,
      1 / (E u).p - 1 / (E t).p = (u - t) * v₁ ∧ 1 / (E u).q - 1 / (E t).q = (u - t) * v₂ ∧
      (E u).β - (E t).β = (u - t) * v₃ ∧ (E u).γ - (E t).γ = (u - t) * v₄)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0 ∨ v₃ ≠ 0 ∨ v₄ ≠ 0) :
    StrictConvexOn ℝ I (fun t => Real.log (sharpSWConstant (E t)).toReal) ∧
    (∀ t ∈ interior I, ∃ μ₁ κ : ℝ, 0 < κ ∧
      (∀ c < κ, ∀ᶠ s in 𝓝 (0 : ℝ),
        Real.log (sharpSWConstant (E t)).toReal + s * μ₁ + c / 2 * s ^ 2 ≤
          Real.log (sharpSWConstant (E (t + s))).toReal) ∧
      ((∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => Real.log (sharpSWConstant (E u)).toReal) x) →
        DifferentiableAt ℝ (deriv (fun u => Real.log (sharpSWConstant (E u)).toReal)) t →
        κ ≤ deriv (deriv (fun u => Real.log (sharpSWConstant (E u)).toReal)) t)) :=
  HlsLean.Main.theorem_6_sharp_constant_convexity_hessian (E := fun x => toBare (E x)) hi haff hv

theorem theorem_6b_sharp_constant_smooth_C1 {n : ℕ} {E : ℝ → BareExponents n} {t : ℝ}
    (ho : IsLowOrder (E t)) (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (hsup : ∀ᶠ u in 𝓝 t, IsSuperlinear (E u))
    (hβ : ContDiffAt ℝ 1 (fun u => (E u).β) t) (hγ : ContDiffAt ℝ 1 (fun u => (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).p) t) (hq : ContDiffAt ℝ 1 (fun u => (E u).q) t) :
    ContDiffAt ℝ 1 (fun u => (sharpSWConstant (E u)).toReal) t ∧
    ContDiffAt ℝ 1 (fun u => Real.log (sharpSWConstant (E u)).toReal) t :=
  HlsLean.Main.theorem_6b_sharp_constant_smooth_C1 (E := fun x => toBare (E x)) ho hl hsup hβ hγ hp hq

theorem theorem_7_fractional_lane_emden {n : ℕ} {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n) {U V : RF n}
    (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume) (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    DistributionalSystem α P Q U V ↔ RieszSystem α P Q U V :=
  HlsLean.Main.theorem_7_fractional_lane_emden ha han hp hq crit pu pv hu hv

theorem nonvacuity_witness_lieb_bubble (n : ℕ) (hn : 1 ≤ n) (α : ℝ)
    (hα0 : 0 < α) (hαn : α < n) :
    (∃ e : BareExponents 3, 0 < e.β + e.γ ∧ IsSublinear e ∧ e.α < 2) ∧
    (∃ e : BareExponents 3, IsUnweightedSymmetric e ∧ IsSublinear e ∧ e.α < 2) ∧
    let e := liebDiagonalExponents n hn α hα0 hαn
    let u := liebBubble n α
    (∀ x, 0 < u x) ∧ Continuous u ∧ IsStrictlyRadialDecreasing u ∧
    0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧ eLpNorm u (ENNReal.ofReal e.p) volume < ⊤ ∧
    0 < swFunctional n α 0 0 u u ∧ 0 < sharpSWConstant e := by
  obtain ⟨⟨e, he⟩, ⟨e', he'⟩, hb⟩ := HlsLean.Main.nonvacuity_witness_lieb_bubble n hn α hα0 hαn
  exact ⟨⟨ofBare e, he⟩, ⟨ofBare e', he'⟩, hb⟩

/-! ## MainUpgrades -/

theorem bare_theorem_0_complex {n : ℕ} (e : BareExponents n) :
    ∀ f g : CF n,
      MemLp f (ENNReal.ofReal e.p) volume →
      MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (prodC e f g) (volume.prod volume) ∧
      ‖swFunctionalComplex e f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume :=
  HlsLean.MainUpgrades.bare_theorem_0_complex (toBare e)

theorem bare_theorem_1_complex_uniqueness {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ F₀ G₀ : RF n,
      IsBareExtremal e F₀ G₀ ∧
      IsRadialDecreasing F₀ ∧
      IsRadialDecreasing G₀ ∧
      (∀ᵐ x : X n, 0 < F₀ x) ∧
      (∀ᵐ y : X n, 0 < G₀ y) ∧
      ∀ f g : CF n,
        AEMeasurable f volume →
        AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        ‖swFunctionalComplex e f g‖ₑ = sharpSWConstant e →
        SameComplexOrbit e (fun x => (F₀ x : ℂ)) (fun y => (G₀ y : ℂ)) f g :=
  HlsLean.MainUpgrades.bare_theorem_1_complex_uniqueness (toBare e) ho

theorem bare_theorem_1_signed_real_uniqueness {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    ∃ F₀ G₀ : RF n,
      IsBareExtremal e F₀ G₀ ∧
      IsRadialDecreasing F₀ ∧
      IsRadialDecreasing G₀ ∧
      (∀ᵐ x : X n, 0 < F₀ x) ∧
      (∀ᵐ y : X n, 0 < G₀ y) ∧
      ∀ f g : RF n,
        AEMeasurable f volume →
        AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        ‖swFunctional n e.α e.β e.γ f g‖ₑ = sharpSWConstant e →
        SameRealOrbit e F₀ G₀ f g :=
  HlsLean.MainUpgrades.bare_theorem_1_signed_real_uniqueness (toBare e) ho

theorem bare_theorem_2_weighted_full_kernel_dim_one {n : ℕ} (e : BareExponents n)
    (hw : IsWeighted e) :
    (∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      HasCoupledKernelDim e U₀ V₀ 1) ∧
    (∀ U V : RF n,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      HasCoupledKernelDim e U V 1) :=
  HlsLean.MainUpgrades.bare_theorem_2_weighted_full_kernel_dim_one (toBare e) hw

theorem bare_theorem_2_unweighted_full_kernel_dim_n_plus_one {n : ℕ} (e : BareExponents n)
    (huw : IsUnweightedSymmetric e) :
    (∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      HasCoupledKernelDim e U₀ V₀ (n + 1)) ∧
    (∀ U V : RF n,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      HasCoupledKernelDim e U V (n + 1)) :=
  HlsLean.MainUpgrades.bare_theorem_2_unweighted_full_kernel_dim_n_plus_one (toBare e) huw

theorem bare_theorem_2_high_order_nondegeneracy {n : ℕ} (e : BareExponents n)
    (hα2 : 2 ≤ e.α) :
    (∃ (U₀ V₀ F₀ G₀ : RF n) (b : ℝ) (ψ : ℝ → ℝ),
      b < 1 ∧
      IsBarePotentialSystem e U₀ V₀ ∧
      IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      RadialMorseTest e U₀ V₀ ∧
      Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
      0 < (∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
      (∫ y : X n, ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
      e.P * e.Q *
        (∫ w : X n,
          ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
            V₀ w ^ (e.Q + 1)) =
        ∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
      (∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
        (∫ y : X n, h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        (∫ y : X n, h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
        e.P * e.Q *
          (∫ w : X n,
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) ≤
          b * ∫ y : X n, h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
      HasCoupledKernelDim e U₀ V₀ (if 0 < e.β + e.γ then 1 else n + 1)) ∧
    (∀ U V : RF n,
      IsBarePotentialSystem e U V →
      RadialMorseTest e U V →
      ∃ (x₀ : X n) (U₀ V₀ : RF n)
        (b : ℝ) (ψ : ℝ → ℝ),
        (0 < e.β + e.γ → x₀ = 0) ∧
        (fun y => U (y + x₀)) =ᵐ[volume] U₀ ∧
        (fun y => V (y + x₀)) =ᵐ[volume] V₀ ∧
        (∀ x y : X n, ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
        b < 1 ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : X n, ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q *
          (∫ w : X n,
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) =
          ∫ y : X n, ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        (∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : X n, h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : X n, h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q *
            (∫ w : X n,
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
            b * ∫ y : X n, h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        HasCoupledKernelDim e U V (if 0 < e.β + e.γ then 1 else n + 1)) :=
  HlsLean.MainUpgrades.bare_theorem_2_high_order_nondegeneracy (toBare e) hα2

/-! ## BareExtras -/

variable {n : ℕ}

theorem bare_sharpSWConstant_pos_and_lt_top {n : ℕ} (e : BareExponents n) :
    0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ :=
  HlsLean.BareExtras.bare_sharpSWConstant_pos_and_lt_top (toBare e)

theorem bare_extremal_witness {n : ℕ} (e : BareExponents n) :
    ∃ U V F G : RF n,
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
      IsCenteredNormalization e U V F G ∧ RadialMorseTest e U V ∧
      (∀ᵐ x, 0 < F x ∧ 0 < G x) :=
  HlsLean.BareExtras.bare_extremal_witness (toBare e)

theorem witness_1d_weighted_sublinear :
    ∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 8 / 3 ∧ e.q = 8 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_1d_weighted_sublinear
  exact ⟨ofBare e, he⟩

theorem witness_1d_unweighted :
    ∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsUnweightedSymmetric e ∧ IsSuperlinear e ∧
      e.p = 4 / 3 ∧ e.q = 4 / 3 ∧ e.β = 0 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_1d_unweighted
  exact ⟨ofBare e, he⟩

theorem witness_low_order_weighted_superlinear :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsWeighted e ∧ IsSuperlinear e ∧
      e.p = 12 / 7 ∧ e.q = 12 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 1 / 4 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_low_order_weighted_superlinear
  exact ⟨ofBare e, he⟩

theorem witness_low_order_unweighted_sublinear :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 0 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_low_order_unweighted_sublinear
  exact ⟨ofBare e, he⟩

theorem witness_high_order_weighted :
    ∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsWeighted e ∧
      e.p = 10 / 7 ∧ e.q = 10 / 7 ∧ e.β = 1 / 2 ∧ e.γ = 1 / 2 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_high_order_weighted
  exact ⟨ofBare e, he⟩

theorem witness_high_order_unweighted :
    ∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsUnweightedSymmetric e ∧
      e.p = 5 / 4 ∧ e.q = 5 / 4 ∧ e.β = 0 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_high_order_unweighted
  exact ⟨ofBare e, he⟩

theorem witness_critical_alpha_two_sublinear :
    ∃ e : BareExponents 3, e.α = 2 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 1 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_critical_alpha_two_sublinear
  exact ⟨ofBare e, he⟩

theorem witness_linear_boundary :
    ∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ e.P = 1 ∧ 1 < e.Q ∧
      e.p = 2 ∧ e.q = 6 / 5 ∧ e.β = 0 ∧ e.γ = 0 := by
  obtain ⟨e, he⟩ := HlsLean.BareExtras.witness_linear_boundary
  exact ⟨ofBare e, he⟩

theorem bare_liebBubble_witness (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α) (han : α < n) :
    let e := liebDiagonalExponents n hn α hα han
    let u := liebBubble n α
    (∀ x, 0 < u x) ∧ IsStrictlyRadialDecreasing u ∧
    (0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧ eLpNorm u (ENNReal.ofReal e.p) volume < ⊤) ∧
    (0 < swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x)) (fun x => ENNReal.ofReal (u x)) ∧
      swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x)) (fun x => ENNReal.ofReal (u x)) < ⊤) ∧
    0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ :=
  HlsLean.BareExtras.bare_liebBubble_witness n hn α hα han

theorem bare_theorem_3i_superlinear_classification (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q) :
    ∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) ∧
      (∀ u v u' v', IsBareEulerLagrange e u v → IsBareEulerLagrange e u' v' →
        SameNormalizedOrbit e u v u' v') :=
  HlsLean.BareExtras.bare_theorem_3i_superlinear_classification (toBare e) ho hs

theorem bare_superlinear_radial_morse (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q)
    {U V : RF n} (hu : IsBarePotentialSystem e U V) :
    RadialMorseTest e U V :=
  HlsLean.BareExtras.bare_superlinear_radial_morse (toBare e) ho hs hu

theorem bare_theorem_2_superlinear_nondegeneracy_unconditional (e : BareExponents n)
    (ho : e.α ≤ 2) (hs : 1 ≤ e.P ∧ 1 ≤ e.Q)
    (U V : RF n) (hu : IsBarePotentialSystem e U V) :
    HasCoupledKernelDim e U V (if 0 < e.β + e.γ then 1 else n + 1) :=
  HlsLean.BareExtras.bare_theorem_2_superlinear_nondegeneracy_unconditional (toBare e) ho hs U V hu

theorem bare_theorem_4_power_sharpness_nonnegative (e : BareExponents n) (ho : e.α ≤ 2) :
    let fails := fun s t : ℝ => ∀ c > (0 : ℝ), ∃ f g : RF n,
      UnitNonneg e f g ∧ bianchiEgnellDeficit e f g < c * barePowerDistAt e s t f g
    (∀ s, 0 < s → s < max 2 e.p → fails s (max 2 e.q)) ∧
    (∀ t, 0 < t → t < max 2 e.q → fails (max 2 e.p) t) :=
  HlsLean.BareExtras.bare_theorem_4_power_sharpness_nonnegative (toBare e) ho

theorem bare_theorem_4_power_sharpness_p (e : BareExponents n) (ho : e.α ≤ 2)
    {F G : RF n} (he : IsBareExtremal e F G)
    (θ : ℝ) (hθ : θ < max 2 e.p) (c : ℝ) (hc : 0 < c) :
    ∃ f : RF n, AEMeasurable f volume ∧ (∀ᵐ x, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
      let d := sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
        d = (eLpNorm (f - H) (ENNReal.ofReal e.p) volume).toReal}
      0 < d ∧ 1 - |∫ x, ∫ y, f x * G y * swKernel n e.α e.β e.γ x y| /
        (sharpSWConstant e).toReal < c * d ^ θ :=
  HlsLean.BareExtras.bare_theorem_4_power_sharpness_p (toBare e) ho he θ hθ c hc

theorem bare_theorem_4_power_sharpness_q (e : BareExponents n) (ho : e.α ≤ 2)
    {F G : RF n} (he : IsBareExtremal e F G)
    (θ : ℝ) (hθ : θ < max 2 e.q) (c : ℝ) (hc : 0 < c) :
    ∃ g : RF n, AEMeasurable g volume ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
      let d := sInf {d : ℝ | ∃ H K, IsBareExtremal e H K ∧
        d = (eLpNorm (g - K) (ENNReal.ofReal e.q) volume).toReal}
      0 < d ∧ 1 - |∫ x, ∫ y, F x * g y * swKernel n e.α e.β e.γ x y| /
        (sharpSWConstant e).toReal < c * d ^ θ :=
  HlsLean.BareExtras.bare_theorem_4_power_sharpness_q (toBare e) ho he θ hθ c hc

theorem bare_theorem_4_power_sharpness_no_constants (e : BareExponents n) (ho : e.α ≤ 2) :
    let unit := fun f g : RF n =>
      AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1
    (∀ θ : ℝ, θ < max 2 e.p → ¬ ∃ c > (0 : ℝ), ∀ f g, unit f g →
      c * (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧
        d = (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal}) ^ θ ≤
          bianchiEgnellDeficit e f g) ∧
    (∀ θ : ℝ, θ < max 2 e.q → ¬ ∃ c > (0 : ℝ), ∀ f g, unit f g →
      c * (sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧
        d = (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal}) ^ θ ≤
          bianchiEgnellDeficit e f g) :=
  HlsLean.BareExtras.bare_theorem_4_power_sharpness_no_constants (toBare e) ho

theorem bare_theorem_4_power_sharpness_full (e : BareExponents n) (ho : e.α ≤ 2)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : s < max 2 e.p ∨ t < max 2 e.q)
    (c : ℝ) (hc : 0 < c) :
    ∃ f g : RF n,
      AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
      (bianchiEgnellDeficit e f g < c * barePowerDistAt e s t f g) ∧
      (bianchiEgnellDeficitReal e f g < c * barePowerDistAtReal e s t f g) ∧
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      AEMeasurable u volume ∧ AEMeasurable v volume ∧
      eLpNorm u (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm v (ENNReal.ofReal e.q) volume = 1 ∧
      bianchiEgnellDeficitComplex e u v < c * barePowerDistAtComplex e s t u v :=
  HlsLean.BareExtras.bare_theorem_4_power_sharpness_full (toBare e) ho s t hs ht h c hc

end HlsLean.PureBare
