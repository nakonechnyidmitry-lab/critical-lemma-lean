import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.HighOrderGlobalUniqueness
import HlsLean.Foundations.TwoSlotStability
import HlsLean.Foundations.PowerSharpnessAllOrders
import HlsLean.Foundations.HighOrderTwoSlotStability
import HlsLean.Foundations.Theorem2FullSpectrum
import HlsLean.Foundations.SmallWeightAndStrip
import HlsLean.Foundations.Theorem3iiStripCompletion
import HlsLean.Foundations.SmoothAnalyticHessian
import HlsLean.Foundations.Theorem6IFTCompletion
import HlsLean.Foundations.LocalBianchiEgnell
import HlsLean.Foundations.ConformalAndEndpointLimit

import HlsLean.Foundations.ConformalPureSurface
import HlsLean.Foundations.FunkHeckeLiebCounterexample
import HlsLean.Foundations.ConformalHessianFourSquares
import HlsLean.Foundations.PaperPropositionsPart1
import HlsLean.Foundations.PaperPropositionsPart2
import HlsLean.Foundations.ParityStrengthenings
import HlsLean.Foundations.FinalPolishA
import HlsLean.Foundations.FinalPolishB
import HlsLean.Foundations.PureBareThm5Equiv
import HlsLean.Foundations.Thm5PureGlobalSlope
import HlsLean.Foundations.Thm5PureLocalSlope
import HlsLean.Foundations.Thm5PureAngularRate
import HlsLean.Foundations.Thm5PureConformal
import HlsLean.Foundations.Thm5PurePhysicalLimits
import Batteries.Tactic.Alias

/-!
# Critical HLS and Stein–Weiss inequalities

The numbering follows the paper. The second Lebesgue exponent is `q` here
(`r` in the paper). Throughout, `BareExponents n` includes `0 < α < n`.
The boundary statements use unrestricted real parameters instead.

The public statements use PureBareDefinitions and its small-weight
extension PureBareThm5Defs. Each re-export is a theorem in this module
with the original elaborated type and universe parameters. The audit
also compares the five conformal signatures to the bare formulations
after moving them to the pure dictionary.

Theorem 2(ii) uses approximation numbers indexed from zero. The indices
one and two give the second and third singular values respectively.
Theorem 5 gives the global and local first-order limits, the angular
rate and the conformal dichotomy. The physical limits theorem uses one
normalized pair for every path of positive weights.
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.PureBare
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff

namespace HlsLean.Main

open PureBareCoreEquiv
open private morse_of_orbit from HlsLean.Foundations.BareSurfaceExtras

variable {n : ℕ}

/-- **0.** Both product integrals exist, both sharp bounds use the same
finite positive constant, and a radial decreasing pair attains it. -/
theorem theorem_0_bound_and_existence (e : BareExponents n) :
    (0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤) ∧
    (∀ f g : RF n,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (fun z : X n × X n => f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2)
        (volume.prod volume) ∧
      ‖swFunctional n e.α e.β e.γ f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    (∀ f g : CF n,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (prodC e f g) (volume.prod volume) ∧
      ‖swFunctionalComplex e f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    ∃ F G : RF n, IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G := by
  obtain ⟨hc, hr, he⟩ := theorem_0_stein_weiss_bound_and_lieb_existence e
  exact ⟨hc, hr, bare_theorem_0_complex e, he⟩

/-- **1.** One centered pair for all three scalar classes, with independent
signs or phases. Among solutions the radial index-one test singles out
precisely the potential orbit. This includes both sublinear orientations. -/
theorem theorem_1_global_uniqueness_all_orders (e : BareExponents n) :
    ∃ U₀ V₀ F₀ G₀ : RF n,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V →
        (RadialMorseTest e U V ↔ SamePotentialOrbit e U₀ V₀ U V)) ∧
      (∀ f g, IsBareExtremal e f g → SameNormalizedOrbit e F₀ G₀ f g) ∧
      (∀ f g, IsBareExtremalReal e f g → SameRealOrbit e F₀ G₀ f g) ∧
      (∀ f g, IsBareExtremalComplex e f g →
        SameComplexOrbit e (fun x => (F₀ x : ℂ)) (fun y => (G₀ y : ℂ)) f g) ∧
      (∀ F G, IsBareExtremal e F G →
        IsBarePotentialSystem e (potL e F) (potR e G) ∧
        RadialMorseTest e (potL e F) (potR e G) ∧
        SamePotentialOrbit e U₀ V₀ (potL e F) (potR e G)) := by
  obtain ⟨U, V, F, G, sol, opt, center, test, solutions, orbit⟩ :=
    HighOrderGlobal.bare_theorem_1_all_orders (toBare e)
  refine ⟨U, V, F, G, sol, opt, center, test,
    fun u v h => ⟨solutions u v h, morse_of_orbit (toBare e) sol test⟩, orbit, ?_, ?_, ?_⟩
  · intro f g h
    obtain ⟨ho, s, t, hs, ht, hf, hg⟩ :=
      ComplexExt.real_extremal_sign_rigidity (toBare e) (f := f) (g := g) h
    obtain ⟨ρ, a, hρ, ha, hu, hv⟩ := orbit _ _ ho
    refine ⟨s, t, ρ, a, hs, ht, hρ, ha, ?_, ?_⟩
    · filter_upwards [hf, hu] with x hx hy
      exact hx.trans ((congrArg (s * ·) hy).trans (mul_assoc _ _ _).symm)
    · filter_upwards [hg, hv] with x hx hy
      exact hx.trans ((congrArg (t * ·) hy).trans (mul_assoc _ _ _).symm)
  · intro f g h
    obtain ⟨ho, s, t, hs, ht, hf, hg⟩ :=
      ComplexExt.complex_extremal_phase_rigidity (toBare e) (f := f) (g := g) h
    obtain ⟨ρ, a, hρ, ha, hu, hv⟩ := orbit _ _ ho
    refine ⟨s, t, ρ, a, hs, ht, hρ, ha, ?_, ?_⟩
    · filter_upwards [hf, hu] with x hx hy
      exact hx.trans (by rw [hy, Complex.ofReal_mul, mul_assoc]; rfl)
    · filter_upwards [hg, hv] with x hx hy
      exact hx.trans (by rw [hy, Complex.ofReal_mul, mul_assoc]; rfl)
  · intro f g h
    have hs := (Thm2Spec.bare_optimizer_potentials (toBare e) f g h).2.1
    have hm := Thm2Spec.bare_optimizer_morse (toBare e) f g h
    exact ⟨hs, hm, solutions _ _ hs hm⟩

/-- **1 (S4).** Exact equivalences in all three classes and the potential criterion. -/
alias pure_theorem_1_exact_biimplication := ParityPolish.pure_theorem_1_exact_biimplication

set_option maxHeartbeats 2800000 in
/-- **2(i).** The first three radial levels are attained successive maxima
of the squared adjoint norm. The nonradial conclusions hold for every
solution. For each optimizer we recover its energy and the full kernel.
The last clauses record the uniform low-order gap and the boundary
obstructions used in Remark 1. -/
theorem theorem_2i_full_spectrum_and_kernel (n : ℕ) :
    (∀ e : BareExponents n,
      let acts (U V : RF n) (c : X n) (C : Forward e U V) :=
        (IsWeighted e → c = 0) ∧ RadAt c U ∧ RadAt c V ∧
        IsProbabilityMeasure (law e.P U) ∧ IsProbabilityMeasure (law e.Q V) ∧
        IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
        (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
          C k x = (∫ y, rowL e V k x y) / U x) ∧
        (∀ h : LU e U, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
          (C†) h y = (∫ x, rowR e U h y x) / V y) ∧
        (∀ k : LV e V, RadAt c k → RadAt c (C k)) ∧
        (∀ h : LU e U, RadAt c h → RadAt c ((C†) h))
      let frame (U V : RF n) (c : X n) (C : Forward e U V) (U₀ V₀ : RF n)
          (K : Submodule ℝ (Coupled e U V)) :=
        acts U V c C ∧ (∀ᵐ x, U x = U₀ (x - c)) ∧ (∀ᵐ x, V x = V₀ (x - c)) ∧
        ContDiffOn ℝ 1 U₀ {0}ᶜ ∧ ContDiffOn ℝ 1 V₀ {0}ᶜ ∧
        (∀ x y, ‖x‖ = ‖y‖ → U₀ x = U₀ y ∧ V₀ x = V₀ y) ∧
        (∀ z, z ∈ K ↔ IsMode e C (C†) z)
      let dilates (U V U₀ V₀ : RF n) (K : Submodule ℝ (Coupled e U V))
          (c p : X n) (d : Coupled e U V) :=
        ‖p‖ = 1 ∧ d ≠ 0 ∧ d ∈ K ∧
        let u := fun t : ℝ => Real.exp (e.a * t) * U₀ (Real.exp t • p)
        let v := fun t : ℝ => Real.exp (e.b * t) * V₀ (Real.exp t • p)
        ∀ᵐ x, d.1 x = deriv u (Real.log ‖x - c‖) / u (Real.log ‖x - c‖) ∧
          d.2 x = deriv v (Real.log ‖x - c‖) / v (Real.log ‖x - c‖)
      let translates (U V U₀ V₀ : RF n) (K : Submodule ℝ (Coupled e U V))
          (c : X n) (τ : Fin n → Coupled e U V) :=
        LinearIndependent ℝ τ ∧
        (∀ j, ∀ᵐ x,
          (τ j).1 x = -deriv (fun t : ℝ => U₀ (x - c + t • EuclideanSpace.single j 1)) 0 /
            U₀ (x - c) ∧
          (τ j).2 x = -deriv (fun t : ℝ => V₀ (x - c + t • EuclideanSpace.single j 1)) 0 /
            V₀ (x - c)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range τ)) = n ∧
        (∀ z, z ∈ Submodule.span ℝ (Set.range τ) ↔ z ∈ K ∧ OffRad c z.1 ∧ OffRad c z.2)
      (∀ U V, IsBarePotentialSystem e U V →
        (∃ (c : X n) (C : Forward e U V) (one f : LU e U) (s t : ℝ),
          acts U V c C ∧ ‖C‖ = 1 ∧
          (∀ᵐ x, one x = 1) ∧ (∀ᵐ y, (C†) one y = 1) ∧
          C ((C†) one) = one ∧ ‖one‖ = 1 ∧
          RadAt c one ∧ RadAt c f ∧ ‖f‖ = 1 ∧ ⟪f, one⟫_ℝ = 0 ∧
          ‖(C†) f‖ ^ 2 = s ∧ 0 ≤ t ∧ t < s ∧ s < 1 ∧ 1 ≤ e.P * e.Q * s ∧
          (FromOpt e U V → e.P * e.Q * s = 1) ∧
          (∀ h : LU e U, RadAt c h → ‖h‖ = 1 → ⟪h, one⟫_ℝ = 0 →
            ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h, f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
          C ((C†) f) = s • f ∧
          (∀ h : LU e U, RadAt c h →
            (C ((C†) h) = h ↔ h ∈ Submodule.span ℝ {one}) ∧
            (C ((C†) h) = s • h ↔ h ∈ Submodule.span ℝ {f})) ∧
          (∃ h : LU e U, RadAt c h ∧ ‖h‖ = 1 ∧ ⟪h, one⟫_ℝ = 0 ∧
            ⟪h, f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t ∧ C ((C†) h) = t • h)) ∧
        (IsWeighted e → ∃ (C R : Forward e U V) (θ : ℝ), acts U V 0 C ∧
          IsCompactOperator R ∧
          (∀ k : LV e V, RadAt 0 k → R k = C k) ∧
          (∀ k : LV e V, OffRad 0 k → R k = 0) ∧
          Real.sqrt (e.P * e.Q) * ‖C - R‖ < 1 ∧ θ < 1 ∧
          (∀ h : LU e U, OffRad 0 h → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
          (∀ h : LU e U, ∀ k : LV e V, OffRad 0 h →
            h = e.Q • C k → k = e.P • (C†) h → h = 0 ∧ k = 0)) ∧
        (IsUnweightedSymmetric e →
          ∃ (c : X n) (C : Forward e U V) (U₀ V₀ : RF n)
            (K : Submodule ℝ (Coupled e U V)) (τ : Fin n → Coupled e U V),
            frame U V c C U₀ V₀ K ∧ translates U V U₀ V₀ K c τ)) ∧
      (∀ F G, IsBareExtremal e F G →
        let U := potL e F
        let V := potR e G
        0 < sharpEnergy e ∧ IsBarePotentialSystem e U V ∧
        mass e.P U = sharpEnergy e ∧ mass e.Q V = sharpEnergy e ∧
        (IsWeighted e →
          ∃ (c : X n) (C : Forward e U V) (U₀ V₀ : RF n)
            (K : Submodule ℝ (Coupled e U V)) (d : Coupled e U V) (p : X n),
            frame U V c C U₀ V₀ K ∧ dilates U V U₀ V₀ K c p d ∧
            K = Submodule.span ℝ {d} ∧ Module.finrank ℝ K = 1) ∧
        (IsUnweightedSymmetric e →
          ∃ (c : X n) (C : Forward e U V) (U₀ V₀ : RF n)
            (K : Submodule ℝ (Coupled e U V)) (d : Coupled e U V) (p : X n)
            (τ : Fin n → Coupled e U V),
            frame U V c C U₀ V₀ K ∧ dilates U V U₀ V₀ K c p d ∧
            translates U V U₀ V₀ K c τ ∧
            K = Submodule.span ℝ (insert d (Set.range τ)) ∧ Module.finrank ℝ K = n + 1))) ∧
    (∀ (α : ℝ), α < 2 →
      ∃ b < (1 : ℝ), ∀ (e : BareExponents n) (F G : RF n),
        e.α = α → IsUnweightedSymmetric e → IsBareExtremal e F G →
        ∃ (U₀ V₀ F₀ G₀ : RF n) (ψ : ℝ → ℝ),
          IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
          IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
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
              b * ∫ y : X n, h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
    (∀ α β γ p q : ℝ, 1 ≤ n → 0 < α → α < n → 1 < p → 1 < q → 0 ≤ β → 0 ≤ γ →
      1 / p + 1 / q = 1 + (α - β - γ) / (n : ℝ) →
      let A := (n : ℝ) * (1 - 1 / p) - β
      let B := (n : ℝ) * (1 - 1 / q) - γ
      let δ := α - β - γ
      let S := ⨆ (f : RF n) (g : RF n) (_ : Measurable f) (_ : Measurable g)
          (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
          (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
          (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
      (A ≤ 0 ∨ B ≤ 0 → S = ⊤) ∧
      (δ < 0 → S = ⊤) ∧
      (0 < A → 0 < B → δ = 0 →
        0 < S ∧ S < ⊤ ∧
        (∀ z : X n, ‖z‖ = 1 → S = ∫⁻ y : X n, ‖y‖ₑ ^ (B - n) * ‖z - y‖ₑ ^ (-(n - α))) ∧
        ∀ f g : RF n,
          AEMeasurable f volume → AEMeasurable g volume →
          (∀ᵐ x, 0 ≤ f x) → (∀ᵐ y, 0 ≤ g y) →
          eLpNorm f (ENNReal.ofReal p) volume = 1 → eLpNorm g (ENNReal.ofReal q) volume = 1 →
          swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x))
            (fun y => ENNReal.ofReal (g y)) < S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e acts frame dilates translates
    constructor
    · intro U V hs
      refine ⟨?_, fun hw => Thm2Spec.bare_weighted_nonradial_gap (toBare e) hw U V hs, ?_⟩
      · obtain ⟨c, C, u, f, s, t, ac, hC, hu, hv, hcu, nu, ru, rf, nf, ort,
            val, ht, hts, hs1, ge, iff, rest⟩ :=
          Thm2Spec.bare_radial_spectrum (toBare e) U V hs
        refine ⟨c, C, u, f, s, t, ac, hC, hu, hv, hcu, nu, ru, rf, nf, ort,
          val, ht, hts, hs1, ge, ?_, rest⟩
        rintro ⟨F, G, h, hU, hV⟩
        have sol := (Thm2Spec.bare_optimizer_potentials (toBare e) F G h).2.1
        have hm := Thm2Spec.bare_optimizer_morse (toBare e) F G h
        refine le_antisymm (iff.mp (morse_of_orbit (toBare e) sol hm
          ⟨1, 0, one_pos, fun _ => rfl, ?_, ?_⟩)) ge
        · simp only [Real.one_rpow, one_mul, sub_zero, one_smul]
          exact hU
        · simp only [Real.one_rpow, one_mul, sub_zero, one_smul]
          exact hV
      · intro h
        obtain ⟨c, C, u, v, K, τ, ac, hu, hv, du, dv, rad, ker, tr⟩ :=
          Thm2Spec.bare_unweighted_translation_span (toBare e) h.1 h.2 U V hs
        exact ⟨c, C, u, v, K, τ, ⟨ac, hu, hv, du, dv, rad, ker⟩, tr⟩
    · intro F G ho U V
      obtain ⟨pos, sol, mU, mV⟩ := Thm2Spec.bare_optimizer_potentials (toBare e) F G ho
      refine ⟨pos, sol, mU, mV, ?_, ?_⟩
      · intro h
        obtain ⟨c, C, u, v, K, d, p, _, _, _, ac, hu, hv, du, dv, rad, ker,
            hp, hd, mem, dil, dim⟩ :=
          Thm2Spec.bare_optimizer_weighted_kernel (toBare e) h F G ho
        exact ⟨c, C, u, v, K, d, p, ⟨ac, hu, hv, du, dv, rad, ker⟩, ⟨hp, hd, mem, dil⟩, dim⟩
      · intro h
        obtain ⟨c, C, u, v, K, d, p, τ, _, _, _, ac, hu, hv, du, dv, rad, ker,
            hp, hd, mem, dil, li, der, rank, span, dim⟩ :=
          Thm2Spec.bare_optimizer_unweighted_kernel (toBare e) h.1 h.2 F G ho
        exact ⟨c, C, u, v, K, d, p, τ, ⟨ac, hu, hv, du, dv, rad, ker⟩,
          ⟨hp, hd, mem, dil⟩, ⟨li, der, rank, span⟩, dim⟩
  · intro α ha
    obtain ⟨b, hb, gap⟩ := (theorem_2_nondegeneracy_morse_index n).2 α ha
    refine ⟨b, hb, fun e F G he hw h => ?_⟩
    obtain ⟨U, V, f, g, ψ, sol, opt, cen, _, rest⟩ := gap e F G he hw h
    exact ⟨U, V, f, g, ψ, sol, opt, cen, rest⟩
  · intro α β γ p q hn ha han hp hq hb hg bal A B δ S
    have bad : A ≤ 0 ∨ B ≤ 0 → S = ⊤ :=
      Thm2Spec.bare_boundary_divergence_A_or_B_nonpos n α β γ p q hn ha han hp hq hb hg bal
    refine ⟨bad, ?_, Thm2Spec.bare_boundary_unattained_delta_zero n α β γ p q
      hn ha han hp hq hb hg bal⟩
    intro hd
    by_cases h : A ≤ 0 ∨ B ≤ 0
    · exact bad h
    exact Thm2Spec.bare_boundary_divergence_delta_neg n α β γ p q hn ha han hp hq hb hg bal
      (lt_of_not_ge fun hA => h (.inl hA)) (lt_of_not_ge fun hB => h (.inr hB)) hd

/-! ## 2(ii). Normalized endpoint equation and limits at both ends -/

alias pure_endpoint_mass_identity := ConformalPure.pure_endpoint_mass_identity
alias pure_endpoint_both_edges := ConformalPure.pure_endpoint_both_edges

/-! ## 3. Positive solutions -/

/-- **3(i).** The optimizer potentials classify every solution throughout
the superlinear region and at every order at least two. -/
theorem theorem_3i_classification (e : BareExponents n)
    (regime : (1 ≤ e.P ∧ 1 ≤ e.Q) ∨ 2 ≤ e.α) :
    Classified e := by
  obtain ⟨U, V, F, G, _, opt, sol, all, el, orb⟩ :=
    HighOrderGlobal.bare_theorem_3_classification (toBare e) regime
  refine ⟨F, G, opt, sol, ?_, el, orb⟩
  intro u v h
  have h₁ := (Bare.samePotentialOrbit_iff_global_orbit (toBare e) U V
    (potL e F) (potR e G)).mp (all _ _ sol)
  have h₂ := (Bare.samePotentialOrbit_iff_global_orbit (toBare e) U V u v).mp (all u v h)
  exact (Bare.samePotentialOrbit_iff_global_orbit (toBare e) _ _ u v).mpr
    (BareBridge.orbit_trans _ (BareBridge.orbit_symm _ h₁) h₂)

set_option maxHeartbeats 2100000 in
/-- **3(ii).** The strip width is uniform on each compact order interval.
At fixed order the two energy bounds and compactness hold on any compact
set of exponent pairs in the indicated range. The count uses singular
values strictly above the threshold. The profiles converge in both slots
and the integral operators converge in operator norm. -/
theorem theorem_3ii_strip_and_compactness (n : ℕ) (hn : 1 ≤ n) :
    let lag (α a b z : ℝ) : ℝ :=
      if z = 0 then 0 else
        Real.exp (-a * max z 0 - b * max (-z) 0) *
        ((1 : ℝ) ^ (-((n:ℝ)-α)) *
          ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-α)/2) *
            (ascPochhammer ℝ j).eval (1-α/2)) /
            ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial : ℝ)) *
            (Real.exp (-|z|)/1)^(2*j))
    let G (e : BareExponents n) (t : ℝ) := area n * lag e.α e.b e.a t
    let radial (d : ℝ) (u : C₀(ℝ, ℝ)) (y : X n) :=
      Real.exp (-(d * Real.log ‖y‖)) * u (Real.log ‖y‖)
    let energy (e : BareExponents n) (U : RF n) := mass e.P U
    let normalized (e : BareExponents n) (x : Cyl) :=
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, G e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, G e z * x.1 (t+z) ^ e.P)
    let kernel (e : BareExponents n) (x : Cyl) (s t : ℝ) :=
      x.1 t ^ ((e.P-1)/2) * G e (t-s) * x.2 s ^ ((e.Q-1)/2)
    let hasKernel (T : LogOp) (L : ℝ → ℝ → ℝ) :=
      ∀ f : LogL2, ∀ᵐ s, Integrable (fun t => L s t * f t) ∧ T f s = ∫ t, L s t * f t
    let threshold (e : BareExponents n) := (Real.sqrt (e.P * e.Q))⁻¹
    let σ (T : LogOp) (j : ℕ) : ℝ≥0 :=
      ⨅ R : {R : LogOp // R.rank ≤ j}, ‖T - R.val‖₊
    let radialIndex (e : BareExponents n) (x : Cyl) (m : ℕ) :=
      ∃ T : LogOp, hasKernel T (kernel e x) ∧
        (∀ k < m, threshold e < (σ T k : ℝ)) ∧ (σ T m : ℝ) ≤ threshold e
    let orient (e : BareExponents n) := if e.Q ≤ 1 then e else e.swap
    let centered (e : BareExponents n) (x : Cyl) (U V : RF n) :=
      let d := orient e
      normalized d x ∧ SamePotentialOrbit d (radial d.a x.1) (radial d.b x.2)
        (if e.Q ≤ 1 then U else V) (if e.Q ≤ 1 then V else U)
    let indexAtMost (e : BareExponents n) (F G : RF n) (m : ℕ) :=
      ∃ x : Cyl, centered e x F G ∧ ∃ k ≤ m, radialIndex (orient e) x k
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₂ < min 2 ((n : ℝ) / 2) →
      ∃ ε > 0, ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α ∈ Icc α₁ α₂ →
        1 - ε < min e.P e.Q →
        ∃ U₀ V₀ F₀ G₀ : RF n,
          IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
          IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
          ∀ U V, IsBarePotentialSystem e U V →
            SamePotentialOrbit e U V U₀ V₀ ∧ SamePotentialOrbit e U₀ V₀ U V ∧
            let m := mass e.P U
            let F := fun x => m ^ (-(1 / e.p)) * U x ^ e.P
            let G := fun x => m ^ (-(1 / e.q)) * V x ^ e.Q
            IsBareExtremal e F G ∧ SameNormalizedOrbit e F₀ G₀ F G) ∧
    (∀ α ∈ StripOrder n, ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∃ c > 0, ∃ C > 0, ∀ e : BareExponents n, OnArc α K e → min e.P e.Q ≤ 1 →
        ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
          ∀ x, centered e x U V → ∃ m, radialIndex (orient e) x m ∧ 1 ≤ m ∧
            c * (m : ℝ) ≤ energy e U ∧ energy e U ≤ C * (m : ℝ) ∧
            energy e U = mass e.Q V) ∧
      (∀ (E : ℕ → BareExponents n) (U V : ℕ → RF n) (M : ℕ),
        (∀ i, OnArc α K (E i)) → (∀ i, min (E i).P (E i).Q ≤ 1) →
        (∀ i, IsBarePotentialSystem (E i) (U i) (V i)) →
        (∀ i, indexAtMost (E i) (U i) (V i) M) →
        ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Cyl) (z : Cyl)
            (T : ℕ → LogOp) (A : LogOp) (ρ : ℕ → ℝ) (y : ℕ → X n),
          StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
          Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
          Tendsto (fun i => ((E (φ i)).p,(E (φ i)).q)) atTop (𝓝 (e.p,e.q)) ∧
          (∀ i, 0 < ρ i ∧
            (∀ᵐ w, U (φ i) w = ρ i ^ (E (φ i)).a *
              radial (E (φ i)).a (x i).1 (ρ i • (w-y i))) ∧
            (∀ᵐ w, V (φ i) w = ρ i ^ (E (φ i)).b *
              radial (E (φ i)).b (x i).2 (ρ i • (w-y i)))) ∧
          (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
          Tendsto x atTop (𝓝 z) ∧
          IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
          indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
          Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
          Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
            (𝓝 (∫ w, radial e.b z.2 w ^ (e.Q+1))) ∧
          (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
          hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
          Tendsto T atTop (𝓝 A) ∧
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A)))) := by
  intro lag G radial energy normalized kernel hasKernel threshold σ radialIndex orient
  -- Transport the orientation once, before forming the centered profiles.
  have orientation : orient = fun e =>
      fromBare (if e.Q ≤ 1 then toBare e else (toBare e).swap) := by
    funext e
    dsimp only [orient]
    split <;> rfl
  rw [orientation]
  intro centered indexAtMost
  constructor
  · intro α₁ α₂ h₁ h₂
    obtain ⟨ε, hε, strip⟩ := Thm3iiStrip.bare_theorem_3ii_open_sublinear_strip hn h₁ h₂
    exact ⟨ε, hε, fun e => strip (toBare e)⟩
  · intro α hα K hc
    constructor
    · obtain ⟨c, h, C, hC, bounds⟩ :=
        Thm3iiStrip.bare_theorem_3ii_energy_index (n := n) hα.1 hα.2 hc
      exact ⟨c, h, C, hC, fun e he => bounds (toBare e) he.1.1 he.1.2 he.2⟩
    · intro E U V M he hs sol idx
      obtain ⟨φ, e, data⟩ := Thm3iiStrip.bare_theorem_3ii_varying_compactness
        hα.1 hα.2 hc (fun i => toBare (E i)) U V M
        (fun i => (he i).1.1) (fun i => (he i).1.2) (fun i => (he i).2) hs sol idx
      exact ⟨φ, fromBare e, data⟩

/-- **3(ii) (S2).** Common subsequence with strong convergence in the varying norms. -/
alias pure_theorem_3ii_strong_varying_Lp := ParityPolish.pure_theorem_3ii_strong_varying_Lp

/-- **3(iii).** The distributional fractional Lane–Emden system is
equivalent to the two normalized Riesz equations on the critical hyperbola. -/
theorem theorem_3iii_lane_emden {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n) {U V : RF n}
    (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume) (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    DistributionalSystem α P Q U V ↔ RieszSystem α P Q U V :=
  theorem_7_fractional_lane_emden ha han hp hq crit pu pv hu hv

/-! ## 4. Stability and sharpness -/

/-- **4.** Simultaneous stability with both inputs free. Each infimum
uses a single comparison pair. The coefficient 4 works in all three classes. -/
theorem theorem_4_global_two_slot_all_orders (e : BareExponents n) :
    let stable (A : Type) (unit : A → A → Prop) (D d L : A → A → ℝ) :=
      ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g, unit f g →
        c * d f g ≤ D f g ∧ D f g ≤ 4 * d f g ∧ c' * L f g ≤ D f g
    stable (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
      (bareLpPowerDist e) ∧
    stable (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
      (bareLpPowerDistReal e) ∧
    stable (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
      (bareLpPowerDistComplex e) := by
  intro stable
  have transfer {c K L d D : ℝ} (hc : 0 < c) (hK : 0 < K) (lower : c * d ≤ D)
      (comp : L ≤ K * d) : c / K * L ≤ D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact (mul_le_mul_of_nonneg_left comp hc.le).trans
      (by rw [mul_left_comm, mul_comm D]; exact mul_le_mul_of_nonneg_left lower hK.le)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, k, hc, hk, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg (toBare e)
    refine ⟨c, k, hc, hk, ?_⟩
    rintro f g ⟨hf, hg, pf, pg, nf, ng⟩
    exact h f g hf hg nf ng pf pg
  · obtain ⟨c, _, hc, _, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real (toBare e)
    obtain ⟨K, hk, comp⟩ := PowerUpperAll.bare_lp_le_mazur_real (toBare e)
    refine ⟨c, c / K, hc, div_pos hc hk, ?_⟩
    rintro f g ⟨hf, hg, nf, ng⟩
    obtain ⟨lo, hi, _⟩ := h f g hf.aemeasurable hg.aemeasurable nf ng
    rw [realMazur, show bareLpPowerDistReal e f g =
      barePowerDistAtReal e (max 2 e.p) (max 2 e.q) f g from rfl, realPower]
    refine ⟨lo, hi, transfer hc hk lo ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    exact comp f g hf.aemeasurable hg.aemeasurable nf ng
  · obtain ⟨c, _, hc, _, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex (toBare e)
    obtain ⟨K, hk, comp⟩ := PowerUpperAll.bare_lp_le_mazur_complex (toBare e)
    refine ⟨c, c / K, hc, div_pos hc hk, ?_⟩
    rintro f g ⟨hf, hg, nf, ng⟩
    obtain ⟨lo, hi, _⟩ := h f g hf.aemeasurable hg.aemeasurable nf ng
    rw [complexMazur, show bareLpPowerDistComplex e f g =
      barePowerDistAtComplex e (max 2 e.p) (max 2 e.q) f g from rfl, complexPower]
    exact ⟨lo, hi, transfer hc hk lo (comp f g hf.aemeasurable hg.aemeasurable nf ng)⟩

/-- **4.** Reducing either power with the other fixed fails for every
positive coefficient. One nonnegative witness works in all three classes. -/
theorem theorem_4_power_sharpness_all_orders (e : BareExponents n) :
    let fails (s t : ℝ) := ∀ c > (0 : ℝ), ∃ f g : RF n, UnitNonneg e f g ∧
      bianchiEgnellDeficit e f g < c * barePowerDistAt e s t f g ∧
      bianchiEgnellDeficitReal e f g < c * barePowerDistAtReal e s t f g ∧
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      UnitC e u v ∧ bianchiEgnellDeficitComplex e u v < c * barePowerDistAtComplex e s t u v
    (∀ s, 0 < s → s < max 2 e.p → fails s (max 2 e.q)) ∧
    (∀ t, 0 < t → t < max 2 e.q → fails (max 2 e.p) t) := by
  intro fails
  have cast {p : ℝ} {f : RF n} (h : AEMeasurable f volume)
      (h₁ : eLpNorm f (ENNReal.ofReal p) volume = 1) :
      MemLp (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume = 1 := by
    have hn : eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume = 1 :=
      (eLpNorm_congr_norm_ae (ae_of_all _ fun x => Complex.norm_real (f x))).trans h₁
    exact ⟨⟨(Complex.continuous_ofReal.measurable.comp_aemeasurable h).aestronglyMeasurable,
      hn.trans_lt ENNReal.one_lt_top⟩, hn⟩
  obtain ⟨first, second⟩ := PowerUpperAll.bare_power_sharpness_all_orders_full (toBare e)
  constructor
  · intro s hs hp c hc
    obtain ⟨f, g, h, a, b, d⟩ := first s hs hp c hc
    obtain ⟨mf, nf⟩ := cast h.1 h.2.2.2.2.1
    obtain ⟨mg, ng⟩ := cast h.2.1 h.2.2.2.2.2
    refine ⟨f, g, h, a, ?_, ⟨mf, mg, nf, ng⟩, ?_⟩
    · rw [realPower]
      exact b
    · rw [complexPower]
      exact d
  · intro t ht hq c hc
    obtain ⟨f, g, h, a, b, d⟩ := second t ht hq c hc
    obtain ⟨mf, nf⟩ := cast h.1 h.2.2.2.2.1
    obtain ⟨mg, ng⟩ := cast h.2.1 h.2.2.2.2.2
    refine ⟨f, g, h, a, ?_, ⟨mf, mg, nf, ng⟩, ?_⟩
    · rw [realPower]
      exact b
    · rw [complexPower]
      exact d

open private all_identified cn cr cc realSphere complexSphere
  from HlsLean.Foundations.LocalBianchiEgnell

set_option maxHeartbeats 2600000 in
/-- **4.** All three local constants on the same centered optimizer.
The normal singular value gives the real block. In the complex case
the phase block supplies one more candidate for the minimum. -/
theorem theorem_4_exact_local_constant (e : BareExponents n) :
    let sharp (A : Type) (unit : A → A → Prop) (D d : A → A → ℝ) (L : EReal) (c : ℝ) :=
      0 < c ∧ L = (c : EReal) ∧
        (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f g, unit f g → 0 < d f g → d f g < δ →
          (c - ε) * d f g ≤ D f g) ∧
        (∃ z : ℕ → A × A,
          (∀ j, unit (z j).1 (z j).2 ∧ 0 < d (z j).1 (z j).2) ∧
          Tendsto (fun j => d (z j).1 (z j).2) atTop (𝓝 0) ∧
          Tendsto (fun j => D (z j).1 (z j).2 / d (z j).1 (z j).2) atTop (𝓝 c)) ∧
        Tendsto (fun τ => sInf (stabilityRatios unit D d (Iic τ))) (𝓝[>] 0) (𝓝 (c : EReal))
    let κ := fun p : ℝ => min 1 (p - 1) / p
    let κs := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2 / p + (1 - 1/p) - (-1) * s^(2/p)) / (1 + s)^2) '' Ici 0)
    ∃ U V F G : RF n,
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧ IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (X n),
        μ = law e.P U ∧
        ν = volume.withDensity (fun y => (ENNReal.ofReal (mass e.P U))⁻¹ * ‖V y‖ₑ ^ (e.Q + 1)) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x, C k x = (∫ y, rowL e V k x y) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := Real.sqrt ((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧ C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2 * (e.p - 1) / e.p^2
          let dq := 2 * (e.q - 1) / e.q^2
          let lamR := (dp + dq - Real.sqrt ((dp - dq)^2 + 16 * σ^2 / (e.p^2 * e.q^2))) / 2
          let lamI := (1 - c₀) / 2
          let cN := min (min (κ e.p) (κ e.q)) lamR
          let cR := min (min (κs e.p) (κs e.q)) lamR
          0 < lamR ∧
          sharp (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
            (c_loc e) cN ∧
          sharp (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
            (c_locReal e) cR ∧
          sharp (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
            (c_locComplex e) (min cR lamI) := by
  intro sharp κ κs
  obtain ⟨U, V, F, G, hs, he, hnorm, μ, ν, hm, hμ, hν, C, a, b, K, hC, cmp,
      ha, hb, row, col, bound, ker, dim, hσ, hσc, hc, att, pos, _, eqn, eqr, eqc⟩ :=
    all_identified (toBare e)
  refine ⟨U, V, F, G, hs, he, hnorm, μ, ν, hm.1, hm.2, hμ, hν, C, a, b, K, hC, cmp,
    ha, hb, row, col, bound, ker, dim, ?_⟩
  intro N σ c₀
  refine ⟨hσ, hσc, hc, att, ?_⟩
  intro dp dq lamR lamI cN cR
  have hn : cn (toBare e) = cN := eqn
  have hr : cr (toBare e) = cR := eqr
  have hx : cc (toBare e) = min cR lamI := eqc
  refine ⟨pos, ?_, ?_, ?_⟩
  · rw [← hn]
    obtain ⟨_, p, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_nonneg (toBare e)
    refine localLimit (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
      (cn (toBare e)) (fun z => realSphere (toBare e) z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ y, 0 ≤ z.2 y)
      (fun z => bareMazurDistSq e z.1 z.2) ?_ (fun _ => rfl) p lower seq
    intro z
    constructor
    · rintro ⟨a, b, c, d, f, g⟩
      exact ⟨⟨a, b, f, g⟩, c, d⟩
    · rintro ⟨⟨a, b, f, g⟩, c, d⟩
      exact ⟨a, b, c, d, f, g⟩
  · rw [← hr]
    obtain ⟨_, p, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_real (toBare e)
    refine localLimit (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
      (cr (toBare e)) (realSphere (toBare e)) (fun z =>
        ComplexExt.signedRealMazurDistSq (toBare e) z.1 z.2) ?_
      (fun z => realMazur e z.1 z.2) p lower seq
    intro z
    constructor
    · rintro ⟨f, g, a, b⟩
      exact ⟨f.aemeasurable, g.aemeasurable, a, b⟩
    · rintro ⟨f, g, a, b⟩
      exact ⟨⟨f.aestronglyMeasurable, a.trans_lt ENNReal.one_lt_top⟩,
        ⟨g.aestronglyMeasurable, b.trans_lt ENNReal.one_lt_top⟩, a, b⟩
  · rw [← hx]
    obtain ⟨_, p, _, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_complex (toBare e)
    refine localLimit (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
      (cc (toBare e)) (complexSphere (toBare e)) (fun z =>
        ComplexExt.complexMazurDistSq (toBare e) z.1 z.2) ?_
      (fun z => complexMazur e z.1 z.2) p lower seq
    intro z
    constructor
    · rintro ⟨f, g, a, b⟩
      exact ⟨f.aemeasurable, g.aemeasurable, a, b⟩
    · rintro ⟨f, g, a, b⟩
      exact ⟨⟨f.aestronglyMeasurable, a.trans_lt ENNReal.one_lt_top⟩,
        ⟨g.aestronglyMeasurable, b.trans_lt ENNReal.one_lt_top⟩, a, b⟩

/-- **4.** Physical Funk–Hecke example with local constant 1/8 below the spectral value 7/48. -/
alias pure_lieb_diagonal_n4_alpha3_funk_hecke := FunkHeckeEx.pure_lieb_diagonal_n4_alpha3_funk_hecke

set_option maxHeartbeats 1800000 in
/-- **4.** In each class a single sequence realizes both obstructions to
changing the exponent two. Here δ denotes the squared Mazur distance.
Along this sequence D/d^s tends to zero for s < 2 and to infinity for s > 2. -/
theorem theorem_4_mazur_exponent_two (e : BareExponents n) :
    let optimal (A : Type) (unit : A → A → Prop) (D δ : A → A → ℝ) :=
      ∃ z : ℕ → A × A,
        (∀ j, unit (z j).1 (z j).2 ∧ 0 < δ (z j).1 (z j).2) ∧
        Tendsto (fun j => δ (z j).1 (z j).2) atTop (𝓝 0) ∧
        let ratio (s : ℝ) (j : ℕ) := D (z j).1 (z j).2 / δ (z j).1 (z j).2 ^ (s/2)
        (∀ s < 2, Tendsto (ratio s) atTop (𝓝 0)) ∧
        (∀ s > 2, Tendsto (ratio s) atTop atTop)
    optimal (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) ∧
    optimal (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e) ∧
    optimal (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e) := by
  intro optimal
  have powers {A : Type} (unit : A → A → Prop) (D δ : A → A → ℝ) {c : ℝ} (hc : 0 < c)
      (seq : ∃ z : ℕ → A × A,
        (∀ j, unit (z j).1 (z j).2 ∧ 0 < δ (z j).1 (z j).2) ∧
        Tendsto (fun j => δ (z j).1 (z j).2) atTop (𝓝 0) ∧
        Tendsto (fun j => D (z j).1 (z j).2 / δ (z j).1 (z j).2) atTop (𝓝 c)) :
      optimal A unit D δ := by
    obtain ⟨z, hz, hd, hD⟩ := seq
    refine ⟨z, hz, hd, ?_⟩
    intro ratio
    have factor (s : ℝ) : ratio s = fun j =>
        D (z j).1 (z j).2 / δ (z j).1 (z j).2 * δ (z j).1 (z j).2 ^ (1 - s/2) := by
      funext j
      dsimp only [ratio]
      rw [Real.rpow_sub (hz j).2, Real.rpow_one, ← mul_div_assoc,
        div_mul_cancel₀ _ (hz j).2.ne']
    constructor
    · intro s hs
      rw [factor]
      have h := hd.rpow_const_nhds_zero (show 0 < 1 - s/2 by linarith)
      simpa only [mul_zero] using hD.mul h
    · intro s hs
      rw [factor]
      have hpos : Tendsto (fun j => δ (z j).1 (z j).2) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr (And.intro hd (Eventually.of_forall fun j => mem_Ioi.mpr (hz j).2))
      exact hD.pos_mul_atTop hc ((tendsto_rpow_neg_nhdsGT_zero
        (show 1 - s/2 < 0 by linarith)).comp hpos)
  obtain ⟨U, V, F, G, _, _, _, μ, ν, _, _, _, _, C, a, b, K, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hN, hR, hC⟩ := theorem_4_exact_local_constant e
  exact ⟨powers (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) hN.1 hN.2.2.2.1,
    powers (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e) hR.1 hR.2.2.2.1,
    powers (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e) hC.1 hC.2.2.2.1⟩

/-- **4.** The duality map sends the unit sphere to the dual unit sphere
and intertwines the two Mazur maps, even at a zero of the input. -/
theorem theorem_4_dual_unit_mazur {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {q : ℝ} (hq : 1 < q) (f : X n → E) (hm : AEMeasurable f volume)
    (hu : eLpNorm f (ENNReal.ofReal q) volume = 1) :
    let q' := q / (q - 1)
    let J := fun x => ‖f x‖ ^ (q - 2) • f x
    eLpNorm J (ENNReal.ofReal q') volume = 1 ∧
      ∀ x, ‖J x‖ ^ (q'/2 - 1) • J x = ‖f x‖ ^ (q/2 - 1) • f x :=
  PowerUpperAll.bare_dual_map_unit_mazur hq f hm hu

/-- Both parameterizations of the comparison set have the same costs. -/
private theorem pairInf {A : Type} (opt : A → A → Prop) (cost : A × A → ℝ) :
    sInf {r : ℝ | ∃ z ∈ {z : A × A | opt z.1 z.2}, r = cost z} =
    sInf {r : ℝ | ∃ f g, opt f g ∧ r = cost (f, g)} := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨⟨f, g⟩, h, h'⟩
    exact ⟨f, g, h, h'⟩
  · rintro ⟨f, g, h, h'⟩
    exact ⟨(f, g), h, h'⟩

set_option maxHeartbeats 1800000 in
/-- **4.** Use the original input for an exponent at most two and its
duality map otherwise. Both terms use the same optimizing pair. -/
theorem theorem_4_mixed_quadratic (e : BareExponents n) :
    let mixed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (unit opt : (X n → E) → (X n → E) → Prop) (D : (X n → E) → (X n → E) → ℝ) :=
      let N (p : ℝ) (f : X n → E) := if p ≤ 2 then f else fun x => ‖f x‖ ^ (p - 2) • f x
      let t (p : ℝ) := if p ≤ 2 then p else p / (p - 1)
      let cost (p : ℝ) (f F : X n → E) :=
        (eLpNorm (N p f - N p F) (ENNReal.ofReal (t p)) volume).toReal ^ 2
      ∃ k > (0 : ℝ), ∀ f g, unit f g →
        k * sInf {r : ℝ | ∃ F G, opt F G ∧ r = cost e.p f F + cost e.q g G} ≤ D f g
    mixed ℝ (UnitNonneg e) (IsBareExtremal e) (bianchiEgnellDeficit e) ∧
    mixed ℝ (UnitR e) (IsBareExtremalReal e) (bianchiEgnellDeficitReal e) ∧
    mixed ℂ (UnitC e) (IsBareExtremalComplex e) (bianchiEgnellDeficitComplex e) := by
  intro mixed
  have transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (unit opt : (X n → E) → (X n → E) → Prop) (D : (X n → E) → (X n → E) → ℝ)
      (hex : ∃ F G, opt F G)
      (spheres : ∀ f g, unit f g ∨ opt f g → AEMeasurable f volume ∧ AEMeasurable g volume ∧
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1)
      {c : ℝ} (hc : 0 < c)
      (lower : ∀ f g, unit f g →
        let M (p : ℝ) (x : E) := ‖x‖ ^ (p/2 - 1) • x
        c * sInf {r : ℝ | ∃ F G, opt F G ∧
          r = (∫ x, ‖M e.p (f x) - M e.p (F x)‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (G y)‖ ^ 2)} ≤ D f g) :
      mixed E unit opt D := by
    obtain ⟨C, hC, bound⟩ :=
      PowerUpperAll.bare_mixed_quadratic_transfer (n := n) (E := E) e.p e.q e.hp e.hq
    obtain ⟨F, G, ho⟩ := hex
    refine ⟨c/C, div_pos hc hC, ?_⟩
    intro f g hu
    obtain ⟨mf, mg, nf, ng⟩ := spheres f g (.inl hu)
    have step := (bound f g {z | opt z.1 z.2} ⟨(F, G), ho⟩ mf mg nf ng
      (fun z hz => spheres z.1 z.2 (.inr hz))).2 c (D f g) hc
    rw [pairInf, pairInf] at step
    exact step (lower f g hu)
  obtain ⟨_, _, _, F, G, h, _⟩ := theorem_0_bound_and_existence e
  obtain ⟨hR, hC⟩ := extremal_lifts e h
  obtain ⟨⟨a, _, ha, _, A⟩, ⟨b, _, hb, _, B⟩, ⟨c, _, hc, _, C⟩⟩ :=
    theorem_4_global_two_slot_all_orders e
  refine ⟨transfer (UnitNonneg e) (IsBareExtremal e) _ ⟨F, G, h⟩ ?_ ha ?_,
    transfer (UnitR e) (IsBareExtremalReal e) _ ⟨F, G, hR⟩ ?_ hb ?_,
    transfer (UnitC e) (IsBareExtremalComplex e) _ ⟨_, _, hC⟩ ?_ hc ?_⟩
  · rintro f g (⟨mf, mg, _, _, nf, ng⟩ | ⟨mf, mg, _, _, nf, ng, _⟩) <;> exact ⟨mf, mg, nf, ng⟩
  · intro f g u
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    exact (A f g u).1
  · rintro f g (⟨mf, mg, nf, ng⟩ | ⟨mf, mg, nf, ng, _⟩)
    · exact ⟨mf.aemeasurable, mg.aemeasurable, nf, ng⟩
    · exact ⟨mf, mg, nf, ng⟩
  · intro f g u
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    exact (B f g u).1
  · rintro f g (⟨mf, mg, nf, ng⟩ | ⟨mf, mg, nf, ng, _⟩)
    · exact ⟨mf.aemeasurable, mg.aemeasurable, nf, ng⟩
    · exact ⟨mf, mg, nf, ng⟩
  · exact fun f g u => (C f g u).1

/-- **4.** A quadratic estimate in the dual coordinate of the varying
slot holds exactly above its threshold. A single pair defeats the purely
dual two-slot estimate in all three scalar classes. -/
theorem theorem_4_dual_map (e : BareExponents n) :
    let dual (p : ℝ) (f : RF n) := fun x => ‖f x‖ ^ (p - 2) • f x
    let dualC (p : ℝ) (f : CF n) := fun x => ‖f x‖ ^ (p - 2) • f x
    let cost (p : ℝ) (f F : RF n) :=
      (eLpNorm (dual p f - dual p F) (ENNReal.ofReal (p / (p - 1))) volume).toReal ^ 2
    let costC (p : ℝ) (f F : CF n) :=
      (eLpNorm (dualC p f - dualC p F) (ENNReal.ofReal (p / (p - 1))) volume).toReal ^ 2
    let J (f g : RF n) := sInf {d | ∃ F G, IsBareExtremal e F G ∧
      d = cost e.p f F + cost e.q g G}
    let JR (f g : RF n) := sInf {d | ∃ F G, IsBareExtremalReal e F G ∧
      d = cost e.p f F + cost e.q g G}
    let JC (f g : CF n) := sInf {d | ∃ F G, IsBareExtremalComplex e F G ∧
      d = costC e.p f F + costC e.q g G}
    (min e.p e.q < 2 ∧ ¬ (2 ≤ e.p ∧ 2 ≤ e.q)) ∧
    ((∃ k > (0 : ℝ), ∀ f g, UnitNonneg e f g → (∃ F, IsBareExtremal e F g) →
      k * J f g ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.p) ∧
    ((∃ k > (0 : ℝ), ∀ f g, UnitNonneg e f g → (∃ G, IsBareExtremal e f G) →
      k * J f g ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.q) ∧
    ∀ c > (0 : ℝ), ∃ f g : RF n, UnitNonneg e f g ∧
      bianchiEgnellDeficit e f g < c * J f g ∧
      bianchiEgnellDeficitReal e f g < c * JR f g ∧
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      bianchiEgnellDeficitComplex e u v < c * JC u v := by
  intro dual dualC cost costC J JR JC
  obtain ⟨hp, hq⟩ := PowerUpperAll.bare_dual_map_slot_criterion (toBare e)
  refine ⟨PowerUpperAll.bare_critical_dual_range (toBare e), hp, hq, ?_⟩
  intro c hc
  obtain ⟨f, g, h, a, b, d⟩ := PowerUpperAll.bare_pure_dual_failure (toBare e) c hc
  refine ⟨f, g, h, a, ?_, ?_⟩
  · have eq := realCosts e (fun F G => cost e.p f F + cost e.q g G) (by
      intro F G H K h k
      have h₁ : dual e.p F =ᵐ[volume] dual e.p H := h.mono fun _ w => by simp only [dual, w]
      have h₂ : dual e.q G =ᵐ[volume] dual e.q K := k.mono fun _ w => by simp only [dual, w]
      unfold cost
      rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₁),
          eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₂)])
    unfold JR
    rw [eq]
    exact b
  · intro u v
    have eq := complexCosts e (fun F G => costC e.p u F + costC e.q v G) (by
      intro F G H K h k
      have h₁ : dualC e.p F =ᵐ[volume] dualC e.p H := h.mono fun _ w => by simp only [dualC, w]
      have h₂ : dualC e.q G =ᵐ[volume] dualC e.q K := k.mono fun _ w => by simp only [dualC, w]
      unfold costC
      rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₁),
          eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₂)])
    unfold JC
    rw [eq]
    exact d

/-! ### Remark 2 and the fixed-phase product bound (S3) -/

alias pure_rem_2_dual_mixed_bound := ParityPolish.pure_rem_2_dual_mixed_bound
alias pure_section6_fixed_phase_product := ParityPolish.pure_section6_fixed_phase_product
alias pure_section6_fixed_sign_product := HlsLean.FinalPolishA.pure_section6_fixed_sign_product
alias pure_section6_dual_mixed_and_fixed_phase := ParityPolish.pure_section6_dual_mixed_and_fixed_phase

/-! ## 5. Small weights

The physical quotient fixes the optimal dilation. The estimates below also
apply to perturbations of nonconformal unweighted optimizers.
-/

alias theorem_5_global_slope := HlsLean.Thm5Pure.pure_theorem_5_global_slope
alias theorem_5_local_slope := HlsLean.Thm5Pure.pure_theorem_5_local_slope
alias theorem_5_angular_rate := HlsLean.Thm5Pure.pure_theorem_5_angular_rate
alias theorem_5_conformal_dichotomy_physical := HlsLean.Thm5Pure.pure_theorem_5_conformal_dichotomy_physical
alias theorem_5_physical_limits := HlsLean.Thm5Pure.pure_theorem_5_physical_limits

alias pure_conformal_reduction_exact := ConformalPure.pure_conformal_reduction_exact
alias pure_conformal_optimizer := ConformalPure.pure_conformal_optimizer

open private signed_nonneg complex_eq_signed embed_deficit embed_mem embed_norm
  from HlsLean.Foundations.LocalBianchiEgnell

set_option maxHeartbeats 1200000 in
/-- **5.** The conformal quotient in hyperbolic and physical
coordinates, uniform transfer to the zero-weight sphere and the estimate
`0 < c_best ≤ C (β + γ)` at fixed effective exponents in each scalar class. -/
theorem theorem_5_small_weight_bounds (n : ℕ) (hn : 1 ≤ n) :
    let h : ℝ → ℝ := fun u =>
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1))⁻¹ *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (n - 1) * (Real.cosh u + Real.sinh u * Real.cos t) ^ (-(n : ℝ) / 2)
    let Q := fun u => Real.log (Real.cosh u) / (4 * (1 - h u))
    let L := ((n : ℝ) + 1) / (n : ℝ) ^ 2
    ((∀ u, 0 < u → h u < 1) ∧ Tendsto Q (𝓝[>] 0) (𝓝 L) ∧
      ((3 ≤ n ∧ IsGLB (Q '' Ioi 0) L ∧ ∀ u, 0 < u → L < Q u) ∨
       (n ≤ 2 ∧ sInf (Q '' Ioi 0) < L ∧
         ∃! r : ℝ, 0 < r ∧ ∀ u : ℝ, 0 < u → u ≠ r → Q r < Q u))) ∧
    (∀ v : X n, ‖v‖ = 1 →
      let w : RF n := fun x => ((1 + ‖x‖^2)^n)⁻¹
      let m : RF n := fun x => (∫ y, w y)⁻¹ * w x
      let pin := fun t : ℝ => ∫ x, m x * Real.log (‖x + t • v‖ / ‖x‖)
      let cost := fun t r : ℝ => ∫ x, (Real.sqrt (m (x - t • v)) -
        Real.sqrt ((r^n)⁻¹ * m (r⁻¹ • x)))^2
      let R := fun t => pin t / sInf ((fun r => cost t r + cost t r) '' Ioi 0)
      (∀ t > 0, R t = Q (Real.arsinh t)) ∧
      Tendsto R (𝓝[>] 0) (𝓝 L) ∧ 0 < sInf (R '' Ioi 0) ∧
        ((3 ≤ n ∧ sInf (R '' Ioi 0) = L ∧ ∀ t > 0, L < R t) ∨
         (n ≤ 2 ∧ sInf (R '' Ioi 0) < L ∧
           ∃! r : ℝ, 0 < r ∧ ∀ t > 0, t ≠ r → R r < R t))) ∧
    (∀ e : BareExponents n, IsUnweightedSymmetric e →
      let based (d : BareExponents n) := d.α = e.α ∧ d.a = e.a + d.β ∧ d.b = e.b + d.γ
      (∃ C > 0, ∀ d, based d → d.β + d.γ ≤ e.α / 2 →
        ∀ f g, UnitNonneg d f g →
          let u := fun x => f x ^ (d.p / e.p)
          let v := fun y => g y ^ (d.q / e.q)
          UnitNonneg e u v ∧
          (∀ᵐ x, bareMazurMap e.p (u x) = bareMazurMap d.p (f x) ∧
            bareMazurMap e.q (v x) = bareMazurMap d.q (g x)) ∧
          bianchiEgnellDeficit e u v ≤ bianchiEgnellDeficit d f g + C * (d.β + d.γ)) ∧
      (∃ C > 0, ∀ d, based d → IsWeighted d → d.β + d.γ ≤ e.α / 2 →
        let B : EReal := ((C * (d.β + d.γ) : ℝ) : EReal)
        (0 < c_best d ∧ c_best d ≤ B) ∧
        (0 < c_bestReal d ∧ c_bestReal d ≤ B) ∧
        (0 < c_bestComplex d ∧ c_bestComplex d ≤ B))) := by
  intro h Q L
  refine ⟨theorem_5_small_weight_dichotomy n hn, ?_, ?_⟩
  · intro v hv w m pin cost R
    have eq : R = SmallWeightAndStrip.q_w SmallWeightAndStrip.conformal
        SmallWeightAndStrip.conformal v 1 := by
      funext t
      change R t = (1 * pin t + (1 - 1) * pin t) /
        sInf ((fun r => cost t r + cost t r) '' Ioi 0)
      rw [one_mul, sub_self, zero_mul, add_zero]
    rw [eq]
    exact ⟨fun _ ht => SmallWeightAndStrip.conformal_quotient hn ht hv 1,
      SmallWeightAndStrip.conformal_dichotomy hn hv 1⟩
  · intro e ho based
    constructor
    · obtain ⟨C, hc, transfer⟩ := SmallWeightAndStrip.deficit_transfer (e := toBare e) ho
      refine ⟨C, hc, fun d hd ht f g hu => ?_⟩
      have u := SmallWeightAndStrip.repower_unit (d := toBare d) (f := f) (g := g) hu (toBare e)
      exact ⟨u.1, u.2, transfer (toBare d) hd ht f g hu⟩
    · obtain ⟨η, hη, C, hc, compare⟩ :=
        SmallWeightAndStrip.small_weight_comparisons (e := toBare e) ho
      refine ⟨C / η, div_pos hc hη, fun d hd hw ht => ?_⟩
      obtain ⟨f, g, hu, sep, small⟩ := compare (toBare d) hd hw ht
      have hp : 0 < bareMazurDistSq d f g := hη.trans_le sep
      have ratio : bianchiEgnellDeficit d f g / bareMazurDistSq d f g ≤
          C / η * (d.β + d.γ) := by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right small hp.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hc.le hw.le) hη sep)
      -- On the same nonnegative input the two extra infima and the
      -- modulus of the pairing agree with the nonnegative ones.
      have pair := (Bare.unitPair_iff_eLpNorm_eq_one (toBare d) f g).mpr
        ⟨hu.1, hu.2.1, hu.2.2.2.2⟩
      have signed : bareMazurDistSqReal d f g = bareMazurDistSq d f g :=
        (realMazur d f g).trans ((signed_nonneg (e := toBare d) (z := (f, g))
          ⟨pair, hu.2.2.1.and hu.2.2.2.1⟩).trans
            (BareBridge.bareMazurDistSq_eq_smooth (toBare d) f g).symm)
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      have phased : bareMazurDistSqComplex d u v = bareMazurDistSq d f g :=
        (complexMazur d u v).trans ((complex_eq_signed (e := toBare d) pair).trans
          ((realMazur d f g).symm.trans signed))
      have value : bianchiEgnellDeficitComplex d u v = bianchiEgnellDeficit d f g :=
        embed_deficit (e := toBare d) pair
      obtain ⟨nonneg, real, complex⟩ := theorem_4_global_two_slot_all_orders d
      have hr : UnitR d f g := ⟨pair.1, pair.2.1, hu.2.2.2.2⟩
      have hz : UnitC d u v :=
        ⟨embed_mem pair.1, embed_mem pair.2.1, embed_norm.trans hr.2.2.1,
          embed_norm.trans hr.2.2.2⟩
      exact ⟨globalInterval _ _ _ _ nonneg hu hp ratio,
        globalInterval _ _ _ _ real hr (hp.trans_eq signed.symm) (by rw [signed]; exact ratio),
        globalInterval _ _ _ _ complex hz (hp.trans_eq phased.symm) (by rw [phased, value]; exact ratio)⟩

/-! ### Small-weight coefficients for nonnegative, real and complex inputs

The limit equivalence is a change of notation between simultaneous
convergence and the three separate scalar statements. The translated
test holds at a fixed displacement.
-/

alias I_m_eq := PureBareThm5Equiv.I_m_eq
alias I_w_eq := PureBareThm5Equiv.I_w_eq
alias N_slot_eq := PureBareThm5Equiv.N_slot_eq
alias N_eq := PureBareThm5Equiv.N_eq
alias ℓ_thm5_eq := PureBareThm5Equiv.ℓ_thm5_eq
alias centered_mass := PureBareThm5Equiv.centered_mass
alias D_sq_mazur := PureBareThm5Equiv.D_sq_mazur

alias firstSpace_eq := PureBareThm5Equiv.firstSpace_eq
alias firstSpace_one := PureBareThm5Equiv.firstSpace_one
alias C₁Norm_eq := PureBareThm5Equiv.C₁Norm_eq
alias angular_norm_bounds := PureBareThm5Equiv.angular_norm_bounds

alias ratioSet_eq := PureBareThm5Equiv.ratioSet_eq
alias localRatio_eq := PureBareThm5Equiv.localRatio_eq
alias nonnegative_distances := PureBareThm5Equiv.nonnegative_distances
alias ratios_subset := PureBareThm5Equiv.ratios_subset
alias c_bestReal_eq := PureBareThm5Equiv.c_bestReal_eq
alias c_locReal_eq := PureBareThm5Equiv.c_locReal_eq
alias c_bestComplex_eq := PureBareThm5Equiv.c_bestComplex_eq
alias c_locComplex_eq := PureBareThm5Equiv.c_locComplex_eq
alias ratioFamilies_forall := PureBareThm5Equiv.ratioFamilies_forall
alias coefficient_limits_iff := PureBareThm5Equiv.coefficient_limits_iff

alias small_weight_best_upper := PureBareThm5Equiv.small_weight_best_upper
alias small_weight_best_isBigO := PureBareThm5Equiv.small_weight_best_isBigO
alias translation_quotient_limit := PureBareThm5Equiv.translation_quotient_limit
alias small_weight_dichotomy := PureBareThm5Equiv.small_weight_dichotomy
alias conformal_quotient := PureBareThm5Equiv.conformal_quotient
alias conformal_dichotomy := PureBareThm5Equiv.conformal_dichotomy

section ConformalDichotomy

open Foundations.StabilityFull Real

/-- In dimension at least three the marginal loss per unit logarithmic
cost decreases strictly. The flux starts at zero and has negative derivative. -/
private theorem marginal_strictAnti (hn : 3 ≤ n) :
    StrictAntiOn (marginalLoss n) (Ioi 0) := by
  have hp : 0 < n := by omega
  have flux : StrictAntiOn (marginalLossFlux n) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun y _ =>
        (hasDerivAt_marginalLossFlux n hp y).continuousAt) fun y hy => ?_
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hasDerivAt_marginalLossFlux n hp y).deriv]
    have hdim : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hfac : 0 < ((n : ℝ) / 2)^2 - 2 / cosh y ^ 2 := by
      have hsq : 1 ≤ cosh y ^ 2 := one_le_pow₀ (one_le_cosh y)
      have hk : 2 < ((n : ℝ) / 2)^2 := by nlinarith
      rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos (cosh_pos y))]
      exact hk.trans_le (le_mul_of_one_le_right (sq_nonneg _) hsq)
    exact mul_neg_of_pos_of_neg
      (mul_pos (div_pos (sinh_pos_iff.mpr hy) (cosh_pos y)) hfac) (overlapA_neg n hp hy)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_of_forall_continuousAt fun y hy =>
      (hasDerivAt_marginalLoss n hp hy).continuousAt) fun y hy => ?_
  rw [interior_Ioi, mem_Ioi] at hy
  rw [(hasDerivAt_marginalLoss n hp hy).deriv]
  have hneg := flux (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy
  rw [show marginalLossFlux n 0 = 0 by simp [marginalLossFlux, overlapA_zero n hp]] at hneg
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (sq_pos_of_pos (cosh_pos y)))
    (pow_pos (sinh_pos_iff.mpr hy) _)

/-- Compare the loss up to x with the terminal marginal rate times the
cost. This comparison only uses continuity of the overlap at zero. -/
private theorem conformal_strictMono (hn : 3 ≤ n) : StrictMonoOn (Q_n n) (Ioi 0) := by
  have hp : 0 < n := by omega
  rw [PureBareThm5Equiv.Q_n_eq]
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_of_forall_continuousAt fun x hx =>
      (hasDerivAt_slopeQuotient_overlap n hp hx).continuousAt) fun x hx => ?_
  rw [interior_Ioi, mem_Ioi] at hx
  let F (y : ℝ) := 1 - overlapH n y - log (cosh y) * marginalLoss n x
  have dF (y : ℝ) : HasDerivAt F
      (-overlapH1 n y - sinh y / cosh y * marginalLoss n x) y :=
    ((hasDerivAt_overlapH n y).const_sub 1).sub
      (((hasDerivAt_cosh y).log (cosh_pos y).ne').mul_const _)
  have inc : StrictMonoOn F (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (continuousOn_of_forall_continuousAt fun y _ => (dF y).continuousAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(dF y).deriv, sub_pos]
    have hs := sinh_pos_iff.mpr hy.1
    have hc := cosh_pos y
    calc
      _ < sinh y / cosh y * marginalLoss n y :=
        mul_lt_mul_of_pos_left (marginal_strictAnti hn hy.1 hx hy.2) (div_pos hs hc)
      _ = -overlapH1 n y := by unfold marginalLoss; field_simp
  have atX := inc (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  rw [show F 0 = 0 by simp [F, overlapH_zero]] at atX
  have neg : slopeNum n x < 0 := sub_neg.mpr (sub_pos.mp atX)
  rw [(hasDerivAt_slopeQuotient_overlap n hp hx).deriv]
  exact div_pos (mul_pos_of_neg_of_neg
    (neg_neg_of_pos (div_pos (sinh_pos_iff.mpr hx) (cosh_pos x))) neg)
    (mul_pos four_pos (sq_pos_of_pos (sub_pos.mpr (overlapH_lt_one n hp hx))))

/-- **Proposition 15.** The quotient in the physical displacement variable
is strictly increasing for n ≥ 3. In dimensions one and two its minimum
occurs at a unique positive displacement. -/
theorem pure_prop_15_conformal_dichotomy (hn : 1 ≤ n) {v : X n} (hv : ‖v‖ = 1) (b : ℝ) :
    let Q := q_w conformal conformal v b
    let G := g_thm5 conformal conformal v b
    let Λ := conformalSlope n
    Tendsto Q (𝓝[>] 0) (𝓝 Λ) ∧ 0 < G ∧
      ((3 ≤ n ∧ G = Λ ∧ StrictMonoOn Q (Ioi 0) ∧ ∀ h > 0, Λ < Q h) ∨
       (n ≤ 2 ∧ G < Λ ∧ ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t)) := by
  obtain ⟨lim, pos, hi | lo⟩ := conformal_dichotomy hn hv b
  · refine ⟨lim, pos, .inl ⟨hi.1, hi.2.1, ?_, hi.2.2⟩⟩
    intro x hx y hy hxy
    rw [conformal_quotient hn hv b hx, conformal_quotient hn hv b hy]
    exact conformal_strictMono hi.1 (arsinh_pos_iff.mpr hx) (arsinh_pos_iff.mpr hy)
      (arsinh_strictMono hxy)
  · exact ⟨lim, pos, .inr lo⟩

end ConformalDichotomy

/-! ## 6. Parameter dependence and the Lieb diagonal -/

set_option maxHeartbeats 1400000 in
/-- **6.** Smooth extensions in all four affine coordinates, including
faces and resonances. Away from the four resonances the weighted cylinder
profiles are analytic. The log sharp constant has positive Hessian in
every nonzero direction. On the unweighted face we also obtain physical
representatives smooth in the uniform and fixed Lebesgue norms. -/
theorem theorem_6_smooth_analytic_hessian (e : BareExponents n) :
    let y₀ := coordinates e
    let A := e.a - e.β
    let B := e.b - e.γ
    let represents (ε : ℝ) (C L : Coordinates → ℝ) (H : Coordinates → Cyl) :=
      L = Real.log ∘ C ∧
      ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n, coordinates d = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ, ℝ)) (U V F G : RF n),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧ MedianOne d F ∧
          (∫ t in Iio (0 : ℝ), u t ^ (d.P + 1)) = (∫ t in Ioi (0 : ℝ), u t ^ (d.P + 1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε * |t|) * u t ∧
            (H y).2 t = Real.exp (ε * |t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a * t) * U x ∧ v t = Real.exp (d.b * t) * V x
    (∃ ε > 0, ∃ (C L : Coordinates → ℝ) (H : Coordinates → Cyl),
      ContDiffAt ℝ ∞ C y₀ ∧ ContDiffAt ℝ ∞ L y₀ ∧ ContDiffAt ℝ ∞ H y₀ ∧
      represents ε C L H) ∧
    (e.Q * B ≠ A ∧ e.Q * A ≠ B ∧ e.P * A ≠ B ∧ e.P * B ≠ A →
      ∃ ε > 0, ∃ (C L : Coordinates → ℝ) (H : Coordinates → Cyl),
        AnalyticAt ℝ C y₀ ∧ AnalyticAt ℝ L y₀ ∧ AnalyticAt ℝ H y₀ ∧ represents ε C L H) ∧
    (∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y₀ ∧
      (∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n,
        coordinates d = y → L y = Real.log (sharpSWConstant d).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y₀) y₀ ∧
      ∀ v : Coordinates, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y₀ v v) ∧
    (IsUnweightedSymmetric e →
      letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
      ∃ (U V F G : Coordinates → C₀(X n,ℝ))
        (U₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.P+1))
          (volume : Measure (X n)))
        (V₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.Q+1))
          (volume : Measure (X n)))
        (F₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.p)
          (volume : Measure (X n)))
        (G₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.q)
          (volume : Measure (X n))),
        ContDiffAt ℝ ∞ U y₀ ∧
        ContDiffAt ℝ ∞ V y₀ ∧
        ContDiffAt ℝ ∞ F y₀ ∧
        ContDiffAt ℝ ∞ G y₀ ∧
        ContDiffAt ℝ ∞ U₀ y₀ ∧
        ContDiffAt ℝ ∞ V₀ y₀ ∧
        ContDiffAt ℝ ∞ F₀ y₀ ∧
        ContDiffAt ℝ ∞ G₀ y₀ ∧
        ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n,
          coordinates d = y → IsUnweightedSymmetric d →
          IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
          IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧
          MedianOne d (F y) ∧
          (U₀ y : RF n) =ᵐ[volume] U y ∧
          (V₀ y : RF n) =ᵐ[volume] V y ∧
          (F₀ y : RF n) =ᵐ[volume] F y ∧
          (G₀ y : RF n) =ᵐ[volume] G y) := by
  intro y₀ A B represents
  -- The extensions are unchanged. Only the quantified parameters move.
  obtain ⟨smooth, physical⟩ := Thm6IFT.bare_theorem_6_joint_smooth_Cinfty (toBare e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨ε, pos, C, L, H, hc, hl, hh, log, near⟩ := smooth
    exact ⟨ε, pos, C, L, H, hc, hl, hh, log, near.mono fun _ h d => h (toBare d)⟩
  · intro h
    obtain ⟨ε, pos, C, L, H, hc, hl, hh, log, near⟩ :=
      Thm6IFT.bare_theorem_6_off_resonance_analytic (toBare e) h
    exact ⟨ε, pos, C, L, H, hc, hl, hh, log, near.mono fun _ k d => k (toBare d)⟩
  · obtain ⟨L, hl, near, deriv, pos⟩ :=
      Thm6IFT.bare_theorem_6_everywhere_hessian_pos_def (toBare e)
    exact ⟨L, hl, near.mono (fun _ h d => h (toBare d)), deriv, pos⟩
  · intro hw
    obtain ⟨U, V, F, G, U₀, V₀, F₀, G₀, hu, hv, hf, hg, hu₀, hv₀, hf₀, hg₀, near⟩ :=
      physical hw.1 hw.2
    exact ⟨U, V, F, G, U₀, V₀, F₀, G₀, hu, hv, hf, hg, hu₀, hv₀, hf₀, hg₀,
      near.mono fun _ h d hd w => h (toBare d) hd w.1 w.2⟩

/-- **6 (S1).** All orders of differentiation on a single open ball. -/
alias pure_theorem_6_contDiffOn_open := ParityPolish.pure_theorem_6_contDiffOn_open
alias pure_theorem_6_unified_with_lieb_diagonal := FunkHeckeEx.pure_theorem_6_unified_with_lieb_diagonal
alias pure_diagonal_hessian_exact := ConformalPure.pure_diagonal_hessian_exact

/-! ### Proposition 16. The order direction, coefficients, eq:four-squares and eq:diag-curv -/

alias pure_prop_conformal_hessian_order := ConformalHessian.pure_prop_conformal_hessian_order
alias pure_prop_conformal_hessian_coefficients := ConformalHessian.pure_prop_conformal_hessian_coefficients
alias pure_prop_conformal_hessian_four_squares := ConformalHessian.pure_prop_conformal_hessian_four_squares
alias pure_prop_conformal_hessian_diag_curv := ConformalHessian.pure_prop_conformal_hessian_diag_curv
alias pure_prop_16_chord_variance_eq_trigamma := HlsLean.FinalPolishA.pure_prop_16_chord_variance_eq_trigamma

/-! ## Propositions 1–3 and 5–8, Lemmas 1 and 3 -/

alias pure_prop_1_sym := PaperProps1.pure_prop_1_sym
alias pure_prop_1_unweighted_smooth_at_zero := HlsLean.FinalPolishA.pure_prop_1_unweighted_smooth_at_zero
alias pure_lem_1_rad_comp := PaperProps1.pure_lem_1_rad_comp
alias pure_prop_2_tails_uniform := HlsLean.FinalPolishB.pure_prop_2_tails_uniform
alias pure_prop3_spatial_smoothness := ParityPolish.pure_prop3_spatial_smoothness
alias pure_prop_5_full_angular_spectrum := HlsLean.FinalPolishB.pure_prop_5_full_angular_spectrum
alias pure_lem_3_general_monotone_weights := HlsLean.FinalPolishB.pure_lem_3_general_monotone_weights
alias pure_prop_7_morse_comp_full := HlsLean.FinalPolishB.pure_prop_7_morse_comp_full
alias pure_prop_8_chart := PaperProps1.pure_prop_8_chart

/-! ## Propositions 10–13, Lemma 7, Remarks 1–2 and Appendix A (Proposition 17, TP₂) -/

alias pure_rem_1_admissibility_necessity := PaperProps2.pure_rem_1_admissibility_necessity
alias pure_prop_10_sublinear_strip := PaperProps2.pure_prop_10_sublinear_strip
alias pure_prop_11_bounded_idx := PaperProps2.pure_prop_11_bounded_idx
alias pure_lem_7_and_prop_12_local_const := PaperProps2.pure_lem_7_and_prop_12_local_const
alias pure_prop_13_nonradial_comp := PaperProps2.pure_prop_13_nonradial_comp
alias pure_rem_2_dual_dist := PaperProps2.pure_rem_2_dual_dist
alias pure_prop_17_app_tp2 := PaperProps2.pure_prop_17_app_tp2

/-! ## Admissibility and examples -/

/-- **Remark 1.** Under balance, finiteness together with attainment is
equivalent to the three strict inequalities. The supremum is taken before
imposing any of them. At zero effective order with positive A and B it
is finite but no unit pair attains it. -/
theorem remark_1_admissibility (n : ℕ) (α β γ p q : ℝ)
    (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) (hp : 1 < p) (hq : 1 < q)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (bal : 1 / p + 1 / q = 1 + (α - β - γ) / (n : ℝ)) :
    let A := (n : ℝ) * (1 - 1 / p) - β
    let B := (n : ℝ) * (1 - 1 / q) - γ
    let δ := α - β - γ
    let J (f g : RF n) := swFunctionalENNReal n α β γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
    let S := ⨆ (f : RF n) (g : RF n) (_ : Measurable f) (_ : Measurable g)
        (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
        (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
        (_ : eLpNorm g (ENNReal.ofReal q) volume = 1), J f g
    (S < ⊤ ∧ ∃ f g : RF n, AEMeasurable f volume ∧ AEMeasurable g volume ∧
      (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
      eLpNorm f (ENNReal.ofReal p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal q) volume = 1 ∧
      J f g = S) ↔ 0 < δ ∧ 0 < A ∧ 0 < B := by
  intro A B δ J S
  constructor
  · rintro ⟨fin, f, g, mf, mg, pf, pg, nf, ng, attained⟩
    obtain ⟨bad, neg, edge⟩ :=
      (theorem_2i_full_spectrum_and_kernel n).2.2 α β γ p q hn ha han hp hq hb hg bal
    have hA : 0 < A := lt_of_not_ge fun h => fin.ne (bad (.inl h))
    have hB : 0 < B := lt_of_not_ge fun h => fin.ne (bad (.inr h))
    refine ⟨lt_of_not_ge ?_, hA, hB⟩
    intro h
    rcases h.eq_or_lt with h | h
    · exact ((edge hA hB h).2.2.2 f g mf mg pf pg nf ng).ne attained
    · exact fin.ne (neg h)
  · rintro ⟨hd, hA, hB⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt hn)
    let e : BareExponents n := ⟨hn, α, p, q, β, γ, ha, han, hp, hq, hb, hg,
      by dsimp [δ] at hd; linarith, sub_pos.mp hA, sub_pos.mp hB, by
        rw [bal, show (n : ℝ) - α + β + γ = n - (α - β - γ) by ring,
          sub_div (n : ℝ) (α - β - γ), div_self hn']
        ring⟩
    obtain ⟨hc, _, _, F, G, opt, _⟩ := theorem_0_bound_and_existence e
    exact ⟨hc.2, F, G, opt⟩

/-- **Non-vacuity.** Eight explicit parameter tuples, including the
linear and Newtonian boundaries, and a strictly decreasing Lieb bubble
of finite positive norm and positive pairing at each admissible order. -/
theorem nonvacuity_all_regimes :
    (∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 8 / 3 ∧ e.q = 8 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 0) ∧
    (∃ e : BareExponents 1, e.α = 1 / 2 ∧ 0 < e.α ∧ e.α < 1 ∧ IsUnweightedSymmetric e ∧ IsSuperlinear e ∧
      e.p = 4 / 3 ∧ e.q = 4 / 3 ∧ e.β = 0 ∧ e.γ = 0) ∧
    (∃ e : BareExponents 3, e.α = 1 ∧ IsWeighted e ∧ IsSuperlinear e ∧
      e.p = 12 / 7 ∧ e.q = 12 / 7 ∧ e.β = 1 / 4 ∧ e.γ = 1 / 4) ∧
    (∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 0 ∧ e.γ = 0) ∧
    (∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsWeighted e ∧
      e.p = 10 / 7 ∧ e.q = 10 / 7 ∧ e.β = 1 / 2 ∧ e.γ = 1 / 2) ∧
    (∃ e : BareExponents 5, e.α = 3 ∧ 2 ≤ e.α ∧ e.α < 5 ∧ IsUnweightedSymmetric e ∧
      e.p = 5 / 4 ∧ e.q = 5 / 4 ∧ e.β = 0 ∧ e.γ = 0) ∧
    (∃ e : BareExponents 3, e.α = 2 ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 12 / 5 ∧ e.q = 12 / 11 ∧ e.β = 1 ∧ e.γ = 0) ∧
    (∃ e : BareExponents 3, e.α = 1 ∧ IsUnweightedSymmetric e ∧ e.P = 1 ∧ 1 < e.Q ∧
      e.p = 2 ∧ e.q = 6 / 5 ∧ e.β = 0 ∧ e.γ = 0) ∧
    ∀ (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (ha : 0 < α) (han : α < n),
      let e := liebDiagonalExponents n hn α ha han
      let u := liebBubble n α
      (∀ x, 0 < u x) ∧ Continuous u ∧ IsStrictlyRadialDecreasing u ∧
      0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧ eLpNorm u (ENNReal.ofReal e.p) volume < ⊤ ∧
      0 < swFunctional n α 0 0 u u ∧
      0 < swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x))
        (fun y => ENNReal.ofReal (u y)) ∧
      swFunctionalENNReal n α 0 0 (fun x => ENNReal.ofReal (u x))
        (fun y => ENNReal.ofReal (u y)) < ⊤ ∧
      Integrable (fun z : X n × X n => u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2) volume ∧
      0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤ := by
  refine ⟨witness_1d_weighted_sublinear, witness_1d_unweighted,
    witness_low_order_weighted_superlinear, witness_low_order_unweighted_sublinear,
    witness_high_order_weighted, witness_high_order_unweighted,
    witness_critical_alpha_two_sublinear, witness_linear_boundary, ?_⟩
  intro n hn α ha han e u
  obtain ⟨pos, cont, _, _, strict, lo, hi, val, ep, ef, int, sharp⟩ :=
    liebBubble_witness n hn α ha han
  exact ⟨pos, cont, strict, lo, hi, val, ep, ef, int, sharp,
    (bare_sharpSWConstant_pos_and_lt_top e).2⟩

end HlsLean.Main
