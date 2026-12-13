import HlsLean.BareDefinitions
import HlsLean.Foundations.BareBridge

/-!
# Main Unconditional Theorems — Critical HLS & Doubly-Weighted Stein–Weiss (`HlsLean.Main`)

Top-level entry point matching `HLS_FRACTIONAL/paper/main.tex` **exclusively over bare Mathlib4
objects** (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.volume`, `eLpNorm`, `∫`, `ContDiff`,
`StrictConvexOn`, `deriv`, `Tendsto`, `𝓕`, `Real.Gamma`) and `HlsLean.BareDefinitions` — zero
wrapper structures, zero bundled classical theorems, zero `sorry`, strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (audited in `HlsLean/AxiomAuditAll.lean`).

## Exact Formalized Scope
- **Thm 0 (Stein–Weiss Bound & Lieb Existence):** ALL `n ≥ 1, 0 < α < n`.
- **Thm 1 (Weighted & Unweighted Uniqueness):** ALL `n ≥ 1, 0 < α ≤ min 2 n`, ALL `1 < p, q < ∞`
  (BOTH superlinear `P, Q ≥ 1` AND sublinear `min P Q < 1`).
- **Thm 2 (Radial Morse-1 & Uniform Spectral Gap):** Pointwise gap for ALL `0 < α ≤ min 2 n`;
  uniform gap `sup < 1` over the entire unweighted critical hyperbola for ALL `0 < α < min 2 n`.
- **Thm 3 (Global Classification):** ALL `n ≥ 1, 0 < α ≤ min 2 n, 1 ≤ P, 1 ≤ Q` (weighted AND
  unweighted, NO rearrangement or Morse-index assumption).
- **Thm 4 (Bianchi–Egnell Stability):** ALL `n ≥ 1, 0 < α < n`: global upper bound `𝒟 ≤ 4 d²`,
  two-sided one-slot stability (`d²` and `L^p × L^q`), radial compactness, separate exponent
  sharpness (`max 2 p`, `max 2 q`). *(Full simultaneous two-slot global lower bound open.)*
- **Thm 5 (Conformal Small-Weight Dichotomy):** ALL `n ≥ 1` (`n ≥ 3` vs `n ∈ {1, 2}`).
- **Thm 6 & 6b (Log-Convexity, Curvature & `C¹`):** Strict log-convexity and positive curvature on
  every nonzero affine line for ALL `0 < α < n`; `C¹` smoothness along fixed-order `α ≤ 2, P, Q ≥ 1`.
- **Thm 7 (Paper Thm 3(iii), Fractional Lane–Emden):** ALL `n ≥ 1, 0 < α < n`, full hyperbola.
- *Open extensions not yet closed in `Foundations/`:* `2 < α < n` transfer (Thms 1–3), full
  two-slot global lower bound (Thm 4), `C^∞`/analyticity (Thm 6).
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.Bare
open scoped ENNReal ContDiff FourierTransform

namespace HlsLean.Main

/-- **Theorem 0 (Sharp Stein–Weiss Bound & Lieb Existence, ALL `n ≥ 1, 0 < α < n`).** -/
theorem theorem_0_stein_weiss_bound_and_lieb_existence {n : ℕ} (e : BareExponents n) :
    (0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤) ∧
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      ‖swFunctional n e.α e.β e.γ f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    (∃ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G) :=
  HlsLean.BareBridge.bare_stein_weiss_bound_and_lieb_existence e

/-- **Theorem 1 — Weighted Uniqueness (`paper/main.tex` Thm 1, `0 < β + γ, 0 < α ≤ min 2 n`,
ALL `1 < p, q < ∞` including sublinear `min P Q < 1`).** -/
theorem theorem_1_weighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (hw : IsWeighted e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      (∀ U V, IsBarePotentialSystem e U V →
        (∃ x₀ : EuclideanSpace ℝ (Fin n), (0 < e.β + e.γ → x₀ = 0) ∧
          (∀ᵐ y, U (y + x₀) = U (-y + x₀)) ∧
          ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
            (∫ y, h ‖y - x₀‖ * U y ^ (e.P + 1)) = 0 →
            e.P * e.Q * (∫ z, ((∫ y, swKernel n e.α e.γ e.β z y *
              (U y ^ e.P * h ‖y - x₀‖)) / V z) ^ 2 * V z ^ (e.Q + 1)) ≤
            ∫ y, h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1)) →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_1_weighted e ho hw

/-- **Theorem 1 — Unweighted Uniqueness (`paper/main.tex` Thm 1, `β = γ = 0, 0 < α ≤ min 2 n`,
ALL `1 < p, q < ∞` including sublinear `min P Q < 1`).** -/
theorem theorem_1_unweighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (huw : IsUnweightedSymmetric e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      (∀ U V, IsBarePotentialSystem e U V →
        (∃ x₀ : EuclideanSpace ℝ (Fin n), (0 < e.β + e.γ → x₀ = 0) ∧
          (∀ᵐ y, U (y + x₀) = U (-y + x₀)) ∧
          ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
            (∫ y, h ‖y - x₀‖ * U y ^ (e.P + 1)) = 0 →
            e.P * e.Q * (∫ z, ((∫ y, swKernel n e.α e.γ e.β z y *
              (U y ^ e.P * h ‖y - x₀‖)) / V z) ^ 2 * V z ^ (e.Q + 1)) ≤
            ∫ y, h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1)) →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_1_unweighted e ho huw

/-- **Theorem 2 (`paper/main.tex` Thm 2(i)–(ii): Radial Morse-1 & Uniform Spectral Gap):**
Pointwise radial gap on `{1, ψ}ᗮ` for ALL `α ≤ 2` (weighted/unweighted, super/sublinear), plus a
uniform gap `b(n, α) < 1` over the entire unweighted critical hyperbola for ALL `α < min 2 n`. -/
theorem theorem_2_nondegeneracy_morse_index (n : ℕ) :
    (∀ (e : BareExponents n), IsLowOrder e →
      ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ) (ψ : ℝ → ℝ),
        b < 1 ∧ IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
        0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
        (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
        e.P * e.Q * (∫ w : EuclideanSpace ℝ (Fin n),
          ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
            V₀ w ^ (e.Q + 1)) = ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
        ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
          e.P * e.Q * (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) ≤ b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
    (∀ (α : ℝ), α < 2 →
      ∃ b < (1 : ℝ), ∀ (e : BareExponents n) (F G : EuclideanSpace ℝ (Fin n) → ℝ),
        e.α = α → IsUnweightedSymmetric e → IsBareExtremal e F G →
        ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℝ → ℝ),
          IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
          SameNormalizedOrbit e F₀ G₀ F G ∧ Measurable ψ ∧ (∃ B : ℝ, ∀ r, |ψ r| ≤ B) ∧
          0 < (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) ∧
          (∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 ∧
          e.P * e.Q * (∫ w : EuclideanSpace ℝ (Fin n),
            ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * ψ ‖y‖)) / V₀ w) ^ 2 *
              V₀ w ^ (e.Q + 1)) = ∫ y : EuclideanSpace ℝ (Fin n), ψ ‖y‖ ^ 2 * U₀ y ^ (e.P + 1) ∧
          ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
            (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
            (∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ * ψ ‖y‖ * U₀ y ^ (e.P + 1)) = 0 →
            e.P * e.Q * (∫ w : EuclideanSpace ℝ (Fin n),
              ((∫ y, swKernel n e.α e.γ e.β w y * (U₀ y ^ e.P * h ‖y‖)) / V₀ w) ^ 2 *
                V₀ w ^ (e.Q + 1)) ≤
              b * ∫ y : EuclideanSpace ℝ (Fin n), h ‖y‖ ^ 2 * U₀ y ^ (e.P + 1)) :=
  ⟨fun e ho => HlsLean.BareBridge.bare_theorem_2_pointwise_radial_gap e ho,
   fun _ ho => HlsLean.BareBridge.bare_theorem_2_uniform_radial_gap n ho⟩

/-- **Theorem 3 (`paper/main.tex` Thm 3(i): Global Classification, `1 ≤ P, 1 ≤ Q, α ≤ 2`):**
Every positive finite-energy solution (weighted OR unweighted, NO rearrangement or Morse assumption)
belongs to the unique extremizer orbit. -/
theorem theorem_3_global_classification {n : ℕ} (e : BareExponents n)
    (hsup : IsSuperlinear e) (ho : IsLowOrder e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ u₁ v₁ u₂ v₂, IsBareEulerLagrange e u₁ v₁ → IsBareEulerLagrange e u₂ v₂ →
        SameNormalizedOrbit e u₁ v₁ u₂ v₂) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_3_global_classification e hsup ho

/-- **Theorem 4 (`paper/main.tex` Thm 4: Quantitative Bianchi–Egnell Stability, ALL `0 < α < n`):**
Global upper bound `𝒟 ≤ 4 d²`, two-sided one-slot stability (`d²` and `L^p × L^q`), radial
compactness, and separate sharpness of `max 2 p` and `max 2 q`. -/
theorem theorem_4_bianchi_egnell_stability {n : ℕ} (e : BareExponents n) :
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g F G : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      IsBareExtremal e F G → (f = F ∨ g = G) →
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
        C' * (2 * (y ^ (e.q / 2) - z ^ (e.q / 2)) ^ 2) < ((2 * |y - z| ^ e.q) ^ (1 / e.q)) ^ s) :=
  HlsLean.BareBridge.bare_theorem_4_bianchi_egnell_stability e

/-- **Theorem 5 (`paper/main.tex` Thm 5: Conformal Small-Weight Dichotomy, ALL `n ≥ 1`).** -/
theorem theorem_5_small_weight_dichotomy (n : ℕ) (hn : 1 ≤ n) :
    let h : ℝ → ℝ := fun u =>
      (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1))⁻¹ *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (n - 1) * (Real.cosh u + Real.sinh u * Real.cos t) ^ (-(n : ℝ) / 2)
    let Q : ℝ → ℝ := fun u => Real.log (Real.cosh u) / (4 * (1 - h u))
    let slope₀ : ℝ := ((n : ℝ) + 1) / (n : ℝ) ^ 2
    Tendsto Q (𝓝[>] 0) (𝓝 slope₀) ∧
    ((3 ≤ n ∧ IsGLB (Q '' Ioi 0) slope₀ ∧ ∀ u, 0 < u → slope₀ < Q u) ∨
     (n ≤ 2 ∧ sInf (Q '' Ioi 0) < slope₀ ∧
       ∃! uStar : ℝ, 0 < uStar ∧ ∀ u : ℝ, 0 < u → u ≠ uStar → Q uStar < Q u)) :=
  HlsLean.BareBridge.bare_theorem_5_small_weight_dichotomy n hn

/-- **Theorem 6 (`paper/main.tex` Thm 6: Strict Log-Convexity & Positive Curvature, ALL `0 < α < n`).** -/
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
  HlsLean.BareBridge.bare_theorem_6_sharp_constant_convexity_hessian hi haff hv

/-- **Theorem 6b (`C¹` Smooth Dependence of `C_♯` and `log C_♯` along fixed-order `α ≤ 2, P, Q ≥ 1`).** -/
theorem theorem_6b_sharp_constant_smooth_C1 {n : ℕ} {E : ℝ → BareExponents n} {t : ℝ}
    (ho : IsLowOrder (E t)) (hl : ∀ᶠ u in 𝓝 t, (E u).α = (E t).α)
    (hsup : ∀ᶠ u in 𝓝 t, IsSuperlinear (E u))
    (hβ : ContDiffAt ℝ 1 (fun u => (E u).β) t) (hγ : ContDiffAt ℝ 1 (fun u => (E u).γ) t)
    (hp : ContDiffAt ℝ 1 (fun u => (E u).p) t) (hq : ContDiffAt ℝ 1 (fun u => (E u).q) t) :
    ContDiffAt ℝ 1 (fun u => (sharpSWConstant (E u)).toReal) t ∧
    ContDiffAt ℝ 1 (fun u => Real.log (sharpSWConstant (E u)).toReal) t :=
  HlsLean.BareBridge.bare_theorem_6_smooth_dependence_C1 ho hl hsup hβ hγ hp hq

/-- **Theorem 7 (`paper/main.tex` Thm 3(iii): Fractional Lane–Emden Equivalence, ALL `0 < α < n`).** -/
theorem theorem_7_fractional_lane_emden {n : ℕ} {α P Q : ℝ}
    (ha : 0 < α) (han : α < n) (hp : 0 < P) (hq : 0 < Q)
    (crit : (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n) {U V : EuclideanSpace ℝ (Fin n) → ℝ}
    (pu : ∀ᵐ x, 0 ≤ U x) (pv : ∀ᵐ x, 0 ≤ V x)
    (hu : MemLp U (ENNReal.ofReal (P + 1)) volume) (hv : MemLp V (ENNReal.ofReal (Q + 1)) volume) :
    let fracLap : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun φ x => (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (2 * Real.pi * ‖ξ‖) ^ α • 𝓕 (fun y => (φ y : ℂ)) ξ) x).re
    let rieszPot : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun g x => (Real.Gamma (((n : ℝ) - α) / 2) /
        (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2))) *
          ∫ y, ‖x - y‖ ^ (-((n : ℝ) - α)) * g y
    ((∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, U x * fracLap φ x) = ∫ x, V x ^ Q * φ x) ∧
     (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, V x * fracLap φ x) = ∫ x, U x ^ P * φ x)) ↔
      (U =ᵐ[volume] rieszPot (fun x => V x ^ Q) ∧ V =ᵐ[volume] rieszPot (fun x => U x ^ P)) :=
  HlsLean.BareBridge.bare_theorem_7_fractional_lane_emden ha han hp hq crit pu pv hu hv

/-- **Non-Vacuity Witness (Lieb Bubble & Sublinear Admissible Domains, ALL `n ≥ 1, 0 < α < n`).** -/
theorem nonvacuity_witness_lieb_bubble (n : ℕ) (hn : 1 ≤ n) (α : ℝ)
    (hα0 : 0 < α) (hαn : α < n) :
    (∃ e : BareExponents 3, 0 < e.β + e.γ ∧ IsSublinear e ∧ e.α < 2) ∧
    (∃ e : BareExponents 3, IsUnweightedSymmetric e ∧ IsSublinear e ∧ e.α < 2) ∧
    let e := liebDiagonalExponents n hn α hα0 hαn
    let u := liebBubble n α
    (∀ x, 0 < u x) ∧ Continuous u ∧ IsStrictlyRadialDecreasing u ∧
    0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧ eLpNorm u (ENNReal.ofReal e.p) volume < ⊤ ∧
    0 < swFunctional n α 0 0 u u ∧ 0 < sharpSWConstant e := by
  obtain ⟨hpos, hcont, _, _, hstrict, hn0, hnT, hsw, _, _, _, hsharp⟩ :=
    liebBubble_witness n hn α hα0 hαn
  exact ⟨bareExponents_weighted_sublinear_nonempty, bareExponents_unweighted_sublinear_nonempty,
    hpos, hcont, hstrict, hn0, hnT, hsw, hsharp⟩

end HlsLean.Main
