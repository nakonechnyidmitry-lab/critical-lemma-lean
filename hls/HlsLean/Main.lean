import HlsLean.BareDefinitions
import HlsLean.Foundations.BareBridge

/-!
# Main Theorems — Critical HLS & Doubly-Weighted Stein–Weiss (`HlsLean.Main`)

Top-level entry point stating eleven results over Mathlib4 primitives (`EuclideanSpace ℝ (Fin n)`,
`MeasureTheory.volume`, `eLpNorm`, `∫`, `ContDiff`, `StrictConvexOn`, `deriv`, `Tendsto`, `𝓕`,
`Real.Gamma`) and the explicit bare vocabulary in `HlsLean.BareDefinitions` (Sections 1–2;
`BareDefinitions.lean` also imports project code in Section 4 to translate between the bare and
internal APIs). None of the eleven theorem signatures takes an internal analytic structure as a
hypothesis; all depend strictly on the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (audited in `HlsLean/AxiomAuditAll.lean`).

## Exact Formalized Scope
Throughout, `n ≥ 1` and `0 < α < n`, with all `BareExponents` admissibility restrictions in force.
Low order means `α ≤ 2` (with `α < n` always enforced); the uniform unweighted gap assumes `α < 2`.

- **Thm 0 (Stein–Weiss Bound & Lieb Existence):** Real bound, product integrability, and
  nonnegative radial-decreasing attainment for ALL `n ≥ 1, 0 < α < n`.
- **Thm 1 (Weighted & Unweighted Uniqueness):** For ALL `0 < α < n` with `α ≤ 2` and ALL
  admissible `1 < p, q < ∞` (superlinear `P, Q ≥ 1` and sublinear `min P Q < 1`): uniqueness of
  nonnegative unit extremizers up to the geometric symmetry action, together with an explicit
  centered normalized Morse-1 witness (`IsCenteredNormalization` + `RadialMorseTest`) whose orbit
  exhausts all positive finite-energy solutions satisfying `RadialMorseTest`.
- **Thm 2 (Centered Radial Second-Variation Gap):** Pointwise radial gap on a centered normalized
  extremizer representative for ALL `0 < α < n` with `α ≤ 2` (weighted/unweighted); uniform gap
  `b < 1` over the unweighted critical hyperbola at each fixed `0 < α < n` with `α < 2`.
  No nonradial kernel dimension or endpoint limits are asserted here.
- **Thm 3 (Global Classification):** For ALL `0 < α < n` with `α ≤ 2` and `1 ≤ P, 1 ≤ Q` (weighted
  and unweighted, no rearrangement or Morse assumption), all positive finite-energy solutions form
  a single orbit, with the explicit optimizer-to-potential normalization exported.
- **Thm 4 (Quantitative Stability & Scalar Mazur Sharpness):** For ALL `0 < α < n`: nonnegative
  real unit pairs satisfy `𝒟 ≤ 4 d²`; with one optimizer slot fixed (`f =ᵐ F ∨ g =ᵐ G`),
  `c d² ≤ 𝒟 ≤ 4 d²` and `c' L ≤ 𝒟`; radial decreasing near-extremizers have a subsequence with
  `d² → 0`; the last two clauses establish sharpness of the scalar Mazur comparison on triples.
- **Thm 5 (Reduced Conformal Quotient Dichotomy):** Dimension dichotomy (`n ≥ 3` vs `n ∈ {1, 2}`)
  for the reduced conformal quotient in §7 (with `h u < 1` explicit). The limits of `c_best(t)/t`
  and `c_loc(t)/t` are outside this statement.
- **Thm 6 & 6b (Log-Convexity, Lower Support & Fixed-Order `C¹`):** Strict log-convexity on
  nonconstant affine segments and positive lower quadratic support at interior points for ALL
  `0 < α < n` (the second-derivative bound is conditional on existence of the derivatives); `C¹`
  dependence along `C¹` curves with locally constant order `α ≤ 2` and `P, Q ≥ 1` nearby.
- **Thm 7 (Paper Thm 3(iii), Fractional Lane–Emden):** Unweighted distributional equivalence on
  the full critical hyperbola for ALL `0 < α < n`.

-- Outside this export are the full kernel and edge limits, remaining classification
-- ranges, unrestricted two-slot stability, signed/complex versions, sharp HLS powers,
-- the exact local coefficient, weight limits, and the full smoothness/Hessian theorem.
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.Bare
open scoped ENNReal ContDiff FourierTransform

namespace HlsLean.Main

/-- **Theorem 0 (Real Stein–Weiss Bound, Product Integrability & Nonnegative Radial Attainment,
ALL `n ≥ 1, 0 < α < n`).** -/
theorem theorem_0_stein_weiss_bound_and_lieb_existence {n : ℕ} (e : BareExponents n) :
    (0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤) ∧
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.q) volume →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        f z.1 * g z.2 * swKernel n e.α e.β e.γ z.1 z.2) (volume.prod volume) ∧
      ‖swFunctional n e.α e.β e.γ f g‖ₑ ≤
        sharpSWConstant e * eLpNorm f (ENNReal.ofReal e.p) volume *
          eLpNorm g (ENNReal.ofReal e.q) volume) ∧
    (∃ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G) :=
  HlsLean.BareBridge.bare_stein_weiss_bound_and_lieb_existence e

/-- **Theorem 1 — Weighted Uniqueness (`paper/main.tex` Thm 1, `0 < β + γ, 0 < α < n, α ≤ 2`,
ALL admissible `1 < p, q < ∞` including sublinear `min P Q < 1`):** exports a centered normalized
extremizer/potential witness satisfying `RadialMorseTest`, uniqueness of nonnegative unit
extremizers up to common dilation, and exhaustion of solutions satisfying `RadialMorseTest`. -/
theorem theorem_1_weighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (hw : IsWeighted e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_1_weighted e ho hw

/-- **Theorem 1 — Unweighted Uniqueness (`paper/main.tex` Thm 1, `β = γ = 0, 0 < α < n, α ≤ 2`,
ALL admissible `1 < p, q < ∞` including sublinear `min P Q < 1`):** exports a centered normalized
extremizer/potential witness satisfying `RadialMorseTest`, uniqueness of nonnegative unit
extremizers up to common dilation and translation, and exhaustion of solutions satisfying
`RadialMorseTest`. -/
theorem theorem_1_unweighted_hls_uniqueness {n : ℕ} (e : BareExponents n)
    (ho : IsLowOrder e) (huw : IsUnweightedSymmetric e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
      (∀ U V, IsBarePotentialSystem e U V → RadialMorseTest e U V →
        SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_1_unweighted e ho huw

/-- Centered radial second-variation gap on a normalized extremizer representative.
The pointwise bound holds for ALL `0 < α < n` with `α ≤ 2` (weighted and unweighted);
the uniform bound is for zero weights at each fixed `0 < α < n` with `α < 2`.
No nonradial kernel dimension or endpoint limits are asserted here. -/
theorem theorem_2_nondegeneracy_morse_index (n : ℕ) :
    (∀ (e : BareExponents n), IsLowOrder e →
      ∃ (U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ) (ψ : ℝ → ℝ),
        b < 1 ∧ IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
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
          IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧ RadialMorseTest e U₀ V₀ ∧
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

/-- **Theorem 3 (`paper/main.tex` Thm 3(i): Global Classification, `1 ≤ P, 1 ≤ Q, 0 < α < n, α ≤ 2`):**
Every positive finite-energy solution (weighted or unweighted, with no rearrangement or Morse
assumption) belongs to the single orbit of the extremizer potentials, with the explicit
optimizer-to-potential normalization exported directly. -/
theorem theorem_3_global_classification {n : ℕ} (e : BareExponents n)
    (hsup : IsSuperlinear e) (ho : IsLowOrder e) :
    ∃ U₀ V₀ F₀ G₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
      (let E := (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
       IsBarePotentialSystem e (fun x => E ^ (1 / (e.P + 1)) * F₀ x ^ (e.p - 1))
         (fun y => E ^ (1 / (e.Q + 1)) * G₀ y ^ (e.q - 1))) ∧
      (∀ U V, IsBarePotentialSystem e U V → SamePotentialOrbit e U₀ V₀ U V) ∧
      (∀ u₁ v₁ u₂ v₂, IsBareEulerLagrange e u₁ v₁ → IsBareEulerLagrange e u₂ v₂ →
        SameNormalizedOrbit e u₁ v₁ u₂ v₂) ∧
      (∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G) :=
  HlsLean.BareBridge.bare_theorem_3_global_classification e hsup ho

/-- Nonnegative real unit pairs satisfy `𝒟 ≤ 4 d²`.
With one optimizer slot fixed (`f =ᵐ F ∨ g =ᵐ G`), `𝒟 ≥ c d²` and `𝒟 ≥ c' L`.
Radial decreasing near-extremizers have a subsequence with `d² → 0`.
The last clauses concern sharpness of the scalar Mazur comparison on triples. -/
theorem theorem_4_bianchi_egnell_stability {n : ℕ} (e : BareExponents n) :
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
      bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g F G : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable f volume → AEMeasurable g volume → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 → eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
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
        C' * (2 * (y ^ (e.q / 2) - z ^ (e.q / 2)) ^ 2) < ((2 * |y - z| ^ e.q) ^ (1 / e.q)) ^ s) :=
  HlsLean.BareBridge.bare_theorem_4_bianchi_egnell_stability e

/-- Dimension dichotomy for the reduced conformal quotient in §7 (ALL `n ≥ 1`).
The limits of `c_best(t)/t` and `c_loc(t)/t` are outside this statement. -/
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
  HlsLean.BareBridge.bare_theorem_5_small_weight_dichotomy n hn

/-- Strict log-convexity on nonconstant affine segments and positive lower
quadratic support at interior points (ALL `0 < α < n`). The second derivative bound is conditional.
The `C¹` result below (`theorem_6b_sharp_constant_smooth_C1`) concerns `C¹` curves with locally
constant order `0 < α < n, α ≤ 2` and both `P` and `Q` at least one on a neighborhood. -/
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

/-- `C¹` dependence of `C_♯` and `log C_♯` along `C¹` curves with locally constant order
`0 < α < n, α ≤ 2` and `P, Q ≥ 1` on a neighborhood of `t`. -/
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

/-- Positive finite diagonal test function for every admissible `n, α`,
plus weighted and unweighted sublinear examples in dimension three. -/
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
