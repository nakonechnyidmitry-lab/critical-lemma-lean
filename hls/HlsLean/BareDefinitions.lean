import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import HlsLean.GlobalUniqueness

/-!
# Bare Top-Level Definitions & Non-Vacuity for Critical HLS and Stein–Weiss

This file defines the complete human-auditable top-level vocabulary for our formalization of
the critical Hardy–Littlewood–Sobolev (HLS) and doubly-weighted Stein–Weiss theorems.

## Auditability Guarantee
* **Sections 1–2** define `BareExponents`, `swKernel`, `swKernelENNReal`, `swFunctional`,
  `swFunctionalENNReal`, `sharpSWConstant`, `IsBareExtremal`, `IsBareEulerLagrange`,
  `IsBarePotentialSystem`, `IsRadialDecreasing`, `IsStrictlyRadialDecreasing`,
  `SameSymmetryOrbit`, `SameNormalizedOrbit`, `SamePotentialOrbit`, `IsCenteredNormalization`,
  `RadialMorseTest`, `bianchiEgnellDeficit`, `bareMazurMap`, `bareMazurDistSq`,
  `bareLpPowerDist`, and the regime predicates (`IsUnweightedSymmetric`, `IsWeighted`,
  `IsSublinear`, `IsSuperlinear`, `IsDiagonalLieb`, `IsFractional`, `IsLowOrder`) using
  standard Mathlib4 primitives and earlier bare definitions on `EuclideanSpace ℝ (Fin n)`
  with `MeasureTheory.volume` (extended Lebesgue integrals `∫⁻` in `ℝ≥0∞` are used for
  `sharpSWConstant` and `IsBareExtremal` to avoid Bochner non-integrability defaults).
* **Note on imports:** this file also imports project code (`HlsLean.GlobalUniqueness`) in order
  to provide the Section 4 API translation lemmas between `HlsLean.Bare` and `HlsLean.Global`.
  The public signatures in `HlsLean.Main` reference only Mathlib4 constants and Sections 1–2
  definitions from `HlsLean.Bare` (audited in `HlsLean/AxiomAuditAll.lean`).
* **Section 3** proves explicit **non-vacuity witnesses** from scratch:
  - `bareExponents_nonempty` (unweighted Lieb diagonal `p = q = 2n / (n + α)` for all `1 ≤ n`,
    `0 < α < n`),
  - `bareExponents_weighted_sublinear_nonempty` (explicit weighted sublinear witness with
    `β + γ > 0`, `min P Q < 1`, `α < 2`),
  - `bareExponents_unweighted_sublinear_nonempty` (explicit unweighted sublinear witness),
  - `liebBubble_witness` (`u_*(x) = (1 + ‖x‖²)^(-(n + α)/2)` is strictly positive, continuous,
    measurable, strictly radially decreasing, has `0 < ‖u_*‖_p < ∞`, and satisfies
    `0 < swFunctional u_* u_* < ∞` and `0 < swFunctionalENNReal u_* u_* < ∞`).
* **Section 4** provides the lossless equivalence `BareExponents n ≃ HlsLean.Global.Exponents n`
  and exact translation lemmas connecting every bare predicate to `HlsLean.Global` and
  `HlsLean.Stability`.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace HlsLean.Bare

/-! ## Section 1: Pure Bare Admissible Exponents -/

/-- Pure numerical admissibility parameters for the critical doubly-weighted Stein–Weiss
inequality on `ℝⁿ` (`1 ≤ n`, `0 < α < n`, `1 < p, q`, `0 ≤ β, γ`, `β + γ < α`,
`β < n(1 - 1/p)`, `γ < n(1 - 1/q)`, and scaling criticality
`1/p + 1/q + (n - α + β + γ)/n = 2`). -/
structure BareExponents (n : ℕ) where
  hn : 1 ≤ n
  α : ℝ
  p : ℝ
  q : ℝ
  β : ℝ
  γ : ℝ
  hα_pos : 0 < α
  hα_lt : α < n
  hp : 1 < p
  hq : 1 < q
  hβ : 0 ≤ β
  hγ : 0 ≤ γ
  hβγ_lt : β + γ < α
  hβ_lt : β < (n : ℝ) * (1 - 1 / p)
  hγ_lt : γ < (n : ℝ) * (1 - 1 / q)
  hcrit : 1 / p + 1 / q + ((n : ℝ) - α + β + γ) / (n : ℝ) = 2

namespace BareExponents

variable {n : ℕ} (e : BareExponents n)

@[ext]
theorem ext {e₁ e₂ : BareExponents n}
    (hα : e₁.α = e₂.α) (hp : e₁.p = e₂.p) (hq : e₁.q = e₂.q)
    (hβ : e₁.β = e₂.β) (hγ : e₁.γ = e₂.γ) : e₁ = e₂ := by
  cases e₁; cases e₂; simp only [mk.injEq]; exact ⟨hα, hp, hq, hβ, hγ⟩

/-- Dual nonlinearity exponent `P = 1 / (p - 1) > 0` (so `P + 1 = p'`). -/
def P : ℝ := 1 / (e.p - 1)

/-- Dual nonlinearity exponent `Q = 1 / (q - 1) > 0` (so `Q + 1 = q'`). -/
def Q : ℝ := 1 / (e.q - 1)

/-- Potential scaling exponent `a = n / (P + 1) = n(1 - 1/p)`. -/
def a : ℝ := (n : ℝ) / (e.P + 1)

/-- Potential scaling exponent `b = n / (Q + 1) = n(1 - 1/q)`. -/
def b : ℝ := (n : ℝ) / (e.Q + 1)

/-- Effective Stein–Weiss fractional order `δ = α - β - γ > 0`. -/
def δ : ℝ := e.α - e.β - e.γ

/-- Riesz singularity exponent `λ = n - α ∈ (0, n)`. -/
def lam : ℝ := (n : ℝ) - e.α

end BareExponents

/-! ## Section 2: Concrete Integral Functionals, Extremizers, PDE System, Orbits & Stability

Every definition in Sections 1–2 uses **only standard Mathlib4 primitives** on
`EuclideanSpace ℝ (Fin n)` equipped with Lebesgue measure `MeasureTheory.volume`. -/

/-- The doubly-weighted critical Stein–Weiss kernel on `ℝⁿ × ℝⁿ`:
`K_{α,β,γ}(x, y) = ‖x‖^(-β) * ‖x - y‖^(-(n - α)) * ‖y‖^(-γ)`. -/
def swKernel (n : ℕ) (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-β) * ‖x - y‖ ^ (-(n : ℝ) + α) * ‖y‖ ^ (-γ)

/-- Extended nonnegative (`ℝ≥0∞`) Stein–Weiss kernel on `ℝⁿ × ℝⁿ`, avoiding any Bochner
non-integrability default values. -/
def swKernelENNReal (n : ℕ) (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ‖x‖ₑ ^ (-β) * ‖x - y‖ₑ ^ (-(n : ℝ) + α) * ‖y‖ₑ ^ (-γ)

/-- The concrete bilinear Stein–Weiss integral functional on `ℝⁿ`:
`ℐ_{α,β,γ}(f, g) = ∫ x, ∫ y, f(x) * g(y) * ‖x‖^(-β) * ‖x - y‖^(-(n - α)) * ‖y‖^(-γ) dy dx`.
Intended on admissible `MemLp` inputs; the real Bochner integral alone does not validate
arbitrary input functions. -/
def swFunctional (n : ℕ) (α β γ : ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, ∫ y, f x * g y * swKernel n α β γ x y

/-- The concrete extended-real (`ℝ≥0∞`) Stein–Weiss integral functional on `ℝⁿ`:
`∫⁻ x, ∫⁻ y, f(x) * g(y) * swKernelENNReal n α β γ x y`. -/
def swFunctionalENNReal (n : ℕ) (α β γ : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, f x * g y * swKernelENNReal n α β γ x y

/-- The exact sharp Stein–Weiss constant `C_♯(n, α; p, q, β, γ) ∈ ℝ≥0∞`, defined as the
supremum of `swFunctionalENNReal` over all measurable nonnegative `f, g : ℝⁿ → ℝ` with
unit norms `eLpNorm f p volume = 1` and `eLpNorm g q volume = 1`. -/
def sharpSWConstant {n : ℕ} (e : BareExponents n) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (_ : Measurable f) (_ : Measurable g)
    (_ : ∀ x, 0 ≤ f x) (_ : ∀ x, 0 ≤ g x)
    (_ : eLpNorm f (ENNReal.ofReal e.p) volume = 1)
    (_ : eLpNorm g (ENNReal.ofReal e.q) volume = 1),
    swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))

/-- A nonnegative unit pair `(f, g) ∈ L^p(ℝⁿ) × L^q(ℝⁿ)` is an extremizer of the sharp
Stein–Weiss inequality if it attains `sharpSWConstant e` (in `ℝ≥0∞`, ruling out any
Bochner non-integrability loophole). -/
def IsBareExtremal {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ g x) ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
  swFunctionalENNReal n e.α e.β e.γ
    (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
    sharpSWConstant e

/-- Positive finite-energy solutions `(u, v) ∈ L^p(ℝⁿ) × L^q(ℝⁿ)` of the coupled critical
Stein–Weiss Euler–Lagrange integral system
`u(x)^(p - 1) = |x|^(-β) ∫ |x - y|^{-(n - α)} |y|^(-γ) v(y) dy`,
`v(x)^(q - 1) = |x|^(-γ) ∫ |x - y|^{-(n - α)} |y|^(-β) u(y) dy`. -/
def IsBareEulerLagrange {n : ℕ} (e : BareExponents n)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ᵐ x, 0 < u x ∧ 0 < v x) ∧
  MemLp u (ENNReal.ofReal e.p) volume ∧
  MemLp v (ENNReal.ofReal e.q) volume ∧
  (∀ᵐ x, u x ^ (e.p - 1) = ∫ y, swKernel n e.α e.β e.γ x y * v y) ∧
  (∀ᵐ x, v x ^ (e.q - 1) = ∫ y, swKernel n e.α e.γ e.β x y * u y)

/-- Equivalent coefficient-one potential form `(U, V) ∈ L^{P+1}(ℝⁿ) × L^{Q+1}(ℝⁿ)`
(`U = u^(p-1)`, `V = v^(q-1)`, `P = 1/(p-1)`, `Q = 1/(q-1)`) of the critical Stein–Weiss
integral system:
`U(x) = |x|^(-β) ∫ |x - y|^{-(n - α)} |y|^(-γ) V(y)^Q dy`,
`V(x) = |x|^(-γ) ∫ |x - y|^{-(n - α)} |y|^(-β) U(y)^P dy`. -/
def IsBarePotentialSystem {n : ℕ} (e : BareExponents n)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ᵐ x, 0 < U x ∧ 0 < V x) ∧
  MemLp U (ENNReal.ofReal (e.P + 1)) volume ∧
  MemLp V (ENNReal.ofReal (e.Q + 1)) volume ∧
  (∀ᵐ x, U x = ∫ y, swKernel n e.α e.β e.γ x y * V y ^ e.Q) ∧
  (∀ᵐ x, V x = ∫ y, swKernel n e.α e.γ e.β x y * U y ^ e.P)

/-- `f : ℝⁿ → ℝ` is radial and nonincreasing off the origin (allowing a pole at `0` when
`β > 0` or `γ > 0`). -/
def IsRadialDecreasing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → f x = f y) ∧
  (∀ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)

/-- `f : ℝⁿ → ℝ` is radial and strictly decreasing off the origin. -/
def IsStrictlyRadialDecreasing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → f x = f y) ∧
  (∀ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖x‖ < ‖y‖ → f y < f x)

/-- Two pairs `(f₁, g₁)` and `(f₂, g₂)` lie in the same symmetry orbit of the critical
Stein–Weiss problem: common positive dilation `lam > 0`, positive amplitude scalars
`c₁, c₂ > 0`, and common translation `x₀ ∈ ℝⁿ` (forced to `0` whenever `β + γ > 0`). -/
def SameSymmetryOrbit {n : ℕ} (e : BareExponents n)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (lam c₁ c₂ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
    0 < lam ∧ 0 < c₁ ∧ 0 < c₂ ∧
    (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, f₂ x = c₁ * f₁ (lam • (x - x₀))) ∧
    (∀ᵐ x, g₂ x = c₂ * g₁ (lam • (x - x₀)))

/-- Norm-preserving geometric symmetry orbit in `L^p(ℝⁿ) × L^q(ℝⁿ)`:
`f₂(x) = lam^(n/p) * f₁(lam • (x - x₀))`, `g₂(x) = lam^(n/q) * g₁(lam • (x - x₀))` a.e.,
with `x₀ = 0` whenever `β + γ > 0`. -/
def SameNormalizedOrbit {n : ℕ} (e : BareExponents n)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
    0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, f₂ x = lam ^ ((n : ℝ) / e.p) * f₁ (lam • (x - x₀))) ∧
    (∀ᵐ x, g₂ x = lam ^ ((n : ℝ) / e.q) * g₁ (lam • (x - x₀)))

/-- Coefficient-one potential symmetry orbit in `L^{P+1}(ℝⁿ) × L^{Q+1}(ℝⁿ)`:
`U₂(x) = lam^a * U₁(lam • (x - x₀))`, `V₂(x) = lam^b * V₁(lam • (x - x₀))` a.e.,
with `x₀ = 0` whenever `β + γ > 0`. -/
def SamePotentialOrbit {n : ℕ} (e : BareExponents n)
    (U₁ V₁ U₂ V₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
    0 < lam ∧ (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, U₂ x = lam ^ e.a * U₁ (lam • (x - x₀))) ∧
    (∀ᵐ x, V₂ x = lam ^ e.b * V₁ (lam • (x - x₀)))

/-- Centered radial normalization linking a coefficient-one potential pair `(U, V)` to its
unit-norm density pair `(F, G)`: `(U, V)` is radial about `0`, and `F = m^(-1/p) U^P`,
`G = m^(-1/q) V^Q` a.e. where `m = ∫ U^(P+1)`. -/
def IsCenteredNormalization {n : ℕ} (e : BareExponents n)
    (U V F G : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let m := ∫ x, U x ^ (e.P + 1)
  (∀ x y, ‖x‖ = ‖y‖ → U x = U y ∧ V x = V y) ∧
  ∀ᵐ x, F x = m ^ (-(1 / e.p)) * U x ^ e.P ∧ G x = m ^ (-(1 / e.q)) * V x ^ e.Q

/-- Centered radial second-variation (Morse-index-1) test for a potential pair `(U, V)`:
there exists a center `x₀` (forced to `0` when `β + γ > 0`) about which `U` is antipodally
symmetric and every bounded measurable centered radial test `h ‖· - x₀‖` satisfies
`P * Q * ∫ (S^*(U^P h) / V)^2 V^{Q+1} ≤ ∫ h^2 U^{P+1}`. -/
def RadialMorseTest {n : ℕ} (e : BareExponents n)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ x₀ : EuclideanSpace ℝ (Fin n), (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ y, U (y + x₀) = U (-y + x₀)) ∧
    ∀ h : ℝ → ℝ, Measurable h → (∃ B : ℝ, ∀ r, |h r| ≤ B) →
      (∫ y, h ‖y - x₀‖ * U y ^ (e.P + 1)) = 0 →
      e.P * e.Q * (∫ z, ((∫ y, swKernel n e.α e.γ e.β z y *
        (U y ^ e.P * h ‖y - x₀‖)) / V z) ^ 2 * V z ^ (e.Q + 1)) ≤
      ∫ y, h ‖y - x₀‖ ^ 2 * U y ^ (e.P + 1)

-- Use the real functional on admissible MemLp inputs. The deficit and distances
-- below are intended for nonnegative measurable unit pairs up to a.e. equality;
-- the real Bochner integrals alone do not validate arbitrary input functions.

/-- The exact Bianchi–Egnell stability deficit `𝒟(f, g) = 1 - |ℐ_{α,β,γ}(f, g)| / C_♯`. -/
def bianchiEgnellDeficit {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  1 - |swFunctional n e.α e.β e.γ f g| / (sharpSWConstant e).toReal

/-- Dilation-equivariant Mazur map `M_p(t) = |t|^(p/2 - 1) * t` (`M_p(0) = 0`), mapping the
unit sphere of `L^p(ℝⁿ)` homeomorphically to the unit sphere of `L²(ℝⁿ)`. -/
def bareMazurMap (p t : ℝ) : ℝ :=
  |t| ^ (p / 2 - 1) * t

/-- Squared `L² ⊕ L²` Mazur distance from `(f, g)` to the bare optimizer manifold:
`inf_{(F, G) extremal} (∫ |M_p(f) - M_p(F)|² + ∫ |M_q(g) - M_q(G)|²)`. -/
def bareMazurDistSq {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ F G : EuclideanSpace ℝ (Fin n) → ℝ, IsBareExtremal e F G ∧
    d = (∫ x, (bareMazurMap e.p (f x) - bareMazurMap e.p (F x)) ^ 2) +
        (∫ x, (bareMazurMap e.q (g x) - bareMazurMap e.q (G x)) ^ 2)}

/-- Optimal-power `L^p × L^q` distance from `(f, g)` to the bare optimizer manifold:
`inf_{(F, G) extremal} (‖f - F‖_p^(max 2 p) + ‖g - G‖_q^(max 2 q))`. -/
def bareLpPowerDist {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ F G : EuclideanSpace ℝ (Fin n) → ℝ, IsBareExtremal e F G ∧
    d = ((∫ x, |f x - F x| ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
        ((∫ x, |g x - G x| ^ e.q) ^ (1 / e.q)) ^ max 2 e.q}

/-- Unweighted (translation-symmetric) HLS regime: `β = 0 ∧ γ = 0`. -/
def IsUnweightedSymmetric {n : ℕ} (e : BareExponents n) : Prop :=
  e.β = 0 ∧ e.γ = 0

/-- Genuinely weighted Stein–Weiss regime (translation symmetry broken): `0 < β + γ`. -/
def IsWeighted {n : ℕ} (e : BareExponents n) : Prop :=
  0 < e.β + e.γ

/-- Sublinear nonlinearity regime: `min P Q < 1` (equivalently `max p q > 2`). -/
def IsSublinear {n : ℕ} (e : BareExponents n) : Prop :=
  min e.P e.Q < 1

/-- Superlinear / convex-power regime: `1 ≤ P ∧ 1 ≤ Q` (equivalently `p ≤ 2 ∧ q ≤ 2`). -/
def IsSuperlinear {n : ℕ} (e : BareExponents n) : Prop :=
  1 ≤ e.P ∧ 1 ≤ e.Q

/-- Lieb's unweighted diagonal regime: `β = 0 ∧ γ = 0 ∧ p = q`. -/
def IsDiagonalLieb {n : ℕ} (e : BareExponents n) : Prop :=
  e.β = 0 ∧ e.γ = 0 ∧ e.p = e.q

/-- Fractional sub-Newtonian order regime: `α < min 2 n`. -/
def IsFractional {n : ℕ} (e : BareExponents n) : Prop :=
  e.α < min 2 (n : ℝ)

/-- Low-order regime `α ≤ 2` (covering both fractional `α < 2` and Newtonian `α = 2`). -/
def IsLowOrder {n : ℕ} (e : BareExponents n) : Prop :=
  e.α ≤ 2

/-! ### Derived Algebraic Consequences & Elementary Properties of the Bare Definitions -/

namespace BareExponents

variable {n : ℕ} (e : BareExponents n)

theorem nat_dim_pos (e : BareExponents n) : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one e.hn
theorem dim_pos (e : BareExponents n) : (0 : ℝ) < (n : ℝ) := by exact_mod_cast e.nat_dim_pos
theorem p_pos : 0 < e.p := zero_lt_one.trans e.hp
theorem q_pos : 0 < e.q := zero_lt_one.trans e.hq
theorem P_pos : 0 < e.P := one_div_pos.mpr (sub_pos.mpr e.hp)
theorem Q_pos : 0 < e.Q := one_div_pos.mpr (sub_pos.mpr e.hq)
theorem δ_pos : 0 < e.δ := by unfold δ; linarith [e.hβγ_lt]
theorem lam_pos : 0 < e.lam := sub_pos.mpr e.hα_lt

theorem p_conj_eq : e.P + 1 = e.p / (e.p - 1) := by
  unfold P
  have hp1 : e.p - 1 ≠ 0 := (sub_pos.mpr e.hp).ne'
  field_simp [hp1]
  ring

theorem q_conj_eq : e.Q + 1 = e.q / (e.q - 1) := by
  unfold Q
  have hq1 : e.q - 1 ≠ 0 := (sub_pos.mpr e.hq).ne'
  field_simp [hq1]
  ring

theorem a_eq : e.a = (n : ℝ) * (1 - 1 / e.p) := by
  unfold a
  rw [e.p_conj_eq]
  have hp0 : e.p ≠ 0 := e.p_pos.ne'
  have hp1 : e.p - 1 ≠ 0 := (sub_pos.mpr e.hp).ne'
  field_simp [hp0, hp1]

theorem b_eq : e.b = (n : ℝ) * (1 - 1 / e.q) := by
  unfold b
  rw [e.q_conj_eq]
  have hq0 : e.q ≠ 0 := e.q_pos.ne'
  have hq1 : e.q - 1 ≠ 0 := (sub_pos.mpr e.hq).ne'
  field_simp [hq0, hq1]

theorem A_pos : 0 < e.a - e.β := by
  rw [e.a_eq]; exact sub_pos.mpr e.hβ_lt

theorem B_pos : 0 < e.b - e.γ := by
  rw [e.b_eq]; exact sub_pos.mpr e.hγ_lt

theorem inv_p_add_inv_q_eq : 1 / e.p + 1 / e.q = 1 + e.δ / (n : ℝ) := by
  unfold δ
  have hn0 : (n : ℝ) ≠ 0 := e.dim_pos.ne'
  have hc := e.hcrit
  have hrew : ((n : ℝ) - e.α + e.β + e.γ) / (n : ℝ) =
      1 - (e.α - e.β - e.γ) / (n : ℝ) := by
    field_simp [hn0]; ring
  linarith

theorem inv_p_add_inv_q_gt_one : 1 < 1 / e.p + 1 / e.q := by
  rw [e.inv_p_add_inv_q_eq]
  exact lt_add_of_pos_right 1 (div_pos e.δ_pos e.dim_pos)

theorem PQ_sub_one : e.P * e.Q - 1 = (e.δ / (n : ℝ)) * (e.P + 1) * (e.Q + 1) := by
  have hp0 : e.p ≠ 0 := e.p_pos.ne'
  have hq0 : e.q ≠ 0 := e.q_pos.ne'
  have hp1 : e.p - 1 ≠ 0 := (sub_pos.mpr e.hp).ne'
  have hq1 : e.q - 1 ≠ 0 := (sub_pos.mpr e.hq).ne'
  have hsum : e.δ / (n : ℝ) = 1 / e.p + 1 / e.q - 1 := by linarith [e.inv_p_add_inv_q_eq]
  rw [hsum, e.p_conj_eq, e.q_conj_eq]
  unfold P Q
  field_simp [hp0, hq0, hp1, hq1]
  ring

/-- Derived supercriticality `P * Q > 1` (proved from the bare admissibility conditions,
not assumed as an extra field). -/
theorem PQ_gt_one : 1 < e.P * e.Q := by
  have hpos : 0 < (e.δ / (n : ℝ)) * (e.P + 1) * (e.Q + 1) :=
    mul_pos (mul_pos (div_pos e.δ_pos e.dim_pos) (by linarith [e.P_pos]))
      (by linarith [e.Q_pos])
  linarith [e.PQ_sub_one]

theorem min_pq_lt_two : min e.p e.q < 2 := by
  by_contra! h
  obtain ⟨hp2, hq2⟩ := le_min_iff.mp h
  have h1 : 1 / e.p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h2 : 1 / e.q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  linarith [e.inv_p_add_inv_q_gt_one]

/-- Transposed Stein–Weiss exponents swapping `(p, β) ↔ (q, γ)`. -/
def swap : BareExponents n where
  hn := e.hn
  α := e.α
  p := e.q
  q := e.p
  β := e.γ
  γ := e.β
  hα_pos := e.hα_pos
  hα_lt := e.hα_lt
  hp := e.hq
  hq := e.hp
  hβ := e.hγ
  hγ := e.hβ
  hβγ_lt := by linarith [e.hβγ_lt]
  hβ_lt := e.hγ_lt
  hγ_lt := e.hβ_lt
  hcrit := by
    have heq : ((n : ℝ) - e.α + e.γ + e.β) = ((n : ℝ) - e.α + e.β + e.γ) := by ring
    rw [heq]
    linarith [e.hcrit]

end BareExponents

theorem IsStrictlyRadialDecreasing.isRadialDecreasing {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsStrictlyRadialDecreasing f) :
    IsRadialDecreasing f := by
  refine ⟨h.1, fun x y hx hle => ?_⟩
  rcases hle.eq_or_lt with heq | hlt
  · exact (h.1 x y heq).ge
  · exact (h.2 x y hx hlt).le

theorem IsDiagonalLieb.eq_two_n_div {n : ℕ} {e : BareExponents n} (h : IsDiagonalLieb e) :
    e.p = 2 * (n : ℝ) / ((n : ℝ) + e.α) ∧ e.q = 2 * (n : ℝ) / ((n : ℝ) + e.α) := by
  rcases h with ⟨hβ, hγ, hpq⟩
  have hn0 : (n : ℝ) ≠ 0 := e.dim_pos.ne'
  have hp0 : e.p ≠ 0 := e.p_pos.ne'
  have hna : (n : ℝ) + e.α ≠ 0 := (add_pos e.dim_pos e.hα_pos).ne'
  have hc := e.hcrit
  rw [hβ, hγ, hpq] at hc
  have hq : e.q = 2 * (n : ℝ) / ((n : ℝ) + e.α) := by
    have hq0 : e.q ≠ 0 := e.q_pos.ne'
    field_simp [hq0, hn0, hna] at hc ⊢
    linarith
  exact ⟨hpq.trans hq, hq⟩

theorem SameNormalizedOrbit.toSameSymmetryOrbit {n : ℕ} {e : BareExponents n}
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : SameNormalizedOrbit e f₁ g₁ f₂ g₂) : SameSymmetryOrbit e f₁ g₁ f₂ g₂ := by
  obtain ⟨lam, x₀, hlam, hx₀, hf, hg⟩ := h
  exact ⟨lam, lam ^ ((n : ℝ) / e.p), lam ^ ((n : ℝ) / e.q), x₀, hlam,
    Real.rpow_pos_of_pos hlam _, Real.rpow_pos_of_pos hlam _, hx₀, hf, hg⟩

theorem SamePotentialOrbit.toSameSymmetryOrbit {n : ℕ} {e : BareExponents n}
    {U₁ V₁ U₂ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : SamePotentialOrbit e U₁ V₁ U₂ V₂) : SameSymmetryOrbit e U₁ V₁ U₂ V₂ := by
  obtain ⟨lam, x₀, hlam, hx₀, hU, hV⟩ := h
  exact ⟨lam, lam ^ e.a, lam ^ e.b, x₀, hlam,
    Real.rpow_pos_of_pos hlam _, Real.rpow_pos_of_pos hlam _, hx₀, hU, hV⟩

theorem SameSymmetryOrbit.refl {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : SameSymmetryOrbit e f g f g :=
  ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, fun _ => rfl,
    ae_of_all _ (fun x => by simp), ae_of_all _ (fun x => by simp)⟩

private lemma ae_comp_affine_equiv {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ᵐ x, P x) : ∀ᵐ x, P (lam • (x - x₀)) := by
  have h1 : ∀ᵐ y, P (lam • y) := by
    have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
      hlam.ne').ae hP
    exact hq
  have h2 := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀).quasiMeasurePreserving.ae h1
  exact h2

theorem SameSymmetryOrbit.symm {n : ℕ} {e : BareExponents n}
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : SameSymmetryOrbit e f₁ g₁ f₂ g₂) : SameSymmetryOrbit e f₂ g₂ f₁ g₁ := by
  obtain ⟨lam, c₁, c₂, x₀, hlam, hc₁, hc₂, hx₀, hf, hg⟩ := h
  refine ⟨lam⁻¹, c₁⁻¹, c₂⁻¹, -(lam • x₀), inv_pos.mpr hlam, inv_pos.mpr hc₁, inv_pos.mpr hc₂,
    fun hw => by simp [hx₀ hw], ?_, ?_⟩
  · filter_upwards [ae_comp_affine_equiv (inv_pos.mpr hlam) (-(lam • x₀)) hf] with x hx
    have hpt : lam • (lam⁻¹ • (x - -(lam • x₀)) - x₀) = x := by
      rw [sub_neg_eq_add, smul_sub, smul_inv_smul₀ hlam.ne', add_sub_cancel_right]
    rw [hpt] at hx
    rw [hx, inv_mul_cancel_left₀ hc₁.ne']
  · filter_upwards [ae_comp_affine_equiv (inv_pos.mpr hlam) (-(lam • x₀)) hg] with x hx
    have hpt : lam • (lam⁻¹ • (x - -(lam • x₀)) - x₀) = x := by
      rw [sub_neg_eq_add, smul_sub, smul_inv_smul₀ hlam.ne', add_sub_cancel_right]
    rw [hpt] at hx
    rw [hx, inv_mul_cancel_left₀ hc₂.ne']

theorem SameSymmetryOrbit.trans {n : ℕ} {e : BareExponents n}
    {f₁ g₁ f₂ g₂ f₃ g₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁₂ : SameSymmetryOrbit e f₁ g₁ f₂ g₂)
    (h₂₃ : SameSymmetryOrbit e f₂ g₂ f₃ g₃) : SameSymmetryOrbit e f₁ g₁ f₃ g₃ := by
  obtain ⟨lam₁, a₁, b₁, x₁, hlam₁, ha₁, hb₁, hx₁, hf₁, hg₁⟩ := h₁₂
  obtain ⟨lam₂, a₂, b₂, x₂, hlam₂, ha₂, hb₂, hx₂, hf₂, hg₂⟩ := h₂₃
  refine ⟨lam₁ * lam₂, a₂ * a₁, b₂ * b₁, x₂ + lam₂⁻¹ • x₁,
    mul_pos hlam₁ hlam₂, mul_pos ha₂ ha₁, mul_pos hb₂ hb₁,
    fun hw => by simp [hx₁ hw, hx₂ hw], ?_, ?_⟩
  · filter_upwards [hf₂, ae_comp_affine_equiv hlam₂ x₂ hf₁] with x h2 h1
    rw [h2, h1, ← mul_assoc]
    congr 2
    rw [sub_add_eq_sub_sub, mul_smul]
    congr 1
    rw [smul_sub lam₂ (x - x₂), smul_inv_smul₀ hlam₂.ne']
  · filter_upwards [hg₂, ae_comp_affine_equiv hlam₂ x₂ hg₁] with x h2 h1
    rw [h2, h1, ← mul_assoc]
    congr 2
    rw [sub_add_eq_sub_sub, mul_smul]
    congr 1
    rw [smul_sub lam₂ (x - x₂), smul_inv_smul₀ hlam₂.ne']

/-- Any `AEMeasurable`, a.e.-nonnegative unit pair `(f, g)` also satisfies the sharp
upper bound `swFunctionalENNReal ≤ sharpSWConstant e` (showing `sharpSWConstant` is
insensitive to passing from everywhere-measurable nonnegative functions to a.e. ones). -/
theorem swFunctionalENNReal_le_sharpSWConstant_of_ae {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_m : AEMeasurable f volume) (hg_m : AEMeasurable g volume)
    (hf_nn : ∀ᵐ x, 0 ≤ f x) (hg_nn : ∀ᵐ x, 0 ≤ g x)
    (hf_norm : eLpNorm f (ENNReal.ofReal e.p) volume = 1)
    (hg_norm : eLpNorm g (ENNReal.ofReal e.q) volume = 1) :
    swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) ≤
      sharpSWConstant e := by
  let f' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => max (hf_m.mk f x) 0
  let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun y => max (hg_m.mk g y) 0
  have hf'_m : Measurable f' := hf_m.measurable_mk.max measurable_const
  have hg'_m : Measurable g' := hg_m.measurable_mk.max measurable_const
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x => le_max_right _ _
  have hg'_nn : ∀ y, 0 ≤ g' y := fun y => le_max_right _ _
  have hf_eq : f =ᵐ[volume] f' := by
    filter_upwards [hf_m.ae_eq_mk, hf_nn] with x hmk hnn
    dsimp only [f']
    rw [← hmk, max_eq_left hnn]
  have hg_eq : g =ᵐ[volume] g' := by
    filter_upwards [hg_m.ae_eq_mk, hg_nn] with y hmk hnn
    dsimp only [g']
    rw [← hmk, max_eq_left hnn]
  have hf'_norm : eLpNorm f' (ENNReal.ofReal e.p) volume = 1 :=
    (eLpNorm_congr_ae hf_eq.symm).trans hf_norm
  have hg'_norm : eLpNorm g' (ENNReal.ofReal e.q) volume = 1 :=
    (eLpNorm_congr_ae hg_eq.symm).trans hg_norm
  have hval : swFunctionalENNReal n e.α e.β e.γ
      (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
      swFunctionalENNReal n e.α e.β e.γ
        (fun x => ENNReal.ofReal (f' x)) (fun y => ENNReal.ofReal (g' y)) := by
    unfold swFunctionalENNReal
    refine lintegral_congr_ae ?_
    filter_upwards [hf_eq] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hg_eq] with y hy
    rw [hx, hy]
  rw [hval]
  unfold sharpSWConstant
  exact le_iSup_of_le f' <| le_iSup_of_le g' <| le_iSup_of_le hf'_m <| le_iSup_of_le hg'_m <|
    le_iSup_of_le hf'_nn <| le_iSup_of_le hg'_nn <| le_iSup_of_le hf'_norm <|
    le_iSup_of_le hg'_norm le_rfl

/-- For unit-norm pairs in `L^p × L^q`, `SameSymmetryOrbit` automatically pins the positive
scalars `c₁ = lam^(n/p)`, `c₂ = lam^(n/q)` and is equivalent to `SameNormalizedOrbit`. -/
theorem sameSymmetryOrbit_iff_normalized_of_unit {n : ℕ} {e : BareExponents n}
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : MemLp f₁ (ENNReal.ofReal e.p) volume)
    (hg₁ : MemLp g₁ (ENNReal.ofReal e.q) volume)
    (hf₂ : MemLp f₂ (ENNReal.ofReal e.p) volume)
    (hg₂ : MemLp g₂ (ENNReal.ofReal e.q) volume)
    (hnf₁ : eLpNorm f₁ (ENNReal.ofReal e.p) volume = 1)
    (hng₁ : eLpNorm g₁ (ENNReal.ofReal e.q) volume = 1)
    (hnf₂ : eLpNorm f₂ (ENNReal.ofReal e.p) volume = 1)
    (hng₂ : eLpNorm g₂ (ENNReal.ofReal e.q) volume = 1) :
    SameSymmetryOrbit e f₁ g₁ f₂ g₂ ↔ SameNormalizedOrbit e f₁ g₁ f₂ g₂ := by
  refine ⟨?_, SameNormalizedOrbit.toSameSymmetryOrbit⟩
  rintro ⟨lam, c₁, c₂, x₀, hlam, hc₁, hc₂, hx₀, hf, hg⟩
  have pin : ∀ {p c : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ},
      0 < p → 0 < c →
      MemLp u (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal p) volume →
      eLpNorm u (ENNReal.ofReal p) volume = 1 → eLpNorm v (ENNReal.ofReal p) volume = 1 →
      (∀ᵐ x, v x = c * u (lam • (x - x₀))) → c = lam ^ ((n : ℝ) / p) := by
    intro p c u v hp hc hu hv hnu hnv huv
    have hint_one : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ},
        MemLp w (ENNReal.ofReal p) volume → eLpNorm w (ENNReal.ofReal p) volume = 1 →
        (∫ x, |w x| ^ p) = 1 := by
      intro w hw hnw
      have h0 : 0 ≤ ∫ x, |w x| ^ p := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
      have heq := hw.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top
      rw [hnw, ENNReal.toReal_ofReal hp.le] at heq
      have h1 : (1 : ℝ) = ((∫ x, |w x| ^ p) ^ (1 / p)) := by
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)] using
          congrArg ENNReal.toReal heq
      have h2 := congrArg (fun t : ℝ => t ^ p) h1
      simpa [Real.one_rpow, Real.rpow_inv_rpow h0 hp.ne'] using h2.symm
    have hvu : (∫ x, |v x| ^ p) = 1 := hint_one hv hnv
    have huu : (∫ x, |u x| ^ p) = 1 := hint_one hu hnu
    have hcomp : (∫ x, |v x| ^ p) = c ^ p * lam ^ (-(n : ℝ)) * ∫ y, |u y| ^ p := by
      have hrew : (∫ x, |v x| ^ p) = ∫ x, c ^ p * |u (lam • (x - x₀))| ^ p := by
        refine integral_congr_ae ?_
        filter_upwards [huv] with x hx
        rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
      rw [hrew, integral_const_mul]
      have htr : (∫ x, |u (lam • (x - x₀))| ^ p) = ∫ y, |u (lam • y)| ^ p :=
        integral_sub_right_eq_self (fun y => |u (lam • y)| ^ p) x₀
      rw [htr, Measure.integral_comp_smul_of_nonneg (hR := hlam.le)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun y => |u y| ^ p) lam,
        finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
        Real.rpow_neg hlam.le, Real.rpow_natCast]
    rw [hvu, huu, mul_one] at hcomp
    have hcp : c ^ p = lam ^ (n : ℝ) := by
      have hlamn : 0 < lam ^ n := pow_pos hlam n
      rw [Real.rpow_neg hlam.le, Real.rpow_natCast] at hcomp
      have := congrArg (· * lam ^ n) hcomp.symm
      rw [mul_assoc, inv_mul_cancel₀ hlamn.ne', mul_one, one_mul] at this
      simpa [Real.rpow_natCast] using this
    have := congrArg (fun t : ℝ => t ^ (1 / p)) hcp
    rw [← Real.rpow_mul hc.le, ← Real.rpow_mul hlam.le, mul_one_div_cancel hp.ne',
      Real.rpow_one, mul_one_div] at this
    exact this
  have h1 := pin e.p_pos hc₁ hf₁ hf₂ hnf₁ hnf₂ hf
  have h2 := pin e.q_pos hc₂ hg₁ hg₂ hng₁ hng₂ hg
  exact ⟨lam, x₀, hlam, hx₀, by simpa only [h1] using hf, by simpa only [h2] using hg⟩

/-! ## Section 3: Explicit Non-Vacuity Witnesses (Proved From Scratch, Zero `sorry`) -/

/-- The canonical unweighted Lieb diagonal exponents `p = q = 2n / (n + α)`, `β = γ = 0`,
for any dimension `n ≥ 1` and fractional order `0 < α < n`. -/
def liebDiagonalExponents (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hαn : α < n) :
    BareExponents n where
  hn := hn
  α := α
  p := 2 * (n : ℝ) / ((n : ℝ) + α)
  q := 2 * (n : ℝ) / ((n : ℝ) + α)
  β := 0
  γ := 0
  hα_pos := hα0
  hα_lt := hαn
  hp := by
    have hna : 0 < (n : ℝ) + α := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [one_lt_div hna]
    linarith
  hq := by
    have hna : 0 < (n : ℝ) + α := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [one_lt_div hna]
    linarith
  hβ := le_rfl
  hγ := le_rfl
  hβγ_lt := by simpa using hα0
  hβ_lt := by
    have hn' : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hna : 0 < (n : ℝ) + α := add_pos hn' hα0
    have hp : 1 < 2 * (n : ℝ) / ((n : ℝ) + α) := by rw [one_lt_div hna]; linarith
    have h1p : 1 / (2 * (n : ℝ) / ((n : ℝ) + α)) < 1 := (div_lt_one (zero_lt_one.trans hp)).mpr hp
    exact mul_pos hn' (sub_pos.mpr h1p)
  hγ_lt := by
    have hn' : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hna : 0 < (n : ℝ) + α := add_pos hn' hα0
    have hp : 1 < 2 * (n : ℝ) / ((n : ℝ) + α) := by rw [one_lt_div hna]; linarith
    have h1p : 1 / (2 * (n : ℝ) / ((n : ℝ) + α)) < 1 := (div_lt_one (zero_lt_one.trans hp)).mpr hp
    exact mul_pos hn' (sub_pos.mpr h1p)
  hcrit := by
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hna : (n : ℝ) + α ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hn', hna]
    ring

theorem liebDiagonalExponents_isDiagonalLieb (n : ℕ) (hn : 1 ≤ n) (α : ℝ)
    (hα0 : 0 < α) (hαn : α < n) :
    IsDiagonalLieb (liebDiagonalExponents n hn α hα0 hαn) :=
  ⟨rfl, rfl, rfl⟩

/-- **Non-Vacuity Witness 1:** For every dimension `n ≥ 1` and every `0 < α < n`, the
admissible critical Stein–Weiss domain `BareExponents n` is nonempty (witnessed by Lieb's
exact unweighted diagonal `p = q = 2n / (n + α)`). -/
theorem bareExponents_nonempty (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hαn : α < n) :
    Nonempty (BareExponents n) :=
  ⟨liebDiagonalExponents n hn α hα0 hαn⟩

/-- **Non-Vacuity Witness 2 (Weighted Sublinear Fractional Regime):**
Explicit concrete rational witness `n = 3, α = 1, p = 3, q = 6/5, β = γ = 1/4` satisfying
every admissibility condition of `BareExponents 3`, with genuinely positive weights
`β + γ = 1/2 > 0`, fractional order `α = 1 < 2`, and sublinear exponent
`min P Q = min (1/2) 5 = 1/2 < 1`. -/
theorem bareExponents_weighted_sublinear_nonempty :
    ∃ e : BareExponents 3, 0 < e.β + e.γ ∧ IsSublinear e ∧ e.α < 2 := by
  let e : BareExponents 3 :=
    { hn := by decide
      α := 1
      p := 3
      q := 6 / 5
      β := 1 / 4
      γ := 1 / 4
      hα_pos := by norm_num
      hα_lt := by norm_num
      hp := by norm_num
      hq := by norm_num
      hβ := by norm_num
      hγ := by norm_num
      hβγ_lt := by norm_num
      hβ_lt := by norm_num
      hγ_lt := by norm_num
      hcrit := by norm_num }
  refine ⟨e, by norm_num [e], ?_, by norm_num [e]⟩
  change min (1 / ((3 : ℝ) - 1)) (1 / ((6 : ℝ) / 5 - 1)) < 1
  norm_num

/-- **Non-Vacuity Witness 2b (Unweighted Sublinear Fractional Regime):**
Explicit concrete rational witness `n = 3, α = 1, p = 5/2, q = 15/14, β = γ = 0` with
`min P Q = 2/3 < 1` and `α = 1 < 2`. -/
theorem bareExponents_unweighted_sublinear_nonempty :
    ∃ e : BareExponents 3, IsUnweightedSymmetric e ∧ IsSublinear e ∧ e.α < 2 := by
  let e : BareExponents 3 :=
    { hn := by decide
      α := 1
      p := 5 / 2
      q := 15 / 14
      β := 0
      γ := 0
      hα_pos := by norm_num
      hα_lt := by norm_num
      hp := by norm_num
      hq := by norm_num
      hβ := by norm_num
      hγ := by norm_num
      hβγ_lt := by norm_num
      hβ_lt := by norm_num
      hγ_lt := by norm_num
      hcrit := by norm_num }
  refine ⟨e, ⟨rfl, rfl⟩, ?_, by norm_num [e]⟩
  change min (1 / ((5 : ℝ) / 2 - 1)) (1 / ((15 : ℝ) / 14 - 1)) < 1
  norm_num

/-- The explicit Lieb bubble `u_*(x) = (1 + ‖x‖²)^(-(n + α)/2)` on `ℝⁿ`. -/
def liebBubble (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + α) / 2)

/-- Local `L¹` integrability of the Riesz kernel `‖z‖^(-(n - α))` on the unit ball `B(0, 1)`
for `1 ≤ n`, `0 < α < n`, proved purely via the layer-cake formula and Haar ball scaling. -/
private lemma lintegral_ball_riesz_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < n) :
    (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) + α))) < ⊤ := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  set l : ℝ := (n : ℝ) - α
  have hl_pos : 0 < l := sub_pos.mpr hαn
  have hl_lt_n : l < (n : ℝ) := by dsimp [l]; linarith
  have hpow_eq : (-(n : ℝ) + α) = -l := by dsimp [l]; ring
  simp_rw [hpow_eq]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ (-l)) := by fun_prop
  have hnn : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ ‖z‖ ^ (-l) := fun z =>
    Real.rpow_nonneg (norm_nonneg z) _
  rw [lintegral_eq_lintegral_meas_le (volume.restrict B) (ae_of_all _ hnn) hmeas.aemeasurable]
  calc
    ∫⁻ t in Ioi (0 : ℝ), (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)}
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ), (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)} :=
        lintegral_mono_set Ioi_subset_Ioc_union_Ioi
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)}) +
        (∫⁻ t in Ioi (1 : ℝ), (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)}) :=
        lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
        (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)} ≤ volume B := fun t _ => by
      rw [Measure.restrict_apply' measurableSet_ball]
      exact measure_mono Set.inter_subset_right
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hbound) ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact measure_ball_lt_top
  · have hbound : ∀ t ∈ Ioi (1 : ℝ),
        (volume.restrict B) {z | t ≤ ‖z‖ ^ (-l)} ≤
          ENNReal.ofReal (t ^ (-((n : ℝ) / l))) * volume B := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsub : {z : EuclideanSpace ℝ (Fin n) | t ≤ ‖z‖ ^ (-l)} ∩ B ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (t ^ (-l⁻¹)) := by
        intro z hz
        rw [mem_closedBall_zero_iff]
        have hz0 : z ≠ 0 := by
          intro h0
          have hle := hz.1
          simp [h0, Real.zero_rpow (neg_ne_zero.mpr hl_pos.ne')] at hle
          linarith
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hr := Real.rpow_le_rpow_of_nonpos ht0 hz.1 (neg_nonpos.mpr (inv_nonneg.mpr hl_pos.le))
        rw [← Real.rpow_mul hnz.le, neg_mul_neg, mul_inv_cancel₀ hl_pos.ne', Real.rpow_one] at hr
        exact hr
      rw [Measure.restrict_apply' measurableSet_ball]
      refine (measure_mono hsub).trans ?_
      rw [volume.addHaar_closedBall (0 : EuclideanSpace ℝ (Fin n))
        (Real.rpow_nonneg ht0.le _), finrank_euclideanSpace_fin]
      have hpow : (t ^ (-l⁻¹)) ^ n = t ^ (-((n : ℝ) / l)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1
        ring
      rw [hpow]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound) ?_
    rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    refine ENNReal.mul_lt_top ?_ measure_ball_lt_top
    have hexp : -((n : ℝ) / l) < -1 := by
      rw [neg_lt_neg_iff, one_lt_div hl_pos]
      exact hl_lt_n
    have hint : IntegrableOn (fun t : ℝ => t ^ (-((n : ℝ) / l))) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
    exact hint.setLIntegral_lt_top

/-- **Non-Vacuity Witness 3 (Explicit Lieb Bubble):**
For every dimension `n ≥ 1` and every `0 < α < n`, letting `e := liebDiagonalExponents n hn α hα0 hαn`
and `u_* := liebBubble n α` (`u_*(x) = (1 + ‖x‖²)^(-(n + α)/2)`):
1. `u_*` is strictly positive everywhere, continuous, measurable, and strictly radially decreasing;
2. `0 < eLpNorm u_* (ofReal e.p) volume < ⊤`;
3. `0 < swFunctional n α 0 0 u_* u_*` and `0 < swFunctionalENNReal n α 0 0 (ofReal ∘ u_*) (ofReal ∘ u_*) < ⊤`;
4. `(x, y) ↦ u_*(x) * u_*(y) * swKernel n α 0 0 x y` is integrable on `ℝⁿ × ℝⁿ`;
5. `0 < sharpSWConstant e`. -/
theorem liebBubble_witness (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hαn : α < n) :
    let e := liebDiagonalExponents n hn α hα0 hαn
    let u := liebBubble n α
    (∀ x, 0 < u x) ∧
    Continuous u ∧
    Measurable u ∧
    IsRadialDecreasing u ∧
    IsStrictlyRadialDecreasing u ∧
    0 < eLpNorm u (ENNReal.ofReal e.p) volume ∧
    eLpNorm u (ENNReal.ofReal e.p) volume < ⊤ ∧
    0 < swFunctional n α 0 0 u u ∧
    0 < swFunctionalENNReal n α 0 0
      (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) ∧
    swFunctionalENNReal n α 0 0
      (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) < ⊤ ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2) volume ∧
    0 < sharpSWConstant e := by
  intro e u
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hna_pos : 0 < (n : ℝ) + α := add_pos hn_rpos hα0
  have hl_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  -- 1. Positivity, continuity, measurability, radial decrease
  have hu_pos : ∀ x, 0 < u x := fun x =>
    Real.rpow_pos_of_pos (by positivity) _
  have hu_le_one : ∀ x, u x ≤ 1 := fun x =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
      (by linarith)
  have hu_cont : Continuous u := by
    unfold u liebBubble
    refine Continuous.rpow_const (by fun_prop) (fun x => Or.inl ?_)
    positivity
  have hu_meas : Measurable u := hu_cont.measurable
  have hu_strict : IsStrictlyRadialDecreasing u := by
    refine ⟨fun x y hxy => by simp [u, liebBubble, hxy], fun x y _ hlt => ?_⟩
    unfold u liebBubble
    have hsq : 1 + ‖x‖ ^ 2 < 1 + ‖y‖ ^ 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg x, norm_nonneg y]) hlt
      linarith
    exact Real.rpow_lt_rpow_of_neg (by positivity) hsq (by linarith)
  have hu_rad : IsRadialDecreasing u := hu_strict.isRadialDecreasing
  -- 2. L^p norm: 0 < ‖u‖_p < ⊤ (since u^p = (1 + ‖x‖²)^(-n) ∈ L¹)
  have hu_memLp : MemLp u (ENNReal.ofReal e.p) volume := by
    have hp0 : (ENNReal.ofReal e.p) ≠ 0 := (ENNReal.ofReal_pos.mpr e.p_pos).ne'
    rw [← integrable_norm_rpow_iff hu_meas.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal e.p_pos.le]
    have hpow : (fun x : EuclideanSpace ℝ (Fin n) => ‖u x‖ ^ e.p) =
        (fun x => (1 + ‖x‖ ^ 2) ^ (-(2 * (n : ℝ)) / 2)) := by
      funext x
      rw [Real.norm_of_nonneg (hu_pos x).le]
      dsimp only [u, liebBubble, e, liebDiagonalExponents]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hna_pos.ne']
    rw [hpow]
    exact integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; linarith)
  have hu_norm_lt_top : eLpNorm u (ENNReal.ofReal e.p) volume < ⊤ := hu_memLp.eLpNorm_lt_top
  have hu_norm_pos : 0 < eLpNorm u (ENNReal.ofReal e.p) volume := by
    rw [pos_iff_ne_zero]
    intro hz
    have hae : u =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hu_meas.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr e.p_pos).ne').mp hz
    have hzero : volume ({x : EuclideanSpace ℝ (Fin n) | u x ≠ 0}) = 0 := hae
    have huniv : ({x : EuclideanSpace ℝ (Fin n) | u x ≠ 0}) = Set.univ := by
      ext x
      simp [(hu_pos x).ne']
    rw [huniv] at hzero
    have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      measure_ball_pos volume 0 one_pos
    exact hball.ne' (le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq hzero) bot_le)
  -- 3. L¹ integrability of u itself (since n + α > n)
  have hu_L1 : Integrable u volume := by
    change Integrable (fun x : EuclideanSpace ℝ (Fin n) => (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + α) / 2))
      volume
    exact integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; linarith)
  have hu_lint_lt_top : (∫⁻ x, ENNReal.ofReal (u x)) < ⊤ := by
    have hfin := hu_L1.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simpa only [Real.enorm_of_nonneg (hu_pos _).le] using hfin
  -- 4. Simplify kernel for β = γ = 0
  have hker_real : ∀ x y : EuclideanSpace ℝ (Fin n),
      swKernel n α 0 0 x y = ‖x - y‖ ^ (-(n : ℝ) + α) := fun x y => by
    simp [swKernel]
  have hker_enn : ∀ x y : EuclideanSpace ℝ (Fin n),
      swKernelENNReal n α 0 0 x y = ‖x - y‖ₑ ^ (-(n : ℝ) + α) := fun x y => by
    simp [swKernelENNReal]
  have hker_ofReal : ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y →
      swKernelENNReal n α 0 0 x y = ENNReal.ofReal (swKernel n α 0 0 x y) := by
    intro x y hxy
    rw [hker_enn, hker_real, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_sub_pos_iff.mpr hxy)]
  -- 5. Uniform upper bound on the inner lintegral → finiteness of swFunctionalENNReal
  set C₁ : ℝ≥0∞ := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) + α))
  set C₂ : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (u y)
  have hC₁ : C₁ < ⊤ := lintegral_ball_riesz_lt_top hα0 hαn
  have hinner_le : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫⁻ y, ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y) ≤ C₁ + C₂ := by
    intro x
    have hpt : ∀ᵐ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y ≤
          (Metric.ball x 1).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))) y +
            ENNReal.ofReal (u y) := by
      filter_upwards [volume.ae_ne x] with y hy
      rw [hker_ofReal x y hy.symm, hker_real]
      by_cases hmem : y ∈ Metric.ball x 1
      · rw [Set.indicator_of_mem hmem]
        refine le_trans ?_ le_self_add
        have hu1 : ENNReal.ofReal (u y) ≤ 1 := by
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hu_le_one y)
        calc
          ENNReal.ofReal (u y) * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))
            ≤ 1 * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α)) := by gcongr
          _ = ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α)) := one_mul _
      · rw [Set.indicator_of_notMem hmem, zero_add]
        have hdist : 1 ≤ ‖x - y‖ := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hmem
          exact hmem
        have hker1 : ‖x - y‖ ^ (-(n : ℝ) + α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
        have hker1' : ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α)) ≤ 1 := by
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hker1
        calc
          ENNReal.ofReal (u y) * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))
            ≤ ENNReal.ofReal (u y) * 1 := by gcongr
          _ = ENNReal.ofReal (u y) := mul_one _
    have hball_eq : (∫⁻ y in Metric.ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))) = C₁ := by
      have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) => x - y) volume volume :=
        (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_sub_left x
      have hpre : (fun y : EuclideanSpace ℝ (Fin n) => x - y) ⁻¹' Metric.ball 0 1 =
          Metric.ball x 1 := by
        ext y
        simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
        (fun z => ENNReal.ofReal (‖z‖ ^ (-(n : ℝ) + α))) (Metric.ball 0 1)
    calc
      ∫⁻ y, ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y
        ≤ ∫⁻ y, ((Metric.ball x 1).indicator
            (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))) y + ENNReal.ofReal (u y)) :=
          lintegral_mono_ae hpt
      _ = (∫⁻ y, (Metric.ball x 1).indicator
            (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) + α))) y) + C₂ := by
          refine lintegral_add_right _ (by fun_prop)
      _ = C₁ + C₂ := by rw [lintegral_indicator measurableSet_ball, hball_eq]
  have hsw_lt_top : swFunctionalENNReal n α 0 0
      (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) < ⊤ := by
    unfold swFunctionalENNReal
    have hpull : ∀ x : EuclideanSpace ℝ (Fin n),
        (∫⁻ y, ENNReal.ofReal (u x) * ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y) =
          ENNReal.ofReal (u x) * ∫⁻ y, ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y := by
      intro x
      simp_rw [mul_assoc]
      exact lintegral_const_mul _ (by unfold swKernelENNReal; fun_prop)
    simp_rw [hpull]
    calc
      ∫⁻ x, ENNReal.ofReal (u x) * ∫⁻ y, ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y
        ≤ ∫⁻ x, ENNReal.ofReal (u x) * (C₁ + C₂) :=
          lintegral_mono fun x => by gcongr; exact hinner_le x
      _ = C₂ * (C₁ + C₂) := lintegral_mul_const _ (by fun_prop)
      _ < ⊤ := ENNReal.mul_lt_top hu_lint_lt_top (ENNReal.add_lt_top.mpr ⟨hC₁, hu_lint_lt_top⟩)
  -- 6. Strict positivity of swFunctionalENNReal via the unit ball B(0, 1) × B(0, 1)
  have hsw_enn_pos : 0 < swFunctionalENNReal n α 0 0
      (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) := by
    set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    set c₀ : ℝ := (2 : ℝ) ^ (-((n : ℝ) + α) / 2) * (2 : ℝ) ^ (-((n : ℝ) + α) / 2) *
      (2 : ℝ) ^ (-(n : ℝ) + α)
    have hc₀ : 0 < c₀ := by positivity
    have hinner_low : ∀ x ∈ B, ENNReal.ofReal c₀ * volume B ≤
        ∫⁻ y, ENNReal.ofReal (u x) * ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y := by
      intro x hx
      rw [← setLIntegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral B _)
      refine setLIntegral_mono_ae' measurableSet_ball ?_
      filter_upwards [volume.ae_ne x] with y hy hyB
      have hx2 : 1 + ‖x‖ ^ 2 ≤ 2 := by
        rw [mem_ball_zero_iff] at hx
        nlinarith [norm_nonneg x]
      have hy2 : 1 + ‖y‖ ^ 2 ≤ 2 := by
        rw [mem_ball_zero_iff] at hyB
        nlinarith [norm_nonneg y]
      have hux : (2 : ℝ) ^ (-((n : ℝ) + α) / 2) ≤ u x :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx2 (by linarith)
      have huy : (2 : ℝ) ^ (-((n : ℝ) + α) / 2) ≤ u y :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by linarith)
      have hxy_le : ‖x - y‖ ≤ 2 := by
        rw [mem_ball_zero_iff] at hx hyB
        linarith [norm_sub_le x y]
      have hker_ge : (2 : ℝ) ^ (-(n : ℝ) + α) ≤ swKernel n α 0 0 x y := by
        rw [hker_real]
        exact Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hy.symm) hxy_le (by linarith)
      rw [hker_ofReal x y hy.symm, ← ENNReal.ofReal_mul (hu_pos x).le,
        ← ENNReal.ofReal_mul (mul_pos (hu_pos x) (hu_pos y)).le]
      exact ENNReal.ofReal_le_ofReal (by
        have h1 : (2 : ℝ) ^ (-((n : ℝ) + α) / 2) * (2 : ℝ) ^ (-((n : ℝ) + α) / 2) ≤ u x * u y :=
          mul_le_mul hux huy (by positivity) (hu_pos x).le
        exact mul_le_mul h1 hker_ge (by positivity) (mul_pos (hu_pos x) (hu_pos y)).le)
    have hlow : ENNReal.ofReal c₀ * volume B * volume B ≤
        swFunctionalENNReal n α 0 0
          (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) := by
      unfold swFunctionalENNReal
      calc
        ENNReal.ofReal c₀ * volume B * volume B
          = ∫⁻ _x in B, ENNReal.ofReal c₀ * volume B := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in B, ∫⁻ y,
              ENNReal.ofReal (u x) * ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y :=
            setLIntegral_mono' measurableSet_ball hinner_low
        _ ≤ ∫⁻ x, ∫⁻ y,
              ENNReal.ofReal (u x) * ENNReal.ofReal (u y) * swKernelENNReal n α 0 0 x y :=
            setLIntegral_le_lintegral B _
    have hBpos : 0 < volume B := measure_ball_pos volume 0 one_pos
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' hBpos.ne').ne' hBpos.ne') hlow
  -- 7. Product integrability & equality swFunctional = (swFunctionalENNReal).toReal
  have hprod_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2) := by
    unfold swKernel
    fun_prop
  have hprod_nn : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      0 ≤ u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2 := fun z => by
    rw [hker_real]
    exact mul_nonneg (mul_nonneg (hu_pos z.1).le (hu_pos z.2).le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hprod_lint :
      (∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2‖ₑ) =
      swFunctionalENNReal n α 0 0
        (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hprod_meas.enorm.aemeasurable]
    unfold swFunctionalENNReal
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    filter_upwards [volume.ae_ne x] with y hy
    rw [Real.enorm_of_nonneg (hprod_nn (x, y)), hker_ofReal x y hy.symm,
      ENNReal.ofReal_mul (mul_nonneg (hu_pos x).le (hu_pos y).le),
      ENNReal.ofReal_mul (hu_pos x).le]
  have hprod_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      u z.1 * u z.2 * swKernel n α 0 0 z.1 z.2) volume :=
    ⟨hprod_meas.aestronglyMeasurable, by rw [HasFiniteIntegral, hprod_lint]; exact hsw_lt_top⟩
  have hsw_real_eq : swFunctional n α 0 0 u u =
      (swFunctionalENNReal n α 0 0
        (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y))).toReal := by
    unfold swFunctional
    rw [← integral_prod _ hprod_int,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hprod_nn) hprod_meas.aestronglyMeasurable]
    congr 1
    rw [← hprod_lint]
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_of_nonneg (hprod_nn z)]
  have hsw_real_pos : 0 < swFunctional n α 0 0 u u := by
    rw [hsw_real_eq]
    exact ENNReal.toReal_pos hsw_enn_pos.ne' hsw_lt_top.ne
  -- 8. Positivity of sharpSWConstant e by normalizing u
  have hsharp_pos : 0 < sharpSWConstant e := by
    set c : ℝ := (eLpNorm u (ENNReal.ofReal e.p) volume).toReal
    have hc : 0 < c := ENNReal.toReal_pos hu_norm_pos.ne' hu_norm_lt_top.ne
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => c⁻¹ * u x
    have hv_meas : Measurable v := hu_meas.const_mul c⁻¹
    have hv_nn : ∀ x, 0 ≤ v x := fun x => mul_nonneg (inv_nonneg.mpr hc.le) (hu_pos x).le
    have hv_norm : eLpNorm v (ENNReal.ofReal e.p) volume = 1 := by
      change eLpNorm (c⁻¹ • u) (ENNReal.ofReal e.p) volume = 1
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hc.le),
        ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_toReal hu_norm_lt_top.ne,
        ENNReal.inv_mul_cancel hu_norm_pos.ne' hu_norm_lt_top.ne]
    have hv_le : swFunctionalENNReal n α 0 0
        (fun x => ENNReal.ofReal (v x)) (fun y => ENNReal.ofReal (v y)) ≤ sharpSWConstant e :=
      swFunctionalENNReal_le_sharpSWConstant_of_ae e hv_meas.aemeasurable hv_meas.aemeasurable
        (ae_of_all _ hv_nn) (ae_of_all _ hv_nn) hv_norm hv_norm
    have hv_eq : swFunctionalENNReal n α 0 0
        (fun x => ENNReal.ofReal (v x)) (fun y => ENNReal.ofReal (v y)) =
        (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹) *
          swFunctionalENNReal n α 0 0
            (fun x => ENNReal.ofReal (u x)) (fun y => ENNReal.ofReal (u y)) := by
      unfold swFunctionalENNReal
      have h1 : ∀ x, (∫⁻ y, ENNReal.ofReal (v x) * ENNReal.ofReal (v y) *
            swKernelENNReal n α 0 0 x y) =
          (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹) *
            ∫⁻ y, ENNReal.ofReal (u x) * ENNReal.ofReal (u y) *
              swKernelENNReal n α 0 0 x y := by
        intro x
        rw [← lintegral_const_mul _ (by unfold swKernelENNReal; fun_prop)]
        refine lintegral_congr fun y => ?_
        dsimp only [v]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
          ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
        ac_rfl
      simp_rw [h1]
      exact lintegral_const_mul _ (by
        have hker_m : Measurable (Function.uncurry (swKernelENNReal n α 0 0)) := by
          unfold Function.uncurry swKernelENNReal; fun_prop
        exact ((hu_meas.comp measurable_fst).ennreal_ofReal.mul
          (hu_meas.comp measurable_snd).ennreal_ofReal |>.mul hker_m).lintegral_prod_right')
    refine lt_of_lt_of_le ?_ hv_le
    rw [hv_eq]
    have hc_inv : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
    exact ENNReal.mul_pos (ENNReal.mul_pos hc_inv hc_inv).ne' hsw_enn_pos.ne'
  exact ⟨hu_pos, hu_cont, hu_meas, hu_rad, hu_strict, hu_norm_pos, hu_norm_lt_top,
    hsw_real_pos, hsw_enn_pos, hsw_lt_top, hprod_int, hsharp_pos⟩

/-! ## Section 4: Lossless Conversion Bridge to `HlsLean.Global` and `HlsLean.Stability`

This section connects the pure bare-Mathlib definitions above losslessly to the internal
proof-engine types (`HlsLean.Global.Exponents`, `HlsLean.Global.Exponents.solves`, `pairing`,
`unitPair`, `orbit`, `HlsLean.Stability.mazur`, `mazurDistSq`, `HlsLean.Global.powerCost`). -/

/-- Convert `BareExponents n` losslessly to `HlsLean.Global.Exponents n`. -/
def BareExponents.toGlobal {n : ℕ} (e : BareExponents n) : HlsLean.Global.Exponents n where
  α := e.α
  β := e.β
  γ := e.γ
  p := e.p
  r := e.q
  admissible :=
    { dim := by exact_mod_cast e.hn
      order := e.hα_pos
      subdim := e.hα_lt
      left := e.hβ
      right := e.hγ
      strict := e.hβγ_lt
      hyperbola := by
        have h := e.hcrit
        have heq : (e.β + e.γ + (n : ℝ) - e.α) / (n : ℝ) =
            ((n : ℝ) - e.α + e.β + e.γ) / (n : ℝ) := by ring
        rw [heq]
        exact h
      leftWeight := by
        have hp0 : e.p ≠ 0 := e.p_pos.ne'
        have hp1 : e.p - 1 ≠ 0 := (sub_pos.mpr e.hp).ne'
        have heq : (n : ℝ) / (e.p / (e.p - 1)) = (n : ℝ) * (1 - 1 / e.p) := by
          field_simp [hp0, hp1]
        rw [heq]
        exact e.hβ_lt
      rightWeight := by
        have hq0 : e.q ≠ 0 := e.q_pos.ne'
        have hq1 : e.q - 1 ≠ 0 := (sub_pos.mpr e.hq).ne'
        have heq : (n : ℝ) / (e.q / (e.q - 1)) = (n : ℝ) * (1 - 1 / e.q) := by
          field_simp [hq0, hq1]
        rw [heq]
        exact e.hγ_lt }

/-- Inverse conversion from `HlsLean.Global.Exponents n` to `BareExponents n`. -/
def _root_.HlsLean.Global.Exponents.toBare {n : ℕ} (e : HlsLean.Global.Exponents n) :
    BareExponents n :=
  have id := HlsLean.Riesz.steinWeiss e.admissible
  { hn := by exact_mod_cast e.admissible.dim
    α := e.α
    p := e.p
    q := e.r
    β := e.β
    γ := e.γ
    hα_pos := e.admissible.order
    hα_lt := e.admissible.subdim
    hp := id.p_gt
    hq := id.r_gt
    hβ := e.admissible.left
    hγ := e.admissible.right
    hβγ_lt := e.admissible.strict
    hβ_lt := by
      have hp0 : e.p ≠ 0 := (zero_lt_one.trans id.p_gt).ne'
      have hp1 : e.p - 1 ≠ 0 := (sub_pos.mpr id.p_gt).ne'
      have heq : (n : ℝ) * (1 - 1 / e.p) = (n : ℝ) / (e.p / (e.p - 1)) := by
        field_simp [hp0, hp1]
      rw [heq]
      exact e.admissible.leftWeight
    hγ_lt := by
      have hq0 : e.r ≠ 0 := (zero_lt_one.trans id.r_gt).ne'
      have hq1 : e.r - 1 ≠ 0 := (sub_pos.mpr id.r_gt).ne'
      have heq : (n : ℝ) * (1 - 1 / e.r) = (n : ℝ) / (e.r / (e.r - 1)) := by
        field_simp [hq0, hq1]
      rw [heq]
      exact e.admissible.rightWeight
    hcrit := by
      have h := e.admissible.hyperbola
      have heq : ((n : ℝ) - e.α + e.β + e.γ) / (n : ℝ) =
          (e.β + e.γ + (n : ℝ) - e.α) / (n : ℝ) := by ring
      rw [heq]
      exact h }

@[simp] theorem BareExponents.toBare_toGlobal {n : ℕ} (e : BareExponents n) :
    e.toGlobal.toBare = e := by
  ext <;> rfl

@[simp] theorem BareExponents.toGlobal_toBare {n : ℕ} (e : HlsLean.Global.Exponents n) :
    e.toBare.toGlobal = e := by
  cases e; rfl

/-- Exact bijection `BareExponents n ≃ HlsLean.Global.Exponents n`. -/
def bareGlobalEquiv (n : ℕ) : BareExponents n ≃ HlsLean.Global.Exponents n where
  toFun := BareExponents.toGlobal
  invFun := HlsLean.Global.Exponents.toBare
  left_inv := BareExponents.toBare_toGlobal
  right_inv := BareExponents.toGlobal_toBare

@[simp] theorem BareExponents.toGlobal_α {n : ℕ} (e : BareExponents n) : e.toGlobal.α = e.α := rfl
@[simp] theorem BareExponents.toGlobal_β {n : ℕ} (e : BareExponents n) : e.toGlobal.β = e.β := rfl
@[simp] theorem BareExponents.toGlobal_γ {n : ℕ} (e : BareExponents n) : e.toGlobal.γ = e.γ := rfl
@[simp] theorem BareExponents.toGlobal_p {n : ℕ} (e : BareExponents n) : e.toGlobal.p = e.p := rfl
@[simp] theorem BareExponents.toGlobal_r {n : ℕ} (e : BareExponents n) : e.toGlobal.r = e.q := rfl
@[simp] theorem BareExponents.toGlobal_P {n : ℕ} (e : BareExponents n) : e.toGlobal.P = e.P := rfl
@[simp] theorem BareExponents.toGlobal_Q {n : ℕ} (e : BareExponents n) : e.toGlobal.Q = e.Q := rfl
@[simp] theorem BareExponents.toGlobal_a {n : ℕ} (e : BareExponents n) : e.toGlobal.a = e.a := rfl
@[simp] theorem BareExponents.toGlobal_b {n : ℕ} (e : BareExponents n) : e.toGlobal.b = e.b := rfl

@[simp] theorem toBare_α {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.α = e.α := rfl
@[simp] theorem toBare_β {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.β = e.β := rfl
@[simp] theorem toBare_γ {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.γ = e.γ := rfl
@[simp] theorem toBare_p {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.p = e.p := rfl
@[simp] theorem toBare_q {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.q = e.r := rfl
@[simp] theorem toBare_P {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.P = e.P := rfl
@[simp] theorem toBare_Q {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.Q = e.Q := rfl
@[simp] theorem toBare_a {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.a = e.a := rfl
@[simp] theorem toBare_b {n : ℕ} (e : HlsLean.Global.Exponents n) : e.toBare.b = e.b := rfl

/-- Exact identification of `swKernel` with `OddReflection.riesz`. -/
theorem swKernel_eq_riesz (n : ℕ) (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    swKernel n α β γ x y =
      ‖x‖ ^ (-β) * HlsLean.OddReflection.riesz ((n : ℝ) - α) x y * ‖y‖ ^ (-γ) := by
  unfold swKernel HlsLean.OddReflection.riesz
  rw [show -(n : ℝ) + α = -((n : ℝ) - α) by ring]

/-- Unconditional pointwise identification of the kernel integral with `Global.Exponents.potential`. -/
theorem integral_swKernel_mul_eq_potential {n : ℕ} (e : BareExponents n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y, swKernel n e.α e.β e.γ x y * g y) = e.toGlobal.potential e.β e.γ g x := by
  unfold HlsLean.Global.Exponents.potential
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [swKernel_eq_riesz]
  simp only [BareExponents.toGlobal_α]
  ring

theorem integral_swKernel_mul_eq_potential_swap {n : ℕ} (e : BareExponents n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ y, swKernel n e.α e.γ e.β x y * f y) = e.toGlobal.potential e.γ e.β f x := by
  unfold HlsLean.Global.Exponents.potential
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [swKernel_eq_riesz]
  simp only [BareExponents.toGlobal_α]
  ring

/-- Unconditional exact equality between `swFunctional` and `Global.Exponents.pairing`. -/
theorem swFunctional_eq_global_pairing {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    swFunctional n e.α e.β e.γ f g = e.toGlobal.pairing (f, g) := by
  unfold swFunctional HlsLean.Global.Exponents.pairing
  congr 1
  funext x
  dsimp only
  simp only [BareExponents.toGlobal_β, BareExponents.toGlobal_γ]
  rw [← integral_swKernel_mul_eq_potential, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- Exact equivalence between unit `eLpNorm` and `MemLp` with unit `∫ |f|^p`. -/
theorem eLpNorm_eq_one_iff_memLp_integral {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hm : AEMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal p) volume = 1 ↔
      MemLp f (ENNReal.ofReal p) volume ∧ (∫ x, |f x| ^ p) = 1 := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  constructor
  · intro h1
    have hmem : MemLp f (ENNReal.ofReal p) volume :=
      ⟨hm.aestronglyMeasurable, h1.trans_lt ENNReal.one_lt_top⟩
    refine ⟨hmem, ?_⟩
    have h0 : 0 ≤ ∫ x, |f x| ^ p := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have heq := hmem.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
    rw [h1, ENNReal.toReal_ofReal hp.le] at heq
    have hto : (1 : ℝ) = (∫ x, |f x| ^ p) ^ (1 / p) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)] using
        congrArg ENNReal.toReal heq
    have hpow := congrArg (fun t : ℝ => t ^ p) hto
    simpa [Real.one_rpow, Real.rpow_inv_rpow h0 hp.ne'] using hpow.symm
  · rintro ⟨hmem, hint⟩
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    simp [Real.norm_eq_abs, hint]

/-- Exact equivalence between `Global.Exponents.unitPair` and bare unit `eLpNorm`. -/
theorem unitPair_iff_eLpNorm_eq_one {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    e.toGlobal.unitPair (f, g) ↔
      AEMeasurable f volume ∧ AEMeasurable g volume ∧
      eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
      eLpNorm g (ENNReal.ofReal e.q) volume = 1 := by
  constructor
  · rintro ⟨hf, hg, hfi, hgi⟩
    exact ⟨hf.1.aemeasurable, hg.1.aemeasurable,
      (eLpNorm_eq_one_iff_memLp_integral e.p_pos hf.1.aemeasurable).mpr ⟨hf, hfi⟩,
      (eLpNorm_eq_one_iff_memLp_integral e.q_pos hg.1.aemeasurable).mpr ⟨hg, hgi⟩⟩
  · rintro ⟨hfm, hgm, hfn, hgn⟩
    obtain ⟨hf, hfi⟩ := (eLpNorm_eq_one_iff_memLp_integral e.p_pos hfm).mp hfn
    obtain ⟨hg, hgi⟩ := (eLpNorm_eq_one_iff_memLp_integral e.q_pos hgm).mp hgn
    exact ⟨hf, hg, hfi, hgi⟩

/-- Exact equivalence between `IsBarePotentialSystem` and `Global.Exponents.solves`. -/
theorem isBarePotentialSystem_iff_global_solves {n : ℕ} (e : BareExponents n)
    (U V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBarePotentialSystem e U V ↔ e.toGlobal.solves (U, V) := by
  unfold IsBarePotentialSystem HlsLean.Global.Exponents.solves
  simp_rw [integral_swKernel_mul_eq_potential, integral_swKernel_mul_eq_potential_swap]
  rfl

private lemma memLp_rpow_iff_of_pos_ae {n : ℕ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ᵐ x, 0 < u x) :
    MemLp u (ENNReal.ofReal p) volume ↔
      MemLp (fun x => u x ^ (p - 1)) (ENNReal.ofReal (1 / (p - 1) + 1)) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hP : 0 < 1 / (p - 1) := one_div_pos.mpr hp1
  have hP1 : 0 < 1 / (p - 1) + 1 := by linarith
  have hexp : (p - 1) * (1 / (p - 1) + 1) = p := by field_simp [hp1.ne']; ring
  have hinv : ∀ᵐ x, (u x ^ (p - 1)) ^ (1 / (p - 1)) = u x := by
    filter_upwards [hu] with x hx
    rw [← Real.rpow_mul hx.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hpow_ae : ∀ᵐ x, ‖u x ^ (p - 1)‖ ^ (1 / (p - 1) + 1) = ‖u x‖ ^ p := by
    filter_upwards [hu] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.norm_of_nonneg hx.le,
      ← Real.rpow_mul hx.le, hexp]
  constructor
  · intro hmem
    have hm : AEStronglyMeasurable (fun x => u x ^ (p - 1)) volume :=
      (hmem.1.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hP1).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hP1.le]
    have hi := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.congr (hpow_ae.mono fun _ h => h.symm)
  · intro hmem
    have hm : AEStronglyMeasurable u volume :=
      ((hmem.1.aemeasurable.pow_const (1 / (p - 1))).aestronglyMeasurable).congr hinv
    rw [← integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hi := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hP1).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hP1.le] at hi
    exact hi.congr hpow_ae

/-- Every density-form Euler–Lagrange solution `(u, v) ∈ L^p × L^q` yields a coefficient-one
potential-form solution `(U, V) = (u^(p-1), v^(q-1)) ∈ L^{P+1} × L^{Q+1}`. -/
theorem IsBareEulerLagrange.toPotentialSystem {n : ℕ} {e : BareExponents n}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsBareEulerLagrange e u v) :
    IsBarePotentialSystem e (fun x => u x ^ (e.p - 1)) (fun x => v x ^ (e.q - 1)) := by
  have hp1 : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hq1 : 0 < e.q - 1 := sub_pos.mpr e.hq
  rcases h with ⟨hpos, hu, hv, heq1, heq2⟩
  have hposU : ∀ᵐ x, 0 < u x ^ (e.p - 1) ∧ 0 < v x ^ (e.q - 1) :=
    hpos.mono fun _ h => ⟨Real.rpow_pos_of_pos h.1 _, Real.rpow_pos_of_pos h.2 _⟩
  have hU : MemLp (fun x => u x ^ (e.p - 1)) (ENNReal.ofReal (e.P + 1)) volume :=
    (memLp_rpow_iff_of_pos_ae e.hp (hpos.mono fun _ h => h.1)).mp hu
  have hV : MemLp (fun x => v x ^ (e.q - 1)) (ENNReal.ofReal (e.Q + 1)) volume :=
    (memLp_rpow_iff_of_pos_ae e.hq (hpos.mono fun _ h => h.2)).mp hv
  have hvQ : (fun y => (v y ^ (e.q - 1)) ^ e.Q) =ᵐ[volume] v :=
    hpos.mono fun y hy => by
      dsimp only [BareExponents.Q]
      rw [← Real.rpow_mul hy.2.le, mul_one_div_cancel hq1.ne', Real.rpow_one]
  have huP : (fun y => (u y ^ (e.p - 1)) ^ e.P) =ᵐ[volume] u :=
    hpos.mono fun y hy => by
      dsimp only [BareExponents.P]
      rw [← Real.rpow_mul hy.1.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
  refine ⟨hposU, hU, hV, ?_, ?_⟩
  · filter_upwards [heq1] with x hx
    rw [hx]
    exact integral_congr_ae (hvQ.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  · filter_upwards [heq2] with x hx
    rw [hx]
    exact integral_congr_ae (huP.mono fun y hy => by dsimp only at hy ⊢; rw [hy])

/-- Every coefficient-one potential-form solution `(U, V) ∈ L^{P+1} × L^{Q+1}` yields a
density-form Euler–Lagrange solution `(u, v) = (U^P, V^Q) ∈ L^p × L^q`. -/
theorem IsBarePotentialSystem.toEulerLagrange {n : ℕ} {e : BareExponents n}
    {U V : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsBarePotentialSystem e U V) :
    IsBareEulerLagrange e (fun x => U x ^ e.P) (fun x => V x ^ e.Q) := by
  have hp1 : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hq1 : 0 < e.q - 1 := sub_pos.mpr e.hq
  rcases h with ⟨hpos, hU, hV, heq1, heq2⟩
  have hpos_uv : ∀ᵐ x, 0 < U x ^ e.P ∧ 0 < V x ^ e.Q :=
    hpos.mono fun _ h => ⟨Real.rpow_pos_of_pos h.1 _, Real.rpow_pos_of_pos h.2 _⟩
  have hUp : (fun x => (U x ^ e.P) ^ (e.p - 1)) =ᵐ[volume] U :=
    hpos.mono fun x hx => by
      dsimp only [BareExponents.P]
      rw [← Real.rpow_mul hx.1.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hVq : (fun x => (V x ^ e.Q) ^ (e.q - 1)) =ᵐ[volume] V :=
    hpos.mono fun x hx => by
      dsimp only [BareExponents.Q]
      rw [← Real.rpow_mul hx.2.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  have hu : MemLp (fun x => U x ^ e.P) (ENNReal.ofReal e.p) volume :=
    (memLp_rpow_iff_of_pos_ae e.hp (hpos_uv.mono fun _ h => h.1)).mpr (hU.ae_eq hUp.symm)
  have hv : MemLp (fun x => V x ^ e.Q) (ENNReal.ofReal e.q) volume :=
    (memLp_rpow_iff_of_pos_ae e.hq (hpos_uv.mono fun _ h => h.2)).mpr (hV.ae_eq hVq.symm)
  refine ⟨hpos_uv, hu, hv, ?_, ?_⟩
  · filter_upwards [heq1, hUp] with x hx hxp
    rw [hxp, hx]
  · filter_upwards [heq2, hVq] with x hx hxq
    rw [hxq, hx]

/-- Exact equivalence between `IsBareEulerLagrange` and `IsBarePotentialSystem` for
a.e. nonnegative pairs `(u, v)`. -/
theorem isBareEulerLagrange_iff_potentialSystem_of_nonneg {n : ℕ} (e : BareExponents n)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ᵐ x, 0 ≤ u x) (hv : ∀ᵐ x, 0 ≤ v x) :
    IsBareEulerLagrange e u v ↔
      IsBarePotentialSystem e (fun x => u x ^ (e.p - 1)) (fun x => v x ^ (e.q - 1)) := by
  refine ⟨IsBareEulerLagrange.toPotentialSystem, fun h => ?_⟩
  have hp1 : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hq1 : 0 < e.q - 1 := sub_pos.mpr e.hq
  have hpos : ∀ᵐ x, 0 < u x ∧ 0 < v x := by
    filter_upwards [h.1, hu, hv] with x hx hux hvx
    refine ⟨lt_of_le_of_ne hux (fun h0 => ?_), lt_of_le_of_ne hvx (fun h0 => ?_)⟩
    · have : u x ^ (e.p - 1) = 0 := by rw [← h0, Real.zero_rpow hp1.ne']
      linarith [hx.1]
    · have : v x ^ (e.q - 1) = 0 := by rw [← h0, Real.zero_rpow hq1.ne']
      linarith [hx.2]
  have hEL := h.toEulerLagrange
  have hu_eq : (fun x => (u x ^ (e.p - 1)) ^ e.P) =ᵐ[volume] u :=
    hpos.mono fun x hx => by
      dsimp only [BareExponents.P]
      rw [← Real.rpow_mul hx.1.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hv_eq : (fun x => (v x ^ (e.q - 1)) ^ e.Q) =ᵐ[volume] v :=
    hpos.mono fun x hx => by
      dsimp only [BareExponents.Q]
      rw [← Real.rpow_mul hx.2.le, mul_one_div_cancel hq1.ne', Real.rpow_one]
  refine ⟨hpos, hEL.2.1.ae_eq hu_eq, hEL.2.2.1.ae_eq hv_eq, ?_, ?_⟩
  · filter_upwards [h.2.2.2.1] with x hx
    rw [hx]
    exact integral_congr_ae (hv_eq.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  · filter_upwards [h.2.2.2.2] with x hx
    rw [hx]
    exact integral_congr_ae (hu_eq.mono fun y hy => by dsimp only at hy ⊢; rw [hy])

/-- Direct map from `IsBareEulerLagrange` to `Global.Exponents.solves`. -/
theorem IsBareEulerLagrange.toGlobalSolves {n : ℕ} {e : BareExponents n}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsBareEulerLagrange e u v) :
    e.toGlobal.solves (fun x => u x ^ (e.p - 1), fun x => v x ^ (e.q - 1)) :=
  (isBarePotentialSystem_iff_global_solves e _ _).mp h.toPotentialSystem

/-- Exact identification of `SameNormalizedOrbit` with `Global.Exponents.orbit (n/p) (n/r)`. -/
theorem sameNormalizedOrbit_iff_global_orbit {n : ℕ} (e : BareExponents n)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    SameNormalizedOrbit e f₁ g₁ f₂ g₂ ↔
      e.toGlobal.orbit ((n : ℝ) / e.p) ((n : ℝ) / e.q) (f₁, g₁) (f₂, g₂) := by
  constructor
  · rintro ⟨lam, x₀, hlam, hx₀, hf, hg⟩
    exact ⟨lam, hlam, x₀, hx₀, hf, hg⟩
  · rintro ⟨lam, hlam, x₀, hx₀, hf, hg⟩
    exact ⟨lam, x₀, hlam, hx₀, hf, hg⟩

/-- Exact identification of `SamePotentialOrbit` with `Global.Exponents.orbit a b`. -/
theorem samePotentialOrbit_iff_global_orbit {n : ℕ} (e : BareExponents n)
    (U₁ V₁ U₂ V₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    SamePotentialOrbit e U₁ V₁ U₂ V₂ ↔
      e.toGlobal.orbit e.a e.b (U₁, V₁) (U₂, V₂) := by
  constructor
  · rintro ⟨lam, x₀, hlam, hx₀, hU, hV⟩
    exact ⟨lam, hlam, x₀, hx₀, hU, hV⟩
  · rintro ⟨lam, hlam, x₀, hx₀, hU, hV⟩
    exact ⟨lam, x₀, hlam, hx₀, hU, hV⟩

/-- Any `Global.Exponents.orbit` (with any exponents `c, d`) implies `SameSymmetryOrbit`. -/
theorem global_orbit_implies_sameSymmetryOrbit {n : ℕ} {e : BareExponents n} {c d : ℝ}
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : e.toGlobal.orbit c d (f₁, g₁) (f₂, g₂)) :
    SameSymmetryOrbit e f₁ g₁ f₂ g₂ := by
  obtain ⟨ρ, hρ, x₀, hx₀, hf, hg⟩ := h
  exact ⟨ρ, ρ ^ c, ρ ^ d, x₀, hρ, Real.rpow_pos_of_pos hρ c, Real.rpow_pos_of_pos hρ d,
    hx₀, hf, hg⟩

/-- Lifting a potential-form orbit `e.toGlobal.orbit e.a e.b (u₁^(p-1), v₁^(q-1)) (u₂^(p-1), v₂^(q-1))`
back to `SameNormalizedOrbit` (and hence `SameSymmetryOrbit`) for a.e.-positive pairs `(u₁, v₁)`,
`(u₂, v₂)`. -/
theorem sameNormalizedOrbit_of_potentialOrbit_rpow {n : ℕ} {e : BareExponents n}
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ∀ᵐ x, 0 < u₁ x ∧ 0 < v₁ x)
    (h₂ : ∀ᵐ x, 0 < u₂ x ∧ 0 < v₂ x)
    (horb : e.toGlobal.orbit e.a e.b
      (fun x => u₁ x ^ (e.p - 1), fun x => v₁ x ^ (e.q - 1))
      (fun x => u₂ x ^ (e.p - 1), fun x => v₂ x ^ (e.q - 1))) :
    SameNormalizedOrbit e u₁ v₁ u₂ v₂ := by
  obtain ⟨ρ, hρ, x₀, hx₀, hu, hv⟩ := horb
  have hp1 : 0 < e.p - 1 := sub_pos.mpr e.hp
  have hq1 : 0 < e.q - 1 := sub_pos.mpr e.hq
  have haP : e.a * e.P = (n : ℝ) / e.p := by
    rw [e.a_eq]
    unfold BareExponents.P
    have hp0 : e.p ≠ 0 := e.p_pos.ne'
    field_simp [hp0, hp1.ne']
  have hbQ : e.b * e.Q = (n : ℝ) / e.q := by
    rw [e.b_eq]
    unfold BareExponents.Q
    have hq0 : e.q ≠ 0 := e.q_pos.ne'
    field_simp [hq0, hq1.ne']
  refine ⟨ρ, x₀, hρ, hx₀, ?_, ?_⟩
  · filter_upwards [h₂, ae_comp_affine_equiv hρ x₀ h₁, hu] with x hx₂ hx₁ hux
    have hpow := congrArg (fun t : ℝ => t ^ e.P) hux
    rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hx₁.1.le _),
      ← Real.rpow_mul hx₂.1.le, ← Real.rpow_mul hx₁.1.le, ← Real.rpow_mul hρ.le,
      haP] at hpow
    dsimp only [BareExponents.P] at hpow
    rw [mul_one_div_cancel hp1.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  · filter_upwards [h₂, ae_comp_affine_equiv hρ x₀ h₁, hv] with x hx₂ hx₁ hvx
    have hpow := congrArg (fun t : ℝ => t ^ e.Q) hvx
    rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hx₁.2.le _),
      ← Real.rpow_mul hx₂.2.le, ← Real.rpow_mul hx₁.2.le, ← Real.rpow_mul hρ.le,
      hbQ] at hpow
    dsimp only [BareExponents.Q] at hpow
    rw [mul_one_div_cancel hq1.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact hpow

/-- Exact identification of `bareMazurMap` with `HlsLean.Stability.mazur` on `ℝ`. -/
theorem bareMazurMap_eq_stability_mazur (p t : ℝ) :
    bareMazurMap p t = HlsLean.Stability.mazur p t := by
  simp [bareMazurMap, HlsLean.Stability.mazur, HlsLean.Stability.radial, Real.norm_eq_abs]

/-- Exact identification of the bare squared Mazur distance term with `Stability.mazurDistSq`. -/
theorem integral_bareMazurMap_sq_eq_mazurDistSq {n : ℕ} (p : ℝ)
    (f F : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x, (bareMazurMap p (f x) - bareMazurMap p (F x)) ^ 2) =
      HlsLean.Stability.mazurDistSq volume p f F := by
  unfold HlsLean.Stability.mazurDistSq
  congr 1
  funext x
  rw [bareMazurMap_eq_stability_mazur, bareMazurMap_eq_stability_mazur,
    Real.norm_eq_abs, sq_abs]

/-- Exact identification of the bare optimal-power `L^p × L^q` distance term with
`HlsLean.Global.powerCost`. -/
theorem lpPowerCost_eq_global_powerCost {n : ℕ} (e : BareExponents n)
    (f g F G : EuclideanSpace ℝ (Fin n) → ℝ) :
    ((∫ x, |f x - F x| ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
      ((∫ x, |g x - G x| ^ e.q) ^ (1 / e.q)) ^ max 2 e.q =
      HlsLean.Global.powerCost volume e.p e.q f g (F, G) := by
  simp [HlsLean.Global.powerCost, HlsLean.Stability.powerNorm, HlsLean.Stability.moment,
    Real.norm_eq_abs]

/-- Direct bridge for `bianchiEgnellDeficit` once `(sharpSWConstant e).toReal` is identified
with the real sharp constant `C`. -/
theorem bianchiEgnellDeficit_eq_of_sharp_eq {n : ℕ} (e : BareExponents n) {C : ℝ}
    (hC : (sharpSWConstant e).toReal = C) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bianchiEgnellDeficit e f g = 1 - |e.toGlobal.pairing (f, g)| / C := by
  rw [bianchiEgnellDeficit, swFunctional_eq_global_pairing, hC]

/-- Direct bridge identifying `bareMazurDistSq` with the infimum of `Global.mazurCost`
over `{z | e.toGlobal.extremal z}`. -/
theorem bareMazurDistSq_eq_sInf_of_ext_iff {n : ℕ} (e : BareExponents n)
    (hext : ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F G ↔ e.toGlobal.extremal (F, G))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bareMazurDistSq e f g =
      sInf (HlsLean.Global.mazurCost volume e.p e.q f g '' {z | e.toGlobal.extremal z}) := by
  unfold bareMazurDistSq
  congr 1
  ext d
  constructor
  · rintro ⟨F, G, hFG, rfl⟩
    refine ⟨(F, G), (hext F G).mp hFG, ?_⟩
    simp only [HlsLean.Global.mazurCost, integral_bareMazurMap_sq_eq_mazurDistSq]
  · rintro ⟨⟨F, G⟩, hFG, rfl⟩
    refine ⟨F, G, (hext F G).mpr hFG, ?_⟩
    simp only [HlsLean.Global.mazurCost, integral_bareMazurMap_sq_eq_mazurDistSq]

/-- Direct bridge identifying `bareLpPowerDist` with the infimum of `Global.powerCost`
over `{z | e.toGlobal.extremal z}`. -/
theorem bareLpPowerDist_eq_sInf_of_ext_iff {n : ℕ} (e : BareExponents n)
    (hext : ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
      IsBareExtremal e F G ↔ e.toGlobal.extremal (F, G))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    bareLpPowerDist e f g =
      sInf (HlsLean.Global.powerCost volume e.p e.q f g '' {z | e.toGlobal.extremal z}) := by
  unfold bareLpPowerDist
  congr 1
  ext d
  constructor
  · rintro ⟨F, G, hFG, rfl⟩
    exact ⟨(F, G), (hext F G).mp hFG, (lpPowerCost_eq_global_powerCost e f g F G).symm⟩
  · rintro ⟨⟨F, G⟩, hFG, rfl⟩
    exact ⟨F, G, (hext F G).mpr hFG, lpPowerCost_eq_global_powerCost e f g F G⟩

/-- Exact equivalence `IsBareExtremal e f g ↔ e.toGlobal.extremal (f, g)` given the finite
`HLSBound` pairing/supremum identification (supplied in 3 lines by `BareBridge`). -/
theorem isBareExtremal_iff_global_extremal_of_bridge {n : ℕ} (e : BareExponents n)
    (hpair_eq : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      e.toGlobal.unitPair (f, g) → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      swFunctionalENNReal n e.α e.β e.γ
        (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y)) =
        ENNReal.ofReal (e.toGlobal.pairing (f, g)))
    (hpair_nn : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      e.toGlobal.unitPair (f, g) → (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
      0 ≤ e.toGlobal.pairing (f, g))
    (hsharp_le : ∀ z : HlsLean.Global.Pair n,
      e.toGlobal.unitPair z → ENNReal.ofReal |e.toGlobal.pairing z| ≤ sharpSWConstant e)
    (hsharp_sup : ∀ C : ℝ≥0∞,
      (∀ z : HlsLean.Global.Pair n,
        e.toGlobal.unitPair z → ENNReal.ofReal |e.toGlobal.pairing z| ≤ C) →
      sharpSWConstant e ≤ C)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBareExtremal e f g ↔ e.toGlobal.extremal (f, g) := by
  constructor
  · rintro ⟨hfm, hgm, hf_nn, hg_nn, hfn, hgn, hatt⟩
    have hunit : e.toGlobal.unitPair (f, g) :=
      (unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfn, hgn⟩
    refine ⟨hunit, hf_nn.and hg_nn, fun z hz => ?_⟩
    have h1 := hsharp_le z hz
    rw [← hatt, hpair_eq f g hunit hf_nn hg_nn] at h1
    have hnn := hpair_nn f g hunit hf_nn hg_nn
    rw [abs_of_nonneg hnn]
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h1
  · rintro ⟨hunit, hnn, hmax⟩
    obtain ⟨hfm, hgm, hfn, hgn⟩ := (unitPair_iff_eLpNorm_eq_one e f g).mp hunit
    have hf_nn : ∀ᵐ x, 0 ≤ f x := hnn.mono fun _ h => h.1
    have hg_nn : ∀ᵐ x, 0 ≤ g x := hnn.mono fun _ h => h.2
    refine ⟨hfm, hgm, hf_nn, hg_nn, hfn, hgn, le_antisymm ?_ ?_⟩
    · exact swFunctionalENNReal_le_sharpSWConstant_of_ae e hfm hgm hf_nn hg_nn hfn hgn
    · rw [hpair_eq f g hunit hf_nn hg_nn]
      refine hsharp_sup _ (fun z hz => ?_)
      have hle := hmax z hz
      rw [abs_of_nonneg (hpair_nn f g hunit hf_nn hg_nn)] at hle
      exact ENNReal.ofReal_le_ofReal hle

end HlsLean.Bare

