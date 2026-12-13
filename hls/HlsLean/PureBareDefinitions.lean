import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Critical Stein–Weiss inequalities on Euclidean space

All parameters, scalar classes, test spaces and normalization conventions
are defined here independently of the proofs of the analytic results.
The nonnegative sharp constant is extended-real. Signed and complex
pairings are bilinear and use the modulus for the objective.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace HlsLean.PureBare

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
  rw [P, div_add_one (sub_pos.mpr e.hp).ne', add_comm (1 : ℝ), sub_add_cancel]

theorem q_conj_eq : e.Q + 1 = e.q / (e.q - 1) := by
  rw [Q, div_add_one (sub_pos.mpr e.hq).ne', add_comm (1 : ℝ), sub_add_cancel]

theorem a_eq : e.a = (n : ℝ) * (1 - 1 / e.p) := by
  rw [a, e.p_conj_eq, div_div_eq_mul_div, one_sub_div e.p_pos.ne', mul_div_assoc]

theorem b_eq : e.b = (n : ℝ) * (1 - 1 / e.q) := by
  rw [b, e.q_conj_eq, div_div_eq_mul_div, one_sub_div e.q_pos.ne', mul_div_assoc]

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
    rw [one_sub_div hn0]
    exact congrArg (fun t : ℝ => t / (n : ℝ)) (by ring)
  linarith

theorem inv_p_add_inv_q_gt_one : 1 < 1 / e.p + 1 / e.q := by
  rw [e.inv_p_add_inv_q_eq]
  exact lt_add_of_pos_right 1 (div_pos e.δ_pos e.dim_pos)

theorem PQ_sub_one : e.P * e.Q - 1 = (e.δ / (n : ℝ)) * (e.P + 1) * (e.Q + 1) := by
  have hp : 1 / e.p * (e.P + 1) = e.P := by
    rw [e.p_conj_eq, ← mul_div_assoc, one_div_mul_cancel e.p_pos.ne', P]
  have hq : 1 / e.q * (e.Q + 1) = e.Q := by
    rw [e.q_conj_eq, ← mul_div_assoc, one_div_mul_cancel e.q_pos.ne', Q]
  have hsum : e.δ / (n : ℝ) = 1 / e.p + 1 / e.q - 1 := by linarith [e.inv_p_add_inv_q_eq]
  rw [hsum, sub_mul, add_mul, hp, one_mul, sub_mul, add_mul,
    mul_right_comm (1 / e.q) (e.P + 1), hq]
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
  have hna : (n : ℝ) + e.α ≠ 0 := (add_pos e.dim_pos e.hα_pos).ne'
  have hc := e.inv_p_add_inv_q_eq
  rw [BareExponents.δ, hβ, hγ, sub_zero, sub_zero, hpq, ← add_div,
    one_add_one_eq_two, one_add_div hn0] at hc
  have hq : e.q = 2 * (n : ℝ) / ((n : ℝ) + e.α) := by
    rw [eq_div_iff hna, mul_comm e.q]
    exact ((div_eq_div_iff e.q_pos.ne' hn0).mp hc).symm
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

/-! ## Section 3: Explicit Non-Vacuity Witnesses -/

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
    rw [add_zero, add_zero, one_div_div, ← add_div, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← add_div, div_eq_iff hn']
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
      rw [div_mul_eq_mul_div, neg_mul, mul_div_cancel₀ _ hna_pos.ne']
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

/-! ## Further numerical witnesses

The Newtonian endpoint belongs to both order ranges. The witnesses below
also distinguish the two power regimes strictly above that endpoint. -/

def IsHighOrder {n : ℕ} (e : BareExponents n) : Prop := 2 ≤ e.α

namespace NonVacuity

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

theorem witness_newtonian_weighted_sublinear :
    ∃ e : BareExponents 3, e.α = 2 ∧ IsHighOrder e ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 3 ∧ e.q = 6 / 5 ∧ e.β = 5 / 4 ∧ e.γ = 1 / 4 := by
  refine ⟨⟨by decide, 2, 3, 6 / 5, 5 / 4, 1 / 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsWeighted, IsSublinear,
    BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_newtonian_unweighted_sublinear :
    ∃ e : BareExponents 5, e.α = 2 ∧ IsHighOrder e ∧ IsUnweightedSymmetric e ∧ IsSublinear e ∧
      e.p = 20 / 9 ∧ e.q = 20 / 19 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 2, 20 / 9, 20 / 19, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsUnweightedSymmetric, IsSublinear,
    BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_high_order_convex :
    ∃ e : BareExponents 4, e.α = 3 ∧ IsHighOrder e ∧ IsUnweightedSymmetric e ∧ IsSuperlinear e ∧
      e.p = 8 / 7 ∧ e.q = 8 / 7 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 3, 8 / 7, 8 / 7, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsUnweightedSymmetric, IsSuperlinear,
    BareExponents.P, BareExponents.Q]

theorem witness_high_order_weighted_convex :
    ∃ e : BareExponents 4, e.α = 3 ∧ IsHighOrder e ∧ IsWeighted e ∧ IsSuperlinear e ∧
      e.p = 4 / 3 ∧ e.q = 4 / 3 ∧ e.β = 1 / 2 ∧ e.γ = 1 / 2 := by
  refine ⟨⟨by decide, 3, 4 / 3, 4 / 3, 1 / 2, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsWeighted, IsSuperlinear,
    BareExponents.P, BareExponents.Q]

theorem witness_high_order_sublinear :
    ∃ e : BareExponents 7, e.α = 3 ∧ IsHighOrder e ∧ IsUnweightedSymmetric e ∧ IsSublinear e ∧
      e.p = 28 / 13 ∧ e.q = 28 / 27 ∧ e.β = 0 ∧ e.γ = 0 := by
  refine ⟨⟨by decide, 3, 28 / 13, 28 / 27, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsUnweightedSymmetric, IsSublinear,
    BareExponents.P, BareExponents.Q, min_lt_iff]

theorem witness_high_order_weighted_sublinear :
    ∃ e : BareExponents 4, e.α = 3 ∧ IsHighOrder e ∧ IsWeighted e ∧ IsSublinear e ∧
      e.p = 3 ∧ e.q = 12 / 11 ∧ e.β = 11 / 6 ∧ e.γ = 1 / 6 := by
  refine ⟨⟨by decide, 3, 3, 12 / 11, 11 / 6, 1 / 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [IsHighOrder, IsWeighted, IsSublinear,
    BareExponents.P, BareExponents.Q, min_lt_iff]

end NonVacuity

/-! ## Theorems 1–3. Densities, energy and the physical operator -/

open scoped InnerProductSpace ZeroAtInfty FourierTransform ContDiff
variable {n : ℕ}

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RF (n : ℕ) := X n → ℝ
abbrev CF (n : ℕ) := X n → ℂ

def mass (d : ℝ) (U : RF n) : ℝ := ∫ x, U x ^ (d + 1)
def sharpEnergy (e : BareExponents n) : ℝ :=
  (sharpSWConstant e).toReal ^ (-(n : ℝ) / e.δ)
def potL (e : BareExponents n) (F : RF n) : RF n :=
  fun x => sharpEnergy e ^ (1 / (e.P + 1)) * F x ^ (e.p - 1)
def potR (e : BareExponents n) (G : RF n) : RF n :=
  fun x => sharpEnergy e ^ (1 / (e.Q + 1)) * G x ^ (e.q - 1)
def FromOpt (e : BareExponents n) (U V : RF n) : Prop :=
  ∃ F G : RF n, IsBareExtremal e F G ∧
    U =ᵐ[volume] potL e F ∧ V =ᵐ[volume] potR e G

def UnitR (e : BareExponents n) (f g : RF n) : Prop :=
  MemLp f (ENNReal.ofReal e.p) volume ∧ MemLp g (ENNReal.ofReal e.q) volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1

def rowL (e : BareExponents n) (V k : RF n) (x y : X n) : ℝ :=
  swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)
def rowR (e : BareExponents n) (U h : RF n) (y x : X n) : ℝ :=
  swKernel n e.α e.γ e.β y x * (U x ^ e.P * h x)

/-- Coupled real kernel from the integral equations, with the same left
mass in both densities. This formulation does not require a choice of
operator, representatives of the geometric modes, or a spectral gap. -/
def HasCoupledKernelDim (e : BareExponents n) (U V : RF n) (d : ℕ) : Prop :=
  let m := mass e.P U
  let μU : Measure (X n) :=
    volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1))
  let μV : Measure (X n) :=
    volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))
  ∃ K : Submodule ℝ (Lp ℝ 2 μU × Lp ℝ 2 μV),
    (∀ z : Lp ℝ 2 μU × Lp ℝ 2 μV, z ∈ K ↔
      (∀ᵐ x, z.1 x = e.Q * (∫ y, rowL e V z.2 x y) / U x) ∧
      (∀ᵐ y, z.2 y = e.P * (∫ x, rowR e U z.1 y x) / V y)) ∧
    Module.finrank ℝ K = d

/-- Squared approximation numbers, indexed from zero. The finite-dimensional
condition rules out a spurious rank of zero for an infinite-dimensional range. -/
def sqSV {H J : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (T : H →L[ℝ] J) (j : ℕ) : ℝ :=
  (sInf {r : ℝ | ∃ L : H →L[ℝ] J,
      FiniteDimensional ℝ (LinearMap.range L.toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ j ∧ r = ‖T - L‖}) ^ 2

def law (d : ℝ) (U : RF n) : Measure (X n) :=
  volume.withDensity (fun x => (ENNReal.ofReal (mass d U))⁻¹ * ‖U x‖ₑ ^ (d + 1))
abbrev LU (e : BareExponents n) (U : RF n) := Lp ℝ 2 (law e.P U)
abbrev LV (e : BareExponents n) (V : RF n) := Lp ℝ 2 (law e.Q V)
abbrev Forward (e : BareExponents n) (U V : RF n) := LV e V →L[ℝ] LU e U
abbrev Backward (e : BareExponents n) (U V : RF n) := LU e U →L[ℝ] LV e V
abbrev Coupled (e : BareExponents n) (U V : RF n) := LU e U × LV e V

def RadAt (c : X n) (f : RF n) : Prop :=
  ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ x, f x = g ‖x - c‖
def OffRad (c : X n) {μ : Measure (X n)} (h : Lp ℝ 2 μ) : Prop :=
  ∀ k : Lp ℝ 2 μ, RadAt c k → ⟪h, k⟫_ℝ = 0

/-- The two conditional expectations act on every vector of their respective
energy spaces. The radial restriction is extended by zero off the radial subspace. -/
def Physical (e : BareExponents n) (U V : RF n) (c : X n)
    (C D₀ : Forward e U V) (D : Backward e U V) : Prop :=
  IsBarePotentialSystem e U V ∧ (IsWeighted e → c = 0) ∧
  RadAt c U ∧ RadAt c V ∧
  IsProbabilityMeasure (law e.P U) ∧ IsProbabilityMeasure (law e.Q V) ∧
  IsCompactOperator C ∧ IsCompactOperator D₀ ∧
  (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
    C k x = (∫ y, rowL e V k x y) / U x) ∧
  (∀ h : LU e U, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
    D h y = (∫ x, rowR e U h y x) / V y) ∧
  (∀ k h, ⟪C k, h⟫_ℝ = ⟪k, D h⟫_ℝ) ∧
  (∀ k : LV e V, RadAt c k → D₀ k = C k ∧ RadAt c (C k)) ∧
  (∀ k : LV e V, OffRad c k → D₀ k = 0) ∧
  (∀ h : LU e U, RadAt c h → RadAt c (D h))

def CountAbove (e : BareExponents n) {U V : RF n}
    (R : Forward e U V) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 < e.P * e.Q * sqSV R j ↔ j < m

def HasIndex (e : BareExponents n) (U V : RF n) (m : ℕ) : Prop :=
  ∃ (c : X n) (C R : Forward e U V) (D : Backward e U V),
    Physical e U V c C R D ∧ CountAbove e R m

def Third (e : BareExponents n) (τ : ℝ) : Prop :=
  ∃ (U V : RF n) (c : X n) (C R : Forward e U V) (D : Backward e U V),
    FromOpt e U V ∧ Physical e U V c C R D ∧ τ = e.P * e.Q * sqSV R 2

def profileAt (c : X n) (h : ℝ → ℝ) : RF n := fun x => h ‖x - c‖
def testPair (e : BareExponents n) (U : RF n) (c : X n)
    (h k : ℝ → ℝ) : ℝ :=
  ∫ x, profileAt c h x * profileAt c k x * U x ^ (e.P + 1)
def testOutput (e : BareExponents n) (U V : RF n) (c : X n)
    (h : ℝ → ℝ) : ℝ :=
  e.P * e.Q * ∫ y, ((∫ x, rowR e U (profileAt c h) y x) / V y) ^ 2 *
    V y ^ (e.Q + 1)
def boundedProfile (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ ∃ B : ℝ, ∀ t, |h t| ≤ B

def UniqueOrbit (e : BareExponents n) : Prop :=
  ∃ U V F G : RF n, IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
    IsCenteredNormalization e U V F G ∧ RadialMorseTest e U V ∧
    U =ᵐ[volume] potL e F ∧ V =ᵐ[volume] potR e G ∧
    (∀ f g, IsBareExtremal e f g ↔ SameNormalizedOrbit e F G f g) ∧
    (∀ u v, FromOpt e u v ↔ SamePotentialOrbit e U V u v) ∧
    (∀ u v, FromOpt e u v ↔ IsBarePotentialSystem e u v ∧ HasIndex e u v 1)

def Classified (e : BareExponents n) : Prop :=
  ∃ F G : RF n, IsBareExtremal e F G ∧
    IsBarePotentialSystem e (potL e F) (potR e G) ∧
    (∀ U V, IsBarePotentialSystem e U V →
      SamePotentialOrbit e (potL e F) (potR e G) U V) ∧
    (∀ u v w z, IsBareEulerLagrange e u v → IsBareEulerLagrange e w z →
      SameNormalizedOrbit e u v w z) ∧
    (∀ f g, IsBareExtremal e f g → SameNormalizedOrbit e F G f g)

/-- Logarithmic derivative along dilation and translation of a regular representative. -/
def Score (c : X n) (a : ℝ) (W : RF n) (s : ℝ) (v : X n) (h : RF n) : Prop :=
  ∀ᵐ x, HasDerivAt
    (fun t : ℝ => Real.exp (a * s * t) *
      W (c + Real.exp (s * t) • (x - c - t • v))) (W x * h x) 0

def IsMode (e : BareExponents n) {U V : RF n}
    (C : Forward e U V) (D : Backward e U V) (z : Coupled e U V) : Prop :=
  z.1 = e.Q • C z.2 ∧ z.2 = e.P • D z.1

def KernelConclusion (e : BareExponents n) (U V : RF n) (c : X n)
    (C R : Forward e U V) (D : Backward e U V) : Prop :=
  ∃ (U' V' : RF n) (J : (ℝ × X n) →ₗ[ℝ] Coupled e U V)
      (K : Submodule ℝ (Coupled e U V)),
    U' =ᵐ[volume] U ∧ V' =ᵐ[volume] V ∧
    DifferentiableOn ℝ U' ({c} : Set (X n))ᶜ ∧
    DifferentiableOn ℝ V' ({c} : Set (X n))ᶜ ∧
    (∀ z, z ∈ K ↔ IsMode e C D z) ∧
    (∀ s v, J (s,v) = 0 ↔ s = 0 ∧ (IsWeighted e ∨ v = 0)) ∧
    (∀ s v, (IsWeighted e → v = 0) →
      Score c e.a U' s v (J (s,v)).1 ∧ Score c e.b V' s v (J (s,v)).2) ∧
    (∀ w, J w ∈ K) ∧
    RadAt c (J (1,0)).1 ∧ RadAt c (J (1,0)).2 ∧
    (∀ z : Coupled e U V,
      (z ∈ K ∧ OffRad c z.1 ∧ OffRad c z.2) ↔ ∃ v : X n, z = J (0,v)) ∧
    (IsWeighted e → Real.sqrt (e.P * e.Q) * ‖C - R‖ < 1) ∧
    (FromOpt e U V →
      K = LinearMap.range J ∧ FiniteDimensional ℝ K ∧
      Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1))

def AtOrder (α : ℝ) (e : BareExponents n) : Prop :=
  e.α = α ∧ IsUnweightedSymmetric e
def tilt (e : BareExponents n) : ℝ := e.a / e.lam

/-! ### Endpoint profile and radial compression -/

def area (n : ℕ) : ℝ := (volume : Measure (X n)).toSphere.real univ
def rieszRow (α : ℝ) (f : RF n) (x y : X n) : ℝ :=
  ‖x - y‖ ^ (α - (n : ℝ)) * f y
def rieszT (α : ℝ) (f : RF n) (x : X n) : ℝ := ∫ y, rieszRow α f x y
def edgeQ (n : ℕ) (α : ℝ) : ℝ := α / ((n : ℝ) - α)
def edgeP (n : ℕ) (α : ℝ) : ℝ := (n : ℝ) * (1 + edgeQ n α)

def EdgeSource (e : BareExponents n) (f : RF n) : Prop :=
  let w := e.lam * e.Q - e.α
  0 < w ∧ 0 < area n ∧ IsUnweightedSymmetric e ∧
  ∃ (U V W Z : RF n) (l : ℝ),
    FromOpt e U V ∧ IsBarePotentialSystem e U V ∧ RadAt 0 U ∧ RadAt 0 V ∧
    0 < l ∧ l ^ (1 - e.P * e.Q) = w / area n ∧
    W =ᵐ[volume] (fun x => l * U x) ∧ Z =ᵐ[volume] (fun x => l ^ e.P * V x) ∧
    Continuous W ∧ Continuous Z ∧ W 0 = 1 ∧
    (∀ x, 0 < W x ∧ 0 < Z x) ∧ f = (fun x => W x ^ e.P) ∧
    ∀ x, Integrable (rieszRow e.α f x) volume ∧
      Integrable (rieszRow e.α (fun y => Z y ^ e.Q) x) volume ∧
      Z x = rieszT e.α f x ∧
      W x = (w / area n) * rieszT e.α (fun y => Z y ^ e.Q) x

def subtracted (α : ℝ) (f : RF n) (x y : X n) : ℝ :=
  (‖x - y‖ ^ (α - (n : ℝ)) - ‖y‖ ^ (α - (n : ℝ))) *
    (rieszT α f y) ^ (edgeQ n α)

def EdgeEq (α : ℝ) (f : RF n) : Prop :=
  (∀ x, 0 < f x) ∧ f 0 = 1 ∧ Integrable f volume ∧
  (∀ x y : X n, ‖x‖ ≤ ‖y‖ → f y ≤ f x) ∧
  ∀ x, Integrable (rieszRow α f x) volume ∧ Integrable (subtracted α f x) volume ∧
    Real.log (f x) = edgeP n α / area n * ∫ y, subtracted α f x y

abbrev LogL2 := Lp ℝ 2 (volume : Measure ℝ)
abbrev LogOp := LogL2 →L[ℝ] LogL2

def lagAvg (α : ℝ) (d : X n) (t : ℝ) : ℝ :=
  if t = 0 then 0 else
    (area n)⁻¹ * ∫ θ : Metric.sphere (0 : X n) 1,
      ‖Real.exp t • (θ : X n) - d‖ ^ (α - (n : ℝ))
        ∂(volume : Measure (X n)).toSphere
def rootRho (d : X n) (f : RF n) (t : ℝ) : ℝ :=
  Real.sqrt (area n * Real.exp ((n : ℝ) * t) * f (Real.exp t • d))
def edgeB (α : ℝ) (d : X n) (f : RF n) (s : ℝ) : ℝ :=
  Real.exp (((n : ℝ) - α) * s) * rieszT α f (Real.exp s • d)
def edgeKernel (α : ℝ) (d : X n) (f : RF n) (t s : ℝ) : ℝ :=
  rootRho d f t * (lagAvg α d (t - s) - (if 0 < s then 1 else 0)) *
    (edgeB α d f s) ^ ((edgeQ n α - 1) / 2)
def EdgeOp (α : ℝ) (f : RF n) (M : LogOp) : Prop :=
  ∃ (d : X n) (u : LogL2) (N : LogOp),
    ‖d‖ = 1 ∧ u ≠ 0 ∧ (∀ᵐ t, u t = rootRho d f t) ∧
    (∀ s, 0 < edgeB α d f s) ∧
    (∀ h : LogL2, (∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧
      ∀ᵐ s, |h s| ≤ B ∧ (R < |s| → h s = 0)) →
      ∀ᵐ t, Integrable (fun s => edgeKernel α d f t s * h s) volume ∧
        N h t = ∫ s, edgeKernel α d f t s * h s) ∧
    ∀ h : LogL2, M h = Real.sqrt (edgeP n α * edgeQ n α) •
      (N h - (⟪N h, u⟫_ℝ / ⟪u, u⟫_ℝ) • u)

def StableEdge (α : ℝ) (f : RF n) : Prop :=
  EdgeEq α f ∧ ∃ M : LogOp, EdgeOp α f M ∧ ‖M‖ ≤ 1

def SourceLimit (g : ℕ → RF n) (f : RF n) : Prop :=
  TendstoLocallyUniformly g f atTop ∧
  (∀ᶠ i in atTop, Integrable (g i) volume) ∧
  Tendsto (fun i => eLpNorm (fun x => g i x - f x) 1 volume) atTop (𝓝 0)

def AtEdge (E : ℕ → BareExponents n) (f : RF n) (M : LogOp) : Prop :=
  (∀ g : ℕ → RF n, (∀ i, EdgeSource (E i) (g i)) → SourceLimit g f) ∧
  (∀ τ : ℕ → ℝ, (∀ i, Third (E i) (τ i)) → Tendsto τ atTop (𝓝 (sqSV M 1)))

/-! ### Subarcs of the critical hyperbola -/

def StripOrder (n : ℕ) : Set ℝ := Ioo 0 (min 2 ((n : ℝ) / 2))

def Subarc (n : ℕ) (α : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ IsPreconnected K ∧
  ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2 ∧ min z.1 z.2 ≤ 1 ∧
    (z.1 + 1)⁻¹ + (z.2 + 1)⁻¹ = 1 - α / (n : ℝ)
def OnArc (α : ℝ) (K : Set (ℝ × ℝ)) (e : BareExponents n) : Prop :=
  AtOrder α e ∧ (e.P, e.Q) ∈ K

abbrev Cyl := C₀(ℝ, ℝ) × C₀(ℝ, ℝ)
def Profiles (e : BareExponents n) (U V : RF n) (z : Cyl) : Prop :=
  ∃ u v : RF n, SamePotentialOrbit e U V u v ∧
    IsBarePotentialSystem e u v ∧
    (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
    ∀ᵐ x : X n, z.1 (Real.log ‖x‖) = ‖x‖ ^ e.a * u x ∧
                 z.2 (Real.log ‖x‖) = ‖x‖ ^ e.b * v x

def EnergyLimit (a : ℕ → ℝ) (w : ℕ → C₀(ℝ, ℝ)) (b : ℝ) (u : C₀(ℝ, ℝ)) : Prop :=
  Integrable (fun t => u t ^ (b + 1)) volume ∧
  (∀ i, Integrable (fun t => w i t ^ (a i + 1)) volume) ∧
  Tendsto (fun i => eLpNorm
    (fun t => w i t ^ (a i + 1) - u t ^ (b + 1)) 1 volume) atTop (𝓝 0) ∧
  Tendsto (fun i => eLpNorm (fun t => w i t - u t)
    (ENNReal.ofReal (a i + 1)) volume) atTop (𝓝 0)

/-! ### Unit spheres and the kernel on the product space -/

def UnitC (e : BareExponents n) (f g : CF n) : Prop :=
  MemLp f (ENNReal.ofReal e.p) volume ∧ MemLp g (ENNReal.ofReal e.q) volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1
def prodC (e : BareExponents n) (f g : CF n) (z : X n × X n) : ℂ :=
  f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2

def opL (e : BareExponents n) (g : RF n) (x : X n) : ℝ :=
  ∫ y, swKernel n e.α e.β e.γ x y * g y

/-! ## Scalar classes and distances

The infima run over all maximizing pairs in the chosen class. In particular
there is no prior choice of an optimizer and no uniqueness assumption. -/

def UnitNonneg (e : BareExponents n) (f g : RF n) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ y, 0 ≤ g y) ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1

/-- The complex pairing is bilinear, with no conjugation in the second slot. -/
def swFunctionalComplex (e : BareExponents n) (f g : CF n) : ℂ :=
  ∫ z, prodC e f g z ∂volume.prod volume

def bianchiEgnellDeficitReal (e : BareExponents n) (f g : RF n) : ℝ :=
  bianchiEgnellDeficit e f g

def bianchiEgnellDeficitComplex (e : BareExponents n) (f g : CF n) : ℝ :=
  1 - ‖swFunctionalComplex e f g‖ / (sharpSWConstant e).toReal

def IsBareExtremalReal (e : BareExponents n) (f g : RF n) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
  ‖swFunctional n e.α e.β e.γ f g‖ₑ = sharpSWConstant e

def IsBareExtremalComplex (e : BareExponents n) (f g : CF n) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧
  eLpNorm g (ENNReal.ofReal e.q) volume = 1 ∧
  ‖swFunctionalComplex e f g‖ₑ = sharpSWConstant e

/-- Two independent constant signs and one geometric action on both slots. -/
def SameRealOrbit (e : BareExponents n) (F G f g : RF n) : Prop :=
  ∃ (s₁ s₂ lam : ℝ) (x₀ : X n),
    s₁ ∈ ({-1, 1} : Set ℝ) ∧ s₂ ∈ ({-1, 1} : Set ℝ) ∧
    0 < lam ∧ (IsWeighted e → x₀ = 0) ∧
    (∀ᵐ x, f x = s₁ * lam ^ ((n : ℝ) / e.p) * F (lam • (x - x₀))) ∧
    (∀ᵐ y, g y = s₂ * lam ^ ((n : ℝ) / e.q) * G (lam • (y - x₀)))

/-- Independent phases correspond to maximizing the absolute value. -/
def SameComplexOrbit (e : BareExponents n) (F G f g : CF n) : Prop :=
  ∃ (u v : ℂ) (lam : ℝ) (x₀ : X n),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < lam ∧ (IsWeighted e → x₀ = 0) ∧
    (∀ᵐ x, f x = u * ((lam ^ ((n : ℝ) / e.p) : ℝ) : ℂ) * F (lam • (x - x₀))) ∧
    (∀ᵐ y, g y = v * ((lam ^ ((n : ℝ) / e.q) : ℝ) : ℂ) * G (lam • (y - x₀)))

def bareMazurMapComplex (p : ℝ) (z : ℂ) : ℂ := ‖z‖ ^ (p / 2 - 1) • z

def bareMazurDistSqReal (e : BareExponents n) (f g : RF n) : ℝ :=
  sInf {d : ℝ | ∃ F G, IsBareExtremalReal e F G ∧
    d = (∫ x, (bareMazurMap e.p (f x) - bareMazurMap e.p (F x)) ^ 2) +
        (∫ y, (bareMazurMap e.q (g y) - bareMazurMap e.q (G y)) ^ 2)}

def bareMazurDistSqComplex (e : BareExponents n) (f g : CF n) : ℝ :=
  sInf {d : ℝ | ∃ F G, IsBareExtremalComplex e F G ∧
    d = (∫ x, ‖bareMazurMapComplex e.p (f x) - bareMazurMapComplex e.p (F x)‖ ^ 2) +
        (∫ y, ‖bareMazurMapComplex e.q (g y) - bareMazurMapComplex e.q (G y)‖ ^ 2)}

/-- Joint power cost. The infimum uses the same competitor in both terms. -/
def powerDistAt {𝕂 : Type} [NormedAddCommGroup 𝕂] (e : BareExponents n)
    (opt : (X n → 𝕂) → (X n → 𝕂) → Prop) (s t : ℝ) (f g : X n → 𝕂) : ℝ :=
  sInf {d : ℝ | ∃ F G, opt F G ∧ d =
    (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
    (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal ^ t}

def barePowerDistAt (e : BareExponents n) (s t : ℝ) (f g : RF n) : ℝ :=
  powerDistAt e (IsBareExtremal e) s t f g

def barePowerDistAtReal (e : BareExponents n) (s t : ℝ) (f g : RF n) : ℝ :=
  powerDistAt e (IsBareExtremalReal e) s t f g

def barePowerDistAtComplex (e : BareExponents n) (s t : ℝ) (f g : CF n) : ℝ :=
  powerDistAt e (IsBareExtremalComplex e) s t f g

def bareLpPowerDistReal (e : BareExponents n) : RF n → RF n → ℝ :=
  barePowerDistAtReal e (max 2 e.p) (max 2 e.q)

def bareLpPowerDistComplex (e : BareExponents n) : CF n → CF n → ℝ :=
  barePowerDistAtComplex e (max 2 e.p) (max 2 e.q)

/-! ## Theorems 4 and 5

The cutoff is on distance, while the denominator is squared distance.
Use the extended real line before any finiteness theorem: the infimum of
an empty punctured neighborhood is positive infinity. -/

def stabilityRatios {F : Type} (unit : F → F → Prop) (deficit distSq : F → F → ℝ)
    (window : Set ℝ) : Set EReal :=
  {r | ∃ f g, unit f g ∧ 0 < distSq f g ∧ Real.sqrt (distSq f g) ∈ window ∧
    r = ((deficit f g / distSq f g : ℝ) : EReal)}

def localCoefficient {F : Type} (unit : F → F → Prop) (deficit distSq : F → F → ℝ) : EReal :=
  Filter.liminf (fun τ : ℝ => sInf (stabilityRatios unit deficit distSq (Iic τ))) (𝓝[>] 0)

def globalCoefficient {F : Type} (unit : F → F → Prop) (deficit distSq : F → F → ℝ) : EReal :=
  sInf (stabilityRatios unit deficit distSq univ)

def c_loc (e : BareExponents n) : EReal :=
  localCoefficient (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)

def c_locReal (e : BareExponents n) : EReal :=
  localCoefficient (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)

def c_locComplex (e : BareExponents n) : EReal :=
  localCoefficient (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)

def c_best (e : BareExponents n) : EReal :=
  globalCoefficient (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)

def c_bestReal (e : BareExponents n) : EReal :=
  globalCoefficient (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)

def c_bestComplex (e : BareExponents n) : EReal :=
  globalCoefficient (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)

/-! ## Theorem 6. The four independent coordinates

The image is a subset of a normed vector space. The order varies with
the coordinates, including on the two zero-weight faces. -/

abbrev Coordinates := ℝ × ℝ × ℝ × ℝ

def coordinates (e : BareExponents n) : Coordinates := (1 / e.p, 1 / e.q, e.β, e.γ)

def orderAt (n : ℕ) (z : Coordinates) : ℝ :=
  n * (z.1 + z.2.1 - 1) + z.2.2.1 + z.2.2.2

theorem orderAt_coordinates (e : BareExponents n) : orderAt n (coordinates e) = e.α := by
  dsimp only [coordinates, orderAt]
  have h := (div_eq_iff e.dim_pos.ne').mp
    (show ((n : ℝ) - e.α + e.β + e.γ) / n = 2 - (1 / e.p + 1 / e.q) by linarith [e.hcrit])
  linarith

theorem coordinates_injective : Function.Injective (coordinates (n := n)) := by
  intro e e' h
  have ha := congrArg (orderAt n) h
  rw [orderAt_coordinates, orderAt_coordinates] at ha
  simp only [coordinates, Prod.mk.injEq, one_div, inv_inj] at h
  exact BareExponents.ext ha h.1 h.2.1 h.2.2.1 h.2.2.2

def coordinateDomain (n : ℕ) : Set Coordinates := Set.range (coordinates (n := n))

def coordinateEquiv (n : ℕ) : BareExponents n ≃ coordinateDomain n :=
  Equiv.ofInjective coordinates coordinates_injective

def logSharpAt (z : coordinateDomain n) : ℝ :=
  Real.log (sharpSWConstant ((coordinateEquiv n).symm z)).toReal

/-- Fix the scale by the median of the first marginal. -/
def MedianOne (e : BareExponents n) (F : RF n) : Prop :=
  (∫ x in Metric.closedBall (0 : X n) 1, |F x| ^ e.p) = 1 / 2

/-! ## Theorem 7. Fractional Lane–Emden system -/

def symbol7 (α : ℝ) (φ : RF n) (ξ : X n) : ℂ :=
  (2 * Real.pi * ‖ξ‖) ^ α • 𝓕 (fun y => (φ y : ℂ)) ξ
def lap7 (α : ℝ) (φ : RF n) (x : X n) : ℝ := (𝓕⁻ (symbol7 α φ) x).re

/-- Mathlib's Fourier convention contributes the factor of 2π in the symbol. -/
def fracLap (α : ℝ) (φ : RF n) : RF n := lap7 α φ

def rieszPot (α : ℝ) (g : RF n) (x : X n) : ℝ :=
  (Real.Gamma (((n : ℝ) - α) / 2) /
    (2 ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2))) *
      ∫ y, ‖x - y‖ ^ (-((n : ℝ) - α)) * g y

def DistributionalSystem (α P Q : ℝ) (U V : RF n) : Prop :=
  (∀ φ : RF n, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x, U x * fracLap α φ x) = ∫ x, V x ^ Q * φ x) ∧
  (∀ φ : RF n, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x, V x * fracLap α φ x) = ∫ x, U x ^ P * φ x)

def RieszSystem (α P Q : ℝ) (U V : RF n) : Prop :=
  U =ᵐ[volume] rieszPot α (fun y => V y ^ Q) ∧
  V =ᵐ[volume] rieszPot α (fun x => U x ^ P)

end HlsLean.PureBare

/-! ## Independent check of the vocabulary module

Inspect the entire imported environment and all local declarations, including
auxiliaries generated by tactics and by the structure elaborator. -/

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let direct := (env.header.imports.map (·.module)).filter (· != `Init)
  if direct.isEmpty || modules.contains `Mathlib then throwError "Expected specific Mathlib imports"
  for m in direct do
    unless (`Mathlib).isPrefixOf m do throwError "Non-Mathlib import {m}"
  for m in modules do
    if (`HlsLean).isPrefixOf m || m.toString.startsWith "Scout" then
      throwError "Project dependency in PureBareDefinitions: {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    if let .axiomInfo _ := info then
      throwError "Local postulate {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden dependency {ax} in {name}"
    count := count + 1
  logInfo m!"PureBareDefinitions: {direct.size} Mathlib imports, {modules.size} imports transitively, 0 project imports. Checked {count} declarations against {allowed}."
