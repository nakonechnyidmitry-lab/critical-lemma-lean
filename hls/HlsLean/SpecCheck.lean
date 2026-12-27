import HlsLean.PureBareDefinitions
import HlsLean.PureBareThm5Defs
import HlsLean.Main
import Lean.Elab.Command

/-!
# Reference types for the public theorems of `HlsLean.Main`

The statements below are fixed Lean expressions over the two PureBare
dictionaries. Each has an explicit `@` check and an independent comparison
of its value with the exported theorem type by `Kernel.isDefEqGuarded`.
We check universe parameters, both name lists, and the public inventory.

This guards against one-sided changes to signatures. It does not detect
a coordinated edit to both sides or a change in the meaning of a shared
definition. The dictionary files are included in the verification manifest.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.PureBare
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff RealInnerProductSpace
open Real

namespace HlsLean.SpecCheck

/-! ### Existence and uniqueness -/

/-- Reference type for Stein–Weiss boundedness & Lieb existence (§1.1). -/
abbrev Spec_theorem_0_bound_and_existence : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
    ∃ F G : RF n, IsBareExtremal e F G ∧ IsRadialDecreasing F ∧ IsRadialDecreasing G

/-- Reference type for Theorem 1 (global uniqueness across all orders and scalar classes). -/
abbrev Spec_theorem_1_global_uniqueness_all_orders : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
        SamePotentialOrbit e U₀ V₀ (potL e F) (potR e G))

abbrev Spec_pure_theorem_1_exact_biimplication : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    UniqueOrbit e ∧
    ∃ F G : RF n, IsBareExtremal e F G ∧
      IsCenteredNormalization e (potL e F) (potR e G) F G ∧
      (∀ f g, IsBareExtremal e f g ↔ SameNormalizedOrbit e F G f g) ∧
      (∀ f g, IsBareExtremalReal e f g ↔ SameRealOrbit e F G f g) ∧
      (∀ f g, IsBareExtremalComplex e f g ↔
        SameComplexOrbit e (fun x => (F x : ℂ)) (fun y => (G y : ℂ)) f g) ∧
      (∀ u v, FromOpt e u v ↔ SamePotentialOrbit e (potL e F) (potR e G) u v) ∧
      (∀ u v, FromOpt e u v ↔ IsBarePotentialSystem e u v ∧ HasIndex e u v 1)

/-! ### Spectrum, linearized kernel and both endpoints -/

abbrev Spec_theorem_2i_full_spectrum_and_kernel : Prop :=
  ∀ (n : ℕ),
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
            (fun y => ENNReal.ofReal (g y)) < S))

abbrev Spec_pure_endpoint_mass_identity : Prop :=
  ∀ {n : ℕ} {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y : X n => ∫ w, ‖y-w‖ ^ (-l) * F w
          let areaN := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
          ∀ x : X n, let g := fun y : X n => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
                     Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, g y),
    let areaN := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
    let lam := (n:ℝ)-α
    let q := α/lam
    let Ω := fun (a r s : ℝ) => s ^ (-((n:ℝ)-a)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-a)/2) *
        (ascPochhammer ℝ j).eval (1-a/2)) /
        ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial:ℝ)) * (r/s)^(2*j)
    let lag := fun (a b c z : ℝ) => if z = 0 then 0 else
      exp (-b * max z 0 - c * max (-z) 0) * Ω a (exp (-|z|)) 1
    let k := lag α lam 0
    let ρ := fun (f : ℝ → ℝ) t => exp ((n:ℝ)*t) * (areaN * f t)
    let B := fun (f : ℝ → ℝ) (t : ℝ) => ∫ z, k z * ρ f (t+z)
    let μ := fun f => (volume.withDensity (fun t => ENNReal.ofReal (ρ f t))).map Real.exp
    let η := fun f => (volume.withDensity (fun t => ENNReal.ofReal (B f t ^ (q+1)))).map Real.exp
    let Op := fun (f : ℝ → ℝ) => Lp ℝ 2 (η f) →L[ℝ] Lp ℝ 2 (μ f)
    let second := fun f (M : Op f) =>
      ⨅ R : {R : Op f // R.rank ≤ (↑(1:ℕ) : Cardinal)}, ‖M - R.val‖₊
    let A := fun f (r s : ℝ) => (if r < s then Ω α r s else Ω α s r) /
      (exp (-lam * log s) * B f (log s))
    let acts := fun f (M : Op f) =>
      (∀ w, (∫ r, M w r ∂μ f) = 0) ∧
      ∀ w : Lp ℝ 2 (η f), (∃ b C : ℝ, ∀ᵐ y ∂η f, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
        ∃ c : ℝ, M w =ᵐ[μ f] fun r =>
          √((n:ℝ)*(q+1)*q) * (∫ y, A f r y * w y ∂η f) - c
    let result := fun (f : ℝ → ℝ) =>
      ContDiff ℝ 1 f ∧ Tendsto f atBot (𝓝 1) ∧
      (∃ C > 0, Tendsto (fun t => exp ((n:ℝ)*(q+1)*t) * f t) atTop (𝓝 C)) ∧
      Tendsto (B f) atTop (𝓝 1) ∧ IsProbabilityMeasure (μ f) ∧
      ∃ M : Op f, acts f M ∧ IsCompactOperator M ∧
        (∀ N : Op f, acts f N → N = M) ∧
        (0 < ‖M‖ → (second f M : ℝ) < ‖M‖) ∧
        (‖M‖ ≤ 1 → (second f M : ℝ)^2 < 1)
    (∫ y, F y) = 1 ∧ Continuous F ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      result (fun t : ℝ => F (exp t • v))

abbrev Spec_pure_endpoint_both_edges : Prop :=
  ∀ {n : ℕ} {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ)),
    let V : Type := EuclideanSpace ℝ (Fin n)
    let H : Type := Lp ℝ 2 (volume : Measure ℝ)
    let Y : Type := C₀(ℝ,ℝ) × C₀(ℝ,ℝ)
    let areaN := (volume : Measure V).toSphere.real univ
    let lam := (n:ℝ)-α
    let q := α/lam
    let Ω := fun (a r s : ℝ) => s ^ (-((n:ℝ)-a)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-a)/2) *
        (ascPochhammer ℝ j).eval (1-a/2)) /
        ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial:ℝ)) * (r/s)^(2*j)
    let lag := fun (a b c z : ℝ) => if z = 0 then 0 else
      exp (-b * max z 0 - c * max (-z) 0) * Ω a (exp (-|z|)) 1
    let K := fun (e : BareExponents n) z => areaN * lag e.α e.b e.a z
    let U := fun (b : ℝ) (w : C₀(ℝ,ℝ)) (y : V) => exp (-(b * log ‖y‖)) * w (log ‖y‖)
    let pair := fun (e : BareExponents n) (x : Y) =>
      let J := ∫ y, U e.a x.1 y ^ (e.P+1)
      (fun y => J ^ (-(1/e.p)) * U e.a x.1 y ^ e.P,
       fun y => J ^ (-(1/e.q)) * U e.b x.2 y ^ e.Q)
    let sv := fun (T : H →L[ℝ] H) (j : ℕ) =>
      ⨅ R : {R : H →L[ℝ] H // R.rank ≤ j}, ‖T - R.val‖₊
    let rows := fun (e : BareExponents n) (x : Y) =>
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, K e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, K e z * x.1 (t+z) ^ e.P)
    let action := fun (e : BareExponents n) (x : Y) (T : H →L[ℝ] H) =>
      ∀ w : H, ∀ᵐ t, Integrable (fun s => x.1 t ^ ((e.P-1)/2) *
        K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s) ∧
        T w t = ∫ s, x.1 t ^ ((e.P-1)/2) * K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s
    let regular := fun (e : BareExponents n) (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      rows e x ∧ 0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧
        action e x T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let finiteData := fun (e : BareExponents n) (L R : V → ℝ)
        (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      (rows e x ∧ IsBareExtremal e (pair e x).1 (pair e x).2 ∧
        SameNormalizedOrbit e (pair e x).1 (pair e x).2 L R) ∧
      0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧ action e x T ∧
      e.P*e.Q*(sv T 1 : ℝ)^2 = 1 ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let src := fun (f : ℝ → ℝ) (x : V) => if ‖x‖ = 0 then 1 else f (log ‖x‖)
    let W := fun (e : BareExponents n) (x : Y) (u : ℝ) =>
      let c := (e.a*(e.Q+1)/areaN) ^ (1 / (e.P*e.Q-1))
      src (fun t => (exp (-e.a*t) * (x.1 (t + log (c / u) / e.a) / c)) ^ e.P)
    let persists := fun (E : ℕ → BareExponents n) (f : ℝ → ℝ) =>
      ∀ y : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), regular (E i) x u T ∧
          dist (W (E i) x u y) (src f y) < ε
    let k := lag α lam 0
    let ρ := fun (f : ℝ → ℝ) t => exp ((n:ℝ)*t) * (areaN * f t)
    let B := fun (f : ℝ → ℝ) (t : ℝ) => ∫ z, k z * ρ f (t+z)
    let μ := fun f => (volume.withDensity (fun t => ENNReal.ofReal (ρ f t))).map Real.exp
    let η := fun f => (volume.withDensity (fun t => ENNReal.ofReal (B f t ^ (q+1)))).map Real.exp
    let Op := fun (f : ℝ → ℝ) => Lp ℝ 2 (η f) →L[ℝ] Lp ℝ 2 (μ f)
    let second := fun f (M : Op f) =>
      ⨅ R : {R : Op f // R.rank ≤ (↑(1:ℕ) : Cardinal)}, ‖M - R.val‖₊
    let A := fun f (r s : ℝ) => (if r < s then Ω α r s else Ω α s r) /
      (exp (-lam * log s) * B f (log s))
    let acts := fun f (M : Op f) =>
      (∀ w, (∫ r, M w r ∂μ f) = 0) ∧
      ∀ w : Lp ℝ 2 (η f), (∃ b C : ℝ, ∀ᵐ y ∂η f, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
        ∃ c : ℝ, M w =ᵐ[μ f] fun r =>
          √((n:ℝ)*(q+1)*q) * (∫ y, A f r y * w y ∂η f) - c
    let stable := fun f =>
      src f 0 = 1 ∧ (∀ y, 0 < src f y) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → src f y ≤ src f x) ∧ Integrable (src f) ∧
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * src f z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (src f x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y) ∧
      ∃ M : Op f, acts f M ∧ ‖M‖ ≤ 1
    let limit := fun f (M : Op f) => stable f ∧ (∫ y, src f y) = 1 ∧ ContDiff ℝ 1 f ∧
      IsProbabilityMeasure (μ f) ∧ acts f M ∧ ‖M‖ = 1 ∧ IsCompactOperator M ∧
      (second f M : ℝ)^2 < 1 ∧
      (∀ t, log (f t) = (n:ℝ)*(q+1) *
        (-(∫ s in Iio t, B f s ^ q) + ∫ z, (k z - (if z < 0 then 1 else 0)) * B f (t-z) ^ q)) ∧
      Continuous (src f)
    let strictLocal := fun f =>
      let R := ρ f
      let V := fun (r : ℝ → ℝ) (t : ℝ) => ∫ z, k z * r (t+z)
      let probe := fun (W : H) (r : ℝ → ℝ) => ∫ t, (√(R t) * W t) * (r t / R t)
      let den := fun (r : ℝ → ℝ) t =>
        r t * log (r t) - R t * log (R t) - (n:ℝ)*t*(r t - R t)
      let pot := fun (r : ℝ → ℝ) t => V r t ^ (q+1) - V R t ^ (q+1)
      let gap := fun (r : ℝ → ℝ) => (∫ t, den r t) - (n:ℝ) * ∫ t, pot r t
      let functional := fun (e : BareExponents n) (r : ℝ → ℝ) =>
        let ε := e.a * (e.Q+1)
        let D := ∫ t, exp (-ε*t) * V r t ^ (e.Q+1)
        let N := ∫ t, r t * (exp (-(n:ℝ)*t) * r t) ^ (e.p-1)
        (n:ℝ) * (log (ε * D) / ε) - log N / (e.p-1)
      let value := (n:ℝ) * (∫ t, V R t ^ (q+1) - (if 0 < t then 1 else 0)) -
        ∫ t, R t * log (exp (-(n:ℝ)*t) * R t)
      ∃ (W : H) (l h δ : ℝ), 0 < l ∧ l < 1 ∧ 1 < h ∧ h ≤ 2 ∧ 0 < δ ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ),
          let m := fun z => probe W (fun t => R (z+t))
          (m (-ε) < probe W R ∧ probe W R < m ε) ∨
          (m ε < probe W R ∧ probe W R < m (-ε))) ∧
        (let tests := fun r : ℝ → ℝ =>
           Measurable r ∧ (∫ t, r t) = 1 ∧ (∀ t, 0 ≤ r t ∧ r t ≤ h * R t) ∧
           (∀ t, l * V R t ≤ V r t) ∧ probe W r = probe W R
         ∀ E : ℕ → BareExponents n, (∀ i, (E i).α = α) →
           (∀ i, IsUnweightedSymmetric (E i)) → Tendsto (fun i => (E i).a) atTop (𝓝 0) →
           ∃ y : ℕ → ℝ → ℝ, (∀ i, tests (y i) ∧
             ∀ r, tests r → functional (E i) r ≤ functional (E i) (y i)) ∧
             Tendsto (fun i => ∫ t, (y i t - R t)^2 / R t) atTop (𝓝 0) ∧
             Tendsto (fun i => ∫ t, ‖y i t - R t‖) atTop (𝓝 0) ∧
             Tendsto (fun i => functional (E i) (y i)) atTop (𝓝 value)) ∧
        ∀ r : ℝ → ℝ, Measurable r → (∫ t, r t) = 1 →
          (∀ t, 0 ≤ r t ∧ r t ≤ h * R t) → (∀ t, l * V R t ≤ V r t) →
          probe W r = probe W R →
          Integrable (den r) ∧ Integrable (pot r) ∧
          Integrable (fun t => (r t - R t)^2 / R t) ∧
          δ * (∫ t, (r t - R t)^2 / R t) ≤ gap r ∧ (gap r ≤ 0 → r =ᵐ[volume] R)
    let conv := fun (X : ℕ → V → ℝ) (g : ℕ → ℝ) (f : ℝ → ℝ) (M : Op f) =>
      TendstoLocallyUniformly X (src f) atTop ∧
      Tendsto (fun j => eLpNorm (X j - src f) 1 volume) atTop (𝓝 0) ∧
      Tendsto g atTop (𝓝 ((second f M : ℝ)^2))
    let result := fun f (M : Op f) (D : ℕ → BareExponents n) (L R : ℕ → V → ℝ) =>
      ∃ (x : ℕ → Y) (u : ℕ → ℝ) (T : ℕ → H →L[ℝ] H),
        (∀ i, finiteData (D i) (L i) (R i) (x i) (u i) (T i)) ∧
        let X := fun i => W (D i) (x i) (u i)
        let g := fun i => (D i).P*(D i).Q*(sv (T i) 2 : ℝ)^2
        conv X g f M ∧ ∀ k, persists D k ↔ k = f
    (∃ b < (1:ℝ), ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      ∀ F G : V → ℝ, IsBareExtremal e F G →
      ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), finiteData e F G x u T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 ≤ b ∧
        ∀ (y : Y) v S, regular e y v S → x = y ∧ u = v ∧ T = S) ∧
    {k | stable k}.Countable ∧
    (∀ k, stable k → strictLocal k) ∧
    (∀ k, stable k → (∃ M : Op k, limit k M) ∧
      ∃ ε > (0:ℝ), ∀ g, stable g → (∀ t, dist (log (g t)) (log (k t)) < ε) → g = k) ∧
    ∃ (f : ℝ → ℝ) (M : Op f), limit f M ∧
    (∀ N : Op f, acts f N → N = M) ∧
    (∀ x y : V, ‖x‖ < ‖y‖ → src f y < src f x) ∧
    (∀ k, stable k → k = f) ∧
    (∀ F : V → ℝ, F 0 = 1 → (∀ x, 0 < F x) →
      (∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) → Integrable F →
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * F z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y) →
      ∀ v : V, ‖v‖ = 1 →
        (let r := fun t : ℝ => F (exp t • v)
         ∃ N : Op r, acts r N ∧ ‖N‖ ≤ 1) → F = src f) ∧
    ∀ (E : ℕ → BareExponents n) (F G : ℕ → V → ℝ),
    (∀ i, IsBareExtremal (E i) (F i) (G i)) → (∀ i, (E i).α = α) →
    (∀ i, IsUnweightedSymmetric (E i)) →
    (Tendsto (fun i => (E i).a - (E i).β) atTop (𝓝 0) → result f M E F G) ∧
    (Tendsto (fun i => (E i).b - (E i).γ) atTop (𝓝 0) →
      result f M (fun i => (E i).swap) G F)

/-! ### Classification, compactness and the Lane–Emden system -/

/-- Reference type for Theorem 3(i) (classification for `P, Q ≥ 1` or `2 ≤ α < n`). -/
abbrev Spec_theorem_3i_classification : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    ((1 ≤ e.P ∧ 1 ≤ e.Q) ∨ 2 ≤ e.α) → Classified e

abbrev Spec_theorem_3ii_strip_and_compactness : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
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
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A))))

abbrev Spec_pure_theorem_3ii_strong_varying_Lp : Prop :=
  ∀ (n : ℕ),
    let energyLimit (a : ℕ → ℝ) (w : ℕ → C₀(ℝ,ℝ)) (b : ℝ) (u : C₀(ℝ,ℝ)) :=
      EnergyLimit a w b u ∧
      Tendsto (fun i => eLpNorm (fun t => w i t ^ (a i+1) / (∫ s, w i s ^ (a i+1)) -
        u t ^ (b+1) / (∫ s, u s ^ (b+1))) 1 volume) atTop (𝓝 0)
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
    ∀ α ∈ StripOrder n, ∀ K : Set (ℝ × ℝ), IsCompact K →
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
          (energyLimit (fun i => (E (φ i)).P) (fun i => (x i).1) e.P z.1 ∧
           energyLimit (fun i => (E (φ i)).Q) (fun i => (x i).2) e.Q z.2) ∧
          (Tendsto (fun i => eLpNorm
              (radial (E (φ i)).a (x i).1 - radial e.a z.1)
              (ENNReal.ofReal ((E (φ i)).P + 1)) volume) atTop (𝓝 0) ∧
           Tendsto (fun i => eLpNorm
              (radial (E (φ i)).b (x i).2 - radial e.b z.2)
              (ENNReal.ofReal ((E (φ i)).Q + 1)) volume) atTop (𝓝 0)) ∧
          IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
          indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
          Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
          Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
            (𝓝 (∫ w, radial e.b z.2 w ^ (e.Q+1))) ∧
          (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
          hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
          Tendsto T atTop (𝓝 A) ∧
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A)))

/-- Reference type for Theorem 3(iii) (distributional fractional Lane–Emden ↔ Riesz system). -/
abbrev Spec_theorem_3iii_lane_emden : Prop :=
  ∀ {n : ℕ} {α P Q : ℝ},
    0 < α → α < n → 0 < P → 0 < Q →
    (P + 1)⁻¹ + (Q + 1)⁻¹ = 1 - α / n →
    ∀ {U V : RF n},
      (∀ᵐ x, 0 ≤ U x) → (∀ᵐ x, 0 ≤ V x) →
      MemLp U (ENNReal.ofReal (P + 1)) volume →
      MemLp V (ENNReal.ofReal (Q + 1)) volume →
      (DistributionalSystem α P Q U V ↔ RieszSystem α P Q U V)

/-! ### Stability, exact constants and duality -/

/-- Reference type for Theorem 4 (global two-slot stability across all orders and scalar classes). -/
abbrev Spec_theorem_4_global_two_slot_all_orders : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let stable (A : Type) (unit : A → A → Prop) (D d L : A → A → ℝ) :=
      ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g, unit f g →
        c * d f g ≤ D f g ∧ D f g ≤ 4 * d f g ∧ c' * L f g ≤ D f g
    stable (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
      (bareLpPowerDist e) ∧
    stable (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
      (bareLpPowerDistReal e) ∧
    stable (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
      (bareLpPowerDistComplex e)

/-- Reference type for Theorem 4 (separate sharpness of `max(2, p)` and `max(2, r)`). -/
abbrev Spec_theorem_4_power_sharpness_all_orders : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let fails (s t : ℝ) := ∀ c > (0 : ℝ), ∃ f g : RF n, UnitNonneg e f g ∧
      bianchiEgnellDeficit e f g < c * barePowerDistAt e s t f g ∧
      bianchiEgnellDeficitReal e f g < c * barePowerDistAtReal e s t f g ∧
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      UnitC e u v ∧ bianchiEgnellDeficitComplex e u v < c * barePowerDistAtComplex e s t u v
    (∀ s, 0 < s → s < max 2 e.p → fails s (max 2 e.q)) ∧
    (∀ t, 0 < t → t < max 2 e.q → fails (max 2 e.p) t)

abbrev Spec_theorem_4_exact_local_constant : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
            (c_locComplex e) (min cR lamI)

open Laplacian in
abbrev Spec_pure_lieb_diagonal_n4_alpha3_funk_hecke : Prop :=
    let e := liebDiagonalExponents 4 (by decide) 3 (by norm_num) (by norm_num)
    let V := WithLp 2 (X 4 × ℝ)
    let D := Metric.sphere (0 : V) 1
    let b := fun x : X 4 => 1 + ‖x‖^2
    let Z := ∫ x, (b x ^ 4)⁻¹
    let m := fun x => Z⁻¹ * (b x ^ 4)⁻¹
    let μ := volume.withDensity fun x => ENNReal.ofReal (m x)
    let F := fun x => Z ^ (-(1/e.p)) * liebBubble 4 3 x
    let S := fun x => (WithLp.toLp 2 ((2 / b x) • x, 1 - 2 / b x) : V)
    let M := ∫ y, b y ^ (-(7/2:ℝ))
    let K := fun x y => (2 * Z / M) * ‖S x - S y‖⁻¹
    let T := fun (f : RF 4) x => ∫ y, K x y * f y ∂μ
    let Eig := fun s : ℝ => ∃ f : RF 4, MemLp f 2 μ ∧ (¬ f =ᵐ[μ] 0) ∧
      ∀ᵐ x ∂μ, T f x = s * f x
    let Q := fun (s x y : ℝ) => 2*(e.p-1)/e.p^2 * x^2 +
      2*(e.q-1)/e.q^2 * y^2 - 4*s/(e.p*e.q)*x*y
    let d := bareMazurDistSq e
    let δ := bianchiEgnellDeficit e
    (e.p = 8/7 ∧ e.q = 8/7 ∧ e.P = 7 ∧ e.Q = 7 ∧ e.lam = 1 ∧ e.P*(1/7) = 1) ∧
    (0 < Z ∧ 0 < M ∧ 2*Z/M = 5/4 ∧ IsProbabilityMeasure μ) ∧
    (IsBareExtremal e F F ∧ ∀ x, F x ^ e.p = m x) ∧
    (∀ x y, ‖S x - S y‖ = 2 * ‖x-y‖ / (√(b x) * √(b y))) ∧
    (∀ (v : X 4) (s : ℝ) (x : X 4),
      HasDerivAt (fun t : ℝ => exp (-s*t) ^ (4/e.p) * F (exp (-s*t) • (x - t • v)))
        (7/2 * F x * ⟪(WithLp.toLp 2 (v,s) : V),S x⟫) 0) ∧
    (∀ x y, swKernel 4 e.α e.β e.γ x y = ‖x-y‖⁻¹) ∧
    (∀ x g, opL e (fun y => F y * g y) x /
      ((sharpSWConstant e).toReal * F x ^ (e.p-1)) = T g x) ∧
    (∀ g : RF 4, MemLp g 2 μ → ∀ᵐ x ∂μ, Integrable (fun y => K x y * g y) μ) ∧
    (∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator A ∧ A† = A ∧
      ∀ f : Lp ℝ 2 μ, (A f : RF 4) =ᵐ[μ] T f) ∧
    (∃ st : X 4 → D, Measurable st ∧ (∀ x, (st x : V) = S x) ∧
      let σ := μ.map st
      let isMode := fun (h : V → ℝ) (s : ℝ) =>
        MemLp (fun z : D => h z) 2 σ ∧ (¬ (fun z : D => h z) =ᵐ[σ] 0) ∧
        MemLp (fun x => h (S x)) 2 μ ∧ (¬ (fun x => h (S x)) =ᵐ[μ] 0) ∧
        (∀ z : D, (2*Z/M) * (∫ w : D, ‖(z:V) - w‖⁻¹ * h w ∂σ) = s * h z) ∧
        (∀ x, T (fun y => h (S y)) x = s * h (S x))
      IsProbabilityMeasure σ ∧
      (∀ (O : V ≃ₗᵢ[ℝ] V) (g : V → ℝ), Measurable g →
        (∫ z : D, g z ∂σ) = ∫ z : D, g (O z) ∂σ) ∧
      (∀ z : D, Integrable (fun w : D => ‖(z:V) - w‖⁻¹) σ) ∧
      isMode (fun _ => 1) 1 ∧
      ∀ v : V, ‖v‖ = 1 →
        (Δ (fun z : V => ⟪v,z⟫) = 0 ∧
         Δ ((fun z : V => ⟪v,z⟫^2 - ‖v‖^2/5 * ‖z‖^2) : V → ℝ) = 0) ∧
        isMode (fun z => ⟪v,z⟫) (1/7) ∧
        isMode (fun z => ⟪v,z⟫^2 - ‖v‖^2/5) (1/21)) ∧
    (∀ s, s ≠ 0 → Eig s → ∃ l : ℕ,
      s = (ascPochhammer ℝ l).eval (1/2) / (ascPochhammer ℝ l).eval (7/2)) ∧
    IsGreatest {s | 0 < s ∧ s < 1/7 ∧ Eig s} (1/21) ∧
    (∀ s, 0 < s → s < 1/7 → Eig s → ∀ x y, x^2+y^2 = 1 → 7/48 ≤ Q s x y) ∧
    (∃ x y, x^2+y^2 = 1 ∧ Q (1/21) x y = 7/48) ∧
    (min 1 (e.p-1)/e.p = 1/8 ∧ 2*(e.p-1)/e.p^2 - 2*(1/21)/e.p^2 = 7/48) ∧
    c_loc e = ((1/8 : ℝ) : EReal) ∧ (1/8 : ℝ) < 7/48 ∧
    ∃ z : ℕ → RF 4 × RF 4,
      (∀ j, UnitNonneg e (z j).1 (z j).2 ∧
        (∃ f g, IsBareExtremal e f g ∧ ((z j).1 = f ∨ (z j).2 = g)) ∧
        0 < d (z j).1 (z j).2) ∧
      Tendsto (fun j => d (z j).1 (z j).2) atTop (𝓝 0) ∧
      Tendsto (fun j => δ (z j).1 (z j).2 / d (z j).1 (z j).2) atTop (𝓝 (1/8))

abbrev Spec_theorem_4_mazur_exponent_two : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let optimal (A : Type) (unit : A → A → Prop) (D δ : A → A → ℝ) :=
      ∃ z : ℕ → A × A,
        (∀ j, unit (z j).1 (z j).2 ∧ 0 < δ (z j).1 (z j).2) ∧
        Tendsto (fun j => δ (z j).1 (z j).2) atTop (𝓝 0) ∧
        let ratio (s : ℝ) (j : ℕ) := D (z j).1 (z j).2 / δ (z j).1 (z j).2 ^ (s/2)
        (∀ s < 2, Tendsto (ratio s) atTop (𝓝 0)) ∧
        (∀ s > 2, Tendsto (ratio s) atTop atTop)
    optimal (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) ∧
    optimal (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e) ∧
    optimal (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)

abbrev Spec_theorem_4_dual_unit_mazur : Prop :=
  ∀ {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {q : ℝ} (_ : 1 < q) (f : X n → E) (_ : AEMeasurable f volume)
    (_ : eLpNorm f (ENNReal.ofReal q) volume = 1),
    let q' := q / (q - 1)
    let J := fun x => ‖f x‖ ^ (q - 2) • f x
    eLpNorm J (ENNReal.ofReal q') volume = 1 ∧
      ∀ x, ‖J x‖ ^ (q'/2 - 1) • J x = ‖f x‖ ^ (q/2 - 1) • f x

abbrev Spec_theorem_4_mixed_quadratic : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
    mixed ℂ (UnitC e) (IsBareExtremalComplex e) (bianchiEgnellDeficitComplex e)

abbrev Spec_theorem_4_dual_map : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
      bianchiEgnellDeficitComplex e u v < c * JC u v

private abbrev dualMixedBound {n : ℕ} (e : BareExponents n) : Prop :=
    let t (p : ℝ) := if p ≤ 2 then p else p/(p-1)
    let N (p : ℝ) (f : RF n) := if p ≤ 2 then f else fun x => ‖f x‖^(p-2) • f x
    let NC (p : ℝ) (f : CF n) := if p ≤ 2 then f else fun x => ‖f x‖^(p-2) • f x
    let L (p : ℝ) (f F : RF n) := (eLpNorm (N p f - N p F) (ENNReal.ofReal (t p)) volume).toReal ^ 2
    let LC (p : ℝ) (f F : CF n) := (eLpNorm (NC p f - NC p F) (ENNReal.ofReal (t p)) volume).toReal ^ 2
    (∀ p : ℝ, 1 < p → t p = min p (p/(p-1)) ∧ t p ≤ 2) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E],
      ∀ p : ℝ, 1 < p → ∀ f : X n → E, AEMeasurable f volume →
      eLpNorm f (ENNReal.ofReal p) volume = 1 →
      let J := fun x => ‖f x‖^(p-2) • f x
      eLpNorm J (ENNReal.ofReal (p/(p-1))) volume = 1 ∧
      ∀ x, ‖J x‖^(p/(p-1)/2-1) • J x = ‖f x‖^(p/2-1) • f x) ∧
    (∃ c > (0:ℝ), ∀ f g, UnitNonneg e f g →
      c * sInf {a | ∃ F G, IsBareExtremal e F G ∧ a = L e.p f F + L e.q g G} ≤
        bianchiEgnellDeficit e f g) ∧
    (∃ c > (0:ℝ), ∀ f g, UnitR e f g →
      c * sInf {a | ∃ F G, IsBareExtremalReal e F G ∧ a = L e.p f F + L e.q g G} ≤
        bianchiEgnellDeficitReal e f g) ∧
    (∃ c > (0:ℝ), ∀ f g, UnitC e f g →
      c * sInf {a | ∃ F G, IsBareExtremalComplex e F G ∧ a = LC e.p f F + LC e.q g G} ≤
        bianchiEgnellDeficitComplex e f g)

abbrev Spec_pure_rem_2_dual_mixed_bound : Prop :=
  ∀ {n : ℕ} (e : BareExponents n), dualMixedBound e

private abbrev fixedPhaseProduct {n : ℕ} (e : BareExponents n) : Prop :=
    let D := bianchiEgnellDeficitComplex e
    let fixed (ζ : ℂ) (f g : CF n) :=
      ∃ (F G : RF n) (u v : ℂ), IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        u*v = ζ ∧ f = (fun x => u * F x) ∧ g = (fun x => v * G x)
    let d (ζ : ℂ) (f g : CF n) := sInf {r : ℝ | ∃ F G, fixed ζ F G ∧
      r = (∫ x, ‖bareMazurMapComplex e.p (f x) - bareMazurMapComplex e.p (F x)‖^2) +
          (∫ y, ‖bareMazurMapComplex e.q (g y) - bareMazurMapComplex e.q (G y)‖^2)}
    let L (ζ : ℂ) := powerDistAt e (fixed ζ) (max 2 e.p) (max 2 e.q)
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g, UnitC e f g → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ζ * (‖swFunctionalComplex e f g‖ : ℂ) = swFunctionalComplex e f g →
      bareMazurDistSqComplex e f g ≤ d ζ f g ∧ d ζ f g ≤ 34 * bareMazurDistSqComplex e f g ∧
      c * d ζ f g ≤ D f g ∧ D f g ≤ 4 * d ζ f g ∧ c' * L ζ f g ≤ D f g

abbrev Spec_pure_section6_fixed_phase_product : Prop :=
  ∀ {n : ℕ} (e : BareExponents n), fixedPhaseProduct e

abbrev Spec_pure_section6_fixed_sign_product : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let D := bianchiEgnellDeficitReal e
    let J := swFunctional n e.α e.β e.γ
    let signs := ({-1,1} : Set ℝ)
    let fixed (σ : ℝ) (f g : RF n) :=
      ∃ (F G : RF n) (u v : ℝ), IsBareExtremal e F G ∧ u ∈ signs ∧ v ∈ signs ∧
        u*v = σ ∧ f = (fun x => u * F x) ∧ g = (fun y => v * G y)
    let d (σ : ℝ) (f g : RF n) := sInf {r : ℝ | ∃ F G, fixed σ F G ∧
      r = (∫ x, ‖bareMazurMap e.p (f x) - bareMazurMap e.p (F x)‖^2) +
          (∫ y, ‖bareMazurMap e.q (g y) - bareMazurMap e.q (G y)‖^2)}
    let L (σ : ℝ) := powerDistAt e (fixed σ) (max 2 e.p) (max 2 e.q)
    let δ := bareMazurDistSqReal e
    ∃ c c' K : ℝ, 0 < c ∧ 0 < c' ∧ 0 < K ∧ K = 132 ∧
      (∀ f g, UnitR e f g → ∀ σ ∈ signs, σ * |J f g| = J f g →
        δ f g ≤ d σ f g ∧ d σ f g ≤ 34 * δ f g ∧
        d σ f g ≤ δ f g + K * (δ f g)^2 ∧
        c * d σ f g ≤ D f g ∧ D f g ≤ 4 * d σ f g ∧ c' * L σ f g ≤ D f g) ∧
      ∀ σ : RF n → RF n → ℝ,
        (∀ f g, UnitR e f g → σ f g ∈ signs ∧ σ f g * |J f g| = J f g) →
        localCoefficient (UnitR e) D (fun f g => d (σ f g) f g) = c_locReal e

abbrev Spec_pure_section6_dual_mixed_and_fixed_phase : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    dualMixedBound e ∧
    fixedPhaseProduct e ∧
    let fixed (ζ : ℂ) (f g : CF n) :=
      ∃ (F G : RF n) (u v : ℂ), IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        u*v = ζ ∧ f = (fun x => u * F x) ∧ g = (fun x => v * G x)
    let d (ζ : ℂ) (f g : CF n) := sInf {r : ℝ | ∃ F G, fixed ζ F G ∧
      r = (∫ x, ‖bareMazurMapComplex e.p (f x) - bareMazurMapComplex e.p (F x)‖^2) +
          (∫ y, ‖bareMazurMapComplex e.q (g y) - bareMazurMapComplex e.q (G y)‖^2)}
    ∃ K > (0:ℝ), ∀ ζ : CF n → CF n → ℂ,
      (∀ f g, UnitC e f g → ‖ζ f g‖ = 1 ∧
        ζ f g * (‖swFunctionalComplex e f g‖ : ℂ) = swFunctionalComplex e f g) →
      (∀ f g, UnitC e f g → d (ζ f g) f g ≤
        bareMazurDistSqComplex e f g + K * (bareMazurDistSqComplex e f g)^2) ∧
      localCoefficient (UnitC e) (bianchiEgnellDeficitComplex e)
        (fun f g => d (ζ f g) f g) = c_locComplex e

/-! ### Small-weight limits -/

abbrev Spec_theorem_5_global_slope : Prop :=
  ∀ {n : ℕ} (e : BareExponents n)
    (_ : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (_ : ∀ i, based e (E i))
    (_ : ∀ i, IsWeighted (E i)) (b : ℝ)
    (_ : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (_ : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)),
    ∃ m w : RF n,
      (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => w x ^ (1 / e.q)) ∧
       IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
       Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
       (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
       (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
       (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
       (∀ x, (w x ^ (1 / e.q)) ^ e.q = w x) ∧
       (∀ (v : X n) (h : ℝ),
         let D := fun (f : RF n) (a : ℝ) =>
           ∫ x, (√(f (x + h • v)) - √(dilation f a x)) ^ 2
         D_sq m w v h = sInf ((fun a => D m a + D w a) '' Ioi 0))) ∧
      ∀ v : X n, ‖v‖ = 1 →
        let G := g_thm5 m w v b
        0 < G ∧ (∀ h > 0, 0 < D_sq m w v h) ∧
        ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
          Tendsto (fun i => sInf (R i univ) / totalWeight (E i)) atTop (𝓝 G)

abbrev Spec_theorem_5_local_slope : Prop :=
  ∀ {n : ℕ} (e : BareExponents n)
    (_ : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (_ : ∀ i, based e (E i))
    (_ : ∀ i, IsWeighted (E i)) (b : ℝ)
    (_ : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (_ : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)),
    ∃ m w : RF n,
      (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => w x ^ (1 / e.q)) ∧
       IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
       Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
       (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
       (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
       (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
       (∀ x, (w x ^ (1 / e.q)) ^ e.q = w x) ∧
       (∀ (v : X n) (h : ℝ),
         let D := fun (f : RF n) (a : ℝ) =>
           ∫ x, (√(f (x + h • v)) - √(dilation f a x)) ^ 2
         D_sq m w v h = sInf ((fun a => D m a + D w a) '' Ioi 0))) ∧
      ∀ v : X n, ‖v‖ = 1 →
        0 < N m w v ∧ 0 < ℓ_thm5 m w v b ∧
        Tendsto (q_w m w v b) (𝓝[>] 0) (𝓝 (ℓ_thm5 m w v b)) ∧
        ∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
          Tendsto (fun i => localRatio (R i) / totalWeight (E i)) atTop
            (𝓝 (ℓ_thm5 m w v b))

abbrev Spec_theorem_5_angular_rate : Prop :=
  ∀ {n : ℕ} (e : BareExponents n)
    (_ : IsUnweightedSymmetric e) (E : ℕ → BareExponents n) (_ : ∀ i, based e (E i))
    (_ : ∀ i, IsWeighted (E i)) (b : ℝ)
    (_ : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (_ : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)),
    ∃ (m w : RF n) (s z : ℕ → ℝ),
      (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => w x ^ (1 / e.q)) ∧
        IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
        Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
        (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
        (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
        (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
        (∀ x, (w x ^ (1 / e.q)) ^ e.q = w x) ∧
        (∀ (v : X n) (h : ℝ),
          let D := fun (f : RF n) (a : ℝ) =>
            ∫ x, (√(f (x + h • v)) - √(dilation f a x)) ^ 2
          D_sq m w v h = sInf ((fun a => D m a + D w a) '' Ioi 0))) ∧
      (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
        (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧
      ∀ v : X n, ‖v‖ = 1 →
        let L := ℓ_thm5 m w v b
        let A := angularSlope e L
        let T := fun i => totalWeight (E i)
        let rate := fun (u : ℕ → ℝ) =>
          let D := fun i => angularGap (E i) (u i)
          Tendsto (fun i => D i / T i) atTop (𝓝 A) ∧
          Asymptotics.IsLittleO atTop (fun i => D i - T i * A) T
        0 < L ∧ 0 < A ∧ rate z ∧ rate s

abbrev Spec_theorem_5_conformal_dichotomy_physical : Prop :=
  ∀ {n : ℕ} (e : BareExponents n)
    (_ : IsDiagonalLieb e) (v : X n) (_ : ‖v‖ = 1)
    (E : ℕ → BareExponents n) (_ : ∀ i, based e (E i)) (_ : ∀ i, IsWeighted (E i)) (b : ℝ)
    (_ : Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0))
    (_ : Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b)),
    let m : RF n := conformal
    let Q := q_w m m v b
    let G := sInf (Q '' Ioi 0)
    let L := conformalSlope n
    let T := fun i => totalWeight (E i)
    let A := angularSlope e L
    let gap := fun z : ℕ → ℝ =>
      Tendsto (fun i => angularGap (E i) (z i) / T i) atTop (𝓝 A) ∧
      Asymptotics.IsLittleO atTop (fun i => angularGap (E i) (z i) - T i * A) T
    (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => m x ^ (1 / e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing m ∧
      Continuous m ∧ Continuous m ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < m x) ∧
      (∫ x, m x) = 1 ∧ (∫ x, m x) = 1 ∧ (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
      (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
      (∀ x, (m x ^ (1 / e.q)) ^ e.q = m x) ∧
      (∀ (w : X n) (r : ℝ),
        let D := fun a : ℝ => ∫ x, (√(m (x + r • w)) - √(dilation m a x)) ^ 2
        D_sq m m w r = sInf ((fun a => D a + D a) '' Ioi 0))) ∧
    0 < G ∧ 0 < L ∧ Tendsto Q (𝓝[>] 0) (𝓝 L) ∧ L = ℓ_thm5 m m v b ∧
    (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
      Tendsto (fun i => sInf (R i univ) / T i) atTop (𝓝 G) ∧
      Tendsto (fun i => localRatio (R i) / T i) atTop (𝓝 L)) ∧
    (∃ s z : ℕ → ℝ, (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧ gap z ∧ gap s) ∧
    ((3 ≤ n ∧ G = L ∧ ∀ r > 0, L < Q r) ∨
      ((n = 1 ∨ n = 2) ∧ G < L ∧ (∃! r : ℝ, 0 < r ∧ Q r = G) ∧
        ∀ᶠ i in atTop, ∀ R ∈ ratioFamilies (E i), sInf (R univ) < localRatio R))

/-- Reference type for Theorem 5 & Proposition 7.1 (exact small-weight limits and angular rate). -/
abbrev Spec_theorem_5_physical_limits : Prop :=
  ∀ {n : ℕ} (e : BareExponents n), IsUnweightedSymmetric e →
    ∃ m w : RF n,
    (IsBareExtremal e (fun x => m x ^ (1 / e.p)) (fun x => w x ^ (1 / e.q)) ∧
      IsStrictlyRadialDecreasing m ∧ IsStrictlyRadialDecreasing w ∧
      Continuous m ∧ Continuous w ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < w x) ∧
      (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      (∫ x in Metric.closedBall 0 1, m x) = 1 / 2 ∧
      (∀ x, (m x ^ (1 / e.p)) ^ e.p = m x) ∧
      (∀ x, (w x ^ (1 / e.q)) ^ e.q = w x) ∧
      (∀ (v : X n) (h : ℝ),
        let D := fun (f : RF n) (a : ℝ) =>
          ∫ x, (√(f (x + h • v)) - √(dilation f a x)) ^ 2
        D_sq m w v h = sInf ((fun a => D m a + D w a) '' Ioi 0))) ∧
    ∀ E : ℕ → BareExponents n, (∀ i, based e (E i)) → (∀ i, IsWeighted (E i)) →
    ∀ b : ℝ, Tendsto (fun i => totalWeight (E i)) atTop (𝓝 0) →
    Tendsto (fun i => (E i).β / totalWeight (E i)) atTop (𝓝 b) →
    ∃ s z : ℕ → ℝ,
    (∀ i, AngularData (E i) (s i) (z i) ∧ 0 ≤ z i ∧ z i ≤ s i ∧
      (s i) ^ 2 < ((E i).p - 1) * ((E i).q - 1)) ∧
    ∀ v : X n, ‖v‖ = 1 →
      let T := fun i => totalWeight (E i)
      let G := g_thm5 m w v b
      let Λ := ℓ_thm5 m w v b
      let A := angularSlope e Λ
      let gap := fun r : ℕ → ℝ =>
        let D := fun i => angularGap (E i) (r i)
        Tendsto (fun i => D i / T i) atTop (𝓝 A) ∧
        Asymptotics.IsLittleO atTop (fun i => D i - T i * A) T
      0 < N m w v ∧ 0 < I_m m v ∧ 0 < I_w w v ∧ 0 < G ∧ G ≤ Λ ∧ 0 < Λ ∧
      (∀ h > 0, 0 < D_sq m w v h) ∧
      Tendsto (fun h => D_sq m w v h / h ^ 2) (𝓝[>] 0) (𝓝 (N m w v)) ∧
      Tendsto (fun h => L_m m v h / h ^ 2) (𝓝[>] 0) (𝓝 (I_m m v / 2)) ∧
      Tendsto (fun h => L_w w v h / h ^ 2) (𝓝[>] 0) (𝓝 (I_w w v / 2)) ∧
      Tendsto (q_w m w v b) (𝓝[>] 0) (𝓝 Λ) ∧
      (∀ R : ℕ → Set ℝ → Set ℝ, (∀ i, R i ∈ ratioFamilies (E i)) →
        Tendsto (fun i => sInf (R i univ) / T i) atTop (𝓝 G) ∧
        Tendsto (fun i => localRatio (R i) / T i) atTop (𝓝 Λ)) ∧
      gap s ∧ gap z

abbrev Spec_pure_conformal_reduction_exact : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1),
    let b := fun x : EuclideanSpace ℝ (Fin n) => ((1+‖x‖^2)^n)⁻¹
    let Z := ∫ x, b x
    let m := fun x => Z⁻¹ * b x
    let L := fun h : ℝ => ∫ x, m x * log (‖x + h • v‖ / ‖x‖)
    let I := fun h r : ℝ => ∫ x, (√(m (x + h • v)) -
      r ^ ((n:ℝ)/2) * √(m (r • x))) ^ 2
    let D₂ := fun h => 2 * sInf (I h '' Ioi 0)
    let Q := fun h => L h / D₂ h
    let H := fun u => (∫ t in (0:ℝ)..π, sin t ^ (n-1))⁻¹ *
      ∫ t in (0:ℝ)..π, sin t ^ (n-1) * (cosh u + sinh u * cos t) ^ (-(n:ℝ)/2)
    let a := ((n:ℝ)+1)/(n:ℝ)^2
    0 < Z ∧ Integrable m ∧ (∫ x, m x) = 1 ∧ (∀ x, 0 < m x) ∧
    (∀ h > 0, L h = log (1+h^2)/2 ∧
      let R := √(1+h^2)
      (∀ r > 0, r ≠ R⁻¹ → I h R⁻¹ < I h r) ∧
      (∀ ρ > 0, ρ ≠ R → I h R⁻¹ < I h ρ⁻¹) ∧
      D₂ h = 2 * I h R⁻¹) ∧
    (∀ u > 0, L (sinh u) = log (cosh u) ∧ D₂ (sinh u) = 4*(1-H u) ∧
      Q (sinh u) = log (cosh u) / (4*(1-H u))) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 a) ∧ 0 < sInf (Q '' Ioi 0) ∧
      ((3 ≤ n ∧ sInf (Q '' Ioi 0) = a ∧ ∀ h > 0, a < Q h) ∨
       ((n = 1 ∨ n = 2) ∧ sInf (Q '' Ioi 0) < a ∧
         ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t))

abbrev Spec_pure_conformal_optimizer : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (_ : IsDiagonalLieb e),
    let Z := ∫ x : EuclideanSpace ℝ (Fin n), ((1+‖x‖^2)^n)⁻¹
    let m := fun x : EuclideanSpace ℝ (Fin n) => Z⁻¹ * ((1+‖x‖^2)^n)⁻¹
    let f := fun x => Z ^ (-(1/e.p)) * liebBubble n e.α x
    e.a - e.β = e.lam/2 ∧ e.b - e.γ = e.lam/2 ∧
    e.p = 2*n/((n:ℝ)+e.α) ∧ e.q = e.p ∧
    Z = π ^ ((n:ℝ)/2) * Gamma ((n:ℝ)/2) / Gamma n ∧
    IsBareExtremal e f f ∧ (∀ x, f x ^ e.p = m x ∧ f x ^ e.q = m x) ∧
    (sharpSWConstant e).toReal =
      π ^ (((n:ℝ)-e.α)/2) * Gamma (e.α/2) / Gamma (((n:ℝ)+e.α)/2) *
        (Gamma n / Gamma ((n:ℝ)/2)) ^ (e.α/n)

abbrev Spec_theorem_5_small_weight_bounds : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n),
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
        (0 < c_bestComplex d ∧ c_bestComplex d ≤ B)))

/-! ### Theorem 5 comparisons and conformal formulas -/

abbrev Spec_I_m_eq : Prop :=
  ∀ {n : ℕ} (m : RF n) (v : X n),
    I_m m v = ∫ x, -deriv (fun t : ℝ => m (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2)

abbrev Spec_I_w_eq : Prop :=
  ∀ {n : ℕ} (w : RF n) (v : X n),
    I_w w v = ∫ x, -deriv (fun t : ℝ => w (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2)

abbrev Spec_N_slot_eq : Prop :=
  ∀ {n : ℕ} (m : RF n) (v : X n),
    N_slot m v = ∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2

abbrev Spec_N_eq : Prop :=
  ∀ {n : ℕ} (m w : RF n) (v : X n),
    N m w v = (∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2) +
      (∫ x, deriv (fun t : ℝ => √(w (x + t • v))) 0 ^ 2)

abbrev Spec_ℓ_thm5_eq : Prop :=
  ∀ {n : ℕ} (m w : RF n) (v : X n) (b : ℝ),
    ℓ_thm5 m w v b =
      (b * (∫ x, -deriv (fun t : ℝ => m (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2)) +
       (1 - b) * (∫ x, -deriv (fun t : ℝ => w (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2))) /
      (2 * ((∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2) +
        (∫ x, deriv (fun t : ℝ => √(w (x + t • v))) 0 ^ 2)))

abbrev Spec_centered_mass : Prop :=
  ∀ {n : ℕ} {e : BareExponents n} {F G : RF n} (_ : CenteredPair e F G),
    (∫ x, m_thm5 e F x) = 1 ∧ (∫ x, w_thm5 e G x) = 1 ∧
    (∫ x in Metric.closedBall 0 1, m_thm5 e F x) = 1 / 2

abbrev Spec_D_sq_mazur : Prop :=
  ∀ {n : ℕ} {e : BareExponents n} {F G : RF n} (_ : CenteredPair e F G)
    (v : X n) (h : ℝ),
    D_sq (m_thm5 e F) (w_thm5 e G) v h = sInf ((fun r : ℝ =>
      (∫ x, (bareMazurMap e.p (F (x + h • v)) -
        bareMazurMap e.p (r ^ (-(n : ℝ) / e.p) * F (r⁻¹ • x))) ^ 2) +
      (∫ x, (bareMazurMap e.q (G (x + h • v)) -
        bareMazurMap e.q (r ^ (-(n : ℝ) / e.q) * G (r⁻¹ • x))) ^ 2)) '' Ioi 0)

abbrev Spec_firstSpace_eq : Prop :=
  ∀ {n : ℕ} (μ : Measure (X n)),
    firstSpace μ = Submodule.span ℝ {h : Lp ℝ 2 μ |
      if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
      else ∃ l : X n, l ≠ 0 ∧ ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l, x⟫_ℝ}

abbrev Spec_firstSpace_one : Prop :=
  ∀ (μ : Measure (X 1)),
    firstSpace μ = Submodule.span ℝ {h : Lp ℝ 2 μ | ∀ᵐ x ∂volume, h (-x) = -h x}

abbrev Spec_C₁Norm_eq : Prop :=
  ∀ {n : ℕ} {μ ν : Measure (X n)} (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ),
    C₁Norm C = ‖(C†).comp (firstSpace μ).subtypeL‖

abbrev Spec_angular_norm_bounds : Prop :=
  ∀ {n : ℕ} {e : BareExponents n} {r z : ℝ} (_ : AngularData e r z),
    0 ≤ z ∧ z ≤ r ∧ 0 < angularGap e r ∧ angularGap e r ≤ angularGap e z

abbrev Spec_ratioSet_eq : Prop :=
  ∀ {A : Type} (u : A → A → Prop) (δ D : A → A → ℝ) (S : Set ℝ),
    ratioSet u δ D S = {a | ∃ f g, u f g ∧ 0 < D f g ∧ D f g ∈ S ∧ a = δ f g / D f g}

abbrev Spec_localRatio_eq : Prop :=
  ∀ (R : Set ℝ → Set ℝ),
    localRatio R = liminf (fun r : ℝ => sInf (R (Iic (r^2)))) (𝓝[>] 0)

abbrev Spec_nonnegative_distances : Prop :=
  ∀ {n : ℕ} {e : BareExponents n} {f g : RF n} (_ : UnitNonneg e f g),
    bareMazurDistSqReal e f g = bareMazurDistSq e f g ∧
    bareMazurDistSqComplex e (fun x => f x) (fun y => g y) = bareMazurDistSq e f g

abbrev Spec_ratios_subset : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (S : Set ℝ),
    ratios e S ⊆ ratiosReal e S ∧ ratios e S ⊆ ratiosComplex e S

abbrev Spec_c_bestReal_eq : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    c_bestReal e = ((sInf (ratiosReal e univ) : ℝ) : EReal)

abbrev Spec_c_locReal_eq : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    c_locReal e = (localRatio (ratiosReal e) : EReal)

abbrev Spec_c_bestComplex_eq : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    c_bestComplex e = ((sInf (ratiosComplex e univ) : ℝ) : EReal)

abbrev Spec_c_locComplex_eq : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    c_locComplex e = (localRatio (ratiosComplex e) : EReal)

abbrev Spec_ratioFamilies_forall : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (P : ℝ → ℝ → Prop),
    (∀ R ∈ ratioFamilies e, P (sInf (R univ)) (localRatio R)) ↔
      P (c_best e).toReal (c_loc e).toReal ∧
      P (c_bestReal e).toReal (c_locReal e).toReal ∧
      P (c_bestComplex e).toReal (c_locComplex e).toReal

abbrev Spec_coefficient_limits_iff : Prop :=
  ∀ {n : ℕ} (E : ℕ → BareExponents n) (φ : ℝ → ℝ → ℝ) (a : ℝ),
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ R ∈ ratioFamilies (E k),
      |φ (sInf (R univ)) (localRatio R) / totalWeight (E k) - a| < ε) ↔
    Tendsto (fun k => φ (c_best (E k)).toReal (c_loc (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a) ∧
    Tendsto (fun k => φ (c_bestReal (E k)).toReal (c_locReal (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a) ∧
    Tendsto (fun k => φ (c_bestComplex (E k)).toReal (c_locComplex (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a)

abbrev Spec_small_weight_best_upper : Prop :=
  ∀ {n : ℕ} {e₀ : BareExponents n} (_ : IsUnweightedSymmetric e₀),
    ∃ C > 0, ∀ e : BareExponents n, based e₀ e → IsWeighted e → totalWeight e ≤ e₀.α / 2 →
      let B : EReal := ((C * totalWeight e : ℝ) : EReal)
      (0 ≤ c_best e ∧ c_best e ≤ B) ∧
      (0 ≤ c_bestReal e ∧ c_bestReal e ≤ B) ∧
      (0 ≤ c_bestComplex e ∧ c_bestComplex e ≤ B)

abbrev Spec_small_weight_best_isBigO : Prop :=
  ∀ {n : ℕ} {e₀ : BareExponents n} {E : ℕ → BareExponents n}
    {b : ℝ} (_ : SmallWeightSeq e₀ E b),
    Asymptotics.IsBigO atTop (fun k => (c_best (E k)).toReal) (fun k => totalWeight (E k)) ∧
    Asymptotics.IsBigO atTop (fun k => (c_bestReal (E k)).toReal) (fun k => totalWeight (E k)) ∧
    Asymptotics.IsBigO atTop (fun k => (c_bestComplex (E k)).toReal) (fun k => totalWeight (E k))

abbrev Spec_translation_quotient_limit : Prop :=
  ∀ {n : ℕ} {e₀ : BareExponents n} (_ : IsUnweightedSymmetric e₀),
    ∃ m w : RF n, IsBareExtremal e₀ (fun x => m x ^ (1/e₀.p)) (fun x => w x ^ (1/e₀.q)) ∧
      IsRadialDecreasing m ∧ IsRadialDecreasing w ∧ (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (E : ℕ → BareExponents n) (b : ℝ), SmallWeightSeq e₀ E b →
      ∀ v : X n, ‖v‖ = 1 → ∀ h > 0, D_sq m w v h ∈ Ioc (0 : ℝ) 4 ∧
      let loss := fun (k : ℕ) (z : X n) => bianchiEgnellDeficit (E k)
        (fun x => m (x - z) ^ (1 / (E k).p)) (fun x => w (x - z) ^ (1 / (E k).q))
      Tendsto (fun k => (loss k (h • v) - loss k 0) / totalWeight (E k) / D_sq m w v h)
        atTop (𝓝 (q_w m w v b h))

abbrev Spec_small_weight_dichotomy : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n),
    (∀ u > 0, H_n n u < 1) ∧
    Tendsto (Q_n n) (𝓝[>] 0) (𝓝 (conformalSlope n)) ∧
    ((3 ≤ n ∧ IsGLB (Q_n n '' Ioi 0) (conformalSlope n) ∧
        ∀ u > 0, conformalSlope n < Q_n n u) ∨
     (n ≤ 2 ∧ sInf (Q_n n '' Ioi 0) < conformalSlope n ∧
        ∃! r : ℝ, 0 < r ∧ ∀ u > 0, u ≠ r → Q_n n r < Q_n n u))

abbrev Spec_conformal_quotient : Prop :=
  ∀ {n : ℕ} (_ : 1 ≤ n) {v : X n} (_ : ‖v‖ = 1)
    (b : ℝ) {h : ℝ} (_ : 0 < h),
    q_w conformal conformal v b h = Q_n n (Real.arsinh h)

abbrev Spec_conformal_dichotomy : Prop :=
  ∀ {n : ℕ} (_ : 1 ≤ n) {v : X n} (_ : ‖v‖ = 1) (b : ℝ),
    let Q := q_w conformal conformal v b
    let G := g_thm5 conformal conformal v b
    let Λ := conformalSlope n
    Tendsto Q (𝓝[>] 0) (𝓝 Λ) ∧ 0 < G ∧
      ((3 ≤ n ∧ G = Λ ∧ ∀ h > 0, Λ < Q h) ∨
       (n ≤ 2 ∧ G < Λ ∧ ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t))

/-- Reference type for Proposition 7.2 (conformal dimensional dichotomy `n ≥ 3` vs `n ∈ {1, 2}`). -/
abbrev Spec_pure_prop_15_conformal_dichotomy : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {v : X n}, ‖v‖ = 1 → ∀ (b : ℝ),
    let Q := q_w conformal conformal v b
    let G := g_thm5 conformal conformal v b
    let Λ := conformalSlope n
    Tendsto Q (𝓝[>] 0) (𝓝 Λ) ∧ 0 < G ∧
      ((3 ≤ n ∧ G = Λ ∧ StrictMonoOn Q (Ioi 0) ∧ ∀ h > 0, Λ < Q h) ∨
       (n ≤ 2 ∧ G < Λ ∧ ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t))

/-! ### Smoothness, analyticity and Hessian formulas -/

/-- Reference type for Theorem 6 (smoothness, off-resonance analyticity, 4D positive Hessian). -/
abbrev Spec_theorem_6_smooth_analytic_hessian : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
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
          (G₀ y : RF n) =ᵐ[volume] G y)

abbrev Spec_pure_theorem_6_contDiffOn_open : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    ∃ (s : Set Coordinates), IsOpen s ∧ coordinates e ∈ s ∧
    (∃ r > 0, s = Metric.ball (coordinates e) r) ∧
    (∃ ε > 0, ∃ (C L : Coordinates → ℝ)
        (H : Coordinates → C₀(ℝ,ℝ) × C₀(ℝ,ℝ)),
      ContDiffOn ℝ ∞ C s ∧
      ContDiffOn ℝ ∞ L s ∧
      ContDiffOn ℝ ∞ H s ∧ L = Real.log ∘ C ∧
      ∀ y ∈ s, ∀ d : BareExponents n, coordinates d = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ,ℝ)) (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧
          (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F x| ^ d.p) = 1/2 ∧
          (∫ t in Iio (0:ℝ), u t ^ (d.P+1)) = (∫ t in Ioi (0:ℝ), u t ^ (d.P+1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε*|t|) * u t ∧
            (H y).2 t = Real.exp (ε*|t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a*t) * U x ∧ v t = Real.exp (d.b*t) * V x) ∧
    (e.β = 0 → e.γ = 0 →
    letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
    ∃ (U V F G : Coordinates → C₀(EuclideanSpace ℝ (Fin n),ℝ))
      (U₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.P+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (V₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.Q+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (F₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.p)
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (G₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.q)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ContDiffOn ℝ ∞ U s ∧
      ContDiffOn ℝ ∞ V s ∧
      ContDiffOn ℝ ∞ F s ∧
      ContDiffOn ℝ ∞ G s ∧
      ContDiffOn ℝ ∞ U₀ s ∧
      ContDiffOn ℝ ∞ V₀ s ∧
      ContDiffOn ℝ ∞ F₀ s ∧
      ContDiffOn ℝ ∞ G₀ s ∧
      ∀ y ∈ s,
        (U₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] U y ∧
        (V₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] V y ∧
        (F₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] F y ∧
        (G₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] G y ∧
      ∀ d : BareExponents n,
        coordinates d = y → d.β = 0 → d.γ = 0 →
        IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
        IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2)

abbrev Spec_pure_theorem_6_unified_with_lieb_diagonal : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let y₀ := coordinates e
    let A := e.a - e.β
    let B := e.b - e.γ
    let regular := e.Q * B ≠ A ∧ e.Q * A ≠ B ∧ e.P * A ≠ B ∧ e.P * B ≠ A
    (∃ ε > 0, ∃ (C L : Coordinates → ℝ) (H : Coordinates → Cyl),
      ContDiffAt ℝ ∞ C y₀ ∧ ContDiffAt ℝ ∞ L y₀ ∧ ContDiffAt ℝ ∞ H y₀ ∧
      (regular → AnalyticAt ℝ C y₀ ∧ AnalyticAt ℝ L y₀ ∧ AnalyticAt ℝ H y₀) ∧
      L = log ∘ C ∧
      (HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y₀) y₀ ∧
        ∀ v : Coordinates, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y₀ v v) ∧
      ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n, coordinates d = y →
        C y = (sharpSWConstant d).toReal ∧ L y = log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ, ℝ)) (U V F G : RF n),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧ MedianOne d F ∧
          (∫ t in Iio (0 : ℝ), u t ^ (d.P + 1)) = (∫ t in Ioi (0 : ℝ), u t ^ (d.P + 1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = exp (ε * |t|) * u t ∧
            (H y).2 t = exp (ε * |t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = exp t →
            u t = exp (d.a * t) * U x ∧ v t = exp (d.b * t) * V x) ∧
    (IsUnweightedSymmetric e →
      letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
        ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
      letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
      ∃ (U V F G : Coordinates → C₀(X n,ℝ))
        (U₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.P+1)) (volume : Measure (X n)))
        (V₀ : Coordinates → Lp ℝ (ENNReal.ofReal (e.Q+1)) (volume : Measure (X n)))
        (F₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.p) (volume : Measure (X n)))
        (G₀ : Coordinates → Lp ℝ (ENNReal.ofReal e.q) (volume : Measure (X n))),
        ContDiffAt ℝ ∞ U y₀ ∧ ContDiffAt ℝ ∞ V y₀ ∧
        ContDiffAt ℝ ∞ F y₀ ∧ ContDiffAt ℝ ∞ G y₀ ∧
        ContDiffAt ℝ ∞ U₀ y₀ ∧ ContDiffAt ℝ ∞ V₀ y₀ ∧
        ContDiffAt ℝ ∞ F₀ y₀ ∧ ContDiffAt ℝ ∞ G₀ y₀ ∧
        ∀ᶠ y in 𝓝 y₀, ∀ d : BareExponents n, coordinates d = y → IsUnweightedSymmetric d →
          IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
          IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧ MedianOne d (F y) ∧
          (U₀ y : RF n) =ᵐ[volume] U y ∧ (V₀ y : RF n) =ᵐ[volume] V y ∧
          (F₀ y : RF n) =ᵐ[volume] F y ∧ (G₀ y : RF n) =ᵐ[volume] G y) ∧
    (let J := Ioo (0:ℝ) (n:ℝ)
     let C := fun a => if ha : a ∈ J then
        (sharpSWConstant (liebDiagonalExponents n e.hn a ha.1 ha.2)).toReal else 0
     let L := fun a => log (C a)
     AnalyticOnNhd ℝ C J ∧ AnalyticOnNhd ℝ L J ∧
     ContDiffOn ℝ ∞ C J ∧ ContDiffOn ℝ ∞ L J ∧
     ∀ a ∈ J,
       let p := a/2
       let q := (n:ℝ)/2
       let μ := volume.withDensity fun x =>
         ENNReal.ofReal ((Gamma p * Gamma q / Gamma (p+q))⁻¹ *
           (Ioo (0:ℝ) 1).indicator (fun t => t^(p-1) * (1-t)^(q-1)) x)
       let R := fun k : ℕ => 1 / (p+k)^2 - 1 / (p+q+k)^2
       C a = π ^ (((n:ℝ)-a)/2) * Gamma p / Gamma (((n:ℝ)+a)/2) *
         (Gamma n / Gamma q) ^ (a/n) ∧
       Summable R ∧ (∀ k, 0 < R k) ∧
       deriv (deriv L) a = (1/4:ℝ) * ∑' k, R k ∧
       deriv (deriv L) a = (1/4:ℝ) * ∫ x, (log x - ∫ t, log t ∂μ)^2 ∂μ ∧
       0 < deriv (deriv L) a)

abbrev Spec_pure_diagonal_hessian_exact : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n),
    let C := fun a : ℝ => if h : a ∈ Ioo (0:ℝ) (n:ℝ)
      then (sharpSWConstant (liebDiagonalExponents n hn a h.1 h.2)).toReal
      else 0
    let L := fun a => log (C a)
    let U := Ioo (0:ℝ) (n:ℝ)
    AnalyticOnNhd ℝ C U ∧ AnalyticOnNhd ℝ L U ∧
    ContDiffOn ℝ ∞ C U ∧ ContDiffOn ℝ ∞ L U ∧
    ∀ a ∈ U,
      let p := a/2
      let q := (n:ℝ)/2
      let μ := volume.withDensity fun x =>
        ENNReal.ofReal ((Gamma p * Gamma q / Gamma (p+q))⁻¹ *
          (Ioo (0:ℝ) 1).indicator (fun t => t^(p-1) * (1-t)^(q-1)) x)
      let R := fun k : ℕ => 1 / (p+k)^2 - 1 / (p+q+k)^2
      C a = π ^ (((n:ℝ)-a)/2) * Gamma p / Gamma (((n:ℝ)+a)/2) *
        (Gamma n / Gamma q) ^ (a/n) ∧
      Summable R ∧ (∀ k, 0 < R k) ∧
      deriv (deriv L) a = (1/4:ℝ) * ∑' k, R k ∧
      deriv (deriv L) a = (1/4:ℝ) * ∫ x, (log x - ∫ t, log t ∂μ)^2 ∂μ ∧
      0 < deriv (deriv L) a

abbrev Spec_pure_prop_conformal_hessian_order : Prop :=
  ∀ {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (ha : 0 < α) (han : α < n),
    let e := liebDiagonalExponents n hn α ha han
    let y := coordinates e
    let v : Coordinates := (1/(2*(n:ℝ)),1/(2*(n:ℝ)),0,0)
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let a := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    0 < a ∧ ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ d : BareExponents n, coordinates d = z →
        L z = Real.log (sharpSWConstant d).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      (∀ w : Coordinates, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y w w) ∧
      fderiv ℝ (fderiv ℝ L) y v v = a

abbrev Spec_pure_prop_conformal_hessian_coefficients : Prop :=
  ∀ {n : ℕ} {α : ℝ} (_ : 1 ≤ n) (_ : 0 < α) (_ : α < n),
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let Rp := fun l => (1+k l)/(1-θ*(1+k l))
    let Rm := fun l => (1-k l)/(1-θ*(1-k l))
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let A := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < A ∧
    (∀ l ≥ 2, 0 < a l * Rp l) ∧ (∀ l ≥ 1, 0 < a l * Rm l) ∧
    (∀ b d : ℝ, Summable (fun l => if 2 ≤ l ∧ Even l then
      a l * (b^2 * Rp l + d^2 * Rm l) else 0)) ∧
    Summable (fun l => if 1 ≤ l ∧ Odd l then a l * Rm l else 0) ∧
    Summable (fun l => if 1 ≤ l then a l * Rm l else 0)

abbrev Spec_pure_prop_conformal_hessian_four_squares : Prop :=
  ∀ {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (ha : 0 < α) (han : α < n),
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let Rp := fun l => (1+k l)/(1-θ*(1+k l))
    let Rm := fun l => (1-k l)/(1-θ*(1-k l))
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let A := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < A ∧
    (∀ l ≥ 2, 0 < a l * Rp l) ∧ (∀ l ≥ 1, 0 < a l * Rm l) ∧
    ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ e : BareExponents n, coordinates e = z →
        L z = Real.log (sharpSWConstant e).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      (∀ w : Coordinates, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y w w) ∧
      ∀ v : Coordinates,
        let dα := (n:ℝ)*(v.1+v.2.1)+v.2.2.1+v.2.2.2
        let b := v.2.2.1+v.2.2.2
        let d := (n:ℝ)*(v.1-v.2.1)
        let c := d+v.2.2.1-v.2.2.2
        let evenPart := fun l => if 2 ≤ l ∧ Even l then
          a l * (b^2 * Rp l + d^2 * Rm l) else 0
        let oddPart := fun l => if 1 ≤ l ∧ Odd l then a l * Rm l else 0
        Summable evenPart ∧ Summable oddPart ∧
        fderiv ℝ (fderiv ℝ L) y v v =
          dα^2 * A + 1/2 * (∑' l, evenPart l) + c^2/2 * ∑' l, oddPart l

abbrev Spec_pure_prop_conformal_hessian_diag_curv : Prop :=
  ∀ {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (ha : 0 < α) (han : α < n),
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    let v : Coordinates := (1,-1,0,0)
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let term := fun l : ℕ => if 1 ≤ l then
      a l * ((1-k l)/(1-θ+θ*k l)) else 0
    Summable term ∧ (∀ l ≥ 1, 0 < term l) ∧
    ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ e : BareExponents n, coordinates e = z →
        L z = Real.log (sharpSWConstant e).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      fderiv ℝ (fderiv ℝ L) y v v = 2*(n:ℝ)^2 * (∑' l, term l) ∧
      0 < fderiv ℝ (fderiv ℝ L) y v v ∧ 0 < 2*(n:ℝ)^2 * (∑' l, term l)

abbrev Spec_pure_prop_16_chord_variance_eq_trigamma : Prop :=
  ∀ {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (ha : 0 < α) (han : α < n),
    let e := liebDiagonalExponents n hn α ha han
    let b (x : X n) := 1 + ‖x‖^2
    let M := ∫ x : X n, b x ^ (-(n:ℝ))
    let m (x : X n) := M⁻¹ * b x ^ (-(n:ℝ))
    let μ := (volume.prod volume).withDensity fun z : X n × X n => ENNReal.ofReal
      (exp (1/e.p * log (m z.1) + 1/e.q * log (m z.2) +
        (α-(n:ℝ)) * log ‖z.1-z.2‖) / (sharpSWConstant e).toReal)
    let Z := fun z : X n × X n => log (2 * ‖z.1-z.2‖ / (√(b z.1) * √(b z.2)))
    let V := ∫ z, (Z z - ∫ t, Z t ∂μ)^2 ∂μ
    let y := coordinates (liebDiagonalExponents n hn α ha han)
    let D := fun l : ℕ => if l = 0 then (1:ℝ) else if l = 1 then (n:ℝ)+1 else
      (Nat.choose (n+l) l : ℝ) - (Nat.choose (n+l-2) (l-2) : ℝ)
    let k := fun l : ℕ => (ascPochhammer ℝ l).eval (((n:ℝ)-α)/2) /
      (ascPochhammer ℝ l).eval (((n:ℝ)+α)/2)
    let a := fun l : ℕ => D l * ((Nat.factorial (l-1) : ℝ) /
      (ascPochhammer ℝ l).eval (n:ℝ))^2
    let θ := ((n:ℝ)+α)/(2*(n:ℝ))
    let Rp := fun l => (1+k l)/(1-θ*(1+k l))
    let Rm := fun l => (1-k l)/(1-θ*(1-k l))
    let ψ₁ := deriv (deriv (Real.log ∘ Real.Gamma))
    let A := (1/4:ℝ) * (ψ₁ (α/2) - ψ₁ (((n:ℝ)+α)/2))
    IsProbabilityMeasure μ ∧ MemLp Z 2 μ ∧ V = A ∧
    k 0 = 1 ∧ k 1 = ((n:ℝ)-α)/(n+α) ∧
    (∀ l : ℕ, k (l+1) / k l = ((l:ℝ)+((n:ℝ)-α)/2) / ((l:ℝ)+((n:ℝ)+α)/2)) ∧
    StrictAnti k ∧ (∀ l, 0 < k l) ∧ 0 < V ∧
    (∀ l ≥ 2, 0 < a l * Rp l) ∧ (∀ l ≥ 1, 0 < a l * Rm l) ∧
    ∃ L : Coordinates → ℝ, ContDiffAt ℝ ∞ L y ∧
      (∀ᶠ z in 𝓝 y, ∀ e : BareExponents n, coordinates e = z →
        L z = Real.log (sharpSWConstant e).toReal) ∧
      HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y ∧
      (∀ w : Coordinates, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) y w w) ∧
      ∀ v : Coordinates,
        let dα := (n:ℝ)*(v.1+v.2.1)+v.2.2.1+v.2.2.2
        let b := v.2.2.1+v.2.2.2
        let d := (n:ℝ)*(v.1-v.2.1)
        let c := d+v.2.2.1-v.2.2.2
        let evenPart := fun l => if 2 ≤ l ∧ Even l then
          a l * (b^2 * Rp l + d^2 * Rm l) else 0
        let oddPart := fun l => if 1 ≤ l ∧ Odd l then a l * Rm l else 0
        Summable evenPart ∧ Summable oddPart ∧
        fderiv ℝ (fderiv ℝ L) y v v =
          dα^2 * V + 1/2 * (∑' l, evenPart l) + c^2/2 * ∑' l, oddPart l

/-! ### Auxiliary formulas for the supporting propositions -/

private abbrev InitialAvg := fun (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) =>
  (μ.real (Iio r))⁻¹ * ∫ x in Iio r, f x ∂μ

private abbrev RadiusMeasure := fun m : ℕ =>
  ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (r^((m:ℝ)-1)))).restrict (Ioi 0)

private abbrev Levels := fun (μ : Measure ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (j : ℕ) =>
  (⨅ R : {R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ // R.rank ≤ j}, ‖J - R.val‖₊ : ℝ≥0)

private abbrev SecondAverage := fun (μ : Measure ℝ) (W X₀ : ℝ → ℝ) (f : Lp ℝ 2 μ)
    (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) =>
  let ν := μ.withDensity (fun r => ENNReal.ofReal ((Real.sqrt (W r) * X₀ r)^2))
  ∀ w : Lp ℝ 2 μ, ‖w‖ = 1 → ⟪w,f⟫_ℝ = 0 → ‖(J†) w‖ = (Levels μ J 1 : ℝ) →
    ∀ d : ℝ → ℝ, (∀ᵐ r ∂μ, w r = Real.sqrt (W r) * d r) →
    ∃ v : ℝ → ℝ, ((∀ᵐ x ∂ν, d x = X₀ x * v x) ∨ (∀ᵐ x ∂ν, d x = X₀ x * (-v x))) ∧
      StrictMonoOn (InitialAvg ν v) (Ioi 0) ∧ Tendsto (InitialAvg ν v) atTop (𝓝 0) ∧
      ¬ Tendsto d (𝓝[>] 0) (𝓝 0)

private abbrev LagAt := fun (m : ℕ) (d : X m) (e : BareExponents m) (z : ℝ) =>
  exp (-(e.b-e.γ) * max z 0 - (e.a-e.β) * max (-z) 0) *
    ∫ y : Metric.sphere (0 : X m) 1, ‖d - exp (-|z|) • (y : X m)‖ ^ (-e.lam)
      ∂(volume : Measure (X m)).toSphere

private abbrev SolvesAt := fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  (∀ t, 0 < z.1 t) ∧ (∀ t, 0 < z.2 t) ∧
  (∀ t, z.1 t = ∫ w, LagAt m d e w * z.2 (t-w) ^ e.Q) ∧
  (∀ t, z.2 t = ∫ w, LagAt m d e w * z.1 (t+w) ^ e.P)

private abbrev ActsOn {n : ℕ} := fun (e : BareExponents n) (U V : RF n) (c : X n)
    (C : Forward e U V) =>
  (IsWeighted e → c = 0) ∧ RadAt c U ∧ RadAt c V ∧
  IsProbabilityMeasure (law e.P U) ∧ IsProbabilityMeasure (law e.Q V) ∧
  IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
  (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
    C k x = (∫ y, rowL e V k x y) / U x) ∧
  (∀ h : LU e U, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
    (C†) h y = (∫ x, rowR e U h y x) / V y) ∧
  (∀ k : LV e V, RadAt c k → RadAt c (C k)) ∧
  (∀ h : LU e U, RadAt c h → RadAt c ((C†) h))

private abbrev OddAbout := fun (m : ℕ) (c d : X m) (h : RF m) =>
  ∀ᵐ x, h (Submodule.reflection (ℝ ∙ d)ᗮ x + c) = -h (x+c)

private abbrev ActsFor {n : ℕ} := fun (e : BareExponents n) (U V : RF n) (μ ν : Measure (X n)) (c : X n)
    (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
  (IsWeighted e → c = 0) ∧ RadAt c U ∧ RadAt c V ∧
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  IsCompactOperator C ∧ ‖C‖ ≤ 1 ∧
  (∀ k : Lp ℝ 2 ν, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
    C k x = (∫ y, rowL e V k x y) / U x) ∧
  (∀ h : Lp ℝ 2 μ, ∀ᵐ y, Integrable (rowR e U h y) volume ∧
    (C†) h y = (∫ x, rowR e U h y x) / V y) ∧
  (∀ k : Lp ℝ 2 ν, RadAt c k → RadAt c (C k)) ∧
  (∀ h : Lp ℝ 2 μ, RadAt c h → RadAt c ((C†) h))

private abbrev CylMorse := fun (m : ℕ) (d : X m) (e : BareExponents m) (z : Cyl) =>
  ∀ f : ℝ → ℝ, Measurable f → Integrable (fun t => z.1 t ^ (e.P+1) * f t ^ 2) →
    (∫ t, z.1 t ^ (e.P+1) * f t) = 0 →
    e.P * e.Q * (∫ y, z.2 y ^ (e.Q+1) *
      ((∫ w, LagAt m d e (-w) * (z.1 (y-w) ^ e.P * f (y-w))) / z.2 y) ^ 2) ≤
    ∫ t, z.1 t ^ (e.P+1) * f t ^ 2

private abbrev PinnedAt := fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  SolvesAt m d e x ∧ (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0

private abbrev StableAt := fun (m : ℕ) (d : X m) (e : BareExponents m) (x : Cyl) =>
  PinnedAt m d e x ∧ (e.α ≤ 2 → CylMorse m d e x)

private abbrev Moments {n : ℕ} := fun (e : BareExponents n) (u : Cyl)
    (a B : ℝ) =>
  let S := ∫ t, u.1 t ^ (e.P+1)
  ‖u.1‖ ≤ B ∧ ‖u.2‖ ≤ B ∧ a ≤ S ∧ S ≤ B ∧ S = (∫ t, u.2 t ^ (e.Q+1)) ∧
    Integrable (fun t : ℝ => t^2 * u.1 t ^ (e.P+1)) ∧
    Integrable (fun t : ℝ => t^2 * u.2 t ^ (e.Q+1)) ∧
    ((∫ t : ℝ, t^2 * u.1 t ^ (e.P+1)) + (∫ t : ℝ, t^2 * u.2 t ^ (e.Q+1))) / S ≤ B

/-! ### Supporting propositions on physical and cylindrical space -/

abbrev Spec_pure_prop_1_sym : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (U V : RF n) (hs : IsBarePotentialSystem e U V),
    let regular (a β p : ℝ) (u X₀ : RF n) :=
      (∀ x, x ≠ 0 → 0 < u x) ∧ Measurable u ∧
      (∀ x, x ≠ 0 → u x = ‖x‖ ^ (-β) * X₀ x) ∧
      IsStrictlyRadialDecreasing u ∧ IsStrictlyRadialDecreasing X₀ ∧
      ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 X₀ {0}ᶜ ∧
      ∀ d : X n, ‖d‖ = 1 →
        let f := fun t : ℝ => exp (a*t) * u (exp t • d)
        (∀ t, 0 < f t) ∧ (∃ w : C₀(ℝ, ℝ), ⇑w = f) ∧ ContDiff ℝ 1 f ∧
        (∀ r : ℝ, 0 < r → Integrable (fun t => f t ^ r)) ∧
        ContDiff ℝ 1 (fun t => f t ^ p) ∧ Integrable (deriv (fun t => f t ^ p))
    let potential (γ q : ℝ) (v : RF n) := fun x : X n =>
      ∫ y, ‖x-y‖ ^ (-e.lam) * (‖y‖ ^ (-γ) * v y ^ q)
    (∃ (c : X n) (u v : RF n), (IsWeighted e → c = 0) ∧
      (∀ᵐ x, U (x+c) = u x) ∧ (∀ᵐ x, V (x+c) = v x) ∧
      regular e.a e.β e.P u (potential e.γ e.Q v) ∧
      regular e.b e.γ e.Q v (potential e.β e.P u) ∧
      (IsUnweightedSymmetric e → Continuous u ∧ Continuous v ∧
        (∀ x, 0 < u x) ∧ (∀ x, 0 < v x) ∧ MemLp u ∞ volume ∧ MemLp v ∞ volume)) ∧
    (∃ (c : X n) (C : Forward e U V), ActsOn e U V c C ∧ ‖C‖ = 1 ∧
      ∃ (q : ℝ) (M : ℝ≥0∞), 2 < q ∧ M ≠ ⊤ ∧ ∀ f : LV e V,
        eLpNorm (C f) (ENNReal.ofReal q) (law e.P U) ≤ M * eLpNorm f 2 (law e.Q V))

abbrev Spec_pure_prop_1_unweighted_smooth_at_zero : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (U V : RF n)
    (_ : e.β = 0) (_ : e.γ = 0) (_ : IsBarePotentialSystem e U V),
    let A : RF n := fun x => ∫ y, swKernel n e.α e.β e.γ x y * V y ^ e.Q
    let B : RF n := fun x => ∫ y, swKernel n e.α e.γ e.β x y * U y ^ e.P
    U =ᵐ[volume] A ∧ V =ᵐ[volume] B ∧
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ (∀ x, 0 < A x ∧ 0 < B x) ∧
    ((∀ x, U x = A x ∧ V x = B x) → ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V)

abbrev Spec_pure_lem_1_rad_comp : Prop :=
  ∀ {n : ℕ} [NeZero n] (l : ℝ) (hl : 0 < l) (hn : l < n)
    (F : ℝ → ℝ) (hf : ∀ r, 0 < r → 0 ≤ F r) (hd : AntitoneOn F (Ioi 0))
    (hm : Measurable F) (d : X n) (he : ‖d‖ = 1)
    (hi : ∀ t : ℝ, Integrable (fun y => ‖exp t • d - y‖ ^ (-l) * F ‖y‖)),
    let surf := (n : ℝ) * volume.real (Metric.ball (0 : X n) 1)
    let R := fun s => surf * exp (n*s) * F (exp s)
    let M := fun t => ∫ s in Iic t, R s
    let D := fun t => ∫ s, exp (-l * max (s-t) 0) * R s
    let B := fun t => exp (l*t) * ∫ y, ‖exp t • d - y‖ ^ (-l) * F ‖y‖
    let K := (2:ℝ)^l * ((n:ℝ) / ((n:ℝ)-l)) + 3^l
    ∀ t, R t ≤ n * M t ∧ HasDerivAt D (l * (D t - M t)) t ∧
      M t ≤ D t ∧ D t ≤ (2:ℝ)^l * B t ∧ B t ≤ K * D t ∧
      ((n:ℝ)-l ≤ 2 → D t ≤ B t) ∧
      (∀ b, t ≤ b → D t ≤ D b ∧ D b ≤ exp (l*(b-t)) * D t) ∧
      ∀ A s : ℝ, let v := fun x => exp (-A*x) * B x
        exp (-A*t) * R t ≤ n * (2:ℝ)^l * v t ∧
        v t ≤ (K * 2^l) * exp ((l-A)*max (t-s) 0 + A*max (s-t) 0) * v s

abbrev Spec_pure_prop_2_tails_uniform : Prop :=
  ∀ {n : ℕ} (d : X n) (_ : ‖d‖ = 1)
    (K : Set (coordinateDomain n)) (_ : IsCompact K)
    (F : Set (K × Cyl)) (M r : ℝ) (_ : 0 < r),
    let e := fun i : F => (coordinateEquiv n).symm i.val.1.val
    let z := fun i : F => i.val.2
    (∀ i, SolvesAt n d (e i) (z i)) →
    (∀ i, ‖(z i).1‖ ≤ M ∧ ‖(z i).2‖ ≤ M) →
    (∀ i, r ≤ (z i).1 0 ∧ r ≤ (z i).2 0) →
    (∀ ε > 0, ∃ R > 0, ∀ i t, R ≤ |t| → |(z i).1 t| ≤ ε ∧ |(z i).2 t| ≤ ε) →
    let tail := fun c b x : ℝ => exp (-c*x) * (1 + ∫ y in (0:ℝ)..x, exp ((c-b)*y))
    let both := fun a B r u : ℝ => a*r ≤ u ∧ u ≤ B*r
    let tilt := fun (c : ℝ) (f : ℝ → ℝ) (x : ℝ) => exp (c*x) * f x
    let exactEnd (c b q p : ℝ) (u v H : ℝ → ℝ) :=
      let L := area n * ∫ y, exp (c*y) * v y ^ q
      0 < L ∧ Tendsto (tilt c u) atTop (𝓝 L) ∧
      (b < p*c → Tendsto (tilt b v) atTop (𝓝 (area n * ∫ y, exp (b*y) * u y ^ p))) ∧
      (b = p*c → Tendsto (fun x => tilt b v x / x) atTop (𝓝 (area n * L^p))) ∧
      (p*c < b → Tendsto (tilt (p*c) v) atTop (𝓝 ((∫ y, tilt (p*c) H y) * L^p)))
    let oriented (c b q p : ℝ) (G H u v : ℝ → ℝ) :=
      (c < q*b → exactEnd c b q p u v H) ∧ (q*b ≤ c → exactEnd b c p q v u G)
    let rev := fun (f : ℝ → ℝ) (t : ℝ) => f (-t)
    (∀ i, let A := (e i).a - (e i).β
          let B := (e i).b - (e i).γ
          let G := LagAt n d (e i)
          oriented A B (e i).Q (e i).P (rev G) G (rev (z i).1) (rev (z i).2) ∧
          oriented B A (e i).Q (e i).P G (rev G) (z i).1 (z i).2) ∧
    (∃ a > 0, ∃ C > 0, ∀ i t, let A := (e i).a - (e i).β
                              let B := (e i).b - (e i).γ
                              both a C (if 0 ≤ t then tail B ((e i).Q*A) t
                                else tail A ((e i).Q*B) (-t)) ((z i).1 t) ∧
                              both a C (if 0 ≤ t then tail A ((e i).P*B) t
                                else tail B ((e i).P*A) (-t)) ((z i).2 t)) ∧
    ∀ c b x K : ℝ, 1 ≤ K → c-b ≤ K → 0 ≤ x →
      exp (-(min c b)*x) ≤ K * tail c b x ∧ tail c b x ≤ (1+x) * exp (-(min c b)*x)

abbrev Spec_pure_prop3_spatial_smoothness : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (U V : RF n)
    (_ : IsBarePotentialSystem e U V)
    (_ : 0 < e.β + e.γ ∨ RadAt 0 U ∨ RadAt 0 V),
    let A : RF n := fun x => ∫ y, swKernel n e.α e.β e.γ x y * V y ^ e.Q
    let B : RF n := fun x => ∫ y, swKernel n e.α e.γ e.β x y * U y ^ e.P
    U =ᵐ[volume] A ∧ V =ᵐ[volume] B ∧
    ContDiffOn ℝ ∞ A {0}ᶜ ∧ ContDiffOn ℝ ∞ B {0}ᶜ ∧
    (∀ x, x ≠ 0 → 0 < A x ∧ 0 < B x) ∧
    ((∀ x, x ≠ 0 → U x = A x ∧ V x = B x) →
      ContDiffOn ℝ ∞ U {0}ᶜ ∧ ContDiffOn ℝ ∞ V {0}ᶜ)

abbrev Spec_pure_prop_5_full_angular_spectrum : Prop :=
  ∀ {n : ℕ} (e : BareExponents n) (U V : RF n)
    (_ : IsBarePotentialSystem e U V),
    (IsWeighted e → ∃ (C R : Forward e U V) (θ : ℝ), ActsOn e U V 0 C ∧
      IsCompactOperator R ∧ (∀ k : LV e V, RadAt 0 k → R k = C k) ∧
      (∀ k : LV e V, OffRad 0 k → R k = 0) ∧
      Real.sqrt (e.P * e.Q) * ‖C - R‖ < 1 ∧ θ < 1 ∧
      (∀ h : LU e U, OffRad 0 h → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
      (∀ h : LU e U, ∀ k : LV e V, OffRad 0 h →
        h = e.Q • C k → k = e.P • (C†) h → h = 0 ∧ k = 0)) ∧
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Forward e U V) (u v : RF n)
        (K : Submodule ℝ (Coupled e U V)) (τ : Fin n → Coupled e U V),
        ActsOn e U V c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ x y, ‖x‖ = ‖y‖ → u x = u y ∧ v x = v y) ∧
        (∀ z, z ∈ K ↔ IsMode e C (C†) z) ∧ LinearIndependent ℝ τ ∧
        (∀ j, ∀ᵐ x,
          (τ j).1 x = -deriv (fun t : ℝ => u (x-c + t • EuclideanSpace.single j 1)) 0 / u (x-c) ∧
          (τ j).2 x = -deriv (fun t : ℝ => v (x-c + t • EuclideanSpace.single j 1)) 0 / v (x-c)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range τ)) = n ∧
        (∀ z, z ∈ Submodule.span ℝ (Set.range τ) ↔ z ∈ K ∧ OffRad c z.1 ∧ OffRad c z.2)) ∧
    (RadialMorseTest e U V → HasCoupledKernelDim e U V (if 0 < e.β + e.γ then 1 else n+1)) ∧
    (IsUnweightedSymmetric e →
      ∃ (c : X n) (C : Forward e U V) (u v : RF n) (T : X n →ₗ[ℝ] LU e U),
        ActsOn e U V c C ∧ (∀ᵐ x, U x = u (x-c)) ∧ (∀ᵐ x, V x = v (x-c)) ∧
        ContDiffOn ℝ 1 u {0}ᶜ ∧ ContDiffOn ℝ 1 v {0}ᶜ ∧
        (∀ s : ℝ, 1 < e.P * e.Q * s → ∀ h : LU e U,
          C ((C†) h) = s • h → RadAt c h) ∧
        (∀ d : X n, d ≠ 0 →
          let f := T d
          let g := e.P • (C†) f
          f ≠ 0 ∧ f = e.Q • C g ∧
          (∀ᵐ x, f (x+c) = -deriv (fun a : ℝ => u (x + a • d)) 0 / u x ∧
            g (x+c) = -deriv (fun a : ℝ => v (x + a • d)) 0 / v x) ∧
          ∃ M : Submodule ℝ (LU e U), (∀ h, h ∈ M ↔ OddAbout n c d h) ∧ f ∈ M ∧
            Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ = 1 ∧
            (∀ h ∈ M, ‖h‖ = 1 → e.P * e.Q * ‖(C†) h‖ ^ 2 = 1 → h ∈ ℝ ∙ f)) ∧
        (∃ θ < 1, ∀ h : LU e U, OffRad c h → (∀ d, ⟪h,T d⟫_ℝ = 0) →
          e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ θ * ‖h‖ ^ 2) ∧
        (∀ M : Submodule ℝ (LU e U), (∀ h ∈ M, OffRad c h) →
          (∀ h ∈ M, ∀ k : LU e U, ∀ (d : X n) (w : ℝ → ℝ),
            (∀ᵐ x, k (x+c) = w ‖x‖ * ⟪d,x⟫_ℝ) → ⟪h,k⟫_ℝ = 0) →
          Real.sqrt (e.P * e.Q) * ‖(C†).comp M.subtypeL‖ < 1))

abbrev Spec_pure_lem_3_general_monotone_weights : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    e.α ≤ 2 → ∃ d : X n, ‖d‖ = 1 ∧
      let μ := RadiusMeasure n
      let K (r s : ℝ) := ∫ y : Metric.sphere (0 : X n) 1,
        ‖r • d - s • (y : X n)‖ ^ (-e.lam) ∂(volume : Measure (X n)).toSphere
      let rep (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (W V : ℝ → ℝ) :=
        ∀ f : Lp ℝ 2 μ, ∀ᵐ r ∂μ,
          let L := fun s => Real.sqrt (W r) * (K r s * Real.sqrt (V s)) * f s
          Integrable L μ ∧ J f r = ∫ s, L s ∂μ
      let wt (W : ℝ → ℝ) :=
        ((∀ r, 0 < r → 0 < W r) ∧ AntitoneOn W (Ioi 0))
      let Z : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := 0
      (IsCompactOperator Z ∧ rep Z 0 0 ∧ ¬ (Levels μ Z 1 : ℝ) < Levels μ Z 0) ∧
      (∀ (W V : ℝ → ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        AntitoneOn W (Ioi 0) → AntitoneOn V (Ioi 0) → rep J W V → rep (J†) V W) ∧
      ∀ (W V : ℝ → ℝ) (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        wt W → wt V → IsCompactOperator J → rep J W V → rep (J†) V W ∧
        (Levels μ J 2 : ℝ) < Levels μ J 1 ∧ (Levels μ J 1 : ℝ) < Levels μ J 0 ∧
        ∃ (X₀ Y₀ : ℝ → ℝ) (f g : Lp ℝ 2 μ),
          StrictAntiOn X₀ (Ioi 0) ∧ StrictAntiOn Y₀ (Ioi 0) ∧
          (∀ t, 0 < t → 0 < X₀ t ∧ 0 < Y₀ t) ∧
          (∀ᵐ t ∂μ, f t = Real.sqrt (W t) * X₀ t) ∧
          (∀ᵐ t ∂μ, g t = Real.sqrt (V t) * Y₀ t) ∧
          ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ J g = ‖J‖ • f ∧ (J†) f = ‖J‖ • g ∧
          SecondAverage μ W X₀ f J ∧ SecondAverage μ V Y₀ g (J†)

abbrev Spec_pure_prop_7_morse_comp_full : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n),
    ∃ d : X n, ‖d‖ = 1 ∧ ∀ K : Set (coordinateDomain n), IsCompact K →
      let e := fun i : K => (coordinateEquiv n).symm i.val
      let μ := (volume : Measure ℝ).prod (volume : Measure (X n)).toSphere
      let kernel (b : BareExponents n) (u : Cyl)
          (x y : ℝ × Metric.sphere (0 : X n) 1) :=
        let z := x.1 - y.1
        u.1 x.1 ^ ((b.P-1)/2) *
          exp (-(b.b-b.γ) * max z 0 - (b.a-b.β) * max (-z) 0) *
          u.2 y.1 ^ ((b.Q-1)/2) *
          ‖(x.2 : X n) - exp (-|z|) • (y.2 : X n)‖ ^ (-b.lam)
      IsCompact {p : K × Cyl | StableAt n d (e p.1) p.2} ∧
      (∃ a > 0, ∃ B ≥ a, ∀ i u, StableAt n d (e i) u → Moments (e i) u a B) ∧
      ∃ C : K → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ), Continuous C ∧
        (∀ i u, StableAt n d (e i) u → ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
          Integrable (fun y => kernel (e i) u x y * f y) μ ∧
          C i f x = ∫ y, kernel (e i) u x y * f y ∂μ) ∧
        ∀ (i : K) (a : ℕ → K) (x : ℕ → Cyl), Tendsto a atTop (𝓝 i) →
          (∀ j, StableAt n d (e (a j)) (x j)) →
          ∃ u : Cyl, StableAt n d (e i) u ∧ Tendsto x atTop (𝓝 u) ∧
            0 < (∫ t, u.1 t ^ ((e i).P+1)) ∧
            (∫ t, u.1 t ^ ((e i).P+1)) = ∫ t, u.2 t ^ ((e i).Q+1) ∧
            Tendsto (fun j => ∫ t, (x j).1 t ^ ((e (a j)).P+1))
              atTop (𝓝 (∫ t, u.1 t ^ ((e i).P+1))) ∧
            Tendsto (fun j => ∫ t, (x j).2 t ^ ((e (a j)).Q+1))
              atTop (𝓝 (∫ t, u.2 t ^ ((e i).Q+1))) ∧
            Tendsto (fun j => ‖C (a j) - C i‖) atTop (𝓝 0)

abbrev Spec_pure_prop_8_chart : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    ∃ d : X n, ‖d‖ = 1 ∧ ∀ x : Cyl, StableAt n d e x →
      let chart (k : ℕ∞ω) := ∃ H : Coordinates → Cyl,
        H (coordinates e) = x ∧ ContDiffAt ℝ k H (coordinates e) ∧
        (∀ᶠ y in 𝓝 (coordinates e), ∀ b : BareExponents n, coordinates b = y →
          StableAt n d b (H y)) ∧
        ∀ᶠ y : Coordinates × Cyl in 𝓝 (coordinates e,x), ∀ b : BareExponents n,
          coordinates b = y.1 → (PinnedAt n d b y.2 ↔ y.2 = H y.1)
      let A := e.a - e.β
      let B := e.b - e.γ
      let G := LagAt n d e
      chart ∞ ∧ (e.Q*B ≠ A → e.Q*A ≠ B → e.P*A ≠ B → e.P*B ≠ A → chart ω) ∧
      (e.P+1) * (∫ t, x.1 t ^ (e.P+1) * (Real.sign t * (deriv x.1 t / x.1 t))) =
        -2 * x.1 0 ^ (e.P+1) ∧
      ∀ f g : ℝ → ℝ, (Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B) →
        (Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B) →
        (∀ t, x.1 t * f t = e.Q * ∫ w, G w * (x.2 (t-w) ^ e.Q * g (t-w))) →
        (∀ t, x.2 t * g t = e.P * ∫ w, G (-w) * (x.1 (t-w) ^ e.P * f (t-w))) →
        (∃ c : ℝ, ∀ t, f t = c * (deriv x.1 t / x.1 t)) ∧
        ((∫ t, x.1 t ^ (e.P+1) * (Real.sign t * f t)) = 0 → f = 0 ∧ g = 0)

/-! ### Boundary cases, strip estimates and local stability -/

abbrev Spec_pure_rem_1_admissibility_necessity : Prop :=
  ∀ (n : ℕ) (α β γ p q : ℝ)
    (_ : 1 ≤ n) (_ : 0 < α) (_ : α < n) (_ : 1 < p) (_ : 1 < q)
    (_ : 0 ≤ β) (_ : 0 ≤ γ) (_ : 1 / p + 1 / q = 1 + (α - β - γ) / (n : ℝ)),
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
          (fun y => ENNReal.ofReal (g y)) < S)

abbrev Spec_pure_prop_10_sublinear_strip : Prop :=
  ∀ {n : ℕ} (_ : 1 ≤ n)
    {α₁ α₂ : ℝ} (_ : 0 < α₁) (_ : α₂ < min 2 ((n:ℝ)/2)),
    ∃ ε > 0, ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α ∈ Icc α₁ α₂ →
      1 - ε < min e.P e.Q →
      ∃ U₀ V₀ F₀ G₀ : RF n,
        IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
        ∀ U V, IsBarePotentialSystem e U V →
          SamePotentialOrbit e U V U₀ V₀ ∧ SamePotentialOrbit e U₀ V₀ U V ∧
          (let m := mass e.P U
           let F := fun x => m ^ (-(1 / e.p)) * U x ^ e.P
           let G := fun x => m ^ (-(1 / e.q)) * V x ^ e.Q
           IsBareExtremal e F G ∧ SameNormalizedOrbit e F₀ G₀ F G) ∧
          ∃ (c : X n) (C : Forward e U V) (one f : LU e U) (s t : ℝ),
            RadAt c U ∧ RadAt c V ∧ IsCompactOperator C ∧
            (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
              C k x = (∫ y, rowL e V k x y) / U x) ∧
            (∀ᵐ x, one x = 1) ∧ ‖one‖ = 1 ∧ RadAt c f ∧ ‖f‖ = 1 ∧ ⟪f, one⟫_ℝ = 0 ∧
            ‖(C†) f‖ ^ 2 = s ∧ e.P * e.Q * s = 1 ∧ e.P * e.Q * t < 1 ∧
            (∀ h : LU e U, RadAt c h → ‖h‖ = 1 → ⟪h, one⟫_ℝ = 0 →
              ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h, f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
            ∃ h : LU e U, RadAt c h ∧ ‖h‖ = 1 ∧ ⟪h, one⟫_ℝ = 0 ∧
              ⟪h, f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t

abbrev Spec_pure_prop_11_bounded_idx : Prop :=
  ∀ (n : ℕ),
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
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A))))

abbrev Spec_pure_lem_7_and_prop_12_local_const : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let coord (i : Bool) (z : ℂ) := if i then z.im else z.re
    let slope (i : Bool) (p : ℝ) := if i then 1 else 2/p
    let disp (p : ℝ) (z : ℂ) := bareMazurMapComplex p z - 1
    let slot (μ : Measure (X n)) (F : RF n) (p : ℝ) (ε : ℕ → ℝ) (z : ℕ → CF n)
        (a : Bool → ℕ → Lp ℝ 2 μ) :=
      (∀ j, Measurable (z j)) ∧
      (∀ j, MemLp (fun x => (F x:ℂ) * (z j x - 1)) (ENNReal.ofReal p) volume) ∧
      (∀ j, MemLp (fun x => disp p (z j x)) 2 μ) ∧
      (∀ i j, ∀ᵐ x ∂μ, a i j x = coord i (disp p (z j x))) ∧
      (∀ j, (∫ x, ‖disp p (z j x)‖^2 ∂μ) ≤ ε j^2) ∧ (∀ j, (∫ x, ‖z j x‖ ^ p ∂μ) = 1)
    let weak (μ : Measure (X n)) (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (w : Lp ℝ 2 μ) :=
      ∀ x : Lp ℝ 2 μ, Tendsto (fun j => ⟪(ε j)⁻¹ • u j,x⟫_ℝ) atTop (𝓝 ⟪w,x⟫_ℝ)
    let J := swFunctional n e.α e.β e.γ
    let S := (sharpSWConstant e).toReal
    let proj (F : RF n) (z : CF n) (i : Bool) := fun x => F x * coord i (z x - 1)
    (∃ (F G : RF n) (μ ν : Measure (X n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ),
      IsBareExtremal e F G ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ h : RF n, Measurable h → (∫ x, h x * F x ^ e.p) = ∫ x, h x ∂μ) ∧
      (∀ h : RF n, Measurable h → (∫ x, h x * G x ^ e.q) = ∫ x, h x ∂ν) ∧
      IsCompactOperator C ∧
      (∀ (h k : RF n) (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν), Measurable h → Measurable k →
        ⇑u =ᵐ[μ] h → ⇑v =ᵐ[ν] k → MemLp (F*h) (ENNReal.ofReal e.p) volume →
        MemLp (G*k) (ENNReal.ofReal e.q) volume → J (F*h) (G*k) = S * ⟪u,C v⟫_ℝ) ∧
      ∀ (ε : ℕ → ℝ) (z w : ℕ → CF n) (a : Bool → ℕ → Lp ℝ 2 μ)
        (b : Bool → ℕ → Lp ℝ 2 ν), (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
        slot μ F e.p ε z a → slot ν G e.q ε w b →
        ∀ (i k : Bool) (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν), weak μ ε (a i) W → weak ν ε (b k) Z →
          Tendsto (fun j => S⁻¹ * J (proj F (z j) i) (proj G (w j) k) / ε j^2) atTop
            (𝓝 (slope i e.p * slope k e.q * ⟪W,C Z⟫_ℝ))) ∧
    (∀ f g, UnitNonneg e f g → bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∀ f g, UnitR e f g → bianchiEgnellDeficitReal e f g ≤ 4 * bareMazurDistSqReal e f g) ∧
    (∀ f g, UnitC e f g → bianchiEgnellDeficitComplex e f g ≤ 4 * bareMazurDistSqComplex e f g) ∧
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
            (c_locComplex e) (min cR lamI)

abbrev Spec_pure_prop_13_nonradial_comp : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    let near (A : Type) (unit : A → A → Prop) (D d : A → A → ℝ) :=
      ∀ f g : ℕ → A, (∀ i, unit (f i) (g i)) →
        Tendsto (fun i => D (f i) (g i)) atTop (𝓝 0) →
        Tendsto (fun i => d (f i) (g i)) atTop (𝓝 0)
    near (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) ∧
    near (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e) ∧
    near (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e) ∧
    (∃ F G, IsBareExtremal e F G) ∧
    ∀ f g : ℕ → RF n, (∀ i, UnitNonneg e (f i) (g i)) →
      Tendsto (fun i => bianchiEgnellDeficit e (f i) (g i)) atTop (𝓝 0) →
      ∀ F G, IsBareExtremal e F G →
      (∃ (ρ : ℕ → ℝ) (b : ℕ → X n), (∀ i, 0 < ρ i ∧ (IsWeighted e → b i = 0)) ∧
        Tendsto (fun i => eLpNorm
          ((fun x => ρ i ^ ((n:ℝ)/e.p) * f i (ρ i • (x-b i))) - F)
          (ENNReal.ofReal e.p) volume) atTop (𝓝 0) ∧
        Tendsto (fun i => eLpNorm
          ((fun x => ρ i ^ ((n:ℝ)/e.q) * g i (ρ i • (x-b i))) - G)
          (ENNReal.ofReal e.q) volume) atTop (𝓝 0)) ∧
      ∀ u v, UnitNonneg e u v →
        Tendsto (fun i => ∫ x, |f i x - u x| ^ e.p) atTop (𝓝 0) →
        Tendsto (fun i => ∫ y, |g i y - v y| ^ e.q) atTop (𝓝 0) →
        IsBareExtremal e u v ∧ SameNormalizedOrbit e F G u v

abbrev Spec_pure_rem_2_dual_dist : Prop :=
  ∀ {n : ℕ} (e : BareExponents n),
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
        [BorelSpace E] [SecondCountableTopology E] (q : ℝ), 1 < q → ∀ f : X n → E,
        AEMeasurable f volume → eLpNorm f (ENNReal.ofReal q) volume = 1 →
        let q' := q / (q - 1)
        let J := fun x => ‖f x‖ ^ (q - 2) • f x
        eLpNorm J (ENNReal.ofReal q') volume = 1 ∧
          ∀ x, ‖J x‖ ^ (q'/2 - 1) • J x = ‖f x‖ ^ (q/2 - 1) • f x) ∧
    let mixed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (unit opt : (X n → E) → (X n → E) → Prop) (D : (X n → E) → (X n → E) → ℝ) :=
      let N (p : ℝ) (f : X n → E) := if p ≤ 2 then f else fun x => ‖f x‖ ^ (p - 2) • f x
      let t (p : ℝ) := if p ≤ 2 then p else p / (p - 1)
      let cost (p : ℝ) (f F : X n → E) :=
        (eLpNorm (N p f - N p F) (ENNReal.ofReal (t p)) volume).toReal ^ 2
      ∃ k > (0 : ℝ), ∀ f g, unit f g →
        k * sInf {r : ℝ | ∃ F G, opt F G ∧ r = cost e.p f F + cost e.q g G} ≤ D f g
    (mixed ℝ (UnitNonneg e) (IsBareExtremal e) (bianchiEgnellDeficit e) ∧
    mixed ℝ (UnitR e) (IsBareExtremalReal e) (bianchiEgnellDeficitReal e) ∧
    mixed ℂ (UnitC e) (IsBareExtremalComplex e) (bianchiEgnellDeficitComplex e)) ∧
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
      bianchiEgnellDeficitComplex e u v < c * JC u v

/-- Reference type for Proposition A.1 (ordered minors for `2 ≤ α < n`, with overlap at `α = 2`). -/
abbrev Spec_pure_prop_17_app_tp2 : Prop :=
  ∀ {n : ℕ} (e : BareExponents n), 2 ≤ e.α → ∀ (d : X n), ‖d‖ = 1 →
    let A := e.a - e.β
    let B := e.b - e.γ
    let G := fun z : ℝ => Real.exp (-B * max z 0 - A * max (-z) 0) *
      ∫ θ : Metric.sphere (0 : X n) 1,
        ‖d - Real.exp (-|z|) • (θ : X n)‖ ^ (-e.lam) ∂(volume : Measure (X n)).toSphere
    let H := fun c v : ℝ =>
      if 0 < v then Real.exp (-c * v) * (1 - Real.exp (-2 * v)) ^ (e.α/2-1) else 0
    (∀ z, 0 < G z) ∧
    (∃ C > (0 : ℝ), ∀ t s : ℝ, G (t-s) = C * ∫ z : ℝ, H A (z-t) * H B (z-s)) ∧
    ∀ x t y s : ℝ, x < t → y < s →
      let Δ := G (x-y) * G (t-s) - G (x-s) * G (t-y)
      0 ≤ Δ ∧ (2 < e.α ∨ max x y < min t s → 0 < Δ)

/-! ### Admissibility and nonvacuity -/

/-- Reference type for Remark 1.1 (necessity and sufficiency of `δ, A, B > 0`). -/
abbrev Spec_remark_1_admissibility : Prop :=
  ∀ (n : ℕ) (α β γ p q : ℝ),
    1 ≤ n → 0 < α → α < n → 1 < p → 1 < q → 0 ≤ β → 0 ≤ γ →
    1 / p + 1 / q = 1 + (α - β - γ) / (n : ℝ) →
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
      J f g = S) ↔ 0 < δ ∧ 0 < A ∧ 0 < B

abbrev Spec_nonvacuity_all_regimes : Prop :=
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
      0 < sharpSWConstant e ∧ sharpSWConstant e < ⊤

/-! ### Explicit `@`-elaborated term checks against `HlsLean.Main` -/

theorem check_theorem_0 : Spec_theorem_0_bound_and_existence :=
  @HlsLean.Main.theorem_0_bound_and_existence

theorem check_theorem_1 : Spec_theorem_1_global_uniqueness_all_orders :=
  @HlsLean.Main.theorem_1_global_uniqueness_all_orders

theorem check_pure_theorem_1_exact_biimplication : Spec_pure_theorem_1_exact_biimplication :=
  @HlsLean.Main.pure_theorem_1_exact_biimplication

theorem check_theorem_2i_full_spectrum_and_kernel : Spec_theorem_2i_full_spectrum_and_kernel :=
  @HlsLean.Main.theorem_2i_full_spectrum_and_kernel

theorem check_pure_endpoint_mass_identity : Spec_pure_endpoint_mass_identity :=
  @HlsLean.Main.pure_endpoint_mass_identity

theorem check_pure_endpoint_both_edges : Spec_pure_endpoint_both_edges :=
  @HlsLean.Main.pure_endpoint_both_edges

theorem check_theorem_3i : Spec_theorem_3i_classification :=
  @HlsLean.Main.theorem_3i_classification

theorem check_theorem_3ii_strip_and_compactness : Spec_theorem_3ii_strip_and_compactness :=
  @HlsLean.Main.theorem_3ii_strip_and_compactness

theorem check_pure_theorem_3ii_strong_varying_Lp : Spec_pure_theorem_3ii_strong_varying_Lp :=
  @HlsLean.Main.pure_theorem_3ii_strong_varying_Lp

theorem check_theorem_3iii : Spec_theorem_3iii_lane_emden :=
  @HlsLean.Main.theorem_3iii_lane_emden

theorem check_theorem_4_global : Spec_theorem_4_global_two_slot_all_orders :=
  @HlsLean.Main.theorem_4_global_two_slot_all_orders

theorem check_theorem_4_sharpness : Spec_theorem_4_power_sharpness_all_orders :=
  @HlsLean.Main.theorem_4_power_sharpness_all_orders

theorem check_theorem_4_exact_local_constant : Spec_theorem_4_exact_local_constant :=
  @HlsLean.Main.theorem_4_exact_local_constant

theorem check_pure_lieb_diagonal_n4_alpha3_funk_hecke : Spec_pure_lieb_diagonal_n4_alpha3_funk_hecke :=
  @HlsLean.Main.pure_lieb_diagonal_n4_alpha3_funk_hecke

theorem check_theorem_4_mazur_exponent_two : Spec_theorem_4_mazur_exponent_two :=
  @HlsLean.Main.theorem_4_mazur_exponent_two

theorem check_theorem_4_dual_unit_mazur : Spec_theorem_4_dual_unit_mazur :=
  @HlsLean.Main.theorem_4_dual_unit_mazur

theorem check_theorem_4_mixed_quadratic : Spec_theorem_4_mixed_quadratic :=
  @HlsLean.Main.theorem_4_mixed_quadratic

theorem check_theorem_4_dual_map : Spec_theorem_4_dual_map :=
  @HlsLean.Main.theorem_4_dual_map

theorem check_pure_rem_2_dual_mixed_bound : Spec_pure_rem_2_dual_mixed_bound :=
  @HlsLean.Main.pure_rem_2_dual_mixed_bound

theorem check_pure_section6_fixed_phase_product : Spec_pure_section6_fixed_phase_product :=
  @HlsLean.Main.pure_section6_fixed_phase_product

theorem check_pure_section6_fixed_sign_product : Spec_pure_section6_fixed_sign_product :=
  @HlsLean.Main.pure_section6_fixed_sign_product

theorem check_pure_section6_dual_mixed_and_fixed_phase : Spec_pure_section6_dual_mixed_and_fixed_phase :=
  @HlsLean.Main.pure_section6_dual_mixed_and_fixed_phase

theorem check_theorem_5_global_slope : Spec_theorem_5_global_slope :=
  @HlsLean.Main.theorem_5_global_slope

theorem check_theorem_5_local_slope : Spec_theorem_5_local_slope :=
  @HlsLean.Main.theorem_5_local_slope

theorem check_theorem_5_angular_rate : Spec_theorem_5_angular_rate :=
  @HlsLean.Main.theorem_5_angular_rate

theorem check_theorem_5_conformal_dichotomy_physical : Spec_theorem_5_conformal_dichotomy_physical :=
  @HlsLean.Main.theorem_5_conformal_dichotomy_physical

theorem check_theorem_5_physical : Spec_theorem_5_physical_limits :=
  @HlsLean.Main.theorem_5_physical_limits

theorem check_pure_conformal_reduction_exact : Spec_pure_conformal_reduction_exact :=
  @HlsLean.Main.pure_conformal_reduction_exact

theorem check_pure_conformal_optimizer : Spec_pure_conformal_optimizer :=
  @HlsLean.Main.pure_conformal_optimizer

theorem check_theorem_5_small_weight_bounds : Spec_theorem_5_small_weight_bounds :=
  @HlsLean.Main.theorem_5_small_weight_bounds

theorem check_I_m_eq : Spec_I_m_eq :=
  @HlsLean.Main.I_m_eq

theorem check_I_w_eq : Spec_I_w_eq :=
  @HlsLean.Main.I_w_eq

theorem check_N_slot_eq : Spec_N_slot_eq :=
  @HlsLean.Main.N_slot_eq

theorem check_N_eq : Spec_N_eq :=
  @HlsLean.Main.N_eq

theorem check_ℓ_thm5_eq : Spec_ℓ_thm5_eq :=
  @HlsLean.Main.ℓ_thm5_eq

theorem check_centered_mass : Spec_centered_mass :=
  @HlsLean.Main.centered_mass

theorem check_D_sq_mazur : Spec_D_sq_mazur :=
  @HlsLean.Main.D_sq_mazur

theorem check_firstSpace_eq : Spec_firstSpace_eq :=
  @HlsLean.Main.firstSpace_eq

theorem check_firstSpace_one : Spec_firstSpace_one :=
  @HlsLean.Main.firstSpace_one

theorem check_C₁Norm_eq : Spec_C₁Norm_eq :=
  @HlsLean.Main.C₁Norm_eq

theorem check_angular_norm_bounds : Spec_angular_norm_bounds :=
  @HlsLean.Main.angular_norm_bounds

theorem check_ratioSet_eq : Spec_ratioSet_eq :=
  @HlsLean.Main.ratioSet_eq

theorem check_localRatio_eq : Spec_localRatio_eq :=
  @HlsLean.Main.localRatio_eq

theorem check_nonnegative_distances : Spec_nonnegative_distances :=
  @HlsLean.Main.nonnegative_distances

theorem check_ratios_subset : Spec_ratios_subset :=
  @HlsLean.Main.ratios_subset

theorem check_c_bestReal_eq : Spec_c_bestReal_eq :=
  @HlsLean.Main.c_bestReal_eq

theorem check_c_locReal_eq : Spec_c_locReal_eq :=
  @HlsLean.Main.c_locReal_eq

theorem check_c_bestComplex_eq : Spec_c_bestComplex_eq :=
  @HlsLean.Main.c_bestComplex_eq

theorem check_c_locComplex_eq : Spec_c_locComplex_eq :=
  @HlsLean.Main.c_locComplex_eq

theorem check_ratioFamilies_forall : Spec_ratioFamilies_forall :=
  @HlsLean.Main.ratioFamilies_forall

theorem check_coefficient_limits_iff : Spec_coefficient_limits_iff :=
  @HlsLean.Main.coefficient_limits_iff

theorem check_small_weight_best_upper : Spec_small_weight_best_upper :=
  @HlsLean.Main.small_weight_best_upper

theorem check_small_weight_best_isBigO : Spec_small_weight_best_isBigO :=
  @HlsLean.Main.small_weight_best_isBigO

theorem check_translation_quotient_limit : Spec_translation_quotient_limit :=
  @HlsLean.Main.translation_quotient_limit

theorem check_small_weight_dichotomy : Spec_small_weight_dichotomy :=
  @HlsLean.Main.small_weight_dichotomy

theorem check_conformal_quotient : Spec_conformal_quotient :=
  @HlsLean.Main.conformal_quotient

theorem check_conformal_dichotomy : Spec_conformal_dichotomy :=
  @HlsLean.Main.conformal_dichotomy

theorem check_prop_7_2 : Spec_pure_prop_15_conformal_dichotomy :=
  @HlsLean.Main.pure_prop_15_conformal_dichotomy

theorem check_theorem_6 : Spec_theorem_6_smooth_analytic_hessian :=
  @HlsLean.Main.theorem_6_smooth_analytic_hessian

theorem check_pure_theorem_6_contDiffOn_open : Spec_pure_theorem_6_contDiffOn_open :=
  @HlsLean.Main.pure_theorem_6_contDiffOn_open

theorem check_pure_theorem_6_unified_with_lieb_diagonal : Spec_pure_theorem_6_unified_with_lieb_diagonal :=
  @HlsLean.Main.pure_theorem_6_unified_with_lieb_diagonal

theorem check_pure_diagonal_hessian_exact : Spec_pure_diagonal_hessian_exact :=
  @HlsLean.Main.pure_diagonal_hessian_exact

theorem check_pure_prop_conformal_hessian_order : Spec_pure_prop_conformal_hessian_order :=
  @HlsLean.Main.pure_prop_conformal_hessian_order

theorem check_pure_prop_conformal_hessian_coefficients : Spec_pure_prop_conformal_hessian_coefficients :=
  @HlsLean.Main.pure_prop_conformal_hessian_coefficients

theorem check_pure_prop_conformal_hessian_four_squares : Spec_pure_prop_conformal_hessian_four_squares :=
  @HlsLean.Main.pure_prop_conformal_hessian_four_squares

theorem check_pure_prop_conformal_hessian_diag_curv : Spec_pure_prop_conformal_hessian_diag_curv :=
  @HlsLean.Main.pure_prop_conformal_hessian_diag_curv

theorem check_pure_prop_16_chord_variance_eq_trigamma : Spec_pure_prop_16_chord_variance_eq_trigamma :=
  @HlsLean.Main.pure_prop_16_chord_variance_eq_trigamma

theorem check_pure_prop_1_sym : Spec_pure_prop_1_sym :=
  @HlsLean.Main.pure_prop_1_sym

theorem check_pure_prop_1_unweighted_smooth_at_zero : Spec_pure_prop_1_unweighted_smooth_at_zero :=
  @HlsLean.Main.pure_prop_1_unweighted_smooth_at_zero

theorem check_pure_lem_1_rad_comp : Spec_pure_lem_1_rad_comp :=
  @HlsLean.Main.pure_lem_1_rad_comp

theorem check_pure_prop_2_tails_uniform : Spec_pure_prop_2_tails_uniform :=
  @HlsLean.Main.pure_prop_2_tails_uniform

theorem check_pure_prop3_spatial_smoothness : Spec_pure_prop3_spatial_smoothness :=
  @HlsLean.Main.pure_prop3_spatial_smoothness

theorem check_pure_prop_5_full_angular_spectrum : Spec_pure_prop_5_full_angular_spectrum :=
  @HlsLean.Main.pure_prop_5_full_angular_spectrum

theorem check_pure_lem_3_general_monotone_weights : Spec_pure_lem_3_general_monotone_weights :=
  @HlsLean.Main.pure_lem_3_general_monotone_weights

theorem check_pure_prop_7_morse_comp_full : Spec_pure_prop_7_morse_comp_full :=
  @HlsLean.Main.pure_prop_7_morse_comp_full

theorem check_pure_prop_8_chart : Spec_pure_prop_8_chart :=
  @HlsLean.Main.pure_prop_8_chart

theorem check_pure_rem_1_admissibility_necessity : Spec_pure_rem_1_admissibility_necessity :=
  @HlsLean.Main.pure_rem_1_admissibility_necessity

theorem check_pure_prop_10_sublinear_strip : Spec_pure_prop_10_sublinear_strip :=
  @HlsLean.Main.pure_prop_10_sublinear_strip

theorem check_pure_prop_11_bounded_idx : Spec_pure_prop_11_bounded_idx :=
  @HlsLean.Main.pure_prop_11_bounded_idx

theorem check_pure_lem_7_and_prop_12_local_const : Spec_pure_lem_7_and_prop_12_local_const :=
  @HlsLean.Main.pure_lem_7_and_prop_12_local_const

theorem check_pure_prop_13_nonradial_comp : Spec_pure_prop_13_nonradial_comp :=
  @HlsLean.Main.pure_prop_13_nonradial_comp

theorem check_pure_rem_2_dual_dist : Spec_pure_rem_2_dual_dist :=
  @HlsLean.Main.pure_rem_2_dual_dist

theorem check_prop_A_1 : Spec_pure_prop_17_app_tp2 :=
  @HlsLean.Main.pure_prop_17_app_tp2

theorem check_remark_1_1 : Spec_remark_1_admissibility :=
  @HlsLean.Main.remark_1_admissibility

theorem check_nonvacuity_all_regimes : Spec_nonvacuity_all_regimes :=
  @HlsLean.Main.nonvacuity_all_regimes

/-! ### Kernel checks and complete coverage of the public inventory -/

section KernelCheck

open Lean Elab Command

private def expectedCount : Nat := 85

private def pairs : Array (Name × Name) := #[
  (`HlsLean.SpecCheck.Spec_theorem_0_bound_and_existence, `HlsLean.Main.theorem_0_bound_and_existence),
  (`HlsLean.SpecCheck.Spec_theorem_1_global_uniqueness_all_orders, `HlsLean.Main.theorem_1_global_uniqueness_all_orders),
  (`HlsLean.SpecCheck.Spec_pure_theorem_1_exact_biimplication, `HlsLean.Main.pure_theorem_1_exact_biimplication),
  (`HlsLean.SpecCheck.Spec_theorem_2i_full_spectrum_and_kernel, `HlsLean.Main.theorem_2i_full_spectrum_and_kernel),
  (`HlsLean.SpecCheck.Spec_pure_endpoint_mass_identity, `HlsLean.Main.pure_endpoint_mass_identity),
  (`HlsLean.SpecCheck.Spec_pure_endpoint_both_edges, `HlsLean.Main.pure_endpoint_both_edges),
  (`HlsLean.SpecCheck.Spec_theorem_3i_classification, `HlsLean.Main.theorem_3i_classification),
  (`HlsLean.SpecCheck.Spec_theorem_3ii_strip_and_compactness, `HlsLean.Main.theorem_3ii_strip_and_compactness),
  (`HlsLean.SpecCheck.Spec_pure_theorem_3ii_strong_varying_Lp, `HlsLean.Main.pure_theorem_3ii_strong_varying_Lp),
  (`HlsLean.SpecCheck.Spec_theorem_3iii_lane_emden, `HlsLean.Main.theorem_3iii_lane_emden),
  (`HlsLean.SpecCheck.Spec_theorem_4_global_two_slot_all_orders, `HlsLean.Main.theorem_4_global_two_slot_all_orders),
  (`HlsLean.SpecCheck.Spec_theorem_4_power_sharpness_all_orders, `HlsLean.Main.theorem_4_power_sharpness_all_orders),
  (`HlsLean.SpecCheck.Spec_theorem_4_exact_local_constant, `HlsLean.Main.theorem_4_exact_local_constant),
  (`HlsLean.SpecCheck.Spec_pure_lieb_diagonal_n4_alpha3_funk_hecke, `HlsLean.Main.pure_lieb_diagonal_n4_alpha3_funk_hecke),
  (`HlsLean.SpecCheck.Spec_theorem_4_mazur_exponent_two, `HlsLean.Main.theorem_4_mazur_exponent_two),
  (`HlsLean.SpecCheck.Spec_theorem_4_dual_unit_mazur, `HlsLean.Main.theorem_4_dual_unit_mazur),
  (`HlsLean.SpecCheck.Spec_theorem_4_mixed_quadratic, `HlsLean.Main.theorem_4_mixed_quadratic),
  (`HlsLean.SpecCheck.Spec_theorem_4_dual_map, `HlsLean.Main.theorem_4_dual_map),
  (`HlsLean.SpecCheck.Spec_pure_rem_2_dual_mixed_bound, `HlsLean.Main.pure_rem_2_dual_mixed_bound),
  (`HlsLean.SpecCheck.Spec_pure_section6_fixed_phase_product, `HlsLean.Main.pure_section6_fixed_phase_product),
  (`HlsLean.SpecCheck.Spec_pure_section6_fixed_sign_product, `HlsLean.Main.pure_section6_fixed_sign_product),
  (`HlsLean.SpecCheck.Spec_pure_section6_dual_mixed_and_fixed_phase, `HlsLean.Main.pure_section6_dual_mixed_and_fixed_phase),
  (`HlsLean.SpecCheck.Spec_theorem_5_global_slope, `HlsLean.Main.theorem_5_global_slope),
  (`HlsLean.SpecCheck.Spec_theorem_5_local_slope, `HlsLean.Main.theorem_5_local_slope),
  (`HlsLean.SpecCheck.Spec_theorem_5_angular_rate, `HlsLean.Main.theorem_5_angular_rate),
  (`HlsLean.SpecCheck.Spec_theorem_5_conformal_dichotomy_physical, `HlsLean.Main.theorem_5_conformal_dichotomy_physical),
  (`HlsLean.SpecCheck.Spec_theorem_5_physical_limits, `HlsLean.Main.theorem_5_physical_limits),
  (`HlsLean.SpecCheck.Spec_pure_conformal_reduction_exact, `HlsLean.Main.pure_conformal_reduction_exact),
  (`HlsLean.SpecCheck.Spec_pure_conformal_optimizer, `HlsLean.Main.pure_conformal_optimizer),
  (`HlsLean.SpecCheck.Spec_theorem_5_small_weight_bounds, `HlsLean.Main.theorem_5_small_weight_bounds),
  (`HlsLean.SpecCheck.Spec_I_m_eq, `HlsLean.Main.I_m_eq),
  (`HlsLean.SpecCheck.Spec_I_w_eq, `HlsLean.Main.I_w_eq),
  (`HlsLean.SpecCheck.Spec_N_slot_eq, `HlsLean.Main.N_slot_eq),
  (`HlsLean.SpecCheck.Spec_N_eq, `HlsLean.Main.N_eq),
  (`HlsLean.SpecCheck.Spec_ℓ_thm5_eq, `HlsLean.Main.ℓ_thm5_eq),
  (`HlsLean.SpecCheck.Spec_centered_mass, `HlsLean.Main.centered_mass),
  (`HlsLean.SpecCheck.Spec_D_sq_mazur, `HlsLean.Main.D_sq_mazur),
  (`HlsLean.SpecCheck.Spec_firstSpace_eq, `HlsLean.Main.firstSpace_eq),
  (`HlsLean.SpecCheck.Spec_firstSpace_one, `HlsLean.Main.firstSpace_one),
  (`HlsLean.SpecCheck.Spec_C₁Norm_eq, `HlsLean.Main.C₁Norm_eq),
  (`HlsLean.SpecCheck.Spec_angular_norm_bounds, `HlsLean.Main.angular_norm_bounds),
  (`HlsLean.SpecCheck.Spec_ratioSet_eq, `HlsLean.Main.ratioSet_eq),
  (`HlsLean.SpecCheck.Spec_localRatio_eq, `HlsLean.Main.localRatio_eq),
  (`HlsLean.SpecCheck.Spec_nonnegative_distances, `HlsLean.Main.nonnegative_distances),
  (`HlsLean.SpecCheck.Spec_ratios_subset, `HlsLean.Main.ratios_subset),
  (`HlsLean.SpecCheck.Spec_c_bestReal_eq, `HlsLean.Main.c_bestReal_eq),
  (`HlsLean.SpecCheck.Spec_c_locReal_eq, `HlsLean.Main.c_locReal_eq),
  (`HlsLean.SpecCheck.Spec_c_bestComplex_eq, `HlsLean.Main.c_bestComplex_eq),
  (`HlsLean.SpecCheck.Spec_c_locComplex_eq, `HlsLean.Main.c_locComplex_eq),
  (`HlsLean.SpecCheck.Spec_ratioFamilies_forall, `HlsLean.Main.ratioFamilies_forall),
  (`HlsLean.SpecCheck.Spec_coefficient_limits_iff, `HlsLean.Main.coefficient_limits_iff),
  (`HlsLean.SpecCheck.Spec_small_weight_best_upper, `HlsLean.Main.small_weight_best_upper),
  (`HlsLean.SpecCheck.Spec_small_weight_best_isBigO, `HlsLean.Main.small_weight_best_isBigO),
  (`HlsLean.SpecCheck.Spec_translation_quotient_limit, `HlsLean.Main.translation_quotient_limit),
  (`HlsLean.SpecCheck.Spec_small_weight_dichotomy, `HlsLean.Main.small_weight_dichotomy),
  (`HlsLean.SpecCheck.Spec_conformal_quotient, `HlsLean.Main.conformal_quotient),
  (`HlsLean.SpecCheck.Spec_conformal_dichotomy, `HlsLean.Main.conformal_dichotomy),
  (`HlsLean.SpecCheck.Spec_pure_prop_15_conformal_dichotomy, `HlsLean.Main.pure_prop_15_conformal_dichotomy),
  (`HlsLean.SpecCheck.Spec_theorem_6_smooth_analytic_hessian, `HlsLean.Main.theorem_6_smooth_analytic_hessian),
  (`HlsLean.SpecCheck.Spec_pure_theorem_6_contDiffOn_open, `HlsLean.Main.pure_theorem_6_contDiffOn_open),
  (`HlsLean.SpecCheck.Spec_pure_theorem_6_unified_with_lieb_diagonal, `HlsLean.Main.pure_theorem_6_unified_with_lieb_diagonal),
  (`HlsLean.SpecCheck.Spec_pure_diagonal_hessian_exact, `HlsLean.Main.pure_diagonal_hessian_exact),
  (`HlsLean.SpecCheck.Spec_pure_prop_conformal_hessian_order, `HlsLean.Main.pure_prop_conformal_hessian_order),
  (`HlsLean.SpecCheck.Spec_pure_prop_conformal_hessian_coefficients, `HlsLean.Main.pure_prop_conformal_hessian_coefficients),
  (`HlsLean.SpecCheck.Spec_pure_prop_conformal_hessian_four_squares, `HlsLean.Main.pure_prop_conformal_hessian_four_squares),
  (`HlsLean.SpecCheck.Spec_pure_prop_conformal_hessian_diag_curv, `HlsLean.Main.pure_prop_conformal_hessian_diag_curv),
  (`HlsLean.SpecCheck.Spec_pure_prop_16_chord_variance_eq_trigamma, `HlsLean.Main.pure_prop_16_chord_variance_eq_trigamma),
  (`HlsLean.SpecCheck.Spec_pure_prop_1_sym, `HlsLean.Main.pure_prop_1_sym),
  (`HlsLean.SpecCheck.Spec_pure_prop_1_unweighted_smooth_at_zero, `HlsLean.Main.pure_prop_1_unweighted_smooth_at_zero),
  (`HlsLean.SpecCheck.Spec_pure_lem_1_rad_comp, `HlsLean.Main.pure_lem_1_rad_comp),
  (`HlsLean.SpecCheck.Spec_pure_prop_2_tails_uniform, `HlsLean.Main.pure_prop_2_tails_uniform),
  (`HlsLean.SpecCheck.Spec_pure_prop3_spatial_smoothness, `HlsLean.Main.pure_prop3_spatial_smoothness),
  (`HlsLean.SpecCheck.Spec_pure_prop_5_full_angular_spectrum, `HlsLean.Main.pure_prop_5_full_angular_spectrum),
  (`HlsLean.SpecCheck.Spec_pure_lem_3_general_monotone_weights, `HlsLean.Main.pure_lem_3_general_monotone_weights),
  (`HlsLean.SpecCheck.Spec_pure_prop_7_morse_comp_full, `HlsLean.Main.pure_prop_7_morse_comp_full),
  (`HlsLean.SpecCheck.Spec_pure_prop_8_chart, `HlsLean.Main.pure_prop_8_chart),
  (`HlsLean.SpecCheck.Spec_pure_rem_1_admissibility_necessity, `HlsLean.Main.pure_rem_1_admissibility_necessity),
  (`HlsLean.SpecCheck.Spec_pure_prop_10_sublinear_strip, `HlsLean.Main.pure_prop_10_sublinear_strip),
  (`HlsLean.SpecCheck.Spec_pure_prop_11_bounded_idx, `HlsLean.Main.pure_prop_11_bounded_idx),
  (`HlsLean.SpecCheck.Spec_pure_lem_7_and_prop_12_local_const, `HlsLean.Main.pure_lem_7_and_prop_12_local_const),
  (`HlsLean.SpecCheck.Spec_pure_prop_13_nonradial_comp, `HlsLean.Main.pure_prop_13_nonradial_comp),
  (`HlsLean.SpecCheck.Spec_pure_rem_2_dual_dist, `HlsLean.Main.pure_rem_2_dual_dist),
  (`HlsLean.SpecCheck.Spec_pure_prop_17_app_tp2, `HlsLean.Main.pure_prop_17_app_tp2),
  (`HlsLean.SpecCheck.Spec_remark_1_admissibility, `HlsLean.Main.remark_1_admissibility),
  (`HlsLean.SpecCheck.Spec_nonvacuity_all_regimes, `HlsLean.Main.nonvacuity_all_regimes)
]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_cmd do
  let env ← getEnv
  let specs := pairs.map Prod.fst
  let targets := pairs.map Prod.snd
  unless pairs.size == expectedCount do
    throwError "Expected {expectedCount} reference pairs, got {pairs.size}"
  unless specs.toList.Nodup do throwError "Duplicate reference name in SpecCheck"
  unless targets.toList.Nodup do throwError "Duplicate theorem name in SpecCheck"
  let some idx := env.getModuleIdx? `HlsLean.Main | throwError "Missing HlsLean.Main"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing HlsLean.Main data"
  let mut publicCount : Nat := 0
  for ci in data.constants do
    if ci.isTheorem && !isPrivateName ci.name && !ci.name.isInternal then
      unless targets.contains ci.name do
        throwError "Unpinned public theorem {ci.name}"
      publicCount := publicCount + 1
  unless publicCount == expectedCount do
    throwError "Expected {expectedCount} public theorems, got {publicCount}"
  let mut checked : Nat := 0
  for (specName, thmName) in pairs do
    let some (.defnInfo spec) := env.find? specName
      | throwError "Missing reference spec {specName}"
    let some (.thmInfo thm) := env.find? thmName
      | throwError "Missing theorem {thmName}"
    unless spec.levelParams == thm.levelParams do
      throwError "Universe parameter mismatch for {thmName}: {spec.levelParams} vs {thm.levelParams}"
    unless Kernel.isDefEqGuarded env {} spec.value thm.type do
      throwError "Kernel definitional type mismatch for {thmName} against {specName}"
    checked := checked + 1
  logInfo m!"PASS SpecCheck kernelIsDefEq checked={checked}/{expectedCount}"

end KernelCheck

end HlsLean.SpecCheck
