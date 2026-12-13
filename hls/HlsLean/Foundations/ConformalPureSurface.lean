import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.ConformalAndEndpointLimit

/-!
# Conformal reduction, the Lieb diagonal and the two endpoint limits

All five statements use the independent dictionary. The endpoint operators
are given by their action on test functions. Their approximation numbers
are indexed from zero, so index one gives the second singular value.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real HlsLean.PureBare
open scoped ENNReal ContDiff ZeroAtInfty NNReal

namespace HlsLean.ConformalPure

open PureBareCoreEquiv (toBare)

variable {n : ℕ}

/-- The normalized bubble has optimal length `√(1+h²)` and optimal reciprocal
scale `1/√(1+h²)`. The minimum occurs at a positive displacement exactly in
dimensions one and two. -/
theorem pure_conformal_reduction_exact (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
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
         ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t)) :=
  ConformalEndpoint.bare_conformal_reduction_exact hn v hv

/-- On the Lieb diagonal the two optimizer densities equal the normalized
bubble pointwise. The mass and sharp constant have explicit Gamma formulas. -/
theorem pure_conformal_optimizer (e : BareExponents n) (h : IsDiagonalLieb e) :
    let Z := ∫ x : EuclideanSpace ℝ (Fin n), ((1+‖x‖^2)^n)⁻¹
    let m := fun x : EuclideanSpace ℝ (Fin n) => Z⁻¹ * ((1+‖x‖^2)^n)⁻¹
    let f := fun x => Z ^ (-(1/e.p)) * liebBubble n e.α x
    e.a - e.β = e.lam/2 ∧ e.b - e.γ = e.lam/2 ∧
    e.p = 2*n/((n:ℝ)+e.α) ∧ e.q = e.p ∧
    Z = π ^ ((n:ℝ)/2) * Gamma ((n:ℝ)/2) / Gamma n ∧
    IsBareExtremal e f f ∧ (∀ x, f x ^ e.p = m x ∧ f x ^ e.q = m x) ∧
    (sharpSWConstant e).toReal =
      π ^ (((n:ℝ)-e.α)/2) * Gamma (e.α/2) / Gamma (((n:ℝ)+e.α)/2) *
        (Gamma n / Gamma ((n:ℝ)/2)) ^ (e.α/n) :=
  ConformalEndpoint.bare_conformal_optimizer (toBare e) h

/-- The logarithmic curvature on the open diagonal is a positive series
and equals one quarter of the variance of the logarithm under the beta law. -/
theorem pure_diagonal_hessian_exact (hn : 1 ≤ n) :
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
      0 < deriv (deriv L) a :=
  ConformalEndpoint.bare_diagonal_hessian_exact hn

set_option maxHeartbeats 2500000 in
/-- The subtracted equation forces mass one, regularity and the exact tail.
The projected compact operator is unique. Only the final implication uses
a bound on its norm. -/
theorem pure_endpoint_mass_identity {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (z : F 0 = 1) (p : ∀ x, 0 < F x)
    (a : ∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) (i : Integrable F)
    (eq : let l := (n:ℝ)-α
          let q := α/l
          let V := fun y => ∫ w, ‖y-w‖ ^ (-l) * F w
          let areaN := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ
          ∀ x, let g := fun y => (‖x-y‖ ^ (-l) - ‖y‖ ^ (-l)) * (V y)^q
               Integrable g ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, g y) :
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
      result (fun t : ℝ => F (exp t • v)) :=
  ConformalEndpoint.bare_endpoint_mass_identity ha ho F z p a i eq

set_option maxHeartbeats 5000000 in
/-- **2(ii).** The unique normalized, radially stable solution is strictly
decreasing in radius. Both edges converge to it locally uniformly and in L¹,
with the same limiting squared singular value below one. This includes the
uniform finite gap and the quadratic remainder on a transverse section. -/
theorem pure_endpoint_both_edges {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ)) :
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
      result f M (fun i => (E i).swap) G F) := by
  intro V H Y areaN lam q Ω lag K U pair sv rows action regular finiteData src W persists
    k ρ B μ η Op second A acts stable limit strictLocal conv result
  obtain ⟨⟨b, hb, bound⟩, countable, localMax, isolated, f, M, hM, unique, decreasing,
      stableUnique, physicalUnique, edges⟩ := ConformalEndpoint.bare_endpoint_both_edges ha ho
  refine ⟨⟨b, hb, fun e => bound (toBare e)⟩, countable, ?_, isolated, f, M, hM, unique,
    decreasing, stableUnique, physicalUnique, ?_⟩
  · intro g hg
    obtain ⟨w, l, h, δ, hl, lh, hh, h₂, hδ, transverse, attain, gap⟩ := localMax g hg
    exact ⟨w, l, h, δ, hl, lh, hh, h₂, hδ, transverse,
      fun E => attain (fun i => toBare (E i)), gap⟩
  · intro E F G opt order unweighted
    -- Swapping the slots commutes definitionally with transport.
    exact edges (fun i => toBare (E i)) F G opt order unweighted

end HlsLean.ConformalPure

/-! ## Verification of signatures and proof dependencies

Compare the entire elaborated type with its source up to a change of namespace.
Walk the union of the five type graphs, including bodies and generated fields
in the dictionary. At the library boundary continue through types only.
-/

open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let keys := #["conformal_reduction_exact", "conformal_optimizer", "diagonal_hessian_exact",
    "endpoint_mass_identity", "endpoint_both_edges"]
  let targets := keys.map fun k => Name.str `HlsLean.ConformalPure ("pure_" ++ k)
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.map₂ do
    if let .axiomInfo _ := ci then throwError "Local postulate {n}"
    if n.getPrefix == `HlsLean.ConformalPure && ci.isTheorem && !targets.contains n then
      throwError "Unlisted theorem {n}"
  let mut pending : Array Name := #[]
  for n in targets, key in keys do
    let src := Name.str `HlsLean.ConformalEndpoint ("bare_" ++ key)
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    unless env.constants.map₂.contains n do throwError "Nonlocal theorem {n}"
    let some (.thmInfo orig) := env.find? src | throwError "Missing source {src}"
    let expected := orig.type.replace fun
      | .const c us =>
        if (`HlsLean.Bare).isPrefixOf c then
          some (.const (c.replacePrefix `HlsLean.Bare `HlsLean.PureBare) us)
        else none
      | _ => none
    unless thm.type == expected do throwError "Signature mismatch between {n} and {src}"
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "Forbidden postulate {ax} in {n}"
    pending := pending ++ thm.type.getUsedConstants
    logInfo m!"{n}  type={hash thm.type}  {deps}"
  let mut seen : Std.HashSet Name := {}
  let mut pureCount : Nat := 0
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let some m := env.header.moduleNames[i.toNat]? | throwError "Missing module for {c}"
    let some ci := env.find? c | throwError "Unknown constant {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m then continue
    unless m == `HlsLean.PureBareDefinitions && (`HlsLean.PureBare).isPrefixOf (privateToUserName c) do
      throwError "Forbidden type dependency {c} from {m}"
    pureCount := pureCount + 1
    if let some body := ci.value? (allowOpaque := true) then
      pending := pending ++ body.getUsedConstants
    match ci with
    | .axiomInfo _ => throwError "Dictionary postulate {c}"
    | .inductInfo ind =>
      pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
      if isStructure env c then
        for field in getStructureFields env c do
          let some proj := getProjFnForField? env c field
            | throwError "Missing projection {c}.{field}"
          pending := pending.push proj
    | .ctorInfo ctor => pending := pending.push ctor.induct
    | .recInfo recInfo =>
      pending := pending ++ recInfo.all.toArray
      for rule in recInfo.rules do
        pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"PASS {targets.size} signatures, {seen.size} constants ({pureCount} PureBare), 0 type leaks, 0 local postulates."
