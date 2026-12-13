import HlsLean.BareDefinitions
import HlsLean.Foundations.BareBridge

/-!
# True HLS Power Sharpness Against the Full Extremizer Manifold (`HlsLean.PowerSharpness`)

This module proves genuine HLS exponent optimality of `max 2 p` and `max 2 q` for the
Bianchi–Egnell deficit `bianchiEgnellDeficit e f g` against the **full extremizer manifold
infimum** `powerDistanceAt e s t f g` (matching `paper/main.tex` §8.6 L2529–2538 and the
exact specification in `zulip_audit_hls_main_full.md` L383–404):

* For every `e : BareExponents n` with `IsLowOrder e` (`0 < α < n, α ≤ 2`, weighted OR
  unweighted, superlinear OR sublinear `min P Q < 1`), every `0 < s < max 2 e.p`, and every
  `c > 0`, there exist nonnegative unit functions `f, g` (`NonnegativeUnit e f g`) such that
  `bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g`.
* Symmetrically, for every `0 < s < max 2 e.q` and every `c > 0`, there exist `f, g` with
  `NonnegativeUnit e f g` and
  `bianchiEgnellDeficit e f g < c * powerDistanceAt e (max 2 e.p) s f g`.

## Proof Architecture (Complete Proof, Strictly Standard Axioms)
1. **Fixed second slot `g = G₀` & orbit separation (`orbit_G_separation`):**
   Using the canonical fiber extremizer `(F₀, G₀)` (`optimizerOfFields e.toGlobal x`) and
   global orbit uniqueness (`unconditional_physical_uniqueness_all`), every competing
   extremizer `(F, G)` lies in the normalized orbit `(lam, x₀)` of `(F₀, G₀)`. Whenever
   `|lam - 1| > 1/8` or `‖x₀‖ > 1/8`, the second slot alone satisfies `‖G₀ - G‖_q ≥ δ₀ > 0`
   (by absolute continuity of `G₀^q` for extreme scales/translations, plus Fatou's lemma and
   strict radial monotonicity on the compact intermediate shell).
2. **Case `p > 2` (`s < p = max 2 p`, shrinking hole):**
   Excise a small ball `H_k = ball (2 • e₀) (1 / (k + 2))` inside `{1 ≤ ‖x‖ ≤ 3}` and
   renormalize `f_k = (1 - μ_k)^(-1/p) F₀ 1_{H_kᶜ}`. By the Euler–Lagrange equation,
   `𝒟(f_k, G₀) = 1 - (1 - μ_k)^(1 - 1/p) ≤ μ_k`, while every nearby orbit profile `F` has a
   uniform lower bound `c₀ > 0` on `H_k`, forcing `‖f_k - F‖_p^s ≥ c₁ μ_k^(s / p) ≫ μ_k`.
3. **Case `1 < p ≤ 2` (`s < 2 = max 2 p`, high-frequency oscillating slabs):**
   Perturb `f = c_t F₀ (1 + t h_N)` where `h_N` alternates `+1` and `-a_N` across `2N` thin
   slabs inside a fixed compact box `Q ⊂ {1 ≤ ‖x‖ ≤ 3}` with exact zero weighted mean
   `∫ F₀^p h_N = 0`. The Euler–Lagrange equation cancels the linear term, giving
   `𝒟(f, G₀) = O(t²)` uniformly in `N`, while uniform Lipschitzness of all nearby orbit
   profiles `F` on `Q` forces `‖f - F‖_p ≥ c₂ t` once `1 / (2N) ≪ t`, hence
   `‖f - F‖_p^s ≥ c₂^s t^s ≫ t²`.
4. **Symmetry involution (`BareExponents.swap`):**
   Swapping `p ↔ q` and `β ↔ γ` yields `hls_power_sharpness_q` immediately from
   `hls_power_sharpness_p`.
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.Bare
open scoped ENNReal

namespace HlsLean.PowerSharpness

open HlsLean HlsLean.Global HlsLean.Unconditional HlsLean.BareBridge

/-! ## Section 1: Public Bare Definitions (`NonnegativeUnit` and `powerDistanceAt`) -/

/-- Nonnegative a.e.-measurable unit pair `(f, g) ∈ L^p(ℝⁿ) × L^q(ℝⁿ)` in pure Mathlib4 +
`HlsLean.Bare` terms. -/
def NonnegativeUnit {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEMeasurable f volume ∧ AEMeasurable g volume ∧
  (∀ᵐ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ g x) ∧
  eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1

/-- Infimal `(s, t)`-power `L^p × L^q` distance from `(f, g)` to the full bare extremizer
manifold `{ (F, G) | IsBareExtremal e F G }`. -/
def powerDistanceAt {n : ℕ} (e : BareExponents n) (s t : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ F G, IsBareExtremal e F G ∧ d =
    (eLpNorm (f - F) (ENNReal.ofReal e.p) volume).toReal ^ s +
    (eLpNorm (g - G) (ENNReal.ofReal e.q) volume).toReal ^ t}

/-! ## Section 2: Symmetry Involution `BareExponents.swap` (`p ↔ q, β ↔ γ`) -/

/-- Swap `(p, β)` and `(q, γ)` in `BareExponents n`. -/
def swapExponents {n : ℕ} (e : BareExponents n) : BareExponents n where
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
  hcrit := by rw [← e.hcrit]; ring

lemma isLowOrder_swap {n : ℕ} (e : BareExponents n) :
    IsLowOrder (swapExponents e) ↔ IsLowOrder e := Iff.rfl

lemma swKernel_swap {n : ℕ} (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    swKernel n α γ β x y = swKernel n α β γ y x := by
  unfold swKernel
  rw [norm_sub_rev]
  ring

lemma swKernelENNReal_swap {n : ℕ} (α β γ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    swKernelENNReal n α γ β x y = swKernelENNReal n α β γ y x := by
  unfold swKernelENNReal
  rw [← enorm_neg (x - y), neg_sub]
  ring

lemma swFunctionalENNReal_swap {n : ℕ} (α β γ : ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    swFunctionalENNReal n α γ β g f = swFunctionalENNReal n α β γ f g := by
  unfold swFunctionalENNReal
  have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g p.1 * f p.2 * swKernelENNReal n α γ β p.1 p.2) (volume.prod volume) := by
    have hk : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        swKernelENNReal n α γ β p.1 p.2) := by
      unfold swKernelENNReal
      exact (((measurable_fst.enorm.pow_const _).mul
        ((measurable_fst.sub measurable_snd).enorm.pow_const _)).mul
        (measurable_snd.enorm.pow_const _))
    exact ((hg.comp_fst.mul hf.comp_snd).mul hk.aemeasurable)
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [swKernelENNReal_swap]
  ring

lemma sharpSWConstant_swap {n : ℕ} (e : BareExponents n) :
    sharpSWConstant (swapExponents e) = sharpSWConstant e := by
  have hle : ∀ E : BareExponents n, sharpSWConstant (swapExponents E) ≤ sharpSWConstant E := by
    intro E
    unfold sharpSWConstant
    refine iSup_le fun g => iSup_le fun f => iSup_le fun hgm => iSup_le fun hfm =>
      iSup_le fun hgn => iSup_le fun hfn => iSup_le fun hgnorm => iSup_le fun hfnorm => ?_
    dsimp only [swapExponents] at hgnorm hfnorm ⊢
    rw [swFunctionalENNReal_swap E.α E.β E.γ
      (hfm.ennreal_ofReal.aemeasurable) (hgm.ennreal_ofReal.aemeasurable)]
    exact le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hfm (le_iSup_of_le hgm
      (le_iSup_of_le hfn (le_iSup_of_le hgn (le_iSup_of_le hfnorm (le_iSup_of_le hgnorm le_rfl)))))))
  exact le_antisymm (hle e) (by
    have hinv : swapExponents (swapExponents e) = e := by ext <;> rfl
    simpa only [hinv] using hle (swapExponents e))

lemma isBareExtremal_swap {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBareExtremal (swapExponents e) g f ↔ IsBareExtremal e f g := by
  unfold IsBareExtremal
  constructor
  · rintro ⟨hgm, hfm, hgn, hfn, hgnorm, hfnorm, hatt⟩
    refine ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, ?_⟩
    rw [← swFunctionalENNReal_swap e.α e.β e.γ
      (hfm.ennreal_ofReal) (hgm.ennreal_ofReal), ← sharpSWConstant_swap e]
    exact hatt
  · rintro ⟨hfm, hgm, hfn, hgn, hfnorm, hgnorm, hatt⟩
    refine ⟨hgm, hfm, hgn, hfn, hgnorm, hfnorm, ?_⟩
    rw [sharpSWConstant_swap e]
    dsimp only [swapExponents]
    rw [swFunctionalENNReal_swap e.α e.β e.γ
      (hfm.ennreal_ofReal) (hgm.ennreal_ofReal)]
    exact hatt

lemma nonnegativeUnit_swap {n : ℕ} (e : BareExponents n)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    NonnegativeUnit (swapExponents e) g f ↔ NonnegativeUnit e f g := by
  unfold NonnegativeUnit swapExponents
  tauto

lemma bianchiEgnellDeficit_swap {n : ℕ} (e : BareExponents n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.q) volume) :
    bianchiEgnellDeficit (swapExponents e) g f = bianchiEgnellDeficit e f g := by
  unfold bianchiEgnellDeficit
  rw [sharpSWConstant_swap e]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      g z.1 * f z.2 * swKernel n e.α e.γ e.β z.1 z.2) (volume.prod volume) :=
    ((BareBridge.bare_stein_weiss_bound_and_lieb_existence (swapExponents e)).2.1 g f hg hf).1
  have hfunc : swFunctional n e.α e.γ e.β g f = swFunctional n e.α e.β e.γ f g := by
    unfold swFunctional
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only
    rw [swKernel_swap]
    ring
  change 1 - |swFunctional n e.α e.γ e.β g f| / (sharpSWConstant e).toReal =
    1 - |swFunctional n e.α e.β e.γ f g| / (sharpSWConstant e).toReal
  rw [hfunc]

lemma powerDistanceAt_swap {n : ℕ} (e : BareExponents n) (s t : ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    powerDistanceAt (swapExponents e) t s g f = powerDistanceAt e s t f g := by
  unfold powerDistanceAt
  congr 1
  ext d
  constructor
  · rintro ⟨G, F, hGF, rfl⟩
    refine ⟨F, G, (isBareExtremal_swap e F G).mp hGF, ?_⟩
    rw [add_comm]; rfl
  · rintro ⟨F, G, hFG, rfl⟩
    refine ⟨G, F, (isBareExtremal_swap e F G).mpr hFG, ?_⟩
    rw [add_comm]; rfl

/-! ## Section 3: Elementary 1D Calculus Inequalities -/

/-- For `p > 1` and `u ∈ [0, 1]`, `1 - (1 - u)^(1 - 1/p) ≤ u`. -/
lemma one_sub_rpow_le {p u : ℝ} (hp : 1 < p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ (1 - 1 / p) ≤ u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ : 1 - 1 / p ≤ 1 := by
    have : 0 < 1 / p := div_pos one_pos hp0
    linarith
  have hge : 1 - u ≤ (1 - u) ^ (1 - 1 / p) := by
    by_cases h0 : 1 - u = 0
    · rw [h0, Real.zero_rpow (by
        have : 1 / p < 1 := (div_lt_one hp0).mpr hp
        linarith)]
    · have hpos : 0 < 1 - u := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      calc 1 - u = (1 - u) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - u) ^ (1 - 1 / p) := Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hθ
  linarith

/-- For `p > 1` and `A ≥ 0`, `1 - (1 + A)^(-1/p) ≤ A / p`. -/
lemma one_sub_inv_rpow_le {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) :
    1 - (1 + A) ^ (-(1 / p)) ≤ A / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1A : 1 ≤ 1 + A := by linarith
  have h1A_pos : 0 < 1 + A := by linarith
  -- First show `(1 + A)^(1/p) ≤ 1 + A / p` via derivative monotonicity on `[0, ∞)`
  have hbern : (1 + A) ^ (1 / p) ≤ 1 + A / p := by
    let φ : ℝ → ℝ := fun x => 1 + x / p - (1 + x) ^ (1 / p)
    have hderiv : ∀ x ∈ Icc (0 : ℝ) A,
        HasDerivAt φ (1 / p - (1 / p) * (1 + x) ^ (1 / p - 1)) x := fun x hx => by
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t / p) (1 / p) x :=
        ((hasDerivAt_id x).div_const p).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (1 / p)) ((1 / p) * (1 + x) ^ (1 / p - 1)) x := by
        have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
        have hr := hlin.rpow_const (p := 1 / p) (Or.inl hpos.ne')
        rwa [one_mul] at hr
      exact h1.sub h2
    have hmono : MonotoneOn φ (Icc 0 A) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hexp_le : 1 / p - 1 ≤ 0 := by
        have : 1 / p < 1 := (div_lt_one hp0).mpr hp
        linarith
      have hpow_le : (1 + x) ^ (1 / p - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx'.1]) hexp_le
      nlinarith [div_pos one_pos hp0]
    have h0 : φ 0 = 0 := by simp [φ]
    have hge : 0 ≤ φ A := by
      rw [← h0]
      exact hmono (left_mem_Icc.mpr hA) (right_mem_Icc.mpr hA) hA
    dsimp only [φ] at hge
    linarith
  have hpow_ge : 1 ≤ (1 + A) ^ (1 / p) := Real.one_le_rpow h1A (by positivity)
  have hpow_pos : 0 < (1 + A) ^ (1 / p) := zero_lt_one.trans_le hpow_ge
  rw [Real.rpow_neg h1A_pos.le]
  calc 1 - ((1 + A) ^ (1 / p))⁻¹
      = ((1 + A) ^ (1 / p) - 1) / (1 + A) ^ (1 / p) := by
        field_simp [hpow_pos.ne']
    _ ≤ (1 + A) ^ (1 / p) - 1 := div_le_self (by linarith) hpow_ge
    _ ≤ A / p := by linarith

/-- Elementary quadratic upper bound for `(1 + u)^p` on `[-1/2, 1/2]` for all `p > 1`. -/
lemma rpow_one_add_le_quad {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      (1 + u) ^ p ≤ 1 + p * u + C * u ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let K : ℝ := p * (p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))
  have hK_pos : 0 < K :=
    mul_pos (mul_pos hp0 hp1)
      (lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _))
  refine ⟨K / 2, half_pos hK_pos, fun u hu => ?_⟩
  let ψ : ℝ → ℝ := fun x => 1 + p * x + (K / 2) * x ^ 2 - (1 + x) ^ p
  let ψ' : ℝ → ℝ := fun x => p + K * x - p * (1 + x) ^ (p - 1)
  have hψ1 : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt ψ (ψ' x) x := fun x hx => by
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => 1 + p * t + (K / 2) * t ^ 2) (p + K * x) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 + p * t) p x := by
        have h := ((hasDerivAt_id x).const_mul p).const_add 1
        rwa [mul_one] at h
      have hb : HasDerivAt (fun t : ℝ => (K / 2) * t ^ 2) (K * x) x := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hcm := hsq.const_mul (K / 2)
        rwa [show (K / 2) * (2 * x) = K * x by ring] at hcm
      exact ha.add hb
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ p) (p * (1 + x) ^ (p - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hr := hlin.rpow_const (p := p) (Or.inl hpos.ne')
      rwa [one_mul] at hr
    exact h1.sub h2
  have hψ2 : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt ψ' (K - p * (p - 1) * (1 + x) ^ (p - 2)) x := fun x hx => by
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => p + K * t) K x := by
      have h := ((hasDerivAt_id x).const_mul K).const_add p
      rwa [mul_one] at h
    have h2 : HasDerivAt (fun t : ℝ => p * (1 + t) ^ (p - 1))
        (p * (p - 1) * (1 + x) ^ (p - 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hr := hlin.rpow_const (p := p - 1) (Or.inl hpos.ne')
      rw [show p - 1 - 1 = p - 2 by ring, one_mul] at hr
      have hcm := hr.const_mul p
      rwa [← mul_assoc] at hcm
    exact h1.sub h2
  have hψ'_mono : MonotoneOn ψ' (Icc (-(1 / 2)) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hψ2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hψ2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' := interior_subset hx
    rw [(hψ2 x hx').deriv]
    have hlo : (1 / 2 : ℝ) ≤ 1 + x := by linarith [hx'.1]
    have hhi : 1 + x ≤ (3 / 2 : ℝ) := by linarith [hx'.2]
    have hpow_le : (1 + x) ^ (p - 2) ≤ max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) := by
      rcases le_or_gt (p - 2) 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith) hhi hgt.le).trans (le_max_right _ _)
    have hmul : p * (p - 1) * (1 + x) ^ (p - 2) ≤ K :=
      mul_le_mul_of_nonneg_left hpow_le (mul_pos hp0 hp1).le
    linarith
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hnonneg : 0 ≤ ψ u := by
    rcases le_or_gt 0 u with hu_pos | hu_neg
    · have hmono : MonotoneOn ψ (Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun x hx => (hψ1 x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hψ1 x ⟨by linarith [(interior_subset hx).1], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hψ1 x ⟨by linarith [hx'.1], hx'.2⟩).deriv, ← hψ'0]
        exact hψ'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1
      rw [← hψ0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu_pos, hu.2⟩ hu_pos
    · have hanti : AntitoneOn ψ (Icc (-(1 / 2)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
          (fun x hx => (hψ1 x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hψ1 x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hx' := interior_subset hx
        rw [(hψ1 x ⟨hx'.1, by linarith [hx'.2]⟩).deriv, ← hψ'0]
        exact hψ'_mono ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by norm_num, by norm_num⟩ hx'.2
      rw [← hψ0]
      exact hanti ⟨hu.1, hu_neg.le⟩ ⟨by norm_num, le_rfl⟩ hu_neg.le
  dsimp only [ψ] at hnonneg
  linarith

/-- Elementary `L^p` convexity bound: for `p > 1` and `a, b ≥ 0`,
`2^(1 - p) * (a + b)^p ≤ a^p + b^p`. -/
lemma add_rpow_ge {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (1 - p) * (a + b) ^ p ≤ a ^ p + b ^ p := by
  have hconv : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
    have hc := (convexOn_rpow (by linarith : 1 ≤ p)).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
      show (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p = (a ^ p + b ^ p) / 2 by ring] at hc
    exact hc
  rw [Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul : (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    have h2 : (a + b) ^ p ≤ (a ^ p + b ^ p) / 2 * (2 : ℝ) ^ p := (div_le_iff₀ h2p).mp hconv
    have hpow : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    calc (a + b) ^ p ≤ (a ^ p + b ^ p) / 2 * (2 : ℝ) ^ p := h2
      _ = (2 : ℝ) ^ p / 2 * (a ^ p + b ^ p) := by ring
      _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]
  have hcan : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add two_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  calc (2 : ℝ) ^ (1 - p) * (a + b) ^ p
      ≤ (2 : ℝ) ^ (1 - p) * ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p)) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos two_pos _).le
    _ = ((2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by ring
    _ = a ^ p + b ^ p := by rw [hcan, one_mul]

/-! ## Section 4: Canonical Fiber Extremizer — Strict Monotonicity, Uniform Lipschitzness, & Euler–Lagrange -/

/-- Exact canonical fiber extremizer `(F₀, G₀)` for any `e : BareExponents n` with `IsLowOrder e`,
carrying orbit uniqueness, strict positivity, continuity off `0`, `RadialStrict`, uniform bounds
and Lipschitz constant on `{1/2 ≤ ‖y‖ ≤ 4}`, and the Euler–Lagrange pairing identity. -/
private structure CanonicalExtremizer {n : ℕ} (e : BareExponents n) where
  F₀ : Space n → ℝ
  G₀ : Space n → ℝ
  ext₀ : IsBareExtremal e F₀ G₀
  global_ext₀ : e.toGlobal.extremal (F₀, G₀)
  orb : ∀ F G, IsBareExtremal e F G → SameNormalizedOrbit e F₀ G₀ F G
  F₀_nn : ∀ y, 0 ≤ F₀ y
  G₀_nn : ∀ y, 0 ≤ G₀ y
  F₀_reg : MovingPlanes.Regular F₀
  G₀_reg : MovingPlanes.Regular G₀
  F₀_rad : MovingPlanes.RadialStrict F₀
  G₀_rad : MovingPlanes.RadialStrict G₀
  m₀ : ℝ
  M₀ : ℝ
  hm₀_pos : 0 < m₀
  hF₀_lo : ∀ y : Space n, (1 / 2 : ℝ) ≤ ‖y‖ → ‖y‖ ≤ 4 → m₀ ≤ F₀ y
  hF₀_hi : ∀ y : Space n, (1 / 2 : ℝ) ≤ ‖y‖ → ‖y‖ ≤ 4 → F₀ y ≤ M₀
  L_rad : ℝ
  hL_nn : 0 ≤ L_rad
  hF₀_lip : ∀ y₁ y₂ : Space n,
    (1 / 2 : ℝ) ≤ ‖y₁‖ → ‖y₁‖ ≤ 4 → (1 / 2 : ℝ) ≤ ‖y₂‖ → ‖y₂‖ ≤ 4 →
    |F₀ y₁ - F₀ y₂| ≤ L_rad * ‖y₁ - y₂‖
  hEL : ∀ h : Space n → ℝ,
    swFunctional n e.α e.β e.γ h G₀ =
      (sharpSWConstant e).toReal * ∫ y, h y * F₀ y ^ (e.p - 1)

private lemma build_canonicalExtremizer {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    Nonempty (CanonicalExtremizer e) := by
  let E := e.toGlobal
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  -- Pick canonical fiber extremizer `x` with orbit uniqueness!
  obtain ⟨x, hx_fib, hext_x, horb_all⟩ :
      ∃ x ∈ TailsAndChart.fiber (cylOfExponents E),
        E.extremal (optimizerOfFields E x) ∧
        ∀ f, E.extremal f → E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) (optimizerOfFields E x) f := by
    rcases (add_nonneg E.admissible.left E.admissible.right).eq_or_lt with h0 | hw
    · have hβ : E.β = 0 := by linarith [E.admissible.left, E.admissible.right]
      have hγ : E.γ = 0 := by linarith [E.admissible.left, E.admissible.right]
      have hcen : UnweightedCentering E := fun hu =>
        EdgeExtraction.CenterProof.unweighted_centering E hβ hγ hu
      obtain ⟨x, _, _, hext, _, _, _, horb⟩ :=
        Unconditional.physical_uniqueness_of_centering E ho hβ hγ hcen
      obtain ⟨_, x', _, hopt, _, _⟩ := Unconditional.unconditional_global_hls_uniqueness E ho 1
      have hx'_opt : x' ∈ (unconditionalPath E ho).opt 1 := by rw [hopt]; exact mem_singleton x'
      have hx'_fib : x' ∈ TailsAndChart.fiber (cylOfExponents E) := by
        have h1 : x' ∈ TailsAndChart.fiber (cylOfExponents (pathExponents E 1)) := by
          rw [cylOfExponents_pathExponents E 1]; exact (unconditionalPath E ho).euler 1 hx'_opt
        rwa [pathExponents_one E] at h1
      have hext' : E.extremal (optimizerOfFields E x') := by
        have h2 : (pathExponents E 1).extremal (optimizerOfFields (pathExponents E 1) x') := hx'_opt.2
        simpa only [pathExponents_one E] using h2
      have horb_x_x' := horb (optimizerOfFields E x') hext'
      exact ⟨x', hx'_fib, hext', fun f hf =>
        BareBridge.orbit_trans E (BareBridge.orbit_symm E horb_x_x') (horb f hf)⟩
    · obtain ⟨x, _, _, hext, _, _, _, horb⟩ :=
        Unconditional.unconditional_weighted_physical_uniqueness E ho hw
      obtain ⟨_, x', _, hopt, _, _⟩ := Unconditional.unconditional_global_hls_uniqueness E ho 1
      have hx'_opt : x' ∈ (unconditionalPath E ho).opt 1 := by rw [hopt]; exact mem_singleton x'
      have hx'_fib : x' ∈ TailsAndChart.fiber (cylOfExponents E) := by
        have h1 : x' ∈ TailsAndChart.fiber (cylOfExponents (pathExponents E 1)) := by
          rw [cylOfExponents_pathExponents E 1]; exact (unconditionalPath E ho).euler 1 hx'_opt
        rwa [pathExponents_one E] at h1
      have hext' : E.extremal (optimizerOfFields E x') := by
        have h2 : (pathExponents E 1).extremal (optimizerOfFields (pathExponents E 1) x') := hx'_opt.2
        simpa only [pathExponents_one E] using h2
      have horb_x_x' := horb (optimizerOfFields E x') hext'
      exact ⟨x', hx'_fib, hext', fun f hf =>
        BareBridge.orbit_trans E (BareBridge.orbit_symm E horb_x_x') (horb f hf)⟩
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
  refine ⟨⟨F₀, G₀, (isBareExtremal_iff_global_extremal e F₀ G₀).mpr hext_x, hext_x,
    fun F G hFG => (sameNormalizedOrbit_iff_global_orbit e F₀ G₀ F G).mpr
      (horb_all (F, G) ((isBareExtremal_iff_global_extremal e F G).mp hFG)),
    fun y => (hf_nn y).1, fun y => (hf_nn y).2, hF₀_reg, hG₀_reg, hF₀_rad, hG₀_rad,
    g_rad r_min, g_rad r_max, hg_pos r_min (by linarith [hr_min_mem.1]),
    fun y hlo hhi => by
      rw [hg_eq y (norm_pos_iff.mp (by linarith))]; exact hr_min ⟨hlo, hhi⟩,
    fun y hlo hhi => by
      rw [hg_eq y (norm_pos_iff.mp (by linarith))]; exact hr_max ⟨hlo, hhi⟩,
    L_rad, hL_nn, fun y₁ y₂ h1lo h1hi h2lo h2hi => by
      rw [hg_eq y₁ (norm_pos_iff.mp (by linarith)), hg_eq y₂ (norm_pos_iff.mp (by linarith))]
      exact (hg_lip ‖y₁‖ ⟨h1lo, h1hi⟩ ‖y₂‖ ⟨h2lo, h2hi⟩).trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y₁ y₂) hL_nn),
    fun h => by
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
      rw [integral_congr_ae hae, integral_const_mul]⟩⟩

/-! ## Section 5: Orbit Separation in the Fixed Second Slot `G₀` -/

/-- Exact scaling-and-translation change of variables in `lintegral` on `Space n`. -/
private lemma lintegral_comp_smul_sub {n : ℕ} (f : Space n → ℝ≥0∞) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : Space n) :
    ENNReal.ofReal (lam ^ (n : ℝ)) * ∫⁻ y : Space n, f (lam • (y - x₀)) = ∫⁻ w : Space n, f w := by
  have h1 : (∫⁻ y : Space n, f (lam • (y - x₀))) = ∫⁻ y : Space n, f (lam • y) :=
    lintegral_sub_right_eq_self (fun y => f (lam • y)) x₀
  have h2 : (∫⁻ y : Space n, f (lam • y)) =
      ENNReal.ofReal |(lam ^ Module.finrank ℝ (Space n))⁻¹| * ∫⁻ w : Space n, f w := by
    simpa only [zero_add] using
      Measure.lintegral_comp_add_smul (volume : Measure (Space n)) f 0 hlam.ne'
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [h1, h2, hdim, abs_of_pos (inv_pos.mpr (pow_pos hlam n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hlam _).le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_pos hlam n).ne', ENNReal.ofReal_one, one_mul]

/-- Any normalized orbit translate/dilate of a unit measurable `L^r` function lies in `L^r`. -/
private lemma memLp_orbit_elem {n : ℕ} {r : ℝ} (hr : 0 < r) {f : Space n → ℝ}
    (hf_meas : Measurable f) (hf_norm : (∫⁻ y : Space n, ‖f y‖ₑ ^ r) = 1)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Space n) :
    MemLp (fun y : Space n => lam ^ ((n : ℝ) / r) * f (lam • (y - x₀)))
      (ENNReal.ofReal r) volume := by
  have hr_ne : (ENNReal.ofReal r) ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : (ENNReal.ofReal r) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨((hf_meas.comp ((continuous_const_smul lam).measurable.comp
    (continuous_id.sub continuous_const).measurable)).const_mul _).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr_ne hr_top, ENNReal.toReal_ofReal hr.le]
  have hpow : ∀ y : Space n,
      ‖lam ^ ((n : ℝ) / r) * f (lam • (y - x₀))‖ₑ ^ r =
        ENNReal.ofReal (lam ^ (n : ℝ)) * ‖f (lam • (y - x₀))‖ₑ ^ r := fun y => by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      Real.enorm_eq_ofReal (Real.rpow_pos_of_pos hlam _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hlam _).le hr.le,
      ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hr.ne']
  simp_rw [hpow]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_smul_sub (fun w => ‖f w‖ₑ ^ r) hlam x₀, hf_norm, ENNReal.one_rpow]
  exact ENNReal.one_lt_top

/-- If `G₀` is regular, strictly radially decreasing, and in `L^q` with unit norm, then any
normalized orbit translate/dilate `G_{lam, x₀}` with `G_{lam, x₀} =ᵐ G₀` must have `lam = 1`
and `x₀ = 0`. -/
private lemma orbit_fixed_eq_one_zero {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q) {G₀ : Space n → ℝ}
    (hReg : MovingPlanes.Regular G₀) (hRad : MovingPlanes.RadialStrict G₀)
    (hmem : MemLp G₀ (ENNReal.ofReal q) volume)
    {lam : ℝ} (hlam : 0 < lam) {x₀ : Space n}
    (hae : (fun y => lam ^ ((n : ℝ) / q) * G₀ (lam • (y - x₀))) =ᵐ[volume] G₀) :
    lam = 1 ∧ x₀ = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  -- First prove `x₀ = 0` via `center_unique_of_radialStrict`!
  have hsym : ∀ᵐ y : Space n, G₀ (y + x₀) = G₀ (-y + x₀) := by
    have h1 := (measurePreserving_add_right volume x₀).quasiMeasurePreserving.ae_eq_comp hae
    have h2 := ((measurePreserving_add_right volume x₀).comp
      (Measure.measurePreserving_neg volume)).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [h1, h2] with y hy1 hy2
    have hnorm : ‖lam • y‖ = ‖lam • (-y)‖ := by rw [smul_neg, norm_neg]
    dsimp only [Function.comp_apply] at hy1 hy2
    rw [add_sub_cancel_right] at hy1 hy2
    rw [← hy1, ← hy2, hRad.1 hnorm]
  have hx0 : x₀ = 0 := by
    have hae0 : (fun y : Space n => G₀ (y + 0)) =ᵐ[volume] G₀ := by simp
    exact Unconditional.center_unique_of_radialStrict hae0 hReg hRad hsym
  subst hx0
  refine ⟨?_, rfl⟩
  -- Now prove `lam = 1` by comparing `∫_{ball 0 1} G₀^q` with `∫_{ball 0 lam} G₀^q`!
  have hint : Integrable (fun y : Space n => G₀ y ^ q) volume := by
    have h := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h
    refine h.congr ?_
    filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    rw [Real.norm_of_nonneg (hReg.pos y hy).le]
  have hball_eq : (∫ y in Metric.ball (0 : Space n) 1, G₀ y ^ q) =
      ∫ y in Metric.ball (0 : Space n) lam, G₀ y ^ q := by
    have hsub : (∫ y in Metric.ball (0 : Space n) 1, G₀ y ^ q) =
        ∫ y in Metric.ball (0 : Space n) 1,
          lam ^ (n : ℝ) * G₀ (lam • y) ^ q := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hae, volume.ae_ne (0 : Space n)] with y hy hne _
      rw [sub_zero] at hy
      have hG_nn : 0 ≤ G₀ (lam • y) := (hReg.pos _ (smul_ne_zero hlam.ne' hne)).le
      rw [← hy, Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hG_nn,
        ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hq0.ne']
    rw [hsub, integral_const_mul]
    have hpre : Metric.ball (0 : Space n) 1 = (fun y : Space n => lam • y) ⁻¹' Metric.ball (0 : Space n) lam := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.le]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [hpre, ← integral_indicator measurableSet_ball, ← integral_indicator (measurableSet_ball.preimage (continuous_const_smul lam).measurable)]
    have hind : (fun y : Space n => ( (fun z : Space n => lam • z) ⁻¹' Metric.ball (0 : Space n) lam ).indicator
        (fun z => G₀ (lam • z) ^ q) y) =
        fun y => (Metric.ball (0 : Space n) lam).indicator (fun z => G₀ z ^ q) (lam • y) := by
      ext y; by_cases hy : lam • y ∈ Metric.ball (0 : Space n) lam <;> simp [hy]
    rw [hind, Measure.integral_comp_smul_of_nonneg (hR := hlam.le) volume
      ((Metric.ball (0 : Space n) lam).indicator (fun z => G₀ z ^ q)) lam]
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    rw [hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hlam n).ne', one_mul]
  have hshell_pos : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      0 < ∫ y in Metric.ball (0 : Space n) r₂ \ Metric.ball (0 : Space n) r₁, G₀ y ^ q := by
    intro r₁ r₂ hr₁ hlt
    let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let B : Set (Space n) := Metric.ball (((r₁ + r₂) / 2) • e₀) ((r₂ - r₁) / 4)
    have hB_sub : B ⊆ Metric.ball (0 : Space n) r₂ \ Metric.ball (0 : Space n) r₁ := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hc_norm : ‖((r₁ + r₂) / 2) • e₀‖ = (r₁ + r₂) / 2 := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith)]
      have hlo : ‖((r₁ + r₂) / 2) • e₀‖ - ‖y‖ ≤ ‖y - ((r₁ + r₂) / 2) • e₀‖ := by
        have := norm_sub_norm_le (((r₁ + r₂) / 2) • e₀) y
        rw [norm_sub_rev] at this; exact this
      have hhi : ‖y‖ - ‖((r₁ + r₂) / 2) • e₀‖ ≤ ‖y - ((r₁ + r₂) / 2) • e₀‖ :=
        norm_sub_norm_le y (((r₁ + r₂) / 2) • e₀)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]; linarith
      · rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith
    have hr₂_pos : 0 < r₂ := hr₁.trans hlt
    have hr₂e_ne : r₂ • e₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₂_pos.le]
      exact hr₂_pos.ne'
    have hG_r₂_pos : 0 < G₀ (r₂ • e₀) := hReg.pos _ hr₂e_ne
    have hvol_B : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by linarith)).ne' measure_ball_lt_top.ne
    have h1 : G₀ (r₂ • e₀) ^ q * (volume B).toReal ≤ ∫ y in B, G₀ y ^ q := by
      calc G₀ (r₂ • e₀) ^ q * (volume B).toReal
          = ∫ _y in B, G₀ (r₂ • e₀) ^ q := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ y in B, G₀ y ^ q :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hint.integrableOn measurableSet_ball fun y hy => by
                have hy_sh := hB_sub hy
                have hy_lt : ‖y‖ < ‖r₂ • e₀‖ := by
                  rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₂_pos.le]
                  exact Metric.mem_ball.mp hy_sh.1 |> fun h => by simpa [dist_zero_right] using h
                have hy_ne : y ≠ 0 := by
                  have hge : r₁ ≤ ‖y‖ := by
                    have hnot := hy_sh.2
                    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
                    exact hnot
                  exact norm_pos_iff.mp (hr₁.trans_le hge)
                exact Real.rpow_le_rpow hG_r₂_pos.le (hRad.2 y (r₂ • e₀) hy_ne hy_lt).le hq0.le
    have h2 : (∫ y in B, G₀ y ^ q) ≤
        ∫ y in Metric.ball (0 : Space n) r₂ \ Metric.ball (0 : Space n) r₁, G₀ y ^ q := by
      refine setIntegral_mono_set hint.integrableOn ?_ hB_sub.eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
      have hge : r₁ ≤ ‖y‖ := by
        have hnot := hy.2
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
        exact hnot
      exact Real.rpow_nonneg (hReg.pos y (norm_pos_iff.mp (hr₁.trans_le hge))).le _
    exact (mul_pos (Real.rpow_pos_of_pos hG_r₂_pos _) hvol_B).trans_le (h1.trans h2)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (∫ y in Metric.ball (0 : Space n) 1 \ Metric.ball (0 : Space n) lam, G₀ y ^ q) = 0 := by
      have h1 := setIntegral_union₀ (s := Metric.ball (0 : Space n) lam)
        (t := Metric.ball (0 : Space n) 1 \ Metric.ball (0 : Space n) lam)
        (disjoint_sdiff_self_right.aedisjoint)
        (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet
        hint.integrableOn hint.integrableOn
      rw [union_sdiff_cancel (Metric.ball_subset_ball hlt.le)] at h1
      linarith
    linarith [hshell_pos hlam hlt]
  · have hdiff : (∫ y in Metric.ball (0 : Space n) lam \ Metric.ball (0 : Space n) 1, G₀ y ^ q) = 0 := by
      have h1 := setIntegral_union₀ (s := Metric.ball (0 : Space n) 1)
        (t := Metric.ball (0 : Space n) lam \ Metric.ball (0 : Space n) 1)
        (disjoint_sdiff_self_right.aedisjoint)
        (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet
        hint.integrableOn hint.integrableOn
      rw [union_sdiff_cancel (Metric.ball_subset_ball hgt.le)] at h1
      linarith
    linarith [hshell_pos zero_lt_one hgt]

/-- Absolute continuity helper for a single `L^q` function: for any `ε > 0`, there is `v₀ > 0`
such that every measurable set `E` with `volume E ≤ ENNReal.ofReal v₀` has
`∫⁻ y in E, ‖G₀ y‖ₑ ^ q ≤ ENNReal.ofReal ε`. -/
private lemma exists_measure_lt_setLIntegral_lt {n : ℕ} {q : ℝ} (hq : 0 < q) {G₀ : Space n → ℝ}
    (hmeas : Measurable G₀) (hmem : MemLp G₀ (ENNReal.ofReal q) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ E : Set (Space n), MeasurableSet E →
      volume E ≤ ENNReal.ofReal v₀ →
      (∫⁻ y in E, ‖G₀ y‖ₑ ^ q) ≤ ENNReal.ofReal ε := by
  have hint : Integrable (fun y : Space n => ‖G₀ y‖ ^ q) volume := by
    have h := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq.le] at h
  have htend : Tendsto (fun M : ℕ => ∫ y : Space n,
      ({z : Space n | (M : ℝ) < ‖G₀ z‖ ^ q}).indicator (fun z => ‖G₀ z‖ ^ q) y) atTop (𝓝 0) := by
    have hzero : (∫ y : Space n, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖G₀ y‖ ^ q) (fun M => ?_) hint
      (fun M => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · exact hint.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const (hmeas.norm.pow_const q))
    · by_cases hy : y ∈ {z : Space n | (M : ℝ) < ‖G₀ z‖ ^ q}
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
    · obtain ⟨N, hN⟩ := exists_nat_gt (‖G₀ y‖ ^ q)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
      have hnot : y ∉ {z : Space n | (M : ℝ) < ‖G₀ z‖ ^ q} := by
        show ¬ (M : ℝ) < ‖G₀ y‖ ^ q
        have : (N : ℝ) ≤ M := Nat.cast_le.mpr hM
        linarith
      exact Set.indicator_of_notMem hnot _
  obtain ⟨M, hM_lt⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  let M' : ℝ := max (M : ℝ) 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨ε / (2 * M'), div_pos hε (by positivity), fun E hEm hEvol => ?_⟩
  let S : Set (Space n) := {z | (M : ℝ) < ‖G₀ z‖ ^ q}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (hmeas.norm.pow_const q)
  -- Split `E` into `E ∩ Sᶜ` (where `‖G₀‖^q ≤ M'`, integrated against `volume E`) and `S`!
  have hsplit : (∫⁻ y in E, ‖G₀ y‖ₑ ^ q) ≤
      (∫⁻ y in E ∩ Sᶜ, ENNReal.ofReal M') + ∫⁻ y in S, ‖G₀ y‖ₑ ^ q := by
    calc (∫⁻ y in E, ‖G₀ y‖ₑ ^ q)
        ≤ ∫⁻ y in (E ∩ Sᶜ) ∪ S, ‖G₀ y‖ₑ ^ q :=
          lintegral_mono_set (fun y hy => by by_cases h : y ∈ S; exact Or.inr h; exact Or.inl ⟨hy, h⟩)
      _ ≤ (∫⁻ y in E ∩ Sᶜ, ‖G₀ y‖ₑ ^ q) + ∫⁻ y in S, ‖G₀ y‖ₑ ^ q :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ y in E ∩ Sᶜ, ENNReal.ofReal M') + ∫⁻ y in S, ‖G₀ y‖ₑ ^ q := by
          refine add_le_add (setLIntegral_mono' (hEm.inter hSm.compl) fun y hy => ?_) le_rfl
          have hyS : ¬ (M : ℝ) < ‖G₀ y‖ ^ q := hy.2
          have hle : ‖G₀ y‖ ^ q ≤ M' := (not_lt.mp hyS).trans (le_max_left _ _)
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
          exact ENNReal.ofReal_le_ofReal hle
  have h1 : (∫⁻ y in E ∩ Sᶜ, ENNReal.ofReal M') ≤ ENNReal.ofReal (ε / 2) := by
    rw [setLIntegral_const]
    calc ENNReal.ofReal M' * volume (E ∩ Sᶜ)
        ≤ ENNReal.ofReal M' * volume E := by gcongr; exact inter_subset_left
      _ ≤ ENNReal.ofReal M' * ENNReal.ofReal (ε / (2 * M')) := by gcongr
      _ = ENNReal.ofReal (M' * (ε / (2 * M'))) := (ENNReal.ofReal_mul hM'_pos.le).symm
      _ = ENNReal.ofReal (ε / 2) := by congr 1; field_simp [hM'_pos.ne']
  have h2 : (∫⁻ y in S, ‖G₀ y‖ₑ ^ q) ≤ ENNReal.ofReal (ε / 2) := by
    have h_eq : (∫⁻ y in S, ‖G₀ y‖ₑ ^ q) =
        ENNReal.ofReal (∫ y, S.indicator (fun z => ‖G₀ z‖ ^ q) y) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint.indicator hSm)
        (ae_of_all _ fun y => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) y),
        ← lintegral_indicator hSm]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      · simp [hy]
    rw [h_eq]
    exact ENNReal.ofReal_le_ofReal hM_lt.le
  exact hsplit.trans ((add_le_add h1 h2).trans (by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

/-- **Uniform orbit separation in the fixed second slot `G₀`:**
there exists `δ₀ > 0` such that EVERY normalized orbit element `G_{lam, x₀}` with
`1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖` satisfies `δ₀ ≤ ‖G₀ - G_{lam, x₀}‖_{L^q}`. -/
private lemma orbit_G_separation {n : ℕ} (e : BareExponents n) (C : CanonicalExtremizer e) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (lam : ℝ) (x₀ : Space n), 0 < lam →
      (1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖) →
      δ₀ ≤ (eLpNorm (C.G₀ - fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
        (ENNReal.ofReal e.q) volume).toReal := by
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hq : 1 < e.q := e.hq
  have hq0 : 0 < e.q := zero_lt_one.trans hq
  have hq_ne : (ENNReal.ofReal e.q) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : (ENNReal.ofReal e.q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hG_mem : MemLp C.G₀ (ENNReal.ofReal e.q) volume :=
    ((unitPair_iff_eLpNorm_eq_one e C.F₀ C.G₀).mpr
      ⟨C.ext₀.1, C.ext₀.2.1, C.ext₀.2.2.2.2.1, C.ext₀.2.2.2.2.2.1⟩).2.1
  have hG_norm : (∫⁻ y : Space n, ‖C.G₀ y‖ₑ ^ e.q) = 1 := by
    have h1 := C.ext₀.2.2.2.2.2.1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne hq_top, ENNReal.toReal_ofReal hq0.le] at h1
    have h2 := congrArg (fun t : ℝ≥0∞ => t ^ e.q) h1
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h2
    exact h2
  -- Step 1: Choose `R₀ > 0` so `∫_{ball 0 R₀} G₀^q ≥ 7/8` (hence `∫_{(ball 0 R₀)ᶜ} G₀^q ≤ 1/8`).
  have hball_tend : Tendsto (fun k : ℕ => ∫⁻ y in Metric.ball (0 : Space n) (k : ℝ), ‖C.G₀ y‖ₑ ^ e.q)
      atTop (𝓝 1) := by
    have hmono_int : Monotone (fun k : ℕ => ∫⁻ y in Metric.ball (0 : Space n) (k : ℝ), ‖C.G₀ y‖ₑ ^ e.q) :=
      fun _ _ h => lintegral_mono_set (Metric.ball_subset_ball (Nat.cast_le.mpr h))
    have hsup_eq : (⨆ k : ℕ, ∫⁻ y in Metric.ball (0 : Space n) (k : ℝ), ‖C.G₀ y‖ₑ ^ e.q) = 1 := by
      simp_rw [← lintegral_indicator measurableSet_ball]
      rw [← lintegral_iSup (fun k => (C.G₀_reg.meas.enorm.pow_const e.q).indicator measurableSet_ball)
        (fun _ _ h y => Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball (Nat.cast_le.mpr h))
          (fun _ => zero_le) y)]
      have hpt : (fun y : Space n => ⨆ k : ℕ, (Metric.ball (0 : Space n) (k : ℝ)).indicator
          (fun z => ‖C.G₀ z‖ₑ ^ e.q) y) = fun y => ‖C.G₀ y‖ₑ ^ e.q := by
        ext y
        refine le_antisymm (iSup_le fun k => Set.indicator_le_self' (fun _ _ => zero_le) y) ?_
        obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
        refine le_iSup_of_le k ?_
        simp [Metric.mem_ball, hk]
      rw [hpt, hG_norm]
    rw [← hsup_eq]
    exact tendsto_atTop_iSup hmono_int
  obtain ⟨k₀, hk₀⟩ := (hball_tend.eventually (lt_mem_nhds (by norm_num : ENNReal.ofReal (7 / 8 : ℝ) < 1))).exists
  let R₀ : ℝ := max (k₀ : ℝ) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hball_ge : ENNReal.ofReal (7 / 8 : ℝ) ≤ ∫⁻ y in Metric.ball (0 : Space n) R₀, ‖C.G₀ y‖ₑ ^ e.q :=
    hk₀.le.trans (lintegral_mono_set (Metric.ball_subset_ball (le_max_left _ _)))
  have hcompl_le : (∫⁻ y in (Metric.ball (0 : Space n) R₀)ᶜ, ‖C.G₀ y‖ₑ ^ e.q) ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    have hadd : (∫⁻ y in Metric.ball (0 : Space n) R₀, ‖C.G₀ y‖ₑ ^ e.q) +
        (∫⁻ y in (Metric.ball (0 : Space n) R₀)ᶜ, ‖C.G₀ y‖ₑ ^ e.q) = 1 := by
      rw [← lintegral_union measurableSet_ball.compl disjoint_compl_right, union_compl_self,
        Measure.restrict_univ, hG_norm]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (7 / 8 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h1] at hadd
    have hfin : ENNReal.ofReal (7 / 8 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    by_contra hgt
    push Not at hgt
    have := ENNReal.add_lt_add_of_le_of_lt hfin hball_ge hgt
    exact (hadd.symm ▸ this).false
  -- Step 2: Absolute continuity constant `v₀ > 0` so `vol E ≤ v₀ → ∫_E G₀^q ≤ 1/8`.
  obtain ⟨v₀, hv₀_pos, hv₀⟩ := exists_measure_lt_setLIntegral_lt hq0 C.G₀_reg.meas hG_mem (by norm_num : (0 : ℝ) < 1 / 8)
  -- Step 3: Scale and translation cutoffs `lam_min`, `lam_max`, `R_max`.
  have hvol_R₀_pos : 0 < (volume (Metric.ball (0 : Space n) R₀)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR₀_pos).ne' measure_ball_lt_top.ne
  let lam_min : ℝ := min (1 / 2) ((v₀ / (volume (Metric.ball (0 : Space n) R₀)).toReal) ^ (1 / (n : ℝ)))
  let lam_max : ℝ := max 2 (((volume (Metric.ball (0 : Space n) R₀)).toReal / v₀) ^ (1 / (n : ℝ)))
  have hlam_min_pos : 0 < lam_min :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hv₀_pos hvol_R₀_pos) _)
  have hlam_max_pos : 0 < lam_max := lt_of_lt_of_le two_pos (le_max_left _ _)
  let R_max : ℝ := R₀ + R₀ / lam_min + 1
  have hR_max_pos : 0 < R_max := by positivity
  -- Helper: scaling a ball integral for `G_{lam, x₀}`.
  have hshift_ball : ∀ (lam : ℝ) (x₀ y₀ : Space n) (r : ℝ), 0 < lam →
      (∫⁻ y in Metric.ball y₀ r, ‖lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀))‖ₑ ^ e.q) =
        ∫⁻ w in Metric.ball (lam • (y₀ - x₀)) (lam * r), ‖C.G₀ w‖ₑ ^ e.q := by
    intro lam x₀ y₀ r hlam
    have hpre : Metric.ball y₀ r =
        (fun y : Space n => lam • (y - x₀)) ⁻¹' Metric.ball (lam • (y₀ - x₀)) (lam * r) := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm]
      have hsub : lam • (y - x₀) - lam • (y₀ - x₀) = lam • (y - y₀) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg hlam.le]
      exact ⟨fun h => mul_lt_mul_of_pos_left h hlam, fun h => lt_of_mul_lt_mul_left h hlam.le⟩
    have hpow : ∀ y : Space n,
        ‖lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀))‖ₑ ^ e.q =
          ENNReal.ofReal (lam ^ (n : ℝ)) * ‖C.G₀ (lam • (y - x₀))‖ₑ ^ e.q := fun y => by
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        Real.enorm_eq_ofReal (Real.rpow_pos_of_pos hlam _).le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hlam _).le hq0.le,
        ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hq0.ne']
    simp_rw [hpow]
    have hpre_m : MeasurableSet ((fun y : Space n => lam • (y - x₀)) ⁻¹'
        Metric.ball (lam • (y₀ - x₀)) (lam * r)) :=
      measurableSet_ball.preimage ((continuous_const_smul lam).comp (continuous_id.sub continuous_const)).measurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hpre,
      ← lintegral_indicator hpre_m, ← lintegral_indicator measurableSet_ball]
    have hind : (fun y : Space n =>
        ((fun z : Space n => lam • (z - x₀)) ⁻¹' Metric.ball (lam • (y₀ - x₀)) (lam * r)).indicator
          (fun z => ‖C.G₀ (lam • (z - x₀))‖ₑ ^ e.q) y) =
        fun y => (Metric.ball (lam • (y₀ - x₀)) (lam * r)).indicator (fun w => ‖C.G₀ w‖ₑ ^ e.q) (lam • (y - x₀)) := by
      ext y; by_cases hy : lam • (y - x₀) ∈ Metric.ball (lam • (y₀ - x₀)) (lam * r) <;> simp [hy]
    rw [hind]
    exact lintegral_comp_smul_sub
      ((Metric.ball (lam • (y₀ - x₀)) (lam * r)).indicator (fun w => ‖C.G₀ w‖ₑ ^ e.q)) hlam x₀
  -- Helper: from `∫_E f^q ≥ 7/8` and `∫_E g^q ≤ 1/8` (or swapped), get `‖f - g‖_q ≥ (7/8)^(1/q) - (1/8)^(1/q)`.
  set δ_inf : ℝ := (7 / 8 : ℝ) ^ (1 / e.q) - (1 / 8 : ℝ) ^ (1 / e.q)
  have hδ_inf_pos : 0 < δ_inf :=
    sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) (div_pos one_pos hq0))
  have htri_ball : ∀ (g : Space n → ℝ) (E : Set (Space n)), MeasurableSet E →
      ((ENNReal.ofReal (7 / 8) ≤ ∫⁻ y in E, ‖C.G₀ y‖ₑ ^ e.q ∧
        (∫⁻ y in E, ‖g y‖ₑ ^ e.q) ≤ ENNReal.ofReal (1 / 8)) ∨
       (ENNReal.ofReal (7 / 8) ≤ ∫⁻ y in E, ‖g y‖ₑ ^ e.q ∧
        (∫⁻ y in E, ‖C.G₀ y‖ₑ ^ e.q) ≤ ENNReal.ofReal (1 / 8))) →
      MemLp g (ENNReal.ofReal e.q) volume →
      δ_inf ≤ (eLpNorm (C.G₀ - g) (ENNReal.ofReal e.q) volume).toReal := by
    intro g E hEm hcase hg_mem
    have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal e.q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
    have hsub_le : eLpNorm (C.G₀ - g) (ENNReal.ofReal e.q) (volume.restrict E) ≤
        eLpNorm (C.G₀ - g) (ENNReal.ofReal e.q) volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have hfin_diff : eLpNorm (C.G₀ - g) (ENNReal.ofReal e.q) volume ≠ ⊤ :=
      (hG_mem.sub hg_mem).eLpNorm_lt_top.ne
    have hfin_G : eLpNorm C.G₀ (ENNReal.ofReal e.q) (volume.restrict E) ≠ ⊤ :=
      (hG_mem.restrict E).eLpNorm_lt_top.ne
    have hfin_g : eLpNorm g (ENNReal.ofReal e.q) (volume.restrict E) ≠ ⊤ :=
      (hg_mem.restrict E).eLpNorm_lt_top.ne
    have htoReal : ∀ f : Space n → ℝ,
        (eLpNorm f (ENNReal.ofReal e.q) (volume.restrict E)).toReal =
          ((∫⁻ y in E, ‖f y‖ₑ ^ e.q).toReal) ^ (1 / e.q) := fun f => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne hq_top, ENNReal.toReal_ofReal hq0.le,
        ENNReal.toReal_rpow]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht := eLpNorm_add_le ((hG_mem.sub hg_mem).restrict E).aestronglyMeasurable
        (hg_mem.restrict E).aestronglyMeasurable hq_ge1
      have hrew : (C.G₀ - g) + g = C.G₀ := sub_add_cancel _ _
      rw [hrew] at ht
      have htr := (ENNReal.toReal_le_toReal hfin_G (ENNReal.add_ne_top.mpr
        ⟨((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne, hfin_g⟩)).mpr ht
      rw [ENNReal.toReal_add ((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne hfin_g,
        htoReal C.G₀, htoReal g] at htr
      have hG_ge : (7 / 8 : ℝ) ^ (1 / e.q) ≤ ((∫⁻ y in E, ‖C.G₀ y‖ₑ ^ e.q).toReal) ^ (1 / e.q) := by
        refine Real.rpow_le_rpow (by norm_num) ?_ (div_pos one_pos hq0).le
        have hlt_top : (∫⁻ y in E, ‖C.G₀ y‖ₑ ^ e.q) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [Measure.restrict_univ, hG_norm]; exact ENNReal.one_ne_top)
            (lintegral_mono_set (subset_univ E))
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 8)] using
          (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hlt_top).mpr h1
      have hg_le : ((∫⁻ y in E, ‖g y‖ₑ ^ e.q).toReal) ^ (1 / e.q) ≤ (1 / 8 : ℝ) ^ (1 / e.q) := by
        refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (div_pos one_pos hq0).le
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] using
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) ENNReal.ofReal_ne_top).mpr h2
      have hmono := (ENNReal.toReal_le_toReal ((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne hfin_diff).mpr hsub_le
      linarith
    · have ht := eLpNorm_add_le ((hg_mem.sub hG_mem).restrict E).aestronglyMeasurable
        (hG_mem.restrict E).aestronglyMeasurable hq_ge1
      have hrew : (g - C.G₀) + C.G₀ = g := sub_add_cancel _ _
      rw [hrew] at ht
      have hneg : eLpNorm (g - C.G₀) (ENNReal.ofReal e.q) (volume.restrict E) =
          eLpNorm (C.G₀ - g) (ENNReal.ofReal e.q) (volume.restrict E) := by
        rw [← eLpNorm_neg, neg_sub]
      rw [hneg] at ht
      have htr := (ENNReal.toReal_le_toReal hfin_g (ENNReal.add_ne_top.mpr
        ⟨((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne, hfin_G⟩)).mpr ht
      rw [ENNReal.toReal_add ((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne hfin_G,
        htoReal C.G₀, htoReal g] at htr
      have hg_ge : (7 / 8 : ℝ) ^ (1 / e.q) ≤ ((∫⁻ y in E, ‖g y‖ₑ ^ e.q).toReal) ^ (1 / e.q) := by
        refine Real.rpow_le_rpow (by norm_num) ?_ (div_pos one_pos hq0).le
        have hlt_top : (∫⁻ y in E, ‖g y‖ₑ ^ e.q) ≠ ⊤ := by
          have := (hg_mem.restrict E).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne hq_top, ENNReal.toReal_ofReal hq0.le] at this
          exact ((ENNReal.rpow_lt_top_iff_of_pos (div_pos one_pos hq0)).mp this).ne
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 8)] using
          (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hlt_top).mpr h1
      have hG_le : ((∫⁻ y in E, ‖C.G₀ y‖ₑ ^ e.q).toReal) ^ (1 / e.q) ≤ (1 / 8 : ℝ) ^ (1 / e.q) := by
        refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (div_pos one_pos hq0).le
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] using
          (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) ENNReal.ofReal_ne_top).mpr h2
      have hmono := (ENNReal.toReal_le_toReal ((hG_mem.sub hg_mem).restrict E).eLpNorm_lt_top.ne hfin_diff).mpr hsub_le
      linarith
  -- Step 4: Compact shell `K_orb` lower bound via Fatou's lemma (`lintegral_liminf_le`)!
  let K_orb : Set (ℝ × Space n) :=
    (Icc lam_min lam_max ×ˢ Metric.closedBall (0 : Space n) R_max) ∩
      {p : ℝ × Space n | 1 / 8 ≤ |p.1 - 1| ∨ 1 / 8 ≤ ‖p.2‖}
  have hK_compact : IsCompact K_orb := by
    refine (isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R_max)).inter_right ?_
    exact (isClosed_le continuous_const ((continuous_fst.sub continuous_const).abs)).union
      (isClosed_le continuous_const continuous_snd.norm)
  have hK_sep : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ p ∈ K_orb,
      δ₁ ≤ (eLpNorm (C.G₀ - fun y => p.1 ^ ((n : ℝ) / e.q) * C.G₀ (p.1 • (y - p.2)))
        (ENNReal.ofReal e.q) volume).toReal := by
    by_contra hno
    push Not at hno
    have hbad : ∀ k : ℕ, ∃ p ∈ K_orb,
        (eLpNorm (C.G₀ - fun y => p.1 ^ ((n : ℝ) / e.q) * C.G₀ (p.1 • (y - p.2)))
          (ENNReal.ofReal e.q) volume).toReal < 1 / ((k : ℝ) + 1) :=
      fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose p hpK hp_lt using hbad
    obtain ⟨p_star, hp_star_mem, φ, hφ_mono, hp_tend⟩ := hK_compact.tendsto_subseq hpK
    have hlam_star : 0 < p_star.1 := hlam_min_pos.trans_le hp_star_mem.1.1.1
    have hlam_tend : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 p_star.1) :=
      continuous_fst.continuousAt.tendsto.comp hp_tend
    have hx_tend : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 p_star.2) :=
      continuous_snd.continuousAt.tendsto.comp hp_tend
    -- Pointwise convergence of `‖G₀ y - G_{lam_k, x_k} y‖ₑ ^ q` for all `y ≠ p_star.2`:
    have hpt : ∀ᵐ y : Space n,
        Tendsto (fun k => ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q)
          atTop (𝓝 (‖C.G₀ y - p_star.1 ^ ((n : ℝ) / e.q) *
            C.G₀ (p_star.1 • (y - p_star.2))‖ₑ ^ e.q)) := by
      filter_upwards [volume.ae_ne p_star.2] with y hy
      have harg_ne : p_star.1 • (y - p_star.2) ≠ 0 := smul_ne_zero hlam_star.ne' (sub_ne_zero.mpr hy)
      have harg_tend : Tendsto (fun k => (p (φ k)).1 • (y - (p (φ k)).2)) atTop
          (𝓝 (p_star.1 • (y - p_star.2))) :=
        hlam_tend.smul (tendsto_const_nhds.sub hx_tend)
      have hG_tend : Tendsto (fun k => C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))) atTop
          (𝓝 (C.G₀ (p_star.1 • (y - p_star.2)))) :=
        (C.G₀_reg.cont _ harg_ne).tendsto.comp harg_tend
      have hpow_tend : Tendsto (fun k => (p (φ k)).1 ^ ((n : ℝ) / e.q)) atTop
          (𝓝 (p_star.1 ^ ((n : ℝ) / e.q))) :=
        hlam_tend.rpow_const (Or.inl hlam_star.ne')
      have hdiff_tend := (tendsto_const_nhds (x := C.G₀ y)).sub (hpow_tend.mul hG_tend)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp (continuous_enorm.tendsto _ |>.comp hdiff_tend)
    -- `lintegral` along the subsequence tends to `0`!
    have hlint_tend : Tendsto (fun k => ∫⁻ y : Space n,
        ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) * C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q)
        atTop (𝓝 0) := by
      have hle_k : ∀ k : ℕ, (∫⁻ y : Space n,
          ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) * C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q) ≤
          ENNReal.ofReal ((1 / ((φ k : ℝ) + 1)) ^ e.q) := fun k => by
        have hlt := hp_lt (φ k)
        have hlam_k : 0 < (p (φ k)).1 := hlam_min_pos.trans_le (hpK (φ k)).1.1.1
        have hg_mem_k : MemLp (fun y => (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))) (ENNReal.ofReal e.q) volume :=
          memLp_orbit_elem hq0 C.G₀_reg.meas hG_norm hlam_k (p (φ k)).2
        have hfin : eLpNorm (C.G₀ - fun y => (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))) (ENNReal.ofReal e.q) volume ≠ ⊤ :=
          (hG_mem.sub hg_mem_k).eLpNorm_lt_top.ne
        have hle_enn : eLpNorm (C.G₀ - fun y => (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))) (ENNReal.ofReal e.q) volume ≤
            ENNReal.ofReal (1 / ((φ k : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal hlt.le
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne hq_top, ENNReal.toReal_ofReal hq0.le] at hle_enn
        have hpow_le := ENNReal.rpow_le_rpow hle_enn hq0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at hpow_le
        exact hpow_le
      have hzero_rhs : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / ((φ k : ℝ) + 1)) ^ e.q)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        simpa [Real.zero_rpow hq0.ne'] using h1.rpow_const (Or.inr hq0.le)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_rhs
        (fun _ => zero_le) hle_k
    -- Apply Fatou (`lintegral_liminf_le`)!
    have hmeas_k : ∀ k : ℕ, Measurable (fun y : Space n =>
        ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) * C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q) := fun k =>
      ((C.G₀_reg.meas.sub ((C.G₀_reg.meas.comp ((continuous_const_smul _).measurable.comp
        (continuous_id.sub continuous_const).measurable)).const_mul _)).enorm).pow_const e.q
    have hfatou : (∫⁻ y : Space n, ‖C.G₀ y - p_star.1 ^ ((n : ℝ) / e.q) *
        C.G₀ (p_star.1 • (y - p_star.2))‖ₑ ^ e.q) = 0 := by
      have h1 : (∫⁻ y : Space n, liminf (fun k => ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) *
          C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q) atTop) ≤
          liminf (fun k => ∫⁻ y : Space n, ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q) atTop :=
        lintegral_liminf_le hmeas_k
      have h2 : (∫⁻ y : Space n, ‖C.G₀ y - p_star.1 ^ ((n : ℝ) / e.q) *
          C.G₀ (p_star.1 • (y - p_star.2))‖ₑ ^ e.q) =
          ∫⁻ y : Space n, liminf (fun k => ‖C.G₀ y - (p (φ k)).1 ^ ((n : ℝ) / e.q) *
            C.G₀ ((p (φ k)).1 • (y - (p (φ k)).2))‖ₑ ^ e.q) atTop :=
        lintegral_congr_ae (hpt.mono fun y hy => hy.liminf_eq.symm)
      rw [h2]
      exact le_antisymm (h1.trans_eq hlint_tend.liminf_eq) zero_le
    have hae_eq : (fun y : Space n => p_star.1 ^ ((n : ℝ) / e.q) * C.G₀ (p_star.1 • (y - p_star.2))) =ᵐ[volume] C.G₀ := by
      have h0 := (lintegral_eq_zero_iff (
        ((C.G₀_reg.meas.sub ((C.G₀_reg.meas.comp ((continuous_const_smul _).measurable.comp
          (continuous_id.sub continuous_const).measurable)).const_mul _)).enorm).pow_const e.q)).mp hfatou
      filter_upwards [h0] with y hy
      dsimp only [Pi.zero_apply, Pi.sub_apply, Function.comp_apply] at hy
      have h_enorm : ‖C.G₀ y - p_star.1 ^ ((n : ℝ) / e.q) * C.G₀ (p_star.1 • (y - p_star.2))‖ₑ = 0 := by
        by_contra hne
        exact ((ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hq0.le).ne' hy).elim
      exact (sub_eq_zero.mp (enorm_eq_zero.mp h_enorm)).symm
    obtain ⟨hlam1, hx0⟩ := orbit_fixed_eq_one_zero hn hq C.G₀_reg C.G₀_rad hG_mem hlam_star hae_eq
    rcases hp_star_mem.2 with h1 | h2
    · rw [hlam1, sub_self, abs_zero] at h1; linarith
    · rw [hx0, norm_zero] at h2; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hK_sep
  -- Step 5: Combine Directions A, B, C, and D (`K_orb`)!
  refine ⟨min δ_inf δ₁, lt_min hδ_inf_pos hδ₁_pos, fun lam x₀ hlam hfar => ?_⟩
  have hg_mem : MemLp (fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
      (ENNReal.ofReal e.q) volume :=
    memLp_orbit_elem hq0 C.G₀_reg.meas hG_norm hlam x₀
  have hvol_ball : ∀ (y₀ : Space n) (r : ℝ), 0 < r →
      volume (Metric.ball y₀ r) = ENNReal.ofReal ((r / R₀) ^ n) * volume (Metric.ball (0 : Space n) R₀) := by
    intro y₀ r hr
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    rw [Measure.addHaar_ball volume y₀ hr.le, Measure.addHaar_ball volume (0 : Space n) hR₀_pos.le, hdim,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr.le hR₀_pos.le) n),
      div_pow, div_mul_cancel₀ _ (pow_pos hR₀_pos n).ne']
  by_cases hbig : lam_max < lam
  · -- Direction A: `lam > lam_max`, concentrate on `E = ball x₀ (R₀ / lam)`!
    refine (min_le_left _ _).trans (htri_ball _ (Metric.ball x₀ (R₀ / lam)) measurableSet_ball (Or.inr ⟨?_, ?_⟩) hg_mem)
    · rw [hshift_ball lam x₀ x₀ (R₀ / lam) hlam, sub_self, smul_zero, mul_div_cancel₀ _ hlam.ne']
      exact hball_ge
    · refine hv₀ _ measurableSet_ball ?_
      rw [hvol_ball x₀ (R₀ / lam) (div_pos hR₀_pos hlam),
        div_div_cancel_left' hR₀_pos.ne', ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlam_ge : ((volume (Metric.ball (0 : Space n) R₀)).toReal / v₀) ^ (1 / (n : ℝ)) ≤ lam :=
        (le_max_right _ _).trans hbig.le
      have hpow_le : (volume (Metric.ball (0 : Space n) R₀)).toReal / v₀ ≤ lam ^ n := by
        have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos (div_pos hvol_R₀_pos hv₀_pos) _).le hlam_ge (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (div_pos hvol_R₀_pos hv₀_pos).le,
          one_div_mul_cancel (show (n : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hn)),
          Real.rpow_one, Real.rpow_natCast] at h
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hlam n)]
      exact (div_le_iff₀ hv₀_pos).mp hpow_le |> fun h => by linarith
  · by_cases hsmall : lam < lam_min
    · -- Direction B: `lam < lam_min`, compare on `E = ball 0 R₀`!
      refine (min_le_left _ _).trans (htri_ball _ (Metric.ball 0 R₀) measurableSet_ball (Or.inl ⟨hball_ge, ?_⟩) hg_mem)
      rw [hshift_ball lam x₀ 0 R₀ hlam]
      refine hv₀ _ measurableSet_ball ?_
      rw [hvol_ball _ (lam * R₀) (mul_pos hlam hR₀_pos), mul_div_cancel_right₀ _ hR₀_pos.ne',
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hlam.le n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlam_le : lam ≤ (v₀ / (volume (Metric.ball (0 : Space n) R₀)).toReal) ^ (1 / (n : ℝ)) :=
        hsmall.le.trans (min_le_right _ _)
      have hpow_le : lam ^ n ≤ v₀ / (volume (Metric.ball (0 : Space n) R₀)).toReal := by
        have h := Real.rpow_le_rpow hlam.le hlam_le (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (div_pos hv₀_pos hvol_R₀_pos).le,
          one_div_mul_cancel (show (n : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hn)),
          Real.rpow_one, Real.rpow_natCast] at h
      exact (le_div_iff₀ hvol_R₀_pos).mp hpow_le
    · push Not at hbig hsmall
      by_cases hfar_x : R_max < ‖x₀‖
      · -- Direction C: `lam_min ≤ lam ≤ lam_max` and `‖x₀‖ > R_max`, compare on `E = ball 0 R₀`!
        refine (min_le_left _ _).trans (htri_ball _ (Metric.ball 0 R₀) measurableSet_ball (Or.inl ⟨hball_ge, ?_⟩) hg_mem)
        rw [hshift_ball lam x₀ 0 R₀ hlam]
        refine (lintegral_mono_set ?_).trans hcompl_le
        intro w hw
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero, mem_compl_iff, not_lt] at hw ⊢
        have h1 : ‖lam • (0 - x₀)‖ - ‖w‖ ≤ ‖w - lam • (0 - x₀)‖ := by
          have := norm_sub_norm_le (lam • (0 - x₀)) w
          rw [norm_sub_rev] at this; exact this
        have h2 : ‖lam • (0 - x₀)‖ = lam * ‖x₀‖ := by
          rw [zero_sub, smul_neg, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le]
        have h3 : R₀ + lam * R₀ ≤ lam * ‖x₀‖ := by
          have hdiv : R₀ / lam_min * lam_min = R₀ := div_mul_cancel₀ R₀ hlam_min_pos.ne'
          nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ R₀ / lam_min by positivity)]
        linarith
      · push Not at hfar_x
        -- Direction D: `(lam, x₀) ∈ K_orb`!
        refine (min_le_right _ _).trans (hδ₁ (lam, x₀) ⟨⟨⟨hsmall, hbig⟩, ?_⟩, ?_⟩)
        · simpa only [Metric.mem_closedBall, dist_zero_right] using hfar_x
        · rcases hfar with h1 | h2
          · exact Or.inl h1.le
          · exact Or.inr h2.le

/-! ## Section 6: Box & Slab Geometry and Main Proof of `hls_power_sharpness_p` -/

/-- Axis-aligned compact box `[a, b) × [-1/(2n), 1/(2n)]^{n-1}` inside `ℝⁿ` (`1 ≤ n`). -/
private def boxQ (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) : Set (Space n) :=
  {x : Space n | x.ofLp ⟨0, hn⟩ ∈ Ico a b ∧
    ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x.ofLp i ∈ Icc (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ)))}

private lemma boxQ_measurableSet (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    MeasurableSet (boxQ n hn a b) := by
  have h1 : MeasurableSet {x : Space n | x.ofLp ⟨0, hn⟩ ∈ Ico a b} :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, hn⟩).measurable
  have h2 : MeasurableSet {x : Space n | ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
      x.ofLp i ∈ Icc (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ)))} := by
    have heq : {x : Space n | ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
        x.ofLp i ∈ Icc (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ)))} =
        ⋂ i : Fin n, ⋂ (_ : i ≠ ⟨0, hn⟩),
          {x : Space n | x.ofLp i ∈ Icc (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ)))} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable
  exact h1.inter h2

private lemma boxQ_norm_bounds (n : ℕ) (hn : 1 ≤ n) {x : Space n} (hx : x ∈ boxQ n hn 1 2) :
    (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 := by
  have h0_le : (1 : ℝ) ≤ x.ofLp ⟨0, hn⟩ := hx.1.1
  have h0_hi : x.ofLp ⟨0, hn⟩ < 2 := hx.1.2
  constructor
  · exact h0_le.trans ((le_abs_self _).trans (PiLp.norm_apply_le x ⟨0, hn⟩))
  · have hsq : ‖x‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖x.ofLp i‖ ^ 2 ≤ if i = ⟨0, hn⟩ then (4 : ℝ) else 1 / (n : ℝ) := fun i => by
        rw [Real.norm_eq_abs, sq_abs]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp only [↓reduceIte]; nlinarith
        · simp only [hi, ↓reduceIte]
          have hbi := hx.2 i hi
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          have h1 : (x.ofLp i) ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
            have habs : |x.ofLp i| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr hbi
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          have h2 : (1 / (2 * (n : ℝ))) ^ 2 ≤ 1 / (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hn_pos]
            nlinarith
          exact h1.trans h2
      calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
          ≤ ∑ i : Fin n, if i = ⟨0, hn⟩ then (4 : ℝ) else 1 / (n : ℝ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ ≤ ∑ i : Fin n, ((if i = ⟨0, hn⟩ then (4 : ℝ) else 0) + 1 / (n : ℝ)) :=
            Finset.sum_le_sum fun i _ => by
              have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
              split_ifs <;> linarith
        _ = (∑ i : Fin n, if i = ⟨0, hn⟩ then (4 : ℝ) else 0) + ∑ _i : Fin n, (1 / (n : ℝ)) :=
            Finset.sum_add_distrib
        _ = 4 + (n : ℝ) * (1 / (n : ℝ)) := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = 5 := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
            field_simp [hn0]; ring
        _ ≤ 9 := by norm_num
    nlinarith [norm_nonneg x]

private lemma boxQ_volume_pos_and_lt_top (n : ℕ) (hn : 1 ≤ n) :
    0 < volume (boxQ n hn 1 2) ∧ volume (boxQ n hn 1 2) < ⊤ := by
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hsub_ball : Metric.ball ((3 / 2 : ℝ) • e₀) (1 / (4 * (n : ℝ))) ⊆ boxQ n hn 1 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcoord : ∀ i : Fin n, |x.ofLp i - ((3 / 2 : ℝ) • e₀).ofLp i| < 1 / (4 * (n : ℝ)) := fun i =>
      (PiLp.norm_apply_le (x - (3 / 2 : ℝ) • e₀) i).trans_lt hx
    refine ⟨?_, fun i hi => ?_⟩
    · have h0 := hcoord ⟨0, hn⟩
      have he0 : ((3 / 2 : ℝ) • e₀).ofLp ⟨0, hn⟩ = 3 / 2 := by simp [e₀]
      rw [he0, abs_lt] at h0
      have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have hi' := hcoord i
      have hei : ((3 / 2 : ℝ) • e₀).ofLp i = 0 := by simp [e₀, hi]
      rw [hei, sub_zero, abs_lt] at hi'
      have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hsub_closed : boxQ n hn 1 2 ⊆ Metric.closedBall (0 : Space n) 3 := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (boxQ_norm_bounds n hn hx).2
  exact ⟨(Metric.measure_ball_pos volume _ (by positivity)).trans_le (measure_mono hsub_ball),
    (measure_mono hsub_closed).trans_lt measure_closedBall_lt_top⟩

/-- Helper: nearby orbit parameters `|lam - 1| ≤ 1/8, ‖x₀‖ ≤ 1/8` map `{1 ≤ ‖y‖ ≤ 3}` into
`{1/2 ≤ ‖w‖ ≤ 4}`! -/
private lemma near_orbit_arg_bounds {n : ℕ} {lam : ℝ} {x₀ y : Space n}
    (hlam : |lam - 1| ≤ 1 / 8) (hx₀ : ‖x₀‖ ≤ 1 / 8) (h1 : 1 ≤ ‖y‖) (h3 : ‖y‖ ≤ 3) :
    (1 / 2 : ℝ) ≤ ‖lam • (y - x₀)‖ ∧ ‖lam • (y - x₀)‖ ≤ 4 := by
  have hlam_lo : (7 / 8 : ℝ) ≤ lam := by linarith [(abs_le.mp hlam).1]
  have hlam_hi : lam ≤ (9 / 8 : ℝ) := by linarith [(abs_le.mp hlam).2]
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  constructor
  · have hsub : ‖y‖ - ‖x₀‖ ≤ ‖y - x₀‖ := norm_sub_norm_le y x₀
    nlinarith
  · have hadd : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
    nlinarith

/-- Helper: lower bound `(eLpNorm h (.ofReal p) volume).toReal` from a set integral on `A`. -/
private lemma eLpNorm_toReal_ge_setIntegral {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (h : Space n → ℝ) (A : Set (Space n)) (val : ℝ)
    (hval : 0 ≤ val) (hh_mem : MemLp h (ENNReal.ofReal p) volume)
    (hle : val ≤ ∫ y in A, |h y| ^ p) :
    val ^ (1 / p) ≤ (eLpNorm h (ENNReal.ofReal p) volume).toReal := by
  have hp_ne : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint_h : Integrable (fun y : Space n => |h y| ^ p) volume := by
    have h1 := hh_mem.integrable_norm_rpow hp_ne hp_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs])
  have hset_le : (∫ y in A, |h y| ^ p) ≤ ∫ y : Space n, |h y| ^ p :=
    setIntegral_le_integral hint_h (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)
  have hnorm_eq : (eLpNorm h (ENNReal.ofReal p) volume).toReal = (∫ y : Space n, |h y| ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.toReal_rpow]
    congr 1
    have h1 : (∫⁻ y : Space n, ‖h y‖ₑ ^ p) = ENNReal.ofReal (∫ y : Space n, |h y| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hnorm_eq]
  exact Real.rpow_le_rpow hval (hle.trans hset_le) (div_pos one_pos hp0).le

/-- Helper: reduce `powerDistanceAt` lower bound to nearby orbit `(lam, x₀)` using `orbit_G_separation`. -/
private lemma powerDistanceAt_ge_of_near {n : ℕ} (e : BareExponents n) (C : CanonicalExtremizer e)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ (lam : ℝ) (x₀ : Space n), 0 < lam → (1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖) →
      δ₀ ≤ (eLpNorm (C.G₀ - fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
        (ENNReal.ofReal e.q) volume).toReal)
    {s : ℝ} (f : Space n → ℝ) (B_near : ℝ)
    (hnear : ∀ (lam : ℝ) (x₀ : Space n), 0 < lam → |lam - 1| ≤ 1 / 8 → ‖x₀‖ ≤ 1 / 8 →
      B_near ≤ (eLpNorm (f - fun y => lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y - x₀)))
        (ENNReal.ofReal e.p) volume).toReal ^ s) :
    min B_near (δ₀ ^ max 2 e.q) ≤ powerDistanceAt e s (max 2 e.q) f C.G₀ := by
  unfold powerDistanceAt
  refine le_csInf ⟨_, ⟨C.F₀, C.G₀, C.ext₀, rfl⟩⟩ ?_
  rintro d ⟨F, G, hFG, rfl⟩
  obtain ⟨lam, x₀, hlam, _, hF_ae, hG_ae⟩ := C.orb F G hFG
  by_cases hfar : 1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖
  · have hG_eq : eLpNorm (C.G₀ - G) (ENNReal.ofReal e.q) volume =
        eLpNorm (C.G₀ - fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
          (ENNReal.ofReal e.q) volume :=
      eLpNorm_congr_ae (hG_ae.mono fun y hy => by dsimp only [Pi.sub_apply]; rw [hy])
    have hge := hδ₀ lam x₀ hlam hfar
    rw [← hG_eq] at hge
    have hpow : δ₀ ^ max 2 e.q ≤ (eLpNorm (C.G₀ - G) (ENNReal.ofReal e.q) volume).toReal ^ max 2 e.q :=
      Real.rpow_le_rpow hδ₀_pos.le hge (le_max_of_le_left zero_le_two)
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (Real.rpow_nonneg ENNReal.toReal_nonneg _) hpow)
  · push Not at hfar
    have hF_eq : eLpNorm (f - F) (ENNReal.ofReal e.p) volume =
        eLpNorm (f - fun y => lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y - x₀)))
          (ENNReal.ofReal e.p) volume :=
      eLpNorm_congr_ae (hF_ae.mono fun y hy => by dsimp only [Pi.sub_apply]; rw [hy])
    rw [hF_eq]
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg (hnear lam x₀ hlam hfar.1 hfar.2)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- **Case 1 (`2 < e.p`):** shrinking ball hole inside `{1 ≤ ‖y‖ ≤ 3}` beats every `s < e.p`. -/
private lemma hls_power_sharpness_p_gt2 {n : ℕ} (e : BareExponents n) (C : CanonicalExtremizer e)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ (lam : ℝ) (x₀ : Space n), 0 < lam → (1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖) →
      δ₀ ≤ (eLpNorm (C.G₀ - fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
        (ENNReal.ofReal e.q) volume).toReal)
    {s : ℝ} (hs0 : 0 < s) (hsp : s < e.p) {c : ℝ} (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g := by
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hp : 1 < e.p := e.hp
  have hp0 : 0 < e.p := zero_lt_one.trans hp
  have hp_ne : (ENNReal.ofReal e.p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : (ENNReal.ofReal e.p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF₀_mem : MemLp C.F₀ (ENNReal.ofReal e.p) volume :=
    ((unitPair_iff_eLpNorm_eq_one e C.F₀ C.G₀).mpr
      ⟨C.ext₀.1, C.ext₀.2.1, C.ext₀.2.2.2.2.1, C.ext₀.2.2.2.2.2.1⟩).1
  have hF_norm : (∫⁻ y : Space n, ‖C.F₀ y‖ₑ ^ e.p) = 1 := by
    have h1 := C.ext₀.2.2.2.2.1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, ENNReal.toReal_ofReal hp0.le] at h1
    have h2 := congrArg (fun t : ℝ≥0∞ => t ^ e.p) h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h2
  have hF₀_int : Integrable (fun y : Space n => C.F₀ y ^ e.p) volume := by
    have h := hF₀_mem.integrable_norm_rpow hp_ne hp_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_of_nonneg (C.F₀_nn y)])
  have hF₀_int_one : (∫ y : Space n, C.F₀ y ^ e.p) = 1 := by
    have h1 : (∫ y : Space n, |C.F₀ y| ^ e.p) = 1 :=
      ((unitPair_iff_eLpNorm_eq_one e C.F₀ C.G₀).mpr
        ⟨C.ext₀.1, C.ext₀.2.1, C.ext₀.2.2.2.2.1, C.ext₀.2.2.2.2.2.1⟩).2.2.1
    simpa only [abs_of_nonneg (C.F₀_nn _)] using h1
  have hsharp_pos : 0 < (sharpSWConstant e).toReal :=
    ENNReal.toReal_pos (sharpSWConstant_pos_and_lt_top e).1.ne' (sharpSWConstant_pos_and_lt_top e).2.ne
  set c_min : ℝ := (7 / 8 : ℝ) ^ ((n : ℝ) / e.p) * C.m₀
  have hc_min_pos : 0 < c_min := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) C.hm₀_pos
  have hnear_lo : ∀ (lam : ℝ) (x₀ y : Space n), |lam - 1| ≤ 1 / 8 → ‖x₀‖ ≤ 1 / 8 →
      1 ≤ ‖y‖ → ‖y‖ ≤ 3 → c_min ≤ lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y - x₀)) := by
    intro lam x₀ y hlam hx₀ h1 h3
    have hlam_lo : (7 / 8 : ℝ) ≤ lam := by linarith [(abs_le.mp hlam).1]
    have harg := near_orbit_arg_bounds hlam hx₀ h1 h3
    exact mul_le_mul (Real.rpow_le_rpow (by norm_num) hlam_lo (by positivity))
      (C.hF₀_lo _ harg.1 harg.2) C.hm₀_pos.le (Real.rpow_pos_of_pos (by linarith) _).le
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hM₀_pos : 0 < C.M₀ :=
    C.hm₀_pos.trans_le ((C.hF₀_lo ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
      (by rw [norm_smul, he₀_norm]; norm_num)).trans
      (C.hF₀_hi ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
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
  let μ : ℕ → ℝ := fun k => ∫ y in H k, C.F₀ y ^ e.p
  have hμ_pos : ∀ k : ℕ, 0 < μ k := fun k => by
    have hvol_pos : 0 < (volume (H k)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by positivity)).ne'
        measure_ball_lt_top.ne
    have hge : C.m₀ ^ e.p * (volume (H k)).toReal ≤ μ k := by
      calc C.m₀ ^ e.p * (volume (H k)).toReal
          = ∫ _y in H k, C.m₀ ^ e.p := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ y in H k, C.F₀ y ^ e.p :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hF₀_int.integrableOn measurableSet_ball (fun y hy =>
                Real.rpow_le_rpow C.hm₀_pos.le
                  (C.hF₀_lo y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
    exact (mul_pos (Real.rpow_pos_of_pos C.hm₀_pos _) hvol_pos).trans_le hge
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
    have hle : ∀ k : ℕ, μ k ≤ C.M₀ ^ e.p * (volume (H k)).toReal := fun k => by
      calc μ k = ∫ y in H k, C.F₀ y ^ e.p := rfl
        _ ≤ ∫ _y in H k, C.M₀ ^ e.p :=
            setIntegral_mono_on hF₀_int.integrableOn
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
              (fun y hy => Real.rpow_le_rpow (C.F₀_nn y)
                (C.hF₀_hi y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
        _ = C.M₀ ^ e.p * (volume (H k)).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hvol_tend.const_mul (C.M₀ ^ e.p)) (fun k => (hμ_pos k).le) hle
  set coeff : ℝ := c * (c_min / C.M₀) ^ s
  have hcoeff_pos : 0 < coeff := mul_pos hc (Real.rpow_pos_of_pos (div_pos hc_min_pos hM₀_pos) _)
  have hexp_pos : 0 < 1 - s / e.p := by
    have : s / e.p < 1 := (div_lt_one hp0).mpr hsp
    linarith
  have hbound_pos : 0 < min (1 / 2) (min (c * δ₀ ^ max 2 e.q) (coeff ^ (1 / (1 - s / e.p)))) :=
    lt_min (by norm_num) (lt_min (mul_pos hc (Real.rpow_pos_of_pos hδ₀_pos _))
      (Real.rpow_pos_of_pos hcoeff_pos _))
  obtain ⟨k, hk_lt⟩ := (hμ_tend.eventually (gt_mem_nhds hbound_pos)).exists
  have hμ_half : μ k ≤ 1 / 2 := (hk_lt.trans_le (min_le_left _ _)).le
  have hμ_far : μ k < c * δ₀ ^ max 2 e.q :=
    hk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_near : μ k < coeff * (μ k) ^ (s / e.p) := by
    have h1 : μ k < coeff ^ (1 / (1 - s / e.p)) :=
      hk_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := Real.rpow_lt_rpow (hμ_pos k).le h1 hexp_pos
    rw [← Real.rpow_mul hcoeff_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h2
    have h3 := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos (hμ_pos k) (s / e.p))
    rwa [← Real.rpow_add (hμ_pos k), sub_add_cancel, Real.rpow_one] at h3
  have h1m_pos : 0 < 1 - μ k := by linarith
  let f : Space n → ℝ := fun y => (1 - μ k) ^ (-(1 / e.p)) * (H k)ᶜ.indicator C.F₀ y
  have hf_meas : Measurable f :=
    (C.F₀_reg.meas.indicator measurableSet_ball.compl).const_mul _
  have hf_nn : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (Real.rpow_pos_of_pos h1m_pos _).le (Set.indicator_nonneg (fun z _ => C.F₀_nn z) y)
  have hint_compl : (∫ y in (H k)ᶜ, C.F₀ y ^ e.p) = 1 - μ k := by
    have hadd := setIntegral_union₀ (s := H k) (t := (H k)ᶜ)
      disjoint_compl_right.aedisjoint measurableSet_ball.compl.nullMeasurableSet
      hF₀_int.integrableOn hF₀_int.integrableOn
    rw [union_compl_self, Measure.restrict_univ, hF₀_int_one] at hadd
    dsimp only [μ]; linarith
  have hf_int_p : (∫ y : Space n, |f y| ^ e.p) = 1 := by
    have hrew : (fun y : Space n => |f y| ^ e.p) =
        fun y => (1 - μ k)⁻¹ * (H k)ᶜ.indicator (fun z => C.F₀ z ^ e.p) y := by
      ext y
      rw [abs_of_nonneg (hf_nn y)]
      dsimp only [f]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos h1m_pos _).le (Set.indicator_nonneg (fun z _ => C.F₀_nn z) y),
        ← Real.rpow_mul h1m_pos.le, show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]
      by_cases hy : y ∈ (H k)ᶜ <;> simp [hy, Real.zero_rpow hp0.ne']
    rw [hrew, integral_const_mul, integral_indicator measurableSet_ball.compl, hint_compl,
      inv_mul_cancel₀ h1m_pos.ne']
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h1 : (∫⁻ y : Space n, ‖f y‖ₑ ^ e.p) = ENNReal.ofReal (∫ y : Space n, |f y| ^ e.p) := by
      have hint_f : Integrable (fun y : Space n => |f y| ^ e.p) volume := by
        have hrew : (fun y : Space n => |f y| ^ e.p) =
            fun y => (1 - μ k)⁻¹ * (H k)ᶜ.indicator (fun z => C.F₀ z ^ e.p) y := by
          ext y
          rw [abs_of_nonneg (hf_nn y)]; dsimp only [f]
          rw [Real.mul_rpow (Real.rpow_pos_of_pos h1m_pos _).le (Set.indicator_nonneg (fun z _ => C.F₀_nn z) y),
            ← Real.rpow_mul h1m_pos.le, show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'],
            Real.rpow_neg_one]
          by_cases hy : y ∈ (H k)ᶜ <;> simp [hy, Real.zero_rpow hp0.ne']
        rw [hrew]
        exact (hF₀_int.indicator measurableSet_ball.compl).const_mul _
      rw [ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [h1, hf_int_p, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
  have hf_eLp : eLpNorm f (ENNReal.ofReal e.p) volume = 1 :=
    ((BareBridge.memLp_unit_iff_eLpNorm hp0).mp ⟨hf_mem, hf_int_p⟩).2
  have hunit : NonnegativeUnit e f C.G₀ :=
    ⟨hf_meas.aemeasurable, C.ext₀.2.1, ae_of_all _ hf_nn, C.ext₀.2.2.2.1,
      hf_eLp, C.ext₀.2.2.2.2.2.1⟩
  have hdef_le : bianchiEgnellDeficit e f C.G₀ ≤ μ k := by
    unfold bianchiEgnellDeficit
    rw [C.hEL f]
    have hint_fF : (∫ y : Space n, f y * C.F₀ y ^ (e.p - 1)) = (1 - μ k) ^ (1 - 1 / e.p) := by
      have hrew : (fun y : Space n => f y * C.F₀ y ^ (e.p - 1)) =
          fun y => (1 - μ k) ^ (-(1 / e.p)) * (H k)ᶜ.indicator (fun z => C.F₀ z ^ e.p) y := by
        ext y
        dsimp only [f]
        by_cases hy : y ∈ (H k)ᶜ
        · simp only [Set.indicator_of_mem hy]
          by_cases h0 : C.F₀ y = 0
          · simp only [h0, mul_zero, zero_mul, Real.zero_rpow hp0.ne']
          · have hpos : 0 < C.F₀ y := lt_of_le_of_ne (C.F₀_nn y) (Ne.symm h0)
            rw [mul_assoc, ← Real.rpow_one_add' hpos.le (by linarith : 1 + (e.p - 1) ≠ 0),
              show 1 + (e.p - 1) = e.p by ring]
        · simp [hy]
      rw [hrew, integral_const_mul, integral_indicator measurableSet_ball.compl, hint_compl,
        ← Real.rpow_add_one h1m_pos.ne', show -(1 / e.p) + 1 = 1 - 1 / e.p by ring]
    rw [hint_fF, abs_of_pos (mul_pos hsharp_pos (Real.rpow_pos_of_pos h1m_pos _)),
      mul_div_cancel_left₀ _ hsharp_pos.ne']
    exact one_sub_rpow_le hp (hμ_pos k).le (by linarith)
  have hdist_ge : min ((c_min / C.M₀) ^ s * (μ k) ^ (s / e.p)) (δ₀ ^ max 2 e.q) ≤
      powerDistanceAt e s (max 2 e.q) f C.G₀ := by
    refine powerDistanceAt_ge_of_near e C hδ₀_pos hδ₀ f _ fun lam x₀ hlam hlam_near hx₀_near => ?_
    let F_orb : Space n → ℝ := fun y => lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y - x₀))
    have hF_orb_mem : MemLp F_orb (ENNReal.ofReal e.p) volume :=
      memLp_orbit_elem hp0 C.F₀_reg.meas hF_norm hlam x₀
    have hset_ge : (c_min / C.M₀) ^ e.p * μ k ≤ ∫ y in H k, |(f - F_orb) y| ^ e.p := by
      have hμ_le : μ k ≤ C.M₀ ^ e.p * (volume (H k)).toReal := by
        calc μ k = ∫ y in H k, C.F₀ y ^ e.p := rfl
          _ ≤ ∫ _y in H k, C.M₀ ^ e.p :=
              setIntegral_mono_on hF₀_int.integrableOn
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                (fun y hy => Real.rpow_le_rpow (C.F₀_nn y)
                  (C.hF₀_hi y (by linarith [(hH_sub k y hy).1]) (by linarith [(hH_sub k y hy).2])) hp0.le)
          _ = C.M₀ ^ e.p * (volume (H k)).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      have h1 : (c_min / C.M₀) ^ e.p * μ k ≤ c_min ^ e.p * (volume (H k)).toReal := by
        rw [Real.div_rpow hc_min_pos.le hM₀_pos.le]
        calc c_min ^ e.p / C.M₀ ^ e.p * μ k
            ≤ c_min ^ e.p / C.M₀ ^ e.p * (C.M₀ ^ e.p * (volume (H k)).toReal) :=
              mul_le_mul_of_nonneg_left hμ_le (by positivity)
          _ = c_min ^ e.p * (volume (H k)).toReal := by
              field_simp [(Real.rpow_pos_of_pos hM₀_pos _).ne']
      have hint_diff : Integrable (fun y : Space n => |(f - F_orb) y| ^ e.p) volume := by
        have h1 := (hf_mem.sub hF_orb_mem).integrable_norm_rpow hp_ne hp_top
        rw [ENNReal.toReal_ofReal hp0.le] at h1
        exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs])
      refine h1.trans ?_
      calc c_min ^ e.p * (volume (H k)).toReal
          = ∫ _y in H k, c_min ^ e.p := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ y in H k, |(f - F_orb) y| ^ e.p := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hint_diff.integrableOn measurableSet_ball fun y hy => ?_
            have hf0 : f y = 0 := by simp [f, hy]
            have hF_ge := hnear_lo lam x₀ y hlam_near hx₀_near (hH_sub k y hy).1 (hH_sub k y hy).2
            dsimp only [Pi.sub_apply]
            rw [hf0, zero_sub, abs_neg, abs_of_pos (hc_min_pos.trans_le hF_ge)]
            exact Real.rpow_le_rpow hc_min_pos.le hF_ge hp0.le
    have hval_nn : 0 ≤ (c_min / C.M₀) ^ e.p * μ k :=
      mul_nonneg (Real.rpow_pos_of_pos (div_pos hc_min_pos hM₀_pos) _).le (hμ_pos k).le
    have hlp := eLpNorm_toReal_ge_setIntegral hp0 (f - F_orb) (H k) ((c_min / C.M₀) ^ e.p * μ k)
      hval_nn (hf_mem.sub hF_orb_mem) hset_ge
    have hpow_s := Real.rpow_le_rpow (Real.rpow_nonneg hval_nn _) hlp hs0.le
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hc_min_pos hM₀_pos) _).le (hμ_pos k).le,
      ← Real.rpow_mul (div_pos hc_min_pos hM₀_pos).le, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (div_pos hc_min_pos hM₀_pos).le (Real.rpow_pos_of_pos (hμ_pos k) _).le,
      ← Real.rpow_mul (hμ_pos k).le, show (1 / e.p) * s = s / e.p by ring] at hpow_s
    exact hpow_s
  refine ⟨f, C.G₀, hunit, hdef_le.trans_lt ?_⟩
  calc μ k < min (c * ((c_min / C.M₀) ^ s * (μ k) ^ (s / e.p))) (c * δ₀ ^ max 2 e.q) := by
        refine lt_min ?_ hμ_far
        simpa only [coeff, mul_assoc] using hμ_near
    _ = c * min ((c_min / C.M₀) ^ s * (μ k) ^ (s / e.p)) (δ₀ ^ max 2 e.q) := (mul_min_of_nonneg _ _ hc.le).symm
    _ ≤ c * powerDistanceAt e s (max 2 e.q) f C.G₀ := mul_le_mul_of_nonneg_left hdist_ge hc.le

/-- Partition `boxQ n hn 1 2` into `2N` alternating thin slabs `Qpos`, `Qneg = Qpos + v_N`
shifted by `v_N = (1 / (2N)) • e₀`, each of half the box volume. -/
private lemma exists_oscillating_slabs (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (hN : 1 ≤ N) :
    ∃ Qpos Qneg : Set (Space n),
      let v_N : Space n := (1 / (2 * (N : ℝ))) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      MeasurableSet Qpos ∧ MeasurableSet Qneg ∧
      Qpos ⊆ boxQ n hn 1 2 ∧ Qneg ⊆ boxQ n hn 1 2 ∧
      Disjoint Qpos Qneg ∧ Qpos ∪ Qneg = boxQ n hn 1 2 ∧
      (fun x : Space n => x + v_N) ⁻¹' Qneg = Qpos ∧
      volume Qpos = volume Qneg ∧
      (volume Qpos).toReal = (volume (boxQ n hn 1 2)).toReal / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let v_N : Space n := (1 / (2 * (N : ℝ))) • e₀
  let Qpos : Set (Space n) :=
    ⋃ k ∈ Finset.range N, boxQ n hn (1 + (2 * (k : ℝ)) / (2 * (N : ℝ)))
      (1 + (2 * (k : ℝ) + 1) / (2 * (N : ℝ)))
  let Qneg : Set (Space n) :=
    ⋃ k ∈ Finset.range N, boxQ n hn (1 + (2 * (k : ℝ) + 1) / (2 * (N : ℝ)))
      (1 + (2 * (k : ℝ) + 2) / (2 * (N : ℝ)))
  have hQpos_m : MeasurableSet Qpos :=
    Finset.measurableSet_biUnion _ fun _ _ => boxQ_measurableSet n hn _ _
  have hQneg_m : MeasurableSet Qneg :=
    Finset.measurableSet_biUnion _ fun _ _ => boxQ_measurableSet n hn _ _
  have hQpos_sub : Qpos ⊆ boxQ n hn 1 2 := by
    intro x hx
    simp only [Qpos, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨k, hk, hx1, hx2⟩ := hx
    have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hdiv_nn : 0 ≤ (2 * (k : ℝ)) / (2 * (N : ℝ)) :=
      div_nonneg (by positivity) (by positivity)
    refine ⟨⟨by linarith [hx1.1, hdiv_nn], ?_⟩, hx2⟩
    have hlt2 : 1 + (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ 2 := by
      have : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      linarith
    exact hx1.2.trans_le hlt2
  have hQneg_sub : Qneg ⊆ boxQ n hn 1 2 := by
    intro x hx
    simp only [Qneg, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨k, hk, hx1, hx2⟩ := hx
    have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hdiv_nn : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) :=
      div_nonneg (by positivity) (by positivity)
    refine ⟨⟨by linarith [hx1.1, hdiv_nn], ?_⟩, hx2⟩
    have hlt2 : 1 + (2 * (k : ℝ) + 2) / (2 * (N : ℝ)) ≤ 2 := by
      have : (2 * (k : ℝ) + 2) / (2 * (N : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      linarith
    exact hx1.2.trans_le hlt2
  have hQ_disj : Disjoint Qpos Qneg := by
    rw [Set.disjoint_left]
    intro x hxp hxn
    simp only [Qpos, Qneg, mem_iUnion, Finset.mem_range] at hxp hxn
    obtain ⟨k₁, _, ⟨hk1a, hk1b⟩, _⟩ := hxp
    obtain ⟨k₂, _, ⟨hk2a, hk2b⟩, _⟩ := hxn
    have h1a : (2 * (k₁ : ℝ)) / (2 * (N : ℝ)) < (2 * (k₂ : ℝ) + 2) / (2 * (N : ℝ)) := by
      linarith [hk1a, hk2b]
    have h1 : (2 * (k₁ : ℝ)) < (2 * (k₂ : ℝ) + 2) :=
      (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (N : ℝ))).mp h1a
    have h2a : (2 * (k₂ : ℝ) + 1) / (2 * (N : ℝ)) < (2 * (k₁ : ℝ) + 1) / (2 * (N : ℝ)) := by
      linarith [hk2a, hk1b]
    have h2 : (2 * (k₂ : ℝ) + 1) < (2 * (k₁ : ℝ) + 1) :=
      (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * (N : ℝ))).mp h2a
    have hk_lt1 : k₁ ≤ k₂ := by
      have : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hk_lt2 : k₂ < k₁ := by
      have : (k₂ : ℝ) < (k₁ : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hQ_union : Qpos ∪ Qneg = boxQ n hn 1 2 := by
    refine Subset.antisymm (union_subset hQpos_sub hQneg_sub) fun x hx => ?_
    have h0a : 0 ≤ 2 * (N : ℝ) * (x.ofLp ⟨0, hn⟩ - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hx.1.1)
    have h0b : 2 * (N : ℝ) * (x.ofLp ⟨0, hn⟩ - 1) < 2 * (N : ℝ) := by
      have : x.ofLp ⟨0, hn⟩ - 1 < 1 := by linarith [hx.1.2]
      nlinarith
    let m : ℕ := ⌊2 * (N : ℝ) * (x.ofLp ⟨0, hn⟩ - 1)⌋₊
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) * (x.ofLp ⟨0, hn⟩ - 1) := Nat.floor_le h0a
    have hm_lt : 2 * (N : ℝ) * (x.ofLp ⟨0, hn⟩ - 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_bd : m < 2 * N := by
      have : (m : ℝ) < (2 * N : ℕ) := by push_cast; linarith
      exact_mod_cast this
    rcases Nat.even_or_odd' m with ⟨k, hm_eq | hm_eq⟩
    · left
      rw [hm_eq] at hm_le hm_lt hm_bd
      simp only [Qpos, mem_iUnion, Finset.mem_range]
      refine ⟨k, by omega, ⟨?_, ?_⟩, hx.2⟩
      · have : (2 * (k : ℝ)) / (2 * (N : ℝ)) ≤ x.ofLp ⟨0, hn⟩ - 1 :=
          (div_le_iff₀ (by positivity)).mpr (by push_cast at hm_le; linarith)
        linarith
      · have : x.ofLp ⟨0, hn⟩ - 1 < (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr (by push_cast at hm_lt; linarith)
        linarith
    · right
      rw [hm_eq] at hm_le hm_lt hm_bd
      simp only [Qneg, mem_iUnion, Finset.mem_range]
      refine ⟨k, by omega, ⟨?_, ?_⟩, hx.2⟩
      · have : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ x.ofLp ⟨0, hn⟩ - 1 :=
          (div_le_iff₀ (by positivity)).mpr (by push_cast at hm_le; linarith)
        linarith
      · have : x.ofLp ⟨0, hn⟩ - 1 < (2 * (k : ℝ) + 2) / (2 * (N : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr (by push_cast at hm_lt; linarith)
        linarith
  have hshift_Q : (fun x : Space n => x + v_N) ⁻¹' Qneg = Qpos := by
    ext x
    simp only [mem_preimage, Qpos, Qneg, mem_iUnion, Finset.mem_range]
    refine exists_congr fun k => exists_congr fun _ => ?_
    have h0 : (x + v_N).ofLp ⟨0, hn⟩ = x.ofLp ⟨0, hn⟩ + 1 / (2 * (N : ℝ)) := by simp [v_N, e₀]
    have hi : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → (x + v_N).ofLp i = x.ofLp i := fun i hne => by
      have hval : i.val ≠ 0 := fun hv => hne (Fin.ext hv)
      simp [v_N, e₀, Fin.ext_iff, hval]
    constructor
    · rintro ⟨⟨ha, hb⟩, hrest⟩
      rw [h0] at ha hb
      refine ⟨⟨?_, ?_⟩, fun i hne => by rw [← hi i hne]; exact hrest i hne⟩
      · have : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = (2 * (k : ℝ)) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
      · have : (2 * (k : ℝ) + 2) / (2 * (N : ℝ)) = (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
    · rintro ⟨⟨ha, hb⟩, hrest⟩
      refine ⟨⟨?_, ?_⟩, fun i hne => by rw [hi i hne]; exact hrest i hne⟩
      · rw [h0]
        have : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = (2 * (k : ℝ)) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
      · rw [h0]
        have : (2 * (k : ℝ) + 2) / (2 * (N : ℝ)) = (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := by ring
        linarith
  have hvol_eq : volume Qpos = volume Qneg := by
    rw [← hshift_Q, (measurePreserving_add_right volume v_N).measure_preimage hQneg_m.nullMeasurableSet]
  have hQ_top : volume (boxQ n hn 1 2) < ⊤ := (boxQ_volume_pos_and_lt_top n hn).2
  have hvol_Qpos : (volume Qpos).toReal = (volume (boxQ n hn 1 2)).toReal / 2 := by
    have hsum : volume Qpos + volume Qneg = volume (boxQ n hn 1 2) := by
      rw [← measure_union hQ_disj hQneg_m, hQ_union]
    rw [← hvol_eq] at hsum
    have hfin : volume Qpos ≠ ⊤ := ((measure_mono hQpos_sub).trans_lt hQ_top).ne
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hfin hfin] at htr
    linarith
  exact ⟨Qpos, Qneg, hQpos_m, hQneg_m, hQpos_sub, hQneg_sub, hQ_disj, hQ_union, hshift_Q, hvol_eq, hvol_Qpos⟩

/-- **Case 2 (`1 < e.p ≤ 2`):** high-frequency zero-mean oscillating slabs in `boxQ` beat every `s < 2`. -/
private lemma hls_power_sharpness_p_le2 {n : ℕ} (e : BareExponents n) (C : CanonicalExtremizer e)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ (lam : ℝ) (x₀ : Space n), 0 < lam → (1 / 8 < |lam - 1| ∨ 1 / 8 < ‖x₀‖) →
      δ₀ ≤ (eLpNorm (C.G₀ - fun y => lam ^ ((n : ℝ) / e.q) * C.G₀ (lam • (y - x₀)))
        (ENNReal.ofReal e.q) volume).toReal)
    {s : ℝ} (hs0 : 0 < s) (hsp : s < 2) {c : ℝ} (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g := by
  have hn : 1 ≤ n := e.hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hp : 1 < e.p := e.hp
  have hp0 : 0 < e.p := zero_lt_one.trans hp
  have hp_ne : (ENNReal.ofReal e.p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : (ENNReal.ofReal e.p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF₀_mem : MemLp C.F₀ (ENNReal.ofReal e.p) volume :=
    ((unitPair_iff_eLpNorm_eq_one e C.F₀ C.G₀).mpr
      ⟨C.ext₀.1, C.ext₀.2.1, C.ext₀.2.2.2.2.1, C.ext₀.2.2.2.2.2.1⟩).1
  have hF_norm : (∫⁻ y : Space n, ‖C.F₀ y‖ₑ ^ e.p) = 1 := by
    have h1 := C.ext₀.2.2.2.2.1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, ENNReal.toReal_ofReal hp0.le] at h1
    have h2 := congrArg (fun t : ℝ≥0∞ => t ^ e.p) h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h2
  have hF₀_int : Integrable (fun y : Space n => C.F₀ y ^ e.p) volume := by
    have h := hF₀_mem.integrable_norm_rpow hp_ne hp_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_of_nonneg (C.F₀_nn y)])
  have hF₀_int_one : (∫ y : Space n, C.F₀ y ^ e.p) = 1 := by
    have h1 : (∫ y : Space n, |C.F₀ y| ^ e.p) = 1 :=
      ((unitPair_iff_eLpNorm_eq_one e C.F₀ C.G₀).mpr
        ⟨C.ext₀.1, C.ext₀.2.1, C.ext₀.2.2.2.2.1, C.ext₀.2.2.2.2.2.1⟩).2.2.1
    simpa only [abs_of_nonneg (C.F₀_nn _)] using h1
  have hsharp_pos : 0 < (sharpSWConstant e).toReal :=
    ENNReal.toReal_pos (sharpSWConstant_pos_and_lt_top e).1.ne' (sharpSWConstant_pos_and_lt_top e).2.ne
  set L_unif : ℝ := (9 / 8 : ℝ) ^ ((n : ℝ) / e.p) * (C.L_rad * (9 / 8 : ℝ))
  have hL_unif_nn : 0 ≤ L_unif :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (mul_nonneg C.hL_nn (by norm_num))
  have hnear_lip : ∀ (lam : ℝ) (x₀ y₁ y₂ : Space n), |lam - 1| ≤ 1 / 8 → ‖x₀‖ ≤ 1 / 8 →
      1 ≤ ‖y₁‖ → ‖y₁‖ ≤ 3 → 1 ≤ ‖y₂‖ → ‖y₂‖ ≤ 3 →
      |lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y₁ - x₀)) -
        lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y₂ - x₀))| ≤ L_unif * ‖y₁ - y₂‖ := by
    intro lam x₀ y₁ y₂ hlam hx₀ h1lo h1hi h2lo h2hi
    have hlam_lo : (7 / 8 : ℝ) ≤ lam := by linarith [(abs_le.mp hlam).1]
    have hlam_hi : lam ≤ (9 / 8 : ℝ) := by linarith [(abs_le.mp hlam).2]
    have harg1 := near_orbit_arg_bounds hlam hx₀ h1lo h1hi
    have harg2 := near_orbit_arg_bounds hlam hx₀ h2lo h2hi
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    have hsub : lam • (y₁ - x₀) - lam • (y₂ - x₀) = lam • (y₁ - y₂) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have hlip := C.hF₀_lip _ _ harg1.1 harg1.2 harg2.1 harg2.2
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)] at hlip
    have hpow : lam ^ ((n : ℝ) / e.p) ≤ (9 / 8 : ℝ) ^ ((n : ℝ) / e.p) :=
      Real.rpow_le_rpow (by linarith) hlam_hi (by positivity)
    calc lam ^ ((n : ℝ) / e.p) * |C.F₀ (lam • (y₁ - x₀)) - C.F₀ (lam • (y₂ - x₀))|
        ≤ (9 / 8 : ℝ) ^ ((n : ℝ) / e.p) * (C.L_rad * (lam * ‖y₁ - y₂‖)) :=
          mul_le_mul hpow hlip (abs_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ (9 / 8 : ℝ) ^ ((n : ℝ) / e.p) * (C.L_rad * ((9 / 8 : ℝ) * ‖y₁ - y₂‖)) := by
          gcongr; exact C.hL_nn
      _ = L_unif * ‖y₁ - y₂‖ := by ring
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨hQ_pos, hQ_top⟩ := boxQ_volume_pos_and_lt_top n hn
  set V_Q : ℝ := (volume (boxQ n hn 1 2)).toReal
  have hV_Q_pos : 0 < V_Q := ENNReal.toReal_pos hQ_pos.ne' hQ_top.ne
  have hM₀_pos : 0 < C.M₀ :=
    C.hm₀_pos.trans_le ((C.hF₀_lo ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
      (by rw [norm_smul, he₀_norm]; norm_num)).trans
      (C.hF₀_hi ((2 : ℝ) • e₀) (by rw [norm_smul, he₀_norm]; norm_num)
        (by rw [norm_smul, he₀_norm]; norm_num)))
  set B₀ : ℝ := max 1 ((C.M₀ / C.m₀) ^ e.p)
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀_ge1
  obtain ⟨C_quad, hC_quad_pos, hquad⟩ := rpow_one_add_le_quad hp
  set C_def : ℝ := C_quad * B₀ ^ 2 / e.p
  have hC_def_pos : 0 < C_def := by positivity
  set c_dist : ℝ := (2 : ℝ) ^ ((1 - e.p) / e.p) * (C.m₀ / 4) * (V_Q / 2) ^ (1 / e.p)
  have hc_dist_pos : 0 < c_dist :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos C.hm₀_pos (by norm_num)))
      (Real.rpow_pos_of_pos (half_pos hV_Q_pos) _)
  have hexp2 : 0 < 2 - s := sub_pos.mpr hsp
  let t_max : ℝ := min (1 / (2 * B₀))
    (min (Real.sqrt (c * δ₀ ^ max 2 e.q / (2 * C_def)))
      ((c * c_dist ^ s / (2 * C_def)) ^ (1 / (2 - s))))
  have ht_max_pos : 0 < t_max :=
    lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _))
  let t : ℝ := t_max / 2
  have ht_pos : 0 < t := half_pos ht_max_pos
  have ht_le_B : t ≤ 1 / (2 * B₀) := (half_lt_self ht_max_pos).le.trans (min_le_left _ _)
  have ht_far : C_def * t ^ 2 < c * δ₀ ^ max 2 e.q := by
    have ht_lt : t < Real.sqrt (c * δ₀ ^ max 2 e.q / (2 * C_def)) :=
      (half_lt_self ht_max_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : t ^ 2 < c * δ₀ ^ max 2 e.q / (2 * C_def) := by
      have := pow_lt_pow_left₀ ht_lt ht_pos.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * C_def)).mp hsq
    nlinarith [mul_pos hc (Real.rpow_pos_of_pos hδ₀_pos (max 2 e.q))]
  have ht_near : C_def * t ^ 2 < c * (c_dist * t) ^ s := by
    have ht_lt : t < (c * c_dist ^ s / (2 * C_def)) ^ (1 / (2 - s)) :=
      (half_lt_self ht_max_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpow := Real.rpow_lt_rpow ht_pos.le ht_lt hexp2
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp2.ne', Real.rpow_one] at hpow
    have h1 : t ^ (2 - s) * (2 * C_def) < c * c_dist ^ s :=
      (lt_div_iff₀ (by positivity : 0 < 2 * C_def)).mp hpow
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos ht_pos s)
    have hrew : t ^ (2 - s) * (2 * C_def) * t ^ s = 2 * C_def * t ^ 2 := by
      calc t ^ (2 - s) * (2 * C_def) * t ^ s
          = 2 * C_def * (t ^ (2 - s) * t ^ s) := by ring
        _ = 2 * C_def * t ^ (2 : ℝ) := by rw [← Real.rpow_add ht_pos, sub_add_cancel]
        _ = 2 * C_def * t ^ 2 := by rw [Real.rpow_two]
    rw [hrew, mul_assoc c, ← Real.mul_rpow hc_dist_pos.le ht_pos.le] at h2
    nlinarith [mul_pos hC_def_pos (sq_pos_of_pos ht_pos)]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C.L_rad + L_unif) * 8 / (C.m₀ * t))
  let N : ℕ := max N₀ 1
  have hN_ge1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN_ge1
  have hmesh : (C.L_rad + L_unif) * (1 / (2 * (N : ℝ))) ≤ C.m₀ * t / 16 := by
    have h1 : (C.L_rad + L_unif) * 8 / (C.m₀ * t) < N := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have h2 := (div_lt_iff₀ (mul_pos C.hm₀_pos ht_pos)).mp h1
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
    linarith
  obtain ⟨Qpos, Qneg, hQpos_m, hQneg_m, hQpos_sub, hQneg_sub, hQ_disj, hQ_union, hshift_Q, hvol_eq, hvol_Qpos⟩ :=
    exists_oscillating_slabs n hn N hN_ge1
  let v_N : Space n := (1 / (2 * (N : ℝ))) • e₀
  have hv_N_norm : ‖v_N‖ = 1 / (2 * (N : ℝ)) := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  let mpos : ℝ := ∫ y in Qpos, C.F₀ y ^ e.p
  let mneg : ℝ := ∫ y in Qneg, C.F₀ y ^ e.p
  have hm_bounds : ∀ (S : Set (Space n)), MeasurableSet S → S ⊆ boxQ n hn 1 2 →
      (volume S).toReal = V_Q / 2 →
      C.m₀ ^ e.p * (V_Q / 2) ≤ (∫ y in S, C.F₀ y ^ e.p) ∧
      (∫ y in S, C.F₀ y ^ e.p) ≤ C.M₀ ^ e.p * (V_Q / 2) := fun S hSm hSsub hSvol => by
    have hSfin : volume S ≠ ⊤ := ((measure_mono hSsub).trans_lt hQ_top).ne
    constructor
    · calc C.m₀ ^ e.p * (V_Q / 2)
          = ∫ _y in S, C.m₀ ^ e.p := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hSvol, mul_comm]
        _ ≤ ∫ y in S, C.F₀ y ^ e.p :=
            setIntegral_mono_on (integrableOn_const (hs := hSfin)) hF₀_int.integrableOn hSm fun y hy =>
              Real.rpow_le_rpow C.hm₀_pos.le
                (C.hF₀_lo y (by linarith [(boxQ_norm_bounds n hn (hSsub hy)).1])
                  (by linarith [(boxQ_norm_bounds n hn (hSsub hy)).2])) hp0.le
    · calc (∫ y in S, C.F₀ y ^ e.p)
          ≤ ∫ _y in S, C.M₀ ^ e.p :=
            setIntegral_mono_on hF₀_int.integrableOn (integrableOn_const (hs := hSfin)) hSm fun y hy =>
              Real.rpow_le_rpow (C.F₀_nn y)
                (C.hF₀_hi y (by linarith [(boxQ_norm_bounds n hn (hSsub hy)).1])
                  (by linarith [(boxQ_norm_bounds n hn (hSsub hy)).2])) hp0.le
        _ = C.M₀ ^ e.p * (V_Q / 2) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hSvol, mul_comm]
  have hmpos_bd := hm_bounds Qpos hQpos_m hQpos_sub hvol_Qpos
  have hmneg_bd := hm_bounds Qneg hQneg_m hQneg_sub (by rw [← hvol_eq, hvol_Qpos])
  have hmpos_pos : 0 < mpos := (mul_pos (Real.rpow_pos_of_pos C.hm₀_pos _) (half_pos hV_Q_pos)).trans_le hmpos_bd.1
  have hmneg_pos : 0 < mneg := (mul_pos (Real.rpow_pos_of_pos C.hm₀_pos _) (half_pos hV_Q_pos)).trans_le hmneg_bd.1
  let a_N : ℝ := mpos / mneg
  have ha_N_pos : 0 < a_N := div_pos hmpos_pos hmneg_pos
  have ha_N_le : a_N ≤ B₀ := by
    have h1 : a_N ≤ (C.M₀ / C.m₀) ^ e.p := by
      rw [Real.div_rpow hM₀_pos.le C.hm₀_pos.le]
      dsimp only [a_N]
      rw [div_le_div_iff₀ hmneg_pos (Real.rpow_pos_of_pos C.hm₀_pos _)]
      calc mpos * C.m₀ ^ e.p
          ≤ (C.M₀ ^ e.p * (V_Q / 2)) * C.m₀ ^ e.p :=
            mul_le_mul_of_nonneg_right hmpos_bd.2 (Real.rpow_pos_of_pos C.hm₀_pos _).le
        _ = C.M₀ ^ e.p * (C.m₀ ^ e.p * (V_Q / 2)) := by ring
        _ ≤ C.M₀ ^ e.p * mneg := mul_le_mul_of_nonneg_left hmneg_bd.1 (Real.rpow_pos_of_pos hM₀_pos _).le
    exact h1.trans (le_max_right _ _)
  let h_N : Space n → ℝ := fun y => Qpos.indicator (fun _ => (1 : ℝ)) y - Qneg.indicator (fun _ => a_N) y
  have hh_meas : Measurable h_N :=
    (measurable_const.indicator hQpos_m).sub (measurable_const.indicator hQneg_m)
  have hh_bd : ∀ y, |h_N y| ≤ B₀ := fun y => by
    dsimp only [h_N]
    by_cases hp_y : y ∈ Qpos
    · have hn_y : y ∉ Qneg := Set.disjoint_left.mp hQ_disj hp_y
      simp [hp_y, hn_y, hB₀_ge1]
    · by_cases hn_y : y ∈ Qneg
      · simp [hp_y, hn_y, abs_of_pos ha_N_pos, ha_N_le]
      · simp [hp_y, hn_y, hB₀_pos.le]
  have hth_bd : ∀ y, t * h_N y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun y => by
    have habs : |t * h_N y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc t * |h_N y| ≤ (1 / (2 * B₀)) * B₀ := mul_le_mul ht_le_B (hh_bd y) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hB₀_pos.ne']
    exact abs_le.mp habs
  have h1th_lo : ∀ y, (1 / 2 : ℝ) ≤ 1 + t * h_N y := fun y => by linarith [(hth_bd y).1]
  have h1th_hi : ∀ y, 1 + t * h_N y ≤ 3 / 2 := fun y => by linarith [(hth_bd y).2]
  have hF₀h_int : Integrable (fun y : Space n => C.F₀ y ^ e.p * h_N y) volume :=
    (hF₀_int.const_mul B₀).mono' ((C.F₀_reg.meas.pow_const e.p).mul hh_meas).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (C.F₀_nn y) _), mul_comm B₀]
        exact mul_le_mul_of_nonneg_left (hh_bd y) (Real.rpow_nonneg (C.F₀_nn y) _))
  have hmean_zero : (∫ y : Space n, C.F₀ y ^ e.p * h_N y) = 0 := by
    have hrew : (fun y : Space n => C.F₀ y ^ e.p * h_N y) =
        fun y => Qpos.indicator (fun z => C.F₀ z ^ e.p) y -
          a_N * Qneg.indicator (fun z => C.F₀ z ^ e.p) y := by
      ext y; dsimp only [h_N]
      by_cases hp_y : y ∈ Qpos
      · have hn_y : y ∉ Qneg := Set.disjoint_left.mp hQ_disj hp_y
        simp [hp_y, hn_y]
      · by_cases hn_y : y ∈ Qneg
        · simp [hp_y, hn_y]; ring
        · simp [hp_y, hn_y]
    rw [hrew, integral_sub (hF₀_int.indicator hQpos_m) ((hF₀_int.indicator hQneg_m).const_mul a_N),
      integral_const_mul, integral_indicator hQpos_m, integral_indicator hQneg_m]
    dsimp only [a_N, mpos, mneg]
    rw [div_mul_cancel₀ _ hmneg_pos.ne', sub_self]
  let M_t : ℝ := ∫ y : Space n, C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p
  have hMt_int : Integrable (fun y : Space n => C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p) volume := by
    refine (hF₀_int.const_mul ((3 / 2 : ℝ) ^ e.p)).mono'
      ((C.F₀_reg.meas.pow_const e.p).mul ((measurable_const.add (hh_meas.const_mul t)).pow_const e.p)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (C.F₀_nn y) _)
      (Real.rpow_nonneg (by linarith [h1th_lo y]) _)), mul_comm ((3 / 2 : ℝ) ^ e.p)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [h1th_lo y]) (h1th_hi y) hp0.le) (Real.rpow_nonneg (C.F₀_nn y) _)
  have hMt_ge : (1 / 2 : ℝ) ^ e.p ≤ M_t := by
    calc (1 / 2 : ℝ) ^ e.p = ∫ y : Space n, (1 / 2 : ℝ) ^ e.p * C.F₀ y ^ e.p := by
          rw [integral_const_mul, hF₀_int_one, mul_one]
      _ ≤ M_t := integral_mono (hF₀_int.const_mul _) hMt_int fun y => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num) (h1th_lo y) hp0.le) (Real.rpow_nonneg (C.F₀_nn y) _)
  have hMt_pos : 0 < M_t := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hMt_ge
  have hMt_le_quad : M_t ≤ 1 + C_quad * B₀ ^ 2 * t ^ 2 := by
    have hadd1 : Integrable (fun y : Space n => C.F₀ y ^ e.p + e.p * t * (C.F₀ y ^ e.p * h_N y)) volume :=
      hF₀_int.add (hF₀h_int.const_mul _)
    have hterm3 : Integrable (fun y : Space n => C_quad * B₀ ^ 2 * t ^ 2 * C.F₀ y ^ e.p) volume :=
      hF₀_int.const_mul _
    have hint_quad : Integrable (fun y : Space n =>
        (C.F₀ y ^ e.p + e.p * t * (C.F₀ y ^ e.p * h_N y)) +
          C_quad * B₀ ^ 2 * t ^ 2 * C.F₀ y ^ e.p) volume :=
      hadd1.add hterm3
    have hpt_le : ∀ y : Space n, C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p ≤
        (C.F₀ y ^ e.p + e.p * t * (C.F₀ y ^ e.p * h_N y)) +
          C_quad * B₀ ^ 2 * t ^ 2 * C.F₀ y ^ e.p := fun y => by
      have hq_y := hquad (t * h_N y) (hth_bd y)
      have hsq_le : (t * h_N y) ^ 2 ≤ B₀ ^ 2 * t ^ 2 := by
        rw [mul_pow, mul_comm (B₀ ^ 2)]
        have hhb : (h_N y) ^ 2 ≤ B₀ ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd y) 2
        exact mul_le_mul_of_nonneg_left hhb (sq_nonneg t)
      have h1 : (1 + t * h_N y) ^ e.p ≤ 1 + e.p * (t * h_N y) + C_quad * (B₀ ^ 2 * t ^ 2) :=
        hq_y.trans (by linarith [mul_le_mul_of_nonneg_left hsq_le hC_quad_pos.le])
      calc C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p
          ≤ C.F₀ y ^ e.p * (1 + e.p * (t * h_N y) + C_quad * (B₀ ^ 2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (C.F₀_nn y) _)
        _ = (C.F₀ y ^ e.p + e.p * t * (C.F₀ y ^ e.p * h_N y)) +
              C_quad * B₀ ^ 2 * t ^ 2 * C.F₀ y ^ e.p := by ring
    have hint_le := integral_mono hMt_int hint_quad hpt_le
    rw [integral_add hadd1 hterm3, integral_add hF₀_int (hF₀h_int.const_mul _),
      integral_const_mul, integral_const_mul, hF₀_int_one, hmean_zero,
      mul_zero, add_zero, mul_one] at hint_le
    exact hint_le
  have hMt_le_hi : M_t ≤ (3 / 2 : ℝ) ^ e.p := by
    calc M_t ≤ ∫ y : Space n, (3 / 2 : ℝ) ^ e.p * C.F₀ y ^ e.p :=
          integral_mono hMt_int (hF₀_int.const_mul _) fun y => by
            rw [mul_comm ((3 / 2 : ℝ) ^ e.p)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [h1th_lo y]) (h1th_hi y) hp0.le) (Real.rpow_nonneg (C.F₀_nn y) _)
      _ = (3 / 2 : ℝ) ^ e.p := by rw [integral_const_mul, hF₀_int_one, mul_one]
  let c_t : ℝ := M_t ^ (-(1 / e.p))
  have hc_t_pos : 0 < c_t := Real.rpow_pos_of_pos hMt_pos _
  have hc_t_ge : (2 / 3 : ℝ) ≤ c_t := by
    have h1 : (3 / 2 : ℝ) ^ (-(1 : ℝ)) ≤ M_t ^ (-(1 / e.p)) := by
      have h := Real.rpow_le_rpow_of_nonpos hMt_pos hMt_le_hi (neg_nonpos.mpr (div_pos one_pos hp0).le)
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        show e.p * -(1 / e.p) = -1 by field_simp [hp0.ne']] at h
    dsimp only [c_t]
    simpa [Real.rpow_neg_one] using h1
  have hc_t_le : c_t ≤ 2 := by
    have h1 : M_t ^ (-(1 / e.p)) ≤ (1 / 2 : ℝ) ^ (-(1 : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) hMt_ge
        (neg_nonpos.mpr (div_pos one_pos hp0).le)
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show e.p * -(1 / e.p) = -1 by field_simp [hp0.ne']] at h
    dsimp only [c_t]
    simpa [Real.rpow_neg_one] using h1
  let f : Space n → ℝ := fun y => c_t * (C.F₀ y * (1 + t * h_N y))
  have hf_meas : Measurable f :=
    (C.F₀_reg.meas.mul (measurable_const.add (hh_meas.const_mul t))).const_mul c_t
  have hf_nn : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg hc_t_pos.le (mul_nonneg (C.F₀_nn y) (by linarith [h1th_lo y]))
  have hf_int_p : (∫ y : Space n, |f y| ^ e.p) = 1 := by
    have hrew : (fun y : Space n => |f y| ^ e.p) =
        fun y => M_t⁻¹ * (C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p) := by
      ext y
      rw [abs_of_nonneg (hf_nn y)]
      dsimp only [f, c_t]
      rw [Real.mul_rpow hc_t_pos.le (mul_nonneg (C.F₀_nn y) (by linarith [h1th_lo y])),
        Real.mul_rpow (C.F₀_nn y) (by linarith [h1th_lo y]),
        ← Real.rpow_mul hMt_pos.le, show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]
    rw [hrew, integral_const_mul, inv_mul_cancel₀ hMt_pos.ne']
  have hf_mem : MemLp f (ENNReal.ofReal e.p) volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint_f : Integrable (fun y : Space n => |f y| ^ e.p) volume := by
      have hrew : (fun y : Space n => |f y| ^ e.p) =
          fun y => M_t⁻¹ * (C.F₀ y ^ e.p * (1 + t * h_N y) ^ e.p) := by
        ext y
        rw [abs_of_nonneg (hf_nn y)]; dsimp only [f, c_t]
        rw [Real.mul_rpow hc_t_pos.le (mul_nonneg (C.F₀_nn y) (by linarith [h1th_lo y])),
          Real.mul_rpow (C.F₀_nn y) (by linarith [h1th_lo y]),
          ← Real.rpow_mul hMt_pos.le, show -(1 / e.p) * e.p = -1 by field_simp [hp0.ne'],
          Real.rpow_neg_one]
      rw [hrew]; exact hMt_int.const_mul _
    have h1 : (∫⁻ y : Space n, ‖f y‖ₑ ^ e.p) = ENNReal.ofReal (∫ y : Space n, |f y| ^ e.p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [h1, hf_int_p, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
  have hf_eLp : eLpNorm f (ENNReal.ofReal e.p) volume = 1 :=
    ((BareBridge.memLp_unit_iff_eLpNorm hp0).mp ⟨hf_mem, hf_int_p⟩).2
  have hunit : NonnegativeUnit e f C.G₀ :=
    ⟨hf_meas.aemeasurable, C.ext₀.2.1, ae_of_all _ hf_nn, C.ext₀.2.2.2.1,
      hf_eLp, C.ext₀.2.2.2.2.2.1⟩
  have hdef_le : bianchiEgnellDeficit e f C.G₀ ≤ C_def * t ^ 2 := by
    unfold bianchiEgnellDeficit
    rw [C.hEL f]
    have hint_fF : (∫ y : Space n, f y * C.F₀ y ^ (e.p - 1)) = c_t := by
      have hrew : (fun y : Space n => f y * C.F₀ y ^ (e.p - 1)) =
          fun y => c_t * (C.F₀ y ^ e.p + t * (C.F₀ y ^ e.p * h_N y)) := by
        ext y
        dsimp only [f]
        by_cases h0 : C.F₀ y = 0
        · simp only [h0, zero_mul, mul_zero, add_zero, Real.zero_rpow hp0.ne']
        · have hpos : 0 < C.F₀ y := lt_of_le_of_ne (C.F₀_nn y) (Ne.symm h0)
          have hpow : C.F₀ y * C.F₀ y ^ (e.p - 1) = C.F₀ y ^ e.p := by
            rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + (e.p - 1) ≠ 0),
              show 1 + (e.p - 1) = e.p by ring]
          calc c_t * (C.F₀ y * (1 + t * h_N y)) * C.F₀ y ^ (e.p - 1)
              = c_t * ((C.F₀ y * C.F₀ y ^ (e.p - 1)) * (1 + t * h_N y)) := by ring
            _ = c_t * (C.F₀ y ^ e.p * (1 + t * h_N y)) := by rw [hpow]
            _ = c_t * (C.F₀ y ^ e.p + t * (C.F₀ y ^ e.p * h_N y)) := by ring
      rw [hrew, integral_const_mul, integral_add hF₀_int (hF₀h_int.const_mul t), integral_const_mul,
        hF₀_int_one, hmean_zero, mul_zero, add_zero, mul_one]
    rw [hint_fF, abs_of_pos (mul_pos hsharp_pos hc_t_pos), mul_div_cancel_left₀ _ hsharp_pos.ne']
    have hct_ge2 : (1 + C_quad * B₀ ^ 2 * t ^ 2) ^ (-(1 / e.p)) ≤ c_t :=
      Real.rpow_le_rpow_of_nonpos hMt_pos hMt_le_quad (neg_nonpos.mpr (div_pos one_pos hp0).le)
    calc 1 - c_t ≤ 1 - (1 + C_quad * B₀ ^ 2 * t ^ 2) ^ (-(1 / e.p)) := by linarith
      _ ≤ (C_quad * B₀ ^ 2 * t ^ 2) / e.p := one_sub_inv_rpow_le hp (by positivity)
      _ = C_def * t ^ 2 := by dsimp only [C_def]; ring
  have hdist_ge : min ((c_dist * t) ^ s) (δ₀ ^ max 2 e.q) ≤
      powerDistanceAt e s (max 2 e.q) f C.G₀ := by
    refine powerDistanceAt_ge_of_near e C hδ₀_pos hδ₀ f _ fun lam x₀ hlam hlam_near hx₀_near => ?_
    let F_orb : Space n → ℝ := fun y => lam ^ ((n : ℝ) / e.p) * C.F₀ (lam • (y - x₀))
    have hF_orb_mem : MemLp F_orb (ENNReal.ofReal e.p) volume :=
      memLp_orbit_elem hp0 C.F₀_reg.meas hF_norm hlam x₀
    have hint_diff : Integrable (fun y : Space n => |(f - F_orb) y| ^ e.p) volume := by
      have h1 := (hf_mem.sub hF_orb_mem).integrable_norm_rpow hp_ne hp_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [Real.norm_eq_abs])
    have hpair_pt : ∀ y ∈ Qpos,
        (2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p ≤
          |(f - F_orb) y| ^ e.p + |(f - F_orb) (y + v_N)| ^ e.p := fun y hy => by
      have hy_neg : y + v_N ∈ Qneg := by
        have : y ∈ (fun z => z + v_N) ⁻¹' Qneg := by rwa [hshift_Q]
        exact this
      have hy_not_neg : y ∉ Qneg := Set.disjoint_left.mp hQ_disj hy
      have hyv_not_pos : y + v_N ∉ Qpos := Set.disjoint_right.mp hQ_disj hy_neg
      have hy_box := boxQ_norm_bounds n hn (hQpos_sub hy)
      have hyv_box := boxQ_norm_bounds n hn (hQneg_sub hy_neg)
      have hfy : f y = c_t * (C.F₀ y * (1 + t)) := by
        simp [f, h_N, hy, hy_not_neg]
      have hfyv : f (y + v_N) = c_t * (C.F₀ (y + v_N) * (1 - a_N * t)) := by
        simp only [f, h_N, Set.indicator_of_notMem hyv_not_pos, Set.indicator_of_mem hy_neg, zero_sub]
        ring
      have hdiff_f : f y - f (y + v_N) =
          c_t * (C.F₀ y - C.F₀ (y + v_N)) + c_t * t * (C.F₀ y + a_N * C.F₀ (y + v_N)) := by
        rw [hfy, hfyv]; ring
      have hF₀_lip_y : |C.F₀ y - C.F₀ (y + v_N)| ≤ C.L_rad * (1 / (2 * (N : ℝ))) := by
        have h := C.hF₀_lip y (y + v_N) (by linarith [hy_box.1]) (by linarith [hy_box.2])
          (by linarith [hyv_box.1]) (by linarith [hyv_box.2])
        simpa only [sub_add_cancel_left, norm_neg, hv_N_norm] using h
      have hForb_lip_y : |F_orb y - F_orb (y + v_N)| ≤ L_unif * (1 / (2 * (N : ℝ))) := by
        have h := hnear_lip lam x₀ y (y + v_N) hlam_near hx₀_near hy_box.1 hy_box.2 hyv_box.1 hyv_box.2
        simpa only [F_orb, sub_add_cancel_left, norm_neg, hv_N_norm] using h
      have hF₀_ge_y : C.m₀ ≤ C.F₀ y := C.hF₀_lo y (by linarith [hy_box.1]) (by linarith [hy_box.2])
      have hsum_ge : C.m₀ * t / 4 ≤ |(f - F_orb) y| + |(f - F_orb) (y + v_N)| := by
        have h1 : f y - f (y + v_N) - (F_orb y - F_orb (y + v_N)) ≤
            |(f - F_orb) y| + |(f - F_orb) (y + v_N)| := by
          have ha := le_abs_self ((f - F_orb) y)
          have hb := neg_le_abs ((f - F_orb) (y + v_N))
          dsimp only [Pi.sub_apply] at ha hb ⊢; linarith only [ha, hb]
        have h2 : c_t * t * (C.F₀ y + a_N * C.F₀ (y + v_N)) ≥ (2 / 3 : ℝ) * (C.m₀ * t) := by
          have hinner : C.m₀ ≤ C.F₀ y + a_N * C.F₀ (y + v_N) := by
            linarith only [hF₀_ge_y, mul_nonneg ha_N_pos.le (C.F₀_nn (y + v_N))]
          calc (2 / 3 : ℝ) * (C.m₀ * t) = (2 / 3 : ℝ) * t * C.m₀ := by ring
            _ ≤ c_t * t * (C.F₀ y + a_N * C.F₀ (y + v_N)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc_t_ge ht_pos.le) hinner C.hm₀_pos.le
                (mul_pos hc_t_pos ht_pos).le
        have h3 : -(c_t * (C.F₀ y - C.F₀ (y + v_N))) ≤ 2 * (C.L_rad * (1 / (2 * (N : ℝ)))) := by
          calc -(c_t * (C.F₀ y - C.F₀ (y + v_N)))
              = c_t * (-(C.F₀ y - C.F₀ (y + v_N))) := by ring
            _ ≤ c_t * |C.F₀ y - C.F₀ (y + v_N)| := mul_le_mul_of_nonneg_left (neg_le_abs _) hc_t_pos.le
            _ ≤ 2 * (C.L_rad * (1 / (2 * (N : ℝ)))) := mul_le_mul hc_t_le hF₀_lip_y (abs_nonneg _) (by norm_num)
        have h4 : F_orb y - F_orb (y + v_N) ≤ L_unif * (1 / (2 * (N : ℝ))) :=
          (le_abs_self _).trans hForb_lip_y
        have h5 : 0 ≤ L_unif * (1 / (2 * (N : ℝ))) :=
          mul_nonneg hL_unif_nn (div_nonneg zero_le_one (mul_nonneg zero_le_two hN_pos.le))
        have hmesh' : C.L_rad * (1 / (2 * (N : ℝ))) + L_unif * (1 / (2 * (N : ℝ))) ≤ C.m₀ * t / 16 := by
          rwa [add_mul] at hmesh
        have hmt_pos : 0 < C.m₀ * t := mul_pos C.hm₀_pos ht_pos
        linarith only [hdiff_f, h1, h2, h3, h4, hmesh', h5, hmt_pos]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_pos (mul_pos C.hm₀_pos ht_pos) (by norm_num)).le hsum_ge hp0.le)
        (Real.rpow_pos_of_pos two_pos _).le).trans (add_rpow_ge hp (abs_nonneg _) (abs_nonneg _))
    have hset_ge : (2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p * (V_Q / 2) ≤
        ∫ y in boxQ n hn 1 2, |(f - F_orb) y| ^ e.p := by
      rw [← hQ_union, setIntegral_union₀ hQ_disj.aedisjoint hQneg_m.nullMeasurableSet
        hint_diff.integrableOn hint_diff.integrableOn]
      have hshift_int : (∫ y in Qneg, |(f - F_orb) y| ^ e.p) =
          ∫ y in Qpos, |(f - F_orb) (y + v_N)| ^ e.p := by
        rw [← integral_indicator hQneg_m, ← integral_indicator hQpos_m,
          ← integral_add_right_eq_self (Qneg.indicator (fun y => |(f - F_orb) y| ^ e.p)) v_N]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have hmem : y + v_N ∈ Qneg ↔ y ∈ Qpos := by
          change y ∈ (fun z => z + v_N) ⁻¹' Qneg ↔ y ∈ Qpos
          rw [hshift_Q]
        by_cases hy : y ∈ Qpos
        · simp [hy, hmem.mpr hy]
        · simp [hy, mt hmem.mp hy]
      rw [hshift_int, ← integral_add hint_diff.integrableOn (hint_diff.comp_add_right v_N).integrableOn]
      calc (2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p * (V_Q / 2)
          = ∫ _y in Qpos, (2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_Qpos, mul_comm]
        _ ≤ ∫ y in Qpos, (|(f - F_orb) y| ^ e.p + |(f - F_orb) (y + v_N)| ^ e.p) :=
            setIntegral_mono_on (integrableOn_const (hs := ((measure_mono hQpos_sub).trans_lt hQ_top).ne))
              (hint_diff.integrableOn.add (hint_diff.comp_add_right v_N).integrableOn)
              hQpos_m hpair_pt
    have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - e.p) := (Real.rpow_pos_of_pos two_pos _).le
    have hmt_pos : (0 : ℝ) < C.m₀ * t / 4 := div_pos (mul_pos C.hm₀_pos ht_pos) (by norm_num)
    have hval_nn : 0 ≤ (2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p * (V_Q / 2) :=
      mul_nonneg (mul_nonneg h2p_nn (Real.rpow_pos_of_pos hmt_pos _).le) (half_pos hV_Q_pos).le
    have hlp := eLpNorm_toReal_ge_setIntegral hp0 (f - F_orb) (boxQ n hn 1 2)
      ((2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p * (V_Q / 2))
      hval_nn (hf_mem.sub hF_orb_mem) hset_ge
    have hlp_eq : ((2 : ℝ) ^ (1 - e.p) * (C.m₀ * t / 4) ^ e.p * (V_Q / 2)) ^ (1 / e.p) = c_dist * t := by
      rw [Real.mul_rpow (mul_nonneg h2p_nn (Real.rpow_pos_of_pos hmt_pos _).le) (half_pos hV_Q_pos).le,
        Real.mul_rpow h2p_nn (Real.rpow_pos_of_pos hmt_pos _).le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hmt_pos.le,
        mul_one_div_cancel hp0.ne', Real.rpow_one, mul_one_div]
      dsimp only [c_dist]; ring
    rw [hlp_eq] at hlp
    exact Real.rpow_le_rpow (mul_pos hc_dist_pos ht_pos).le hlp hs0.le
  refine ⟨f, C.G₀, hunit, hdef_le.trans_lt ?_⟩
  calc C_def * t ^ 2 < min (c * (c_dist * t) ^ s) (c * δ₀ ^ max 2 e.q) := lt_min ht_near ht_far
    _ = c * min ((c_dist * t) ^ s) (δ₀ ^ max 2 e.q) := (mul_min_of_nonneg _ _ hc.le).symm
    _ ≤ c * powerDistanceAt e s (max 2 e.q) f C.G₀ := mul_le_mul_of_nonneg_left hdist_ge hc.le

/-- **Main Theorem A (True HLS Power Sharpness in the first slot `p`):**
For EVERY `e : BareExponents n` with `IsLowOrder e` (`0 < α < n, α ≤ 2`, weighted OR unweighted,
superlinear OR sublinear `min P Q < 1`), EVERY `0 < s < max 2 e.p`, and EVERY `c > 0`, there
exist nonnegative unit `f, g` (`NonnegativeUnit e f g`) such that
`bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g`. -/
theorem hls_power_sharpness_p {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e)
    (s : ℝ) (hs0 : 0 < s) (hsp : s < max 2 e.p) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g := by
  obtain ⟨C⟩ := build_canonicalExtremizer e ho
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := orbit_G_separation e C
  rcases lt_or_ge 2 e.p with hp2 | hp2
  · rw [max_eq_right hp2.le] at hsp
    exact hls_power_sharpness_p_gt2 e C hδ₀_pos hδ₀ hs0 hsp hc
  · rw [max_eq_left hp2] at hsp
    exact hls_power_sharpness_p_le2 e C hδ₀_pos hδ₀ hs0 hsp hc

/-! ## Section 7: Symmetric `q`-Slot Sharpness & Combined Theorem + Axiom Audit -/

/-- **Main Theorem B (True HLS Power Sharpness in the second slot `q`):**
Symmetric counterpart of `hls_power_sharpness_p` via `swapExponents`. -/
theorem hls_power_sharpness_q {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e)
    (s : ℝ) (hs0 : 0 < s) (hsq : s < max 2 e.q) (c : ℝ) (hc : 0 < c) :
    ∃ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e (max 2 e.p) s f g := by
  obtain ⟨g, f, hunit, hlt⟩ := hls_power_sharpness_p (swapExponents e) ho s hs0 hsq c hc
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

/-- **Combined Full-Manifold HLS Power Sharpness (`max 2 p` and `max 2 q`, ALL `0 < α < n, α ≤ 2`,
weighted and unweighted, superlinear and sublinear `min P Q < 1`).** -/
theorem hls_power_sharpness {n : ℕ} (e : BareExponents n) (ho : IsLowOrder e) :
    (∀ s : ℝ, 0 < s → s < max 2 e.p → ∀ c > (0 : ℝ), ∃ f g, NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e s (max 2 e.q) f g) ∧
    (∀ s : ℝ, 0 < s → s < max 2 e.q → ∀ c > (0 : ℝ), ∃ f g, NonnegativeUnit e f g ∧
      bianchiEgnellDeficit e f g < c * powerDistanceAt e (max 2 e.p) s f g) :=
  ⟨fun s hs0 hsp c hc => hls_power_sharpness_p e ho s hs0 hsp c hc,
   fun s hs0 hsq c hc => hls_power_sharpness_q e ho s hs0 hsq c hc⟩

end HlsLean.PowerSharpness

/-! ## Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms HlsLean.PowerSharpness.NonnegativeUnit
#print axioms HlsLean.PowerSharpness.powerDistanceAt
#print axioms HlsLean.PowerSharpness.hls_power_sharpness_p
#print axioms HlsLean.PowerSharpness.hls_power_sharpness_q
#print axioms HlsLean.PowerSharpness.hls_power_sharpness
