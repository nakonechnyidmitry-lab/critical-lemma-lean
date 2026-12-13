import HlsLean.PureBareThm5Defs
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.SmallWeightAndStrip

/-!
# Transport of the small-weight quantities

The comparison lemmas use the existing change of exponent records. For
quantities written out as integrals in the bare theorems, the right side is
the expanded expression. The results at the end use only the two pure
dictionaries. No small-weight limit theorem is assumed.
-/

noncomputable section

open MeasureTheory Set Filter Topology HlsLean.PureBare
open scoped ENNReal RealInnerProductSpace InnerProductSpace InnerProduct

namespace HlsLean.PureBareThm5Equiv

open PureBareCoreEquiv (toBare theorem_0_stein_weiss_bound_and_lieb_existence)
open private real_and_complex_ext from HlsLean.Foundations.BareSurfaceExtras

variable {n : ℕ}

/-! ## Parameter and orbit comparisons -/

theorem totalWeight_eq (e : BareExponents n) :
    totalWeight e = SmallWeightAndStrip.totalWeight (toBare e) := rfl

theorem based_iff (e₀ e : BareExponents n) :
    based e₀ e ↔ SmallWeightAndStrip.based (toBare e₀) (toBare e) := Iff.rfl

theorem SmallWeightSeq_iff (e₀ : BareExponents n) (E : ℕ → BareExponents n) (b : ℝ) :
    SmallWeightSeq e₀ E b ↔
      Bare.IsUnweightedSymmetric (toBare e₀) ∧ b ∈ Icc (0 : ℝ) 1 ∧
      (∀ k, SmallWeightAndStrip.based (toBare e₀) (toBare (E k))) ∧
      (∀ k, Bare.IsWeighted (toBare (E k))) ∧
      Tendsto (fun k => SmallWeightAndStrip.totalWeight (toBare (E k))) atTop (𝓝 0) ∧
      Tendsto (fun k => (toBare (E k)).β / SmallWeightAndStrip.totalWeight (toBare (E k)))
        atTop (𝓝 b) := Iff.rfl

theorem CenteredPair_iff (e : BareExponents n) (F G : RF n) :
    CenteredPair e F G ↔
      Bare.IsUnweightedSymmetric (toBare e) ∧ Bare.IsBareExtremal (toBare e) F G ∧
      Bare.IsRadialDecreasing F ∧ Bare.IsRadialDecreasing G ∧
      (∫ x in Metric.closedBall (0 : X n) 1, |F x| ^ (toBare e).p) = 1 / 2 := Iff.rfl

theorem m_thm5_eq (e : BareExponents n) (F : RF n) :
    m_thm5 e F = fun x => F x ^ (toBare e).p := rfl

theorem w_thm5_eq (e : BareExponents n) (G : RF n) :
    w_thm5 e G = fun x => G x ^ (toBare e).q := rfl

theorem L_m_eq (m : RF n) (v : X n) : L_m m v = SmallWeightAndStrip.pin m v := rfl

theorem L_w_eq (w : RF n) (v : X n) : L_w w v = SmallWeightAndStrip.pin w v := rfl

theorem L_eq (m w : RF n) (v : X n) (b h : ℝ) :
    L m w v b h = b * SmallWeightAndStrip.pin m v h +
      (1 - b) * SmallWeightAndStrip.pin w v h := rfl

theorem dilation_eq (m : RF n) : dilation m = SmallWeightAndStrip.dilation m := rfl

theorem transAt_eq (m : RF n) (v : X n) :
    transAt m v = SmallWeightAndStrip.transAt m v := rfl

theorem D_sq_eq (m w : RF n) (v : X n) :
    D_sq m w v = SmallWeightAndStrip.transCost m w v := rfl

theorem q_w_eq (m w : RF n) (v : X n) (b : ℝ) :
    q_w m w v b = SmallWeightAndStrip.q_w m w v b := rfl

theorem g_thm5_eq (m w : RF n) (v : X n) (b : ℝ) :
    g_thm5 m w v b = sInf (SmallWeightAndStrip.q_w m w v b '' Ioi 0) := rfl

theorem I_m_eq (m : RF n) (v : X n) :
    I_m m v = ∫ x, -deriv (fun t : ℝ => m (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2) := rfl

theorem I_w_eq (w : RF n) (v : X n) :
    I_w w v = ∫ x, -deriv (fun t : ℝ => w (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2) := rfl

theorem N_slot_eq (m : RF n) (v : X n) :
    N_slot m v = ∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2 := rfl

theorem N_eq (m w : RF n) (v : X n) :
    N m w v = (∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2) +
      (∫ x, deriv (fun t : ℝ => √(w (x + t • v))) 0 ^ 2) := rfl

theorem ℓ_thm5_eq (m w : RF n) (v : X n) (b : ℝ) :
    ℓ_thm5 m w v b =
      (b * (∫ x, -deriv (fun t : ℝ => m (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2)) +
       (1 - b) * (∫ x, -deriv (fun t : ℝ => w (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖^2))) /
      (2 * ((∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2) +
        (∫ x, deriv (fun t : ℝ => √(w (x + t • v))) 0 ^ 2))) := rfl

theorem conformal_eq : conformal (n := n) = SmallWeightAndStrip.conformal := rfl

theorem H_n_eq (n : ℕ) : H_n n = SmallWeightAndStrip.angularOverlap n := rfl

theorem Q_n_eq (n : ℕ) :
    Q_n n = Stability.slopeQuotient (Foundations.StabilityFull.overlapH n) := rfl

theorem conformalSlope_eq (n : ℕ) : conformalSlope n = Stability.loc n := rfl

/-! ## The degree-one block, including the odd line -/

theorem firstSpace_eq (μ : Measure (X n)) :
    firstSpace μ = Submodule.span ℝ {h : Lp ℝ 2 μ |
      if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
      else ∃ l : X n, l ≠ 0 ∧ ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l, x⟫_ℝ} := rfl

theorem C₁Norm_eq {μ ν : Measure (X n)} (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) :
    C₁Norm C = ‖(C†).comp (firstSpace μ).subtypeL‖ := rfl

theorem AngularData_iff (d : BareExponents n) (r z : ℝ) :
    AngularData d r z ↔
    let e := toBare d
    ∃ U V F G : RF n, Bare.IsBarePotentialSystem e U V ∧ Bare.IsBareExtremal e F G ∧
      Bare.IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (X n),
        (let m := ∫ x, U x ^ (e.P + 1)
         μ = volume.withDensity (fun x => (ENNReal.ofReal m)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
         ν = volume.withDensity (fun y => (ENNReal.ofReal m)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x =
            (∫ y, Bare.swKernel n e.α e.β e.γ x y * (V y ^ e.Q * k y)) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let W := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ := ‖(C†).comp W.subtypeL‖
          let c₀ := √((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ W, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧ C ((C†) x) = σ ^ 2 • x) ∧
          let J := Submodule.span ℝ {h : Lp ℝ 2 μ |
            if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
            else ∃ l : X n, l ≠ 0 ∧ ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l, x⟫_ℝ}
          J ≤ W ∧ r = σ ∧ z = ‖(C†).comp J.subtypeL‖ := Iff.rfl

theorem angularGap_eq (e : BareExponents n) (z : ℝ) :
    angularGap e z = 1 - (toBare e).P * (toBare e).Q * z ^ 2 := rfl

theorem d_thm5_eq : d_thm5 = Stability.dq := rfl

theorem angularSlope_eq (e : BareExponents n) (Λ : ℝ) :
    angularSlope e Λ = Λ * (1 / Stability.dq (toBare e).p + 1 / Stability.dq (toBare e).q) := rfl

/-! ## Scalar classes

Compare the sets of costs before taking their infima. Phase rigidity
supplies the signs or phases. In the reverse direction the pairing is
bilinear, so the two constant multipliers preserve its absolute value.
-/

theorem unitInputs_iff (e : BareExponents n) (f g : RF n) :
    UnitNonneg e f g ↔ SmallWeightAndStrip.unitInputs (toBare e) f g := Iff.rfl

theorem ratioSet_eq {A : Type} (u : A → A → Prop) (δ D : A → A → ℝ) (S : Set ℝ) :
    ratioSet u δ D S = {a | ∃ f g, u f g ∧ 0 < D f g ∧ D f g ∈ S ∧ a = δ f g / D f g} := rfl

theorem ratios_eq (e : BareExponents n) :
    ratios e = SmallWeightAndStrip.ratios (toBare e) := rfl

theorem localRatio_eq (R : Set ℝ → Set ℝ) :
    localRatio R = liminf (fun r : ℝ => sInf (R (Iic (r^2)))) (𝓝[>] 0) := rfl

private theorem sign_norm {u : ℝ} (hu : u ∈ ({-1, 1} : Set ℝ)) : ‖u‖ = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl <;> simp

private theorem signed_ext {e : BareExponents n} {F G : RF n} (ho : IsBareExtremal e F G)
    {u v : ℝ} (hu : u ∈ ({-1, 1} : Set ℝ)) (hv : v ∈ ({-1, 1} : Set ℝ)) :
    IsBareExtremalReal e (fun x => u * F x) (fun y => v * G y) := by
  have h : IsBareExtremalReal e F G := (real_and_complex_ext (e := toBare e) ho).1
  have pair : swFunctional n e.α e.β e.γ (fun x => u * F x) (fun y => v * G y) =
      (u * v) * swFunctional n e.α e.β e.γ F G := by
    unfold swFunctional
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  refine ⟨aemeasurable_const.mul h.1, aemeasurable_const.mul h.2.1, ?_, ?_, ?_⟩
  · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [norm_mul, sign_norm hu, one_mul])).trans h.2.2.1
  · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun y => by
      rw [norm_mul, sign_norm hv, one_mul])).trans h.2.2.2.1
  · rw [pair, ← ofReal_norm, norm_mul, norm_mul, sign_norm hu, sign_norm hv,
      one_mul, one_mul, ofReal_norm, h.2.2.2.2]

private theorem phased_ext {e : BareExponents n} {F G : RF n} (ho : IsBareExtremal e F G)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    IsBareExtremalComplex e (fun x => u * F x) (fun y => v * G y) := by
  have h : IsBareExtremalComplex e (fun x => F x) (fun y => G y) :=
    (real_and_complex_ext (e := toBare e) ho).2
  have pair : swFunctionalComplex e (fun x => u * F x) (fun y => v * G y) =
      (u * v) * swFunctionalComplex e (fun x => F x) (fun y => G y) := by
    unfold swFunctionalComplex prodC
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  refine ⟨aemeasurable_const.mul h.1, aemeasurable_const.mul h.2.1, ?_, ?_, ?_⟩
  · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [norm_mul, hu, one_mul])).trans h.2.2.1
  · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun y => by
      rw [norm_mul, hv, one_mul])).trans h.2.2.2.1
  · rw [pair, ← ofReal_norm, norm_mul, norm_mul, hu, hv, one_mul, one_mul,
      ofReal_norm, h.2.2.2.2]

open Stability (mazur mazurDistSq)

private theorem cost_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f F G : X n → A} {p : ℝ} (h : F =ᵐ[volume] G) :
    mazurDistSq volume p f F = mazurDistSq volume p f G := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem bareMazurDistSqReal_eq (e : BareExponents n) (f g : RF n) :
    bareMazurDistSqReal e f g = ComplexExt.signedRealMazurDistSq (toBare e) f g := by
  unfold bareMazurDistSqReal ComplexExt.signedRealMazurDistSq
  apply congrArg sInf
  ext d
  have cost (F G : RF n) :
      (∫ x, (bareMazurMap e.p (f x) - bareMazurMap e.p (F x)) ^ 2) +
      (∫ y, (bareMazurMap e.q (g y) - bareMazurMap e.q (G y)) ^ 2) =
      mazurDistSq volume e.p f F + mazurDistSq volume e.q g G := by
    simp only [mazurDistSq, mazur, Stability.radial, Real.norm_eq_abs, sq_abs,
      smul_eq_mul, bareMazurMap]
  constructor
  · rintro ⟨F,G,h,rfl⟩
    obtain ⟨o,u,v,hu,hv,a,b⟩ := ComplexExt.real_extremal_sign_rigidity (toBare e) h
    exact ⟨_,_,u,v,o,hu,hv,(cost F G).trans (congrArg₂ (· + ·) (cost_congr a) (cost_congr b))⟩
  · rintro ⟨F,G,u,v,h,hu,hv,rfl⟩
    exact ⟨_,_,signed_ext (e := e) h hu hv,(cost _ _).symm⟩

theorem bareMazurDistSqComplex_eq (e : BareExponents n) (f g : CF n) :
    bareMazurDistSqComplex e f g = ComplexExt.complexMazurDistSq (toBare e) f g := by
  unfold bareMazurDistSqComplex ComplexExt.complexMazurDistSq
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨F,G,h,rfl⟩
    obtain ⟨o,u,v,hu,hv,a,b⟩ := ComplexExt.complex_extremal_phase_rigidity (toBare e) h
    exact ⟨_,_,u,v,o,hu,hv,congrArg₂ (· + ·)
      (cost_congr (f := f) (p := e.p) a) (cost_congr (f := g) (p := e.q) b)⟩
  · rintro ⟨F,G,u,v,h,hu,hv,rfl⟩
    exact ⟨_,_,phased_ext (e := e) h hu hv,rfl⟩

theorem ratiosReal_eq (e : BareExponents n) :
    ratiosReal e = fun S => {a | ∃ f g : RF n,
      (AEMeasurable f volume ∧ AEMeasurable g volume ∧
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1) ∧
      let D := ComplexExt.signedRealMazurDistSq (toBare e) f g
      0 < D ∧ D ∈ S ∧ a = Bare.bianchiEgnellDeficit (toBare e) f g / D} := by
  funext S
  ext a
  simp only [ratiosReal, ratioSet, mem_ofPred_eq, bareMazurDistSqReal_eq]
  refine exists_congr fun f => exists_congr fun g => and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨x,y,p,q⟩
    exact ⟨x.aemeasurable,y.aemeasurable,p,q⟩
  · rintro ⟨x,y,p,q⟩
    exact ⟨⟨x.aestronglyMeasurable,p.trans_lt ENNReal.one_lt_top⟩,
      ⟨y.aestronglyMeasurable,q.trans_lt ENNReal.one_lt_top⟩,p,q⟩

theorem ratiosComplex_eq (e : BareExponents n) :
    ratiosComplex e = fun S => {a | ∃ f g : CF n,
      (AEMeasurable f volume ∧ AEMeasurable g volume ∧
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1) ∧
      let D := ComplexExt.complexMazurDistSq (toBare e) f g
      0 < D ∧ D ∈ S ∧ a = ComplexExt.complexDeficit (toBare e) f g / D} := by
  funext S
  ext a
  simp only [ratiosComplex, ratioSet, mem_ofPred_eq, bareMazurDistSqComplex_eq]
  refine exists_congr fun f => exists_congr fun g => and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨x,y,p,q⟩
    exact ⟨x.aemeasurable,y.aemeasurable,p,q⟩
  · rintro ⟨x,y,p,q⟩
    exact ⟨⟨x.aestronglyMeasurable,p.trans_lt ENNReal.one_lt_top⟩,
      ⟨y.aestronglyMeasurable,q.trans_lt ENNReal.one_lt_top⟩,p,q⟩

theorem ratioFamilies_eq (e : BareExponents n) :
    ratioFamilies e =
      {SmallWeightAndStrip.ratios (toBare e),
       fun S => {a | ∃ f g : RF n,
        (AEMeasurable f volume ∧ AEMeasurable g volume ∧
          eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1) ∧
        let D := ComplexExt.signedRealMazurDistSq (toBare e) f g
        0 < D ∧ D ∈ S ∧ a = Bare.bianchiEgnellDeficit (toBare e) f g / D},
       fun S => {a | ∃ f g : CF n,
        (AEMeasurable f volume ∧ AEMeasurable g volume ∧
          eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1) ∧
        let D := ComplexExt.complexMazurDistSq (toBare e) f g
        0 < D ∧ D ∈ S ∧ a = ComplexExt.complexDeficit (toBare e) f g / D}} := by
  rw [ratioFamilies, ratios_eq, ratiosReal_eq, ratiosComplex_eq]

/-! ## Comparison on the nonnegative unit sphere -/

private theorem mem_unit {A : Type} [NormedAddCommGroup A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] {p : ℝ} {f : X n → A}
    (m : AEMeasurable f volume) (h : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    MemLp f (ENNReal.ofReal p) volume :=
  ⟨m.aestronglyMeasurable, h.trans_lt ENNReal.one_lt_top⟩

private theorem embed {p : ℝ} {f : RF n} (m : AEMeasurable f volume)
    (h : eLpNorm f (ENNReal.ofReal p) volume = 1) :
    MemLp (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume ∧
    eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) volume = 1 := by
  have t := (eLpNorm_congr_norm_ae (ae_of_all volume fun x => Complex.norm_real (f x))).trans h
  exact ⟨mem_unit (Complex.continuous_ofReal.measurable.comp_aemeasurable m) t, t⟩

private theorem cast_cost (p : ℝ) (f F : RF n) :
    mazurDistSq volume p (fun x => (f x : ℂ)) (fun x => (F x : ℂ)) =
      ∫ x, (bareMazurMap p (f x) - bareMazurMap p (F x)) ^ 2 := by
  have cast (t : ℝ) : mazur p (t : ℂ) = (bareMazurMap p t : ℂ) := by
    simp only [mazur, Stability.radial, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs,
      bareMazurMap, Complex.ofReal_mul]
  simp only [mazurDistSq, cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Taking moduli is contractive for the Mazur cost. -/
private theorem slot_bound {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : ℝ} (hp : 0 < p) {f F : RF n} {u U : X n → A}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hU : MemLp U (ENNReal.ofReal p) volume)
    (a : ∀ᵐ x, ‖u x‖ = f x) (b : ∀ᵐ x, ‖U x‖ = F x) :
    (∫ x, (bareMazurMap p (f x) - bareMazurMap p (F x)) ^ 2) ≤
      mazurDistSq volume p u U := by
  have hsub := (Stability.radial_mem hp two_pos hu).sub (Stability.radial_mem hp two_pos hU)
  have hi : Integrable (fun x => ‖mazur p (u x) - mazur p (U x)‖ ^ 2) := by
    simpa only [Pi.sub_apply, Real.rpow_two, mazur] using Stability.moment_int two_pos hsub
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
  filter_upwards [a,b] with x hx hy
  have eq (z : A) : bareMazurMap p ‖z‖ = ‖mazur p z‖ := by
    exact (SmallWeightAndStrip.mazur_power hp (norm_nonneg z)).trans
      (Stability.norm_radial (half_pos hp) z).symm
  rw [← hx, ← hy, eq, eq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

theorem nonnegative_distances {e : BareExponents n} {f g : RF n} (h : UnitNonneg e f g) :
    bareMazurDistSqReal e f g = bareMazurDistSq e f g ∧
    bareMazurDistSqComplex e (fun x => f x) (fun y => g y) = bareMazurDistSq e f g := by
  obtain ⟨F,G,o,_⟩ := (theorem_0_stein_weiss_bound_and_lieb_existence e).2.2
  obtain ⟨r,c⟩ := real_and_complex_ext (e := toBare e) o
  obtain ⟨a,b,i,j,p,q⟩ := h
  have af : ∀ᵐ x, ‖f x‖ = f x := i.mono fun _ => Real.norm_of_nonneg
  have ag : ∀ᵐ x, ‖g x‖ = g x := j.mono fun _ => Real.norm_of_nonneg
  constructor
  · unfold bareMazurDistSqReal bareMazurDistSq
    apply le_antisymm
    · refine le_csInf ⟨_, F, G, o, rfl⟩ ?_
      rintro _ ⟨H,K,k,rfl⟩
      refine csInf_le ?_ ⟨H,K,(real_and_complex_ext (e := toBare e) k).1,rfl⟩
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,_,rfl⟩
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · refine le_csInf ⟨_, F, G, r, rfl⟩ ?_
      rintro _ ⟨H,K,k,rfl⟩
      have z := (ComplexExt.real_extremal_sign_rigidity (toBare e) k).1
      refine (SmallWeightAndStrip.dist_le_comparison (f := f) (g := g) z).trans ?_
      have u := slot_bound e.p_pos (mem_unit a p) (mem_unit k.1 k.2.2.1) af
        (ae_of_all _ fun x => Real.norm_eq_abs (H x))
      have v := slot_bound e.q_pos (mem_unit b q) (mem_unit k.2.1 k.2.2.2.1) ag
        (ae_of_all _ fun y => Real.norm_eq_abs (K y))
      simp only [mazurDistSq, mazur, Stability.radial, Real.norm_eq_abs, sq_abs,
        smul_eq_mul, bareMazurMap] at u v
      exact add_le_add u v
  · unfold bareMazurDistSqComplex bareMazurDistSq
    apply le_antisymm
    · refine le_csInf ⟨_, F, G, o, rfl⟩ ?_
      rintro _ ⟨H,K,k,rfl⟩
      refine csInf_le ?_ ⟨_,_,(real_and_complex_ext (e := toBare e) k).2,?_⟩
      · refine ⟨0,?_⟩
        rintro _ ⟨_,_,_,rfl⟩
        exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      · exact (congrArg₂ (· + ·) (cast_cost e.p f H) (cast_cost e.q g K)).symm
    · refine le_csInf ⟨_, _, _, c, rfl⟩ ?_
      rintro _ ⟨H,K,k,rfl⟩
      have z := (ComplexExt.complex_extremal_phase_rigidity (toBare e) k).1
      refine (SmallWeightAndStrip.dist_le_comparison (f := f) (g := g) z).trans ?_
      exact add_le_add
        (slot_bound e.p_pos (embed a p).1 (mem_unit k.1 k.2.2.1)
          (af.mono fun x hx => (Complex.norm_real _).trans hx) (ae_of_all _ fun _ => rfl))
        (slot_bound e.q_pos (embed b q).1 (mem_unit k.2.1 k.2.2.2.1)
          (ag.mono fun y hy => (Complex.norm_real _).trans hy) (ae_of_all _ fun _ => rfl))

private theorem embed_deficit {e : BareExponents n} {f g : RF n} (h : UnitR e f g) :
    bianchiEgnellDeficitComplex e (fun x => f x) (fun y => g y) = bianchiEgnellDeficit e f g := by
  unfold bianchiEgnellDeficitComplex bianchiEgnellDeficit
  rw [PureBareCoreEquiv.swFunctionalComplex_eq, ComplexExt.norm_swFunctionalComplex_ofReal (toBare e)
    (ComplexExt.swProd_real_integrable_of_memLp (toBare e) h.1 h.2.1)]
  rfl

theorem ratios_subset (e : BareExponents n) (S : Set ℝ) :
    ratios e S ⊆ ratiosReal e S ∧ ratios e S ⊆ ratiosComplex e S := by
  have real {f g} (h : UnitNonneg e f g) : UnitR e f g :=
    ⟨mem_unit h.1 h.2.2.2.2.1, mem_unit h.2.1 h.2.2.2.2.2, h.2.2.2.2⟩
  constructor
  · rintro _ ⟨f,g,u,d,v,rfl⟩
    refine ⟨f,g,real u,?_⟩
    rw [(nonnegative_distances u).1]
    exact ⟨d,v,rfl⟩
  · rintro _ ⟨f,g,u,d,v,rfl⟩
    obtain ⟨hf,p⟩ := embed u.1 u.2.2.2.2.1
    obtain ⟨hg,q⟩ := embed u.2.1 u.2.2.2.2.2
    refine ⟨_,_,⟨hf,hg,p,q⟩,?_⟩
    rw [(nonnegative_distances u).2, embed_deficit (real u)]
    exact ⟨d,v,rfl⟩

private theorem complex_nonneg {e : BareExponents n} {f g : CF n} (h : UnitC e f g) :
    0 ≤ bianchiEgnellDeficitComplex e f g :=
  sub_nonneg.mpr ((div_le_one (ComplexExt.sharpSWConstant_toReal_pos (toBare e))).mpr
    (ComplexExt.norm_swFunctionalComplex_le_sharp_of_unit (toBare e) h.1 h.2.1 h.2.2.1 h.2.2.2))

private theorem real_nonneg {e : BareExponents n} {f g : RF n} (h : UnitR e f g) :
    0 ≤ bianchiEgnellDeficitReal e f g := by
  obtain ⟨a,p⟩ := embed h.1.aemeasurable h.2.2.1
  obtain ⟨b,q⟩ := embed h.2.1.aemeasurable h.2.2.2
  rw [bianchiEgnellDeficitReal, ← embed_deficit h]
  exact complex_nonneg ⟨a,b,p,q⟩

/-! ## Real infima and the extended-real coefficients -/

private theorem inf_window {A : Type} (u : A → A → Prop) (δ D : A → A → ℝ)
    (S W : Set ℝ) (cut : ∀ d : ℝ, √d ∈ W ↔ d ∈ S)
    (ne : (ratioSet u δ D S).Nonempty) (bd : BddBelow (ratioSet u δ D S)) :
    sInf (stabilityRatios u δ D W) = ((sInf (ratioSet u δ D S) : ℝ) : EReal) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,p,q⟩ := EReal.exists_between_coe_real h
    apply (EReal.coe_lt_coe_iff.mp p).not_ge
    apply le_csInf ne
    rintro _ ⟨f,g,a,b,c,rfl⟩
    exact EReal.coe_le_coe_iff.mp (q.le.trans (sInf_le ⟨f,g,a,b,(cut _).mpr c,rfl⟩))
  · apply le_sInf
    rintro _ ⟨f,g,a,b,c,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le bd ⟨f,g,a,b,(cut _).mp c,rfl⟩)

/-- Every punctured window contains a nonnegative comparison. Consequently
there is a real limit of the infima, also in the other two scalar classes. -/
private theorem coefficients {A : Type} (e : BareExponents n)
    (u : A → A → Prop) (δ D : A → A → ℝ)
    (inc : ∀ S, ratios e S ⊆ ratioSet u δ D S)
    (pos : ∀ {f g}, u f g → 0 ≤ δ f g) :
    let R := ratioSet u δ D
    globalCoefficient u δ D = ((sInf (R univ) : ℝ) : EReal) ∧
    localCoefficient u δ D = (localRatio R : EReal) ∧
    Tendsto (fun r : ℝ => sInf (R (Iic (r^2)))) (𝓝[>] 0) (𝓝 (localRatio R)) ∧
    0 ≤ sInf (R univ) ∧ sInf (R univ) ≤ sInf (ratios e univ) := by
  intro R
  let cost := fun r : ℝ => sInf (R (Iic (r^2)))
  have bd (S) : BddBelow (R S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,h,d,_,rfl⟩
    exact div_nonneg (pos h) d.le
  have mono : Monotone R := by
    intro S T st
    rintro _ ⟨f,g,h,d,v,rfl⟩
    exact ⟨f,g,h,d,st v,rfl⟩
  have test {r : ℝ} (p : 0 < r) : (ratios e (Iic (r^2))).Nonempty := by
    obtain ⟨f,g,h,_,d,v⟩ := SmallWeightAndStrip.comparisons (toBare e) p
    exact ⟨_,f,g,h,d,v.le,rfl⟩
  have ne {r : ℝ} (p : 0 < r) := (test p).mono (inc _)
  have all : (ratios e univ).Nonempty := by
    obtain ⟨_,f,g,h,d,_,rfl⟩ := test zero_lt_one
    exact ⟨_,f,g,h,d,mem_univ _,rfl⟩
  have bound : BddAbove (cost '' Ioi 0) := by
    refine ⟨4,?_⟩
    rintro _ ⟨r,p,rfl⟩
    obtain ⟨a,ha⟩ := test p
    exact (csInf_le (bd _) (inc _ ha)).trans
      (SmallWeightAndStrip.ratio_bounds (e := toBare e) ha).2
  have lim : Tendsto cost (𝓝[>] 0) (𝓝 (sSup (cost '' Ioi 0))) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨_,⟨r,pr,rfl⟩,hr⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image cost) hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (mem_Ioi.mp pr))] with s ps sr
      apply hr.trans_le
      exact le_csInf (ne ps) fun _ v => csInf_le (bd _)
        (mono (Iic_subset_Iic.mpr (pow_le_pow_left₀ (mem_Ioi.mp ps).le sr.le 2)) v)
    · intro y hy
      filter_upwards [self_mem_nhdsWithin] with s ps
      exact (le_csSup bound ⟨s,ps,rfl⟩).trans_lt hy
  have t : Tendsto cost (𝓝[>] 0) (𝓝 (localRatio R)) := by
    unfold localRatio
    rw [show liminf (fun r : ℝ => sInf (R (Iic (r^2)))) (𝓝[>] 0) = _ from lim.liminf_eq]
    exact lim
  have a := all.mono (inc univ)
  refine ⟨inf_window u δ D univ univ (fun _ => iff_of_true (mem_univ _) (mem_univ _))
    a (bd _), ?_, t, ?_, le_csInf all fun _ h => csInf_le (bd _) (inc _ h)⟩
  · have c : Tendsto (fun r : ℝ => sInf (stabilityRatios u δ D (Iic r)))
        (𝓝[>] 0) (𝓝 (localRatio R : EReal)) := by
      refine (EReal.tendsto_coe.mpr t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r p
      exact (inf_window u δ D (Iic (r^2)) (Iic r)
        (fun _ => Real.sqrt_le_left (mem_Ioi.mp p).le) (ne p) (bd _)).symm
    exact c.liminf_eq
  · apply le_csInf a
    rintro _ ⟨_,_,h,d,_,rfl⟩
    exact div_nonneg (pos h) d.le

private theorem nonnegative_coefficients (e : BareExponents n) :
    c_best e = ((sInf (ratios e univ) : ℝ) : EReal) ∧ c_loc e = (localRatio (ratios e) : EReal) := by
  have a := coefficients e (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
    (fun _ => Subset.rfl) (fun h => SmallWeightAndStrip.deficit_nonneg (e := toBare e) h)
  exact ⟨a.1,a.2.1⟩

theorem c_best_eq (e : BareExponents n) :
    c_best e = (SmallWeightAndStrip.c_best (toBare e) : EReal) :=
  (nonnegative_coefficients e).1

theorem c_loc_eq (e : BareExponents n) :
    c_loc e = (SmallWeightAndStrip.c_loc (toBare e) : EReal) :=
  (nonnegative_coefficients e).2.trans
    (congrArg Real.toEReal (SmallWeightAndStrip.local_limit (toBare e)).liminf_eq)

theorem c_best_toReal (e : BareExponents n) :
    (c_best e).toReal = SmallWeightAndStrip.c_best (toBare e) := by rw [c_best_eq, EReal.toReal_coe]

theorem c_loc_toReal (e : BareExponents n) :
    (c_loc e).toReal = SmallWeightAndStrip.c_loc (toBare e) := by rw [c_loc_eq, EReal.toReal_coe]

private theorem signed_coefficients (e : BareExponents n) :
    c_bestReal e = ((sInf (ratiosReal e univ) : ℝ) : EReal) ∧
    c_locReal e = (localRatio (ratiosReal e) : EReal) ∧
    0 ≤ sInf (ratiosReal e univ) ∧ sInf (ratiosReal e univ) ≤ sInf (ratios e univ) := by
  have a := coefficients e (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
    (fun S => (ratios_subset e S).1) real_nonneg
  exact ⟨a.1,a.2.1,a.2.2.2⟩

private theorem complex_coefficients (e : BareExponents n) :
    c_bestComplex e = ((sInf (ratiosComplex e univ) : ℝ) : EReal) ∧
    c_locComplex e = (localRatio (ratiosComplex e) : EReal) ∧
    0 ≤ sInf (ratiosComplex e univ) ∧ sInf (ratiosComplex e univ) ≤ sInf (ratios e univ) := by
  have a := coefficients e (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
    (fun S => (ratios_subset e S).2) complex_nonneg
  exact ⟨a.1,a.2.1,a.2.2.2⟩

theorem c_bestReal_eq (e : BareExponents n) :
    c_bestReal e = ((sInf (ratiosReal e univ) : ℝ) : EReal) := (signed_coefficients e).1

theorem c_locReal_eq (e : BareExponents n) :
    c_locReal e = (localRatio (ratiosReal e) : EReal) := (signed_coefficients e).2.1

theorem c_bestComplex_eq (e : BareExponents n) :
    c_bestComplex e = ((sInf (ratiosComplex e univ) : ℝ) : EReal) := (complex_coefficients e).1

theorem c_locComplex_eq (e : BareExponents n) :
    c_locComplex e = (localRatio (ratiosComplex e) : EReal) := (complex_coefficients e).2.1

/-! ## The two descriptions of the centered orbit -/

theorem centered_mass {e : BareExponents n} {F G : RF n} (c : CenteredPair e F G) :
    (∫ x, m_thm5 e F x) = 1 ∧ (∫ x, w_thm5 e G x) = 1 ∧
    (∫ x in Metric.closedBall 0 1, m_thm5 e F x) = 1 / 2 := by
  obtain ⟨_,⟨a,b,i,j,p,q,_⟩,_,_,med⟩ := c
  have u : m_thm5 e F =ᵐ[volume] fun x => |F x| ^ e.p :=
    i.mono fun _ hx => congrArg (fun t : ℝ => t ^ e.p) (abs_of_nonneg hx).symm
  have v : w_thm5 e G =ᵐ[volume] fun x => |G x| ^ e.q :=
    j.mono fun _ hx => congrArg (fun t : ℝ => t ^ e.q) (abs_of_nonneg hx).symm
  exact ⟨(integral_congr_ae u).trans ((Bare.eLpNorm_eq_one_iff_memLp_integral e.p_pos a).mp p).2,
    (integral_congr_ae v).trans ((Bare.eLpNorm_eq_one_iff_memLp_integral e.q_pos b).mp q).2,
    (integral_congr_ae (u.filter_mono ae_restrict_le)).trans med⟩

private theorem translated_slot {F : RF n} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (rad : IsRadialDecreasing F) (a : ∀ᵐ x, 0 ≤ F x) (v : X n) (h : ℝ) :
    transAt (fun x => F x ^ p) v h r =
      ∫ x, (bareMazurMap p (F (x + h • v)) -
        bareMazurMap p (r ^ (-(n : ℝ) / p) * F (r⁻¹ • x))) ^ 2 := by
  have even (x : X n) : F (-x) ^ p = F x ^ p := by rw [rad.1 _ _ (norm_neg x)]
  have root {y : ℝ} (hy : 0 ≤ y) : √(y ^ p) = bareMazurMap p y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy, mul_one_div]
    exact (SmallWeightAndStrip.mazur_power hp hy).symm
  rw [transAt_add (m := fun x => F x ^ p) even]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right volume (h • v)).quasiMeasurePreserving.ae a,
    (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hr).ne').ae a] with x hx hy
  have scale : (r ^ (-(n : ℝ) / p) * F (r⁻¹ • x)) ^ p = (r^n)⁻¹ * F (r⁻¹ • x) ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hy, ← Real.rpow_mul hr.le,
      div_mul_cancel₀ _ hp.ne', Real.rpow_neg hr.le, Real.rpow_natCast]
  dsimp only [dilation]
  rw [root hx, ← scale, root (mul_nonneg (Real.rpow_nonneg hr.le _) hy)]

/-- The translated input pair and a single centered positive dilation in Mazur coordinates. -/
theorem D_sq_mazur {e : BareExponents n} {F G : RF n} (c : CenteredPair e F G)
    (v : X n) (h : ℝ) :
    D_sq (m_thm5 e F) (w_thm5 e G) v h = sInf ((fun r : ℝ =>
      (∫ x, (bareMazurMap e.p (F (x + h • v)) -
        bareMazurMap e.p (r ^ (-(n : ℝ) / e.p) * F (r⁻¹ • x))) ^ 2) +
      (∫ x, (bareMazurMap e.q (G (x + h • v)) -
        bareMazurMap e.q (r ^ (-(n : ℝ) / e.q) * G (r⁻¹ • x))) ^ 2)) '' Ioi 0) := by
  obtain ⟨_,o,f,g,_⟩ := c
  apply congrArg sInf
  apply Set.image_congr
  intro r hr
  exact congrArg₂ (· + ·) (translated_slot e.p_pos hr f o.2.2.1 v h)
    (translated_slot e.q_pos hr g o.2.2.2.1 v h)

/-! ## Pure statements for all three fields -/

theorem ratioFamilies_forall (e : BareExponents n) (P : ℝ → ℝ → Prop) :
    (∀ R ∈ ratioFamilies e, P (sInf (R univ)) (localRatio R)) ↔
      P (c_best e).toReal (c_loc e).toReal ∧
      P (c_bestReal e).toReal (c_locReal e).toReal ∧
      P (c_bestComplex e).toReal (c_locComplex e).toReal := by
  simp only [ratioFamilies, forall_mem_insert, forall_mem_singleton,
    (nonnegative_coefficients e).1, (nonnegative_coefficients e).2,
    c_bestReal_eq, c_locReal_eq, c_bestComplex_eq, c_locComplex_eq, EReal.toReal_coe]

/-- Use the first projection for the global limit and the second for the local limit. -/
theorem coefficient_limits_iff (E : ℕ → BareExponents n) (φ : ℝ → ℝ → ℝ) (a : ℝ) :
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ R ∈ ratioFamilies (E k),
      |φ (sInf (R univ)) (localRatio R) / totalWeight (E k) - a| < ε) ↔
    Tendsto (fun k => φ (c_best (E k)).toReal (c_loc (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a) ∧
    Tendsto (fun k => φ (c_bestReal (E k)).toReal (c_locReal (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a) ∧
    Tendsto (fun k => φ (c_bestComplex (E k)).toReal (c_locComplex (E k)).toReal /
      totalWeight (E k)) atTop (𝓝 a) := by
  have step (ε : ℝ) (k : ℕ) := ratioFamilies_forall (E k)
    (fun x y => |φ x y / totalWeight (E k) - a| < ε)
  simp only [Metric.tendsto_nhds, Real.dist_eq]
  constructor
  · intro h
    exact ⟨fun ε p => (h ε p).mono fun k hk => ((step ε k).mp hk).1,
      fun ε p => (h ε p).mono fun k hk => ((step ε k).mp hk).2.1,
      fun ε p => (h ε p).mono fun k hk => ((step ε k).mp hk).2.2⟩
  · rintro ⟨h,g,f⟩ ε p
    exact ((h ε p).and ((g ε p).and (f ε p))).mono fun k hk => (step ε k).mpr hk

theorem firstSpace_one (μ : Measure (X 1)) :
    firstSpace μ = Submodule.span ℝ {h : Lp ℝ 2 μ | ∀ᵐ x ∂volume, h (-x) = -h x} := by
  simp only [firstSpace, ite_true]

theorem angular_norm_bounds {e : BareExponents n} {r z : ℝ} (h : AngularData e r z) :
    0 ≤ z ∧ z ≤ r ∧ 0 < angularGap e r ∧ angularGap e r ≤ angularGap e z := by
  obtain ⟨_,_,_,_,_,_,_,μ,ν,_,_,_,C,a,_,K,_,_,_,_,_,_,_,_,_,hs,hc,_,_,sub,hr,hz⟩ := h
  let W := ((ℝ ∙ a) ⊔ K)ᗮ
  have p : 0 ≤ z := hz.symm ▸ norm_nonneg ((C†).comp (firstSpace μ).subtypeL)
  have b : z ≤ r := by
    rw [hr,hz,C₁Norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ((C†).comp W.subtypeL))
    intro x
    exact ((C†).comp W.subtypeL).le_opNorm ⟨x.val, sub x.property⟩
  have sq : r^2 < (e.p - 1) * (e.q - 1) := by
    rw [hr]
    exact (Real.lt_sqrt hs.le).mp hc
  have prod : e.P * e.Q * ((e.p - 1) * (e.q - 1)) = 1 := by
    rw [BareExponents.P, BareExponents.Q, div_mul_div_comm, one_mul,
      div_mul_cancel₀ _ (mul_ne_zero (sub_pos.mpr e.hp).ne' (sub_pos.mpr e.hq).ne')]
  have pq := mul_pos e.P_pos e.Q_pos
  exact ⟨p, b, sub_pos.mpr ((mul_lt_mul_of_pos_left sq pq).trans_eq prod),
    sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p b 2) pq.le) _⟩

/-! ## The two conformal dichotomies -/

theorem small_weight_dichotomy (n : ℕ) (hn : 1 ≤ n) :
    (∀ u > 0, H_n n u < 1) ∧
    Tendsto (Q_n n) (𝓝[>] 0) (𝓝 (conformalSlope n)) ∧
    ((3 ≤ n ∧ IsGLB (Q_n n '' Ioi 0) (conformalSlope n) ∧
        ∀ u > 0, conformalSlope n < Q_n n u) ∨
     (n ≤ 2 ∧ sInf (Q_n n '' Ioi 0) < conformalSlope n ∧
        ∃! r : ℝ, 0 < r ∧ ∀ u > 0, u ≠ r → Q_n n r < Q_n n u)) :=
  BareBridge.bare_theorem_5_small_weight_dichotomy n hn

theorem conformal_quotient (hn : 1 ≤ n) {v : X n} (hv : ‖v‖ = 1)
    (b : ℝ) {h : ℝ} (p : 0 < h) :
    q_w conformal conformal v b h = Q_n n (Real.arsinh h) :=
  SmallWeightAndStrip.conformal_quotient hn p hv b

theorem conformal_dichotomy (hn : 1 ≤ n) {v : X n} (hv : ‖v‖ = 1) (b : ℝ) :
    let Q := q_w conformal conformal v b
    let G := g_thm5 conformal conformal v b
    let Λ := conformalSlope n
    Tendsto Q (𝓝[>] 0) (𝓝 Λ) ∧ 0 < G ∧
      ((3 ≤ n ∧ G = Λ ∧ ∀ h > 0, Λ < Q h) ∨
       (n ≤ 2 ∧ G < Λ ∧ ∃! h : ℝ, 0 < h ∧ ∀ t > 0, t ≠ h → Q h < Q t)) :=
  SmallWeightAndStrip.conformal_dichotomy hn hv b

/-! ## Upper bounds and a fixed translated test -/

theorem small_weight_best_upper {e₀ : BareExponents n} (o : IsUnweightedSymmetric e₀) :
    ∃ C > 0, ∀ e : BareExponents n, based e₀ e → IsWeighted e → totalWeight e ≤ e₀.α / 2 →
      let B : EReal := ((C * totalWeight e : ℝ) : EReal)
      (0 ≤ c_best e ∧ c_best e ≤ B) ∧
      (0 ≤ c_bestReal e ∧ c_bestReal e ≤ B) ∧
      (0 ≤ c_bestComplex e ∧ c_bestComplex e ≤ B) := by
  obtain ⟨C,p,h⟩ := SmallWeightAndStrip.small_weight_best_upper (e := toBare e₀) o
  refine ⟨C,p,fun e he hw ht => ?_⟩
  obtain ⟨a,b⟩ := h (toBare e) he hw ht
  obtain ⟨r,s⟩ := (signed_coefficients e).2.2
  obtain ⟨u,v⟩ := (complex_coefficients e).2.2
  rw [c_best_eq,c_bestReal_eq,c_bestComplex_eq]
  exact ⟨⟨EReal.coe_le_coe_iff.mpr a,EReal.coe_le_coe_iff.mpr b⟩,
    ⟨EReal.coe_le_coe_iff.mpr r,EReal.coe_le_coe_iff.mpr (s.trans b)⟩,
    ⟨EReal.coe_le_coe_iff.mpr u,EReal.coe_le_coe_iff.mpr (v.trans b)⟩⟩

theorem small_weight_best_isBigO {e₀ : BareExponents n} {E : ℕ → BareExponents n}
    {b : ℝ} (h : SmallWeightSeq e₀ E b) :
    Asymptotics.IsBigO atTop (fun k => (c_best (E k)).toReal) (fun k => totalWeight (E k)) ∧
    Asymptotics.IsBigO atTop (fun k => (c_bestReal (E k)).toReal) (fun k => totalWeight (E k)) ∧
    Asymptotics.IsBigO atTop (fun k => (c_bestComplex (E k)).toReal) (fun k => totalWeight (E k)) := by
  obtain ⟨o,_,base,pos,t,_⟩ := h
  obtain ⟨C,_,bound⟩ := SmallWeightAndStrip.small_weight_best_upper (e := toBare e₀) o
  have est (c : BareExponents n → EReal)
      (le : ∀ e, 0 ≤ (c e).toReal ∧ (c e).toReal ≤ (c_best e).toReal) :
      Asymptotics.IsBigO atTop (fun k => (c (E k)).toReal) (fun k => totalWeight (E k)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [t.eventually (gt_mem_nhds (half_pos e₀.hα_pos))] with k hk
    rw [Real.norm_of_nonneg (le _).1, Real.norm_of_nonneg (show 0 ≤ totalWeight (E k) from (pos k).le)]
    refine (le _).2.trans ?_
    rw [c_best_toReal]
    exact (bound (toBare (E k)) (base k) (pos k) hk.le).2
  refine ⟨est c_best ?_,est c_bestReal ?_,est c_bestComplex ?_⟩
  · intro e
    rw [c_best_toReal]
    exact ⟨(SmallWeightAndStrip.constants_bounds (toBare e)).1, le_rfl⟩
  · intro e
    rw [c_bestReal_eq,EReal.toReal_coe,c_best_toReal]
    exact (signed_coefficients e).2.2
  · intro e
    rw [c_bestComplex_eq,EReal.toReal_coe,c_best_toReal]
    exact (complex_coefficients e).2.2

theorem translation_quotient_limit {e₀ : BareExponents n} (o : IsUnweightedSymmetric e₀) :
    ∃ m w : RF n, IsBareExtremal e₀ (fun x => m x ^ (1/e₀.p)) (fun x => w x ^ (1/e₀.q)) ∧
      IsRadialDecreasing m ∧ IsRadialDecreasing w ∧ (∫ x, m x) = 1 ∧ (∫ x, w x) = 1 ∧
      ∀ (E : ℕ → BareExponents n) (b : ℝ), SmallWeightSeq e₀ E b →
      ∀ v : X n, ‖v‖ = 1 → ∀ h > 0, D_sq m w v h ∈ Ioc (0 : ℝ) 4 ∧
      let loss := fun (k : ℕ) (z : X n) => bianchiEgnellDeficit (E k)
        (fun x => m (x - z) ^ (1 / (E k).p)) (fun x => w (x - z) ^ (1 / (E k).q))
      Tendsto (fun k => (loss k (h • v) - loss k 0) / totalWeight (E k) / D_sq m w v h)
        atTop (𝓝 (q_w m w v b h)) := by
  obtain ⟨m,w,a,r,s,p,q,f⟩ := SmallWeightAndStrip.translation_quotient_limit (e := toBare e₀) o
  refine ⟨m,w,a,r,s,p,q,?_⟩
  rintro E b ⟨_,_,base,pos,t,l⟩ v hv h ph
  exact f (fun k => toBare (E k)) base pos t b l v hv h ph

end HlsLean.PureBareThm5Equiv

end

/-! ## Recursive audit

The two-sided comparisons must name the original constants on their
right-hand sides. Only those named comparisons may use those constants.
All other public types, and the dictionaries themselves, are checked
recursively. Every local proof passes through the same postulate check.
-/

open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let ns := `HlsLean.PureBareThm5Equiv
  let base := `HlsLean.PureBareDefinitions
  let small := `HlsLean.PureBareThm5Defs
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let comparisons : Array Name := #[
    `totalWeight_eq, `based_iff, `SmallWeightSeq_iff, `CenteredPair_iff, `m_thm5_eq, `w_thm5_eq,
    `L_m_eq, `L_w_eq, `L_eq, `dilation_eq, `transAt_eq, `D_sq_eq, `q_w_eq, `g_thm5_eq,
    `conformal_eq, `H_n_eq, `Q_n_eq, `conformalSlope_eq, `AngularData_iff, `angularGap_eq,
    `d_thm5_eq, `angularSlope_eq, `unitInputs_iff, `ratios_eq, `bareMazurDistSqReal_eq,
    `bareMazurDistSqComplex_eq, `ratiosReal_eq, `ratiosComplex_eq, `ratioFamilies_eq,
    `c_best_eq, `c_loc_eq, `c_best_toReal, `c_loc_toReal]
  let rhs : Array Name := #[
    `HlsLean.PureBareCoreEquiv.toBare, `HlsLean.Bare.BareExponents, `HlsLean.Bare.IsUnweightedSymmetric,
    `HlsLean.Bare.IsWeighted, `HlsLean.Bare.IsBareExtremal, `HlsLean.Bare.IsRadialDecreasing,
    `HlsLean.Bare.IsBarePotentialSystem, `HlsLean.Bare.IsCenteredNormalization,
    `HlsLean.Bare.swKernel, `HlsLean.Bare.bianchiEgnellDeficit,
    `HlsLean.Bare.BareExponents.α, `HlsLean.Bare.BareExponents.β, `HlsLean.Bare.BareExponents.γ,
    `HlsLean.Bare.BareExponents.p, `HlsLean.Bare.BareExponents.q,
    `HlsLean.Bare.BareExponents.P, `HlsLean.Bare.BareExponents.Q,
    `HlsLean.ComplexExt.signedRealMazurDistSq, `HlsLean.ComplexExt.complexMazurDistSq,
    `HlsLean.ComplexExt.complexDeficit, `HlsLean.Stability.slopeQuotient,
    `HlsLean.Stability.loc, `HlsLean.Stability.dq, `HlsLean.Foundations.StabilityFull.overlapH,
    `HlsLean.SmallWeightAndStrip.totalWeight, `HlsLean.SmallWeightAndStrip.based,
    `HlsLean.SmallWeightAndStrip.pin, `HlsLean.SmallWeightAndStrip.dilation,
    `HlsLean.SmallWeightAndStrip.transAt, `HlsLean.SmallWeightAndStrip.transCost,
    `HlsLean.SmallWeightAndStrip.q_w, `HlsLean.SmallWeightAndStrip.conformal,
    `HlsLean.SmallWeightAndStrip.angularOverlap, `HlsLean.SmallWeightAndStrip.unitInputs,
    `HlsLean.SmallWeightAndStrip.ratios, `HlsLean.SmallWeightAndStrip.c_best,
    `HlsLean.SmallWeightAndStrip.c_loc]
  let mut pending : Array Name := #[]
  let mut total : Nat := 0
  let mut pureCount : Nat := 0
  let mut mixedCount : Nat := 0
  for (name, info) in env.constants.map₂ do
    total := total + 1
    if info.isAxiom then throwError "Local postulate {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Forbidden dependency {ax} in {name}"
    if name.isInternal || isPrivateName name then continue
    -- Unfolding an imported definition can generate its equation theorem here.
    if let .str parent suffix := name then
      if (env.getModuleIdxFor? parent).isSome && Meta.isEqnLikeSuffix suffix then continue
    unless ns.isPrefixOf name do throwError "Unexpected declaration {name}"
    let mixed := comparisons.any fun cmp => name == ns ++ cmp
    if mixed then mixedCount := mixedCount + 1 else pureCount := pureCount + 1
    for c in info.type.getUsedConstants do
      if mixed && rhs.contains c then continue
      pending := pending.push c
  unless mixedCount == comparisons.size do throwError "Missing comparison theorem"
  for t in #[`small_weight_dichotomy, `conformal_dichotomy, `small_weight_best_upper,
      `small_weight_best_isBigO, `coefficient_limits_iff, `translation_quotient_limit, `D_sq_mazur,
      `centered_mass] do
    let some (.thmInfo _) := env.constants.map₂.find? (ns ++ t)
      | throwError "Missing pure result {t}"
  for m in #[base, small] do
    let some i := env.getModuleIdx? m | throwError "Missing dictionary {m}"
    pending := pending ++ env.header.moduleData[i.toNat]!.constNames
  let mut visited : Std.HashSet Name := {}
  let mut dictCount : Nat := 0
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some i := env.getModuleIdxFor? name | throwError "Local dependency {name}"
    let mod := env.header.moduleNames[i.toNat]!
    let some ci := env.find? name | throwError "Unresolved dependency {name}"
    pending := pending ++ ci.type.getUsedConstants
    if mod == base || mod == small then
      dictCount := dictCount + 1
      if ci.isAxiom then throwError "Dictionary postulate {name}"
      if let some body := ci.value? (allowOpaque := true) then
        pending := pending ++ body.getUsedConstants
      match ci with
      | .inductInfo ind =>
        pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
        if isStructure env name then
          for field in getStructureFields env name do
            let some proj := getProjFnForField? env name field
              | throwError "Missing projection {name}.{field}"
            pending := pending.push proj
      | .ctorInfo ctor => pending := pending.push ctor.induct
      | .recInfo recInfo =>
        pending := pending ++ recInfo.all.toArray
        for rule in recInfo.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
    else
      unless (`Init).isPrefixOf mod || (`Mathlib).isPrefixOf mod do
        throwError "Forbidden recursive dependency {mod} / {name}"
  logInfo m!"PureBareThm5Equiv checked {total} declarations, axioms ⊆ {allowed}."
  logInfo m!"{pureCount} pure interfaces, {mixedCount} comparisons, {dictCount} dictionary declarations, {visited.size} reachable constants, 0 leaks."
