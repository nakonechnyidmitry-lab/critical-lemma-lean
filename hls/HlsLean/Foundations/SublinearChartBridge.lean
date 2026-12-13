import HlsLean.Foundations.LiebExistence
import HlsLean.Foundations.ChartEstimates

/-!
# The physical radial kernel and local charts at positive powers

Work with bounded relative variations on the log line. For a positive
profile `u`, the infinitesimal dilation in these coordinates is `u'/u`.
The proof identifies both components of the radial kernel, then supplies
the first component to Phase 2A.

* `physical_diagonal` takes Euclidean rows and `regular_diagonal` takes
  regular cylinder profiles. Neither requires a median condition.
* `sublinear_radialData`, `sublinear_radialLaw`, `sublinear_kernel` and
  `sublinear_dilation_simple` specialize to the normalized fiber.
* `unconditional_full_hyperbola_halfLine` uses the physical second variation.
  `line_morse_iff` identifies this test with the Morse equality.
  `line_halfLine` and `path_halfLine` have the two spectral arguments of
  `Global.Path.halfLine` for fixed and variable weights respectively.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct RealInnerProductSpace
open Real (exp)


/-! ## Physical diagonal without a median constraint

The polar transfer and bilinear argument are adapted from the Phase 2C
source. Here they are proved for the unpinned fixed point equation.
The lift uses `split_iff` and never invokes the scalar phase equation.
-/
namespace HlsLean.SublinearChart.Physical
open HlsLean HlsLean.Global HlsLean.OddReflection PDE.Analysis.Rearrangement
open scoped ZeroAtInfty

/-- Positive solutions of the two equations on the cylinder, without a chosen center. -/
def solutions {n : ℕ} (E : Exponents n) : Set TailsAndChart.Fields :=
  {x | TailsAndChart.fields x = TailsAndChart.T (ChartEstimates.model E) 0 (TailsAndChart.fields x) ∧
    TailsAndChart.Profile x.1 ∧ TailsAndChart.Profile x.2 ∧
    Tendsto x.1 atBot (𝓝 0) ∧ Tendsto x.2 atBot (𝓝 0)}

theorem of_fiber {n : ℕ} (E : Exponents n) :
    TailsAndChart.fiber (ChartEstimates.model E) ⊆ solutions E :=
  fun _ hx => ⟨hx.1.1, hx.2⟩

theorem haarKernel_eq_sphericalLag {n : ℕ} {e : Space n} (he : ‖e‖ = 1)
    {l A B : ℝ} (hAB : A + B = l) {t s : ℝ} (hne : t ≠ s) :
    Real.exp (A * t) * Real.exp (B * s) *
      (SecantSpectrum.haarKernel e l).K (Real.exp t) (Real.exp s) =
    MovingPlanes.sphericalLag l A B e (t - s) := by
  have h1 : ∀ u v : ℝ, v < u →
      (SecantSpectrum.haarKernel e l).K (Real.exp u) (Real.exp v) =
        Real.exp (-l * u) * MovingPlanes.angularMass l e (Real.exp (-(u - v))) := by
    intro u v hvu
    unfold SecantSpectrum.haarKernel MovingPlanes.angularMass SecantSpectrum.surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hu : 0 < Real.exp u := Real.exp_pos u
    have hnorm : ‖Real.exp u • e - Real.exp v • (θ : Space n)‖ =
        Real.exp u * ‖e - Real.exp (-(u - v)) • (θ : Space n)‖ := by
      have hsc := norm_smul (Real.exp u) (e - Real.exp (-(u - v)) • (θ : Space n))
      rw [Real.norm_of_nonneg hu.le, smul_sub, smul_smul, ← Real.exp_add,
        show u + -(u - v) = v by ring] at hsc
      exact hsc
    unfold riesz
    dsimp only
    rw [hnorm, Real.mul_rpow hu.le (norm_nonneg _), ← Real.exp_mul, mul_comm u (-l)]
  unfold MovingPlanes.sphericalLag
  rcases lt_or_gt_of_ne hne with hts | hst
  · -- t < s
    rw [SecantSpectrum.haar_symm he, h1 s t hts]
    have habs : |t - s| = s - t := by rw [abs_of_neg (sub_neg.mpr hts)]; ring
    have hmax1 : max (t - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hts.le)
    have hmax2 : max (-(t - s)) 0 = s - t := by
      rw [max_eq_left (by linarith)]; ring
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination s * hAB
  · -- s < t
    rw [h1 t s hst]
    have habs : |t - s| = t - s := abs_of_pos (sub_pos.mpr hst)
    have hmax1 : max (t - s) 0 = t - s := max_eq_left (sub_nonneg.mpr hst.le)
    have hmax2 : max (-(t - s)) 0 = 0 := max_eq_right (by linarith)
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination t * hAB

/-- The Haar sphere surface measure `σ` satisfies `0 < σ.real univ`. -/
lemma surface_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (Space n)).toSphere.real univ :=
  SecantSpectrum.surface_pos hn

/-- Every `ChartEstimates.model E` has `TailsAndChart.Kernel` on both sides, directly from `spherical_subcritical`. -/
theorem model_kernels {n : ℕ} (E : Exponents n) :
    let p := ChartEstimates.model E
    let ω := (volume : Measure (Space n)).toSphere.real univ
    TailsAndChart.Kernel p.B ω p.G ∧ TailsAndChart.Kernel p.A ω (TailsAndChart.rev p.G) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have hG_int : Integrable (ChartEstimates.model E).G :=
    TailsAndChart.spherical_subcritical he hl hln hid.A_pos hid.B_pos
  refine TailsAndChart.spherical_kernel (σ := (volume : Measure (Space n)).toSphere)
    (y := fun v : Metric.sphere (0 : Space n) 1 => (v : Space n))
    hid.A_pos hid.B_pos hl he (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop))
    (surface_real_univ_pos hn) hG_int fun z _ => ?_
  unfold TailsAndChart.shape ChartEstimates.model MovingPlanes.sphericalLag MovingPlanes.angularMass
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : (E.b - E.γ) * max z 0 + (E.a - E.β) * max (-z) 0 +
      (-(E.b - E.γ) * max z 0 - (E.a - E.β) * max (-z) 0) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

/-- Measurability of `MovingPlanes.sphericalLag`. -/
lemma measurable_sphericalLag {n : ℕ} (l A B : ℝ) (e : Space n) :
    Measurable (MovingPlanes.sphericalLag l A B e) := by
  unfold MovingPlanes.sphericalLag MovingPlanes.angularMass
  have h1 : Measurable (fun z : ℝ => Real.exp (-B * max z 0 - A * max (-z) 0)) := by fun_prop
  have h2 : Measurable (fun p : ℝ × Metric.sphere (0 : Space n) 1 =>
      ‖e - Real.exp (-|p.1|) • (p.2 : Space n)‖ ^ (-l)) := by
    have hm1 : Measurable (fun p : ℝ × Metric.sphere (0 : Space n) 1 =>
        e - Real.exp (-|p.1|) • (p.2 : Space n)) := by fun_prop
    exact (hm1.norm).pow_const (-l)
  exact h1.mul h2.stronglyMeasurable.integral_prod_right'.measurable

/-- The unpinned equations give bounded logarithmic derivatives and equal, positive energies. -/
theorem regular_and_energy {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) :
    TailsAndChart.Regular E.P x.1 ∧ TailsAndChart.Regular E.Q x.2 ∧
    TailsAndChart.LogBound x.1 ∧ TailsAndChart.LogBound x.2 ∧
    Integrable (fun t => x.1 t ^ (E.P + 1)) ∧
    Integrable (fun y => x.2 y ^ (E.Q + 1)) ∧
    0 < (∫ t, x.1 t ^ (E.P + 1)) ∧
    (∫ t, x.1 t ^ (E.P + 1)) = ∫ y, x.2 y ^ (E.Q + 1) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hPQ : 1 < E.P * E.Q := E.product
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  let p := ChartEstimates.model E
  obtain ⟨k, j⟩ := model_kernels E
  obtain ⟨hc, hf, hv, hbot1, hbot2⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  let a := TailsAndChart.frozen p
  have ha := TailsAndChart.compatible_frozen (p := p) hid.A_pos hid.B_pos hP hPQ
  obtain ⟨z, hz, _⟩ := TailsAndChart.physical_lift k j hf hv hbot1 hbot2 hP hQ hPQ ha hc
  obtain ⟨δ, hδ, hball⟩ := TailsAndChart.positive_coordinates k j hf hv hbot1 hbot2 hP hQ hPQ ha hc
  let v := TailsAndChart.inverseCoord a p (TailsAndChart.fields x)
  have hv_pos : ∀ t : EReal, δ < v.1.1 t ∧ δ < v.1.2 t := fun t =>
    hball _ (Metric.mem_ball_self hδ) t
  have hfwd : TailsAndChart.forward a p v = TailsAndChart.fields x :=
    ((TailsAndChart.split_iff a p 0 (TailsAndChart.fields x) v.1).mp
      ⟨hc, TailsAndChart.W_coordinates p ⟨z, hz⟩⟩).1.symm
  have hsep := TailsAndChart.spherical_separated (p := p) he hl hid.A_pos hid.B_pos (fun _ _ => rfl)
  have hv_eq : TailsAndChart.forward a p v = TailsAndChart.T p 0 (TailsAndChart.forward a p v) := by
    rw [hfwd]; exact hc
  have hreg := TailsAndChart.multiplied_regular (a := a) k j hP hQ hsep.1 hsep.2 hδ hv_pos hv_eq
  rw [hfwd] at hreg
  obtain ⟨hreg1, hreg2, hlog1, hlog2⟩ := hreg
  have hint1 : Integrable (fun t => x.1 t ^ (E.P + 1)) := hreg1.energy
  have hint2 : Integrable (fun y => x.2 y ^ (E.Q + 1)) := hreg2.energy
  have hpos1 : 0 < ∫ t, x.1 t ^ (E.P + 1) := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hx1_pos t) _).le) hint1).mpr ?_
    have hsupp : Function.support (fun t => x.1 t ^ (E.P + 1)) = univ := by
      ext t; simp [(Real.rpow_pos_of_pos (hx1_pos t) _).ne']
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top
  -- Equality of energies via Tonelli/Fubini on `G(t - y) * u(t)^P * v(y)^Q`
  have heq1 : ∀ t, x.1 t = ∫ y, p.G (t - y) * x.2 y ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields] at h
    change x.1 t = ∫ z, p.G z * x.2 (t - z) ^ E.Q at h
    rw [h, ← integral_sub_left_eq_self (fun z => p.G z * x.2 (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have heq2 : ∀ y, x.2 y = ∫ t, p.G (t - y) * x.1 t ^ E.P := fun y => by
    have h := congrFun (congrArg Prod.snd hc) y
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
    change x.2 y = ∫ z, p.G z * x.1 (y + z) ^ E.P at h
    rw [h, ← integral_sub_right_eq_self (fun z => p.G z * x.1 (y + z) ^ E.P) y]
    simp_rw [add_sub_cancel]
  have hG_nn : ∀ w, 0 ≤ p.G w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hG_meas : Measurable p.G := measurable_sphericalLag _ _ _ _
  have hG_int : Integrable p.G := k.integrable
  obtain ⟨Bu, hBu⟩ := hreg1.bdd
  obtain ⟨Bv, hBv⟩ := hreg2.bdd
  have hBv' : ∀ t, ‖x.2 t‖ ≤ Bv := hBv
  have hBv0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv' 0)
  have hprod_meas : Measurable (fun q : ℝ × ℝ => p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q) :=
    ((hG_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((x.1.continuous.measurable.pow_const E.P).comp measurable_fst)).mul
      ((x.2.continuous.measurable.pow_const E.Q).comp measurable_snd)
  have hprod_nn : ∀ q : ℝ × ℝ, 0 ≤ p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q := fun q =>
    mul_nonneg (mul_nonneg (hG_nn _) (Real.rpow_pos_of_pos (hx1_pos q.1) _).le)
      (Real.rpow_pos_of_pos (hx2_pos q.2) _).le
  have hprod_int : Integrable (fun q : ℝ × ℝ => p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q)
      (volume.prod volume) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ?_, ?_⟩
    · refine ((hG_int.comp_sub_left t).const_mul (x.1 t ^ E.P * Bv ^ E.Q)).mono'
        (hprod_meas.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (hprod_nn (t, y))]
      have hvle : x.2 y ^ E.Q ≤ Bv ^ E.Q :=
        Real.rpow_le_rpow (hx2_pos y).le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBv' y)) hQ.le
      calc p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q
          ≤ p.G (t - y) * x.1 t ^ E.P * Bv ^ E.Q :=
            mul_le_mul_of_nonneg_left hvle (mul_nonneg (hG_nn _) (Real.rpow_pos_of_pos (hx1_pos t) _).le)
        _ = x.1 t ^ E.P * Bv ^ E.Q * p.G (t - y) := by ring
    · refine hint1.congr (ae_of_all _ fun t => ?_)
      have hinner : (∫ y, ‖p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q‖) = x.1 t ^ (E.P + 1) := by
        simp_rw [Real.norm_of_nonneg (hprod_nn (t, _))]
        have hpull : (fun y => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
            fun y => x.1 t ^ E.P * (p.G (t - y) * x.2 y ^ E.Q) := by ext y; ring
        rw [hpull, integral_const_mul, ← heq1 t, Real.rpow_add_one (hx1_pos t).ne']
      exact hinner.symm
  have hE_eq : (∫ t, x.1 t ^ (E.P + 1)) = ∫ y, x.2 y ^ (E.Q + 1) := by
    have hL : (∫ q : ℝ × ℝ, p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q ∂(volume.prod volume)) =
        ∫ t, x.1 t ^ (E.P + 1) := by
      rw [integral_prod _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      have hpull : (fun y => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
          fun y => x.1 t ^ E.P * (p.G (t - y) * x.2 y ^ E.Q) := by ext y; ring
      rw [hpull, integral_const_mul, ← heq1 t, Real.rpow_add_one (hx1_pos t).ne']
    have hR : (∫ q : ℝ × ℝ, p.G (q.1 - q.2) * x.1 q.1 ^ E.P * x.2 q.2 ^ E.Q ∂(volume.prod volume)) =
        ∫ y, x.2 y ^ (E.Q + 1) := by
      rw [integral_prod_symm _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hpull : (fun t => p.G (t - y) * x.1 t ^ E.P * x.2 y ^ E.Q) =
          fun t => x.2 y ^ E.Q * (p.G (t - y) * x.1 t ^ E.P) := by ext t; ring
      rw [hpull, integral_const_mul, ← heq2 y, Real.rpow_add_one (hx2_pos y).ne']
    exact hL.symm.trans hR
  exact ⟨hreg1, hreg2, hlog1, hlog2, hint1, hint2, hpos1, hE_eq⟩

/-- Physical solution `(U, V)` on `ℝⁿ` unrolled from a cylinder profile `x : TailsAndChart.Fields`. -/
def physicalPairOfFields {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) : Pair n :=
  (fun y => Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖,
   fun y => Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) ‖y‖)

theorem lintegral_radial_log {n : ℕ} [Nonempty (Fin n)] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Space n, f ‖y‖) =
      (volume : Measure (Space n)).toSphere univ *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * f (Real.exp t) := by
  let μ := (volume : Measure (Space n))
  let ν := Measure.volumeIoiPow (n - 1)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  have h1 : (∫⁻ y : Space n, f ‖y‖) =
      ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν := by
    have hc : (∫⁻ y : Space n, f ‖y‖) =
        ∫⁻ y : ({(0 : Space n)}ᶜ : Set (Space n)), f ‖(y : Space n)‖ ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun y => f ‖y‖),
        restrict_compl_singleton]
    rw [hc, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p => f p.2)]
    refine lintegral_congr fun y => ?_
    simp [homeomorphUnitSphereProd]
  rw [h1, lintegral_prod (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) => f p.2)
    (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
  simp only [lintegral_const]
  rw [mul_comm]
  congr 1
  -- Evaluate `∫⁻ r : Ioi 0, f r ∂volumeIoiPow (n - 1)` via `exp : ℝ → (0, ∞)`
  have h2 : (∫⁻ r : Ioi (0 : ℝ), f r ∂ν) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * f r := by
    unfold ν Measure.volumeIoiPow
    rw [lintegral_withDensity_eq_lintegral_mul₀
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
        (g := fun r : Ioi (0 : ℝ) => f r)
        ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
        (hf.comp measurable_subtype_coe).aemeasurable]
    simp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * f r)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
      cases n with
      | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
      | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
    rw [hpow]
  rw [h2]
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => ENNReal.ofReal (r ^ ((n : ℝ) - 1)) * f r)
  rw [image_univ, Real.range_exp, setLIntegral_univ] at he
  rw [he]
  refine lintegral_congr fun t => ?_
  have ht := Real.exp_pos t
  rw [abs_of_pos ht, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, ← Real.exp_mul, ← Real.exp_add]
  congr 3
  ring

/-- Bochner polar integration on `Space n` for a radial function `f ‖y‖` in log coordinate `t`. -/
theorem integral_radial_log {n : ℕ} [Nonempty (Fin n)] (f : ℝ → ℝ) :
    (∫ y : Space n, f ‖y‖) =
      (volume : Measure (Space n)).toSphere.real univ *
        ∫ t : ℝ, Real.exp ((n : ℝ) * t) * f (Real.exp t) := by
  let μ := (volume : Measure (Space n))
  let ν := Measure.volumeIoiPow (n - 1)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at mp
  have h1 : (∫ y : Space n, f ‖y‖) = ∫ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν := by
    have hc : (∫ y : Space n, f ‖y‖) =
        ∫ y : ({(0 : Space n)}ᶜ : Set (Space n)), f ‖(y : Space n)‖ ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun y => f ‖y‖),
        restrict_compl_singleton]
    rw [hc, ← mp.integral_comp (Homeomorph.measurableEmbedding _) (fun p => f p.2)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [homeomorphUnitSphereProd]
  have hprod : (∫ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ), f p.2 ∂μ.toSphere.prod ν) =
      μ.toSphere.real univ * ∫ r : Ioi (0 : ℝ), f r ∂ν := by
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one] using
      integral_prod_mul (μ := μ.toSphere) (ν := ν) (f := fun _ : Metric.sphere (0 : Space n) 1 => (1 : ℝ))
        (g := fun r : Ioi (0 : ℝ) => f r)
  rw [h1, hprod]
  congr 1
  have h2 : (∫ r : Ioi (0 : ℝ), f r ∂ν) =
      ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * f r := by
    unfold ν Measure.volumeIoiPow
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (ENNReal.ofReal (r ^ (n - 1))).toReal • f r)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have hpow : (r : ℝ) ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      have hr0 : 0 < r := mem_Ioi.mp hr
      rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
      cases n with
      | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
      | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
    rw [hpow]
  rw [h2]
  have he := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => r ^ ((n : ℝ) - 1) * f r)
  rw [image_univ, Real.range_exp, setIntegral_univ] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have ht := Real.exp_pos t
  rw [abs_of_pos ht, smul_eq_mul, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

private lemma row_of_cyl_conv {n : ℕ} [Nonempty (Fin n)] (hn : 1 ≤ n)
    {l β γ A B Q_p : ℝ} {u v : C₀(ℝ, ℝ)} {U V : Space n → ℝ}
    (hl : 0 < l) (_hQp : 0 < Q_p) (hAB : A + B = l) (hBQ : (B + γ) * (Q_p + 1) = (n : ℝ))
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ s, 0 < v s)
    (hU : ∀ y : Space n, y ≠ 0 → U y = ‖y‖ ^ (-(A + β)) * u (Real.log ‖y‖))
    (hV : ∀ y : Space n, y ≠ 0 → V y = ‖y‖ ^ (-(B + γ)) * v (Real.log ‖y‖))
    (hconv : ∀ t, u t = ∫ s, MovingPlanes.sphericalLag l A B (SecantSpectrum.standardPole n) (t - s) * v s ^ Q_p) :
    MovingPlanes.Row l β γ Q_p U V := by
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro y hy
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let e₀ := SecantSpectrum.standardPole n
  let F : ℝ → ℝ := fun r => r ^ (-γ) * (r ^ (-(B + γ)) * v (Real.log r)) ^ Q_p
  have hF_src : ∀ w : Space n, w ≠ 0 → MovingPlanes.source γ Q_p V w = F ‖w‖ := fun w hw => by
    simp only [MovingPlanes.source, F, hV w hw]
  have hX_eq : MovingPlanes.X l γ Q_p V y =
      ∫ w, riesz l (‖y‖ • e₀) w * F ‖w‖ := by
    unfold MovingPlanes.X
    have hae : (fun w => riesz l y w * MovingPlanes.source γ Q_p V w) =ᵐ[volume]
        fun w => riesz l y w * F ‖w‖ := by
      filter_upwards [volume.ae_ne (0 : Space n)] with w hw
      rw [hF_src w hw]
    rw [integral_congr_ae hae]
    exact Rearrangement.riesz_radial he l F y
  set t := Real.log ‖y‖
  have het : Real.exp t = ‖y‖ := Real.exp_log hny
  have hF_exp : ∀ s : ℝ, F (Real.exp s) = Real.exp ((B - (n : ℝ)) * s) * v s ^ Q_p := fun s => by
    dsimp only [F]
    have hes : 0 < Real.exp s := Real.exp_pos s
    rw [Real.log_exp, Real.mul_rpow (Real.rpow_pos_of_pos hes _).le (hv_pos s).le,
      ← Real.rpow_mul hes.le, ← mul_assoc, ← Real.rpow_add hes, Real.rpow_def_of_pos hes, Real.log_exp]
    congr 2
    linear_combination -s * hBQ
  have hG_int_row : Integrable (fun s => MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p) := by
    apply Integrable.of_integral_ne_zero
    exact (hconv t).symm.trans_ne (hu_pos t).ne'
  have hF_int_y : Integrable (fun w : Space n => riesz l (Real.exp t • e₀) w * F ‖w‖) := by
    have hmF : Measurable F := by unfold F; fun_prop
    have hm_int : Measurable (fun w : Space n => riesz l (Real.exp t • e₀) w * F ‖w‖) := by
      unfold riesz; exact ((measurable_const.sub measurable_id).norm.pow_const _).mul (hmF.comp measurable_norm)
    refine ⟨hm_int.aestronglyMeasurable, ?_⟩
    let μ := (volume : Measure (Space n))
    let ν := Measure.volumeIoiPow (n - 1)
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    have mp := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at mp
    have hc : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
        ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ),
          ‖riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n)) * F p.2‖ₑ
          ∂μ.toSphere.prod ν := by
      have hc0 : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
          ∫⁻ w : ({(0 : Space n)}ᶜ : Set (Space n)),
            ‖riesz l (Real.exp t • e₀) (w : Space n) * F ‖(w : Space n)‖‖ₑ
            ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl
          (fun w : Space n => ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ), restrict_compl_singleton]
      rw [hc0, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
      refine lintegral_congr fun w => ?_
      have hw0 : (w : Space n) ≠ 0 := w.2
      simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hν_ae : ∀ᵐ r : Ioi (0 : ℝ) ∂ν, (r : ℝ) ≠ Real.exp t := by
      have hsub : ({⟨Real.exp t, Real.exp_pos t⟩} : Set (Ioi (0 : ℝ))) = Subtype.val ⁻¹' {Real.exp t} := by
        ext r; simp [Subtype.ext_iff]
      change ν {r : Ioi (0 : ℝ) | ¬ (r : ℝ) ≠ Real.exp t} = 0
      simp only [not_not]
      have hset : {r : Ioi (0 : ℝ) | (r : ℝ) = Real.exp t} = {⟨Real.exp t, Real.exp_pos t⟩} := by
        ext r; simp [Subtype.ext_iff]
      rw [hset]
      unfold ν Measure.volumeIoiPow
      apply withDensity_absolutelyContinuous
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => MeasurableSet.subtype_image measurableSet_Ioi hs) _ (measurableSet_singleton _), hsub]
      exact measure_mono_null (image_preimage_subset _ _) (measure_singleton _)
    have hpol : (∫⁻ w : Space n, ‖riesz l (Real.exp t • e₀) w * F ‖w‖‖ₑ) =
        ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) ∂ν := by
      rw [hc, lintegral_prod_symm]
      · refine lintegral_congr_ae ?_
        filter_upwards [hν_ae] with r hrt
        have hr_pos : 0 < (r : ℝ) := r.2
        have hFr_nn : 0 ≤ F r := mul_nonneg (Real.rpow_nonneg hr_pos.le _)
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (hv_pos _).le) _)
        have hpull : (fun θ : Metric.sphere (0 : Space n) 1 =>
            ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n)) * F r‖ₑ) =
            fun θ : Metric.sphere (0 : Space n) 1 =>
              ENNReal.ofReal (F r) * ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ := by
          ext θ; rw [enorm_mul, Real.enorm_eq_ofReal hFr_nn, mul_comm]
        rw [hpull, lintegral_const_mul'']
        · have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          have hgap : 0 < |Real.exp t - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hrt))
          have hint_θ : Integrable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) μ.toSphere := by
            refine Integrable.of_bound hm_θ.aestronglyMeasurable (|Real.exp t - (r : ℝ)| ^ (-l)) (ae_of_all _ fun θ => ?_)
            unfold riesz
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hlow : |Real.exp t - (r : ℝ)| ≤ ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have h1 := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at h1
              exact h1
            exact Real.rpow_le_rpow_of_nonpos hgap hlow (neg_nonpos.mpr hl.le)
          have hlin : (∫⁻ θ : Metric.sphere (0 : Space n) 1,
              ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ ∂μ.toSphere) =
              ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r) := by
            have h1 : (fun θ : Metric.sphere (0 : Space n) 1 =>
                ‖riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))‖ₑ) =
                fun θ : Metric.sphere (0 : Space n) 1 =>
                  ENNReal.ofReal (riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
              ext θ; exact Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
            rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => Real.rpow_nonneg (norm_nonneg _) _)]
            unfold SecantSpectrum.haarKernel SecantSpectrum.surface
            rfl
          rw [hlin, ← ENNReal.ofReal_mul hFr_nn, mul_comm (F r)]
        · have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz l (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          exact hm_θ.enorm.aemeasurable
      · have hm_prod : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
            riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n)) * F p.2) := by
          have hm1 : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
              riesz l (Real.exp t • e₀) ((p.2 : ℝ) • (p.1 : Space n))) := by
            unfold riesz; fun_prop
          exact hm1.mul (hmF.comp (measurable_subtype_coe.comp measurable_snd))
        exact hm_prod.enorm.aemeasurable
    unfold HasFiniteIntegral
    rw [hpol]
    have h2 : (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) ∂ν) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((n : ℝ) - 1)) *
          ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r) := by
      unfold ν Measure.volumeIoiPow
      have hK_meas : Measurable (fun r : ℝ => (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r) :=
        (SecantSpectrum.haar_measurable e₀ l).of_uncurry_left
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
          (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))
          ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
          (((hK_meas.mul hmF).ennreal_ofReal).comp measurable_subtype_coe).aemeasurable]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
        rw [Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
        cases n with
        | zero => exact (IsEmpty.false (Classical.arbitrary (Fin 0))).elim
        | succ k => simp [pow_succ, mul_div_cancel_right₀ _ hr0.ne']
      rw [hpow]
    rw [h2]
    have hexp := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
      Real.exp_injective.injOn (fun r => ENNReal.ofReal (r ^ ((n : ℝ) - 1)) *
        ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) r * F r))
    rw [image_univ, Real.range_exp, setLIntegral_univ] at hexp
    rw [hexp]
    have h_ae_s : (fun s : ℝ => ENNReal.ofReal |Real.exp s| * (ENNReal.ofReal (Real.exp s ^ ((n : ℝ) - 1)) *
        ENNReal.ofReal ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) * F (Real.exp s)))) =ᵐ[volume]
        fun s : ℝ => ENNReal.ofReal (Real.exp (-A * t) * (MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p)) := by
      filter_upwards [volume.ae_ne t] with s hst
      have hs := Real.exp_pos s
      rw [abs_of_pos hs, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hs.le _))]
      congr 1
      rw [← Real.exp_mul, ← Real.exp_add, show s + s * ((n : ℝ) - 1) = (n : ℝ) * s by ring, hF_exp s]
      have hlag := haarKernel_eq_sphericalLag he hAB (ne_comm.mp hst)
      calc Real.exp ((n : ℝ) * s) * ((SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) *
            (Real.exp ((B - (n : ℝ)) * s) * v s ^ Q_p))
          = Real.exp (-A * t) * ((Real.exp (A * t) * Real.exp (B * s) *
              (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s)) * v s ^ Q_p) := by
            have hexp_eq : Real.exp ((n : ℝ) * s) * Real.exp ((B - (n : ℝ)) * s) = Real.exp (-A * t) * (Real.exp (A * t) * Real.exp (B * s)) := by
              simp only [← Real.exp_add]; congr 1; ring
            linear_combination (SecantSpectrum.haarKernel e₀ l).K (Real.exp t) (Real.exp s) * v s ^ Q_p * hexp_eq
        _ = Real.exp (-A * t) * (MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ Q_p) := by
            rw [hlag]
    rw [lintegral_congr_ae h_ae_s, ← ofReal_integral_eq_lintegral_ofReal (hG_int_row.const_mul (Real.exp (-A * t)))
      (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (mul_nonneg (MovingPlanes.sphericalLag_nonneg _ _ _ _ _) (Real.rpow_pos_of_pos (hv_pos s) _).le))]
    exact ENNReal.ofReal_lt_top
  have hB_eq := MovingPlanes.B_eq_lag (n := n) (l := l) (a := B)
    (e := e₀) (F := F) (f := fun s => v s ^ Q_p) he hF_exp t hF_int_y
  have hX_val : MovingPlanes.X l γ Q_p V y = Real.exp (-A * t) * u t := by
    rw [hX_eq, ← het]
    have hB_def : MovingPlanes.B l F e₀ t =
        Real.exp (l * t) * ∫ w, riesz l (Real.exp t • e₀) w * F ‖w‖ := rfl
    have hlB : l - B = A := by linarith
    rw [hlB] at hB_eq
    have hB_val : MovingPlanes.B l F e₀ t = Real.exp (B * t) * u t := by
      have h1 := congrArg (Real.exp (B * t) * ·) hB_eq
      rw [← mul_assoc, ← Real.exp_add, show B * t + -B * t = 0 by ring, Real.exp_zero, one_mul] at h1
      rw [h1, MovingPlanes.lag, ← hconv t]
    have h1 := congrArg (Real.exp (-l * t) * ·) (hB_def.symm.trans hB_val)
    rw [← mul_assoc, ← Real.exp_add, show -l * t + l * t = 0 by ring,
      Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at h1
    rw [h1]
    congr 2
    linear_combination t * hAB
  rw [hU y hy, hX_val, ← het, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
    Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The original equations hold away from the origin after unrolling. -/
theorem solves_of_solution {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) :
    let z := physicalPairOfFields E x
    E.solves z ∧
    MovingPlanes.Regular z.1 ∧ MovingPlanes.Regular z.2 ∧
    MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q z.1 z.2 ∧
    MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P z.2 z.1 := by
  have : Nonempty (Fin n) := LiebExistence.finNonempty E
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  obtain ⟨hreg1, hreg2, _, _, hint1, hint2, _, _⟩ := regular_and_energy E hx
  obtain ⟨hc, hf, hv, _, _⟩ := hx
  let z := physicalPairOfFields E x
  -- Pointwise formula `z.1 y = ‖y‖^(-E.a) * x.1 (log ‖y‖)` for `y ≠ 0`
  have hz1_eq : ∀ y : Space n, y ≠ 0 → z.1 y = ‖y‖ ^ (-E.a) * x.1 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [z, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hz2_eq : ∀ y : Space n, y ≠ 0 → z.2 y = ‖y‖ ^ (-E.b) * x.2 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [z, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hReg1 : MovingPlanes.Regular z.1 := by
    refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
    · rw [hz1_eq y hy]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (hf.pos _)
    · simp only [z, physicalPairOfFields, Secant.physical, Secant.factor]
      exact (measurable_norm.pow_const (-E.β)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
    · have hcont : ContinuousAt (fun w : Space n => ‖w‖ ^ (-E.a) * x.1 (Real.log ‖w‖)) y :=
        ((continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))).mul
          (x.1.continuous.continuousAt.comp (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hy))))
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_id.eventually_ne (show id y ≠ (0 : Space n) from hy)] with w hw
      exact hz1_eq w hw
  have hReg2 : MovingPlanes.Regular z.2 := by
    refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
    · rw [hz2_eq y hy]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (hv.pos _)
    · simp only [z, physicalPairOfFields, Secant.physical, Secant.factor]
      exact (measurable_norm.pow_const (-E.γ)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
    · have hcont : ContinuousAt (fun w : Space n => ‖w‖ ^ (-E.b) * x.2 (Real.log ‖w‖)) y :=
        ((continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))).mul
          (x.2.continuous.continuousAt.comp (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hy))))
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_id.eventually_ne (show id y ≠ (0 : Space n) from hy)] with w hw
      exact hz2_eq w hw
  -- MemLp via `lintegral_radial_log`
  have hmem1 : MemLp z.1 (ENNReal.ofReal (E.P + 1)) volume := by
    have hP1 : 0 < E.P + 1 := by linarith
    refine ⟨hReg1.meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hP1).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hP1.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_ae : (fun y : Space n => ‖z.1 y‖ₑ ^ (E.P + 1)) =ᵐ[volume]
        fun y : Space n => ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)) * x.1 (Real.log ‖y‖) ^ (E.P + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hfx : 0 < x.1 (Real.log ‖y‖) := hf.pos _
      rw [hz1_eq y hy, Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_pos_of_pos hny _).le hfx.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hny _).le hfx.le) hP1.le,
        Real.mul_rpow (Real.rpow_pos_of_pos hny _).le hfx.le, ← Real.rpow_mul hny.le]
      have haP1 : -E.a * (E.P + 1) = -(n : ℝ) := by
        unfold Exponents.a; field_simp [hP1.ne']
      rw [haP1]
    rw [lintegral_congr_ae h_ae]
    let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-(n : ℝ)) * x.1 (Real.log r) ^ (E.P + 1))
    have hg_meas : Measurable g :=
      ((measurable_id.pow_const (-(n : ℝ))).mul
        ((x.1.continuous.measurable.comp Real.measurable_log).pow_const (E.P + 1))).ennreal_ofReal
    change (∫⁻ y : Space n, g ‖y‖) ≠ ⊤
    rw [lintegral_radial_log hg_meas]
    refine ENNReal.mul_ne_top (measure_lt_top _ _).ne ?_
    have hsimp : (fun t : ℝ => ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * g (Real.exp t)) =
        fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1)) := by
      ext t
      dsimp only [g]
      rw [Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + t * -(n : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    rw [hsimp, ← ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hf.pos t) _).le)]
    exact ENNReal.ofReal_ne_top
  have hmem2 : MemLp z.2 (ENNReal.ofReal (E.Q + 1)) volume := by
    have hQ1 : 0 < E.Q + 1 := by linarith
    refine ⟨hReg2.meas.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hQ1).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hQ1.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_ae : (fun y : Space n => ‖z.2 y‖ₑ ^ (E.Q + 1)) =ᵐ[volume]
        fun y : Space n => ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)) * x.2 (Real.log ‖y‖) ^ (E.Q + 1)) := by
      filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hvx : 0 < x.2 (Real.log ‖y‖) := hv.pos _
      rw [hz2_eq y hy, Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_pos_of_pos hny _).le hvx.le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hny _).le hvx.le) hQ1.le,
        Real.mul_rpow (Real.rpow_pos_of_pos hny _).le hvx.le, ← Real.rpow_mul hny.le]
      have hbQ1 : -E.b * (E.Q + 1) = -(n : ℝ) := by
        unfold Exponents.b; field_simp [hQ1.ne']
      rw [hbQ1]
    rw [lintegral_congr_ae h_ae]
    let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-(n : ℝ)) * x.2 (Real.log r) ^ (E.Q + 1))
    have hg_meas : Measurable g :=
      ((measurable_id.pow_const (-(n : ℝ))).mul
        ((x.2.continuous.measurable.comp Real.measurable_log).pow_const (E.Q + 1))).ennreal_ofReal
    change (∫⁻ y : Space n, g ‖y‖) ≠ ⊤
    rw [lintegral_radial_log hg_meas]
    refine ENNReal.mul_ne_top (measure_lt_top _ _).ne ?_
    have hsimp : (fun t : ℝ => ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * g (Real.exp t)) =
        fun t : ℝ => ENNReal.ofReal (x.2 t ^ (E.Q + 1)) := by
      ext t
      dsimp only [g]
      rw [Real.log_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul,
        ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + t * -(n : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    rw [hsimp, ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun t => (Real.rpow_pos_of_pos (hv.pos t) _).le)]
    exact ENNReal.ofReal_ne_top
  -- Pointwise Row equations via `row_of_cyl_conv`!
  have hconv1 : ∀ t, x.1 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) (t - s) * x.2 s ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields, ChartEstimates.model] at h
    rw [h, ← integral_sub_left_eq_self (fun w => MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) w * x.2 (t - w) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have hconv2 : ∀ t, x.2 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
      (SecantSpectrum.standardPole n) (t - s) * x.1 s ^ E.P := fun t => by
    have h := congrFun (congrArg Prod.snd hc) t
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields, ChartEstimates.model] at h
    rw [h, ← integral_sub_right_eq_self (fun w => MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) w * x.1 (t + w) ^ E.P) t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [add_sub_cancel]
    congr 1
    unfold MovingPlanes.sphericalLag
    have habs : |s - t| = |t - s| := abs_sub_comm s t
    have hm1 : max (s - t) 0 = max (-(t - s)) 0 := by congr 1; ring
    have hm2 : max (-(s - t)) 0 = max (t - s) 0 := by congr 1; ring
    rw [habs, hm1, hm2]
    congr 2; ring
  have hAB_sum : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have hrow1 : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q z.1 z.2 :=
    row_of_cyl_conv hn hl hQ hAB_sum
      (by rw [sub_add_cancel]; unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne'])
      hf.pos hv.pos
      (fun y hy => by rw [sub_add_cancel]; exact hz1_eq y hy)
      (fun y hy => by rw [sub_add_cancel]; exact hz2_eq y hy)
      hconv1
  have hrow2 : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P z.2 z.1 :=
    row_of_cyl_conv hn hl hP (by linarith)
      (by rw [sub_add_cancel]; unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne'])
      hv.pos hf.pos
      (fun y hy => by rw [sub_add_cancel]; exact hz2_eq y hy)
      (fun y hy => by rw [sub_add_cancel]; exact hz1_eq y hy)
      hconv2
  have hsol : E.solves z := by
    refine ⟨?_, hmem1, hmem2, ?_, ?_⟩
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      exact ⟨hReg1.pos y hy, hReg2.pos y hy⟩
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hrow1 y hy]
      unfold MovingPlanes.X MovingPlanes.source Exponents.potential
      congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
    · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
      rw [hrow2 y hy]
      unfold MovingPlanes.X MovingPlanes.source Exponents.potential
      congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
  exact ⟨hsol, hReg1, hReg2, hrow1, hrow2⟩

/-- Strict order of both unrolled potentials, before choosing a median. -/
def OrderedSolutions {n : ℕ} (E : Exponents n) : Prop :=
  ∀ x ∈ solutions E,
    StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
    StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)

/-- Positive total weight gives order by the physical moving-plane theorem. -/
theorem ordered_of_weighted {n : ℕ} (E : Exponents n) (hw : 0 < E.β + E.γ) :
    OrderedSolutions E := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  intro x hx
  obtain ⟨hsol, hReg1, hReg2, hrow1, hrow2⟩ := solves_of_solution E hx
  obtain ⟨_, _, hX1, hX2⟩ := MovingPlanes.symmetry_of_energy E hw hReg1 hReg2 hrow1 hrow2
    hsol.2.1 hsol.2.2.1
  have h1 := (MovingPlanes.radial_fields he (fun y hy => by
    have hp := hReg1.pos y hy
    rw [hrow1 y hy] at hp
    exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).le) hX1).1
  have h2 := (MovingPlanes.radial_fields he (fun y hy => by
    have hp := hReg2.pos y hy
    rw [hrow2 y hy] at hp
    exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).le) hX2).1
  have hu1 : EqOn (SecantSpectrum.unroll (E.a - E.β) x.1)
      (MovingPlanes.ray (SecantSpectrum.standardPole n) (MovingPlanes.X ((n : ℝ) - E.α) E.γ E.Q (physicalPairOfFields E x).2)) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hnm : ‖r • SecantSpectrum.standardPole n‖ = r := by
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    have hr1 := hrow1 (r • SecantSpectrum.standardPole n) hre
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm] at hr1
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-E.β)).ne' hr1
  have hu2 : EqOn (SecantSpectrum.unroll (E.b - E.γ) x.2)
      (MovingPlanes.ray (SecantSpectrum.standardPole n) (MovingPlanes.X ((n : ℝ) - E.α) E.β E.P (physicalPairOfFields E x).1)) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hnm : ‖r • SecantSpectrum.standardPole n‖ = r := by
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    have hr2 := hrow2 (r • SecantSpectrum.standardPole n) hre
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm] at hr2
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-E.γ)).ne' hr2
  exact ⟨h1.congr hu1.symm, h2.congr hu2.symm⟩

lemma firstMarginal_props {u : C₀(ℝ, ℝ)} {P M : ℝ}
    (hu_pos : ∀ t, 0 < u t) (hint : Integrable (fun t => u t ^ (P + 1)))
    (hM : 0 < M) (hMeq : M = ∫ t, u t ^ (P + 1)) :
    let μ := TailsAndChart.firstMarginal u P M
    IsProbabilityMeasure μ ∧
    NullSingletonClass μ ∧
    (∀ᵐ r ∂μ, 0 < r) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)) := by
  intro μ
  have hw_meas : Measurable (fun t : ℝ => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) :=
    ((u.continuous.measurable.pow_const (P + 1)).div_const M).ennreal_ofReal
  have hw_pos : ∀ t : ℝ, 0 < ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M) := fun t =>
    ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (hu_pos t) _) hM)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [TailsAndChart.power]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const M)
        (ae_of_all _ fun t => div_nonneg (Real.rpow_pos_of_pos (hu_pos t) _).le hM.le),
      integral_div, ← hMeq, div_self hM.ne', ENNReal.ofReal_one]
  · refine ⟨fun a => ?_⟩
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp (measurableSet_singleton a)]
    apply withDensity_absolutelyContinuous
    refine measure_mono_null (t := {Real.log a}) ?_ (measure_singleton _)
    intro t ht
    rw [mem_preimage, mem_singleton_iff] at ht
    rw [mem_singleton_iff, ← ht, Real.log_exp]
  · exact (ae_map_iff Real.measurable_exp.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr
      (ae_of_all _ fun t => Real.exp_pos t)
  · intro a b ha hab
    have hb : 0 < b := ha.trans_lt hab
    let a' : ℝ := max a (b / 2)
    have ha'_pos : 0 < a' := lt_max_of_lt_right (half_pos hb)
    have ha'_lt_b : a' < b := max_lt hab (half_lt_self hb)
    have hsub : Ioo (Real.log a') (Real.log b) ⊆ Real.exp ⁻¹' (Ioo a b) := fun t ht => by
      have h1 : a' < Real.exp t := by rw [← Real.exp_log ha'_pos]; exact Real.exp_lt_exp.mpr ht.1
      have h2 : Real.exp t < b := by rw [← Real.exp_log hb]; exact Real.exp_lt_exp.mpr ht.2
      exact ⟨(le_max_left a (b / 2)).trans_lt h1, h2⟩
    have hvol_pos : 0 < volume (Ioo (Real.log a') (Real.log b)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.log_lt_log ha'_pos ha'_lt_b))
    rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) from rfl,
      Measure.map_apply Real.measurable_exp measurableSet_Ioo]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hw_meas]
    have hsupp : Function.support (fun t : ℝ => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M)) = univ := by
      ext t; simp [(hw_pos t).ne']
    rwa [hsupp, univ_inter]

/-- Reflection invariance of `lintegral` for radial kernels on `Space n`. -/
private lemma radial_lintegral {n : ℕ} (k f : ℝ → ℝ≥0∞) {x y : Space n} (h : ‖x‖ = ‖y‖) :
    (∫⁻ z, k ‖x - z‖ * f ‖z‖) = ∫⁻ z, k ‖y - z‖ * f ‖z‖ := by
  by_cases hxy : x = y
  · rw [hxy]
  · let a : Space n := ‖x - y‖⁻¹ • (x - y)
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have ha : ‖a‖ = 1 := by
      dsimp only [a]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), inv_mul_cancel₀ hxy_pos.ne']
    have href : Papers.arxiv_2607_05922.reflectMovingPlane a 0 x = y := by
      have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [h]
      have hinner : ⟪x, x - y⟫ = ‖x - y‖ ^ 2 / 2 := by
        have := norm_sub_sq_real x y
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      rw [Papers.arxiv_2607_05922.reflectMovingPlane_def, sub_zero]
      have hxa : ⟪x, a⟫ = ‖x - y‖ / 2 := by
        dsimp only [a]
        rw [real_inner_smul_right, hinner]
        field_simp [hxy_pos.ne']
      rw [hxa, smul_smul]
      have hc : 2 * (‖x - y‖ / 2) * ‖x - y‖⁻¹ = 1 := by field_simp [hxy_pos.ne']
      rw [hc, one_smul, sub_sub_cancel]
    have hp := Papers.arxiv_2607_05922.measurePreserving_reflectMovingPlane ha 0
    rw [← href, ← hp.lintegral_comp_emb (Papers.arxiv_2607_05922.measurableEmbedding_reflectMovingPlane ha 0)
      (fun z => k ‖Papers.arxiv_2607_05922.reflectMovingPlane a 0 x - z‖ * f ‖z‖)]
    refine lintegral_congr fun z => ?_
    have hz := Papers.arxiv_2607_05922.norm_reflectMovingPlane_sub_reflectMovingPlane ha 0 z 0
    have h0 : Papers.arxiv_2607_05922.reflectMovingPlane a 0 0 = 0 := by
      simp [Papers.arxiv_2607_05922.reflectMovingPlane_def]
    simp only [h0, sub_zero] at hz
    simp only [Papers.arxiv_2607_05922.norm_reflectMovingPlane_sub_reflectMovingPlane ha, hz]

/-- Canonical conditional kernel on `(0, ∞) × (0, ∞)` attached to `x ∈ solutions E`. -/
def fiberKernel {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) (r s : ℝ) : ℝ :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  if 0 < r ∧ 0 < s then
    M * (SecantSpectrum.standardKernel E).K r s /
      (SecantSpectrum.unroll (E.a - E.β) x.1 r * SecantSpectrum.unroll (E.b - E.γ) x.2 s)
  else 0

lemma fiberKernel_exp {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) {t y : ℝ} (hne : t ≠ y) :
    fiberKernel E x (Real.exp t) (Real.exp y) =
      (∫ s, x.1 s ^ (E.P + 1)) * (ChartEstimates.model E).G (t - y) / (x.1 t * x.2 y) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := (Riesz.steinWeiss E.admissible).sumAB
  unfold fiberKernel SecantSpectrum.unroll ChartEstimates.model
  simp only [Real.exp_pos, and_self, ↓reduceIte, Real.log_exp]
  rw [← haarKernel_eq_sphericalLag he hAB hne, Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

lemma fiberKernel_measurable {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) :
    Measurable (Function.uncurry (fiberKernel E x)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hm : Measurable (fun p : ℝ × ℝ =>
      (∫ t, x.1 t ^ (E.P + 1)) * (SecantSpectrum.standardKernel E).K p.1 p.2 /
        (SecantSpectrum.unroll (E.a - E.β) x.1 p.1 * SecantSpectrum.unroll (E.b - E.γ) x.2 p.2)) :=
    (measurable_const.mul (SecantSpectrum.haar_measurable _ _)).div
      (((SecantSpectrum.unroll_measurable _ _).comp measurable_fst).mul
        ((SecantSpectrum.unroll_measurable _ _).comp measurable_snd))
  exact Measurable.ite hset hm measurable_const

lemma fiberKernel_nonneg {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) (r s : ℝ) :
    0 ≤ fiberKernel E x r s := by
  obtain ⟨_, _, _, _, _, _, hM, _⟩ := regular_and_energy E hx
  have ⟨_, hf, hv, _, _⟩ := hx
  unfold fiberKernel
  split_ifs with h
  · refine div_nonneg (mul_nonneg hM.le ?_) (mul_pos (mul_pos (Real.exp_pos _) (hf.pos _)) (mul_pos (Real.exp_pos _) (hv.pos _))).le
    exact integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- `Hardy.Law` for `fiberKernel E x` on the two probability marginals `firstMarginal`. -/
lemma fiberKernel_law {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    Hardy.Law (TailsAndChart.firstMarginal x.1 E.P M)
      (TailsAndChart.firstMarginal x.2 E.Q M) (fiberKernel E x) := by
  intro M
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := regular_and_energy E hx
  have hx_orig := hx
  obtain ⟨hc, hf, hv, _, _⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  obtain ⟨hprobμ, _, _, _⟩ := firstMarginal_props hx1_pos hint1 hM_pos rfl
  obtain ⟨hprobν, _, _, _⟩ := firstMarginal_props hx2_pos hint2 hM_pos hE_eq
  let w₁ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (TailsAndChart.power (E.P + 1) x.1 t / M)
  let w₂ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (TailsAndChart.power (E.Q + 1) x.2 y / M)
  have hw₁_meas : Measurable w₁ := ((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal
  have hw₂_meas : Measurable w₂ := ((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal
  have hrow_exp : ∀ t : ℝ, Integrable (fiberKernel E x (Real.exp t)) (TailsAndChart.firstMarginal x.2 E.Q M) ∧
      (∫ s, fiberKernel E x (Real.exp t) s ∂TailsAndChart.firstMarginal x.2 E.Q M) = 1 := fun t => by
    have heq1 : x.1 t = ∫ y, (ChartEstimates.model E).G (t - y) * x.2 y ^ E.Q := by
      have h := congrFun (congrArg Prod.fst hc) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (ChartEstimates.model E).G z * x.2 (t - z) ^ E.Q at h
      rw [h, ← integral_sub_left_eq_self (fun z => (ChartEstimates.model E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    have hrow_int : Integrable (fun y => (ChartEstimates.model E).G (t - y) * x.2 y ^ E.Q) volume :=
      Integrable.of_integral_ne_zero (heq1.symm.trans_ne (hx1_pos t).ne')
    have hprod_ae : (fun y : ℝ => (w₂ y).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun y : ℝ => (x.1 t)⁻¹ * ((ChartEstimates.model E).G (t - y) * x.2 y ^ E.Q) := by
      filter_upwards [volume.ae_ne t] with y hyt
      rw [fiberKernel_exp E x (ne_comm.mp hyt)]
      dsimp only [w₂, TailsAndChart.power]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx2_pos y) _).le hM_pos.le),
        Real.rpow_add_one (hx2_pos y).ne']
      field_simp [hM_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']
    have hint_vol : Integrable (fun y : ℝ => (w₂ y).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) volume :=
      (hrow_int.const_mul (x.1 t)⁻¹).congr hprod_ae.symm
    have hint_wd : Integrable (fun y : ℝ => fiberKernel E x (Real.exp t) (Real.exp y)) (volume.withDensity w₂) :=
      (integrable_withDensity_iff_integrable_smul₀' hw₂_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hint_vol
    have hK_meas : Measurable (fiberKernel E x (Real.exp t)) :=
      (fiberKernel_measurable E x).comp (measurable_const.prodMk measurable_id)
    have hint_ν : Integrable (fiberKernel E x (Real.exp t)) (TailsAndChart.firstMarginal x.2 E.Q M) :=
      (integrable_map_measure hK_meas.aestronglyMeasurable Real.measurable_exp.aemeasurable).mpr hint_wd
    refine ⟨hint_ν, ?_⟩
    rw [TailsAndChart.firstMarginal, integral_map Real.measurable_exp.aemeasurable hK_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw₂_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae hprod_ae, integral_const_mul, ← heq1, inv_mul_cancel₀ (hx1_pos t).ne']
  have hcol_exp : ∀ y : ℝ, Integrable (fun r => fiberKernel E x r (Real.exp y)) (TailsAndChart.firstMarginal x.1 E.P M) ∧
      (∫ r, fiberKernel E x r (Real.exp y) ∂TailsAndChart.firstMarginal x.1 E.P M) = 1 := fun y => by
    have heq2 : x.2 y = ∫ t, (ChartEstimates.model E).G (t - y) * x.1 t ^ E.P := by
      have h := congrFun (congrArg Prod.snd hc) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (ChartEstimates.model E).G z * x.1 (y + z) ^ E.P at h
      rw [h, ← integral_sub_right_eq_self (fun z => (ChartEstimates.model E).G z * x.1 (y + z) ^ E.P) y]
      simp_rw [add_sub_cancel]
    have hcol_int : Integrable (fun t => (ChartEstimates.model E).G (t - y) * x.1 t ^ E.P) volume :=
      Integrable.of_integral_ne_zero (heq2.symm.trans_ne (hx2_pos y).ne')
    have hprod_ae : (fun t : ℝ => (w₁ t).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun t : ℝ => (x.2 y)⁻¹ * ((ChartEstimates.model E).G (t - y) * x.1 t ^ E.P) := by
      filter_upwards [volume.ae_ne y] with t hty
      rw [fiberKernel_exp E x hty]
      dsimp only [w₁, TailsAndChart.power]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hx1_pos t) _).le hM_pos.le),
        Real.rpow_add_one (hx1_pos t).ne']
      field_simp [hM_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']
    have hint_vol : Integrable (fun t : ℝ => (w₁ t).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) volume :=
      (hcol_int.const_mul (x.2 y)⁻¹).congr hprod_ae.symm
    have hint_wd : Integrable (fun t : ℝ => fiberKernel E x (Real.exp t) (Real.exp y)) (volume.withDensity w₁) :=
      (integrable_withDensity_iff_integrable_smul₀' hw₁_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr hint_vol
    have hK_meas : Measurable (fun r => fiberKernel E x r (Real.exp y)) :=
      (fiberKernel_measurable E x).comp (measurable_id.prodMk measurable_const)
    have hint_μ : Integrable (fun r => fiberKernel E x r (Real.exp y)) (TailsAndChart.firstMarginal x.1 E.P M) :=
      (integrable_map_measure hK_meas.aestronglyMeasurable Real.measurable_exp.aemeasurable).mpr hint_wd
    refine ⟨hint_μ, ?_⟩
    rw [TailsAndChart.firstMarginal, integral_map Real.measurable_exp.aemeasurable hK_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw₁_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae hprod_ae, integral_const_mul, ← heq2, inv_mul_cancel₀ (hx2_pos y).ne']
  have hrow : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
      Hardy.Marginal (TailsAndChart.firstMarginal x.2 E.Q M) (fiberKernel E x r) := by
    have hpos_ae := (firstMarginal_props hx1_pos hint1 hM_pos rfl).2.2.1
    filter_upwards [hpos_ae] with r hr
    rw [← Real.exp_log hr]
    exact hrow_exp (Real.log r)
  have hcol : ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M,
      Hardy.Marginal (TailsAndChart.firstMarginal x.1 E.P M) (Function.swap (fiberKernel E x) s) := by
    have hpos_ae := (firstMarginal_props hx2_pos hint2 hM_pos hE_eq).2.2.1
    filter_upwards [hpos_ae] with s hs
    rw [← Real.exp_log hs]
    exact hcol_exp (Real.log s)
  have hjoint : Integrable (Function.uncurry (fiberKernel E x))
      ((TailsAndChart.firstMarginal x.1 E.P M).prod (TailsAndChart.firstMarginal x.2 E.Q M)) := by
    rw [integrable_prod_iff (fiberKernel_measurable E x).aestronglyMeasurable]
    refine ⟨hrow.mono fun r hr => hr.1, ?_⟩
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hrow] with r hr
    have hnn : ∀ s, ‖fiberKernel E x r s‖ = fiberKernel E x r s := fun s =>
      Real.norm_of_nonneg (fiberKernel_nonneg E hx_orig r s)
    dsimp only [Function.uncurry]
    simp_rw [hnn]
    exact hr.2.symm
  exact ⟨hjoint, hrow, hcol⟩

/-- Pull the Stein–Weiss bilinear bound back along the two radial energy measures. -/
lemma fiberKernel_bilinear {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let μ := TailsAndChart.firstMarginal x.1 E.P M
    let ν := TailsAndChart.firstMarginal x.2 E.Q M
    ∃ C_bil : ℝ≥0∞, C_bil ≠ ∞ ∧ ∀ (h k : ℝ → ℝ≥0∞), AEMeasurable h μ → AEMeasurable k ν →
      ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h r * k s ∂ν ∂μ ≤
        C_bil * eLpNorm h (ENNReal.ofReal E.p) μ * eLpNorm k (ENNReal.ofReal E.r) ν := by
  intro M μ ν
  have : Nonempty (Fin n) := LiebExistence.finNonempty E
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hp0 : 0 < E.p := zero_lt_one.trans hid.p_gt
  have hr0 : 0 < E.r := zero_lt_one.trans hid.r_gt
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := regular_and_energy E hx
  have ⟨_, hf, hv, _, _⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hcrit : Riesz.Critical (Module.finrank ℝ (Space n)) E.α E.β E.γ E.p E.r := by
    rw [hdim]; exact E.admissible
  obtain ⟨C_sw, hC_sw_lt, hC_sw⟩ := HlsLean.SteinWeiss.bilinear (volume : Measure (Space n)) hcrit
  let ω : ℝ≥0∞ := (volume : Measure (Space n)).toSphere univ
  have hω_pos : 0 < ω := by
    have hreal : 0 < (volume : Measure (Space n)).toSphere.real univ := surface_real_univ_pos hn
    exact ENNReal.ofReal_pos.mpr hreal |>.trans_le (ENNReal.ofReal_toReal_le)
  have hω_top : ω ≠ ⊤ := (measure_lt_top _ _).ne
  have hωM_pos : 0 < ω * ENNReal.ofReal M := ENNReal.mul_pos hω_pos.ne' (ENNReal.ofReal_pos.mpr hM_pos).ne'
  have hωM_top : ω * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hω_top ENNReal.ofReal_ne_top
  let C_bil : ℝ≥0∞ := (ω * ENNReal.ofReal M)⁻¹ * C_sw * (ω * ENNReal.ofReal M) ^ (1 / E.p) * (ω * ENNReal.ofReal M) ^ (1 / E.r)
  have hC_bil_top : C_bil ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hC_sw_lt.ne) ?_) ?_
    · exact ENNReal.inv_ne_top.mpr hωM_pos.ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hωM_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hωM_top
  refine ⟨C_bil, hC_bil_top, fun h k hh hk => ?_⟩
  -- Reduce to measurable `h', k'` via `AEMeasurable.mk`
  let h' := hh.mk h
  let k' := hk.mk k
  have hh'_m : Measurable h' := hh.measurable_mk
  have hk'_m : Measurable k' := hk.measurable_mk
  have hh_eq : h =ᵐ[μ] h' := hh.ae_eq_mk
  have hk_eq : k =ᵐ[ν] k' := hk.ae_eq_mk
  have hLHS_eq : (∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h r * k s ∂ν ∂μ) =
      ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ := by
    refine lintegral_congr_ae (hh_eq.mono fun r hr => ?_)
    refine lintegral_congr_ae (hk_eq.mono fun s hs => ?_)
    dsimp only; rw [hr, hs]
  rw [hLHS_eq, eLpNorm_congr_ae hh_eq, eLpNorm_congr_ae hk_eq]
  -- Define radial test functions `F, G` on `Space n`
  let U := (physicalPairOfFields E x).1
  let V := (physicalPairOfFields E x).2
  have hU_m : Measurable U := by
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor]
    exact (measurable_norm.pow_const (-E.β)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
  have hV_m : Measurable V := by
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor]
    exact (measurable_norm.pow_const (-E.γ)).mul ((SecantSpectrum.unroll_measurable _ _).comp measurable_norm)
  let F : Space n → ℝ≥0∞ := fun y => ENNReal.ofReal (U y ^ E.P) * h' ‖y‖
  let G : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal (V z ^ E.Q) * k' ‖z‖
  have hF_m : Measurable F := ((hU_m.pow_const E.P).ennreal_ofReal).mul (hh'_m.comp measurable_norm)
  have hG_m : Measurable G := ((hV_m.pow_const E.Q).ennreal_ofReal).mul (hk'_m.comp measurable_norm)
  have hU_exp : ∀ t : ℝ, U (Real.exp t • SecantSpectrum.standardPole n) = Real.exp (-E.a * t) * x.1 t := fun t => by
    have hnm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one]
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, hnm,
      Real.log_exp, ← mul_assoc, Real.rpow_def_of_pos (Real.exp_pos t), ← Real.exp_add]
    congr 2; ring
  have hV_exp : ∀ s : ℝ, V (Real.exp s • SecantSpectrum.standardPole n) = Real.exp (-E.b * s) * x.2 s := fun s => by
    have hnm : ‖Real.exp s • SecantSpectrum.standardPole n‖ = Real.exp s := by
      rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos s).le, mul_one]
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll, hnm,
      Real.log_exp, ← mul_assoc, Real.rpow_def_of_pos (Real.exp_pos s), ← Real.exp_add]
    congr 2; ring
  have hPp : E.P * E.p = E.P + 1 := by
    have hp1 : E.p - 1 ≠ 0 := (sub_pos.mpr hid.p_gt).ne'
    unfold Exponents.P; field_simp [hp1]; ring
  have hQr : E.Q * E.r = E.Q + 1 := by
    have hr1 : E.r - 1 ≠ 0 := (sub_pos.mpr hid.r_gt).ne'
    unfold Exponents.Q; field_simp [hr1]; ring
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  -- Express the norms of the radial tests in terms of the two energy measures.
  have hnormF : eLpNorm F (ENNReal.ofReal E.p) volume = (ω * ENNReal.ofReal M) ^ (1 / E.p) * eLpNorm h' (ENNReal.ofReal E.p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    let gF : ℝ → ℝ≥0∞ := fun r => (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r) ^ E.p
    have hgF_m : Measurable gF := by
      unfold gF Secant.physical Secant.factor
      exact ((((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P).ennreal_ofReal.mul hh'_m).pow_const E.p
    have hL : (∫⁻ y : Space n, F y ^ E.p) = ω * ∫⁻ t : ℝ, ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p := by
      change (∫⁻ y : Space n, gF ‖y‖) = _
      rw [lintegral_radial_log hgF_m]
      congr 1
      refine lintegral_congr fun t => ?_
      dsimp only [gF]
      have hexp_eq : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) = Real.exp (-E.a * t) * x.1 t := by
        simpa only [U, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one] using hU_exp t
      rw [hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hx1_pos t) _)),
        Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx1_pos t) _).le,
        ← Real.exp_mul, ← Real.rpow_mul (hx1_pos t).le, hPp, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      have h0 : (n : ℝ) * t + (-E.a * t * E.P) * E.p = 0 := by
        have : E.a * (E.P * E.p) = (n : ℝ) := by rw [hPp]; exact haP1
        linear_combination -t * this
      rw [h0, Real.exp_zero, one_mul]
    have hR : (∫⁻ r, h' r ^ E.p ∂μ) = (ENNReal.ofReal M)⁻¹ * ∫⁻ t : ℝ, ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p := by
      unfold μ TailsAndChart.firstMarginal
      rw [lintegral_map (hh'_m.pow_const E.p) Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M))
          (g := fun t : ℝ => h' (Real.exp t) ^ E.p)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.aemeasurable)
          ((hh'_m.comp Real.measurable_exp).pow_const E.p).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)⁻¹
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1)) * h' (Real.exp t) ^ E.p)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).ennreal_ofReal.mul
            ((hh'_m.comp Real.measurable_exp).pow_const E.p)).aemeasurable)]
      refine lintegral_congr fun t => ?_
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hx1_pos t) _).le, ENNReal.ofReal_inv_of_pos hM_pos, mul_comm (ENNReal.ofReal _)]
    rw [hL, hR, mul_assoc, ← mul_assoc (ENNReal.ofReal M),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hnormG : eLpNorm G (ENNReal.ofReal E.r) volume = (ω * ENNReal.ofReal M) ^ (1 / E.r) * eLpNorm k' (ENNReal.ofReal E.r) ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    simp only [enorm_eq_self]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    let gG : ℝ → ℝ≥0∞ := fun r => (ENNReal.ofReal ((Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q) * k' r) ^ E.r
    have hgG_m : Measurable gG := by
      unfold gG Secant.physical Secant.factor
      exact ((((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q).ennreal_ofReal.mul hk'_m).pow_const E.r
    have hL : (∫⁻ z : Space n, G z ^ E.r) = ω * ∫⁻ s : ℝ, ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r := by
      change (∫⁻ z : Space n, gG ‖z‖) = _
      rw [lintegral_radial_log hgG_m]
      congr 1
      refine lintegral_congr fun s => ?_
      dsimp only [gG]
      have hexp_eq : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp s) = Real.exp (-E.b * s) * x.2 s := by
        simpa only [V, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg (Real.exp_pos s).le, mul_one] using hV_exp s
      rw [hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx2_pos s).le, ← Real.exp_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hx2_pos s) _)),
        Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx2_pos s) _).le,
        ← Real.exp_mul, ← Real.rpow_mul (hx2_pos s).le, hQr, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      have h0 : (n : ℝ) * s + (-E.b * s * E.Q) * E.r = 0 := by
        have : E.b * (E.Q * E.r) = (n : ℝ) := by rw [hQr]; exact hbQ1
        linear_combination -s * this
      rw [h0, Real.exp_zero, one_mul]
    have hR : (∫⁻ s, k' s ^ E.r ∂ν) = (ENNReal.ofReal M)⁻¹ * ∫⁻ s : ℝ, ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r := by
      unfold ν TailsAndChart.firstMarginal
      rw [lintegral_map (hk'_m.pow_const E.r) Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M))
          (g := fun s : ℝ => k' (Real.exp s) ^ E.r)
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal.aemeasurable)
          ((hk'_m.comp Real.measurable_exp).pow_const E.r).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)⁻¹
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1)) * k' (Real.exp s) ^ E.r)
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).ennreal_ofReal.mul
            ((hk'_m.comp Real.measurable_exp).pow_const E.r)).aemeasurable)]
      refine lintegral_congr fun s => ?_
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hx2_pos s) _).le, ENNReal.ofReal_inv_of_pos hM_pos, mul_comm (ENNReal.ofReal _)]
    rw [hL, hR, mul_assoc, ← mul_assoc (ENNReal.ofReal M),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  -- Use polar disintegration and rotational invariance for the bilinear form.
  have hform_eq : ω * ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ =
      HlsLean.SteinWeiss.form volume (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (Space n)) E.α E.β E.γ) F G := by
    rw [hdim]
    -- Directly evaluate `form` by `lintegral_prod`
    have hRHS_fub : HlsLean.SteinWeiss.form volume (HlsLean.SteinWeiss.kernel n E.α E.β E.γ) F G =
        ∫⁻ y : Space n, (‖y‖ₑ ^ (-E.β) * F y) *
          (∫⁻ z : Space n, ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
      unfold HlsLean.SteinWeiss.form HlsLean.SteinWeiss.kernel
      have hm_sw : Measurable (fun p : Space n × Space n =>
          F p.1 * (‖p.1‖ₑ ^ (-E.β) * ‖p.1 - p.2‖ₑ ^ (E.α - (n : ℝ)) * ‖p.2‖ₑ ^ (-E.γ) * G p.2)) := by
        have hm1 : Measurable (fun p : Space n × Space n => ‖p.1‖ₑ ^ (-E.β)) :=
          (measurable_fst.enorm).pow_const (-E.β)
        have hm2 : Measurable (fun p : Space n × Space n => ‖p.1 - p.2‖ₑ ^ (E.α - (n : ℝ))) :=
          ((measurable_fst.sub measurable_snd).enorm).pow_const (E.α - (n : ℝ))
        have hm3 : Measurable (fun p : Space n × Space n => ‖p.2‖ₑ ^ (-E.γ)) :=
          (measurable_snd.enorm).pow_const (-E.γ)
        exact (hF_m.comp measurable_fst).mul (((hm1.mul hm2).mul hm3).mul (hG_m.comp measurable_snd))
      rw [lintegral_prod _ hm_sw.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hpull : (fun z : Space n => F y * (‖y‖ₑ ^ (-E.β) * ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * ‖z‖ₑ ^ (-E.γ) * G z)) =
          fun z => (‖y‖ₑ ^ (-E.β) * F y) * (‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
        ext z; ring
      rw [hpull, lintegral_const_mul'']
      exact (((measurable_const.sub measurable_id).enorm.pow_const (E.α - (n : ℝ))).mul
        ((measurable_id.enorm.pow_const (-E.γ)).mul hG_m)).aemeasurable
    -- Compute inner `z`-integral for `y = exp t • e₀` via polar coordinates
    let fG : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r ^ (-E.γ) *
      (ENNReal.ofReal ((Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q) * k' r)
    have hfG_m : Measurable fG := by
      unfold fG Secant.physical Secant.factor
      exact ((measurable_id.ennreal_ofReal).pow_const (-E.γ)).mul
        ((((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q).ennreal_ofReal.mul hk'_m)
    have hfG_eq : ∀ z : Space n, ‖z‖ₑ ^ (-E.γ) * G z = fG ‖z‖ := fun z => by
      simp only [fG, G, V, physicalPairOfFields, ofReal_norm]
    have hinner : ∀ t : ℝ,
        (∫⁻ z : Space n, ‖Real.exp t • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) =
        ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) *
          (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * k' (Real.exp s) := fun t => by
      let e₀ := SecantSpectrum.standardPole n
      let μs := (volume : Measure (Space n))
      let νs := Measure.volumeIoiPow (n - 1)
      have mp := μs.measurePreserving_homeomorphUnitSphereProd
      rw [hdim] at mp
      have hc : (∫⁻ z : Space n, ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖) =
          ∫⁻ p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ),
            ‖Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG p.2
            ∂μs.toSphere.prod νs := by
        have hc0 : (∫⁻ z : Space n, ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖) =
            ∫⁻ z : ({(0 : Space n)}ᶜ : Set (Space n)),
              ‖Real.exp t • e₀ - (z : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG ‖(z : Space n)‖
              ∂(μs.comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl
            (fun z : Space n => ‖Real.exp t • e₀ - z‖ₑ ^ (E.α - (n : ℝ)) * fG ‖z‖),
            restrict_compl_singleton]
        rw [hc0, ← mp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        refine lintegral_congr fun w => ?_
        have hw0 : (w : Space n) ≠ 0 := w.2
        simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hν_ae : ∀ᵐ r : Ioi (0 : ℝ) ∂νs, (r : ℝ) ≠ Real.exp t := by
        have hsub : ({⟨Real.exp t, Real.exp_pos t⟩} : Set (Ioi (0 : ℝ))) = Subtype.val ⁻¹' {Real.exp t} := by
          ext r; simp [Subtype.ext_iff]
        change νs {r : Ioi (0 : ℝ) | ¬ (r : ℝ) ≠ Real.exp t} = 0
        simp only [not_not]
        have hset : {r : Ioi (0 : ℝ) | (r : ℝ) = Real.exp t} = {⟨Real.exp t, Real.exp_pos t⟩} := by
          ext r; simp [Subtype.ext_iff]
        rw [hset]
        unfold νs Measure.volumeIoiPow
        apply withDensity_absolutelyContinuous
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => MeasurableSet.subtype_image measurableSet_Ioi hs) _ (measurableSet_singleton _), hsub]
        exact measure_mono_null (image_preimage_subset _ _) (measure_singleton _)
      simp_rw [hfG_eq]
      rw [hc, lintegral_prod_symm]
      · have hstep1 : (∫⁻ r : Ioi (0 : ℝ), ∫⁻ θ : Metric.sphere (0 : Space n) 1,
            ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG r ∂μs.toSphere ∂νs) =
            ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r ∂νs := by
          refine lintegral_congr_ae ?_
          filter_upwards [hν_ae] with r hrt
          have hr_pos : 0 < (r : ℝ) := r.2
          have hm_θ : Measurable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            unfold riesz; fun_prop
          have hgap : 0 < |Real.exp t - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hrt))
          have hint_θ : Integrable (fun θ : Metric.sphere (0 : Space n) 1 =>
              riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) μs.toSphere := by
            refine Integrable.of_bound hm_θ.aestronglyMeasurable (|Real.exp t - (r : ℝ)| ^ (-((n : ℝ) - E.α)))
              (ae_of_all _ fun θ => ?_)
            unfold riesz
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hlow : |Real.exp t - (r : ℝ)| ≤ ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have h1 := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at h1
              exact h1
            exact Real.rpow_le_rpow_of_nonpos hgap hlow (neg_nonpos.mpr hl.le)
          have hrew : (fun θ : Metric.sphere (0 : Space n) 1 =>
              ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ₑ ^ (E.α - (n : ℝ)) * fG r) =
              fun θ : Metric.sphere (0 : Space n) 1 =>
                fG r * ENNReal.ofReal (riesz ((n : ℝ) - E.α) (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))) := by
            ext θ
            rw [mul_comm]
            congr 1
            have hne_θ : 0 < ‖Real.exp t • e₀ - (r : ℝ) • (θ : Space n)‖ := by
              have hlow := abs_norm_sub_norm_le (Real.exp t • e₀) ((r : ℝ) • (θ : Space n))
              rw [norm_smul, norm_smul, he, mem_sphere_zero_iff_norm.mp θ.2,
                Real.norm_of_nonneg (Real.exp_pos t).le, Real.norm_of_nonneg hr_pos.le, mul_one, mul_one] at hlow
              exact hgap.trans_le hlow
            unfold riesz
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hne_θ, show E.α - (n : ℝ) = -((n : ℝ) - E.α) by ring]
          rw [hrew, lintegral_const_mul'' _ hm_θ.ennreal_ofReal.aemeasurable,
            ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
          rfl
        rw [hstep1]
        -- Substitute `r = exp s` in `∫⁻ r ∂νs`
        have hK_m : Measurable (fun r : ℝ => (SecantSpectrum.standardKernel E).K (Real.exp t) r) :=
          (SecantSpectrum.haar_measurable _ _).of_uncurry_left
        unfold νs Measure.volumeIoiPow
        rw [lintegral_withDensity_eq_lintegral_mul₀
            (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (n - 1)))
            (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r)
            ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
            ((hK_m.ennreal_ofReal.mul hfG_m).comp measurable_subtype_coe).aemeasurable]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * (ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r))]
        have hexp := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
          MeasurableSet.univ (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
          Real.exp_injective.injOn (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * (ENNReal.ofReal ((SecantSpectrum.standardKernel E).K (Real.exp t) r) * fG r))
        rw [image_univ, Real.range_exp, setLIntegral_univ] at hexp
        rw [hexp]
        refine lintegral_congr fun s => ?_
        have hs := Real.exp_pos s
        have hK_nn : 0 ≤ (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) :=
          integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
        have hexp_eq : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp s) = Real.exp (-E.b * s) * x.2 s := by
          simpa only [V, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg hs.le, mul_one] using hV_exp s
        have hpow_nat : Real.exp s ^ (n - 1) = Real.exp (((n : ℝ) - 1) * s) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hs, Real.log_exp]
          congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
        dsimp only [fG]
        rw [abs_of_pos hs, hpow_nat, hexp_eq, Real.mul_rpow (Real.exp_pos _).le (hx2_pos s).le, ← Real.exp_mul,
          ENNReal.ofReal_rpow_of_pos hs, ← Real.exp_mul]
        simp only [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) hK_nn),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) hK_nn) (Real.exp_pos _).le)]
        congr 1
        have hexp_comb : Real.exp s * Real.exp (((n : ℝ) - 1) * s) * Real.exp (s * -E.γ) * Real.exp (-E.b * s * E.Q) =
            Real.exp ((E.b - E.γ) * s) := by
          simp only [← Real.exp_add]; congr 1; linear_combination s * hbQ1.symm
        linear_combination (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q * hexp_comb
      · have hm_p : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
            ‖Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)‖ₑ ^ (E.α - (n : ℝ))) := by
          have hm0 : Measurable (fun p : Metric.sphere (0 : Space n) 1 × Ioi (0 : ℝ) =>
              Real.exp t • e₀ - (p.2 : ℝ) • (p.1 : Space n)) := by fun_prop
          exact (hm0.enorm).pow_const (E.α - (n : ℝ))
        exact (hm_p.mul (hfG_m.comp (measurable_subtype_coe.comp measurable_snd))).aemeasurable
    -- Now integrate outer `y` in polar coordinates!
    rw [hRHS_fub]
    let outer : ℝ → ℝ≥0∞ := fun r =>
      (ENNReal.ofReal r ^ (-E.β) * (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r)) *
      (∫⁻ z : Space n, ‖r • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z))
    have houter_eq : ∀ y : Space n,
        (‖y‖ₑ ^ (-E.β) * F y) * (∫⁻ z : Space n, ‖y - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) = outer ‖y‖ := fun y => by
      dsimp only [outer, F, U, physicalPairOfFields]
      rw [← ofReal_norm y]
      congr 1
      have hnm : ‖y‖ = ‖‖y‖ • SecantSpectrum.standardPole n‖ := by
        rw [norm_smul, he, Real.norm_of_nonneg (norm_nonneg y), mul_one]
      have hrl := radial_lintegral (fun d => ENNReal.ofReal d ^ (E.α - (n : ℝ))) fG hnm
      simpa only [hfG_eq, ofReal_norm] using hrl
    have houter_m : Measurable outer := by
      unfold outer
      have hm1 : Measurable (fun r : ℝ =>
          ENNReal.ofReal r ^ (-E.β) * (ENNReal.ofReal ((Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P) * h' r)) := by
        unfold Secant.physical Secant.factor
        exact ((measurable_id.ennreal_ofReal).pow_const (-E.β)).mul
          ((((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P).ennreal_ofReal.mul hh'_m)
      have hm2 : Measurable (fun r : ℝ => ∫⁻ z : Space n, ‖r • SecantSpectrum.standardPole n - z‖ₑ ^ (E.α - (n : ℝ)) * (‖z‖ₑ ^ (-E.γ) * G z)) := by
        have hm_rz : Measurable (fun p : ℝ × Space n => ‖p.1 • SecantSpectrum.standardPole n - p.2‖ₑ ^ (E.α - (n : ℝ)) * (‖p.2‖ₑ ^ (-E.γ) * G p.2)) := by
          have hm0 : Measurable (fun p : ℝ × Space n => p.1 • SecantSpectrum.standardPole n - p.2) := by fun_prop
          exact ((hm0.enorm).pow_const (E.α - (n : ℝ))).mul (((measurable_snd.enorm).pow_const (-E.γ)).mul (hG_m.comp measurable_snd))
        exact hm_rz.lintegral_prod_right'
      exact hm1.mul hm2
    simp_rw [houter_eq]
    rw [lintegral_radial_log houter_m]
    -- Also expand the LHS `ω * M * ∫⁻ r, ∫⁻ s, ‖K r s‖ₑ * h' r * k' s ∂ν ∂μ`
    have hLHS_exp : ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ =
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * outer (Real.exp t) := by
      have : IsProbabilityMeasure ν := (firstMarginal_props hx2_pos hint2 hM_pos hE_eq).1
      have hm_inner : Measurable (fun r : ℝ => ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν) :=
        ((((fiberKernel_measurable E x).enorm).mul (hh'_m.comp measurable_fst)).mul (hk'_m.comp measurable_snd)).lintegral_prod_right'
      rw [show μ = Measure.map Real.exp (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (E.P + 1) x.1 t / M)) from rfl,
        lintegral_map hm_inner Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M))
          (g := fun t : ℝ => ∫⁻ s, ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s ∂ν)
          (((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.aemeasurable)
          (hm_inner.comp Real.measurable_exp).aemeasurable]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul'' (ENNReal.ofReal M)
          (f := fun t : ℝ => ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) * ∫⁻ s, ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s ∂ν)
          ((((x.1.continuous.measurable.pow_const (E.P + 1)).div_const M).ennreal_ofReal.mul (hm_inner.comp Real.measurable_exp)).aemeasurable)]
      refine lintegral_congr fun t => ?_
      have ht := Real.exp_pos t
      have hm_s : Measurable (fun s : ℝ => ‖fiberKernel E x (Real.exp t) s‖ₑ * h' (Real.exp t) * k' s) :=
        (((fiberKernel_measurable E x).comp ((measurable_const (a := Real.exp t)).prodMk measurable_id)).enorm.mul measurable_const).mul hk'_m
      rw [show ν = Measure.map Real.exp (volume.withDensity fun y => ENNReal.ofReal (TailsAndChart.power (E.Q + 1) x.2 y / M)) from rfl,
        lintegral_map hm_s Real.measurable_exp]
      simp only [TailsAndChart.power]
      rw [lintegral_withDensity_eq_lintegral_mul₀
          (f := fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M))
          (g := fun s : ℝ => ‖fiberKernel E x (Real.exp t) (Real.exp s)‖ₑ * h' (Real.exp t) * k' (Real.exp s))
          (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal.aemeasurable)
          (hm_s.comp Real.measurable_exp).aemeasurable]
      simp only [Pi.mul_apply]
      -- Simplify `outer (Real.exp t)`
      dsimp only [outer]
      rw [hinner t, ENNReal.ofReal_rpow_of_pos ht, ← Real.exp_mul]
      have hexp_u : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) = Real.exp (-E.a * t) * x.1 t := by
        simpa only [U, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg ht.le, mul_one] using hU_exp t
      rw [hexp_u, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul]
      -- Pull factors inside the `s`-lintegral on BOTH sides!
      have hm_R : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) *
          (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * k' (Real.exp s)) := by
        have hK_m : Measurable (fun s : ℝ => (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s)) :=
          ((SecantSpectrum.haar_measurable (SecantSpectrum.standardPole n) ((n : ℝ) - E.α)).of_uncurry_left (x := Real.exp t)).comp Real.measurable_exp
        exact (((((measurable_const.mul measurable_id).exp).mul hK_m).mul
          (x.2.continuous.measurable.pow_const E.Q)).ennreal_ofReal).mul (hk'_m.comp Real.measurable_exp)
      have hm_L : Measurable (fun s : ℝ => ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
          (‖fiberKernel E x (Real.exp t) (Real.exp s)‖ₑ * h' (Real.exp t) * k' (Real.exp s))) :=
        (((x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M).ennreal_ofReal).mul (hm_s.comp Real.measurable_exp)
      rw [← mul_assoc (ENNReal.ofReal M), ← lintegral_const_mul'' _ hm_L.aemeasurable,
        ← mul_assoc (ENNReal.ofReal (Real.exp ((n : ℝ) * t))), ← lintegral_const_mul'' _ hm_R.aemeasurable]
      refine lintegral_congr fun s => ?_
      have hK_nn : 0 ≤ (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) :=
        integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
      have hFK_val : fiberKernel E x (Real.exp t) (Real.exp s) =
          M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
            Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s) := by
        unfold fiberKernel SecantSpectrum.unroll
        simp only [Real.exp_pos, and_self, ↓reduceIte, Real.log_exp]
        rw [Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
        dsimp only [M]; ring
      rw [Real.enorm_eq_ofReal (fiberKernel_nonneg E hx _ _), hFK_val]
      -- Rearrange scalar ENNReal.ofReal factors on both sides!
      have hLHS_r : ENNReal.ofReal M * ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) *
          (ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
            (ENNReal.ofReal (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
              Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s)) *
            h' (Real.exp t) * k' (Real.exp s))) =
          ENNReal.ofReal (Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) *
            (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.1 t ^ E.P * x.2 s ^ E.Q) *
          (h' (Real.exp t) * k' (Real.exp s)) := by
        have hM0 : 0 < M := hM_pos
        have hnn1 : 0 ≤ x.1 t ^ (E.P + 1) / M := div_nonneg (Real.rpow_pos_of_pos (hx1_pos t) _).le hM0.le
        have hnn2 : 0 ≤ x.2 s ^ (E.Q + 1) / M := div_nonneg (Real.rpow_pos_of_pos (hx2_pos s) _).le hM0.le
        have hnn3 : 0 ≤ M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
            Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0.le hK_nn) (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_pos (hx1_pos t) (hx2_pos s)).le
        calc _ = (ENNReal.ofReal M * ENNReal.ofReal (x.1 t ^ (E.P + 1) / M) *
                  ENNReal.ofReal (x.2 s ^ (E.Q + 1) / M) *
                  ENNReal.ofReal (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
                    Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s))) *
                  (h' (Real.exp t) * k' (Real.exp s)) := by ring
          _ = ENNReal.ofReal (M * (x.1 t ^ (E.P + 1) / M) * (x.2 s ^ (E.Q + 1) / M) *
                (M * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) *
                  Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) / (x.1 t * x.2 s))) *
                (h' (Real.exp t) * k' (Real.exp s)) := by
                rw [← ENNReal.ofReal_mul hM0.le, ← ENNReal.ofReal_mul (mul_nonneg hM0.le hnn1),
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM0.le hnn1) hnn2)]
          _ = _ := by
                congr 2
                rw [Real.rpow_add_one (hx1_pos t).ne', Real.rpow_add_one (hx2_pos s).ne']
                field_simp [hM0.ne', (hx1_pos t).ne', (hx2_pos s).ne']
      have hRHS_r : ENNReal.ofReal (Real.exp ((n : ℝ) * t)) *
          (ENNReal.ofReal (Real.exp (t * -E.β)) *
            (ENNReal.ofReal (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) * h' (Real.exp t))) *
          (ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) *
            k' (Real.exp s)) =
          ENNReal.ofReal (Real.exp ((E.a - E.β) * t) * Real.exp ((E.b - E.γ) * s) *
            (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.1 t ^ E.P * x.2 s ^ E.Q) *
          (h' (Real.exp t) * k' (Real.exp s)) := by
        have hnn1 : 0 ≤ Real.exp (-E.a * t * E.P) * x.1 t ^ E.P := mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (hx1_pos t) _).le
        have hnn2 : 0 ≤ Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hK_nn) (Real.rpow_pos_of_pos (hx2_pos s) _).le
        calc _ = (ENNReal.ofReal (Real.exp ((n : ℝ) * t)) * ENNReal.ofReal (Real.exp (t * -E.β)) *
                  ENNReal.ofReal (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) *
                  ENNReal.ofReal (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q)) *
                  (h' (Real.exp t) * k' (Real.exp s)) := by ring
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * t) * Real.exp (t * -E.β) * (Real.exp (-E.a * t * E.P) * x.1 t ^ E.P) *
                (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q)) *
                (h' (Real.exp t) * k' (Real.exp s)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                  ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnn1)]
          _ = _ := by
                congr 2
                have hexp_t : Real.exp ((n : ℝ) * t) * Real.exp (t * -E.β) * Real.exp (-E.a * t * E.P) = Real.exp ((E.a - E.β) * t) := by
                  simp only [← Real.exp_add]; congr 1; linear_combination t * haP1.symm
                linear_combination x.1 t ^ E.P * (Real.exp ((E.b - E.γ) * s) * (SecantSpectrum.standardKernel E).K (Real.exp t) (Real.exp s) * x.2 s ^ E.Q) * hexp_t
      rw [hLHS_r, hRHS_r]
    rw [mul_assoc, hLHS_exp]
  -- Divide the Stein–Weiss inequality by the common energy.
  have hsw := hC_sw hF_m.aemeasurable hG_m.aemeasurable
  rw [← hform_eq, hnormF, hnormG] at hsw
  calc ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ
      = (ω * ENNReal.ofReal M)⁻¹ * (ω * ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hωM_pos.ne' hωM_top, one_mul]
    _ ≤ (ω * ENNReal.ofReal M)⁻¹ * (C_sw * ((ω * ENNReal.ofReal M) ^ (1 / E.p) * eLpNorm h' (ENNReal.ofReal E.p) μ) *
          ((ω * ENNReal.ofReal M) ^ (1 / E.r) * eLpNorm k' (ENNReal.ofReal E.r) ν)) := by
          gcongr
    _ = C_bil * eLpNorm h' (ENNReal.ofReal E.p) μ * eLpNorm k' (ENNReal.ofReal E.r) ν := by
          dsimp only [C_bil]; ring

/-- Spherical-triangle monotonicity certificate for `fiberKernel E x` in all dimensions `n ≥ 1`. -/
lemma fiberKernel_triangles : ∀ {n : ℕ} (E : Exponents n) (_ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (_hx : x ∈ solutions E)
    (_hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
             StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)),
    Nonempty (Triangles (fiberKernel E x))
  | 0, E, _, _, _, _ => by
      have hn : 1 ≤ (0 : ℕ) := by exact_mod_cast E.admissible.dim
      omega
  | 1, E, _, x, hx, hdec => by
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (regular_and_energy E hx).2.2.2.2.2.2.1
      have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
      have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
      let M := ∫ t, x.1 t ^ (E.P + 1)
      let X := SecantSpectrum.unroll (E.a - E.β) x.1
      let Y := SecantSpectrum.unroll (E.b - E.γ) x.2
      refine ⟨⟨SphericalMean.rays (((1 : ℕ) : ℝ) - E.α) (sub_pos.mpr E.admissible.subdim),
        M * (SecantSpectrum.surface 1).real univ, X, Y,
        mul_pos hM_pos (SecantSpectrum.surface_pos one_pos),
        fun r _ => mul_pos (Real.exp_pos _) (hx1_pos _),
        fun s _ => mul_pos (Real.exp_pos _) (hx2_pos _), hdec.1, hdec.2, ?_, ?_⟩⟩
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel SecantSpectrum.poleOne (((1 : ℕ) : ℝ) - E.α)).K r s / (X r * Y s) = _
        rw [SecantSpectrum.haar_rays_mean _ hr hrs, mul_assoc]; rfl
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel SecantSpectrum.poleOne (((1 : ℕ) : ℝ) - E.α)).K s r / (X s * Y r) = _
        rw [SecantSpectrum.haar_symm SecantSpectrum.poleOne_unit, SecantSpectrum.haar_rays_mean _ hr hrs,
          mul_assoc, mul_comm (X s) (Y r)]; rfl
  | m + 2, E, ho, x, hx, hdec => by
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (regular_and_energy E hx).2.2.2.2.2.2.1
      have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
      have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
      let M := ∫ t, x.1 t ^ (E.P + 1)
      let X := SecantSpectrum.unroll (E.a - E.β) x.1
      let Y := SecantSpectrum.unroll (E.b - E.γ) x.2
      refine ⟨⟨SphericalMean.polar m E.α E.admissible.order ho,
        M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0), X, Y,
        mul_pos hM_pos (mul_pos (SecantSpectrum.surface_pos (Nat.succ_pos _))
          (Riesz.meanAngle_pos m 0 (by norm_num))),
        fun r _ => mul_pos (Real.exp_pos _) (hx1_pos _),
        fun s _ => mul_pos (Real.exp_pos _) (hx2_pos _), hdec.1, hdec.2, ?_, ?_⟩⟩
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel (SecantSpectrum.pole m) (((m + 2 : ℕ) : ℝ) - E.α)).K r s / (X r * Y s) = _
        push_cast
        rw [SecantSpectrum.haar_polar m E.α hr hrs]
        change _ = M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
          Riesz.angular m E.α r s / (X r * Y s)
        ring
      · intro r s hr hrs
        have hs : 0 < s := hr.trans hrs
        unfold fiberKernel
        simp only [hr, hs, and_self, ↓reduceIte]
        change M * (SecantSpectrum.haarKernel (SecantSpectrum.pole m) (((m + 2 : ℕ) : ℝ) - E.α)).K s r / (X s * Y r) = _
        push_cast
        rw [SecantSpectrum.haar_symm (SecantSpectrum.pole_unit m), SecantSpectrum.haar_polar m E.α hr hrs]
        change _ = M * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
          Riesz.angular m E.α r s / (Y r * X s)
        ring

private lemma fiberKernel_condOp_compact_repr {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let hfe := regular_and_energy E hx
    let hμ := firstMarginal_props hx.2.1.pos hfe.2.2.2.2.1 hfe.2.2.2.2.2.2.1 rfl
    let hν := firstMarginal_props hx.2.2.1.pos hfe.2.2.2.2.2.1 hfe.2.2.2.2.2.2.1 hfe.2.2.2.2.2.2.2
    let hlaw := fiberKernel_law E hx
    let hmeas := fiberKernel_measurable E x
    let hnn : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
        ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M, 0 ≤ fiberKernel E x r s :=
      ae_of_all _ fun r => ae_of_all _ fun s => fiberKernel_nonneg E hx r s
    have : IsProbabilityMeasure (TailsAndChart.firstMarginal x.1 E.P M) := hμ.1
    have : IsProbabilityMeasure (TailsAndChart.firstMarginal x.2 E.Q M) := hν.1
    IsCompactOperator (Compactness.condOp hlaw hmeas hnn) ∧
      Riesz.Represents (Compactness.condOp hlaw hmeas hnn) (fiberKernel E x) := by
  intro M hfe hμ hν hlaw hmeas hnn _ _
  have hid := Riesz.steinWeiss E.admissible
  obtain ⟨C_bil, hC_bil_top, hbil⟩ := fiberKernel_bilinear E hx
  have hsub : 1 < 1 / E.p + 1 / E.r := LiebExistence.inv_p_add_inv_r_gt_one E
  have hcr := Compactness.condOp_compact_of_bilinear hlaw hmeas hnn hid.p_gt hid.r_gt hsub hC_bil_top hbil
  exact ⟨hcr.1, hcr.2.1⟩

/-- Assemble the triangle certificate and the conditional operator on the two marginals. -/
noncomputable def radialOfSolution {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E)
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Global.RadialData :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hfe := regular_and_energy E hx
  let hμ := firstMarginal_props hx.2.1.pos hfe.2.2.2.2.1 hfe.2.2.2.2.2.2.1 rfl
  let hν := firstMarginal_props hx.2.2.1.pos hfe.2.2.2.2.2.1 hfe.2.2.2.2.2.2.1 hfe.2.2.2.2.2.2.2
  let hlaw := fiberKernel_law E hx
  let hmeas := fiberKernel_measurable E x
  let hnn : ∀ᵐ r ∂TailsAndChart.firstMarginal x.1 E.P M,
      ∀ᵐ s ∂TailsAndChart.firstMarginal x.2 E.Q M, 0 ≤ fiberKernel E x r s :=
    ae_of_all _ fun r => ae_of_all _ fun s => fiberKernel_nonneg E hx r s
  haveI : IsProbabilityMeasure (TailsAndChart.firstMarginal x.1 E.P M) := hμ.1
  haveI : IsProbabilityMeasure (TailsAndChart.firstMarginal x.2 E.Q M) := hν.1
  { μ := TailsAndChart.firstMarginal x.1 E.P M
    ν := TailsAndChart.firstMarginal x.2 E.Q M
    probμ := hμ.1
    probν := hν.1
    atomμ := hμ.2.1
    atomν := hν.2.1
    suppμ := hμ.2.2.1
    suppν := hν.2.2.1
    fullμ := hμ.2.2.2
    fullν := hν.2.2.2
    K := fiberKernel E x
    law := hlaw
    geometry := Or.inl (fiberKernel_triangles E ho hx hdec)
    C := Compactness.condOp hlaw hmeas hnn
    measurable := hmeas
    compactC := (fiberKernel_condOp_compact_repr E hx).1
    reprC := (fiberKernel_condOp_compact_repr E hx).2 }

/-- The same energy normalizes the two marginals and the off-diagonal kernel. -/
def law_of_solution {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ solutions E)
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    TailsAndChart.RadialLaw (radialOfSolution E ho hx hdec) (ChartEstimates.model E) (TailsAndChart.fields x) where
  M := ∫ t, x.1 t ^ (E.P + 1)
  pos := (regular_and_energy E hx).2.2.2.2.2.2.1
  left := rfl
  right := rfl
  kernel := fun _ _ hne => fiberKernel_exp E x hne

end HlsLean.SublinearChart.Physical

namespace HlsLean.SublinearChart.Reflection
/- The radial reflection argument from Phase 2A uses only positivity
at the stage of the restriction estimate. Keep both conclusions. -/
section RadialReflection
open Global MovingPlanes OddReflection Real Papers.arxiv_2607_05922
open scoped InnerProductSpace ENNReal

variable {n : ℕ} {l m P Q : ℝ} {e x : Space n} {U V : Space n → ℝ}

private lemma valid_ne (hm : m < 0) (hx : Valid e m x) : x ≠ 0 := by
  intro h
  have := hx.1.trans hm
  simp [h] at this

private lemma ae_valid (he : ‖e‖ = 1) (m : ℝ) :
    ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), Valid e m x := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  have hplane : ∀ᵐ x ∂volume, x ∉ movingPlane e m := by
    rw [ae_iff]
    simpa [movingPlane] using volume_movingPlane_eq_zero he m
  filter_upwards [ae_restrict_mem (measurableSet_movingHalfSpace e m),
    ae_restrict_of_ae hplane, ae_restrict_of_ae (volume.ae_ne (reflectMovingPlane e m 0))]
    with x hx hxp h0
  refine ⟨lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hx) hxp, ?_⟩
  intro h
  exact h0 (by rw [← h, reflectMovingPlane_reflectMovingPlane he])

private lemma bad_measurable (hU : Regular U) (e : Space n) (m : ℝ) :
    MeasurableSet (bad e m U) := by
  have hr : Measurable (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  have hi : Measurable fun x => inner ℝ x e := (continuous_id.inner continuous_const).measurable
  exact ((measurableSet_lt hi measurable_const).inter
    (measurableSet_eq_fun hr measurable_const).compl).inter
      (measurableSet_lt (hU.meas.comp hr) hU.meas)

private lemma defect_measurable (hU : Regular U) (e : Space n) (m : ℝ) :
    Measurable (defect e m U) := by
  have hr : Measurable (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  exact (measurable_const.sub ((hU.meas.comp hr).div hU.meas)).indicator (bad_measurable hU e m)

private lemma defect_eq (hU : Regular U) (hm : m < 0) (hx : Valid e m x) :
    defect e m U x = max (1 - U (reflectMovingPlane e m x) / U x) 0 := by
  have hp := hU.pos _ (valid_ne hm hx)
  unfold defect
  by_cases h : U (reflectMovingPlane e m x) < U x
  · rw [indicator_of_mem (show x ∈ bad e m U from ⟨hx,h⟩),
      max_eq_left (sub_nonneg.mpr ((div_lt_one hp).mpr h).le)]
  · rw [indicator_of_notMem (show x ∉ bad e m U from fun b => h b.2),
      max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (le_of_not_gt h)))]

private lemma defect_range (hU : Regular U) (hm : m < 0) (e x : Space n) :
    0 ≤ defect e m U x ∧ defect e m U x ≤ 1 := by
  by_cases hx : Valid e m x
  · rw [defect_eq hU hm hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg
      (hU.pos _ hx.2).le (hU.pos _ (valid_ne hm hx)).le)) zero_le_one⟩
  · simp [defect, indicator_of_notMem (show x ∉ bad e m U from fun b => hx b.1)]

private def RadialDecay (U : Space n → ℝ) :=
  ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ x, U x = f ‖x‖

private theorem no_second_plane (he : ‖e‖ = 1) (hm : m < 0)
    (hu : Regular U) (hd : RadialDecay U)
    (h : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m), U y = U (reflectMovingPlane e m y)) :
    False := by
  let D := {y | Valid e m y}
  have hr : Continuous (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  have ho' : IsOpen {y : Space n | inner ℝ y e < m} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have ho : IsOpen D := ho'.inter (isOpen_ne_fun hr (continuous_const (y := (0 : Space n))))
  have hs : D ⊆ movingHalfSpace e m := fun _ hy => hy.1.le
  have heq : EqOn U (U ∘ reflectMovingPlane e m) D :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hs h) ho
      (fun y hy => (hu.cont _ (valid_ne hm hy)).continuousWithinAt)
      (fun y hy => ((hu.cont _ hy.2).comp hr.continuousAt).continuousWithinAt)
  obtain ⟨f,hf,hU⟩ := hd
  have hnorm (r : ℝ) : ‖r • e‖ = |r| := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have step (r : ℝ) (hpos : 0 < r) : f (r-2*m) = f r := by
    let v := (2*m-r) • e
    have hv : inner ℝ v e = 2*m-r := by
      unfold v
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    have hrv : reflectMovingPlane e m v = r • e := by
      rw [reflectMovingPlane,hv]
      unfold v
      rw [← sub_smul]
      congr 1; ring
    have hn : reflectMovingPlane e m v ≠ 0 :=
      norm_pos_iff.mp (by rw [hrv,hnorm,abs_of_pos hpos]; exact hpos)
    have h' := heq (show v ∈ D from ⟨by rw [hv]; linarith,hn⟩)
    rw [Function.comp_apply,hrv,hU,hU,show v = (2*m-r) • e from rfl,hnorm,hnorm,
      abs_of_neg (by linarith : 2*m-r < 0),abs_of_pos hpos,neg_sub] at h'
    exact h'
  let a := fun j : ℕ => 1 + (j:ℝ) * (-(2*m))
  have hs' (j) : f (a j) = f 1 := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [show a (j+1) = a j - 2*m by unfold a; push_cast; ring,step _ ?_,ih]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith))
  have hv : 0 < f 1 := by
    have h' := hu.pos e (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
    rwa [hU,he] at h'
  exact hv.ne (tendsto_nhds_unique (hf.comp ht)
    (tendsto_const_nhds.congr fun j => (hs' j).symm))

private theorem strict_unweighted (he : ‖e‖ = 1) (hm : m < 0) (hl : 0 < l) (hq : 0 < Q)
    (hu : Regular U) (hv : Regular V) (hd : RadialDecay V)
    (hrow : Row l 0 0 Q U V)
    (hin : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m), V y ≤ V (reflectMovingPlane e m y)) :
    Strict e m U := by
  have heq (y : Space n) (hy : y ≠ 0) : U y = X l 0 Q V y := by
    simpa using hrow _ hy
  have hi (y : Space n) (hy : y ≠ 0) : Integrable (fun z => riesz l y z * source 0 Q V z) :=
    Integrable.of_integral_ne_zero ((heq y hy).symm.trans_ne (hu.pos _ hy).ne')
  intro x hx
  have : Nontrivial (Space n) := ⟨e,0,norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)⟩
  obtain ⟨hint,hr⟩ := reflection_identity he (hi _ (valid_ne hm hx)) (hi _ hx.2)
  have hs : ∀ᵐ y ∂volume.restrict (movingHalfSpace e m),
      0 ≤ -reflectedIntegrand l e m (source 0 Q V) x y ∧
      (-reflectedIntegrand l e m (source 0 Q V) x y = 0 → V y = V (reflectMovingPlane e m y)) := by
    filter_upwards [hin,ae_valid he m,ae_restrict_of_ae (volume.ae_ne x)] with y h hy hne
    rcases h.eq_or_lt with h|h
    · simp [reflectedIntegrand,source,h]
    have hp : source 0 Q V y < source 0 Q V (reflectMovingPlane e m y) := by
      simpa [source] using rpow_lt_rpow (hv.pos y (valid_ne hm hy)).le h hq
    have hh : 0 < -reflectedIntegrand l e m (source 0 Q V) x y :=
      neg_pos.mpr (mul_neg_of_pos_of_neg
        (rieszDifference_pos (neg_neg_of_pos hl) he hx.1 hy.1 hne.symm) (sub_neg.mpr hp))
    exact ⟨hh.le,fun h0 => (hh.ne' h0).elim⟩
  rw [heq x (valid_ne hm hx),heq _ hx.2]
  apply sub_neg.mp
  unfold X
  rw [hr,← neg_pos,← integral_neg]
  have hnn := hs.mono fun _ h => h.1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun hz => ?_)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp hz.symm
  exact no_second_plane he hm hv hd ((hs.and hzero).mono fun _ h => h.1.2 h.2)

variable {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma defect_mem (hU : Regular U) (hm : m < 0) (e : Space n) :
    MemLp (defect e m U) 2 μ := by
  apply MemLp.of_bound (defect_measurable hU e m).aestronglyMeasurable 1
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (defect_range hU hm e x).1]
    exact (defect_range hU hm e x).2

private lemma weak_of_zero (he : ‖e‖ = 1) (hm : m < 0) (hU : Regular U)
    (hac : volume ≪ μ) (hz : (defect_mem (μ := μ) hU hm e).toLp _ = 0) :
    ∀ᵐ x ∂volume.restrict (movingHalfSpace e m), U x ≤ U (reflectMovingPlane e m x) := by
  have h0 := (defect_mem (μ := μ) hU hm e).coeFn_toLp
  rw [hz] at h0
  have h : defect e m U =ᵐ[volume] 0 := hac.ae_le (h0.symm.trans (Lp.coeFn_zero _ _ _))
  filter_upwards [ae_restrict_of_ae h, ae_valid he m] with x heq hx
  change defect e m U x = 0 at heq
  rw [defect_eq hU hm hx] at heq
  exact (one_le_div (hU.pos x (valid_ne hm hx))).mp
    (sub_nonpos.mp ((le_max_left _ _).trans heq.le))

private lemma small_unweighted (hl : 0 < l) (du : RadialDecay U) (dv : RadialDecay V)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l 0 0 Q U V) (hv : Row l 0 0 P V U)
    (hC : RestrictionGain l 0 0 P Q U V μ ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0, μ.real (bad e m U) < δ →
      Strict e m U ∧ Strict e m V := by
  let c := max 1 P * max 1 Q
  have hc : 0 < c := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ,hδ,ht⟩ := hC.small (√c)⁻¹ (by positivity)
  refine ⟨δ,hδ,fun e he m hm hs => ?_⟩
  obtain ⟨T,hn,hT,hT'⟩ := ht _ _ (bad_measurable hU e m) (bad_measurable hV e m) hs
  let dh := defect_mem (μ := μ) hU hm e
  let dk := defect_mem (μ := ν) hV hm e
  have hzero : dh.toLp _ = 0 ∧ dk.toLp _ = 0 := by
    by_contra! hf
    have hne : dh.toLp _ ≠ 0 ∨ dk.toLp _ ≠ 0 := or_iff_not_imp_left.mpr (by simpa using hf)
    have hbarr : 1 ≤ c * ‖T‖^2 := by
      refine defect_barrier (P := P) (Q := Q) T _ _ ?_ ?_ hne
      · filter_upwards [dh.coeFn_toLp, hT _ dk (fun y hy => indicator_of_notMem hy _)]
          with x hx htx
        rw [hx, htx]
        exact pointwise_defect he hm hl le_rfl le_rfl hq hU hV hu x
      · filter_upwards [dk.coeFn_toLp, hT' _ dh (fun y hy => indicator_of_notMem hy _)]
          with x hx htx
        rw [hx, htx]
        exact pointwise_defect he hm hl le_rfl le_rfl hp hV hU hv x
    have hs := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn (norm_nonneg T) (by decide : 2 ≠ 0)) hc
    rw [inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne'] at hs
    exact hs.not_ge hbarr
  exact ⟨strict_unweighted he hm hl hq hU hV dv hu (weak_of_zero he hm hV hC.right hzero.2),
    strict_unweighted he hm hl hp hV hU du hv (weak_of_zero he hm hU hC.left hzero.1)⟩

private theorem negative_planes (hl : 0 < l) (du : RadialDecay U) (dv : RadialDecay V)
    (hp : 0 < P) (hq : 0 < Q) (hU : Regular U) (hV : Regular V)
    (hu : Row l 0 0 Q U V) (hv : Row l 0 0 P V U)
    (hC : RestrictionGain l 0 0 P Q U V μ ν) (he : ‖e‖ = 1) (hm : m < 0) :
    Strict e m U ∧ Strict e m V := by
  obtain ⟨δ,hδ,h⟩ := small_unweighted hl du dv hp hq hU hV hu hv hC
  exact h e he m hm (continuation hU he hC.ac hδ (fun z hz hs => (h e he z hz hs).1) m hm)

private theorem finite_energyMeasure {t : ℝ} (ht : 0 < t)
    (hu : MemLp U (ENNReal.ofReal t) volume) : IsFiniteMeasure (energyMeasure U t) := by
  constructor
  rw [energyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simpa only [ENNReal.toReal_ofReal ht.le] using
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp hu.2

private theorem radial_order [NeZero n] (E : Exponents n)
    (hb : E.β = 0) (hg : E.γ = 0) (du : RadialDecay U) (dv : RadialDecay V)
    (hU : Regular U) (hV : Regular V)
    (hu : Row ((n:ℝ)-E.α) E.β E.γ E.Q U V) (hv : Row ((n:ℝ)-E.α) E.γ E.β E.P V U)
    (hi : MemLp U (ENNReal.ofReal (E.P+1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q+1)) volume) : RadialStrict U ∧ RadialStrict V := by
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss E.admissible
  have hp := h.P_pos
  have hq := h.Q_pos
  have hl := sub_pos.mpr E.admissible.subdim
  have : IsFiniteMeasure (energyMeasure U (E.P+1)) := finite_energyMeasure (by positivity) hi
  have : IsFiniteMeasure (energyMeasure V (E.Q+1)) := finite_energyMeasure (by positivity) hj
  have ht := restriction_or_swap E hU hV hu hv hi hj
  rw [hb,hg] at ht hu hv
  have step (e : Space n) (he : ‖e‖ = 1) (m : ℝ) (hm : m < 0) :
      Strict e m U ∧ Strict e m V := by
    rcases ht with h|h
    · exact negative_planes hl du dv hp hq hU hV hu hv h he hm
    · exact (negative_planes hl dv du hq hp hV hU hv hu h he hm).symm
  exact ⟨strict_off_origin (NeZero.pos n) hU.pos hU.cont fun e he m hm => (step e he m hm).1,
    strict_off_origin (NeZero.pos n) hV.pos hV.cont fun e he m hm => (step e he m hm).2⟩

end RadialReflection

end HlsLean.SublinearChart.Reflection

namespace HlsLean.SublinearChart
open TailsAndChart
open ChartEstimates (SimpleDilation model line)
open SecantSpectrum (standardPole)

variable {p : Cylinder} {Z : Raw} {D : Global.RadialData}

/-- The two relative, homogeneous linearized equations, with no phase condition. -/
structure Homogeneous (p : Cylinder) (Z : Raw) (f g : ℝ → ℝ) : Prop where
  fst : Continuous f ∧ ∃ B, ∀ t, ‖f t‖ ≤ B
  snd : Continuous g ∧ ∃ B, ∀ t, ‖g t‖ ≤ B
  left : ∀ t, Z.1 t * f t = p.Q * conv p.G (fun y => Z.2 y ^ p.Q * g y) t
  right : ∀ t, Z.2 t * g t = p.P * conv (rev p.G) (fun y => Z.1 y ^ p.P * f y) t

/-- The relative infinitesimal dilation of one profile. -/
def slope (u : ℝ → ℝ) (t : ℝ) : ℝ := deriv u t / u t

private theorem slope_bound {P : ℝ} {u : ℝ → ℝ} (hu : Regular P u) (bu : LogBound u) :
    ∃ B, ∀ t, ‖slope u t‖ ≤ B := by
  obtain ⟨L, _, h⟩ := bu
  refine ⟨L, fun t => ?_⟩
  rw [slope, Real.norm_eq_abs, abs_div, abs_of_pos (hu.pos t)]
  exact (div_le_iff₀ (hu.pos t)).mpr (h t)

/-- A bounded logarithmic derivative controls the derivative of the
powered source even at sublinear powers and arbitrarily far out in the tails. -/
private theorem slope_row {P Q : ℝ} {u w G : ℝ → ℝ}
    (hu : Regular P u) (hw : Regular Q w) (bw : LogBound w) (hq : 0 < Q)
    (hi : Integrable G) (he : u = conv G (power Q w)) :
    Continuous (slope u) ∧
      ∀ t, u t * slope u t = Q * conv G (fun y => w y ^ Q * slope w y) t := by
  have eq (f : ℝ → ℝ) : conv G f = MovingPlanes.lag G f := by
    funext t
    rw [conv, MovingPlanes.lag, ← integral_sub_left_eq_self (fun z => G z * f (t-z)) volume t]
    simp only [sub_sub_cancel]
  have hd (t : ℝ) : deriv (power Q w) t = Q * (power Q w t * slope w t) := by
    have d : deriv (power Q w) t = deriv w t * Q * w t ^ (Q-1) :=
      ((hw.diff t).hasDerivAt.rpow_const (Or.inl (hw.pos t).ne')).deriv
    rw [d, Real.rpow_sub_one (hw.pos t).ne', power, slope]
    ring
  obtain ⟨B, hB⟩ := hw.source_bdd hq
  obtain ⟨L, hL⟩ := slope_bound hw bw
  have lip : LipschitzWith (Q * (B * L)).toNNReal (power Q w) := by
    refine lipschitzWith_of_nnnorm_deriv_le (hw.power_diff Q) fun t => NNReal.coe_le_coe.mp ?_
    rw [coe_nnnorm, hd, norm_mul, norm_mul, Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hB t) (hL t) (norm_nonneg _)
      ((norm_nonneg _).trans (hB t))) hq.le).trans (Real.le_coe_toNNReal _)
  have hb : MemLp (power Q w) ∞ volume :=
    memLp_top_of_bound (hw.power_diff Q).continuous.aestronglyMeasurable B (.of_forall hB)
  obtain ⟨hc, hder⟩ := MovingPlanes.lag_C1 hi hb lip
  rw [← eq, ← he] at hc hder
  refine ⟨(contDiff_one_iff_deriv.mp hc).2.div hu.diff.continuous
    (fun t => (hu.pos t).ne'), fun t => ?_⟩
  rw [slope, mul_div_cancel₀ _ (hu.pos t).ne', hder, ← eq, conv, conv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [hd, mul_left_comm, power]

/-- Both dilation rows hold at every point of the real line. -/
theorem dilation_mem (hp : 0 < p.P) (hq : 0 < p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z) :
    Homogeneous p Z (slope Z.1) (slope Z.2) := by
  have h₁ : Z.1 = conv p.G (power p.Q Z.2) := by
    simpa only [T, zero_mul, Real.exp_zero, one_mul] using! congrArg Prod.fst he
  have h₂ : Z.2 = conv (rev p.G) (power p.P Z.1) := by
    rw [← convRev_eq]
    exact congrArg Prod.snd he
  obtain ⟨cu, hl⟩ := slope_row hu hw bw hq hG h₁
  obtain ⟨cw, hr⟩ := slope_row hw hu bu hp hR h₂
  exact ⟨⟨cu, slope_bound hu bu⟩, ⟨cw, slope_bound hw bw⟩, hl, hr⟩

private theorem slope_nonzero {P : ℝ} {u : ℝ → ℝ} (hu : Regular P u) (bu : LogBound u) :
    ¬ ∀ᵐ t, slope u t = 0 := by
  obtain ⟨_, hL, h⟩ := bu
  exact MorseCompactness.dilation_mode_not_ae_zero (P := P) hL hu.pos
    (fun t => (hu.diff t).hasDerivAt) h hu.energy

/-! ## Transfer between the physical rows and the marginal Hilbert spaces -/

private theorem row_score {μ ν : Measure ℝ} {A : Riesz.L2 ν →L[ℝ] Riesz.L2 μ}
    {K : ℝ → ℝ → ℝ} {P Q M : ℝ} {u w G f g : ℝ → ℝ}
    (hu : Regular P u) (hw : Regular Q w) (hM : 0 < M)
    (hμ : μ = firstMarginal u P M) (hν : ν = firstMarginal w Q M)
    (hA : Riesz.Represents A K)
    (hK : ∀ t y, t ≠ y → K (exp t) (exp y) = M * G (t-y) / (u t * w y))
    {a : Riesz.L2 μ} {b : Riesz.L2 ν}
    (ha : ∀ᵐ t, a (exp t) = f t) (hb : ∀ᵐ t, b (exp t) = g t)
    (hr : ∀ t, u t * f t = Q * conv G (fun y => w y ^ Q * g y) t) :
    a = Q • A b := by
  apply score_ext hμ
  filter_upwards [ha, score_action hu hw hM hμ hν hA hK hb,
    score_ae (R := fun x => (Q • A b) x = Q * A b x)
      hu hM hμ (Lp.coeFn_smul _ _)] with t ht hact hs
  apply mul_left_cancel₀ (hu.pos t).ne'
  rw [ht, hs, hr, ← hact, mul_left_comm]

private theorem lift_pair {f g : ℝ → ℝ} (l : RadialLaw D p Z)
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2) (h : Homogeneous p Z f g) :
    ∃ (a : Riesz.L2 D.μ) (b : Riesz.L2 D.ν),
      (∀ᵐ t, a (exp t) = f t) ∧ (∀ᵐ t, b (exp t) = g t) ∧
      a = p.Q • D.C b ∧ b = p.P • (D.C†) a := by
  let _ := D.probμ
  let _ := D.probν
  obtain ⟨a, ha⟩ := realize_score (f := f) hu l.pos l.left ⟨h.fst.1.measurable, h.fst.2⟩
  obtain ⟨b, hb⟩ := realize_score (f := g) hw l.pos l.right ⟨h.snd.1.measurable, h.snd.2⟩
  exact ⟨a, b, ha, hb, row_score hu hw l.pos l.left l.right D.reprC l.kernel ha hb h.left,
    row_score hw hu l.pos l.right l.left (adjoint_probability D) l.reverse hb ha h.right⟩

private theorem continuous_score {μ : Measure ℝ} {P M c : ℝ} {u f g : ℝ → ℝ}
    (hu : Regular P u) (hM : 0 < M) (hμ : μ = firstMarginal u P M)
    (hf : Continuous f) (hg : Continuous g) {a d : Riesz.L2 μ}
    (ha : ∀ᵐ t, a (exp t) = f t) (hd : ∀ᵐ t, d (exp t) = g t)
    (h : a = c • d) : ∀ t, f t = c * g t := by
  have he : f =ᵐ[volume] fun t => c * g t := by
    filter_upwards [ha, hd, score_ae (R := fun x => (c • d) x = c * d x)
      hu hM hμ (Lp.coeFn_smul _ _)] with t ht ht' hs
    exact ht.symm.trans (by rw [h, hs, ht'])
  exact congrFun (Measure.eq_of_ae_eq he hf (continuous_const.mul hg))

private theorem lift_nonzero {μ : Measure ℝ} {P M : ℝ} {u : ℝ → ℝ} (hu : Regular P u)
    (bu : LogBound u) (hM : 0 < M) (hμ : μ = firstMarginal u P M)
    {d : Riesz.L2 μ} (hd : ∀ᵐ t, d (exp t) = slope u t) : d ≠ 0 := by
  intro hz
  apply slope_nonzero hu bu
  filter_upwards [hd, score_ae (R := fun x => (0 : Riesz.L2 μ) x = 0)
    hu hM hμ (Lp.coeFn_zero ℝ 2 μ)] with t ht he
  exact ht.symm.trans (by rw [hz, he])

/-- Apply the Hardy gap to the Gram eigenspace. In the marginal space every
vector is radial, so its radial sector has the trivial reflection action. -/
private theorem gram_line {P Q : ℝ} (hpq : 1 < P * Q) (hm : P * Q * D.second = 1)
    {d a : Riesz.L2 D.μ} (hn : d ≠ 0) (hd : d = (P * Q) • D.C ((D.C†) d))
    (ha : a = (P * Q) • D.C ((D.C†) a)) : ∃ c : ℝ, a = c • d := by
  let M := LinearMap.ker (LinearMap.id - (P * Q) • (D.C ∘L (D.C†)).toLinearMap)
  have mem (v : Riesz.L2 D.μ) : v ∈ M ↔ v = (P * Q) • D.C ((D.C†) v) :=
    LinearMap.mem_ker.trans sub_eq_zero
  let R : ℝ → Riesz.L2 D.μ ≃ₗᵢ[ℝ] Riesz.L2 D.μ := fun _ => LinearIsometryEquiv.refl _ _
  have hr (v : Riesz.L2 D.μ) : OddReflection.Radial R v := fun _ _ => rfl
  let S := Global.RadialSector.of_equations (D := D) hpq ((mem d).mpr hd) (hr d) hn
    LinearMap.id (fun v => P • (D.C†) v) (fun _ _ _ hx _ => hx)
    (by
      intro v hv _
      rw [map_smul, smul_smul, mul_comm Q]
      exact (mem v).mp hv) (fun _ _ _ => rfl)
  exact (Global.dilation_line S (zero_lt_one.trans hpq) hm).unique a ((mem a).mpr ha) (hr a)

/-- Dilation supplies the nonzero eigenvector in the type of `Global.Path.scale`. -/
theorem scale_of_law (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z) :
    ∃ d : Riesz.L2 D.μ, d ≠ 0 ∧ d = (p.P * p.Q) • D.C ((D.C†) d) := by
  obtain ⟨d, e, hd, _, hl, hr⟩ := lift_pair l hu hw (dilation_mem hp hq hG hR hu hw bu bw he)
  have hn := lift_nonzero hu bu l.pos l.left hd
  exact ⟨d, hn, (MorseCompactness.radialData_dilation_eigen D hp hq hpq hn
    (by rw [hl, inv_smul_smul₀ hq.ne']) (by rw [hr, inv_smul_smul₀ hp.ne'])).1⟩

/-- The full two-row conclusion. Both components have the same coefficient,
and the coefficient is unique since a finite-energy dilation is nonzero. -/
theorem kernel_of_law (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z)
    (hm : p.P * p.Q * D.second = 1) {f g : ℝ → ℝ} (h : Homogeneous p Z f g) :
    ∃! c : ℝ, (∀ t, f t = c * slope Z.1 t) ∧ (∀ t, g t = c * slope Z.2 t) := by
  have hδ := dilation_mem hp hq hG hR hu hw bu bw he
  obtain ⟨d, e, hd, he', hd₁, hd₂⟩ := lift_pair l hu hw hδ
  obtain ⟨a, b, ha, hb, ha₁, ha₂⟩ := lift_pair l hu hw h
  have hn := lift_nonzero hu bu l.pos l.left hd
  have gram {v : Riesz.L2 D.μ} {w : Riesz.L2 D.ν}
      (h₁ : v = p.Q • D.C w) (h₂ : w = p.P • (D.C†) v) :
      v = (p.P * p.Q) • D.C ((D.C†) v) := by
    rwa [h₂, map_smul, smul_smul, mul_comm p.Q] at h₁
  obtain ⟨c, hc⟩ := gram_line hpq hm hn (gram hd₁ hd₂) (gram ha₁ ha₂)
  have hc' : b = c • e := by rw [ha₂, hc, map_smul, smul_comm, ← hd₂]
  have h₁ := continuous_score hu l.pos l.left h.fst.1 hδ.fst.1 ha hd hc
  refine ⟨c, ⟨h₁, continuous_score hw l.pos l.right h.snd.1 hδ.snd.1 hb he' hc'⟩, ?_⟩
  intro r hr
  by_contra hne
  apply slope_nonzero hu bu
  exact .of_forall fun t => (mul_eq_zero.mp (show (r - c) * slope Z.1 t = 0 by
    rw [sub_mul, ← hr.1 t, ← h₁ t, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- The exact Phase 2A hypothesis for any realization of the diagonal. -/
theorem simple_of_law (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z)
    (hm : p.P * p.Q * D.second = 1) : SimpleDilation p Z := by
  intro f g hf hg hl hr
  obtain ⟨c, h, _⟩ := kernel_of_law l hp hq hpq hG hR hu hw bu bw he hm
    (f := f) (g := g) ⟨hf, hg, hl, hr⟩
  exact ⟨c, h.1⟩

/-! ## An intrinsic test for the Morse locus

The fields, powers and spherical lag alone determine the inequality below.
The normalization of the two probability measures cancels. -/

/-- Nonpositivity of the second variation on the centered left scores,
written as a weighted norm inequality entirely on the cylinder. -/
def Morse (p : Cylinder) (Z : Raw) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → Integrable (fun t => Z.1 t ^ (p.P+1) * f t ^ 2) →
    (∫ t, Z.1 t ^ (p.P+1) * f t) = 0 →
    p.P * p.Q * (∫ y, Z.2 y ^ (p.Q+1) *
      (conv (rev p.G) (fun t => Z.1 t ^ p.P * f t) y / Z.2 y) ^ 2) ≤
      ∫ t, Z.1 t ^ (p.P+1) * f t ^ 2

private theorem square_iff {μ : Measure ℝ} {u F : ℝ → ℝ} {P M : ℝ} (hu : Regular P u)
    (hM : 0 < M) (hμ : μ = firstMarginal u P M) (hf : Measurable F) :
    MemLp F 2 μ ↔ Integrable (fun t => u t ^ (P+1) * F (exp t) ^ 2) := by
  let ρ := fun t => ENNReal.ofReal (power (P+1) u t / M)
  have hm : Measurable ρ := ((hu.power_diff _).continuous.measurable.div_const M).ennreal_ofReal
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable, hμ, firstMarginal,
    integrable_map_measure (hf.pow_const (2 : ℕ)).aestronglyMeasurable
      Real.measurable_exp.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h : (fun t => (ρ t).toReal • (F (exp t) ^ 2)) =
      fun t => M⁻¹ * (u t ^ (P+1) * F (exp t) ^ 2) := by
    funext t
    dsimp only [ρ, power]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos (hu.pos t) _).le hM.le),
      smul_eq_mul, div_eq_inv_mul, mul_assoc]
  exact h.symm ▸ integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hM.ne')) _

private theorem centered_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {u f : ℝ → ℝ}
    {P M : ℝ} (hu : Regular P u) (hM : 0 < M) (hμ : μ = firstMarginal u P M)
    {a : Riesz.L2 μ} (ha : ∀ᵐ t, a (exp t) = f t) :
    Riesz.Centered a ↔ (∫ t, u t ^ (P+1) * f t) = 0 := by
  have he : M * ⟪a, Riesz.unitFn μ⟫ = ∫ t, u t ^ (P+1) * f t := by
    rw [score_inner hu hM hμ]
    apply integral_congr_ae
    filter_upwards [ha, score_ae hu hM hμ (Riesz.unit_ae (μ := μ))] with t ht h1
    rw [ht, h1, mul_one, power]
  rw [← he, Riesz.unit_inner, mul_eq_zero, or_iff_right hM.ne']
  rfl

private theorem square_score {μ : Measure ℝ} {u f : ℝ → ℝ} {P M : ℝ} (hu : Regular P u)
    (hM : 0 < M) (hμ : μ = firstMarginal u P M)
    {a : Riesz.L2 μ} (ha : ∀ᵐ t, a (exp t) = f t) :
    (∫ t, u t ^ (P+1) * f t ^ 2) = M * ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, score_inner hu hM hμ]
  apply integral_congr_ae
  filter_upwards [ha] with t ht
  rw [ht, sq, power]

private theorem test_iff (l : RadialLaw D p Z) (hu : Regular p.P Z.1)
    (hw : Regular p.Q Z.2) {a : Riesz.L2 D.μ} {f : ℝ → ℝ}
    (ha : ∀ᵐ t, a (exp t) = f t) :
    (p.P * p.Q * (∫ y, Z.2 y ^ (p.Q+1) *
      (conv (rev p.G) (fun t => Z.1 t ^ p.P * f t) y / Z.2 y) ^ 2) ≤
      ∫ t, Z.1 t ^ (p.P+1) * f t ^ 2) ↔ p.P * p.Q * ‖(D.C†) a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have hb : ∀ᵐ y, (D.C†) a (exp y) =
      conv (rev p.G) (fun t => Z.1 t ^ p.P * f t) y / Z.2 y := by
    filter_upwards [score_action hw hu l.pos l.right l.left (adjoint_probability D)
      l.reverse ha] with y hy
    rw [← hy, mul_div_cancel_left₀ _ (hw.pos y).ne']
  rw [square_score hu l.pos l.left ha, square_score hw l.pos l.right hb, mul_left_comm,
    mul_le_mul_iff_right₀ l.pos]

private theorem centered_bound (hpq : 1 < p.P * p.Q) (hm : p.P * p.Q * D.second ≤ 1)
    {a : Riesz.L2 D.μ} (ha : Riesz.Centered a) :
    p.P * p.Q * ‖(D.C†) a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have hw := (Riesz.lift_centered (Riesz.Dop D.μ a)).2
  rw [Riesz.Dop_inverse ha] at hw
  have h : ‖(D.C†) a‖ ≤ ‖D.T‖ * ‖a‖ := by
    rw [← Riesz.transfer_norm D.law D.reprC ha, hw]
    simpa only [ContinuousLinearMap.adjoint.norm_map] using!
      (D.T†).le_opNorm (Riesz.Dop D.μ a)
  calc
    _ ≤ p.P * p.Q * (‖D.T‖ * ‖a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (zero_le_one.trans hpq.le)
    _ = p.P * p.Q * D.second * ‖a‖ ^ 2 := by rw [mul_pow, ← mul_assoc]; rfl
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hm

/-- The intrinsic test is precisely the second-variation bound. -/
theorem morse_iff_variation (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2) :
    Morse p Z ↔ p.P * p.Q * D.second ≤ 1 := by
  let _ := D.probμ
  constructor
  · intro h
    apply MorseCompactness.radialData_second_variation D hp hq
    intro a ha
    have hf : Measurable (⇑a) := (Lp.stronglyMeasurable a).measurable
    have he : ∀ᵐ t, a (exp t) = (a ∘ exp) t := .of_forall fun _ => rfl
    exact (test_iff l hu hw he).mp (h (a ∘ exp) (hf.comp Real.measurable_exp)
      ((square_iff hu l.pos l.left hf).mp (Lp.memLp a)) ((centered_iff hu l.pos l.left he).mp ha))
  · intro hm f hf hi hc
    have hi' : MemLp (f ∘ Real.log) 2 D.μ := by
      apply (square_iff hu l.pos l.left (hf.comp Real.measurable_log)).mpr
      simpa only [Function.comp_apply, Real.log_exp] using hi
    have he : ∀ᵐ t, hi'.toLp _ (exp t) = f t := by
      filter_upwards [score_ae (R := fun r => hi'.toLp _ r = (f ∘ Real.log) r)
        hu l.pos l.left hi'.coeFn_toLp] with t ht
      simpa only [Function.comp_apply, Real.log_exp] using ht
    exact (test_iff l hu hw he).mpr
      (centered_bound hpq hm ((centered_iff hu l.pos l.left he).mpr hc))

/-- A physical characterization of the spectral locus. Dilation removes
the possibility of strict inequality in the second-variation bound. -/
theorem morse_iff_second (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z) :
    Morse p Z ↔ p.P * p.Q * D.second = 1 := by
  rw [morse_iff_variation l hp hq hpq hu hw]
  exact ⟨fun h => (MorseCompactness.extremizer_morse_exact D hp hq hpq h
    (scale_of_law l hp hq hpq hG hR hu hw bu bw he)).1, Eq.le⟩

private theorem scaled_row {u w f g G : ℝ → ℝ} {q : ℝ}
    (h : ∀ t, u t * f t = q * conv G (fun y => w y ^ q * g y) t) (c t : ℝ) :
    u t * (c • f) t = q * conv G (fun y => w y ^ q * (c • g) y) t := by
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, h, mul_left_comm c q, conv, conv,
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [Pi.smul_apply, smul_eq_mul]
  ring

private theorem scale_pair {f g : ℝ → ℝ} (h : Homogeneous p Z f g) (c : ℝ) :
    Homogeneous p Z (c • f) (c • g) := by
  have aux {a : ℝ → ℝ} (ha : Continuous a ∧ ∃ B, ∀ t, ‖a t‖ ≤ B) :
      Continuous (c • a) ∧ ∃ B, ∀ t, ‖(c • a) t‖ ≤ B := by
    obtain ⟨hc, B, hB⟩ := ha
    refine ⟨continuous_const.smul hc, ‖c‖ * B, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
  exact ⟨aux h.fst, aux h.snd, scaled_row h.left c, scaled_row h.right c⟩

/-- The actual space of pairs of functions, with equality at every point. -/
theorem physical_kernel_of_law (l : RadialLaw D p Z)
    (hp : 0 < p.P) (hq : 0 < p.Q) (hpq : 1 < p.P * p.Q)
    (hG : Integrable p.G) (hR : Integrable (rev p.G))
    (hu : Regular p.P Z.1) (hw : Regular p.Q Z.2)
    (bu : LogBound Z.1) (bw : LogBound Z.2) (he : Z = T p 0 Z)
    (hm : p.P * p.Q * D.second = 1) :
    ∃ K : Submodule ℝ Raw, (∀ v : Raw, v ∈ K ↔ Homogeneous p Z v.1 v.2) ∧
      K = ℝ ∙ (slope Z.1, slope Z.2) ∧ Module.finrank ℝ K = 1 := by
  let d : Raw := (slope Z.1, slope Z.2)
  have hn : d ≠ 0 := by
    intro h
    exact slope_nonzero hu bu (.of_forall (congrFun (congrArg Prod.fst h)))
  refine ⟨ℝ ∙ d, fun v => ?_, rfl, finrank_span_singleton hn⟩
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact scale_pair (dilation_mem hp hq hG hR hu hw bu bw he) c
  · intro h
    obtain ⟨c, ⟨h₁, h₂⟩, _⟩ := kernel_of_law l hp hq hpq hG hR hu hw bu bw he hm h
    exact ⟨c, Prod.ext (funext fun t => (h₁ t).symm) (funext fun t => (h₂ t).symm)⟩

/-! ## All physical profiles are ordered on the positive ray -/

open Global (Exponents Segment)
variable {n : ℕ}

private theorem unweighted_order (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0) :
    Physical.OrderedSolutions E := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have he := SecantSpectrum.standardPole_unit hn
  intro x hx
  obtain ⟨hs, hU, hV, h₁, h₂⟩ := Physical.solves_of_solution E hx
  have decay {a b : ℝ} {u : ZeroAtInftyContinuousMap ℝ ℝ}
      (ha : 0 < a) (hb : b = 0) (hu : Tendsto u atTop (𝓝 0)) :
      Reflection.RadialDecay (fun y : Global.Space n => Secant.physical b
        (SecantSpectrum.unroll a u) ‖y‖) := by
    refine ⟨SecantSpectrum.unroll a u, ?_, fun y => by simp [Secant.physical, Secant.factor, hb]⟩
    have ht : Tendsto (fun r => exp (-(a * Real.log r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop ha)
    simpa only [mul_zero] using! ht.mul (hu.comp Real.tendsto_log_atTop)
  have hid := Riesz.steinWeiss E.admissible
  obtain ⟨su, sv⟩ := Reflection.radial_order E hβ hγ
    (decay (u := x.1) hid.A_pos hβ hx.2.1.vanishes)
    (decay (u := x.2) hid.B_pos hγ hx.2.2.1.vanishes)
    hU hV h₁ h₂ hs.2.1 hs.2.2.1
  have aux {b : ℝ} {X : ℝ → ℝ} (hb : b = 0)
      (hu : MovingPlanes.RadialStrict (fun y : Global.Space n => Secant.physical b X ‖y‖)) :
      StrictAntiOn X (Ioi 0) := by
    have norm_eq (r : ℝ) (hr : 0 < r) : ‖r • standardPole n‖ = r := by
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    intro r hr s hs hrs
    have h := hu.2 (r • standardPole n) (s • standardPole n)
      (norm_pos_iff.mp (by rw [norm_eq r hr]; exact hr))
      (by rw [norm_eq r hr, norm_eq s hs]; exact hrs)
    simpa only [norm_eq r hr, norm_eq s hs, Secant.physical, Secant.factor, hb,
      neg_zero, Real.rpow_zero, one_mul] using h
  exact ⟨aux hβ su, aux hγ sv⟩

/-- The order on both unrolled potentials follows from the physical equations.
The two alternatives are strict positive total weight or both weights zero. -/
theorem ordered_solutions (E : Exponents n) : Physical.OrderedSolutions E := by
  rcases lt_or_ge 0 (E.β + E.γ) with hw | hw
  · exact Physical.ordered_of_weighted E hw
  · have hb := E.admissible.left
    have hg := E.admissible.right
    exact unweighted_order E (by linarith) (by linarith)

/-- Normalized version in the form used by Phase 2C. -/
theorem fiber_decreasing (E : Exponents n) :
    ∀ x ∈ fiber (model E),
      StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
      StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0) :=
  fun x hx => ordered_solutions E x (Physical.of_fiber E hx)

/-- Physical radial operator before imposing the median. -/
def unpinnedData (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ Physical.solutions E) : Global.RadialData :=
  Physical.radialOfSolution E ho hx (ordered_solutions E x hx)

/-- Identification on the original, unshifted log line. -/
def unpinnedLaw (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ Physical.solutions E) :
    RadialLaw (unpinnedData E ho hx) (model E) (fields x) :=
  Physical.law_of_solution E ho hx (ordered_solutions E x hx)

/-- A concrete diagonal together with the consequences for the original
profiles. In particular the Morse property and the one-dimensional kernel
are stated on the same unshifted functions as the marginal law. -/
structure Diagonal (E : Exponents n) (Z : Raw) where
  data : Global.RadialData
  law : RadialLaw data (model E) Z
  triangles : Nonempty (Global.Triangles data.K)
  gap : data.third < data.second ∧ data.second < 1
  scale : ∃ d : Riesz.L2 data.μ, d ≠ 0 ∧ d = (E.P * E.Q) • data.C ((data.C†) d)
  morse : Morse (model E) Z ↔ E.P * E.Q * data.second = 1
  simple : E.P * E.Q * data.second = 1 → SimpleDilation (model E) Z
  kernel : E.P * E.Q * data.second = 1 →
    ∃ K : Submodule ℝ Raw, (∀ v : Raw, v ∈ K ↔ Homogeneous (model E) Z v.1 v.2) ∧
      K = ℝ ∙ (slope Z.1, slope Z.2) ∧ Module.finrank ℝ K = 1

/-- No median or regularity hypothesis is needed on a positive C₀ fixed point. -/
def diagonal (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ Physical.solutions E) : Diagonal E (fields x) := by
  have reg := Physical.regular_and_energy E hx
  have hu := reg.1
  have hw := reg.2.1
  have bu := reg.2.2.1
  have bw := reg.2.2.2.1
  have k := (Physical.model_kernels E).1
  have j := (Physical.model_kernels E).2
  have h := Riesz.steinWeiss E.admissible
  let R := unpinnedData E ho hx
  let L := unpinnedLaw E ho hx
  exact ⟨R, L, Physical.fiberKernel_triangles E ho hx (ordered_solutions E x hx), R.gap,
    scale_of_law L h.P_pos h.Q_pos E.product k.integrable j.integrable hu hw bu bw hx.1,
    morse_iff_second L h.P_pos h.Q_pos E.product k.integrable j.integrable hu hw bu bw hx.1,
    simple_of_law L h.P_pos h.Q_pos E.product k.integrable j.integrable hu hw bu bw hx.1,
    physical_kernel_of_law L h.P_pos h.Q_pos E.product k.integrable j.integrable hu hw bu bw hx.1⟩

/-- Direct input from two regular profiles. No retranslation is made. -/
def regular_diagonal (E : Exponents n) (ho : E.α ≤ 2) {Z : Raw}
    (hu : Regular E.P Z.1) (hv : Regular E.Q Z.2) (he : Z = T (model E) 0 Z) :
    Diagonal E Z := by
  have h := Riesz.steinWeiss E.admissible
  let x : Fields := (⟨⟨Z.1, hu.diff.continuous⟩, hu.cocompact h.P_pos⟩,
    ⟨⟨Z.2, hv.diff.continuous⟩, hv.cocompact h.Q_pos⟩)
  have u := hu.ends h.P_pos
  have v := hv.ends h.Q_pos
  exact diagonal E ho (x := x) ⟨he, profile_of_limits hu.pos hu.diff.continuous u.1 u.2,
    profile_of_limits hv.pos hv.diff.continuous v.1 v.2, u.1, v.1⟩

private theorem regular_of_profile {P : ℝ} {u : ℝ → ℝ} (h : MovingPlanes.ProfileFacts P u) :
    Regular P u := by
  obtain ⟨hp, hb, _, _, _, _, hd, _, _, hi, hj⟩ := h
  exact ⟨hp, hd.differentiable one_ne_zero, hb, hi, hj⟩

/-- From the two Euclidean rows in MovingPlanesReg, in the original
normalization of the physical solution. -/
def physical_diagonal (E : Exponents n) (ho : E.α ≤ 2) {U V : Global.Space n → ℝ}
    (hU : MovingPlanes.Regular U) (hV : MovingPlanes.Regular V)
    (hu : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U V)
    (hv : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V U)
    (hur : MovingPlanes.RadialStrict U) (hvr : MovingPlanes.RadialStrict V)
    (hi : MemLp U (ENNReal.ofReal (E.P + 1)) volume)
    (hj : MemLp V (ENNReal.ofReal (E.Q + 1)) volume) :
    Diagonal E (MovingPlanes.logRay E.a (standardPole n) U,
      MovingPlanes.logRay E.b (standardPole n) V) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have he := SecantSpectrum.standardPole_unit hn
  have profile := MovingPlanes.profiles_of_radial E he hU hV hu hv hur hvr hi hj
  apply regular_diagonal E ho (regular_of_profile profile.1) (regular_of_profile profile.2)
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b :=
    Riesz.steinWeiss E.admissible
  have hl := sub_pos.mpr E.admissible.subdim
  have hl' := sub_lt_self (n : ℝ) E.admissible.order
  have h₁ := (MovingPlanes.radial_row he hl hl' h.A_pos h.B_pos E.admissible.right h.Q_pos
    h.sumAB (by linarith [h.bQ, h.sum]) hU hV hvr hu).2
  have h₂ := (MovingPlanes.radial_row he hl hl' h.B_pos h.A_pos E.admissible.left h.P_pos
    (by linarith [h.sumAB]) (by linarith [h.aP, h.sum]) hV hU hur hv).2
  have eq (G f : ℝ → ℝ) : MovingPlanes.lag G f = conv G f := by
    funext t
    rw [MovingPlanes.lag, conv, ← integral_sub_left_eq_self (fun z => G z * f (t-z)) volume t]
    simp only [sub_sub_cancel]
  have hr : MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β) (standardPole n) =
      rev (model E).G := by
    funext t
    simp only [model, rev, MovingPlanes.sphericalLag, neg_neg, abs_neg]
    congr 2
    ring
  rw [eq] at h₁
  rw [hr, eq, ← convRev_eq] at h₂
  refine Prod.ext ?_ h₂
  simpa only [T, zero_mul, Real.exp_zero, one_mul] using! h₁

/-! ## The diagonal for arbitrary critical exponents -/

/-- The physical diagonal in radius, for every point of the normalized fiber.
The power range is the one in `Global.Exponents`. -/
def sublinear_radialData (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) : Global.RadialData :=
  unpinnedData E ho (Physical.of_fiber E hx)

/-- The two marginals are the exponential pushforwards with a common
mass. The kernel identity is pointwise away from the diagonal. -/
def sublinear_radialLaw (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) :
    RadialLaw (sublinear_radialData E ho hx) (model E) (fields x) :=
  unpinnedLaw E ho (Physical.of_fiber E hx)

/-- Explicit normalization, the angular triangles and the compact conditional
operator. The two strict inequalities require no Morse test. -/
theorem sublinear_radialData_spec (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) :
    let R := sublinear_radialData E ho hx
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let _ := R.probμ
    let _ := R.probν
    R.μ = firstMarginal x.1 E.P M ∧ R.ν = firstMarginal x.2 E.Q M ∧
    R.K = Physical.fiberKernel E x ∧ Nonempty (Global.Triangles R.K) ∧
    R.C = Compactness.condOp R.law R.measurable
      (R.positive.mono fun _ h => h.mono fun _ h' => h'.le) ∧
    IsCompactOperator R.C ∧ Nonempty (RadialLaw R (model E) (fields x)) ∧
    R.third < R.second ∧ R.second < 1 := by
  intro R M _ _
  exact ⟨rfl, rfl, rfl, Physical.fiberKernel_triangles E ho (Physical.of_fiber E hx) (fiber_decreasing E x hx), rfl,
    R.compactC, ⟨sublinear_radialLaw E ho hx⟩, R.gap⟩

/-- The same two strict gaps for the squared singular values of the adjoint. -/
theorem sublinear_gap (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) :
    let R := sublinear_radialData E ho hx
    ((R.C†).singularValue 2 : ℝ) ^ 2 < ((R.C†).singularValue 1 : ℝ) ^ 2 ∧
      ((R.C†).singularValue 1 : ℝ) ^ 2 < 1 := by
  intro R
  rw [Compactness.radialData_singularValue_two_sq, Compactness.radialData_singularValue_one_sq]
  exact R.gap

/-- Simplicity for the physical equation in the precise form used by Phase 2A. -/
theorem sublinear_dilation_simple (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E))
    (hm : E.P * E.Q * (sublinear_radialData E ho hx).second = 1) :
    SimpleDilation (model E) (fields x) :=
  (diagonal E ho (Physical.of_fiber E hx)).simple hm

/-- The actual two-component radial kernel has dimension one. -/
theorem sublinear_kernel (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E))
    (hm : E.P * E.Q * (sublinear_radialData E ho hx).second = 1) :
    ∃ K : Submodule ℝ Raw, (∀ v : Raw, v ∈ K ↔ Homogeneous (model E) (fields x) v.1 v.2) ∧
      K = ℝ ∙ (slope x.1, slope x.2) ∧ Module.finrank ℝ K = 1 :=
  (diagonal E ho (Physical.of_fiber E hx)).kernel hm

/-- No operator needs to be chosen to test membership in the Morse locus. -/
theorem sublinear_morse_iff (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) :
    Morse (model E) (fields x) ↔ E.P * E.Q * (sublinear_radialData E ho hx).second = 1 :=
  (diagonal E ho (Physical.of_fiber E hx)).morse

/-! ## Phase 2A charts -/

/-- Midpoint chart on the two-sided segment through the prescribed
exponents. Only the scalar Morse equality at the midpoint is required. -/
def at_exponents (E : Exponents n) (ho : E.α ≤ 2) (x : Fields)
    (hx : x ∈ fiber (model E))
    (hm : E.P * E.Q * (sublinear_radialData E ho hx).second = 1) :
    Secant.Chart (ChartEstimates.family E) ChartEstimates.middle x :=
  ChartEstimates.at_simple_exponents E x hx (sublinear_dilation_simple E ho hx hm)

/-- The dilation vector in the normalization of `Global.Path.scale`. -/
theorem sublinear_scale (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) :
    let R := sublinear_radialData E ho hx
    ∃ d : Riesz.L2 R.μ, d ≠ 0 ∧ d = (E.P * E.Q) • R.C ((R.C†) d) :=
  (diagonal E ho (Physical.of_fiber E hx)).scale

/-- The variation inequality suffices for both spectral conclusions. -/
theorem variation_morse (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E))
    (hv : E.P * E.Q * (sublinear_radialData E ho hx).second ≤ 1) :
    let R := sublinear_radialData E ho hx
    E.P * E.Q * R.second = 1 ∧ E.P * E.Q * R.third < 1 := by
  have h := Riesz.steinWeiss E.admissible
  exact MorseCompactness.extremizer_morse_exact _ h.P_pos h.Q_pos E.product hv
    (sublinear_scale E ho hx)

/-- The second variation bound alone suffices, in particular for an optimizer. -/
def at_variation (E : Exponents n) (ho : E.α ≤ 2) (x : Fields)
    (hx : x ∈ fiber (model E))
    (hv : E.P * E.Q * (sublinear_radialData E ho hx).second ≤ 1) :
    Secant.Chart (ChartEstimates.family E) ChartEstimates.middle x :=
  at_exponents E ho x hx (variation_morse E ho hx hv).1

/-- Every continuous parametrization of the open critical line, including
both endpoints of the parameter segment. The sole solution test is the
intrinsic Morse inequality at the point where the chart is requested. -/
def unconditional_full_hyperbola_halfLine (n : ℕ) (l β γ : ℝ) (path : Segment → ℝ)
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n : ℝ)) (ho : (n : ℝ) - l ≤ 2)
    (ht : ∀ j, 0 < path j ∧ path j < l) :
    ∀ i, ∀ x ∈ fiber (line (standardPole n) l β γ (path i)),
      Morse (line (standardPole n) l β γ (path i)) (fields x) →
      Secant.Chart (fun j => fiber (line (standardPole n) l β γ (path j))) i x := by
  intro i x hx hm
  apply ChartEstimates.line_at_simple_dilation hc hβ hγ hn ht i x hx
  obtain ⟨E, ha, _, _, _, _, hE⟩ := ChartEstimates.line_critical hβ hγ hn (ht i).1 (ht i).2
  have ho' := ha.trans_le ho
  rw [← hE] at hx hm ⊢
  exact sublinear_dilation_simple E ho' hx ((sublinear_morse_iff E ho' hx).mp hm)

/-- Smooth parameter curves with moving weights. Only the angular exponent
is fixed. The model identification is needed along the parameter segment,
while differentiability is local at each base point. -/
def halfLine_of_models (C : ℝ → Cylinder) (path : Segment → ℝ)
    (E : Segment → Exponents n) (l : ℝ) (hc : Continuous path)
    (hmodel : ∀ j, C (path j) = model (E j)) (ho : ∀ j, (E j).α ≤ 2)
    (ha : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).A) (path j))
    (hb : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).B) (path j))
    (hp : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).P) (path j))
    (hq : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).Q) (path j))
    (hs : ∀ j, ∀ᶠ t in 𝓝 (path j), (C t).A + (C t).B = l)
    (hg : ∀ j, ∀ᶠ t in 𝓝 (path j), ∀ z, z ≠ 0 → (C t).G z =
      MovingPlanes.sphericalLag l (C t).A (C t).B (standardPole n) z) :
    ∀ i, ∀ x ∈ fiber (C (path i)), Morse (C (path i)) (fields x) →
      Secant.Chart (fun j => fiber (C (path j))) i x := by
  intro i x hx hm
  have he := SecantSpectrum.standardPole_unit (n := n) (by exact_mod_cast (E i).admissible.dim)
  have hl : l = (n : ℝ) - (E i).α := by
    rw [← (hs i).self_of_nhds, hmodel]
    exact (Riesz.steinWeiss (E i).admissible).sumAB
  refine ChartEstimates.chart_of_simple_dilation he
    (hl.symm ▸ sub_pos.mpr (E i).admissible.subdim : 0 < l)
    (hl.symm ▸ sub_lt_self _ (E i).admissible.order) hc ?_ ?_ ?_
    (fun j => (hg j).self_of_nhds) i (ha i) (hb i) (hp i) (hq i) (hs i) (hg i) x hx ?_
  · intro j
    rw [hmodel]
    exact (Riesz.steinWeiss (E j).admissible).A_pos
  · intro j
    rw [hmodel]
    exact (Riesz.steinWeiss (E j).admissible).B_pos
  · intro j
    rw [hmodel]
    have h := Riesz.steinWeiss (E j).admissible
    exact ⟨h.P_pos, h.Q_pos, (E j).product⟩
  · rw [hmodel] at hx hm ⊢
    exact sublinear_dilation_simple (E i) (ho i) hx ((sublinear_morse_iff (E i) (ho i) hx).mp hm)

/-! ## The total radial field in `Global.Path`

A path uses a total function even off its solution graph. We use a single
existing weighted diagonal there. Its spectrum never enters a chart. -/

private theorem some_solution (E : Exponents n) : ∃ z, E.solves z := by
  obtain ⟨f, hf, hC, _⟩ := LiebExistence.exists_extremal E
  have pos {q : ℝ} {g : Global.Space n → ℝ} (hq : 0 < q)
      (hu : (∫ x, |g x| ^ q) = 1) : 0 < volume (Function.support g) := by
    by_contra! h
    have hz : g =ᵐ[volume] 0 := by
      rw [EventuallyEq, ae_iff]
      exact le_antisymm h bot_le
    have ht : (fun x => |g x| ^ q) =ᵐ[volume] fun _ => (0 : ℝ) :=
      hz.mono fun x hx => by simp [hx, Real.zero_rpow hq.ne']
    exact zero_ne_one ((integral_zero _ _).symm.trans ((integral_congr_ae ht.symm).trans hu))
  have h₁ := E.potential_pos hf.1.2.1 (hf.2.1.mono fun _ h => h.2)
    (pos (LiebExistence.r_pos E) hf.1.2.2.2)
  have h₂ := (LiebExistence.swapExp E).potential_pos hf.1.1 (hf.2.1.mono fun _ h => h.1)
    (pos (LiebExistence.p_pos E) hf.1.2.2.1)
  obtain ⟨_, _, hS⟩ := E.steinWeiss
  obtain ⟨_, _, hT⟩ := E.steinWeiss_swap
  refine ⟨_, (MorseCompactness.extremal_to_solves E hf
    ((LiebExistence.sharpConst_pos E).trans_eq hC.symm)
    (hS hf.1.2.1).2.1 (hT hf.1.1).2.1 h₁ h₂ ?_).1⟩
  intro g hg
  have h := SteinWeiss.adjoint (μ := (volume : Measure (Global.Space n)))
    (LiebExistence.admissible_finrank E) hf.1.1 hg
  have eq (b c : ℝ) (u : Global.Space n → ℝ) :
      SteinWeiss.weighted volume E.α b c u = E.potential b c u := by
    funext y
    simp only [SteinWeiss.weighted, Global.Exponents.potential, OddReflection.riesz,
      show (Module.finrank ℝ (Global.Space n) : ℝ) = n by simp [Global.Space], neg_sub]
  simpa only [eq] using h

private theorem radial_nonempty : Nonempty Global.RadialData := by
  let E : Exponents 1 := ⟨1/2, 1/8, 1/8, 8/5, 8/5, by constructor <;> norm_num⟩
  have hp : 1 ≤ E.P := by norm_num [E, Global.Exponents.P]
  have hq : 1 ≤ E.Q := by norm_num [E, Global.Exponents.Q]
  have ho : E.α ≤ 2 := by norm_num [E]
  obtain ⟨z, hz⟩ := some_solution E
  obtain ⟨w, _⟩ := SecantSpectrum.standard_realization hp hq ho (by norm_num [E]) hz
  exact ⟨(SecantSpectrum.standardOperators E hp hq ho w w).left 0⟩

/-- Total extension of the physical diagonal. -/
def radial (E : Exponents n) (ho : E.α ≤ 2) (x : Fields) : Global.RadialData := by
  classical
  exact if hx : x ∈ fiber (model E) then sublinear_radialData E ho hx
    else Classical.choice radial_nonempty

theorem radial_eq (E : Exponents n) (ho : E.α ≤ 2) {x : Fields}
    (hx : x ∈ fiber (model E)) : radial E ho x = sublinear_radialData E ho hx := by
  simp [radial, hx]

/-- Exact `Global.Path.halfLine` argument order, with the third inequality
redundant by the strict radial gap. -/
def path_halfLine (C : ℝ → Cylinder) (path : Segment → ℝ)
    (E : Segment → Exponents n) (l : ℝ) (hc : Continuous path)
    (hmodel : ∀ j, C (path j) = model (E j)) (ho : ∀ j, (E j).α ≤ 2)
    (ha : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).A) (path j))
    (hb : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).B) (path j))
    (hp : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).P) (path j))
    (hq : ∀ j, ContDiffAt ℝ 1 (fun t => (C t).Q) (path j))
    (hs : ∀ j, ∀ᶠ t in 𝓝 (path j), (C t).A + (C t).B = l)
    (hg : ∀ j, ∀ᶠ t in 𝓝 (path j), ∀ z, z ≠ 0 → (C t).G z =
      MovingPlanes.sphericalLag l (C t).A (C t).B (standardPole n) z) :
    ∀ i, ∀ x ∈ fiber (C (path i)),
      (E i).P * (E i).Q * (radial (E i) (ho i) x).second = 1 →
      (E i).P * (E i).Q * (radial (E i) (ho i) x).third < 1 →
      Secant.Chart (fun j => fiber (C (path j))) i x := by
  intro i x hx hm _
  apply halfLine_of_models C path E l hc hmodel ho ha hb hp hq hs hg i x hx
  rw [hmodel] at hx ⊢
  rw [radial_eq (E i) (ho i) hx] at hm
  exact (sublinear_morse_iff (E i) (ho i) hx).mpr hm

/-- Pointwise definition of the total radial field on the fixed-weight
critical line. The chosen exponents realize exactly the displayed cylinder. -/
def lineRadial (n : ℕ) {l β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n : ℝ)) (ho : (n : ℝ) - l ≤ 2) {t : ℝ}
    (ht : 0 < t ∧ t < l) : Fields → Global.RadialData :=
  let q := ChartEstimates.line_critical hβ hγ hn ht.1 ht.2
  radial q.choose (q.choose_spec.1.trans_le ho)

/-- The intrinsic Morse test for the explicit line is exactly the scalar
condition on its physical second singular level. -/
theorem line_morse_iff (n : ℕ) {l β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n : ℝ)) (ho : (n : ℝ) - l ≤ 2) {t : ℝ}
    (ht : 0 < t ∧ t < l) {x : Fields} (hx : x ∈ fiber (line (standardPole n) l β γ t)) :
    let p := line (standardPole n) l β γ t
    Morse p (fields x) ↔ p.P * p.Q * (lineRadial n hβ hγ hn ho ht x).second = 1 := by
  let q := ChartEstimates.line_critical hβ hγ hn ht.1 ht.2
  let E := q.choose
  have he : model E = line (standardPole n) l β γ t := q.choose_spec.2.2.2.2.2
  have ha : E.α ≤ 2 := q.choose_spec.1.trans_le ho
  dsimp only
  rw [← he] at hx ⊢
  change Morse (model E) (fields x) ↔ E.P * E.Q * (radial E ha x).second = 1
  rw [radial_eq E ha hx]
  exact sublinear_morse_iff E ha hx

/-- The exact `Global.Path.halfLine` field on a continuous parametrization
of the full admissible interval. No external diagonal, path smoothness,
or bound on either individual power is needed. -/
def line_halfLine (n : ℕ) (l β γ : ℝ) (path : Segment → ℝ)
    (hc : Continuous path) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hn : l + β + γ < (n : ℝ)) (ho : (n : ℝ) - l ≤ 2)
    (ht : ∀ i, 0 < path i ∧ path i < l) :
    let C := line (standardPole n) l β γ
    let sol := fun i => fiber (C (path i))
    let pq := fun i => (C (path i)).P * (C (path i)).Q
    let R := fun i => lineRadial n hβ hγ hn ho (ht i)
    ∀ i, ∀ x ∈ sol i, pq i * (R i x).second = 1 → pq i * (R i x).third < 1 →
      Secant.Chart sol i x := by
  intro C sol pq R i x hx hm _
  exact unconditional_full_hyperbola_halfLine n l β γ path hc hβ hγ hn ho ht i x hx
    ((line_morse_iff n hβ hγ hn ho (ht i) hx).mpr hm)

end HlsLean.SublinearChart

/-! ## Dependency audit -/

#print axioms HlsLean.SublinearChart.Physical.solutions
#print axioms HlsLean.SublinearChart.Physical.of_fiber
#print axioms HlsLean.SublinearChart.Physical.haarKernel_eq_sphericalLag
#print axioms HlsLean.SublinearChart.Physical.surface_real_univ_pos
#print axioms HlsLean.SublinearChart.Physical.model_kernels
#print axioms HlsLean.SublinearChart.Physical.measurable_sphericalLag
#print axioms HlsLean.SublinearChart.Physical.regular_and_energy
#print axioms HlsLean.SublinearChart.Physical.physicalPairOfFields
#print axioms HlsLean.SublinearChart.Physical.lintegral_radial_log
#print axioms HlsLean.SublinearChart.Physical.integral_radial_log
#print axioms HlsLean.SublinearChart.Physical.row_of_cyl_conv
#print axioms HlsLean.SublinearChart.Physical.solves_of_solution
#print axioms HlsLean.SublinearChart.Physical.OrderedSolutions
#print axioms HlsLean.SublinearChart.Physical.ordered_of_weighted
#print axioms HlsLean.SublinearChart.Physical.firstMarginal_props
#print axioms HlsLean.SublinearChart.Physical.radial_lintegral
#print axioms HlsLean.SublinearChart.Physical.fiberKernel
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_exp
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_measurable
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_nonneg
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_law
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_bilinear
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_triangles
#print axioms HlsLean.SublinearChart.Physical.fiberKernel_condOp_compact_repr
#print axioms HlsLean.SublinearChart.Physical.radialOfSolution
#print axioms HlsLean.SublinearChart.Physical.law_of_solution
#print axioms HlsLean.SublinearChart.Reflection.valid_ne
#print axioms HlsLean.SublinearChart.Reflection.ae_valid
#print axioms HlsLean.SublinearChart.Reflection.bad_measurable
#print axioms HlsLean.SublinearChart.Reflection.defect_measurable
#print axioms HlsLean.SublinearChart.Reflection.defect_eq
#print axioms HlsLean.SublinearChart.Reflection.defect_range
#print axioms HlsLean.SublinearChart.Reflection.RadialDecay
#print axioms HlsLean.SublinearChart.Reflection.no_second_plane
#print axioms HlsLean.SublinearChart.Reflection.strict_unweighted
#print axioms HlsLean.SublinearChart.Reflection.defect_mem
#print axioms HlsLean.SublinearChart.Reflection.weak_of_zero
#print axioms HlsLean.SublinearChart.Reflection.small_unweighted
#print axioms HlsLean.SublinearChart.Reflection.negative_planes
#print axioms HlsLean.SublinearChart.Reflection.finite_energyMeasure
#print axioms HlsLean.SublinearChart.Reflection.radial_order
#print axioms HlsLean.SublinearChart.Homogeneous
#print axioms HlsLean.SublinearChart.slope
#print axioms HlsLean.SublinearChart.slope_bound
#print axioms HlsLean.SublinearChart.slope_row
#print axioms HlsLean.SublinearChart.dilation_mem
#print axioms HlsLean.SublinearChart.slope_nonzero
#print axioms HlsLean.SublinearChart.row_score
#print axioms HlsLean.SublinearChart.lift_pair
#print axioms HlsLean.SublinearChart.continuous_score
#print axioms HlsLean.SublinearChart.lift_nonzero
#print axioms HlsLean.SublinearChart.gram_line
#print axioms HlsLean.SublinearChart.scale_of_law
#print axioms HlsLean.SublinearChart.kernel_of_law
#print axioms HlsLean.SublinearChart.simple_of_law
#print axioms HlsLean.SublinearChart.Morse
#print axioms HlsLean.SublinearChart.square_iff
#print axioms HlsLean.SublinearChart.centered_iff
#print axioms HlsLean.SublinearChart.square_score
#print axioms HlsLean.SublinearChart.test_iff
#print axioms HlsLean.SublinearChart.centered_bound
#print axioms HlsLean.SublinearChart.morse_iff_variation
#print axioms HlsLean.SublinearChart.morse_iff_second
#print axioms HlsLean.SublinearChart.scaled_row
#print axioms HlsLean.SublinearChart.scale_pair
#print axioms HlsLean.SublinearChart.physical_kernel_of_law
#print axioms HlsLean.SublinearChart.unweighted_order
#print axioms HlsLean.SublinearChart.ordered_solutions
#print axioms HlsLean.SublinearChart.fiber_decreasing
#print axioms HlsLean.SublinearChart.unpinnedData
#print axioms HlsLean.SublinearChart.unpinnedLaw
#print axioms HlsLean.SublinearChart.Diagonal
#print axioms HlsLean.SublinearChart.diagonal
#print axioms HlsLean.SublinearChart.regular_diagonal
#print axioms HlsLean.SublinearChart.regular_of_profile
#print axioms HlsLean.SublinearChart.physical_diagonal
#print axioms HlsLean.SublinearChart.sublinear_radialData
#print axioms HlsLean.SublinearChart.sublinear_radialLaw
#print axioms HlsLean.SublinearChart.sublinear_radialData_spec
#print axioms HlsLean.SublinearChart.sublinear_gap
#print axioms HlsLean.SublinearChart.sublinear_dilation_simple
#print axioms HlsLean.SublinearChart.sublinear_kernel
#print axioms HlsLean.SublinearChart.sublinear_morse_iff
#print axioms HlsLean.SublinearChart.at_exponents
#print axioms HlsLean.SublinearChart.sublinear_scale
#print axioms HlsLean.SublinearChart.variation_morse
#print axioms HlsLean.SublinearChart.at_variation
#print axioms HlsLean.SublinearChart.unconditional_full_hyperbola_halfLine
#print axioms HlsLean.SublinearChart.halfLine_of_models
#print axioms HlsLean.SublinearChart.some_solution
#print axioms HlsLean.SublinearChart.radial_nonempty
#print axioms HlsLean.SublinearChart.radial
#print axioms HlsLean.SublinearChart.radial_eq
#print axioms HlsLean.SublinearChart.path_halfLine
#print axioms HlsLean.SublinearChart.lineRadial
#print axioms HlsLean.SublinearChart.line_morse_iff
#print axioms HlsLean.SublinearChart.line_halfLine
