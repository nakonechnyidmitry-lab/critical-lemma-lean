import HlsLean.Foundations.TwoSlotStability
import HlsLean.Foundations.HighOrderGlobalUniqueness
import HlsLean.Foundations.PowerSharpnessAllOrders

/-!
# Two-slot Bianchi–Egnell stability for every admissible order

We use one centered optimizer and both of its physical probability measures.
The full second variation bounds its radial restriction. At high order the
principal cylindrical test then identifies the spectral threshold for this
very optimizer. The full kernel consists of infinitesimal symmetries, so the
optimizer curves in `TwoSlot.Physical` realize every possible flat limit.

The comparison optimizer need only achieve the infimum up to a factor of two.
A common dilation and an allowed translation move it to the fixed profile.
Polarization globalizes the resulting local bound. In the real and complex
statements only the two constant signs or phases are chosen independently.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace HlsLean.HighOrderTwoSlot

open Global Bare BareBridge LiebExistence SmoothDependence
  UnweightedCentering TwoSlot TwoSlot.Physical

local postfix:max "†" => ContinuousLinearMap.adjoint

variable {n : ℕ}

set_option maxHeartbeats 1200000

/-! ## One orbit for both slots -/

private theorem orbit_data (e : BareExponents n) :
    (∃ F G, IsBareExtremal e F G) ∧
    ∀ F G H K, IsBareExtremal e F G → IsBareExtremal e H K →
      SameNormalizedOrbit e F G H K := by
  obtain ⟨_, _, A, B, _, hAB, _, _, _, hu⟩ := HighOrderGlobal.bare_theorem_1_all_orders e
  refine ⟨⟨A, B, hAB⟩, fun F G H K hFG hHK => ?_⟩
  have h₁ := (sameNormalizedOrbit_iff_global_orbit e A B F G).mp (hu F G hFG)
  have h₂ := (sameNormalizedOrbit_iff_global_orbit e A B H K).mp (hu H K hHK)
  exact (sameNormalizedOrbit_iff_global_orbit e F G H K).mpr
    (orbit_trans e.toGlobal (orbit_symm e.toGlobal h₁) h₂)

/-- Normalize a near minimizer, preserving the deficit and the direction
of the distance bound needed for the comparison with a tangent curve. -/
private theorem align (e : BareExponents n) {F z : Pair n} (hF : e.toGlobal.extremal F)
    (hz : PositiveUnit e.toGlobal z) (hd : 0 < distanceSq e.toGlobal z) :
    ∃ w : Pair n, PositiveUnit e.toGlobal w ∧ deficit e.toGlobal w = deficit e.toGlobal z ∧
      distanceSq e.toGlobal z ≤ distanceSq e.toGlobal w ∧
      cost e.toGlobal w F ≤ 2 * distanceSq e.toGlobal z := by
  let E := e.toGlobal
  have hlt : distanceSq E z < 2 * distanceSq E z := by
    rw [two_mul]
    exact lt_add_of_pos_right _ hd
  obtain ⟨_, ⟨G, hG, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt ((optimizers_ne E).image _) hlt
  obtain ⟨ρ, b, hρ, hb, h₁, h₂⟩ := (orbit_data e).2 G.1 G.2 F.1 F.2
    ((isBareExtremal_iff_global_extremal e _ _).mpr hG)
    ((isBareExtremal_iff_global_extremal e _ _).mpr hF)
  let w := shift b (dilatePair E ρ z)
  let H := shift b (dilatePair E ρ G)
  refine ⟨w, positive_shift b (positive_dilate hρ hz), ?_,
    (distanceSq_dilate E hρ z).symm.le.trans (lower_shift (e := E) hb _), ?_⟩
  · unfold deficit w
    rw [pairing_shift E hb, pairing_dilate E hρ]
  have he : cost E w F = cost E w H := by
    change F.1 =ᵐ[volume] H.1 at h₁
    change F.2 =ᵐ[volume] H.2 at h₂
    apply congrArg₂ (· + ·)
    · exact integral_congr_ae (h₁.mono fun x hx => by dsimp only; rw [hx])
    · exact integral_congr_ae (h₂.mono fun y hy => by dsimp only; rw [hy])
  rw [he, cost_shift, cost_dilate E hρ]
  exact hnear.le

/-! ## The physical kernel at high order -/

/-- Restrict the second variation for the full coupling to functions of the radius.
The norm identities on the two sides are for different probability measures. -/
private theorem threshold {e : BareExponents n} (ho : 2 ≤ e.α)
    (S : CenteredSolution e.toGlobal)
    (hv : ∀ h : Lp ℝ 2 S.probU, (∫ x, h x ∂S.probU) = 0 →
      e.P * e.Q * ‖(S.fullOp†) h‖ ^ 2 ≤ ‖h‖ ^ 2) :
    e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1 := by
  apply HighOrderGlobal.principal_test S ho
  intro u hu
  have hc : (∫ x, S.pullU u x ∂S.probU) = 0 := by
    rw [integral_congr_ae (S.pullU_ae u),
      ← MeasureTheory.integral_map measurable_norm.aemeasurable (Lp.aestronglyMeasurable u)]
    exact hu
  have h := hv (S.pullU u) hc
  rw [← S.pullV_radOp_adj, S.pullV.norm_map, S.pullU.norm_map] at h
  exact h

/-- Identify the actual functions in the kernel, including their representatives
for Lebesgue measure. Weighted problems allow only the dilation direction. -/
private theorem high_modes {e : BareExponents n} (ho : 2 ≤ e.α)
    (S : CenteredSolution e.toGlobal) (hm : e.toGlobal.P * e.toGlobal.Q * S.cylSecond = 1)
    (W : Lp ℝ 2 S.probU) (hW : W ∈ S.linKer) :
    ∃ (a : ℝ) (d : Space n), (0 < e.β + e.γ → d = 0) ∧ ⇑W =ᵐ[volume] mode S a d := by
  by_cases hw : 0 < e.β + e.γ
  · rw [(weighted_nondegeneracy_high_order e.toGlobal hw ho S hm).2.1] at hW
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hW
    refine ⟨a, 0, fun _ => rfl, ?_⟩
    filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode),
      dilation_ae S] with x hx hx'
    simp [mode, hx, hx', OddReflection.score]
  have hb : e.toGlobal.β = 0 := by change e.β = 0; linarith [e.hβ, e.hγ]
  have hg : e.toGlobal.γ = 0 := by change e.γ = 0; linarith [e.hβ, e.hγ]
  rw [(hls_nondegeneracy_high_order e.toGlobal hb hg ho S hm).2.1] at hW
  obtain ⟨⟨d, a⟩, ha⟩ := hW
  change S.transMode hb hg d + a • S.dilationMode = W at ha
  refine ⟨a, d, fun h => (hw h).elim, ?_⟩
  rw [← ha]
  filter_upwards [S.volume_ac_probU.ae_eq (Lp.coeFn_add (S.transMode hb hg d) (a • S.dilationMode)),
    S.volume_ac_probU.ae_eq (Lp.coeFn_smul a S.dilationMode), dilation_ae S,
    S.volume_ac_probU.ae_eq (S.transMode_ae hb hg d)] with x hx h₁ h₂ h₃
  simp only [mode, hx, Pi.add_apply, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]

section Model

-- These order-independent pieces are local to the construction of
-- TwoSlot.Physical.exists_model. Use them without exporting any aliases.
open private existsCentered fullCompact inner_const_one full_col full_row
  from HlsLean.Foundations.TwoSlotStability

/-- Build the physical law and realize its null directions at the same profile.
The marginal and joint identities come from `existsCentered`. -/
private theorem high_model (e : BareExponents n) (ho : 2 ≤ e.α) :
    ∃ D : DisplacementLaw e.toGlobal (Space n),
      Regular D ∧ D.μ ≪ volume ∧ Physical.Tangent D := by
  obtain ⟨S, f, g, hfg, hf, hg, hμ, hν, hj, hv⟩ := existsCentered e
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have hm := threshold ho S hv
  have h₁ : f =ᵐ[volume] (profile S).1 := by
    filter_upwards [hf, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [profile, abs_of_pos (S.regU.pos x hx')]; rfl)
  have h₂ : g =ᵐ[volume] (profile S).2 := by
    filter_upwards [hg, volume.ae_ne (0 : Space n)] with x hx hx'
    exact hx.trans (by simp only [profile, abs_of_pos (S.regV.pos x hx')]; rfl)
  have he := congr_extremal (g := profile S) hfg h₁ h₂
  obtain ⟨_, hu, hw⟩ := ComplexExt.bareExtremal_euler_equations e
    ((isBareExtremal_iff_global_extremal e _ _).mpr he)
  rw [sharpSWConstant_eq_global_sharp] at hu hw
  let D : DisplacementLaw e.toGlobal (Space n) := {
    ρ := id
    meas := measurable_id
    F := profile S
    ext := he
    measF := measurable_const.mul ((continuous_abs.measurable.comp S.regU.meas).pow_const _)
    measG := measurable_const.mul ((continuous_abs.measurable.comp S.regV.meas).pow_const _)
    nn := fun x => ⟨mul_nonneg (Real.rpow_nonneg S.mass_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) _),
      mul_nonneg (Real.rpow_nonneg S.mass_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)⟩
    pos := fun x hx => ⟨mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regU.pos x hx).ne') _),
      mul_pos (Real.rpow_pos_of_pos S.mass_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (S.regV.pos x hx).ne') _)⟩
    eul1 := hu
    eul2 := hw
    μ := S.probU
    ν := S.probV
    probμ := S.probU_prob
    probν := S.probV_prob
    C := S.fullOp
    compactC := fullCompact S
    left := fun w _ => by
      rw [hμ]
      exact integral_congr_ae (h₁.mono fun x hx => by dsimp only; rw [hx]; rfl)
    right := fun w _ => by
      rw [hν]
      exact integral_congr_ae (h₂.mono fun y hy => by dsimp only; rw [hy]; rfl)
    joint := by
      intro h k _ _ u v uh vk _ _
      rw [hj, optimizer_value hfg, mul_div_cancel₀ _ (sharpConst_pos _).ne']
      apply congr_pairing
      · filter_upwards [h₁, S.volume_ac_probU.ae_eq uh] with x hx hx'
        dsimp only [id_eq]
        rw [hx, hx']
      · filter_upwards [h₂, S.volume_ac_probV.ae_eq vk] with y hy hy'
        dsimp only [id_eq]
        rw [hy, hy']
  }
  have hreg : Regular D := by
    refine ⟨rfl, S.volume_ac_probU, S.volume_ac_probV, hv, ?_⟩
    intro W hW
    change (∫ x, S.fullOp ((S.fullOp†) W) x ∂S.probU) = 0
    rw [← inner_const_one, ← ContinuousLinearMap.adjoint_inner_right, full_col S,
      ContinuousLinearMap.adjoint_inner_left, full_row S, inner_const_one]
    exact hW
  refine ⟨D, hreg, S.probU_ac, tangent_of_modes S rfl ?_ hreg⟩
  exact fun W hW => high_modes ho S hm W (S.mem_linKer_iff.mpr hW)

end Model

/-! ## From the fixed profile to the orbit -/

/-- Only pairs for which the fixed profile is a factor-two approximation
to the infimum enter this estimate. Thus a flat sequence contradicts
`no_escape` even if the infimum is never attained. -/
private theorem profile_bound {E : Exponents n} {D : DisplacementLaw E (Space n)}
    (R : Regular D) (hac : D.μ ≪ volume) (ht : Physical.Tangent D) :
    ∃ r > 0, ∃ c > 0, ∀ z : Pair n, PositiveUnit E z → cost E z D.F ≤ r →
      cost E z D.F ≤ 2 * distanceSq E z → c * cost E z D.F ≤ deficit E z := by
  by_contra hn
  push Not at hn
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hp : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz hsmall hnear hbad using fun i => hn (δ i) (hp i) (δ i) (hp i)
  have hc : ∀ i, 0 < cost E (z i) D.F := fun i =>
    pos_of_mul_pos_right ((physical_bounds (hz i).1).1.1.trans_lt (hbad i)) (hp i).le
  let ε := fun i => Real.sqrt (cost E (z i) D.F)
  have he : ∀ i, 0 < ε i := fun i => Real.sqrt_pos.mpr (hc i)
  have heq : ∀ i, ε i ^ 2 = cost E (z i) D.F := fun i => Real.sq_sqrt (hc i).le
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := squeeze_zero (fun i => (hc i).le) hsmall hδ
    simpa only [Real.sqrt_zero] using h.sqrt
  have hm : Tendsto (fun i => cost E (z i) D.F / ε i ^ 2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun i => by rw [heq, div_self (hc i).ne']
  have hdef : Tendsto (fun i => deficit E (z i) / ε i ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg (physical_bounds (hz i).1).1.1
      (sq_nonneg _)) (fun i => ?_) hδ
    rw [heq]
    exact (div_le_iff₀ (hc i)).mpr (hbad i).le
  obtain ⟨φ, W, Z, u, v, hφ, huv, hu, hv, _, hW, hZ⟩ :=
    flat R hz he hε (fun i => (heq i).ge) hm hdef
  exact no_escape R hac ht (z := z ∘ φ) (ε := ε ∘ φ)
    (fun i => hz _) (fun i => he _) (hε.comp hφ.tendsto_atTop)
    (fun i => (heq (φ i)).le.trans (hnear _)) huv hu hv hW hZ

/-- The small-distance cutoff is halved when we align a pair.
The coercivity constant itself is unchanged. -/
private theorem local_all (e : BareExponents n) :
    LocalLower e.toGlobal {z | PositiveUnit e.toGlobal z} := by
  rcases lt_or_ge e.α 2 with hl | ho
  · exact Physical.local_lower e hl.le
  obtain ⟨D, R, hac, ht⟩ := high_model e ho
  obtain ⟨r, hr, c, hc, h⟩ := profile_bound R hac ht
  refine ⟨r / 2, half_pos hr, c, hc, fun z hz hsmall => ?_⟩
  change PositiveUnit e.toGlobal z at hz
  rcases le_or_gt (distanceSq e.toGlobal z) 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le hd).trans (physical_bounds hz.1).1.1
  obtain ⟨w, hw, hdef, hdist, hcost⟩ := align e D.ext hz hd
  have hsmall' := hcost.trans (by linarith : 2 * distanceSq e.toGlobal z ≤ r)
  have hnear := hcost.trans (mul_le_mul_of_nonneg_left hdist zero_le_two)
  exact (mul_le_mul_of_nonneg_left (hdist.trans (cost_lower D.ext w)) hc.le).trans
    ((h w hw hsmall' hnear).trans_eq hdef)

/-! ## Global stability in the bare variables -/

/-- Theorem 4 for arbitrary nonnegative unit pairs, with one comparison
optimizer for the two components and the optimal power in each slot. -/
theorem bare_all_orders_two_slot_global_stability_nonneg (e : BareExponents n) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ x, 0 ≤ g x) →
        c * bareMazurDistSq e f g ≤ bianchiEgnellDeficit e f g ∧
        bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g ∧
        c' * bareLpPowerDist e f g ≤ bianchiEgnellDeficit e f g := by
  obtain ⟨c, hc, hc', hglob⟩ := global_of_local (local_all e)
  refine ⟨c, c / max (Stability.comparison 2 e.p) (Stability.comparison 2 e.q), hc, hc',
    fun f g hfm hgm hfn hgn hf hg => ?_⟩
  have hz : PositiveUnit e.toGlobal (f, g) :=
    ⟨(unitPair_iff_eLpNorm_eq_one e f g).mpr ⟨hfm, hgm, hfn, hgn⟩, hf.and hg⟩
  have h := hglob (f, g) hz
  rw [← bianchiEgnellDeficit_eq_smooth e f g, ← bareMazurDistSq_eq_smooth e f g,
    ← bareLpPowerDist_eq_smooth e f g] at h
  exact h

/-- Signed real pairs. Both distances allow two independent signs acting
on a single nonnegative extremizing pair. -/
theorem bare_all_orders_two_slot_global_stability_real (e : BareExponents n) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        let M := fun p x : ℝ => ‖x‖ ^ (p/2-1) • x
        let D := sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
          IsBareExtremal e F G ∧ u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
          d = (∫ x, ‖M e.p (f x) - M e.p (u * F x)‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (v * G y)‖ ^ 2)}
        c * D ≤ bianchiEgnellDeficit e f g ∧ bianchiEgnellDeficit e f g ≤ 4 * D ∧
        c' * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℝ),
          IsBareExtremal e F G ∧ u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
          d = ((∫ x, ‖f x - u * F x‖ ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
              ((∫ y, ‖g y - v * G y‖ ^ e.q) ^ (1 / e.q)) ^ max 2 e.q} ≤
            bianchiEgnellDeficit e f g := by
  obtain ⟨hex, hu⟩ := orbit_data e
  obtain ⟨_, _, hc, _, h⟩ := bare_all_orders_two_slot_global_stability_nonneg e
  obtain ⟨a, ha, b, hb, hfg⟩ := ComplexExt.real_bianchi_egnell_of_nonneg e hex hu hc
    (fun f g hf hg h₁ h₂ h₃ h₄ => (h f g hf hg h₃ h₄ h₁ h₂).1)
  refine ⟨a, b, ha, hb, fun f g hf hg hfn hgn => ?_⟩
  obtain ⟨hm, hp⟩ := hfg f g hf hg hfn hgn
  refine ⟨hm, ?_, hp⟩
  simpa only [bareMazurMap, Real.norm_eq_abs, smul_eq_mul, sq_abs] using
    PowerUpperAll.bare_upper_bianchi_egnell_real e f g hf hg hfn hgn

/-- Complex bilinear stability. The two constant phases are independent
and the spatial symmetries are simultaneous. -/
theorem bare_all_orders_two_slot_global_stability_complex (e : BareExponents n) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ f g : EuclideanSpace ℝ (Fin n) → ℂ,
        AEMeasurable f volume → AEMeasurable g volume →
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 →
        eLpNorm g (ENNReal.ofReal e.q) volume = 1 →
        let M := fun (p : ℝ) (x : ℂ) => ‖x‖ ^ (p/2-1) • x
        let δ := 1 - ‖∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          f z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) * g z.2 ∂volume.prod volume‖ /
            (sharpSWConstant e).toReal
        let D := sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = (∫ x, ‖M e.p (f x) - M e.p (u * (F x : ℂ))‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (v * (G y : ℂ))‖ ^ 2)}
        c * D ≤ δ ∧ δ ≤ 4 * D ∧
        c' * sInf {d : ℝ | ∃ (F G : EuclideanSpace ℝ (Fin n) → ℝ) (u v : ℂ),
          IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          d = ((∫ x, ‖f x - u * (F x : ℂ)‖ ^ e.p) ^ (1 / e.p)) ^ max 2 e.p +
              ((∫ y, ‖g y - v * (G y : ℂ)‖ ^ e.q) ^ (1 / e.q)) ^ max 2 e.q} ≤ δ := by
  obtain ⟨hex, hu⟩ := orbit_data e
  obtain ⟨_, _, hc, _, h⟩ := bare_all_orders_two_slot_global_stability_nonneg e
  obtain ⟨a, ha, b, hb, hfg⟩ := ComplexExt.complex_bianchi_egnell_of_nonneg e hex hu hc
    (fun f g hf hg h₁ h₂ h₃ h₄ => (h f g hf hg h₃ h₄ h₁ h₂).1)
  refine ⟨a, b, ha, hb, fun f g hf hg hfn hgn => ?_⟩
  obtain ⟨hm, hp⟩ := hfg f g hf hg hfn hgn
  exact ⟨hm, PowerUpperAll.bare_upper_bianchi_egnell_complex e f g hf hg hfn hgn, hp⟩

end HlsLean.HighOrderTwoSlot

/-! ## Check all local proofs and the three expanded theorem types -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HlsLean.HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg,
    `HlsLean.HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real,
    `HlsLean.HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    count := count + 1
    if info.isAxiom then throwError "Unexpected postulate {name}"
    let deps ← collectAxioms name
    unless deps.all allowed.contains do throwError "Unexpected assumptions for {name} {deps}"
  for name in targets do
    let some (.thmInfo decl) := env.constants.map₂.find? name
      | throwError "Missing local theorem {name}"
    let cs := decl.type.getUsedConstants
    for c in cs do
      let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c} in {name}"
      let m := env.header.moduleNames[i.toNat]!
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m ||
          (m == `HlsLean.BareDefinitions && (`HlsLean.Bare).isPrefixOf c) do
        throwError "Type of {name} depends on {c} from {m}"
    let deps ← collectAxioms name
    logInfo m!"{name} — {cs.size} type constants checked, assumptions {deps}"
  logInfo m!"HighOrderTwoSlot checked {count} local declarations and {targets.size} bare theorem types."
